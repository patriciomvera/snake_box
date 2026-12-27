import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133602810945683) (lf 7449927727) (lf 16241279066)) (node (lf 10134659219) (lf 35738222026805) (lf 2007277) (lf 10134659219)) (node (lf 88521357582479) (lf 50033081294923) (lf 105563317338136) (lf 88521357582479)) (node (lf 129204361715851) (lf 1704096) (lf 11677679662) (lf 129204361715851))) (node (node (lf 10268778631) (lf 16443187381) (lf 67627683438643) (lf 10268778631)) (node (lf 30238650327047) (lf 1532079) (lf 8657969217) (lf 30238650327047)) (node (lf 10805829785) (lf 114363102478478) (lf 548892) (lf 10805829785)) (node (lf 61026184060943) (lf 4353927054535982366758) (lf 133053121708086) (lf 61026184060943))) (node (node (lf 11543879818) (lf 12282388631) (lf 16712114419) (lf 11543879818)) (node (lf 6715326495144419672198) (lf 12953526433) (lf 3342675) (lf 6715326495144419672198)) (node (lf 1417379) (lf 63228026216531) (lf 117658348077086) (lf 1417379)) (node (lf 35737416622125) (lf 136904835915945) (lf 12885729344) (lf 35737416622125))) (node (node (lf 113811198697611) (lf 136901614280857) (lf 2039929) (lf 113811198697611)) (node (lf 50031738724379) (lf 15503909063) (lf 105562780467216) (lf 50031738724379)) (node (lf 8486322021408760414342) (lf 14430126230) (lf 14362632278) (lf 8486322021408760414342)) (node (lf 106114751733905) (lf 129207784521898) (lf 126457662455886) (lf 106114751733905)))) (node (node (node (lf 1204363) (lf 6863008549520194945170) (lf 4722875450107926216752) (lf 131956831289446)) (node (lf 14161207443) (lf 35738221912093) (lf 1056891) (lf 14161207443)) (node (lf 720663361889681550) (lf 13826089098) (lf 10201284632) (lf 720663361889681550)) (node (lf 8633913990596238000266) (lf 106994141370980030466244642) (lf 131953073193006) (lf 8633913990596238000266))) (node (node (lf 11342651529) (lf 65424767508503) (lf 4501537041969656250418) (lf 11342651529)) (node (lf 118207768879251) (lf 1433759) (lf 3293443) (lf 118207768879251)) (node (lf 10805780625) (lf 62127843434513) (lf 15435874332) (lf 10805780625)) (node (lf 495422350444281870) (lf 128108608413863) (lf 113262180548666) (lf 495422350444281870))) (node (node (lf 43432789811215) (lf 35737953558569) (lf 136355885498548) (lf 43432789811215)) (node (lf 101715631349911) (lf 106115288670369) (lf 3309933) (lf 101715631349911)) (node (lf 98967590600866) (lf 133055269986450) (lf 131951999451166) (lf 98967590600866)) (node (lf 62125695688721) (lf 16175145129) (lf 133053792796736) (lf 62125695688721))) (node (node (lf 6420178585566483398790) (lf 136901614182553) (lf 136905641238713) (lf 6420178585566483398790)) (node (lf 102815008776339) (lf 118211393151111) (lf 9664413712) (lf 102815008776339)) (node (lf 15637749927) (lf 549490837693284426) (lf 15704809578) (lf 15637749927)) (node (lf 7084346957107568115856) (lf 132507057873069) (lf 136353267253326) (lf 7084346957107568115856)))) (node (node (node (lf 9597689991) (lf 8929061901273685835922) (lf 132507057856689) (lf 133056611369066)) (node (lf 12080816274) (lf 12685107373) (lf 1007735) (lf 12080816274)) (node (lf 35736342749213) (lf 4058707078566841499718) (lf 133051108442136) (lf 35736342749213)) (node (lf 12684992683) (lf 133056612294818) (lf 105565330604086) (lf 12684992683))) (node (node (lf 11476770955) (lf 531454995955236886) (lf 133605898215603) (lf 11476770955)) (node (lf 118207768879239) (lf 292766964886405152) (lf 3227941) (lf 118207768879239)) (node (lf 319523) (lf 16174948559) (lf 16643981340) (lf 319523)) (node (lf 97318524510351) (lf 127558852591782) (lf 128655343566906) (lf 97318524510351))) (node (node (lf 25840603750407) (lf 66524279136281) (lf 8121147447) (lf 25840603750407)) (node (lf 828746454143238280) (lf 680003) (lf 3187075) (lf 828746454143238280)) (node (lf 100616656707719) (lf 7852466261) (lf 12214255651) (lf 100616656707719)) (node (lf 106114751783085) (lf 4501501009324950700074) (lf 737347) (lf 106114751783085))) (node (node (lf 7600842271574514024582) (lf 9150449853405299277976) (lf 16712007864) (lf 7600842271574514024582)) (node (lf 102265185853578) (lf 1712327) (lf 133050571571216) (lf 102265185853578)) (node (lf 15637881001) (lf 4501428942383386017818) (lf 16643981347) (lf 15637881001)) (node (lf 8855301943827497287824) (lf 7584211051) (lf 128657222615126) (lf 8855301943827497287824)))) (node (node (node (lf 13355835527) (lf 12148170901) (lf 132506990543024) (lf 136355683172466)) (node (lf 30238650343447) (lf 1581239) (lf 909407) (lf 30238650343447)) (node (lf 18143888220177) (lf 114912858300615) (lf 11677319196) (lf 18143888220177)) (node (lf 15906250925) (lf 958565) (lf 12214550582) (lf 15906250925))) (node (node (lf 11476885643) (lf 12416639143) (lf 1099011914909499570) (lf 11476885643)) (node (lf 100615985488007) (lf 576496490189815840) (lf 3277107) (lf 100615985488007)) (node (lf 1400995) (lf 1712273) (lf 102265185058846) (lf 1400995)) (node (lf 11745452175) (lf 136905372803303) (lf 12885450816) (lf 11745452175))) (node (node (lf 113809185431687) (lf 136901614297257) (lf 7986798679) (lf 113809185431687)) (node (lf 17044376608787) (lf 56630687948871) (lf 10939924496) (lf 17044376608787)) (node (lf 127005338427527) (lf 4353854987594686316566) (lf 12885426211) (lf 127005338427527)) (node (lf 132503030849681) (lf 130307900137643) (lf 16241279043) (lf 132503030849681))) (node (node (lf 97317584773257) (lf 549472143847800858) (lf 8255332411) (lf 97317584773257)) (node (lf 423355959239458838) (lf 1712265) (lf 10939990040) (lf 423355959239458838)) (node (lf 129204361732267) (lf 6376054863) (lf 105564793733166) (lf 129204361732267)) (node (lf 63225878470707) (lf 7449960551) (lf 827482) (lf 63225878470707))))) (node (node (node (node (lf 1138823) (lf 133603213631667) (lf 7449731119) (lf 16643981402)) (node (lf 12013707411) (lf 35738222026797) (lf 2007229) (lf 12013707411)) (node (lf 10805829783) (lf 58829979639883) (lf 10201096216) (lf 10805829783)) (node (lf 129205167022219) (lf 1859683) (lf 11677769774) (lf 129205167022219))) (node (node (lf 92919001391241) (lf 9002857885867424759956) (lf 4501537042520553046098) (lf 92919001391241)) (node (lf 47832447049751) (lf 1532063) (lf 3162371) (lf 47832447049751)) (node (lf 10805829777) (lf 114363102445710) (lf 13825064988) (lf 10805829777)) (node (lf 61026049810471) (lf 4353927053985891008550) (lf 136351656640566) (lf 61026049810471))) (node (node (lf 11543904397) (lf 12282290327) (lf 136905641320629) (lf 11543904397)) (node (lf 7895918115861830975622) (lf 12953460897) (lf 3318163) (lf 7895918115861830975622)) (node (lf 1417385) (lf 102158438020455122562727954) (lf 10603937822) (lf 1417385)) (node (lf 35737416622121) (lf 15638257833) (lf 126456722931776) (lf 35737416622121))) (node (node (lf 113810124955783) (lf 106115288604825) (lf 4722911483303528562744) (lf 113810124955783)) (node (lf 50029859659795) (lf 14430036103) (lf 9664225296) (lf 50029859659795)) (node (lf 8486322024707295297670) (lf 14430027926) (lf 737315) (lf 8486322024707295297670)) (node (lf 132504104607913) (lf 1941613) (lf 128656685744206) (lf 132504104607913)))) (node (node (node (lf 1335435) (lf 8929061901273753084066) (lf 4722875450107926020144) (lf 133056342933606)) (node (lf 12013756563) (lf 11658630518499585720364) (lf 1056887) (lf 12013756563)) (node (lf 1318945) (lf 15705137290) (lf 126454038577176) (lf 1318945)) (node (lf 1417261) (lf 133606435250403) (lf 133052584837166) (lf 1417261))) (node (node (lf 756688309946753158) (lf 531455546046693414) (lf 134706483716307) (lf 756688309946753158)) (node (lf 100615985504407) (lf 864793395251757214) (lf 3326211) (lf 100615985504407)) (node (lf 12953329817) (lf 1712335) (lf 15704342556) (lf 12953329817)) (node (lf 495422350444249102) (lf 127558852821190) (lf 117660227125306) (lf 495422350444249102))) (node (node (lf 43433863553039) (lf 35737953558553) (lf 8121147507) (lf 43433863553039)) (node (lf 101715631349897) (lf 869298094524989600) (lf 3342709) (lf 101715631349897)) (node (lf 1368103) (lf 16242073746) (lf 133051511095326) (lf 1368103)) (node (lf 62126769446957) (lf 16712016041) (lf 136352327729216) (lf 62126769446957))) (node (node (lf 7600842263877932630150) (lf 7084382990303170461848) (lf 16712106216) (lf 7600842263877932630150)) (node (lf 102815008776331) (lf 127007486173319) (lf 126453501706256) (lf 102815008776331)) (node (lf 12416589993) (lf 423388398255423514) (lf 16107462768) (lf 12416589993)) (node (lf 8855301943827497320616) (lf 15906726061) (lf 14362034262) (lf 8855301943827497320616)))) (node (node (node (lf 11208302727) (lf 4094107701) (lf 132507057660081) (lf 136355146301546)) (node (lf 1237015) (lf 12953559221) (lf 1007727) (lf 1237015)) (node (lf 18144022437905) (lf 4058707078566841499662) (lf 136349643374616) (lf 18144022437905)) (node (lf 11611234445) (lf 827491) (lf 12214362166) (lf 11611234445))) (node (node (lf 10403045515) (lf 12416639155) (lf 134156727894226) (lf 10403045515)) (node (lf 118209782161559) (lf 576496490458316848) (lf 3260709) (lf 118209782161559)) (node (lf 417827) (lf 14027448465) (lf 10940039198) (lf 417827)) (node (lf 11879702695) (lf 127008761233574) (lf 131953878499386) (lf 11879702695))) (node (node (lf 43432789794823) (lf 66524816023577) (lf 7986896999) (lf 43432789794823)) (node (lf 828750302635278472) (lf 811075) (lf 83572547584016) (lf 828750302635278472)) (node (lf 127005875314855) (lf 1761367) (lf 12215148598) (lf 127005875314855)) (node (lf 132503030849709) (lf 4501501008774590709802) (lf 15435874371) (lf 132503030849709))) (node (node (lf 1187857) (lf 1531963) (lf 136905574121656) (lf 1187857)) (node (lf 1302559) (lf 1908935) (lf 136349106503696) (lf 1302559)) (node (lf 8560118009301034123400) (lf 6376087639) (lf 16644333688) (lf 8560118009301034123400)) (node (lf 1466419) (lf 7584211047) (lf 131955757547606) (lf 1466419)))) (node (node (node (lf 11208417415) (lf 16443154611) (lf 132506722107568) (lf 11208417415)) (node (lf 47830836387863) (lf 1581231) (lf 576527830432464990) (lf 47830836387863)) (node (lf 35736342732825) (lf 114912858300559) (lf 12214255644) (lf 35736342732825)) (node (lf 1433647) (lf 1892455) (lf 126456051843126) (lf 1433647))) (node (node (lf 13624369291) (lf 12416639127) (lf 133605831098546) (lf 13624369291)) (node (lf 118208171532423) (lf 12953559225) (lf 3244349) (lf 118208171532423)) (node (lf 1466531) (lf 16174948497) (lf 105563719991326) (lf 1466531)) (node (lf 11745419407) (lf 16175145191) (lf 113262583201856) (lf 11745419407))) (node (node (lf 113810124972175) (lf 136901614297241) (lf 7986798647) (lf 113810124972175)) (node (lf 17044376608779) (lf 14430101703) (lf 95667175669776) (lf 17044376608779)) (node (lf 127005875298439) (lf 118211661586583) (lf 12886237248) (lf 127005875298439)) (node (lf 106114751766673) (lf 129758144512202) (lf 16643981379) (lf 106114751766673))) (node (node (lf 7674638247921714299016) (lf 549471593488007194) (lf 8255266907) (lf 7674638247921714299016)) (node (lf 423355959239458830) (lf 1908873) (lf 95667712540696) (lf 423355959239458830)) (node (lf 129205167038635) (lf 6376054815) (lf 11677491246) (lf 129205167038635)) (node (lf 92487031319405306755432466) (lf 7449960527) (lf 15435874394) (lf 92487031319405306755432466))))) (node (node (node (node (lf 1204359) (lf 133602945163411) (lf 1974385) (lf 16643981413)) (node (lf 14161191059) (lf 35738222026781) (lf 1941693) (lf 14161191059)) (node (lf 10805829775) (lf 129206509461643) (lf 113259898847256) (lf 10805829775)) (node (lf 6862972516324592599178) (lf 63229100089443) (lf 126455514972206) (lf 6862972516324592599178))) (node (node (lf 10268844169) (lf 1499191) (lf 4501537042520553046066) (lf 10268844169)) (node (lf 87421443301523) (lf 1499311) (lf 3187075) (lf 87421443301523)) (node (lf 12953329823) (lf 113813011087502) (lf 14362001436) (lf 12953329823)) (node (lf 61026049777679) (lf 128108608643271) (lf 105565599039546) (lf 61026049777679))) (node (node (lf 1171471) (lf 828762948696850582) (lf 16443662517) (lf 1171471)) (node (lf 7896026202252887867526) (lf 106115557171361) (lf 3162467) (lf 7896026202252887867526)) (node (lf 1482921) (lf 133605092909203) (lf 126454441230366) (lf 1482921)) (node (lf 35737416622097) (lf 16712081641) (lf 128655746220096) (lf 35737416622097))) (node (node (lf 113811198697607) (lf 136902151184553) (lf 4722911483303528431672) (lf 113811198697607)) (node (lf 50029859659787) (lf 15503777927) (lf 113259361976336) (lf 50029859659787)) (node (lf 11879653543) (lf 118211594469526) (lf 1335386) (lf 11879653543)) (node (lf 132503030800529) (lf 13429720636300764741676) (lf 131955220676686) (lf 132503030800529)))) (node (node (node (lf 1335443) (lf 8929043885775664726162) (lf 4722875450107657584688) (lf 136354877866086)) (node (lf 14161240211) (lf 12953559227) (lf 1056879) (lf 14161240211)) (node (lf 18144022470681) (lf 1695823) (lf 128653061865496) (lf 18144022470681)) (node (lf 7315267629) (lf 128658297348258) (lf 136351119769646) (lf 7315267629))) (node (node (lf 5033517067) (lf 531455546046693398) (lf 134706483716275) (lf 5033517067)) (node (lf 118208171548823) (lf 1581121) (lf 3350935) (lf 118208171548823)) (node (lf 12953329809) (lf 16174948559) (lf 16107044892) (lf 12953329809)) (node (lf 495421800352890894) (lf 127558852821158) (lf 12482986042) (lf 495421800352890894))) (node (node (lf 25840603750411) (lf 66524816023607) (lf 8121147495) (lf 25840603750411)) (node (lf 720660063086346376) (lf 581699) (lf 3252619) (lf 720660063086346376)) (node (lf 56628540203047) (lf 5973385299) (lf 136350046027806) (lf 56628540203047)) (node (lf 62126769446953) (lf 1117024664621465768) (lf 13825065027) (lf 62126769446953))) (node (node (lf 7600842271574581174410) (lf 9150449853405433594024) (lf 136905574121656) (lf 7600842271574581174410)) (node (lf 86871821664394) (lf 127008023044231) (lf 128652524994576) (lf 86871821664394)) (node (lf 15637815465) (lf 549490837693284378) (lf 16241279011) (lf 15637815465)) (node (lf 8855234388183685070992) (lf 16175177901) (lf 14362124374) (lf 8855234388183685070992)))) (node (node (node (lf 10134610055) (lf 12416622771) (lf 132506990739664) (lf 133057014022256)) (node (lf 17044108140563) (lf 12953559213) (lf 974959) (lf 17044108140563)) (node (lf 35736342749209) (lf 4058707078566841466894) (lf 10603446300) (lf 35736342749209)) (node (lf 15906218155) (lf 860261) (lf 113261912113206) (lf 15906218155))) (node (node (lf 11476787339) (lf 101717107957927) (lf 134156727894194) (lf 11476787339)) (node (lf 118208171532435) (lf 576496490458316832) (lf 3309861) (lf 118208171532435)) (node (lf 811043) (lf 132505178595473) (lf 95668115193886) (lf 811043)) (node (lf 11879702671) (lf 1908841) (lf 133053390143546) (lf 11879702671))) (node (node (lf 43433863667727) (lf 136901614297269) (lf 7986896983) (lf 43433863667727)) (node (lf 828750302635262088) (lf 1459221260487196738) (lf 9663905808) (lf 828750302635262088)) (node (lf 127004935774343) (lf 4353854988144777773078) (lf 12482723875) (lf 127004935774343)) (node (lf 132503030849705) (lf 130307900334283) (lf 15704342595) (lf 132503030849705))) (node (node (lf 88520417992841) (lf 67624059232307) (lf 8255332459) (lf 88520417992841)) (node (lf 18144022421519) (lf 1630345) (lf 10200776728) (lf 18144022421519)) (node (lf 1400875) (lf 6376087631) (lf 100067235512366) (lf 1400875)) (node (lf 32439284441139) (lf 7584211023) (lf 133055269191766) (lf 32439284441139)))) (node (node (node (lf 13355901063) (lf 12685090997) (lf 1085497268139327664) (lf 13355901063)) (node (lf 47832447000599) (lf 1581215) (lf 8658034801) (lf 47832447000599)) (node (lf 35736342732817) (lf 113813078204559) (lf 12482723868) (lf 35736342732817)) (node (lf 26941189316623) (lf 4353927054535982596166) (lf 128655075131446) (lf 26941189316623))) (node (node (lf 13624500363) (lf 101717107859607) (lf 2007157) (lf 13624500363)) (node (lf 118209782210711) (lf 12953559201) (lf 3350935) (lf 118209782210711)) (node (lf 1859747) (lf 16174948497) (lf 10603749406) (lf 1859747)) (node (lf 792729753094504590) (lf 132506789404841) (lf 117660629778496) (lf 792729753094504590))) (node (node (lf 113811198713999) (lf 106115288703129) (lf 7986667575) (lf 113811198713999)) (node (lf 32437673631771) (lf 15503843527) (lf 100065222246416) (lf 32437673631771)) (node (lf 6715398561535624495238) (lf 14430126278) (lf 13825761358) (lf 6715398561535624495238)) (node (lf 132504104607917) (lf 129758144512170) (lf 117661569302606) (lf 132504104607917))) (node (node (lf 7674638256168252850312) (lf 846779546229620890) (lf 8255266875) (lf 7674638256168252850312)) (node (lf 423355959239426062) (lf 127557309087880) (lf 100065759117336) (lf 423355959239426062)) (node (lf 129204227498123) (lf 6375989279) (lf 113261375242286) (lf 129204227498123)) (node (lf 133602945179827) (lf 7449960495) (lf 15704342618) (lf 133602945179827))))) (node (node (node (node (lf 1335431) (lf 133603213598867) (lf 4722875450107926216784) (lf 128658296356966)) (node (lf 12013723795) (lf 35738221977629) (lf 16376496316) (lf 12013723795)) (node (lf 10671546511) (lf 15705161931) (lf 117657945423896) (lf 10671546511)) (node (lf 8633859947400709554314) (lf 106993846205060452603936802) (lf 128654538260526) (lf 8633859947400709554314))) (node (node (lf 11342585993) (lf 65424767508519) (lf 4501537042520552914994) (lf 11342585993)) (node (lf 100615582834835) (lf 1499295) (lf 3285391) (lf 100615582834835)) (node (lf 106113677861009) (lf 1712209) (lf 737308) (lf 106113677861009)) (node (lf 495422350444281894) (lf 128108608643239) (lf 12482797626) (lf 495422350444281894))) (node (node (lf 25840603766799) (lf 1515577) (lf 16712114357) (lf 25840603766799)) (node (lf 1253401) (lf 106115557105825) (lf 3309923) (lf 1253401)) (node (lf 1482925) (lf 14363025554) (lf 128653464518686) (lf 1482925)) (node (lf 62126769446959) (lf 136905372803241) (lf 131954281152576) (lf 62126769446959))) (node (node (lf 113811198828687) (lf 136902151184537) (lf 4722911483302723125304) (lf 113811198828687)) (node (lf 50031738740763) (lf 127008023109831) (lf 117657408552976) (lf 50031738740763)) (node (lf 12416524455) (lf 66526426882073) (lf 15436374118) (lf 12416524455)) (node (lf 132504104607889) (lf 16175177963) (lf 133054732320846) (lf 132504104607889)))) (node (node (node (lf 89070240874630) (lf 8929061900174174208146) (lf 132507057856721) (lf 131957099724906)) (node (lf 14161436819) (lf 12685107381) (lf 1056863) (lf 14161436819)) (node (lf 18144022470673) (lf 44535523139655) (lf 131951596797976) (lf 18144022470673)) (node (lf 11879686315) (lf 133056343859362) (lf 102266795671606) (lf 11879686315))) (node (node (lf 9597722763) (lf 531455546046595094) (lf 134706483585203) (lf 9597722763)) (node (lf 100615582834823) (lf 35738222010417) (lf 3178789) (lf 100615582834823)) (node (lf 864779649745617040) (lf 14027448465) (lf 16241279004) (lf 864779649745617040)) (node (lf 11879702699) (lf 1044962122311188646) (lf 126456320278586) (lf 11879702699))) (node (node (lf 43432789794827) (lf 66524279136297) (lf 8121147479) (lf 43432789794827)) (node (lf 828750302635278484) (lf 614467) (lf 3342711) (lf 828750302635278484)) (node (lf 127005338443943) (lf 7852433491) (lf 11678277678) (lf 127005338443943)) (node (lf 62126769446929) (lf 1925227) (lf 14362001475) (lf 62126769446929))) (node (node (lf 7600842271574581174406) (lf 9150418326558640242840) (lf 16712106168) (lf 7600842271574581174406)) (node (lf 102265185853586) (lf 1035945575865442438) (lf 131951059927056) (lf 102265185853586)) (node (lf 12416524425) (lf 549490837693218842) (lf 16241680498) (lf 12416524425)) (node (lf 8855301943827497320592) (lf 131957302050988) (lf 126458199326806) (lf 8855301943827497320592)))) (node (node (node (lf 11208351879) (lf 12685058227) (lf 132506990739632) (lf 136355548954736)) (node (lf 17044108140551) (lf 1581243) (lf 974943) (lf 17044108140551)) (node (lf 35736342749201) (lf 4058707078016750108686) (lf 1335324) (lf 35736342749201)) (node (lf 12685025453) (lf 893029) (lf 117659958689846) (lf 12685025453))) (node (node (lf 13624270987) (lf 101717107957911) (lf 134156727763122) (lf 13624270987)) (node (lf 118209782145171) (lf 576496490458251296) (lf 3326245) (lf 118209782145171)) (node (lf 1368227) (lf 1974481) (lf 100066161770526) (lf 1368227)) (node (lf 11745452199) (lf 66528037642343) (lf 136351925076026) (lf 11745452199))) (node (node (lf 113809185431691) (lf 136902151184567) (lf 7986896951) (lf 113809185431691)) (node (lf 1269787) (lf 1630279) (lf 86871082516496) (lf 1269787)) (node (lf 127005875364007) (lf 4353854988144777674774) (lf 12483584058) (lf 127005875364007)) (node (lf 132504104607919) (lf 130307900334251) (lf 16107044931) (lf 132504104607919))) (node (node (lf 97317584773263) (lf 549472143847866394) (lf 8255332443) (lf 97317584773263)) (node (lf 144132232251097102) (lf 1908945) (lf 86871619387416) (lf 144132232251097102)) (node (lf 58827831894059) (lf 6376087583) (lf 102266258800686) (lf 58827831894059)) (node (lf 32439284424723) (lf 7584210991) (lf 136353804124246) (lf 32439284424723)))) (node (node (node (lf 13356032135) (lf 12416622741) (lf 1990771) (lf 13356032135)) (node (lf 30238650327059) (lf 1532087) (lf 8658034753) (lf 30238650327059)) (node (lf 35736342700049) (lf 114363102478534) (lf 12885426204) (lf 35736342700049)) (node (lf 61026184060967) (lf 4353927054535982596134) (lf 131953610063926) (lf 61026184060967))) (node (node (lf 7453250302387237781643) (lf 12282388647) (lf 13724918087123332661300) (lf 7453250302387237781643)) (node (lf 118209782145159) (lf 12953526449) (lf 3293509) (lf 118209782145159)) (node (lf 10773348927599370633250) (lf 1728595) (lf 113260301500446) (lf 10773348927599370633250)) (node (lf 1450033) (lf 16712016103) (lf 12885639232) (lf 1450033))) (node (node (lf 113810124955787) (lf 136902151184565) (lf 113038991888536552793096246) (lf 113810124955787)) (node (lf 50029859676187) (lf 13893165191) (lf 102264245534736) (lf 50029859676187)) (node (lf 8486285992611741450374) (lf 118211594469526) (lf 14362001443) (lf 8486285992611741450374)) (node (lf 132503030833297) (lf 129758144315562) (lf 13825163342) (lf 132503030833297))) (node (node (lf 7674638256168252833928) (lf 1548349) (lf 8255135803) (lf 7674638256168252833928)) (node (lf 423355409148067854) (lf 1663051) (lf 102264782405656) (lf 423355409148067854)) (node (lf 129205167055019) (lf 1712289) (lf 117659421818926) (lf 129205167055019)) (node (lf 133603213615283) (lf 7449927759) (lf 16107044954) (lf 133603213615283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15e21cbc39707c9 0x13821f2c1c9039e 0xf961f284db038e 0x186e1f983f50bc1) (w 0x187619282f10641 0x103230fc44d0739 0xfdc2c2462187ca 0x10042c446238c12)) (q (w 0x6a2311c62307e6 0x71415c4625808e 0x18a607380f88c4f 0xeaa315c1cf0571) (w 0x73c206462d8716 0x18c623f849a8c5f 0x8aa319c3f30935 0x541914635849a))) (q (q (w 0x18e60a681a68c6f 0x14b231dc1c70571 0x2c41b1463d850a 0x11ec23e85ac8163) (w 0x113422785ee8c7f 0xfc41fc86088c83 0x183422c85f68c87 0x39c07d46418c82)) (q (w 0x1634227857e8c8b 0x113c22e85a28c8f 0x17dc22885968c93 0x11442cd46498c92) (w 0x116c306464b889a 0x1882325c64b0b46 0x5dc0d44621876e 0x193e29a85390c9b)))) (q (q (q (w 0x194609d8207001d 0xd8a329c3330645 0xedc1d0465585e2 0x196604c80fc8caf) (w 0x121a32dc2150411 0x105232ec191032a 0x110421b465f87ce 0x198e19883808cc3)) (q (w 0x199614e829b0a69 0xe02333c0ad0199 0xdcc2a14669866e 0x15962b2800e8cd7) (w 0x3a2adc55b001d 0xcac1c045578aae 0x19be173831e8cdb 0x17aa338c66d0bbd))) (q (q (w 0x3ba339c37506f2 0x1772077c0f10012 0x1502078c53f06f6 0x3c6078837d06f2) (w 0x19d62f484510b29 0x19de29b845d0a81 0x17da2a9c553001d 0x19e62de8597049a)) (q (w 0x12e233dc66d0b29 0x7ee25981fb094e 0x16da253c5610291 0x1532259c5ab089e) (w 0x153225cc541089e 0x14fa2b0c53708a2 0x12da33ec54907ea 0x11ba256c13f095a))))) (q (q (q (q (w 0x112c2e444b78882 0x11442e5467f8b96 0x110421a46818b22 0x1a161c583dc8d07) (w 0x1532343c3370a91 0x11c2344c53b093e 0xb6c191468b878a 0x1a3e24f85f68d1b)) (q (w 0x172a348c44108d5 0x17ba349c49d0942 0x162234ac5f30772 0x1a234bc5850772) (w 0x1a66191831f006e 0x18fc2d8847f0bf9 0x19ae33585408c7f 0x19ac1bd83770bd5))) (q (q (w 0x15241f885468cd7 0x15141ff853e8d37 0x14fc1fd85468d3b 0x16bc14285288d3f) (w 0x14bc14285b48d43 0x1a9620185ba8d47 0x3a2a7c54f001d 0xe142a3455d8aba)) (q (w 0xbc420d46a78a96 0x57e09b815e8d53 0x1aae0b281690835 0x1ab620c82f7082d) (w 0x1abe1fc83f30c1d 0x1ac622c84530be9 0x1ace30783fd0b11 0x1acc1fb83f10b0d)))) (q (q (q (w 0xec1ef83908d67 0x1ade17583228d6b 0x9da35cc48f0c4d 0xba419146bb83f2) (w 0x1afe0b581e88d7b 0x1b062cc814d0bf5 0x128a361c1f90461 0x4fc00084af09a2)) (q (w 0x1b1e0e281aa8d8b 0x1b26309824d0b89 0x2365c1c50351 0xc8a251c4a50946) (w 0x94411744a5803a 0x1b3e08582b48d9b 0x144a368c1bf0571 0x1632369c24b049a))) (q (q (w 0x15e236ac5b702ee 0x8ba36bc575049a 0x94423246d9829a 0x1b6e0a681ac88cb) (w 0xf821c7c13d071d 0xae236ec035006e 0x72420646df849a 0x1b8e1f383dc8dc3)) (q (w 0xad2372c43d0849 0x7e411546e7850a 0x1bae126853a8dd3 0x102a376c1f90851) (w 0x126436d440b87c6 0x1bc60a681aa8ddf 0x944379c0990459 0x1bde0fc822c8deb)))))) (q (q (q (q (q (w 0xc8a37cc093045d 0x104c1f746fb865a 0x1bf61dd84148827 0x153a37fc27f056d) (w 0x13ba380c06300ce 0x71c381c589038a 0xf9438147058336 0x1c1e12885ca8e07)) (q (w 0xd8a384c2dd0645 0xb9c192470b85b6 0x1c3e19585ba8e1b 0xc82388c0b706c1) (w 0xb6c18f471380ce 0xee01d830a8e2b 0x16fc1b9870b0b79 0x1c661ba85be8e2f))) (q (q (w 0x16ea38dc4970d99 0x171238bc7190e2e 0x50c0f7471987be 0x12c0d441ef83e2) (w 0x1c760fc842683e3 0x14ec38b81030701 0x102238bc5bf06ee 0x53438d471f876e)) (q (w 0x1c8610a826a8e37 0x16fc1ba870f0e2d 0x1c5e198831e8e1f 0x180a27cc4f9001d) (w 0x1652391c5e906ea 0x1422392c59906ea 0x1772393c50506ea 0x19ce33985df06e6)))) (q (q (q (w 0x16b2394c14d0461 0x1492395c5ab06e6 0x1602396c5eb01c2 0x1422397c57f06e6) (w 0x17fa398c50706e6 0xada399c5f306e6 0xf2c2354735850a 0x1ce602384dc8e6f)) (q (w 0x7ec09f473b8aea 0x1cf623f85fe83f7 0x1cfe1bd809b01f1 0xdb23a0c2030875) (w 0x1d1623f87438682 0x1d1e17b82f10761 0x106a3a4c49f0569 0x39c1b7474b8772))) (q (q (w 0xc0c06f836e8e9b 0xc0c1e9474f88f6 0x1d4e02480fa8ea3 0x13d23aac0dd01f1) (w 0x1a623abc4d3021e 0x126a3acc323002e 0xf9415c475b8806 0x1d7e06f80f88ebb)) (q (w 0xeb23b0c0a301f1 0x126a3b1c153077a 0x3e23b2c58507fe 0xedc30f47678216) (w 0x16142c486230c3f 0x1dae095866c8ed3 0x14d2207c40f08d5 0x188c24d476d8546))))) (q (q (q (q (w 0x1dc607082768edf 0x761ae801d06c1 0x1dce2bf84590935 0x126a232c36708c9) (w 0xdb23bac57508b6 0xbfc1b4477781ce 0xeb40b384708ef3 0x54c1d6477b8782)) (q (w 0xbac1d9477d8782 0x1e061dc846a8eff 0x13ea3c1c0170645 0x15d436b82510256) (w 0x1e1617f83de8daf 0xb523c3c09901f1 0x12418942d5897e 0x1db63b68576897f))) (q (q (w 0xe723a6c47f0e99 0x3843b6478985b2 0xf4184476d81be 0xd723c5c3dd07b6) (w 0xee420a478d85ce 0x1e4606f836c8f1f 0x11ba3c9c24b0571 0x4f41c6479584ae)) (q (w 0x83e09d820e871b 0x58a0aec13702b9 0x4f41c84163826e 0x83609d820c8723) (w 0x6220c2c1390309 0x4e40c341898272 0x58609b8160830f 0x82a108c13b0421)))) (q (q (q (w 0x4ec104420b8276 0x196e09d865a8413 0x1c02381c2ad0e05 0xe6421f405f80be) (w 0xd0e16883428733 0xe221c3c135070d 0xddc3144389826a 0x18861f98620887f)) (q (w 0x1d4a314c13d0d69 0x117424d46b586fa 0x12a625480008e03 0x4fa000c4ab0001) (w 0x12c409f44ab895e 0x4fe25a813e895f 0x131222fc4cf08bd 0x133425744b189a2))) (q (q (w 0x12a626184a8895f 0x216ac4c305a9 0x4dc0074001897a 0x4f609e800e826f) (w 0x3a09cc139001d 0x504007413b8276 0x12d6299800e8283 0x3a25ec567001d)) (q (w 0x15ac00744c38ade 0x133628b800e898b 0x3a267c573001d 0x136400744d18ad2) (w 0x1e0038148801f 0x522005c00b0291 0xb4c1c3400d801a 0xe1e16983888293))))))) (q (q (q (q (q (q (w 0xe1a0a4c3930291 0x114431a43878726 0x13661bd87608713 0x188228bc3770e99) (w 0xe43144533893a 0x159e22886f48073 0x8222b4c3730e89 0xfe424d456b82b6)) (q (w 0x2c003813a8adf 0x1886073873e8ae7 0x126a314c2530dcd 0x17c191463588f6) (w 0x1d16181836880bf 0x1d361a3808f0869 0x13623b0c73f09f5 0xfec31a479781be))) (q (q (w 0x1e6e1fd849a8f33 0xc8c18f80370615 0x1e7e227849a8f3b 0x12fa3d0c76d06dd) (w 0xd40c344bf8652 0x1e9636884188f47 0x2c00680070a9d 0x1ea606f873e8f4f)) (q (w 0x42c09584fb0a32 0x1eb605180fc8f57 0x15fc3d5c7ab0a69 0xe1421147af824a) (w 0x1ece23b849a8f63 0x43c35a47b58896 0x1ee623b87428f6f 0x14d23ddc3f50935)))) (q (q (q (w 0x3841b647918f22 0x1efe3c385748f7b 0x1e2a3d5c1250f55 0x37c07d47c187ce) (w 0x14d428c80490f87 0xdc2a747c589b6 0x1f2623a849a8f8f 0x126a3e5c2470571)) (q (w 0x1d4c26d47cd88f2 0x1f3e225879a8ea7 0x3f23e8c7bb0b11 0x1f2c23747d38136) (w 0x1614229849a8f97 0x1f5e19f83608fab 0x1eea3aec75d0af1 0xda23ddc44b08ee))) (q (q (w 0xcfc3a247d988ee 0x1f7605683608fb7 0xd2a1b4c33f06d1 0x1f7e1b1835d0112) (w 0xeec1d547e185c2 0x1f9617083aa8fc7 0x1f9e17982f10829 0xf6a3f4c0ad06c5)) (q (w 0x111421a47eb8716 0x1f9a3f7c1fd0fdb 0xb841ae47f187ce 0xecc17983ac8fe7) (w 0x65401e81868feb 0x1fe61c5878a8fef 0x832176c2ed06c5 0x1f9c1ae47fb842e))))) (q (q (q (q (w 0x7fc21a47fd87ce 0xfac3d387ff888a 0xb84316878b0786 0x10ac24343c38716) (w 0x241a348018f16 0x1f7a402c3091007 0x24c3eb480785e2 0x202633487d08faf)) (q (w 0x202e23b858d0896 0x1602406c7e10edd 0x1622405c58b1016 0xeec1c747bb8f76) (w 0xf9c32f878b101f 0x11dc3e7858c9023 0x1eea3e7c58b0b02 0x16043e785871022))) (q (q (w 0x162c186880b06fe 0xa5c29947bb8b1a 0xce4178862d0b0a 0xe042c4832705ee) (w 0x11fc23d85770b0e 0x1eec2c0858d1012 0xc0c25f45338cd2 0x18b426d85350b0e)) (q (w 0xd8c17b8339017a 0x16142ba82e10702 0x14cc22684510c8e 0x1604334858907ea) (w 0x197a26dc7bb0b1a 0xfec2c285870776 0x204048453387fe 0x1e9a040c0d301aa)))) (q (q (q (w 0x14cc2c440d58522 0x1e7c2c6453387ea 0x1e7e26d837f0a66 0x136c1bf85330935) (w 0x1f5e3eb836c8f9f 0x24c05e875f0a69 0x16142ba82e106c6 0x15fc3e7844d08a2)) (q (w 0x136c085858d0f3e 0x1e923afc5810a32 0x1c0c15c479f87ce 0xdfc085879f0f9f) (w 0x16043af847b0b0e 0x4942bc82530246 0x136c09084fb0b1a 0x42c09487528f3f))) (q (q (w 0x14d406f84db1013 0x1d842c085190f3e 0x14d406f84db0216 0x1d862c085190f3e) (w 0xf24400828f01a9 0x202e1f3865f0ffa 0x101c264818d072d 0xc0418782d5081a)) (q (w 0xcfc1c1836b0ed2 0x10f41a88437086a 0x15d4101846308ce 0x15ec2c182530f0e) (w 0x13ec24885330216 0x14d428c80df1012 0x202c2c483b70f3e 0xf0c2c284db06fe)))))) (q (q (q (q (q (w 0x11ec2c387610afe 0x16043af847f0aee 0x6362c6830d0f76 0x6342bc812d0ea5) (w 0x16043cf853501be 0x63626d810b0a32 0x57205dc0bb05d9 0xb561d683ab003e)) (q (w 0xeb43bd84710472 0xc061df83aa85db 0x9e2187c3bf0fc9 0x8ec1b1435181ba) (w 0xe5e133847086d7 0x6c0b3823d02b9 0x11b211ec363075e 0x11c21d7c44704aa))) (q (q (w 0x162a11ec2e1047a 0x11ba1e1c5810f66 0x63c3c2440784aa 0x111c0b587a70fb2) (w 0xee43c0841708e2 0x119e3e8834107ce 0x11c2264c25908e1 0xf9c1e3841702d6)) (q (w 0x14ce0c781e889b7 0x160e1ff83f50d2d 0x11540c6847708cd 0x1e9a233c5810b16) (w 0x1d9234bc3eb0796 0x160423b845508ce 0xbcc3ef44678b16 0x1d7e233857f0ea7)))) (q (q (q (w 0xf0a3b0c3370cbd 0x1d7c3b0858907ea 0x114c3f085848787 0x162c233857f0786) (w 0x162c23b879a8787 0x119e1e185810b0e 0x119c22a87e10afd 0x161c1fd87d50b16)) (q (w 0x162c2c084770786 0x119e179835c8787 0xb52203c443080d 0x116c2ba475f8ef6) (w 0x110c0ff84368ecb 0x1e161f684868ed3 0x10ca06ac21d01a9 0xe2c187474d8e9a))) (q (q (w 0x146405e8790861f 0x11ac17983630b02 0x1dd40c683c30882 0x16142c18467067e) (w 0xf0c220846b077e 0x16142c18773031a 0xf0c220846b077e 0xc0604583831a)) (q (w 0x2341a380ed06c6 0x10dc1eb827d0546 0x101c10a843504c2 0x15dc06a84870d2e) (w 0x1cdc237858308fe 0x1104235858105e6 0x1e6a203c18d0786 0x11ec21a82330eca))))) (q (q (q (q (w 0x16042038587071a 0x11ac1df858508de 0x6360c683c30882 0xd8a1e1c1950309) (w 0x153a203c2e90c6e 0x121a2c1c05900ae 0x1f1c191463787d6 0x1a5e173866f080e)) (q (w 0xb9c34b808906c5 0xb6c3ef46978f1a 0x1dce01a83208ecb 0x16123bac30507c2) (w 0xbcc18f456f8ade 0x1e6e18283208f23 0x1c422a7c5830a9e 0xdac2bf4711868a))) (q (q (w 0x116c22c82f30aea 0xdae235846f0b0a 0xd8238ac32d0e29 0x5ac20d479f868a) (w 0x1eee051843e8f67 0x8223e3c2db0f39 0xf9c35647d1842e 0x1f961df846a8fab)) (q (w 0x56e0ad82eb0761 0xb9c1b180890f19 0x153c2c186bc9013 0x109e21e84268a9f) (w 0xf042c1c26908e1 0xc0616e83008783 0xc8a35ec25b0555 0xd041aa480b85be)))) (q (q (q (w 0xb6c1a2835c9027 0x1de63bc831e902b 0x107c22a87650afd 0x541a5835e902f) (w 0xd2e16d8699000a 0x206616d84070d31 0x17e16d881500be 0xb7423882390761)) (q (w 0x11742c283bf0aea 0x8e62bf84590c8e 0x203240dc2db06b9 0x162c40b858108ee) (w 0x1de2406c18d0afa 0xd0424d862305ba 0x160423b880d0afe 0x15f4195858b102e))) (q (q (w 0xd2c2bf4779831a 0x63c0f487ab024a 0xe3c19183dd00ee 0xeec1e482f30832) (w 0xe042c0876107ce 0x6342be87790656 0x1e7416e856e8697 0x11dc40b834b0b0e)) (q (w 0x6342be832b0b16 0xdac24d434b8b02 0x110423583bf0c46 0x1a5c2c2436b8696) (w 0x16162c68647089a 0xc7c3b682ff06dd 0xcac28c858105ba 0x17a323c18d0afa)))))))) (q (q (q (q (q (q (q (w 0x1dba02fc8150a9e 0xcac1b585850c8e 0x121a1b5c18d0afa 0xbcc06a831f07aa) (w 0x11bc23587370e9a 0x14d206ac05f0882 0x15d428c85810f2e 0x494091875c8a9f)) (q (w 0x3542c686d70a9e 0xdac23f8577053e 0xd2c2c0805f0afe 0xcac1c0810b0b12) (w 0x126a02fc18d0afa 0x1e7423d82db0472 0x160402f85870d66 0x17e0c6857d0656))) (q (q (w 0xf74076842d04f9 0x63c0028577090e 0x7a434c847f032e 0xc1416181050f42) (w 0x1c5c191807705fe 0xf9c1e482f30832 0x14641c085810ec2 0x15f4195834b00be)) (q (w 0x8e42b7405f831a 0x1e7423d82db05ba 0xcac2c0805f0b0e 0x11ba02fc18d0afa) (w 0x111c23940d5888e 0x49409687c4831b 0x15a211cc3810216 0xb04238434b81c2)))) (q (q (q (w 0x15f411c858086d7 0x153e02f84a10af2 0x15d42c581f90de5 0x15dc12384fb0882) (w 0x11c41cb846b0532 0xbdc2458665052e 0x12842c685790a9e 0x153e02f8589093a)) (q (w 0x10542b7c48108d5 0x11142434577878a 0x127c11c85788b0b 0x15f42c085770b1a) (w 0x153c19b854f00be 0x153e1a087d88473 0x19b42c087650f5d 0x95c3df45878472))) (q (q (w 0x37c2c3844108de 0x4ac09284fb0a6a 0x8e4336810b0b02 0x15dc2c445198a32) (w 0x17c28c85790942 0x4b440c87ae8a33 0x163424f8579024a 0x19b42c0805f0a32)) (q (w 0x17e11c832b0472 0x4da11cc199090d 0xd8a28cc01b0112 0x11ec2ce458785d2) (w 0x16741fd85948b13 0x191e12985a28b1b 0x6a234bc38b07c1 0x71c15b46d780aa))))) (q (q (q (q (w 0x38c07284a88ebb 0x7040e1813e81c7 0x4fe22987cc81cb 0x1c006800b0aa5) (w 0x154e1ff85948383 0xc8a3b6c2a90a6d 0x5a40b0476f80ce 0x1de60cb841882c3)) (q (w 0xdba3d0c4551025 0xddc07d47ab8606 0x5dc1e847af81be 0xba402c83228f7f) (w 0x1f3610d820c8f8b 0xd8a406c2530c75 0xf4a409c35d0a32 0x74c35643d382ee))) (q (q (w 0x206612586b8902f 0x4ea40ec24b0569 0x86c104481f810e 0x2072410c43b0866) (w 0x5a40ae481d850a 0x1cd21d5c3ab0766 0x125c1174735823a 0x208e17083aa892f)) (q (w 0xf0e1f083c307b5 0xae2412c2e70765 0x52c3a348278cf2 0x20ae0e481a69053) (w 0x1e4a416c1c909bd 0xb9c1b1482f838e 0xb4c1c986c49063 0x5341c2839e8727)))) (q (q (q (w 0x20ce17983628d8b 0x9aa41ac04b0355 0x11bc39b821d058a 0x5c00c83b2858b) (w 0x1bee16f86fa906f 0x1cc241cc3b90759 0x48438784e91032 0x206608581250246)) (q (w 0x1b3241dc3330701 0xa7433546cd813a 0x123c39a8526907b 0x1c3c151872b0392) (w 0xccc39984e9107a 0x19cc1b9866b0662 0xdcc33588190702 0x1cce0e282b68e57))) (q (q (w 0x19ac39582a70b31 0xaa4335472b86e6 0x1052395c72b0e5e 0xa44243472f878a) (w 0x196c10a857307d6 0x10cc047846f0e6e 0x18ba40cc441086a 0x18be1fa84a10652)) (q (w 0x20fe025805509ad 0x20fc29f804709c9 0x2106194840c907f 0x14b2421c05501f9) (w 0x21162d9854901ba 0x130a423c3e907b9 0x155a424c00b000e 0x212e006800b000e)))))) (q (q (q (q (q (w 0x34003800b0969 0x213e2248486909b 0x1c005800d0ab5 0x214e1c583b290a3) (w 0x21562e182d90b79 0x213a42bc38b0759 0x205a42cc29107d6 0xfac1ee485b87da)) (q (w 0x1ab242fc17910bb 0xcdc20d486187d2 0x21961f3841690c7 0x121a433c441090d) (w 0x7406043ef87de 0x5e4423401d86c2 0x21ae193838090d3 0x12d2436c3f70819))) (q (q (w 0x10d2437c05700b2 0x1c7a438c221042a 0xe3a38fc401038e 0x11dc2a14873885a) (w 0xefc17648758a96 0x21e61dc841690ef 0x1ef23bcc3ed0ef1 0xa3c24347bd88fe)) (q (w 0xf1420d487b888e 0x21f4208846a90fb 0x103e223887b081e 0x106c240816b08e5) (w 0x101434383c7082a 0x11ce35384248823 0x103e20784111099 0x14dc2a281f908e5)))) (q (q (q (w 0xe440b38259075a 0x10f41e384db08e2 0x14e4220854b08f2 0x96429b440f881e) (w 0x152c207845708e2 0x103e39b83c70882 0x11aa208c09d0ded 0xf9c2434473888e)) (q (w 0x1a9e1a087bc8d0f 0x103c42683c508e5 0x11ce41f81a8881f 0x152424e83f70935) (w 0x22061ba863090ff 0xb741c583d90f15 0x201424084329107 0x220c1ee82dd05c2))) (q (q (w 0x6fc03d48058716 0x100c0d681a7107e 0x1b740c080310a6a 0x20141f081750a7e) (w 0x52c16e82f505e2 0x13da018c38b0fea 0x146404280d108ca 0x14dc1e182070876)) (q (w 0x12740b38153029e 0xf9c2228549109a 0xe2c1f087eb032a 0xc425a874d087a) (w 0xbd43fa85410972 0x153440282e105ca 0x197434240318716 0x7f43be884d07d6))))) (q (q (q (q (w 0xe2c2208819086a 0x2132018c031029f 0x6040be83ab0fde 0xe2c1d981690006) (w 0x6120bec0310c5a 0x23c0ff84b502b2 0x6b62228433086a 0xecc0b48195109a)) (q (w 0x5f4018862d0716 0xecc0a381ac85cb 0x6b60be80310716 0xeaa232c56b0969) (w 0xecc2328005040a 0x153443f853488cb 0x11041a284b90cd6 0x10ec2a1847f086a))) (q (q (w 0x14e40be817908ca 0x5a40d6884d02f6 0xc4316838b0766 0x1ec41584d688cb) (w 0xbdc17d84b5106e 0x1ab42a4846507ee 0x63c0c981790a6a 0x5f417281ad109a)) (q (w 0xecc0b4814b02ea 0x1ee018862d0716 0x34427b82510455 0x52c0cd83ab0036) (w 0x22020bec5370766 0xc142a1853f0cfa 0x5f429a8159096a 0x85410c85610a72)))) (q (q (q (w 0x10d40f981fd03fe 0x213424e82fb088a 0xf9c1f5854d0a92 0x18b41d98169029e) (w 0x1ec1ee83e10062 0xfac426414f8716 0xecc0b4820102fb 0x1ec1ee80310c5a)) (q (w 0x5f20a7c14f0716 0xf740a78435088a 0x18b41d9816900f6 0xd8a018c38b0062) (w 0x4941c0407b8486 0x10bc047820e829f 0xc42a5417d8436 0x112c0d6c5450327))) (q (q (w 0xc2c30e41fd889a 0xb9608687868487 0xbee14f82a70a71 0x702217c2f708e1) (w 0x1662232c1db03c2 0x1cec14b858f0c8a 0x119414d829d0a6e 0x1464087851a8a33)) (q (w 0x119426e829d0a6e 0x14661bb859888cb 0x7b229ac2c30701 0xa6c29a83370672) (w 0x14642328147028a 0x1652232c29d0a6e 0x24c07f451980aa 0x15ae1fe849a8a6b))))))) (q (q (q (q (q (q (w 0x1caa326c3fd0c99 0x664209472b86a6 0x119614c84648827 0x15ca02dc05b10dd) (w 0xcb43974573801a 0x1e1e1b987a08efb 0x19123a7c3750e9d 0x4343d4464586ee)) (q (w 0x1ea61bd87ac8f43 0x216209ac1350725 0xfd44204393828e 0x1efe23e87be8f5b) (w 0x1ee238fc49d0e3d 0xdf425f47b986e6 0x20161b98370897f 0x1e921bdc37b0fa5))) (q (q (w 0xc03747d3893e 0xff43df406d80da 0x1efe250882e80df 0x1e623a8c3fb0ea1) (w 0xfd425f479986ea 0xdce1b9854e897f 0x1f222a7c4a10c75 0x76443147c988aa)) (q (w 0x187e1f9861e9057 0x58600f83a902c1 0xea619082ff1009 0xf741ed803d0309) (w 0xf40c78184905f 0x2012420c6850fd6 0x18425a48058682 0x1a9c2df406580ca)))) (q (q (q (w 0x2c00684ce8d4f 0xc0c38c44cf800e 0xc1430e471985fe 0x21be224878490b3) (w 0x4f23d6c3b70f59 0x21fe003800b001a 0x179a09bc00d026d 0x1e42440c4f10652)) (q (w 0x364000479185ee 0x72426b488381b6 0x221e1f98544910b 0x22262a580310a8d) (w 0x1d7a445c25f10fd 0x40c385475f8772 0x13dc398888d8702 0x1c9c195850906ee))) (q (q (w 0x2c00684f88e63 0x1c268488f800e 0x4e2448c00d0016 0x1572449c00d000e) (w 0x1576006800b000e 0x22562f0814d0b29 0x181a44bc3c708e1 0x149a44cc40107fa)) (q (w 0x3ec322889b81ba 0x1be1c2806e913b 0x1e9a1c2c3b905a9 0x11c0d547a78536) (w 0x11b6220846c913f 0x1aea450c47d04f1 0x39c44d46bb88f2 0x228e18185169137))))) (q (q (q (q (w 0x99412f83ed0f4d 0xa5c42548a58d16 0x66c16a84bd00de 0x1a0c26183c5114a) (w 0x15cc00680071122 0xf9c1f6887f0016 0x99412b825f07c6 0x53437448a58d16)) (q (w 0x212414b884b08b6 0x91c09d84bd0d06 0x99443f82570382 0x97c003868b04be) (w 0x994005868b04ca 0x97c006868b04be 0x66c1c2868b04ca 0x97c132887f04ae))) (q (q (w 0x99412f87a70d16 0x11a43c242578d16 0xa540ee868b082e 0x179a12bc8a504ae) (w 0x11d42d844178096 0x116c30547a788f2 0x28c04c8506914b 0x53422d83a0914f)) (q (w 0x7e422b822c9153 0x163c0bb859c9157 0x1be03785fa915b 0x22be07080e70a29) (w 0x22c61ba83770a7d 0x165a459c0df0a39 0x22d645384fd0136 0x12f245bc00b001d)))) (q (q (q (w 0x22e6005800d000e 0x1bc2424c00d1091 0x16bc29c86f1808e 0x11c32648bb89be) (w 0x168c0a6860c917b 0x230619a841a917f 0x8ba461c37d062d 0x37417248c58146)) (q (w 0x94c08a854e918f 0x21760bd885c9193 0xad2465c2d91185 0x6aa466c24b022a) (w 0x3f2467c40300aa 0x11c07e48d18222 0x1c761a0871c91a7 0x235622b845d0be9))) (q (q (w 0xf9638283e50b8d 0x1c1620183fd0bc5 0x185a46bc16b03d5 0x157246cc4a1093e) (w 0xd8246dc26104d2 0xffc18a48dd810e 0x4841c048df85b2 0x238e23f836e91c3)) (q (w 0x2396073804701f5 0x15fc27388bd0a81 0x6fc0eb81e7024a 0x239e0228644917b) (w 0xaca0acc1590efd 0x16435b477f848e 0x23ae0df86de91d3 0x23b62fb86790e91)))))) (q (q (q (q (q (w 0x1492367c6cf0701 0xcf420c48ef81ba 0x23ce085838091e3 0x10ea47ac1110a49) (w 0x97c23748f7868e 0x1cb413b48f98886 0x23ee19c83808e5b 0xad247ec0a10945)) (q (w 0xef443248ff8452 0x240e24f86de9203 0x19e2482c49f0935 0x24261238907896e) (w 0x1cda485c4a10571 0x1104476490d8882 0x17ac33587bc91db 0xa144768437067e))) (q (q (w 0x23b62de85ab0a4a 0x225a1a7c34f0731 0x11e413b439984d2 0x7e447685f484ef) (w 0x225e2cb85ab03e6 0x7541e2818d094d 0x91c33c85f303a6 0x6fc15b82b10942)) (q (w 0x9dc2fa418d8b7a 0xad41238679096e 0x218a13bc0dd0b7a 0x12842fb85f3078a) (w 0x14940c68277093e 0x14920c6c5410b7a 0x16f40c68277850a 0x150447a85ab112e)))) (q (q (q (w 0x165a0c6c2a90b7a 0x129a44bc50705ca 0xa6c0c648ed852a 0x11c2487c2ab031b) (w 0xcf41c04911877e 0x17cc27381231227 0x8ba48ac1c7038a 0x22d41164917916a)) (q (w 0x67c24a86e89233 0x17cc34a88c0833f 0x1ba604f88fc8d2b 0x139c47ec12d1075) (w 0xf9c42086ac9237 0xff42f985f1123b 0x247e0c6857f07ee 0x524212834f0851))) (q (q (w 0x12ac25684b10996 0xd3e1c588188293 0x23b2214c29d0a81 0x13425444ad8526) (w 0x23c10444a980a2 0x132e1f384188963 0x132a476c4011209 0x7142f984e7067a)) (q (w 0x17c415981bf038e 0x48c1c04921893e 0x173c25485411247 0x139c19e86ef0abe) (w 0x71c0e280e50be6 0x7dc49081770566 0x127c2af85ed03ea 0x9dc0a6822b11da))))) (q (q (q (q (w 0xcf41dd841a81cb 0x7142f984e703eb 0x127c15981bf038e 0x16f433c80e50bde) (w 0x6342bf85f70c92 0x1502072c5ab0b2e 0x9dc07241f7916a 0x17ba072c5ab0b7a)) (q (w 0x6342bf8401123e 0x12b42c284a68953 0xf9c3ea81dd03c6 0x17b641e849a8abf) (w 0x1504078876b1169 0x12742f646ef853a 0x157e2fa855f0be6 0x165a41ec12b0cd1))) (q (q (w 0x20f43248429122e 0x106c45e866891db 0x5342f783370776 0x17b424e85f311da) (w 0x19242fb855f0be2 0x126a2afc59703f2 0xa742f980f1093a 0x944283876b107a)) (q (w 0x17d4254855f0bdb 0x15fc2cb85ab03f2 0x39432485f7031a 0x8b4377849a8abf) (w 0x24642cb46ef8b2e 0x12742f9883d0852 0x165c25485ed0dde 0x157c07286490bee)))) (q (q (q (w 0x23bc44b85248853 0x126420185dd0ed6 0x1dac2b385068933 0x1aea254c54101e2) (w 0x165c2fa854111de 0x121c1c186e48a4b 0x5dc2f883e70dc6 0x149413f827b02ea)) (q (w 0x12a424d849d0be6 0x165c2a0849911de 0x12662fa86490bee 0x1262254c3310835) (w 0x1d6a24cc57f053a 0x1262078c5dd01e2 0x16ac072855f0852 0xbdc1c040e5831a))) (q (q (w 0x1104090846b0853 0x149619e84e68933 0xac4085811f0702 0x141c15984a10be6) (w 0x16ac13b89090932 0x16f4072890f122a 0x1cb2158c18d0afe 0xac42fa81f904ee)) (q (w 0x9de2cb85ab0b7a 0xfac3a687e50719 0x99425684a710ce 0x39425b844104be) (w 0x10bc1c0426584ee 0x4ac24cc2670563 0x11c08980f6895b 0x141c45a80f11236))))))))) (q (q (q (q (q (q (q (q (w 0x3c62a088ef095a 0x1bdc12387670561 0x3c424784ad116a 0xa742cb854111de) (w 0x9dc13285f511aa 0x15fc2cb85ab01ca 0x11fc2f540e5831a 0x238a072c5ab01ca)) (q (w 0x6641ef40f18606 0x24c21f40f7831e 0x88410e8486831b 0x99622585f4843b) (w 0x1bf213bc38b0fdd 0xcec20d42b18676 0x141e22383ee891f 0xe022afc25b1221))) (q (q (w 0x15432245678252 0x71c34a84e68bdb 0xc8417f85168d2b 0x11c2ee84e70666) (w 0x19142bf804500aa 0x16ac1538541054a 0x39228bc5eb01ca 0x145c47a8541054e)) (q (w 0x1abc30345178b7a 0xfec2f345ab8c86 0x115430c46438c22 0x7cc1c446af889e) (w 0x1b7e0e286de8dcb 0xd62377c3fd0f91 0x221a396c2cd05a2 0x1d9e34d85490062)))) (q (q (q (w 0x1fbe34f80310d39 0x11c2218c4311031 0x109c23748878796 0x225e1f885fe884f) (w 0x22f61fd83f10bc9 0x100c471c4010bc1 0x38e02880e291db 0x23be22e84590b35)) (q (w 0x1d6e24d875b11c5 0xcd41e381e50835 0x146628c853691c7 0x191e369864709f9) (w 0x1b4e36987070a01 0xd4c45a809d09ed 0x211e0bd88468e0f 0x242602f87050935))) (q (q (w 0x11ba449c00b1125 0x1d32487c44704c2 0x11ec30849158882 0x93431d491788ee) (w 0x178c23a85e69233 0x247e3d4859e9237 0x24862ef847b0bc5 0x7c2492c6350b89)) (q (w 0xfdc2f241f1838a 0x93426e49278806 0x12c270492989e6 0x1e642a3492b8b76) (w 0x24be02a87ae925b 0x147a498c5490a5a 0x37c2ff49338f5e 0x1ebc29849358a5a))))) (q (q (q (q (w 0x12ac14382b4926f 0x1e642ea44a38946 0x37426c49398ba2 0x177c07085229277) (w 0x1dc61428770927b 0x16fa49fc0470c89 0xee423849418c8a 0x17ac05185989287)) (q (w 0x17f423a8600928b 0x140764917922e 0x3445b49478006 0x86c2b948b7800e) (w 0x252e073858e9293 0x233a36ac6d50c25 0xef420d4227844e 0x253e22585e6929b))) (q (q (w 0x24624a8c5ed0bd1 0x12843ae4919893e 0x1abc13285f692a7 0x1abe05384b484cb) (w 0x6b622d84570359 0x110e130844308dd 0x2556307847b0bfd 0x255e2ca824d0bd1)) (q (w 0x23bc2f7845b0b2d 0x1c00684cc91df 0x115430549598016 0x1512358c6b10bde) (w 0x13124adc54d089a 0x25760058007001a 0x196a4afc3e70a91 0x196e2198435011e)))) (q (q (q (w 0x16924b0c6810935 0x63c449496388f2 0x3422b84c292cb 0x130e0e080070016) (w 0x259e2a584570a6d 0x25a622b84530b35 0x22964b488a50b41 0x25ae2fa84750be1)) (q (w 0x12fa4b6c29510dd 0x239427644bf8606 0x126a472c5b10a8e 0xa4c43f496f8c96) (w 0x11442cc4971852a 0x11f429c49738c06 0xa4c1f749758a8e 0x11ec3014977828e))) (q (q (w 0x11ec2fd49798c26 0x2216442854892f7 0x1ad247bc57311ed 0x51c0f6497d81ba) (w 0x15429c497f828a 0x20b42d949818b52 0x260e23c854a905b 0x16b20d6c1ad0a6d)) (q (w 0x150a4c2c51d0f5e 0x17a24c3c53908fe 0x23942fe4989889e 0x262e08787ae91cb) (w 0x11fc2da498d808e 0x11e4300498f88ee 0x13fa4c7c98f0b5a 0x185a4c8c50908fe)))))) (q (q (q (q (q (w 0x142a4c9c59f08a2 0x14424cac4fd08b6 0x163a4cbc50908ee 0x23da4ccc59908fe) (w 0x159247bc00d10fe 0x266e006800b000e 0x1eaa1bdc05506f5 0x95406a47ab88f6)) (q (w 0x26264c485dc933b 0x267e2f584590bf5 0x2686301844f0bd5 0x268e2f9844f0c2d) (w 0x26962d4843f0bbd 0x26924d3c5730d05 0x51c4b649a59086 0x26a61f3882e92db))) (q (q (w 0x26ae2d7844d0b6d 0x11c27480e709bd 0x182a4d6c0fd01f2 0x18624d7c44b089a) (w 0x26be4d7860d08a6 0x17a24d8c44b0c2d 0x114c2f3494f929e 0x60c1f049b38bc2)) (q (w 0x2c00381368307 0x8e611c83ee826f 0x177a31bc2950c6d 0x16ca4dac5a908fe) (w 0x86c107473d8e7a 0x11262248636841f 0x57a4dbc19903d9 0x10fc293401f803e)))) (q (q (q (w 0x11542a049b98eaa 0x17ec22686029377 0x26fe2268612937b 0x2706279804b0bd1) (w 0x19220bc41709e1 0x66c1f2406580ce 0x1c1e112870687cb 0x25b21bcc37911bd)) (q (w 0x51c22448df84ae 0x1d4623d87508893 0x21ba462c45d1189 0x1144366486f828e) (w 0x25b623b871c8d9b 0x7c22b5c47d0ad5 0x45c46941f18806 0x270e20181a891a7))) (q (q (w 0x1a9a4e2c37d1085 0xdd43d546a78e1e 0x25b622e896c8f57 0x224a36fc49f0dbd) (w 0x113c27949c7832a 0x11fc27449c989ce 0x44c26a49cb89be 0x1d5e3ab84f6939b)) (q (w 0x273e2a4810d0a59 0x27363ab810d1399 0x10ea4e8c32906f1 0x1cb42e749d38112) (w 0x14a407085fa93ab 0x18241ff85e493af 0xfe42d7461b8c36 0xfe429549d98b62))))) (q (q (q (q (w 0xfe42fe49db8a52 0x11c27649dd8bf6 0x273e4e7850e93bf 0x18920d8c1b10641) (w 0xb841b141c98392 0x278e1fd85e093c3 0x17ea327c64f0a8d 0x135a4f2c5af08fe)) (q (w 0x27343ab85150232 0x2564086884c8eaf 0x223e3ab81db111e 0x27362d983f30b5d) (w 0x150a4c1c9830a71 0x26e24f3c8af1136 0xfcc30649e98126 0x94c2a749eb8c2e))) (q (q (w 0x27be23d85be93db 0x27c62f384770bbd 0x177a055c0ab0d5d 0x1e6a357c5a90c62) (w 0x11fc2b2479b80ae 0xa9c2a449f38aae 0x169423f85be93eb 0x1dce01e877293ef)) (q (w 0x12f625e83f909a1 0x21ba268c32d0f8d 0x6464d486e30322 0x27e609e81390dc5) (w 0x263a4fdc3e9102d 0x1ec42e249fd853e 0xbd406849ff8b86 0x215642a85ba85eb)))) (q (q (q (w 0x178a4f1c9e30c0d 0x278e4f183f907fe 0x28062a283f90a8d 0x22e045808d0875) (w 0x19aa501c31b0611 0xdf42ef4a05854e 0xa9c1bec8b10a86 0x281e05f85869163)) (q (w 0xdf2504c1150a09 0x161e50280bf0b0e 0x282e2fd83750bc1 0x13a22c3c2a70b0d) (w 0x90421d4a0d86ea 0x12d41bb85648483 0x283e195831e86ef 0x283a508c0370645))) (q (q (w 0xd6c5088a0f86b6 0xddc1be8a138656 0x281405e8587016e 0x283c40d42418482) (w 0xdf4120838d060a 0x2f42c380b706ee 0x906502870b140a 0x142c35082530565)) (q (w 0x90612088b0941f 0xdf250ac02b05f9 0x90450bc66b0eca 0x284c1bb4241854e) (w 0xc144fc437786ba 0x28660bf81e89427 0x2024409813d1049 0xc8c01b880985ce))))))) (q (q (q (q (q (q (w 0x161c33782e71027 0x1022120ca050482 0xdd42c04587838e 0x283427243758afa) (w 0x90612088b08b03 0xa9c120832b06f9 0x7de38381f68483 0x1aac0d9801302b9)) (q (w 0xeec20d83b105fa 0x32c0b7826a8367 0xbf4238846b0442 0x90416e83bf06d6) (w 0x101c1bb46ab8702 0x285c16d88150e16 0xdf4195837d0cd6 0x32606484b686ef))) (q (q (w 0x19321bec2530fa5 0x474269464d8096 0x53e0a783768cd7 0xddc12088e10c8d) (w 0x1352383c14f0e1e 0x1e7a412c11b023e 0x19ac27a48b1816a 0x13bc08f850e8cd7)) (q (w 0x28360818360940b 0xdda50bc2a301c9 0xdd250dc0e50546 0x160408582a90d72) (w 0xe042c0c3770246 0x53e383814f0e1e 0x5dc0f8893d1141 0x22340a746b9850a)))) (q (q (q (w 0xddc1208a1706ee 0x40c419414f8e56 0xae2446c3770e0f 0x1c8421a4a178c8e) (w 0x19ca390c46f0e6e 0x53c220846b111a 0xe341ea831e911b 0x1c8424386ab05e6)) (q (w 0x484092846b058a 0x53c220824106ee 0x92c2c0414f911a 0x49438782410e4a) (w 0x16061bb81210e62 0x137c2d4862f0b65 0x16040a787648c5f 0x53e120872b1436))) (q (q (w 0x10540b6818f1431 0xe022c0c41907ba 0x20a424b414f829e 0x1954049871b1416) (w 0x1c94128814f0ce6 0xaa41ba42418482 0xbc43f487270482 0x1c8c0a7867306ee)) (q (w 0x201c17b86908483 0x906339814f0482 0x53e120832b029d 0x3a607480eb0989) (w 0x3ae0e7811d0571 0x242120c2a30b65 0x87e06680d3043e 0x1472128c8250cd5))))) (q (q (q (q (w 0x16721bac4ff0236 0x53c24d437788a2 0x1642335c705092f 0xfd430746738da6) (w 0x5dc4e146ab917a 0x6400a83628e1f 0x1c8e0a789b88e37 0x1352392c9e906c1)) (q (w 0x13a2393c1170222 0x53c31880fd0092 0x150c496853e8e57 0x53c39586ae8e63) (w 0x1dde0a787768e57 0x20962f4844d0bc1 0x2582414c14f0e89 0x25cc24d488d829e))) (q (q (w 0x150c0888526925b 0x1404086853a92c3 0x45427a49b98a3e 0xdde1bb86129387) (w 0x17124f4c7bd0a55 0x1b5a505c5bb07f6 0x77c4cd46d782ee 0xffc2e14a1983ca)) (q (w 0xda41b04a1b8b76 0x1c1414d805e943b 0x116c2cc4a1f829e 0x13261e384c89443) (w 0x288e2e5844d0b85 0x1aae45e86ab0bc5 0x22f62b088a306ed 0x8221b4c3690fe5)))) (q (q (q (w 0x116c2ca4a25868a 0x15444e4a278bc2 0x10d412f8a249453 0x1e563ca846f0866) (w 0x2896304845b0b3d 0x17a4e1c1111385 0x11343044a2b8552 0x28be153864a945b)) (q (w 0x126a518c7450a8d 0x116c24b4a33944e 0x288651085fa946b 0x178c14281771141) (w 0x22862dd893d0a46 0x28de1c0810313c1 0x27a60a7879913d1 0x22c41b080bd1041))) (q (q (w 0x13ac0e28a0e9473 0x7c42794a0f8c1a 0x17c507844d0daa 0x7c6511814f04e6) (w 0x149c2fe86b909d1 0x7c435cc9e90b7e 0x28dc1c68a39067e 0x17c45083810246)) (q (w 0x23840a782730552 0x228451541f1866e 0x20a41bb46d5829e 0x2f435c837792e6) (w 0xb8419f805f06c6 0x9cc31f87f30552 0x18fc24d46b9829e 0x14c24f4c14f04e6)))))) (q (q (q (q (q (w 0x1a863508285089a 0x27a2507c14f06d9 0x48c36a86b9145e 0xddc4f446b98d56) (w 0xdde35582730c7e 0xd7405e833f0daa 0x1ae41c082f10caa 0x238417887e88d73)) (q (w 0x7c60f886b88dab 0x17c46682a50b29 0x141429f88a1050a 0x1ae60a785bb0a46) (w 0xeec170807905f9 0x28a402f407983ea 0x53c325895b054a 0x7d44f189e883eb))) (q (q (w 0xcdc09786b900f2 0x6ca03cc6690216 0xeec17083b100f6 0x20943eb872a8367) (w 0x9cc2ef893d0a7e 0x7d424d46b9829e 0x4a40d989e30d72 0xcdc334810b00f2)) (q (w 0x53c0f882730c7e 0x177c21f853e80f3 0x1cae45e897283eb 0x53c1b6c8af06d9) (w 0x1f5c42185428faf 0x27a439582a500be 0xcfc1b1809303ea 0x9cc31f87f305c2)))) (q (q (q (w 0x14123f4c14f0d56 0x16ec2f485230c52 0x210e4df86068c53 0x226c42187ab1379) (w 0x18a4421c9e912b6 0x1d5a314c6ab0fd2 0x18a408587e991f6 0x7d439589e88c53)) (q (w 0xb841b180930166 0x18fc42186b883eb 0xce42b346b984e6 0x7d60fa86b88e57) (w 0x16ec29f811709c9 0x2cc19f83770d73 0xe04178865506ba 0x18a439581f50216))) (q (q (w 0x1e60f880790d56 0x7c62dd849f0bd1 0x14c430980e101e1 0x147a078c14f093e) (w 0x3c60a780f10f7a 0x7d6301849f0b7d 0xe34078833f1471 0x3c61398337146e)) (q (w 0xdde34988d90b8d 0x17a314c18d1065 0x2c2349c14f0bda 0xfc1a2813b05c6) (w 0x6bc0da8433086a 0x218c021812f0902 0x1a4c42d882b082a 0x3bc344838d0c52))))) (q (q (q (q (w 0x19a407881b30216 0x7c40fa8377066e 0xfe183827300f2 0xd8441080870875) (w 0x53c3bb8a308087 0x3be0a780f880f3 0x208a078ca2d0c2d 0xe2c05d82a9054e)) (q (w 0x19a438387608177 0xaa43ad805e81f3 0x53c01f80bb08fe 0x4ec07c83768277) (w 0x6341b1413b807e 0x126a018c03105c2 0x11fc3b086290fde 0x53c318418d829e))) (q (q (w 0xc40c6861a85c7 0x63609d803f05c6 0xddc34486290ec1 0x4ee01f813b031a) (w 0x2ee01f80bb145d 0x1c920c6c47f141d 0x18a60a7818d067e 0x256a318c2730d41)) (q (w 0x2ec45780310c52 0x1422018c03f0276 0x1b542ff805f101a 0x2ee0a780f90552) (w 0xd8c09dc09301dd 0x1ad44e5462985c2 0x1b9c12989910e56 0x17ec1ff844d092e)))) (q (q (q (w 0x2ec2a1889b0c52 0x180c2df81f50a4e 0xfc13980310bbe 0x2ee457818c8063) (w 0x1dda0c6c1bf0dfd 0x1c1e19f86a188fe 0xe0417b82f10c59 0x11fc05e896e8e4b)) (q (w 0x53c08583810caa 0xbc41ae833f06da 0x19a4392861b0702 0x11fc018810b007e) (w 0x19a41bb4655829e 0xce408e84e88e4b 0x19542df83810a4e 0xc6018810b0e4a))) (q (q (w 0x32421a82370e41 0xbdc419838d0702 0x110423584b7077e 0x149c3aa8542846f) (w 0x24c08581030176 0x11ac17b88330702 0x119c19f814f0882 0xc6018844108d6)) (q (w 0xdb205dc3370365 0xdb60a782730c7e 0x19562f4849d0bc9 0x1c96309849d0c1d) (w 0x1d6e301849d0bfd 0x1d6a3bbc7f30719 0xa74018407980f2 0x166432c8508901b)))))))) (q (q (q (q (q (q (q (w 0x10c19f836d0a86 0x4b4095838d107e 0xcdc33481b30216 0xc414d805f101a) (w 0xc21b6c14f04e6 0x10a1b6c36d0532 0x1f5c49640438eee 0x53c1398a1f0c7e)) (q (w 0x153424e85488eef 0x1ddc03c86548faf 0x9cc31f8043067e 0xc41b6880d0532) (w 0x19a416187d480f3 0xd8c00d83aa86db 0x1dde1c582e10fea 0x149c274810f1139))) (q (q (w 0x208e0a785df00aa 0x150a421c12d11f5 0x192c49382e31046 0x127430448239086) (w 0x14d41b048a18c1a 0x1f5c4578707029e 0x210c41f88230eb6 0xa6c02f880d0eee)) (q (w 0x53c018807906da 0xf9c40087fc80f3 0x127419484f28a6b 0xc414c80788ffb) (w 0x200604c80ee80f3 0x21fc31b83bf0719 0x11ac39b879504be 0xc403c8441096e)))) (q (q (q (w 0x9343e9403184e6 0x97e31e85c680f3 0x171428f874f0a75 0x46c28a463d8b76) (w 0x1e564dc89c309ee 0x18ca406c8bf0355 0x37c1724633829e 0x208e086880085cb)) (q (w 0x16cc29c84bf09bd 0x7225fc5a90b62 0x53c07d401d91ba 0x22f60a78a1c81f7) (w 0x16a42d889ab0f31 0x23660a78a32919b 0x16b246ec1bf08e5 0x18fc3ed492d853e))) (q (q (w 0x53c2d680430b62 0x14d40c687d48087 0x18ba0c6c5b7093e 0xedc41184ff0e56) (w 0x18a42d7818d0b66 0xaa429c80df0222 0xaaa0c6c5b70b5a 0x1cac1ba40f981f2)) (q (w 0xedc0e382b90c5e 0x1ddc2d780f90b66 0x127c126818d00be 0x169428e858f0b6e) (w 0xb9429c40f9829e 0xe0406484ff0206 0x1104235883305ee 0x14742c785ad01f2))))) (q (q (q (q (w 0x53c01885a90086 0x20b424e87ac81f3 0x137c2db836d0b66 0xa6c02f80310b52) (w 0x18dc445418d829e 0x110440c84b70e6e 0x210c3bb85af031a 0x16a402180f90536)) (q (w 0xa8448440438062 0x24840f88675029e 0x11ec27640f98086 0x6360a7849b0dbe) (w 0x13a2172c14f124a 0xb942df849b8dbe 0x189c27942e58e0a 0x48c36982e50b96))) (q (q (w 0x19aa172c10b0daa 0x37c40046298c96 0x11ec29585470a1a 0x1cac0c646298c52) (w 0xa8402f87050c52 0x53c334810b0c96 0x1424395849a831b 0x6342a189c50132)) (q (w 0x19a408582a100be 0x18f42df418d829e 0x18a602a80fa8937 0x19ae298892f0a99) (w 0xb9424d818d0c06 0x19a4085805f01f2 0x10c15080bb0c96 0x1be445e418d829e)))) (q (q (q (w 0x17142e18303029a 0x13cc4e086c685cb 0x1b4c172849f117e 0x192c38286d50246) (w 0x127c49b42e58912 0x1a2402a86c79266 0x3e40c681f505ca 0x2ec334810b00be)) (q (w 0x6360a780430542 0x16742c8847b1209 0x192c0c685990b46 0xa8402f87050176) (w 0x14aa05dc14f0086 0x149a0c6c14f11a2 0x1540c6879911a2 0x1144151849b0e62))) (q (q (w 0x24c150805f06ee 0x6360a782e106c6 0x180c30989790e89 0x3e43f9833f031a) (w 0x6360a780430176 0x167423d830306d1 0x53c07c818d0b32 0xb9619c8922831b)) (q (w 0x1434276811b0c55 0x13a21b4c52b0c1e 0x1e6429385ff01d6 0x1e642e240eb86d2) (w 0x1b4c17280eb0b7e 0x13b2075c3770daa 0x208c286872b0c56 0x151c307811101be)))))) (q (q (q (q (q (w 0xda612687990a56 0x14c4309874f0a99 0x126c1b4863c8937 0x19621b4c64b06ee) (w 0x14c251449b829e 0x240c0e581cd0936 0x142441180d901b6 0x44412685630bf2)) (q (w 0x18ac27440538c06 0x93408880530e56 0x180c2df85430bfe 0x24e407583690a4e) (w 0x192c07c80bb06ee 0x18d42ce4053831a 0xddc35580530b32 0x53c0c6864b0176))) (q (q (w 0x10c150877680a7 0x1d841e4887e8177 0x14d43c5828f0522 0xc9c43640db87ce) (w 0x71c2a7810b0702 0x255c2f285e1076e 0x3ae1bb85bb0bd2 0x1b5417286d30f9d)) (q (w 0x24c402f40f986ee 0x2464335418d829e 0x53c02f80f9031a 0x180c48c85fe81f3) (w 0xa8402f80eb01f2 0x14c05d804301b6 0xf9441a40f9829e 0x2644e2418d89c2)))) (q (q (q (w 0xb94280853b0397 0x170c0a6818d0e56 0x17c075861b01f2 0x2ec02180db0542) (w 0x285a07cc14f00a6 0x24bc29b43698daa 0x16442cf81c706d2 0xddc07c85990a36)) (q (w 0x36c150805f01d6 0x53c02980bb0086 0x145408e84d681f3 0xce439382a306d3) (w 0x632251c10b0702 0xe0419c8591029a 0x3e408584a30b86 0x36c30d805f01d6))) (q (q (w 0x10c02982a10176 0x11ec2844053829e 0x16242cc40bb8a1a 0x10c14b805281b7) (w 0x3ae43f89a680a7 0x9f207cc23700a5 0x219c06083d7128e 0xe0406482c50206)) (q (w 0xbdc41983450862 0x1104021846b08ce 0xa5c02980f91032 0x6cc46640438086) (w 0x16dc2d2849f066e 0xa942a7805e80a7 0xdd427f8253029e 0x14c2d985b70b4a))))) (q (q (q (q (w 0x1cac36a84be8193 0x16b402180530192 0xa7c02140538062 0x1ec1d9405380a6) (w 0x1bfa064c2e10716 0x19a429a81bf0216 0xb9431740f98faa 0x1f0a0c6c5b3076e)) (q (w 0x63429c89810222 0x16b406485af01f2 0x14742db85a5093e 0x10c02982a500be) (w 0x10c14f814f0062 0x3f2029c0430532 0x24c05e85391302 0x11ac12d883306ea))) (q (q (w 0x53c2d28441096e 0x10c152805f0062 0xa7c14c814f00a6 0x1c9c1b440318086) (w 0x114422b86188087 0x168422585a280a7 0x53c07e40c980a6 0x3f60a780fe81f3)) (q (w 0xd5a07fc14f06dd 0x53c1ac418d829e 0x8de0a783548367 0xc4a162c14f06e1) (w 0x53c18a4313829e 0xc460a78310862b 0x1d5218bc14f062d 0x53c3804355829e)))) (q (q (q (w 0xd660a787d886af 0x4fa1b4c14f0f69 0x53c02f413f829e 0xdbe0a787bc80bf) (w 0x22721b8c14f0f91 0x53c4634375829e 0x10c60a7856a8767 0x1cb2233c14f0ddd)) (q (w 0x53c46944a3829e 0x14d60a788e4897f 0x26b22b5c14f0e85 0x53c4d24589829e) (w 0x18be0a789d48c57 0x179a0a7c14f0d5d 0x18f630086358e9e 0x15da2b7c3c50add))) (q (q (w 0xcdc2bb46598662 0x19ae06e80fa8aef 0x7dc29b46af821e 0xa8c09741f7916a) (w 0x1bbe45d858e8dab 0x138237cc09d0319 0xbbc50a46ff8226 0xbf205cc0bd0172)) (q (w 0x11aa00cc0190022 0xbbe22080bd878a 0x22ca380c3751309 0x392393c0ef087e) (w 0xa6c02f472d8532 0x1d0e02380f88e63 0x152a3a2c76511a9 0x1c6c404474f8552))))))) (q (q (q (q (q (q (w 0x71c113854e8eab 0x13c444086e08eef 0x1b863a284950916 0x103624a848b0819) (w 0x10340df84830595 0x11bc370812710d6 0x250c30a8397076a 0x14c11288a504ce)) (q (w 0x23fc1aa41278e62 0x16d4245852f0d46 0x49c2e483558542 0x21e21cbc10b0e9e) (w 0xe4426183e90da2 0x250c1c28221048e 0x259c3bb86150f02 0xf041cb858b0242))) (q (q (w 0x179c11288a50916 0x49c2e480530e8a 0xaa402f41278216 0xfa6150805e872f) (w 0x49c206c8070701 0x9fc3ae412791aa 0x144408a83548987 0x27142c54355824e)) (q (w 0x1d142f383550dc3 0x49c28881150132 0x1d3e24582b886ab 0xd56112835512cd) (w 0x1b823ccc22104d5 0x1d142f3810b0536 0x172409385110132 0x1034112896706aa)))) (q (q (q (w 0x1efc2c5435591aa 0x144414e82a90b92 0x14ba370c355024e 0xa742e447458236) (w 0x49c28886e10e8a 0x5ac431435586aa 0x250c110825704d6 0xd5430a83b90f02)) (q (w 0x89402988a5024e 0x49e1f6878e80a7 0x13244248355866e 0x14c2d083b9075e) (w 0x152c05c88bc8dc3 0x1074181863d03be 0xf1430085e70c22 0x1244297877d1022))) (q (q (w 0x95442483ed04b6 0x1b8435884c90d16 0x2e619b80530b42 0x19ba09dc13b06c1) (w 0x10763aa80370656 0x1682370c2a500bd 0x1a8a3aac0530532 0x1df602985a1053e)) (q (w 0x1df43d6c75d0dc1 0x168424587550b92 0x42c05c861500a6 0x157c28847558cda) (w 0x14c2d0837b0abf 0x17d42a587550bce 0x1ed6088852e8efb 0x6a23bec54b0efa))))) (q (q (q (q (w 0x416b88c3005a 0x24c04b809506c6 0x157c02a849501f2 0x179c2d0856d0bb2) (w 0x2e430a81c70eaa 0x14c230835308be 0x152c3be87b50736 0x602985a10dc2)) (q (w 0x168400082990b91 0x1d4c358400180a6 0x1e2c308402d8002 0x11ac240852f0c7a) (w 0x41c78755005a 0xa9c2d040018a96 0x6000802d80a6 0x278204ac6270b15))) (q (q (w 0x15c19140978166 0x94c35182b48173 0xa7c04b8511022a 0xa642e4802d0a96) (w 0x44d782650c32 0x602985a10916 0x1682016c66b0a5d 0x15418a4053853e)) (q (w 0xc00480c2812f 0xd4e41885f48187 0x125a22fc3f7092d 0x15407e44618806) (w 0x15b61fa84968abf 0x13c22ecc0010bce 0x152c2978843021e 0x1cac278463d853a)))) (q (q (q (w 0x18f42e4852f023a 0x1d56250845e8ea7 0x17243a987450a21 0x154461463d8c7a) (w 0x71c3ea86148e8b 0x7223a9c917037e 0xc2c19241c987ee 0x1d461c18750864b)) (q (w 0x1d823bec477092d 0x103c2a647b58792 0x18a6314805e8f7b 0x4a4012825b01a5) (w 0x24c287859f09de 0x3bc3d087970d6a 0x34e1b7851e804b 0x1f0e12d82a7025d))) (q (q (w 0x1e723e4c08506c1 0x205438a82db1426 0x1f3e19884070eca 0xdc26284a10ab5) (w 0x2242038323063e 0xb6c195835d06c6 0x127c2d247cf8f9e 0x9f432287d98b6e)) (q (w 0x1b8c3bc848710e6 0x1a429981e9128e 0xdc08281b50d12 0xc8c3ce83c9008a) (w 0x1bf435684150e2e 0x198c08583310fce 0x18623edc37703ea 0x10e43f9c5c9093e)))))) (q (q (q (q (q (w 0x14c221cc33f0682 0x7d4069849f06de 0xd043a685c881a7 0x7d41c682730a2e) (w 0x127c3b88530906b 0x34c21c81f3106a 0x7d424482730a2e 0xcc43ce82dd071a)) (q (w 0x11c40640d386ee 0xa8c14f805f0d12 0x10e624684f30542 0xa7c02f86f10b21) (w 0xa8c344848d0542 0x10e424f84e10b86 0x12043e780d30fb2 0xbcc25481bf05ba))) (q (q (w 0xcc43ed83e70f3a 0x6c40c3443986ee 0x6c60c787730616 0x6bc0f7430b8656) (w 0x17220d8c1b1065a 0x4ba3b8c6150942 0x11ac21c47db84d2 0x16f41a085be906b)) (q (w 0x17cc1a085fe90db 0x1822436c86d0942 0x122c244860f0f62 0x1ec425089fe8f63) (w 0x1dc441a843d10da 0x12243ce82f30d22 0x6c4195887d0916 0x1e720d8c7cf0872)))) (q (q (q (w 0xcac0d887b185ba 0x344234865c8363 0x243c04883cb1126 0x1400c80150022) (w 0x6e40828699025e 0x4ba00cc4390646 0xa9c13541b98d7a 0x50c0bd81b90242)) (q (w 0x61413486d48373 0x224a0c2c1b91126 0x6140bc82a90fb6 0xbcc2358471088e) (w 0xe043b984390032 0x1e5c29d40198362 0x66195801882f3 0x10e20c2c3c70f65))) (q (q (w 0xbcc3ce41b18cb2 0xe3a0dcc43908e2 0x6e41f583dd1222 0x6621c84b70032) (w 0x6e64ae84a110a1 0x6c421c8019110e 0x17a00cc43901aa 0x18243b780d58db2)) (q (w 0x27423583bf05e6 0x954287812f0b3e 0x10e4245844704c2 0x17cc00c82470702) (w 0xf2e0d884a10f9e 0xb5c3b8886d0365 0x1af617e8691013a 0x5bc0b8859f0a1e))))) (q (q (q (q (w 0xf2c4ae825904d2 0x1f3c24584a10be6 0xf2e00c81b10872 0x5bc0b886bd0a01) (w 0x6421c848b04d2 0x1af60d887cf0b7a 0x122c2e182a901a9 0x1f942c88019048e)) (q (w 0x9840978501013a 0x164435e81b9088e 0x16f400c83810872 0x3560d883cb0f9e) (w 0x35412a825910a1 0x35600c84390796 0x641c087c30871 0x9ac09081788373))) (q (q (w 0x16fc28f81b90b22 0xe0408587cf0b7a 0x3540a181470032 0x4843cb854882f3) (w 0x17fc085859f04d6 0x10e43e181b98a5a 0x50c0a380190702 0x12843e785f301aa)) (q (w 0x6619581b102f2 0x356309849f0b89 0x384298849f0a3d 0x16cc25085a482f3) (w 0x14b4250851e8363 0x16fc25085fe84b3 0x1524250853a8797 0x143c25085008873)))) (q (q (q (w 0x16f425085f28d7b 0x6236cc73f0dab 0x1dc19147b38666 0x1f623e1c4190fce) (w 0x1e7416d848101a6 0x6433487c307ce 0x16f2069c5770f66 0x1fcc1b9868f8d1e)) (q (w 0x9f40ff846b03ea 0xbfc01d800b01a6 0x79403b83210486 0xb6c17984a90616) (w 0xf9c24284810f3a 0x6433487c307da 0x1b6435e403b8f66 0x42c21c80df0f9e))) (q (q (w 0xf2c1c0872b05ca 0x1ecc00c803b04b2 0x140404e85908033 0x144c04e85a28077) (w 0x19ca069c03b093e 0xa1435d430b8c8e 0x168c24f859086e7 0x183424f85c28c8f)) (q (w 0x1b66154812e8ce7 0x18262e184a10c11 0xdea3d9c2a70b3d 0x12842f247cf822a) (w 0x1af23edc0190b76 0x1af612c872b0f42 0x138412c80df0f6d 0x122450746bd8d7a)))))))))) (q (q (q (q (w 0xcfc09d483581be 0x37c08588350277 0xc440382590702 0xf2c35e86d50032) (w 0xc5449583968d7b 0xca441ac019091a 0xb943ef84e105ae 0x10e42e380190062)) (q (w 0x1a9c0d848518d7a 0x1af421c82590546 0x221e42886d50ee2 0x10e400c88551069) (w 0x171c27083290d7a 0xddc4438691077e 0x1af421c82e510a2 0xa9c0b3815c8d7b))) (q (q (w 0xbc41d882a9085e 0xa8c0d8483585ee 0xc54025839690a3 0x128417284ef091a) (w 0x5bc0dc43158d7a 0x3320dcc38105fa 0x20d4002801b0122 0xbe41d8816704d6)) (q (w 0x11c422381b906fe 0xb6430483bf08d6 0x1b541bb831505ae 0x6e15386bd0942) (w 0xefc1c1839d0c11 0x122c3488915076a 0x167a066c377091a 0xaa4153805f1152)))) (q (q (q (w 0x1af4250848d076a 0x643c541b98c12 0x6e42358481071e 0xd620dcc377019a) (w 0xf2c0dc860f0606 0x1dc443686bd0942 0x25b42cf41b9819a 0x10f415182a70362)) (q (w 0x1dc40dc83bf08d6 0x1b541e58377019a 0xaa066c6bd0942 0xbf41d8816f0026) (w 0xb6430483bf08e2 0xc9c47080cd05ae 0x1b541bb82e50036 0x24d408880248027))) (w 0xddc36a80130872 0x9641e586bd0942 0x27 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16241320050),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1080981571199049807),(12,13893107841),(14,7933045807684426907800),(15,1035937327380496551),(22,8928737574470683975694),(24,16309215438),(28,1090000867430719627),(29,7084369463005371957271),(31,74962366987687355804549179),(33,86871082803233),(41,133053457252406),(45,932325396946477086),(47,1425454),(50,932341339932188702),(54,927837191354318991),(55,69517477865425720410857519),(60,72846488431799445993480224),(61,118210789040295),(64,828761298221342856),(69,133605830647955),(74,599215572010157218385327554577),(75,4058644027621698297887),(85,6752197464743073595422),(88,118210788794503),(92,936862535235281035),(93,128653062004760),(94,16712106225),(97,963857191877664907),(100,136355683680375),(105,74960485185570017022500887),(106,1117021363334291562),(109,128655075270710),(113,1002758937318736161087940681743),(114,117660227911766),(116,8855279415932480438384),(117,1121529909959033000),(119,17594266632214),(120,1117024664419229808),(123,129206173704365),(124,17594266599438),(125,17594266632206),(126,17044175241230),(127,67076316807194),(147,1121528813870252205),(154,29922832695026112912244742),(155,98967590600871),(156,94018043199622),(157,968319551764946970),(158,124804368777350),(159,576523981604839483),(160,95117554827398),(164,1360508812254935739502189928356846109486022690),(167,7600896298275690102862),(172,1040455772629491847),(173,1044962121035997319),(174,819750800968704134),(175,1035923583082487942),(176,128106460790951),(177,1035927981531652230),(188,9150449822613000118299),(190,134704335896755),(193,1058470170803527819),(194,1121528812326559913),(195,1053937981860438154),(196,1053944578930204810),(198,531473140380385302),(200,74962330125735402235445422),(201,1058472916629209118),(207,34760712756848120325087279),(214,1058445978594369566),(217,531472590289027094),(224,819754099772031030),(228,508932599234945041),(229,2914833287466285522969),(247,1080969475564880016),(248,1117005970171502670),(250,136352327802970),(251,963870386419859479),(253,2312442300355490579888528234397714),(254,1058432781971808286),(260,837769598330101906),(261,1089973376620331187),(262,1089971177462849682),(263,1103514962096447634),(264,1089973376620322962),(270,15839207605),(271,720660063086329992),(275,35968457975834282608156703),(283,531473140380483606),(284,1099010266178748593),(286,9187523510829668032686),(288,131952066560058),(289,128656753148042),(296,83572547919905),(299,16712081601),(300,131954281291804),(303,1080969471201878075),(306,136355683942519),(315,1094503917570941109),(344,132506990731409),(354,549489187821797402),(362,8560329705972183711912),(369,576525630872182843),(370,1302673),(374,1121523866068074670),(375,16712098033),(378,896317491185369236),(381,12281397278),(384,136904701657295),(389,1116998272919207993),(391,1121529913650503895),(392,495439944778072134),(393,495439944778072078),(395,495439394686681102),(402,1053956125546889354),(417,12470512453668838203410),(421,517963990765625373),(423,1121529913650503862),(424,4501275802401184669725),(425,8929264576998866305110),(426,136905372786861),(427,576527829895405623),(436,576527280475324507),(437,136904768495777),(438,16175161537),(439,50033282474013),(440,576523981604872279),(441,4243043903368260198426),(442,32437740757006),(444,463918595744325646),(445,3210089279036695240729),(446,72846488431799445993291801),(450,75264524642109965081100456),(451,194621209395299),(452,544971292731129894),(454,15705358563),(455,16242229475),(456,16242262243),(457,1117025764266959021),(459,1302574),(460,136905372278937),(468,515045623493308057539496787994),(469,8523413684433464967302),(471,136904768413877),(473,265742616665235481),(480,136904701190297),(481,8670987639222433071242),(485,131954281291866),(489,36876296263881447094837295),(498,1080969473349263407),(500,1531950),(503,1099010266178748588),(515,118211460325511),(517,8744333213820420489264),(518,16242106528),(519,1121528809910419486),(520,35667554821614120783503385),(521,130307833077937),(523,8929151952371149299727),(526,127008023109775),(531,75262421222333824683884594),(532,1908896),(535,16711819448),(536,576525630670594095),(540,1080969474289442846),(543,409860003831472150),(545,136905506594969),(548,1117025764267008173),(559,576527830432489519),(560,576527830432210991),(562,12953460790),(563,576523981403381807),(566,136905507012792),(569,62265509529859517418168362),(583,132506721845393),(587,70376932425838),(588,136902150979737),(589,247715573772001294),(593,64877025058838),(594,936862532081139847),(595,963869287847886934),(596,132506722099376),(597,14315123789751604543522),(598,16711688345),(599,14647165183078376472610),(600,950361788171845811),(601,1117010367815278650),(602,711649014735487006),(603,16712097976),(604,1117010365936230430),(606,8634112134683976319087),(607,292759816382890001),(609,6973445782741283364896),(610,1080944184179867760),(612,136905372393641),(613,132506923434160),(614,80273610948636),(615,1116991675178483832),(616,132506856382671),(620,391843406298734618),(621,136905372819625),(636,684627416971264024),(643,9187559541273404022956),(651,117660630597718),(652,7600878300365559554063),(658,1085485171966918672),(665,7084346957107501006992),(666,70729023347899139749175328),(679,508942495779250208),(681,927841586246377526),(683,837749804301860922),(685,864771402066083904),(686,927840490828922958),(687,355810211166109718),(688,1116992773750186014),(690,80273610948698),(691,13959897233),(692,517963990765625370),(693,549502382565416986),(694,576527830432489551),(695,16712081645),(697,98968060395688),(699,2040049),(704,596758434229898198144056254608),(705,136904768299161),(706,133606502006965),(707,38689795687284131567771695),(708,6862837339606965542934),(710,1053955574717079606),(725,131957100691567),(748,8929151943575593697393),(758,3357663238224448061471),(781,131956832059503),(782,13893189774),(783,544997684231815238),(784,3357699267020460384281),(785,131956831797359),(786,4058499894839557218321),(787,4722659247634904252433),(788,783669768019501082),(789,7600896253739697168406),(790,1094503917638443206),(791,117655663566870),(792,9150620953899537244219),(793,576527830432489575),(794,73147612658712620904472605),(795,134156190752941),(796,4058747597217511890986),(797,4722875425365424463904),(798,16241279009),(799,15704998011),(800,136354878636151),(801,1089999766509469807),(802,409860003831472142),(803,1116998272919019574),(804,136353804632183),(805,136354878374007),(806,3947959048583220944913),(807,579412159856348615777823473678),(808,1094477525801844870),(809,113812742217870),(810,1117024662808698958),(811,36574359983911165934223398),(812,16712081615),(813,9003105606937009922230),(814,16375980203),(815,132506923630800),(816,136905506832562),(817,16174932128),(818,12952387614),(819,7932820615056929751176),(820,1974432),(821,265729972281516046),(822,1695904),(823,1040449725382910154),(824,10738155598),(825,1117019164311036006),(826,1117005969500332110),(827,963870386419589150),(828,9150548936445525671993),(829,100066296184886),(830,1080977170870689822),(831,1117025761380720704),(832,1116998272918937664),(833,136905506963634),(834,1094504467595583658),(835,134156593750204),(836,1116998271308406814),(837,16712081592),(838,118211460325518),(839,1117010368218013782),(840,16712098024),(841,6419876808651683659807),(842,41376562317021060765335333297044447248),(843,1094503917571096746),(844,62871780463815627174445190),(845,1080992564033478686),(846,1035941174596984862),(847,1053955573106466846),(848,50033282474015),(849,1089973372055986237),(850,927847083804196911),(851,7084067686094666686493),(852,132506722033840),(853,131957100494959),(854,16175169712),(855,265729422391386126),(856,133056343752823),(857,131957100232815),(858,355801964828901393),(859,1040445877024571527),(860,7600923336367873310753),(861,517946946456313882),(862,1080969472342876224),(863,7084382987553988771984),(864,1035927975893524519),(865,4353949547791886106646),(866,292188609947429304022713425967),(867,74960484946845695157198862),(868,9150639008432972570679),(869,4058576456033222402062),(870,544983387358937113),(871,936819095599808568),(872,797207507151290400),(873,1116998270905163831),(875,33249407998450885525364767),(876,864787346528338064),(877,4058747597217444741134),(878,129207784038539),(879,4464404830053214715921),(880,1499182),(881,132506923581610),(882,806210858115325990),(883,4722659249284775673885),(884,117570471175457090184601610),(885,7084261359569871495198),(886,36876591447815424003498039),(887,4665414777546452971141873311023151),(888,33249260316405857410867217),(889,4353683833214512390169),(890,4464643520833666670617),(891,4353949547791953354774),(892,4353827965996116664345),(893,132505043845255),(894,132506990731472),(895,7084198277837396107289),(896,102256729120782),(897,1080959577744744497),(898,128656685785135),(899,116004584120351),(900,127007553347726),(901,14430101654),(902,1040449725315760270),(903,3947959048583220944910),(904,133605092679827),(905,936862535503962271),(906,132505581248714),(907,132505044336838),(908,71333707672649395509747776),(909,14429577351),(910,302093037177474007727421743159),(911,4464621031976145002543),(912,75264635376617603538010264),(913,32437740757014),(914,1117024664687747178),(915,837719560617713686),(916,4353895502396998934550),(917,1253521),(918,117660697706582),(919,136905372827856),(920,1581102),(921,4722659249833927507985),(922,4722659249284238778385),(923,16712106153),(924,6715263390866586460175),(925,6715398548333900587023),(926,131953878589552),(927,391830761847865369),(928,1094498968359362743),(929,211686776753012753),(930,4058639521273291857951),(931,15503859878),(932,544971293066723360),(933,1121528813870252208),(934,134156727894230),(935,535964093543481376),(936,1022375945392742442),(937,8928778137106114813999),(938,549504033309073455),(939,86871620321313),(940,62871780463815627778539664),(941,136355549028442),(942,4722875425365692899360),(943,9187564043226314096814),(944,16175161576),(945,1085494518957400233),(946,16242106575),(947,1094506661450473502),(948,1121529911972421813),(949,13893116057),(950,100067302621214),(951,936862535235526815),(953,114363102224523),(954,1058470171206344843),(955,294663884419202946561789394975),(956,132505111339181),(957,136904701657257),(958,576525631207882843),(959,833236304170287152),(960,136905574195431),(961,936862535235461255),(962,134156593365165),(963,517963990832963606),(964,35667370430758769427931215),(965,129758144512206),(966,127008023134415),(967,1121528814205984976),(968,15638061258),(969,4722659247085215547417),(970,105563720712225),(971,3357699264821437128733),(972,9039769388963176186008),(973,1058460275534078091),(974,128656820789446),(975,133605092409491),(976,409875396927135769),(977,1053937981860438159),(978,72846488431803294284185632),(979,128655343706227),(980,391843406298734606),(981,58829979639834),(982,6752084853856768852000),(983,409845160357371918),(984,128658364301519),(985,131952066560054),(986,16175161513),(987,355801414938869777),(988,63228026216474),(989,3357699267022003896351),(990,1085462078800461854),(991,4169256924873861890073),(992,132506923581646),(993,8892393607403165458577),(994,968388282986668167),(995,128657290559695),(996,118207567536275),(997,9187577497389541752864),(998,1103514961828012178),(999,3210089288933306523673),(1000,851282596369686674),(1001,72846488431799445993488416),(1002,16175161520),(1003,1117024659587473438),(1004,1116998273187455034),(1005,131954281291854),(1006,118211594150041),(1007,16242106566),(1008,16242237655),(1009,132506655146182),(1010,16712106215),(1011,16175169735),(1012,87971534667809),(1013,1094504467595583690),(1014,133605830860978),(1015,1094487969752801310),(1016,16175161543),(1017,1117025761380802674),(1018,15503999142),(1019,1067481768171782315),(1020,1094504467595583694),(1021,1089975025887764626),(1022,9150233649832362909775),(1023,133605830910133),(1024,247715573772009497),(1025,14363025547),(1026,4501523517975896342554),(1027,16242106577),(1028,1040449725315235974),(1029,114363101986951),(1030,614087779435331792789433606158),(1031,133057082106083),(1032,1090003616747094222),(1033,69823399119559065517736070),(1034,133605092876435),(1035,132506990272685),(1036,1121529913650462902),(1037,14430126287),(1038,38688024570140332564652057),(1039,98416425255046),(1040,8966135548799832473746),(1041,247715023881977881),(1042,1117019165250478158),(1043,5030567478077582940749641472671776),(1044,549497984518864975),(1045,132506721837201),(1046,8855274904080005603375),(1047,8707921672960638042284),(1048,127008023109782),(1049,15638126742),(1051,127008760782983),(1052,1121528813870399654),(1053,13892845713),(1054,16174817433),(1055,927828394320977935),(1056,73450951463264431780536494),(1057,1581201),(1058,1080966175754420251),(1059,1085496717980688557),(1060,1089970077414260850),(1061,837768498281513018),(1062,810742502202261534),(1063,1117025764334076084),(1064,1080969474356551738),(1065,1094503917571063974),(1066,8486466157489234174016),(1067,1094503917638443174),(1068,129206508961931),(1069,16174669997),(1070,129207784399021),(1071,129207784300717),(1072,132506923172013),(1073,16175136944),(1074,132506923630768),(1075,136905507045564),(1076,1085496717980590253),(1077,1310801),(1079,1117025764669620397),(1080,133605830893749),(1081,134705611301043),(1082,133051511169054),(1083,136904701657262),(1084,1121528814205984944),(1085,136905036882101),(1086,136905372598448),(1087,124806650757288),(1088,8929151952371149840465),(1089,123615100178952994481725446),(1090,8855148803289835233310),(1092,1040418382992457758),(1094,74960485185556822413393984),(1095,58337312421501896743911457),(1096,1053941280395296874),(1098,8486430115490425069607),(1099,131948845293658),(1100,128658296397871),(1101,3959676955),(1103,4058499894839288782865),(1104,1117024664419311718),(1105,481935193209790495),(1107,963853886832238615),(1108,4058752127206894788655),(1109,517946396499173398),(1110,8633913996085943459883),(1111,86867525984283),(1112,133605092483219),(1114,963870386016215063),(1115,810742502202146832),(1116,1035926881885814886),(1119,9150620988537844391975),(1120,1085495067438088337),(1121,4058639521273291726862),(1122,391843957598109727),(1124,4464621008332886630425),(1125,33249260460538089728892942),(1127,355810761995763743),(1130,133055269232695),(1131,8855301948225745174700),(1132,69520835506125054994661454),(1133,9187406391946964574286),(1134,62266210569203409022738474),(1135,133057081778349),(1136,13959946393),(1137,1121528812259319953),(1139,644064778452729887),(1140,1040445877024596103),(1141,6530723929370300702752),(1142,126457662529583),(1143,126458199982199),(1144,132506990280849),(1145,1703969),(1146,963817603619627039),(1147,1094492369276207272),(1148,136905506693301),(1149,1310865),(1150,13893116049),(1152,1085496718316142761),(1153,544971292731113504),(1155,73450139612844565790900281),(1157,508942495779258400),(1158,16712097961),(1159,16711590041),(1160,16711999672),(1161,16174547089),(1163,16242262139),(1164,4464621008333423632416),(1165,1089999766509543502),(1166,8966203116541158310062),(1167,72542264296171569928200206),(1168,128656685883470),(1169,13959946385),(1171,131955220668463),(1172,9150404794861318774800),(1173,7600923328665922953231),(1174,12281659450),(1177,7083959587057078362126),(1178,131948911779867),(1181,3209999211442194341917),(1183,3357573159633824243729),(1184,7083837987118360289294),(1185,136905372786872),(1186,963870381855465495),(1187,10604470407),(1188,134702188298408),(1189,6863008500583537827867),(1190,1085494517749383337),(1191,1117025762320244814),(1192,614080523592887207447593484319),(1193,508942496047685664),(1194,131957099815024),(1195,9150512902143969075257),(1196,98967590600732),(1197,1117019162029252638),(1198,1080962878159519856),(1199,1067482314907189278),(1200,86867458924577),(1201,864793391291850816),(1202,98967926169768),(1204,126456051982451),(1205,1089999767046414422),(1206,4280162589091381600311),(1208,124807523311784),(1209,136351656632410),(1210,1053944577990287390),(1211,1099010266178789557),(1212,136355146326136),(1213,126452092461158),(1214,2914851293618390671377),(1215,1080963428250927248),(1216,7600896314764337471503),(1217,1089973375009251358),(1218,837701418675855374),(1219,102265185591326),(1220,1117010369157455950),(1221,409844610467241998),(1222,409853406694580241),(1223,16241868923),(1224,102264782938136),(1225,1117024661198004336),(1226,1035927980054863896),(1227,133051108515864),(1228,102266796204086),(1229,98967590600794),(1230,16711606453),(1231,126458199466074),(1232,136353804116058),(1233,1117024663345487984),(1236,8892389113697733558444),(1237,1117019163908300858),(1239,136355684073591),(1240,1117024656970113136),(1241,1089997567486255182),(1242,113262180917326),(1243,8855504605810728960144),(1245,963857189662777374),(1250,355810211233259542),(1251,130304208887976),(1252,1117010364996706320),(1253,102264246067216),(1254,1080990366889271354),(1255,1080950782188978209),(1256,4169428079254035374094),(1257,1094498966211584147),(1259,126450682781723),(1260,1053968769125048378),(1261,128658296397852),(1262,128658296397914),(1263,8633724803119682150415),(1265,128658297176175),(1266,126456320450662),(1267,10603683867),(1269,1117024664419237999),(1270,4464621008332886638617),(1271,105561371533376),(1272,133054732394574),(1273,837749804301860987),(1274,131953677172766),(1275,105565599522880),(1276,1085496712611577990),(1277,132506923163821),(1278,16241844347),(1280,1053968767246000158),(1281,114912589373578),(1282,8855121781696299016225),(1283,118211393020039),(1284,7600743148397011410975),(1285,1053955575388168256),(1286,118211594166431),(1287,67076316872730),(1288,936862535571259531),(1292,1085466478122246234),(1293,1035941176878686272),(1296,126456051982426),(1297,1117019164310954048),(1298,1080990366620901488),(1299,1035941176207663182),(1306,576527829895536695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201c1c0810b0275 0x24d400980190062 0x283c35e84a10872 0xf2c2448439126a) (w 0x214200dc6bd0942 0x6c12c83cb06de 0x9419f8a0c804b 0xc440383810036)) (q (w 0x19a2009c0190026 0x4c28b83610206 0x6e1a0833f0546 0x191a012c2a30fb1) (w 0x1d8415383b51152 0x5e407f40cd891a 0x40e06a83030912 0x191c18580d30459))) (q (q (w 0x7cc08187d90e82 0x17c066838d0876 0x19a4090848b0552 0xcdc37e867305b2) (w 0x6400980310d1e 0xcfc00d85770fe6 0x40c012401b8026 0x15dc00d83e7004b)) (q (w 0x15dc0fa401b8026 0x4a00dc0130036 0xcdc20a40cd8ade 0x1e3a066c013019a) (w 0xf1406640d3866e 0x20a406a40cd8026 0x64244837f1022 0x107c00986690036)))) (q (q (q (w 0x7d200dc0cd03ea 0x1bf2012c0cd004a 0x1d443a641038902 0x17c0bb810303ea) (w 0x1fcc15187d90552 0xcdc06680130036 0x247406a803f0026 0x6415182a90fb2)) (q (w 0x33400d87f30026 0xe0c3c4868e807f 0x1d841da87c10062 0x1fcc01f8673004a) (w 0x64246848b0036 0x204200dc013019a 0x127c270402586fe 0x42c363403f89e6))) (q (q (w 0x19a400d868903ea 0xa843ec413b8026 0x132c06a81f51146 0x17c01f833d03b2) (w 0x1a2409d80550092 0x4e066801b0026 0x1a443bd84db0721 0x42c334401b878e)) (q (w 0x642bb81f0807f 0x1572009c0130fb6 0x1e04223801b06aa 0x49c43f83008033) (w 0x6c2238019065a 0x4c24b40198f02 0x12f423a8453019b 0x1c44888491172))))) (q (q (q (q (w 0x614223800d0016 0x1054238846b07da 0x3ea06ac6910cbe 0xf1406a413b808e) (w 0x1c9c2d640d58032 0xcc406a416f8e46 0x23b4434857c81ab 0x11e424b417993c6)) (q (w 0x26cc0bc8496830b 0x157405e8441071e 0x246a0d8c4c9133a 0x6142d481b1108e) (w 0xe3c0bc85e71366 0x26742ae80bd0882 0x35400980190992 0x1e141488208817b))) (q (q (w 0x10d448788db011e 0x12dc22087210866 0x23620bcc0d5017a 0x4c00c80d5017a) (w 0x64177838e8363 0xf9c18483da8373 0x15f40dc86e30302 0x3540d889e311da)) (q (w 0x22540d341b18032 0x6fc2d4817f0afa 0x179c0ba87d508f2 0x5fe24988190dc6) (w 0x87443f82911369 0xe3c26d84b710ce 0x35405e83e702fe 0x246a05ec1b10032)))) (q (q (q (w 0x6c405e838d02f2 0x1e4a00cc01901aa 0x255c2dd4179822a 0x6c6088852282ff) (w 0x10620dcc01306e1 0x192424b41f1866a 0x145c151854083eb 0x1cb212cc2ad11ea)) (q (w 0x96612c85bd052e 0x145a180c4610bb9 0xa8407243158e5a 0x8a6114874e86b3) (w 0xdbe0df81c50d29 0xdbc22082590f95 0x235422d86490916 0x17c14b85bd0b2e))) (q (q (w 0x1d2a1b7c0e50542 0xdc60df81c50a4a 0x17cc1b882270e9d 0x17c1b785dd0eee) (w 0xa5c15085410b7a 0x23bc12c80e50546 0x7aa113c5970c92 0x11c21b7c145028e)) (q (w 0x125a1b8c46b0f32 0x9644134377844e 0xf160e38178873b 0x153a1e5c29701c9) (w 0x484336443984b2 0x12f61998566893f 0x17aa26dc9070a9d 0x136c2fa851788ee)))))) (q (q (q (q (q (w 0xfdc12c85bd092e 0x89c1e580130afe 0x91c21c857e89b7 0xa5c2de443989b6) (w 0x39415080e50872 0x136e0a385068873 0x197a1ddc3bb10c5 0xef448081650e8e)) (q (w 0xe4a1dec4390be6 0xe441f3838f01a6 0xcec0f487d48727 0xe4e1c883930a0f) (w 0x1e3c20c86790da1 0x4c2de83bd0726 0xe3c1ac8259052e 0x17cc1c883e701ca))) (q (q (w 0x141c3d243938872 0x96425384470cf2 0xf9c24385bd0026 0x129c14784390be6) (w 0x9343a443bd81ca 0x149636f84e68a0f 0xd642bf82270601 0x145c21c85f30662)) (q (w 0xa5c1de43018bea 0x132c32f817b02da 0xd6421c85f30dc6 0xdda1dec0e50726) (w 0x17c21bbc5f508ea 0xdde1808377077a 0xf2c3af839d0b79 0x6fc1bb84010bde)))) (q (q (q (w 0x15fc21c85f30836 0xdde180839306b2 0x125a1c9c2590f49 0x17c44b5839d87fa) (w 0x19e41c9857f07ce 0xc041ac82270b7a 0x10e42f983770772 0x1b142f843938796)) (q (w 0x17bc1de84010bea 0xc041bb83b50726 0xd642bf82270b2e 0xc0614b8012844f) (w 0x1492113c0e5044e 0xd6612c87a50676 0xae427381bf091d 0xf241bbc2590dbe))) (q (q (w 0x19e41e3846c8727 0x89c21c85f3048e 0x19e41ac43bd8796 0xa441f688670bee) (w 0x89c21c85f30b2e 0x15fc1e585bd0026 0xe4a1acc0e50542 0x110425385f70cf2)) (q (w 0x10e42f98597088a 0xf2c2de8013044e 0xd6407282a10afe 0x11b604683468727) (w 0x11b413e8803030d 0x89c1ac82a1086e 0x3941c9848707ce 0x165a0c3c4390be6))))) (q (q (q (q (w 0xf2c2de801306ee 0xa842bf84390be6 0x61c0ff84a7077a 0xf241ac822701ca) (w 0x7fc25384390be6 0xd6411380e5030e 0xe4e1e3869086ef 0x7fc25383770bee)) (q (w 0x89c21c85f3030e 0xad20c3c35901ca 0x9fc14784a7077a 0x4c2de8359030e) (w 0x39607282590796 0x16fa0c3c4010c71 0x332113c5c908ee 0xa740094359855a))) (q (q (w 0x17fc49a80fe86ef 0x167c4228800877b 0x143c2a48299052e 0x21ac092810b0256) (w 0x32c01543c78026 0xc8c0b380750022 0xe0423882fd0762 0x1b9a015c3bf05ba)) (q (w 0xaa42a440cb8222 0x2dc05f84c48797 0x10e64b085be817f 0x11d62db824d0b49) (w 0x123e009869b092d 0x16ca253c44f0199 0x125a273c5ff01ce 0xd9c37c451788ae)))) (q (q (q (w 0x157622980008a4b 0x6222b7c33f0589 0x6f43b9819507b2 0x65600080cc8313) (w 0x6340d9834d0685 0xd0e230805e831b 0x484288881d0a5d 0xa9c2d0863d0702)) (q (w 0x172400982a30b6a 0x1d721a6c337053a 0xd3430a80130d46 0xaa402f82a30c7a) (w 0xd4a1a6c29d0b92 0x18f421f87bb0126 0x17621ecc34d0a96 0x16822bec2ad0026))) (q (q (w 0x162c30582a507b2 0xb8c2da83f707e6 0x16d4000857d0c02 0x18021ecc2ad0026) (w 0x15f61a6854b01ce 0xc8419181610311 0x76402e88c103e2 0xe720b0c335054a)) (q (w 0x15fe15681898026 0xc8c2bf87f10c21 0x18540b0805f066a 0x18f4473800107b2) (w 0x18042da834d0a96 0x15fe4a1861882c3 0xd4a2cbc247049a 0xf821a9c0930146))))))) (q (q (q (q (q (q (w 0x17d20c0c3050302 0x3bc26c80930e16 0x16841a6854b0c7a 0x152c023858b054a) (w 0x15f407d857d069a 0x13c41a6854b0c7a 0x1f520b0c5b502c2 0x165c15c457d836a)) (q (w 0x4c31e8865037e 0x23ac30c4597855a 0x165c1d383b9037a 0x4c31e86e3071e) (w 0x6f615285a1055a 0x15f40de81af0fa9 0x6ce05181b2835f 0x41a181af0c29))) (q (q (w 0x6be2f382ad0026 0x5840d78643092d 0x4156801307b2 0x15431e802c82c3) (w 0xa6c02f834d0a96 0x6be0128668805b 0x152c3b583b30a21 0x14bc14c85a1069a)) (q (w 0x5842e4802d0bce 0x6a2016c98f0b6a 0xbc02041618926 0xb2017c07d00fe) (w 0x105c1894041852e 0x1fe3e6827c80fb 0x197a0dec02101a1 0x266a189c4cb02da)))) (q (q (q (w 0x1d0a1a1c84908ee 0xe9e2748543128a 0x1cac4cb817900a5 0x263c244804709e2) (w 0x14bc08887af0ea6 0x203c37143d988ee 0xa842c5457d8ec2 0x2204249807c8b2f)) (q (w 0x263c1ef82ff0b2e 0x1f620589f1122e 0x1f2205c297131d 0x14a03ec16102ea) (w 0x14e4c7863d0f7e 0x15f418985330995 0x14cc02986148a67 0xe0448b819b0246))) (q (q (w 0xf643004053844e 0x2384029899687b3 0x14e11383d90a96 0x1d4c249848900f9) (w 0x89c19c832b082e 0x14e02983270c2a 0xe040d787c30a65 0x245c02983e7066e)) (q (w 0x165c4c782970336 0x271402f4053931e 0xf66150898e80fb 0xd0a20bc2a3131d) (w 0x14ce4c7828f0522 0x5c0b3823502b9 0xf741d8838e802f 0xf7c2348309063a))))) (q (q (q (q (w 0x9b40bd83eb090e 0x245c4c785330686 0x42c33841678816 0x17c038830d0a9e) (w 0x11dc205822707b2 0x21942ff82a300a6 0x240b3816b02e2 0x245c4c7820d000a)) (q (w 0x854123805308ee 0x17fa00bc3d9002e 0x27f400b41678a9e 0x126c0688996802f) (w 0x11dc2cc8017008a 0x83410c887500a6 0x46008801513fa 0xec20b5c24b0de5))) (q (q (w 0xed436e838f05ea 0x442b2815d0812 0x124c24480cf0216 0x21d40b58997002e) (w 0x5140f984910b32 0x1a1c2ff81c70432 0x102c113805308ee 0xf8c10683d900be)) (q (w 0x27f43fd87cd090e 0x9341164011922e 0x44049846f0c06 0x14c23b8599002e) (w 0x102c11381f30922 0x33a008c9fd0f9a 0x1a403ac0d100ea 0x1400480870106)))) (q (q (q (w 0x21d40b589970022 0x102c11383d90922 0x27f42cc801703e6 0x263c151805308ee) (w 0xf640b0805e8023 0x1cac2744017808a 0x45408b89970107 0x102c113805308ee)) (q (w 0xcc07640cf90ea 0x5e00b817504fa 0x89c0e38011131e 0x130c1ec805f0816) (w 0xf6402f8489019e 0x280a019c40b044e 0x6fc4804037806e 0xf6c0ba838f0352))) (q (q (w 0x14cc189803707be 0x1141ec805f0926 0x1b201bc91707ce 0x5a036c33b065a) (w 0xdc03684cb037e 0x17fc00883d9131e 0x245c02984770066 0xa7c12685988023)) (q (w 0x21ec30189610f4a 0xf9c0f883351432 0x14c23b898f0912 0x1c4034840b044e) (w 0xf6400880050012 0x14c23b8167122e 0x102c11383d900be 0x1f240498074802f)))))) (q (q (q (q (q (w 0x265c07c8093128a 0x166400b849b048e 0x21d4022898f053e 0x44002800900d2) (w 0x5e1ec805308ee 0x5c019c10b0cd9 0x44002800900e2 0x464c782a307b2)) (q (w 0x22a200bc4890c75 0x9343d24037876e 0x17ea036c87b0c06 0xf8c1ea871f075a) (w 0xc842388603109e 0x126c02a89f10666 0x5b40b2872b132e 0x17c48b88d703d6))) (q (q (w 0x10e411388750022 0x14c23b85ff082e 0xf6420581ef06de 0x1d6197870880e3) (w 0xc24004803900fd 0x121c1ee838f00ea 0x1c40bd83eb01ee 0xf6448b898f03de)) (q (w 0x11dc2cc840b0022 0xcec036403980a6 0x245a036c4891432 0xe941c74071835e) (w 0xcb432f85810646 0xe41f3806d00e2 0x4448b898f0872 0x16642058227082e)))) (q (q (q (w 0xada01cc05308ee 0x6fc01c827f12c2 0x102c11384170912 0x13a201cc05308ee) (w 0x9a40b98023113e 0x1b613084708047 0xe3c42e84771336 0x17fc1e289970736)) (q (w 0x105c43a803910ca 0x89c24483d900be 0x14c23b85990816 0x265c2c1898f122e) (w 0x122443285ff078a 0x89c20b8875122e 0xf6402f80390816 0x1c602984770b32))) (q (q (w 0x124c1188421073d 0x251203ac14d0922 0xed403a809306c6 0x17c20b887500e2) (w 0x14c23b859907b2 0x534248822e80e3 0x89c12683d900be 0x14c23b85990816)) (q (w 0x1fe08b808280eb 0x1e2a067c4890c4d 0x13a40b383e703e2 0x265c03f824d019e) (w 0x1c430180750132 0x17c48b839b071e 0x89c20b887507b2 0x14c23b85990816))))) (q (q (q (q (w 0x1f841d340718072 0xf6402f84170e56 0x14c23b80710bf6 0x13a432989f080e3) (w 0x26424d84bf00aa 0x21d40088071132e 0x102c1138599082e 0x14c23b83d900be)) (q (w 0x102c20b84388023 0x44038c05308ee 0xe43ea89168023 0x1fe42e899a80eb) (w 0x4416b84930cad 0x12441ec805f029a 0x11dc2cc80750bfe 0x8c03f40cf80a6))) (q (q (w 0xbcc16f806d02c6 0xe448b898f0926 0xf144cb838f0022 0x27c406786030912) (w 0x16642fd814d119e 0x11dc03a85ff038e 0x17c205822700a6 0x8e20b887507b2)) (q (w 0x11dc03a80170bfd 0x17c205822700a6 0xca4041401787b2 0x105c43a8493012e) (w 0x1d42ff801105ae 0x92c4cb83d900be 0x102c1138071002e 0x5e02984770b32)))) (q (q (q (w 0x8c00b82dd13e1 0x464c7829f0022 0x188c24b4017892e 0x66439781ee8047) (w 0x14e22a80008073 0x1134319406d892e 0x1d64d7849680e3 0x17a03fc05507d1)) (q (w 0x20e1da82a50b0e 0x202a04bc25b08e1 0x110411c40cf8656 0x257424e84ce81db) (w 0x13bc09d805e81ef 0x57c00f878282bb 0xd1405b8364803f 0x282429f40b785ce))) (q (q (w 0x5861e4886282bf 0x1cca00cc2570031 0x1cac27641638912 0x59e38f805e82cb) (w 0x1fda0b5c0590df5 0x17120b6c27d0542 0x1a620b9c5a508fa 0xa7c31f40b98172)) (q (w 0x6a614e897482f7 0x147c29d810f09c1 0x59428641af8086 0xa8c2a38115022e) (w 0x10e20b2c5c50c7e 0x18fc0b2847b0546 0x2aa0b2c63f052e 0x110421940ab815e)))))))) (q (q (q (q (q (q (q (w 0xae195802a83d7 0x1e520f8c4030e89 0x11543be420d911e 0x89e22d87288433) (w 0x58a05ec2570179 0xc05c4163822e 0x8c619a87c28173 0x223211ac4a10f59)) (q (w 0x4c15b42698026 0x1274038426d855a 0xbd64f785c480e3 0x18fa18ec47b0c0d) (w 0x11f42d343298546 0x53436643438baa 0xdbe14b863e86c7 0xe9e148828f10fd))) (q (q (w 0x28c03ec2a100f9 0xec63758536875b 0xeb631f81650759 0x150a1e2c1cf1215) (w 0x14aa1e4c54708f6 0x5ec06d81650f2e 0xf6623d83290792 0x36c19483ad0791)) (q (w 0xf6429343ad82f6 0x63416b86528817 0x14427488830982 0x158c0518491097e) (w 0xf642e883ad1242 0xdbc17a817b01b6 0x102c06c8917083e 0xfa402283290792)))) (q (q (q (w 0x5ec06d87a90c7e 0x13640b283290792 0x5ec19480db0792 0xa8431f405182ca) (w 0x7ec115819d00be 0x36648b841f0922 0x24820c6c97b0c0d 0x3ec049883100fe)) (q (w 0x39431f816501de 0xe7a03fc17b00a2 0x13406c8135072a 0x1244249819d0386) (w 0x36c143828907d2 0xad431f827302f6 0xae40c681650912 0x122404f80a101f6))) (q (q (w 0x5ec03f80db02ca 0x1542026c16501de 0x13409981310712 0x93406d404d82f6) (w 0xa8c1e4407f82f6 0x13603f804d0c7e 0x27e295847b0a4d 0x27a050c32f0f89)) (q (w 0xa5c17a404d809a 0x13602680d98c7e 0xe34098c3bf0d21 0x245c02689790d06) (w 0x5b43d1870c809b 0x121c32e838d0062 0x5ec02880e5086a 0x35c150827d122e))))) (q (q (q (q (w 0x1e32099c63f009a 0x245c018838d0856 0xd438d8140826b 0xf430e41418f46) (w 0x10ec1a281410486 0x1440728031026a 0xa8413e891702f6 0x4cc31f804d01ae)) (q (w 0x1fe03f82b4807b 0xbd413f816512a5 0x18fc01e805f051a 0xe4c03f89788267) (w 0x9fc48b81650912 0x18fc01e828d05ea 0x37c4cd813312aa 0xa4402682a30792))) (q (q (w 0x18fc01e809f051e 0xf1a01ec63f0542 0x3742db404d8ffa 0x3cc422849d0a62) (w 0x13cc24e84ee80ff 0x17fc4e885fa813f 0x14b2099c5eb09d2 0x16da09ac531093a)) (q (w 0x27420a0c5b3093a 0x11642a041658096 0xc43a6416d8a8a 0x6761bc8544831b) (w 0x70e2f087cf0a15 0x16a20fdc9850a71 0x8ae29f85df01ce 0x90e2fd85ed0b5d)))) (q (q (q (w 0x1532143c1c70dad 0x11d42c742898762 0x171c1268616851f 0x116c2d743298b3e) (w 0x1542f243898b1e 0xffc30643938a92 0xcac3e343958bd2 0x1b021d6c0110062)) (q (w 0x80c06d814d063a 0x80e31f8011007a 0xc761ed89c707c1 0xec62c784790b41) (w 0x2021e3c38f07b9 0x1e2418a40298052 0xf543c88031136a 0x124c12a88190706))) (q (q (w 0xefc4f283b50922 0x1cdc07580110c7e 0x18fc1f58691096e 0x4443380110882) (w 0xa5436789f684ab 0x1a4439b82f701d6 0x11042448247043a 0x954242827f0022)) (q (w 0xe8210ec011096e 0x180a12ac4910926 0xe8610e85b708fe 0x2c003800d13e5) (w 0x13dc129854c800f 0xcb450887148017 0x21c10843d585b6 0x135c0bb86ca810f)))))) (q (q (q (q (q (w 0x114032805b00be 0xe3421d405b8a76 0x2de1028345016e 0x19402f83fd00b5) (w 0xb6c05c405b855a 0x281c25a80650656 0xcac34642058e22 0x6b610281ac868b)) (q (w 0x2dc29d805b0a71 0x16e2a38299053e 0x14dc22d841d0a89 0xc8a02dc1ad00b6) (w 0x16c1a240b78656 0x4c425c405b8062 0x1b8202dc05b02da 0x22bc2b441ad87ee))) (q (q (w 0xd1612d846e840b 0x151450083f312bd 0x17bc3d0850a87b3 0xf6e2a285fb0a52) (w 0xc1a1dec4930779 0x1fc428643078fe2 0xfe6285850f07f2 0x1b621ffc2a113b1)) (q (w 0x226402f882b03ae 0x19b417984a90cbe 0x102e06383070662 0x102c31183bd0795) (w 0x127c2a443cb85fe 0x3fa1dec61b077a 0x27744ed80ff81be 0xbcc3f3865f07b2)))) (q (q (q (w 0xc1c198866d0242 0x124c1e583f9077a 0xf2e202830785fe 0xf2c17f83bd07f1) (w 0x3fe07f8544877b 0x17ec294850b11c2 0xbfc24983bd07e6 0xc661e5861b0632)) (q (w 0x188c1f982a907b5 0xb6c18c8307018e 0x1522063c3cb0c36 0xc1e29685ff0f5e) (w 0x31c30e8067008a 0x186c336810b0c46 0xa9426c859a8633 0x14a42f7854501be))) (q (q (w 0x42c18c83f30bf6 0x187416d80670cda 0x19e063861b0c46 0x17c38987af07b1) (w 0x197c44c89dd13b6 0x42c02282f30fce 0x31c198866d0642 0x1fc44f140c780ce)) (q (w 0xada033c067018e 0x1f4a021c48d0086 0x19a4152810b0616 0x121c13f804311c2) (w 0x75c43f8a1b088a 0xe544fd81bf03b2 0xcdc3da82ef0996 0x17c1f387c1071e))))) (q (q (q (q (w 0x14a2021c8ed13c6 0x31e24985fb01fe 0x31c20081b500bd 0x132c17f866d020a) (w 0xcc43ce87170646 0xc1a021c0670086 0x188c3b780c707e6 0xc8c022831f05fe)) (q (w 0x10c30d80670656 0x10e021861b0066 0x19e14d872b0f29 0x19e033829b035d) (w 0xa60a282630051 0x1392063c0310819 0x14a207fc4eb06f2 0x43c0ce41b586f2))) (q (q (w 0x43c29f419d836a 0x20fc07f819d0a46 0x17c063825910d6 0x16c2033c0670cda) (w 0x4a07fc5b307e2 0x10c1c082190586 0x17a0cec3bf05ee 0x7442cc84e90de2)) (q (w 0x6fc009829903b6 0x14c00884970a86 0x6d60cb819910ce 0x6e20e8c2c30199) (w 0x10c0da8381024a 0x17f41df85fb05ee 0x18d42a5419d833a 0x14bc308834d0f3a)))) (q (q (q (w 0xbcc17b819d0c02 0x6760cb819910ce 0x6d618a829f01c9 0x219c179819d0fbe) (w 0xf1a0cec1970332 0x219c0c7819d077e 0x3320cec1970332 0x10c23882bf00a6)) (q (w 0x65c0cc88670022 0xafc06641b9833a 0x185423885e707ea 0x440dc80d30056) (w 0x6644338053033a 0x104428441b9832e 0x146a0ebc34b0b32 0x75c10cc52712da))) (q (q (w 0x91c133846b087a 0x6644338053033a 0x150a0ebc299032e 0x86410285991276) (w 0x6740eb8470840b 0x1dfc23841d78372 0x1a9c142819d037e 0x1c7428d42198026)) (q (w 0x10f400882190a4e 0x6644338053090e 0x188428a4053832e 0x149c15384f5041a) (w 0x14c04b8143028e 0x46c373420d833a 0x8341a585090b7e 0x14c04b8471048e))))))) (q (q (q (q (q (q (w 0x6e40ce81d70026 0x37c14f853880a7 0x24b41a082a7141e 0x65c0cc88670022) (w 0x25c14f851c812f 0x28c25f84d4812f 0x145428f805f0e56 0xa8c14b82a104d6)) (q (w 0x51c28e851b08e2 0x37c50741d78286 0x7be19b81ee841b 0xa84135872b0072) (w 0x50c0a38471052e 0xaa40f74039833a 0x1cac106853911c2 0x51c23882bf04d6))) (q (q (w 0x66443380110286 0xd0401c819d032e 0xe604b819d03ae 0x1cac4a284bf09d1) (w 0x9ac2a185bf00be 0x11c415182970542 0x14c04b80390b5a 0x6740a181470372)) (q (w 0xae42e14039836a 0x4400980cd0aba 0xe0408582c90086 0x11c4178824705c2) (w 0x219c0ce80390fbe 0xe60cb8199037e 0x14e161866d018d 0x443f0804300e9)))) (q (q (q (w 0x14e01c80530026 0x206c21583dd0f8d 0x14c01884870656 0x14e0c781970332) (w 0x1d624b87d30741 0x1d42df82e30b49 0x24413e81bd048e 0x1a640028947002a)) (q (w 0x1b8c082842d025e 0x1904179879d0646 0x42c08184150086 0x121c00986630662) (w 0x215438c831680eb 0x25e2df85bb1256 0x1e630680790b35 0x238402588c30511))) (q (q (w 0x952082c30b1252 0x41424b87d3117e 0x4c072807905b2 0x1e620a83b50c82) (w 0xc542d789811195 0x1e414f82fb054e 0x1f4c126859c80f3 0xf7c2d88613053e)) (q (w 0x1e408582ff0606 0x4c171810b00be 0x1cd42d640798c82 0x1f4c1268599053e) (w 0x416301852709d2 0x1f4c0a7829f02fd 0x25c08280790bd2 0x10c085805f0026))))) (q (q (q (q (w 0xbd424b40798c82 0xe040818078812f 0xcdc0a38075090e 0x6640df81d303be) (w 0x14c01c818f032e 0x37c457851c8073 0xba029c89b0b5a 0x1bf2013c1e1004e)) (q (w 0x1cfc4c8402f87da 0x148c14285ba80eb 0x40e08680ee80f3 0x1cf2082c21d092d) (w 0x27dc1d089e50e3e 0x16fc08b84e8829f 0x63e4a5859882ff 0x2402075c90d01d5))) (q (q (w 0x4c04b419983aa 0x1524088852c812f 0x15341b384f6833b 0x101c409866e836b) (w 0x57e0af85ba8373 0x14c2045c38b0115 0x11ba0dec5cb050a 0x197c2e341d78cb6)) (q (w 0x132c18981e883c3 0x41614f810483df 0x7861da83b703c1 0x8360a684010745) (w 0x86600983690b7d 0x171c27781170a91 0x1e743ac885284ab 0x1a82131c32b05ba)))) (q (q (q (w 0x39c16242b78682 0xb2609d84ea858b 0x15220bfc17f0a85 0x56a16cc4ef008e) (w 0x10bc00f415b877e 0x56c152824502a2 0x83a00fc25b015e 0x7c439817d03d6)) (q (w 0x56c002825b08de 0x1640978380803f 0x7c14c832b019e 0x129200fc29f054e) (w 0x5ac0f74059802a 0x2be1528299065a 0xa6405780390fa9 0xbf201cc17b0022))) (q (q (w 0x242057c2df0042 0xf340b880d1028a 0x1cac13180af0042 0x17c01989ed1322) (w 0x7c00282a5054e 0x27dc1d080390e7a 0xcac02c80110532 0x1cac03a4021853e)) (q (w 0xc54019813b1396 0x261c02f870b00a6 0xce14f82a7054a 0xf7c1f183e7029d) (w 0xd61828859006a 0x1c0a9808310ad 0x27dc249801304ee 0xfac1f180110532)))))) (q (q (q (q (q (w 0xa7c0bd83e70e7a 0x279415281668073 0xf8c1f3873d0072 0xa7c14c89f70742) (w 0xd44f9403982f6 0x27dc4648991014e 0xa9402f80330532 0x5ec01082a7130e)) (q (w 0xf7a01ac29f0742 0xdf202cc3050ee6 0xd44c8873d022a 0x261c02c89f3014e) (w 0xcc01082a70656 0xa7c14c89f70742 0x274a01ac17b0072 0x1fac18289f3103e))) (q (q (w 0x5ec01c80350716 0xcc14f80210022 0xce20180cc8043 0xad201ac3f31469) (w 0x11442e5848b037a 0x114408d85308073 0x394418803080b3 0x115c000822508ba)) (q (w 0x16428980ad00eb 0x894325845d01ca 0x166228829d0b96 0x39405680750c95) (w 0xe203ac22508ba 0x16dc02c80750616 0x114411282a3053a 0x1a4201cc4510a9a)))) (q (q (q (w 0x21fc41c40598772 0xb9c0dc4075826e 0xc419680310107 0x89422e80e50123) (w 0xc2053c4570002 0x4053864b0cb2 0x89422e80e508ae 0x117401880e4814f)) (q (w 0x2be11284570002 0x1a3421f81070a89 0x19b4085870b0126 0x116c22e80e50656) (w 0x2be05782251442 0x1d0a067c2a10059 0x43c09d40d18132 0x245c1ce8610820f))) (q (q (w 0xa7c01641458002 0x53e0208194805b 0x15fa016c02d0b41 0x1042e4824704a6) (w 0x5462c584010c16 0x13c408f80130129 0x25602085c90a22 0x54e2d08021092d)) (q (w 0x404a824b02a2 0x1042e485110026 0x41258152812b 0xfdc31385c90026) (w 0x162c00980950c2a 0x172428884f1023e 0x4c31340958082 0x5462c580410b92))))) (q (q (q (q (w 0x94c2d081050c31 0x179c20181510496 0x162c0098001012a 0x172428884f1023e) (w 0x4c15c40018082 0x25602085c90c7a 0xcf404a81bf0995 0x153c30a40018002)) (q (w 0x172431e858b0002 0x92c01640018082 0x1042e485110002 0x104009858b028a) (w 0x13c419e85668003 0x162c0e381c50c2a 0xb600080410b92 0xa7c2d08353097d))) (q (q (w 0x4842a587350b6a 0x1042e480130cc6 0x14bc200860b005a 0x100c2f384bd09e2) (w 0x42c583f70c2a 0x4008814e8003 0x7bc3bc886e8003 0x60678000805b)) (q (w 0x15e2020c12b0701 0xfdc04ac299054a 0x20541ea84f8819f 0x19a41bf8031080e) (w 0x19a40e886a8820b 0x44021850b0aba 0x1f8408287df05e6 0x26441ac4105820a)))) (q (q (q (w 0x1404082850f07ee 0x51615484fb0546 0xe40a7c1310001 0x5144ca845702a3) (w 0x51615384fd01e6 0xa1411a41538f2a 0x24c383836082b7 0x51427b8509087e)) (q (w 0x1df20a9c15309fe 0x1f8428580430aba 0x59e28480130002 0x1c2c14f84070181) (w 0x59c018832b102a 0x14120a2c153028a 0xa5c0a241538d6a 0x134c4be84f682cf))) (q (q (w 0x42c096812509ea 0x5c6018880682d7 0x14140b8816b0701 0x1d940b384ff028a) (w 0x75c31b838c82d7 0xa64098844101d6 0x5140b5813191f2 0x264424b416b82ce)) (q (w 0xcac28283f502e3 0x414287849d02ce 0x13f40b5851308a2 0x5c20bdc1450532) (w 0x1274041850b07e6 0x144c22881050a1e 0x5ec14c84fd02d6 0x3740a98167028a))))))))) (q (q (q (q (q (q (q (q (w 0x49427a84d309ee 0x5ec1c0810b025a 0x4160a2816709fe 0x125a0a9c8530001) (w 0x2064000416b91de 0x150c3a184e882e3 0x3f406e852a82f7 0x178c47e84ec82fb)) (q (w 0x208a0cac055008e 0x4942958547115e 0x19a400982990b3a 0x14ac1d985468373) (w 0x4c14c859d024a 0x74614e8546837b 0x14320dec1bd0cd1 0x4c2d881bd107a))) (q (q (w 0x6f600982970c1e 0x14ac2a381950cd5 0xa5c2d8810b024a 0x2640be41d78026) (w 0x16c414c859d032a 0x14340e88013052e 0x99c217417d8026 0x1c940eb838102fa)) (q (w 0x5f600981bd080a 0x5020cac4990025 0x4c14b81950cd2 0x14720dec17d02ee) (w 0x260429c81fb021a 0xa740de84ff0cda 0x4c14b817d02ee 0x7dc04c8166837b)))) (q (q (q (w 0x167c24e85a282cf 0x14e20e8c0130532 0x49427f84df01a2 0xc04456812b025a) (w 0x5f40bb80130532 0xe020bec1bd0216 0x15cc10d84870826 0x4c0ee81e30586)) (q (w 0x114191883e837b 0x7be04c810483af 0x1f5c0fdc07f04f5 0x86c10580ed0282) (w 0x6f414b829d0472 0x5f400982990912 0x12240fd40ed83e6 0xa743eb82970282))) (q (q (w 0x5844a441bd8026 0x6f419b841907da 0xf4439241bd83e6 0xe0c1c683e30776) (w 0x23c0de8433090e 0x1234244820b0412 0xa5c076817d0532 0x1e740c641bd8026)) (q (w 0x6361dd82f3071a 0x7ee00982970e01 0x7ec29b82270a89 0xeec0fb82f303ae) (w 0x844043808f06c2 0x4b41bf841b031a 0xfbc165810b0256 0x6f40a382150436))))) (q (q (q (q (w 0xa5c07681f30532 0x82a043c013053a 0x21c12b84db0262 0x21e00982970532) (w 0x20fc013c339004d 0x4a076c0130cda 0x1abc0a04027804e 0x12dc3eb809f026a)) (q (w 0xa542b980ed004e 0xa7415e82bb0416 0x85c0098299052e 0x22d407c40ed810e) (w 0x4c14c8047021e 0x37e06f80ee828f 0x3600981e30019 0x25341c684830865))) (q (q (w 0x23c0068573066e 0xa64146820b0fa2 0x85c009829501da 0x123436d400d810e) (w 0x23e02386ae810f 0x1aa2076c43b0001 0x19b43ce82f30586 0x126c29f418d8026)) (q (w 0x210c0858125107e 0x141414c85950cd2 0x63419b80130082 0xa74426418d866e) (w 0x77445b8625037b 0x161435681bf03ce 0x212a0ebc013091a 0x7ce44888b70c9a)))) (q (q (q (w 0xd1c04282bf0445 0x7cc2228031086e 0x340df81e70602 0xc340eb83ed0026) (w 0x88a0f9c17d031a 0xeec042838d10e2 0x11140188437068e 0x7ee0c6830d001a)) (q (w 0x7ec43f84810869 0x5f40eb83ed03e6 0x6e4286400d801a 0x6e60c688af0f56) (w 0xf8c0dc806f0bf9 0x16bc4c0808680df 0x10403782970b1e 0x4c14c83370776))) (q (q (w 0xddc0c6830d02fa 0x11ca006c00d0002 0x634186817d091a 0x340f381bf053a) (w 0x79c478400d8026 0x237420c406f8026 0x1bc009848d053a 0xc340be800d066e)) (q (w 0xd440de400d831a 0x256442580130912 0x9fc14682950526 0x36009817d001a) (w 0x1be26e808f0a35 0x3400981e302c1 0x21e047809e801b 0x4c09681250fae)))))) (q (q (q (q (q (w 0x3843ad408f801a 0x586336883e81c3 0x5f42a28885030d 0xb042144187801a) (w 0x636009846f08d6 0x1e74085883f0e01 0x210c17b82f30702 0x19c38041b98026)) (q (w 0x6e41b582ed02c2 0x210c14e82970336 0x21dc0c341618026 0xa740cd884302c2) (w 0xa5c09883910026 0x5f40e441618026 0x3442184dd0b3e 0x61e0b080130532))) (q (q (w 0x61c0dcc29d0a6d 0x586009829902c2 0x50401380870269 0x4c14e87d70602) (w 0x4d2013c161001a 0x5040138087811e 0x9e0b0800d0602 0x9ba047c44512ed)) (q (w 0xa640ed82cb0e56 0x41c04f4187852a 0x4c04780f7030e 0x584180814101c2) (w 0xa743eb408f801a 0x4c0b0800d011e 0x21c0068161026a 0x40b083010282)))) (q (q (q (w 0x50c0134087801a 0x38413d4027810e 0x7e40be8489026a 0x9c00982970282) (w 0x36006816103a2 0x392013c11301a1 0x10f43ef8001040a 0xa640c682f10262)) (q (w 0x21e009829d052e 0x9c26f408f8702 0x210c14c808f0b1e 0x14e2013c013052e) (w 0xa743ab8381010e 0x21e00982971086 0x414269814709e9 0x210c3ab8087004e))) (q (q (w 0xdaa013c013053a 0x21e0098027077e 0xa64246882d0ddd 0x20140bd408f8026) (w 0xbfc3b280e503ee 0xcac3ba89e70786 0x404782990912 0xc040cd8131071e)) (q (w 0x4b40928577001a 0x21c00980270216 0x3941a0842681a3 0x4c14c848b0912) (w 0xdaa047c08f03f2 0x177a070c7df05e6 0xb04070808f0266 0x21c18081310002))))) (q (q (q (q (w 0x4b4068883f0aee 0x21e0098027024a 0x1cec180866b0b1d 0xa64043851b0a6e) (w 0x494096810b0336 0x2002013c0270026 0x42c3ea81d100fe 0x21e00680130596)) (q (w 0x26407381030269 0x88434381d10eb6 0xa4c0068273010e 0x1f540a040878026) (w 0x4c0068087052e 0xddc3ea87d6810f 0x34624e850e811f 0x23c04385130faa))) (q (q (w 0x19a2043c027001a 0x38604380130586 0x66c070884312fd 0x2043c013010e) (w 0x12ec14540e18ff2 0x1d5c49f4103895e 0x61a083c7d7013e 0xa740a08107025a)) (q (w 0x21c07b875b052e 0x26a207bc0270026 0x66c009887f052e 0x7743ea4107801a) (w 0x3400980f7020e 0x3442894087810e 0xa5c1d9814081a3 0x744009829d0fae)))) (q (q (q (w 0x1f5207bc027026a 0x3dc068410783c6 0x4c0138087020e 0x28c0724027801a) (w 0x4d408780ef018e 0x4ac14c808f00fe 0x27c009876b03a2 0x31c072407f8e56)) (q (w 0x4ac450829906f2 0x1954026809f0096 0x9c39580130ed6 0x1fe180807e809b) (w 0x7b44db88410891 0x1cac0cd801300fe 0x340268301004e 0x4c013812b0052))) (q (q (w 0x4c41e8026801b 0x9c0958195001a 0x1984000400d8026 0x1360f788a6804f) (w 0x36009800d0e61 0x3424b401383ea 0x2043c64b00ff 0x1cac0d7408f8f3e)) (q (w 0x20ec018409f8f2a 0x3460d885ba818f 0x5aa07bc00d08c1 0x341ab4107801a) (w 0x135c08a84d28267 0x47c08b84f6826b 0x43c3cb411f826a 0x506006856c826b))))))) (q (q (q (q (q (q (w 0x145a0a3c4030dc1 0x1a140004161801a 0x5ee006818482d7 0x20bec1ff0001) (w 0x10cc00041858402 0x6361c58000830f 0xe420cac6510001 0x3415c41b1883e)) (q (w 0x72600682b2837b 0x118a0e8c4410001 0x107c1a441d7801a 0x78e006840883b7) (w 0xad20f3c2070001 0x107c33f41ed801a 0x7ce20f838e83df 0xda20fac62d0001))) (q (q (w 0xc3c00041fb801a 0x80620f87e083ff 0x2102c74d0001 0x3409f42078e22) (w 0x82640a8000827f 0x1e4a105c41f0ec9 0x3439a420f801a 0x85600682e28423)) (q (w 0x21ba111c6830001 0x219c0004227883e 0x9163f680008473 0x2129c7690001) (w 0x1ffc00042639042 0x9be006843084cf 0x2145c4b70001 0xd3c000427784ee)))) (q (q (q (w 0xa5634b8000851b 0x2159c00d08cd 0x1d9c00042b58fde 0x99620f82648573) (w 0x26ba15dc41f0d61 0x107c4d942bd883e 0xb0620f894e857f 0x642161c41f11bd)) (q (w 0x107c4c14191883e 0x32620f80c885b7 0x2018c0310001 0x23dc00042df9162) (w 0x5e6006817885c7 0x20f5c1eb0001 0xbbc00042e78d22 0x9620f802485db))) (q (q (w 0x263a065c00d0195 0x3437342ef883e 0xbee42b800085ef 0x1b217ec00d0ef9) (w 0x42036c41f001a 0x107c48b4011883e 0x16e02d800085ff 0xec2075c0eb0001)) (q (w 0x341ce4301883e 0xc3e4868000860f 0x2048c0910001 0x3401a408b8116) (w 0xc4e006845e806b 0xb2011c00d0045 0x164000402d883e 0x3420f801680b3))))) (q (q (q (q (w 0x5e0988000801b 0x2098c5850001 0x110c00040c7818e 0xc6649484e08003) (w 0xc7e4cc824d0741 0x1fa190c92700fd 0x278c03f433988a6 0xd2e1fd807e8693)) (q (w 0x1fa1a6c96900fd 0xfec2d8434f88b6 0x32403f43518b52 0xd5e382807e86a7) (w 0x1fa1b4c3fd00bd 0x225c2fe436b814e 0x16741f8859e86ef 0xdf6095804c86f3))) (q (q (w 0x1fa1bfc5ab00fd 0x1cac26e438b8d66 0xd7c042821e871f 0x2b417882f90cce) (w 0x13741728536810b 0x13f428d8119021a 0x43608e838e815b 0x16440dc810f071d)) (q (w 0x2b628d80ad021a 0x436049883103ed 0xc208ec76d0ae9 0x1fa10fc6490192) (w 0x1ea407242f1843a 0xe3e44c807e86bf 0x7761f681dd0d59 0x1f8a1c8c40100fd)))) (q (q (q (w 0xbdc2d8439d8fce 0x1fa1d1c52b0b8a 0x441b543b186d2 0x217444c83e88767) (w 0x21a41ff43bd8b5e 0xecc1de840100be 0x205c02f43bd83e6 0x170a1e3c3ed0802)) (q (w 0xf1c4eb852906e6 0xece1d983bd03ba 0xd5411381970775 0x18fc03f41978766) (w 0xece021807e844f 0xc7c3e943bb814e 0xbc1dd83a113ee 0x9cc0ee803f044a))) (q (q (w 0x1692017c33707da 0xfb42db828f0fa6 0x75e0f081d684e7 0x10f428385c3012e) (w 0x10c1398291090e 0x29c01f802f0dfa 0x65c17683ed066e 0xa22017c1dd044a)) (q (w 0x1cac47084e1131a 0x16fc28f802f0da6 0xcdc42d805f0a0e 0xfc0ee819705da) (w 0x58c03f402f844a 0x1cac47083190512 0x172c0f682250da6 0x216c021805f005e)))))) (q (q (q (q (q (w 0xbb41f683370dfa 0x29c01f81dd032e 0xcdc37e83ba805f 0x75c17a409787da) (w 0x10f405385cb0b86 0x8e424383370dfa 0x65c1f6802f04fe 0x6f20b1c09703ba)) (q (w 0xf20ebc861037e 0x75c10189790dca 0x17c01f809702c6 0x8e419b86fd10b6) (w 0x65c1f6802f04fe 0x934157880c807b 0x40a04bc047044a 0x16fc2e58645049e))) (q (q (w 0x11c04b85c10ab2 0x1cac47083190512 0x17c01e82130da6 0xcdc37e885b0086) (w 0x77401f818b044a 0xbc13f81970472 0x261c03f402f87da 0x25e1fb8160807b)) (q (w 0x2b2081c3f70cc9 0xb942704163854e 0x1e5428f85010232 0x62c17282508317) (w 0x42c3f4829d0f2a 0x65e17f81608317 0xaa40ebc32100bd 0x19a422a866d0022)))) (q (q (q (w 0x62c470808504b2 0x19b40eb40858216 0x4408582c30536 0x6bc14c80ad08ae) (w 0xadc42541d7810a 0x77612e884d1336 0xa4c165829b12fd 0x96414b81dd0102)) (q (w 0x20f417c80670402 0x6bc0c5810b0052 0x6bc02081d7010a 0x62a014c18b010a) (w 0x17a014c0290e56 0xfd42cf40418626 0x1e04110807480cf 0x2060ea81d31286))) (q (q (w 0x1fa042c01b06e1 0x5b403f418b8896 0x19402f840103a7 0x7562a280210112) (w 0x12d4055801f0369 0x75e500807e836b 0x5b401080ab10b2 0x6d411b40ab83aa)) (q (w 0xcfc04980ab0186 0x2ae0b685410112 0xa941b481db1111 0x30c010807e8187) (w 0x16a055c0ab0112 0x1fa055c0ab1376 0xf54010805b0572 0x2ac0448a07096a))))) (q (q (q (q (w 0xf542a483f30672 0x8419580830a8a 0x2240558a07096a 0x20e14f858880b7) (w 0x20c08f86ff0209 0x24c02d80b30532 0x15c32940838dc2 0x10fc2b240578106)) (q (w 0x13e408a829f0aae 0x281c05980570ab6 0x16c14c80890126 0x16e010839080af) (w 0x15c041c089068d 0x17c1b489de80af 0x15c1ad80828157 0x2ce150802280af))) (q (q (w 0x1332061c0af0711 0x19400780f9021e 0x24c022801500ba 0x20c1ad83250112) (w 0x30425e8068801f 0x22400780b7002a 0x3e041835b00ae 0x191403482a10aad)) (q (w 0x15941c0810b0252 0x12d402b80c1008a 0xf8202bc089002a 0x4e409e80570636) (w 0x2dc0078089002a 0x1522007c08306b6 0xcac05c40158626 0x15e041800f06b6)))) (q (q (q (w 0x3c02b8061016d 0x312007c08306b6 0xc8a02bc08911c2 0x3c1ad83810202) (w 0x18c25240618656 0xcac007806100ae 0x206c007c00f054e 0x186493873080af)) (q (w 0x18e2e780a30c5d 0xb3c02f836907a5 0x169c1e7834305a6 0x14f405184a280cb) (w 0x1e34007883080d3 0xa5c14d80648107 0xa841a1836a8113 0x176a060c3fb079e))) (q (q (w 0xd2c22b845100b2 0x7c429e40598b9a 0xd0c15182cf059a 0x1734060805f00b2) (w 0x11ec2e84059879e 0x31604185ce8183 0x164066810188ba 0xa841b480c10112)) (q (w 0x22415480648113 0x31402c810100d2 0xaa429e405980b2 0x1a60d081bc80cb) (w 0x43c150866b0b4d 0x76426540898092 0x22427180c5867a 0x22602c85d50a42)))))))) (q (q (q (q (q (q (q (w 0x9340de81bf0fa9 0x4040418062820b 0x22604485cd0273 0x1bb20dac2a10b4d) (w 0x6fe16882d308f2 0x75616882cf0589 0x173416782cd03e1 0x226044857b0272)) (q (w 0x22409cc2a30a79 0x634017882e83b7 0x1642ea82a903b6 0x17541f380890a7a) (w 0x115c0df405980b2 0xa8c2d3405980b2 0x166044853d00b2 0x1744044c47f03a9))) (q (q (w 0x14f20dfc5a70a7a 0x6fa0eac5a70112 0x1920dfc2a90542 0x8342bd40658112) (w 0x116c16982cd037e 0x83202cc0590ba6 0x116c044c2d3059a 0x3d409c41bf8ba6)) (q (w 0x71c1fb81ab045e 0x3d612680590bae 0x175c1fb80c100fd 0xa8c04f40c180b2) (w 0x6ae04185cc8273 0x4e4151853d0eee 0x174c2dc80590bae 0x30422e85cf08b6)))) (q (q (q (w 0x7c40d580628183 0x2242e982cf059a 0x4e62bd853d08ae 0x4e2044c0890ba5) (w 0x89414641398546 0x15ec06085d50272 0x6ae248857b0112 0x175c16982cd0c3d)) (q (w 0xed40f141db80b2 0x175c1fb814b05f6 0x3d42bd41dd80b2 0x5d40b583e303ba) (w 0x174c02c85d7038e 0x3d62bd85d503b6 0x3d40d3814b0fe9 0x1642eb81c707ee))) (q (q (w 0x176c0ed85d3031a 0x9340de85d50af6 0x71c24881ab0bb6 0x30402c85d70b72) (w 0x15ea07ac1390af6 0x52e02c85d70626 0x173a0b5c15502a5 0x114422e85db03fe)) (q (w 0x3d40df85d50296 0x3062bd80c10272 0x12c193892309c5 0x7c418b83110a7a) (w 0x17341fb82cf059a 0x30614b80c08097 0x1642eb804b0af5 0x404061404b861a))))) (q (q (q (q (w 0x12c2e680c1044a 0x226041808880b3 0x30602585cd0af6 0x18bc04e849f0a05) (w 0x173402c80c10b9e 0x224031409d8096 0x173404e853d00b2 0x1742025c57b0096)) (q (w 0x12c0da804b00ca 0x16604180308097 0x132a031c28504d9 0x1d8c13b86e312ca) (w 0xa9c0ea4065831a 0x12c2c985d1053e 0xc2419586b68097 0x61c076821b063a))) (q (q (w 0x20dc00181f502d2 0xd1a001c153031a 0xe002800300b2 0x98a044c0b70611) (w 0xa540448009068e 0x54c15081b70376 0x164001818d0756 0x63411f80ec8007)) (q (w 0x1ec1a3409d82a6 0x240018153013a 0x42c380819280f7 0x224022866d054e) (w 0x63414f83c30612 0x1ec0a9800302ae 0xb8424082048007 0xb740708003031a)))) (q (q (q (w 0x8542df40038006 0x2264c080fa80f7 0x18a204ec1151389 0x4540e540b7854a) (w 0x27414b85c68183 0x3860088352813b 0x140427081130a75 0x46c17b40ed823e)) (q (w 0x33632580cc81eb 0x392080c19b0045 0x44e04980a31062 0x1fc03480f90b3e) (w 0x1a608082ad0652 0x12c07c80e301dd 0x46e14f873c81c7 0x1eba08fc32f0f35))) (q (q (w 0x4ec277811f0726 0x17c04f852d126a 0xa8c2a485ff0542 0x824262411f852e) (w 0x17a09cc011023e 0x1524150850f013a 0x23c04980b50152 0x47c26281390bca)) (q (w 0x2814107409d8022 0x28438180b10a1e 0x167c04e82a105d2 0x255414b85c70236) (w 0x17ca04ec0110062 0x171a050c45d05be 0xe4c3d440b1853a 0xe4c48f40b58a92)))))) (q (q (q (q (q (w 0x2714370411b8a92 0x19b4395806a823f 0x188a035c009000a 0x1aa09cc6b30006) (w 0x29409081090552 0x2962b585fe80d7 0x22c05287dd0be5 0x23406b861b0d56)) (q (w 0x1ac00280e90e7a 0x1f7409985f28117 0x3a439e808d0116 0xa9c2cf806b000a) (w 0x249a035c1210cda 0x48c154805f1076 0x2c412582f68117 0x9042cf84ef0232))) (q (q (w 0x14b4035850f054e 0x92c07a406b8116 0x1fc22b80a08117 0x167c2ff847f00d6) (w 0x914138406b854e 0x1ac120408d8446 0x17cc054808e80d7 0x29600186aa8143)) (q (w 0x4ec37040a98c36 0x35e152815c8163 0x3a622b86f70b65 0x1ac2a4893501dd) (w 0x15241c980fc81eb 0x13bc41d80fd8e62 0x42c0ce810f0b8e 0x152449a852d01ea)))) (q (q (q (w 0x1cac02640f580d6 0x426035854901ea 0x179408487b709dd 0x1ac2a489350a5a) (w 0x17fc02182fc8213 0x24084880908ae 0x1407a80a30be6 0x2c2002c06b0a92)) (q (w 0x167c14c85c7033a 0x1cac2778935000a 0x1ac2a4809b0a1e 0x6742a4893501de) (w 0x142cf82990b8e 0x283c2ff409b80d6 0x440358549126a 0x2405f8361067e))) (q (q (w 0x142cf809b0be6 0x152449a80b0800b 0x1e5c2cf400980d6 0x17fc39584ef0012) (w 0x27c05085490a5a 0x13ba004c06b000a 0x167c29685ff026a 0x1405080090532)) (q (w 0x3f204dc06b0a92 0xe0449a809b0666 0x4ac14c859f0146 0x152400280a10012) (w 0x24c047400980d6 0x17fc3d080ef0be6 0x142a489350a5a 0x2403589cf0a1e))))) (q (q (q (q (w 0x2604e873c800b 0x2ca025c04b0dd1 0x164004829f144a 0x16611280c28013) (w 0x1492029c0f300a5 0x3cc0b3406b889e 0x26e22b8306811f 0x123a01bc3f3006d)) (q (w 0x25042d2409d8ac2 0x4ec27640a18a76 0x20c18a40b18a8e 0x1b603683148167) (w 0x1fa05fc2bb00fd 0x28c36140c3857a 0x3f61f8852a81eb 0x7b2084c97500fd))) (q (q (w 0x190403f410f848e 0x486259807e8233 0xc5209ac19d0b8d 0x13640a5c0931062) (w 0xb9a074c4e701d2 0x100c39841539066 0x576201839682af 0x59e2ef83f50bfd)) (q (w 0x25320b4c2c100fd 0x39c2d2417583ca 0x115c00641878b7e 0x1fa0d3c0ad033b) (w 0xcac01841ab8072 0x42c01481b58702 0x6ee1fb817a836f 0x1fa0dfc9ab00fd)))) (q (q (q (w 0x115c07b41d580b2 0x7761fa81fa83b7 0xa2202bc0570e15 0x14320f0c319022e) (w 0xdbc03f409b8136 0x79633b807e83c7 0x1f020f6c26500fd 0xd042d641f5831a)) (q (w 0x7fe212842303f2 0x166a101c5530b35 0x32a102c59f07e6 0x16642938603049a) (w 0x83607f807e8413 0x1b8207ec0fd0a59 0x7ec2db420f8bda 0x1a4c15280c88427))) (q (q (w 0x86e109817b0426 0x86c110c1b703d9 0x244259421b8022 0x244324422f8436) (w 0x86c1178693054a 0x86c001863f00fe 0x42c48981ae8437 0x86e079821b045f)) (q (w 0x10e211bc0110315 0xa944b9423f81e6 0x1541ba42418436 0x8fc2d6824100be) (w 0xc31f807f0436 0x86e10d8603046e 0x943344147828e 0x163436483a2804b))))))) (q (q (q (w 0x86c1fd830d004a 0x51e079822f028e 0x1b241a880cb0a55 0x1b840018a0b0b1a) (w 0x86c20183fb061a 0x4142ca40cb828e 0x5a20a3c5bb0bd2 0x7b20b4c0110196)) (q (w 0x5a60b480110106 0xa9402f80250e09 0x1dc329402582d2 0x197c265802d074a) (w 0x1de19882a50322 0x1cfc28684bd0a69 0x20c2d8831501ce 0x1dc152805f06d2))) (w 0x5a407980250cda 0x4b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136901345615986),(1,15772475506),(2,16107331696),(3,837768498281513083),(4,1080982120619196528),(5,9150296712868308394014),(6,7919788142),(7,14161666199),(8,1007731),(9,1117010367546867822),(10,8855148791199837839390),(11,136902151192690),(12,16712081486),(13,136905372786857),(14,7933045807684426907800),(15,136903090692231),(16,13893034107),(17,1080990366084055158),(18,41210956502033205564790396739819667487),(19,136903291977842),(20,942113),(21,16711999695),(22,614091105937086966688518373491),(23,16174653495),(24,14430093426),(25,864758206583922735),(26,67077793439799),(27,4464621029225151258671),(28,136347428249630),(29,7084369463005371957271),(30,837756400029253662),(31,1974305),(32,95665699864689),(33,1884271),(37,14351814606019314769930),(38,83566574952471),(40,15704481879),(41,12482502683),(43,1761487),(44,126456320417847),(45,932345736099323951),(47,1425454),(48,131955221340271),(49,292766414593589277),(50,8892389116447989096562),(51,1080963973576777782),(52,337599989024353938238641815247747604021279),(53,544983388365709337),(54,963872583026892910),(55,6715263393615835422751),(56,67078330392679),(58,9187564043223227007144),(59,41210956511948513680618504104751407219),(60,927847081589579835),(61,864756007023673403),(62,842216563175317526),(63,8188248174),(64,1121528813869998255),(65,15503909071),(66,75264524646616314158694552),(67,1117019163639890030),(68,510087517065621115426339807258),(69,292766415063326745),(70,68311393191214651712667762),(71,6899902022266128687127),(72,132506655055986),(74,12281446446),(75,549502384041549871),(77,70727768807156594573172760),(78,614090803668666511791135604766),(79,12886196257),(80,7084387480700872556558),(82,1080990917987287151),(83,16174211127),(84,131955220693103),(85,8633859932003519160335),(86,12214255649),(87,126451823632439),(88,70727990267159722550624282),(89,127007486066774),(90,594273484366368263637007982624),(91,824202164665835546),(92,7674777888649368551563),(93,128653062004760),(94,136905372819534),(95,1035945570227609710),(96,2914878327861612371993),(97,1117019159613300846),(98,132506923163793),(99,118208238592114),(100,136351656632435),(101,74962293187187616357408799),(102,9150620994039563894894),(103,100612898152512),(104,927847081589350431),(105,136905372827879),(106,1121528812259508302),(107,72542301333788649318506522),(108,15704481856),(109,128655075270710),(111,409845160357371926),(112,136351656599662),(113,122407096755090495409217558),(114,14362787926),(116,39881525622729315280997228589797867551),(117,136901278662770),(118,864778000075456545),(119,17594266632214),(120,1117024664419229808),(122,35667554821614120716255263),(123,67078128787503),(124,17594266599438),(125,17594266632206),(126,131957099716636),(127,1080992565912526906),(128,1080990362594361391),(129,106110456291358),(130,8892389055965251952672),(131,1035945574254198894),(132,8633913982896099409950),(134,8523328107242841112599),(135,101709188136992),(137,8523328107235927908375),(140,1117019165787373678),(141,594273485252019158503968333856),(142,100059182383134),(143,824202164665835542),(144,9150548933142964453434),(147,1121528813870252205),(152,129754990026866),(153,67077591982135),(154,1080969474289303585),(155,98967590600871),(156,131953073209455),(157,211686776753045521),(158,124804368777350),(159,63229301415995),(160,67078129066063),(162,118210386133016),(163,614091105937077959489799962656),(164,1360508812254935739502189928356846109486022690),(165,1040445325859012631),(167,16711999602),(168,1040396942515298334),(169,136903627292786),(171,12952920143),(172,1040455772629491847),(173,6752017273473676345373),(174,10671218767),(175,7600923336368410181665),(176,67077927714871),(177,10670751777),(178,4169428079254035619857),(179,131955220668506),(181,8671010155020405497970),(182,1035945572643561502),(183,102256729120790),(184,1121525514999611506),(185,1053947878404218944),(186,1085494517749325969),(188,292764215570325529),(189,64878904459323),(190,102816485367922),(191,864777999538143265),(192,1058470171138973835),(193,1058470170803527819),(194,99517816004722),(195,864793387331739675),(196,864758206584152111),(197,67078330409070),(198,129208120270962),(199,837769589873172507),(200,74962293205220706565341299),(201,1058472916629209118),(202,842271545871089778),(203,128650578870327),(204,1085496718316134569),(206,7718420535),(207,34760712756848120325087279),(211,100063276548129),(212,1053948428160032798),(213,1116959785179602974),(214,12281847919),(215,105563720646689),(216,15705333875),(217,4353823459647710224415),(218,14429716594),(219,1761313),(220,106115086336030),(221,531487985532100655),(222,35737886392352),(223,9150620990737002381370),(224,819754099772031030),(225,569514683359254693258908262431),(228,35738154893360),(229,2914833287466285522969),(232,16712114290),(233,8486466131096257806366),(234,1035930177064779831),(235,8634112141279972212766),(237,549502381759848495),(238,544998784414474319),(240,614076294640216609290952581153),(241,128655813427310),(242,7896026205549476298782),(243,102816350888050),(245,136904365981810),(247,1116998268691046464),(248,355825057190502431),(249,15436898419),(250,1085496718316388466),(251,963870386419859479),(253,66528171901019),(254,1058432781971808286),(255,460550571205613790633027887159),(256,15503908979),(257,1035941176207597622),(258,1080990366620835894),(259,118209782112370),(260,9150404765174504841247),(261,14430101619),(262,8855491099956159103034),(263,6751918201978455588895),(264,292766414593564689),(265,9150422793319929831482),(266,64878568759355),(268,864757656627036224),(270,16711630971),(271,136353267761271),(272,1116959785515597857),(273,136904365719666),(275,128655343665262),(276,4390617853758443618327),(277,927843788423544859),(280,1085497266461221009),(282,824220858578337824),(284,136905036890226),(286,9187523510829668032686),(289,69520097276047193354272799),(290,124256962101362),(297,1121511768487010418),(298,8855301933380123099169),(299,16712081601),(300,14362001441),(303,1080969471201878075),(306,136353804116083),(307,124257364779122),(308,9150449851752139046976),(310,35738154827808),(311,64878367170607),(323,279807698286494396312000520223),(325,16711614578),(327,9150449853955188408377),(344,132506990731409),(345,63229099958319),(346,927828392308236318),(347,517963990765625375),(351,1035941171979771982),(356,69518547749527408559251482),(362,8560329705972183711912),(364,8855148803294063091727),(365,837756400364838942),(369,963869287847886962),(370,1302673),(371,16712007794),(374,16712081522),(375,12483256435),(376,136901680873582),(383,15704481907),(384,837769594504372278),(387,67078129016879),(389,1116998272919207993),(391,16711491698),(393,67078129066031),(394,14362820694),(399,837769594503962681),(400,1080977168454828079),(404,9150666030035837517881),(418,136905573720217),(420,1053968770467315830),(422,1035927978041565294),(423,67077592113207),(425,1116992771334234222),(426,136905372786861),(427,1053955570690605103),(428,67078129041473),(431,7896026148918587023374),(433,4464575984431777832985),(436,11677851755),(437,132499339329591),(438,16175161537),(439,15705055355),(440,9187523489386238115992),(441,4243043903368260198426),(443,131957099716698),(444,1080992565644091446),(445,3210089279036695240729),(446,869283242459783191),(447,1080992568865407094),(450,75264524642109965081100456),(451,194621209395299),(452,1035930181091385402),(453,1080992565107310710),(454,15705358563),(455,1053968764830138415),(456,67078128984111),(458,1117019165250486383),(459,1302574),(460,136905372278937),(462,132506990731490),(464,12483256440),(467,124807254859944),(468,515045623493308057539496787994),(469,8523413684433464967302),(470,15705235579),(471,136904768413877),(472,95665699864683),(473,15436038262),(480,136904701190297),(482,508942495779127313),(484,128653464657950),(490,132505581248651),(498,1080969473349263407),(500,1531950),(519,1121528809910419486),(535,16711819448),(543,409860003831472150),(562,12953460790),(566,14363025563),(591,13892837529),(595,864758206785503319),(597,14315123789751604543522),(598,16711688345),(600,950361788171845811),(601,1117010367815278650),(604,1117010365936230430),(606,13892788369),(607,292759816382890001),(610,1080944184179867760),(612,136905372393641),(613,132506923434160),(616,132506856382671),(620,391843406298734618),(621,1121528264315601077),(643,544971293066715168),(652,7600878300365559554063),(679,508942495779250208),(687,355810211166109718),(688,1116992773750186014),(695,950326597691981850),(697,98968060395688),(725,131957100691567),(758,3357663238224448061471),(781,131956832059503),(785,131956831797359),(789,7600896253739697168406),(792,9150620953899537244219),(799,15704998011),(804,136353804632183),(805,136354878374007),(807,579412159856348615777823473678),(809,113812742217870),(815,132506923630800),(817,16174932128),(820,1974432),(821,265729972281516046),(822,1695904),(826,1117005969500332110),(829,100066296184886),(830,1080977170870689822),(832,1116998272918937664),(837,16712081592),(838,118211460325518),(845,1080992564033478686),(846,1035941174596984862),(847,1053955573106466846),(850,927847083804196911),(853,131957100494959),(854,16175169712),(857,131957100232815),(858,355801964828901393),(860,7600923336367873310753),(861,517946946456313882),(863,7084382987553988771984),(870,544983387358937113),(880,1499182),(890,4464643520833666670617),(894,132506990731472),(898,128656685785135),(901,14430101654),(903,3947959048583220944910),(917,1253521),(920,1581102),(924,6715263390866586460175),(926,131953878589552),(929,211686776753012753),(933,1121528813870252208),(938,549504033309073455),(949,13893116057),(951,936862535235526815),(957,136904701657257),(963,517963990832963606),(967,1121528814205984976),(970,105563720712225),(973,1058460275534078091),(974,128656820789446),(979,128655343706227),(980,391843406298734606),(983,409845160357371918),(984,128658364301519),(985,131952066560054),(986,16175161513),(988,63228026216474),(989,3357699267022003896351),(990,1085462078800461854),(992,132506923581646),(1001,72846488431799445993488416),(1010,16712106215),(1018,15503999142),(1041,247715023881977881),(1042,1117019165250478158),(1048,127008023109782),(1055,927828394320977935),(1057,1581201),(1059,1085496717980688557),(1070,129207784399021),(1071,129207784300717),(1076,1085496717980590253),(1084,1121528814205984944),(1085,136905036882101),(1086,136905372598448),(1087,124806650757288),(1090,8855148803289835233310),(1092,1040418382992457758),(1100,128658296397871),(1109,517946396499173398),(1116,1035926881885814886),(1119,9150620988537844391975),(1122,391843957598109727),(1127,355810761995763743),(1137,1121528812259319953),(1140,1040445877024596103),(1142,126457662529583),(1143,126458199982199),(1145,1703969),(1149,1310865),(1153,544971292731113504),(1157,508942495779258400),(1160,16711999672),(1161,16174547089),(1164,4464621008333423632416),(1171,131955220668463),(1177,7083959587057078362126),(1181,3209999211442194341917),(1185,136905372786872),(1186,963870381855465495),(1192,614080523592887207447593484319),(1197,1117019162029252638),(1201,864793391291850816),(1204,126456051982451),(1208,124807523311784),(1210,1053944577990287390),(1212,136355146326136),(1219,102265185591326),(1220,1117010369157455950),(1221,409844610467241998),(1224,102264782938136),(1225,1117024661198004336),(1228,102266796204086),(1231,126458199466074),(1232,136353804116058),(1233,1117024663345487984),(1240,1117024656970113136),(1242,113262180917326),(1252,1117010364996706320),(1253,102264246067216),(1254,1080990366889271354),(1265,128658297176175),(1266,126456320450662),(1267,10603683867),(1269,1117024664419237999),(1274,131953677172766),(1275,105565599522880),(1276,1085496712611577990),(1280,1053968767246000158),(1283,118211393020039),(1287,67076316872730),(1293,1035941176878686272),(1297,1117019164310954048),(1299,1035941176207663182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x5a62ca80790d75 0x32c07985a90456 0x86e082858e83db 0x8be1f383310df9) (w 0x1ec211bc02503da 0x7b411b823f8662 0x7b60488025804a 0x16a40f689890429)) (q (w 0x1eec18a42378196 0x1b842ca80910483 0x16a40fa82370e0a 0x4820fac0250196) (w 0x6341ce41218042 0x4841fe85b107ce 0x5ba090c2a500be 0xc54090858f0146))) (q (q (w 0x4860fa802503da 0x1ec4032c32d00c9 0xec20f6c02503ea 0xcd409d80b11392) (w 0x17c073847f03da 0x3cc0908091054a 0x2c601281f500ca 0xb8c4fc81850489)) (q (w 0x664434818102b2 0xaac3d88083031a 0x940fa80f30162 0x852012c1f50662) (w 0x1dc33640b1889e 0x1dc15985fc80ef 0x20c18a82a500be 0x48606580250bbe)))) (q (q (q (w 0xa944d083b10bf9 0x84090809100ca 0x19606580250bbe 0x1942df82090b59) (w 0xcd44794025804a 0x32c06880f3035e 0x7742d94025804a 0x102032c5a90b6e)) (q (w 0x12c2554041854a 0x3240a086168097 0x34601280648197 0x185c090c15b0a61) (w 0x112c07b86e082b3 0x7ea0acc01102b2 0x5642f285e9035a 0x1aea068c02501a2))) (q (q (w 0x194073859f04be 0x32c0ee802501a2 0x5a4012801101a2 0x94068806501ce) (w 0x59c0c5860280cb 0x196008802500ca 0x16b42d981ad0425 0x80413240cb804a)) (q (w 0x35e07380d681a3 0x3460d680d10019 0x23a4359879b0989 0x1fc06b8333054a) (w 0x99206bc9b1000a 0x34406b41598106 0x9403280cb0022 0x32c02085fe8197))))) (q (q (q (q (w 0x194008802502b2 0x167c19480e88083 0x32e0208065004a 0x8b2068c1f90291) (w 0x34412484d90296 0x73c13682830502 0x3460fc80e70736 0x32406883f106a5)) (q (w 0x168c2db85710c0a 0xc2c026822c81a3 0x7e406884f30e56 0x34606485b70b46) (w 0xb5c18a83410365 0xccc02e83230106 0x246402f83c509be 0x344064858f051e))) (q (q (w 0x4403280410196 0x73c108851a81a3 0x20c18a84d909ba 0xd041d440d781ce) (w 0x17c02e8083062a 0x35c199807f07ee 0x4406580d101ce 0x32e02080c900ca)) (q (w 0x93404189451155 0x32c2d686030b32 0x4d2020c0650082 0x196020802501e6) (w 0x6b400882210081 0x1cac35c40cb80ca 0x3cc03f83f502be 0x4403281b704ca)))) (q (q (q (w 0x12f428740658082 0x12f427f40d184aa 0x78445540d789be 0x1741d440e9815a) (w 0x25c02f80e90666 0x28c06880d701ce 0x3cc1a080cb015a 0x45c12c8011004a)) (q (w 0x19402081b7022a 0x5fc25e850880bb 0x10408a806500ba 0x5042dd404181e6) (w 0x33c03f405d8022 0x32e041824080cb 0x4402e80650b22 0x172032c5a50b7e))) (q (q (w 0x171c032810b0cda 0x106012804103de 0x264c2ff820f0b65 0x17601285e5004a) (w 0x16cc02e80a50429 0x17602080250bfe 0xb5c1b280530add 0x24c152805f03e2)) (q (w 0x12cc2d88303023e 0x83c02080030c7e 0x16a403c823480cb 0x2a403f805d00ca) (w 0x104001863f004a 0xa94143805e80cb 0x1942ef85ad0bfa 0xc01280a900ba)))))) (q (q (q (q (q (w 0x87c03f405d8082 0x2a431f805d00cb 0x17602080250006 0x12ca03cc0831345) (w 0x113c05940a58106 0x1e405281210153 0x4e203cc05d004a 0x94010807f054a)) (q (w 0x1e603c805d0082 0x1e402e80830c91 0x3460208002814b 0x18fc05280250419) (w 0xfc410a40d781a2 0x1eec1bc807e81d3 0x18fc06b8083062a 0x1e402e802501a2))) (q (q (w 0xddc1ac405d814a 0x29402e80030c7e 0x252020c041004a 0x9a42d285bf0bda) (w 0x171c4fb85bb07ea 0xc5202ec0250082 0x16fc06780830162 0x1042e385cb0b4a)) (q (w 0x171202ec05d004a 0x17434080d101d2 0x1042df85a50b8e 0x3cc04f4025804a) (w 0x1432012c0250083 0x19c2ca405d897a 0xc4c30b406780fe 0x256395850e80f3)))) (q (q (q (w 0x9402180250185 0x940df40a58022 0xa94044805e8163 0x1a32044c02101e6) (w 0x208c27f40c3865e 0x1cac1e284de819f 0x16cc2c7851d019e 0xa3c2db863f0436)) (q (w 0x22605880530112 0x15c02f89510c05 0x940438119054a 0x17b42fd40b18112) (w 0x17c03f844d104a 0xf544fc40cf854a 0x3462688207140e 0x35e285872b09d5))) (q (q (w 0x33e06780d10231 0x21a068c2f30cbd 0x2960528025019e 0x33e07780930e15) (w 0x17c0e3863104d9 0x9403f80f1054a 0x21c04480b1014a 0x2dc4da40a5804a)) (q (w 0x12c11640b18042 0x9d41408283039a 0x158c24885071216 0x31439e847f0bf2) (w 0x124027805f1396 0xe8431f89b500aa 0x2c44cc831f01f6 0x1260298089014a))))) (q (q (q (q (w 0x12407780cf1289 0x224052847f0162 0x94021404980a6 0x286c10a40498092) (w 0x1694511807a8097 0x12a027c0250092 0x288c2df8187019e 0x90402480250b4a)) (q (w 0x100402f82a50b22 0x942e185a5009e 0x10602080490b7e 0xe12024c33b0cbd) (w 0x5d403a81d9075e 0xcec1dc81270e96 0x16540c786b48097 0x8741a6404f89ba))) (q (q (w 0x2261c4807e80f7 0xee402481b10095 0x21e41f681c08093 0x250c040837104c2) (w 0x38200dc3b90036 0xc0f1404b8532 0x4c02580308103 0x12c001836f0532)) (q (w 0x2962f687308097 0x2c62cc85950b1e 0x2de025821d02c1 0x2de05b82990161) (w 0x12e05b80170095 0x166205bc43f0b31 0x4da052c595014a 0x20c03640c582aa)))) (q (q (q (w 0x12c14c819d0602 0x33e14c899880db 0x20c406782990025 0x163c05b804b0126) (w 0x19ac28d40138532 0x3cc25681f6819f 0x24c41880130532 0x2dc2c740138096)) (q (w 0x202009c0130532 0x20c14c864900da 0x4cc009406d8096 0x12c059806d043a) (w 0x12e14d83688027 0x1b614c81570b29 0xc52040c1570b51 0x17fc2d98083056e))) (q (q (w 0x2ce009805f07ee 0x63c04187b90629 0x26a05bc2990b32 0x184c0fc86f50ed6) (w 0x17c24a84930b62 0x2cc05b822f06d2 0xc2ce409b8026 0x26c11f81388167)) (q (w 0xa6c04d80030026 0x2de00980610137 0x1b604d806d0025 0x1cc4315837d0cd1) (w 0x1b605b809b00da 0x167c2ff80cb0b65 0x4c14d805f07ee 0x95c00980610532))))))) (q (q (q (q (q (q (w 0x11740bd401380da 0xa640d3801280c3 0x16cc15b85fe80db 0x6dc12c806d07ee) (w 0x2b204dc05f0026 0x6dc12c829900c2 0x26e14d809a80c3 0x9ea05bc10b0cc5)) (q (w 0x11e422e80f50346 0x2dc115873103f2 0x2b4079806102ae 0x4c0db82590532) (w 0x2dc04040618136 0x4c04d806100da 0x2b422e838a80c3 0x18fc00981b704b2))) (q (q (w 0x184001829b0532 0x17c05b835680db 0x6dc12c80ad08ba 0xa6431f806d0026) (w 0x4e03080030536 0x752030c1b7020d 0xa64030406d8026 0x8e14d80228103)) (q (w 0xd3204dc29b0c45 0x157c4da40b78802 0xa6400980888197 0x7cc14d81908113) (w 0x163c3b5804c81c3 0xbbc018404d8532 0x163c051804d062a 0x38c2d6404d8532)))) (q (q (q (w 0x5341cf8387098e 0xf3c008829b00be 0xa642c783890aaa 0x16bc10e85b7076e) (w 0x27342d98089009a 0x81403f404d8026 0xa644b480228113 0x6d418a40238026)) (q (w 0x19ea071c0a306fa 0x3a614c830d0256 0x38c074870b03ed 0x8c07982990126) (w 0x1b4052402382de 0x8c30d804d0532 0xdf40da40238026 0x5bc14c8999128a))) (q (q (w 0x134011847908fe 0x13602c83b28047 0x21f432540938026 0x24c021846500fe) (w 0xa6401180130662 0x24e47687308087 0x296021801300da 0xa6405280430161)) (q (w 0x8c00980e08087 0x4c2052c043043a 0x19b42658007058e 0x26641f3802f0f6a) (w 0x10c01182990662 0x4c400340b1814a 0xbc3e087b512e2 0xa64058899907ce))))) (q (q (q (q (w 0x1e05280430046 0x202011c09300fd 0x198c00980070136 0x23bc01180070216) (w 0xa6400381b70026 0x26443b580ca8047 0xa6c02f814d0d9a 0x4c4f283a100a6)) (q (w 0x2b40db82590146 0x1e0118299000e 0x5c3254023844e 0x16ac14c802312d2) (w 0x75200bc0070026 0x18fc03640238c7e 0x244c00b4043800e 0x198c4f1802280db))) (q (q (w 0x13c0098007002e 0x5c331829900da 0x4c33189e300c2 0x5c14c80070c7e) (w 0x10c037858e802f 0x4c14d805f1132 0x5c0968299000e 0x1c0818548800f)) (q (w 0x5e00381aa8027 0x8e11184b103d5 0xf2021c0070351 0x15242a283f300b2) (w 0x75a01ec29d000e 0xdb431f8059000e 0x19b41a4404f807a 0xdb431f804f024a)))) (q (q (q (w 0x193a01ec03d00b2 0x1a6c02f8885107e 0x1860cd81e8809f 0x188a036c19b0555) (w 0x66c359406f8336 0x24e0cd86be8103 0xeaa04dc19b05a9 0x1dbc02f40a58336)) (q (w 0x32e42f805e8163 0xb205cc19b0171 0x66c055402d8336 0x3860cd823c8157) (w 0x13a00dc01b00bd 0x6dc12c404f8336 0xa6404181e480bf 0x67400140438086))) (q (q (w 0xf402180e3807a 0x5a01ec29d000e 0x13a00bc0e30c7e 0x1cc401e800701c6) (w 0x5c12b8843053a 0xdb414e8013002f 0x1c02585468027 0x6e414e8013002e)) (q (w 0x14e2003c299000e 0x3440584013827e 0x41401a8548802f 0x1c020853b0a8a) (w 0xd60038041130e 0x1a7201ec0710a89 0xf42a4807f0cc6 0x16401a89870216)))))) (q (q (q (q (q (w 0x5a01ac0070082 0xe5c01a40178662 0x10e00389f6807b 0x1c17283e51205) (w 0x13401a803d0086 0xc7c19b87d28087 0x1c02183e713ee 0x272a021c04d044a)) (q (w 0x19b44da816505ca 0x17c08589e50e7a 0xd4021804d007a 0xd6021810b0cd2) (w 0xe8401a89eb03a9 0xe5403f403d806a 0x153401e8059002e 0xe440038041006a))) (q (q (w 0xe8401a860d00b2 0x8740264017806a 0x2f200bc017006b 0xe5c29c403d861a) (w 0x12e1cb853a8087 0x14ec4f383730a29 0x1c00b80250a72 0x1e1c2df404d872e)) (q (w 0x894280803b06ce 0x169448c85b28077 0x13e003804d0b6e 0x13401c81bb0b8d) (w 0x13c0038017004a 0x6f40cf816080b3 0x13c026824d08f2 0x9401c807900b2)))) (q (q (q (w 0x11e40268007002e 0x582027c029009e 0xea02cc00712c6 0x20c07285cb093e) (w 0x89429d80590d4a 0x1340038017004a 0x5ec08285b68077 0x1c00b80250072)) (q (w 0xb202cc03b009e 0x1e6198866d0246 0xee01d8105009d 0xec2a680790bd1) (w 0x5c01280590806 0xfc027804d000e 0xc00b4025809e 0x1fd2012c0250077))) (q (q (w 0x111c3f2403f826e 0x26a01fc77b007e 0xfc0a180cb077e 0x10f422b81fe807f) (w 0x80407283bf08d6 0x9401f8383043a 0x1d200bc225002e 0x964a183c104c2)) (q (w 0xea01fc007013d 0x22c2954017802e 0x1e9c0b0403b8a1a 0x115c1bf404d802e) (w 0x1aaa027c0170f4e 0x24ec07e40598106 0x89434d805901ca 0x5c02680ff009e))))) (q (q (q (q (w 0xe5c01f404f872e 0x20403f404f809e 0x115c3d3804f00b3 0x85c26d404f802e) (w 0x5c11282230046 0x1040214023809e 0x53c1c64043800e 0x13c02180238046)) (q (w 0x1c0364043802e 0x246401185b680db 0x1c2d28017009e 0x89a021c0430b66) (w 0x17c22e801701fe 0x10402540438086 0xe5c04e404b800e 0x5c31f80070082))) (q (q (w 0x13c00b8023044a 0xe44ba80148047 0x8c00b80070082 0x5c02c8022802b) (w 0x2ba01cc015043a 0x13c00a8039029e 0x20411340158086 0x2ba011c0170046)) (q (w 0x54079802302a2 0x12a00ac043009e 0x5c2e281730312 0x8e00a80a7000e) (w 0x1a7c01cc23f1401 0x10400b8015009a 0xad2021c397000e 0x1c020807f0072)))) (q (q (q (w 0x5c31f8043014e 0xc1a01cc397002a 0x10400b854712ea 0xe400a80a7000e) (w 0x5c31f836a8087 0x127c01d404b802a 0x12c1fe87050b62 0x5c02180390046)) (q (w 0x212011c035002f 0x1c01183b9004a 0x5c00a802f044a 0x14da00bc089002b) (w 0x1c02080150dc2 0x5a012c3970047 0x1b84012821d12d2 0xd60078152802f))) (q (q (w 0x87403f805711dd 0x5410280070082 0xe63708015023a 0x10201dc20b017d) (w 0xe400385370056 0xe63708397002a 0xc3400c80410239 0x1b8400a80070072)) (q (w 0x256c02d85448033 0x10400c80150a6e 0x10040434039800e 0x10e00c80150b36) (w 0xa9c02180151331 0xe442a240398072 0x5403b85368087 0x1c02080390326)))))))) (q (q (q (q (q (q (q (w 0x840fe87550a92 0x642a6853b0a6e 0x12e0038041002a 0x8403f80830971) (w 0x12c2a383fd0a6e 0x10400a80390032 0xc1c2a34021800e 0x164418087548097)) (q (w 0x167a026c015000e 0x8400c804d00f2 0xf3c0598015000e 0x1672026c039002a) (w 0x542c7804d04de 0x13601082a70032 0xe2027c2a70b45 0x54027804d0152))) (q (q (w 0x1b400c40218042 0x8410e803a8073 0x283a01dc01900de 0x1d540b6899f00a6) (w 0x4f419f80a1000a 0xc8c05c8027008a 0x8cc11d870b011a 0xb9c145830f05e6)) (q (w 0x1c0e8832b068a 0xe400f821d0032 0x84015803b0042 0x1c06a4005807e) (w 0x1400fc021061a 0x146c0e38062800b 0x16442c7859f0043 0x64015c015000e)))) (q (q (q (w 0x58c00f8005054e 0x382002c015000a 0x23bc10a4019877e 0x542c785990062) (w 0x5e00b80050c36 0x5a00fc0710a99 0xae01580178dc2 0xe6003804112b5)) (q (w 0x1042a489870625 0x186c1788017000e 0x90c15f403b800a 0x5c026c00508a6) (w 0x11640188314809f 0x14e01d80050b5e 0x116406b837b0bc1 0x140398031062a))) (q (q (w 0x16601d804f002e 0x267c22c80e70591 0x14018405b862a 0x16402d803b009e) (w 0xec00b804f00a6 0x5b42298030802f 0x1401d80170a8a 0x19a00bc02b054e)) (q (w 0x8743708005002a 0x26643aa402b804a 0x5400385910b3e 0x64c4ba403b8056) (w 0x10403f804f85b6 0xac49382a7000e 0xbc400b803b000a 0xae002802b124e))))) (q (q (q (q (w 0x2c28a82850391 0x20fc387400b8e56 0x112c0e388890016 0x152429c853b0a7e) (w 0xac00b80050a9a 0x2e01280070082 0x1c2c880210b1d 0x9400582a7002a)) (q (w 0x2e00a800b0f66 0xac22a82010629 0x5c005814f002e 0x5e28c80ce8017) (w 0x7a00cc1b10031 0x1c0208545130e 0x19f40bd8192803f 0x12e408480050a72))) (q (q (w 0x10433e800b036e 0xa9c00f8005000e 0x7e00a800b015a 0x2b4003804113e9) (w 0x7e00f80150016 0x3b41c0825b085d 0x2b400f810b000e 0x42c47d80150016)) (q (w 0x540b1401f8016 0x2e005801f0043 0x1c02080330a7d 0x1044c3401f800a) (w 0x100c01c807f000e 0x1c020853f0046 0x279c13c4025800a 0x7c225888902ee)))) (q (q (q (w 0x14ec28a82850a9a 0x1c020804f0a72 0x80a00fc023004a 0x8e3708005002a) (w 0x1fc229803111dd 0x87400280150b36 0x8e01186e1003e 0x9600288ed05e1)) (q (w 0x114c4778129018d 0x37409d80f709ba 0x163c2ca859b0a36 0xae10e8005002a) (w 0x9600f80250045 0x8c015825b0d15 0x7a015c00b003e 0x134018403985e2))) (q (q (w 0x960028023004a 0xe422c81c30b85 0xac011800511da 0x8e0038025062a) (w 0x1514002869d0025 0x74c01180050062 0x87400280230d3a 0x1b8400d4013803e)) (q (w 0x6e0058015000e 0x1400a80170b1d 0xfb403a40178036 0xee41d784c901a6) (w 0x2c009801f002e 0x2c1aa840e802f 0xfc00b801f0026 0xca00bc3970027)))))) (q (q (q (q (q (w 0x1c2ca80c90602 0xa9c00b8005002a 0x100c03d801b8026 0x5c00a80050b2a) (w 0x250a00bc013054e 0x163c28d8285021e 0x2c00a80070b22 0x5c00d8013054e)) (q (w 0x4a003c0130042 0x54002859502ba 0x5c4cc8064802f 0x4c1538005002a) (w 0x1400382ec800b 0xd1c0f540058016 0x2e14b8004800f 0x12009c17d0009))) (q (q (w 0x9f40024015832a 0x6e14f8004802f 0x1200fc3e90009 0x79c00240218546) (w 0x9643d80048047 0x12015c2530009 0x60c002403384ce 0xee1d380048073)) (q (w 0x1201fc85d0009 0x23c0024041908e 0x260048004809b 0x14ea002c07d0009) (w 0x13e2a685371206 0x7a029c2d706b9 0x1bc00640598202 0x16202dc969003e)))) (q (q (q (w 0x246400f405992d2 0x22fc46785e880bf 0xe64285405f80be 0x1961c8859a80c7) (w 0x10042fd87af0a51 0x30c0724067803e 0x69402388c509d6 0x170c1268067008a)) (q (w 0xd3447684010c1a 0x7c021800b003e 0x25a400f806512d2 0x1be1c8801e80db) (w 0x11c2f088e309d5 0x264031407180aa 0x1bc45c807101f2 0x1b40208969003e))) (q (q (w 0x7c02181f300b6 0x25a400f838f12d2 0x1064b4801f00ca 0x14a202dc0b7003d) (w 0x16c00585c30222 0x25a400f80430082 0xf9c01240418022 0x1832012c0590082)) (q (w 0x2c2e180251206 0x1fc0d08066804b 0x15144b4801f004a 0x1944b4801f0722) (w 0x7c1c78969003e 0x96014801112d2 0x2ac2e2817900b9 0x65c1fe81a10e0a))))) (q (q (q (q (w 0x3e2014c00b003e 0xa40cb87050226 0x115c0258025003e 0x7a014c2ff003e) (w 0x6400f4041860e 0x104064845501ca 0x146a00cc2ff0b3a 0x10e2cc80418f5e)) (q (w 0x6601480190049 0x14ec01781050f79 0x2442014c0190016 0x25a025c54f048e) (w 0x7c01485490022 0x76c00581468053 0x16600c8011003e 0x1e3c0248093085d))) (q (q (w 0xbc1f3805910f2 0x9400c800b003e 0x44190801e8093 0x32024c04908ae) (w 0x7c2e3805987ee 0x25202dc03d0016 0xb640b081a102f2 0x16c008835f012e)) (q (w 0x6400f8083007a 0x1240148457004a 0x1240418024807b 0x171c1fb821880b7) (w 0x17600585cb003e 0xb6198872b0059 0x3e402382b109c1 0x2c00f805d07ce)))) (q (q (q (w 0x28c01e80250032 0x176014805b01ca 0x7c008809700d1 0xf4024802908ae) (w 0xac4279404980ba 0x1ea4023810507ce 0x16c072805d0092 0x6400f8029007a)) (q (w 0x12c2c84029804a 0x34a01ec01f0016 0x6401e859f07ce 0x3201ec0250052) (w 0x32400f85950806 0x7a006c029007a 0x12601e80c900b2 0x167c07c802d0219))) (q (q (w 0x64005801f0092 0x94006803d0a6e 0xc4c00f400d8052 0xf9c158402d8192) (w 0x1ce4008802d0b3e 0xa429b803d001a 0x6c012801f0032 0x461828038801b)) (q (w 0x84005809f0019 0xf5c2368016801b 0x9ac24380130056 0x744145830f0076) (w 0x6c018801382e2 0x153c08d4017801a 0x16440e585ba8033 0x3401840258a76))))))) (q (q (q (q (q (w 0x6401285008053 0x77c09740198616 0x1ab4334813110fe 0xf9c3da87c10076) (w 0xa407287950032 0x6c00b800d003e 0x117428c80f8802f 0x16ec02680048033)) (q (w 0xeb403f40058b22 0x7c00b80258e0a 0x10c060801e8057 0x19d2016c01f00aa) (w 0xac0168a27029e 0xae0a2800d000a 0x1c14002805106b1 0xac072801f002e))) (q (q (w 0xac07281f70032 0x7a002c795003e 0x14403f4019804a 0x7c382801901ca) (w 0x116c0a785448033 0x14dc00680190ac2 0x8400d8017000a 0x4e0068012800b)) (q (w 0x9a00bc00d0069 0x3400d8017003a 0xdc0078052802f 0x16442e185cb0e16) (w 0x153c00d801f0106 0x7c00480170616 0x2600680050036 0xb743fa80c50149)))) (q (q (q (w 0x7c0c68245007e 0x5aa007c00d0036 0xfc00a857305d6 0x63400780330022) (w 0xd8c2e5400f801a 0x4628085910b86 0x56072830b0a9e 0x13bc16b80450ca5)) (q (w 0x185c25f806b0f52 0x542a4859f0a1e 0x3940fb80130022 0x3c00d801f0012) (w 0x8c4097400f800a 0x1400783e70cda 0x16441a785c2801f 0x134400440118036))) (q (q (w 0x53a004c00f000a 0xcac3d84013801a 0xd1a00ac00f000a 0xe3411181eb0046) (w 0x240068015001e 0x226406c8010802f 0x1ac4bc4011803e 0x129a00cc3590176)) (q (w 0x4400c85a301b6 0x5c195879d05ae 0x39400a889911de 0x6c00f800f0012) (w 0x2c0108795000a 0xec1f58238800b 0x34000830f01d6 0x60068171000a))))) (q (q (q (q (w 0x17a004c0b5003d 0x184356400f838e 0x1cac00f83e70f6a 0x3c0044011800a) (w 0xbc0084009803e 0x13840238932801f 0x16fc002801f0e56 0x39400780088023)) (q (w 0x400680030052 0x146402040038022 0xe00f80030b32 0x1d0c27480df09a9) (w 0x15c004c0e50146 0xc002801f0e56 0x137439c898a8007 0x146c00f80050e56))) (q (q (w 0x13a001c0030b32 0x1cac26b81c50002 0x7c001853b000a 0xc2000c09f0036) (w 0x7ac0118007006a 0x3e2001c00d0446 0x2406d40078452 0x1400f872b075a)) (q (w 0x2600083c90002 0x20fc1ab83e5000d 0x3400f80830122 0x1439580090002) (w 0x2ac1ac40078022 0x39432480a301f2 0x24000801f000e 0x4400980050e56)))) (q (q (w 0x1c39c8042800f 0x1e002872b003e 0xe3444c80030199 0x24000801f000e) (w 0x4c1c68002800f 0x14ec26b81c5009e 0x1400f872b000e 0x8400d809f0002)) (w 0x16 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h95 h97 h108 h110 h112 h114 h126 h136
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u109 := (R u126 (R u112 (R u110 Z2358 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2367 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2369 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2371 110) 112) 126)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u100 := (R (R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106) u114 114)
  have u36 := (R u100 Z1799 100)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1271,(R u63 Z2824 63),(R Z4130 u109 109)⟩,⟨(R u65 Z434 65),Z1501,(R u126 (R u110 Z3220 110) 126),(R u65 Z434 65)⟩,⟨Z755,Z1854,Z3925,Z755⟩,⟨Z1065,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),(R Z4024 u109 109),Z1065⟩⟩,⟨⟨(R u100 Z176 100),(R u82 Z1329 82),Z2930,(R u100 Z176 100)⟩,⟨Z529,(R u127 (R u95 Z1594 95) 127),(R u63 Z3273 63),Z529⟩,⟨(R u112 Z810 112),(R (R Z2008 u111 111) u119 119),(R Z3947 u78 78),(R u112 Z810 112)⟩,⟨Z1139,(R Z2619 u179 179),Z4047,Z1139⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),(R u95 Z1379 95),(R u126 Z2992 126),(R (R (R Z298 u66 66) u78 78) u102 102)⟩,⟨Z559,(R u95 Z1638 95),Z3706,Z559⟩,⟨(R u82 Z902 82),Z2076,Z3970,(R u82 Z902 82)⟩,⟨Z1184,Z2682,Z4071,Z1184⟩⟩,⟨⟨Z342,Z1436,Z3071,Z342⟩,⟨Z628,(R u100 Z1780 100),Z3903,Z628⟩,⟨Z967,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3996,Z967⟩,⟨Z1225,(R (R Z2752 u119 119) u125 125),Z4108,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1282,(R Z2881 u184 184),Z4154⟩,⟨(R u65 Z447 65),Z1514,(R u63 Z3232 63),(R u65 Z447 65)⟩,⟨(R Z772 u111 111),(R (R (R Z1900 u97 97) u102 102) u109 109),(R Z3930 u109 109),(R Z772 u111 111)⟩,⟨Z1074,Z2513,Z4030,Z1074⟩⟩,⟨⟨(R u100 Z187 100),Z1351,(R Z2938 u185 185),(R u100 Z187 100)⟩,⟨Z542,(R u127 (R u95 Z1599 95) 127),Z3325,Z542⟩,⟨(R u112 Z821 112),Z2021,(R Z3955 u78 78),(R u112 Z821 112)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2630,Z4053,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z309,Z1399,(R (R Z3015 u106 106) u114 114),Z309⟩,⟨Z597,Z1649,Z3816,Z597⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2114 u97 97) u106 106),Z3977,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1192,(R u100 Z2692 100),Z4076,Z1192⟩⟩,⟨⟨Z347,Z1440,Z3112,Z347⟩,⟨Z656,Z1790,(R Z3908 u109 109),Z656⟩,⟨(R u82 Z1000 82),(R (R Z2297 u46 46) u173 173),Z4008,(R u82 Z1000 82)⟩,⟨Z1229,Z2783,Z4112,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1287,Z2898,Z4159⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),(R u126 Z1535 126),(R u63 Z3237 63),(R (R (R Z510 u66 66) u78 78) u106 106)⟩,⟨Z780,(R Z1979 u167 167),Z3937,Z780⟩,⟨(R u82 Z1107 82),(R (R Z2539 u97 97) u114 114),Z4035,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1367 u31 31) u155 155),Z2958,(R u65 Z226 65)⟩,⟨Z547,(R (R Z1627 u31 31) u160 160),Z3491,Z547⟩,⟨(R u18 (R u1 Z833 1) 18),(R u112 Z2045 112),(R Z3959 u78 78),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1158,(R (R Z2645 u119 119) u123 123),Z4060,Z1158⟩⟩,⟨⟨Z317,Z1404,(R u63 Z3025 63),Z317⟩,⟨(R Z615 u108 108),(R u34 (R u1 Z1668 1) 34),Z3866,(R Z615 u108 108)⟩,⟨Z951,(R u34 Z2131 34),Z3983,Z951⟩,⟨Z1210,(R Z2722 u181 181),(R Z4083 u109 109),Z1210⟩⟩,⟨⟨Z352,Z1446,(R (R (R Z3122 u108 108) u123 123) u128 128),Z352⟩,⟨(R (R Z668 u78 78) u109 109),(R u100 (R u98 Z1826 98) 100),Z3915,(R (R Z668 u78 78) u109 109)⟩,⟨(R u82 Z1011 82),(R Z2302 u173 173),Z4013,(R u82 Z1011 82)⟩,⟨Z1233,(R u63 Z2808 63),Z4119,Z1233⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1322 82),(R (R Z2909 u119 119) u128 128),Z4165⟩,⟨Z518,(R u127 (R u95 Z1586 95) 127),(R u63 Z3244 63),Z518⟩,⟨Z788,Z1985,(R Z3943 u78 78),Z788⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2561 18) 34),(R Z4040 u109 109),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u95 Z1372 95),(R Z2963 u125 125),(R u65 Z237 65)⟩,⟨Z555,(R (R Z1631 u31 31) u160 160),Z3559,Z555⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 (R u100 Z2055 100) 112),Z3965,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u95 Z1169 95),Z2678,Z4065,(R u95 Z1169 95)⟩⟩,⟨⟨Z333,Z1429,(R u63 Z3035 63),Z333⟩,⟨Z619,Z1763,Z3899,Z619⟩,⟨Z962,(R Z2196 u171 171),Z3987,Z962⟩,⟨Z1218,Z2736,Z4097,Z1218⟩⟩,⟨⟨Z396,(R (R Z1471 u31 31) u157 157),(R u63 Z3137 63),Z396⟩,⟨(R (R Z747 u31 31) u143 143),(R u100 (R u98 Z1838 98) 100),Z3921,(R (R Z747 u31 31) u143 143)⟩,⟨Z1053,(R u63 Z2399 63),Z4019,Z1053⟩,⟨Z1248,(R u63 Z2817 63),(R Z4125 u109 109),Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1274,(R u63 Z2826 63),(R Z4131 u109 109)⟩,⟨(R u65 Z440 65),Z1502,(R u126 (R u110 Z3222 110) 126),(R u65 Z440 65)⟩,⟨(R u95 Z756 95),Z1866,Z3926,(R u95 Z756 95)⟩,⟨Z1069,Z2488,Z4026,Z1069⟩⟩,⟨⟨Z184,Z1337,(R Z2933 u185 185),Z184⟩,⟨Z531,(R u127 (R u95 Z1595 95) 127),Z3317,Z531⟩,⟨(R u112 Z812 112),(R (R Z2009 u111 111) u119 119),(R Z3949 u78 78),(R u112 Z812 112)⟩,⟨Z1142,(R Z2620 u179 179),Z4048,Z1142⟩⟩,⟨⟨(R (R (R Z299 u66 66) u78 78) u102 102),(R u95 Z1384 95),Z2995,(R (R (R Z299 u66 66) u78 78) u102 102)⟩,⟨Z560,(R u95 Z1640 95),Z3756,Z560⟩,⟨(R u82 Z906 82),Z2089,(R Z3971 u109 109),(R u82 Z906 82)⟩,⟨Z1187,(R u100 Z2683 100),Z4073,Z1187⟩⟩,⟨⟨Z344,Z1437,(R Z3093 u188 188),Z344⟩,⟨Z631,(R u100 Z1781 100),Z3904,Z631⟩,⟨Z969,(R (R (R Z2221 u108 108) u111 111) u123 123),(R Z3997 u109 109),Z969⟩,⟨Z1226,Z2753,Z4109,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1283,(R Z2883 u184 184),Z4155⟩,⟨(R u65 Z449 65),(R Z1522 u62 62),(R u63 Z3233 63),(R u65 Z449 65)⟩,⟨Z777,(R (R (R Z1903 u97 97) u102 102) u109 109),Z3934,Z777⟩,⟨Z1076,Z2525,Z4031,Z1076⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1363 u31 31) u155 155),Z2946,(R Z188 u66 66)⟩,⟨Z544,(R u95 Z1600 95),Z3327,Z544⟩,⟨(R u112 Z822 112),(R u112 (R u100 Z2042 100) 112),(R Z3956 u78 78),(R u112 Z822 112)⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R Z2641 u119 119) u123 123),Z4054,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z310,Z1400,(R u63 Z3019 63),Z310⟩,⟨Z608,(R Z1658 u128 128),Z3849,Z608⟩,⟨Z917,(R (R (R Z2115 u97 97) u106 106) u109 109),Z3978,Z917⟩,⟨Z1197,(R u100 Z2693 100),Z4077,Z1197⟩⟩,⟨⟨Z349,Z1441,(R (R (R Z3118 u108 108) u123 123) u128 128),Z349⟩,⟨Z658,Z1791,Z3912,Z658⟩,⟨(R u82 Z1007 82),(R (R Z2298 u46 46) u173 173),Z4010,(R u82 Z1007 82)⟩,⟨Z1230,(R u126 Z2788 126),(R Z4114 u109 109),Z1230⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1299 18),Z2901,Z4160⟩,⟨Z512,(R u126 Z1539 126),(R u63 Z3238 63),Z512⟩,⟨Z782,(R Z1982 u167 167),Z3938,Z782⟩,⟨(R u82 Z1108 82),(R u34 (R u18 Z2551 18) 34),Z4036,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u95 Z1368 95),(R (R Z2959 u123 123) u125 125),(R u65 Z231 65)⟩,⟨Z548,(R (R Z1628 u31 31) u160 160),Z3493,Z548⟩,⟨(R u18 (R u1 Z838 1) 18),(R u112 Z2046 112),Z3962,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u95 Z1160 95),(R (R Z2646 u119 119) u123 123),Z4061,(R u95 Z1160 95)⟩⟩,⟨⟨Z318,Z1413,(R u63 Z3029 63),Z318⟩,⟨(R Z616 u108 108),(R u34 (R u1 Z1669 1) 34),Z3895,(R Z616 u108 108)⟩,⟨Z952,Z2170,Z3984,Z952⟩,⟨Z1212,(R Z2726 u181 181),Z4091,Z1212⟩⟩,⟨⟨Z353,Z1447,(R (R Z3123 u108 108) u128 128),Z353⟩,⟨Z724,(R u100 (R u98 Z1828 98) 100),Z3916,Z724⟩,⟨Z1021,(R u63 Z2394 63),Z4014,Z1021⟩,⟨Z1235,(R u63 Z2811 63),Z4120,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1323 82),(R (R Z2910 u119 119) u128 128),(R u65 Z128 65)⟩,⟨Z519,(R u127 (R u95 Z1588 95) 127),(R (R u63 (R Z3247 u31 31) 63) u191 191),Z519⟩,⟨Z789,Z1988,(R Z3944 u78 78),Z789⟩,⟨Z1129,Z2594,Z4044,Z1129⟩⟩,⟨⟨(R u65 Z238 65),(R u95 Z1373 95),(R (R Z2964 u123 123) u125 125),(R u65 Z238 65)⟩,⟨Z556,(R u95 Z1633 95),Z3601,Z556⟩,⟨(R u82 (R u65 Z864 65) 82),(R u100 Z2056 100),Z3966,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u95 Z1172 95),(R u100 Z2679 100),Z4067,(R u95 Z1172 95)⟩⟩,⟨⟨Z335,Z1430,(R u63 Z3036 63),Z335⟩,⟨Z620,(R u100 Z1777 100),Z3900,Z620⟩,⟨Z963,Z2211,Z3988,Z963⟩,⟨Z1222,(R (R Z2747 u119 119) u125 125),Z4099,Z1222⟩⟩,⟨⟨Z402,(R (R Z1473 u31 31) u157 157),(R u63 Z3138 63),Z402⟩,⟨(R (R Z748 u31 31) u143 143),(R u100 (R u98 Z1841 98) 100),Z3922,(R (R Z748 u31 31) u143 143)⟩,⟨Z1058,(R u63 Z2401 63),Z4020,Z1058⟩,⟨Z1260,(R u63 Z2820 63),(R Z4127 u109 109),Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1277,Z2859,Z4149⟩,⟨(R u65 Z441 65),Z1503,(R u126 (R u110 Z3223 110) 126),(R u65 Z441 65)⟩,⟨(R u95 Z758 95),Z1894,Z3928,(R u95 Z758 95)⟩,⟨Z1070,Z2499,Z4028,Z1070⟩⟩,⟨⟨(R u100 Z185 100),Z1341,(R Z2934 u185 185),(R u100 Z185 100)⟩,⟨Z539,(R u127 (R u95 Z1597 95) 127),Z3318,Z539⟩,⟨(R u112 Z813 112),(R (R Z2010 u111 111) u119 119),(R Z3950 u78 78),(R u112 Z813 112)⟩,⟨Z1148,Z2623,Z4050,Z1148⟩⟩,⟨⟨Z300,(R Z1391 u123 123),(R u126 Z2998 126),Z300⟩,⟨Z562,Z1644,Z3765,Z562⟩,⟨(R u82 Z907 82),Z2106,Z3975,(R u82 Z907 82)⟩,⟨Z1190,(R u100 Z2690 100),Z4074,Z1190⟩⟩,⟨⟨Z345,Z1438,(R Z3094 u188 188),Z345⟩,⟨Z633,(R u100 Z1782 100),Z3906,Z633⟩,⟨(R u82 Z997 82),(R (R Z2222 u111 111) u123 123),(R Z3998 u109 109),(R u82 Z997 82)⟩,⟨Z1227,(R Z2778 u62 62),Z4110,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1285,(R Z2884 u184 184),Z4156⟩,⟨(R u65 Z450 65),(R u126 Z1530 126),(R u63 Z3234 63),(R u65 Z450 65)⟩,⟨Z778,Z1958,Z3935,Z778⟩,⟨(R u18 Z1089 18),(R (R Z2537 u97 97) u114 114),Z4032,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1364 u31 31) u155 155),Z2947,(R u1 Z213 1)⟩,⟨Z545,Z1606,Z3328,Z545⟩,⟨(R u112 Z823 112),(R u100 Z2043 100),(R Z3957 u78 78),(R u112 Z823 112)⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R Z2642 u119 119) u123 123),(R Z4055 u109 109),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨Z314,Z1401,(R u63 Z3023 63),Z314⟩,⟨(R Z613 u108 108),(R u34 (R u1 Z1663 1) 34),Z3854,(R Z613 u108 108)⟩,⟨Z935,(R u34 Z2119 34),Z3979,Z935⟩,⟨Z1200,(R Z2695 u114 114),Z4079,Z1200⟩⟩,⟨⟨Z350,Z1442,(R (R Z3119 u123 123) u128 128),Z350⟩,⟨(R (R Z666 u78 78) u109 109),Z1792,Z3913,(R (R Z666 u78 78) u109 109)⟩,⟨(R u82 Z1009 82),(R (R Z2299 u46 46) u173 173),Z4011,(R u82 Z1009 82)⟩,⟨Z1231,(R u126 Z2794 126),Z4116,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1316 82),(R (R Z2906 u119 119) u128 128),Z4162⟩,⟨Z513,(R u126 Z1541 126),(R u63 Z3241 63),Z513⟩,⟨Z783,(R Z1983 u167 167),(R Z3940 u78 78),Z783⟩,⟨(R u82 Z1109 82),(R u34 (R u18 Z2557 18) 34),Z4038,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1369,(R (R Z2960 u123 123) u125 125),(R u65 Z232 65)⟩,⟨Z551,(R (R Z1629 u31 31) u160 160),Z3495,Z551⟩,⟨(R u18 (R u1 Z840 1) 18),Z2047,Z3963,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u95 Z1163 95),Z2647,Z4062,(R u95 Z1163 95)⟩⟩,⟨⟨Z320,Z1424,(R u63 Z3030 63),Z320⟩,⟨(R Z617 u108 108),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R Z3896 u78 78),(R Z617 u108 108)⟩,⟨Z953,(R Z2193 u171 171),Z3985,Z953⟩,⟨Z1215,Z2732,Z4093,Z1215⟩⟩,⟨⟨Z384,Z1454,(R u63 Z3135 63),Z384⟩,⟨Z729,(R u100 (R u98 Z1829 98) 100),(R Z3918 u78 78),Z729⟩,⟨Z1023,(R u63 Z2396 63),Z4017,Z1023⟩,⟨Z1236,(R u63 Z2814 63),Z4121,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1325 82),(R Z2911 u128 128),(R u65 Z129 65)⟩,⟨Z522,(R u127 (R u95 Z1589 95) 127),(R u63 Z3269 63),Z522⟩,⟨Z791,Z1997,(R Z3945 u78 78),Z791⟩,⟨Z1135,(R Z2615 u179 179),Z4045,Z1135⟩⟩,⟨⟨(R u65 Z239 65),Z1375,Z2965,(R u65 Z239 65)⟩,⟨Z557,(R u95 Z1635 95),Z3613,Z557⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 Z2057 112),Z3967,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1178 u119 119),Z2680,Z4068,(R Z1178 u119 119)⟩⟩,⟨⟨Z336,Z1432,(R u63 Z3037 63),Z336⟩,⟨Z621,(R u100 Z1778 100),Z3901,Z621⟩,⟨Z964,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3994,Z964⟩,⟨Z1223,(R (R Z2748 u119 119) u125 125),Z4103,Z1223⟩⟩,⟨⟨Z404,(R Z1498 u125 125),(R u63 Z3139 63),Z404⟩,⟨(R (R Z749 u31 31) u143 143),(R (R u100 Z1850 100) u108 108),Z3923,(R (R Z749 u31 31) u143 143)⟩,⟨Z1059,(R u63 Z2402 63),Z4022,Z1059⟩,⟨Z1265,(R u63 Z2821 63),(R Z4128 u109 109),Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1280,(R Z2880 u184 184),Z4153⟩,⟨(R u65 Z446 65),Z1512,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u65 Z446 65)⟩,⟨(R u95 Z767 95),(R (R (R Z1899 u97 97) u102 102) u109 109),Z3929,(R u95 Z767 95)⟩,⟨Z1072,Z2511,Z4029,Z1072⟩⟩,⟨⟨(R u100 Z186 100),Z1350,(R Z2935 u185 185),(R u100 Z186 100)⟩,⟨Z541,(R u127 (R u95 Z1598 95) 127),Z3324,Z541⟩,⟨Z820,Z2011,(R (R Z3951 u78 78) u109 109),Z820⟩,⟨(R (R Z1151 u31 31) u151 151),Z2624,Z4051,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z308,Z1394,(R u126 Z3004 126),Z308⟩,⟨Z565,Z1646,Z3773,Z565⟩,⟨(R u82 Z910 82),(R (R (R Z2112 u97 97) u106 106) u109 109),Z3976,(R u82 Z910 82)⟩,⟨Z1191,Z2691,Z4075,Z1191⟩⟩,⟨⟨Z346,Z1439,(R Z3096 u188 188),Z346⟩,⟨Z634,Z1789,Z3907,Z634⟩,⟨(R u82 Z998 82),Z2233,Z4006,(R u82 Z998 82)⟩,⟨Z1228,(R u126 Z2781 126),Z4111,Z1228⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1286,Z2897,Z4158⟩,⟨(R u65 Z452 65),(R u126 Z1533 126),(R u63 Z3235 63),(R u65 Z452 65)⟩,⟨Z779,Z1959,Z3936,Z779⟩,⟨(R u82 Z1103 82),(R (R Z2538 u97 97) u114 114),Z4034,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1366 u31 31) u155 155),Z2948,(R u65 Z221 65)⟩,⟨Z546,Z1617,Z3488,Z546⟩,⟨(R Z824 u78 78),(R u100 Z2044 100),(R Z3958 u78 78),(R Z824 u78 78)⟩,⟨(R u95 Z1157 95),(R Z2644 u123 123),Z4059,(R u95 Z1157 95)⟩⟩,⟨⟨Z315,Z1403,(R u63 Z3024 63),Z315⟩,⟨(R Z614 u108 108),(R u34 (R u1 Z1666 1) 34),Z3857,(R Z614 u108 108)⟩,⟨Z950,(R u34 Z2125 34),Z3982,Z950⟩,⟨Z1202,Z2700,Z4081,Z1202⟩⟩,⟨⟨Z351,Z1444,(R (R (R Z3120 u108 108) u123 123) u128 128),Z351⟩,⟨(R (R Z667 u78 78) u109 109),(R Z1798 u97 97),Z3914,(R (R Z667 u78 78) u109 109)⟩,⟨(R u82 Z1010 82),(R (R Z2300 u46 46) u173 173),Z4012,(R u82 Z1010 82)⟩,⟨Z1232,(R (R Z2802 u102 102) u114 114),Z4118,Z1232⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1319 82),(R (R Z2907 u119 119) u128 128),Z4163⟩,⟨Z517,(R u127 (R u95 Z1583 95) 127),(R u63 Z3242 63),Z517⟩,⟨Z785,(R Z1984 u167 167),(R Z3942 u78 78),Z785⟩,⟨(R u82 Z1113 82),(R u34 (R u18 Z2560 18) 34),Z4039,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1370,(R (R Z2961 u123 123) u125 125),(R u65 Z233 65)⟩,⟨Z554,(R (R Z1630 u31 31) u160 160),Z3496,Z554⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 (R u100 Z2054 100) 112),Z3964,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u95 Z1166 95),Z2652,Z4063,(R u95 Z1166 95)⟩⟩,⟨⟨Z330,Z1427,(R u63 Z3031 63),Z330⟩,⟨Z618,Z1746,Z3897,Z618⟩,⟨Z961,(R Z2195 u171 171),Z3986,Z961⟩,⟨Z1217,Z2733,Z4095,Z1217⟩⟩,⟨⟨Z387,(R (R Z1470 u31 31) u157 157),(R u63 Z3136 63),Z387⟩,⟨(R (R Z745 u31 31) u143 143),(R u100 (R u98 Z1837 98) 100),Z3919,(R (R Z745 u31 31) u143 143)⟩,⟨Z1038,(R u63 Z2398 63),Z4018,Z1038⟩,⟨Z1247,(R u63 Z2815 63),Z4122,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u82 Z1328 82),Z2912,(R u65 Z130 65)⟩,⟨Z524,(R u127 (R u95 Z1592 95) 127),(R u63 Z3271 63),Z524⟩,⟨Z794,(R (R Z2005 u111 111) u119 119),(R Z3946 u78 78),Z794⟩,⟨Z1136,(R Z2616 u179 179),Z4046,Z1136⟩⟩,⟨⟨Z244,(R u95 Z1378 95),(R Z2991 u62 62),Z244⟩,⟨Z558,(R u95 Z1637 95),Z3639,Z558⟩,⟨(R u18 (R Z900 u2 2) 18),Z2064,Z3969,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,(R u100 Z2681 100),(R Z4069 u109 109),Z1182⟩⟩,⟨⟨Z341,Z1433,Z3042,Z341⟩,⟨Z622,(R u100 Z1779 100),Z3902,Z622⟩,⟨Z966,(R (R Z2218 u108 108) u111 111),Z3995,Z966⟩,⟨Z1224,(R (R Z2750 u119 119) u125 125),(R Z4104 u109 109),Z1224⟩⟩,⟨⟨Z405,Z1500,(R u63 Z3140 63),Z405⟩,⟨(R (R Z750 u31 31) u143 143),Z1852,Z3924,(R (R Z750 u31 31) u143 143)⟩,⟨Z1064,(R u112 (R u110 Z2476 110) 112),Z4023,Z1064⟩,⟨Z1268,(R u63 Z2823 63),(R Z4129 u109 109),Z1268⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
