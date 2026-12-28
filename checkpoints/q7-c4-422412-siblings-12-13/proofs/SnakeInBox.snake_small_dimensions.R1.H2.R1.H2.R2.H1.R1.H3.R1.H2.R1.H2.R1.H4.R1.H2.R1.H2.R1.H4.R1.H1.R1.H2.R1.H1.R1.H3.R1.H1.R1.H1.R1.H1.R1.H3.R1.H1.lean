import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2568496 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816283967642) (lf 1056887) (lf 141838208024582)) (node (lf 100615582834823) (lf 14832738507) (lf 3391835) (lf 100615582834823)) (node (lf 819750800968704134) (lf 122610379350171) (lf 105565599039546) (lf 819750800968704134)) (node (lf 1466419) (lf 130307833036972) (lf 1466419) (lf 1466419))) (node (node (lf 900812294115631238) (lf 139100906021045) (lf 3514795) (lf 900812294115631238)) (node (lf 6107127819) (lf 63228026216531) (lf 3457393) (lf 6107127819)) (node (lf 129204361732267) (lf 139103053766861) (lf 1917034) (lf 129204361732267)) (node (lf 1482931) (lf 134706483716275) (lf 1482931) (lf 1482931))) (node (node (lf 3154239499) (lf 175930450911280) (lf 3162407) (lf 3154239499)) (node (lf 8117288054694580748428) (lf 16443449557) (lf 3383707) (lf 8117288054694580748428)) (node (lf 15906250925) (lf 16040927459) (lf 15906250925) (lf 15906250925)) (node (lf 12282388647) (lf 16980549845) (lf 12282388647) (lf 12282388647))) (node (node (lf 12013723795) (lf 7047028807) (lf 3408193) (lf 12013723795)) (node (lf 1417385) (lf 1777753) (lf 128653061865496) (lf 1417385)) (node (lf 1071952929991475342) (lf 13355992207350703931434) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1531963) (lf 8255332411) (lf 1531963) (lf 1531963)))) (node (node (node (lf 9799024774) (lf 35738222026781) (lf 1949918) (lf 9799024774)) (node (lf 819738705199775878) (lf 14832738445) (lf 3318163) (lf 819738705199775878)) (node (lf 11879653543) (lf 122610245066955) (lf 138550948364346) (lf 11879653543)) (node (lf 102816619602099) (lf 1958063) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 11476787339) (lf 106115557138589) (lf 3424537) (lf 11476787339)) (node (lf 102814874558603) (lf 133605361377491) (lf 3424627) (lf 102814874558603)) (node (lf 102816082649227) (lf 139103053652125) (lf 102816082649227) (lf 102816082649227)) (node (lf 1548469) (lf 134156727894194) (lf 1548469) (lf 1548469))) (node (node (lf 96216999387271) (lf 1679561) (lf 3506479) (lf 96216999387271)) (node (lf 8117414157133615890572) (lf 12618104419557713788950) (lf 3506559) (lf 8117414157133615890572)) (node (lf 8707709976289488486540) (lf 130857454813350) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1499317) (lf 7986667575) (lf 1499317) (lf 1499317))) (node (node (lf 14161436819) (lf 13490512009) (lf 3547567) (lf 14161436819)) (node (lf 1368103) (lf 119311441666201) (lf 119857237147676) (lf 1368103)) (node (lf 35737416622097) (lf 130307900137643) (lf 35737416622097) (lf 35737416622097)) (node (lf 67623924883483) (lf 2072701) (lf 67623924883483) (lf 67623924883483)))) (node (node (node (lf 10134560903) (lf 68723570860061) (lf 3162371) (lf 10134560903)) (node (lf 7969714099905612644488) (lf 183623408467982) (lf 3342691) (lf 7969714099905612644488)) (node (lf 1384585) (lf 999920078253867162) (lf 128655746220096) (lf 1384585)) (node (lf 102816619585683) (lf 1657395038864932912) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 13624500363) (lf 139100905906333) (lf 3359007) (lf 13624500363)) (node (lf 120409073868939) (lf 981902380739747986) (lf 3252619) (lf 120409073868939)) (node (lf 1053937981860438154) (lf 1135028616763637916) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1499191) (lf 68727329415253) (lf 1499191) (lf 1499191))) (node (node (lf 88520417992845) (lf 1630279) (lf 3424567) (lf 88520417992845)) (node (lf 19193315342) (lf 122609976631495) (lf 128652524994576) (lf 19193315342)) (node (lf 1360113478899384334) (lf 1908841) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1499289) (lf 2007257) (lf 1499289) (lf 1499289))) (node (node (lf 1237015) (lf 7181262859) (lf 3457359) (lf 1237015)) (node (lf 100617059377319) (lf 977398781112287384) (lf 1425454) (lf 100617059377319)) (node (lf 4362477609) (lf 1062978719843958954) (lf 4362477609) (lf 4362477609)) (node (lf 11585104749883086422042) (lf 114852675792889672121417788) (lf 11585104749883086422042) (lf 11585104749883086422042)))) (node (node (node (lf 13355835527) (lf 106115557187757) (lf 3293443) (lf 13355835527)) (node (lf 50031738724379) (lf 663569) (lf 3391851) (lf 50031738724379)) (node (lf 32438747488267) (lf 1810525) (lf 138552827412566) (lf 32438747488267)) (node (lf 837769598330101906) (lf 111830139851395719213367346) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 1171471) (lf 1581121) (lf 3490079) (lf 1171471)) (node (lf 121506840682651) (lf 14564368595) (lf 3375485) (lf 121506840682651)) (node (lf 12684992683) (lf 23757406307) (lf 12684992683) (lf 12684992683)) (node (lf 1396180759362289702) (lf 16443662549) (lf 1396180759362289702) (lf 1396180759362289702))) (node (node (lf 1812111379) (lf 13490512007) (lf 3391803) (lf 1812111379)) (node (lf 106113677861009) (lf 999917878962176150) (lf 105563317338136) (lf 106113677861009)) (node (lf 792729753094504590) (lf 59930564976683) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1581225) (lf 8389615707) (lf 1581225) (lf 1581225))) (node (node (lf 47832447000599) (lf 128656552321162) (lf 3424599) (lf 47832447000599)) (node (lf 100617059360903) (lf 12765696388745191309338) (lf 119858981978166) (lf 100617059360903)) (node (lf 97318524493969) (lf 139104127639757) (lf 97318524493969) (lf 97318524493969)) (node (lf 103366643826858) (lf 139104597278908) (lf 103366643826858) (lf 103366643826858))))) (node (node (node (node (lf 1138823) (lf 1548349) (lf 1007735) (lf 1138823)) (node (lf 118207768879239) (lf 15906480331) (lf 3473755) (lf 118207768879239)) (node (lf 3288670247) (lf 121510733439179) (lf 119859250413626) (lf 3288670247)) (node (lf 32439284441139) (lf 138554371571884) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 900812294652502150) (lf 103916399599773) (lf 3547567) (lf 900812294652502150)) (node (lf 6107389979) (lf 120410953392339) (lf 3482023) (lf 6107389979)) (node (lf 102815948431499) (lf 121510733389981) (lf 1982578) (lf 102815948431499)) (node (lf 12685058227) (lf 134706483585203) (lf 12685058227) (lf 12685058227))) (node (node (lf 3154239495) (lf 12953460897) (lf 3359023) (lf 3154239495)) (node (lf 8117414157133615939732) (lf 16443482325) (lf 3408255) (lf 8117414157133615939732)) (node (lf 12684992653) (lf 15638225095) (lf 12684992653) (lf 12684992653)) (node (lf 12282388631) (lf 16980549813) (lf 12282388631) (lf 12282388631))) (node (node (lf 14161207443) (lf 14027399367) (lf 3473729) (lf 14161207443)) (node (lf 1482921) (lf 14564384981) (lf 138548666662936) (lf 1482921)) (node (lf 1450033) (lf 131407546245323) (lf 1450033) (lf 1450033)) (node (lf 33539064487963) (lf 8255266907) (lf 33539064487963) (lf 33539064487963)))) (node (node (node (lf 1105927) (lf 68723839311931) (lf 1056893) (lf 1105927)) (node (lf 1253401) (lf 8707854109071898132620) (lf 3514795) (lf 1253401)) (node (lf 1384615) (lf 122610245066907) (lf 117660629778496) (lf 1384615)) (node (lf 133602945179827) (lf 8657936433) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 13624270987) (lf 139101174472885) (lf 3490073) (lf 13624270987)) (node (lf 120407060603019) (lf 120410953375891) (lf 3506547) (lf 120407060603019)) (node (lf 129205167055019) (lf 1135028616763703500) (lf 129205167055019) (lf 129205167055019)) (node (lf 1482901) (lf 134156727763122) (lf 1482901) (lf 1482901))) (node (node (lf 79174434898054) (lf 1745097) (lf 3522863) (lf 79174434898054)) (node (lf 1812127759) (lf 12618104419557713690646) (lf 3539327) (lf 1812127759)) (node (lf 1433647) (lf 127558517047462) (lf 1433647) (lf 1433647)) (node (lf 1581239) (lf 1684411689229533238) (lf 1581239) (lf 1581239))) (node (node (lf 7748434236364146507923) (lf 15638143177) (lf 3195205) (lf 7748434236364146507923)) (node (lf 30239724216359) (lf 14564384921) (lf 1277980) (lf 30239724216359)) (node (lf 4362477615) (lf 1071986469458690250) (lf 4362477615) (lf 4362477615)) (node (lf 11585104750433446281258) (lf 114852675792889672658419804) (lf 11585104750433446281258) (lf 11585104750433446281258)))) (node (node (node (lf 13355786375) (lf 68723839311925) (lf 3187075) (lf 13355786375)) (node (lf 1269787) (lf 1712209) (lf 3211625) (lf 1269787)) (node (lf 1908905) (lf 999920078253801626) (lf 138551351017536) (lf 1908905)) (node (lf 133603213631667) (lf 1657395038596497456) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 112710479126669) (lf 7084401006900703232156) (lf 3408159) (lf 112710479126669)) (node (lf 981870491076804746) (lf 1089988771796639890) (lf 3449251) (lf 981870491076804746)) (node (lf 1053944578930204810) (lf 14967070935) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 65424633258023) (lf 68727329415221) (lf 65424633258023) (lf 65424633258023))) (node (node (lf 7674566190327676371080) (lf 1468220762355195910) (lf 3506487) (lf 7674566190327676371080)) (node (lf 88521223381137) (lf 122609976631447) (lf 133050571571216) (lf 88521223381137)) (node (lf 1360112928808026126) (lf 197919140020264) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12953493657) (lf 16376463576) (lf 12953493657) (lf 12953493657))) (node (node (lf 1677910035) (lf 129207314784459) (lf 3490127) (lf 1677910035)) (node (lf 96218610196615) (lf 1794139) (lf 102266795671606) (lf 96218610196615)) (node (lf 4362477585) (lf 1071985919098699946) (lf 4362477585) (lf 4362477585)) (node (lf 103916399648939) (lf 139104127525053) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 11208417415) (lf 106115557187741) (lf 3350935) (lf 11208417415)) (node (lf 3959644179) (lf 14027423888) (lf 3457387) (lf 3959644179)) (node (lf 58827831894059) (lf 68725718605853) (lf 1785946) (lf 58827831894059)) (node (lf 1089973376620331187) (lf 111830139851395719213236274) (lf 1089973376620331187) (lf 1089973376620331187))) (node (node (lf 3154255887) (lf 1441222253865304112) (lf 3522847) (lf 3154255887)) (node (lf 121508719730843) (lf 14832804051) (lf 3391869) (lf 121508719730843)) (node (lf 11611234445) (lf 23757471843) (lf 11611234445) (lf 11611234445)) (node (lf 1396180759362289686) (lf 16443662517) (lf 1396180759362289686) (lf 1396180759362289686))) (node (node (lf 10403094675) (lf 14430036103) (lf 3506491) (lf 10403094675)) (node (lf 105563922071704) (lf 972895731106496662) (lf 117657945423896) (lf 105563922071704)) (node (lf 1071953480082866342) (lf 13355992207901063921738) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1581209) (lf 8389615675) (lf 1581209) (lf 1581209))) (node (node (lf 5838921751) (lf 128657491845258) (lf 3490135) (lf 5838921751)) (node (lf 12282355879) (lf 12765696388194831515674) (lf 1490998) (lf 12282355879)) (node (lf 106114751783057) (lf 139104127639725) (lf 106114751783057) (lf 106114751783057)) (node (lf 103366643826842) (lf 139104060407996) (lf 103366643826842) (lf 103366643826842))))) (node (node (node (node (lf 1204359) (lf 35738222026805) (lf 210015311839350) (lf 1204359)) (node (lf 118209782145171) (lf 14832771277) (lf 3490139) (lf 118209782145171)) (node (lf 7046766631) (lf 121510733439131) (lf 1523770) (lf 7046766631)) (node (lf 32439284424723) (lf 1958123) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 1812062219) (lf 139100906021037) (lf 3383707) (lf 1812062219)) (node (lf 85232590957988797898440714) (lf 133605092925651) (lf 3539313) (lf 85232590957988797898440714)) (node (lf 129205167038635) (lf 139103053766813) (lf 2064508) (lf 129205167038635)) (node (lf 12148170901) (lf 133605898215603) (lf 12148170901) (lf 12148170901))) (node (node (lf 385039) (lf 106115489988768) (lf 3408175) (lf 385039)) (node (lf 8117414157133615939724) (lf 16443416725) (lf 3441023) (lf 8117414157133615939724)) (node (lf 15906349229) (lf 15638225063) (lf 15906349229) (lf 15906349229)) (node (lf 12282290327) (lf 7986896983) (lf 12282290327) (lf 12282290327))) (node (node (lf 12013756563) (lf 14564270279) (lf 3506497) (lf 12013756563)) (node (lf 1482925) (lf 119311441764505) (lf 102265050841116) (lf 1482925)) (node (lf 3288719405) (lf 131407546245291) (lf 3288719405) (lf 3288719405)) (node (lf 67624059232299) (lf 8255266875) (lf 67624059232299) (lf 67624059232299)))) (node (node (node (lf 1006706695) (lf 68723570860085) (lf 8658067521) (lf 1006706695)) (node (lf 1261056275853262868) (lf 183623811153934) (lf 3195235) (lf 1261056275853262868)) (node (lf 15637749927) (lf 122610245001371) (lf 119859653066816) (lf 15637749927)) (node (lf 102816485367955) (lf 1657395038865129552) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 11476885643) (lf 106115557073053) (lf 3522841) (lf 11476885643)) (node (lf 120409073885339) (lf 133605092909203) (lf 3342709) (lf 120409073885339)) (node (lf 129204361715851) (lf 995415378645057692) (lf 129204361715851) (lf 129204361715851)) (node (lf 2007221) (lf 133605831098546) (lf 2007221) (lf 2007221))) (node (node (lf 95667109314694) (lf 1745101) (lf 3359031) (lf 95667109314694)) (node (lf 19193348118) (lf 122610110882003) (lf 119856431841296) (lf 19193348118)) (node (lf 26941189316623) (lf 130857454583974) (lf 26941189316623) (lf 26941189316623)) (node (lf 12282306713) (lf 16443580633) (lf 12282306713) (lf 12282306713))) (node (node (lf 46731190542357) (lf 1663051) (lf 3342661) (lf 46731190542357)) (node (lf 30239724199943) (lf 14564368537) (lf 128653330300956) (lf 30239724199943)) (node (lf 3288719377) (lf 1071986469458690218) (lf 3288719377) (lf 3288719377)) (node (lf 11585104750433446281242) (lf 114852675792889672658419772) (lf 11585104750433446281242) (lf 11585104750433446281242)))) (node (node (node (lf 10134610055) (lf 68723839311917) (lf 3195139) (lf 10134610055)) (node (lf 3959660571) (lf 663629) (lf 3342697) (lf 3959660571)) (node (lf 1400875) (lf 990912328639266970) (lf 1753174) (lf 1400875)) (node (lf 133602945163411) (lf 1990771) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 112711552966797) (lf 9298023808194401697964) (lf 3440927) (lf 112711552966797)) (node (lf 981886983751221386) (lf 1089990970819895442) (lf 3187075) (lf 981886983751221386)) (node (lf 4094042157) (lf 14967062742) (lf 4094042157) (lf 4094042157)) (node (lf 65424633159703) (lf 1675407238955171892) (lf 65424633159703) (lf 65424633159703))) (node (node (lf 7674638247921714299016) (lf 14430052551) (lf 3522871) (lf 7674638247921714299016)) (node (lf 106113677893785) (lf 122609976533143) (lf 100065759117336) (lf 106113677893785)) (node (lf 131403519221931) (lf 1908937) (lf 131403519221931) (lf 131403519221931)) (node (lf 1581237) (lf 8389615731) (lf 1581237) (lf 1581237))) (node (node (lf 3691192343) (lf 129207314768011) (lf 3539279) (lf 3691192343)) (node (lf 11745435815) (lf 12765696388745191374922) (lf 105565330604086) (lf 11745435815)) (node (lf 106114751783085) (lf 1941613) (lf 106114751783085) (lf 106114751783085)) (node (lf 103916399648923) (lf 139104597410012) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 13355901063) (lf 139101174472891) (lf 3449251) (lf 13355901063)) (node (lf 6107127827) (lf 14027391120) (lf 3506539) (lf 6107127827)) (node (lf 102816082665643) (lf 139103053766869) (lf 128657491050586) (lf 102816082665643)) (node (lf 1089971177462849682) (lf 111830139851395168316571698) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 139279) (lf 175930450911292) (lf 3178789) (lf 139279)) (node (lf 121506840682637) (lf 16443416787) (lf 3416479) (lf 121506840682637)) (node (lf 15906218155) (lf 16309379299) (lf 15906218155) (lf 15906218155)) (node (lf 1396180759362191382) (lf 139104664576213) (lf 1396180759362191382) (lf 1396180759362191382))) (node (node (lf 12013707411) (lf 117661167575174) (lf 3522875) (lf 12013707411)) (node (lf 105563922071696) (lf 999917878962077846) (lf 119856968712216) (lf 105563922071696)) (node (lf 1071953480082866318) (lf 13355992207901063921706) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1384601) (lf 8255332459) (lf 1384601) (lf 1384601))) (node (node (lf 84023517546404981246148614) (lf 1679437) (lf 3539287) (lf 84023517546404981246148614)) (node (lf 11745419399) (lf 122610379350227) (lf 128655075131446) (lf 11745419399)) (node (lf 106114751766673) (lf 130307900154029) (lf 106114751766673) (lf 106114751766673)) (node (lf 103366643761306) (lf 1139544861982818492) (lf 103366643761306) (lf 103366643761306))))) (node (node (node (node (lf 1204363) (lf 35738222026797) (lf 1958111) (lf 1204363)) (node (lf 118209782145159) (lf 15906611405) (lf 3539291) (lf 118209782145159)) (node (lf 3288670217) (lf 121510733373595) (lf 128655343566906) (lf 3288670217)) (node (lf 63225878470707) (lf 16040943791) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 10403045515) (lf 139100906021021) (lf 3211543) (lf 10403045515)) (node (lf 102814874558611) (lf 133605361361107) (lf 3391859) (lf 102814874558611)) (node (lf 129204227498123) (lf 139103053717661) (lf 138554169589866) (lf 129204227498123)) (node (lf 16443154611) (lf 134156727894226) (lf 16443154611) (lf 16443154611))) (node (node (lf 96216999387275) (lf 178126521466952) (lf 3457327) (lf 96216999387275)) (node (lf 8117414155484147122316) (lf 1761367) (lf 3473791) (lf 8117414155484147122316)) (node (lf 15906218125) (lf 130857454813382) (lf 15906218125) (lf 15906218125)) (node (lf 100617260679318) (lf 7986896951) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 14161240211) (lf 15638012103) (lf 3522881) (lf 14161240211)) (node (lf 12081004712) (lf 14564384969) (lf 105563585773596) (lf 12081004712)) (node (lf 3288719401) (lf 130307900334283) (lf 3288719401) (lf 3288719401)) (node (lf 67624059232283) (lf 8255135803) (lf 67624059232283) (lf 67624059232283)))) (node (node (node (lf 2617434119) (lf 68723570860077) (lf 1056833) (lf 2617434119)) (node (lf 1261056275853262856) (lf 183623811121166) (lf 3309923) (lf 1261056275853262856)) (node (lf 1450153) (lf 999920078253867210) (lf 1572928) (lf 1450153)) (node (lf 133603213615283) (lf 1657395038865129520) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 13624369291) (lf 139101174472877) (lf 3244315) (lf 13624369291)) (node (lf 120409073868947) (lf 133605361344659) (lf 3211639) (lf 120409073868947)) (node (lf 837765199746654346) (lf 1135028616763703452) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16443220149) (lf 2007157) (lf 16443220149) (lf 16443220149))) (node (node (lf 1187857) (lf 14228750536) (lf 3408183) (lf 1187857)) (node (lf 19193348110) (lf 122610110881991) (lf 1179664) (lf 19193348110)) (node (lf 1360113478899417102) (lf 130857051930790) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1499305) (lf 2007273) (lf 1499305) (lf 1499305))) (node (node (lf 954862087519248530) (lf 7181393995) (lf 3211591) (lf 954862087519248530)) (node (lf 1324083581899038726) (lf 14564270233) (lf 138548935098396) (lf 1324083581899038726)) (node (lf 4362477613) (lf 1071986469458493610) (lf 4362477613) (lf 4362477613)) (node (lf 11585104750433446215706) (lf 114852675792889672658288700) (lf 11585104750433446215706) (lf 11585104750433446215706)))) (node (node (node (lf 11208351879) (lf 68723839311901) (lf 3227907) (lf 11208351879)) (node (lf 6107144219) (lf 663625) (lf 3359083) (lf 6107144219)) (node (lf 32438747504683) (lf 999919527894007962) (lf 128657222615126) (lf 32438747504683)) (node (lf 133603213598867) (lf 67627683307571) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 918820095555379338) (lf 9298023808193998979228) (lf 3473695) (lf 918820095555379338)) (node (lf 33537051025429) (lf 7852433491) (lf 3219847) (lf 33537051025429)) (node (lf 11879686315) (lf 1859683) (lf 11879686315) (lf 11879686315)) (node (lf 1396146124410372118) (lf 16980549875) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 7674638256168252833928) (lf 118210990497927) (lf 3359035) (lf 7674638256168252833928)) (node (lf 106113677893777) (lf 999917878962176198) (lf 102264782405656) (lf 106113677893777)) (node (lf 96218744414351) (lf 1908905) (lf 96218744414351) (lf 96218744414351)) (node (lf 1482905) (lf 8389615723) (lf 1482905) (lf 1482905))) (node (node (lf 5838675991) (lf 119860459298954) (lf 3359063) (lf 5838675991)) (node (lf 12282306727) (lf 12765696388745191374874) (lf 117659958689846) (lf 12282306727)) (node (lf 97318524526737) (lf 8389501035) (lf 97318524526737) (lf 97318524526737)) (node (lf 103916399583387) (lf 139104597409980) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 13356032135) (lf 103916399665309) (lf 3482023) (lf 13356032135)) (node (lf 3959644171) (lf 1728595) (lf 3539307) (lf 3959644171)) (node (lf 96218878664843) (lf 121510733455517) (lf 138553095848026) (lf 96218878664843)) (node (lf 4094074901) (lf 134706483716307) (lf 4094074901) (lf 4094074901))) (node (node (lf 3154255887) (lf 1441222253865304112) (lf 3326245) (lf 3154255887)) (node (lf 121508719730837) (lf 14832836821) (lf 3359103) (lf 121508719730837)) (node (lf 12685025453) (lf 16242262243) (lf 12685025453) (lf 12685025453)) (node (lf 11437512780695877238806) (lf 139104664576181) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 10403111059) (lf 5436416071) (lf 3375425) (lf 10403111059)) (node (lf 160532187676712) (lf 999917328870719638) (lf 1245208) (lf 160532187676712)) (node (lf 1071953480082833550) (lf 13355992207901063725098) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 864791196094234776) (lf 8255332443) (lf 864791196094234776) (lf 864791196094234776))) (node (node (lf 100615582834835) (lf 14027432139) (lf 3359067) (lf 100615582834835)) (node (lf 12282290311) (lf 122610379350219) (lf 138550679928886) (lf 12282290311)) (node (lf 864788446912544936) (lf 139104127393965) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 846779546229620890) (lf 1056891) (lf 846779546229620890) (lf 846779546229620890))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b6267816d09e1 0x117c294c4c10861 0x117a296c0cd0a57 0x108c233452f8982) (w 0x1192298c24108cf 0x119621c82410842 0x1412299c09303f5 0xcf41a345358146)) (q (w 0xba6174824e8a6f 0x101229cc4c10885 0x115a29dc425097e 0x14bc22144578982) (w 0x14fe211843a8a7b 0x7f22a0c12b02c1 0x53c0498543822a 0x10942188443019e))) (q (q (w 0x15160b582408863 0x132a2a3c4c90809 0x10ee21d84050846 0x152622384a3086d) (w 0x152e1f183e50a05 0x53a2a6c0a3019d 0x65c004454f8236 0x8ee105823a8aa3)) (q (w 0x154e0ae802b06dd 0x14ca2aac549019d 0x6840cc45338406 0x4e409e83f68aaf) (w 0x156e22b845e8ab3 0xeaa2aec0fb0691 0x14ac068455f876e 0x128c2384561847e)))) (q (q (q (w 0x11ce245847288e3 0x107422845638892 0x12ec25e8460883b 0x11fe260847e88a3) (w 0x159628183d90a11 0x116222dc42108b5 0x116c2424567897a 0x15a6206852488b7)) (q (w 0x101225cc47f0971 0xb9417444c5898a 0xba607d815a85cb 0x111a2b5c2a905ad) (w 0x118c0a88447883e 0x109422181508adb 0x117c260844c884b 0x113621084528887))) (q (q (w 0x11e22b7c439037a 0x15c621a84798966 0x10d223bc4c108ed 0xf2427a4573883a) (w 0x108c225450b8a16 0x15d60ba82448897 0x3ec0e34577845e 0x15ee190824e8af3)) (q (w 0x10e225dc4bd0975 0x106c21f44218842 0x9c0b0441b81be 0x10fe10e81fa8873) (w 0x56a2bec2ab05b1 0xcf41b6457f8256 0x160e2b6823e8b03 0x12022c2c0fb02bd))))) (q (q (q (q (w 0xedc1e94587897a 0x162e23884368b13 0x14722c6c0d1051e 0x152e2a5850707ce) (w 0x13be105820909dd 0x101411f852f097d 0x163e23280d0897f 0x101c094843903f9)) (q (w 0x1be0d2806e8873 0x69627580970a35 0x342264c48b0991 0x107c25045918876) (w 0x149418d851a8b27 0x5141b7459589d6 0x130424b45978272 0x16660b482408983))) (q (q (w 0x12a22cdc56d0481 0x14bc24b44a98966 0x14be228823c892f 0x16760d081a903f5) (w 0x156e11e855b03d9 0x421e84b50821 0x12f4253459f81be 0x168608d8152894f)) (q (w 0x168e0a7853d047d 0x104620984110001 0x1112209c1370265 0x116622c8445897a) (w 0x11722a1c2030a85 0x107c23144238846 0xc742bd441f8942 0x8f422181ba88bb)))) (q (q (q (w 0x128618281fc8887 0xfd22bdc4a30935 0x5720d7c3fb035e 0x12622d2c139027e) (w 0xaf415945a7897a 0x16a621181ea8567 0xfe2222c4450931 0xddc1f84499843a)) (q (w 0x16b610884e68b57 0x77a2d7c13f0465 0x15ec1af45b18342 0x60c0c2859e8b67) (w 0x16de0c981c68b6b 0x7f22dcc1930401 0x99412e45bb8432 0xcbc12683308b7b))) (q (q (w 0xcc615482d8865f 0x110a2dfc2c3074d 0xf4a221c40307fe 0xa2402a41138226) (w 0xe142c045c1850a 0x3342b882c88b03 0xa0418845c38806 0x1dc06645c5862e)) (q (w 0x12f625e84328b8f 0x9e22e4c14507e9 0x172e188830f005e 0x17360dd857301a1) (w 0x8f22e7c14501cd 0xd6a2e8c40d042e 0x8a2e9c3d706ee 0x4e088801304d2)))))) (q (q (q (q (q (w 0x1202011c0a30199 0xbe40118269897a 0x25c17c44818146 0x120a25ec3e304de) (w 0xd8417a849b0946 0x25406642f584de 0x93c15182768907 0x126e1bc836a8547)) (q (w 0x6ea226c44d08f5 0x132423d44a38ae6 0x1012264c2cb080a 0xee41d344c38986) (w 0x11b623682468ae7 0x11ea2eac0930199 0x1ec264447b8916 0x175e21184ca8993))) (q (q (w 0x11522ecc40503e2 0x6ec265845588d2 0x7416c45db880a 0x1ec06645dd85ae) (w 0x17861c284088bbf 0x178e1ab810b0691 0x17961dd818b0751 0x9722f3c07b0375)) (q (w 0x17a61a38349003e 0x7c22f5c3b707e9 0x28c17c45ed8146 0x121624584848bdf) (w 0x9da2ebc5d70809 0x17c61b6836b0062 0x33a2ebc5d703d9 0x17403745f3807a)))) (q (q (q (w 0x12061f3848080df 0x2264c3c90991 0x105400044198832 0x620b8000882b) (w 0x91a06fc43d01bd 0x12bc1e5424788d6 0x105e26584048797 0x10a2202c4c70809)) (q (w 0x122c21544298966 0x10b6234842c8857 0x123221ec4b50881 0x12dc20a4441896e) (w 0x91e25b8246882b 0x1062000c4b10001 0x70c2ab44198912 0x11ae016813088d3))) (q (q (w 0x8040fd81390261 0x122e00380670913 0x16fa246c53b08bd 0x162c06744af8576) (w 0xe02259c2910963 0x106a25ac3f9028a 0x12e417c4215842a 0x84418d809907e2)) (q (w 0x131e1168244896f 0xac2265c31b0979 0x123412045bf80d2 0x60414f83aa8beb) (w 0xa64258828c8bef 0x8741fd44b1807a 0x24c14f83108bf3 0x17f612d82de8bf7))))) (q (q (q (q (w 0x17fe2a384210199 0x39a300c4670479 0x18160ea860383b2 0xe0a246c48d0479) (w 0x22303c373027a 0x12d41fa4609802e 0x107c1c943c18782 0xc6c17b43938482)) (q (w 0x6040fd441f812e 0x182e00c82de896b 0xc9e1938329049d 0xb7416b80630569) (w 0x183e12a83468c1b 0xdaa29bc3850a6d 0x184e1c28611867a 0x18561de82a5074d))) (q (q (w 0x9e21dfc3bf0751 0x21c2fe46178506 0x3fc12c834e8bfb 0xd3c13383488c33) (w 0x186e10e81fc84cf 0xcf430882810be1 0x187612d82dc8be3 0x7f230fc1810375)) (q (w 0x1a424546218152 0x188e09281fc8917 0xc7e191831f049d 0x40212bc25705b9) (w 0xc8e1a48347003e 0x189612a82e705b9 0xb8e17382e3049d 0x1872307c3550c1d)))) (q (q (q (w 0x9942f44627810e 0xbb412745e9868e 0x6a407342ed85de 0xdec2cb83fa85df) (w 0x18ae105823c8c53 0x6c08581c50201 0xb7612a82dd0696 0xfea24dc2730935)) (q (w 0xfe2316c37b044a 0x672317c3c30442 0x18c60fc81fd00ca 0x7ea319c191038d) (w 0xfea31ac21f0312 0x28c17b463786fe 0x18ee1e883a88c73 0xeb21f7c52f07dd))) (q (q (w 0x9ac29b42af855e 0xd541e9452f84ca 0x180610186008a6f 0xc3a31ec0750199) (w 0x17aa31fc2870506 0x18fc17146418642 0x7ea31fc2a90666 0x63c1d546438326)) (q (w 0x18fc32046458776 0x16fc1d4463f85c6 0xe1430745bf874e 0xc0444641867a) (w 0x19261bd83f68c8f 0xc4a1e0c3c1049d 0x5c420d464b863e 0x24c067416f82de))))))) (q (q (q (q (q (q (w 0x193603d80d082e3 0xd32327c2a50ae5 0xae415a465181fe 0x195615082c88ca7) (w 0x7ba32bc55103f5 0x1d4240445b88b6 0x196603a85cc8903 0x7ba24ec4730939)) (q (w 0x5041fb465b8846 0x197e04c82f68cbb 0x13f2330c0fd02bd 0xcf41b9466387c6) (w 0x16ae1eb85aa8ccb 0x17ba29ec53d029d 0x68c10045ef87ce 0x2b40fe466783fa))) (q (q (w 0xb0415c83a68cd3 0x126024815e8583 0xfe2335c33d0581 0x104c0b0466d8346) (w 0xa0c13b441382be 0x131a337c37306da 0x65c0fd417d82fa 0x31402d80c8898f)) (q (w 0x184419e860680b7 0x63c1dd83a88193 0x184607a815a8c0f 0x19c60fe806503f1) (w 0x33a32ac3c50ca9 0x64c2914673812e 0xf6c1ea85050ceb 0x19e60d3819c8cef)))) (q (q (q (w 0x19ee12782bf0621 0x19f609f81a3046d 0xeb41d381a70331 0x1a0615483ac8cff) (w 0xaa41d381a70759 0x1a0c0cc83ac8d07 0x171433d46838552 0xd3c08681008cf7)) (q (w 0x46c290410d868e 0x96c1a746858a0a 0x1116222835e8d0f 0xcb2344c255049d) (w 0x1a2e1fc83f7050e 0x6e2346c1870735 0x95433d468f830e 0x8ea12ac2df05b2))) (q (q (w 0x8340f5423b82d2 0x7cc0cc420d8306 0xfdc14081a306e2 0xdc20d1c37907ea) (w 0xfd41fb830303e6 0xdc61f984a08607 0x12861b984070625 0xd8e1b183090811)) (q (w 0xdc41fc81f50941 0x102417e83f883eb 0xd8c0fa836503e6 0xb8c2df85570606) (w 0xea41d380690346 0xfda0d1c2c1076e 0x684073837b044a 0x1a40d181130aae))))) (q (q (q (q (w 0x68e1db83a9074e 0x7d61b6828306e5 0xb22141c0450b21 0x13aa181c07b0792) (w 0x16f40864363842e 0x1322097c12f0006 0x149428a83db0816 0xd3c12884fb0a0a)) (q (w 0x4bc096800901fa 0xdf41ab80e7031e 0x184c06483730bd2 0xe1416685bf0612) (w 0xe9c03481a30bc2 0x32616082e10752 0x9da097c0750b1d 0x5141b981fd005e))) (q (q (w 0x7d412782a706da 0x44c0d080e7024a 0x3241d480690aae 0x1ec2e64277874e) (w 0xf4c1aa82768583 0x102c1c640c98192 0x3261c280c884ef 0x172a1b2c5a9082d)) (q (w 0x9c3044371880e 0x7f4338815d02b6 0xc1415d82b48943 0x3e404081c68b53) (w 0x80409c81fa8b7b 0x1826133825c8b97 0xd2233dc33d069d 0x6a40fc4691867a)))) (q (q (q (w 0x184608786108d27 0x18c234ac19d03f1 0xa1c1c04697844a 0xe0234cc3f907ee) (w 0x16940fe4381827a 0x684349469b823a 0x43c08581588d27 0x106c248833a8d3b)) (q (w 0xc5c2e282788d3f 0xc5e07c81c684f3 0x7ea350c3850699 0xfda351c59d033a) (w 0xe1c2a046a5876e 0x1a9e09586108a83 0x1aa616c85dd0111 0xc4a079c0f30091))) (q (q (w 0xa72055c2750156 0x56a14dc29b0492 0xa76203813d0282 0x1aae0af80290265) (w 0x43c08580e10c22 0x19a611386688d5b 0xbe232fc3e70cbd 0xc841fa46af84de)) (q (w 0x1ac608d835c87eb 0x2d2359c3570691 0x15a4287402f805e 0xc9c11883fc816b) (w 0xa6014815a87fb 0x154a2b4c3870811 0xa40af412d825a 0x154e1c484088053)))))) (q (q (q (q (q (w 0x4141a982470925 0x1ad6132834c8927 0x19c2d4426b84d6 0x15ae199856a8b53) (w 0x16aa106c3db0419 0x21c18b45ab8816 0x1ac61f286b0862f 0x12da096c3870259)) (q (w 0xe1c1b844b787b6 0xfbe20683ee86e3 0x107a330c3890cc1 0x103411d441f87b2) (w 0x1ade20785448477 0x182a2f8c3850be1 0x4f4099460b802a 0x12da099c15b0052))) (q (q (w 0xa6426744b784de 0xdb40fa83828533 0x1826304834e8707 0x148c28d86550a29) (w 0xbee13782fa8d73 0x2ca1b0c26f06c1 0x17c0fd46bb80be 0x11ae23581fa8d7b)) (q (w 0x7e235fc3330811 0x47425046c1827a 0x1b160c480e68d87 0x1b1e09583870941) (w 0x8040fe82230d89 0x1b2e1c2836e8d93 0x7e2366c19303f1 0xd32367c1810406)))) (q (q (q (w 0x1692368c38904b6 0x1b4e0fc8201004e 0xdb2014c13f0051 0x182236ac3830282) (w 0x61c0dd40f781ee 0x1a4c30880e68daf 0x1b6e0e780e68db3 0x8840fd46dd8392)) (q (w 0x17262e483f88dbf 0x130e1cd84a70985 0x153a370c09509d1 0x11161f2811b088a) (w 0x7ba371c26f0a35 0x28c37046e587ca 0x1b9e10e81f88dc3 0x141a374c21d07ed))) (q (q (w 0x136a375c3e107ba 0x139226dc07b00ea 0x1dc27b46ed812e 0x153226ac4db09aa) (w 0xa3226dc14f0a92 0x136a27bc14f0ac6 0xaa412a45638076 0x1ec0de42558666)) (q (w 0x1bbe04a863c837b 0x8fa378c1250d99 0x4141a946f382d6 0x1bd602280d086a7) (w 0x107a37bc40b0a49 0x114067441f84d2 0x1bee0b5814e8df3 0x1ae2020c0410831))))) (q (q (q (q (w 0x1ec28a441988f6 0x1a3237ec3330d73 0x43c0bf468d8542 0x1bfe1bb86b082ff) (w 0xeaa380c17b0489 0x116c17c47038326 0x46c2b1445b87ce 0x84e10982148ac7)) (q (w 0x7ea10ac48f0675 0x3c077418d831a 0x123e09486d281df 0x1aca04fc09f0821) (w 0x196c20b441181ea 0x1ace07481be8cb7 0xbe61f8835905f1 0x12f21acc3b707f1))) (q (q (w 0x14a431e43f184d2 0xa7c2af44bd88be 0xade15b83b48da7 0x39a1dac43d01bd) (w 0x4f41fd443d83ba 0x1c1e21d85f28e0b 0x1c26115822f0c05 0x17ca385c22f01cd)) (q (w 0x32c0df470d812a 0xf3c1a440cb82a6 0x37c04d809e8e1f 0x32c10780ed01d6) (w 0x112c2ec81eb041a 0xf6c20b842308aa 0x3b407585b48137 0xd9204fc1170232)))) (q (q (q (w 0xadc1ce40cb8236 0x37e25683390732 0x1c2a08cc33d0345 0x11741fc41eb8456) (w 0x1060218040841b 0xd2a021c49101bd 0x53a06fc6a1067e 0xcf4304420f8a92)) (q (w 0xcf40c583be856f 0xbc635a82f08317 0x1b9219cc0450a99 0xd2e08d854f08b2) (w 0xd961eb83d90a39 0xe6611f8543029d 0x2921cec1290c41 0x54a000c001085e))) (q (q (w 0x54e06880a58a92 0xefe0a2813d03f9 0x13c2217c53f0df1 0xe4074814d02be) (w 0x5a42b0414d82c6 0x128c2ef4459808a 0x51411b449180f6 0x13c211bc1f906de)) (q (w 0x1142e644a38d36 0x7f409584f1095b 0xf24256451d8406 0x12d428e44ad80f6) (w 0xf42c844b58406 0x13ec03d84cf0792 0x604359451d816a 0x1074095820102b6)))))))) (q (q (q (q (q (q (q (w 0x116421a816309e2 0xf425a864d0ac2 0x146c37e80dd015a 0x14741eb83d90a42) (w 0x149428780b5099e 0x174225ac4fb0792 0x13ac1e4853b08be 0x5ac2b0451d8a4a)) (q (w 0x85c2a4c0450a87 0x604221460980f6 0x149428784eb042e 0xc2c32282368c43) (w 0x4ac3108201061a 0x146c291860909e2 0xf5c1ec83d50a42 0x34c275807b0a3a))) (q (q (w 0x143c05a84fb096a 0x193211bc1d10a4a 0x76c11b44b58072 0x14761eb8520846f) (w 0x13fa310c3570699 0x74427d44ff87ae 0x110e03c84428d67 0x47435ac17702b9)) (q (w 0x1c2e1ea82828dcb 0x57a388c0770de9 0x39a078c17901e2 0xc8a389c2250442) (w 0x105421347158212 0x894360407d80fa 0x109e1f18520882b 0x4f42e4830103f9)))) (q (q (q (w 0x15c432646c1844a 0x11ae23581f88ae3 0x7ec180862f0879 0x10f620a82c7066a) (w 0x18be1fd830103f5 0x188a160c1810581 0xf241604623844a 0x1c4a160c04509f6)) (q (w 0x8dc160843d03ba 0x80c379443d880e 0x117c160843d0c5e 0x13ec022864d0a52) (w 0x13c416383350a1e 0x143a11bc407046e 0x8de11b82c1881e 0xc5401883690c2d))) (q (q (w 0xfe41ac83fb0566 0x19a41928227015a 0x101c13a836e8063 0x8de0e88236844f) (w 0x1ba147c045051d 0x119c2cc42b3858a 0x77409280e6858b 0x1b8c1ba85210d96)) (q (w 0xa64146839104da 0xfc1628475094a 0x103c0eb84cf02d2 0x1454199850f09e2) (w 0x10c422f42c5846e 0xda61f88672862b 0x33c294845f0a89 0x1142078333034a))))) (q (q (q (q (w 0xfc606985150a1e 0xb1218ac3150481 0x8de11b84f107e2 0x1162162c53f0ce5) (w 0x133c282820b00f6 0x17fa1f8c52509f6 0x1452218c0a307ce 0x53a1f8c0b507e2)) (q (w 0x10f60b4845903ca 0x10f4268811909a5 0x10dc1f283e1088e 0x11403d864d0b22) (w 0x141420784fb0792 0x8dc27883f10a2a 0x82403d854887e3 0x13c427d850509d6))) (q (q (w 0x14541f8840f01a6 0xfc60e8850f046e 0x10a21ec3db0a3d 0x814291841b078e) (w 0x3ac04f81ed0232 0x149408b852109f6 0xccc28d83e703a2 0x117c0a8823b0087)) (q (w 0x136c2b384a7088e 0x10cc21b85290ac6 0x133c051833902d2 0x13c402285050a36) (w 0x27e1f88333046e 0x117c08bc40f0479 0x82411dc52902d3 0x141428d84eb0672)))) (q (q (q (w 0x8dc278809f01a6 0x27e28783f10666 0x7f211bc4210ce5 0x1405943f18246) (w 0x4941b640b38006 0x1b7a20dc407077e 0xfc222cc0e70d8a 0x16c01743f18446)) (q (w 0xca431b402f8516 0xf9c21e405b8462 0x33c0498398887b 0x105c21084670896) (w 0x117c0da842489a3 0x80c18a44258b1e 0x3e007807c89a7 0x3a03ec25b0d41))) (q (q (w 0x33c0a880a1013a 0x158422f85290a72 0x7a4067400f847e 0xa0a04ec4650b46) (w 0x1acc37e83c9081e 0x28628a833509e2 0x14920f4c1810959 0x13ec33b81910062)) (q (w 0x145427881fb03d2 0x150a018c335015a 0x1141ff84fb00f6 0x87c07381cd03d3) (w 0x145401882030446 0x1a52018c4f10142 0xc04057811506b2 0x75c0b58399029e)))))) (q (q (q (q (q (w 0x117c21b844709e2 0x73627d864d0a52 0x13ec0e686090a49 0x13ac278804507fe) (w 0x80c0f441cd83a2 0xcd401881cd03a2 0xc6050851509e2 0x33c21b84470df5)) (q (w 0x27402281e703ca 0x2760b5804507fe 0x3de203833d01ed 0xc4282809d0141) (w 0x13442a3403189e2 0x80c0da8582813b 0x11404e83150b1e 0x114207809c8143))) (q (q (w 0x1004050409d8a0a 0x5ac27d8505013a 0x134c007409d89e2 0xccc28d82c70116) (w 0x14140d884f1008a 0x5ac018809d081e 0x1c4c18a400f89e2 0x11417583b70226)) (q (w 0x27620385e28117 0xffc282808b09e1 0xf7c29183d90a4a 0xc4199851b001e) (w 0x312007c4f102d6 0x184c2f8827f005e 0x39c127837d006a 0x3240ee864f035a)))) (q (q (q (w 0xbe19e83330c82 0x22e1e381870bad 0x3242ca83af07dd 0x22c291833d005e) (w 0xf9c0f0809f09f6 0x82c1a58521016a 0x3c05180450a4a 0x13c401883330a36)) (q (w 0x8d409c81f4805f 0x32432781ad049e 0x22c2918641067a 0x14840e884fb005e) (w 0x13c402284070696 0x146c05183e703c2 0x82c05a80310666 0x13c40b5800f0a4a))) (q (q (w 0xdd43718444805f 0x27e08c86a50a42 0x12a408d804302a1 0x13142ec844b0846) (w 0x148c1e38187082e 0x28c1f38045013e 0x13ec1f483330a36 0x4642914043881e)) (q (w 0x148427d808b013f 0x10c101840f0696 0x146c05183e7008a 0x3c27881d10666) (w 0x13c40b5802f0062 0xbe203866e801f 0x149a018c0ff0011 0x10e1b2851f07c6))))) (q (q (q (q (w 0x22e11a81430181 0x17b2007c00f0a1d 0x12e41f540a18236 0x31609b80e68183) (w 0x33a007c1db001d 0xb1424341cd812a 0x9bc04b84b083cb 0x394115869883d3)) (q (w 0x8ae1ed850683eb 0x8d61f283d70a11 0x8fe27983e509f9 0x13aa0f2c1e50995) (w 0x159213fc0d50e1a 0x9fc26742c5887a 0x13741f384d684ff 0x13e41f384f2862b))) (q (q (w 0xd961f186ae8697 0xdf6332813d0c25 0x39a115c2350455 0x16da114c22d0452) (w 0x8ac2934399802a 0x35c0be422b846a 0x8d632e869882fb 0x13a21ecc22f0c91)) (q (w 0x53a1f5c4830046 0xe14332414f8aaa 0xfc605483f087df 0x15721bec38506f9) (w 0xf1c347443d8712 0xbd61f182f4888b 0x6f2232c0610d79 0xf1c36b41bd8792)))) (q (q (q (w 0x12a61c486d88907 0x1a32256c3c90bcd 0xf9406544b187be 0x2861f180a08197) (w 0xe9a17cc3d705f1 0xf2425844cb867a 0x12461e484908963 0x4c2268c13d01cd)) (q (w 0xddc29044d3826e 0x13841f284d689b7 0xe0e0a2838289af 0x15d2274c1910011) (w 0x17dc32f44f3845a 0x115e22b847f03da 0x56a23fc2a9061d 0xf84291451f8d56))) (q (q (w 0xf9429045438a0a 0x47407345498a0a 0x1576042857c8aab 0x15860fe822508b1) (w 0x894013869d01cd 0x4a436682010442 0x48c22c40278326 0x80c2d144598ac2)) (q (w 0x158610081fb022a 0x158e28083e70a19 0xaba2b2c3250621 0x3740484195832a) (w 0x3760d3866c8123 0x19603280670759 0x15520d3c4af0655 0xabe0af8161021e))))))) (q (q (q (q (q (q (w 0x15b2195c1290401 0xe3a2b6c6b702d6 0x1a242b5457582d6 0x44c2d883a88ad7) (w 0xddc20584b68afb 0x139c28685110a26 0x164401e84cc896f 0x9a431c45838862)) (q (w 0x1b8c24045998046 0x120627d852109be 0x82c2f784b90b55 0x143c28d85210dc6) (w 0xfe01f84f68b47 0xd9225ec4bd0479 0xa1c0d3426984d2 0x6620d3c5f1067a))) (q (q (w 0x69c2d144f7855a 0x18423445a38632 0xddc060836488d3 0x16ac25c83648183) (w 0xf4c1a183a68973 0x72c0ed84808b63 0x168e2d18319034e 0xe9c1d481d509ed)) (q (w 0x16c416b44f78396 0x14942d1851a8baf 0x179e2a984f08b47 0x146a2f6c26f0ba5) (w 0x15bc06643398672 0xa1c30a832c8adf 0x95a2f7c5f1067a 0xf9c31c4257810e)))) (q (q (q (w 0x82422b81688be3 0x146c28784eb0132 0xc640f0854b076e 0xd5419341698b46) (w 0xedc1e9816908af 0xa641c941698b46 0x16621c9c50f081e 0x11a42af459987ce)) (q (w 0x16c416d45f785a6 0x5a422b85ee8c13 0x5a62d183b707a6 0xb6a22bc0d70e01) (w 0x93c15d82d70bee 0x1a9414383550686 0xf4c08984f703d6 0x168c0f08169076e))) (q (q (w 0xeac166855282d3 0x108c27881ed0302 0xd9422d84870236 0x148427586e30132) (w 0xc640f0854b076e 0xedc15f868b0406 0xc9c28d81690b46 0x7860b482e70b46)) (q (w 0xc9c0f085ef0b45 0x5a62d1816905ce 0x15520f0c4510de5 0xe7432b41eb831e) (w 0x7f40f581fa83db 0x12607e804883d7 0x1222134c269019d 0x21c2db44518aa2))))) (q (q (q (q (w 0x29c004445b81fe 0x1b34321802d09ef 0xe7427b81ec8b47 0xd5c2aa816083db) (w 0x3f416d834d002a 0x2200ac38904b6 0x184416a812900d6 0xd5c089834d0742)) (q (w 0x2fc11180e701ea 0x191400a81ed0176 0xbd429040158712 0x1ae19b81f9022a) (w 0x2ee10f822301cd 0xe941cf811300d6 0x5618c8015053e 0x5240bb81630725))) (q (q (w 0xd441ab80e7023a 0x1ae0f680fd0da2 0x2fe1c480f50c41 0x2fc073822300d5) (w 0xb3c14382890c8a 0x154c00a82e3059a 0x3f41a740158a0a 0x1042035c38904b6)) (q (w 0x7b411180e70712 0x141400a860700d6 0x1ada00ac32f02d2 0x148428785ed092e) (w 0x13da0f6c3370a4a 0x7b427840a98152 0x10bc24341ed802a 0xbd618c809305ee)))) (q (q (q (w 0x16aa17bc4db0a49 0x116c2d141e183c2 0x9bc14c803e8727 0x15f201fc521099e) (w 0x774354839d8746 0x7f42a8812301ce 0x181c05484c703f6 0xe740fd439f8a0a)) (q (w 0x187414f808305ea 0x1414278839f0bba 0x143a041c5050726 0x2d4292852103c2) (w 0xc64041820309e2 0x7861f880e68107 0x12221c9c0a908a1 0xb6c14f83a305ea))) (q (q (w 0x116c1a7857d0036 0xe4c278850504b6 0x101c007809d03c2 0x6e28286070106) (w 0x137c0b58045025d 0x1bd2041c50f09f6 0x20c27842db80ea 0x18ea041c2eb016a)) (q (w 0x141400d80830326 0xcbc0b4801503da 0x181200ac51b0086 0x7640f580b909e6) (w 0x5b401f401b8436 0x2e406b81fd022a 0x24c134403f8436 0x914302813703fa)))))) (q (q (q (q (q (w 0xc642908045007e 0x141400d84f10436 0xcbc0b480150a36 0x6e0948008802b) (w 0xb0c322811303bd 0x69c00a403f8576 0x20e1718536802b 0x9a205ac1690a09)) (q (w 0x5cc2c74169808a 0x17bc00a416d807a 0x7b629f849e834f 0x9a627083e309b9) (w 0x133a161c66309f1 0x146c275852103d2 0xfe15f803e83d3 0x5fc088805703d1))) (q (q (w 0xa24389805781b6 0x1a2c1968225050a 0x541db80b5007e 0x89407340db8aa6) (w 0x175c15d868b0223 0x36c175811303ae 0x36e00a83b7016a 0x44c16780bf00ad)) (q (w 0x894142828901ce 0xfc345832d0442 0x504250403f876e 0x39c112811d0d4a) (w 0xbac0eb800f0226 0x2d406d8407007e 0xfe0d38015076e 0xaec30480b30111)))) (q (q (q (w 0x134430d86710d16 0xb8c08981d503b6 0xfc10e86e9050e 0xfe00a83b7016a) (w 0xc9c1db83290105 0x1b3201fc015007e 0x1bca02bc643005a 0x72407340838a56)) (q (w 0x15c11286dc8167 0x1c0c156845b0012 0x5401f80b5076e 0xc5c0428008802b) (w 0x101c36c403f838e 0x101c0148438816b 0x36e11b85468053 0x13c20bfc4850a8d))) (q (q (w 0x57427841a7855e 0x141c1b484e483d3 0x8c37642378a06 0x7543184285819a) (w 0x7542aa42bf843a 0x34217ac1d9057e 0x109435b4317807a 0xca6022840102d6)) (q (w 0x18aa0d6c1ad03bd 0x166a197c54d0a56 0x83c06843698802 0x23402c80cc841f) (w 0x46c2ec405980e6 0xa7c23b82c880e7 0xe7602585a48727 0x802023c0470dc9))))) (q (q (q (q (w 0x9e202fc19100be 0xcd2031c0af00c6 0x1140d34201815e 0x12420d3c4070072) (w 0xb2a1cfc187012a 0xe8e12881bb089a 0xe961e181a907f1 0xa42208c6930c61)) (q (w 0x162c2f9442584a2 0xa14281442f851a 0x48435a428587d6 0x8f429985c687d7) (w 0x99a21cc4670a7e 0x18f2226c4070382 0x16cc2024451812e 0xd0e1a183d288ef))) (q (q (w 0x47410c81750941 0x6600c825c890f 0x125e1c484870c05 0x125a0f6c1ed0bd9) (w 0x6b41e9449783aa 0x99400c82ae835b 0x131e1e783228033 0x5ac35b80450a79)) (q (w 0x14ce034819c89ef 0x1a6229bc59d01cd 0x128229ec0e50786 0x9bc23b44a182ae) (w 0x19c158447787c6 0x10ba033c2bb060a 0xa5423642b1807a 0x43c062442f852e)))) (q (q (q (w 0x167a236c245018b 0x41c0068135033e 0x23c1208059011a 0xf7c06d410781a2) (w 0xbe19e802e81b7 0x8f209ac1cb0581 0x14b411e4107820e 0xf1c0c385d8833f)) (q (w 0x107e20f84508a5b 0x114611c82c10be9 0x1c057848b04f1 0x57408485408917) (w 0x146a084c12b070e 0x150629183df87be 0x7e40498115029d 0x33a0a7c3ff0ac2))) (q (q (w 0x53c04982030106 0x20e0b583ff0ac2 0x1c2a0a7c0450521 0x155628a8525078a) (w 0x15d2183c3070d95 0x15d6160850f05ee 0x143a15ac2bd0569 0x3ec01442bd86c6)) (q (w 0x1b6a014c129016a 0x164c2ba40b58312 0xd44287854508c6 0x4d4203833f0692) (w 0x15d62a2850e86c7 0x48c05883bf044d 0x69c0d280ce844f 0x15d422f8529044e))))))))) (q (q (q (q (q (q (q (q (w 0x72c09a84f106c6 0xa405a83f10382 0x52014c1890326 0x16fa05ac4070d7e) (w 0x4d625783a705fa 0x1aea0c4c43b0a99 0x89e1c48579091e 0xe321b1c10b0a6d)) (q (w 0x8d212fc25f04c2 0xf0c0fa4261876e 0x7c00e85b683eb 0x7e00b8398803b) (w 0xd8e2dc813906c5 0x190a1c6c4650011 0x71e0c981c706c6 0x221b1c0e50d2d))) (q (q (w 0xb8c12b43998162 0x20e022808284af 0x1b6a1dfc0af0731 0xf7429043c3844a) (w 0x93a1f8c52307bb 0x4e436d425784ae 0x14a437c41398392 0x10ee1ff823d08be)) (q (w 0x80c21d81cb0a21 0x4e42dc809309e2 0x9c021443b87e2 0x12a2013c3f10162) (w 0x29e05780a7044e 0x1a740ac813f01cd 0x29c004801f01f2 0x7241f881f7004e)))) (q (q (q (w 0x47436d40278876 0x10ec01385b9014f 0x29a013c1c907e2 0xfc401386cd0392) (w 0x2b42e884ec814f 0x14a4293804308be 0xfc428885c70d4a 0x145c0e584e10126)) (q (w 0x190c1c680870102 0x33a0acc3f100ae 0x24c08a8045014a 0x5642db80e90c86) (w 0x13c423586cd027a 0x9e1f88027014e 0x143202bc0570719 0x10c10e83ff033e))) (q (q (w 0x29604983990406 0x117c11e81cb0a25 0x146427185c70a52 0x9c1eb83ff0786) (w 0x29404380810406 0x16e4349805f0126 0x9c1f183f10d9a 0x1514278405f80e2)) (q (w 0xffc28986db023a 0x14a422f81cb0392 0xf5c28c84e30b8e 0x204043805f004e) (w 0x55415740278126 0x73c26886a48103 0xfc40fb80270392 0x204330402780be))))) (q (q (q (q (w 0x7c013859d0912 0x17c0e283f10006 0x7c09c8056803f 0xc200fc3f100be) (w 0x16dc02180b1015e 0x9e1f8801f038e 0xc636686930221 0x7dc098813d0d49)) (q (w 0x42c0138031005a 0xfc400f81c70b6e 0x7c07d85b6804f 0x144200fc02707e2) (w 0x2013c50107ca 0x79c012800d016e 0x34402c808f011a 0x119c29f842d047a))) (q (q (w 0xffc2e182c908fa 0xfc436980770806 0x7c2a582f30456 0x36154855e8003) (w 0xfc401380010a2a 0x7c26b854b0456 0xb61aa845c8003 0xedc36e85890b92)) (q (w 0xfc40e5800105c2 0x74400f854b0456 0x7e213851a8003 0x11fa018c3330ab9) (w 0xedc1d340578666 0x17e1c2869080b3 0x18aa040c0b50269 0xe240244087881a)))) (q (q (q (w 0x23e1f183608093 0x5b2031c00700c5 0x103419740a5881e 0x2de1f180c0814f) (w 0x572060c4810a35 0x2da088c12b070e 0x147429240b78816 0x4d627f84fc8263)) (q (w 0x7ec24c80670755 0xb1c1f883b7043a 0x7fa09cc5490262 0x1a9403382870702) (w 0x44c389815587f2 0xb1c09883f1076e 0x2c419541598a92 0x67e170815882db))) (q (q (w 0x13d402285710605 0x20e1c484f10106 0x93c1fc82870d49 0xedc1ab83550e26) (w 0xedc1638154838b 0x5561f881310a92 0x1c4c08581dd05e1 0xae404181c502aa)) (q (w 0xfc414f819f02b2 0x4e416381310002 0x4c41f8855f0a92 0x20e38983f88003) (w 0x3560e980d508d9 0x428a800d0261 0x912000c01f07e2 0x1412006c1750b4a)))))) (q (q (q (q (q (w 0xeaa09cc52507b6 0xee42d8415588d2 0x143c0e580c082b3 0x13e20cfc2370b2a) (w 0x30a0e2c4dd00ea 0xccc0cf408b8116 0x121c0ef40c38472 0x2740738407021a)) (q (w 0x121c0d6410d8326 0xb441d383cf0646 0x274073810d059e 0x242086c193080e) (w 0xacc02380218042 0x76c2a882d503c2 0x101c307800f068e 0xf3c04e80e705d6))) (q (q (w 0x82048c10d074e 0x121c0f0804700de 0x39c04882d30aa2 0x101c04e860f05d6) (w 0x86086800f0c9e 0x6da037c2db09bd 0x1d40378435083a 0xd3c07484fb09be)) (q (w 0x3c278840704b6 0x6040c9802100d6 0x89420a83fa8043 0xb441e7834680d7) (w 0x84048c3ad0752 0x101c0484021880e 0x43605182fa8123 0xab40cc81c1069d)))) (q (q (q (w 0x101c010809105a2 0x704203870e8333 0x67e0cc8091074e 0x30a0d6c19900b1) (w 0x8b4061c0390b2a 0x6de19984070b4a 0x12c0ab80510291 0x139404b80b68097)) (q (w 0x25e28185090a0e 0x4ec06385950182 0x2d4203804b02ba 0x31c061404b8666) (w 0x12c268814702ba 0x77c0ba81b7048a 0x40405a8333080e 0x12dc277855a8097))) (q (q (w 0xb142ca80970dc2 0x34c1ce40978dee 0x25c01a808b018e 0xccc203804b03b6) (w 0xba01ac101016a 0xccc08080350242 0x183c073824f0e1e 0x19402e81ad013a)) (q (w 0x67c33f8005000e 0x6040cc83a7075e 0x193c20380210122 0x104c08f81608043) (w 0xac13d402f880e 0x13c408e81608057 0x11da01ac039008a 0x1bdc28d852105ee))))) (q (q (q (q (w 0xd642e785ea8097 0x22e1f3818880bb 0x13d426c80450cb1 0x133c14c82b08123) (w 0x146c290826f012f 0x1b0c19e80e702ee 0x840738333080e 0x8204ec1fd0126)) (q (w 0x7b403740b7867a 0x149427d852100df 0x2dc19980c38a36 0xcdc04e800f09e2) (w 0x841d080830326 0x30c278409d816a 0x274092811d001e 0x64c07383370666))) (q (q (w 0x2d401083a10106 0xa2c17283d2813b 0xd1400480470536 0x16940ad802b002e) (w 0x65c20381df001e 0x50c33e81f30326 0xe840418333028a 0x27410c8223016a)) (q (w 0x8419e802101ce 0xae00781de802f 0x146c007806f09e1 0x165425c40478a42) (w 0x4740fc82030446 0x172c0498337008e 0x1494199851b0042 0x148427d80b500d6)))) (q (q (q (w 0x11e05b801701ce 0x1be28d81690a41 0x2a411384f10b2a 0x172c049804708b6) (w 0x39c00b806b0666 0x25a00bc0b7016a 0x1414051822d08ae 0x11e29086e30a36)) (q (w 0x11c2ca81db0181 0x84073833d0a0a 0x11e00b83330396 0x46c21985a7011d) (w 0x146c28285210672 0x13c419e833700d7 0x5c0108333008e 0x11c1178358808f))) (q (q (w 0x17aa023c0e7016a 0x17204bc359028a 0x119c043409d816a 0x9bc17b835b093e) (w 0x141428785250a42 0x27419b854b0a36 0xccc0108017008e 0x11e14c828c802f)) (q (w 0x5e010833d002d 0x12f204ec12f09bd 0x161427840a98416 0x3ca060c039008a) (w 0x13ea061c179080e 0x276287816b013a 0x1aa069c1cf002d 0x8405b83370666))))))) (q (q (q (q (q (q (w 0x1ac35684f080d7 0x1ae05b8017080e 0x1b8c047849d0521 0x45401c851b0a42) (w 0x2fc1288611055e 0xcdc199840701ea 0x1ac01080b7002e 0x13c4160809c8043)) (q (w 0x1140698021001e 0x422010c02109e2 0x1ae06884f10072 0x5e00b81d90041) (w 0xe92010c317099d 0x31a047c017016a 0x127c019853f0baa 0x93c05285ed099e))) (q (q (w 0x13ac19e83550a42 0x13ec26f8075083e 0x143c0d481ab03ae 0xa940ea83d30392) (w 0xeac19b829f059a 0x2d400b83bb0752 0xccc28d808f0a4a 0xb04054850e8067)) (q (w 0x5c0d08032811f 0x139410b8508802f 0x13441b9403389de 0xe5c164409d86d6) (w 0x152c0e58118814b 0x462054c54308ba 0x2a411940b58316 0x11742a580b5064e)))) (q (q (q (w 0x15642c040a98a86 0xedc22e854b0152 0x132a054c3f30a86 0xc9c054868b0576) (w 0x150c1db845d0a96 0x150c1aa85888153 0x152405485430a5e 0x10241c2822a8153)) (q (w 0x132c2a140b78152 0x2dc16282fd0456 0x178c04e40c78152 0xbfc1158407067a) (w 0xeec05480b7058a 0x322054c543018e 0x205bc3bb0bca 0x39a063c0dd016a))) (q (q (w 0x2a404b80c706ae 0x17a064c5430272 0x31c07380c90216 0x150c09c80a9012e) (w 0x110c302802680bf 0x14541ac8203047e 0x4e40548097002e 0x17c00081810a86)) (q (w 0x31c07384d7039e 0x150c09c80a9012e 0x31c07381dd00be 0x2a42a18139012e) (w 0x24c14f85c2804f 0x17e189830f09aa 0x60422f83930abd 0x158c03c8443047a))))) (q (q (q (q (w 0xd9c02f83150696 0xffc0ec81cf0346 0x9c1ac82030806 0xb8c28a82ed05c2) (w 0x17ac2a483790226 0x4e40548543076e 0x9c05a80e6804f 0x2a409c80970a92)) (q (w 0x5fc1b240278a86 0x2a61bb827680bf 0x1aa05ac3b70225 0x1140f4406b8e22) (w 0x120a063c4070072 0xe42064c435083a 0x63c00040d382d6 0x2d417740dd87e2))) (q (q (w 0xc1419640f386b2 0x47e1fc83a70576 0x19ea09cc49109f5 0x25c0794143870a) (w 0xccc00b854081e7 0x19ac297824e828b 0x150420c8546828f 0x56e0b585f482af)) (q (w 0x8520b4c38306d9 0x1a7a020c54f0082 0x1bfc020816502ce 0x59e03a80228083) (w 0xb5a0bfc0170811 0x56416b41898686 0x63e00b82e3049e 0x1b1a02fc05f0a41)))) (q (q (q (w 0x4ac1c381690daa 0x666095869282d3 0x17fc24681e30bb5 0x143a0cfc2390582) (w 0x5e405941a38396 0xe1415b41a982ee 0x50e0a185228357 0x10204dc11b0135)) (q (w 0x15ec0c38183030a 0x105c202809b0896 0x26e34085228083 0x61c29685fb0985) (w 0xa64022858c8307 0x4c12e826300aa 0x1402680df04a2 0x125c0e584f109aa))) (q (q (w 0x15641e7813b0246 0x1a8c002810103b6 0x72c10e8363026e 0x22002c0e1092e) (w 0x2bc22e80df04b2 0x1140a9806f01d2 0x13c40498319022a 0x49424b812309aa)) (q (w 0x76c2ac83cf0bf2 0x72c1b18005027a 0x4e1db8558800b 0x7e404981810271) (w 0x145400280130b76 0x1a62002c21d0396 0x8740e583b70232 0x14302404d800a)))))) (q (q (q (q (q (w 0x9141308630800b 0x1a1437b821d0a7a 0x15608a82c10396 0xb8c08f83410b11) (w 0x1a941ac82870172 0x14f4318817f076e 0x1bdc10e80050c36 0x454037c2c10396)) (q (w 0x134a02ac68500aa 0x14f43188679000e 0x98416081cb046a 0x1c29e819a800f) (w 0x52c16081cb04c2 0x5c16c40078dee 0x6ec03c851505c6 0xcdc1ae849f08aa))) (q (q (w 0x11a42ab806900b2 0xa1c1ba84d100de 0x10041ff83590d4a 0x13ec29081a10302) (w 0x76c26f81d90396 0x101c19140598582 0x15641e883cf05b2 0x1415f80e708ca)) (q (w 0xcfc0cd819d0a66 0x52c0e581d900b2 0xb040d0824500aa 0x1bda003c6f7000e) (w 0x1c16080598e12 0x1a61d68522800f 0x2e6160817f0009 0x14141af82710b69)))) (q (q (q (w 0x10cc2d3838b02ca 0x83c07580ed01a2 0xffc03a865902a6 0x13ec29080550802) (w 0x76c26f82c10396 0x119404440df8582 0xf442d482d90bba 0x4f42ac801307f6)) (q (w 0x14373843f08d6 0xb040e581db01be 0x4e20380070296 0x1bda044c56509d5) (w 0x4e16080590026 0x4a01dc03b099d 0x1c541a44013808a 0x1641e7823480b3))) (q (q (w 0x98419f80130396 0x131a02cc2c10296 0x1b9c05c8559067e 0x2e616081d90396) (w 0x37e03a80c902cd 0x1024075c3330a36 0x137c009817f0a46 0x7c2076c2c103b6)) (q (w 0x120c2278567012a 0x40603c83ff030e 0xc6417e85990a35 0x157c1ac8409053e) (w 0x13ac06b803a8233 0x148c0c381010b9a 0x3b428a80790232 0x39c26f80b90a0a))))) (q (q (q (q (w 0x9140ec81d503b6 0x52c160840100b2 0x13ec009800700aa 0xb0438482c10396) (w 0x157c29140078dee 0xee30282c08027 0xafa02ac5e1000d 0xec0758505024a)) (q (w 0x3c00b84df0a46 0x13ec003814b00aa 0x15637b82c10396 0x13ec192839f09d5) (w 0x1428281cb0a2a 0x8bc1bd83fb00aa 0x1c1ec83b70a46 0x17c202cc6f70582))) (q (q (w 0xa8425884ab090a 0x148c18c80590a36 0xdec1d783b707f6 0x1c27d822f07b2) (w 0x1428281cb0a2a 0xec16086f700aa 0x76429e80e6800f 0xb0400384f102ea)) (q (w 0x37c17a850480ab 0x13ec00384f1072a 0x157a02cc2c10396 0x10d414f841d0c3e) (w 0x1bc28281670b32 0xedc1ac85590632 0x137c03a80590a46 0x72c20080e709f6)))) (q (q (q (w 0x9140ed81d503b2 0x4ca02ac2c100aa 0x148c07486a50712 0x1bbc04a80c90ade) (w 0x1d40ba84010a0a 0x7d407381db09be 0x13ec00384f103b2 0x1ba02cc2c10396)) (q (w 0x1be00384f1023a 0x5741cd829f06e1 0x19642278039094e 0xdfc09e81870906) (w 0xfe41fd8523075e 0x1642758325012e 0x137c03a806f0a0a 0x39c2bb817503b6))) (q (q (w 0x15427d851b03ea 0x7640e5840107fe 0x156160800709e2 0x2f40288281006d) (w 0x524096836f07f6 0x5d4090837b02ba 0x1541c3803b0aee 0x1c24160800709e2)) (q (w 0x142a003c6f70582 0xd5c2f440378346 0xedc04080f300ba 0x138a01dc017080e) (w 0x4c2028c4e107ae 0xee01380dd0076 0x58434d80fd0731 0x15625a811d080e)))))))) (q (q (q (q (q (q (q (w 0x13c400782db00a1 0xd3408580e700aa 0x108423d82cb04a2 0x4d403d84ad08a6) (w 0x60406e8403080e 0x11f2028c5150002 0x994165820d0c02 0x42c048834d04a2)) (q (w 0x13c400784d503be 0x1c1708515080e 0x3d400c80be80ab 0x1c4c36083f68033) (w 0x13402a801901ce 0x100c00b840700a2 0x64c0cb818101ba 0x401d83a1004e))) (q (q (w 0x1174041401985c2 0xd5c028c3550262 0xec1d080270032 0x44c02840198002) (w 0xe84013801907a6 0xaa00cc0010076 0x1c4c1fb81410d86 0x5c026840701ce)) (q (w 0xd3403c83a28057 0x774170810b04d2 0x10c01580b506ae 0xec1d080190586) (w 0x60406e8403080e 0x401381930a2a 0x343014001802e 0x5dc073400d880e)))) (q (q (q (w 0x101c174401982f2 0x1362c085228077 0x148a028c33d016d 0xcf429140558552) (w 0x1be1ca833e80b3 0x148a040c0070481 0xef42914083876e 0x2d615385228123)) (q (w 0xfb205bc007071d 0x1c2c840b9800e 0x326003858e817b 0x132206ec0070bb5) (w 0xe5430640df800e 0x3b6003853a81d7 0x1312080c007082d 0x1c2a34113800e))) (q (q (w 0x47e25785228233 0x148a096c0070bfd 0x1a0c29141338c7e 0x4e63038522826b) (w 0x148a09dc6cd0a45 0x1c0c291413d8d4a 0x52632285228283 0x148a0a9c6f10a45)) (q (w 0x1c17c415d84aa 0x32e00380ca82cb 0x148a0b3c007097d 0x62c291417786b2) (w 0x62e2f28522830b 0x1c1a0c9c3ef0a45 0x1c1414197800e 0x676003865a8337))))) (q (q (q (q (w 0x148a0d0c3950c61 0xdf429140f781ee 0x6de2658522835b 0x15820cac1950a45) (w 0x1c21841d3800e 0x196032852283cf 0x148a00ac0150a45 0x7ac291405780ae)) (q (w 0x7ae2b5852283d3 0x14c20f6c0070b05 0xe5420841f3800e 0x7de2c4852283eb) (w 0x4ba0fdc0070a59 0x1c083412f800e 0x7fe0038438820f 0x11da06dc00701b5))) (q (q (w 0x1c2aa420d800e 0x856003825e841f 0x194a0e3c1c70a45 0xe5415a4217872a) (w 0x7600e8522843b 0x148a0acc1590a45 0x25c29142278ae6 0x17602e8522812f)) (q (w 0x1ca116c0070919 0x1c0454073800e 0x5e00b85228117 0x148a0a3c1470a45) (w 0x1c02f417f82fe 0x56e003815a80bf 0x148a0c7c18f0a45 0x3cc291415582aa)))) (q (q (q (w 0x8be198852281e7 0x55a069c00701a5 0x148a0abc007072a 0x1c02041ab8356) (w 0x1e00381828083 0x148a015c02b0a45 0x14429140018002 0x1404050851080a3)) (q (w 0x15413c40a18a1a 0x8440b281ee8307 0x2661ed80990636 0x44a039c18700e5) (w 0x44e1e2865508f2 0x59623084bb0171 0x6e20b4c05902d1 0x7da077c1bb01de))) (q (q (w 0x1840ae41b986aa 0x18609a809b00ca 0x133c287817308a1 0x16b42894065878a) (w 0xf7c089409b8066 0x26c01985008227 0x26e35f851a8067 0xe241e480990a2a)) (q (w 0x4b42b385870976 0x141437780950866 0x13cc12284eb0432 0x137c073807502ea) (w 0x13ec0ea81db03b2 0x148429281310396 0x2642bb86048133 0x133c01e80468133)))))) (q (q (q (q (q (w 0x13ac06b8020808f 0x4640968421012a 0x13ec28a83c900f6 0x125c28285490396) (w 0x79c04d41358132 0x36413f409b8a0a 0x26c210807509be 0x15240e584fb0232)) (q (w 0xf1c0bf409b8a0a 0x13ec24b81350136 0x2661c480990396 0x12b204dc1b508a1) (w 0x36608b85c703c6 0xf0204fc09f02d1 0xa8c1884135863a 0x192c18f827504e6))) (q (q (w 0x1428741698c4a 0x1dc06441738a4a 0x13ea064c1d109be 0x45c23381010792) (w 0xce28a80330a1e 0xde1e38017006d 0xde01b81a309e9 0x4b20bac21f0319)) (q (w 0xcd20bfc4df00ea 0x8ec066418d802e 0x206295808083c7 0x8ec16d41e7819e) (w 0x7bc367865883df 0x39a0f7c0450806 0x4ac084869b0cce 0x11540de4109870e)))) (q (q (q (w 0x6f620386a68257 0x178a108c4070afd 0x5c2f0421980b2 0x6c0ba80e6843f) (w 0x1aca00dc1fd0d36 0x145401381970792 0x13ac28280950666 0x31c0e64197899e)) (q (w 0x6742108163022a 0x82404a811902ce 0x1b9407880e682cf 0x101c01c804509e2) (w 0xe4049810881e3 0x64a084c64d0bbe 0xc1a0c9c5e1061a 0x39c316812506f6))) (q (q (w 0x7d20cec1cf0392 0x86c0e5801701aa 0x68609281a081ab 0x60a014c02909d1) (w 0xb9c0f541838666 0x7d6199822e83d7 0x44a104c38707d5 0xf1c039411385e6)) (q (w 0x5e00b80f680e7 0x2035c07700d5 0x4fc0fe40f787ba 0x1b1401f4137826e) (w 0xec07d811d0252 0xec11285ae807f 0x72c2ac83fd07ee 0x10f41e780fb053a))))) (q (q (q (q (w 0x396203860f01ca 0x61c228814d037d 0x31a09fc10108aa 0x108406781fb022a) (w 0x143a0a6c3c70232 0x6fe22884cf02f6 0x22c0b1800f007a 0x28c1e3814d02fe)) (q (w 0x22c0d484fa8117 0x6340a2851b0a0a 0x1bc072414d8666 0x29c07385250242) (w 0x73c0af81c90072 0x143c20380fb0076 0x146c04584fb0396 0xee199818d028a))) (q (q (w 0x534267803d03cd 0x143c051803b02c6 0x141404584fb0396 0xccc0c681450a36) (w 0x72c0f3850e8077 0x13c4022808b09f6 0x141405181450076 0x5ac199818d0a36)) (q (w 0x72c287803b09e2 0x634282808b09f6 0xee199851b028a 0x73c01f816b09e1) (w 0xfe0e5850f0076 0x22e073811d0d91 0x2403780ff0d0d 0x39c36481e1024a)))) (q (q (q (w 0x101c0e98191039e 0x18d40e5850f031a 0xec0498333034a 0x13c40e7808a8147) (w 0x24c0d286350146 0x79c01f803b0666 0x3040e5850f007e 0x6bc025403f880e)) (q (w 0x8341ba805f0632 0xf1c28d81150a42 0x5d40d2404b89f6 0x24073804b0126) (w 0x474094804901ea 0x31c0af8111099e 0x1262038039007a 0x3f405d84a10035))) (q (q (w 0x109200dc40701ea 0x1bc290834f04de 0x24c203801b0422 0x12406d80cf09d6) (w 0x464210847309e2 0x6e28d84fb078e 0x52c16d800f09bd 0xf1c08c84210036)) (q (w 0xccc0c6803f09f6 0x66a00dc03b028a 0x79a01fc3c700ea 0xfc27d81a30146) (w 0x13c4007804509be 0x58c1998145031a 0x58c040403f8036 0x1260e5850f0036))))))) (q (q (q (q (q (q (w 0x39c0d38171026d 0xec07d810f0392 0x126024803f0036 0x5ec025c4510a1d) (w 0x58c2f981be80bf 0x464210803f0036 0x63402484fb078e 0x12a040c1450666)) (q (w 0x51404081a501aa 0xf1c00d81630076 0xccc0c6804909f6 0x1d402f80208077) (w 0x464210803b09be 0xfc02484fb078e 0xccc0c6801b02c6 0x3140b0401b828a))) (q (q (w 0xf240cf403b82be 0xfe28784fb0a0a 0x12607b862d004d 0xea025c01b0669) (w 0x2f427880390216 0x4ea01dc4070336 0x52202fc1c909a2 0x17c015859d00ce)) (q (w 0xae00d871307ee 0x17e000859702a5 0x19e0a4830b0b39 0x13c409280f70335) (w 0x2b411181e903fa 0x22e05884588103 0x172a051c19d0c45 0x31a014c029077e)))) (q (q (q (w 0x39c00c82310e0a 0x149200cc1c9064a 0x13c40108019010e 0x66c210845f09d6) (w 0x4640768167017a 0x72c28780270a0a 0x6c28a84df00ee 0x2f407880648033)) (q (w 0x1dc0e580a301ee 0x640e480e709be 0x6c0258515078a 0x2f407c803480cb) (w 0x83c01483d509e2 0x72407380650a4a 0x101c02580770032 0x6c28a83c509be))) (q (q (w 0x14540ff81728033 0x61c06e40298036 0x1e41e280270a0a 0xa201ac01b0a2a) (w 0x1e408080dd0302 0xa627d801b0a2a 0x1961d283010b39 0x3dc03281a101cd)) (q (w 0xf1429287130052 0x14da014c01b0a2a 0x24c01c80a38d36 0x83c0bf80bd09e2) (w 0xd401483e907aa 0x6427d80790096 0x14541e284df080e 0x1adc27840198036))))) (q (q (q (q (w 0x5cc294845f037a 0x3dc01383d500d6 0x6407180770076 0x6600d8515078a) (w 0x20c015402989be 0xd6014818c8057 0x7da015c02b01e5 0xba016c0f3005a)) (q (w 0x13c4104807981f6 0x34438880210072 0x1494043845f0a52 0x72428780e7005a) (w 0x1dc01482e10396 0x6c28a84df006a 0x35c00640218a0a 0x133c06c850f03aa))) (q (q (w 0x108422f845509d6 0x25401c803d09e2 0x66c08c80ed0202 0x1dc1e4817f017a) (w 0x1414013801b0a2a 0x13ec0e78020801b 0x78a006c4df001a 0x172c04980ad057a)) (q (w 0x14940e586750a1e 0x24c01c84a28043 0x101c09680bd0336 0x13c42948108810f) (w 0x29e2e881ef08be 0x29c28781930b75 0x13ac0438001024a 0x8427d83c90102)))) (q (q (q (w 0x1dc01580e70a4a 0x34033851509be 0xb8400d80350052 0xae20382188043) (w 0xf2401d80818002 0x19c01081cf09f6 0x137c01a8077001a 0x3600d85150052)) (q (w 0x6ea010c025020d 0xa620e8479014a 0x39c1bd81270099 0xe0018185002e) (w 0x2440048619049d 0xc0db81950936 0x13aa001c40700b2 0xf1428a4017864a))) (q (q (w 0x6c28a40358036 0x94083850e8077 0x2f4215842108be 0x13608c80ed025a) (w 0xd401d8077004e 0xc043114091801a 0x1b74024c0f70092 0x21e04386dc814b)) (q (w 0x6c0ab8091014a 0xec03b8035001a 0x2441ea8086814b 0x1dc01a80a50a4a) (w 0x117c01040878076 0x4b405e842b0842 0xf7c286811901da 0x9408381728043)))))) (q (q (q (q (q (w 0x2f4215842108be 0x1dc08c80ed025a 0x1ac0148434804b 0x12403280e709f6) (w 0x6c1f4802501ee 0x44c04380210122 0x3401a803b00ee 0x14941ea804c8043)) (q (w 0xd401d80770042 0x9ac0164021801a 0xbf422e80130382 0x101c0e780b3012e) (w 0x89c226824e804b 0x6b4139830900d2 0x1e4278402980b2 0x14a406887110072))) (q (q (w 0xa4105811708be 0xec03b80210a0a 0xdc36e80298a4a 0x960258021004a) (w 0x2400e83cf0ca1 0x2bc18580b10282 0x9433a86dd0b96 0x13ec01084070096)) (q (w 0x77a00ec03b0792 0xbc278402581c2 0x4c02280030382 0x68c1648029053e) (w 0x46405e847b0072 0x74025800d004e 0x1b74010803b00ee 0xc3402f812c8007)))) (q (q (q (w 0xc33a85cb0126 0x84203804b0dba 0xe00e803b00ee 0xfa014c0210319) (w 0x39a017c077004e 0x3a4095403580ce 0xb2c128834d09f6 0x464080847b06ae)) (q (w 0xd4040800d080e 0xa401780770042 0x7601d801d0006 0xbc00e80670049) (w 0x8401d80030052 0xf5402485248007 0x82402880e6803b 0x13c42678099017e))) (q (q (w 0x66c1288039007a 0x13ec1e480df017a 0x6c26a8515001a 0xe00c80030396) (w 0xd409281930835 0x4013802b00b2 0x137c02580190006 0x14da006c1d10007)) (q (w 0x24c26785050dca 0x177c18b8039027e 0x143c27d807b0c9a 0x464210800f080e) (w 0x6c0068515078a 0x28a00cc00303ba 0x14d428d4021880e 0x7740cc80e6804b))))) (q (q (q (w 0xf7c07b8027003a 0x66001800f0032 0x2f404980390041 0x77408c8421019a) (w 0xa00ec00300f6 0x6600c802183b6 0x16c19382ed0371 0xa600c8003012e)) (q (w 0x149410583c90459 0x8b2015c50f09f6 0x75c001402f8416 0x25c19082ec806b) (w 0xcc00c8003005a 0xd4073802703a2 0xce02580030036 0x5e406181ab0a3d))) (q (q (w 0x6c20380e101ea 0xcc001800f0032 0xce0258003032e 0x34014802b0a09) (w 0x145401a80e7004e 0xc0ee80330036 0x1fc10081c6801b 0x19d40b685bd0012)) (w 0xc00780190036 0x298096 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,128657826734194),(1,1826968),(2,139102583791803),(3,36890539555398832639022803091815063594),(6,14966849722),(7,14966702233),(9,139102315233394),(10,121510666362994),(11,139103053766684),(12,1826931),(13,1827031),(14,67404514313996156780863543),(15,15705260155),(16,1827009),(17,157236270161942),(18,14631256091),(19,1523835),(20,14966808759),(21,9298023804341815271483),(22,139102919524466),(23,563017031549984827),(24,986407080079843475),(32,37783433399994730701840431),(33,138554170359931),(35,22415540298),(42,120410953375858),(43,990912328974811250),(44,15772442738),(46,1139531664084762738),(48,8338914727845095194738),(49,8634076146022420242579),(55,15705333875),(57,36876480731300742438445082),(62,1058473470210654343),(65,16980549746),(68,9335052420824926732316),(69,9335038892432046751883),(71,7084112706697173352473),(75,139102986281074),(77,4501298318200700985367),(78,8781708649256550039720),(79,1058448728984510578),(80,777497074875311477968066723887),(84,1657393389530579024),(85,8670969634721742692491),(90,120410819158130),(91,202317388120112),(92,14020088513050675347516),(94,67078128320526),(100,824206564927078414),(101,4353913519544891490351),(105,1657384041869484079),(110,549504029416636438),(117,67103426741923787801411699),(119,93702598237104098211381288),(128,28992028790),(134,12765696396991528583227),(139,21475369020),(140,28723593334),(143,124259646742642),(150,67078128353302),(151,292764215570276366),(152,16913350779),(153,1139531116812361842),(154,9335106464020656914632),(156,124257364779122),(158,139104060145778),(161,129205905178738),(163,129207180558450),(167,183623408468015),(170,1098993770282803314),(172,972894631594877042),(173,67078128672815),(174,986406526230118514),(178,11843372712352948256828),(180,71032583243134717486383254),(183,224854490382385),(187,139102986403954),(190,106114483200145),(193,8634062633022300176498),(196,9003033547145962250450),(197,124257096343666),(199,968389382297419890),(202,1017933924591100018),(205,67078128525334),(207,4501537014479248089110),(209,1499200),(226,981884784526180375),(227,842273745968218226),(230,157234122432526),(242,563008783400542222),(243,35737349341198),(245,8080642294766592663666),(246,8043429001561834479638),(249,29058670640),(250,986407080079573106),(251,139103791939698),(265,1842040971433844776),(266,202317387866183),(267,981904029939548275),(270,1103501769634365555),(271,15772344434),(276,106115557032093),(277,138554170097787),(278,67078128672828),(291,216059672625224),(299,8191322759208849825927),(307,130857051955366),(322,1288149352678916118),(327,183623811121199),(332,1179729),(366,70126036465887687812391086),(369,14564384972),(374,14564294809),(379,16913350765),(404,65425304379439),(412,157244792987695),(425,197919140020263),(436,4390617849910085861390),(474,162181455118376),(485,1765476482522202166),(494,15704481907),(506,1139544861982810317),(528,3514655),(529,3547451),(532,3449113),(535,27381104721),(542,127558516924591),(544,3219811),(546,1396179110363324454),(547,3481903),(549,3547439),(552,67078128672816),(554,3547447),(555,869298093920854161),(558,139103053766856),(568,3481935),(578,3514715),(581,8634076146022420430995),(585,472924145463132199),(601,40686628061198),(605,3416445),(608,3383659),(621,15704498285),(635,4362461226),(660,3383583),(668,3383599),(670,139103925928117),(679,11142315338119512449038),(681,1818799),(691,3416379),(692,15772401839),(694,35737282330638),(713,3481969),(720,11142315338119445266446),(723,3416427),(725,1711436585058926652),(736,8154384215269987958920),(738,999919527894032538),(745,1630371791766306890),(752,1925342),(755,1818670),(766,999917328870596743),(773,999917328870269063),(787,999917878961954951),(788,9335124487215729164461),(793,842273746773524627),(795,1139531665762648237),(803,819738705199775883),(852,67103352950441142543122578),(856,13355929156955920621615),(859,21475369007),(860,14361747479),(881,14630608971),(885,128655343706227),(890,19193520150),(900,16980123837),(905,139100906021032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568496,get4 s2568496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x27a019c3b501dd 0xa4001800f0032 0xc00e800e806b 0xd4000801b0a2a) (w 0x145427d83c90032 0x8400d800d0052 0x1ec10f85148003 0x3600085528007)) (q (w 0x222007c165022d 0x42f040198002 0x940b581e68037 0x7600684f1008a) (w 0x8628a83c502b5 0x42b440298bce 0xde07f807c806b 0xfd201cc2750c51))) (q (q (w 0xee17183cd06f2 0x724004803901cd 0x117401d86270062 0x41c2835506ae) (w 0x417382dc8063 0xee00684f08073 0x7aa01ec1330059 0x56201fc2490496)) (q (w 0x50c133824f016a 0x9d40a3800901fe 0x6540c5809d04e6 0x1261c28059039e) (w 0x5c15580ab0011 0x24c04a801909d6 0x5ac01b81e70002 0xc4000855309e2)))) (q (q (q (w 0x148408d84f6802f 0x154c2788045002e 0x5bc21740178002 0xec41d980a9016e) (w 0xbdc21e80b906a2 0x9c01a852100de 0x118c2c984610976 0x5c292820b022e)) (q (w 0x148200cc505003a 0x1c404984eb02d2 0x1bd406781cd0a9e 0x64278804502d6) (w 0x45c22f85290a72 0x7400b85250416 0x9c01480010a0a 0xc6402b40178002))) (q (q (w 0xcec2e985ab04da 0x118422084c10976 0xbc08b83cb08be 0xb1c01e85250416) (w 0x148428281b1004e 0x5ac06440198092 0x145400684f1008a 0x3600e80170032)) (q (w 0x3a00bc0010311 0x9c0fa8155075e 0x7c200cc20b00aa 0x46c2d081b3004a) (w 0x10dc2b384470a42 0x13c437a80450866 0x87c00080270aa6 0x115c0ec82288053))))) (q (q (q (q (w 0x8e0118285099a 0x168422484210671 0x429085e7008a 0xc617584de805f) (w 0xa400181b5005d 0x13c01184f08053 0x46421081ed0dea 0x76c0e24023804e)) (q (w 0x72c16c829f021a 0x1c40138119090a 0x1d429080310002 0x141401480230006) (w 0xf24012812c8007 0x9c001851500f6 0x137a001c1cb09f6 0xa603a802583b6))) (q (q (w 0x141400183c70046 0x179a001c1cb09f6 0x9c1e380290336 0xc40fa40238002) (w 0x1c403d80750a2a 0x1ac2014c0230006 0x1484282852509b6 0x18401e833700b2)) (q (w 0xf2421985150b4e 0x11401480bd01a2 0x154c27881cb004e 0x13ec00080230006) (w 0x416f40038396 0xa600082d68047 0x17f2017c0010b89 0x435440318002)))) (q (q (q (w 0xde000860a806b 0x122a024c00100c5 0x412b404b8002 0x13e00080ea809b) (w 0x12a000c001000d 0x52c01c40078296 0x81408180328073 0x8b42288445040e)) (q (w 0xf840c3810108aa 0x12e0b580b68067 0x143a028c24b0269 0xf1c01940598006) (w 0x2019c0590a0a 0x139c19283f9075e 0x25405085130406 0x10408d80730196))) (q (q (w 0xc2808511030e 0xf1c01981010846 0xcc0ad801b0dd6 0x61e3801b0dd6) (w 0x7401e86b9033d 0x16400080270a0a 0x145401e801c804f 0x402c80270792)) (q (w 0xbc049808e804f 0x6417582e309be 0xac28a801d00aa 0x6c400182f70a4a) (w 0x9c11585050002 0x142000c0590036 0x427d4003849a 0x400680588003)))))) (q (q (q (q (q (w 0x361aa80388003 0x200cc2210001 0x2b4000401d8162 0xae0fc8000804f) (w 0x2017c1230001 0x4e40004033844a 0x10631980008073 0x2028c7130001)) (q (w 0x1c00040498092 0x1660e38000800f 0x2002c0050001 0x5f407340018116) (w 0x26c0a8405b83b2 0x94287405f82d6 0x112c05e807500be 0xf1c00d83dd0202))) (q (q (w 0x13ec01d80450076 0x1040748368804b 0x18dc0264041810a 0x4001845d0012) (w 0x6028853d01ce 0x13c10e82bb07f1 0xbc01540038052 0xc401180090386)) (q (w 0x53c1288003042e 0x14f407380010dc6 0x73c23a852100a2 0x1144020806f001a) (w 0xec022816b07ba 0x68c01d816b03e6 0xf74010801b004a 0xec012801b0346)))) (q (q (q (w 0x1254109800e8003 0x124c1a981050762 0x12c14b82950ada 0x14940f984a501a6) (w 0xf740d1816b05ee 0x6c01d8025008a 0x6429e40018002 0x1c404980588007)) (q (w 0x401d86f5019e 0x13ea006c03b008a 0x1140b584df025e 0x1adc01d400f8076) (w 0x3e007850e8033 0x191a010c0010079 0x960ae81830092 0x14a422f80190a1d))) (q (q (w 0x52006c00f001a 0x1c2400081770042 0x14a002c00d000a 0x15c14485c10486) (w 0x12cc147826d0526 0x3e01d80450002 0x11bc123806d0119 0xa6200ac21504a6)) (q (w 0x4400a828f001e 0x2c12d80370046 0x2413e82f705c2 0x740c7803509d6) (w 0xfc02a8093004e 0x10a40e58025000e 0x10dc2388593086a 0x6c01d82c70dea))))) (q (q (q (w 0x1e000800d000a 0xcdc275803900b5 0x146c02385d303ca 0x1400385250dc6) (w 0x10cc2d380450002 0xec37a843708e2 0x3400d852100ea 0xf24098819a800f)) (q (w 0x1401d80070a2a 0x13ec26f80750036 0x172002c00d0396 0xb417681dd0642) (w 0x1e00280010006 0x4c4004c32902b5 0x6c287803b000e 0x7c06e400789f6))) (q (q (w 0x14540c083c900f6 0x47c15d80170026 0xbb40fb8355049e 0x25c019813d050e) (w 0xc04181dd01ce 0x143a000c001000a 0xec00080430012 0x627d80070036)) (w 0x600081d10009 0x81db0009 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h15 h16 h31 h39 h48 h79 h92 h95 h97 h103 h112 h115 h120 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u55 := (R u63 (R u56 (R u39 Z2814 39) 56) 63)
  have u123 := (R u127 (R u124 (R u115 Z3049 115) 124) 127)
  have good : Claims4 f s2568496 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1499 u95 95) u125 125),(R u63 Z3233 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z546,(R u98 Z1936 98),Z3735,Z546⟩,⟨(R Z964 u81 81),Z2306,Z4050,(R Z964 u81 81)⟩,⟨Z1235,(R (R Z2802 u114 114) u120 120),Z1235,Z1235⟩⟩,⟨⟨(R Z190 u66 66),Z1533,Z3337,(R Z190 u66 66)⟩,⟨(R u15 Z633 15),Z2076,Z3829,(R u15 Z633 15)⟩,⟨Z1053,Z2363,(R (R Z4136 u48 48) u112 112),Z1053⟩,⟨(R u92 (R u82 Z1316 82) 92),Z2947,(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z1631 u16 16) u28 28) u31 31),Z3498,(R u15 Z314 15)⟩,⟨Z719,(R u98 Z2157 98),Z3881,Z719⟩,⟨(R u82 Z1115 82),(R u115 Z2621 115),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u92 Z1369 92),(R u124 Z3003 124),(R u92 Z1369 92),(R u92 Z1369 92)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1802 34),Z3615,(R u65 Z446 65)⟩,⟨(R u82 Z906 82),Z2223,Z3935,(R u82 Z906 82)⟩,⟨(R Z1181 u95 95),(R Z2726 u55 55),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1447,(R u63 Z3137 63),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1503,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z559 u79 79),(R u98 Z1949 98),Z3756,(R Z559 u79 79)⟩,⟨(R u82 Z997 82),Z2313,Z4064,(R u82 Z997 82)⟩,⟨Z1262,(R u127 (R u115 Z2850 115) 127),Z1262,Z1262⟩⟩,⟨⟨(R u65 Z232 65),Z1538,Z3434,(R u65 Z232 65)⟩,⟨Z652,Z2102,Z3837,Z652⟩,⟨Z1063,Z2375,Z1063,Z1063⟩,⟨(R u92 (R u82 Z1325 82) 92),(R (R Z2960 u123 123) u125 125),(R u92 (R u82 Z1325 82) 92),(R u92 (R u82 Z1325 82) 92)⟩⟩,⟨⟨Z332,(R u98 Z1735 98),Z3542,Z332⟩,⟨Z723,(R Z2193 u47 47),Z3885,Z723⟩,⟨Z1126,(R (R u115 Z2642 115) u123 123),Z1126,Z1126⟩,⟨(R u124 (R u92 Z1424 92) 124),(R u63 Z3037 63),(R u124 (R u92 Z1424 92) 124),(R u124 (R u92 Z1424 92) 124)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1829 98),Z3620,(R u65 Z452 65)⟩,⟨Z917,Z2258,Z3951,Z917⟩,⟨Z1190,Z2736,Z1190,Z1190⟩,⟨Z1467,Z3177,Z1467,Z1467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1510,Z3317,(R u65 Z116 65)⟩,⟨Z613,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3774,Z613⟩,⟨(R u92 (R u82 Z1010 82) 92),(R Z2325 u125 125),Z4074,(R u92 (R u82 Z1010 82) 92)⟩,⟨Z1273,(R u56 (R Z2883 u55 55) 56),Z1273,Z1273⟩⟩,⟨⟨(R u65 Z239 65),Z1546,Z3460,(R u65 Z239 65)⟩,⟨Z664,(R Z2112 u97 97),Z3854,Z664⟩,⟨(R Z1072 u81 81),(R Z2379 u112 112),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1341,Z2971,Z1341,Z1341⟩⟩,⟨⟨Z381,Z1746,Z3575,Z381⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z2207,Z3913,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2647,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u124 (R u92 Z1430 92) 124),(R u124 (R u92 Z3113 92) 124),(R u124 (R u92 Z1430 92) 124),(R u124 (R u92 Z1430 92) 124)⟩⟩,⟨⟨Z512,(R u39 Z1868 39),Z3684,Z512⟩,⟨Z948,(R Z2271 u112 112),(R (R Z4025 u48 48) u112 112),Z948⟩,⟨(R u56 Z1200 56),(R Z2751 u125 125),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z1473 u31 31),Z3201,(R Z1473 u31 31),(R Z1473 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1528,Z3325,(R u65 Z127 65)⟩,⟨Z628,(R u56 (R u39 Z2021 39) 56),Z3803,Z628⟩,⟨Z1037,Z2329,Z4123,Z1037⟩,⟨(R Z1282 u81 81),Z2934,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z300,Z1606,Z3465,Z300⟩,⟨Z701,(R u98 Z2145 98),Z3873,Z701⟩,⟨(R u82 Z1107 82),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1363 u28 28) u31 31),(R u124 Z2994 124),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩⟩,⟨⟨(R u1 Z411 1),(R u115 Z1782 115),Z3591,(R u1 Z411 1)⟩,⟨Z820,(R Z2219 u123 123),Z3925,Z820⟩,⟨(R Z1176 u95 95),Z2710,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u124 (R u92 Z1438 92) 124),(R u63 Z3127 63),(R u124 (R u92 Z1438 92) 124),(R u124 (R u92 Z1438 92) 124)⟩⟩,⟨⟨Z522,(R (R Z1901 u97 97) u103 103),Z3719,Z522⟩,⟨Z960,(R Z2300 u47 47),Z4040,Z960⟩,⟨Z1214,Z2787,Z1214,Z1214⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3226 u125 125) u128 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1500,(R u63 Z3237 63),(R u65 Z24 65)⟩,⟨Z547,(R u98 Z1937 98),Z3738,Z547⟩,⟨(R u18 Z971 18),Z2307,Z4055,(R u18 Z971 18)⟩,⟨Z1236,(R (R Z2805 u114 114) u120 120),Z1236,Z1236⟩⟩,⟨⟨(R Z191 u66 66),Z1534,Z3339,(R Z191 u66 66)⟩,⟨(R u15 Z634 15),Z2091,Z3830,(R u15 Z634 15)⟩,⟨Z1057,Z2364,(R (R Z4138 u48 48) u112 112),Z1057⟩,⟨(R u82 Z1319 82),Z2948,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u15 Z317 15),(R u92 Z1649 92),Z3536,(R u15 Z317 15)⟩,⟨Z720,(R u98 Z2160 98),Z3882,Z720⟩,⟨(R u82 Z1119 82),(R u115 Z2623 115),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u92 Z1370 92),(R u124 Z3004 124),(R u92 Z1370 92),(R u92 Z1370 92)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1826 98),Z3617,(R u65 Z447 65)⟩,⟨(R u82 Z907 82),(R u124 Z2252 124),Z3939,(R u82 Z907 82)⟩,⟨Z1182,Z2729,Z1182,Z1182⟩,⟨Z1453,(R u63 Z3138 63),Z1453,Z1453⟩⟩⟩,⟨⟨⟨Z88,Z1504,(R u63 (R u56 Z3266 56) 63),Z88⟩,⟨Z565,Z1955,Z3763,Z565⟩,⟨(R u92 (R u82 Z998 82) 92),Z2315,Z4068,(R u92 (R u82 Z998 82) 92)⟩,⟨Z1265,(R u56 Z2874 56),Z1265,Z1265⟩⟩,⟨⟨(R u65 Z233 65),Z1539,Z3437,(R u65 Z233 65)⟩,⟨Z653,Z2103,Z3840,Z653⟩,⟨Z1064,(R Z2376 u112 112),Z1064,Z1064⟩,⟨(R u92 (R u82 Z1328 82) 92),(R (R Z2961 u123 123) u125 125),(R u92 (R u82 Z1328 82) 92),(R u92 (R u82 Z1328 82) 92)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u98 Z1736 98),Z3543,(R (R Z348 u79 79) u103 103)⟩,⟨(R u15 Z735 15),(R Z2195 u47 47),Z3886,(R u15 Z735 15)⟩,⟨Z1129,(R (R u115 Z2644 115) u123 123),Z1129,Z1129⟩,⟨(R u124 (R u92 Z1427 92) 124),(R (R Z3042 u51 51) u60 60),(R u124 (R u92 Z1427 92) 124),(R u124 (R u92 Z1427 92) 124)⟩⟩,⟨⟨Z455,(R u98 Z1839 98),Z3633,Z455⟩,⟨Z922,(R u124 Z2259 124),(R (R Z3952 u48 48) u112 112),Z922⟩,⟨(R u56 Z1191 56),(R Z2747 u125 125),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z1469 u31 31),Z3198,(R Z1469 u31 31),(R Z1469 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1513,Z3318,(R u65 Z118 65)⟩,⟨Z618,Z2011,Z3794,Z618⟩,⟨(R u92 (R u82 Z1011 82) 92),(R Z2326 u125 125),Z4078,(R u92 (R u82 Z1011 82) 92)⟩,⟨Z1274,(R u56 (R Z2884 u55 55) 56),Z1274,Z1274⟩⟩,⟨⟨Z288,Z1547,Z3462,Z288⟩,⟨(R Z666 u79 79),(R Z2114 u97 97),Z3861,(R Z666 u79 79)⟩,⟨(R Z1074 u81 81),(R u127 Z2420 127),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1356,Z2972,Z1356,Z1356⟩⟩,⟨⟨Z401,(R (R Z1770 u33 33) u51 51),Z3578,Z401⟩,⟨Z814,Z2209,Z3915,Z814⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R Z2671 u50 50) u51 51) u60 60),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u92 Z1432 92),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R u92 Z1432 92),(R u92 Z1432 92)⟩⟩,⟨⟨(R u15 Z513 15),Z1886,Z3686,(R u15 Z513 15)⟩,⟨Z949,Z2276,Z4034,Z949⟩,⟨(R u56 Z1202 56),(R Z2752 u125 125),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1478,Z3223,Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1529,Z3328,(R u65 Z128 65)⟩,⟨(R u15 Z630 15),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3806,(R u15 Z630 15)⟩,⟨Z1038,Z2339,(R (R Z4124 u48 48) u112 112),Z1038⟩,⟨(R Z1283 u81 81),Z2935,(R Z1283 u81 81),(R Z1283 u81 81)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1628 u28 28) u31 31),Z3467,(R u15 Z308 15)⟩,⟨Z707,(R u98 Z2148 98),Z3874,Z707⟩,⟨(R u82 Z1108 82),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1364 u28 28) u31 31),(R u124 Z2995 124),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩⟩,⟨⟨(R u65 Z437 65),(R u115 Z1792 115),Z3595,(R u65 Z437 65)⟩,⟨(R (R Z826 u79 79) u112 112),(R Z2220 u123 123),Z3929,(R (R Z826 u79 79) u112 112)⟩,⟨(R Z1177 u95 95),(R Z2721 u55 55),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u124 (R u92 Z1439 92) 124),(R u63 Z3128 63),(R u124 (R u92 Z1439 92) 124),(R u124 (R u92 Z1439 92) 124)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z1904 u97 97) u103 103),Z3722,(R u15 Z531 15)⟩,⟨(R u115 Z961 115),(R Z2302 u47 47),(R (R Z4041 u48 48) u112 112),(R u115 Z961 115)⟩,⟨Z1216,Z2788,Z1216,Z1216⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3227 u125 125) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1501,(R u63 (R (R (R Z3247 u31 31) u47 47) u55 55) 63),(R u65 Z25 65)⟩,⟨Z554,(R u98 Z1942 98),Z3739,Z554⟩,⟨(R u18 Z974 18),Z2309,(R (R Z4056 u48 48) u112 112),(R u18 Z974 18)⟩,⟨Z1247,(R u127 (R u115 Z2843 115) 127),Z1247,Z1247⟩⟩,⟨⟨(R u1 Z205 1),Z1535,Z3341,(R u1 Z205 1)⟩,⟨Z643,Z2093,Z3832,Z643⟩,⟨Z1058,Z2365,(R (R Z4140 u48 48) u112 112),Z1058⟩,⟨(R u82 Z1322 82),Z2958,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1656 u95 95) u128 128),Z3538,(R u39 (R u15 Z320 15) 39)⟩,⟨Z721,(R u98 Z2163 98),Z3883,Z721⟩,⟨(R u82 Z1120 82),(R u115 Z2624 115),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u92 Z1375 92),(R u63 Z3030 63),(R u92 Z1375 92),(R u92 Z1375 92)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1827 98),Z3618,(R u65 Z449 65)⟩,⟨(R u82 Z910 82),Z2253,Z3945,(R u82 Z910 82)⟩,⟨(R u56 Z1186 56),Z2730,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z1456,(R u63 Z3139 63),Z1456,Z1456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1507,(R u63 Z3268 63),(R u1 Z89 1)⟩,⟨(R (R Z588 u16 16) u28 28),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3767,(R (R Z588 u16 16) u28 28)⟩,⟨(R u82 Z1000 82),Z2317,Z4069,(R u82 Z1000 82)⟩,⟨Z1267,(R u56 (R Z2880 u55 55) 56),Z1267,Z1267⟩⟩,⟨⟨(R u65 Z237 65),Z1540,Z3439,(R u65 Z237 65)⟩,⟨Z654,Z2106,Z3849,Z654⟩,⟨Z1065,(R Z2377 u112 112),Z1065,Z1065⟩,⟨(R u92 (R u82 Z1329 82) 92),(R (R Z2964 u123 123) u125 125),(R u92 (R u82 Z1329 82) 92),(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u98 Z1739 98),Z3572,(R (R Z352 u79 79) u103 103)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2197,Z3908,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1135,(R (R u115 Z2645 115) u123 123),Z1135,Z1135⟩,⟨(R u92 Z1428 92),(R u124 Z3111 124),(R u92 Z1428 92),(R u92 Z1428 92)⟩⟩,⟨⟨Z472,Z1852,Z3641,Z472⟩,⟨Z934,(R u124 Z2265 124),Z3956,Z934⟩,⟨(R u56 Z1192 56),(R Z2748 u125 125),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R Z1470 u31 31),Z3199,(R Z1470 u31 31),(R Z1470 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1515,Z3319,(R u65 Z125 65)⟩,⟨(R u15 Z621 15),(R u56 (R u39 Z2014 39) 56),Z3800,(R u15 Z621 15)⟩,⟨Z1023,(R Z2327 u125 125),(R (R Z4115 u48 48) u112 112),Z1023⟩,⟨Z1277,Z2912,Z1277,Z1277⟩⟩,⟨⟨Z293,Z1548,Z3463,Z293⟩,⟨(R Z670 u79 79),(R Z2115 u97 97),Z3866,(R Z670 u79 79)⟩,⟨(R u18 Z1087 18),(R (R (R Z2430 u79 79) u103 103) u112 112),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1361,(R (R Z2991 u50 50) u60 60),Z1361,Z1361⟩⟩,⟨⟨Z402,(R u115 Z1780 115),Z3579,Z402⟩,⟨Z815,Z2214,Z3923,Z815⟩,⟨Z1159,(R u124 (R u115 Z2681 115) 124),Z1159,Z1159⟩,⟨(R u124 (R u92 Z1433 92) 124),(R u63 Z3125 63),(R u124 (R u92 Z1433 92) 124),(R u124 (R u92 Z1433 92) 124)⟩⟩,⟨⟨(R u15 Z518 15),Z1898,Z3688,(R u15 Z518 15)⟩,⟨(R u115 Z950 115),(R Z2297 u47 47),Z4035,(R u115 Z950 115)⟩,⟨Z1210,Z2753,Z1210,Z1210⟩,⟨Z1479,(R (R Z3224 u125 125) u128 128),Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1530,Z3333,(R u65 Z129 65)⟩,⟨(R u15 Z631 15),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3808,(R u15 Z631 15)⟩,⟨Z1051,Z2361,Z4128,Z1051⟩,⟨(R Z1285 u81 81),Z2938,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R (R Z1629 u16 16) u28 28) u31 31),Z3488,(R u39 (R u15 Z309 15) 39)⟩,⟨Z712,(R u98 Z2151 98),Z3875,Z712⟩,⟨(R u82 Z1109 82),(R u115 Z2525 115),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1366 u28 28) u31 31),Z2997,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1794 u97 97) u103 103),Z3596,(R u65 Z440 65)⟩,⟨(R (R Z827 u79 79) u112 112),(R Z2221 u123 123),Z3930,(R (R Z827 u79 79) u112 112)⟩,⟨(R Z1179 u95 95),(R Z2722 u55 55),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u124 (R u92 Z1440 92) 124),(R u63 Z3135 63),(R u124 (R u92 Z1440 92) 124),(R u124 (R u92 Z1440 92) 124)⟩⟩,⟨⟨Z536,Z1905,Z3724,Z536⟩,⟨(R u115 Z962 115),Z2303,Z4045,(R u115 Z962 115)⟩,⟨Z1222,Z2789,Z1222,Z1222⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3229 u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1502,(R u127 Z3260 127),(R u65 Z28 65)⟩,⟨Z558,(R u98 Z1948 98),Z3741,Z558⟩,⟨(R u18 Z982 18),Z2311,Z4060,(R u18 Z982 18)⟩,⟨Z1248,(R u127 Z2847 127),Z1248,Z1248⟩⟩,⟨⟨(R u65 Z231 65),Z1536,Z3424,(R u65 Z231 65)⟩,⟨Z650,Z2096,Z3835,Z650⟩,⟨Z1059,Z2374,Z4161,Z1059⟩,⟨(R u82 Z1323 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z329,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3540,Z329⟩,⟨Z722,Z2170,Z3884,Z722⟩,⟨(R u82 Z1121 82),(R (R u115 Z2641 115) u123 123),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3031 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1828 98),Z3619,(R u65 Z450 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u124 Z2257 124),Z3946,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u56 Z1189 56),Z2732,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z1457,(R u63 Z3140 63),Z1457,Z1457⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1509,(R u63 (R u56 Z3273 56) 63),(R u1 Z102 1)⟩,⟨(R (R Z590 u16 16) u28 28),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3773,(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R Z2323 u125 125),(R (R Z4070 u48 48) u112 112),(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1268,(R u56 (R Z2881 u55 55) 56),Z1268,Z1268⟩⟩,⟨⟨(R u65 Z238 65),Z1541,Z3445,(R u65 Z238 65)⟩,⟨Z663,Z2109,Z3852,Z663⟩,⟨(R Z1070 u81 81),(R Z2378 u112 112),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u82 Z1332 82),Z2965,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z353,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3574,Z353⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z2201,(R (R Z3909 u48 48) u112 112),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R u115 Z2646 115) u123 123),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u124 (R u92 Z1429 92) 124),(R u124 (R u92 Z3112 92) 124),(R u124 (R u92 Z1429 92) 124),(R u124 (R u92 Z1429 92) 124)⟩⟩,⟨⟨(R Z510 u66 66),(R u39 Z1866 39),Z3644,(R Z510 u66 66)⟩,⟨(R (R Z940 u17 17) u51 51),(R u124 Z2269 124),Z3960,(R (R Z940 u17 17) u51 51)⟩,⟨(R u56 Z1197 56),(R Z2750 u125 125),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z1471 u31 31),Z3200,(R Z1471 u31 31),(R Z1471 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1516,Z3321,(R u65 Z126 65)⟩,⟨(R u15 Z622 15),(R u56 (R u39 Z2017 39) 56),Z3801,(R u15 Z622 15)⟩,⟨Z1025,(R Z2328 u125 125),Z4119,Z1025⟩,⟨Z1280,Z2931,Z1280,Z1280⟩⟩,⟨⟨(R Z295 u66 66),Z1552,Z3464,(R Z295 u66 66)⟩,⟨Z677,(R u34 Z2125 34),Z3868,Z677⟩,⟨(R u82 Z1103 82),Z2488,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1362 u28 28) u31 31),(R u124 Z2992 124),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩⟩,⟨⟨Z405,Z1781,Z3589,Z405⟩,⟨Z817,(R Z2217 u123 123),Z3924,Z817⟩,⟨Z1167,(R u124 (R u115 Z2682 115) 124),Z1167,Z1167⟩,⟨(R u124 (R u92 Z1436 92) 124),(R u63 Z3126 63),(R u124 (R u92 Z1436 92) 124),(R u124 (R u92 Z1436 92) 124)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z1900 u97 97) u103 103),Z3716,(R u15 Z519 15)⟩,⟨(R u115 Z952 115),(R Z2299 u47 47),Z4039,(R u115 Z952 115)⟩,⟨Z1211,(R u56 Z2755 56),Z1211,Z1211⟩,⟨Z1481,(R (R Z3225 u125 125) u128 128),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1532,Z3335,(R u65 Z130 65)⟩,⟨(R u15 Z632 15),Z2064,Z3809,(R u15 Z632 15)⟩,⟨Z1052,Z2362,Z4132,Z1052⟩,⟨(R u18 Z1305 18),Z2946,(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1630 u16 16) u31 31),Z3496,(R u39 Z310 39)⟩,⟨Z716,(R u98 Z2154 98),Z3880,Z716⟩,⟨(R u82 Z1113 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1367 u31 31),Z2998,(R Z1367 u31 31),(R Z1367 u31 31)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1800 34),Z3614,(R u65 Z443 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2222 u123 123),(R (R Z3931 u48 48) u112 112),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1180 u95 95),(R Z2724 u55 55),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u92 Z1441 92),(R u63 Z3136 63),(R u92 Z1441 92),(R u92 Z1441 92)⟩⟩,⟨⟨Z541,(R u98 Z1932 98),Z3733,Z541⟩,⟨(R u115 Z963 115),Z2304,Z4049,(R u115 Z963 115)⟩,⟨(R Z1230 u120 120),Z2799,(R Z1230 u120 120),(R Z1230 u120 120)⟩,⟨(R Z1498 u125 125),(R u63 Z3232 63),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
