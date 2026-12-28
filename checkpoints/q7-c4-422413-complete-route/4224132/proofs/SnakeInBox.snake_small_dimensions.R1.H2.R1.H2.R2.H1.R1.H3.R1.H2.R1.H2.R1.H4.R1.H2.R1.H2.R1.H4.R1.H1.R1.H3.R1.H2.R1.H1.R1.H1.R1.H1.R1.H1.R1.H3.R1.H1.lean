import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2570233 : Store4 := (node (node (node (node (node (lf 90119) (lf 7315267629) (lf 1712209) (lf 3260675)) (node (lf 96216999387275) (lf 102816619602099) (lf 136903762026649) (lf 3342661)) (node (lf 6789122479188201341064) (lf 1531963) (lf 1117024664621220008) (lf 3473791)) (node (lf 106113677893785) (lf 11806492703664571285536) (lf 139104664576181) (lf 1966192))) (node (node (lf 11208417415) (lf 1360113478899417126) (lf 63228026216531) (lf 3490079)) (node (lf 7674638256168252850312) (lf 12685058227) (lf 120410617757850) (lf 3539287)) (node (lf 6107389979) (lf 102816351084699) (lf 16980484301) (lf 1245208)) (node (lf 56628003266567) (lf 1630279) (lf 1117025763931635894) (lf 56628003266567))) (node (node (lf 5033385995) (lf 35737416622097) (lf 6241820755) (lf 3457327)) (node (lf 86321931657363) (lf 1396146124410372118) (lf 1859683) (lf 3506535)) (node (lf 86322065875085) (lf 68723839311925) (lf 132506990543024) (lf 117659958689846)) (node (lf 3825541159) (lf 15638143177) (lf 8389615675) (lf 3825541159))) (node (node (lf 112711552966797) (lf 132504104607917) (lf 48934106488855) (lf 3506491)) (node (lf 47832446984199) (lf 66524816023577) (lf 1044962122311188646) (lf 3277173)) (node (lf 2214813711) (lf 139101174472885) (lf 134706483716275) (lf 119859653066816)) (node (lf 32438747488267) (lf 7315529805) (lf 139104597409980) (lf 32438747488267)))) (node (node (node (lf 1204363) (lf 15906218155) (lf 62127843418129) (lf 3350935)) (node (lf 95667176464518) (lf 133603213631667) (lf 51133398278219) (lf 3408207)) (node (lf 7969822190145161576584) (lf 33539064422427) (lf 15839543466) (lf 100065222246416)) (node (lf 434221) (lf 106115288670369) (lf 1135043461982863540) (lf 131956831289446))) (node (node (lf 84122371432583) (lf 96218744414351) (lf 12470404365078758055954) (lf 3227941)) (node (lf 3422740499) (lf 12416622741) (lf 68725718556701) (lf 3490139)) (node (lf 102814874558603) (lf 846779546229620890) (lf 1135039063399170220) (lf 136349643374616)) (node (lf 100617059377319) (lf 5839052807) (lf 13872528070710125199416) (lf 100617059377319))) (node (node (lf 13624254603) (lf 62126769446953) (lf 14564368595) (lf 3162419)) (node (lf 954848893111279762) (lf 1515577) (lf 16242229475) (lf 3178861)) (node (lf 121506572230797) (lf 95509714816837451367415836) (lf 64329148555347) (lf 131953610063926)) (node (lf 11879653543) (lf 1663051) (lf 2072701) (lf 11879653543))) (node (node (lf 1171471) (lf 132503030800529) (lf 1540278906820018198) (lf 3350935)) (node (lf 118207768879239) (lf 106115288719529) (lf 66528037642313) (lf 3408249)) (node (lf 157232310468622) (lf 139100905971869) (lf 133605898215603) (lf 136352327729216)) (node (lf 11745468587) (lf 15906480331) (lf 1056891) (lf 11745468587)))) (node (node (node (lf 2617368583) (lf 12684992653) (lf 131955422757064) (lf 3547567)) (node (lf 88520417992845) (lf 1482805) (lf 12765696388194831515674) (lf 3539279)) (node (lf 1946378251) (lf 67623924949019) (lf 1941613) (lf 1179664)) (node (lf 1482925) (lf 106115489988768) (lf 2040023) (lf 133057014022256))) (node (node (lf 92919001391241) (lf 96768768655502) (lf 120410819158163) (lf 3162407)) (node (lf 12013707411) (lf 16443154581) (lf 121510733455517) (lf 3514795)) (node (lf 120409073868939) (lf 35738222026797) (lf 13577380161132188794928) (lf 119857237147676)) (node (lf 127005875364007) (lf 126457260597382) (lf 16712114393) (lf 127005875364007))) (node (node (lf 11476885643) (lf 132503030849709) (lf 14832836821) (lf 3408183)) (node (lf 5838675991) (lf 35737953558553) (lf 56631493189671) (lf 3457393)) (node (lf 121508719730837) (lf 106115557187741) (lf 63228563054643) (lf 119859250413626)) (node (lf 12416589993) (lf 14698520779) (lf 114852675792889672658419772) (lf 12416589993))) (node (node (lf 3154255887) (lf 1466419) (lf 1777753) (lf 3473729)) (node (lf 963870386017198214) (lf 136902151184565) (lf 136905372803303) (lf 3219847)) (node (lf 2214830105) (lf 9298010295745849426076) (lf 66528306159701) (lf 126458199326806)) (node (lf 12550791339) (lf 14027432077) (lf 8658067521) (lf 12550791339)))) (node (node (node (lf 13355786375) (lf 1433647) (lf 1728595) (lf 3359007)) (node (lf 6493974569610265067656) (lf 7852204085) (lf 120960977617098) (lf 3359063)) (node (lf 3959644179) (lf 11585104750433446215706) (lf 1639378441399271468) (lf 100065759117336)) (node (lf 56628003282983) (lf 1679561) (lf 1990839) (lf 138554706460786))) (node (node (lf 1812062219) (lf 26941189365777) (lf 981902380739747986) (lf 3309867)) (node (lf 14161240211) (lf 31339772796951) (lf 139103053717661) (lf 3309923)) (node (lf 1286173) (lf 68723570860085) (lf 132507057660081) (lf 136349911810076)) (node (lf 1035927981128999046) (lf 13490512009) (lf 136905641238713) (lf 1035927981128999046))) (node (node (lf 86321394720907) (lf 106114751783057) (lf 9003002018649834406036) (lf 3522871)) (node (lf 47832446984211) (lf 66524279136281) (lf 1612345298024710182) (lf 3424627)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 13651140116928103333938) (lf 133053390143546)) (node (lf 15637749897) (lf 5436448843) (lf 139104664527037) (lf 15637749897))) (node (node (lf 3154239495) (lf 63225878470707) (lf 12691760790363645214744) (lf 3178821)) (node (lf 48932092846103) (lf 136902151184537) (lf 136905372803241) (lf 3359103)) (node (lf 4362346521) (lf 35738222010401) (lf 13724936101522781667380) (lf 131956025983066)) (node (lf 3288703019) (lf 183623811153990) (lf 3162371) (lf 3288703019))))) (node (node (node (node (lf 141838208024582) (lf 7315365933) (lf 7583965261) (lf 3285391)) (node (lf 96216999387271) (lf 102816485367955) (lf 136903761928345) (lf 3244363)) (node (lf 7969714099905612644488) (lf 33539064487979) (lf 15906660523) (lf 3506559)) (node (lf 106113677893777) (lf 11806492703664302850080) (lf 139104933028053) (lf 1982578))) (node (node (lf 13355901063) (lf 1360113478899417102) (lf 50033618214931) (lf 3522847)) (node (lf 7674638256168252833928) (lf 12148170901) (lf 1810525) (lf 3211609)) (node (lf 85232590957988797898440714) (lf 103366643826858) (lf 16980484269) (lf 126454038577176)) (node (lf 56628540137479) (lf 5839069255) (lf 2039929) (lf 56628540137479))) (node (node (lf 5033517067) (lf 62126769446959) (lf 7852433491) (lf 3506479)) (node (lf 117108257235091) (lf 12416639155) (lf 23757373539) (lf 3539303)) (node (lf 103914386186389) (lf 35738221912093) (lf 132506722107568) (lf 119858981978166)) (node (lf 3825606697) (lf 14564270217) (lf 8255332443) (lf 3825606697))) (node (node (lf 918820095555379338) (lf 132503030833297) (lf 1540279456911474758) (lf 3522875)) (node (lf 84023517546404981246148614) (lf 94298575369917379513745432) (lf 1908841) (lf 3342709)) (node (lf 2214780943) (lf 106115557073053) (lf 134706483585203) (lf 1572928)) (node (lf 1342097980676988938) (lf 7315628109) (lf 139104597278908) (lf 1342097980676988938)))) (node (node (node (lf 9799024774) (lf 12685025453) (lf 12396716465226405969936) (lf 3449251)) (node (lf 95667109314694) (lf 133603213598867) (lf 12765696388745191374922) (lf 3440975)) (node (lf 7969822190145161560200) (lf 67624059232283) (lf 15839346858) (lf 102264245534736)) (node (lf 160532187676712) (lf 869298094524989600) (lf 1117027414004367540) (lf 133056342933606))) (node (node (lf 110510650499207) (lf 792729753094504590) (lf 12470512453668838203410) (lf 3260709)) (node (lf 5570256915) (lf 16443187381) (lf 68725718491165) (lf 3539291)) (node (lf 120407060603019) (lf 102816283967642) (lf 1974385) (lf 100066027552796)) (node (lf 96218610196615) (lf 118210990497927) (lf 13872528070710125068344) (lf 96218610196615))) (node (node (lf 10403045515) (lf 91882494649641645356941328) (lf 14832804051) (lf 3277107)) (node (lf 954862087519248530) (lf 35737953558581) (lf 1892455) (lf 3244397)) (node (lf 121506840682637) (lf 95509714830349899516968988) (lf 64329148555315) (lf 136351656640566)) (node (lf 12416524455) (lf 6107537483) (lf 68727329366109) (lf 12416524455))) (node (node (lf 1140973579) (lf 132504104607889) (lf 14564384919) (lf 3375425)) (node (lf 118209782161559) (lf 106115288719513) (lf 66528037642281) (lf 3424633)) (node (lf 157232310435854) (lf 139100905906333) (lf 1099011914909499570) (lf 138551351017536)) (node (lf 102815948431499) (lf 13758980237) (lf 25636634746) (lf 102815948431499)))) (node (node (node (lf 2617434119) (lf 15906349229) (lf 114912656949392) (lf 3383707)) (node (lf 97317584773263) (lf 3825639475) (lf 121510733439131) (lf 3211601)) (node (lf 3959660571) (lf 67623924883483) (lf 68727060930637) (lf 126453501706256)) (node (lf 12081004712) (lf 106115221553312) (lf 2039991) (lf 136355548954736))) (node (node (lf 110511187435657) (lf 96218677297294) (lf 133605361377491) (lf 3211559)) (node (lf 10403111059) (lf 9002857885867424759956) (lf 139103053766861) (lf 3162467)) (node (lf 837755303000948874) (lf 35738222026781) (lf 13577380161131920359472) (lf 1277980)) (node (lf 127005338427527) (lf 7047094345) (lf 16712016089) (lf 127005338427527))) (node (node (lf 13624369291) (lf 106114751783081) (lf 16443449557) (lf 3424567)) (node (lf 47832447000599) (lf 66524816023607) (lf 1612345848116297798) (lf 3482023)) (node (lf 121508719730829) (lf 139101174472891) (lf 13651140117479000129618) (lf 1523770)) (node (lf 11879653513) (lf 13758980235) (lf 114852675792889672658288700) (lf 11879653513))) (node (node (lf 3154239499) (lf 32439284441139) (lf 66526426882133) (lf 3506497)) (node (lf 963870385950048390) (lf 136901614280857) (lf 132506789404873) (lf 3375485)) (node (lf 2214830097) (lf 9298023808193998979228) (lf 66528306159669) (lf 131955757547606)) (node (lf 11745452171) (lf 15906611405) (lf 8658034801) (lf 11745452171)))) (node (node (node (lf 10134610055) (lf 26941189349415) (lf 50033618231379) (lf 3408159)) (node (lf 7674566190327676371080) (lf 7852236853) (lf 990912328639266970) (lf 3424599)) (node (lf 6107127827) (lf 11585104749883086422042) (lf 16980517101) (lf 102264782405656)) (node (lf 56628540153895) (lf 1745097) (lf 1892567) (lf 138555109113976))) (node (node (lf 2885804043) (lf 62125695688749) (lf 1089988771796639890) (lf 3359023)) (node (lf 14161436819) (lf 1396146674501828646) (lf 139103053652125) (lf 3342691)) (node (lf 33537319477275) (lf 33539064438813) (lf 132506990739664) (lf 1425454)) (node (lf 1035927981531652230) (lf 14564335817) (lf 1121530463204868280) (lf 1035927981531652230))) (node (node (lf 95118293049483) (lf 132504104607919) (lf 1761367) (lf 3211577)) (node (lf 3691175943) (lf 66524816023605) (lf 15638257891) (lf 3473779)) (node (lf 8117414157133615939724) (lf 139100906021037) (lf 16443662563) (lf 136351925076026)) (node (lf 8560118009301034123400) (lf 6241755211) (lf 139104664395965) (lf 8560118009301034123400))) (node (node (lf 122887) (lf 63225610002451) (lf 119311441764505) (lf 3195205)) (node (lf 84122774184073) (lf 136901614182553) (lf 132506789159081) (lf 3383707)) (node (lf 4362346513) (lf 35737953509409) (lf 13724936103172250435636) (lf 136354072559706)) (node (lf 4094009387) (lf 183623811153934) (lf 3187075) (lf 4094009387))))) (node (node (node (node (lf 1138823) (lf 11879686315) (lf 7583965257) (lf 3293443)) (node (lf 79174434898054) (lf 133603213615283) (lf 1117012018962530504) (lf 3342667)) (node (lf 7969822190145161576596) (lf 33539064487963) (lf 15906463915) (lf 3539327)) (node (lf 106113677861009) (lf 106115557171361) (lf 139104933028021) (lf 2031736))) (node (node (lf 13356032135) (lf 1360113478899384334) (lf 63227757748243) (lf 3178789)) (node (lf 1204243) (lf 16443154611) (lf 68725718605909) (lf 3391835)) (node (lf 102814874558611) (lf 103366643826842) (lf 139104396091597) (lf 131951596797976)) (node (lf 10847144907794660253702) (lf 56630687899719) (lf 66528305946681) (lf 10847144907794660253702))) (node (node (lf 10403029131) (lf 62125695688721) (lf 6241853525) (lf 3522863)) (node (lf 99516339658901) (lf 100617327796375) (lf 23757471843) (lf 3211625)) (node (lf 121506572230805) (lf 68723839311917) (lf 1990771) (lf 1490998)) (node (lf 7046832169) (lf 15638012041) (lf 8255332411) (lf 7046832169))) (node (node (lf 918828891648401546) (lf 106114751733905) (lf 1540279456911474710) (lf 3277117)) (node (lf 118207768879251) (lf 106115288719541) (lf 66528037642343) (lf 3252619)) (node (lf 1812127759) (lf 139101174472877) (lf 16309313747) (lf 126456722931776)) (node (lf 1342104577746755594) (lf 14027432139) (lf 139104060407996) (lf 1342104577746755594)))) (node (node (node (lf 1105927) (lf 11879686285) (lf 132505178579089) (lf 3482023)) (node (lf 1187857) (lf 1089971177462849682) (lf 12765696388745191374874) (lf 3457359)) (node (lf 1269787) (lf 32439015923739) (lf 129757540335786) (lf 105562780467216)) (node (lf 1417385) (lf 106115490054320) (lf 2040051) (lf 136354877866086))) (node (node (lf 92919001325703) (lf 96768768688294) (lf 120410953392339) (lf 3309861)) (node (lf 5570453523) (lf 12685058197) (lf 12839352759550854397980) (lf 3244381)) (node (lf 120409073885339) (lf 1548349) (lf 13577380161132188991568) (lf 102265050841116)) (node (lf 127005338443943) (lf 127007083520135) (lf 13872528070709319761976) (lf 127005338443943))) (node (node (lf 11476787339) (lf 106114751783085) (lf 16443416787) (lf 3424565)) (node (lf 1237015) (lf 66524279136309) (lf 57731273482279) (lf 3285391)) (node (lf 121508719763613) (lf 106115557187765) (lf 64329148424243) (lf 138550679928886)) (node (lf 11342766217) (lf 6107521035) (lf 68727329235005) (lf 11342766217))) (node (node (lf 3154255887) (lf 8855234388183685070992) (lf 118211661586583) (lf 3408193)) (node (lf 819738705199775878) (lf 101717107875993) (lf 13282160193960348811304) (lf 3449251)) (node (lf 157231907782670) (lf 7084401006900703232156) (lf 2007157) (lf 119861129461846)) (node (lf 12550774955) (lf 14832771277) (lf 8658067577) (lf 12550774955)))) (node (node (node (lf 9597689991) (lf 15906218125) (lf 131955422757008) (lf 3211543)) (node (lf 114909770817679) (lf 4094074931) (lf 121510733373595) (lf 3293523)) (node (lf 6107144219) (lf 11585104750433446281258) (lf 68727060930605) (lf 131951059927056)) (node (lf 1368103) (lf 696397) (lf 1990887) (lf 138554572243056))) (node (node (lf 110512261243017) (lf 1450033) (lf 120410953375891) (lf 3162411)) (node (lf 12013723795) (lf 1499191) (lf 121510733389981) (lf 3228003)) (node (lf 981870491076804746) (lf 68723839311931) (lf 132507057856721) (lf 126454307012636)) (node (lf 1035927981531660455) (lf 7047159881) (lf 16712016057) (lf 1035927981531660455))) (node (node (lf 13624500363) (lf 97318524493969) (lf 16443482325) (lf 3473719)) (node (lf 3691175955) (lf 31339772715033) (lf 1612345848116297766) (lf 3539313)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 13651140117479000129586) (lf 126456320278586)) (node (lf 15637815465) (lf 14698504331) (lf 114852675792889672121417788) (lf 15637815465))) (node (node (lf 122891) (lf 63225610018867) (lf 66526426882121) (lf 3522881)) (node (lf 1253401) (lf 106115288604825) (lf 132506789404841) (lf 3391869)) (node (lf 4362346525) (lf 1581121) (lf 68727597867093) (lf 1785946)) (node (lf 12550758539) (lf 15906480269) (lf 8658034753) (lf 12550758539)))) (node (node (node (lf 11208351879) (lf 26941189316623) (lf 63227757764691) (lf 3440927)) (node (lf 7674638247921714299016) (lf 93091568025198314593337364) (lf 120960977617050) (lf 3473751)) (node (lf 3959644171) (lf 103916399648939) (lf 16175177933) (lf 117657945423896)) (node (lf 30239724199943) (lf 1745101) (lf 1892535) (lf 30239724199943))) (node (node (lf 5033287691) (lf 35737416622121) (lf 1089990970819895442) (lf 3408175)) (node (lf 7748434236364146507923) (lf 1396146674501828630) (lf 1135028616763703500) (lf 3424615)) (node (lf 51129505521691) (lf 68723570860077) (lf 132506990739632) (lf 102266795671606)) (node (lf 1384489) (lf 15638077641) (lf 8389615731) (lf 1384489))) (node (node (lf 95118293082253) (lf 132503030849681) (lf 48934106587207) (lf 3359035)) (node (lf 5838659591) (lf 66524279119897) (lf 15638257863) (lf 3506547)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 16443662547) (lf 138550948364346)) (node (lf 1400875) (lf 7315497035) (lf 139104127525053) (lf 1400875))) (node (node (lf 3154239495) (lf 11289668611578937106450) (lf 119311441666201) (lf 3227973)) (node (lf 101715094462613) (lf 9150449853405433594024) (lf 1117024664621465800) (lf 3408255)) (node (lf 35736342700049) (lf 11806492703664571351088) (lf 139104933028083) (lf 138553095848026)) (node (lf 7315234859) (lf 183623811121166) (lf 3195139) (lf 7315234859))))) (node (node (node (node (lf 1204359) (lf 12684992683) (lf 7583965201) (lf 3326211)) (node (lf 95667176464522) (lf 102816619585683) (lf 1794139) (lf 3359055)) (node (lf 7969822186296669536392) (lf 67624059232307) (lf 15839543498) (lf 85771570872336)) (node (lf 88521156264080) (lf 106115557105825) (lf 139104664330421) (lf 2064508))) (node (node (lf 7305658333200028598407) (lf 1360112928808026126) (lf 63228026183699) (lf 3195173)) (node (lf 1812127763) (lf 12685090997) (lf 68725718605901) (lf 3440987)) (node (lf 120407060603027) (lf 103366643761306) (lf 139104396091565) (lf 133051108442136)) (node (lf 10847144912192706764806) (lf 6912925767) (lf 13872528070710125199448) (lf 10847144912192706764806))) (node (node (lf 11476770955) (lf 62126769446957) (lf 7852466261) (lf 3244337)) (node (lf 117108525703317) (lf 828762948696850582) (lf 16309346531) (lf 3342697)) (node (lf 103914386186381) (lf 68723570810909) (lf 67627817787443) (lf 126456051843126)) (node (lf 7046897705) (lf 8560262142083443769480) (lf 8255135803) (lf 7046897705))) (node (node (lf 918828892453707914) (lf 132504104607913) (lf 1540279456911376406) (lf 3309885)) (node (lf 100615582834823) (lf 101717107974297) (lf 66527500755017) (lf 3375481)) (node (lf 157232310468630) (lf 139101174472861) (lf 16309313715) (lf 131954281152576)) (node (lf 102816082665643) (lf 14832738507) (lf 1139544861982818492) (lf 102816082665643)))) (node (node (node (lf 1543626759) (lf 15906250925) (lf 132505178546321) (lf 3514795)) (node (lf 44532435656719) (lf 1089973376486105234) (lf 12765696388745191309338) (lf 3490127)) (node (lf 1946378259) (lf 67623924949035) (lf 15168258218) (lf 119856431841296)) (node (lf 1482921) (lf 106115490054304) (lf 2040039) (lf 138553901154406))) (node (node (lf 110511187370119) (lf 96768768688270) (lf 118211795902611) (lf 3326245)) (node (lf 10403094675) (lf 16443220149) (lf 139103053766869) (lf 3318163)) (node (lf 120409073868947) (lf 35738222026805) (lf 13577380161132188991536) (lf 105563585773596)) (node (lf 100617059360903) (lf 126458200129735) (lf 16712114409) (lf 100617059360903))) (node (node (lf 13624270987) (lf 97318524526737) (lf 14295916693) (lf 3359031)) (node (lf 3691192343) (lf 35737953558569) (lf 57731273252903) (lf 3375473)) (node (lf 121506572181645) (lf 106115557187757) (lf 67627683307571) (lf 105565599039546)) (node (lf 15637749927) (lf 1486237360156401674) (lf 114852675792889672658419804) (lf 15637749927))) (node (node (lf 139279) (lf 8855301943827363070096) (lf 972895731106496662) (lf 3440961)) (node (lf 963870386017198226) (lf 106115288703129) (lf 13282196222757367775272) (lf 3187075)) (node (lf 1318945) (lf 9298023808194401697964) (lf 68727597867123) (lf 1753174)) (node (lf 102816082649227) (lf 15906513101) (lf 8658067569) (lf 102816082649227)))) (node (node (node (lf 11208302727) (lf 8707709976289488486540) (lf 131955422724240) (lf 3326235)) (node (lf 97317584773257) (lf 4094107701) (lf 120410684874907) (lf 3342675)) (node (lf 50031738724379) (lf 11585104750433446281242) (lf 1639371844329504812) (lf 136349106503696)) (node (lf 30239724216359) (lf 178126521466952) (lf 1990871) (lf 136355683172466))) (node (node (lf 900812294115631238) (lf 35737416622125) (lf 133605361344659) (lf 3244331)) (node (lf 12013756563) (lf 31339772796967) (lf 139103053766813) (lf 3260771)) (node (lf 981886983751221386) (lf 33539064504349) (lf 132507057856689) (lf 131951865233436)) (node (lf 1035923583082487942) (lf 14027399367) (lf 136905641238745) (lf 1035923583082487942))) (node (node (lf 7453250302387237781643) (lf 132503030849705) (lf 14832803989) (lf 3506487)) (node (lf 5838659603) (lf 66524279136297) (lf 1612345848116068390) (lf 3391859)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 13651140117478999998514) (lf 131953878499386)) (node (lf 15637881001) (lf 119860459298954) (lf 139104664527069) (lf 15637881001))) (node (node (lf 3154239499) (lf 32439284424723) (lf 66526426882073) (lf 3547567)) (node (lf 31338296188951) (lf 136902151184553) (lf 136905372803273) (lf 3416479)) (node (lf 2214797329) (lf 35738222010417) (lf 68727597867061) (lf 126458467762266)) (node (lf 837765199746654346) (lf 5033746447) (lf 8657969217) (lf 837765199746654346)))) (node (node (node (lf 13355835527) (lf 25841409253391) (lf 63228026200147) (lf 3473695)) (node (lf 7674638256168252850316) (lf 12416622771) (lf 120960977551514) (lf 3490135)) (node (lf 6107127819) (lf 103916399583387) (lf 16175177901) (lf 119856968712216)) (node (lf 56628540203047) (lf 14228750536) (lf 1761463) (lf 56628540203047))) (node (node (lf 2885902347) (lf 62125695688745) (lf 5973385299) (lf 3440943)) (node (lf 1220629) (lf 1396146674501730326) (lf 995415378645057692) (lf 3457383)) (node (lf 121506840682651) (lf 68723570860061) (lf 1085497268139327664) (lf 105565330604086)) (node (lf 3288670247) (lf 14027399305) (lf 8389615707) (lf 3288670247))) (node (node (lf 112710479126669) (lf 106114751766673) (lf 48934106587159) (lf 3391803)) (node (lf 5838921751) (lf 66524816023593) (lf 15504007335) (lf 3539315)) (node (lf 2214813719) (lf 106115557138589) (lf 16443662515) (lf 117660629778496)) (node (lf 32438747504683) (lf 6241787981) (lf 139104597410012) (lf 32438747504683))) (node (node (lf 385039) (lf 11289920815357093109778) (lf 136903762043033) (lf 3293509)) (node (lf 101715094462601) (lf 9150418326558640242840) (lf 1117020816129196200) (lf 3441023)) (node (lf 88521223381137) (lf 11806492703664571351072) (lf 139104664576213) (lf 1884262)) (node (lf 4094042157) (lf 183623408467982) (lf 3227907) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e7638882450e75 0x88a3cfc3bb073d 0x1bec30c47a180da 0x59c3d1c66b0c33) (w 0x18fe376863e8f4b 0x13943c247a78d7a 0x1bec33547a98efe 0x1eb609081668f57)) (q (w 0x19ca33ac6110ce9 0x19ce31083830c1e 0x19bc375c6ed0dd5 0x1ec61c185a90f5f) (w 0xe7a3d9c1210ea5 0x1bec31d47b588fa 0x1ee627285a68f6f 0x1eee3bb81210ea9))) (q (q (w 0x184e30986f90bd5 0x1be23dec6fb0dcd 0x1bec32e47bf8df6 0x1f0630686be8cbb) (w 0x17ac3dfc7bf0dcd 0x18ee3d5863a8f87 0x1e7a3dec7bd0c9d 0x1bec36747c587ca)) (q (w 0x188a3e4c6f90f8f 0x1b9436547cb8c22 0x8ca3e6c5190c52 0x67c11047cf83e2) (w 0x1f4e12183828fa3 0x1c123eac7030bd5 0x188e31185eb0c22 0x1f5e32086d30c3d)))) (q (q (q (w 0x1c423ecc12102d1 0xa2c00547db82f6 0x192637786488fbb 0x142a3efc2d30575) (w 0x5a23f0c22f009e 0x8242f047e38fae 0x197433547e5840e 0x1fa60c087628fcf)) (q (w 0x19f23f5c51b0a75 0x12b41cb86ad0dca 0x19f628d8506895b 0x1ab61c087a302d5) (w 0x1a323f6c2ef0325 0xff4380868d8da6 0x99c1c947ef8bd6 0x1a3e358868e8fe3))) (q (q (w 0x182c32947f38c86 0x1bd437b866c8c17 0x49c095800a8feb 0x1d442df875c8fef) (w 0x1fee37b865e8ff3 0x17c43c347fd8c36 0x494094800a8fff 0xe5c30486809003)) (q (w 0x1bfc2f548038c5e 0x179410783908dff 0xbd43f6480586ca 0x1ed623d87b48fdb) (w 0x1902403c1b10459 0x19c411288098c1a 0x193e37d864e8ce3 0x19aa405c7af0b55))))) (q (q (q (q (w 0x183c32b464f8c9e 0x203e31082bf101b 0x187434dc6ed0d35 0x1a62409c4671023) (w 0x182c30e46998df6 0x14cc30886d4902b 0x188440682c0902f 0x19043698700901b)) (q (w 0x1b4e11286418bd6 0xe4240cc6110c89 0x20761b2881b849a 0x1bd240fc4b3073d) (w 0x183c31048218dee 0x188616987848c1f 0x64a411c7450ec6 0x9340c9482584a6))) (q (q (w 0x20a62de85d2904f 0x18ac13f86030c95 0x180e33c839684ff 0xe42415c2f50325) (w 0x1824317482d86ca 0x94c41346098316 0xe3410283228c5f 0xd4c1924827869e)) (q (w 0x20c60288322905f 0x7c41164833864a 0x20de0f8850a906b 0x62a41cc25b0719) (w 0x1fec32847cd8f9a 0x20ee26385088ca3 0x1a1a41ec6710701 0x1bdc35246fb8df6)))) (q (q (q (w 0x20fe346861e8d4b 0x1e12420c5ed0f09 0x17d43c248438be6 0x18bc41648458ec6) (w 0x20b63c3873b0326 0xe4231fc63f0ca5 0x211e1b2865384c2 0x1be2424c81302d5)) (q (w 0x1be62f583810f56 0x5aa3d5c4e509ad 0x51406546738ce6 0x55a065c0af08ae) (w 0x4543ba4145896a 0x1f5c0b5484b8e66 0xef427f484d844a 0x8c2427c5410a7a))) (q (q (w 0x1cd2428c1a904a6 0x1c0a429c7550226 0x188c0b547038d62 0x210e421878090ab) (w 0x215e1a682810645 0xbfa368c60d0da1 0x1b6242cc18d0322 0x13404c46d98dda)) (q (w 0x10b42374047808e 0x1fd63fa837e90b7 0x21763a1819f0eed 0x16b242fc1d7078d) (w 0xa9c19248618dce 0x20843744863853e 0x89a374c5a90b9e 0x1bbc2fc463f8c7e)))))) (q (q (q (q (q (w 0x62c001862510cb 0x1b5e37b86d690cf 0xe02434c3c3006d 0xb1a435c2230c76) (w 0x17e4001486d84e2 0x15bc2ab45f98bf6 0xc5432882c08bf7 0x1ef42d6465184f2)) (q (w 0xb4c39447bd857e 0xdc41c6472985a2 0x21be0c6818f04ce 0x1362308c6110cc5) (w 0x183432a44d9833e 0x198e029850e8c1b 0xef4209487180a2 0x143a439c53d0a82))) (q (q (w 0x142243ac04d009e 0x1f1c34348778a36 0x1f1e2b685de8d0f 0x177a43cc1f1045d) (w 0x1634264487b8a36 0x1674264487d8b1e 0x12bc40f487f8b32 0x1282440c499103f)) (q (w 0xaf2441c12f086a 0x11ba442c37f0c9e 0x1f1a443c7b501ca 0x4bc24e47c78a22) (w 0x179415785de9113 0x81c105822e9117 0x183630686be911b 0x10ea35fc279062d)))) (q (q (q (w 0xba41c6488f889a 0x224e30883149123 0x179244ac4f30a75 0x138c269489788aa) (w 0x226e1a985e29133 0x1af244ec4330941 0x11441cf46bd8dda 0x9be0c8826e913f)) (q (w 0x14ec2a081d509fd 0x2286288850a89ff 0x197e32f86f70d11 0x183626b860d057d) (w 0xe42322c8170c89 0x19e2344c393054e 0x19e61cb800310ca 0x205e139827710cd))) (q (q (w 0x219602d836302a9 0xe441c781d105fd 0x2296144832a9147 0x62a453c34f064d) (w 0x114c2ef48039006 0x12cc1e8849e88a7 0x22162f488849153 0x119213fc27f0315)) (q (w 0x59a455c1671022 0x1efc2d548ad81a2 0x22be2b787bf8bd6 0x1322458c6a50df9) (w 0x19e2459c5970b36 0xc6245ac3cb079a 0x44c45688b78ffa 0xaf440a816a915b))))) (q (q (q (q (w 0x17d4405837e9173 0x22ee133853c9017 0x19e245ec181071d 0x150a45fc4230836) (w 0xabc19148c189c6 0x44c0b348c3854a 0xe7c21683d6918b 0x23262908506918f)) (q (w 0x5aa465c8150579 0x59a466c4651022 0x233e06f88139026 0xe4a468c05900ad) (w 0x1c0c34f48d384ca 0x188c3d647038bd6 0x1bf42f547ad8b8e 0x235e1a888bc91ab))) (q (q (w 0x17ac37a86f70df9 0xe5a2e7c5cf0deb 0x1ac434f46818d02 0x1bde30887048d3f) (w 0x196237ec5eb0636 0xaf438286598cee 0x196416046778bd6 0x1f0e3e187b891b3)) (q (w 0x17aa46dc0df02cd 0x139426947c98f92 0x237e1e4850e91bb 0x23860ee83c90a15) (w 0x1aa233fc67f072d 0x4c425046a98d62 0x1bde37b85ea8d63 0x177a471c0df0579)))) (q (q (q (w 0x1541eb48e5895e 0xc5a473c5090a0e 0xcb41c646f78dee 0x17ac458848c91d3) (w 0x23ae1a883249163 0x5a2476c4f10a75 0x17cc3dc48ef80de 0x181630280028f73)) (q (w 0xa303c6070005 0x17fc00145fd8bfa 0xe30080028bff 0x62a300c6250315) (w 0x18a40c546258c4e 0x18a6315818a8c4f 0xa720c5c62d0315 0x19ec1cb429d8c9a))) (q (q (w 0x18ae38285ea872f 0xa722f5c7010bd5 0x1bbc359429d8dda 0x18c637786308c5b) (w 0x17f231ac6ef0c69 0x1bc431245fd8de2 0xe5e37883968c4b 0x17fa326c6e50d69)) (q (w 0x1b9431345ff8dca 0x19ee36686b68c4f 0x18a2001c6cd0005 0x1abc34a46298d9a) (w 0x181635786048d2b 0x185a33fc6af0cfd 0x19a430346178cd2 0x19a60b888ac8c0f))))))) (q (q (q (q (q (q (w 0x19fe23a84730cfd 0x14bc2e883770b51 0x184c36888210dce 0xdfa357c5eb11aa) (w 0xfcc2a046b38666 0x1ade309866a8d6b 0x1b361ff883f02d1 0x5ac06e80d70c0d)) (q (w 0xd161a286088dcb 0x1bb61d483a30cf1 0x14c2377c3630721 0x181c35d46f18da2) (w 0x1ade35b83828e03 0x1792382c6070d2d 0xb2447448ad86a6 0x43420c849c91d3))) (q (q (w 0x1f54307816691e3 0x109e21388b491e7 0xe3a47ac67506fd 0x1a1c1fc48f78592) (w 0x144428348f98a5a 0x23f622685e291f7 0x2a47fc2090a51 0xe8c45a4901803a)) (q (w 0x239a481c3a90747 0x1b1427649058a36 0x144c40146258c4a 0xd3c1c845158a2a) (w 0xe9c3f746c584c2 0x200e2c185de8fdf 0x241e20c83c90931 0x1792484c51f0a79)))) (q (q (q (w 0xabc2c5490b855e 0x141a486c5df0bca 0x12ec1cf490f87ce 0x170c3ea49118972) (w 0x114e22884529227 0x1b2c28b4915921a 0x24661358390922f 0xe64473491b86ce)) (q (w 0x15041de853c923b 0x24861358542923f 0x169c2d682990af1 0xf7c1ed83f88af3) (w 0xae615c827c87b7 0x248e28e83d10a0d 0xe4a492c35f0325 0xf41e7492784d6))) (q (q (w 0x1b1a494c3fd07f2 0x15b443d492b8c12 0x24be24a8324925b 0xc92498c353064d) (w 0x14222b1c5e30ac6 0xa8414649338ab6 0x24de1958327126b 0x24e61dd83c10fd5)) (q (w 0xc9a44ec3d51139 0x10ea49dc1f50252 0x1be249ec49f0172 0x37445a493f866a) (w 0x118e1d384629283 0x145416f824906f9 0x17542e985770aea 0xd3c0f683268aeb))))) (q (q (q (q (w 0x100c289852c9287 0x251e2e28612928b 0x1fac47384f30991 0x12c41cf44f38a36) (w 0xfcc47f4949896a 0x78a47fc5070a1e 0x1faa4a5c6270c6e 0x35c234494d89ee)) (q (w 0x12041cf494f884a 0xbe41c944818906 0x11441f6879e8907 0x1e7e49e849888a3) (w 0x127249ec33506fd 0xd9c2f24951824e 0x23261e888c892a7 0x2556291835b0bc9))) (q (q (w 0x255e2c283570bc5 0xc8c19380b70519 0x1bfc36c855292b3 0x23ee1e488fa8aa7) (w 0x148c4adc36b0bc9 0x257e018810892bb 0x109a4b0c3c90a19 0x1084231441f883e)) (q (w 0x174a213c5c30e06 0x7b419147038fea 0x258e28885e08feb 0x17824b2c0cf02cd) (w 0xd3c1c649678a4e 0x25ae29185e092d3 0x200e40f8803073d 0x1b960b481110dc9)))) (q (q (q (w 0x12124b6c949093d 0x121628d893908a6 0x20a24b7c0c30179 0xe6c25f48298ade) (w 0x91c124860892e3 0x15362a682bc848f 0x1faa4b9c0df02d5 0x60c1c749758802)) (q (w 0xe4412f87ec92ef 0xe7a4bcc353071e 0x114e28d893908a6 0x25424bdc4f51175) (w 0x14944864437886e 0x10842324951873a 0x202e2b7880a92fb 0x233606884211199))) (q (q (w 0xc624bfc5810bc1 0x2ec21d49818c22 0xfae1f580649307 0x7924c2c8230b51) (w 0xc9a4c3c6010c6a 0xb843a5498983de 0x262e0f8832a85c3 0x13ae27484eb0a29)) (q (w 0x88a4c6c5c10e79 0x474303463b8c76 0xd041bf498f8232 0x8f4300499185b6) (w 0x8f40c54993846e 0xa841954995846e 0x4b41934997864e 0x266e04182309333)))))) (q (q (q (q (q (w 0x178a4cec1f1064d 0x2e424c499f8542 0x34442449a1893e 0x268e14283229093) (w 0x143c28483e907ad 0x24fe2e0893e934b 0x9944d3c2f50725 0x26ae177838e9353)) (q (w 0x97c37749ad86be 0x26c61af838e935f 0x6e24d9c3631249 0x6b411649b5839e) (w 0xc9c05b8322835b 0x1574226858a936f 0x208c23f87209373 0x207c24e49bb85a2))) (q (q (w 0x26fe152828c937b 0x27060c68251109d 0x104a322c6450449 0xa841b949c387ca) (w 0x2d605a800a938b 0x24da4e3c1fb10cd 0x30408241ef83de 0x26ee4dd87449393)) (q (w 0x6660d0819910cd 0x155a385c2450e15 0xf2445049cb84f2 0x1b5e36b85569143) (w 0xaea4e6c8190441 0x9844b449cf84f2 0x27460cf84c292d3 0x14324e9c0710449)))) (q (q (q (w 0x27561e8849f07e6 0x127a4ebc2130a51 0x2766358843b0896 0x1dfa4edc44b0875) (w 0x23f44de49dd833e 0x230247ec39b095e 0xce418a48c18802 0x15bc3be49df84e6)) (q (w 0xa3e150828e93c3 0x278e28483e90a1d 0x14ca4f2c3a707f9 0x1fc42a49e7880e) (w 0x27ae4ee874493d3 0x14224f6c0df08c9 0x1f6c3b149ef8a3e 0x27c60b780a30fb7))) (q (q (w 0xffa4f9c0df1171 0xc9a4fac789074e 0x275e4f1850913ae 0x170419a88930c55) (w 0x27de30286389127 0x24024fcc04b0109 0x2406117822d0096 0x10f24fdc327136e)) (q (w 0x162a4fec4930896 0x17944ffc5e108aa 0xb0e16183229403 0x1282501c20f0a11) (w 0xe9c3af4a058176 0xa9c1914a078eca 0x7440e5822c9413 0x148c4ff89549417))))) (q (q (q (q (w 0xd6c4ac495586b6 0x10e6225843893ff 0x40a225c8970b15 0x149c4e04897805e) (w 0x283629185089383 0x22341934a0f83d2 0xa7c5044a1183ce 0x112e22585889413)) (q (w 0x64a2c4c51b0a79 0xc92509c2f105ee 0x178250ac863051a 0xfc40334a178afa) (w 0xe3a50cc0990142 0xf2c45f4a1b869a 0x7c45044a1d879a 0x28861ab8322943f))) (q (q (w 0x143a4d2c1f11349 0x282c0c94a2383e2 0x289e1a7834d144b 0xe3a514c2f70725) (w 0x10e250fc34d143e 0x10e62b585970926 0x8aa249c1ab1335 0x8ae12a81ab0106)) (q (w 0x24441f6881f097d 0x147c285499b88aa 0x28b60f489ee9457 0x28be1ea812b093d) (w 0x105620a8399082d 0x40a20bc4e50a5d 0xd744cc4a318066 0xa4c05482b89467)))) (q (q (q (w 0xae61a9838c8527 0x242e28d890b10f5 0x266e2f0899b0bc9 0x178251ac4f10a79) (w 0x162251bc58506ae 0xbdc15c4a3989f2 0x28f628d85e09477 0x28f251fc40f073d)) (q (w 0x4b424e4a4186ae 0x29161b485e29487 0x1e1a523c7f30449 0x1ffc3b148419082) (w 0xef61de85008fff 0x1e14524c4770e41 0x293617483929497 0x292c3b74a4f84a6))) (q (q (w 0x9341b2838c9497 0x136026822c94a3 0x8c23f0c1f30fc1 0x73c118404d809a) (w 0x5c44b24a5383aa 0xbe41a8838e92cb 0x295e1dc803694ab 0x64a52cc1f11185)) (q (w 0x64a52dc26704c2 0x42a52ec25f04ca 0x2e44fe4a5f818a 0x12602483ea93fb) (w 0x26a21f5c1811359 0x29243b749a9830a 0x29260c08a54935b 0x277a472c57f11c9)))))))) (q (q (q (q (q (q (q (w 0x17b441449df8b82 0x26462f689909053 0x25524ddc3751375 0x17cc3e149558322) (w 0x22be2f688ae8f87 0x1aba381c5f10e05 0x1404446af8bda 0x1c0784087810e)) (q (w 0x17bc4a2408981de 0x3c600481ee81df 0x13ca0f7c5bd115d 0x17c449f44f38732) (w 0x224e2f88892915f 0x4ca49fc1850111 0xe32099c005000e 0xe9c26b494585ca))) (q (q (w 0x1a40ca823094ab 0x298e35d84c494c3 0x213a532c3e507ad 0x8c2533c1b10352) (w 0xa3a534c04d010a 0x1c00d82c70b32 0x2402534ca69051f 0x7a41164a6b80a2)) (q (w 0x1e3c272879a94db 0x141c02a81f694df 0x24ac27740558a12 0x13be203871083ef) (w 0x24ae28489e30a51 0x1e5e3c584e50f2d 0x29c63ba897d0edd 0x27ea539c4950a0d)))) (q (q (q (w 0xaac5204a7583e2 0x29de05981349483 0x64a53cc1a91069 0x119a53dc34f069a) (w 0x6dc1634a7d874e 0x22420dbc0070166 0x112c4b3489184ce 0xa040c94a7f8a4e)) (q (w 0x18a631486649503 0x4d2332c56f0e95 0x2a0e4db832700a6 0xc92542c4e50b51) (w 0x181a502c12f140a 0x127a543c111021e 0xf543584a89825a 0x2a2e12e822e8d63))) (q (q (w 0xcac19383591501 0x2a3e0418232951b 0xcaa144c2890645 0xa244aa4a918166) (w 0x2a0a4aac34f03da 0x6bc1194a93892a 0x2a5e1438322952b 0x20a254cca031255)) (q (w 0x2a6e2f685bd0dea 0x21254ec2530359 0x4bc4804a9f90ea 0x13ac23a85a69543) (w 0x1ef228ac5ed0a2a 0x11de16c847701a6 0x24223dec2790579 0x2824512490984c2))))) (q (q (q (q (w 0x2a8e1ab8324944b 0x244c552c68f07fd 0x2a9e0f389b69227 0x150251cc2671471) (w 0x1e9c1124aa99336 0x1cc608987308f4f 0x64a555c1690fb2 0x98451c8a3d0b0a)) (q (w 0xd840c94aad871a 0x2ab4558c365155f 0x10341cf4a399472 0x1cc60908730955b) (w 0x1782559c3530645 0x284c51c4ab586a6 0x16e62dc8588956f 0x1c7606f80cf0e39))) (q (q (w 0x98451c85b90bc1 0x16e628d8ab706ca 0x1d02306c19f0c19 0x1c7638e871901a2) (w 0xe3a0bbc1770e21 0x1fcc1fd474186c2 0x27343154a398446 0x1d2c0cf878c939b)) (q (w 0x2ae603f83fe956f 0x37c15f4abb874e 0x88401d89c6957b 0x44c4b24abf844a) (w 0x28360f68a0c92cb 0xe02560c3a70d99 0x1fc1124ac38486 0x2b1e1e8850a958b)))) (q (q (q (w 0x14a2564c2770581 0xa640c543f587ea 0x3a400545298382 0x2112566c0e51597) (w 0x2132567c7ff0b0a 0x10844e54ad180fe 0x2b4e16986b69397 0xe4256ac2590721)) (q (w 0xd041a24ad784be 0xd160f88a328683 0xc9256cc3d50a1d 0x4c0d24adb8506) (w 0x2b7e196838a95bb 0x245a570c11d0bf1 0x260431549178c4e 0x2b8e12881929303))) (q (q (w 0x14745634ae584ae 0x20ae1b1882a958f 0x6041f583910726 0x2b9c1f5862e95cf) (w 0x2ba606d85f895cf 0x247a27ac4f50b11 0x8340aa4aeb8a36 0x2bbe06080f295db)) (q (w 0x414080801710d1 0x207a578c2a7055a 0x744da4af3923e 0x110e221857a936b) (w 0x1afa2bdc6310c01 0x15f42f146bf8b8a 0x2bde0eb858895eb 0x2be61f2809510e5)))))) (q (q (q (q (q (w 0x2aa2542c5f31509 0x90c4574afb923e 0x2bfe20688e695fb 0x2c0611381650581) (w 0x1804570c11915c1 0xcf40ce81971607 0x1bf418a89df1602 0x18ac30886591032)) (q (w 0x3545744b058b82 0x6740cb881695d3 0xe3a583c1df03c2 0x110c2ac4b0985e2) (w 0x18b437184c30aaa 0x65c221c6010c12 0x1e403986048c13 0x1b8e0ef82208c5b))) (q (q (w 0x10e2585c51b0a81 0x88a21cc56b0172 0x83c285456b8fae 0x103451f4b0d840a) (w 0x2c3e1318192947f 0x2bda588c2a70bc1 0x299c1164af784ae 0x2c461558b109627)) (q (w 0x1f6258ac40f1129 0xb9c52f4b1780fe 0x63c57882c685cf 0x2b5c0c94af18542) (w 0x2c6e169872a9633 0x5ac3ebc7d7044d 0x48c30b8696963b 0x1cea091c0ab0856)))) (q (q (q (w 0x1a40ca821d0462 0x232c46d421d846a 0x18a41a4461781be 0x13661d384d88693) (w 0xcaa314c2cb0c01 0x232e0f88327138a 0x28d24e2c1f1151d 0x1cea51ac2130416)) (q (w 0x18e40f24a8f93d2 0x2c7e2f787808c73 0xb8639482e10e31 0x5aa38cc1ed13dd) (w 0x90c37c472980fe 0x1f263e485329643 0x18aa369c19f0da5 0xb4c3844b238b86))) (q (q (w 0xe041bf82410e2e 0x1bc6378861e8483 0x104a38bc3d50a15 0x12c09a4b2587da) (w 0x135e3d384d6964f 0x1e9e0cf8a4713c9 0x1d0a523c5c10ef9 0x89a3b6c76d01be)) (q (w 0x193c55e4b2983ba 0x2cae02e815a8c9f 0x2cb600280070269 0x4da597c2a50325) (w 0x1cf2598c005000e 0xdac5954b338242 0x12c406381569657 0x291e2e38a46966b))))) (q (q (q (q (w 0x2bfe585851b15fd 0x2bea59bc2ed12bd 0x18540714b398a36 0x1856320822681c7) (w 0x2b4a320c3330e0d 0xb0259dc5f50486 0x17dc590463f8c7e 0x2cf613c86f69643)) (q (w 0xc9252ac19f14a9 0x2c6c39c4b3f850a 0x2c6e1b481928e73 0x8461b7821102ad) (w 0x2d0619182710581 0x64a20ec41d0cf1 0x2d160ea8b43840a 0x1d725a3c36514fd))) (q (q (w 0x6441364b498fb2 0x6144934b4b831e 0x1c2e3858756924f 0x1fe259ec5c51679) (w 0x17043cc47f9948e 0x16f43ac47998b8a 0x1cca3acc7990eba 0x17043f7479982e6)) (q (w 0x1e1c3bf84ef0bde 0x1fbe3a987810ede 0x2b5a523c3d50015 0x9841c64ad7869e) (w 0x1d0c2e3873c969b 0x25ee28d897a8e7b 0xe4a5a7c3a70f11 0xba43f84b518306)))) (q (q (q (w 0x2d56038870e96a7 0x1c3c5aa82450449 0x97c1c54b558ef2 0x60c48c4b578306) (w 0x25de1b389769233 0x2332424c3a71091 0x6445a34b5980da 0x2d6e28d8054968f)) (q (w 0x2d1e2ce8b470992 0x23fa5aec07f1091 0x15a624f84a10ad2 0x260a5a3c5b9168d) (w 0x12dc521832511fa 0x9940c348fd825a 0x2d265a4877c9307 0x2bb61b1838915d9))) (q (q (w 0x1df25abc36316ad 0x26ba3aec75d0242 0x7bc3c849af8306 0x15bc2e847918f2a) (w 0x1e463c8879296bf 0x2d325b0c1f50a1d 0x184c4304b4d86ca 0x25ae1b2896a90c3)) (q (w 0x25aa5b1c4e510c1 0x112e1b285230896 0x9b25b2c23b0315 0x4543a84b67841e) (w 0x16645a341158e5a 0x234e0c288d2968f 0xe323f1c7e30445 0x23fc3cf4b69869a))))))) (q (q (q (q (q (q (w 0xe2a5b5c39d07a2 0x29ca5b6c3510302 0x14448581350a36 0x2acc1928193036e) (w 0x13241a989691502 0x4d615c859d04ce 0x194a0dbc56f0f85 0x8541fa465386c6)) (q (w 0x112e0c8844a87eb 0x1f4a147c01d051d 0x17cc20b47d38bee 0x25a60c88a7e882f) (w 0x2bc24e5c5c31395 0xd7447e4a73854e 0x29fe549832691fb 0x2b4a2bac5f70ae9))) (q (q (w 0x248c5b54a938bea 0x215e42b819295a7 0x2932104c2090325 0xb943a04a4d84ca) (w 0x169c27585d095e3 0xb7437588210952 0x7bc37f88d51536 0xb762b785bd067e)) (q (w 0x15540f284cd044d 0x192c17182930312 0x17fc001865b0c6e 0x1fa439981110bfa) (w 0x35c06e80d10e42 0x20240b7885502d2 0x1b6431587cb0bd6 0x1cca0c4c1c70dfe)))) (q (q (q (w 0x34408987210fd2 0x21540b481890527 0xad43df85a700fe 0x1b9c2b7816f06ea) (w 0x16f431587cb0c26 0xd1c13e41898f0e 0xc2ab8a9b0c96 0x117c08881130956)) (q (w 0x5a434080d701ba 0x1ccc03686e510aa 0x11d40c287e90e22 0x1b640c48a4b08e6) (w 0x1dfc31586ff0f96 0x1e0c2de856f0b3a 0xad43c2876f0f0e 0x23aa001c16f06ea))) (q (q (w 0x16640014189825a 0x233447e87748007 0x5bc5258721030e 0x24c2171c7830ede) (w 0x88c0b481dd021a 0x14bc36a88190f96 0x1e0450087a90a22 0xae409a82351696)) (q (w 0x1b417182eb0fd2 0x5bc1ba82190e22 0x1c82001c00306a6 0xc0c28a4b16ba) (w 0x1dbc0b7859d0efe 0x215414981688007 0x4d63ea860f02de 0x61439080d113d1))))) (q (q (q (q (w 0x171409a806d0e22 0x1dbc3c180030ea6 0x1c6a001c16f06ea 0x1dfa149c7270b8a) (w 0x166400142e38b3a 0xd1e06888c48007 0x286a001c5930005 0x2d4c362819305ca)) (q (w 0x21840f78a6e8957 0x18de17481928aaf 0x292c2d3859d0f51 0x192e30986e70f0a) (w 0x167432dc7a913cd 0x8d40c98a4d0e22 0xe3c1c9834f069a 0x184c367864b05d6))) (q (q (w 0x1e1c3c085bd0ade 0x192e00187850f06 0xb8a372c3511331 0x1e04525856f0f86) (w 0x192c3ac87850f0e 0x1c6e0b888c485c7 0x1fba171c2e30f05 0x1c9e388859d00da)) (q (w 0x13ac2d481c11589 0xd7c39984a90a2a 0x1c9c52681930522 0x1e042b788290ba2) (w 0x1bcc373876f0f0e 0x1d642f588090c26 0xe4c1058235065a 0xb8c175864b071e)))) (q (q (q (w 0xb8e3c187850006 0x12a60c6887f00a9 0x1c6c10589250e65 0xb24307838f0726) (w 0x1d4c0f780d10faa 0x12ac52587210b7a 0x1e143b787830f0e 0x346171800316a6)) (q (w 0x33430781731189 0xd7c53987d50e66 0x1c440c985bd0ea6 0x2d4c3c187870956) (w 0xe3c1c9820b124e 0xb8c00180d105d6 0x144425440d18b26 0x184c3bf86cf082e))) (q (q (w 0x1d4c0c985c50b3a 0x8643c287830f02 0xd4c1b28393046a 0xc0688af1071e) (w 0xba4225819285c7 0xc0688af105c6 0x211c5a9819285c7 0xc0688af105c6)) (q (w 0x101c4f240038b26 0xb8e109892a81a3 0x1cea001c5990005 0x12a6001840784a6) (w 0xdc414781830109 0x8c4116804d03e2 0x6340c7873b0352 0x12a400182e9071a)))))) (q (q (q (q (q (w 0xa3e0f88856809b 0x1e0c3c081b70efd 0x196c38841b78f0e 0x8d430986cf0f02) (w 0x9641478759071a 0x1e0a174c38d049a 0x292c164878703de 0x1cec02682e905d6)) (q (w 0xba62ce87850006 0x12a643085570f2d 0x12ae1a781f11255 0x1c8439982dd0ea5) (w 0x292c3c387830f02 0x1fbc037871085bb 0x1e144d982dd030a 0x1cec2ce84c90956))) (q (q (w 0x136174804d0006 0xb94427851f0325 0x224439d883904b6 0xb762ce8003009a) (w 0xc39d8a7914f5 0x1e0a174c2dd070e 0x184c379878716be 0x1ccc334875289d7)) (q (w 0x8bc0ee876f0e42 0x4d43a9451f8eb2 0x1d6428f80690ede 0x1cec1c3832d06ea) (w 0x147e16e82e90006 0x64c0d48a6910a1 0x147c0c1835f06c6 0xc174873b070e)))) (q (q (q (w 0x13aa28fc2dd070a 0x144419687850eb2 0x604437859d109e 0xe141c382e90a3e) (w 0xa3a026c04d05ba 0xe4216ec24d04a6 0x1cec26482dd0956 0xb76001804d0b3a)) (q (w 0x93412982e50325 0x1e143ac81b685d3 0x183c46241b79496 0x1d643ea87330ea6) (w 0x12ae3cc8710870b 0xdc453980cd070a 0x16740db82eb071e 0x14220dbc259049a))) (q (q (w 0x201c10382130992 0x1a241c88371040e 0x24941c741b7836e 0x93412981b705d2) (w 0xe4c1b1863685d3 0x6dc17486890722 0x134001873b05ba 0xb762548790836f)) (q (w 0x1cec12d86890325 0x81c58942e996a6 0x9841c8873b0426 0xc02681b705d2) (w 0x1c8c1a38734809b 0x206a0dbc7710eaa 0x1664026434786c6 0xdc62de8794809b))))) (q (q (q (q (w 0x1320b8c1710e65 0x44c18b404d8b3e 0xc39d4385867e 0x94c53c40038b3e) (w 0x134001844b051e 0xd844a2428f8b32 0xe1c4b184168953 0x77418a4387846a)) (q (w 0x5bc42444eb865a 0x1a40db876f0e42 0x64c3ea88510c1e 0x21220dbca4b02de) (w 0xa4e149885100d2 0xa4c3c585c50ea9 0x6dc52581930ede 0x61c12c838d06c2))) (q (q (w 0xa3c001844b02de 0x15b41c341b7809a 0x292c3bf87850f86 0xa4e3c085eb0da2) (w 0x147e3a985c50f05 0x6dc1b3838d0526 0x18da0dbc04d051e 0x13422581b705ca)) (q (w 0xd844288192836f 0x1dbc09a838d00d2 0x1dfc3e1856d070e 0xbac00183750f0a) (w 0x112c3a985eb0da2 0x1e0414781b7009a 0x14ca149c28f0a3e 0x1eac301821d0812)))) (q (q (q (w 0x1ac23080d70bf2 0x11d423988c5001e 0x1ccc38887a9026a 0x1d4c3b7877f0f0a) (w 0x1af43ea860f02de 0x147c2f586d10dfe 0x6140c082930f02 0x16641478375036e)) (q (w 0x4d6129839280d7 0xc40e8a4f0325 0x167c026806b15e2 0x2c2c57c850680d7) (w 0x13240dbc8510a36 0x12a42cc819305d2 0xc10c825b1382 0xe2ce804d00d6))) (q (q (w 0x2a026c12b1139 0x1ae19282871276 0xa3e19282870015 0x402149c4c90cc5) (w 0x562172c0c102fe 0xcc4888b2b1636 0x2b62174c0c10062 0xa1c19542eb83e6)) (q (w 0x12dc24e438783e2 0x41443481008813 0x1186019809a8897 0x2a2abc0811515) (w 0x81c4b44387870e 0xf5a301cb5b10ee 0x6a411643d787ce 0x81c5ad463784ae))))))))) (q (q (q (q (q (q (q (q (w 0x2624147464b90ee 0x196e2ee8af2851f 0x2ab2331c2a5133d 0x11c59a809f0066) (w 0x9742ab80590102 0x27e212841c808f 0x1076004813113b1 0x1e7a212c46d0941)) (q (w 0x19c21f4c39d07d2 0x2222236c7d30486 0x2a0c2874671886a 0x1c9e1ad81928e37) (w 0x16ea3b8c58d12b1 0x17b43ca478b8592 0x17bc3c947918be6 0x5d438345ef8bda))) (q (q (w 0x484246470782f6 0x5de0bb8720891b 0x12f23cbc35f1611 0x1c4225ec3990736) (w 0x28a20bec72102fa 0x67c30a479984ce 0x1ad61f686b48c2b 0x64a3dfc3e7161a)) (q (w 0x1e5e3cc86530f2e 0x1e6a0d1c1a30f55 0xbd409a47e98f22 0x1fbe58b8774826b) (w 0x201e3b181750e65 0x59a40dc25d0461 0x3940814839901e 0xe644b848498182)))) (q (q (q (w 0x12362e3848c90a3 0x1d8a42bc24306f9 0x2b540bb417d82fa 0x994514486982de) (w 0x17be2f787e890df 0x1c223f4c07f0c29 0x1cfa389c713033e 0x227603f87650c2a)) (q (w 0x27ea466c18105fd 0x23ae1bf8235065a 0x24ee3c4819f0e91 0x1fa63c487e90e91) (w 0x1ca24a2cb1f0f0d 0x23ac1c1480f901e 0x193632686ca91d7 0x1b2e28d899b09fd))) (q (q (w 0x8ca4b1c4f90a75 0xa1c162800b0036 0x262600d8a9492e3 0x18fa4ccc69f08cd) (w 0x2044234499f833e 0x276600e81b89023 0x26d611689b5045d 0x1c6a4f3c06f02d5)) (q (w 0x1fc1fe4a4d83e2 0x20fe41f83fc949f 0x2a32534c11302d1 0x15ac0b54a6f825a) (w 0x271a539c06d0ad7 0x29c01f80130382 0x5ac0b482250446 0x271e14b87cb1032))))) (q (q (q (q (w 0x7da476c51b11d9 0x271c1c041f7838e 0xdf24e3c6750706 0x18140c582cb065e) (w 0x65c0ce81df03c2 0x19d440c82250446 0x244451f84608317 0x188c0b644618972)) (q (w 0x40c22880a294f3 0x5260a4809a9507 0x184c33a86f30ae9 0x2a362f883350c56) (w 0x1792535c00914d5 0x166c1d84a958a0a 0x18743058abc955b 0x1e8612287a095b3))) (q (q (w 0x1422143c2871521 0x6c3e74a9190fe 0x280e501822c95e7 0x22c2343c68707f5) (w 0x200a57cc5c30842 0x185a589c40f081a 0x11a258bc2790226 0x1a3434f83f9120e)) (q (w 0x279a58dc6550cae 0x1d8a41fc06f107e 0x256258fc7810bee 0x9e43ab4b2b9412) (w 0x2b3c17985ba966b 0x2d665ac872096bf 0x21143ff85b30fd5 0x16c42ef45b3963e)))) (q (q (q (w 0x2c7c3ff84510a72 0x114a29cc5b3108a 0x16cc58f87ff081a 0x177c2db8588881b) (w 0x14e4206841307de 0x114458f88450ffe 0xc621ddc5b30776 0xb020fec20303fa)) (q (w 0x1f3c39d440d84f2 0x16c606f883e8a73 0x24122d9c87d0a0d 0x21143ff83ed10fa) (w 0x9743ff8b0b163e 0x2c2c3ff45b7963e 0x160c43d483f963e 0x9742db883f147e))) (q (q (w 0x1fc037873b0e22 0x16de4228b1f0ffe 0x2af241fc5910edd 0x2c6c29a85830f16) (w 0x37c2008b13147e 0x1dbc0ca83a71616 0x164411887450efe 0x97403485930b1e)) (q (w 0x1fc39d806f0e22 0x1ffc1dd88450b6e 0x13dc2a14535963e 0x14d4257881f147e) (w 0x1bc39d871104ba 0x2c7c3ff85b700fe 0x25341cf4535908a 0x211458f84b3095e)))))) (q (q (q (q (q (w 0xe9c2d845b78ffe 0x1d143bf876f0b63 0x21142c9858f0b22 0x16dc200840f0e22) (w 0x12dc2578807073e 0x16de3ff8b1f0966 0x1dfa3c5c5931089 0x187c34689e50b1e)) (q (w 0x10043c5874512e6 0xffa58dc535108a 0x1a6c3468469120e 0x25cc06f861d0c3e) (w 0x1b3608686cc920f 0xe9c483878b0e89 0x2c7c58d88ed0efe 0x1ffc2db8535108a))) (q (q (w 0x256a3c5c845107e 0x5e43b148ed8a4e 0x8457749078e42 0x16440ed810b0212) (w 0x164c13482fb0062 0x2b3c52242fb89f2 0x241c17d895b8326 0x5bc3ed880711da)) (q (w 0x211458f83bb0f16 0x1d122dbc5b70ffe 0x21142c9853512e6 0x1a344ba89e48f17) (w 0x14d43ff878b0c3e 0x1dfc4228b1f09f2 0x1644422858f0ede 0xbec483478b908a)))) (q (q (q (w 0x2c7c1dd87db100e 0xbee3c5816f108a 0x103c5af8b0f0a85 0xeec3ff891109ee) (w 0x1f6c17d8845163e 0x256a1ddc907100e 0x1ffc40383bb11da 0x204217dc2fb163e)) (q (w 0x25cc06f8421074e 0x164c2c887450ede 0xbec29a858d0f06 0x163c3bf85b70eea) (w 0x1b40b442fb908a 0x103e40f85e28777 0x116227bc42108d1 0xab6156800b0862))) (q (q (w 0x1d8c3a986b30e65 0x146c4cd443185f6 0x141c1f288e688b3 0x1efc10385e487cb) (w 0x238a29ac52710ee 0x14c1eb45b784e2 0x1e2e34f84688d67 0x5b236bc6d711a9)) (q (w 0xfdc23447ff80fe 0xe4a1fbc49102da 0x7c412d89fb144e 0x23d647a862a908b) (w 0x40a4adc2f511ad 0x28c05081410036 0x3040ab49758052 0x8e01183c69337))))) (q (q (q (q (w 0x27ea513c351064d 0x27ee0f3834f049a 0x90c3e9807f0c75 0x8bc4ec822c8c77) (w 0x6ee00e81ba93b3 0x2caa567c0bb0519 0x2bbe102820f142e 0x1422475c1f111d5)) (q (w 0x230c2f04b0f90fa 0x7c443b4b1b86ae 0x2d7e5888a00963f 0x16ea0e2c1c50c49) (w 0x138c3d846258902 0x1ec62a0853b046a 0x2ad25b5c44d1379 0x36c54345878b0e))) (q (q (w 0x27ba543c16902d6 0x29d439d49ef840e 0x2dc61e88a8896df 0x29ae1178a6b0109) (w 0x27b43de85a51395 0x1a6c355865901be 0x169621086a70db2 0x1a02353c6f50ba9)) (q (w 0x2d0a340c4050806 0x1aae1c8838f03a2 0x1bd61d389990fa9 0x1a9e19a85c10d4d) (w 0x26662de856f0b9d 0x2a41bc51b106d 0x6c44db82890526 0xa4e0f881af051e)))) (q (q (q (w 0xa4c393c3570e4d 0xc7c49542938352 0x6a4540887f1316 0x84c54842938526) (w 0xa3a109c293040e 0x2932147c213035e 0x2dc00581310252 0x6c426481af051e)) (q (w 0xc8c0f382130512 0x2a5a0d8c21303ce 0x2a04418800b03e2 0xa3c10981a90362) (w 0x82c0c941b1835e 0x84e153822d1416 0xa144c2c3058d 0xa4e2c9828f9086))) (q (q (w 0x4341e4817b1581 0x7c44ce850f00d2 0xa9e26487890f9e 0x19ac37d88df13e9) (w 0x8cc034817b0702 0x1c54153832d063a 0x132441a823504aa 0x64c0f38a02854f)) (q (w 0x13242cf8773054e 0xa040d885990b3a 0xa4e149876705f6 0xa4c16382130511) (w 0x2a0d8c1f10362 0x6c411989890096 0x5d43d283808427 0xd5c1a685ef0ece))))))) (q (q (q (q (q (q (w 0x22344808193046a 0x12c39b810d065a 0x6a40d7800b1002 0xa1c066832b0426) (w 0x5ec35641a98362 0x18bc38a82fb0ece 0x25c40348081046a 0xa041628233045a)) (q (w 0x6c4066832d0352 0x8cc02589708353 0x6a41918327058a 0x23520d4c1f10362) (w 0x164c0d441b185f6 0x1de409087568353 0xa1e1f189168427 0x213a144c8d90c55))) (q (q (w 0x1bf2149c18d0a4e 0x90c11042a784f2 0xb161d684e08587 0x2aca18ec2570359) (w 0x156c2b38ab50a06 0x11a421f842a875b 0x2c0c0b445ef88ce 0x36c16582cf0662)) (q (w 0x215435b86f90f96 0x1ab61ba82fb0c56 0x2ba418b832f0c01 0x2b8431446fd82ca) (w 0x205c37e88f30cee 0xdd417d862b0c22 0x80610082868c53 0xb3c03a807b0c51)))) (q (q (q (w 0xe041c186ad0662 0xdd417d86130cd6 0xaec181837e850f 0xdd417d81bf0386) (w 0xc0e3438530837f 0x1faa343c17f1461 0x1cea356cb0b03aa 0x77451c42338466)) (q (w 0xb4406786728dfb 0x8bc0e487ce8ee7 0x170c3ba477983e2 0x2c9a3d2c7830b87) (w 0x1fb445e4831816e 0xe3c14f86aa906b 0x4141e1889e911b 0x7743f143c38202))) (q (q (w 0x237e0928154913f 0x21320a4c13f0291 0x1484312497180da 0xbce1798a370b0a) (w 0x28a312c07f0e75 0x20444b94989830a 0x2b8c116481181be 0x27a2140c2810c6e)) (q (w 0x13da4f6c7870b7a 0xbec3ea44f7874e 0x280e277878093eb 0x1422505c2430d6d) (w 0x188c3ec4a3183e2 0x1e740bb89708c47 0x171c3ba47d98e22 0x7de1d981f6949b))))) (q (q (q (q (w 0x24c4331813f14fd 0xa548c3531566 0x2bc40c94a979082 0x2a82560cb53108e) (w 0x6444ff4ae3863e 0xe6c2c1840e93ff 0xe6c21689bc881f 0x160e2048806885b)) (q (w 0x26f613282f50715 0x1c1c39781730e19 0x1c1e0c289bc82e7 0x25421c2c5c10709) (w 0x17c449e44b38966 0x17de2fb8ac28e1b 0xfa2397cac105f5 0xd4441a43e987e6))) (q (q (w 0x1dce0bc877287e7 0x2b4a3b8c5930ee1 0x5fc4ba493d9192 0x26f61058aee92eb) (w 0x1042156c2af0559 0x5fc02344118736 0x11860bf8460808f 0x2a3216ec79105b9)) (q (w 0x17d43d847918b82 0xdd417d83808beb 0x17ee2de85fa8703 0x26622f9c5f316c5) (w 0x17c435345ed8bda 0x10461ce84108be3 0x11a353c2fb151d 0xbec44e40478256)))) (q (q (q (w 0xb762d182dc8f63 0x22761d3806f1021 0xc9444d83ad0871 0x8dc0e2443986a6) (w 0xfac0c086aa838b 0x12a40db81929333 0x167412d89c110fe 0x6de54b80030e5e)) (q (w 0x92a254c65f0629 0x2a5a125c6270c8e 0x21420dbc1b7168e 0x1b2c283813f092a) (w 0x2a8c264890b0a36 0x25540c98a810b32 0x1cbc0db83531122 0xa3c0018a970b3a))) (q (q (w 0x1e744e940038b26 0x12541eb41b78e22 0x1e1c2e08752851f 0x5c60b887208c4f) (w 0x64a323c8750ef1 0x191c4d246cb8cc6 0x1cbe54c822e8c8f 0xf942a08b450a75)) (q (w 0x1d0a3cec9e30a3a 0x19da38fc71f019e 0x1c843c282d9019e 0x22460eb82fc90ff) (w 0x1d12108c21102b1 0x22dc555487f90fe 0x7a44ec48b78e62 0x4de025813692ab)))))) (q (q (q (q (q (w 0x274e00380090109 0x1d1439080cf11e5 0x5bc0ad8806951b 0x1e143d48984951f) (w 0x1e4a4c2c8430f02 0x2a5e3a4876705a6 0x2412311c5c70c45 0x183c0b44aab8f3a)) (q (w 0x2b0e169870c9583 0xb92569c4ef07f5 0x1ed442442e581ca 0x1dd42df878695df) (w 0x2f607280bc95e3 0x2212522c5811489 0x276c2504b2785a6 0xfac25544a1893e))) (q (q (w 0x37c3a349db82ee 0x26364c6874c968b 0x2d1e0b781350fb5 0x1dea5a9c58d0a3d) (w 0x1d6e5a9875b0b8e 0xc5401f81f91295 0x2d1c0bb4b63862e 0x158e2b18a42968f)) (q (w 0x237a521c3e30959 0x144437448df8182 0x1ba62a1854109c6 0x18361d380df0c19) (w 0x2dce03882450f4d 0x1782320c06f0c81 0x40a2c5c5970b16 0xc8a154c1090552)))) (q (q (q (w 0xf5a418c3271062 0x1cc408a404f809e 0x1ef447486be822b 0x1874305861b0ff6) (w 0x186e599874287af 0x5b2474c25709e9 0xa143554b33902a 0x286a5bac325064e)) (q (w 0x1b8c3004b7785e2 0x1b8e16582cf1326 0x2de60f080770c29 0x135206cc0d91591) (w 0x1e720e3c1c70382 0x185c3a2479d9246 0x114e25984528c2f 0x262a564c8b30a1d))) (q (q (w 0x243c48247dd8fba 0xd3459f490f8a36 0x268e1a689a2967f 0x2c1e37b8b071301) (w 0x169621085a50919 0x8c25bdc4590fd5 0x11240814a6794ce 0x155421089e08893)) (q (w 0x1b438a45598ab2 0x1e0c5ac876e8e2b 0x1f224f0c7110eea 0x1e0417d82430f52) (w 0x1e0457e878696b3 0x113c2244afd8ea6 0x293652687528893 0x9ba5bec98b0e75))))) (q (q (q (q (w 0x764280426f831e 0xb8c28441d9878a 0x1cbc4d184c885c7 0x7c443c825b0c5e) (w 0x1c8423b8784878b 0x2a6453a44778e8a 0x289a280c1f105c6 0xe4a317c3511332)) (q (w 0x2c24355472f83a6 0x24661a8891890f3 0x2a2247bc32d11ed 0x161451e4a27896e) (w 0x25645488a1e9513 0x2c2600181f11446 0x2bca1f0c3e10f99 0x1ff453440218042))) (q (q (w 0x196c43d4385870a 0xa3e14785e48f9b 0xfda22ccaeb08b1 0x29d21fbc42301ae) (w 0x6cc4e247fd86a6 0x23d41828676938b 0x29a61ba82fb11e6 0x26d2579c6970bdd)) (q (w 0x4840b64b7f8a6e 0x4f409d88289703 0x16a41bd85328277 0x2e0e2ca8782827b) (w 0x1e0a5c2c58d0f05 0x23c436b4b878b2e 0x1c22478c279054e 0x7c44d1470980de)))) (q (q (q (w 0x1ff4129824d0326 0x2c261a98b088ffb 0x1d143c086f111b5 0x1324501858f1086) (w 0x14444ce810d1612 0xd4c001876f156a 0x5bc12c82350ffa 0x96c1298193143e)) (q (w 0x1bc6129819314b2 0x1bc41c681f11655 0x1bc63fe83530006 0x1ff437881e713fd) (w 0x27ac3ec46f18006 0x24ec31f47d98e76 0x1cec3ec87150e92 0xc0f689fe8c7f))) (q (q (w 0x1f6642c838c8e2b 0xc3f282050afa 0x26f445147fd86a6 0xd4c001838f0722) (w 0x2d9c3ec48598322 0xd4c00188ad15ea 0x1b459947d9831a 0x1d1438888e301be)) (q (w 0xb24086832304e2 0xe3c5ba8ad70d56 0x1c540c883530ede 0x26f637880030e76) (w 0x1dbc30b82710fe9 0xb244de816f06a6 0x1b44f946178006 0x20bc13887450e22)))))))) (q (q (q (q (q (q (q (w 0x1cec3b78617021a 0x26f40c2816f0de2 0x143230bc0030592 0x22b42f08a7f0ac2) (w 0x209c15c8205041e 0xd4c4de81810c2e 0x4fc0c3420f8e2a 0xae45a6825f0fb2)) (q (w 0x1ff445388590de2 0x25aa286c715041e 0x83c28682ff0afa 0xc0c8818d0e2a) (w 0x20bc138863e841f 0x163c0018187027e 0x774378871d0b72 0x83c0c98a3b04ca))) (q (q (w 0x163400189590d56 0x18fa17fc58506a6 0x28ec0ee82650b1e 0x1bc42c6819312b2) (w 0xd4c10780030e3a 0x2a286c2710b72 0x21441d78585804e 0x14140fa83210942)) (q (w 0x2a4428740898112 0x25c2c781b50112 0xe3c5b381830126 0x63c14f82830572) (w 0xc43e858d0a1a 0xd4c17f8ab50de2 0x2bc06440898b72 0xbc415940af88ae)))) (q (q (q (w 0x64c4c18a3a8193 0x21e409f80af0192 0xbfc04483250646 0x1c42044c20f06a6) (w 0x5bc0ee80af94e6 0xd4c4ab89590d56 0x1bc438e80030e76 0x99411a858d0006)) (q (w 0x2244ab81931476 0x2dcc3c04089841e 0x1cec3bf87450e22 0x2d2c15c40c99406) (w 0xd4c00189591656 0xe445a588a2827f 0x182c5a042b38006 0x5ac58e861d03ba))) (q (q (w 0xa1421c42ff833e 0x139423b43af8b02 0x1e144f5877f0f02 0xc38e44579086) (w 0x195c34f8a7c88ef 0x1d1439082d9057e 0x1cec3c289eb0efe 0xc3b780891496)) (q (w 0x1d1223bc4770de2 0x43446d450d8006 0x196415e8271064a 0xe8423386a10f96) (w 0x2cac5af850309c2 0xb240e581d70b2a 0xc1a98265071a 0x22e42a788aa8397))))) (q (q (q (q (w 0x76404e806911e6 0x20e40ca84e1077a 0x148403388cf0742 0x2c4408680510a06) (w 0xb241c488631412 0x210c0c9818302de 0x75e2828a90813b 0xe263d2884b11e5)) (q (w 0xebc41782830941 0x16122c0c20f0326 0x182c2a782c1032a 0x23cc30e83a11156) (w 0x4c409781671026 0x1dbc1c48581021a 0x210c3c18a4b0a1a 0x83c0448193075e))) (q (q (w 0xa9449784be8713 0x22b42f0858707ce 0xe220ebc35303ae 0xae404b8093127e) (w 0xebc0eb8783013a 0x292c38e81cb0326 0x22423b850d02de 0x60c10780030ede)) (q (w 0x9ac520838c812f 0x1c740e58193012e 0x83c1a9876f1496 0x143423b80030112) (w 0x16544f0409782de 0x224525816f08ee 0x27604b86f10e76 0x23f409684b70ac5)))) (q (q (q (w 0xd4c04b8187013a 0x138c2d68784812f 0x18740ca84e10dd6 0x233c46d88390742) (w 0x23f438e809d82e2 0xb2428684770ede 0x218c281810d075e 0x210c5258b111412)) (q (w 0x22400188a31482 0x72e1a98097071e 0xef40a4806914f1 0x52608684e103b2) (w 0xe4411a89cd0e75 0x2c162891083b3 0x7640ca814909ba 0x1e9438e809d024a))) (q (q (w 0x1dbc52588430396 0x744164850d08ee 0x290415983af03ba 0xe443788503021a) (w 0x2c44504886300a2 0xc45182ab1136 0xd4c04b838f0112 0x146c0eb85068113)) (q (w 0x6d413684df012f 0xc1f981c90326 0x1fb41c781850572 0x2243788353041e) (w 0x99c04b8192813b 0x1fb41c782b907e6 0x25e0448353041e 0x26dc2878a470e35)))))) (q (q (q (q (q (w 0x43439d807f113e 0x175c2dd4149846a 0x10ec24085050932 0x16343b8840f07d2) (w 0x61413681d51696 0xae43788353071e 0x72610780890fda 0x207c440888f1135)) (q (w 0x1c00185a1058a 0x26e42eb84988397 0xc8428281cb0872 0x72413681d51696) (w 0x2740a48007165a 0xfcc15c816f030a 0x83c3f6838f012e 0x27604486f106a6))) (q (q (w 0x143c2af8a7f1135 0xc04e832312b2 0x1bc404b8b4b07e6 0x1fb41c781850572) (w 0x25e0448353041e 0x12541f38851073d 0x22b42f084550a0e 0xd4c10783f3012e)) (q (w 0x33405740978112 0x2dec3f583bf020e 0xac45a581dd090a 0x1cec2f08a011186) (w 0x6140b782b9046a 0xd4c10787ed071e 0x4fa04ec0890de2 0x136c04e851b0a06)))) (q (q (q (w 0x25c1d6887d0992 0x83c3f6838f030a 0x25e04486f106a6 0x1d1438880df14e5) (w 0x77411a873b0006 0x5bc0c280971262 0x2243f682b9071e 0x1dbc1a986f1041e)) (q (w 0x2af40e182248113 0x202430e860b032e 0x2ddc0c940978c3e 0x27617d86c50f32) (w 0xbea057ca7b05f5 0x4fe06f81078a1a 0x211a0a4c06d0e21 0x6440c68b4d119a))) (q (q (w 0x59a0e4c5b90006 0x2ac417d41cb87ae 0xbec2cb808883af 0x83e2a88b8483b3) (w 0x2302136ca5d05f5 0x8944f28a55046a 0x1a7440c868d0f82 0xbea155c19f0d42)) (q (w 0xf2437e42b196d2 0x222159c5070a12 0xc8617d82c58b36 0xaae1d382ab08cd) (w 0x27921c4c90905f5 0x1fc4b9861f0d1a 0x1dbc083816f0802 0x64c3cc858f0efe))))) (q (q (q (q (w 0xbea1d6c2fb055e 0x25c438843af9426 0xe3c11a826b02de 0x16443b7838d027e) (w 0xebc2c7877f033e 0xbec08385af0712 0x99c1d68542877b 0xe241de82af0326)) (q (w 0xabe2c882fb0b5e 0x147449e83e50a75 0x1dfc03f82aa875b 0x1c8406984710b1e) (w 0x163443e83ad0902 0xebc2c8876f0b76 0x2e02069c107055e 0x14dc02a42ab80fe))) (q (q (w 0x34c10c809d0906 0xf5a04ec2fb10fa 0xac43a982af8226 0x25c4036823502d6) (w 0x1c44399809d02de 0x1dfc0cf892707d6 0x16343c181070b1e 0x64c2c8876f027e)) (q (w 0xbec1d780d309f2 0x195c3078728813b 0x67c3a982790582 0x5221d6c1070efe) (w 0x2bc15882ff04d6 0x1dfc08382fb075a 0x26c40b840af8326 0x64c17d80af02de)))) (q (q (q (w 0x1e0c3b7813f013a 0x34c27c858d0b22 0xe3204ec3af0b1e 0xbec04e826113de) (w 0x2741c485b510fa 0x86412f80c8813b 0xc2c8876f013a 0x5bc58b40af85f6)) (q (w 0x2bc1c683910592 0x1d4c001876f0e8a 0x15f43c185910112 0x179425b873312d6) (w 0x251417d83650a46 0x1232057c58f013a 0x10844e586dd0d52 0x1e0c25180af0eea))) (q (q (w 0x148c2b6857d0bca 0x1dbc3a2836512d6 0x164404487530006 0x2be04e82fb128a) (w 0x23140a489770e65 0x2514044875312e6 0x1d1406f80af075e 0xc2c8876f013a)) (q (w 0x9b425540c985f6 0xe3c1c9836706c2 0x195c30780c902de 0xebc3b780df0582) (w 0x16343c18279015e 0x25142c880890ea6 0xbec001809d0e8a 0xc3a2877f033e))))))) (q (q (q (q (q (q (w 0x19f204ec58f05f6 0xe7c1f38b7b09b6 0x75c2f28a3d08aa 0x210c28d82fb12f6) (w 0xfea057c09d1082 0x2064346822311c2 0x100411a86df0db6 0x2ce4057807f112a)) (q (w 0xbec4bd81d70a36 0x32604e88431082 0x155413c83210ea5 0x15b400187450bd2) (w 0x64c4bf8783147a 0x25ec0eb8b3904c2 0x210c420851b05f6 0xaca064c0c9013a))) (q (q (w 0x100403f80c90982 0x2ce411a80af112a 0x146c17d897b03ae 0x2be04e88431082) (w 0x43424a848f0ee9 0x15431e882f0d4a 0x98413387d1165e 0x2ce451e84a3046a)) (q (w 0x1d1410c85e90bca 0x1dfc28d82fb0006 0xf2443b81dd015e 0x27442088430cfa) (w 0x3241a9864a8193 0x2104421821905f6 0x238424740c9813a 0x196c3ba81170632)))) (q (q (q (w 0x7643a985e90946 0x1844133832d0992 0x135436086a90d86 0x146c55888bb09c6) (w 0xc3a2819f1086 0x2bc3bf80c90982 0x27442083670e66 0x2ca428540d385f6)) (q (w 0x28fc38889c300e2 0x2064069887b0afe 0x2bac27184d50d86 0x2ac413386ad1176) (w 0x67c42188410a36 0xc04e87450efe 0x32426484c105f6 0x25fc52d40d3815e))) (q (q (w 0x32426480d31672 0x210c420851b015e 0x2ce204ec2fb013a 0x1cec42180af84b6) (w 0xebc064c2fb013a 0x1e0427785b081a7 0x1dbc2c7877f0e22 0x5bc12c87450b22)) (q (w 0x27439d838d071e 0xc06485b901a6 0xf9c03140c985f6 0x142c2f2814b0122) (w 0x148c11782170fc2 0x32440e824d03d2 0x18e17d809d0e76 0x1ad41f385b31085))))) (q (q (q (q (w 0x210a048c0630bba 0x196c42140c990e6 0x177406440d380c6 0x12a44f240c980c6) (w 0x280c3bf876f04f2 0x163c2c887450ea6 0xd4c19680030bd2 0x1e0c17d85b900c6)) (q (w 0x24403480c90b1a 0x17742d9409183ba 0x197c1fc40c980c6 0x1dbc13c83a7062a) (w 0x1d143a98a030efe 0x16343c1858f0b22 0x17a42dc80c90792 0x18c1a9832d0006))) (q (q (w 0x1622064c1dd05f6 0xd940c9884314a6 0x1cec17d806306c2 0x2440648117813a) (w 0x21f4069804e8123 0x1774117850b0a12 0x13e031809d0e76 0x45c3a98069116d)) (q (w 0xd9c19685e901a6 0x13c0ee816f06a6 0x20fa064c06305f6 0x3243a987330cd2) (w 0x77404881850e42 0xd9c19685e9009e 0x13e03182fb06a6 0xe4c0318365075d)))) (q (q (q (w 0x210a048c2fb009e 0xe4c048819315ee 0xd9404e873b009e 0x13e17d806306c2) (w 0x1d12048c55b0f05 0x100417d80030b62 0x32604a871102de 0x2bac58589510825)) (q (w 0x165c064876e81a7 0xe4c3bf809501a6 0x210c5858af712f6 0xd940278193022e) (w 0x18c1b0809d0e76 0x24cc2ef404f85f6 0x198430789728193 0x17a411681dd062a))) (q (q (w 0x64c514816f065a 0xd8404e873b06ca 0xbec2c8876f00c6 0x16343c1827900d2) (w 0x12040c340d3809e 0x2c3c4f185d90b76 0xd9c0698229039e 0x284c1b081931452)) (q (w 0x27439d806306ca 0x1d4c02782fb10fa 0x1d1417d806306a6 0x2592069c2fb0006) (w 0x1ccc390871d055e 0xc0c287450ea6 0xbec031835306ce 0x164406f876e822f)))))) (q (q (q (q (q (w 0x5262f48650827f 0x1d4a068c06f01a1 0xd4c196813f0292 0x8bc0ee8231032a) (w 0x16343c1811701a6 0xd940c98a290b22 0xbec027806306c2 0xc3a2809d0e76)) (q (w 0x27439d882505f6 0xbec031836106ca 0x2512031c841009f 0x28d44ec40d3809e) (w 0x25443e8a9e822f 0x18c00189b50a86 0x96c117822d003a 0x163c17d809d0e76))) (q (q (w 0x45c1d7414b80c6 0x52c1c983910f32 0xbec12d80630006 0x13c4a2809d0e76) (w 0xe441038a12809f 0x96c02780630726 0x45e04e873b05f6 0x27439d81e9009d)) (q (w 0x61e2c680628297 0x183c4b98a610291 0x17a413c83150cc2 0xbec12d804f03ba) (w 0x37c0b7809d0e76 0x1d4a083c117020e 0x16443b7810703e2 0xe3419681870f06)))) (q (q (q (w 0x96c027814b075e 0x34c04e873b05f6 0x20344f3404f80c6 0x1de4508819280c7) (w 0x1f5204ec1f1132e 0xdec43040d39582 0x1b3c27484050a66 0x34a083c04f0c26)) (q (w 0x5c2069c04f00fe 0x45e0b78763068e 0x1f220a4c04f10ad 0x15bc2a9414b809e) (w 0x173a0c3c04f0842 0x1a1449483db07ba 0xff401e807b0c0e 0x13c3ea868f07f2))) (q (q (w 0x129c28985ce807b 0xf3424841cf809e 0x46c1fb41d7823e 0x7a648183fa83b3) (w 0x70c13c82cb16c5 0x8a61288a6c842f 0xa22133c08111a1 0x13c1538279043e)) (q (w 0xa2641d878284db 0x1e0a157c5910111 0x16643c142b18866 0xa1614287828567) (w 0x1e0a17dc4c70f05 0x15943c142ff8ac2 0xc862b387828633 0xdf21c1c04f0705))))) (q (q (q (q (w 0x1514146437d809e 0xe262a2843c851b 0x16aa1d6c57f0f05 0x13c2d343af809e) (w 0xefe02785a8877b 0x14c21ebc5450875 0x13c29643dd809e 0xf9e02785d487cb)) (q (w 0x17421f4c04f0a5d 0x13c2e943f3809e 0x103e2a285a087ef 0x1e0a219c55d0f05) (w 0x13c1bf428b8516 0x10e6027853286ff 0x19ca21dc04f10a9 0x1514264443d809e))) (q (q (w 0x120e027867688ef 0x23e2242c5451219 0x13c30944a9809e 0x1326027862a898f) (w 0x235226ec04f0dfd 0x13c3ea44e1809e 0x13be02785ea89d3 0x1e0a27cc04f0af1)) (q (w 0x13c479450391ca 0x14762a2879e8a27 0x109a279c54509e5 0x151448a4427809e) (w 0x14b602789468a47 0x1e0a297c54512a1 0x13c4354437886e 0x3c62a280f08a63)))) (q (q (q (w 0x2852299c54513f9 0x13c2a9453b8a8a 0x154e2a289688aa3 0x28022adca170f05) (w 0x13c37b455d8a8a 0x158602789128abf 0x2c122b1c04f0df1 0x13c4e64565809e)) (q (w 0x15e60278b228acf 0x27a22bec04f0da5 0x13c4c0457f809e 0x1616027883c8b03) (w 0x2cf22c3c54512b1 0x151416e458d809e 0x16562a2875885bb 0x147a2b4c5690f05))) (q (q (w 0x1514301451f8a8a 0x166602787ac8b2f 0x1072259c5450965 0x13c30a441d8a8a) (w 0x169e2a289348b43 0x1fa22d4c04f1161 0x13c32245ab809e 0x16be02789c68b5b)) (q (w 0x1e0a2d8c04f15f1 0x151459545b3914a 0x173e02786b68b6b 0x26fa0c5c04f0315) (w 0x13c15345d18a8a 0x174e0278772854f 0x1bd2120c04f0481 0x13c18145d5809e)))))))))) (q (q (q (q (q (w 0x175e02788ea8607 0x27b22ecc04f14f1 0x151449b45e9809e 0x180e02786d68bd7) (w 0x1282309c54513fd 0x29143c144a18a8a 0x185e02788f48c2b 0x21fa315c04f0dd1)) (q (w 0x13c311463d809e 0x13602687828c47 0x2de231fc04f1519 0x2cfc3c14645809e) (w 0x196e4d187828ca3 0x282a32fc04f160d 0x1f743c14669809e 0x19de2a28ace8ce7))) (q (q (w 0x4f2229c54508a5 0x13c478413d809e 0x15164bf8782809f 0x1d6a064c0c90f05) (w 0x1d8a342c73d05a6 0x5fc0a246ab95fa 0x5fe406816c828b 0x7de1ee81f707d1)) (q (w 0x2e1a35ac2790905 0x5b2299c46f0a66 0x175c39d46b780f6 0xcb428883f28d83) (w 0x20a452183f28d87 0x1372369c56f0b7a 0xdba36bc97d0d36 0x208c2fa436f8416)))) (q (q (q (w 0x1dfa36dc7850ec6 0x1c4403887a705f6 0x2e1c3b786db0802 0x5cc39d85e10ada) (w 0x98c13082510416 0x149c15a891f046a 0x21da0b9c81f096e 0x2bac0c681911686)) (q (w 0xa4a0b9c173103e 0x149c0b985e50416 0x5cc2f282070512 0x21da0b9cb850a4e) (w 0x259c51a86db88ee 0x15f236ec1730fca 0x94439d807180e2 0x28fc3888afb046a))) (q (q (w 0x176c257877f129a 0x176e29386dd103e 0x11dc2ed871916a5 0x1b6a2edc58f02e6) (w 0x176c2f28a35040e 0x165a2edc1730a4e 0x154c1ad84771382 0x142236dc1730bb6)) (q (w 0x81c36d853d09b6 0x5cc2ed85530416 0xd6c2ae41738a4e 0x211c3ed453d8322) (w 0x98c59c45db82de 0xd9440345db8bb6 0x243a2edc5db06d6 0xdac293855b08ee))))) (q (q (q (q (w 0x156e47681730b1e 0x1b6e2ad836b0aa5 0x293236eca930ec5 0x17d453280530652) (w 0x1e1436e876305a6 0x8d45a1887705fe 0x6340c88b39161a 0x15b42ad85db02e6)) (q (w 0x149c1b586db0bc2 0x214455441c98392 0xd9413085270bca 0x2762130c1c902e6) (w 0x24120f3c18d03ce 0xbfe23b81730a6a 0x17921b2c8230861 0x13c451a8b7b10a2))) (q (q (w 0x1cc435f436b8a4e 0x208c218866b0cba 0x154c1968753056a 0x5cc0e4836b0a7a) (w 0x149c2ed826105fe 0xefc3d7837e84c3 0x81c14442ff85a6 0x984293829315f6)) (q (w 0x12fa103c261170a 0x17942f084550f7e 0x5cc29382070416 0x2b7415d41738392) (w 0x276c3ed41c9857a 0xda42798544840f 0x12e451f84b70a36 0x28a130c7db1222)))) (q (q (q (w 0x150a144c26300ba 0xa240c9826909f6 0x244451f803304c2 0x12e40b787db120e) (w 0xa4e3f683c284c3 0x19406081550166 0xd9c2ed891b02ee 0x240b784bb04c2)) (q (w 0xe7c019898880cb 0x213a059c26b147e 0x16944d48b830a36 0x14941f6854084c3) (w 0x9843a9436b84d6 0xa4c072876f0112 0x30c25787750f0a 0x9ac25181710166))) (w 0x5bc255836b00ce 0x1d142dc85db0012 0x19603288070006 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1581239),(16,102816082485383),(17,70125667467947568205463687),(30,37783433390978187007672338),(35,72845861093901949281116299),(36,111611974123661),(38,986406526431354994),(39,544759810475719256670713864234),(42,1062973769357050028),(49,2029367048982287794193),(50,1139543211708145697),(53,6936818045460960985222),(56,4501469454986541129745),(67,11678122127),(68,139102583791803),(72,16443531378),(75,10588822941716588077070),(78,102816082509966),(79,34759827421229969580310534),(87,1139543209829433519),(90,98416425255046),(94,64987511238522682488291475),(100,1139540462862155890),(101,121508115734677),(104,1504264404861640721),(105,67073363673114),(108,11437373171306787553299),(113,118477903405421912725274630),(119,1657393389933232205),(120,6899902034917157068915),(131,36876702119267168843997217),(138,119859250954267),(139,788225052746711073),(145,282277532887434866873424109578),(153,102265051635847),(154,869290946692645017),(155,981886983751221391),(157,114852565094406978030247963),(158,7627097171416228316218063256559649),(159,16710557719),(162,542279700448223087761007190156),(164,11806425149670160793647),(165,549501283926147120),(184,10470228001),(185,139104395567159),(187,10201727009),(190,105563317993505),(191,2029367048981885141006),(195,37783433413509930248003671),(196,986394433817034909),(197,1072075721242671580855396352014),(204,31131758528153741401669642),(209,108203325476538536287461383),(212,1080966727188471920),(214,1040428282691272873),(216,27918860410),(219,11142617126028152528934),(221,1035927981531652239),(223,6491138615640113003696900110884896),(226,277330306866150151540777033775),(227,1612345298024603689),(228,767611684168065468537604784168),(229,477898052143236709364678213654),(231,4612235521361185562701),(235,1558312547387064331),(236,104584702257708410690265107),(243,8486344547104082747565),(244,826971452515142071625730637838),(247,563016481593032760),(251,7464223873909382567510261274902572),(254,11585104777371481120794),(256,4132561616001103700008),(259,12147884065),(260,130304208887976),(263,136895842115635),(264,5111711971772808855189187672096916),(265,1080983769819512859),(267,52174673573275449809347382194481799214),(270,3288653839),(276,132502896615590),(277,788223404620783751),(281,93469629595694),(288,792356585258722879859044245536),(291,1842034374364004401),(293,33852284366665173325643792),(307,61057211016662830317445259),(310,302092128379910232181659844623),(311,1080969475833340048),(319,34456525915544702910005266),(320,72844680538322124993282214),(322,102816485367922),(323,4501298320400194076704),(324,72845455256526777952116872),(325,102816350888050),(326,819754100241612915),(327,9335115462422140510346),(329,547231159702156347152316678292),(334,127243722429311588778786836),(339,4501523500381562552346),(340,7969808679346279465096),(341,1288079525166833686),(342,544759813944144032382082695302),(343,139104932602043),(344,120410953375858),(345,1499250),(348,1139516821147680944),(353,11142342363015744405542),(354,139103724642491),(366,623994323835060315888745644088),(368,1116992773347090489),(369,1135039062660849834),(370,64986551913254707258335368),(371,65288746582760457151651976),(372,626446022704158281875865084041),(373,124259512213643),(377,9335174025160148033689),(381,15504007282),(383,36574286156377732552253472),(385,4169450593403546238990),(396,15235440754),(398,1085494515534741673),(400,15235178610),(416,1842040971433844776),(418,1139531114798768285),(419,869290946961080477),(420,37478951172067865624117276),(434,96723216019024289165705248),(439,9298023808194401697969),(440,1135039055748030576),(446,1441187618913452080),(447,1441187618913452064),(448,1441187618913386528),(449,1441187618644951072),(450,4611951758295341178894),(451,6899906538516784431238),(452,981901281160478835),(459,216059672625224),(465,27506272508045244336586758),(470,139104664330354),(471,1693419988130136120),(477,1288055334098911249),(478,1693419988130267224),(479,1693419988130267192),(481,66800678634040638034854036),(482,9298194947179332100238),(491,963886882650996851),(493,183624683593798),(494,1657386792527724592),(496,4575283467173063131176),(498,1657386792527921232),(499,14020088513050138345532),(500,1657386792527921200),(501,106115020071065),(505,14020088513050675347516),(506,138554573168781),(507,14020088513050675216444),(515,106114751733806),(516,1139531116342124698),(518,11437499272096353927190),(519,1117019165787865203),(520,16107872465),(522,16107839632),(523,13577348635934797389872),(526,8080637785668265795699),(527,4243161010154053894150),(530,8080642289268698595479),(531,517970588104065111),(534,1139531116678127770),(537,16443400306),(539,990912325082046578),(540,1657386792259289136),(541,67072356958222),(542,2398328957551801188366),(545,61479310125936853532365404653599686696),(548,7859263322892843270280),(549,455612715245090992391564951686),(552,14832836817),(553,9335169526510470766707),(555,74962256289190369471160367),(556,1139543210903175344),(560,626470505813202230350223360140),(561,1540287703315832914),(566,34154552733070276633559054),(571,15436898419),(576,136903761952921),(577,549469944556175382),(578,9335169523761758765171),(582,1558296054712647739),(585,792729753027223687),(592,8080637785666051260531),(596,4169450606598088638534),(597,10470162465),(598,3431499767861029175324),(601,9335169526510470668403),(606,138553297944777),(611,3383418),(612,3539066),(619,31435871654537908059422734),(620,13208332681419566800943),(622,3440762),(624,3407994),(628,3506298),(629,11585406552635603378226),(631,3473530),(634,1139543212379472041),(635,12618090917005437362198),(636,931043344219167655751412547668),(639,9150670557827942711496),(640,1135039062660833455),(641,1139540462795399282),(646,1581110),(649,67072356990998),(650,62476251402708055010567876863376916520),(654,8117553798412569755763),(655,12483256435),(657,9335169523761758806131),(660,1819518574713471015),(662,27716902971),(663,9335169526510537777267),(664,19647258394225192691040270),(665,8154433776309922652310),(668,102815478431790),(669,56826413437437135541125235),(674,1139540460714762354),(678,93696068076206599713513494),(680,549502933931933778),(683,1085463728873414795),(684,7505115541021876608069090694324274),(686,9335169523759611019379),(687,549472143847866394),(688,517963989893300238),(689,549474892694028320),(690,4611951761045328355370),(691,549465545972727846),(692,76171182059276399673557106),(693,1771099123350495215630),(698,63144820480378559020930836576309092412),(700,28991971419),(701,162181455118376),(702,4501469454986541129742),(703,67073363673110),(704,549472143847800858),(705,9335038905077034336289),(706,19647258394225192422604814),(707,6936818044912748806259),(708,139104396050608),(709,76473708738653579025809588),(710,517946946456313882),(714,138550948356211),(715,76473708761177622731669619),(716,50031738748950),(720,4501469454986473979918),(723,851280397144834163),(724,549489738181656602),(725,72544035498873866783416362),(726,34155991687194967395319822),(727,15975173128199684227086),(728,517964540790104090),(729,842273747041992818),(730,6936818046562150465651),(731,1396214296614469687),(737,14630740083),(743,549474892425592864),(744,1103481976277581939),(745,292764215570276366),(746,549495785294323734),(747,11806758476516061282336),(748,67071954305038),(749,139104395567137),(756,1134970331170340886),(757,6899902032168378056819),(758,563016481593196636),(759,846853145309220564801958363154),(760,563009333223759931),(761,4501550551669362327608),(763,11806425149670160719904),(764,213856219643910),(765,13651153631026661179442),(766,216055242899462),(767,218254266155014),(768,213308745809960),(769,549502933931802674),(770,222652312666118),(771,224851335921670),(772,4125806662055319176291429649892863425441529895),(773,3449143),(774,3837386685925720252463),(775,3514655),(776,3547451),(777,9334894774494520754291),(778,1139531664151781490),(779,549474892694093856),(780,3383583),(781,981886985562406939),(784,136343804387383),(785,50031738748942),(786,1425423),(787,16912957563),(788,20272045438437753409548827894585835526),(789,4888575750733743588933439448645688),(790,222654258888719),(791,869297542957056153),(792,3186983),(794,3186987),(795,1085468127255675049),(796,1819486138248028170),(797,4169256925423617785888),(798,1116992773347557426),(799,819738703252684826),(800,5756032705081943482383),(802,4501469457186034147339),(803,1017933375103951017),(804,3186995),(805,9335137993064728445102),(806,2990435),(807,1445703312900284454),(808,869297544567668850),(809,1085473624679514269),(812,3547447),(813,869297544567799922),(815,36874451373277652713791514),(817,139102986346675),(818,9150404784419448447030),(820,4501514496480909844512),(824,990912328974688403),(825,6899870498173819601010),(826,3547457),(827,950359589014364275),(828,3099395317538511470598),(829,3285347),(830,139104396001482),(831,1824024375511933004),(832,224307956056145),(834,8043618185731868467257),(835,65289410557456870878118033),(836,106115020226720),(838,3481935),(839,3514703),(842,3318099),(844,3383639),(845,3449175),(847,3514711),(850,3416411),(851,864786794154295318),(852,3514715),(853,9298239982625781833760),(854,139104395853993),(855,309521886523477860438751641665),(856,120410617634955),(857,121510666264731),(858,4501523500381629767702),(859,157231907782663),(862,3449191),(863,11585073225236054728730),(864,11806758416042317692960),(865,14020592953043184468084),(866,1085473625619144864),(869,1139531664017686696),(870,698098628870537230),(872,3481969),(873,7707625170971705306018316785516572),(875,4501523517975963557910),(876,3449203),(881,960732746783178471124440047654),(882,986394433816969373),(885,3449209),(886,3210111812980367835146),(887,869291496716894365),(893,3383631),(896,195164521971718),(897,309521886338902306919098548256),(898,186368428949510),(899,869298093518168209),(900,100065222246415),(901,8855274904080005603375),(902,11806479192865622130720),(905,8486322008206566809616),(907,129757070311563),(908,132506319282349),(910,117659959230487),(911,981884784526180375),(915,139100906021032),(916,157233317150742),(919,869295894494969993),(924,9150404801458388541468),(928,1139516820946329760),(942,1135026965348057115),(950,981902378725490711),(952,1121499673859096746),(956,102816082632846),(965,1932092074401251350),(968,37783396483980339681173563),(971,1121528811319722141),(974,132506319429812),(976,1360149213027319825),(977,2629919),(980,136354877808745),(981,13208413754460270542886),(984,69520318997287688699502634),(985,12482994203),(986,119311441690777),(987,3383599),(988,13872496542763753201752),(989,1035947773545725979),(990,11437499272096421175318),(992,3481959),(993,4501550553319300980824),(994,119311240405195),(995,139102985822317),(997,3547423),(998,9335151512111961055408),(999,102816082608270),(1000,11142297321521979711530),(1001,11806425149669892284448),(1003,1292558934397468686),(1005,12886081569),(1007,11437526296992653131814),(1009,1771099123350495248398),(1011,2629947),(1013,139104396050640),(1014,106115288629401),(1015,1288149344155197472),(1016,1085473625417785504),(1017,2744623),(1019,120407060603014),(1020,138553096355963),(1021,3416379),(1023,157233317101590),(1024,102814874558598),(1025,9335174027361318961352),(1026,1139531664957218976),(1027,12886179873),(1028,3481903),(1029,309521584070535900715876286496),(1031,2066283060076048810006),(1032,3210102802481504583694),(1033,3247018808625516986390),(1034,2547999),(1035,17833685210871661313736710),(1036,3547439),(1037,1085463728604979342),(1038,1139516820342284448),(1039,139103053766856),(1040,3416445),(1041,136352328237113),(1044,14020088512500852293692),(1045,7121294494498366398617),(1046,7121253952754528780334),(1047,1139516821147631770),(1048,8043627195683057139855),(1049,103366643826827),(1050,869298093719527577),(1051,1139543210433405103),(1052,2066283055127843782678),(1058,1085473625619161248),(1060,65289927079803932852248712),(1061,14631010331),(1062,1771099121151471960078),(1065,1035930179346415643),(1069,8080646800016091431062),(1070,8486484158686758821927),(1071,65289669010057027776749704),(1073,102816753819802),(1074,58337054090517623562469515),(1075,1918659564040838266886),(1076,869298093920813089),(1078,828762947891413043),(1079,1121502421430042769),(1080,15167873163),(1081,1085497266260017296),(1082,15167774859),(1083,139104396001450),(1085,139104597450972),(1086,2040035),(1089,986406529451647123),(1090,304552896922633806013477945366),(1091,7933045819780329840787),(1092,990912328639144083),(1093,139104060407989),(1094,869298094189404320),(1096,9150634504838647824564),(1097,562985691509047338),(1098,1085497268072218825),(1099,65289410570967669760229511),(1100,1612416766616289350),(1102,3800421137435416854545),(1104,11409399883),(1108,139102919434394),(1111,562985691509030944),(1113,1859799),(1114,3357685765020355543046),(1118,869298094524833945),(1119,27506272503542194532073478),(1121,134702725243050),(1123,7933050323380293140618),(1124,139103389311181),(1125,76169411027715291604025498),(1129,869295894494912657),(1131,869297544769020057),(1132,1950088878576943126),(1133,1288077325875019802),(1134,13208413754460270772294),(1135,56826413324833400894414988),(1137,1396163716999209010),(1139,129757540466892),(1140,1139543212379463849),(1142,1139543211641249949),(1143,157232310468625),(1147,106113609998393),(1149,15167496267),(1151,1135039062661112010),(1152,792729753094414482),(1154,1139543212044271820),(1155,12886147105),(1157,139104395952309),(1159,1139543212044296410),(1160,139103053611165),(1163,4132561606655254822952),(1164,1085473625619013777),(1166,129757540466889),(1168,1085495067505336465),(1169,132506319544525),(1170,869298643475431581),(1171,1085473625417654417),(1173,1135039062660710570),(1174,139104395952245),(1176,1139516821147566234),(1180,139104395927753),(1181,8855473083357954695207),(1184,27506272508045244403736594),(1185,106115422855322),(1188,121510733349021),(1189,1918668573440794230794),(1191,1540294300318351379),(1193,1139540462862344349),(1194,8486322025807343886504),(1197,869297543762387097),(1198,139102986281117),(1199,65288783422205408773849233),(1200,129757540073547),(1201,1121528814205796521),(1206,986399382491603098),(1207,64383048328715367900954771),(1209,1288077325875019790),(1210,534852967607865303783185719431),(1211,1139516820946133137),(1212,9334921798840191492241),(1214,12618090910408166268950),(1218,113648177709826069652488308),(1219,2140056523923073073162),(1221,102816284008602),(1222,1135009372893569078),(1223,224854087524358),(1224,11806479223652350337056),(1225,1747432393037717551),(1226,1819489987075645487),(1227,102816485294234),(1228,869298093652418713),(1229,66496823744058005826723980),(1230,103366643802266),(1231,31131869222130632009891854),(1232,120960977551507),(1234,1017933375103950986),(1235,869291496448458905),(1236,106114214731921),(1237,869298094323531929),(1238,117657945710681),(1239,106114483200145),(1240,869295895300276381),(1241,106115557032093),(1242,8597218666330316988586),(1243,103366643761299),(1245,977399328853729337),(1250,1040434330005020807),(1252,65288783381671362860073107),(1255,11437499272096421175334),(1256,1594328697606103079),(1257,9866182799),(1258,1017933926067683482),(1259,9298240001317547622554),(1260,8486322025807343861928),(1262,126447528566823),(1263,11585118260682304167978),(1265,15168282794),(1266,1504258906229702670),(1269,126456051392551),(1272,7674710322558048206881),(1273,3209985700644520198158),(1274,28724166778),(1275,164378196393990),(1276,85221816000646),(1277,106115422871725),(1281,16107307089),(1282,986399381686542483),(1283,1035945574924869696),(1284,102816753819818),(1286,139103389049005),(1287,139103388950701),(1292,435806883542358030672054009992),(1293,869297544769216672),(1294,3357699280217485934598),(1296,1139513522210095274),(1297,124258371461295),(1298,842274846889312426),(1299,1139531115805499549),(1301,132504708554922),(1302,132506319184045),(1303,120960977182859),(1304,129757540212911),(1305,1139531114798727325),(1307,1139547610761617589),(1308,2951812344557387202574),(1310,139104597450940),(1311,132505379938449),(1315,120410147537030),(1316,1121502422637977753),(1317,136353804386393),(1318,14631256187),(1319,183623811121199),(1320,1139516820946280621),(1323,896308694488260742),(1325,132504104632497),(1327,65288783476248604570755208),(1328,96768767614991),(1329,27381350499),(1331,74962293209700666021634190),(1332,36874635840718940101935126),(1333,6494042137349443420294),(1335,8080516178031825715357),(1336,12618554848791562485782),(1338,103366643810479),(1339,981870491076845706),(1341,106115557187752),(1344,842273747646120104),(1345,4482848325663525781442146834940040),(1346,13872496542763753201720),(1347,15090724712026558668814),(1348,1139547611097170101),(1349,1085463728873414798),(1351,8117432186925086769185),(1353,4501550525277861707808),(1354,1139531665628430507),(1355,9150666030035837517881),(1356,1135039062660751530),(1357,563016481593065532),(1358,1040437628540108969),(1360,8080516174183870578843),(1361,1139513522210095258),(1362,235850210787342),(1363,846779546028318867),(1365,1139543212044271796),(1366,118210923389062),(1367,1139516821281800360),(1369,1139516821147631786),(1371,9150620988537844391975),(1372,183623408468015),(1373,1504258906229653551),(1374,1396163716999208998),(1375,6125438744705404038538038238920710),(1377,96718677800160054364004384),(1378,166029477404710),(1379,132505849667754),(1380,14430060714),(1381,968358042658816138),(1382,118207768879242),(1384,216198623187435542),(1385,1504281447962853390),(1386,869298093920878737),(1387,869297544030847121),(1388,1292580925569687590),(1389,846779546430816403),(1391,869295894964731965),(1392,213858971246598),(1393,8080525187430506422427),(1394,132503232192687),(1395,106114617417881),(1396,213858702778378),(1397,139104395796656),(1398,58337496888945382551404692),(1399,64987289796530653948436616),(1400,16913219707),(1401,1010262439420710375717817466898),(1407,9335137993066674520209),(1408,767614100285683728870908674075),(1409,2176950012070290743302),(1413,139104395854000),(1415,16712040618),(1416,139104060121269),(1417,76473745654671269923790993),(1418,1085497268072161425),(1420,7121289988149154676881),(1421,1139540460647653546),(1423,1139543212044017839),(1424,4501514496481178279968),(1426,121510062260368),(1427,304569822068593865957528829974),(1430,119857237680263),(1432,119859250946183),(1434,8855274888140710928435),(1435,65288746528717261354746001),(1436,139104395690160),(1437,36876702119254523252170784),(1441,98967926169768),(1442,1035927976699158551),(1443,96218610008097),(1444,86447494243346117275418638),(1445,1080963428250927248),(1447,1080990361923018823),(1448,869295894964707473),(1449,16711630971),(1450,91282754799923772919242790),(1451,869295894763380881),(1452,614090803521092526210875400239),(1453,9335137993064527020204),(1454,3800425643783286423577),(1456,124258371461259),(1458,14905478146905801613352),(1461,9335156003616557957274),(1462,7121285486749087408281),(1463,103366643810350),(1464,990912328303599773),(1467,1121502422638174368),(1470,102816283836462),(1471,72846525437937515333279914),(1473,1892466),(1474,2039922),(1475,1761394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570233,get4 s2570233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176c0b887ed0725 0x5bc40384ab04d6 0x2ce1358b3880cf 0xd9c0b787ed071d) (w 0x5da061c5db00ce 0x30c03383670166 0x16456581028167 0x200409b40c3829e)) (q (w 0x314154815501d2 0x1184134819306d2 0xa2425b80c313e2 0x28fc0b789070066) (w 0x12ec032839f0fb6 0x30e05980670972 0x2c4407985370045 0x64c17382a914be))) (q (q (w 0xcc144806504d2 0x2a011c16f00ce 0x53c02c81030036 0x30c01189f10142) (w 0x28fc483803302de 0x12ec032839f0fb6 0x24e405980670972 0x19c25d84b9073e)) (q (w 0x19613685d88047 0xd9c09088690e76 0x241c3ba851f0ea6 0x166c4f54067896e) (w 0xb24059c659057e 0x170c067838f0992 0x21a439d8745096e 0x5c4483800306ce)))) (q (q (q (w 0x19a061c72102de 0x1d1406180890e3a 0x19e0b889070006 0x2b5440e8135155d) (w 0x65c11f82248187 0x4de0b18ae90c02 0xcec19b81e100ca 0x13242c682a71032)) (q (w 0x1d4c08980c30e76 0xc3a287810a3e 0x88a130c16f12f2 0xc2414b834b03fe) (w 0x130c294855484db 0x9b418a81df0513 0x67430286b90cce 0x4740b08119033e))) (q (q (w 0x9e403284830582 0x132430886591032 0x9b62e284dd0db2 0xa6c4e789d10aa9) (w 0x181409b86b9052e 0x163415381df03c2 0x9b406d80d502be 0x137440c86590db2)) (q (w 0x9b613c85c50992 0x1cdc13680c30e75 0xdd42e482610e5a 0x5bc4bc80030e8a) (w 0x19c011880704c3 0x177444440678956 0xecc1d284d28537 0xa8c058828c85cf))))) (q (q (q (q (w 0x402058c32502b2 0x2714005402d805a 0xcee169837e866f 0xd2e264867506f9) (w 0xda6261864d0a2d 0x16342d885cd0c05 0xdae13c84210b7a 0x1c21bec5c30dad)) (q (w 0xd441c84071848a 0xe963c584e8848b 0x1d4a1d9c18102ad 0x1d140cf82c104f2) (w 0x170c26e860b0efe 0x1423580f28863 0x1cbc08544558006 0x3fc0c0872e88c3))) (q (q (w 0x11ae001800501da 0x16c0c981811361 0x3fc23589b302aa 0xc00280ed0302) (w 0x42c43287ec81ff 0x14076818101fe 0x10c207fc4550006 0x2e1c4a1810b8b36)) (q (w 0x21c02b83d50006 0x16c1028b570e76 0x15e0c0838b049a 0x28ba043c005148d) (w 0x10941e3414f829e 0x53c0ad8949082a 0x75438380fb010e 0x3f41c580c50326)))) (q (q (q (w 0xc9c08540878302 0x132440c822303ba 0x2e1c06680030b86 0x94c39d807f010e) (w 0xe2c11a80570326 0x11540c080f3019a 0x3b407f80c501fa 0x1fe202bc003000a)) (q (w 0xaac5aa4087945e 0x1324385860f1032 0x1dfc2be819f09d2 0x21c51787450b36) (w 0x334001873b00fe 0x3cc09a835106ce 0xc00280ed0302 0x3fc02b81511366))) (q (q (w 0x3f402b89b311a6 0xc00280ed01fe 0x50c3f6846080af 0x21e0c083631366) (w 0x3345c385c30bb1 0x3cc02b812b021a 0x20d2079c003000a 0x3ca07dc22f049a)) (q (w 0x21c07d873b00fe 0x115402b804b00a2 0x12e001800501da 0x15e0c082f50fe1) (w 0x28aa043c9b31179 0x16c0aa805300a2 0x26cc04380fd0fda 0x3b40c0804b00ae)))))) (q (q (q (q (q (w 0x1ad2025c003000a 0x15bc3c340518a3e 0x248c2e14053877e 0xe3c1298aae80af) (w 0x249202dca510726 0xd1c1c9838f04a6 0x1c440378ad2810f 0x1ccc089863e81db)) (q (w 0x5bc0018183030a 0x2ac382842a81e7 0xe9c2ea83a5087e 0x10ec289803900f6) (w 0xde42db83248157 0x208c47140fb865a 0x3fe0f483fc81fb 0x19a085c6bd09b9))) (q (q (w 0x7ec4c34067896e 0xe1c097800a829f 0x147c0a8c1af05d6 0x7562e184cb08ee) (w 0xe9c1c388070d99 0xc0c501876f0106 0x14441e48069046a 0x167c3e78a33045a)) (q (w 0x7c42808a311446 0x170c17581d50a3e 0xc26584770a56 0x1e1c044876283ab) (w 0xc0e3038af283d3 0xe1e03a811f02d1 0x15021fec35515b5 0x33c2894415947e)))) (q (q (q (w 0x1e8c1bf44258e42 0x16f43c3442b82ce 0x10fe0f885ea8863 0x5e60bc82d1101d) (w 0x11bc28284970bd5 0x10c41cd83ab090a 0x189222ac5c30ce2 0x231c23780250f9e)) (q (w 0x167c1e8806908aa 0x147c338800b0b22 0x1b2c51040258b86 0x141431287790326) (w 0x164403480250a46 0x147c2cd8477141a 0x10fc31240258862 0x1de40dc43d1800e))) (q (q (w 0xf4403f873b0f9e 0x9424a859f00d2 0x962e1851f0b36 0x2c51181b308ed) (w 0x170c44186250f9e 0x96034851f004a 0x2c097898b0c49 0x147c01285c3016a)) (q (w 0x6e6331828c816b 0x9405a80210c49 0x2b22012c5c50ea6 0x941ea862503e6) (w 0x12542f240258b86 0xf46217896e816b 0x185a0c6c18d12a9 0x131c33585f7152e))))) (q (q (q (q (w 0x132403f85ae887f 0x17e2230c24308ab 0x2ba203bc07d00ee 0x1dc11380d3007e) (w 0x2a4c05482951326 0x1e4c54b82bf0576 0x182c23087491276 0x10fc277880909ba)) (q (w 0x243c485407d86ea 0x11ae0fa8876852b 0x124401c83db0cf1 0x11cc45a85610916) (w 0x135201cc42108ea 0xa54555410b8216 0x1a4086809c852b 0x59a257c97311b6))) (q (q (w 0x5e215ec2bd102a 0x1a3c4fa4179819e 0x7b42c344b9949e 0x8d429844bb86b2) (w 0x134e36384ec897f 0x10ea276c07f0b41 0xc52278c07f01be 0x13ac1c544f3865a)) (q (w 0x1a3c07f44eb845a 0x1e8c4b944fb89d2 0xd4453a45178676 0x12e004804a8a47) (w 0x12ea1bec48706f9 0x16442c544bb8322 0x149e18482228a4b 0x1272294c1130b01)))) (q (q (q (w 0x170c26345358562 0xb4c2a683ae8a6f 0xe9c42981688a7b 0xb24436454187fe) (w 0xc5a2a6c37f062e 0x102a18bc315007e 0x13a2205c3970d26 0x1c5a2a9c3a7154a)) (q (w 0x2cd43a441f383e6 0x7c60f8873a8ab7 0xcea2b0c51b14cd 0xaea2c5c6bf0fce) (w 0xe3411682c9032a 0x1afc18d832d03ba 0xc6e13c86570cc2 0x1322071c5fd01c5))) (q (q (w 0x9545a345a58b5e 0xff61fe800a8b6f 0xaa607480290551 0xb022dcc60b09b9) (w 0x196413c89cf01ee 0x163447b848281ef 0xc0402845cd84f2 0xce40f081368bb7)) (q (w 0x13242c682a71032 0x1d141ba826d00ca 0xcf42c641378006 0x1d141ba826d026e) (w 0x5bc34441378006 0x176c16480868bbb 0x33c2918753170e 0x5bc0bb817104b2))))))) (q (q (q (q (q (q (w 0x21e39080030e8a 0x2492291c07f0bb1 0x13222f0c38b16ae 0xe4a2fac9eb11b2) (w 0x176c5c3462582de 0x18fc12287528c7f 0x5bc06786250592 0x189639080030e8a)) (q (w 0x1640aa82a31065 0x64c40083fd06be 0x15e21fec25f04ca 0x18f2059c7750166) (w 0x14ec13889770862 0xc0598189025a 0x1c843c282d9019e 0x2ddc1fe8b87000e))) (q (q (w 0x99439d819306be 0x18fc3a940b384be 0x2b840ef860086bf 0x9b413c81370aca) (w 0x4de001874506ea 0x4dc264819d01ed 0xb543c28b53170a 0x1c84001874505b2)) (q (w 0xa44043873b0f02 0x33c059835f0ea6 0x9ac132825f0326 0x1d140b781390c4a) (w 0x5c404387210006 0x2ba42ec408782ee 0x3de4d481928167 0x4de04383eb135e)))) (q (q (q (w 0x21c0b787071631 0x64c4d4808685ab 0x1d4c089858c85b3 0x1d1416c834f0e66) (w 0xb5419681370006 0xbbc49342d5970e 0xb5216cc08705aa 0x2e0c3d4434f8bba)) (q (w 0x144426386cf07d2 0xd8413085450b22 0x20645624261810e 0x1e1c19f84c90cbe) (w 0x1ccc3a9811304c2 0x8d416a80030e8a 0x1cec09b82d90f02 0x189a09bc34f04b2))) (q (q (w 0xbbc0b781370e82 0xbbc50d808705aa 0x4de043816f05aa 0x6743008ae10165) (w 0x8940f081df032e 0x2ce26488190446 0x4dc25583eb010d 0x1fb4016819283c3)) (q (w 0x12c005402d81d2 0x4dc255808701ca 0x98641584aa8097 0xb4598820d0489) (w 0x4040e9838a85ab 0x295c44342d985ea 0xb640c9806115de 0xb54025800b0172))))) (q (q (q (q (w 0x5bc0ac815d008a 0x78409b84ab010e 0x26cc17a872e808b 0x21c09b84ab008a) (w 0x98408042d582de 0xd8c016804b05aa 0x12ac043816f008a 0x12aa022c1e1026e)) (q (w 0x1244b642d58fee 0x40401a82d50766 0xb402582610896 0x12ac043816f06c6) (w 0xd602281e1026e 0xbc00c885b073d 0xb403087b50206 0x5640ae82d501d2))) (q (q (w 0x21c0b78045006a 0x660f081370956 0xbe23e80e9112d 0x9841c88aed0fd9) (w 0xbc02582d50786 0x21c0b78949096a 0x640f081370956 0x149410a8292806b)) (q (w 0xee41b3853302aa 0xe641cd847d097a 0x2e1c4148786808b 0x1e1426386f30946) (w 0x2db4196847f0ff2 0xbd416c81d3020a 0x5bc02280371222 0x78409b84ab010e)))) (q (q (q (w 0xde02580350032 0xb245c381ef0f0d 0x1e1423e891108e2 0x12ac00c810305f2) (w 0x5bc02580370202 0x2e1a01bc087026e 0x8340aa8b310976 0xb41b180350006)) (q (w 0x4dc255816f03c2 0x1dfa022c087006e 0x131c373859b150a 0x16fc3c08b870ade) (w 0x1e1c01a82c90eea 0x1e1400c802f1222 0xd8c022838b05f2 0x12ac0f08037005a))) (q (q (w 0x12609b808702de 0x15bc0248b250c55 0xbe43c28b870b86 0x1e1c022838b0592) (w 0xb401783631222 0x642518035006e 0x4dc255808702de 0x269c0c9401983c2)) (q (w 0x784043816f14b6 0x78452d816f0dde 0x22f2016c1370956 0xa72017c19306c6) (w 0xb3413985770672 0xd63a980b309ba 0x4dc25581e1005d 0x1b401a402f810e)))))) (q (q (q (q (q (w 0x189c3c282350e22 0xc3a283930b92 0x235c00c80bf0b22 0x4d439d81370956) (w 0xbe0b78087005e 0x22cc1c889991531 0x9842e4802d02de 0x7842558087005e)) (q (w 0x32c402402f826e 0xd64ad81930c5e 0x4e41ba826d170d 0xbc3c380350ea6) (w 0x21c25581e10032 0x4dc001874502de 0x20b200cc02d0f02 0x5bc00c873b168e))) (q (q (w 0x6609b802f03c2 0x4241e385911121 0x11f42cf83ab0552 0x1f6c07489490052) (w 0x640b78907100e 0x77445989e2805b 0x147c26488190446 0x8d40348b87025a)) (q (w 0x26c041873b0146 0x5bc40387b500be 0x643ed89070052 0x645b88806805f) (w 0xd4454836e806b 0xbc0a2815b018a 0x5bc3da805f0146 0x1f6c0148807005a)))) (q (q (q (w 0x217a016c019120e 0x1741cf81930756 0x167c17e402f80be 0xd6051859103a2) (w 0x40c08480c7005e 0x3a4014802d0552 0x5bc48388070fb6 0xd4084402d8032)) (q (w 0x640b780290552 0x241c00c87db01d2 0x6448340358032 0x40c063802e806f) (w 0x1f6c01482a90212 0x5bc01a803701d2 0xbe00c88070032 0x1dfc3a285c30af9))) (q (q (w 0x1cec2cd859f170e 0x28c0348083046a 0x1f6c014805f0136 0x640b787b5100e) (w 0x64483802f005a 0xbe00c87da805b 0x640178029120d 0x90c01285ac805f)) (q (w 0x1cec3b1819f16b2 0xbf427281d10926 0x2e1c2c887450f0a 0x42415484010b3e) (w 0x31c51f859b0efe 0xbc0b780e90206 0x643ed8807120e 0x31c51f8781005a))))) (q (q (q (q (w 0xbc0b780e90206 0x643ed8807120e 0x22cc283402f805a 0x11ec3da83ef0f8a) (w 0x640168907005e 0x10d4093849a805b 0xbc517800a805f 0xbe00c8807005a)) (q (w 0xa641bd80b30e75 0x7741fb805104ce 0x224c379816102be 0xcd413c852d0abe) (w 0x1f6c3a988070ec6 0x90c3b140358032 0xb401a800a808b 0xd42cf8744806b))) (q (q (w 0x4ac0178b870946 0x64403802d0016 0x25243da8686806b 0x12d401a80e50182) (w 0x1f6c4038907005e 0x160c3c3402f8032 0x644038435024e 0x1e1c25b849e806b)) (q (w 0xbc01a800b0256 0xbe00c8807005a 0xbc0168035148d 0x25240198aee8093) (w 0xa84108404b896a 0x10d405e804b02b2 0x5bc1ea800b0182 0x1f6c4038907005a)))) (q (q (q (w 0x1243fb85c90032 0xb400c8807005e 0x16341bc85da805f 0xfc44cd83888093) (w 0xba2025c39d07da 0x2ab2030c8490172 0xe22036c3b7005a 0xb72025c04b0172)) (q (w 0x2e1c3a2848505a6 0x1e14238859f0b36 0x1f6c51f845108fe 0x241c3da83ef08f6) (w 0x20440d40878032 0x1f7c0ca819f0e76 0x166c2c8877f0f0a 0x2e1c13c84c90cb2))) (q (q (w 0x643ed859f0e8a 0x11bc06680508103 0x10443c2838905a6 0x1d140178b870b22) (w 0xb400580810b3e 0x2063a9806d010e 0x2e1c217804b073d 0x394424846f0066)) (q (w 0x5bc03680870102 0x1f6c4038907005e 0x12e00c87630032 0x1b62b786af0ec5) (w 0xf4c0058acd1391 0x1b4288850711ce 0x5bc2728a850592 0x201c23b8037005a)))))))) (q (q (q (q (q (q (q (w 0x1dfc01785370dce 0x1b600c87850ade 0x1d8a040c91d09fd 0x21e2b783f3066a) (w 0x12c03680810f01 0x1e1c043851108ee 0xbc3c285370de6 0x152036c0190ea6)) (q (w 0x1e0429f825d04c6 0x11c41de87c309c6 0x1f6c23b804b00da 0x1bcc04385110ade) (w 0x14dc37387870f0a 0x643a9802f0efe 0xec4030846e8097 0xf4c1cc800b159a))) (q (q (w 0xb40b7850711ce 0x15600c87db100e 0x111c23c83970d45 0x100c20285f3077e) (w 0x105c1f2876306f6 0x116c27280550a22 0x1b3c3c2847701ea 0x12c3bf85370dce)) (q (w 0x1e0401780370032 0x8c297890480ab 0x1484242406188ee 0x11ec23e87b51222) (w 0x201c025806100aa 0x2e1c01b802f0032 0x1cea017c59b0b22 0x97439d40378aae)))) (q (q (q (w 0xd4026800a8097 0x201c3a98a4d0b82 0xb400c802f0a3e 0x3141aa8154805f) (w 0x1361468328806b 0x2c09481eb00d6 0x64402e835911be 0x241c017802d02de)) (q (w 0x2e1c00c87db100e 0xd42cf804c80ab 0x1d8a02ec16f005e 0x167c23881ef1376) (w 0x241c5c3847f0f0a 0x201c017835d0f0e 0x17ac5c340618032 0x6440381290012))) (q (q (w 0x3ac59b406b805e 0x1f6c02a819300d6 0x1840b78019120e 0xd45c3800900ba) (w 0xbc48388070252 0xbc0fa801902de 0xb940e88a828013 0xd40ab81930062)) (q (w 0x2c09280e50182 0xbc016816f0012 0x643ed8807120e 0xa0c1e8400980aa) (w 0x1a1c018839f0326 0x2bbc09280e50182 0x16402f800b0f6a 0x201c3ed80550012))))) (q (q (q (q (w 0xb400c816f120e 0x90c2d24009805e 0x77c15b83148033 0x62c03b86010dc6) (w 0xdec16782cb06f2 0x1a0c1e7402d9032 0x704110402f8bfe 0x94439d40358386)) (q (w 0x1664fd873a80ab 0x1cea02ec4c11131 0x83c160405f8ef2 0x1dea030c19f09b2) (w 0x12dc399406b92fa 0x1de17d829480db 0x12ba040c4af0e75 0x1cea059c5d70f46))) (q (q (w 0x298c173409d813a 0x119205cca1d0c0e 0x1bac305869b0a7a 0x2fe0ea873a817b) (w 0x632062c5d50efd 0x1dd2063c003049a 0xddc10b40cb8f66 0x1762074c7bd01cb)) (q (w 0x18cc2fe8075023a 0x1ef416082d7034a 0x3ae264865904f2 0x1ae34d80bd00d5) (w 0xa1a07ac0df0819 0x1d4c3a280df01d2 0x196427087fb0ec6 0x9440f340e98992)))) (q (q (q (w 0x22bc072870c8207 0x13843fd84c70cd6 0x41606f874481cb 0x4de08a876f0a26) (w 0x10520a2c24f0319 0xa641f9415584ba 0x56e2bd81c882af 0x13120aecad912e5)) (q (w 0x16741b2418b8e02 0x201c2e184c90cea 0x1fe45c38136831b 0x16740c6880700ee) (w 0x23b4445819280ef 0x6362cd876e826f 0x23a409b84a30b62 0x1dc06581378a36))) (q (q (w 0x1d1456187868323 0x6443b187530f0a 0x16742e184c90cea 0x1442cd876c8323) (w 0x1d843bd874305a6 0x6462ce81910ea2 0x21c0c381fd06d1 0x12441e581370f0e)) (q (w 0x1d4c3c284210242 0x644004876f0eea 0x1fec03b852b0996 0x170c0d888210d4a) (w 0x1cec06580d280ef 0x1e1a043c5c300ee 0x130c0c38551125a 0x37425186070d76)))))) (q (q (q (q (q (w 0x764155848d03ae 0x1dbc3a987850842 0x1a9426580870012 0x13a434f860f0362) (w 0x1dd42e180770e76 0xcb425f40779706 0x4de19a858a810f 0x37c0c3cb870edd)) (q (w 0x1d412486288323 0xcc406d86231526 0x1e0413c858b057a 0x4843a288230f0a) (w 0x16742e180770ea6 0x37c02440778eea 0x1d4c065859d0e8a 0x12603b80090ede))) (q (q (w 0x9e42c683790905 0x2e0c024876280ef 0xe7c5b587cc8093 0x6962598b3915d6) (w 0x16740d8c8230b9d 0x21cc11a87530b8a 0x70602484b30a36 0x1b4a0e4c9f703c5)) (q (w 0x19b422283b51042 0x202c38182ff03a7 0x15bc13c8ac3070a 0x1d14411806f066a) (w 0x17143c287110f0e 0x12424387530382 0x136c507406f8b3a 0x97447485890326)))) (q (q (q (w 0x127408680d30e76 0xe7c43d890b089a 0x12cc28d8b15103e 0x44c0e941c18b8a) (w 0x2b0c40582ff0e06 0x208c19a856f026e 0x7043c287870e8a 0x167403787530b8a)) (q (w 0x56a024c049090e 0xa1c198832f0492 0x208c13c8b3b0676 0x19ac32c859d0e8a) (w 0x1e043c2852d0992 0x132c02487530b8a 0x69c01f82268093 0x1260248b8280df))) (q (q (w 0x121205ec0df0179 0x1243b141378a36 0x208c06f80508093 0x1dbc2ce80518e8a) (w 0x12602480090ea6 0x2e0a0adc0290891 0x1443b740498092 0x5aa028c0090ea6)) (q (w 0xc34160416b81b6 0x12423b8294834f 0x97432085628383 0x15040348a67046a) (w 0x124274860f0d1e 0x171428d85070792 0x11dc2cb859f0ede 0x124c00541d38092))))) (q (q (q (q (w 0x102412b8413024e 0xe6c226819309fe 0x12dc09b887b1216 0x7cc51684b303a6) (w 0x12423b85970a36 0x74e1998528824f 0xcb4204810d0b01 0x4dc43d85e5089a)) (q (w 0x49c0e9872b096e 0x21dc0ee87530b8a 0x70402484770a36 0x4cc156836c824f) (w 0x2ce44398a3f092a 0x114c28d8b0b034a 0x4cc11a81b08267 0x49c0b988c9056a))) (q (q (w 0x141c14a859703e6 0x171402484770a36 0x15b402741338ea6 0x171409984b710f6) (w 0x21dc14a81dd0ea6 0x13e093804908ee 0x108423183a70071 0x6fc4a5412781ae)) (q (w 0xa9c549857303f2 0x1dbc2cf8745130a 0x16641c3807b024e 0x1e143bf87ef0c46) (w 0x19ac02787750196 0x1a3c30784c70dce 0x182c27486a90d3e 0x1d4c02485c309ba)))) (q (q (q (w 0xe940b28552824f 0x102424f84190792 0x4340898733096e 0x100c28c4133874e) (w 0x52c20b83310d92 0x1d410e854d0bf2 0x144c0b480cd01ba 0x253c3d581950266)) (q (w 0x17242cf876f074e 0x1b3c335877f09ca 0x1a7c30787530a5a 0x184426e86bd09d2) (w 0xf9209bc51f0992 0x179c12385110d02 0x15b42b98571065a 0x2614549833b096e))) (q (q (w 0x147c09b874506ca 0x49c3c2877f09ca 0x1b3c335804f0f02 0x1243a9852d0dce) (w 0x49e2cf876e809f 0xfdc1f982df0401 0xcd438688af1322 0x1d4c3c287870ade)) (q (w 0x1654263866b0de6 0x49a09bc52b009e 0x92422282db0a2a 0x2a6c30b87450dce) (w 0x1abc17f84c7115e 0x15bc3e184e5066a 0x1e143bf87810f0e 0x165402481370ea6))))))) (q (q (q (q (q (q (w 0x80c1f0404f809e 0xb7c1bb84170872 0x1d8a093c4e505b6 0x66c3ef404f809e) (w 0xcbc18280db1606 0xb4c19d8a6903fe 0x182c263866b1526 0xacc30d413789ba)) (q (w 0x4843bd8777026e 0x4de02780490ea6 0x1cca055c0df0155 0x37c534414b8812) (w 0xacc0d8c8230e8a 0x13c0a582b10ede 0x1d4c3c38113021a 0x13c5c34137826e))) (q (q (w 0x1db43428884837f 0xc2c0df82b30c36 0x13c3a985c70622 0x13c15941bf826e) (w 0x74e0c888848383 0x74a0eac7390e56 0x74e3cd898d05a6 0x1e140828b270e89)) (q (w 0x74c25b85350ede 0xc4418581c103aa 0x4dc0df87530226 0x1d1209bc04f021a) (w 0x183c5c3876f11b6 0x13c15981bf89d2 0x1743f541d3826e 0xc1c15e405d852a)))) (q (q (q (w 0x61a0eac8230856 0x7543a241e1820a 0x2e1c3b781050ea6 0x13c0e081d3026e) (w 0x20e041873a820b 0xffc1ec8041005d 0x74e06e813793ca 0x17045c381b10edd)) (q (w 0x13c08281c10ea6 0x4161d6887a809f 0xe2027c04f0ec5 0xe9c0ec84f701ba) (w 0x1a7c347860f084e 0x147c01cc4e90d52 0x1dbc3c280490efe 0x6c63ba804f0012))) (q (q (w 0xe9c26e86bd00b9 0x1740828a3e80bb 0x1f6c004876f0046 0x123c45083e680bb) (w 0x175423a88be820b 0x154c0b1807b00ea 0x706004876f0922 0x118c1d284751281)) (q (w 0x129c25281c10912 0x1aa4307869f03b2 0x243b783a709d2 0x16040ee810503ab) (w 0x1dd402e8787066a 0x13a435484c70de6 0xf2c33f84f880bb 0x1b9c2d4848f0836))))) (q (q (q (q (w 0x1ae427486a9098e 0x118a082c67b0dc2 0xf6c0e0867f0912 0x1a7c34786b9020a) (w 0x1dbc1d384e90d52 0x19fc08341058012 0xcd40ea80ef0aea 0x237426286b9020a)) (q (w 0xe9c02e878109ca 0x19ac3ba80090ede 0x1af426386f30d9e 0x443d5405d89ba) (w 0x11d422e816d117e 0xdec20b401188be 0x4163dc85f30b96 0x1243bf81b100b9))) (q (q (w 0x32c3c28753149a 0x11d4083405d809e 0x2792083c0090ede 0xf340b180dd0172) (w 0x1af4274868f0baa 0x243b7842309ba 0x1dbc07783cd0022 0x183c26386cf0012)) (q (w 0x16a426e86bd09ca 0x4627486a9091e 0x1e4425684450209 0x1b9c367810701de) (w 0x1dba05cc4e5098e 0x102a077c0090266 0x154c23a847307b2 0x1dbc05c85d513ca)))) (q (q (q (w 0x1e1c274868f0012 0x5ec0af816101de 0x1e143bf848702ea 0x1cec12e85608173) (w 0x183c0b687ff00d2 0x4ac014800a820b 0x127c4d084990892 0x58c2a983c90a3a)) (q (w 0x5bc0288105019a 0x1f6c403890709d2 0x5d403687530172 0x1dbc024877f00ba) (w 0x1162028c04f0012 0x28404c8583028e 0x5b423480690832 0x1a7c30780090ede))) (q (q (w 0x504080409982de 0xf2417689f1093e 0x27942a987450802 0x264066816301be) (w 0x18540c9803104d2 0x1a3c0b788ed00a2 0x1f6c403890709d2 0x5d403687530172)) (q (w 0x1243bf83a700ba 0xc602780090ede 0x27c2a484030279 0x5b435b846900ea) (w 0x1b9c36780090ede 0x13a434f860f098e 0x56c0054051820e 0xf2428e89a10932)))))) (q (q (q (q (q (w 0x14406681630aa6 0x201c483816f145e 0x13940ba806d0fb6 0xe9c26e86bd11ba) (w 0x146004876f0efe 0x100c33f86b90989 0x106424c83c907f2 0x1a7c34785d508d2)) (q (w 0x137435e88dd09d2 0x266004876f074e 0x41606f82b30e89 0xc43c080510132) (w 0x1e143bf80090ede 0x1b402487530172 0x1e1c02e804f02ea 0x1d423a809e8063))) (q (q (w 0x5b42ea86b708d2 0x25842a94051874e 0xf8c288805102c6 0x11dc2b78a9b07e6) (w 0x131c37980090ede 0x1dfc274869f0c1e 0x2b4181405183ba 0x5b435b846900ea)) (q (w 0xba03ac69f0c1e 0x27942a983d90086 0x1d40b180dd01ae 0x243b783a700a2) (w 0x157c3bf84e90d1e 0x2e401883350b02 0x17424387530f0a 0x28fa017c049009e)))) (q (q (q (w 0xc628d86ad0a06 0x1a5c345869b0bdd 0x58408c898f026e 0x243b783a702be) (w 0x135c07389ea80a3 0x74439d810900fe 0x160c4ba823504aa 0x119c23484710832)) (q (w 0x1f6c483802902de 0x243b7877f074e 0x1cec2db80a08133 0x1f2c0b687ff00d2) (w 0xa40b780990d42 0x1dba04cc7db120e 0x4f204fc009020a 0x1bac36785df0ada))) (q (q (w 0x12a434586fb0a22 0x1f1c09e40a187f2 0x1a6436886e707ca 0x126420c84690d3a) (w 0x26420080a10792 0x1dbc1d38051013e 0x1e143bf84870012 0x28bc005800d0ea6)) (q (w 0xc43c087a9086e 0x1b430a895d0326 0x189c3ed880702ea 0x13c02e802f0a3e) (w 0xe0a006c7630092 0x5aa017c2cf0492 0x164c006403180f6 0x17647f849e809f))))) (q (q (q (q (w 0x21dc5ad82051671 0x35c0e9407b8c96 0x146c5898b0a8133 0x146c4648872813f) (w 0x2e606f818c8143 0x144c394811901d5 0x13a430780310172 0x132c3c287530a3e)) (q (w 0x7ec01d81c881af 0xa9c2c6816901bb 0x39e30780db01aa 0x14342c780d71705) (w 0x934103819281af 0x5bc1c9825304b2 0xfac09a819281d7 0xe2a082c16f068e))) (q (q (w 0x41e11a821b09e6 0xa22095c56d0c05 0x263c0ef86050d76 0x163418b83150232) (w 0x184426e86d904f2 0x4660ce85c50992 0x46403281610a4d 0x3ac39d8065820e)) (q (w 0x206430882c901ea 0x137426484830c16 0x243b780df02de 0xc3a282790b8a) (w 0x35e3a984cb01ae 0x184440c816f00c9 0x37c24182c90992 0x137430580f504f2)))) (q (q (q (w 0x1d14004876f0b8a 0xc3c3eb40658006 0x13aa083c17f02da 0x120c16082c9032a) (w 0x132430884dd0c16 0x4ce1648ade8233 0x254a06bc0d71705 0x67c07a4135896e)) (q (w 0x1dbc3a28065026f 0x205a032c0030012 0x173209ec23f0476 0x45c0c9414181be) (w 0xdd417c82f705e2 0x1064095411781d6 0x35c3bf412b8bc6 0xb240cd89ce828f))) (q (q (w 0xcf41c58ae10c02 0x9640c18031065a 0x77407689df062a 0x1e1c02e892b0792) (w 0x44c3998781021a 0x56e001874504f2 0x1b40a583670255 0x31c23b827902b6)) (q (w 0x44c3998745021a 0x182c274868f0c1e 0xc264861109ba 0x2e1c055876e8257) (w 0xc3a280cb0256 0x2ae0a3812101ae 0x163415380d501b9 0x5a45c380dd801e))))))))) (q (q (q (q (q (q (q (q (w 0x144c06f860f0ede 0x864001874509d2 0x10cc2f140ab8156 0x1ccc036814b06ce) (w 0x44c08680cb0c4e 0x4ae055806d8b8a 0x204c4d681850185 0x1a3406883a70e22)) (q (w 0x1dbc06f88db0c3e 0x1e043c28627170e 0x1d145a980d70efe 0xc05585c50256) (w 0xe2c1b382e28157 0xb240c2857d046a 0x1c3c0b2871f03ba 0x1c41608b01139e))) (q (q (w 0x1eec109811510ba 0x182c39d80030242 0x11dc264881909ba 0x15fa061c27901ae) (w 0x257c2f041158322 0x15f44ea82350f6a 0x2c040b2873303ba 0x206408681130186)) (q (w 0x1c438880f30992 0xb2423b877f0f02 0x33c39080cd139e 0x3d43b782790bea) (w 0x182c001873b13d6 0x1cec06980d709ba 0x2ac39d81150156 0x267a038c0030e8a)))) (q (q (q (w 0xc4c0c8877f00fe 0x642061c5c50622 0x62a079c0710b8a 0x135403c807304ee) (w 0x27ac3d481070582 0x1af42e2877f0f02 0x3cc0b3861d0c16 0x2ac39d80030186)) (q (w 0x1d140388b5301ae 0x69c2d040718006 0xf2407640ab833e 0x16c086825900ba) (w 0x1cec16481410232 0x11dc13c80650f7a 0x1d143b780df02de 0x182c274868f0f02))) (q (q (w 0x16e001800909ba 0x1dbc02883a70345 0x462028c4870012 0x34403a871104b2) (w 0x13a434780df074e 0x5bc5c2878500a2 0x1dfc24387450ede 0xc00484dd0d7a)) (q (w 0x37c0b080aa80a3 0x148c02ec0090ede 0x182c02d80510e76 0x35c3bf878109ba) (w 0x1d14004876f01be 0x502028c00300e2 0x1d143b7816f0196 0xc038800900a2))))) (q (q (q (q (w 0x160409982be80b7 0x8bc11881dd032a 0x10e2032c4dd0c16 0x9643d48711011e) (w 0x5bc0328b85046a 0xc26386cf0e8a 0x71c40b406580d2 0xafc2b3818b03be)) (q (w 0x1e4039813d04ee 0x19439d85f513d6 0x16c2ec860b0d7a 0x1dfc3c080cb09ba) (w 0x1dbc06f80d700a2 0xc03887450012 0x64c17a817080a3 0x2b54075868906ce))) (q (q (w 0x14202dc25902de 0x414255406580da 0x31c313805b02ee 0x1fc083405b81ae) (w 0x19402d873b13d6 0x1dbc3a280df00a2 0x35c00180710012 0x10ec53082c080a3)) (q (w 0xc6a02dc4dd0c16 0x96c10c81cb01ce 0x1c84067805a80cb 0xc3a2825b15ce) (w 0x1804288815680b7 0x77c4e781c30a12 0x182c2be81dd0612 0x1fc57485650de6)))) (q (q (q (w 0x27ac3c384c709ba 0x16c39d807b0bea 0x1dfc089811d0e66 0x1d1413c80d708ee) (w 0x1d1202dc0510006 0x16c028800300ca 0x9ac38385e080cb 0x1ccc38882c90302)) (q (w 0xcb419f83bb139e 0x157c212860f0c16 0x27ac3c384e909ba 0x16c032873b00f6) (w 0x1d14028847704f2 0x1dba02dc0d70006 0x2e145c38a4b0baa 0x64406b877f15ce))) (q (q (w 0x1cea032c0030e8a 0x1ccc0c880650afe 0x16c00187450226 0x1b400181be80db) (w 0x292c2ea405b80b6 0x1a240c9877f05ea 0x96c0758117018e 0x243b780df02de)) (q (w 0x148a036c0030e8a 0x1d14004876f01be 0x1e5c20740718006 0x19606b800300ca) (w 0x19439d85b900b9 0x5bc02881130e66 0x1dfc00180090e8a 0x1cea02ec0d700b6)))))) (q (q (q (q (q (w 0x16c02e806d00e2 0x28202dc05101ae 0x2bc0aa87cd0122 0x17628d850304b6) (w 0x27ac03f81e1020d 0x1ccc089805d0e76 0x2934313851b026a 0x171406b80030e8a)) (q (w 0x18e2028c05100b6 0x15f401f81f90c0a 0x35406d81650b42 0x146028875280b7) (w 0x6d202ec2590e75 0x6bc39d40658432 0x1c60d9873a80db 0x1cea039c1ab0e75))) (q (q (w 0x95c39d4075845a 0x23e12d873a80f7 0x1cea045c2190115 0x3c439d409184aa) (w 0x2ae0d6873a8143 0x1cea057c9010e75 0x28b439d40c3934a 0x33e545873a818f)) (q (w 0x1cea068c3450e75 0x289439d40d5954e 0x36e550873a81af 0x2d2a073c2190d4d) (w 0x18dc39d40eb8432 0x3c6175873a81db 0x1cea023c0470e75 0x267439d40f3936a)))) (q (q (q (w 0x416115873a81eb 0x1cea083c8450e75 0x6a439d411394d6 0x45e518873a822b) (w 0x1cea08cca0f0e75 0x276439d411d963e 0x4ce10c81ba8257 0x1cea09ac8370e75)) (q (w 0x2b8c39d413d863a 0x51e140873a8283 0x1cea0a5c219036d 0x2b9439d41558c8e) (w 0x56e339873a82af 0x1cea0afc5010e75 0x232c39d4163878a 0x86010873a82cb))) (q (q (w 0x1cea0b5cb7f0e75 0x8a439d416d938a 0x40e081873a82f7 0x1cea0c1c3370e75) (w 0x2a7439d415182a2 0x2ce059873a8317 0x1dba0a2c1450e75 0x23c03a418d8012)) (q (w 0x36028800c8323 0x1d8a016c0d90059 0x1644006419b80a2 0x1dbc02880e8833b) (w 0x345a982b5033a 0x32a074c00d170a 0x63406f807701de 0x3a43bf87530336))))) (q (q (q (q (w 0x345c2800d16a6 0x3640708abe80ef 0x53a065c19f0582 0x1d542be87d10076) (w 0xcc4065844281d3 0x19a414b80e904f2 0x19ac1218b21005e 0x132432c8819098e)) (q (w 0x16443b784dd0db2 0x66c5a985c90b46 0x38607085f88197 0x19142c8876f01b2) (w 0x156c4e782c10dc6 0x32c3c487571276 0x196440c82b50336 0x1dc5c28b530992))) (q (q (w 0x2a44fb40cb801a 0xec00781fb03ca 0x1f444e782bb057e 0x1822007c19f0afa) (w 0x9e419889cf065e 0x90c0a4800f0eaa 0xc540ef84428153 0x90c007814881d3)) (q (w 0xb040708600801f 0x1d4c13c80d903be 0xec00782cf0596 0x2d4c0cf857d0fa2) (w 0x3a201dc243001a 0x2a41bc82cf0596 0x168c01d875504f2 0x6342e4800d16a6)))) (q (q (q (w 0xb601689ce8077 0x66c01d87571276 0x2064263866b056a 0x1b6426486110cb2) (w 0x345a9807709ba 0x3201dc0cb031a 0xec5c24077970a 0x3943c3403b801a)) (q (w 0x345a9819b0153 0x1aaa065c7530076 0x32e065803b00a2 0x6343ba812106d5) (w 0x128c54740d98f0e 0xb8c28883f50be2 0x16340ee810d0a12 0x1e1c3b183351126))) (q (q (w 0xec028875304f2 0x144a01dc0cb08ee 0x3945a4875d01ba 0x1d92065c4c90f96) (w 0xec03b40dd826e 0x2d0c1968a888077 0x774575831500f6 0x248c28d88771006)) (q (w 0x1dc054876280ef 0x9e423b84c90c22 0x345a980510ea6 0x5842a940778076) (w 0x16340ee850f0792 0x1e1c3b183351126 0x1f6c13c804b013e 0x1dc0c6877f0ea6))))))) (q (q (q (q (q (q (w 0xec0068b5300a2 0x32c0cd407788ee 0xa540068b530ea6 0x1ee01d847700ee) (w 0xa5403d80d90ea5 0x2e1423b803b00ee 0x13c43b7403b801a 0x345a980778b22)) (q (w 0x3743a7407b8076 0x634264865900a2 0x1d4c4f5802c813f 0xad403d818d013e) (w 0xec26486110cb2 0x345c2800d16a6 0x1ab44858192801b 0x144024402d82e6))) (q (q (w 0x36006858f001a 0x7da01dc24307d1 0x3041eb40498a22 0x12dc2048159089e) (w 0x27e1a084d280f7 0x19a426386cf024d 0x13c3a240a9887e 0xc04006c00d00a2)) (q (w 0x14624a81b8809f 0x344988ab3016e 0x57c2878763016f 0x30600681f108ee) (w 0x32e0068b870111 0xf542b440d98ec6 0x36c039815b16fa 0x196c0c9840700ea)))) (q (q (q (w 0x1d8c00681f100b2 0x1d8a060c0c101b2 0x1b02060c0c10006 0xdd4263866b1046) (w 0x15c434040d9801a 0x1bac54383fb150a 0x19bc01286190df6 0x2cc360876f0cd6)) (q (w 0x201c3a287331046 0x1e043c2800d06ea 0x201c28783c901b2 0x7c423b815f1466) (w 0x1dfc00680c106ea 0x8d4403856281b3 0xcac1968141025a 0x341ba81f10646))) (q (q (w 0x2e1c059876e81bb 0x341ba87451046 0x7c451980e1900e 0x3406c80c106ea) (w 0xcac09680e081cb 0x364072815f0642 0x34060837503e2 0xf740488a0281b3)) (q (w 0x131c06e86cf1502 0x3760068235022a 0x1dfc00680bf0229 0x464288807501ba) (w 0x11dc08b815102be 0x3406c80c103e2 0x17aa05fc0d90566 0xa6a028c00d00a2))))) (q (q (q (q (w 0x3402889b70176 0x2c082819280a3 0x340f883f91406 0xe9c5a281668183) (w 0x19ac30c86fb0182 0x43409782350702 0xcac19683570282 0x1dbc3b180510646)) (q (w 0xf2405b88070b22 0x3c428781191466 0x7c423b811702be 0x2fc5c2800d017e) (w 0x32028c0bf0b26 0xabc00640b78dca 0x306141800c817f 0x3206cc2850019))) (q (q (w 0xd5c00640dd869a 0x3961aa800c81c3 0x32074c1ed0019 0x7c400640ef83ea) (w 0x416098800c81e3 0x3208ac12f0019 0x4a40064119825a 0x49e1a8800c8243)) (q (w 0x32092c1250019 0xc9c00641298646 0x4be194800c825b 0x32098c3250019) (w 0xcac006413786ba 0x56602781e4829f 0x320b0c04f04f9 0xa2c006416786a6)))) (q (q (q (w 0x6761ad800c8337 0x320d1c3590019 0x230c00641a7863e 0x6ae362800c8353) (w 0x320d6c9430019 0x275c00641af9112 0x286050800c8363 0x320d9c9310019)) (q (w 0x30c00641b58572 0x6de29c800c8187 0x320dcca370019 0x282400641bb90c6) (w 0x706540800c837f 0x320e3c6b10019 0x29ec00641c99492 0x746502800c8397))) (q (q (w 0x32068c0d10019 0x35400641df9546 0x35e06b800c81ab 0x320f0cab30019) (w 0x13c1a440db81b6 0x48e027812283c7 0x320f2c8010019 0x235c00641e795ae)) (q (w 0x7b620e800c83d7 0x320f8cb610019 0x16d400641f38b66 0x7de2c3800c83eb) (w 0x3207ac0f50019 0x29bc00641fd96fa 0x80658d800c83ff 0x32101c95b0019)))))) (q (q (q (q (q (w 0x45c0064107820e 0x47608e800c822f 0x32102cb6f0019 0x17c0064135826a) (w 0x836360800c80bf 0x3202cc0590019 0x1c9c006420f8ee2 0x5060a0800c8423)) (q (w 0x320a3c1470019 0x13c13f42138bd6 0x85e38c800c842b 0x3210cc2f30019) (w 0x554006421b8c26 0x876418800c82ab 0x32110c9190019 0x196c00642298ca2))) (q (q (w 0x8b6417800c8457 0x320adc15b0019 0x58c006415f82be 0x6260c4800c82c7) (w 0x320b2c1650019 0x22400640218042 0x5b60b6800c8113 0x32117cb770019)) (q (w 0x2c40064231932e 0x40e081800c8163 0x320c1c1830019 0x3ec006423b848a) (w 0x8fe162800c81f7 0x320a8c1510019 0x289c00641e983d2 0x27604e800c848b)))) (q (q (q (w 0x32123c46b0019 0x13400640818102 0x36059800c809b 0x2a52027c04f00b5) (w 0x16e09b8245096e 0x23c21885630ec5 0x53c1968141046a 0x2ce23b811d0252)) (q (w 0xdcc0a9814d0145 0x41c0b240a39242 0x28c51f80950962 0x64c0d78075039a) (w 0x8c44e980bb02ae 0x28e04e80f50426 0x13243e588ef0e21 0x43406d804b0862))) (q (q (w 0x4740b580b30146 0x1440818477022e 0x236c39f40b381e2 0x2ee33a87cb0702) (w 0x1d14411800d0ec5 0x5040478b870ede 0x7c2006c129029e 0x56c52381c70632)) (q (w 0x64c03a80af00e6 0x3406c819b02ae 0x3c402881030166 0x1ce0708192801b) (w 0x7f407980a302b5 0x11c02580cf0106 0x201c3ed811901a2 0x40c0788107120e))))) (q (q (q (q (w 0x34023c16f00a2 0x3c405181fc801b 0xe043d180808147 0x120438e8467140e) (w 0x1a842dd84710e8a 0xdcc05d81a9037e 0x2ce078876f065a 0x1c743c385bd0189)) (q (w 0x17442dd84710902 0x23c05981f50252 0x46408a80db046a 0x4740b580a3021a) (w 0x3c45638b0f008e 0x21f42c8876f0206 0x360068051170a 0x7cc0a3847702a1))) (q (q (w 0xb1a023c0f103fa 0x6fc005802100da 0x704094821106e6 0x41408a80db00aa) (w 0x3c407681ff008e 0x36028800d0006 0x34023c0a10185 0xc840aa405188ee)) (q (w 0x8c40068193029e 0x144078812d033a 0x154190815e80ab 0x14602880f1029e) (w 0x61a02ac8710185 0x6fc080406d8102 0x832040c0f10042 0x208c3b186190cd6)))) (q (q (q (w 0x15423b80cb00da 0x6540db406d8e8a 0x1f040b484d500d2 0x16fc26484ef0f96) (w 0x15403684c10f0e 0x1e043d4877f021a 0x3640c9406d8eea 0x51402f812908ee)) (q (w 0x4dc04180f100aa 0x22440387db03ca 0xe400840a38012 0x28c3c385bf03aa) (w 0x1dfc3ba806d031a 0x14408687810f0a 0x1540234011801a 0x345c2887d008f))) (q (q (w 0x840f240118022 0x1acc0fe402194ee 0x4d423b83210192 0x14607888770a36) (w 0x832023c477008d 0x44c0fe406d8cea 0x740aa80950642 0x41c079812b0a86)) (q (w 0x3c4047819102c6 0x132200ec04700a2 0x1d8c41185bf00da 0x7402887750f0e) (w 0x440068047170a 0x20c0f2815a80a3 0x201c3ed8037019e 0x3c4023801d00a2)))))))) (q (q (q (q (q (q (w 0x272008c011001a 0x11dc061805510ea 0x3600882b3001a 0x460c9819d01a9) (w 0x169c146829f0719 0x5a446d8708803b 0x5400b81b6806f 0x404048817c802b)) (q (w 0x50c0d180d70326 0x2a00bc16f01ca 0xe92023c115020a 0x1dd43a2842101be) (w 0xc443340518ede 0x1d9c19d87928063 0x3f43a2406d8e92 0x2ac04889d28107))) (q (q (w 0x8c404e800d0022 0x1d2008c0f10426 0x3d40c9820b09be 0x3c4008815f0462) (w 0x2440554011801a 0x84c00380850022 0x3c4006809d0142 0x1d8a008c00d1706)) (q (w 0x193c1bf40758a2e 0xb4c425842a810b 0x31a04ac0df0ec6 0x8c40c9817b09be) (w 0x3c40068011027a 0x1dbc04a87448023 0x5a40348026812b 0x13a4289860f019a)))) (q (q (q (w 0x2860238010813b 0x1dbc03ac0750e89 0x9bc0fb859b065a 0x5b400880db047e) (w 0x1c4119878500d2 0x28e050800d01e2 0x28c3c385bd0139 0x1c400a8233003e)) (q (w 0x44086800d0142 0x27e402f40a181e2 0x6da02fc0ab0122 0x28e10e809189be) (w 0x2ae02c80dd0325 0x1e12059c59b0019 0x1dbc119806900ea 0xcb405580b309be))) (q (q (w 0x3c402f80a100aa 0x794051800d0022 0x28402a80f1001a 0x170c04e405f8022) (w 0x1c400a8233003e 0x43400680a100be 0x64a00fc0f10022 0x1d8a02fc51b0402)) (q (w 0x1864335832d0702 0x4a4138808280d3 0xdc30e860b00d2 0x23c025859b0ede) (w 0x4408680db046a 0x1a600680f1003e 0x1e1202fc21b00bd 0x8140e5832d012a))))) (q (q (q (q (w 0x1a42cd81e5027a 0x3400880f1003e 0x12c4fc809080eb 0x44034805500ea) (w 0x156203ac01f001a 0x1f2c01b408f8b86 0x4a4138808f0dbe 0x166c0c9876f01ca)) (q (w 0x1c4596817b0f0a 0x130402f807502da 0x44086806900aa 0x34078801f027a) (w 0x79400a8080803f 0x17415181770956 0x35c055838b0252 0x340c580590326))) (q (q (w 0x5c0fb403782de 0x60c010801504de 0x49409081e5015e 0x201c01b800d0232) (w 0x7c0788011006e 0x12c09280ae802b 0x5408387db100e 0x3c4008801f02de)) (q (w 0x342ce800d1706 0x18f2006c00d0b1e 0x1e8438940119352 0x202403f82271276) (w 0x7442e1801109de 0x342ae82090a0a 0xa342c8816703ba 0x46116808904e2)))) (q (q (q (w 0x10c43bf84ed0e89 0x4600881dd001a 0x440d984770361 0x563d8800c8023) (w 0x14c200bc00d087e 0x103c3b180250486 0xcb409b8807002e 0x89a00fc00d03ba)) (q (w 0x2143db876f004a 0x1b43b38a970cd6 0x5c00f87491276 0x341968137100e) (w 0x14142ae401783ba 0x5c098828d03a2 0x204439f40178022 0x7e3b7807f140e))) (q (q (w 0x2adc16980a90e8d 0x13bc40482c30cd2 0x170c2e481dd0f62 0x860068011002e) (w 0x34010807d0ecd 0x8600b85c30022 0x1ec412187d10efd 0x34277880903ba)) (q (w 0x4400b85c30e8a 0x24ec54b8abc806f 0x6343a280370097 0x170c26e860b0042) (w 0x5e008800d002e 0x86121807f0445 0x1ec427788090b56 0x774008800d0862)))))) (q (q (q (w 0x13c0b44017802e 0x1d8a01bc07f0876 0x2774236404f8022 0x7da02ac00d05a6) (w 0x15455b8585065a 0x5c03f800d0486 0x1e043a2800d009e 0x42c2a58984809f)) (q (w 0x37c0cf84e50582 0x131c37387650ed2 0x16600684dd0c16 0x343bf8823001d) (w 0x202430580590e8a 0x131c27784dd0cd6 0x201a007c745031a 0x160c33b812f026e))) (q (w 0x182c007804a80b3 0x1d1402c85c309ba 0x44006804f031a 0x281c3d5400f802e) (w 0x1f043b28769033e 0x1374305804b09de 0x1fc2be40598862 0x5d8486))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1581239),(4,1761313),(6,46),(7,626472622134691609470307614835),(8,72544035548446452597604467),(10,8486367065098594811946),(11,614090803521047522106546536563),(12,4501514496480305741838),(14,7121262966002171396211),(15,569517102686993733635365265440),(16,1360149214235320362),(17,139104395960353),(18,118205755318287),(22,1139543211641536567),(23,11806425149669825126432),(24,708118327119916782435229122570),(26,1360118426701742121),(27,10552087105944942927904),(28,4501550552768873979991),(29,13577312604388730609711),(30,37783433390978187007672338),(34,105560699969583),(35,14698111110),(36,7464513553994379998260925821222956),(37,51512615468527934865267476648446844975),(38,56826228947471803238989939),(39,614090803521047522105405366304),(40,8043744286521368141894),(41,13873086517063852032056),(42,69517699248849510969114638),(43,1085491768768553075),(44,2810231495004349444441944209893050017712103471),(45,139102919155869),(46,4501514517372234817583),(48,7261870236191087639692204715663382),(49,2029367048982287794193),(50,1035927981128998959),(51,1139532216457388065),(53,8539508527287539113596986302324758),(55,50184320121860138040179832348880232454),(57,139100905898152),(59,1121463381115920416),(61,5131991912145547659635698408038515),(65,11438098323972840677426),(67,57128275416953138807308302),(68,16980295873),(69,78624343506991),(75,10588822941716588077070),(76,826975079403294885253883289614),(79,309518863618569940569451634728),(88,66497856874319423049252979),(90,9335115471219240435867),(91,120409476645021),(92,15502598167),(94,127243907144467899847548983),(95,16980582593),(96,12148170899),(101,16980123762),(105,67073363673114),(110,12953559221),(112,16980091061),(113,25993897478173524536410118),(115,864758201818808342),(116,1417387),(117,1080963428250681391),(119,1400971),(123,869293695672983697),(125,93697433009157369384853537),(127,100948663637102303664816142),(138,14698111123),(140,14698127515),(145,34457706651298199509360650),(147,12953559197),(150,12617859226),(151,103366039781530),(152,12617924762),(153,1035927981061693487),(155,16980091037),(157,114852565094406978030247963),(159,16710557719),(164,11806425149670160793647),(165,1360166259886776358),(167,11946770586),(172,163830185680906),(174,3209985700643714891790),(176,1378131176279400466),(179,16980123837),(184,10470228001),(185,139104395567159),(187,10201727009),(188,292764215503274009),(191,2029367048981885141006),(196,120409476710557),(198,704545),(204,31131758528153741401669642),(210,76473708761173773769719923),(211,12684976283),(213,132504104575136),(214,12953428122),(217,139101174317210),(218,139101174431920),(220,139104932954293),(221,12416622746),(224,100617327837352),(226,277330306866150151540777033775),(228,136902150955161),(231,4612235521361185562701),(232,120410080772243),(233,6774579850471791699999811908550670),(235,1558312547387064331),(236,104584702257708410690265107),(239,139100369076378),(240,139101174382762),(241,4575067278447493840924),(243,106114483224721),(244,14362312768),(245,106115221397657),(246,986405979695439987),(247,563016481593032760),(257,106114214764697),(259,12147884065),(263,136901815599274),(266,4206091864026900660242),(267,16175087789),(268,1139547610493132953),(272,132504104444049),(276,106115020046450),(277,106115020177522),(278,139101174382746),(279,136902151151776),(285,106114684551325),(287,16980435137),(288,792356585258722879859044245536),(291,139104396001419),(293,33852284366665173325643792),(327,9335115462422140510346),(330,139104396001498),(345,1499250),(353,11142342363015744405542),(368,1116992773347090489),(413,11806461178467179749408),(421,549474892694093872),(440,1135039055748030576),(446,517963990832963606),(449,1441187618644951072),(451,157236269940747),(465,27506272508045244336586758),(466,549486988798509078),(471,1693419988130136120),(478,1693419988130267224),(479,1693419988130267192),(501,106115020071065),(519,1117019165787865203),(527,4243161010154053894150),(534,1139531116678127770),(536,16912441459),(541,67072356958222),(542,2398328957551801188366),(554,549474891888713760),(555,74962256289190369471160367),(556,1139543210903175344),(560,549501281308631072),(571,15436898419),(577,549469944556175382),(592,8080637785666051260531),(597,10470162465),(604,864758204033712175),(611,3383418),(612,3539066),(622,3440762),(628,3506298),(631,3473530),(634,1139543212379472041),(635,12618090917005437362198),(637,36875595197526957405388814),(657,67073363623958),(664,19647258394225192691040270),(680,549502933931933778),(681,549495785227108366),(686,9335169523759611019379),(689,549474892694028320),(691,549465545972727846),(693,1771099123350495215630),(702,4501469454986541129742),(703,67073363673110),(706,19647258394225192422604814),(720,4501469454986473979918),(727,15975173128199684227086),(737,14630740083),(745,292764215570276366),(748,67071954305038),(756,1134970331170340886),(758,563016481593196636),(763,11806425149670160719904),(765,13651153631026661179442),(770,222652312666118),(773,3449143),(774,3837386685925720252463),(775,3514655),(780,3383583),(784,136343804387383),(790,222654258888719),(792,3186983),(794,3186987),(797,4169256925423617785888),(804,3186995),(809,1085473624679514269),(812,3547447),(818,9150404784419448447030),(820,4501514496480909844512),(826,3547457),(830,139104396001482),(836,106115020226720),(838,3481935),(839,3514703),(842,3318099),(845,3449175),(847,3514711),(852,3514715),(854,139104395853993),(862,3449191),(865,14020592953043184468084),(872,3481969),(873,7707625170971705306018316785516572),(876,3449203),(885,3449209),(886,3210111812980367835146),(910,117659959230487),(916,157233317150742),(974,132506319429812),(980,136354877808745),(986,119311441690777),(987,3383599),(1000,11142297321521979711530),(1001,11806425149669892284448),(1005,12886081569),(1009,1771099123350495248398),(1014,106115288629401),(1017,2744623),(1023,157233317101590),(1025,9335174027361318961352),(1027,12886179873),(1028,3481903),(1031,2066283060076048810006),(1036,3547439),(1039,139103053766856),(1041,136352328237113),(1052,2066283055127843782678),(1062,1771099121151471960078),(1079,1121502421430042769),(1083,139104396001450),(1094,869298094189404320),(1098,1085497268072218825),(1102,3800421137435416854545),(1108,139102919434394),(1124,139103389311181),(1133,1288077325875019802),(1149,15167496267),(1155,12886147105),(1157,139104395952309),(1163,4132561606655254822952),(1171,1085473625417654417),(1201,1121528814205796521),(1206,986399382491603098),(1209,1288077325875019790),(1224,11806479223652350337056),(1225,1747432393037717551),(1226,1819489987075645487),(1236,106114214731921),(1237,869298094323531929),(1262,126447528566823),(1269,126456051392551),(1273,3209985700644520198158),(1274,28724166778),(1283,1035945574924869696),(1292,435806883542358030672054009992),(1308,2951812344557387202574),(1310,139104597450940),(1317,136353804386393),(1325,132504104632497),(1336,12618554848791562485782),(1355,9150666030035837517881),(1372,183623408468015),(1373,1504258906229653551),(1374,1396163716999208998),(1375,6125438744705404038538038238920710),(1384,216198623187435542),(1397,139104395796656),(1400,16913219707),(1407,9335137993066674520209),(1413,139104395854000),(1424,4501514496481178279968),(1436,139104395690160),(1447,1080990361923018823),(1448,869295894964707473),(1454,3800425643783286423577),(1458,14905478146905801613352),(1473,1892466),(1474,2039922),(1475,1761394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570233 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x120c1968271025d 0x1743c682d30696 0x90c3a2818d01be 0x6343a2804b00b2) (w 0x1374305804f0012 0x3400b800f0862 0x183c01b400f8022 0x12e3b2801793ea)) (q (w 0x13e00680110e7e 0x87c02680a5157d 0x1184027404d83ba 0x4fc39f404f801a) (w 0x153c2c8801e80b3 0x1ca430e860b0582 0x1d9439f819f00b2 0x1660078011001a))) (q (q (w 0x16443b7807f12e5 0x90c3e886430c1e 0x444018405d801a 0x1f8c1658343021e) (w 0x18ec39a860f0a62 0x8402d864300fe 0x3a40c981bd00ba 0x90c2e1800f03ba)) (q (w 0xc6006804f00b2 0x342c2832d041d 0x27ac006824300fe 0x13c02c800f0062) (w 0x3e3c08745001a 0x13427788090041 0xcb4165801900f2 0x90c5908669005e)))) (q (q (q (w 0x2024263866b0096 0x118439f401989de 0x1e2200cc4310032 0x643a48371002e) (w 0x3e008800d001e 0x1a7c0c680df09ed 0x1ec3ba877f13ea 0x241c0048807026e)) (q (w 0x2d9200bc74502de 0x16842b380350c5a 0x660cf84ef1012 0x64017c1dd029d) (w 0xb04138827b04ea 0x182c3b2819f157a 0x3200cc0df09ba 0x9c4017403193d6))) (q (q (w 0x6401882c10586 0x20243a2818d01be 0x3426e860b09de 0x4400780198f02) (w 0x241c09b807a8063 0xd6004816f100e 0x170c025c5bd0f0e 0x3e008800f0062)) (q (w 0x460b38a5b1671 0x8d412081a515fd 0x3426385630cd6 0x1574196876308ee) (w 0xc600780110a36 0x5422a823515d5 0x146c14a81dd1006 0xc400688770f3a))))) (q (q (q (q (w 0x5600784770022 0x13a430780370019 0xde03f800c8063 0x13628486c30259) (w 0xf2027c0310efd 0x138c26785430802 0x49c088872a807b 0xb2407c838d01c6)) (q (w 0x16605383bf077a 0xf42a8841f1571 0x16427384cd099e 0x1b9c274868f0342) (w 0x5a411380a7098e 0x19943a5845b0876 0x2024274860f0e9a 0x1340ee807f09de))) (q (q (w 0x1d3433284c70de6 0x34027874714b6 0x3c2078477002a 0xefc1da809e807b) (w 0xb4c19d81bd03de 0x1e3c3b281930ade 0x19ac37380310f1a 0x85c00a852b098e)) (q (w 0xc601e8477001e 0x66426880411571 0x89c01f81588083 0x19240b085550082) (w 0x29c11b89930c6a 0x1cfc21d81690b5e 0x13a4347860f0992 0x137436c84ef1012)))) (q (q (q (w 0x131c335899100fe 0x1d3439f874b0cca 0x3401e80310e8e 0x1dc0064015802a) (w 0x92a00ac745002a 0x16841bd81c303f2 0xbc2d040318afa 0x182c160827100fe)) (q (w 0x37c006819f09ba 0x1dfc00a818d0e8a 0x1f6c0468030802b 0x14ac2be82350726) (w 0x10c2017c2c902de 0x21c3b140118022 0x146c0d281dd0aba 0x10c423b800d10ee))) (q (q (w 0x9420740318b86 0x8d451c40318062 0x258c1e48aeb0802 0x19f440181dd0326) (w 0x85c00688770a36 0x1fc02b85c30862 0x11dc00680110062 0x12a018c00f002a)) (q (w 0x542e180310022 0x138c10c400f801e 0x1d12008c03b0e46 0x20241114015809e) (w 0xa940ef403189de 0x4201ec0e1147a 0x14442d785d30daa 0x3405f81b90eca)))))) (q (q (q (q (q (w 0x24c01340118f12 0x3ac1d5802b019a 0xe341cf800b0ad6 0x30444681dd01de) (w 0x8b40d981bb085a 0x22a4070800d0112 0x2c02a87648017 0x63c03280110f1a)) (q (w 0xdc01e8789001a 0x9e0dd81b48023 0x2ce43c482430eca 0x1e3c0708011046a) (w 0xf42184011801a 0xe0c2c888228057 0x37c335876f0ec6 0x894426800b0f6e))) (q (q (w 0x170c006819f0862 0x340c7806500fe 0x170c2de80110056 0x2ce2005c00f002a) (w 0x1d8a008c43101c2 0x1e02013c235004e 0x10c400680270486 0x8d400780150022)) (q (w 0xe3a005c7450016 0xba008c0dd0376 0x13743058abd00fe 0xa44006877f033e) (w 0x3c0058745031a 0x8c48540158862 0x56005800f002a 0x3c00884310031)))) (q (q (q (w 0x4600a800b02de 0x440048089002d 0x2c440340158016 0x22400a85c300ce) (w 0x5bc007801101c2 0x32005c00b0012 0x3e005810d01a6 0x18423440118862)) (q (w 0x19f40d3828e802b 0x5e43b851b048e 0x8d40ee801d03c1 0x20244ee8225044e) (w 0x22401281690c3e 0x170c08a810d001a 0x19f40d380b48033 0x142200ec8770a36))) (q (q (w 0x15416583430092 0x1f4c2fb824303ba 0x1e243b287350042 0x187c40486d1001a) (w 0x2d3a010c6190cd6 0x153c00f84690486 0x840cf817f044a 0x7400c8119001a)) (q (w 0x11dc008800f0b86 0x202430e869b01be 0x4343b788db0c3e 0x7e006807f0016) (w 0x1c9406687b508dd 0x1d9c54b81791072 0x2ae41d08045001a 0x143c1e484970b22))))) (q (q (q (q (w 0x67c112822703ba 0x187c404868d0042 0x232400f802502d2 0x6408c810d001a) (w 0x4400785c3003a 0x3e3a284770016 0x4600680b90afd 0x13d4585807308b1)) (q (w 0xb444a881e8033 0x142c1e483fb0802 0x6411a822303ba 0x25cc30f88090d1a) (w 0x442e1859b0ede 0x146c0b9800f001a 0x10ea008c00d00fe 0x166c00740198172))) (q (q (w 0xefc23a81c4803b 0x151c13a8793075e 0x37c4f9843d0fa6 0x1864335861d0dd6) (w 0x743b7862112e6 0x4400784cb0032 0x3c11f8763001a 0x3a008c00d00fe)) (q (w 0x463a280110b1e 0x166c3b780df0bd1 0x1d140078011001a 0x3a008c59d001f) (w 0x164c00740198b3e 0x2ae447d803a803b 0x16bc1d386910daa 0x1fc3d4877f0ede)))) (q (q (q (w 0x1d8c006824308ee 0x4400787810006 0x26200cc01d0032 0x39c50380d30072) (w 0x1d9403f87690ebe 0x1ba00fc4e90d1e 0x26544c986050c62 0x5641134021847a)) (q (w 0x18d40008013004b 0x8dc05389930042 0x2aec3f982228003 0x7740d2875f046a) (w 0x5c14a859f0792 0xc006867d10ee 0xc3b284770ed6 0xc2cf801e8027))) (q (q (w 0x3c03f80130b7a 0x74008800d0032 0x1ab40e081308027 0x28e42988401065a) (w 0x6941e481dd046a 0x3433e8877002e 0x1fc3c38295042e 0x640078477001a)) (q (w 0x5e0098011003a 0x1e342d789910001 0x74a000c8190cea 0x17b200fc0a7074e) (w 0x10a41ca8441122e 0x1a5432481610bf6 0x8dc11e89951326 0x7c33a89910b5e))))))) (q (q (q (q (q (q (w 0x1b64274868f056a 0x29c264807f09ba 0x7e2de857f01a6 0x264c0cc86350049) (w 0xe1c40c85af046e 0x43c28991003e 0x1fc2bf80d3014e 0x13a4307852b056a)) (q (w 0x342de84c90cea 0x740088013002e 0x201a000c019001e 0x4601a800f8232) (w 0x4e00480890ec5 0x16f4000800903d1 0x2dc093888c802f 0x760b780198312))) (q (q (w 0x1ccc3c2813b0ffd 0x4c3b1801d0f0e 0x183c2c7874501be 0x5c26386f309d2) (w 0x4e0068001031a 0x47c23981cf0dd9 0x5e2b7852303b2 0x1e043c2877514e2)) (q (w 0x1443b180890f0e 0x1a7c307874501be 0x6342e184e90d52 0x100c27d401d8012) (w 0xe940eb84730dda 0x10841be81d900fe 0x183c3be87950f36 0x170c27486a90d3e)))) (q (q (q (w 0x4009801c803f 0x2009c58f001a 0x3ec1a540118022 0x1d143c088230486) (w 0x634264865906ea 0x4439981190862 0x5d41ba858f001a 0x78a00ec0010026)) (q (w 0x9d40cb803103f6 0x20c55e82430292 0x1724411878100fe 0x19d40ba83750e8a) (w 0x860c684c90cb2 0x1443c080170ee9 0x1a7c30780090f0a 0x8400f84e90d52))) (q (q (w 0x37c2e184dd00d6 0x4c00e818d0e8a 0x4e00680010b1e 0x5bc25581e70325) (w 0x5dc12f8192802f 0x8bc00b81c90476 0x1a2400b401d82de 0x12ac0b8826b1352)) (q (w 0x81c52d401f82de 0x5bc00f82210476 0x7e00980010ec6 0x11d40cb809f0da5) (w 0x2f40298abd08e6 0x1e1c2c787851046 0x1d140ba852b0996 0x1b9c3798375031a))))) (q (q (q (q (w 0x132426384dd0cb2 0xdd424380110862 0x340098001003e 0x3fc1ef848a8027) (w 0x7e1d486ed0746 0x163c00f84730f09 0x1aa408d811f074a 0x1764210837d0d1e)) (q (w 0x4c2e1877509d2 0x1d1406f800d00fe 0x148a009c001031a 0x63406f87870b7a) (w 0x343a280090112 0x4009800b021a 0x3c2e18522803f 0x40c6874501be))) (q (q (w 0x4c005810d001a 0x3e2ce800b803e 0x1dd401c85930f09 0x4e0c685c30efe) (w 0xcc04581530135 0x7b44b6800703a2 0x10041e4849f0942 0x4642de84b90aa6)) (q (w 0x5bc40389070f0e 0x1fc0c683a70012 0x3c3bf800d0022 0x2c00180010fb6) (w 0x4005800f0026 0x5bc437801c8003 0x12ac0f58176800f 0x1e00e800705ee)))) (q (q (q (w 0x1e02004c3a70029 0x132440c89eb0296 0x3e0008b848017 0x2e1a008c0010565) (w 0x45c140138002 0x764f5880e802b 0x1c8a00fc00d0e8a 0x182c00682d10012)) (q (w 0x18743a286bd0d36 0x7c170800d0e52 0x1d8c009876f0e3a 0x260088015120e) (w 0x32a00fc57f0019 0x2d743bf40218002 0x3c5258721001a 0x9600a80130ede))) (q (q (w 0x634006801508ad 0x5dc00382210006 0x1e004802502e2 0x3406f88230039) (w 0x5400780130ede 0x2600082b30e8a 0x1dbc06f8af1003d 0x85200ec7450026)) (q (w 0x25c1668239015a 0x8c2f2401f80c6 0x1ea430640238a36 0x1d8c16980150efe) (w 0x3c3c2818d0e8a 0x201c09b80230f02 0x48a011c00d0012 0x119c234804308e6)))))) (q (q (q (q (w 0xe9c55d87ff044e 0x1a7c26485bf00fe 0x1964404868d0c1e 0x208c55e86550cae) (w 0x1dfc4f5800f0f0a 0x4e400680df002a 0x6343a28001100e 0x4400480230f0e)) (q (w 0x13f2008c0210013 0x6c0ed81090782 0xc003800d0266 0x2d4450c401b8012) (w 0x1fb40c982650036 0x240c280050052 0x8a407b4005800e 0x240038001035a))) (q (q (w 0x1c0c281e68037 0x1fc3f140218012 0x8ac1c581dd046a 0x43f6800501ba) (w 0x240038185001a 0x6c0868021008e 0x1fb2002c015001e 0x61400289270356)) (q (w 0x26aa002c009000e 0x26a400b802181ba 0x4640038009030a 0x62002c0050036) (w 0x5e00480070302 0x2274568801f02b9 0x1e144f580df12e6 0x1fc00087110efe)))) (q (q (w 0x4c3b7800d000a 0x24001800f002a 0x12ac00480030e8a 0x64a000c005002e) (w 0x6144d481e70042 0x72002c0070012 0x2400180010022 0xc578800a801f)) (q (w 0x400680110012 0x64a000c015000a 0x60432983eb0406 0x3a001c009000e) (w 0x1400080030956 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h48 h55 h59 h79 h95 h97 h103 h112 h117 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2570233 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1089 18),Z2011,Z3323⟩,⟨Z329,Z1262,Z2265,Z3641⟩,⟨Z612,Z1447,(R Z2699 u114 114),Z3884⟩,⟨Z815,(R Z1630 u31 31),Z2998,(R (R Z4137 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1151 u31 31) u55 55),Z2076,Z3465⟩,⟨Z404,(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨(R u15 Z634 15),Z1490,(R u117 Z2787 117),(R (R Z3931 u48 48) u112 112)⟩,⟨Z936,Z1746,(R u123 Z3068 123),Z936⟩⟩,⟨⟨(R u1 Z212 1),Z1190,(R u34 Z2122 34),Z3540⟩,⟨Z486,(R (R Z1367 u31 31) u59 59),Z2488,Z3791⟩,⟨Z702,Z1513,(R (R Z2909 u119 119) u128 128),Z4039⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),(R u63 Z3128 63),(R u18 Z972 18)⟩⟩,⟨⟨Z293,Z1223,Z2179,Z3595⟩,⟨Z532,Z1413,(R Z2643 u119 119),Z3847⟩,⟨(R u15 Z726 15),Z1539,Z2947,Z4069⟩,⟨Z1037,(R u34 Z1917 34),(R (R Z3225 u125 125) u128 128),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1109 82),Z2027,Z3328⟩,⟨(R (R Z351 u79 79) u103 103),Z1274,Z2281,Z3682⟩,⟨Z616,Z1455,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3901⟩,⟨(R u18 Z894 18),Z1649,(R Z3013 u114 114),Z4154⟩⟩,⟨⟨Z172,Z1167,(R Z2086 u33 33),Z3491⟩,⟨(R u1 Z420 1),(R u82 Z1328 82),Z2348,Z3739⟩,⟨Z652,(R Z1498 u125 125),(R Z2805 u114 114),Z3938⟩,⟨Z948,(R u39 Z1764 39),(R Z3093 u59 59),Z948⟩⟩,⟨⟨(R u65 Z227 65),Z1200,(R u98 Z2145 98),Z3553⟩,⟨(R Z507 u66 66),Z1394,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3810⟩,⟨Z706,Z1525,Z2920,Z4046⟩,⟨(R u82 Z997 82),Z1852,Z3177,(R u82 Z997 82)⟩⟩,⟨⟨Z300,Z1227,(R (R Z2196 u47 47) u59 59),Z3613⟩,⟨Z547,Z1425,Z2664,Z3859⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1545,Z2958,Z4077⟩,⟨(R u117 Z1053 117),(R u98 Z1937 98),(R u63 Z3232 63),(R u117 Z1053 117)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1119 82),(R (R Z2058 u103 103) u112 112),Z3339⟩,⟨Z381,Z1288,(R Z2302 u47 47),Z3688⟩,⟨(R u15 Z620 15),Z1466,Z2753,(R (R Z3909 u48 48) u112 112)⟩,⟨(R u82 Z910 82),(R (R Z1656 u95 95) u128 128),(R u127 (R u123 Z3050 123) 127),Z4162⟩⟩,⟨⟨Z184,(R (R Z1180 u95 95) u119 119),Z2097,Z3498⟩,⟨(R u65 Z440 65),(R u82 Z1334 82),Z2362,Z3763⟩,⟨Z664,Z1502,(R Z2883 u55 55),Z3951⟩,⟨Z961,(R (R Z1795 u97 97) u103 103),(R u123 Z3100 123),Z961⟩⟩,⟨⟨(R u65 Z237 65),Z1212,(R u98 Z2154 98),Z3574⟩,⟨(R u15 Z519 15),Z1400,Z2610,Z3829⟩,⟨Z716,Z1529,Z2932,Z4055⟩,⟨(R u82 Z1007 82),(R u117 Z1886 117),Z3199,(R u82 Z1007 82)⟩⟩,⟨⟨(R u39 Z310 39),Z1235,Z2223,Z3617⟩,⟨(R Z563 u79 79),Z1433,Z2678,Z3868⟩,⟨(R u15 Z778 15),Z1551,Z2968,Z4118⟩,⟨(R u117 Z1064 117),(R u98 Z1944 98),(R u63 Z3268 63),(R u117 Z1064 117)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1129,Z2064,Z3460⟩,⟨Z400,(R u18 Z1303 18),(R (R Z2323 u111 111) u125 125),Z3716⟩,⟨(R u15 Z630 15),(R Z1471 u31 31),(R (R Z2778 u50 50) u53 53),Z3923⟩,⟨Z924,(R u98 Z1735 98),(R u127 (R u123 Z3057 123) 127),Z4166⟩⟩,⟨⟨(R u1 Z205 1),Z1185,(R Z2112 u97 97),Z3524⟩,⟨(R u65 Z450 65),Z1344,Z2374,Z3773⟩,⟨Z671,Z1507,Z2901,Z3959⟩,⟨(R Z967 u81 81),(R u98 Z1829 98),Z3112,(R Z967 u81 81)⟩⟩,⟨⟨Z275,Z1216,Z2166,Z3579⟩,⟨Z528,Z1404,(R (R Z2620 u55 55) u59 59),Z3837⟩,⟨Z720,Z1534,(R Z2938 u59 59),Z4062⟩,⟨(R u82 Z1012 82),(R u34 Z1906 34),Z3221,(R u82 Z1012 82)⟩⟩,⟨⟨(R u15 Z317 15),Z1248,(R Z2245 u48 48),Z3632⟩,⟨Z575,Z1439,Z2691,Z3880⟩,⟨(R u15 Z783 15),Z1618,(R Z2990 u50 50),Z4129⟩,⟨(R u18 Z1077 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3317,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1094 18),(R u39 Z2014 39),Z3324⟩,⟨Z332,Z1267,Z2269,Z3665⟩,⟨Z613,Z1452,(R u117 Z2733 117),Z3885⟩,⟨Z817,(R Z1631 u31 31),Z3003,(R (R Z4138 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1153 u31 31) u55 55),Z2077,Z3467⟩,⟨Z405,(R u82 Z1322 82),Z2329,Z3726⟩,⟨Z643,(R (R Z1495 u95 95) u125 125),(R u117 Z2788 117),Z3934⟩,⟨Z937,(R u39 Z1751 39),Z3071,Z937⟩⟩,⟨⟨(R u1 Z213 1),Z1191,(R u34 Z2125 34),Z3542⟩,⟨Z489,(R u123 Z1371 123),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3792⟩,⟨Z703,Z1514,(R (R Z2910 u119 119) u128 128),Z4040⟩,⟨(R u18 Z981 18),(R u98 Z1840 98),(R u63 Z3136 63),(R u18 Z981 18)⟩⟩,⟨⟨(R Z295 u66 66),Z1224,(R (R Z2191 u47 47) u59 59),Z3596⟩,⟨Z536,Z1415,Z2647,Z3849⟩,⟨(R u15 Z729 15),Z1540,Z2948,(R (R Z4070 u48 48) u112 112)⟩,⟨(R (R Z1046 u17 17) u53 53),(R u34 Z1922 34),(R (R Z3226 u125 125) u128 128),(R (R Z1046 u17 17) u53 53)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1113 82),(R Z2037 u48 48),Z3333⟩,⟨(R (R Z352 u79 79) u103 103),Z1280,(R Z2297 u47 47),Z3683⟩,⟨Z617,Z1457,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3902⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1653 u95 95),(R Z3015 u114 114),Z4155⟩⟩,⟨⟨Z174,(R Z1176 u95 95),(R Z2089 u33 33),Z3493⟩,⟨(R u1 Z424 1),(R u82 Z1329 82),Z2349,Z3741⟩,⟨Z653,(R (R Z1499 u95 95) u125 125),Z2859,Z3944⟩,⟨Z949,Z1781,(R Z3094 u59 59),Z949⟩⟩,⟨⟨(R u65 Z231 65),Z1208,(R u98 Z2148 98),Z3559⟩,⟨(R Z510 u66 66),Z1395,Z2594,Z3813⟩,⟨Z712,Z1526,Z2921,Z4048⟩,⟨(R u82 Z998 82),(R u39 Z1854 39),Z3194,(R u82 Z998 82)⟩⟩,⟨⟨(R u15 Z302 15),Z1228,(R u123 Z2206 123),Z3614⟩,⟨Z548,Z1426,Z2665,Z3860⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1546,(R Z2963 u125 125),Z4078⟩,⟨Z1057,(R u98 Z1938 98),(R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) 63),Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1120 82),(R (R Z2059 u103 103) u112 112),Z3341⟩,⟨Z387,(R u18 Z1290 18),Z2309,Z3690⟩,⟨(R u15 Z621 15),Z1467,Z2767,Z3912⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1657 u95 95) u128 128),(R u127 (R u123 Z3051 123) 127),Z4163⟩⟩,⟨⟨Z185,(R (R Z1181 u95 95) u119 119),Z2102,Z3500⟩,⟨(R u65 Z443 65),Z1337,Z2363,Z3765⟩,⟨(R Z665 u79 79),Z1503,(R Z2884 u55 55),(R (R Z3952 u48 48) u112 112)⟩,⟨Z962,(R u34 Z1811 34),(R u123 Z3105 123),Z962⟩⟩,⟨⟨(R u65 Z238 65),Z1213,(R u98 Z2157 98),Z3575⟩,⟨Z522,Z1401,(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨Z717,Z1530,(R Z2933 u59 59),(R (R Z4056 u48 48) u112 112)⟩,⟨(R u82 Z1008 82),(R u117 Z1888 117),Z3200,(R u82 Z1008 82)⟩⟩,⟨⟨(R u15 Z314 15),Z1236,Z2226,Z3618⟩,⟨(R Z564 u79 79),Z1436,Z2679,Z3873⟩,⟨(R u15 Z779 15),Z1552,Z2969,Z4120⟩,⟨(R u117 Z1065 117),(R u98 Z1948 98),(R u63 Z3269 63),(R u117 Z1065 117)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1130,Z2065,Z3462⟩,⟨Z401,(R u18 Z1306 18),(R Z2324 u111 111),Z3719⟩,⟨(R u15 Z631 15),(R Z1473 u31 31),(R u117 Z2781 117),Z3924⟩,⟨Z926,(R u98 Z1736 98),(R u127 (R u123 Z3061 123) 127),Z4167⟩⟩,⟨⟨(R u1 Z206 1),Z1186,(R Z2114 u97 97),Z3536⟩,⟨(R u65 Z452 65),(R (R Z1363 u31 31) u59 59),Z2375,Z3774⟩,⟨Z674,Z1508,(R (R Z2906 u119 119) u128 128),(R (R Z4025 u48 48) u112 112)⟩,⟨(R Z969 u81 81),(R u98 Z1836 98),(R Z3123 u128 128),(R Z969 u81 81)⟩⟩,⟨⟨Z281,Z1217,Z2170,Z3582⟩,⟨(R u15 Z529 15),Z1407,(R u123 Z2622 123),Z3839⟩,⟨Z721,Z1535,(R u123 Z2940 123),Z4063⟩,⟨Z1021,(R u34 Z1910 34),Z3222,Z1021⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1251,Z2253,Z3633⟩,⟨Z593,Z1440,Z2692,Z3881⟩,⟨(R u15 Z785 15),Z1623,(R Z2991 u50 50),Z4131⟩,⟨(R u18 Z1081 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3318,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1103 82),(R u39 Z2017 39),Z3325⟩,⟨(R (R Z348 u79 79) u103 103),Z1268,(R Z2270 u112 112),Z3670⟩,⟨Z614,Z1453,(R u117 Z2736 117),Z3886⟩,⟨Z820,Z1644,Z3004,(R (R Z4139 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1154 u31 31) u55 55),Z2080,Z3488⟩,⟨Z406,(R u82 Z1323 82),Z2335,Z3735⟩,⟨Z650,(R (R Z1496 u95 95) u125 125),Z2793,Z3936⟩,⟨(R Z940 u17 17),Z1754,Z3087,(R Z940 u17 17)⟩⟩,⟨⟨(R u65 Z225 65),Z1192,(R u34 Z2128 34),Z3543⟩,⟨Z497,Z1381,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3794⟩,⟨Z704,Z1515,Z2912,(R (R Z4041 u48 48) u112 112)⟩,⟨(R u18 Z983 18),(R u98 Z1841 98),(R u63 Z3137 63),(R u18 Z983 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1225,(R (R Z2193 u47 47) u59 59),Z3602⟩,⟨Z542,Z1421,Z2652,Z3854⟩,⟨(R u15 Z735 15),Z1541,(R u123 Z2952 123),Z4073⟩,⟨(R (R Z1048 u17 17) u53 53),(R u98 Z1932 98),(R (R Z3227 u125 125) u128 128),(R (R Z1048 u17 17) u53 53)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1114 82),Z2053,Z3335⟩,⟨Z353,(R Z1285 u81 81),(R Z2299 u47 47),Z3684⟩,⟨Z618,Z1464,(R (R u117 Z2751 117) u125 125),Z3903⟩,⟨(R u82 Z906 82),(R (R Z1654 u95 95) u128 128),(R u127 (R u123 Z3045 123) 127),Z4156⟩⟩,⟨⟨Z175,(R (R Z1177 u95 95) u119 119),Z2091,Z3495⟩,⟨(R u1 Z426 1),(R u82 Z1331 82),(R Z2351 u48 48),Z3745⟩,⟨Z654,Z1500,(R Z2880 u55 55),Z3945⟩,⟨Z950,Z1782,(R Z3096 u59 59),Z950⟩⟩,⟨⟨(R u65 Z232 65),Z1210,(R u98 Z2151 98),Z3566⟩,⟨Z512,Z1398,Z2598,Z3823⟩,⟨Z713,Z1527,Z2922,Z4049⟩,⟨(R u82 Z999 82),(R u39 Z1867 39),Z3196,(R u82 Z999 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1231,Z2211,Z3615⟩,⟨(R Z559 u79 79),Z1428,(R Z2670 u50 50),Z3861⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1547,Z2965,Z4114⟩,⟨(R u117 Z1058 117),(R u98 Z1942 98),(R u63 Z3265 63),(R u117 Z1058 117)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1121 82),(R (R Z2061 u103 103) u112 112),Z3424⟩,⟨Z388,(R u18 Z1293 18),Z2311,Z3704⟩,⟨(R u15 Z622 15),(R Z1469 u31 31),Z2768,Z3914⟩,⟨Z917,(R u34 Z1723 34),(R u127 (R u123 Z3055 123) 127),Z4164⟩⟩,⟨⟨Z187,Z1182,Z2103,Z3517⟩,⟨(R u65 Z446 65),Z1341,Z2364,Z3769⟩,⟨(R Z666 u79 79),Z1504,Z2897,Z3955⟩,⟨(R Z965 u81 81),(R u34 Z1813 34),(R u123 Z3106 123),(R Z965 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),Z1214,(R u98 Z2160 98),Z3577⟩,⟨(R u15 Z524 15),Z1402,(R (R Z2616 u55 55) u59 59),Z3832⟩,⟨Z718,Z1532,(R Z2934 u59 59),Z4059⟩,⟨(R u82 Z1009 82),(R u117 Z1898 117),Z3201,(R u82 Z1009 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1239,Z2231,Z3619⟩,⟨Z565,Z1437,Z2680,Z3874⟩,⟨(R u15 Z780 15),Z1606,Z2977,(R (R Z4124 u48 48) u112 112)⟩,⟨(R u117 Z1069 117),(R u98 Z1950 98),(R u63 Z3271 63),(R u117 Z1069 117)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1135,Z2067,Z3463⟩,⟨Z402,Z1311,(R (R Z2325 u111 111) u125 125),Z3721⟩,⟨(R u15 Z632 15),Z1478,(R u117 Z2782 117),Z3929⟩,⟨Z934,(R u98 Z1739 98),(R u127 (R u123 Z3062 123) 127),Z934⟩⟩,⟨⟨(R u1 Z207 1),Z1187,(R Z2115 u97 97),Z3538⟩,⟨Z455,(R (R Z1364 u31 31) u59 59),(R Z2376 u112 112),Z3787⟩,⟨Z675,Z1509,(R (R Z2907 u119 119) u128 128),Z4034⟩,⟨Z970,(R u98 Z1837 98),(R u63 Z3125 63),Z970⟩⟩,⟨⟨Z287,Z1218,Z2172,Z3589⟩,⟨(R u15 Z530 15),Z1410,(R u123 Z2628 123),Z3840⟩,⟨Z723,Z1536,(R u123 Z2941 123),Z4064⟩,⟨Z1023,(R u34 Z1911 34),Z3223,Z1023⟩⟩,⟨⟨(R u39 Z319 39),(R Z1256 u17 17),Z2258,Z3635⟩,⟨Z594,Z1442,(R Z2694 u114 114),Z3882⟩,⟨Z794,(R Z1628 u31 31),Z2992,Z4132⟩,⟨(R u18 Z1083 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3319,(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1107 82),(R u39 Z2021 39),Z3327⟩,⟨(R (R Z350 u79 79) u103 103),Z1273,Z2276,Z3680⟩,⟨Z615,Z1454,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3896⟩,⟨(R (R Z825 u79 79) u112 112),Z1646,Z3010,(R (R Z4140 u48 48) u112 112)⟩⟩,⟨⟨Z139,(R (R Z1155 u31 31) u55 55),Z2083,Z3489⟩,⟨(R u1 Z417 1),(R u82 Z1325 82),Z2337,Z3737⟩,⟨Z651,(R (R Z1497 u95 95) u125 125),Z2794,Z3937⟩,⟨(R Z941 u17 17),(R u39 Z1763 39),(R Z3092 u59 59),(R Z941 u17 17)⟩⟩,⟨⟨(R u65 Z226 65),Z1197,(R u34 Z2131 34),Z3547⟩,⟨Z498,(R Z1388 u95 95),(R u117 Z2525 117),Z3800⟩,⟨Z705,Z1519,Z2919,Z4044⟩,⟨(R u18 Z985 18),Z1850,(R u63 Z3140 63),(R u18 Z985 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1226,(R (R Z2195 u47 47) u59 59),Z3603⟩,⟨Z546,Z1423,Z2655,Z3858⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1542,(R u123 Z2953 123),Z4075⟩,⟨Z1051,(R u98 Z1936 98),(R Z3228 u125 125),Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1115 82),Z2056,Z3337⟩,⟨Z362,(R Z1286 u81 81),(R Z2300 u47 47),Z3686⟩,⟨(R u15 Z619 15),Z1465,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3908⟩,⟨(R u82 Z907 82),(R (R Z1655 u95 95) u128 128),(R u127 (R u123 Z3049 123) 127),Z4157⟩⟩,⟨⟨Z176,(R (R Z1179 u95 95) u119 119),Z2094,Z3496⟩,⟨(R u65 Z437 65),(R u82 Z1332 82),Z2361,Z3756⟩,⟨Z663,Z1501,(R Z2881 u55 55),Z3946⟩,⟨Z960,(R (R Z1793 u97 97) u103 103),(R u123 Z3099 123),Z960⟩⟩,⟨⟨(R u65 Z233 65),Z1211,(R u98 Z2152 98),Z3572⟩,⟨(R u15 Z518 15),Z1399,Z2604,Z3826⟩,⟨Z715,Z1528,Z2931,Z4050⟩,⟨(R u82 Z1000 82),(R (R Z1877 u33 33) u53 53),Z3198,(R u82 Z1000 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1234,(R Z2218 u111 111),Z3616⟩,⟨(R Z561 u79 79),Z1432,(R Z2671 u50 50),Z3866⟩,⟨Z777,Z1548,Z2966,(R (R Z4115 u48 48) u112 112)⟩,⟨Z1063,(R u98 Z1943 98),(R u63 Z3266 63),Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1126,(R (R Z2062 u103 103) u112 112),Z3449⟩,⟨Z396,(R u18 Z1299 18),Z2320,Z3706⟩,⟨Z628,(R Z1470 u31 31),(R (R Z2776 u50 50) u53 53),Z3916⟩,⟨Z922,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 (R u123 Z3056 123) 127),Z4165⟩⟩,⟨⟨(R Z190 u66 66),Z1184,Z2109,Z3521⟩,⟨(R u65 Z449 65),Z1343,Z2365,Z3771⟩,⟨(R Z670 u79 79),Z1506,Z2898,Z3957⟩,⟨(R Z966 u81 81),(R u98 Z1826 98),Z3111,(R Z966 u81 81)⟩⟩,⟨⟨Z244,Z1215,(R u98 Z2161 98),Z3578⟩,⟨(R u15 Z525 15),Z1403,(R (R Z2619 u55 55) u59 59),Z3835⟩,⟨Z719,Z1533,(R Z2935 u59 59),Z4061⟩,⟨(R u82 Z1011 82),(R (R Z1900 u97 97) u103 103),Z3220,(R u82 Z1011 82)⟩⟩,⟨⟨(R u39 Z316 39),Z1247,Z2233,Z3620⟩,⟨Z571,Z1438,Z2690,Z3875⟩,⟨(R u15 Z782 15),Z1617,Z2978,Z4127⟩,⟨(R Z1070 u81 81),(R u39 Z1971 39),(R u63 Z3273 63),(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1141,Z2070,Z3464⟩,⟨Z403,(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3722⟩,⟨(R u15 Z633 15),Z1481,(R u117 Z2783 117),Z3930⟩,⟨Z935,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 (R u123 Z3063 123) 127),Z935⟩⟩,⟨⟨(R u1 Z211 1),Z1189,(R u34 Z2119 34),Z3539⟩,⟨Z459,(R (R Z1366 u31 31) u59 59),(R Z2377 u112 112),Z3789⟩,⟨Z701,Z1510,(R Z2908 u119 119),Z4035⟩,⟨(R u18 Z971 18),(R u98 Z1838 98),(R u63 Z3127 63),(R u18 Z971 18)⟩⟩,⟨⟨Z288,Z1222,Z2174,Z3591⟩,⟨(R u15 Z531 15),Z1412,(R u123 Z2635 123),Z3841⟩,⟨(R u15 Z725 15),Z1538,(R u123 Z2942 123),Z4068⟩,⟨Z1025,(R u34 Z1916 34),(R (R Z3224 u125 125) u128 128),Z1025⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z1260 u17 17),Z2259,Z3639⟩,⟨Z599,Z1444,(R Z2697 u114 114),Z3883⟩,⟨Z814,(R Z1629 u31 31),Z2997,(R (R Z4135 u48 48) u112 112)⟩,⟨(R u18 Z1087 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3321,(R u18 Z1087 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
