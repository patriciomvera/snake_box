import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2568496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 639011) (lf 90119) (lf 90119)) (lf 1384489) (lf 129206375243915) (lf 68727329415253)) (node (node (lf 918828891648401546) (lf 133053792796736) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688749) (lf 16443416787) (lf 3277083)) (node (lf 47830836371475) (lf 12282290327) (lf 16980353229) (lf 3277145)) (node (lf 1288046537603203086) (lf 139100905971869) (lf 131407546245291) (lf 131951059927056))) (node (node (node (lf 4764917767) (lf 100067235512366) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 14027432077) (lf 843863)) (node (node (lf 1187857) (lf 16107044942) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 122610110881991) (lf 3326245)) (node (lf 48929945346057) (lf 1581225) (lf 1053968771944571042) (lf 3342697)) (node (lf 53330676293661) (lf 598083) (lf 110016824868412175078228012) (lf 15369175064))) (node (node (node (lf 84122371432583) (lf 12214362166) (lf 84122371432583) (lf 84122371432583)) (lf 8633859947400709554314) (lf 53331750412305) (lf 139104597410012)) (node (node (lf 1204243) (lf 16241279072) (lf 1204243) (lf 1204243)) (lf 63225878470707) (lf 119311441764505) (lf 3506491)) (node (lf 32437673615379) (lf 103366643826842) (lf 128108608643271) (lf 3277173)) (node (lf 1368227) (lf 98531217821732469624815622) (lf 16175194287) (lf 10469810204))) (node (node (node (lf 10403045515) (lf 12483076154) (lf 10403045515) (lf 10403045515)) (lf 8707709976289488486540) (lf 133605092925651) (lf 3482023)) (node (node (lf 29138736029715) (lf 133056611369066) (lf 29138736029715) (lf 29138736029715)) (lf 7852236853) (lf 14161633435) (lf 3342661)) (node (lf 85835946946058649289785356) (lf 95509714816837451367415836) (lf 132506789404873) (lf 83572547584016)) (node (lf 30239724199943) (lf 14027399367) (lf 1085498367650955440) (lf 827422)))) (node (node (node (node (lf 1204359) (lf 786467) (lf 1204359) (lf 1204359)) (lf 7046766601) (lf 6241755211) (lf 16443662549)) (node (node (lf 43432789811215) (lf 786499) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446959) (lf 16443482325) (lf 3522845)) (node (lf 84023517546404981246148614) (lf 12282405017) (lf 139103053652125) (lf 3408225)) (node (lf 35736342749213) (lf 9298023808193998979228) (lf 1071986469458690250) (lf 10200793112))) (node (node (node (lf 11208302727) (lf 11677581358) (lf 11208302727) (lf 11208302727)) (lf 90068884532266470469812234) (lf 1504246261309063238) (lf 16443580633)) (node (node (lf 82209907356971112272592904) (lf 14362124374) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751766673) (lf 999917878962176150) (lf 3326251)) (node (lf 10330573015638421438472) (lf 1531963) (lf 860261) (lf 3506539)) (node (lf 53330676293649) (lf 11953940565911115726914) (lf 139104127639757) (lf 133051108442136))) (node (node (node (lf 1138699) (lf 12214640694) (lf 1138699) (lf 1138699)) (lf 7315267629) (lf 62128917192777) (lf 1139544861982818492)) (node (node (lf 3422773267) (lf 15705350250) (lf 3422773267) (lf 3422773267)) (lf 102816485367955) (lf 14564368537) (lf 3375425)) (node (lf 10537361555) (lf 35738222026805) (lf 131407143526567) (lf 3252619)) (node (lf 10773348927599370633250) (lf 127008023044231) (lf 1080995317913796782) (lf 133051376877596))) (node (node (node (lf 13624369291) (lf 131953878499386) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417102) (lf 14430134419) (lf 3178761)) (node (node (lf 117108257235091) (lf 138554706460786) (lf 117108257235091) (lf 117108257235091)) (lf 12148170901) (lf 122060556288154) (lf 3244363)) (node (lf 121506840682651) (lf 106115557187741) (lf 16175145161) (lf 10939924496)) (node (lf 96218610196615) (lf 14564335817) (lf 7852679219) (lf 16107044894)))) (node (node (node (node (lf 1335443) (lf 15436374118) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 5436448781) (lf 16980549845)) (node (node (lf 25840603750407) (lf 16241279043) (lf 25840603750407) (lf 25840603750407)) (lf 35737416572945) (lf 5973401671) (lf 3473695)) (node (lf 118207768879239) (lf 1581239) (lf 1585320401323098192) (lf 3539297)) (node (lf 53328528793625) (lf 175926223011872) (lf 1071985919098699946) (lf 100065759117336))) (node (node (node (lf 13355835527) (lf 15369355310) (lf 13355835527) (lf 13355835527)) (lf 102815948431499) (lf 1712209) (lf 16376463576)) (node (node (lf 114909770817679) (lf 131955757547606) (lf 114909770817679) (lf 114909770817679)) (lf 132504104607913) (lf 1777753) (lf 3522863)) (node (lf 14563942553) (lf 1414163272302936090) (lf 1908965) (lf 3285391)) (node (lf 106113677861009) (lf 1745101) (lf 139104396091565) (lf 95667980976156))) (node (node (node (lf 2885804043) (lf 131953610063926) (lf 2885804043) (lf 2885804043)) (lf 11611234445) (lf 132505178579089) (lf 3162371)) (node (node (lf 10403111059) (lf 16242221170) (lf 10403111059) (lf 10403111059)) (lf 133602945163411) (lf 14967087307) (lf 3506497)) (node (lf 12550627475) (lf 68723570860085) (lf 1071984270166999206) (lf 3449251)) (node (lf 1482921) (lf 5436416071) (lf 1657386792527724592) (lf 11677319198))) (node (node (node (lf 86321394720907) (lf 12885540928) (lf 86321394720907) (lf 86321394720907)) (lf 792729753094504590) (lf 1744981) (lf 3457297)) (node (lf 954862087519248530) (lf 2007221) (lf 68725987057749) (lf 3457359)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 59930565173323) (lf 105562780467216)) (node (lf 100617059360903) (lf 14564270217) (lf 134706483716275) (lf 11678277678)))) (node (node (node (node (lf 1543626759) (lf 16241279011) (lf 1543626759) (lf 1543626759)) (lf 1384585) (lf 15906480331) (lf 9298262528114529304756)) (node (node (lf 96216999387275) (lf 827470) (lf 96216999387275) (lf 96216999387275)) (lf 97318524526737) (lf 12617969311018801217558) (lf 3195173)) (node (lf 819738705199775878) (lf 12953493657) (lf 12986944727638820388896) (lf 3342691)) (node (lf 35736342732825) (lf 106115489988768) (lf 62129722712109) (lf 10201186328))) (node (node (node (lf 7305658333200028598407) (lf 133052584837166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167055019) (lf 53331750412361) (lf 1711436585662906428)) (node (node (lf 7674638247921714299016) (lf 1876064) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827363070096) (lf 53332287332377) (lf 3522871)) (node (lf 17044376608779) (lf 103916399583387) (lf 7047274567) (lf 3482023)) (node (lf 105563922038928) (lf 1630279) (lf 9298226494919463764140) (lf 10469531676))) (node (node (node (lf 9597722763) (lf 12482797626) (lf 9597722763) (lf 9597722763)) (lf 15906250925) (lf 131955422757008) (lf 3293443)) (node (node (lf 14161240211) (lf 131956831289446) (lf 14161240211) (lf 14161240211)) (lf 8929061900174174208146) (lf 14832722075) (lf 3195205)) (node (lf 33537051025429) (lf 68723839311925) (lf 1908841) (lf 3391869)) (node (lf 1876149) (lf 5973352521) (lf 1085498367919587536) (lf 548894))) (node (node (node (lf 95118293082253) (lf 15369502784) (lf 95118293082253) (lf 95118293082253)) (lf 1071953480082833550) (lf 6241820693) (lf 3277079)) (node (lf 30238650343447) (lf 3691307031) (lf 68725987057693) (lf 3359063)) (node (lf 17044242358287) (lf 139101174472885) (lf 1630362445917274154) (lf 9664462864)) (node (lf 6715398561535624495238) (lf 12175202411205714526218) (lf 134156727894194) (lf 12483584058))))) (node (node (node (node (node (lf 548871) (lf 1335374) (lf 548871) (lf 548871)) (lf 7046766631) (lf 15772246155) (lf 68727329415221)) (node (node (lf 918828892453707914) (lf 138551351017536) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416622121) (lf 14295916693) (lf 3293467)) (node (lf 30238650327047) (lf 100617327796375) (lf 14832738461) (lf 3244381)) (node (lf 1318945) (lf 139100905906333) (lf 130307900334283) (lf 133050571571216))) (node (node (node (lf 4765048839) (lf 102266258800686) (lf 4765048839) (lf 4765048839)) (lf 58827831894059) (lf 15906611405) (lf 843831)) (node (node (lf 44531361898509) (lf 16241279054) (lf 44531361898509) (lf 44531361898509)) (lf 106114751783057) (lf 118211661586583) (lf 3162407)) (node (lf 10330320810210796666888) (lf 1581209) (lf 1089997568963535010) (lf 3359083)) (node (lf 35736342700049) (lf 630851) (lf 139104396091627) (lf 126454038577176))) (node (node (node (lf 92919001391241) (lf 12214452278) (lf 92919001391241) (lf 92919001391241)) (lf 8633913990596238000266) (lf 62127843434513) (lf 139104597409980)) (node (node (lf 1543675923) (lf 16912449632) (lf 1543675923) (lf 1543675923)) (lf 63225878437907) (lf 14564384969) (lf 3522875)) (node (lf 32437673615371) (lf 103366643761306) (lf 131407277777095) (lf 3309941)) (node (lf 1400995) (lf 127008023060679) (lf 16040943847) (lf 126454307012636))) (node (node (node (lf 11476787339) (lf 15369453626) (lf 11476787339) (lf 11476787339)) (lf 1433647) (lf 118211795902611) (lf 3514795)) (node (node (lf 29139004497941) (lf 138554169589866) (lf 29139004497941) (lf 29139004497941)) (lf 11363716799950764785684) (lf 122060556353738) (lf 3211591)) (node (lf 85837127663781805736280084) (lf 95509714830349899516968988) (lf 132506789404841) (lf 85771570872336)) (node (lf 56628540203047) (lf 14564270279) (lf 1085497268139327664) (lf 1875998)))) (node (node (node (node (lf 1335431) (lf 1335392) (lf 1335431) (lf 1335431)) (lf 11879653543) (lf 7315497035) (lf 16443662517)) (node (node (lf 43433863553039) (lf 15435874371) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688721) (lf 14832803989) (lf 3359007)) (node (lf 100615582834835) (lf 1499317) (lf 1135028616360984732) (lf 3473761)) (node (lf 53328528793629) (lf 1581121) (lf 1071986469458690218) (lf 10200834072))) (node (node (node (lf 13355786375) (lf 117659421818926) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 1504246261309063182) (lf 2007273)) (node (node (lf 82209907429036952849072140) (lf 15369683030) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132504104607917) (lf 972895731106496662) (lf 3359023)) (node (lf 10268893333) (lf 33539064422427) (lf 893029) (lf 3539307)) (node (lf 88521223381137) (lf 1679561) (lf 139104127639725) (lf 138548666662936))) (node (node (node (lf 1006739467) (lf 15369420854) (lf 1006739467) (lf 1006739467)) (lf 7315365933) (lf 53331750363153) (lf 1139544861982818492)) (node (node (lf 10134659219) (lf 16107044965) (lf 10134659219) (lf 10134659219)) (lf 133603213615283) (lf 14564270233) (lf 3408193)) (node (lf 102814874558603) (lf 35738222026781) (lf 127008828350631) (lf 3277175)) (node (lf 1417379) (lf 117661167575174) (lf 1974385) (lf 138548935098396))) (node (node (node (lf 13624500363) (lf 133053390143546) (lf 13624500363) (lf 13624500363)) (lf 1360113478899384334) (lf 133605092909203) (lf 3326217)) (node (lf 99516339658901) (lf 16443154611) (lf 120960373571738) (lf 3342667)) (node (lf 86322065875085) (lf 139101174472891) (lf 16175145129) (lf 95667175669776)) (node (lf 127005338443943) (lf 15638077641) (lf 7718330419) (lf 16241279006)))) (node (node (node (node (lf 89070240874630) (lf 15704809578) (lf 89070240874630) (lf 89070240874630)) (lf 1450153) (lf 7315628109) (lf 16980549813)) (node (node (lf 43432789794823) (lf 16912449603) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446953) (lf 48934106488855) (lf 3490079)) (node (lf 118209782161559) (lf 12282306713) (lf 1585320401323098144) (lf 3162467)) (node (lf 35736342749201) (lf 1441187618913386528) (lf 1941613) (lf 102264782405656))) (node (node (node (lf 11208417415) (lf 126455514972206) (lf 11208417415) (lf 11208417415)) (lf 129205167038635) (lf 53331750412365) (lf 2072701)) (node (node (lf 97317584773261) (lf 133055269191766) (lf 97317584773261) (lf 97317584773261)) (lf 132503030800529) (lf 53332287348821) (lf 3473717)) (node (lf 7969714099905612644488) (lf 1414162721943142426) (lf 1941733) (lf 3375473)) (node (lf 88521156264080) (lf 1876173) (lf 132507057627309) (lf 100066027552796))) (node (node (node (lf 5033287691) (lf 133053121708086) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 132505178546321) (lf 3187075)) (node (node (lf 12013723795) (lf 16912449637) (lf 12013723795) (lf 12013723795)) (lf 133603213598867) (lf 14967087259) (lf 3522881)) (node (lf 12550627467) (lf 68723570860077) (lf 1044962122311188646) (lf 3187075)) (node (lf 1876137) (lf 5973286983) (lf 1657386792259289136) (lf 12214255646))) (node (node (node (lf 95117487743115) (lf 117660629778496) (lf 95117487743115) (lf 95117487743115)) (lf 1071953480082866342) (lf 6241853525) (lf 3490065)) (node (lf 1237015) (lf 16443220149) (lf 53332555767837) (lf 3490127)) (node (lf 8117414157133615939732) (lf 139100906021037) (lf 59930564976683) (lf 9664225296)) (node (lf 127005875364007) (lf 15638012041) (lf 134706483585203) (lf 12214255651)))) (node (node (node (node (lf 2617368583) (lf 16241680498) (lf 2617368583) (lf 2617368583)) (lf 1908905) (lf 13758980237) (lf 942183)) (node (node (lf 96216999387271) (lf 1876046) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849709) (lf 122610110882003) (lf 3227941)) (node (lf 963853893275631750) (lf 1581237) (lf 1859683) (lf 3178857)) (node (lf 53328528777241) (lf 581699) (lf 68727060930637) (lf 117657945423896))) (node (node (node (lf 13745036271623) (lf 138550143057966) (lf 13745036271623) (lf 13745036271623)) (lf 129204361715851) (lf 62127843434569) (lf 1711436585126035516)) (node (node (lf 7674638256168252850316) (lf 15435874400) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 53332287234073) (lf 3359035)) (node (lf 32437673631771) (lf 102816351084699) (lf 7047274535) (lf 3506545)) (node (lf 319523) (lf 47834058006599) (lf 9298240007367613317292) (lf 10469621788))) (node (node (node (lf 10403029131) (lf 12482887738) (lf 10403029131) (lf 10403029131)) (lf 12684992653) (lf 131955422724240) (lf 3326211)) (node (node (lf 14161436819) (lf 133056342933606) (lf 14161436819) (lf 14161436819)) (lf 1482805) (lf 14967005387) (lf 3227973)) (node (lf 51129237069837) (lf 68723839311917) (lf 62129454243913) (lf 3416479)) (node (lf 1026919682631073954) (lf 5436416009) (lf 1085498367919587504) (lf 639006))) (node (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 1071952929991475342) (lf 7852433429) (lf 3424537)) (node (lf 47830836387863) (lf 1396146124410372118) (lf 12839492372788570325020) (lf 3539287)) (node (lf 1288047087694594070) (lf 106115557073053) (lf 1630361895557480490) (lf 9664503824)) (node (lf 8486322024707362447522) (lf 12175328511995280900106) (lf 134156727763122) (lf 12885426211))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362001443) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670217) (lf 128656552321162) (lf 13724904574675183108148)) (node (node (lf 1171471) (lf 639043) (lf 1171471) (lf 1171471)) (lf 62125695688745) (lf 14832836821) (lf 3391773)) (node (lf 47830836371463) (lf 100617260679318) (lf 16980353181) (lf 3318163)) (node (lf 18144022470681) (lf 7084401006900703232156) (lf 130307900334251) (lf 138548129792016))) (node (node (node (lf 9597689991) (lf 105564793733166) (lf 9597689991) (lf 9597689991)) (lf 58827026554891) (lf 14832738445) (lf 712759)) (node (node (lf 44532435656719) (lf 16912449614) (lf 44532435656719) (lf 44532435656719)) (lf 132504104607919) (lf 122609976533143) (lf 3326247)) (node (lf 10330573015638421454868) (lf 1384601) (lf 1089999767986790562) (lf 3391851)) (node (lf 53328528744465) (lf 696387) (lf 132507057873101) (lf 128653061865496))) (node (node (node (lf 110511187435657) (lf 117659958689846) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 62128917192781) (lf 139104597278908)) (node (node (lf 1812111379) (lf 15435874405) (lf 1812111379) (lf 1812111379)) (lf 102816619602099) (lf 119311441666201) (lf 3277117)) (node (lf 10404224881745549475850) (lf 102816283967642) (lf 131407277777063) (lf 3342709)) (node (lf 1466531) (lf 118210990497927) (lf 16040943791) (lf 128653330300956))) (node (node (node (lf 13624270987) (lf 126456320278586) (lf 13624270987) (lf 13624270987)) (lf 26941189349391) (lf 16309199059) (lf 3547567)) (node (node (lf 46731190542357) (lf 133057014022256) (lf 46731190542357) (lf 46731190542357)) (lf 1482931) (lf 999920077649821850) (lf 3342663)) (node (lf 85837127663781805736280076) (lf 106115557187765) (lf 15638257865) (lf 9663922192)) (node (lf 88859811120682653817520134) (lf 15638012103) (lf 1990771) (lf 15435874334)))) (node (node (node (node (lf 1204363) (lf 1335397) (lf 1204363) (lf 1204363)) (lf 1384615) (lf 6241787981) (lf 139104664576213)) (node (node (lf 43432789794827) (lf 15704342595) (lf 43432789794827) (lf 43432789794827)) (lf 35737416605713) (lf 9003002018649834406036) (lf 3408159)) (node (lf 118207768879251) (lf 12953510057) (lf 1827031) (lf 3490145)) (node (lf 18144022437905) (lf 1441187618913386528) (lf 1071986469458493610) (lf 10939990040))) (node (node (node (lf 10134610055) (lf 11677728814) (lf 10134610055) (lf 10134610055)) (lf 96218878664843) (lf 1504246261309030414) (lf 2007257)) (node (node (lf 82209907429036952849072136) (lf 126458199326806) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030833297) (lf 999917878962077846) (lf 3457327)) (node (lf 10805780629) (lf 1414163272303001642) (lf 958565) (lf 3244397)) (node (lf 106113677893785) (lf 1745097) (lf 130307900154029) (lf 10469228572))) (node (node (node (lf 5033271307) (lf 126456051843126) (lf 5033271307) (lf 5033271307)) (lf 11879686315) (lf 62128917192721) (lf 1958111)) (node (node (lf 12013707411) (lf 16108003440) (lf 12013707411) (lf 12013707411)) (lf 102816619585683) (lf 977398781112287384) (lf 3440961)) (node (lf 10537361547) (lf 68723839311931) (lf 131407143297191) (lf 3309943)) (node (lf 1482915) (lf 126457260597382) (lf 1657386792527921232) (lf 286750))) (node (node (node (lf 9887797121270329483274) (lf 138550948364346) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1360112928808026126) (lf 16309182611) (lf 3195149)) (node (lf 117108525703317) (lf 1548469) (lf 122059885199514) (lf 3359055)) (node (lf 103914386186389) (lf 103916399665309) (lf 8855486620552901755048) (lf 100065222246416)) (node (lf 127005875314855) (lf 14027399305) (lf 13651113095330339110962) (lf 16912449566)))) (node (node (node (node (lf 1105927) (lf 16107044899) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 14027432139) (lf 16443416757)) (node (node (lf 43433863536647) (lf 14362001486) (lf 43433863536647) (lf 43433863536647)) (lf 62126769446929) (lf 5973401623) (lf 3522847)) (node (lf 118209782145171) (lf 1499305) (lf 1585320401323032608) (lf 3195235)) (node (lf 53328528793617) (lf 175926222913568) (lf 68727060930667) (lf 105563317338136))) (node (node (node (lf 13355901063) (lf 128654538260526) (lf 13355901063) (lf 13355901063)) (lf 129204227498123) (lf 62127843434573) (lf 1711436585663037532)) (node (node (lf 6493974569610265067656) (lf 138552827412566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607889) (lf 53332287348809) (lf 3359031)) (node (lf 1269787) (lf 103916399648939) (lf 2007269) (lf 3408241)) (node (lf 105563922071704) (lf 1876181) (lf 139104127393965) (lf 102265050841116))) (node (node (node (lf 2885902347) (lf 138550679928886) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 131955422757064) (lf 3227907)) (node (node (lf 14161207443) (lf 16913309820) (lf 14161207443) (lf 14161207443)) (lf 6863008549520194945170) (lf 14832787659) (lf 3547567)) (node (lf 837755303000948874) (lf 68723570860061) (lf 1071984270166769830) (lf 3219847)) (node (lf 1482925) (lf 7047028807) (lf 132507192107241) (lf 12482723870))) (node (node (node (lf 112709673787531) (lf 12885688384) (lf 112709673787531) (lf 112709673787531)) (lf 8781442908838841073806) (lf 7852466261) (lf 3522833)) (node (lf 17044108140563) (lf 1499191) (lf 68725987057741) (lf 3539279)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 1630362445917470794) (lf 9664315408)) (node (lf 127005338427527) (lf 1663051) (lf 133605898215603) (lf 12215148598)))) (node (node (node (node (lf 4764852231) (lf 16912449571) (lf 4764852231) (lf 4764852231)) (lf 15637749897) (lf 14832771277) (lf 942167)) (node (node (lf 79174434898054) (lf 15435874382) (lf 79174434898054) (lf 79174434898054)) (lf 106114751783081) (lf 119311441748167) (lf 3260709)) (node (lf 1253401) (lf 1482905) (lf 106994141352965631956762658) (lf 3211625)) (node (lf 35736342732817) (lf 614467) (lf 68727060930605) (lf 10201333784))) (node (node (node (lf 22541666230281) (lf 102266795671606) (lf 22541666230281) (lf 22541666230281)) (lf 129205167022219) (lf 44535523123217) (lf 139104664527037)) (node (node (lf 7674638256168252850312) (lf 15704342624) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32439284441139) (lf 12691760790363645214744) (lf 3391803)) (node (lf 32437539397651) (lf 846779546229620890) (lf 6913024039) (lf 3539313)) (node (lf 352291) (lf 56630687948871) (lf 16175194347) (lf 117658213859356))) (node (node (node (lf 11476770955) (lf 117660227125306) (lf 11476770955) (lf 11476770955)) (lf 15906349229) (lf 1728595) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852171315) (lf 14967005339) (lf 3260741)) (node (lf 51131384569883) (lf 68723839311901) (lf 13282128667113555558440) (lf 3539325)) (node (lf 1368103) (lf 7047159881) (lf 8892402629997261095088) (lf 14362001438))) (node (node (node (lf 112711552868493) (lf 128655746220096) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 14564368595) (lf 3522841)) (node (lf 47832447000599) (lf 12282388647) (lf 16980353237) (lf 3178841)) (node (lf 1288047087694594062) (lf 139101174472877) (lf 131407546245347) (lf 15369109520)) (node (lf 8486285992611741450374) (lf 15772262603) (lf 133605831098546) (lf 12886237248))))) (node (node (node (node (node (lf 1138823) (lf 14362632278) (lf 1138823) (lf 1138823)) (lf 7046832169) (lf 1679437) (lf 16980549875)) (node (node (lf 25840603766799) (lf 14362001475) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622097) (lf 16443449557) (lf 3490077)) (node (lf 47832447049751) (lf 12953510069) (lf 139103053717661) (lf 3375457)) (node (lf 18144022470673) (lf 9298023808194401697964) (lf 131407411962027) (lf 85772107743256))) (node (node (node (lf 10134560903) (lf 11677491246) (lf 10134560903) (lf 10134560903)) (lf 90067113590792198824411146) (lf 15906480269) (lf 1684408939645157430)) (node (node (lf 44533509398541) (lf 14362083414) (lf 44533509398541) (lf 44533509398541)) (lf 132503030849681) (lf 999917878962176198) (lf 3244331)) (node (lf 10330573015638421454856) (lf 864791196094234776) (lf 827491) (lf 3457387)) (node (lf 53330676293657) (lf 696393) (lf 132507057873069) (lf 131951596797976))) (node (node (node (lf 900812294652502150) (lf 12214599734) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094042157) (lf 53331750395921) (lf 139104060407996)) (node (node (lf 1812127763) (lf 15436914790) (lf 1812127763) (lf 1812127763)) (lf 133602945179827) (lf 14564384921) (lf 3350935)) (node (lf 102814874558611) (lf 1548349) (lf 131407143526599) (lf 3211639)) (node (lf 1859747) (lf 127007083520135) (lf 16040911023) (lf 131951865233436))) (node (node (node (lf 11476885643) (lf 128655343566906) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417126) (lf 16309215443) (lf 3383707)) (node (node (lf 86321931657363) (lf 138554572243056) (lf 86321931657363) (lf 86321931657363)) (lf 12685058227) (lf 122060556353690) (lf 3162443)) (node (lf 85837127663781805736230924) (lf 106115557187757) (lf 15638257833) (lf 9663963152)) (node (lf 100617059377319) (lf 13490512009) (lf 7852679267) (lf 15704342558)))) (node (node (node (node (lf 1335435) (lf 15435874339) (lf 1335435) (lf 1335435)) (lf 11342766217) (lf 7315529805) (lf 139104664576181)) (node (node (lf 43433863536651) (lf 16107044931) (lf 43433863536651) (lf 43433863536651)) (lf 62126769446957) (lf 1761367) (lf 3440927)) (node (lf 100615582834823) (lf 12953510041) (lf 53332555800657) (lf 3514795)) (node (lf 35736342749209) (lf 175926223011888) (lf 1062978719843958954) (lf 95667712540696))) (node (node (node (lf 11208351879) (lf 11677769774) (lf 11208351879) (lf 11208351879)) (lf 129204361732267) (lf 1504245711217672206) (lf 1908953)) (node (node (lf 88520417992845) (lf 128657222615126) (lf 88520417992845) (lf 88520417992845)) (lf 106114751733905) (lf 999917328870719638) (lf 3506479)) (node (lf 10268876937) (lf 1414163272303001626) (lf 1876195) (lf 3309933)) (node (lf 106113677893777) (lf 1876169) (lf 139104396091597) (lf 10469269532))) (node (node (node (lf 1812062219) (lf 128655075131446) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 101553901283135817486237712) (lf 1949918)) (node (node (lf 14161191059) (lf 16241279077) (lf 14161191059) (lf 14161191059)) (lf 133603213631667) (lf 14967087315) (lf 3473729)) (node (lf 12550643867) (lf 33539064504349) (lf 1071984270166999238) (lf 3342711)) (node (lf 1417385) (lf 1646665) (lf 1657386792527921200) (lf 1335326))) (node (node (node (lf 9887797121271134789642) (lf 12885450816) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 97318524477583) (lf 1089988771796639890) (lf 3326221)) (node (lf 954862087250813074) (lf 1482901) (lf 1810525) (lf 3408207)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 1925227) (lf 102264245534736)) (node (lf 127004935774343) (lf 15638143177) (lf 134706483716307) (lf 11677319203)))) (node (node (node (node (lf 1006706695) (lf 16107462768) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 14832738507) (lf 139104664330421)) (node (node (lf 43433863667727) (lf 786510) (lf 43433863667727) (lf 43433863667727)) (lf 106114751783085) (lf 5839052823) (lf 3178789)) (node (lf 118209782145159) (lf 1499289) (lf 1585320401054597152) (lf 3309923)) (node (lf 53330676293663) (lf 12953460897) (lf 62129722712141) (lf 10201096216))) (node (node (node (lf 13356032135) (lf 131953073193006) (lf 13356032135) (lf 13356032135)) (lf 102816082649227) (lf 44535523155985) (lf 1711436585663037500)) (node (node (lf 7674566190327676371080) (lf 827488) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827497320616) (lf 53332287348761) (lf 3424567)) (node (lf 17044376608787) (lf 103916399648923) (lf 1892455) (lf 3457393)) (node (lf 105563922071696) (lf 125358554317000) (lf 8855504637150434525356) (lf 105563585773596))) (node (node (node (lf 5033385995) (lf 105565599039546) (lf 5033385995) (lf 5033385995)) (lf 11879686285) (lf 114912656949392) (lf 3260675)) (node (node (lf 12013756563) (lf 128658296356966) (lf 12013756563) (lf 12013756563)) (lf 8929043885775664726162) (lf 14832787611) (lf 3178821)) (node (lf 1286173) (lf 35738221977629) (lf 1071983720075411622) (lf 3375485)) (node (lf 1876141) (lf 4899528713) (lf 132507057856689) (lf 12885426206))) (node (node (node (lf 95118293049483) (lf 12885729344) (lf 95118293049483) (lf 95118293049483)) (lf 1071953480082866318) (lf 5973385237) (lf 3162391)) (node (lf 17044108140551) (lf 3691405351) (lf 53332555702301) (lf 3211601)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 1630362445917470762) (lf 117657408552976)) (node (lf 127005875298439) (lf 58829174300683) (lf 134156727894226) (lf 12482723875)))) (node (node (node (node (lf 2617434119) (lf 16912769148) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 15906513101) (lf 942135)) (node (node (lf 95667109314694) (lf 15704342606) (lf 95667109314694) (lf 95667109314694)) (lf 97318524493969) (lf 119311441748119) (lf 3309861)) (node (lf 48929945346069) (lf 12953395353) (lf 133606435250403) (lf 3309929)) (node (lf 53328528777233) (lf 811075) (lf 110016382146554406048989228) (lf 10201374744))) (node (node (node (lf 9740205152083120300038) (lf 105565330604086) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 6862972516324592599178) (lf 62128917192783) (lf 139104127525053)) (node (node (lf 7674638256168252833928) (lf 16107044960) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878454323) (lf 14564384981) (lf 3473723)) (node (lf 32437539397643) (lf 103366643826858) (lf 6912794663) (lf 3539315)) (node (lf 811043) (lf 47834057990151) (lf 16175194343) (lf 10469769244))) (node (node (node (lf 13624254603) (lf 12483035194) (lf 13624254603) (lf 13624254603)) (lf 15906218125) (lf 14430150867) (lf 3449251)) (node (node (lf 1220629) (lf 131957099724906) (lf 1220629) (lf 1220629)) (lf 4094074901) (lf 14966939803) (lf 3293509)) (node (lf 51131384569877) (lf 68723570810909) (lf 16175145191) (lf 3383707)) (node (lf 30239724216359) (lf 7047028745) (lf 1085498367919390896) (lf 786462))) (node (node (node (lf 112711552966797) (lf 131954281152576) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622125) (lf 14832804051) (lf 3244315)) (node (lf 30238650327059) (lf 12282388631) (lf 14832803997) (lf 3211609)) (node (lf 1288047087694561294) (lf 139101174472861) (lf 131407546245323) (lf 126453501706256)) (node (lf 8486322021408760414342) (lf 13758980235) (lf 2007157) (lf 1335363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2092475c52b0b41 0x1dc2476c28b052a 0x23b6476876b0512 0xeda477c43f0851) (w 0x1d7c34548f187d2 0x5ec47ac6c911e7 0x23e63af86c891ef 0x1b4a47dc8f50725)) (q (w 0x23f61ca86d38cca 0x1a4c1ca86630da1 0x240609a834091ff 0xeda481c51f0a9d) (w 0x1d7c35544c5898a 0x241e0cb8516920b 0x5fc484c8f30e0d 0x1aee3af86ba9217))) (q (q (w 0x138a47cc8f90d55 0x1054478490d88ce 0x24463af8732921f 0x1cb2489c6650d29) (w 0xea42d086db0e92 0x19ce38786728b43 0xd0a396c23904f5 0x5f41348135043e)) (q (w 0x1a2e333868b0d56 0xd0a48ac9050e65 0xa241ca4917826a 0x1ab439c86909233) (w 0x24761a587c69237 0x12b248fc1dd0609 0x88c13449218222 0x65c0c987789247)))) (q (q (q (w 0x249e3648394924b 0x24a60e282d30025 0x11a495c34d071d 0xfa4256492d8052) (w 0x246c0be492f87c2 0x5f41a389009263 0x198436486910722 0x240635586ad0cce)) (q (w 0x24ce0c880f902fd 0x190a49ac2e505a9 0x1b2249bc24f04a6 0xe4419689398d76) (w 0x24f60cb834d1277 0x154249fc5a30bb1 0x16fc2af894183e6 0x209441f887b1287))) (q (q (w 0x181c2fd494590fe 0xe4c47a817e928f 0x1d643ad87089293 0x25362b486309297) (w 0x1c324a7c8070025 0x254e36889518e1e 0x1ce437849558a2a 0x1bce38786f28de3)) (q (w 0x197c35b49578d5e 0x1ade48485148cbf 0x25663ac875b0d95 0x256e0a4814d0025) (w 0x1a3435ec75b0d79 0x53c3fc895a92bb 0x257e4aa839292b7 0x4a4b0c81f0025))))) (q (q (q (q (w 0x202c00947fd8ffa 0x1fe63fc80129017 0x1a841d4865d0dc1 0x130626084c492c7) (w 0x129a262c1f304e5 0x254c1c9496588ce 0x1ab633086ac92cf 0x9aa4b4c6cf04d6)) (q (w 0x1ad2333c6670d56 0x14d432046ab8ebe 0x1d7c37c46b58a66 0x174c332873c8df3) (w 0x25b6312883e92d7 0x18943ee496f90e6 0x4a4b9c7d312e3 0x199435847f58fea))) (q (q (w 0x25de14b839892eb 0x189442a497986fa 0x25f60f9830492f7 0x1c1a4bfc501076d) (w 0x1d6c3ac46f98df2 0x198e33186928eb3 0x1a4e455880703b5 0x190a403c6d70751)) (q (w 0x76a4c0c5330a6a 0x1a8240fc8d5103e 0x9ea32ec1c90cba 0x35c17e801300c2) (w 0x1a861158343067e 0x14bc4c1c5350bf1 0xd04033833e930b 0x26264828706930f)))) (q (q (q (w 0x22024c5c4690951 0x17e24c6c8730c3a 0x147c2c5498f8c0e 0x264e4b483929323) (w 0x1c1c4cac75f0dd9 0x239a4ccc42d132f 0x18c24cdc8dd0abe 0x1bc4348499d8c0e)) (q (w 0x22b24d0c42d133f 0x5fa4d1c8b10abe 0x171c2aa49a19342 0x7cc13d49a583e6) (w 0xd341a587ca934f 0x21941a587c29353 0x1f241a5886a9357 0x1ec41ae883a935b))) (q (q (w 0x26c647f817e935f 0x4a4d9c7f10025 0xba407848039006 0x14bc29a85f681e3) (w 0x26d611b827685d3 0x26de135891b02fd 0x26e6284838302ed 0x7f24ddc4630951)) (q (w 0x186c45941fd8382 0x4ec3e149bd8c42 0x17824dfc8650fca 0x1cda4e0c3e907de) (w 0x27162e989c38cc2 0x271e127825d0b19 0xcc23afc75f0e45 0xe524e4c3550446)))))) (q (q (q (q (q (w 0x25a41ca49cb850e 0x1c8e4888722939b 0x17842ed841f0b71 0x7ea4e7c1d30436) (w 0x25641c841fb841a 0x274e22f83b693a3 0xd024eac5330b71 0xcba4ebc2e505da)) (q (w 0x276e1c889d99272 0x1a5c4eec7530ca1 0x8944efc1c9000a 0x88c13642218442) (w 0x9a447c839293c3 0x194c328800493c7 0x194e3ac87348ca3 0xcc239ac24d0485))) (q (q (w 0x199436149399272 0x71c29785228ccb 0x1b0e35d87568a47 0x279603380690b21) (w 0x1bb24f3c5a30b15 0x24462e986ed9222 0x198639b86610d9d 0x25fa39bc5a30c81)) (q (w 0x27a6271897f89fa 0x139a4f5c4d70685 0x1ce439349ed82a2 0x191c17986408e4f) (w 0x93c12a827693df 0x1c963ad872493e3 0x17624f9c5930c8d 0x245413449f58ac2)))) (q (q (q (w 0x1b9e3a986e6922b 0x27de1d483f90dae 0x21fa4fcc36b0c89 0xa1c3c049fb8bc2) (w 0x98c14489fd906e 0x27f647689fc93ff 0x13b2500c5950c75 0x16542e84a0388ce)) (q (w 0x281e1aa87b6940b 0x28260198037095d 0x1012505c485076d 0x9541c24a0d80d2) (w 0x284615d8304941f 0x1862509c22310ad 0xe1250ac63105e2 0x17fc3184a1785ce))) (q (q (w 0x86c2b64a198ab2 0x24542e84a1b8c62 0x1ac64b586b0943b 0xc144b5c20d03f9) (w 0x1e363c68012943f 0x1b5a510c2ed0731 0x27761d4800513ba 0x288e2e385c50a41)) (q (w 0x289603b837b02dd 0x289e31885351429 0xd12514c2cf0609 0xd9c1a14a2b859e) (w 0x258e4b181c8945b 0x28be45785c31159 0x1902518c3470c8d 0x14bc2904a33890e))))) (q (q (q (q (w 0x28d61f183ca8a43 0x145a4b3c9670a25 0x1c3c39d4a37889a 0x28ee23384a89473) (w 0x28f628083fd09d1 0x17da490c4c11241 0x11942738a3f8912 0x290e10d86309483)) (q (w 0x291625783e30951 0x291e20e84250171 0x144a4c8c5c31321 0x105c2734a499212) (w 0x3ec0bd4a4b89da 0x293e16785fc949b 0x29461f583e10aa9 0xcc2529c51f0bed))) (q (q (w 0x9743204a5592ba 0x139c50684e294af 0x29661ae8390941b 0x15d22dcc4230b71) (w 0xf9c0234a5b8b2a 0x297e10c8a5d8056 0x1934530c55f0bc1 0x176412c85b894c7)) (q (w 0x242428b45b98bc2 0x1104533c17d14cb 0x4ec0bd4a698112 0x2ec012804694d7) (w 0x16a42c44025817e 0x28e651c870c94db 0x1642537c2cf0bf1 0x265c2144a718806)))) (q (q (q (w 0xd0a53ac51714e7 0x169c0ed4a77868e 0x29e65218a1b05ca 0x17ea53dca6502f5) (w 0x29e630484bf14f2 0x208253ec43f0b99 0x294c53c4a7f8c46 0x8f45154a538c12)) (q (w 0x7b42b1855094f3 0x2a0e310882a9503 0x2a0c4194a858a1a 0x2a260c8878e950f) (w 0x17da545c3cd0955 0x294c5414a8d8c12 0x294e41988310fe2 0x2a32370c6e10751))) (q (q (w 0x294e5298a8f8a3e 0xe44548c9590c75 0x24a2549c34d034e 0x3411f4a95847a) (w 0xf342534a9785aa 0x2a6e484817a9533 0x2a7638886d314b1 0x12a235cc6d50d71)) (q (w 0x144a54fc4a7006a 0x28e42884aa1953a 0x1bb42e64aa38b9a 0x2a9e21f88ef154b) (w 0x174254cca9f1531 0x2a142714aa9887e 0xedc41984230832 0x2a5a555c83114a6))))))) (q (q (q (q (q (q (w 0x154401b81ed152a 0xbac0ed85670a9e 0x170c2fb85fd0b22 0x10642d68aab0a3e) (w 0x20c43f88a53076e 0x2a5e083817a94a7 0x20cc52984671505 0x1c4c3a986d69557)) (q (w 0x8342a846d78752 0x7b42a847138ace 0xb1c2fc4aad8ace 0x2ab40ed8aaf8c16) (w 0xedc31285ad1042 0x1fc423384651056 0x170c28f8a531062 0x1b6c1d44a539556))) (q (q (w 0x173432986348db7 0x154401b83ca8ca7 0x18c2558c54f1557 0x181c3204ab38abe) (w 0x2a2654487d0956b 0x1fc63f88013021a 0x20841888a591049 0x1e3c0cd88330c46)) (q (w 0x1c3c3688a99098e 0x10fc25885110e1a 0x1ec441d88291532 0x138c277850312fe) (w 0x20dc41883b707fa 0x1f42386c50d105a 0x1c345434ab78316 0x2ae64bf8ab48e1b)))) (q (q (q (w 0x2aee30582c70bf5 0xea255ec3170999 0xff427146df8dbe 0x3cc34a817e957f) (w 0x265c28a46958daa 0x224561c42b1583 0x16f4542864e958b 0x145a386c8330e1a)) (q (w 0x54c2764ac79332 0x2b2e25f8a989593 0x2a1438688331506 0x13f4320470d9066) (w 0x2a1615d832c9507 0x145a566c3bd11dd 0x2a3c3864acf8862 0x2b461fe83b6951f))) (q (q (w 0x170c2c48831151e 0x1c36529870d0a3e 0x5f2547c55f0bb1 0xdc1824ad38112) (w 0x247e079891e95ab 0x3c2496c20f1259 0x71c29040f1819a 0xb660e282d88a43)) (q (w 0x18620fcc1c103f1 0x71c29246198a6a 0xb5e0e282d68a4b 0x90a11fc1c3047d) (w 0x70c12042438386 0x7fe0e081fe8483 0x16da16ac1c505a9 0x14c42b645b78a66))))) (q (q (q (q (w 0x16ee29985ba8adb 0x280a49ac1c51269 0xe2c4fe4a038a1a 0x7ee0e081fa93fb) (w 0x288a39ac1c30e69 0xe6c1e04a23838e 0xfee1ce83fa8783 0x8a21fcc39d07f1)) (q (w 0x14a42ae4229837a 0x181629686048abb 0x89a2cfc52b0b3d 0x6ec0f24227837a) (w 0x14760df851c83cb 0x88203fc07f1371 0x72c3504221837a 0x196632c80048d43))) (q (q (w 0x1232dc65b0009 0x195c00246558caa 0x195e34b81c8800b 0x72234bc6990391) (w 0x1a740e446998d36 0x72634f81c88d37 0xea2171c6b305c5 0x1b741d4469d8db2)) (q (w 0x1a7e3a586268753 0x189a359c7470c4d 0x1d3c31346d98e9a 0x1a163ad86848c4f) (w 0x19c233dc7510cf5 0x1c3c34346718e72 0x19d636a86748d0f 0x1a2233ec6d50cf9)))) (q (q (q (w 0x1d4c33b46898daa 0x1a8e3a986a28cef 0x19b236ac7550e29 0x1d5434b466d8eaa) (w 0x1a763aa869c8d2f 0x1a6232ac7490ca9 0x1d2436d46998e92 0x1639880048db7)) (q (w 0xea234dc7310d35 0x1c1434143a98e62 0x196638286588d07 0x19aa36ec7050dbd) (w 0x1b1c337466b8d8e 0x1a9636386a48cdf 0x196a354c6c70d51 0x704009465b8d8e))) (q (q (w 0x7360e680128383 0x4a0e3c1c70025 0x71400941c38386 0x72e0e58012838b) (w 0x4a363c7ff0025 0x1f3c00946df901a 0x1c3e40880128e0b 0x4a38ac81b0025)) (q (w 0x204c0094731902e 0x4e3b480128e73 0x76a005c00b03b5 0x440ed400f801e) (w 0x149c1cf851c8023 0x1476297852483b7 0x29a2292c52f1445 0x7dc16a4747832a)))))) (q (q (q (q (q (w 0x1d2e17f89348e93 0x7f23a6c6c30c6d 0xbc182474f8052 0x3c00581c48ea3) (w 0x1d561a583908ea7 0x287a3adc0670481 0x9023b4c00901aa 0x1f3e1a28341049e)) (q (w 0x17423ffc00d01b2 0x11fc51f480d8cc2 0x17e424085fc9023 0x205e4cf817c9027) (w 0x16fc327481b885e 0x178412c89d49373 0x9742db4a238bb2 0x40432d4a3f8c8a))) (q (q (w 0x1972534c17f020a 0x1824559435b86b6 0xefc1dd89dc95af 0x2b661bd83988777) (w 0x2b6e1a686610725 0xe4a56eca910725 0x9f41c9480d901a 0x4400589b295bf)) (q (w 0x244c0bf4ae1801e 0x205e40b842a95c7 0x2b722dcc55f0b71 0x17642f0859304fa) (w 0xdac3234add8abe 0x45408b89b295cb 0xd340a7882295cf 0x2ba652c83910f62)))) (q (q (q (w 0x10a2575c3c9095d 0x1b4c1c84aed8772 0x2bc62c985de95df 0x1912579c8f50721) (w 0x2bb42534af586ea 0x2bde12985ba95db 0x173257cc0f30959 0x70257dc6410b26)) (q (w 0x1b743974afd805e 0x26ca125c24b0b3e 0x2bfe2548a9f01a2 0x139c06880691365) (w 0x2c062548a9f09c6 0x16542e64b0388be 0x28fe51f8640960b 0x4d42744b078c22))) (q (q (w 0x1902585c3f51613 0xfd42714b0d8c22 0x2c462af8ab0961f 0x194a589c3010951) (w 0x19842e946538bfe 0x36c3b44b15872a 0x2c5e17986468ed3 0x2b8258cc031095d)) (q (w 0x6844b34ae19062 0x7600e83c09637 0xeda58ec09313b9 0x191c283c5070a12) (w 0xe4436986f4963f 0x28ce2428a329643 0x18d2591c1a70721 0x15842a74b258b2a))))) (q (q (q (q (w 0x153a593c3c30b7e 0xf842ec4b298786 0xfac2ed4b2b87ca 0x742144b2d8bbe) (w 0x9f41ca401d8856 0x240e2e18902965f 0x1622598c2b50bc1 0x2cd62e18b338a3e)) (q (w 0x1c3259bc60f0bf1 0x2ce641883b708ca 0x13ea59dc1af0731 0x162227dc6db0e06) (w 0x26ca381c5a507fa 0x138c2748469029a 0x14c1fd4b3d8a1a 0x2da029c42d0852))) (q (q (w 0x16f449f4b3f8836 0x1fc40888a88927f 0x2a2608b8aea8fe3 0xf02575c4691365) (w 0xee42564b418002 0x14342338b009687 0x2ade55b87b09603 0x2ce25a2c65d0e41)) (q (w 0x5342854b3987fa 0x16f43274b479406 0x18e44a585129693 0x2d3628689b89697) (w 0xf0c48183ef094d 0xeb45a34b4f8e1a 0x119c38684030756 0x2d46127823e968f)))) (q (q (q (w 0x13a25a9c14d1405 0x13aa5aac1530806 0x10aa5abc1530806 0x2d6e0428b5987ea) (w 0x294c12983ab0b75 0x170c28f8b330b22 0x2d7e2e1864e96bb 0x2d862ab83e50aa1)) (q (w 0x2d8e1a283730481 0xd025b2c36b0685 0xd2c58d4b67829e 0x2dae1e484ac96d3) (w 0x5ea5b6cb2b094d 0xfbc49f4b6f8d6e 0x168c5b68b7187d2 0x3642374b6d8b7a))) (q (q (w 0x36c3ff446f89d2 0xd9c11983428fff 0x16fc2b08a2296e7 0xfd42744b758756) (w 0x2de61d68a1496ef 0x2dee28184ff076d 0x16242c8842315ed 0x2df6577871095ef)) (q (w 0x2b742188b7f8a2a 0x2e061f28a1495bb 0x14e02986e7100d 0x18ea5c1c3c50959) (w 0x13e41aa85151296 0x2e1e01b81f8970b 0x153a5c4c5af0c81 0xb625c3c551170e)))))))) (q (q (q (q (q (q (q (w 0x16e25c5c30505ca 0x2e3641b85b98b7e 0x2e3e4188431087e 0xf3c5c28b7b0f61) (w 0x1a9c1fb855d044e 0x1a6452d85770e42 0x91c30185e70cba 0x174431a863b040e)) (q (w 0x20bc41885950b9a 0x270c383875f0fde 0x145438487590e16 0x130c256469989de) (w 0x15a41db4b918786 0x130c25f83b69727 0x2ca62b28b28972b 0x2ac25cbc11716d5))) (q (q (w 0xeda5ccc54f07c6 0x20aa5cdc4cb0992 0x2d7c2868b9d8c3a 0x23458e4b9f9072) (w 0x2e8630d8832963b 0x23c25cfc839173e 0x2852478c485083a 0x28525d1c3ad0ad2)) (q (w 0x1ec427f8b7b0aca 0x2bb25d2c8310316 0x138a576c3f509aa 0x1434589446f88de) (w 0x2ac42a88b8708be 0x157c5d18713142a 0x2bac2534b138b7e 0x2a9c1db83b907fe)))) (q (q (q (w 0x28541fa85590aca 0x14344188b03167a 0x2bae1a68390954f 0x1ec25d3c71f0ab9) (w 0x2e5c28a84f9154e 0x20ac286861f1042 0x20e441d843f0c3a 0x64418b878e954f)) (q (w 0x15645818a149753 0x2a9c38589c30b9a 0x143430f88211752 0x20dc21f861d1056) (w 0x2a9e41c88311626 0x11a45d5c14909cd 0x143459e83ff1366 0x20dc2ca8aa6967b))) (q (q (w 0x2a9e41d88311626 0x20925d6c34d0725 0x2d345cc4baf8622 0x147455385bf0abe) (w 0x2c3c53a4bb1906a 0x143425883b9093a 0x18ec4d78bae961f 0x7dc59e87b109f2)) (q (w 0x2e542ac8b0f0aa6 0x1d6441588210b9a 0x1c2430e861f1386 0x20ec41885170e16) (w 0x2e725d7c43f0962 0x2e760c8878f098e 0x2ec441b8595175e 0x20d428e8839154e))))) (q (q (q (q (w 0x20e44168ba11076 0x7e2553cb9f0fa2 0x154c019820d0602 0xffc57f4baf895a) (w 0x2bfe28684e309ce 0x17b415f82c313bd 0x23bc21685710126 0x2d22b8c599087e)) (q (w 0x12b408981b5008e 0x1bd439f85710772 0x23b4411829315de 0xdf412d8373104a) (w 0x17fc309834715c2 0x164c13e86410c8e 0x209c41785cd0ba6 0x15c6416843f0fde))) (q (q (w 0x3cc25685430c9d 0x1cf4411891314d6 0x13a4030857102a6 0x11a44d9804907fe) (w 0x2cf43d88aff08ba 0x15642b28567076e 0x2ea45cb8b031062 0xb622a1c82d0a1a)) (q (w 0x128c323830506e6 0xedc57f85b508d2 0xc5457083c30a9a 0x18c432782f1175e) (w 0x2c0c4dc88370a86 0x20ac41988210a1a 0x20c430e861b0c3e 0x147441a87d11072)))) (q (q (q (w 0x17622a1caa7173e 0x12fc27185af121e 0x2e6424e850d172a 0x15c62df855f0a9e) (w 0x10fc2588b9d0a2d 0x15643148afa8b33 0xdf457788248bdb 0x2b842da8647068e)) (q (w 0x17b42a981ed0616 0x131c3c78191161e 0x187c4158821172a 0x1c4438589c30c3a) (w 0x15c441b843f0b32 0x2a9c2a18ba11062 0x14743e8882d1072 0x1a6441b4543973e))) (q (q (w 0x14dc5c78b13174a 0x20d428e88391062 0x15c641c8ba11076 0x1e3c0c886991719) (w 0x2e3c30e882b098e 0x23c441d88350a6e 0x20e42b88ba11062 0x16661e18bae8ae3)) (q (w 0x20cc2868b950aca 0x140430e861b1056 0x14742a1857112fe 0x20b441c8831173e) (w 0xff453645438fa2 0x184c1b786448ae3 0x191c19c858e8bdb 0x1a661fe8a3d0b52)))))) (q (q (q (q (q (w 0x1cfe1a180d705ad 0x193434c4a3d867e 0x170c29146998ae2 0x2a9e34c864f14db) (w 0x2bee1d683eb1429 0x298a57fc2cd0609 0x28642e64b038862 0x1d6438589c30c6a)) (q (w 0xb141a04a198e12 0xe0c3234b1386da 0xc545704b3d8b56 0x15ac10985da971b) (w 0x174a5cec5a30b7a 0x2cd44194adb95b6 0x119c1fe882b0c42 0x1c34529847d076e))) (q (q (w 0x1c325cfc83107de 0x170c1f18b99093a 0x1c3224ec9030a3e 0x188441584c308ce) (w 0x150c5cf849d1066 0x2e7e1f284a6893b 0x274431c470d8e1a 0x2e863898b8693a3)) (q (w 0x1c36233850d0e19 0x157c2b28b3916b9 0x1c3441586211066 0x20cc5738a7e9673) (w 0x14345a38b4f0952 0x164253fcb0108ce 0x11b426d89b3046a 0xc2c17e8ae10bfa)))) (q (q (q (w 0x11b42fe49b38c9e 0x15440fb89b2968f 0x20cc28f85c3155a 0x20ac31286211042) (w 0x150c24e8b3914fe 0x20c45298ab8893b 0x130c4818a869367 0x2a1a529c3e307de)) (q (w 0x294c318870d0aca 0x150c24e86071366 0x10fc2ca8aa2893b 0x26ce15685e28e1b) (w 0xd3456e4a538b66 0x2a1e1f48b7494ff 0x2ce61c889530a2d 0x1daa5a7c25d0c89))) (q (q (w 0x10c42208a2314a6 0x2e961a38aee96bb 0x17dc41b855f0a41 0x20d42ac86290e1a) (w 0xe9c2ae4ba98962 0x1d0438e85370c0a 0x17dc34d86970a42 0x81c2ff82e1048e)) (q (w 0x1d642e886350c76 0x144438587091386 0x179421f85950e1a 0x17dc4dc85208e83) (w 0x2ece07c817a9763 0x1ec4257814d15cd 0xcbc21483550772 0x1c443838665132a))))) (q (q (q (q (w 0x14342a184670a22 0x106427147b1826a 0x294c5704ae78846 0x178c3b5c76b0566) (w 0x18d25dac4310882 0x19943ac83330ae6 0x14443d887110e12 0xaec1678823176a)) (q (w 0x148431185fd1042 0x17fc3058b4d1066 0x2ea43a088371762 0x12c441a87ef105e) (w 0x2e545738a4b026a 0x150c233850d1062 0x2ea62808ab48f63 0x2e5457387b11076))) (q (q (w 0x150c41884670a1a 0x13341e7855c8f63 0xb8434b83170e3a 0x18d431d8207048e) (w 0x1c244e187590ba2 0x1d04288847d0e16 0x12c421f85950e1a 0x208c1678b66840f)) (q (w 0x2b741a3834d135e 0xc443c78825034e 0x16fc41d8543062e 0x1fbc4178207106e) (w 0x20ec31288210a86 0x1ec441586211066 0x81e416849d106a 0xfc44fe81b5017d)))) (q (q (q (w 0x141447885b104be 0xd1c322864312fe 0x1b4c1ca839104fa 0x2b840d385130e22) (w 0xc4418a878f104a 0x81c303830b062e 0x1ec441586251042 0x150c24e882d1062)) (q (w 0x10fc53d42078962 0x157c257883701e6 0x18a42fb85210a82 0x131c3c781910962) (w 0x1c3607984ae8d2f 0x4d42588b0f14f6 0x2ed23a0c50d09ce 0x10fc41b8bb10c16))) (q (q (w 0x1f440c886970e82 0x139c573878f026a 0x119c2868b95098e 0x1b5c0ed46979062) (w 0x69c1a68b388daf 0xb3c3c788251046 0x150c2fd83170622 0x189441084b10c5a)) (q (w 0x81c27786971056 0x10fc2a18741893a 0xfdc11347b1905a 0xe4452d8577069a) (w 0x1c1c0ed86d30ebe 0x145c35487170e22 0x69c12286e10dba 0x13344128ae1079e))))))) (q (q (q (q (q (q (w 0xc5c18883150f1e 0x1794413882f0616 0x188427a84f10962 0x1a5c41586251042) (w 0x10fc2a1820709de 0x127441a8595105a 0x145a113c7b108fa 0x1d0441643f7834e)) (q (w 0x1dac2f046a98a86 0x1aa421884411446 0x157c31288211576 0x20cc11388370b7e) (w 0x20ec34b882b0c42 0x20b424e820709de 0x11f455e46a98a86 0x89c41b8a870d52))) (q (q (w 0x189431088211066 0x150c41d86971056 0x81c277849d105a 0x14345738b94844f) (w 0xc2c5c6469788ce 0x1a5c41586251042 0x181c55a864504ba 0x20c410384ef044e)) (q (w 0x165432942078a86 0x157c2a088370bee 0x15641f28a99171e 0x129c277883b106a) (w 0x280c0a68ab6844f 0x1fc43ab899515da 0x28642ff85150c6a 0x12a458084ef0c62)))) (q (q (q (w 0x165421f850d08ce 0x10741db46539076 0x2082354c3c30b72 0x148431185fd05fe) (w 0x18c430486a91066 0x129c1138653106e 0x2c04233850d0952 0xfda113c8351062)) (q (w 0xc443c78825096e 0x1cec4a88653862e 0x10fc2ac85950b9a 0x2c22354c55f106e) (w 0x1aa4419473b89de 0x1d0616783408d53 0x2ba41a3834d1046 0x1c440d386d30722))) (q (q (w 0xc44329878f104a 0x10fc329c543062e 0x89c41586251042 0x2b823b5c83b0a86) (w 0xc54185865316ba 0x1aa43b588370b7e 0x189431088211066 0x150c41d82271056)) (q (w 0x2e7c4bf4227906a 0x20c458084670a1a 0x25fc5a78ab48ca7 0x20cc185856515c2) (w 0x20ac31286211042 0x181c3188a430ca6 0x20c424e8207044e 0x2c12103c82d0a86))))) (q (q (q (q (w 0xb2c2fd4227887e 0x1a5c5d4449d8c16 0x16c43214543972a 0xedc2d78ab48ca7) (w 0x2ca234bc46512fe 0x462354c51f0b86 0x16bc5cd476b800e 0x1ec6129823e8f1f)) (q (w 0x1fbe1d686111435 0xeda3f8c5ab0c85 0x2c341db4823960e 0x34c1a0482d92fe) (w 0x20c651c85d0905f 0x372419cb7b09d1 0xa4c32e40e981d2 0x41c0bf4835851e))) (q (q (w 0x1b743a18604906f 0x26be20b8a0a9077 0xb8617084751075 0x12a223ac15314f1) (w 0x2a3253cc46b022a 0xb8431a4ab788c2 0x54427642e18c76 0x10642ec4ae988da)) (q (w 0x2c0623285f695db 0x168c5b88a33076d 0x2c1e47e87109467 0x288a586c2130bc1) (w 0x28e428b4aed95da 0x15d259cc5cd161f 0x7dc2aa4b4f87f2 0x2d9e2368baa96bb)))) (q (q (q (w 0x174a5c6c20b03f1 0x113451b8b8f9472 0x81e1038828973f 0x2ea632088f10c61) (w 0x17625d5c6f30e51 0x2ec62d786410c52 0x18625dac2590c85 0x20c451b4bb7890e)) (q (w 0x2e3c28b4831889a 0xcc06a81c0971f 0x2eee11b83429773 0x9a25dec1970fa5) (w 0x13e45504bbf843e 0xd7427c89669543 0x2f0e11c83449783 0xee436489950859))) (q (q (w 0x2f1e28f8590978b 0x9da5e4c3550c75 0x2a445d64bcb843e 0x2f363308a049523) (w 0x9a25e7c0971085 0x50c32d48f991f2 0xd641c84bd18282 0x9fc141865697a7)) (q (w 0x2f5e1a4839097ab 0x2f6613f82830391 0x2f6e1a182e70689 0x212c008800f0fe9) (w 0xbc1378b8c97bb 0x2e360058bdc84df 0x2f76243847d0bed 0x12ba5efc09b04f1)))))) (q (q (q (q (q (w 0x8e41a14be188d2 0x2f9628f8bdc97c7 0x17625f3c29b04ed 0x1cd413d4be98a82) (w 0x364271473584f2 0x7ac2a84beb89d2 0x2fbe1fa842e97db 0x10aa5f8c2cb067d)) (q (w 0x212c5c64bf3932e 0x1f4c0c88846971b 0x2b661548ad897eb 0x29725fbc2d30681) (w 0x85605b80bb042a 0x29761bd83771719 0x2fc10e83f30049 0x2fee21f884297f3))) (q (q (w 0x2ff63fa8929168d 0x2ffe165860b0bf1 0x2e32600c1eb04e5 0xcfa601c36706ca) (w 0x1eb2602c34301ae 0x25fc2734c07833e 0x129c5dc84ac9813 0x1ac6358826a9773)) (q (w 0x245650282231229 0x302e1db848509cd 0x71249cc9390725 0xbac16a4c0d81a6) (w 0xf32607c5fd0bee 0x304625784a907c6 0x119c2fe4c1388d2 0x17dc17585fc982b)))) (q (q (q (w 0xb542fe4c1788ce 0x302a60cc467182e 0x2f345d64c0b9496 0x10142724c1b852a) (w 0x70c0e0827a983b 0x308612985da983f 0x153c2ab821103f1 0xd2c0ce839283f3)) (q (w 0x308e21185ba833b 0x1ec62c887b10b11 0x1ef2612c3ef0aa9 0xeda613c34b0a0a) (w 0x25ac5c54c298786 0x281451c85189857 0x30b625886308a33 0x149c4ef4c2f8bfe))) (q (q (w 0xf942564527873e 0xbc5c54c3187de 0xc42ab4c339856 0xf0c6054c35805e) (w 0x12b2605c4af0952 0x27041db4c378786 0x2d8e5b183409873 0xcb261dc55f0aa1)) (q (w 0x284261ec2bd06a2 0x9840074a1183ba 0x31063038a6e987f 0x163a621c5690bb1) (w 0x190432184d5066a 0x27ae31f89ea988b 0x311e2c8864d09d1 0x15fe2bf84db0c9d))))) (q (q (q (q (w 0x27ac3228337188d 0x193c267864493d7 0x15fc4f58581066a 0x17dc06d8935188a) (w 0x16422c0c6070bf2 0x23624f5c58b0832 0x311e4588c458c42 0x312604580970ec9)) (q (w 0x31243ed80870ee9 0x113421f87749893 0x110c2e94c4b8ba6 0x214431188d8989b) (w 0x2ce621f8b38989f 0x2fce21f8bf30a2d 0x2522628c2891361 0x229c1ae8289020e))) (q (q (w 0x211c46187bf10ea 0x1efa629c8bf0fbe 0x6543b84c5586ba 0x1f9262bc8750fae) (w 0x231a62cc7dd0c42 0x25c3ee4c5b8c46 0x317e311884498bb 0x18944264c618c42)) (q (w 0x188c4214c63915a 0x31866308c6298cb 0x3182633c1910fb9 0x1d4a634c5f708ce) (w 0x2dce1728b730642 0x216c3ed813b0f75 0x1fa409d87c698d7 0x13e42894c6d90d2)))) (q (q (q (w 0x126c3178b9898df 0x31a42fb8b5f0b86 0x16f42d3858a8937 0x2fc4928c5698d3) (w 0x20dc4584c718306 0x23cc4e185cf10a2 0x31ce1ca86c90d9e 0x312a2bfc57f0bed)) (q (w 0x312e43f887511da 0x270c62589fd1361 0x27f6638817f0d22 0x8cc2c8857f0b15) (w 0x290c1728753126a 0x36c24d86310a62 0x17da2bfc5f90bee 0x13841a14c4b88ce))) (q (q (w 0x8cc12f825b0b1e 0x10fc476891098eb 0x1f943ed87df159a 0x31244fe87dd0fd2) (w 0x27f6079802d0172 0x1f6c3eb8b211599 0x2b363ee87e90fca 0x5fc41f810710e5)) (q (w 0x2c8636989130722 0x227263bc43f0855 0x31dc63cc8950c42 0x10ba63dcb210dea) (w 0x22c445088d9077a 0x2b3459086f518f6 0x4cc042818318a6 0x81c07889fd0072))))))))) (q (q (q (q (q (q (q (q (w 0xc9c1a3837104aa 0x100c5b98343038a 0x8cc2ac83f509c2 0x24d429882e50ea6) (w 0x21c201cc1fb01b6 0x173c21f80f18512 0x29643d641fb8b9a 0x244c0be87ed0fae)) (q (w 0x31140fd873d0da6 0x1f5c0d087ac83f7 0xa2463949fd98e2 0x7ec45888730fba) (w 0x31c462941fb93fa 0x229a0fdc1fb0fbe 0xef43ee49fd8c42 0x244c4ca817d085a))) (q (q (w 0x10fc53e873d0e66 0x60c63289fd188e 0x81c0fd839918c6 0x21405c8c4883f7) (w 0x4d40a7820703f6 0x164c12e82590686 0x312c63a80390b1e 0xeb41f283f307d6)) (q (w 0x15fc2e285c31436 0x14c43a9823318d2 0x18c449a82e50ab2 0x36c2c0849b1486) (w 0x1f5a01cc5f90bee 0x22020fdc871012e 0x1c521dec7830546 0x126e468800f0016)))) (q (q (q (w 0x218c007800b0ff1 0x9c42e381fe93fb 0x7041394a1b84ee 0x2b36007800b0386) (w 0x2a590c7e3001d 0x2c843824b738fc6 0x18457e4b2196e6 0x27f257ec27704e6)) (q (w 0x301457e49fd8022 0x2b360088acc96e7 0x8ac5b9cb730685 0x314e3f18acd188b) (w 0x2c82631c15115f9 0x1f72590c7e30022 0x443fe4c718a1a 0x31ce43c800b001e))) (q (q (w 0x31d62e0829b15f9 0x31ee0f8810f0609 0x275263ec5c104e5 0x176c2f089d5883e) (w 0xd14127834098ff 0x320e5b083ca9903 0x1542642c51f0aad 0xbb419f4c878a3e)) (q (w 0x84c10682729913 0x32361b98a3c9917 0x90421185c10b6d 0x323e49b86450c86) (w 0x94c2db85c10481 0x323c1d884890c8e 0x9ec11787348913 0x8ac4f88342991f))))) (q (q (q (q (w 0x2d664ca8b589923 0x9c2644c2e51911 0x2282649c213041a 0x17e264ac441089a) (w 0x16fc4e04c978a4a 0x12a431685f69933 0x32762e38c109937 0x304264fc5a30bb5)) (q (w 0x324c50d4ca188d6 0x13b452584049437 0x328e0f883049927 0x1552652c4410a2d) (w 0x16fc2904ca78b86 0x181c3214ca98b7a 0x2f421080829957 0x1945014cad816a))) (q (q (w 0x32c621185b6995f 0x32ce32286430472 0x1cb265ac5590aa1 0x14c4558472d8b8a) (w 0x3642fd4cb7875e 0x16543f34bf797ee 0x190c65886449973 0x12a454f81189963)) (q (w 0x30d40fa82789977 0x7a60f48bde997b 0x32fe04d80990e09 0x9e2660c09b04e1) (w 0x2c82661c02d0066 0x25fc3234cc584a6 0x73c0ea8c52998f 0x314e12e82590b8a)))) (q (q (q (w 0x13a2664c22f18d1 0x115a665c403029a 0x116a666c3ad0762 0x9ca22cc4590756) (w 0x116e326825304b2 0x1faa667c43f0a29 0x90a668c61b1956 0x322c669c27900c6)) (q (w 0x3356109820d039e 0x2cb266bc0450265 0x83459085b10556 0x249a66cc1a90fae) (w 0x31244e64cdb920a 0x2c5c39b4cdd83ba 0x16fc4fa47378b46 0x9542b485e293eb))) (q (q (w 0x16c44fa87e519a2 0x1fac3038ba893eb 0x1f5a58bc7e30c36 0xa6c15587d119ba) (w 0x15545968cd904fa 0x1d9458b87e50b7e 0x27d41f583e108a6 0x176a1f5c5b103aa)) (q (w 0x1f943e8c55f0b7e 0x2ae43f549f58c36 0x16c43f1825513ea 0x27d62d887e3198e) (w 0xfae4fa83eb0fbd 0x5520d9c5050365 0xdbc32149f580d2 0x15a44bf4b178c26)))))) (q (q (q (q (q (w 0x334658385129753 0x33663f5861f0fa5 0x33765218607062a 0x16fc66fc6230fc9) (w 0xc5410987d30bc2 0x33743f188f10ad6 0xc545ca897299c3 0x338e3f186410b5e)) (q (w 0x1f9418586230fa5 0x337459086131566 0x16bc5ca897099bb 0x190c18587d30fc6) (w 0x2c824b8c61305da 0x25c666e897119c2 0x338a670c6250fa5 0x186c3f24ce38c5a))) (q (q (w 0x33746718b2099cb 0xbb43224cdd92e2 0x25c466e8ce38c26 0x3376229897e92e3) (w 0x139a673c453076d 0xe043224ce9829e 0x9a4027833099d7 0x33b611189050d76)) (q (w 0x240a677c2230aed 0x1ec2678c3ef07c6 0x7b40f582d5001a 0x17f43058a951642) (w 0x33ce28f85c30bee 0x302a67ac5670aa1 0x11ac3824c0b8a1a 0x100c3824cf78792)))) (q (q (q (w 0x1c4c5904cf988da 0x2cd42c8825319f7 0x147c2e183c719f2 0x159c6624cfd8c16) (w 0x2b4455889eb166a 0x1f8c67b8cfd076e 0x182c304851f0b86 0x154401b8cf2998b)) (q (w 0x2cd41298b210ace 0x27ac1fe851f0b86 0x18242e187e3076e 0x3382679c51f0c16) (w 0xf1c3ee870505a2 0x33142fe8cf30786 0xb1c6704cc58a3e 0x1ec2679c51f0bf2))) (q (q (w 0x170c6478b5f09b6 0xe23d8c51f0bee 0x33cc59087b1059e 0x30d401b8ab10ace) (w 0x36c3ee8705078e 0x33142fb85f919ee 0x29c23d8c51f0b86 0x147c3d882350b86)) (q (w 0x170c1638aad1642 0x314c5904cc58a3e 0xedc2b287131742 0xb5454a858b13d6) (w 0x170c3f186090c16 0x1ec400680070a3e 0x170c662857f198a 0x33e42c8457f8a3e))))) (q (q (q (q (w 0x17f43d880070b86 0x33ea54ac51f0afe 0x17e43058a95046a 0x147c2e187b10afe) (w 0x7e45578b208aff 0x844003823b046a 0x240c28f85c30aae 0x7d438242358afe)) (q (w 0x17dc2fc823f01b6 0x2c843d8c60b17fe 0x170c2ab821104a6 0x8d42bf89030a3e) (w 0x155c0ea87b0952b 0x170c11a857f0a3e 0x1d263a487048f63 0x15945684c5381b6))) (q (q (w 0x8d43f18c531026 0x2c841198a951666 0x170c2ab82110f62 0x2a562bf89030a3e) (w 0x1d2400482d103f1 0x13bc32341f98aae 0x7e454a85fc8e93 0x1ec4590822f0466)) (q (w 0x170c2ab8211046a 0x7e62bf89030a3e 0x15941db86091601 0x27ac2bf89030fc6) (w 0x7e628f85c303f2 0x84628383830c95 0x8d63cc84b71129 0x15fe25383e51531)))) (q (q (q (w 0x192e3d484b71181 0x193a3d8c06304e5 0x14342564a958b8a 0x1ec63d8827895a3) (w 0x2c06190831b1641 0x1f94599c1f90fd5 0x2ece0c28bb298a7 0x14bc29081eb1599)) (q (w 0x33ce2778ab4998b 0xed429884cd0c61 0x303267bc3af0a6a 0x33e61a08343046e) (w 0x79267dc5c70c9d 0x1c74351869d0006 0x14a4101855d0e36 0x1d940d487de8007))) (q (q (w 0x11044214925924a 0xac41558b8c99fb 0x16941fe858c99ff 0x2fee5fd88509a03) (w 0x340e15482af1719 0xeda682c43f0a2d 0x6844af46178c2e 0xe14323495f8696)) (q (w 0x1332683c42700f6 0x2592684c3ab0762 0x16f438149658a1a 0x2a3e2df8a8e8e07) (w 0x2a0a492c92518ad 0x1144529460d8c1a 0x1d4e008875294a7 0x327a541c5c71801))))))) (q (q (q (q (q (q (w 0x45c6514c018b7a 0x2e8e1d78ba298af 0x32720dfc1bf0a4d 0xed43f745278c9a) (w 0x14b6296883a8fdf 0x84241dc1a11781 0x73c4e7421183ae 0x2f0603e8d06939f)) (q (w 0x2fda56ec5bf15b9 0x140434c4bf785a6 0x2a9e2808aa68d33 0x27f25e0c4251781) (w 0xb458c49fd90c6 0x32760f88b8a9633 0x327e003800902a9 0x27424d3c5c7134d))) (q (q (w 0x147c5554ca386ba 0x107c22b4aab9206 0x229422087849a0f 0x1d8c22087ba9a17) (w 0x1ec412982429a1b 0x14cc2ed4d0f84e6 0x1d645004d118a62 0x8b40e54d138e12)) (q (w 0x345616382d118e6 0x1f6a68bc5950aed 0x1ac11f4d19887e 0x258a68dc58b0b12) (w 0x2d142ae496381ca 0x1de42218896968b 0x162c4f585ba9a3b 0x347e0088c1e8b77)))) (q (q (q (w 0x1912641cc830aad 0xb404e4d218a0a 0x31f2691c2790f62 0xfcc0234d25845e) (w 0x349e213808287e7 0x191a3adc75b0681 0x94c19f4d298b62 0x9c417e833e9a57)) (q (w 0x3c00881c69a5b 0x1d4a697c52f0016 0x440e04d31858a 0x34d624086189a67) (w 0x34de3c184431145 0x1b1269cc0891085 0x17145b94d3b8d36 0x119c54f4d3d8472))) (q (q (w 0x4e409b865a9a7f 0x35066898cce826f 0x3dc32d4d4389f2 0x351e0a784e89a8b) (w 0x2b226a4c1530689 0xa9c13b4d4b8806 0xdc46984d4d8b82 0x9ea6a7c3450686)) (q (w 0x29b42c74d518136 0xb3c19f4a6d8b1a 0xcf60a3833c9aa7 0x12ba6aac8350dc1) (w 0xf8c5054d578a1a 0x13a2505c4a9095e 0x7c413d4d598832 0x16ec12c858a9ab7))))) (q (q (q (q (w 0x357e06887049abb 0x1f9a6b0c50d0c9d 0x34ba0fcc7eb03f2 0x34ba6b1cc891916) (w 0x34ba6b2c3210636 0x2a7a6b3c30b062a 0x12065db86190902 0x280a30cc36f0681)) (q (w 0xe3a5dbc06700d6 0x443c64d6992d2 0x1e8400587a1001e 0x35ae24b817e8f1b) (w 0x301252bca570c89 0x2c0e14d6d8456 0x29c28a4d6f8022 0x2c4014d7182ca))) (q (q (w 0x35ce44d8011001e 0xc446bac61f1719 0x3c008800b0e2a 0x34bc2998753131e) (w 0x35de190831b0b62 0xcfa6bcc5bf170d 0x16f44f34d7b86d6 0x2e34311870e93cf)) (q (w 0x35f618d83210622 0x35fe18886231719 0x2c463831b0642 0x35f6190831b1afa) (w 0x2e346be8c5b001d 0x316e18d83210622 0x316c0088d7f118d 0x35e262dc31b0642)))) (q (q (q (w 0x98c62d8d798abe 0xc6c1908d2f0622 0x17046888acc98b7 0xc6c62d8ae1054a) (w 0x87c1394ae18642 0x35f631188da98b7 0x35fe08380f90f35 0x178c1cc8cdd0365)) (q (w 0x75c19186430c56 0x35dc570837d0556 0x20f4111884e8367 0xdf40d9864699bb) (w 0x202a0d9cd7715c2 0x2b8600780110016 0x1e4c3ea80fb10b9 0x1e4407d88449aef))) (q (q (w 0x6443bc4d7f9afe 0x3c0094d81831a 0x2b8645c8ae08027 0x1c3a4c4c98904d1) (w 0x231c00780110016 0x126e008849a9b07 0x255e13489570855 0x139a6c2c5bf0aa1)) (q (w 0x14342338a4b1416 0xf941f789649b0f 0xf841f4896487cb 0x25942a0857e87df) (w 0xf941db89af1022 0x14342738a4b1406 0x25c48543e588ce 0x10ba6c5cccf1b13)))))) (q (q (q (q (q (w 0x6243ef4d8d812e 0x36461198d529b1f 0x364e3ef8097112d 0xe426cac2890725) (w 0x80c2ae4d97831e 0x25c4db4d998a76 0x366e28688a6936f 0x367614380871361)) (q (w 0x367e45a8d210f79 0x368630f86251165 0x368e29a85310c61 0x30fe0318059187d) (w 0x23b64ff88ed10fd 0x33ba4ffc213056d 0xa8c1cc4da58b2a 0x36a617e82729b4f))) (q (q (w 0x9026d5c2cf0bf5 0xe626d6c5250b0e 0x7cc22d4daf8552 0x29405d87769b63) (w 0x2252052c1830862 0x10fc4534db3887e 0x36de0cb87dc9b6b 0x1b726dcc873114e)) (q (w 0xd641ad4dbb89e2 0x8a6028822886b7 0x36f614c829f0d25 0x36fe27a84f10dc1) (w 0x8a6133822904d5 0x1c626ddc4f51b75 0x333c44a4719906a 0x179c22486d69b83)))) (q (q (q (w 0x18dc50284f509e2 0x1b3c3ac89c31402 0x145a36bc3930d96 0x370e22485cd07ba) (w 0x225236bc5950dad 0x2146e2c3f518ee 0x13c421f89f69b8f 0x28045028dc309ea)) (q (w 0x1b443ac89c312a2 0x16541c986cb0d9e 0x372631188ac93ef 0x2926e5c0971129) (w 0x3cc0bd40a5810a 0x373e25889069b9b 0x188c6d0851f1159 0x374e23689ec9ba3))) (q (q (w 0xf2a2d0c4130b41 0xf2e5b08557186a 0x26d26e0c9511b81 0x6543ee49b58132) (w 0x375e32d8dbe9bab 0x376632d86e50781 0x31da62ecc5d04d1 0x13e43de4ddb87ea)) (q (w 0x317610f8c5c9bbb 0x15ea6efc09702f9 0x1aec3af83311616 0x21146e885f89617) (w 0x50c3284de1915e 0x33d60f58cf49bc7 0x37246f2c5c50a3e 0x21146f0860b0d26))))) (q (q (q (q (w 0x21146d088af045e 0x1f441298c7e9bc3 0x14dc45889a31bcf 0x133418e86929bd3) (w 0xa8414d8a8708fa 0x2a1e4588de91566 0x15dc6f5caef0e55 0x18cc0cb8a870b2a)) (q (w 0x1484453856f043e 0x17e42fd8c970a36 0x15bc3ee8873069a 0x1a4a543c85d1bc2) (w 0x37a46f6c2a10536 0x24aa6f4c5c71162 0x30f42bb81db0e32 0x1d5c36986650ebe))) (q (q (w 0x37a42ca86370eba 0x17fc311860b115a 0x211440288a9150e 0x87c439834d0c66) (w 0x179442e8de10ade 0x10ba38cc8451b42 0xee41c88429014a 0x225448186d3132a)) (q (w 0x1d743ab825f04b2 0xedc31b86930aca 0x17fc305859307ea 0x162c2c888131bca) (w 0x3744456803913d6 0xd3442288ab0c46 0x204e45785c510e6 0x204c495cda11089)))) (q (q (q (w 0x2a1e6e488449027 0x17fc2208dcf1565 0x164c15386370eee 0x157c2e38a8f0bc2) (w 0x164c6f687d0987b 0x2acc2ff860b0c6e 0x30f421889070962 0x15646178906987b)) (q (w 0x1654113843f0c6e 0x2254617cc3d1162 0x1b443ac89c312a2 0x65c1c886cb0d9e) (w 0x373e3ee834d114e 0x2a1a3a2c7450c09 0x368440988731b9e 0x1c6642e88450e32))) (q (q (w 0x1a4a409c197114d 0x2a1e14e82970636 0x2f2a6e7c37b0d25 0x2f2e0be8331010a) (w 0xe641bd831f0d25 0x37a604282789bc3 0x21146e4ccfb1b91 0x37c62e0864e9bdf)) (q (w 0x37860d683191bc1 0x28841bd820d0d25 0x9e43bb81af0732 0x2a0a6f9c0850112) (w 0x1a4c6f281eb19a6 0x37d6326837706f6 0x2f44037803b0151 0xf4c27a8dbf0cde)))))))) (q (q (q (q (q (q (q (w 0x110421685150a2e 0x6bc3498777048a 0x37d41cc83210636 0x19c43788707115a) (w 0x24cc34888f30c46 0x2a1c6f0879b1be6 0x221c09d81430f7a 0x217442288051152)) (q (w 0x35fa01dc64d0e32 0x37e60bd8df78646 0x164c27a852d0c6d 0x30fc25d84b90a2a) (w 0x1ddc04e87470882 0x1e6c1cc831b035e 0x22ac4438de11bea 0x30fe44a85e50fba))) (q (q (w 0x103c1ec847b0a59 0x18ec28a81630c72 0x30fc3de84f90a26 0x9dc1398a8303ea) (w 0x188c15e821f115a 0x1d64383832f0662 0x1a3447986850d7a 0x225401d8a871bf2)) (q (w 0x221c6f7864d114e 0x1c642f287dd108a 0x13403742bd90ba 0x724337803d0152) (w 0x10ac6dd8dbf09ea 0x1d1c22084bb0a2a 0x1ddc33886f10e0e 0x6bc3cd869111e6)))) (q (q (q (w 0x37cc1cc8de102fa 0x229c44a803b150e 0x22a44438dc90c9a 0x1ef438c8845100a) (w 0xd541a88353068e 0xee3ee82bd10ba 0xc6414e82970d25 0xddc6e7403d9bc2)) (q (w 0xee01d892a8153 0x6443de803d0f35 0x25740c042bd8316 0xec15e88a68303) (w 0x357201dc7190fba 0x30bc61e88af1ba2 0x188c45685c70c66 0x17c42a74719912a))) (q (q (w 0x115c5cd83e10c62 0x298c3e8855f083e 0x15645e28902950f 0xa5456d88af0726) (w 0x110454388b11836 0x193c45688950112 0x229c1a688ab0c46 0x9d2481c8450eee)) (q (w 0xcb404281dd043e 0x1aec2e3817f05f6 0x1b2445688f30d56 0x1e6c6bf8d970c46) (w 0x1aae1a68275908a 0x1b2c3ac87191089 0x1b444a886cf1386 0x1b2435d832d043e))))) (q (q (q (q (w 0xaec1a6827d0726 0x1c66453885d0076 0x114c5cd8ad7076d 0x1642543ca6308a2) (w 0x9dc6e880851bb6 0xcb4617821f115e 0x26543ac89c312a2 0x1b2c36786d10d76)) (q (w 0x188c456834d0d92 0x225454388b10722 0x240c311864f115a 0xd3415d88451156) (w 0x188c45685c70fba 0x217438c803b108a 0x204c45388730fba 0x1aaa481c7dd10e6))) (q (q (w 0x240c3cd818f0e32 0x21cc01d82bb10ba 0x1aae4228da10fba 0x30c00c83d913b9) (w 0x18e4208804b08f6 0x5f40bd85130a2a 0x25443ab816502c6 0x1b0435d86870cc6)) (q (w 0xd5409d84f9065e 0x30e06d89348033 0x6bc1cc83210151 0x77417d42a38546) (w 0x1a4c32f809d191e 0xb943478009001a 0x22540448933126a 0x188c19088ad0b8e)))) (q (q (q (w 0x1e6c42282a30eee 0x643de803d1afe 0x217401d82bb057a 0x1aac44388a9100a) (w 0x1a4a01dc8a70fba 0x84c01ec3810706 0x164c3a442a3916a 0x270c4a885d10a2a)) (q (w 0x19121ecc6cf0da2 0x197e45a847b8c0e 0x229a343c5050076 0x1ddc4e185d1089a) (w 0x1a4c1ca829f0d9e 0x191c307859304b2 0x1aae439827d0c8a 0x1c6601d8ab51169))) (q (q (w 0x22d4481c3250079 0x11146aa4adb8076 0x22d456d8686978b 0xbb41c246878076) (w 0x2772617c25515b7 0x40c025844908ee 0xf64222896701fe 0x221c4538a6b02fa)) (q (w 0x1b2447988051152 0x1a1409d816302ca 0x13bc1a583930d96 0x594051895e82c7) (w 0xd2c1c986cb0d0a 0x30be3438c2e88ef 0x175c4538c2d16d1 0x183c322864309de)))))) (q (q (q (q (q (w 0x9f414d82a10d26 0x22c40b186aa987b 0x211413e8c2f187a 0x1ef4439803b116a) (w 0x58e42e87dd0d0e 0x1aae31f8b2d12fd 0x190412e831d0709 0x22d2617c03b116a)) (q (w 0x257a61ec03b0c0e 0x12c0b2495f9b66 0x244c344865102fa 0x2dbc38880ff0206) (w 0xa3c32b8db30a2a 0x22a4443895f0526 0xb6c09d834b100a 0x2a1c456404b908a))) (q (q (w 0x211445586230c9e 0x133c2fd40ff8b82 0xe446e086d08207 0xd2c23d84ef114e) (w 0x2f2a344c8730f7a 0xe4436488f30d76 0x1ef409d834b0b82 0x33ea4afc87310ba)) (q (w 0x9cc01781ff0206 0xe140e7824f13e2 0x325c61784ef0096 0x229c4af88b1187a) (w 0x1a1c42e87bd10e6 0x5f2025c1630fba 0x1a144a88d7108ee 0x1b44277877711e6)))) (q (q (q (w 0x11ec07f86c90d96 0x229c09d834b0722 0x1a2445840ff90e6 0x58c02587bd01fe) (w 0xec45a885d0d0e 0xa8c23d404b8fba 0x2eca07fc8b50a0a 0x4ec1c686c911e6)) (q (w 0x9f407f87bd0696 0x9e207fc8450fba 0x1c6431e8c97041a 0x23cc0bf80850a0a) (w 0xd1c01e83910d92 0x58e439803b116a 0x58c0ffc50508f5 0x3fc6bf803b116a))) (q (q (w 0x21cc025879b0fba 0x365a0b1c85d0076 0x4ec5d988f30d92 0x1e6c0b187bd0696) (w 0x21cc422885d0096 0x10444ee404b8fba 0xa8e025892a82c7 0xcba1c6c5b10d25)) (q (w 0x240c32244118276 0xec45a892b0c0e 0x1a1e12e8a1688ef 0x24ac3038ab50c8a) (w 0xec15188b508ee 0xb0402588b28547 0x12e422885d0576 0x21143cd80ff1b41))))) (q (q (q (q (w 0x197a07fc7dd04ea 0xa8c43980ff068e 0x368442e803b0096 0x4ec4ec40ff908a) (w 0x9d41c8887284eb 0x309c3ee85050f7a 0x217402580ff10e6 0x1f74409803b116a)) (q (w 0x325c327404b90e6 0x1a1c55a40ff8c0e 0xc94349427581fe 0x17046008cd48547) (w 0xfea1c6c38d0436 0xc8434944779682 0x22d41bc837d0d0f 0x3682344c04b0076))) (q (q (w 0x22d4422868908f6 0x36cc5b746898076 0x35fc28287bd0276 0x217445382bd0646) (w 0x13bc02581b31162 0xec45a86890fba 0xd3436b8da48077 0xf6c6df404b8512)) (q (w 0x244483812717a2 0x2b74499817b0962 0x27fc3cd8d7f1566 0x221c0ea82f1063a) (w 0x1b2447988051152 0x1b444a886cd0cf6 0x22b40cb827d175a 0x20ac439834d0c46)))) (q (q (q (w 0xbdc49e4091908a 0x2644457822304ce 0x1a4c12c824d1256 0x84c31188ad0122) (w 0x1b24482882b108a 0x1f740cb827d175a 0xbdc196409190e6 0x22d21edc267057b)) (q (w 0x12c455940918122 0x10c431b89070bfe 0x1f442df85e10b26 0x1a2645688b11346) (w 0x374401c862b1741 0x1a2402588af0b86 0x22b43af875912a2 0x24ac36486cb0da2))) (q (q (w 0x22a444383910c46 0x65c1a6882b108a 0x229c04888730fba 0x12e01d885d116a) (w 0xf6a048c2891161 0xeda1edc9050d76 0x1b5e2ef89c10846 0x198c49983230f35)) (q (w 0x1b02409c6af0e33 0x9b417b832d0e32 0xec4158dcb1026 0x1c66422804b10ba) (w 0xcca481c1411bc5 0x77c32b89030302 0x6060f082f905ee 0x221c0c0881304d9))))))) (q (q (q (q (q (q (w 0x211441588051152 0x1c646e5835106a6 0x217445a803b1056 0x15945d0404b8096) (w 0x170c30489eb076e 0x188c6e888ad0072 0x12c10f8223115e 0x20ac422885d1156)) (q (w 0x21146d088a70076 0x1b241c7404b8fba 0x16bc1db418187b6 0x2acc3e889c108fa) (w 0x9f414488b10b7e 0x374445782230302 0x22ac15d898f0bf6 0x37442c043538c0e))) (q (q (w 0x1e3c3cd43db908a 0x22c45918ab30fa2 0x1aec13e82890d92 0x22bc111832d0302) (w 0x22ac303835307b6 0xec415884510ba 0x368445688a70096 0x147c2c04181908a)) (q (w 0x21cc62f818086a7 0xd1c0ff8da08303 0x21cc0c0834b0f7a 0x606025884510ba) (w 0x9aa32bc13b0fb9 0xdf46b2471984fa 0x144c05285108f1f 0x25d44a884b104da)))) (q (q (q (w 0x159439587290c62 0xedc677825904be 0x108c23f85930b6e 0x1e3c3228cab09de) (w 0x22ac4c785fb0a36 0x88c30388ad0366 0x164c65540a5915e 0x204e28d878f19de)) (q (w 0x1c9c40980c30bed 0x181c15d832d0d7e 0x12c1a988af0446 0x30e01d882b10ba) (w 0x204c39586650579 0x88c061898f014a 0x22b44228353115e 0x12c453818118be))) (q (q (w 0x368442e803b1056 0x36c16a40c3908a 0x263c2fb81d5057b 0x22bc21188130b6e) (w 0xd4c3038cab08f6 0xd1c01d882b10ba 0x60402581b30186 0x1f7235fcc5f115a)) (q (w 0xbdc05247279bee 0xbea052cda10576 0x229c05287270d72 0x368435f872b07b6) (w 0x6040258c5f108a 0xbee42e803b1056 0xd8c09f813d0cb1 0x4f60e4869b0d8a))))) (q (q (q (q (w 0x77c09e834f1b3d 0x29419982fb03c2 0x88c2db8665048a 0x1afc45784230e56) (w 0xf6c3038cab08f6 0x221c62f81b31b42 0x211442e88051152 0x12c319803b1056)) (q (w 0xd1c0c0838b114e 0x16f42ef403b8186 0x1f72052c5a30097 0x121436b40c39afe) (w 0x329c28e8552827b 0x60648d8268827f 0x5ec0bf809317a1 0x78628f8c8283bf))) (q (q (w 0x145c2ff85591859 0x270c4a8863714fa 0x1b2c36786d10eb2 0x16541c882fb887e) (w 0x17042e288b1115e 0x217445a834d0c9e 0xd8e44a88a7032e 0x164c3bb82a70bbd)) (q (w 0x18ec45884310882 0x1b2c3ac8ccf0a2a 0x2d6a1edc6d112a2 0x177c13b858d0862) (w 0x1a6e14d85a7045e 0x1ae618583150d25 0x1afe150830b0d25 0x18dc34982db0a59)))) (q (q (q (w 0x177c2f085930ad6 0x1b1644384310872 0x1b244ca869b0d71 0x156c29c80528d37) (w 0x9dc6e3858c80a7 0x14e411786b88a73 0xea434f45398c9a 0x9f42e983dd00a6)) (q (w 0xbec28b85930a72 0x15bc34d88b1087e 0x179417a88a9110e 0x1b3c4e186c9132a) (w 0x13c427a86d112a2 0x1afa029c64d07b6 0x6ac3cd45398536 0x77c5e8817501ee))) (q (q (w 0x36fc3bb807904ba 0x10e422086c50bbe 0x201445488870862 0x1ef427884f509de) (w 0x2f422adc13509f2 0x12ec6df81df01ee 0x77c18b879a83bf 0x14e45e5855b0a2e)) (q (w 0x179440288a9110e 0x1b2435d88f30076 0x1b444a886cb0eb2 0xbea1edc85d07b6) (w 0x22bc1ed88b10b2a 0x22d41a6839100a6 0x229c0cb803b10ba 0x14e1b1864d112a)))))) (q (q (q (q (q (w 0xedc34984651575 0x169c2d2856b0ad2 0xd8e45585df0bc2 0x12f21edc22f0b19) (w 0x1f722adc69d0dfe 0x9642c6405380a6 0x27dc2bc469b849a 0x1d7c111859519da)) (q (w 0xd3414483930d92 0x17842d98b928af3 0x1144673469f8bbe 0x9b2362c69f0d7f) (w 0x23cc482817f123e 0xe4449e86c90576 0x88c36bc197069a 0x25c5a486ff915e))) (q (q (w 0x1f74029882b112a 0x217401d88a7116a 0x371439d8cce8e4f 0x23cc4ca895102fa) (w 0xa241c986c90da2 0x225404b87271162 0x1f740cb80531056 0x217445388b5069a)) (q (w 0x1a6c29f8bee8e4f 0x7c5e886b90c4e 0x2654457817d04d6 0x1b2411188f3120a) (w 0x9f41c989e31292 0x225404b8805110e 0x1f740cb80531056 0x229c45a834d0bca)))) (q (q (q (w 0x193442e803b05ea 0x2d642c6473b8e4e 0x1b5c2d386c9043e 0x22d41a686b90722) (w 0x229c0cb803b10ba 0x22541b18431012e 0xec3ee80531056 0x1bfc39d87270c9a)) (q (w 0x14c4158895012e 0xec45388b50fba 0x37142c6436390ba 0x87c45789950b26) (w 0x278c48a86c905f6 0x22c4144843f0726 0x25c393864d06c6 0x65c029882b112a))) (q (q (w 0x22d41a688a70fba 0x88c196405390ba 0xacc156869285f7 0x14e629c803a86c7) (w 0x1d644a8861b0d11 0xd3445386cb0da2 0x14e41c885cb0d13 0x22cc42e88b5069a)) (q (w 0x14e63ee882b00a6 0x29b444a80891b89 0x229c14c82590eee 0x186c45646d7845e) (w 0x1b5c13981f30dff 0xe4411786c9132a 0x217445a834d0d72 0xec41580531166))))) (q (q (q (w 0x1b5e3ee85391162 0x180c2ac88350b9d 0x18dc6e189410dc2 0x254445684f509e2) (w 0x26f454987591386 0x1e6c36586cf0da2 0x22a444383170722 0xec42e834d100a)) (q (w 0x15644a047279166 0x204e4de88ac8e77 0x14744158727114d 0x1b5c457859500a6) (w 0x14e629c88b1116a 0x5d429184ef14fd 0x4d409d87bd18d2 0x1ddc0dc808702fa))) (q (w 0xab4126825504ae 0x14c01d83170d72 0x1b2447987dd0a72 0x22d41a6827d0726) (w 0x22c443988a710ba 0xdaf 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,31738066279019207557824551),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,564555065922452710034360025104),(12,20771215915279992755492794126762762269),(14,827042477460455760500823244872),(18,515043509127709532471063355532),(28,1099011915513610422),(29,117660227911766),(30,9335016375532414804054),(37,1085497268340654256),(41,9298253505519292170305),(63,9334975834338937225364),(72,8855400972984204533807),(82,1139543212648169648),(84,7896075762190894997590),(97,963870386016665623),(116,64383048328715367900954771),(120,864753256096997423),(127,1139544311287136431),(129,1099011914708263090),(155,123615100178952994481725446),(158,72846562308902719162286256),(159,1089998668676251814),(177,16617053870286204615721217694883725318),(192,1292559484488859662),(206,11806208973588706598929),(217,16980517057),(223,29922832695026112912244742),(224,91819019944070),(225,94018043199622),(226,98416089710726),(227,124804368777350),(228,14905419600110310195234),(229,95117554827398),(230,99515601338502),(237,194621209362531),(239,214022026854349728736427705981523735232604053363187737),(240,73451025250240728497700998),(242,10847144912192706764806),(244,8781442908838773792903),(252,127001244287006),(253,105557411618831),(254,1035923583082487942),(255,139104529907869),(259,1425454),(264,9335151509361906786461),(266,62871485144761566481203340),(272,2170465435547780508135207559380998),(275,111225787599529900205940815),(276,747805852612901954708832616486),(282,963853889651286094),(287,837765199746654346),(288,1053937981860438154),(289,1053944578930204810),(293,2271899778577775247328590166507581),(311,100067437764751),(314,5132051335686465732871651736281244),(337,963869287847764054),(350,950361788171845811),(362,837769598330101906),(363,1089971177462849682),(364,1089973376486105234),(368,63140865383266934065693321275441217602),(369,15643361425051380760596),(372,16309330130),(381,11585037196439035723823),(414,6936818042713054355603),(425,1139544312159985846),(429,123617277192009961460531234),(433,8892294512816187121750),(454,5132046388459559026949980792676438),(468,14794739153262386675778),(477,16617114724944771795730637837180223498),(478,8929021365024385925136),(480,12027736550504451858438),(485,8781690634858845749391),(492,794833976715789493584905240608),(493,8781713157803979694253),(498,1094502817858248858),(501,139104395567134),(503,133605092892873),(505,1049431082355728518),(507,12986944725439260139545),(508,1486230763086635018),(509,1486246156249423882),(520,11584825526706189361181),(556,16107839632),(557,1067475718978773158),(567,8929224051753341321418),(570,1094503914618151051),(571,6694002338150963050771891461095495),(573,139104530170044),(576,76171366630310925731004551),(580,76473376688251951876759690),(589,8929251051358054056050),(590,133604757168309),(608,1026940026482163865),(610,8781690611216795689130),(637,307039356319737415769300418588),(643,1139536064882999453),(652,2535581007247682056356713288040480),(654,16242262243),(656,15705358563),(657,16242229475),(658,16040878255),(659,8818512056613516525702),(662,35365286459720864111280180),(668,623993718782142909346795077664),(673,1139544311690109143),(685,247614909629780805311978291224),(686,1621353597059530792),(694,1080992019110232232),(696,1139541563380875469),(700,20771479611373918284407259527203119136),(703,8597218688323234226386),(704,1139544312159944886),(716,574474002033427431583712354478),(719,13429734148749316948012),(720,2515288693821595332952751874785324),(731,1080994218401956012),(732,76171219020334487710703824),(733,76171182144862937689718954),(758,139102986395829),(770,1675403390463148084),(774,139104530301141),(779,9335156008563756302517),(780,1139513522210095258),(787,1837531326975754294),(805,1089954680358510679),(808,14351864145614343323654),(809,1139544862318100653),(810,14647012050793696149510),(811,963817603216941083),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,8966108529401225248854),(816,3023169),(817,3514655),(818,3547451),(819,1860013037537509390),(821,3350793),(822,3219725),(823,3350797),(824,3481873),(825,3514641),(826,3547409),(827,3186967),(829,3449113),(830,3547417),(833,3318043),(834,3416349),(835,963876435210371158),(836,53339614202317607861308384326550249503),(837,1022595298862544476828044877838),(841,963869287847886934),(842,1950141653927059470),(843,9335147008512937844936),(844,1139539913509281979),(845,1071985917487882413),(846,14499591248083033849922),(847,72846562308897770755719341),(848,71938023085115898064117894),(849,3186983),(850,3350823),(852,1094503917571203273),(853,76473450493250893776396464),(854,3481903),(856,34155991687194967395319822),(857,1765473732937826358),(858,16980418780),(859,1292586425543950368),(860,117660026503254),(861,3383611),(862,3416379),(863,1085492868750647441),(865,3121467),(866,72846562308897768608211089),(867,80273610948675),(873,3547457),(874,3219811),(875,41875509662607022173896424857526779936),(876,1819516928466272310),(877,14647165200672710262850),(878,14942313105852063088706),(879,80273610948709),(880,15052993570294320398402),(883,3187019),(886,3023183),(888,3481935),(889,3514703),(892,2892119),(895,126458199433302),(897,132506923581645),(898,80273610948638),(902,999917328870719511),(903,1035908187906162790),(905,130857387704489),(906,1089951383434608754),(908,1360184397399375886),(913,3023211),(914,3416427),(918,1058448728514674830),(920,1080944184179867760),(922,71939720181062681064751242),(923,1139543212648267957),(924,1053922586415644778),(925,8781690634856765448297),(927,73146948904729977818603690),(928,1094478076094898330),(930,1837532977048485940),(931,3579064710499651502097),(932,139104060145757),(933,102266595106962),(934,1418702609883955260),(935,1035923583082487945),(936,824256598411174023),(937,1026919683100868776),(938,1441187618846146589),(940,3416445),(941,70729097265498520043225259),(943,3383659),(948,1035943925054292115),(949,819738705199775883),(966,810742502202212376),(967,139103456207037),(984,1071953480082833547),(999,8633918497494601515146),(1000,132506990731440),(1015,1139542662556877013),(1016,1139544861915447469),(1018,819735405792378934),(1020,837749804301860922),(1022,864771402066083904),(1023,1053958323832209555),(1025,80273610948686),(1027,14315123807345938333762),(1029,80273610948704),(1030,34156139261156903793066016),(1032,133605831188693),(1033,133056343752790),(1035,24181431311140196295327758),(1037,23879015370781403396653070),(1039,1135006073687965820),(1041,76473413581748347780825288),(1046,1139540463399305416),(1047,846779544618852499),(1048,34156139337730741036646417),(1049,8412715207792929251482),(1050,123616834470152191827386402),(1051,10551929453568162258958),(1053,4612122915974116933661),(1141,13429788191944845393964),(1142,8855301942176215605295),(1143,12322934001327489499206),(1144,125359158403281),(1145,3383583),(1146,2629919),(1147,1445673074652561430),(1148,1445681871819456526),(1149,1292568831210160160),(1150,238048629882912),(1151,157784281055264),(1152,91583030719768197303885838),(1153,117570471193471488694116358),(1154,3383599),(1155,12986944725439260139551),(1156,2892063),(1157,1589788262728384526),(1158,1094496770007425226),(1159,1026940026280878283),(1160,1508768004556062768),(1161,3547423),(1162,309519165923712734181814820878),(1163,103366643761179),(1164,1441214007527989280),(1165,2482463),(1166,8855139778499468304443),(1168,68916963040788673358667911),(1169,11142315338119512449038),(1170,12886081569),(1171,226503757791264),(1172,1094477525801844870),(1174,109962371203209),(1175,999917328803635350),(1176,1364608281359892494),(1177,10551974489564368805902),(1178,102266796662930),(1179,139104596893867),(1180,19647258443765338347929626),(1181,2398346977998832746528),(1183,1139543212648366288),(1184,8781695141208057634991),(1185,1085494518957400239),(1186,68311392862410090492641326),(1187,139104530088114),(1188,19647258394216945615552526),(1189,3121505),(1190,134156593594569),(1191,963850593868234838),(1192,3514721),(1193,2892097),(1194,1445708812874547232),(1195,24181431311148993462222862),(1196,3121473),(1197,86322065752122),(1198,2580767),(1200,1134987379708313724),(1201,136125575894832257351907518491613175422997),(1202,133605160050886),(1203,29319845722916825407553568),(1204,1445681871819423758),(1205,126455515504774),(1206,105565330792512),(1207,117660630564928),(1208,139104395558942),(1209,14362787870),(1210,3547439),(1211,869298093920985248),(1212,1139516820342284448),(1213,138550679928919),(1214,1040432131183337622),(1215,139103523545288),(1216,16980418748),(1217,133606032556210),(1218,16309330098),(1219,103366643826827),(1220,1589797059895312398),(1221,999917878961684627),(1222,133055269830720),(1223,139104530219186),(1224,1094504467595583658),(1225,19647258394225192422604814),(1226,3383631),(1227,2892111),(1228,1589814654229069838),(1229,1135035207524417638),(1230,139104530268376),(1231,2744607),(1232,24181431293125797785813006),(1233,1049456368438526038),(1234,1044962120432017583),(1235,1040432130981970062),(1236,1134992872366907451),(1237,8486340029205837258813),(1238,8929061886975671803965),(1239,1026942225639629000),(1240,2398292919958622093326),(1241,8892393620597372199057),(1242,8781492448984833335435),(1243,23878056036510077672480790),(1244,16175128798),(1245,8191327264458348347539),(1246,16242098279),(1247,1035930179346415643),(1249,3481969),(1250,1914091971019407408),(1251,1071985917487980717),(1252,94905289007684416478355482),(1253,1441187618040840209),(1254,2398292928205429145614),(1255,9298244511517398925481),(1256,4612208486566060326944),(1257,1026938926702100680),(1258,1135037413930442924),(1259,12550840474),(1261,2398346977998832664602),(1262,2028448957264014187361744988487686),(1263,2028404384168011861222355525255174),(1264,11142315338119445266446),(1265,19647258394225192691040270),(1266,1071985919098314891),(1267,1139543212648317098),(1268,9335079444071958790344),(1269,1071985919098724522),(1270,999920077649698963),(1271,139104060407989),(1272,1071960626908471438),(1273,139102986403949),(1274,914332989407846546),(1276,1139544860908855483),(1277,71939646493174924548374592),(1278,837768498281513018),(1280,14020088508102268911676),(1281,133605092835482),(1282,13577366650333239574576),(1283,7084252354570109820987),(1284,999917328870465671),(1285,68916963067816319242567830),(1286,1053964373361049804),(1287,7084401006900703273116),(1288,100615380688935),(1289,7084387452663326171179),(1290,9298249011818089087188),(1292,106695673137442950270910544),(1293,6715407572583371096198),(1294,34156139261147557071765518),(1295,8486326530506415587462),(1296,106115020226720),(1297,76171219038350535755956428),(1298,58337054090517623562469515),(1299,1135040162575352020),(1300,1094477526070509718),(1301,1094477526070542490),(1302,869297544030929050),(1303,1076477965800095830),(1304,139104060407869),(1305,9335137998015148269772),(1306,119311374540934),(1307,12987016787981636993041),(1308,3023201),(1309,1094496769738989718),(1310,8929070911221921120426),(1311,9335151511563212128460),(1312,1094498969164882074),(1313,16376332457),(1314,999917328870744214),(1315,8154384215269987958920),(1316,1292586425544015904),(1317,122059885224090),(1318,10551929440923711389721),(1319,1094498968359362743),(1320,1071983718934585510),(1321,1085495067303846033),(1322,1292566082363932698),(1323,139104597278893),(1324,1441220604597633053),(1325,13356005721448725102666),(1326,7121294492848293650486),(1327,13355909257),(1328,1085498367583846576),(1329,1085494518756278448),(1330,1292586425275514912),(1331,29319698112917294823981070),(1332,8296213655892576140887563882840074),(1333,10551803340134145040406),(1334,1090000867967975594),(1335,1099011914909311159),(1336,1071985919098437771),(1337,1589814654229102662),(1338,29319698112943136233275424),(1339,102815746965565),(1340,8966117537701804040339),(1341,29319698112917294823981078),(1342,13577312604388730871887),(1344,8892402627248079167657),(1345,1040428282691272873),(1346,1414228693312036906),(1348,8523395679382683443335),(1349,69521204589670402100478086),(1350,133605831123154),(1351,132506990731472),(1352,309517654212968340240143351840),(1353,37782916796576828725092377),(1354,15772401839),(1355,10551929453568162258970),(1356,8486502191785355919560),(1357,1589788262728417302),(1358,1589839392300859421),(1359,999917878962176135),(1360,4612122915974116802589),(1361,34156139369260889183813712),(1362,1508768004824694864),(1363,9335142501614372888763),(1364,13577312604388260962352),(1365,73451025250241279394758856),(1366,1071983720075288745),(1367,133605830877365),(1368,8781695141208057888968),(1369,134156593717464),(1370,139104530301148),(1371,133605831139541),(1372,1139544312227070152),(1373,133604757135541),(1374,977398781112287415),(1375,1058467972988420301),(1376,1508759207657734176),(1377,29319845686895725909377038),(1378,240188175867049786649616834577),(1379,29319698112943135964528654),(1380,999914579554689163),(1381,8486502191235465887944),(1382,71939498793112749145948328),(1383,1585381974309797920),(1384,118761685827734),(1385,10551893412126692425745),(1386,896316943107276935),(1387,1094507216106094805),(1388,869289846577012881),(1389,864795044787617948),(1390,596756919013758955509357445152),(1391,1441249191900184608),(1392,98967590600800),(1393,1950076232918024206),(1394,1139540462862344379),(1395,130307027779789),(1396,1094496768799236243),(1397,1441220604597854240),(1398,76171219038350535755956427),(1399,238048629981216),(1400,1085498366040080493),(1401,157784281153568),(1402,1139544860908806301),(1403,76171182144862937690120394),(1404,999917878962077719),(1405,9298249009618260467913),(1406,8781442908838840983698),(1407,842273746773524627),(1408,12953419806),(1409,1085494518756016209),(1410,13577366650333239771216),(1411,194068164771872),(1412,122060556288027),(1413,1022605575949762050458300932138),(1414,1085498367650955433),(1415,1661881594719895584),(1416,8892402627248079421640),(1417,842273747780214938),(1418,4169432579004432777248),(1419,139104060137653),(1420,999917328870269063),(1421,29319845722916825407553565),(1422,16617053865335653605904364094353457167),(1423,9335115476166841434269),(1424,98967590600734),(1425,1441205211435073561),(1426,14020088509751939129436),(1427,1085494518957662409),(1428,1071983720075550921),(1429,1085498367919333575),(1430,1085498367919333552),(1431,175933739245600),(1432,8892402627796627103889),(1433,129208119345182),(1434,1094504467595583690),(1435,1139544311555596466),(1436,34156139369260888915304480),(1437,869298093987963025),(1438,1139539913106366621),(1439,62871706699349633019265160),(1441,999917878961684551),(1442,259998239548003133278107533346),(1443,133605830836371),(1444,16175161566),(1445,37783211944482009621430304),(1446,16175128791),(1447,896368328807712184896575864842),(1448,851282595832750218),(1449,1094492920508293259),(1450,1058467972988231819),(1451,1058466872805515403),(1454,8781695141206178586759),(1455,15772475614),(1456,1071983720075436198),(1457,76473192009122789901680778),(1458,1139516821147566234),(1459,1094496770006950035),(1460,29319845722916825340444701),(1461,8523395679932774531207),(1462,76473450479736795956920521),(1463,29319845686869884500394006),(1464,1139543212648243401),(1465,8781496958631842013354),(1466,9298244509318174605513),(1467,122060555894859),(1468,9298249011818089087177),(1469,125359158263965),(1470,194068164870176),(1471,3579082725450198777888),(1472,76171255886792789954470087),(1473,8191327264457543041159),(1474,37782916796570231252451357),(1475,71939646596776408078729384),(1476,1139544862318362829),(1477,8929061901822569136274),(1478,819754099772031030),(1479,34155991763778153507848224),(1480,1040453574143320214),(1482,125358889951436),(1483,8523395679932774801543),(1484,8781695141208057913558),(1485,125358889861273),(1486,139104396075177),(1487,34155991763778151360233489),(1489,1135040163179331785),(1490,238056951521312),(1491,1819511980663832616),(1492,1139543212514115805),(1493,2974031),(1494,11806479192865622065184),(1495,574474002033427431583712329902),(1496,76473450493246495461605581),(1497,10551785325185745502233),(1498,1139544858761240749),(1499,133605092581515),(1500,8191327264457341853834),(1501,846779546028163211),(1502,819708462857895969),(1503,1360181098931675150),(1504,76472122120488911333630093),(1505,1058448728716075162),(1506,153824247165813226898073070772647151149090),(1507,8966189605742276329642),(1508,14020088505352482938909),(1510,11843372707404541722672),(1511,819684822149750799),(1512,123615100291544634567647238),(1513,1441220604597805088),(1514,117269494144196338226946082),(1515,1441187618846318624),(1516,122105197422654854925770786),(1517,102816485294234),(1518,133605831155925),(1519,8781442908838572466311),(1520,999917328065020051),(1521,1058449279075868826),(1522,1094503917571219669),(1523,8892402596458196713614),(1524,72846562344937014410477767),(1525,122060556288147),(1526,8781695141208057569449),(1528,1094478076094881962),(1529,34155733468823776722681870),(1530,100059182276633),(1531,1099011912359174291),(1532,70427603630808318149271692),(1533,1080963972637270070),(1534,73450582312183234219262006),(1535,133605830910133),(1536,1139543212648366256),(1537,7121294495598012334134),(1538,103366643761299),(1539,702614870398582801),(1540,9335079444071958773914),(1541,8523422700980447428758),(1542,98416425255046),(1543,8966135548799832473746),(1544,8486502191235264069766),(1545,8486502191231237513350),(1546,133605831139506),(1547,133605831139509),(1548,8966135551548611543186),(1549,309519165923712737481087778833),(1550,70730351792731914195124362),(1551,8781438389294415822982),(1552,8892402627794479456427),(1553,1135039063399309484),(1554,8781690629910171271334),(1555,76472712515323478541836347),(1556,8523422700980582056135),(1557,599232499111764944048062873734),(1560,1049460773398061206),(1561,599232499111764944048062873743),(1562,1071983720074961031),(1563,8523395679932774949014),(1564,72846562308900519803453616),(1565,1085498367583994022),(1568,1139544311555645623),(1569,1085498367919390921),(1570,8781496958631842013357),(1571,131956832125040),(1572,9664061455),(1573,134156727894231),(1574,13577312602188029493265),(1575,131956831862896),(1576,34154552692529633180172302),(1577,129200267509790),(1578,702630267789516861),(1579,968374537145409671),(1580,15436791838),(1581,1071953480082833451),(1582,91281795357530870960750639),(1584,15436791990),(1585,8781492448984833540251),(1586,12214657102),(1587,963823652342865945),(1589,102265051004955),(1590,1080966175620202523),(1591,12987070831177165439005),(1592,14965981214),(1593,864790096045736000),(1594,8892118868581959295122),(1595,12322934001327489499150),(1596,15436791886),(1597,824256600088977543),(1598,1085464278964977830),(1599,76171219038350535755694252),(1600,102816283992218),(1601,8781690634858845749382),(1602,8966189605742276296870),(1603,8966189605742343676070),(1604,12550840490),(1605,130853629149353),(1606,76473487157030168680571050),(1607,71937949244090909535092874),(1608,8781492448434943377550),(1609,1053964372689502346),(1610,131947905556497),(1612,1085494518353567920),(1613,8966135555398848626838),(1614,73146875099735434166681735),(1615,102265051635847),(1616,73450730043779953600913542),(1617,4612208486566060097565),(1618,12986944725439192760337),(1619,1058473471284658342),(1620,16175194339),(1621,139104530301116),(1622,435806883542358030672054009992),(1623,1094492917286953099),(1624,9335151511563211866284),(1625,626471413208682846405227020459),(1626,1071983720075149417),(1627,1071983720276967638),(1628,1053911039865626654),(1629,67103352950441142543122578),(1630,8781690634856295686279),(1631,788210208870621214),(1632,6494042137350181625991),(1633,1071953480082710663),(1634,589330189235921020824535269543),(1635,1139540463399272636),(1636,1085496717980590253),(1637,1058467972987986059),(1638,14295900304),(1639,12987016787981905813536),(1640,3579082729848245190688),(1641,589330187723269991831885406374),(1642,1071985366658310313),(1643,65289410570967669760229521),(1644,16241836062),(1645,166580374077472),(1646,8633913996085943459883),(1647,15435489310),(1648,12214525982),(1649,16980345013),(1650,15435980830),(1652,999920077649698973),(1653,1139544860908757149),(1654,124825538748690652589318155),(1655,13355929156955920621615),(1656,1094503917571219657),(1657,139104530301021),(1658,1071983720075223209),(1659,15369683096),(1660,6936818041062713122950),(1661,15503966383),(1662,819708463931637777),(1663,8892199938323725557814),(1664,1085498367852257450),(1665,7121262966551994310710),(1666,12987016787981637378080),(1667,130306155282576),(1668,119311374590104),(1669,1134986279256858705),(1670,702640713217220636),(1671,71939831077705953421156518),(1672,132507124932784),(1673,13023964328121953124412),(1674,4929100957977402469016370397888576),(1675,13356005721448725102634),(1676,62128917192734),(1677,71939794188743396533059756),(1678,79172421288017),(1679,4827778040735130712100415426609286),(1680,139104597016733),(1681,8781442908838572515472),(1682,8892389086209204658342),(1683,1067447680156934282),(1684,1139543211641372845),(1685,1067456478330634413),(1686,56826413428426639160983694),(1687,124806650757288),(1688,8412557571359201657000),(1689,68915413320611904489603206),(1690,1135041812513841332),(1691,1089950282312196177),(1692,819684821075894287),(1693,11695686131284848214050),(1694,1058449279075877039),(1695,1094496769738989703),(1696,309519165923789313519502458912),(1697,309519165923789306371401580573),(1698,1012654900665982928595003260938),(1699,999920077112828061),(1700,102816283967627),(1701,1058467972317143179),(1702,1085463728873414798),(1703,68915671624569631903293594),(1704,8781438402490166026375),(1705,1094478076094898346),(1707,118211594469526),(1708,1067475172243120282),(1709,8781474434036232470663),(1711,698140964632444958),(1712,1949911),(1713,8781672599017242329258),(1714,15235293356),(1715,15235211436),(1716,2398346971951317434382),(1717,10551929462364255281166),(1718,846779546028318867),(1719,8412526040113959207050),(1721,98967590600782),(1722,819754099772031091),(1723,963872585039691799),(1724,8892371099298955641000),(1725,1139516821147631786),(1726,133056342933559),(1727,963870386016215063),(1728,79167052046361),(1729,1035926881885814886),(1730,1085495069049110694),(1731,1094500068206264470),(1732,13023757126250176700438),(1733,279803768724178316658479456278),(1734,12322780866295170981919),(1735,52780920479773),(1736,8966176069101918019757),(1737,6442835983),(1738,11806425149670160719904),(1739,1441187618913247257),(1740,197919140020263),(1741,14966063190),(1742,2398288416358994722833),(1744,16242098231),(1745,1876184),(1747,869298093920878737),(1748,8781474436235658649770),(1749,1099011913835569335),(1750,1076485117055426698),(1751,869298093786661009),(1752,8744797145060078903469),(1753,963832449174519889),(1754,963832448436281423),(1755,963823652343128097),(1756,117660629778465),(1757,122408351372412926619615298),(1758,7896017208799139078230),(1759,123315045737123898500644930),(1761,111234162421339913628229664),(1762,100953202058577937049501710),(1765,963817602411651087),(1766,1288112508703596570),(1768,1058470721363820599),(1769,1094496770007195795),(1770,963823652342865937),(1771,20771215915288153484462596383238602758),(1772,2069018727022511956627962493747206),(1774,7895909093815544946774),(1775,10551893420373096783898),(1778,1094503917570875561),(1779,623994626362167588914338332843),(1780,1071953480082833423),(1781,199565723009056),(1782,8892294512816187367510),(1784,16175055023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568496,get4 s2568496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae42d387d10dfd 0x1b5c02988b30076 0x371236bc8731162 0x77c28b46ff9b96) (w 0x25c21f8ccf02fa 0x221c18b879b112a 0x2544479803b1152 0xe4c36488050da2)) (q (w 0x217445a834d0512 0x21cc36b88a70a72 0x21c3bb41df8fba 0x241413e82ad1246) (w 0x1ae41c886c90d12 0x217445a834d0076 0x22bc45880531166 0x77c45785790a72))) (q (q (w 0x217445488870fba 0x21cc29c88b5114e 0x14e62e3881283bf 0x1a2645885bf1025) (w 0x1a244de8579145d 0x221c0ef85391056 0x22d4453885d1152 0x21cc6db887300a6)) (q (w 0x2cb46634053914e 0x14542778a5683bf 0xd2c1c886d112a2 0x18ac21882110f7a) (w 0xe342ed85df165a 0x217418586b91bda 0x21cc45388b10076 0x134455a421180a6)))) (q (q (q (w 0xe362d5822f0b1a 0x22541ca843f07b1 0x9cc13e82550a73 0x162c1c6852303e6) (w 0x193c35c85ab045e 0x26f21c6c8a70076 0x1a2612c82551956 0x181c4c789371b51)) (q (w 0xec35c8689137a 0x174a344c8ad0a42 0x113428e89c30e76 0xe543bb8cab0d9e) (w 0x9f46de825904aa 0x14741e546d78076 0x9cc687824f1956 0x1a240f986d704f2))) (q (q (w 0xe3401d830b0d72 0x21cc453882b0422 0xb1c59b421180a6 0x1a2666d8266871b) (w 0x164c28d8deb19dd 0x158c0f685db0aa2 0x158422985e08daf 0x1c9e6d983d88ac3)) (q (w 0x29229cc2890a71 0x145435c843104aa 0x13bc1c986d112a2 0xec6558ab5068e) (w 0x1cee45689bd0b46 0x2cb43bb84511059 0x1cec13e8287014a 0x263a39dc8ab0b46))))) (q (q (q (q (w 0x1b244de86bb150a 0x194c35c491f8726 0xd1c329c9bd0c0e 0x263c15d893a9257) (w 0x88c4de885d1277 0x22bc290892b10ba 0x1cee01d88ad0e76 0x1452495c2550d71)) (q (w 0x24ac32384ef160e 0x24fc600843104fa 0xec39d855f0b46 0x14742f286269257) (w 0x6c06485510cb6 0x99c198832d03ba 0x1b2448286bb19da 0x88c29b839313c6))) (q (q (w 0x16c436b8692927b 0x221c49e827d0fa2 0xc2c17a885d100a 0x1b5e457803b0abe) (w 0x1a4c2d88b2b1561 0x7fc28e8aad0a9e 0x1b5c1a3834b0f7a 0x1cec2af830b1256)) (q (w 0x1b5e01d88a710ba 0x1f7239dc6b90075 0x265439d89c70dfe 0x229c1a383930d92) (w 0x21cc36b88b10512 0xe4a37fc0530422 0x191c61382890e4e 0x217437f873b0b56)))) (q (q (q (w 0x14c36b88b1114e 0x247a37fc21110e6 0xfe2393c8ad0a42 0x174c2bd8597087e) (w 0x1b642ac85eb0b9e 0x1ba43938537127a 0x6c06486590caa 0x270c1338331065a)) (q (w 0x241435d875f19da 0xe4c4f186c90d9e 0xbd44028887068e 0x22bc11182890076) (w 0x7fc4de473b90ba 0x22b4393834b0f7a 0x22bc11188b10512 0x17ac1fc857a8e4f))) (q (q (w 0x196432a86d90dd2 0x6c0648597087e 0xcc419685cf0ba6 0x1d7c67689c304ce) (w 0x1b3c2ac89050d76 0xe4c4f1893d0d92 0x6e29b82230512 0xa242a881dd0d11)) (q (w 0x2c7a1fcc6d71162 0xfe645583f90aca 0x173c344c8fd0e79 0x99c0ee85510ab2) (w 0x14741fc859319b6 0x6c1a587bd03fe 0x22bc111873b0e4e 0x1b5c45882890dfe)))))) (q (q (q (q (q (w 0x217440288870422 0x21cc453803b05ea 0x21cc4538db700a6 0x22cc6798cce8037) (w 0x1ae430d89510b56 0x84601d83930da2 0xd1c1fcc3d90729 0x22b4144843f0422)) (q (w 0x170c41588b1112a 0xf2108c5c50b7a 0xcba01ec03b062a 0x333c38886650cae) (w 0x3fc13a82bb09de 0xd1c01e87bd137a 0x171c44a88ad10ba 0x22c445380530c9a))) (q (q (w 0x2df201ec01b0b82 0x13bc3de8ccf0696 0xf4409847b03fe 0x17042e388b1112a) (w 0x14c00d88a710ba 0x1b241c8403d90e6 0x26f41a3893a81ff 0x20ac11188ad0a42)) (q (w 0x844457885d007a 0x21cc45380530036 0x165c23989dc83ff 0x333c28b80c907ba) (w 0xcb419885d30ba2 0x25435d89c312a2 0x1b2436786d1011e 0xa2421f839313c6)))) (q (q (q (w 0x7fc2df88b1112a 0x20144548887068e 0x217401e882b0446 0x14c00d8211115e) (w 0x1c9a047c873114e 0x217401d88ad0ca6 0x10fc1ec8918812b 0x14e445840c98512)) (q (w 0x20ac04780950b7e 0x21cc4538211007a 0x229c6db801b00a6 0x36bc349401b90e6) (w 0x6c183830d0152 0x242c28b403d8076 0x2561158d30811f 0x52c6a740a99a9e))) (q (q (w 0x846248842c83ff 0x353a13ac3b90aa9 0x2643fa4307829e 0xd141278388861b) (w 0x19fc0a245398682 0x246c13645978caa 0x94c1a1465382fe 0x229233fc25d0caf)) (q (w 0x54c0e046d7812e 0x1c9e67e876c8dff 0x10b239dc279040d 0x1c1c48989951ad6) (w 0x12444d048138e22 0x204e4098517092a 0x1db439388430112 0x1f4c415c6250e4f))))) (q (q (q (q (w 0x21760d581830c4a 0x21721b0cd3b06c1 0x21c4a4485d862e 0x246e28f89ea9217) (w 0x247e312861d10a5 0x58a495c35d0f75 0x59428a8101011a 0x1a144a8817b02fa)) (q (w 0x1b2436586d111e6 0x296400a84b50966 0x210c27c835d1542 0x1fcc42087b30fea) (w 0x54c0a886251092 0x1f4446e4163826a 0x58c4bd416591ce 0x25c648820682c7))) (q (q (w 0x24c2cb493b810a 0x8e46a8493d811a 0x214454e8cce92bf 0x210c310884d15ba) (w 0x18943d9835d09f2 0x1eb242ec85d0306 0x9543e849a189f2 0x21744bd49c184ba)) (q (w 0x276630e87c890bb 0x21724eec2ad0d89 0x217618b896d062e 0x211a485c2871215) (w 0x217642e896d8c4a 0x2172058c0b11a99 0x60c415485d862e 0x21424fbcce10362)))) (q (q (q (w 0x1e024ffc84d0abe 0x285e64a8775087e 0x25b442e830f13ed 0x1552187c85d061e) (w 0x12540bf485d8ace 0x2a8449d86c911e6 0x1ecc5c6884314b2 0x213249dc625107e)) (q (w 0x6e24fbc6250c42 0xa6413b4a2f861e 0x1e42542c22b14ff 0x2f3c3e94a878c4a) (w 0x35fc04b8c50953b 0x25bc3e9884310a2 0x27da58fc48f0c4a 0x273c229891f1556))) (q (q (w 0x2aae2478b1f0bc2 0x189448f82d30fe9 0x81c13c87b10136 0x834109821b1556) (w 0x60c51782e5064e 0x77413a4a2f861e 0x35fc07e878884eb 0x2cbc53140fd891e)) (q (w 0x145c218843f11ca 0x2aae16786c90e0e 0x3ec58fc09702fd 0x2aac47987eb1657) (w 0x26340c182071146 0xb3c30e88db091e 0xc540544aab8c42 0x1ea45558cf7029e))))))) (q (q (q (q (q (q (w 0x28bc167861d0c96 0xc3c0da848f061e 0xa7c0f382788153 0x2aae0078d6e945f) (w 0x9040bb85a90101 0xb5c129800d01ce 0x1d4a040c47b0c8e 0x2cde6d1831d064a)) (q (w 0x181c4c78a431a5d 0x2d662d885de9683 0x141c1db85af0c8d 0xdcc1b78ae096b7) (w 0xab415987529727 0x2f2e36989ca9743 0x23425e7c3731a55 0x2041a04bef85d2))) (q (q (w 0x295c26983428103 0x2142600c37304a6 0x4c459b4c278c4a 0x1cfa616c6071802) (w 0x301239fc1d504a6 0x184c16b800d0482 0x13aa617c73f1962 0x16dc16b841901b6)) (q (w 0xdcc1b783370c7e 0x2e6c59b463f985e 0x18fc2d785b1185f 0x18fe299830f185a) (w 0x18fc2d585a9185d 0x2e6a31fc30f0a66 0x133c2808b3705d2 0x247c6558ab506e6)))) (q (q (q (w 0x2d02174c30f0c7e 0x17ec26e86190262 0xcfa31fcbcf0c0e 0x18fc48f475b8eb6) (w 0xd0231fc2e9061e 0x2ad259bc64709a6 0x126a081c6070206 0x40c48f449b91a2)) (q (w 0xba618782e90c7e 0x1452187c3730cad 0x22c4f1463f9312 0x9340ef4657850e) (w 0x19341b9830f0686 0xc3e1b98d2883bf 0x2d060ef898989a6 0x2aa2616c43f10a1))) (q (q (w 0x100c2c64aa98512 0xba261ec64d185f 0x186c45d42e9862e 0x2aa451c8cce987f) (w 0x317e14481fa98a3 0x22c21b1c3630bbd 0x1f5a634c2890d8a 0x1b4c489839502fa)) (q (w 0x285c47685150e22 0x1a7a648c2071892 0x10cc1ad86e108e2 0x1dec3c284310872) (w 0x9f414187730ece 0xe544e583910a2a 0x75c32686c90e0e 0x11044aa89ca88e3))))) (q (q (q (q (w 0x23cc0be876512ab 0x110435b447188e2 0x11c43eb877102fa 0x81c62481351922) (w 0x285c476863e88e3 0x107422b463f840e 0x5dc31f8b2d0bbe 0xd0c10f824d04a2)) (q (w 0xdc432684710cfe 0x5da238c2071892 0xd0c238825109de 0xdc4286814f112a) (w 0x4b417481831b36 0x19fc1b1412d836e 0x333c09a84311162 0x23cc4a8817d0a2a))) (q (q (w 0x25c52c86c90da2 0x22d43ee87bd09f2 0x7543268873112a 0x1f1c1ae88e6836f) (w 0x11c64a9891886c7 0x14340db463f999e 0x6ac6cd82070306 0xd12096c2e9025a)) (q (w 0x156a648c7531556 0x10242788c9587a6 0x10ac21685150a2e 0x11045e586f50e22) (w 0xa8a64bc8b50eee 0x4b4151c50d063a 0x2041a1412d85d2 0x1434439408186ea)))) (q (q (q (w 0x1a2e34586c886eb 0xc741928b410d25 0x15544564b419156 0x7740f183b90ab2) (w 0x270c135842d0ba6 0x1b243678905132a 0xa2406483470726 0x25c5a088b1087e)) (q (w 0x21cc44a88450fba 0x60c28680c98c9a 0x1a2c1ca41e39b36 0x13dc27986e08d17) (w 0x81c0f1812c9683 0x1452096c31705d2 0x41c48541e389de 0x211c3bc885f069a))) (q (q (w 0xba600d882b1186 0x6c0c1882b12d9 0x242e096801b19c2 0x25c266dc6251079) (w 0x2bcc0be43eb87d6 0x33861a5813b12e3 0x210c3e987b3012e 0x81c0c18cdb0c4a)) (q (w 0x4b400d890b0356 0x341c3e8412d92de 0x339e1c18d289217 0xcc2096c3170259) (w 0x1b44360839304ca 0x4b6286812c84cb 0x92a415c1971055 0x92e31a8639081e)))))) (q (q (q (q (q (w 0x2f3e19f8bcf1555 0x26045e7873f0ea5 0x210a39fc47b0c8e 0x33ce44a8ced8c4a) (w 0xd8a67ec07902e9 0x162a1b1c3911232 0x341e326867f0466 0x18660078d310c31)) (q (w 0x34a60a981511005 0x241a695c31719e5 0x325a64ac42d192a 0x25c0cb88871152) (w 0xd0c128816e992f 0x20ac64b4d3b86e2 0x325e695811d040e 0x53c28285ed0101))) (q (q (w 0x1b146134081992e 0x1a2c076824d0512 0x75c1b88d3b0686 0x2e32613c1970c9a) (w 0x25c6138c978c4a 0x3b41268c68984f 0xdc469d83430d16 0xc9461388ab0d26)) (q (w 0x25c0cb864d13ae 0x4b4040814f040e 0xd6c6df40819a56 0x20618b8080984f) (w 0x4a39fc5ed0e7d 0x3252009c00b0022 0x1bd438884f709e6 0x1ef42208bcb12aa)))) (q (q (q (w 0x20ac44388a90eee 0x81c04b8197023a 0x247a454c0811a56 0x13e43e4491f928e) (w 0xdbc1b98c9092ab 0x31a612987d09797 0xe441a3873f02c5 0x134c0be88f30d92)) (q (w 0x24ea0b1c197026a 0x215239fc1970c9a 0x23cc41b884b1796 0x65c1a383910d92) (w 0x204c58188509277 0x9f4144862513ee 0x58c39f893b0d16 0x25c0cb831d064a))) (q (q (w 0x58e0408d2b040e 0x58c06481b70545 0x20410381971152 0x32617587528103) (w 0x982040c3170101 0x33b400d4163868e 0xe0c67e41b78102 0x2fc21888128547)) (q (w 0x72c020839504fa 0x1a2e03c8097032e 0x1cfe3128c2d1025 0xe4440f834d13f9) (w 0x4b4345831d064a 0x4d40be88f30d92 0xba40a68149012e 0x20400d81b7032e))))) (q (q (q (q (w 0x1894425468b840e 0x241c249817e9153 0x23cc4ca8951085a 0x2fc36486d10862) (w 0xd1c12a812f0722 0x1e40cb817502e2 0x27740cb873e825f 0x25c326812f09fe)) (q (w 0x325a097c2071152 0x4bc18e8493864a 0x65c09682e90d16 0x20400d81b7040e) (w 0x137416a891e825f 0x124a0dbc31d0292 0x20ac18e81b70546 0x6c096812f0a0a))) (q (q (w 0x3b40b8412d8102 0x16d4323412f89fe 0xba61c18509036f 0x1eca096c3170259) (w 0x25c66d862519c2 0x6c0cb820719da 0x20618b812d0102 0x4b636482f90ccd)) (q (w 0x206a249c3c9194d 0x202333c39b073a 0xc5c42340818a1a 0x229c040868b8c4a) (w 0x4d433f40818102 0x20ae03880b68e7f 0x202454c64d0e25 0x2142040c9730a1a)))) (q (q (q (w 0x19341e5491f999e 0x24ee21280b68797 0x314a040c3170101 0x2024eec6230c3e) (w 0x165445040818a1a 0x25ec45a4b03913e 0x2f402c8d2692f7 0x236a5e5c5df017e)) (q (w 0x26f64de88ad0c3a 0x1cc24ecc9d90f79 0x30b6007800b0022 0x5c2107c20f0e9d) (w 0x26f23a7c38704b6 0x162a629c7d11956 0x188c43d4c9184ba 0xab43b84c95907e))) (q (q (w 0x193421884410bbe 0x204286896e992f 0xfd427784ea8103 0x33f630d887a99b7) (w 0x1eda040c3170101 0x16c464b4d278316 0x2aaa695c43f10fe 0x187c38a4d3b849a)) (q (w 0x2e34005800f0022 0x187c30d884c9a9f 0x21346be8852909b 0x355609d817c9aa3) (w 0x1d8a6aec2ab1a5d 0x32c26b7c18b032a 0x2cda1bcc1d506f2 0x20259bc981179e)))))))) (q (q (q (q (q (q (q (w 0xbcc2fc40818646 0x21a411188de85e7 0x35c63128d9a979f 0x301e6b78c070ec9) (w 0x35be42d80970fa9 0x29aa6bec61b11ad 0x27743e94d9b8316 0x367e312869293bb)) (q (w 0x287610f85931439 0x36ba0c3c1870f7d 0x69c43f4da586ce 0x6443ca4da98f4e) (w 0x69c3c44daf832e 0x188c3d14db3832e 0xaa43c64db78f22 0x36f60ca81910ec2))) (q (q (w 0x37060c8818b0f0d 0x37043c4819b0f59 0x30b64668c2c9b83 0x3716595843f14c9) (w 0x244c6e3cb2b06e9 0x12dc1ba4dc98e22 0x37246e5c51706eb 0x1e546398d2b9a56)) (q (w 0x372613180811b5e 0x1934218843f13f5 0xbb41788d2093f7 0x1f5c43883151b92) (w 0x34ac3ca4d218622 0x34ae13180811b5e 0xacc4fd821d1795 0x10fc220887f0ee2)))) (q (q (q (w 0x31cc6e5864d0862 0x371c47987070616 0x36bc69081b51a56 0xc443eb88710f2a) (w 0x35ea4fdc2630102 0x1df40094bcb9556 0x2f1c1298b348027 0x2cd628688948efb)) (q (w 0x2f1e2868ddd1169 0x1f6c3cc8c6b1499 0x1eec27c88a49a43 0x329625b8ca49a57) (w 0x35ee47384f90f8d 0x371e3d584b71169 0x1e226e4c25f0171 0x1d820d2c195034a))) (q (q (w 0x6960d287650322 0x22d46e5c62111b9 0x376e25b87a29b9f 0x18ea6eecb031149) (w 0x298a6f0c8a51606 0x325c43d843104b2 0x371443f86211026 0x1434029887103f6)) (q (w 0x2043eb8daf0f2a 0x2043ca837504c6 0xc2c639405384c6 0x27ec188805306eb) (w 0x1edc0a78b1280a7 0x29245954b1389f2 0x14344398871096e 0x2043eb8daf0f2a))))) (q (q (q (q (w 0x220c5898a4984c6 0x5d2589c9fb0622 0xd041a180a904a2 0x14341b8814f10e6) (w 0x193427784f90f6e 0x2c4c6398a491106 0x14e02989fb0622 0x5bc0ba848b01dd)) (q (w 0x14e18a80528153 0x346a245c753131d 0x28a24fdc5bd0b46 0x6bc01e4a49805a) (w 0x2c4e2a584ae807b 0x12b256cc1af15b1 0xfc60238a5f07e2 0x325e08a8117038d))) (q (q (w 0x1e0a6e2c13514f5 0x2fca6f1c8a30882 0x88c4714bf3812e 0xdc61548e390da) (w 0x12a425687691716 0x25c21f808e9857 0x37ae4898b1e811f 0x23946f7c61b11b1)) (q (w 0x227430d88a29be7 0x13e468985129beb 0x1d4c0058a1e9a27 0x3c0058d329bef) (w 0x2ed65da8cb09a67 0x31fa1bec37d0fe1 0x73c15887f18ac6 0x346668c87e88563)))) (q (q (q (w 0x37e634686bd1391 0x28126fdc03703f9 0x18743ee4dfd889a 0x2e7e1458b9e9bff) (w 0x7b60f682170aa1 0x3432498c93104d1 0x22c2700cd0b09f2 0x1ef2701c7a7096e)) (q (w 0x1ef2702c7c30c42 0x13e4703c787096e 0x2ec1f680469c13 0x8741f943ed816a) (w 0xfce2868d3e843b 0xf92476c26311d9 0x16fc54043e58a62 0x34fe3128dd09503))) (q (q (w 0x1df207ec2f501f9 0xf400d477d8b86 0x25062e38940807b 0x358a2b0c5bf0ac1) (w 0x36f46d74d638a4a 0x2bee1d78afa9b7b 0x33125a2c5291689 0x14ac2d04cc58a4a)) (q (w 0x77e0eb81de8b43 0x626cec1931b39 0x75c34f40198316 0x1b160eb86c48d3f) (w 0x2bea4afc5c512bd 0x344409e43e987d2 0x1b1615686c4827b 0x10aa550c1a11541)))))) (q (q (q (q (q (w 0x94c5554afb8882 0x2f2e3a98bca9ba3 0x22f22bec57d0a41 0x3ec5354e0b8b2a) (w 0x37e66fc817c9c1b 0x383e3f481850f8d 0x320a708c4431229 0x2c00780110382)) (q (w 0x385606a8c929c27 0x1f1a70bc2cd0389 0x38663d387e91c1a 0x301c3bc81870fbd) (w 0x1f0c70687e4830f 0x301e45688650f46 0x38664588e1910d1 0x1e9a4bbc37b12ed))) (q (q (w 0x6143df4e0f9c1e 0x2be61dc8af89c37 0x1042708c28b1c21 0x334c1394e1d86aa) (w 0x387e1158aaa99a7 0x2edc13b8afd195d 0x16ee0e185ba995f 0xfb2710c1151315)) (q (w 0x304a711c27704a2 0x36cc3eb4c13822a 0x1c40da4e259b5e 0x9b2713c0bd0172) (w 0x28a262fc26718be 0x25446824e2992d6 0xc1406d8b8a9c57 0xd0c1b986189c5b)))) (q (q (q (w 0x38c621f88709c5f 0x18626a4c2371a91 0x192230cce2f0462 0xb340e146498b26) (w 0x1cc2717c3430682 0x38d60a98e3382a2 0x246271bc6d31231 0x349c3eb4e398cc2)) (q (w 0x38ee04b88a09a4f 0x1eb2538c23b14e1 0x349e69381a1032e 0x139a71ec1970e09) (w 0x65c3f24e3f8a0a 0x38f43fe4e4190f6 0x390e1a383909c7b 0x2d1a722c1151b0d))) (q (q (w 0x10c05c4b4785a2 0xb443b485fc9c8f 0x279c12789fa9c93 0x2eee5dd8e2e9c97) (w 0x38be44184f90f6d 0x17f2726c5c1143d 0x2a62727c0d701b2 0x65c43c4e51890a)) (q (w 0x84c70f4e538fc6 0x29b270fc27904f6 0x17f22d6c2330b5a 0x2d8a72ac2d108d6) (w 0xffc2714b63859a 0xffc0a984e89caf 0x246414489689cb3 0x27b623489ec92d3))))) (q (q (q (q (w 0x139272bce571419 0x307272dc73500ce 0x316a60ec00d01a2 0x88c2bd4c5b84fa) (w 0x30e07e80c29cbb 0x283207ec08b1c21 0x1e9a708c3b108ca 0x16ea0d1c7810346)) (q (w 0x20a2ddc1c70396 0x20e05b80bd04ae 0x2e6212bcc2912c9 0x82c4e74b998abe) (w 0x30a66bc855f1b0a 0x2acc3898615064d 0xf842534d858b7e 0x1db460d883c9cbf))) (q (q (w 0x33e06780ee9cc3 0x398e018802d0959 0x1e12732c0890ec5 0x36043ef4e678112) (w 0x21f20d2c1a50f3a 0x1dd2734c8bd032e 0x6a644b88710352 0x1f5a734ce690fcd)) (q (w 0x39ae3db8795030a 0x9aa736c18f0f0d 0x3e447b427584ea 0x182c5594e6f9b2e) (w 0x110435b8ad29ce3 0x28865108ae09ce7 0x2a2a73ac31b15c1 0x2272545c00901a6)))) (q (q (q (w 0x188c4274c6598ca 0x34c3a54e7791ae 0x18c42a085f68e97 0x64407c8d8a8a83) (w 0x32e665c87e89cf3 0x22fa736c1891cd9 0x8fc2c64e0b9c16 0x19b6336871c847f)) (q (w 0x248238ec62310a9 0x363c3df4921878a 0x17f2693cd2710ea 0x363e2548c0f01a6) (w 0x158273dc2a704f1 0x4340994e7d854e 0x16f45964e7f81ce 0x45c5c14e818b46))) (q (q (w 0x3a0e31188469707 0x36a248ec91d10fd 0x6643d64da9887e 0x6667358e6d0f12) (w 0x178a495c92b1149 0x25646ca4e6b843a 0xb2c115875292b3 0x2b162208ac49cdb)) (q (w 0x1fc62df81cf0fe1 0x39b61a18e6d0681 0x27f25efc1f517bd 0x22ea742c2ad0566) (w 0x2c0c2bb4e839d06 0x2172743c8a5113e 0x155a42ec5c703d6 0x3a262e383c903ea))))))) (q (q (q (q (q (q (w 0x230a67ac5c719e9 0x25645004e8b9c16 0x3a3607c8b1e92b3 0x3a3e42887e90f4e) (w 0x2dca562c1951589 0x3a461c8827d068e 0x2b4a23fc47f1ca1 0x8ec64b41938326)) (q (w 0x22414a89b09ca3 0x3a4674883949d27 0x3a563e381a1117d 0x1caa5decbbd108d) (w 0x168c6634e979226 0x122e697848a9d33 0x3a6e3a080671aa5 0x70a74ec3731b21))) (q (q (w 0x3a7e1828c57022a 0x7cc18282bb13b5 0x356e0168d5a93b7 0x1f4a70fce1f040d) (w 0x2192061cd7f0186 0x2b326bfc7c306aa 0x5fa750c3210636 0x171c6b04ea38112)) (q (w 0x39e4753c2071d4b 0x230466c87a91146 0xbd46a88da10362 0x15cc65388e09d53) (w 0x9a42e8855903ba 0x246409689b09d57 0x65c4604ead8512 0x3ab604b8eac9d5f)))) (q (q (q (w 0x174c17c8deb0e79 0x1e0c69b828b0d62 0x2302358c8a3012e 0x8ac1304d37887e) (w 0xbd47528d509bd7 0x4b41ca4eb19b42 0x1f4413e812d9362 0xbc428e8d4f0b4e)) (q (w 0x3ab44728ab31af2 0x3ac441c8cd9012e 0xbd46a888d1064a 0x22046d084c71146) (w 0x2be42164eb38646 0x2acc1788d349d6b 0x2e965d287109d6f 0x336275cc07102e1))) (q (q (w 0xc8c4408eb31d5e 0x309c4744eaf85ea 0x241c55986110976 0x10c45ca83b70a2a) (w 0x1f442f08d97083e 0xa0c36487070ac2 0x23cc2df855f04fa 0x2c7c47289b10f06)) (q (w 0x234475680971b3a 0x368440c8891119e 0x3e445182f51aa2 0x230475787a9031e) (w 0xc9c2c28c8a984f 0x2acc6c286150a3a 0x178420f8b95076e 0x157c73e82a70fa2))))) (q (q (q (q (w 0x3abc1c58da111a2 0x336461382070b8e 0x1f2230ac2f51aa2 0xd1c06f815902ee) (w 0x1b4c33e8d97024a 0x145c21081350e22 0x12c45ca88f114f6 0x63c07c8da111a2)) (q (w 0x48a06fceaf0f52 0x20d432d803f01c2 0x12e425d86e10cd6 0x24cc483808d0126) (w 0x1b44479867b12a2 0x63c07c86c90d9a 0x1b82070c293087e 0x277a0acc4b90976))) (q (q (w 0x23404982df018a 0x244c33e8933024a 0x3e453d85170e22 0x8e428e87129b0b) (w 0x1f241748a3d1a9e 0xd241ab88e910d6 0x56441a835b05b6 0x3846cb83471b0a)) (q (w 0x233c468828f0526 0x1ea40c788191122 0x309c10385c71d5e 0x230421f82f51aa2) (w 0x13ea73ec4071146 0x56450a81370c66 0x241c25884b90976 0x23cc4a8817b199e)))) (q (q (q (w 0x24c36486d10ab2 0x39f44d88395162a 0x233c46883b1080e 0x63c07c88191122) (w 0x230421f8eaf0f52 0x8045d34e7d9146 0x12e425d83270dba 0x333c48382f10826)) (q (w 0x270c4a886310ba2 0x2c5436786d10ab2 0x10fc0c7838b072a 0x147467a8d4e8403) (w 0x21ac51e82390456 0x20d41a382db0692 0x206407081591b2e 0x80461382071aa2))) (q (q (w 0x36844688e7d172a 0x228c75787a91182 0x233c44882f50c46 0x34f4575886a81c3) (w 0xf0c1db861111d2 0x1c4c42e8a430a3a 0x2e5417a8d510b8e 0x14525d3cda111a2)) (q (w 0xd6c6df859b1432 0x742058a7c9a7b 0x1c1c38589951386 0x2a9400e440b887e) (w 0x102c66784090826 0x10fc37287210aba 0x21ac1158c8c803b 0x34f447483491a9e)))))) (q (q (q (q (q (w 0x81c6cb8347174e 0xb6c13e843f184e 0x63c149801d106a 0x2e5410088190c4a) (w 0x23044728da111a2 0x188c4518eaf0f52 0x102e467889105ea 0x196c01f80c50245)) (q (w 0x24cc0bd808d0126 0x1b2436688f30cf6 0x38400e866b0816 0x3e431288190976) (w 0x2e541008293031e 0x23046d088d11cfa 0x188c4518eaf0f52 0x2394467889105ea))) (q (q (w 0x1c443698d96803b 0xa4c00e85171b0a 0x39f45ca8201051e 0x28430a88e5087e) (w 0x206444888cf11a2 0x63c4518da10c46 0x33644608eaf0f52 0xbc4193401d85ea)) (q (w 0x37c1dc8ab310ba 0x157c37885e1085a 0x26c4472869104fa 0x378c0448e931d46) (w 0x81c2e3801d0f06 0xe2c0c788c1184e 0x336407c88a31aa2 0x7675787a905ea)))) (q (q (q (w 0x12c475b850d09c5 0x145428b83f509de 0x228c6d0844115f6 0x1c1c46082f51aa2) (w 0x5fc34888f30de2 0x3e44518089031a 0x369a06fceaf0f52 0x169c28e8d790162)) (q (w 0xc6c6a78dd11382 0x1e0c15a8b310fa2 0x157c0d9832101be 0xbd46a888d10b7e) (w 0x28541d884548163 0x2c422a40df87d2 0xbd466c801d1102 0xef45ef83ec81c3))) (q (q (w 0x1e0c0428097040e 0x1ba437184768247 0x13c425d86db0d3a 0x10b42158ccf0a2e) (w 0x270c3788707044e 0x6440bf869111e6 0x6bc4aa8ea88403 0x102c2e381228817)) (q (w 0x23041008097040e 0x156407084070842 0x234421883e901be 0x18943118891119e) (w 0x3abc3d480f91146 0x1e0c66c80b111ca 0x220417a8d510642 0x3a8206fc8e9003a))))) (q (q (q (q (w 0x171c1de8bdf1c46 0x23440428097040e 0x2de2070c7831102 0x96c091c02517f2) (w 0x23441de8da71d42 0x39e2100c7831102 0x1e43e488c109f2 0x108618d8d4e87d3)) (q (w 0x228c468812307d2 0x2c44728eaf0f52 0x48e47482f50642 0x234409182a90841) (w 0x802091c2f50642 0x3abc09182070b8e 0xbd46a883210f06 0x102c46041239102))) (q (q (w 0x239447480df0246 0x336400e88810162 0xf0206fc78305ea 0x1a7408c86e3002a) (w 0xfd425d84ad17d6 0x10b421585170772 0x1a4447986f10e0e 0x33ec41c8097163e)) (q (w 0x13dc279843f0a1a 0x3aa446087c909de 0x22444678183035e 0x35443128da10c46) (w 0x3abc3d480f91146 0x7444080b111ca 0x23aa091c2f519b2 0xa042ae8a7d0ae6)))) (q (q (q (w 0x8064db8653050a 0x171c1de89791d41 0xf040118201040e 0x1a7438f872f0dc6) (w 0x102425c84bb0dba 0x10b42158ccf0a2e 0x23cc4e186f10e0e 0x230449981910d22)) (q (w 0x18cc0918d3701c2 0x233c468832101be 0x354431286231122 0x3abc3d480f91146) (w 0x7444080b111ca 0x8e3c182f519b2 0x1c444898b1f1d4d 0x23040c8843f0a2e))) (q (q (w 0x35446d080230962 0x3abc3d480f91146 0x7444080b111ca 0x26da011c2f519b2) (w 0x20e414586b11d56 0x10b421583b91d62 0x1a444e186ad0de2 0x224221818d02fe)) (q (w 0x2c447280230142 0x228c6a8801d1102 0x1ea417a8cd901f2 0x16c1f6401d9d5e) (w 0x3ec4d8402384fa 0x37e14480970163 0x9cc641822f0a39 0x3862e3829917be))))))))) (q (q (q (q (q (q (q (q (w 0x384091c3150935 0x38600e885303e6 0x26540c6ceb502fd 0x25c451420191e6) (w 0x297c6e4849a877b 0x214c256830b062e 0xc4471343e9803a 0x45c08a821d0e2a)) (q (w 0x23445ca83e90226 0x15ac2ef801d10a6 0xc2c24d421d8bc2 0x214c10e85b307d3) (w 0x17842b585df003a 0x102e0bb81b4843b 0x26ea210c62f0bc1 0xc5c2054477822a))) (q (q (w 0x18423f857f0906 0x97418884770e2a 0x398c185849b0d3e 0x15ac10e80af0842) (w 0x177c2f0855f0ad2 0x2202057c01d10a6 0x7442983110512 0x2647108714843b)) (q (w 0x102e00e88531cc6 0x297c24d82510171 0x214c5dc830b062e 0x8b41f44421803a) (w 0x28bc13b82790842 0x102e00e88530816 0x24b405c807d07d1 0x2f8203eca2f04f2)))) (q (q (q (w 0x1c1c4ca842d0772 0x1c5421f81150a2e 0x21404c809b1146 0x131c5ca84c300fa) (w 0x874103840b0962 0x214c46880af11ca 0x1f60c188c1003a 0x2e2c13883150129)) (q (w 0x2408b81f118ae 0x2e418083f0812b 0x126c116807304e2 0x214c04a830b062e) (w 0x6d204ac8d1003a 0x192a057c0b900f2 0x102e00e8853062e 0x1ccc28a84130ba1))) (q (q (w 0x422210c4450e0e 0x9ac0be801f018e 0x23cc48283bd02fe 0x1c0433b83a90842) (w 0x233c08e84bd0dfa 0x22040cb840b1122 0x1fac00e88530622 0xef43f543a99182)) (q (w 0x220436489188843 0x11de00e88530622 0x1b3c6cc84451389 0x19441ca871b100e) (w 0x9a407a80f700aa 0x10840bf826b02fa 0x1ea423b88f3120a 0x206444888cf0752))))) (q (q (q (q (w 0x214c1888881032e 0xea646087eb003a 0x802210c43f1145 0x1b2445180970866) (w 0xc444408197072a 0x11de460801d10a6 0x228c25ec0970859 0x22cc25683b9132a)) (q (w 0x13de20584b10fd6 0x16c42f182ad1bc5 0x1576218862b1a6a 0x15a4468897f14ad) (w 0x194230ac8e50c62 0x9a407a80f7044a 0x9a2335c0871b3a 0x113c04b842f0ae6))) (q (q (w 0x23a4170859f0cd6 0x126c122855d0c2a 0x13dc3ac850f0616 0x1b243658905132a) (w 0x1a7439786f7072a 0xee423b86dd100e 0x65c40c84a9095a 0x23043f583111102)) (q (w 0xc5c3d484b1062a 0x102c45983a911ca 0x233c448801d10a6 0x65c1de89b08753) (w 0x7442983111102 0x1fac1d480f31182 0xea620588b30a1a 0x22cc227c50d1be1)))) (q (q (q (w 0x11de1d482070816 0x2b227bc3111101 0x1e46f5459f889a 0x21ac3e4861586e2) (w 0x201c3708903026e 0x14542e885930826 0x230440c8891119e 0x167c3c184210532)) (q (w 0x270c338895102fa 0x1b4407b812111e6 0x126c3d486c90d9e 0xc2c18b83951362) (w 0x23040cb801d10a6 0xea4103847711ca 0x10b445141218fd6 0x7427b8852826f))) (q (q (w 0x13de117827288ef 0x4822cfc1150e29 0x1fac23b82950112 0x19c62778a008cd7) (w 0x31da33bc1530c31 0x45c2cf46b1933e 0x1b966f185168b3f 0x2e5437bc50d0951)) (q (w 0xbfc17e8e2d11a2 0x38237ec01d10a6 0x26f400e88530616 0xa545838a3681c3) (w 0x22cc32580e10f06 0xc5c3d481a70dfa 0x7442984771182 0x2cb43178a8a8c97)))))) (q (q (q (q (q (w 0x16c43e885db18a6 0x1faa37ec5c10536 0x1b2435d832f0276 0x1fc3e489ad1646) (w 0x33437e88e50c96 0xbf416c8e2d01ae 0x11dc46082bb05fe 0x1ea418a830b0936)) (q (w 0x21ac00e8853062e 0x9cc63488e480ff 0x26c43c1827d052a 0x323c3f5808501c2) (w 0x3cc2cf89bd0b8e 0xc54185849b060a 0x214c18b87a9034e 0x192e23b88c1003a))) (q (q (w 0x26f22b6cc310ad9 0x7442981f31ac2 0x1c0612f81768dfb 0x26f437e864d1825) (w 0x1bf60f981f10382 0x74429807f0c96 0x74609885280ff 0x214a38dc50d137a)) (q (w 0x26f237ec01d0dfa 0x171c71680090a4e 0x192c13982ff05b2 0x1fc12a824f0dfa) (w 0x214c18a830b0936 0x26c3c1407f803a 0xfe413e82951a5a 0x1c5447288a3087e)))) (q (q (q (w 0xdcc1a18d6d18ea 0xc2c24d807f0456 0xc5c3d481a7062a 0x11dc460801d10a6) (w 0xc54468867680ff 0x1152293c01d10a6 0x98420f8301125e 0x264039809504e2)) (q (w 0xfe413e82950f06 0x19342e088e5087e 0x230418b87a9034e 0x126c03f822d08ee) (w 0x7442983150616 0x378c1ec43f99146 0xa6c14c839511ca 0xc54185849b04fa))) (q (q (w 0x214c18b87a9034e 0xf6623b88c1003a 0x9cc0f9850d1379 0xc2c24d822d0c9e) (w 0x19de00e8853062a 0x19dc2e383f91379 0x1faa1ecc07f07b2 0x1e0a1fcc0851aaa)) (q (w 0x12ec0da866b016a 0x10fc667851709e6 0x1ea40d3838b1146 0xfc43e484771182) (w 0x19342e0830111ca 0x269c4f88271137a 0x1b44479895107f2 0x96c59187c90d92))))) (q (q (q (q (w 0xf641a382550706 0x1c116852710d6 0xc54185849b00fe 0x214c18b87a9034e) (w 0x1fe23b88c1003a 0x1b405380a30241 0x14b433780e302ce 0x18ec28a840f02b2)) (q (w 0x1b44342875912a2 0x12ec25c89d10d96 0xd7455084f914b2 0x23040d38891119e) (w 0x2846f1406d88ee 0x9dc32680948143 0x10c405087830532 0x8b44d389bd1182))) (q (q (w 0x214c18a830b0936 0x9540bb4095803a 0xc0422f827101de 0x8b400684ad094e) (w 0x1de286814d00ee 0x1dc1e683ad1701 0x145c28a84b109de 0x11dc46081a711a2)) (q (w 0x26f403687c9000e 0x23a4024822d134e 0xc5c3d4824500fe 0x214c18a830b0936) (w 0x34b2036c095003a 0xe4413e886b068e 0x1c44369839515d6 0xc5c3d481a700da)))) (q (q (q (w 0x1fc47484771182 0xc54185849b045a 0x2a2036c01d10a6 0x29641c887c9068e) (w 0x11dc46087a9034e 0x3dc25d8dd680ef 0x3a8c28b851501ea 0x1b2436888f312a2)) (q (w 0x228c6f187eb00ee 0x18402c87830372 0x34024806d0132 0xe2c40c8891119e) (w 0xc5c3d481a70616 0x11dc460801d10a6 0x196a02cc07f11d2 0x12ec6df806d81ea))) (q (q (w 0x14540be817f00ae 0x378c3f5842b0a2e 0x233c00a809b1146 0x23040d388191122) (w 0x2654479808508ee 0x1de36889510d92 0x196a04ac29511c9 0x14542158dbf00ae)) (q (w 0xb842e08af08143 0x143c21f843311ca 0x233c25d80a10862 0x1ea40d388191122) (w 0x230400e8853062e 0x28603f88e908ee 0x14dc051c50d1825 0x144c21c8dbb0db2))))))) (q (q (q (q (q (q (w 0x5fc07b80a1120e 0x228c3f5848f02fa 0x2244467829901c2 0x69c18a830b0936) (w 0x23cc04284771182 0x1b2c3ac86c9132a 0x1c5406086d112a2 0x1ea403f88e900ee)) (q (w 0x16400e8853062e 0xc5c3d48077013a 0x1fc474801d10a6 0xb3419e407780b2) (w 0x31f404a87828143 0x28438a802f0136 0x1f2443583470456 0x2964575839104fa))) (q (q (w 0xc2c24d8077072a 0xc5c3d481a7062a 0x11dc460801d10a6 0x1de02c807f11d2) (w 0xe544728de31799 0x238413e829b0532 0x126c115872d1a5a 0x1ea40d383150616)) (q (w 0x23a423b88c1062e 0x214c0f8807700fe 0xb643254095803a 0x214c38a81f10616) (w 0x95413840a1803a 0x7c4050822b012a 0xc54185849b0e2a 0x1dc02c801d10a6)))) (q (q (q (w 0x28605189bc812b 0x2544de80090e35 0x1dc00e8853134e 0x2a62e08be680ef) (w 0xaec32581f30141 0x2bac36486bb065a 0x87c115886b069a 0x16404a800900ee)) (q (w 0xc2c24d807f11d2 0xc5c3d481a7062a 0x11dc460801d10a6 0x1fac71289b080b3) (w 0x7442980f30226 0x1de23b838b1182 0x5fa03fc1970fd5 0xc2c42940958302))) (q (q (w 0x93424d80a1803a 0x37443e840e18426 0x10c409b40ef91a2 0x329c2ee83b90243) (w 0x2a042b1851d0b0a 0x7442980a101de 0xc2c6e840a181c2 0x3be00e885311a2)) (q (w 0xc5407781210bbd 0x239405088db0a7e 0x1ab43788269043a 0x214c0bf86530d22) (w 0x3cc02c8839003a 0x20e2050c0e1043e 0x3863f58059077a 0x20e43f583bd0141))))) (q (q (q (q (w 0x38432940a180b2 0x20e405081dd0fd6 0x28610f80f300b2 0x3be003800d0235) (w 0x37e47280df1145 0x48623b807f1181 0x4de00e831710a5 0x22cc4de85bf01bd)) (q (w 0x37e02c883908ee 0x10c42c98e6b0171 0x14fc29e84bd0aee 0x16fc2de88db11c2) (w 0xa1c10e878311ca 0x1ab4378826904fa 0x194c34686910e4a 0x20e423b8097163e))) (q (q (w 0x45c10f80f300b2 0x37c2cf805d00c6 0x48405081370f52 0x1fac451801d10a6) (w 0x228c6c4851680bb 0x20e446085e10862 0x1fac09080f300b2 0xab415983e88143)) (q (w 0x214c2df855f0142 0x22cc20589bd003a 0x102c04788a28143 0x20e407981210fd6) (w 0x28447288c100b2 0x12e41d440a19166 0x16441c88c10976 0x49416f8bd881bf)))) (q (q (q (w 0x1ea423c8124826f 0x7442980a10226 0x1c1c289868f0cf6 0x3cc070817f11e6) (w 0x59e09088c10fd6 0x233c03b81370721 0x16441c84771032 0x214c05081130f52)) (q (w 0x1b24347867b003a 0x3cc070817f11e6 0x228a03bc7eb0242 0x59c03b86dd0872) (w 0x233c28b8513081a 0x23cc38388c11122 0x48407980e102fe 0x10cc45140778fd6))) (q (q (w 0x10ac45141379182 0x230409b85150812 0x23cc38386910de2 0x48407980e102fe) (w 0x1cc13041378fd6 0xb6c474849b0b62 0x4dc0ac865d06b6 0x239418a8391068e)) (q (w 0x9f410e828304fe 0x23cc364807701be 0x44c3d480e102fe 0x224446780a10b3e) (w 0x230400e88531032 0x3cc02c883908ee 0x1763f5805d0242 0x44c3d480df0dc9)))))) (q (q (q (q (q (w 0xa1c460801d10a6 0x5fc479870708ee 0x20e402e8783010e 0x1fac09080f300b2) (w 0x22cc20586e480ef 0x23cc38388c100ee 0x1e0c090808702fe 0x20e407987eb00ba)) (q (w 0xe5423b405d80b2 0x145c38886d300ef 0xf5c01f40a19182 0x4241c882df0252) (w 0x143348bd50cf2 0x35ac01080570ca2 0x12f4215817d018e 0xa0c4518097163e))) (q (q (w 0x19f44ca80a1050e 0x1c4438386d31226 0x206444888cf0a2e 0x20e423b88c1003a) (w 0x157471f403f80b2 0x124120893703be 0x87c136801f0b2e 0x23a43e480a50686)) (q (w 0xd241ac835710d6 0x230440c889105b6 0x9f404b803f0862 0x31c4ba813508ee) (w 0x16441c8913163e 0x265c21740a5868e 0x7946df853f0a26 0x4e402b826d06c2)))) (q (q (q (w 0x25c481865900aa 0x244c58f80c712ea 0x21aa070c6a30cba 0x9b410f832b0686) (w 0x2f645ea80e1003e 0x233c1c88347014a 0x25c00e88191122 0xa0c460803f0872)) (q (w 0x25d409a847704fe 0x16441c8913163e 0x16fc53040a59146 0x2e403c83e881c3) (w 0x214c0fe8029005e 0x1b12014c059003a 0x12b4255864d0906 0xac01880b88213))) (q (q (w 0x1e40bb8109079a 0x1f24185862f0936 0x15ac1c8834702ba 0x11dc00e88530ad2) (w 0x26f4277813500ba 0x30aa084c27d01c2 0x294c12e8b950686 0x1644688dd11bee)) (q (w 0x74429830b137a 0x1934090c31500ba 0x424094c5e10bc6 0x9f400e885301c2) (w 0x2943888513026a 0x230401f8de30862 0x10bc3178b42814b 0x178c2b4883307ea))))) (q (q (q (q (w 0x26f4286805d11a2 0x5d2084c27d01c2 0x126c03e825f04ba 0x3844de856b0baa) (w 0x1434084812104fa 0x31bc32e87c905b6 0x206444888cf1b7e 0x9fc141801d10a6)) (q (w 0x13bc23b80591072 0x3844de88c10a26 0x4a4429407d84fa 0x1902084c0e1003a) (w 0xfa2090c5d50c56 0x4842ef81298b62 0x1f447481090ad6 0x26544a8851309de))) (q (q (w 0x4d405286c90da2 0x378c218801d10a6 0x10e402c8839012e 0x9f4460803f1146) (w 0x740948852814b 0xd6c1c841298ad6 0x23a40aecdbf026f 0x206444888cf0252)) (q (w 0x2e2a094c4771182 0x1f240a48029029e 0x4844748c6f00fa 0x214c2b581290bbe) (w 0x20e4141805d003a 0x144c277847700b2 0xa613e80e11182 0x57447485b10245)))) (q (q (q (w 0x144c01485e30616 0x23cc37886c90e0e 0xa0c052817d0d22 0x206444888cf04fa) (w 0x10c423b801d10a6 0x16441c80971bc6 0x230401f88a30872 0x1a045a081448053)) (q (w 0x7c02a80050cb6 0x9ac1348923018e 0x23cc4828b1f02fa 0x168c47080770d92) (w 0x230440c8891119e 0x1602c8839012e 0x31c00f80550cb5 0x2c7c0be826b04d2))) (q (q (w 0x1f604b88f3120a 0x144748dbf124e 0x11dc40c8891119e 0x228c21c80591072) (w 0x1601488c1007e 0x23844f38a8f0a45 0x15447485971246 0x36fc063801f043e)) (q (w 0x5f413582691682 0x23cc482807d163e 0x233c00280770d92 0x25c21888191122) (w 0x228c21c80591072 0x334401488c1007e 0x1623b88c10052 0xc2c28e8aad0935)))))))) (q (q (q (q (q (q (w 0x7e54785a30b62 0x2f2002c0050fd5 0x15a40844029815e 0x398c04f83cd00c2) (w 0xc5c24d8a5f0052 0x1741c584ad0616 0x9f400e8853062a 0x16441c82870f06)) (q (w 0x102c459850d08ee 0x1ea2014c0050962 0x214c01480df062e 0x3ada014c005003a) (w 0x16fc00e8853003e 0x37c3d480810952 0x22cc258805d00b2 0x9f4070401d8816))) (q (q (w 0x760028029003a 0x1ea40408201124d 0x22cc258847701be 0x16441c80970816) (w 0x117c254401f8fd6 0x22cc258850d00ba 0xa1c3c186bf0816 0x144518431003e)) (q (w 0x7423b80591072 0x1844559400591a2 0x2a3c12c80e0803b 0x243b48c108053) (w 0x239410e80a0807f 0x108402c8839000a 0x17600288e51182 0x874460843f003d)))) (q (q (q (w 0x16441c800511ca 0x5ea002c8a300ba 0x7e07a8125018a 0x230423b807f0009) (w 0x4cc47880be800b 0x17604b881a80b3 0x192203bc43f158d 0x270c1c98aa9068e)) (q (w 0x145c388870b0da6 0x365203fc43f0512 0x135457b40a186ba 0x2be3a88a1e814b) (w 0xd12062c0991509 0x385206fc2cd01a2 0xd1c338410982a2 0x48e376842a8243))) (q (q (w 0x21d2094c1f30aad 0x954355405380a6 0x21404b8e1e82bb 0x15ac58641678c9a) (w 0x17b434941818c9a 0x2c68f41fd8036 0x30840544201801e 0xc74555421d8536)) (q (w 0x322451e425f864a 0xb662bf863084c3 0x4d440d42e19566 0xcae2718c0907ea) (w 0xcf6712818f10e9 0x16fc3898b9d0a39 0x14521a4c56b133a 0x272c36889510e92))))) (q (q (q (q (w 0x225c0d4829b1052 0x27043e884310eea 0x35cc2d880290d8a 0xd242df801d10e2) (w 0x191200ecab30c26 0x1d543df41a992fe 0x19021a4c87510be 0x16c444d86311752)) (q (w 0xd5e18a830b1ae6 0xd862e0829b1889 0x741ab86071be9 0x39ba00ec01d18ca) (w 0xa2458a4357831e 0xef611c8e908753 0xf5e55883e10a9d 0x29fa160c2c11085))) (q (q (w 0x193448d43d9845e 0xfc60c78a4c87d3 0xdc41c881890f75 0xbf45b043f9868e) (w 0x8bc648440b8c9a 0x3ec751440d8c9a 0xef4103440f8f0e 0x66c45343bd9396)) (q (w 0x10863de831f0f36 0x1f743de818b114d 0x319c453403d807a 0x108223bc3190f36) (w 0x1a4c157839906d2 0x60c01e8da508ee 0x3754453403d9b72 0x4ca01ec03d0eee)))) (q (q (q (w 0x2fc05e816b005a 0x16fc2f040bd8082 0x35b44a741338ac6 0x1894427416b8132) (w 0xdcc6554369915e 0x10862c98595116a 0x2254096c0970259 0x11de3ee8845007a)) (q (w 0x37946838bff0d25 0x120e45784798a3e 0xf444a8b07199d 0x37b4070449b914e) (w 0x145425884311ce2 0x22c4583803d0a26 0x3684630803d0936 0x229c23b8207108a))) (q (q (w 0x2a1412f8d4c8937 0x2b4c04280c30eee 0xf401d817d02f6 0x31843ee85c71156) (w 0x6042588ace84bf 0xf418781fd133a 0xa841b68e6c83fb 0x31fa187c8ab1bda)) (q (w 0x2f1c18787d10cfe 0x97c09a847903fa 0x1c441ca86c911e6 0xe2c01e855f11fa) (w 0x126c44a84ef0b8e 0x11dc1038cfb114e 0x21146d08c610076 0x28140a7848284bf)))))) (q (q (q (q (q (w 0x164c55a897b178e 0x225421f84ef0ba2 0x3684630803b19f6 0x97c4588689108a) (w 0x81c01e88a70936 0x2c5c349425f88ee 0x164c2ca8421116a 0xd9c14b8b72861f)) (q (w 0x171c34384218456 0x10fc58785d088ef 0x120e190887288f3 0xc3c23c449b84be) (w 0x1cfc53d4479807a 0x20421887d10186 0xf44dc80290556 0x22c2155c03b18c2))) (q (q (w 0x225445382ab08f2 0x21cc01d88451b42 0x318423b84b104be 0xc6c24d86930076) (w 0x174223cc25f10e6 0x2c7c34889c31b6a 0x26e4458830f112a 0xc3c2bb44ab807a)) (q (w 0x1f4434688b10e4a 0x87c1298d3b02f6 0x17c4640833f026a 0x12ac3268b870a36) (w 0x11e431883230186 0xf424d869306ce 0xc6c23b82071156 0x21146d0825f10e6)))) (q (q (q (w 0x11e63ee803b18c2 0x126e1b283670d25 0x11dc73684dd0939 0x12ae24d88ab19f6) (w 0x149e01e8ddf0fb9 0x149c09a8c5d0685 0x225424d84ab040e 0x173c39e89751226)) (q (w 0x15642b389a3061e 0x36843118c6108f2 0x97c439803b108a 0x8cc1f483b6861f) (w 0x22ac5c386930aca 0x2ffc23b85c316be 0x182401d825f10e6 0x22bc630851f0072))) (q (q (w 0xc3e4228da1061e 0xc3a1f4c0810999 0x97e12f88730642 0x368428f85c30e25) (w 0x242187cc61108a 0xc844ce8873139e 0x1552048c56704fa 0x159c1f483e3041a)) (q (w 0x81c187864d0122 0x31844228da104be 0x11ec5d281fc87d3 0x21cc14488b10fe2) (w 0x2f7424288a71aca 0xf4326809107d2 0x9f401d88451b42 0x31842b381cf04be))))) (w 0x48c30f040e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,31738066279019207557824551),(2,1982578),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,810742502202146832),(12,2535548817783202240660741470543901),(13,117660630597718),(14,1139543211372970062),(15,86448526675461624815624211),(17,3407841001077535926276414782881841),(18,515043509127709532471063355532),(20,132506654998701),(28,1099011915513610422),(29,117660227911766),(30,14362001441),(31,69521425950584441463292051),(37,1085497268340654256),(41,1004408282301333551),(44,37887480728195765903539943364824760456),(46,23879015370789649801011226),(54,1012654900665982928595003195398),(59,34155733468823776454246414),(62,8377647825138995449960361045000223),(63,42041784819369028507202486142413168672),(64,14966702233),(65,515044717463179285298995609736),(71,279803768576604364068803043350),(72,8228211727261953761366),(74,14508844018487257410486286),(80,96718677764131256539545629),(81,1035946124077326470),(82,76171182144862937690120403),(84,1085463729074946190),(87,8486326530506415587471),(88,26296534869538143171977230),(94,4381515510643743258064598974210183),(97,117659959230487),(98,8781492448434943303819),(100,1103507265045233832),(103,954879131560116373),(111,842273747041968275),(112,132506654998704),(116,64383048328715367900954771),(119,117657945956491),(120,864753256096997423),(126,37783101309046414865981457),(127,226503757889568),(129,1139544312227029170),(132,8634076128427818246282),(144,14020520895449146466411),(145,1661872248267030542),(148,8781690634857772146863),(150,23878683261842879380979743),(151,7859033637662647066764),(153,1085494517749383337),(155,1012731670813146649328397598752),(158,8892402621749917253808),(159,1089998668676251814),(172,123314123386405014953541657),(174,76473450493250893776396461),(177,8707655931444491026493),(178,9298221959427019112550),(179,564568062428469943695556468751),(181,4340901177159967980320245832269910),(192,132506118127785),(195,10470162465),(198,55501070142877549440903508809371344910),(201,10551893430268634284049),(204,105563586494497),(206,11806208973588706598929),(209,8855121781696299016225),(210,10201727009),(212,1139544861445783740),(217,16980517057),(219,1139531665762648237),(223,29922832695026112912244742),(224,91819019944070),(225,94018043199622),(226,98416089710726),(227,124804368777350),(228,14905419600110310195234),(229,95117554827398),(230,99515601338502),(237,194621209362531),(239,9335137991415326679194),(240,73451025250240728497700998),(241,1585388571379499040),(242,10847144912192706764806),(244,8781442908838773792903),(246,8781690634856765464745),(252,127001244287006),(253,105557411618831),(255,68915671624569631903293579),(256,71939498793112199188775054),(259,1425454),(263,126455515504777),(264,12322825909438941618190),(266,62871485144761566481203340),(270,8892402627794412347534),(272,2170465435547780508135207559380998),(275,111225787599529900205940815),(276,747805852612901954708832616486),(282,963853889651286094),(287,589330793994077818007768629386),(288,1053937981860438154),(289,1053944578930204810),(293,517249969260297448407461202620828797698114),(299,73450766964290252902662348),(303,117659958689840),(304,1089974476467519658),(306,1059696320886729280101571313679),(311,100067437764751),(314,747787723374966377226004979726),(337,76472675437228434505547921),(341,40047334286575639837893277859910959135),(344,76171219038350535688724649),(350,950361788171845811),(352,819718359335002163),(362,837769598330101906),(363,1089971177462849682),(364,9003047057944844361938),(368,9003096597540745437394),(369,15643361425051380760596),(372,139101979648157),(377,1094498966950027442),(381,11585037196439035723823),(387,8412557571358597644445),(390,55012581810496695578968118),(405,344403642825109284231253845879783929667598),(414,864774693553692697),(420,11806781000567619321888),(425,1139544312159985846),(427,2398346975798534291481),(429,123617277192009961460531234),(432,1085470876840091821),(433,96723363809133160428855328),(436,128657223237738),(442,864791745313177664),(444,9335151511563211907253),(446,1139544861915488429),(454,1139544311555612853),(468,4169432579004432769056),(477,16617114724944771795730637837180223498),(478,96722847277798140854665233),(480,12027736550504451858438),(485,8523413698179507732623),(491,8781695141208057888977),(492,8781708621217057087630),(493,8781713157803979694253),(498,133606300901530),(501,16980516894),(502,435805674616520401644369838214),(503,133605092892873),(504,10551929459065653248025),(505,133605160050823),(507,12986944725439260139545),(508,96721039280698439496114207),(509,1486246156249423882),(517,8523413698178635456691),(518,8670987650767506497709),(519,5801155429879026014521381324292113),(520,11584825526706189361181),(528,1071962826737049773),(551,16174997679),(556,16107839632),(557,1067475718978773158),(567,8929224051753341321418),(568,1589832795231215648),(570,1094503914618151051),(573,139104530170044),(575,8486502194534135013576),(576,76171366630310925731004551),(577,117659086274624),(580,76473376688251951876759690),(581,9335147001362890719400),(585,8671014676765061988487),(589,7896075762192170156118),(590,133604757168309),(597,601708682454853319527666876502),(606,12322785372643577421855),(608,1026940026482163865),(610,8781690611216795689130),(635,8781708621766947348646),(637,307039356319737415769300418588),(643,1139536064882999453),(652,2535581007247682056356713288040480),(654,16242262243),(656,15705358563),(657,16242229475),(658,16040878255),(662,35365286459720864111280180),(668,76169411027718040785748122),(672,9003105609687802462407),(673,1139544311690109143),(685,247614909629780805311978291224),(688,1085494517279621265),(694,72544146395566073649102998),(696,1139541563380875469),(700,20771479611373918284407259527203119136),(702,131407546204387),(703,8597218688323234226386),(704,1139544312159944886),(716,574474002033427431583712354478),(720,307042076882487431396084695084),(726,8929282590301354418349),(731,1080994218401956012),(732,76171219020334487710703824),(733,76171182144862932320731270),(758,139102986395829),(770,1675403390463148084),(774,139104530301141),(778,71333523232276441975726225),(779,9335156008563756302517),(780,76472970648196653763477643),(787,1837531326975754294),(799,34155733486838174628306976),(810,14647012050793696149510),(811,23878683284360327426474001),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,8966108529401225248854),(816,3023169),(817,3514655),(818,3547451),(819,2914887322415409610766),(822,2957581),(825,3514641),(826,3547409),(829,3449113),(830,3547417),(831,130304678666394),(833,3318043),(834,3416349),(836,202864257794080),(837,10268442711),(841,963869287847886934),(842,1950141653927059470),(843,9335147008512937844936),(844,1139539913509281979),(845,1071985917487882413),(846,14499591248083033849922),(847,8892402616801510686893),(848,71938023085115898064117894),(849,3186983),(850,3350823),(852,1094503917571203273),(854,3481903),(856,10588940058398791647246),(857,1765473732937826358),(858,16980418780),(859,1292586425543950368),(860,117660026503254),(861,3383611),(862,3416379),(863,1085492868750647441),(865,3121467),(866,1085498366308491409),(867,80273610948675),(873,3547457),(874,3219811),(875,1134975278972657679),(877,14647165200672710262850),(878,14942313105852063088706),(879,80273610948709),(880,15052993570294320398402),(883,3187019),(886,3023183),(888,3481935),(889,3514703),(891,118761685926038),(892,2892119),(895,842264949942272134),(896,71636972226331059042861204),(897,132506923581645),(898,80273610948638),(902,999917328870719511),(903,1035908187906162790),(905,130857387704489),(908,1360184397399375886),(910,138550679928935),(913,3023211),(914,3416427),(915,55011437891655852034883615),(918,1058448728514674830),(920,1080944184179867760),(922,71939720181062681064751242),(923,1139543212648267957),(924,1053922586415644778),(925,1071953479478657070),(928,1094478076094898330),(930,1837532977048485940),(931,3579064710499651502097),(933,12483715223),(934,1418702609883955260),(935,41875144472763757057525538908229812372),(937,1026919683100868776),(938,1441187618846146589),(940,3416445),(941,8633923006042299809964),(943,3383659),(949,819738705199775883),(958,1094503917571096749),(966,810742502202212376),(967,139103456207037),(984,1071953480082833547),(999,8633918497494601515146),(1000,132506990731440),(1015,1139542662556877013),(1018,819735405792378934),(1020,837749804301860922),(1022,864771402066083904),(1023,1053958323832209555),(1025,80273610948686),(1027,14315123807345938333762),(1029,80273610948704),(1030,34156139261156903793066016),(1032,133605831188693),(1033,29319661219454985995280398),(1035,24181431311140196295327758),(1037,23879015370781403396653070),(1039,1135006073687965820),(1041,76473413581748347780825288),(1045,62870046285209169762017416),(1046,1139540463399305416),(1047,846779544618852499),(1048,34156139337730741036646417),(1049,8412715207792929251482),(1050,123616834470152191827386402),(1051,10551929453568162258958),(1053,4612122915974116933661),(1062,15436529779),(1070,127006881996969),(1108,127008761438377),(1137,9298212957725321977899),(1142,1080969473349263407),(1143,12322934001327489499206),(1144,125359158403281),(1145,3383583),(1146,2629919),(1147,1445673074652561430),(1148,1445681871819456526),(1149,1292568831210160160),(1150,238048629882912),(1151,157784281055264),(1152,91583030719768197303885838),(1154,3383599),(1155,12986944725439260139551),(1156,2892063),(1157,8892371089954314780816),(1158,1094496770007425226),(1159,1026940026280878283),(1160,1508768004556062768),(1161,3547423),(1162,309519165923712734181814820878),(1163,103366643761179),(1164,1441214007527989280),(1166,8855301932278463569979),(1167,871582329921136333856434470944),(1168,68916963040788673559994503),(1169,11142315338119512449038),(1170,12886081569),(1171,226503757791264),(1172,1094477525801844870),(1173,1134992873239355453),(1174,109962371203209),(1176,14508844018487257410519054),(1177,10551974489564368805902),(1178,102266796662930),(1179,139104596893867),(1180,19647258443765338347929626),(1181,66800826302568819349110920),(1182,1602473784304346536324238242103311),(1183,1139543212648366288),(1184,1044962122311065775),(1185,1085494518957400239),(1186,68311392862410090492641326),(1187,139104530088114),(1188,19647258394216945615552526),(1189,3121505),(1190,134156593594569),(1191,963850593868234838),(1192,3514721),(1193,2892097),(1195,24181431311148993462222862),(1196,309519165923766780676683456544),(1197,86322065752122),(1198,2580767),(1199,8670811983992216232071),(1200,1134987379708313724),(1201,136125575894832257351907518491613175422997),(1202,133605160050886),(1203,29319845722916825407553568),(1204,4169256920475211399182),(1205,126455515504774),(1206,12214599767),(1207,117660630564928),(1208,2398346963154150572046),(1209,14362787870),(1210,3547439),(1211,869290946961080477),(1213,138552827887740),(1214,1040432131183337622),(1215,139103523545288),(1216,16980418748),(1217,133606032556210),(1218,16309330098),(1219,103366643826827),(1220,9335137991415326679195),(1221,999917878961684627),(1222,133055269830720),(1223,139104530219186),(1224,1094504467595583658),(1225,19647258394225192422604814),(1226,3383631),(1228,1589814654229069838),(1229,1135035207524417638),(1230,139104530268376),(1231,2744607),(1232,702630267856855070),(1234,1044962120432017583),(1235,1040432130981970062),(1236,1134992872366907451),(1237,8486340029205837258813),(1239,1026942225639629000),(1240,2398292919958622093326),(1241,8892393620597372199057),(1242,8781492448984833335435),(1244,16175128798),(1246,16242229462),(1247,1035930179346415643),(1248,132506654843053),(1249,3481969),(1251,1071985917487980717),(1252,94905289007684416478355482),(1254,2398292928205429145614),(1255,9298244511517398925481),(1256,4612208486566060326944),(1257,1026938926702100680),(1258,1135037413930442924),(1259,12550840474),(1260,133055269535772),(1261,4685689757393953241241532473016346),(1262,15772074014),(1263,2028404384168011861222355525255174),(1264,11142315338119445266446),(1265,19647258394225192691040270),(1266,1071985919098314891),(1267,1139543212648317098),(1268,9335079444071958790344),(1269,1071985919098724522),(1270,999920077985243283),(1271,139104060407989),(1272,1071960626908471438),(1273,139102986403949),(1274,914332989407846546),(1275,15436529751),(1276,1139544860908855483),(1277,76473450479738993033724076),(1278,837768498281513018),(1279,1049438776252481590),(1280,14020088508102268911676),(1281,133605092835482),(1282,13577366650333239574576),(1283,7084252354570109820987),(1284,999917328870465671),(1285,68916963067816319242567830),(1286,1053964373361049804),(1287,7084401006900703273116),(1288,100615380688935),(1289,7084387452663326171179),(1291,131951059804241),(1292,106695673137442950270910544),(1293,6715407572583371096198),(1294,71635164107590728847581198),(1295,8486326530506415587462),(1296,7121235940555579719776),(1297,76171219038350535755956428),(1298,58337054090517623562469515),(1299,1135040162575352020),(1300,1094477526070509718),(1301,1094477526070542490),(1302,869297544030929050),(1303,8781474434036165386382),(1304,139104060407869),(1305,9335137998015148269772),(1306,119311374540934),(1308,3023201),(1309,1094496769738989718),(1310,8929070911221921120426),(1311,9335151511563212128460),(1312,1094498969164882074),(1313,16376332457),(1314,999917328870744214),(1315,8154384215269987958920),(1316,8965959893569615552647),(1317,122059885224090),(1318,10551929440923711389721),(1319,1094498968359362743),(1320,1071983718934585510),(1322,1292566082363932698),(1323,139104597278893),(1324,1441220604597633053),(1325,13356005721448725102666),(1326,7121294492848293650486),(1327,13355909257),(1329,1085494518756278448),(1330,1292586425275514912),(1331,29319698112917294823981070),(1332,8296213655892576140887563882840074),(1333,10551803340134145040406),(1334,1090000867967975594),(1335,1099011914909311159),(1336,1071985919098478731),(1337,1589814654229102662),(1338,29319698112943136233275424),(1339,102815746965565),(1340,8966117537701804040339),(1341,29319698112917294823981078),(1342,13577312604388730871887),(1345,1040428282691272873),(1346,8781492448434943303822),(1347,100065759387672),(1348,8523395679382683443335),(1350,133605831123154),(1351,132506990731472),(1352,309517654212968340240143351840),(1353,37782916796576828725092377),(1354,15772401839),(1355,10551929453568162258970),(1356,8486502191785355919560),(1357,1589788262728417302),(1358,100059182391311),(1359,999917878962176135),(1360,563003285641371677),(1361,34156139369260889183813712),(1363,9335142501614372888763),(1364,111225344855148633803726895),(1365,1026919682631098536),(1366,1071983720075288745),(1367,133605830877365),(1368,8781695141208057888968),(1369,134156593717464),(1370,139104530301148),(1371,133605831139541),(1372,1139544312227070152),(1373,133604757135541),(1374,977398781112287415),(1375,1058467972988420301),(1376,1508759207657734176),(1377,29319845686895725909377038),(1378,3579082724901046706193),(1379,29319698112943135964528654),(1380,999914579554689163),(1381,8486502191235465887944),(1382,71939498793112749145948328),(1384,118761685827734),(1385,10551893412126692425745),(1386,896316943107276935),(1387,1094507216106094805),(1388,106114483200145),(1389,864795044787617948),(1390,596756919013758955509357445152),(1391,1441249191900184608),(1392,98967590600800),(1393,1950076232918024206),(1394,1139540462862344379),(1395,130307027779789),(1396,1094496768799236243),(1397,1441220604597854240),(1398,76171219038350535755956427),(1399,238048629981216),(1401,157784281153568),(1402,1139544860908806301),(1403,76171182144862937690120394),(1404,999917878961037335),(1405,12322861933837510909966),(1406,8781442908838840983698),(1407,842273746773524627),(1408,12953419806),(1409,1080992561818869838),(1410,13577366650333239771216),(1412,122060556288027),(1413,1022605575949762050458300932138),(1416,8892402627248079421640),(1417,69823841904471627846181014),(1420,999917328870269063),(1421,29319845722916825407553565),(1422,16617053865335653605904364094353457167),(1423,10551893420373096783894),(1424,98967590600734),(1425,1441205211435073561),(1426,14020088509751939129436),(1427,1085494518957662409),(1428,1071983720075550921),(1429,86441406191725022686732313),(1430,1085498367919333552),(1431,175933739245600),(1432,8892402627796627103889),(1433,129208119345182),(1434,14965981262),(1435,76472786185261716124090536),(1436,34156139369260888915304480),(1437,869298093987963025),(1438,1139539913106366621),(1439,62871706699349633019265160),(1442,31738066224962816010682402),(1443,133605830877331),(1444,16175161566),(1445,37783211944482009621430304),(1446,16175128791),(1447,896368328807712184896575864842),(1448,851282595832750218),(1449,1094492920508293259),(1450,1058467972988231819),(1451,1058466872805515403),(1452,9335137999663073198253),(1453,76473450448206100000374941),(1454,8781695141206178586759),(1455,15772475614),(1456,1071983720075436198),(1457,626468388938756412872705859722),(1458,1139516821147566234),(1459,1094496770006950035),(1460,29319845722916825340444701),(1461,8523395679932774531207),(1462,76473450479736795956920521),(1463,29319845686869884500394006),(1464,1139543212648243401),(1466,9298244509318174605513),(1467,122060555894859),(1469,125359158263965),(1470,194068164870176),(1471,3579082725450198777888),(1473,8191327264457543311495),(1474,37782916796570231252451357),(1476,1139544862318362829),(1477,8929061901822569136274),(1478,819754099772031030),(1479,34155991763778153507848224),(1480,1040453574143320214),(1481,1139514622124294240),(1482,125358889951436),(1483,8523395679932774801543),(1484,8892402627248079446230),(1485,125358889861273),(1487,34155991763778151293124625),(1488,8892357563211104788625),(1489,1135040163179331785),(1493,2974031),(1494,11806479192865622065184),(1495,574474002033427431583712329902),(1496,76473450493246495461605581),(1497,10551785325185745502233),(1498,9335151511563211866289),(1499,133605092581515),(1500,8191327264457341853834),(1501,6936818045462168944774),(1502,100059920646177),(1503,1360181098931675150),(1504,76472122120488911333630093),(1505,1058448728716075162),(1506,153824247165813226898073070772647151149090),(1507,9298163401634934923350),(1508,14020088505352482938909),(1509,76472970675220451356410024),(1511,8855491099955487432747),(1512,123615100291544634567647238),(1513,1441220604597805088),(1514,117269494144196338226946082),(1515,1441187618846318624),(1516,122105197422654854925770786),(1517,102816485294234),(1518,133605831155925),(1519,8781690607368437637255),(1521,1058449279075868826),(1522,1094503917571219669),(1524,72846562344937014410477767),(1525,122060556288147),(1526,8781695141208057569449),(1527,15369650290),(1528,1094478076094881962),(1529,279803768576604378913216659487),(1530,100059182276633),(1531,1099011912359174291),(1532,70427603630808318149271692),(1533,1080963972637270070),(1534,73450582312183234219262006),(1535,133605830910133),(1536,9335151509913206218925),(1537,7121294495598012334134),(1538,103366643761299),(1539,708171223601909577270332014624),(1540,9335079444071958773914),(1541,8523422700980447428758),(1542,98416425255046),(1543,8966135548799832473746),(1544,8486502191235264069766),(1546,133605831139506),(1547,133605831139509),(1548,8966135551548611543186),(1549,309519165923712737481087778833),(1550,70730351792731914195099795),(1551,8781438389294415822982),(1553,1135039063399309484),(1554,8781690629910171271334),(1556,623994626362167588364247023790),(1558,1080962878159519856),(1559,1071986469458231435),(1561,599232499111764944048062873743),(1562,1071983720074961031),(1563,8523395679932774949014),(1564,72846562308900519803453616),(1565,1085498367583994022),(1566,1062978719642370187),(1567,15435980896),(1568,1139544311555645623),(1569,1085498367919390921),(1570,8781496958631842013357),(1571,131956832125040),(1572,9664061455),(1573,134156727894231),(1574,13577312602188029493265),(1575,131956831862896),(1576,279807093454708262015361998880),(1578,702630267789516861),(1579,968374537145409671),(1580,15436791838),(1581,1071952929722081323),(1583,11142698173774585741350),(1584,15436791990),(1585,8781492448984833540251),(1586,15436529742),(1589,102265051004955),(1590,1080966175620202523),(1591,12987070831177165439005),(1592,14965981214),(1593,864790096045736000),(1595,12322934001327489499150),(1596,15436791886),(1597,824256600088977543),(1600,102816283992218),(1601,8781690634858845749382),(1602,8966189605742276296870),(1603,8966189605742343676070),(1604,12550840490),(1605,130853629149353),(1606,76473487157030168680571050),(1607,71937949244090909535092874),(1609,1053964372689502346),(1610,126456723587136),(1611,1022435325195247754),(1612,1085494518353567920),(1613,8966135555398848626838),(1614,73146875099735434166681735),(1615,102265051635847),(1616,73450730043779953600913542),(1617,4612208486566060097565),(1618,106389051186294267465375761),(1619,1058473471284658342),(1620,16175194339),(1621,139104530301116),(1622,435806883542358030672054009992),(1623,73451025160138496763117707),(1624,9335151511563211866284),(1625,626471413208682846405227020459),(1626,1071983720075149417),(1627,1071983720276967638),(1628,1080992561818869790),(1629,67103352950441142543122578),(1630,8781690634856295686279),(1631,788210208870621214),(1632,6494042137350181625991),(1633,1071953480082710663),(1634,70730536080009972552138919),(1635,1139540463399272636),(1636,1085496717980590253),(1637,1058467972987986059),(1638,14295900304),(1639,12987016787981905813536),(1641,71939720181063231424790694),(1642,1071985366658310313),(1643,65289410570967669760229521),(1645,115459056443467),(1646,8633913996085943459883),(1647,15435489310),(1648,2398342459554523226126),(1649,16980345013),(1650,15435980830),(1651,1139543211641249949),(1652,999920077649698973),(1653,1139544860908757149),(1654,12214526030),(1655,13355929156955920621615),(1656,1094503917571219657),(1657,14362787918),(1658,127008761045161),(1659,15369683096),(1660,6936818041062713122950),(1661,15503966383),(1662,126456723038272),(1663,8892199938323725557814),(1664,1085498367852257450),(1665,7121262966551994310710),(1666,12987016787981637378080),(1668,119311374590104),(1669,1134986279256858705),(1670,702640713217220636),(1671,71939831077705953421156518),(1672,132507124932784),(1673,309519165923789311319203905565),(1674,4929100957977402469016370397888576),(1675,13356005721448725102634),(1676,131947905556510),(1677,71939794188743396533059756),(1678,79172421288017),(1680,86445058993886516537311264),(1681,8781442908838572515472),(1682,8892389086209204658342),(1683,12886179873),(1684,102814740168782),(1685,1134992874514653262),(1687,124806650757288),(1688,8412557571359201657000),(1689,1026919682631073959),(1692,819684821075894287),(1693,1026919682966642856),(1695,129207851728951),(1696,309519165923789313519502458912),(1697,309519165923789306371401580573),(1698,1012654900665982928595003260938),(1699,999920077112828061),(1700,102816284008587),(1701,1058467972317143179),(1702,1085463728873414798),(1705,1094478076094898346),(1706,10551803340134145040398),(1707,118211594469526),(1708,1067475172243120282),(1709,8781474434036232544391),(1710,8892353066758370107560),(1711,698140964632444958),(1712,1949911),(1713,1022419931495760042),(1715,15235211436),(1716,2398346971951317434382),(1717,10551929462364255281166),(1719,102258474082319),(1720,14966063159),(1721,98967590600782),(1722,819754099772031091),(1723,963872585039691799),(1724,8892371099298955641000),(1725,9298239962829606887517),(1726,128658296430698),(1727,8486340029207381065789),(1728,79167052046361),(1729,1035926881885814886),(1731,1094500068206264470),(1733,279803768724178316658479456278),(1734,12322780866295170981919),(1735,601707171592830304607492587702),(1736,8966176069101918019757),(1737,6442835983),(1738,11806425149670160719904),(1740,197919140020263),(1741,10551974491763392094230),(1742,292759816382890001),(1743,963869287847886903),(1744,16242098231),(1745,1876184),(1748,72542633411202530060918817),(1749,1099011913835569335),(1750,1076485117055426698),(1751,864774697848676383),(1752,8744797145060078903469),(1753,83569393803297),(1755,126456052252696),(1757,122408351372412926619615298),(1758,54408192786748712834834463),(1759,123315045737123898500644930),(1760,85772108308513),(1761,111234162421339913628229664),(1762,46849454574777929994330134),(1763,9298122867041077305433),(1765,138553901154391),(1766,1288112508703596570),(1767,138553901891708),(1768,1067478468093370536),(1769,1094496770007195795),(1772,2069018727022511956627962493747206),(1773,8486186877131357364311),(1774,1135039063197065294),(1776,114857251103395480815124540),(1778,1094503917570875561),(1779,623994626362167588914338332843),(1780,1071953480082833423),(1783,131956831314032),(1784,16175055023),(1785,133057014972528),(1786,16242229326),(1788,2535566137458255851763176300560398),(1789,1035937327380496551),(1790,111225787599529899735777297),(1791,14362239006),(1792,9297861653862831333457),(1793,8855401009271242760281),(1794,126458199769116),(1795,7895909108658951888924),(1796,64683287418149527574257753),(1797,1080992561818869856),(1798,86441406101644783734988825),(1799,1080949682677350433),(1800,1094503367211450581),(1801,589329282578656984473988858024),(1803,842273747645841542),(1804,708174245916458613843268861984),(1805,702614320642777113),(1806,11585118260681968443421),(1808,999917878961954963),(1810,105563317608481),(1811,515041091275998237371667669128),(1812,73450729886136376067539078),(1813,15827815375332908326944),(1814,8929174493463661822102),(1815,9298023790046486437952),(1816,864753257372328000),(1817,8855279413732316332144),(1818,1080966725309087856),(1819,1950120765420855328),(1820,1661890389269143584),(1821,1080925486374445071),(1822,7084207325725359611937),(1823,1139532765609566362),(1824,1035933474257379361),(1825,175934544551968),(1826,8966144558747664728211),(1827,62870636635067122243977356),(1828,8966153571994233585811),(1829,76473450479738993235148974),(1830,72846599211377172497481862),(1831,133605830647955),(1832,71032767692543465094471831),(1833,125906967076897),(1834,1094498968694874259),(1835,1053964373361049739),(1836,999920077314154635),(1837,323987697730849815110430316208361703784590),(1838,13355924648406880313391),(1839,8191327264458147504329),(1840,30908242657111673064529238687224348704),(1842,5756032712776511356943),(1843,9297807599670978142223),(1844,128655746220065),(1848,1094507216106094773),(1849,29319845682366284873023505),(1850,106114416181344),(1851,128658296979562),(1853,8892402596457726746766),(1855,65289927079803932852248712),(1856,1139543212648112304),(1857,15436529760),(1858,8892168412026620747834),(1859,109417084915129649931599914),(1860,1040455773166362759),(1861,1135039063197065312),(1862,86441110935733452277014553),(1863,708174244735713846544371671072),(1866,1080949679992610849),(1867,2973983),(1868,9335137998015148130492),(1869,1094478076094898315),(1870,9335147005211651268781),(1871,64986515114354248252702858),(1872,8781677105915471716524),(1873,10551893412126692392977),(1874,15503909039),(1878,34155069282441135797829663),(1882,827011049595584393299989028878),(1884,66496823744058005491163275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26e445882890905 0x318412f82070122 0x1f740618ae28123 0x22c42ca85770e56) (w 0x2674192897b139e 0x9e40428031146a 0x21741b4851b043e 0x379467a8a83198a)) (q (w 0x73c2b380910b8e 0x3684630803d03a2 0x24612f827d108a 0xbb45fb89870399) (w 0x14e20e6c60b0596 0xdcc4a7892902a2 0x2a140b5809906e2 0x1ddc5ef81cd0d26))) (q (q (w 0x171c12f827d052a 0x368404884ab10e6 0x5ae01d8c61108a 0x30e20e6c9c106c1) (w 0x1a4c24e8e7108fa 0x1f44531841f039a 0x22c20e8c5c71156 0x24467d81d102d6)) (q (w 0x9f401d88451b42 0x197a0b5cc6104be 0x22546c584ef09f2 0x1f743de80c3114e) (w 0x1ddc24d8ad90646 0xec144828b10e6 0x97c4228da1007a 0x7460b582070122)))) (q (q (q (w 0x229c19382ab0fb9 0x17c455984b11736 0x27046e885b3067e 0x7444588d790fa2) (w 0x368463088ab0d26 0x97c13e803b108a 0x1d6a048c16b0122 0x34fc16581d505da)) (q (w 0x36840b5809117fe 0x23e201dc8450076 0x2461448919012e 0x9820b5c44d0a29) (w 0x74612682591956 0x7f60ea86131961 0x17ea12fc2951bf9 0x17f2155c9f909ae))) (q (q (w 0x1d6a187c34109ae 0x7542de8ca905e6 0x12d437042cb8596 0xb7c4ef42f38966) (w 0x4941028017048e 0x5fc0938395003e 0x138c4fa84e6840b 0xd860c4875485bf)) (q (w 0x2eec60281530e61 0x8dc71943e983e2 0xfa60f88bbb07d2 0x11de1b783731859) (w 0x30b21f4c1e707d2 0x311a23cc1e705da 0x27c42928df3182a 0x1b24479817d010a))))) (q (q (q (q (w 0xcdc3f4818914b2 0xfa447381f3026a 0xdc43e3836710fe 0x17142c5433788f2) (w 0xcdc5158df286cf 0xcde0f98479049e 0xcdc0f987411be5 0x37ca19bc1f11c6a)) (q (w 0x95461643e98b8e 0x11e617682731916 0x8dc19b8a2907d2 0x1c0a98bba87d3) (w 0x30d44d343e987d2 0x14746f984838b8e 0xc54616822b1452 0xfa41668731058a))) (q (q (w 0x23d45694485866e 0x68c3f48135077a 0x257c23c8be30f02 0x8ac45084850b8a) (w 0x21fc18b8315185a 0xb3416287310622 0xcdc18283e9066e 0x81610283908347)) (q (w 0x1ec413d80990571 0xc2c18a8c2c866f 0xfa647b8390877b 0x1fa41a38135031e) (w 0xbfc079833f068a 0x21fc1de822b0346 0x68e18b87a70622 0x1cc21dec197117d)))) (q (q (q (w 0x22c223cc115022e 0xa2413344858c3a 0x126e1508a8284cf 0xe741cf85751119) (w 0x149e30d80048957 0x174229ec6611551 0x105459f41238246 0x5443ff8c928a7f)) (q (w 0x344417454f801a 0x14f629e8d948abb 0x255a2b1c1ab19ad 0x3e44d8456b843e) (w 0x167e0a3816e8b2f 0x1d4a09ec8f10279 0x6443d145b38536 0x1f7a2eac7e51176))) (q (q (w 0x389419ec79d067a 0x178e30e88a68bbb 0x17222f8c4b70ec1 0xa24502461384c6) (w 0x192e30e80048c93 0x46a328c5bf1875 0x22fa329cb951736 0x3c4450465f9c06)) (q (w 0x2c7c4cf8d8c81e3 0x19a662a88748cc3 0x22fa335ce531171 0xfb2337ca171a3a) (w 0x231a039c00700e6 0x1d4c29885510a4e 0xb1416783151ace 0x320c4de42c585fa)))))) (q (q (q (q (q (w 0x1c286851d0c9a 0x54c33f8c3c8a4f 0xb1417e85270462 0x33da162c64d059e) (w 0x8e41b34527862e 0x19c626785f686cf 0x8d233bc90918dd 0x1fb233cc65f087e)) (q (w 0x19fe43687cb1aaa 0x193421885df1a31 0x1f943108c708d03 0x17602e82068d0f) (w 0x1b1456b84c9064d 0x13260e781d50b7e 0x2aaa355c4430859 0x323a36cc20d13ae))) (q (q (w 0x171c6418007186a 0xf542e646e583e6 0x35c0e143d187a2 0x2b340f38cd28b9b) (w 0x1c563038bb48dfb 0xdcc2d8830f0c8d 0x2b54256430f859e 0x72c3108895022e)) (q (w 0x18b444e8e491d36 0x37c41678ca90bf2 0x274238dc64f1372 0x1c6c1a383711a56) (w 0x229418b8799034e 0xc444388897061e 0x193c65485f90bfe 0xc546b9430f859e)))) (q (q (q (w 0x37c4165830f0e37 0xd451442cb8c9e 0xbc5244037806e 0x37c127855c805f) (w 0x1b646978982861f 0x8341678a2b049e 0x15740e146d985da 0x36b4527455d9aa6)) (q (w 0x3406f80d5061e 0xc1436c874081bf 0x1524714430f859e 0xc141878e4f0a4a) (w 0x37e167800901be 0x1e6444a81311771 0x5ec05a80f50202 0x19543ed8c490312))) (q (q (w 0x99c11480510d4e 0x1b243dd88f3120a 0x9141b8825b04aa 0xd1c6978d69071e) (w 0x21c46a98c890512 0x161c44288011142 0x2bc00380150ade 0x25ac290820f1bf6)) (q (w 0xc442928549040e 0x77432782cb0652 0x4d41678305041a 0x163c2e44051861e) (w 0xc3c19c825d09c2 0x14d400581f7149e 0xc1410685f905e2 0x36442e440af859e))))) (q (q (q (q (w 0x193c0fb800b015e 0xbc429a8305041a 0xb2c37f82cf0bf2 0xc14187864f01be) (w 0x34a2028c2cf00a2 0xc14187805103e2 0x1b241fc4051859e 0x1f6c0c4817b11e6)) (q (w 0x14e409a88710f76 0x7541b982cf06e2 0x31e2057c0f30622 0xbb438d413199f6) (w 0x4c2057c051015e 0x2bc74d855d022e 0x23fc1f8413180a2 0x1e6444a8289031e))) (q (q (w 0x81c45088710fb6 0x157408781170262 0x2bc3a08e9b026a 0x14618882cb00a2) (w 0x2d82057c1d51919 0x2d8a098c5c703ea 0x18440d4418982a2 0x340c441a9875a)) (q (w 0xeb422f8c088313 0xedc5ca8b828453 0x2e402081b484b7 0x14cc6e842cb8176) (w 0x119c58985208673 0x38fc69343f1982a 0x220c0cb88c287f3 0x15262e28a7089c3)))) (q (q (q (w 0x24322aec50d1c41 0x181c2fb45878a1a 0x760d9801c8b1f 0x27b22e4c5c3190d) (w 0x61470645f98a1a 0xac62df82b0830b 0x28a32ac5bf1c99 0x171c5ef40a38012)) (q (w 0x1b662de8d008d4f 0x2fb20d4c3b50351 0xeac49046ff8b8e 0x42600681088e37) (w 0x165a38fc00d16c5 0x344409e418f831e 0x1ce0e78072827b 0x331a114c3b50451))) (q (q (w 0x383c70c45979302 0x35606a8c1c8e5f 0x11fa0cac1951ce5 0x6ac05e447f875a) (w 0x74612a81d0817b 0x169c05480650b19 0x9da054c22f0b82 0x1c6a13bc2390b8a)) (q (w 0x1434114471b875e 0x1cfe0068cae8453 0xfa3a4c5bf1851 0x23ec0be403f822a) (w 0xfca043c087050e 0x25c1034751898e 0x38426489d48ed3 0xaac1a044c98fa2))))))) (q (q (q (q (q (q (w 0xdbc69742ab86d6 0x108c655434186e6 0x15941a083b70c8a 0x5fa3bbc6070ace) (w 0xd0432246b18d62 0x1ea613e8de88f07 0x2f2a3e4c5ef094d 0x1fb23e5c36b1302)) (q (w 0x16545c247eb9cce 0x1ed23ffc43f0fe3 0x13bc27c84e912b6 0x20a63a585fa9033) (w 0x20be08b81150395 0x1e722a0c6090a81 0x5ca41ccdc11c36 0x85c541474f8e9e))) (q (q (w 0xc8471246ff8dfe 0x2114190833c908b 0x11ac16985fc867b 0x2116482892288d7) (w 0x8b639a822d04f5 0x8b210ec64d0439 0x3404e422d8c9a 0x1c7446e48538012)) (q (w 0x21ae04081a48e3b 0x11ec55a825d0ea5 0x24445f4881931e 0x24c2448c7df112e) (w 0x2192451cc4911da 0x21aa457c83d0c46 0x21ae0c18ad912ee 0x22ce23d825d1569)))) (q (q (q (w 0x23062ba8bab0855 0x7a2467c34d06ad 0x39fa0f4c29f0c9a 0x38ec3f448d18982) (w 0x3604751877891b7 0x233e467887491c3 0x21b206ec10d01b9 0x23964d487b506ba)) (q (w 0x16ca474c60f19d5 0x10fc6ee45b38542 0x2a42475c5d30b9e 0xce42c848f5869a) (w 0x16a45ca48f78b12 0x11f4033846f14da 0x19e20184e309d2 0x16a43238b5114d9))) (q (q (w 0x19e280806707fa 0xea237c1b51959 0x144200dc01b0622 0xe1223ec5131b52) (w 0x2942fb48f98a0a 0x23ee718887e814b 0x32aa481c40316a5 0x21a2484c5ab138e)) (q (w 0x1c4c47b490d887e 0x2abc01c491b8a3e 0x71c2fe49218c16 0x12a42738c0d01a2) (w 0x161c2338a9f0806 0x248447b492f8a1a 0x36406b894692ab 0x1c443698d9492af))))) (q (q (q (q (w 0xcde11d833692d7 0x144c28b84391b7d 0x25e61fe8b9492ef 0xaec60a8521125e) (w 0x161c2738135065e 0x260e233850d118e 0x34c0e28b9507e5 0x280c6c38a4b0806)) (q (w 0x148415d832f026a 0x18e42ff85f70bf6 0x1434233898309de 0x260e3ac86bd118e) (w 0x261e54f8d5f0951 0x90674d82411aa5 0x167a4cbcdc10fbd 0x84c008459f81ce))) (q (q (w 0x268e3038a42933f 0x26a63dd834b10e1 0x17424d6c9a30915 0xd2c57945d18512) (w 0x242868ca0936f 0x27162f28ba29377 0x271e3e8841f01c1 0x25440b5815b0155)) (q (w 0x122a0adc44d0ce6 0x11ec4d18da305da 0xb44068897c82d7 0x19ce28f8e4e889b) (w 0xe12158c2b11ab9 0xe34459847b1882 0x268e2e18c84871b 0x272e28684671631)))) (q (q (q (w 0xbca4eac9291785 0x22cc0b549df94d2 0x1f441058d7882d7 0xd945f8420b8ca2) (w 0xd94190875286cb 0x1642155c6070556 0xeda2c8c589143a 0x21c24f6cbe519e2)) (q (w 0x86c69849f58112 0x1fa250ac531060a 0x2464e43bd877a 0xe4413e8162943b) (w 0xa245c74163872a 0x24644a98d04946f 0x174c6cc826a92a7 0x1f245934a498516))) (q (q (w 0x143451183b707c2 0x26741db86a90b7e 0x271c5ca8ad71566 0x1aa62af85bf1a22) (w 0x1f266998d2f0ca1 0xbd43128d610075 0x62c3f24a238b7e 0x9644cf4a538c46)) (q (w 0x240c62185e10e1e 0xfcc6c785211952 0x15a4261863105e2 0x119c463850d16f6) (w 0x188c52988ba933f 0xeb45b6850a94a7 0x363c2908a990756 0x29864cf84670a1a)))))) (q (q (q (q (q (w 0x260e6bf89830e11 0x150c45d88dd0a26 0x1f0c5298a610962 0x188c4638329133e) (w 0x189401d84ef1446 0x267e30f800505ea 0x267c47883ef1531 0x189401d850d08ce)) (q (w 0x188c463861f000a 0x12a24cfc2f51446 0x143423086091052 0x17f406989ba94a7) (w 0x2afc2904a61981e 0x187c002850d14c2 0xec4638b950652 0x288c17a899f0c4a))) (q (q (w 0x24bc2904a638c46 0xec2338a6314c2 0xca430f80050c4a 0x267e4cf8a2305ea) (w 0xeb425f84611531 0x397c54c44bf8a1a 0x140c4c185109447 0xff446e858709de)) (q (w 0x231c2588b950a86 0x313c311889d087e 0x119c5308521133e 0xec30f80050652) (w 0x29ca288c2f50c4a 0x17545018ccf07ea 0x240c387810d0292 0x13bc1d5899d0a16)))) (q (q (q (w 0x24bc54c857f0772 0x144451d896507e6 0x2274530843f0a42 0x267c62783290a1a) (w 0xbd4312803b08ce 0x188c45d861f000a 0xbd4312803b097e 0x1ff2288c61f000a)) (q (w 0x1b7c36387390af2 0xb7a2eac9610e62 0x129a36fc4670a1a 0x14345ca83b70a82) (w 0x1ce66ed88ba8a83 0x3132094c5c70251 0x284413646ed8dda 0x1a4435e86ad0666))) (q (q (w 0x4f24b0c17d0d1a 0x13bc561413d84fa 0x260e27684e707ea 0xfd438381e309c5) (w 0x4d40be881711e6 0x3a0474c41e39306 0xa42af83d69307 0x2846172897c87af)) (q (w 0x379a036c06d02b1 0x9546b14a618abe 0xa6c6448c7294c7 0x7cc13983110936) (w 0x298c19f449b8b8e 0x298e2e381f304e6 0x4fc21585591221 0xfd43b880310886))))) (q (q (q (q (w 0x95434d82990d42 0x21443c82131a62 0xb3c139827d0e5a 0x21fc0f985c710e2) (w 0x126e18882390936 0x3446ad89e50ff9 0x126c4be8bc314c6 0x126e2e383110472)) (q (w 0x26946f884a501dd 0xae463985d70612 0x25f4188858d0d36 0x171c64581f304e6) (w 0x1ff44d380650132 0xa6404e44a58622 0x12941ba800d0baf 0x7cc4d382731916))) (q (q (w 0x320a252c3110b8e 0x3a7c11785c71ace 0x1296252823b03e6 0xd462b89a31319) (w 0x7cc188897d094a 0x1a86188898c894b 0x9cc65e821b1a29 0x86e2e381f30622)) (q (w 0x34ec63982591321 0x147c163821b042e 0x7cc18888790b92 0x35c6054217894a) (w 0x1a843a58e2d1716 0x21e424d84a5042e 0x85e188882503e6 0x171c0f9855d1905)))) (q (q (q (w 0x72c3178311104a 0x25040318c350486 0x20942e382170a3a 0xc2c69d40638622) (w 0x21e4556806304f2 0x85c28e85c703e6 0x330a031c311104a 0x34c450a8cf903da)) (q (w 0x18c11583350676 0x25042e381f310f2 0xc4441282170a3a 0x1ec474f8c8280c7) (w 0x7cc43c830b1a76 0x2ab4094897d006a 0x171c10b851d00c6 0x320a01ac311104a))) (q (q (w 0x18e2e381f3022a 0x1dc40f6c6ed0d55 0x1ff404c821b90e2 0x14dc17a894500c6) (w 0x4a41dc89410ab2 0x21410b851d0906 0xd4139827d134e 0xc4441285c703e6)) (q (w 0xa6410d887e80c7 0x25f41728c730b66 0x1bfc042827d00c6 0xee401a89a704e6) (w 0x14744a081290ab2 0x20942e381f310f2 0x242a01ac311042e 0x1f24014829b14a2)))))))) (q (q (q (q (q (q (q (w 0x7cc43c830b062a 0x18e18888250b8e 0x86e68b87231609 0x93c10d8cab1105) (w 0x269468786fd0ab2 0x32f4018802f0a36 0x9cc3d8821f0ffa 0x20942e381f310f2)) (q (w 0x21fc01a821710fa 0x24946b5421b8622 0xee4489896510e6 0x18bc62681ed0e7a) (w 0x1dc443f87d70ab2 0x281438a888283db 0xee435589950e66 0xae412a81ed134a))) (q (q (w 0x85c43e827d0426 0x21fc2218825006a 0xc443b8887100c6 0x754017824283db) (w 0x9cc3d8821b0ffa 0x214c10b85c703da 0x110c41281f3006a 0x1dc4438806310fe)) (q (w 0x84c15c40638622 0x18c13c89a7049a 0xc4441285c703e6 0x7b4150837483db) (w 0x18c13c89a7049a 0xc4441285c703e6 0xc444fa87d680c7 0x18e18880630ee2)))) (q (q (q (w 0x209414c829f06e9 0x6620f6c0630622 0x244c0bf818302de 0x220c2ca85770e56) (w 0x9443e88cab10fe 0xc2c6b38339049e 0x1f5c042821f10fa 0x42c0798217089a)) (q (w 0x320c28d897d0196 0xd43fe82d11d3e 0x7cc13c82730f62 0x18c0f686a70b8e) (w 0xd618a8311104a 0x1ff2031c5c303c1 0x32e1888117022a 0x87c27481210685))) (q (q (w 0x165452d857707ea 0x22475a8ea28243 0x7864d180048333 0x7b65ca8a53076d) (w 0x95a10bcdb30f39 0x86e28184ff172a 0x1e52121cc150009 0xe62128c2170636)) (q (w 0x9440c183211b7a 0x1e7410b87950f12 0xddc190878c84a3 0x85c3ca825106f6) (w 0x1e32128c79d1b82 0xa861908ad90636 0xdac4c084211d41 0xcd669c876c8573))))) (q (q (q (q (w 0xdd62e3831118c1 0xdde26b85f313f1 0x32ca15cc3750571 0xa5c3e583650c1e) (w 0xdac15c82a5053a 0xa5e188803b0c96 0xa76188864b0075 0xe6215cc607126d)) (q (w 0x7461b5831103a2 0x1eb407182091689 0x4940938a7d0f9a 0x19f44e18a4d1d1e) (w 0x33cc388870b1226 0x18c42588513150e 0x13f44bf8777079e 0x164c27782451302))) (q (q (w 0xa5c10385371956 0xdf429081690186 0x11ec1bb858f0c0e 0x60c51681350366) (w 0xc8c15c833f03a2 0xc4401d836b053a 0x38e188803b12da 0x32c42c085850555)) (q (w 0x260418886071956 0x5a60d980e306d6 0x38c18d83210f95 0x7466c6888481c7) (w 0x12064c5350191 0xdac3ad42098bfa 0xd3c15f832e852f 0x162c1fa856a853b)))) (q (q (q (w 0x251c00242ab8b12 0xafe2868b488573 0x21ea1a7c9bb0009 0x25bc3108053006a) (w 0xdd6286836590e6 0x9646228081064d 0x193469783410c86 0x1e520b4c50d02d2)) (q (w 0x6445804217842e 0x37040d2886b0542 0x2ef2150c5dd04b3 0xc8c1b2803d0c4a) (w 0xa8418b850d0542 0xd9632684c48543 0x2c443e885a70a39 0xdee14d8d2486ef))) (q (q (w 0xdf622086b71d45 0xcca1ccc18b0fe1 0x119c00242f785ee 0xb1e16380048887) (w 0x12226c60b0009 0x17ec00244678bee 0x126e28f80048907 0x1472252c9290009)) (q (w 0x17d400244c58bca 0x147e2f780048a3b 0x1216bc5e505ad 0x1184002456b8c0e) (w 0x1196232800488c3 0x12236c46d0009 0x182400242cf859e 0xb4e16980048aef)))))) (q (q (q (q (q (w 0x2632168c2d10009 0x280c00245818bca 0x148e2f285228b0b 0x122c4c5e5144d) (w 0x290400245b3949e 0x17ce55a80048bdf 0x122faca290009 0x204400245f79576)) (q (w 0x17f630680048bf7 0x12303cab70009 0x150c002460992ca 0x182e2f28aa68a87) (w 0x12306c6970009 0x2ba4002460f94f2 0x1a5e5ee80048c97 0x12350cb670009))) (q (q (w 0x305c00246ab9832 0x1bb62f28b8a8d6f 0x1237ecc410009 0x2ffc00240398072) (w 0x1c562f28c328dff 0x12391cbfd0009 0x263c002472d9936 0xfce1f980048eef)) (q (w 0x123e5cc4b0009 0x354c002481194de 0x21e66558004904b 0x12240c5e50901) (w 0x1274002490b9b56 0x24466078004893b 0x12494cbb70009 0x364400249379572)))) (q (q (q (w 0xf961f28004928b 0x121f7c3ef0009 0x179453649479b0e 0x11ee23d800492cb) (w 0x124c6caaf0009 0x374c002435386a6 0x26466f28004931f 0x26f2081c1030009)) (q (w 0x17944ec49a38bca 0x1df63be80049377 0x124dec5e51be9 0x395400249d99c52) (w 0x27e65a3800493eb 0x12501c5e51c59 0x3914002473f8e7e 0x16b62f285ac942b))) (q (q (w 0x12513ce4f0009 0x161c0024a299c22 0x28b674d80048b0f 0x12520ce9d0009) (w 0x179409f425784ae 0x28ae5158004827f 0x28f2130c5e504c1 0x163c0024a3d8bca)) (q (w 0x26764ce80048b1f 0x122e4c5c90009 0x14400247418e82 0x1326264800480a3) (w 0x12338c6710009 0xfc4002430f861e 0x1d463a8800487e3 0x1206fc0df0009))))) (q (q (q (q (w 0x2614002402f805e 0xde01b8004930b 0x12057c5e5015d 0x22cc0024a4f951a) (w 0x255e4ab80049167 0x12484c9090009 0x26b4002448b8916 0x24be4978004935b)) (q (w 0x1248dc91b0009 0x248400248e991d2 0x220644080049243 0x12120c2410009) (w 0x11ac00249039206 0x296052800488d7 0x12033c5e500cd 0x1b7c002495592aa))) (q (q (w 0x19ce33980048dbf 0x124f6c9ed0009 0x179450e45418a82 0x20a64148004943b) (w 0x120b5c16b0009 0x11d400249d593aa 0x28ee51d800488eb 0x12354c6a90009)) (q (w 0x12fc002438d871a 0x272e4e58004897f 0x12031c0630009 0x86c00241ed83da) (w 0x160b480048437 0x21a20b4c5e506ed 0x110c6494377923a 0xa7c14c800e8bcb)))) (q (q (q (w 0x19142d78616923b 0x2f1230bc1d90c8e 0x10fc53a4a518892 0x345c10f826094a7) (w 0x2c941a382618bce 0x21445af884f1402 0x2154286884d151e 0x212c5ca842311e2)) (q (w 0x1c243ac87070ebe 0x131c3c8819b0a26 0x211c25884ef0f66 0x108e4258b950a02) (w 0x21745c6822b015d 0x171c2f6864f0942 0x1a9c2fc87f4815f 0x9f414a876d136a))) (q (q (w 0x171c05788551076 0x108c3d984b1109a 0x2b7442640af908e 0x2142250c35d09f2) (w 0x2e32057c0af089e 0x171c190831b0842 0x2be057883f109a 0x2b94227c5b50eb5)) (q (w 0x113c323475b86d6 0x182c2f685f905ae 0x113e286884b172a 0x18f4428807f1085) (w 0x7bc09f407f8b5e 0x1904314884d0792 0x113c1b98b8d00fe 0xb5c3fa875b107e))))))) (q (q (q (q (q (q (w 0x14342fc8e590c16 0x17b442382070962 0x214203fc84b172a 0x108c03f41ef938e) (w 0x1e44423819b015e 0x2c9203fc7b3098e 0x14345af884f04c2 0xc6c67f4261909a)) (q (w 0x214425089c7107e 0x2154426884b172a 0x1e44423819b00fe 0x300a16bc7b3098e) (w 0x284130883f0642 0x1b4c3af875905ae 0x31bc38887070e12 0x66c03f885509f2))) (q (q (w 0x12c42638791108e 0x1fe05782070f66 0x13142d7820b1099 0x341442140a190aa) (w 0x21446ca86d112a2 0xd2c25881a10142 0x81c03f883d0f66 0xff44b240a1908e)) (q (w 0x27bc3238385049e 0x7ba057c5a90716 0x2c6c426827d0512 0x28442380af09de) (w 0x1ecc1a584b1040e 0x28642a807f107a 0x2be2868cfb1099 0x212c5ca40a18142)))) (q (q (q (w 0x1ecc2588aa083df 0x28642381ef0142 0x2c2c677834713e5 0x356432342618ebe) (w 0xcb41998347026a 0x1c1c33282610bd6 0x33744218d050e22 0x212c4bf8cfb040e)) (q (w 0x213c426883d0962 0xd5468942618a1a 0x20f4258826110aa 0x1ecc423819b00fe) (w 0x213c261884b172a 0x271c152874884c3 0x98442842a58366 0x212c5ca84c5054a))) (q (q (w 0x28642680a1107e 0x1fc752850d00cd 0x284426884b172a 0x17a470e87d280cf) (w 0x13e43888b4b0cca 0x19c42a835518de 0x20f43d984b10336 0x1e42033c84700fe)) (q (w 0xea033c067098e 0x19e033807f8c3a 0x2cac050c4b714c9 0x24bc51984548337) (w 0xfbc2218415141a 0x2fd43c842618b0e 0xb5e12a8386854b 0xe165de8323107d))))) (q (q (q (q (w 0xa921c3c2bb0905 0x81441f42a5870a 0xa94575883e870b 0x9f42c988f48847) (w 0x23cc4ca8198889f 0x12863ac86368333 0x15ac3e5460b8d96 0x189401d861f0c53)) (q (w 0x57443c463d85ea 0x5762d881d71166 0x18f630f863d1952 0x129a229c4531365) (w 0x15a4229475b8a1a 0x23d42838ce691eb 0x3a4d9c5b103ae 0x202a18cc319063e))) (q (q (w 0x15944ce431f8222 0x27be1f18c24936b 0x90c51380d3128d 0x292c0f740d38d56) (w 0x2e20f7c50d0886 0x1104428876d1742 0x1452355c84b087e 0x211c15286ab14e6)) (q (w 0xf9c421806500be 0xfcc30487f50772 0x13bc1fa83ef03de 0x139c2c28a4b076e) (w 0x1adc221850d0bde 0x1484069824305a6 0x2a6c63741ef9096 0x4d43e9862910aa)))) (q (q (q (w 0xa9467484e70f66 0x110c28684af01e6 0x34c30488470962 0x352c0f746299096) (w 0x2e541f982570fea 0xb4c221850d1496 0x7be42580d30486 0x2dc05c8d030369)) (q (w 0x214257802b066a 0xa940bd817d01e6 0x144c38388f30fa6 0x10941f987510962) (w 0x54c2858723083a 0xa940f78135029e 0x34c35b84430a1a 0x27ce2fd84ef1096))) (q (q (w 0x1c4450589131b99 0x211c4f985130a02 0x1c8c3e983f30962 0x110c28682a502a6) (w 0x27ce277884b01a6 0x27ca0f7c5fb03dd 0x29d20f7c1ef026a 0x210c423841b0d56)) (q (w 0x12c434b890f076e 0x272c1f983c50056 0xfd40a983b90e46 0x7bc2c384e70c52) (w 0xa9412186b701a6 0x7be221850d1096 0x14821e2c49b1419 0x212c25783c912f2)))))) (q (q (q (q (q (w 0x161c0f784430a1a 0x212c4bc45fb87e6 0x2142314c3f30b0e 0x2b9c4218a8f1a0a) (w 0x10c43148521078a 0x23cc423870714f6 0x17ec07987d302f6 0x7bc15283f30962)) (q (w 0x143422184e7026a 0x2a7439a8820878b 0xfc440d8547010a 0xedc1fe8843079a) (w 0x120c1dc83e3090e 0x35c3e984af1476 0xf143fa898f01a2 0x139c1fa813500d2))) (q (q (w 0x143442582a50b0e 0xe1a1e2c1ef0886 0xd545a5832f0bfe 0xe1e42a82a5107a) (w 0xcd4410895f0a41 0xee403b8a9d0792 0x1c343e98843054a 0x71c3e98a0916de)) (q (w 0x4d41c3864b02a6 0x25fc4d787b30b0a 0x7bc221850d16f6 0x1c44332843f09de) (w 0x212c1e288471a0a 0x130c15284b11086 0xe1c3d943e390a2 0x3cc50585030a02)))) (q (q (q (w 0x143409a87d302f6 0x1c4433289130886 0xa9442588470a26 0xe1e1e284ef0962) (w 0x1414598842310a9 0x29ac56287b30eda 0xfd43e984ef054a 0xf944a3858501e6)) (q (w 0x1b4c478883d070e 0x211c28987111226 0x13bc25882a51096 0xf8c6548843078a) (w 0x2cc41c2438783de 0x2b140bf804f0eda 0x1304079879102f6 0x136420b83e5128e))) (q (q (w 0x21043f9884907ea 0x19f448986d311e2 0x212c42385130e22 0xf1427784b1054a) (w 0x7bc65487d31086 0x39ec410438587c6 0x272c504876d153a 0x4d40e3819502fa)) (q (w 0xe142c2864b1592 0xf8c65483870fa6 0x7bc221850d1086 0x211c28987111226) (w 0xf1427784b1054a 0x24fc48f8846870b 0x1d643838bc910aa 0x29ac2c9868d11e6))))) (q (q (q (q (w 0x20f43e987b30b1a 0x1fd46a589031252 0x13bc15284d901a2 0x28ec07983f3078a) (w 0x126c511857f1086 0x110c286838503de 0x23432d8158870f 0x10bc28984330126)) (q (w 0x23cc37887070852 0x12e412543e38d22 0x1d5c28a8513199e 0x310c428424b8e0e) (w 0x2154125899511de 0x20f453587b30a0a 0xf8c58f882113aa 0xa9442087f31092))) (q (q (w 0x3cc1dc83c509de 0xf3c4218a230ade 0xfd4304849b079a 0x4343c880c10b06) (w 0x17fc0f781c70fa6 0x16142018c0d0906 0xfcc2868a3b070e 0x18e2125c443070a)) (q (w 0x92c42343878eb2 0x244c53587d28497 0x13bc15286390eba 0xd542868a3b01e6) (w 0x25fc42a8b7b0f66 0x18240f785210786 0xf361e2884b070a 0x120c15d80190fa5)))) (q (q (q (w 0x212441e83cd0bfe 0x1ecc22188410fe6 0x25fc42a884716f6 0x18240f785210786) (w 0x92c1e2884b070a 0x198413d8820879b 0x2b2449483f500ca 0xf3408487d30fea)) (q (w 0xa9412585210a96 0xee41f981ef0886 0xe1451d80f30c12 0x211a125c8430a1a) (w 0x214441087d31b16 0x210c1258ca90a4a 0x13bc1c28a3b01e6 0xa9428681ef078a))) (q (q (w 0x15ac5b8894c83df 0x1d22125c5a3126e 0xe1626288510c66 0x212c30e8b950075) (w 0x2cf42e1823e878b 0x14241fe85a91996 0x2a7409a8a66847f 0x212c15288330fa6)) (q (w 0x34144b5883e879b 0x191c428834706fe 0xa9420a8419151e 0x16bc105437f8a12) (w 0xdfc1e6843f10a2 0x2134421823f098a 0xeac42380670962 0x143442a8821078a))))))))) (q (q (q (q (q (q (q (q (w 0x18b457a420b80fe 0x215403385090416 0x9d4216420b878a 0x1c1c0458975132a) (w 0x114428b876d0e22 0x210c13e8a8f0862 0xe142df89c70b4a 0xa94258885113fe)) (q (w 0x82c41083c5108e 0x9aa11fc84d0c36 0x15642aa81dd153a 0x170c410827d171e) (w 0x34143888975087e 0x297459d4275854a 0xa2441f837f8642 0x2a742aa81dd04d6))) (q (q (w 0x25d42e1882104ea 0x9d61528d050e22 0x9d41dc8a9d0859 0x208403384590c5e) (w 0x265421f85cb109a 0x8fc4238d050e0e 0x155213ac4b1054a 0x85610a80b7125a)) (q (w 0x1554137892d017d 0x85404280770772 0x6bc71b883e842b 0xeac03d862f042a) (w 0x12c41528d050e22 0x1bc3368a48835f 0x2bec1ef859d009a 0x20c404580ab015a)))) (q (q (q (w 0x6bc3b68b9f0516 0x19d44ca89c304ea 0x1c44383870b12ea 0xa94258843f1a0a) (w 0x101c423806702ae 0x131c1058821078a 0x170c11f861d0076 0xdfc3b6404d909a)) (q (w 0x192413e828b107e 0x1c2c42789c3140a 0x210c21f8d05009a 0x19c15284b1047e) (w 0x1361058821108e 0xec41d580af0999 0x1fa026c04d078a 0x1fa026c04d098e))) (q (q (w 0x5343fa40678a1a 0xa9c070406f8292 0x342c0cf85148117 0x1312055c8c30f0a) (w 0x84c4548a830472 0x2be2978cb6815b 0xd20abc9c7076d 0x17c43bc405380a6)) (q (w 0x8e426283ca835f 0x82e326827304f2 0x85621880e10cdd 0x32640708ccd02ad) (w 0xa418587c882af 0x384a11cc4310cf2 0x2bc18a830b1ace 0x2c445cc89c4815f))))) (q (q (q (q (w 0xeb42b28588847f 0x2394503888284df 0x9d64a088c684e7 0x170c15580970fc5) (w 0x14cc2978367040e 0x1f2c6cf884a8517 0x74c29781d91022 0x360a155c1d70a6a)) (q (w 0x74c15585bf0c36 0x149a1b3c1d903ae 0xd9e1b3864f0a1a 0x212a1bfc2a708ad) (w 0xaae15583670c3e 0x2fba1b3c66b1759 0xaf60ec8985057a 0x17042ec837f1a21))) (q (q (w 0x14cc29883b3075e 0x25441fb87a086ff 0x187c1e286d1062e 0xecc2c484b1071e) (w 0xd3445c8531076a 0x75c0e9881f18e6 0x1b241b3438583b2 0x261415d82fb0d76)) (q (w 0x7640e98c73069a 0x23241c2820703ae 0x3444218827d1a36 0x14cc298852f0bb2) (w 0x74c40f82ab10c6 0xd9e1bf81d903ae 0xc5c3648b230f41 0xaf415d82fb0d76)))) (q (q (q (w 0x31cc1a688b9130a 0x218c0eb81d903a6 0x16fc4648d830c36 0xdfc10383670b7a) (w 0x7640e9881f0556 0x23e435a436783ae 0xdfe0eb81d91302 0x218a1b3c32906ce)) (q (w 0x2872155c3670556 0x13bc6674367822e 0x186c13a884a870b 0x1f2c29342758c3e) (w 0xebe29a852f057a 0x226c36881a71c55 0xc5c258838f0f42 0xebc30f884b0b12))) (q (q (w 0x14c41da82070512 0xd3415588cd1172 0x74c639837f103e 0xdfe43181d703b2) (w 0x9d6298852f04e9 0x18841c7c7cb1155 0x9d415e89411b06 0x74c29781d906fe)) (q (w 0xaf629881d70a6a 0x19241a3898111a9 0x1c2c36989c31b2a 0x368c2588d050e22) (w 0x10fc14588c90cd6 0x204430d88c71136 0xaf445c85350a5e 0x7640e98c730512)))))) (q (q (q (q (q (w 0x74e15588cd03ae 0x187c0ebc625071d 0x81c0e9884b03b3 0x212a0e9c5350a5e) (w 0x74c13a881103ae 0x74e15e85350a5e 0x212c29a852f03b1 0x202a0e9c1d30622)) (q (w 0x1a40b841d79c7a 0x6ac75c406980be 0x9cc472885683b3 0x60c0348d2684e7) (w 0x9d628888ae80d3 0x21fc42b87f11105 0xa2e3db887510fa 0xaae28b86f90931))) (q (q (w 0x4640d68a250631 0x4ac0e98311000e 0x53418880070232 0x74c5ca8cba8257) (w 0xaf60e983b6835b 0x25fa18cc1d30981 0x74c4e9437f83a6 0xebe0e985b8871f)) (q (w 0x3a008c1d30021 0x74c005400f83a6 0xece0e9882c8017 0x208a1dac1d31729) (w 0x74c2a143b783a6 0xf2e0e9860c878b 0x2e6a1e6c1d316f5 0x74c28343df83a6)))) (q (q (q (w 0xfde0e9875287c7 0x302a20cc1d313d1 0x74c698442383a6 0x11460e98a0a8853) (w 0x251a22bc1d3126d 0x74c555445983a6 0x13060e98832890f 0x2852266c1d30c31)) (q (w 0x74c5d044d983a6 0x95e0e982568a0f 0x1afa0b3c1d302cd 0x74c02c450983a6) (w 0xcae0e9832a80b3 0xc1a100c1d30401 0x74c69d430783a6 0x7fe0e981fe8a23))) (q (q (w 0x194a293c1d31a65 0x74c12d452f83a6 0x122e0e9848a84b7 0x2202298c1d31359) (w 0x74c5ad453383a6 0x150e0e989ec8a6b 0x15022a5c1d31305 0x74c3e4454183a6)) (q (w 0x7b60e981ec8aff 0x247210dc1d30435 0x74c130458d83a6 0x16760e988d084c3) (w 0x92a069c1d301a5 0x74c0ab424b83a6 0x74e0e9823882af 0xea11cc50d07e1))))) (q (q (q (q (w 0xa6430a43f18c4a 0x16a6221803a8b47 0x7422d7c5210485 0xe741cd86af0de6) (w 0xdcc18a83f683a3 0x21041a1834517b6 0x29dc4a445b985f2 0x16e65b2886f0b72)) (q (w 0x16e409a86671109 0x87c491885904d6 0xa134c1d104d2 0x5fc2e782f90a76) (w 0x1cac3af89130e66 0x9a4449859514b6 0xe7c1ce81d104d6 0x7461d283a10746))) (q (q (w 0x1d243e8831b0561 0xac6312888684d3 0xe864dc82f98a1a 0x22221d1cd8d0fb1) (w 0x188c44543a5832e 0x22121d0c3a10a77 0xe943ec45b98746 0x3ab444243a590de)) (q (w 0xe8444783a50fb2 0xe8a1d2c82710de 0x95a1d1c39d0736 0x19042fe8501078a) (w 0x1bbc39285750b26 0xe7c1ce856b0746 0x170c29d43a3910a 0x1bbc3928a5b111a)))) (q (q (q (w 0xe84447839f073a 0xe861ce839b0b72 0x222c2e183a31119 0x224c07186230c3e) (w 0xbe432743a18742 0x209c1d283a105f3 0x126c72e888c8743 0x3634377872501a6)) (q (w 0x21641cf839d0736 0xe8413a861f0fb2 0x221415882f5104e 0x10fc0d08ac08563) (w 0x141444487b911de 0x6861ce839b09de 0x188c44585c705f1 0x13f41db42b18562))) (q (q (w 0x164c0d085f285f3 0xe7c52d85751126 0xac4420831110de 0x222447786ef0e4a) (w 0x293a1d0c39b073a 0x2d8415e83a388ca 0xff420186c703ee 0x27e418a898d11ee)) (q (w 0xe8444685c30936 0x221c310888b110a 0xe8644782b11082 0xc54363840311ed) (w 0x2a242e1849b13f2 0x210422185f70a1a 0x366c3dc43a58562 0x11d448187d910b2))))))) (q (q (q (q (q (q (w 0x222460886c701e6 0x210405184430a1a 0x69c52944758562 0xfcc3a884b10f2e) (w 0xc44437839d0736 0xe8444482b11082 0x163c44941a7911e 0x11d4446852114b6)) (q (w 0x244c1d08443073e 0x23bc37787250dea 0xe6c447839d1112 0x6840b541a7834e) (w 0x223452d8893078a 0x21bc1cf81a7074a 0xe8415888410622 0x222447786ef0e4a))) (q (q (w 0x22141cd888f073a 0x69e6a688268343 0x6543b9881b012e 0xe741cd813500c2) (w 0x21bc3ec81970342 0x222415888410622 0x1dcc33081a6832b 0x1614079806506fa)) (q (w 0x1f640cb819508b2 0xc44437839d0736 0x68444482b11082 0xb7a0cac8851252) (w 0x13bc72b8ccb16ae 0x110c286800d032a 0x24bc1fe83b4832b 0x141c05c41a78b0e)))) (q (q (q (w 0xac20a841b0ee6 0x101412186b70e8e 0x148425884af110a 0x272c54483f3022e) (w 0x65444482b11082 0x4d42c381a10fb2 0x69c286844309ce 0x2b9c20a8be886fb)) (q (w 0x28c32a8405095e 0x1b1c168811513f2 0x21042c381a706fa 0x110c28681a10562) (w 0x4f45b441a7832a 0x195425888590f72 0x45426c81510292 0x21bc00482d10c1e))) (q (q (w 0x222415888410622 0x4f6277850d0342 0x17d4228850302a9 0x1b1c504811708b2) (w 0x110c28682b11082 0x69c09e81a7032a 0x18844dc888a827b 0x6560d0813d110e)) (q (w 0x19820d3c5a707b5 0x209c040879701f6 0xdf6442839d0736 0x250a1d0c6211115) (w 0x6541be83a10936 0x2104188886f032e 0x1f640d088890562 0xd921d0c13d110e))))) (q (q (q (q (w 0x2bc0ae829b14c2 0xdf41d086211116 0x4f444381950c9a 0x21bc3ec81970342) (w 0x222415888410622 0x6561a58410827b 0x68609e861b1115 0x221c14482bf111d)) (q (w 0x363430e86f511fa 0x65c09e839d0736 0x2224188886f0fb2 0xafe44282b11082) (w 0x1f640cb828903a1 0xac4420831110de 0x1c643e841d19112 0x12ac328859303ba))) (q (q (w 0x7444ba8725111e 0x363404b86f50dde 0xafc44684c5110a 0x1f6409e839d0736) (w 0x316c2e941d18342 0x265439287330af6 0x2214477843f0dde 0xe741cd8651111e)) (q (w 0x171c0f98889073e 0x15bc26289410ab2 0x209c1588841027a 0x5fa09ec1a103a2) (w 0x1b4c48983950f52 0x223c73d8772857f 0x10bc4778089010a 0xe741cd86f5110a)))) (q (q (q (w 0x21040f987d91112 0x74441385c70562 0x2cbc13c437d8342 0x21bc3ec8197010a) (w 0x7cc2e3837d0da6 0x22240e888270342 0xe6e15888410622 0xe541fb827d09ed)) (q (w 0x3cc4be82e5062a 0x1f640cb839b02fe 0x7cc444831110de 0x209c2e382b11082) (w 0x4f444681a103a2 0x4f61be89130da6 0xc5c2ee80b10f39 0x2832058c7df0716))) (q (q (w 0x2a843d941a18a16 0x746312897b108e 0x20f43d9849514d5 0x23cc312897303a2) (w 0xdd469383910d92 0x21420e8c01b04e6 0x29ec218843f0052 0x2e340618791096e)) (q (w 0xc6c19083230276 0x20f442387b31086 0x6c31289f712e6 0x3512158cd610622) (w 0x177a07ac13d01ea 0x15c6ec437d8a12 0x299c063802107aa 0x25c5f9808f00ee)))))) (q (q (q (q (q (w 0xada010c13d087e 0x2a012c02504aa 0xa646604057862a 0xe2e47f817c856f) (w 0xe6e2748beb02a9 0x200c3828c1f0ed1 0x6d4041439d810a 0x3a623180e88107)) (q (w 0x17221cfca5502f5 0x126c38943a18ace 0xf564a58634874b 0x143415e8543186d) (w 0xf2422184ae87b7 0x12a2217c50d0823 0x14342a183db08c2 0x11642e6824287b7))) (q (q (w 0x10bc1ed89eb1252 0x1e9a1edc49b0b86 0xc2c02b4461898e 0x118e1b9834280af) (w 0x3342c5870103a1 0x12940e5822f081a 0xaf410481310192 0x134426d84df0aee)) (q (w 0x246c01c854907fa 0x143432683530936 0x32639c88ac8073 0xb4415e85770905) (w 0x7c40e08b2d0a46 0xa6c1fe84db03e6 0x2a40d38cc906f6 0x6a054c64d0b4e)))) (q (q (q (w 0x6a066c50d0d16 0xc5c42141a78c3a 0x34aa0e0c913152e 0x145c28a84b1003a) (w 0xc5c160860483a3 0xd5431c801905ba 0x7436e80ab0e86 0x226425884b30a1e)) (q (w 0x1dd422584471002 0x2ec41ef422f827a 0x144c45284ef003a 0x744218822f18de) (w 0x5aa00ec7bb0c9a 0x13bc69581d18c3a 0x19bc28b85150962 0x704388875d003a))) (q (q (w 0x6c3ed885b18d6 0x7606681870a1a 0x1fac27c8e651341 0x744248842d0383) (w 0x145c28a84b109de 0x8be37a81870cde 0x84637a82110a2d 0xf7a160c1c11c02)) (q (w 0x18742b5816b1712 0x8bc0c384ef0582 0x143400d80cd003a 0x4c14d8b588583) (w 0x4e192864d063a 0x18e416e861d0c09 0x4c05583550032 0x1d9c3bd86dd0e86))))) (q (q (q (q (w 0x1104219876f0eca 0x12d425984311a1a 0x8bc16085130a2a 0x61c286801b0eba) (w 0x4f400e80cd0102 0x2a5c18b83348157 0x1d94117c13b1aaa 0xb0668684410ede)) (q (w 0x5f40a189df0a2d 0x13d43e087b50f5e 0x70433f84f91342 0x143400d82c10a2a) (w 0x244c00e80cd030e 0x742055c13d0156 0x145c28a84b109de 0x3340c3850d0036))) (q (q (w 0x110400941c18156 0x2ac0e08431142e 0x4e00e80cd0102 0x1dbc3b2822f0ec5) (w 0x355418b883c8157 0x25ca066c089106e 0x74066850d062e 0x4c38889130156)) (q (w 0x336286801b030e 0x22441b83170f65 0x244c05580cd0f5a 0x6c00e80130e22) (w 0x1eb2009c1870a1a 0x35546bb401d881e 0x25ca055c0891d46 0x1b4c3aa87d70622)))) (q (q (q (w 0x110425b85170e22 0x2ac3ef87d50f12 0x143400d8d21003a 0x145a00ec013030e) (w 0x32943c440ab896e 0x25b2066c7df0fb6 0x2ac1a481c18622 0x258c0b041d18036)) (q (w 0x2f5c053828d0522 0x1a34342834b033a 0x29e09e88f30d92 0x4ec05381c110e9) (w 0x10dc40488b710be 0x6c0e88441087a 0x58647987070d92 0x5843ce84410421))) (q (q (w 0x1c1c06689130112 0x61c009801d11e6 0x21c2066c50d0036 0x112c45280a70366) (w 0x2ac50b8c6f088e 0x2264400885b18d6 0x33444b82350f32 0x4c0c3850d0036)) (q (w 0x29e00e88f30e0e 0x1efc68680ab0f0d 0x744798707014e 0x4c0c3850d0036) (w 0xd2c56f8214803b 0x6cc31087710efe 0x1b2438385131c02 0x61453d88f30cde)))))))) (q (q (q (q (q (q (w 0x1d943b1813b01f6 0x1de40d787610ede 0x6c0c38013003a 0x338c2bf401d8a1a) (w 0x29e01480e10566 0x6cc053836110f5 0xe4c44140cd89de 0x384598827d04e6)) (q (w 0x193406688dd1336 0xc441b08052819b 0x188406688d910a2 0x1b2421f8431003a) (w 0x23cc3838c6f0a26 0x336286801b0c4a 0x58668c83eb0fd9 0x219443480a710d9))) (q (q (w 0x13bc0b080cd0c42 0x23cc383851318de 0x10c400e850d0036 0x22c10340a7887e) (w 0x29345958621137e 0x1f5a045c01b0faa 0x1a0413e82b51636 0x1c243ac8bc90b26)) (q (w 0x58427c8c6f06aa 0x29c397808b030a 0x10c400e850d0036 0x92c139408b887e) (w 0x88c4a4861d0f8a 0x1edc1038097012a 0x38413e82b5054e 0x1f1c07d86210f86)))) (q (q (q (w 0x6c04587ad0f6a 0x10fc218801d0a1a 0x13bc39b87a48117 0x2da449c82230f56) (w 0x81c3c6834b1076 0xa9c15982ad0f2a 0x1e8a053c27d056a 0x29c07080cd8c42)) (q (w 0x1e1c3c487a70276 0x10c421f808b0f26 0x7600e850d0036 0x66c01a81430409) (w 0x1ebc3d980fb14f6 0x6c3d687c10f6a 0x19f448986d30a1a 0x22e09e85170e22))) (q (q (w 0x29e188875500a5 0x8120b0c18512e6 0x29ec18880530272 0x1f543fb8d77107a) (w 0x1b4c045816110c2 0x188460386250cfa 0x1c44489850d0036 0x1e42029c13d0a2e)) (q (w 0x14c3c98787014e 0x244c3108625180e 0x7428b87110da6 0xeea00ec50d0036) (w 0x27e44a74053827a 0x22e25287230486 0x7bc12189f50389 0x186c311808b0036))))) (q (q (q (q (w 0x14344c5408b8c42 0x782053c10d098e 0x4e621780330792 0x1b243e38a5911cd) (w 0x5863f4817d11e6 0x1f1c3f4818b117d 0x17fc2f48482830b 0x239c00c83551696)) (q (w 0xff41cd841909de 0x12a452284b1076a 0x232c40a800d0a1a 0x21a406c80d701a2) (w 0x1f1c45f818b02a2 0x6609e87e90292 0x22c4623861d0ce5 0x18744ab40198032))) (q (q (w 0x1c1c2898d7b1162 0x544701872f11e6 0x1fa40a487c70316 0x6763698360830f) (w 0x2446c85210115 0x25f402e41af801a 0x144c6bd841907ea 0xc4443f819d0e22)) (q (w 0x34409a80f910a2 0x54443480d901ae 0x1fa40a487c70316 0x13cc58e832a80bb) (w 0x1c1c28984ef1af6 0x29ec47984390866 0x6bc450805d02f6 0x12a452283b90962)))) (q (q (q (w 0x232c40a80c1095e 0x143406c80d1026a 0x1fa40a487c70316 0x6645f8019027a) (w 0x17643f837706ad 0x3552060c61f10a1 0xcc4360866311b6 0x1fa409a8673179e)) (q (w 0x5441bb87c710d2 0x81c0a4887f1d2a 0x6423084a88317 0x34430e88b10a1a) (w 0x287a0c5c18b01b2 0x35c068800904c6 0x1e040c988a0833b 0x23cc6aa808507b2))) (q (q (w 0x83429383610d92 0x21fc292830505e2 0x67410341938622 0x27e429084830326) (w 0x36406b80d1026a 0x1f1c0a888690fd2 0x524188887f1d2a 0x64e62788d90c36)) (q (w 0x22c400c84611475 0xc4442880d10c4a 0x6618888510c3e 0x189445884c71475) (w 0x304428805d0f4e 0x4d400c818b12fa 0x1fa40a880d701a2 0x61a00cc1490326)))))) (q (q (q (q (q (w 0x22fc3128851062e 0x6600c850d1162 0x81c4d385d706c9 0x34004821f179e) (w 0x30618b87a680bb 0xd3402e839f01f6 0xae424d8c2d11ce 0x11b416889f90bee)) (q (w 0x1434458861d062a 0x35e188887f10d2 0x13b40c3c49b0809 0x3423689f91496) (w 0x11e4211418b8032 0x18740c9c8b108d2 0x3442880d70316 0x292c0c340d78032))) (q (q (w 0x61e28680d30b0a 0x189430f88b108da 0x6400680d705ea 0x313c6f784d881af) (w 0x324a0c5c019188e 0x62c4fc849b001a 0x18e20cec01908da 0x1cac3ae857b19b6)) (q (w 0xc54616805d15de 0x237c473834d033a 0x126c2ff856b089a 0x27e443f84830a36) (w 0x62c00c831105a2 0x1a8202ec46d10d2 0x1894458850d0436 0x1760c5805d10a2)))) (q (q (q (w 0x187c30e819310a1 0x35c636805d0327 0x1760c58019001a 0x62c00c800d0325) (w 0x64e0d187ce81af 0x22c40cec50d0bc9 0x126c0c988510c4a 0x35c252846d0412)) (q (w 0x62c00c800d0012 0x64c02e87e88327 0xc441de887e80bb 0x61c458405d80ba) (w 0x11b402e88510c4a 0x340c5819301ae 0x197c23e40198032 0x31b40b0405d917e))) (q (q (w 0x586086845081af 0x61e6cd895d0329 0x8820c5c0df0c9d 0x4f432c4193827a) (w 0x70609e865a835f 0x13ea0e8c13d14d1 0x4f436d41e1827a 0x88609e86dc842b)) (q (w 0x1b82117c13d100d 0x4f434e4235827a 0xa4609e852c851b 0x36ea15ac13d17a1) (w 0x4f46df42c1827a 0xd2609e857885a3 0x24f21a5c13d0b41 0x4f40ac4355827a))))) (q (q (q (q (w 0x1f609e807c82b3 0x156a102c13d0409 0x4f41794365827a 0xdde09e8a5085e7) (w 0x1b21bdc13d12ed 0x53c515406d827a 0x4d4479817c827b 0xffc564439b8d92)) (q (w 0x181c15e8443073f 0xf0c286864f0a8e 0xeee16983c9038a 0xe7e18c849f073d) (w 0x38d449483bb0689 0x4641cf84430eb6 0xe7e188850d001a 0xe7c1ddc0190e61))) (q (q (w 0x38d44948344873f 0x11fc28543eb8776 0x139c5258b65081b 0x4ac2218e351252) (w 0xe7c1f583bb05a6 0x38d422c412b8a1a 0x24ea095c12b05a7 0x6c429f8587083a)) (q (w 0xc6445f87470f02 0x22841f984b11396 0x143422184af0056 0x31bc1e288e68363) (w 0x4ac1f984b1073f 0x2ecc4798707117e 0xc4442881b10f4e 0xe7c45f41b18256)))) (q (q (w 0x3cc0bd88f30e0e 0xfcc0c284b10362 0x53c09a812b0f8e 0x4440d641858fd2) (w 0x61422184591496 0x1434188812b0012 0x24cc027817a8013 0x1b4c489867d040a)) (q (w 0x21443d385130e22 0x3cc08b811109de 0x2054465845909ce 0xfcc25884430a1a) (w 0x4f832e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,31738066279019207557824551),(2,5132053813077812236093083429961842),(4,8855405535415891804272),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1004404981955240080),(12,16107331696),(13,14362820694),(14,552177478327960434334593835040),(15,86448526675461624815624211),(16,153825078034754829045910159355506726273055),(17,3407841001077535926276414782881841),(18,326705636228948679571119993354664251891852),(20,132506654998701),(23,842273745229897842),(26,127005874454574),(27,896319142465953906),(28,4766938252560991208308588378652786),(29,14362787926),(30,14362001441),(31,8486502191233452327059),(37,1085497268340654256),(38,119309226369078),(39,4868310665641918804800608418668575),(40,999901933895303246),(41,2028456387322359838346022978994186),(43,12282331271),(44,4482848325663525781442146834940040),(46,871582331102155829526009708623),(49,8671010163816297185394),(51,14966767731),(52,8117481728719608438817),(54,16617317561419300461217300369379508230),(55,819741454247182390),(57,53199119357152700186869899),(59,34155733468823776454246414),(62,1022662088029581465168818470943),(63,14362787955),(64,14966702233),(65,4219246335129771293613252360093832),(67,19647258389713345988214801),(69,124254076059751),(71,279803768576604364068803043350),(72,34155069282436737415774239),(74,14508844018487257410486286),(80,10588867995307262345241),(81,126458267099283),(82,623995533130337292228499316850),(83,14429659283),(84,8892389112048264798381),(85,12986944724889504055321),(86,8523400167586799100019),(87,1071983719269982380),(88,6751940724375041736718),(94,534852967607865303783185719431),(96,131953677172760),(97,117659959230487),(98,8781492448434943303819),(100,1035945572240769113),(101,968374535333167168),(102,126454038454296),(103,954879131560116373),(105,1017931725769457778),(106,8634076146573316907155),(107,623994322211899954838477471758),(110,64987511238522682488291475),(111,1076463127560872050),(112,132506654998704),(113,139102583791803),(116,64987621918987124745617555),(119,117657945956491),(120,1080969468920078383),(122,15089589791725851959306),(126,37783101309046414865981457),(127,226503757889568),(129,1139540463063548018),(132,1053964371145973907),(144,7708211985078360140937538699092066),(145,34156139261164601313984526),(148,1040455772025577647),(150,23878683261842879380979743),(151,7859033637662647066764),(152,1040455772226838663),(153,1085494517749383337),(155,1012731670813146649328397598752),(156,1058472920454586482),(158,842273747042017394),(159,1044962120431878259),(171,1085494518353363088),(172,15052993577442018426905),(173,8701433523733667265032464413892622),(174,1139543212849209458),(176,67103537417881881115041939),(177,96722773211589328304087072),(178,9298221959427019112550),(179,67404514336538341555822607),(180,596759038545180005274318381171),(181,139102986633330),(192,132506118127785),(195,29318849468124207614500886),(196,9335106446426457358483),(197,999901933895573618),(198,55501070142877549440903508809371344910),(199,2398324453952106733582),(201,264949393471234821048244518918),(202,11584848044704326213661),(204,8377184876975509313405343580282897),(205,240186664709775253519741476889),(206,1053960520640577650),(208,76170960711863813679972508),(209,1080966727188471920),(210,10201727009),(211,14362820723),(212,16980287676),(215,1823976541990764550),(217,16980517057),(219,1139531665762648237),(223,29922832695026112912244742),(224,1841990940500246534),(225,94018043199622),(226,98416089710726),(227,124804368777350),(228,14905419600110310195234),(229,95117554827398),(230,1085494516340089005),(232,1012721393541430119660534218762),(233,571992982433460088948730306641),(235,864771402066083873),(236,66496713050082214595928203),(237,194621209362531),(239,9335137991415326679194),(240,37480390175749196260900892),(241,549708849627267291789582917646),(242,10847144912192706764806),(244,1004398935513636999),(246,968386083493986418),(247,118209714733110),(252,127001244287006),(253,105557411618831),(254,1139542662825083061),(255,6899906535768945041547),(256,8781460923237484789902),(258,3568508561317665567577430956168676969499770890),(259,1425454),(260,124258908258418),(261,571995703660337936026660290675),(263,126455515504777),(264,1069686582993754852333218693134),(266,1787984033285242952),(267,105563317084184),(269,1040453024387145842),(270,8892375601248845799566),(272,1824012830304206920),(275,111225787599529900205940815),(276,139102651064474),(278,70730388533078430749868174),(279,1747451636638908488),(282,1837523629186318408),(284,8634044598283698094194),(287,76171219038348886085910643),(288,70729097265501268822294642),(289,124259243802738),(293,139104396075122),(296,10200817688),(299,8523368657785053610098),(300,1004408829977042977),(301,8191322759208849825927),(303,111225787599529899735916561),(304,9335052421375018541170),(306,1059696320886729280101571313679),(307,11142342363015744405542),(308,623994626288380612067194224814),(311,1135034114187534451),(313,1135012671697158205),(314,126456320933943),(315,1058448728581857422),(325,5111761502068322764302068058947616),(326,1769969634775760968),(328,4317051569790144544820),(331,76473192036149335736828076),(334,11585073224685896048666),(336,14966071329),(337,76472675437228434505547921),(338,12214255649),(341,240186967199498103152342990870),(344,1071962826669785120),(346,15089702383366206349318),(347,6457139642003507781767),(348,139102315233394),(350,14228750536),(351,1072128011564514447571298803734),(352,14942425704640249831496),(354,1004405533523206283),(355,100617462112370),(357,515041091276016251770177159303),(359,102816619585650),(360,15053106169082507141192),(361,72543482119085048273453168),(362,837769598330101906),(363,9298023808194401697969),(364,9003047057944844361938),(367,8191345276106266869906),(368,9003096597540745437394),(369,15643361425051380760596),(372,139101979648157),(377,15052993577442018517068),(379,11584821020907001929754),(380,9335133493864758345928),(381,11585037196439035723823),(387,842273747042107549),(390,55012581810496695578968118),(391,842273745968218226),(396,119311441690777),(399,7932789085461021802592),(405,42041338606387068421567555897875750926),(410,819734300642762767),(411,4868367635366576983066464839057547),(412,130304208887976),(414,11342643233),(416,1139535512979595432),(420,2535581007247792759326507889188896),(421,37480722275694266527842348),(423,1035946121862733938),(425,1139539913844637810),(426,195612056885992719552767737871),(427,2398346975798534291481),(429,123617277192009961460531234),(432,1441187618846138397),(433,96723363809133160428855328),(434,30226429398166602210934808),(435,7932937721842857205875),(436,128657223237738),(442,14966849600),(443,2292159902540046377447467346436130),(444,9335151511563211907253),(445,1010265462141132823407404638240),(446,8892402629995918655633),(447,16980353224),(450,12987503185538090393632),(451,1878069771875614780),(453,2398292919958622126094),(454,76472897009844095437471858),(455,118211661627592),(460,309519165923789306921090277405),(461,1445740694684819470),(462,1071936984925126671),(464,1058472917367832690),(465,15168348274),(466,1071985919433973874),(468,4169432579004432769056),(471,9298244509318174712016),(473,139104060276936),(474,14564384972),(475,9335133493865228107976),(477,131950657454192),(478,131948912058401),(480,12027736550504451858438),(482,139102785298546),(485,1139543211037491314),(486,14832697501),(488,1657386792527667271),(490,1589839395724034140),(491,8892402627248079421613),(492,8781708621217057087630),(493,1058472920454709362),(495,14564294809),(497,139103053611165),(498,128107534303346),(500,2398346963154150572054),(502,435805674616520401644369838214),(503,118211527385202),(504,14362787895),(505,118761685311602),(507,98968060395688),(508,9335052415875916447777),(509,1486246156249423882),(517,8523413698178635456691),(518,76170813137916172141428892),(520,8523395679378656518258),(524,1139532765609935048),(528,1071962826737049773),(532,842273747646120104),(545,14430134386),(551,71635385522569407101362208),(553,8892393620596902437009),(555,139104060244082),(556,118207835979890),(557,1067475718978773158),(561,1139513521673158810),(562,14295916658),(563,134155586912370),(565,1017931725836279922),(566,14161174642),(567,3894658450784515487461556115030152),(568,1589832795231215648),(571,9335133469124001595504),(572,8855405529915917942896),(573,139102986403954),(576,76171366540235082543718515),(577,134154512908402),(578,131955757572208),(579,98967590625448),(580,76473376688251951876759690),(581,1139509673315336306),(585,8671014676765061988487),(589,129208120270962),(590,115461271756914),(592,1878069771875745852),(594,842271545871089778),(606,12322785372643577421855),(607,126458267345010),(608,999910181373714586),(610,15705333875),(612,5111763977949840208136265060720754),(614,9334894775043940892811),(624,1135012667535400991),(643,1085466478256726161),(644,132505379938449),(648,98967926169768),(652,2535581007247682056356713288040480),(654,124808731189362),(655,134705409843314),(656,15705358563),(657,15436898419),(658,16040878255),(659,98967590600871),(663,977393279460065414),(664,1139529465061539954),(665,9335070435771178877042),(666,9335137985368885264541),(668,76169411027718040785748122),(670,279807093454649707523289243680),(672,8523364151436110266482),(676,129207784300683),(677,1139543212648005808),(679,1053964371146162323),(686,118761685704851),(688,1085494517279621265),(689,65289410557456870878118033),(693,16980549746),(694,72544146395566073649102998),(696,1139541563380875469),(699,16443416690),(702,131407546204387),(703,1085494515870302376),(704,117660630016064),(706,118211057238130),(707,120960709116018),(708,1135034663943438451),(710,810745251450986635),(711,139103389237362),(712,4827795385799323491411717003796494),(715,139104060244156),(716,574474002033427431583712354478),(718,64987289796530653948436616),(719,56826413324833400894414988),(721,8707705472140105195665),(724,116010691477590),(726,8670893063630325391475),(727,1053968771071754354),(729,1017928977057505394),(731,1080994218401956012),(733,76171182144862932320731270),(740,1058473471284396146),(744,13577312604387119996975),(746,343044507442738779007729504566237886537760),(750,12886147105),(753,14362239072),(758,139102986395829),(759,1017935575871864946),(761,139104060407922),(762,842273746773524594),(763,115461003321458),(764,120960708993171),(766,139104060350578),(772,118761685827698),(773,1445724207648178236),(777,1080995317913796655),(779,9335137989766931775669),(787,1837531326975754294),(798,139104395567159),(799,34155733486838174628306976),(804,111225787599529898595065903),(811,23878683284360327426474001),(814,15089887040847405711394),(815,1080981568514555993),(816,23879015370789649801011222),(817,3514655),(820,864776898751496253),(823,16107307089),(824,1099002568859426930),(825,1058472916428152946),(827,10588994101594923728925),(829,3449113),(830,3547417),(833,3318043),(835,15436865566),(836,202864257794080),(837,10268442711),(841,963869287847886934),(842,1950141653927059470),(844,1139539913509281979),(845,1071985917487882413),(847,8892402616801510686893),(848,999920074092601458),(849,3186983),(850,3350823),(851,1040428282691068039),(852,1085494518219145330),(854,3481903),(856,279803768244540444497489870862),(857,1765473732937826358),(859,124259243827314),(860,117660026503254),(861,3383611),(862,3416379),(865,3121467),(866,1085498366308491409),(873,3547457),(874,3219811),(875,1134975278972657679),(876,132506923409578),(879,8117535768617138929778),(882,69823804974938738677637293),(883,3187019),(886,6863013045421294633075),(888,3481935),(891,118761685926038),(894,1139534963089530994),(895,124257364779122),(897,132506923581645),(898,80273610948638),(903,1035908187906162790),(906,569508639874179046496250486899),(909,999917328266371207),(910,138553901629564),(911,76473192009125538680750227),(914,3416427),(915,55011437891655852034883615),(918,8338928238645587656818),(920,1080944184179867760),(922,71939720181062681064751242),(925,1071953479478657070),(927,8781618549774399660146),(928,846779546565034098),(930,1837532977048485940),(931,3579064710499651502097),(932,76171219020334487576166574),(933,12483715223),(934,1418702609883955260),(935,5111711971772808855189187672096916),(936,118207768748146),(940,3416445),(941,118761685926086),(943,3383659),(948,95662813470735),(949,819738705199775883),(955,139103388975218),(958,1058472919582482546),(961,9335151504415446753448),(966,810742502202212376),(967,139103456207037),(984,1071953480082833547),(997,134155586953330),(1015,1139542662556877013),(1016,309519165923789306921090285597),(1018,819735405792378934),(1020,837749804301860922),(1022,864771402066083904),(1023,309519165923789306371334471709),(1025,80273610948686),(1029,80273610948704),(1030,34156139261156903793066016),(1032,1099002566443196530),(1033,29319661219454985995280398),(1035,24181431311140196295327758),(1036,549706435059391727324541722682),(1037,23879015370781403396653070),(1039,1135006073687965820),(1042,846779546565165170),(1044,1098993770282803314),(1045,62870046285209169762017416),(1047,968374536809668746),(1050,123616834470152191827386402),(1052,85772107784223),(1053,4612122915974116933661),(1058,15237492522483032907790),(1062,15436529779),(1065,9866182799),(1070,127006881996969),(1077,1004408831386820641),(1084,139104060145778),(1096,8854869536682094706720),(1105,594269252609198019654694723610),(1111,126456320933946),(1113,139102986281074),(1120,32644945174223510810738702),(1127,475406757559489587491872391193),(1133,131948911910927),(1136,86443509197128211359801366),(1137,9298212957725321977899),(1140,1139531664151781490),(1141,911200040096166663786538475568),(1142,1080969473349263407),(1143,12322934001327489499206),(1145,3383583),(1146,1085497266058666129),(1147,8781708649256550039720),(1149,1080969470195408960),(1150,238048629882912),(1152,91583030719768197303885838),(1153,1058464120469282930),(1154,3383599),(1155,12986944725439260139551),(1156,9335124487214520967282),(1157,1098993770350174322),(1158,8855274878243026100282),(1160,8338874179505261527154),(1161,3547423),(1162,309519165923712734181814820878),(1163,103366643761179),(1164,1441214007527989280),(1168,129207784349810),(1169,11142315338119512449038),(1170,12886081569),(1171,226503757791264),(1172,118208976740466),(1173,1134992873239355453),(1175,1058466873208397938),(1176,14508844018487257410519054),(1178,102266796662930),(1180,19647258443765338347929626),(1184,1044962122311065775),(1186,8670816494190054449266),(1188,19647258394216945615552526),(1191,963850593868234838),(1192,3514721),(1193,34155733468823776118824992),(1194,8781708649256549941362),(1196,309519165923766780676683456544),(1197,86322065752122),(1200,3712052357313431324092304363569166),(1202,1062978718233084019),(1203,29319845722916825407553568),(1204,4169256920475211399182),(1206,12214599767),(1207,117660630564928),(1208,2398346963154150572046),(1209,14362787870),(1210,3547439),(1213,138552827887740),(1214,1040432131183337622),(1219,67103352950441140731068446),(1220,9335137991415326679195),(1222,124257096343666),(1224,1058472917770510450),(1225,19647258394225192422604814),(1226,3383631),(1227,85772107784222),(1228,1589814654229069838),(1229,1135035207524417638),(1230,139103791939698),(1231,16173719607),(1233,15436791923),(1234,1044962120432017583),(1235,1040432130981970062),(1236,864776895597092923),(1237,8486340029205837258813),(1240,2398292919958622093326),(1241,1139543208487002257),(1242,1139537713814904946),(1243,1292568831142920221),(1244,16175128798),(1245,117658214096924),(1246,15435980878),(1247,1035930179346415643),(1248,132506654843053),(1249,3481969),(1250,1135039611745673331),(1252,94905289007684416478355482),(1253,118207097659506),(1254,2398292928205429145614),(1255,9298244511517398925481),(1256,4612208486566060326944),(1259,12550840474),(1260,69520134534379144305754226),(1261,4685689757393953241241532473016346),(1262,15772074014),(1264,11142315338119445266446),(1265,19647258394225192691040270),(1266,1071985919098314891),(1267,1139543212648317098),(1271,1071983719471456422),(1272,1071960626908471438),(1276,124257096065138),(1277,76473450479738993033724076),(1278,837768498281513018),(1280,14020088508102268911676),(1281,7785363769252576936051),(1282,13577366650333239574576),(1284,999917328870465671),(1286,1053964373361049804),(1287,7084401006900703273116),(1288,1040432131384664214),(1289,7084387452663326171179),(1291,131951059804241),(1292,106695673137442950270910544),(1293,6715407572583371096198),(1296,7121235940555579719776),(1297,8486502191785355919569),(1300,1053964373361074290),(1301,842273747041992818),(1302,846779546564911218),(1303,8781474434036165386382),(1304,139104060407869),(1306,119311374540934),(1307,279805884528870633537433624608),(1308,3023201),(1309,999917878961684594),(1310,6936818044912748806259),(1311,9335151511563212128460),(1312,9335110950026084720754),(1313,16376332457),(1314,999917328870744214),(1315,8154384215269987958920),(1317,122059885224090),(1318,10551929440923711389721),(1319,124259109847154),(1322,1292566082363932698),(1323,139104597278893),(1324,1441220604597633053),(1325,13356005721448725102666),(1327,13355909257),(1328,76171219038350535688585387),(1333,10551803340134145040406),(1341,29319698112917294823981078),(1346,8781492448434943303822),(1347,100065759387672),(1348,8523395679382683443335),(1353,37782916796576828725092377),(1354,15772401839),(1356,8486502191785355919560),(1358,100059182391311),(1360,563003285641371677),(1361,34156139369260889183813712),(1364,111225344855148633803726895),(1368,8781695141208057888968),(1369,134156593717464),(1374,977398781112287415),(1375,1058467972988420301),(1378,3579082724901046706193),(1379,29319698112943135964528654),(1380,999914579554689163),(1381,8486502191235465887944),(1384,118761685827734),(1388,106114483200145),(1389,864795044787617948),(1392,98967590600800),(1394,1139540462862344379),(1395,130307027779789),(1397,1441220604597854240),(1398,76171219038350535755956427),(1399,238048629981216),(1401,157784281153568),(1402,1139544860908806301),(1403,76171182144862937690120394),(1404,999917878961037335),(1406,8781442908838840983698),(1407,842273746773524627),(1408,12953419806),(1409,1080992561818869838),(1410,13577366650333239771216),(1412,122060556288027),(1413,1022605575949762050458300932138),(1420,999917328870269063),(1423,10551893420373096783894),(1424,98967590600734),(1426,14020088509751939129436),(1428,1071983720075550921),(1429,86441406191725022686732313),(1432,8892402627796627103889),(1433,129208119345182),(1434,14965981262),(1435,76472786185261716124090536),(1436,34156139369260888915304480),(1442,31738066224962816010682402),(1444,16175161566),(1445,37783211944482009621430304),(1446,16175128791),(1447,896368328807712184896575864842),(1450,1058467972988231819),(1454,8781695141206178586759),(1455,15772475614),(1461,8523395679932774531207),(1463,29319845686869884500394006),(1466,9298244509318174605513),(1467,122060555894859),(1470,194068164870176),(1471,3579082725450198777888),(1474,37782916796570231252451357),(1478,819754099772031030),(1480,1040453574143320214),(1481,1139514622124294240),(1483,8523395679932774801543),(1494,11806479192865622065184),(1495,574474002033427431583712329902),(1497,10551785325185745502233),(1503,1360181098931675150),(1504,76472122120488911333630093),(1507,9298163401634934923350),(1511,8855491099955487432747),(1513,1441220604597805088),(1514,117269494144196338226946082),(1515,1441187618846318624),(1516,122105197422654854925770786),(1517,102816485294234),(1532,70427603630808318149271692),(1533,1080963972637270070),(1536,9335151509913206218925),(1542,98416425255046),(1544,8486502191235264069766),(1549,309519165923712737481087778833),(1553,1135039063399309484),(1558,1080962878159519856),(1559,1071986469458231435),(1567,15435980896),(1569,1085498367919390921),(1570,8781496958631842013357),(1571,131956832125040),(1576,279807093454708262015361998880),(1579,968374537145409671),(1580,15436791838),(1583,11142698173774585741350),(1584,15436791990),(1585,8781492448984833540251),(1586,15436529742),(1589,102265051004955),(1590,1080966175620202523),(1591,12987070831177165439005),(1595,12322934001327489499150),(1597,824256600088977543),(1600,102816283992218),(1601,8781690634858845749382),(1610,126456723587136),(1611,1022435325195247754),(1615,102265051635847),(1617,4612208486566060097565),(1619,1058473471284658342),(1620,16175194339),(1626,1071983720075149417),(1628,1080992561818869790),(1629,67103352950441142543122578),(1631,788210208870621214),(1637,1058467972987986059),(1639,12987016787981905813536),(1641,71939720181063231424790694),(1642,1071985366658310313),(1647,15435489310),(1648,2398342459554523226126),(1649,16980345013),(1650,15435980830),(1651,1139543211641249949),(1652,999920077649698973),(1654,12214526030),(1655,13355929156955920621615),(1658,127008761045161),(1661,15503966383),(1662,126456723038272),(1666,12987016787981637378080),(1668,119311374590104),(1676,131947905556510),(1678,79172421288017),(1681,8781442908838572515472),(1683,12886179873),(1684,102814740168782),(1685,1134992874514653262),(1687,124806650757288),(1696,309519165923789313519502458912),(1697,309519165923789306371401580573),(1699,999920077112828061),(1700,102816284008587),(1701,1058467972317143179),(1706,10551803340134145040398),(1707,118211594469526),(1712,1949911),(1715,15235211436),(1719,102258474082319),(1720,14966063159),(1721,98967590600782),(1722,819754099772031091),(1724,8892371099298955641000),(1725,9298239962829606887517),(1726,128658296430698),(1729,1035926881885814886),(1733,279803768724178316658479456278),(1734,12322780866295170981919),(1737,6442835983),(1738,11806425149670160719904),(1740,197919140020263),(1742,292759816382890001),(1751,864774697848676383),(1752,8744797145060078903469),(1755,126456052252696),(1760,85772108308513),(1761,111234162421339913628229664),(1762,46849454574777929994330134),(1763,9298122867041077305433),(1765,138553901154391),(1767,138553901891708),(1774,1135039063197065294),(1776,114857251103395480815124540),(1783,131956831314032),(1784,16175055023),(1788,2535566137458255851763176300560398),(1791,14362239006),(1794,126458199769116),(1795,7895909108658951888924),(1796,64683287418149527574257753),(1797,1080992561818869856),(1803,842273747645841542),(1811,515041091275998237371667669128),(1813,15827815375332908326944),(1815,9298023790046486437952),(1818,1080966725309087856),(1819,1950120765420855328),(1820,1661890389269143584),(1824,1035933474257379361),(1825,175934544551968),(1827,62870636635067122243977356),(1829,76473450479738993235148974),(1832,71032767692543465094471831),(1835,1053964373361049739),(1836,999920077314154635),(1837,323987697730849815110430316208361703784590),(1840,30908242657111673064529238687224348704),(1844,128655746220065),(1850,106114416181344),(1851,128658296979562),(1857,15436529760),(1858,8892168412026620747834),(1859,109417084915129649931599914),(1860,1040455773166362759),(1861,1135039063197065312),(1862,86441110935733452277014553),(1867,2973983),(1873,10551893412126692392977),(1874,15503909039),(1878,34155069282441135797829663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1c092815f0a25 0x2ecc34788f30cf6 0x4ae0cb80f906ae 0x57e16781170609) (w 0xa6414f86b71859 0x236c1658521040e 0x1e04195841b07fa 0x1d1c28082610832)) (q (w 0x22841dc83c911ce 0x44418c84af1542 0x1f1c09587a70e36 0x65c0278135029e) (w 0x272c45f800910fe 0x57c42883f30962 0x1fa428684431412 0x2f6c2c68a1a809f))) (q (q (w 0x1d6c1dc8661040e 0x46456283190f02 0x28ac45087e9077a 0x24a41fa806509de) (w 0x13b42738a4b01e6 0x13c71a82d30e62 0x2443f850d117e 0x9d2004c0190886)) (q (w 0x143451d404f85ea 0x57e41c89968257 0x24d20c2c5c507b1 0xc441c641ad8622) (w 0x9862df8a608363 0x1cb20cdc1910335 0x67c0ad42758a1a 0x67e2df83d682b7)))) (q (q (q (w 0x1f7a165c5c5066d 0xb4e43a8779010e 0xc163b78b850ec5 0xda44bd8e6110a1) (w 0xcae01d862512de 0x1ecc42a8399108d 0x318219bc84f107a 0x6a1c6c84d01a6)) (q (w 0xc2c2bf43998c42 0x188446e83150052 0x2294218843f11ce 0x19f4102439f8036) (w 0x1c440a186d31226 0xe7c483820594f6 0x234c3d58dc701f6 0x65c194801b103a))) (q (q (w 0x239a1cfc3111106 0x14344bd43bd9a0a 0x73438883bc87af 0x22940f980af057e) (w 0x19346e583111106 0x2ba0e6c8b501f6 0x10c44738dcf0052 0x734103819b011e)) (q (w 0x371c1cf80fb10da 0xc4418b8daf0f56 0x143445a864d07ae 0x73646188a50fda) (w 0x34a15fc44309cd 0xc8c3d5439f88d6 0x230c0cb81911106 0x147454443bd8fda))))) (q (q (q (q (w 0x9d21ebc50d0a42 0xf5e62b83d70886 0x14341eb84110e39 0x1c742e3873487af) (w 0xf5c0168033022e 0xb62868a95000e 0x1382019c315103d 0x1da402843d78622)) (q (w 0x22d4042850d04ee 0x23cc3f68a4d02fa 0x95409a83910d92 0x8cc4a28a2b068e) (w 0x5f213bc3111106 0xe4436488f30dae 0x4d410383111106 0xb3c0ea83710a72))) (q (q (w 0xca1ecc3470622 0x592019c3d905da 0x22d445286210122 0x81c1888883105e) (w 0xce4288821f145a 0xc2c18a881f104a 0x240413641658066 0x5942fa81dd0dae)) (q (w 0x81c0198825043e 0xce1888883059e 0x3ec2fa82391169 0xd1c09a83e901e6) (w 0x8ac13b833f1456 0xc5c18a881f0f56 0xc4444182cf0616 0x1fb2019c7ed0066)))) (q (q (q (w 0xe2a019c03307ae 0x14440b38255122e 0x2254056830b00ae 0x9f430e8dff007a) (w 0xcba056c1f70416 0x332a02ac32d00aa 0x284c43e41658a1a 0x8e624d89108417)) (q (w 0x9de42b81970fa9 0x65e3f681971105 0x30ba1ebc43f03c5 0xf8c30b423b8476) (w 0xacc09943d98702 0x2524124863a8267 0x1b245e9835b0392 0x5fc346875911e6))) (q (q (w 0x12e425d834a8493 0x1cf468285151552 0x10fc14488fd0e22 0x7dc1e485568697) (w 0xc7e086831e87d7 0x3704207cad91601 0xa920c8c191034a 0xb9424144118c3e)) (q (w 0x64412842e585e2 0x60c56c8a208323 0x39d2128c33d0322 0x64412882af0552) (w 0x64619181a502be 0x69627783f50b0d 0xaf2128c99f0fa9 0xffc26042a98786)))))) (q (q (q (q (q (w 0xbc6200869a855f 0x217a19ece411175 0x84c288427784ee 0xa9213dc27904f6) (w 0xcf42ee8623062e 0x17740888b6b0803 0x177426381910a1a 0xc5c20841118322)) (q (w 0x10660c885dd0b0e 0xcf415281131721 0x5342c2861b0c3e 0x44428681d7079a) (w 0x10640c88d270bba 0xf3418c8562867b 0x140c19e810d01ce 0x249469385dd0832))) (q (q (w 0xfe41de433d8322 0x349c28684690292 0x65c46143bd8322 0x11410980b4832f) (w 0x3b415182bd001e 0x53403283ff01d6 0x75c282807100d2 0x4440c183bd032e)) (q (w 0x6444928d270bba 0x3ac16b4069867a 0x65e03881d902ea 0xf840cb84d5094d) (w 0xaf402280b7016a 0x1941ff812f0632 0x17740c1850d00e2 0x18cc0c889251a4e)))) (q (q (q (w 0xf34022859c816b 0xb9c3a7412f8a06 0x11a406e812f02e6 0x60c05a81d701ce) (w 0x249469385dd0222 0x75a05ac6330322 0x1a405a814d0292 0x4440c88d27067a)) (q (w 0x143452282bc80d3 0xe0c1c0800e816b 0x3b607681d881bb 0x20aa097c271040d) (w 0x75c02283ef00ca 0x16145258161079a 0x14340a78443057e 0x349c2ee81110306))) (q (q (w 0x1160348191124a 0x3ae075836d02dd 0x75c0a582310685 0x60c03c83710b3e) (w 0x349c2ee80690222 0x1120a4c191124a 0x52400783130822 0x52c07581910bba)) (q (w 0x60c03485dd1a4e 0x84c02c40458322 0x3ac0b880110086 0x75c0a3810d01ce) (w 0x1a40888183008a 0x6444928d270bba 0xb2407440458292 0x158c02182bd0022))))) (q (q (q (q (w 0x16740a3810d01ce 0x1c403d81d70632 0x349c4928149008a 0x4440c881830bba) (w 0xc441b4401180d2 0x11673480110087 0xad202cc09703c5 0x13bc72b40698126)) (q (w 0x10c7528e7681d3 0x3a343f340eb8622 0x237c68287111226 0x213c0228e771372) (w 0x81c19187a50622 0x10c286889f01d6 0x187c2218cba8223 0x12c42868311109e))) (q (q (w 0x3ac191854f0222 0x1f9a088c0430a1a 0x110c46f843f00b2 0x444433861f133e) (w 0x213c02280430a1a 0x3ac103889f0622 0x1e6c30e856a8087 0x1163ce850d1b8e)) (q (w 0x290c6718a570f19 0x143430e879a80b3 0xc2c19c882481d7 0x275c26b849c8223) (w 0xd043218111000a 0x242429040058ce2 0xae4172856507ee 0x19c426784d106fe)))) (q (q (q (w 0x18c4521805901d6 0x12c43268dc7008a 0x385a022c79d0a1a 0x96410b4059858a) (w 0x51e11582068223 0x2dfa088c1110f39 0x1a40bd4149869a 0xe4436488f302fe)) (q (w 0xc540e9814905a2 0x1e7c31084950192 0x1e6c3ce84b50f16 0x143408887890f32) (w 0x1141888795069a 0x14343cd8a870f26 0x53c7048b6e80d3 0x74c3c68c81026a))) (q (q (w 0x188424a80c9062a 0x1e24022879d0f36 0xb3c286830b0222 0x275a022c06901d6) (w 0x2a1a034c49d09ba 0x116286879b008a 0x446286830b0075 0x13320a4c98903bd)) (q (w 0x131465a414b82a6 0x81c1a5856f0752 0x268c0e980ad03ee 0x91418888730c9a) (w 0x253c0a4865f166a 0xdcc59b82cd0296 0x371c18a81110d26 0x11425b803b0036))))))) (q (q (q (q (q (q (w 0x54c0e541618a1a 0x16602c8c8102a2 0x197c47e827d02d1 0x193428a863f0e22) (w 0x2b410381d304de 0x16459a831110e6 0xc5434981610c66 0x6c4d184b10222)) (q (w 0x143402284b70076 0x244130865e82d3 0xc1c10f8233049a 0x2b41038169178e) (w 0x2cd418888731346 0x58431980590fba 0x6c08883150d26 0x143402284b70076))) (q (q (w 0x39d2048c50d0bc6 0x4460af886b0642 0xf425b815f8bba 0x246022850d0122) (w 0x22cc002c56b0009 0x6c18a830b0d26 0x328a0b0c50d0076 0x242c7038bc70bfe)) (q (w 0x5846e384dd029e 0xc5443986931902 0x6c188830b059e 0x143425b803d0076) (w 0x5aa0b0c091008a 0x15941bf4005800a 0x8b20b4c16b133a 0x81c0c2816f83e6)))) (q (q (q (w 0x5fc59588e1010a 0x73457586c911e6 0x2b8431080c902d2 0x12c4188830b10ea) (w 0x1f7c07d88970122 0x217c28688a7008a 0x35c4423831502c2 0x19a41f440c982c2)) (q (w 0x21d46408135029e 0x7343ef8311059e 0x14570896d0307 0x229c02287df01f6) (w 0x244064806902c2 0x25b2002c4b10a1a 0x5844538005062a 0x160b0815f0a1a))) (q (q (w 0x1c4410389131655 0x24610280aa808b 0x1c1c5eb865d06f5 0x23cc13f82830d92) (w 0x3ec04b8b2b1292 0x2df468240c9869a 0x8cc18389ba82bf 0x1432680af1542)) (q (w 0xec4d183150036 0x586286861d114e 0x28da0cbc6b90075 0x10fc05682070042) (w 0x2cdc44a88b11c2e 0x229c1b9814b0292 0xec30d8005062a 0x65c0ea88050036))))) (q (q (q (q (w 0x52628689a30c3a 0x22c20e9caa10f79 0x5844a984c5047e 0x16445380ad040e) (w 0x65c0a488b5112a 0x18742c0803b0036 0x14286864d1346 0x17b426989d680b3)) (q (w 0xc3c02b811a815b 0x40c26e846d1802 0x6c167856b0572 0x65a081c50d0076) (w 0x53c0e941498a1a 0x40c01981491902 0x6c1678005114e 0x1434439850d0076))) (q (q (w 0xc2c245410380b2 0x14844f781688293 0x19c415c890905fa 0x22cc26784d106fe) (w 0x19342b583150292 0x143432680ae8293 0x5841858d8282c3 0x74e20582bc832f)) (q (w 0xff426d8209149e 0x3220ebc49b0efa 0x23c43488151196 0x1fdc1aa408f81f6) (w 0x2bac0bf801f10b6 0x1c4436989130cfa 0x2a8407d80ab14f6 0x26404d81c6803f)))) (q (q (q (w 0x640f986e5045a 0x1434047843f040e 0x5c09341d9942e 0x23cc33d82b503a2) (w 0x1b2436682d10286 0x2bac2248a9307d2 0x216c4508b03069a 0xa40ec88991002)) (q (w 0x140eb801f0862 0x73408180fb00b2 0x2140b78206802f 0x1b24479817f1656) (w 0x217c0eb834d0722 0x3ec02c8017112e 0x1a7a00bc1cd0206 0x148400f84310746))) (q (q (w 0x16432680a90536 0x203c43280c9040e 0x22ec08188c5113a 0x10fc00f40a9800a) (w 0x22ec44e80a9188e 0x143418a8197002e 0x5240e68375000a 0x5e02c81030c42)) (q (w 0x2a63108315032d 0x31bc3158b5d1c09 0x23cc0e38707006e 0x54c52682091216) (w 0x4d40a884dd029e 0xb3c05481831902 0x19340a481cd002e 0x3ec02c80050a1a)))))) (q (q (q (q (q (w 0x10c404840178206 0x23a451f8b8d0302 0x1441e801d0a0a 0x210c42487f301f6) (w 0x55a048c3530ad6 0x1c2db8af508de 0x28d4018845706fe 0x864109855513de)) (q (w 0x2b45c68567041a 0x211c4b7864d0122 0x5a468483530ad6 0x189400b850d18c2) (w 0xc9a018c0590206 0x5c01881d5039e 0x2cc07088508063 0x5cc218843f0372))) (q (q (w 0x7c26e84cf02ee 0x7417282ed05de 0x210c423896f000a 0x40c3128031039a) (w 0x5c2868c6100b2 0x335200fc05900d2 0x20f406482071322 0x21243f980050c9a)) (q (w 0x1a62868c610c4a 0x273c1dc807710a1 0x84c1d081670aaa 0x19342b38069041a) (w 0x211c2868c61000a 0x73400f83270c4a 0x5c4b788430062 0x40c02c850d0c4a)))) (q (q (q (w 0x7e32683a4802f 0x293c10481d30071 0x126c47b83fd09b6 0x37fa00fc64d003e) (w 0xc1a018c0170a1a 0x2bac13e87d504c2 0x1c443d686d3072a 0xa421880ab1542)) (q (w 0xc543ee87df000a 0x168a01cc7ed0a1a 0x81c3d687d51b62 0x19241ae834d0eca) (w 0x1b4c4e1839104be 0x1fa405587110e16 0x5243f680391a32 0x1f7c29b8315032e))) (q (q (w 0x2ccc28687dd03f2 0x5c28687d712e6 0x5c34340318062 0x19a00bc5dd0062) (w 0xac2018c0170622 0x5a46848a3f0a0a 0x6cc2b580e306a6 0x143400b83110c9a)) (q (w 0x10840228c6e8073 0x14326801d0f66 0xc44421850d0076 0x284751401d802e) (w 0x2b6400e40458882 0x1143b68321171a 0x25cc31288430636 0xc4428680c30076))))) (q (q (q (q (w 0xc401c81cd002e 0xc44286803b12da 0x5c1888c61002e 0x10c45e401d8a1a) (w 0x5c12c81108063 0x760758017803a 0x2bac3c9814f0e81 0x2a8438887870da6)) (q (w 0xa44e08431120e 0x85c3ca879d000a 0x740b080170f12 0x81c62287928073) (w 0x19241a3834d04fa 0x1b4c4e18391140a 0x10fc68287110e16 0x5243d580390f4e))) (q (q (w 0x19340b081d70f4a 0x85c3ca879d000a 0x2a1c00b8799003a 0x33400b850d0f36) (w 0x1600b850d0f36 0x1e6c0028311150d 0xc5c002c50d002e 0x76286807f002f)) (q (w 0xe60de81bb04d9 0x193400585271905 0xf7c4da400b8a1a 0x1445982e907c6) (w 0x19bc1954043803a 0x1934153837c808b 0x19e18e800480b3 0x742d885fd00b1)))) (q (q (q (w 0x2a02cc0050102 0x164264400b9a5e 0x20414c8317003a 0x14041ef4059800a) (w 0x7400281691166 0x213c3ff885080d3 0x1fe421883d0f66 0x16403481cd0c4a)) (q (w 0x19c005801f062e 0x4c286801b0102 0x1a600e8d27000a 0xa7c0f4806319a5) (w 0x143432681cf03d6 0x18e0028081003a 0x4c03180690d15 0x4e286801b000a))) (q (q (w 0xf3428a843116e9 0x13ac27783d509de 0x17fc28f809d00ca 0x116c5598afd03ea) (w 0x55c13088530b26 0x157c14d821d0bb6 0x204286864d033e 0x7415081cd000a)) (q (w 0xa8428680450086 0x10c0028081003e 0x2c009801d002e 0xf7c50c404580ce) (w 0x1427785030a2a 0x27c4073830c80c7 0x10fc031817502e2 0x210c428806f0b2a)))))))) (q (q (q (q (q (q (q (w 0x1434326862506d2 0x1e400281ab0102 0x11414c86a700b2 0x7c286801b0542) (w 0x10c0e680050102 0x2c009801d002e 0x6c00b896d00ce 0x2e00283250a1a)) (q (w 0x23cc48987070421 0x4e2208ea30112 0x2c286801718c1 0x16cc26e8a2a8017) (w 0x5e00e81c70386 0x5c0858151061d 0x741678d4918f6 0x1db200bc0050102))) (q (q (w 0xec009c6250026 0x7e005850d002e 0x26c63184a51901 0x8ac0628a850532) (w 0x14040801d0c9a 0xc741928b8c803b 0x189400ec01d000a 0x7c28680170076)) (q (w 0x125c563401f8016 0xcd42208043892a 0x41c00e81070eda 0x143400b803b003e) (w 0x5c01d8ced0016 0x5c4b9800b0a1a 0xec4b6800b0a1a 0x76286800b002e)))) (q (q (q (w 0x5c01d86250549 0x2e005801d0a1a 0x1600583230009 0x9ea005c9db040d) (w 0x2a5200bc1f31422 0x214c376401d800a 0x41c1ed801a803f 0x145a4404581e6)) (q (w 0x5c72889a680b3 0x5e2e3801680c7 0x145200fc1f3003e 0xdea032c43309ea) (w 0x1b41bd406782b2 0x2bac368895100ca 0x37c2034c0f701ea 0xd34579406d800a))) (q (q (w 0x56c36883948103 0x24604482950716 0x170c04dc0050c9d 0xfd437a8c76813b) (w 0x35bc144859111fa 0x7410340a1887e 0x17244f283e48153 0x4e41218303181a)) (q (w 0x2ae24d85c307b6 0x17bc23286730471 0xe3a056c0050936 0x140a684e7055e) (w 0x3163698aea8167 0x128c50140c98e22 0x39e3648aea819b 0x3ae4d3806b0e69))))) (q (q (q (q (w 0x29aa07dc2f306f5 0x4ec4ed89b701e6 0x171c1034103869a 0x49e00289b88223) (w 0x143c17982210491 0x1cd209cc4950966 0x171c0f989a71252 0x78c0428d6f040e)) (q (w 0x526002885b0886 0x1b41038d931bf1 0x33ea0abc7bf0276 0x33843e3415b800a) (w 0x1404b81e3087e 0x88c144893882c3 0x227c63589a91142 0x56c103416782c2))) (q (q (w 0x6ec133881482df 0x5ce305839082e3 0x81a0bac0051611 0xb1c13d41818b82) (w 0x60e2e281f118ae 0x141048e570389 0x67e00283d6832f 0x70a0c1c9cb0305)) (q (w 0x13bc49741b98a92 0x6ee6828ccf0962 0x1fe20e2c4a10d19 0x161405181170806) (w 0x26dc0be41cd88b2 0xb7c36c840c839f 0x110c00689291206 0xc2c6bc400d800a)))) (q (q (q (w 0x384099857f054e 0x2144d840298052 0x3cc691806304fa 0x170c0f9801f1282) (w 0x7c2628940803f 0x746486885a803f 0x74e18a830b13f9 0x17842d2856903d9)) (q (w 0xd3a025c5bd0096 0x244c0c641d7822a 0x1438389950e22 0x6145178200831b) (w 0x7660fb8492830b 0x16fc0ae83150afd 0x9146b3415d8616 0xc5c05087930696))) (q (q (w 0x216c319801d040e 0xb2a0efc56f10d2 0x217420187b10d36 0x7cc1b380cd0ff2) (w 0x20620f4c4690b86 0x14541fa84b1172e 0x1bd4388842b120e 0x7a4103828911fa)) (q (w 0x7a60028869033e 0x18c4d381150371 0x35bc1038367002e 0x77c43681e9010a) (w 0x49c0e8885b0b86 0x12c42ac8bae802f 0x12f448385d30772 0x23f437a87110e7a)))))) (q (q (q (q (q (w 0x216c67d82070512 0x1a2432441b9800a 0x7a610381df8512 0x21a400b84c50371) (w 0x5e0d3812703a2 0x27f20a4c0ab0291 0x2844c682070dca 0x216c2e1849b062a)) (q (w 0x341423882068143 0x216c0b484b102b6 0x21b40ad81e88373 0x52405088670372) (w 0x49c43481d1002e 0x9f40da8bf8802f 0x11e404a80b300ea 0x26c2a286ed01e6))) (q (q (w 0x19bc21f8019179e 0x81c04b83170862 0x15941bf83b719f6 0xfb44514075800a) (w 0x31b40da806100b6 0x1cc41ff80b309d2 0x30b202dc005179e 0x1b24315891914ae)) (q (w 0x3cc58f830b11e6 0x11a404d85450dda 0x15941bf807503c6 0xc5467d8207012e) (w 0x1d60028127013a 0x28663681cf0f8d 0x6d401241498a0a 0x2f042da86470706)))) (q (q (q (w 0x130c2cc4025876e 0x9461641b9800a 0x96218866f087e 0x31b402d811712c1) (w 0x16d43238383141e 0xc541038bcf185a 0x6e41bf83b70616 0x33202dc00519f6)) (q (w 0x16d451841e98a9a 0x154c0ee85271326 0x16c144809b03d2 0xedc01281e308d2) (w 0x1d418581b906fe 0x25c04e84c5062a 0x5c67d8207062e 0x35a012c005024e))) (q (q (w 0x18bc5cb405b879a 0x16c06b80b30776 0x81a02dc0050aca 0x16c042809700c6) (w 0x2bdc274405b8b86 0xfac2dd840313ca 0x142e1801900b6 0x333c1398b7c80b7)) (q (w 0x5ba03ac4ef079a 0x156402d843f0752 0x1cc404c806280b7 0x7a62e183671282) (w 0xf0c5c88301194d 0x35c0b28005079a 0x7a406bc207012e 0x19bc21f80190e62))))) (q (q (q (q (w 0x7a400f416583b2 0x76400c873101ae 0x33404281e2803f 0x7cc4a089a500c6) (w 0x8ba031c0050b86 0x10241fd84730dce 0x10ac483851507a6 0x1bd43888049097a)) (q (w 0x14a423488fd0b76 0x25c14483a9033e 0x59400f8063040e 0x94093805b03b2) (w 0x3aa00fc5c30ade 0xf344a484e5010a 0x3cc3e3827d029a 0x1bb41a681030f62))) (q (q (w 0x14dc00c899b0e62 0x140f985c70aca 0x1bd434a84a880b7 0x10fc03b842d0962) (w 0x3ac72d4063800a 0x1d40318085134e 0x4a41dc80cd00b6 0x13142e381f306ce)) (q (w 0x28202dc0050aca 0x7dc3764077879a 0x33600c83bb08f2 0x159403b80a10166) (w 0x7c02d8207012e 0x35e00b8127004a 0x81c06b843f0751 0x49c00b855900b6)))) (q (q (q (w 0x2c7a02dc01f004a 0x1e9c02480690102 0x205446588e7019a 0xee42588bae80d3) (w 0x1bd438884bd1a0a 0x1a421f828911fa 0x13144a08207062e 0x9400f805b000a)) (q (w 0x7e0d38127002e 0x7f432385b51ae5 0x2c2c2f582fa804b 0xd1c1c886c90d76) (w 0xc541bf83b7004a 0x16e002889f0446 0x81c02d85650371 0x16e00284c519f6))) (q (q (w 0x23ac278860306ed 0x15646f08637160a 0x1b3c4a087591386 0x16541c882070d96) (w 0x16c452834d0692 0x226404e84c5113e 0x7c0d388011142 0x5a200fc017024e)) (q (w 0x40c103405b878a 0x1d43e3816711ce 0x16c05584430436 0xeb4261825680d3) (w 0x7cc07540818756 0x21404b82070b8e 0x161c72b83bb033e 0x110c544812700d2))))))) (q (q (q (q (q (q (w 0x1a600280810156 0x2741bf8a291579 0x522055c00502d2 0xeac51f84ef0c7e) (w 0x56c10380970156 0x1da055c09d0ad6 0x534157407580ea 0x2ec020809f000a)) (q (w 0x23c3d381ab017e 0x84421884390272 0xa0c03d8aef0e22 0x195c4f1878104fa) (w 0x239c5e780a1069a 0x81c04b88151196 0x1c441084041880e 0x1de21f828911fa))) (q (q (w 0x1d451482bd0082 0x6c0ad8207012e 0x1a409380ab013a 0x1060028017003e) (w 0x9f44b384951291 0x239c1dd834d0f62 0x10fc4cc8cce80eb 0x934057407580ea)) (q (w 0x1d404289a704f2 0x7cc2e3801b09de 0x25f418b80ee80eb 0x2834236851d038e) (w 0x26941dc83c700ea 0x142b283ab1282 0x19409c851280eb 0xa0c57787110422)))) (q (q (q (w 0x239c5e7834d13c6 0x23e04b88151196 0x23c21f80431b15 0x2c2c07f4043812e) (w 0xd34160871703b6 0x232c46f88e7179e 0x1dc002804309de 0xf3c03a8207012e)) (q (w 0x27409380ab0082 0x7c034801b0a6e 0x26a44b34041802e 0x35ca021c4ef0a0a) (w 0xa2402188b30616 0xc540ad84b1040e 0x1545a7404382d2 0x1c5c37482dd03b6))) (q (q (w 0x13c416082150522 0x378431b8dc309ea 0x1d7c3ac89c312a2 0x1b2c36786d10d76) (w 0xd3458183910d92 0x49c4508043114a 0x274020889f1132 0x5e29b8017003e)) (q (w 0x152a00fc61b10c9 0x392c4f389fb049a 0x1f0c4df81ce8083 0x156282861b0087) (w 0xd1c4d581a90a69 0x26cc18a8d8280d3 0x29546aa407587b2 0x1dfc03a87c3137e))))) (q (q (q (q (w 0x186c04b80690cae 0x148c0208d7d0446 0x1a60028df1040e 0x114c4d586570efd) (w 0xc2c6c185b119ce 0x88c0348569062a 0x104103861b1afa 0x1540028df10a46)) (q (w 0x37c41038097003e 0x117c5654041800a 0x130c4e24055800a 0x1bb410780b880d3) (w 0x2cc38781170e2a 0xaf403d8509079a 0x195c4f1877f04fa 0x2374111834d0086))) (q (q (w 0x1c0c051861b1afa 0x148c0348055057a 0x7c0368207012e 0x2372020c0170082) (w 0x268a02ac8c501f6 0x10a020c0170082 0x130c05940698a0a 0x10fc6678043031a)) (q (w 0x33843e1407580d2 0x6fa03bc0690166 0xa4c14785eb05c6 0x1bc407b811f068e) (w 0x1ac40bb81231182 0xfd402f841318ee 0x5044df84e903c2 0x186c46281350276)))) (q (q (q (w 0x142398049087e 0x78414e883480bf 0x102435e8927046a 0x5f440b868d11e6) (w 0x17fc682847300be 0xf3c2618a3f031a 0x1a403a80770756 0x117c18b87a3019e)) (q (w 0x2314319830b03c6 0x35f46f7843f101e 0x186c1b3870f0a92 0x63202fc0050a46) (w 0x13bc1e68ccf0986 0x180c0b94075887e 0x2cc1e782d1106a 0x203403a8d4100ef))) (q (q (w 0x23741a685950086 0x10fc40788c500be 0x1c3c2a48d7d1bde 0x148c051861b06ce) (w 0x333c4d58b7c80bf 0x9c203ac4ef0a0a 0x5dc03580dd03ce 0x140a6807109d2)) (q (w 0x1cc22f80cf036a 0x16340078e57062e 0x15246f7830b00ea 0x148c30d83670e1e) (w 0x1da007c005062a 0x350440687c309de 0x23741a685950fe2 0x214044877f001e)))))) (q (q (q (q (q (w 0x1c3c2a48d7d00be 0x28c00f852306ce 0x10fc30d880f118a 0x3e02080171bde) (w 0x333c0a1840907f5 0x5f44918c770dd6 0x24144ca807d0e22 0xa2449388fd11e6)) (q (w 0x203c0078207012e 0x10400f861b1bde 0x26f400b89a3002e 0x74290400f802e) (w 0xf9c713401f8b1e 0xaf43048a230b1a 0x45c089852f033a 0x75c22c81cd1496))) (q (q (w 0x1422185f7097e 0x17e2e281848083 0x13bc25883f3032d 0x1c62218b6f14f6) (w 0x148403880f304e9 0x10409a807380be 0x67c04280890ede 0x6c22181d70bee)) (q (w 0x219443481d10c42 0x1cc3bf404180da 0x2140498089056a 0x2364313843f033e) (w 0x123c03682f5101e 0x1ce22185f703ae 0x2647138a5f0c11 0x44c23c852f0b1a)))) (q (q (q (w 0x1b422c8a4b022e 0x1de00284430bee 0xd3403b813512e1 0x78c47384310cde) (w 0x7c0eb806d033e 0x1400b800f0886 0x1714481839c80ef 0x14843a58242811f)) (q (w 0x292c2858117011e 0x12fc0eb84e708b2 0x2660028443003e 0x1e1411d85930609) (w 0x17c1ce808f0cde 0x27e04285c50306 0x61c038843f0f8d 0x304404580f3029a))) (q (q (w 0x90c15d81350886 0xfca038c0050a42 0x1f2c038808b8c5a 0x22404c809f0a42) (w 0x17dc00f807300ee 0x104036844303ae 0x391a00fc017001e 0x109c20f8d090426)) (q (w 0x14840b58a3f0a66 0xc2c00e80750c82 0xcba038c06d0ad6 0xaec2ff81350e9a) (w 0x14104846709ce 0x14c17982aa80e7 0x24c0a08179056a 0x12540af4053811a))))) (q (q (q (q (w 0x1cc22e805307d2 0x350427784f109ea 0x7429088d70b2a 0x1dfc0388dcf069a) (w 0x203c40980850112 0x311c310843f118a 0x5c020801f0036 0x116200ec00f00da)) (q (w 0x23d454c401f8e96 0x18d4258859303a6 0x65a020c0050a26 0x1c1c02084ef0116) (w 0x5f434688f30eb2 0x17fc436801f026a 0x14843e5858f0412 0x11043b78e850096))) (q (q (w 0x67c0f188690862 0x1422181d70bee 0x10604b88650732 0x110c2b583c505c1) (w 0xee43044071800a 0x3cc08b852f0cc2 0x13b422c8a4b07ea 0x238a03ac0050886)) (q (w 0xaec1978333069a 0x1c402c85210412 0xfd46c640778886 0x22628183b90b0e) (w 0xeec23c825b095e 0x1bc403b8161029a 0x5f434686910d7a 0x12fc0cf8075026a)))) (q (q (q (w 0x10404b844303ae 0xc542994077800a 0x191429081b10702 0x1a62b5824b00d2) (w 0x178436282b31b05 0x2d2c1418138813f 0x119c11185ff13c6 0x27c2de8ca911ae)) (q (w 0x13bc27f83cd0ad2 0x10c4310880f118a 0x125c1f440a1869a 0x139c1fa81351036) (w 0x10cc2fb80a109c6 0x204c220877f0872 0x141a68621012e 0x310c22785e08143))) (q (q (w 0x28e27783cd0ad2 0x310c04f85831241 0x13a41fe82bd0ad2 0x27e00285bd0146) (w 0xad41df81050931 0x2bbc37d871100aa 0x88c4f182830272 0x231409a809f11ae)) (q (w 0x10e42198431101e 0x25c40984410efe 0x11944b8834d0c42 0xd3402180a108ba) (w 0x10fc62380691b9e 0x10404b86211026 0x7410380770036 0x148200ec00f002e))))))))) (q (q (q (q (q (q (q (q (w 0x45c1218803001a 0x1c40eb8459003e 0x9f4025889e803f 0x1b2419883930446) (w 0x216c34688f30d7a 0xff428385ae8083 0x140c03d85870172 0x12bc05a8c9f0056)) (q (w 0x5f407980851822 0x1dd4284804102f6 0xd3400f8135010e 0x1b40388207114a) (w 0x110c2fb84bf10b6 0xf1416c401f800a 0xae00284430ad6 0x1a3448187591bc1))) (q (q (w 0x45c277817f1006 0x31ac22c82bf01e6 0xd344b88005026a 0x227a020c85b114a) (w 0x81c40183491206 0x31ac22c8099022e 0x75c42d8899026a 0x2dba021c02b114a)) (q (w 0x23c33780f31a56 0x110c0c1805f1822 0x156002808503ae 0x13bc31c86c3065d) (w 0x82403985ff0576 0x110c2908b030f96 0x120a02fc02b114a 0x3cc15d84a90c5a)))) (q (q (q (w 0x198c35d817b065e 0x81c6ca82650d92 0x104021805f00aa 0x228401588a5069a) (w 0x110c0eb85f7003e 0x22741cc800510b6 0x3e00b800f003a 0x27445e82231121)) (q (w 0x217c0028cfb040e 0x3c61f800f024e 0x14241e68a28802f 0x9f43bc80e10ac2) (w 0x364c11189e30cae 0x230c103834d02ae 0x22f444b815d00da 0x280200ec005013a))) (q (q (w 0x1d640ed8a5b034a 0x1b2436586d50ebe 0x230c1a683910d66 0x217c17a848f00b6) (w 0x7e04e88bd0a6e 0x81c6c982890161 0x22fc00f801b02b6 0xe6200ec85f003a)) (q (w 0x12c45e401f80e2 0xcc45d6822304fa 0x23cc28486bd0d92 0x4d40be82d30d1a) (w 0x225c0eb84bf00ea 0x7c461834d1b26 0x7445d806d040e 0xe64007885f002e))))) (q (q (q (q (w 0x3c00b801d1176 0x142c1788c22803f 0x240c39f823b05be 0x110c0c185c51016) (w 0x17fc0b94041800a 0x148474587cb0087 0xd3425f81d70082 0x10642f802b1186)) (q (w 0x364c03a839b1b29 0x230c1a68041040e 0x225c42f81d70056 0x7c1cc88bf003a) (w 0x3c00b801d1176 0x5e30f883c801f 0x49c00ec5230719 0x3c00b401f801e))) (q (q (w 0xa540cc8926802f 0x5b456d4041800a 0x8a422f848d0b56 0xaf41d986110352) (w 0x2d7c262404b86fe 0x2ca40254055800a 0x23ba025c5c30ae2 0x26542b9817b15f2)) (q (w 0x249c406893911e6 0x4ec1f4405f800a 0x72416181ae80d3 0x5f414e81950126) (w 0x58c36488f30d76 0x12a423487f50092 0x17c149806901e6 0xe0c12787b30276)))) (q (q (q (w 0x9142da8647068e 0xedc6718d751782 0x33d47448b2906fe 0x1043b688490b8e) (w 0x12c42787f310a2 0x1430f804d00aa 0x25c422892680bf 0x213c02f82070512)) (q (w 0x21445fd80550096 0x5c30f8843009a 0x740d3801f001e 0x13c40014017801e) (w 0x264c2cd8ccf07ba 0xa2429e818d0042 0xd3424780970752 0xf3422a80828097))) (q (q (w 0x4342738a4b008e 0x67c254808501a2 0x142a485bb08d2 0x4640768404808f) (w 0x117c25484e501aa 0x17e00283cd057a 0x156411380c50e79 0x1bc02f83b10b12)) (q (w 0x3a24023884f066e 0x171c02a8b2919ea 0x1043b6804b040e 0x13442a885117f6) (w 0x7c421883d0fe6 0x187c0078537002e 0x5e007801d034e 0x3445b784ef0dbd)))))) (q (q (q (q (q (w 0x95c525813512b6 0xfcc07988290aee 0x7600284430256 0x7e52580f91b89) (w 0x12c426383b50f26 0x7bc22181d1003a 0x17fc4e8401d800a 0x71c72b882909de)) (q (w 0x126c221812b07e6 0x16c473834d0032 0x4d41ab4019800a 0xed43d380419496) (w 0x239c1a68019098e 0x66002805b0886 0x3445b780e9038d 0x15dc12b8a4b026a))) (q (q (w 0x110c09580f31052 0x1eaa023c0050936 0x12c426383b5003e 0x16c221802d008e) (w 0xfcc023401f800a 0x11e0648d04805b 0x7c016804b8962 0x6421f8ead040e)) (q (w 0x4ac02188288033 0x1e6200fc34d0886 0x7c26383b50082 0x64452834d1606) (w 0x16c24d8127003a 0x3c22181ef01a6 0x1eca00cc005002e 0x11ea020c50506c2)))) (q (q (q (w 0x1c4436980411c86 0x1060b484b11a0a 0x10541f480bd0185 0x138c506813500de) (w 0x10e002827d09ce 0x14c1f48495008d 0x13c427a804308ba 0x16546a0880d09de)) (q (w 0x212424d836900fe 0x21541a687270fe6 0x204c41e88510082 0x10e4218bfb0036) (w 0x333c2ff83870e11 0x139a023c4ef014a 0x15600289110ce6 0x4c415e83fd12a9))) (q (q (w 0x11c02a846d0b76 0xd344288549015a 0x33d42e3883d10aa 0x15641e78ab0808f) (w 0x12540e08b3905a2 0x117402983e90202 0x13bc27884f500e6 0x11c1b485951a82)) (q (w 0x21541a687f31092 0x24c41e88510082 0x2a7410385c7011a 0x210c5fd801b1026) (w 0x11c0258042808f 0x210c428804110aa 0x6c0938625107a 0x6600b800f0032))))) (q (q (q (q (w 0x1db2020c1ef18c1 0x11042df855f1662 0xc44421843117f6 0x11e0028abe8087) (w 0xf0c6c6837f16ed 0xaa2025c0050772 0x1425484ad08be 0x1e7403187a680a7)) (q (w 0x2b9c26383b904d2 0x2042a0812b095e 0x3e400d844300b6 0xc440798045020e) (w 0x187c67d8207012e 0x382c6774045800a 0x278202ac85f1186 0x67c00e8bcf05ee))) (q (q (w 0xc409a826900aa 0x146c24d8a4b15ce 0x34c02d80810a82 0x1af439286ad0886) (w 0x189434686910036 0xc4404b804502fe 0x1430f8cfb040e 0x1e64263812a803b)) (q (w 0x3cc08380f90036 0x5ec74b8e86808b 0xc409a82690446 0x146c24d8a4b15ce) (w 0x34c02d80810a82 0x33ec10383110886 0x6a02ac00510b6 0x11402a805f8c4a)))) (q (q (q (w 0x5f200ec61f003a 0x145448984ef1612 0x2a7425e818d0dea 0x1fd41ff815b040e) (w 0x12b425483b908d2 0xc444218b6b00a6 0x69c022c0050086 0xc44423804d01e6)) (q (w 0x5408c4055803a 0x11a4371811d0782 0x10243ad828d06ca 0x12f421583b907a6) (w 0x145428b86f108e6 0x2a7458f818d0d22 0x123c022815b040e 0x13442488430a6e))) (q (q (w 0x7418888470086 0x204a022c1a700aa 0x10c67d8207153a 0x210c02281ef0036) (w 0x14188801d108e 0x189401e401d8322 0x11615280438022 0x213202ac3b9027d)) (q (w 0xb52031c01d0622 0x1a62c7877708da 0x102037c01d009d 0x74188806f00c6) (w 0x164c1348cb8803b 0x6b2031c7ed0622 0x1be3bb858f01b6 0x1de00e831113b9))))))) (q (q (q (q (q (q (w 0x1bc2be878f10f1 0x1bc02d805e80df 0x17e30f80050c9e 0x3f41038cfb009d) (w 0x1fc43d6840f0eca 0x1f6c3f48d190fda 0xc4002801d0faa 0x743ef807700be)) (q (w 0xc400e82508063 0x17e71587288063 0x7418880310fa5 0x1be1d387448063) (w 0x292a03bc00509d1 0x145aa407b800a 0x20e0028b6a80ff 0x1a82042c005172d))) (q (q (w 0x145644087800a 0x23e0028cba811b 0x352a049c00519d1 0x1458c409f800a) (w 0x28e00284808143 0x3962052c0051cad 0x146a340ab800a 0x2be002856c815b)) (q (w 0x42201fc005007d 0x142a740b1800a 0x1460028050816b 0x261a05cc00504b5) (w 0x140f140bb800a 0x2fe0028120817b 0x62a062c0050341 0x1415f40c9800a)))) (q (q (q (w 0x3360f88206800b 0x81a068c237040d 0x149410340d583e6 0x36e62b820681af) (w 0x276206ec2631af1 0x98c3a440e184c6 0xfe131803e81d3 0x81a075c2630e3d)) (q (w 0x98c05a40ed8346 0x3be6a48206816b 0x90207dc2630311 0x32fc10340fd84c6) (w 0x406131829681ff 0x6e2081c2b7040d 0x98c031410584c6 0x1b6036820680c7))) (q (q (w 0xf204cc099040d 0x10c018403d8022 0x7600e83110fa6 0x215c42f80170fa9) (w 0x7413b4031803a 0x43604e804e8213 0x173a089c20d0a4d 0x77402a411d8512)) (q (w 0x215c00c885e80ab 0x3ab444b411f803a 0xeb417c4121917e 0x1a417381fc8247) (w 0x187c08682f50eee 0x4a602d803a80d3 0x1f5417a811f115d 0x25441c285f2823f))))) (q (q (q (q (w 0x365429e86d10b26 0x13bc2c98c508263 0x4c41a3847b10f2 0x426084811e8263) (w 0x4a208fc01d0031 0x148430f82f50c4a 0x1f6a034c10d00d2 0x1f5c3ef87e90262)) (q (w 0x1e5407c8a7a8253 0x1425884c7026a 0xbd4069821b005a 0x1f5c47d828b003a) (w 0x187c17a804f12de 0x7443a8069021a 0xb4008896e805b 0x1fb2008c01d05ea))) (q (q (w 0x42016c01d0032 0x296a08fc04f023e 0x7c1fa84b100be 0x13bc06985870a36) (w 0x7e465c87db1a82 0x434016834d023e 0x13c00880690c3e 0xbd4312803b0212)) (q (w 0xb400c87e8805b 0xb6008801d009e 0x1e7403d8135119d 0x110c00f84c7076a) (w 0x230c4b6803b0fbe 0xbd400e802d1d16 0x43403481090c3e 0x1f52008c0430022)))) (q (q (q (w 0x83406e401f8032 0xb62af85bf0aa2 0x4400e899f10ad 0x267c00f885e80bf) (w 0x17c008804f003a 0xec409140118086 0x10e00e820a803f 0x202a027c4b11075)) (q (w 0x5c423405f8baa 0x4400e883f0fa6 0x186c0b787e480d3 0x6402040d3801e) (w 0x7441f87d3108e 0x27443d40198022 0x10b206ec01d0c36 0x1f9202ac26b00aa))) (q (q (w 0x74007861b013a 0x67a06ec06901ba 0x204c00d81098886 0x21c443a88fb03f6) (w 0x7443f87d7021b 0x6ea08fc0dd0152 0x2eb4091c6d112a2 0xa2409487ed18b2)) (q (w 0x1f6c3f487df1666 0x6408f800f0faa 0x37600e80a901ba 0x47e00e803519f9) (w 0x8a082c5650209 0x1dc49888a300c2 0x2cc1ff81b502ea 0x67c23480430ffa)))))) (q (q (q (q (q (w 0x21c443a81fb10fe 0x37400f82bd06fe 0x1bb2011c01d0fae 0x11a401181f7022e) (w 0xc540fd8871033e 0x186c43d8105062e 0x21d408f887f0b02 0x131400e87d700d2)) (q (w 0xd440e2402381ba 0x3d432e817f0c06 0x5640c680648087 0x8459c40618962) (w 0x12402180608043 0xc5c042805f0f2a 0xa0401084b10aba 0x220c2ca8915050a))) (q (q (w 0x186c2c0887b0046 0x23ec08f81fb1026 0x1f5c438887510fa 0x743fd887710fe) (w 0x8e06e803100d2 0x10e034801d01a6 0x12e425d80030751 0xedc20389530022)) (q (w 0x1e2462f843f06fe 0x249c18b8105120a 0x1fb430d8dff0fca 0x10c11182890692) (w 0x1f6c3f487df0fce 0xc4011800f0fc2 0x37400e84c500d2 0x1884015801a8047)))) (q (q (q (w 0xc600e803510f6 0x2640a680cb04e9 0x21d44388443033e 0x6c00e800f006a) (w 0x1484018828b0c42 0x21d447d803510f6 0x37400e800f10fe 0x316200dc0230032)) (q (w 0x26c0b780d70f96 0x2c29040318ad6 0x2940398135192e 0x2e1a68443000a) (w 0x316408880d50e75 0x9f404380ff0016 0x20343d6876509de 0xd343f88c1b1a82))) (q (q (w 0x10fc01887ed1972 0x1f6c3f487df0fce 0x7400d87d50fae 0x2e011801901ba) (w 0x74007810d10fd 0x6600580230032 0x1f9c1a481290fd9 0x1f843eb87e90fbe)) (q (w 0x8c00580190faa 0x1772005c01d01ba 0x66152801d062e 0xf2005c0110016) (w 0x49c005401b8c3a 0x211c00b80408047 0x3e008801d001e 0x355a00bc06d0015))))) (q (q (q (q (w 0x1ff406580b90112 0x21f2018c443029a 0x1edc0aa89c9001a 0x1a4435e86f10062) (w 0x1d409a817d0d1a 0x12fc0fd887110ae 0x220c008883f03ae 0x2c43d861b00e2)) (q (w 0xe6400b800f003a 0x3e00e800f10f6 0x5e00581811ac1 0x11640238503193d) (w 0x3438281170172 0x75c25f800b00e2 0x3622180110fa6 0xaec19686bb01cd))) (q (q (w 0x14843f382430446 0x1fb41a68017001a 0x2c3f2861b00e2 0x7400787d70faa) (w 0x2e011800f18b2 0x2a006c06500cd 0xca4005c0110032 0x461b7800a801f)) (q (w 0x2a00bc36d0015 0x8f400540198466 0x8e252800a803b 0x2a018c1530015) (w 0x53c005403582a2 0x10619d800a807b 0x2a021c33f0015 0xd1400540478686)))) (q (q (q (w 0x17e00781448093 0x2a030c2cf0015 0x3440054067828e 0x1ce1b5800a80d3) (w 0x2a03ac2310015 0xdc4005408786e6 0x3e007895a8113 0x2a04cc5f50015)) (q (w 0x1a64005407f80fe 0x2ce37e800a814b 0x2a065cae50015 0x1bfc005408d811a) (w 0x24e049800a81a3 0x2a069caff0015 0x27c00540d58852 0x35e408800a813f))) (q (q (w 0x2a06ec8250015 0x2e4c00540e79a52 0x386070800a81ff 0x2a086c4cd0015) (w 0x16b400540ab8156 0x47e516800a8223 0x2a056c0ad0015 0x2c40054139947a)) (q (w 0x4ee183800a8163 0x2a075c0eb0015 0x1d0400540ed81da 0x2d605a800a8283) (w 0x2a0a1c1ff0015 0x14400541458bf2 0x3be077800a80a3 0x2a0a3c30f0015)))))))) (q (q (q (q (q (w 0xbc00540df81be 0x3ee07d800a805f 0x2a01bc0370015 0x1e0c00540fd81fa) (w 0x536235800a8293 0x2a071c0e30015 0x290400540bf817e 0x406080800a829f)) (q (w 0x2a0a8ce170015 0x118c005413d827a 0x55623b800a82a7 0x2a064c0c90015) (w 0x2400540338066 0x2e0a5800a8013 0x52e1fa84ef0159 0x318412180410339))) (q (q (w 0x2134054852100d2 0x1a60158c608083 0xc941fb4157909a 0x1c08c80c50112) (w 0x11c0ce845900f6 0x22c01140078886 0x1adc1d180070062 0x14841cf82430f96)) (q (w 0x55c020884d0152 0xc2c243404198c2 0x19e020831500ce 0x268c30d80db0e1d) (w 0x19c02480ef006a 0x350c46e40358082 0x1260238153068e 0x33408180910efd)))) (q (q (q (w 0x1f0c024803102a2 0x26f46be887b0fca 0x2a401a80d50c36 0xc5409d80ed0622) (w 0xd661f804100ce 0x954066802f025d 0x263407783890396 0x18405989f901ba)) (q (w 0xc54033813b006a 0x10418880a90a42 0x1b402083110802 0x5c0448486805f) (w 0x5bc01740178276 0x4041758378805f 0x5c43fd403583aa 0x12c5684041837a))) (q (q (w 0xb44264049805e 0xeda016c02f098a 0x36426b87f50156 0x13404186f70092) (w 0xbc26281051086 0x3cc4d840498dea 0xbc14488fd0092 0x126428861d0076)) (q (w 0x122406585010579 0x2e3409c807504a6 0x26c03980350642 0xec0828049107e) (w 0xb4262802f0c3a 0x2a7430f87d3109a 0x152016c02f0c3e 0x1b242ac8905132a))))) (q (q (q (q (w 0xd614489190752 0x126201801d12c9 0xb6426809d0059 0x1eca025c19304d9) (w 0x13e41fa84ef015a 0x1c4437a8c77199e 0x145427780aa80ab 0x20c029818d0fea)) (q (w 0x3cc30e803b08d2 0x67c02a8913163e 0xbc421804d17f6 0x13642a884710a2) (w 0x27402684c501d1 0x1f4c426802f153a 0x308a016c02d0c3e 0x74024804704ba))) (q (q (w 0x2732023c07f0062 0x12608a80d303ba 0x1c3a026c31119f9 0xc5400540538c36) (w 0xed43f780b900a6 0xbc01f8523014a 0x44202ac02d013a 0x2bc31883b507fa)) (q (w 0xc2c02b81170146 0xfc0238053062a 0xb404e8055005e 0x1ff201fc09d1346) (w 0x12c407d800b010a 0x11e18887111a0a 0xf24042862f027d 0x3ac08687fd03ee)))) (w 0x11c489817d026a 0x160467e83150622 0xc4443881fb10ea 0x8f)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,31738066279019207557824551),(2,120960708722802),(3,343043510136425686334896609602916823744626),(4,131955824672880),(5,139100503212171),(6,1010265462141132823406800273433),(7,10537361542),(8,16980091061),(9,450653699208444753613661921302),(11,103916131123357),(12,15772000427),(13,942113),(14,15771984011),(15,139104328958165),(16,153825576495253248389362498283154331402271),(17,98415552807026),(18,626470204061646427976090583118),(20,1085494518957605009),(21,139103657713778),(22,12214755360),(23,46),(24,1269899),(25,138550747037810),(26,4685521378807677744380217403899918),(27,109413688991858),(28,166029410197518),(29,14362787926),(30,1286299),(31,131957166858272),(32,1360219041746509859),(33,12617924778),(34,1490977),(35,5132029040974857682675490724511775),(36,532369530672596405529186926606),(37,50180527306311890557759231846288310278),(38,126456119058496),(39,8006449931274043129885),(40,12281856078),(43,12282331271),(44,1974507),(45,139103724822642),(46,871582331102155829526009708623),(47,1270030489893355530),(48,12282388594),(49,76170960752385758186561566),(50,12987070831176561827872),(52,139103657443442),(55,1837532977048395828),(56,139104395911282),(59,14765605018),(62,1022662088029581465168818470943),(64,127008023060594),(66,1040450275608289415),(67,16980091053),(70,14094516363),(71,7969961829223346929810),(73,14765670557),(74,14508844018487257410486286),(76,100616455241842),(77,238),(78,1925351),(79,15772303499),(80,118211594018951),(83,14429659283),(86,14765605021),(88,15704711315),(89,139103389016178),(90,15704678447),(92,968390481808908423),(93,7969961829221534875678),(94,63472184558449734371762190),(95,114861308999722206988427362),(96,131953677172760),(97,117659959230487),(100,12282126450),(103,954879131560116373),(104,15168086130),(107,134155586691186),(110,103366375325810),(111,131403921645682),(112,8486326515110568149039),(113,16980295873),(115,10402971726),(116,76171219020334487576166447),(120,1080969468920078383),(122,15089589791725851959306),(125,1139539360867311663),(126,8633923003842873409583),(127,139100905865312),(130,1040455773166575663),(132,532348675447973588393173180430),(137,12081004711),(142,13577312604388730609711),(143,103366375071858),(144,72539091244504118219505695),(145,794828537545729920130796347424),(147,1974503),(148,76473413392534479657238558),(149,118761685434482),(150,23878683261842879380979743),(152,626432118433662489287721345056),(153,1085494517749325969),(155,1012731670813146649328397598752),(157,100616723824797),(158,100616723734642),(159,1044962120431878259),(160,103366375194738),(161,824252201572737163),(162,14765711507),(163,100615649935474),(164,1139544861378838696),(165,10536853579),(166,124259243548786),(167,1139539910623338610),(169,139099832139930),(170,1139542659805020272),(172,15052993577442018426905),(180,139103724830834),(185,4612208495362153349152),(198,874050957662197947152369704974),(199,2398324453952106733582),(200,1581089),(203,70730499366684499979059314),(205,29319661219454987001913369),(206,1053960520640577650),(207,63472774930821286742712334),(217,16980517057),(219,1139531665762648237),(221,871580819981423497174542049312),(225,94018043199622),(239,37783101309046965024448544),(242,10847144912192706764806),(247,118209714733110),(253,105557411618831),(254,1139542662825083061),(269,1040453024387145842),(289,124259243802738),(326,1769969634775760968),(370,14094344306),(399,968358042658750560),(425,1139539913844637810),(429,123617277192009961460531234),(433,96723363809133160428855328),(436,128657223237738),(445,1010265462141132823407404638240),(447,16980353224),(453,2398292919958622126094),(465,15168348274),(471,9298244509318174712016),(477,131950657454192),(480,12027736550504451858438),(485,1139543211037491314),(488,1657386792527667271),(495,14564294809),(504,14362787895),(545,14430134386),(556,118207835979890),(578,131955757572208),(606,12322785372643577421855),(610,15705333875),(652,2535581007247682056356713288040480),(656,15705358563),(664,1139529465061539954),(665,9335070435771178877042),(672,8523364151436110266482),(693,16980549746),(704,117660630016064),(707,120960709116018),(711,139103389237362),(715,139104060244156),(724,116010691477590),(744,13577312604387119996975),(750,12886147105),(772,118761685827698),(777,1080995317913796655),(798,139104395567159),(804,111225787599529898595065903),(814,15089887040847405711394),(827,10588994101594923728925),(829,3449113),(833,3318043),(849,3186983),(850,3350823),(852,1085494518219145330),(854,3481903),(856,279803768244540444497489870862),(873,3547457),(888,3481935),(898,80273610948638),(910,138553901629564),(936,118207768748146),(940,3416445),(949,819738705199775883),(997,134155586953330),(1022,864771402066083904),(1025,80273610948686),(1029,80273610948704),(1033,29319661219454985995280398),(1037,23879015370781403396653070),(1047,968374536809668746),(1133,131948911910927),(1141,911200040096166663786538475568),(1142,1080969473349263407),(1145,3383583),(1146,1085497266058666129),(1149,1080969470195408960),(1150,238048629882912),(1154,3383599),(1155,12986944725439260139551),(1161,3547423),(1164,1441214007527989280),(1171,226503757791264),(1172,118208976740466),(1173,1134992873239355453),(1175,1058466873208397938),(1188,19647258394216945615552526),(1192,3514721),(1193,34155733468823776118824992),(1196,309519165923766780676683456544),(1204,4169256920475211399182),(1207,117660630564928),(1209,14362787870),(1210,3547439),(1213,138552827887740),(1240,2398292919958622093326),(1246,15435980878),(1249,3481969),(1308,3023201),(1315,8154384215269987958920),(1324,1441220604597633053),(1358,100059182391311),(1361,34156139369260889183813712),(1364,111225344855148633803726895),(1384,118761685827734),(1392,98967590600800),(1398,76171219038350535755956427),(1423,10551893420373096783894),(1424,98967590600734),(1426,14020088509751939129436),(1442,31738066224962816010682402),(1446,16175128791),(1503,1360181098931675150),(1513,1441220604597805088),(1514,117269494144196338226946082),(1516,122105197422654854925770786),(1533,1080963972637270070),(1558,1080962878159519856),(1580,15436791838),(1584,15436791990),(1586,15436529742),(1610,126456723587136),(1620,16175194339),(1628,1080992561818869790),(1639,12987016787981905813536),(1647,15435489310),(1650,15435980830),(1662,126456723038272),(1666,12987016787981637378080),(1676,131947905556510),(1678,79172421288017),(1683,12886179873),(1685,1134992874514653262),(1687,124806650757288),(1696,309519165923789313519502458912),(1707,118211594469526),(1725,9298239962829606887517),(1726,128658296430698),(1729,1035926881885814886),(1733,279803768724178316658479456278),(1740,197919140020263),(1742,292759816382890001),(1755,126456052252696),(1761,111234162421339913628229664),(1774,1135039063197065294),(1783,131956831314032),(1794,126458199769116),(1815,9298023790046486437952),(1819,1950120765420855328),(1820,1661890389269143584),(1857,15436529760),(1861,1135039063197065312),(1862,86441110935733452277014553),(1878,34155069282441135797829663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2e201ac43f0069 0xdfc4058053836e 0x7f4570800b003e 0x41418a803501fe) (w 0x12404d8613098a 0x12601780970512 0x2e402b80870049 0x2c00f837f1006)) (q (w 0x414024802f01f6 0x184c2628315008e 0xfc017802d0136 0x187401a88a6804b) (w 0x187444a4049812e 0x184c012804900ab 0xb401f80470136 0x14c1dd4025805e))) (q (q (w 0x30b4005801f06fe 0xc54082815503fa 0x1314017809b0c26 0x9401f802d090a) (w 0x4ec03587fc8017 0x13bc7178145015a 0x12c4042818d199e 0x21d447d85950042)) (q (w 0xc4444187fb10fa 0x7e24780970a6e 0x5ca010c0970069 0x80c300872106b6) (w 0x10d44b480031b32 0x1cf42e8811d0876 0x22dc74588c311fa 0x7c14480211012)))) (q (q (q (w 0x25c18a853705ea 0x7c0248580803f 0x13c431a401f8622 0x25a422280030c02) (w 0x1d7447585d11b86 0xe47e87110e7a 0x860fb83c9027d 0x34ac03b806b0285)) (q (w 0x2fc2f3863509de 0x229405a880301ce 0x23ac2ac8021113e 0xc54395873d0eba) (w 0xc4407888971bba 0xbc18888711c6e 0xbc016801f00aa 0xa00fc00b007e))) (q (q (w 0x186c46e88bb0b2a 0xa2417a80971afa 0xc4400f8cfd137a 0x2c01f802f005a) (w 0xdec0ac80c08007 0x33a00fc8bf1196 0x1e422f8177062e 0x13bc6bd8093002e)) (q (w 0xb6c3018c2d0c72 0x5f409a801f0cba 0x232c1c886c911e6 0x9fc4768315102a) (w 0xbc188887f0506 0x22fc38880650eba 0x19400f401791ce 0xd6c00b401f917e))))) (q (q (q (q (w 0x20544658711003e 0xc4443f828311ce 0x7941364017805e 0x4ec02f821f0002) (w 0x2f5434186a305ea 0x5f41ac80c717b2 0x29641c8836302fe 0x5c36989751226)) (q (w 0x239c45088151196 0x21fc14183150a6e 0x249a000c02f0622 0x1c4400f801780fa) (w 0x2054017800111fa 0xc4443f88e71142 0xc46d84851bde 0x6017802d0016))) (q (q (w 0xc2c32380871641 0x333c55484ef0b26 0xc443eb87110e7a 0xc443eb802f1c6e) (w 0xe01683150fd2 0x346400181df0fd9 0xfc3f387db0fbe 0x1fa401683110fae)) (q (w 0x7f2000c02f0002 0x49c00040038022 0x16c447a85968017 0xc541858d83010e) (w 0x13430d82870efe 0xbc016800b0002 0xd1c10f80428023 0x3cc17f8949012a)))) (q (q (q (w 0x54c4828bbe803f 0xe546c181350d92 0x4418a830b0716 0x2c02680970c36) (w 0x2c4de802f005a 0x3414181368023 0x9636487070043 0x3d40f2822504d9)) (q (w 0x12a01ac0f70d4a 0xa0c5ea86a303ca 0x3438886d317a6 0x31c07b8283006a) (w 0x94479817d163e 0xd60128905012e 0x23f438880170019 0x22ec18b87a3006a))) (q (q (w 0x186c40788c511ba 0x26f402c82f51afa 0xbc0058011009a 0x3392000c001005a) (w 0x232a000c0010016 0x2e294852b023a 0x2562000c01b0001 0x1a2008c4f906ba)) (q (w 0x38200bc00106a6 0x32401580570236 0x4017809d029e 0x4d40a34017802e) (w 0xbc58f817d01e6 0xbc04b800100a2 0x66a00dc00100a2 0x21d4438879511f6)))))) (q (q (q (q (q (w 0x36dc03e800c8057 0xa24632871d1d06 0x246436889510d92 0x1f6c0dd87de801b) (w 0x2544020800b001a 0x1b3c36889051386 0x5c64a89190d92 0x242ee802f013a)) (q (w 0x8442a400b8002 0x3642488470f22 0x3a0c6db88c50049 0xe400686230e3a) (w 0x23cc35686c90e0e 0x25c4d88b1f0d22 0x318402c800a801b 0x6ec004400b813a))) (q (q (w 0x1c1c310805910e6 0x21d443d801b11e6 0x27400080510fae 0x92010c5dd0016) (w 0xf43df87870f82 0xe441ca83470282 0xe447986c914b2 0x25c00d86910d5a)) (q (w 0xcc017800100a2 0x48c48c402d8002 0x1fa201fc001005e 0x14401f804180b2) (w 0x10201fc7df0002 0x402884b712a6 0xfc3ee4041805e 0xb43ef87890082)))) (q (q (q (w 0x5c00585dd0042 0xee425886088017 0x23ec010c4bd0a2e 0x1a44378800100e2) (w 0x1f5c74688f30e0e 0xbc3ca8871107e 0xec093802a805b 0xbc3eb8875005a)) (q (w 0x84017402d8bba 0x2bb42c340218002 0x23ec2df855f075e 0xb44b780210862) (w 0x1bc400588750002 0x3a3447987070d22 0x1e54438883f0fae 0xb664a85dd005e))) (q (q (w 0x4c43ce818f108d 0x403880090512 0x14ca01fc02f012e 0x402d40418292) (w 0x11e27781488087 0x1c1c09980290a26 0x12dc479843117f6 0x211c0bf80131026)) (q (w 0x15ac54e88430f22 0x10c01d80c30c4a 0x4e2ee802f0002 0x40048ead03dd) (w 0x4b40f74029805e 0xbc00086a904fa 0x2c43b540298052 0x4d4024c459033a))))) (q (q (q (q (w 0x246436488f302f6 0x1774000802f0012 0x1e6407c800b005a 0x110c172404b9086) (w 0x3a415982ad1a5e 0x36743ba804b0d52 0xa43cc884301f2 0xb42ee800b005e)) (q (w 0x26c2014c0130002 0x210c3c88847006a 0x18943f98849153a 0xec061897b06d2) (w 0x2c29b80130052 0x4e01685dd005e 0xb42ee803f18c9 0x3e400640298026))) (q (q (w 0x40178db703de 0xb42ee802918ca 0x360098c610026 0x401780710251) (w 0x2471c8aa88027 0xa6000802f1972 0xf405d804f0f59 0x9f422180490062)) (q (w 0x4c3f680290d52 0x2c00086230fca 0x1f4c3ef87db0bba 0x344b9800d005a) (w 0x8403888fa801b 0x1a44378800100a2 0xb600d88f30e0e 0x1884015812710f5)))) (q (q (q (w 0x21d4016802b90e6 0xb62ee800d005e 0x90a01ac919005d 0x2401fc09b1952) (w 0x172025c00100c2 0x15ac6548315008e 0x12c028809b0166 0x1b24383802d006a)) (q (w 0x4006801b11e6 0x1774009402d8bba 0x49c0944013805a 0xbc016801318b2) (w 0x90a009c5dd0002 0x49c290402d80c2 0x21d401088fb005a 0x1bc400080510016))) (q (q (w 0x6c47987070d22 0x2b42010c00d0bba 0x3f40e1882f006e 0xe441a380dd023e) (w 0x37c65480d70c5a 0x1b24000802f0136 0xd4004801b11e6 0x1b24000800b0042)) (q (w 0x342ee801b11e6 0x84015802e8043 0x7c01e81468057 0x232c02e80251af6) (w 0x4c01987a7117e 0xd401080390e0e 0x1ab447986c90056 0x14404b801b0d22))))))) (q (q (q (q (q (q (w 0xbc00685dd0002 0xd1c01e8140803f 0x49c52c83911c0a 0x40098033003e) (w 0x177400d88f30d92 0x6e0158021001a 0x7e000802900a1 0x1f7c00f8061007d)) (q (w 0x341200fc0010066 0x32e43f48aa91472 0x1f7462c84b7024e 0x1e243eb87df003e) (w 0x177400980330036 0x34028800b005e 0x28e4483400b8002 0x25c0cf400d8c92))) (q (q (w 0x1f9444e88bb0027 0x10c071401b805e 0x6cc005401f8016 0x26c017801f0c26) (w 0x188c00d4017802e 0x110c04e80590012 0x2c18881ef0002 0x2c1888c610002)) (q (w 0xe5c05b401b813a 0x10c42c38425148e 0x440d84bd07ea 0x49200fc02f012e) (w 0xf04371828d01ca 0x7c68e402187a2 0x355c0138021097a 0x12c400a83c90142)))) (q (q (q (w 0x202c20388b71d16 0x15040cf808f0f7e 0x110c09a803d0062 0xc4402480b50102) (w 0x270c347867b0a6e 0x123c58f86910de2 0x25c04d85bf0012 0x2c00b801b005e)) (q (w 0xc441f880f90002 0x12c433b40158016 0xf4047817b0f76 0x12405a8443026a) (w 0x2c1888001005e 0xfc400b88a50036 0x3e40058311112e 0x40844015802a))) (q (q (w 0xc441f8802f012e 0x1e643d3879d0016 0x5604d85bf002a 0x2d1432e806f1649) (w 0x91c1af82850eb2 0x2a8c6a085190e12 0x1eb425884f91a0a 0x124221803d011e)) (q (w 0xbc0058311016a 0x1f9c3f087cd0002 0x10fc00d80170fda 0x2c18889730fb6) (w 0xbc03187e90fbe 0x16fc29b801b002e 0xea00bc00b0136 0xbc21f819b03de))))) (q (q (q (q (w 0x1e4442888470002 0x16fc00b80151086 0x56005809b0622 0x110c3e5862d011d) (w 0x1484000814d0622 0x3184005801b002a 0x64400a800b0622 0x362c401400b8016)) (q (w 0x3cc18f84ef0e0a 0x29c004892f013e 0x1d4426384430256 0x56000800b005e) (w 0x5e4388e2f1b15 0x5604e801518c1 0x5200dc3170015 0x11400ac01b00b2))) (q (q (w 0x42c08781c2803f 0xc2408940218016 0x7400c80210132 0x7c0058001027a) (w 0x10200ac0151a4e 0x15ac1ef83250a02 0x2c000800302d2 0x41c2d480bc8007)) (q (w 0x5c47d81fb10e2 0xc43f802f0002 0x2d344b74017802a 0x86c0024017802e) (w 0x25bc002c03d0002 0xf2a00bc875002e 0x18f42c785310996 0x6600080d10016)))) (q (q (q (w 0xba00bc0171929 0x256445240138026 0x4c44f892b1a56 0xbc00084430012) (w 0xbc09083f10006 0x52c3584009824e 0xfc2009c0971b16 0x26a004c009000a)) (q (w 0x142a00ec02f0c26 0x8c0cb808d082e 0x1d4422180a70486 0x7e00083a30016) (w 0x1a00ec0090039 0x7c00780231252 0x2c3a880a70486 0x429083a301a2))) (q (q (w 0x148400e801918c2 0x1e00a80170012 0x443d980131085 0x2fec0064009805e) (w 0xc42a8009092a 0xec017884f10a2 0x20fc093800103de 0x1c42381ef18c2)) (q (w 0xba001c0150002 0x600180010252 0x444b980050f59 0xbc3f480010fda) (w 0xc3f387df0fae 0x1f4c66f8127002a 0x6c022801b0006 0x4191800a8003)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h59 h79 h92 h95 h97 h103 h109 h112 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u45 := (R u109 Z2276 109)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3993 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,Z970,Z1888,Z2971⟩,⟨⟨(R Z296 u66 66),Z4076,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1186,(R u98 Z2151 98),Z3446⟩,⟨Z525,(R u92 Z1375 92),(R u109 Z2363 109),Z3729⟩,⟨(R (R Z750 u31 31) u47 47),Z1545,Z2730,Z3914⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4017,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,(R u98 Z1944 98),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z353,(R Z4110 u103 103),Z353,Z353⟩,Z1215,Z2201,Z3496⟩,⟨Z574,(R u124 (R u92 Z1438 92) 124),(R Z2537 u97 97),Z3800⟩,⟨Z793,(R u34 Z1714 34),Z2778,Z3933⟩⟩,⟨⟨⟨Z172,Z4036,Z172,Z172⟩,Z1072,Z2020,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z406,(R Z4138 u112 112),Z406,Z406⟩,Z1248,Z2253,Z3595⟩,⟨Z630,(R (R Z1496 u95 95) u125 125),Z2623,Z3847⟩,⟨(R u82 (R u65 Z859 65) 82),Z1770,(R u127 Z2841 127),Z3953⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4057,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1126,Z2093,Z3335⟩,⟨⟨Z462,Z4159,Z462,Z462⟩,(R u18 Z1306 18),(R u109 Z2320 109),Z3641⟩,⟨Z692,Z1525,Z2679,Z3895⟩,⟨Z934,(R u98 Z1826 98),(R Z2910 u128 128),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3999 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z986 18),(R u34 Z1910 34),(R u124 Z2994 124)⟩,⟨⟨Z309,(R Z4085 u112 112),Z309,Z309⟩,Z1191,(R u98 Z2160 98),Z3458⟩,⟨Z536,(R u92 Z1423 92),Z2375,Z3759⟩,⟨Z780,Z1552,(R Z2747 u125 125),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4022 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1048,(R (R Z1979 u47 47) u55 55),(R u124 Z3111 124)⟩,⟨⟨Z375,Z4116,Z375,Z375⟩,Z1222,(R Z2219 u123 123),Z3525⟩,⟨(R Z591 u28 28),Z1447,(R u34 (R u18 Z2557 18) 34),Z3808⟩,⟨Z797,(R u34 (R Z1729 u2 2) 34),Z2787,Z3937⟩⟩,⟨⟨⟨Z194,Z4042,Z194,Z194⟩,(R u18 Z1089 18),Z2028,(R Z3228 u125 125)⟩,⟨⟨(R u1 Z423 1),Z4144,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1267,(R u124 Z2265 124),Z3614⟩,⟨(R u109 Z651 109),Z1501,Z2633,Z3854⟩,⟨(R u18 (R Z900 u2 2) 18),Z1792,(R Z2855 u103 103),Z3958⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4061,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1153 u31 31) u55 55),(R u109 Z2103 109),Z3351⟩,⟨⟨Z489,Z4166,Z489,Z489⟩,(R u82 Z1322 82),(R (R u109 Z2326 109) u125 125),Z3665⟩,⟨Z701,Z1529,(R u124 Z2690 124),Z3899⟩,⟨Z949,(R u98 Z1836 98),(R u59 Z2916 59),(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),(R u34 Z1918 34),(R u124 Z3003 124)⟩,⟨⟨Z317,Z4097,Z317,Z317⟩,Z1199,(R u59 Z2178 59),Z3464⟩,⟨Z547,(R u124 (R u92 Z1427 92) 124),(R (R Z2456 u47 47) u64 64),Z3764⟩,⟨Z784,(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z2752 u125 125),Z3923⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4027,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1057,Z2011,(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨Z388,Z4120,Z388,Z388⟩,Z1226,Z2223,Z3543⟩,⟨(R u92 Z610 92),(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨Z820,(R u98 Z1739 98),Z2794,Z3943⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4046,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1108 82),Z2053,Z3317⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1277,(R u109 Z2304 109),Z3618⟩,⟨(R u109 Z663 109),Z1507,(R Z2642 u123 123),Z3861⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),(R (R Z2883 u55 55) u64 64),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z275,(R Z4067 u103 103),Z275,Z275⟩,(R Z1176 u95 95),Z2117,Z3395⟩,⟨(R Z510 u66 66),(R u92 (R u82 Z1329 82) 92),Z2341,Z3684⟩,⟨Z719,Z1534,Z2706,Z3903⟩,⟨Z960,(R u98 Z1840 98),Z2947,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4011,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u92 (R u82 Z1010 82) 92),(R u98 Z1937 98),Z3016⟩,⟨⟨Z329,(R Z4106 u103 103),Z329,Z329⟩,Z1211,(R Z2192 u47 47),Z3489⟩,⟨(R Z559 u79 79),(R u92 Z1432 92),(R Z2461 u64 64),Z3774⟩,⟨Z789,(R (R Z1656 u95 95) u128 128),Z2757,(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z139,Z4031,Z139,Z139⟩,Z1064,Z2016,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z402,(R Z4134 u112 112),Z402,Z402⟩,Z1234,Z2236,Z3579⟩,⟨Z620,Z1481,(R u59 Z2602 59),Z3830⟩,⟨(R (R Z828 u79 79) u112 112),Z1746,Z2804,Z3947⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4051,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1115 82),(R (R Z2061 u103 103) u112 112),Z3325⟩,⟨⟨(R u65 Z450 65),Z4154,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1286,(R u109 Z2311 109),Z3633⟩,⟨Z677,Z1513,Z2647,Z3874⟩,⟨(R u82 Z914 82),(R u34 Z1810 34),(R Z2906 u128 128),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z287,Z4072,Z287,Z287⟩,(R Z1180 u95 95),(R u34 Z2135 34),Z3427⟩,⟨Z518,(R u59 Z1361 59),Z2345,Z3716⟩,⟨Z735,Z1539,(R (R Z2724 u55 55) u61 61),(R Z3909 u112 112)⟩,⟨Z964,(R Z1874 u45 45),(R (R Z2960 u123 123) u125 125),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3994 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z974 18),(R u109 Z1898 109),Z2972⟩,⟨⟨(R Z298 u66 66),Z4078,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1187,(R u98 Z2152 98),Z3447⟩,⟨Z529,Z1381,(R u109 Z2364 109),Z3745⟩,⟨Z777,Z1546,Z2732,Z3915⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4018,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,(R u98 Z1948 98),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z357,(R Z4111 u103 103),Z357,Z357⟩,Z1216,Z2211,Z3498⟩,⟨(R Z586 u28 28),(R u124 (R u92 Z1439 92) 124),(R Z2538 u97 97),Z3801⟩,⟨Z794,(R u34 Z1715 34),Z2781,Z3934⟩⟩,⟨⟨⟨Z184,(R Z4038 u103 103),Z184,Z184⟩,Z1074,Z2021,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z408 1),(R Z4140 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1254,(R u124 Z2257 124),Z3596⟩,⟨Z632,(R (R Z1497 u95 95) u125 125),Z2626,Z3848⟩,⟨(R u82 (R u65 Z862 65) 82),Z1780,(R u127 Z2843 127),Z3955⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4058,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1129,Z2094,Z3337⟩,⟨⟨Z471,Z4161,Z471,Z471⟩,(R Z1311 u28 28),(R (R u109 Z2323 109) u125 125),Z3644⟩,⟨Z694,Z1526,Z2680,Z3896⟩,⟨Z935,(R u98 Z1827 98),(R Z2911 u128 128),(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4000 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z997 82),(R u34 Z1911 34),(R u124 Z2995 124)⟩,⟨⟨Z310,Z4091,Z310,Z310⟩,Z1192,(R u98 Z2161 98),Z3460⟩,⟨Z541,(R u124 (R u92 Z1424 92) 124),(R Z2381 u112 112),Z3761⟩,⟨Z781,Z1606,(R Z2748 u125 125),Z3920⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4023,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,(R (R Z1982 u47 47) u55 55),(R u124 (R u92 Z3112 92) 124)⟩,⟨⟨Z377,Z4117,Z377,Z377⟩,Z1223,(R Z2220 u123 123),Z3536⟩,⟨(R u92 Z594 92),Z1455,(R u34 (R u18 Z2560 18) 34),Z3809⟩,⟨Z814,(R u98 Z1735 98),Z2788,Z3939⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4043,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1094 18),Z2029,(R Z3229 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4145,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1268,(R u124 Z2269 124),Z3615⟩,⟨Z652,Z1503,Z2636,Z3855⟩,⟨(R u82 Z902 82),(R (R Z1794 u97 97) u103 103),Z2859,Z3960⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4062,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1154 u31 31) u55 55),Z2106,Z3359⟩,⟨Z497,(R u82 Z1323 82),(R (R u109 Z2327 109) u125 125),Z3670⟩,⟨Z702,Z1530,(R u124 Z2691 124),Z3900⟩,⟨Z950,(R u98 Z1837 98),(R u59 Z2927 59),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4008,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u92 (R u82 Z1007 82) 92),(R u34 Z1922 34),(R u124 Z3004 124)⟩,⟨⟨Z318,Z4101,Z318,Z318⟩,Z1200,Z2179,Z3465⟩,⟨Z548,(R u92 Z1428 92),(R (R Z2458 u47 47) u64 64),Z3765⟩,⟨Z785,(R (R Z1630 u31 31) u64 64),Z2753,Z3924⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1058,Z2013,Z3177⟩,⟨⟨Z393,Z4121,Z393,Z393⟩,Z1227,Z2224,Z3568⟩,⟨Z613,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3826⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1740 98),Z2795,Z3944⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4047,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),Z2056,Z3318⟩,⟨⟨(R u65 Z446 65),Z4151,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1280,(R u109 Z2306 109),Z3619⟩,⟨(R u109 Z664 109),Z1509,(R Z2644 u123 123),Z3866⟩,⟨(R u82 Z909 82),(R u34 Z1801 34),(R (R Z2884 u55 55) u64 64),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z276,Z4068,Z276,Z276⟩,(R Z1177 u95 95),(R u34 Z2128 34),Z3397⟩,⟨Z512,(R u82 Z1332 82),Z2342,Z3686⟩,⟨Z720,Z1535,Z2710,Z3904⟩,⟨Z961,(R u98 Z1841 98),Z2948,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4012,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u92 (R u82 Z1011 82) 92),(R u98 Z1938 98),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z332,(R Z4107 u103 103),Z332,Z332⟩,Z1212,Z2197,Z3491⟩,⟨(R Z560 u79 79),(R u124 (R u92 Z1433 92) 124),Z2488,Z3793⟩,⟨Z790,(R u34 (R u1 Z1663 1) 34),Z2767,Z3929⟩⟩,⟨⟨⟨Z146,Z4033,Z146,Z146⟩,Z1065,Z2017,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z403,(R Z4135 u112 112),Z403,Z403⟩,Z1235,Z2241,Z3589⟩,⟨Z621,Z1490,(R u59 Z2603 59),Z3831⟩,⟨(R u18 (R u1 Z833 1) 18),Z1751,Z2805,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4053 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1119 82),(R (R Z2062 u103 103) u112 112),Z3327⟩,⟨⟨(R u65 Z452 65),Z4155,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1288,(R u109 Z2313 109),Z3635⟩,⟨Z680,Z1515,Z2653,Z3875⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1812 34),(R Z2907 u128 128),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨Z288,Z4073,Z288,Z288⟩,(R Z1181 u95 95),(R u34 Z2137 34),Z3434⟩,⟨Z519,(R (R Z1362 u28 28) u31 31),(R Z2354 u45 45),Z3724⟩,⟨(R (R Z747 u31 31) u47 47),Z1540,(R (R Z2726 u55 55) u61 61),Z3910⟩,⟨Z965,(R Z1877 u45 45),(R (R Z2961 u123 123) u125 125),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3995,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z982 18),(R (R Z1901 u97 97) u103 103),(R Z2989 u60 60)⟩,⟨⟨Z300,(R Z4079 u103 103),Z300,Z300⟩,Z1189,(R u98 Z2154 98),Z3452⟩,⟨Z530,(R (R Z1393 u95 95) u123 123),(R u109 Z2365 109),Z3756⟩,⟨Z778,Z1547,Z2733,Z3917⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4019,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1039,(R u98 Z1949 98),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z362,(R Z4113 u103 103),Z362,Z362⟩,Z1217,Z2214,Z3506⟩,⟨(R Z588 u28 28),(R u124 (R u92 Z1440 92) 124),(R Z2539 u97 97),Z3803⟩,⟨Z795,(R u34 Z1716 34),Z2782,Z3935⟩⟩,⟨⟨⟨Z185,Z4039,Z185,Z185⟩,Z1076,Z2025,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4141,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1262,Z2258,Z3602⟩,⟨(R Z643 u45 45),(R (R Z1499 u95 95) u125 125),Z2627,Z3849⟩,⟨(R u82 (R u65 Z864 65) 82),Z1781,(R u127 Z2847 127),Z3956⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4059,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1132,(R u109 Z2096 109),Z3339⟩,⟨⟨Z472,Z4162,Z472,Z472⟩,(R u92 (R u82 Z1316 82) 92),(R u109 Z2324 109),Z3651⟩,⟨Z695,Z1527,(R u124 Z2681 124),(R Z3897 u79 79)⟩,⟨Z941,(R u98 Z1828 98),Z2912,(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4003,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u92 (R u82 Z998 82) 92),(R u34 Z1916 34),Z2997⟩,⟨⟨Z315,Z4093,Z315,Z315⟩,Z1196,Z2166,Z3462⟩,⟨Z542,(R u92 Z1425 92),(R u127 (R u109 Z2420 109) 127),Z3762⟩,⟨Z782,(R (R Z1627 u28 28) u31 31),(R Z2750 u125 125),Z3921⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4025 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1052,(R (R Z1983 u47 47) u55 55),(R u124 (R u92 Z3113 92) 124)⟩,⟨⟨Z378,Z4118,Z378,Z378⟩,Z1224,(R Z2221 u123 123),Z3540⟩,⟨(R u92 Z603 92),(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨Z815,(R u98 Z1736 98),Z2789,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4044,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1103 82),Z2031,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z440 65),Z4146,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1273,(R Z2271 u112 112),Z3616⟩,⟨(R u109 Z653 109),Z1504,Z2639,Z3856⟩,⟨(R u82 Z903 82),(R (R Z1795 u97 97) u103 103),(R (R Z2880 u55 55) u64 64),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4064,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1155 u31 31) u55 55),(R u109 Z2109 109),Z3373⟩,⟨Z498,(R u92 (R u82 Z1325 82) 92),(R (R u109 Z2328 109) u125 125),Z3680⟩,⟨Z703,Z1532,Z2696,Z3901⟩,⟨Z952,(R u98 Z1838 98),(R Z2937 u61 61),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4009,Z88,Z88⟩,(R u82 Z1008 82),(R u98 Z1932 98),(R u124 Z3007 124)⟩,⟨⟨Z319,(R Z4103 u103 103),Z319,Z319⟩,Z1202,(R u59 Z2180 59),Z3467⟩,⟨Z554,(R u124 (R u92 Z1429 92) 124),(R (R Z2459 u47 47) u64 64),Z3767⟩,⟨Z786,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2755,Z3925⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4029,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1059,Z2014,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z400,Z4123,Z400,Z400⟩,Z1228,Z2228,Z3572⟩,⟨Z618,Z1478,(R u98 (R u82 Z2587 82) 98),Z3827⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1742 98),Z2799,Z3945⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4049,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),(R (R Z2058 u103 103) u112 112),Z3321⟩,⟨⟨(R u65 Z447 65),Z4152,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1282,(R u109 Z2307 109),Z3620⟩,⟨(R Z665 u79 79),Z1510,(R Z2645 u123 123),Z3868⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),Z2886,(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z277,(R Z4070 u112 112),Z277,Z277⟩,Z1178,(R u34 Z2131 34),Z3399⟩,⟨Z513,Z1341,Z2343,Z3688⟩,⟨Z721,Z1536,(R (R Z2721 u55 55) u61 61),(R Z3906 u103 103)⟩,⟨Z962,Z1852,Z2958,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4015,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1012 82),(R u98 Z1942 98),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4108 u103 103),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1213,Z2198,Z3493⟩,⟨Z565,(R u124 (R u92 Z1436 92) 124),Z2512,Z3794⟩,⟨Z791,(R u34 (R u1 Z1666 1) 34),Z2768,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z158,Z4034,Z158,Z158⟩,Z1069,Z2018,Z3221⟩,⟨⟨Z404,(R Z4136 u112 112),Z404,Z404⟩,Z1236,(R Z2247 u60 60),Z3591⟩,⟨Z624,(R Z1494 u95 95),(R u59 Z2609 59),Z3832⟩,⟨(R u18 (R u1 Z836 1) 18),Z1763,(R u127 Z2834 127),Z3950⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4054,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1120 82),Z2064,Z3328⟩,⟨⟨Z455,Z4157,Z455,Z455⟩,(R u18 Z1297 18),(R u109 Z2315 109),Z3637⟩,⟨Z681,Z1516,(R Z2671 u60 60),Z3879⟩,⟨Z917,(R u34 Z1813 34),Z2908,(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z289,Z4074,Z289,Z289⟩,Z1182,(R u98 Z2145 98),Z3439⟩,⟨Z522,(R u92 Z1369 92),(R u109 Z2361 109),Z3725⟩,⟨(R (R Z748 u31 31) u47 47),Z1541,Z2727,Z3911⟩,⟨Z966,(R u109 Z1886 109),(R (R Z2964 u123 123) u125 125),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3996,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z983 18),Z1905,(R u124 Z2992 124)⟩,⟨⟨Z308,Z4081,Z308,Z308⟩,Z1190,(R u98 Z2157 98),Z3456⟩,⟨Z531,(R u92 Z1421 92),Z2374,Z3758⟩,⟨Z779,Z1548,Z2739,Z3918⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4020,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1044,(R u98 Z1950 98),(R (R u59 Z3042 59) u60 60)⟩,⟨⟨Z369,(R Z4115 u112 112),Z369,Z369⟩,Z1218,(R Z2217 u123 123),Z3521⟩,⟨(R Z590 u28 28),(R u92 Z1441 92),(R u34 (R u18 Z2551 18) 34),Z3806⟩,⟨Z796,(R u34 Z1720 34),Z2783,Z3936⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4041 u112 112),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1087 18),Z2026,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4142,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1265,(R u124 Z2259 124),Z3613⟩,⟨Z650,Z1500,Z2632,Z3852⟩,⟨(R u82 (R u65 Z866 65) 82),Z1782,(R u127 Z2850 127),Z3957⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4060,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1151 u31 31) u55 55),(R u109 Z2102 109),Z3341⟩,⟨⟨Z486,Z4164,Z486,Z486⟩,(R u82 Z1319 82),(R (R u109 Z2325 109) u125 125),Z3661⟩,⟨Z697,Z1528,(R u124 Z2682 124),Z3898⟩,⟨Z948,(R u98 Z1829 98),(R u59 Z2914 59),(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4005,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z999 82),(R u34 Z1917 34),Z2998⟩,⟨⟨Z316,Z4095,Z316,Z316⟩,Z1197,Z2170,Z3463⟩,⟨Z546,(R u92 Z1426 92),Z2446,Z3763⟩,⟨Z783,(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z2751 u125 125),Z3922⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4026,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1053,(R (R Z1984 u47 47) u55 55),(R u124 (R u92 Z3117 92) 124)⟩,⟨⟨Z381,Z4119,Z381,Z381⟩,Z1225,(R Z2222 u123 123),Z3542⟩,⟨(R u92 Z605 92),(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3816⟩,⟨Z817,(R u98 Z1737 98),Z2793,Z3941⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4045,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),Z2034,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4147,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1274,(R u109 Z2303 109),Z3617⟩,⟨(R u109 Z654 109),Z1506,(R Z2641 u123 123),Z3857⟩,⟨(R u82 Z906 82),Z1799,(R (R Z2881 u55 55) u64 64),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4065,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1161,(R Z2114 u97 97),Z3380⟩,⟨(R Z509 u66 66),(R u92 (R u82 Z1328 82) 92),Z2329,Z3682⟩,⟨Z718,Z1533,Z2700,Z3902⟩,⟨Z953,(R u98 Z1839 98),Z2946,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4010,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),(R u98 Z1936 98),Z3010⟩,⟨⟨Z320,(R (R Z4105 u103 103) u112 112),Z320,Z320⟩,Z1210,(R u59 Z2190 59),Z3488⟩,⟨Z558,(R u124 (R u92 Z1430 92) 124),(R (R Z2460 u47 47) u64 64),Z3773⟩,⟨Z787,(R u92 Z1649 92),Z2756,Z3926⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4030,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1063,Z2015,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z401,(R Z4133 u112 112),Z401,Z401⟩,Z1230,Z2230,Z3575⟩,⟨Z619,Z1479,Z2594,Z3829⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2802,Z3946⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4050,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1114 82),(R (R Z2059 u103 103) u112 112),Z3323⟩,⟨⟨(R u65 Z449 65),Z4153,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1285,(R u109 Z2309 109),Z3632⟩,⟨Z671,Z1512,(R Z2646 u123 123),Z3873⟩,⟨(R u82 Z912 82),(R u34 Z1803 34),Z2898,(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z281,Z4071,Z281,Z281⟩,(R Z1179 u95 95),(R u34 Z2132 34),Z3422⟩,⟨Z517,(R u59 Z1356 59),Z2344,Z3690⟩,⟨Z722,Z1538,(R (R Z2722 u55 55) u61 61),Z3907⟩,⟨Z963,Z1868,(R (R Z2959 u123 123) u125 125),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4016,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,(R u98 Z1943 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4109 u103 103),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1214,Z2200,Z3495⟩,⟨Z569,(R u92 Z1437 92),Z2525,Z3799⟩,⟨Z792,(R u34 (R u1 Z1669 1) 34),Z2776,Z3932⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4035,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1070,Z2019,Z3223⟩,⟨⟨Z405,(R Z4137 u112 112),Z405,Z405⟩,Z1242,(R u124 Z2252 124),Z3594⟩,⟨Z626,(R (R Z1495 u95 95) u125 125),(R u59 Z2614 59),Z3841⟩,⟨(R u18 (R u1 Z840 1) 18),Z1764,(R u127 Z2837 127),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4056 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1121 82),(R u109 Z2091 109),Z3333⟩,⟨⟨Z459,Z4158,Z459,Z459⟩,(R u18 Z1305 18),(R u109 Z2317 109),Z3639⟩,⟨Z690,Z1519,(R u124 Z2678 124),Z3881⟩,⟨Z922,(R u34 Z1815 34),(R Z2909 u128 128),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z293,Z4075,Z293,Z293⟩,Z1184,(R u98 Z2148 98),Z3445⟩,⟨Z524,(R u92 Z1370 92),(R u109 Z2362 109),Z3726⟩,⟨(R (R Z749 u31 31) u47 47),Z1542,Z2729,Z3912⟩,⟨Z967,(R u109 Z1887 109),Z2965,Z3991⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
