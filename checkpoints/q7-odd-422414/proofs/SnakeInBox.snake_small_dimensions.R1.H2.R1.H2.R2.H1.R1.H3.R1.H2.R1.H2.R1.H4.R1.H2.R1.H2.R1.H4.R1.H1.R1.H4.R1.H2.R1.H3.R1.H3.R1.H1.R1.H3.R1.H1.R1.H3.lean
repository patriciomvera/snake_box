import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155659) (lf 1876149) (lf 114912858316945) (lf 3424567)) (node (lf 96216999387271) (lf 1360113478899417126) (lf 136903761928345) (lf 9664413712)) (node (lf 87421443301523) (lf 1396146124410372118) (lf 66528037642343) (lf 16107462768)) (node (lf 8117414157133615939732) (lf 127008023044231) (lf 16712114361) (lf 126458870415456))) (node (node (lf 10134610055) (lf 127005338427527) (lf 133604958691475) (lf 3440975)) (node (lf 82209907429036952849072136) (lf 35737416622097) (lf 53332555767837) (lf 123155503644696)) (node (lf 6715326495144419672198) (lf 66524816023577) (lf 130307900137643) (lf 131953610063926)) (node (lf 18144022470681) (lf 15638143177) (lf 8389566557) (lf 136355548954736))) (node (node (lf 1138699) (lf 11879653513) (lf 1540279456911474710) (lf 3539297)) (node (lf 3422773267) (lf 92487031319405306755432466) (lf 123709890961569) (lf 126454307012636)) (node (lf 7969822190145161576584) (lf 68723839311925) (lf 1080994217999302828) (lf 15435874368)) (node (lf 35736342700049) (lf 15906480331) (lf 3350935) (lf 35736342700049))) (node (node (lf 918828891648401546) (lf 4094009387) (lf 53332287332377) (lf 3375481)) (node (lf 99516339658901) (lf 4094074901) (lf 1876195) (lf 133051511095326)) (node (lf 837756402579759242) (lf 11953940565911115726914) (lf 134156727894194) (lf 13825441870)) (node (lf 352291) (lf 114912858300559) (lf 3522847) (lf 352291)))) (node (node (node (lf 1335431) (lf 56628003282983) (lf 132506252353743) (lf 3350935)) (node (lf 113811198713999) (lf 97318524510375) (lf 6241869851) (lf 136349106503696)) (node (lf 100615985504407) (lf 101167352037526) (lf 108807751456828358694338600) (lf 11677466670)) (node (lf 1302559) (lf 7047028807) (lf 16711884985) (lf 15033401440))) (node (node (lf 13355901063) (lf 8486322021408760414342) (lf 14564368595) (lf 3359063)) (node (lf 114908697059465) (lf 62126769446953) (lf 123709890928797) (lf 128653061865496)) (node (lf 7896026205551489900678) (lf 136901614297257) (lf 129758144315562) (lf 12482986042)) (node (lf 18144022437905) (lf 99740291233316286277107722) (lf 8389369917) (lf 16644014200))) (node (node (lf 2885902347) (lf 1400875) (lf 118211661586583) (lf 3457383)) (node (lf 10403094675) (lf 133603213615283) (lf 15101272225) (lf 10940039198)) (node (lf 50029859659787) (lf 103916399665309) (lf 1657386792527724592) (lf 16643981376)) (node (lf 88521357631641) (lf 14027432077) (lf 3547567) (lf 88521357631641))) (node (node (lf 25840603766799) (lf 11879686315) (lf 123709622509781) (lf 3187075)) (node (lf 954862087519248530) (lf 16443154611) (lf 1892455) (lf 12215148598)) (node (lf 103914386186389) (lf 1745101) (lf 112434676543674628493180980) (lf 131955757547606)) (node (lf 1400995) (lf 114363102445710) (lf 3309861) (lf 1400995)))) (node (node (node (lf 89070240874630) (lf 100617059377319) (lf 132505178579089) (lf 3506497)) (node (lf 96217938911367) (lf 792729753094504590) (lf 12765561280206010400794) (lf 10200834072)) (node (lf 118209782161559) (lf 31339772813337) (lf 132506789404841) (lf 11677958190)) (node (lf 1288046537603203086) (lf 5973286921) (lf 1024091) (lf 16107044965))) (node (node (lf 92918464454791) (lf 3825606697) (lf 14832836821) (lf 3359067)) (node (lf 6493974569610265067656) (lf 97318524493969) (lf 123160135041180) (lf 86871887822876)) (node (lf 84628054252200188107210760) (lf 1531963) (lf 68727060930667) (lf 136351925076026)) (node (lf 53328528793617) (lf 113263389532298) (lf 1974497) (lf 53328528793617))) (node (node (lf 11476787339) (lf 129205167038635) (lf 118211594469526) (lf 3375473)) (node (lf 12013723795) (lf 133602945163411) (lf 106994141370980030466244642) (lf 113260301500446)) (node (lf 87421711769739) (lf 103916332482716) (lf 16175145169) (lf 117661569302606)) (node (lf 123705863954585) (lf 1695823) (lf 3424537) (lf 123705863954585))) (node (node (lf 43432789794827) (lf 12685025453) (lf 136904298930391) (lf 85771570872336)) (node (lf 30238247673875) (lf 12685058197) (lf 1612345298024710182) (lf 13825064995)) (node (lf 121508719730843) (lf 118211393167559) (lf 1117027413064843444) (lf 827482)) (node (lf 1384611) (lf 53331750412361) (lf 3359023) (lf 1384611)))) (node (node (node (lf 9597689991) (lf 127005875314855) (lf 8855446076609772716176) (lf 3293509)) (node (lf 6420178585566483398790) (lf 96218677297294) (lf 68725987057755) (lf 10201071640)) (node (lf 100615985488007) (lf 31339772715033) (lf 9150634525732254580904) (lf 117659958689846)) (node (lf 87971601793166) (lf 13490512009) (lf 876635) (lf 136354877866086))) (node (node (lf 110511187435657) (lf 12416524455) (lf 14832803989) (lf 3440993)) (node (lf 7674638256168252850312) (lf 132503030800529) (lf 1585320401323098144) (lf 10469720092)) (node (lf 6789122479188201341064) (lf 103366643826842) (lf 132507057873069) (lf 737344)) (node (lf 53328528777241) (lf 6241755211) (lf 3227907) (lf 53328528777241))) (node (node (lf 13624500363) (lf 129205167022219) (lf 66526963769431) (lf 3506545)) (node (lf 14161436819) (lf 3825639475) (lf 827491) (lf 15369224222)) (node (lf 102815008776339) (lf 1441187618913386528) (lf 7852679219) (lf 15369617486)) (node (lf 123705863938193) (lf 1504246261309063182) (lf 3408159) (lf 123705863938193))) (node (node (lf 87420906365067) (lf 15906349229) (lf 136903762043033) (lf 100065222246416)) (node (lf 47832447000599) (lf 1499191) (lf 127558852821158) (lf 15033720928)) (node (lf 121508719730837) (lf 118210990497927) (lf 1693419988130136120) (lf 16107044954)) (node (lf 1482921) (lf 62128917192781) (lf 3522863) (lf 1482921))))) (node (node (node (node (lf 9518817198302440800262) (lf 1026919682631073954) (lf 123709085573321) (lf 3473719)) (node (lf 113809185431687) (lf 1360113478899417102) (lf 9150593986187708924056) (lf 123154966773776)) (node (lf 100615582834835) (lf 100617327796375) (lf 62129454243881) (lf 16644333688)) (node (lf 8117414157133615939724) (lf 963883583378350214) (lf 136905641107641) (lf 128657893703776))) (node (node (lf 11208351879) (lf 127005875298439) (lf 133605092909203) (lf 3457359)) (node (lf 97316511015053) (lf 62126769446959) (lf 68725987057741) (lf 10201374744)) (node (lf 7895918115861830975622) (lf 101717107974297) (lf 129207851638955) (lf 136351656640566)) (node (lf 18144022470673) (lf 8560262142083443769480) (lf 8389566525) (lf 16107143280))) (node (node (lf 1812062219) (lf 15637815465) (lf 1540279456911376406) (lf 3342691)) (node (lf 5570256915) (lf 102816619602099) (lf 15101305041) (lf 128653330300956)) (node (lf 7969822190145161560200) (lf 35738221912093) (lf 1974385) (lf 15704342592)) (node (lf 53328528744465) (lf 13758980237) (lf 3449251) (lf 53328528744465))) (node (node (lf 918828892453707914) (lf 7315234859) (lf 66526963769417) (lf 3424633)) (node (lf 117108525703317) (lf 12416622771) (lf 1908965) (lf 136350046027806)) (node (lf 837756402512576650) (lf 1679561) (lf 134156727763122) (lf 14362034262)) (node (lf 417827) (lf 113813078204559) (lf 3178789) (lf 417827)))) (node (node (node (lf 1204363) (lf 56628540153895) (lf 123709085573265) (lf 3375425)) (node (lf 96217938911371) (lf 97318524510351) (lf 6107586635) (lf 9664692240)) (node (lf 118208171548823) (lf 100617260679318) (lf 108807751488355205353373736) (lf 11677679662)) (node (lf 1288047087694594070) (lf 4899528713) (lf 1121530463204868280) (lf 15435874405))) (node (node (lf 13356032135) (lf 1384489) (lf 14832804051) (lf 3424599)) (node (lf 114909770817679) (lf 62126769446929) (lf 123709890863261) (lf 131951596797976)) (node (lf 7896026205551422750854) (lf 136901614297241) (lf 1062978719843958954) (lf 123157785346106)) (node (lf 35736342749209) (lf 129206509478091) (lf 68727329366077) (lf 35736342749209))) (node (node (lf 11476770955) (lf 90068884532266470469812234) (lf 118761685926086) (lf 3506535)) (node (lf 12013707411) (lf 133602810945683) (lf 15101206689) (lf 100066161770526)) (node (lf 50031738740763) (lf 103916399599773) (lf 1657386792259289136) (lf 1015872)) (node (lf 88521357631633) (lf 15906611405) (lf 3383707) (lf 88521357631633))) (node (node (lf 43432789811215) (lf 12684992683) (lf 136903762043093) (lf 3416479)) (node (lf 954862087519273109) (lf 12685090997) (lf 1612345848116297798) (lf 12483584058)) (node (lf 121506572230805) (lf 125358554317000) (lf 136905641320661) (lf 136353804124246)) (node (lf 1466531) (lf 113813011087502) (lf 3326245) (lf 1466531)))) (node (node (node (lf 1006706695) (lf 96218610196615) (lf 123709085524113) (lf 3522881)) (node (lf 113810124955783) (lf 96768768688294) (lf 1810525) (lf 10939990040)) (node (lf 100615985488019) (lf 35737953558569) (lf 136904835915977) (lf 102266795671606)) (node (lf 88521357615255) (lf 14027399367) (lf 1024059) (lf 1015909))) (node (node (lf 110510650499207) (lf 3288670217) (lf 16443449557) (lf 3391835)) (node (lf 7674566190327676371080) (lf 132503030849705) (lf 121510263619740) (lf 10940022812)) (node (lf 101715094462601) (lf 103916399648939) (lf 68727060930637) (lf 12483264570)) (node (lf 53330676293663) (lf 128656552321162) (lf 16644964576) (lf 53330676293663))) (node (node (lf 13624270987) (lf 102816082649227) (lf 1777753) (lf 3441009)) (node (lf 14161207443) (lf 133603213598867) (lf 133606435250403) (lf 117658348077086)) (node (lf 102815008792731) (lf 103915929829532) (lf 16175145137) (lf 13825163342)) (node (lf 123705863954577) (lf 44535523139655) (lf 3522841) (lf 123705863954577))) (node (node (lf 25840603750407) (lf 11879686285) (lf 123709622509721) (lf 86871082516496)) (node (lf 30238650343447) (lf 16443220149) (lf 128108608413863) (lf 13825761358)) (node (lf 103914654638229) (lf 127007486189767) (lf 2039929) (lf 1876058)) (node (lf 1417379) (lf 62128917192783) (lf 3440943) (lf 1417379)))) (node (node (node (lf 10134560903) (lf 127004935774343) (lf 1728595) (lf 3342661)) (node (lf 7600842263877932630150) (lf 1450033) (lf 53332555816989) (lf 113259898847256)) (node (lf 118208171532423) (lf 66524279136281) (lf 9150666052578913616040) (lf 12214550582)) (node (lf 87971601760398) (lf 14564335817) (lf 876603) (lf 15436054630))) (node (node (lf 110512261243017) (lf 11342766217) (lf 16443416725) (lf 3473761)) (node (lf 7674638256168252833928) (lf 1080961229026328744) (lf 1585320401323032608) (lf 123155772080156)) (node (lf 7969714099905612644488) (lf 103366643761306) (lf 130307900154029) (lf 15033172032)) (node (lf 35736342732817) (lf 7315628109) (lf 3285391) (lf 35736342732817))) (node (node (lf 86321394720907) (lf 6862972516324592599178) (lf 53332287348761) (lf 3539313)) (node (lf 7748434236364146507923) (lf 4094074931) (lf 860261) (lf 126454441230366)) (node (lf 102815008776331) (lf 1441187618644951072) (lf 134706483716307) (lf 126457662455886)) (node (lf 123705863905425) (lf 1504246261309030414) (lf 3440927) (lf 123705863905425))) (node (node (lf 96216999387275) (lf 15906218125) (lf 123709622493337) (lf 102264245534736)) (node (lf 30238650327059) (lf 1396146674501828646) (lf 127558852591782) (lf 15436374118)) (node (lf 121508719730829) (lf 127008023109831) (lf 1693419987324829752) (lf 16241279066)) (node (lf 1876137) (lf 62128917192721) (lf 3277107) (lf 1876137))))) (node (node (node (node (lf 1138823) (lf 1368103) (lf 132505178595529) (lf 3506487)) (node (lf 96217938927759) (lf 1360113478899384334) (lf 6241869907) (lf 126453501706256)) (node (lf 118207768879251) (lf 101167352135846) (lf 66527500755017) (lf 1015843)) (node (lf 8117414155484147122316) (lf 1035941177416278150) (lf 16712016089) (lf 131956428636256))) (node (node (lf 13355835527) (lf 6715398561535624495238) (lf 117661972979858) (lf 3490127)) (node (lf 114908697059469) (lf 62125695688721) (lf 53332555702301) (lf 15369175064)) (node (lf 7896026205551489900690) (lf 136901614297269) (lf 129758144512202) (lf 12214829110)) (node (lf 35736342749213) (lf 1663051) (lf 8389501021) (lf 136355683172466))) (node (node (lf 2885804043) (lf 12416524425) (lf 1540278906820018198) (lf 3359079)) (node (lf 5570453523) (lf 133602945179827) (lf 15101304993) (lf 131951865233436)) (node (lf 1269787) (lf 68723839311917) (lf 1657386792527921232) (lf 16107044928)) (node (lf 53330676293657) (lf 14832771277) (lf 3482023) (lf 53330676293657))) (node (node (lf 1171471) (lf 4094042157) (lf 53332287234073) (lf 3449251)) (node (lf 117110136316053) (lf 12685058227) (lf 1941733) (lf 10604216350)) (node (lf 88521223397525) (lf 1745097) (lf 133605831098546) (lf 123159664394326)) (node (lf 811043) (lf 114363102478534) (lf 3227941) (lf 811043)))) (node (node (node (lf 1335435) (lf 56628540203047) (lf 132505178595473) (lf 3440961)) (node (lf 113810124955787) (lf 97318524477583) (lf 6107586587) (lf 85772107743256)) (node (lf 100615582834823) (lf 1515577) (lf 136905372803303) (lf 123156980039726)) (node (lf 1288047087694594062) (lf 7047094345) (lf 1024115) (lf 15436914790))) (node (node (lf 9740205152083657170950) (lf 3825541159) (lf 16443416787) (lf 3490135)) (node (lf 114908697043081) (lf 97318524526737) (lf 123160135106764) (lf 136349643374616)) (node (lf 1253401) (lf 1116994424628740264) (lf 129207784521898) (lf 128655343566906)) (node (lf 53328528793625) (lf 113813212455051) (lf 2040049) (lf 53328528793625))) (node (node (lf 13624254603) (lf 102816082665643) (lf 118761685926038) (lf 3539303)) (node (lf 14161191059) (lf 102816619585683) (lf 1013430876934635680) (lf 102265185058846)) (node (lf 85232590957988797898440714) (lf 103916332548268) (lf 132507057856721) (lf 737347)) (node (lf 123705863954589) (lf 15906480269) (lf 3326217) (lf 123705863954589))) (node (node (lf 43433863553039) (lf 11611234445) (lf 119311441764505) (lf 3383707)) (node (lf 1237015) (lf 12416622741) (lf 1612345848116297766) (lf 524323)) (node (lf 103914386186381) (lf 1630279) (lf 136905641320629) (lf 14362312790)) (node (lf 1859747) (lf 1712209) (lf 3162411) (lf 1859747)))) (node (node (node (lf 2617319431) (lf 127005338443943) (lf 132505178546321) (lf 3547567)) (node (lf 113811198697607) (lf 96768768688270) (lf 53332555817045) (lf 100065759117336)) (node (lf 118208171532435) (lf 35737953558553) (lf 136904835915945) (lf 12214337590)) (node (lf 720663361889681550) (lf 14564270279) (lf 942171) (lf 1876092))) (node (node (lf 110511187370119) (lf 7046897705) (lf 14564368533) (lf 3318163)) (node (lf 7674638247921714299016) (lf 132503030849681) (lf 1843297) (lf 10469507100)) (node (lf 119307817394325) (lf 102816351084699) (lf 68727060930605) (lf 13825065024)) (node (lf 18143888220177) (lf 128656686538890) (lf 3162371) (lf 18143888220177))) (node (node (lf 11476885643) (lf 129205167055019) (lf 53332287348821) (lf 3457393)) (node (lf 12013756563) (lf 6863008549520194945170) (lf 1053968771944571042) (lf 10603937822)) (node (lf 102814874558611) (lf 1441187618913452080) (lf 1085497268139327664) (lf 123159127523406)) (node (lf 88521223381137) (lf 43435743043599) (lf 3244315) (lf 88521223381137))) (node (node (lf 43432789794823) (lf 15906250925) (lf 136903762043081) (lf 10939924496)) (node (lf 47830836387863) (lf 16443154581) (lf 127008828350631) (lf 737315)) (node (lf 121508719763613) (lf 113812943986823) (lf 1693419988130267224) (lf 15435874394)) (node (lf 1482915) (lf 53331750412305) (lf 3457327) (lf 1482915)))) (node (node (node (lf 11208302727) (lf 100617059360903) (lf 133605092925651) (lf 3162443)) (node (lf 7600842271574514024582) (lf 35737416622125) (lf 68725718605853) (lf 117657945423896)) (node (lf 118209782210711) (lf 35737953542169) (lf 1925227) (lf 123157516910646)) (node (lf 87421510402190) (lf 15638077641) (lf 745531) (lf 136355146301546))) (node (node (lf 900812294115631238) (lf 15637749927) (lf 1761367) (lf 3490145)) (node (lf 1812111379) (lf 1080961228892078224) (lf 1585320401054597152) (lf 10469810204)) (node (lf 7969822190145161576596) (lf 102816283967642) (lf 1080994218402152652) (lf 827456)) (node (lf 53328528777233) (lf 14027432139) (lf 3293443) (lf 53328528777233))) (node (node (lf 95118293082253) (lf 8633859947400709554314) (lf 66526426882073) (lf 3309941)) (node (lf 86321931657363) (lf 7852171315) (lf 893029) (lf 128653464518686)) (node (lf 711654513434574986) (lf 614467) (lf 133605898215603) (lf 131955220676686)) (node (lf 1008894837687255184) (lf 1504245711217672206) (lf 3473695) (lf 1008894837687255184))) (node (node (lf 113809185431691) (lf 8707709976289488486540) (lf 136903762026649) (lf 9664200720)) (node (lf 30238650327047) (lf 1396146674501828630) (lf 127008761233574) (lf 15704809578)) (node (lf 6936696433977169445004) (lf 118211393151111) (lf 16712114409) (lf 16643981402)) (node (lf 1482925) (lf 123709085573325) (lf 3309875) (lf 1482925))))) (node (node (node (node (lf 1204359) (lf 30239724216359) (lf 114912858284177) (lf 3522871)) (node (lf 113810124972175) (lf 1360112928808026126) (lf 6241869899) (lf 131951059927056)) (node (lf 87421443301511) (lf 101167352135830) (lf 66527500754985) (lf 1335420)) (node (lf 8117414157133615890572) (lf 1035945575462789254) (lf 16712016057) (lf 136354475212896))) (node (node (lf 11208417415) (lf 8486285992611741450374) (lf 1744981) (lf 3539279)) (node (lf 97316511015049) (lf 35737416572945) (lf 68725987057693) (lf 126454038577176)) (node (lf 7896026202252887867526) (lf 101717107875993) (lf 129758144512170) (lf 12482773050)) (node (lf 53328528793629) (lf 58829979639883) (lf 8389500989) (lf 16241361010))) (node (node (lf 5033287691) (lf 15637881001) (lf 119311441748119) (lf 3424615)) (node (lf 10134659219) (lf 102816485367955) (lf 15101272273) (lf 10469998620)) (node (lf 50029859676187) (lf 68723839311901) (lf 1657386792527921200) (lf 16241279040)) (node (lf 53330676293649) (lf 15906513101) (lf 3514795) (lf 53330676293649))) (node (node (lf 25839664226315) (lf 7315365933) (lf 66526963769369) (lf 3539321)) (node (lf 954862087250813074) (lf 12148170901) (lf 2007269) (lf 12214255651)) (node (lf 103914654638235) (lf 1876169) (lf 2007157) (lf 126458199326806)) (node (lf 1368227) (lf 114363102478478) (lf 3260709) (lf 1368227)))) (node (node (node (lf 1335443) (lf 56628003266567) (lf 123709085556881) (lf 3473729)) (node (lf 113811198697611) (lf 96218744414351) (lf 6107521051) (lf 86871619387416)) (node (lf 118207768879239) (lf 35737953558581) (lf 132506789404873) (lf 131953073193006)) (node (lf 1288047087694561294) (lf 7047159881) (lf 1024107) (lf 15705350250))) (node (node (lf 84122371432583) (lf 2751782921) (lf 14295916693) (lf 3539287)) (node (lf 114910844690577) (lf 132503030849709) (lf 123160135106716) (lf 10201563160)) (node (lf 84628054252200188107210772) (lf 1116994424494424216) (lf 1941613) (lf 133053390143546)) (node (lf 35736342749201) (lf 129206509461643) (lf 2040033) (lf 35736342749201))) (node (node (lf 10403045515) (lf 129204361732267) (lf 118761685827734) (lf 3342697)) (node (lf 10403111059) (lf 133603213631667) (lf 1859683) (lf 10603724830)) (node (lf 87421711769747) (lf 103916332548252) (lf 16175177905) (lf 1015875)) (node (lf 88521357598865) (lf 8707854109071898132620) (lf 3457297) (lf 88521357598865))) (node (node (lf 25840603750411) (lf 15906218155) (lf 123709622509769) (lf 83572547584016)) (node (lf 17044108140563) (lf 16443187381) (lf 1612345848116068390) (lf 1335360)) (node (lf 121506572230797) (lf 56630687948871) (lf 134706483601589) (lf 15033172058)) (node (lf 10773348927599370633250) (lf 53331750412365) (lf 3244331) (lf 10773348927599370633250)))) (node (node (node (lf 2617434119) (lf 100616656707719) (lf 132506252353681) (lf 3178821)) (node (lf 113811198828687) (lf 96768768655502) (lf 53332555817037) (lf 102264782405656)) (node (lf 118209782145171) (lf 66524816023607) (lf 8855486620552901755048) (lf 113261912113206)) (node (lf 87971601793174) (lf 15638012103) (lf 942139) (lf 131956831289446))) (node (node (lf 92919001391241) (lf 11879653543) (lf 16443482325) (lf 3375457)) (node (lf 7674638256168252850316) (lf 132503030833297) (lf 1585320401323098192) (lf 113260167282716)) (node (lf 119309428072601) (lf 103366643826858) (lf 132507057873101) (lf 14362001472)) (node (lf 35736342732825) (lf 1679437) (lf 3187075) (lf 35736342732825))) (node (node (lf 13624369291) (lf 129204361715851) (lf 53332287348809) (lf 3482023)) (node (lf 14161240211) (lf 8929043885775664726162) (lf 1089997568963535010) (lf 123155906297886)) (node (lf 102814874558603) (lf 1441187618913452064) (lf 1990771) (lf 13825253454)) (node (lf 123705863938201) (lf 1504246261309063238) (lf 3359007) (lf 123705863938201))) (node (node (lf 43433863667727) (lf 12684992653) (lf 119311441666201) (lf 95667175669776)) (node (lf 30238247673863) (lf 9002857885867424759956) (lf 127558852821190) (lf 1335386)) (node (lf 121506572181645) (lf 127008023060679) (lf 1693419988130267192) (lf 15704342618)) (node (lf 1417385) (lf 62127843434513) (lf 3506479) (lf 1417385)))) (node (node (node (lf 13355786375) (lf 127005875364007) (lf 118211795902611) (lf 3359055)) (node (lf 1187857) (lf 35737416622121) (lf 68725987057749) (lf 10201284632)) (node (lf 118209782145159) (lf 35737953443865) (lf 130307900334251) (lf 12214640694)) (node (lf 1318945) (lf 14027399305) (lf 8389566573) (lf 15704490090))) (node (node (lf 900812294652502150) (lf 12416589993) (lf 1540279456911474758) (lf 3514795)) (node (lf 1812127763) (lf 1466419) (lf 15101305049) (lf 15369207836)) (node (lf 7969822186296669536392) (lf 1548349) (lf 1080994218402152620) (lf 1876032)) (node (lf 53330676293661) (lf 14832738507) (lf 3326211) (lf 53330676293661))) (node (node (lf 112710479126669) (lf 3288703019) (lf 66526963769429) (lf 3252619)) (node (lf 99516071190675) (lf 4094107701) (lf 958565) (lf 131951999451166)) (node (lf 837756402579759250) (lf 811075) (lf 134156727894226) (lf 136353267253326)) (node (lf 319523) (lf 114912858300615) (lf 3490079) (lf 319523))) (node (node (lf 87420906365063) (lf 1433647) (lf 123709622395033) (lf 113259361976336)) (node (lf 47832447049751) (lf 1396146674501730326) (lf 1908841) (lf 16107044899)) (node (lf 8117288054694580748428) (lf 127007486173319) (lf 16712114393) (lf 1015898)) (node (lf 1876141) (lf 132505178595533) (lf 3359031) (lf 1876141))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c3634182a50e19 0x1c2615282ab0e11 0x1c2433b82a30cf9 0x1c261f983d68cef) (w 0xf9a3d5c39b06d5 0x152a3d6c3eb0726 0x19b432247af8cee 0x175a3d9c60b0f63)) (q (w 0x1ed630585d78cda 0x19942f947b78316 0x182a3ddc6470f73 0x52c0c547bd8cda) (w 0x1efe02880988297 0xf9a3e0c0cf0671 0x1f1604487c38802 0xd6c309c5c90c25))) (q (q (w 0x191c33285da8f8f 0xd6c2e386108f93 0x51419c47cb8bbe 0x1f3e33286628f9b) (w 0x1f4e2bb87d18c1a 0x1f5633186650ca5 0x13da3ebc39b0905 0x11dc1b547d989a6)) (q (w 0x1f7633685f08fb7 0x198e33186650c71 0x18da3efc1b30979 0x167439847e18bae) (w 0x1b323f2c77d0fc7 0x1982366c6d50b3a 0x19b431b47e78cda 0x186431a85e88fd3)))) (q (q (q (w 0x18323f5c36103de 0x1ef42f847ed8cca 0x1f9e3f385fe8f7b 0xfa23f7c23d0a35) (w 0xef43d547f18042 0x19b432847ab87d2 0x1004203836a8fe7 0x40c16883068803)) (q (w 0xeb61d6836a8feb 0xe1a3fbc3bd0765 0x17823fcc3eb0f5a 0x95414c47fb8b92) (w 0x1ffe16783068ffb 0xd6a400c7dd0ca1 0x126c36248038546 0x195c2ee48058ef2))) (q (q (w 0x3fc0a548078bea 0xb4c0ac83388297 0x202e2ce872a9013 0x113a406c59d0edd) (w 0x166c394480f821e 0x1eac1f5459b8b32 0x13ec12383048f57 0x14043d748118432)) (q (w 0x6cc0d786828f5f 0x7ac16980109027 0x205e20583e8902b 0x15c240cc31705f5) (w 0x7401f481b85de 0x15ec3ea8546903b 0xa5402985288fab 0x2086403818c903f))))) (q (q (q (q (w 0xd5c0c6833f0f99 0x172c2e2860b0bba 0x63a2e5c5f10bea 0x63a2f8c1ad01e6) (w 0x66a3e6c3590f6a 0x25c0cc48238216 0x209e31f863c904b 0x20ae25d88298c22)) (q (w 0x1892416c6570c45 0x1802312c5f70c7e 0x1f8425d45c38b86 0x18c63368630905f) (w 0x20c639485910e65 0x55c37bc6f70021 0x42419c72902aa 0x1bbc00848358e0e))) (q (q (w 0x1be637c80108ddf 0x1f6a375c6eb0021 0x17142fa47db88da 0x20de30782850beb) (w 0x57e0b0800b02bd 0x17fa0b0c3fd06d5 0x1f442bc43fd8cda 0x20e61fe860a8bff)) (q (w 0x171c302483b85fe 0x20fe2ef82ff107b 0x176c315c6650c55 0x18a2421c4431083) (w 0x211e33088458cda 0x196a424c5c30bb5 0xa12425c54b0b92 0x1ba4008484d8be6)))) (q (q (q (w 0x17262e485f8909f 0x18da428c21f0615 0x171c2ef4853908a 0x56c04681988b8f) (w 0xb042dd85fa8bbf 0x185c1b045bb8bce 0x1e5438382028bcf 0x7bc2e085ea8bf7)) (q (w 0x17ae04581988b83 0x56430bc101032d 0x1e5627385608e0f 0x215619c8055066d) (w 0x56c0cc80510679 0xa143ee863690af 0x1ba4383801090b3 0x20a41ac46e98e26))) (q (q (w 0x79c0f5830a8e27 0x56c0ac86f690b7 0x217e12a829290bb 0x672430c2550a51) (w 0x134c2934863812e 0x219e41b835890cb 0x18ca434c66d0c3d 0x134c2b246338cd6)) (q (w 0x21ae41685dc8cd7 0x2623dcc7b90c01 0x21b61f483e500a6 0x1dda437c843031d) (w 0x166e2cd872d0b3a 0x16c43a485010e89 0x1f2c0c7472d8b5e 0x216e42d801090e3)))))) (q (q (q (q (q (w 0x32421c816b01d1 0x1bce379801082d7 0x157a173c2e701d1 0x63a439c4e109ce) (w 0x113243ac285100e 0x89a43bc46d083e 0xb34183422783ce 0x171432a48798206)) (q (w 0x1e2424e876e90f7 0x9e4294449d8d76 0xda420c487d84d6 0xdfc1f4487f86ca) (w 0x220e150835a9103 0x22161f487f707d5 0x221e08581c9032d 0x22260fb81fd0659))) (q (q (w 0x222e38d820d0ee9 0xfa21d1c2470745 0xbac19c488d87da 0x19a42da488f85c6) (w 0x22460f780030bc6 0x1a02449c4ff0aed 0x15e244ac85d00fe 0x1ef41ac489788ce)) (q (w 0x16d400148998506 0xa41f445b58b6e 0xbfc3f3857a8b6f 0xc5418b86ac8fcf) (w 0x2276202836a9137 0x13c244bc31b112d 0x138426b489f841a 0x24c0cd44d783da)))) (q (q (q (w 0x228e2e286029143 0x229602a80570a59 0x229e02880530a59 0x22a61ad88391031) (w 0x187a455c31706b5 0x1714307461f8fe6 0x19561ad85c58caa 0xbf23f9c3170d9d)) (q (w 0x22be1ab88ad9072 0x22c613582710529 0x1922459c2370529 0x1fb41ab46499146) (w 0x83417d46018c02 0x1876334861c8fdb 0x1a1a451c0f90d41 0xa8c387c70f0542))) (q (q (w 0x19dc38748b584fe 0x22de18d87488e1f 0x113445cc3950709 0xdc422748bb88a2) (w 0x152245fc46f117b 0x199432345318a62 0x23061bd83ea8c8f 0x230e14a80550331)) (q (w 0x2316013802b08a1 0xaf2463c37107c9 0x11bc1b548c983fa 0xdf422848cb88d2) (w 0x233e0fb832e919b 0xbfa468c42b06d5 0x582277c4ef0c92 0x25c1f541618806))))) (q (q (q (q (w 0x17e642585f88c93 0xc1c425c239044d 0x35446ac30b11a7 0x4246bc113032e) (w 0xbcc2b846938d26 0x7c60f8801091b3 0x158246dc0790331 0xb3c18548dd899e)) (q (w 0x2386167833c91bf 0x238e03c81d30331 0x12e226ac4e109a9 0xda425847138e26) (w 0x18fc32c44af895e 0x1c2c2c887108963 0x1c463ed880e8cb3 0x1c1a407c4370abd))) (q (q (w 0x16ec0f748e583a2 0x156616e85590b77 0x239e0c588410881 0x1c3e14d82950e1d) (w 0x62c474c7e10971 0x23b607a818a91d7 0x135a477c2cf0ac9 0x134c2af44d789ea)) (q (w 0xbf4424818e91e3 0x23d61a3835691e7 0xfa2ffc5ff06ad 0x12f247bc01f0732) (w 0x23ee22188f990a6 0x11ee23f847b06d5 0x11fe17482f3066d 0xfa3f0c7e10979)))) (q (q (q (w 0xfe05d80b70032 0xa6247ec37b08a1 0x13c1f348b39166 0x73c0cd48ff80ae) (w 0x18f2481c0871203 0xb3c2b044b18962 0x20f641e862c8c7b 0x62c482c84905f9)) (q (w 0x62c2468440920f 0x185433685e10c52 0x63a246c6410c6e 0x62a2f0c4411082) (w 0xfcc2a246298fc2 0x19b6421818a8a8b 0x12f2421c25911c1 0xc9c184490987e2))) (q (q (w 0x39409f490b842e 0x186e30d836081cb 0x672486c02f0271 0x2341f5490f811a) (w 0x18b631f862c9223 0x49a31fc2591029 0x184c47a491383a2 0x185430349158c82)) (q (w 0x112c014844c8c0f 0xf9c01283e4922f 0x245648a84b89233 0x112a48dc6070601) (w 0xe1a48ec917070a 0x152248fc3e51232 0x9c113492187e6 0x249618283071247))))))) (q (q (q (q (q (q (w 0xc1418381f91245 0x249e07f818a9247 0x15a430c86350cb9 0x1404275456986c2) (w 0xc1a32ec4cf09d7 0xb142b0492981a6 0xac1c1492b8ada 0x1fbc27e492d89f2)) (q (w 0x8c1f447ef89ee 0x24c61d5891e925f 0x145a499c36b02c2 0x214c25b4517847a) (w 0x18641b049358886 0x1594174857086c3 0x121c1ec46198abe 0x195c2ee818c926f))) (q (q (w 0x11a448e46238c46 0x149402c83b09273 0x1f441ab493b8a4e 0x1fa4322493d8af6) (w 0x1c261b787088c8b 0xcce199826b04b5 0xd6a3f4c37b0895 0x8ec40e493f862a)) (q (w 0xb9e06582e6903b 0x89226ac1ed09a9 0x7ac16b422583ce 0x96e0f4825a85af) (w 0x8a212ec1e904b9 0x7ac16a422983ce 0x206e273881a85ab 0x146a2b8c4e70ae1)))) (q (q (q (w 0x13942a0451b89c6 0x14f6272853c8a83 0x146229fc4e50a7d 0x10dc46c451989c6) (w 0xcce0f5833291b3 0x92a1d4c35d0751 0x136c284424b83c2 0x142e26d850a8a13)) (q (w 0x1342160c1e30581 0x41443b44d183ca 0x242e086890a90ef 0xa26fc4df0ab1) (w 0x16fc00145598b7a 0xe2dc80028b7b 0x7ba2dcc5e303dd 0x17a40f745bf8bca))) (q (q (w 0x174633285d083df 0x174a2e7c6570b9d 0x19a42f645d38c2a 0xe32f80028bc7) (w 0x15622dfc65f0b7d 0x18d41b045598c6a 0x173630485cc86c3 0x422dec6090b79)) (q (w 0x7d400841e783ce 0x7b60f6801083eb 0x420f4c1e90021 0x7cc00841eb83d6) (w 0x1796364801083e7 0x422f4c6fb0021 0x1acc00845ed8e02 0x185638180108c13))))) (q (q (q (q (w 0x4231ac6fd0021 0x2410140118cea 0x3600682028013 0x1342007c00f0405) (w 0x2362101c4d906be 0x78c26f435f89ce 0x7ac1c0842489a3 0xac0f344d981b2)) (q (w 0x195e00e822689bf 0x7aa32fc0230615 0xc2a332c00d0012 0x34c46a46699096) (w 0x9ac1a94675800e 0xce4135825c8d67 0x17142a446c9867a 0x17f237dc3590b8b))) (q (q (w 0x10ac40745598ab2 0x158421685648bfb 0xf9402983b28dfb 0xd142e0470187d2) (w 0x46408981ec8e07 0x236643d8548901f 0x9724a0c0d90849 0x1f442bd494380a2)) (q (w 0x188c1ec47d186b6 0x237615f88dc8c47 0x25161688113060d 0x15024a3c61306ad) (w 0x252e296894984de 0x11024a6c0ed089d 0x8c0f3494f81f2 0x254e03f819a92a3)))) (q (q (q (w 0x1faa411c1d11045 0x19d2299c5350a66 0x324073467581b2 0x11424aac1870306) (w 0x214c21f4957804a 0x256e085844c92b3 0x18624aec1c506ad 0x134c292495f89a6)) (q (w 0x258e088844e92c3 0xf6c1eb80470751 0xea61e180b2808f 0x12e24b2c5c10c9d) (w 0x25a61ab89679052 0x13e24b5c5a306ad 0x248a4b6c4fd072e 0x15c2491c5711036))) (q (q (w 0xefc49d496f85e6 0x113a4b8c4d312c2 0xb9416b49738702 0x62a16bc33d0676) (w 0x55c19d482f905e 0x10fe20d843e92eb 0x25224bbc2cf0609 0x2526292852d0796)) (q (w 0x11e023861d0bcd 0x89230ec379089d 0x25e627c84f70056 0xdaa4bdc5370a49) (w 0x13da23ac47508d6 0x11f41b5497d8a26 0xb34185447d8902 0x25fe41484bc8903)))))) (q (q (q (q (q (w 0x11424a3c33f128d 0xb3c19c498181da 0x157c4a085609307 0x261616789249283) (w 0x261e04381cb0331 0x96a4c4c37b09ed 0x1fc4227498b84de 0x116c4a747f186fa)) (q (w 0x26361798338929f 0x14b44c7c05107cd 0xeac4bd4991875e 0x198e33184b892f7) (w 0x82e283820b09d9 0x892283c0ff031d 0xebc1f349938046 0x108c08b844c932b))) (q (q (w 0x26662b5855e932f 0xeac3e1499b883a 0x26761d583e48f87 0x231a44ec3ff1139) (w 0x108c2264405880a 0x24c61b18930918f 0x6623e3c7c70c81 0x26861f5899f80ae)) (q (w 0x23424d1c2d30679 0xdb444648d1877e 0x113c06987e8911b 0xe843f749a586f6) (w 0xdcc4be49a789ee 0x26a61e3836a92fb 0xfa24d5c4b10a95 0x205419c49ad86ea)))) (q (q (q (w 0x26c60898196935f 0x66a4d9c0f905fd 0x90c28d49b58212 0xf0c03049b78742) (w 0x1fbe26987ee80c3 0x26e62b881fd0a81 0x26ee01380d303cd 0x113a4dec11b0339)) (q (w 0x164438d49bf86fa 0x164439249c18e4a 0x14a42a782949387 0x271e239844e938b) (w 0x1c4a48ac4a71229 0x1c8a4e4c347094e 0x95419e49cb8642 0x273e269852c939b))) (q (q (w 0xdf422784290f55 0x96419e48cd919a 0x119c190896893a3 0xa7414f85b892d3) (w 0x12ac254836a93a7 0x1f161d587c493ab 0x275e19d82e50679 0x276621984290abd)) (q (w 0x27624edc2550675 0x23c1f549dd89a6 0x2786214842493bf 0x278e45982290531) (w 0xa623efc8530fbd 0x3d443748538056 0x279610a84f890df 0x279e0a981cd0331))))) (q (q (q (q (w 0xec24f4c09707d1 0x14b44f5c5270782 0x1ece3d984ec93db 0x23da4f7c2d30671) (w 0x23de05980b70482 0x1f4615185010fa1 0x252e4b084d31295 0x27c6164856d0ac1)) (q (w 0x27ce0cd8025089d 0xcda10ac2150525 0x6324fac33b01aa 0x20c1f449f7828e) (w 0x26ec22749f986fa 0x840f549fb8896 0x17e414249fd81a2 0x9c417283528bf3))) (q (q (w 0x20ee41d835a93ff 0xb52500c0d103d5 0x280e2b2855f05d2 0x1fde32487f707d1) (w 0xa62502c2611121 0x20ea503c1e903ce 0x2344d0483b862a 0x46c08a86f69343)) (q (w 0x13f411e82249413 0x71434f4a0b89ee 0x1e142068682941b 0x1492507c2a30542) (w 0x65a4c5c52d1316 0x4543494a11822a 0xdec27e4a138d3a 0x285e1b684f0942b)))) (q (q (q (w 0x224250cc37b1415 0x16e2104c20f0412 0x26243c6420f8bc6 0x24fa2dcc4e109c6) (w 0x1ef4140478d8546 0xe841cb844e8f7b 0x182c1fe82fa927f 0x113401288b89437)) (q (w 0x9e42a048b988a2 0x8c01284fc943b 0x28861bb844e943f 0x13f2511c33f1131) (w 0x2c0934a258052 0x4645004a27800a 0x1e02514c309060a 0x34c2b14a2b841a))) (q (q (w 0x143628684f8945b 0xe1a517c0931101 0x159c2ff4a31872a 0x149c1e0852c9467) (w 0x1b403b86728783 0x1b44034867e946b 0x16443a54a35946a 0x1dba51cc739146f)) (q (w 0x28f63c48a3b8b22 0x1d8451fc5910ea5 0x290e1b783da9483 0x1de2522c3f70a95) (w 0x1ce2523c7a30b22 0x28ac38e4a498b22 0x292e106883a9457 0x16443cd4a4d8546)))))))) (q (q (q (q (q (q (q (w 0x6c433e4a4f8eea 0x65a528c73b0d9e 0x3cc4384a5382a6 0x295e29c852694ab) (w 0x1b52479c0ff11e5 0xf6252cc6e50b22 0x287419d43d987e6 0x162a50ec3c10a4e)) (q (w 0x1b3a52dc39b073a 0x66a52ec73500ee 0x29860838a5f8122 0xa54149804f12a1) (w 0x298e0ad833a92a3 0x299619d89f512a1 0x1b64004800d0bc9 0x1bba36cc6d9001e))) (q (q (w 0x1cfc004800d001e 0x874086830a8e7f 0x158437e881a94cf 0x22c04886ee94d3) (w 0x198e331857894d7 0x29b60ac815b0ddd 0x13f2537c96d0705 0xdbc39b4a7189a6)) (q (w 0xbac19b47378e82 0x8fc11c829294e7 0x29de0e7895294eb 0x4ea53cc42b0849) (w 0x22c419d4a7b806a 0xb8c5394a7d849a 0xfd41fd875c94e7 0x126424d86c694ff)))) (q (q (q (w 0x56c0ac86f89503 0x7440cd4a838e56 0x1df4233869e950b 0x24fe49f8518950f) (w 0x22ea544c14f1421 0x5645084a8b8846 0x21404580109423 0x2440ce4a8d8122)) (q (w 0x8741854a8f8236 0x1e403f885a9523 0x129c3bf4a93823a 0xcea540ca810d72) (w 0x2a560ad819900a2 0x2a540cc89fd0671 0x564080819493fb 0x27b612a89ec832b))) (q (q (w 0x2a561b183650965 0x48224eca810939 0xa4254bc44d122e 0xac41098a998102) (w 0x103c209836a9537 0xe4400a802c881f 0xb61f984ba802b 0xa8c1c8c5010a8d)) (q (w 0xadc15c86d88827 0x2a7e01c813a953b 0x1b8637085950da9 0x1b5220ac41506d5) (w 0xe543ec4aa18932 0x146c4bc43958742 0x2a8e0fb824f0743 0xe0e1c180070849))))) (q (q (q (q (w 0xec2312c6250509 0x143c1b54aa586d2 0x2241f3450f8a6e 0x7f41a84aa78816) (w 0xe7428d434f869e 0x116422e86a086a3 0x1ab422d8786873b 0x119c34e439d873a)) (q (w 0xe761ce876b0eca 0x1d421d3c3a70f3d 0x207a3b2c69b08b6 0x105c51a481f84ae) (w 0x8f414b44178812 0xecc3d642438486 0xb1c19c4aa986c6 0x2ab61cc803c9557))) (q (q (w 0x204c33981c70dad 0x2abe02680629027 0x1c5a558c0e10285 0xfcc25e4ab380ee) (w 0x1860268060956b 0x294228bc4e30a2d 0x8bc00a48139026 0x8be0078664802b)) (q (w 0x2a42332c10714ed 0x13942874a51823e 0x186643986188a1f 0x14ca439c1bf1391) (w 0x77c104453389ba 0x49400381288413 0x4a60e28968824b 0xeca3fbc0970fed)))) (q (q (q (w 0x15c42b0496980ae 0x844ab49c98dfa 0x1f64269892c92af 0x1d841fa868a925b) (w 0x2a46272893a94ef 0x2ade3b0836f0f35 0x254255cc1b90d69 0x25b428d4abb80aa)) (q (w 0x14043d44abd89f2 0x22c4614abf8f36 0x2b0608481969187 0x79a284c9650a11) (w 0x1d524b2ca29043a 0x1502514c68307ee 0x281a561c5270782 0x29bc27e4ac5801e))) (q (q (w 0x141d787f894df 0x2b2612a8a64958f 0xc1a565c0cf02b9 0xb3c5344acd8222) (w 0x272410c84d4959f 0x232a568c2cf12ee 0x3c0f64ad38956 0x2b562708009001a)) (q (w 0x79a56bc2c3045d 0x2b6e0068ad9801e 0xcda56ec2b50529 0x9c1834adf859e) (w 0xc1a570c2cf12ee 0x2b5e013821715ae 0x14c2571c12d065d 0x13c458453187ee)))))) (q (q (q (q (q (w 0x87414c4ae5867a 0x2b96572833695cf 0x2ba656182750a4d 0x13b2575c117060d) (w 0xdbc3684aed8a02 0x117407c87e695df 0x29d456a47e78636 0xca456a4a7594e6)) (q (w 0x263431e4af1864a 0x10f408d8a12931b 0x44c08c86929427 0x34007869295e7) (w 0x1a9635280090d4a 0x3c00680090c69 0x9344fa478f8f1e 0x3c00481e895eb))) (q (q (w 0x3400486f295ef 0x1c5a3acc759001e 0x13b257cc75b041a 0x3cc34e47bb8f76) (w 0x834277469d81fe 0x18240de801089df 0x6f40dc866e95f7 0x1a5407a871895fb)) (q (w 0x6b4341469d8d3a 0x83443a47198352 0x1c8c106879895ff 0xf7603b83dc8e47) (w 0x104a580c0ff05fd 0xd52209c2a30caa 0x159c46e47b38f66 0x191c2bb881909da)))) (q (q (q (w 0x291246ec7cf0b86 0x160431e46558caa 0x94456f4b03959e 0x6640108196960b) (w 0x2c261518358960f 0x2ba2585c0f91075 0xc1a2a7c5270a9e 0x28b2586c2d1145a)) (q (w 0xf342a04a2d9402 0x2c3e03b8754879b 0x12b2588c07710e9 0x6060c0817d00be) (w 0x2c4e150806910e1 0xf61cf80a90079 0x2a645a86770e89 0xb521cfc23f0575))) (q (q (w 0x90415d46778016 0x1b6a120c0b70166 0x158a45ac6a70356 0x22b43c64b15859e) (w 0x34422648ad862a 0x233a58cc0d9162f 0x9d405b48cf83fa 0x16443b14b1b84f6)) (q (w 0xc844ae4b1d8eda 0xd061a0870292bb 0x1c0e0a989fd032d 0x29921ecc86907b1) (w 0x149c561854f04f2 0x11412549fd84aa 0x128c24f861a963f 0xa0458f8284893f))))) (q (q (q (q (w 0x26ec12c847e963f 0x23bc3ff89771392 0x2c86567863d059e 0x2aaa231c4631211) (w 0x54c4c3490982aa 0x2aae1298ae4930f 0x16ae2bb85ab0a8d 0x12ea30bc14f0c2d)) (q (w 0x183c43d85490b4a 0x2652572c611104e 0x2140cc4b2380fa 0x2c9e12b8294964b) (w 0x54446d4b29914e 0x14dc1d585289657 0x2cbe1558a44965b 0x2cc62b286fd0849))) (q (q (w 0x16d2599c2051031 0x159c44945b581fa 0x13c41c4850a9127 0x3ec2da438989da) (w 0xe2610183888a17 0x1b4a2dac29b0509 0x201c14146d38d3a 0x2cde5348306966b)) (q (w 0x14a2537c4d314dd 0x104420a4b39849e 0xb9417583048823 0x1e742c787a885cb) (w 0x16442c78776882b 0x2cee18b83568eef 0x2cf63d485910ef9 0x16343bd4b3f88b2)))) (q (q (q (w 0x16543d3458d8b22 0xb022c6c58d0efe 0x12643be42c18ab2 0x16842ff45598f52) (w 0x1e762c7879c8b43 0x22aa3d3c49911d1 0x164437b48ab8542 0x25d6129897491d3)) (q (w 0x2d0634585910d01 0xcf2424c8491601 0x532359c3390d66 0x1ae2001c0030baa) (w 0x201c143414d8b22 0x25414b45d5831e 0x2d0e0348874900f 0x19625a2c2550cb1))) (q (q (w 0x3041604b47852e 0x254432c40c183c6 0xc4c153835a83c7 0x3fc4828926854f) (w 0x121624288e68583 0x14a2482c0690f99 0x29f432c453b8a76 0x2d2e128853a9693)) (q (w 0x24125a6c0950531 0x116425c49058542 0x19fc1f98686969f 0x51c4754a7f94fe) (w 0x12641fa875291d7 0x1a7a5a8c4b9097a 0x16643bf4b538b22 0x1dde3bb879f8f3e))))))) (q (q (q (q (q (q (w 0x1a52559cab30d95 0x1a624e5c89b1396 0x1a3a44dc89b116e 0x22de21e869d01f2) (w 0x2d5634f85910d5d 0x63a5abc25114ad 0x2d6e07a8b5980ee 0x1d1a57bc00d15ed)) (q (w 0x340ae47478b2a 0x16543d24b5d801e 0x1d1e3a3873896bf 0x1b0a24dc49b11d5) (w 0x172c14346c38b32 0x1ce42cc874291d7 0xa84036889896c3 0x1a2418b86789133))) (q (q (w 0x2d9641488aa96c7 0xc12490c2a31241 0x12c40164b6783ce 0x10ec07444b19242) (w 0x1264340443b8192 0x2a8437249218d16 0x1b141a387a29543 0x175c0c68a5896d3)) (q (w 0xb4414880296d7 0x189e31389369053 0x24de57b8b5d0679 0x128625284a10c35) (w 0x2062252c6c30d71 0x2d02361c2870f72 0x189c25d47b98542 0x202e405876e8c4f)))) (q (q (q (w 0x164e2ce85930efd 0x167434048319062 0x8343128a4296bb 0x31606284d08c4b) (w 0x1346393859d0e71 0x2db63b180ff0e35 0x12ea5b7c8391601 0x122424249ab9356)) (q (w 0x6cc5b7835a890b 0x16862d485a096df 0x121624684850971 0x1236002800702b9) (w 0x2da61ab880316d1 0x198a49bc22f126d 0x168425c4b718b46 0xd0424f4b7388a6))) (q (q (w 0xba6174822e96eb 0x2dde002800702c5 0x1baa5bcc33f04f9 0x5fa375c6f70b3a) (w 0x38409c4b7b80be 0x2d9e0f58b6696fb 0x2dfe19182c51599 0x20e617e883906a9)) (q (w 0x174128853904f9 0x6fc0e3867084fb 0x2e0e1b784ea9703 0x7b25c2c1030bc9) (w 0x2e2626a8b878446 0x1b6248ac1bf1229 0x1d7a36cc34b0692 0x18225c5c717062e))))) (q (q (q (q (w 0x2e360068009001e 0x2e3e2fd85910ee5 0x1dc437a874d0fd5 0x8ee11d86568fd7) (w 0x1ad232bc2bf0601 0x55c3774b91834e 0x9a61348af69727 0x2e56117800f1661)) (q (w 0x1cba5cbc22f1661 0x1a62397c5950b3a 0x1dea5ccc1b3035a 0x165e39787290b2e) (w 0x1cbe0d981c50d1d 0x1dee34f859d0d2d 0x3d4242c45b0909 0x3c56a8b969737))) (q (q (w 0x2e5e1b78796801f 0x2e7634d84670ebd 0xfd434484670cdd 0x1a2625c84bb173a) (w 0x2bf434681c30ce1 0x1a940dc8b8c95fb 0x1abc23387a8971b 0x12e424c8a76973b)) (q (w 0x12645ce4b9f897a 0x116c3b64ba18d12 0x2e845cf4ba38d5e 0x1d8403b89f6973f) (w 0x70c34749f78d8e 0x6b43374ba18362 0x1a025d0cba10ce6 0xa125d2c75300da)))) (q (q (q (w 0x1de43408ba5054a 0x1aac0dc86c4974f 0x1a940dc86be8d8b 0x134c59046bf971a) (w 0x2e3601088de9643 0x24843bf8a8716a1 0x120a344c689173e 0x47c0f64b5186d2)) (q (w 0x138c27b4b9f822e 0x2eae1bd844e9753 0x2b625d6c2590a59 0x1eaa56cc00d0012) (w 0x135456747ab86f6 0x10bc1734baf960a 0x444566844d027a 0x2ec6015822685cf))) (q (q (w 0x2d9a410c8210505 0x116c3b44bb384b2 0xf1c58d47698d56 0x267a29ec53f0a7a) (w 0x4644a9499f80f2 0x2a4c08e819a9637 0x25a61df89689527 0xf3201ec0190079)) (q (w 0xbd421d427b84f6 0x2a613f80a8879b 0x2bca21dc10b1425 0xd244844a138212) (w 0x185e0e486169213 0x2caa45bc2f9116d 0x3443e04af38396 0xb0e161898c81a3)))))) (q (q (q (q (q (w 0x9f23e0c0071459 0x136c284427d856e 0x24160d789048a13 0x2b424c6c1af1625) (w 0xd2c13e4a2d83f2 0x126e0d3849a84fb 0x2b4608c811303d1 0x2bda589c3910ef1)) (q (w 0x2bbc36d4b2b84de 0x19ee5ae867a95df 0x1be25aec82d1485 0xfdc5214bb595e6) (w 0x2ee613c8ac2976f 0x7aa42fc21110bd 0x11643b64bbb859a 0xdb44a64bbd8f12))) (q (q (w 0x2c4e589877c929b 0x2c9a575c2cd15d5 0x7a45614b2780f6 0x1f4619087d09587) (w 0x2efe5cc872f0d9d 0x2a325e0c1c30cf9 0x1a4a535ca6b038e 0x71434b4a8d838a)) (q (w 0xb0c4e446978e4e 0xb3c421872789aa 0xb3c46988de9787 0x2f1e25a85b2978b) (w 0x23525e4c1cb1361 0x66a5e5c2cd022e 0x2f360cf810914d6 0x40c43c884b0901)))) (q (q (q (w 0x2f460e78706979f 0x1ad242dc11110b5 0x1bbc0d38bc302ae 0x55c5e14bd38d9e) (w 0x6fc0d985e50d62 0x2b3c5b34bd397a6 0x1f45634bd583da 0x1206469848097af)) (q (w 0x69c35a81551725 0x288a0d3ca6d0d9e 0xcf419c88d38492 0x56c0ab86b09447) (w 0x2e160848b849727 0x2f660ac81530c11 0x1a623dec7bd06b1 0x2b0446d8bc19782))) (q (q (w 0x75409c4bdb833e 0x2e140cb4bdd81ba 0x1a625c2c6930bca 0x66c35a81090372) (w 0x6e6027819f02a2 0x1a325c8cb910d9d 0x1baa0a8c1510212 0x216c3494bdf91ae)) (q (w 0x7ac0f4833c90b7 0x7c40fa8ae297c3 0x1baa42dc85b16ce 0x6cc3584ae397c2) (w 0x2e465c88be1837e 0x2f8e3a081b30db5 0x17925c2c1c51709 0x69c0aa8be58366))))) (q (q (q (q (w 0x2f943774be79722 0x1bbc5e68a8c97cb 0x13440d986cc951b 0x2f3601c80b28d9b) (w 0x1e92431c11310c5 0x16742ca87311086 0x263a20ac77d082a 0x1ec56e459580b2)) (q (w 0x120616684808e63 0x1c9a3d2cbcb10b5 0x1c9e167833d04aa 0x263e12b854f1651) (w 0x7b40fa81eb1391 0xacc10882929653 0xc843fa869e97d3 0x12143574beb861a))) (q (q (w 0x2b445e7876d0dca 0x16445e188350f4a 0x2f1407682cf067a 0x12162c688310e4e) (w 0x2fac3e08a871465 0x2f145e186f7179e 0xb3c19c833f0e4e 0x121439c858d1062)) (q (w 0x2fae1cc8384890b 0x2f52494c0d91251 0x1cdc39a4bc39786 0x2fb644e83e48e6f) (w 0x2fbe02b804f0ff1 0x216c02a847f1391 0x18f437e80d7084a 0x163424282cf11de)))) (q (q (q (w 0x159223fc59b09aa 0x261242dc0d501ae 0x21f41a981f914e6 0x15c02a815710aa) (w 0x121441882cf17aa 0x20c242ac58d08fe 0x121442a80cf0902 0x13c02a89c48903)) (q (w 0xf841d8485580ae 0x93c14a85550a52 0x2b5428c82af0a72 0x206c108836506d2) (w 0xc1c185856305de 0x35406780d710b6 0x121424088551652 0xf862c6847f178e))) (q (q (w 0x11fe0e381c50cdd 0x67c5ed810911b6 0x1b840d987468903 0x12045c286ee890b) (w 0x67c0c489b1032e 0x12161f084850903 0x69c0ad81bf17b1 0x6fc0e28150834f)) (q (w 0x67c02781b90336 0xf840d3859682a3 0x55c5f341b9890a 0x6e42cb86e19722) (w 0x2f4a0dcc3e1090a 0x2c8a2cbcbbf179e 0x165c3664747881a 0x6e60dc83e10902))))))))) (q (q (q (q (q (q (q (q (w 0x67c0d3815117bd 0x1b3637086cc8b2f 0x6e61f081b90b2e 0x166a2cbc5fd0959) (w 0xad43988b2704a6 0x15524e2c4b51026 0x12b41b183c50a32 0xd3402e827902fe)) (q (w 0x108410883230302 0xb4406d830b060e 0x40c06e84850e4e 0x2e4415a89c517ca) (w 0x12d42408bbf1026 0x2f1c0dc83e1033e 0x1ad40de867c8303 0x66c04283c59702))) (q (q (w 0x54454680cf029e 0x22456e4151833e 0x6040a886cc8903 0x18520a8c1b907c2) (w 0x25120c0c151082a 0x44c2c682d10cd2 0x5445af41b98302 0xf84393883087c3)) (q (w 0x6e60a8877d0372 0x2f3c3b58b9b0d59 0x6cc3be87e31796 0x5443a481b90dc6) (w 0x1c9c3f241818302 0x6060c081510b1a 0x1a6a0dccacf15c1 0xac22743e18356)))) (q (q (q (w 0x121604b8a06882b 0xd5228cc05307d1 0x184c32886610b56 0x4ea2d5c64d0f62) (w 0x4241974661885e 0x79c0f58b670616 0x20da334c1f503e2 0x269a366c8030546)) (q (w 0x2344ca47279752 0x27ec0f68a148ed7 0x151a3f1c37b134a 0x172414347e58546) (w 0x1b4e45b86d2934b 0x17f430c88d11291 0x25260dd866e916f 0x19c24a9c11b12a5))) (q (q (w 0x231a4d3c1b70382 0x252434648c7822a 0x27160f98ac29293 0x2712503c1071141) (w 0x70400849c583da 0x2b0e12989e2951b 0x27ca593c3b307d5 0xe4c22549f38236)) (q (w 0x2d7e0ad88e28727 0x14a25b3c25903d1 0xbb40744b8184f6 0x25225c2c13b0282) (w 0x226c38a4949934e 0x1d0457f87149137 0x113a5d4c6cf14ba 0x19c25e3c0250042))))) (q (q (q (q (w 0xe12338c1af034a 0x1b5a5e5c44f178e 0x1c665d086a10e32 0x1e0e3c181b30e85) (w 0x1a825d0c1b30e71 0x19fa5e7c73b0356 0x2f4e3aa8735038e 0x1b725d0cba10da9)) (q (w 0x69435c46dd8f06 0x68436747838daa 0x1a320d0c6b50d32 0x283439c4bdb8356) (w 0xf2c2fe84b2941b 0x2a422fec97109a6 0xd942564a9189c2 0x7043414bdf86c6))) (q (q (w 0x1be223fc47f0d42 0x2e843b74be7838a 0x134c1e5859697e3 0x13844e4459792e2) (w 0xcac56649718402 0x2f6e0d28bda97e7 0x2fd63a983f30ef1 0x1cd436881af0cfd)) (q (w 0x1c461bc87108cff 0x13840fd84e312f1 0x1aec0d286d689c7 0x62a5fbcb910e76) (w 0x41409d4bf9907e 0x47c30e4bfb81ba 0x2ff60dd86808c3b 0x19725ffc2a306a9)))) (q (q (q (w 0x2f0439d43d387a6 0x9c505465d88fe 0x134c1bb896d089e 0x300627586da9783) (w 0x248a601c9cb06b5 0x19ba491c63d059e 0x6dc0dd869316be 0x2e4c47189a696bf)) (q (w 0x6245af868d0c12 0x1a3c0db86b0934f 0x66c03f894896bf 0x269e50889a70236) (w 0x6860d08bdb16bd 0x2f1249cc42b1271 0x195220ac8df082a 0x74c3578b410642))) (q (q (w 0x152a32ac19f03a2 0x21ec295849107a6 0x177412486330c8e 0x27dc41085d90bb6) (w 0x195452c814700ee 0x1d2c3cd8abf0546 0x291c3b086c70f52 0x130448e841b0b22)) (q (w 0x19642d88493033e 0xf2c1df883110c2 0x1ddc2fe89390966 0x7a21e9ca95095e) (w 0x2844294825913e6 0x11cc3e886ae8983 0x924410452b88a6 0x14a40a380770bb3)))))) (q (q (q (q (q (w 0xa8c29584c114b2 0x1b1c3d4874b0f36 0x16c42c88a470ec2 0xefc41888610cb2) (w 0x17f449c84b30796 0xf4c54a84af0eee 0x11cc4d38a36828f 0x6943a544c18982)) (q (w 0x18ce52c852b8d8e 0xf4c0a384c10b22 0x12cc1e583bf1062 0x2a543bb85fd1272) (w 0x22540cb4147895e 0x1b5434f88230216 0x6960d281b70376 0x15dc0ed83210d3d))) (q (q (w 0xe44597859f0d02 0x183430787cf10f6 0xa8c280819f1612 0x1c6c173869e87a7) (w 0x114c18683170642 0xe442cf85750aee 0x183430787cf10f6 0xa8c1e981a51612)) (q (w 0xf2c1df88610cb2 0x1dd43bc84b30a02 0x1ddc2fe85b11272 0x1df435c8739068e) (w 0x51c3a9877f0e52 0x51e2578a950b26 0x69635583150e41 0xb9e342820d0cf1)))) (q (q (q (w 0x51a1c8c06d106d 0x8ba0a3c4af0b5e 0x2a5a1e9c2c9049a 0x25d44d744af962e) (w 0xcec1e983388983 0x88c08f88de87a7 0x1540aa81e88aef 0x221a2fecadf1306)) (q (w 0x5540f6465582a6 0x221e1a58ad48cf3 0x13f61c0822109f9 0x20540aa81e9066d) (w 0x1e32260c9750982 0x1a6c0e2878d92ce 0x1d5439a875d0e2e 0x19e60ab8678912b))) (q (q (w 0x1c0a49cc0f316b1 0x54c4de4703839a 0x26be0a98a8e92cf 0x7a24dec8150679) (w 0x5c419e89f384a6 0x27de1678a510bfa 0x54c4d785eb1379 0xa6c19f8a64937b)) (q (w 0x15744f64a3786ae 0x13044ba8337122e 0xec0a144c184aa 0x29d44fb855d095e) (w 0x28744d1833d15aa 0x5c41a481790696 0xdac26289bd0982 0x12ac2d88a911196))))) (q (q (q (q (w 0x1ddc12a81470952 0xf2c1df88608077 0x10ac218891c82e3 0x5c4218c4ad02f3) (w 0x1ddc01d8bdf0b2e 0x2b4c5e044af9062 0x130626984e3116e 0x1b92262c31711b9)) (q (w 0xa1419f80770e06 0x131430685f306aa 0x2afc151820d062e 0x1d2c3cd87250f52) (w 0x19642c88a470ec2 0x12bc2d884c11062 0x2f0a260c1470eee 0x27544cb861d0cf2))) (q (q (w 0x2c844b8892315a6 0x51c25484c1059e 0x12a625788310eee 0x1b9403b81b311d5) (w 0x15745948bc712ce 0x13063b0891d0846 0xa1c36182bf0b95 0x1b9403b81b309c7)) (q (w 0xc5c26084830caa 0x1e2439287a9041a 0x16443b0874b0f36 0x14a4292824904b2) (w 0x5e425683cb077e 0x19645ef8831028e 0x1ddc2548597095e 0x1b0e51a82828983)))) (q (q (q (w 0x2b52381c4cf0f75 0x237c241821716fe 0x9643d28b9f082a 0xf2c1df8b4b0a52) (w 0x2f7c0bc84ad1246 0x2c5220ac7770b2e 0x13023d2c42b086e 0x20c425784a9082a)) (q (w 0x342257c5af0953 0x6640ce81e902ea 0x1c820bac15312ce 0x1b92260c797041a) (w 0x20a23ddc02d0366 0x1eea430c1c5062a 0x1abc2fb8655104e 0xa8c10688610502))) (q (q (w 0x1d2c3cd87890e4a 0x9242c88a470ec2 0x5c432c85ad0a52 0x12a40a384931062) (w 0x5e425683bf0796 0x12bc5ef87770b2e 0x2b845758bb28f77 0x14a44188b4b15e2)) (q (w 0x12b41e583bf0a4a 0x165c5ef84a902f2 0x12a63dd8777095e 0x194c1aa85a71625) (w 0xa8c28084c50c1a 0x1c2c3bc8775041a 0x275401d85b11782 0x1dcc3bb814715a6))))))) (q (q (q (q (q (q (w 0xc5c3bf85930e52 0x12a43be871b0e72 0x5d42418bca8077 0x5d60bc86551412) (w 0x1b545d0807709c5 0x92412c820d02ea 0xefc0b885290e16 0x1dd40bc84ad0796)) (q (w 0xec5ef85970ede 0x1ddc0a38739062e 0x1c6c2c987290ea6 0x16bc01dc4a90efa) (w 0x12c42d3886682eb 0x195436a8ba100ee 0x1ce415188610d3e 0xf2e2d6877882f3))) (q (q (w 0x5c4385820d02f2 0x1dd421887290926 0x5d45ef85970ede 0x1dfc3a98777028e) (w 0xec254871b0b26 0x20cc42186f68077 0x2b4c4ea89970c3a 0x2c7a0bac7290ee6)) (q (w 0x16fc2e482050bde 0xc74320853512ee 0xb4258830d063e 0x28341e582a31052) (w 0x1ce420a8bf30d3e 0x1bd43b8851d0926 0x1d4c3b782cf0efe 0x5d425681710e16)))) (q (q (q (w 0x1ca401d87a5028e 0xee25487770b26 0x3cc0a3c83f16b1 0x1ac40dd867282e3) (w 0x5e6085890082eb 0x1b8a18fca3706b5 0x5c21e5c7870366 0x166434f4171841a)) (q (w 0x15456f44158d52 0x1ed458444319306 0x5d633881748907 0x1962249c02115cd) (w 0x246c32644a9852a 0x1a7436986ca895b 0x12c6036868a895f 0x2e52271c07710dd))) (q (q (w 0x19f229ac9410ada 0x8c114456d8352 0x1876035818e8b2f 0xf6a329c069031d) (w 0x251c320469d929a 0x16e02d817e8d53 0x118623084650c35 0x1522232c07d07d1)) (q (w 0x18dc32884bb0776 0x47c4df43bb87f2 0xfbc24b84ba87f3 0x1ac659a818e8ca3) (w 0x1b4e002800b0245 0x12400b822d1409 0x6341428283017e 0xb7c3fd85c9031e))))) (q (q (q (q (w 0x1c33a88ba802f 0x54c0e581968093 0x8b611a8508817f 0x184c1ad801706b1) (w 0x4bc05e818a802f 0x5ec05d40bd81de 0xf601e813a81df 0x2aea11ac15b13a1)) (q (w 0xd1c58442838016 0x149c26b83e88a13 0x135e12a80890532 0x23520e6c1cd14a5) (w 0x23c0f5465f8cbe 0x33c19e4675969a 0x124c09142cd859a 0x124e0a887488247))) (q (q (w 0x1bba385c329060d 0xc1a394c11b022a 0x2456247738646 0x272c44d47bb801a) (w 0x106c0a288e6907f 0x226e3fe865890df 0x22de29283bd1275 0x22ee07981ab1075)) (q (w 0x152246ecb8b0e69 0x6ac47648e78556 0x12ae2558b7a91d7 0x632476c4990971) (w 0x7f415d47cb8f96 0x165c149490183f2 0xa8c45d4597852a 0x248e1fd84ba9237)))) (q (q (q (w 0xc7a4a3c2db0b75 0x209c491494d84aa 0x25d604383e892cf 0x1d02250c5cd0941) (w 0xb8444845cd89d6 0x4bc119801304ca 0x63c098835b017a 0x1edc1ab401386ae)) (q (w 0x26ec26a88ee825f 0x94c12a8977043e 0x2ac444788308263 0xb8c06d42338072) (w 0x280417b4265827a 0x135c1a782650266 0x7d443b838711e2 0x2241f4801f0766))) (q (q (w 0x9963c187388267 0x1dda170c3af0eed 0x29cc09e42e38756 0xbde3e2825508f6) (w 0x199408081f50f75 0xb8c23d434f8336 0x5bc5e689d485c7 0x2b2c06482f682df)) (q (w 0x1eec0b7815d02be 0x22455384cd12d2 0x2a9c171840b11fe 0x5be1718aa682bf) (w 0x10dc21c81330165 0x2a542598aaf11a2 0x2752099c3bf0112 0x1ddc4ca81330466)))))) (q (q (q (q (q (w 0x13341df87bb0a82 0x224553815f02de 0xac415682b50816 0x4cc4cf834e8267) (w 0x2a9c04482b1055a 0x7cc0f882ba8267 0x9cc4ea806282bf 0xbc1f480b306ea)) (q (w 0x1632031c40b0106 0x10dc43b838711e2 0xefc1d988d106d6 0x9cc1cf416f899a) (w 0xe406e80b30286 0x4cc1f1816f152a 0xecc2d88063138a 0x102c17184cd077e))) (q (q (w 0xe7c081888882df 0x12ca119c1430276 0x29c119843901ba 0x18c4e2816f07d2) (w 0x13342d783bf0766 0x4cc20582e30b62 0x33c255406385c2 0xe7c0f88bdd01ba)) (q (w 0x11ec1e782750576 0x374119416f899a 0x28c0b784bf02be 0x24641f3807d014e) (w 0x4cc20585af0b62 0x1acc418416f80c6 0x12fc119816b0196 0x5ae2d889010b5e)))) (q (q (q (w 0x13e4119c4d30b19 0xaec29f8237056b 0x26dc51883cf04ea 0x5ac266847308f6) (w 0x1f405380a302be 0x16bc48c83e707ca 0x18c099840b0b62 0x2e6439d406382de)) (q (w 0x29e2cb86588147 0x852099c2a30501 0xe6c20c415f8566 0x5be1de83a882d7) (w 0x2a7a01ac035027d 0x25fc4ae421583aa 0xb8e18a8a5484eb 0x1ff217bc45d0fa1))) (q (q (w 0x8de12a8295046e 0x17621a7c3171151 0xdd65118337028a 0x6320bec15502f9) (w 0xdd40a2833f0906 0x521bac2a31446 0x12ec25e838b0942 0x209c14283db0142)) (q (w 0x18443ee88690b9e 0x561fa860b0c1e 0x13ba050c25914c5 0x12ec3b7438b8a02) (w 0xea618a82fe8737 0x220a1dfc1af0ca5 0x10e61508069106e 0x120e14d82a3168d))))) (q (q (q (q (w 0x1632157c2af045d 0x2a436144a1859e 0x1e040d686a6897f 0x6ac05144d78db6) (w 0x28e5df86a10dae 0x1db43578ab709c5 0xf443c486e51746 0x1e045cd86a689c7)) (q (w 0x14fe3ba86db0ece 0x1d2a2e7c7690f09 0x1b5a2ecc7a30546 0x21ac1ee46539542) (w 0x28a43c246c396b2 0x55c24e476794fe 0x1b6c48286848ed3 0x229450e47838e82))) (q (q (w 0xb143b947c584b2 0x1c3438c8b428ee7 0x2a4a386c1890d06 0xfdc1ed47d183a6) (w 0x8b61c6822c906f 0x24a440d870b0a69 0x2cc437e84e701a6 0x1c2e167863d11de)) (q (w 0x21ae11c888f15ed 0x66a448c0f90885 0x22a604b8825019e 0x24160b089ad1265) (w 0xfa2499c00517dd 0x24ba1dec3eb077a 0x145a113c2271762 0x14645f644f389e6)))) (q (q (q (w 0xdec3f4841d113a 0x3455588d48a2f 0x2dfc5668111064e 0x2f5428b81510d5a) (w 0x145e1678971132e 0x1fd458184d30f39 0x2c723cec7a917aa 0x16b42298517167e)) (q (w 0x1a6423f88fa8a2f 0xb94076800d064e 0x13d458e88df12ee 0xfac46086fd06da) (w 0x1641f6840d113a 0x25c42ca826b00a2 0x11fe21885ad059e 0x13d446f80ed1269))) (q (q (w 0xfac37e8b1d06da 0x13c1f6889d1182 0xcf447f876900ae 0x16b4167897108fe) (w 0xcbc331879c88ff 0x864186856705de 0xc1c5408b91162a 0x19e40ac80d70616)) (q (w 0x2f5416780cf10b6 0x1a643978a328ed3 0x25dc08187c1061a 0xb3c10f885110c6) (w 0x1c2a3fac983067e 0x10f43fa86c909a6 0x23844c1826b059e 0x108c08b84508d93)))))))) (q (q (q (q (q (q (q (w 0x1e74356470b86f6 0x1da43858b1d0d92 0x145c2d6847f17aa 0x145e0a88b3c88ff) (w 0x11fe51e85ad08fe 0x16562ca88ff0679 0x165419f83ed04e9 0x119c0e282cf0862)) (q (w 0x2c34435830a84eb 0x17fc2b386c98f82 0x23844c1826b067e 0xc8413a8bd50ed2) (w 0x714167897108ce 0x9ac16786c884eb 0x2cf2364c98311c2 0x11fc51c85ad04ea))) (q (q (w 0x35c3644275947a 0x9d428b447f962a 0x220213ac5ad147a 0x237c27d80210aa2) (w 0x2b7a28bc22306fe 0x2f84291890b0db2 0x103458d89190e5e 0x204a364c1b3033e)) (q (w 0x714364866f140e 0x2282364c19f038e 0x19f440981c31426 0x1cfa0e1c19f000a) (w 0x2e44485832304fa 0x1b240e18b1b177e 0x237a0e1cae1033e 0x2b7a13ec02b0052)))) (q (q (q (w 0x148c354c4bd0d52 0xe741f483eb07da 0xc34086811f0042 0x1aa2364c27d15c2) (w 0xfb458e852308b2 0x8c11388cd07d6 0x1b241858217043a 0x25c459e81c31472)) (q (w 0x1354570830d059e 0x9f42d681b90a2e 0x16c45208a3d04ea 0x70e00283b28373) (w 0x2b2c1a58af10b65 0x2cc42918adf067a 0x841de83eb0386 0x14167811f0232))) (q (q (w 0x9d613e8ae1000e 0x18c441384910735 0x2da420d860b0c22 0x228451c8b15033e) (w 0x16cc246849d0b02 0x29cc0a28ad50696 0xc342918adf067a 0x87432c821715c2)) (q (w 0x2c0c167830b074a 0xef41f581c307da 0x8740118223044e 0xb3c13a830b042e) (w 0x1232113c27d15c2 0xc2c4508217110e 0x1ebc3714275859e 0x21ec5a08a47077e))))) (q (q (q (q (w 0xd54305860f0bae 0x1e0c51c86590152 0x43408c81230cb2 0x29cc19f827501da) (w 0x134c2918adf067a 0x2b841868007059e 0x132c26383f90386 0xef41f5881707da)) (q (w 0x2c0c2d7827d07d2 0x2e32091cae1044e 0x21bc58a41c38046 0xcbc22e82ef111e) (w 0x204427d85870ebe 0x3b41678b0309aa 0x1cd40d5875111be 0xbdc3af42278d36))) (q (q (w 0x1d6440883290eb6 0x23844c1888f04d6 0x182c2eb88eb028a 0x89c3fe86591006) (w 0x1a6c3a886d10356 0x237c086811f0232 0x2b84186827d059e 0x89e39a875d0386)) (q (w 0x92431e87030265 0x1eca13aca7305de 0x2ebc581833f099e 0x1d7c28082750eb2) (w 0x1cd4151875b061a 0x2c141a586b684eb 0x27ec3b08765122a 0x162419587550eb2)))) (q (q (q (w 0x1413a85af064a 0x1d74570830d04fa 0x196410b82050e6a 0x48c1138223043a) (w 0x2c0a13ac1b90386 0x89c111827509aa 0x6e457081c30246 0xb3413580d08247)) (q (w 0x89e1f086d08447 0x9d62c08af10c79 0x1b4c2d989e706a5 0xb9458184d51182) (w 0xbde4bb82750862 0x2b5428d84f9070d 0x9d417b83270222 0x14402c83eb0f5a))) (q (q (w 0xb944bb826b04b2 0x19c45b041118862 0xd4c205887d14b2 0x62c52c427597ee) (w 0x200c30582f78bae 0x56c07681451472 0xcf402782990cb2 0xe6e4bb830d059e)) (q (w 0xe6c1ab87b70dbd 0x56c02b82751472 0x44419e814502ae 0xcfc4bb82e5061a) (w 0x3b416785950862 0x2c2440284ba8223 0xa0c2058659141e 0xfb41ac829b0e1e)))))) (q (q (q (q (q (w 0x18dc305804f00aa 0x2fdc205817484eb 0xa0e141865885cb 0xcfc17282f704e9) (w 0x56c0ab81450862 0x3b416785951472 0x135422488ee84eb 0x2b6a172c3eb0ff2)) (q (w 0x13d42b082c309ce 0x1641f582e50432 0x2384421826b00a2 0x10c4167811104ea) (w 0x21ac56a87948223 0x8e416788e104d6 0x2aac425427585d6 0xfac58184f515aa))) (q (q (w 0xbac13a8057009e 0x44418583070472 0x2c9a088c2cf0862 0x22c45e2866b09ea) (w 0x8e41778ad50ab6 0x160440d83690616 0xc1c27081ed08fe 0x102c38042c3859e)) (q (w 0xb96428866b0132 0x28e217bcb6b0c15 0x133217bc2f706ae 0x19417b819f007a) (w 0x16cc40d84330586 0xd7c0a281590192 0xcbc186833f04ea 0x7b423f82ef0b02)))) (q (q (q (w 0xc1c11c84e10222 0xb9201ec2cf0616 0x16042d9881b06d2 0x2c145e284f5110a) (w 0x2b5401e8af51012 0x7b423f82ef0ab6 0xc1c11c811109c2 0xc1c58182cf0616)) (q (w 0x3440f4403d859e 0x26ec4bb40c995be 0x5fa068c8ef1606 0x2ac20080a50f4a) (w 0x63c5cc8bce814b 0xd942b885af14b2 0x17dc2e380a5123e 0x1fe40328099050e))) (q (q (w 0x86432c825d0a46 0x3b44bb8131040a 0x31c0898103173e 0x88c56a82cd0492) (w 0xbcc06782cf0d66 0x34427081ed08fe 0x296088803d0192 0x1fe448f840b0131)) (q (w 0x2ae12e84d30a46 0xd9405582550eed 0x2942c085710b66 0xb34089822305e6) (w 0x13845cf81ed08fe 0x44401e80c901a2 0xf60dc81231482 0xc1c18582751305))))) (q (q (q (q (w 0x1f4c40140a5859e 0x31e50d88028157 0xc12067c077002d 0xdbc21f40d18942) (w 0x85c19480d08223 0x6e610e86588247 0x4ba064c4310191 0x4be36a873904ca)) (q (w 0x21b2111c4e51655 0x68c33e425d88ca 0x5d60ba86b50d9e 0x68e3a581b30f11) (w 0x2f2213ac15b17b1 0x764255414f829e 0xb961b187108587 0xb8a031c1db00c5))) (q (q (w 0x6bc21c42e38356 0xcbe00388d6860b 0x9721afc19f134d 0x6b45cd425d800a) (w 0xefe26b853e8737 0xa5200ac06d0029 0x15cc0a843e184aa 0xb961b382e482a3)) (q (w 0x52024c1170091 0x3142bc4015837a 0x166431a40c58882 0xd9e0ac885d022f) (w 0x198a1fcc5010fcd 0x1fcc365443988b2 0x5960b2813e887f 0x27ea23fc40113f1)))) (q (q (q (w 0x287c1bd80050f56 0xf9a255ca19142a 0x13ca1f3c7ad1352 0x126434f4397872e) (w 0x12f425d845b1746 0x1a5c39544d7887a 0x13ce5f1878089cb 0x1c6a28bc5411275)) (q (w 0x1c9229fc69f01e6 0x14fc2c886af01e6 0x93e12785968b03 0x159212dc67704b5) (w 0x1dfa2c4c42305a6 0xb6406043a7874e 0xf2e1e587488b2b 0x165e51a80a91041))) (q (q (w 0x2fea219c4330ae1 0x16944b345998fb6 0xaac1ac86fb0c22 0x217c11f89768b4b) (w 0x2c3c36b46358422 0x19c624c87608cc7 0x19de36f80770eb9 0x293c10689c31115)) (q (w 0x19c633887528d2f 0xa62157c2b3055d 0x72c58d42b38cea 0x1494111852c8ceb) (w 0x1ff40ac84de8447 0x1aa65cb875c89bf 0x1a9a109c2130cb1 0x6ec34146b581f2))))))) (q (q (q (q (q (q (w 0xf161e286bb0e76 0x1ade3a283f30e69 0x50225bc959096d 0xd74023416582ca) (w 0x13b2023c3d70772 0x2034272435d895a 0xee6268877b038a 0x12e425e83f1093d)) (q (w 0x1a3c19086e287e3 0xc1c566811d093f 0x146420244ad861a 0x1632202c371113a) (w 0x3740be42c98592 0x1b4152862482fb 0x14664a0858c89cb 0xbb60a082ed0275))) (q (q (w 0x1962364c5630b19 0x2b7c2c646d193b6 0x155e2ab858c8da7 0x1b663ba8b830ef9) (w 0x1c0639c81af0d01 0x3002381c2370cb1 0x1c2e36f86e315de 0x1c3e371845d0d1d)) (q (w 0x14c2113c2270e69 0x14c63a2867d0152 0x9b613b826d15bd 0x2a2a13bcae506b5) (w 0x134c42d4711800e 0x1074236844c8e57 0xe544fd896c8e5f 0x1aea269c4d306ee)))) (q (q (q (w 0x2d742ee473f836e 0x187630e83f500d6 0x27323acc2491349 0x10240544769902a) (w 0x6bc36f477b8816 0x277a343c7450d0e 0x1f8c1bd8783875e 0x13dc2c287268f2b)) (q (w 0x27741ca836a89ef 0x16161788182872b 0xf4401ec03d0b19 0x1e96214813a8f3b) (w 0x1b063cd83470d81 0x1632380c7010da9 0x1ebe1bf87ad94e2 0x1ab635681ab0dc5))) (q (q (w 0x16323d9cae10b19 0x9ec292463d8c7a 0xfec2d2406180c2 0x14963ce883084f7) (w 0x16da2d2c3ab1315 0xa6c5bc45b78042 0x2df23cec35b06ae 0x10bc3d247b78646)) (q (w 0x35c06980a48f4b 0xb3e16788ef1662 0x2b0a3e0c64d09e1 0x9923e9c005011e) (w 0x18c05c42658b22 0x1fce2058083005e 0x1b1a3fac08b0cb1 0xa8c254414d829a))))) (q (q (q (q (w 0x7e446444a98536 0x20262ae82d68ff3 0x2af2406c0271449 0x16da123c4f9048e) (w 0x184c4b54811881a 0x223c09e48438c82 0x212e06b80cd0d66 0x212c06d80df0d65)) (q (w 0xc2c19a829881bf 0x2146048821d033a 0x143242fcbb90a4d 0x2332286cad915aa) (w 0x285450c8993004e 0x21ae1de836a90c7 0xd94235841d1239 0xe4e1c9891c90df))) (q (q (w 0x7b4211811511f9 0x13843d58093011a 0xdec2dc886a89c3 0x21ae1628b308b73) (w 0x67230fc61f1489 0x2164491487d81da 0x11642214859854a 0x843fe488186de)) (q (w 0xc6c17f4887804e 0x224622e88909143 0x1802460c32b060d 0x12f2300c819062e) (w 0x18ac31b8443111a 0x20da25ec5db0bae 0xd94202461f8c3e 0x10dc2158562880b)))) (q (q (q (w 0x10de463858c8857 0x17cc19e85c30cad 0x273c3bb4563850a 0x125c2f342d785ae) (w 0xdc44ba4657892a 0x1c7240cc40106d6 0xfd447d48379146 0x8c4142488d86de)) (q (w 0x176c2e182071602 0x2d52103c5dd0bea 0xa9457f423181e6 0x228e03487a30f36) (w 0xba2463c8b90339 0x15942c642e989ce 0x15960358bb689cf 0x1dda272c3f709c9))) (q (q (w 0x1632464c58d0cd6 0x1ab43a448d59346 0x1c46388858c8d5b 0x158437e896f13dd) (w 0x14aa42dc2d310b6 0x1962132ca5904ca 0x19417b48d7939a 0x1ec32c42f79162)) (q (w 0x15ae2b5858c80f7 0x2552477c6970d99 0x19ba139c27304e2 0x1a3a337c6730356) (w 0x19be33781c1035e 0x13aa339c6d90ec5 0x16443b687a9156e 0x1d12339ca4f0ce6)))))) (q (q (q (q (q (w 0xd2456a45cd8b9a 0x257c2b788f08db3 0x2196432858c8adf 0x1632162c2c50b19) (w 0x15842c642cb8596 0x157e2af858c8ac3 0x163240ac8150b19 0x156c2c6455d8aba)) (q (w 0x107620e858c8ab7 0x1632210c4210b19 0xb4c2c644238846 0xb46168858c85a7) (w 0x163230cc6190b19 0x237c2c6463f8c7e 0x23c64af858c91bf 0x16323ecc7d90b19))) (q (q (w 0x1bf42c648fb928a 0x23f64cd858c8dfb 0x163248cc9610b19 0x1fbc2c6491d930a) (w 0x247e4ec858c8fdf 0x1632497c9dd0b19 0x27c42c649359296 0x25164f7858c9283)) (q (w 0x16324a5ca690b19 0x27242c64959959e 0x24b6496858c92bb 0x16324afca2d0b19) (w 0x280c2c64961962a 0x1ffe3ff858c92cf 0x16324b4cb050b19 0x24ac2c6496b9606)))) (q (q (q (w 0x25b6598858c9257 0x16324b8c9cf0b19 0x2dfc2c64977966e 0x26165e2858c92ff) (w 0x16324c9cb290b19 0x15dc2c6403b8076 0x10c6218858c8aef 0x16322fec5fd0b19)) (q (w 0x13142c643d387a6 0x2386470858c898b 0x1632007c00f0b19 0x4c42c645358a6a) (w 0x260e4c1858c8263 0x1632052c0a50b19 0x70c2c640c98192 0x9f613e858c8387))) (q (q (w 0x16324cac9990b19 0x9b42c645898b12 0x18d631a858c84db 0x1632269c4d30b19) (w 0x1cac2c6486b90d6 0xe561ca858c8e57 0x1632270c4e10b19 0x1cbc2c647698ed2)) (q (w 0x21be437858c8e5f 0x1632167c2cf0b19 0x19ac2c6499794de 0x10ae215858c8cd7) (w 0x163242dc85b0b19 0x15bc2c647738ee6 0x16365b1867c8adf 0x14cc43d838f0a95))))) (q (q (q (q (w 0xe3e1ac86fb0c1e 0x1dda299c11b10a1 0x1bee048860f8ffa 0xcfc4f6855d066d) (w 0x28f451c87130eee 0xa6c14480af13d2 0xcd42b04289833e 0xa241f0895109aa)) (q (w 0x114c23c857f03ba 0x88401589fb118a 0x142d7849d0df6 0x66c54789af000e) (w 0x2cf2110c0910236 0x184c12a831f062e 0x1ddc51c84b90c82 0x2704110819f147a))) (q (q (w 0x66c26484530a66 0xac4fd80910236 0x27ec264849d000a 0x66c4d780050056) (w 0x26da110c0910236 0x88430742898aa6 0x2e743c442218122 0x12144f683668a67)) (q (w 0x56c110815903da 0x5cc17880ea86cf 0x113406d8135086a 0x284416989450846) (w 0x1da43bb40db822a 0x263a075c3670442 0x1ddc11b8a7d15aa 0x3ac045825313ae)))) (q (q (q (w 0x95c4f140eb86ce 0x151a09ac0050116 0x2d520b9c549045a 0x254c5da4221838a) (w 0xb4e4a68658845b 0x1f82178c36316a1 0x1b221b3cb5b08b6 0xbac19640d581aa)) (q (w 0x2b423d84cc886b 0x2b601c89d500be 0x25e222dc41d02c1 0x8cc4fe454793fa) (w 0x154e15086248a93 0x134440581c70cf5 0x2d840db84148c1f 0x6ec0084415894a))) (q (q (w 0xadc02e80ba894b 0x2bcc4a986ee8df7 0x71439f47139512 0x1cfc55c873a8e7f) (w 0x147c2b0473f96aa 0xfe434c451f866a 0x1d143a487150e82 0x90e12187ba87f3)) (q (w 0x22c0488a6b0df1 0x29dc0de84ba8117 0x1bba0dec7890d16 0x1f8600886f9038e) (w 0x1e1a3b2c7650ea9 0x3ac32c45598ab2 0x202e131824a8f0f 0x7fc10081fb171d)))))))))) (q (q (q (q (q (q (w 0x7fe1fd88e683f7 0x204c03e8be50df1 0x806423857a80fb 0xeb45f648478882) (w 0x2d521d6c1fb080a 0x5fa202c66f0ada 0x16a026c04d00ae 0x76c266405b83aa)) (q (w 0x228c345456d8816 0x228e5de87a890a3 0x1c92152c2a51685 0x6bc396485190a2) (w 0x1a5c0348b430bf2 0x293c5a088870cb2 0x1eb40768a471062 0x1962396c029004e))) (q (q (w 0x1cb414d80a9100e 0x29642db83ed004e 0x141f583690766 0x109409580290042) (w 0x16da396c52501a6 0x1494095872d0832 0x34c212836906ca 0x1a0c49084ba8e5b)) (q (w 0x2d0c1508a388d07 0x221c32c86971026 0x3b43d688311682 0x14940958029004e) (w 0x1cb6069872d0b62 0x840148005164d 0x23143968a58918b 0x10941b485250256)))) (q (q (q (w 0x1f7c220472d81a6 0x1dbc39c84590fbf 0x7540a148c58efa 0x211c24d830d0d8e) (w 0x164455f87a91146 0x291c58e80ed118a 0x12744d5449b947a 0x162c0a184ff03aa)) (q (w 0x19641068b6f061a 0x120c2ce8733110e 0x1e6c392874b0366 0x8400d80270b22) (w 0x13fc5ba89aa8287 0xc3c189858b071e 0x120c22b8277061a 0x1dfc5d087390fbe))) (q (q (w 0x1d3437a87710e36 0x9c0768a470286 0x28f401085b707da 0xecc3d68a590936) (w 0x106c2db83eb07da 0xa40138005163a 0x109c1b480210036 0x2044212842d085e)) (q (w 0x1cb44f08a790ada 0x1494069812b024a 0x4ae2c88834824b 0x11fc23281438dee) (w 0x107422480d30802 0xa920eac1fb024a 0x1a043bc888b0362 0x236426041b18daa))))) (q (q (q (q (w 0x1f40c788750bba 0x14042fc407d80ca 0x1b6c36f86e3041a 0x2a4032807d0d96) (w 0x14a432c83ed0a5e 0xeb4047805107ca 0x1f620e8993075e 0x9de3ca82331415)) (q (w 0x1f2152c9b90ac1 0x9dc0ea80d301da 0x4942238449021e 0x21c452c407d8a4a) (w 0xc3440980a91472 0x156c1e3836b14b6 0xebc45383ad0a52 0x196404c886d0f7e))) (q (q (w 0x2660fd8065083a 0x1f404c808f0285 0x75422480d301da 0x271203ec125021e) (w 0xfac1f483af113a 0x1124069810f00fa 0x1f60fd8125083a 0x23e3c28a2b0e19)) (q (w 0x23c0d8859110a1 0x196438c80ed14b2 0x227401387ad03aa 0x4843f8841d0892) (w 0x111c069852500fa 0x20c2047c1fb024a 0x1f4090808f110e 0x1f63bb80d30a4a)))) (q (q (q (w 0x2712047c1af0ddd 0x1ddc01080998b62 0xfa20a1c0d300fa 0x494224814308b6) (w 0x116a0a1c1fb00fa 0x50c224825d03f6 0x1dda03ec12500fa 0x11240a1807d0f06)) (q (w 0xb544ae407d824a 0x22143fc852304aa 0xa440382990c92 0x25c06984851376) (w 0x13d44ae412580fa 0x24cc3fc829905aa 0x56c4d088c300aa 0x16bc2658825024a))) (q (q (w 0x25c204840b01a6 0x7ec0b0841d00fa 0x6d441d83f880ab 0x5345aa8b410d2e) (w 0x24c01489e70fde 0x1ddc2ef89c5140e 0x20c426589c10b5e 0x34c076841d163a)) (q (w 0x1dec204840b0806 0x15432c807d02c2 0x7b44ae405583f6 0x4960698a0103ea) (w 0xfa40cc84491225 0x16dc092808d11fe 0x15403e80d30b5e 0x28ec3c480558a4a)))))) (q (q (q (q (w 0xfb447c412580aa 0x49c1ce85b70882 0x34c20d80ed163a 0x4942d6852500aa) (w 0x46c0958a088287 0x34c3bb83af0286 0x293432c414380fa 0x10ec242884f0bd2)) (q (w 0x3b42f687290fc6 0x1f408d852501a6 0x50e0a182e1088e 0x11044a78b531745) (w 0x135c4e08637108a 0x24c01483e907da 0x4940a18b1d024e 0x1f4069841b01da))) (q (q (w 0x7d400741258a4a 0x34c1d781f303e2 0x1f4092810b020e 0x24d2092c77703f6) (w 0xb540fc89790a9a 0x95c37e8991175a 0x25c4119891903d2 0xe1c3bb812786d2)) (q (w 0x1124014842506ca 0x50e092852501a6 0x7a40f6852d0eed 0x24420d8c12501a6) (w 0x6d603e81250286 0x6d40d8809307d5 0x4960a1812500fa 0x1bac37c81a70679)))) (q (q (q (w 0x7a402a8a01024a 0xee20a1c07d01a6 0x6c632e873f130e 0x1f4083812500aa) (w 0x10bc02641438286 0x1cfc203881911a2 0xfac1f483bd0cba 0x149402a8a270892)) (q (w 0x50c0468125033e 0x268202ac1fb00fa 0x177c2cd41b5833e 0x6d41c383df024e) (w 0x67c069842506ca 0x1540858143000a 0x156292812500fa 0x23402a88ff0331))) (q (q (w 0x4940cf807d0286 0x12e0258b8080ab 0x1f6a03ec1fb06d5 0x7ec0b0412583f6) (w 0x50e0fd88ca824f 0x23c20b0c1fb08f5 0x7ec00641b583f6 0x260fd8008801b)) (q (w 0x11f20eac1fb08e9 0x7ec3f7425783f6 0x9de0fd88cc84bb 0x103a117c1fb045d) (w 0x7ec56b42e183f6 0xe3e0fd893686d7 0x1d6c1fb15ed 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1825580289944514897476308764278790),(4,98967590600839),(6,98967590600843),(7,1026938374865649832),(8,657604719695413264),(9,239478555724302879372056982676053456799775627191435274),(10,53337301812014360908795231627752177681),(11,71946493676246668789299004826024402958),(22,12987016787981905813536),(26,65289410679054060817121415),(29,14832820430),(30,12550856782),(31,515043509127709532471063355532),(35,55497419007054343473973257905663180870),(36,8486470661088258408595),(37,1080993116742328459),(38,8117481711128026448011),(42,14161666199),(45,66496713050082214595928203),(48,8855495625549374685325),(49,8412728721339046895761),(61,79724190720046),(62,14228750536),(69,8264929562377642434593),(71,5387070839941260107793),(76,1058469617289216134),(80,1058449279075737739),(81,123155906756641),(82,102816619380886),(83,8486322025807008301102),(84,131951059410991),(85,299616552525263421529146122272),(86,564568665895151981096003018889),(94,708186330525489717430808944659),(95,842260552030011537),(96,282270278373146871828672757766),(98,511841506800300719987525046715560516452374),(99,279794095989347741577211330592),(100,846779546565009542),(103,71946493708433412669367604883407241247),(104,102816686727334),(106,134154512720019),(109,968376734893424787),(111,4381463517766556177396218415202451),(114,65289853400927223210492040),(117,118210050777247),(119,547232368480420023590592848008),(136,12618523262569463603279),(139,1053922586415644763),(145,1121499123834757255),(146,119311441690777),(147,123709286916303),(148,4464548965583463874585),(149,80273610948699),(151,47758325664285805351485462),(152,6899911046515867869335),(153,11142342363015744405542),(154,8671005642625087955083),(161,123709622509772),(163,195611453197918226425913270294),(165,86441553801713007995387935),(166,1277980),(167,824246153520504977),(168,1035928528602734689),(175,1085494515534741673),(176,123709622419609),(178,65288783368159464466333832),(181,8855446081008154804368),(183,7564079388915934544008),(184,255039526444008785631066185753),(185,61146921975065661993044060364001869858),(186,86871888756769),(188,968361341327909006),(190,56826413324833400894414988),(192,9150620989089882620001),(202,6899802946929194852494),(208,86871888822305),(209,123153624080415),(210,8855256894083166642233),(211,6899798441129268748321),(216,1008920126656020513),(218,1117021915708031186),(220,100616522227758),(222,106393737195253085651042333),(225,102816619290759),(230,1013412731167154326),(234,136903762043084),(241,792727003308638254),(243,91819019944070),(244,94018043199622),(245,98416089710726),(246,124804368777350),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(253,229),(255,13577312604388260847633),(256,1544801199621603384),(257,194621209395299),(259,86743637538542289527496718),(260,2089335797133173826439968242941962),(261,13208413748962376736809),(263,11031603344631304355874),(265,92919940833326),(266,65289410557456870878118033),(272,83569393803297),(273,1058470170803470504),(274,819750800968704134),(275,927828394858102817),(276,1035927981128999046),(278,554662123266328911722218397792),(279,98968060395688),(280,83566574952471),(281,15772475619),(282,1058448728715944075),(283,1058448728514699406),(285,126455515504777),(288,594274089419844137426158207116),(289,8597209658031483486350),(291,9150666051479267647654),(293,10994736881380184383498),(295,71032878224385271357874344),(299,136903761952921),(301,56221766037669437796352171),(302,9150666053678626570438),(306,10604478497),(308,1026919682966642856),(310,102816619536525),(313,544757696995631995089851752600),(314,842260551895662620),(315,968387729405624455),(317,37783101264002722077868049),(318,109413957820551),(321,96767426256942),(324,136355079987377),(338,74962256320739760146055346),(339,11806208971389213605905),(343,8892357563211104788655),(345,7637758287067730985106),(346,129208187412646),(352,26296202859679909463449626),(353,8301958157414907936913),(354,12282405043),(356,12550840499),(357,12148170899),(358,842273747041968275),(359,124259176767671),(360,12282388627),(361,96722736381093845670412320),(362,837769598330101906),(363,69822919409623810784313490),(368,123709286916241),(369,2398324453952106733582),(370,118210990121095),(371,8486322008206566809616),(372,134702188298408),(374,7969808679346279465096),(376,1117015867454496920),(379,467994231737766935171998941210),(386,2398328957002448101393),(399,96720965439677298989531168),(407,8486326528306452881555),(409,851278747542053002),(416,123617277192009961460531234),(423,36572404367797585294180384),(424,1117024664621293736),(430,31435871780642546117820438),(431,557138004341023851702978617377),(432,14942313105852063088706),(435,240186664709775253519741476889),(437,6899911046515666509959),(442,463043376060961994285355622414),(449,7896161342680993431751),(452,59822521789457141373682874577469112358),(453,299615645461810701747874029590),(455,6899893026069574566044),(456,11843165506083527901201),(457,8486475169637500330190),(458,1058472921327673548),(459,131957033328807),(461,436899197472727065),(462,1117015867252736089),(463,1080965627274182828),(464,614090803558139179633424580776),(465,65289669010057027776749704),(467,128651182596171),(468,11437274089914821189654),(470,98967590625448),(477,15200626076826045120544),(478,113813212414094),(479,8486511197881273352294),(480,129207784546474),(482,123155772473377),(485,1117015863494377505),(486,134700644655253),(489,8412562077157583814810),(492,15237519564973598654478),(494,12322780866295170981919),(496,1058448728581857422),(499,8744783628215493673102),(504,8276094665860160089353458796740640),(510,3383607),(514,711652313672196127),(520,1085492868750647441),(521,299615645646426766220542205984),(522,128653330677793),(523,8892344068353730928655),(526,14430150867),(528,14295916691),(529,14430134419),(533,14832804018),(536,103366643867787),(537,136355885293748),(538,1116996623853338792),(539,118761685508243),(540,36574286124867380379582496),(541,968361341193633816),(543,819742001720664094),(560,123314123386405014953541657),(561,12987052816778052313120),(576,1085481321395208337),(578,7637740263871517638790),(582,86871888846983),(585,9150620989088540139584),(590,15033663581),(591,9150296712868308394014),(592,12550856883),(594,44131105699797613446176797),(596,765690009562390577),(597,571997215260460432665081200814),(598,74961333740315296645193758),(599,963870386419859479),(600,648586521364258831),(603,29319845722928921512116294),(606,710640149700285549333606301718),(607,91282754745888277596069930),(608,8855473083357954695207),(610,127243907094936548807204902),(616,1523776),(617,1058472920455127178),(618,15705358563),(620,8523350641186648252554),(623,581891969423525057927769604234),(624,69823841881953629843873951),(625,4665508870660845252996294051749920),(626,34155954825249060334985233),(627,15168323762),(629,13208413754460270772294),(631,31435871654542306642878486),(633,1035951070201561121),(635,1080990919330308294),(638,1040455773166362759),(643,10551929453568162258958),(644,96718677764131256539545629),(645,117570471175457090184601610),(646,75264524642111064458494120),(647,8892398125847945208020),(651,8855495625551656878252),(652,134155586945236),(653,1117024664621220008),(655,9003078590287115018395),(658,1695927),(661,85770228736031),(664,911196409776442062087184187439),(665,1117015863091757145),(666,75264045004239455439388840),(669,1058458625931321514),(670,8855504637145870639246),(671,819738701105192983),(672,131957301805228),(674,13577312604388730871887),(675,594282251809214597388112937128),(676,1080993118688862383),(679,129207784317098),(681,2089303614924388980454844436455438),(683,115),(684,136354475212893),(686,15235440819),(687,16376414418),(688,16376414386),(689,3793231542041892811781556156940302),(690,100949475365900790123454481),(692,2515308503280075497729613917339700),(693,16712114389),(694,8302025743848468324497),(695,9150643533481265217717),(696,136355885252788),(699,1040449723973427335),(704,100065758928919),(706,66497598520821549844570252),(708,124259243876499),(710,1116992772810154000),(713,59),(714,282270278373169389826809610246),(715,4868288383930469227183953877917722),(716,564565645203929936007949082760),(720,37783396393906147640672288),(722,71032730763038616022532234),(725,888878731603387024313852297264),(730,1360184397399375886),(732,69823399137573463825432678),(733,2312442300355490579888528234397714),(734,15089733908562725388294),(735,14647165183078376472610),(736,15089887040847405711394),(737,3449143),(738,1445717610041311280),(739,3514655),(740,3547439),(741,750248187656341085507639566350),(742,108207716328559133046915136),(743,8855446079355061403737),(744,3449113),(745,3547417),(746,14206428078128464511811598),(747,3383583),(748,131949717233711),(751,932347937941610635),(752,26599578134303431016497166),(753,3186987),(754,711649014735487006),(755,14315123807345938333762),(756,1035908187906162790),(757,788217906391629963),(760,10551974489564368805902),(762,3481903),(765,98967590600828),(766,846779546565058694),(767,36574286084320138514333728),(768,36572404390318332344320032),(771,3547447),(772,702641815480746012),(775,123157785739297),(777,3547457),(778,1116972981198831736),(779,87421711753363),(780,136354610184402),(781,15052993570294320398402),(782,255044967754003262176997064721),(783,34155991682703462462791694),(785,24181431311140196295327758),(786,255041945181199821217651351566),(787,1069686582993772866731728175118),(788,29319698112917294823981078),(789,3449175),(790,3514711),(792,3383643),(793,86871888592929),(794,1058448729051619497),(798,134155586724023),(799,1058448728783151238),(802,2941281),(803,3449191),(808,12986944727088460570656),(809,123155906273310),(810,968376734893449369),(811,117269494288334069109948482),(812,1425454),(814,123155504037921),(815,8486326530506415587471),(816,65289853522512868277403784),(817,8265069173412978876431),(818,87421443252359),(820,9150409306712719835270),(821,129208120131762),(822,26599578080260235488083990),(823,711652313672458273),(824,113256207982670),(825,886440030015614541320537522255),(826,824246153520488583),(827,8855364983772758269967),(828,1022419930287661190),(829,12483428368),(831,927828394321231905),(833,12987516713378261499920),(835,1080950781652107297),(836,106394622638973023098249248),(841,684627416971264024),(843,126456051392551),(846,100953275899579284265820174),(850,810742502202212376),(852,8855473096552094556231),(854,1116979579208007713),(856,14508844018487257410486286),(857,842272098311438490),(858,8486186877130685997079),(859,1080977166776803392),(863,54408008319310178454085665),(864,1035913683047817277),(865,23879015370789649801011222),(866,8855139800492855271457),(868,16376283314),(870,34154552733070276633559054),(872,1058449279075696686),(873,103366643867818),(876,8375673092609590755485),(878,1053965468711075873),(880,6899793937529641377825),(884,450658537199416747288189943862),(885,102264380407942),(887,80273610948672),(889,927821796849270862),(891,80273610948698),(892,1008886590141939808),(893,72845455256526777952116872),(894,15168348338),(896,86871083008033),(897,1058448728111824942),(899,842261101920067731),(900,100949475365906288218857546),(901,7261716728910819167369514036420638),(903,9150296712869919252510),(904,1035946125620854931),(905,7932820615057198161984),(913,9150620988537844391975),(915,9150666051479267909830),(917,129208119681171),(919,118211795427478),(920,1085463728873414795),(923,1035945575864393792),(927,123155772538913),(931,1085496716705276043),(940,1950152650050027534),(946,8265105228602035347534),(947,1080987069696835665),(948,8670811983991410868358),(949,1058460275534192779),(953,100617461899414),(955,234),(963,118210050646062),(966,2292152473388800892537029227970585),(967,1053941280395296874),(974,792352958149339777467081490464),(975,1917052),(978,7859263322892843270280),(979,10588994101595125514272),(981,69823878775441777262977166),(982,129208120033446),(983,1058472919917969543),(984,3383655),(985,102816686727303),(986,2629919),(987,55315034689386229911437448),(988,79169199677487),(989,8412526041763293757582),(990,19647258394225192691089440),(992,1945611670450126886),(993,1058459725644046478),(994,1080993118353318027),(995,1589806406348177440),(996,2941215),(997,19647110820264355939172366),(998,19647258394216945615552526),(999,3449209),(1000,8302003207705168330897),(1001,8486434621845811880075),(1002,36574175493949131160223792),(1003,9150593986187708997784),(1004,129208187412678),(1006,3383599),(1008,8264798949741574537249),(1010,13577312604388730609711),(1011,4464580488031405129753),(1012,1040450275608510671),(1013,27203930336646697224339496),(1014,11437445227251558137903),(1016,972895730972352647),(1017,68917073685200126321238151),(1018,87420772114478),(1019,8634008580482332352650),(1020,131953543487632),(1021,3547423),(1022,1058448728514674830),(1023,102816686727318),(1024,3023151),(1025,11806425149669892284448),(1026,1080949679992873053),(1028,562088555572449353610422337682),(1029,10994750418568285085706),(1030,127008760848519),(1031,1022417731398590602),(1033,123155906691105),(1034,102816350814342),(1035,1013423728900579470),(1037,136355885252793),(1038,109962371203209),(1039,1062978716488294539),(1040,14508844018487257410519054),(1041,1013428124329910414),(1043,3514721),(1044,279803768724178326555694850080),(1045,1445708812874547232),(1046,3481935),(1047,29319845686869884500394006),(1048,186),(1049,707150362641645626),(1050,80273610948732),(1051,8264961083723387428887),(1052,19647258430258388293517334),(1053,19647073926779507122053142),(1054,2810167),(1055,136351656902713),(1056,2810143),(1057,13023964330318157512736),(1060,10588822942266880737311),(1061,4381522941609189070584480781222035),(1062,1891538234929102862),(1065,896312544523829383),(1066,1085496714557874315),(1067,842270997591875723),(1068,279803768724034196522601160718),(1069,136354609979539),(1070,842260551895662682),(1071,1080993118353334442),(1072,279803768724178326555627741209),(1073,571997215260460429914624344232),(1074,129758144553130),(1075,19647258394225192422604814),(1076,3383631),(1077,1017931175812309138),(1079,1121522765482598606),(1080,19647110820264355939139598),(1081,4612122915974116933661),(1082,14508844000472858901004302),(1083,118211795427475),(1084,842274297670213779),(1085,3481969),(1086,87421510336535),(1087,1080987070167130256),(1088,103367622153040725921095702),(1089,11806208971939372072977),(1090,1053956125546889354),(1091,1058448728514551943),(1092,136351858475181),(1094,255044967790932804960025493521),(1095,102816753819802),(1096,12618117929805699014681),(1097,1693488165703065656),(1098,4868332964280395761704454691864623),(1099,13872496542762679066649),(1100,23878683284360327426474001),(1101,1058448727910498350),(1103,13208332681418425950255),(1104,11437526291493953937430),(1105,1117015867252506713),(1106,129207784136843),(1107,129207784038539),(1108,932341340871843987),(1109,96718529974000387191210001),(1110,279794095952431733781381193750),(1111,19647258430258388293386262),(1112,103915594293390),(1113,96218677321870),(1114,8486213926217247629345),(1115,1062978719844016334),(1116,8486470663288824971407),(1117,2398324453952576544793),(1118,972895730905194646),(1119,1013428127551529110),(1120,1121496924475826326),(1123,69521167673662054769836182),(1124,15503868082),(1127,136351858401432),(1129,57128054056024804384047118),(1130,102815746965651),(1131,1058448728715903022),(1133,720663361889640587),(1134,1117005969499996217),(1135,102816619479190),(1136,102816619511962),(1137,1013397337668722827),(1138,1013412731167121555),(1140,80273610948733),(1141,10551929459065653248025),(1142,12987070831177367224352),(1143,569507428365324317504663977998),(1145,26296202859679909463449614),(1146,11806479192865420607517),(1147,62871485144761566481203340),(1149,101167351980179),(1150,136904366022869),(1152,131953543487662),(1153,932332544308986001),(1154,4766935778193287541307972288364679),(1155,16926990841650492131721238),(1156,102816485187731),(1157,100616656593031),(1158,55616491349509745386070151),(1159,932332544376094859),(1162,4612122915974116999197),(1163,118761685926023),(1164,129758144553162),(1165,34154552728566677006180377),(1166,8486344548204064129192),(1167,15168381141),(1169,12987016787981905428497),(1170,8486331036855090659496),(1171,10551929453568162258970),(1172,116010826260627),(1173,136904365760693),(1174,8671014676764995207368),(1175,129208120189141),(1176,8671005660219488985293),(1178,1080993118689001674),(1180,86441110935733452277014553),(1181,1062978719843991756),(1182,36573843362462369485094944),(1183,9150634525731381903510),(1184,136904365793461),(1185,1053937981860438159),(1187,2312442301262406305528384630046738),(1188,702645114417717281),(1189,136354609963186),(1190,96722736381154319414001696),(1193,968361891486376071),(1194,544757697290793403921059741836),(1195,118211594018951),(1196,1117016964952694967),(1197,972895731106177177),(1198,136354609922226),(1199,9150639005689429024937),(1200,134154512982199),(1201,972895730301067417),(1202,6789226074074862731402),(1203,1017928976990388370),(1204,1058449279075934381),(1205,124257364811959),(1206,124259176693906),(1207,136355885252797),(1208,129208120066218),(1209,1040450275608019079),(1210,936862535235395729),(1211,1117016964684202134),(1212,8560329705972183711912),(1213,1085496717980852429),(1214,1121523315976560841),(1215,118209782390937),(1216,118211594469399),(1217,103366643867802),(1218,8486344547653704138886),(1219,932347937874485393),(1220,1044962122311327951),(1221,8670987639222433071242),(1222,2398328957001978265617),(1223,129207784300683),(1224,1058470171206344843),(1225,136349240868998),(1226,136904366006482),(1227,8671010163818981802118),(1230,1058460275534569670),(1237,34155991763780352531103776),(1240,824246703410593939),(1241,11437373169657520111641),(1242,824246703410585742),(1244,9150688574425945243852),(1248,1490998),(1249,12214558774),(1250,1080993112984207494),(1251,1013428126947156118),(1254,1058448728716075162),(1257,117269494144196338226946082),(1258,1026944424931295389),(1259,102816485294234),(1265,8486322025257252274310),(1266,1044962122311000233),(1267,1013412731167154318),(1268,936862535235526815),(1269,8670987641422597144714),(1270,8670987641421523443850),(1273,842269349062525062),(1274,103366643761299),(1276,968388282986668167),(1277,972895730300936330),(1278,1080993118353318063),(1279,103915862761628),(1280,98416425255046),(1283,932333094467477639),(1284,968361341193633882),(1285,8523413684433464967302),(1288,968376734960574611),(1290,1040455773166624934),(1291,1612398074918617126),(1294,8855495625550381531290),(1295,127008760782983),(1296,1040450275608436886),(1297,463043377573595008880301309966),(1299,963870386017198219),(1301,8486511180284925698087),(1303,1040445877024710791),(1308,64),(1309,15033409632),(1310,1835104),(1311,13825450062),(1312,1687630),(1313,12322888959833724805134),(1315,1966192),(1316,1024064),(1317,255035295166715121084143968278),(1319,1884262),(1323,1085496717980573866),(1324,1294366),(1326,927828388952268815),(1327,788217906391597191),(1328,788217906391621767),(1331,824256600088977543),(1334,842260551895662656),(1337,102816753819818),(1338,8375664084311025746090),(1341,65289410570967669760229511),(1342,842269349196808334),(1344,10469777501),(1345,8264857502583775559738),(1346,1013397337601654926),(1347,1116976276981891161),(1348,968361891486474387),(1350,44131105699797613446176793),(1353,7932924198398517723281),(1356,6494042137350181625991),(1357,788223404620783751),(1358,8892141388778314014750),(1361,5030631863957386563715866889134251),(1362,117111814447242),(1364,1053956125748215946),(1366,896308694488260742),(1369,7600878300365559554063),(1370,12987016787981637378080),(1371,1035941172315086919),(1374,9150666051479267508390),(1375,1117019159747502185),(1376,824246703410593945),(1379,8671005660219421343883),(1380,1058449279075877039),(1381,711654513434615946),(1384,824252750724522122),(1385,8412728729038313152669),(1386,124806650757288),(1388,1026919682631073959),(1390,1085463728873414798),(1393,84672194363526),(1396,1080993118353236138),(1398,13208413754460270772262),(1401,87421711687819),(1404,8486430115490425069607),(1405,47153494062834282639663137),(1406,702645114417979425),(1408,11437373169657520111647),(1411,87971601793159),(1412,11806425149670160719904),(1413,26296534901072137126412313),(1416,23878056036510077672480790),(1420,118761685672083),(1421,824246703410520199),(1422,1753174),(1423,747805852612901954708832616486),(1425,1058460275534078091),(1426,788217906391629969),(1430,1085496716705767594),(1433,11437733493362508881970),(1436,1062978718233125037),(1437,11806461178467179749408),(1438,2031736),(1440,1179664),(1442,129205167022126),(1444,842268248410013742),(1446,932341341542989959),(1447,12987052816778924843040),(1450,1245208),(1451,1085496717980688557),(1452,10551893420373096783894),(1456,1916992),(1458,106692167985821077882535953),(1459,1058448728246075526),(1460,96722920708922994317451296),(1462,963870381855465495),(1463,240186664156269352916145717279),(1464,309521583406471141105292738592),(1465,871575376494852814474687479840),(1467,102265185853575),(1474,534854175943384603354314457224),(1475,8523418179785748267146),(1476,8634098644228005576842),(1486,1116976278793887833),(1489,963853891463290969),(1490,927820694115704847),(1491,91282754745880577390796838),(1492,4665464295148024026030813487562774),(1493,1040450275608486038),(1494,1058470170803527819),(1501,842273747645841542),(1507,118761685377159),(1512,842260551761551505),(1513,1008919575892967457),(1515,8671005660219421368459),(1523,67705232969259177191153689),(1524,1085468127255675049),(1525,1035941177348661382),(1528,123155906248737),(1530,1080977166776877137),(1531,123155906789409),(1532,16926990787607296603275286),(1533,65289927079803932852248712),(1534,648567828726947869),(1535,11806425149670160793647),(1537,96723215973969593341706272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4a1d9c1fb0f55 0x7ec56943b983f6 0xf7e0fd89d487a7 0x1eea1f2c1fb0821) (w 0x7ec00743f983f6 0x10060fd8534801f 0x9a2031c1fb00c5 0x7ec56c426983f6)) (q (w 0x101e0fd84aa8807 0xf9a204c1fb1209 0x7ec15743e783f6 0xe560fd8394855f) (w 0x1432207c1fb10c5 0x7ec3f9441183f6 0x10b60fd856e884f 0x1662056c1fb0159))) (q (q (w 0x7ec121444783f6 0x90e07c88a083f7 0x34222dc34106ad 0x11960fe832506d6) (w 0x11d63f480551755 0x16443a641d583aa 0x3b4417447b8e9e 0x11c6238847488fb)) (q (w 0x8cc23a891f080d 0x120e04a827688ff 0x2b5224dc5391671 0x126e24d852d17d2) (w 0x1dda255ca7512b1 0x48c1d644d78466 0x10940da412388ca 0x9744fd846586ca)))) (q (q (q (w 0x8cc2d885af09ee 0x13d600380050f5a 0x16c427b898f13f5 0x13d41198a0b0f5a) (w 0x149c14783e889ef 0x24d428c83b11372 0x146c1a8836306ca 0x8f42d885af131e)) (q (w 0x8cc50587ad0fb2 0x265227ac4f709ea 0xd940da44f78842 0xba452b85af04ba) (w 0x8f4119855f09ce 0x972174c7ad0fb2 0x21ac20185af14ae 0x8f41198365083a))) (q (q (w 0x13d417487ad0fb2 0x144c18182a48a1b 0x109403e850f089e 0xf041ca82e90a1a) (w 0x1f643d6823310ca 0x24d2152c00b09ea 0x1bf4287851b06c6 0x246411182c51256)) (q (w 0x8f411982a500b2 0xa9627a87ad0fb2 0xb3c4c585250761 0x1c9c28d89fb06c6) (w 0x87c3ec823d0466 0x16c415287ad09ea 0x16bc0da421f8b5e 0xddc1d8800b084a))))) (q (q (q (q (w 0xf044b8807d06e6 0x24b2152c21f0466 0x146c01581e7075e 0x8cc2a081f7157a) (w 0x108420e85b105d3 0x87c1e0897110ca 0x16bc11982a506ca 0xc0c2a3896686ef)) (q (w 0x7dc2268abd0a36 0x21942d8854105d2 0x87c1e0839512e2 0x8cc15286fd06ca) (w 0xe82174c3770b5e 0x1504574829503ee 0xb441d883e30b62 0x25c443282e90016))) (q (q (w 0x1bf41b2821f0782 0xa562d78233054a 0xa961b983ab00f9 0x7d2174c30905a9) (w 0xe0c4ae83810846 0xd8c2d781b509b2 0x87c11982a51276 0xa9614a891900b2)) (q (w 0x96c1d681fb13c9 0x16bc16882cb1546 0xf8c1bf863f0132 0xda437e893b0b62) (w 0x246402c82a506ca 0x16614a821f0466 0xda40fdc5b11269 0x96e14a80590a42)))) (q (q (q (w 0x8cc0fc82c512f1 0x88c10c82d4854b 0x88e11982b5054a 0x146c12381f905d1) (w 0x88e1198223072e 0x25744bb81f90741 0x7a44c782590446 0xe0c22483810846)) (q (w 0x1f429b85af036a 0x164290821f0466 0x7ea0dac25b052a 0xa5402c852106c6) (w 0x7e42d7857083f7 0xa3c2d282cf044a 0x1f41e3899106fe 0xf9c119837b0a32))) (q (q (w 0x148410f81fb036a 0x88e12d829500b2 0x8960fc85150ae1 0x13e411284011579) (w 0x25ec1bd82230a32 0x96c0fd807d036a 0x87c14a805904de 0x6d63bb80598466)) (q (w 0x1c603881490319 0xaea0a4c6d90771 0x29620fdc03f04e2 0x270414d8a3905c6) (w 0x7c400c81c30176 0x54c0aa815700ca 0x7e40fb834d0482 0x17c1b1827f03f6)))))) (q (q (q (q (q (w 0x7ee2d881d916aa 0x25540fc8901007d 0x9fc0ec85b103f6 0x76602f836906c6) (w 0x113a0fdc6711129 0x9f4091839d023e 0x87e22981e904a2 0x554198812b1065)) (q (w 0x19b452c412b82ae 0x18b408886c88447 0x13c41d6864b05de 0x3b41858205042e) (w 0xefc58e836f0446 0x128416784cf0466 0x28c3bb82510f66 0xa6c4104111807a))) (q (q (w 0x16cc52c855500ee 0x24fc3eb82ef0a3e 0x114410b8429075a 0x47c2bb830b089e) (w 0x28c01e821f0222 0x1ecc12484a1028a 0x9440f4812304fa 0x4463bb82550cb2)) (q (w 0x296405c84050b2d 0xe7c00e84c9098e 0x47c2d8830b089e 0x70c12484a10a4a) (w 0x1964128827d0f66 0x64210fc77704aa 0x1dc33980f50f92 0x2c7452c8a4716aa)))) (q (q (q (w 0x16429285b1007a 0x87c16784cf0eee 0x7a409181450222 0x1ddc12a865904a2) (w 0x242c19183ac81eb 0x7a412887b301ea 0x263451c40f58eee 0x237c32c8b4101da)) (q (w 0x8fc12280b1061a 0x70c3d98217046e 0xd2c52c812b0012 0x1b4c0b3816d0692) (w 0x55c0aa877701ea 0x23ac3a840f582a6 0xab454c41118d36 0x5b60d9874a82cf))) (q (q (w 0x964128836b03d1 0x85e17084cc8323 0xa84441812d0029 0x1d2c3c9868b03ba) (w 0x1b1c0cf85250ec2 0x67200ac47b0f12 0x6ac3a5421f80fe 0x46c08a88348447)) (q (w 0x1ff411b8228844b 0xfe2120c6590453 0x95411b8a7d13ae 0x91e20689f8846f) (w 0x1652127c1f7049d 0x141c1808b010086 0x11ec3fd8607124e 0x9be41d8a3884b7))))) (q (q (q (q (w 0x1a6433e81a90d9d 0x6ac52c41a98cde 0x1e240e2874a851f 0xa961588658852b) (w 0x2d5434b89b30e49 0x34441842b18b22 0x71c3e389228597 0x125c24a856885a3)) (q (w 0x2a040de42d588f6 0x1d2a0dec6c7096a 0x2d02174c6c7036e 0x6640e0822500f2) (w 0x67c0a9874b032e 0x88c37243039062 0xba617483030447 0xcfc14d83550e95))) (q (q (w 0x196412a83370526 0xbf41588205057e 0x18bc30986070486 0x1db455b889101f2) (w 0x1dfc418877705d2 0x1ea418d812d05f2 0x1b1c5a085af130e 0x1643a581b70382)) (q (w 0x88c14a87771062 0x19d45798834825b 0x224c2b0414f829e 0x8143bb8233056a) (w 0x1f3c17e82ff057e 0xe5451042958b86 0x156425c42b180fa 0x17dc3e788270aea)))) (q (q (q (w 0x2d43dc42e98be6 0x28e417482810536 0x22dc0cf83c3147a 0x159c17a81391232) (w 0x9742b0894b0a6e 0xeb44a082c905e2 0x13f432c883104a2 0xecc229800509a6)) (q (w 0x1f6427f8a1f125e 0x1eb410d801d040a 0x25cc1ca83c10492 0x86e1c080590466) (w 0xe54158841d0899 0x20c42c48b6684bb 0x8cc10d825d0782 0x237c0aa8b8684bb))) (q (q (w 0x4342188983059e 0xafc2b385608563 0xbc61db807c85d3 0x8da17ac4230899) (w 0x141c4938065028a 0x9c1c087ac85fb 0x91409e421b8436 0x37423981d717f6)) (q (w 0x8cc02b8a1c81bb 0x972122c25912e2 0x1b1425c4115822a 0xc0e3c285cf100a) (w 0x141a121c20d0485 0x2da1a6cb3b0f6a 0x102c03180b9015a 0x2de26180ee80c7))))))) (q (q (q (q (q (q (w 0xb52077c84b0899 0x12e447682dd071a 0x1f3c31b85790af6 0x18a448385db0bae) (w 0x11ec2de43558316 0xd8623d836086d7 0x186a1bbc47b0bcd 0x11ec104438188f6)) (q (w 0xe0e23d850a8413 0x302001c47b0005 0x11ec00b40c188f6 0xe3623d8460802f) (w 0x33a009c47b0025 0x11ec1f840cf88f6 0xe5e23d8656872b 0x1b821d0c0f511c1))) (q (q (w 0x7f413941a7834e 0x6b60d6836683fb 0x1b92139c4df046d 0x19320b6c78902da) (w 0x135427885290eb2 0x85c3454367899e 0x1d2c29581af07be 0x67c11186af08e6)) (q (w 0x68c1b483630dca 0xde441a41a38dca 0x85e07180cd00fa 0x1f400f88771069) (w 0x113410b82150276 0x14ac0d98789138e 0x494372819f0e96 0x68e0d182230d5e)))) (q (q (q (w 0x1a2c10ac1af0e95 0x1f2a0d1c6e50346 0x57210bca23028a 0xec60c4873301ea) (w 0x29408f810d09c5 0x54400280070762 0x1ccc01e818909d2 0x135c3cd411f896a)) (q (w 0x17642d687a9023e 0x1284186896b042e 0x1ccc01e80770e96 0x15c4b8879e823f) (w 0xb343d4883502a2 0x176412485ad11c2 0x3b410288750baa 0x47c3ff80d10f66))) (q (q (w 0x15e399803d00ee 0x1e242d883750f45 0x1dc3a584a100ae 0x257a02bc733007a) (w 0xd2c1a485fb0b5e 0x1ecc43c85fd0322 0xac208fc3a101a2 0x9ac26a85fd0aee)) (q (w 0xc9c4ae85fb04a2 0xe8408f832b0646 0x6cc13286af0f12 0x1d2c25081890356) (w 0x85e02b8658823f 0xac63998a7304aa 0xf8432c80770079 0x175c1d8c18d00ca))))) (q (q (q (q (w 0xcfc13883570c16 0x1d2c15885fb12d2 0x51446f8239061a 0x66a158c733014a) (w 0xc344678665002a 0x87432c81c302a6 0x8d40528159106a 0x13c200ac8df0942)) (q (w 0x1ec4143849107aa 0x18dc3b085c90c62 0x12e420d85250c82 0xbbc1248b9d0d92) (w 0x542fd8a730646 0x127441a821d0cb2 0x8d40ac81530efe 0x8cc3cd82b10dca))) (q (q (w 0x8144ac84cf0942 0x2940a288df0472 0xbda00ac4b50e66 0x2734255833f028a) (w 0x15c32c8255066e 0xc3439984a10312 0x12c436640578eee 0x19640cd87a303a6)) (q (w 0x8740e1803d0b62 0x8140ac8789106a 0x203c46f80a5002a 0x1ddc02b86e5046a) (w 0x1d2c39984a112b2 0x127425d4015861a 0xfb40e9878900af 0x219a05ac0b50162)))) (q (q (q (w 0x2d434582a100da 0x237c32c823b040a 0x70c08c876107c2 0x8d40ac88350a4a) (w 0xe84470874b0942 0x2d41d886e4816b 0x182c30885d7104e 0x9c40a2835710ca)) (q (w 0x25a4470833f04f2 0x2d6136874b04a2 0xc1a10bc331042d 0x8ee25087b30192) (w 0xd6414d83e10eed 0x62c02785d70c16 0x23841668145106a 0x8ec0768131067e))) (q (q (w 0x1d2c25087b3060e 0x2d43bb4131842e 0x5419283290bf6 0x4c61988131061a) (w 0x18f41678583089d 0x56441a8b8904fa 0x1b9446f80a502b6 0xc942fd80b50262)) (q (w 0xc3419880150652 0xd2c0ad86b2816b 0x44c08c80c9106a 0xca42fd80b50942) (w 0x1b941988015064a 0x2a0409440158262 0x238c3c485ad0f52 0x22642ec868b029e)))))) (q (q (q (q (q (w 0x92412986590f7a 0xcfc0ad86af067a 0x8ec10288350212 0x23ec06887b3060e) (w 0x4c4372803d002a 0x20d200ac74b0942 0x128447d87b310ae 0x5408f86e5033e)) (q (w 0x279c0e28788816b 0x14408486b30d5e 0xcf4052888f15a2 0x47c372874b0942) (w 0x1e2205ac0b5002a 0x70c08c86af150a 0x1b1c41a81b7037e 0x2d40a9815b02b2))) (q (q (w 0x1d2c00a811f0dca 0xd8401a82f0802b 0x162c0f7856b079a 0x99c27f830d061e) (w 0x7fc2a5835b06b2 0x16b43d182ab07f6 0x114c22b84551146 0x10f43c487050f26)) (q (w 0x2e8c44640b5854e 0x1db435780f90eda 0x29840ad883481a3 0x1b40ca86590332) (w 0x56c2f5411380ca 0x47e3838a61106a 0x44c08f85530cb1 0x1e6c068876d0e96)))) (q (q (q (w 0x1b603685528227 0x13a41fa81131061 0x8a40c980b48227 0x12dc309887b046e) (w 0x122c320863b1062 0x1dfc1d381bd093a 0x13a404f84b507a2 0x19640e4836f05f2)) (q (w 0xf5c1fa874b00da 0xfd4068811306de 0x18dc0de406d8eda 0x27c1e8806d10d2) (w 0x1b606881130392 0x290c434863700ad 0x44c0e4806d00ca 0x3443b683f5096a))) (q (q (w 0x1b9407f861c80af 0x1c9202bc76d00ae 0x15e4188057002a 0x19f200ac0151061) (w 0x1d043a286cf0aca 0x27e0e1883080db 0x87404f87fd1061 0x1aac3548890816b)) (q (w 0xc6c079890681a3 0x118c1c183968227 0x1e4c2e3882700e2 0x190208fc4990e0a) (w 0x117c1bb4131802e 0x43c01782ec829f 0x6f6544822c832b 0x284454188db0df1))))) (q (q (q (q (w 0x24320dfc9530662 0x198422641ef821e 0x43c53d41ff970a 0x108c06a421788ee) (w 0xf1432a860e81ab 0x9403f811b138e 0x1a140e3878080ff 0xf2405841c78e82)) (q (w 0x1fc0cd40b18172 0x28e203fc19f0236 0x65c32e815306be 0x1fc08d819f12a6) (w 0x8760cf89528173 0x2e433d81c109a1 0x1fe10e807f16aa 0x2e602f85850585))) (q (q (w 0x2210ec58f0345 0x2ec0c1823f04e2 0x241bc83a28307 0x17602f805d00fa) (w 0xbc114cbc70165 0xb941ef422d833e 0x67c1168813099a 0xcc114422d80fe)) (q (w 0x28c0d484cd07be 0xce03f819f045a 0x28c26687f10075 0x85a114c07f033e) (w 0x5de26683df02ee 0x50409d80e300b9 0x5dc409802f032a 0x67c0198229021e)))) (q (q (q (w 0xbc0ff403380fe 0xcc0d08175021e 0xce03f8007033e 0x131402ec501148d) (w 0xa140d985f3153a 0x13cc1068a3d1472 0x20432c829b00ca 0x61a0bbc07f1026)) (q (w 0x3843db81ef086a 0x43c37d82b90012 0x67c01780bb08f2 0x204c5fb812500be) (w 0x38603f803308e6 0x70c18481630305 0xa2427d81771382 0x11e41e5810f000a))) (q (q (w 0x38448080250046 0x2ec00380830076 0x67c01780b30102 0x204c5fb812500be) (w 0x9603f803308e6 0x24040ec80e70585 0x2cc05d80810cb2 0x17c1e98469000e)) (q (w 0xcc0a185b10352 0x940d0819f0146 0x14f41e7408380fe 0x2e45bb87fd076a) (w 0xfc0fe82bb0012 0x20c018881d0032 0xf4c02f85b113f2 0x6a4234846f0286)))))))) (q (q (q (q (q (q (q (w 0xcc01280a30342 0x9603f8005033e 0x1fc0d489c71025 0x113a018c01b003e) (w 0xbc05182e108d2 0x1fc00f801b0062 0x107448b401b804a 0x1fc0d482e108d2)) (q (w 0x8fc134401f804a 0x1c02018c2970532 0x140d180338b22 0x43c09d80e305c2) (w 0x9400d819f08e6 0x11cc0ff807f003e 0x1c0cf801f021e 0x87436e401f8036))) (q (q (w 0x8fc1cf82690a76 0x5bc01580b10062 0xb945e3844f00fa 0x50409d80e307ca) (w 0x94002819f032a 0x43c4098bf70036 0x6e03f801f0146 0x11b41f284790b65)) (q (w 0x7c051801b1026 0xcb200dc02500fe 0x4f401b8a9303ea 0x256c21787a5083e) (w 0x67c2d7801b05c2 0xea00fc10b08e6 0x11cc00f84cd1206 0x4200fc19f0216)))) (q (q (q (w 0x112a012c5e5011e 0x1542254037883a 0x1fe45f8371007f 0x5d423984cd07be) (w 0x20e0cf81a91026 0x1962047c4810cb1 0x41438840898112 0x2ce39886588163)) (q (w 0x2e65f8859102d9 0x17c056844703e9 0x17e05c801b033e 0xd2402f817d03e9) (w 0x17e418801b033e 0x7d408282c701dd 0x20c400d819f00be 0xf7a02fc0b908e6))) (q (q (w 0x133409d80df0072 0xb8406b80d9019a 0x67c0828877089a 0x1e3a01cc4731062) (w 0x7cc41a80990b1e 0x17c05c801b0072 0x17c01c81f080bf 0x271a01cc0b90036)) (q (w 0x4145fd80dd155a 0x11cc01c8175004a 0x9605c801b033e 0x23dc05b828b0139) (w 0xf7c0bd807f0732 0x112c19e801b099a 0x2c6419c82f501a6 0x2e40cf883102aa))))) (q (q (q (q (w 0xe601281a10352 0xe420588c90725 0x6a458c82f501a6 0x1bba01cc0b9004a) (w 0x1b2202fc5e50356 0x10cc16180cd0196 0x55448480390286 0x6a45aa85af00be)) (q (w 0x20c400d80250342 0x292411140258172 0x133407182e08073 0x1fc01d405b80b6) (w 0x67c0ab805b07be 0x2e423980251062 0xe45aa826500b7 0x12fc400853080bf))) (q (q (w 0x94c12c86590e86 0x2024225407f8492 0x173204cc33d12c6 0xf6c3108647048a) (w 0x1f14267809906da 0x2c2d7874916c2 0xfdc035815708e6 0x19fc03f86870cfa)) (q (w 0x16c401c8b550e96 0x17c0ba80b90d9e 0x1d0a005c831004a 0x1340bf858f0096) (w 0x20c09384c301c6 0x16c40ab874b0016 0xe45aa805f02ea 0x9405c8831033e)))) (q (q (q (w 0x2d5402d868a8017 0x18cc3728223035e 0x2d52012c0330016 0x2c012805b051e) (w 0xb5c173400b84ca 0x3ac32c8a110ac6 0x2704076819900ca 0x67c4188197023a)) (q (w 0x2d5451c81c10016 0x2a402980510216 0x56c4718199032e 0x2c0758659033e) (w 0x208c35240259062 0x7d40f881f30382 0x1bbc07580110136 0x67c418800b1422))) (q (q (w 0x7c00540118036 0x8942c88a08803f 0x4400f835f039a 0x284400d80250dde) (w 0x16c4418800b033e 0x261c546843a8023 0x442ef86ef039a 0x67c418800b1422)) (q (w 0x7c25240258036 0x1bbc012835f0c12 0x284400d80110bbe 0x460cf88310016) (w 0x42c0df81a7032d 0x6c0cf873f078a 0x6e00888310016 0x19740de81c50e25)))))) (q (q (q (q (q (w 0x4400d865516aa 0x2e0cf88310016 0x72c1128a1111d1 0x4657980bf0236) (w 0x1baa00dc2050521 0x72c4a98a8915e6 0x21cc3b740118022 0x7e35c87390efe)) (q (w 0x1962012c24d0cb1 0xbf432c403396b2 0x12e18f86588073 0xbf2026c39b0e71) (w 0x14e32c894d0f6a 0xee202dc2370cb1 0xca02fc1490696 0x152432c403385fa))) (q (q (w 0x1fe2c8801480d7 0x1dfc392814b0e65 0xa1a041c72505fa 0xd5204cc1e103be) (w 0x93a04ec0ff062e 0x212428340ad855a 0x80c1b58642816f 0xc3415f82fa8177)) (q (w 0x2d042c88214817f 0x1e2404e87248197 0x2763d487931146 0x12ea066c8910d31) (w 0xe52069c3ef0946 0xc742e080d9871a 0xa5430640dd81a6 0x136c26e854481bf)))) (q (q (q (w 0xe0422f839481c3 0x63a071c0d308c6 0x4cc37f40eb81fa 0x6c32c40ef83be) (w 0x43e15582d08037 0x183202bc0570d15 0x120c32c4127898a 0x20604086588277)) (q (w 0x4f609288bd00f9 0xc241628211045d 0xaa41ad4143860e 0x1d407541498626) (w 0x1fec34e818e80eb 0x3ae31b88690c82 0x13a423a846b0b71 0xfac42989e28297))) (q (q (w 0x2ee0f280ba82af 0x3020b1c20d142d 0x1cc18082ff05b2 0x4f2021c043041a) (w 0x1f41b88125007e 0x62c021818e807f 0x1de2060c7fb0c0e 0x4f63ba877d15da)) (q (w 0x5b645481350909 0xb41b780e1008d 0x11e22b845507e6 0x38631786070485) (w 0x5be4068a1f0335 0x5d612185010d55 0x66a0bbc0650331 0x84432c40298052))))) (q (q (q (q (w 0x25604a865882f7 0x26a048c0910cb1 0xa4c32c409b84fe 0x216042865882fb) (w 0x19620bfc28d0cb1 0x22c432c4097812e 0x61e45986588307 0x24720cac27f0665)) (q (w 0x1fdc32c41a184fe 0x6f613f8a0a8347 0x19620dfca610cb1 0x299c32c41c193da) (w 0x7164b286588387 0x19620e5cadd0cb1 0x207c32c41d993d2 0x7be13f892483cb))) (q (q (w 0x19620f8ca750cb1 0x9fc4a141fd969a 0x80e13f898483ff 0x1962108c27f065d) (w 0x215432c42158bd6 0x8765928658842f 0x122111c27f0cbd 0xfe432c404984fe)) (q (w 0x8a654d8658844b 0x1962116cac90cb1 0xf8432c415f82be 0x8fe13f8406846f) (w 0x1962126c2b30cb1 0x9cc32c4253855e 0x99e31a865884ab 0x1962134c27f081d)))) (q (q (q (w 0x1f4c32c42738ed2 0xa2e4fe86588513 0x1962146c8870cb1 0x4d432c428f93e6) (w 0xa462428658826b 0x11fa045c08b0cb1 0x126c32c427f84fe 0x17e02f86588527)) (q (w 0x19620b3c1670cb1 0xc432c424f849e 0x20e04186588063 0x196214bca5f0cb1) (w 0x50c32c40b5816a 0x5b60b686588287 0x19620abc1570cb1 0x2c58e40ad815a))) (q (q (w 0x2360468ac68533 0x67c57e81bf15f5 0x5d441e80d0854f 0x1cbc01f40d18f2e) (w 0x33639b80cc82eb 0xdbc448845d0401 0x22e080808a8403 0x1aba154c7c300f9)) (q (w 0x6ec34542ab82ea 0x2ff435c41bb8d8e 0xabe2068974855b 0x25c2158c1cf144d) (w 0x1642d942b393d6 0xbec17485788577 0x190431c86070f9e 0x8e611c84028587))))))) (q (q (q (q (q (q (w 0xb1e0a082ed1112 0x19720b9c52f02e5 0x8740cc81970116 0xda4270823e8117) (w 0x11d210ec1d508ea 0x194171423f88f2 0xdec35786e5077a 0xbe411f821d03aa)) (q (w 0xb361b9807c847f 0x52a157c36d055d 0xe1a0a5c1d506c6 0x4fa0eac8851552) (w 0x7ac2b0413f84ae 0x46c13b425783da 0xb1401840938126 0x46404881c50616))) (q (q (w 0xc600280070372 0x36208dc5910559 0x54437c40d381a6 0x2c6c5798be681b3) (w 0x5460cf865d16aa 0x20c202bc0570f35 0xd2441842778592 0x9461288830855b)) (q (w 0x20c212cc2591061 0x205441842c5968a 0x56e0ad88308593 0x20c2168c3351061) (w 0x564418415382a6 0x5560aa883082b3 0x20c216bc3371061 0xce441842d98676)))) (q (q (q (w 0xb9e19e883085c3 0x20c2125c5930495 0x9441842e98942 0xbb61a58830804b) (w 0x20c2177c7071061 0x217441842f18b96 0xbde2c986e885eb 0x20c217cc8e51061)) (q (w 0x237c41842fb8c7e 0x6860d0883085fb 0x20c2184c8d51061 0x2874418431b93ea) (w 0xc7e4a08830863b 0x20c2197c5931505 0x704418433194da 0xcce44d88308383))) (q (q (w 0x20c219acb491061 0x18f4418433792b2 0xcee36988308673 0x20c219ec593163d) (w 0x25a4418434992c2 0xd564b588308697 0xa0f8c1f11061 0x80c41840038b26)) (q (w 0xd7e5e888308407 0x20c213ac2751061 0x12c41843618cf2 0xda632a88308097) (w 0x20c21b8cbad1061 0xe3c418437391c2 0xde6368883086ef 0x20c211ac2351061))))) (q (q (q (q (w 0x8b4418437b91ae 0xe064c18830845b 0x20c21c3c7031061 0x164c06242d385a6) (w 0x2860508830818b 0x20c201ec03d1061 0x2944184237846e 0x3260648830814b)) (q (w 0x20c21c6c5930b75 0xdd4418438f96ae 0x9f613e883086eb 0x20c21cac5891061) (w 0x954418426d84da 0x99e133883084ab 0x20c2139c2731061 0xa2c41842898512))) (q (q (w 0xb3e16788308517 0x20c2146c28d1061 0x275c418439790b6 0x69e0d388308733) (w 0x202a147c28f1061 0x36c418439f8b26 0xe8e3c3883081b7 0x20c21d3c5df1061)) (q (w 0x1ac41841cd839a 0xec65dd883080d7 0x20c2091c1231061 0x4ac418405f80be) (w 0x3d607a88308257 0x20c21d0c3a11061 0x90441841918322 0x16e02d88308483)))) (q (q (q (w 0x20c212dc59304b5 0x91441840398072 0xece3e28830848b 0x20c211dc23b1061) (w 0x14c41840338066 0x10e2c9804280a7 0x3021dac593128d 0x61c11240c18b26)) (q (w 0x19400d4335866a 0x1fec07f85070602 0x5ec165401b8c0e 0x7e41a9417b8652) (w 0x1c5449386ce8653 0xede30987fb06b2 0x15e3c480570ec1 0xcd206cc0d90c29))) (q (q (w 0xe6417381eb012a 0xb143bb41eb8612 0xee645281c0866b 0xd821dfc13b0481) (w 0xcca1e0cacb051a 0x15fc22643c38056 0x4ec4e280d701aa 0x248a06ac2c503d6)) (q (w 0x2241b08b411502 0xd143f5413b812a 0x115c22a83bb06b2 0x18dc09d84bd0952) (w 0x175c189830f0c16 0x2db439c892700a6 0x514162871b0efe 0x114c0b24313963a)))))) (q (q (q (q (q (w 0xccc25e848d003a 0x18dc186813b0482 0x2d5407f85d700a6 0xe6c39280830e96) (w 0x35458e83130b22 0x7ac1e08a4714b2 0x16cc14482c50516 0xf6431b40838eee)) (q (w 0x122402d84bb00ca 0x3561f98145091e 0x188c45c848708f9 0x16c1bd80650aba) (w 0x2f1c1e1844e8277 0x11e4118862882cb 0x5944e2431388a6 0xd1614583c10e22))) (q (q (w 0xd14002804f0481 0x35409d80058626 0xa2c3bf876107e6 0x1ec4e240d5948e) (w 0x157413d89571682 0xde41bd8309067e 0x291c14582c500b6 0x1ec0a2800480f7)) (q (w 0x270406a859117ea 0x162d980831472 0x11e3a980471569 0x1d8401684870e11) (w 0x291c52780470b22 0x175c43d882d0c6e 0x1458e80390bba 0x1628e80831382)))) (q (q (q (w 0x63c0a2806500b5 0x143bb40478316 0x1651e80b914b2 0x11c07681750a7d) (w 0x14c3058b1d0bae 0x1c6c39c831705a6 0xaaa03dc2c5165a 0x175c02380ed01e6)) (q (w 0x1d2c18b82d30c16 0x20c04e8b1c8107 0x5142c887250e96 0xa242ab81eb00f6) (w 0xb1459e8005165a 0x1ee00285ad14b2 0x1403d808f1025 0x53c25c407b858a))) (q (q (w 0x118c328811f0706 0x175c413804700e2 0xc5c169860b0c22 0x1e4c3b087a90e96) (w 0x1c639287050efe 0x10437b8b7302c9 0x3b407d836b0e22 0x209c023807501c6)) (q (w 0x182c3088b1d0bae 0x1ce418b82d300a6 0x1d4c3be86f50ee2 0x296403885910e36) (w 0x142d68a3d00f6 0x2041b0827280a7 0x204c05981cb0382 0xb1403d805317ee))))) (q (q (q (q (w 0xff45994005800a 0xc6c30582bf049a 0x14e18b804b05ae 0xa4a002c0050eed) (w 0xd24175881b154a 0x264c56580d7060e 0xf4424685b3042e 0xba41b9833b0742)) (q (w 0x1ddc00282c5007a 0x94091828e80e3 0xd6403284a8804b 0x1b5439c807b831a) (w 0x190430987fb0b22 0x51419f849d005a 0xdec19d83a1002a 0x291c174803d058a))) (q (q (w 0x1403887770b5a 0x20403f876e8103 0xd8402f407f800a 0x28c5fb82cf0386) (w 0x5ec174807f0016 0x752002c00500e2 0x25c14481a30052 0x24402d40298746)) (q (w 0x12a02fc13504e6 0x28e432083170c26 0x28f41628b3d169e 0x270402f8153093a) (w 0x1ddc00283a3163a 0x1c60d3832e8097 0x14025819f0115 0xa4146816c80ff)))) (q (q (q (w 0x20614682408053 0xa9c042819b0eee 0x1fc0a9815b02b2 0x12e002804b033e) (w 0xa604b80290335 0x672025c04b1479 0x1fe0c081190122 0x56c0ac803101b1)) (q (w 0x1fd41d8407f80fe 0x20e02d837b0122 0x1ddc0418031065d 0xc6025800500fe) (w 0x1dda025c1510e7d 0xb5a03fc00500be 0x60c01a8607017e 0x7743fc80e90c82))) (q (q (w 0x5ac43f84bb057a 0x8141f680af0832 0xe1c11b81d9077a 0x127416282550666) (w 0x64c4e085ad0eee 0xc404b80290522 0x1fc0ac815b02a6 0xd1c13d4035800a)) (q (w 0x2d52045cb4100ae 0x81404586651616 0x534048829b0666 0xb144e281e31472) (w 0x16b43bb8a471382 0x54c0ad8159006a 0xe8c58e803100fe 0x1afa01aca3d000a))))))))) (q (q (q (q (q (q (q (q (w 0x8a40df802702ce 0xc7c4b682d10592 0x2140cd808109aa 0xd40cf83a3054e) (w 0x5640ad81530062 0x9e51e800500fe 0x1dda01ac8fb0389 0x14013807f8106)) (q (w 0x3c13881e28103 0xd401283250676 0xe8c040815b02b2 0x14018802702f6) (w 0x3e416806c800b 0x2c0412d807511b9 0x2c72012c0ff0c0e 0x1fec00d80471302))) (q (q (w 0x293c28084ed0c9a 0xe1452c817d040a 0xa240f2854106c6 0x5f401189c104e6) (w 0x16c15f8b3d049e 0xa2c523855d099e 0x133200dc33505ce 0x48423981d70726)) (q (w 0x8e01d89571172 0xd342ee800f11b9 0x2c7452c803911e6 0x9344e082a50046) (w 0x9c40bf89ff045e 0x194145855d0036 0xc2459e800500b6 0xcfc17382bf0732)))) (q (q (q (w 0x7aa007c33505b2 0x3c3bb401b8512 0x392007c0050b62 0x89421a83ab02c2) (w 0x60c257801d0812 0x9040c381570666 0x11c0c68065077e 0xf041628145000a)) (q (w 0x8e144800f0516 0x9c409587f906a5 0xccc0be81fd0112 0x291c28084ed040a) (w 0x8c2ed8647149e 0x133c1628b3d001e 0x132c0a040238516 0xfa40298699098e))) (q (q (w 0x744e08113065a 0x93404a802b0426 0xb5c4e282bf04ee 0x51400280230636) (w 0xa2c1e082c5167a 0x16c452c8289001e 0x8ba011c777000a 0x1732013c0ad054a)) (q (w 0x19341ac87490e6e 0x16aa018cb1d076e 0x10fc36786e50a02 0xd636d86e30e16) (w 0xa0c0f183c10e21 0x572029c3b9058a 0xd8402783c10e22 0x28e2027c3b90482))))) (q (q (q (q (w 0x11c2eb860b1806 0x27042398a590462 0xa6c027828d02ca 0x8c007800500a6) (w 0x29c0aa8328808f 0xb14127822d03c6 0x2d042b288dc809f 0xafc13b80270582)) (q (w 0x293c018833f05ae 0x17742eb882d0c16 0x291c58e82c50072 0x13c4e08a590536) (w 0x5141dc84cf008e 0xcca007c023001e 0x3a00cc019003a 0x3e3bb80050b62))) (q (q (w 0x187a00ec8a70381 0x9c33f8b4106de 0xd74102817d0536 0xa645278a470a02) (w 0x8e15f82c51382 0x16c401180ff14b1 0x6c032801d099e 0x2cf402d837b0732)) (q (w 0x3c4e08299000a 0x16c4002401b858a 0x131c16381a8803b 0x6401583e9102e) (w 0x9941b0809503fa 0xa2400e828b0782 0xb14007819f000a 0xa940d4401d8036)))) (q (q (q (w 0xbb40f88ad50272 0x8e0cf82ad02d2 0xa6434380cb0069 0x94c38083b9099e) (w 0x8c16b8277004e 0xa3400c81e30536 0xee4132836102aa 0x3c162801b003a)) (q (w 0x92416c400f8eee 0x16bc0074019867e 0x132c0ec400f800a 0xa43bb809704aa) (w 0x6e00780050512 0x8145aa80f904dd 0xa3414d8333150a 0x5640f681e30122))) (q (q (w 0x4d44e0805f0382 0xe8c58e8005058a 0x6e3bb801b001e 0x7440df811705e9) (w 0x3c0ac815b000a 0x8e0668748803b 0x244500837b0eed 0x3c10a81970332)) (q (w 0xa5a013c01b033e 0xae0e081ed051a 0xa40ad8159003a 0x3c00d819f004e) (w 0x564014802b082a 0x67c013815302b6 0x1494007c00f0036 0xb141b9800e8037)))))) (q (q (q (q (q (w 0x25fc1388376803b 0xcec05a836100a6 0x6c1dc8267058a 0x1ea013c00f003a) (w 0x13ac32686130ff6 0x16441b787390efa 0xf458e8a59149e 0xa600a833b067e)) (q (w 0x1ce43be8321025d 0x7c40a180ed0b22 0x14c013827116aa 0x99419f80150052) (w 0x133c1b0833b0b5e 0x1405a8a470772 0x51400d82c5001e 0x1ddc00285b1003a))) (q (q (w 0x760dc81e68037 0x9e00d807f001d 0xba433481190615 0x9c0ad8159003a) (w 0x142d7801b001e 0x140358776800b 0x9e44328776801f 0xb641cc82e7045e)) (q (w 0x14007833502be 0x8cc2a781e2801f 0xcd43bb80050e56 0x102c4fc4005801e) (w 0x1c943f6879a801f 0x984107833c8037 0x98c107839e803b 0x105c2068682804f)))) (q (q (q (w 0x19400283e907da 0x4cc00e8b088053 0x171200ec2a30292 0xa8c099801d004e) (w 0x78407786ec804f 0xc61ff899c8057 0x28544c4823d04d1 0xa7c06e845a806b)) (q (w 0x18dc01cc0d3053a 0x92c14340478c16 0x2d644208880809f 0x8242f1804e80a7) (w 0x26400b829d13a6 0xecc4e240178b92 0x13743f28790809f 0xebc1b8405b89b6))) (q (q (w 0x1ae249873a80bf 0x26a036c32b0595 0x1d60cc81970042 0x1e40ce82b10331) (w 0x2b040258a3880f7 0x1a6a025c19f1362 0x1f8203fcaf90752 0x21c1e2865d0c2e)) (q (w 0xe9c0cb81990042 0x6dc3494021833e 0x5640ad82750662 0x9741ca81208103) (w 0x2acc0c740838466 0x110c31787fb004a 0x265c0de820506da 0x155c002823314b2))))) (q (q (q (q (w 0x86c0414025963a 0x1cd40b887408107 0x246a042c6cf0e2a 0x1a62043c93915f2) (w 0x1dc03f4085810a 0x182c43883fd1566 0x29203fc8030546 0x2d640c680ed028a)) (q (w 0x1403b803d000a 0x1adc0d64089807a 0x22e39d87350d32 0x44405e89150005) (w 0x1a6c3b287610736 0x198c2eb85d10de2 0x1834037807300ee 0xa8c40188710c16))) (q (q (w 0x11a001c4af163a 0x1c8428388710bae 0x1aac3c886ff0f46 0xc33b87850eba) (w 0x2192001c4af163a 0x98416f887b02e6 0x1f342ee81df0492 0x1dc5ac8b110d62)) (q (w 0x23e00282a309d2 0x24634d83150e2d 0xc048808f0349 0x2c7452c80050116) (w 0x16b40518083095e 0xc045408f8ae6 0x176a001c0a3163a 0x1cd43a48033052a)))) (q (q (q (w 0x24b2019ca590e2a 0x10b41b280090a22 0x26119838f0c32 0x1d5c37880130d35) (w 0x1dc30987fb0ba6 0x11042f0862f00de 0xc01980090836 0x23c41f839d004a)) (q (w 0x2c7452c80050146 0x200a001c083095e 0x164001401381be 0xce03b88ee8007) (w 0xcc34d80870e2d 0x2964401860b0bae 0x28c0028003010a 0x1a5c5884033948e))) (q (q (w 0xc544e14083800a 0xa8c0418b550a7e 0x20e0488a47000a 0x20c34783150d95) (w 0x28c00180331472 0x97c2e080d28067 0x175c5d485d50c6e 0xc6418880f3041a)) (q (w 0x29743a080850be2 0x1c5439a86990e96 0x1b3c376873d0e76 0xe43cd40838146) (w 0x28ac10686a70f16 0x182c03b8871028e 0x21e5ac85d70c6e 0x1c7434a80390e49))))))) (q (q (q (q (q (q (w 0x18dc04c80870e3e 0x17742eb85f50c16 0x160403b887116b2 0x225c1c44039800a) (w 0xd042d186430c9e 0x1934333860b06ae 0x22ec06083fd053e 0x1d6c3b080f305fe)) (q (w 0x1d5434d871715f2 0x155c01c87570de2 0x29642a180050a3a 0x270418a8b548073) (w 0x28c0198039010f 0xce00280030106 0x17bc1c680010495 0x97c2e185bf0602))) (q (q (w 0x8345d485db0baa 0xc6411883111272 0x1a6452e8741010a 0x1bb439e87150e6a) (w 0x600285570d9e 0x27040a385b10981 0x2904002858100fe 0x147400180330002)) (q (w 0xc000808714b2 0x38401140018a3a 0x342011c6990e82 0xdbc277838b0b62) (w 0x20fc3568023116a 0x270411384af0b5e 0xcc000800b0532 0x1042000c0050006)))) (q (q (q (w 0xbcc4b7885f14ae 0xb2c11d81910432 0xce41aa86fd1252 0xe17482330cd6) (w 0x8e0008a490029 0x1aec34686bd008d 0xd6c19f838101ea 0x175c30588f506ae)) (q (w 0x2242ee85f50132 0xce002803d00ee 0xd4c14382490741 0x8ec0fc81f7040a) (w 0xe600281a10596 0x17d401c830d0065 0x5403b80890bba 0x29640018005007a))) (q (q (w 0xce00080a30046 0xe41868803148d 0x17742eb85f50c16 0xf400280770112) (w 0x16c4001802314b2 0x2d52023c0010066 0x184c5ff407f8356 0x15ec3ea86670b4e)) (q (w 0x127c38782a30a02 0x8c45a807f0dbe 0x11c14c85af0d5a 0x5400180330b62) (w 0x63bb80050002 0x8cc08a821b009d 0x20ec4e040238b5a 0x3b4019c69716aa))))) (q (q (q (q (w 0x234a023c2a30016 0x67417082e700ca 0x21844e0404f800a 0x54c24e8b55147a) (w 0x77403081848107 0xc7410f8251032a 0x9dc45380e7138a 0x674463804f0aba)) (q (w 0xa8c437800b032e 0xec0028a39148e 0x20c00080230e22 0x291c51c8005008e) (w 0x8e52080010046 0xeb41b185151259 0x8cc18f82510a2e 0xee11982450566))) (q (q (w 0x88400282a30065 0x1ad2019ca3d1472 0x20dc1f989c10c4a 0xcc076819d00ca) (w 0x28e400080050546 0x1d940fd4033948e 0x20c52340478eaa 0x2c7401d80470066)) (q (w 0x1451c80010046 0x16b4011c7770b66 0xafc19f88ae8067 0x3b44c982350142) (w 0x2c08a825d0436 0x46008849c808f 0xa844138b410972 0x2c17f883b0c0a)))) (q (q (q (w 0xb7428282d480c3 0x17fc3008129127a 0x231c2ae82e08107 0x6c10583b4810b) (w 0x190431b86070f62 0x2a040a684b90686 0x14267808502a6 0x1e4c4e0800b0aae)) (q (w 0x1a22042c33f0e0a 0x21416184b90022 0x18407680f10106 0x1ea43c9877f0a66) (w 0x293c4e085570016 0x465aa80050d2e 0x2a1c2d08b710251 0x2d5400885910efa))) (q (q (w 0x28f44e080470016 0x28e4019883f0eee 0x119449640118002 0x25b413b822f0a22) (w 0x11e119838f072e 0x110c55b836f147d 0x3e417f86050c5a 0x1434b8a4f16aa)) (q (w 0x11c1ce8b1d107e 0x270401180330022 0x8e2d780118eee 0x1a5c5aa82a31615) (w 0x164455f4033948e 0x11405d813d09da 0xa0436680f101ee 0x1ec434b8a4f1076)))))) (q (q (q (q (q (w 0xa8c401860b0fba 0x1402c851d148e 0x28e45aa85b10aae 0x116011883f0022) (w 0x1d4c3be85010401 0x4b45238a4f0b22 0x20e41f8b550532 0x16404185b10021)) (q (w 0x27040118011008a 0x20a451d40118eee 0xc1c0a9830d093a 0x1408e8a47014a) (w 0x8e00a803d05d2 0x209c181802d1475 0xc3424e8b690c22 0x14052830702a6))) (q (q (w 0x8c00a803d05d2 0x1160008a390022 0x11440782350eed 0x28e40008023059e) (w 0x12a011c01105d2 0x4011873f02a6 0x245451d40238022 0x5344fd8453008b)) (q (w 0x294101815304fa 0x1408e84ad05fa 0x12e00a82e90312 0x54c18680450299) (w 0xb3c40780a5060e 0xc2d6804b073a 0x1ddc00a82e9046a 0x440118a390002)))) (q (q (q (w 0x1b342c88ba48047 0xc1c3e88205061a 0x474523804905fa 0x2e9a022c2e9000a) (w 0x74c30587dd0b22 0x814186819b16d2 0xbf40e683070446 0xc02282cf101e)) (q (w 0x5400282e9046a 0x4451c80010eee 0x16c401140458046 0x203c04f819a8047) (w 0xc10882cf03da 0x1261748005046a 0xe040cc826b03fd 0x2522025c00506e6))) (q (q (w 0x12c0a980811636 0x1140cf800b0092 0x451c80110046 0x1a64026873a8003) (w 0x1c72008cb1d0d9e 0x8e34a871b0736 0x1d2c07987a7031d 0x1a6438a873b0e72)) (q (w 0x4c447640458d9e 0x1a8c348869f0093 0x1411f82e30d42 0x114c0a5806508e2) (w 0x124392404b88ea 0x1b9c38f871b0e3a 0xf4401e80050096 0x114c0a5806508e2))))) (q (q (q (q (w 0x1e3436b404988ea 0x12434786cb0ca6 0x19422980450546 0x11c40a58475148e) (w 0x41e8803d000a 0x19437e82a8808b 0xa8c45682e3057e 0xc544c68a471682)) (q (w 0x440118b55000a 0x2964119805912fa 0xf402284af163a 0x16b43bb800107a2) (w 0xa8c34b88ba8023 0x8e4e0800516aa 0x291c00083d1007a 0x4652c80111472))) (q (q (w 0x1a3c3658a4b0db5 0x12bc52382a30046 0x16b40084045800a 0x1413f87768023) (w 0xb32024c3d1007a 0x1416481bd0dfa 0x8ba025c3d1007a 0x1f643d68277047a)) (q (w 0x12c003837f12da 0xaec1c7897b000f 0x1ddc000823300be 0x12600080110092) (w 0x63c26781630051 0x18144c985c7072a 0x1d1c12386410c9a 0x1a5c5a080c105fe)))) (q (q (q (w 0xf4401e8005149e 0xa6002898d0aae 0x20fc0118a471382 0xf400880491472) (w 0xf42c0800107a2 0x8e3bb800107a2 0x1f3c315845d0189 0x176c1038723053a)) (q (w 0x141c47980b710e2 0x227c06180ba8097 0x19341f4836d088a 0x194039806f0c5e) (w 0x12c0608bf9081a 0x2d5452786971682 0x26342ab83d1007a 0x147402289c1000a))) (q (q (w 0x8c2578b1d0092 0xf4401e8011107e 0x29643bb8a390002 0x4652c8a3900fe) (w 0x8142b0857d0569 0xa8c456883b057e 0x2d5407c8233000a 0x1ddc58e85ad148e)) (q (w 0x2704002821d1472 0x41e8803d0022 0x154411e83508047 0x28bc1bf87d90f5a) (w 0x8cc02f83971326 0x440118777008b 0x5644e240238002 0x19415f887d046a)))))))) (q (q (q (q (q (q (w 0x1b34063883b0126 0x1a5c1518315163a 0x145238b550066 0xf4401e89c10046) (w 0xce51c80010022 0x264a024c7770b5a 0x264a025c0db121e 0x3b4025815b02b2)) (q (w 0x28f459e846700c2 0x24c5aa86970b62 0x12441f8011000a 0x28e41e8803d0046) (w 0x2242026c0330002 0xa843168b41055e 0x3e4121883b0c0a 0x293c5aa8697167a))) (q (q (w 0x44002804d163a 0xf4401e80230092 0x27040198a390002 0x1ddc00083d1007a) (w 0x8c0da81b08047 0x6c2019c0010022 0x400880230b5e 0x16c402e87e68093)) (q (w 0x2cf45278b550d2e 0xf44e08299000a 0x4401181b107a2 0x602480330002) (w 0xfb421b876b1389 0x660a280188023 0x168425c88430871 0x10c493402388b2)))) (q (q (q (w 0x142eb83fd0067 0x1422021c0ff0aae 0x22024c4a71056 0x296401285e10836) (w 0x3ac3134009963a 0x1d8403b83f3019e 0xa8c3c987050efe 0xb42d48866804b)) (q (w 0x1dc1f980eb0d2e 0x140128a410546 0x291c51c800108f2 0x2712012ca59147a) (w 0xb6119821b072a 0xdd410287af0591 0x13600282a310ea 0xbc3ec8587027d))) (q (q (w 0x95c02a842f06fe 0x1f42b584f7132a 0x1940348b410f86 0x40028a47009a) (w 0x914016803b12fa 0x2c7452c80ff0466 0x28e44e08245005a 0x157417d852c805f)) (q (w 0x113c22683ab06fa 0xdd443a80ed02ea 0xee00282a30002 0x133c1b680c10f81) (w 0x5d447e803701da 0x1a45a087c3007e 0x1a5c527803b00ca 0x423c8557000a))))) (q (q (q (q (w 0x2c8c4e24037948e 0x9401b89c08077 0xca012ca39005e 0x17cc2fb85c30b8e) (w 0xce07f8557000a 0x182c019802b0039 0x21d402d830f0086 0x304151865b16de)) (q (w 0x28f434b8a4f148e 0x270407f80050aae 0x147451c8025163a 0x1b0a012ca59005e) (w 0xdc41b68a41074a 0x86c01680ed037a 0x8cc002825d04fe 0x2cf418b8012805b))) (q (q (w 0xb458e80ff000a 0x27040128a591472 0x12245a74013948e 0x293c2808126805b) (w 0x2cf418b88030d2e 0x291c4e08a39000a 0xd4a009c0250026 0x6440fc81f70742)) (q (w 0x40c08680c903de 0x14460832b00da 0x9600182e90002 0x16b4009c0130b66) (w 0x20b41ee8a40805f 0xad410283010c06 0xe9400682bf0a22 0x11241b8842d09ce)))) (q (q (q (w 0x3b40de899306da 0x1412e821b072a 0x22006c233071e 0x2cf4520845900ee) (w 0xbc0098005147a 0x3458e80ff163a 0x264e0802f0026 0xd44bd805f000d)) (q (w 0x14119838f0012 0xadc2aa40078026 0x8bc4ae40098a72 0x2649f800915aa) (w 0xdac278864501c5 0xdb44c980410176 0x49403e844f05ca 0x155c000872f0a3a))) (q (q (w 0x2cec1a080e2801b 0x13fc262860d0c72 0x1dfc00685370aaa 0x6a019c6f50ee2) (w 0x181c00b8b3b05b6 0x2ec278864d0c26 0xb941b689930082 0x14092807d089e)) (q (w 0x439783170a3a 0x63200bc7930aae 0x176c59d82870032 0x13fc262860d0be6) (w 0x164400b85370aaa 0x293c11582b90066 0xf9407e80fb00ee 0x40a380ed0e5e)))))) (q (q (q (q (w 0x1a5c18b83051682 0xbc42da4019800a 0x6e00285370aaa 0x164437a87710019) (w 0x2413b801b002e 0x1cbc1f28019127e 0x2d0407680fb01fa 0x29041828077028e)) (q (w 0x2c451e8697149e 0x1459e83170002 0x293c0298a408013 0x2c7407f8a3d167a) (w 0x1451c89c10012 0x2601780070026 0xeac032836d06cd 0x14dc4bd87c30062))) (q (q (w 0xc140768b4102ea 0x400283170052 0x1a5c4e08a4f167a 0x4c51c800d800a) (w 0x26004802f000e 0x8c320802d0efd 0x3fc18b80c117f2 0x293c4e08557000a)) (q (w 0x1451e8697167a 0x1c0048b1d1472 0x1aa003ca59005e 0x1e741b983a1091a) (w 0x2b5413682510a72 0xc34193832306aa 0x175c2fa860b0072 0x1404480770bba)))) (w 0xc2d6803d0002 0x1e52c80070026 0x98b5e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,152),(1,15772475575),(2,46),(3,129207649943584),(4,136904969535520),(5,1761313),(6,337600155745879750609953238388894517690399),(7,1013428127551070343),(8,594282251218846718988129452113),(10,1499260),(14,3568530311641635819797157393001582385713922080),(15,1008892084478476336),(16,1008920126656036897),(17,37783396411919996394340384),(18,16712032439),(19,225993552208042804088676229647350201509996499757694986),(21,166042362306595),(28,1360213543652614158),(29,72544220083454925717250182),(30,1499214),(34,1117021915707990175),(35,9150670557278254055630),(36,309519165554777856006091440157),(37,74961333848391248315072646),(39,53803065731103248261447712),(43,69521499733069779044368416),(44,15772475617),(49,68009715026031669142495374),(56,1008893738108370977),(58,62265583384414002365939759),(61,7896026206101379883147),(68,157242443956255),(70,8671005660219421483147),(73,118211392823431),(77,7600707155339020124207),(79,12282093703),(80,129205234032779),(82,12282183830),(84,131951059410991),(85,299616552525263421529146122272),(135,4169401060404111015953),(141,702640715096137761),(166,1277980),(169,10671595675),(172,10671579283),(173,10671579275),(176,123709622419609),(183,1040455769475244167),(186,968387733029593238),(187,87971601793039),(188,968361341327909006),(218,1892577),(221,702640715029028897),(227,1035951069262037025),(230,123705729720470),(244,94018043199622),(246,124804368777350),(249,95117554827398),(250,99515601338502),(281,15772475619),(282,129204562944139),(284,101716906573991),(290,131957167808651),(296,15772000427),(300,15771984011),(302,129208120172694),(306,10604478497),(310,12282339469),(318,13356163207),(332,704545),(346,129208187412646),(356,12013617286),(363,12617924778),(371,11946770586),(372,1499315),(375,87971601784979),(379,55012028466725677159202870),(380,123705729687699),(382,12282282134),(411,136354609963191),(421,129205234229421),(423,36572404367797585294180384),(431,87421443268753),(436,118208171581593),(453,299615645461810701747874029590),(456,11843165506083527901201),(464,12282314909),(467,113810192195723),(482,123155772473377),(521,299615645646426766220542205984),(529,14430134419),(531,8301967166263362986119),(533,14832804018),(590,15033663581),(610,127243907094936548807204902),(626,34155954825249060334985233),(694,8302025743848468324497),(710,1116992772810154000),(740,3547439),(747,3383583),(756,1035908187906162790),(762,3481903),(777,3547457),(786,255041945181199821217651351566),(818,87421443252359),(820,9150409306712719835270),(843,126456051392551),(864,1035913683047817277),(870,34154552733070276633559054),(889,927821796849270862),(892,1008886590141939808),(913,9150620988537844391975),(947,1080987069696835665),(953,100617461899414),(955,234),(974,792352958149339777467081490464),(988,79169199677487),(1050,80273610948732),(1052,19647258430258388293517334),(1062,1891538234929102862),(1068,279803768724034196522601160718),(1079,1121522765482598606),(1080,19647110820264355939139598),(1082,14508844000472858901004302),(1109,96718529974000387191210001),(1120,1121496924475826326),(1137,1013397337668722827),(1169,12987016787981905428497),(1176,8671005660219488985293),(1201,972895730301067417),(1206,124259176693906),(1213,1085496717980852429),(1225,136349240868998),(1237,34155991763780352531103776),(1242,824246703410585742),(1248,1490998),(1250,1080993112984207494),(1283,932333094467477639),(1308,64),(1310,1835104),(1312,1687630),(1315,1966192),(1319,1884262),(1324,1294366),(1346,1013397337601654926),(1386,124806650757288),(1393,84672194363526),(1411,87971601793159),(1422,1753174),(1438,2031736),(1440,1179664),(1447,12987052816778924843040),(1458,106692167985821077882535953),(1460,96722920708922994317451296),(1474,534854175943384603354314457224),(1490,927820694115704847),(1513,1008919575892967457),(1515,8671005660219421368459),(1525,1035941177348661382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x290418b80770d99 0x16c45238697167a 0x240038059000a 0x1c8a009c9c11472) (w 0x5e4388875062e 0x421181050899 0x102c007803a8033 0x3e00084730032)) (q (w 0x2cf434b83170d99 0x291c0078b4100d2 0x1640068059000a 0x1c0048a390026) (w 0x19403184b2801b 0x15b415180170856 0x24c41648161148e 0x76c2058bd7084e))) (q (q (w 0x2c7407f80590002 0x1a45a0400f800a 0x1400780a9002e 0x2451c801300b2) (w 0x3458e80ff000e 0x29644e080070b62 0x9e43ce8a38800f 0x2b5413682510696)) (q (w 0xc341938323066e 0x175c2fa860b0072 0x404480770bba 0x940018005007a) (w 0x28f2001c00714b2 0x29640018a390366 0x40c08681e8800f 0x1dcc11c40098002)))) (q (q (q (w 0x94400482fd060e 0x417483a104b2 0x362d780068013 0x1c007c059149d) (w 0x291c18b838a8027 0xa6407f836f167a 0x1451c80131482 0x270400385b1001a)) (q (w 0x4e00182650012 0xa8c26280651099 0x2d04523850100c6 0x83400085b1167a) (w 0x6bc009800f000a 0x2400389c11472 0x340018265033e 0x2712001c77714b2))) (q (q (w 0x8cc00082ef02de 0x81400e4007848a 0x13fc30985c9056a 0x190418787930e0a) (w 0x248c08780491356 0xa8c28e814d093a 0x2d040e483fb000a 0x28e45238007039e)) (q (w 0x42d689c1147a 0x972004c7770006 0x1142d980470216 0x363bb80030002) (w 0x281c03840098012 0x1dda007c19f0042 0xc004819f000e 0x1892003c00d0b5a))))) (q (q (q (q (w 0x1bcc17b806507e6 0x1403d81990bd2 0x41af8665039e 0x7b44b64009963a) (w 0x1be2006c15b0592 0x7a2004c07b0012 0x402782e70202 0x172401340138592)) (q (w 0x2fac5c24017861e 0xda423c886f089e 0xd7c33281cf0216 0x1ec00940198002) (w 0xd7c3328019001a 0xe9c4e240198002 0x28e452382a30032 0x40e7866506be))) (q (q (w 0x7200cc0050006 0x1b0416f89c1041a 0x17245b483590056 0x26ac32084db0c26) (w 0xc1b480050976 0xda424e8a3d0002 0x2a428e80030002 0x28e400280070032)) (q (w 0x2e9431287528037 0x15c2c889c10eea 0x14054801b163a 0x291c00380190ece) (w 0x6c0498010803b 0x74001800108f2 0x43c03380168023 0x136c281870510b2)))) (q (q (q (w 0x293c34b8b410c82 0x53425d89ab0092 0x2c1c0094017893a 0x6e00081530392) (w 0x28f45a083fb002d 0x1474008808d0036 0x1400380190152 0xc00e89c11472)) (q (w 0x281c0094011948e 0x4e00081530392 0x463bb80110b65 0x1c400086650011) (w 0x19945238a390546 0x3c0058007000a 0x4008819f05de 0x54c0bb40098006))) (q (q (w 0xf145e987670c4a 0x3c00481c70152 0x440cf82991382 0x1c0018001000a) (w 0x5e403c89928013 0x16b4000835f0cca 0x3403d8ae28023 0x41af86650022)) (q (w 0x5e00180090023 0x290434b83911155 0x665a082a1167a 0x1400dc9c11472) (w 0x1c00480170b5a 0x56c0ac81ec803b 0x24c0ba804b12f6 0x862d680010216)))))) (q (q (q (q (w 0x16445a78b650e49 0x1164009801f093a 0x2d0459e8a3d0542 0x28e42d68017000a) (w 0x24010808d163a 0x1ddc001801d000e 0xa143dc8a388013 0xafc18086030bea)) (q (w 0x3b4032805105ce 0x8340cb80750332 0x67c4e0800f02a6 0x5c00481c7078a) (w 0xc0008005000e 0x1e84272875e800f 0x41c00640098f32 0x74417c8a850332))) (q (q (w 0x16bc003400f8002 0x8d42cf88348027 0xc5c05582bf0826 0x1a5c59e8501069e) (w 0x291c15189c1149e 0x16417c80050cca 0x400180071472 0x5c00c89c0802f)) (q (w 0x16400980051472 0x4400d4017800e 0x1402c8013002e 0x463bb8003000e) (w 0xb9c16b815306a5 0xb240f481f303ea 0x44009ca07074e 0xc00381d105f2)))) (q (q (q (w 0x3b441c40118002 0x8d40cb833f057e 0x1404d800d0142 0x660da8006802f) (w 0x199400688e315c5 0x36005800105f2 0x2200dc11b0375 0x41c00b858d062e)) (q (w 0x3c2d7801b039a 0xa6400581d105f2 0x640008a391382 0x1c008800d0152) (w 0x16c43bb80050006 0xbe40e88013000e 0x160018001000e 0x1dbc3be80230ec5))) (q (w 0x258c00a8a390b22 0x2a144da83c5026e 0x19a404f827d0cca 0x56c0a98159061a) (w 0x42405283071182 0x4001800505d2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h61 h95 h96 h97 h109 h123 h126 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z914 82),Z2041,Z3575⟩,⟨Z332,(R (R Z1151 u31 31) u55 55),Z2269,(R Z3908 u109 109)⟩,⟨Z539,(R (R Z1367 u31 31) u59 59),Z2652,Z4010⟩,⟨Z720,Z1792,(R u128 Z3110 128),Z4135⟩⟩,⟨⟨(R u65 Z125 65),Z962,Z2100,Z3683⟩,⟨Z378,Z1190,Z2342,Z3931⟩,⟨Z559,Z1413,Z2736,Z4046⟩,⟨Z778,(R u98 Z1839 98),(R u61 Z3183 61),Z4163⟩⟩,⟨⟨Z194,(R u82 Z1008 82),(R (R Z2193 u47 47) u59 59),Z3764⟩,⟨(R u1 Z423 1),Z1260,Z2474,Z3955⟩,⟨Z616,Z1513,(R Z2805 u126 126),(R Z4073 u96 96)⟩,⟨Z794,(R u98 Z1937 98),Z3328,Z794⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1081 18),Z2236,Z3858⟩,⟨Z497,(R u18 Z1305 18),(R u98 (R u82 Z2577 82) 98),Z3978⟩,⟨(R Z668 u109 109),(R u34 (R Z1729 u2 2) 34),(R (R Z2960 u123 123) u125 125),(R Z4113 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1988,Z3467,(R u18 (R u1 Z836 1) 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z924,Z2045,Z3613⟩,⟨Z336,Z1156,(R u61 Z2286 61),Z3916⟩,⟨Z544,(R (R Z1392 u95 95) u123 123),Z2671,(R Z4019 u96 96)⟩,⟨Z724,(R u34 Z1802 34),(R u128 Z3116 128),(R Z4140 u126 126)⟩⟩,⟨⟨(R u65 Z129 65),Z967,(R u98 Z2145 98),Z3716⟩,⟨Z386,Z1200,Z2368,Z3935⟩,⟨Z563,Z1429,(R (R Z2750 u119 119) u125 125),(R Z4055 u109 109)⟩,⟨Z782,Z1877,(R u61 Z3187 61),(R Z4167 u126 126)⟩⟩,⟨⟨(R u1 Z211 1),Z1023,Z2211,Z3789⟩,⟨(R u65 Z437 65),Z1268,(R u128 Z2480 128),Z3962⟩,⟨Z633,Z1532,(R (R Z2883 u55 55) u64 64),(R Z4077 u96 96)⟩,⟨Z804,(R u98 Z1944 98),Z3339,Z804⟩⟩,⟨⟨Z308,(R u82 Z1103 82),Z2250,Z3866⟩,⟨(R Z510 u66 66),(R u82 Z1323 82),Z2594,Z3984⟩,⟨Z703,(R u98 Z1739 98),Z2990,Z4120⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2009 u111 111) u119 119),Z3495,(R u82 (R u65 Z862 65) 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z948,Z2053,Z3618⟩,⟨Z343,(R Z1176 u95 95),(R Z2298 u47 47),Z3920⟩,⟨Z548,Z1397,Z2680,(R Z4033 u126 126)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1814 34),(R u63 (R u61 Z3127 61) 63),Z4145⟩⟩,⟨⟨Z173,(R u18 Z981 18),(R u98 Z2154 98),Z3733⟩,⟨Z400,Z1214,(R (R Z2379 u109 109) u126 126),Z3940⟩,⟨Z590,Z1447,Z2755,Z4063⟩,⟨Z786,(R (R Z1900 u97 97) u109 109),(R u128 (R u127 Z3298 127) 128),Z786⟩⟩,⟨⟨(R u65 Z232 65),Z1058,(R (R Z2222 u111 111) u123 123),Z3826⟩,⟨(R u65 Z446 65),Z1277,Z2513,Z3969⟩,⟨Z646,(R (R Z1550 u96 96) u126 126),(R u128 Z2902 128),Z4103⟩,⟨Z810,Z1958,Z3434,Z810⟩⟩,⟨⟨Z315,(R u82 Z1113 82),Z2255,Z3896⟩,⟨Z515,(R u82 Z1331 82),(R (R Z2620 u55 55) u59 59),Z3993⟩,⟨Z707,Z1777,(R Z3017 u126 126),(R Z4125 u109 109)⟩,⟨(R u82 Z901 82),Z2016,Z3536,(R u82 Z901 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z952,Z2063,Z3639⟩,⟨Z347,(R (R Z1181 u95 95) u119 119),Z2332,(R Z3925 u96 96)⟩,⟨Z555,Z1402,Z2697,Z4039⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1829 98),(R u63 (R u61 Z3138 61) 63),Z4156⟩⟩,⟨⟨Z185,(R u82 Z998 82),(R u98 Z2161 98),Z3760⟩,⟨Z404,Z1227,(R (R Z2458 u47 47) u64 64),(R Z3951 u109 109)⟩,⟨Z612,(R (R Z1496 u95 95) u125 125),Z2783,(R (R Z4069 u96 96) u109 109)⟩,⟨Z790,(R u34 Z1910 34),Z3321,Z790⟩⟩,⟨⟨(R u65 Z239 65),Z1069,Z2229,Z3831⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),(R u34 (R u18 Z2551 18) 34),Z3974⟩,⟨Z656,(R (R Z1630 u31 31) u64 64),(R u61 Z2919 61),Z4107⟩,⟨Z818,(R (R Z1982 u47 47) u55 55),Z3462,Z818⟩⟩,⟨⟨Z328,(R u82 Z1120 82),Z2259,Z3901⟩,⟨Z522,Z1341,(R (R Z2642 u119 119) u123 123),Z4000⟩,⟨Z716,Z1781,(R (R Z3094 u59 59) u64 64),(R Z4129 u109 109)⟩,⟨(R u82 Z907 82),Z2025,Z3543,(R u82 Z907 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 (R Z916 u66 66) 82),Z2042,Z3577⟩,⟨Z333,(R (R Z1153 u31 31) u55 55),Z2275,Z3909⟩,⟨Z541,Z1381,Z2654,Z4014⟩,⟨Z721,(R Z1794 u97 97),Z3113,Z4136⟩⟩,⟨⟨(R u65 Z126 65),Z963,Z2106,Z3684⟩,⟨Z382,Z1191,Z2343,Z3932⟩,⟨Z560,Z1423,Z2745,Z4048⟩,⟨Z779,Z1850,(R u61 Z3184 61),(R Z4164 u126 126)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1009 82),(R (R Z2195 u47 47) u59 59),Z3774⟩,⟨(R u1 Z424 1),Z1262,(R u128 Z2475 128),Z3956⟩,⟨Z617,Z1514,Z2859,(R Z4074 u96 96)⟩,⟨Z795,(R u98 Z1938 98),Z3333,Z795⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1083 18),Z2240,Z3860⟩,⟨Z498,(R u82 Z1316 82),(R u98 (R u82 Z2583 82) 98),Z3979⟩,⟨(R Z670 u109 109),(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),(R Z4114 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1997,Z3488,(R u18 (R u1 Z838 1) 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z926,Z2046,Z3614⟩,⟨Z340,Z1158,(R u61 Z2293 61),(R Z3917 u126 126)⟩,⟨Z545,(R (R Z1393 u95 95) u123 123),Z2673,(R Z4024 u109 109)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1803 34),(R Z3121 u123 123),Z4141⟩⟩,⟨⟨(R u65 Z130 65),Z970,(R u98 Z2148 98),Z3719⟩,⟨Z388,Z1202,Z2370,Z3936⟩,⟨Z564,Z1430,(R Z2751 u125 125),Z4056⟩,⟨Z783,Z1881,Z3195,Z783⟩⟩,⟨⟨(R u65 Z226 65),Z1048,(R (R Z2217 u111 111) u123 123),Z3791⟩,⟨(R u65 Z440 65),Z1271,(R u128 Z2481 128),Z3964⟩,⟨Z634,Z1534,(R (R Z2884 u55 55) u64 64),(R (R Z4078 u96 96) u126 126)⟩,⟨Z805,(R u98 Z1948 98),Z3341,Z805⟩⟩,⟨⟨Z309,(R u82 Z1107 82),Z2252,Z3875⟩,⟨(R Z511 u66 66),(R u82 Z1325 82),(R (R Z2615 u55 55) u59 59),Z3986⟩,⟨Z704,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2994,Z4122⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2010 u111 111) u119 119),Z3496,(R u82 (R u65 Z864 65) 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z949,Z2055,Z3619⟩,⟨Z344,(R (R Z1177 u95 95) u119 119),Z2329,Z3921⟩,⟨Z550,Z1399,Z2681,Z4034⟩,⟨Z751,(R u98 Z1826 98),(R u63 (R u61 Z3128 61) 63),(R Z4151 u126 126)⟩⟩,⟨⟨Z174,(R u18 Z982 18),(R u98 Z2157 98),Z3735⟩,⟨Z401,Z1215,(R (R Z2380 u109 109) u126 126),Z3942⟩,⟨Z599,Z1478,Z2767,(R Z4064 u126 126)⟩,⟨Z787,(R (R Z1903 u97 97) u109 109),(R u128 (R (R Z3316 u96 96) u126 126) 128),Z787⟩⟩,⟨⟨(R u65 Z233 65),Z1063,Z2223,Z3828⟩,⟨(R u65 Z447 65),Z1280,Z2525,Z3970⟩,⟨Z647,(R (R Z1552 u96 96) u126 126),(R u128 Z2903 128),(R Z4104 u109 109)⟩,⟨Z812,Z1959,Z3439,Z812⟩⟩,⟨⟨Z317,(R u82 Z1114 82),Z2256,Z3897⟩,⟨Z518,(R u82 Z1332 82),Z2630,Z3994⟩,⟨Z709,Z1778,Z3071,(R Z4126 u109 109)⟩,⟨(R u82 Z902 82),Z2019,Z3539,(R u82 Z902 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z953,Z2064,Z3641⟩,⟨Z349,Z1182,Z2333,Z3928⟩,⟨Z556,Z1404,Z2699,(R Z4040 u109 109)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1836 98),(R u63 (R u61 Z3139 61) 63),(R Z4157 u126 126)⟩⟩,⟨⟨Z187,(R u82 Z999 82),(R u98 Z2163 98),Z3761⟩,⟨Z405,(R Z1230 u96 96),(R (R Z2459 u47 47) u64 64),Z3952⟩,⟨Z613,(R (R Z1497 u95 95) u125 125),Z2789,(R Z4070 u96 96)⟩,⟨Z791,(R u34 Z1922 34),Z3324,Z791⟩⟩,⟨⟨Z275,Z1070,Z2230,Z3832⟩,⟨Z455,(R u18 Z1293 18),(R u34 (R u18 Z2557 18) 34),Z3975⟩,⟨Z658,(R (R Z1631 u31 31) u64 64),Z2946,Z4108⟩,⟨Z821,(R (R Z1983 u47 47) u55 55),Z3463,Z821⟩⟩,⟨⟨Z329,(R u82 Z1121 82),Z2262,Z3902⟩,⟨Z524,(R (R Z1363 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z4006⟩,⟨Z717,Z1789,(R (R Z3096 u59 59) u64 64),(R Z4130 u109 109)⟩,⟨(R u82 Z909 82),Z2031,Z3559,(R u82 Z909 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z917,Z2043,Z3578⟩,⟨Z334,(R (R Z1154 u31 31) u55 55),(R u61 Z2282 61),Z3912⟩,⟨Z542,(R (R Z1389 u95 95) u123 123),Z2655,(R Z4015 u126 126)⟩,⟨Z722,(R Z1795 u97 97),(R u128 Z3114 128),Z4137⟩⟩,⟨⟨(R u65 Z127 65),Z964,(R (R Z2112 u97 97) u109 109),Z3686⟩,⟨Z383,Z1192,Z2344,Z3933⟩,⟨Z561,Z1424,(R (R Z2747 u119 119) u125 125),(R Z4049 u126 126)⟩,⟨Z780,Z1852,(R u61 Z3185 61),Z4165⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1010 82),(R (R Z2196 u47 47) u59 59),Z3784⟩,⟨(R u1 Z426 1),Z1265,(R u128 Z2477 128),Z3957⟩,⟨Z618,Z1515,(R (R Z2880 u55 55) u64 64),(R Z4075 u96 96)⟩,⟨Z796,(R u98 Z1942 98),Z3335,Z796⟩⟩,⟨⟨Z300,(R u18 Z1087 18),Z2241,Z3861⟩,⟨Z501,(R u82 Z1319 82),(R u98 (R u82 Z2586 82) 98),(R Z3980 u126 126)⟩,⟨Z698,(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),Z4115⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2005 u111 111) u119 119),Z3491,(R u18 (R u1 Z840 1) 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z935,Z2047,Z3616⟩,⟨Z341,Z1161,(R u61 Z2295 61),Z3918⟩,⟨Z546,Z1394,Z2678,Z4025⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1811 34),(R u63 (R u61 Z3125 61) 63),Z4142⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z972 18),(R u98 Z2151 98),Z3722⟩,⟨Z392,Z1211,(R (R Z2376 u109 109) u126 126),Z3938⟩,⟨Z565,(R Z1442 u96 96),(R (R Z2752 u119 119) u125 125),Z4060⟩,⟨Z784,Z1882,(R u128 (R u127 Z3295 127) 128),Z784⟩⟩,⟨⟨(R u65 Z227 65),Z1051,(R (R Z2219 u111 111) u123 123),Z3792⟩,⟨(R u65 Z441 65),Z1273,(R Z2483 u111 111),Z3965⟩,⟨Z643,(R (R Z1548 u96 96) u126 126),Z2897,(R Z4083 u109 109)⟩,⟨Z807,(R u98 Z1950 98),Z3359,Z807⟩⟩,⟨⟨Z310,(R u82 Z1108 82),Z2253,Z3881⟩,⟨Z512,(R u82 Z1328 82),(R (R Z2616 u55 55) u59 59),(R Z3987 u96 96)⟩,⟨Z705,Z1746,Z2995,(R Z4123 u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,Z3517,(R u82 (R u65 Z866 65) 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z950,Z2056,Z3620⟩,⟨Z345,(R (R Z1179 u95 95) u119 119),Z2330,Z3923⟩,⟨Z551,Z1400,Z2682,(R Z4035 u96 96)⟩,⟨(R Z771 u95 95),(R u98 Z1827 98),(R u63 (R u61 Z3136 61) 63),(R Z4152 u126 126)⟩⟩,⟨⟨Z176,(R u18 Z985 18),(R u98 Z2158 98),Z3756⟩,⟨Z402,Z1218,Z2435,(R Z3946 u96 96)⟩,⟨Z604,Z1490,Z2768,(R Z4067 u96 96)⟩,⟨Z788,(R (R Z1904 u97 97) u109 109),Z3317,Z788⟩⟩,⟨⟨(R u65 Z237 65),Z1064,Z2224,Z3829⟩,⟨(R u65 Z449 65),Z1282,(R Z2537 u97 97),(R Z3971 u109 109)⟩,⟨Z650,(R (R Z1628 u31 31) u64 64),(R Z2908 u119 119),Z4105⟩,⟨Z814,Z1971,Z3445,Z814⟩⟩,⟨⟨Z318,(R u82 Z1115 82),Z2257,Z3899⟩,⟨Z519,(R u82 Z1334 82),Z2636,(R Z3997 u109 109)⟩,⟨Z713,Z1779,(R (R Z3092 u59 59) u64 64),(R Z4127 u109 109)⟩,⟨(R u82 Z903 82),Z2020,Z3540,(R u82 Z903 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z960,Z2093,Z3661⟩,⟨Z352,Z1184,Z2339,Z3929⟩,⟨Z557,Z1406,Z2700,Z4041⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1837 98),(R u63 (R u61 Z3140 61) 63),Z4160⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1000 82),Z2170,Z3762⟩,⟨(R u1 Z411 1),(R Z1234 u96 96),(R (R Z2460 u47 47) u64 64),Z3953⟩,⟨Z614,(R (R Z1499 u95 95) u125 125),(R Z2800 u126 126),(R Z4071 u96 96)⟩,⟨Z792,(R u98 Z1932 98),Z3325,Z792⟩⟩,⟨⟨Z287,Z1072,Z2233,Z3848⟩,⟨Z486,(R u18 Z1297 18),(R u34 (R u18 Z2560 18) 34),Z3976⟩,⟨(R Z666 u109 109),(R u34 (R u1 Z1666 1) 34),Z2958,Z4110⟩,⟨(R Z829 u96 96),(R (R Z1984 u47 47) u55 55),Z3464,(R Z829 u96 96)⟩⟩,⟨⟨Z330,Z1126,Z2265,(R Z3903 u96 96)⟩,⟨Z529,(R (R Z1364 u31 31) u59 59),(R (R Z2646 u119 119) u123 123),Z4008⟩,⟨Z718,Z1790,(R u128 Z3108 128),(R Z4131 u109 109)⟩,⟨(R u82 Z910 82),Z2039,Z3560,(R u82 Z910 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z922,Z2044,Z3579⟩,⟨Z335,(R (R Z1155 u31 31) u55 55),(R u61 Z2284 61),Z3914⟩,⟨Z543,(R (R Z1390 u95 95) u123 123),Z2656,(R Z4016 u126 126)⟩,⟨Z723,(R Z1796 u97 97),(R u128 Z3115 128),Z4139⟩⟩,⟨⟨(R u65 Z128 65),Z966,Z2117,Z3688⟩,⟨Z385,Z1199,Z2345,Z3934⟩,⟨Z562,Z1428,(R (R Z2748 u119 119) u125 125),(R Z4050 u96 96)⟩,⟨Z781,Z1866,(R u61 Z3186 61),(R Z4166 u126 126)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1011 82),Z2200,Z3787⟩,⟨(R u65 Z434 65),Z1267,(R u128 Z2478 128),(R Z3960 u126 126)⟩,⟨Z622,Z1516,(R (R Z2881 u55 55) u64 64),(R Z4076 u96 96)⟩,⟨Z797,(R u98 Z1943 98),Z3337,Z797⟩⟩,⟨⟨Z303,(R u18 Z1094 18),Z2242,Z3864⟩,⟨(R Z509 u66 66),(R u82 Z1322 82),(R u98 (R u82 Z2587 82) 98),Z3983⟩,⟨Z700,(R u98 Z1737 98),Z2965,Z4118⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2008 u111 111) u119 119),Z3493,(R u82 (R u65 Z859 65) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z936,Z2052,Z3617⟩,⟨Z342,Z1167,(R u61 Z2296 61),Z3919⟩,⟨Z547,Z1395,Z2679,Z4030⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1813 34),(R u63 (R u61 Z3126 61) 63),Z4144⟩⟩,⟨⟨Z172,(R u18 Z973 18),(R u98 Z2152 98),Z3724⟩,⟨Z399,Z1212,(R (R Z2378 u109 109) u126 126),(R Z3939 u126 126)⟩,⟨Z588,(R Z1446 u96 96),Z2753,Z4062⟩,⟨Z785,Z1894,(R u128 (R u127 Z3296 127) 128),Z785⟩⟩,⟨⟨(R u65 Z231 65),Z1053,(R (R Z2221 u111 111) u123 123),Z3800⟩,⟨(R u65 Z443 65),Z1274,Z2488,(R Z3966 u96 96)⟩,⟨Z645,(R (R Z1549 u96 96) u126 126),(R u128 Z2900 128),(R Z4101 u126 126)⟩,⟨Z808,Z1955,Z3395,Z808⟩⟩,⟨⟨Z314,(R u82 Z1109 82),Z2254,Z3895⟩,⟨Z513,(R u82 Z1329 82),(R (R Z2619 u55 55) u59 59),(R Z3988 u96 96)⟩,⟨Z706,Z1763,Z3001,(R Z4124 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2013,Z3521,(R u18 (R Z900 u2 2) 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z951,Z2057,Z3632⟩,⟨Z346,(R (R Z1180 u95 95) u119 119),Z2331,Z3924⟩,⟨Z554,Z1401,Z2696,Z4038⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1828 98),(R u63 (R u61 Z3137 61) 63),Z4154⟩⟩,⟨⟨Z184,(R u82 Z997 82),(R u98 Z2160 98),Z3758⟩,⟨Z403,Z1224,(R (R Z2456 u47 47) u64 64),Z3949⟩,⟨Z610,(R (R Z1495 u95 95) u125 125),Z2782,(R Z4068 u96 96)⟩,⟨Z789,Z1905,Z3318,Z789⟩⟩,⟨⟨(R u65 Z238 65),Z1065,Z2228,Z3830⟩,⟨(R u65 Z450 65),Z1285,(R Z2538 u97 97),Z3972⟩,⟨Z652,(R (R Z1629 u31 31) u64 64),Z2912,Z4106⟩,⟨Z816,(R (R Z1979 u47 47) u55 55),Z3460,Z816⟩⟩,⟨⟨Z320,(R u82 Z1119 82),Z2258,Z3900⟩,⟨Z520,Z1337,(R (R Z2641 u119 119) u123 123),(R Z3998 u109 109)⟩,⟨Z715,Z1780,(R (R Z3093 u59 59) u64 64),(R Z4128 u109 109)⟩,⟨(R u82 Z906 82),Z2021,Z3542,(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z961,Z2094,Z3680⟩,⟨Z353,Z1187,Z2341,(R Z3930 u109 109)⟩,⟨Z558,Z1411,Z2733,Z4042⟩,⟨Z777,(R u98 Z1838 98),(R u61 Z3182 61),(R Z4161 u126 126)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1007 82),(R (R Z2191 u47 47) u59 59),Z3763⟩,⟨(R u1 Z417 1),Z1235,(R u128 Z2473 128),Z3954⟩,⟨Z615,Z1500,(R Z2801 u126 126),(R Z4072 u96 96)⟩,⟨Z793,(R u98 Z1936 98),Z3327,Z793⟩⟩,⟨⟨Z288,(R u18 Z1077 18),Z2235,Z3854⟩,⟨Z488,(R u18 Z1299 18),(R u34 (R u18 Z2561 18) 34),Z3977⟩,⟨(R Z667 u109 109),(R u34 (R u1 Z1669 1) 34),(R (R Z2959 u123 123) u125 125),Z4112⟩,⟨(R u18 (R u1 Z833 1) 18),Z1985,Z3465,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z331,Z1129,Z2267,Z3906⟩,⟨Z531,(R (R Z1366 u31 31) u59 59),Z2647,Z4009⟩,⟨Z719,Z1791,(R u128 Z3109 128),(R (R Z4132 u109 109) u126 126)⟩,⟨(R u82 Z912 82),Z2040,Z3572,(R u82 Z912 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
