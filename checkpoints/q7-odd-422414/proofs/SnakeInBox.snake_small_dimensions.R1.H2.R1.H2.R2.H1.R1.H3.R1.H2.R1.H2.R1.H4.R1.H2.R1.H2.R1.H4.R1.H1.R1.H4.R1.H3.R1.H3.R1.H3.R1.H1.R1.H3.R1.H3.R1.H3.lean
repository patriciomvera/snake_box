import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2521637 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 105565599039546) (lf 90119) (lf 90119)) (lf 123705863938193) (lf 99740291233316286277107722) (lf 2072701)) (node (node (lf 112711552868493) (lf 131956428636256) (lf 112711552868493) (lf 112711552868493)) (lf 4094042157) (lf 117661972979858) (lf 3522875)) (node (lf 954862087519248530) (lf 16443220149) (lf 68725987057749) (lf 3383707)) (node (lf 33537051025421) (lf 139100905906333) (lf 1630362445917274154) (lf 119857371365406))) (node (node (node (lf 4765048839) (lf 119859653066816) (lf 4765048839) (lf 4765048839)) (lf 368681) (lf 15906480331) (lf 3162371)) (node (node (lf 87420906365067) (lf 16644915306) (lf 87420906365067) (lf 87420906365067)) (lf 1360113478899417102) (lf 119311441748119) (lf 3162443)) (node (lf 118209782145171) (lf 12953395353) (lf 139103322218701) (lf 128652524994576)) (node (lf 18144022454287) (lf 680003) (lf 139104396091565) (lf 1335363))) (node (node (node (lf 9740205152083657170950) (lf 2031683) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 127004935774343) (lf 53331750412365) (lf 3522833)) (node (lf 114908697059469) (lf 62126769446957) (lf 123709622509769) (lf 3408225)) (node (lf 14563877013) (lf 102816351084699) (lf 123709823778976) (lf 123155503644696)) (node (lf 18144022470673) (lf 127008023060679) (lf 1080992568866095278) (lf 2031651))) (node (node (node (lf 10403029131) (lf 1884374) (lf 10403029131) (lf 10403029131)) (lf 15637749897) (lf 132506252353741) (lf 3326245)) (node (lf 12013707411) (lf 3959857203) (lf 1558296054712647706) (lf 3457393)) (node (lf 120407194837147) (lf 95509714816837451367415836) (lf 1044962122311188646) (lf 119857237147676)) (node (lf 53328528744465) (lf 14564270279) (lf 1666395640378834994) (lf 16644423726)))) (node (node (node (node (lf 1204359) (lf 119859250413626) (lf 1204359) (lf 1204359)) (lf 7084274890716363292816) (lf 120410416439435) (lf 1711436585662906428)) (node (node (lf 1171471) (lf 1884389) (lf 1171471) (lf 1171471)) (lf 11611234445) (lf 6241853525) (lf 3408193)) (node (lf 1252013892092182534) (lf 100617260679318) (lf 105181121517887267174711324) (lf 10939924496)) (node (lf 103914654638235) (lf 9298023808193998979228) (lf 1941613) (lf 15436333086))) (node (node (node (lf 13355786375) (lf 15436611648) (lf 13355786375) (lf 13355786375)) (lf 1482915) (lf 15906611405) (lf 3293443)) (node (node (lf 113809185431687) (lf 16913465468) (lf 113809185431687) (lf 113809185431687)) (lf 11879702671) (lf 972895731106496662) (lf 3457359)) (node (lf 118209782145159) (lf 1116998272919437480) (lf 139103053652125) (lf 85772107743256)) (node (lf 1288047087694561294) (lf 696387) (lf 9298226494919463764140) (lf 1753251))) (node (node (node (lf 92919001391241) (lf 123159127523406) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 62128917192783) (lf 3244315)) (node (lf 6493974569610265067656) (lf 97318524526737) (lf 119311441666201) (lf 3539297)) (node (lf 32437673631771) (lf 103366643761306) (lf 128658163130530) (lf 131951596797976)) (node (lf 35736342749209) (lf 127008023044231) (lf 1657386792527724592) (lf 102266258800686))) (node (node (node (lf 13624270987) (lf 16913186940) (lf 13624270987) (lf 13624270987)) (lf 58827026554891) (lf 123709085524113) (lf 3244331)) (node (lf 14161207443) (lf 102816619585683) (lf 121510733373595) (lf 3391859)) (node (lf 120407060603019) (lf 139101174472891) (lf 136904835915977) (lf 128653330300956)) (node (lf 88521357631633) (lf 15638077641) (lf 13724936101521842143284) (lf 1491011)))) (node (node (node (node (lf 1335443) (lf 15436562490) (lf 1335443) (lf 1335443)) (lf 352291) (lf 1053962173263995018) (lf 139104664395965)) (node (node (lf 43433863553039) (lf 2031717) (lf 43433863553039) (lf 43433863553039)) (lf 15906250925) (lf 16443416787) (lf 3547567)) (node (lf 87421443301511) (lf 12953510057) (lf 123709890977949) (lf 105562780467216)) (node (lf 121506572181645) (lf 175926223011872) (lf 110016382146554406048989228) (lf 138549069316126))) (node (node (node (lf 11208417415) (lf 138551351017536) (lf 11208417415) (lf 11208417415)) (lf 1482925) (lf 1504246261309063238) (lf 3514795)) (node (lf 113810124955787) (lf 1450033) (lf 118211594469526) (lf 3359067)) (node (lf 1253401) (lf 32439015923739) (lf 1843297) (lf 95667712540696)) (node (lf 88521357582479) (lf 1876169) (lf 1974479) (lf 15033720928))) (node (node (node (lf 900812294652502150) (lf 128656685744206) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046766631) (lf 62128917192777) (lf 3408159)) (node (lf 7674638256168252850312) (lf 132504104607917) (lf 136904298930377) (lf 3359083)) (node (lf 50029859659795) (lf 35738222026781) (lf 958565) (lf 10940022812)) (node (lf 53330676293663) (lf 1646665) (lf 1085497268139327664) (lf 14362722350))) (node (node (node (lf 9887797121271134789642) (lf 128657491050586) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 102815948431499) (lf 8855378520966094717072) (lf 3408175)) (node (lf 7748434236364146507923) (lf 11363716799950764785684) (lf 120960977551514) (lf 3449251)) (node (lf 102815008776331) (lf 139100906021037) (lf 8855486620552901755048) (lf 10940039198)) (node (lf 106113677910169) (lf 15638012041) (lf 1135043461982748852) (lf 15033876576)))) (node (node (node (node (lf 1543626759) (lf 138550948364346) (lf 1543626759) (lf 1543626759)) (lf 1466531) (lf 6241787981) (lf 139104597278908)) (node (node (lf 25840603750407) (lf 16108011632) (lf 25840603750407) (lf 25840603750407)) (lf 8707709976289488486540) (lf 14564368533) (lf 3342661)) (node (lf 118207768879239) (lf 16711606441) (lf 121510733389981) (lf 119856431841296)) (node (lf 8117414157133615939724) (lf 12953460897) (lf 139104127639757) (lf 1491107))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 14027448523) (lf 3326221)) (node (lf 7600842263877932630150) (lf 62125695688745) (lf 1549287205720621080) (lf 3539291)) (node (lf 84122774184073) (lf 1414162721943142426) (lf 1585320401054597152) (lf 10201096216)) (node (lf 87971601760398) (lf 125358554317000) (lf 1925295) (lf 15704342563))) (node (node (node (lf 5033287691) (lf 14631485530) (lf 5033287691) (lf 5033287691)) (lf 1450153) (lf 123709085573321) (lf 3522847)) (node (lf 3422773267) (lf 7084346957107568115856) (lf 1794139) (lf 3244397)) (node (lf 85232590957988797898440714) (lf 68723570860061) (lf 2007269) (lf 105563585773596)) (node (lf 35736342732817) (lf 7047094345) (lf 7852417075) (lf 15369355310))) (node (node (node (lf 95118293049483) (lf 15033213024) (lf 95118293049483) (lf 95118293049483)) (lf 129205167022219) (lf 120410953392339) (lf 3473717)) (node (lf 99516339626131) (lf 1548469) (lf 53332555817037) (lf 3391869)) (node (lf 120409073868939) (lf 106115557073053) (lf 59930565173323) (lf 105563719991326)) (node (lf 123708011454623) (lf 58829979639883) (lf 16712114409) (lf 15704965226))))) (node (node (node (node (node (lf 548871) (lf 12482797626) (lf 548871) (lf 548871)) (lf 123708011454621) (lf 120410416455883) (lf 68726792364093)) (node (node (lf 112711552966797) (lf 16644833376) (lf 112711552966797) (lf 112711552966797)) (lf 7315234829) (lf 119860996235410) (lf 3326269)) (node (lf 1237015) (lf 12282388647) (lf 68725987057741) (lf 83572547584016)) (node (lf 51129237069837) (lf 7084401006900703232156) (lf 1630361895557480490) (lf 123155906297886))) (node (node (node (lf 9597689991) (lf 123158187999296) (lf 9597689991) (lf 9597689991)) (lf 10773348927599370633250) (lf 14832771277) (lf 3187075)) (node (node (lf 113809185431691) (lf 138554169589866) (lf 113809185431691) (lf 113809185431691)) (lf 1360113478899384334) (lf 119311441649815) (lf 3342667)) (node (lf 100615985488007) (lf 16711688361) (lf 123709890863261) (lf 131951059927056)) (node (lf 10551681742394114621454) (lf 811075) (lf 139104127393965) (lf 13825064995))) (node (node (node (lf 84122371432583) (lf 16912449603) (lf 84122371432583) (lf 84122371432583)) (lf 100617059360903) (lf 62127843434573) (lf 3424531)) (node (lf 114908697059465) (lf 62126769446953) (lf 136904298930391) (lf 3473761)) (node (lf 14563942553) (lf 846779546229620890) (lf 123709555343520) (lf 15369175064)) (node (lf 35736342749213) (lf 118210990497927) (lf 1974385) (lf 2031779))) (node (node (node (lf 13624254603) (lf 15705227370) (lf 13624254603) (lf 13624254603)) (lf 1400875) (lf 123709085556881) (lf 3162407)) (node (lf 14161191059) (lf 3959840787) (lf 1558296054712582170) (lf 3482023)) (node (lf 102814874558611) (lf 106115557187765) (lf 1908841) (lf 123155772080156)) (node (lf 53330676293657) (lf 15638012103) (lf 2007157) (lf 138550143057966)))) (node (node (node (node (lf 1335431) (lf 123157785346106) (lf 1335431) (lf 1335431)) (lf 8265006124671624773784) (lf 129207314768011) (lf 1711436585126035516)) (node (node (lf 43431850270727) (lf 15705350250) (lf 43431850270727) (lf 43431850270727)) (lf 15906218155) (lf 7852499029) (lf 3473729)) (node (lf 87421443301523) (lf 12953510069) (lf 123709890978005) (lf 95667175669776)) (node (lf 86322065875085) (lf 1581121) (lf 68727060930667) (lf 128653464518686))) (node (node (node (lf 10134610055) (lf 128655746220096) (lf 10134610055) (lf 10134610055)) (lf 1417385) (lf 14832738445) (lf 3326211)) (node (lf 96217938927759) (lf 96218744414351) (lf 118761685926038) (lf 3490127)) (node (lf 6715326495144419672198) (lf 1116992775226982552) (lf 9298167940976811344076) (lf 86871619387416)) (node (lf 1288046537603203086) (lf 11953940565911115726914) (lf 9298240007367613317292) (lf 14630469667))) (node (node (node (lf 110511187435657) (lf 13825253454) (lf 110511187435657) (lf 110511187435657)) (lf 8486285992611741450374) (lf 53331750412305) (lf 3293467)) (node (lf 7674566190327676371080) (lf 97318524493969) (lf 136903762043033) (lf 3178857)) (node (lf 50029859676187) (lf 102816283967642) (lf 827491) (lf 16644243480)) (node (lf 53328528793625) (lf 1035941177416278150) (lf 1657386792259289136) (lf 105564793733166))) (node (node (node (lf 11476885643) (lf 123159932829786) (lf 11476885643) (lf 11476885643)) (lf 90067113590792198824411146) (lf 132505178546321) (lf 3309867)) (node (lf 12013756563) (lf 819754100241744018) (lf 120960977617098) (lf 3539315)) (node (lf 120409073885339) (lf 103916399665309) (lf 136904835915945) (lf 131951865233436)) (node (lf 106113677910173) (lf 14027399305) (lf 139104933028053) (lf 13825917006)))) (node (node (node (node (lf 89070240874630) (lf 128655343566906) (lf 89070240874630) (lf 89070240874630)) (lf 811043) (lf 1679437) (lf 139104127525053)) (node (node (lf 25840603750411) (lf 2031845) (lf 25840603750411) (lf 25840603750411)) (lf 12684992653) (lf 14295916693) (lf 3178821)) (node (lf 100615985504407) (lf 12953510041) (lf 139103053766869) (lf 9664225296)) (node (lf 6936696433977169445004) (lf 1441187618913386528) (lf 110016824868412175078228012) (lf 11677319203))) (node (node (node (lf 13355901063) (lf 13825065027) (lf 13355901063) (lf 13355901063)) (lf 1876141) (lf 1504246261309063182) (lf 3547567)) (node (lf 96217938911367) (lf 35737416622125) (lf 1777753) (lf 3391835)) (node (lf 48929945346069) (lf 1414163272303001642) (lf 1585320401323098192) (lf 12215058456)) (node (lf 720663361889681550) (lf 1745101) (lf 1974447) (lf 1335397))) (node (node (node (lf 1138699) (lf 131955220676686) (lf 1138699) (lf 1138699)) (lf 7046832169) (lf 62128917192721) (lf 3440927)) (node (lf 7674638256168252833928) (lf 132503030833297) (lf 123709622395033) (lf 3391851)) (node (lf 32437673615371) (lf 68723839311931) (lf 1876195) (lf 95667980976156)) (node (lf 18143888220177) (lf 5973286983) (lf 958563) (lf 119858445107246))) (node (node (node (lf 86321394720907) (lf 131956025983066) (lf 86321394720907) (lf 86321394720907)) (lf 129205167038635) (lf 1728595) (lf 3457327)) (node (lf 29138736029715) (lf 1482931) (lf 120410617757850) (lf 3187075)) (node (lf 120407194820747) (lf 139100906021021) (lf 9150634525732254580904) (lf 95668115193886)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 1117027413064843444) (lf 1491045)))) (node (node (node (node (lf 4764852231) (lf 12885450816) (lf 4764852231) (lf 4764852231)) (lf 1859747) (lf 7315628109) (lf 139104060407996)) (node (node (lf 43432789794823) (lf 2031846) (lf 43432789794823) (lf 43432789794823)) (lf 1433647) (lf 16443482325) (lf 3162439)) (node (lf 118209782161559) (lf 16711606425) (lf 139103053766813) (lf 123154966773776)) (node (lf 8117414155484147122316) (lf 106115489988768) (lf 139104127639725) (lf 12483584058))) (node (node (node (lf 13745036271623) (lf 1884227) (lf 13745036271623) (lf 13745036271623)) (lf 1324080283297005574) (lf 14027448519) (lf 3375377)) (node (lf 1187857) (lf 35737416622097) (lf 123709622509781) (lf 3244381)) (node (lf 10268893333) (lf 103916399648939) (lf 123709890961617) (lf 113259898847256)) (node (lf 87421510402190) (lf 1630279) (lf 1892559) (lf 15704809578))) (node (node (node (lf 2885902347) (lf 15034138720) (lf 2885902347) (lf 2885902347)) (lf 11879653513) (lf 114912858284177) (lf 3178789)) (node (lf 82814444134824463330082835) (lf 8855301943827497320616) (lf 51133398212635) (lf 3309933)) (node (lf 87421711769747) (lf 68723839311925) (lf 15638257863) (lf 10469531676)) (node (lf 53328528777233) (lf 7047159881) (lf 811091) (lf 15436464174))) (node (node (node (lf 112710479093899) (lf 15369764960) (lf 112710479093899) (lf 112710479093899)) (lf 6862972516324592599178) (lf 118211795902611) (lf 3359035)) (node (lf 99516339658901) (lf 1482901) (lf 68725987057755) (lf 3416479)) (node (lf 8043492070650799079562) (lf 139101174472877) (lf 59930564976683) (lf 10603749406)) (node (lf 88521223381137) (lf 50033081278475) (lf 16712114393) (lf 16107618416))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113262180548666) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863905425) (lf 129207314784459) (lf 1711436585663037532)) (node (node (lf 918820095555379338) (lf 138553498501216) (lf 918820095555379338) (lf 918820095555379338)) (lf 11879686315) (lf 119861130453138) (lf 3350935)) (node (lf 17044108140563) (lf 12282388631) (lf 68725987057693) (lf 85771570872336)) (node (lf 51131384569869) (lf 9298023808194401697964) (lf 130307900137643) (lf 10604027934))) (node (node (node (lf 10134560903) (lf 12885729344) (lf 10134560903) (lf 10134560903)) (lf 1384611) (lf 15906513101) (lf 3195139)) (node (node (lf 87420906365063) (lf 16644964464) (lf 87420906365063) (lf 87420906365063)) (lf 1360112928808026126) (lf 118211661586583) (lf 3359055)) (node (lf 118208171532423) (lf 16711688345) (lf 139103322218653) (lf 16644177936)) (node (lf 1288047087694594070) (lf 598083) (lf 9298240007368016167116) (lf 13825761358))) (node (node (node (lf 110510650499207) (lf 14362984526) (lf 110510650499207) (lf 110510650499207)) (lf 127005875364007) (lf 53331750412361) (lf 3211543)) (node (lf 114910844559501) (lf 62126769446929) (lf 123709622509721) (lf 3490145)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 1013430876934635680) (lf 15436283928)) (node (lf 53328528793629) (lf 127008023109831) (lf 1657386792527921232) (lf 16912769148))) (node (node (node (lf 10403045515) (lf 16107880560) (lf 10403045515) (lf 10403045515)) (lf 58827026571307) (lf 132505178579089) (lf 3309863)) (node (lf 10403111059) (lf 102816619602099) (lf 1558295504352788506) (lf 3506545)) (node (lf 120407060603027) (lf 106115557187757) (lf 1621353596925313064) (lf 15369207836)) (node (lf 53330676293649) (lf 13490512009) (lf 8389566549) (lf 12483739706)))) (node (node (node (node (lf 1204363) (lf 12483076154) (lf 1204363) (lf 1204363)) (lf 8265006124671490523280) (lf 981897982156300426) (lf 139104664527069)) (node (node (lf 25840603766799) (lf 16107044965) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 14564368595) (lf 3506497)) (node (lf 100615582834835) (lf 12282405017) (lf 123709890977997) (lf 12214992912)) (node (lf 121506572230805) (lf 35738221944865) (lf 62129722712141) (lf 131951999451166))) (node (node (node (lf 11208351879) (lf 131954281152576) (lf 11208351879) (lf 11208351879)) (lf 1482921) (lf 15906480269) (lf 3350935)) (node (lf 113810124972175) (lf 11745419407) (lf 972895731106496662) (lf 3539279)) (node (lf 7895918115861830975622) (lf 1116998272785121432) (lf 8265136760400524181660) (lf 10200834072)) (node (lf 88521357615255) (lf 1679561) (lf 1974507) (lf 14631067738))) (node (node (node (lf 756688309946753158) (lf 15369617486) (lf 756688309946753158) (lf 756688309946753158)) (lf 1384489) (lf 62127843434513) (lf 3391773)) (node (lf 7674638247921714299016) (lf 106114751783057) (lf 136904298930389) (lf 3211625)) (node (lf 50031738724379) (lf 1548349) (lf 860261) (lf 138548666662936)) (node (lf 35736342749201) (lf 1035945575462789254) (lf 16175145169) (lf 11677491246))) (node (node (node (lf 13624369291) (lf 14630559834) (lf 13624369291) (lf 13624369291)) (lf 90068884532266470469812234) (lf 132506252353681) (lf 3326251)) (node (lf 14161240211) (lf 837768498751226002) (lf 990912328639266970) (lf 3228021)) (node (lf 102815008776339) (lf 139100906021045) (lf 136905372803273) (lf 16644276252)) (node (lf 123705863954589) (lf 15638143177) (lf 139104933028021) (lf 1753270)))) (node (node (node (node (lf 1105927) (lf 131953878499386) (lf 1105927) (lf 1105927)) (lf 1368227) (lf 6241755211) (lf 139104597410012)) (node (node (lf 43432789794827) (lf 16913309820) (lf 43432789794827) (lf 43432789794827)) (lf 15906349229) (lf 14832836821) (lf 3195205)) (node (lf 118208171548823) (lf 16711688375) (lf 121510733455517) (lf 113259361976336)) (node (lf 8117288054694580748428) (lf 175926222913568) (lf 110016824881924623227781164) (lf 11678277678))) (node (node (node (lf 13356032135) (lf 1753155) (lf 13356032135) (lf 13356032135)) (lf 1876149) (lf 1504246261309030414) (lf 3383707)) (node (lf 113810124955783) (lf 62125695688749) (lf 53332287332377) (lf 3473755)) (node (lf 48929945346057) (lf 1414163272303001626) (lf 1585320401323098144) (lf 102264782405656)) (node (lf 87971601793174) (lf 1876173) (lf 1925351) (lf 1884195))) (node (node (node (lf 1812062219) (lf 16644685902) (lf 1812062219) (lf 1812062219)) (lf 1384615) (lf 123709085573325) (lf 3473695)) (node (lf 1812127763) (lf 106114751733905) (lf 136904298930329) (lf 3506539)) (node (lf 50029859659787) (lf 33539064504349) (lf 1908965) (lf 12215091228)) (node (lf 35736342732825) (lf 7047028807) (lf 958547) (lf 123156980039726))) (node (node (node (lf 95117487743115) (lf 16644784218) (lf 95117487743115) (lf 95117487743115)) (lf 102816082649227) (lf 6107603027) (lf 3506479)) (node (lf 86321931657363) (lf 12685058227) (lf 1810525) (lf 3219847)) (node (lf 120409073901723) (lf 106115557138589) (lf 9150666052578913616040) (lf 12215107614)) (node (lf 106113677910161) (lf 1663051) (lf 1135041811574325428) (lf 1876150)))) (node (node (node (node (lf 2617434119) (lf 113262583201856) (lf 2617434119) (lf 2617434119)) (lf 368675) (lf 14027432139) (lf 1139544861982818492)) (node (node (lf 43433863536647) (lf 16913318012) (lf 43433863536647) (lf 43433863536647)) (lf 26941189349391) (lf 14832803989) (lf 3211591)) (node (lf 100615985488019) (lf 12953493657) (lf 139103322218709) (lf 15369109520)) (node (lf 8117414157133615890572) (lf 581699) (lf 130307900154029) (lf 12885426211))) (node (node (node (lf 22541666230281) (lf 15704342595) (lf 22541666230281) (lf 22541666230281)) (lf 100617059377319) (lf 936862535504150670) (lf 3457297)) (node (lf 82209907429036952849072140) (lf 62126769446959) (lf 136903762043093) (lf 3318163)) (node (lf 119307280507029) (lf 103916399648923) (lf 123709823844560) (lf 14362542104)) (node (lf 1318945) (lf 1468213065706651654) (lf 1892527) (lf 16107044899))) (node (node (node (lf 5033385995) (lf 1753189) (lf 5033385995) (lf 5033385995)) (lf 1384585) (lf 132506252353743) (lf 3227941)) (node (lf 10134659219) (lf 8855234388183685070992) (lf 50033349713947) (lf 3375473)) (node (lf 87421711769739) (lf 68723839311917) (lf 15638257831) (lf 113260167282716)) (node (lf 53330676293661) (lf 5973286921) (lf 811059) (lf 128654538260526))) (node (node (node (lf 95118293082253) (lf 15436873824) (lf 95118293082253) (lf 95118293082253)) (lf 8633859947400709554314) (lf 120410953375891) (lf 3391803)) (node (lf 117108525703317) (lf 2007221) (lf 53332555816989) (lf 3473789)) (node (lf 8043618171440365453450) (lf 139101174472861) (lf 1630362445917470794) (lf 113260301500446)) (node (lf 123705863938201) (lf 58829174300683) (lf 16712016089) (lf 2031798))))) (node (node (node (node (node (lf 1138823) (lf 14362820666) (lf 1138823) (lf 1138823)) (lf 123708011454609) (lf 120410282221707) (lf 1711436585663037500)) (node (node (lf 918828891648401546) (lf 1884261) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992683) (lf 1744981) (lf 3375425)) (node (lf 17044108140551) (lf 12282290327) (lf 105180088500219139439820828) (lf 86871082516496)) (node (lf 85837127663781805736280076) (lf 9298010295745849426076) (lf 1062978719843958954) (lf 15369224222))) (node (node (node (lf 11208302727) (lf 15369502784) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 14027432077) (lf 3227907)) (node (node (lf 96216999387271) (lf 138554572243056) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 118761685926086) (lf 3408207)) (node (lf 118209782210711) (lf 864791196094234776) (lf 139103053717661) (lf 138548129792016)) (node (lf 1288047087694594062) (lf 630851) (lf 8855504637150434525356) (lf 1753123))) (node (node (node (lf 110511187370119) (lf 119860592590926) (lf 110511187370119) (lf 110511187370119)) (lf 127005875298439) (lf 62127843434569) (lf 3522841)) (node (lf 114910844690577) (lf 106114751783085) (lf 136903762043081) (lf 3514795)) (node (lf 1269787) (lf 103366643826842) (lf 126459139874978) (lf 128653061865496)) (node (lf 18144022437905) (lf 118211393151111) (lf 1657386792527921200) (lf 12215238702))) (node (node (node (lf 11476787339) (lf 2031830) (lf 11476787339) (lf 11476787339)) (lf 58827831894059) (lf 132506252353737) (lf 3326247)) (node (lf 12013723795) (lf 102816485367955) (lf 121510733439131) (lf 3539313)) (node (lf 102814874558603) (lf 106115557187741) (lf 136905372803303) (lf 15436316700)) (node (lf 88521357631641) (lf 14564335817) (lf 8389566517) (lf 12886392896)))) (node (node (node (node (lf 1335435) (lf 15369453626) (lf 1335435) (lf 1335435)) (lf 319523) (lf 1053955576194228362) (lf 139104664527037)) (node (node (lf 43432789811215) (lf 16108003440) (lf 43432789811215) (lf 43432789811215)) (lf 11879686285) (lf 14832804051) (lf 3522881)) (node (lf 118207768879251) (lf 16711606453) (lf 139103322218715) (lf 102264245534736)) (node (lf 121508719763613) (lf 175926223011888) (lf 62129722712109) (lf 16644292638))) (node (node (node (lf 13355835527) (lf 16644571200) (lf 13355835527) (lf 13355835527)) (lf 1876137) (lf 1695823) (lf 3482023)) (node (lf 96217938911371) (lf 792729753094504590) (lf 118761685827734) (lf 3211609)) (node (lf 7896026202252887867526) (lf 1531963) (lf 9298154428528259072156) (lf 10939990040)) (node (lf 88521357615247) (lf 1745097) (lf 1974503) (lf 15033172003))) (node (node (node (lf 900812294115631238) (lf 15436726350) (lf 900812294115631238) (lf 900812294115631238)) (lf 2751782921) (lf 62128917192781) (lf 3359007)) (node (lf 7674638256168252850316) (lf 106114751766673) (lf 123709622493337) (lf 3342697)) (node (lf 32437673615379) (lf 35738222026805) (lf 893029) (lf 86871887822876)) (node (lf 53328528793617) (lf 1035945575865442438) (lf 132507057856721) (lf 113261375242286))) (node (node (node (lf 13624500363) (lf 15436824666) (lf 13624500363) (lf 13624500363)) (lf 102816082665643) (lf 8855446076609906966728) (lf 3359023)) (node (lf 14161436819) (lf 1482805) (lf 120960977617050) (lf 3252619)) (node (lf 120407194820755) (lf 103916399599773) (lf 136904835670185) (lf 138548935098396)) (node (lf 88521357598865) (lf 14564270217) (lf 139104664330421) (lf 14631223386)))) (node (node (node (node (lf 2617319431) (lf 16644522042) (lf 2617319431) (lf 2617319431)) (lf 1400995) (lf 7315497035) (lf 139104597409980)) (node (node (lf 43433863536651) (lf 15705358442) (lf 43433863536651) (lf 43433863536651)) (lf 15906218125) (lf 16443449557) (lf 3227973)) (node (lf 100615582834823) (lf 12282306713) (lf 139103053766861) (lf 14362476560)) (node (lf 8117414157133615939732) (lf 12953559201) (lf 139104396091627) (lf 1490979))) (node (node (node (lf 7305658333200028598407) (lf 14630469699) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1026919682631073954) (lf 1504245711217672206) (lf 3211529)) (node (lf 113811198828687) (lf 35737416622121) (lf 53332287234073) (lf 3490139)) (node (lf 10330573015638421454856) (lf 1414163272302936090) (lf 1585320401323032608) (lf 105563317338136)) (node (lf 87971601793166) (lf 1876181) (lf 1925327) (lf 1884323))) (node (node (node (lf 2885804043) (lf 138552290541646) (lf 2885804043) (lf 2885804043)) (lf 11342766217) (lf 114912858316945) (lf 3490079)) (node (lf 5570224147) (lf 132504104607889) (lf 9150593986187708924056) (lf 3539307)) (node (lf 50031738740763) (lf 68723570860085) (lf 1941733) (lf 102265050841116)) (node (lf 53328528777241) (lf 4899528713) (lf 958515) (lf 11677769774))) (node (node (node (lf 112709673787531) (lf 138553095848026) (lf 112709673787531) (lf 112709673787531)) (lf 129205167055019) (lf 6107586579) (lf 3522863)) (node (lf 117108257235091) (lf 16443154611) (lf 53332555817045) (lf 3375485)) (node (lf 120409073868947) (lf 139101174472885) (lf 1925227) (lf 102265185058846)) (node (lf 123705863954577) (lf 50033081294923) (lf 136905641238745) (lf 1884342)))) (node (node (node (node (lf 4764917767) (lf 14362869824) (lf 4764917767) (lf 4764917767)) (lf 434211) (lf 14832738507) (lf 1139544861982818492)) (node (node (lf 43433863667727) (lf 131957099724906) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899417126) (lf 119311441748167) (lf 3342663)) (node (lf 118208171532435) (lf 16711688373) (lf 123709890928797) (lf 15436218384)) (node (lf 1302559) (lf 614467) (lf 139104396091597) (lf 12886237248))) (node (node (node (lf 40133852274697) (lf 16107044931) (lf 40133852274697) (lf 40133852274697)) (lf 127005875314855) (lf 1712209) (lf 3490065)) (node (lf 82209907429036952849072136) (lf 62125695688721) (lf 119311441764505) (lf 3375457)) (node (lf 14563877015) (lf 103916399583387) (lf 123709823844512) (lf 119856968712216)) (node (lf 18144022470681) (lf 118211393167559) (lf 1695919) (lf 16107462768))) (node (node (node (lf 9597722763) (lf 1876182) (lf 9597722763) (lf 9597722763)) (lf 1908905) (lf 123709085573265) (lf 3309861)) (node (lf 10403094675) (lf 1466419) (lf 1558296054712647754) (lf 3408241)) (node (lf 102815008792731) (lf 68723839311901) (lf 15503777959) (lf 14362574876)) (node (lf 35736342700049) (lf 14027399367) (lf 679987) (lf 131953073193006))) (node (node (node (lf 112710479126669) (lf 128657893703776) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 119861130461395) (lf 3506491)) (node (lf 954862087250813074) (lf 12685058197) (lf 68725718605853) (lf 3539325)) (node (lf 1286173) (lf 139100905971869) (lf 1630362445917470762) (lf 14362591262)) (node (lf 106113677893777) (lf 99739700883462732043010058) (lf 136905574121688) (lf 16912924796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ae15f82c50f95 0x22ac38582bd0e21 0x22b622484309157 0xa82457c3e70771) (w 0x1c0432748b1811a 0x1a1a45ac6871167 0x22d41c948b78e02 0x22ee0ab81a49173)) (q (w 0xe5445ec6330d1d 0xe54318868c917f 0x55c40548c18cae 0x23161f384d69187) (w 0x19ba463c4c90771 0x74429c48c98e02 0x21bc0ab88109197 0x233e45986be919b))) (q (q (w 0x1c0433d48d18352 0x2264229871e8cf7 0x19be45b866e91a7 0x1b7246ac41d115d) (w 0x116c1dc48d78e02 0x18cc32c48d988ae 0x1a5c37786d88cb3 0x18fa2c9c3ab0b26)) (q (w 0x236e372863f8d8e 0xe5246ec8c90db9 0x13f43b548df857a 0x1b8c32a48e190e6) (w 0xd443b548e38ce6 0x239e08c84ae91cb 0xa82474c157034d 0x73438d48eb84ce)))) (q (q (q (w 0x7dc0dc48ed83a2 0x23c609381ba91df 0x12ba479c02700a1 0x12ba47ac3df07ce) (w 0x238c0d348f78abe 0xa1c145861691f3 0x23f633d868691f7 0x20c247fc1f90371)) (q (w 0x240641088230a1e 0x240e31786730545 0x14fc2a0848d11a9 0x1a5a46ac4f109de) (w 0x141c1d586bb0dde 0xe4c45a81a88a0f 0x20c41b38818920b 0x241e269854286cf))) (q (q (w 0xd9c1be83731001 0x1be437d86c086cf 0x242e08a81b49213 0x1f42486c1150371) (w 0x4a487c7731216 0x13240a249118f52 0x1b1c3624913822a 0x14dc48bc68d122b)) (q (w 0x1aa248dc3931233 0x119c2a146a98dc6 0x1aae36386aa923b 0x233c29b491f8cea) (w 0x1be437d86889243 0x18c436285369247 0x18c43468392924b 0x5a400949278d8a))))) (q (q (q (q (w 0x1c04358492982ca 0x19fa496c6bf1257 0x1bec33e492f8c62 0x1ada498c6510cfb) (w 0x24a4404492f925e 0x1eb400949298f36 0x5ac0b181670f5b 0x24ac37b49299252)) (q (w 0x24d63e280129267 0x4a3cfc79f0025 0x1e6c00947b18f62 0x24de22c83b88f37) (w 0x14fc2a185210a3a 0x24de28689369273 0xee429084550a81 0x24e649c84d3099e))) (q (q (w 0x24ee290851d0771 0xdec30d82910735 0x145c20184f0927b 0x231e25f88c6927f) (w 0x1a2a339c62f0ce5 0x11541dc49039206 0x155c2ac86149283 0x251626a88669287)) (q (w 0x1b9a327c8d70c9d 0x1a3e34785cb0c66 0x19da3ccc7990025 0xb1c1cd46778c66) (w 0x91418442c786f6 0x252628b83b8928f 0x195a37cc6fb0df1 0x132c3fe46318c62)))) (q (q (q (w 0x252e05881b68caf 0x1ea642f87a9046d 0x185a4a6c6930755 0x8da4a7c5570ab2) (w 0x25123e2c8950f8a 0x18b43304945898a 0x42c0da462d8446 0x1e7c4a8c16d0cc3)) (q (w 0xda41a449539002 0xa8c46486be92ab 0x25660ba81ba92af 0x1e7a4adc47d0955) (w 0x864184495d8162 0x5b43d6495f842a 0x6ea4b0c17502e2 0x25960b88963815e))) (q (q (w 0x10d24aec95d1039 0x259e35f86350d4a 0x1d2a4b4c0b70375 0x240c1c9496b862a) (w 0x25be0b781b492db 0x1c043524971823a 0x1aca4bac6bf12e7 0x1aa432a49778df6)) (q (w 0x13aa4bdc43512f3 0xd443b3497d8812 0xd7c3f1497f9022 0x23040d449818ea6) (w 0x26163ca80129307 0x4024afc95f0025 0x261e06f849d031a 0x12aa3d2c7a50025)))))) (q (q (q (q (q (w 0x12fe25f898988f6 0x1d9a125c2150495 0x262e40887890292 0x26361b182e50689) (w 0x21aa4c7c62f0dc1 0x26463b1888509fe 0x264e2ab84250b55 0xcda368c7010da1)) (q (w 0xe52380c35904ce 0x240c1ca49958576 0x26660f381b4932f 0x8c4194499b822a) (w 0x107c207499d8456 0x2dc4cfc4ef09e6 0xb6612c82d8816f 0xfca4d0c9230721))) (q (q (w 0xbe41c349a384be 0x49408f8012870f 0x16a62ab85a8934b 0x269e17982f9068d) (w 0x26a61c888fd0669 0x196c4d5c6f30c41 0x9a44d6c223000a 0x1bec374426584ca)) (q (w 0xa8433783928dd3 0x188c3108004935f 0x188e37c86de8c43 0xcda36fc16f0f61) (w 0x99c3f048fd91fa 0x18cc34049b1902e 0x86c2a985468c67 0x1a0633d86f68a8f)))) (q (q (q (w 0x1a924d9c0b50371 0x18bc34546a591ae 0x165c30a462f8dc2 0x1b8628989488b2f) (w 0x125c2f948d789d6 0x26d60bb84ee9293 0x16024dbc2f70be5 0x1bec36949b984ce)) (q (w 0x26ee2c4861a8da7 0x237415049bd869a 0x26fe24d861a91bb 0xffc34986f30d41) (w 0x7e40da43ff8756 0x24de28589368d43 0x27063ef82bb0e45 0x27024e1c29b057a))) (q (q (w 0x162c30549c19156 0x271e1f083ca938b 0x12ba4e4c4b10956 0x17224e5c4c1077e) (w 0x14341dc49cd8b16 0xc401a84b0939f 0x274e24a83b893a3 0x257640e80b512b9)) (q (w 0xee24eac16f0375 0x13041dc49d7892e 0xa341c149d98976 0x27761e384b093b7) (w 0x5f24efc1ed0a81 0x13441dc49e181da 0x279616f830893c7 0x20024f3c22b0659))))) (q (q (q (q (w 0x16d42a349e984ce 0x17d24f6c58713d7 0x273a4f7c5ff05fa 0x178c2ff49f18a16) (w 0x123c24149f38ac6 0x17fc12f857093eb 0x116622c894093ef 0xc244a0c2550495)) (q (w 0x4740da80eb13f3 0x1cbe397801293f7 0x182a4fec2f90735 0x1a4a31ac6350dee) (w 0x1a4e1d580051356 0x26ae255848f0a7d 0x120a112c2250025 0x96419549ff81da))) (q (q (w 0x119c1dc432b8736 0x17fc2ac89ee9403 0x281605081b69407 0x281e2a184230a7d) (w 0x28260db80e511fd 0x2182505c3650691 0x283e4318a0d8b6a 0x28462a083e70a7d)) (q (w 0x1852509c34d0c35 0x5343af4a15892e 0x7dc0db4a1790b2 0x249c29a4a198142) (w 0x286e2298538924f 0x13c2372c6c70dc9 0x239a50ec517080a 0x7cc4a848e7918e)))) (q (q (q (w 0x28862878618943f 0x15be2b784c70bfd 0x288e25883e10955 0x2896279841f09dd) (w 0x1502513c6fb0ca1 0x1a4a514c20708c6 0x12aa515c3f707f6 0xa5430a4a2d8986)) (q (w 0x13ac036840e945f 0xd7c1c84a3189de 0x14fc10084709467 0x28d61d983af0a7a) (w 0x14ca31ac6350d61 0x28de224843312ea 0x14251cc58b0af9 0x1aca1f2c02907ca))) (q (q (w 0x133c1dc46b3944e 0x13344f14a2789a6 0x28062308a0093c7 0x28ee1fc814b09c5) (w 0x28f617b83010689 0x28fe0d388cf0a71 0x692520c08f0896 0x7043944a438292)) (q (w 0x8c0284a458e06 0x12c2523c0d3019e 0x13ec2714a49878a 0x138449685349497) (w 0x293e0f781b8949b 0x10c2362c6e50d89 0xd22372c53912ea 0x11242e24a51869a))))))) (q (q (q (q (q (q (w 0x29560e5873094a7 0x182a34cc6990755 0x10fc29b4a579246 0x173e2e785fe94b3) (w 0x12aa467c8cf0349 0xcd252dc4a70066 0x1b142994a5d86b2 0x1a942e24a5f8b8a)) (q (w 0x129a530c449115a 0x1722531ca5b0796 0x130c4fb4a658892 0x29a6261853c94cf) (w 0x14f2535c92d0a6d 0xeaa536c429084a 0x159c2ff46978d2e 0x29c624885fe94df))) (q (q (w 0x1dca539c3150f95 0x26940878a5594aa 0xce23cac7950026 0x26043e549a582ae) (w 0x150c2918a7583f2 0x7b453a4a778a7a 0x29d653b84230a7e 0x281a53bc15709c5)) (q (w 0x25d429b4a7983f2 0x259c29c4a7b8866 0x1ade36386b694fb 0x1ac2363c17909e5) (w 0xf1425346b1916e 0x29fe3408608916f 0x2a063e582070e15 0x10d2541c08f034d)))) (q (q (q (w 0x25ec0d34a858776 0x95c479497b811e 0xbb610c82ec91e7 0x17ca124c2150491) (w 0x15642fa45f38ab2 0x152610d85488beb 0x9ea175c21905d5 0x85c13e427b842e)) (q (w 0x17c62ac85f084fb 0x15c22d3c5570b4d 0x15542ba45718aaa 0x16ae2ab85aa8aeb) (w 0x15ca2d2c5570b49 0xe2c4e045738aaa 0x25262ac89489383 0xef24dbc559136d))) (q (q (w 0xe7c20043bd873a 0x9b6108826c8803 0x17a22b2c54d0ac9 0x153c2ca45518aa2) (w 0x16462a785908b2b 0x8ea135c21104d5 0x43c25f423b841e 0x17a628f8a34897f)) (q (w 0x28aa132c21104c9 0x18a40024a2b873e 0x18ae31580048c53 0x12312c6250009) (w 0x190c06d40058c4e 0x189e32d822281b7 0x88a321c65d0445 0x19e417842238cbe))))) (q (q (q (q (w 0xeae34a83aa85e3 0x36a326c6fb0c99 0x1b8c31e40db8de2 0x190634886408c7b) (w 0x1a6a323c6910c8d 0x1bcc331465b8de6 0x189637a86248cbb 0x1bb21d5c6f50755)) (q (w 0x1bbc002465f8dde 0x190e3778642800b 0x192a331c6ef0d2d 0x1af4314464b8d7a) (w 0x18e634286388c53 0x19b2333c6850ccd 0x1a14341466d8d0a 0x18ae342862a8cf3))) (q (q (w 0x4a10ac2150025 0x86c00942298452 0x85e10b80128437 0x4a10cc2190025) (w 0x1e840094227844e 0x1a163d980128d07 0x4a348c7710025 0x1efc00946958f6e)) (q (w 0x1a6e3a880128d2f 0x4a35ec7c30025 0x1c2400946e38f76 0x2e00582368027) (w 0x8da007c00f046d 0x154c2a440118022 0x152624889b6846f 0x1a9a2a9c1cf1481)))) (q (q (q (w 0x53452e46ed92ee 0x1bc6013824a8ddf 0x1bce007800b0431 0x9f237ac3510721) (w 0x3a44fc406b80d6 0xa1c13e46fb8012 0x3b4384c34b068e 0x18bc2e44751801a)) (q (w 0x1e8635981a68ee3 0x10dc3d9c979034d 0x1d4c047814b0f6f 0x6f410382030e16) (w 0x1efe14a85a68f77 0x57c1a347c38c32 0xd761ae862c936f 0x5740db805f0329))) (q (q (w 0x29061bc839a946b 0x18be1a9862f0725 0x172252ec4ff1475 0x22ac37e844d131e) (w 0x29d40fb860b0e16 0x1bf6503860114f2 0x182c047835f1501 0x24ac32c86f7034e)) (q (w 0x1dcc0a58a3b0d72 0x281c0de858b0dfa 0x1bde291875309ea 0x260427f86351475) (w 0xe4a31ac6010ea6 0xbfc07f46fd94ae 0x6d40ca819901ba 0x118c100854081bb)))))) (q (q (q (q (q (w 0x19c13e4a578a46 0x1dc63b8839294eb 0x1c2c455835f089a 0x6f40fc81f70f96) (w 0x1dcc31a87ca9503 0x4400589848c6b 0x1ecc2194a87801e 0x2a26047844d0f67)) (q (w 0xda430d4a8b838e 0x2a042dd87ce951b 0x12c2540c1ed0ea6 0x11dc5154a8f8792) (w 0x2a4649984e09457 0x17fc3e8855b094d 0x126c24784950fb6 0x2a4e3f087d90772))) (q (q (w 0xd640a68a910c11 0x2a5609387729523 0x138254bc6a9086d 0x2a6630486ef0bb2) (w 0x69454dc8b50721 0x17143528430953b 0x7dc1038634953f 0x2a861b986188c6b)) (q (w 0x1712551c103095d 0x6e2552c6150b12 0x3944c24aa7814a 0x2612554c4ab14b6) (w 0x13ac27780e500da 0x2aae23c84ab14b6 0x2a42556c1f31219 0x5bc4c24a9189fe)))) (q (q (q (w 0x2a4c29f4aaf82e6 0x1f641dc87e1099a 0x29c62e68a709563 0x1bba559c5b50fb5) (w 0x13fc2ef85d514fe 0x17a42c5863494ff 0x14f43e787df08e2 0x1f641dc84cd1526)) (q (w 0x16bc3ed46358fc2 0x18d65588635156b 0x185430c85cf0f7d 0x14f431a87e30bd6) (w 0xee43f084cd1526 0x1f4c55987dd0fb2 0x18d62dd87da8b9f 0x1f0c30a45cf8b9e))) (q (q (w 0x13c23e1c5eb0f7f 0x2ade1fa8ab1828e 0x1f842668aab0fa1 0x1f641dc8a930b9e) (w 0x2a4e1fa84ea8b9f 0x2a6255cc4730955 0x1b9a54cc4ff029a 0x1a3c1ca4abb917e)) (q (w 0x52c27f84e08d1f 0xb7618882dc957b 0x17ca37dc0ef0df5 0xbc2584abf8602) (w 0x185455f861a9583 0x15f413f8594957f 0x2a1e3ec8a869587 0xef2493c1dd124d))))) (q (q (q (q (w 0x10cc4568ac58036 0x18ac34f4ac78892 0x2b1c23b80550036 0x137c27188ad0866) (w 0x4542554ac78892 0x149c29483b89593 0x2b3645e86ac9597 0x285655f84951429)) (q (w 0x120a567c58b0c09 0x2b4625784a701d2 0xe6a569c47309c1 0x2b142184ad585ae) (w 0x46c2574ac58866 0x2b66210840e95af 0x142633186bb0a11 0x13c423e81691309))) (q (q (w 0xdd400746bb89d6 0x49408c8a5495b7 0x4a454747958f2a 0x2a3e23e898494ab) (w 0x5e456ec40b09e1 0x2b861fa843295bf 0x2b8e1a5837104f9 0x12ba493c351124d)) (q (w 0xbd41754ae58792 0xd2c574c34915cf 0x2bb649081a495d7 0x2bbe13c81670691) (w 0x2bc627880ed0901 0x1d42579ca010a81 0x12ec29f475181de 0x11842e74af595e6)))) (q (q (q (w 0x2b42230c53d08ce 0x2bde1d7846787be 0x2be61d783c115a1 0x13c257dc3f509e1) (w 0x340768afd881e 0x10ca57fca310902 0x14541dc4b0192f2 0x22f41c84b038a32)) (q (w 0x2b92583c6c9160b 0x29545574b09824a 0x7843854b0b89ce 0x6dc3ca87310142) (w 0x1f443b981b5121e 0xf0c2574795837a 0x10cc35285c8921f 0x182c4c08a72961b))) (q (q (w 0x14dc484860a9303 0x1852484c50506b2 0x2ad43ef4a738b3e 0xbcc1764ab58892) (w 0x2c461238b0f8612 0x12cc29c4b138246 0x1aa457286c3162b 0x2240348433130a)) (q (w 0x13c40dd847d07ea 0x5bc5894b1789de 0x2c5c58cc175155e 0x1f4c3e887c7024e) (w 0x6d255acab50fb6 0x1f443e381271632 0x2ad43ed81bd0ee6 0x2ad63e987730faa)))))))) (q (q (q (q (q (q (q (w 0x112458bc5af0fbd 0x242458187529633 0xff42b2826b07a2 0x28e42bf86cf0cd2) (w 0x179c2e9862d0c86 0x181430582530502 0x1f642c585c50b92 0x1afc36887930fae)) (q (w 0x1b0437c86c3131e 0x1e52129c4f50a6e 0x16bc3ef82531616 0x1dcc58c87d10f8e) (w 0xa063ed87e30fba 0xff61e084c7095d 0x1f843e887c7024e 0x2ad414086e10fb6))) (q (q (w 0x1dcc3ea87d91566 0x22454242818fa6 0xee2321c1bb095e 0x2b92334c4c7097a) (w 0x126c4f747958252 0x125421188ae950b 0xebc2b689ee915f 0x2c2e2b489ee956b)) (q (w 0x7143a985151606 0x2bc427545158fb2 0x101c54784a695e3 0x15a453083b90776) (w 0x1aec4f783f50ac6 0x6a2547c7d91556 0xe4209ac0bf026a 0x2a3c3a94b1b86a6)))) (q (q (q (w 0x1f1c3ca85370a0a 0x1f843f184490fa2 0x72c18d8730951f 0x158c55589ee963b) (w 0x2a3c361898f0b8a 0x11243e887c7163a 0x1f843ec85af0fbe 0x11f40b284ee951f)) (q (w 0x1aee35d8407130a 0x16bc3ef858b151d 0xd4c1c94a8f8fc6 0x127c54986e4963f) (w 0x2602549c4b30776 0x91c35d87530a0a 0x19a42b18a930ac2 0x1be43e887c70b8a))) (q (q (w 0x14e436186c1131e 0x12cc3f087e30fb2 0x132c3e849818892 0x2c863f081cb0e62) (w 0x16bc3ef858b1302 0x1f8c3ee8237151e 0xa043ea87d30fb6 0xc1c12449819566)) (q (w 0x12bc2b0803104aa 0x13bc2038aa88493 0xb8c4d6430789d6 0x15e404d85e105c2) (w 0x163c22488ad086a 0x82c02880c88af3 0x15e41dd84af0236 0xb0c58286ad0dd6))))) (q (q (q (q (w 0xdc43e588ab0f92 0xd34543837b0526 0x185430d85e30bda 0x17142e585890562) (w 0x67c3c987cd0fae 0x15e63ea84490fc2 0x290c081855b095d 0x5e437387c90cb2)) (q (w 0x101c27880650af2 0x11cc23e898500a6 0xee435d8753060e 0x1f642b185690ad6) (w 0x1f5458e87951556 0xdc417645798fc2 0x11f4252861b0612 0x157c1dc83070b46))) (q (q (w 0x92418c8a870782 0x1f7c2bc85ff05fa 0x1f6c3e38aab0b5e 0x1f7414087d90fa2) (w 0x26043f08ab3046e 0x2c8429c43078fa6 0x2a922bcc4490966 0x1f2a35dc5630bee)) (q (w 0x186c1a6837b160a 0x8fc1878a870b46 0x72c54986bb0ac2 0x1f1c33484cb0e62) (w 0x1b24361898f0fa2 0x16bc3ef84490af2 0xc1c3ed87e10fb2 0xa043ea87d31302)))) (q (q (q (w 0x1f7a183cab3046e 0x2c642d7851504a6 0x1f6c3f187dd0fc2 0x72c1298b168a2b) (w 0x2c643e884cb0e62 0x1f6c3f187dd0fc2 0xf0412442538a2a 0x1f6c33485690a2b)) (q (w 0x94c37085170fa2 0x1f645598237060e 0xa043ea87d30fc2 0x166c1b8861a84a7) (w 0x17b41b686188503 0x186c19f8586860f 0xcfe2028a1d0b32 0xd141a480eb05d5))) (q (q (w 0x1aee4f5833e8af3 0x1bae1d783e913dd 0x19645418a810ee5 0x158c0a385c50dce) (w 0x10744f7870b09e2 0x1bac2e783b308c6 0x10fc29f81bd0fb2 0x1f742c587e10a7a)) (q (w 0x11843ef87e31566 0x1f263ed82530fa6 0x14342e78b0b0fb5 0x94c3e987c90a16) (w 0x17023e4c7d90fc2 0x26060d68aaf15ca 0x12bc08d83150411 0x1dcc4bd83bb0f8e)))))) (q (q (q (q (q (w 0x2bc40a381891302 0x1074385861b09e2 0x10bc1d98463084a 0x14f421f853f037a) (w 0x1f2428784610fc2 0x62655982530fa6 0xf7c57f82490fb5 0x6242e783af07d2)) (q (w 0x143c29e8ab3046e 0x1f4c129842f0f92 0x1c2e26187d08313 0x6263f082530312) (w 0x137425383bb1159 0xba4184425388e6 0x17123e4c12109bb 0x1b0c4c7860513e6))) (q (q (w 0x17d23e9c6c10df2 0xe0430d43018602 0x173a4f5c59b1303 0x172a4f9c3af0766) (w 0x8b42fa462f8c5e 0x10fc4924a1d8ae2 0x162c3e98536924b 0x78c2d787df0892)) (q (w 0xc6c18a87310f96 0x1f743f087db0f8e 0x1f543f1818909f6 0xe0454347d39566) (w 0x55c1354a8186fe 0x1e42d3426b8ee6 0x11ec1d989850336 0x129c56887950926)))) (q (q (q (w 0x15f42ed84e5028e 0xeec36e892b0da2 0x13642c48a610b8a 0x1f6c3e887dd07f2) (w 0x1e63ef84490f8e 0x2a0403c85f90c3d 0x158c27a84fd0ea6 0x1e63ed856b0ace)) (q (w 0xf4c4b9892b158d 0x29842e28a5f0dba 0x12aa4c2c44907f2 0x14dc2398b1d152a) (w 0x1aa44bb86c309be 0x94c26f4a618d4e 0x121c568425389c6 0xf4c562869d0756))) (q (q (w 0x94c4bb86c10a66 0x163453088ad0776 0x1f7c2248079130a 0x1f443ed87c70ace) (w 0x1e4c3e687d70ac6 0x2acc3ee83f909b2 0x1f843e987d50312 0x121e2d1861a80f3)) (q (w 0x2a045438af90772 0x1f1c2f585ed0632 0x1d4c2ff87d10fb6 0x13643ec84f509fa) (w 0x1f843e987d50312 0x24ac129407980f2 0x112429b8a610d7e 0x1f2c0f185af0fbe))))) (q (q (q (q (w 0x1f1c18d83150e62 0x2acc3ee83f90fa2 0x1e43f087d50312 0x10fc54f40798fb6) (w 0x1bdc5688a690776 0x159c3ef858b0fa2 0x2c2c4f785cf0ac6 0x1f741fc84d90fb2)) (q (w 0x27cc3f081891566 0x94e3ed87e300f2 0x22ac0fc87bb0ee5 0x10c44b986dd0b96) (w 0x2b4421f84630776 0x24ec3e88a690a7e 0x159c2b487df0b9e 0xfe426c87d90ac6))) (q (q (w 0x27cc0c48ab30fba 0x1bde3f0825300f2 0x22ac3ddc8bf0d59 0x10fc23187df0862) (w 0x281c5348461037a 0x173c49d87cb0776 0x1f1c57c83150492 0x13643ec86f70fa2)) (q (w 0x2acc3ee83f9046e 0x94c3f080790312 0x11d451540798fb6 0x1dcc0d0813684a7) (w 0x25341eb8103024e 0x11d423b86210962 0xeec00d805508e6 0x10c42198a4b09be)))) (q (q (q (w 0x1afc32389731256 0x1f343eb85330d92 0x1f1c3e884fb0f26 0x16d43ee41378966) (w 0x2c6409b81a187f2 0x19a420984cb0e62 0x1e43f087d90fa2 0x49c13541378312)) (q (w 0x18a425885830cd6 0x15423984770bb6 0x138c26f83bb0036 0x25cc49586d10862) (w 0x297c299858f0d7e 0x1f443c987cd146e 0x1862135c4490f8e 0x13d427e87531502))) (q (q (w 0x1f7c2da87dd04d6 0x158c2fb85670ad6 0x4dc3f184b30312 0xf5e03c87e10faa) (w 0x24ac21883d5158d 0x14cc13586bf12e6 0x1b92135c7930f9a 0x8fc0f185610776)) (q (w 0x11861be8a810f96 0x1d4c23085fb0c31 0x1cc425984f509fa 0x9ac58b44618996) (w 0x1f443e384b308c2 0x16d43ee82371632 0x4dc3f1818907ae 0x6843f080790faa))))))) (q (q (q (q (q (q (w 0x1e438587db0312 0x268430440798fc2 0x62616985d0826f 0x2a620d0c5a10c2d) (w 0x18d43e7426b86b2 0x17ac4fb407980f2 0x1f0c1dc43d7875e 0x11d6073834688c3)) (q (w 0x2b4231acb0309e1 0x3c2323c3af077e 0xb0c31640f181ee 0x107c4e940f78582) (w 0x1c2e45f86c88def 0x14e23a9c1eb0735 0x1e4e2e287738d8a 0x22da3e1c48d0905))) (q (q (w 0x1f3e1e284af01d2 0x1f4e07680e51491 0x172a3eac3b30b4d 0x4740da47d78d8a) (w 0x1504268893a8fb3 0x1aac36a44d18a86 0x1e863d08a5c8fb7 0x17d222ac45513c5)) (q (w 0x44c0dc4497892e 0x1f7e0a684e08fbb 0xc601880e90429 0x1fb23f1c3c7095d) (w 0x56c3cc49859592 0x27ce13182a09343 0x14ca515c4c5095d 0x246458f453392ce)))) (q (q (q (w 0x5744d0496789f6 0x28de13c834a9343 0xa82525c3f90fdd 0x54c315466f8cde) (w 0xd6c1c84a5f829e 0xacc15b862694c3 0xd4c47e8b1e8c4f 0x5440aa86289503)) (q (w 0x148c28f83b8950f 0x249a549c53d151f 0xd3c1c8492789fa 0xacc15b8222869f) (w 0xd2417a834a8447 0x440078798952b 0x5ac1a44a998fea 0x2a660058a98953f))) (q (q (w 0x6da4e7c495139d 0x2aa60af8aa583da 0x2aae29a892d09bd 0x2abe0b8816d0f31) (w 0x2a62559c9750865 0xb3c5204a998fea 0x2b160b181969483 0x32c067825b07c9)) (q (w 0xde41ba8a9887cb 0x3e607c8ac4958f 0x37e0cc80df0339 0x34c13083f1148d) (w 0xd941b18a98958b 0xd240758344960b 0x65c14980869617 0xc8454c4087832a))))) (q (q (q (q (w 0x52c0d34b17863a 0x1c0434089c49633 0x1b84277468186b2 0x2c8611c82a2963b) (w 0x27da542ca850bfd 0x12ba50ec9ef143a 0x862018c4a70062 0x2372591c0e70056)) (q (w 0x13ba46ec9cd04ce 0x2752592c3b9092a 0x23f41c949d5823e 0xbd617a838891fb) (w 0x862593c7c3095d 0x47c4b74b2981ce 0x2cae23e89c892df 0x2c92596c27515d5))) (q (q (w 0x7641c94b25944a 0x12342574b2f86a2 0x1b7a598c3c713ba 0x10a42d546df82e6) (w 0x2cd608f81b49667 0x2cde39e811f0e5d 0x2c3a59cc173036d 0x2c9c2584b3b9282)) (q (w 0x2cfe15f870e967b 0x26b25a0c5bb1111 0x12ba2a5c3a30a96 0xc024d6c3ed07c6) (w 0xbc4e343018c22 0x161a308c4b10956 0x271e20284f10852 0x2c3a2d5c2950b55)))) (q (q (q (w 0x2c925a1cb3b005a 0x2c9625884ab0782 0x12aa5a2c0ef0955 0x146c2784b4789ae) (w 0x4744884b4982c2 0x123c2404b4b8246 0x2d3e3638b4d89e2 0x4ba571cae3068d)) (q (w 0x6ea097c007001a 0x2d342794b519696 0x1bde37b8540969b 0xf324f2c23913c9) (w 0x5740db43cd87c2 0x24404f870696a7 0x1df4046871496ab 0x11342e54b5596aa))) (q (q (w 0x1e4e224879296af 0x1124559cab30a71 0x1de40e7871096b3 0x14342784b5b9046) (w 0x57c0da4b5d880a 0x1df40a4875c96bf 0x5243b54b61900a 0x14d25b1c8150f1a)) (q (w 0x11242194b658a0a 0x2da615e881c96cf 0x1de22d5c5ab0691 0x1e6a5b5c81d013e) (w 0x2db6407800f0016 0x6e25b7c1750695 0x2db25b8c1110166 0xbac1a14b6d8022)))))) (q (q (q (q (q (w 0x2dd60b8834896e7 0x1a424fac4e713e9 0x443c3800b001e 0x126c2f94b778f0e) (w 0x2dee30d8b798c2e 0x2c00780110f3d 0x2cc3cf4b7d904e 0x50c0dc4b7f815e)) (q (w 0x5c43cf4b819592 0xbe41a24b8382da 0x166c5bc8280970b 0x7bc5534b7986e2) (w 0x26fe4df85f2970f 0x169a023c0470289 0x185c13e84290b66 0x9f247dc8fb0c32))) (q (q (w 0x186c14585a70b66 0x23ee47d83b30936 0x8da5c4c0eb0611 0x2e125c5c5610b6a) (w 0x9541574b8585e6 0x26fc2f84b8d84b2 0x112c22988528be3 0x13ec27e876e937f)) (q (w 0x184652a8610971f 0xcb25c0c1131701 0x120a5c8c20d0986 0x1f0c25783cb075e) (w 0x15ce4d685729727 0x10ca5cac243161d 0xfe42184b9792e6 0x2e6e1fc84329733)))) (q (q (q (w 0x6725cec15b1669 0x2e7e2918541084e 0x4a59ac16d1669 0x2e8605980ab015e) (w 0x2e8e4e88035164d 0x2e9609280b30375 0x85c23e80b713a9 0x9dc13a8175174a)) (q (w 0xeec54b86b4816f 0x49c4af427789be 0x275612183088d6b 0x257a54bc42113b1) (w 0x2e9e09380a1014a 0x2d40178b270c21 0x2c9e0b8817512be 0x6ea5d4c1750691))) (q (q (w 0x2ca65948bab8172 0x2d1a5d6c02f1679 0x2d1e1d683b30906 0x21da5d7c4830955) (w 0x2e3e5c787610a0a 0x5c40db80670691 0x14fc503852e9763 0x6dc59183469767)) (q (w 0xd0c0738b729647 0x8ec32e86ca8687 0x2c8e5d88b22976b 0x169a5d8c0910e19) (w 0xebc2974bb78852 0x2e3c4c8452f875a 0x14be2978a109323 0x2e3e30b8bb70c31))))) (q (q (q (q (w 0x2ede2558a5b0255 0xee2053c0a7055d 0x14b25dcc46308d2 0x2b2c211893b0dc2) (w 0x5c020452d8936 0x112429b401787ba 0x2eee02581448083 0xe5254fc373153d)) (q (w 0x2efe4648bbd8d0e 0x186a5e0c56d0ba1 0x185a296c6170a5a 0x14f25e1c5ed06da) (w 0xfe42714bc59402 0x2f2623583b8978f 0xf2a5e5c16b09dd 0x2f362418ad10012))) (q (q (w 0x17f412f83ed0ae9 0xa8402a833684bf 0xfb613388c90cf6 0x186a2bac2670afd) (w 0x15a41dc4bcf89ea 0x2b2c1c0861e97a3 0x4745c487d897a7 0xebc1d9847097ab)) (q (w 0x2a144f7853d17af 0x2f661fc88a293df 0x13b6286840709d9 0x13a5edc4910905) (w 0x289c48e4bdd87d6 0x5b44af4bdf875a 0x2f8609388f102e2 0x19741d580030475)))) (q (q (q (w 0x9442b286cb0d9a 0x242c3f640038a9a 0x1c1c0f2878297c7 0x11243f548ed91da) (w 0xb5454c4be58ff6 0x144446a4be7859e 0x2fa64ec854291ab 0xee25f5c09f0fd5)) (q (w 0x77448d45ef8bde 0x13044e7491b86a2 0x42c0888798939f 0x1fc1c1861a8217) (w 0x126c1804383885a 0x27d607689f48603 0x2c5a5a5c1271695 0x23b45ad4b178626))) (q (q (w 0x5e127801691db 0x3e2085c1130215 0x4437940f986d6 0x2d6e0888b868de7) (w 0x2bda4eac12913a9 0xec455a4af787ce 0x2d464788b50956b 0x2de22a5c2130a95)) (q (w 0xedc1eb4b798462 0x2c4e0048b1287af 0x18425c3c23317a5 0x50c5c846118056) (w 0x20604083829723 0xcfa1c1c4c70c8d 0x34596433f8a2e 0x29fe1ac8a7e965b))))))))) (q (q (q (q (q (q (q (q (w 0x20235dc5170d75 0x13a420840818856 0x203c5b6441180da 0x2b060158ac096db) (w 0x272220ec41d0819 0x1be44e24bd388e6 0x56c3ec4bed8d82 0x2fc62c5857e97df)) (q (w 0x2d4a5f9c1d70eb1 0x11c429e4bf5815e 0x2fde1d783b3091e 0x2fa5fcc1130369) (w 0x1134424408b8116 0x2ac4774bfb8e36 0x3c00886bc91df 0x6ea5fec8930016))) (q (q (w 0x47415482a71712 0xaa61fc8582854f 0x2c025c4c4910955 0x68e0d18b0187f2) (w 0xd1a1f8c3f100a1 0xd8c118898d00d6 0x16842f881a0931b 0x2ffe29189d88be3)) (q (w 0x16962d280850531 0x300615783030689 0x1bca46dc8db017d 0x4410a4c0385ca) (w 0x301e24885f4980b 0x2c2c1a4806d02f5 0x126e24d8a1c9813 0x1414605cbed0081)))) (q (q (q (w 0x303e083862a981b 0x2732608c16b09e1 0x300a311c9c50c46 0x304e1a5834906de) (w 0x186260ac3f513d9 0x274a60bc54913ea 0x274e25584b107c2 0x15e260cc44d1399)) (q (w 0x1f542f94b85970a 0x30223eacb8f16f6 0xa445bd44e989d2 0x1b744e64c098faa) (w 0x17d42488a5a9837 0xdb41a34497892e 0x2cde0928b368beb 0x1d0c00780110e5d))) (q (q (w 0x186260ec7430016 0x2c3714a2f945e 0x307e4458011001e 0x85a610c26f1615) (w 0x1e92611c0110016 0x2134008800f0016 0x309e0a48760984b 0x225a614c1a711d2)) (q (w 0xfe44354c2b84ce 0x55c6134c2d9092 0x17fc29d8614984f 0x15642f58a008a77) (w 0xd1229dc5d10a76 0x16cc03c4c2f86d2 0x30ce2d787f69863 0x99c3fc4c35862a))))) (q (q (q (q (w 0x2c3d84c378fca 0x1d3a61cc00f0022 0x1faa61dc14d02ae 0x1d5a61ec4e507f2) (w 0x2e6c3f54c3f8296 0x238c4744c418ff2 0x3c0094c438542 0x30e643d8c38988b)) (q (w 0x1a52623c30b17f9 0x222400780110016 0xa8448f84329893 0x312e61a87fc923f) (w 0x2342626c3f50b01 0xe6a627c041013e 0xaf41c94c5183ea 0x3156128856498a7))) (q (q (w 0x260a62bc09f1091 0x13a62cc2bb011a 0x17fa027c3eb0186 0x20b2061c5590aaa) (w 0xb6a2acc9c31156 0x148c51348ab84b2 0x316e262885f0ebe 0xe6a166c2cd0735)) (q (w 0x7cc4834c5d859e 0x279e11889e6920f 0x6da62fc4f50331 0x1b6c2c84c6183f2) (w 0xd761ad835c8b23 0x1b6e5b8815d1221 0x57c591cb230369 0x140c280869896e3)))) (q (q (q (w 0x17141ed853898c7 0x11241ff45c588a2 0x171427d85030a02 0x263c48a89c5139a) (w 0x1a24345868d0df2 0x24421ffc58b0726 0x1cc0c94c6582c6 0x31a60ad866098cf)) (q (w 0x6da635c1030349 0x106c2c94c6d8156 0x31be27d85368b27 0x31c6315869f0779) (w 0x2812639c1570efd 0x2adc2c14a0582ba 0x2ade33d86d1066e 0x150a63ac1530c41))) (q (q (w 0x147c5dc4c7788be 0x289c63cc5430a7e 0x216c38b875f14ae 0x6f40e881cd0386) (w 0x31ee0e4873d10be 0x285e0a38aa5142d 0x31f622e81f30a85 0x1d7a63fc2c516ad)) (q (w 0x77c0ec873d18d2 0x2cc05787171222 0x1d7a634c1bd0156 0x77c0ec873d0db6) (w 0x6f40dc81b701ca 0x24c40d546db98d2 0x114c63741ab866e 0x55c27d8aec98d3)))))) (q (q (q (q (q (w 0x14dc2c48bce98df 0x1a344c789150b92 0x289c29f4bcf8d16 0x320e3598a3a9903) (w 0x1f7a642c4590a79 0x133c5dc4c8789fa 0x17fa644c53f0a82 0x2b142e8460d8c1a)) (q (w 0x278c26a84290856 0x7dc23685430a82 0xaf415d88650e2e 0x31d2215c85f0562) (w 0x14344f14c75829e 0x323627d86089917 0x278a647c9e30a85 0x32462a085430a46))) (q (q (w 0x37c30f85ed01fd 0x13345cf8427084a 0x324429f89e309aa 0xd443af852503da) (w 0x14fa06fc85f069a 0x238c150461f9276 0xc3c18c87a89927 0xeac35784b8992b)) (q (w 0xfb41ff85808973 0x1a1c36882670b16 0xfb61a982bd0726 0xcca1ffc4651791) (w 0x16f4430446584ce 0x1abe2d788608b03 0xfb45074bc990ca 0x20d42c087d11792)))) (q (q (q (w 0x21a442d880710ba 0xc6c39e4c97903e 0x1fb44338c9703c6 0x244264bc85b103e) (w 0x17e45c3410d821a 0x1cf418d88669933 0x12243494c9b83c6 0x14e406c83db0b1a)) (q (w 0xcdc2e585c90082 0x19ec4c789150666 0x1a2c3468097013a 0x11241c989af0d0e) (w 0x16ec4328845057a 0x20d41a688610b5e 0x1f4413387a710ba 0x283443188070b02))) (q (q (w 0x237a04bc81f10b6 0x211415e8449179e 0x21842d785bb10ca 0x216c2c087d1012e) (w 0x216c64d8c97103e 0x23a204bc81f0fda 0x313457840d9813e 0x288430d85eb0b12)) (q (w 0x168464a46938a1e 0x26e61fc89b89443 0x2440db81f70e2d 0x2a044d781470112) (w 0x31cc5404af186a6 0x24c44744af195e2 0x1dfc0ab809f066e 0x218c1338af10856))))) (q (q (q (q (w 0x16c42d687d1108a 0x2182215c3530b66 0x278c29f4bcf8b76 0x283a639c463189b) (w 0x2f3c4228af104ce 0x21942c087d1057a 0x21a404b88590856 0x10ae433881f100e)) (q (w 0x283e2a08c8b0a85 0x2ee44f1850b0a7d 0x1c5c0fb8a0f08c6 0x5242eb8334941f) (w 0x141c38b81f70efe 0x10fc1ec844d0a82 0x171c27a848b0832 0x263c4e28607139a))) (q (q (w 0x1a24345867b0df2 0x217441a8b1f0d0e 0x211426c83530a62 0x2834431858b179e) (w 0x201c40f80970856 0x1066357886510d2 0x1f42215cc730a81 0x1064245c2bd0b02)) (q (w 0x10663578865103e 0x24ea283ca17066d 0x141c3bf485d88d2 0x1a1c044809f0cf6) (w 0x310a283c393135e 0x141c06f877f013e 0x99c43085bb108a 0x16043e88a0d10c6)))) (q (q (q (w 0x25c40f880710ce 0x2f2206fc8590832 0x37c2c087d1057a 0x81464440df903e) (w 0x244507877e8a0f 0x1a4a507c85f013e 0x26bc338834d0da6 0x16ec4228a0f11d6)) (q (w 0x2834431886104ce 0x207c40385810fa2 0x219c06f8419012e 0x17342fb853c8b03) (w 0x14ee510853b0c2a 0xac429d848b10c9 0x37c28788670b02 0x106404b881f0fda))) (q (q (w 0x1c5c0ef873c81bf 0x14fc42f842b09aa 0x25c06f8867037a 0x2ee46484419903e) (w 0x75438b875f0a3e 0x217c18d873d03be 0x1fb420c8867037a 0x25e06f8097103e)) (q (w 0x14e206fc0910541 0x59c609441991a2 0x122e144819a8857 0x16002864902b1) (w 0x241229dc8b5034d 0xd7c3ae4581811a 0x160615d85808b9b 0x19263fb85670ff5))))))) (q (q (q (q (q (q (w 0x26fc38a84490e45 0x201e0a388ce8d27 0x6a2467cbeb0ee9 0x3c61148d1813e) (w 0x155e2ab8616937f 0x2b2c1dc859f0c35 0xdc41b68c38941f 0x4243128644942f)) (q (w 0x191645e89948213 0x288615d8091135d 0x1616037858515b1 0x1c42532c2bd14c9) (w 0x10256cc81d0122 0x2daa578ca650d8a 0x1f5c0204bc9857a 0x24644ca4beb8892))) (q (q (w 0x1dac1af88a69847 0x3226032817a98e7 0x322e3b5814b10e5 0x10464ac91711bd) (w 0x320e6418b18992f 0x2c6264dc4f50a6d 0x1a341ca4c9d8cb2 0x211c0a6875c993f)) (q (w 0xe4c14e83369943 0x2a6a33fc68d0cfe 0x59c6324a9b86a2 0x328e03e819898cb) (w 0x32961c888df18e5 0x17d60078c030be9 0x329e0bc81770f49 0x311600580111889)))) (q (q (q (w 0x328a654c1570fc9 0x26c44504ca38702 0xe741cf87b69363 0x32b61fc826c9957) (w 0x94e271825309c1 0x32be0ee81e50e09 0x512658c31b0f1d 0x214a659c495093a)) (q (w 0x65265ac8510b16 0x4434d4cb7915e 0x1a5a65cc00f0016 0x32ee007800b0022) (w 0x1d6212bc2570de1 0x99c4d246f1838a 0x32f627e8a3a934b 0x1ff265fc37b0be1))) (q (q (w 0x5240d34cc1864a 0x327664e86b89987 0x2a22662ccbd038a 0x2282544c3f90296) (w 0x2c62663c81704ce 0x2ff258cc4fd1242 0x2e3a664c37b06ee 0x1c021bbc23106ee)) (q (w 0x22a43b6878f0292 0x99c44f4ccb902e 0x23743914ccd902a 0x333e38787210e4e) (w 0x1dda52ecc9d14b9 0x205264ec805013e 0x72c39b4b3f967e 0x78c3954cd183a2))))) (q (q (q (q (w 0xb546234cd383a2 0x219a16ac39b059e 0x223c65d4c47862a 0x335618a878e9977) (w 0x21d442a80d9102d 0x2154225872499af 0x190409a4cd98a6e 0xc6441741358cb2)) (q (w 0x33761678c5099b7 0x337e60189bf185d 0x338639e81e10e2d 0x337238ec71d1889) (w 0x14143b64c4586f6 0x1d74282885699bb 0x229c282876a99c7 0x336427d88a899cb))) (q (q (w 0x337666e88a899cf 0x2292674c37917f9 0x14dc675c8550892 0x32d665a885699db) (w 0x33be3a481d70ed5 0x2f1a678c15f0691 0x3fa679c1a70d66 0x12760c98199093a)) (q (w 0x33d65aa86930831 0x2d8265fc231197d 0x2d860d481a5013e 0x23422982bf11b9) (w 0x339e673887499ef 0x22944508cf70e49 0x290267bc8171152 0x55c3874a4183fe)))) (q (q (q (w 0x6a40d2808d0e32 0x33ee1d984d699f3 0x22a443a826b0ed9 0x33fe37c8cfd902e) (w 0xc54680c5b51135 0x2b6e1bc8ada9a07 0x194433e8ccb1141 0x16bc44d4b6196c2)) (q (w 0x226a682c3151997 0x29045b04d078b76 0x33dc68381cb17fa 0x40c681830b1a0a) (w 0x16c44e44b61862a 0xc2400480ef0b5e 0x154c42a4d09961e 0x13d427881470e4a))) (q (q (w 0x26c4152455399b2 0x2d542a986c90cee 0x17442078297019a 0x135c46285b1075a) (w 0x12bc259848d0906 0xd401689d105a2 0x2ff40038009004e 0x8e42d7824b0ae6)) (q (w 0xc2c2d688671a12 0x2d8418a85310536 0x21ca013c1310396 0x14d214bc81511d2) (w 0x27c5ac42d199ba 0xc240778b248aa7 0x340c67b4573961e 0x15ca5acc315004e)))))) (q (q (q (q (q (w 0x15ce587830901d6 0x52466e86811141 0x205c45488a50eda 0x2d641858bfd1482) (w 0x9e18a80271a06 0x1a7c58183d10779 0x52452f84f10eda 0x10d40838875028e)) (q (w 0x25cc0d480d9034e 0xfd436486bf0cb2 0x27c22485530a72 0x1f0444988410396) (w 0x2c3c123895e8d3f 0x229434f885496b3 0xd459d469f902e 0x13c25b0c6fb161e))) (q (q (w 0xc440134cf78842 0x340e18a889a804f 0x106604f84490831 0xb424c6c2e51319) (w 0xd945208347100e 0x33d4185830517fa 0x34140e583150206 0x97c2b04807804e)) (q (w 0x9c44af83c915ca 0xd1c1a482e90606 0x34260d3814719eb 0x1a4c29c86c90cb2) (w 0xd94433823716aa 0x215404f8d089a17 0x290416886c90cb2 0x219c5fe83651a16)))) (q (q (q (w 0x16d411b88070616 0x34140e58027062a 0x14d2168cd030b76 0xb42403c50517da) (w 0x112c5cb42d18622 0x2b842784b978d7e 0x195443a89290d52 0x6a427a84fb19ba)) (q (w 0x27c454832f189e 0x11f44af49298892 0x13ec002887500a6 0x1afc0d38ced0a0a) (w 0x10d435689730cb2 0x41c25584af0776 0x11244948103020a 0x229442a8795013e))) (q (q (w 0x22a443388410f82 0x9c19781cb062a 0x1668282d10966 0x12013c3c5095d) (w 0x27e2002cd030b76 0x3012168c6f30016 0x332a494c00f0016 0x55c4234ae1986a)) (q (w 0x6a40d2809f193a 0x12c41f084d697db 0xc5434f43e18956 0x335a34fc5bb15c2) (w 0x215404f88751602 0x168c2488a309603 0x301630c861b0be6 0x1b8462783c11545))))) (q (q (q (q (w 0x11245808c0509ea 0x215466488931142 0xc445fe88a510ce 0x16d40e5830b062a) (w 0x1434f85bb0966 0x17ca34fcd0315c2 0x1862580c9491712 0x219c5c4cb0113a6)) (q (w 0xd144aa8305182e 0x1f545bd85a30516 0x26341b4894f062a 0x337a664c29b0b6a) (w 0x17045bc830b0622 0xc541b4894f0536 0xc441684b799992 0x1a7c5708b789993))) (q (q (w 0x16ec6814005800a 0x25aa002ccd5000a 0x22ec3b0469f8626 0x124445b496b9486) (w 0x23e647c82a095c3 0x1a7a5bcc7651971 0x5744a54005800a 0x252e0508b388d3f)) (q (w 0x6e259cc123154d 0x257a65ccba7024e 0x335603280b90fa6 0x92e004824b17a9) (w 0x32406783eb00a1 0x24ac67f86c099af 0x337e36486330d7e 0x23ac11c888b0ae5)))) (q (q (q (w 0x24436486770546 0x1c9442a8cd9057e 0x16d440b88a519ba 0x16bc43381270b76) (w 0x1418a81bd03d6 0x264466f85348ae7 0x1afc6734cd98a62 0x11cc3ef83c51256)) (q (w 0x205c43a84ab095e 0x264466c84b30eda 0x14c443381270ae6 0xc540de800503d6) (w 0x6d21e2c3151136 0x33540dc457382ba 0x127266cc127036a 0x5740db805f19d2))) (q (q (w 0x219a66ecbef0d7a 0x1414d8b1319b2 0x6e21e2c3c5062a 0x337e093824b1686) (w 0xf1618a83c51135 0x2ce45f78a050d79 0x28412586bc99cf 0x339c1c3829319ae)) (q (w 0xa6c56a82d70b5e 0x2ce418883150626 0x92e00283c503ea 0xb5e0fa8b3919b9) (w 0x12cc42a8ceb0a65 0x1f4c25884ab0776 0x2244c88cdf01da 0x32e40da81b912de)))))))) (q (q (q (q (q (q (q (w 0x92c16b8c47024e 0xc5418883c503ea 0x14c414d830b0626 0x24442a424b800a) (w 0x6ea1c3c72505af 0x107c20843c58162 0x98613083f08823 0x1562027c023009d)) (q (w 0x45459b43f18536 0x156661a8cbe8a67 0x1baa502c1e91409 0x8c42f846eb8762) (w 0x2b562468bf68be3 0x16022c9c54f0b25 0x73462c4581839a 0x2a260e08a88966f))) (q (q (w 0x4d2274c4e90691 0x7c44864135838e 0x28260fc8a08921b 0x1baa5efc3b117bd) (w 0x71458c46eb87ce 0x2fde0348b4e9633 0x2cd40da8b270371 0x48c08e8216964f)) (q (w 0x123c1d98afc98b3 0x1af2240c99f0902 0x2f8257ec17102da 0x49c0d781751746) (w 0x257c05a85c0997f 0x29d403382e919ea 0x23c40938349068e 0x339e14d823719bb)))) (q (q (q (w 0xc241a085a517f9 0x5c40b68cbf168e 0x49c2988ce702ea 0xc440f881f503d6) (w 0xe5c18a83990616 0x92c00283151a02 0x92c5938c471a0a 0x7c60028c47024e)) (q (w 0xfca125c28b137d 0x27d44e945a58776 0x8dc30c842919ba 0xc2c0938b0116f6) (w 0x2ca2593c369129e 0x3407580ef1492 0xb5c15142ed85da 0x286c36486770b76))) (q (q (w 0x8e44528725057e 0x226c58982ed0612 0x7d418581bd024e 0x140f88c47164e) (w 0x23dc18442d78536 0x12ac5b08b1305da 0x49c16b84b3095e 0x311c59381f50616)) (q (w 0x340414d800503e2 0xda44a78cc885af 0xda44c685af0be2 0x155c16842ed8b5a) (w 0xc2c5808311072e 0x1409382d70ab2 0x16bc14d81f1188e 0xb72168c31505ae))))) (q (q (q (q (w 0x2cd41cd8291174e 0xb5e185836916f6 0x4216ec31119bd 0xc4418983e1076e) (w 0x2d6466a80ed188a 0xc2c16b82dd1626 0x49c0da81b900ca 0xc442d78cde85af)) (q (w 0xc5409382d705da 0x140f88c4705a2 0x21fa002c29b0a62 0x345fb41f18b16) (w 0x2554188824a85a3 0xb5e1b48b7b129e 0xb764f685b70819 0x2ff2176c1231365))) (q (q (w 0x142c500436386c6 0x155e0e38704872f 0xd8a2acca450e55 0xdd45fe436386ca) (w 0x155a1bac76d1482 0x2bca2abc559037e 0x1862267c53f099e 0x237247bc53f1292)) (q (w 0xba410c4a45889a 0x2b5656a84829493 0x2a8a0d1c14b0345 0x49c47f4aa38776) (w 0x23fe044808d0f1e 0xcd2522c2bf1489 0x2b92579c3590292 0x5d466a86110f86)))) (q (q (q (w 0x2cd40da81b91972 0x157c2584611824e 0x32e45ea80ed164f 0x2c4c09381b519b2) (w 0x2ee44ec89aa9653 0x60431149ab88c6 0x190454180bd0306 0x11344e686e70cb2)) (q (w 0x1e3c5aa8725057e 0x80c0fc82070eda 0x282a0c0c855037a 0x19641428a83028e) (w 0xd8c37381c70736 0xc444e6874b17fa 0xafc226830b0626 0x16d445081810e4a))) (q (q (w 0x282e42a87e1114a 0x282c16a831106c5 0x16ec0c086110f1e 0x1f8445285b51142) (w 0x23e42da89b08303 0x1c940a482bf11fe 0x7e4103876d0f1e 0x205c45281bd0406)) (q (w 0x1f8400288830302 0xd8e433889b1152 0x13d408189ab0a81 0xdd40a486810356) (w 0x291439282d5069a 0x16ec3c78855013e 0x224c59488a11362 0x205c18887e1114a)))))) (q (q (q (q (q (w 0x33620c0c8a90302 0x16d40c042d59626 0x220c44d886706c6 0x226c2de87e1000a) (w 0xd8e2598ab88303 0x2e220c0cccb0301 0x92c6178305182e 0x1f545bd822b0b46)) (q (w 0xda44a7898d05ae 0xb5e2878c048497 0x1c940a488ff11f1 0xafc03c89b10eda) (w 0xdd603c88a50e4a 0x15643a781d30e0d 0x24b45e345578aae 0x15660a684fd0082))) (q (q (w 0x184661d8c270f01 0x6042da824b10cd 0x14441424b9136 0x30241cd400580f2) (w 0x2022340c30b06d2 0x2014544837b05ae 0x1ddc3ab870f16da 0x1e3a16bc8151026)) (q (w 0x16ec16b837586ea 0x6f444d85b50622 0x604103830b0406 0x92c623800503f2) (w 0xb546228bfc8497 0xc440c08c470616 0x149416b42d59136 0xdec1cd88f7059e)))) (q (q (q (w 0x155c1ba42cf96da 0x14941be88f685af 0x1f861bd8c5c86eb 0xdd41898bfd05ae) (w 0xc442dd82d5059e 0x1a04623830b000a 0x60444d85b50496 0x226c2d7889b0b7a)) (q (w 0x606090895a800b 0x92e6688cd30ef1 0x34406680730415 0xb560f08710859f) (w 0xb5e14f8bc90549 0x16aa185c1e90fb1 0x27e2188c9ed138e 0x25421bac2e90242))) (q (q (w 0x2ac52741ef83de 0xc240778b0e8b57 0x1a062248b9881df 0x17d247bc94109b9) (w 0x319a47fc34906e2 0x9c42fa495b83f6 0x162430e45f591fe 0xefc49f83b88c3b)) (q (w 0xd1c174821691ff 0x46c086498d8692 0x5b40af869a821b 0x1dce3b985ca938f) (w 0x42505c2d50e6d 0x2b2c651819706fe 0x293e07a80490096 0x257a378c6f10ef1))))) (q (q (q (q (w 0x2ae60b78a899696 0x1d3a594c1fb0325 0x1bc637881dd03a2 0x2d1e40e81d10ef9) (w 0x2d6641481d10f11 0x1a425b6c3731319 0x23c2348c79f03a2 0x79c5fc4b89815e)) (q (w 0x2e4e5c989c883cf 0x2634037800d169d 0x8645714bc99752 0x2fde37d8b3a97ab) (w 0x2ff641885050eb1 0x1c0a55cc1731571 0x1a6a602c1e503c6 0x76c3884c0983ba))) (q (q (w 0x209a617ccaf0eb2 0x23c262ec78703a2 0x2f265e48ba900ce 0x27b2633c68d0721) (w 0x27722cec2730b3a 0x277659880090906 0xf125d6c0091759 0x9d41a54ca382e6)) (q (w 0x32be20384f084eb 0x2b8a65fcb8d0659 0x33560bb8cc985d2 0x2d3e0068179169d) (w 0x13aa026c04d07e5 0x130432343f3880e 0x337e249814499bb 0x13c423e806912bd)))) (q (q (q (w 0x49c55c89c90376 0xc24089832c99cf 0x8a411282150432 0x33ae375847099d3) (w 0x32ba676c0eb11e1 0x4845954caf82e6 0x101c0bc84f09657 0x33fe1f183ca99eb)) (q (w 0x240e46f82bd1205 0x28c24dac47d1369 0xaf42e343f387e6 0x336665c8cd89a03) (w 0x2d3a681c26313d9 0x224c1dc4b4f8812 0x24ea682c4c30982 0x126c4fb4d09877e))) (q (q (w 0x29160488a448937 0x1c0a685c1751645 0x4945534d0d83b2 0x343e4fa81b4954f) (w 0x34460ea81df0e09 0x26ca686cd0d0e51 0xb1431149b38222 0x344e1e184a88c47)) (q (w 0x4a56ec17315b9 0x178c09b4d1583be 0xeec56841378bfe 0x1c3463f87fa9a2f) (w 0x7cc29f4d198fd6 0x34760fc853e9a37 0x347e0b681710d2d 0x129a690ca8f0a7d))))))) (q (q (q (q (q (q (w 0xd7c3114d2387be 0x349644783b88c47 0x2862693c0e301fd 0x18bc3f24d2982e2) (w 0x402695c7ff0ff6 0x3432080c14505f6 0xac2574d0d9a22 0x70c3824d11805e)) (q (w 0x55c2704705839a 0x12bc68883ca9a5b 0x2122697c12711e2 0x7444154b47968e) (w 0x7444104d3190fe 0x34c43c54d338f02 0x1cdc0df87789a63 0x7243944d358eb2))) (q (q (w 0x1c044988c289a6f 0x14da614cc27013e 0x112c0488b97972e 0x1d040ef871a9a73) (w 0x34cc4354c05980a 0x1a1c45980d89a67 0x34f6162871e9a77 0x2f1a4fbc0c313ed)) (q (w 0x29da499c9c51266 0x34da535c1d114d6 0x7c44404a778386 0x34de5f78cb883e3) (w 0x34fe423844910e5 0x150a6a0c3f91471 0x8142a14d4388d2 0xf0c4734d4588d2)))) (q (q (q (w 0x1d8c0e1878291cf 0x512378c6f11046 0x1e326a3c0f5021e 0x243a6a4c77d0892) (w 0x282c411490f8252 0x81c6a14a0b980a 0xb360ff82cc9a87 0x20b2260c4c11275)) (q (w 0x7543a748e591ca 0x29de69a8a770e56 0x188a2e6c5cd10ad 0x248c6294d35889a) (w 0x1e3464587a09247 0x11cc13b47a1913e 0x266a13bc4ab095e 0x28143974d4b82be))) (q (q (w 0x353e224889e9a9b 0x1b74020838d1399 0x112436a86d1122a 0x10d41fc8d4e871b) (w 0x7c444246d5886e 0x59c0b187a483e3 0x248e49189c49a9f 0x298a6a8c15f1749)) (q (w 0xa826a9c48f092a 0x7dc2a14d5596aa 0xb144c14d5788d2 0x7643834d59811e) (w 0x7443c74d5b8e9e 0x7443ba4d5d9106 0x1c146ad4d5f8fe2 0x298c6a98bcc8e0b))))) (q (q (q (q (w 0x2a3c5ff8af89ab7 0xc2416f89a89ac3 0x27c46ad49a9848a 0x358e0f687589ab7) (w 0x49c09183cf0099 0xf3e49787de809b 0x24be0d288bb187d 0x2eb261fc08f0351)) (q (w 0x2a8c21a4bad8056 0x29bc17e8c069547 0x301e039819494df 0x35826b2c50f15ed) (w 0x12dc34c4d618a22 0xbf41934d67896a 0xfe4133891e864f 0xac40308cd69ad3))) (q (q (w 0x35b645a8b1a9ad7 0x2cba6b7c50f14d1 0x262229dc1490a76 0x1f41054d718242) (w 0x4a43f14d73819a 0x35d604f84348fc7 0x35de22084f90a6d 0x2d9a6bcc4f51389)) (q (w 0x26b42b84d7b92f2 0x35f6082862a8ae3 0x6a26bfc16b1825 0x36060468c939926) (w 0x35400e805b0c55 0x23440d382a30542 0x360e04f88b31192 0x2722068cd7301a1)))) (q (q (q (w 0x6d26b9c0090df6 0x265a6c2c15f03d2 0x22bc0694d878472 0x3140ce4d89828a) (w 0x14fc4c38144818b 0x28de0b88a36930f 0x362e29f8d57151d 0x3636039815d0329)) (q (w 0x29f23dbc09f0f6d 0xd3430e4a7d8892 0x22f44c7839314ca 0xaf429c86c90d86) (w 0xd7c629461d8892 0x22c615f88b09b1f 0x2d7a274c4e913d9 0x5d42784b5f83da))) (q (q (w 0xba4072834a9b23 0x35e61a68d789b27 0x13ec41184ff1ac5 0x273435284329ac7) (w 0x2e5e2258b968d4b 0x104621e85b70821 0x36562f682f90c31 0xa4e146829301a5)) (q (w 0x1032359c6b309c9 0x29c429e440d883e 0x16bc5318d5b178a 0xdc41a44a718b62) (w 0x2bfe2878afe9b2f 0x36660fb8bb90a81 0x366e29282010a7d 0x187e0fb8d570c3d)))))) (q (q (q (q (q (w 0x367629281ed0a7d 0x1e223fcbcd08fd 0x25e4541429d853a 0x18342e84bcd8866) (w 0x26062d089808c1b 0x1ace0ab86b311d1 0x1aa429e843f0865 0x69c679865509ea)) (q (w 0x3ac0dd4d9f87f2 0x3400480b913f2 0x5c42fa4da1823a 0x369637086189b47) (w 0x2022498c931066d 0x1a3a497c96b125e 0xb142e4496b857a 0x36a61dd8b8a9b4f))) (q (q (w 0x207a352c3f90d49 0x340c1504dab917e 0x16242dc87d1177e 0x207c6d586e70b92) (w 0xfe443183f5089a 0x24445738a36977f 0x2dc40f381b50222 0x1cf442d815f143e)) (q (w 0x77c0f2877f0ebe 0x2efc0de81cd03b2 0x25c40f83f910c6 0x1cf40ef88de83cf) (w 0x1fb418a831b103e 0x10cc35688bd10ce 0xc4c3f64ae7889a 0x1fb25b8c0970627)))) (q (q (q (w 0x311e04b8bbf988e 0x2d6c50281ef1221 0x2d6c694891083df 0x287e42d877f143e) (w 0x1cf2002c3150009 0x7540ee81c3143e 0xc565df881f012e 0x295c6c589e310cd)) (q (w 0xc543af81bd10be 0x287c63d877e943f 0x1dfa50fcbbf103e 0x78c0e8873d03de) (w 0xc543af8a1f10b6 0x7be5df8097103e 0x3384189c313103d 0x7bc38b885b03ca))) (q (q (w 0x6d40af8b70862b 0xc4a50fc1bd0222 0x1c5c50f877f039a 0x7641894a1f83de) (w 0x7bc38b8a1f0ebe 0x77c5df881e8627 0x7bc38b83130e7a 0x287e5eb80dc8627)) (q (w 0x133e5ef8a8f099d 0x4f662d813d1469 0x144442c81e715cd 0x133c432813d0a7e) (w 0x2c43e888450576 0x1b6c0da89110112 0x1dfc63289511552 0x7640e6873d0ebe))))) (q (q (q (q (w 0x2efc04b881f03be 0x7bc38b83150626 0x14d204bc85f037a 0x1a1c46f413d89f6) (w 0x3060608cb683cf 0x17fa0f7c0f50329 0x27c3374313864e 0x24e218ac2bd11be)) (q (w 0x13ec020432783e6 0x1b6e22985368cdf 0x24ec269c4d31a89 0x98c5c2473d8a0e) (w 0x254622485389273 0x14f430c85eb08b1 0x8c42f68b8e946b 0x133e0fe84ce9553))) (q (q (w 0x1ae1a3806b0689 0x1392573cd190fcd 0x130450a4b7187f2 0x28560478bcc8983) (w 0x11e42078421157d 0x103e287899f09e2 0x280a55fc9a10369 0x130c6ad4b85935a)) (q (w 0xfe450a4bbf94d2 0x1c8c44f88530d26 0x1bd60e186f4979b 0x2f7e1b683711975) (w 0x32ea62dc5bd1131 0x1a5a186c30d062e 0x31da632c1210252 0x70c3b64c7b928a)))) (q (q (q (w 0x2052670c82f196f 0x208a68cc87302ae 0x9e45744cd199a2 0xaf414f4a37946e) (w 0xe8c2be883c853f 0x1d444cf4ae9873e 0x11d2694c00d02ee 0x7ec5dd447581ca)) (q (w 0x35162f4846e9777 0x33c26adc1ed1421 0x45c0864cf186e6 0x45e0758c88821b) (w 0x26da644c1630325 0x9e45ba49b786e6 0x31606380c496eb 0x2a0a063c09f086d))) (q (q (w 0x35526d5c2c51172 0x1e844394d5587e2 0x1e0c0e48cd08f43 0x2732125c24b0e82) (w 0x8046264cd1857a 0xf5a626ca8f14ae 0x121a22ac45908aa 0x248a6d6c52106e2)) (q (w 0x9e42744daf86be 0x36c6138829889d3 0x20a25b4cb6910a5 0x2344459868718a6) (w 0x317662e887a9b67 0x2fee3498bfb1101 0x36d60bc81671321 0x1d6003807519ad)))))))))) (q (q (q (q (q (q (w 0x36de17283190de5 0x1eca6dccc9710c9 0x36f643f8dbb87f2 0x1dac3c6809f0f41) (w 0x32e23d0c853114e 0x1edc03c4dbf83ee 0x370622684348f6f 0x95612a89a7137d)) (q (w 0x2cc15684dd0f49 0x370e25183cc934f 0x176669685d91919 0x19f44bb86f9066a) (w 0x13ec47481570ca2 0x364c14384749b8b 0x11d65e78844850f 0x143c4f18a3515fd))) (q (q (w 0x364e201843c95ff 0x1bc3df85490695 0x143c27784f119ea 0x17ac6d24dc782f2) (w 0x3466a4da5875e 0x2d605a81ba99ab 0x37261d784791639 0x372e1dc8669121d)) (q (w 0x1d643bc81c10e21 0x12ec68247058e0a 0x271e0b889c69a0b 0x32ba1bac00906e9) (w 0x56c1854caf8a1a 0x2cae0048b2a8617 0x36926c6c1e91b19 0x2447b4da5876e)))) (q (q (q (w 0xfce4be83f291ef 0x3322473c3ad11cd 0x81463d497d801a 0x1d61158074840b) (w 0x2a1263dc3b71b91 0x253c2964a858186 0x2fb60cf8bec8a5b 0x354a4fdc00913f5)) (q (w 0x70c29d4cc9875e 0x2f260b88bc88a77 0x362a614c17f1851 0xebc6a24d5383d2) (w 0x28de0068a369a8b 0x28724d3c5bf134d 0x30c24d4a1d8186 0x13a657784e88937))) (q (q (w 0x2e12026c1130099 0x370c63b4b85898e 0x7dc0dc85bb0066 0x362e22f80ad087a) (w 0x35621d8c3b111cd 0x39c5a248e7839a 0xb460bc82d081cf 0x35125a2c1211ae5)) (q (w 0x2bc4d34d458766 0x13a65ba84e8934f 0x23415d88b9034d 0x356625989509173) (w 0x36026b9c09f00f1 0x24544a84d818576 0x26660b089989b87 0x6a213ac17904e9))))) (q (q (q (q (w 0x34441134d7b9af6 0x13c26e4ca7500ce 0x130628784c1152e 0x1d8a101c2030a7d) (w 0x17c24e4a97829a 0x137c0a38c5e893b 0x2443914c5f89ca 0x24262c589089b9b)) (q (w 0x55c50a4dcf8892 0x1c6c217886b185a 0x4a409082269ba3 0x1c9c4b387189ba7) (w 0x201238cc70f0e22 0x1c9e3be884702ae 0x23aa4b3c15716e1 0x37444054b719192))) (q (q (w 0x37463c1884910fe 0x20ba5eccbd910ed 0x36f44244d5d9aba 0x22026dec78310d6) (w 0x37563c18849062a 0x375e5aa83f111f1 0x1a4e38d86930e31 0x15f62be87db0865)) (q (w 0x351a38cc1fb1a8d 0x315c3c147db918e 0x376627d885698af 0x376e3c6809f10a5) (w 0x10426eccdd9108d 0x34242534117822e 0x37760f48b389a13 0x172c2e384491969)))) (q (q (q (w 0x362c37b8c769bbf 0x1e7a297c52f08be 0x89a37bc17302de 0x76438d4c77921e) (w 0x30be61787631046 0x362e41684491039 0x314a6f0c4491029 0x318a6f1c6c9117a)) (q (w 0x379629a8539088a 0x313246ac16b11a9 0xaa2626cc9108d2 0x3d46444de784c6) (w 0x2ee42368d449913 0x366c50889d69a8b 0x117c6a24de98a4a 0x351652b8be913b2))) (q (q (w 0x1be44e285b50f15 0xc6c53b83910d12 0xd7c27a85af0f1a 0x2a3c3a780050ef2) (w 0x1e3c3c3893b0f22 0x98c60a47878eea 0x1e1e3c38788982b 0x2ddc38e81c116f1)) (q (w 0x1c763828557063a 0x143c2908af717d1 0x1c7404b82331276 0x14942ab87050642) (w 0xa34148861a8aaf 0x14741198bd08e3b 0x21825bcc71d0a42 0x2de449d83e315a2)))))) (q (q (q (q (w 0x1c74287851d0466 0x218c5e3847496f3 0x24ac27183f513da 0x207c04b83950d0e) (w 0xd240a387ed000a 0xa141588c4710b2 0xa44146850f09ea 0x1ac451d4bd18e3a)) (q (w 0x1d9c4148789072a 0x25fc6d94a3b909e 0x213c44c88290f12 0x13a403c8b930206) (w 0x16b416e85b9001a 0x37ae28785210a4a 0x13d46f58a3b112d 0x28ee287886f0a4a))) (q (q (w 0x274c5c982a70df5 0x187c4838313009a 0x150c0de83991476 0xf7c1e083bf0786) (w 0x2de45e88ad11276 0xa44119822b0562 0x148428e8285051a 0x1ff2026c71d0a1e)) (q (w 0xe42d24285800a 0x31fc05f8dc10ac6 0x11344c7863d0d52 0xbec0a24039858a) (w 0x52c61d8756854f 0xc4e413893a85f7 0xbee61382fb1011 0xdec1cd804d0655)))) (q (w 0x20721ccc0050462 0x21422d2c75d06a2 0x8e45c5463d84ce 0x141be832a8df7) (w 0x1c760e68daa8657 0x1d5e3f381cd0e19 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,472924145463132199),(2,1581239),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,1188999232510689289),(19,1040450275608486038),(24,972895730300936330),(28,70619618791591853543300132922932207630),(32,12987016787981905813536),(35,65289410570967669760229511),(38,9335174021313803460781),(39,114910240563337),(53,8633923006042299809964),(58,53199119357152700186869899),(60,1425454),(64,76472122120488911333630093),(67,544755278406032920444406988938),(69,673463562802440916150167601159),(75,1753121),(83,6494042137350181625991),(90,932332544376094855),(91,8080642281020750913695),(96,4624926718781908451817054773846159),(97,16711983320),(98,66498631664601462463430801),(99,12322780866295170981919),(104,37222603098597378193688949778312970376),(108,86441553765684210439553055),(109,127242468005662085500534803),(110,544757696257681158551681302668),(111,11142189231282564972561),(115,118761685672083),(119,950361788238839958),(120,64383048328715367900954771),(123,123616834470152191827386402),(124,8117409665079062012051),(128,534854175943384603354314457224),(132,19948530510337430280814598),(133,87421443301514),(134,100615582834826),(139,4482952327135928053310574505984155),(151,963870386017198219),(154,1072082975572320985181528924174),(155,616564265231213465769741877280),(158,12987070831177367224352),(192,986407080079843475),(196,8892393620597372199057),(208,1139544862318100653),(209,2170443156859309796560849583915022),(213,18136064199188363872485390),(243,1855545173246074912),(247,66496823744058005826723980),(248,9298240005718076661856),(257,1013430876934512797),(258,123708950913169),(266,91819019944070),(267,94018043199622),(268,98416089710726),(269,124804368777350),(273,122105197422654854925770786),(274,92918531571846),(275,95117554827398),(276,99515601338502),(283,1917155),(285,161630893957126),(292,70126220951342823417364654),(293,1008911880251703329),(297,7017961338679986557122570189225990),(298,8412557565311350792346),(299,126455515504777),(303,16108036313),(304,128103306305670),(306,2170465435547780508135207559380998),(309,114860719424487787185266717),(310,10994736881380184383498),(314,986391134678147211),(315,534855082268526168386226962446),(317,837765199746654346),(318,1053937981860438154),(320,1139539913106481325),(322,2031809),(323,842273747243294867),(329,7674696810111240904840),(331,708174246064032542235635736590),(334,95660800303119),(335,11142342363015744405542),(339,7969808679346279465096),(340,13355924648408021327914),(355,1139516820342284448),(358,869298093920854161),(359,37222603098597377640259602120770150536),(360,986405978688839819),(362,7084198295981418356761),(363,747778050492341194612722188326),(364,864788446912544912),(366,8707921668563799457930),(373,100067639189650),(374,932345738918355079),(376,15643361425051380760596),(378,9298023808193931870364),(381,8043618172539943247899),(384,16443482301),(387,1139547609687875765),(389,824246153520504977),(390,1080964527426838640),(392,5111761502371808746446821254316186),(393,9335065932722649694272),(394,34155069282436737415774239),(403,9335079445721024553113),(405,76473708544979550105477272),(415,9335110971468977643707),(417,56826413423925238221193367),(423,1441187618846318624),(430,123617277192009961460531234),(433,118207567044691),(435,851266649557827642),(442,8486470650642897944723),(443,9335151511563211907253),(449,1121516168412782793),(451,1117005966949605391),(454,7362824205291480153206371719323709),(459,8892357587952935330001),(460,76472860098342098593644696),(469,14499591248083033849922),(472,118210990121095),(478,179225227747334),(482,932332544376094859),(486,1035947225669755014),(487,11621863147636018077725),(491,9335174029561080512725),(496,74961665925842512922214550),(498,62871485144761566481203340),(502,20771479611373918284407259527203119136),(504,1080969473349263407),(505,1053963273782313099),(510,1121523315238314134),(511,1085492868750647441),(512,12175328519691929477130),(518,995415378242396298),(519,5132063718713820634570510279327882),(520,8154397743114857177230),(524,279803768576604364068803043350),(526,981899631557959818),(533,68915671624569631903293579),(554,626472924366146538419389079759),(556,1026944424327389391),(560,626472924366164552817562976456),(562,11585037196439035723823),(563,8043753311868605309129),(570,1753166),(575,69521278381151396816339144),(576,70730241085243671794827402),(579,1139531665762648237),(581,66497856833793073716871316),(587,1135041810701648007),(589,76171514195260714602135752),(590,3813538712263482532463274011779211),(604,30226429389155004641198104),(607,118211795427475),(608,626472621691947254046590165146),(615,1085492869622636697),(616,9335174022963675136160),(617,123708548259985),(622,842273746773524627),(628,8707921670211993297035),(630,8302021236950171861131),(643,1026944424863801489),(644,2515266406971510306941989988876316),(650,70126220951342823417389230),(662,1139540462124204220),(663,5111731788788256146312184233951377),(665,968361341193633816),(669,19647221500728248306376718),(675,1884387),(676,136355885244595),(677,29922832695026112912244742),(680,1675407238955171892),(681,279803768576604378913216659487),(683,76472860120841953781874721),(684,279806791223248854758038175773),(690,197919140020264),(695,1121530462063894697),(696,8855486620552029077654),(697,720663362091008139),(698,13355929156955920621615),(700,846779546498138282),(702,32644945174223510810738702),(704,2398346971400487747601),(706,130305953980587),(712,14905473674646081077292),(713,307042076882487431396084695084),(714,13429788193594314162220),(715,1139544862318485724),(718,1058458625931436205),(722,7600923335263932358715),(723,1080994218401956012),(724,1135037413930401964),(725,788217356233130129),(738,111234162421339913628229664),(742,9298086840439994327101),(743,1013422079767593006),(748,63145347823020697107979014712485896223),(756,8855450584058294812829),(759,9335156008563756302517),(760,1139547061341356205),(761,136355885252788),(762,76472970648196653763477643),(774,626472924403049029917168238768),(776,981871590654828571),(782,42041784819369028507202486142413168672),(783,9335079445721628532881),(784,14351864145614343323654),(785,309519165923766788923356061713),(786,14499438098204019736582),(787,117269494144196338226946082),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,309519165813032273038830600224),(792,3514655),(793,3547451),(794,8412701696994047139994),(796,3350797),(798,8634004010904221769771),(799,3514641),(800,3547409),(801,827009236169709322316370542671),(802,1950094375933706257),(803,981903480452669641),(804,136904835514480),(805,3318043),(806,3416349),(807,3023135),(811,119311441510553),(812,3547423),(813,3187015),(814,3186983),(815,3252597),(816,720663361889706131),(817,14647165200672710262850),(819,3350823),(820,1121521666105204940),(822,3350827),(823,106390084321065885076414496),(825,3481903),(827,3547439),(828,3350845),(829,3383611),(830,3416379),(831,1059696320886729280101571313679),(832,100949475383920686996774982),(833,80273610948675),(834,80273610948709),(839,4169432579004432777248),(840,58034269170230913495998497),(841,343044507239979073989135416893476788502544),(842,126453636219014),(843,1080944184179867760),(844,15052993570294320398402),(845,702641815480746012),(847,932333094467510411),(848,1013416029702013078),(850,309519165923762285324668370958),(852,3481935),(853,3514703),(855,1974486),(856,2842945),(857,27506087995559712257204238),(858,7932924197847889428614),(859,3514715),(861,1139539913039519931),(862,136349240868998),(866,3023201),(867,986403780672577675),(872,3383659),(873,3416427),(874,827016490425324027076103684110),(877,12987016787981905428497),(879,8265127720761850642528),(880,1139536064883155144),(881,1053922586415644778),(882,29319698112943136233275424),(884,3416435),(885,138555176919241),(886,2842959),(887,11585118278274758623261),(888,1008911880251736097),(889,1026919683100868776),(890,1441187618846138397),(891,8080538682834816122944),(892,3416445),(893,127558852591655),(894,37782916774043986845630496),(896,94905289007684416478355482),(898,864778000343892001),(900,8633918497494601515146),(901,194068164771872),(908,65289927066290934544212104),(910,34155069282443883503108113),(915,8043708259925788049435),(919,684627416971264024),(926,1139536065151049873),(936,1053958323832209555),(937,869298093987979421),(939,864791193677209631),(952,34156139261156903793066016),(953,34155991763778153507848224),(963,1013431425616298014),(969,34156139369260888915304480),(970,1040450275608289415),(972,100065357152390),(973,837749804301860922),(975,864771402066083904),(976,41875550224951558840868848560834469920),(978,927821796849270862),(980,117659825176744),(982,981864992377716826),(984,1008886590141939808),(985,24181431311140196295327758),(987,52591188072104872689000474),(989,184172560121888),(991,9335151511563212128460),(993,119861331779730),(994,1135006073687965820),(996,968376736504135827),(999,1040450275608486035),(1001,1040449725315375251),(1002,76473708756678421285077164),(1003,1589832797848731696),(1004,824246703410593939),(1005,564565645203929936007949082760),(1006,824246703410585742),(1007,12765561280206010277917),(1008,1139516820207960209),(1009,972895730905047175),(1027,309519165923789311319203905565),(1070,9335079445721964486801),(1109,1080969475564880044),(1110,12322934001327489499206),(1111,125359158403281),(1112,11142342353119804121105),(1113,3383583),(1114,2629919),(1115,1040450275608510671),(1116,19647258389713345988214801),(1117,10551947470165694996502),(1118,3547457),(1119,238048629882912),(1120,157784281055264),(1121,8264979067335235330075),(1122,9150593986187708997784),(1123,1026940026482163865),(1124,3383599),(1125,12986944725439260139551),(1126,1035947773545144347),(1127,927841589400035343),(1128,10551893420373096783894),(1129,1080990364070584401),(1130,8412728727936787808413),(1131,9335079442422691348680),(1132,1026937277300465809),(1133,111526358554691710335696904),(1134,309519165923712734181814820878),(1135,1441214007527989280),(1136,8855419025868775497821),(1137,2482463),(1138,8855301932278463569979),(1139,4169319980765129392145),(1140,10551947470165694996494),(1141,11142315338119512449038),(1142,1008911880251637793),(1143,1013406134097330321),(1144,968374535870169230),(1145,109962371203209),(1146,118211527385238),(1147,8486344547653704138899),(1148,14508844018487257410519054),(1149,9335106460720444039306),(1150,19647258443765338347929626),(1151,626466576730762747728709083290),(1152,8154325639884241059904),(1153,4169256920475211399182),(1154,19647258394216945615552526),(1155,1013424278857834649),(1156,309519165923789306921090285597),(1157,968361891486449817),(1158,968380033428299918),(1159,972895730502393991),(1160,117657543196806),(1161,64987179116067311202762888),(1162,3514721),(1163,2892097),(1164,1445708812874547232),(1165,29319845686888028321480733),(1166,1085491219751575712),(1167,24181431311148993462222862),(1168,1292586425543950368),(1169,309519165923766780676683456544),(1170,1932159145617358880),(1171,29319808829428677921341469),(1172,1026919682631073959),(1173,3383643),(1174,2892123),(1175,86446239720617418101612566),(1176,1292566082363932698),(1177,309519165923766794971609792538),(1178,1134987379708313724),(1179,8412728729038447321295),(1180,103366643859499),(1181,1139536065151606984),(1182,1139531664957218976),(1183,1139531116141191322),(1184,126455515504774),(1185,16980418780),(1186,15101272217),(1187,1040432131183337622),(1188,136355885293748),(1189,986376289995858059),(1190,14315123807345938333762),(1191,16980418748),(1192,12987016787981637378080),(1193,475417337985124352786172477498),(1194,1139516821147566234),(1195,1589797059895279630),(1196,986391133402873998),(1197,56825306493165181198278795),(1198,7084265876919165763648),(1199,824241204979908742),(1200,842260551895662682),(1201,788217356300238987),(1202,842269348257251467),(1203,104576031409769848825667615),(1204,932341340804694166),(1205,4169432579004432769056),(1206,19647258394225192422604814),(1207,986406526632845459),(1208,986388934446801043),(1209,3383631),(1210,2892111),(1211,3416411),(1212,2744607),(1213,24181431293125797785845777),(1214,76473192009125538680750227),(1215,1035930179346112573),(1216,1139543211641249949),(1217,2398292919958622093326),(1218,972892980448059545),(1219,557138306314228841378277933192),(1220,972895731307430035),(1221,1035930179481075739),(1222,6936818045460759527558),(1223,3481969),(1224,1135030266030686301),(1225,1135039063399211180),(1226,1441187618040840209),(1227,2398292928205429145614),(1228,986375740105891990),(1229,968361341596418201),(1230,136352328237229),(1231,8634062630277010899082),(1232,819742553893200006),(1233,7969930299079226892424),(1234,94904624852840169098043423),(1235,56524034363532247645151310),(1236,4685689757393953241241532473016346),(1237,68917073721255861844885649),(1238,128107534688406),(1239,19647258394225192691040270),(1240,1117021362932006955),(1241,932333094467477639),(1242,990912328974688403),(1243,1139513522008613021),(1244,109411771653779054783848495),(1245,139102986403949),(1246,139102985756733),(1247,1026919682631098536),(1248,1080959577744744497),(1249,1080943079768596527),(1250,14020088508102268911676),(1251,842260551895662620),(1252,8486470663288824971398),(1253,1013428127551529110),(1254,13577366650333239574576),(1255,8412728729038447386839),(1256,118211594215559),(1257,8412710711340798935190),(1258,968374537145409671),(1259,1103507267595632840),(1260,1026944424662982860),(1261,7084401006900703273116),(1262,981902930159517831),(1263,1013430876397363357),(1264,8043730777923791315082),(1265,1121521666642092236),(1266,100615380688935),(1267,136352328163480),(1268,7084387452663326171179),(1269,1139539913106366621),(1270,129758144315562),(1271,5111783786803894559283983398060176),(1272,1026944424931451080),(1273,1360181098931675150),(1274,14832787611),(1275,9187577558973267247304),(1276,8486326530506415587462),(1277,8486326528306452881555),(1278,106115020226720),(1279,119860996235419),(1280,1085492869623087313),(1281,1135044010866049236),(1282,87421711687819),(1283,123709555318944),(1284,1013416029701955726),(1285,1008911879848984609),(1286,1925334),(1287,76473450448206100000374941),(1288,123709823721632),(1289,139104060407869),(1290,24181431311140196295327761),(1291,9335061411529963667552),(1292,1013397337668722827),(1293,12987016787981636993041),(1294,76171514195260714266558664),(1295,326707630253518696933628729457309870325900),(1296,23878683284360327426474001),(1297,118211594494102),(1298,120410617782426),(1299,1026944424662892697),(1300,1013430876196315281),(1301,1013428126947156118),(1302,1121520016703504534),(1303,139104597278893),(1304,8634067138824709456076),(1305,1441220604597633053),(1306,626472923923402158253572481212),(1307,8670811987840037240971),(1308,13356005721448725102666),(1310,134702725243050),(1311,29319698112917294823981070),(1312,106114483200145),(1313,10551803340134145040406),(1314,37783101309046414865981457),(1315,515043509127709532471063355532),(1316,842273747645841542),(1317,981884781506191435),(1318,29319845736440270149648410),(1319,5132014178744612506526785484234889),(1320,102815746965565),(1321,13577312604388730871887),(1322,1040449725516931207),(1323,123708816728209),(1324,1585381974309830688),(1325,118761685926023),(1326,309517351944682983435171766286),(1327,123615100291544634567647238),(1328,1441220604597805088),(1329,8486475169637500305608),(1330,111225344855148633803726895),(1331,616567892894588977933727752392),(1332,1121520017039089872),(1333,240188176272882659873069162527),(1334,130307229155533),(1335,9298280541963484332243),(1336,75264524628598618725212360),(1337,1139544862318362829),(1338,1053937981860438159),(1339,864778000343957537),(1340,1013428677173059743),(1341,29319845686895725909377038),(1342,34155733468823776454246414),(1343,562999986770894877),(1344,37781330205425513064038426),(1345,10551893412126692425745),(1346,1135044010866090200),(1347,122407096840658888262115334),(1348,824246152782233734),(1349,34155069322960336895287313),(1350,1139540462862344379),(1351,1026944424931295389),(1352,4612208486017445355549),(1353,8412728726288929980573),(1354,102816485294234),(1355,8264843959346414444571),(1356,100067639132328),(1357,1292568831142920221),(1358,2398346963154150572054),(1359,1139531114798727325),(1360,1139544860908806301),(1361,100953275899579284265820174),(1362,1013397337870123150),(1363,968361891486376071),(1364,9335174029561348718773),(1365,29319845736440270149992480),(1366,1013428124329910414),(1367,842273196547989638),(1368,120960977551387),(1369,29319698112943136232964110),(1370,1135044011470029001),(1371,1022604971449958754996294475818),(1372,986388934379659398),(1373,202864257794080),(1374,12765709898993713274909),(1375,6715335506192367796358),(1376,118211594018951),(1377,7383693401798483610300883088785451),(1378,70427603630808318149271692),(1379,869298644146520221),(1380,972895731106177177),(1381,1139536064882999453),(1382,2744641),(1383,14020088509751939129436),(1384,981903480452710598),(1385,1558361475721682970),(1386,72543851193611650849718416),(1387,972895730301067417),(1388,7600923328665922953231),(1389,8412584596254762442891),(1390,1058466873409265803),(1391,1058466873409495179),(1392,9039945046393288827087),(1393,76473192009122789901680778),(1394,1040450275608019079),(1395,111230030769548353227325544),(1396,199027308986435),(1397,842273197286178962),(1398,29319845686869884500394006),(1399,1058449279075721355),(1400,279807093454708262015361998880),(1401,11585118260681968443421),(1402,8892357587952868188320),(1403,119861197545673),(1404,1040451375187288265),(1405,120960977158219),(1406,1116995522596659334),(1407,42041886266114129205815702812349792444),(1408,1117027412192166038),(1409,1026942225773822109),(1410,869298644482179240),(1411,194068164870176),(1412,1040450275608092807),(1413,103366643761299),(1414,34156139261164601313984526),(1415,837770147146154130),(1416,8523233532199885226119),(1417,1040433780786192519),(1418,1585386372356243488),(1419,12953419929),(1420,3579078221848289452046),(1421,1441220604597854240),(1422,9335079442422691332250),(1423,11806479192865622065184),(1424,1360178899908419598),(1425,846779545021571226),(1426,69823878784448976383066262),(1427,1040449725516800150),(1428,56825306493165181198278796),(1429,8486488680436113793171),(1430,842273197621723275),(1431,11806208973588706598929),(1432,968391031765778567),(1433,1135039063399309484),(1434,968376734960574611),(1435,292759816382890001),(1436,824246703410520199),(1437,69520097640890996886749318),(1438,981902929555538066),(1439,8855274904080005603375),(1440,1876175),(1441,69520097640890996886749327),(1442,8486470661088258408595),(1443,8265069192108837552161),(1444,1139531115805270173),(1445,100615985488010),(1446,986405979695562898),(1447,986405980031377547),(1448,824246153319137418),(1449,720663362090942603),(1450,927828394320977935),(1451,13577312602188029493265),(1452,1035933478015475745),(1453,87421443252359),(1454,1058469622188712090),(1455,1013412731167154326),(1456,69521020050158875686846614),(1457,8855274911783164182555),(1458,12987070831177165439005),(1459,12322934001327489499150),(1460,8855365002462174257199),(1461,7600923336362504347663),(1462,76471457997153916479946886),(1463,986391134678106271),(1464,15237492522483032907790),(1465,56826413423925238221193362),(1466,1058449279075737739),(1467,810742502202261534),(1469,1139547061005811892),(1470,864790096045736000),(1471,7084337941660231131200),(1472,7933045808232840503438),(1473,7084391984856363483200),(1474,9298280527668557979798),(1475,9335151509361906786461),(1476,7932924206644854997131),(1477,127558852591782),(1478,96218677321870),(1479,9335151511563211866284),(1480,537330963897019790231537418384),(1481,69521278376644494559953030),(1482,6863013050369096958087),(1483,29319845682389374684241934),(1484,12322906976431257542726),(1485,12322906976431257542670),(1486,968361891486474387),(1487,8301958174457740894356),(1488,788217355763310608),(1489,8043748781876537606279),(1490,968370137823658119),(1491,7932924197847889485967),(1492,986391685037899935),(1493,510083890325488161882828259462),(1494,119861197004935),(1495,8043753311868604825746),(1496,819734302320615439),(1497,76170628652458287555674268),(1498,198464533487622),(1499,65289927304997658451706002),(1500,1026944424327389329),(1501,65289410557456870878118033),(1502,226503757791264),(1503,616563661211475943816483684552),(1504,9187564045973885362352),(1505,1139547610761617589),(1506,8892357587952868196564),(1507,12765628834750780792858),(1508,66195625441946408410243206),(1509,990912328639144093),(1510,39881586467469552325583787078661169178),(1511,1753295),(1513,8486470661086043488339),(1514,626468388938715869480406302854),(1515,1080981022584717456),(1516,9298212975317508284491),(1517,134704805863570),(1518,941344690761965702),(1519,9335133469124001595504),(1520,7932942225441410891910),(1521,819743103783223449),(1522,1080977172481187921),(1523,869294795721678993),(1524,8412728725739174199456),(1525,34155991763780352463994912),(1526,708167596529302768272017711126),(1527,824246703410618515),(1528,13356005721448725102634),(1529,7084252339176946802713),(1530,788217906391654539),(1531,69521019991610430659412102),(1532,824246703410593945),(1533,1080987069696835665),(1534,9298023790046486437952),(1535,8412728729038313152669),(1536,56826413428426639160983694),(1537,8412557571359201657000),(1538,1008889889078911009),(1539,66496823744058005491163275),(1540,47153494035810483368894497),(1541,309519165923789313519502458912),(1542,309519165923789306371401580573),(1543,1012654900665982928595003260938),(1544,990912328102273181),(1545,68915671624569631903293594),(1546,129758143275051),(1547,9335169510015715664027),(1548,111225787599529898527817745),(1549,15200680128819680116784),(1550,810742502202212376),(1551,1053941280395296874),(1552,846779546028318867),(1553,29319845686888027516043281),(1554,927840490828922958),(1556,4421874810947566023482420779802653),(1557,1053968760601698347),(1558,8265123242997524987979),(1559,1008911880117420065),(1560,1974318),(1561,1974454),(1562,16712081601),(1563,1053944579600277547),(1564,1008905284121591904),(1566,104579684274937754108444698),(1567,10551893412126692392977),(1568,100953939941889617062133774),(1569,225322920576877649162462814222),(1570,1139516820207952017),(1571,1753274),(1572,126455918198952),(1573,16174817462),(1574,9187505493128194007185),(1575,279803768724178316658479456278),(1576,869298093987979409),(1577,11806425149670160719904),(1578,197919140020263),(1579,8265069173412978876431),(1580,824252750724522122),(1581,16107561072),(1582,1031447472856350753),(1583,856711332602670283501880361034),(1584,1013416029702013070),(1585,123315045737123898500644930),(1586,8855405529915917942896),(1587,235299850911776),(1588,106390084321065885076029457),(1589,1288112508703596570),(1590,788217906391629969),(1591,309514329630138465305336471574),(1592,21763284487978060213207046),(1593,9298239962829606625341),(1594,117570471193471488694116358),(1595,65289927264465812567769226),(1596,8412728726285708402833),(1597,1139531116678127770),(1598,8892344072205310877849),(1600,8412728728487684472985),(1601,264946977058585738679398146062),(1602,8412728728488490205391),(1603,12765583798204147130397),(1604,56826413324833400894414988),(1605,8855419025868774957083),(1606,14020088509750865256508),(1607,9187505493131415617696),(1608,9187505493131415257245),(1609,14508844018487257410486286),(1610,1589832795231215648),(1611,34155733486838174628306976),(1612,76473745632151621244133533),(1613,1585388571379499040),(1614,7600896314764337471503),(1615,235299850813472),(1616,8043708243427744768027),(1617,986402128519151755),(1618,96723363809133160428855328),(1619,8080601748622762098766),(1620,837769592356200475),(1621,2914887322415409610766),(1622,737839769391406242160554893322),(1623,1013430326440222859),(1624,100615918395422),(1625,8154420235271450837128),(1626,9298240005716868702286),(1627,1116978473857196063),(1628,7932924198398517723281),(1629,1080962878159519856),(1630,104576031436796394391986205),(1631,74960485176575464903475342),(1632,12953501849),(1633,10551803340134145040398),(1634,32342344752912628957028366),(1635,1117021362930966571),(1636,1035949424760234190),(1637,2031857),(1638,8855491099955487432747),(1639,41875550224941885146564326238527291406),(1640,111225787599529898595065903),(1641,711652310518341665),(1642,76473192153242926384005267),(1643,435805674616520401644369838214),(1644,571993284664942018605995933830),(1645,105565398573120),(1646,1013429777355890889),(1647,65289853522512868277403784),(1648,1116998271173402655),(1649,9298086840441269624910),(1650,9298239962829606887517),(1651,569518917071996022524854132870),(1652,74960485190077466081837190),(1653,76171514195249168723312784),(1654,7932924208843878195342),(1655,8855139800492855271457),(1656,1139513521471742109),(1657,264946977058585738679398121486),(1658,990912328303599755),(1659,1067474072664383642),(1660,708167595791243854139286085654),(1661,9150593986187239162008),(1662,940939013525975996096715374748),(1663,1049465170840576134),(1664,13577312604388730609711),(1665,129758144315435),(1666,123709622509772),(1667,2031823),(1668,626466576952150700410548142287),(1669,986391685037818015),(1670,702645114417717281),(1671,995411526864330902),(1672,118761685377159),(1673,7969961829224621981831),(1674,44131105699797613446176793),(1675,981903480452710471),(1676,8855419042361449373723),(1677,1013430876934234265),(1678,1013430876934512799),(1679,8855279415932480438384),(1680,8412728726288392781981),(1681,972895731106586825),(1682,1080980472493310064),(1683,954879131560116373),(1684,8634062628076712738963),(1685,5111761487560843624708091878440992),(1686,12765561280206010277919),(1687,569517707998561919610821795994),(1688,8634085138376321482785),(1689,8265123235304366096417),(1690,309519165923766788373600247825),(1691,7932924198398517813393),(1692,29319845682389375690997777),(1693,97019654687312215718232095),(1694,1035907086716248113),(1695,8855419053355559501905),(1696,109412398870107956041179215),(1697,1013428676904624273),(1698,8412728725735952588945),(1699,65289927079803932852248712),(1700,8855364983771751915550),(1701,968376734893449369),(1702,48060594291948071934803992),(1703,7600900817820719300686),(1704,7932942221043364503687),(1705,8412728726285641293969),(1706,747788326878469900157426458666),(1707,1013428676904345745),(1708,12987485171139580911648),(1709,1013430875927601309),(1710,1117015865776390177),(1711,1008906382692851745),(1712,8523422706478744264861),(1713,58034379909235001332031552),(1714,9335065932723656466633),(1715,123314123386405014953541657),(1716,264946674421302480245042307086),(1717,3407841001077535926276414782881841),(1718,1292601816894627872),(1719,9335174021314005098704),(1720,972895731307700371),(1721,95662813470735),(1722,12322785372643577421855),(1723,12986944727088460570656),(1724,14020520895449146466411),(1725,279803768244540444497489870862),(1726,1012654900665982928595003195398),(1727,68916852234211894783967389),(1728,19646778751849431402987537),(1729,8377647825138995449960361045000223),(1730,842260552030011537),(1731,6161505280986202767374),(1732,37887480728195765903539943364824760456),(1733,8855365002463449587776),(1734,8117283551094550700171),(1735,96718677764131256539545629),(1736,990912328102273183),(1737,8080610766820489085070),(1738,139104932823221),(1739,1139513521673158810),(1740,8412728728488221335697),(1741,1139534415279661201),(1742,1139534415279677597),(1743,4564076983260720467581598351704078),(1744,69520835510653945872801936),(1745,76472970648196653763518603),(1746,1139547609620979900),(1747,13577312604387119996945),(1748,127558852329543),(1750,1139534414541709485),(1751,309519165923766780675810918429),(1752,71333560175304735051579531),(1753,4665429611970039043452167667310614),(1754,9298167922280885215325),(1755,9187505472239016763564),(1756,594275899967414639512869265440),(1757,264946674421302465400494309390),(1758,38884462676264129894350790795062362126),(1759,8302003207705168330897),(1760,12322933991431280402446),(1761,15827815375332908326944),(1762,309514329630048393312789061646),(1763,626472622134709647510934610059),(1764,70730130409265238119694479),(1765,75264044954698759489904775),(1766,8855085735304879267855),(1767,309519165923789306371334471709),(1768,38884462676264130927647717288361721888),(1769,968374536809668746),(1770,4868332964279510065772491341905952),(1771,39881018525342561399556333858569052186),(1772,9298140911124588765262),(1773,8855364983772758269967),(1774,824246153520488583),(1775,7464550728467797728579036809797680),(1776,8855274878243026100282),(1777,13023910258534991126560),(1778,8276094665860160089353458796740640),(1779,13356212883732445225039),(1780,626471714997582534824546246801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521637,get4 s2521637 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521637 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fa51dcca90fdd 0x20b41f88723039a 0xebc2f987be96f3 0x70c3b54bd1875a) (w 0x11346d34c278f1a 0x278c6b98d9e9877 0x216404b88630b7a 0x28d263fc77f10c2)) (q (w 0x31fc51ac84513c6 0x89c181803698ff 0x6bc23883df07d6 0x278c29e853f03ee) (w 0x31fc6d18a35085e 0x8cc1158bdb145a 0x16841408a2f1b5a 0xc141a481471616))) (q (q (w 0xdc430d828b068a 0x11844f18c76806f 0x17ac01b817915fe 0xa045178dad0466) (w 0xa2c1a48b0b0b42 0x28c201bc3710c36 0x15241408dad1a0e 0xdc430d828b068a)) (q (w 0x17220d7ca2f006e 0xdc4334a35857a 0x1db404f81a295ff 0x21543c788751142) (w 0xf2c21585bd0b9e 0x40c0d68dd30876 0x2bfc5808a5b094e 0x14fc21f81bd035e)))) (q (q (q (w 0x15244a48bd10a7a 0x8cc1158231006e 0x16841408a2f1b5a 0x186c1458349068a) (w 0x49c08b403786e2 0x2f3c4e98d090946 0x14742418dad0466 0xdc45858349068a)) (q (w 0xdc292850f0516 0xdc28e823308b2 0x68e11989e2822f 0x23dc5ed8d0910c1) (w 0x68c11980370a1e 0x45c5bd86170b7e 0x36b42dd83710462 0x2f6c6848474835f))) (q (q (w 0x185c0d181af050e 0x8cc118811716f6 0xdc28783711b5a 0x13a416e4117885e) (w 0xdc46d6859b04e6 0x36c20d7c0370a1e 0x8cc03089e3009a 0x132143c3711b5a)) (q (w 0x23bc04282990bf6 0xd24182828702f6 0x1704610826f068a 0x36b41188b7b0c2e) (w 0xdc287852506e2 0x2c32042c117035e 0x113437187ad07f2 0x269c5d080b3058a))))) (q (q (q (q (w 0x316c600808916fe 0xd1400283050b82 0xd24585817b1616 0x19460085c082f7) (w 0xa44145817b0692 0x6bc08b80850b12 0xdc401b85250a1e 0x5ee4ec8af8810b)) (q (w 0x36b4119893b108a 0x379c1a442878a1e 0x2f1c26f81470bb6 0xfe4343892b0da2) (w 0x219443187d111be 0x13d41b88097103e 0x6bc04282870b7a 0x45e01b8005022e))) (q (q (w 0x21620d7c8bd11bd 0x45e01b850f022e 0x21408b817b1275 0xdc2878dad0466) (w 0x24ec5008bc0810b 0x16840d1804d0a3a 0x8cc01b80850be2 0x306201bc3711b5a)) (q (w 0x136416871107e2 0xf6c1ee88db0b95 0x1b6c0c180bc810b 0x45e229863f122a) (w 0x1ca43a081dd0e6d 0xa1e0ea87628347 0x95214cca8f13bd 0x176c154425584e6)))) (q (q (q (w 0xfe44bb86d309be 0xa946b1881d0ce2 0x20ac4be88310b76 0xaac4a0807904aa) (w 0x19c10b87c90472 0x2240da882704c6 0x6ec26c87e7175a 0xb76181834a8557)) (q (w 0x9dc41184c3105d 0x20841fc8d631a72 0x20ba1eec82b037a 0xbd460186e10ade) (w 0x2f241a5818f0602 0x49c0da88271b22 0xc064788069005a 0x1e7c4188cdb1b45))) (q (q (w 0x49c4138bad07ba 0x25745bf80790112 0x371a1eecba70e22 0x143c20784c1178a) (w 0x300c18c8317041a 0x20c41b38c7b06e2 0x27c21b3c32f104e 0x20bc18d820d170a)) (q (w 0x11e43cf80691b22 0x35fc5c884ab1a22 0x2ea41b3860119b6 0x2e9c172842f07ba) (w 0xb7426e830912ba 0x49c0da88f1104e 0xf76034879e86cf 0xa545c889ed1a22)))))) (q (q (q (q (q (w 0x300c13983491afe 0x6d466d82e5104e 0x49c26e8ba70612 0x16d45c9440f91e2) (w 0x2574217840f175a 0x103e09388f109ba 0x49c41082ab05b9 0xa544f642dd881e)) (q (w 0x19c034830116ea 0xb7616e840f11e2 0x1e7c17482550695 0x209c207802d05ba) (w 0x14640cd425591e2 0x12344f380ff1b96 0x372456081431722 0x8ac1448ba70f3e))) (q (q (w 0x29d417482e50676 0xaac41080b70e12 0x6d412a836700ce 0x2de413812711e2) (w 0x1cca12ac4d313e1 0x1c7a144c005064a 0x27c04887891aae 0x248c2db88968557)) (q (w 0x150c0de85b11132 0x278c28584f508b2 0x22741af88890a1a 0xb7628887670a1e) (w 0x234443081031709 0xe438f81f70f12 0x363c343868b1166 0x1d9c44e8543037a)))) (q (q (q (w 0xe644489e30556 0x142c01c83e91405 0xb7442785110a1e 0x22244f8850d13c6) (w 0x15b40de81368073 0xd7c01c8899123a 0x27c444e876713c6 0x222428785110a1a)) (q (w 0x11dc638403989ea 0x2f1c26f801b00aa 0x25cc4958b9b0862 0x7343c6401b87f2) (w 0x1dd202ac82d0e46 0x4440d941378eae 0xbfc0cc42ab814a 0x666006807301fe))) (q (q (w 0x140de82ed0495 0xbb6246814485bb 0x1e3217fc6450e3d 0x1e3a180c723011a) (w 0xe1219dc74b0392 0xfb444e42938526 0x20ec443887d1022 0x2c6c45a88ba86cf)) (q (w 0x103e0048b9487d3 0x10c65e784c30fc5 0x12cc29c82ff0d91 0x16c44698bcf0fc6) (w 0x23646c942ff8b76 0x2cc44ee88890cd2 0x16ec3f18129078e 0x16ec43082ff0152))))) (q (q (q (q (w 0x16fc03c843110fa 0x16ec41440a98b76 0x2a41e3c00505ff 0x2f3c26587e28153) (w 0x2a621880a905ba 0x1dca16ec49305d9 0x32c453b42ed857a 0x26ac2a14431800a)) (q (w 0x3384218443b8186 0x6f408d87050876 0x1453b86f1098a 0x1c1421d8ce08863) (w 0x6f453b84c50236 0x150a22cc0050de2 0x245c4a84475837a 0x2840d9448d91be))) (q (q (w 0x29a45fd449382ba 0x315415144a3887e 0x13a6261854289a7 0x1e7a286cd2314c5) (w 0x1a1434186e307da 0x1d22a4c9350d2e 0x2fba2b7c0a103ea 0x7dc63645cf83da)) (q (w 0x1a160f98bf88be3 0x1ee201dc03b0115 0x22e10882130552 0x3512108c7d70a6d) (w 0x279415242138402 0x195433e86730672 0x2fa23abc1a70ca2 0x1b6a1cbcaf5072e)))) (q (q (q (w 0x278a36dc2bf12ae 0x18da3b9c53f1452 0xeec37d46258c4a 0x1bee0b0899a8c6f) (w 0x6823d6c51b1821 0x6862d085d10bf2 0x13bc1fa84f514f5 0x326c27547b989e6)) (q (w 0x1ecc45983f50d7e 0x1ee63dc8147034e 0x186a3e8c4fb1845 0xc643ea45858b0a) (w 0x2e3c1a28a3d1806 0x236e6be8d668faf 0x2da47bc24509b9 0x1f2a05bc0051706))) (q (q (w 0x20ba3e5c0050b7a 0x143c2784917800a 0x127624e81b6923b 0x98c2788d790691) (w 0x162c51c857f07ea 0x2506261874a8aff 0x1d124abc5bd00f1 0x1e54397495d8b5e)) (q (w 0x49c4b2874511ee 0x1d1247bc9410e66 0x5b44b2c72f1612 0x1f3c1ba49a79282) (w 0x1f3e688895f0172 0x2ec4d381bb0e66 0x2ee29988f71282 0x7dc5538b350e5d))))))) (q (q (q (q (q (q (w 0x1cca05dc0bb0e06 0x2ec0b881b5024e 0x22fc3568642934f 0x6c4058873b089a) (w 0x6f40b88737057a 0x6c45f087328363 0x5c450c8703134e 0x23dc39880bb000e)) (q (w 0x2ee4ae87491282 0x1d1c2dc85b513f1 0x14f421f87710af6 0x13943ef82df09ea) (w 0x23f433d892b066a 0xb1459783510d0e 0x6f4239873f0e52 0x51c0b9815d0e06))) (q (q (w 0x23c46df81b90956 0x1cd439b8733024e 0x1d24003800d0176 0x1eea0d8c94112ba) (w 0x49c0da8643037a 0x2704226873305bf 0x2bc03287030e76 0x25040d880a10162)) (q (w 0x2be39b895d0e92 0x6d42dd81f70171 0x344425784ab16c2 0x14cc05d89410e66) (w 0x190a058c29b015e 0x1ca4597868712e6 0x1c0c39d81ed089a 0x1e42f88969036a)))) (q (q (q (w 0x25743a489410162 0x14cc05d87350e6e 0xb140dd80b1815e 0x14cc39b895d0e92) (w 0xaf405840bb815e 0x23bc0fb87310366 0x25743a480bb0e06 0x2c605785330e6e)) (q (w 0x14cc25580ed12c9 0x2be05880af1282 0x6f453b8d610a7d 0x2c605789410e86) (w 0x6402b82e30211 0x330c5798057866e 0x27ba05dc1491486 0x158c50185ff15c2))) (q (q (w 0x14f4162843f0c5e 0x1ca41098d610e06 0x1a1c459867b0176 0x1cb43a683530722) (w 0x1d244a087430e72 0x2bc395873712ba 0x2ee3a280b10e96 0x1d2416289bb0b91)) (q (w 0x10fc55d873712ba 0xe04381853d058a 0x1d243a182130a4a 0x3074058873712ba) (w 0x4264a08319061e 0x290c66180570669 0xe4434388b30cf6 0x42439483510292))))) (q (q (q (q (w 0x1d143a580b10176 0x1cdc39c872d0e66 0x15e39a80af0e56 0x24cc058c5b50e8d) (w 0x25743a485bb0e76 0x1d343a2873f09ea 0x12bc0818a9c8177 0x27c453b87450782)) (q (w 0x25043a180bb0a22 0x2ee057872b0e6e 0x1a2437c89c50161 0x1d3427a87490722) (w 0x25742888a770e8a 0x1d2a058c0af0e6e 0x147c56883e31406 0x1cfc0a58729151e))) (q (q (w 0x1cac4a087430162 0x2eda058c0bb015e 0x35843a240bb8906 0x1d34058835f0e52) (w 0x1d12058c7370e86 0x1d0c49d852102f6 0x1cba058c0b10a1e 0x16d4577890f06ea)) (q (w 0x29b42d384710b72 0x2ee410483730c36 0x2bc4ae8743190a 0x2c44a0853f0a7a) (w 0x1d2a02bc057006e 0x2c44ae874308c2 0x2be02b83b3075e 0x2bc2da83d71135)))) (q (q (q (w 0x1ccc4a0895d00ae 0xb1455d89cc80af 0x1dc415e8956815f 0x1c0c109872906be) (w 0x16d43a3858b015e 0x14fc21f81bd0e8a 0x1d2439b87430a7a 0x2c402b874d12ba)) (q (w 0x2a8c61f40579282 0x359423840af811e 0x1cca058c42319d6 0x2532084c057000a) (w 0x6620bdc4f709f2 0x6660ae8d8d0932 0x6c659c8bef1a99 0x169e0af83731645))) (q (q (w 0xe2c0d181b10e65 0x6f4602874119a6 0x1c3404787ea8347 0x17c635684348363) (w 0x330a2d4c5a90ba1 0xda403547299262 0x134442e87728e5b 0x5f4630472f840e)) (q (w 0xb8419a47319412 0x2f9c5d842e186aa 0x1f9a1aac0050fd6 0x1ce63bc881f08b2) (w 0x1cda3a0c7cb1051 0x72438141a38346 0x73439547038e0e 0x3102381c70303be)))))) (q (q (q (q (q (w 0xd4c19a41b18362 0x3734429433582ae 0x1ff418f83548e0f 0x9542834355800a) (w 0x1d1e472881484ab 0x21f216ac1e305a9 0x1f0c4e8474b8b7a 0x2400380350062)) (q (w 0x2b52018cba502ea 0x5d42df85b30012 0x4940dc81f7174a 0x28b43fe474d8166) (w 0x1f5a3a6c1250e9a 0xdc19e8341129e 0x16cc5d2874d13aa 0x17fc196474d8b72))) (q (q (w 0x125c5c685711722 0x2e944ea82f30682 0x7e42de85b31aa2 0x4940dc81f7155a) (w 0x1fda3a6c74d0166 0x1d363a687cb8b7a 0x1f2c002831b0419 0x2cc09281b91aa2)) (q (w 0x1d362de889b0e9a 0x27541798341197d 0x7d42d58ba50ffa 0x2cc09281b90e9a) (w 0xabc1648c4885e7 0x275418c830f0682 0xc43a682f30f96 0xc60598ba50b7a)))) (q (q (q (w 0xc40b681710d29 0x1ad43cc40b38b7a 0x1f2c15684dc85e7 0xc4179811f0376) (w 0x2e2459640318166 0x3a018c0310166 0x2c92059c2cb0592 0x1bba156c16f08fa)) (q (w 0x258c10a42cb879e 0x167c2f74215974a 0xd0611a861b0c32 0x1fda1e7c5a3170d) (w 0xf3c3aa45ef800a 0x1a043f546ef9532 0x1e62340c7f90ff6 0x1d365ce8a05154e))) (q (q (w 0x2afa3ebc2890ff9 0x1f7e5028b5b0216 0x2fc242ec9f50959 0xd3447bc5d31272) (w 0x16d43fc89c5159e 0x1ffc3fb85af0ff6 0x1b0437c86bf0da2 0x132c39981d70a6a)) (q (w 0x1fc425984f50eaa 0xa7415449318986 0xf542ed85bd17d6 0x31041fc801b1556) (w 0x1fa43cb87f90d02 0x14d435f86d112e6 0x1fac22484b30fee 0xc8c3f3401b8ff6))))) (q (q (q (q (w 0x167403c8a99192e 0x1fec3f5801b0b72 0x1fbc3fb85af0b76 0x75c49885171786) (w 0x1ccc214841f0fe2 0x13d426586690986 0xa763fe87550fea 0x2a3420fc5a300d5)) (q (w 0x107c30d442986d2 0x1aec18389b505d6 0x1fda20fc7f50cd2 0x24c63f587978b76) (w 0x167c30787fb0c3a 0xf241208b8a8c1f 0x183c30a85f70fee 0x1f9c20f83711532))) (q (q (w 0x1aec17587990852 0x1e425989b519ea 0x19a418384c30fe2 0x16bc3fd42418fea) (w 0xda43f38c53060f 0x14d436488bd069a 0x167c2dd801a883f 0x1fdc20f861b0b32)) (q (w 0x12cc12087ef09fa 0x19a43e58079053a 0x130c3f881d70fea 0x6e3aa84cb0e66) (w 0x16d43fc88f7159d 0xc1c3fb42418fee 0x1f9c1918b04853b 0x1be414e8d8f0482)))) (q (q (q (w 0x1afc36088bd0da2 0x1ffc2828b650d92 0x1ccc3f881d70036 0x1d5425984cb0986) (w 0x6e3fe87cb00f2 0x33ea120c4c30ff9 0x26f42ba441f875a 0x186a214c6d1156e)) (q (w 0xce41a6814719ee 0x18cc21485dd0666 0x1fac4a886c90d7e 0x16f403c85bb186e) (w 0x1f9425987f50dc2 0x201a199c7f90fee 0x12cc19987ff06b2 0x1fc40eb801b0fca))) (q (q (w 0x1fd433487550482 0xcce3fc87fd098e 0x1fbc2ac85bb0fd5 0x1fe42d787fb0666) (w 0x1fc40eb801b0fca 0x16d43fb87550482 0x195c399401b8fee 0x1cf4386401b8036)) (q (w 0x6e00d87ec8483 0xcce3fe84c30fd9 0xd661dc842701b9 0x126409780c1010d) (w 0x6d41ac83b30976 0x14446ad8541154a 0x1f9a043c1ed02c2 0x72c0e88733064a)))))))) (q (q (q (q (q (q (q (w 0xc8c5638c50825f 0x72c0f187750fce 0x149c2338aca8853 0x1fc40e287550a36) (w 0x119e3ba87f5115e 0x6f4233873d0aad 0x38c08044678fea 0xf7c1f589130952)) (q (w 0x22bc6ce893b0a3a 0x21745f140e3822a 0x4543fa88af07be 0x13c48687e68933) (w 0x1d5465981dd04ba 0x1fc424c8acb0772 0x6f4233811501c6 0x1fc2071c4230fea))) (q (q (w 0x2b2c49d875503ae 0xc7c3fe44678fea 0xe6c254cbe70933 0x1f9c386875506fa) (w 0x6f40f181e103ae 0x1dd400d8d568a3b 0x1d540e981bf0e1a 0x119c28e87f10a4a)) (q (w 0x311458b44678e66 0x90612087f08a3b 0x149e3fa81dd03b2 0x1fd40e281c10481) (w 0x1fc42908be88483 0x147438680e303b6 0x1f9c12087750fda 0x119c0de87f50a4e)))) (q (q (q (w 0x155e66087e681c7 0x14943f8846703ca 0x1e622cfc0e30eaa 0x132438c84930762) (w 0x42a025c04b022a 0x12c3f64493940a 0x2c5a025c7f51596 0x12c6af87e71482)) (q (w 0x1d54292859f0e1a 0x12e0de846701c6 0x38e3ba812f0ff9 0x1f7c3fa873d0fe2) (w 0x14743ba412f837a 0x1d5429382410fce 0x6c30f412f825e 0x6fc0eb87750fe2))) (q (q (w 0x4bc39987f50eaa 0x2f9c17e86188483 0x366a233c37d18a2 0x1f9c0f187f10666) (w 0x4bc399804b08ce 0x37a430c44678482 0x1fc43f38a5706fa 0x119c3ba81cb0392)) (q (w 0x1fd409787330482 0x2e7a097c04b037a 0x1fc429f8a270282 0x71c0e7837d0e66) (w 0x6f43fa8775026e 0x72e097870d0096 0x17ec17e81410655 0xdf41018619173e))))) (q (q (q (q (w 0xc742f986ee8483 0x9640bf87330512 0x1fc2144c3b3075a 0x6f414481e10482) (w 0x1d4c097870d0096 0x1862120c1cb06fa 0xdf4508820313ae 0x1ccc49e8b168513)) (q (w 0x90414487f103c2 0x1c3402581bd0fea 0xccc6ce4241825e 0x9043f381e50fe2) (w 0x72e097870d0396 0x346a120cd690ff1 0x1ccc3ba87f10036 0x1d540e981c103b6))) (q (q (w 0x12c097870d0396 0x4be1998a788097 0x1c3423183330a89 0x6f409787750382) (w 0x75c3eb41cb8eaa 0x72c144c7f10eaa 0x1fc43b987fc8397 0x1fd4660873303ae)) (q (w 0x346a0ebc755037a 0x76c39987f1144e 0x1fd40eb870d03a6 0x1c320e5c1cb0eaa) (w 0x70439987f10a0e 0x72c3ba81bf038a 0xa220e0c7550fea 0x47c21d412f825e)))) (q (q (q (w 0x1cc405287990fda 0x2c1454c89f10ade 0x323c4f1832308d2 0x330414481c10fea) (w 0x31440de89fd025e 0x1f5a097c4a90ffa 0x1d54097870d03a6 0x1d540df87d6825f)) (q (w 0x2612097c12f0eea 0x141c4a28bb3091e 0x1dd40ea873304aa 0x1c340de804b0386) (w 0x1f9c0ee87f103b2 0x4be3fa8755025e 0x1e620dfc8c70fd9 0x1e620e0c0a1014a))) (q (q (w 0x19407281c38056 0x75e62687fc8397 0xccc6af42899abe 0x2b1c6c4819c8657) (w 0x1fd418e832117ce 0x50409f812f037a 0x32c1ff88aa88cf 0xbe414944698192)) (q (w 0x56c0d98b290182 0xcac0a0813f1b0a 0x4bc02581bd0fea 0xbe454c40c18fce) (w 0x34c0ce829384b2 0x31345dc8523133a 0xecc09781bd0fea 0x22bc14680c48657)))))) (q (q (q (q (q (w 0x70406480cb08d2 0x3041958d5f0b56 0x4bc0de87f50766 0x6fc3f38141027e) (w 0x1fc0df40c18fea 0x30609787f50182 0x30458b807d08cd 0xaac3cc40c1825e)) (q (w 0x42c0a280f50316 0x4bc03980c1037a 0x1f458b87e70512 0x31609781bd0fea) (w 0x9640b381c30191 0x39417c8a99070a 0x147c4ce8195033a 0x12c0de87f5189a))) (q (q (w 0x124c6af413f825e 0x314097838b027e 0x72c0c9413f8276 0xc845f38ac70192) (w 0x4ec09781bd063a 0x267414980d28283 0x3946268bb91652 0x1fd408587991abe)) (q (w 0x4fc09d812f037a 0x62e06281410fce 0xac0c580a10511 0x1f9c09781bd0fea) (w 0x11a20c5c0c50282 0x26845fa8b29051a 0x2ee46af810b0222 0x4fc0c580c90196)))) (q (q (q (w 0x1fd409d81410fce 0x326062812f037a 0x32c5dc81b91abd 0x51407e80c50fea) (w 0x4bc06081bd0192 0xca412c80d28223 0x7046af8c4d1772 0x3143fa838b0222)) (q (w 0x51407a80fd054e 0x4bc06081bd0192 0x268433040c18aae 0xc943f38d5f0382) (w 0x10c09781bd0ffa 0x6f43fa81d70182 0x6f40eb40c5825e 0x6da064c7f5025e))) (q (q (w 0x2b1c3f38d5f1342 0x124021812f037a 0x34e06480c50182 0x6cc09c895b0215) (w 0x10c09781bd1342 0x38c06980c50182 0x1fc2060c0c90fe2 0x1d4c3ba81cf1902)) (q (w 0xde40ce828f0106 0x4bc0de87f5162e 0x346a041c0c10e1a 0x3160f287f10666) (w 0x1c3404187e7026e 0x244c3f640838182 0x1fc4547890707d6 0x1fd43f3813703ca))))) (q (q (q (q (w 0x304386812f037a 0x2f8a041ccc10106 0x3143f340c982ba 0x42c0da818d1982) (w 0x20c060870d037a 0x4bc0de80c9025e 0x20c66081368107 0x1bac69040838182)) (q (w 0xccc3fa85430183 0x1ff40de804b025e 0x2f9c21487fc818b 0x78c0f087e70e1a) (w 0x1ccc09780c50fe2 0xccc6a940c58106 0x78c3ba870d0fe2 0x4bc3fa81c903be))) (q (q (w 0x1f9a041c0830e66 0x20e06280830932 0x1fd4199820118f1 0xccc6ce80c0818b) (w 0x1fd40f687fd1922 0xb142b1868e8193 0x321424887fb0bfe 0x20c3fa88b70b5e)) (q (w 0x2ba069ca69087e 0x2b9a071c8b312e6 0x1fea085c5630ace 0x265416287c70b66) (w 0x1fac0718687072a 0x80c21f87e701a6 0x3146b08a690e1a 0x20c3fa87fd0fda)))) (q (q (q (w 0x1fdc19980c90eea 0x32637c8606818b 0x11ac0c440d38d12 0x2602097c56d0223) (w 0x1684119812f1596 0x4e654b886a826f 0x1e7a025c0050095 0x4ee5ce8a05154e)) (q (w 0x32c1f283ef094d 0x208c09d82d4827f 0x14940de824b0346 0x34dc041413b812e) (w 0x12c125813b180a 0x4ee0de8525012e 0x208a0a0c1e3050d 0x5060d1814117e6))) (q (q (w 0x355c4f189d910cd 0x1cdc18981d30e22 0x148453b88270eb2 0x1d920c4c13b0282) (w 0x25a0c5c74303aa 0x34340c5861f13b2 0x29dc0a085210312 0x1fb2025c04b0276)) (q (w 0x4ee3fa87fd0cd2 0x1dd44678147147d 0x1fd40418b490c6a 0x25446f187e68313) (w 0x186c3fd834d06fa 0x14a404184210b5e 0x63622483068317 0x1e5c3f5818b0312))))))) (q (q (q (q (q (q (w 0x1fc400d84b30fee 0x1f1c09d83ad0666 0x25d462041898ffe 0x1fac22580910a72) (w 0x1f1c04187f70b76 0x286c2d687fa833b 0xaec1c9868d122a 0x186c1a6837d0fce)) (q (w 0x67429480830b32 0xa720cec7ff0f8e 0x24c419987f10892 0x62c13d89ec837f) (w 0x14a43e3859913d6 0x11941a68c5e8317 0xfe415485dd0bb6 0x6640c587f9186e))) (q (q (w 0x1fac06c877503d2 0x18cc49586d10f2e 0x1b2435f87f70cb2 0x1c3403f81bf0a72) (w 0x1fbc3fe84cb033a 0x20c25987e50312 0x14a43e383330fe2 0x1fb409d801b0ffe)) (q (w 0x6242fd8aa08313 0x4ec3ff801b0a52 0x7fc1cd413b8ffa 0x1fda0c4c323158e) (w 0x624386418b8b6a 0x334415882bf0fce 0x1b0c3fc898f139a 0x1fac22489510316)))) (q (q (q (w 0x20c259829d0f2e 0x1f1c19987f10036 0x4ee3e587fd0276 0xe520c4c18d0fd5) (w 0x17ec4a4418d858a 0x676604879e8333 0x4c3d881e50f3d 0x224c68280c2837f)) (q (w 0x8d411787a9076a 0x131456441c38466 0x8bc11a8c488393 0x31220e5c5bd0466) (w 0x8d4119822f0b5e 0x75e094840e839f 0x27720f0c4f50081 0x12c64b41e58252))) (q (q (w 0x224c5a0831b109a 0x8d41178b7d0fea 0x223c0e1887b0466 0x250c03c84f5039e) (w 0x12c2de8c488097 0x12e119822f046a 0x213434681e31b85 0x16ec259838f0e86)) (q (w 0x224c4448a030636 0xedc03c82bd0fea 0x223c0e1887b0aaa 0x12c3e28353039e) (w 0x8cc11a822f16fa 0x1d92025c1cb101e 0x77462e87431a96 0x8d41178b7d03c6))))) (q (q (q (q (w 0x12c0e1887b0466 0xd344a788948097 0x22f44c78c5319a2 0x12cc4a886c90d86) (w 0x16d4445804b0186 0x22242dd884d0892 0x70c43d889310be 0x8cc11a822f16fa)) (q (w 0x72c03c81cf111e 0x12c00287f48097 0x8942dd8c488097 0x1ec2061c2270452) (w 0x16ec3c441c38d22 0x73e5a784848397 0x7fe05188d90879 0x116c24889f71135))) (q (q (w 0x16c421e85bb11b2 0x28c06142038096 0x12843f180e90406 0x20442db8c2a8407) (w 0x1e7c59b8012845f 0x2cdc38f4233800a 0x20a42dd81cb0206 0x80c2dd85bf00f2)) (q (w 0x144144203800a 0xd246158810846b 0x1c7c2c08d81069a 0x1bc03682350e06) (w 0x16ec2db80790466 0x72c07481030b7e 0x80c08d84a10fc6 0x1f8c07480c280db)))) (q (q (q (w 0x2f6c4fb40c38942 0x72e2dd85b10c8e 0x33412e864700a1 0x10e40e589e71156) (w 0x1f8c00285bf0b62 0x3a403184090146 0x30c036811b0942 0x2a444d406d8406)) (q (w 0x43403680e9025a 0x12c0ff40a38b76 0x4360e78c468187 0x1b603680e90146) (w 0x1b425280e90219 0x4360fd8c068147 0x2442096c9c10725 0x1b425280330146))) (q (q (w 0x2d2a019c79701d2 0x49c0748c47039e 0x242441840338066 0x208c415882d1002) (w 0x1b14634406d8eb2 0xcc3cb40a3939a 0x28e22980a28067 0x2b6a074c04b1525)) (q (w 0x12c10941cb8096 0x7ee02583b8839f 0x231a0ffc04b1275 0x12c37042038096) (w 0x8ce0258a008427 0x4213dc04b14cd 0x12c00740118096 0x2e025800a801f)))))) (q (q (q (q (q (w 0x1182143c04b0cd1 0x12c57a42898096 0xa4e0258b02851f 0x2b2a14ec04b09a1) (w 0x12c37942ab8096 0xbe602588d685ab 0x2c92183c04b1639 0x12c5dc43138096)) (q (w 0xc860258bc4863b 0x300a195c04b126d 0x12c60943798096 0xe1602589d286fb) (w 0x26fa1c5c04b1921 0x12c31a438f8096 0xede02585f4876b 0x27c21dcc04b11fd))) (q (q (w 0x12c5ff43ef8096 0x10860258a8e881f 0x36221ffc04b07fd 0x12c30f44298096) (w 0x10f60258d988873 0x35fa22dc04b14e1 0x12c6d144618096 0x11a602584ce88cf)) (q (w 0xc9a235c04b17d1 0x12c5df43278096 0x10ae025842a890b 0x24a2249c04b1b6d) (w 0x12c22a44998096 0x128602584c088ab 0x283a254c04b1b95 0x12c46a44c18096)))) (q (q (q (w 0x1346025852e899f 0x3212283c04b1899 0x12c14c451d8096 0xe5e02583968533) (w 0x952293c04b0e5d 0x12c6b042558096 0x2ce02580b28a53 0x293a156c04b0559)) (q (w 0x12c1ac452f8096 0x21e025808686b3 0x1f6a060c04b0181 0x12c4e745558096) (w 0xf3624f83cc8097 0x2f40d3818300e1 0x134a038c63f0c62 0x18e436680710cea))) (q (q (w 0x163c2c686990756 0x12242e485cb0a9e 0x5a038c2bf010a 0x83c00e80d50c4a) (w 0xa8c0d481a7017e 0x19dc32c8641026a 0x286c29b80710dce 0x199411d4017857e)) (q (w 0x7406a824f0c52 0x6a40d380bf041e 0x19dc32c86410546 0x5e15f80170d92) (w 0x255440d8a5118a5 0x160c13182671006 0x28e40d38843028e 0x232436986310d0e))))) (q (q (q (q (w 0xe8c1cf86710cea 0xb5418c884080e3 0xd241a58a9506e2 0x2a442041358fd2) (w 0x5e434187e91066 0xe7c272883702ee 0x19444bb8cab0742 0x23ac4018147034e)) (q (w 0x23ac401813500e2 0x4d603882a104c6 0x1b4436e80030b8d 0x4d4421858b1472) (w 0xe8c1cf80710546 0x1c61d483a5074e 0x9e45b8033004d 0x144c14441358986))) (q (q (w 0x140c6881a8307 0x10dc35688bd0fd2 0x17820c6c39f073a 0xd3c198865f0aa2) (w 0x33c42ca88030db2 0x2ba42c1826304fe 0xe8c1cf883709ca 0x206c1d483a1074e)) (q (w 0x20f430087e9000a 0x83c2d78ce6841f 0x1fa40c6883f0b5a 0x25dc35688bd085e) (w 0x10dc35386e90da6 0xb7a0c6c39f073a 0x1a0c5c487cd0576 0x210c27d883708fa)))) (q (q (q (w 0x12cc2558d11031a 0x112c5cb86e509ea 0x2240de81e90e26 0xe7c1ce88f1036a) (w 0x1fa409380051036 0x2c3c5d18682831b 0x5840af815d02b6 0x6360c687e9024e)) (q (w 0x20cc107c5bb1075 0x63641c8835031a 0xe7445682bd0f75 0x1fa4002881b073e) (w 0x20fa127c0310f9a 0x93e127827f8b5e 0x20fc4568acd0721 0x93c40183510b5e))) (q (q (w 0x20d41cf839d1066 0x6343ad81dd1076 0x20e43f480051036 0x20fa0c6c83b0b76) (w 0x1ab445f82bd0b5a 0x7441cf839d018e 0x1440d818d0ef6 0x20ca127c7e91072)) (q (w 0x93e41d824f0b76 0xb5645f82bd04fd 0x1dec0e882bd00e1 0x1fa4002881b031a) (w 0x20cc04f827f1072 0x1dec127883d041e 0x1f32038c83b031a 0x1c641d80710b7a))))))))) (q (q (q (q (q (q (q (q (w 0x1fa400282d51035 0xe7c1ce84370d5a 0x6e40938834831b 0x2443bd871303ee) (w 0x1c40c68089013e 0x130c420418d8fd2 0x6344198835004e 0x10ec389418d80e2)) (q (w 0x1d6c21881d9024e 0x206c261853f0a52 0x1c40de87e9000a 0x1f3441a818d1082) (w 0x1c641d85bd1076 0x55604a8155034d 0x6360388105181d 0xc2c6ee8a050f3d))) (q (q (w 0xf5402e8c7083b3 0x29f451f80d5003e 0x112404f85530832 0xa3416d405d80e2) (w 0xc64005420f948e 0x29e16480a6849f 0xc4213fc8c1034d 0xb2613c840b0b5a)) (q (w 0x2d1423e81210625 0x11e466484ee85ab 0xb7e23c81fa85b7 0x494188c0a50375) (w 0x11e418e433182ea 0xe7618e853c869f 0x92c53b81cf0e05 0x3c623d80f0873f)))) (q (q (q (w 0xe121d0c1e91a6d 0xf821d1c52b091e 0x1de21d2c4ab092a 0x1c0c39b8711038e) (w 0x241858baa838f 0x56e08e815b001a 0x1fea127c30f049d 0x351a1d3c8a50636)) (q (w 0x97626281fd04ba 0x1a1c3b58a33114d 0xea63c681a71166 0x16414186290b21) (w 0x182c06b8019082e 0x69455e84e3030e 0x22cc495864d0df2 0x1c427f86870d12))) (q (q (w 0x31cc1d48a330033 0x1e342bb87bd114e 0x1bd202cc8730ed6 0x251c3db40d7917a) (w 0x14d467282f907ea 0x1441680d70d92 0x3ac07281470ff6 0x7140bb881501da)) (q (w 0x5bc3c681650ed6 0x12cc44c87d310a6 0x12c42558a230776 0x229206bc0ed01ca) (w 0x3b406b8881145a 0xc4a06bc0e510ca 0x1fec432847d18ca 0x35e44c80d7001a))))) (q (q (q (q (w 0x3964298b9b113d 0x5964708cef0a69 0x5be27d89191635 0x229a0c3c5bb1131) (w 0x32ec1438199079e 0xc3c18c84ab02de 0x22641fe824501de 0x35c439815b114a)) (q (w 0x14416811d065e 0x2fec44081bd0ff6 0x21940c381e903da 0x5bc5ce886482df) (w 0x5941b18c8682df 0x1dac439888110ca 0x26a405c88f0838b 0x24255889901da))) (q (q (w 0xcbc3a38187001a 0x1441681d5029a 0x47443987490ed6 0x53606b83a702de) (w 0x534141c4c31149 0x319c35b8915038a 0x20b40ea832f0e8e 0x4743a4876b000a)) (q (w 0x53606b83a702de 0x2192189cccd1441 0x28b4432414d829a 0x7dc3ec80ed114a) (w 0x1adc48a81c5029a 0x20b43a381d518ce 0xe9c3a48005023a 0x35c0b7876b065e)))) (q (q (q (w 0xd344c6414d8ff6 0x20540b6800d0012 0xfec656416f829a 0x12cc6b382770cda) (w 0x245415281651aee 0xe44343868d1192 0x2b4470885302de 0x265c1f882b30616)) (q (w 0x143e480b70472 0x1e40de80890ff6 0x47c0188b350376 0x35c439888d0012) (w 0x20540b683a70e92 0x21940388881029a 0x229426187ce82cb 0x2cd43fd81bb03ee))) (q (q (w 0x34432811f0062 0x5940a6881502da 0x1c8c45c8078829b 0x219463281cf1352) (w 0x5343c6800d1132 0x34641a98005105a 0x35c0a6878d102a 0x65a0b2c005105a)) (q (w 0x3d40fe830d06de 0x3041c5416f82c6 0x30607c832d0986 0x8044e08301132d) (w 0x8fc294816f0182 0x31943e489f90472 0xba462d807910ca 0x34004860102ca)))))) (q (q (q (q (q (w 0x306002882d029a 0x34004816316d9 0x2704180827e81f3 0x20b42de878d00f2) (w 0x5343c68d19000a 0x229c07c889901ae 0x30643281cf0182 0x1540de85071149)) (q (w 0x1fec0a680050182 0xdd42dd87a080ab 0x322c62d805900f2 0x20b461380d70f1a) (w 0x2c6a02cc14d000a 0x322c3de83a90032 0x31cc0a68c270f1a 0x21cc4538005105a))) (q (q (w 0x226200cc76b01ae 0x6461480791352 0x16440a818710a6 0x322c3b5800d18ca) (w 0x53461380d70f1a 0x20b402a8c73114e 0x6643287fb000a 0x16623585210a81)) (q (w 0x2262060c28310c9 0x219406b81ff15f2 0x35c41ce80198032 0x3e643287fb0182) (w 0x30410480190a7d 0x1fec0028055029a 0x10fc4bd40c181f2 0xeec28e853d10a6)))) (q (q (q (w 0x131451584bf0032 0x319407c87230182 0x144168c2710ca 0x154645800d0ff6) (w 0x6606b814d0f1a 0x1561fc8ac30551 0x18a2060c07104c9 0x1c431540f980e2)) (q (w 0x5be038850882cb 0x25320c3c0710cc5 0x1c434c419780e2 0x7f603883aa838b) (w 0x2a1a11fc0710c41 0x1c452f426580e2 0xaa60388c628507 0x31d2180c07107d9))) (q (q (w 0x1c42c9430b80e2 0xd8e0388d66861b 0x12e21c5c0711b05 0x1c46f2439d80e2) (w 0x5ee038817a874f 0x5a1d4c07111b5 0xbf40cc401780e2 0x6660028ac680e3)) (q (w 0x116217dc19f05f5 0x140ec42fd833e 0xeae0028ce883b3 0x45a1e7c45d08a9) (w 0x3424e411783b6 0xf860cf8dd683b7 0x5cc651803309e5 0x23400b43ed8812))))) (q (q (q (q (w 0x1c4441587791046 0xfee2df8078802f 0x204444e82bd1501 0x51c2dd8899045e) (w 0xbfc2df80790b62 0x81453b422f800a 0x5cc11786f10e0a 0x4d46234205800a)) (q (w 0x1dac29d8722845f 0x2cea17fc82d102a 0x1c27984178066 0x16ec20cc409001a) (w 0x8162df8205085f 0x16fc2dd81690831 0x114c4114205840a 0x227200bc711002e))) (q (q (w 0x226403c80171246 0x226a00bc8ed112e 0xd341a482710926 0x5e0028053002e) (w 0xefc1e6849b1135 0x27e427a80170186 0x5e2dd8033000e 0x5a061c9cb07dd)) (q (w 0xb2423c83ed0b62 0xcc06185bb0a8e 0x5e420484f10d8e 0x5e2df8205169e) (w 0x16ec25782871135 0x24fc63d80330772 0x10245a781790d8e 0x30e2178033802e)))) (q (q (q (w 0xefc20883e7094d 0x13aa102c9f50426 0x1c2dd8205082e 0xcc00b8409001a) (w 0xcc62380c300ca 0x37a00bc7970b7e 0x4a458740338576 0x37e08189048187)) (q (w 0x20c2102c9e91055 0x1ee20e8c79103a2 0x248447442c98892 0x47c15643b989f6) (w 0xdfc1558340855b 0xf36228817a8683 0xea433c821f06c1 0x41c27d84f906c6))) (q (q (w 0xfdc32d8196843f 0x25cc21a8433077a 0xb0410f85370d7e 0x6a408383950722) (w 0x22f432c815511d2 0x112458c84b7096a 0x15941868a52832f 0x22cc5de82c30582)) (q (w 0x13ec26d86cd034e 0x2e6c6bb853703fa 0x1ab436486e70866 0x112425b84b5032e) (w 0x2e6418685c8832f 0x87e45f86ad0dce 0x5442e5864f0349 0x8840c681650aca))))))) (q (q (q (q (q (q (w 0x1b341de821f043a 0x5ec1b181fd0cb6 0x12dc25a84fb09f2 0x65c04d80950892) (w 0x14dc4968252843b 0x3cc06d8652843f 0x5540c681a481b7 0x55618d874481e7)) (q (w 0x69636a8d3f0869 0xc3641081571001 0xa9a1b0c0050105 0x35721f3c1190086) (w 0xc6c04143ed8996 0x103c06e43f79aba 0x74c39240dd8976 0x337c25544098eda))) (q (q (w 0x46402341018202 0xf040fd40478992 0x105e20383b48823 0x2eb220cc4c5130d) (w 0x29461781251332 0x8c20c842f86c2 0x10660de8125036a 0x106415384c5085d)) (q (w 0x6e40118125037a 0x342a011c125037a 0x2c4c0da8309067a 0x6f459e8083048e) (w 0xa9e1e481250012 0x4942568d0f0a7d 0x1064261889a8833 0x6f4052802f1416)))) (q (q (q (w 0x8e153802306c2 0x343438881d30eb1 0x6f401181b8854f 0xec41494023824a) (w 0x8c1b0824b0de2 0x106402585428833 0x73c0e34419837a 0x131421bca77085f)) (q (w 0xd840de84190a8a 0xfb412544198046 0xd84011841908a7 0x2c1e189a288ab) (w 0x2e03f807d03f6 0x2c22ccd110195 0x11541f3814501fa 0x1bc447681190086))) (q (q (w 0xd840de84190496 0x10c22c44198046 0xec42104455837a 0x6f422a88ed0a8a) (w 0x11621d8c02306c2 0x71c2a28421008a 0xd840de83b10496 0x243c05d40458046)) (q (w 0x92c2a2851f0842 0x8c0048361037a 0x64402340bb8832 0x2a023c5450842) (w 0x10c1f3814501fa 0x2ec08c804711da 0x8c1b081bd008a 0x46402181008017))))) (q (q (q (q (w 0x6f40058a770e0a 0x2e011800906c2 0x2eb2022cb5910f9 0x6f402180cb0832) (w 0x23b4378820300fe 0x8c00584c506c2 0x2c21b824a8017 0x14fa005c02306c2)) (q (w 0x23b438284c50842 0x8c1b081bd038e 0x12ba023c00b07d6 0x10c125831d0976) (w 0xd840148025008e 0x226a012c00b0046 0x4a43fe402995ca 0x141c18e84bb0052))) (q (q (w 0xd840de8a77038e 0x344a005c00b0046 0x14fc28884210906 0x4640a2800901fa) (w 0x940de800b098a 0x2c08c84c50202 0x2e0128009037a 0x92c08c8ae50089)) (q (w 0xfb41b080230016 0xd84011800b0496 0xd841fb824a8017 0x960e888848047) (w 0x14440de84c50a7d 0x8c1b0842f0046 0x29dc12a87048053 0x8e011802906c2)))) (q (q (q (w 0xa628880870a7d 0xcac18e80b10811 0x281c2a1850b072e 0x10e08481bd0a7e) (w 0x10f42768d0d0f3d 0x10c25d8d050096 0x49c014896f0016 0xd840de81b5022a)) (q (w 0x10e55c80828053 0x10a014c00b0052 0x14cc0da40438016 0x25bc005869b03aa) (w 0x252c6864047837a 0x11e0de80471216 0x4240e9894b0e21 0x11c3ac879f1216))) (q (q (w 0x6f44b7800b06c2 0x356c1ac8298808f 0x10c023890b0a22 0xa60de802908f2) (w 0x78c0d185331331 0x2c1b087b10f3e 0x8c01481bd12de 0x6f44a58a0a8087)) (q (w 0xa41b080430df6 0x6743d840438046 0x30bc08a81b30142 0x2c1b080430282) (w 0x8c01481bd12de 0x5840ce86de8087 0x25bc014804302e6 0x2c1b081bd0046)))))) (q (q (q (q (q (w 0x20bc0ee876c8047 0x5f40768ac90996 0xa61b081410046 0xa456484cb1105) (w 0x504011817d01da 0x4540de81b506c2 0x6e2014c3610282 0x30bc08a80290142)) (q (w 0xa61b081bd0282 0x10e01483a10105 0x32c067825b00a1 0x6fc0de8b9c808f) (w 0x6f42b983610016 0x10c1b08a0b022a 0x2bdc21040298052 0x7ea021cd050a7e))) (q (q (w 0x4540e488f5091e 0x21e15381088097 0x14fc1b080430096 0x11aa025c1bd1a0a) (w 0x1ec06e40bb837a 0x1e7a03dc4c502ba 0x13144a0807b1a2a 0x6f42918b9d0a8a)) (q (w 0x21a03dc00b06c2 0x1944f0408786c2 0x4540e48aad036a 0x32e0de8087810e) (w 0x1ee065807b0175 0x266c556804f130d 0x77c02b8533098a 0x1e7c0098229044a)))) (q (q (q (w 0x6f45ce800b06c2 0x266c1478a1e809f 0x2ec291804a8177 0x57434f8b5300be) (w 0x21c03d81bd009e 0x12e0148023037a 0x12465c82290651 0xc7456482dd08f6)) (q (w 0x6f421d800b06c2 0x722027c115098a 0x131402785451a1e 0x1502027c1bd022a) (w 0x7543b6405f837a 0xd8402f840f105e 0x13c08484750986 0x17e65c8082809f))) (q (q (w 0x47c0dc407b837a 0x262203dc1bd00f6 0x161c60f4087823e 0x1a5c15e899311ba) (w 0x8a41138225126a 0x1e7c10d82170f36 0x2240558079010e 0xd8418e843900f6)) (q (w 0x3414236843f0016 0x13c22f8463083a 0xa602580290046 0xa40de800d00bd) (w 0xcec41740298096 0x13e4bc8d748097 0x73c02fc4310105 0x9745ee407b8052))))) (q (q (q (q (w 0x131400581bd1a8e 0x20c08d8bae810f 0x1314043846917ae 0xd8403d81c70e0a) (w 0x120a03dc0290046 0xecc211842703de 0x3f408681c2810f 0x21c0fd83a31ae2)) (q (w 0x23b4378800b037a 0x21e1b0824b0236 0xecc2378a6f1ab9 0x180404380ed0906) (w 0xf7c00583cb0046 0x127c1b0802900f6 0xecc2cb846e810f 0x14ba05dc48317b6))) (q (q (w 0x3a065cd4701da 0x317c067c38106fe 0x2e641fc86a712ee 0x70c03980bb1a62) (w 0x21c01282ab0196 0x6f4239849f062e 0x34cc47686f1087e 0x2c1dd8b470046)) (q (w 0xa403d824b07be 0xfb4255402586c2 0x92c08d8025010f 0x20c014836100f6) (w 0xa403d8452804b 0xabc03c40bb86c2 0x2ec56b80828197 0xa403d824b004a)))) (q (q (q (w 0x9c022402586c2 0x92c47684570406 0x1ee012802906c2 0x131401381cd0e3d) (w 0x117c0148361038e 0x9c3c4807b004a 0xd8422f81c7098a 0x20a403d80250052)) (q (w 0x117c0e384c5004e 0xa41b0802500f6 0x1ee65b8738804b 0x6f444d84e90089) (w 0x2ee012802906c2 0x1e1a06ec4c507d9 0x151457c852900f6 0x8c1b081bd09d2))) (q (q (w 0xfdc05d80250052 0xd8406e802906c2 0x13a402540238052 0xa401280230496) (w 0x64a011c361037a 0x7ea012c0fb06d6 0x120c0434029877e 0x3f45b984610236)) (q (w 0x70c0b382710326 0x8ac03e836f1912 0x8c00581bd0462 0xd8447686f10496) (w 0x3c18b80828097 0x92c3788167004a 0x12c0de802306c2 0x12412c842880f7)))))))) (q (q (q (q (q (q (w 0x3d401281950022 0x1ec0e18163021e 0x92c011800b037a 0x12c1b088ed0de2) (w 0x4417380f0804b 0x3d45dd804903f6 0x80c2aa8163021e 0x94039807f0386)) (q (w 0x92c37888ed0096 0x8c0058361037a 0x71c283882e804b 0x940de813114ee) (w 0x73c012404986c2 0x12c17e80828097 0x10a025c3610ef2 0x150c5038043899e))) (q (q (w 0x15c0258705098a 0x6f401180250092 0x10c02f404986c2 0xe7c2628543140e) (w 0x940118361037a 0x49c04140258092 0x6f40118171036a 0x2cd41794043804a)) (q (w 0x94011800b037a 0x7a43a6400b8086 0xf2459e40238742 0x12ba021c125004b) (w 0x11a024c4b30776 0x315c6de4047827e 0x17e00580968097 0x1ee23e811f0955)))) (q (q (q (w 0x7ac0e5815d03b5 0x25e00287f8810f 0xeda05dc26f00f1 0x158c17640dd82f2) (w 0x3d607c866481e3 0x1a5a07dc8c310d5 0x373c3fd40fd81ae 0x1fac3f287550ff2)) (q (w 0xfa408189a88203 0x19fa084c15706a6 0x9c623410d922a 0x15342a785c6821f) (w 0x110428185368233 0x5061b183a6827f 0x245409f83a9074d 0x41c0c68b1b0d1a))) (q (q (w 0x9fc08b8c9e828b 0xb7a0aec08f058a 0x58e0b484ef082e 0xc520bec4a501dd) (w 0x1e442a88a51362 0x6462d785b50b7a 0x20ba0c9c1af00f1 0x2c43341918322)) (q (w 0xcd2005c5bb0322 0x19ec49586f90bb2 0x6461a986870d12 0x226a069c0d30721) (w 0x13c4186400b8016 0x240430d4195828e 0x30f43fc419d9062 0x22d462941a38fde))))) (q (q (q (q (w 0x32606486508367 0x25b20deca9b034d 0x2f3443941bf86a6 0x16f44e041c39a32) (w 0x71e0e185630d1e 0x8e4081817d0955 0x27045aa89031306 0x7260cf85bd00f2)) (q (w 0x1c343f58a3b12f5 0x2b441dd81c90397 0x71c2ff85eb188e 0x67c2da8dd10386) (w 0x70e00585af17f6 0x1c2a0e3c5fd0015 0x7262de88cb1382 0x70c25985b51ba2))) (q (q (w 0x70e2d78bfb033e 0x73643987d1114d 0x84436e80e31bb1 0x270434981cd0b96) (w 0x7462d78bfb00f2 0x221444083530e39 0x202c42480fb0e36 0x1224001899683a7)) (q (w 0x232c29b841b07b6 0x73436486e7146a 0x7445aa8693117e 0x311c0cf80791382) (w 0x16f42d78bfb03a6 0x12cc0e441cd8386 0x2fec0e181d3039a 0xaac30d41c38b5e)))) (q (q (q (w 0xe440e4c34d0e8e 0x3642cd88b30d0e 0x34fc42988151976 0x19f42ef89a4839b) (w 0x3641fc86510d66 0x214c40a889f1bb6 0xa4464c41d1833e 0x23f404485a501a2)) (q (w 0x3094428826711f2 0x112415e88050e4e 0x1e42b4843f033e 0x16f43ca82610b6a) (w 0x2f94187831b0ad6 0x74400585af0386 0x34fc2de80790b6a 0xaf413f40d18b5e))) (q (q (w 0x16f403c8c570387 0x220407d819f03a7 0x34662385af01a2 0x315c07d81c31101) (w 0x3460e380d08387 0x71e69f81cd03a1 0xea411f817b0a69 0x22cc48a88bb020a)) (q (w 0x1a1c34680930132 0x1e8c393873b04fe 0xaf446f884b100a 0x7360cf844908a2) (w 0x34fc2de8079038e 0x2c18c831b15f2 0x3ec0e9888083a3 0x17b42d7819f03a2)))))) (q (q (q (q (w 0x17ac57c81fb0826 0x34600580d10bfe 0x16bc0688be50fe1 0xc3c18c81c681a3) (w 0x113c0e641c78016 0x1e40e18d3f038e 0x131c2d7819f0b7a 0x4ec00580d10996)) (q (w 0x1232068cc4701a2 0x203440a8735032e 0x16d407241c3813e 0x36432a86a912d6) (w 0x39604f831b0386 0x396072896b10e5 0x396072896b10a5 0x22f432c88df052d))) (q (q (w 0x70e04f8d750d5a 0x24545f683a91195 0x1a3404980991166 0xaf446f827f0d0e) (w 0x214c3d187270e76 0x7ec1dd84130386 0x158c2ff85eb15a2 0x2be40cf80e50a9a)) (q (w 0x340c62140e58636 0x1ecc15e859b07ea 0x3ec4408c390096 0x315c405884910d6) (w 0xc3c2de807901ca 0x28fa072c19f0632 0x237c0cf8d191bb6 0x12cc46586c9117a)))) (q (w 0x310c2cc8c148387 0xa1c02587b3057a 0x21ac07d888118ae 0x1e40e1880b1092) (w 0x311c0cf80e50b7a 0x97 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,472924145463132199),(2,1581239),(5,136352328269855),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,14698537099),(12,131956496031856),(13,14564114588),(17,118208171581585),(18,8523377664980147126407),(19,127008090284239),(20,968390482010407111),(24,118210050777247),(25,11142189240628413808657),(27,1139534413333717165),(28,75264118786715999409807407),(29,673463562802440916150704545799),(32,12987016787981905813536),(33,8523377664980751106183),(34,1035951072483721249),(35,4361238062471655263555288283840646),(36,118207567044679),(37,23112771409781577702955657326566214448259398893599),(38,7464521003396424265348751385165871),(39,10588791429714879569951),(42,7383693401798483610300884095459404),(43,1013428126544494616),(44,1139534415212970144),(46,2292172281940586796185709946601503),(47,33),(53,8633923006042299809964),(54,41875550224953371713215537228148113440),(56,2007257),(58,53199119357152700186869899),(60,1425454),(61,986407080079646867),(64,76472122120488911333630093),(65,1490977),(66,279801350429790208583092281358),(67,58337312380964552228143243),(69,1630431714076123171),(75,15705055338),(81,309519165923789312967666040849),(83,6457139642003507781767),(84,136903090692231),(87,6775032974612055878588697816588305),(88,616566683415326501548720767120),(89,810745251450986635),(90,932332544376094855),(91,7932942225441410826304),(93,102815948431406),(96,264949393471234821048244518918),(97,7932937721842253316231),(98,15100985501),(99,12322780866295170981919),(100,1292601820317581372),(101,792727004046802990),(103,1139514620849135755),(104,344404141326167569812631898505627570536479),(105,4612208495362153349152),(107,131956093378672),(108,86441553765684210439553055),(109,710602367484690443780088840211),(110,9335038892432046751883),(111,45639348037424201655902222),(113,1022603762376443580140264611857),(115,118761685672083),(116,1013428677374443677),(119,950361788238839958),(120,576914214040456032428866527264),(121,8296213657101981575848109505986585),(122,1328580582980009990),(123,123616834470152191827386402),(124,1823976541990764550),(126,1080984316354281584),(128,4868357723081329178405718027149344),(132,4685689757393031021134186086137887),(133,911199133143534076117038579856),(134,874005314993922238866702680079),(135,127008090218682),(136,8892393620596902437009),(139,1062186709440144928164131512334),(140,202317723639856),(150,96722920790031218923503648),(151,9187564045973415370897),(154,1121523315909517519),(155,9335174030107010637969),(156,8265123215508995792923),(157,1777846),(158,12987070831177367224352),(159,12987070831176561827872),(160,8276094665860160089348510792810521),(162,1393932703973424241932199200267128501805703178),(166,131952066846832),(170,136904634195992),(173,7600882812768327278739),(174,279803768244499912100843593745),(177,8117553798961519894667),(178,1841990940500246534),(183,307039356319764441765379637276),(189,14315123814493904920648),(190,7933050320630373081254),(192,986407080079843475),(193,626472924366164547869290889416),(195,1787984033285242952),(196,1040444775834853457),(197,1925302),(198,15089589791725851959306),(200,794795287732159825144460042271),(201,1950154303746875424),(202,66498373428203770599432219),(203,153824247165830560476732955221043043311630),(204,106115557032093),(206,71333707753732331885248576),(208,76473745654655874680357037),(209,104580717454789900361154586),(210,6774919089568719059797132448415758),(213,18136064199188363872485390),(215,1950120765420855328),(216,827014676003959772110796750879),(217,10588940040805330313248),(222,19647221428670654268522510),(223,309504657042845805769784557582),(224,819742553154920591),(226,1837523629186318408),(228,626470204135343325131421122621),(229,4422075381114015604579177624502303),(231,123709487816849),(235,968376186748395655),(236,824246153520488512),(240,12987503185538090393632),(242,981902930159788167),(243,1855545173246074912),(248,9298240005718076661856),(253,14228750536),(254,1769969634775760968),(255,139103322218696),(258,8633941019883402027051),(263,326705636228948679571119993354664251891852),(265,139103053766856),(266,64986219916900675764797586),(267,94018043199622),(268,98416089710726),(270,1260128232782524521199386660859652375734116377),(271,136129065524031290294843721980588562006022),(273,122105197422654854925770786),(275,95117554827398),(276,99515601338502),(279,1121523315909451962),(281,132506252378321),(282,15436537920),(283,1917155),(285,161630893957126),(287,1751918947952836614),(288,4746534484934804988725136711868430),(292,70126220951342823417364654),(295,136901479989383),(297,7017961338679986557122570189225990),(299,126455515504777),(303,16108036313),(306,14942272545964605792262),(309,114860719424487787185266717),(310,10994736881380184383498),(314,986391134678147211),(315,534855082268526168386226962446),(317,75264635363109005894017224),(318,1053937981860438154),(319,2398292919958622126094),(320,1139539913106481325),(321,15089702383366206349318),(322,2031809),(323,136903762043084),(324,76473745650166570851860680),(329,121510733349021),(334,1139547610023592096),(335,11142342363015744405542),(339,7084252369418885275673),(340,15053106169082507141192),(341,139103053611165),(342,1040451924875534483),(355,1139516820342284448),(356,542281209981927381692559122446),(357,37782326473739374294351901),(358,869298093920854161),(359,37222603098597377640259602120770150536),(360,986405978688839819),(362,66196621651694782652825747),(363,747778050492341194612722188326),(364,864788446912544912),(365,8486488680436583743642),(367,986406530055766216),(368,1414162722144362522),(373,100067639189650),(376,15643361425051380760596),(377,968361340858089606),(378,9298023808193931870364),(380,1139531116342493384),(381,981886983817388059),(383,4868253730072293132584077790273550),(384,2535581007247792759326507889188896),(387,1139531116342476954),(389,14351832620417824284678),(390,8043645209524696244251),(392,716157013214765191),(393,39881586417942278129982417954968698897),(394,34155069282436737415774239),(398,123709286916241),(400,1085491220020134100),(403,1139534414675697817),(408,8080642281019676958855),(409,15101272246),(415,9335110971468977643707),(416,1139543210299138205),(417,56826413423925238221193367),(423,8302021239699354034321),(426,927847637989056527),(428,4462655062553777987662172801679512),(430,123617277192009961460531234),(433,15052993577442018426905),(435,5111736740245000817941400785379360),(442,8486470650642897944723),(443,9335151511563211907253),(444,842273747646120104),(446,6899906535768945041562),(449,1121516168412782793),(450,995413729243398294),(451,1117005966949605391),(453,1022662088029581465168818470943),(454,7362824205291480153206371719323709),(455,98967590625448),(460,76472860098342098593644696),(462,3689749681293335527448),(464,968374535870193809),(466,74961665952865759953879190),(467,1010265462141132823407404638240),(468,16617317561419300461217300369379508230),(469,9150409306712719835270),(474,986399382491603098),(475,9334894775043940892811),(476,309514329630138465305336471566),(478,179225227747334),(482,932332544376094859),(483,13893034048),(486,117269973917192983598030929),(487,9335174024063186772175),(491,9335174029561080512725),(494,7490242865328479584320),(496,4868288394206338693908301862920218),(498,62871485144761566481203340),(503,123709890977992),(504,1080969473349263407),(505,1053963273782313099),(509,1695790),(510,1121523315238314134),(511,132505379938449),(512,12175328519691929477130),(518,995415378242396298),(520,1040449725651321031),(527,1117015867454496920),(533,6899906535768945041547),(540,1139534415279677585),(541,75263934278739563174346897),(557,9187564039927108395208),(560,8080516178031825715357),(562,11585037196439035723823),(563,9334894775043940933771),(575,69521278381151396816339144),(576,70730241085243671794827402),(578,75264118786712700137881800),(579,1139531665762648237),(581,66497856833793073716871316),(582,34155733468823776118824992),(587,1135041810701648007),(588,98967590600871),(589,76171514195260714602135752),(592,76473708689116182483755162),(593,75264487699076176057335889),(596,9187446939189165613191),(608,9335137985368885264541),(616,623989789920897730672067838097),(622,842273746773524627),(628,1121520016703488160),(643,1121520013012082833),(646,8486475169637500330190),(650,70126220951342823417389230),(659,1139547610023469201),(660,1040455223813529757),(662,1139540462124204220),(675,1884387),(676,343044507442738779007729504566237886537760),(677,29922832695026112912244742),(684,279806791223248854758038175773),(690,197919140020264),(696,8855486620552029077654),(698,13355929156955920621615),(700,846779546498138282),(702,32644945174223510810738702),(703,7708211984171665776226566818062434),(706,9335043406478376927403),(718,1058458625931436205),(722,7600923335263932358715),(723,1139513520800653469),(724,623994626214584615929455706284),(738,111234162421339913628229664),(742,9298086840439994327101),(743,1013410532143898771),(756,8855450584058294812829),(759,1884353),(760,1945599024791339022),(774,626472924403049029917168238768),(776,981871590654828571),(785,309519165923766788923356061713),(787,117269494144196338226946082),(790,15089887040847405711394),(791,309519165813032273038830600224),(792,3514655),(795,127558851551271),(798,8634004010904221769771),(799,3514641),(801,827009236169709322316370542671),(802,1950094375933706257),(804,136904835514480),(805,3318043),(812,3547423),(813,3187015),(814,3186983),(819,3350823),(823,106390084321065885076414496),(825,3481903),(827,3547439),(829,3383611),(830,3416379),(832,827016490425814969464474263622),(834,1013410532143874201),(842,126453636219014),(843,1080944184179867760),(848,1013416029702013078),(850,309519165923762285324668370958),(852,3481935),(853,3514703),(855,1974486),(856,2842945),(858,7932924197847889428614),(859,3514715),(862,136349240868998),(872,3383659),(873,3416427),(877,279803768724034196522601160718),(879,8265127720761850642528),(881,1053922586415644778),(885,138555176919241),(886,2842959),(890,1441187618846138397),(891,8080538682834816122944),(892,3416445),(894,37782916774043986845630496),(896,94905289007684416478355482),(899,8855364976076176875535),(900,8633918497494601515146),(916,148570637919755583192276615182),(918,76473192036149335736828076),(928,105565397712942),(931,8855301948774091194429),(933,15033819232),(936,1053958323832209555),(939,3712052357313431324092304363569166),(952,34156139261156903793066016),(969,34156139369260888915304480),(970,1040450275608289415),(971,1695926),(972,100065357152390),(975,864771402066083904),(978,927821796849270862),(980,117659825176744),(982,1139531115805499549),(984,1008886590141939808),(985,24181431311140196295327758),(988,542281209391555010140188172302),(991,9335151511563212128460),(993,119861331779730),(996,968376736504135827),(999,4381532845129687884114512713998474),(1002,76473708756678421285077164),(1004,824246703410593939),(1006,824246703410585742),(1008,1139516820207960209),(1112,11142342353119804121105),(1113,3383583),(1117,10551947470165694996502),(1118,3547457),(1119,238048629882912),(1120,157784281055264),(1122,9150593986187708997784),(1124,3383599),(1125,12986944725439260139551),(1126,1035947773545144347),(1127,927841589400035343),(1128,10551893420373096783894),(1129,1080990364070584401),(1134,309519165923712734181814820878),(1135,1441214007527989280),(1136,8855419025868775497821),(1137,2482463),(1138,8855301932278463569979),(1139,4169319980765129392145),(1141,11142315338119512449038),(1143,1013406134097330321),(1144,968374535870169230),(1145,109962371203209),(1146,118211527385238),(1148,14508844018487257410519054),(1149,9335106460720444039306),(1150,19647258443765338347929626),(1153,4169256920475211399182),(1154,19647258394216945615552526),(1156,309519165923789306921090285597),(1159,972895730502393991),(1160,117657543196806),(1162,3514721),(1163,16644497472),(1165,29319845686888028321480733),(1166,1139534415481356442),(1167,24181431311148993462222862),(1170,1932159145617358880),(1171,29319808829428677921341469),(1173,3383643),(1175,86446239720617418101612566),(1178,1134987379708313724),(1182,1139531664957218976),(1189,986376289995858059),(1192,12987016787981637378080),(1193,475417337985124352786172477498),(1195,1892398),(1196,986391133402873998),(1199,824241204979908742),(1200,842260551895662682),(1203,104576031409769848825667615),(1205,4169432579004432769056),(1206,19647258394225192422604814),(1208,986388934446801043),(1209,3383631),(1211,3416411),(1213,24181431293125797785845777),(1214,76473192009125538680750227),(1215,1035930179346112573),(1216,1139543211641249949),(1217,2398292919958622093326),(1221,1035930179481075739),(1223,3481969),(1224,1135030266030686301),(1227,2398292928205429145614),(1231,8634062630277010899082),(1234,94904624852840169098043423),(1236,4685689757393953241241532473016346),(1238,128107534688406),(1239,19647258394225192691040270),(1241,932333094467477639),(1242,990912328974688403),(1243,1139513522008613021),(1244,109411771653779054783848495),(1249,1080943079768596527),(1251,842260551895662620),(1252,8486470663288824971398),(1256,118211594215559),(1258,968374537145409671),(1261,7084401006900703273116),(1267,136352328163480),(1270,129758144315562),(1273,1360181098931675150),(1274,14832787611),(1275,9187577558973267247304),(1276,8486326530506415587462),(1277,8486326528306452881555),(1279,119860996235419),(1281,1135044010866049236),(1286,1925334),(1288,123709823721632),(1289,139104060407869),(1290,24181431311140196295327761),(1291,9335061411529963667552),(1292,1013397337668722827),(1294,76171514195260714266558664),(1296,23878683284360327426474001),(1298,120410617782426),(1302,1121520016703504534),(1303,139104597278893),(1304,8634067138824709456076),(1305,1441220604597633053),(1306,13577312604387119996975),(1307,8670811987840037240971),(1309,981886985562218523),(1314,37783101309046414865981457),(1316,842273747645841542),(1317,981884781506191435),(1318,29319845736440270149648410),(1322,1040449725516931207),(1324,1585381974309830688),(1325,118761685926023),(1326,309517351944682983435171766286),(1328,1441220604597805088),(1329,8486475169637500305608),(1330,111225344855148633803726895),(1332,1121520017039089872),(1333,240188176272882659873069162527),(1335,9298280541963484332243),(1337,1139544862318362829),(1343,562999986770894877),(1345,10551893412126692425745),(1346,1135044010866090200),(1348,824246152782233734),(1349,34155069322960336895287313),(1350,1139540462862344379),(1352,4612208486017445355549),(1356,100067639132328),(1358,2398346963154150572054),(1359,1139531114798727325),(1361,100953275899579284265820174),(1364,9335174029561348718773),(1367,842273196547989638),(1368,120960977551387),(1369,29319698112943136232964110),(1370,1135044011470029001),(1371,1022604971449958754996294475818),(1372,986388934379659398),(1373,202864257794080),(1378,70427603630808318149271692),(1383,14020088509751939129436),(1384,981903480452710598),(1385,1558361475721682970),(1386,72543851193611650849718416),(1388,7600923328665922953231),(1390,1058466873409265803),(1391,1058466873409495179),(1393,76473192009122789901680778),(1394,1040450275608019079),(1397,842273197286178962),(1398,29319845686869884500394006),(1400,279807093454708262015361998880),(1403,119861197545673),(1404,1040451375187288265),(1405,120960977158219),(1406,1116995522596659334),(1408,1117027412192166038),(1411,194068164870176),(1412,1040450275608092807),(1414,34156139261164601313984526),(1415,837770147146154130),(1416,8523233532199885226119),(1417,1040433780786192519),(1418,1585386372356243488),(1423,11806479192865622065184),(1424,1360178899908419598),(1427,1040449725516800150),(1429,8486488680436113793171),(1431,11806208973588706598929),(1433,1135039063399309484),(1434,968376734960574611),(1436,824246703410520199),(1437,69520097640890996886749318),(1438,981902929555538066),(1439,8855274904080005603375),(1441,69520097640890996886749327),(1442,8486470661088258408595),(1444,1139531115805270173),(1445,100615985488010),(1446,986405979695562898),(1448,824246153319137418),(1450,927828394320977935),(1451,13577312602188029493265),(1454,1058469622188712090),(1455,1013412731167154326),(1457,8855274911783164182555),(1458,12987070831177165439005),(1459,12322934001327489499150),(1460,8855365002462174257199),(1461,7600923336362504347663),(1463,986391134678106271),(1464,15237492522483032907790),(1465,56826413423925238221193362),(1467,810742502202261534),(1468,130875075275209289555632159),(1470,864790096045736000),(1472,7933045808232840503438),(1473,7084391984856363483200),(1477,127558852591782),(1481,69521278376644494559953030),(1484,12322906976431257542726),(1485,12322906976431257542670),(1486,968361891486474387),(1491,7932924197847889485967),(1492,986391685037899935),(1494,119861197004935),(1498,198464533487622),(1502,226503757791264),(1507,12765628834750780792858),(1508,66195625441946408410243206),(1509,990912328639144093),(1511,1753295),(1513,8486470661086043488339),(1514,626468388938715869480406302854),(1515,1080981022584717456),(1516,9298212975317508284491),(1517,134704805863570),(1519,9335133469124001595504),(1520,7932942225441410891910),(1521,819743103783223449),(1522,1080977172481187921),(1531,69521019991610430659412102),(1533,1080987069696835665),(1534,9298023790046486437952),(1541,309519165923789313519502458912),(1542,309519165923789306371401580573),(1544,990912328102273181),(1547,9335169510015715664027),(1549,15200680128819680116784),(1552,846779546028318867),(1554,927840490828922958),(1558,8265123242997524987979),(1560,1974318),(1561,1974454),(1562,16712081601),(1563,1053944579600277547),(1564,1008905284121591904),(1565,13577312604387052888081),(1568,100953939941889617062133774),(1569,225322920576877649162462814222),(1571,1753274),(1572,126455918198952),(1573,16174817462),(1575,279803768724178316658479456278),(1577,11806425149670160719904),(1578,197919140020263),(1580,824252750724522122),(1581,16107561072),(1584,1013416029702013070),(1586,8855405529915917942896),(1587,235299850911776),(1589,1288112508703596570),(1591,309514329630138465305336471574),(1598,8892344072205310877849),(1601,264946977058585738679398146062),(1606,14020088509750865256508),(1609,14508844018487257410486286),(1610,1589832795231215648),(1611,34155733486838174628306976),(1614,7600896314764337471503),(1616,8043708243427744768027),(1618,96723363809133160428855328),(1619,8080601748622762098766),(1623,1013430326440222859),(1626,9298240005716868702286),(1628,7932924198398517723281),(1629,1080962878159519856),(1630,104576031436796394391986205),(1633,10551803340134145040398),(1634,32342344752912628957028366),(1635,1117021362930966571),(1637,2031857),(1638,8855491099955487432747),(1639,41875550224941885146564326238527291406),(1640,111225787599529898595065903),(1642,76473192153242926384005267),(1643,435805674616520401644369838214),(1644,571993284664942018605995933830),(1645,105565398573120),(1646,1013429777355890889),(1649,9298086840441269624910),(1650,9298239962829606887517),(1651,569518917071996022524854132870),(1654,7932924208843878195342),(1656,1139513521471742109),(1657,264946977058585738679398121486),(1658,990912328303599755),(1660,708167595791243854139286085654),(1662,940939013525975996096715374748),(1663,1049465170840576134),(1664,13577312604388730609711),(1666,123709622509772),(1667,2031823),(1670,702645114417717281),(1672,118761685377159),(1675,981903480452710471),(1678,1013430876934512799),(1679,8855279415932480438384),(1682,1080980472493310064),(1683,954879131560116373),(1684,8634062628076712738963),(1685,5111761487560843624708091878440992),(1686,12765561280206010277919),(1687,569517707998561919610821795994),(1690,309519165923766788373600247825),(1692,29319845682389375690997777),(1693,97019654687312215718232095),(1694,1035907086716248113),(1695,8855419053355559501905),(1696,109412398870107956041179215),(1697,1013428676904624273),(1700,8855364983771751915550),(1703,7600900817820719300686),(1706,747788326878469900157426458666),(1707,1013428676904345745),(1708,12987485171139580911648),(1709,1013430875927601309),(1716,264946674421302480245042307086),(1717,3407841001077535926276414782881841),(1718,1292601816894627872),(1719,9335174021314005098704),(1721,95662813470735),(1722,12322785372643577421855),(1725,279803768244540444497489870862),(1731,6161505280986202767374),(1733,8855365002463449587776),(1736,990912328102273183),(1738,139104932823221),(1739,1139513521673158810),(1743,4564076983260720467581598351704078),(1744,69520835510653945872801936),(1746,1139547609620979900),(1748,127558852329543),(1751,309519165923766780675810918429),(1753,4665429611970039043452167667310614),(1754,9298167922280885215325),(1756,594275899967414639512869265440),(1757,264946674421302465400494309390),(1759,8302003207705168330897),(1760,12322933991431280402446),(1762,309514329630048393312789061646),(1770,4868332964279510065772491341905952),(1772,9298140911124588765262),(1773,8855364983772758269967),(1775,7464550728467797728579036809797680),(1776,8855274878243026100282)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521637 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dc23b82e301b5 0x7141d4823f01e6 0x87c10e84f902f6 0x65c25a80950136) (w 0x9043f24095896e 0x16d43f5809f0fde 0x1fec2de8079057a 0x2c2d780d10096)) (q (w 0x4246b98dc48097 0x1124453881506a6 0xd4c0c8839081a3 0x201442b8dd901b7) (w 0x34669f80d101cb 0x4241c88d3b00f1 0x2124435888506a6 0x16f40c940fb9016))) (q (q (w 0x205427d85370d92 0x35ca0bdc8091032 0x21cc45383b90212 0xaf446080d88213) (w 0x6a20c8c5bd00f2 0x54c141818d0136 0x26c63589a88137 0x1eac18d873f06c6)) (q (w 0xf54154409b90da 0xaf41c58d750c5e 0x14dc09f809b00f2 0x22cc4b989151196) (w 0xd4c1c886870d1a 0x6443d5886d10ee 0x211a04dc17b0212 0x3ec068809b01ca)))) (q (q (q (w 0x12ac4958ad28137 0x14dc081813b0d7e 0x55c27d8c6f188e 0x2f943f287ff0fde) (w 0x2c025809b0fe2 0x3784402404b8b5e 0x34604f8c308137 0x152072c15719e6)) (q (w 0x25dc36989670bb6 0x1944079815480ab 0x61c0e286d900aa 0x221c3da80e509ee) (w 0x11140ab85c3112e 0x3443d940558882 0x1540ab889707f2 0x18042d68811109e))) (q (q (w 0x13ec06d40558016 0x12c02a8811113a 0x154025886e80ab 0x22cc0f3889880ab) (w 0x16e403c40d181b2 0x213c40880d101b7 0x259c0818bd281cb 0x3ce459892b1176)) (q (w 0xf441e583d715a1 0x25442598095073a 0x13dc27c80f30d7e 0x1ed422483f914d6) (w 0x55c44c8897110e 0xfe427d8a6a812b 0x225c04a889d0892 0x213c00588111132))))) (q (q (q (q (w 0x344427409583ae 0x394408809500f2 0x21bc62380550096 0x2a8c0d440558096) (w 0x1afc4b986c90cb2 0x154025887c812b 0x15402587f680ab 0x12cc2b182488097)) (q (w 0x35d446585cb0776 0x22fc35686c90dce 0x20142de8079057a 0xaf455d8cd080ab) (w 0x16d411b805481a3 0x311c2d7809b102a 0xac41058ac480ab 0x3194649816300ee))) (q (q (w 0x33342ae8b0f0206 0x10fc5fd844901ae 0x16f403c809f0636 0x67c2b482130512) (w 0x335c1f0409b8016 0x2d8c105806500c2 0x1a5c203816309e2 0x32ea072c19f199a)) (q (w 0x1a1c2fc88df145e 0x40c468830f1166 0x1ee423e855d161e 0x27c2b482130136) (w 0xc6402585bd00f2 0x26e00585af0b6a 0x3ce5b181bd0ed5 0x186c1c0820b041d)))) (q (q (q (w 0x20614480810b46 0x32ea07dc4c70a29 0x10fc5fd84490102 0x39409487568103) (w 0x186c1c089db16c6 0x1e46668cbb0b46 0x84c144830f0632 0x2c0cf85bd01f6)) (q (w 0x4262af817c81cb 0x12644b685a31425 0xaf408485610472 0x2043dc847d01ca) (w 0xc3c07d82130512 0x16d411b83190136 0x16f403c831b013e 0x154005804b033e))) (q (q (w 0xa4c07940818b5e 0x67c079409b833e 0x3f46328b1081cb 0x3940b180d781ae) (w 0x27c00585690136 0x1542d785bd00f2 0x11244b5409b8096 0x158c2de80790136)) (q (w 0x5146b688d08137 0x229c06b874900a6 0x92206bc7bd111a 0x35d44a883bb0966) (w 0xaf445f86ad0d92 0x1e418d80d70892 0x16d404d82370b7a 0x154025800b0102)))))) (q (q (q (q (q (w 0x3092040cc470b5e 0x26e554861b0b46 0x19ec55b85dd08c9 0x26c1a683910d0e) (w 0x99c18c82130512 0x15a407d40d790a2 0x8dc2de807901ae 0x215c180895681af)) (q (w 0x212c2da885101ae 0x16bc0408c4710a6 0x15602a804b0016 0x67c3b3898b0379) (w 0x130206bc51b0103 0x3961a6897f1b4a 0xd0409b83191891 0x1d9c4c5872881e7))) (q (q (w 0x394510871f01e6 0x225c133809f033e 0x3962d980790b5a 0x4444bf8a210e3d) (w 0xc3c62485a11302 0x99c072856d0632 0x16cc2d68079112e 0x1e404f881101ae)) (q (w 0x298a072c00b0b66 0x2ad2079c479097a 0x95c0664109898e 0x1a540948b43161e) (w 0x1fc1ff829302c6 0xc3c624407f83f6 0x1c7c158807e8223 0xd4c0408a21135e)))) (q (q (q (w 0x2cac44b889d04ce 0x27c08480f30b5a 0x204400585b300f2 0x311c025805501ca) (w 0x254263816280ff 0x35c22480410102 0x22cc34386f481cb 0x35c0b187671986)) (q (w 0x1774178854a826f 0x4cc1a682c30582 0x2c342be86a9020e 0x106c5b38d7b0336) (w 0x13c40b783f500c6 0x51c0a4814f1316 0x112444384d9033e 0x3da031c48900a6))) (q (q (w 0x2ef40e2816f05c2 0x194445984150cfa 0x122403181a70f66 0x1efc04a85e312a2) (w 0x4dc1d683d1098e 0x1d1469380d701ca 0xc3c3dc84790636 0x1ed444384d90c02)) (q (w 0x16e444b88990892 0x252031c1d70d2a 0x13d41498041098e 0x179c06940d78892) (w 0x58c1e882a901ee 0x1dc406b8c0b01cb 0x22741a9858b0102 0x11243da888700c6))))) (q (q (q (q (w 0x1a542dc88971132 0x2c1a031cb2b03ae 0x13d428d804112fe 0x33c11e82ae8103) (w 0x1cc278819b00de 0x11e4693820b02d2 0x3c1f9831b00ea 0x226418780810166)) (q (w 0xc640eb86950b72 0x1d9c27a80e480e7 0x162c4848c0b0ee2 0x1c7c039889d06a6) (w 0x225c0318089011e 0x67c0eb86950b72 0x12c59588110016 0x226422487b5110e))) (q (q (w 0x1002031c07f00aa 0x1a8c0208153082a 0x1b240d388eb16ce 0x22cc46489730716) (w 0x27c15e8bbd117e 0x22643da806300f2 0x15403f881109b2 0x1544278c470096)) (q (w 0x21fc1338dd48097 0x67c2de80790b6a 0x21f4025880b0b5e 0x156619804b8096) (w 0x2ef2031c04b0fc9 0x1e415e809f16e2 0x1fec2da87f90b7a 0x15402580630fd6)))) (q (q (q (w 0xfba02ac04b0fee 0x18e103853f1a86 0x2a4427f85d70595 0x7fc25181ca80e7) (w 0x1cc3ff8527186a 0x12ac25784730776 0x3143aa87ef0666 0x1d600287e5188e)) (q (w 0x29a40e58bd71a2d 0x149c61a81ff0946 0x25dc37c826b0ffe 0x40c49786510cfa) (w 0x1d546238af900ea 0x31419987ef0fca 0x30da03ac285000a 0x1fec03c88b10b6a))) (q (q (w 0x19543398c350b7a 0xccc031870d1506 0x1f9406287550292 0xa1403a87eb000a) (w 0x4f469f4075800a 0x1bb4340407f8a72 0x362040c7ef0346 0x2042dc8079009e)) (q (w 0x11cc1dd8c3517ca 0x1fac3f784ab095e 0x622027c0050276 0xb340d84081800a) (w 0x3102047c0050b72 0x23c03c809f0b6a 0x2bb427e87550332 0x22ec32a86a90102))))))) (q (q (q (q (q (q (w 0xc8c623804f0206 0x1fac51d87e5050a 0x1d400287f10fde 0x31c1098afa809f) (w 0x1042047c3bb0782 0x2ce25584af08f2 0x196427a8ab1034d 0x35d404a86ad0a6e)) (q (w 0x101c2de8079119e 0x12ac1dd847d0f32 0x67c57280b3095e 0x33e04080050fd6) (w 0x4ec0278103188e 0x35e00280750fe2 0x4c41de80150255 0x7f41ce847d0d3a))) (q (q (w 0xeec1e98415094e 0x1aa42448d750866 0x25432a85370a72 0x16f403c88cf11a2) (w 0x1fac027819f019e 0x1fc4040813b0fe6 0x311c06b800500ea 0x13e09d810e802b)) (q (w 0x36a200ac015000a 0x2d5c6e082390ac6 0x2cfc38780758546 0x28442384081902a) (w 0x17c00a40cf8a82 0x13c3fb40158bde 0x2d3206bc005009f 0x39600681730816)))) (q (q (q (w 0x1e6207bc0050315 0x21e1928b9d010e 0x19d448a81e11279 0x1e415f835511d6) (w 0xdec163870d0736 0xc7c1918a990fc2 0x1fc43f287fb0ffa 0x312c00280970fd6)) (q (w 0x25e00280d701ee 0xc8c18f8b09010d 0x4043fb87fd188e 0x3dc00a87750fe2) (w 0x25c3ff813b01ae 0x21e0028c33000a 0x1e204bc0b10a7d 0xa6c05c40b18486))) (q (q (w 0x3de14d827c8173 0x1e2080c24500f1 0xa6c2e040ab8156 0x4ae14d82d8821f) (w 0x2cea098c29b0ea1 0xa6c4fc41338536 0x51614d8ae2826f 0x1e20a7c29b1685)) (q (w 0x23bc03c415393aa 0x55e610807882ab 0x2fda0b4c29b06e9 0xa6c4fd417b8536) (w 0x61e14d8cd882fb 0x1c220c4c29b17a9 0xa6c5a241918536 0x65e14d8da08327))))) (q (q (q (q (w 0x1aa0ccc29b12f9 0x316c03c406b8536 0x6c614d8d28833f 0x33520dec27500f1) (w 0xa6c39641c38536 0x71e14d87ce838b 0x4b20e5c21500f1 0x1d2c03c412d8536)) (q (w 0xc60188078839b 0xb52053c0a700f1 0xa6c0ad41d18536 0x3ee14d80fa82b7) (w 0x1fe203cc1d700f1 0x1fb20e9c0050316 0x61419b41d5804e 0x245408b80bd0082))) (q (q (w 0x19c433a867d0c7e 0x2443fd82bf11d6 0x17bc4ab85af186e 0x15dc3f281eb0eaa) (w 0x35c3f5844b03a6 0x20c04381f50e1a 0x143f880150eea 0x11340488b9a8107)) (q (w 0x1ce53f8072810f 0xc9418f83991531 0x1fba05ec323000a 0x1ffc37583ef00e6) (w 0x6c68e8543017a 0x140fc80c50eaa 0x20c3f28775050a 0x7ea00ac005002a)))) (q (q (q (w 0x6e1c1828707ae 0x126a041c2010a0d 0x130c274853f0dd6 0x35e0fb84d0817b) (w 0x7ea08bc4d518f9 0x3ce1438ab501e6 0x14f20c2c1610769 0x1543bb41d383fe)) (q (w 0x60a0ebc0151002 0xa42534183875e 0xbe2014c2870306 0xa601483ad0806) (w 0x10e402c84631a09 0x15ec219405983ee 0xcc61d8091089a 0x54005878e83b7))) (q (q (w 0x60e1d9818283bb 0x77e090847d1459 0x130c1c183cf03a5 0x4dc075813283a7) (w 0x812075c12711e2 0x1adc63341e1802a 0x7ae00a882883c7 0x1a520bdc17b0955)) (q (w 0x2a4430802908fa 0x13c68385b7002e 0x7be1b388968053 0x16dc1fd81eb0052) (w 0x13c68380a901fa 0xf3429c41fd802e 0xea42ef823f149a 0x245445d89a5020a)))))) (q (q (q (q (q (w 0x1a1c34688b30cf6 0x104c04c809311be 0x21bc4668c430e8a 0x6c3da888710fa) (w 0x218415e82670636 0x13c6838899112e 0x7ac40883fb0b6e 0x2262082c78903fa)) (q (w 0x16dc1fd81eb03de 0x1ec2082c5bb020a 0x74c43041ef8a92 0x8bc0828d070052) (w 0x2262014c1051a0e 0x7f60828d07045e 0x5c34a81df10c1 0x414683804f0152))) (q (q (w 0x1a1c58f889c809f 0x40c67c41df9166 0x29a4248845f145a 0x337424d8a1d13ee) (w 0x218468383fb0986 0x13c0f582bd03be 0xa408283fb1022 0x414683822f03fa)) (q (w 0x1e2409a877e8053 0x17c01481051a0e 0x1b2429c40298b62 0x39c45f88d30966) (w 0x3ac0998137015a 0x21f441482bd024e 0xfec00a889910c2 0x341c3fb80a90052)))) (q (q (q (w 0x5ea027c5b10b76 0x2a443084c3024e 0xa468383fb0fee 0x341c027822f009e) (w 0x1543ba402980be 0x13e01480150fce 0x1e22056c0150e81 0x20a2073c04b12ae)) (q (w 0x10d2075c0150b6a 0x1e22082c2a30c6e 0x54014804b0b6a 0x3ea075c04f01d6) (w 0x1946b540fb8ad2 0x65427888f907c2 0x1e7c0b184070416 0x20b4164847d03c2))) (q (q (w 0xa440e882316d6 0x3ac0c181fb0426 0x19600a87790016 0x11f403282470185) (w 0xc645b5881d0592 0x207c41480fb0636 0xa441180ad105a 0x543bc800b009e)) (q (w 0x2082032c0eb046e 0xa440e830d1b76 0xd5c06440c3802a 0x63431681a90bce) (w 0xd8c04a813e8193 0x1743c941358966 0x14c064813480bb 0xc6c3ca81ef0e6e))))) (q (q (q (q (w 0xad402e84b30302 0x20c42c588dd0572 0x207c41480c300ca 0x362c00580ad16d6) (w 0x1de440e88231056 0x543ce8825105a 0xa407581d7009e 0x5401480e70017)) (q (w 0xc4b54053809e 0x1234032c4b5096e 0x112410982890826 0x158403280f0815b) (w 0x2e644dc83bb0b1a 0xb5c11c80ad0f02 0x23244b986d10e56 0x1e245de831b01f6))) (q (q (w 0xc043c787910efe 0x11240298267057a 0x1df43c687830f16 0x75c005804b0f0a) (w 0x3ac00a8237009e 0x1d043f3400b8052 0x255c3fb404b802a 0xe8469e8bbc809f)) (q (w 0x15645cc876712e6 0x14c0248ab280a7 0xfe407688f10112 0x49c4e4886f1726) (w 0x2cac55c81ca8093 0x1244084053824e 0x2ac5fd884f112e 0x14c5c980ed11e2)))) (q (q (q (w 0x36c02589c901de 0x2c09380790052 0x1266238957009e 0x2c3c08080531725) (w 0x12e0148079024e 0x13c024814d188e 0x2ada024c1cd0016 0x1fbc23284f50bba)) (q (w 0x1d542ac83511236 0x1fe4019870d0046 0x232433d818b186e 0x1fac00587e5177a) (w 0xa40248be5057a 0x311c3fd80150fce 0x2c3c67683088067 0xa7c15082390112))) (q (q (w 0x2ef446485b5198e 0x54417889b057a 0xcc00581270092 0x13c423e83dc809f) (w 0x1bdc10988f1060e 0xfc456c891e80a7 0x15641fc875903b2 0x20ac0f080531042)) (q (w 0x362c40e88010b6a 0x49c1fe80150052 0x1c4427a86da80a7 0x2e9c0448add0472) (w 0xab4478879f161e 0x2c4c09380150dee 0xfc456c8b2080cb 0x56c0ec8677161e)))))))) (q (q (q (q (q (q (q (w 0x1cc02087590d92 0xa440e880109f6 0x7643884073802a 0x194415806d148a) (w 0x14c41880731042 0x20746c588291626 0xa402480151002 0x13c019800b024e)) (q (w 0x25444bf810c80a7 0x232425981610546 0x8e42578b3d028e 0x2c3c01a88f1177a) (w 0x4cc0a7884f1022 0xaf409380290326 0x11f403482f280cb 0x1b6109830709e2))) (q (q (w 0x122420d860302dd 0x14dc2e4808502fe 0x333c106896d0a72 0x2c3c5d3823917f6) (w 0x4640da84d9002a 0x1b9c36485b50636 0x23c40368089117e 0x2c4c09383fd1572)) (q (w 0x14c15e800b00ca 0x13c02480330052 0x1945898ab903a2 0x2c024802900a6) (w 0x18f4402404f8066 0x157c59e40738052 0x23f2042c127161e 0x201465080730b4a)))) (q (q (q (w 0x1232039c029002a 0x49c07684ab0966 0x2b66ac86428157 0x2ac45f86ad0d92) (w 0x2140ad80730892 0xaf409380290b6a 0x2ae45f85f0810b 0x14c032804f0109)) (q (w 0x311c00580330092 0x2e9c1f888be809f 0x19602788a480a7 0x229a042c04f1131) (w 0x2e9c03683f1037e 0x20b455c88f10112 0x30e0a68815002a 0x18463389250199))) (q (q (w 0xe8447888e511c2 0x20b415889c3174e 0x1c1c05540c9829a 0x94a066c85317f6) (w 0x249c04e86b7096e 0x23840a3896d18ce 0xe8447888e50ed6 0x23cc06480cd174e)) (q (w 0x2cf41dd831b0e92 0xff434b80c310e6 0x2c3c11c80851626 0x22343de8049024e) (w 0x53440a8015105a 0x13c01488530016 0xce623803300ca 0x3bc2778a250709))))) (q (q (q (q (w 0x22141a9896d0472 0x1b7c478808900da 0x49c00a88231016 0x244055404f8fe2) (w 0xaf44248bfb0e36 0x16d443f40659102 0x4e41a888fd04ce 0x192042c87d0ec6)) (q (w 0x56c1d08b3d0776 0x2c4c1fe804f010a 0x202c093888310fa 0xaf400587f10052) (w 0xcc44080151046 0x6ea005cc470092 0x280a019c1730142 0x11e41e583df1ade))) (q (q (w 0x130c5168571095e 0x262c4bf8a9c8093 0x544148789039e 0x239c38f404f8016) (w 0x1e24414884f009e 0xc6400a80490206 0xa444d87f700f2 0x25fc0f140498016)) (q (w 0x29a427a85251a5a 0x11ec23f83df1406 0x15c45c984af08e6 0x2c2618029145a) (w 0x21bc40880151052 0x13c545871e80cb 0x15c06d889707f2 0x233403281030236)))) (q (q (q (w 0x1243c4884f10de 0x1fdc18c801500f2 0x311c44d800b0052 0xecc1ac40499132) (w 0x33c6ad85410d0a 0x13e0f6851102c2 0x319c22686ab0c85 0x28b44bf871f01da)) (q (w 0x12c09385cf02aa 0x20a442788610986 0xa400580150fee 0x12644c80491136) (w 0x1de45b58cc30eb1 0x12e01480151002 0xc7438f80e303cd 0x29a4286843f08f2))) (q (q (w 0x1e2441480390986 0x226c44c8861109e 0x124014800b002a 0x1e62868a6880cb) (w 0x233415e809f04fd 0x1240148899109e 0x1963c481eb00ca 0x25c44a58b390755)) (q (w 0xd4587408583ee 0x49c0c98b3d1726 0x32e4430409d8052 0x19402481f702fa) (w 0x2182055c00b0fee 0x124027809d813a 0x2c3fb80650156 0x9445da40658052)))))) (q (q (q (q (q (w 0x2d5c1ea802118aa 0x1a2c4b9898f1b82 0x25fc629896d0d0e 0x7ac00a83f100ca) (w 0x213c055871f0122 0x8644c80490052 0x54417404992ae 0x2141d08cfc80cb)) (q (w 0x1c941c38074810b 0x24ac37c898f010a 0x1a2c464867b12e6 0x22a458f86870d12) (w 0xa442a82bd0ffa 0x1db203ac81710ce 0xd441fa88751692 0x1134510891f1ad2))) (q (q (w 0x331c4508725070e 0x205c03a85b500b2 0xaf4014885510ce 0x124010800b00ca) (w 0x29a2032c8a503ba 0xff405983ef08c6 0xd440d98cc280eb 0x3143ba88cf0eaa)) (q (w 0xa400a87e70fca 0x15d42c4819c810b 0x367c38085dd069a 0x7844158339066e) (w 0x52433e86d30b6a 0x2dac02587590ca2 0x544008779103a 0x311c26185310052)))) (q (q (q (w 0x11e4518404b8106 0xfbc534831d08c6 0x2ae00580650052 0x202440982fb1b3d) (w 0x30e0148777193a 0x22cc3c580d910e1 0x314c47e868704ce 0x27c6cf40c9857a)) (q (w 0xd443a787690ec2 0x1cc06186110192 0x16d411b80fb0156 0x84041804b057a) (w 0x19462384c30092 0xef44bd404b8016 0x1594365865b0616 0xec5ab803f007a))) (q (q (w 0x38c31d86dd017e 0x1de440e8711089a 0xa400a88010f3a 0x238c040403b988e) (w 0x113435686e7015e 0x1ddc402870f117e 0x541f88c470042 0x8201ec02916aa)) (q (w 0x25c274403f8b6a 0x38c42840738986 0x23ac01f878b0e42 0x14a425181e71192) (w 0xec01e80730412 0x15c02583f116aa 0x5462384c30636 0x21403280210052))))) (q (q (q (q (w 0x6aa01dc00b0092 0x1d45b187470206 0x8400580150106 0x376c3c6881500ca) (w 0xfc6668c470052 0x2ba01ec0490076 0x355435686750c62 0x10fc01e872316f2)) (q (w 0x8dc07d83ef14d2 0x54623803f199a 0x214c00580650042 0xa401d80490f1a) (w 0x2c2618c46807b 0x1d1c1c8403f80ca 0x1a1c00a882d0106 0x214c40a80d91166))) (q (q (w 0x1e3443980290092 0xf4005803b00ca 0x10940e4404b807e 0x17a407488a71a4a) (w 0xfc417f812d163e 0x1a1c6238af90096 0xf443980d91166 0x1e340248ddb007e)) (q (w 0xec416881510a6 0x2c0108029002a 0x355c1f7853e8077 0x42c082403d83ee) (w 0x1a2c4648973131e 0x11340488b2f0d0e 0x1f943f5870d0eaa 0xfe01480150fce)))) (q (q (q (w 0x49c35a8caf0165 0xfc403981ed007e 0xa400a807b007a 0x19462384c31612) (w 0x124010803b0016 0x1f9c15e8d2a807b 0x10fc54281270ac6 0x164274853f0876)) (q (w 0x130c01d801503ee 0x1240058065188e 0x3b405c8b508097 0x49c5168ad5001a) (w 0xfc403981ed007e 0x2c24024803d0096 0xa400a8c470986 0xec00580650042))) (q (q (w 0x646df8c46807b 0xec01e87fb0016 0x16d43a38312807f 0x20b40058021009e) (w 0x1fec0148853002a 0xf401f87230076 0x49c51640218092 0x840148ad5188e)) (q (w 0xf43fd8019007e 0x17c00580650076 0xa74266831c8017 0xa9c39b40218872) (w 0x5402a403b9a1a 0x2a1201ec1eb0052 0x30c4005403f8ada 0x1214287803e8093))))))) (q (q (q (q (q (q (w 0xa423c82330642 0x1e201fc4c30016 0x130c014803f0072 0x225a01cc0151052) (w 0x21bc4668d9f0b5a 0xa4427809f0072 0x1240ee84c30016 0xf63c48c47007a)) (q (w 0xf401fc5af0015 0x12e09f8140807b 0x2a01ec05f0079 0xfc3fb404f9996) (w 0x49c2d78132807f 0x311c014815b0016 0x156024803d007e 0x53c0dd81610139))) (q (q (w 0x56c02a8b130246 0xf40148049007e 0x24545b2889c807f 0xa1c0388c6714e6) (w 0x23c425784e70966 0x2c3c0a7803513a2 0x25fc3b3887d0266 0x27409381931052)) (q (w 0x2c014801510c2 0x1fdc0278049007e 0xe404e4015807a 0x13c01e801510c2) (w 0x16bc02f87f70092 0x56197800b8016 0x2a014c2e50015 0xdac005403986da)))) (q (q (q (w 0xfe139800a807b 0x2a024c2790015 0x5dc005404f82f2 0x15e0b5800a80ab) (w 0x2a032c1750015 0xcf4005407182e2 0x1d60b3800a80e7 0x2a03cc15f0015)) (q (w 0xd14005407b82da 0x2161a4800a8103 0x2a04bc3470015 0xd2c005409d86e6) (w 0x2be00a826c8157 0x2a05fc01502b1 0xda400540bb8176 0x3261b2800a8187))) (q (q (w 0x2a066c2e90015 0xdc400540cf84e2 0x39e1b7800a81b3 0x2a00ac01512a5) (w 0x2b7c00540eb92c2 0x3c6098800a81df 0x2a080c33f0015 0x2abc005410b8502)) (q (w 0x46e546800a821b 0x2a096c1450015 0x2e0c00541319752 0x4d61a1800a8267) (w 0x2a09bcb730015 0x2a7c00541399796 0x51626e800a8283 0x2a0a4cb350015))))) (q (q (q (q (w 0xdf4005414f86f2 0x5665f0800a82ab 0x2a0abc1570015 0x285c005415b994e) (w 0x586168800a82bf 0x2a0b1c1690015 0x6240054167876e 0x5ae67a800a82d3)) (q (w 0x2a0b6c59d0015 0x271c005416f95fa 0x5ce6a7800a82e3 0x2a0bacd1f0015) (w 0x304400541778322 0x5ee3e4800a82f3 0x2a0bec5790015 0x3644005417f88c2))) (q (q (w 0x6460cc800a8313 0x2a0c9c4670015 0x1ac005419599e2 0x6660d8800a80d7) (w 0x2a0ceca370015 0x26d400541ab8856 0x6ce0de800a8363 0x2a0decaeb0015)) (q (w 0x36d400541bf936e 0x70e0e1800a8393 0x2a01bc0370015 0x15fc00540b7816e) (w 0x7362d3800a8397 0x2a0e7cb6f0015 0x71400541d19792 0x71e0e3800a838b)))) (q (q (q (w 0x2a018c0310015 0x292400541d796be 0x776198800a83b3 0x2a0efc9590015) (w 0x365c00541e18f5a 0x79e5ef800a83c7 0x1612005c0dd0015 0x37604e81e10a36)) (q (w 0xc6405d830f071d 0x7863fb889b0177 0x15443081530d29 0x1fdc0f080ab0366) (w 0xd34606889c8367 0x1c7a0f5c08503c6 0x76405880a702ba 0x1e243b381eb009e))) (q (q (w 0x53c42788971052 0x67c00280db0366 0x7841fd831902fe 0x29a0aec7f71136) (w 0x57443e40b18162 0x30c43fb8005008a 0x12ac1eb89fe808b 0x6ce155819a82bb)) (q (w 0x4600880d902ad 0xc1438f80b11725 0x3640a38081142a 0x312422483f903c6) (w 0x213c44b878910de 0x4405d819f01b6 0x464308319061e 0x350449585db09bd)))))) (q (q (q (q (q (w 0x302c020838d0d7e 0x227441483f909f6 0x44427889710de 0xfec0228005033e) (w 0x30c43fb889b01b6 0x502008c05f10fa 0xc4430404581ba 0xe3a008c0110063)) (q (w 0xf60bf803d01ce 0x1432058c0c9026d 0x9ea064caf708fe 0x2bdc28680c90922) (w 0xf8c56840c98986 0x121453483af150a 0x1fda064c4c30192 0x15c450140bb8176))) (q (q (w 0x32a06ec4c305b6 0x2d3424080690606 0x53c01b828d01ba 0x21405580cd060a) (w 0x53c05540cb8632 0x32443040cd806e 0x2ec06580cd01bb 0x1fdc008889b0632)) (q (w 0x2ee61880db07f6 0x32e18c80370221 0x15602a804f0d29 0x54c02a83fb0191) (w 0x1fdc00880cb10c2 0x218202ac89b0176 0x7640538209017a 0x7840028057009e)))) (q (q (q (w 0xdc181831b0176 0x4444d8319029e 0xdc06e80550fee 0x4402a814f07f6) (w 0x30c43fb889b0632 0xdda008c9570062 0xc611881c505ee 0xeec0478a4b018d)) (q (w 0xa2202ac011095e 0x51c0d1879902d6 0x15423980ed13ea 0x1fe409d8ae50956) (w 0x4411b80fb0fd6 0x260a02ac6b90d5a 0xaf445f80550206 0x1fec3fe87ed0022))) (q (q (w 0x1fbc641875480ab 0x7ec27a85170556 0x33c14588fb0236 0xc41918a9902fa) (w 0x3ec02a87e70186 0x443f587fd0fda 0x30cc2dd87f9046e 0x233a018c7750fee)) (q (w 0x4409d803103aa 0x25cc08240318fee 0x25ac34385631192 0x27b202ac2bd11be) (w 0xc202bc40b0092 0x2ba018c7f70b6a 0x1994335823b0442 0x240c13f805b01f2))))) (q (q (q (q (w 0xa9202dc2bd062a 0x5e43aa408f8182 0x10428283f509ea 0x29e36486ad16ce) (w 0x5aa057c0d501e9 0x2543cc853709ea 0x1fb423e8ae50166 0x29c32c88d10206)) (q (w 0x1fac09d8be50592 0x1dc2053c7fb0022 0x306a059c2bd06be 0x18c38682bf01c6) (w 0x29a421f80b30fce 0x1ff43f680fb07de 0x29c3f880c50eaa 0x8dc00887eb0276))) (q (q (w 0x18e3fc87fb0b16 0x1fc45f280950cdd 0x29743f68755018a 0x4ec3fd80630fde) (w 0x16d43fc87eb0ffe 0x1fdc00888cf0b5e 0x4ec0ea80310eea 0xa5459940318fee)) (q (w 0x13c0248057010a 0x361c0a2404f81de 0xaf44c140578242 0x7402d4063813e) (w 0x27c13f899701aa 0xc64005405b857a 0xa1c1eb84a90d2a 0x440b185470202)))) (q (q (q (w 0x166c20689ec814f 0x1a54127803f0216 0xd346d9403f82c6 0x40c1828081109e) (w 0xfc00380491726 0x440b18005014e 0xfe01885b51132 0x17fc143840502d9)) (q (w 0x93c09484970ae2 0x13c34a8319061e 0x21f2053c01102c6 0x17fc259884f091a) (w 0xc3c09484970ae2 0x313c43e40b38632 0x12405581c9109e 0x2e4c34a8103060a))) (q (q (w 0x20a40b180a70166 0xc400285b5007e 0x226c2da88990022 0x125c13d403f8b6a) (w 0x1a54261830f121e 0x58c06580c9009e 0xc401f889b0022 0x1e242da88610b6a)) (q (w 0x1e543cf403f8b6a 0x208425981c30016 0x1ab43648b9b12a2 0x2e2a053c0051056) (w 0x91c1e4879504be 0x6440b3879f0167 0x29c32c81a7028e 0x207c4148cdb000a))))))))) (q (q (q (q (q (q (q (q (w 0x20745b588231b16 0x112402a40a7800a 0x2ee24384a880ab 0x2c0c182130f62) (w 0x2f60af8aa91872 0x2b445ed848f0c31 0x33c04040c1894e 0x29542588227060a)) (q (w 0x31c1dd80c10f86 0x2aa461c80bd185a 0x1ab402a887f02be 0x43c11b80fb0632) (w 0x4404f82bd00ae 0x2f600882bd117e 0x12a412780d90135 0x2c0c182130f4a))) (q (q (w 0x59c0a3827e8187 0x1d72063c7950f4a 0x13d427e809b013a 0x31c25982870a6a) (w 0x15c36480c3108e 0x3ec18c82bd117e 0x31e008810f046e 0x30e00881c30185)) (q (w 0x82c27e8a5907c9 0x3640b980c10eba 0x1e94612816700c2 0x21240028795061e) (w 0xa340074061908e 0x1441678d950136 0x295421f84f50f4a 0xa1c3e185390a6a)))) (q (q (q (w 0xc6c00280610966 0xc6407d80c31092 0xfc11b8011021e 0x2c9c0bd40518062) (w 0x142030c12101e2 0x2245aa8061192a 0x29c05e8849018e 0xfc0088031021e)) (q (w 0x27c02a885a80a3 0x43c02888450137 0x44018803f014e 0x27c02a888280a3) (w 0x14444d80bd90aa 0xfc0088031014e 0x84c05d80fc80a3 0x2aa465d800b0306))) (q (q (w 0x121c14340a783ce 0xeec3b580c10556 0x1ab435c81a5197a 0x2ee439889f10a6) (w 0x51c30d828b0109 0x19643b581a70556 0x29c43980bb198a 0x227c429806101f6)) (q (w 0xc640f38aa91976 0x219411b8011021e 0x446ed803f0062 0x14445280511102) (w 0x5fc037879e80a3 0x2ff441081b102f2 0x254020866f09ea 0x162c02e84b30f2a))))) (q (q (q (q (w 0x1e7441588231b16 0x17604f80051062 0x34a04ac09f00a9 0x9442f286cf06ba) (w 0x110c481800318aa 0x1b9c51a8d01088e 0x21e40f88885117e 0x17415e80950f5e)) (q (w 0x207a02ec09f0632 0x176002805d0136 0xc2f285010c09 0x28d42e28903089e) (w 0x1b2437386ff1bbe 0xf245c54095917e 0x1bc0d5409b848e 0x181427a8ce309e2))) (q (q (w 0x1e940ad81cb0ba6 0x29e42888570332 0x5942ea815109c1 0x1fc6ec8363159e) (w 0x1cec04d80a7108e 0x28d42b1844f0636 0x1b5c37386ff1bbe 0x24c18c86b90d92)) (q (w 0x212465a80950132 0x20745b488511096 0x6bc3d18857000a 0x21140088005103a) (w 0xfc008803100ba 0x162c04a405d80a2 0x27c44b889d10fa 0x174414884f057a)))) (q (q (q (w 0xfc0088031000a 0x2f4417405d80a2 0xc402e889b000a 0xc6c3a4405d8022) (w 0x220444683a706c6 0x66c18d8d2680ff 0x4e401e807d08f2 0x32ec30484f519ca)) (q (w 0x1fc31682ef0bce 0x1a1c45981a7028e 0xc643de888d0722 0x20b415b82b307e2) (w 0x4fc37f8011000a 0x1f645388810d92 0x1fe440813f00fd 0x1f42f38c8d10e5))) (q (q (w 0x1bfc03f835d0c5a 0x229c3de888d0d92 0x20b415b82b31102 0xa9203ec011000a) (w 0x2fc13180010476 0x992000c4d902fe 0x443981a5003e 0x192c32e86bf12e6)) (q (w 0x354111862700fe 0x6a40d3835b06ba 0x19645198391194a 0x223403e88bd0cee) (w 0x220445388530f7a 0x1441682b70632 0xe2c5de40018022 0x22fc364807f003f)))))) (q (q (q (q (q (w 0x214c3de80110002 0x2294002882d114e 0x14402e8ddb10ca 0x601f80110062) (w 0xaf404f80df0611 0xe45be8c250932 0xdc0a7806b069a 0xd3c1f94051800a)) (q (w 0x6641f7879f14d2 0x20c3ac8a5d1042 0x1764158011013e 0x1c4436e844d01c5) (w 0x3ec3ca805d009a 0xc6402888310986 0x207c002882b0022 0xfc0008237000a))) (q (q (w 0x5ac16f404d8062 0x1dba02ec3ef07e6 0x367c21f814b01d2 0x1745ec88770866) (w 0x228c49a88bf0d5a 0x3342035c011013e 0x17453486e3087e 0x18a03ec01107de)) (q (w 0x2a14534405b80b6 0x3344680843f0ac6 0x1b9c02d858b00c7 0xaf4261806b117e) (w 0x22c3d5405b8022 0x1e54035807d00b6 0x8dc26180fb00ae 0x27c45f86e70dae)))) (q (q (q (w 0x181a02bc011057a 0xc36785e506ba 0x111c2218c5504a2 0x162c66889031a02) (w 0x218c43487a700b7 0x1b9c37f811900ae 0x27c02682bd117e 0xfc000831900a2)) (q (w 0x18a026c0110062 0x20c2e640578986 0x22f432283910e2a 0x32d442280570dce) (w 0x13442b881d10a2 0x44002831900a2 0x43c0188001007e 0x245c026c03f0022))) (q (q (w 0x2bc0d340638062 0x9a400e88b30476 0x26bc4b689050d0e 0x9343ea834d0726) (w 0x27c01b8051045a 0x7615e87c11142 0x224400e805b1151 0x1b9c37f88a10f82)) (q (w 0x215415e809f117e 0xfc008803100c6 0x32ea00ec04d0002 0x13601b81e71552) (w 0x2de425186ad1735 0x29743b580830a52 0x1e5434b805d10e6 0x229c43284c301f6))))) (q (q (q (q (w 0x440028319009a 0x227c00c8853046e 0x746ed8899114a 0xfc00880310002) (w 0x186c06c8b768003 0x299427a8589061e 0x1de436486e70082 0x1de400881af000a)) (q (w 0xc418c878d000a 0x760d786e68033 0x1e3c00c80d10f21 0x1e2c3be87831a92) (w 0xc40028779007e 0x6600880010f1a 0x2ddc01cc0391551 0x7402b4041806e))) (q (q (w 0x1043c8858b0efe 0x1de401f878b0632 0x44000878d000a 0x43c780190062) (w 0x14b200cc5af0003 0x3642d081a1025e 0x1c7c18c830f1892 0x411a82b10576)) (q (w 0x7600880310032 0x1a1c0f188c913e5 0x9fc1ca8c49028e 0x7401fc319061e) (w 0xc400c8235013e 0x7600c884f0022 0x12c15b835d0721 0xa92020c6870d7e)))) (q (q (q (w 0x199c0c6823b04d2 0x8ec047404d820e 0x298415b86270cba 0x13402586c9117a) (w 0x234406a8107056e 0x27c02088b3034e 0x12a020c0411192 0x10445f86c9003e)) (q (w 0x227443e831b0e8a 0x16b444b87b5110e 0x116a00fc235109e 0x7c43081090986) (w 0xc40088019003a 0x6444d40018002 0x643c440018002 0x662db80018002))) (q (q (w 0x82c04e80750365 0x16ec000401d808e 0x226415e803e803f 0x1d1425a8002807f) (w 0xc6c1ec813d089e 0x334402b8d0110fa 0xfc44e858b1206 0x21bc45f86c90dce)) (q (w 0x2a40b18695002e 0x72001c899057a 0x1dc22b80ff0906 0xe40e9831b0766) (w 0x58c05480050036 0x5c1c180110062 0x178c4fb401b8002 0x13ec09e8acf0966))))))) (q (q (q (q (q (q (w 0x263c48a805710fa 0x1a24345868d0df2 0x237c44c889d0b16 0x23438f801b1132) (w 0x225c1e380030112 0x5c1c1886f0032 0x2a400881630d2a 0x7c43080010062)) (q (w 0x226a000c0010b62 0x1e22000c001003e 0x602f8001003e 0x622001c2170379) (w 0x84c0de816900de 0x44032819903ba 0x13f464b40178002 0x1f9c3aa87ef0033))) (q (q (w 0x1fec00887eb0fe2 0x8dc07d80170037 0x5e3f685b50022 0x70c24081dd02d1) (w 0x76000801100ca 0x7e03080250d69 0x216442d80190ebd 0x7c4228865103e)) (q (w 0xc640c98b4b003a 0x5c00085b50022 0x660f481cc802f 0x400c80170fed) (w 0x3642cd8616803b 0x77c0ae824f0bf6 0x49c5d388f102b2 0x74087886102c6)))) (q (q (q (w 0x40088019002e 0x5a40b581fa802f 0x440cc81830426 0x4411b80fb0036) (w 0x4b200cc7ed0b6a 0x64003800905d6 0x662da80390022 0x19403d80430219)) (q (w 0xa24216861a8037 0xaac17580e10336 0x6c00c81bf013a 0x8dc00887ed01f6) (w 0x6600085b50072 0x216c38b809100a9 0x764228865103e 0x7403080b30d69))) (q (q (w 0x16d400c83190326 0x6600b80010022 0x1140248bad042d 0x23c40da820d032a) (w 0x40cb81270636 0x6e200fc011021e 0x1e435a820d175a 0xc6c00f807100ca)) (q (w 0x1fdc0cb8861024e 0x400880170032 0x1fe42828dae802f 0x1f9c3aa87ff0ff6) (w 0x1fb401185b50fe2 0x6600b80010022 0x6f4175823101ed 0x47c0dd401f82ee))))) (q (q (q (q (w 0x8e00880b90006 0x2018c001033a 0x6143f740238046 0x1c343fc80fb0146) (w 0x8343f887ff0ff6 0x19c0dd81b7022a 0x8dc1f881bd00de 0x5c0008023001a)) (q (w 0x662da80190022 0x400c813b1611 0x1fda00cc7f70fda 0x6400dc7ed0036) (w 0xaf40a640198002 0x83201fc8bf00a6 0x284033831b02aa 0xc6447881870d6a))) (q (q (w 0xd340e888588083 0x162c578877109f6 0x16d422482bd10c6 0x21a442288651222) (w 0x106020881f10b6 0x22448180b7103d 0x4740a28b510472 0x106020800d029a)) (q (w 0x2e2c12f8b090039 0x48c5a88311005e 0x440208007048e 0x7600c80170002) (w 0x1ab43648b150c85 0x58c09388f100a6 0x2264414887d0892 0x4400e884f10c2)))) (q (q (q (w 0x211200ec0190002 0x9440f885b1b72 0x45a5895f0022 0x20a464b887c8083) (w 0x2644020884f1132 0x1c4032807900f6 0x4400b8019003a 0x4ec01340178002)) (q (w 0x663fb80170fda 0xf1435a85bb02c5 0x2a400ec011024e 0x400b8019179e) (w 0x1c403d8a88804f 0x5c00c80a9004e 0x1ff400bc05f0002 0x9e00b882e8033))) (q (q (w 0x1b2444184490159 0x23c401f88550d5a 0x40088867024e 0x229400c8027002e) (w 0x9e00b8d07002e 0xa841a682630261 0x10645e867718a6 0x19403d80251135)) (q (w 0x1af4021c8670246 0x64023c07100f6 0x5e00b8001004e 0x5a00cc1e5179d) (w 0x1464079401780be 0x5a013c5af008a 0x67400140499866 0x16b400b40038002)))))) (q (q (q (q (q (w 0xbc59e88668097 0x23d44d685d0809b 0x339c03682590c26 0x21842d7812711e2) (w 0x6640b481d10016 0x2e2d780010022 0x6d40e381430419 0x48c18884810376)) (q (w 0x5c022800b000e 0x4402581990092 0x15ec37e400b8002 0x228469c82bb1442) (w 0x220c42a87251152 0x13d40c7820d0636 0x1a40e88189069a 0x2dc17981b50066))) (q (q (w 0xce0cc812711e2 0x1bc0dd8305039d 0xcc2408b4d02c2 0x122c0bf40338332) (w 0xc641278027007a 0x26b412c85a8804f 0x231426b832d13ce 0x8346938027083e)) (q (w 0x71c23c80290286 0x12040bb81bb036a 0x1c0918311133e 0x440cc800b0066) (w 0x12c02480170002 0x9e0938b928017 0xce09385af1725 0x4401985af02c5)))) (q (q (q (w 0x1240058001002e 0xcc35780168067 0xbc59e86ae8067 0xcc00481230376) (w 0x5c00080490016 0xce07b80848017 0x2e00585b1002d 0x49403d80650049)) (q (w 0xf62d78016804b 0x93c2d0852d0341 0x18645c083a4808b 0x1cc5d68b01182e) (w 0x2cf401a83090052 0x1ec03882f300ca 0xb4c1064029824e 0xa4127831b008a))) (q (q (w 0x6e41e18079002e 0xd41848073175a 0x1c41798065167a 0x5e000812700f6) (w 0x22745e386b11465 0x213c44b886f0ece 0x5c4c888290053 0x2c0328079028e)) (q (w 0xf402580490002 0x2a00bc03d10c2 0x1fda01ac001021a 0x2c01a8025804a) (w 0x79435a40358002 0x1ec0328071006a 0x2f3c00b80010016 0x19c0de400b802e))))) (q (q (q (q (w 0x2e02f800a802f 0xd6191831f071d 0x140fa81c1036d 0xd60678034807b) (w 0x11600282310161 0xd4022831f001d 0xf401187fd0646 0x3e0058001000a)) (q (w 0x5240dd81f50171 0x44007800d023e 0x143f6800b0002 0x62c00f400f8016) (w 0x1c00580050022 0x6da007c00f0012 0x140864023814a 0xd6000800f0016))) (q (q (w 0x3c00580050049 0x143f680350002 0x143cb400f8016 0x7a005c00f0016) (w 0x1ad4001400f802e 0x5e00081b101de 0xc01881f70291 0x257a012c00b0002)) (q (w 0x49c0c085ad009e 0x341400b850f004a 0x5e0058b5d0002 0xc605c81f70369) (w 0x6ea01ac0170fd9 0x7640558c590062 0x4400b80e5006a 0x9a00bc00b0002)))) (q (q (q (w 0x7dc05c800d0b6a 0x944788127036a 0x283400580010022 0xc605c81ba804b) (w 0x5e2db80170049 0x1fac386834d1441 0xe417580970fce 0x960de82630022)) (q (w 0x15b4095860d0641 0x9422d83af15ee 0x402c80110986 0x1bc48e87fd0016) (w 0x5c0b481bd019e 0x4d2012c00b0022 0x89c10b82290712 0x40fb8a19036a))) (q (q (w 0x3ec02e40358016 0x8dc008801f021e 0x2f5c534401f8016 0xe62618a851406) (w 0x192401ec4ff1b5d 0x1d543f787f90ffe 0x4400f80390fce 0xd400b8c330016)) (q (w 0x2c06287fd004a 0x7dc018401f8fda 0x340a4811f004b 0x400f87ed0063) (w 0x21d200fc0110016 0x215445288a1010e 0xc6401f86ad0e4a 0x64c48e80270b5e)))))))) (q (q (q (q (q (w 0x257c0348ba7016e 0x9e4788031024e 0xd601c855b19fd 0xd453781091a5d) (w 0x49c2618a2d095e 0x30ea01ac8f1174e 0x215439288a50b16 0xfc37388a11152)) (q (w 0x2e9c01380351996 0x9e47880b70062 0x2c00b801f1222 0x219a018c0110002) (w 0xd600081930632 0x1a94373804110b1 0x162c048844d1876 0x219443188690e2e))) (q (q (w 0x1abc1f8881f108a 0xd400880010073 0x7c01380311432 0x44000800b002e) (w 0x1f6408e8024802f 0x4400f8017001a 0x1e5c006c00b0002 0x2f3c00e8000802f)) (q (w 0x3442006c00d002e 0x6ec3fe80178986 0x340058001024a 0x7e0fb8022803b) (w 0xe200ec01d0fd9 0x93c00b8037141a 0x48c0dd80b5003e 0x2cf45ae8d048047)))) (q (q (q (w 0x6ec0058011038e 0x2400388670002 0x48c0dd802f003e 0x2c006801d0046) (w 0xca012c0110002 0xc2425089e705ea 0x2400381c7167a 0xb401781d7003e)) (q (w 0x9443381230376 0x44006801d0046 0x2f8a003c00b0002 0x4003868503e6) (w 0x5243f640078016 0xac0fc80050006 0x2c00086a118c2 0x4408f800e8007))) (q (q (w 0x43508c61000a 0x143f680030016 0xc02f80068007 0x8a41c480808007) (w 0x1c410c8227042e 0x4001807b00f2 0x1c59c87f6800f 0x2c0fb85b50042)) (q (w 0x5bc00140078002 0x2ce43fe40098002 0x400581f70012 0x16d434a4007800e) (w 0x4001807b00e2 0x6e400b88608013 0x16d4004818b0246 0x2832006c00b0002))))) (q (q (w 0x6b42d68ad5145a 0x19403d800b001a 0x1e00380010006 0x2400380430ff9) (w 0x2a22003c0010006 0x2c0fb801b1672 0x4001807b00e2 0x207c2618a5a8013)) (q (w 0x400d8002801b 0x8a435a87a8801f 0x2c18c8037049e 0x4001807b00e2) (w 0x13fc69a4017801e 0x1e94009893502ea 0x3ac0b881330dc6 0xec07b00e2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,158),(1,154),(2,1581239),(3,15772270784),(4,145),(5,224),(6,9187491974085121990720),(7,182),(8,46),(9,657604719695413264),(10,58034343015762250095968320),(11,2072825),(12,119860660461703),(13,12215115931),(14,5111761502068839300159383991877766),(20,41875428520590416616554220291352690714),(29,864776900563828769),(30,309519165923762277076183547933),(35,136351724069019),(38,9150566927751875518599),(50,14698143899),(56,10671579275),(60,10671595675),(61,10671579283),(84,136903090692231),(92,7600707155339020124207),(107,76170628652453336196546705),(117,87421577379930),(139,9187564039926503956633),(153,864778550032515136),(183,136350113423494),(184,87421577379868),(186,1080951332146298992),(237,7464753769368126177029977337618449),(315,534855082268526168386226962446),(403,1139534414675697817),(469,9150409306712719835270),(785,309519165923766788923356061713),(858,7932924197847889428614),(881,1053922586415644778),(1006,824246703410585742),(1124,3383599),(1178,1134987379708313724),(1209,3383631),(1223,3481969),(1241,932333094467477639),(1302,1121520016703504534),(1386,72543851193611650849718416),(1618,96723363809133160428855328),(1628,7932924198398517723281),(1667,2031823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521637 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x23244b9898f03b5 0x2114431871710ca 0x28b465286870d16 0x2b5400e8123001a) (w 0xc032807b00f2 0x3600580110002 0x24d42d784ff0051 0x51c07581710266)) (q (w 0x34032807b00e2 0x1e401d800f002e 0x1c00480010006 0x24427f8276803b) (w 0x1c7c44e84c307f2 0x213c44b886f0ece 0x7409185af10c2 0xec0078017001a))) (q (q (w 0x19403c800b0012 0x4400380010006 0x1ec03883aa800f 0x1ff2004c0010006) (w 0x40018007008e 0xc18d801a800f 0x219a006c0070002 0x2e200ec07b1972)) (q (w 0x44c3ee801d009a 0x1c0f9800d0ffa 0x1ec038800b0022 0x1e000800300ca) (w 0x1c002c0050035 0x22003c0010006 0x19400b800f0032 0x2600380010006)))) (q (q (q (w 0x5d2006c5b7000d 0x4cc3718935007a 0x6c05480eb02e2 0x1ec0388011001a) (w 0x1c00480d70076 0xc03c800b00ca 0x1ad443040098002 0x2400780a90b5e)) (q (w 0xc003807b00e2 0x1400140098002 0x2600480058002 0x260048d07000d) (w 0x10fc00a86230dc5 0x140ba85b70026 0x135408b80d70a86 0x24d427f807900ca))) (q (w 0x5c4038832700f6 0x240f989b301d6 0xc00080070016 0x240f989b302de) (w 0x400180070016 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h59 h92 h95 h97 h111 h119 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u121 := (R u57 Z2912 57)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u60 := (R u63 (R u59 (R u57 Z3019 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3029 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3030 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3031 57) 59) 63)
  have good : Claims4 f s2521637 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4050,(R u1 Z8 1),(R u1 Z8 1)⟩,Z818,Z1877,Z3177⟩,⟨⟨Z289,Z4137,Z289,Z289⟩,(R u18 Z1087 18),(R (R Z2114 u97 97) u121 121),Z3596⟩,⟨(R Z510 u66 66),(R u82 Z1332 82),Z2341,Z3881⟩,⟨Z679,Z1546,(R (R Z2724 u55 55) u61 61),Z3971⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4069,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z890 18),(R u98 Z1937 98),Z3317⟩,⟨⟨Z328,(R Z4160 u60 60),Z328,Z328⟩,(R (R Z1153 u31 31) u55 55),Z2200,Z3661⟩,⟨Z554,(R u92 Z1437 92),Z2369,Z3913⟩,⟨Z726,(R u34 (R u1 Z1668 1) 34),Z2794,Z3991⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4099 u60 60),(R Z165 u2 2),(R Z165 u2 2)⟩,Z953,Z2013,Z3399⟩,⟨Z383,Z1197,Z2254,Z3759⟩,⟨(R u92 Z607 92),Z1490,(R (R Z2485 u111 111) u128 128),Z3931⟩,⟨Z779,Z1780,(R u119 Z2855 119),(R Z4013 u60 60)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4118 u43 43) u51 51),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1012 82),Z2051,Z3496⟩,⟨(R u65 Z440 65),(R u57 Z1242 57),(R (R Z2299 u47 47) u61 61),Z3829⟩,⟨Z648,Z1525,(R Z2644 u123 123),Z3951⟩,⟨Z795,(R u98 Z1827 98),(R (R u57 Z2937 57) u61 61),(R Z4032 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,Z824,Z1893,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z300,(R Z4142 u51 51),Z300,Z300⟩,(R u82 Z1108 82),(R u34 Z2128 34),Z3615⟩,⟨(R (R Z536 u27 27) u43 43),(R (R Z1393 u95 95) u123 123),Z2354,Z3899⟩,⟨Z700,Z1552,Z2753,(R Z3975 u51 51)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4073 u51 51),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z903 82),(R u98 Z1948 98),Z3325⟩,⟨⟨Z333,(R Z4167 u60 60),Z333,Z333⟩,(R u119 Z1165 119),(R Z2218 u111 111),Z3684⟩,⟨Z558,(R u92 Z1442 92),Z2375,Z3918⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1716 34),Z2804,(R Z3996 u43 43)⟩⟩,⟨⟨⟨Z184,Z4105,Z184,Z184⟩,Z964,Z2019,Z3445⟩,⟨Z400,Z1211,Z2258,Z3764⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),(R (R Z2539 u97 97) u121 121),Z3936⟩,⟨Z783,Z1792,(R (R Z2883 u55 55) u64 64),Z4018⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4123 u43 43),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1039,Z2055,Z3521⟩,⟨(R u65 Z447 65),Z1273,Z2311,Z3835⟩,⟨Z653,Z1530,Z2681,Z3956⟩,⟨Z805,(R u98 Z1837 98),(R Z2991 u60 60),(R Z4036 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4059 u51 51),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z836 1) 18),(R Z1903 u97 97),Z3222⟩,⟨⟨Z310,(R Z4149 u60 60),Z310,Z310⟩,(R u82 Z1115 82),(R u98 Z2151 98),Z3620⟩,⟨Z543,(R u92 Z1425 92),Z2359,Z3903⟩,⟨Z715,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2776,Z3980⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4078,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z910 82),(R (R Z1979 u47 47) u55 55),Z3337⟩,⟨Z341,Z1182,(R (R Z2222 u111 111) u123 123),Z3733⟩,⟨Z565,Z1464,Z2435,Z3922⟩,⟨Z755,(R u98 Z1737 98),(R u127 (R u119 Z2840 119) 127),Z4000⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4109,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z974 18),Z2028,Z3462⟩,⟨Z404,Z1223,Z2266,Z3801⟩,⟨Z631,Z1503,(R u34 (R u18 Z2561 18) 34),Z3942⟩,⟨Z787,Z1799,(R Z2911 u128 128),(R Z4023 u43 43)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4128,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1057,Z2060,Z3538⟩,⟨Z455,(R Z1311 u28 28),(R (R Z2326 u111 111) u125 125),Z3861⟩,⟨Z658,Z1535,Z2696,Z3962⟩,⟨Z809,(R u98 Z1841 98),(R Z3013 u121 121),(R Z4041 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4064,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1916 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z317,(R Z4154 u51 51),Z317,Z317⟩,Z1126,(R u98 Z2158 98),Z3641⟩,⟨Z547,(R u92 Z1429 92),Z2364,Z3908⟩,⟨Z721,(R u92 Z1649 92),Z2787,(R Z3984 u27 27)⟩⟩,⟨⟨⟨Z141,Z4085,Z141,Z141⟩,Z917,(R u119 Z1987 119),Z3380⟩,⟨Z349,Z1189,(R (R Z2247 u43 43) u60 60),Z3741⟩,⟨Z593,(R (R Z1473 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3926⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u127 (R u119 Z2847 119) 127),Z4007⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4114 u43 43),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u92 (R u82 Z1007 82) 92),Z2042,Z3467⟩,⟨(R u1 Z423 1),Z1229,Z2276,Z3813⟩,⟨Z643,Z1510,(R u98 (R u82 Z2587 82) 98),Z3946⟩,⟨Z791,(R u34 Z1811 34),(R u57 Z2922 57),Z4027⟩⟩,⟨⟨⟨Z281,Z4133,Z281,Z281⟩,Z1069,Z2091,Z3568⟩,⟨Z491,(R u92 (R u82 Z1325 82) 92),Z2331,Z3874⟩,⟨Z664,Z1540,Z2706,Z3966⟩,⟨Z813,Z1866,(R u92 Z3112 92),(R Z4045 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4051,(R u1 Z11 1),(R u1 Z11 1)⟩,Z819,Z1880,Z3197⟩,⟨⟨Z293,(R Z4139 u60 60),Z293,Z293⟩,(R u18 Z1095 18),(R (R Z2115 u97 97) u121 121),Z3604⟩,⟨Z512,(R u92 Z1369 92),Z2343,Z3895⟩,⟨Z680,Z1547,(R (R Z2726 u55 55) u61 61),Z3972⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4070,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),Z3318⟩,⟨⟨Z330,Z4161,Z330,Z330⟩,(R (R Z1154 u31 31) u55 55),Z2205,Z3670⟩,⟨Z555,(R u92 Z1438 92),Z2370,Z3914⟩,⟨(R Z746 u47 47),(R u34 (R u1 Z1669 1) 34),Z2799,Z3993⟩⟩,⟨⟨⟨Z172,Z4101,Z172,Z172⟩,Z960,Z2014,Z3405⟩,⟨Z386,Z1200,Z2255,Z3761⟩,⟨(R u92 Z610 92),(R Z1494 u95 95),(R (R Z2486 u111 111) u128 128),Z3933⟩,⟨Z780,Z1781,Z2859,(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4119 u43 43),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1023,Z2052,Z3498⟩,⟨(R u65 Z441 65),(R u57 Z1254 57),(R (R Z2300 u47 47) u61 61),Z3830⟩,⟨Z650,Z1527,Z2647,Z3952⟩,⟨Z796,(R u98 Z1828 98),Z2965,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,Z826,Z1898,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z307,Z4144,Z307,Z307⟩,(R u82 Z1109 82),(R u34 Z2134 34),Z3617⟩,⟨Z539,(R u92 Z1421 92),Z2356,Z3900⟩,⟨Z702,Z1606,Z2755,Z3976⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4074,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z906 82),(R u98 Z1949 98),Z3327⟩,⟨Z334,Z1167,(R (R Z2219 u111 111) u123 123),Z3686⟩,⟨Z559,(R u92 Z1444 92),Z2376,Z3919⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2805,Z3997⟩⟩,⟨⟨⟨Z185,Z4106,Z185,Z185⟩,Z966,Z2020,Z3447⟩,⟨Z401,Z1214,Z2259,Z3793⟩,⟨Z622,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),(R Z3938 u60 60)⟩,⟨Z784,(R Z1795 u97 97),(R (R Z2884 u55 55) u64 64),Z4019⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4124,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1044,Z2056,Z3524⟩,⟨(R u65 Z449 65),(R Z1285 u121 121),(R (R Z2323 u111 111) u125 125),Z3841⟩,⟨Z654,Z1532,Z2682,Z3957⟩,⟨Z806,(R u98 Z1838 98),Z3003,(R Z4038 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4060,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z840 1) 18),Z1905,Z3223⟩,⟨⟨Z314,(R Z4150 u60 60),Z314,Z314⟩,(R u82 Z1119 82),(R u98 Z2152 98),Z3632⟩,⟨Z544,(R u92 Z1426 92),Z2361,Z3904⟩,⟨Z718,(R (R Z1630 u31 31) u64 64),Z2778,Z3981⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4079,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z912 82),(R (R Z1982 u47 47) u55 55),Z3339⟩,⟨Z343,Z1184,Z2223,Z3735⟩,⟨Z569,(R (R Z1469 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),(R Z3923 u27 27)⟩,⟨(R Z772 u111 111),(R u98 Z1739 98),(R u127 (R u119 Z2841 119) 127),Z4003⟩⟩,⟨⟨⟨Z194,Z4110,Z194,Z194⟩,(R u18 Z983 18),Z2031,Z3463⟩,⟨Z405,Z1224,Z2267,Z3803⟩,⟨Z632,Z1504,(R u98 (R u82 Z2577 82) 98),Z3943⟩,⟨Z788,(R u34 Z1801 34),(R u59 (R u57 Z2914 57) 59),Z4024⟩⟩,⟨⟨⟨Z275,Z4129,Z275,Z275⟩,Z1058,Z2064,Z3540⟩,⟨Z462,(R u92 (R u82 Z1316 82) 92),(R (R Z2328 u111 111) u125 125),Z3866⟩,⟨Z659,Z1536,Z2697,Z3963⟩,⟨Z810,Z1850,(R Z3015 u121 121),(R Z4042 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4065,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z318,(R (R Z4156 u51 51) u60 60),Z318,Z318⟩,Z1129,(R u98 Z2160 98),Z3642⟩,⟨Z548,(R u92 Z1430 92),Z2365,Z3909⟩,⟨Z722,(R (R Z1656 u95 95) u128 128),Z2788,Z3986⟩⟩,⟨⟨⟨Z146,(R Z4091 u51 51),Z146,Z146⟩,(R (R Z941 u27 27) u51 51),(R u119 Z1990 119),Z3392⟩,⟨Z353,Z1190,Z2250,Z3745⟩,⟨(R u92 Z594 92),Z1478,Z2472,Z3928⟩,⟨(R (R Z776 u95 95) u111 111),Z1746,(R u127 (R u119 Z2849 119) 127),Z4008⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4115 u43 43),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1008 82),Z2044,Z3488⟩,⟨Z429,Z1230,Z2285,Z3816⟩,⟨Z645,Z1513,(R u119 Z2626 119),Z3947⟩,⟨Z792,(R u34 Z1813 34),(R u59 (R u57 Z2926 57) 59),(R Z4028 u51 51)⟩⟩,⟨⟨⟨Z282,Z4134,Z282,Z282⟩,Z1070,Z2094,Z3589⟩,⟨Z497,(R u92 (R u82 Z1328 82) 92),Z2332,Z3875⟩,⟨Z666,Z1541,Z2710,Z3967⟩,⟨Z814,Z1867,(R u92 Z3113 92),(R Z4046 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4053,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z821,Z1886,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z295 u66 66),Z4140,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1103 82),(R (R Z2116 u97 97) u121 121),Z3613⟩,⟨Z513,(R u92 Z1370 92),Z2345,Z3896⟩,⟨Z691,Z1548,Z2736,Z3973⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4071,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z901 82),(R u98 Z1943 98),Z3319⟩,⟨⟨Z331,(R Z4163 u60 60),Z331,Z331⟩,(R (R Z1155 u31 31) u55 55),Z2211,Z3680⟩,⟨Z556,(R u92 Z1439 92),Z2371,(R Z3916 u60 60)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1714 34),Z2800,Z3994⟩⟩,⟨⟨⟨Z174,(R Z4103 u43 43),Z174,Z174⟩,Z961,Z2016,Z3424⟩,⟨Z395,Z1202,Z2256,Z3762⟩,⟨Z613,(R (R Z1495 u95 95) u125 125),(R Z2487 u128 128),(R Z3934 u51 51)⟩,⟨Z781,Z1789,(R (R Z2880 u55 55) u64 64),Z4016⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4120 u43 43),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1027,Z2053,Z3505⟩,⟨(R u65 Z443 65),Z1262,(R (R Z2302 u47 47) u61 61),Z3831⟩,⟨Z651,Z1528,(R (R Z2671 u51 51) u60 60),Z3954⟩,⟨Z797,(R u98 Z1829 98),(R u57 Z2971 57),(R Z4034 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4057,(R u65 Z28 65),(R u65 Z28 65)⟩,Z829,(R Z1900 u97 97),Z3220⟩,⟨⟨Z308,Z4145,Z308,Z308⟩,(R u82 Z1113 82),(R u98 Z2145 98),Z3618⟩,⟨Z541,(R u92 Z1423 92),Z2357,(R Z3901 u27 27)⟩,⟨Z704,Z1620,Z2756,Z3977⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4075,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z907 82),(R u98 Z1950 98),Z3328⟩,⟨Z335,(R u119 Z1174 119),(R Z2220 u123 123),Z3688⟩,⟨Z560,(R u92 Z1446 92),Z2377,Z3920⟩,⟨Z751,(R u98 Z1735 98),(R u127 (R u119 Z2834 119) 127),Z3998⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4107,(R Z188 u66 66),(R Z188 u66 66)⟩,Z970,Z2021,Z3452⟩,⟨Z402,Z1216,Z2261,Z3794⟩,⟨Z628,Z1500,(R u34 (R u18 Z2557 18) 34),Z3939⟩,⟨Z785,(R Z1796 u97 97),(R u119 Z2891 119),Z4020⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4125,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1048,Z2057,Z3525⟩,⟨(R u65 Z450 65),(R Z1286 u121 121),(R Z2324 u111 111),Z3845⟩,⟨Z656,Z1533,Z2690,(R Z3959 u60 60)⟩,⟨Z807,(R u98 Z1839 98),Z3004,(R (R Z4039 u27 27) u43 43)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4061,Z88,Z88⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z315,Z4152,Z315,Z315⟩,(R u82 Z1120 82),(R u98 Z2154 98),Z3633⟩,⟨Z545,(R u92 Z1427 92),Z2362,Z3906⟩,⟨Z719,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2779,Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4081 u43 43),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z914 82),(R (R Z1983 u47 47) u55 55),Z3341⟩,⟨Z344,Z1186,Z2236,Z3738⟩,⟨Z574,(R (R Z1470 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3924⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1740 98),(R u127 (R u119 Z2843 119) 127),(R Z4005 u51 51)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4112 u60 60),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u92 (R u82 Z998 82) 92),Z2039,Z3464⟩,⟨(R u1 Z417 1),Z1225,Z2268,Z3808⟩,⟨Z633,Z1506,(R u98 (R u82 Z2583 82) 98),(R Z3944 u27 27)⟩,⟨Z789,(R u34 Z1802 34),(R u59 (R u57 Z2915 57) 59),Z4025⟩⟩,⟨⟨⟨Z276,(R Z4131 u60 60),Z276,Z276⟩,Z1063,(R u57 Z2070 57),Z3542⟩,⟨Z486,(R u82 Z1319 82),Z2329,Z3868⟩,⟨Z660,Z1538,Z2699,(R Z3964 u27 27)⟩,⟨Z811,Z1852,(R Z3016 u121 121),(R Z4043 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4067,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z886 18),(R u98 Z1932 98),(R Z3228 u125 125)⟩,⟨⟨Z319,(R Z4157 u51 51),Z319,Z319⟩,Z1132,(R u98 Z2161 98),Z3644⟩,⟨Z550,(R u92 Z1432 92),Z2367,Z3911⟩,⟨Z723,(R u34 (R u1 Z1663 1) 34),Z2789,Z3987⟩⟩,⟨⟨⟨Z158,Z4093,Z158,Z158⟩,Z948,(R Z2006 u111 111),Z3395⟩,⟨Z377,Z1191,Z2252,Z3756⟩,⟨Z595,Z1479,(R (R Z2482 u111 111) u128 128),(R Z3929 u43 43)⟩,⟨Z777,(R (R Z1770 u43 43) u51 51),(R u127 (R u119 Z2850 119) 127),Z4009⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4116 u43 43),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u92 (R u82 Z1010 82) 92),Z2045,Z3491⟩,⟨(R u65 Z434 65),Z1231,Z2294,Z3826⟩,⟨Z646,Z1515,(R u119 Z2627 119),Z3949⟩,⟨Z793,(R u34 Z1814 34),(R u59 (R u57 Z2927 57) 59),Z4029⟩⟩,⟨⟨⟨Z287,(R Z4135 u51 51),Z287,Z287⟩,Z1072,Z2103,Z3591⟩,⟨Z498,(R u92 (R u82 Z1329 82) 92),Z2333,Z3877⟩,⟨Z669,Z1542,(R (R Z2721 u55 55) u61 61),Z3969⟩,⟨Z816,Z1868,(R u92 Z3117 92),(R (R Z4048 u27 27) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4054 u43 43),(R u65 Z24 65),(R u65 Z24 65)⟩,Z823,Z1887,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z296 u66 66),(R Z4141 u51 51),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1107 82),Z2117,Z3614⟩,⟨Z517,(R u92 Z1375 92),Z2351,Z3897⟩,⟨Z695,Z1551,(R Z2751 u125 125),Z3974⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4072,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z902 82),(R u98 Z1944 98),Z3321⟩,⟨⟨Z332,Z4164,Z332,Z332⟩,(R u119 Z1162 119),(R (R Z2217 u111 111) u123 123),Z3682⟩,⟨Z557,(R u92 Z1441 92),Z2374,Z3917⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1715 34),Z2802,(R Z3995 u43 43)⟩⟩,⟨⟨⟨Z176,Z4104,Z176,Z176⟩,Z963,Z2017,Z3439⟩,⟨Z399,Z1210,Z2257,Z3763⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),(R (R Z2538 u97 97) u121 121),Z3935⟩,⟨Z782,Z1790,(R (R Z2881 u55 55) u64 64),(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4122 u43 43) u60 60),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1038,Z2054,Z3506⟩,⟨(R u65 Z446 65),Z1267,Z2309,Z3832⟩,⟨Z652,Z1529,Z2678,(R Z3955 u51 51)⟩,⟨Z804,(R u98 Z1836 98),(R u57 Z2972 57),(R Z4035 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4058,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z833 1) 18),(R Z1901 u97 97),Z3221⟩,⟨⟨Z309,Z4146,Z309,Z309⟩,(R u82 Z1114 82),(R u98 Z2148 98),Z3619⟩,⟨Z542,(R u92 Z1424 92),Z2358,Z3902⟩,⟨Z713,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2757,(R Z3979 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4077 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z909 82),Z1958,Z3335⟩,⟨Z340,(R Z1176 u95 95),(R (R Z2221 u111 111) u123 123),Z3726⟩,⟨Z562,Z1447,Z2380,Z3921⟩,⟨Z752,(R u98 Z1736 98),(R u127 (R u119 Z2837 119) 127),Z3999⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4108 u51 51),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z973 18),Z2025,Z3460⟩,⟨Z403,Z1222,Z2262,Z3800⟩,⟨Z630,Z1501,(R u34 (R u18 Z2560 18) 34),Z3940⟩,⟨Z786,(R Z1798 u97 97),Z2897,Z4022⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4127 u51 51),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1051,Z2058,Z3536⟩,⟨(R u65 Z452 65),Z1288,(R (R Z2325 u111 111) u125 125),Z3854⟩,⟨Z657,Z1534,Z2693,Z3960⟩,⟨Z808,(R u98 Z1840 98),Z3010,(R Z4040 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4063 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1911 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z316,(R Z4153 u51 51),Z316,Z316⟩,(R u82 Z1121 82),(R u98 Z2157 98),Z3635⟩,⟨Z546,(R u92 Z1428 92),Z2363,(R Z3907 u43 43)⟩,⟨Z720,(R u92 Z1644 92),Z2781,(R Z3983 u27 27)⟩⟩,⟨⟨⟨Z139,Z4083,Z139,Z139⟩,(R u82 (R Z916 u66 66) 82),(R (R Z1984 u47 47) u55 55),Z3352⟩,⟨Z346,Z1187,Z2241,Z3739⟩,⟨(R Z590 u28 28),(R (R Z1471 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3925⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1742 98),(R u127 (R u119 Z2846 119) 127),(R Z4006 u51 51)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4113,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z999 82),Z2041,Z3465⟩,⟨(R u1 Z421 1),Z1228,Z2275,Z3809⟩,⟨Z634,Z1507,(R u98 (R u82 Z2586 82) 98),Z3945⟩,⟨Z790,(R u34 Z1803 34),(R u59 (R u57 Z2916 57) 59),Z4026⟩⟩,⟨⟨⟨Z277,Z4132,Z277,Z277⟩,Z1064,(R u57 Z2083 57),Z3543⟩,⟨Z489,(R u82 Z1323 82),Z2330,Z3873⟩,⟨Z663,Z1539,Z2700,Z3965⟩,⟨Z812,Z1854,Z3111,(R (R Z4044 u27 27) u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4068 u43 43),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z887 18),(R u98 Z1936 98),(R Z3229 u128 128)⟩,⟨⟨Z320,Z4158,Z320,Z320⟩,(R (R Z1151 u31 31) u55 55),Z2198,Z3651⟩,⟨Z551,(R u92 Z1433 92),Z2368,(R Z3912 u51 51)⟩,⟨Z724,(R u34 (R u1 Z1666 1) 34),Z2793,Z3988⟩⟩,⟨⟨⟨Z159,Z4095,Z159,Z159⟩,Z952,Z2011,Z3397⟩,⟨Z378,Z1192,Z2253,Z3758⟩,⟨(R u92 Z601 92),Z1481,(R (R Z2484 u111 111) u128 128),Z3930⟩,⟨Z778,Z1777,(R u127 (R u119 Z2852 119) 127),Z4010⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4117 u43 43),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u92 (R u82 Z1011 82) 92),Z2046,Z3495⟩,⟨(R u65 Z437 65),Z1235,(R (R Z2297 u47 47) u61 61),Z3827⟩,⟨Z647,Z1516,(R u119 Z2639 119),(R Z3950 u43 43)⟩,⟨Z794,(R u98 Z1826 98),(R u59 (R u57 Z2928 57) 59),Z4030⟩⟩,⟨⟨⟨Z288,Z4136,Z288,Z288⟩,(R u18 Z1083 18),(R (R Z2111 u97 97) u121 121),Z3595⟩,⟨(R Z509 u66 66),(R u82 Z1331 82),Z2339,Z3879⟩,⟨Z671,Z1545,(R (R Z2722 u55 55) u61 61),(R Z3970 u43 43)⟩,⟨Z817,Z1874,(R (R Z3118 u123 123) u128 128),(R Z4049 u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
