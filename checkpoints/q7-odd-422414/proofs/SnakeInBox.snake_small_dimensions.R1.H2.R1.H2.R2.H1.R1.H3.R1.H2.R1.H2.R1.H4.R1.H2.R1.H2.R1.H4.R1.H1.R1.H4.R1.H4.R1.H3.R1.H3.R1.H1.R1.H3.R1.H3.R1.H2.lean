import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 133603213615283) (lf 1008927827197329564) (lf 1015862)) (node (lf 30238650327059) (lf 35738154893360) (lf 1080994217999302828) (lf 133055537627226)) (node (lf 18144022470681) (lf 1695823) (lf 3178789) (lf 18144022470681)) (node (lf 15637815465) (lf 48934106587159) (lf 117658213859356) (lf 15637815465))) (node (node (lf 92919001391241) (lf 3825655847) (lf 106994141352965631956762658) (lf 117660629778496)) (node (lf 7969714099905612644488) (lf 1876173) (lf 134156727763122) (lf 16241279077)) (node (lf 35736342700049) (lf 53331750412305) (lf 3318163) (lf 35736342700049)) (node (lf 4094009387) (lf 53332287348761) (lf 117658348077086) (lf 4094009387))) (node (node (lf 43433863667727) (lf 106115288604825) (lf 127558852821158) (lf 15704342595)) (node (lf 120409073901723) (lf 14027399367) (lf 942167) (lf 136355683172466)) (node (lf 106113677893777) (lf 123709085556881) (lf 119856431841296) (lf 106113677893777)) (node (lf 25841342136334) (lf 123709622395033) (lf 15435874339) (lf 25841342136334))) (node (node (lf 6493974569610265067656) (lf 1548349) (lf 130307900137643) (lf 119861129461846)) (node (lf 8117414157133615939732) (lf 129207314784459) (lf 68727262249052) (lf 8117414157133615939732)) (node (lf 1876149) (lf 119861130461395) (lf 119856968712216) (lf 1876149)) (node (lf 97318524493969) (lf 1810525) (lf 136351119769646) (lf 97318524493969)))) (node (node (node (lf 1630345) (lf 3825639475) (lf 53332488683600) (lf 117660227125306)) (node (lf 118208171548823) (lf 292766964886405152) (lf 16175177937) (lf 15369764960)) (node (lf 18144022437905) (lf 43985767284750) (lf 3162411) (lf 18144022437905)) (node (lf 58827026571307) (lf 119311441748167) (lf 15369207836) (lf 58827026571307))) (node (node (lf 2885902347) (lf 1515577) (lf 133056612303075) (lf 15369502784)) (node (lf 1269787) (lf 56630687948871) (lf 68727597867093) (lf 1876092)) (node (lf 88521357631641) (lf 62128917192777) (lf 3252619) (lf 88521357631641)) (node (lf 15906218155) (lf 66526963769369) (lf 126454441230366) (lf 15906218155))) (node (node (lf 96217938927759) (lf 1531963) (lf 136905372803303) (lf 1015875)) (node (lf 119859250970779) (lf 14564335817) (lf 712759) (lf 119859250970779)) (node (lf 8265006124671624741008) (lf 8855446076609906966728) (lf 131951059927056) (lf 8265006124671624741008)) (node (lf 96768768655502) (lf 9150593986187708924056) (lf 11677384750) (lf 96768768655502))) (node (node (lf 7674638256168252850312) (lf 68723839311925) (lf 129758144315562) (lf 126458199326806)) (node (lf 17594266632214) (lf 128657491853515) (lf 2040049) (lf 17594266632214)) (node (lf 10847144912192706764834) (lf 6241853525) (lf 128653061865496) (lf 10847144912192706764834)) (node (lf 106114751766673) (lf 53332555816989) (lf 548918) (lf 106114751766673)))) (node (node (node (lf 1368215) (lf 12416622771) (lf 436899747296051232) (lf 126456320278586)) (node (lf 84122774184073) (lf 680003) (lf 16174948529) (lf 133055940280416)) (node (lf 53328528793617) (lf 114363102478478) (lf 3350935) (lf 53328528793617)) (node (lf 90068884532266470469812234) (lf 118761685926086) (lf 133051376877596) (lf 90068884532266470469812234))) (node (node (lf 94568470151309) (lf 66524816023607) (lf 1876195) (lf 133053792796736)) (node (lf 32437673615379) (lf 127008023060679) (lf 136905641320629) (lf 136354877866086)) (node (lf 88521357598865) (lf 132505178595533) (lf 85771570872336) (lf 88521357598865)) (node (lf 15906349229) (lf 123709622509769) (lf 136350046027806) (lf 15906349229))) (node (node (lf 13892837519) (lf 32989308600346) (lf 136904835915945) (lf 13825253454)) (node (lf 121506572230805) (lf 8560262142083443769480) (lf 8120901689) (lf 121506572230805)) (node (lf 417827) (lf 1728595) (lf 85772107743256) (lf 417827)) (node (lf 62126769446959) (lf 50583642390554) (lf 117659421818926) (lf 62126769446959))) (node (node (lf 99516339658901) (lf 106115557187757) (lf 68726792478765) (lf 136353804124246)) (node (lf 88521357615247) (lf 15906480331) (lf 1974465) (lf 88521357615247)) (node (lf 15503581351) (lf 16443416787) (lf 10201563160) (lf 15503581351)) (node (lf 8855301943827497320616) (lf 123709890978005) (lf 15033172022) (lf 8855301943827497320616)))) (node (node (node (lf 10268844169) (lf 12416622741) (lf 15101272225) (lf 136351925076026)) (node (lf 119307280490633) (lf 1679561) (lf 134706483716307) (lf 15436914790)) (node (lf 53328528777241) (lf 53331750412365) (lf 3342661) (lf 53328528777241)) (node (lf 102266259734699) (lf 1777753) (lf 10603642910) (lf 102266259734699))) (node (node (lf 43432789811215) (lf 66524816023593) (lf 1892455) (lf 14362001475)) (node (lf 50031738740763) (lf 14430101703) (lf 991335) (lf 15704490090)) (node (lf 123705863954577) (lf 114912858284177) (lf 102264245534736) (lf 123705863954577)) (node (lf 26941189316623) (lf 119311441666201) (lf 13825064995) (lf 26941189316623))) (node (node (lf 114910844559501) (lf 103366643826858) (lf 59380809351242) (lf 131955220676686)) (node (lf 121506572181645) (lf 50033081278475) (lf 136905641238745) (lf 121506572181645)) (node (lf 1482921) (lf 120410953392339) (lf 102264782405656) (lf 1482921)) (node (lf 62126769446953) (lf 120960977617098) (lf 126455514972206) (lf 62126769446953))) (node (node (lf 1237015) (lf 106115557138589) (lf 132507057873069) (lf 15369715802)) (node (lf 87971601793166) (lf 14027432077) (lf 3187075) (lf 87971601793166)) (node (lf 11879653543) (lf 16443482325) (lf 102265050841116) (lf 11879653543)) (node (lf 32439284424723) (lf 121510733389981) (lf 15704342582) (lf 32439284424723))))) (node (node (node (node (lf 1171593) (lf 12483723443) (lf 1008927827197264028) (lf 105565599039546)) (node (lf 47830836371475) (lf 35738154893344) (lf 1974385) (lf 136354072559706)) (node (lf 18144022470673) (lf 44535523139599) (lf 3309861) (lf 18144022470673)) (node (lf 15637881001) (lf 5973401671) (lf 119857237147676) (lf 15637881001))) (node (node (lf 1812062219) (lf 3825655831) (lf 133606435250403) (lf 119859653066816)) (node (lf 7969822190145161576596) (lf 125358554317000) (lf 133605831098546) (lf 16242221170)) (node (lf 53328528744465) (lf 62127843434513) (lf 3342691) (lf 53328528744465)) (node (lf 11879686315) (lf 66526426882073) (lf 119857371365406) (lf 11879686315))) (node (node (lf 10671497359) (lf 136902151184537) (lf 1044962122311188646) (lf 16107044931)) (node (lf 102265185861787) (lf 14564270279) (lf 942135) (lf 16241361010)) (node (lf 123705863938193) (lf 132505178579089) (lf 123154966773776) (lf 123705863938193)) (node (lf 96768768688294) (lf 136904298930329) (lf 16107044899) (lf 96768768688294))) (node (node (lf 7674566190327676371080) (lf 35738222026781) (lf 129207851638955) (lf 123159664394326)) (node (lf 8117414157133615939724) (lf 129207314800843) (lf 68727262249020) (lf 8117414157133615939724)) (node (lf 125356406571176) (lf 133055269994707) (lf 123155503644696) (lf 125356406571176)) (node (lf 132503030849705) (lf 53332555817045) (lf 11677958190) (lf 132503030849705)))) (node (node (node (lf 1237135) (lf 4094107701) (lf 53332488683552) (lf 119859250413626)) (node (lf 14429659287) (lf 12953460897) (lf 16175177905) (lf 126458870415456)) (node (lf 35736342749209) (lf 114912858300615) (lf 3326251) (lf 35736342749209)) (node (lf 58827831894059) (lf 119311441748119) (lf 126454307012636) (lf 58827831894059))) (node (node (lf 5033517067) (lf 35737953558581) (lf 827491) (lf 126456722931776)) (node (lf 32437673631771) (lf 118211393167559) (lf 68727597867061) (lf 128658296356966)) (node (lf 88521357631633) (lf 62128917192721) (lf 3342711) (lf 88521357631633)) (node (lf 12685025453) (lf 123709622509781) (lf 128653464518686) (lf 12685025453))) (node (node (lf 113810124972175) (lf 33539064422427) (lf 132506789404873) (lf 117661569302606)) (node (lf 121506840682651) (lf 15638077641) (lf 13798705061769037660214) (lf 121506840682651)) (node (lf 8265006124671490523280) (lf 8855446076609906966672) (lf 133050571571216) (lf 8265006124671490523280)) (node (lf 96218677297294) (lf 1794139) (lf 105564793733166) (lf 96218677297294))) (node (node (lf 7674638256168252833928) (lf 68723839311917) (lf 129207784521898) (lf 128657222615126)) (node (lf 17594266632206) (lf 128657491869899) (lf 2040033) (lf 17594266632206)) (node (lf 11745435815) (lf 7852466261) (lf 131951596797976) (lf 11745435815)) (node (lf 132503030833297) (lf 68725718605853) (lf 13825065014) (lf 132503030833297)))) (node (node (node (lf 1630359) (lf 12685058227) (lf 15101305049) (lf 128655343566906)) (node (lf 101715094462613) (lf 811075) (lf 1990771) (lf 136354475212896)) (node (lf 53330676293663) (lf 114363102445710) (lf 3178821) (lf 53330676293663)) (node (lf 102816082665643) (lf 118761685926038) (lf 136349911810076) (lf 102816082665643))) (node (node (lf 1171471) (lf 66524279136281) (lf 1908965) (lf 136352327729216)) (node (lf 50029859659795) (lf 14430052551) (lf 134706483601589) (lf 15436054630)) (node (lf 106113677910169) (lf 114912858316945) (lf 86871082516496) (lf 106113677910169)) (node (lf 15906218125) (lf 136904298930391) (lf 10604216350) (lf 15906218125))) (node (node (lf 13892968591) (lf 103916399648939) (lf 9150666052579048063176) (lf 15369617486)) (node (lf 103914386186381) (lf 1663051) (lf 66528305946681) (lf 103914386186381)) (node (lf 811043) (lf 63228026200147) (lf 86871619387416) (lf 811043)) (node (lf 62125695688721) (lf 50033282596890) (lf 119858445107246) (lf 62125695688721))) (node (node (lf 117108525703317) (lf 106115557187741) (lf 68727060930637) (lf 14362312790)) (node (lf 720663361889681550) (lf 13758980237) (lf 1843393) (lf 720663361889681550)) (node (lf 1384489) (lf 14295916693) (lf 86871887822876) (lf 1384489)) (node (lf 8855301943827363070096) (lf 123709890977997) (lf 827446) (lf 8855301943827363070096)))) (node (node (node (lf 11342585993) (lf 12685058197) (lf 1013430876934635680) (lf 12483264570)) (node (lf 119309428007061) (lf 1745097) (lf 133605898215603) (lf 15705350250)) (node (lf 35736342732817) (lf 53331750412361) (lf 3293515) (lf 35736342732817)) (node (lf 128654538801323) (lf 53332287348821) (lf 102265185058846) (lf 128654538801323))) (node (node (lf 43433863553039) (lf 66524816023577) (lf 6912794663) (lf 14630469699)) (node (lf 102815008792731) (lf 15503843527) (lf 991319) (lf 133057014022256)) (node (lf 123708011454623) (lf 132506252353743) (lf 105562780467216) (lf 123708011454623)) (node (lf 26391433527334) (lf 136903762043033) (lf 14362001443) (lf 26391433527334))) (node (node (lf 97317584773257) (lf 103366643826842) (lf 59380809351210) (lf 133054732320846)) (node (lf 121508719730837) (lf 99740291233316286277107722) (lf 16712016089) (lf 121508719730837)) (node (lf 1876137) (lf 133605092925651) (lf 105563317338136) (lf 1876137)) (node (lf 62126769446929) (lf 120960977617050) (lf 128654538260526) (lf 62126769446929))) (node (node (lf 30238650343447) (lf 106115557073053) (lf 130307900154029) (lf 126458467762266)) (node (lf 87971601760398) (lf 15906611405) (lf 3293443) (lf 87971601760398)) (node (lf 15637749927) (lf 14832803989) (lf 105563585773596) (lf 15637749927)) (node (lf 63225878470707) (lf 123709890928797) (lf 16107044918) (lf 63225878470707))))) (node (node (node (node (lf 1237129) (lf 16241819827) (lf 995415378645057692) (lf 12482797626)) (node (lf 47832447049751) (lf 35738154827808) (lf 62129722499121) (lf 14630748250)) (node (lf 35736342749213) (lf 43985767317574) (lf 3326245) (lf 35736342749213)) (node (lf 8560118009301034123400) (lf 5973401623) (lf 123155772080156) (lf 8560118009301034123400))) (node (node (lf 2885804043) (lf 3691405351) (lf 128658297356515) (lf 123158187999296)) (node (lf 7969822190145161576584) (lf 1630279) (lf 2007157) (lf 16644874360)) (node (lf 53330676293657) (lf 62128917192781) (lf 3309941) (lf 53330676293657)) (node (lf 12684992683) (lf 66526963769429) (lf 123155906297886) (lf 12684992683))) (node (node (lf 11745239183) (lf 136901614182553) (lf 127558852591782) (lf 16241279043)) (node (lf 119857371906203) (lf 15638012103) (lf 843863) (lf 16644014200)) (node (lf 106113677861009) (lf 123709085524113) (lf 126453501706256) (lf 106113677861009)) (node (lf 792729753094504590) (lf 136903761928345) (lf 16643981347) (lf 792729753094504590))) (node (node (lf 7674638247921714299016) (lf 68723839311931) (lf 129758144512202) (lf 14362124374)) (node (lf 8117414157133615890572) (lf 119860593524939) (lf 68727262117948) (lf 8117414157133615890572)) (node (lf 1368103) (lf 133055538430163) (lf 15369175064) (lf 1368103)) (node (lf 106114751783057) (lf 53332555817037) (lf 12482723894) (lf 106114751783057)))) (node (node (node (lf 1368207) (lf 7852204085) (lf 53332488618016) (lf 123157785346106)) (node (lf 14429708439) (lf 869298094524989600) (lf 16175145169) (lf 128657893703776)) (node (lf 53328528793625) (lf 114363102478534) (lf 3162419) (lf 53328528793625)) (node (lf 58827026554891) (lf 119311441649815) (lf 128653330300956) (lf 58827026554891))) (node (node (lf 95118293082253) (lf 35737953558569) (lf 893029) (lf 128655746220096)) (node (lf 50029859676187) (lf 127007486189767) (lf 112434528969722038816768052) (lf 131956831289446)) (node (lf 106113677910173) (lf 101553901283135817486237712) (lf 3187075) (lf 106113677910173)) (node (lf 11879686285) (lf 136903762043093) (lf 131951999451166) (lf 11879686285))) (node (node (lf 113811198713999) (lf 32989308665898) (lf 132506789404841) (lf 119860592590926)) (node (lf 86322065875085) (lf 15638143177) (lf 2039929) (lf 86322065875085)) (node (lf 319523) (lf 8855446076609906933904) (lf 136349106503696) (lf 319523)) (node (lf 1450033) (lf 50583642456138) (lf 11677491246) (lf 1450033))) (node (node (lf 1812127763) (lf 68723839311901) (lf 1941613) (lf 131955757547606)) (node (lf 17594266599438) (lf 14027432139) (lf 2040001) (lf 17594266599438)) (node (lf 127005338443943) (lf 14564368595) (lf 133051108442136) (lf 127005338443943)) (node (lf 106114751733905) (lf 68725987057741) (lf 14362001462) (lf 106114751733905)))) (node (node (node (lf 1630375) (lf 16443154611) (lf 15101304993) (lf 131953878499386)) (node (lf 119309428007063) (lf 630857) (lf 7852679267) (lf 15033401440)) (node (lf 18143888220177) (lf 113813011087502) (lf 3227973) (lf 18143888220177)) (node (lf 129205167038635) (lf 118761685827734) (lf 10469998620) (lf 129205167038635))) (node (node (lf 17043571204107) (lf 66524816023605) (lf 1941733) (lf 12885917760)) (node (lf 32437673615371) (lf 15503794375) (lf 1117027413064843444) (lf 131957099724906)) (node (lf 123705863954585) (lf 123709085573321) (lf 95667175669776) (lf 123705863954585)) (node (lf 8707709976289488486540) (lf 123709622509721) (lf 442403) (lf 8707709976289488486540))) (node (node (lf 113811198828687) (lf 103916399648923) (lf 9150666052578913616040) (lf 126457662455886)) (node (lf 121508719763613) (lf 50033081294923) (lf 16712114409) (lf 121508719763613)) (node (lf 10773348927599370633250) (lf 63228026183699) (lf 95667712540696) (lf 10773348927599370633250)) (node (lf 62126769446957) (lf 121510733439131) (lf 123156980039726) (lf 62126769446957))) (node (node (lf 116560313385109) (lf 103916399665309) (lf 68727060930605) (lf 123159932829786)) (node (lf 720663361889681550) (lf 14832771277) (lf 136355549806784) (lf 720663361889681550)) (node (lf 3825541159) (lf 14832836821) (lf 95667980976156) (lf 3825541159)) (node (lf 1466419) (lf 123709890977949) (lf 1876022) (lf 1466419)))) (node (node (node (lf 13490069641) (lf 16443220149) (lf 1859683) (lf 12885450816)) (node (lf 119309428007049) (lf 1876169) (lf 134156727894226) (lf 16107044965)) (node (lf 53328528777233) (lf 62127843434569) (lf 3244369) (lf 53328528777233)) (node (lf 128655344107691) (lf 53332287348809) (lf 105563719991326) (lf 128655344107691))) (node (node (lf 25840603750411) (lf 106115288703129) (lf 128108608643271) (lf 15033172035)) (node (lf 120407194837147) (lf 15503909063) (lf 991287) (lf 136355548954736)) (node (lf 88521223381137) (lf 123709085573265) (lf 113259361976336) (lf 88521223381137)) (node (lf 26391433527310) (lf 123709622493337) (lf 14630469667) (lf 26391433527310))) (node (node (lf 114910844559497) (lf 103366643761306) (lf 59380809154602) (lf 136353267253326)) (node (lf 6936696433977169445004) (lf 120410416455883) (lf 16712016057) (lf 6936696433977169445004)) (node (lf 1482925) (lf 133605361361107) (lf 113259898847256) (lf 1482925)) (node (lf 97318524526737) (lf 120960977551514) (lf 131953073193006) (lf 97318524526737))) (node (node (lf 47830836387863) (lf 864795044787683500) (lf 1080994218402152652) (lf 128657491050586)) (node (lf 87421510402190) (lf 14832738445) (lf 3326211) (lf 87421510402190)) (node (lf 12416589993) (lf 9003002018649834406036) (lf 10469531676) (lf 12416589993)) (node (lf 92487031301390908245950482) (lf 123709890863261) (lf 16241279030) (lf 92487031301390908245950482))))) (node (node (node (node (lf 1368201) (lf 1482805) (lf 1843297) (lf 113262180548666)) (node (lf 10671562903) (lf 35737886392352) (lf 16175177961) (lf 15033213024)) (node (lf 53328528793629) (lf 43985767317518) (lf 3162407) (lf 53328528793629)) (node (lf 1400875) (lf 5839151127) (lf 10469810204) (lf 1400875))) (node (node (lf 5033287691) (lf 252231819058266134) (lf 133056343867619) (lf 12885729344)) (node (lf 7969822190145161560200) (lf 56630151028807) (lf 68727597867123) (lf 1015909)) (node (lf 53330676293649) (lf 53331750395921) (lf 3342709) (lf 53330676293649)) (node (lf 11611234445) (lf 66526963769417) (lf 15369224222) (lf 11611234445))) (node (node (lf 13892722831) (lf 1116998273120764072) (lf 127008761233574) (lf 16643981379)) (node (lf 119859250954395) (lf 13490512009) (lf 843831) (lf 119859250954395)) (node (lf 123705863905425) (lf 132505178546321) (lf 128652524994576) (lf 123705863905425)) (node (lf 96768768688270) (lf 9150593986187843240136) (lf 1015843) (lf 96768768688270))) (node (node (lf 7674638256168252850316) (lf 68723570860061) (lf 129758144512170) (lf 15369683030)) (node (lf 1302559) (lf 128656686547147) (lf 68726725247036) (lf 1302559)) (node (lf 56628540203047) (lf 133055538446547) (lf 126454038577176) (lf 56628540203047)) (node (lf 132503030849681) (lf 68725987057755) (lf 12885426230) (lf 132503030849681)))) (node (node (node (lf 1630351) (lf 7852236853) (lf 53332220182560) (lf 15369453626)) (node (lf 117658348617879) (lf 614467) (lf 16175145137) (lf 131956428636256)) (node (lf 35736342749201) (lf 936862535504150670) (lf 3309875) (lf 35736342749201)) (node (lf 90067113590792198824411146) (lf 118211661586583) (lf 131951865233436) (lf 90067113590792198824411146))) (node (node (lf 112710479126669) (lf 35737953558553) (lf 958565) (lf 131954281152576)) (node (lf 50031738724379) (lf 13893181639) (lf 136905641320661) (lf 133056342933606)) (node (lf 123705863954589) (lf 123709085573325) (lf 83572547584016) (lf 123705863954589)) (node (lf 15906250925) (lf 119311441764505) (lf 133051511095326) (lf 15906250925))) (node (node (lf 11745353871) (lf 32989308665882) (lf 136904835915977) (lf 123159127523406)) (node (lf 103914386186389) (lf 15638012041) (lf 8121131065) (lf 103914386186389)) (node (lf 352291) (lf 8855446076609772716176) (lf 9664692240) (lf 352291)) (node (lf 35737416622097) (lf 50583642456090) (lf 113261375242286) (lf 35737416622097))) (node (node (lf 3422773267) (lf 106115557187765) (lf 68727060930667) (lf 133055269191766)) (node (lf 88521357615255) (lf 14832738507) (lf 1974497) (lf 88521357615255)) (node (lf 15503532199) (lf 14832804051) (lf 136349643374616) (lf 15503532199)) (node (lf 132503030800529) (lf 68725987057693) (lf 14630469686) (lf 132503030800529)))) (node (node (node (lf 891803995751956616) (lf 12685090997) (lf 15101272273) (lf 133053390143546)) (node (lf 101715094446217) (lf 11953940565911115726914) (lf 7718330419) (lf 15435874405)) (node (lf 35736342732825) (lf 1712209) (lf 3293509) (lf 35736342732825)) (node (lf 129205167055019) (lf 118211594469526) (lf 95668115193886) (lf 129205167055019))) (node (node (lf 25840603766799) (lf 35737953443865) (lf 2007269) (lf 13825065027)) (node (lf 50029859659787) (lf 127008023109831) (lf 991347) (lf 136355146301546)) (node (lf 106113677910161) (lf 132505178595529) (lf 9664118800) (lf 106113677910161)) (node (lf 1433647) (lf 136903762043081) (lf 12885426211) (lf 1433647))) (node (node (lf 114910844559503) (lf 102816351084699) (lf 1925227) (lf 128656685744206)) (node (lf 103914386137229) (lf 58829979639883) (lf 16712114393) (lf 103914386137229)) (node (lf 1417385) (lf 102158438002440724053245970) (lf 10200989720) (lf 1417385)) (node (lf 35737416572945) (lf 120410684874907) (lf 15369355310) (lf 35737416572945))) (node (node (lf 116560313417877) (lf 103916399599773) (lf 132507057873101) (lf 14630559834)) (node (lf 87971601793174) (lf 15906513101) (lf 3162371) (lf 87971601793174)) (node (lf 3825606697) (lf 16443449557) (lf 10469425180) (lf 3825606697)) (node (lf 32439284441139) (lf 121510733455517) (lf 15435874358) (lf 32439284441139)))) (node (node (node (lf 13490135177) (lf 9002857885867424759956) (lf 106993846205060452603936802) (lf 113262583201856)) (node (lf 6789122479188201341064) (lf 1745101) (lf 134156727894194) (lf 16108003440)) (node (lf 53330676293661) (lf 62128917192783) (lf 3342675) (lf 53330676293661)) (node (lf 1417261) (lf 66526963769431) (lf 113260301500446) (lf 1417261))) (node (node (lf 43432789794827) (lf 136901614280857) (lf 127558852821190) (lf 15435874371)) (node (lf 120409073885339) (lf 1646665) (lf 942183) (lf 16107143280)) (node (lf 106113677893785) (lf 132505178595473) (lf 117657408552976) (lf 106113677893785)) (node (lf 26391433494542) (lf 136903762026649) (lf 15033172003) (lf 26391433494542))) (node (node (lf 114910844690577) (lf 102816283967642) (lf 58830449360938) (lf 13825441870)) (node (lf 8117288054694580748428) (lf 129206509478091) (lf 1121530463204868280) (lf 8117288054694580748428)) (node (lf 1876141) (lf 133605361377491) (lf 117657945423896) (lf 1876141)) (node (lf 132503030849709) (lf 120410617757850) (lf 133052584837166) (lf 132503030849709))) (node (node (lf 47832447000599) (lf 1581121) (lf 1080994218402152620) (lf 131956025983066)) (node (lf 1318945) (lf 8707854109071898132620) (lf 3350935) (lf 1318945)) (node (lf 11879653513) (lf 1761367) (lf 113260167282716) (lf 11879653513)) (node (lf 92487031319405306755432466) (lf 1008927827197329612) (lf 16643981366) (lf 92487031319405306755432466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1752363c35f0721 0x172a364c54303a6 0x14ea365c1d303b6 0x1b2e365853503a2) (w 0xa8a366c31f0609 0xb0418846cf8592 0x22c1ca46d1862a 0x1b560e782868da7)) (q (w 0x15aa36bc3a90acd 0x1b6635e868f0752 0x13436dc3330621 0x1ac436b868a8dbb) (w 0x1b7e054825a8daf 0x1b8611781db050d 0x10fa371c0b90c19 0x2c1ca46e58846))) (q (q (w 0xe5a374c3130dcf 0xee415146eb8116 0x1bbe089840e8ddb 0xc52378c00d0625) (w 0xb8c1ec46f38016 0x1bde0bd84548deb 0x1b3a37cc35f07b1 0x1bf618986fb85da)) (q (w 0x1bfe19983390545 0x103a380c1970395 0x7441434703862e 0x19fc1f4858e8e0b) (w 0x165c0cb859a8e0f 0xcac091840e8e13 0x1c3605c80ea8e17 0x12ec2e8470f8226)))) (q (q (q (w 0x13242ff47118bc2 0x12f42f647138976 0xc5238ac7130ce2 0x12f42fb46fd8dfa) (w 0x131c35847178972 0x6f238bc7170bfe 0x43c2a147198316 0xe7c207471b8226)) (q (w 0x1c7e0b884448e3b 0x1432390c13901f5 0x5540fe85010a5a 0xe4c1bb849c83fb) (w 0x994140450d86b6 0x1c960e881ba8e47 0x1c9e16082c90729 0x3b236fc2610dbd))) (q (q (w 0x1cae086872980f6 0xa0a108c2110405 0x4ec07d472d84ca 0x1cbe1b686fa8277) (w 0x3ea398c23d02c5 0x22407b47338112 0xa5c27f85188e6b 0xadc18647378a0a)) (q (w 0x1cc612087308e73 0xa8a376c3af0dd9 0x7d4127432f865e 0x197425e85ea8e77) (w 0x1cfe26485e68e7b 0x13242d047418c42 0x8c433847438b32 0x1d1e31087458bda))))) (q (q (q (q (w 0x17fa3a4c4c90c01 0x1d2e2f885ed073e 0x17c431282310d25 0x1d3e33381628e9b) (w 0x58a3a8c513052d 0xf0c38a47538d52 0x12f42d843c3876a 0x13fc28247558b32)) (q (w 0x10dc24f44ff82aa 0x11a23abc4310a0b 0x12f43194759832e 0x12f4349475b8bce) (w 0x108c233475d8be2 0x1d8615583128ebf 0x1d8e0b6844d0889 0x86c1bd80db00ed))) (q (q (w 0x1d9e06780768ecb 0x1da613282630b29 0x1dae2c882630c2d 0x1db621884370939) (w 0xb243b7c2ed069d 0x17823b8c313062a 0x19d23b9c5d1073e 0x1dd62c2869507d6)) (q (w 0xd3a3bbc44b05a1 0xc4a1a7c29b053e 0x7ec12747798576 0x1df6237845a8ef7) (w 0x1dfe044812901ed 0x1e060ab815d048d 0x19ea3c1c2b9002d 0x13823c2c5ef02ce)))) (q (q (q (w 0x60c168478788de 0x1e26237845c8307 0x13da3c5c3170625 0x4280878d8a5a) (w 0x6240c6878f82aa 0x30402185408313 0x13e427b8000831b 0x13e623784e689ef)) (q (w 0x9423c8c0130625 0x6723c9c1c7030e 0x73414347958346 0x8bc118856e8f2f) (w 0x1e6e19b82a28f33 0x109a3cec1670381 0x14407d44278862 0x1e8617183148f3f))) (q (q (w 0xa1a3d1c167037d 0x5fc3c147a58462 0xcc0de478382f2 0x6940d581c68f4f) (w 0x1eae0bc81c68f53 0x1522208c32b0821 0x6dc0e885dd039e 0x1ebe0c3825e8f5b)) (q (w 0xe52119c2330c65 0x106407b47b18556 0x1ed615b83148f67 0xf623dbc3f30545) (w 0x99c2bd47b987e6 0x4400a83968f77 0x1efe1ba82a28f7b 0x7ca3e0c0510c3d)))))) (q (q (q (q (q (w 0xeac1ca47c382ba 0x1cbe39783948f8b 0x1f1e1d583b10545 0xf6a3e4c2b9072d) (w 0xdbc15147cb85de 0x1f3e00783108f9b 0xcba3e8c3f10f6d 0x15418a432f866a)) (q (w 0x43c68512866b 0x7e43c74513852e 0x1cdc0aa41f783ee 0x1096218842483f3) (w 0x1006200829f0805 0xe4a201c32b081d 0x1bb4369473786be 0x1f4e1bc849c8f1b))) (q (q (w 0xa123eac35d07b6 0xdc29b47d784c6 0x1f2e3e583de8fb3 0x144a3edc265049d) (w 0x111216ac2d505b2 0xf6216cc2cb0582 0x11bc22c451385ce 0x1f7605c80e888b3)) (q (w 0xf423efc3850815 0xef415147e18172 0x2b41e843bd8782 0xb5c22f43c185ae) (w 0x1f9601c80ea8fc7 0x19a3f3c0ab01d1 0xe5a3f4c06b0006 0xf9c1e847eb856e)))) (q (q (q (w 0x1eae3d581ca8fdb 0x17623e7c7cf0619 0x4c407d47ef8972 0x1fce16e86da8fe3) (w 0x174a3fac0bd01f1 0x11e422a47f786be 0x1fe625984af02c6 0x1fee01c8321060d)) (q (w 0x3a23fec03901d9 0x113422047ff810a 0x200e18d840e9003 0x102a402c3e70815) (w 0x4342aa480787c2 0x202e1f7840a9013 0x27a28cc519052d 0x5bc400480d8032))) (q (q (w 0x1102400c1630902 0x204621f880f802a 0x12cc40081570ff2 0x1fe614f8423093a) (w 0x1022400c3170819 0x13ac2ea481387ce 0x205e26385c8902b 0x20661c880130725)) (q (w 0x102a40bc8170bb1 0x2e43ed481b824a 0x207618b84088fb7 0x176240fc4c50ba1) (w 0x1bca410c5d1098a 0x1dca411c7c90572 0x47c205482589d2 0x20a60898282904f))))) (q (q (q (q (w 0x205a415c2570331 0x13823fcc5d70ff2 0xe64204482d894a 0x12e42f0482f9032) (w 0x20ce18f84089063 0x58c25a84511021 0x108c24e84a3042a 0x1fe4151847b102e)) (q (w 0x99412647f98bae 0x20de05c83ce906b 0x207241cc2f70f9d 0x4442cb481d87ce) (w 0xf9c1e6483b8a6a 0x20fe16983cc907b 0x1722420c37106c1 0x21162e888438992))) (q (q (w 0x224423c04301f5 0x49c2cb85550a6a 0x103407f8113024a 0x212e27685cb1093) (w 0xbdc39c85cf063e 0x17441ad82a305e2 0xf9c40b87f90bae 0xd7c42248439086)) (q (w 0x210c2f1484d8ff2 0x210e42685d30bba 0x2052426c19908d5 0x20ac1ee48439086) (w 0xbc417d847b08d6 0x20ae211835d0546 0x204228ac515052d 0x103a427c15708aa)))) (q (q (q (w 0x1bdc223485181fe 0xd843fc46f7887e 0x108c37b82bd0796 0x214e42188170bae) (w 0x214c14f884f0901 0x210c40b85d70846 0x56422a880e90a7 0xd74415849f096a)) (q (w 0x210c37b88530ba6 0x205c21187f90bae 0xaec3788446901f 0xb94426482b8846) (w 0x204422681630402 0x1dcc40e48438846 0x178c277882b0baa 0x174c24f84e91086))) (q (q (w 0xa8c1ae835b06e2 0x175c407847908ee 0x1dce40b84230ff2 0x20ba3fcc0a9079d) (w 0xc7c409480f863e 0x207616f88229027 0x173a404c8090b2d 0x20641cc85dd1026)) (q (w 0x175c151881d0bc6 0x208c40785ce9027 0x174c17083d907c2 0x17742eb82a31026) (w 0x1ec074480f902a 0x172c09385349027 0x207600c8062902b 0x1ee2407c80f1041))))))) (q (q (q (q (q (q (w 0x145c14b47b985c2 0x128c10a84b4852f 0x1fbc2f04517893a 0x203e274880f0fdf) (w 0x1fba415c08d108d 0xe418347ef901e 0x20be1f3840c901f 0x2062421c3990815)) (q (w 0x1fbe3f78821075a 0xdf2410c0af07a1 0xeac40c437d80e6 0x3dc00580f8909b) (w 0x1e7a42ac0bb10a7 0xb94232479f810e 0x17643f7883090af 0x20c61d484088fdf))) (q (q (w 0x1bd242cc3751031 0x9cc12d485b87e2 0x95c427819890bb 0x1bdc15d82e507b6) (w 0x127414f8379095e 0x213e2eb84ef0946 0x175c42784eb0a2d 0x1fbc3af842308ca)) (q (w 0x2064388484f8ee6 0x217e24e84af06ee 0x217a430c2b70721 0x1b3242fc7ef0846) (w 0x175c37b8863854a 0x2042432c5cf0bba 0x219624e886509aa 0xb7c43284e90a2d)))) (q (q (q (w 0x213c2ea885f0546 0x108c23282d30bae 0xc223f7c7730fde 0x8bc143484f854a) (w 0x12d621b84b490bf 0x1152229c43308a5 0x10d424044558866 0x11f621a847c8903)) (q (w 0xb6a21ac43508fd 0x53c0c842db851e 0x11fe21784ac8323 0xd5a0ffc15103fd) (w 0x53c0c743578522 0x5a60a68168831f 0x107a210c1530841 0x5440fe441f82a6))) (q (q (w 0x6260a7818883fb 0x216ac28f05a9 0x13f400044ad89f6 0x13ee28081548003) (w 0x132a0aac50302a9 0x14b428344cb8a56 0x1406296850889fb 0x146a281c5290a29)) (q (w 0x148425645078a42 0xa5e2908296895b 0x2284c5110a15 0xa4c21040018a22) (w 0x107e149841e8843 0x107a210c42b0841 0x10c4214441f8856 0x10ae08887e48853))))) (q (q (q (q (w 0xf32285c2bd06c1 0x6940cd451185ae 0xf3a28ac25f04b6 0x92c22e451b8dbe) (w 0x14a613282848a43 0x1f3a287c4ad0a1d 0x2b43ff452b85ba 0x1b7e1b787d28a5b)) (q (w 0x1f4e24f83710945 0xc32432c2d708b1 0x12f42e4486785d2 0x13ac435c5e110d3) (w 0x21be20e845890db 0xa22438c2bb0629 0xc8c40748738476 0x21d61a884a0901f))) (q (q (w 0xe5a43bc08501d9 0xd5416a4879857a 0x2be05783ce85ab 0x11ac1aac1a90901) (w 0xe5243ec46510f7 0x484143487f80f2 0x220e17183dc9103 0x1cca442c3d70f9d)) (q (w 0x23407d4887826a 0x222e16b83049113 0x11ce23a847303f1 0x3b2440c23b1101) (w 0x13042e8488d80fa 0x21f6171887c911f 0x224605683eb079d 0xe5a449c07501c9)))) (q (q (q (w 0x20fc2324895801e 0x22661a88510912f 0xf3244dc0890725 0xd4444b489d86a2) (w 0xe4244bc7ef0846 0x1b341e682a506a2 0x227e1b28390879b 0x10fa450c351079d)) (q (w 0xaf436948a38562 0x229621185168da7 0x1fba453c42308c9 0x22a62eb82a306ba) (w 0x1192455c04301f1 0x1baa456c47705c2 0x9c16d48af857a 0x18a013c309060a))) (q (q (w 0x22c40442db85e6 0xd7c40c4809811a 0x22a617088a89163 0xe42459c2b10721) (w 0x1fbc15886e5059a 0x6a414c8480916b 0x108c453846b0ee6 0x22e615a8446916f)) (q (w 0x215a45dc31f081d 0x22f621188a705de 0x81245fc2bd0729 0x230612f825d0426) (w 0x1cea366c2d30d99 0x230e1ed84a10152 0x23160ec82390e45 0xa02269c4d309c9)))))) (q (q (q (q (q (w 0x12a4239823903b2 0x11ce27384e50956 0x11ac23281950901 0x231e16b83068953) (w 0x1032293c4ff0a4d 0xfdc15148c987de 0xbec1aa48cb87f2 0x22fa1aac46508d6)) (q (w 0x136c22248cd811a 0x23460468394919f 0x1722469c31f0819 0x4ac45548d58986) (w 0x177246bc0bd1157 0x213a46cc31f09d2 0x213e07e83950066 0x236e1db83ad0545))) (q (q (w 0x1194235847b0331 0x237e227843e91bb 0x177a451c44f1145 0xefc15148d591aa) (w 0xbd436743c5878a 0xd8c1ec46cf86ea 0x23861cc840e86c7 0x962471c8d90811)) (q (w 0x14040c74205840a 0xc7c424450189f6 0x13a427685dd0b96 0x239e093840c91cb) (w 0xb52474c3e10ff1 0x108c40842d586a6 0xe641f388e286a7 0xedc3f787f710d6)))) (q (q (q (w 0xd4c2ec84c50ba2 0x1fde43588d509b6 0xf9c2278773112d 0xb141c847738bc6) (w 0x239443547ef8fde 0x207c44bc5e307ce 0x235443587730bb2 0x22dc15286cc8ee7)) (q (w 0x174426285d90dca 0x17742e5831f1092 0xf9c3b984e909da 0x1b362f188d510d6) (w 0x22da3b9c35f0fdd 0x1764224844f1152 0x1dce3b985d1098a 0x1fbe1af88b5102d))) (q (q (w 0x174426283530bb1 0x1b342e987730fde 0x175443585e30fee 0xe0c18246cd91aa) (w 0x13a42ee831f1066 0x178c1f388970ba2 0x17542ed82d710d6 0xe6447143058d9a)) (q (w 0x3a21c1c5d510d6 0x236447045db80f2 0x155405e8597021a 0x21141af83bb07b6) (w 0xe0c1f083ef0aea 0x23542ea83050ba6 0xa8a1c1c5e310d6 0x22c442245dd85ea))))) (q (q (q (q (w 0xc142e9838311aa 0x12c410084a0860b 0x1b3601680608707 0xc123b9c4231145) (w 0x3e2182c86b09d6 0xa7c1b147ef8256 0x10fa3fbc87d06aa 0x202407d4817856e)) (q (w 0x48c2cb85350096 0x3e2404c0ff021a 0x15d429a80bd0096 0x43408c81230b2e) (w 0xdb437a404b81fe 0x1ba615c86e89093 0x21ae1ca8011088d 0xdc437a4897856e))) (q (q (w 0xb8c3fb437986f2 0x21261ba88488fef 0xf72451c2e30f9d 0x221617186f5110a) (w 0x1392378c2b70de1 0x76427f48a9894e 0x8240fe48b583aa 0x826023831283fb)) (q (w 0xeec2aa48b78576 0x11fa404c8090dd2 0xe5214bc2970a4a 0x20242e745258572) (w 0x102418b8845060a 0x23562f085d50816 0x235246cc2ef0f7d 0xc5c42548d590d2)))) (q (q (q (w 0x173c1cc88450dd2 0x11fa425c5e1060a 0xdac14b447f8a4e 0x12bc24e420f841e) (w 0x83c270429786b6 0xabc189420f89ce 0x149e02382af8672 0x21a446a884b0ba9)) (q (w 0xb7e16f86da9097 0x175c29380470546 0x1b6e198879a8a4f 0xf1a3cdc2e90e71) (w 0x1f72434c299053e 0xb341e348d5810a 0x219e1558866878f 0x1f32471c2130405))) (q (q (w 0x7d424f47cd85de 0x111c38186f091cb 0x112440b46f1856e 0x12dc25f85e10bb2) (w 0xf84381888491d7 0x175442583e70ba6 0x1762476c3050b9e 0x23b421484bf0de2)) (q (w 0x177c2ea83050b9e 0x109c46e887c8de3 0xae418a800b117e 0x237617183dd017e) (w 0x10a425f88970bb1 0xf84378839911ba 0xf9c2e983ef0aea 0x173c2ea884b0bc6)))))))) (q (q (q (q (q (q (q (w 0x21c2378c5df060a 0xd8c213834f008e 0xd3e44282e30fee 0xd8e2ef86f1111d) (w 0x221418b840f0ba9 0xc142e7884b07c2 0xcdc1518359104a 0x175c44286f50662)) (q (w 0x212c1f385d307c2 0x1bc618285cf0baa 0xc142e788eb0ba1 0x178c37884290982) (w 0x1f221b1c5df06c6 0x2a405e85970bb6 0x15d41f0835f07b6 0xd8c18285cf07de))) (q (q (w 0x212c2f183e70ba6 0xd921b1c8450baa 0xb3437b46f186da 0xab446f47f7887e) (w 0x1fcc15782a2904b 0xabe2eb835d008e 0x13042f088090ba1 0xeec44b4809896e)) (q (w 0x12dc26085e10ba2 0x4443fa85968bc3 0xd3c42488dc908b 0x17544048362869f) (w 0x1762404c3050b9e 0x20242ef4849897e 0x2f4293883a9013 0x1754171834f07ba)))) (q (q (q (w 0xd3c21485e0869f 0x15541f7857507c2 0xf9c2e983630096 0xc142e785d51096) (w 0x20521a7c5e30bbe 0x2122293c33f09e2 0x173c4048527069e 0x177c2ea8363060a)) (q (w 0x11c028883a869f 0x172c27687108a4f 0x165c18581130f1a 0xabc46b87f307b2) (w 0x1de402585550bae 0x165c08885350a4e 0xd8c29380ff0fea 0xf841f78575069e))) (q (q (w 0x212c2f183e70ba6 0xabe18285cf0baa 0x149c18982b9103d 0xc142e785d506c6) (w 0x17422cbc2af0bb2 0xc2c2eb84c50f1a 0xce4151835d07b2 0x15542eb85350666)) (q (w 0x173c1a783630096 0x178c1f385d3060a 0x12e42583e10baa 0x165a185c0ff1089) (w 0xd8c293830b0096 0xf9c2e983ef0aea 0x173c2ea884b0bc6 0x21b415785d9060a))))) (q (q (q (q (w 0xabe0c3845a8097 0xc16166818108a9 0x1bda185c32b0819 0x5c4212434f8846) (w 0x3f21b1c1970392 0x1d2c20543d9811a 0x103418b83130572 0x13a42f8860107de)) (q (w 0x1d2c207452789de 0xfbc30045358be2 0x14dc09585770aab 0x9742f245758642) (w 0xf9c300459784c2 0x1c5415b87168b97 0x10c04380fa8b9f 0x49429b85990aae))) (q (q (w 0x174e07f81270226 0x165e14285290b2d 0xe522ebc1870379 0x3c38a85d9876a) (w 0x177e275808701f6 0x165a2f0c4eb0e25 0x13c42f345978bae 0x175e0e981cf0bf6)) (q (w 0x179a29ac4ed0a69 0x3dc07f85350b2e 0x9b405d85768a6b 0x165e29482850bca) (w 0x13b438947118ba6 0xdfc29a87110bce 0xc842eb86010be2 0x172429b85e10be2)))) (q (q (q (w 0x14402780430bd6 0x179229ac0330016 0x15da388c5770fae 0x103a3ebc12b1016) (w 0x17fa3f9c3210ba6 0x22ec2f548098476 0x155c4408536902b 0x17fc07885df0086)) (q (w 0x13bc2fd81d109d6 0xe522efc4f30bce 0x177c005800f0f66 0x155a2efc5350bda) (w 0x214407b47b38112 0x17b400583950732 0x17ac190800f0a6a 0x14dc2ef85f100a2))) (q (q (w 0x12e42ff481f8086 0xe643f985e709da 0x3c2f6800b072a 0x1442f580430a6e) (w 0x20ee29a85df0be2 0x9041468767013d 0xb341e4845502b2 0x20ec2fb8445060a)) (q (w 0x1fcc2f384ed09e2 0xe641b6881f01e2 0xe5c1ca85eb0a6e 0x10c0068003001e) (w 0x177c2f8800b00a2 0x97a078c5350bda 0x13c2e44535832e 0x23242f840f181e2)))))) (q (q (q (q (q (w 0x15dc07880fb01fe 0x9b443945df8c02 0x4d42f385ff0aae 0x3fc2ef84f309d6) (w 0x18042bb80f101f6 0x106420785f0826b 0x72400a83950732 0x4d40e685d70b92)) (q (w 0x4d607880fb01fe 0x17fc2efc3a91009 0x76c2fd84e90c02 0x1d9c29486008ecf) (w 0x179c2f785e50aae 0x2f405d81290be2 0x3fc09a812f025a 0x17ba09ac0f101f6))) (q (q (w 0x7223b3c577017a 0x175c2e487f38022 0xea43d9481f839a 0x1ece20385ff0e96) (w 0x15da41dc42308d5 0x17bc20583ef0fea 0x21261368600908b 0x2112425c4eb0e29)) (q (w 0xe8430080f1100a 0x3bc42585f1024a 0x21c2ab808d0bda 0x21460f281c8908b) (w 0x179c439c4ed0e29 0xba2422c08d108a 0x1722440c3150666 0x155420647938f26)))) (q (q (q (w 0xe541b686fc8aab 0x1802442c7c90572 0x22142f683a10fae 0x4c42ab80ff0bea) (w 0x3c439085f101f6 0x17fc1d487d6911f 0x155c07f84e90c02 0x3ec39085f10262)) (q (w 0x1f5e29b80f1108a 0x1f5c2fd831f0aa9 0x15dc07f888f0bd6 0x3ec39085f10256) (w 0x155629b80f1108a 0xc842fd85270bd5 0x1d2a293c40d0656 0x17ec2f584e9110a))) (q (q (w 0x101c2fa832b0642 0x4d609a85548e43 0x14a42bb80bb0bc9 0x18042fd81db0a4e) (w 0x1c8409a874b09d2 0x3bc203855501e2 0x1e4a077c5cb0816 0x98c14281cd0bae)) (q (w 0x30405e85e50aee 0x2a407880ef0bde 0xe8420540ef8aaa 0x21c2ab808d0bda) (w 0x172c07880ef01f6 0x1fd40608710826b 0x3ec40f81350bde 0x3be2aa80f101de))))) (q (q (q (q (w 0x4d61f783e70ecd 0x1554278830b0bf5 0x3bc2f38601026a 0x76c2cb860081df) (w 0x179c2aa84ef0bf6 0x3be07785f109e6 0x48c2f384f30be1 0x21c2ab41358242)) (q (w 0x3bc07f80fb026a 0x17ea077c0f10aaa 0x4dc29b84f10822 0x1804096857707de) (w 0x3fc27680fd0f66 0x17c407880ef01f2 0x15d4205413589e6 0x3fc18b83130bd6))) (q (q (w 0x21c2ab83a10026 0x3e407e808d0bda 0xe8420780f101de 0x3e407f80870aae) (w 0x3bc07e808d0bda 0x76c144413781e2 0x14dc2bb826d0476 0x4bc30085ff0bf6)) (q (w 0x17c427584ef0272 0x3f40438557026e 0x3c407780f901fe 0xa12077c1350bce) (w 0x2d400040f183a2 0x83427241358162 0x12b209bc2690506 0xa8a09cc0b3016e)))) (q (q (q (w 0x209a11dc3fd07f6 0x84c12f426387d2 0x21242bb421384ba 0x2fc12e428987fa) (w 0xddc1b6849c8823 0x149e02281c886ef 0xd822aac42306ed 0x540e5457586da)) (q (w 0x172e1ba87b68b2f 0x175e0e487950395 0x1662388c1e70391 0xbb4174472181de) (w 0x119c17882e48ecf 0x1e4e2fa816285cb 0x21ea3cac27b04f2 0xa8a3d9c8a70846))) (q (q (w 0x108c2aa8811059a 0x804258849e8aab 0x3ec00783948f6f 0x1fd60b681c28faf) (w 0x207e0e3800d0385 0x1e4a413c2d707a1 0xa8a422c23d0482 0xeec2b142ad855a)) (q (w 0x15ca3a6c22f0e9a 0x62c22d4849823a 0x82615c820890f7 0xe5222fc41d08bd) (w 0x1bc41ca488f8022 0xf741b785dc912f 0xb0616085dd87be 0x128c24e82150405))))))) (q (q (q (q (q (q (w 0x1d9e3b3831291af 0x1cbc1894335866a 0x23761af84a28e5f 0xd7c24e82150945) (w 0x1e3e0d0878e842b 0xd7c10a82030945 0x23ae0ed852891bf 0x17c2476c1250ac1)) (q (w 0xdb41ca474d8e9a 0x3da477c2b90f92 0xb3422248f1811a 0x23d615b844691e7) (w 0xb0618a82c10621 0x217a47bc2b10545 0x205c34c485f83a2 0x1faa47cc4310866))) (q (q (w 0x1cbe15b87b50e5e 0x111a0d8c1b10901 0x219a47dc00d001e 0x111a393c2990e4e) (w 0xb4c22e48678026 0x23fe0c387a691fb 0xc42480c1670d15 0x1443bc490385de)) (q (w 0x119c178846a920b 0xec020853285e3 0x167c01b853c920f 0x1040764907920e) (w 0x188a485c07b1213 0x24042f8490d900a 0x243e017806a9203 0x18942ce81110a75)))) (q (q (q (w 0x11e623c84669223 0x244e2f784c90cc1 0xbc423381b104b9 0x187c020859c8363) (w 0x183e3078162922b 0x245e043804f01f5 0x58c48cc193103d 0x169c0b1491b8b4e)) (q (w 0x247e0c98162923b 0x13e2490c62902c5 0x13c07e492387ce 0x249e190840c924b) (w 0xb1e16782c70889 0x111a167c2d70fd9 0x108c22049298846 0x211e09888469257))) (q (q (w 0x282496c36f06c1 0x1ea412e401f803e 0xcac32c47a98326 0xfa42ca492f8642) (w 0xea42b0493187ce 0x148c21049338d06 0x13cc306493589fe 0x24e60248888926f)) (q (w 0xb9e1ef87cb05cd 0x304492c08d1249 0x24f605d89249277 0x225e00788971129) (w 0x1a1249fc0c104b9 0x24c6498858307de 0x20ba4a0c4f90b55 0x129443a49438656))))) (q (q (q (q (w 0x251616b845c90eb 0x197a3bac9310ee9 0x13e433f493189f2 0x25260b881c8928f) (w 0x24740b5c16b0a4d 0x1140e3494b8326 0xd14151494b9296 0x2c3f943418682)) (q (w 0xd2c14c834c868b 0xd1e1a382a28697 0x9421a6c0bf07b5 0x8e0c581bd0046) (w 0x1b923f9c3e70b45 0x11024a6c2cd0586 0x13242cc494f88a2 0x254e15e874292a3))) (q (q (w 0xa8a4aac4e90361 0x1eca4abc4770896 0x255e4ab84550532 0x1edc4acc1710331) (w 0x127c100895892b7 0x2564259895692b3 0x6a4230891d12b6 0x108c223817b0b4e)) (q (w 0x1d520d4c9530dca 0x254c223815d12b6 0x223c42049578846 0x113c26c82a305c2) (w 0x80c24f87d3096a 0x6540d488a70b4e 0x111c0bd8957123a 0x128c4a986e50846)))) (q (q (q (w 0x255c48e81950406 0x1b94211844702f6 0xa5c3a141a992a6 0x254c372844f0546) (w 0x169c21181a905e2 0xb8c18841a98eaa 0x2106165845489b3 0xe8e1cf83a30ac5)) (q (w 0xe8c2b783a10d25 0x198c1d4855e8747 0x24721d1c3a30ce2 0x16ba4a9c27b04f2) (w 0x25662d489578352 0x256e0c0817b0391 0x16924aec1011025 0x1c6e38d8533024e))) (q (q (w 0x257e2fd831f0bd5 0x25860f481ed0f25 0x2ae13380ab049d 0x172a133c0410bd5) (w 0xe2c2ba43b18762 0x172e38d89108aeb 0x1d3238dc087108d 0x1db428b474d84fe)) (q (w 0x211e08f880a8a2f 0xcd244ac00b1129 0x12d424f433580aa 0xb8c16044b58fa6) (w 0x197c190854e8583 0x258e08c857a9223 0x259622088b908a9 0x259e2a183230c9d)))))) (q (q (q (q (q (w 0x25a623382f10901 0x1eba4b5c6a502c5 0x1b3c1ed47af8152 0x25be1fe87c692db) (w 0x14024b8c43102c5 0x14c0e441a18342 0x23f60c388fc8a03 0xdc61b98371043d)) (q (w 0x207a4b9c197103d 0xd7c24e49758516 0x25e605f83dc92ef 0x72a4bdc26d09f1) (w 0xb0c3df497d80a6 0x11123dfc393072e 0x119a4bfc425057a 0x13924c0c969035e))) (q (q (w 0x16a243ac3cf10ea 0x26162cc8983898e 0x261e2d781a90b55 0x6a61f781a91281) (w 0x26140d484c30b5d 0x9842d284f10b5a 0x16642d982730ae6 0x19540b385ea8353)) (q (w 0x262601b81be9283 0x19d24c5c18b08b9 0x1f824c6c64f05ae 0x131c357498f85ae) (w 0x21403d855e9323 0x155c03e85ec9327 0x4342a1407d9326 0x1a240b149938212)))) (q (q (q (w 0x17fc0b386b0932b 0x1f2c3df83da932f 0xb3436347bf86be 0x1ef438042c5858a) (w 0xa0a166c35f112a 0x26024ccc22f0216 0x193a233c4670916 0x1040df448b8082)) (q (w 0x37401783fe9337 0xdc076499d81c2 0x130c264866e933f 0x1eb4365862e8cdf) (w 0x26860be81f08d97 0x7c243dc46f10f5 0x5fe033806302fe 0x19a154c2a90611))) (q (q (w 0x1c32033c1b3035e 0x119c40f41af8066 0x99430481b3832e 0x44c48b85a088cf) (w 0x268e092855f01fe 0x49c2d0871b0a7d 0x2696092855f0226 0x47c2d088550b01)) (q (w 0xa1c4d3c0ff0226 0x26ae39186091353 0x14a2012c0250321 0x131c2f64191934a) (w 0x239625288e4934b 0x13ac13f87470e45 0x13ac3a247478c12 0x6ec01281be8e8b))))) (q (q (q (q (w 0x13fc0b9896502ca 0x1d14140826904d6 0x1d1c12481b30ba2 0x19a420e85bb0cca) (w 0x107c29185090cd6 0x9627584ef134a 0x198a3a2c3a71005 0x25a20c8c0250322)) (q (w 0x934101818702ba 0x182224fc49f03ea 0x8b42f641918322 0x9a413584ff0e8f) (w 0x16ec33289ab050a 0x943318191134e 0x964d2841f0a46 0x19b40d981d10ba1))) (q (q (w 0x6ce27487148323 0x8ac2f641918322 0x22d42e889a30506 0x13a4331866d03a2) (w 0x1c542dd866509d6 0x940c8860904ca 0x1074335841f0a46 0x12ac49a4025934a)) (q (w 0x5a40dd4191894e 0x107e4d1828482d3 0x83624a820d1269 0x7540ec828309c6) (w 0x13ac33189a3083e 0x26942dd86650e2a 0x1256012866d08de 0x132a253c60904ca)))) (q (q (q (w 0x125c112806f0002 0x8c0dd824d04a2 0x26942dd8639099a 0x940c581d104ca) (w 0xa0426784e28047 0x17440e880230ce2 0x11bc3048265094e 0x832011c0250cda)) (q (w 0x26942dd86650e8e 0xf7447e825c841b 0xf841f38661017e 0x16044d5820d09c2) (w 0x836130826d04d6 0x11bc2758663083e 0x107e01180250cda 0x148c21084c30bd9))) (q (q (w 0x107c24a8269116a 0x26942dd86650e2a 0x834142441f8cda 0x11bc2758663134e) (w 0x17440e88023004a 0x6cc38a866d083e 0x256c4b240238ce6 0x21cc31040258882)) (q (w 0x119c14240238046 0x13ac33189a30ce6 0x107e2948672841b 0x9a40d0822d1351) (w 0x116422d802b050a 0x6dc01185bb0cca 0x107c304846f1346 0x19cc4d1820d0cd6))))))))) (q (q (q (q (q (q (q (q (w 0x1c542f684eb0cc6 0x68616987e08057 0x1982015c02b0c41 0xb4c05480bf0fda) (w 0x13ac331846b12aa 0x269c24f8608841b 0x120c40884d5050a 0x131c334866f0cc6)) (q (w 0x1d3a116c5ed09d6 0x20441068451032a 0x131c33786690f6e 0x99413686090b02) (w 0x8362f6866b045a 0x1c52116c0bf1105 0x192a106c621041a 0x198447d82d710e2))) (q (q (w 0x9b412e8581017e 0x61c4d3828504c2 0x21ec22d82d30c12 0x198c237802308b2) (w 0x131c38a866909d6 0x1744310820d0bda 0x5a2015c6730056 0x19a20b4c4fb09fa)) (q (w 0x17b4263866f0846 0x19c2106c02b0cd6 0x268c267866309d6 0x1744142872309c6) (w 0x8c237887b04ca 0x21c220fc6090ce6 0xb5c075864b0066 0x2fc05d86610b42)))) (q (q (q (w 0x9b412e85810152 0x198c4d3828504c2 0x116c0c3871509d6 0x8c22c846f05a6) (w 0x107c3398457084a 0x8e0158621041a 0x149a015c9a50cd1 0x14fc015820d82e2)) (q (w 0x7340e881db0ba2 0x1192011c6210046 0x107e171887d1072 0xa0a011c8730045) (w 0x19b2233c4e5099e 0x214a011c0230366 0x13da0d9c0bb025a 0x5b44a7446b816a))) (q (q (w 0x125608788ea8907 0x125e25187d306c1 0x14a224fc2310e59 0x89412644a783a2) (w 0xb5c4c542258376 0x99411244cb88de 0x2c6058846a844b 0x20427b446b89f6)) (q (w 0xf601e84ac899f 0x21d2256c07d0b41 0x2e439d83e70172 0xd0e1a1834689ab) (w 0x944126806f03f9 0x9361cc88ba83fb 0xa0a1a3c3e111a5 0x243431a44f78462))))) (q (q (q (q (w 0x7fe28781fe89fb 0x13fe36283e70d05 0x143e36288050d05 0x149e13a82770f25) (w 0x1e5a29fc8050bdd 0x72402545818452 0x73401981650372 0x54403781fe82cb)) (q (w 0x6e6029894880df 0x15fa0ffc47b08d1 0x2444206447b84da 0x7fe0ca81fe8b43) (w 0x1674025891501d9 0x161429686748b77 0x14f418f85488a5b 0x14b42f845d1925e))) (q (q (w 0x1144222452d8b4a 0x132426285f68bdb 0x64c0ee81c68c13 0x166442f85ac8c43) (w 0x99e13385988c97 0x198e3cc88090aad 0x8ce3cc82330ab5 0xdfc03e807f0aa5)) (q (w 0x14fe29f860080ff 0xf3a332c8050ac1 0x5bc45c43818702 0x7ac0f781628cd3) (w 0x7be118870483d7 0xe06205838101d1 0x1502338c8770bf5 0x16ca39dc54f07ce)))) (q (q (q (w 0x9b435f47478fe6 0x13dc2d8474f8b1e 0x2e41c044f78b32 0x15fc131864c8703) (w 0x15dc25e859284c7 0x198404285ee8f2f 0x1e6601680e28cc3 0x1f4e2c9826d0d89)) (q (w 0x266a3f9c02f01bd 0x59c4cd48038442 0x202617e806282cf 0x20e608f81270a61) (w 0x21c626384c312b1 0xb561e882d5079d 0x21c079c04301e5 0x9dc13a891c90f7))) (q (q (w 0x195c237865890fb 0x17ac118865c9107 0x23f603980a6916b 0xaa3a4c7490ce5) (w 0xfa4469402b8c12 0x16c425c85a88c13 0xefc03980a2921b 0x24be083857a8147)) (q (w 0xf0249ac3e90af5 0x68c0b1494987d2 0x16bc26185988347 0x253e25f85f68b5f) (w 0x26442fe49558986 0x12f42f7495992aa 0x44429849698d06 0x1c342d9498b820e)))))) (q (q (q (q (q (w 0x12f436249918c36 0x212429949a38c02 0x41c3f348499316 0x21c643885988fcf) (w 0x262e2f284bd0c31 0x26962b581250c5d 0x269e089810d0ab5 0x26a608981250aa5)) (q (w 0x26ae2fd84bd0d79 0x159e2ab84c70acd 0x1972446c0411119 0x18624d6c55d0752) (w 0x58a4d7c6830172 0xfbc32f49b18cf2 0xc7c36c49b38afe 0x101c205840d135a))) (q (q (w 0x4440918552880f 0x14cc086852e8db3 0xec2a046d98db2 0x4642c749b58c9a) (w 0x220c27349b78ad6 0xdec03a49b98cbe 0xa321bdc0dd01c6 0x26c20a0c14103d2)) (q (w 0x22da4ddc27b04f2 0x126c1aa49bd862e 0x234a4dfc3dd07be 0x264434249c187ce) (w 0x50613d81409323 0x1a124cec0c91339 0x22124e1c61b0172 0x12e435749c5808e)))) (q (q (q (w 0x12fc36046af896e 0x186c0c586b8897f 0x21064208312938f 0x12fe35784bf0d61) (w 0xe52357c433087d 0xadc37e46b1856e 0x6fc21d83089393 0x9cc09f828c8877)) (q (w 0x11f417b80669397 0xd7c44a4067886a 0x2be1a880ae88fb 0x642365c1b70d95) (w 0x43c4cf415382a6 0x5460a881f68323 0x1cca0fbc4230939 0x10bc0a947338266))) (q (q (w 0x15041f4853082a7 0x267e054825087d3 0xaa24e6c46f0d19 0x74c0df49cf8076) (w 0x9cc20849d1806e 0x274e13c89948823 0x275634a839f0ce5 0x1cea43fc2a510fd)) (q (w 0x1f1c40c473b8656 0xa8a3dcc35f0f72 0x1e448448b39166 0x2766386867493af) (w 0x1a3a4edc6df0a2d 0x19b635e866d073e 0x27764d389a90b39 0x1562091c1230a75))))) (q (q (q (q (w 0x1fc24efc603024a 0x134438247f18092 0x48e091855a89a3 0x188a497c92f0b39) (w 0x44c2b94935926a 0x167a497c92f023e 0x16a24f0c61f0226 0x119a4f1c62b0226)) (q (w 0x279e1f389e584ca 0xc324f4c8050c35 0xfbc2bd49eb8db6 0x49429749ed8c6a) (w 0x1b7c1ff49ef824e 0x15ec08e853a93e3 0x44c314411d9072 0x99426a46298b4e))) (q (q (w 0x23bc1b287c89073 0x1b5636a854091df 0x1fda1b9c3730141 0xd6c43046af8d5e) (w 0x22e644788b88fef 0xb743e349f38562 0x1fe03f84ac93eb 0x2062256c2d310dd)) (q (w 0xbbc3cd49f786b6 0x1f341aa479b8e72 0x17923e6c6df0a2e 0x23ae300853711d6) (w 0x144a4fcc11b0a5d 0x14c24fdc29f06ba 0x15424fec1170242 0x198c14349f993f2)))) (q (q (q (w 0x23de47b86c693ff 0x221a500c2b911a1 0x280e04485d9001e 0x13e2502c08d0fad) (w 0x86403b4a0784ca 0x27e203bc0a1014a 0x12f42fc49f993fa 0x8ce11985e693fb)) (q (w 0x1ae432f88270d09 0x19f64a3867c9413 0x1b9a4a3ca09079e 0xd444a346e7801e) (w 0xa0a4a3c0790726 0x4142984a0b8cc6 0xd4441b4a0d821e 0x2846263862a941f))) (q (q (w 0x239c31a4a138bce 0x249c2a048e78d2a 0x285e3f085a4942b 0x167250cc68d131a) (w 0x264c2d24a1b8a52 0x193a36cc6d90ac6 0x44c316499393c2 0x44c31149e18d1a)) (q (w 0x187c13289b8943b 0x187c093853c943f 0x281c3464a218c9e 0x188a503c6250d1e) (w 0x151a511c541024e 0x286433a4a25824e 0x289e4c785ac9433 0x209a50eca1d0b45))))))) (q (q (q (q (q (q (w 0x4042ce4a298152 0x1542080c57b0ab6 0x1c6c2a34a2b8216 0x12c38c862d024e) (w 0x22407d8033009e 0x4945094a2d81fe 0x23b43114a2f8ace 0x188c132867c91db)) (q (w 0x28ce50f865e9463 0x19fa4fec9fd0d6d 0x14844134a27944e 0x1c6c29c452185ae) (w 0x28d630189df024e 0x206251bc11311a5 0x1b7c2024a39815e 0x28ee45e842305f6))) (q (q (w 0x1a0c51ec49f0bdd 0x2906331872c947f 0xffa521c07b0fb9 0x1f5a522c2990536) (w 0x1a323ebc1290112 0x1c6c2b44a25944a 0x150a512ca25024a 0x27be4f785630242)) (q (w 0x1ada523c0ff10a5 0x292e25e8a49904e 0x13a420087d71481 0x3fc50247d789de) (w 0x2242ad47d78fae 0x14ea418c831109e 0x2a441883211156 0x18cc40c8351079e)))) (q (q (q (w 0x188c30f862509d2 0x13bc20083e10fae 0x131c35947d789e2 0x2444473854e9063) (w 0xf3c05488ab0d2a 0x10041f0881906a2 0x13c43eb868509de 0x213e233865c8faf)) (q (w 0x187c31289270a75 0x102c26988289157 0x16744c7862c89a7 0x2782473c61f1053) (w 0x287433a4911931e 0x108c17d89f093c3 0xc0c3f049f1917a 0x28561f08a14940b))) (q (q (w 0x279e2d289e70b61 0x213c41c898f0d19 0xe4a427c26513ce 0x24443aa489d913a) (w 0x239c1f0884f1326 0x2432427c4e907c2 0x20641a888e7906e 0x1f5c1f0884f13e2)) (q (w 0x2062427c4e909de 0x994269490d941e 0x168c3118a1d0d06 0xf84274884f0cea) (w 0x276a427c7d709de 0x12e43454911883a 0x279e26385ee93b7 0x2642427c4f1109d))))) (q (q (q (q (w 0x1a14124840d140a 0xf8431a81130b66 0x16cc32f84ef0d2a 0x1f5e278884f0fae) (w 0x13923b6c76d1165 0x27f2127c24f11ca 0x27f2427c9ab09f2 0x1482459c755131e)) (q (w 0x26ac4fe852188de 0x1f5c1f0873d109e 0xd4441f484f92d2 0x2064057858a907f) (w 0x213c25c83e11476 0x20fe41f87b2815f 0xf8434f86ad114a 0xf8441f876c91cb))) (q (q (w 0x18fc34b8472907f 0x8ec15f862b0b82 0x23941f0883f0d32 0x12e405783fb07fa) (w 0x1d6a057c7d7109e 0x164a057c0af04ca 0x2be05783e11472 0xfec1fe883f0e2d)) (q (w 0x2be42787d7015e 0x170604486e701e9 0x1c5a34bc8390b61 0x213c057883f93e2) (w 0x74c3d140af89e6 0x213c057883e83a7 0x141c1538026815f 0x12ac45e81550cf6)))) (q (q (q (w 0xa5418e846d08ea 0x231423984e709ca 0x19dc31d845707c2 0x19fc132864d0b7a) (w 0x13cc4f840278d06 0xa5425c867a852b 0x2bc34180270c46 0x13ac013c7d7109e)) (q (w 0x18bc27c862c815f 0x18bc290862c852b 0x234a153c2650c3e 0x209c35a868d144a) (w 0x4dc0bb847e863b 0x102c1b5872d0a52 0x4de27384e508e2 0x4dc07f87351349))) (q (q (w 0x13e434785c30d3a 0x13c3f741378926 0x7440ed804b0a8e 0x494516856882ef) (w 0x1ad434681770a52 0xa5418e80a9026e 0x4de26682a7143e 0x16aa0bbc4f9144d)) (q (w 0x5dc35a862d146e 0x4dc50c8a3302ef 0x2bc20089f1054e 0x4de01387d707c2) (w 0xa5632a84c70bd5 0xc7635584c70bf1 0x4ac29481db0a89 0x1fe4429436b81fe)))))) (q (q (q (q (q (w 0x1ab4315836b08af 0x1f5c1f080ef098e 0x2bc200881906a2 0x20e42cf4137826e) (w 0x28621b5c64f0c3e 0x20dc438417782ee 0xf840bb881906a2 0x1f5c057813706d6)) (q (w 0x994486859c82ef 0x4de1f0813702ee 0x16920bbc10d11a5 0x131c2fd436b91a6) (w 0x131c29b446d8d5a 0x9c276813688e3 0x11ce373881c826f 0x103407f8a2311da))) (q (q (w 0xdbc1ff82f505fa 0x19d418f83e11032 0x4dc33f864d015e 0x9e01384ed0fae) (w 0x2be01384eb1345 0xf3c2b880a90b81 0xf8420680ff024a 0x11d641b85b2826f)) (q (w 0x206418f8351026e 0x1a141f080af0d2a 0x9c35f86350cbe 0x1b9c07c41378fae) (w 0xf8409683cf0152 0x100440c835108ea 0x9c34283e1015e 0x144434d4027826e)))) (q (q (q (w 0x4de0828a2a815f 0x288223ac413004d 0x22407d84670086 0x11fe30f82650252) (w 0x11fc2cf899309a5 0x197430f82650c9e 0x2a452580ee88ff 0x12ae094808901ee)) (q (w 0x12f44f285d30eb9 0x1a5c34944e59052 0x12ac27285078c66 0x27c420083e108fe) (w 0x11d452283750792 0x288c51f447f804e 0x4a404480fb0086 0x134a255c6750c46))) (q (q (w 0x99425585a3143a 0x11fc34186230cea 0x291420083e10792 0x11fe23a802706ea) (w 0x2692255c9cd0d1d 0x1ad2272c40b09f2 0xa9c50384e51066 0xeec2748a1f1462)) (q (w 0xe641f089f108fe 0x3da153c475004e 0x11fe47381290ff2 0x288c12780a901e5) (w 0x99420580ff143a 0x15d423f86230cea 0xe64212851706a2 0x1e0404f40f38792))))) (q (q (q (q (w 0x34402780030332 0x4a423480f701f6 0xf2412481998112 0x12e44f1424f86ea) (w 0x93c28389db100a 0x93e17782fb0732 0x19d40cc8a1d0815 0xf841e480f3049e)) (q (w 0x291420083990492 0xdd41ff82ef05f6 0x3ce1538475004e 0x93e30f881b0ab9) (w 0x281c23fca2f0815 0x3cc1dd82a709d2 0xf84013839908ea 0x141e4ee840a89cb))) (q (q (w 0x754396822f03f9 0x61c132852903b2 0x158c343849308d2 0x1d3414041fd8776) (w 0x27bc49c804b03a2 0x13a434781fd01fe 0x7f61dd862504ca 0xeec1cc83e108fd)) (q (w 0xa9c07984e503fa 0x11d41ff82fb05de 0x17c20fec02706ea 0x16942b182651332) (w 0x7f428383bb0c4a 0xe641f080f30776 0x3da079c02708ea 0x13b41e480891452)))) (q (q (q (w 0x285c346864f025a 0x1a3416b837507c2 0x291420086750c9e 0x7f64508894825b) (w 0x10c2a083210811 0x3dc05481fd0c9a 0x7f609f87330112 0xf240fe88b30e79)) (q (w 0x3cc0968a4506ea 0x9c1cc84750802 0x3cc276896907c2 0x193418f867e825b) (w 0xa9e08685ac83fb 0x27c423fc4ed0e2d 0x3ce079812d08ea 0x2822096c9e70cf5))) (q (q (w 0x4a404480f70152 0x1ae416b87e10b66 0x16ca272c6850cbe 0x139420581130332) (w 0xe6412483e10792 0x291446c86950802 0xdd41ff82fb0d52 0x11d40798635004e)) (q (w 0xeec40d85708333 0xe641f086350332 0x9c23a80f30d2a 0x13b407989a2804f) (w 0x43c29e4027804e 0x1e32079c61f0b3e 0x14444fe41998566 0x19d4499840a88eb)))))))) (q (q (q (q (q (q (q (w 0x10c4219881089cb 0x161408285a48a43 0x18922b4c92f0c4a 0x17c2091c9ef0246) (w 0x108c4f94575898e 0x117e0c5845e8b83 0xc7414a88990939 0xf042ce449d884a)) (q (w 0x174e30f862d0af6 0x1d6a34bc4ef0801 0x7bc3e9469b9416 0x15ca354c74f0512) (w 0x27e2355c553022e 0x1cd604680fb0086 0x40608081370d55 0x16ca09bc47b0cbd))) (q (q (w 0xf0613686b90782 0x16542c682d70f11 0x207c0c381370782 0x1aa43a781cd0096) (w 0xf842e9869b13fe 0x101440c835108ae 0x104c20a83e10d2e 0x1cd43ad44578802)) (q (w 0x100420a84570202 0x115e4a380e8882b 0x13dc22b80ad0f2d 0x7640a9845888af) (w 0x9ac3d282d70f0e 0xf042ca85930b1a 0x115c144874f026e 0x10e420083e10ba6)))) (q (q (q (w 0x1c5c2008a03076a 0x54e34b8415080a 0x16cc2d5897b0b59 0x54c2e98797020a) (w 0x10041f084151406 0x219430a41538d2e 0xa2630386130c36 0x54c1e0c36f1099)) (q (w 0x28ec38b41538802 0x63407b415382a6 0x168c2b088870112 0x63608281170236) (w 0x9b41f086970cf9 0x54c31186850b06 0x115e07f80f0882b 0x21b422b818d01e1))) (q (q (w 0x101417d82ef0eb2 0x105427783c10cfe 0x182c2c1862304da 0x100401381530d0a) (w 0x18020a9c40109e6 0x1043ce418d9062 0x18ac3ce85e68783 0x13ac0a94405922a)) (q (w 0x249c30641538802 0xf2220ac6070a72 0x115e522837509d2 0x54c2778129119a) (w 0x13de100891e88f7 0x22fa0a4c6d30291 0x13bc0a481e7068a 0x1d8c0b1458d88f6))))) (q (q (q (q (w 0x96c0c98201057a 0x26b412745d384ba 0x13bc0a4424f8c9e 0xd4423a414988f6) (w 0x52409e8819049e 0x54c27784e907c2 0x8c409e86d48293 0x188c34185ef09ca)) (q (w 0x13a42c6804b0292 0x54c27780ff07c2 0x9c2e9898a8293 0xa8427480cb01aa) (w 0x54c277837507fe 0x102c33a42318292 0x73c4028542849f 0x22ac12e8187037a))) (q (q (w 0x12c1cc83e1082a 0x8c40258907049e 0x5241cc8457027a 0x35407f802707c2) (w 0x11ec0a984ef0196 0x8043b187528293 0x97412d82bd0326 0x4f439585708463)) (q (w 0x178c02089270a9e 0x16cc34a86010462 0x11ec0a4865f0c36 0x3fc06a80cb09de) (w 0x5260a9802707c2 0x179425e84e90c31 0xc9c0fc4231804e 0x9ac0eb83a5074e)))) (q (q (q (w 0x1e94402840d04d2 0x167c2f5853d09a6 0x194431b85b90cba 0x7e6493853283af) (w 0x93e3fd82d713f9 0x93c2a684bd0a6d 0x22ac3ae81d703f2 0x97427b825a83af)) (q (w 0x21541f081d6849f 0x54c27781490462 0x75c2d0869483af 0x75e27484ef07c2) (w 0x75c0f3c1e70419 0x75c0f385ca83af 0x13bc0a4823110aa 0x285433a41d782a6))) (q (q (w 0x215450e81e70c9a 0x13bc0eb860b0cea 0x75e0a48153004e 0x242403c88431139) (w 0x1cf43aa89fd05ae 0x52442a804b0eba 0x54c0eb823109de 0x25a20ebc4e907c2)) (q (w 0x166a0ebc1d709d2 0x180c3068113146a 0x8c6277875c83cf 0x5260a9814910a9) (w 0x5243ad81130ea9 0x9c27781e70462 0x52638b84e903ae 0x16920ebc5750d15)))))) (q (q (q (q (q (w 0x59e34585f102ce 0x261408984c70bcd 0x5220f3c1d713c6 0x2ec3bf414989d2) (w 0x52627881488463 0x14441a8891110c9 0x181c309861b0c2a 0x146c4dc432787c2)) (q (w 0xd441f0849b08ea 0x104c4f9823a874b 0xd441d2873d015e 0xfec1f084130eda) (w 0x52419384f507fa 0x209a057c02702a6 0x148c284818f0052 0x9ac22c845d0842))) (q (q (w 0x185416b84f908de 0x181c309861b0c06 0x1a3a0c7c1b70872 0xc9e34a868d10ca) (w 0x1374228821f12e1 0xaf438f80d10326 0x126424d825b04b2 0x5c4228897e81a3)) (q (w 0x34413a827702c6 0x124c0c788190862 0xaf438f40d187c2 0x34606884db031f) (w 0x197c32b888308b5 0xe9e07581f8874b 0x111a209c16d0bd9 0x34420ac2bd02e2)))) (q (q (q (w 0x54c0578149004e 0x1574092885e81a3 0x193c30f86590bd6 0x3fc20583268843) (w 0xe9c193445786f6 0x32c03185cb120e 0x16b2065c3e10152 0xc9e2d985ab10ca)) (q (w 0x12c21080cb08ad 0x22541cb808d000a 0x236c36782fd057a 0xe0c40c83990776) (w 0x34420e82890862 0x5240a980af09d6 0x96a065c3e1004e 0x12ac34a43a791d2))) (q (q (w 0xd4424d83a688af 0x52420e82890196 0x5bc22240cb804e 0x9dc4b88451057a) (w 0x107414480cb04ea 0x54c0578149004e 0x277c1dd83cc8197 0x185430682d711a6)) (q (w 0x21aa144c6070c26 0x242c2b143a7857a 0x15aa1e6c5f10b4a 0x116e2fd85ad1216) (w 0xf3222ec40b0799 0x18942d285630216 0x108405d8507079b 0x23fc07e44758732))))) (q (q (q (q (w 0x4ac046825d0d96 0x11d41bd80ff08ba 0x13ac1f0804b0842 0xeec1cc87b705fa) (w 0x11440b7844286f7 0xdec13b82bd02c6 0xa8414487b7074e 0x34406586df07fe)) (q (w 0x9c1f080af09d6 0x23b2057c14902a6 0x32e4698a1d0462 0x19fc4b484eb0cea) (w 0xf84057864d0c16 0x2be0a48153004e 0xe5c1ba808b0791 0xd4447440d19032))) (q (q (w 0xa2652282bd01a2 0xa2412d849b0ded 0x344013898b04e6 0xffc1508a45057a) (w 0x13cc52280d106de 0xaf40a480af02a6 0x2a407540d192d2 0x2bc27680d08513)) (q (w 0x34605d83d8815f 0x11b4237882d0939 0x524057831d031a 0x2be057812d07c2) (w 0x52617d82ef0eb1 0x1702150c36f10b1 0x108c29087cd12de 0x54c05784ef0e2e)))) (q (q (q (w 0xf3a1bac0af107e 0xdd21bdc1bd0f5e 0x131c2f243a789d6 0x27c401384438c22) (w 0x1c9222ec3a7015e 0x23c223ac6591282 0x35605d825d01aa 0x3540c387a701a1)) (q (w 0x11b4509804b03a2 0x17ec1e085ac81ab 0x3fc0bf43c18d5a 0x12c1bd840d120e) (w 0xf040e88167063e 0x1b9c068840508ea 0x12c40c83510936 0x26a446940d1830e))) (q (q (w 0x3541e08405079a 0xf8406883bb0842 0x119423481870096 0x11740a484e903fe) (w 0xbec17a837502a6 0xa841ff82ef05fa 0x13b41d380af13e2 0x13a433f40af86ea)) (q (w 0x19d430583e10196 0x9c3268153074e 0xdd2013c375015e 0x14ca013c02709da) (w 0x1962057c5730236 0x7bc34740cb8e0a 0x44c2d840d18d26 0x44c2cc40d58d26))))))) (q (q (q (q (q (q (w 0x1f9429b41498be2 0x2be50680ae82a7 0x59e25e84c30d81 0x59c2fe84b70bfd) (w 0xa860e3804a83ff 0x1f603e807f0b31 0x1fe16b83eb1041 0xc1a177c4c90bd5)) (q (w 0xb7439c42fb85a6 0xdd6276816685fb 0x23d21bdc00b112d 0x236c21483a7911e) (w 0xadc35182dd05c6 0x7440e2804a8783 0x112435d8287039a 0x42c117842908c6))) (q (q (w 0x16bc2b68447088a 0x22c00580110c62 0xf044778375011a 0x256433782b702ce) (w 0xf062768630838b 0xccc35d870b0a95 0x236c34889eb0ada 0xe641d983ad0776)) (q (w 0x1ce415b81670d46 0x1b9c3378959038a 0x256433781c50f6a 0x7444018704838b) (w 0xfae43f8308879b 0x22fa202c4e90d75 0x256433784218776 0x1126337808b02ce)))) (q (q (q (w 0x222a22ec4eb0d21 0x4240764463854a 0x2b44ae44658072 0x1884103816288eb) (w 0x89c0a8861700de 0x5940e4816d01d2 0x1a8c0e681d503b2 0x152c1e6804b12b2)) (q (w 0xcc03d822f0ffa 0x18c44ee8729007e 0x1a4427486bb09da 0x11242b6816709d6) (w 0x71432d86a10c8a 0x277411782870b5e 0x13ac34884ed0c62 0x1be224856d02ce))) (q (q (w 0x222449d812b0ed5 0x1b84025854b0092 0x1bc337885f0506 0x15b41ba8631045e) (w 0x13ac0b3406f8892 0x1a444e086c282cb 0x196c037868102ca 0x49422e406f838a)) (q (w 0x15b40b3806f0782 0x1be0b384050892 0x3b20b2c0a901d1 0x1bc2fe41678066) (w 0x716176834880df 0x1b401481750f1d 0x3b407581bf037a 0xa614382850416))))) (q (q (q (q (w 0x1b605d812b01ed 0x10220bac4d1081d 0x1b3c03541bf873e 0x16407242078142) (w 0x37c04c806a844f 0x3c206fc02f0133 0x1d9c18a434984da 0xf061d088ba86eb)) (q (w 0x58a202c2d707a5 0x8ca122c245047e 0x26642b142338cc6 0x2462224c6250be2) (w 0x22d430f445d83be 0x126608580e888f7 0x1fca1c3c38701d1 0xb5c3fd449d87fa))) (q (q (w 0x1346258821e8957 0x137633584c90bf1 0x6ee14382210375 0xa1a110c223050d) (w 0x5740f844e59006 0xb7415644f782b2 0xab637f83110626 0x8b2188c17112f9)) (q (w 0x66c12c422d9196 0xe6c1ce85188a0f 0x142640586008737 0x1852273c26509cd) (w 0x189228cc67f0172 0x1324011451b934e 0xf4e1a883d28a43 0xb6a291c39f0815)))) (q (q (q (w 0xb8c36842db85da 0x71c0bc87008a7b 0x17c113454b832e 0x77e0ef816280bf) (w 0x158c2d2810b0a35 0x1304037422793ba 0x16b41b5859e8a37 0x16921b5c5a50e8e)) (q (w 0x18a4344456d8e8e 0x17444b3868e8aeb 0x71616581c48b1b 0x16862d2856d0819) (w 0x26222dcc1870ef9 0x22422e0c5430d92 0x2b64a880ad070e 0x176a1c0c3e70701))) (q (q (w 0x4f42cc80dd0152 0x27042f540dd811e 0x18c1a086ff0be2 0x24427485fb0016) (w 0xb409e80dd00e6 0x17c2047c08f02be 0x13a42fd894309d6 0x17fc13b808f0a6e)) (q (w 0x23e264837f0976 0x24627489430bf5 0x38c37f890307fd 0x8dc2ab813d0146) (w 0x17ac114820b02aa 0x234c38280f1007a 0x2cc019824f0096 0x17ec07480ed0152)))))) (q (q (q (q (q (w 0x24429b802d09d2 0x57c0ab851b0796 0x12ec2ff8599033e 0x9dc2f985b50bd2) (w 0x1cfc0568577011e 0x1f7c26485f107ce 0xf626485f107ce 0xf2047c4eb0bfd)) (q (w 0x12ec26485ff09d6 0x1edc2418162807b 0xf9c3ef80ec8123 0x166426485e10be2) (w 0x16e42fc40a38992 0x5b42a5841d0396 0xcc2fa851b0122 0xdfc01584e90bf6))) (q (q (w 0x24626484bb0bfe 0x62409c808301d1 0x9a4135816902aa 0x146c49585f9050a) (w 0x17cc2da85e9098a 0xac26485fb03a2 0x244025816f06fe 0x17fc0b9845109d2)) (q (w 0x13241bf802b0976 0x108c10085068107 0x16041b840918f6e 0x24412c836106c6) (w 0x149c10087b70706 0x28c01980830f26 0x16642ff85770056 0xf2c25d84c906fe)))) (q (q (q (w 0x1cfc056803d0a36 0x72201ec4c90bca 0x65c4ba40838516 0x28e3ba840a8123) (w 0x2b618a82ed0625 0xc5206ec9710a09 0x4e602982b905ba 0xa3206ec0dd02c5)) (q (w 0x14ea0aac1ed0482 0x2bc2bd859d0206 0x40e0ca8478815f 0x12720aac14502a9) (w 0xa640cc41698286 0x626085872882e7 0x37a0ccc0ff0e69 0xa740b940df827a))) (q (q (w 0x67e1da88b082e7 0x2102105c3bb1161 0x1c7c0dc818100a6 0x22ec2f842378576) (w 0xd7c43c42698bf6 0x82214ec08d04d7 0x1bac1e443718dfe 0xadc4e4888e86ff)) (q (w 0x12821c3c8f511f6 0x277c30643cb8422 0x193c202868c87ff 0x286c2d944798cea) (w 0x2e420244838b36 0x1276469857e880b 0x17c42b18a430c19 0x151225dc5a50cea))))) (q (q (q (q (w 0x234c30f447188e2 0x18bc311863507ce 0x141e4e0812c8a0b 0xbfa06ac0d50c65) (w 0x15b40fc451b8e06 0x26620fcc5a50b3e 0x290c2ad452784ca 0x76c29945818c46)) (q (w 0x120c2dcc59d0b5a 0x11c44a181d68907 0x17460c6812d08da 0x156a245c48b0b49) (w 0x167407685e700f6 0x17861f3865e8ba7 0x178e2f5885f0ab9 0x17b62d680410cb1))) (q (q (w 0x20122fec5270c49 0x9b430d46118732 0x38230bc7690af2 0x178432640e18192) (w 0x77e0f181de8bc3 0x1ca2314c10d1119 0x46c2a146318066 0x46e08e85850c4a)) (q (w 0x476317831f0c3d 0x1ab231bc31f0c29 0x103a322c6590552 0x78448e46518b1a) (w 0x196e4a581dd83ba 0x6a627981a902a9 0x13ac331c4b90b61 0x13b4331466b8b52)))) (q (q (q (w 0x8342d4866b044e 0x19ae27587548cc7 0x198e33181e5044e 0x964337c2010b5d) (w 0x19f6384897303ba 0x1a06146823d1235 0x1a0413782711239 0x16b20d4c1e50352)) (q (w 0x56432d426f89de 0x6a4335856884e3 0x19f20d4c0ff0cc6 0x134232dc249036e) (w 0x19bc2d78755048a 0x574138887d0b4e 0x91633181a900e2 0x6d422e804500cd))) (q (q (w 0x77448e8193005a 0x21f432d80ff048a 0x1b320d4c1a904e2 0x86405041b58032) (w 0x54c2f541dd814a 0x14da0a9c0e9010a 0x163a10cc5e7021e 0xe4a122c5ad020a)) (q (w 0x22e2138c35b075e 0x117621182b1129a 0xa1e143872307fd 0x156a0c5c18b0449) (w 0xffe2a88563023e 0xdea08bc1170b09 0x24a4509437b8926 0x1662268c00d001e)))))))))) (q (q (q (q (w 0x136c35742198432 0xf9c0df443f887e 0x14461f38510837f 0x1bd210dc21b01c5) (w 0xb041ae80c31196 0xdc01440c38536 0x129c34a41cf839e 0x1e422a8c60d0d1e)) (q (w 0x121427345a78016 0x1652242c529081a 0x139e276857b0a52 0x94441a80b502a1) (w 0x14c402281c7030e 0x76c0ec81d50096 0x161c27381cd03a2 0x15dc274858f0afa))) (q (q (w 0x13b42bd859504ca 0xd144cf80fc816b 0x14c402481c7030e 0x7340e881db0096) (w 0x165413284e90b1e 0x2d42b984ed0af6 0x1c6c1ff404989ce 0x1242b481250236)) (q (w 0x13b42bd84eb0b0a 0x1b1c3de88ce8093 0x206205ac2bd06be 0x54615e87bd119e) (w 0x1c7c372849b0a29 0xffe27484db087e 0x223c49483750939 0x15a406283ff0dce)))) (q (w 0x13a42c7858509da 0x13ac05a8775057a 0x1fe41ff449d82a2 0x5441a8849d119a) (w 0xaf405a85830eea 0x131c01185910b16 0x15dc27584c90986 0x24c0490af2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760098314),(15,7969898751338826875028),(17,1753174),(18,74962256293718159898493070),(19,1094496220117393614),(20,2028404388097168380447688350752782),(21,1884374),(30,58034269075629479643529248),(36,16711385116),(37,1425454),(47,66498631664601462463430801),(51,8855504637145870639246),(54,842260552030011537),(55,1982578),(59,65289816399338940839149704),(62,117658348617751),(63,4612167953620597694493),(65,869290946491326606),(71,15100477494),(72,1058452027854938273),(76,36558171682005433899783182154179158156),(81,8265123215509063139360),(85,562982392370028573),(86,113813212414094),(87,864778000343892001),(88,14351864159359312584731),(97,4929207434422672393067064959680654),(101,72543149586752627638919200),(104,614090803299299220424373952544),(106,9150593972440189042721),(110,1094473677444317352),(111,4462667441652123926058495919726737),(112,544759510679549847462653173908),(119,1302582),(120,508942496047685664),(121,7600923336367873310753),(128,864778000343957537),(129,1085496717980688557),(139,8264843959344669401113),(141,1008911880117420065),(142,8855365002463449587776),(145,1008911879848984609),(150,15436824666),(154,15089733922307694649371),(155,927827290380312637),(156,986406529787338927),(157,1013416029701980302),(160,869295894763380881),(164,1008893182312103969),(169,7600707124545580163098),(170,869298093518168209),(178,85214298890262),(179,78617229123606),(180,8301958157414907936913),(181,96768768680081),(185,14430052505),(186,36574175444396339576037408),(187,4169401060405050335257),(191,4868293345967603203088656224075916),(193,65289669010057027776749704),(196,292764214429425678),(197,37782879758955350617096239),(198,1884284),(199,127558852731055),(200,292759816382890001),(204,7932816109807967150113),(207,1094498419207757977),(208,914281307998478367),(209,1026919682966642856),(212,6899870500373311791134),(215,644064778452729887),(216,8855495625550381531290),(217,106115422740637),(218,53199119357155449502834830),(220,127007485984943),(221,2398324453953180614688),(223,4612231007314721300560),(226,8855486617253091852491),(231,247607957531388113819781029905),(233,4169428061659701846030),(235,15436873824),(238,7969808679346279465096),(239,1085492866602901679),(243,1035951072483721249),(245,1085492866602901649),(247,4464621008333423632416),(251,1099011915513651410),(252,67707889606663765468905502),(254,8855419053355559501905),(255,2031858),(258,1089974476467503274),(259,37887480728195765903539943364824760456),(260,118211460325521),(261,1121529912576630937),(262,127005405601937),(263,20771621605574722358532351492748804162),(264,12483764403),(265,102816485294234),(266,1094498968963571893),(268,864777999537848353),(269,66497598520821549844570252),(272,292764215570333719),(274,37781330205429361757511722),(275,1008911880251703329),(278,71032804604059206840443037),(280,968376734893449369),(281,136352327991353),(283,1117024664487059631),(285,1026944424931295389),(290,8855148809891133005857),(294,977343248056573984),(295,73450656103665879947215002),(305,65894057930170532446715969),(307,927828388281180175),(308,8855446010080929431584),(309,1094501717742641302),(311,123705662242846),(312,1094492921246458006),(323,554655172902065276642346336304),(324,85214298890254),(330,15436726350),(331,1121529913046393045),(334,1094501717742641311),(336,96768432914478),(339,8855148785700870299673),(340,463918595744325646),(342,69823878784447326914224270),(343,94015492808802),(352,8670996655768945770638),(354,1094502817254269129),(355,127007083249801),(358,8966176086146227331247),(359,4612167956919938048026),(362,284756435575738609520355852314),(364,127007620407462),(365,7564079388915934544008),(367,1058459725644046478),(370,8670987648019868508330),(371,1053962723422486682),(375,13825138766),(376,129207784546474),(381,111605799575566),(382,8523382168583667310797),(386,1117024664621359281),(389,508960090381090833),(392,127007485976746),(398,15705358442),(403,72544182964726869854380062),(407,1026944424327389391),(410,8634058125027579388063),(416,1026944424327389329),(417,1085492868750647441),(418,11812593815),(419,995357646566055968),(420,4612194960922563051549),(421,1080987069898670224),(422,990912328639144093),(423,614091710584585833374241325254),(425,133606435258599),(426,1080993118353596618),(427,12470512451469814947858),(433,8375664079363223412878),(437,72543814300120751429386270),(440,1026938926769234065),(441,65289853522512868277403784),(442,1053962173465280654),(443,133605831155925),(444,1103511116020621519),(445,119861197004915),(446,73752592536779443454320793),(447,614085967338302354055906263238),(448,37782510941182860168790047),(449,1121529911972421813),(451,8523422707028097401039),(461,123314123386405015691821122),(465,1117015867252736089),(466,8855491110949664440362),(467,8523413694331284480198),(472,8412728729038447386839),(478,1026944424662892697),(480,4169401057656271274009),(481,15101272217),(482,1121521666105114777),(483,9150634522432981614804),(485,1099011913835561145),(486,34155069282441135797829663),(489,116004584243226),(492,118208171557006),(500,8043483056850581823504),(501,7969961757748177854478),(512,123160135155868),(513,508960090112655377),(514,3948013104425213583391),(515,74962256181087482048905248),(520,986394433816969373),(521,1121523314097250473),(522,127008761372847),(527,1080993118353580239),(528,1121523315237920918),(530,15705358563),(531,16242229475),(532,16242262243),(533,436892596644823057),(538,131957302050988),(541,3800389610588288180238),(543,1080990919330308294),(545,15436562490),(548,8265006119719660912671),(553,1117024664621465800),(554,1117024664621220008),(555,1080992568462647392),(556,563012083009732682),(557,72541379032613764014137376),(558,1094503917571203273),(559,1022375944251727919),(561,896275155826376783),(562,355801414670401553),(563,4612231004564197179424),(565,2028404386283927211470834052096027),(566,16108011632),(568,15436218384),(569,65289927295978364233457804),(570,409857804741091353),(572,70730425570698803506987034),(573,1117005970171084857),(574,133605361377423),(575,1884353),(576,131957301805228),(577,72542633564358456723636254),(578,37783101264017565820608544),(581,8265069173412978876431),(586,4612194960923368349713),(587,1094498968896454834),(588,292751019954348054),(591,4612230989720387510304),(595,4612194960923368480800),(596,8855495625551522644155),(597,3948040130970779901969),(598,1022428724232855659),(602,1117026313418735794),(605,67707889516591773458890784),(607,16644980966),(613,37783101309053013278023727),(615,117570471175457090184601610),(616,1094503914953367616),(617,309521583406471128460841713695),(618,73446855664506345412321311),(620,1058466322915647630),(622,15705227370),(626,23878683261842879380979743),(635,1080969475833340078),(636,563012083009683516),(637,14315123789751604543522),(638,8043645160598039691296),(639,1117012562409168989),(640,113811266068646),(641,14647165200672710262850),(642,72543592885140970711547936),(643,69521277971269397248598048),(644,436897545990701085),(645,1040451374918820039),(646,1094498968695120022),(647,9150566911255912316960),(648,4612167956919938072655),(649,8634067138824709456076),(651,1117026313418997970),(652,8855419042361449373723),(653,584374197026853168674964701216),(656,1753143),(657,544988887400505376),(658,118761685901462),(659,4611978784842451247129),(660,562985691509030944),(661,120410483581133),(662,67707889390489880622719008),(666,1058448728716075162),(670,1058466322848489614),(671,981838050986737696),(677,1058448728514699406),(680,72543814155945083973001248),(682,8966176092744169758924),(691,15436283928),(692,1008911880251736097),(694,1008926173902381086),(698,1031447472856350753),(704,539799891175865763279543730207),(710,1080987069696835665),(715,109413152407694),(720,8265123216607433457694),(723,13960339607),(732,8855301933380122583070),(733,62266764043590907841478678),(736,554649731186174852289863663647),(741,1008911880251637793),(743,16644694215),(744,8855473106454813212704),(745,7084261376612771299342),(747,1053944579131490446),(748,1013428126947156118),(749,83015275634714),(750,8412701700842472407194),(751,4612231007314720849945),(752,981897974974750798),(753,62265288029301453409869856),(758,8855364983772758269967),(766,554655170651310261786093281305),(772,4169401059855294529565),(775,837768498281513018),(776,977349845126438944),(779,102265050898493),(784,842269349196734606),(788,3579060206901097914393),(792,644044985431482393),(795,8855274878243026100282),(802,72544035606954758604718094),(805,72541378640764859150745625),(808,72543814246043466947297312),(816,981902372550991895),(818,65892065542198983366279192),(820,127008761258153),(821,15100788766),(822,9150666047630171045977),(824,8854941606369753817102),(855,9150666051479267909830),(856,1040450275608486038),(867,1094495120471548102),(869,1080969473349263407),(870,53199119357155448965939336),(871,125359158403281),(873,127008090284185),(875,9150621011629736509529),(876,1008893188151312417),(877,1085492868750647503),(878,932357836364963985),(881,8264979067335235330075),(882,1094503917638443206),(883,14497276047),(884,118761685909711),(886,1026940026482163865),(887,436897547735801887),(888,133055538471123),(889,113813011087511),(892,1094495670428688586),(893,1026940026280878283),(894,8412692695292820635790),(895,1026937277300465809),(896,1058448728514674830),(897,114905475383328),(898,508942495779250208),(899,8855419025868775497821),(902,409860003831472142),(903,3579078213603831308302),(904,1085463728604979342),(905,2031703),(906,2031830),(907,2031846),(908,481917598943272974),(909,10671562897),(910,544988887064903712),(911,127558852591791),(912,442398),(913,562985691509096496),(915,8634058129426230091926),(917,436879402505281550),(918,562985691509096480),(919,8523422700980246069390),(920,1026926830329102489),(921,968380033428299918),(923,1094495120471548054),(924,1040449725382910154),(925,8043428996612623147089),(926,16644685902),(928,14362869824),(929,14362591262),(930,544988886527975456),(931,981871586695684126),(932,1753212),(933,1117015867252219958),(936,14315123807345938333762),(937,98967590600828),(938,16644292638),(939,16309330098),(941,16644571200),(942,16644833376),(943,1094504467595583658),(944,968388282987126926),(945,1085494517078286505),(946,14832607381),(947,8634058125027915120782),(951,8855446076609705607312),(952,72543814295617704243101838),(953,9187573052624927908041),(954,123159933321309),(955,72846304000435343800713352),(956,127007553347726),(957,517946946456313882),(958,563012083009732650),(960,136352328261805),(961,7933032294136094572686),(962,1035947767102824487),(965,113812742193233),(966,1026938926232289433),(969,98967590600758),(970,869298643206905910),(971,16644276252),(972,66497856833787026402918545),(973,70730683838633239379574991),(975,113810192195737),(976,1058466322848465038),(977,463901001410535438),(980,842269349196808334),(981,96218677321870),(982,1080943079768596527),(984,972895730905194646),(985,8966198612941531087050),(986,1040449725315760270),(987,1121529913046163637),(988,8966176091094701007063),(989,7084252354570109820987),(990,14430126247),(991,8966144560948835467414),(992,864778549226750016),(993,8855301946026721869968),(994,1013428127954157718),(995,1026944424662982860),(996,118211594543254),(997,120410617782426),(999,13960339658),(1000,1026944424931451080),(1002,1094498968963555482),(1004,648548036309671951),(1005,4612095881731566354463),(1006,409860003831472150),(1008,414381198463688735),(1009,481939042305957930),(1011,436881601528569878),(1012,936845490254913676),(1013,1040449725517127830),(1014,563003285842771994),(1016,788217356233130129),(1018,1040428282691272873),(1019,8966158070098450620623),(1022,355801964828868625),(1023,391843406298734618),(1024,114905475416096),(1025,2914842299064660647967),(1026,563003285842886688),(1027,121502545149984),(1028,66800826302568819349110920),(1029,563003285641101341),(1030,6789122479188201341073),(1031,508950193568473105),(1033,247715573772009497),(1034,7600567518458448101408),(1035,1044962122311327951),(1036,14497276114),(1038,7674566194725924225164),(1039,11812593834),(1041,118211594543306),(1042,1121523315976560841),(1045,118208238706833),(1047,563003285842821152),(1053,1094503917571096746),(1054,563003285842837578),(1057,119303521927200),(1058,869296444452053046),(1059,563003285641371677),(1060,711654512695975969),(1061,1843414),(1064,869290946491195534),(1066,102815075917981),(1067,8707921672962785788108),(1069,8670983144970466771151),(1070,869297544366366874),(1071,4169256924873861890073),(1072,1040450275608510671),(1073,896278454763905098),(1075,127008760971415),(1076,1117015867454570701),(1079,1022385842474016842),(1080,15771877406),(1081,1753281),(1082,73448811145479500027363354),(1083,391843406298734606),(1085,720663361889706129),(1088,70730204169238078947467406),(1089,8855491110951476633678),(1090,1026938926433222798),(1095,118761685827751),(1097,544757697290793403921059741836),(1101,972895731106177177),(1102,7969961796231957798986),(1103,8929206035155875692742),(1105,129207314809039),(1106,74962366992199753001500882),(1107,1094504467595583690),(1108,563016481593065532),(1110,1085496717980950733),(1111,127008023134361),(1112,133605361385687),(1115,127007553347729),(1117,508960090113040416),(1119,127008090284182),(1120,133053457711258),(1121,73753441105024531137265723),(1123,481935193277063182),(1124,563003285104230429),(1125,1026942225773822109),(1126,127008090284191),(1128,118761685827743),(1129,508960090381475872),(1130,3357699267022003896351),(1131,133605831098554),(1132,1026942225639629000),(1133,1121521666105204940),(1134,1094498968963571890),(1135,1094498968963571898),(1136,119303521828896),(1137,12685099187),(1141,6862837375893064040480),(1145,1040450824424702118),(1146,1040455773166624934),(1147,601708682971479263127449272524),(1148,125908511481958),(1149,15503999119),(1150,65289853400915678606860424),(1152,1035951066040360999),(1154,127007553347743),(1155,927828394320977935),(1156,355810211233259542),(1157,2914833287466285522969),(1159,62871706577752443885592712),(1161,14631485530),(1162,7600923336362504347663),(1163,96218006151321),(1168,864790096045736000),(1169,4612194984015663161404),(1170,118209245339802),(1172,1094503917571063974),(1174,121510666354899),(1176,7600567523956274872380),(1178,8043645193034236928064),(1179,106115355115578),(1182,968376735967207581),(1183,986391685037899935),(1185,4612194978517701885969),(1186,486447589735653418),(1188,3948040130970779901981),(1190,1094503917571219657),(1191,15435980854),(1193,7121294485151041167390),(1194,1884275),(1195,1058472916629209118),(1197,128104850071694),(1198,247715023881977881),(1199,1080977166776803382),(1200,869293696008462390),(1201,7084252339176946802713),(1202,9150666051479267508390),(1204,16644784218),(1205,1116991675178483832),(1206,8412701705241055862938),(1207,8412728729038313152669),(1208,124806650757288),(1209,129205167063215),(1211,1099011914909573335),(1212,990912328102273181),(1213,4612194984015327404061),(1215,1053969871388991654),(1216,1080993118353236138),(1217,126454440845342),(1218,15436333086),(1219,1040418382992457758),(1221,16644522042),(1222,8265123242997524987979),(1226,1008905284121591904),(1227,1117019159478525991),(1228,292766964819157017),(1229,355810761995763743),(1230,37222805972214643538891600549358239889),(1232,8855301948225745174700),(1233,2031740),(1234,8855301930079440609313),(1236,711652310518341665),(1237,16644964464),(1239,9150566947541339070491),(1240,981883686357368922),(1241,927827291655610446),(1242,8043708236831480209423),(1243,8855139800492855271457),(1245,8043649714780571410522),(1246,127007485730897),(1247,73451099037210425460940954),(1248,4612194978517702271008),(1249,981886981669904411),(1250,1026938926433222801),(1251,1053944575707963435),(1252,69823878775441777262977166),(1253,7121285486749087408281),(1255,3800421136337515962385),(1256,508932598966509585),(1257,67706967192906584519057504),(1258,1008923972597653593),(1259,680086977596620831),(1260,67707889111213373116375054),(1264,8265123235304366096417),(1265,8486367051903113371681),(1268,6862625694617493258272),(1270,864776896872423488),(1271,1008889889078911009),(1274,68917073739274662092333259),(1275,133605160050901),(1277,8966171583096624423118),(1278,16644915306),(1279,1116976274834063392),(1280,118761685901471),(1288,126456722620471),(1289,15436611648),(1296,8265069192107898028065),(1303,1035933477612822561),(1310,65891069400000754707030048),(1313,3357573164031870754841),(1315,10671570977),(1316,74962034432816043828830234)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d60e681d10541 0x11020a8c1590f85 0x5c447d81c9091e 0xffe00888668543) (w 0x9647d81710049 0xf3a024c0490f2d 0xa7438b43cf8eea 0x132401184c300de)) (q (w 0x12761e488cc8883 0x130c037842311f5 0x4a424e44e78e2e 0x3f4063845d025e) (w 0x235c1ad808d01f6 0x1c5c21184e70882 0x132401184c300de 0x13240468022818f))) (q (q (w 0xe5c1a883ce825f 0x2ec46682bd0832 0x4bc07d80fd0152 0x132401184e7018e) (w 0x31e22089690e2e 0x8c15e83d3072d 0x11044b487170992 0x197416b80fd0152)) (q (w 0x1c5c26480230e5e 0x12f406386b70d4a 0x8c046844112d2 0xc8c46340fd8992) (w 0x49c287412f8a9a 0x13c427786330eba 0x233402183990a9a 0x12f4264802301fa)))) (q (q (q (w 0x3f21e7c7170882 0xf3c35e812f0086 0x3f401980510cba 0x11044b480c70d6e) (w 0x7da063c4bd0b62 0x13a41e740fd89ae 0x1f74111872c825f 0x25a42788633079f)) (q (w 0x268c09784bd0b62 0x13c406a43d389d2 0x110625e841989de 0xf4e09784e907a6) (w 0x18cc2d8870f0eb9 0x44442449d897a 0xa8a26bc8f5001a 0x237c1e944e7815a))) (q (q (w 0x130c03784c90046 0x13bc1e443d38492 0x1b64074450f93f6 0x169c277833f0a2b) (w 0xb1403c808b0a1e 0x22c43de8445072e 0xd7c1ed80a9057a 0x12f42d884c90046)) (q (w 0x143e261806f0846 0xcec19f86ed0a29 0x16c426480230662 0x1272198c4bd0d4a) (w 0xc4c27884ef0066 0x143c4b480b90662 0x12f427485b107a6 0x132401182b7025e))))) (q (q (q (q (w 0x8c3f5886100f2 0x13fc52443318992 0x1bc21184ef0eba 0x143c4b480b90986) (w 0x12f427485b107a6 0xcc432e833b825e 0x1102198c4e9097a 0xc4a220c4e9025e)) (q (w 0xadc36d849d835e 0xd6c220833b0cba 0xf4c28789690662 0x130c03784c90046) (w 0x13a4352812f0b62 0x253446c4331897a 0xadc18686e90f36 0x1b3c3fb430d804e))) (q (q (w 0xc36013830d0db6 0xe64277840b0eb9 0xcee274833107c2 0x1f443cb87e70eb9) (w 0x1b1c03c82b11196 0x4bc2d8833b0e6e 0x13a43528331061a 0x1bc2648023097a)) (q (w 0x4bc27484190986 0xeec44d412f897a 0x41c08c85a90ace 0x1c5c2648023098e) (w 0xac627487168233 0x13b4517412f825e 0x1be41f084088663 0x1a641cc88db05c2)))) (q (q (q (w 0x11b42638655063e 0xd7c46b8425025e 0x130c03782490e2e 0x8c45884c90046) (w 0x1a2c261806f0992 0x464405433b898e 0x1acc37c88cb0b16 0xe641db88db05ba)) (q (w 0x1a6438b833b1162 0x1bc264802306be 0x13ac263868b0986 0x13ac38b41198e2e) (w 0x49c38d85448677 0x13b431589e3145e 0x131c38b833b0d16 0xcec34583e711a6))) (q (q (w 0x4b4097846d0d66 0xede08c84c70caa 0x131c1d983310d15 0x132401187170776) (w 0x1bc26a85a88663 0x99408c812d0986 0x280426386b30c56 0x8c1db84eb0d16)) (q (w 0x131c38b84ed0992 0xe64198840a876f 0x13ac34583e7076e 0x1acc08c812d0e2e) (w 0x13b40634119898e 0x98a1dbc0e70663 0x102c38389351176 0x98e1db8399025e)))))) (q (q (q (q (q (w 0xf4e21880511391 0x146a20cc12f0ca1 0x4ac017804300ce 0xecc1cc812f0832) (w 0xf4c175802704c6 0x236c14e8423075a 0x46407380c70862 0x132401184c300de)) (q (w 0x3f41c4843e84c7 0x4ae095882a81fb 0x31c1d983990146 0x28e264802301ce) (w 0x28a1c4c8f9070d 0x1bc124826311be 0x194426480230986 0x4bc26382630712))) (q (q (w 0xeb41d983990232 0x132401180e7018e 0x193c26586948147 0xeb4263804b0712) (w 0x19d4346812f0d1e 0x1bc124811911be 0x31c1d980a30986 0x1054264802301ce)) (q (w 0x98e26480230232 0x2634097886f0d1d 0xa7434683ad07a6 0x1bc08c869504c6) (w 0x39c06383b30986 0x28e05184c90046 0x8c051842301f9 0x4bc261806f0992)))) (q (q (q (w 0x28e07380c70232 0x3f615b88f909cd 0x462131c3cb09bd 0x132401180a3119a) (w 0xe2605880e88147 0xf2e0cb898112e5 0x217220cc39f1015 0x3640534441817e)) (q (w 0x26609e80988997 0xbee14482fb07bd 0xf7e008800b0e01 0x87e038823f043d) (w 0x111211fc4db0609 0x66a0bcc18102f2 0x12f42ab4181836e 0x20620cdc4eb0ade))) (q (q (w 0x27dc03744df86ca 0xe41f587fc89cf 0x143e494806e87d7 0xf961f183e50ea1) (w 0x155c41584c90abd 0x27bc2b180ff1352 0xfdc46d88f68a2b 0x237403743f987f2)) (q (w 0x157e25e856e8a37 0x197226ac4d500dd 0x1a4a01cc54d0072 0x15f62d8854d0222) (w 0x1a2c2a189cf0c9d 0x102a2a1c58d0baa 0x19121f4c40307d2 0xc0618085490076))))) (q (q (q (q (w 0x1aca2c1c07b0335 0x74e01b86bf03a6 0x1f42251c4a300dd 0x1962162c027058a) (w 0x13ac3ad43018602 0x19ac08280488b0b 0x16162b485850ad2 0xc2228ac5150ab5)) (q (w 0x6ac4494309920e 0x42c29741ad835a 0x43c2a9452f8a66 0x25c2087c52f0242) (w 0x12cc0fb452f84ea 0x1d7c03741f7914a 0xd7e1af806e8967 0x1ba100c20100dd))) (q (q (w 0x128403744b18962 0x108e211806e8943 0x1ba214c4930851 0x124c1b2449b8936) (w 0xd6e1ad806e86cb 0xd9a1aec35d00dd 0x12bc03743678926 0x1436286806e895f)) (q (w 0x1ba213c493084d 0x145c03745878faa 0x1646452806e8a2f 0x1ba2cac493113d) (w 0xa5c03745a98dca 0x16be3b9806e852f 0x1ba2d8c8a700dd 0x230c03745d58d8e)))) (q (q (q (w 0xd3e1a7806e8c8b 0x1ba1bbc37700dd 0x854037465191be 0x19563d9806e842b) (w 0x1ba32dc7b700dd 0x12d403745558aaa 0xd4e1a9806e896b 0x1ba331c8b100dd)) (q (w 0xe0c037466b92ee 0xb36166806e8707 0x1ba337c73700dd 0x125c037467d8f7e) (w 0x1a0643a806e892f 0x12fa346c83b00dd 0x1ee403744bf8926 0x1a5e4df806e8d23))) (q (q (w 0x1ba0ffc49303fd 0x27ec0374027804e 0x1a8637c806e8d37 0x1ba127c24f00dd) (w 0x124c10246a391ee 0x37606e806e840b 0x1bc2354c4931181 0x82c03746ab8926)) (q (w 0x1ab63ab806e8417 0x1ba186c30d00dd 0x9ac037445d88ba 0x1346268806e84d7) (w 0x1ba131c26300dd 0x9c4037419f833e 0xa7614e806e84e3 0x1ba061c0c300dd))))))) (q (q (q (q (q (q (w 0x124c26f447d88fa 0xfe61fc806e8927 0x1ba162c2c500dd 0x1544312406f83ee) (w 0x304054847883ef 0x255432d80dc88f3 0x16c00b82bd084a 0x1434151405b83e6)) (q (w 0xbac0b982ff12aa 0x52c018818f12fe 0x7844ad87830696 0x95c21a805b02b6) (w 0x72c0e487010326 0x1004274808d01f6 0x30402784eb127a 0x102c345405b924a))) (q (q (w 0xe6407780ff098e 0x16c0b88015111e 0x30449e84eb0eea 0x13c04680fb124a) (w 0x37615c833480b7 0x31a0a5c48f0609 0x16e07380ef00b6 0x1dd4203433589e2)) (q (w 0x1aac3de440188f2 0x101e00a80c111a2 0x101c25183510801 0x1ccc07f881f04ae) (w 0x13b40b88425127a 0x30406e80fb066a 0x23402d813b124a 0x3ec02d828b009e)))) (q (q (q (w 0x16c041804f011a 0x244027808d01f6 0x13c04680fb00b6 0x20e1af82e680b7) (w 0x1e2a048c0c901c5 0x102c2f840dd8066 0xa2e27985e68277 0x1662173c4c10045)) (q (w 0x12dc047433581d2 0x10060868720811f 0x4462f881110e41 0x166207ac08701e9) (w 0x13cc07785f1020e 0x41439044078aee 0x101e2bb84070bce 0x11e61de84cb0835))) (q (q (w 0x1bb4251c3c50e29 0x132e07f85f5014e 0x258407a81490bcd 0x11e42658071019a) (w 0x17d40318069005e 0x522034c40701fe 0x33414685e710f6 0x3d620380ff01ae)) (q (w 0x17bc14680d312d9 0x5240df836d0bce 0x21c01185ff0546 0x27c37683c50592) (w 0x17d42f880f5014e 0xbe418b860101fe 0xd0202cc059080e 0xbe402c83bd11fa))))) (q (q (q (q (w 0x16620380ff0bea 0x34e1a0841711f9 0x5220dfc27912c1 0x6fc2f382c9810e) (w 0x29c04f86cf00be 0x29e20380ff0bea 0x25842f3871b0291 0x18406980a700e2)) (q (w 0x3fc2fa806900b2 0x14442fc4059880e 0xe5c1a785ef06a2 0xf1c0ff84530d42) (w 0x61405282cb038a 0x17d4006800f0016 0x1e542f585f10c02 0x5242f3828d080e))) (q (q (w 0xa3427680db01fe 0xd0c02181490bce 0x16402b80730dfe 0x17d407f840701a6) (w 0x1a6005809e80af 0x15e02c80ff00ae 0x1a602c80ff00d1 0x3d2053c00b00b1)) (q (w 0x17d4035802f08f2 0x1a402b840701fe 0x179c1e1814880af 0x15c203807112c2) (w 0x1a402180a7014a 0x39202bc0ff00b2 0x9044b08795040e 0x101c07f85f5047a)))) (q (q (q (w 0x268202cc09b012a 0x1a603080630686 0x1e040a487f10086 0x1bb401780590bce) (w 0x17d41da83af0776 0x15c04a840701fe 0x5f410b8792814f 0xff43c0806b01ca)) (q (w 0x3fc2fa84eb0682 0x17a069c29f080e 0x18c03486cf0356 0x5243f8804300c2) (w 0x3fc2fa829f01a6 0x15c04d8095080e 0x29c2fa84a30bce 0x17c01784a280bf))) (q (q (w 0x17e05384070bea 0x17c422802d00b1 0x21ea02cc057080e 0x3fc04380a1019a) (w 0x106a02fc40700b2 0x1a603980d90682 0x1a4050808b0e29 0x13ac07f85f5080e)) (q (w 0x21142f3805f0292 0x16402b8407005a 0x1a6005806080bf 0x39410b879302fa) (w 0x3fc27583fb0f02 0x17c13f82c9080e 0x1a2043c0570126 0x1a607f823d12c2)))))) (q (q (q (q (q (w 0x2c03183410591 0x17d403485e7010e 0x1a602f805701fe 0x52403687230bc9) (w 0x18403181cd0682 0x15c11486010bea 0x1a4050807300be 0x1b6203805901fe)) (q (w 0xd04123817d00d5 0x1b4021814909d6 0x17c02b85f504fe 0x1a4050807303ba) (w 0x1b6203805901fe 0x90c043c6e70e29 0x179c4b0806100ae 0x1a402f81dd00da))) (q (q (w 0x15e00c805901fe 0x15c29b84f30221 0x164077821880b3 0x42c145405780ae) (w 0x15c2ab80ef0b32 0x16420085f080b3 0x180202bc0570aae 0x1662f280570e5a)) (q (w 0x9a02fc1cf0b91 0x8da030c71503fe 0x125429b406989d6 0x9440c380b480db) (w 0x11aa049c2650a52 0x24c11c823503aa 0x13bc2fd80590a52 0x17a42da85f30066)))) (q (q (q (w 0x1794077859900ae 0x13ea049c4eb0bfe 0x14a411c823503aa 0x2c427785fb00b2) (w 0x16d42f9809301d6 0x3bc2cc80570bd2 0x179c27585ff0bca 0x27fa02cc60109e6)) (q (w 0x179c0ed84eb00ae 0x24e27785fb09e6 0x166402b83b507d5 0x13bc2fd832301de) (w 0x24e27587150126 0xf2a04ac2e112f1 0x13bc03440a78846 0x17dc02f80930bd6))) (q (q (w 0x17a42da85f30972 0x179c077859900ae 0x17e27585ff09e6 0x1a638a833d0411) (w 0x7442f985e90051 0xd3a049c5b500ae 0x11bc2fc845d057a 0x99a05ac5fb0bea)) (q (w 0x3bc2cc809300d2 0x14dc2fd84f30bce 0x1a627784eb00be 0x10740b882af0395) (w 0x180438a80b5082a 0x13bc05385f909d6 0x1724022808f00b2 0x17dc02f853700d2))))) (q (q (q (q (w 0x16627585ff0972 0x8a02fc12f1315 0xb0c479406990ee 0x2d607f882a8127) (w 0x1892066c125022d 0x33628a80cd12c6 0x188a069c47d0e81 0x134431680d3118e)) (q (w 0x10c29d83230066 0x34e2f384c30f82 0x17ec29b81eb00c9 0x1962fa831f0642) (w 0xddc1af83b30a2d 0xd34284857681b7 0x17c41cc835f00ae 0x3d632885d501b6))) (q (q (w 0x198c1cc80db0275 0x103a088c3e100ae 0x17ac2f882f300ca 0xddc06d86fb0546) (w 0xacc15c80090732 0x1a8407a847d0cc6 0x17d402b82150222 0xb8446d871680cb)) (q (w 0x17d41cb82bd084a 0x198c350806506be 0x1e4046833480cb 0xf6c054805700ca) (w 0xec409d406586be 0xf841cc80570bea 0x17c2032c66300ca 0x13a40ff40f580b2)))) (q (q (q (w 0x8a08bc5fb0223 0x17d426081ff11b6 0x4bc2958814825f 0xc5c30088050bde) (w 0x15c1cc8117081e 0x58a047c08f0be2 0x13242f8411792b6 0x15c13485ea825f)) (q (w 0x13a42c6413b8e96 0x61627f86928293 0x6fe30b87bb0c69 0x13ac0e2c4bd0d49) (w 0x2e43bd41cf8bea 0x81e1fa834c83d7 0x7162fa84e90389 0x130c0b082030d59))) (q (q (w 0x8c42c442038bea 0x49408f85750aca 0x57c0b0815b1242 0x47e10181cf0d12) (w 0x19e432989c10ea5 0x1a643358817023e 0x130c26484c70cce 0x10cc21b84310bea)) (q (w 0x1a240af816102b6 0x47e0e2869f039e 0x17d425e84ed0d49 0xd74151411f823e) (w 0x169c056842905b2 0x47c00584470f42 0x56e0e9854e824b 0x180a0afc9d50d89)))))))) (q (q (q (q (q (q (q (w 0xaa0b0c1bf0c2e 0x4960098011024a 0xaa0adc15b0c01 0xa7c17480110a1e) (w 0xd84009800b062a 0x169a009c12506ce 0xd6c1b841259002 0x27420dfc11f0026)) (q (w 0x168c2a0867f0f0a 0x73e0458012838b 0x74e34789010b81 0x56c092c3e70249) (w 0x1b642d081d3038a 0x4428781bf0096 0xd6c1c786db062e 0x4c1c581cf0dd2))) (q (q (w 0xe243a8415b823e 0x18ec2de86770c16 0xda44e183e707da 0x168420680e9081e) (w 0x6fc36c80790976 0x2b415182bf062e 0x1ba41ad838f0016 0x56c1ef80130716)) (q (w 0x18020adc11f039e 0x49609281bf8986 0x4940e2c4c30be1 0x73e26185ee824b) (w 0x15a092c15b024a 0x56c09281d38986 0x49400587a0824b 0x2552092c013071e)))) (q (q (q (w 0x494214801111ea 0x3f20adc01306be 0x10e400886e705b2 0x26141ad838b0dd2) (w 0x10a41d340fd8026 0xe3c1c5898501fa 0x1bca07ec1250026 0xe3c2ca829f05d2)) (q (w 0x494009815b0716 0x85608c84428407 0xdd210bc08b0db1 0x1e410b80ed0066) (w 0x3f4092815b071e 0xe3c18940fd8026 0x80c1ad80fd0dfe 0x3f6005811f0026))) (q (q (w 0xcbc1ad84eb03fd 0x4c1c7800b0626 0x3ba07ec11f01fa 0x130c07741258992) (w 0x1894464863482b7 0x148402b42038af6 0x3f40468012842f 0x3f63ee85ee8027)) (q (w 0x47c1c683af0df9 0x8a600983908433 0x15c2f787dd0bc9 0xd9401342358b32) (w 0x91e29f85f08473 0x1bf2128c11f0545 0x47c3764269823e 0xa2e08f832e84ff))))) (q (q (q (q (w 0x1f1a151c11f0f19 0x47c2c842af823e 0x58e08f8162857f 0x1b3a161c11f11b5) (w 0x47c46542c9823e 0xba608f834e85b3 0x1cba179c11f1109 0x47c2ee42f9823e)) (q (w 0xcbe08f85548647 0x1b6a19ac11f0681 0x47c33e433d823e 0xd3e08f86908683) (w 0x93a1a8c11f13e9 0x47c351424f823e 0xda608f896e86cf 0xd0a11dc11f0475))) (q (q (w 0x47c1164343823e 0x68e08f81a2845b 0x27121b6c11f0dfd 0x47c1c34371823e) (w 0xe1e08f873086eb 0xab20efc11f03bd 0x47c16042ad823e 0xc3608f830c8583)) (q (w 0x30a1c4c11f09ad 0x47c16240c3823e 0xe2e08f83f8858b 0xec2037c11f00dd) (w 0x47c08b438d823e 0x47e276875c822f 0xe3e43080130d61 0xe9e25e84e90c8d)))) (q (q (q (w 0x1de21d8c2c3071d 0x6e602981b90922 0x18e21dec0330311 0xa3c41e43c58992) (w 0x131c31f42918522 0xf7e275863c878f 0x190c149828f08b1 0x143a1f5c649074e)) (q (w 0x6540b182bd02de 0x16bc14b825105e2 0x132432386390cb6 0xf1c3208423097a) (w 0x19020b7c3eb0986 0xd7c41143c788b2 0x13b432343eb85c6 0x62c32443f9897a))) (q (q (w 0x17340e8816f0c0a 0xbc21fec3a70c86 0xa5c1128251030e 0x19042d784230c92) (w 0xfe430e81d107fa 0x85426184bd0c8e 0x18142e683a70c86 0xe3a0b7c3c502de)) (q (w 0xddc1ba42258766 0x9a21bbc423071e 0xbca1e2c0530572 0xa4432443f980a6) (w 0x108c05386508523 0xa4431d8649078e 0xe9c3218293051e 0x18fc26486390986)))))) (q (q (q (q (q (w 0x191c1ef816f098e 0x7220b7c5e9097a 0xeac13441e383c6 0x12a2147c2b7071e) (w 0xa4621185b105ee 0x223c14d8361057d 0x13bc275843f05d2 0x2592149c50f0846)) (q (w 0x108c2408157002a 0xa4c17884b309de 0xafa178c4eb0846 0xafe14984eb0a16) (w 0xafc14f82bb10ad 0x1952149c2930846 0xa4c230829f09de 0x3aa149c2bf05e2))) (q (q (w 0x78a15fc03f016e 0x9d412741e382da 0x93a08bc95b022e 0x6ac0f842f18a5e) (w 0xa0426842f78fd2 0x7341828445084a 0x3c25a806b0466 0x9541bd800d0006)) (q (w 0x55c13e817f017e 0x6dc13082f702b2 0x13bc0a183b3005e 0x224c27b87e882af) (w 0x6dc0a184ef02ae 0x106a0a1c02f053e 0x3041ec4157866a 0x1ea4109816282ff)))) (q (q (q (w 0x167212ac1970a96 0x43c2ad853b0212 0x43e15b85208213 0x25a420583e71345) (w 0x3ec2e5427d8eba 0x13c413e80ff05b6 0xa4c17484770b62 0xe5c003835f09b6)) (q (w 0xe6419785a90a1e 0x22fc15e88fb08ba 0x22ec39e427d8846 0x1af424f86148503) (w 0xbde35f862f0bf6 0xaf421f849b072d 0x2a412a4305917e 0x95643b87ff0066))) (q (q (w 0x9f400882bd0a1d 0xe9e3b387b486c3 0xf1e34784f30c5d 0x17b422d872b0216) (w 0x19642d6856b0bf6 0x18bc05484988217 0x12c3108851022e 0x15242c784450216)) (q (w 0x17ec15e846508ea 0xe9c32c85ad0ad6 0x2c045808d0022 0xd8415e867f00f2) (w 0x15ac0d982a68017 0x102c1dd89a5136e 0x461cc83e71356 0x42e34783b31355))))) (q (q (q (q (w 0x42c33f80110d7d 0xf1a005c00b117e 0x163c2d68245020e 0x4341fa868e8023) (w 0x21da085c5ad0022 0x19c208bc5ad0bda 0x149c30a41b38bda 0xa9e26485fa848b)) (q (w 0x147415f80350659 0xf8c1f28503099e 0x5bc000403582de 0x83e0b7820e8003) (w 0x133a09ac16f0269 0x5bc058432d82de 0xa60b780288163 0xf921cdc16f0735))) (q (q (w 0x2424025416f82de 0x1a8417a8808878f 0x10ac2a4814505b6 0x11f40cf827f0d1e) (w 0x243e486590cc6 0x15aa0a2c35f072e 0x176c2fd814512ba 0x2a42c780c50022)) (q (w 0x2c236401181ce 0x4600880bf0017 0x442d680c10015 0x1a3c085840a8023) (w 0x2341f0838d0ad6 0xd041ed83990116 0x44005835f0cc6 0xd7c40383da8023)))) (q (q (q (w 0x42e08986630732 0x2fc2c788470d7d 0x1a3c008862f0216 0x16b2085c6630732) (w 0x42e23e810b02fe 0x42c1ed838d0cc5 0x18bc082816506be 0x42c103858f0022)) (q (w 0x16b2008c07906be 0x1092008c011011a 0xe5c06d82bd069e 0xd7c08580110cde) (w 0x36e1e2804a8023 0x24b2005c0110015 0x5740d640118472 0xa1412581bc820b))) (q (q (w 0x23ac2f3410b81d6 0xc2c29b41138bf6 0x14ca0a2c5fb0be2 0x23242d9417f8616) (w 0xaa0d6c5a50ae6 0x1afa103c9550ca2 0xd7c1ed42399176 0xb6e00c82da8497)) (q (w 0x12a185c4c50ce5 0xcc0754397922e 0xf660228710878b 0x1e7a1edc55f00ad) (w 0xc7c17d43df81fe 0x3e21fec04107cb 0x108422a44018066 0x832203c1730116))))))) (q (q (q (q (q (q (w 0xcb40b7441783ca 0x171c35382bf0e8a 0x2cc074416f87ce 0xafe0e880288167) (w 0xcb631180b90c05 0x3a4075803505a9 0xd618c831b063e 0xb56045801903b9)) (q (w 0x43418cc0c700ad 0x1294271410d89da 0x43427683da8637 0x8de11b804a821b) (w 0x158a1edc4bd00ad 0x4542c744218336 0x12e42a241158a92 0x13cc08f442b8a9a))) (q (q (w 0x274a086c10d0863 0x10220a0c28d0282 0xc8c25e869309fe 0xee413f831705da) (w 0x35c04c83990776 0x27c06780a50eca 0x55401082410116 0x15c08684f303da)) (q (w 0xb43a9402181fe 0x26614680e3047a 0x27e13c827b0ea5 0x8404f80c90131) (w 0x24204cc0ff021a 0x8f44d88091805a 0x242067c9bb051a 0x50411e899504f6)))) (q (q (q (w 0x13cc04c80cf07ce 0xf8401080ff021a 0x39404d86e68123 0xa341c38099805a) (w 0x6d41c3810c819f 0x3fc14683e1019e 0x12dc4b540cf821a 0x9ec4b8865109da)) (q (w 0x8404880cf04f2 0x13b4454896a8123 0x9ec04f89710ca2 0x244010826104f2) (w 0x8f40108162819f 0x43407f80cf051a 0x1b3416c809881af 0x35c072c01902e6))) (q (q (w 0x3fc067828d021a 0xe4c1b7899c819f 0xb2448740d781c2 0x38406b827f013a) (w 0x441b6806a813b 0x1e644b8401181b2 0xd9400884b50192 0x1cc04d80970726)) (q (w 0x8f41088243013a 0x13cc0458011851a 0x33c01080ff021a 0x2e40f58680812f) (w 0x26ec471809f0c1e 0x98413c827b12a6 0x15c04880cf012e 0xdec36640918042))))) (q (q (q (q (w 0x9c04c40978032 0x22c00c83710d9a 0x39413989cb012e 0x272c139823d02c6) (w 0x8407f810d0122 0x1c4045880c8123 0x8407f8163047a 0x86086809103d2)) (q (w 0x1c603b83730725 0x12203bc33100ad 0x1dc0108431020e 0xbe410c838e8043) (w 0x13b425e857c80ef 0x86279802100ae 0x7e1dc808b003d 0x8601083b700ad))) (q (q (w 0xc62048c3bb0dcd 0x1a2a048c09101ce 0x25e3158545024e 0x23407f809101f5) (w 0x66406981148123 0x48c05d819b09de 0x3fc41580fb01ee 0x266048808d0042)) (q (w 0xcc30187190c59 0x1c642a3409b8d96 0x1b2c04d81210a72 0x13c0cd84ef0096) (w 0x20ac07d81230066 0x244046802101fe 0x23413e804f8132 0xecc25f409983a6)))) (q (q (q (w 0x10c007812311a2 0x3ec04c80910042 0x10aa021c08d01fe 0x13ac02784d10242) (w 0x10c0cd809901f6 0x24405a8123011a 0x12a021c0ff0042 0xd3c08481430bae)) (q (w 0x11f433183b5055e 0x16141a6824b0f7a 0x13e1af80430042 0x89c2e582db04fd) (w 0x8407f86a1009e 0x13e23e86630086 0xda416c83b9044d 0x842c28663009e))) (q (q (w 0x86c0b4404f8086 0x74c0274091805e 0x58c1598182809f 0xb6017802d04a2) (w 0x11ca04cc6e700c5 0x5cc11d409b81fe 0x3fc04d85cb0836 0x26204dc0430042)) (q (w 0x42420d823b003a 0x8407f809b044e 0x124c16240998086 0xacc00e82d10dd2) (w 0x42420d83fb0476 0x10c01080ff044e 0x36400f401d809e 0xb200fc41b0476)))))) (q (q (q (q (q (w 0xb5405280a100e6 0x22c00f85cb0032 0x8407f8099003a 0x64038401d8086) (w 0x7408080af0116 0x76021802101fe 0xcc3d189e30d15 0x172c022804b039a)) (q (w 0x111402b80430042 0x3c00683bb0296 0x3fc00c806300d6 0x172c2b4827f005e) (w 0x84021801d076a 0x50c03a8168801b 0x1ac022804b09ee 0xbc1b483ab00c6))) (q (q (w 0x7415784ef0212 0x3408080ff044e 0xbfa00fc0430042 0x32438082eb00ce) (w 0x4140f881630122 0x6c00380030fd2 0xbc2778209003e 0x4241d582af06d2)) (q (w 0x7400682270202 0x10c01080ff009e 0x4242ec85ca8007 0x1400480430042) (w 0x89c3e28334800f 0x2400280070032 0x1600180430042 0xeac40c81ff06b5)))) (q (q (q (w 0x8408484eb066a 0x68a003c0030086 0x260e481cb02fa 0x5400483090095) (w 0xc5c2ec86e7054a 0xa2c07981dd014a 0x22c0508073066a 0xc00280ff076a)) (q (w 0x1c40108043000e 0x3fc003808b076a 0x22fc0f34005800a 0x10c00282270116) (w 0xeec27a40078042 0x1c2e583af0686 0x840218005044e 0xe641c740038006))) (q (q (w 0x1e026804a800b 0x2645b82bb1101 0x1f22006c4ed13f9 0xa7200ac35f0116) (w 0x64c025401b8986 0x7e3d4804a803b 0x12a010c4130095 0x9dc1274025804a)) (q (w 0x29c025402d85e2 0x39c1c0803c8087 0x18e3718674809f 0x1a1430088d50c35) (w 0x702033c60104aa 0x14da035c14f029a 0x148c32e40719286 0x1ff429b407391a6))))) (q (q (q (q (w 0xe1420740758992 0x1d626485eb00ea 0x22e206830307a1 0x6141f3816f0c01) (w 0x22e07580e90116 0x9943ae83e708cd 0x262c3ad85ff1346 0xb94346409180be)) (q (w 0x2441ed80d48133 0x28f4342409181ce 0x278430586230d06 0x24627780e70122) (w 0x1e4042827d0045 0x276308838e8137 0x15ba002c0050045 0x27e074827f00f6))) (q (q (w 0x197a050c2b70939 0x29632c85e1090a 0x1c32045c0b90115 0xf143b840a78072) (w 0x2d61c78022815f 0x1da064c003042d 0x24417b40cf8066 0x35e3ee898a81a7)) (q (w 0x428f83570809 0x1f8418383e3007e 0x26c04086b705ae 0x1c4c2e285ff01ae) (w 0x262c39e875d063e 0xe644318394807f 0xb5c45d87dd00f2 0x1f7403c827d0bf2)))) (q (q (q (w 0x1c544c5803f097a 0x7fc4b4875d0e7a 0x9c40ab403f81a6 0x15bc03c83c3028e) (w 0x17fc0538a430fba 0x12f402c40818e2a 0x25a4030898b0102 0xa3a01fc1ff007e)) (q (w 0x1341d34061835e 0x29e2e780ae8103 0xccc0ba809f0bfd 0x20402580a1062e) (w 0x173c4d5875d014e 0x25a405c8715071e 0xe3c357842300c2 0x25a438a898b0b9e))) (q (q (w 0x1d6c01f81ff0122 0x1860018714807f 0x194438a403f807e 0x24601f81ff0846) (w 0x1af204fc2b50eed 0xafa039c52300e6 0xc8417d40a18916 0xe632e854d0072)) (q (w 0x2062053c05f0bfd 0x144c14c82bd06fe 0x1c541a3835f0d36 0x29c35e865d0d26) (w 0x39c06a81ff007e 0x2a412540918122 0x1e420580e907c2 0xe3c1af83990fd6))))))))) (q (q (q (q (q (q (q (q (w 0x1a4c0488715014f 0xfc0ff80e701aa 0x16fc07380a08123 0x12f403240a18d0e) (w 0x7fc01f80af8e2a 0xd0401140918122 0xfcc1c6836681a7 0xf0c33740d587e2)) (q (w 0x2a407480790b06 0x1c5403280d50496 0xfe01f81ff0122 0x1a82026c04d0559) (w 0x19438a409186a2 0xe3c06a809081af 0xfe030803e8123 0x2e4058867709f5))) (q (q (w 0x1e404280d28163 0xdb43b0825081a7 0x3661fc804a81ab 0x12a01fc03f0e2d) (w 0x99426a4045808a 0x9fc3d8825081c3 0x2a401982c081cb 0xfa079c7ff10ee)) (q (w 0x1ac01440f789d2 0x170c34e803480d7 0xd60fe85190cb2 0x1f6a080c82f0c35) (w 0xc7c303865f03f6 0xd64af81fd006a 0xd40df882f039d 0x181a01ac0f7038a)))) (q (q (q (w 0x74403541058c6e 0x4564cc855c821b 0x1afc38783030fd9 0x41405280b9063e) (w 0x9f42fc40a583fa 0xe041f384f90046 0x18042fd807904ca 0xe5205cc0e7046a)) (q (w 0x1ae42b883bb08c6 0x1f7403c809b00f6 0x197c4178749105e 0x29408080b9105e) (w 0x1cb411580b0814b 0xa140ec81d501d2 0x182c132867f0b7a 0x2c411182828163))) (q (q (w 0x1a1430582650bde 0xfc07b8035014a 0x1a541e785f0814b 0x296052860d0cea) (w 0x2c630581050201 0x4b405880e10319 0x75c052803501ee 0xd541ee4035814a)) (q (w 0x1040e8810a814b 0x4d41cd840e8163 0x3a41c288ba8173 0x2e646983ed0172) (w 0x63a070c427040d 0x17aa080c251089e 0x176c45f4105868e 0xb8408283dd0152))))) (q (q (q (q (w 0x17ec40c83590202 0x12c20a8429011e 0x17ac2f285fb0162 0x130c01f80f7006a) (w 0x2c601a80e105ce 0x12bc1b381650f95 0x175403c843d04c6 0x1944070c35f0cde)) (q (w 0x1f2c03d81648203 0x4041dd82c30ab2 0x15aa080c06506be 0x99433183bb1332) (w 0x93407041058d7e 0xc6c1314105820a 0x9941af85d5087a 0x42c1dd81148217))) (q (q (w 0x41432f82651106 0x194421184e90202 0xfc058803500ca 0x16d42f980b88203) (w 0x8c2f285fb0c02 0x3dc26485eb12be 0xaa05cc1010046 0x20140fe410180ca)) (q (w 0x6940084105881e 0x7240e3816d033a 0x10409f804b03ca 0xc1c3cb854d0066) (w 0x15bc16b8609101e 0x1e404d807b0d6e 0x26ac4d7831f01d2 0x12f439e871512d2)))) (q (q (q (w 0x13cc073875d00be 0x13b4045401189da 0x17c42f785eb0bca 0x130c279801100bf) (w 0x8a008c4f300be 0x130c03c808504d6 0x105c01c405f8022 0x47c057871506be)) (q (w 0x130c1e384f30022 0xe6276873d00be 0x4ea02fc4ed03fd 0x17c03284f309e2) (w 0x4627680110072 0xe64189870300c5 0xe61c782b7051e 0x17e07680dd081d))) (q (q (w 0xe3c1734063821e 0x130c008808b811e 0xbe40d785ee815f 0x4403c871500ca) (w 0x3f206ec5e5015e 0x2bc06e871500ca 0x1d7206ec4ed0bca 0x24638a8091014e)) (q (w 0x37207ec0af0022 0x117c025410f8a42 0x1ce416983f911f6 0x26c18b82f9001a) (w 0x2bc031840f00f2 0x43c1c7839901ba 0xed44ec409b8022 0x1ec17c84210066)))))) (q (q (q (q (q (w 0xe2057c38f00f2 0x2bc07680e90066 0x3f408780dd0136 0xe644f440398022) (w 0x182c008810f071e 0xe449b803901fa 0x21a4197401189da 0x26e00185208073)) (q (w 0x4623f80c90021 0xaa057c5970629 0x30c12840dd8006 0x8a407240c38a7a) (w 0x39612882ab04fe 0xbf416e82f50d41 0x102c274874a81fb 0x41411c410f8be2))) (q (q (w 0x1cc2f08185073e 0x23ec07d40738046 0x31a07dc42307fe 0x234a082c4ed0022) (w 0x20bc2f741158e8e 0x48e4e085ee8243 0x4600881050e41 0xe8c1cc838f0dad)) (q (w 0x49e0cb804a820b 0x12a029c0530095 0x1c7c025413582e2 0x50e0e1804a8283) (w 0x12a0a3c1cb0095 0x784025405580aa 0x53636e804a8297 0x12a0a7c7ab0095)))) (q (q (q (w 0xd8c02541558ec6 0x5a63fa804a82cb 0x12a0b6c81f0095 0xb34025416f868a) (w 0x5ce0db85ba82e3 0x12a0bec24f0095 0x8340254183882a 0x63e0c7804a830b)) (q (w 0x12a0c9c5350095 0x4e402541978622 0x6660d4804a8273 0x12a0cec1df0095) (w 0xf2c025416b82d6 0x696150804a8347 0x150a0d4c5010095 0x16c02541af836e))) (q (q (w 0x6d60dc804a80b7 0x12a0dbc1e30095 0x19c025402d805a 0x6e61ec804a80cf) (w 0x12a040c0810095 0x13402540af815e 0x13600180228097 0x2d61cc83a10169)) (q (w 0xa8a0dfc129072d 0xeec36941c18572 0x71628286248387 0x18320e3c0110905) (w 0x72600886030172 0x8540e5c3610a41 0x130c0e541cf8986 0x4c16183908397))))) (q (q (q (q (w 0x4e606c82b90272 0x15620eac4eb007d 0xeec1d68269077a 0x180c0e4838f056e) (w 0x1324011898b0022 0x2b41d841c98886 0x15602a81d9856e 0x15e405ec0bd0495)) (q (w 0x248c1f083ef0c16 0x8bc14341dd91a6 0x6fc29c855903b6 0x181c0ee81610256) (w 0x18340e4859b00aa 0x186c00886030986 0x262c0e786130c2a 0x13ac22184c90046))) (q (q (w 0xf4c1c740559316 0xa7c1e98374837f 0x182a0edc3b1071e 0x5841f083e7017a) (w 0x76c30380f111a6 0x166c26484430046 0x186c0f786190392 0x4430184c30c1a)) (q (w 0x186205ec0550c2a 0x15405e81ef09d6 0x26c30a80110c06 0x4401f80c680ab) (w 0x586409855a817b 0xe3a0e4c0110171 0x3f42c041dd8776 0x5820efc3b103ba)))) (q (q (q (w 0x38412583bb0152 0x38600886510716 0x384311832d059d 0x77c30f811d0406) (w 0x85405187410b3a 0x18b405e80550986 0x443128635039e 0xefc1ae837c81c3)) (q (w 0x1d020b0c4af07ee 0x38600880e10006 0x2b20efc2450ad5 0xec415b85710c62) (w 0x442d980b903ba 0x1ce40d0854083c3 0x103c18b832b0e76 0xe3c07e80810732))) (q (q (w 0x4405c83b1056e 0x85407084c3039e 0x15405e84c90046 0x3f404081c68343) (w 0x130c0e783b1056e 0x2f42648023042a 0x1a82040c0550146 0xf842b68651095a)) (q (w 0x261c040859f11a6 0x2f426181e10342 0x154051821501c2 0x77a040c4c90046) (w 0x1afc2d680b903ba 0x28c26480230102 0x2f402a8011042a 0x17f42b1408181c2))))))) (q (q (q (q (q (q (w 0x15400881dd0343 0x6820e3c695017a 0xd4328810b0776 0x28c08c85a5038e) (w 0x115c34a812f0046 0x15426180110102 0x20607080bd039e 0x15c42d983bd0159)) (q (w 0x7740ed83b1056e 0x73c4e381ba8147 0x14a404080e103a2 0x204070805503a2) (w 0x15ac12285ac815b 0x38405e81dd03b6 0x6c33f410b8d7e 0x16b4095858f00fe))) (q (q (w 0x8c08586590392 0x1ad40c587ad0992 0x15410a80ad0d7e 0x7dc0e7808101c2) (w 0xab200dc0110102 0x26c00d405582c2 0x6c27580bc8037 0x6c27480bc8037)) (q (w 0x17bc1f384848037 0x17942fd85f10c02 0x1fe00d80110bce 0x4401f801b0b31) (w 0x3ba01fc01b01de 0x6c4a740818036 0x14dc0a680c2815b 0x2b403f849505c6)))) (q (q (q (w 0x17ec2f280110bce 0x1fe00d86010b32 0x17e410389230bdd 0x17c42fd807f084a) (w 0x179c2f2860104ca 0x1b203fc01b0022 0x1664300807f000e 0x442f385e50bf6)) (q (w 0x22c036c0810036 0xb64322407f8036 0x12840fa80ab0aee 0x20614d84af06ba) (w 0x2ae00d80110225 0x13c2f780810095 0x2ac00381d90046 0x442f3860104ca))) (q (q (w 0x1b403f85f10bca 0x6c390801b007e 0x752003c01b00ae 0x6c39080070022) (w 0x4407b8598800f 0x6c077801b000e 0x17942538600800f 0x442f385fb00ae)) (q (w 0xfa003c0070036 0x102a003c00709d2 0x10341948325041e 0x13e237804b87ce) (w 0x146028808d05e5 0x179c2cc80b10be1 0x1b6003801b0022 0x17c401a80b90201))))) (q (q (q (q (w 0x6c00885e70b32 0xf92003c06d000e 0x484300401186be 0x6c0778006806b) (w 0x1c275803e800f 0xfe19385a2800f 0x1e00d8057000d 0x1a00dc30b0d65)) (q (w 0x109c0d140578492 0x5c4015406d800e 0x662036c00700da 0x1a03fc849020e) (w 0x1fc00340818822 0x2ae354800680ff 0x1a056c201000d 0x65400340b184ea))) (q (q (w 0x2f609380068173 0x1a05fc0bf000d 0x95c00340c18182 0x2ee05d80068187) (w 0x1a070c273000d 0x97400340f784b2 0x41e12d80068203 0x1a085c25f000d)) (q (w 0x94c003401d803a 0x4660b280068227 0x1a090c1b1000d 0x24fc00341278cb6) (w 0x7e00f80068257 0x1a0a6c383000d 0x2154003416182fa 0x5c6118800682cb)))) (q (q (q (w 0x1a0bec979000d 0x64c003418b840a 0x65611680068327 0x1a01ec0570079) (w 0x110400340578206 0x66610980068207 0x1a02dc05b000d 0x10c0034095812a)) (q (w 0x68614880068087 0x1a016c02d000d 0x53c0b140078016 0x7e0cc800b803e) (w 0x17fc30084190aed 0x1c5c09c802a829f 0x146c06180828273 0x52e0a5816a8347))) (q (q (w 0x109409c81a30055 0x51a036c95500da 0x25541af847d0f7a 0x1c5c274802b00da) (w 0x664029800a80db 0xd64af80348017 0x198416987ed00cd 0xcc06c80af0046)) (q (w 0x2f4074807901d6 0x2f400580a910e2 0x36c40c400b80da 0xac14b80d90026) (w 0x1c5c4aa800b084a 0xa54283818c8017 0x374036800b08da 0x10b4270400b83ae)))))) (q (q (q (q (q (w 0xac40054067885e 0x2c02d802a8017 0x1b613682848017 0x8dc005c33b0015) (w 0x11bc4a28968815f 0x268c4fe873d0106 0x7fc0c987151356 0x3660858187015e)) (q (w 0x2f421480250015 0xaf40bc816e81b7 0x36c0b08715060a 0x36e06c800b0226) (w 0x4d40a1410b8156 0x36c08081ab0273 0x3c0bc416b8016 0x5ac0b1801f02d2))) (q (q (w 0x2c08580d9015a 0x53c2f840d981b6 0x36421481a481b7 0x2ae05580bd0016) (w 0x42e06c81b50015 0x53e0db800f02a9 0x2f408580830e29 0xbfc12841558156)) (q (w 0x112c243848d0062 0xd6c09a818f0372 0x2c058821d0942 0x53c0b14169803a) (w 0x364005802702d2 0xbac0558107003a 0x42c0aa8715017a 0x44c0a78160804f)))) (q (q (q (w 0x36405580270016 0x6640ce8138804f 0x9e00580d9004e 0x2ae00581b5015d) (w 0x10744d1877d13f9 0x1c05e8187004a 0x9638a81ff0016 0x11f40c7848f0231)) (q (w 0x7fc0128715034a 0x3ac3aa40af8016 0x63c24781190066 0x9401380a9034a) (w 0x54c0fc40d98016 0x9c05481350372 0x2c01284ef0156 0x9606c8023015e))) (q (q (w 0x124279807f023d 0x18401240278b0a 0x1fe0cb800a804b 0x51c007848f0281) (w 0x21a055c16d026a 0x51c0078445047e 0x2c012813502da 0x21c055800a810f)) (q (w 0x234c2f54025804a 0xb9a043c5fb0be2 0x2f4214800b0306 0x5440d5818a8157) (w 0x3c01084ed03e6 0x4d40a38143008a 0x2ae00580250156 0xf63a4803d1225))))) (q (q (q (q (w 0x1d626480750be1 0x8c3a184eb0b1a 0x8415d814b057a 0x2c012801d02c6) (w 0x840d58970803b 0x4d400788fb0286 0x9400e8101003e 0x7403f401f8016)) (q (w 0x8c0a987428043 0x1140a084db0dce 0x8409a8147001e 0x9400f80a9003a) (w 0x8a00ec0c90016 0x1740a8401f807a 0x6a43bc8013002e 0x4e09a82bb00a6))) (q (q (w 0x234c32684750ab9 0x167a00bc7750892 0x5c4c385a30fc6 0x101c0418775010e) (w 0x9840218007031e 0x1d0200bc04902c2 0x5841308017050a 0x1b9c03a8022802f)) (q (w 0x3c2dc814109b6 0x73408c81850292 0xb40c38013002e 0x56427684eb0332) (w 0x534093841d0016 0x3e0558025003a 0x1e4074803f0749 0x940c784db117e)))) (q (q (q (w 0x3dc0c3801f0016 0x107405680b1017e 0x3c00980a9024e 0x13b400e814d0086) (w 0x5e055800b004a 0x863a4806d0e81 0xad4163809305a1 0xc417f8251089e)) (q (w 0x840e681850696 0xd7c1ae83d707aa 0x4c00b8049018a 0x13b4275800f026a) (w 0x740ae8435029a 0x2c0558043004a 0x89c058821e8017 0x2b4258800b004e))) (q (q (w 0x2ac27584ed003a 0x2e01284e9004a 0x2c02d81250045 0x1972007c1ef0017) (w 0x3e00789971336 0x2c01982c104cd 0x5e16f81c08027 0x2a00ec2bf0bcd)) (q (w 0x18c34a40219212 0x96011808502be 0x762f985b50039 0x23c45f84f30275) (w 0x74484807909da 0x44400585eb0bf6 0x16644aa800b04ce 0x130c4aa808b0986)))))))) (q (q (q (q (q (q (q (w 0x9e0508624803b 0x2200ec1d30039 0xfbc4bd4009808e 0x760ad801c805b) (w 0x6f413081870255 0x4cc3cf403181e2 0x179c485861e807b 0x6ca01fc55b0b3a)) (q (w 0x18a42ad40438e0a 0x8a022c6250c3e 0x8bc2f540438086 0x10c01080538aba) (w 0x8c4ab800b008a 0x89c00e836100fa 0x5cc005404389d2 0x58c2268352808b))) (q (q (w 0x16e211805700de 0x741b080430e29 0x11401080ca8087 0x11600e89570016) (w 0x2542c3832f02ad 0x161408480bf07ea 0x74149842301fe 0x174277804480bb)) (q (w 0x1f402184eb0466 0xfa021c01d06c2 0x1c113800b0e0a 0x2fc125405d803a) (w 0x5dc1f089ed038a 0x1674312861f0ab6 0x18e00e8007044e 0x75c2fb895f0875)))) (q (q (q (w 0x1c0e880411006 0x14e029800b003a 0x14c2a9822f0b31 0xac4021805d00c6) (w 0x14e021802b0086 0x16201fc03f0015 0x2c484805d8b06 0x21c40218053052a)) (q (w 0x1a021c04301ba 0x89c01f40538e0a 0x132413380ec807f 0x257c46385ee80c7) (w 0xf342fc85f100ca 0x2c020801d000e 0x12f4395856e80db 0x177c2f7406f8082))) (q (q (w 0x1bc2ab80650bfe 0x1b4274875d1346 0x1a036c00b003a 0x89c00e800b10be) (w 0x13a42f5855d007e 0x89c021806d0e7a 0x1f40314043807e 0x2c02180638046)) (q (w 0x14c0054043844e 0x89c3aa84e9003a 0x154c01f8599045e 0xfe02187430086) (w 0x1a010c5830041 0x5ca021c85f09de 0x162029c5e70b06 0x2c00e80530086))))) (q (q (q (q (w 0x2c031803f0336 0x217c13740438192 0x26c2cc85530016 0xfc021859d0b32) (w 0x10e00e8360807f 0x14e060808d0681 0x30420683e10495 0x7408e80030a0a)) (q (w 0x3041a3824a80c7 0x18e274806280db 0xc00e805309f9 0xfc03186330752) (w 0x291a031c6250ab6 0x1d02037c0cd0176 0x18e3ad84eb00c6 0x2e4128866902c5))) (q (q (w 0x484093858705c2 0x1d600e8423014a 0x1f62b1885f0be1 0xd4a03fc1d10061) (w 0x49c05c816308a2 0x20e21180990846 0x1b6001801d00d9 0xd2043c0030e09)) (q (w 0x1582045c003045e 0x21c04585711382 0x1c001800b00da 0xc005807d003a) (w 0xfc031801d000e 0x7400380030bc6 0x155a031c00b00c6 0x4bc17783c10992)))) (q (q (q (w 0x8c01f806f054e 0x3ba031c4e900c6 0x18c036c0e7018e 0x31a031c4eb007e) (w 0x3bc031803f01ce 0x1ec02f403f807e 0x16742ad85e70c4a 0x1c141c78399056e)) (q (w 0xfc119800b000e 0x19942b1405f803a 0x3f411280a30312 0x764019801d0762) (w 0x894123838f0732 0xe6400e83b101fa 0x217c2cc4063871e 0xcc2e980630aa6))) (q (q (w 0xfc00581d9000e 0x108c20f4063803a 0x14dc4de86ee80df 0x17ec2f880b50806) (w 0x154a03ec5210aae 0x18c3a0807d0c96 0x13a4275800b007e 0xc3c16486a080c7)) (q (w 0xb0c15c847d05ba 0xac00e835f1032 0x284a03ec063007e 0x139c06a408780c6) (w 0x1514045c2df0586 0x131c0c481910066 0x23600e85670016 0x3b429b80330115)))))) (q (q (q (q (q (w 0x23e00e800b0322 0x2c019808b0fb1 0x234047408b803a 0x17cc0458028811b) (w 0x2342b3807b0b6a 0x7400381d1007e 0x21c40058063010e 0x22e42f800a80f7)) (q (w 0x7402c804b0be1 0x4b404585f308de 0x1ec18e818d0ace 0x74043802b000e) (w 0x13a403e8063099a 0x58a031c75b0097 0x16a428780ad02f6 0x24203dc2bb092e))) (q (q (w 0x59c147407d803a 0x17e01f804b00be 0x153419f83bd0625 0xc4a043c4bd0ade) (w 0x21c29b833f02ce 0x173c031819100be 0xfc02587150016 0xd6c02e83c880bf)) (q (w 0x17c03c87eb0e4e 0x1c541bb838f00fa 0x1d5401f801d0096 0x741f5405d8096) (w 0x12c02e871680bf 0xc42582268097 0x76c290404b8096 0x1b401f804b01de)))) (q (q (q (w 0x217c236403f8096 0x13a40778a110ace 0x1c5c01f804b0016 0x158201fc0c9007e) (w 0x10400e89c10022 0x19409140118016 0x7400586290046 0x176276803e8097)) (q (w 0x242c2b880110ac5 0xfc00e84f1000e 0x2c02080690016 0x1cf2008c05d0e7a) (w 0x4602e80110042 0x18042fd804b01e9 0x13c400885eb0aae 0x4602e8755007e))) (q (q (w 0x16a417482cb0625 0x13c421182bb11f6 0x25a2010c01d09da 0x1d744d1807d100a) (w 0x13cc2768439020a 0x13b43aa803f0022 0x17438b4011807e 0x17406340118022)) (q (w 0x44077801101ce 0x7407d40118192 0x114484847a807f 0x27b446940458016) (w 0x45c005404b8c3e 0x74105801080bb 0x17ec133810c80c7 0x2a43ff85f30bce))))) (q (q (q (q (w 0x2c00e895700ea 0xaa03ec0630046 0x13d403e806380c6 0x2fc009802880fb) (w 0x18040e883490aee 0x16d42f985e70bf6 0x17c005802301e6 0xf840bf401380fa)) (q (w 0x15cc0ca817d0672 0x16942d685b30692 0x2c3e780130b3a 0x942009c07d05c6) (w 0x16c00c835d013e 0x1c7418b83210a6e 0x72c2f885ff0bd6 0x10c01c88ad0046))) (q (q (w 0x13a4008801d0846 0x4c27487170026 0x11a406184a08033 0x1224191835d06f2) (w 0xb8c3e78337067a 0x4e00e80130032 0x2c28283cd0529 0x9c01a801d000e)) (q (w 0xdac005801d000e 0xe6c05b80008033 0x201407480b3064a 0x18d43118085105e) (w 0x189c2f386250c5e 0x10c00f40018b6e 0x5c23840278026 0x440768033006e)))) (q (q (q (w 0x1c12014c00b0056 0x11b400580290446 0xcc00b87d88053 0x5e005801101da) (w 0xa400b80790a49 0xac1dd80191426 0x21c401380130022 0x660428044802f)) (q (w 0x9e00b80430e29 0x1c5a007c1d1001d 0x13a400bc017004e 0x1cf44eb827c804f) (w 0x74013800b0e2a 0xa41c4807a8053 0x4c00e842300ae 0x21c40138717002e))) (q (q (w 0x17200bc4eb0027 0x62007c00b001e 0x13bc0378059002e 0x4c00e80430046) (w 0x4400e819e8033 0x24542f38069004f 0x216a014c00b0026 0x1364145803586ba)) (q (w 0x4c00e84d10052 0x164277800e8053 0xd414588a2801f 0xa40138023001e) (w 0x5c009801d0032 0x3c1498716801f 0x21c4009801d002e 0x12c317400f8192))))))) (q (q (q (w 0x4c0ee87408027 0x92a009c4e90022 0x5e05f801d0716 0x284c31280130e82) (w 0x661fe800a8027 0x195c09b89b31261 0x7741af80070032 0x9e2908011003a)) (q (w 0x139401181dd0c9d 0x9c34781d1025e 0x9e27480110016 0x18c01380170a41) (w 0x1f62009c00f0026 0x74005803300aa 0x17ac07680278022 0x2c01685771212))) (q (q (w 0x257c013806a8053 0x15dc01483850dde 0x17ec0e88601005a 0x8c00585f90be6) (w 0x179c274801d00ca 0x4c2f880650056 0x42009c00f003a 0x4c00f80278386)) (q (w 0x3b4019881c8053 0x8840178011027a 0xa542c580e506da 0x63427284c7005a) (w 0x74418e81d70ba2 0x740088007052e 0x7c2128a130016 0x7e00780130052)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,594278926746526106284233850911),(1,1761313),(2,127007485272150),(3,131955824672880),(4,1053969321029132433),(5,46),(6,15705055338),(7,15772156062),(8,152),(9,75263897398749570118451231),(10,986406529786912882),(11,1121523315506864285),(12,66196436765371994835517471),(13,15436791932),(14,115),(15,616566683378302377665690337311),(16,129208120107201),(17,1753174),(18,5030609577711506148021999463825439),(19,16711999703),(21,1884374),(22,4612194984015662948381),(24,542265796177583162941082173454),(30,113812406788249),(31,129208119722143),(36,1277980),(38,704545),(39,2535598340524442599377114258694176),(40,14430101663),(41,120410952949874),(48,2031649),(51,8389435484),(54,2031775),(56,43525941701105167991488544),(57,614090803299848741502663270432),(58,9187559541826045829274),(59,1040449725315358862),(63,66194555197458882127724558),(64,120409476645021),(65,9187537021628013199474),(75,8486511185785705512993),(78,69823399115010378799210528),(83,571994494771501847447356047391),(93,10671595675),(95,14698127515),(96,14698143899),(99,16643448862),(100,33),(103,1040449725315358735),(104,614090803299299220424373952544),(105,8080367521303252688919),(107,136354139619382),(109,9150593952644214472736),(111,4462667441652123926058495919726737),(112,12953559197),(126,8523382168583600185458),(129,120409476710557),(135,8892339567498453499936),(138,65892286849084671748472862),(141,1008911880117420065),(151,15033172055),(162,8855446040868127424544),(175,1117015867252506713),(178,10738720925),(184,118208171581593),(186,36574175444396339576037408),(192,128654404575279),(208,8855495628300637257842),(214,8264852999530279600158),(215,594280740356679538845523042351),(223,8523418197380954710175),(235,15436873824),(238,1121523315238363289),(247,4464621008333423632416),(263,2535598340524258100406781188079688),(272,292764215570333719),(307,927828388281180175),(309,1040451924875460722),(312,968391028141899890),(319,119311441690777),(320,9150512864212093173792),(324,85214298890254),(339,16107044951),(340,463918595744325646),(344,1974502),(384,594280739692317511422292131887),(390,8892371096552592826482),(417,132505379938449),(420,4612194960922563051549),(431,120410953375858),(452,127008761372879),(455,127008090284239),(486,34155069282441135797829663),(495,113810125037601),(500,65892213201728762660192288),(512,87971601793039),(529,129208120270962),(597,3948040130970779901969),(617,309521583406471128460841713695),(622,15705227370),(626,23878683261842879380979743),(638,8043645160598039691296),(642,72543592885140970711547936),(656,1753143),(662,67707889390489880622719008),(710,1080987069696835665),(822,9150666047630171045977),(843,72544220132991775053922418),(873,127008090284185),(906,2031830),(907,2031846),(909,10671562897),(925,8043428996612623147089),(926,16644685902),(928,14362869824),(929,14362591262),(932,1753212),(938,16644292638),(941,16644571200),(942,16644833376),(951,8855446076609705607312),(954,123159933321309),(1042,1121523315976560841),(1047,563003285842821152),(1057,119303521927200),(1081,1753281),(1102,7969961796231957798986),(1111,127008023134361),(1124,563003285104230429),(1136,119303521828896),(1154,127007553347743),(1156,355810211233259542),(1161,14631485530),(1188,3948040130970779901981),(1199,1080977166776803382),(1204,16644784218),(1217,126454440845342),(1233,2031740),(1237,16644964464),(1242,8043708236831480209423),(1278,16644915306),(1289,15436611648),(1296,8265069192107898028065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x7a014c22101d9 0x13c300401f89d2 0x17cc266801d0bf6 0x17c42fc84e90bde) (w 0x4e0078013003e 0x77400b81150b3d 0x16cc01687430ae6 0x16942ce80110b5a)) (q (w 0x13a400780130b56 0x4e00985991306 0x74439e80cf0051 0x5e38a89ab079a) (w 0x7e008804700ed 0x7bc05380190cb9 0x74003835f01a2 0x6638a875b0016))) (q (q (w 0x1414000800509f9 0x4400c80170c4a 0x7c38a40018016 0x5d44af832b0a6e) (w 0x179c2f885ff0bf6 0x6009800b0002 0x104484828901a5 0x74009800b0e7a)) (q (w 0xe3c07e827e800b 0x1c54008801d000a 0x4c00e80d70026 0xd0c06f827e800b) (w 0x242403c8271113a 0x7342c9854d0152 0xb5c4a484ab01d6 0x74005804109ca)))) (q (q (q (w 0x5e1f384bd0022 0x1cf400cc843071d 0x25a44d183e7002e 0xc343ad875d13fa) (w 0x14000801d0026 0x5e0098715001e 0x38c017827f0da5 0x3ac29b80a9027a)) (q (w 0x2c13385eb0956 0x74186809d0022 0x9b42bb810f0bde 0x17bc1f384d304c2) (w 0x17c42fc85ff0c02 0x400280170bce 0x4c38b8013001e 0x606480130eaa))) (q (q (w 0xed4369400589d6 0x4007c7150022 0x1438b4001800a 0x30403a40018002) (w 0xec03f400589d2 0x74044826a8027 0x1dbc0d040178022 0x20c0988825120a)) (q (w 0x742118005007e 0xc2002c0010022 0x74406080f90066 0xb42bb401f8016) (w 0x4a426484dd0e92 0x8c008812f003e 0x5c0118741054e 0x42002c001000a))))) (q (q (q (q (w 0x1c448940178e36 0x4bc00b84c90e92 0x400280270046 0x7e0948164800b) (w 0x142fd80070a41 0x6fc1c44005803a 0xa6002875a804f 0x1d742ff895f02e9)) (q (w 0x1c1388027018e 0x4400e800b0112 0x1c54002800101ce 0x1b2002c0050052) (w 0x16000800509d2 0x3fc0b2871b0235 0x160008011000a 0x284a00bc0170001))) (q (q (w 0x10340eb4027800a 0x440b880530eea 0xa6002801d0002 0x7c2bf80130a61) (w 0x4e00583490022 0x19ec4da82a90c99 0x6c0d7882f0026 0x2c00080290046)) (q (w 0x1400b858d004e 0x1c18080228027 0x5c00e858d0026 0x2009c00b000a) (w 0x14015801300a2 0xaa405d84008027 0x25c08d8a210b1a 0x3fc02683df002e)))) (q (q (q (w 0x1400080110026 0x13ac000c0050562 0x3a009c717000b 0x60098001000a) (w 0xd7c457400589da 0x1c52007c011003a 0x3e0078013800a 0x3c00bc0050e2d)) (q (w 0x6e2788000801f 0x1c36983990501 0x14039801d0022 0x1c5c002875d001e) (w 0x1400d8061000a 0x4400e8014801f 0x9200dc00f002b 0x3c06d81ad1192))) (q (q (w 0x6c009401f8046 0x11bc033820e8027 0x57c1cf839d064a 0x3400f840b0cda) (w 0x3c02480210046 0x22006c01d0002 0x4c00780010042 0xfa43ae4009802e)) (q (w 0x24003838f0732 0x3c00e8013000a 0x8c006852c8037 0x1400987750036) (w 0x512002c0050e2e 0x69c07183e10992 0x384004800b0302 0x8c05f8081027e)))))) (q (q (w 0x14008800f002a 0xb8c34b400b8002 0x7408180bf0016 0x160008005001e) (w 0x1c1c7873b11c1 0x1e38a800f003a 0x1c540038019001d 0x427680090eba)) (q (w 0x21ca002c017000a 0x13c400080050006 0x44007803d0002 0x84f30002) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h67 h69 h91 h95 h126 h128 h184
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1268,(R Z2378 u126 126),(R (R Z4049 u91 91) u126 126)⟩,⟨Z524,(R (R (R Z1628 u31 31) u64 64) u160 160),(R Z2805 u126 126),Z4130⟩,⟨Z778,Z1958,Z3488,Z778⟩,⟨(R u82 Z1009 82),Z2174,Z3950,(R u82 Z1009 82)⟩⟩,⟨⟨Z184,(R u59 Z1350 59),Z2512,Z4068⟩,⟨Z613,(R u98 Z1740 98),(R (R Z2961 u123 123) u125 125),Z4147⟩,⟨Z794,Z2020,Z3756,Z794⟩,⟨(R u18 Z1081 18),Z2230,Z3970,(R u18 Z1081 18)⟩⟩,⟨⟨Z320,Z1437,(R (R Z2642 u119 119) u123 123),Z4093⟩,⟨Z660,(R u98 Z1826 98),(R u63 (R u59 Z3030 59) 63),Z4165⟩,⟨Z817,Z2052,Z3908,Z817⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2267,Z4005,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z400,Z1500,Z2736,Z4114⟩,⟨Z720,Z1886,(R (R (R Z3198 u61 61) u64 64) u190 190),Z720⟩,⟨(R u82 Z914 82),(R (R Z2112 u73 73) u97 97),Z3930,(R u82 Z914 82)⟩,⟨Z1214,Z2329,Z4032,Z1214⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u18 Z1290 18),(R (R (R Z2456 u47 47) u64 64) u176 176),Z4054⟩,⟨Z545,(R (R Z1632 u64 64) u160 160),(R u128 Z2899 128),Z4134⟩,⟨Z782,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3517,Z782⟩,⟨Z1027,Z2198,Z3954,Z1027⟩⟩,⟨⟨(R u1 Z211 1),Z1394,(R (R Z2539 u81 81) u97 97),Z4072⟩,⟨Z618,Z1763,Z2977,(R Z4152 u126 126)⟩,⟨Z804,Z2028,Z3854,Z804⟩,⟨(R u82 Z1109 82),Z2242,Z3975,(R u82 Z1109 82)⟩⟩,⟨⟨Z334,Z1447,Z2678,(R Z4101 u126 126)⟩,⟨(R (R Z670 u69 69) u73 73),(R u98 Z1836 98),(R u63 (R u59 Z3037 59) 63),(R (R Z670 u69 69) u73 73)⟩,⟨Z828,Z2058,Z3914,Z828⟩,⟨(R (R Z1180 u95 95) u119 119),Z2275,(R Z4017 u91 91),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z404,Z1513,(R (R Z2750 u119 119) u125 125),Z4118⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R (R Z1903 u69 69) u97 97),(R u128 (R u127 Z3295 127) 128),(R (R (R Z747 u31 31) u47 47) u143 143)⟩,⟨(R Z941 u3 3),(R u34 Z2128 34),Z3935,(R Z941 u3 3)⟩,⟨Z1222,Z2333,(R Z4036 u91 91),Z1222⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u82 Z1316 82),(R (R Z2461 u64 64) u176 176),Z4059⟩,⟨Z593,(R u34 (R u1 Z1668 1) 34),(R u128 Z2905 128),Z4138⟩,⟨Z786,(R (R Z2008 u111 111) u119 119),Z3613,Z786⟩,⟨Z1048,(R (R Z2217 u111 111) u123 123),Z3958,Z1048⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1401,(R u98 (R u82 Z2577 82) 98),Z4076⟩,⟨Z630,Z1780,Z2995,Z4156⟩,⟨Z808,Z2040,Z3896,Z808⟩,⟨(R u82 Z1120 82),Z2254,Z3979,(R u82 Z1120 82)⟩⟩,⟨⟨(R u67 Z344 67),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2682,Z4106⟩,⟨Z704,Z1850,(R u59 Z3081 59),Z704⟩,⟨(R u18 (R u1 Z838 1) 18),Z2064,Z3918,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1191,(R (R (R Z2300 u47 47) u61 61) u173 173),Z4023,Z1191⟩⟩,⟨⟨Z497,Z1528,Z2762,Z4122⟩,⟨Z752,(R u98 Z1937 98),(R u128 (R u127 Z3299 127) 128),Z752⟩,⟨(R u67 Z962 67),(R u98 Z2151 98),(R Z3939 u126 126),(R u67 Z962 67)⟩,⟨Z1230,Z2356,(R Z4041 u91 91),Z1230⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u82 Z1328 82),(R u128 Z2480 128),Z4063⟩,⟨Z606,(R u98 Z1735 98),Z2946,Z4142⟩,⟨Z790,Z2013,Z3641,Z790⟩,⟨(R (R Z1070 u69 69) u81 81),Z2223,(R Z3964 u91 91),(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z309,Z1412,Z2594,Z4081⟩,⟨Z634,(R u67 Z1790 67),(R u63 (R u59 Z3023 59) 63),(R Z4161 u126 126)⟩,⟨Z812,Z2044,Z3902,Z812⟩,⟨Z1135,Z2258,Z3993,Z1135⟩⟩,⟨⟨Z395,(R (R Z1495 u95 95) u125 125),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4110⟩,⟨Z715,Z1867,Z3111,Z715⟩,⟨(R u82 Z907 82),Z2091,Z3924,(R u82 Z907 82)⟩,⟨Z1200,(R (R Z2323 u111 111) u125 125),Z4028,Z1200⟩⟩,⟨⟨Z512,Z1538,Z2783,Z4126⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1944 98),Z3318,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z997 82),(R u98 Z2160 98),Z3945,(R u82 Z997 82)⟩,⟨Z1247,Z2364,(R Z4045 u91 91),Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R (R Z1282 u73 73) u81 81) u91 91),(R Z2379 u126 126),Z4050⟩,⟨Z525,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2859,Z4131⟩,⟨Z779,Z1962,Z3495,Z779⟩,⟨(R u82 Z1011 82),(R u59 Z2178 59),Z3951,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u59 Z1351 59),Z2525,Z4069⟩,⟨Z614,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2964 u123 123) u125 125),Z4148⟩,⟨Z795,Z2021,Z3774,Z795⟩,⟨(R u82 Z1103 82),Z2233,Z3971,(R u82 Z1103 82)⟩⟩,⟨⟨(R u67 Z331 67),Z1439,(R Z2644 u123 123),Z4095⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 Z1827 98),(R u63 (R u59 Z3031 59) 63),(R Z4166 u126 126)⟩,⟨Z818,Z2053,Z3909,Z818⟩,⟨(R (R Z1177 u95 95) u119 119),Z2268,Z4009,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z401,Z1503,Z2745,Z4115⟩,⟨Z721,Z1892,(R (R (R Z3199 u61 61) u64 64) u190 190),Z721⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2114 u73 73) u97 97),Z3931,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1215,Z2330,(R Z4033 u126 126),Z1215⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u18 Z1299 18),(R (R (R Z2458 u47 47) u64 64) u176 176),Z4055⟩,⟨(R u67 Z547 67),(R u128 Z1652 128),(R u128 Z2900 128),Z4135⟩,⟨Z783,Z1985,Z3525,Z783⟩,⟨Z1038,Z2200,Z3955,Z1038⟩⟩,⟨⟨(R u1 Z213 1),Z1395,(R u34 (R u18 Z2551 18) 34),Z4073⟩,⟨Z621,Z1777,Z2978,Z4153⟩,⟨Z805,Z2031,Z3857,Z805⟩,⟨(R u82 Z1113 82),Z2250,Z3976,(R u82 Z1113 82)⟩⟩,⟨⟨Z335,Z1455,Z2679,Z4103⟩,⟨Z701,(R u98 Z1837 98),(R u59 Z3042 59),Z701⟩,⟨Z829,Z2061,Z3915,Z829⟩,⟨(R (R Z1181 u95 95) u119 119),Z2276,Z4019,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z405,Z1515,(R (R Z2752 u119 119) u125 125),Z4119⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R (R Z1904 u69 69) u97 97),(R u128 (R u127 Z3296 127) 128),(R (R (R Z748 u31 31) u47 47) u143 143)⟩,⟨(R u67 Z949 67),(R u34 Z2131 34),Z3936,(R u67 Z949 67)⟩,⟨Z1224,Z2339,(R Z4038 u91 91),Z1224⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u82 Z1319 82),(R u128 Z2473 128),Z4060⟩,⟨Z594,(R u34 (R u1 Z1669 1) 34),Z2912,Z4139⟩,⟨Z787,(R (R Z2009 u111 111) u119 119),Z3632,Z787⟩,⟨Z1051,(R (R Z2219 u111 111) u123 123),Z3959,Z1051⟩⟩,⟨⟨Z300,Z1404,(R u98 (R u82 Z2583 82) 98),Z4077⟩,⟨Z631,(R u67 Z1781 67),Z3001,(R Z4157 u126 126)⟩,⟨Z809,Z2041,Z3897,Z809⟩,⟨(R u82 Z1121 82),Z2255,(R Z3980 u126 126),(R u82 Z1121 82)⟩⟩,⟨⟨(R u67 Z345 67),Z1478,Z2694,Z4107⟩,⟨Z705,Z1852,Z3087,Z705⟩,⟨(R u18 (R u1 Z840 1) 18),Z2070,Z3919,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1192,(R (R (R Z2302 u47 47) u61 61) u173 173),Z4024,Z1192⟩⟩,⟨⟨Z498,Z1529,Z2767,(R Z4123 u126 126)⟩,⟨(R Z771 u95 95),(R u98 Z1938 98),(R u128 (R u127 Z3300 127) 128),(R Z771 u95 95)⟩,⟨Z970,(R u98 Z2152 98),Z3940,Z970⟩,⟨Z1234,Z2357,(R Z4042 u91 91),Z1234⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),(R u82 Z1331 82),(R Z2483 u111 111),(R Z4064 u126 126)⟩,⟨Z607,(R u98 Z1736 98),Z2958,Z4144⟩,⟨Z791,Z2016,Z3668,Z791⟩,⟨(R (R Z1072 u69 69) u81 81),Z2224,Z3965,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z310,Z1413,(R u59 Z2614 59),Z4083⟩,⟨Z647,(R u67 Z1791 67),(R u63 (R u59 Z3024 59) 63),Z4162⟩,⟨Z813,Z2045,Z3903,Z813⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2259,Z3995,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z396,(R (R Z1496 u95 95) u125 125),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4111⟩,⟨Z716,Z1877,(R u128 Z3114 128),Z716⟩,⟨(R u82 Z909 82),Z2093,Z3925,(R u82 Z909 82)⟩,⟨Z1202,(R (R Z2325 u111 111) u125 125),Z4029,Z1202⟩⟩,⟨⟨Z518,Z1540,Z2789,Z4127⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1948 98),Z3325,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1000 82),(R u98 Z2161 98),Z3946,(R u82 Z1000 82)⟩,⟨Z1248,Z2368,(R Z4046 u91 91),Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R (R Z1285 u73 73) u81 81) u91 91),(R Z2380 u126 126),Z4051⟩,⟨Z531,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2875,(R Z4132 u126 126)⟩,⟨Z780,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3496,Z780⟩,⟨Z1021,(R u59 Z2180 59),Z3952,Z1021⟩⟩,⟨⟨(R u1 Z206 1),(R u59 Z1356 59),(R (R Z2537 u81 81) u97 97),Z4070⟩,⟨Z616,Z1746,Z2965,Z4150⟩,⟨Z796,Z2025,Z3848,Z796⟩,⟨(R u82 Z1107 82),Z2235,Z3972,(R u82 Z1107 82)⟩⟩,⟨⟨(R u67 Z332 67),Z1440,(R (R Z2645 u119 119) u123 123),Z4097⟩,⟨(R (R Z666 u69 69) u73 73),(R u98 Z1828 98),(R u63 (R u59 Z3035 59) 63),(R Z4167 u126 126)⟩,⟨Z820,Z2055,Z3912,Z820⟩,⟨(R Z1178 u119 119),Z2269,Z4013,(R Z1178 u119 119)⟩⟩,⟨⟨Z402,Z1504,(R (R Z2747 u119 119) u125 125),Z4116⟩,⟨Z723,(R (R Z1900 u69 69) u97 97),(R (R (R Z3200 u61 61) u64 64) u190 190),Z723⟩,⟨Z917,(R (R Z2115 u73 73) u97 97),Z3933,Z917⟩,⟨Z1216,Z2331,(R Z4034 u91 91),Z1216⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u18 Z1303 18),(R (R (R Z2459 u47 47) u64 64) u176 176),Z4056⟩,⟨(R u67 Z556 67),(R Z1653 u95 95),(R u128 Z2902 128),Z4136⟩,⟨Z784,(R (R Z2005 u111 111) u119 119),Z3553,Z784⟩,⟨Z1039,Z2205,Z3956,Z1039⟩⟩,⟨⟨Z287,Z1399,(R u34 (R u18 Z2560 18) 34),Z4074⟩,⟨Z622,Z1778,Z2989,Z4154⟩,⟨Z806,Z2034,Z3866,Z806⟩,⟨(R u82 Z1114 82),Z2252,Z3977,(R u82 Z1114 82)⟩⟩,⟨⟨Z336,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2680,Z4104⟩,⟨Z702,(R u98 Z1839 98),Z3071,Z702⟩,⟨(R u18 (R u1 Z833 1) 18),Z2062,Z3916,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,(R (R (R Z2297 u47 47) u61 61) u173 173),Z4020,Z1182⟩⟩,⟨⟨(R u1 Z417 1),Z1516,Z2753,Z4120⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u98 Z1932 98),(R u128 (R u127 Z3297 127) 128),(R (R (R Z749 u31 31) u47 47) u143 143)⟩,⟨Z950,(R u98 Z2145 98),Z3937,Z950⟩,⟨Z1225,Z2343,(R Z4039 u91 91),Z1225⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u82 Z1323 82),(R u128 Z2477 128),Z4061⟩,⟨Z601,(R u34 Z1719 34),(R u59 Z2914 59),(R Z4140 u126 126)⟩,⟨Z788,(R (R Z2010 u111 111) u119 119),Z3635,Z788⟩,⟨Z1058,(R (R Z2221 u111 111) u123 123),(R Z3960 u126 126),Z1058⟩⟩,⟨⟨Z302,Z1407,(R u98 (R u82 Z2586 82) 98),(R Z4078 u126 126)⟩,⟨Z632,(R u67 Z1782 67),(R Z3017 u126 126),Z4158⟩,⟨Z810,Z2042,Z3900,Z810⟩,⟨Z1126,Z2256,(R Z3983 u91 91),Z1126⟩⟩,⟨⟨Z346,Z1479,Z2699,Z4108⟩,⟨Z713,Z1854,(R u128 Z3108 128),Z713⟩,⟨(R u18 (R Z900 u2 2) 18),Z2083,Z3922,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1197,Z2309,Z4025,Z1197⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1532,Z2768,Z4124⟩,⟨(R Z772 u111 111),(R u98 Z1942 98),(R u128 (R Z3316 u126 126) 128),(R Z772 u111 111)⟩,⟨(R u18 Z972 18),(R u98 Z2154 98),Z3943,(R u18 Z972 18)⟩,⟨Z1235,Z2359,(R Z4043 u91 91),Z1235⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),(R u82 Z1332 82),Z2488,Z4065⟩,⟨Z611,(R u98 Z1737 98),(R (R Z2959 u123 123) u125 125),Z4145⟩,⟨Z792,Z2017,Z3691,Z792⟩,⟨(R (R Z1074 u69 69) u81 81),Z2228,Z3966,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z314,Z1432,Z2623,Z4085⟩,⟨Z648,(R u67 Z1792 67),(R u63 (R u59 Z3025 59) 63),Z4163⟩,⟨Z814,Z2046,Z3906,Z814⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2262,Z3997,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z398,(R (R Z1497 u95 95) u125 125),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4112⟩,⟨Z718,Z1880,(R u128 Z3115 128),Z718⟩,⟨(R u82 Z910 82),Z2096,Z3928,(R u82 Z910 82)⟩,⟨Z1211,(R (R Z2326 u111 111) u125 125),Z4030,Z1211⟩⟩,⟨⟨Z519,(R Z1548 u126 126),(R Z2800 u126 126),Z4128⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1949 98),Z3327,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1007 82),Z2166,Z3947,(R u82 Z1007 82)⟩,⟨Z1259,Z2370,(R Z4047 u91 91),Z1259⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1288,Z2435,Z4053⟩,⟨(R u67 Z543 67),(R (R (R Z1631 u31 31) u64 64) u160 160),(R u128 Z2896 128),Z4133⟩,⟨Z781,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3498,Z781⟩,⟨Z1023,(R u59 Z2186 59),Z3953,Z1023⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1362 u31 31) u155 155),(R (R Z2538 u81 81) u97 97),Z4071⟩,⟨Z617,Z1752,Z2966,(R Z4151 u126 126)⟩,⟨Z797,Z2026,Z3849,Z797⟩,⟨(R u82 Z1108 82),Z2240,Z3974,(R u82 Z1108 82)⟩⟩,⟨⟨(R u67 Z333 67),(R Z1442 u91 91),(R (R Z2646 u119 119) u123 123),Z4099⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z1829 98),(R u63 (R u59 Z3036 59) 63),(R (R Z669 u69 69) u73 73)⟩,⟨Z821,Z2056,Z3913,Z821⟩,⟨(R (R Z1179 u95 95) u119 119),Z2270,(R Z4015 u126 126),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z403,Z1510,(R (R Z2748 u119 119) u125 125),Z4117⟩,⟨Z724,(R (R Z1901 u69 69) u97 97),(R (R (R Z3201 u61 61) u64 64) u190 190),Z724⟩,⟨Z935,(R (R Z2116 u73 73) u97 97),Z3934,Z935⟩,⟨Z1218,Z2332,(R Z4035 u91 91),Z1218⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u18 Z1306 18),(R (R (R Z2460 u47 47) u64 64) u176 176),Z4058⟩,⟨(R (R Z561 u73 73) u91 91),(R u34 (R u1 Z1666 1) 34),(R u128 Z2903 128),Z4137⟩,⟨Z785,(R Z2006 u111 111),Z3560,Z785⟩,⟨Z1044,Z2211,Z3957,Z1044⟩⟩,⟨⟨Z288,Z1400,(R u34 (R u18 Z2561 18) 34),Z4075⟩,⟨Z628,(R u67 Z1779 67),Z2994,Z4155⟩,⟨Z807,Z2039,Z3895,Z807⟩,⟨(R u82 Z1115 82),Z2253,Z3978,(R u82 Z1115 82)⟩⟩,⟨⟨(R u67 Z343 67),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2681,Z4105⟩,⟨Z703,(R u98 Z1841 98),(R u59 Z3075 59),Z703⟩,⟨(R u18 (R u1 Z836 1) 18),Z2063,(R Z3917 u126 126),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1190,(R (R (R Z2299 u47 47) u61 61) u173 173),Z4022,Z1190⟩⟩,⟨⟨(R u1 Z423 1),Z1527,Z2755,Z4121⟩,⟨Z751,(R u98 Z1936 98),(R u128 (R u127 Z3298 127) 128),Z751⟩,⟨(R u67 Z953 67),(R u98 Z2148 98),Z3938,(R u67 Z953 67)⟩,⟨Z1227,Z2345,(R Z4040 u91 91),Z1227⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u82 Z1325 82),(R u128 Z2478 128),Z4062⟩,⟨Z605,(R u34 (R Z1729 u2 2) 34),(R u59 Z2927 59),Z4141⟩,⟨Z789,Z2011,Z3639,Z789⟩,⟨Z1064,(R (R Z2222 u111 111) u123 123),Z3963,Z1064⟩⟩,⟨⟨Z308,Z1411,(R u98 (R u82 Z2587 82) 98),Z4079⟩,⟨Z633,Z1789,(R u63 (R u59 Z3019 59) 63),Z4160⟩,⟨Z811,Z2043,(R Z3901 u91 91),Z811⟩,⟨Z1129,Z2257,Z3987,Z1129⟩⟩,⟨⟨Z389,Z1490,Z2700,Z4109⟩,⟨Z714,Z1866,(R u128 Z3109 128),Z714⟩,⟨(R u82 Z906 82),Z2088,(R Z3923 u91 91),(R u82 Z906 82)⟩,⟨Z1199,Z2320,Z4027,Z1199⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1534,Z2782,Z4125⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1943 98),Z3317,(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z981 18),(R u98 Z2157 98),(R Z3944 u91 91),(R u18 Z981 18)⟩,⟨Z1236,Z2362,(R Z4044 u91 91),Z1236⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z1337,Z2511,Z4067⟩,⟨Z612,(R u98 Z1739 98),(R (R Z2960 u123 123) u125 125),Z4146⟩,⟨Z793,Z2019,Z3706,Z793⟩,⟨Z1076,Z2229,Z3969,Z1076⟩⟩,⟨⟨Z315,Z1436,(R (R Z2641 u119 119) u123 123),Z4091⟩,⟨Z654,Z1799,(R u63 (R u59 Z3029 59) 63),(R Z4164 u126 126)⟩,⟨Z815,Z2047,Z3907,Z815⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2265,Z3999,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z399,(R (R Z1499 u95 95) u125 125),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4113 u126 126)⟩,⟨Z719,Z1881,(R Z3121 u123 123),Z719⟩,⟨(R u82 Z912 82),Z2102,Z3929,(R u82 Z912 82)⟩,⟨Z1212,(R (R Z2328 u111 111) u125 125),Z4031,Z1212⟩⟩,⟨⟨Z522,Z1606,(R Z2801 u126 126),Z4129⟩,⟨Z777,Z1955,Z3328,Z777⟩,⟨(R u82 Z1008 82),Z2170,Z3949,(R u82 Z1008 82)⟩,⟨Z1260,(R Z2376 u126 126),(R Z4048 u91 91),Z1260⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
