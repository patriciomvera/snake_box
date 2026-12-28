import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117657408552976) (lf 90119) (lf 90119)) (lf 1417385) (lf 1745097) (lf 16980484269)) (node (node (lf 95117487743115) (lf 1876131) (lf 95117487743115) (lf 95117487743115)) (lf 15906218155) (lf 15906480269) (lf 1693419988130136120)) (node (node (lf 117108525703317) (lf 136353804124246) (lf 117108525703317) (lf 117108525703317)) (lf 12685058227) (lf 1540278906820018198) (lf 3195173)) (node (lf 85837127663781805736280084) (lf 12685107371) (lf 1859683) (lf 3490135))) (node (node (node (lf 2617368583) (lf 117657945423896) (lf 2617368583) (lf 2617368583)) (lf 127004935774343) (lf 127008023044231) (lf 132506990739632)) (node (node (lf 5301723147) (lf 12214640694) (lf 5301723147) (lf 5301723147)) (lf 3288702993) (lf 132505178579089) (lf 8389566525)) (node (node (lf 84023517438318590189256710) (lf 133057014022256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396146124410372118) (lf 66526426882073) (lf 3457327)) (node (lf 8117414157133615939724) (lf 68723839311925) (lf 1612345298024710182) (lf 3359079))) (node (node (node (lf 84122371432583) (lf 15369207836) (lf 84122371432583) (lf 84122371432583)) (lf 12416524455) (lf 13490512009) (lf 134156727894226)) (node (node (lf 114909770817679) (lf 136351925076026) (lf 114909770817679) (lf 114909770817679)) (lf 864788446778294416) (lf 14295916691) (lf 3195139)) (node (lf 101715094462601) (lf 66524279136297) (lf 977398781112287384) (lf 3522875)) (node (lf 35736342749209) (lf 106115557073053) (lf 136905372803303) (lf 3482023))) (node (node (node (lf 2885902347) (lf 15435874334) (lf 2885902347) (lf 2885902347)) (lf 11611234443) (lf 6241755211) (lf 139104664576181)) (node (node (lf 5570256915) (lf 16241279043) (lf 5570256915) (lf 5570256915)) (lf 133603213598867) (lf 14832804051) (lf 3391763)) (node (lf 32437673615379) (lf 136901614280857) (lf 8389369885) (lf 3211591)) (node (lf 106113677861009) (lf 1441187618913386528) (lf 15906660523) (lf 3244411)))) (node (node (node (node (lf 1204359) (lf 133050571571216) (lf 1204359) (lf 1204359)) (lf 1876141) (lf 1876181) (lf 132507057627309)) (node (node (lf 95118293082253) (lf 16107462768) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 1504246261309030414) (lf 136905574121688)) (node (node (lf 30238247673875) (lf 16107044965) (lf 30238247673875) (lf 30238247673875)) (lf 12416622741) (lf 972895731106496662) (lf 3326245)) (node (lf 86322065875085) (lf 12550824107) (lf 827491) (lf 3318163))) (node (node (node (lf 9597689991) (lf 131951596797976) (lf 9597689991) (lf 9597689991)) (lf 1035920284480454790) (lf 1646665) (lf 1085497268139327664)) (node (node (lf 5301854223) (lf 133053121708086) (lf 5301854223) (lf 5301854223)) (lf 4362477585) (lf 131955422757008) (lf 14020088509751603462204)) (node (node (lf 118207768879239) (lf 138554706460786) (lf 118207768879239) (lf 118207768879239)) (lf 12416639127) (lf 8120901705) (lf 3277107)) (node (lf 18144022454287) (lf 95509714816837451367415836) (lf 127558852591782) (lf 3539303))) (node (node (node (lf 110511187370119) (lf 136349911810076) (lf 110511187370119) (lf 110511187370119)) (lf 11879653513) (lf 15638143177) (lf 133605831098546)) (node (node (lf 7674566190327676371080) (lf 117660629778496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32439284441139) (lf 16309182611) (lf 3326211)) (node (lf 119309428007061) (lf 66524816023593) (lf 14832722075) (lf 3440961)) (node (lf 4362346527) (lf 139100905906333) (lf 136904835915945) (lf 3277173))) (node (node (node (lf 10403029131) (lf 16912449566) (lf 10403029131) (lf 10403029131)) (lf 3288703019) (lf 5436448781) (lf 136905641074869)) (node (node (lf 12013707411) (lf 827470) (lf 12013707411) (lf 12013707411)) (lf 8929061901273685835922) (lf 16443449557) (lf 3162395)) (node (lf 10537361555) (lf 136901614182553) (lf 16980353229) (lf 3342667)) (node (lf 352291) (lf 12953559201) (lf 15839543466) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 10200793112) (lf 1335443) (lf 1335443)) (lf 3691323431) (lf 56630151028807) (lf 62129454063665)) (node (node (lf 918828891648401546) (lf 16644333688) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288653839) (lf 62127843434573) (lf 1121530463204868280)) (node (node (lf 47832447000599) (lf 16643981413) (lf 47832447000599) (lf 47832447000599)) (lf 16443154581) (lf 118211594469526) (lf 3162411)) (node (lf 121506572230797) (lf 1548349) (lf 1876195) (lf 3490145))) (node (node (node (lf 10134610055) (lf 10469228572) (lf 10134610055) (lf 10134610055)) (lf 3825541159) (lf 5973352521) (lf 64329148424243)) (node (node (lf 9597698182) (lf 12482797626) (lf 9597698182) (lf 9597698182)) (lf 62126769446953) (lf 47834460741651) (lf 139104127525053)) (node (lf 819738705199775878) (lf 1515577) (lf 136903762043093) (lf 3408183)) (node (lf 1288047087694594062) (lf 139101174472891) (lf 62129454243881) (lf 3342697))) (node (node (node (lf 110512261243017) (lf 12214255646) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 1663051) (lf 68727597867061)) (node (node (lf 7674638256168252833928) (lf 131954281152576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92487031301390908245950482) (lf 6241820755) (lf 3514795)) (node (lf 7969822190145161576596) (lf 101717107974297) (lf 14765605018) (lf 3547567)) (node (lf 2214830097) (lf 1581243) (lf 132506789159081) (lf 3375481))) (node (node (node (lf 11476787339) (lf 12483584058) (lf 11476787339) (lf 11476787339)) (lf 3288702989) (lf 14832738507) (lf 9150688575524852891828)) (node (node (lf 14161207443) (lf 16241279054) (lf 14161207443) (lf 14161207443)) (lf 7852171315) (lf 9003002018649834406036) (lf 3522845)) (node (lf 12550627475) (lf 4094124083) (lf 139103053652125) (lf 3490127)) (node (lf 1400995) (lf 869298094524989600) (lf 1941613) (lf 83572547584016)))) (node (node (node (node (lf 1543577607) (lf 102264782405656) (lf 1543577607) (lf 1543577607)) (lf 6912663591) (lf 98531217821732469624815622) (lf 1657386792259289136)) (node (node (lf 43432789811215) (lf 105565330604086) (lf 43432789811215) (lf 43432789811215)) (lf 166029477330958) (lf 62127843434513) (lf 207816020082746)) (node (node (lf 30238650327047) (lf 131956831289446) (lf 30238650327047) (lf 30238650327047)) (lf 31339772698647) (lf 5973401673) (lf 3375405)) (node (lf 121508719730837) (lf 68723839311931) (lf 1892455) (lf 3228003))) (node (node (node (lf 13355901063) (lf 105563585773596) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 5973286921) (lf 134706483716307)) (node (node (lf 79724190736521) (lf 15369453626) (lf 79724190736521) (lf 79724190736521)) (lf 106114751733905) (lf 14430150867) (lf 139104060407996)) (node (lf 84628054252200188107210760) (lf 35737953558569) (lf 136903762043033) (lf 3522871)) (node (lf 18144022470681) (lf 139100906021037) (lf 66528037642281) (lf 3285391))) (node (node (node (lf 1812045835) (lf 639006) (lf 1812045835) (lf 1812045835)) (lf 3959775243) (lf 13758980235) (lf 139104933028083)) (node (node (lf 1812127763) (lf 639043) (lf 1812127763) (lf 1812127763)) (lf 133603213615283) (lf 7852499029) (lf 3211535)) (node (lf 1269787) (lf 136901614297257) (lf 8389369941) (lf 3260741)) (node (lf 4362346513) (lf 1581121) (lf 8855486620552901755048) (lf 3506553))) (node (node (node (lf 13624500363) (lf 639011) (lf 13624500363) (lf 13624500363)) (lf 90673421238059478307651596) (lf 15906513101) (lf 66528305946681)) (node (node (lf 7748434236364146507923) (lf 15369683030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074901) (lf 47834326425623) (lf 3473695)) (node (lf 33537051025429) (lf 3959840795) (lf 193520221224992) (lf 3342675)) (node (lf 10773348927599370633250) (lf 811075) (lf 16980517101) (lf 100065222246416))))) (node (node (node (node (node (lf 155659) (lf 15369109520) (lf 155659) (lf 155659)) (lf 1482921) (lf 1876169) (lf 15906480301)) (node (node (lf 95118293049483) (lf 15435874339) (lf 95118293049483) (lf 95118293049483)) (lf 12685025453) (lf 8707854109071898132620) (lf 1693419987324829752)) (node (node (lf 954862087519248530) (lf 138552827412566) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148170901) (lf 119311441748167) (lf 3227941)) (node (lf 85837127663781805736280076) (lf 12685107355) (lf 13060808269526108487714) (lf 3539287))) (node (node (node (lf 4764852231) (lf 10201374744) (lf 4764852231) (lf 4764852231)) (lf 127005875298439) (lf 117661167575174) (lf 1085497268139327664)) (node (node (lf 2080497671) (lf 15369420854) (lf 2080497671) (lf 2080497671)) (lf 7583703085) (lf 132505178546321) (lf 8389501021)) (node (node (lf 100615582834835) (lf 136355548954736) (lf 100615582834835) (lf 100615582834835)) (lf 12416639155) (lf 8120901717) (lf 3506479)) (node (lf 8117414155484147122316) (lf 35738221912093) (lf 128108608643271) (lf 3424615))) (node (node (node (lf 92918464454791) (lf 126454307012636) (lf 92918464454791) (lf 92918464454791)) (lf 11342766217) (lf 14564335817) (lf 134156727894194)) (node (node (lf 97316510998665) (lf 138550948364346) (lf 97316510998665) (lf 97316510998665)) (lf 1080969475564863656) (lf 16309215443) (lf 3227907)) (node (lf 119307817394325) (lf 66524279136281) (lf 1117012018828214424) (lf 3277117)) (node (lf 2214846489) (lf 139101174472877) (lf 132506789404873) (lf 3506545))) (node (node (node (lf 5033385995) (lf 16107044894) (lf 5033385995) (lf 5033385995)) (lf 12550758539) (lf 7315497035) (lf 134706483601589)) (node (node (lf 82814444134824463330082835) (lf 16643981379) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 6863008549520194945170) (lf 16443416787) (lf 3293463)) (node (lf 32437673615371) (lf 106115288604825) (lf 12839492372788570325020) (lf 3342663)) (node (lf 105563922071704) (lf 1441187618644951072) (lf 15906463915) (lf 3277179)))) (node (node (node (node (lf 1335431) (lf 136349106503696) (lf 1335431) (lf 1335431)) (lf 1876149) (lf 125358554317000) (lf 139104127393965)) (node (node (lf 112710479126669) (lf 16241279011) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 1504245711217672206) (lf 136905574121656)) (node (node (lf 30238650343447) (lf 16108003440) (lf 30238650343447) (lf 30238650343447)) (lf 16443187381) (lf 118761685926038) (lf 3162407)) (node (lf 103914386186389) (lf 12550824091) (lf 860261) (lf 3375457))) (node (node (node (lf 10134560903) (lf 133051108442136) (lf 10134560903) (lf 10134560903)) (lf 1035927981061849222) (lf 5973286983) (lf 1990771)) (node (node (lf 81605370651179753903570950) (lf 136351656640566) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 7583834161) (lf 131955422724240) (lf 139104664527069)) (node (node (lf 118209782161559) (lf 138555109113976) (lf 118209782161559) (lf 118209782161559)) (lf 12282388631) (lf 5973286937) (lf 3309875)) (node (lf 17044242358287) (lf 106115557187765) (lf 127008761233574) (lf 3178857))) (node (node (node (lf 92919001391241) (lf 138548935098396) (lf 92919001391241) (lf 92919001391241)) (lf 15637815465) (lf 14564270217) (lf 2007157)) (node (node (lf 7674638247921714299016) (lf 12885729344) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225610018867) (lf 1089988771796639890) (lf 3350935)) (node (lf 119309428007049) (lf 66524816023577) (lf 14161633435) (lf 3473729)) (node (lf 35736342732825) (lf 7084401006900703232156) (lf 128108608430249) (lf 3309941))) (node (node (node (lf 11476770955) (lf 12214255651) (lf 11476770955) (lf 11476770955)) (lf 4094009387) (lf 7315628109) (lf 139104664330421)) (node (node (lf 14161191059) (lf 1876046) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 16443482325) (lf 3244315)) (node (lf 102814874558603) (lf 7084382990303170461848) (lf 14832738461) (lf 3359055)) (node (lf 417827) (lf 12953526449) (lf 15839346858) (lf 3391869)))) (node (node (node (node (lf 89070240874630) (lf 10200834072) (lf 89070240874630) (lf 89070240874630)) (lf 6912548903) (lf 56630687948871) (lf 1657386792527921232)) (node (node (lf 918828892453707914) (lf 16912449571) (lf 918828892453707914) (lf 918828892453707914)) (lf 2886000655) (lf 5436465225) (lf 1024115)) (node (node (lf 30238650327059) (lf 16644874360) (lf 30238650327059) (lf 30238650327059)) (lf 9002857885867424759956) (lf 1777753) (lf 3244331)) (node (lf 103914654638221) (lf 35738222026805) (lf 1908965) (lf 3514795))) (node (node (node (lf 11208351879) (lf 10940022812) (lf 11208351879) (lf 11208351879)) (lf 2751782921) (lf 7047094345) (lf 7718330419)) (node (node (lf 1187857) (lf 12482887738) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 63227757748243) (lf 139104597410012)) (node (lf 963870385950048390) (lf 35737953558581) (lf 119311441764505) (lf 3424567)) (node (lf 1288047087694561294) (lf 103916399665309) (lf 66527500755017) (lf 3244397))) (node (node (node (lf 900812294115631238) (lf 12482723870) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 43435877294091) (lf 66528305913909)) (node (node (lf 1204243) (lf 133053792796736) (lf 1204243) (lf 1204243)) (lf 92487031319405306755432466) (lf 7852433491) (lf 3547567)) (node (lf 7969822186296669536392) (lf 136901614297269) (lf 120960373571738) (lf 3178821)) (node (lf 4362346525) (lf 1581239) (lf 136904835670185) (lf 3424633))) (node (node (node (lf 13624270987) (lf 12885426211) (lf 13624270987) (lf 13624270987)) (lf 7315267629) (lf 15906480331) (lf 9298262528114529304756)) (node (node (lf 12013756563) (lf 16643981390) (lf 12013756563) (lf 12013756563)) (lf 4094107701) (lf 1761367) (lf 3359007)) (node (lf 12550627467) (lf 4094124075) (lf 1135028616360984732) (lf 3539279)) (node (lf 1466531) (lf 581699) (lf 68727060930637) (lf 85771570872336)))) (node (node (node (node (lf 2617319431) (lf 105563317338136) (lf 2617319431) (lf 2617319431)) (lf 6912532487) (lf 127008023060679) (lf 132507057856689)) (node (node (lf 5301739535) (lf 12214362166) (lf 5301739535) (lf 5301739535)) (lf 166029074677774) (lf 7583965261) (lf 2072701)) (node (node (lf 47830836371463) (lf 133056342933606) (lf 47830836371463) (lf 47830836371463)) (lf 1396146674501828646) (lf 8120901719) (lf 3359023)) (node (lf 6936696433977169445004) (lf 33539064438813) (lf 1612345848116297798) (lf 3260771))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 13356032135) (lf 13356032135)) (lf 3825541129) (lf 14027399367) (lf 134706483716275)) (node (node (lf 97316511015053) (lf 126456320278586) (lf 97316511015053) (lf 97316511015053)) (lf 132504104607913) (lf 133605092925651) (lf 1139544861982818492)) (node (lf 84122774184073) (lf 35737953558553) (lf 136903762026649) (lf 3211577)) (node (lf 18144022470673) (lf 139100906021021) (lf 108807456308923179341512744) (lf 3375473))) (node (node (node (lf 1812062219) (lf 14362001438) (lf 1812062219) (lf 1812062219)) (lf 10994520700901422022666) (lf 1663115) (lf 136905641320661)) (node (node (lf 3422740499) (lf 14362001475) (lf 3422740499) (lf 3422740499)) (lf 102816619585683) (lf 6241820693) (lf 3457297)) (node (lf 17044376608787) (lf 136901614297241) (lf 6241820701) (lf 3293509)) (node (lf 88521223381137) (lf 35738222010417) (lf 9150634525732254580904) (lf 3539321))) (node (node (node (lf 7453250302387237781643) (lf 1335374) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686315) (lf 14027432077) (lf 66527500640313)) (node (node (lf 86321931657363) (lf 126458199326806) (lf 86321931657363) (lf 86321931657363)) (lf 7852236853) (lf 1540279456911474758) (lf 3490079)) (node (lf 51129237069837) (lf 3959775259) (lf 193520221159456) (lf 3359063)) (node (lf 1384611) (lf 696397) (lf 16175177933) (lf 102264245534736))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126453501706256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876137) (lf 1745101) (lf 139104396091597)) (node (node (lf 112710479093899) (lf 15436374118) (lf 112710479093899) (lf 112710479093899)) (lf 11879686285) (lf 1504246261309063238) (lf 136905641238745)) (node (node (lf 1237015) (lf 15435874405) (lf 1237015) (lf 1237015)) (lf 16443154611) (lf 118211661586583) (lf 3260709)) (node (lf 88521223397525) (lf 103916399648939) (lf 16309346531) (lf 3277145))) (node (node (node (lf 2617434119) (lf 15369175064) (lf 2617434119) (lf 2617434119)) (lf 819747502366670982) (lf 126457260597382) (lf 132506990543024)) (node (node (lf 43432789794823) (lf 126456051843126) (lf 43432789794823) (lf 43432789794823)) (lf 4362477609) (lf 131955422757064) (lf 8389500989)) (node (node (lf 118207768879251) (lf 138554572243056) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957911) (lf 5973385241) (lf 3522863)) (node (lf 8117414157133615890572) (lf 68723839311917) (lf 127558852821190) (lf 3457383))) (node (node (node (lf 110510650499207) (lf 131951865233436) (lf 110510650499207) (lf 110510650499207)) (lf 15637749927) (lf 15638077641) (lf 134156727763122)) (node (node (lf 114910844559497) (lf 12885450816) (lf 114910844559497) (lf 114910844559497)) (lf 1080961228892078224) (lf 14430134419) (lf 3285391)) (node (lf 101715094446217) (lf 35737953542169) (lf 14832787659) (lf 3350935)) (node (lf 35736342749201) (lf 139101174472861) (lf 132506789404841) (lf 3539313))) (node (node (node (lf 5033517067) (lf 16241279006) (lf 5033517067) (lf 5033517067)) (lf 837764100167843978) (lf 6241787981) (lf 139104933028053)) (node (node (lf 10134659219) (lf 16912449603) (lf 10134659219) (lf 10134659219)) (lf 8929043885775664726162) (lf 14295916693) (lf 3424537)) (node (lf 10404224881745549475850) (lf 136902151184553) (lf 16980353237) (lf 3162443)) (node (lf 105563922071696) (lf 12953559225) (lf 15235375275) (lf 3309947)))) (node (node (node (node (lf 1204363) (lf 138548129792016) (lf 1204363) (lf 1204363)) (lf 1026919682631073954) (lf 1630279) (lf 9298240007367613317292)) (node (node (lf 112711552868493) (lf 16241680498) (lf 112711552868493) (lf 112711552868493)) (lf 15906218125) (lf 1712209) (lf 136905573990584)) (node (node (lf 47830836387863) (lf 16241279077) (lf 47830836387863) (lf 47830836387863)) (lf 12685058197) (lf 972895731106496662) (lf 3211559)) (node (lf 121506572230805) (lf 12550758555) (lf 893029) (lf 3440993))) (node (node (node (lf 11208302727) (lf 136349643374616) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 7047028807) (lf 7852679267)) (node (node (lf 9664848010) (lf 138550679928886) (lf 9664848010) (lf 9664848010)) (lf 7583703057) (lf 1728595) (lf 139104664527037)) (node (lf 118209782145171) (lf 100617327796375) (lf 8120901657) (lf 3326259)) (node (lf 10551681742394114621454) (lf 106115557187757) (lf 1908841) (lf 3211625))) (node (node (node (lf 110511187435657) (lf 286750) (lf 110511187435657) (lf 110511187435657)) (lf 15637881001) (lf 15638012041) (lf 68727597867123)) (node (node (lf 7674638256168252850316) (lf 15369502784) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32439284424723) (lf 1744981) (lf 3449251)) (node (lf 6789122479188201341064) (lf 94298575369917379513745432) (lf 14765670602) (lf 3506497)) (node (lf 2214830105) (lf 9298023808194401697964) (lf 136905372803273) (lf 3342709))) (node (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (lf 7315234859) (lf 6241755149) (lf 9298276040563618513108)) (node (node (lf 10403111059) (lf 15435874382) (lf 10403111059) (lf 10403111059)) (lf 3825639475) (lf 14832803989) (lf 3326235)) (node (lf 10537361547) (lf 9150449853405433594024) (lf 16980353181) (lf 3440975)) (node (lf 811043) (lf 12953460897) (lf 129757540335786) (lf 3416479)))) (node (node (node (node (lf 1105927) (lf 10939990040) (lf 1105927) (lf 1105927)) (lf 56628540153895) (lf 56630151012359) (lf 1657386792527921200)) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (lf 166029477363750) (lf 7583965263) (lf 1024059)) (node (node (lf 47830836371475) (lf 16912449637) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 5973401685) (lf 3309867)) (node (lf 103914386137229) (lf 35738222026797) (lf 1941733) (lf 3539297))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 5436416009) (lf 7718199347)) (node (node (lf 82209907429036952849072140) (lf 117660227125306) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132504104607917) (lf 12470512451469814947906) (lf 139104597409980)) (node (lf 1253401) (lf 31339772813337) (lf 136903762043081) (lf 3473719)) (node (lf 1288046537603203086) (lf 139100906021045) (lf 66527500754985) (lf 3309933))) (node (node (node (lf 1138699) (lf 12885426206) (lf 1138699) (lf 1138699)) (lf 3959791659) (lf 1486229663507824650) (lf 112434528969722038816768052)) (node (node (lf 1812111379) (lf 136352327729216) (lf 1812111379) (lf 1812111379)) (lf 133602945179827) (lf 6241853525) (lf 3293449)) (node (lf 7969822190145161576584) (lf 106115288719513) (lf 14094516378) (lf 3195205)) (node (lf 2214797329) (lf 1532087) (lf 9150666052579048063176) (lf 3449251))) (node (node (node (lf 11476885643) (lf 12886237248) (lf 11476885643) (lf 11476885643)) (lf 4094009357) (lf 13758980237) (lf 9298276040562678857908)) (node (node (lf 14161240211) (lf 16912449614) (lf 14161240211) (lf 14161240211)) (lf 3825639445) (lf 48934106587159) (lf 3408159)) (node (lf 837755303000948874) (lf 4094124059) (lf 5973352481) (lf 3162451)) (node (lf 1859747) (lf 614467) (lf 68727060930605) (lf 9663922192)))) (node (node (node (node (lf 4764803079) (lf 10201096216) (lf 4764803079) (lf 4764803079)) (lf 88859811120682653817520134) (lf 118210990497927) (lf 132507057660081)) (node (node (lf 2080497675) (lf 12214452278) (lf 2080497675) (lf 2080497675)) (lf 1450033) (lf 7583965257) (lf 8389566573)) (node (node (lf 47832447049751) (lf 136354877866086) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501828630) (lf 5973401625) (lf 3408175)) (node (lf 8117288054694580748428) (lf 68723570860061) (lf 1612345848116297766) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 10469621788) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046897705) (lf 14564270279) (lf 134706483585203)) (node (node (lf 114908697059469) (lf 131953878499386) (lf 114908697059469) (lf 114908697059469)) (lf 132503030800529) (lf 118211795902611) (lf 3162371)) (node (lf 101715094462613) (lf 66524816023607) (lf 136903761928345) (lf 3359035)) (node (lf 35736342749213) (lf 106115557138589) (lf 108807751456828358694338600) (lf 3441009))) (node (node (node (lf 2885804043) (lf 827422) (lf 2885804043) (lf 2885804043)) (lf 102815948431499) (lf 1679437) (lf 136905641320629)) (node (node (lf 5570224147) (lf 15435874371) (lf 5570224147) (lf 5570224147)) (lf 133603213631667) (lf 7852433429) (lf 3490065)) (node (lf 17044376608779) (lf 106115288703129) (lf 8389369933) (lf 3342661)) (node (lf 106113677893785) (lf 1441187618913452080) (lf 9150666052578913616040) (lf 3187075))) (node (node (node (lf 1155085) (lf 14362001443) (lf 1155085) (lf 1155085)) (lf 12684992683) (lf 15906611405) (lf 1693419988130267224)) (node (node (lf 117108257235091) (lf 131955757547606) (lf 117108257235091) (lf 117108257235091)) (lf 7852171285) (lf 1540279456911474710) (lf 3522847)) (node (lf 51131384569883) (lf 11584825526706189451290) (lf 193519952724000) (lf 3424599)) (node (lf 1417379) (lf 11953940565911115726914) (lf 16175177901) (lf 105562780467216))))) (node (node (node (node (node (lf 1138823) (lf 131951059927056) (lf 1138823) (lf 1138823)) (lf 1482925) (lf 1876173) (lf 139104396091565)) (node (node (lf 112711552835723) (lf 16107044899) (lf 112711552835723) (lf 112711552835723)) (lf 15906250925) (lf 1504246261309063182) (lf 136905641238713)) (node (node (lf 17044108140563) (lf 15436914790) (lf 17044108140563) (lf 17044108140563)) (lf 12685090997) (lf 118761685926086) (lf 3309861)) (node (lf 103914654638235) (lf 103916399583387) (lf 1089997568963535010) (lf 3244381))) (node (node (node (lf 4764917767) (lf 126454038577176) (lf 4764917767) (lf 4764917767)) (lf 1035927981128999074) (lf 126458200121478) (lf 132506722107568)) (node (node (lf 5301723143) (lf 131953610063926) (lf 5301723143) (lf 5301723143)) (lf 7583703081) (lf 114912656949392) (lf 8389369917)) (node (node (lf 100615582834823) (lf 136355683172466) (lf 100615582834823) (lf 100615582834823)) (lf 12416639143) (lf 66526426865689) (lf 3162419)) (node (lf 18144022454295) (lf 68723839311901) (lf 127558852821158) (lf 3506535))) (node (node (node (lf 92919001325703) (lf 133051376877596) (lf 92919001325703) (lf 92919001325703)) (lf 12416589993) (lf 14027399305) (lf 1099011914909499570)) (node (node (lf 6493974569610265067656) (lf 12885540928) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 133605092909203) (lf 3293443)) (node (lf 119307280490633) (lf 66524816023605) (lf 14832787611) (lf 3375425)) (node (lf 2214846481) (lf 139100905971869) (lf 136904835915977) (lf 3178869))) (node (node (node (lf 9597722763) (lf 16643981342) (lf 9597722763) (lf 9597722763)) (lf 1417261) (lf 7315529805) (lf 139104933028021)) (node (node (lf 10403094675) (lf 14362001486) (lf 10403094675) (lf 10403094675)) (lf 8929061900174174208146) (lf 14832836821) (lf 3522841)) (node (lf 102814874558611) (lf 136902151184537) (lf 14832803997) (lf 3244363)) (node (lf 319523) (lf 12953559217) (lf 15839543498) (lf 3342715)))) (node (node (node (node (lf 1335435) (lf 85772107743256) (lf 1335435) (lf 1335435)) (lf 1368103) (lf 47834058006599) (lf 1974385)) (node (node (lf 112711552966797) (lf 16643981347) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486540) (lf 5436465229) (lf 136904768684216)) (node (node (lf 30238247673863) (lf 16242221170) (lf 30238247673863) (lf 30238247673863)) (lf 16443220149) (lf 118761685827734) (lf 3326247)) (node (lf 103914386186381) (lf 846779546229620890) (lf 958565) (lf 3473761))) (node (node (node (lf 13355786375) (lf 138548666662936) (lf 13355786375) (lf 13355786375)) (lf 3288670247) (lf 4899528713) (lf 7852679219)) (node (node (lf 9664848006) (lf 105565599039546) (lf 9664848006) (lf 9664848006)) (lf 62126769446957) (lf 63227757764691) (lf 139104664395965)) (node (lf 118209782145159) (lf 828762948696850582) (lf 103972048106303450790821912) (lf 3359031)) (node (lf 1288047087694594070) (lf 106115557187741) (lf 66528037642343) (lf 3309929))) (node (node (node (lf 110512261177481) (lf 1335326) (lf 110512261177481) (lf 110512261177481)) (lf 15637749897) (lf 8560262142083443769480) (lf 66528306159701)) (node (node (lf 7674638256168252850312) (lf 126456722931776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225610002451) (lf 5973385299) (lf 3482023)) (node (lf 7969714099905612644488) (lf 94300641405253634983526424) (lf 14765670554) (lf 3522881)) (node (lf 35736342732817) (lf 9298010295745849426076) (lf 136905372803241) (lf 3252619))) (node (node (node (lf 10403045515) (lf 12482723875) (lf 10403045515) (lf 10403045515)) (lf 4094042157) (lf 14027432139) (lf 9298276040563618513076)) (node (node (lf 12013723795) (lf 16107044942) (lf 12013723795) (lf 12013723795)) (lf 4094074931) (lf 16443416725) (lf 3391773)) (node (lf 12550643867) (lf 1531963) (lf 139103053717661) (lf 3457359)) (node (lf 1368227) (lf 106115557171377) (lf 15168258218) (lf 3383707)))) (node (node (node (node (lf 1006706695) (lf 100065759117336) (lf 1006706695) (lf 1006706695)) (lf 3691307015) (lf 98530627489893313900199942) (lf 1657386792527724592)) (node (node (lf 2080514063) (lf 102266795671606) (lf 2080514063) (lf 2080514063)) (lf 166029477363726) (lf 5436465169) (lf 942139)) (node (node (lf 47832446984211) (lf 16913309820) (lf 47832446984211) (lf 47832446984211)) (lf 31339772796951) (lf 66526426882133) (lf 3326251)) (node (lf 121506572181645) (lf 35738222026781) (lf 2007269) (lf 3162467))) (node (node (node (lf 11208417415) (lf 102265050841116) (lf 11208417415) (lf 11208417415)) (lf 3288670217) (lf 7047159881) (lf 63228563054643)) (node (node (lf 82209907429036952849072136) (lf 12483076154) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030833297) (lf 12470512450370236071954) (lf 139104597278908)) (node (lf 84628054252200188107210772) (lf 66524279136309) (lf 119311441666201) (lf 3506487)) (node (lf 1318945) (lf 103916399599773) (lf 66528037642313) (lf 3342701))) (node (node (node (lf 1006739467) (lf 548894) (lf 1006739467) (lf 1006739467)) (lf 3020251147) (lf 1679563) (lf 112434676543674628493180980)) (node (node (lf 3422724115) (lf 138551351017536) (lf 3422724115) (lf 3422724115)) (lf 102816485367955) (lf 5973385237) (lf 3326217)) (node (lf 7969822190145161560200) (lf 101717107875993) (lf 1810525) (lf 3227973)) (node (lf 4362346521) (lf 12886425782) (lf 9150666052579048063144) (lf 3473785))) (node (node (node (lf 13624369291) (lf 1335363) (lf 13624369291) (lf 13624369291)) (lf 7315365933) (lf 14832771277) (lf 2039929)) (node (node (lf 14161436819) (lf 14362124374) (lf 14161436819) (lf 14161436819)) (lf 7852204085) (lf 48934106488855) (lf 3440927)) (node (lf 1286173) (lf 3959840811) (lf 193520221225040) (lf 3293523)) (node (lf 827437) (lf 680003) (lf 13429788191944442740780) (lf 10939924496)))) (node (node (node (node (lf 1543626759) (lf 10201186328) (lf 1543626759) (lf 1543626759)) (lf 127005875314855) (lf 127007083520135) (lf 132506990739664)) (node (node (lf 43432789794827) (lf 117659958689846) (lf 43432789794827) (lf 43432789794827)) (lf 4362477613) (lf 7583965201) (lf 8389566557)) (node (node (lf 47832446984199) (lf 138553901154406) (lf 47832446984199) (lf 47832446984199)) (lf 1396146674501730326) (lf 66526426882121) (lf 3440943)) (node (lf 8117414157133615939732) (lf 35738221977629) (lf 1612345848116068390) (lf 3342691))) (node (node (node (lf 9740205152083657170950) (lf 117658213859356) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879653543) (lf 15638012103) (lf 133605898215603)) (node (node (lf 97316511015049) (lf 133053390143546) (lf 97316511015049) (lf 97316511015049)) (lf 132504104607889) (lf 16309199059) (lf 3187075)) (node (lf 119307280507029) (lf 31339772715033) (lf 1117012018962530504) (lf 3391803)) (node (lf 2214846493) (lf 139101174472885) (lf 108807751488355205353373736) (lf 3457393))) (node (node (node (lf 5033287691) (lf 1875998) (lf 5033287691) (lf 5033287691)) (lf 12550774955) (lf 5436448843) (lf 139104664576213)) (node (node (lf 3422773267) (lf 16107044931) (lf 3422773267) (lf 3422773267)) (lf 133602945163411) (lf 14564368595) (lf 3522833)) (node (lf 32437673631771) (lf 136902151184565) (lf 6241755165) (lf 3162439)) (node (lf 106113677893777) (lf 1441187618913452064) (lf 15906660555) (lf 3219847))) (node (node (node (lf 86321394720907) (lf 14362632278) (lf 86321394720907) (lf 86321394720907)) (lf 11611234445) (lf 14832738445) (lf 1693419988130267192)) (node (node (lf 99516339658901) (lf 133055269191766) (lf 99516339658901) (lf 99516339658901)) (lf 12416622771) (lf 1540279456911376406) (lf 3178789)) (node (lf 51131384569877) (lf 12685107379) (lf 1585317652275527712) (lf 3473751)) (node (lf 1482915) (lf 1679561) (lf 16980484301) (lf 9664315408))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ff2496c58d0bed 0x1212497c2ad0556 0xfe42cd4931892a 0x7b42ce493387e6) (w 0x110c205493583ce 0x24e604b8296926f 0x1d1c49dc7ef0f41 0x1bce3f786f2927b)) (q (w 0x25060d7893f8e8e 0x1e8c4a1c7d50e3d 0x251e3f78746928b 0x2526491852d1051) (w 0x1e9433f86cf0fad 0x1d3e369874e8faf 0x1f5437b494b87c6 0x1b443a6494d8f46))) (q (q (w 0x1f4a4a7c6fb07c6 0x254e3a489518faa 0x255e1f189558cfe 0x25663e987d50f79) (w 0x16924adc4430a85 0x14dc205495d8b0a 0x25863f7871a92bf 0x258e3e987d50f19)) (q (w 0x259e34089658afa 0x19f24b4c1c90af9 0x1bcc3c5496b8b5e 0x1f424b7c1b312db) (w 0x1f4c34049718fde 0x1fbc3c547d38d9a 0x25d649d87d092e7 0x1e9239ec7ef0e79)))) (q (q (q (w 0x251c38d49778d9e 0x251e4b8872e8e37 0x24da4b8c2450bb9 0x1fbc3dd497988de) (w 0x1bf636986fc92f7 0x1c0c4bec7cf0f65 0x25f43ab497f8bee 0x1b722fbc3fd0bee)) (q (w 0x25f63e186dd8f26 0x179a4c0c2190529 0x25843dd49838c72 0x261e15583e2930b) (w 0x262639087c10df1 0x143a4c5c3971089 0x19ec30c498d8252 0x1e2c3dd83e30afa))) (q (q (w 0xb84009498f8e8e 0x1f74393499183e6 0x264e19e831a8e4f 0x265615385b90c29) (w 0x265e21d84430a1d 0x6c24ccc43b0849 0x267614d899b9312 0x6ca4cfc37306ea)) (q (w 0xb8a4d0c1c30216 0xa0435a49a385fe 0x1cf43a349a584fa 0x269e2fc861e8e7b) (w 0x19124d4c5390d1d 0x17e42f349ab8cb2 0xf8449f81b2935b 0x235c1d788c2935f))))) (q (q (q (q (w 0xf141dd88ae9363 0x173434449b19362 0x26d643f80129367 0x1d344dbc7930f21) (w 0xf844ddc57b1373 0x1dbe3e0876e937b 0x1c8c3b8c7930ee1 0x27063668732937f)) (q (w 0x4a4e1c96d0af5 0x1cfa4e2c16902da 0x21c44e2473f8fda 0x225400949c582de) (w 0x21d643a8012938f 0x1d72438c8710025 0x272638483fd0d96 0x141a4afc53312bd))) (q (q (w 0x26e41f049cb8986 0x1c863678720939b 0x1ad24e7c74b0532 0x82c2ca85970796) (w 0x220400949d18412 0x274e3f7872e9103 0x1d1a4eac9530d01 0x276618f89d793a6)) (q (w 0xc7c4edc6d10e6d 0x165c35949dd8df6 0x1f543be49df8b2a 0x13fc4f0c6f70efb) (w 0x1dee3f7877a93c7 0x270437b49e58fa2 0x186436987c493cf 0x1bec4ed832093d3)))) (q (q (q (w 0x27b6076813293d7 0x1c92436c86d0025 0x1df43b649ef8da6 0x227c19e890093e3) (w 0x15a420549f39192 0x227c28d88aa93eb 0x27e63bd878a93ef 0x1bea3f5c7ed0fd5)) (q (w 0x1f7c38049fb8da2 0x1c8a4fec1f90e76 0x1b4637d82990da2 0x1c1416986c50e51) (w 0x23e443f820c8d8b 0x21fe3a983fc8df7 0x27fe2ca85970d69 0x225648b88950419))) (q (q (w 0x1b2e0fc86cb0e11 0xbd61fe82f50eba 0x190a384c6590d19 0x1e2a500c5910b2e) (w 0x13142854a0392c2 0x25fe4bf81f8940b 0x17a2503c6590c85 0x273c1f04a098b0a)) (q (w 0x1fbe3f7876a9417 0x279c0d64a0d8f16 0x247c2e08924835b 0x28463d1859e941f) (w 0x1be2509c6590d11 0x1b345084a158ede 0x23f42e088fa8d9b 0x285e30286249423)))))) (q (q (q (q (q (w 0x1cca50cc9770efd 0x66408147339286 0x6ca4a1c30d09da 0x1f543b64a1b93c6) (w 0x219416e8852943b 0x287e43486930d2a 0xe661cc83971095 0x288645d83971085)) (q (w 0x288e4238397117d 0x6ca512c5af0b3d 0x27f41a74a27929e 0x13b40c68102869f) (w 0x21ec009418d81ce 0x27f62b5819c90f7 0x28a62c885970c81 0x28ae14c89890365))) (q (q (w 0x142a4ccc9990c4d 0x8a2516c533097a 0x914313422983de 0x11142ed4a2f847e) (w 0x210a518c6250c42 0x28ce45d886102be 0x28d62c985970d15 0x28de22184490c4d)) (q (w 0x186451cc6cf0f7d 0x28f603b85ea9477 0x28fe13e828b0bd5 0x29062ca84790c19) (w 0x1552521c2a907c5 0x1852522c451095a 0x1c40634a47930a 0x9345184a4980d6)))) (q (q (q (w 0x293625c85089497 0x293e100820706d9 0x89a528c2470581 0x257c2844a538482) (w 0x295e4b1857e94ab 0xa6a52cc24d089d 0x1f7435e4a5b8e66 0x7e400286ff14bb)) (q (w 0x29862d6867e94bf 0x1a02327c64f0d01 0x112c0294a638a5a 0xa5c38d83e094cb) (w 0x1afc35e800494cf 0x15fe296857e8d7b 0x1afe18f89470d05 0xf7a4a3c4e10ae5))) (q (q (w 0xcf44164a698722 0x7bc1134a6b8676 0x1b4e3698740844f 0x298a3a0c3430d01) (w 0x14b452b8a638686 0x29b610c85a094af 0x161e0fa85910b0d 0x17ba537c6cf0e69)) (q (w 0x17ba538c07500ee 0xf8a038c07100e6 0x16bc3414a73867a 0x29de2fc85e894eb) (w 0x1d2a3b5c97b0ed5 0xf8c367c7bf0d9e 0x192c1c886b68f7f 0x29e62fc86b292f7))))) (q (q (q (q (w 0x27d253dc33d10a9 0x29f62a689f58aca 0x29fe0b884c50aa9 0xc72540c4e90ce1) (w 0x2a161ef8a8393ae 0xd0c08581ad0639 0x2a1e0b8854e835b 0x2a2635c830f0d65)) (q (w 0x132a3d2ca6f0f49 0xae40634a6f89c6 0xe442f886b89517 0x2a3e2e1861e951b) (w 0x1ae24c2c985052d 0x1f743ba4a9189d6 0x166a549c7530eeb 0x1f743b24a958b5a))) (q (q (w 0x2a5e33286b68ecb 0x2a6615582a9100d 0x155254dc34311a9 0x1f543d14a9d8986) (w 0x291e5238298953f 0x14421cec39d1071 0x102a550c0370076 0x92c2ed4aa389ce)) (q (w 0x102a2edc61f0c4a 0xa0c1e54aa589d2 0x2aa63998294954f 0x19ca555c43d0815) (w 0x2ab6344868f0616 0xc7a557c9d30f75 0x1762558c59f0f4a 0x2ace344868d049a)))) (q (q (q (w 0x185a55ac45b0aa9 0x27a43924985930a 0x205640a80128e4b 0x1d4a4f4c9c10639) (w 0x29761fe800514ba 0x2ade16482cd14bd 0x2ae6357830f0ce9 0x2aee04183c10335)) (q (w 0x102a0fdc1fb0025 0x16043214abd888a 0x27264e481f8957f 0x102a560c4e90d65) (w 0x15e2027c205009e 0x127c2be4ac3939a 0x2b1e3c987c2958b 0x1542564c4c30a15))) (q (q (w 0x2632565c56908ae 0x13ac3204acd92be 0x2b4625f854f159f 0x1a32569c51d0af1) (w 0x142a56ac689049a 0x1fe256bc511087a 0x1b140fc4ad9812e 0x2b6e178862f0d8b)) (q (w 0x2b7634b84c31241 0x6bc56fc9e109f9 0x2b8e4b6857895c3 0x2b962aa84710a9d) (w 0x16a2573c10d035d 0x1902574c4450876 0xa2c3594aeb8b0a 0xc744f381b295db))))))) (q (q (q (q (q (q (w 0x2bc61d383de95df 0x18824eac9d507bd 0x17043134af38576 0x13fc4fc857c95eb) (w 0x2be656c81b295ef 0x1a0c14e85ad0c4d 0x15f257dc34b07c6 0x2bfe0d88afd92da)) (q (w 0x6ba580c099092e 0x25943414b0382be 0x278a4b2c5af0a5a 0x2c16573810d0a3a) (w 0x179a583c4b90815 0x2b1c3c84b098bfe 0x2b1e16e86428f23 0x2c2e2be8a0d0909))) (q (q (w 0xc724edc9db0f01 0x1bf45734b0d93ce 0x2bf40d74b0f8f2a 0x2c4e24a86129623) (w 0x4744f1c9e3035d 0x2c5e2e285a6962b 0x8a258cc4930af9 0x1d741fe4b1b847e)) (q (w 0x2c76020814c8ebb 0x8343068221162d 0x1cbe4b9872e962f 0x26423c0c7930f01) (w 0x1094283479384c6 0x1e543a78af0963f 0x1ce63a887389643 0x2c8e28380390a15)))) (q (q (q (w 0x2c9630987910aed 0x1254498876b0c25 0x2c7e5918b1e964f 0x185a594c3590d1d) (w 0x11cc2a64b2b892a 0x4740d74b2d88fa 0x1e5c3ee8752965f 0x16bc2cd475387fa)) (q (w 0x1e343be84fc9663 0x169c120868e9667 0xc8c3214b358b92 0x2ce610f85a6966f) (w 0xb543214b3b8b92 0x1d5c1fe4b3d8cba 0x169c01d84228eaf 0x16aa5a0c5a5167f))) (q (q (w 0x1a224b8c5a512e2 0x12fc2054b438b82 0x2d1e32c86b2968b 0x2d2612984510bd5) (w 0x2d2e32e82d50c89 0x2d3627f89f90aed 0x15323adc75b07f9 0x16043204b4f88ae)) (q (w 0xc1433a4b518c96 0x17aa5a9c6410c92 0x9cc2fb4b5584c6 0x2d664b1867c96af) (w 0x2d6e2438a0d0af5 0x2a4c1fe4b5d8132 0x2d7e29d868c9527 0x13c25b0c11d0639))))) (q (q (q (q (w 0x15943594b638202 0x2c86590857896cb 0x1e823d1ca1d0f45 0x104c49847a192e6) (w 0xe1413e826492e7 0x2d9e22b840a943b 0x13ea5b4c5c10c3d 0xd2c4ea4b6b93ca)) (q (w 0x2dbe206848896db 0xb9a5b8c33b07c5 0x7bc11242e783e6 0x8ae0f7822a844b) (w 0x19c2336c5970cd9 0x165c33946718b2e 0xb960f982e48ce7 0xba2132c1f104c9))) (q (q (w 0x165c33742e983e6 0xb8e0f982e28cdf 0x175a33ac5970ce9 0x164c2ea45d78b26) (w 0x17662c985d88bab 0x18322eec5930bb9 0x7cc4d1460d8b2a 0x294e0f78a529347)) (q (w 0x2ae2540c5971501 0x7cc50e4ab989d6 0x16ee2c585ba943b 0x106232bc58f0cad) (w 0xfd422a441987e6 0x96e0f4825a88ab 0x16fa2dec58b0b79 0x163c32a45bf8b16)))) (q (q (q (w 0xb4e0f582d28cab 0x12da168c1eb05a1 0xfdc25a44b787ee 0x8760f3821c896b) (w 0x160a20bc3f3082d 0x494516458383da 0x2b6e2c78ada945b 0x1258bc00b162d)) (q (w 0x1b2400246c78d8e 0x1b0636080048d93 0x38a002c6c30009 0x1bfc0fc40e38dc2) (w 0x1b8638081f88d87 0x7e237fc70303f1 0x1c1c0fc47018e0a 0x9e638c827883f3))) (q (q (w 0xff2381c75507f9 0x1f8434c43fd8eb2 0x1c1e3f186988e0b 0x1a6238cc7e50d31) (w 0x1fb437746998fce 0x38e3f680e28ddf 0x1b6a372c7d50dc9 0x1d4436f46db8f82)) (q (w 0x1b9e3a886e68dbf 0x1e5a378c7510de1 0x1f743af47518fba 0x1ba63ee86e88eab) (w 0x1c42385c7dd0e15 0x1f7c36047118fba 0x1b863ef86e08d83 0x1e62381c7df0e05)))))) (q (q (q (q (q (w 0x1f3c00247598f9e 0x1bfe3e786fe800b 0x1e6a3abc7cf0ead 0x1ee4380475f8f72) (w 0xff63dc83fc8e03 0x1b8a36ac7890da9 0x1e243bb46e38f12 0x1b1e3c486c68eef)) (q (w 0x1b5a3adc7890eb5 0x1d1437646d78e8a 0x1c3e3a2870e8ddb 0x1cb238bc7450e2d) (w 0x1d14364472d8e8a 0x7be0f780128d93 0x4a0ffc1ff0025 0x7c400941f583ea))) (q (q (w 0x7ce0f9801283e3 0x4a0fec1fd0025 0x213c009474590ee 0x1e5e44280128f13) (w 0x4a3ccc88d0025 0x20cc009479b9112 0x1f0644880128f73 0x832009c7f70025)) (q (w 0x3c106400b8016 0x46008820c801f 0x8362c483f90b05 0x2b6a2c1c5971571) (w 0x1d451e47cf83d6 0x1f760e38b008fab 0x2c5a3efc1c31609 0x28642cd47e18b2a)))) (q (q (q (w 0x1f965b5896a8fc7 0x268a3f3c22305c5 0x2c0f94325864a 0xe5c1ef47ed801e) (w 0x20ce23e86248fef 0x16ce2d985b51391 0x2b3a427c6c70e55 0x138c324487789c2)) (q (w 0x28540d848858c86 0x1b2a446c48b1113 0x88c0f74891874a 0x28f6364879e9433) (w 0xf8c4a9c9530d05 0x187c14e85ad1573 0x22242434acf8c4a 0x2afe1638abe9113))) (q (q (w 0x2b8256dc3b10d71 0x10842884b01821a 0x2c5e49f83de960b 0x1ada5b5c4e30d6d) (w 0xa043064b738776 0x143a5bbc5ef16eb 0x1d6c3d74b79820a 0xf7c4bd868096f7)) (q (w 0x1e0c3bd874f0fa2 0x1b843d685ba92f7 0x25443a38afa96fb 0x272257dc6f70de6) (w 0x15425bfc5f50be6 0x2e0e2288b8182b2 0x15325c2c6650d65 0x18625c3c4ad08a2))))) (q (q (q (q (w 0x1ae25c4c3e30d9e 0xc3c3384b8b861e 0x2e3e01a8510971b 0x2e363598b8d0d71) (w 0x10625c8c1d31585 0x8f42dd4b938046 0x15bc2b8840a972b 0x2e6614186b8972f)) (q (w 0x2b025cdc24f02a9 0x2e765c68ac189ce 0x16925cfc1d707bd 0x2e8e20d8ba18b86) (w 0x2e8a5d2c41b0b49 0x10ec30f4ba78b0a 0x11143104ba9887e 0xc440a94bab8c4a))) (q (q (w 0x2ebe3bb879c975b 0x2e4e2438b930909 0x189a4c6c4211319 0x16145a94bb1857e) (w 0x2ed62c285e69767 0x2ede34182f70cad 0x2ee632f84bb0c81 0x190a5dbcbb70cf9)) (q (w 0x2ef616a8bbb8cc2 0x121402f801f0d91 0x37425b4bbf8912 0x1de25e0c4fb09fe) (w 0x13fc06e84b7177e 0x116c2a840dd89f6 0x1a025e2c16d1787 0x25725cac67d172a)))) (q (q (q (w 0x1e1c2b14bc7881a 0x115c2f345638eae 0x3a5e4c5fb0f0f 0x4a42884bcb877a) (w 0x121402f8454979b 0x11d40644bcf8912 0x2c160978b0497a3 0x184c30c846b16ad)) (q (w 0x10342874b578b5e 0x2f5636587b097a7 0xf7c5ebc9b90af1 0x2f6e13e826497b3) (w 0x2ad25eec12b1591 0x5cc5e14ab582e6 0x2f865df876897bf 0x17ba5f1c451090d))) (q (q (w 0x10fc2d34be580ea 0xe0c35c4be78b56 0x2cce599857897d3 0x2e425f5c5f90d71) (w 0x16b45d84bed872e 0x17e44c18a7897df 0x2fc608285109307 0x10842874bf3881a)) (q (w 0x2fde5d4850697eb 0x269a4e1c9c3035d 0xc725fcc4430892 0x2fe45fb4bfb8c5e) (w 0x116c54e4bf78bf2 0x198416c864297fb 0x300607d80f897ff 0x300e2a880f50995)))))))) (q (q (q (q (q (q (q (w 0x17bc2f3825f0c19 0x301e2288550980b 0x269a604c5c30b0d 0x3940814c0b8b86) (w 0x102a072c15502ae 0x2dd2606c56b0ace 0x2dd62f385ef08fa 0x303e5e7876510fd)) (q (w 0x169c2d2803b0449 0x2cd434783271823 0x17342054c138b4e 0x14d4298840a982b) (w 0x180c03a8264982f 0x2e9260cc5e70bde 0x4bc5fa4ba58b8e 0x156428a85769837))) (q (q (w 0x169421e8b40983b 0x14f429d840a983f 0x308e2758aac9843 0x24da612c5c11686) (w 0x2ab249bc4e708ee 0x1532613c4010b9a 0x28fc35c4c039806 0x17fc2054c298c02)) (q (w 0x992616c6b91857 0x1a3a617c5eb0faa 0x5a42a74c3186ce 0x30d61e286b89867) (w 0x30de33383530d15 0x1ae2584c4571611 0x1ada61cc6010772 0x17a261dc667076a)))) (q (q (q (w 0x43457b4c3d8702 0x17fc5f44c3f8386 0x1b243b44c419596 0x311618786729887) (w 0x1804623c3c90d71 0x312e2e48b289893 0x173c31082470d1d 0x12c0aa4c4d8bf2)) (q (w 0xb02628c369189f 0x80c3394c5384f6 0x12343134c558bb2 0x316659a8c1098af) (w 0x2d1a62dc4c90c91 0xadc3144c5d93ea 0x317e3c8857a8c53 0x2d1a630c10b035d))) (q (q (w 0x2cb460b4c638ad2 0x11dc2054c658986 0x197416c864498cf 0x305c6328c6298d3) (w 0x304e2c28c1298c7 0x11523a9c7530419 0x7c1fd84b11886 0x122406e84fb00be)) (q (w 0x1e2c3f7877b1262 0x310e24a8577169a 0x1a3a632c089018d 0x181c35a4c6b8662) (w 0x2e962c28ba498db 0x834637c7510d85 0x31ce12585d898e3 0x99263ac5fb0815))))) (q (q (q (q (w 0x19945594c778502 0x138c2054c798802 0x27d45c2840a98f7 0x15ec3c88616970b) (w 0x31fe606855098fb 0x17e45fc8ac10a7d 0x320e07e80f89903 0x1b2a4b1c9630af1)) (q (w 0x6ca642c2af0562 0x12344d34c87823a 0x322e01982249913 0x32362d6829d0c29) (w 0x142a647c4711545 0x1902648c4c7025a 0x5c42aa4c938cb6 0x17046094c958992))) (q (q (w 0x325e25f86409827 0x326636180df0d79 0x17e45fc8ac10815 0x326e12386269583) (w 0x32761ff84050a7d 0x2bca64fc30105c5 0x1d6c3e54ca18b8a 0x32963c8857c9947)) (q (w 0x13246194ca78c26 0x169422489709867 0x2d665ac857c9953 0x32ae20286051719) (w 0x1724656c3690d1d 0x32c617d867e995f 0x2b14659c7910c31 0x16bc30c4cb5893e)))) (q (q (q (w 0x32e61de819a996f 0x1a2265dc6670d19 0x2bba65ec6b3126e 0x198435b4cbf8216) (w 0x330e33086b49983 0x102c662c47d0c3d 0x33261b2868e998f 0x181435986850c3d)) (q (w 0x33362c286429997 0x333e224824b0bb9 0x7ba668c4750121 0xbd2669c03701e2) (w 0x8d4138846909ae 0x21420c0c1830302 0x158459042718392 0xe9c2b08ac285eb))) (q (q (w 0x135e1a588aa88d3 0x2dfa590c5850bdd 0x225a66ac5b70b72 0xd2c5ec4cd78d2a) (w 0x1c6c14b4cd98a5a 0x5840b186c899b7 0xd1c1d083de99bb 0xa7c15286c299bf)) (q (w 0x2a5e2b78a9699c3 0x7e250bc4a1142d 0x21b2671c29f054a 0x33964518011001e) (w 0x3392673c3490d95 0x137c3204ce58016 0x33ae2c28ce989d2 0x25a2676c3010d6d)))))) (q (q (q (q (q (w 0x3d42a64cef93f2 0x43450d4cf18aa2 0x33ce2ab85789437 0x2eda67aca0d090d) (w 0x228c6724ca39946 0x33de0e1885099cb 0x33e61dd8167033d 0x2ae615585af1571)) (q (w 0x25d634189750b3d 0x33ee14182870d71 0x1a7467ec95112d5 0x16bc2bb8b250f1a) (w 0x2c9624a889c8d3b 0x2dde5da858516ed 0x307c67fc4490815 0x316a680c58519d6))) (q (q (w 0x190a681c86d1322 0x1892682c2d90cba 0xd8c6724d078506 0x1a5432b4d0986ba) (w 0xbc439587cb05a6 0x121423186128f97 0x1eec3d387710922 0x74441844639276)) (q (w 0x34364fa854e9a17 0x1a22687c6b1071d 0x31545594c239846 0xc141724aad955a) (w 0x141c669850e98ab 0x1c9639282989a23 0x153a689c46f094d 0xf8a68ac40b09ce)))) (q (q (q (w 0x3bc0f949d993b2 0x15442708c669a2f 0xc141714c678aaa 0x346e32486411a33) (w 0x142c212c43d0849 0x347e2628d1d8a22 0x1922690c4c30c91 0x348e2618641060a)) (q (w 0x1922692c26b14bd 0x349e2618d2305c6 0x276268acae51a29 0x91411249d98676) (w 0xf82694c5a50b56 0x179a0e7c397039e 0x20f263bc5ef18ee 0x2b5c68a4d2b8ada))) (q (q (w 0x106c2054d2d8a16 0x34c615687fa9a5f 0x1b0a699ca351225 0xaac5b84d358e22) (w 0x1c6e38d829496e3 0x34de224843f0a1d 0x34e63a389d30635 0x1092622c6af1889)) (q (w 0x1096288850b006a 0x115c2a8847d0bd9 0xcc01a85aa9a77 0x142c20d8d149a7b) (w 0x106c2874d158a22 0x95412c8a5e9a7f 0x350e290896a9a83 0x34326a2c4e10995))))) (q (q (q (q (w 0x34326a3c40b097e 0x3526200856516d6 0x31d26a5c5c10b4d 0x2a543444c75946e) (w 0x35362e6861e952b 0xe242f486010fd9 0x1a244d182ff0b26 0x1ada6a7c68d15aa)) (q (w 0xe241bf85ef0a8a 0x354632c86410c86 0x268c1058cff0d15 0x353c6a88cff85c6) (w 0x1964321864101ee 0x17b41c282e29a9f 0x1acc35a84710602 0xee435a43018bfe))) (q (q (w 0xbfc2c987ed0c02 0x1a3456a86891346 0xe146748d4e870b 0x190c32080f70602) (w 0x189c30643018cb2 0x1a2c1b58201048e 0x308420589790892 0xf442f485ef0b2a)) (q (w 0xc0467f83891a0a 0x33a4321864101ee 0x17a423985ee870b 0x22f434a892499ff) (w 0x354634a88f49a9f 0x108a6a9c69511ad 0x35560038d290a06 0x9926abc6951019)))) (q (q (q (w 0xffc2fd85d91aaa 0xe2417182070406 0x1a2c3c380f719fe 0xe1467f83891346) (w 0xe16321864101ee 0x1e1e04d80a90fe9 0x1e1c42c80970ffd 0x356624c86189aab)) (q (w 0x15f2653c495194d 0x13f267ac49519ea 0x71c3fe4d5b823a 0x2a442d4d5d90aa) (w 0x21640af883c9abf 0x57c4224d619166 0x15e26b1c8bd10c6 0x17f42f44d658ac2))) (q (q (w 0x97c67f8b449acf 0x1a3417f87ed1346 0xe14344859315aa 0x35a6321864101ee) (w 0x2164593c413164d 0x35ae42d886310c2 0x6dc06881c91ab9 0xf40828a269adb)) (q (w 0xcc46aa80ad1532 0x229c64388fc9adf 0x1d2c3798a390c2a 0x2bba6b8c3e30e8e) (w 0x229c47e8d73823a 0x32c04a8d710556 0x35b452983311ade 0x231c59388c894a7))))))) (q (q (q (q (q (q (w 0x35ac52988d1119e 0xb1c22d83d103e6 0x190c32080f71346 0x111426185f108a2) (w 0x35a42e3843f089a 0x17bc2f4828d050e 0x268c12f8d670b5a 0x2b5434682ff0fda)) (q (w 0x3dc1c286890b26 0x121a1c2c6430c82 0x104c2454a53892a 0x231a593c8ef1232) (w 0x185424a8d698556 0x1b343b64d6b8c26 0x231c05488548d9b 0x3c00587989adf))) (q (q (w 0x2c4384d71921e 0x3a6bac8b9001e 0x217c0054d7790be 0x35e46bb87889af3) (w 0x35d60088d749aef 0x35de42f80111aed 0x35e635a84eb0ce1 0x4443a4d7b8d72)) (q (w 0x35f6466800b001e 0x1a026bfc4970af5 0x2f9c211496392c6 0x360e2c285aa9b03) (w 0x361646784131191 0x30e26c3c5850b4d 0x35e61dc86011af2 0x19c26c4c93b0b39)))) (q (q (q (w 0x1240a74a919522 0x363630085e89b17 0x23ba337ca910cdd 0x342548c497093e) (w 0x1fbc243408d811a 0x36462fc86209b1f 0x122a6c9c4c71a39 0x196435a4d958fde)) (q (w 0x3666209889c9b2f 0x31c067847b0125 0x2d3628e8b4c9b37 0x36762858b230261) (w 0x17aa6cfcd3907b9 0x368604d829704a6 0x17aa6d1c2811aed 0x6c01f4da58bfa))) (q (q (w 0xffc255401b8872 0x101425344a98952 0x369e24a857a8957 0xaac6d4c5af0c29) (w 0x169421d8a2e9b57 0x35da6d6c5d10b4e 0x53a6d7c2b7057a 0x36ce0f08db1809a)) (q (w 0x36d627d89f10909 0x2a361f08a8d0c2d 0x1e543c7874f1472 0x8fc1f84db78afa) (w 0x7401f4db98482 0x2dc2be84890872 0x2214205401d892e 0x21944298bc905b2))))) (q (q (q (q (w 0x36ee42f86930d2a 0x2e2e2fc8b8b14f1 0x1ae26ddcdbb10d2 0x17043104dbd93ea) (w 0x341e3038d069b7f 0x3706312827b0bd5 0x27bc3f78be31b41 0x7642bd87950f16)) (q (w 0xa7415a88551aaa 0x128c3fa8859091a 0x181c35c85571756 0x36841418baa9b43) (w 0x11dc6144da18c0e 0x30a66d084a71a26 0x34346e1c07702e9 0x216c4088a2d0a9a))) (q (q (w 0x16b45ac851b0a5a 0x192c433885f0c42 0x2e142b286b309c6 0x30a4250840b03a6) (w 0xa0c1e1883110aa 0x36846de83b90792 0x28b6303885f091a 0x30a633383b50d69)) (q (w 0x368642f8937134d 0xc1c6e2c5f90d69 0x29e26e3c6670d22 0x1734333885f13ea) (w 0x371e6268d771b8e 0x17344fa868514f1 0x371a6e4cdc710be 0x15f26d0cdc91b42)))) (q (q (q (w 0x36f41c881d9139a 0x110c246851310be 0xaec30e87f510aa 0x36444d3829d1b5e) (w 0x27366e48dc71aee 0x36844e6866714f1 0x3686251840a939b 0x153a4a5c29d1295)) (q (w 0xf1c35b4dc782de 0x161459b83849b93 0x2ed403c8a1c966f 0x1a544344a1d9412) (w 0x37360ec87f49b97 0x25726e7c69510a5 0x31da6e8c449087a 0x374e10f82e3001a))) (q (q (w 0x192432e87931aee 0x169a6eac5850c82 0x1e4c6bb85c51ba6 0x2ed42f78b770502) (w 0x34542114dd38b0a 0x376603c82649baf 0x804608843f1bad 0xb7c07980ef1bb2)) (q (w 0x161442f800901ee 0x197c50f82e29bb7 0x102c25f86410cc6 0x376c3c4841f08ae) (w 0xe2403c858510be 0x10842638788943f 0x107c26487889bb7 0x287c324888516ce)))))) (q (q (q (q (q (w 0x287e2c2885f00f2 0x3776264845b0f11 0x122c6efc9bf0531 0x32c1e88787125e) (w 0x34038806d05c6 0x3cc2a74de188a2 0x8fc10f8de10f12 0x180435588631aee)) (q (w 0x19245a983050bf2 0x2f9c1078ddd0c82 0x100421d841f0882 0x17a442c840d10be) (w 0x375a6f0c585143e 0x375e00480f301de 0x2d041008d670bb9 0x375c3c484210fc2))) (q (q (w 0x12fc32086630cbe 0x102c44285e908b6 0x217c50f8cff1bc2 0x198c6e94a1f8b0a) (w 0x221425d8bb90c82 0x2d4a6e9c585080a 0x10846ed8dd31856 0x287c5da858510be)) (q (w 0x198c32f87e09857 0x1f8620284bf0c82 0x1d9c28b851f0ead 0x1fbc3bd8bcf09f6) (w 0x1fd424c86130f76 0x2d4c12584ad0196 0x11e42ff88630bba 0x102c22e8bc90902)))) (q (q (q (w 0x16b469e802f0fc2 0x217c42d8b410846 0x2164206885d10ae 0x2ed414085f110ce) (w 0x12662c28a1f0bde 0x126454e80751855 0x12662c28a1f0bde 0xa546aa829d0195)) (q (w 0x125c24445178536 0x1f8606587f50f0e 0xb5432186611b95 0x1f8411f8d771822) (w 0x214c28b87230ee2 0x1034038826300d6 0x94c5da828110b2 0x10fc21d8a1f0bde))) (q (q (w 0x12645f3820f0882 0x1aac2a94c2b8b0a 0x19043248b5301e6 0x107c61587890992) (w 0x287c5da84990802 0x35da24cc58510be 0x2ed42f78281166a 0x161421e841f1bba)) (q (w 0x368a2a9c4990cba 0x2d0467f8bb50b92 0x376c2a9840b16ce 0x197432d858510be) (w 0xec6ea45538932 0xa046bb85c90b4e 0x115c24c8585176a 0x196c42f840b19fe))))) (q (q (q (q (w 0xee2c284990cba 0xec20f89911b9d 0x21a42c285530c92 0x190c16a83848077) (w 0x2d9a50fc5850aa7 0xc8c3468c7719d6 0x190432180f705c6 0xb741c24c2b8b0a)) (q (w 0x1e2420f8a1f1856 0xec320864301ee 0xee24c858510be 0x35dc30089a51411) (w 0xc0432182d51676 0x17ba50fc5850cb2 0xec1308c2b88b6 0x35dc2c28499143e))) (q (q (w 0x161424c82d51676 0x10f42e38c589b47 0xb8c3c98cff0816 0x161442f865b0cba) (w 0x287c01d800d000e 0x368c1c28da30932 0x145a3c9c4990b0a 0x8fc12187e1137e)) (q (w 0xa040358d771482 0x1ae107885904a6 0xec0038ddd0bdd 0x1e4c3248499143e) (w 0x103403545178b0a 0x169c03c8bb500e2 0x145c1308d770b92 0x190c32e8a1f0076)))) (q (q (q (w 0x1ae2c284990f26 0x17ec2058a371669 0x17242d3823f00d6 0x1e41308bb51aee) (w 0x190c442865d0a2e 0x126450f803b0f26 0x102a01dc58510be 0x2dda035c5fb0b86)) (q (w 0x198403585dd07fe 0x190c442865d0933 0x2ed46948d7705aa 0x217c003807904c2) (w 0x25742c285ab048a 0x341413245178076 0x190c16c82648f27 0x1f8433184988fc3))) (q (q (w 0xa042f18d770f26 0x16142d5824510be 0x126628b803b12ba 0xa52520c3d504c9) (w 0x36c169872719c2 0x27bc39c831f0636 0x215419e867f0fb6 0xdbc42e884d07a2)) (q (w 0x25742d6862b04ca 0x192c1758253041e 0x1f84520885110ce 0x16ac28b82070f26) (w 0x1e223c9c5850076 0x1f9e07b87e18fce 0x221433a85c716cd 0x145c42f87e70c86))))))))) (q (q (q (q (q (q (q (q (w 0x1a6c12f8499176a 0x16ac12287931aee 0x1f9e01d895d0b0a 0x1f8400482df1a51) (w 0x155c35c47e18b56 0x145c3f08c5a9483 0x9143c98d7704be 0xec4ae85850b56)) (q (w 0x28b6516862498b3 0x25843dd8d5910b1 0x32c3fa82ad052a 0x111422687891a7a) (w 0x28b443185dd18b2 0x19243f388690cb2 0x9fc12f87e10c86 0x12643c98d7704f6))) (q (q (w 0x83c2d682530a2e 0x25742c285ab048a 0x1f3432b44998076 0x19fc15186cb0a4e) (w 0x1f4430a89950d06 0xc6c39a89d31472 0xdc0a988110686 0x83c42e884d1a52)) (q (w 0xbfc18188510b56 0x198432182c705aa 0x32a46bb844d05d6 0x180443388630bba) (w 0x217c34d8a1f0bf2 0x16ac12285ad0c56 0x17a42f8803b12ba 0x291a16ac5850932)))) (q (q (q (w 0x32c3fa8d55055a 0x25742d687e100e2 0x17c401d85ab041e 0x145e2c284990bd2) (w 0x96c19b83411a69 0xa5414c831b00ba 0x18543e289ef0e72 0x34f406587f5055a)) (q (w 0xdbc16e88511a52 0x19d432182c70a2e 0x17742008445089a 0x16b442e884d10ce) (w 0x25742d58245041e 0x81c43185f10076 0x1834146828704ce 0x12642f482d519fe))) (q (q (w 0x196c64b42d58b0a 0xec4ae85c70816 0x217c2c2849919fe 0x21dc6dd42d585aa) (w 0x170c6b3806b1aee 0x16ac122885f05aa 0x12642f4803b12ba 0x372c429403b8b0a)) (q (w 0xb5622285dc80d7 0xb7628d851d1059 0x204224cc52d1041 0x3dc17345178a5a) (w 0x2402173c3050c7a 0x239a16ec2dd0932 0x2c7a293c81f0a3a 0x23523c9c507087e))))) (q (q (q (q (w 0x335430b47e18a36 0x1a424080908fcf 0x12060cf81a50d72 0x125c14b8b49090d) (w 0x26563fa88591aaa 0x287e15d82b51aed 0x1904077832b1a31 0x221467484bb0a16)) (q (w 0x291e01d8864945b 0x1a3c34584e918e9 0x31660dc8c609693 0x3186283843f0d1d) (w 0x10242c985410d11 0x185a63ac4030b2e 0x1e2c3dd85770d46 0x1a8c2bb4ca98fde))) (q (q (w 0x96c38b876899ab 0xa5c34a806508aa 0x17d466a879513de 0x96a2f9c6170be6) (w 0x1da43ab871703ee 0x1942ae84550ece 0xa5c34a8c1d0aee 0x1f143e189ef136e)) (q (w 0x12241fa840f0be6 0x7de24a8ca9090e 0x37322f9c3d510a5 0x257c0ab45f58392) (w 0x372238bc08b0186 0x22a42b68c1d8cc2 0x2a40fb88ad0d2e 0x214444b8ca9913a)))) (q (q (q (w 0x55c44f851307a2 0x30c38b88a719ca 0x228c14e82bf0572 0xc44f647178112) (w 0x14fc225814d0192 0x229c6548ce493db 0xa7415f82b30572 0x32a61e8889710a2)) (q (w 0x1be266ac8a31819 0x1f40d880b50db6 0x33540cf81a502b2 0x125c44e4d19838e) (w 0x335268cc53d1a32 0xad46724d598a7a 0x1f40d04da38576 0x1b7c0d880b502b2))) (q (q (w 0x127c56287950dfa 0x3fc6ac8da3114e 0x2b643fc81c71a32 0xf9c1f6829d1952) (w 0x14e444f851310a2 0x3466054889c9953 0x22b46acc5ff0d71 0x1e2c2bc85570ac2)) (q (w 0x57c28981b10de6 0x20d468c8dbb837e 0xf9c4518c211952 0x32a61e8889710a2) (w 0x36ea6e4cd1910a1 0xf4444b885107ce 0x2c944534dbb9b92 0x115c2f585fb1b9b)))))) (q (q (q (q (q (w 0x1e2c14b82530afa 0x144c37c86f30e42 0x154423a81a09b9f 0x33546e781b102b2) (w 0x37246dd88350386 0xf9c1f6829d07fe 0x11d6654881710a2 0x2a5c66ac6951159)) (q (w 0x225c45183e70816 0x366450d4a9787a2 0x10f42d48dbb914a 0x28ac1078a970892) (w 0x227c0868513053a 0x228c23a81c3182e 0x34644288ca9102e 0x2b8c0d94a9790a2))) (q (q (w 0x144c42885571b92 0x70c2898dba95c7 0x22b26ddc851113e 0x1a1435b8dcf9aca) (w 0x13a45554dd38a26 0x36ec6e9868b0b52 0x1e2c5718a2b041e 0xf4444b8b030de6)) (q (w 0x305c44f810d0386 0x20d468c88511146 0xfac14e8475152e 0x32a440b885107ce) (w 0x2a5e0d0883488eb 0x1bf40d8815902be 0x127c14286190f8a 0x2b643fc82c5038e)))) (q (q (q (w 0x1862555c8a7053a 0x1a5c4544ae3964a 0x33946ddc65d1953 0x18626e9c3d1112e) (w 0x317e24f855718be 0xacc3fc8aab038e 0xa744538dd31bab 0xf4444b885107ce)) (q (w 0x1a3c12585ad0d1a 0x374e1f6847507d6 0x368c2e686690815 0x1a3c34688a31ba6) (w 0x368a6e9c3eb08ea 0x30340cf4dbb9b76 0x6c40ac815f106a 0xf9c6e48dd79146))) (q (q (w 0xfb41888dd307fe 0x225c1f584750d1a 0x2b8a6edc85107a2 0x6d2571c6f91472) (w 0x22740ac8ddd8152 0x22c0a8819b020a 0x6fc0e18835102e 0xc441628ae31bb6)) (q (w 0x16b41f3829d040e 0x36ec453824b1ba6 0x11d4346868f07da 0x21441e8889707d6) (w 0x2b8c6ea8ce495c7 0x16b41258dbb114e 0xa7423a868d0d1e 0x21441f383eb07da))))) (q (q (q (q (w 0x2aaa23ac3d1112e 0x339415987f918be 0x2aae6d188a7053a 0x11b421c84d50eb9) (w 0x2b142bd802519ba 0x2be40d880b5016e 0x1bf436f89b70532 0x18643e287c313de)) (q (w 0xae456c87f9093e 0x2284435889b1556 0x11b66d188a7053a 0x5640af8557152d) (w 0x2d40d8857b00fa 0x2a5e36e89fb136e 0x94c2f88a091951 0x1c8c3e182970c2e))) (q (q (w 0x2b643fc849f152e 0xacc15c8ce4952f 0x2a5c2d788a49557 0x368c453829d08da) (w 0x225c1f383ed1556 0x214423a88ab07a2 0x2aac3fc8851038e 0x314015805288db)) (q (w 0x1862062c15702a2 0x2b6415f88a70fce 0x1e3c37e8a391bae 0x226c0e1857f0f2a) (w 0x1f9e14e88a110d6 0x13b43f380c5102d 0x12342ab8401099a 0x55a062c8a3126e)))) (q (q (q (w 0x265c44f47e781fe 0x6ca54bc105021a 0x1bf454b8ae39a32 0x205c0e1857f0f2a) (w 0x102c2b984470fce 0xf9c1f588ad018a 0x80c45583d1112e 0xfb4428846d05d6)) (q (w 0x24dc24684750aae 0x20d2062c4771146 0x2be60af857f8ada 0x41454b8155102d) (w 0x1f9c41a4a97888e 0x270c0e181bf102e 0x2a5e2468447152e 0x20d445381bf18f9))) (q (q (w 0x36f45cb85f10c3a 0x24dc0628af9152e 0xfac14e88a3091a 0x11b41e8889707ce) (w 0x3162ab83ed10a2 0x1bf430ecd190361 0xafc3fc4a978f2a 0x15ec6d38497114e)) (q (w 0x155c4288a97113a 0x2a5c57c8cd4952f 0x2a5e42883d1112e 0x1343f3853713d9) (w 0x66c60680ff0802 0x205c41a80ff0e2e 0x71c0e181bf0ff2 0xfac45180c5152e))))))) (q (q (q (q (q (q (w 0x2144236847507ce 0x27436440c587da 0x1adc3308ca888eb 0x225c1f38695115a) (w 0x316062846d07a2 0x33d2236c4950af9 0x19ac20547178152 0x1adc23c8aa493db)) (q (w 0x2a5e22189371b7a 0x26f61cb81d31379 0x2a9661083610fcd 0x2be61ff84050a81) (w 0x3342622c4eb1889 0xf4c062406d80da 0xd561aa8d08818b 0x12622fac5f51ab9))) (q (q (w 0x8cc00d44998a36 0x8ce32f8b648037 0x1f2a3f6c0110fd9 0x100c61347cb8c5e) (w 0x309e1038d7896cb 0x2d4a62fc53518c1 0x102463c4b539452 0x30fe28e8c3e98c3)) (q (w 0x11a263cc4091a91 0x82c552446983a6 0x2dfe2c68b7e954b 0x2ba2d9c58b0b65) (w 0x3362056c0ad000e 0x15a462040af83ae 0x31f60df884a9883 0x190a668c8b91ae9)))) (q (q (q (w 0x2e3a66ac8850cea 0x240ba4b8f8062 0x155c2a74cd9800e 0x25742c28b3e9a13) (w 0x23d424b880c967f 0x3526209859e9a33 0x35762c985950c41 0x35d647a8413123d)) (q (w 0x17726bcc41310b1 0x24aa6d1c5a717ce 0x179a6ddc91f0b5e 0x37562f48dd39bb2) (w 0x2ed403c827b04c9 0xfbc35a4dd79412 0x16f65ea85bc9bb3 0x219a5eac30f0d15))) (q (q (w 0x33fc3064ddb8b5e 0x16bc4934de18bd2 0x443e04de39236 0x3796489800b001e) (w 0x142a6c0cd810b55 0x3b40984de789c6 0x37ae20988b29bd3 0x31b256dc5f915b5)) (q (w 0x2da337c6070cde 0x440fa497d92fa 0x37b62c8800b001e 0x19ca6f7c01103dd) (w 0x1c043a1467389c6 0x2ab62758aac8e87 0x19026f8c5af0cfd 0x130c5914df38986))))) (q (q (q (q (w 0x5740ad86c89beb 0x37e60b785509bef 0x142c288843d1545 0x37ee21e85429547) (w 0x37f622284430d1d 0x1fd26ffc4610eb5 0x3b43c44e01855a 0x34262568d089c07)) (q (w 0x291a06ec41301b9 0xd646f64e058d26 0x1e454e4e0786a6 0x2bb435b4e0980ea) (w 0x4400581f095db 0x3c005887a9c17 0x2272706c8eb0022 0x3642707c8ed0432))) (q (q (w 0x189a708c2bb0b9e 0x19dc699868f152e 0x102c3028dbc9c27 0x384c2e68dc50cca) (w 0xa62709c6771a66 0x17046084945928a 0x385e0f88a769c2b 0x37b4008800f0016)) (q (w 0x37142cb86671c33 0x384e70982b51c22 0x386270bcded1c2d 0xefc1e186771a66) (w 0x1a2a708ce111c26 0x2dec2df4e138cb2 0x3866250840a96f7 0x385a70dc2bb1b21)))) (q (q (q (w 0x385e708835f06ca 0x37b41b7826514ed 0x3876708835f06ca 0x22e470fc3b10d69) (w 0x385c00585971c3a 0x17e4708836506be 0x164c6ec8d909c2f 0x17e470b800f0b2e)) (q (w 0x3766708835f06ca 0x442c983ef1b21 0x38441af83651bb2 0x376400885970d6a) (w 0x38441b2835f0bf2 0x1a1e3438d9087df 0x376608e810b1041 0xad470886870d69))) (q (q (w 0xfbe2fc83ef0786 0x1fc2343c2191561 0x242558c1d1039a 0x38460d2819f00d2) (w 0x2064429810d1169 0x205c086889e9c2f 0x42c4134dd99bb2 0x3c0094e1d8432)) (q (w 0x388e4e0876c9c43 0x3c008800b0f2d 0x446b84907920e 0x389610c8a2a9ae3) (w 0x26fe14b89bf090d 0x389e45582191239 0x272a714c4c31a59 0x272a21fc43f0892)))))) (q (q (q (q (q (w 0x1e4a715c43b0886 0x323c43b89cb0b46 0x2b9454e843f0816 0x25ba716c4c30a9e) (w 0x122a717cda70152 0x38ce2098e318152 0x349271ac11d063d 0x38de14c829500ba)) (q (w 0x36aa71cc15f18b1 0x16723dfc2ab0f7e 0x2afa316c67f0c5a 0x19fc4c9859d0c96) (w 0x2afe4a889c1153e 0x167271dc25f1b19 0x94c14a47a58f4a 0x38fe15583e09c7b))) (q (q (w 0xf7a720c4570bd5 0xc82721c33b0382 0x7c2722c0d9059a 0x3322723c1250252) (w 0x2a45154e498b92 0xaa404b8a269c97 0x1cb639687cc9c9b 0x20fc727c56d0d6d)) (q (w 0x164c3444e519206 0x24bc4684e538b2e 0x91c161492f9532 0x32412482c29cab) (w 0xda47064e57819a 0x2a0c5b84e5986c2 0x104c2444a838676 0xa3414380cc9cb7)))) (q (q (q (w 0x397604b885a851b 0x216a72fc49511cd 0x19446384e618392 0x39963a78b9e9cc7) (w 0x2e7a733c5590eb5 0xe844484b9f8696 0x39a672f86189123 0x31c2735c74b1472)) (q (w 0xf7a638c697072a 0x17412d4e6d9cc2 0x15742ac875c9cdf 0xa5473782989ce3) (w 0x2c662948b189cdf 0x872733c55d1ccd 0x39ce14a82970042 0x339a73ac26d1259))) (q (q (w 0xf844c383950726 0xcdc3654ce78556 0x357c4734e778682 0x26d273dc2991cf3) (w 0x2a44734e7d82ce 0x3a066d388e69cff 0x39ca741cbe70815 0x39ea742c6c30e16)) (q (w 0x39d47394e7b8432 0x1d743ad870f0f6a 0x16e42db852308d6 0x186430b857d0af6) (w 0x1d2c3a68a39136e 0x1c3e6af84168b73 0x1ed610e800104b5 0x17da6afc4c9150d))))) (q (q (q (q (w 0x34f421145f788d6 0x239a69ecbe70b56 0x76c0674e739626 0x3a1e0b186bc9ceb) (w 0x19fa744c5c10d15 0x17ec7204e8b8ca2 0x19741af868c9d1b 0x3a4608c86bc9d1f)) (q (w 0x3a4e1e383c90df5 0x371274ac5c51b21 0x290274bc6fb0cc2 0x26dc30b857b0be2) (w 0x3a663a5874d1472 0x23ea530c64b14c1 0x3ec0994ccd999a 0x3a76291875c9d37))) (q (q (w 0x26f274fc5571715 0x15c0c14ea19cbe 0x60e5d589f480af 0x3a8e3798379035d) (w 0x6bc37b837113d1 0x3a4c66086fa93d3 0x3a9e34b88fe9d4b 0x3aa61b485cf0d21)) (q (w 0x20fa755cea71169 0x13a435b4ead8ada 0x3ac632c86b69d5f 0x1bea759cbab1b79) (w 0x18046cb4eb58786 0x2da275bc69711fe 0x1a544814eb9891a 0x10b42df4ebb916a)))) (q (q (q (w 0x102a216c59d0b42 0x16fe3128a3708fa 0x3af61a082110635 0x1b0c10682390b39) (w 0x28c36486bd0f3e 0x86414a829b013a 0x3a1e0b08e869d7f 0x1672748c1131d21)) (q (w 0x8342164ec1841a 0x3afc14f8294885b 0x264c16482cd06ee 0x1d1c4b089d31276) (w 0x8640e483df0d2e 0x236c48089f310b6 0x227c464887d11ee 0x239c054899c9d7f))) (q (q (w 0xddc464885b0392 0x227c10c899d86f2 0x173462e4ec3916a 0xaac47e85f91b22) (w 0x3172762c8f9053a 0x208429e8c210bfe 0x367c198833b0e12 0x1a5c47f8ec31d8a)) (q (w 0x22d447c82191d7e 0x367e4648ebb113e 0x227c4c9899d1169 0x2404736874713a6) (w 0x325a4cec8c913e6 0x83c5f3840b0cbe 0x1614584899d192f 0x22d447c869711fe)))))))) (q (q (q (q (q (q (q (w 0x26766cf88fb1d76 0x102a736c5850601 0x39b447f4ebf8c0a 0x367c47d899d0d2e) (w 0x239a4cecebb116a 0x2abc4c94d9f8142 0x264a557c2191b56 0x16145f3820f1552)) (q (w 0x102c1558aaf11f6 0x17c42fc85ff11fa 0x15b435b86b90cbe 0x1a5c1b8837311fe) (w 0x3aec44f88f91202 0x26741cb883f0722 0x23fa554c8c9116a 0x2aa434b8e510cb2))) (q (q (w 0x23244ce8391072e 0x267675d869b116a 0x3ad2554c1ab10b5 0x3a4442d4aaf877e) (w 0x3ad65748a8e9ca3 0x3862761c61511f9 0x17e43128bab0466 0xa8c15088fd1002)) (q (w 0x28c2150c29d11f2 0x8b415388fd0bf2 0xa741508d9f156e 0x236c14d8295003e) (w 0x166443e88f911ee 0x386c47e4e198432 0x28f270dc5ad0b5e 0x16742cf820d004e)))) (q (q (q (w 0x23f45578e96947b 0x195a70dc5af1c36 0x834291875f0f92 0x1f262ce867f0d06) (w 0x386c47e82b51b21 0x1f2270dc5ad0b5e 0xc7a74bc951153e 0x1f2270cc2191c32)) (q (w 0x1cd44e989770fa2 0x1a6c74b871f1c32 0xb2410c88ff1202 0x2adc051885a9c33) (w 0xa6c14a8d9f0542 0x3a5e43e88f711b6 0x239a762c9010682 0x6d442d4415882a))) (q (q (w 0x1e7420a86c71b3e 0x27ec2ce859f041a 0x3b1438f8723153e 0xb3410c887d11b6) (w 0xddc70c831706f2 0x267434b88ff1c36 0x227c48088b51d76 0x8c66e885a859b)) (q (w 0x21f446d837d0536 0x3866089885a8047 0x86443e88db147a 0x38c3634ec5913e) (w 0x9641bd8ec5082a 0x1e7c3bb84b50046 0x83429182fd0f3a 0x167c33f86830f92))))) (q (q (q (q (w 0x25dc39f87d10b3a 0x1cd439889d30e42 0x1a6c43e88db0636 0x23fc70d889f0432) (w 0x267448088b50d2e 0xdf2011c2cd1d76 0x1ce436983211552 0x1e7c106859d0f52)) (q (w 0xa6c14a82a11cee 0x86447f887d11ee 0x58c371812081c7 0x9c1068a3d0f3a) (w 0xc842ce859f1c8a 0x1cfc4e08a9f06fa 0x236c071871d0e3e 0x38e1a1821910fa))) (q (q (w 0x1ea439c8e510641 0x1b0c3cf820d0b3a 0x38c12c82551cee 0xb3401183370682) (w 0x23dc46d82191c36 0x267475d889f10fa 0x22d434b88ff1202 0x30442e188fc8047)) (q (w 0x2ada071c22d054e 0x236c18f8d9f003e 0x33a090c87d11ee 0x110421d880103c2) (w 0x16ec410895d055a 0x1f4433f8a630b5a 0x1b2c3d8812113a6 0x25414e82a101c6)))) (q (q (q (w 0x21f447b829b052a 0x227c16488fb0b0a 0x77408140e38852 0x11041b1815502a6) (w 0x2084082895d1822 0x19fc531831f0b5a 0x38c38f89511382 0x37441638bbb113e)) (q (w 0x23e42c28b090816 0x3a5c45a40e391f6 0x6d2090cebb113e 0x48439189fb1cfe) (w 0x13240718341062e 0x190c32488850c96 0x227c163837906ee 0x23ec42d85851d76))) (q (q (w 0x267445a869711fe 0x3a4419b86c281c7 0x1bf439c81b50636 0x239c1538a530ee6) (w 0x2c8453b845111fa 0xa84129825906f6 0x23dc46d82990536 0x1a5c47f858510fa)) (q (w 0x17c403e82788243 0x77415086b90342 0x20fc36183c50ada 0xdf40ac815f1d0e) (w 0x350443e88f711b6 0xcdc08c8dd90226 0x270475e831b0642 0x1c7438f89610e7e)))))) (q (q (q (q (q (w 0x23dc46d80e30242 0x240475d889f10fa 0x23ec4ce885b1cfe 0x22d434b88ff0046) (w 0x23ec2c28b09192e 0x23e434b88ff0046 0x1b1a011cebb116a 0x1bea03ec0a3013a)) (q (w 0xd7c1b28aaf1d6e 0x17c43dd8e7281c7 0x11242ce8c5d1276 0x38c3848e130b5a) (w 0x39b42c088fb0432 0x23f434b88ff0602 0x22d447c802307de 0x8e4ce8ebb113e))) (q (q (w 0x96613782550529 0x9e63158e1b1d81 0x27d4205865f0d6d 0x1eec5f58ec28543) (w 0x96441f89610ada 0xe4413782770736 0x1f4465887c884b3 0xc6c39a89d312ee)) (q (w 0x386400f86c68593 0x1ce414d83211b3e 0x1e7c13c87a913de 0xcdc1a08e7703f2) (w 0x86470d82590592 0x227c43e88f711b6 0x3a9200fc8ff0d36 0xcc462483f10572)))) (q (q (q (w 0x200441f831b0ada 0x6dc0e381bf1382 0xe44090899f0e3e 0x48634b88ff06e2) (w 0x4841078be70541 0x1614584885b1cfe 0x227c47c801f11f6 0xdc41c8899d1d76)) (q (w 0x1a5c47f802306e6 0x11244fa401f916a 0x38c75887091c26 0x1a5c47f801f1202) (w 0x23e44ce80230722 0x189200fcebb116a 0x197c74140238bf2 0x376442d40e38b0a))) (q (q (w 0x96627385be8243 0x360213cc989052d 0x17f450442a18b0a 0xd4c1ac86fa8593) (w 0x9ec14385ea859b 0x189c3048c1485fb 0x12846d043178c4a 0x1bea20ac3170737)) (q (w 0x33225ac2bd056e 0x35fc47340cd8112 0x182618386b48b7f 0xc2c30446d38cc2) (w 0x1b8e14e8c568c13 0x26d238ecbc91709 0x112463947318246 0x2e5a39fc7091c26))))) (q (q (q (q (w 0x1c247098eb10892 0x1f26224868c8eef 0x200435c85570b7d 0x1b4c37d82b70506) (w 0x1d3434b89b711fe 0xcc414e824707c6 0x292c6c845bf8bf2 0x16fe2fc88f90b7e)) (q (w 0x375c37d82830cdd 0x1b4e2fc8609048e 0x15ec325855714f1 0x1d344a889b70cfe) (w 0x36f41c883df0e92 0x36445d5848d0b5a 0x17e42df86d30046 0xcc448088b511f2))) (q (q (w 0x23ec2d78e688b7f 0x1d2c51c82ab1202 0xcc42df88fd130e 0x1adc16e8cf28da7) (w 0x2676185830706a2 0x28224cfc24d1671 0x368c300820f1c7a 0x7c2c2899f0df6)) (q (w 0x26dc369899d1d4e 0x261c3a3874d12c2 0xcc42df88fd0556 0x54a2dfc01f116a) (w 0x2c0c4fa8105009a 0x20fc41087470de6 0xc3442d80af07c2 0x198435a83911d26)))) (q (q (q (w 0x155c10188b511f2 0x161c6e98a76861b 0x28c4160829d061a 0x23e410182071716) (w 0x17e446485bf1202 0x121a186cebb1902 0x239c23086d38136 0x15f429485230ac6)) (q (w 0x1d343f789b70af6 0xf2c1f081770e8e 0x232447b88db0722 0x26762468ebb0d36) (w 0x1ae42ab89bd1d59 0x20044d3848d133a 0x22d437d82bd0496 0xa7475d85f91192))) (q (q (w 0x239c24b89bc933f 0x20042ab856d107e 0x267c14182b70d72 0x17e446488b5053a) (w 0xaa44ce499f9d76 0x197c20584a11002 0x36f41e58b9714f2 0x8c5188bab0402)) (q (w 0x232448088f9133e 0x26761868ebb0bf2 0x1e4132827d0cdd 0x26742c38a770bce) (w 0x1e675d85f9061a 0x2a3a186c5851779 0xc34753499d8946 0x267e75d801f116a))))))) (q (q (q (q (q (q (w 0x2eac37d827d1b79 0x23e46eb8a091d2a 0x1e44cf8ea70bf2 0x1ada03ccebb116a) (w 0xf842bd83910aae 0x1f143e1874f136e 0xaac3308e5f0c32 0xe4473583e0933f)) (q (w 0x16bc46482ab147b 0x15b4750883e9497 0x2abe35c8aa98aae 0x397c6db85290e1d) (w 0xa5c598856d0436 0xdcc638883f052a 0x339c1f08763072e 0xd1c3a789ef1276))) (q (q (w 0x36ac3df87c50f76 0x8b45258aaf0be2 0x23dc43e82ab0586 0x23f448088fb116a) (w 0xb0e03c88c91d76 0xb0c3008283155d 0x1e447e88b50556 0x167a161c8c91d76)) (q (w 0x39d4400470f841e 0x105c128809b088a 0x166c107821b012a 0x31c441f8295052e) (w 0x1443b1839706e6 0x24ec4108ce707c2 0xd1c214874f13de 0x102c3e287bb0696)))) (q (q (q (w 0x17fc32f8dab0f7e 0x2aa435c86b70be2 0x23e437d8a4b045a 0xaac34b88ff133e) (w 0x16bc45a88f710fa 0x2aba20bc8c91d76 0xb0c20b8601147a 0x240445a88fb0b5e)) (q (w 0x23f41558ebb0b7e 0x16e2161c8c900f2 0x236c3a389611cbe 0x166400f831511ee) (w 0x1adc2ff80e2882f 0xe5c41f8b970d72 0x2f9c20b83e10722 0x22d447c86fb043e))) (q (q (w 0xc342c282ab0d36 0x127474e40e3803e 0x263c2bc8ce70936 0x25842ab89b70e8e) (w 0x9f414a86b90e46 0x368c504820f04a6 0x161407182010c02 0x22d443e88f711b6)) (q (w 0x3a9c47e82ab1202 0x232445a80790586 0x128c31340799d76 0x123468340e38b86) (w 0x26dc384857b059a 0xf84561874d0a26 0x365c5a383910aae 0x22d475385f9003e))))) (q (q (q (q (w 0x105e2508b848587 0xaa40118bab1002 0x23e42fc82c3053a 0x155c2f88b468587) (w 0x144c2d68ac30c2a 0x3a022dcc7091c26 0xb343008b470aae 0x7c34b88ff0b72)) (q (w 0x26dc3a58a3911fa 0x22d41c883e10e9a 0x3aec16188fd0556 0x23fa2dfc0791192) (w 0x1d2c34b8a390b72 0x1ddc75345b987c2 0xb342dc8397107e 0x3adc00f88b511f2))) (q (q (w 0xb0c47e82ab116a 0x232475d80790b7e 0x171c29e868e80f3 0x398403c42c386b6) (w 0x2d2431040799192 0x16e619e8834859b 0x29ca2dfc84f05a5 0x25bc2be47638552)) (q (w 0x1437581648eef 0x1efe05488f28dd7 0x119c35486930ca9 0x338c365875b0f9a) (w 0x195614f83390666 0x6cc3e6c9890535 0x25be05488f4909f 0x12dc0b286ed0ef1)))) (q (q (q (w 0xfdc28046ed81c2 0x37c2df498987e6 0x1d0c1d445bf83d6 0x1d0e04b89ae8753) (w 0x20f24cfc6030bd5 0x104c5364a3d874e 0x29ce3ad87189497 0x2aa604f80a50dd5)) (q (w 0xe12557c77b1ab5 0x1a3a59cc63d0c7e 0x2ef62058b498ba6 0x2fae14582831b7d) (w 0x103c28c849315ed 0x267e12f899e881f 0x14a3a1c2a90e85 0x12544034c15889a))) (q (q (w 0xc72548ca910ffe 0x11242a0472f8e5e 0x315e346868b09ce 0x102a638c2bd0c4d) (w 0x135c40b4c738116 0x2a6c40d44d794d6 0x4444084a9b94d6 0x359a64bc4f31bb2)) (q (w 0x2a40d94cb184be 0x382a6a0c10d19cf 0xd843464d7f801e 0x24826d0c6671b3f) (w 0xda40a94dab8556 0x4744534db78096 0x375e11f8c109ba7 0x7e2705cd890f15)))))) (q (q (q (q (q (w 0xf841a483470746 0x1fb270cc2ab130e 0x248a70dc2b7057a 0x28a44874e3d8bf2) (w 0x35c64878d709c8b 0x3946154809b14cd 0x39a6405833d0ff1 0x17ba595c2ab1655)) (q (w 0xaf474a4e6b83ea 0x2cac3c88da69ce7 0x369c3c88b129ceb 0x3a061558d6e8f23) (w 0x32ce24a8cb31b4d 0x3a4e42283a71249 0x3a5e6d389b9130d 0x338a74ec69311fd))) (q (q (w 0x8c41d44ea18eb6 0xea2752c2f304d6 0x156c3ae4ead84d6 0x1ccc4c94eb78abe) (w 0x25142cf47338536 0x8646ef8e5a9d77 0xe8c118834e9bbf 0xf841f18299073e)) (q (w 0x19f21a7c7230e9a 0x18822c7c58f0b16 0x17043474ebd847e 0x1af411d86c29d83) (w 0x275e4eb8e348477 0x113a066c2b70199 0x275c1f14ec38b8e 0x1a7c4ea4ec58392)))) (q (q (q (w 0x3ab2764c6a71d8f 0x39f2756c3330672 0x2240d04e7d82d6 0x3b3602580c69d97) (w 0x3b3e1ef89871d25 0x3882768c0610dd5 0x211a710c00b0022 0x1a5c4784ed38ac2)) (q (w 0x3b2e1e48eca9dab 0x159e2b381010339 0x67a76bc0ff0299 0x313a76cc0ff078e) (w 0x17e47594c4f86ae 0x365a76dcd5d1d67 0x54276ec6010792 0x296c1904edf81fe))) (q (q (w 0x3b8603f80c894b7 0x22412f85fd051d 0x3b96025814c9dc7 0x1fca773cda7114d) (w 0x1a32774c1d303b2 0x372775c3610cba 0x3522776c7ef0ef6 0x146c3414d498432)) (q (w 0x13b40a74eef867a 0x1d446704ef189ce 0x3bd649b819c9de7 0x212277bc3b30df5) (w 0xcf447945b98b72 0xcf46f24ef9913a 0x443dc4efb99ca 0x334277ec00f0016))))) (q (q (q (q (w 0x35da77fc3c9078e 0x1e6a780c36106d2 0x3c0e007800b0022 0x2722782c1d31079) (w 0x2726443890911be 0x1dec77684d109f5 0x16bc62186190f76 0x310e209851b092a)) (q (w 0x2ef2783c36d02a9 0x19743454bbd98c2 0x3c2e1318c2a9e13 0x22ba786c1bf1071) (w 0x1a544574f0f8d2e 0x3c4e13d8d7e9e23 0x218278ac1bf106d 0x19ba78bc8591cb6))) (q (q (w 0x6fc41e4f198786 0x22f46f888c09e37 0xefc6f64df19176 0x71c3f94f1d8786) (w 0x3c5c42d4f1f837e 0x1e2c37e87ef0362 0x38044314f218f2a 0x3c8e63e88689c03)) (q (w 0x342e78f8d0b0fe9 0x3c7e45980a910a5 0x2192698cd311179 0x6fc5814f258d2e) (w 0x3adc36b801c9e4f 0x334434a8894803b 0x1a5c34a89289e53 0x230c34988be9e57)))) (q (q (q (w 0x17c44c24f2d9e56 0x57c3f9498584a6 0x3cbe6b182ad0ff6 0x7ea798c5871791) (w 0x310c4334f3388b6 0x215c431885b10c2 0x1ada79ac859109a 0x75c4684f3798ae)) (q (w 0x70c40d4f399052 0x75c4084f3b8392 0xf1c6be4f3d8392 0x70c0df880e9e7f) (w 0x20440e688309e83 0x17e46504f419e82 0x33ce3c58cf29e87 0x2bfa781c90b1e05))) (q (q (w 0x2064054849502be 0x3d164078829103e 0x23ca7a3c4131231 0x167a7a4c81f0a5a) (w 0x3cd420985af0522 0x219401d88611e2e 0x1e2c34b87ef1276 0x216443184950afa)) (q (w 0xee42d886710a6 0x32ea78bc52d1181 0x10342d44f3586a6 0x200e4018e209e97) (w 0x2ac440781d50fe5 0x2ac62d788ce8fe7 0x388659082811769 0x3d36417852d1255)))))))))) (q (q (q (q (q (w 0x21a278bcf171031 0x20627a7c82f1a82 0x3d3c34a88531a82 0x2b9a7a7c7950dfa) (w 0x21227a8c81f1ac2 0x158447a4f538ac2 0x3d4c4954f55907a 0x3d2424a89489ea7)) (q (w 0x20427abc5790af6 0x1fc20eac1c703aa 0x7560ea87f50386 0x3d660ef82b307e1) (w 0x281a7adc3bd1ae1 0x174c2a04a078fda 0x3d76709870919d2 0x3c627afc4131435))) (q (q (w 0x17e46ea4f19840e 0x3d7e0548f5e9ec3 0x155c0d7896d1ead 0x3d5e2aa854d02b2) (w 0x6cc0d780a91ac1 0x3d966748b529ec7 0x9427acc3c11eb1 0xf045e54f678b9e)) (q (w 0x23c424b88089797 0x15f424a8f549ed3 0xe440cf4f558af2 0x1dde24a87769ed7) (w 0x3db61d781df07e1 0x363e3c584971b1d 0x37ba7b7c2630bdd 0x22f26f7c00f0016)))) (q (q (q (w 0x37ec2884add95ba 0x379c3384dfb8a16 0x77c0cf4a819502 0x3dc614382c49bcf) (w 0x3dce0ee8bcb07e1 0x24ac47a8c43123d 0x1a5444988e5124a 0x32d61568cb49887)) (q (w 0x169a3dfc7bf0361 0x22527bac21f0496 0x266c14b4f778d26 0x3bf64208efc9337) (w 0xfc27bcc6931205 0x1baa7bdc3af03ba 0x23f27bec06101b2 0x22d27bfc8290a3a))) (q (q (w 0x23ca7c0c8190a3a 0x38b27c1c80b0136 0xc5464b4e2d8b26 0x3bfe1dd8efe992f) (w 0x3b8a78cc3ef1e31 0x35745184ee3856e 0x16f62c585bc9463 0x17da337c2070cdd)) (q (w 0x7143a145f78b1a 0x7160e28e4c8e87 0x2ada700cf2f1c01 0x82418b4ab783d6) (w 0x10561048414862f 0x328a166cd5d0599 0xcf432a4ca38b1e 0x39361db8ee28cab))))) (q (q (w 0x105212ccd5d04b1 0x74c17a4415856e 0x3b8e24b848685eb 0x35fa255c4010955) (w 0x32ac4f642818502 0x27b610589f50d6e 0x22ea6bccd7910c1 0x1a5c3fd4deb9bd6)) (w 0x20627c2c8091e5f 0x3e264158f878d2e 0x212a7c5c76f1cb5 0x7c6c8690372))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,1188999232510689289),(14,2158003674857811194098233012127625928064192570379259224078),(15,117660227911766),(17,139104395854000),(29,74962256217134970161070110),(39,954875282531164297),(43,703177749821700552591606407179),(53,16912957470),(54,111611974123661),(56,15167774859),(60,117660630597718),(62,14942159955973921456143),(70,62871706577759590912499848),(86,1179791),(87,544986136809275417),(98,12953460790),(102,72845455256526777952116878),(110,465561775529117575319551556915063255744546),(113,1085494517279621265),(114,534854176828936409132123234440),(144,963870386016665623),(192,212523165492200682788326650029407069528578917757329434),(193,9335137998564904116400),(198,121508115734677),(214,299598114081900267279946555406),(226,292764764185214993),(231,11806208973588706598929),(234,10201727009),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,124804368777350),(251,37783101223482421334638606),(252,14905419600110310195234),(253,92918531571846),(254,95117554827398),(255,99515601338502),(262,23757471843),(270,10847144912192706764806),(274,100066833784966),(275,126456052383911),(276,126455112851590),(277,126456052375686),(281,139104530301141),(285,16616688727486171559200521059907477510),(300,1085489020795486384),(301,1342104577746755594),(306,102266125508746),(312,100059920646177),(316,157783140155406),(320,1067478468093370536),(326,8744693534779314937998),(336,1094501717406695558),(353,1121523314298642585),(356,1094507216105742506),(358,1121528813937164464),(360,11289920813158069854226),(361,11289920815357093109778),(362,1117024664621293736),(366,136353804386393),(369,837769598330101906),(370,1089971177462849682),(371,134704335896755),(372,1089973376620322962),(378,562998336295469085),(382,13557440685),(384,1139547611231699126),(390,1139544311891157173),(395,9187564032779745624237),(402,837771247530205330),(423,582583352616985332079934632228104836415502),(426,869296444452053046),(450,1121530463943147702),(460,1134992872366907451),(461,1085492868750647441),(462,7084252354570109820987),(468,2515266397298923014271456770277404),(503,139104932995265),(510,14794739153262386675778),(519,391856603189739542),(522,1121528812594897041),(523,626472924403067048163498590353),(524,12027736550504451858438),(530,1035946125889290383),(534,7302553929377092452842147573727270),(543,133606300901577),(554,181424519471114),(561,13245271208861257801798),(564,562998336295403549),(566,1585329197147611168),(570,123615100178952993743429638),(576,626464157735231702525732356240),(588,117657945710681),(596,16107839632),(597,14295900304),(602,8892294512816187121750),(603,1522279351851835410),(619,1116992773347090489),(651,83571004612638),(659,117657945448526),(681,1121530463943147701),(689,307039356319737415769300418588),(691,7859033637662647066764),(703,1139532213973860380),(705,136355885326525),(707,16242229475),(711,206716307021912),(729,2454431560583041301546289728946210),(732,9150404801458388541468),(733,13282160193960348811304),(734,297137347494716228791800496162),(735,282270278373146871828672757766),(746,1117024664621465800),(747,1117024664621465768),(748,1080992019110232232),(749,74962293209726508034818248),(750,1117024664621220008),(761,12281397278),(762,12886081569),(763,37480722217142522764345388),(772,139104060121269),(774,1135039063399170220),(782,10552357294983006642202),(788,8892393620597372199057),(790,931039112868091513011654033446),(807,13872496542212319518776),(810,284361177655804617240852458975203838012993990346285090),(811,13724936101522781667380),(822,1135043461982863572),(823,9335169527061702738093),(824,1117027414004367540),(825,1135041812513841332),(826,1135043461982617780),(835,3837386676579871416342),(844,224308694499386),(846,37783396483986388337492048),(862,14351864145614343323654),(863,36573843362457421347078166),(864,14499438098204019736582),(865,14315123789751604543522),(866,2312442300355490579888528234397714),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,1508763056686546982),(871,3023169),(872,157783140122638),(873,1504246261309063185),(874,3318025),(875,3350793),(877,3481873),(878,3514641),(879,3547409),(880,14499591230488700059682),(881,132506721067057),(882,3449113),(883,3547417),(884,3186971),(885,163425615864559321056148537350),(886,34457485285851971472023562),(887,3416349),(888,3547421),(889,3383583),(893,963869287847886934),(894,3547423),(895,14647165183078376472610),(896,14794739135668052885538),(897,14499591248083033849922),(898,217711624732730),(899,219910647988282),(900,1139547611231617208),(901,3186983),(903,1612380482799722566),(904,3186987),(907,4169360520861242884127),(908,222109671243834),(909,176474837827622),(910,76473745654671270527910088),(912,3481903),(914,4169432579003291844622),(915,3186995),(918,3055923),(919,1589801458478759958),(920,64684283546847403920375894),(921,36572404367797584891527182),(924,3547447),(926,2629947),(927,76473745663680668939780273),(928,13872496542762075086873),(929,292766963208470545),(930,80273610948675),(935,3547457),(936,3187043),(937,34458075653734221088358466),(938,3187015),(939,14647165200672710262850),(940,3252579),(941,14942313105852063088706),(942,15052993570294320398402),(943,3285347),(945,11806461178466844016657),(946,3187019),(949,3023183),(951,3481935),(952,3514703),(954,3187027),(955,34155401386872211895402510),(957,3383639),(958,3449175),(960,3514711),(963,9664323599),(964,80273610948638),(968,4169450606598893985824),(969,1049465171511795922),(971,1035908187906162790),(972,1089951383434608754),(973,1080944184179867760),(976,2941281),(977,2941263),(978,1400676665629884454),(986,6044886001461046055642087851098151),(988,702641815480746012),(991,10552654568842296811546),(992,1116972981198831736),(996,1121530463271854264),(997,1819518576525467666),(998,157782737469454),(999,4316799350066922192914),(1001,1896081971361808440),(1002,15838961803),(1003,1616858794464968760),(1006,396360199998488593),(1007,391851652568793113),(1008,1116998266677551168),(1009,1544791853705740358),(1010,299616552525258930575983132742),(1011,65288783476248604570755208),(1013,3416445),(1014,1026919683100868776),(1015,3383631),(1017,85772108693537),(1019,11806208973589243494429),(1025,810742502202146832),(1034,684627416971264024),(1049,1085489020191482032),(1063,1549697656571709014030),(1078,819735405792378934),(1080,837749804301860922),(1082,864771402066083904),(1083,133605831188693),(1085,80273610948686),(1087,14315123807345938333762),(1088,125903880405126),(1090,133605831123122),(1092,24181431311140196295327758),(1094,23879015370781403396653070),(1096,123617277192009961460531234),(1098,1135006073687965820),(1155,1035926881885814886),(1174,1639378441399271468),(1175,131954281414705),(1176,1504264403250921542),(1177,196819561537603),(1178,196819561537571),(1179,125359158403281),(1180,1360113478563782673),(1181,3383655),(1182,2941249),(1183,2629919),(1184,1445673074652561430),(1185,121508719665298),(1186,197365558722574),(1187,1135028616293875868),(1188,1117024659184681049),(1189,1950155949793017888),(1190,2941215),(1191,1292568830941724704),(1192,3449209),(1193,1445722007819452472),(1194,1445722008624889912),(1195,36574286156377732283760672),(1196,3088753),(1197,1117012018828288152),(1198,133606233923782),(1199,1026940026482163865),(1200,3383599),(1201,4464634533977927385120),(1202,36574175471417936736157721),(1203,4464634531778367258656),(1204,1585315452715278367),(1205,13872496542763753201752),(1206,2892063),(1207,138546786852879),(1208,74962256293719262832951494),(1209,12322934004626561294410),(1210,36573843430029008950460454),(1211,3481959),(1212,1026940026280878283),(1213,849303339624973870246088081440),(1214,111526358554691710335696904),(1215,307042076661049923723839471650),(1216,1360143716006101034),(1217,9335147008512400974026),(1218,8744526868602383892494),(1219,1441214007528063008),(1220,188022327369750),(1221,8855139778499468304443),(1222,1040450275608043655),(1223,124523824041323385426673696),(1224,1094477525801844870),(1225,11437526296992653131814),(1226,12323785258077482516510),(1227,118211527385238),(1228,8892375605098747134086),(1229,1771076599854733148174),(1230,1085497268072161425),(1231,112713499369645),(1232,1288059732078305294),(1233,837771247731761298),(1234,139104596893867),(1235,139104396050640),(1236,1121523864993988761),(1237,1139547611231568050),(1238,139104396001482),(1239,19647258394216945615552526),(1240,851266649557827642),(1241,1121530463808848073),(1242,963850593868234838),(1243,3514721),(1244,2892097),(1245,176477790928928),(1246,3394561233270834855965),(1247,2951834876849242325006),(1248,3449143),(1249,3394561215127013769238),(1250,86322065752122),(1251,1134987379708313724),(1252,594245071879327059109264850984),(1253,133605160050886),(1254,1139547611097038878),(1255,176474837794830),(1256,1139536612692541596),(1257,3383607),(1258,36574286084320138514333728),(1259,11843201539279130247199),(1260,19647073926779507122053142),(1261,2810167),(1262,1292563883072208918),(1263,16980418780),(1264,2810143),(1265,26599578080260235488083990),(1266,3088727),(1267,2547999),(1268,151046518514938761147261861910),(1269,1292563332980850710),(1270,76473708765689469635887285),(1271,3547439),(1272,2810191),(1273,9150548936445525671993),(1274,139103523545288),(1275,1117010367546597430),(1276,2892119),(1277,3514655),(1278,7563885732483294199948),(1279,16980418748),(1280,16309330098),(1281,2892079),(1282,118761685434515),(1283,626472924476817994559859818664),(1284,133606502359210),(1285,2398346971950713405454),(1286,2892111),(1287,9298280537558256320614),(1288,9187528005075795230806),(1289,1139547611231748312),(1290,2744607),(1291,1139543210634641553),(1292,1040432130444902538),(1293,26599578080260235488075790),(1294,1094504467326804147),(1295,1085473625149415454),(1296,8486340029205837258813),(1297,8929061886975671803965),(1298,13208413754460270542886),(1299,19647110820264355939139598),(1300,16309330130),(1301,1771058585456223633422),(1302,1094498968695120058),(1303,132505111175335),(1304,9150670557827942449320),(1305,1035930179346415643),(1306,16711983288),(1307,132505715417264),(1308,3481969),(1309,1914091971019407408),(1310,702630266581557309),(1311,13557538989),(1312,139104060145757),(1313,1441187618644819985),(1314,10335445067),(1315,15503081502),(1316,6494024117452704669832),(1317,13208332681419566997559),(1318,972895731307823254),(1319,1116998273120780461),(1320,864792845160382608),(1321,1504264403250921486),(1322,68916704763853643288092822),(1323,36574286102342783025283097),(1324,65289669010057027776749704),(1325,2029367051181713702926),(1326,2028448957264014187361744988487686),(1327,2028404384168011861222355525255174),(1328,1693488165703065656),(1329,1693419988129865753),(1330,977373487780929670),(1331,2398346971950981840910),(1332,1441255788969918496),(1333,1116976274834137143),(1334,1612345298024710199),(1335,1103514963975757970),(1336,15167873163),(1337,307043587818360484003345612858),(1338,13872496541113814548536),(1339,139104396001450),(1340,139104597450972),(1341,864757652734271518),(1342,1139536064144818376),(1343,118211057508499),(1344,9150688575523980214422),(1345,34154552728568325870919702),(1346,19647258430258388293386262),(1347,120960373448851),(1348,139104060407989),(1349,58336906516558436010918024),(1350,7464719092241632526356994136080416),(1351,1085497268072218825),(1352,16107307089),(1353,12507342888122402275394),(1354,108208048433055081740124230),(1355,1139536064614637756),(1356,131951059542065),(1357,1116998270905163831),(1358,133605092835482),(1359,3449191),(1360,118211594215559),(1361,8412710711340798935190),(1362,75263159357832243644145800),(1363,7084401006900703273116),(1364,1602473784304346536324238242103311),(1365,7121262966551994310710),(1366,41875732793879927379801613684080050376),(1367,15237406969485557424159),(1368,8486367031562886520896),(1369,75264635363109006095352008),(1370,14094393483),(1371,2028404386284037923462673126735878),(1372,36574175471422335386845216),(1373,58337054090517623562469515),(1374,1049464071731683532),(1375,8539496118570289373311757392994342),(1376,1139543212178481356),(1377,3394597262067920928800),(1378,1585329197147226129),(1379,1099011914909311159),(1380,133605160050838),(1381,16980222106),(1382,8412683683694915035271),(1383,596758433233301074223644999712),(1384,133605831123098),(1385,1585317652208025625),(1386,136905573990569),(1387,118211594494102),(1388,819734300642762767),(1389,1139543211641413819),(1390,1080982122230399088),(1391,1292581477406097430),(1392,26599578134303431016529942),(1393,10552357294983006642198),(1394,14094540954),(1395,10551929440923711389721),(1396,127007620407462),(1397,134156727935186),(1398,139104597278893),(1399,16926990841650492131688462),(1400,11806479192865420607517),(1401,1085497268139204777),(1402,1121528813870252208),(1403,3247018814125625311254),(1404,119311374590104),(1405,710650428004830577800832614425),(1406,157785824821280),(1407,3246987262537337356302),(1408,26599578134303431016529945),(1409,10551803340134145040406),(1410,1040449725516931207),(1411,1026938926702100680),(1412,16980394189),(1413,3246987288378746650656),(1414,1292563883072307222),(1415,13023793146800791306265),(1416,3246987262537337356310),(1417,1657386792527921231),(1418,26599578080272879938953242),(1419,1292568831210225696),(1420,1585333594590093344),(1421,126455716831366),(1422,55616491349509745386070151),(1423,1035946675981140168),(1424,133606166577322),(1425,118761685926023),(1426,100063142092854),(1427,100954161410866409458188302),(1428,1121523865061089449),(1429,1657386792527716417),(1430,15906521293),(1431,10551929453568162258970),(1432,13208413754460270772294),(1433,3394597274164025098262),(1434,1121523315976634537),(1435,1121530463943188665),(1436,1121529912039489715),(1437,1121523315976364201),(1438,1121529913046130869),(1439,1094502268303753416),(1440,1044962122311319752),(1441,1121530463808970968),(1442,1094500067938238664),(1443,1139547611231781084),(1444,1121515067961442473),(1445,1121529911972389045),(1446,3394592766715301666838),(1447,14765670605),(1448,133604756594787),(1449,9298276039463033012434),(1450,129755929600139),(1451,500916249596007452038377671161135122415682),(1452,4464634540574997348384),(1453,3394561240968422752270),(1454,27808245686013319186735121),(1455,1121530461929537689),(1456,11437373169657520209951),(1457,73752592536779443454320793),(1458,9298280542513911234761),(1459,125358554308808),(1460,1121528814205984976),(1461,1139531666299707580),(1462,36574286084320138514137113),(1463,1504311682318065678),(1464,11806425149669825052697),(1465,1139544860908806301),(1466,1135039062661112010),(1467,9298253519815964197066),(1468,118761685827607),(1469,2434166482744992868098160277864488),(1470,2271889873848535090615370251567138),(1471,2535581007851665260734022372622370),(1472,14765604891),(1473,14764564507),(1474,9335174027361922941128),(1475,14764630091),(1476,34155991687204313848217632),(1477,139104395952309),(1478,9335169527061367455956),(1479,118211594018951),(1480,3394597262067920928797),(1481,827042477460455760500823244872),(1482,931039717331005828323848421448),(1483,1139536064882999453),(1484,1139540462862213293),(1485,70427898814747242860322966),(1486,9335169527061367455961),(1487,1441218405574606873),(1488,1085494518957547718),(1489,1085494518957662409),(1490,1121529913381937353),(1491,1094507216106086601),(1492,132506990485703),(1493,132506990485680),(1494,74054676273597726984421512),(1495,2908499),(1496,1085495067505336465),(1497,76171477315283916290687186),(1498,133606502359242),(1499,931043344219167655751412547668),(1500,1139544311555875029),(1501,1139544311555596466),(1502,5132066196407472442726687203328169),(1503,8296332496021207130562548075782162),(1504,103375628089503363965288518),(1505,14765211787),(1506,14765236363),(1507,133606233923655),(1508,16175087821),(1509,8412584596254762442891),(1510,968389381894381703),(1511,12323911273100780077126),(1512,62871706699349633019265160),(1513,118761685434439),(1514,1121523863249158325),(1515,176477790994464),(1516,3394597262067920994336),(1517,103916332474506),(1518,1094493471136735385),(1519,14765482123),(1520,6775144348107096136484854834585618),(1521,1504313881341321230),(1522,124258371199115),(1523,127008761258150),(1524,1139540462862295195),(1525,1121528813870096557),(1526,3394597262067853819933),(1527,1085481872358776937),(1528,118211594469399),(1529,118211593429015),(1530,1040450275608019079),(1531,1139543211306008777),(1532,139104395927753),(1533,11437508310082001494038),(1534,133605092442251),(1535,1139544311555645621),(1536,63475173277808086433841299),(1537,1089992070465749194),(1538,9298240001318688735419),(1539,14765211723),(1540,1090003616613032137),(1541,1139543212379734217),(1542,125359158263965),(1543,6774572421017909044438524787998786),(1544,1044962122311057576),(1545,1121529914053157080),(1546,1049431081818857606),(1547,1121521666105204940),(1548,1017926229285093531),(1549,1040450275608289415),(1550,1139544311152943261),(1551,1044962122311344342),(1552,1121521666105114777),(1553,76171514204269013838307544),(1554,623997044361412295409798979800),(1555,1139547061408456877),(1556,1139547610761617589),(1557,15167996043),(1558,9335079442972581363900),(1559,1062960575217500315),(1560,1121523865061171353),(1561,133605428011155),(1562,1139540462862344349),(1563,1139547610493149365),(1564,139102986395821),(1565,1139547609687875765),(1566,129757540229307),(1567,391857152744218649),(1568,16980222139),(1569,623996742056120811530872119344),(1570,134706416558269),(1571,1139540462862180509),(1572,139102986281117),(1573,1121523315305275561),(1574,1139547611097399465),(1575,65288746528717261354746001),(1576,75263602025646816876478609),(1577,864788446711185552),(1578,1103514961828012178),(1579,9187577548526832779416),(1580,10551785325185745502233),(1581,133605830836371),(1582,9335174031210750705864),(1583,1121514518809747640),(1584,9335174029561080512725),(1585,9335174031210213744855),(1586,53199119357155448965939336),(1587,1026935627563204762),(1588,1121529911972421813),(1589,136904768684089),(1590,1139544862318100653),(1591,13097638680886774136866),(1592,1085495067505139857),(1593,8412670170694258139277),(1594,136904567341208),(1595,124258371453066),(1596,139102516641946),(1597,1103507267192979656),(1598,1134992876326101023),(1599,1026931779137937562),(1600,1139547061341593814),(1601,64383048328715367900954771),(1602,123616834470152191827386402),(1603,10551929453568162258958),(1604,139104396050513),(1605,100066833784975),(1606,1657452767856173164),(1607,1026942225639629000),(1608,1094493471136735379),(1609,1121529913046376658),(1610,133604220297363),(1611,83568722632727),(1612,16616688715106468934918845048620662790),(1613,1085495067505270953),(1614,136354006221005),(1615,851282596369686674),(1616,1085497268072095913),(1617,62476231120297846563851675032787419202),(1618,202865801560096),(1619,4169450606598625550368),(1620,133053121257526),(1621,9335169527061703000269),(1622,1121523865060974745),(1623,1121523315305160857),(1624,132506319282349),(1625,4169432585602442068000),(1626,508963938403352593),(1627,13577348635934461657136),(1628,58337349238422802915295372),(1629,1139547609419415733),(1630,76473745668182069678473425),(1631,16926990841650492131713038),(1632,1139544311153000629),(1633,1139544312226742453),(1634,1085495068377874637),(1635,72846340947973834312122568),(1636,1121523865061171369),(1637,76473745654662473696542925),(1638,9003105600339402604630),(1639,1117024664621359281),(1640,837768498281513018),(1641,116009685147786),(1642,9298276039463032750258),(1643,102266796220470),(1644,102265051635847),(1645,176474837827598),(1646,123615100291544634567647238),(1647,11806479223652350337056),(1648,14315123796898967068706),(1649,14905419607257672720418),(1650,819754099772031030),(1651,1288072926284996630),(1652,133605831155925),(1653,133606166700245),(1654,1139544860908757171),(1655,1544783056068943903),(1656,14765605011),(1657,226514227101728),(1658,4169360520861242884110),(1659,100059182276633),(1660,76472675500278829288685715),(1661,139102986313901),(1662,15532703509397612847192),(1663,15168282794),(1664,8966158076695654613196),(1665,73450582312183234219262006),(1666,1121529913046163637),(1667,1139543210836074669),(1668,10335526995),(1669,10470162465),(1670,1139536064144801946),(1671,76473302842714567560478874),(1672,972895730300936330),(1673,114912589840528),(1674,8523422700980447428758),(1675,98416425255046),(1676,138548129792081),(1677,8966135548799832473746),(1678,1035946125889290374),(1679,1035946121862733958),(1680,133605831139506),(1681,133605831139509),(1682,16616688737389691836617105506075492358),(1683,8966135551548611543186),(1684,1040455772025569414),(1685,139103052611612),(1686,1026938926634582166),(1687,8523422700980582056135),(1688,1080966174814453809),(1689,15369437304),(1690,11031603344631304355874),(1691,128107534688406),(1692,1445686270402904102),(1693,124258572648602),(1694,1040455773099180175),(1695,1040450275608436886),(1696,10551929466762301792281),(1697,113643491678320666228744217),(1698,1089992620221554834),(1699,9335147001364501561498),(1700,13208337187767973437495),(1701,1121528813870399654),(1702,1121528814205796553),(1703,138554572750960),(1704,16912072763),(1705,138551350526011),(1706,1179663),(1707,138548129259536),(1708,139102986543292),(1709,12617969311018801094687),(1710,16175112368),(1711,133605428256915),(1712,102265051004955),(1713,1080966175620202523),(1714,1585335794216992797),(1715,132506319167658),(1716,105560700207153),(1717,1657430223572795496),(1718,62871226962395530910769183),(1719,12885426191),(1720,1089970077414260850),(1721,26296202859679909463449614),(1722,1135033558256771143),(1723,98967590600734),(1724,126449676247070),(1725,9335169527061367193780),(1726,864790096045736000),(1727,1026919682631098536),(1728,1040455773099180166),(1729,133606166544550),(1730,8486466149785069477952),(1731,133606233923750),(1732,1860043827621675046),(1733,65289410570967669760229511),(1734,139103388934314),(1735,1589814104137277454),(1736,139104396050608),(1737,8966153565944704819334),(1738,1860030081779941390),(1739,1139547611231781052),(1740,819711762869313590),(1741,435806883542358030672054009992),(1742,7969961829223346929810),(1743,1121530462130839705),(1744,1139547609419391129),(1745,9150666051479267508390),(1746,132504708554922),(1747,1585329197416046624),(1748,13577348635934797389872),(1749,1090003058869936177),(1750,1085494518957547689),(1751,1085466478122246174),(1752,65289410570967669760229521),(1753,65289410719586457463455889),(1754,26599578134329822517215302),(1755,75263602025642968384438417),(1756,869298093518282912),(1757,9298276032309361516649),(1758,1139540463399272636),(1759,1121528814205984944),(1760,1085497266528665773),(1761,914332989407846546),(1762,139104597450940),(1763,120960373448861),(1764,12214255631),(1765,16911917086),(1766,131953609809974),(1767,106394770104804031305351197),(1768,133606166700233),(1769,8855256872091256086551),(1770,129757540204716),(1771,8560329705972183736487),(1772,963870386016215063),(1773,1116954837042126878),(1774,1288072926217846806),(1775,31133049948876931300982798),(1776,1135039062660710570),(1777,9150675058121249792105),(1778,1116991675178483832),(1779,66498041368780108440174737),(1780,819740354534367366),(1781,1035930174715650106),(1782,124806650757288),(1783,1026919682631073959),(1784,931005871798895159290219675704),(1785,134156727894231),(1786,133605160050823),(1787,123615100178952994481725446),(1788,120959836577949),(1789,9150553451042148909206),(1790,136903225057464),(1791,122407429003676895716900930),(1792,8855274910682846732315),(1793,698140964632444958),(1794,15503171614),(1795,1121521114201645228),(1796,133605092581515),(1797,1589827849979445286),(1798,98967590600782),(1799,126456051646503),(1800,544755279439118145865691332752),(1801,1139547611231748280),(1802,9187564043226314096808),(1803,963872585039691799),(1804,8194885798074592952549514999496733),(1805,8892357563211104788625),(1806,8486186851288941322263),(1807,1139544861982597307),(1808,133606166577325),(1809,2744631),(1810,31131869213115185679745038),(1811,1117019163639873575),(1812,1094500068206264470),(1813,133605092892873),(1814,133606300901530),(1815,4169378535256933785622),(1816,1504245711217672223),(1817,12322888959833657655327),(1818,11437373169657520111647),(1819,411077715929231053555777610326019267510278),(1820,10551803352778528759833),(1821,139103389049005),(1822,1139547061072363632),(1823,1441214007528095776),(1824,15839371434),(1825,11806208974138932191257),(1826,15369650290),(1827,968367938397724810),(1828,1121523315305357481),(1829,2914801757321091604502),(1830,1085470326144606353),(1831,139104597016733),(1832,2914878330610055905297),(1833,16711983320),(1834,1080969476101775532),(1835,594274090083926924079702065292),(1836,1121498023584800846),(1837,12322888959833724805134),(1838,117653515673615),(1839,117655328178257),(1840,117653516066849),(1841,2535600817311252396811032652480546),(1842,1950094376806318105),(1843,14942425704639981224002),(1844,9150404794861318774800),(1845,909820593016225926),(1846,1139547611231740086),(1847,11143175525098584375334),(1848,15053106169082238533698),(1849,1139543212379414673),(1850,4169450600000951689248),(1851,123617129618052973334986786),(1852,14362001423),(1853,11142797247471447105584),(1854,7896048723000072126550),(1855,117653515788303),(1856,105560699969551),(1857,8523422707027896008870),(1858,50180425894264476946820392258879422498),(1859,117570471193471488694116358),(1860,1121530463808970936),(1861,13872514559910437388341),(1862,16174915754),(1863,1121529912375124149),(1864,117570471175457090184601610),(1865,9298239962829606625341),(1866,1139543212379472041),(1867,4169378535259148582944),(1868,97025631923314146025013280),(1869,64684246671374755394920582),(1870,133055269281878),(1871,139104395632733),(1872,2028448957264014187378789700739106),(1873,15237276345301798739990),(1874,2515266397298923036788905084207132),(1875,133055268962363),(1876,9187577559522083152025),(1877,133055269781590),(1878,20605062336577204562979010959798190108),(1879,1139531666568159420),(1880,1139547611231649980),(1881,1139543212178243760),(1882,1085497268072161446),(1883,15052993575241854238749),(1884,1121528814205984849),(1885,3837386676579334406158),(1886,1085497268139008167),(1887,9335137999114659856584),(1888,1121528813870317752),(1889,75264155639664602150125704),(1890,26296534905579585715617823),(1891,309521583258879161472656015392),(1892,37783396393906147640672288),(1893,76472675437228434505547921),(1894,53198971783200660266270860),(1895,96723363809133160428929056),(1896,163425616196627736531044548614),(1897,1089956880120168541),(1898,16240984123),(1899,55617266144289887205113992),(1900,76472675473257231524511897),(1901,139104395690160),(1902,1139547611231264925),(1903,65288783476248604570755222),(1904,62870046285209169762017416),(1905,1504245711217238030),(1906,55616823422429918951276689),(1907,106394327382948462977269792),(1908,85771571175457),(1909,1121529912375025817),(1910,68623707732133345900019043124610875426),(1911,13872496536164938293303),(1912,8154420235271450837128),(1913,13097638688034136662050),(1914,564566249851307184059699069068),(1915,64684505060910222651138134),(1916,1116992768381034553),(1917,74960116241692341310070841),(1918,810742502202245148),(1919,1139514620849135674),(1920,1121498023584800798),(1921,1080962878159519856),(1922,85767141990433),(1923,41210449345230768672792641907717226632),(1924,1121529913448792245),(1925,15168135307),(1926,864776894657339423),(1927,105565599457344),(1928,105565599539264),(1929,1026919682966642856),(1930,837755296490463263),(1931,1116994972370542650),(1932,1139543762806513837),(1933,85767141728287),(1934,1139535513248047272),(1935,12482723855),(1936,106696190047079233931657230),(1937,138548935098401),(1938,16240828446),(1939,1288061931101593622),(1940,1135009372759752872),(1941,16913416251),(1942,16913416378),(1943,102264246001680),(1944,133057082081485),(1945,111611772813446),(1946,1139547609419407541),(1947,76473745668169972097417368),(1948,1080969473886650401),(1949,105563317084191),(1950,10201079841),(1951,76471642491624498616574016),(1952,10470228001),(1953,1139543212379611305),(1954,594267439663663358729603244056),(1955,8855473044873370263623),(1956,136349643120718),(1957,127558852329543),(1958,1135043455740772441),(1959,106697001577757273695576096),(1960,708157923277918343473653874719),(1961,1135043456009175133),(1962,12987642820767112691744),(1963,614090802783267815748219953174),(1964,869295894763380881),(1965,73147133381172415805235314),(1966,626472924476808980763803721880),(1967,31133086873890274568036377),(1968,1139543212044009644),(1969,10552375365456609140758),(1970,9298276039463033053394),(1971,75264524430413293931511944),(1972,133050571571281),(1973,8117288054694580748349),(1974,7121285486749087408273),(1975,124258371461259),(1976,1080994214576455824),(1977,564558995374124356240726499467),(1978,1040455771018895529),(1979,1135006073687965811),(1980,138552827338838),(1981,7121285486749087408281),(1982,163425616196627736531044589574),(1983,1080981568514555993),(1984,963872585039945786),(1985,136349106503695),(1986,133053390389264),(1987,102264782872600),(1988,133053390454808),(1989,15680196381248863199246),(1990,1134992876326101017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ea7c7c3bd07e1 0x262446d4f918b4a 0x23b46a1881e9313 0x25aa6a1c8ef11e6) (w 0x22d24accda912b2 0x146c67e4f938a36 0x3e5628d890299fb 0x22d645a8e1709f9)) (q (w 0x24aa70bc6931249 0x10345bc4f978d26 0x3e6e261854c9f33 0x35c2792cf2510a5) (w 0x22ea7ceccd10d2e 0x22f27cfc91b0d2e 0x3e8e4908fa18d2e 0x3e96491851b11f9))) (q (q (w 0x249c7d3c6971181 0x146c7538f929f53 0x3e4c4604ea79f52 0x3eae4a88ca29f27) (w 0xfc27d6c1c71589 0x116c7ab4faf8572 0x5b45fe4f578986 0x3ece0f88de09f63)) (q (w 0x37ea7dac4951165 0xb7c096864509d2 0x28126fdc4c71922 0x125472d4fb7825a) (w 0x3eee1a58ab89f73 0x1e5c43a879b102a 0x3cec79e88549f7b 0x3efe12182289e77)))) (q (q (q (w 0x64e06781930195 0x3a0614a8e810535 0x25444c38ab10d05 0x15f43ca878d0e9e) (w 0x3f061ea8f2c9563 0x3f0e45781d71031 0x3d3c3bd8d511169 0x12b42ab85790f16)) (q (w 0x1e422d85550aa2 0x22d61ea82dd07a6 0xec7aa8b0f1e89 0x56403c82dd02da) (w 0xf4c1ea8d4f116a 0x25447a78d42916b 0x153c2ab85790f1a 0xb7c26486450c96))) (q (q (w 0x3d3c37e8f50961f 0x5a47aa803b0f2a 0x353c45a8fbd161e 0x3f041ea83d300f2) (w 0x22d61e98f3b05ba 0x15cc19584eb0c89 0x17ac0b68b2d1546 0x38245148a9d0a9a)) (q (w 0x3cec7de84c308b6 0x22d479683d31bf6 0x1a547a6432b87aa 0xcae1ea832b1e2e) (w 0x218a45acd85118d 0x1a7c5614b0f8392 0x3c4446b4b2d8d42 0x36162618d1c9a87))))) (q (q (q (q (w 0x256435286a31585 0x37ee34a8b2d1176 0x4ac621cc4300f1 0x310a7a2c8c307a6) (w 0x3d146c2862b07a6 0xaac3158dfb1186 0xcac7e083d31a86 0x7240354c4387aa)) (q (w 0xf546a18c431b0b 0x310e1ea8d4f07a6 0x144c28d8bdd00f1 0xcac1ea8fc11886) (w 0x1254463432b87a6 0x263c37981b29887 0x37ee15584950152 0x2ae41a58811103e))) (q (q (w 0x37ec4764f45820a 0x3d227a2cf4510c2 0x41429688111bf6 0x15e426c875a9bf7) (w 0x1d1c3c5896b1c32 0x1bcc24d849d12a2 0x3d3e0d78b110dee 0xf82398c12b0e61)) (q (w 0x35bc3bb471b8e36 0x206c42a852d118e 0x37ec7a24777820a 0x1dde08283d30eee) (w 0x154425685571665 0x146c22d8b338aaa 0x4143bb812b00f2 0x18623bbc3d507a6)))) (q (q (q (w 0x57c7904ca5994a 0x231c2bc8839092a 0x15442ab856d1ade 0x1a5c469845b1c52) (w 0x234a6fdc855119a 0x1e47148f218d2e 0x23344578dfb0a36 0x15b45f6883c9bf7)) (q (w 0x22cc22d85510aae 0x16bc1558ca5092a 0x3b5676a88b29e8b 0x116c2a885571966) (w 0x146c03c850b0986 0xaac2d78f450a26 0x15b45108ac29e8b 0x1c5c4764f518aae))) (q (q (w 0x3d442a88f5588a2 0x1a5c48d4fbd8556 0x146c03c850b0986 0x22ec4308fbd0a26) (w 0xf4c3bb8dfb1e8a 0x2f0a3bbc3d50656 0x6fc41c8bc38ada 0x2f0c4184dfb90aa)) (q (w 0x1ddc6fd81d30392 0x28123bbc32b07a6 0x14b403c881b0256 0x234a6fdc5130a36) (w 0x114434b85550992 0x37ec6b788c719ea 0x37ee1e98875115e 0x2e5c7658f3f033d)))))) (q (q (q (q (q (w 0x3cfe466804b009a 0x4404483c90335 0x3cfc0a6835106ae 0x48c0df883901f6) (w 0x6dc79d85f510aa 0xf4c46688751bf6 0xd5e3bb83d50656 0x3ec6fdc1db0299)) (q (w 0x3d16091887a9e7f 0x3ef60f981ef065d 0x2c6c2278143019d 0x3e40268229048a) (w 0x13246a3832f084e 0x23c45658e2905be 0x22cc47587ff0d2e 0x207c7a28fbd0162))) (q (q (w 0xcc41a5848d092a 0xaac55c8cb5194a 0x38a47ce4f458b5e 0x7ec0fe81ff0e62) (w 0x1e47db88151102 0x3d14289851b0a5a 0x324403c488187a6 0x153c7a885130a36)) (q (w 0x1e5c34b891b0992 0xcac1e988811176 0xd5c155877707aa 0x3c942b68c329103) (w 0x74c0e487891062 0xcac3bb83571102 0x16042f7435787aa 0x1cec083834c8eef)))) (q (q (q (w 0x7e437081b100fa 0xbdc15382a30dfa 0x2ac46528b110f2a 0x2314621857d16b2) (w 0x233c2d788731196 0x1e45ee881a85ef 0xbdc289851b0a5a 0xc5434b88d310aa)) (q (w 0x1e217bc8af02b2 0xd36289851b0a16 0x21540df816d1071 0x3c3442a473b85ee) (w 0x1cec43a81691103 0x3d3c40742f785ee 0x208c409881d1022 0x153239dcab90696))) (q (q (w 0x6bc25686f319e6 0x4ac03c803b15c2 0xee1e981050e76 0x1cee58d8fbf0195) (w 0x17bc2a6863f065d 0x1a5c5f688f10aae 0x1ffc39d88b3107a 0xcc424684950076)) (q (w 0x16bc55c8cb5194a 0x1a403b82ab02b2 0xbdc037816d00ea 0xee1ab83d307aa) (w 0x6c4034c0a911d9 0x28841f087470de6 0xaac0ac803b10c2 0xf4c1ea82f702da))))) (q (q (q (q (w 0x3d5c7c4403b86ae 0x1cee082812b1022 0x142c26185870bdd 0x146c29680790e76) (w 0x1dc03a803b0a26 0xee1e983d506ae 0x1d22409c0ed10f5 0x2fb41f0855b1f56)) (q (w 0x236441e8697072e 0x3ef2411c5af1166 0x1274409882302d2 0x329419884950936) (w 0xaac34d85af1572 0x33c47aa88608937 0xaac24d87971ea2 0x3b439888148937))) (q (q (w 0x21c434b87988e63 0x1cc41a680f50986 0x126c28d852d00f2 0xf541ab82f70076) (w 0x20c201dc3d30656 0x5a4418449b82da 0x74c0e4849b0f12 0xf4c1ab82f70076)) (q (w 0x104c477403b87aa 0x15e43c5877b09f6 0x1e47d284ad0aae 0x116c54e85550aa2) (w 0x22f41e986971242 0xbde01d891907aa 0x6c41abc0a911dd 0x126e1f087470de6)))) (q (q (q (w 0x15e4247855b1d41 0x237c443849b12d2 0x1bcc3c583971212 0x347224dc0a90362) (w 0x126c7d2873b15ba 0xf7c5cf8b19068e 0x6c437987470f16 0x21141cb88ef0152)) (q (w 0xbdc0ac816d10c6 0xec45e83d311a2 0x38a403c42f787aa 0x20a444681230826) (w 0x218c6b180af0152 0x15b44778845072e 0x15542a784510aae 0x234434b89210992))) (q (q (w 0x1e6c45e890b07a6 0x1bf403e81b08937 0x15e45f6879519c6 0x15342ef86b88e63) (w 0x8041e587310aae 0xcc41a3832f0452 0x192c330839713aa 0x19243228863108a)) (q (w 0xd3434b892102d2 0x56407980ed01ea 0xbdc3cd80d30936 0x221c1e988d10656) (w 0xf5445e890911be 0x2344587803b1232 0x3a01dc3d30076 0x12ec32242298096))))))) (q (q (q (q (q (q (w 0xcae34b88b285ef 0x22040e981c91061 0x1cc60e487888937 0x1cee46381c910b1) (w 0x2182409c56d0a9d 0x21d2411c8cf0392 0x29940a647318e62 0xb7c62d415182a2)) (q (w 0x125415589bc9103 0x155c2b6884911e6 0x1a5422d892b0aa2 0x26f646a83d51182) (w 0x23cc6d38a0d12e5 0x153c2aa855708a2 0x1f041ea8fa90992 0x24744918901137a))) (q (q (w 0x3ea24dec3d30076 0x3ea2510c3d517fa 0x1f0409683d51c52 0xec48989bd1442) (w 0x396c3b8834e937b 0x104c61f82ab0152 0xc5448088f3092a 0xd3e48e8911111e)) (q (w 0x2a8c082812b1ead 0x130c53e854d07fe 0x5b44338849069e 0x2354491891300ee) (w 0x1bcc3df434f87a6 0x235415583e10e8e 0x219c424839707a6 0x24ac1a787c102d2)))) (q (q (q (w 0xf544608fa90d2a 0x235449189bd02b2 0x219a1a7c3d30076 0x23541a787bf8392) (w 0x32201dc3d30076 0x9f4337434f812a 0x33523e0cf6114ee 0x7c40ff81f314ee)) (q (w 0x2c6c6c8491383ea 0x19f419885ad065e 0x15e43c689510d02 0x1ad435c864b0aae) (w 0x93419749bd8bf2 0x17e46c88a31048a 0x29961978b1b1443 0x2ac653b827d1ec1))) (q (q (w 0x35740c1c6b10305 0xe442ab8ac3053a 0x4ac22d88149637 0x3edc296834d0aaa) (w 0x2056289851b00f2 0xea182c30519d9 0x2e7e1ea85870f82 0x2f7621e844102a5)) (q (w 0x36525f6ce9d1205 0x1e2c4638d6f116a 0x2c6e2ab85791636 0x113a5cfcb9f1f81) (w 0x187a027c5d1009e 0x16b451882c10946 0x19f42058203040e 0x177c32584eb0cea))))) (q (q (q (q (w 0xb7c4a886490c8a 0x116c2bc89130f1a 0x28a42aa88150aae 0xec1e9854f15ca) (w 0x37aa33acb9f07aa 0x13ec5fecd750d2a 0x15e462dc78b0ef6 0x116c28d85510aae)) (q (w 0x1324261891300f2 0xf4c1ea8675095a 0x265233acb9f0076 0x19840828f631b5e) (w 0x1bf43f786b5137a 0x2c6c14e82df13de 0x2eac48987950f16 0x114422d857917ee))) (q (q (w 0x20542ab856d13ea 0xf4c2a78a290aaa 0x2e7c33a83d50bf2 0x18241e548158076) (w 0x18fc1308a650d6a 0x17ac2b681050c72 0x146c4c18b330bce 0x130c489807908b6)) (q (w 0x17e41ea88150992 0xec1e98b9f0cea 0x235c2b088388ceb 0x252e4a58794902b) (w 0x265625685570a99 0x1df43c584fb0af2 0x26f60d886f70de6 0x28a607980f50c91)))) (q (q (q (w 0x1ac78f80a91aa1 0x2ff403589bd1637 0x2c7a4dec0790a36 0x15cc2008c9189ce) (w 0x17ec4de84c30a9a 0x1d40b685eb0bf2 0xf4c1ea891300ee 0x2e7c01d867502b2)) (q (w 0x12dc2328a92937b 0x15f421983f709a2 0x163c33e84fb0af2 0x1bcc4a8877d0f16) (w 0x1ac58d81b10dee 0xbf22c7c64b17fa 0x91c6f68cfb0a92 0x28863308a651442))) (q (q (w 0x288468e858f00f1 0x5c45148645069a 0x34c07980ed01ea 0x56401d83d3137a) (w 0xd365cf862b0cea 0x163e0ec81d70fe1 0xf5433acf21115d 0x72479247f187a6)) (q (w 0x1fc61a683d50fe2 0x15b422d89830a9d 0x26f6457869511ae 0x26f40e48bc300d5) (w 0x48c60049bd8936 0x26f439884c905be 0x3cec01d87f107aa 0x48e1e9834d0936)))))) (q (q (q (q (q (w 0x48c0b681690e61 0x48e1a683d30936 0xd364318fbb1021 0x155217bc65f05ed) (w 0x165430f47f18a0a 0x4b468f49bd8b26 0x11640b985509443 0x261c15589ce88b3)) (q (w 0x29962628a86939f 0x1542549c45b0a99 0x325c0904b9f97d2 0x28bc01682248243) (w 0xb62e185a9089e 0x2752517caad1565 0x2ab635c864b0722 0x368a5e1c1fd1f65))) (q (q (w 0x2f0a5f4c1ef03f6 0xa140494bc383ea 0x272a142c0c9019e 0x170460f4c019a5e) (w 0x32d621d8506992f 0x53c0aa83090205 0x20640e5883699db 0x347e54d889899e7)) (q (w 0x35bc4678e251131 0xc42874d2f90aa 0x2644064d95806a 0x231c0ec87fe9bd7) (w 0x206c0dc885483b3 0x70440741b99072 0x390c08589409d43 0x26c6c7857a9283)))) (q (q (q (w 0x19745a14d8f892e 0x3464369880c9e1b 0x17f46bb46d391ea 0x3c8631386250b9e) (w 0x176a419c4771065 0x20ca7a2c47708fa 0x2ca27a7c47105fa 0x85418f4f518b9e)) (q (w 0x3bc1924f558682 0x2ace7298ab2864b 0x3d5e0e1810b1c5d 0x2b32750c1bd1d41) (w 0x11dc30f4f63883a 0x346c07786489f57 0x27740d74fb38a16 0x3ec092814e9f7b))) (q (q (w 0x3f062fc8baa9f7f 0x3f1642c849510c5 0x2cda7e3c2ab07b9 0x1b3c6b54fc98cb2) (w 0x268c3f34fcb930e 0x3c1446342e385c6 0x262e4c588d09e0b 0x3ce27e6c4d707c5)) (q (w 0x72c4184f39892a 0x6e60dc8ea11022 0x229a51eca3d11e9 0x1fe2750c8290676) (w 0x2d72402c8050432 0xaf46684b5d892e 0x7244294fcf856e 0x4643754fd1915e))))) (q (q (q (q (w 0x2f5c5b84fd38226 0x23bc44e881f03ae 0x26dc6d34fd5918e 0x2d760e38b5c9faf) (w 0x32427bdc3631ef5 0xcf455f4c9189c2 0x246410c88a6957f 0x280e5018da69fb3)) (q (w 0xa5a7edcd351cdd 0x1e427eec2ab1e3e 0x4f40cd4fdf8b5a 0x27764ee8ce69fc3) (w 0x382a55fc219157d 0x91c39f4e0b8b02 0x281e6f68a068e7f 0x21627f1c5cf0c3d))) (q (q (w 0x38fa7f2c8c7144e 0x91c6b84fe7927e 0x33262e78cc89fd3 0x4866ec812110a1) (w 0x268a3f1c7e309f5 0x86452d49a38646 0x3fb615a83169fd7 0x14026e0c5fd1b81)) (q (w 0x104c2804fef93c2 0xd4014844e9fe3 0x21846b988a49fe7 0x20cc2054ff591f6) (w 0x3fe610c8e4a9fef 0x216c44f8e2511f5 0x397672e88009c4b 0x19ca7fdc0990365)))) (q (q (q (w 0x19ce5a18ec10616 0x3ff6292852b0eb9 0x15f27ffc30b06d5 0x83c7a550019372) (w 0x24fc0d850038912 0x73e0af81cf200b 0x23c2803c44d0d1d 0x173463d5009892a)) (q (w 0x122263dc68f0d1a 0xf54173500b8152 0x1292173c68d065e 0x2854529432f88de) (w 0x2e5e5cb81a4a01b 0xf8a807cd370bb1 0x57c0d84e999d32 0x404e6d388f0a023))) (q (q (w 0x21927f4c27b1fd1 0x9e40d950158392 0x339c24a8afc84f3 0xa5280cc8f1202f) (w 0x35452e501b8462 0x6411d44db89b6 0x6c406c805904ea 0x25c0d980b5016e)) (q (w 0x8c4692401985e6 0xa5c06c8061004a 0x27bc0d981b10532 0x1b2202cc2f30dfa) (w 0xa5c06c802500c2 0x258467381b10532 0x2d0a11dc0a90de6 0xa1c57a42758cca)))))))) (q (q (q (q (q (q (q (w 0x8f42de4a5d96d2 0x2bd680d8e848b7b 0x1d3c1f1805907c1 0x4dc06a81ae80b3) (w 0xe6c06440d5820e 0x153c2b384ca9a4b 0x4046924e858ada 0x2a2c6b84d258276)) (q (w 0x2a2e1e083bd031e 0x31c7ac82b91ae1 0x406e09d813d01fe 0x55c80ec35d1ae1) (w 0x69449b82b30572 0x243c80d80c9018e 0x16a44ac891aa03f 0x13a43368b9d0be2))) (q (q (w 0x5bc17483130c96 0x55c4938513199e 0x24846b8835d154a 0x2a2c14e82bf0572) (w 0x6240c8808b0112 0xd8c80e4191908e 0x2240c883f1203b 0xac01c8a8b203e)) (q (w 0x1e640188127006e 0x20ac46980ed02da 0x3cb20c8c8471012 0x3db4545c3f1078a) (w 0x407e0448f6da03a 0x24a447880a903ed 0x144c4af88ff0ada 0x3fc1de87e71bce)))) (q (q (q (w 0xae406189211ae2 0x407480f829d057e 0x219448780890116 0xae476641f7908e) (w 0x66c1e083bd1ae2 0x7de42381f72036 0xae46b880ff1971 0x3d6205dcf6d0176)) (q (w 0x2ec04483c11fc2 0x2024423819103ee 0x70c0e381bf1056 0x405446981b710ca) (w 0x265c7428f2c8177 0x34423b83d10816 0x66c276814501f6 0x2241e08f590342))) (q (q (w 0x2a2a0fbc90f0566 0x3fc6b882b91ef6 0x3d6a545c1f7203a 0x2a2c0a6819b0096) (w 0x35c2545c1f7203a 0x407407f81951f5e 0x30c7c78d709973 0x2a2c65c814d0096)) (q (w 0x202442381f7203a 0x6dc43281c7037e 0x7de05d901511a6 0x6241f880c30299) (w 0x8644ba4a8b831e 0x146c48d8de30826 0xcc47f88f10b52 0xb543cc8d95006a))))) (q (q (q (q (w 0x52406380d100de 0x2484198814501f6 0x24dc06842d5924e 0x1346064cb9829e) (w 0x243c0d28cb91bc7 0xb541cd80d09bcf 0xd9c6f381450202 0xacc04483c11eb2)) (q (w 0xf4c454890f0402 0x62c7728d7085ab 0x6926f3d01d077a 0x35c407f814d1bc6) (w 0x2a2c6f383f10572 0x202442382d5203a 0x6dc48781c7037e 0x7dc05d901511a6))) (q (q (w 0x70c43240bb90ca 0x3cb205dc0bb1056 0x11e42f541f79b8e 0x6740a380d085ab) (w 0x23c26f1c08b028f 0x219453c89210e2e 0x2ec4878a7d08a2 0x7dc27484010a26)) (q (w 0x40242be4de789be 0x3b3624a90009d0b 0x23c456087171241 0x144c05d890f08ae) (w 0x178c35c4ee588a2 0x3b9677288649eb7 0x3db638b861f1241 0x3dee228838f0bc6)))) (q (q (q (w 0x392a7b6c4511ed9 0x22a410c829d023a 0x36b41ea891b0c4e 0x35c47b6860d0bbe) (w 0x11247bd83b70766 0x115c07b840b11e2 0x7dc79684cb0a96 0x219428980bb1dca)) (q (w 0x23fc6f3890f12f2 0x3b9637e81b283ef 0xf8c14e8a371b55 0x13642b14dab8176) (w 0x1a042be857908ca 0x1d243a68951136e 0x2384486834b1b56 0x1a6c28981770176))) (q (q (w 0x379c2058429124e 0x2e74239895f1056 0x136a6d5c1f7121e 0x4dc09c801700b6) (w 0x1bf437389a1035e 0x259c4b187db08ca 0x192c1a1810b0d02 0xf141e986b71152)) (q (w 0x10a44158dab11a6 0x2e74239840b12be 0x2384486890f124e 0x379c28980bb1116) (w 0x305a6d5c1f710ca 0x243c6d58f6d88ae 0xf544544dab83ee 0x21941a58cbf1f1f)))))) (q (q (q (q (q (w 0x234a7d7c2c71056 0x2a47d78fe187a2 0x219428980bb1ef6 0x243c205844912f2) (w 0xd2c76380ae9ef7 0x3dec1c883af11a6 0x257c60b882b124e 0x3cb40b7845711e2)) (q (w 0x243c0fb8dab1252 0x7de6f385130176 0x3a126d5cdf91e59 0x3a164c3874d136e) (w 0x2b0441589210696 0x3b1e289890f12be 0x243c60b89271fc2 0x3ab413c4f7b9ab2))) (q (q (w 0x4740548a27135e 0xaac1ea88a911e2 0x3dec47f83d111a6 0x243c6ac8ac11242) (w 0x1a6c05d888b121a 0x3a941f04ead86de 0x1c843a3829907c6 0x6c44cd86f90de6)) (q (w 0x3ab2752c2ab0152 0x5dc4328dab0776 0x42c80b4ead83ee 0x20ac1e988a911e2) (w 0x17fc2fc895f1242 0x2ec48783c50d72 0x300c6d588650a26 0x249a7bdcde703ee)))) (q (q (q (w 0x3b1e4878c171d8e 0x99476385ff0bd5 0x300c7bd88d31892 0x379c0fb8dab1d5a) (w 0x266a0fbcbc50176 0x2ec2f582531702 0x1a625c0c5f108a2 0x8ec14b81b106f6)) (q (w 0x1f143dd89ef0dfa 0x222c4708b810c2e 0x12225c0c4870176 0x12542be8dab941a) (w 0x195c39682d29bcf 0x1cb61d38e3e8caf 0x57c01380050e09 0x6c480580d902ba))) (q (q (w 0x1e543c586fd0fde 0x23c40548da7092a 0x155c05d888b11c2 0x23c2756c8650d36) (w 0x155c05d8ead1c5e 0x270471a4ead90ca 0xab449c4ec78dee 0x3dee4f8848a9273)) (q (w 0x121a7d7c12311a9 0x3fbc0da4fe18ed6 0x105e2518416a003 0x4056141828901a1) (w 0x35fa80dc9cd10cd 0x226280fc36906c2 0x347a810c81b0222 0x7046a04d1f89ae))))) (q (q (q (q (w 0x4096081814ea047 0x36f2813c7930d11 0x138c53c50299752 0x11440ac8888a057) (w 0x2d02816c54d1a1a 0x2e1c245502f8b82 0x1be43be876f0a02 0x2e1e643811d0dee)) (q (w 0x311a38ec5f90e39 0xdc74d4c478c0e 0x26a4128815702aa 0x3d4415e83690096) (w 0x91c6c84e9b8b9e 0x26dc520857aa063 0x764521874d1483 0x10545f5848d0ffe))) (q (q (w 0x231c706860714ba 0x2d0c3338c4d04ea 0x6c213acec10662 0x27d435b4b43812e) (w 0x40d62fc8dbca067 0x1a2435985cd13e9 0x383430388eb206f 0x29da81ccf511e6a)) (q (w 0x23c434b88b304be 0x383481c86590b0e 0x1c7279acf511e6a 0x9d479a4f5191d6) (w 0x40e62ab857a9e6b 0x1c6c39183911481 0xe6c0ec8e0f052a 0x3f046a6829d091a)))) (q (q (q (w 0x29dc7a882530802 0x7662fc88c711d6 0x7642c38659206d 0x9d479a88eb0bf2) (w 0x2bb42a285ec83b3 0x9347068601134a 0x1964320830106a6 0x216213ac7091426)) (q (w 0x1c7c4e0831f0216 0x94c70782ab052a 0x39642f4881f113a 0x174c594868f0662) (w 0x76447788c71c1a 0x2c244758b851852 0x9d447886971166 0x269412f85e8934b))) (q (q (w 0x9d447886971166 0x42c0e089d8934b 0x39645a48e0c9483 0xaac520881f1b42) (w 0x318444e840b1c1e 0x23bc475885907aa 0x23c434b88b31612 0x231c0ec860104ea)) (q (w 0x383c6c449a5934a 0x180430a8e070f76 0x2bb62c088ed0be2 0x15e4707835b0a4d) (w 0x24ec4db843f0b3a 0x3b743a3874d1e0a 0xe442ab8ded07ba 0x2bb46cb8b470c12))))))) (q (q (q (q (q (q (w 0x160447688c70556 0x9342d683310b0e 0x1c2450986591566 0x76447789a50b0e) (w 0x9d62c28274934b 0xed434485c72065 0x274c5b04aed8cce 0x261c68a874711ce)) (q (w 0xb1c62a833101de 0xf541c7868f113a 0x151442c85c70e76 0x17ac35a89f50a92) (w 0x18041dc825f1872 0x76447788eb118e 0x9d447886971166 0x14747ea4c61934a))) (q (q (w 0x300a79ac81f0aae 0x14027a8c6b90bbe 0x72c3bd8a830c6a 0xeec1ee883d0e8e) (w 0x44479a8f510722 0x231c47782ab11ce 0x227447886971166 0x310420541cb903e)) (q (w 0x16a420681cb0836 0x1a3c33283310482 0x312c59a8caf15aa 0x2bb46308e0d0b92) (w 0x9d447886971166 0x72e47581d9134a 0x2e2213ac1c11281 0x10ec2d249418556)))) (q (q (q (w 0x1ac42f549a59682 0x2d0677c88c695db 0x122a5c4c1c115cd 0x13e63b881b509f2) (w 0x121c0ac845118cd 0x1e2c37e87ef0362 0x2a40e4857b0f2a 0x312e24688f910b6)) (q (w 0x318642d8e5d0361 0xf4479ac3d3003d 0x1e2730ce611192 0x3d460b78f359e6a) (w 0x40de47e84b501a1 0x33c0c48031029d 0x3bda0c4c04101a2 0x2f477a4ef7876e))) (q (q (w 0x1c9c34982d2817b 0xbbc13783a90d86 0x1bcc069874707be 0x6cc5778a270266) (w 0x53c19881050062 0x398443e88f702ae 0x8b40bb836f113e 0x216c00f83d11192)) (q (w 0x155c6fc4ef5812a 0x239c1cd88fd1d2e 0x1cc198824701a2 0x4cc0fd815500fe) (w 0xf444648e6111f2 0x3bd407d8101003e 0x31ca81dc1db0096 0x3b42639c0d1089e))))) (q (q (q (q (w 0x1bcc67381b10226 0xaac4c78961052e 0x31cc246839b11fa 0xda4123824d1202) (w 0xc401a88e702aa 0x3bd4080903b002a 0x398447c88db10fa 0x76c0bb836f113e)) (q (w 0x7c1e888c90096 0x1d72639c09510b6 0x1a043a384d90476 0x308448089f307c6) (w 0x155c47e84b51bc6 0x12342498495091e 0x1e543ed857d0af2 0x236c43e88f700b2))) (q (q (w 0x80c0ed8e6111f2 0x3d4400f83d11192 0x40429f4de38a26 0x14fe1268449029a) (w 0x9440a480bd0c4d 0x3b4602581db0a7e 0x23f476883691ecd 0x239c6f1829d0556)) (q (w 0x12c47c80310066 0x3d4400f83d11192 0x12840684ed1812a 0x4041cd44a18116) (w 0x1f6a05ec1db017a 0x14fc34181051dca 0x27cc05e86270b5a 0x23e42508c211202)))) (q (q (q (w 0xf4402581db1cc2 0x144c04a8f51003e 0x15f205ec85b18e6 0x1e2c34183e30c22) (w 0x1bdc37989510e8e 0x15e42ab8cf88a7f 0x16459687951206 0x21f447b86810556)) (q (w 0x67a596ce6111b6 0xf7c2bc83910aae 0x1f6c3ec874f136e 0x3ec48089f3165a) (w 0x19c04581fb1842 0x23240ed8e6111f2 0x2547a8801f07a2 0x216c6398ed10a26))) (q (q (w 0x38fa596c0bd11fa 0x6843ca83910e9e 0x344246893712d2 0x23e405e88fd165a) (w 0x232402581db1cc2 0x144c7a8801f07a2 0x239a05ec85b18e6 0x31cc05e829d1bc6)) (q (w 0x15f205ec85b012a 0x162596ce611cbe 0x23dc59687951cfe 0x232473088db10fa) (w 0xa7442d801f07a2 0x261c34789f2965b 0x16b4639c8c91cc2 0xaac4c386190662)))))) (q (q (q (q (q (w 0x1e543a788c91cc2 0x12344b4878f1472 0x33e600f83d11192 0x27cc0808f6b07bd) (w 0x24dc2218c210816 0x25a43ca874f19f2 0x33c063848d0116 0x76c73088f9165a)) (q (w 0x7c1e888c90096 0x2cb605e885b1ea2 0x30840cf89f314d1 0x232473088f9126e) (w 0x53c0828ce694d3 0x1e543a786fd14d2 0xe6c4b4810111ce 0x12d425080cf091a))) (q (q (w 0x398447c8b2d11fa 0x2324025820303b6 0x216c7a8801f07a2 0xbbc64c4969817a) (w 0xc7418f802100b6 0x1e5437e87390366 0x67c2ab857b1386 0xf8c1ef839104de)) (q (w 0x16c06f86ea94d3 0x6bc18e831f0042 0x1d1c37989d30366 0x414067848d14d2) (w 0x55c0a78331048e 0x398446d887d11ee 0x76c0bb836f113e 0xf44464804b045a)))) (q (q (q (w 0x2f442d8f51003e 0xf2596c9690a26 0x22c0fd840b0876 0x91c12080c700fe) (w 0x40402581db027a 0x22c55e4c9981f6 0x339a55ec0c704a2 0x31cc47387470de6)) (q (w 0x4cc01b8abd0496 0x23f464c8155020a 0x76c73088f90736 0x216c025801f07a2) (w 0x4044b48513017a 0x113a55ecb2d01f6 0x5540fd840b0072 0x91c125807f0116))) (q (q (w 0x3ec55e80cf0192 0x25a42898b2d0202 0x12c0ed88f9017a 0x25a61988e96817b) (w 0x24dc47e88e702aa 0x102c02680c90736 0xf4403d88c908e2 0x155c4da813304ba)) (q (w 0x66c0d0810101f6 0x3bdc73088f90112 0x76c7a8801f017a 0x15e44a580ce957b) (w 0x252e2ab8513126e 0x28c37986eb035d 0xf8c5138747013a 0x128c62588e6965b))))) (q (q (q (q (w 0xa7415580cf11fa 0x252c0a78105165a 0x236c43e8aa513e6 0x5dc1b78e6111f2) (w 0x67c23f855710b6 0x26d41e888c901a6 0x1bec07f819b00fe 0x2f477b81db1ea2)) (q (w 0x3e2596cabd003e 0x13ac27083130282 0xb5c596804d0816 0x66c23f807f136a) (w 0x2af437d80ff033e 0x7c05e8ef711f2 0x29a207cc1db1ea2 0x1e543a783e3054a))) (q (q (w 0x2a45134a698af6 0x33c14e8abd91ce 0xd744648a69091a 0x236c43e88f70662) (w 0x41442d889f1cc2 0x10404486fb0aae 0x3d440cd819f01f2 0x7c05e8ef703b6)) (q (w 0x23244f9894a94d3 0x2a9453487e707a2 0x66c23f80890df6 0x3bdc73088f9033e) (w 0x76c7a8801f017a 0x239a534c0f90082 0x34942ab88fd1c5e 0x3fc37d80890342)))) (q (q (q (w 0x398447c810514d2 0x7c05e8ef710b6 0x2322534c1db1ea2 0x55447e88e712d2) (w 0x155c49b839b0566 0x2240d080c9018e 0x23e408080ff0df6 0x2322596c1db1cc2)) (q (w 0xcc437d835d1296 0x66c0a6814f0112 0x1045348b2d033e 0x3bdc73088f901f2) (w 0x76c7a8801f017a 0x1a6c7bc82d281f3 0x8bc36183a90e4e 0xf7c18e831f04de))) (q (q (w 0x2a9446489f307c6 0x2e437d83d105d6 0x67c0cd847f0112 0x34c07d89c10e8e) (w 0x39f409986f70de6 0x23dc08280310366 0xdbc44f8e6110fa 0x3bdc42d81db02ee)) (q (w 0x3e404a801f017a 0x8e435083a8845f 0xf8c1ef868304de 0x1e543c6874f12a2) (w 0x2404464857912c6 0x2a941ae85130662 0x1bec0a7814d05d6 0x155c23f80890172))))))))) (q (q (q (q (q (q (q (q (w 0x21f447b819f0336 0x76c0bb836f1cc2 0x3e400f80bd1dee 0x125481b40b9845e) (w 0xe6c47e422f891a 0x16414e82ab01a2 0x239c117857b0f2a 0x236c43e88f70082)) (q (w 0x252e04a8e6111f2 0x1bf40d98fd30361 0x236c43e857b0f2a 0x7c1b7889f1cc2) (w 0x2fc0268ff694d3 0x29a424a822f11fa 0x252c4da805511ce 0x6842ab83d11192))) (q (q (w 0x3ec07f86fb0112 0x2547a880b90202 0x2f477b885b01f2 0x7c47c817703b6) (w 0x100422190248173 0x2fe1838bd4817b 0x3c2207cc0b91041 0xeb437d422f86be)) (q (w 0x307c59a43ab8756 0x1a247ff868e9297 0x29a6148831e936b 0xaac4c380a919b5) (w 0x2cd6019822a965b 0x3a425eac2ab1481 0x216c71281b102ba 0x227c73088db10fa)))) (q (q (q (w 0x2e441f83a30d86 0xccc391882113f6 0xa64505833b0672 0x23dc46482ab139e) (w 0x8642cc8e6110fa 0x39e400f83d1113e 0x282c24f8018983f 0x216c1e888c9139e)) (q (w 0x236c43e88f7003e 0x1c8c4fd86dd1cc2 0x307c40082ad0532 0x6673c889f0432) (w 0x3e260fc3d1003d 0x2af207cc83f0676 0x398441081210676 0x2324155885b113e))) (q (q (w 0x34ec7414abd983e 0x564107825315a2 0x39fc0d88299052e 0x1d1c37989610b0a) (w 0x2af405c883f0e5a 0x23ec47c8e611d3a 0x2324155885b0032 0x155c6d34019983e)) (q (w 0x289a625ce61157b 0x20840908c738676 0x326642d889f1cc2 0x294c2f88451173d) (w 0x1f144738c4b1656 0x39e402c87730f2a 0x398446d887d11ee 0x307c46482ab10b6))))) (q (q (q (q (w 0x6600f80191206 0x15ea5cfc0f705c9 0x20042ab8c4b893e 0x6472e80590f2a) (w 0x21f446d885b11ee 0x307c73088c90556 0x4646fb8c6099b7 0x263c3a1883f0de6)) (q (w 0x1ae429783910776 0xff43ae89030f0a 0x11ac2f886a3086e 0x312c30b861909aa) (w 0x4d466d8fad093e 0x16464c87950f8a 0xaac00c88011cba 0x7c42d8c1f1192))) (q (q (w 0x398446d887d11ee 0xf444644019913e 0x216c09089dc87fb 0x19fa297c89f1cc2) (w 0x25dc3e8859d1cc6 0x35ea3c2c73513a6 0x8e45be498f8c12 0x1a4661086908473)) (q (w 0x23244f9895515e1 0x102a4aac6771cc2 0x269c25a8ae90956 0x1bec2e28e95047e) (w 0x1ad423883b50772 0x2df62fc88f914f2 0x13bc211803902a5 0x39742058ac11932)))) (q (q (q (w 0x12d457485a908de 0x92412389a7053a 0x80c2e28e95047e 0x6447e8b7d11f2) (w 0x2d744004423803e 0x36f40ec8557133a 0x23e41dc8c271872 0x3f02277c5f90b0e)) (q (w 0x336e6de839b0582 0x13bc37d83b50cd6 0x17e447c846f1582 0x16b44ab44ef88a2) (w 0x24044f98957853a 0x13bc5b486250c3e 0x23245be864b0846 0x39842f583d110b6))) (q (q (w 0x23f42fc801f0b0e 0x255c30f44238032 0x27cc66d84ef8c4a 0x398437d86671202) (w 0x13ac32588c911f2 0x23f42fc86b50d72 0x40a42d449578032 0x255c2e28e95047e)) (q (w 0x17e447c83d10702 0x7c12f801911fa 0x35ec49b8c4c96fb 0x269c10185f90d72) (w 0x255a66dc5870b8a 0x255e00f86fb076a 0x108e2c38b7d0845 0xf841f183a701f1)))))) (q (q (q (q (q (w 0x2fb207cc89f1cc2 0x138c68644238846 0x3944400839b0946 0x1ae44648391070e) (w 0x398400f8a7915b6 0x6447e85f911f2 0x363c4004adb84a6 0x2b6c2ab85650736)) (q (w 0x17e42f3845111ce 0x23e47308bed14ee 0x2b6e211801911fa 0x97c12583d112ad) (w 0x2fb453b8023134e 0x7c211801911fa 0x186c348442395b6 0x30ec3338c2908fa))) (q (q (w 0x111c0f280bc92af 0x1b5e36b8eb6817b 0xaa42bd8a630039 0x239c400809b1632) (w 0x1fbc4a886db136e 0x1d2c3a6848d0736 0x20fc27787470e92 0xe441dd86ad07be)) (q (w 0x23e473088db11ee 0x26ec3b1401d8c96 0x155c246839b1002 0x23e473086b909de) (w 0x384a56dc5f909df 0x23f419889f30b9e 0x2df660f84230032 0x197c48089f309dd)))) (q (q (q (w 0x181c6368d970c96 0x6447e889f0772 0x7c60f88c90846 0x18f41c5854e89df) (w 0x24044f98ada8c7b 0x227c32586590cbe 0x2324211801911fa 0x6447e8dc5183e)) (q (w 0x188451b8ebe95b7 0x284c322824709be 0x2fb632c85cf1c26 0x12fc08181e50299) (w 0x71464c81050992 0x12d412488011cba 0x19148188d91053a 0x216c211801911fa))) (q (q (w 0x1bec5be83bb06fe 0x2b6c277801f076a 0x72124cc1f1192 0x2afc47d401d8cbe) (w 0x7412485ad0b8a 0xf7c3a48bed1202 0xdfc37d822d16fa 0x13bc56d8391076a)) (q (w 0x227c7308c1f1192 0x108c00c88fd11f2 0x2d14323401d803e 0x167416385811792) (w 0x1d1c4e9893b0636 0x27cc47d83df0432 0x39842e785c50ba2 0x23f421188f9113e))))) (q (q (q (q (w 0x92646485ad0032 0xb4c106875f0e51 0xc6c18f859d01b6 0x18ac66684ef8432) (w 0x2d12394c93b13a6 0x170c2c28aeb1792 0x1bec13e8d66957f 0x13bc2ce82eb0b02)) (q (w 0x23e455f88fb0432 0x24ec4e985ad0c56 0xdbc7308af10e8e 0x3bdc41f88c91206) (w 0x30841c08e8c957f 0x27cc19d868d1042 0x23241248abf0662 0x7421188f9113e))) (q (q (w 0xe4400f801911fa 0x19fc32884ee8493 0x2afe4a889c1153e 0x3592124cc1f0491) (w 0x39844f9868d0a26 0x20fa56dc01d1206 0x24041d58ef712aa 0x7c47d8a110b8a)) (q (w 0x74481801911fa 0xeae124864b0b5a 0x27cc1ef8abf0e91 0xdbc44f8e611192) (w 0x7448184230c56 0x307c5a2c901003e 0xeae1d583910b5a 0xa0c51f846f062d)))) (q (q (q (w 0x173432d86fb0816 0x23f447c83ab0b9e 0x92418784230032 0x194439487468493) (w 0x227c730895515e2 0x74481842306de 0xc3e46485ad003e 0x1d2439489511d15)) (q (w 0x2e440087630e8e 0x227c730830f107e 0x74481842306de 0xc3e46485ad003e) (w 0x1d3c05c87631001 0x19fc4aa87db107e 0x74481889f1cc2 0x23ea1d5c8c90b5a))) (q (q (w 0x18ac3a48abf0592 0x16c06f81648593 0x1ce40d781b3063a 0x1a8433f87db0dfa) (w 0x3f345788ce10dd2 0x16fa0b2c3df19be 0x19fc02d80210ca2 0x6bc0d9831d063e)) (q (w 0x1d2437989d312a2 0x23dc09081650e8e 0x227c73088db10fa 0x240c211862b06de) (w 0x24042d6801f003a 0x59642d89f31192 0x1a841ef825f0591 0x192c18782d90df6))))))) (q (q (q (q (q (q (w 0x227c73081650756 0x74481842306de 0x16b400f801911fa 0x307c4f988c91202) (w 0x1e143eb84ee82cb 0x2d141d283a10d42 0xf4446489f30432 0x59411685c511f6)) (q (w 0x227c43e88f71202 0x240c211862b06de 0x7c00c88fd003a 0x33841f141658b5a) (w 0xb4c3d487270e9e 0xc7c18d80db09de 0x16046c442c98432 0xf7c12f8d670e8e))) (q (q (w 0x398417583a10df6 0xf8c779820c861f 0x274c4bb87470b3a 0x23dc18782c90e6a) (w 0x8641b78e6110fa 0xc3e22b8df88593 0x2b6c610883f1066 0x23f400f88f90d1a)) (q (w 0x16743d389b70032 0xf6410c83850b02 0xb24198833b1042 0x16b40b285cf1422) (w 0x108c315801d1206 0x7c44f801911fa 0xc5c23d828e8757 0x1bec205825f0bfa)))) (q (q (q (w 0xc5e47c865d0cb6 0x108c18b83ab07f9 0x17342e78249003e 0xc5e00c816511fa) (w 0x94c2f5854b071d 0x16743d489ef052a 0xb646828c690b02 0xccc4f78fda8757)) (q (w 0x167416487a90672 0xdbc43e88f70b02 0xad44648d670432 0xeac37d8f1304ce) (w 0x23e444f8a110432 0x7448184230c56 0xa7412485ad003e 0x23f418b861b0496))) (q (q (w 0x30420b2c1650032 0x59421188fb0b0a 0x1d1c4b08e7b0493 0x80c10382c101f2) (w 0xa7400e8903113e 0x318207ccc1f1192 0xe3c0ac8e5d0da2 0x1d8c21642c99cc2)) (q (w 0x2a7c3a3879f0f62 0x8b438f89611122 0x94c78989810e36 0x21f447b82190592) (w 0x200414e88f91cc2 0x169a164c8fd096a 0x23ec1248585047e 0x282a124c1650846))))) (q (q (q (q (w 0xb241c883179cba 0x23f44818e61096a 0x3e410c88c9053a 0x6400e84230c56) (w 0x227c1248c1f003e 0xb26730831681f3 0xcc434785130af1 0x26dc4c9831b1202)) (q (w 0x1a9c38f87231382 0x386c1648e5d0532 0x86407c82c705b2 0xa7460f88c90492) (w 0x108c47c889f1cc2 0x6447e801d1206 0xc5a07cc165003e 0x86473080b30552))) (q (q (w 0x208419d852e8493 0x200405cc0b911ce 0x20fc1e888c90492 0x12342bd86a70ac2) (w 0x240c73087950c4e 0x7c00c88fd003a 0x227c10c80f902ca 0x2e605c889e8493)) (q (w 0x20041548e5d0531 0x27bc44f82190172 0x196c1cd86268173 0x27cc154868b1002) (w 0xe9c57883e10662 0x398446480b9107e 0x74481842311f2 0x3e40b2801911fa)))) (q (q (q (w 0x7c1e882490e9e 0x189c2c289a4803b 0x59407c801d11f6 0x6600c88fd0846) (w 0x7628a85190eb9 0x7e4558a751149 0xfec2588be1179d 0x1fbc3bd8eed09f6)) (q (w 0x2e6209857d0f16 0x30e02680c3172d 0x5c13782f914bd 0xf8c06a8137046e) (w 0x153a07cc1b30272 0x122a0b2c54d1b86 0xee478142379f32 0x3e41ef4249876a))) (q (q (w 0x4b4097879a81f3 0x230419e88ae84df 0x219405d8c868593 0x181c51842f99152) (w 0xaac14a43178402 0x76656081d8852b 0x13fc28084cf096d 0xff622b8c7e8757)) (q (w 0x17aa211c6cf1655 0x1d1c12987ef17c6 0x1ae41c88e3f1ca2 0x38fc7eb874c8963) (w 0x2a946b844b58aae 0x36fc2c3871c89df 0x14be7e085f9121e 0x20aa367c11d0a01)))))) (q (q (q (q (q (w 0x38e4127810502aa 0x1a3c4238d711e4e 0xf941e283c3077e 0x1b461e988a910ca) (w 0xcc44d0810b14d1 0x16b4618868f1056 0x22a443286130c2e 0x25414646e987a6)) (q (w 0xd944158d711342 0x3234347428d86ce 0x127c404828d07e2 0xf4c45488650dd2) (w 0x38e4423428d8be2 0x20240f081df1056 0x199c374828d093e 0x219435c86b70be2))) (q (q (w 0x1b420efc3d31152 0x6c20efc1df07d2 0x3adc089811908ea 0x299a146cf2702be) (w 0xf821f4c99b06ea 0xdcc1bd8475a00a 0x2ec368c0a907d2 0x1ba647888bf10ca)) (q (w 0x1c767968023053a 0x1f046b88c0913d9 0x234c1f78f1907ce 0x8c4d3824b0e3a) (w 0x55c415471d9e5a 0x155c325831114ae 0x3d844938ded088e 0x36f454b86b90d6a)))) (q (q (q (w 0x3c641f782bb091a 0x2ec487871d0bf2 0xf4c45488bf1e56 0x1ca61f583e707da) (w 0x1d8e2b68ead108d 0x1bf44db828d2025 0x238444587c50f86 0x402430b428d921a)) (q (w 0x20ac0c88a8a8f0b 0x211c53181a5033e 0x1e143de828d12a2 0x19ac188840b0852) (w 0xf6405d890f0c96 0x199c3b189270166 0x33ec2f88f711ae2 0x1d8c35b86b91ab2))) (q (q (w 0xfb414e83d31152 0x64649083eb07ce 0x1bf449c837b0361 0x127c30b87c513de) (w 0xae42f88809012e 0x24843b181910d72 0x2ec14e83e70e52 0x64645f8f2b1e4a)) (q (w 0x42c493852d2031 0x40746b8882b06ca 0x1adc35c830b0c02 0x19c049428d87e2) (w 0x6c450a8b8087cf 0xfb605d80a9092a 0x1d94335c05508a9 0x21fc66c81fb0e53))))) (q (q (q (q (w 0x10ac26a855119e2 0x15f42bd845108c2 0x1dbc3c584870912 0x12540d886f90de6) (w 0x35c40af88f10152 0xf141df83c3108e 0x3c9405d890d11c2 0x1e1645f8f2b0ec6)) (q (w 0x19c42c38c171c91 0x29bc2a884e314e2 0x243c006845b1526 0x7dc72447c38406) (w 0x138c0ba85870ce2 0x15442a68cf118ee 0x2a0447f41f78406 0x6cc64381df020a))) (q (q (w 0x144c37e87390f76 0x121c38b87730fde 0x80c3e181f708a2 0x1adc1e988a90176) (w 0x2a43b187851ab2 0x125445f8f2b1e4a 0x7840ee8e0083bf 0x1eec41581b10c2e)) (q (w 0x1dcc3f7852d0dfa 0x64414684870e2e 0x17c405d83d31152 0x3c9405487630d72) (w 0x248424a88bf1e56 0x784531882a83ef 0xab437b880912a2 0x15440ac83ed0362)))) (q (q (q (w 0x199c49381f708a2 0x1a5405481df1f3a 0xf4c4548191051a 0x1adc32580bb1e4a) (w 0x1d8c3c286b90c02 0x23c445f8f2b1242 0x1d94335817483bf 0x11842b1887f02ee)) (q (w 0x15f42bd842b09aa 0x1dbc3c584870912 0x2a40d886f90de6 0x1544678815911e2) (w 0x1a5405d890d11c2 0x3cac49087631e4a 0x7de0ef848d117e 0x321c082899711fd))) (q (q (w 0x121c3b986fd0366 0x115c25288f10152 0x77c24681f708a2 0xf4c4548f250176) (w 0x161c6508f1c83bf 0x17e47e087c11b7a 0x243c0c881df0a5e 0x40b20c8c8bf1e56)) (q (w 0x29e45c684e30152 0x243c2978fc113ea 0x123447885f90176 0x2ec14e86d083bf) (w 0x6444698f25117e 0x22fc79581df11e2 0x234a0efc71d1e4a 0x234c15581910dd2)))))))) (q (q (q (q (q (w 0x77e0ef89210322 0x1b420fbc31507ad 0xdcc7f3428d8556 0xfb615583e90362) (w 0x14be37e8105035d 0x2f42335cfe10c2d 0x155c7ab46e988de 0x108e2118e3e8e3b)) (q (w 0x36c23b1c04902a5 0x92c4d3478583b6 0xd2c4b347c38046 0x19aa3ebcf891e2e) (w 0x114445984950152 0x17c414e88b914fa 0x2dac335c5f9117a 0x77c34b856d1e4a))) (q (q (w 0x30b2400c56d0d72 0x1ae2410c8b90ada 0x6247c4483f8ada 0x3e1438b81b70386) (w 0x2c8c7928ea70fba 0x12940ac89c508a2 0x13a42a78a7d1166 0x22e42b684e30cca)) (q (w 0x21f62fc88bd080a 0x1ada44fc58718ed 0x2084400883f10fa 0x20060ef86970ada) (w 0x103420989711175 0x3a9c45984951b6a 0x11442ef8ad51d56 0x154425684df0972)))) (q (q (q (w 0x22f445c856d1026 0x10c06848218bf2 0x19ac3ee84a51f0a 0x144c45985f9080a) (w 0x5642b6854b09e2 0x19ae4108f25138a 0x3e240828047029d 0x3a9c0e48b0115c2)) (q (w 0x12e456a883f9d56 0x19ac2a684ad09be 0x62c0c3818f1e4a 0x1ab44108159138a) (w 0x3bfc34d89b10ada 0x137c25c883e8cd7 0x55c7c44821895a 0x192c4ea83310696))) (q (q (w 0xd3c67a44f189e2 0x13c456088bd094a 0x22e43ee8f850086 0x10e0e488b3080a) (w 0x10c2898b231d4d 0x22e453e84511f52 0x61c0c78f251042 0xe440ac89c50316)) (q (w 0x2e1477f869b1362 0x101445c856d0cd6 0x204c27186b28087 0x20042b6866b0086) (w 0x17aa021c1df0d2e 0x102c2ff845704ca 0x22e440083c90086 0x17aa021c1df0d2e))))) (q (q (q (w 0x4bc28882650a96 0x10747c48275112e 0x5641ff88b91ec6 0x222464488bc830f) (w 0x22dc34d8f1f1d4a 0x2e342e988b310de 0x3c940e48401069f 0x10040c38c0308a2)) (q (w 0x5dc4e28f2502b2 0xe442b680431892 0x1a5c77f869b1362 0x5dc1a7418783be) (w 0x15442288eff0802 0x15b402181c9030e 0x77c34b869b1362 0x3c40758152869f))) (q (w 0x30841b489a90996 0x174c20083ff00a2 0xb3c55481b281d7 0xcec3a38a850de6) (w 0x70434b8e430216 0x1e3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,14362787926),(13,1188999232510689289),(14,15052993573043837698114),(15,931005871429744064899861381174),(17,139104395854000),(22,72846304000435343800713398),(29,1117024664419754118),(33,9335142482370503090314),(39,4888595568657767060404891605606545),(43,703177749821700552591606407179),(44,8782530966338704686186579215245326),(52,126450682552335),(53,16912957470),(54,111611974123661),(56,15167774859),(60,117660630597718),(62,14942159955973921456143),(70,62871706577759590912499848),(86,1179791),(87,544986136809275417),(92,18943588246027971313571336192929300503),(93,16241279009),(94,4239521317094072713489885368041616),(95,136904768463029),(97,42041460221606552703925741808837075081),(98,12953460790),(102,72845455256526777952116878),(106,708186330525489717430808944659),(110,465561775529117575319551556915063255744546),(113,1085494517279621265),(114,534854176828936409132123234440),(117,75264561522079068555911321),(120,156543016248890053419431181136566428065817),(124,239478555724302879372056982676053456799775627191435274),(144,117659959230487),(145,1117019163707097209),(163,36558171682005433899783182154179158156),(168,455612715245090992391564951686),(178,990907379225952402),(192,212523165492200682788326650029407069528578917757329434),(193,9335137994166387581104),(195,626470808598203589549626712202),(196,4381515510643743258064598974210183),(198,121508115734677),(200,133053860495474),(201,62871116281940435107168392),(214,299598114081900267279946555406),(220,105563586494497),(226,292764764185214993),(229,1139547609419481166),(231,160950038533970314825782403086),(234,10201727009),(236,76473745654666870870507598),(239,16241868914),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,124804368777350),(251,12886425655),(252,14905419600110310195234),(253,92918531571846),(254,95117554827398),(255,99515601338502),(262,23757471843),(270,10847144912192706764806),(274,100066833784966),(275,126456052383911),(276,68915413320603656676008073),(277,126456052375686),(279,1121529913448865973),(281,139104530301141),(283,100953275899578734174461966),(284,2271889873848535090615370587144226),(285,1022662088029662530511866953759),(292,9335133469124001595504),(300,1085489020795486384),(301,1342104577746755594),(306,102266125508746),(311,8855405529915917942896),(312,100059920646177),(314,2398346975798534291481),(316,1771076599854733115406),(320,1067478468093370536),(322,515044717463179285298995609736),(326,4169319980767008522271),(330,1360149214235279398),(336,1094501717406695558),(353,1121523314298642585),(356,9150449853946866901047),(358,1121528813937164464),(360,11289920813158069854226),(361,11289920815357093109778),(362,114912724074666),(366,136353804386393),(369,4381461043096104420541146531512456),(370,1089971177462849682),(371,75263602214811197378969750),(372,1089973376620322962),(378,562998336295469085),(379,1139544310817661106),(380,10552627581334896435214),(382,13557440685),(384,1139547611231699126),(386,139102986346675),(390,1139544311891157173),(391,120960037904541),(395,9335169526511208628397),(402,102266997989527),(405,12483190862),(407,131955422748872),(422,594257162502703872842423074846),(423,5132048864036483805590540884631578),(426,869296444452053046),(427,131948911779855),(450,1121530463943147702),(460,1134992872366907451),(461,1085492868750647441),(462,7084252354570109820987),(468,2515266397298923014271456770277404),(469,103375628089502813068115986),(499,918828892453724301),(500,19647221500734295821770766),(502,34154552746572828708651022),(503,139104932995265),(510,1026933428405379226),(519,391856603189739542),(522,1121528812594897041),(523,76473745654671270527770769),(524,12027736550504451858438),(529,4169450592853186543648),(530,1035946125889290383),(534,7302553929377092452842147573727270),(543,133606300901577),(554,181424519471114),(556,120960037904523),(561,13245271208861257801798),(564,562998336295403549),(566,1585329197147611168),(570,19647258394216945615585294),(576,626464157735231702525732356240),(588,117657945710681),(589,12886179873),(592,72845344589573134576918664),(596,16107839632),(597,14295900304),(600,42041622560092198666609255962835558414),(602,8153969830772586545184),(603,1522279351851835410),(619,1116992773347090489),(621,16617236399593237087901235419493253126),(631,41377130217061116285878842228112162930),(636,8701861847966236941350088009269262),(651,83571004612638),(659,117657945448526),(663,1950141653927059482),(671,86744892178370621763682336),(681,1121530463943147701),(689,307039356319737415769300418588),(691,7859033637662647066764),(703,1139532213973860380),(705,136355885326525),(707,16242229475),(711,83572547919905),(729,2454431560583041301546289728946210),(732,9150404801458388541468),(733,13282160193960348811304),(734,297137347494716231541116469282),(735,282270278373146871828672757766),(746,1117024664621465800),(747,1117024664621465768),(748,1080992019110232232),(749,74962293209726508034818248),(750,1117024664621220008),(761,12281397278),(762,12886081569),(763,37480722217142522764345388),(772,139104060121269),(774,1135039063399170220),(782,10552357294983006642202),(788,8892393620597372199057),(790,931039112868091513011654033446),(798,1103515514134028467),(807,13872496542212319518776),(810,284361177655804617240852458975203838012993990346285090),(811,307044495029234019142147137554),(822,1135043461982863572),(823,9335169527061702738093),(824,1117027414004367540),(825,76171514204273961841918163),(826,133053793386560),(835,3837386676579871416342),(840,75264635327079107953885337),(844,224308694499386),(846,37783396483986388337492048),(862,14351864145614343323654),(863,36573843362457421347078166),(864,14499438098204019736582),(865,14315123789751604543522),(866,2312442300355490579888528234397714),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,1508763056686546982),(871,12617964804669589348383),(872,2914878330060702744607),(873,1504340823671537738),(874,3318025),(875,9777224770160922476573),(877,3481873),(878,3514641),(879,3547409),(880,14499591230488700059682),(881,132506721067057),(882,3449113),(883,3547417),(884,7564079388915934544008),(885,163425615864559321056148537350),(886,34457485285851971472023562),(887,3416349),(888,3547421),(889,3383583),(893,963869287847886934),(894,3547423),(895,14647165183078376472610),(896,14794739135668052885538),(897,14499591248083033849922),(898,217711624732730),(899,219910647988282),(900,1139547611231617208),(901,3186983),(903,1612380482799722566),(904,3186987),(907,4169360520861242884127),(908,222109671243834),(909,2398346971950981890080),(910,8153969830771915218969),(912,3481903),(914,4169432579003291844622),(915,3186995),(916,213864340357195),(918,11806479219254303653917),(919,1589801458478759958),(920,864771402066083873),(921,36572404367797584891527182),(924,3547447),(925,12885540897),(926,2629947),(927,76473745663680668939722921),(928,13872496542762075086873),(929,292766963208470545),(930,80273610948675),(935,3547457),(936,3187043),(937,34458075653734221088358466),(938,3187015),(939,14647165200672710262850),(940,3252579),(941,14942313105852063088706),(942,15052993570294320398402),(943,3285347),(945,65289410679054060817121415),(946,3187019),(949,3023183),(951,3481935),(952,3514703),(954,3187027),(955,13557383267),(957,3383639),(958,3449175),(960,3514711),(962,65289410557456870878118033),(963,9664323599),(964,80273610948638),(968,4169450606598893985824),(969,1049465171511795922),(971,1035908187906162790),(972,1089951383434608754),(973,1080944184179867760),(976,2941281),(977,2941263),(978,1400676665629884454),(986,6044886001461046055642087851098151),(988,702641815480746012),(991,136347495440417),(992,9335169527061703049402),(993,139104395853993),(996,1121530463271854264),(997,1819518576525467666),(998,157782737469454),(999,4316799350066922192914),(1001,1896081971361808440),(1002,15838961803),(1003,41210976673016114024201959653929074720),(1006,396360199998488593),(1007,391851652568793113),(1008,1116998266677551168),(1009,31435871780660690543067206),(1010,299616552525258930575983132742),(1011,65288783476248604570755208),(1013,3416445),(1014,1026919683100868776),(1015,3383631),(1016,968384983914987671),(1017,85772108693537),(1019,11806208973589243494429),(1025,810742502202146832),(1026,1035927979517337616),(1033,139102315061402),(1034,1135012669683376192),(1041,126456722931745),(1049,132505983885488),(1063,1549697656571709014030),(1078,819735405792378934),(1080,837749804301860922),(1082,864771402066083904),(1083,133605831188693),(1085,80273610948686),(1087,14315123807345938333762),(1088,133605830877331),(1090,133605831123122),(1092,24181431311140196295327758),(1094,23879015370781403396653070),(1096,123617277192009961460531234),(1098,1135006073687965820),(1103,1089997567218368650),(1114,1035945574924869696),(1155,1035926881885814886),(1161,9150679567770338803846),(1174,1639378441399271468),(1175,131954281414705),(1176,1504264403250921542),(1177,196819561537603),(1178,196819561537571),(1179,125359158403281),(1180,1360149212691685393),(1181,3383655),(1182,2941249),(1183,2629919),(1184,4169432579004432842784),(1185,121508719665298),(1186,197365558722574),(1187,1135028616293875868),(1188,1117024659184681049),(1189,9187523510829668024489),(1190,2941215),(1191,1292568830941724704),(1192,3449209),(1193,1445722007819452472),(1195,5132066196709629925988871207002265),(1196,36574286196933771584536624),(1197,1117012018828288152),(1198,133606233923782),(1199,1026940026482163865),(1200,3383599),(1201,4464634533977927385120),(1202,36574175471417936736157721),(1204,6825804264613263974432),(1205,13872496542763753201752),(1206,2892063),(1207,138546786852879),(1209,12322934004626561294410),(1210,36573843430029008950460454),(1211,3481959),(1212,1026940026280878283),(1213,849303339624973870246088081440),(1214,111526358554691710335696904),(1215,307042076661049923723839471650),(1216,1360143716006101034),(1217,9335147008512400974026),(1218,8744526868602383892494),(1219,1441214007528063008),(1220,188030850195478),(1221,8855301932278463569979),(1222,1040450275608043655),(1223,9335169527061367193785),(1224,1094477525801844870),(1225,11437526296992653131814),(1226,13556752467),(1227,118211527385238),(1228,8892375605098747134086),(1229,1771076599854733148174),(1230,1085497268072161425),(1231,112713499369645),(1232,1288059732078305294),(1233,102266997989522),(1234,1044962122311319761),(1235,139104396050640),(1236,1121523864993988761),(1237,1139547611231568050),(1238,139104396001482),(1239,19647258394216945615552526),(1240,851266649557827642),(1241,1121530463808848073),(1242,75264192533143952200892568),(1243,3514721),(1244,2892097),(1245,176477790928928),(1246,16175112400),(1247,2951834876849242325006),(1248,3449143),(1249,3394561215127013769238),(1250,86322065752122),(1251,1134987379708313724),(1252,594245071879327059109264850984),(1253,133605160050886),(1254,1139547611097038878),(1255,4169256925423013724174),(1256,1139536612692541596),(1257,3383607),(1258,36574286084320138514333728),(1259,11843201539279130247199),(1260,19647073926779507122053142),(1261,2810167),(1262,23878351220444054044270614),(1263,16980418780),(1264,2810143),(1265,26599578080260235488083990),(1266,3088727),(1267,2547999),(1268,151046518514938761147261861910),(1269,1292563332980850710),(1270,76473708765689469635887285),(1271,3547439),(1272,2810191),(1274,139103523545288),(1275,1117010367546597430),(1276,2892119),(1277,3514655),(1278,7563885732483294199948),(1279,16980418748),(1280,16309330098),(1281,1364652815674892320),(1282,118761685434515),(1283,76473745663674068514472104),(1284,133606502359210),(1285,2398346971950713405454),(1286,2892111),(1287,9298280537558256320614),(1289,1139547611231748312),(1290,2744607),(1291,1139543210634641553),(1292,1040432130444902538),(1293,26599578080260235488075790),(1294,1094504467326804147),(1295,1085473625149415454),(1296,1035946124077326470),(1297,8929061886975671803965),(1298,13208413754460270542886),(1299,19647110820264355939139598),(1300,133605830647955),(1301,1771058585456223633422),(1302,1094498968695120058),(1303,5111783787408652626005326196048072),(1305,1035930179346415643),(1306,16711983288),(1307,132505715417264),(1308,3481969),(1309,1914091971019407408),(1310,1134992873239355453),(1311,13557538989),(1312,2398324453952576544793),(1313,1441187618644819985),(1314,10335445067),(1315,15503081502),(1316,6494024117452704669832),(1317,13208332681419566997559),(1318,972895731307823254),(1319,1116998273120780461),(1320,864792845160382608),(1321,1504264403250921486),(1322,68916704763853643288092822),(1324,65289669010057027776749704),(1325,2029367051181713702926),(1326,1121528813870252205),(1328,1693488165703065656),(1329,1693419988129865753),(1330,120960708993171),(1331,2398346971950981840910),(1333,1116976274834137143),(1334,1612345298024710199),(1336,15167873163),(1337,307043587818360484003345612858),(1339,139104396001450),(1340,139104597450972),(1341,864757652734271518),(1342,1139536064144818376),(1343,118211057508499),(1345,34154552728568325870919702),(1346,19647258430258388293386262),(1347,120960373448851),(1348,139104060407989),(1349,3914960663802055172129359112839309),(1350,7464719092241632526356994136080416),(1351,1085497268072218825),(1352,16107307089),(1353,14765670539),(1354,108208048433055081740124230),(1355,1139536064614637756),(1356,131951059542065),(1357,1116998270905163831),(1358,133605092835482),(1359,3449191),(1360,118211594215559),(1361,8412710711340798935190),(1363,7084401006900703273116),(1364,1602473784304346536324238242103311),(1365,7121262966551994310710),(1366,5132056291677862923232846442594336),(1367,15237406969485557424159),(1368,1139543212044034234),(1369,9187577558973267247304),(1370,14094393483),(1371,2028404386284037923462673126735878),(1372,36574175471422335386845216),(1373,58337054090517623562469515),(1374,1585388572453232672),(1376,1139543212178481356),(1377,3394597262067920928800),(1378,1585329197147226129),(1379,1099011914909311159),(1380,133605160050838),(1381,16980222106),(1382,8412683683694915035271),(1383,596758433233301074223644999712),(1384,133605831123098),(1385,1585317652208025625),(1386,136905573990569),(1387,118211594494102),(1388,819734300642762767),(1390,1080982122230399088),(1391,1292581477406097430),(1392,26599578134303431016529942),(1393,10552357294983006642198),(1394,14094540954),(1395,10551929440923711389721),(1396,127007620407462),(1397,134156727935186),(1398,1139532215317143722),(1399,16926990841650492131688462),(1400,11806479192865420607517),(1401,1085497268139204777),(1402,50180425894265383714990096123265630242),(1403,3247018814125625311254),(1404,119311374590104),(1405,710650428004830577800832614425),(1406,157785824821280),(1407,3246987262537337356302),(1408,26599578134303431016529945),(1409,10551803340134145040406),(1410,1040449725516931207),(1411,1026938926702100680),(1412,16980394189),(1413,3246987288378746650656),(1414,1292563883072307222),(1415,131948912058401),(1416,3246987262537337356310),(1417,1657386792527921231),(1418,26599578080272879938953242),(1419,1292568831210225696),(1420,1585333594590093344),(1421,16912957455),(1422,55616491349509745386070151),(1423,1035946675981140168),(1424,133606166577322),(1425,118761685926023),(1426,100063142092854),(1427,100954161410866409458188302),(1428,1121523865061089449),(1429,1657386792527716417),(1430,34155069282441685218099231),(1431,10551929453568162258970),(1432,13208413754460270772294),(1433,7453178208505624264726),(1434,126456052375695),(1435,1121530463943188665),(1436,1121529912039489715),(1437,1121523315976364201),(1438,1121529913046130869),(1439,1094502268303753416),(1440,1116998272918601785),(1441,1288047087694594065),(1443,1139547611231781084),(1444,1121515067961442473),(1445,1121529911972389045),(1446,3394592766715301666838),(1447,14765670605),(1448,133604756594787),(1449,9298276039463033012434),(1450,129755929600139),(1451,500916249596007452038377671161135122415682),(1452,4464634540574997348384),(1453,3394561240968422752270),(1454,414374601393692689),(1455,1121530461929537689),(1456,11437373169657520209951),(1457,73752592536779443454320793),(1458,9298280542513911234761),(1459,125358554308808),(1460,1121528814205984976),(1462,36574286084320138514137113),(1463,1504311682318065678),(1464,11806425149669825052697),(1465,1139544860908806301),(1466,1135039062661112010),(1467,9298253519815964197066),(1468,118761685827607),(1469,2434166482744992868098160277864488),(1471,2535581007851665260734022372622370),(1472,454657455815683437283889266777980034867214),(1473,14764564507),(1474,9335174027361922941128),(1475,544719914337044784998907109390),(1476,10551929459065653248025),(1477,139104395952309),(1478,9335169527061367455956),(1479,118211594018951),(1480,3394597262067920928797),(1481,827042477460455760500823244872),(1482,931039717331005828323848421448),(1484,1139540462862213293),(1485,70427898814747242860322966),(1486,9335169527061367455961),(1487,1089987120515678387),(1488,1085494518957547718),(1489,1085494518957662409),(1490,1121529913381937353),(1491,1094507216106086601),(1492,132506990485703),(1493,132506990485680),(1494,74054676273597726984421512),(1495,2908499),(1496,1085495067505336465),(1497,76171477315283916290687186),(1498,133606502359242),(1499,931043344219167655751412547668),(1500,1139544311555875029),(1501,1139544311555596466),(1502,5132066196407472442726687203328169),(1503,8296332496021207130562548075782162),(1504,103375628089503363965288518),(1505,1135039057291722886),(1506,14765236363),(1507,133606233923655),(1508,16175087821),(1509,8412584596254762442891),(1510,968389381894381703),(1513,118761685434439),(1514,4169256924873257902105),(1515,176477790994464),(1516,3394597262067920994336),(1517,103916332474506),(1518,7416487435122425118868),(1519,14765482123),(1521,1504313881341321230),(1522,124258371199115),(1523,127008761258150),(1524,74962256293718157952106630),(1525,1121528813870096557),(1527,1085481872358776937),(1528,118211594469399),(1529,118211593429015),(1530,1040450275608019079),(1531,1139543211306008777),(1532,139104395927753),(1533,11437508310082001494038),(1534,1135033562417520711),(1535,1139544311555645621),(1536,73450766964290252902662348),(1537,1089992070465749194),(1538,9298240001318688735419),(1539,14765211723),(1541,1139543212379734217),(1542,125359158263965),(1543,6774572421017909044438524787998786),(1544,1044962122311057576),(1545,1121529914053157080),(1546,1049431081818857606),(1547,1121521666105204940),(1548,1017926229285093531),(1549,1040450275608289415),(1550,1139544311152943261),(1552,1121521666105114777),(1553,76171514204269013838307544),(1554,623997044361412295409798979800),(1555,1139547061408456877),(1556,1139547610761617589),(1557,15167996043),(1559,1062960575217500315),(1560,1121523865061171353),(1561,133605428011155),(1562,1139540462862344349),(1563,1139547610493149365),(1564,139102986395821),(1565,1139547609687875765),(1566,129757540229307),(1567,391857152744218649),(1568,16980222139),(1569,105560700231744),(1570,134706416558269),(1571,1139543211641249949),(1572,139102986281117),(1573,1585329197415661585),(1574,1139547611097399465),(1575,65288746528717261354746001),(1576,75263602025646816876478609),(1577,864788446711185552),(1578,1103514961828012178),(1579,9187577548526832779416),(1580,10551785325185745502233),(1581,106697001775934349064724562),(1582,9335174031210750705864),(1583,1121514518809747640),(1585,9335174031210213744855),(1586,53199119357155448965939336),(1587,1026935627563204762),(1588,1121529911972421813),(1589,136904768684089),(1591,13097638680886774136866),(1592,1085495067505139857),(1593,160948829608150700196339302414),(1594,136904567341208),(1595,124258371453066),(1596,139102516641946),(1597,75264524628593670587252920),(1598,1134992876326101023),(1599,1026931779137937562),(1600,1139547061341593814),(1601,64383048328715367900954771),(1602,123616834470152191827386402),(1603,10551929453568162258958),(1605,100066833784975),(1607,1026942225639629000),(1608,1035949424760234184),(1609,1121529913046376658),(1610,133604220297363),(1611,9187564043226314383574),(1613,1085495067505270953),(1614,136354006221005),(1615,851282596369686674),(1617,62476231120297846563851675032787419202),(1618,4169432583403485921312),(1619,4169450606598625550368),(1620,133053121257526),(1621,9335169527061703000269),(1622,1121523865060974745),(1623,1121523315305160857),(1624,132506319282349),(1625,4169432585602442068000),(1626,972895731106586825),(1627,13577348635934461657136),(1628,37887480728195765903539943364824760456),(1629,1139547609419415733),(1630,76473745668182069678473425),(1631,16926990841650492131713038),(1632,1139544311153000629),(1633,1139544312226742453),(1634,1085495068377874637),(1635,72846340947973834312122568),(1636,1121528812863496361),(1637,76473745654662473696542925),(1639,1117024664621359281),(1640,837768498281513018),(1641,116009685147786),(1642,9298276039463032750258),(1643,102266796220470),(1644,102265051635847),(1645,76473487400249840480256169),(1646,123615100291544634567647238),(1647,11806479223652350337056),(1648,14315123796898967068706),(1649,14905419607257672720418),(1650,819754099772031030),(1651,1288072926284996630),(1652,133605831155925),(1653,133606166700245),(1654,534854175943384603354314457224),(1655,1544783056068943903),(1656,14765605011),(1657,6862891440529069260833),(1658,4169360520861242884110),(1659,100059182276633),(1661,139102986313901),(1662,15532703509397612847191),(1663,15168282794),(1664,8966158076695654613196),(1665,73450582312183234219262006),(1667,1139543210836074669),(1668,10335526995),(1669,10470162465),(1670,1139536064144801946),(1671,76473302842714567560478874),(1672,972895730300936330),(1673,114912589840528),(1674,8523422700980447428758),(1675,98416425255046),(1676,138548129792081),(1677,8966135548799832473746),(1678,1035946125889290374),(1679,1116998272919207993),(1680,133605831139506),(1681,133605831139509),(1683,8966135551548611543186),(1684,1040455772025569414),(1685,139103052611612),(1686,1026938926634582166),(1687,69520318997255801788432406),(1688,1080966174814453809),(1689,15369437304),(1690,11031603344631304355874),(1691,128107534688406),(1692,1445686270402904102),(1693,124258572648602),(1694,1040455773099180175),(1695,1040450275608436886),(1696,10551929466762301792281),(1697,138551351525440),(1698,1089992620221554834),(1699,9335147001364501561498),(1700,13208337187767973437495),(1701,1121528813870399654),(1702,1121528814205796553),(1703,138554572750960),(1704,16912072763),(1705,138551350526011),(1706,1179663),(1707,138548129259536),(1708,139102986543292),(1709,12617969311018801094687),(1710,16175112368),(1711,133605428256915),(1712,102265051004955),(1713,1080966175620202523),(1714,1585335794216992797),(1716,105560700207153),(1717,1657430223572795496),(1718,62871226962395530910769183),(1719,12885426191),(1720,1089970077414260850),(1721,26296202859679909463449614),(1722,1135033558256771143),(1723,98967590600734),(1724,126449676247070),(1725,9335169527061367193780),(1726,864790096045736000),(1727,1026919682631098536),(1728,1040455773099180166),(1729,133606166544550),(1730,138550947880993),(1731,133606233923750),(1733,65289410570967669760229511),(1734,139103388934314),(1735,414374601393700881),(1736,139104396050608),(1737,8966153565944704819334),(1738,118761685377159),(1739,1139547611231781052),(1740,819711762869313590),(1741,435806883542358030672054009992),(1742,7969961829223346929810),(1743,1121530462130839705),(1744,1139547609419391129),(1745,9150666051479267508390),(1746,132504708554922),(1747,1585329197416046624),(1748,13577348635934797389872),(1749,1589814654229069838),(1750,1085494518957547689),(1751,1085466478122246174),(1753,65289410719586457463455889),(1754,26599578134329822517215302),(1755,75263602025642968384438417),(1756,869298093518282912),(1757,9298276032309361516649),(1758,1139540463399272636),(1759,1121528814205984944),(1760,132505111445677),(1762,139104597450940),(1763,120960373448861),(1764,12214255631),(1765,16911917086),(1766,131953609809974),(1767,106394770104804031305351197),(1768,133606166700233),(1769,8855256872091256086551),(1770,129757540204716),(1771,8560329705972183736487),(1772,963870386016215063),(1773,1116954837042126878),(1774,1288072926217846806),(1775,31133049948876931300982798),(1776,1135039062660710570),(1778,1116991675178483832),(1779,4169360520860974448654),(1780,819740354534367366),(1781,9297807599670978142223),(1782,124806650757288),(1783,1026919682631073959),(1784,931005871798895159290219675704),(1785,134156727894231),(1786,133605160050823),(1787,123615100178952994481725446),(1788,120959836577949),(1789,55616380669045303128760456),(1790,136903225057464),(1791,122407429003676895716900930),(1793,698140964632444958),(1794,15503171614),(1795,1121521114201645228),(1796,133605092581515),(1797,1589895470011703334),(1798,98967590600782),(1799,126456051646503),(1800,544755279439118145865691332752),(1801,1139547611231748280),(1802,9187564043226314096808),(1803,138554572169328),(1804,8194885798074592952549514999496733),(1805,8892357563211104788625),(1806,8486186851288941322263),(1807,1139544861982597307),(1808,133606166577325),(1809,2744631),(1811,1117019163639873575),(1812,1094500068206264470),(1813,133605092892873),(1814,133606300901530),(1815,4169378535256933785622),(1816,1504245711217672223),(1817,12322888959833657655327),(1818,11437373169657520111647),(1819,411077715929231053555777610326019267510278),(1821,139103389049005),(1822,1139547061072363632),(1823,1441214007528095776),(1824,15839371434),(1825,11806208974138932191257),(1826,15369650290),(1827,968367938397724810),(1829,2914801757321091604502),(1830,1085470326144606353),(1831,139104597016733),(1833,16711983320),(1834,1080969476101775532),(1835,594274090083926924079702065292),(1836,1121498023584800846),(1837,12322888959833724805134),(1840,14362001441),(1842,1950094376806318105),(1843,14942425704639981224002),(1844,9150404794861318774800),(1845,909820593016225926),(1846,1139547611231740086),(1847,11143175525098584375334),(1848,15053106169082238533698),(1849,1139543212379414673),(1850,4169450600000951689248),(1851,123617129618052973334986786),(1856,1360192648165802022),(1858,73144218453289011614515232),(1859,117570471193471488694116358),(1860,1121530463808970936),(1862,16174915754),(1863,1121529912375124149),(1864,117570471175457090184601610),(1865,9298239962829606625341),(1866,1139543212379472041),(1867,4169378535259148582944),(1868,626454483561248791036602744864),(1869,616566985314505794458559389841),(1871,139104395632733),(1872,8855256894083166642233),(1873,15237276345301798739990),(1875,1117025762857664601),(1876,9187577559522083152025),(1877,133055269781590),(1879,1139531666568159420),(1880,1139547611231649980),(1881,1139543212178243760),(1882,1085497268072161446),(1883,15052993575241854238749),(1884,1121528814205984849),(1885,3837386676579334406158),(1886,1085497268139008167),(1888,1121528813870317752),(1889,75264155639664602150125704),(1890,26296534905579585715617823),(1891,10588822942266880737311),(1892,37783396393906147640672288),(1893,76472675437228434505547921),(1894,1445717608699125792),(1895,96723363809133160428929056),(1897,1089956880120168541),(1898,16241868878),(1899,55617266144289887205113992),(1900,76472675473257231524511897),(1901,139104395690160),(1902,1139547611231264925),(1903,65288783476248604570755222),(1904,62870046285209169762017416),(1905,1504245711217238030),(1906,1950076232918024206),(1907,106394327382948462977269792),(1908,85771571175457),(1909,1121529912375025817),(1910,68623707732133345900019043124610875426),(1911,13872496536164938293303),(1912,8154420235271450837128),(1913,13097638688034136662050),(1916,1116992768381034553),(1917,74960116241692341310070841),(1918,810742502202245148),(1919,1139514620849135674),(1920,1121498023584800798),(1921,1080962878159519856),(1922,105563585888289),(1923,41210449345230768672792641907717226632),(1925,15168135307),(1926,9187573055923462799541),(1927,105565599457344),(1928,105565599539264),(1929,1026919682966642856),(1930,837755296490463263),(1931,1116994972370542650),(1932,1139543762806513837),(1933,85767141728287),(1934,1139535513248047272),(1935,12482723855),(1936,9187564030578843320350),(1937,138548935098401),(1938,16241868830),(1939,1288061931101593622),(1940,1135009372759752872),(1941,16913416251),(1942,16913416378),(1943,102264246001680),(1944,133057082081485),(1945,111611772813446),(1946,14362820694),(1947,76473745668169972097417368),(1948,8855301930077360087073),(1949,12886147105),(1950,10201079841),(1951,55616380669045303061651592),(1952,10470228001),(1953,1139543212379611305),(1954,74962293182703810289180872),(1955,8855473044873370263623),(1956,136349643120718),(1957,127558852329543),(1958,1135043455740772441),(1959,132505983885485),(1961,1135043456009175133),(1962,11437526317883373985814),(1963,4169378535258477289497),(1964,869295894763380881),(1965,1139531665628430507),(1966,626472924476808980763803721880),(1967,31133086873890274568036377),(1968,1139543212044009644),(1969,8412683683695116361863),(1970,9298276039463033053394),(1972,133050571571281),(1974,1121521666105204939),(1975,124258371461259),(1977,564558995374124356240726499467),(1978,1040455771018895529),(1979,1135006073687965811),(1980,138552827338838),(1981,1544778107864006670),(1982,163425616196627736531044589574),(1983,1080981568514555993),(1984,963872585039945786),(1985,136349106503695),(1986,133053390389264),(1987,102264782872600),(1988,133053390454808),(1989,15680196381248863199246),(1990,1134992876326101017),(1991,133053457252406),(1992,8560307172581151916090),(1993,1117010367815032890),(1994,1135024762164027481),(1995,138555109081203),(1997,133605428486346),(1998,1089973376486047912),(1999,133056343523430),(2000,131953878524016),(2001,133057014612080),(2002,1117024663345430617),(2003,136351925076083),(2004,136355683713144),(2005,1085497268139434189),(2007,9150620994039631102016),(2008,133605092466827),(2009,73450582442805770187129014),(2010,102262165348410),(2011,118761685704851),(2012,12322934004626561294350),(2013,36574175471422335386648601),(2014,16926990787607296603275286),(2015,65289927079803932852248712),(2016,139104395796656),(2017,864793393237540897),(2018,16106790942),(2019,1441214007528095800),(2020,1139547611231740089),(2021,58032608792108797467754528),(2022,96723215973969593341706272),(2023,8892168412026620747834),(2024,105565598990369),(2026,72542633546340756190068814),(2027,1932106368723574816),(2028,1080990366620844071),(2030,11142671152178029609002),(2031,8596691704486346481696),(2033,1121528814205796521),(2034,58031317285805668635426830),(2036,8929057396574412693618),(2037,3800277004654282457102),(2038,9187564032779745763501),(2039,1292580927314640918),(2040,12618036865013211848726),(2041,8560262142083443318919),(2042,569517102317698549896393785358),(2044,31132754688364717290020886),(2045,10551893412126692392977),(2046,15052993573043099418649),(2048,26297162157915291007500302),(2049,100953866267447237009530894),(2051,1121515067961442441),(2053,1504246261309030431),(2054,1292595220764508174),(2055,8855486620552029077654),(2056,10551803340134145040398),(2057,12987597761681094836256),(2058,7674696810111240904840),(2059,4169360520858424303638),(2061,1139543208419590174),(2063,9187505471138766872729),(2064,7084369463005371957271),(2065,10551929466764516384793),(2067,9187577553474769576146),(2069,1139543211641577683),(2070,42041460300844690331594608128813162510),(2071,9187564043226314358984),(2073,1139544861445783740),(2074,1139543212178342076),(2076,193528878202912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f40698aa919e9 0x144c29a8bf90996 0x70407888971652 0x2e342e980eb1f12) (w 0x1a5c43788b11172 0x10c0bb834f0802 0x3bfc34d89b10722 0x154445984511026)) (q (w 0x77c34b856d030e 0x12543eb40f19e4a 0x67c04888b303b6 0x3c940e48fa90346) (w 0x61e3eb8fa88123 0x3c62b680f10d71 0x2c447c281051bf5 0x4a40a941a38fba))) (q (q (w 0x22ca1a7c5131d4e 0xd3c7da80490346 0x2440ac89c50092 0x2461ff8f250392) (w 0x256422485a91175 0xd3c3f38039006e 0xa7406189c51516 0xfc40cf8481034a)) (q (w 0x22e404888af03ba 0x22f42f8856d1892 0x192c0ef86970bf2 0xc2c7d480f10d5a) (w 0x10c20086710622 0x42c80b88b28123 0x30e0e183d3112e 0x30c4578fb5030d)))) (q (q (q (w 0x22f47c481c31e2e 0x192c0ef86970bf2 0x24604880f11e4a 0x22bc061c2ab1d31) (w 0x22f4347833106ca 0x174c34b81c30bf2 0x199c7ce84951f12 0x1ab4048856d1892)) (q (w 0x3c42fc88bd0086 0x3e420c3c1df0d2e 0x300c61f85df0826 0x61c29a843d1d56) (w 0x199c7ce85d3092a 0x2442b684011892 0x10c07885f9117a 0x22cc7c481df0d2e))) (q (q (w 0x61e79281df0d2e 0x174c0c38c211959 0x22e404886671f3a 0x15b40218c4907fe) (w 0x10e72781df0d2e 0x22ca048c3ff1ec5 0xe444d881c90846 0x22f42f8869b0086)) (q (w 0x77c34b80f10bf2 0x94c4df40439e4a 0x369c02c879481e3 0x289a0c3c0a90556) (w 0x2e020d1c33b0216 0x222c05480590ee6 0xc2e05d890d11c2 0x282a188c1c1197d))))) (q (q (q (q (w 0xc421a7c9af0632 0x124422a43118676 0x13c60b3819a8923 0x15f421786d70035) (w 0xa6424480b70af6 0x25843f786db136e 0x125c3a3874b0e9a 0x30e24a80c28037)) (q (w 0x1a1a217c49512c9 0x1244718466b8b5e 0x199c2ff86908923 0x292a348c3611852) (w 0x1b5e10c80a9128a 0x42c36dc33b063d 0x1ea43ed862c8faf 0x1f760f080d08c5b))) (q (q (w 0x200608e8fef190d 0x124c24787530b35 0x1d4e3b789770912 0x20862a889470aa9) (w 0x96241fce5b11e9 0x70c4134259926e 0x1a4c415487d90c2 0x11bc16a48f7905e)) (q (w 0x218c155885485ab 0x23ee653886291f3 0x24064688e9307c1 0x251649282ab11ad) (w 0x38c24a3cd6911dd 0x21824aacce7142a 0x111419749598152 0x6dc06385f4865f)))) (q (q (q (w 0x212c808886892cb 0x1a5448f49679186 0x161451449719176 0x10ce21985bc938b) (w 0x1bfc38687130f69 0x28dc2a0470d8dc2 0x1ed67448ec109d2 0x27ce28e811109fd)) (q (w 0x2322508c0f303e1 0x285642a881b1602 0x1d8e1ad8c210ec5 0x25aa518c1e301a1) (w 0x2eb435a4a378a36 0x54a4c7c98f1af6 0x34e44c34153a00e 0x1004332903294af))) (q (q (w 0x29a628d857894bf 0x162537c51b0af9 0x12e46864a758152 0x18d46ad4a818802) (w 0x104c5c34a8b96c2 0xa062ca8280954b 0x5e443788b10dd5 0x4dc1ba805b002e)) (q (w 0xf7c0d980d50272 0x1e0c3a786fd0dce 0x4340e08ae109fa 0x197c25f8644802f) (w 0x197e409849a82f3 0xfc255fcb830915 0x1ff256dc2b906c6 0x3ba441c88550376)))))) (q (q (q (q (q (w 0x6461e881909603 0x3cea594c6590c81 0x78456d4b45826a 0x2dae2b48caa95b7) (w 0x297a510c0091441 0x7040d14a5f8812 0x9666ae82588347 0x176a204c4091501)) (q (w 0x394c61149bd937a 0x2df64ff8dbc9503 0x3d125c0c4011921 0x6f40e74b8387fe) (w 0x73e2c58238837b 0x7620c4c1db0311 0x81407541d987de 0x8e6105869081d7))) (q (q (w 0x3f2a027c401009d 0x76c74d469187b2 0x2e5e2c88cda970f 0x61a517ce53145d) (w 0x26c00d41878392 0x19561ed86548037 0x48a5d6c9f52059 0x100c04841238cee)) (q (w 0x101e2038b828123 0x1d8a027c4a3009d 0xd844ab4763824e 0x6e0e8801a92af) (w 0x74604b82a908e9 0x11b223ac5391be9 0xd740054b838a26 0x11444984bcf86c6)))) (q (q (q (w 0x137406b865697a3 0x1d0409b831d05e2 0x1b9c29081110686 0x1dec3e887830e72) (w 0xbc64bd84fc81af 0x5a26ec51b12c5 0xed46f640178a42 0x61408145218772)) (q (w 0x61680681b28207 0x73a32bca7b10a1 0x26e4534497b853e 0x2f8642a83df14f7) (w 0x16fa5f6c11d1fe1 0x2d841cf805b0042 0xf7c6438b2f1c6a 0x2d863a786fd0e72))) (q (q (w 0x1abe1c186af0a9d 0x3302604c34312c5 0x37ac4344c1f877e 0x30b605488689847) (w 0x1b3620986cd1cb5 0x318649d8bfd0b35 0x7f2636c51d1615 0x169a644c12f025a)) (q (w 0x369a646c5c51d7a 0x1922506ca53141a 0x2b2263c4c705c2 0xbb42df4c91882a) (w 0x1efe3df88d49933 0x225a650c65710cd 0xcf449142c98592 0x2342656c8a711a2))))) (q (q (q (q (w 0x233c46a881b085e 0xd344334cbf918e 0x24bc4cd434d90c2 0xa2c5a34cc19aaa) (w 0x49479f4ccd9d62 0x33e64af8fbe99b7 0x266a682c10b13b9 0x3d247dd4d2584a6)) (q (w 0x23b4477881f11e6 0xd5e1ab88629a73 0x230a217c343085d 0xe661cc8837074e) (w 0x357626482e10c89 0x15526b3c41309f5 0x17ba6a2c5511a8a 0x2892140c5e70502))) (q (q (w 0x14026b4c4890f46 0x15ea6c4c32113b6 0x3d1c4774db18f16 0x229408e88609b7b) (w 0x3e741b283ca9b87 0x32a444b4de3860e 0x8141048f9c9953 0x408c2f94deb8416)) (q (w 0x77c34b83d3115e 0xf2a2f9c7950dfa 0x2a2403a827d0086 0x15a456585eb0d72) (w 0x37ee79684570bfe 0x144c2f98fc308d9 0x30847c48c171d56 0x77c34b83d31bf6)))) (q (q (q (w 0x37ec56088bd1bd6 0x1a5c6f58f2d07a6 0x2a2c79245f383be 0x1e543c587390ef6) (w 0x3e247e1846d0676 0x2b046108eab117a 0x3cb44578dfb182e 0x77c34b85131bd6)) (q (w 0x3c92545c5f31952 0x3cb41f788bd202e 0x15b45e280429bf7 0x17fc60b40439e5a) (w 0x137c03a8c030bd6 0x380622d854d0aa2 0x17fc35c8bdb0bd5 0x7346fd4bdb88ae))) (q (q (w 0x30847558f890222 0x32a42898deb182e 0x10c41b8a8b0be6 0x2f6a2f9c1df0d2e) (w 0x3cb42f985691c02 0x2f6a2f9ced51bd6 0x17ac2b48acb00ea 0x2a2e22b8f2d0bfe)) (q (w 0x1e4405d86971f85 0x17c42ab8ed51f46 0xd7c2d686b71b8a 0x32ec34483070c12) (w 0x3cb433385f31b42 0x18046f1868c8ccf 0x102c5c2866514be 0x2a2c2f98deb1e5a))))))) (q (q (q (q (q (q (w 0x36347ce4bdb8086 0x3c926c6c5871e5a 0x37ee7c48ca91eae 0x3e8c8078e471912) (w 0x3e12130c2611daa 0x26e04a809b0196 0x32a42bd83d30935 0x1b343f782190f16)) (q (w 0x984755809b1cb6 0x9f413f86b90aae 0x180424a8d8d1e26 0x174c7cf8f9d1daa) (w 0x2f6c2e38445089a 0x10c6f58f2d0b5a 0x3a5a130cfa30cce 0x48480b427f83a6))) (q (q (w 0x3e047928f4107a6 0x20dc13f88af06ce 0x1a3c0ef83310d2e 0x9847d180430be6) (w 0x2d360888b4c8d9b 0x9fe41b827f115d 0x2ec4698a230969 0x12d434b827e896b)) (q (w 0x37ea13fc5570086 0xcc413f83d31862 0x9847d185f30d1e 0x9f435c8ed50aae) (w 0x3cb43338f9d0c02 0x2ba47f980b0896b 0x12c47c24a239916 0x22bc04d80cb03a6)))) (q (q (q (w 0x1ae41e18289092a 0x20dc796860119f6 0x26e02181df0d2e 0x26c258c5570d99) (w 0x3e8c21d841b0882 0x3b546f58a8b170a 0x3cb43338f9d0c02 0x132c25881648137)) (q (w 0x16a41128d110012 0x10c2f98a230136 0x2a2c5c2840104c2 0x17ac76a845b1bd6) (w 0x199c7ce8601096a 0x9fc0b2409b9e5a 0x132c76a8fa30086 0x100404d84270012))) (q (q (w 0x199c7ce8601170a 0x109e6f58a8b1e5a 0x3e242ab84951699 0x109c1e18c310d72) (w 0x9847d185f31d56 0x199c7ce86011daa 0x109e2068ca91e5a 0x3c9439a876f1c61)) (q (w 0x13142858105063e 0x1034213841d03fa 0x37ac5458b850be6 0x17ac76a845b08a2) (w 0x3cb410c8601096a 0x3e7c65486671f3a 0x4a44da44278136 0x131435c81fd0786))))) (q (q (q (q (w 0x12c628785070a8a 0x3b54366c45112e5 0xd9c4c388d29447 0x4443198f890176) (w 0x2a7c18f831b1496 0x1dcc3b6874f0e72 0x109c2588eab1446 0x32a404d8f9f0432)) (q (w 0x116c1308fa30be6 0x180425a85eb1daa 0xcc479686671f3a 0x1ae41c88fc68137) (w 0x9fe33a8f2d04fe 0x3c942c38f4b1c61 0x3b5422883270bd2 0x9fc3a387ef0bd6))) (q (q (w 0x9847d1809b07a6 0x3e7430084b51daa 0x1a3c1988f2d0cce 0x366a04dc2610be6) (w 0x30c76a427f83c6 0x1a5c67940c39e5a 0x3e8a193c0430176 0x8046f183310186)) (q (w 0xd9433a83270086 0x984347809b06d2 0x31ac1f1409b8be6 0x155c2bd87950e9e) (w 0xa747748aa70d72 0x35345d5848d0736 0x19d45c284010b9a 0x199c04d83ef0bf2)))) (q (q (q (w 0x37ac2f98a8b0086 0x2b04509409b9e5a 0x173420183ff0136 0x9862fe8f288187) (w 0x1fbc1f18485118d 0x15ec3ca878b0e9e 0x109e66b88ac864f 0x1e45fe85f5064d)) (q (w 0x187c228848d1c56 0xadc14382fd1412 0xcc41238f291e26 0xa742e684030136) (w 0x163c6a98fc2864f 0x12d604c806a8963 0x396c2448bc712e1 0x15ec3c587ef096a))) (q (q (w 0x26c68c88f50b1f 0xc9c4cc45f3901a 0x2c8c5d28c5f0a0e 0xffc04d84c3182e) (w 0x3ca2333c5cd0806 0x100420a84a318e2 0x125c2c746758b9a 0x17cc34a87fb1166)) (q (w 0x9845d5458f8136 0x3084347832706d2 0x199c03c858f0962 0x19d42e6840307fe) (w 0xc9e6108c3084c3 0x3ecc6648fed1bd9 0x642618c171c56 0xf4c19381d50b1e)))))) (q (q (q (q (q (w 0xffc2ab867504c2 0x30c2e684030802 0x3cec2bc41d58136 0x12b427d877b0f16) (w 0xbfc03c864517fa 0x2cdc289853d0a6a 0x197411786890d16 0x26c2e680c303aa)) (q (w 0x33142b940798aae 0x1a24606893709ce 0xbf2061c20b0cba 0x91c7948209191e) (w 0x26c061868b04b2 0x139c49b8cc68187 0x30e061859703ab 0x196c2b9847d1f55))) (q (q (w 0x30c7298689181a 0x3d3c79440c38136 0x26c32d865d0816 0x98606185cf0b26) (w 0x2f241f58e0707ad 0x1fea193c8331e9e 0x1a540db88af1486 0xdac02986d3029e)) (q (w 0xc9419883eb1c36 0x268c004832305fe 0x149c1b38f048963 0x163e2bd8577090a) (w 0x163c24684b10c49 0x1d1c3c587a70ee2 0x2ff463084510b36 0x3cc2fe80191042)))) (q (q (q (w 0xc8c4d187ed0a16 0x19142c0832505fe 0x102c25f84ed1926 0x16b42ab868d064e) (w 0x17044b88c0d0b9e 0x26c13080c30b26 0x2ff43f1426180f2 0x2b942568f3512e2)) (q (w 0x16041328e0900ea 0x102c17e8bc91d1a 0x144c2738259191e 0x16b42c985c104c2) (w 0x30e03c809b0186 0x9864fa85911be5 0xfbc2b689d113e9 0xf2a03cc0790186))) (q (q (w 0x31d44ff8d3306ce 0x27d4130820b0412 0x30e32c86770ada 0x2fc2ec830d1cd9) (w 0x30c04d42618406 0x26ac17f8dec8187 0x48428042fd9652 0x104c2cd87a70f02)) (q (w 0x210c0e987908647 0x16041918919119e 0xd4c1b081cb0602 0x3cd42568a071d1e) (w 0x16b421f85c705fa 0x1964509870915aa 0x2cca191c4030136 0x3c1444e881f0222))))) (q (q (q (q (w 0x15e479c8576864f 0xfbe3bd878b06a7 0x13f44528111104d 0x151c19383ef1ace) (w 0xbf42568545064f 0x26c101822f186e 0x268a117c0790aae 0xbf64d5855501e6)) (q (w 0x177c17e84ad064d 0x281c1ac83650602 0x112479a8c57045e 0x144c6e8853d0a6a) (w 0x1e42ab86010646 0x30c201809b0cb2 0x15b404d8d970be2 0xbf62b683ca845f))) (q (q (w 0x182404d8a0706ca 0x26dc2bc43238d62 0xf2e2898bd6864f 0xfbe24a80b909fd) (w 0x1dec46788c7116a 0x2314439878b1f92 0xf2c1ef8ad311a2 0x144c198809b0c56)) (q (w 0x1fca1e5c5351e6a 0x206a258c1b7202a 0xf0c25883cb17b2 0x110c22583230792) (w 0x1e42ab85130a7a 0xcc41c880c30806 0x3a5c0e54323845e 0x2b4a1e5c8291036)))) (q (q (q (w 0x163e1ef874d136e 0x72c45a877b07dd 0x233c569851d0f16 0x163c46888c510e6) (w 0x155c31584b10796 0x171c198839100f2 0xf0c1e4844d088a 0x182432c8ad5140e)) (q (w 0x3cd411784030d62 0xc8c50980c3087e 0x1e842cd43cb8136 0x16040e588b51b4e) (w 0x155c46888cf0602 0xfbe04d8a130b5a 0x24646de80950ea5 0x1254065890911be))) (q (q (w 0x15ec28a81cb1522 0x1d2c3a689b70af2 0x155c31583ef07be 0x26c79a8a130b5a) (w 0x6dc80a8b0087df 0x10fc1e5835b07de 0x171c198839100f2 0xf24509844d088a)) (q (w 0x281c1e182890506 0x182432c832315aa 0x26c06184030d62 0x1124384422f845e) (w 0x30c1178e130513 0x1a547c040c38136 0x15e454881db105e 0x3cd40db857b15a6)))))))) (q (q (q (q (q (q (q (w 0x20bc34a8818845f 0x3d641a988c68647 0x2b4c2bb81d71522 0x43403543cb8a3a) (w 0x1e2c3bd84ff07df 0x14742b983cb0963 0x10041ff80790aae 0x171c21f8f3517fa)) (q (w 0x26c3e4865d1e52 0xf2e06183230ba6 0x1b7c02c80b70ff9 0x17d4497857b0f2a) (w 0x116c2f640b79522 0x49c1438f1303fa 0x76c044815501a2 0x1e7436a803f016e))) (q (q (w 0x834109821b1102 0x166c2cf85810b12 0x100c3158933126a 0xfe1e981350852) (w 0x13fc2ba8e5b0e75 0x8bc0aa81050366 0x1bf43b88781136e 0x2c6c01f87a90f4e)) (q (w 0xf4c7948f3500d6 0xffc03c85570ae6 0x113422485ad0802 0x11145fe89710ba6) (w 0x171c061843f1e6a 0xf2c3e4809b0cba 0xbb445b86c4807f 0x14040f4837b01c2)))) (q (q (q (w 0x1e0414d81b50642 0x8d44f786fd0e72 0x167c75d87a90f4e 0x47410c8b1b0d0e) (w 0x1a5445b40b780d6 0x2dc21340e1922a 0x19747948267007e 0x25c479a8bfd0f92)) (q (w 0x16b42e385d3087e 0xfe061809b0c56 0x16042c2859b12e1 0x3f0c0eb8d52816f) (w 0x310c46842138646 0x3cd429a89ca8437 0x26c206895d17fa 0xa1e6a888b2845f))) (q (q (w 0x353a1e5c03f0d1d 0x3cd45a68403892a 0xf2c29e85350646 0xfc11780790aae) (w 0x3cd21e5c0c3050e 0x14d41a983230962 0x1a3c1e985130a7a 0xfc11780790aae)) (q (w 0x30c1e58427050e 0xf2e4b681b0807f 0x2a842d08bfd1e69 0x259a258c971041e) (w 0x3c8c6d387950dfa 0x1a541438d4f1636 0x155c34a8917181a 0x16260618079007e))))) (q (q (q (q (w 0x163e2d882a71965 0x4140ac8e291e69 0x3c7c71781b1190e 0x22e404d83d3084e) (w 0xa1c6d387950dfa 0x61c457459f80d6 0x22c443780e10b3e 0x353c2cfc06b050e)) (q (w 0x17b60df806a8b63 0x22e460688370b62 0x30c03c85570b12 0x2bac5594589807e) (w 0x15cc25f84e709d6 0x245c60680790136 0x15c14d45b18186 0xddc1bc8371156e))) (q (q (w 0x99c18f831b021e 0xc8c44a82190b1e 0xd7c1b38365084e 0x1ce43fb88d707a6) (w 0x1e543a789ef0de2 0x1a5447280e11b4e 0xd9c19140578662 0x74c0e688d706bf)) (q (w 0x2ed44b8828700ae 0x16242d8845708fa 0x155c04d8c0d1096 0x1a5448b80791a9e) (w 0x70c03540578186 0x235a0e6c3670646 0xc8a0e6c1cd1b0a 0x1b1c213810706b6)))) (q (q (q (w 0x270c04f80a51d22 0x7e4361806b0362 0xdd41c983950562 0x239407083df07c6) (w 0x125419886951126 0x369c3ca86fd0e9e 0xc8c7ab806a820f 0x235c1e98367084e)) (q (w 0x1a546a781cd020e 0x15c01f80790aae 0x3cd201fc0c3050e 0x15e2068bfd1396) (w 0x7240e1835f115d 0x1624035859f020f 0xfc03c8d4f0aae 0x1974344403f8186))) (q (q (w 0x1e604d85cd0cea 0x3ca2061c4951179 0xd7e10582050412 0x2b8408381c91aa5) (w 0xd9c1ad8427023a 0x3c8c7ac880c86e3 0x3d643fd458991ae 0x162434a88af106e)) (q (w 0x16260df81c9038e 0x5d22c7cc5b0af9 0x1234241808f010e 0x38841b885890b1e) (w 0x12b467886030136 0xfc2a881590a9a 0x3cd4289806b08ae 0x21e1af8c210a72)))))) (q (q (q (q (q (w 0x396a1b8c5fb1fc5 0x12543bf876f1636 0x2c844b882871ace 0x3cd400382650b13) (w 0x1d42c4426588ae 0xdc46a7826503f6 0x15446788f350136 0xfc22b854d095a)) (q (w 0x99423c8c2e84cb 0xfc0438f290aa2 0x308422b85390a26 0x2dc5e4408786be) (w 0x25dc34585ad0bb2 0x25c45fe8d670efe 0x12b404d865d0406 0xa1c01f84570a9a))) (q (q (w 0x190c59e8b3884cb 0x197429e82650b0a 0x21c1b0854d0136 0x115c28985391e6a) (w 0x21e01f835f1842 0x1aa132c65d0aa5 0x153c1b8c1590fbe 0x33ac5fe84bf0646)) (q (w 0xfc04384f30a82 0x70c7af45418136 0x1fea2c4c06b0aa7 0x144c2c4458f9aae) (w 0x25c404382870646 0x21e04d85411ba2 0x3e6a2a0cc3f00d5 0x26c0438f351eda)))) (q (q (q (w 0x1922043c35f007e 0x153c68b80ed03ea 0x130c591845b0a16 0x17d455245899f36) (w 0xfac25a842700d6 0x2eac347858f0652 0x162479a85cd0cea 0xfae04d803f010e)) (q (w 0x2cbc0e68695020d 0x1a3c194842700d6 0x26c04385891e6a 0x1bf401f854f02b2) (w 0x113c24684850ee6 0xe4043805708a2 0x102c22d81f50056 0x191432d835f08ae))) (q (q (w 0x41e143809b0b0a 0x2dc3d3877112e5 0x353c08380b78b5a 0x11442c48f3507d6) (w 0x25c42ef803f050e 0x1974043858500ae 0x26c322865b0816 0x3cd2083c35f08ae)) (q (w 0x114401f8589016e 0x161402b8971050e 0xc8a05bc09b010e 0x864213835b0a82) (w 0x25cc3b68a9f0b42 0x11442c48f35092a 0x15c4b8803f050e 0x736043809b0d1e))))) (q (q (q (q (w 0x40e024810302a9 0x16142c080b70399 0x324401e40b78136 0x12143b68a9f0962) (w 0x91c24684471e52 0x2ea45d58d4d0d1e 0x41c05b8d4f0b9a 0x191432d865d0816)) (q (w 0xa1c22b845106be 0x116c0fa85df0b02 0x26c043858500ae 0xc8c1098c6c816f) (w 0x18ec4d1868c820f 0x2de043809b016e 0x1e62c780790805 0x21c242848b096a))) (q (q (w 0x41a0e6c28708a2 0x40a083c28708a2 0x40e3b1812706b6 0x3cd4083849700f1) (w 0x26c01f80870b12 0x8ba03cc3d3050e 0x162479a8bfd0b8e 0x41e04d803f010e)) (q (w 0x19740f9810300f2 0x19043248d1b0816 0x21c1af80b71926 0x153c22d84570136) (w 0x1f7c1914079807e 0x1ac0ac85891e6a 0x1e4514858500ae 0x26c043803f0a9e)))) (q (q (q (w 0x2dc1ad8152816f 0x102c07380ed010e 0x1e407986450cb6 0x115c04d803f0a9e) (w 0x2a7c53640b786be 0x25c42c081cd0eda 0x102c514858500ae 0x115c07986450cb6)) (q (w 0x1e405b842706be 0x26c01f80870a9e 0x1df41f7850080f3 0x162479a81cd0eda) (w 0x41c256803f010e 0x26c03c84bf0816 0x2de191835f08ae 0xb9c4b885ad0e1d))) (q (q (w 0x21c1ad82c30d1e 0x109c08e806a81cf 0x2a7c280810501ce 0x2dc0e6876d0efa) (w 0x12b425f840b020e 0x162479a835f00f2 0x115c04d803f010e 0x2de7118e3480f3)) (q (w 0x212a073c3710aa1 0x39a081c8370d2a 0x21c2c48f3500f2 0x39e191809b007e) (w 0x25742e08c1916ed 0x15e2a880570b0a 0x21c073840d00f2 0x15a073c09b007e))))))) (q (q (q (q (q (q (w 0x26c01f8087081a 0x474800405780f2 0x31da083c06b1636 0x21c346415380f2) (w 0xfc03c854d0c72 0x41c21341cd8136 0x54c083c1cd06b6 0x26c04385891e6a)) (q (w 0x15440ac805701ce 0xfc03c854d095a 0x11841fa8c0e82a7 0x2f940a941cd890a) (w 0x41c03c803f0aa2 0x26c04385891e6a 0x12b40ac805701ce 0x1e401f85510a9a))) (q (q (w 0x1e6132828080af 0x28543c18e651021 0x56425684fd15c2 0x15442a68f3b0242) (w 0x3d407989aa810f 0xc042ef808681cf 0xe44198836506b2 0x3cd461085131d62)) (q (w 0x2d1c2ff8ad5182e 0xfc4ef809b0cb2 0x137c2a6408780ae 0x3d7422485df0816) (w 0x308460b80871c26 0x17fc32c89df15aa 0xfc04d8057168e 0x2fc1448260810f)))) (q (q (q (w 0x17e40438a07060e 0x33345a38eb113be 0xfe04d803f00ae 0x13ec6ad8d991b85) (w 0x15e27d8d7909fa 0x21e33083050c89 0x21c3f68ded0c91 0x39c2043c6010b2a)) (q (w 0x26e2bc857d0926 0x142a05fc4310301 0x3cd207acb231c06 0x41e289851b1bea) (w 0x30920a9c0fb09e1 0x18620c0c5c103aa 0x84e2d78e5b0ed6 0x8be209811d0d0d))) (q (q (w 0x23444678cb711a9 0x554184814e84c3 0xa261f380ce84cb 0x231a161c65915a9) (w 0x13e2173c83d072e 0x36f458a430993f6 0x16a4206900a8653 0xd6e1618a0686b3)) (q (w 0x15ea1b2c2ab0c2d 0x28e44db86170d46 0xdc61f1874b0e9a 0xf7c2bd80bf0af1) (w 0x1bbc3a3878b07c2 0xf9e1cb86f50de6 0x2d921f5c0091b25 0x25f430c43ef8c56))))) (q (q (q (q (w 0x2d2201c4370872 0x1b744db8c4b02f6 0xc1c50340b5893e 0x3ac438482c31ca6) (w 0x12ec299850a82f7 0x2647c586f8860f 0x2b0204ccffb092e 0x269c10d443196d6)) (q (w 0x1a0c32685ad11ae 0x123429687db14c6 0x27421a84da8873 0x4e409b831f0042) (w 0x1b9c39c89a1035e 0x15e423284390dfa 0x21cc46288cb0afa 0x860858b450a5a))) (q (q (w 0x298c327807d0f95 0x25444d080d5063a 0x1e3437e86e70e72 0x2d1408580210f2a) (w 0x206c2968873118a 0x8668f889911aa 0x4e6092812910e9 0x10d601187c30581)) (q (w 0x232221cc29d1ad9 0x2bfc72d85131396 0x11260d886f90ede 0x2a258c4c3171d) (w 0x31a46e0818d1b6e 0x15e446a8513007e 0x15542a6855714d2 0xf5401f418d919a)))) (q (q (q (w 0x146c44c88d5096b 0x6342568d671002 0x38cc3ef84511036 0x123410d84970ffa) (w 0x1df43b7878b0892 0x6c437b86f90de6 0x232442a8031012a 0x12c445a88c7119e)) (q (w 0x63601980351b06 0x7422a8f7b1acd 0xfc3f0401d8ed2 0x396c3b6877d1ace) (w 0x33740b1801d091e 0x200444c83d5115e 0x7643988c51196 0x1e2c0d984f50af1))) (q (q (w 0x122c3b987ef0dfa 0x15542a784510aae 0x56400e8449895a 0x215400a8095031a) (w 0x22d446388cf1192 0xcc01a8d830962 0x1dbc55f81b4803b 0x13fc3c1877f0dfa)) (q (w 0x86c64088d6831b 0x1dbc72d8695007e 0x22bc46388c90efe 0x28dc5a88b3089b7) (w 0x235446b8ac111a2 0x308434a87d90f4e 0x153422884570612 0x22bc26d8d67095a)))))) (q (q (q (q (q (w 0x4740d3889907aa 0x23244668513031a 0x69e45a88c7119e 0x313c0c580870d71) (w 0x47425688990a9e 0x6dc28d818d1ace 0x235476e817a810f 0x12b43674087810e)) (q (w 0x23241ea8dc71132 0x21c46b8f110962 0x231c24d88cf1192 0x17d40d3814f116a) (w 0x12c479d81b710aa 0xcc01480351b06 0x21e00e80950062 0x15344c18df91a85))) (q (q (w 0x396c245821b08a2 0x2324043877f0ede 0x22d4463849b119e 0xd46c184b1003a) (w 0x3262043c0950066 0x6d471a8d8900c6 0x155408e8219095a 0x22bc1ea816f1132)) (q (w 0x1dbc245869508a2 0x1e0c3bf86fd0e72 0x54462862b012a 0x3c420c6c4b11192) (w 0x69e2b688d707aa 0x55472d8331016d 0x86427f85130aea 0x6340d38899023a)))) (q (q (q (w 0x22d4043856d11ae 0x6dc24d8f3b118e 0x215425888c9003a 0xa401a8d83119e) (w 0x7604a80310066 0xa6037816910e9 0x1cc043c01d0161 0x2de00e80290aaa)) (q (w 0x86424684390531 0x1344f7876f1cb6 0x17d479d87830efe 0x25408e88010a02) (w 0x12d47d7406780ce 0x231c45a80671132 0x16642798855003a 0x132443a807318fe))) (q (q (w 0x233401480b7095a 0x117c72d4029803a 0x223437c84550ede 0x1da424d815f2022) (w 0x400408a811b0d92 0x215443988c502be 0x126c40040679072 0x19c45783d51132)) (q (w 0x155425688c7116a 0x215404a805500e6 0x21c014859909e6 0x155c53488d480cf) (w 0x11443c58cf1007e 0x22bc808888d0de6 0x25446388b50936 0x20e42cc84f310aa))))) (q (q (q (q (w 0x1bc43a817110ea 0x74014806702b2 0x161403880b08053 0xa600e8029119e) (w 0x21d407789c51c51 0x23342c280711a42 0x19e01488c9003a 0x1bc43a80ed0849)) (q (w 0xa446484c3003a 0x1cc058406780ce 0xa44648067153a 0x33340bd401d803a) (w 0x36fc11f8e148053 0x26142f740679a96 0x93c60a40718bce 0x33ac6e8840a810f))) (q (q (w 0x344c23b854c816f 0x5ee71584c3094e 0x636154809700b1 0x69e48f83a71085) (w 0x3e211fc51b09f5 0xd4476b4309813a 0x10961558ca486a3 0x13ea21cc49916d9)) (q (w 0x3d9459144998ef6 0x113412785dc89b7 0x1d3c35083de89bf 0x15e44b184f18f2a) (w 0x13e6766898689eb 0x150664f85830c89 0x15d62e78c9b0d1d 0x100429884bb163d)))) (q (q (q (w 0x167e65a8b1e8a63 0x24e44cd80b50e45 0x2c3205ac097055a 0xab60858c590686) (w 0x35c20ddc1bb1685 0x75c74245b185d6 0x14b40c888d30696 0x17e45568a788bb3)) (q (w 0x17ce2ab8ec91252 0xe443508dc51251 0x258c05785fd8c96 0x14b42ec89210be6) (w 0x234c41581d70696 0x42c67345d98322 0x42c18489a08be7 0x222c25a88a910ca))) (q (q (w 0x234c0eb890d11c2 0xcec7c743098322 0xfc0c888d30612 0x1e543a786fd0dce) (w 0x64446981d70af2 0x1f5c14883e28613 0x22a4432833b1342 0x1d3c37e873907aa)) (q (w 0xfc0c888d303ae 0x8644ee88f08523 0xcec2e0810b1236 0x15d445489b510ca) (w 0x20ac0c888d307aa 0x180c80989208c07 0xa443ca857b091a 0x75c01f83090a26))))))))) (q (q (q (q (q (q (q (q (w 0x249c0c888d31056 0x15b46fc42918bb2 0x180e1ea81de8613 0x177c4948df91da5) (w 0x17046a58dbf1b22 0x155c10782191236 0x18ee68288648c13 0x1d1c43286f30be5)) (q (w 0x18ec304829d07c6 0x644469833b03ae 0x22a401f88f1124e 0x17644938291096a) (w 0x14ac53946099056 0x11b41b8846b0a4a 0x243447084951656 0x64446982ab03ae))) (q (q (w 0x1d3451c89b711e2 0x18244908b710e96 0xdbc25a88a90676 0x17644938291007e) (w 0x644469882b03ae 0xdc630188a88523 0x61c2ab85610615 0x2434470888b092a)) (q (w 0x23c40c888d30556 0x155c6038a528617 0x2a453a81870ee6 0x211c021816f11e2) (w 0x2434470888b0616 0x64446982ab0176 0x51e0ed81468617 0xd4044804f1ae1)))) (q (q (q (w 0x128406780d10816 0x12860ed890f0082 0x86447f811d109d 0x48c2aa88a9098a) (w 0x246c05d800902e2 0x17662c385ef04a6 0x5541328fe90941 0x351427081db12be)) (q (w 0x243c2aa88210aa2 0x15e2250c2910082 0x1e2c35483df0cf2 0x15841d387eb0e8e) (w 0x6c442386f50de6 0x1e64250815902de 0x17bc2f385f10bb2 0x64446980bb1ede))) (q (q (w 0x161c5e488f10152 0x3cb4494830b1242 0x104c52a88fe8943 0x5642a5888d081a) (w 0x2a414880bb121e 0x24842c38bc91236 0x1e622ecc4510616 0x1826148890f159a)) (q (w 0x182420e8b07163d 0x1e64148890f12be 0x38cc4f88d668c13 0x104c28d84490c77) (w 0x16cc2cd44498152 0x15ec1068523091e 0x1b2c73387510136 0xa946718ce11632))))) (q (q (q (q (w 0x29d43c58cdf053e 0x122c3b987ef0e9e 0x2ec48688e11116 0x16ce054819111a6) (w 0x16ca304c4c50c11 0x1424206848b0f46 0x112447f895f0c12 0x1284228845b0bb2)) (q (w 0xa4405d890f1252 0x2f2448d88f10152 0x112618589210b0e 0x26f422683b5131d) (w 0x269c3e08a771e26 0x8c3e18ac10bf2 0x19dc148890f0892 0xc2c49085871792))) (q (q (w 0xa7412982788893 0x13fa226c02314ee 0x1e62250c4130a36 0x23fc09481251e16) (w 0x1df42268f2d0942 0x11240828ce70dee 0x2ec148891b0b0e 0x23c4054830b1242)) (q (w 0xa7c0e7867e8893 0xf7c1f185fd05de 0x2484445833d15de 0x11242cc80a90616) (w 0x2c643a386f712a2 0x23c467386f30f16 0xdc40c888d30176 0x13d21b8c10505df)))) (q (q (q (w 0x3a32226c33d1d92 0x106c3cc840b04c6 0x143c5fa84c50972 0x3cb422685130a16) (w 0x234c05d890f1252 0x22a408e88ff0322 0xc2c49083710c06 0x27b2177c44905de)) (q (w 0x35c454781df076a 0x8c3e185f9056e 0xc2c490844905de 0x159481541df8cee) (w 0x2f8c6a242ef975a 0x2bfc3c581590fde 0x130447f851b0afa 0xe6c24680bb0972))) (q (q (w 0x77c47880a9121e 0x2d6a1b8c30b1242 0x15542a784510aae 0x1bcc2b08db08893) (w 0x5640b781b1108e 0x24a479683710892 0x128c47880a905de 0x243c0ef848d0736)) (q (w 0x77e18589210176 0x11443c590390a99 0x5640d888890de6 0x156c53942ef8892) (w 0xdc648688e10ac2 0x1f0c15b89571ae1 0xf82226c90f0046 0x15e41d38af1017e)))))) (q (q (q (q (q (w 0x1bbc3a3878b06e2 0x6c442386f50de6 0x2384445815902de 0x64446980bb121a) (w 0x1234226892906de 0x24840ef8927007e 0x338a05fc2910616 0x282c3ad8ea90b62)) (q (w 0x15cc1d384cd09d6 0x2434470888b108e 0x24a40c888d30176 0xdc648782911842) (w 0x30345c3804d09dd 0x864658837103b6 0x3084612891b0b0e 0x113405f854f15ca))) (q (q (w 0xbbc246848f0926 0x22a405d890f0152 0x249c148803f07aa 0x23c4185892103be) (w 0x19cc798840a817f 0x23fc29c84b916ca 0x19ca1b8c927121e 0x1df448d8d5b0a26)) (q (w 0xbe440086f70826 0xf5445480bb06e2 0x77c4938291007e 0x2fc256830b1242) (w 0x113205fc8f10152 0xfc05f85f9082e 0xc2c49081df124e 0x37fa05fc291121e)))) (q (q (q (w 0x15ec38c842b09aa 0x1e5477184890afa 0x1a6c478818d0ee6 0x2ec48688e11116) (w 0x202404b819111a6 0x3df20efc48d017e 0x26bc0e88a67004a 0x15ec2b086a71416)) (q (w 0x25c154818d0f2a 0xdbc0ef8929004b 0x2ec48688e11116 0x2fc404819111a6) (w 0x10c42341d1891a 0xaa40e888bf037a 0x202404b819111a6 0x9b405a41bd817e))) (q (q (w 0x1a8c23585f70ac6 0x312c1b2840309aa 0x25c154849f158a 0x8c5cc8434816b) (w 0x3cac01241d18bf2 0x15ec2ab81d11252 0x1f1405a8921037a 0x2024445818d0f2a)) (q (w 0x64446980bb017e 0x2fc7b488e1121a 0x10d4683866e816b 0x10dc33d8b7a8177) (w 0x2d443240bf847a 0x646233897e816b 0x29e20dec3610625 0x152435c41838306))))) (q (q (q (q (w 0x77e02d86ec83a3 0xa4652e85c11349 0x10645c9800108a9 0x21fc60787550eca) (w 0x2c64291855f16ae 0x28e44db857d0af6 0x1d1c3a5874d0fde 0x1de41d542f9892a)) (q (w 0x13ac27086448617 0x16145e48d0086e3 0x100e6c180b48757 0x3e22180c3010169) (w 0x340b681311c52 0xf441e98825000e 0x10ae1e88322882f 0x30cc69385df186a))) (q (q (w 0x10aa21ac3d107a6 0x3e2421a844d8ada 0x3e6c44f443587a2 0x127e69080b488d7) (w 0xf4421a844d08d5 0x2dc2c44417882e 0xf146ac8f89086b 0x3d0420b842b0ada)) (q (w 0x3cf440d882507a2 0x10ae3f7900a882f 0x4464148111114d 0x84471a82350531) (w 0x1be439086f71382 0x3e0c6ef891c846b 0x2d2226c8ab11e6 0x2eac5be446b8c92)))) (q (q (q (w 0x160431b846a89df 0x375c2d344f5895a 0x16c61e88dd48ac7 0x179c2f4845101e1) (w 0x16ce4d580b481e3 0x176651a8c171779 0x2d22f3cc171975 0x9340ab43eb87d6)) (q (w 0x296a126c4df0bba 0x7ae0f481eb03ce 0x22ea2fbc0630d8d 0x2baa2fec8bd1662) (w 0x2d2301cbb30cc6 0x145c43346099412 0x130e26180b48a2f 0x2d216cc2d90169))) (q (q (w 0x190c05a46378cc2 0x190e32280b48c83 0x2d2322c6470169 0x18ac33645858b0a) (w 0x192631586708c8f 0x2d2326c9910169 0x18e405a463f8c7e 0xb9631582e48c73)) (q (w 0x2d2327c6590169 0x12fc05a44bb8976 0x132e31584ca897f 0xba2264c4c90169) (w 0x196c05a42e98c56 0xb8617080b48cb3 0x2d216fc2df0169 0x18ac2c3465b953a))))))) (q (q (q (q (q (q (w 0x197656880b48b0f 0x2d2330cb530169 0x2d2c05a4663968e 0x19b65d980b48ccf) (w 0x2d2338c62b1719 0x2e9c05a46759772 0x19ee4ae80b48cf3 0x2d2343c8770169)) (q (w 0x8cc05a468b910a 0x1aa63158c248467 0x2d2367cc130169 0x272c05a46d3976a) (w 0x1b7663180b48dab 0x2d236fc62b1805 0x18ac5ce46ed992a 0x1bc63158caa8ddf))) (q (q (w 0x2d237acce90169 0x349c05a470f9866 0x1d4669180b48e33 0x2d21c2c3850169) (w 0x351c05a475396ee 0x1d8e68180b48eab 0x31123b2c62b1501 0x340405a476b8c56)) (q (w 0x1e863158c268f33 0x2d23d1ca1d0169 0x2cfc05a47c999aa 0x1f5e6fa80b48f97) (w 0x19ba3efcdf30169 0x2b1c05a466f8c56 0x1f8e6cb80b48fc3 0x2d23f5ca2d0169)))) (q (q (q (w 0x18ac6bd47ed9776 0x202663480b48fe7 0x2d2410cd1b0169 0x317405a48259c12) (w 0x20ce71680b49057 0x2d2423ce2b0169 0x2ffc05a48659c52 0x10fe21f80b490ef)) (q (w 0x2d2442ceb10169 0xc3405a47098e12 0x222e73680b4861b 0x2d244fcb210169) (w 0x2bac05a48a99abe 0x22fe3158f2c9173 0x2d2464c62b1e31 0xbdc05a48819102))) (q (q (w 0x23363158f9c85ef 0x2daa3e0c62b0f81 0x244c05a48d38c56 0x23c63158f2491c3) (w 0x2d247fca290169 0x3b7405a490d9f36 0x244e78680b4921f 0x28ba48bcc010169)) (q (w 0x2ce405a491b8c56 0x1cfe39f80b49243 0x3152339c62b0ce5 0x361c05a49278c56) (w 0x18f631e80b49253 0x3aa499c62b172d 0x11d405a40eb8c56 0x23de31588f688eb))))) (q (q (q (q (w 0x2d20bcc1790169 0x324c05a49359402 0x255e3158d449273 0x2d24aec62b1515) (w 0x39c05a4967999a 0xd6e1ad80b481cf 0x2d22c4c5890169 0x307405a497d983e)) (q (w 0x260e3158ca892ff 0x10a161c2c30169 0x41c05a40438c56 0x26167d880b4820f) (w 0x2d2263c4c70169 0x1e405a498f9aba 0x606315818080f3 0x2d24c8c9c50169))) (q (q (w 0x7405a40b7816e 0x15062a080b4803b 0x2d205dc62b0175 0x2b2405a40298052) (w 0xc1e18380b49333 0x2e7a0bdc17b0169 0x136c05a49a38c56 0x14c629880b489b7)) (q (w 0x2d2218c62b0861 0xa8405a44b18962 0xdc61b880b48543 0x2d21d5c3ab0169) (w 0x330c05a4435886a 0x269677580b48c57 0x1ff205ac6030169 0x262c45e46039cd2)))) (q (q (q (w 0x262e0ed89fc8ffb 0x6d24d5ca390c2d 0x10cc30a49c593d6 0x125458544338c2e) (w 0x272e0df88508c2f 0x15a44e8c6931159 0x3a5a4f5c8a3182e 0x22741e888991a3e)) (q (w 0x15a45608537114e 0x272c451855713ea 0x27ae41a89eb13a2 0x305a4f6c2f91139) (w 0x28064e888a31882 0x94c503c5ff1c81 0xe8c7e68af512be 0x38fc1558987073e))) (q (q (w 0x10c41e888a71132 0x1a4c3a789ef115a 0x21ac45085790f2a 0x280441a85131146) (w 0x12746524a098b32 0x27b470c449d8b6e 0x2264155849d0eb6 0x228421883d1114e)) (q (w 0x144c451889b10d6 0x156c45688ab09e6 0x20d450485610abe 0x127641a89cb1402) (w 0x205c7dd8ac1114d 0x22ac28988a312be 0x2c9465245b79132 0x1bc445382ab0b5e)))))) (q (q (q (q (q (w 0x74c34988ad0b6e 0x127445283d11132 0x144c4f58a011156 0x320424ec983106a) (w 0x16dc6658ac08b6f 0x12342ab88a3114e 0x22722dbc5130afa 0x16de28985b708da)) (q (w 0x1bc624a82ab1519 0x27ae20284570dbd 0x227437888a71582 0x28e444b83d11132) (w 0x1e543c7874f0d2e 0x155c24e88a30b6e 0x260a2dbc8351396 0x15a436f46f187a2))) (q (q (w 0x29d236fc40508ae 0x229c44e88510556 0x21ac45086df1582 0x1e5424e88a31136) (w 0x1bc444c81d30af2 0x12762db8513106a 0x27422dbc3d11131 0x3141f8449d893a)) (q (w 0x1bc60e485b6818b 0x57c4fb8dc915fd 0x27d441a8847037e 0x225c21389830ada) (w 0x27b6428848d1146 0xf4444c81871139 0x155c44d886b1142 0x6342db4a01914e)))) (q (q (q (w 0x21ac450839b0ff2 0x16da0c6c8a31136 0x6345004a09830e 0x20d40df857b0f2a) (w 0x214424685650ada 0x27b2500c9ed0aae 0x9c2fb4a1387a2 0x402c2438ce301b2)) (q (w 0x1fbc66f8a7519ce 0x1e2c44c874f0dfa 0x22842bd8a130f2a 0x155c246889b10d6) (w 0x2a450088ad1156 0x12342bd83cb10a2 0x1bc442880a90aae 0x9e44e89ed10a2))) (q (q (w 0x1fe41cd84e105dd 0x9c40c38025114e 0x123444d886b1142 0x2274451855710a2) (w 0x9c01f836f1b92 0x9c01f88ad0b6e 0x63450488a6804b 0x1594378857b0f2a)) (q (w 0x2284013803f004a 0x2144246889b10d6 0x2bf2012c89d0aae 0x1292013cd410a3a) (w 0x211c23785891582 0x33dc40b418d921a 0x13864e5857e8797 0xf140628c4906a9))))) (q (q (q (q (w 0x13840db82711132 0x3144e58834818b 0xa0c1e640c58796 0xf44062842686ab) (w 0x3e2062c2711132 0x3012138c8991a3e 0x1d941f785c70b0e 0xf3622b890c8797)) (q (w 0x10fe21f88470c3d 0x2d645a084970c05 0x187c2d6851b09ba 0x23cc24b844c89c3) (w 0xa7454784e11016 0x161422644e19756 0x2a6c0f280e4889b 0x111c2268b0109ba))) (q (q (w 0x64270848d126e 0x2c0435a864b087e 0xadc15a828306da 0x81c18a8bab053a) (w 0x155c30382330402 0x79610489f50ada 0x8041038f1314ed 0x8244fa8fc10412)) (q (w 0xa0c18b41e583ca 0x182430381e50d72 0x181c0f286b904fa 0x173465e862283cb) (w 0x1f8c2b48283170a 0x8240f289670c9e 0x161c53b41e58c0e 0xc5e25186288507)))) (q (q (q (w 0x7942c38cb1007d 0x2401b80bc86db 0x3ad449b89b5044a 0x81c18a836d16d2) (w 0x27d42e683170402 0x23242b686070412 0x9f414140bd83ca 0x181c05e86b917d6)) (q (w 0xee41eb40bd83ca 0x232418a80bd0cde 0xee43f940bd83ca 0xad427741e5840e) (w 0x3aca141c5f50c0e 0xa0e14182b70412 0xa0c1e483c30935 0xc5e0e988368507))) (q (q (w 0x3421b6cba91741 0x21021e4c2b70112 0x1f7221fc85f037e 0xafc1cd840b009a) (w 0x340498565088f 0x138615f8a16889b 0x138421f844d1e81 0x15b424d82831a16)) (q (w 0x2f3c0208156889b 0xd741b1800e8aff 0x55c1df82288bef 0x15fc3c485f707e2) (w 0xa22114c4e709da 0xe6c2058447009a 0x10fc2268f410452 0x6dc68584e1057e)))))))) (q (q (q (q (q (q (w 0x55a114c49b0506 0x964310800f049e 0xfc43588943077e 0x6fc3dc42598bee) (w 0x3bc40188d9a8513 0x24c1448041088e 0xa0c1148f4104b2 0x342c21f82bf09c2)) (q (w 0xc622681b70936 0xc2009c1c70025 0x36e411240318ada 0x1a5c41b422987a6) (w 0x23c412cc3d1037e 0x10fe24d828987a2 0x6ca223c5571419 0x28e430a444d95be))) (q (q (w 0x138671f82ab0e96 0x25ac2c0864b0fbd 0x245c20688a51662 0x1502276c8a30daa) (w 0x190c70f86b501de 0x25ac653864b0be2 0x7c44e8d1f0b5e 0x13b405b895f114a)) (q (w 0x130c5518bf7114e 0x228c4fa85650ad2 0x1e344a8878b1276 0x22ac06285570af2) (w 0x3bb42698d66803f 0x2192276c77b092a 0x1c6424f88ff01de 0x127c31e87de8a83)))) (q (q (q (w 0x21b22bfc8a30a82 0x305c3eb8603956a 0x127c17084c315ca 0x78a303c8a30a82) (w 0x2b6406480cb1556 0x41404a8511005e 0x214406281af0362 0x144c2bc878b0de6)) (q (w 0x11dc23f87d708ea 0x5bc0b985730ec6 0x314330860702b2 0x228c2a087510986) (w 0x2a8a065c6870aae 0x15e42b487950a5e 0x21443eb85130196 0x130c06281730ec6))) (q (q (w 0x32e2ab88a30a82 0x19843eb8513003d 0x180c26186870c0e 0x150424f82e10986) (w 0x56406542e19146 0x373a065c57f05c2 0x1bcc453878b1582 0x41444e8ce7202e)) (q (w 0x371c41a8513018a 0x228c1e684c310a2 0x372444642e18fae 0xb84288840d113a) (w 0x243422880c510a2 0xb86261854f02b2 0x123424a85db114d 0x115c2ef8c171616))))) (q (q (q (q (w 0x103420e8421113a 0x130c45180c50a22 0x144c48684510196 0x2b0421343cd8fae) (w 0x115c44e846d114e 0x1f5c289890d1146 0x21440d786f30f16 0xf3408280c505c2)) (q (w 0xb86261854f02b2 0x190c21e84e916cd 0x3b407985111332 0x153c03b82e110da) (w 0x3ce26188a3121a 0x3142068dc91bcd 0x21444e18bf1113a 0x130c647865b02b2))) (q (q (w 0x228c07984950aae 0xb860628513113a 0x139c0bb801f0ae5 0xb841ff85350a26) (w 0x1a74452401f81e6 0x20d42b688ad016e 0x227424a8557003e 0x228c07983ff0a26)) (q (w 0x229c17085351156 0x1fe45d88270803f 0x6bc5ae81b300b6 0x305c4af8105102e) (w 0x1524238883310ca 0x226c43588a108a2 0x1b9c37e874f126e 0x31445185790f2a)))) (q (q (q (w 0x227407985570a26 0x187200fc01f10a2 0x214400f865b02b2 0x3142bc87950dfa) (w 0x7e07985570a26 0x1a5445689a71dcd 0x20d458186f30f16 0x2ad44c2889710a2)) (q (w 0x155c06280ed10da 0x266408287d701e6 0x16142cf8793113a 0x9c6261801f0196) (w 0x29404f86c91ff9 0x12142458579091e 0x1be4379876f0f16 0x226c43588a119ce))) (q (q (w 0x10340798557018a 0x114436a889d020a 0x2144092881701a6 0x196c22d80cb03ea) (w 0x7c3eb899904e2 0x32e01f89f6803f 0x31444d886b0172 0x3ce24a801f0032)) (q (w 0xc043c589f70931 0x11843a984b71b4e 0x1de422a845d07f6 0x2efc228805f0ed2) (w 0x226c43589310912 0x183c00f8019018a 0x11b202fc585092a 0x17c3f7878b0196)))))) (q (q (q (q (w 0x7c06280f3114a 0x3b041208ce480bf 0x32e4898d4b0522 0x27c5e089e10361) (w 0x21fc66e86c90eea 0x3ce08a811b0eba 0x15642058c0b1159 0x119424680f3099a)) (q (w 0x22845348b190afa 0x228c062889b10d6 0x16145e4801f0032 0x8cc1b6840a81e7) (w 0x9c62c28bc90bf2 0x19842d684010f95 0x22e432582710cfa 0x1dec4a884fb095a))) (q (q (w 0x27dc079878b0f1a 0x16141d580cb1156 0x32e00f80191146 0x359a079c5811529) (w 0x2fe44d9429189a2 0xb862fc882b0c9e 0xa7415f86d11131 0x123424b80230ff2)) (q (w 0x109c17089f70172 0x17c45380cb114a 0x228c062889b10d6 0x7c00c8115112e) (w 0x132464f86ba80bf 0x1b4c45c86410a8a 0x329c5ac85f10c96 0x109c44588ab092a)))) (q (w 0x161427b80c5114e 0x104c452867b0b5a 0x17c206801f0032 0x20840048d288197) (w 0x2f242e1840b097e 0x22942c2867b0196 0x228c02f840d0826 0x2fc01f0032))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,5387097863744825597983),(11,460550267830307604527801688089),(12,14362787926),(13,794787731281587329826346434577),(14,105562713768000),(15,118209714733110),(16,74960485185570016082788383),(17,139104395854000),(18,121510062112822),(19,3210093800228508655641),(20,1139547609688113266),(22,72846304000435343800713398),(24,139104395960353),(29,1117024664419754118),(31,2039994),(33,12483534963),(39,72845750544066088493457553),(43,12618608874393092939858),(44,8782530966338704686186579215245326),(47,56221765740376878754291735),(51,9187564045975429071030),(52,126450682552335),(53,16912957470),(54,111611974123661),(56,8338838110569222242318),(60,1121520565586559090),(62,14942159955973921456143),(67,128102769434758),(70,62871706577759590912499848),(72,118210990121095),(76,31133049944347491539533841),(77,1010265462141132818458998226976),(86,1179791),(87,544986136809275417),(90,76171477261239070286585970),(91,1040456872812445810),(92,18943588246027971313571336192929300503),(93,76473708761167727529427059),(94,139104395567159),(95,277330306792439746886575341625),(97,1080966170586767418),(98,12214255649),(102,72845455256526777952116878),(106,708186330525489717430808944659),(107,6957173539756478022558477596229657),(110,465561775529117575319551556915063255744546),(112,16912957541),(113,1085494517279621265),(114,534854176828936409132123234440),(115,1139547605325471858),(117,9187428918740993122419),(120,8707881060292461199374),(121,108208048433061136637419590),(122,7969961829221534875678),(124,239478555724302879372056982676053456799775627191435274),(129,138550948626460),(131,837743755846893657),(136,8855256894083166822423),(144,117659959230487),(145,126456119214201),(156,7932964726946336424000),(163,4462667441651053929332178511077516),(168,455612715245090992391564951686),(169,56826413324833400894414988),(178,990907379225952402),(188,139102516559986),(189,118211526918258),(192,623997044324473769616368795763),(193,9335151512112565035184),(194,34155069322960886986620942),(195,279804675418543038077935566879),(196,534852967607865303783185719431),(198,9335079442972782764146),(200,307042076661072441721976324130),(201,62871116281940435107168392),(209,2398324453952106733582),(211,9298194926832661831741),(214,299598114081900267279946555406),(220,105563586494497),(221,1288046537804562449),(222,75264635128894884081246356),(226,292764764185214993),(229,1139547609419481166),(230,826974172819597133426425659462),(231,277330306866150144393750085666),(232,1139540461721452699),(234,8892375604000712237256),(236,9335174030110702010446),(239,34457485285851971472023567),(242,9335169523759543853171),(245,30238918754318),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,124804368777350),(251,12886425655),(252,14905419600110310195234),(253,92918531571846),(254,95117554827398),(255,99515601338502),(262,23757471843),(265,299615645461887276137289482254),(269,131954280898624),(270,10847144912192706764806),(274,100066833784966),(275,126456052383911),(276,869298093384007814),(277,126456052375686),(279,31435871731116144759070751),(281,139104060350578),(282,10588822941716185341966),(283,100953275899578734174461966),(284,9335174025160148033689),(285,1022662088029662530511866953759),(287,1540297598853333062),(292,9335133469124001595504),(294,614090803631881119930512515220),(300,869280497707261983),(301,1342104577746755594),(304,911198831170329078187952701488),(306,7969808679346279465096),(311,8855405529915917942896),(312,1139543212379897970),(314,2398346975798534291481),(316,1771076599854733115406),(319,3894658450784515487461556115030152),(320,124258371403944),(321,139104395567137),(322,515044717463179285298995609736),(323,16912957518),(324,106113342005281),(326,4169319980767008522271),(328,103366958025213128301256783),(330,1360149214235279398),(336,1040449172807925874),(342,36572035410387666330664985),(353,1139547609419292786),(356,9150449853955188408377),(358,1121528813937164464),(360,11289920813158069854226),(361,11289920815357093109778),(362,14027432106),(364,102816485367922),(366,136353804386393),(367,100617327632498),(369,4381461043096104420541146531512456),(370,819754100241612915),(371,864776895597092923),(372,837769598262722675),(375,7747992842361058353166),(376,42041297796418856933272514776873041942),(378,562998336295469085),(379,1139528917520367730),(380,53337788649276247558600135297684733981),(382,76472712416300919709663404),(384,1139547610090487922),(386,139102986346675),(387,968391028141899890),(388,139101778436253),(389,123323051687096784127180818),(390,1139537711600148594),(391,120960037904541),(392,2398324455051618361358),(395,837755296960430113),(401,138550948593688),(402,102266997989527),(403,235851418894368),(404,4868347791147642144683789977378842),(405,12483190862),(407,131957033410763),(422,614090803520912363533076004894),(423,160950341097570203947327807502),(424,55315034689386229911437448),(425,106394327428017445472501839),(426,9298023808194401697969),(427,16107044879),(428,100953866267494516076961823),(429,76473745596113477034147954),(431,16913309882),(434,1657386792527724609),(440,121510330515570),(450,1121530462801936498),(460,1135009371148263485),(461,1085492868750647441),(462,7084252354570109820987),(468,2515266397298923014271456770277404),(484,72845455256526777952116872),(485,5111783781060906512205099665154163),(499,47688082817545139010342545629609435162),(500,19647221500734295821770766),(501,1035946121862733938),(502,34154552746572828708651022),(503,9298280541962477576307),(510,1026933428405379226),(513,127006881923186),(515,1117025214175879373),(516,139102651064474),(519,391856603189739542),(522,1121528812594897041),(523,118207700803608),(524,12027736550504451858438),(529,4169450592853186543648),(530,4169432583403486060576),(531,138550948839478),(533,1860030631871299615),(534,7302553929377092452842147573727270),(535,36574175471417386913234969),(536,9335169526511074746483),(537,61146921975065661993044060364001869858),(538,8523422703729562452082),(540,529884280459922632698105167897),(543,10469924897),(547,8153969830773190295566),(548,7748326109286393708558),(550,26599578134303431016497166),(554,181424519471114),(556,120960037904523),(561,13245271208861257801798),(564,562998336295403549),(565,124258908258418),(566,1585329197147611168),(570,1121514514984001650),(576,626464157735231702525732356240),(584,827043686792081226203111088138),(589,12886179873),(590,977381185167450166),(591,124259243802738),(592,12618117938602933084182),(596,16107839632),(597,14295900304),(600,118207097659506),(602,2039991),(603,1522279351851835410),(605,118211795902578),(607,14295916658),(609,14430134386),(611,1017931725836279922),(612,14161174642),(613,963886882650996851),(619,1116992773347090489),(621,76171477238713925323776114),(622,4464634533977860276256),(623,136355549880457),(624,4169450606597081890848),(630,68623768606604394095995101051993210914),(631,1139543212715114672),(632,13023964330318157512736),(634,97863179329587),(636,4169360520860639100960),(651,136349643120670),(656,1139535512979595432),(659,117657945448526),(664,1121522765482598514),(671,86744892178370621763682336),(672,8412733229337324994674),(681,3800425643785433899033),(689,1044962122311057585),(691,7859033637662647066764),(698,1121528812863619241),(705,136355885326525),(706,15504007282),(707,15436898419),(708,120960776331378),(711,138550948528144),(728,129757540262060),(729,1139547609016713330),(731,102816551534646),(732,9150404801458388541468),(733,13282160193960348811304),(734,297137347494716231541116469282),(735,282270278373146871828672757766),(746,1117024664621465800),(747,1117024664621465768),(748,626472924366146531271154008233),(750,1117024664621220008),(755,76473745596112928889045173),(758,138550947618845),(761,10551893424771143295001),(762,12886081569),(763,8412584594056007590027),(766,886437612163849164542370693178),(772,129757875617906),(774,1135039063399170220),(779,4169360520861243195424),(789,1139540460714762354),(790,130568453148416927244681254),(795,139104664068210),(796,134705409843314),(797,31133086873891926989946911),(799,124808731189362),(800,134155586650226),(801,134154512908402),(802,1099002567986659442),(803,1135043461982617715),(804,1117027411990839411),(806,842271545871089778),(807,139104933027954),(810,34712057819312087065533747433496562255796153753634),(811,864791192133902366),(812,136905641074802),(813,118211057238130),(814,124259109388402),(815,1139526167331815457),(816,9298276030116244635762),(817,1139547610761887858),(819,1121511768218574962),(821,36574175471412439178207254),(822,76171477261239070421041266),(824,9335169523761758765171),(825,76171514199764863649734771),(826,1139534964968824946),(828,1085494518219350130),(829,127558852591730),(837,124259109585010),(840,4169450606597081858080),(844,224308694499386),(852,623997044324473769616368926835),(855,1139545409993547963),(862,14351864145614343323654),(863,36573843362457421347078166),(864,14499438098204019736582),(865,14315123789751604543522),(866,2312442300355490579888528234397714),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,12323339334091656585295),(871,1121528813870317682),(872,2914878330060702744607),(874,118761685827698),(875,31133455808771750302711839),(877,11437274089914821189654),(878,9335174022963138322546),(879,139102583890035),(880,14499591230488700059682),(881,132506721067057),(882,3449113),(883,3547417),(884,7564079388915934544008),(885,163425615864559321056148537350),(886,111063224967282),(887,9335169523761758806131),(889,3383583),(890,124259378307186),(893,963869287847886934),(894,3547423),(895,14647165183078376472610),(896,14794739135668052885538),(897,14499591248083033849922),(898,217711624732730),(899,219910647988282),(900,1139547609419415666),(901,3186983),(902,16949685330835409520894409817442279458),(903,120956816351346),(904,3186987),(907,4169360520861242884127),(909,2398346971950981890080),(910,8153969830771915218969),(912,3481903),(914,4169432579003291844622),(915,3186995),(916,213864340357195),(918,11806479219254303653917),(919,1589801458478759958),(920,864771402066083873),(921,36572404367797584891527182),(924,3547447),(925,12885540897),(926,2629947),(927,76473745650164368942637170),(928,13872496542762075086873),(929,292766963208470545),(930,80273610948675),(935,3547457),(936,124259243827314),(938,9335079434175682658418),(939,14647165200672710262850),(940,3252579),(941,14942313105852063088706),(942,15052993570294320398402),(943,3285347),(949,134705007009907),(951,3481935),(952,3514703),(955,13557383267),(957,3383639),(958,3449175),(960,3514711),(962,65289410557456870878118033),(963,9664323599),(964,80273610948638),(968,4169450606598893985824),(969,1049465171511795922),(971,1035908187906162790),(972,8523422702080227901554),(973,1080944184179867760),(976,1139547057717354611),(977,1062976518337486962),(978,1400676665629884454),(986,75264524642103368145567896),(991,136352327729185),(992,9335169526510940274803),(993,139104395853993),(996,9298276030114096889970),(997,1044962121505898610),(998,157782737469454),(999,4316799350066922192914),(1001,1896081971361808440),(1002,15838961803),(1003,118761685311602),(1007,134155586953330),(1008,1099002566443196530),(1009,1139547610761625714),(1010,299616552525258930575983132742),(1011,65288783476248604570755208),(1013,1017931727581429874),(1014,1139534962686836850),(1015,3383631),(1016,968384983914987671),(1017,9335169523759611019379),(1019,11806208973589243494429),(1022,8855301948774091194429),(1024,26297162157928485549760526),(1025,810742502202146832),(1026,1035927979517337616),(1028,1121511768487010418),(1033,139102315061402),(1034,1135012669683376192),(1040,8338874179505261527154),(1041,126456722931745),(1042,118208976740466),(1045,9335174027361922908274),(1049,128107534303346),(1055,100954603655337670183878670),(1059,118211527385202),(1063,1549697656571709014030),(1074,1026938922876452978),(1080,837749804301860922),(1082,864771402066083904),(1083,1139534963089514610),(1085,80273610948686),(1086,126454038577185),(1087,14315123807345938333762),(1088,124257096065138),(1090,1139547609687883890),(1092,24181431311140196295327758),(1093,1139547610426032242),(1094,23879015370781403396653070),(1096,123617277192009961460531234),(1098,1135006073687965820),(1103,127007150391410),(1108,120958829617266),(1114,1035945574924869696),(1116,134155922456690),(1119,16912957555),(1126,837768498281513075),(1129,1139547061341495411),(1136,9150670508343744839794),(1144,12483190814),(1147,138548666589208),(1148,131954280636446),(1149,72539534142020416805535774),(1152,792357796324581029851909455904),(1155,1035926881885814886),(1158,120960709116018),(1159,1139547606533513330),(1163,69823878770938177635582066),(1165,623997044287575774020696080499),(1168,1121512317907263602),(1171,1103481976277581939),(1172,127558852329586),(1174,1639378441399271468),(1175,131954281414705),(1176,1504264403250921542),(1177,9335137993614417010803),(1178,15369388146),(1179,125359158403281),(1180,1121520566325100658),(1181,3383655),(1182,2941249),(1183,2629919),(1184,4169432579004432842784),(1185,121508719665298),(1186,1135039060378615857),(1187,131954280874033),(1188,1117024659184681049),(1189,9187523510829668024489),(1190,2941215),(1191,1292568830941724704),(1192,3449209),(1193,1445722007819452472),(1194,2914918868503589281814),(1195,963881381267652723),(1196,126450682945551),(1197,1117012018828288152),(1198,13758840947),(1199,1026940026482163865),(1200,3383599),(1201,4464634533977927385120),(1202,7084342435913606955041),(1204,6825804264613263974432),(1206,2892063),(1207,138546786852879),(1208,138553901662310),(1209,12322934004626561294410),(1210,36573843430029008950460454),(1211,3481959),(1212,1026940026280878283),(1213,277330306866150151540777033762),(1214,1139531664957284466),(1215,1139531664151781490),(1216,1360143716006101034),(1217,102266796138550),(1218,118208037216370),(1219,1441214007528063008),(1220,188030850195478),(1221,61963241226527355190780044),(1222,1040450275608043655),(1223,134152969150578),(1224,127003996086386),(1225,11437526296992653131814),(1226,13556752467),(1227,118211527385238),(1228,118761685434482),(1229,1771076599854733148174),(1230,1085497268072161425),(1231,112713499369645),(1232,1288059732078305294),(1233,950359589014364275),(1234,1121515066619011186),(1235,139104396050640),(1236,1121523864993988761),(1237,1914091971287842864),(1238,139104396001482),(1239,19647258394216945615552526),(1240,851266649557827642),(1243,3514721),(1244,2892097),(1245,176477790928928),(1246,9150670557827942711496),(1247,2951834876849242325006),(1248,3449143),(1249,3394561215127013769238),(1250,16624574865262352122691598),(1251,1134987379708313724),(1252,594245071879327059109264850984),(1254,1139547611097038878),(1255,4169256925423013724174),(1256,138550679855158),(1257,3383607),(1258,36574286084320138514333728),(1259,11843201539279130247199),(1260,19647073926779507122053142),(1261,2810167),(1262,23878351220444054044270614),(1263,16980418780),(1264,2810143),(1265,26599578080260235488083990),(1266,3088727),(1267,2547999),(1268,151046518514938761147261861910),(1269,120960642031731),(1271,3547439),(1272,2810191),(1273,1540278906014588953),(1274,139103523545288),(1275,1117010367546597430),(1276,2892119),(1277,3514655),(1278,7563885732483294199948),(1279,16980418748),(1281,1364652815674892320),(1282,118761685434515),(1283,16980222122),(1285,2398346971950713405454),(1287,9298280537558256320614),(1288,806238351946498182),(1291,1139543210634641553),(1292,1040432130444902538),(1293,26599578080260235488075790),(1295,1085473625149415454),(1296,126458267099283),(1298,13208413754460270542886),(1299,19647110820264355939139598),(1301,1771058585456223633422),(1304,515041091276016255618669183112),(1305,1035930179346415643),(1308,3481969),(1309,1914091971019407408),(1310,1134992873239355453),(1311,13557538989),(1312,2398324453952576544793),(1314,10335445067),(1315,15503081502),(1316,6494024117452704669832),(1317,13208332681419566997559),(1318,972895731307823254),(1319,1116998273120780461),(1320,864792845160382608),(1321,1504264403250921486),(1323,34154552733074675485425696),(1324,65289669010057027776749704),(1325,2029367051181713702926),(1327,139104932765884),(1328,1693488165703065656),(1329,1693419988129865753),(1330,120960708993171),(1331,2398346971950981840910),(1332,1585333595462623264),(1333,1116976274834137143),(1334,1612345298024710199),(1335,1585333595127021600),(1336,15167873163),(1338,8782530970267750569991161833062431),(1339,139104396001450),(1340,139104597450972),(1341,1445722007014137888),(1342,1139536064144818376),(1343,118211057508499),(1345,34154552728568325870919702),(1346,19647258430258388293386262),(1347,120960373448851),(1348,139104060407989),(1351,1085497268072218825),(1352,16107307089),(1353,14765670539),(1355,1139536064614637756),(1356,131951059542065),(1357,1116998270905163831),(1359,3449191),(1361,8412710711340798935190),(1362,544724750335511681091605094414),(1364,1602473784304346536324238242103311),(1367,15237406969485557424159),(1368,1139543212044034234),(1370,14094393483),(1371,2028404386284037923462673126735878),(1372,36574175471422335386845216),(1373,58337054090517623562469515),(1374,1585388572453232672),(1376,1139543212178481356),(1377,3394597262067920928800),(1381,16980222106),(1382,8412683683694915035271),(1383,596758433233301074223644999712),(1385,1585317652208025625),(1386,136905573990569),(1387,118211594494102),(1389,869298093518168209),(1390,1080982122230399088),(1392,26599578134303431016529942),(1393,10552357294983006642198),(1394,14094540954),(1395,10551929440923711389721),(1396,127007620407462),(1398,1139532215317143722),(1399,16926990841650492131688462),(1400,11806479192865420607517),(1401,1085497268139204777),(1403,3247018814125625311254),(1404,119311374590104),(1405,710650428004830577800832614425),(1406,157785824821280),(1407,3246987262537337356302),(1409,10551803340134145040406),(1410,1040449725516931207),(1411,1026938926702100680),(1412,16980394189),(1413,3246987288378746650656),(1415,131948912058401),(1416,3246987262537337356310),(1417,1657386792527921231),(1418,26599578080272879938953242),(1419,1292568831210225696),(1420,1585333594590093344),(1421,16912957455),(1422,55616491349509745386070151),(1423,1035946675981140168),(1425,118761685926023),(1427,100954161410866409458188302),(1429,1657386792527716417),(1430,34155069282441685218099231),(1431,10551929453568162258970),(1432,13208413754460270772294),(1433,7453178208505624264726),(1434,126456052375695),(1437,1121523315976364201),(1440,1116998272918601785),(1444,1121515067961442473),(1447,14765670605),(1450,129755929600139),(1454,414374601393692689),(1455,1121530461929537689),(1456,589388002770738417019819339684221330645021),(1457,73752592536779443454320793),(1460,1121528814205984976),(1463,1504311682318065678),(1464,11806425149669825052697),(1465,1139544860908806301),(1466,1135039062661112010),(1468,118761685827607),(1470,139104060244156),(1471,2535581007851665260734022372622370),(1472,126458670014677),(1473,1585386373429977120),(1474,9335174027361922941128),(1475,75264524574524632911257745),(1476,10551929459065653248025),(1477,139104395952309),(1479,118211594018951),(1480,3394597262067920928797),(1482,931039717331005828323848421448),(1485,70427898814747242860322966),(1489,1085494518957662409),(1492,132506990485703),(1493,132506990485680),(1494,5132014193857771338392927115403278),(1495,2908499),(1499,931043344219167655751412547668),(1505,1135039057291722886),(1506,14765236363),(1508,16175087821),(1509,8412584596254762442891),(1510,968389381894381703),(1511,8412584594056007590023),(1512,1504313883555913798),(1513,118761685434439),(1514,4169256924873257902105),(1518,7416487435122425118868),(1519,14765482123),(1520,475405548486222123813044486174),(1523,127008761258150),(1524,74962256293718157952106630),(1526,103366957998188231465033759),(1527,1085481872358776937),(1529,118211593429015),(1530,1040450275608019079),(1531,1139543211306008777),(1533,11437508310082001494038),(1534,1135033562417520711),(1538,9298240001318688735419),(1540,36574286102347181071794201),(1542,125359158263965),(1543,6774572421017909044438524787998786),(1544,1044962122311057576),(1547,1121521666105204940),(1549,1040450275608289415),(1552,1121521666105114777),(1553,1134986279256711183),(1556,1139547610761617589),(1557,15167996043),(1558,138546787246095),(1560,1121523865061171353),(1562,1139540462862344349),(1564,139102986395821),(1565,1139547609687875765),(1566,129757540229307),(1568,16980222139),(1571,1139543211641249949),(1572,139102986281117),(1574,1139547611097399465),(1576,75263602025646816876478609),(1577,864788446711185552),(1580,10551785325185745502233),(1583,1121514518809747640),(1586,53199119357155448965939336),(1587,1026935627563204762),(1589,136904768684089),(1591,13097638680886774136866),(1593,160948829608150700196339302414),(1595,124258371453066),(1596,139102516641946),(1597,75264524628593670587252920),(1598,1134992876326101023),(1599,1026931779137937562),(1601,64383048328715367900954771),(1602,123616834470152191827386402),(1603,10551929453568162258958),(1606,1085497268072366249),(1611,9187564043226314383574),(1612,282270278373169389826809610246),(1614,136354006221005),(1615,851282596369686674),(1616,1116998272918429726),(1617,62476231120297846563851675032787419202),(1618,4169432583403485921312),(1622,9150666030035837517881),(1623,1121523315305160857),(1624,132506319282349),(1626,972895731106586825),(1628,37887480728195765903539943364824760456),(1630,76473745668182069678473425),(1631,614090803521092542702476001312),(1632,72542633375143493183463450),(1639,1117024664621359281),(1640,837768498281513018),(1641,116009685147786),(1644,102265051635847),(1645,64986551913254707258335368),(1646,123615100291544634567647238),(1647,11806479223652350337056),(1648,14315123796898967068706),(1649,14905419607257672720418),(1650,819754099772031030),(1651,1288072926284996630),(1654,534854175943384603354314457224),(1655,1544783056068943903),(1656,14765605011),(1658,4169360520861242884110),(1660,564565645203929936007949082760),(1662,15532703509397612847191),(1663,15168282794),(1666,23878351220444054044270617),(1668,10335526995),(1669,10470162465),(1670,1139536064144801946),(1671,76473302842714567560478874),(1672,972895730300936330),(1673,114912589840528),(1674,8523422700980447428758),(1675,98416425255046),(1678,1035946125889290374),(1679,1116998272919207993),(1682,6309002663585047068686),(1684,1040455772025569414),(1685,139103052611612),(1686,1026938926634582166),(1687,69520318997255801788432406),(1688,1080966174814453809),(1690,11031603344631304355874),(1691,128107534688406),(1692,74962256289173871830507552),(1693,124258572648602),(1694,1040455773099180175),(1695,1040450275608436886),(1700,13208337187767973437495),(1703,138554572750960),(1705,138551350526011),(1706,1179663),(1708,139102986543292),(1709,12617969311018801094687),(1712,102265051004955),(1713,1080966175620202523),(1714,1585335794216992797),(1715,12618036865563303231567),(1716,299615645461855750389538013198),(1717,1657430223572795496),(1719,12885426191),(1721,26296202859679909463449614),(1722,1135033558256771143),(1723,98967590600734),(1724,126449676247070),(1726,864790096045736000),(1727,1026919682631098536),(1728,1040455773099180166),(1732,26297162157928486757777430),(1733,65289410570967669760229511),(1735,414374601393700881),(1738,118761685377159),(1741,435806883542358030672054009992),(1742,7969961829223346929810),(1743,1121530462130839705),(1744,1139547609419391129),(1745,9150666051479267508390),(1746,132504708554922),(1747,1585329197416046624),(1748,13577348635934797389872),(1749,1589814654229069838),(1750,1085494518957547689),(1751,1085466478122246174),(1753,65289410719586457463455889),(1754,26599578134329822517215302),(1755,75263602025642968384438417),(1757,9298276032309361516649),(1758,1080990361923018823),(1759,1121528814205984944),(1761,1035927976699158551),(1762,139104597450940),(1763,120960373448861),(1764,12214255631),(1765,16911917086),(1766,131953609809974),(1769,8855256872091256086551),(1770,129757540204716),(1772,963870386016215063),(1773,1116954837042126878),(1774,1288072926217846806),(1775,31133049948876931300982798),(1776,1135039062660710570),(1778,1116991675178483832),(1779,4169360520860974448654),(1780,819740354534367366),(1782,124806650757288),(1783,1026919682631073959),(1784,931005871798895159290219675704),(1787,123615100178952994481725446),(1788,120959836577949),(1790,136903225057464),(1794,15503171614),(1797,1589895470011703334),(1798,98967590600782),(1799,126456051646503),(1800,544755279439118145865691332752),(1802,9187564043226314096808),(1803,138554572169328),(1806,8486186851288941322263),(1811,1117019163639873575),(1815,4169378535256933785622),(1816,1504245711217672223),(1817,12322888959833657655327),(1818,11437373169657520111647),(1819,411077715929231053555777610326019267510278),(1821,139103389049005),(1822,1139547061072363632),(1823,1441214007528095776),(1825,11806208974138932191257),(1826,15369650290),(1827,968367938397724810),(1829,2914801757321091604502),(1830,1085470326144606353),(1834,1080969476101775532),(1835,594274090083926924079702065292),(1836,1121498023584800846),(1837,12322888959833724805134),(1840,14362001441),(1843,14942425704639981224002),(1845,909820593016225926),(1847,11143175525098584375334),(1849,1139543212379414673),(1850,4169450600000951689248),(1851,123617129618052973334986786),(1856,1360192648165802022),(1859,117570471193471488694116358),(1862,16174915754),(1864,117570471175457090184601610),(1866,1139543212379472041),(1867,4169378535259148582944),(1871,139104395632733),(1872,8855256894083166642233),(1873,15237276345301798739990),(1879,1139531666568159420),(1882,1085497268072161446),(1883,15052993575241854238749),(1884,1121528814205984849),(1888,1121528813870317752),(1889,75264155639664602150125704),(1890,26296534905579585715617823),(1891,10588822942266880737311),(1892,37783396393906147640672288),(1893,76472675437228434505547921),(1895,96723363809133160428929056),(1900,76472675473257231524511897),(1901,139104395690160),(1903,65288783476248604570755222),(1904,62870046285209169762017416),(1906,1950076232918024206),(1911,13872496536164938293303),(1913,13097638688034136662050),(1916,1116992768381034553),(1917,74960116241692341310070841),(1918,810742502202245148),(1920,1121498023584800798),(1921,1080962878159519856),(1923,41210449345230768672792641907717226632),(1925,15168135307),(1927,105565599457344),(1929,1026919682966642856),(1930,837755296490463263),(1931,1116994972370542650),(1933,85767141728287),(1934,1139535513248047272),(1935,12482723855),(1936,9187564030578843320350),(1937,138548935098401),(1939,1288061931101593622),(1940,1135009372759752872),(1943,102264246001680),(1945,111611772813446),(1946,14362820694),(1947,76473745668169972097417368),(1949,12886147105),(1952,10470228001),(1953,1139543212379611305),(1958,1135043455740772441),(1961,1135043456009175133),(1962,11437526317883373985814),(1963,4169378535258477289497),(1964,869295894763380881),(1965,1139531665628430507),(1968,1139543212044009644),(1975,124258371461259),(1977,564558995374124356240726499467),(1978,1040455771018895529),(1979,1135006073687965811),(1980,138552827338838),(1983,1080981568514555993),(1987,102264782872600),(1990,1134992876326101017),(1993,1117010367815032890),(1994,1135024762164027481),(1995,138555109081203),(2000,131953878524016),(2002,1117024663345430617),(2003,136351925076083),(2011,118761685704851),(2012,12322934004626561294350),(2014,16926990787607296603275286),(2016,139104395796656),(2018,16106790942),(2023,8892168412026620747834),(2024,105565598990369),(2026,72542633546340756190068814),(2027,1932106368723574816),(2028,1080990366620844071),(2030,11142671152178029609002),(2031,8596691704486346481696),(2033,1121528814205796521),(2034,58031317285805668635426830),(2037,3800277004654282457102),(2039,1292580927314640918),(2042,569517102317698549896393785358),(2044,31132754688364717290020886),(2045,10551893412126692392977),(2046,15052993573043099418649),(2049,100953866267447237009530894),(2053,1504246261309030431),(2059,4169360520858424303638),(2061,1139543208419590174),(2063,9187505471138766872729),(2064,7084369463005371957271),(2067,9187577553474769576146),(2071,9187564043226314358984),(2074,1139543212178342076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568132 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea2065c7af1729 0x109413b823d05e6 0x125459589871c7e 0x1e3c51c87950e9e) (w 0x2b0445385b708da 0x1a5c34988ad113a 0x21ac45085131306 0x12740bb88a3018a)) (q (w 0x260c0b783fc82ef 0x5dc1ff849d1146 0x11e023814c82ef 0x8f6463844711a1) (w 0xfba170c33d07bd 0x235a1b6d02f192e 0xb821cec399073a 0x9b412d43ab94f6))) (q (q (w 0xfee054885e879b 0x164c10285911821 0xaac1fd80f087fb 0x8146be85950b22) (w 0x23ac24a82090416 0x26044f7862c81e3 0x3c448543fb8b5e 0x16543d189fe81e3)) (q (w 0x1f846084425926a 0x165c102842506be 0xff2212c5910b26 0x82c21288cd07aa) (w 0x37121fec209040a 0x82c4668f77187a 0x8242cb82050b22 0x47442f44258b2a)))) (q (q (q (w 0x1bec47584131b12 0x1f8445182190fbe 0x81410483fd120e 0x12b449a82c70416) (w 0x3c421285911c8a 0x27fc4ef82fd0b2e 0x17a2102c2090416 0x24d4102835f0712)) (q (w 0x16542c880f1084a 0x16542c885b081e3 0x1a0a078c0f10412 0x24aa102c4fd13ca) (w 0xe6445742099f2a 0x33bc27e420b873a 0x25c1548c7285fb 0x20bc456880d11ae))) (q (q (w 0xd7e0ee819c812f 0x2062009c0130f11 0x39aa1ccc8530386 0x7744fe439d83e2) (w 0x3c44af83fd810a 0x4c4099813f02da 0x2a4a09fc3d3000e 0x14420584b9181a)) (q (w 0x1c098813307fa 0x2f2a1fec0f107a6 0x191c189442581e2 0xba636a82e90ada) (w 0x66c041807f0589 0x5041fe8f73084a 0xf4c003813103ba 0x2aec2fb431381e2))))) (q (q (q (q (w 0x4c40ee831302ae 0x3c409f83d3000e 0x2b422d807a8627 0xfc4041827b1eb2) (w 0x1c799407b83ba 0x65e0cb8bc4815b 0x303425487f1089d 0x4ec05681970342)) (q (w 0x3fc007824b15b6 0x3c40ee813d07e2 0x4f409f813300f6 0xf4c00381310626) (w 0x2b60cc8bc480f7 0x1ee0b6831300f6 0x129a09dc5cf1351 0x55a09fc0510096))) (q (q (w 0x17ec4af813f015a 0xaec1f88af30c4e 0x2b607881dd06c6 0x102c58f84e502ad) (w 0x2f1209fc0f112be 0x1744127813f080e 0xd8c09d80ad0b8a 0x1f540cd40ad83ba)) (q (w 0x186c3f3895f010a 0x3c407f8007010e 0x75404281a48277 0x1c02987e712be) (w 0xba2029c0f101fe 0x14dc70881570882 0x26a402983ff0802 0xad400780ff0276)))) (q (q (q (w 0xf4c7b983d1057e 0x14e078842503ba 0x66c03b80751b49 0x14c09e85f70106) (w 0x77403d80ad084a 0xf4c00381330262 0x4a40fe405381e2 0x3c460b8d9c80eb)) (q (w 0x1ee078840a80ef 0x257a041c0f112f1 0x3c44fa408581e2 0x4ce0788acc815b) (w 0x19b209dc0f1160d 0x3c4008413d81e2 0x3e078800e8023 0x1aa2005c0f10015))) (q (q (w 0x3c45c2413f81e2 0x6660788c16832f 0x1b720eac0f11581 0x3c449b41dd81e2) (w 0xba60788c0c849f 0x3082189c0f11979 0x3c469643fd81e2 0x102e0788c66880f)) (q (w 0x29f2212c0f10ea9 0x3c4686443d81e2 0x11de0788d14888f 0x2a5a242c0f10f31) (w 0x3c4551449981e2 0x129e078882a893b 0x35fa254c0f110c9 0x3c463f44cd81e2)))))) (q (q (q (q (q (w 0x13de078891689cf 0xe6a297c0f1203d 0x3c465c439b81e2 0x15fe07890348ab3) (w 0x31ea2c8c0f11759 0x3c4789459381e2 0x76607881d88b2b 0x2f3a2cbc0f11bdd)) (q (w 0x3c41ad459f81e2 0x606078818086b7 0x60a05bc0f1016d 0x3c4218418381e2) (w 0x10d607884348863 0x179a05ac0f10169 0x3c40c645b781e2 0x17460788cf8831b))) (q (q (w 0x9c22a0c0f10a81 0x4744c440f181e2 0x160c321427191b6 0xba40b4819e8b07) (w 0xa741c88eda8bb7 0xcf41f182e10bcf 0x239405e8f608bef 0x180e1b785850d2a)) (q (w 0x1dbc303ce3111b1 0x180e34b86028c3b 0x1f7c03d84eb0869 0x10d62c286791792) (w 0x32340568b8b0999 0x188e2fc8ba314ee 0x2b4277899d0581 0x18a61018a89076a)))) (q (q (q (w 0xe4414e833d07b9 0x31344998e9511c6 0x75431186291bda 0x239405e85f91882) (w 0x1dcc3a784350d26 0xf4446288d91c62 0x180c45883f507e6 0x180e30e877e87bb)) (q (w 0xf7446d811d1312 0xf7642b83f507e6 0x215a311c03f11c5 0xfcc46c86299c62) (w 0x16843d3877107ea 0x237410c83f307f2 0x1dc431443dd87ba 0xfcc536463d8f4e))) (q (q (w 0x15b421f464787f2 0xfd41f9861c8cdb 0xaac0e483e30e96 0x215c30ec3dd11be) (w 0x181a337c8e3067a 0x181e3f783f507e6 0x16b430c849511b1 0x255446c46799352)) (q (w 0x207433c88db023a 0x72430e8b710662 0x237c15583f507e6 0x181c3dd874707ba) (w 0x231433788c510ae 0x181e31e864687bb 0x15021eec3d107b9 0x181c46e461d8b0a))))) (q (q (q (q (w 0xfd41f985410b0a 0x22c434b83dd062a 0x9c442b43dd87ba 0x1dfc3b7862884e3) (w 0xfd41f983dd04e2 0xfdc1f9823e84e3 0x9c613888d8847f 0x226a1eec45718ed)) (q (w 0x188a303c27107aa 0xfcc24a8db50a36 0x181c46c83f707ea 0xa021fbc8df11b6) (w 0x220459d874508b6 0x130c3338b050b0a 0x20ea303c2711136 0x261442b88b11e4e))) (q (q (w 0x34743a2810507aa 0x9c444d8a210986 0x20740eb86168c47 0xfcc3eb84750a26) (w 0x226c1e988c507ea 0x185e46f83f704e2 0x1dcc37e862307ed 0xfcc46f83f51262)) (q (w 0x181e1fb86070c2e 0x1d14412845b113d 0x237458285851102 0x2a7c30388e31662) (w 0xfd41f989310eda 0x237c138889b07f2 0xfde46c83f70986 0xfcc0ac80a91119)))) (q (q (q (w 0x231442b81c907ea 0xfe6138889b07a6 0x23641fc845b0cb5 0xd2c2ef8ace87f3) (w 0x238c26d881d091a 0x75404287451616 0x236451085130332 0xfcc21a858908ae)) (q (w 0xfdc1fc84c307ea 0xf4c46288570392 0xfde48682711136 0xf5424e856b02e9) (w 0x226c3a2812f0952 0xfdc1fc84c304e2 0x22042c28a2087ef 0xfde138889b07ee))) (q (q (w 0xfd41f98603047d 0x8fe42b83f711b6 0x238c13884b51135 0xf54458423f847e) (w 0x8fc138889b0d2e 0x8042ee87ca847f 0x1b2418542718c1a 0xfce1cd86248617)) (q (w 0xfd6274856f0d75 0x239a1fbcb17035d 0x6c21fcc81f1712 0xd2438644b5929e) (w 0x38fc14c826b068e 0x21bc1558fdd130e 0x2df2274cf1f116e 0xf8410783911d6a))))))) (q (q (q (q (q (q (w 0x9f46d2456f8532 0x2e2c44488cd08a2 0x3a5431280ad091a 0x15bc14e8fc109de) (w 0x1d1c27488bd0bf2 0x6c437c86f30e42 0xcac45f8fa71e3e 0xc5434b803f1e1e)) (q (w 0x1ea13ec59907a6 0x2f2444a84e98cd2 0x1a3c2c385cf1962 0x22fc76083ef0d1a) (w 0x170c2d444ef8d26 0x10845fa8cd30276 0x4947a645dd9646 0x180e0b884c508ee))) (q (q (w 0x303a303c6931e99 0x1be43b0876f0832 0x14ac29289a10e06 0x11743038a0f092a) (w 0x23d42cc891509e6 0x8fc47b869310d2 0x27045fd867e8833 0x171c7a6452592a2)) (q (w 0x16a4054841900f6 0x334c43488ad0252 0x108460d8bf50972 0x23d44e380151646) (w 0xe3a20cc6930a26 0x18341038a3f1346 0x17ac23e88bf07aa 0x21a42fa89dc8a57)))) (q (q (q (w 0x22b419e8225009e 0x83c34988d7000e 0x3e5c027c5c30b52 0x14ac1e883d50ce6) (w 0x1ec20d850f020a 0x2f7c2f584b908fa 0x98c0b9845b156a 0x144c47a88bf0832)) (q (w 0x3d5c43444198d26 0x4fc0928e1711ee 0x180c23b8557115a 0x5c453284c51f6e) (w 0x1a4c45f88f50832 0x1c7447b44198a26 0x4a42a8847790d2 0x131403d89c708ae))) (q (q (w 0x235a301c6930972 0x23dc5ea860787a2 0x22fc4e3812910d2 0x183670b8693115a) (w 0x1834532812508ed 0x22fc10c8e1711ea 0x1a4c4568419123e 0x1836289850a88ef)) (q (w 0x155c7918a030535 0x34ec2a884e704a6 0x143c20e807b08ae 0x385c28988690152) (w 0x161c10c860d0972 0x1a4c4568419123e 0x183426289c711ea 0x33b223bc69308ee))))) (q (q (q (q (w 0x20bc0db880d0082 0x212c62c81b10376 0xa6c1298cfe8377 0x10140dd86f90e42) (w 0x247c10c85870a26 0x2a460286930832 0x10642c3869311ea 0x31f444641bb917e)) (q (w 0x11442a58509081a 0x5bc0ac85130376 0x21a447a80a902e2 0x36ea0ddc693117e) (w 0x16744ee85ad18d6 0x1bdc3198f8d153e 0x4a40da89c511ee 0x23d405481bb020a))) (q (q (w 0x5bc0b889c710d2 0x385c10c847702b2 0x106448f8513117e 0x13ba0ddc693115a) (w 0x143a202cf970662 0x12e428544778a26 0x2f2423b841d00f6 0x11de28984190b0e)) (q (w 0x13be0e0833b13b9 0x21a447a85098c0e 0x11dc082812911ee 0x247c45f89c70432) (w 0x10640dd8693115a 0x23dc284886888ef 0x22fc47a8105024a 0x247c10c849d0d26)))) (q (q (q (w 0x10642c38bc90d26 0x11dc45f84c514ca 0x3c2c34988ad0376 0xf5420c8587117e) (w 0x115c03d41bb917e 0x12e45c0854e8833 0x14261ea88be88ef 0x7042f9893f1c85)) (q (w 0x1fbc11b8ce68b3b 0x101211bc0a90de6 0x8dc3a383df05c2 0x1674417808508a2) (w 0x115c28488ad11ea 0x235c43481c90d26 0x8de34988bf07a2 0x1a4c0e489b11e45))) (q (q (w 0x6ec0548cf50d2e 0x385c34988f508a2 0x1a4c4348391046e 0x18bc4a88740846f) (w 0x17cc0d684058dee 0x3c8c47b8f970152 0x271c59180850332 0x5640b781710a96)) (q (w 0x115c28488ad0376 0x22fc43488f508b6 0x24409d41ad8d26 0x1314203460d9646) (w 0x21430689c71a2e 0xb1c0548311105e 0x6b41e8838f11ae 0x116c47a823710d2)))))) (q (q (q (q (q (w 0x142445688bf08ae 0x2de402741ad8d26 0x161c47a8f970836 0x1ec2f7852b07de) (w 0x2ad45ef83d10972 0x6b4284869302e6 0x128c57d404f917e 0x14ac0d980971f2e)) (q (w 0xf4446b81c10796 0x23dc45f86930aa2 0x2ba40168ece812f 0x17bc46b85870676) (w 0x1a4c45688bf07a2 0x37747c686f30e8e 0x2a404b815902de 0x23dc47a810510d2))) (q (q (w 0x1074048850f1a22 0x271c59184b900f6 0x1a4c28481bb009e 0xb645f81ad14fe) (w 0x21a462c84050559 0x1a4c0ac816f1096 0x2bec2f9404f917e 0x235c0eb852b10d2)) (q (w 0x15542a883d1049e 0x23d447b8f97009e 0x6ec01680850332 0x6b43498509115a) (w 0x2a457f402d917e 0x21a40ac8f23092a 0x385c187855111ea 0x1a4c0dd8e8d08fa)))) (q (q (q (w 0xb445f81ad0bd6 0x15e4317872e805b 0xd0c08581c312c6 0x15442ab81bb009f) (w 0x12e403d809111ee 0x98c53f81f10aaa 0x1424456802d117e 0xf2a04bc69310d2)) (q (w 0x1ec04b8f970a6a 0x22fc2aa85510972 0x25e01688bf071a 0x1544016838d117d) (w 0x180c5fa891a835b 0xffc28488ad1c2e 0x7c4591854711ea 0x22fc131869314fe))) (q (q (w 0x6b604b81ad005a 0x6b45e486730b0d 0x98c53f81f11646 0x6b604b802d117e) (w 0x161c1c681810aa1 0x6061ff88bf1792 0x1d344db846d11e9 0xf4446b81d716e2)) (q (w 0x22fc28488ad0376 0x6b429c88f70d26 0xb404b81811c2e 0x24b473b87b6812f) (w 0x6b61e888be8303 0x1ccc38f862f0fa5 0x6ec616833d0536 0xb41298509115a))))) (q (q (q (q (w 0x6b446b80971f2e 0x3adc1d441d78d26 0x7242bc8b1905c2 0x37b417586cb10d2) (w 0xa5c4a2829f0b8a 0x1d3c4f789b7185a 0x16b434187db0fb2 0x247c21085a90b56)) (q (w 0x75c10782110432 0x6ec48a88930d2e 0x29fc0f8825f04a6 0xcf401688bf04c6) (w 0x142445681ad11ae 0x8fc04b8f970d26 0x177204bc69311ea 0x864417891f010a))) (q (q (w 0x27bc37e829b0be6 0x247a0d6c8f50152 0x75e10782190b56 0x213c0858133105d) (w 0x1dcc245840d03ae 0x6ec38b8e17035a 0x98c1298509115a 0x2a42f2845708a2)) (q (w 0x25c47a88bf005a 0x72430341ad8d26 0x6b634988bf035a 0x213c4aa840d03ad) (w 0x6ee08581c30152 0x6ec4178e470939 0x6b44e38a65098a 0x98c1298509115a)))) (q (q (q (w 0x179422b8451117e 0x1a4c04b88f5005a 0x5d2016c69310d2 0x127204bc55119e2) (w 0x1a5c78f41ad8a8a 0xe0c757807a8377 0x75e285840715ae 0x23ec4308ddb10c5)) (q (w 0x177c2d28d390152 0x140c79d86ef0be2 0xb428980850332 0x1e22108cd6f08ae) (w 0x107411bc87b0152 0x34dc4d382110a1e 0x29940eb813b132e 0x6ec01683d1035a))) (q (q (w 0xf440f1413b88ae 0x2546aa81d7850a 0xea64ac8e0e8423 0xd3669c80a90699) (w 0x256c1e5c1e30509 0x11410843ff8266 0x102403d89970122 0x355418485ef071a)) (q (w 0x6ec0168c410276 0x150c02283fe880b 0x144409981990972 0x10142c3842117ea) (w 0xb418483d11882 0x2540dd813b1aaa 0x6ec09d8a7f046e 0xe7653f839c8277)))))))) (q (q (q (q (q (q (q (w 0x145a202cd0f0bd1 0xd3669c834d0152 0x78c72b84991969 0x24c1c083d117ee) (w 0x131404a8e3b080a 0x2b42b68171024a 0xa12202cd5514ca 0x78c28380830896)) (q (w 0x10142c383d10836 0x10242b680ad1aaa 0x5c453284c5024a 0x345c1ce8457046e) (w 0x8de09d8095005a 0x155c027c52d009d 0x153c4c188531f0e 0x1314076812d024a))) (q (q (w 0x1a5c01f8fa710e2 0xd32096c13b046e 0x11142218e550d1e 0x8440f184a5018e) (w 0x35bc0498d55012a 0xc1417241b98372 0x6e657481b8846f 0x5bc01b802b094a)) (q (w 0xa1609d812d0252 0xa145c582bd0015 0x35541e881e3018e 0x4ec0158129012a) (w 0x5bc049802d025a 0x5bc0eb802d1872 0xac09480951aaa 0xffa0ebc12d0276)))) (q (q (q (w 0x151c03b8d9d07a2 0xb450381d70aca 0x4a4015812f0012 0x4ec09680391aaa) (w 0xe61c6816f012a 0xac1e5839b0371 0x4ec6aa8129006e 0x2b2c204807b012a)) (q (w 0xeec1e8812d0072 0xe3a0ebc02d0772 0x75c35c85e3046e 0x4ec09780090aa2) (w 0x8de096802d0072 0x6e610883d10371 0xdc01586010bf2 0x102403d813b0252))) (q (q (w 0x15b409680391596 0xe3a108c02d046e 0xe6c49381b904be 0xf440eb83cb0d6a) (w 0xdc015812f0012 0x25409d8d550252 0xe4565840900f6 0xb411b856d025a)) (q (w 0xb3c156402b8422 0xe611f8df70d92 0xe411f8eb7009d 0x2b2c04f807b0852) (w 0x3e1c19588370812 0x10c66c898310a6 0xfc7d3886f116e 0x5409781290056))))) (q (q (q (q (w 0xb434b813b025a 0x39d45a086908057 0x106c2d485ad06ae 0x16dc7b782250b0e) (w 0xb9417f8d6f0406 0x1ac41ea838f087e 0x155c05685f10bf2 0xc2450385eb07a2)) (q (w 0x6ec131817317be 0xac003800d08b6 0x664347402b805a 0xe619883d51682) (w 0xe441a783d51139 0x35ac2d68038825b 0x1f141ec8acb0be2 0x21e447482ab00b2))) (q (q (w 0xf5477c4039847e 0x155c2bc85130396 0x94c53383910d72 0x4ee1ec802d0056) (w 0xf542a28c5f1681 0x102403d83310d72 0x4b42f5802d1596 0x1643ca80390276)) (q (w 0xac01683d90556 0xe611f887911d2 0xe601c83d1118d 0x7641ea83d11681) (w 0xe4477412d9596 0xe60168859025a 0x112462f84951959 0x7fc77d412d8662)))) (q (q (q (w 0x4ee22d8f3310ea 0xe3a0dccf6f0739 0x66434685e90d5a 0x116c09d81f103e6) (w 0x2b2c1988e3b0372 0x32b47ef85a88373 0xb9410185b7044a 0x155c2f886b1071e)) (q (w 0x116c1318bdf0bd6 0x6e42c381f50836 0x1ec09684c50662 0xac0168acb0812) (w 0x2c2c38e3a825b 0x1a3c2db85d30b8e 0xcc40488d1f0332 0x4ec5aa81f48377))) (q (q (w 0x13142c981b903ca 0x4b42fc81d517ee 0xe41ea83d10376 0xb42048acb00f6) (w 0x4ec1ce40398662 0x21430683d107aa 0xf441ea87a11a3e 0xe72096c02d1882)) (q (w 0x1ec0dd8c5f0a96 0x5c4198812d14be 0xe0c1e883d502e6 0xe601c802d1882) (w 0x4b6048804504fd 0x391c24681e31cad 0xe7426281ad0892 0x15b4049812d03e2)))))) (q (q (q (q (q (w 0x98c01583810d72 0x2b2c204807b04be 0x4b41ce413b805a 0x23bc09d85e30612) (w 0xb42048acb00f6 0x2342096c25f04c6 0x6e6277813b87a2 0x32620ddc4bd1905)) (q (w 0x321c1908e3500b6 0x8fc37e8739165e 0x78e0e1886883af 0x16144948a610c81) (w 0xc7418f82c7041e 0x34fa0f2c9c112a2 0x1442108c07b016e 0x8de21082258986))) (q (q (w 0x2dc10884bb0a15 0x12a4508849e8423 0x8dc1088cff104a 0x18dc45c42118b0a) (w 0x2e2c70640b5816a 0x14e4502427f8f86 0x3dfc5994285824a 0x6ba088c4f30222)) (q (w 0x29a2156c31d13ce 0xfc01d42ff8aae 0x1ff46b183f6869b 0xfc49189850696) (w 0xf5446888630382 0x20a41e9826f020a 0xf547d0412b8256 0x8ca095c12b04df)))) (q (q (q (w 0x115c03d86f50bbe 0x2b744cc8ad7087a 0x9bc09583d51a9e 0x9be68785ea8257) (w 0xa741c8812d071d 0x8f4513859d100e 0xf444148b5d0072 0x494431843f0162)) (q (w 0x155c0d688ef020a 0x2994565881308a2 0x2ad43cd817114fe 0xac70b812b114e) (w 0x2f7c22d826e8073 0x13143cd826302e6 0x2ad201cce170072 0x3f640dc412d8986))) (q (q (w 0x41409288631052 0x4b43cd88ef07d6 0xe4261846b0b0a 0x100a01cc12b114e) (w 0x42c277412d8842 0x8dc01b812c835b 0x6e617d81ce825b 0x2c3c4684237853e)) (q (w 0x21140df8862847b 0x5c4004834c84df 0xd360b88fa085f7 0xc2a1a7c0ed07d5) (w 0x23bc6de809f014a 0x47459786f70efa 0x221c069834f11fa 0xbec453886302b2))))) (q (q (q (q (w 0x23ba185c23f069a 0x23f21cec11d0942 0xfc491839d07d6 0xc2c0d886f70efa) (w 0x218c0b880ed02b2 0xd3417d88a71232 0x3e844c8816904de 0x25244b140ed82e2)) (q (w 0x248c1a185571246 0x70c43142fb9052 0xc2c01f82fa8617 0x3bc41486430c96) (w 0x3b42a784a9024a 0x204c6a740ef8992 0x29a217dc4c901da 0x21141378b0312da))) (q (q (w 0x3b42a7855705f6 0x47449188bd0992 0xfc07788fd10c6 0x161401d40ef914e) (w 0x22040048d4f0b66 0x3be26480ef05be 0x15cc177848d0325 0x282c14e8a99009a)) (q (w 0x23442ce8829047a 0x1ec1e883910d5e 0x218c7ec838f06ae 0x179447780b109d6) (w 0x153c572898f0b0a 0x193423583d5114e 0x13242aa80ef0012 0xd4a058c00d01da)))) (q (q (q (w 0x3e8405840ef9efe 0x2468b849c8327 0x3dc0068ae5150e 0x36da16fc19301da) (w 0x3c0c4148cad07fa 0xd5c30083111ae6 0x201c1bf86b510c6 0x211446881d31b1e)) (q (w 0x23f470b881307a2 0x229c22888ef05be 0xb5c57285550aae 0x3dc0c98a8705b6) (w 0x2416380e91a2e 0x3a605880ed001a 0x248c1fe804d1d85 0x36f43c582ff01de))) (q (q (w 0x2554379848d081a 0x229c08e8c8705de 0x201c1ea886306ae 0x23f447785571b1e) (w 0x385c2238acb01df 0x3b42aa8451150e 0xf4401c81938162 0x36f20e9c0e90012)) (q (w 0x177c4aa840d1a52 0x1544359845111de 0x229c08e80ed0012 0x171c2c3828085b7) (w 0x3e946d0868901d6 0x23f40888b330a26 0x229c08e82db0a8a 0x23f403d83d510c6))))))) (q (q (q (q (q (q (w 0x2b2c0e984c50982 0x4460588e1701da 0x444137856d16e5 0x4ea088c0b11c2e) (w 0x127209dc8630392 0x3bc03d41d3824a 0x23442758451161e 0x101c5438ae50aaa)) (q (w 0x3468b80ed07a2 0x3a607480f70012 0xf444688b0f0325 0x1ec2e38fa481df) (w 0x3f6420686df0b52 0x11344008e17041e 0x12b4260813b109e 0x2c447e811d01de))) (q (q (w 0xe3c12983d5114e 0x3b407488630152 0x24074803911de 0xe61ea88a68013) (w 0x2c4088876b0a9d 0xe2074c0ed0012 0x1ec07588290b3a 0x234478188630dbe)) (q (w 0xec41dc83b50c92 0x23bc0588e170222 0x130426280090722 0x260588fa101d2) (w 0xe6170893f190d 0x12058c1250a15 0x8fc3634005847e 0x3b611f86c881d3)))) (q (q (q (w 0x1d6a077c23f0ead 0x8fc43f40f7847e 0x4ee11f875c8223 0x1b020c9c23f0d79) (w 0x8fc5bf426f847e 0xb7e11f8cdc85b7 0x37da17dc23f1945 0x8fc733430b847e)) (q (w 0xd4e11f8e36869b 0x1f206ec23f01b9 0x8fc748407d847e 0xec611f8ab6873b) (w 0x3ada1e5c23f1d0d 0x8fc32a43ff847e 0x10fe11f86ea880b 0x2aa2222c23f0b7d))) (q (q (w 0x8fc02c444b847e 0x127611f8ffc80b3 0x3e211dc23f0475 0x8fc0c340f9847e) (w 0x2e611f80b8830f 0x29d2252c23f16c1 0x8fc00d44bd847e 0x26e11f809a8037)) (q (w 0x2fa1f3c23f07cd 0x8fc17c40bf847e 0x8fe11f84ec85f3 0x3e44d0805b035d) (w 0x1e543a786fd0dce 0x229c414857914d6 0x4bc094855700ee 0x12a42a78ae5020a))))) (q (q (q (q (w 0x2426188871212 0x1de0e487d70a26 0x1e2c09b817f0af1 0x316437b86f30dca) (w 0x72419d810b04ea 0x5fe22b843c826f 0x21465682f5124a 0x4dc414809108ea)) (q (w 0x1dc0ac816f108a 0x1f5c28983d111a2 0x218c26183d5114e 0x1dc55a879a80ef) (w 0x14a03bc0090986 0x162c05f4053801a 0x9e0e18026817f 0x2cba09bc51d0aa5))) (q (q (w 0x219a13ac11d1fde 0x20c2260cca117c2 0x13ae42a88690e5a 0x13b62c781c700d5) (w 0x153a167c2cf0641 0x131c2a044ef8986 0x271c0b48f228a13 0x130c254806f171e)) (q (w 0x145e02086e880df 0x5a4406890d138e 0x21479181c705d2 0x1bc254899915ae) (w 0x20bc43481b70986 0x213a037c02d03c6 0x8220f1c25312de 0x1fbc3c5857d007e)))) (q (q (q (w 0x21a408e80988a57 0xf5429540999206 0x125c0598c231cb6 0x26604c88ad1206) (w 0xcf434086310639 0x16a480b8a0e8a57 0x72447a8d750826 0x144c190820f10d2)) (q (w 0x155c4f5452d881a 0x13cc379878b0af2 0xc2c22545358392 0x6cc0d780a50796) (w 0x103c09d81110a6a 0x24541fe845d0392 0x12cc25785131126 0x14b41ea88ac8897))) (q (q (w 0x1bdc45f86351382 0x2a40d98a1b089a 0x20bc0e088f50a26 0x724054844c8383) (w 0x144c47a81c10896 0x13f468485788383 0x1d1c3a6877b136e 0x23cc1a1881e8897)) (q (w 0x11760c986c28687 0x235a257c5851041 0xa02259c8690392 0x125417742819bda) (w 0x14d628d8afc8a5b 0x11b417984370b79 0x1d1c3c583e107c6 0x154e5c58ce48a87)))))) (q (q (q (q (q (w 0x230478b8c091031 0x15f62fd807a8acb 0x164e094804104c9 0x214a2cec10100f5) (w 0xf4402145a59e2a 0x177c2a045ab9e82 0x15b435c83d1121a 0x16ae1e985ab1e82)) (q (w 0x70c2d583d100d5 0xebc1e2806a8b57 0x105c0e18f410b56 0x16ae2c28c10882f) (w 0x7ee094805303f5 0x14dc042846f0815 0x5544a18195028e 0x336c0fd814d0316))) (q (q (w 0xae456d804b06c6 0x22520a3c1b7082e 0x36520c5c3bd0782 0x2240fe81a50292) (w 0x65602185408293 0x1502237c3d31bda 0xf040c58ded0d26 0x51c1e983c5077a)) (q (w 0xd740a3846e8317 0x105c0db818b07e2 0x3194174814888df 0x5260fe80410122) (w 0xba40a2899701a1 0x14c0b681a10336 0x105c23780890292 0x5160db818b07e2)))) (q (q (q (w 0x3ec2ed85371b65 0x105c0c58145024a 0x2c720a2c3d1036e 0x1342ed41498252) (w 0x66a0c5c0ff19b6 0x62c0ff807f02da 0x5261ae80ff0292 0x33441e986970a81)) (q (w 0x105c1e881491bda 0x5141598147036e 0xf141de8f288293 0x5141598149075e) (w 0x6fc6bb4145828e 0x126404641479dfa 0x1ea046c0850296 0x344147843b0c16))) (q (q (w 0x7f40a080811492 0x206591850b0a0e 0x5141e88695106d 0xbdc0404141837e) (w 0x130c2858125064a 0x504425808d04b2 0x6dc1e882b307e2 0x51420b8adb028e)) (q (w 0x2b40b24081837e 0x1b544cc841b024a 0x19ac43041418986 0x26640a0840d020a) (w 0x3c8c04686970daa 0xf4c06283310d2a 0xacc1f8836710ce 0x51c0db83d10b4a))))) (q (q (q (q (w 0x2040a2841715b6 0x218c141806a811b 0x51c04083d1011a 0x2060a2841715b6) (w 0xeb4035408d87ca 0xb0a0a0c0810786 0x3f464f41498a72 0x3f6072815705ee)) (q (w 0x14dc04284c302fd 0xf3c02583d301fa 0x5140db8d7707a2 0x105c04681410102) (w 0x2340a28288811b 0x3d847a18586811b 0x51412c808c8283 0x62e10783208297))) (q (q (w 0x2cd411580071b35 0x16c20fec5d504a2 0x2140fe85ff0b0a 0x52607e81490a6e) (w 0x7f60df83c30205 0xae402583630291 0x6dc0fe8147079e 0x2040a2841707a6)) (q (w 0x2361e8814b011a 0x1fac28385a3163d 0x18941cd85330976 0x20414586211756) (w 0x2341e882bf0296 0x21407e4149882e 0xf3c0258363142e 0xafc1e88149028e)))) (q (q (q (w 0x6dc040814b011a 0x2060a2841707a6 0x40a046c5391b41 0xc0c0ab40fd8bda) (w 0x2b4261804d0c86 0x11f404281498c6e 0xefc12c897d0c56 0x3f420b808106ba)) (q (w 0x5220a5c1b7028a 0x23c44be80ad0a6e 0x5140db80fd0296 0xf4420b808106ba) (w 0x13b401884808103 0x81c10182c507a2 0x342c1de83f101fe 0x6dc20b835d0102))) (q (q (w 0x167c023800a81fb 0x14c00940478252 0x2046858417024a 0x5b40b48012828b) (w 0x1b427341499a16 0x534028814906be 0x11c0a283e502a2 0x342c20b81b70782)) (q (w 0x1ea028c0fd0102 0x53c024802f149a 0x4a4023808f010a 0x1440cf81a50292) (w 0x2046858417036e 0x4a46c5404781fa 0x110428740498a6e 0x14dc0248145029e))))))))) (q (q (q (q (q (q (q (q (w 0x342c20b81b705d2 0x200a023c0470102 0xaec15a8a1f038e 0x2c00780128093) (w 0x4e20d807a801f 0x2041e8869b09d9 0x20340e3886880a3 0xd9c0fd8b9a80db)) (q (w 0x21a047c5391862 0xbe0aa850f005e 0x3c017805300e9 0x14e41b38c31011e) (w 0x11c07d80fd036e 0x3e0408d0b082e 0xbe20b81290289 0x2662029c40d0449))) (q (q (w 0x19246ac8075810a 0x3c080856d0d6e 0xf1407e8047005e 0x204028806d1a16) (w 0x7cc3e4400f882e 0x11ec063402f83ea 0x145c0424047819e 0x6dc4868f3b0bea)) (q (w 0x14625887d7001e 0x14417485371e75 0x146007849b0fae 0x3cec24d809105d1) (w 0x161c63b406d801e 0xd401980070b52 0x5bc0288b8f0a96 0x126c042808b0192)))) (q (q (q (w 0x17d479d8041036e 0x186c6674033801e 0x2e3c2a584830066 0x324068853900da) (w 0x6dc24d80850116 0x3c2fa8f3b0082 0x3c187849a8067 0xd45658354806b)) (q (w 0xcc4c581a101fe 0x6dc042808b01a2 0x17d4020849b00da 0x2962019c00f1e76) (w 0x22403d800b083a 0x365406440358116 0x53c0aa8101006a 0x4a402080330b26))) (q (q (w 0x6dc79d849b0bea 0x3c2fa4033801e 0xd40208f3a806b 0x1ba42f54035801e) (w 0x554123859508f2 0x24403d80470b26 0x4a40a781011b2a 0xcc24d8f3b006a)) (q (w 0xd60db800f0bea 0x20c12785030a99 0xcc79d80350a66 0x2f3479d4047801e) (w 0x25742614051801e 0x3c79d8035010a 0x126c6fc804700a2 0xd42998083049e))))) (q (q (q (q (w 0xce00780331e76 0x13140b4865f00dd 0x126c79d800d024a 0x2b5c03d4035801e) (w 0x14609283ea808f 0x10c34b83171e1d 0xd44c2873080db 0x1b424d8fd10d2a)) (q (w 0x3b8201ac033001e 0x1cc4026884700e6 0x196c57281d305d2 0x6dc0b784c309de) (w 0x17d424d8f3b0066 0x66a037c035001e 0xe3a039c0ff0766 0x20e1ea808185ca))) (q (q (w 0x54c398816b04ba 0x6dc1038089076e 0x126c79d80350066 0x21e037800f0bea) (w 0x6dc01a80730105 0x20c1dd802c8107 0x126c0b5800d00de 0x98c01a800f1e76)) (q (w 0x91c2ac400d806a 0x674008804b19b6 0x59c09280fb00e6 0xcc0db800d0e62) (w 0x17d424d8f3b006a 0x6ea006c087001e 0x12c03d801105ae 0x59c09280fb0f0a)))) (q (q (q (w 0x22c39880850ba2 0x17d4043800d00fe 0x3c0db8f3b0936 0xba006c0350066) (w 0x7d40ca400f83fe 0xce2ff86628023 0xd6002876708a9 0x292c19082c709e9)) (q (w 0x8442a404b8432 0x1be2468ace8043 0x77a039c0b915ed 0x2b9c0d9837502fa) (w 0x258c3ed84d10dfa 0x22e432586810872 0x4341a58017095a 0x1fe35084dc802f))) (q (q (w 0x20e39c8ea30639 0x21e6bc8fc515ed 0x20e3ca80830f15 0x27043be852b09f9) (w 0x12fc49c408b92a2 0x31e256844c811f 0x17da068c3611dbd 0x79c14d40fd8e8e)) (q (w 0x1e3453440ff83d2 0x18dc1e38dc48203 0x17e02f889c821b 0x29a44794125823a) (w 0x17fc25341459b4e 0x3fea0a4c53d07fa 0x321a0a5c4970a6a 0x3b43cf414d9d8e)))))) (q (q (q (q (q (w 0x148c09d414f841a 0x4741088f3482a3 0x17dc44e4153820a 0x37b20abc8c711e6) (w 0x18620b3cc4712fe 0xb820b4c4950a86 0x7940d7874906ea 0x1674126416b8a7e)) (q (w 0x2dc2c2892917ce 0x94c300860882db 0x83c10f82950b2e 0x15742bd4195861a) (w 0x127404d419b891e 0x66c1a286cb033b 0x3342b3839a8343 0x111a044c1db0112))) (q (q (w 0x3f0403d818309c6 0x19c2066c8d31db6 0x125c255857b0aae 0x17e41958f2f0176) (w 0x2b45c540bb917e 0x1e5405d899d1f9e 0x564066829d097a 0x9f445b886f0bf2)) (q (w 0x60e34b88bf0656 0x17dc3a689b70175 0x60c4608897117e 0x3a5466840bb8d2e) (w 0x26740568b8b1f9e 0x22fc0d2c5f9017a 0x1a5c05d8183112e 0x60e0be81868177)))) (q (q (q (w 0x22f413e8043106e 0x29ba0ddc8b710de 0x74e3a682f9136e 0x10c41b81bb1c7e) (w 0x22cc24a88c1116e 0x74a0ddc69b117a 0x29477241d3892a 0x369c1ce81930f2a)) (q (w 0x5f60be815d02b6 0x270c588852907fd 0x114c294815083bf 0xe7404f888915fe) (w 0x3214361817d03be 0xf8c1d1839f0562 0x10c41b81d305c2 0x1a6c0dd88970592))) (q (q (w 0x1254460886f116e 0x22fc05d88bd1166 0x5463dd81688177 0x32a05dc6970175) (w 0x2c64534869f069a 0xa6a065c7950fb6 0x1c2c0c9821d00c2 0xa94670811b022a)) (q (w 0x12f466f8ce70362 0x32c3a789ef0dfa 0x22dc2cc83151e3e 0x230c30788c110de) (w 0x3b240f2810082fb 0x5f444b82c9024a 0x3c479a8f931186 0x40646080bb086a))))) (q (q (q (q (w 0x164228877314a5 0x3c7c038c2ab00e2 0x5f624a886f116e 0x2ec2c28101117a) (w 0x64e34a892a8203 0x31c09e41bb81e2 0x5641e5865d0236 0x136453440c78b0a)) (q (w 0x1e2c07b81df972a 0x1bcc249848f12a2 0x31c0d88aff0dee 0x338c67086e10f5a) (w 0x146c0548599068e 0x2eda07bc29f054a 0x194c21489510b76 0x1f1c361807b0e92))) (q (q (w 0x19741ef89d50f56 0x16640ac8375018e 0x31e34a88930b0a 0x1a0434181b907bd) (w 0x1bcc24989510e8e 0x31c0d88aff0dee 0x224c152829f01ee 0x146c07086950da2)) (q (w 0x4042cc81bb0152 0x3cd42c28bc90c1e 0x31e05d80f1086a 0x223c491849500e1) (w 0x13da038c0a91222 0x2f140f740e18cea 0x15b40ed816d002a 0x16145848d630796)))) (q (q (q (w 0x77c4e440f7910e 0x124c24789510f16 0x6c457f86f70de6 0x338437087ad01ee) (w 0x16641a583471052 0x38479a851b0152 0x221c2c28b09016e 0x3de14f82a51212)) (q (w 0x15b45f38bc51431 0x22040ac8d63084a 0x73a0dcc5851612 0x1d1c34183df0726) (w 0x1bdc379849312a2 0x3dc0dc81b115fe 0x1b444438a99053e 0x38479a851b051a))) (q (q (w 0x22042cc8b09016e 0x353a070c0a90b0a 0x161403880e1051a 0x38606381010176) (w 0xbc2038c58500e1 0x12bc04184ad05fe 0x146c00488a7195a 0x3de2c285411e6a)) (q (w 0x1d3c40982e11069 0x12b40ac815f06ea 0x11b417e8b110f2a 0x1c428d80f7092a) (w 0x3de2c285411e6a 0x353c19e808308d9 0x1c428d80f7084e 0x3842a08f35024a))))))) (q (q (q (q (q (q (w 0x40405d8585018e 0x20e078828680e3 0x345c4948a711065 0x844096849f065a) (w 0x88c43d40c78b0a 0x15b40ed8bc502da 0xdd41b982e71982 0x3862c28b091102)) (q (w 0x10947ba818902e9 0x368c2468a91000e 0x65453782a117ce 0x1d1c3a68961136e) (w 0x23bc47980e11c7e 0xa1c58480b71102 0x22cc04180c71e6a 0x38605d80710b0a))) (q (q (w 0x146c0708017103d 0x1c447980c71e6a 0x146c0b540178176 0x2d042a081531e6a) (w 0x20c4778017113a 0x161403888b311e6 0x47404540178176 0x20e00b8f0e80e3)) (q (w 0x20c05dc0f11aa5 0x3a02070c017115e 0xdec4f78403041e 0x379c57f8795081a) (w 0x35bc79a851b14de 0x86c46a88af018e 0x5c46380e111a2 0x62c20140f78106)))) (q (q (q (w 0x1e5420683790e72 0x146c5378af71622 0x22642a081531e6a 0x86c041858501ee) (w 0x5c46a88af01c2 0x9c41008dd4802f 0x115c1118be71b46 0x22040638c771786)) (q (w 0x264425740838b0a 0x31e2c2865d097e 0x5a070c1e50e91 0x2c240b640f780da) (w 0x20e2c280830446 0x334c11087ed1e0d 0x2c2405b816d05c6 0x20e04184af0b0a))) (q (q (w 0x354a080c1c9002d 0x2ec457416b8ada 0x354a05dc0f70202 0x1cc402080bb0106) (w 0x6dc0b58bc50e1e 0x17d479d849b115e 0x5e07b8101002e 0x248a041ca691181)) (q (w 0x2c4a05dca69028a 0x127a07bc58b0b1a 0x6ca080c1f303ea 0x12a479a41198232) (w 0x79c14a8886828b 0x5c2c387c082d7 0x22cc2c3817c82db 0x1a5c00b816d117a))))) (q (q (q (q (w 0x9dc0c8416d917e 0xd241ed8da90c32 0x3c3a0bac5af068e 0x17dc00f416d82da) (w 0x626097812282fb 0x22f400280a50309 0x56c5fb87051166 0x414228883702ba)) (q (w 0x12a432d8813088e 0x230c43781590986 0x20dc18586988317 0x646091801510de) (w 0x11446b389f11c61 0x15b44098551095a 0x104c0ac851b0322 0x22ec0c58f351166))) (q (q (w 0x5c0b688c11186 0x379c0d58af68323 0x17da0cac51b092a 0x230408e851b0896) (w 0x20da0dcc8971e6a 0x1f6c25684a51026 0x47428d8eef040a 0xb240dc88bd0b5e)) (q (w 0x62c79a8191112e 0x5c46088c31176 0x37520c5c15902da 0x204c62386b30c72) (w 0x183c4248e3d0ada 0x6e60c484a88323 0xf8453381ab0895 0x3f0421241bb82b2)))) (q (q (q (w 0x3cd40dd829d1596 0x56409181070372 0x2ac20e7c37b06ea 0x17e453c86b90c72) (w 0x5640e7819083bf 0x94444a419182be 0xd4419885ad041e 0xf7c2cd85a10792)) (q (w 0x1d3c49d812703b6 0x1e543c5829d105e 0x2b0c05784a3008a 0x73e2ab82e914d2) (w 0x18ea0f7c76f1c65 0x153c2a884ad08a2 0x163c3cf820d039e 0x3cd404c82df17fa))) (q (q (w 0x48c0dc8015020e 0x224c48f837502b2 0x24ac143815f1096 0xa3449140998322) (w 0x104c0ca419191e6 0x73e5198d61108a 0x33d424a81ab05f9 0x7cc31d891883e7)) (q (w 0x7ee4a983de83e7 0xd240fc82af0375 0x16bc07481fb068e 0x23bc47688e910f2) (w 0x1544256845103e6 0x3cd40e7856d1026 0x48c0dc8107002a 0x5840b1815f02b2)))))) (q (q (q (q (q (w 0x561bd83750322 0x54492828d050d 0x62c0b680170132 0x41408e8144802b) (w 0x20d40a2ca850133 0x77c40941918b72 0xcf40a241bb8ada 0x25ca0a2c92b084e)) (q (w 0x104c280877f0ede 0x248c455811d11e6 0x29ba0e7c451123a 0x1e2c17081f39b9a) (w 0x15c3c1877b0e9e 0x12b479a81cf0a36 0x204c0dd855109de 0x540c881450ada))) (q (q (w 0x62c0af837906ea 0x560b6801702b2 0x5163a3817507c1 0x26f20c5c9e907ed) (w 0x16420c8c5f917ee 0x73e5fb8191091a 0x17e44de41fb8152 0x130c56b80ad031a)) (q (w 0x177c1fa8046831b 0x10f41c8816508ae 0x2b5c1a782e1015a 0x7c2a084a91332) (w 0x130c0fd41658986 0x22f478f852c83f7 0x7ee45984c303f6 0x8c2f5829d1a49)))) (q (q (q (w 0x1dbc805848d0bf2 0x6c444686f908a2 0x7ec79a84130152 0x1c1a0fec8bb1166) (w 0x2a7c2fe820d0ebe 0x278a0ffc1b10dee 0x1c140028f93022a 0x27c0528f3510de)) (q (w 0x3cd420981fd03fe 0x230445d88b303f6 0x344c0ef854c800b 0x3f0401183f3015a) (w 0xf82011c5f90466 0x8a04fc3e906e6 0x1bcc3a3809f053a 0x48a04fc16d0362))) (q (q (w 0x155c1738ac3020e 0xe6c706827f021a 0x8cc14e82bd056e 0x355447985f90046) (w 0x54002809f0152 0x11a04fc01702da 0x624183809102fe 0xa344798d390076)) (q (w 0x248a086c4c30256 0x3e9427d412b87da 0x2c9c228854d095a 0x4ac14682ff1b7a) (w 0x1bdc3be810d1e6a 0x1bcc3c586f90ede 0xfb4477412b8362 0x28e40a2412b8256))))) (q (q (q (q (w 0xdf20a2c6f90de6 0xe5412a8e3f0e7a 0x1f439581f905a2 0xd240a281af022a) (w 0xec0838ab9068e 0x23b447488790556 0x4ac05488f311de 0x1418a810d1e6a)) (q (w 0x5b400a8017013e 0x2434228888c800b 0x2b5c28882e9081a 0x48c0dc818919b2) (w 0x27e143807d8986 0x41c53489951acd 0x2234086c4510246 0x1e2c04f8f350826))) (q (q (w 0x6c437b86f30efa 0x24ac58d8287123e 0x540b68017000a 0x27e26181ce800b) (w 0x155c2b683e71091 0x6c404f8f35154a 0x223c488816d002a 0x22ac4608017123a)) (q (w 0x2292095c0a9000a 0x1df42fb81250942 0x1d1c0be8f350dee 0x51600b816d0de6) (w 0x6420bec11d0941 0x6c20bdc4c302f6 0x5409581450152 0x49479a412b800a)))) (q (q (q (w 0x6bc082818d028b 0x4ac0ab87470de6 0x1400a816d002e 0x62629689228257) (w 0x369c28985570b11 0x5fc042418d88da 0x266456b882d02ff 0x1bf40d781050216)) (q (w 0x130c491818d0f2a 0x62c0c688bc839f 0x1d1c3c58165020a 0x1ea0b2c01f067a) (w 0x10f422b85df0466 0x1bcc0d7810515ae 0x7c2a081cf02ca 0x12540e641658986))) (q (q (w 0x2c5426780bb081e 0x248c455841304ea 0x1400b8911123a 0x1e2c37c876f0256) (w 0x73e00a81af0de6 0x146c250846d1231 0x1df43c581cf03bf 0x4940d786f70de6)) (q (w 0x5400b81651e6a 0x4ae095816d000a 0x266456b817f103d 0x22cc0c581050216) (w 0x596261801f067a 0x22cc5a081250315 0x59479a816d113a 0x1400a812b11e6)))))))) (q (q (q (q (q (w 0x1d3c3fb412b82da 0x15ac2bc81030f2a 0x21422b890d0aae 0x3cd441789990a26) (w 0x62c082811d0216 0x230c49588ad067a 0x5b400a80050256 0x4bc22d8870800b)) (q (w 0x56254865b1442 0x2ccc3bf845103dd 0x43424541038942 0x1bcc3be876f0f16) (w 0xf82086c6f70df2 0x2c64353834d19c6 0x1d1c3c58cdf0106 0x4ae460886f116e))) (q (q (w 0x1dec2458a451acd 0x40c0d5812b0fde 0x22cc45d88c11f26 0x56400a8f3517fa) (w 0x18c01a40158d36 0xd672d848b08be 0x22cc4608f1f00f9 0x5c0b68005002a)) (q (w 0x2c6c08681b080c7 0x2ff445988bb1182 0x5c00a80631e6a 0x560b680050d36) (w 0x5201ac11b0069 0x4200ac0050d2a 0x2ba008c12900a2 0x4419185650d42)))) (q (q (q (w 0x225c460869b0ae6 0x2b9422d84770aae 0x130c254865b09de 0x540b68005002e) (w 0x1a841d5401182b2 0x23047c98ec912c6 0x1400880639e6a 0x4600a82c9112e)) (q (w 0x34c28987d711c1 0x261436286811be2 0xe94350821512a2 0xab437b820b0742) (w 0x1a6c0d783f71f7a 0x230443788b7000a 0x4416488971176 0x4600b801502da))) (q (q (w 0xbd4486856b106d 0x2064289808508ae 0x44082810b1332 0xb2444b800502da) (w 0x225c1648063002a 0x1434a8015000a 0x57c0dd8838800b 0x432008c8af02b2)) (q (w 0x27c0d88f35116a 0x5c46788d50152 0x231c34a88d70022 0xf5c0b68005115e) (w 0x3cd445a81948023 0x10bc1914015918e 0x261440988990272 0x5426181b90952))))) (q (q (q (q (w 0x22bc0ac815f1072 0x14b200ac8c7119e 0x23440b684c31ade 0x2c42031c005118e) (w 0x3cd203ec51b0172 0x86c00a807d00c6 0x5b4463801111a2 0x5c46788d510e6)) (q (w 0x8cc1cd4005800a 0x12008c5f90f86 0x64c46040158392 0x25fc0088d7c80c7) (w 0x33f203ec56d188e 0x146c3dd87bd047e 0x1f94256865e813f 0x1acc35c864b031e))) (q (q (w 0x25942b6800d1cc2 0x984309829d0be2 0x234410d85af013e 0x2f1443a804100fa) (w 0x74259856d0e1e 0x231c45a806d0d2a 0x233c24d88af10e6 0x146c2fa8f3b002e)) (q (w 0x34730801511aa 0x19941cd4005800a 0x562fc89a70626 0x1ea00bc03f0009) (w 0x3fc02c401d8cca 0xac41f140af93de 0x30e06188b28173 0x46205cc3390171)))) (q (q (q (w 0xff440f40a5814a 0x122420880ee8207 0x1be422a876f0ece 0xa2077c1b3030a) (w 0x2dd42a8410d8a26 0x3d8413d8eda8233 0x1ea095cab114ee 0x774813412f9792)) (q (w 0x520b2c4c30c9e 0x171c03d40158b82 0x143c25c801282db 0x5fe04280138a16) (w 0x3cd434b881912ba 0x62e082811d0216 0x30c24b81a51e5d 0x1ca404b418f917e))) (q (w 0x157c2ad84510222 0x63c2bd84870aae 0x1bcc3b7878b1632 0x20dc6738f1f0df2) (w 0x1a5c45b88c10086 0x54c04bc32b0316 0x223 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,136352328269855),(4,16107331696),(5,98967590600839),(6,1761313),(7,9298275986130812846194),(8,1139543208218468466),(9,1040450275608461462),(10,1139547611097522321),(11,12886425631),(12,14362787926),(13,97019986728699493968183313),(14,1139547611365736648),(15,118209714733110),(16,9150449851754152353856),(17,1139543209359573106),(18,121510062112822),(19,391857153348198425),(20,1139547609688113266),(21,14429347855),(22,16913195123),(23,76171477031510404481728626),(24,139104395960353),(25,1139547609688023154),(26,454634357781584769180290890491044569432078),(28,299607786041985620508739362830),(29,1117024664419754118),(31,2039994),(33,12483534963),(35,968390482211733654),(36,8892199937224012333089),(37,886458763679773548575596142614),(39,4464630030376085217305),(40,1035946122064060530),(41,118207567249479),(43,12618608874393092939858),(44,1072086299564922604850210136078),(47,6863008513227921547287),(49,138555109621880),(51,9187564045975429071030),(52,126450682552335),(53,16912957470),(54,105565599457313),(55,596758430023418982762189094944),(56,1042382087327481035551121268767),(57,2312449737063961341988688768548896),(58,968386080339574898),(59,1080982120619196528),(60,1121520565586559090),(61,14228750536),(62,76473450286046273153679424),(63,37783396389401997989052448),(64,465521978768795551508016021619),(65,106394622548868041376481312),(66,119311441690777),(67,72544035075516254988255254),(68,72844163912380725442257038),(69,1042382087327481035551121268758),(70,1139547609352282265),(71,136904366006386),(72,118210990121095),(75,74961924049601818945388575),(76,6862882412438422282263),(77,123323420671525002253295648),(79,913636323205020597602447122466),(82,10551893424771143294983),(86,16980353224),(87,130869909614858716278153230),(88,972895731106128019),(90,1117019715275235442),(91,127008157302898),(92,11806425149669825126432),(93,12987624852546682282016),(94,139104395567159),(95,4132543599405718667321),(97,131953878245434),(98,12214255649),(99,1040448624394682482),(101,71780847373201256789206010187865514016),(102,9335169526507584569459),(104,75263602079690012673384598),(106,708186330525489717430808944659),(107,6957173539756478022558477596229657),(110,56831271426894235268499945912483307554),(112,97024819964834275916177430),(113,1085494517279621265),(114,534854176828936409132123234440),(115,1139547605325471858),(116,1823976541990764550),(117,9187428918740993122419),(118,1841990940500246534),(119,1260132316669205501956155519003558482098110474),(120,139104396042354),(121,108208048433061136637419590),(122,7969961829221534875678),(123,202317723639887),(124,29233222134314316329594321042099601097795785900042),(126,124528694558242137040150560),(127,20267163662),(128,968354193495605362),(129,1121515617917714456),(131,837743755846893657),(134,1139547609687277657),(136,74961924049568832053043223),(140,1135039062660956314),(144,117659959230487),(145,126456119214201),(146,6863008513230136139799),(149,139104396001466),(150,127008022519922),(151,132506319487176),(153,968386083359498375),(155,463918595676823577),(156,7932964726946336424000),(157,1837523629186318408),(158,9298276032865023705202),(159,76171514199764863985320051),(160,76473450290565817512042611),(162,7896044233141587795991),(163,810742502202245153),(164,1139547609486270578),(165,36573216132613322825711633),(166,26296202859673312393682958),(167,4206303523861793161222),(168,68457675951880885056771376458869522464),(171,792358098851404534866204278816),(178,1139547610359193714),(179,76473450443706896271777906),(180,560846487607681651635397153485181340106784),(181,1360219033223643171),(182,1121524415823773900),(186,61147003124512628422653508916955521058),(187,119309226369078),(188,139102516559986),(189,76473708761179823700836466),(190,103367622153035227825889311),(191,1040449725114032278),(192,2515318405289232470214283121492002),(193,2292159897099179122817798710206491),(194,34155069322960886986620942),(195,34155844167302616885510175),(196,614090802782898480446601158670),(198,12987476164491155726368),(200,76473708761179823701377232),(202,299615644871555431480852471835),(203,1139547610761756872),(204,136903762043084),(205,1585335793613381664),(206,1010265462141132813510994296857),(208,479138343840552070405467397469908809023513),(209,2398324453952106733582),(211,9298194926832661831741),(214,2914878327861008392217),(222,75264635128894884081246356),(224,5111783779848586090797310050295830),(226,292764764185214993),(229,1139547609419481166),(230,826974172819597133426425659462),(232,1139540461721452699),(233,794794986386243217566141251613),(234,139104395927756),(235,71946777681972486200700469567958466566),(236,1139547611097301070),(239,7140255004016294413472509299261462),(241,76168635980662093335748630),(242,127247965455200005283831830),(245,30238918754318),(248,94018043199622),(249,106394327382964406432743456),(250,124804368777350),(251,12886425655),(260,1135043459901522009),(262,23757471843),(264,127008022642802),(265,299615645461887276137289482254),(269,131954280898624),(270,10847144912192706764806),(275,126456052383911),(276,869298093384007814),(279,31435871731116144759070751),(281,139104060350578),(282,10588822941716185341966),(283,2373319253934111589753369781477410),(284,9335174025160148033689),(285,124836680667673517824933919),(286,131954281152545),(292,9335133469124001595504),(301,1342104577746755594),(306,7969808679346279465096),(311,1769933346462318598),(316,1771076599854733115406),(320,111062755410088),(322,136903627317395),(323,16912957518),(328,103366958025213128301256783),(330,1360149214235279398),(336,1040449172807925874),(353,1139547609419292786),(358,1121528813937164464),(359,11437499269896189689875),(361,11289920815357093109778),(362,14027432106),(364,102816485367922),(365,309519165997517732022256468002),(366,136353804386393),(368,11806461178467179749408),(370,819754100241612915),(372,14832697501),(375,7747992842361058353166),(378,562998336295469085),(381,7626493056676983223126425174900808),(384,1139547610090487922),(386,139102986346675),(388,139101778436253),(391,120960037904541),(392,2398324455051618361358),(393,9335174031760506552529),(403,235851418894368),(404,4868347791147642144683789977378842),(407,131957033410763),(417,1116976275706552375),(422,1824026575273435208),(424,55315034689386229911437448),(425,50180385232885341968700090921890496518),(427,16107044879),(428,100953866267494516076961823),(429,9335174016363585175666),(434,1657386792527724609),(438,76171514199764864320847987),(440,121510330515570),(450,1121530462801936498),(460,102264782405665),(461,132505379938449),(462,14351814606019314769930),(468,1035927976698765327),(472,247605841542286926641138581510),(486,1342132616232787978),(494,124258572779658),(503,9298280541962477576307),(505,1085497266796888209),(508,86446091993499562355712026),(509,2454456322406842444385121481343014),(510,136903761952921),(513,127006881923186),(514,4237311745521495003116912528498490324432592930),(515,118211594109078),(516,139102651064474),(517,114912522731674),(519,391856603189739542),(522,1121528812594897041),(524,14228742344),(529,4169450592853186543648),(530,1139522869333803122),(531,138550948839478),(533,1860030631871299615),(534,7302553929377092452842147573727270),(536,1139547061341593715),(537,61146921975065661993044060364001869858),(538,132506655055986),(542,139102315430088),(543,17530678889124769464139782),(546,34456525915544701768908806),(547,139102315413658),(548,7748326109286393708558),(550,26599578134303431016497166),(556,120960037904523),(558,247603725516224686323537100806),(561,13245271208861257801798),(564,562998336295403549),(565,124258908258418),(566,1585329197147611168),(570,1121514514984001650),(578,1040450825297166450),(584,827043686792081226203111088138),(589,12886179873),(591,124259243802738),(592,12618117938602933084182),(596,118207835979890),(599,8523341620242357043314),(601,138551351017505),(602,19647110820264355939172366),(603,1522279351851835410),(606,1072086300081508007804458500127),(607,14295916658),(608,614076294639919340379128987678),(609,14430134386),(611,1017931725836279922),(612,14161174642),(613,963886882650996851),(614,98967590625448),(619,1116992773347090489),(621,76171477238713925323776114),(622,4464634533977860276256),(623,136355549880457),(624,4169450606597081890848),(627,111064097464474),(628,1121531011081502901),(629,96723363592960381536174110),(631,120960708722802),(632,13023964330318157512736),(635,8523368657785053610098),(636,4169360520860639100960),(644,1017931725500735602),(656,1139535512979595432),(658,127243907144476693860114454),(659,117657945448526),(662,7748141461148761579534),(663,1121498023584948377),(664,1121522765482598514),(672,1017931725769457778),(681,76473450412160808427782198),(689,1044962122311057585),(695,53175245745567444087558085030015401998),(698,1121528812863619241),(702,132507057684680),(703,139104395788476),(705,9150580471538992431218),(706,15504007282),(707,15436898419),(708,120960776331378),(714,98967926169768),(715,98967590600871),(722,102265050841121),(725,1044962119358152818),(729,1139547609016713330),(731,9335174015815440072885),(732,9150404801458388541468),(747,1117024664621465768),(748,626472924366146531271154008233),(755,139104394649649),(761,10551893424771143295001),(762,12886081569),(763,96723400707105666021908512),(772,129757875617906),(774,972895730703474823),(782,1040449723906310258),(789,1139540460714762354),(790,130568453148416927244681254),(799,124808731189362),(802,1099002567986659442),(804,1117027411990839411),(806,842271545871089778),(807,139104933027954),(811,864791192133902366),(812,136905641074802),(813,118211057238130),(814,124259109388402),(815,1139526167331815457),(816,9298276030116244635762),(817,1139547610761887858),(822,139103052914721),(825,76171514199764863649734771),(829,127558852591730),(837,124259109585010),(844,224308694499386),(863,36573843362457421347078166),(865,14315123789751604543522),(866,2312442300355490579888528234397714),(869,15089887040847405711394),(870,12323339334091656585295),(871,1121528813870317682),(875,31133455808771750302711839),(877,11437274089914821189654),(879,139102583890035),(881,132506721067057),(882,3449113),(883,3547417),(886,111063224967282),(889,3383583),(894,3547423),(895,14647165183078376472610),(896,14794739135668052885538),(898,217711624732730),(899,219910647988282),(900,1139547609419415666),(901,3186983),(903,120956816351346),(904,3186987),(909,2398346971950981890080),(912,3481903),(914,4169432579003291844622),(915,3186995),(920,864771402066083873),(924,3547447),(925,12885540897),(927,76473745650164368942637170),(929,292766963208470545),(935,3547457),(936,124259243827314),(940,3252579),(951,3481935),(952,3514703),(955,13557383267),(957,3383639),(958,3449175),(960,3514711),(963,9664323599),(964,80273610948638),(968,4169450606598893985824),(969,1049465171511795922),(971,1035908187906162790),(973,1080944184179867760),(976,1139547057717354611),(978,1400676665629884454),(986,75264524642103368145567896),(991,136352327729185),(992,9335169526510940274803),(993,139104395853993),(996,9298276030114096889970),(997,1044962121505898610),(998,157782737469454),(999,4316799350066922192914),(1001,1896081971361808440),(1003,118761685311602),(1009,1139547610761625714),(1011,65288783476248604570755208),(1015,3383631),(1017,9335169523759611019379),(1024,26297162157928485549760526),(1026,1035927979517337616),(1028,1121511768487010418),(1033,139102315061402),(1034,1135012669683376192),(1041,126456722931745),(1049,128107534303346),(1055,100954603655337670183878670),(1063,1549697656571709014030),(1082,864771402066083904),(1083,1139534963089514610),(1085,80273610948686),(1086,126454038577185),(1090,1139547609687883890),(1092,24181431311140196295327758),(1093,1139547610426032242),(1096,123617277192009961460531234),(1098,1135006073687965820),(1108,120958829617266),(1114,1035945574924869696),(1119,16912957555),(1129,1139547061341495411),(1136,9150670508343744839794),(1144,12483190814),(1147,138548666589208),(1148,131954280636446),(1152,792357796324581029851909455904),(1155,1035926881885814886),(1158,120960709116018),(1159,1139547606533513330),(1168,1121512317907263602),(1172,127558852329586),(1174,1639378441399271468),(1175,131954281414705),(1177,9335137993614417010803),(1181,3383655),(1182,2941249),(1184,4169432579004432842784),(1186,1135039060378615857),(1187,131954280874033),(1189,9187523510829668024489),(1190,2941215),(1192,3449209),(1195,963881381267652723),(1198,13758840947),(1200,3383599),(1204,6825804264613263974432),(1207,138546786852879),(1208,138553901662310),(1210,36573843430029008950460454),(1211,3481959),(1213,277330306866150151540777033762),(1214,1139531664957284466),(1216,1360143716006101034),(1217,102266796138550),(1219,1441214007528063008),(1222,1040450275608043655),(1223,134152969150578),(1224,127003996086386),(1225,11437526296992653131814),(1228,118761685434482),(1229,1771076599854733148174),(1230,1085497268072161425),(1231,112713499369645),(1232,1288059732078305294),(1233,950359589014364275),(1234,1121515066619011186),(1235,139104396050640),(1237,1914091971287842864),(1238,139104396001482),(1239,19647258394216945615552526),(1243,3514721),(1244,2892097),(1245,176477790928928),(1247,2951834876849242325006),(1248,3449143),(1250,16624574865262352122691598),(1254,1139547611097038878),(1255,4169256925423013724174),(1256,138550679855158),(1257,3383607),(1259,11843201539279130247199),(1260,19647073926779507122053142),(1261,2810167),(1262,23878351220444054044270614),(1264,2810143),(1271,3547439),(1273,1540278906014588953),(1275,1117010367546597430),(1276,2892119),(1277,3514655),(1283,16980222122),(1285,2398346971950713405454),(1298,13208413754460270542886),(1299,19647110820264355939139598),(1301,1771058585456223633422),(1304,515041091276016255618669183112),(1305,1035930179346415643),(1308,3481969),(1309,1914091971019407408),(1310,1134992873239355453),(1312,2398324453952576544793),(1315,15503081502),(1317,13208332681419566997559),(1319,1116998273120780461),(1320,864792845160382608),(1321,1504264403250921486),(1323,34154552733074675485425696),(1325,2029367051181713702926),(1327,139104932765884),(1329,1693419988129865753),(1331,2398346971950981840910),(1332,1585333595462623264),(1333,1116976274834137143),(1334,1612345298024710199),(1335,1585333595127021600),(1336,15167873163),(1339,139104396001450),(1343,118211057508499),(1345,34154552728568325870919702),(1348,139104060407989),(1351,1085497268072218825),(1352,16107307089),(1353,14765670539),(1357,1116998270905163831),(1359,3449191),(1367,15237406969485557424159),(1370,14094393483),(1374,1585388572453232672),(1381,16980222106),(1383,596758433233301074223644999712),(1385,1585317652208025625),(1386,136905573990569),(1387,118211594494102),(1389,869298093518168209),(1392,26599578134303431016529942),(1393,10552357294983006642198),(1394,14094540954),(1398,1139532215317143722),(1399,16926990841650492131688462),(1400,11806479192865420607517),(1403,3247018814125625311254),(1404,119311374590104),(1407,3246987262537337356302),(1412,16980394189),(1416,3246987262537337356310),(1417,1657386792527921231),(1420,1585333594590093344),(1421,16912957455),(1429,1657386792527716417),(1430,34155069282441685218099231),(1431,10551929453568162258970),(1433,7453178208505624264726),(1440,1116998272918601785),(1444,1121515067961442473),(1447,14765670605),(1454,414374601393692689),(1455,1121530461929537689),(1457,73752592536779443454320793),(1460,1121528814205984976),(1463,1504311682318065678),(1464,11806425149669825052697),(1466,1135039062661112010),(1473,1585386373429977120),(1475,75264524574524632911257745),(1477,139104395952309),(1480,3394597262067920928797),(1492,132506990485703),(1495,2908499),(1506,14765236363),(1508,16175087821),(1512,1504313883555913798),(1513,118761685434439),(1514,4169256924873257902105),(1518,7416487435122425118868),(1519,14765482123),(1523,127008761258150),(1524,74962256293718157952106630),(1526,103366957998188231465033759),(1527,1085481872358776937),(1529,118211593429015),(1531,1139543211306008777),(1544,1044962122311057576),(1556,1139547610761617589),(1557,15167996043),(1562,1139540462862344349),(1564,139102986395821),(1565,1139547609687875765),(1568,16980222139),(1572,139102986281117),(1574,1139547611097399465),(1576,75263602025646816876478609),(1577,864788446711185552),(1583,1121514518809747640),(1591,13097638680886774136866),(1595,124258371453066),(1596,139102516641946),(1603,10551929453568162258958),(1611,9187564043226314383574),(1614,136354006221005),(1616,1116998272918429726),(1618,4169432583403485921312),(1622,9150666030035837517881),(1623,1121523315305160857),(1624,132506319282349),(1631,614090803521092542702476001312),(1641,116009685147786),(1644,102265051635847),(1649,14905419607257672720418),(1650,819754099772031030),(1651,1288072926284996630),(1654,534854175943384603354314457224),(1666,23878351220444054044270617),(1669,10470162465),(1672,972895730300936330),(1675,98416425255046),(1678,1035946125889290374),(1679,1116998272919207993),(1684,1040455772025569414),(1685,139103052611612),(1687,69520318997255801788432406),(1688,1080966174814453809),(1690,11031603344631304355874),(1692,74962256289173871830507552),(1694,1040455773099180175),(1700,13208337187767973437495),(1706,1179663),(1709,12617969311018801094687),(1712,102265051004955),(1714,1585335794216992797),(1716,299615645461855750389538013198),(1719,12885426191),(1721,26296202859679909463449614),(1722,1135033558256771143),(1723,98967590600734),(1724,126449676247070),(1726,864790096045736000),(1728,1040455773099180166),(1732,26297162157928486757777430),(1742,7969961829223346929810),(1743,1121530462130839705),(1744,1139547609419391129),(1745,9150666051479267508390),(1747,1585329197416046624),(1749,1589814654229069838),(1750,1085494518957547689),(1751,1085466478122246174),(1754,26599578134329822517215302),(1757,9298276032309361516649),(1758,1080990361923018823),(1759,1121528814205984944),(1761,1035927976699158551),(1762,139104597450940),(1763,120960373448861),(1764,12214255631),(1765,16911917086),(1766,131953609809974),(1769,8855256872091256086551),(1772,963870386016215063),(1774,1288072926217846806),(1775,31133049948876931300982798),(1776,1135039062660710570),(1778,1116991675178483832),(1780,819740354534367366),(1782,124806650757288),(1788,120959836577949),(1790,136903225057464),(1794,15503171614),(1797,1589895470011703334),(1798,98967590600782),(1799,126456051646503),(1802,9187564043226314096808),(1803,138554572169328),(1806,8486186851288941322263),(1811,1117019163639873575),(1815,4169378535256933785622),(1816,1504245711217672223),(1817,12322888959833657655327),(1818,11437373169657520111647),(1821,139103389049005),(1823,1441214007528095776),(1829,2914801757321091604502),(1830,1085470326144606353),(1836,1121498023584800846),(1840,14362001441),(1847,11143175525098584375334),(1849,1139543212379414673),(1850,4169450600000951689248),(1851,123617129618052973334986786),(1856,1360192648165802022),(1862,16174915754),(1866,1139543212379472041),(1867,4169378535259148582944),(1871,139104395632733),(1872,8855256894083166642233),(1884,1121528814205984849),(1890,26296534905579585715617823),(1892,37783396393906147640672288),(1893,76472675437228434505547921),(1900,76472675473257231524511897),(1901,139104395690160),(1911,13872496536164938293303),(1913,13097638688034136662050),(1916,1116992768381034553),(1920,1121498023584800798),(1921,1080962878159519856),(1933,85767141728287),(1934,1139535513248047272),(1935,12482723855),(1936,9187564030578843320350),(1945,111611772813446),(1946,14362820694),(1947,76473745668169972097417368),(1949,12886147105),(1961,1135043456009175133),(1962,11437526317883373985814),(1963,4169378535258477289497),(1965,1139531665628430507),(1975,124258371461259),(1980,138552827338838),(1983,1080981568514555993),(1993,1117010367815032890),(1995,138555109081203),(2012,12322934004626561294350),(2014,16926990787607296603275286),(2016,139104395796656),(2018,16106790942),(2026,72542633546340756190068814),(2027,1932106368723574816),(2028,1080990366620844071),(2033,1121528814205796521),(2034,58031317285805668635426830),(2037,3800277004654282457102),(2042,569517102317698549896393785358),(2044,31132754688364717290020886),(2049,100953866267447237009530894),(2053,1504246261309030431),(2059,4169360520858424303638),(2061,1139543208419590174),(2064,7084369463005371957271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568132 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54e14d83770641 0x360403d800707b9 0x15040a9820f17ce 0x54e1e98585018e) (w 0xbea0c5c3d30c39 0x30c26880cb17de 0x11b423287fb091a 0x20c0a58a6f09fa)) (q (w 0x2c640c58f351f26 0x1e2c0a988b71182 0x25444e0877d0e42 0x1bdc37c86f30dfa) (w 0x25c2cc8ce70152 0x8842cb40838222 0x1c3c5e2897d10f6 0x392065c56d1892))) (q (q (w 0xd0c0f0804d016a 0x3ef454884ad0662 0x32c6b08b1115c2 0x1ec28d8be7041e) (w 0x15045848f35016e 0xa1c2c280c701e2 0x25c088808311e6 0x260c041c03f07a6)) (q (w 0x20c02f809787a6 0x405c453405f87a6 0x27dc02f842701e2 0x20c04b801f113a) (w 0x2d7a02fc03f07a6 0x36b42d540838cb2 0x327405b40978b86 0x92c19780ce816f)))) (q (q (q (w 0x169c6d184e70082 0x33e5f38d811a7a 0x17c34b80430b49 0x11ac669815481cb) (w 0xc8418f82c70662 0x1ec5f3804d041e 0x161422d8457090a 0x27bc39c81528223)) (q (w 0x19842568d5b0f06 0x31408e8b1b0412 0x17c0068e6107a6 0x52e34a803f01ca) (w 0x6a41bc837b14b5 0x54e0068e61023a 0x27140da83770f99 0x2a40658f1a8317))) (q (q (w 0x2f9c10781530316 0x31c0a58b0900f6 0x3473080c5023a 0xf4c072858500be) (w 0x25e2c280968197 0x4be2c280c7025d 0x12b408889db1ab5 0x161408e813d0232)) (q (w 0x2b6c00582288223 0x15b41e2897d1892 0x4462c280cf0222 0x264463b854b095d) (w 0xfc7c9811114e2 0x3473081b7018e 0x71c3fd83d3018a 0x161402f85a50732))))) (q (q (q (q (w 0x4ba063c0cb01ca 0xf4c06382bf01c6 0x17c0e387fb01ca 0x15b461a405f8196) (w 0xa9c15183b0818f 0x38e0c688ec8197 0x25c403184a1050d 0x32c4c04063807e)) (q (w 0x3960f6814e8197 0x38a088c1590131 0x3fac37989190f16 0x34ac58d40e38366) (w 0x38e27780e30152 0x23b43be878b03bd 0x3fac37b86f3123a 0x16bc3d2412f990e))) (q (q (w 0x383c47980e50642 0x2a4051835711da 0xfc0718f35025e 0x4441bc815f02b2) (w 0x1a5c0b1816106f6 0x214063882e81c7 0xba44868b4f0bbe 0x336468e41118986)) (q (w 0x2664088cad70222 0xf4c04c85410986 0x3cd4082810b00be 0x26634a8697023a) (w 0x4be7ec818d1c1d 0xddc47688e90195 0x2a4051809d06ae 0x4bc065c18b0642)))) (q (q (q (w 0x1c8437b89c10d2e 0x6bc379878b0df2 0x389c0ef8e0e825f 0x1bdc3be89c10196) (w 0x1bcc3c586f90e42 0xfc0978f35035e 0x17c1e980e30132 0x227409290168133)) (q (w 0x229c00f8f3513ee 0xf4c34b803f0132 0x32e56d89068133 0x15b41e28ecb1db2) (w 0x201443e8a3312e2 0x17c0e381531fd6 0x34730811d036e 0x6a40ac83d3018a))) (q (q (w 0x38e1bd83790132 0x17c4028d550315 0x3140068e61023a 0x2640e380e307a6) (w 0x25f462480ca824b 0x25c4421856d078a 0x21ea065c05f10fa 0x25f46248adb0016)) (q (w 0x15b41e2870f178a 0x2a458d881f107a 0x49406582190316 0x398408e81bf0386) (w 0x38c1e980c5001a 0x188204cc0990d2e 0x20cc2ef8d55057e 0x38e1e985410cb6)))))) (q (q (q (q (q (w 0xfcc092c5cd0af9 0x12a2097c083059a 0xf4c0a2814b82b2 0x31c4b8414f820a) (w 0x196c7f585df1466 0xf4c00f854101c6 0x3faa071c15900be 0x5864b884271636)) (q (w 0x28cc41a86d71ac1 0x8c0638581053a 0x3cd40b085f90256 0x53c02f83d301c6) (w 0x1a5c0af837906f6 0x130c085811081c7 0x12a44cc801f0a82 0x1a54082805f07a6))) (q (q (w 0x1a5c1e981450d2e 0x2c6c10c818a8223 0xafc011414592e2 0xf4c00f814502f6) (w 0x26401f869700be 0x3c743158dec829f 0x4ac01182bb056a 0x3cd4031815f8bf2)) (q (w 0x1df434b805f029e 0x38c08881af0dee 0x32c40240638132 0xde41bd81531fd6) (w 0x71c34b805f0352 0x34730811d037e 0x32e1e98063018a 0x8c54482bf0091)))) (q (q (q (w 0x17c0a285f90062 0x34730811d0d2e 0x2641e98063018a 0xbb422240498196) (w 0x8640518321063e 0x134676405b80b6 0x12e4698807b03c2 0x14b43928085098a)) (q (w 0xac45980c312ba 0x230445e85af0086 0x17c45d8219007e 0x206408e8f35020a) (w 0x1241e988970216 0x3c7c0298d6880c7 0x3cd403188b30186 0xfc4608105023a))) (q (q (w 0xf4c44b8219117a 0x14e02f80491176 0x1ce40d7805b0365 0x194077405b8dfa) (w 0x213c0c284d508c2 0x30c78f8e2f202e 0x22f445b80531166 0x22ec1e988970432)) (q (w 0x402a029c05f0092 0x1284209877f0ede 0x17c45d88b30186 0x398408e803f1182) (w 0x14c1e98897001a 0x1f0445f40538092 0x1d2031c03f0b0e 0x1c8414d82531d1a))))) (q (q (q (q (w 0x86478f81b10df2 0x3cd440c80630296 0x22ec082811d0216 0x14c1e9889700be) (w 0xc16940758092 0x1c44393832104b6 0xd0437b86c31382 0x339c4278269066e)) (q (w 0x86478f8e4b13ba 0x22dc459807500c6 0x225c02f88bb10de 0x12401f88c107a6) (w 0xbb4362400380a6 0xc8418f826901be 0xa6c14c8ddd1eaa 0x1e0c4f786fd0e72))) (q (q (w 0x8644598f1f0942 0x39842d2811d0086 0x21bc45b8003001a 0xf4c44b805f1176) (w 0xe024803f1182 0x10e055826f0db1 0x369c20980f70399 0x12628c8515092a)) (q (w 0x2c2029c00311e1 0x382c2a0405f898a 0x146c0394063831a 0x16bc0318f351af2) (w 0x21841e98859109a 0xc7e28863148e 0x18c01f886680c7 0xc52388610432)))) (q (q (q (w 0xc0af806a80c7 0x1ca031c05300c6 0x7d45f440738826 0x2660068e6080eb) (w 0x35244ba84630301 0x2c4c30c82730432 0x21646bc8fc5013e 0x146c42e884d0d36)) (q (w 0x219c43185af0132 0x18c001805310c2 0x42029c00300d6 0x2a2468581470282) (w 0x2f42fc8031018e 0xc029806b00c6 0x18e2e6807a80a7 0x1a32029c03f00a5))) (q (q (w 0x291a00ec5c7003a 0xc02980ab91e2 0xe00183d310a2 0x15dc04c829101b9) (w 0x1fbc3bd89b708da 0x16bc34187d10fb2 0x2c600181f680a7 0x29ba061c40d1449)) (q (w 0x642037c51b00de 0x8cc0bd84c30736 0x2fcc53640c78bf2 0x8644e9893b063e) (w 0x134c5d784b68197 0x13ec340820d022e 0x1e043e88a4b09fe 0x1cd439b89d312ee))))))) (q (q (q (q (q (q (w 0x261c3a7862c81bb 0x17646be40df8b5e 0x243c4d2835a81c7 0x3446288d7681df) (w 0xff42b8803281a3 0x5c429403381de 0x3cc1c240ef8006 0x20c031868e81e7)) (q (w 0x145405f406387fa 0x207c09787fe817f 0x14ec1b88b6281ef 0x189a088c659097e) (w 0x4961cd83f3024a 0x4be2fb89b900dd 0x2f43e18b8b1af9 0xf84202857a8283))) (q (q (w 0x5163a3878b0fd2 0x137c49482431821 0x9042cb41478b0a 0x52e0aa8265149e) (w 0x1a3a0a7c3fd1b41 0x252a00ec3fd003a 0xaac30a41538b92 0x19cc09f854c82ab)) (q (w 0x57e1fe8d9e827f 0x132a0b0c5f10865 0x204c0cf84e501f6 0x2af433140fb8ada) (w 0x108c3a685f1136e 0x17c473a41639c7e 0x22143f181818aae 0x218c42c81630722)))) (q (q (q (w 0x6643da416390aa 0x18146268241003a 0x169c0338e150ac6 0x1cc79a40678b82) (w 0x5c4284073820e 0x3ba0c5c0b10006 0x400c14c40ef8d2e 0xc00b8854831f)) (q (w 0x16bc0838ca48323 0x216424a88670076 0x372a01dc86110c6 0x291c155803b02c6) (w 0x64400b885310c6 0x5e00180ef0316 0xaac30c806d013d 0x213400b80991f8a))) (q (q (w 0x21842d7885910aa 0xee001800510ce 0x5c001806d148d 0x218c01d8003000a) (w 0x5e01f8003000a 0x1aa01dc5ad02a9 0x440b3409f8046 0x23c4035856d0256)) (q (w 0x460018005002e 0x48c478817b00e5 0x21444338017092e 0x218442c884d0162) (w 0x214c3fa869510d2 0x44039c003000a 0x4600180050156 0x41c6d78e9f1721))))) (q (q (q (q (w 0x8c14e80730246 0x219c00b88f100d6 0x20c41cb80b110a2 0x1442988550022) (w 0x1405540118006 0x4600880238006 0xd446d7806d013d 0x17d409181270082)) (q (w 0x214443380170936 0x1400881b70162 0xc0088f3b0006 0x672001c03f0046) (w 0xdbc00140058336 0x5e1e880028023 0xa011c2d90005 0x97c001403f876a))) (q (q (w 0x1b6131800280d7 0xa039c64d0005 0x5c4001409f82e6 0x2c60b780028157) (w 0xa077c38f0005 0x4412d41078776 0x49e00882d28247 0xa095c3d50005)) (q (w 0xe2c00141678712 0x5c61c6800282df 0xa0b9c37f0005 0xe0c001417b8702) (w 0x6461dc80028317 0xa0c9c3b70005 0x443e7419b870e 0x67e5ef8002833b)))) (q (q (q (w 0x1c1a0d2c0110e09 0x4434c41a98022 0x6be62080028357 0xa0dac6ed0005) (w 0x30ec00141b99872 0x6fe3d080028377 0xa0e1cc290005 0x2ad400141c79b8e)) (q (w 0x73e0088e6e839b 0xa0eec8090005 0x22a400141df90ee 0x7b64cf800283c3) (w 0xa0f7c011087d 0x116400141f79c9a 0x7ee6fc800283f3 0xa0fecf6f0005))) (q (q (w 0x38ec00141ff8a42 0x81600886c48403 0xa105ccb10005 0x4406b42158472) (w 0x87e263800281af 0xf32111c98f0005 0xc3c00142258022 0x8ae53f80028453)) (q (w 0x75a11cc3090005 0x92400141d78022 0x1de03b8002847f 0x16a001c0810005) (w 0x15b47ad40118022 0xba02dc1070472 0x130c284875109b6 0x10f423986b8805f)))))) (q (q (q (q (q (w 0x20656b8047015a 0x3f14650851b00a5 0x213442c886110ce 0x2fb4479405390c6) (w 0x27dc28d8867123a 0x35f2120c01900ae 0x1242364243807e 0x231c0be88ce8093)) (q (w 0x2d020bec8d51132 0x1ce471a81d7014a 0x29422e41d7823a 0x23441708922814b) (w 0x275c1ef4247914e 0x92e19e814c8493 0x936264858303c1 0x28e43a386191201))) (q (q (w 0x7c2127c6f90de6 0x34e2128c9570122 0x8ac12880211cea 0x200444c422b80da) (w 0x646b788b510aa 0x2ec4fc824084ab 0x19b4256822b0032 0x178c35b85550aae)) (q (w 0x1fcc324807b0be2 0x5c0bd8acb18f2 0x155c02788288177 0x1ec2f186b704a2) (w 0x248c63c87f30c92 0x2ec43188a70012 0x13e0368acb02f6 0x36ec47a833d045d)))) (q (q (q (w 0x22b4434891f11ae 0x3e5c7bc86931c2e 0x26041d440bb805a 0x8ae1558295052e) (w 0x13e02780170175 0x2a7c0428bd31449 0x47438f881b0032 0x213c74081050216)) (q (w 0x235444c8d6f0432 0x622128c855119e 0xcf407780a91346 0x38fc4c383911682) (w 0x62611589610e8e 0x2cb453387c502e9 0x22ac44e8dc9097a 0x62443588a1114a))) (q (q (w 0xfea0c4c2ab0d36 0x214443386570432 0x944155818910c2 0x6260278017140e) (w 0x25841c88747048d 0x241ab829b0006 0x13c00b81891fb2 0x103424a8d688313)) (q (w 0x6408280850a1e 0x341411789dd1036 0x8be2d788990432 0x19603280611111) (w 0x17c2f78f331af9 0x9540c88133010a 0x268c6b480ef081a 0x347c2968495095a))))) (q (q (q (q (w 0x35bc4638219045e 0x215446788d51132 0x161c0278017140e 0x7bc48281d2848f) (w 0x86410b811300c2 0x273c51384b51c1e 0x7a434d833d130e 0x268c20341d38556)) (q (w 0x4741c8801901de 0x23cc7258a0b020a 0x85e15581d31c4e 0x2a400c8b411d89) (w 0x5c10b802b0526 0x91c1558189009e 0x9666e68618842f 0x372402c85af0f8a))) (q (q (w 0x85c45088a51156 0x91c155818903d2 0x195c10c80de8313 0x624430885110ce) (w 0x3cca06fc017048e 0x642f780850c1a 0xc1258829047e 0x23444778357035a)) (q (w 0x229c7ec80091246 0x161c50380df10c6 0x126a06fc04f002e 0x197c4d180ef020e) (w 0x2ec027801701be 0x34c1a9404f802e 0x34d40e740bb8006 0x14bc2ec40d384d6)))) (q (q (q (w 0x47440d80df8032 0x35f46b7884f0216 0x2b2c027825300d6 0x2264467821910aa) (w 0x3ac6be4189802e 0x142c001807b0322 0x641fe82850812 0x414085811d1036)) (q (w 0x38a10bc8991596 0x18d407782550322 0xcc44e08321058e 0x85c67389dd0dee) (w 0x226410c8189118e 0x13c00b8855119e 0x14f440f40e39596 0x6464380a90396))) (q (q (w 0x261c03d83310bb2 0xe444fd874718f2 0x2f5438d872312c2 0xaac56582191302) (w 0x56c0ae80a48313 0x299c4cd83330746 0x2a4596884313f6 0x8ac476805b0e46)) (q (w 0x8b40c48883120a 0x5c129806b099a 0x29607182ab009e 0x31e400184c50101) (w 0x41408e83910032 0x72a040ca2b1416 0x2f5404080a90206 0x9e2040c2ab1596)))))))) (q (q (q (q (q (q (q (w 0x2a41558b2d0632 0x24461587968207 0x64204828500f6 0x5a20adcacb0b0e) (w 0x1bcc4d7815d84d6 0x40c0ad8c87023a 0x68c05788270f8a 0x383c10c80a9120a)) (q (w 0x5c052808103ce 0x38c155804f0cee 0x2961008ce48103 0x31e403d868f0ba6) (w 0x2cb453383310722 0x40e44e82ab1596 0x1da420684910911 0x414030823b0a1e))) (q (q (w 0x261c51384b50e8e 0x642ec83310556 0x2947dc806190d6 0x372425e87730206) (w 0x22844528177113a 0x13c2c3808110d6 0x20607182ab1596 0x642aa86cd10b1)) (q (w 0xcc440885d901d6 0x31e44c38b7100f6 0x25841c887710e8e 0x260438d8d770e46) (w 0x2b2c027825300d6 0x218410c80e30556 0x1a32052c08110a2 0xff42f4854f0d56)))) (q (q (q (w 0xcec07788111346 0x282c4e783910662 0x3ae42882ab1596 0x1dc44db87bb0091) (w 0x40e39189610093 0x29b20adc2ab1302 0x295c3a386331276 0x8920c4c219130e)) (q (w 0x2ea10bc26d1a6a 0x108c3e2839113de 0xce47e2821706ca 0x35e40ad81890666) (w 0xac05080a70032 0x864052885901d6 0x213442e886110a2 0x161c07182ab0102))) (q (q (w 0x47406f4081809e 0xd5c0d6884f1052 0x94c0358f0311de 0x3f644538863009e) (w 0x204565801711a2 0x1ab41fe8ad4814b 0x8fc0d685e91052 0xb9405280ef11de)) (q (w 0x13c2c38acb0012 0x23447ec88a710c6 0x3fe2027c0170102 0x21a448f88f5023a) (w 0x3de434988ad128a 0xccc18d4081805a 0x13c04040a58596 0x41c07d404f802e))))) (q (q (q (q (w 0x340db849b1e76 0x2ee34984b30103 0x1fca027c017009e 0x37e53b85f902f6) (w 0x1dbc41f40e38b0e 0x3e5a075cc870df2 0xb47bc88d70496 0x23d207dc69301c6)) (q (w 0x161c07d80a901be 0xa744df40fb8d26 0x3f8c2288fc1091a 0x26b40cb8253099a) (w 0x82c53b85f903b2 0x173c3718a2a82b7 0x3de444a811d01d6 0x1a4c5e4815b005a))) (q (q (w 0x23d2075c2190416 0x3ec07580a903b2 0x1a4c5e48219002e 0x56c07140eb8b0e) (w 0x2f244568dc901c7 0x3ee02786930b0e 0x247c47680a901c5 0x1a4c2c38bc901d6)) (q (w 0x21a44e680de81c7 0x82c34980fb01c6 0x12ca027c587009e 0x5c05d40df8d26) (w 0x16b410a404f809e 0x38e0aa88270177 0x13a2075c2071bc1 0x3ee1fe815f07de)))) (q (q (q (w 0x62089c113059d 0x2a428382791b86 0x2b42a288ed1752 0x2e2c0ea89ad04a6) (w 0x2b2c4308a770bf2 0x68c3e280e282ab 0x70c46785f1015e 0x38e48c8905002e)) (q (w 0x1d1c4b081d3052d 0x5c467833d130e 0x55448c80e3123a 0x233a034c86100d2) (w 0x3b6c48c82ab002e 0x247c01f8069053a 0x47472588f480d3 0x38e349802d1ef2))) (q (q (w 0x2fdc0ab8e330031 0x1c8c4b087710e8e 0x11442a28981002e 0x26b412981c3015a) (w 0x38c53b85f91716 0x3f442a41558432 0x94c4c0801712c2 0x554434901b14ee)) (q (w 0x235207ec693040e 0x2146d0850f0186 0x16e2061c8d11036 0x16e77c805b0306) (w 0x3bc1818bdd0a1d 0x20b4042805b007e 0x16dc488888f1246 0xf8c1f08331067a)))))) (q (q (q (q (q (w 0x6c4204807b0186 0x2a7c4fd87470032 0x2584082810b023a 0x28ac00b871f0e46) (w 0x8640718acb0532 0x2d041fe81ca80b7 0x231c5ea881f1d8a 0x2a400c801711de)) (q (w 0x38c565805b0056 0x17c401d405b8432 0x328440881c3042a 0x5c42a89cf16e2) (w 0xa644b087470f76 0x6ea01dc8630432 0x62465081c30302 0x5c42c8d7910aa))) (q (q (w 0x21a401d802b0032 0x1a407e805b10c6 0xee2c3804f0d26 0xcec49580fb11ed) (w 0x3de4349814d0496 0x1a4c46b896f005a 0x16c01f8eda80b7 0x78a02dcbc9002e)) (q (w 0xb47bc80eb023a 0x2ec40d40c38d26 0x155c4638f570f22 0x2ee0e181bb0be2) (w 0x944091821b00c9 0x1bfc38980bb118e 0x21cc46582a70546 0x5c56582eb11a2)))) (q (q (q (w 0x6b40a788288177 0x38e565821911de 0x107401e80c1089d 0x13413280550f36) (w 0x20a4082839d0a6e 0x1ec47781ad13ba 0x32b412580190812 0x1b0c07185d71246)) (q (w 0xa7c44389090012 0xbac05d82ab054a 0x1a410c8203044e 0xf600b892f1596) (w 0x5c01e80a9128d 0x1a410c805b0186 0xa742c3804f0d26 0x3b6c47c403d8076))) (q (q (w 0xf4434803f002e 0x1a4c027803b053a 0x25444fb867c8077 0x269c38f85ad0f26) (w 0x15146e482971156 0x70c14e864b004a 0x37145c589ad04a6 0xfc53b85f91db6)) (q (w 0x70c2f88b2a804b 0x22ac2d78258807b 0x1f14453889d007a 0x226401ec8a1015e) (w 0x16e34988ad002e 0x16c15580171131 0x22b401288a71b92 0xec452885102ee))))) (q (q (q (q (w 0x9602785870d26 0xee012801701bd 0xc1454485e301dd 0xec3368551007e) (w 0x2712012c025009e 0x47405488010c6a 0x22b447a8d750432 0x12e02585008077)) (q (w 0x3de448f803b10d1 0x940ac8693005a 0x26b40cd81d08077 0x161c027ca770bf2) (w 0xe8c0b085e880b7 0xaac12981d30666 0x210c11589871c7e 0x1c8451c8919119e))) (q (q (w 0x1a637987470df2 0x95428082ab1b79 0x8644e282990c6a 0x5c05881eb00d2) (w 0x4742c3803b009e 0x1be439086f70efa 0x940ac8019165e 0x2940898352815f)) (q (w 0x21e471f82ab0172 0xd5c6b78e0f11d2 0x1d1c05780a90146 0x1be437989c10e42) (w 0x56400c8b2f0dee 0x9401d804f002e 0x103471840a58b0e 0x2be0cc81cb0a0e)))) (q (q (q (w 0x20a408280850a19 0x234465681ad1f7a 0x8bc0998a9a8177 0x2ec15588d510ea) (w 0x2bc4a38e31081a 0x94c2f784510a96 0x1a410c82990536 0x1be4390876f01fe)) (q (w 0x2c24052802b0362 0x27c05580b102b2 0x9401d804f002e 0x34c71f40698b0e) (w 0x29615580b9052a 0x1ec7dc80910031 0x1dc452f88111612 0x1c8c650833b0722))) (q (q (w 0x86414c89cf1416 0x24642a82ab10b2 0x29410b89ab0e95 0x3f1408182ab052a) (w 0x35e40c483390666 0x24401580a10032 0x13c3c4886310b2 0x5c42a80ab013e)) (q (w 0x213442e88610432 0xec012858700d2 0x11447198060809f 0x8042f788ab19ca) (w 0x281c71f889d02ea 0x1dcc3e282530e8e 0x266c01e84b50de6 0x1a6c2c381b100b2))))))) (q (q (q (q (q (q (w 0x22940bb88a110d6 0x22646e488a70556 0x13c428805b002e 0x9601281590076) (w 0xee0f4816b10e5 0x269c2d4848d16dd 0x149418f85ad041e 0x216a01ec013020a)) (q (w 0x234c218803d00de 0x1d244e685f910b2 0x26dc3a387ef13a6 0x2f480d85f70e9a) (w 0x3a5201ec01710aa 0x2b45c58d771b5e 0x216401e8787133a 0x2f42fc89cd1942))) (q (q (w 0x3d201ec025002e 0x141405684471526 0x14942d685a90836 0x1d245c18013020a) (w 0x21544c3874d136e 0x3f14537404f802e 0x281c027885b00b7 0x25844db829704a6)) (q (w 0x273c3a3874d041e 0xaac6508867130e 0x5c42a803d10c6 0x63a027c859004a) (w 0x1d1c2d689610fde 0x18615589871282 0xcc419d801d1021 0x6bc7e2806100d3)))) (q (q (q (w 0xf44318859009e 0x13e012801710aa 0x261c3a689b700b5 0x216c42a8ca110ce) (w 0xf443180170056 0x32bc6bb405b809e 0x14740dc81bb1022 0x3a5c27c85570a26)) (q (w 0x16c034801710aa 0x2164015885b0dbe 0x218c012801710aa 0x4a01ec04f007a) (w 0x3792027c8d30862 0xa7474a8edb007e 0x1c843a385f70ade 0x6cc02dc6f90de6))) (q (q (w 0x17e405e804f020a 0x289c2f383de80d3 0x6402d8c868123 0x16e2fc80bd00d2) (w 0x1a622d806d0bd5 0x5c02781390041 0x3b6a010c5f900d2 0x29600b8e950486)) (q (w 0x12340a08a8f0159 0x94c2f58451090e 0x1dbc052829d052e 0x6464386f90e42) (w 0x5c02d88c70042 0x17e405e803d004a 0xfc7398e0c8043 0x2a46aa899d0afe))))) (q (q (q (q (w 0x2f401e80250042 0x5ec16a40218bf2 0x19944998dfd00f6 0x5418982c114a2) (w 0x19c6df8b690b82 0x5c05e85f90042 0x2b2c0bf4021804a 0x1bdc32587d280b7)) (q (w 0x26340d886bb0a26 0x281c3cd81590336 0x17fc2b481f91596 0x296414800902fe) (w 0x182056ca0702fd 0x42c0528061892a 0x10dc4bd40a5820a 0xb2c4a885250d02))) (q (q (w 0x2bbc37b82ab0c5e 0x2940d981eb144e 0x41405640a58b32 0x68c5138253105a) (w 0x29449182ab165a 0x9ac10b8432814b 0x1d413c89af00aa 0x5fc4c6805f020a)) (q (w 0x1643e281af010a 0x29ac155888f1222 0x32b419e83390666 0x29600b8599014a) (w 0x207c0ac810500b5 0x2d040d184b51fca 0x8400b80a5128e 0x25ea052c025007a)))) (q (q (q (w 0x248c340867f0a3e 0x289c4c3862f0596 0x1bdc4a8811d1ae6 0x2b664386f30e8e) (w 0x38fc13c826b02a1 0x32b419e80af8556 0x1bcc3a380ad1df2 0x6408e8c8703d6)) (q (w 0x9400b8599014a 0x2e0a052c021007a 0x1d4379898d0f16 0x564055809f0362) (w 0x414085881b00b6 0xd6202dc01711a2 0x149410785ad0c22 0x118409d40ab93ba))) (q (q (w 0x405c0c28b190a46 0xa8c0558e771c5e 0x235446888cb10e6 0x1be43b786f7002e) (w 0x2ae0d986f30f16 0x14942d68495031d 0x1be43b787210dee 0x2b6012803d0366)) (q (w 0x5fc09c8abd033d 0x94c50380ad1536 0x1bcc3c580ab04f2 0x231c01e805b0366) (w 0x29446a802111a2 0x29ba02dc025002e 0x321c379878b0436 0x29446a805b0032)))))) (q (q (q (q (q (w 0x16e010803d002e 0x1d2408e851b0115 0x2d0401583e30032 0x2a46b7894711e6) (w 0x8401e801700b6 0x1a6300806880b7 0x32bc4c68f030f36 0x16a2045c009011a)) (q (w 0x108401b84b902da 0x2404581311b3a 0x1d1c05781990026 0x4140d981eb0de6) (w 0x6bc0cc81cb0026 0x8401e80170b32 0xde02d80250cee 0x180400185490bd5))) (q (q (w 0x8fc781806b0372 0x241fe814f195e 0x18d47bf8d5a8007 0xaac00188290622) (w 0x20a2001c6df0032 0x9ac00e881f02d2 0xf8c1f082790662 0x1d1c36f80030346)) (q (w 0x1be4379877d1472 0x47464381eb0dee 0xf42cc80370032 0x9402d86770042) (w 0x4e40348d7c8007 0x2600b808d195e 0x1ec68885cb0b51 0x6ec0cf81b90502)))) (q (q (q (w 0x155c22884b90a0a 0x206c7ab81850a5a 0x66400981050012 0xa02004c017035e) (w 0x206c0dd81b9195e 0x9c2ab851308a2 0x86c7179017030a 0x23440048019023a)) (q (w 0x9400b8003118e 0xe02d8021007a 0x2a0c3a38635155d 0xff408e881f16e2) (w 0x72c36f80190a26 0x2a46b783570056 0x5c010805b0006 0x297c0b64003807a))) (q (q (w 0x26bc19883910d1e 0x1bcc0ae4009944e 0x166467389af04f2 0xaac02c87c50cee) (w 0x402a010c8a110d6 0x414287840d092a 0x1643b981770042 0x21ac00b88990556)) (q (w 0xcc403040219142 0x6bc0048dd9003a 0x22640bb82ab0042 0x2d72004c89d002e) (w 0x1ae42f5855708a2 0x70c0ff85950ff2 0x19c6df8015189a 0x372400488a70bf2))))) (q (q (q (q (w 0xc4288177113a 0x1540914009804a 0x17c36180750e22 0x135c1a3826b131a) (w 0x289c4d782790462 0x6bc00981051c96 0x409140138556 0x1b0c3858711043a)) (q (w 0x9e4118834704d6 0x67258a27135e 0x1e5400981f30031 0x5dc45382ab00b2) (w 0x5c44c88a110d6 0x3b6a009c89d1156 0x414e80cd0316 0x4082804e8003))) (q (q (w 0xfc67240018b32 0x154a00ace951db6 0x29a424685570f86 0x6fc00c801d94de) (w 0xa7402c87951156 0x4c0df8001002a 0x21ac428889d1b92 0x9400b88991142)) (q (w 0x600180091156 0xe349801711ad 0x85c496846700c9 0x9ac37f84330f66) (w 0x261c71f82970666 0x1d1c48a88f5128a 0x1a4c70b8a390e42 0x7ac37c86f3046a)))) (q (q (q (w 0x261ec811d190e 0xc004802d0031 0x11b2004c5990cee 0x385c3c588f50412) (w 0x6464386f30d26 0x940008009005a 0x4e70288688013 0x2601280010012)) (q (w 0x121a00ac69311ad 0x4fc22885df1d72 0x1dbc34988f50382 0xdb408e8c870df2) (w 0x5c00a802d0032 0xe0008002802b 0x149428f82cb12f5 0xcf40388d73144e))) (q (q (w 0x321c0f586f71f2e 0x16640168019023a 0x9400180150c1e 0x9400980090002) (w 0x1a4c47a40038002 0x4c00180010152 0x512001c001004a 0x7ec41a40098a2a)) (q (w 0x369c2b084510aae 0x4e3ca877314a6 0x4ac000800313a1 0x68444883de8003) (w 0xe002829f054a 0x128200ac7470f16 0xd2010cce713c2 0x126a012c0d90826))))))))) (q (q (q (q (q (q (q (q (w 0x37c00080810162 0x3ba000c0170002 0x64c077402b8bca 0x147457b402d80d6) (w 0x22d440d90210436 0x3f5c707403589e6 0xaac71f871b0e9a 0x383c36d881e806f)) (q (w 0x13e209804a807b 0x67c31f8aed01dd 0x7d403681cd08b6 0x432783010446) (w 0xcc41c88f3680ab 0x35544978a27135e 0x479d81630c9e 0x39c04f81f480b3))) (q (q (w 0x156000830100aa 0x17842aa863f01dd 0x16e32786b50bbe 0x24c39f84431461) (w 0x64408381ff06b6 0x1094022805b007e 0x1e00380011596 0x2bbc7fa8137102d)) (q (w 0xb0c2898fd50152 0x1adc198836b0aae 0x4840b1864f1e6e 0xb1c0ee8f3b0032) (w 0x16cc0b980010b66 0xfe000888b02ca 0x5642a3810d15c1 0x15401f84ad000e)))) (q (q (q (w 0x64090803500b2 0x58c445830102ca 0x3ba003c0011e76 0x8c0ee85e10a8e) (w 0xa40ff836b0d6a 0xc0432787090586 0x1c57c81d48047 0x4ac44581650046)) (q (w 0x93401540078002 0x7340988d17043e 0x4261865b0952 0x84410f81308047) (w 0x1c01140298b0a 0x4145c1803c8047 0x4254801f0fae 0x1d1c3a689b713a6))) (q (q (w 0x8c0968cbf130e 0x1dc79d80071a3e 0x130c68e40238002 0x8c00080291bd2) (w 0x218411d88ec8047 0x6ac3ac820d0196 0x4261801f034a 0x261c3a389610076)) (q (w 0x8c0968cbf0556 0x347c34d800100ee 0x2b8a011cf3b000e 0x13fc3c186fd03ae) (w 0xa84694820f081a 0x640008585148e 0x229c7ec814c8057 0x34e427c886306ae))))) (q (q (q (q (w 0xd679d8d1f197e 0x1f44673868311e5 0x13fc3c1877b0dfa 0x24a420185ad081a) (w 0x77c100800b0442 0xd42c28a470056 0x8c00c812105ba 0x3cec0038d1f0002)) (q (w 0xd600080c68047 0xd4014c12d0051 0x4dc46740358002 0xee42a88c71036) (w 0x2a437987470121 0x4078403f99ce 0x219c06b89f2808b 0x1a6c40888511af2))) (q (q (w 0x8cc1cd8ace80ab 0x71401f87ff11e6 0xb74022803b00aa 0x17e401a80190242) (w 0x347c0008f3b0046 0x8644ee4007800e 0x226446388cf0216 0x383c5ea402390aa)) (q (w 0x8c40d40358be6 0x3724054803c8047 0xaac3a38a2713a6 0x4ac003403b930e) (w 0x206c10d8026800f 0xbd40f74027918e 0x149c47a83f901aa 0x1bcc3728879103e)))) (q (q (q (w 0x1d2404e80a30152 0xaac4c38a270e8e 0x1bcc00a403d8242 0x24944538c87144e) (w 0x23bc4148909110e 0x48400c803d06ae 0x28e40b08608807b 0x79c129826b05e6)) (q (w 0x392c13c89af0df2 0x166400080a919ce 0xcec44e403f8556 0xfc7504055903e) (w 0x1c013803d00aa 0xa40908019148e 0x1b3a02ccf3b0002 0x161433b8059192e))) (q (q (w 0x9a02cc0010052 0x9e79d8019007a 0x235467381e50ded 0x45238899118e) (w 0x2c2e287ca807b 0x82c33080b50802 0x3e440f400b8b0a 0x1bf437388e910f2)) (q (w 0x1e0c04e80a90e9e 0x2c25684fd089a 0xb740158027007a 0x1c79d80591a3e) (w 0xa40908019148e 0x171c20c400b8002 0x9e0a985ab00f2 0xaac49181e5114d)))))) (q (q (q (q (q (w 0x2a46738a270dee 0x3844c340298002 0xa4477889d11e6 0xa60008a47007a) (w 0x273c70e80131159 0xf64c3874f0152 0xf440f80351139 0xec4c387470de6)) (q (w 0xd40c68858806b 0x8c4c3874d136e 0x1dc79d800b000e 0x2c427740358002) (w 0x206c7ab8557102a 0x1dc42a8899118e 0x130c296403b8002 0x403b80a90002))) (q (q (w 0xcec428403d80aa 0xec01e80599022 0xd679d8007006a 0x1e2c13486cb0009) (w 0x8643798d2f109e 0x268419f83350216 0x235c6b788cf0046 0x232c44c88c71036)) (q (w 0x8e79d885510e6 0x209c4828003123d 0x2a451389dd0432 0x339c379878b0e8e) (w 0x205c00188ac8077 0x1e2c07f803b1142 0x1be437987210e8e 0xe0548a2719ce)))) (q (q (q (w 0x144c05882f5101d 0x42c41789990952 0x400f81050002 0x4943fc403b8006) (w 0x10b201ec29d0552 0x1a843cf87b114c6 0x1f6c3a383df1122 0x444e982a50f52)) (q (w 0x23d4085831f1482 0x207c44e8e0f11da 0x401d88e910f2 0x274c00a403b8c1e) (w 0x127a02dc9d9063e 0x130c16380cb0b02 0x400a89d30636 0x864434885d109a))) (q (q (w 0x1405080ec802b 0x1d344b089b70532 0x43c00a83e30e8e 0x21a410c805b0212) (w 0x204442c885110c2 0x1601d884d10ba 0x317c1298e8d00f5 0x209c10c84c3109e)) (q (w 0x7c19880010676 0x5605484d70002 0x12a402381711d19 0x54082803b8986) (w 0x15429880590002 0x401a800509ae 0x1c00580231e76 0x1e543538ad2800b))))) (q (q (q (q (w 0x23b447a80110492 0xc40f889d1c1e 0x86402d40038002 0x2164428886110d2) (w 0xc426885d1022 0xcec02788268007 0x5654f877d1382 0x5440b81371149)) (q (w 0x15402c8ce70dee 0x1400c81210006 0x2c0038f3b0046 0x28407240038256) (w 0x21440978866800b 0x5bc0bc40078bf2 0x2e000807b084a 0x218447680a90a59))) (q (q (w 0xe00b8002802b 0x10d427b847116e9 0x23c00185390b12 0x23c01380010b0a) (w 0x42c2812b1116 0x4b40e680728047 0x42c284c3093e 0x38bc28d8f52804f)) (q (w 0xa46568b41202e 0x1a2a01ac001148e 0x2352023c65d02de 0x32b45a0851b007e) (w 0x452380290056 0x65457f40298032 0x229c6e4889d1b9a 0xa408e88ab13ee)))) (q (q (q (w 0x914110867b081a 0x77c0058be70b2e 0x161452382011612 0x2e01380190002) (w 0x27dc45382ab08d1 0x47444c8835115a 0x4523800b006a 0x1ea014c0270032)) (q (w 0x16140238bc9012e 0x1c946e9402b8002 0x35544978a911456 0x334c2d6814b03b6) (w 0x107c5f3867b041e 0x116c22b807500f6 0x4f405884c90232 0xac0a3800b0052))) (q (q (w 0x9c00c80b7008e 0x4ac52385850046 0x1f8a005c0030002 0xb0c1ad81ff0c02) (w 0x5240018001134a 0x9e00180010602 0x155c3c48e2f10f5 0x16240e68029820a)) (q (w 0x130c4cc828500ee 0x400184750a72 0x13ac49e8a6c806b 0x4746e18d7910c6) (w 0x231c40a8e2e807f 0x289c0548e0e80ab 0x253453640599d8a 0xd5c6de8919190e))))))) (q (q (q (q (q (q (w 0x11a447a405b90c6 0x15480b82ab107a 0x125451e8e3e80bf 0xaac379824f0e8e) (w 0x28f416d84e080c3 0x184673887911ea 0xce4199868f0b5a 0x146428a80590662)) (q (w 0x15602a805f0556 0x13ac7e285611375 0x15602a88691062 0x28ac10683331de5) (w 0x3f64484805b029a 0x218c4688357110e 0x377a02ac00100aa 0x3f1407282ab0142))) (q (q (w 0xfc42a886310b2 0x4746e18117023e 0x17c194403f8002 0x115c5998159010e) (w 0xfc02a851307fa 0x9c01a80190006 0x15840c3403f8016 0x20d445688a7113a)) (q (w 0x214443588a11132 0x14b201fc027007e 0x35bc4638255095a 0x125451d86f880ab) (w 0x85c01b405f99ce 0x1f1430a86a30d4a 0x23d45158011013a 0x383c47688e910f2)))) (q (q (q (w 0xccc34785ad00be 0xaac02c83310672 0x64013800100aa 0x24ec02440378016) (w 0xd344b440498f4e 0x8342d6879d0d1e 0x103c0248a4b1a92 0x2154434886110b2)) (q (w 0x64000803710ba 0xde0058027006a 0x1246ef80051495 0x215442c8fc50556) (w 0x4746e18117023e 0x640058001006e 0xccc6374005806a 0x392c4ee820d04d2))) (q (q (w 0x4746438235109e 0x23bc7ec890900b6 0x218c4688357110e 0x15ac11440378002) (w 0x6400280368093 0x1241fe800b006a 0x12f2002c003007e 0x372444e80130556)) (q (w 0x228444c88ad114e 0x9c002885110d6 0x102c0b885ea800b 0xc1fe853d08f2) (w 0xa140e681008027 0x400184750986 0x1ea44e0804a806b 0x321c00886f70f06))))) (q (q (q (q (w 0x35bc46388cf116a 0x2bc201fc11d0002 0x69c2b08d650012 0x13c482891f1086) (w 0x1df454f87470f16 0x7ac37b86f31382 0x474054840f19ce 0xaf42ca8e8c8013)) (q (w 0x1ffc19880f700c6 0x383c51e87430492 0xc09a80010012 0x2601a8019023a) (w 0x86440281f7120d 0x1ffc04a8088809f 0x13c4ee814d1cb2 0x18c1988369038a))) (q (q (w 0xc00080b10092 0x2401a8019023a 0x2601a8019007e 0x3c842468dab0af5) (w 0x3ca01fca0b053a 0x15ec32c878b1276 0x36bc790848d0736 0xe9c2b0803f1aaa)) (q (w 0x21640008003134a 0x1fd424b8448807f 0xb40fb89211aaa 0x12403183691aee) (w 0x86401f88310162 0x35e4434886110b2 0x44d2800910aa 0x6400280270006)))) (q (q (q (w 0x26005812b006a 0x3244f78095052d 0x6f402b81430f06 0x1a14256847f0082) (w 0x15446f6829d18a6 0x3f8c312861f15ca 0x59c0b8817b03e2 0x6d4009825300da)) (q (w 0x17ec22b8e8d03da 0xc28983fd1792 0x4ac01a80190002 0x3cc49e8af08027) (w 0xc04186590662 0x15d4672403f8002 0x1fe2020c4150736 0xf41f080410036))) (q (q (w 0x269409a83a7007e 0x6e45080010006 0x24843fc849705dd 0xda4672802d03ee) (w 0x20d4058804900c6 0x22b46e484130036 0x214444c889d114a 0x6400989a50012)) (q (w 0x4ac0138005006a 0x1600580030002 0x26643eb80290b11 0x2600084c3039a) (w 0x103453683270f4d 0x3c2c081290a22 0x2d3c21e8557005e 0x144c042853708ae)))))) (q (q (q (q (q (w 0x1440e680150012 0xc00084c300ee 0x392a004c00b000a 0x1645a0833d1c4e) (w 0x6408e80550556 0x2400c803700a6 0x26002800b0002 0xaac6e682130031)) (q (w 0x229c44e88a51b92 0x2444c801f1156 0x26002800b0002 0x1f5c09485330075) (w 0x130c02881cd11c2 0x233a007c0030002 0x5646388d50042 0x3bbc02c82370d01))) (q (q (w 0x247419e851b0072 0x254405481eb081e 0x6e08e8ce70dee 0x35244ee80bf09fd) (w 0x123c00d82190826 0x2a7c12084ad05de 0x2a467386f70efa 0x35d200dc019023a)) (q (w 0x1a0427f8edb0d42 0xa741c887830fb6 0x16412480110a36 0x2d0470788ed11e6) (w 0x183c00080150036 0x240078019023a 0x1302008c00b000a 0x146c4348ec900fe)))) (q (q (q (w 0x21546508867000e 0x2400780190022 0x10aa003c00b000a 0x1bc567878b091a) (w 0xaa41f987f88023 0x99c00e4015853a 0x12f40d487950e02 0x441a48347002a)) (q (w 0x434d85f90466 0x1372008c8a110d6 0x56764857909e2 0x1bf43f780250361) (w 0x299a00dc7950f16 0x3b43658ce304ae 0x29a404d834d0d4e 0xd241a3801b1632))) (q (q (w 0x46c00888ad002a 0x37240108413022a 0x22ac4fb889d114a 0x214443588a11132) (w 0x2c0078019000e 0x160958009000a 0xca003c45b03f9 0x1cc2004c0030002)) (q (w 0x2f1406781e10442 0x6dc00180b10ada 0x126c00485f5001a 0x1140008585000a) (w 0x161410081df1afa 0x22d46da400b8002 0x12b4228873b0436 0x15b40e3823900fa))))) (q (q (q (q (w 0x26428d85f5001a 0x424d80090f7e 0xc435c400f800a 0x2c00740118bf2) (w 0x10a005c0050392 0x27bc14c898100ba 0x1f6c08f81170826 0x16bc77786bf12ea)) (q (w 0x3284155851b0432 0x213442a8a4710c2 0x1efc008823d0016 0x424d81070012) (w 0x26406285f50166 0x334c0a54009800a 0x1c02380cf027a 0x2dc2c280030162))) (q (q (w 0x340db8001028e 0x8c00485f50936 0x12a003c02b000a 0x1db439c877d153e) (w 0x35bc45a8fb90ee6 0x208c04c800d0e76 0x3140038099023a 0x26946be400b800a)) (q (w 0x4c0018001170e 0x126c005823d03ee 0x2e00380050bea 0x292c12984510eed) (w 0x1dbc4bb829b1c66 0x35bc3c1877f13de 0x86404c873b02fa 0x208c0058005018a)))) (q (q (q (w 0x140e48005000e 0x1f9c5a48d76800f 0x444016807b009a 0xc02483fd0162) (w 0x2f442aa400b8002 0x362439a84ad0ede 0x3c04005400d8642 0xc00682c7005a)) (q (w 0x35e405888610432 0x73a005c001148e 0x292c38a87a913de 0x34407280e904ce) (w 0x29c0058105022e 0x3f141558ddf0142 0x213404c81b7047a 0x291c430821910aa))) (q (q (w 0x126c02483fd018a 0x2e0018001000a 0x7dc5c389a51aed 0x1241fe873b0016) (w 0x17d4000849b0006 0x292a001c007000a 0x1f243e885811276 0x8140ce82eb0d02)) (q (w 0x8640008299053e 0x1604322400b858e 0x15c525864b095a 0x25443be8a9f0d02) (w 0x1944340400d8002 0x1cac49d81270fa2 0x407280e91496 0x3c050800a801f)))))))) (q (q (w 0x36c08f800d0e3e 0x16d44c9831f058e 0x1cec6bc897501ba 0x217442680090966) (w 0x291c430821910aa 0x146c65080c50002 0x1404c80030f7e 0xb812b000e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h23 h48 h55 h59 h61 h79 h95 h97 h103 h109 h112 h117 h125
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3907,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z906 82),(R u98 Z1736 98),(R u117 Z2788 117)⟩,⟨⟨Z276,Z4004,Z276,Z276⟩,(R u82 Z1109 82),(R u98 Z1950 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z498,Z4122,Z498,Z498⟩,(R u82 Z1319 82),(R (R Z2196 u47 47) u59 59),Z3489⟩,⟨Z694,(R u95 Z1475 95),Z2488,Z3722⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3929,(R u1 Z100 1),(R u1 Z100 1)⟩,Z953,Z1792,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u23 Z316 23),Z4042,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u23 Z1185 23),Z2053,(R u61 Z3184 61)⟩,⟨⟨Z534,Z4162,Z534,Z534⟩,(R (R Z1367 u31 31) u59 59),Z2233,Z3540⟩,⟨Z721,Z1513,(R (R Z2620 u55 55) u59 59),Z3784⟩⟩,⟨⟨⟨Z172,Z3954,Z172,Z172⟩,(R u82 Z998 82),(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z388,Z4063,Z388,Z388⟩,(R Z1229 u87 87),(R u109 Z2097 109),Z3319⟩,⟨Z599,Z1403,(R Z2271 u112 112),Z3596⟩,⟨Z783,Z1540,Z2678,Z3830⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3975 u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u117 Z1059 117),(R u34 Z1910 34),Z2998⟩,⟨⟨(R u1 Z424 1),Z4097,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1280,(R u98 Z2148 98),Z3403⟩,⟨Z630,Z1436,(R u48 Z2345 48),Z3644⟩,⟨Z820,(R (R Z1630 u31 31) u64 64),(R u117 Z2733 117),Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z912 82),(R u98 Z1742 98),Z2795⟩,⟨⟨Z287,Z4010,Z287,Z287⟩,(R u82 Z1119 82),(R (R Z1983 u47 47) u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z515,Z4145,Z515,Z515⟩,(R u82 Z1328 82),(R Z2218 u111 111),Z3496⟩,⟨Z702,(R u95 Z1484 95),(R u34 (R u18 Z2551 18) 34),Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3936,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z966 u87 87),Z1799,(R Z2911 u128 128)⟩,⟨⟨(R u23 Z320 23),Z4047,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u23 Z1190 23),(R (R Z2061 u103 103) u112 112),(R Z3203 u64 64)⟩,⟨⟨Z547,Z4166,Z547,Z547⟩,(R u95 Z1373 95),(R u48 Z2240 48),Z3559⟩,⟨Z726,Z1525,(R (R Z2645 u119 119) u123 123),Z3792⟩⟩,⟨⟨⟨Z176,Z3959,Z176,Z176⟩,(R u82 Z1008 82),(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z401,Z4068,Z401,Z401⟩,Z1236,(R u109 Z2109 109),Z3327⟩,⟨Z607,Z1412,(R u109 Z2311 109),Z3616⟩,⟨(R u48 Z787 48),Z1546,Z2682,Z3847⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3980 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1077 18),(R u34 Z1918 34),Z3007⟩,⟨⟨(R u65 Z440 65),(R Z4106 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1287,(R u98 Z2157 98),Z3441⟩,⟨(R u109 Z651 109),Z1440,(R u109 Z2363 109),Z3670⟩,⟨(R u18 (R u1 Z836 1) 18),(R u95 Z1635 95),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3919 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u23 Z922 23),Z1752,Z2878⟩,⟨⟨(R Z296 u66 66),Z4014,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u23 Z1135 23),Z2014,(R Z3123 u128 128)⟩,⟨⟨Z522,Z4149,Z522,Z522⟩,(R u82 Z1334 82),(R (R Z2222 u111 111) u123 123),Z3517⟩,⟨Z706,Z1500,(R u98 (R u82 Z2577 82) 98),Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3940 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z972 18),(R u34 Z1810 34),Z2922⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z4051,(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,Z1200,Z2068,Z3223⟩,⟨(R Z559 u79 79),Z1394,Z2252,Z3574⟩,⟨(R (R Z748 u31 31) u47 47),Z1530,Z2654,Z3800⟩⟩,⟨⟨⟨Z187,(R Z3964 u79 79),Z187,Z187⟩,Z1021,Z1852,Z2978⟩,⟨⟨Z405,Z4075,Z405,Z405⟩,Z1259,(R u34 Z2122 34),Z3337⟩,⟨Z614,Z1423,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3620⟩,⟨(R u48 Z792 48),(R u127 (R u95 Z1583 95) 127),Z2692,Z3858⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3986,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1088 18),(R u98 Z1936 98),Z3015⟩,⟨⟨(R u65 Z447 65),(R Z4111 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1297 18),Z2166,Z3458⟩,⟨(R u109 Z663 109),(R u61 Z1454 61),Z2375,Z3686⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1658 u128 128),Z2753,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3924,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u23 Z935 23),Z1770,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z309,Z4035,Z309,Z309⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2021,(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨⟨Z529,Z4154,Z529,Z529⟩,Z1349,(R u48 Z2228 48),Z3527⟩,⟨Z716,Z1504,Z2594,Z3769⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3946,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R u34 Z1814 34),Z2946⟩,⟨⟨Z380,Z4058,Z380,Z380⟩,Z1225,(R u109 Z2091 109),(R (R Z3227 u125 125) u128 128)⟩,⟨Z590,Z1399,Z2259,Z3579⟩,⟨Z778,Z1535,Z2665,Z3823⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z3969 u79 79) u103 103),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u23 Z1037 23),(R u109 Z1887 109),Z2992⟩,⟨⟨(R u1 Z417 1),(R Z4079 u103 103),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1268,(R u34 Z2134 34),Z3384⟩,⟨Z618,Z1429,(R u48 Z2341 48),Z3637⟩,⟨(R u48 Z797 48),Z1606,Z2696,Z3863⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3993 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1100,(R u98 Z1943 98),Z3087⟩,⟨⟨Z455,Z4117,Z455,Z455⟩,(R u18 Z1305 18),Z2185,Z3464⟩,⟨Z677,(R u61 Z1466 61),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3706⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1669 1) 34),(R u117 Z2781 117),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3911,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z907 82),(R u98 Z1737 98),(R u117 Z2789 117)⟩,⟨⟨Z281,Z4005,Z281,Z281⟩,(R u82 Z1113 82),Z1955,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4123,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1322 82),Z2198,Z3491⟩,⟨Z695,(R u95 Z1476 95),(R Z2513 u53 53),Z3724⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3932,(R u1 Z101 1),(R u1 Z101 1)⟩,Z963,(R (R Z1794 u97 97) u103 103),(R Z2908 u119 119)⟩,⟨⟨(R u23 Z317 23),Z4043,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u23 Z1186 23),Z2056,(R u61 Z3185 61)⟩,⟨⟨Z541,Z4163,Z541,Z541⟩,(R u95 Z1368 95),(R u48 Z2235 48),Z3542⟩,⟨Z722,Z1514,Z2623,Z3787⟩⟩,⟨⟨⟨Z173,Z3955,Z173,Z173⟩,(R u82 Z999 82),(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z391,Z4064,Z391,Z391⟩,(R Z1230 u87 87),(R u109 Z2102 109),Z3321⟩,⟨Z604,Z1404,(R Z2275 u112 112),Z3602⟩,⟨(R u48 Z784 48),Z1541,Z2679,Z3831⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3977 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u117 Z1069 117),(R u34 Z1911 34),Z3001⟩,⟨⟨Z429,Z4099,Z429,Z429⟩,Z1282,(R u98 Z2151 98),Z3428⟩,⟨Z632,Z1437,(R Z2354 u45 45),Z3651⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1631 u31 31) u64 64),(R u117 Z2736 117),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z914 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2799⟩,⟨⟨Z288,Z4011,Z288,Z288⟩,(R u82 Z1120 82),(R (R Z1984 u47 47) u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z518,Z4146,Z518,Z518⟩,(R u82 Z1329 82),(R (R Z2219 u111 111) u123 123),Z3498⟩,⟨Z703,(R u95 Z1485 95),(R u34 (R u18 Z2557 18) 34),Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3937,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z969 u87 87),(R u34 Z1801 34),Z2912⟩,⟨⟨Z322,Z4048,Z322,Z322⟩,(R u23 Z1191 23),(R (R Z2062 u103 103) u112 112),Z3220⟩,⟨⟨Z548,Z4167,Z548,Z548⟩,(R u95 Z1379 95),(R u48 Z2241 48),Z3560⟩,⟨Z735,Z1527,(R (R Z2646 u119 119) u123 123),Z3793⟩⟩,⟨⟨⟨Z184,Z3960,Z184,Z184⟩,(R u82 Z1009 82),(R u98 Z1840 98),Z2965⟩,⟨⟨Z402,Z4071,Z402,Z402⟩,Z1239,(R Z2114 u97 97),Z3328⟩,⟨Z611,Z1413,(R u109 Z2320 109),Z3617⟩,⟨Z789,Z1547,Z2683,Z3848⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3983,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1081 18),(R u34 Z1922 34),Z3010⟩,⟨⟨(R u65 Z441 65),(R Z4107 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,(R u98 Z2160 98),Z3445⟩,⟨Z652,Z1441,(R u109 Z2364 109),Z3680⟩,⟨(R u18 (R u1 Z838 1) 18),(R u95 Z1637 95),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3920,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u23 Z924 23),Z1763,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R Z298 u66 66),Z4015,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u23 Z1141 23),(R u48 Z2016 48),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z524,Z4150,Z524,Z524⟩,Z1337,Z2223,Z3521⟩,⟨Z711,Z1501,(R u98 (R u82 Z2583 82) 98),Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3942,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z973 18),(R u34 Z1811 34),(R u61 Z2930 61)⟩,⟨⟨Z353,(R Z4053 u103 103),Z353,Z353⟩,Z1222,Z2080,(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z564 u79 79),Z1395,Z2253,Z3575⟩,⟨(R (R Z749 u31 31) u47 47),Z1532,Z2655,Z3813⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3965 u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,Z1856,Z2981⟩,⟨⟨Z406,Z4076,Z406,Z406⟩,Z1260,(R u34 Z2125 34),Z3339⟩,⟨Z615,Z1424,(R (R u109 Z2327 109) u125 125),Z3632⟩,⟨(R u48 Z793 48),(R u127 (R u95 Z1586 95) 127),Z2693,Z3860⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3987,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1089 18),(R u98 Z1937 98),Z3016⟩,⟨⟨(R u65 Z449 65),(R Z4112 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1299 18),Z2170,Z3460⟩,⟨(R u109 Z664 109),(R u61 Z1456 61),(R Z2381 u112 112),Z3688⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1663 1) 34),Z2767,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3925,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u23 Z936 23),Z1780,Z2898⟩,⟨⟨(R u23 Z310 23),Z4036,(R u23 Z310 23),(R u23 Z310 23)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u48 Z2025 48),Z3177⟩,⟨⟨Z530,Z4155,Z530,Z530⟩,(R (R Z1363 u31 31) u59 59),(R u48 Z2229 48),Z3536⟩,⟨Z718,Z1508,(R (R Z2615 u55 55) u59 59),Z3771⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3947,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z984 18),(R u98 Z1826 98),Z2947⟩,⟨⟨Z382,Z4059,Z382,Z382⟩,Z1226,Z2093,(R Z3228 u125 125)⟩,⟨Z593,Z1400,Z2265,Z3582⟩,⟨Z779,Z1536,Z2670,Z3826⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3970 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1048 u53 53),(R u117 (R u109 Z1898 109) 117),Z2994⟩,⟨⟨(R u1 Z420 1),Z4081,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1273,(R u34 Z2135 34),Z3395⟩,⟨Z619,Z1430,(R u48 Z2342 48),Z3639⟩,⟨Z814,Z1617,Z2697,Z3864⟩⟩,⟨⟨⟨Z244,(R Z3994 u103 103),Z244,Z244⟩,(R u82 Z1103 82),(R u98 Z1944 98),Z3091⟩,⟨⟨Z486,Z4118,Z486,Z486⟩,(R u18 Z1306 18),(R (R Z2191 u47 47) u59 59),Z3465⟩,⟨Z680,(R u61 Z1467 61),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3716⟩,⟨(R u82 Z901 82),(R u34 Z1723 34),(R u117 Z2782 117),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3912,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z909 82),(R u98 Z1739 98),Z2793⟩,⟨⟨Z282,Z4006,Z282,Z282⟩,(R u82 Z1114 82),(R (R Z1979 u47 47) u55 55),Z3111⟩,⟨⟨Z512,Z4141,Z512,Z512⟩,(R u82 Z1323 82),Z2211,Z3493⟩,⟨Z698,Z1478,(R u117 Z2525 117),Z3729⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3933,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z964 u87 87),(R (R Z1795 u97 97) u103 103),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z318,Z4044,Z318,Z318⟩,(R u23 Z1187 23),(R (R Z2058 u103 103) u112 112),(R u61 Z3186 61)⟩,⟨⟨Z542,Z4164,Z542,Z542⟩,Z1370,(R u48 Z2236 48),Z3543⟩,⟨Z723,Z1515,(R (R Z2641 u119 119) u123 123),Z3789⟩⟩,⟨⟨⟨Z174,Z3957,Z174,Z174⟩,(R u82 Z1000 82),(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z398,Z4065,Z398,Z398⟩,(R Z1231 u87 87),(R u109 Z2103 109),Z3324⟩,⟨Z605,Z1406,(R u109 Z2307 109),Z3613⟩,⟨Z785,Z1542,Z2680,Z3832⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3978 u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1070 u87 87),(R u34 Z1916 34),Z3003⟩,⟨⟨(R u65 Z434 65),Z4101,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1285,(R u98 Z2152 98),Z3434⟩,⟨(R Z643 u45 45),Z1438,(R u109 Z2361 109),Z3661⟩,⟨(R (R Z827 u79 79) u112 112),(R u95 Z1633 95),(R u117 Z2745 117),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3917,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R Z916 u66 66) 82),Z1746,Z2805⟩,⟨⟨Z289,Z4012,Z289,Z289⟩,(R u82 Z1121 82),Z2011,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z519,Z4147,Z519,Z519⟩,(R u82 Z1331 82),(R Z2220 u123 123),Z3500⟩,⟨Z704,(R u95 Z1487 95),(R u34 (R u18 Z2560 18) 34),Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3938,(R u65 Z117 65),(R u65 Z117 65)⟩,Z970,(R u34 Z1802 34),(R u61 Z2917 61)⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z4049,(R (R (R Z350 u79 79) u87 87) u103 103),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,(R u23 Z1192 23),Z2064,Z3221⟩,⟨Z554,Z1381,(R u48 Z2242 48),Z3561⟩,⟨(R Z745 u31 31),Z1528,Z2647,Z3794⟩⟩,⟨⟨⟨Z185,(R Z3961 u79 79),Z185,Z185⟩,(R u82 Z1011 82),(R u98 Z1841 98),Z2966⟩,⟨⟨Z403,Z4072,Z403,Z403⟩,Z1247,Z2117,Z3333⟩,⟨Z612,Z1415,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3618⟩,⟨(R u48 Z790 48),Z1548,Z2690,Z3849⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3984,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1083 18),(R u34 Z1923 34),Z3012⟩,⟨⟨(R u65 Z443 65),(R Z4108 u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1290 18),(R u98 Z2161 98),Z3449⟩,⟨(R u109 Z653 109),Z1442,(R u109 Z2365 109),Z3683⟩,⟨(R u18 (R u1 Z840 1) 18),(R u95 Z1640 95),(R (R u117 Z2751 117) u125 125),Z3875⟩⟩⟩,⟨⟨⟨⟨Z88,Z3921,Z88,Z88⟩,Z926,Z1765,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z300,Z4016,Z300,Z300⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u48 Z2019 48),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z525,Z4151,Z525,Z525⟩,Z1341,(R u48 Z2224 48),Z3524⟩,⟨Z714,Z1502,(R u98 (R u82 Z2586 82) 98),Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3944,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),(R u34 Z1812 34),(R u61 Z2931 61)⟩,⟨⟨Z377,Z4054,Z377,Z377⟩,Z1223,(R Z2085 u45 45),(R (R Z3225 u125 125) u128 128)⟩,⟨Z565,Z1397,Z2257,Z3577⟩,⟨(R (R Z750 u31 31) u47 47),Z1533,Z2656,Z3816⟩⟩,⟨⟨⟨Z194,(R Z3966 u79 79),Z194,Z194⟩,(R u23 Z1025 23),(R (R Z1877 u45 45) u53 53),Z2989⟩,⟨⟨(R u1 Z411 1),Z4077,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1265,(R u34 Z2128 34),Z3357⟩,⟨Z616,Z1426,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3633⟩,⟨(R u48 Z795 48),(R u127 (R u95 Z1592 95) 127),Z2694,Z3861⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3988,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1093 18),(R u98 Z1938 98),Z3017⟩,⟨⟨(R u65 Z450 65),(R Z4113 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1302 18),Z2174,Z3462⟩,⟨(R Z665 u79 79),(R u61 Z1457 61),(R u48 Z2453 48),Z3697⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1666 1) 34),Z2768,(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3926,(R u1 Z92 1),(R u1 Z92 1)⟩,Z941,Z1781,Z2901⟩,⟨⟨(R u23 Z314 23),(R Z4038 u103 103),(R u23 Z314 23),(R u23 Z314 23)⟩,Z1182,(R u48 Z2028 48),(R u61 Z3182 61)⟩,⟨⟨Z531,Z4156,Z531,Z531⟩,(R (R Z1364 u31 31) u59 59),(R u48 Z2230 48),Z3538⟩,⟨Z719,Z1510,(R (R Z2616 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨Z139,(R Z3949 u103 103),Z139,Z139⟩,(R u18 Z985 18),(R u98 Z1827 98),Z2948⟩,⟨⟨Z383,Z4061,Z383,Z383⟩,Z1227,Z2094,Z3317⟩,⟨Z594,Z1401,Z2269,Z3589⟩,⟨Z780,Z1538,Z2671,Z3828⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3973 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1057,Z1905,Z2995⟩,⟨⟨(R u1 Z421 1),Z4091,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1274,(R u34 Z2137 34),Z3397⟩,⟨Z620,Z1432,(R u48 Z2343 48),Z3641⟩,⟨Z815,(R (R Z1628 u31 31) u64 64),Z2699,Z3866⟩⟩,⟨⟨⟨Z247,Z3995,Z247,Z247⟩,(R u82 Z1107 82),(R u98 Z1948 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z489,Z4120,Z489,Z489⟩,(R u18 Z1308 18),(R (R Z2193 u47 47) u59 59),Z3467⟩,⟨Z681,(R Z1468 u31 31),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3719⟩,⟨(R u82 Z902 82),(R u34 (R Z1729 u2 2) 34),(R u117 Z2783 117),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3914,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z910 82),(R u98 Z1740 98),Z2794⟩,⟨⟨Z283,Z4009,Z283,Z283⟩,(R u82 Z1115 82),(R (R Z1982 u47 47) u55 55),Z3112⟩,⟨⟨Z513,Z4142,Z513,Z513⟩,(R u82 Z1325 82),(R (R Z2217 u111 111) u123 123),Z3495⟩,⟨Z700,Z1481,(R Z2538 u97 97),Z3745⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3934,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z965 u87 87),(R (R Z1798 u97 97) u103 103),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u23 Z319 23),Z4046,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u23 Z1189 23),(R (R Z2059 u103 103) u112 112),(R u61 Z3187 61)⟩,⟨⟨Z546,Z4165,Z546,Z546⟩,(R u95 Z1372 95),Z2239,Z3553⟩,⟨Z725,Z1516,(R (R Z2642 u119 119) u123 123),Z3791⟩⟩,⟨⟨⟨Z175,Z3958,Z175,Z175⟩,(R u82 Z1007 82),(R u98 Z1838 98),(R Z2963 u125 125)⟩,⟨⟨Z400,(R Z4067 u103 103),Z400,Z400⟩,Z1235,Z2106,Z3325⟩,⟨Z606,Z1407,(R u109 Z2309 109),Z3614⟩,⟨(R u48 Z786 48),Z1545,Z2681,Z3842⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3979 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1076,(R u34 Z1917 34),Z3004⟩,⟨⟨(R u65 Z437 65),(R Z4103 u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1286,(R u98 Z2154 98),Z3439⟩,⟨Z650,Z1439,(R u109 Z2362 109),Z3665⟩,⟨(R u18 (R u1 Z833 1) 18),(R u95 Z1634 95),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3918,(R u65 Z29 65),(R u65 Z29 65)⟩,Z917,Z1751,Z2859⟩,⟨⟨Z293,Z4013,Z293,Z293⟩,Z1126,(R u48 Z2013 48),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z520,Z4148,Z520,Z520⟩,(R u82 Z1332 82),(R (R Z2221 u111 111) u123 123),Z3506⟩,⟨Z705,(R Z1498 u125 125),(R u34 (R u18 Z2561 18) 34),Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3939,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z971 18),(R u34 Z1803 34),(R u61 Z2919 61)⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z4050,(R (R (R Z351 u79 79) u87 87) u103 103),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,Z1197,Z2067,Z3222⟩,⟨Z558,(R Z1391 u123 123),Z2247,Z3572⟩,⟨(R (R Z747 u31 31) u47 47),Z1529,Z2652,Z3799⟩⟩,⟨⟨⟨Z186,(R Z3962 u79 79),Z186,Z186⟩,(R u82 Z1012 82),Z1850,Z2968⟩,⟨⟨Z404,Z4073,Z404,Z404⟩,Z1251,(R u34 Z2119 34),Z3335⟩,⟨Z613,Z1418,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3619⟩,⟨Z791,Z1551,Z2691,Z3854⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3985,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1087 18),(R u98 Z1932 98),Z3013⟩,⟨⟨(R u65 Z446 65),(R Z4110 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1293 18),(R u98 Z2163 98),Z3452⟩,⟨(R u109 Z654 109),Z1447,Z2374,Z3684⟩,⟨(R u82 (R u65 Z859 65) 82),Z1643,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3923,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u23 Z934 23),Z1768,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u23 Z308 23),Z4034,(R u23 Z308 23),(R u23 Z308 23)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u48 Z2020 48),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z528,Z4152,Z528,Z528⟩,Z1344,Z2226,Z3525⟩,⟨Z715,Z1503,(R u98 (R u82 Z2587 82) 98),Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3945,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z982 18),(R u34 Z1813 34),Z2932⟩,⟨⟨Z378,Z4057,Z378,Z378⟩,Z1224,(R Z2089 u45 45),(R (R Z3226 u125 125) u128 128)⟩,⟨Z588,Z1398,Z2258,Z3578⟩,⟨Z777,Z1534,Z2664,Z3817⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3967 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u23 Z1026 23),(R u117 (R u109 Z1886 109) 117),Z2990⟩,⟨⟨(R u1 Z414 1),Z4078,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1267,(R u34 Z2132 34),Z3359⟩,⟨Z617,Z1428,Z2329,Z3635⟩,⟨(R u48 Z796 48),(R u95 (R (R Z1600 u79 79) u87 87) 95),Z2695,Z3862⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3991,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1094 18),(R u98 Z1942 98),Z3071⟩,⟨⟨(R u65 Z452 65),Z4116,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1303 18),Z2179,Z3463⟩,⟨Z671,(R u61 Z1465 61),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3704⟩,⟨(R u18 Z896 18),(R u34 (R u1 Z1668 1) 34),(R Z2778 u53 53),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3928 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,Z952,Z1782,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z315,Z4039,Z315,Z315⟩,(R u23 Z1184 23),(R u48 Z2031 48),(R u61 Z3183 61)⟩,⟨⟨Z532,Z4157,Z532,Z532⟩,(R (R Z1366 u31 31) u59 59),Z2231,Z3539⟩,⟨Z720,Z1512,(R (R Z2619 u55 55) u59 59),Z3774⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3950,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z997 82),(R u98 Z1828 98),Z2958⟩,⟨⟨Z385,Z4062,Z385,Z385⟩,Z1228,(R u109 Z2096 109),Z3318⟩,⟨Z595,Z1402,(R Z2270 u112 112),Z3591⟩,⟨(R u48 Z781 48),Z1539,Z2673,Z3829⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3974 u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u117 Z1058 117),(R u34 Z1906 34),Z2997⟩,⟨⟨(R u1 Z423 1),Z4095,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1277,(R u98 Z2145 98),Z3399⟩,⟨Z621,Z1433,(R u48 Z2344 48),Z3642⟩,⟨Z817,(R (R Z1629 u31 31) u64 64),(R u117 Z2732 117),Z3868⟩⟩,⟨⟨⟨Z275,Z3996,Z275,Z275⟩,(R u82 Z1108 82),(R u98 Z1949 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z497,Z4121,Z497,Z497⟩,(R u82 Z1316 82),(R (R Z2195 u47 47) u59 59),Z3488⟩,⟨Z690,(R u95 Z1474 95),(R (R u48 Z2461 48) u64 64),Z3721⟩,⟨(R u82 Z903 82),(R u98 Z1735 98),(R u117 Z2787 117),(R Z3906 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
