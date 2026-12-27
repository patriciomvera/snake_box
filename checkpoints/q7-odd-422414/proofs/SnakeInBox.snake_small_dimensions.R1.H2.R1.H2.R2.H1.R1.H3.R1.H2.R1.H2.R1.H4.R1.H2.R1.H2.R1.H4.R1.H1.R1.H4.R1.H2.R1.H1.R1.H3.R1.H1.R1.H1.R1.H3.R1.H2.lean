import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2575636 : Store4 := (node (node (node (node (node (lf 155655) (lf 1679561) (lf 3342661) (lf 155655)) (node (lf 17044108140563) (lf 1540278906820018198) (lf 100065759117336) (lf 17044108140563)) (node (lf 53328528793629) (lf 827491) (lf 123157516910646) (lf 53328528793629)) (node (lf 133603213615283) (lf 1693419988130267192) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 11208417415) (lf 14564335817) (lf 3539297) (lf 11208417415)) (node (lf 118207768879239) (lf 136903762043093) (lf 123155772080156) (lf 118207768879239)) (node (lf 1008894837821505688) (lf 1908841) (lf 15705071722) (lf 1008894837821505688)) (node (lf 1499191) (lf 139104597410012) (lf 1499191) (lf 1499191))) (node (node (lf 112710479126669) (lf 1504246261309063238) (lf 3482023) (lf 112710479126669)) (node (lf 50029859676187) (lf 6241869851) (lf 138549069316126) (lf 50029859676187)) (node (lf 1876149) (lf 139104127639725) (lf 16912449626) (lf 1876149)) (node (lf 136901614280857) (lf 3178761) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 3422724115) (lf 963886882651390098) (lf 10470162460) (lf 3422724115)) (node (lf 8117414157133615939732) (lf 1008927826794610844) (lf 1597614) (lf 8117414157133615939732)) (node (lf 15637881001) (lf 133605898215603) (lf 15637881001) (lf 15637881001)) (node (lf 139100906021045) (lf 3309875) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 1335431) (lf 1876173) (lf 3457359) (lf 1335431)) (node (lf 47830433718279) (lf 118761685926038) (lf 123155503644696) (lf 47830433718279)) (node (lf 53328528777241) (lf 1876195) (lf 136351656640566) (lf 53328528777241)) (node (lf 133603213598867) (lf 136905574121656) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 84122371432583) (lf 50033081294923) (lf 3359079) (lf 84122371432583)) (node (lf 100615985488007) (lf 123709622509721) (lf 10940039198) (lf 100615985488007)) (node (lf 811043) (lf 136904835915945) (lf 14362034262) (lf 811043)) (node (lf 101717107957911) (lf 1139544861982818492) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 87420906365067) (lf 123709085573325) (lf 3309941) (lf 87420906365067)) (node (lf 102814874558611) (lf 53332555817045) (lf 1597603) (lf 102814874558611)) (node (lf 1324114368157466630) (lf 1925295) (lf 15704342629) (lf 1324114368157466630)) (node (lf 1531963) (lf 3440927) (lf 1531963) (lf 1531963))) (node (node (lf 12013707411) (lf 7852433429) (lf 12214992950) (lf 12013707411)) (node (lf 1288047087694594070) (lf 1585320401323098192) (lf 15033811040) (lf 1288047087694594070)) (node (lf 102816082649227) (lf 1099011914909499570) (lf 102816082649227) (lf 102816082649227)) (node (lf 139100905906333) (lf 3506487) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 1335443) (lf 98531217785703672605851654) (lf 3473751) (lf 1335443)) (node (lf 47832447049751) (lf 66526426882133) (lf 86871887822876) (lf 47832447049751)) (node (lf 123705863954589) (lf 1892455) (lf 123157785346106) (lf 123705863954589)) (node (lf 7852204085) (lf 942187) (lf 7852204085) (lf 7852204085))) (node (node (lf 900812294652502150) (lf 7315628109) (lf 3178861) (lf 900812294652502150)) (node (lf 84628054252200188107210772) (lf 136904298930389) (lf 113260301500446) (lf 84628054252200188107210772)) (node (lf 1859747) (lf 7315742819) (lf 138552827412566) (lf 1859747)) (node (lf 1515577) (lf 3285391) (lf 1515577) (lf 1515577))) (node (node (lf 96217938911371) (lf 123709085524113) (lf 3424633) (lf 96217938911371)) (node (lf 711654513434574986) (lf 51133398229021) (lf 15033720928) (lf 711654513434574986)) (node (lf 127005875314855) (lf 860241) (lf 128658296356966) (lf 127005875314855)) (node (lf 103366643826858) (lf 3195173) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 12013756563) (lf 14832836821) (lf 1179738) (lf 12013756563)) (node (lf 720663361889681550) (lf 123709823844560) (lf 15704899690) (lf 720663361889681550)) (node (lf 12684992683) (lf 139104933028083) (lf 12684992683) (lf 12684992683)) (node (lf 811075) (lf 3375425) (lf 811075) (lf 811075)))) (node (node (node (lf 9597689991) (lf 1646665) (lf 3375457) (lf 9597689991)) (node (lf 87421443301511) (lf 66526963769429) (lf 13087506460) (lf 87421443301511)) (node (lf 88521223381137) (lf 1612345298024710182) (lf 1597530) (lf 88521223381137)) (node (lf 16443154611) (lf 745531) (lf 16443154611) (lf 16443154611))) (node (node (lf 11476885643) (lf 15906513101) (lf 3285391) (lf 11476885643)) (node (lf 7969822186296669536392) (lf 136903761928345) (lf 15369224222) (lf 7969822186296669536392)) (node (lf 1417385) (lf 1062978719843958954) (lf 15435874394) (lf 1417385)) (node (lf 8120639513) (lf 3482023) (lf 8120639513) (lf 8120639513))) (node (node (lf 7674566190327676371080) (lf 50033618214931) (lf 3187075) (lf 7674566190327676371080)) (node (lf 121506572230805) (lf 123709890863261) (lf 16912769148) (lf 121506572230805)) (node (lf 8486285992611741450374) (lf 7852679219) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102816283967642) (lf 3211559) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 86321931657363) (lf 1761367) (lf 85772107743256) (lf 86321931657363)) (node (lf 87421510402190) (lf 1859683) (lf 102266795671606) (lf 87421510402190)) (node (lf 11745452199) (lf 139104664576181) (lf 11745452199) (lf 11745452199)) (node (lf 696397) (lf 3547567) (lf 696397) (lf 696397))))) (node (node (node (node (lf 9518817198302440800262) (lf 1745097) (lf 3293511) (lf 9518817198302440800262)) (node (lf 17044108140551) (lf 119311441748167) (lf 13087473688) (lf 17044108140551)) (node (lf 2214846489) (lf 860261) (lf 15369420854) (lf 2214846489)) (node (lf 102816619585683) (lf 1693419988130136120) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 13355901063) (lf 15638077641) (lf 3162467) (lf 13355901063)) (node (lf 118209782161559) (lf 119311441764505) (lf 15369207836) (lf 118209782161559)) (node (lf 1008894837687255184) (lf 8121032807) (lf 13825163342) (lf 1008894837687255184)) (node (lf 1396146674501828646) (lf 139104597409980) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 1171471) (lf 1504246261309030414) (lf 3506545) (lf 1171471)) (node (lf 87421711769747) (lf 6107586635) (lf 1425443) (lf 87421711769747)) (node (lf 1026919682631073954) (lf 1067481769849749676) (lf 126458870415456) (lf 1026919682631073954)) (node (lf 136901614182553) (lf 3424537) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 5570224147) (lf 1744981) (lf 10604380190) (lf 5570224147)) (node (lf 8117414157133615939724) (lf 1135028616360984732) (lf 13825851470) (lf 8117414157133615939724)) (node (lf 15637749897) (lf 134156727894226) (lf 15637749897) (lf 15637749897)) (node (lf 139100906021037) (lf 3326259) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 1597575) (lf 1026937276964864194) (lf 3342675) (lf 1597575)) (node (lf 47832447000599) (lf 118761685827734) (lf 128653061865496) (lf 47832447000599)) (node (lf 6509830173) (lf 1908965) (lf 138550679928886) (lf 6509830173)) (node (lf 6863008549520194945170) (lf 136905573990584) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 92919001325703) (lf 50033081278475) (lf 3424615) (lf 92919001325703)) (node (lf 118209782145159) (lf 136903762043081) (lf 11678236702) (lf 118209782145159)) (node (lf 1368227) (lf 136904835670185) (lf 123159664394326) (lf 1368227)) (node (lf 101167352135846) (lf 1139544861982818492) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 87420906365063) (lf 123709085573321) (lf 3342709) (lf 87420906365063)) (node (lf 102814874558603) (lf 53332555817037) (lf 14362632278) (lf 102814874558603)) (node (lf 100617059377319) (lf 1892527) (lf 15705350250) (lf 100617059377319)) (node (lf 103916399648939) (lf 3490079) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 10403111059) (lf 14564368595) (lf 1597584) (lf 10403111059)) (node (lf 1288047087694594062) (lf 1585320401323098144) (lf 1425509) (lf 1288047087694594062)) (node (lf 129205167055019) (lf 133605831098546) (lf 129205167055019) (lf 129205167055019)) (node (lf 175925887434784) (lf 3522871) (lf 175925887434784) (lf 175925887434784)))) (node (node (node (lf 873787397950750854) (lf 127008023060679) (lf 3539287) (lf 873787397950750854)) (node (lf 87421443301523) (lf 66526963769431) (lf 10940022812) (lf 87421443301523)) (node (lf 88521357598865) (lf 57731273252903) (lf 128655343566906) (lf 88521357598865)) (node (lf 12416622771) (lf 942171) (lf 12416622771) (lf 12416622771))) (node (node (lf 1812062219) (lf 14027432139) (lf 3244397) (lf 1812062219)) (node (lf 101715094462613) (lf 123709622493337) (lf 117658348077086) (lf 101715094462613)) (node (lf 160535408967714) (lf 7315742795) (lf 15033172058) (lf 160535408967714)) (node (lf 3825655833) (lf 3293443) (lf 3825655833) (lf 3825655833))) (node (node (lf 96217938911367) (lf 941365585509941392) (lf 3449251) (lf 96217938911367)) (node (lf 1286173) (lf 139103322218709) (lf 15435874339) (lf 1286173)) (node (lf 100617059360903) (lf 202317388120144) (lf 133056611369066) (lf 100617059360903)) (node (lf 103366643826842) (lf 3260709) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 14161240211) (lf 16443449557) (lf 15033565280) (lf 14161240211)) (node (lf 87971601793174) (lf 123709823844512) (lf 16241770610) (lf 87971601793174)) (node (lf 15906218155) (lf 136905641320661) (lf 15906218155) (lf 15906218155)) (node (lf 1630403) (lf 3440961) (lf 1630403) (lf 1630403)))) (node (node (node (lf 10134610055) (lf 14027399367) (lf 3440993) (lf 10134610055)) (node (lf 100615985504407) (lf 66526963769417) (lf 113260167282716) (lf 100615985504407)) (node (lf 123705863938201) (lf 15504007367) (lf 15033983072) (lf 123705863938201)) (node (lf 12685090997) (lf 2072701) (lf 12685090997) (lf 12685090997))) (node (node (lf 13624369291) (lf 15906611405) (lf 3375473) (lf 13624369291)) (node (lf 1269787) (lf 9150593986187708924056) (lf 126454441230366) (lf 1269787)) (node (lf 1482921) (lf 1941613) (lf 15704342618) (lf 1482921)) (node (lf 136901614297269) (lf 3514795) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 936836693155233932) (lf 102158438020455122562727954) (lf 3219847) (lf 936836693155233932)) (node (lf 121506572230797) (lf 139103322218653) (lf 12215238710) (lf 121506572230797)) (node (lf 12416524455) (lf 134706483716307) (lf 12416524455) (lf 12416524455)) (node (lf 1548349) (lf 3326247) (lf 1548349) (lf 1548349))) (node (node (lf 99516339658901) (lf 1540279456911474758) (lf 86871619387416) (lf 99516339658901)) (node (lf 1318945) (lf 106994141370980030466244642) (lf 13087719478) (lf 1318945)) (node (lf 96218677297294) (lf 9298276040562678857908) (lf 96218677297294) (lf 96218677297294)) (node (lf 11953940565911115726914) (lf 3178821) (lf 11953940565911115726914) (lf 11953940565911115726914))))) (node (node (node (node (lf 1138823) (lf 1876169) (lf 3359055) (lf 1138823)) (node (lf 30238650343447) (lf 119311441748119) (lf 117657945423896) (lf 30238650343447)) (node (lf 6509830175) (lf 893029) (lf 128655075131446) (lf 6509830175)) (node (lf 133603213631667) (lf 1693419987324829752) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 7305658333200028598407) (lf 15638143177) (lf 3309923) (lf 7305658333200028598407)) (node (lf 100615985488019) (lf 123709622509769) (lf 128653330300956) (lf 100615985488019)) (node (lf 319523) (lf 7047274569) (lf 123159127523406) (lf 319523)) (node (lf 1396146674501828630) (lf 139104597278908) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 43432789794827) (lf 1712209) (lf 3539313) (lf 43432789794827)) (node (lf 87421711769739) (lf 12765561280206010400794) (lf 1425571) (lf 87421711769739)) (node (lf 1368103) (lf 1925351) (lf 128657893703776) (lf 1368103)) (node (lf 833265998702641304) (lf 3522841) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 3422773267) (lf 7852433491) (lf 1335440) (lf 3422773267)) (node (lf 8117414157133615890572) (lf 1843297) (lf 14362722390) (lf 8117414157133615890572)) (node (lf 102816082665643) (lf 134156727894194) (lf 102816082665643) (lf 102816082665643)) (node (lf 139100906021021) (lf 3359031) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 1204363) (lf 1630279) (lf 3359063) (lf 1204363)) (node (lf 30238650327059) (lf 118211594469526) (lf 136349643374616) (lf 30238650327059)) (node (lf 6509830169) (lf 1941733) (lf 117660227125306) (lf 6509830169)) (node (lf 4094074931) (lf 1024107) (lf 4094074931) (lf 4094074931))) (node (node (lf 92919001391241) (lf 129206375243915) (lf 3506535) (lf 92919001391241)) (node (lf 1253401) (lf 119311441666201) (lf 100066161770526) (lf 1253401)) (node (lf 1400995) (lf 1049465172316979368) (lf 15369683030) (lf 1400995)) (node (lf 101167352135830) (lf 3162371) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 96216999387271) (lf 123709085573265) (lf 3252619) (lf 96216999387271)) (node (lf 102815008776339) (lf 68725987057755) (lf 737315) (lf 102815008776339)) (node (lf 96218610196615) (lf 1695919) (lf 16644874360) (lf 96218610196615)) (node (lf 103916399648923) (lf 3522847) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 12013723795) (lf 14832804051) (lf 13825605710) (lf 12013723795)) (node (lf 1288047087694561294) (lf 1585320401323032608) (lf 1876142) (lf 1288047087694561294)) (node (lf 129205167022219) (lf 2007157) (lf 129205167022219) (lf 129205167022219)) (node (lf 581699) (lf 3277117) (lf 581699) (lf 581699)))) (node (node (node (lf 1543626759) (lf 118210990497927) (lf 3539291) (lf 1543626759)) (node (lf 100615582834835) (lf 66526426882121) (lf 11678220316) (lf 100615582834835)) (node (lf 123705863954585) (lf 1612345848116297798) (lf 14362894422) (lf 123705863954585)) (node (lf 12685058227) (lf 876635) (lf 12685058227) (lf 12685058227))) (node (node (lf 10403045515) (lf 14832738507) (lf 3309933) (lf 10403045515)) (node (lf 101715631349911) (lf 136904298930377) (lf 10603937822) (lf 101715631349911)) (node (lf 1384611) (lf 15906726115) (lf 827482) (lf 1384611)) (node (lf 8120639543) (lf 3350935) (lf 8120639543) (lf 8120639543))) (node (node (lf 114908697059469) (lf 1728595) (lf 3473785) (lf 114908697059469)) (node (lf 121506840682651) (lf 123709890928797) (lf 15704342563) (lf 121506840682651)) (node (lf 127005875364007) (lf 1990771) (lf 136355146301546) (lf 127005875364007)) (node (lf 103366643761306) (lf 3309861) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 14161436819) (lf 14564368533) (lf 15436218470) (lf 14161436819)) (node (lf 87971601793166) (lf 123709823778976) (lf 16644423800) (lf 87971601793166)) (node (lf 15906349229) (lf 136905641320629) (lf 15906349229) (lf 15906349229)) (node (lf 1728707) (lf 3506497) (lf 1728707) (lf 1728707)))) (node (node (node (lf 11208351879) (lf 14564270279) (lf 3490145) (lf 11208351879)) (node (lf 118208171548823) (lf 66526963769369) (lf 117658213859356) (lf 118208171548823)) (node (lf 123705863938193) (lf 15504007335) (lf 1876163) (lf 123705863938193)) (node (lf 16443187381) (lf 139104664527037) (lf 16443187381) (lf 16443187381))) (node (node (lf 86321394720907) (lf 14832738445) (lf 3441009) (lf 86321394720907)) (node (lf 17044376608787) (lf 6241869907) (lf 128653464518686) (lf 17044376608787)) (node (lf 1876137) (lf 13429788191944845590604) (lf 16241279066) (lf 1876137)) (node (lf 101717107875993) (lf 3547567) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 936836693155233928) (lf 133605092925651) (lf 3383707) (lf 936836693155233928)) (node (lf 6936696433977169445004) (lf 139103053717661) (lf 12483674170) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 134706483716275) (lf 15637749927) (lf 15637749927)) (node (lf 4094074909) (lf 3162419) (lf 4094074909) (lf 4094074909))) (node (node (lf 954862087519248530) (lf 1540279456911474710) (lf 10939990040) (lf 954862087519248530)) (node (lf 18144022470681) (lf 8634112179769926238370) (lf 117659958689846) (lf 18144022470681)) (node (lf 1466419) (lf 2039929) (lf 1466419) (lf 1466419)) (node (lf 1646787) (lf 3227973) (lf 1646787) (lf 1646787))))) (node (node (node (node (lf 1204359) (lf 1745101) (lf 3440975) (lf 1204359)) (node (lf 47830836387863) (lf 118761685926086) (lf 10201284632) (lf 47830836387863)) (node (lf 2214830105) (lf 958565) (lf 133053121708086) (lf 2214830105)) (node (lf 133602945163411) (lf 136905574121688) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 145140366778374) (lf 15638012041) (lf 3342691) (lf 145140366778374)) (node (lf 118209782145171) (lf 136904298930391) (lf 138548935098396) (lf 118209782145171)) (node (lf 417827) (lf 136904835915977) (lf 128656685744206) (lf 417827)) (node (lf 1396146674501730326) (lf 139104060407996) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 43432789794823) (lf 6510223439) (lf 3178869) (lf 43432789794823)) (node (lf 102815008792731) (lf 1810525) (lf 12215148598) (lf 102815008792731)) (node (lf 1324087979878400006) (lf 1925327) (lf 136354475212896) (lf 1324087979878400006)) (node (lf 1116994424494424216) (lf 3359007) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 5570453523) (lf 7852466261) (lf 1425552) (lf 5570453523)) (node (lf 1302559) (lf 53332555800609) (lf 1425498) (lf 1302559)) (node (lf 129205167038635) (lf 134156727763122) (lf 129205167038635) (lf 129205167038635)) (node (lf 139100905971869) (lf 3424567) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1335435) (lf 56630687948871) (lf 3424599) (lf 1335435)) (node (lf 30238650327047) (lf 1777753) (lf 138548666662936) (lf 30238650327047)) (node (lf 88521357631641) (lf 2007269) (lf 12482986042) (lf 88521357631641)) (node (lf 7852171315) (lf 1024091) (lf 7852171315) (lf 7852171315))) (node (node (lf 110511187435657) (lf 1679437) (lf 3539303) (lf 110511187435657)) (node (lf 84626873552489231146975240) (lf 136903762043033) (lf 13087522846) (lf 84626873552489231146975240)) (node (lf 1466531) (lf 1925227) (lf 128657222615126) (lf 1466531)) (node (lf 100617260679318) (lf 3187075) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 96217938927759) (lf 123709085556881) (lf 3375481) (lf 96217938927759)) (node (lf 102815008776331) (lf 53332555816989) (lf 1335386) (lf 102815008776331)) (node (lf 100616656707719) (lf 128658297176238) (lf 16913309820) (lf 100616656707719)) (node (lf 103916399583387) (lf 3178789) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 14161207443) (lf 16443416787) (lf 14362476630) (lf 14161207443)) (node (lf 720663361889681550) (lf 1585320401054597152) (lf 15436464230) (lf 720663361889681550)) (node (lf 8633859947400709554314) (lf 112434676543674628493180980) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 680003) (lf 3350935) (lf 680003) (lf 680003)))) (node (node (node (lf 2617368583) (lf 8486430125394151096454) (lf 3318163) (lf 2617368583)) (node (lf 118207768879251) (lf 66526426882073) (lf 100066027552796) (lf 118207768879251)) (node (lf 123705863954577) (lf 1612345848116068390) (lf 737347) (lf 123705863954577)) (node (lf 12148170901) (lf 876603) (lf 12148170901) (lf 12148170901))) (node (node (lf 11476787339) (lf 14832771277) (lf 3342701) (lf 11476787339)) (node (lf 7969714099905612644488) (lf 123709622395033) (lf 123155906297886) (lf 7969714099905612644488)) (node (lf 1482915) (lf 15772442795) (lf 1876058) (lf 1482915)) (node (lf 66524279136281) (lf 3449251) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 720655664502898824) (lf 50033618231379) (lf 3539321) (lf 720655664502898824)) (node (lf 86322065875085) (lf 139103322218701) (lf 15704809578) (lf 86322065875085)) (node (lf 127005875298439) (lf 7852679251) (lf 138554169589866) (lf 127005875298439)) (node (lf 846779546229620890) (lf 3326245) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 29139004497941) (lf 16443482325) (lf 15704653930) (lf 29139004497941)) (node (lf 87971601760398) (lf 123709555343520) (lf 16912859260) (lf 87971601760398)) (node (lf 15906218125) (lf 139104664576213) (lf 15906218125) (lf 15906218125)) (node (lf 1859779) (lf 3522881) (lf 1859779) (lf 1859779)))) (node (node (node (lf 13355835527) (lf 15638012103) (lf 3514795) (lf 13355835527)) (node (lf 100615582834823) (lf 123709622509781) (lf 10469720092) (lf 100615582834823)) (node (lf 123705863905425) (lf 1044962122311188646) (lf 15704342595) (lf 123705863905425)) (node (lf 16443220149) (lf 139104664395965) (lf 16443220149) (lf 16443220149))) (node (node (lf 95118293082253) (lf 44535523139655) (lf 3457393) (lf 95118293082253)) (node (lf 17044376608779) (lf 6241869899) (lf 136350046027806) (lf 17044376608779)) (node (lf 1482925) (lf 139104127639757) (lf 16643981402) (lf 1482925)) (node (lf 136901614297257) (lf 3383707) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 936836693155217544) (lf 133605092909203) (lf 10201727000) (lf 936836693155217544)) (node (lf 8117288054694580748428) (lf 139103053652125) (lf 1425475) (lf 8117288054694580748428)) (node (lf 12416524425) (lf 134706483585203) (lf 12416524425) (lf 12416524425)) (node (lf 11658900734477227950108) (lf 3277107) (lf 11658900734477227950108) (lf 11658900734477227950108))) (node (node (lf 1237015) (lf 1540279456911376406) (lf 11678187544) (lf 1237015)) (node (lf 2214846493) (lf 8929278099347788546210) (lf 12214550582) (lf 2214846493)) (node (lf 92487031319405306755432466) (lf 1693419988130267224) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1745091) (lf 3293509) (lf 1745091) (lf 1745091))))))
set_option maxRecDepth 65536 in
private def p2575636 : Prog := (q (q (q (q (q (q (q (q (q (w 0x902182c3050679 0x8841054559848e 0x157622e84288ab7 0xfc41e3c45d078d) (w 0xfda2b0c0e90abf 0x2ec0e943f7877a 0x159622984508ac7 0x15a61c0856787e6)) (q (w 0x15ae22884530879 0x106a156c2ad0415 0xbbc2b6c45108a6 0xbba2b8c3830adf) (w 0xc8c1bf4573820a 0x15de1e384188aeb 0x113a2bcc45d0831 0x15d418a857b8aba))) (q (q (w 0x8cc2ad457d8646 0x15fe22e843a8467 0x10ca1dec3bd0799 0x7ec19e83fd089a) (w 0xff60c281ac879b 0xa2a219c18503a1 0xe5c287444d8142 0x6240094397872a)) (q (w 0x11641ee4581825e 0x160e0ce837a87bb 0x16161a9857f0851 0xd9a2c3c1930315) (w 0x132c009458986e2 0x162e02884cb8a2a 0xfd42c6c41f0839 0x102622084088b1f)))) (q (q (q (w 0xbb21dbc3b707cd 0x133c00943e78aee 0x32406584cf8a32 0x146c00945918a1e) (w 0xed420044d189a2 0x82a200c3d703f6 0xbdc16b82d30496 0x92417a424b85e6)) (q (w 0xadc159820b05ae 0xb4c10542498496 0xa8c156424b85ae 0xab622e83e48547) (w 0xfc228dc5670705 0xeec1f44567855a 0x103a2c9c3cb034e 0x16561e4840f88a6))) (q (q (w 0x113c2cbc45d0819 0x166e1db83c88b33 0x131e27d84c70025 0xf2a2cec5970831) (w 0xec41ef43bb8776 0xe8a1d8c3d302fe 0x50a1e5c30d061e 0xf5a26cc54f09b2)) (q (w 0x3d21dac133076a 0x24c07943d780a2 0xe2a2cfc0cd0a9f 0xc3c1b245a186e2) (w 0x7422d2c3090b47 0x6ba2d3c1d30072 0x133a2d4c12b025e 0x3e22d5c0cf019a))))) (q (q (q (q (w 0xa322d6c0cf00a2 0xd922d7c1f303ea 0x117420245b186e2 0x16d61b883868b67) (w 0xe5c28983990a75 0x16de2298406872f 0x16e626284e10025 0x16a62d785a90025)) (q (w 0xd8a03ec19700f9 0x5620cbc309061e 0xc3c1c445af8256 0xee421f45bb8616) (w 0x139414984f48773 0x16fe22783848b7b 0x17060c9819b03a5 0xf3c2e1c4590759))) (q (q (w 0xe0a2e2c1330006 0xeb400145c7853a 0xf940d243ad875e 0x6d424643af877e) (w 0x6d426d43bf8366 0x17260db8382891b 0x10122e3c1b70b8d 0x76c1d2457f8afe)) (q (w 0x159c0d245cb86da 0x165c21d456783d6 0x173e139820a8b9b 0x174614f82a50415) (w 0x71a2e9c2b50415 0xa5c1c141398272 0x175e0c981c48bab 0xe1c1c581610659)))) (q (q (q (w 0x6b40ad85ae8bb3 0x120c23e80128b5f 0xc2e183fa88fb 0xd2417e448383f6) (w 0x67c1bd45c38696 0x4d4009439f873e 0x176e0c281ae826b 0x8ce17a823305e5)) (q (w 0x4ca2eec18503b1 0x88417944018802 0x6cc23f422185ea 0x45c07a45df89b6) (w 0xc2417e45e18092 0x178e20f844285fb 0x11322f2c11708cd 0x4542cf444d8546))) (q (q (w 0xe1c0b0838a8b3f 0x179e1d284f682c3 0xd641d8c3b10265 0x165413e4359831e) (w 0x21c074459581d2 0x17ae0c2836a8bd3 0x17b60d2859b01d9 0xbba28dc51b03d5)) (q (w 0x120a2f7c27f0b3a 0x82a241c25904ae 0x174a2f8c2b70566 0x67c0e842b18562) (w 0x15dc17745d38332 0xa742b783848aef 0x64018456f8646 0xe1200cc05f00b6)))))) (q (q (q (q (q (w 0x44c07b40318372 0x178e2f1841c80b7 0xd921eac3d50265 0xe3c27345f3830a) (w 0x17de1cc84dc8beb 0xddc2fcc38f09ed 0x17f608f84668bf7 0xc522cdc59b0349)) (q (w 0x15dc07445ff8646 0x180612383528aef 0xc522fbc1850bed 0x13da212c42505f6) (w 0x79424a46038bea 0x181616682cf09ee 0x179e16382cd0bce 0xe12303c24705d9))) (q (q (w 0x13bc19183150af6 0xbac2bc83e48af7 0x136c2468105034a 0x15e62c2831487cb) (w 0x15e2126c24d08cd 0xbca2c2c323048e 0x15ac1a946098bfa 0x15ae27783230aea)) (q (w 0x11fa1f5c3f907d5 0x8c14446098c12 0xcd41b14023850e 0x182e2fa84f706ee) (w 0xba22b5c2470ad5 0x1822306c3530bc6 0xa1a304c28f052e 0x17e2307c023042e)))) (q (q (q (w 0x182c1058611867e 0x182e27384ed09c2 0x9ac309c26f0bb1 0x138427686110416) (w 0x173413d46158c16 0x1736123820f06a6 0x16f42e6834709c5 0x1844105825d09ca)) (q (w 0x13b430a84f50646 0x182c12a833b09c2 0x3a2308c4e909de 0x184427346158122) (w 0x8ec11c82f08c23 0x186619f86028c2f 0x186410582b10c25 0x13b4270860b0c22))) (q (q (w 0xc622780308c27 0x7ec211845907f5 0x9ac13682f087f7 0x186427684e10416) (w 0xfea30dc60b0c22 0x9ec11482fb052a 0x138c10782410af2 0x11742088405049a)) (q (w 0xd4c21f843b0882 0x139c272861b048a 0x1864105826304ba 0x13ac26184df0646) (w 0xcbc1aa84e109da 0x184430582550676 0xd14277861309ea 0x76c2ef81ea848b))))) (q (q (q (q (w 0x42420f83f50bee 0xb7c1748495083a 0xe841b383a3058e 0x9141c784f706e2) (w 0x138c12384ed0416 0x183c157847f051e 0xe82126c4e1068e 0x934273426386e2)) (q (w 0xfd61a3860e849b 0x138412684e9054e 0x1564161827a849b 0x106422e8405081a) (w 0x138c107824705d2 0xa3c1a384e709d2 0x98c2ec82c705ae 0x82c2fa84f706e2))) (q (q (w 0x93427284ed09c2 0x1092126c4ef048a 0x120c1d98325082e 0x8ac12c80150006) (w 0x1564121827b04fe 0x11742168405081a 0xba420e8419083e 0xcb200ac247041e)) (q (w 0x93c233415d82ba 0x90e147822b85e2 0xb0e13f808708fd 0xc9613f859d05d1) (w 0xa1c14680a30575 0x7ee1ff81fa865b 0xd8c1b5819906f5 0xba415f85588333)))) (q (q (q (w 0x114c20c840707ff 0x91c214842b08ba 0x15ac218833c880f 0xd8c211836d08b2) (w 0x130c26f82f905f6 0xcf6197835509d6 0x13bc19184070629 0x107620c8572881b)) (q (w 0x1814229841b05d1 0xd741bf81d108a2 0x5f41f2435d86da 0xce41ae83670bce) (w 0x8b41cc84dd02da 0x27404b80130956 0xa34196807f0142 0xaec19e840d041a))) (q (q (w 0x138c3078247051e 0x91426284e9068e 0x13b4270820b045e 0x13bc12684f50646) (w 0x41c0f5422d8bea 0x13740f284950372 0x114422983f30732 0xa3c154837f08fe)) (q (w 0xdb40ed83470c1e 0x8b412583a1074e 0xc8c27684e1048a 0x13dc277824d09ea) (w 0xcf4206422d8bea 0x16f41a384e3041e 0x139c27a822f09de 0x3ec119433d89ca))))))) (q (q (q (q (q (q (w 0x72c246833903d6 0x114c1b585eb07e6 0xdfc2be845105f2 0x76c19184e109da) (w 0xdb41cc84dd0486 0x138c1d083a7041e 0xcf427483470496 0x13dc273822d09ca)) (q (w 0x82c27782450bea 0x93427a84ed09c2 0xa6c14c83cc845b 0x137c21d841d06a6) (w 0x11fa119c32309d6 0xa3c14e8289012e 0x138415083f4812f 0x117420285588487))) (q (q (w 0xba400a84190452 0x9c413184f7059a 0x17641078247051e 0x130c26f834709c6) (w 0xcbc1aa84ed09d6 0x13941b984ef048a 0xac42ec424d89d2 0x13842768243049a)) (q (w 0x139c1168373040e 0x93604881a48487 0xac627385fb0459 0x91413883a10c05) (w 0x1032166c2b1045a 0xe8416984e90b7a 0xbe427a838f09ee 0x138c272820f06c6)))) (q (q (q (w 0x183c27384ef068e 0x8b412284e1068e 0x8b616682b10486 0x10aa121c5ff09dd) (w 0xac612185590b6e 0x17e2166c2d30741 0x92c1d042d785ae 0x156219ec603065f)) (q (w 0xd14116435d841e 0x8b41ad833c845b 0xcf627684e1048a 0x6b40d7815b02b1) (w 0xdce2cc827a82b3 0x5642468609070a 0x984191800700de 0x98c137835f09ea))) (q (q (w 0x17d427b824b065e 0x13b426284e5041e 0x8b412a824509c2 0x5661a384e309de) (w 0x139a1f2c1b90a35 0x56412e820b05ae 0xb5e27684e1045a 0x139c1af832f0bf1)) (q (w 0xf92197c4ed09c2 0x76c0f28495020e 0xe6427b84dd074e 0xaa427a847f071e) (w 0xdb4115828f054e 0x82c16b832f06ca 0x13b4273815904ba 0xcf4116824509c2))))) (q (q (q (q (w 0x1a6034807c82b3 0x98203ec13105f9 0x4c417f422b83ea 0x5be096816e84c3) (w 0x62a10bc1f3042d 0xc3c2c1418b825e 0xbf6187837a85af 0x161a17fc30d0685)) (q (w 0x4c42e1432f825e 0x9de13b839e867b 0x5fa1a1c30706dd 0x4940a3417f824e) (w 0x7be0f7825a828f 0x8420a4c1250291 0x4a417d41ed83da 0x96e18383588423))) (q (q (w 0x4ca001c3b30005 0xf4409942fb879e 0x4ce1e9813286b3 0xf121b7c4530785) (w 0x1164211437b87f2 0xd6622d8358873f 0x100a099c4390265 0x105c00143b3882e)) (q (w 0x7ee20b81fa8007 0xf8a1e1c3ef07b5 0x4ac00943c587de 0x4de09b80128257) (w 0x4a098c1310025 0x4bc009412d825a 0xf3e2548012825f 0x4a1e8c4930025)))) (q (q (q (w 0x119400943d389ae 0x2600481428027 0x50a007c00f0285 0x13240a140118022) (w 0xc040f882108287 0x1f60fb807c83e3 0xcf2108c30904c1 0xc3c13b42618612)) (q (w 0x4c60fb813084ef 0xf3a0a1c51d0285 0x12641e84301895e 0xf3e29083d2867b) (w 0x96a009c46b0025 0xa440fd425b824e 0xdcc2ba4291852a 0x5661a2815886e7))) (q (q (w 0xf46278839509cd 0x24097415982b2 0x1d41b243d3801e 0x5c40b743db8456) (w 0xf821f1c1d903a6 0x30430a40038006 0xd94137836a87c3 0xe940ba82fe84df)) (q (w 0x13c2166c2cd07cb 0x31c0e943ef872a 0xfe6037822a87eb 0xbd2201c5a702dd) (w 0xb6616c824f023a 0x3c00880090b71 0x10360438594880b 0x139a20bc25f0519)))))) (q (q (q (q (q (w 0x56420ec4f30726 0x108e2af81ea883f 0x9061a9857f0481 0xe0a212c0e90955) (w 0x10a622781eb0b96 0xe82215c04b01ed 0x13b420243e587ca 0xb1c30283a6880b)) (q (w 0x10c604e8288885b 0x10e616e82df0415 0xd0a21dc10d08fd 0xd8a21fc3850322) (w 0xdfa220c37704ba 0xde41b2437f887e 0x9fc03181ee887f 0x274212406384f6))) (q (q (w 0x8c41e641ef80fe 0xdfa118c32306a6 0xaf412b82e90ada 0xba212bc38f0726) (w 0xcec20d83a90c0a 0xdcc2e6840f06da 0xe7c223825704f6 0xc8c203831503e2)) (q (w 0x91c1a284ef041e 0x13dc1c9839909ba 0x139c1ca84f1071e 0x102420d83fe84af) (w 0xc5613d8411081e 0x13942de825709e9 0x54114835c84af 0x10642d9834509de)))) (q (q (q (w 0x137c275824705d2 0xe4c2de84e50986 0xb1c273839509e2 0x7e41bf401584ae) (w 0xed421b844b060a 0x15942ba83850322 0xc8c174860d0836 0x7e61f380e88323)) (q (w 0x183419983310561 0x91c26184eb0322 0xdfa12bc4ef0646 0x7ec21e84490aca) (w 0x64416582c90462 0x8a41fd42318646 0xc8c2c2824103e2 0x15a40f54241848e))) (q (q (w 0x79424a848d0202 0xe841d3836d03b6 0x12ac120833b0563 0x11fc10684310146) (w 0xa6414e82870512 0xc8c1238231051e 0x8b41a2821909de 0x139c26184df09d6)) (q (w 0xb2627984f109ee 0x130c275842d0321 0xe6426e83950726 0xb2e123838f09ee) (w 0x27405182b10955 0x83418282408663 0x11fc21a83310516 0xa6c14c829d03f6))))) (q (q (q (q (w 0x8bc19182cb051e 0xd14122820b09de 0x137c27584ed09c2 0x13d400a82c904ba) (w 0xe3c27b839509e2 0xe6426e839309e6 0xb9c0f7424589ce 0x79407142c18582)) (q (w 0x125423380cb007a 0xb0417680fb0216 0x111422183bd0b1a 0xe6426e833b06a6) (w 0x12ac158838f09ee 0x113404e80a30b72 0x137427684e10516 0x97c1c784f70732))) (q (q (w 0xa3c273839309e6 0x762158c29d08fe 0xd6c1af83390076 0x16e419d83a102da) (w 0xac410682150482 0x13bc19182310532 0x9141008219068a 0x13ac164825f048e)) (q (w 0x5427a84c309be 0xe4c279839909ba 0xe54278838f09ee 0xf1c0f7403b89ce) (w 0x12ac11980c10202 0x1254145847f013a 0x8bc16f828f053a 0x974277820b0322)))) (q (q (q (w 0x13b4270822d068a 0x13dc27a84c309d6 0x7be16384f309e2 0x5b4118c0cb03a9) (w 0x97c22685b902db 0xa3c14e828708fe 0xb8427781e50322 0x7bc1008203068a)) (q (w 0x130c27584ed09c2 0x13c416384e709ea 0x64617284f309ee 0x9020f7c4350609) (w 0xa6c14c822f079a 0x97427782570416 0x13b4270822d068a 0xe3c27a84df09d6))) (q (q (w 0xe4c279839509e2 0x5b60f2816c8467 0x5b42dc825f012d 0xd1410a82e104ae) (w 0x83411982010406 0xb9427a82470322 0xe3c27b839909ba 0xe4c279839509e2)) (q (w 0xec163801509ce 0xee1288466802b 0x25e14782b70585 0x6aa01dc03b02b1) (w 0x2240a3416d830a 0x9fc18b83c30116 0x7c42cb855d084e 0x6e41c2857b089e)))))))) (q (q (q (q (q (q (q (w 0x13bc10784ef0646 0xadc272847f068a 0xec17b828f054a 0xd5427a839509e2) (w 0x13a420e815909ce 0x78c2024089802a 0x6462e581ea828f 0x54274803b0839)) (q (w 0xee00a84e905e2 0x83c04b85970061 0xa3c2f284ab0646 0xa9427284f50112) (w 0x56401d82b708fe 0xc600a84e9083a 0xc4277834507a1 0x13a42f280888063))) (q (q (w 0xed4225403b802a 0x6341338343012f 0x6941c0838503d6 0xf1c1db856507e2) (w 0x6e404280e90792 0x20c02285c483e3 0x3a407581dd0102 0x2061fb83bd03d6)) (q (w 0x8fc0fd81ef06a5 0xbe416282430452 0x99c1b3836504aa 0x115c1c0838506da) (w 0x20420a842f088a 0x6e40f884db030a 0xe6c26184df09d6 0xb1c07d821906aa)))) (q (q (q (w 0x125406085fd08fe 0xc8c01d84ab05b6 0x13c41a284ef0112 0xe6426e8159072a) (w 0x54274803109ce 0x5627a8603083a 0xa2a018c1b103d5 0xa84105403b842a)) (q (w 0x8dc2ad40818556 0x66c202408384e2 0x7be04584da8113 0xd0420f832b0809) (w 0x6140b381d083e3 0x7ee2f182ec82cf 0x74a106c08501d1 0xff42ef4233830a))) (q (q (w 0xe6426e81eb0362 0x424175842107ee 0xb1c16f81db092a 0x98c1d184e7050a) (w 0xabc19f822d08fe 0x13b427080810556 0x541b8828f09d2 0x7ba084c41d0c06)) (q (w 0xd9c15c847f030a 0xaf41928255045a 0xa3c1cc831509ba 0xd1412384ef041e) (w 0x180c00a837109d2 0x139c08484e5083a 0x10ea084c4e707de 0xb820e0c4050382))))) (q (q (q (q (w 0xdc413183a303ca 0xd4c0e081fa83df 0x80c0f7833b0682 0x13741a285d90402) (w 0x139c1ca839909e2 0xe2c0b084e909da 0x91c1b883870642 0x180c20e810909d2)) (q (w 0x66c0a341c1802a 0xe940ba8088828f 0xe2c0e082c704c6 0x424301837102c2) (w 0xd8a044c015083a 0xcd41b2410987b6 0x51c1d181f10326 0x5841c5839909ba))) (q (q (w 0xad41b8838709ce 0x22400a841d02b2 0x5627383ef0c06 0xbaa044c06d03a5) (w 0x80c17041478ada 0x70604880ec82b3 0xfba0f8c3510709 0x29c14441fb868e)) (q (w 0x6240ec422d84be 0x9062c081d2847f 0x139c00a81fb09c5 0xbd415a824a802b) (w 0x2142f641fb85ee 0x84037812a8487 0x95e02784da848b 0x9c627c839909fd)))) (q (q (q (w 0x131a150c3950a09 0xe3c27f42ab8186 0x141c0b5823e8563 0x6e4284423f8a0a) (w 0xad601c812c8373 0xaaa158c2b10a15 0x3c26342ab818a 0xae600485030022)) (q (w 0xaf6139826b06c5 0x3d2160c26b0455 0xfe2088c0c70222 0x165c2df42c384d6) (w 0xae628182b88593 0x62165c18903a5 0x6602f8163044e 0x58e0c0837506c9))) (q (q (w 0x4ba113c0c101d5 0x4ba173c06d0036 0x87410b406d80da 0xe02176c28d0512) (w 0x54c0bd42f98aca 0xe8c11d82e0860b 0xd940e68315874a 0xc5e2dd854c839b)) (q (w 0xcae112821f0515 0xcc60498099099d 0x62a199c3710be5 0x8d40ca83390396) (w 0x8d619f83a10746 0x8d40fa80810211 0xdc41b2836300ea 0xaa40e24335857a)))))) (q (q (q (q (q (w 0xc5c0c5810903de 0xcd40a0813d061a 0x1d411a837d057a 0x4261b8836506c6) (w 0xf4c1a081e30745 0xe1c19781930616 0x1d4084838b02c2 0xdc41b2836303ea)) (q (w 0x426123846c80eb 0x5209ec16b0029 0x14c07b41418692 0x3c180418b8132) (w 0x12e400884b90012 0x8d619182f8838b 0xaf61b2826f05ad 0x7420a3c1470705))) (q (q (w 0x44c21542d78336 0xc5e136822a8227 0xe941d1823b05fd 0xcd60b982fe865f) (w 0x14c028804f0025 0x64e0c982d68027 0x134216bc15b02f5 0xce628880cf019a)) (q (w 0x3e219fc26106c9 0x54c0d7434180a6 0x3d401b81d482a7 0xb9c0e94037819e) (w 0xdc41d142e781ea 0xb9e01b82e6868b 0x80e100820305c5 0xb8e165807306cd)))) (q (q (q (w 0x93e12782510415 0xe241c5822502b9 0x13041c784b482bb 0xd4601780b6868f) (w 0xeaa1a9c5a90995 0xbfe10382d305fe 0x17ba106c0fd0419 0x5a4036435b841e)) (q (w 0x131a1b9c1d303aa 0x8421bac0930132 0x7dc130421183ee 0x9160fa824484c3) (w 0xdd2142c2850585 0x441e9409b8136 0x44e04c81128587 0x11320a9c0ab02a5))) (q (q (w 0x65c0cc400b8016 0x5762dd815c832f 0xb8a0ccc1430585 0xbf41b242c38312) (w 0x61415e42e384de 0x3c0088130857b 0xfb217ec3090012 0xc8c1c043098266)) (q (w 0x5b401081ac86eb 0x2b40e34021830a 0xdf60ce8364815b 0xbf21bfc06b03b1) (w 0xf3a1cfc1bb037e 0x152c008800f0012 0x44004812c8747 0xe261b883888753))))) (q (q (q (q (w 0xeae04880850909 0xeac240808709f9 0x69e04881a6810f 0xeae2a283950a65) (w 0xf0e0d9810303d5 0xe1a1e2c3c50895 0x65a185c30f0616 0x65e0fb81f503fe)) (q (w 0x5ba1e6c18506cd 0x4e219bc261066e 0xe642944139827e 0x3d406284ca8733) (w 0xb9e17380f2818b 0x4421e8c3950a51 0x13c07a4111809e 0xbcc16a824e87a7))) (q (q (w 0x127416c85f105ee 0x41407f852b08de 0x121428a852d01f6 0x30c07743db8206) (w 0x9bc11540ef8126 0x23c1d6426f86d6 0xe661cc850c87db 0x3cc07a80930b15)) (q (w 0x3bc0c580c487df 0x14406184ca818b 0x43c0c580c507de 0x31613a80e480a3) (w 0xbcc17a82b3049d 0x7ac11a83f281cb 0x43e1b883a481df 0x12ca11ac08d07d9)))) (q (q (q (w 0x89421c4275810e 0x8962d08389021e 0xe041c282670685 0x6540cd81aa84cf) (w 0x39608f80e4832b 0x14ea159c1b503d5 0x5fa1f6c38d071e 0x5a411840038006)) (q (w 0xf242b281f08463 0x520f8c0e90aee 0x19400143ef82ca 0x166c30a4003824e) (w 0x2441d740658122 0xc240ef412787e2 0xd3400a41df831a 0xebe09e81d88613))) (q (q (w 0x6e61df81b90901 0x9e4043808b08f5 0x50c00783a887f3 0x4400780d08287) (w 0xe4c1ca85528753 0xff61ca854487f7 0x149a1ffc40303a1 0x6aa201c523072a)) (q (w 0xe5428f412b8256 0x19c12d44058a2e 0x14ec1c8853c880f 0xfc071439187f6) (w 0x79c07040e383d2 0x4bc095407b80f6 0x4ae085846081c3 0xfb42a083950aad))))))) (q (q (q (q (q (q (w 0x7a615084fe83cf 0x126a150c20f0631 0x145c20043198216 0x89a1f6c535099a) (w 0x14fa113c2cf07ce 0x14e21f3c555072a 0x13021fdc551072a 0x11c2200c4bd071a)) (q (w 0x342207c461044e 0x133a068c1d30b4e 0x14dc008800f0012 0x460cc85b0801f) (w 0x4c220ec01b0bb5 0xaea20fc0a70156 0x876144828d043a 0xfe20aec37102b9))) (q (q (w 0xb4c16641a18342 0x404113428d86ee 0x2a4052812c844f 0x11c41678460814b) (w 0xb360b981428577 0xbca167c1f506c5 0x122a062c2d5018a 0xcb2169c52f052e)) (q (w 0x7f40fa81f303fe 0xd9c139821c83fb 0x97c1168187014e 0x5b40bc85d283ff) (w 0x98419f82bd05c6 0x176a0bcc197030a 0xd4a0cbc1850b5e 0x13c02d40a38146)))) (q (q (q (w 0x48e027812280b7 0xea40a582d702d9 0x7640f081e3006a 0xd60c281690866) (w 0x79410ec0c705cd 0x334063833c845b 0xaf61a4839084e7 0xd9a04bc09704cd)) (q (w 0x28c23e425d84ba 0x4d409b80ac8147 0x9e40fe80a301c2 0x2b613085ea8147) (w 0x38608581050921 0x12ea09ac1050961 0x4141804137820a 0x132a0fec0e10192))) (q (q (w 0x1cc1b540a38146 0x43422f407180e2 0x33c085827285ab 0x38406581fc84e7) (w 0x9761bb825c83fb 0x61e0c3825f06d5 0x7ce0fa81f3050d 0x844098841f082d)) (q (w 0x6860d082748423 0x46c05a85a10405 0x27604e805a8407 0xd9213ac10708c1) (w 0xb8e1c581610bae 0x1182173c0cf0bc1 0xe5425e430181fe 0x149219ec4b5065b))))) (q (q (q (q (w 0x4142a24135826a 0xe2e08284b486a7 0x127a1a9c3530979 0x11e21d4c4b501fe) (w 0x2142b043f98206 0xb5423943c38786 0x105e1c5853285ab 0xfe220fc30b0bb1)) (q (w 0x47c17b43f981fe 0x854005411f84a2 0x127c08585328017 0x128407f84b6884b) (w 0x7241cb40e181c2 0x10ae2c980e8884f 0x562216c141084d 0x2ac01d41598402))) (q (q (w 0x10be085849e8077 0x80c1b281a905c5 0x88c195807d03f6 0xc2c2d0824b064e) (w 0x92a0d4c371070e 0xe542a541fb854a 0xba412383188407 0x41c248422385d6)) (q (w 0x129a152c3f908f6 0x8c412042e981fe 0x55c05585da8483 0x32409681d082af) (w 0x32611882410b02 0x6141cf81510355 0x8c60b4812c82a3 0x90600a834903cd)))) (q (q (q (w 0xc6628983950a1d 0xf240ee8565012d 0x3fc0da820d0786 0x10b40a08318812f) (w 0xc661a58014841b 0xbda101c2030a6d 0x11c2128c251022e 0x94417bc477072a)) (q (w 0x90410181fb0496 0x122c08f847684a3 0x15440608323012e 0x13542a484a5097a) (w 0xfe61f38355072a 0x3b412d82f90791 0xfca076c0850486 0x1dc0f580af06de))) (q (q (w 0xf0417d802703ba 0x2fc0768047075a 0x121c0428097017a 0x3fc0da84cd0a6a) (w 0x11c2013c53f0646 0x12d429c8027023e 0xd5412883f9093e 0x100c202839b085a)) (q (w 0x80c125821903f6 0x9e0f482410632 0xe54252810b0a89 0x7ac0ee82fa80ef) (w 0x108402283f7046a 0x91c30381f9044e 0x152425284bd0182 0x6d41fe839509aa)))))) (q (q (q (q (q (w 0x11620280e107ce 0x11da04bc10b0949 0x542b7848b013a 0x15542a881b5048e) (w 0x11602283fd072a 0x77414d829907d9 0xfdc2b281eb070a 0x6d430384210836)) (q (w 0x14fc29c85330646 0x1092022c045093e 0xb84117804500ee 0x100c120807d0882) (w 0x7a416380270632 0x15bc24540278282 0x15bc24340458aa2 0x91c02283950a72))) (q (q (w 0x1161df83e70756 0x2c03bc0c90029 0xb6c16f8403008a 0x8340f283cb0872) (w 0x7a418c8241004e 0x41425f40458282 0x414256409d8a8e 0xcb41c540af8a02)) (q (w 0x874076c3ab020a 0x11410681e501f6 0x504120802705b6 0x122c1ca8486804f) (w 0x6a615381a8808b 0x48e079812301f1 0x5740bd8043081d 0xcf421083f70062)))) (q (q (q (w 0x38423981090446 0x640af83888063 0x48c090803100be 0xa3c15782850332) (w 0x72c1048237047a 0xb8420f81db03c6 0x58c1b18315039a 0xd2c03e833f0882)) (q (w 0x5641b8820d058e 0x5412080270352 0x4617e80108033 0x37200cc1410031) (w 0x2cc05a812f0196 0xb8c0c4832b0016 0xcbc03e81770b62 0x2041c38327044a))) (q (q (w 0xc61b881e50796 0x1d4040c2610029 0xf2c21c82df0062 0xb7416d81ef03ca) (w 0x834013801905be 0xec15a40198482 0x92c0fd82330866 0x61c2f9830f04ee)) (q (w 0xe5c00c82410102 0x8cc01c8432804f 0x54c13b80a30063 0xc6403e834f0be6) (w 0xe5c013818504f2 0xc6c17640398032 0x97c04a81870422 0xe4003800d03fe))))) (q (q (q (q (w 0x9e0a08019004e 0xbf201cc1e302cd 0xc40f081e302a2 0x97c19981570262) (w 0x6b201dc371079a 0xe41cf85a1050a 0x6141e6803b00fa 0x9c10683710666)) (q (w 0x138200cc2410032 0x14641ca85210692 0x118a00cc019004f 0x29c09640398602) (w 0xb3a01dc1af02a6 0x684256407583ee 0x36c02c4087810e 0x2561f8842880b3))) (q (q (w 0x5fa051c1b303d5 0xbba053c343078a 0x165c13e40b3848e 0x36e12a83cc816b) (w 0x36a06ec18306fd 0xbd206dc27d06da 0xbca084c117049e 0xf0a08bc2db023a)) (q (w 0xe5429041218206 0x134014805c8247 0x44c17384ca82a3 0x121429584b30b3e) (w 0xe64083810b01fe 0xe6408884e482a7 0x12ca088c153093a 0x52088c11107b6)))) (q (q (q (w 0x41424284b300a2 0x1274088852b021a 0x2da028c46f02a6 0x17c02e80d70036) (w 0x1e406f401b8052 0x1e61e8852e80bf 0x47a039c0730455 0x37e072824b056e)) (q (w 0x1e6272834900f1 0xb0c0c0831706cd 0x1ce136807281cb 0xd5c031838f0685) (w 0x112c205827b04ca 0xe541c9823e80c7 0x47e12a840c8223 0x17aa0a9c56103d5))) (q (q (w 0x5b40aa824500fa 0x2220acc16902d6 0x4641a8406b80d6 0xb6c08d82f48113) (w 0x57615e80148237 0x1620afc1e507e9 0x6140ae405981aa 0x58e0aa801481ab)) (q (w 0x59e0ad85c10285 0x10720b5c08b04fd 0x5c4035401d803a 0xa5c28d406b81ba) (w 0x5ee17e85a282ef 0x6142ee817102ce 0x17aa0b8c19b02b6 0x60e096813103ea))))))))) (q (q (q (q (q (q (q (q (w 0x1bc03583370bd5 0x8ca0c3c00d01ba 0x6140d681af02e2 0x98418e819682e3) (w 0x61c0d7817100e2 0x520c3c185000e 0xd400a419782d2 0x71c19b837c8343)) (q (w 0xa4c17541a98272 0x6ae06a81aa835f 0x6aa026c04d08ed 0xe920a7c14f037e) (w 0x4c40ab81e701ca 0x6742f982c300fa 0x6b2072c3910062 0xffc072815782b2))) (q (q (w 0x39609f83910866 0x6542f9816300f9 0x3961c880e5033e 0x58e29782d304f9) (w 0x33c065803503cd 0x98403840358722 0x7418240718722 0x73c01a8071079e)) (q (w 0x7600a854b0722 0x165c1e6825502c5 0x7ac28d83f106da 0x1554245810305a6) (w 0x6fc0de84bd0076 0xe8c05281b102ce 0x1fc0b2816902b2 0x5400e81710bba)))) (q (q (q (w 0x14842a5839103b6 0x47c056401d81ca 0x14bc16984bd0206 0xec2aa848b014a) (w 0x52c0df81bd0bb6 0x14840b281570746 0x2ec219803101ca 0x541c8801d0466)) (q (w 0x374035816e803b 0x17ac03e813102aa 0x65c018c391048a 0xe44010816d035a) (w 0x79c29b81a0806b 0xd42ee85ab0b22 0x840b681ad0062 0x741ca81c90722))) (q (q (w 0x12d41d481528043 0x16ac2c881db0063 0x54a01ac0bb0392 0x36c1c1403b8362) (w 0xfcc14b85970aca 0x6fc0f584bf07e2 0xec23d81c50966 0x76c0d881e3054a)) (q (w 0x3f421185e88077 0x10042538531091e 0x741c683910076 0xee0ed80210362) (w 0x2a401d81e503cd 0x2ec01a80ab013e 0xe4421985dd0326 0x840d8801d072a))))) (q (q (q (q (w 0x6fc0bc403580fe 0xfbc002816f09b2 0x6ec0d4403b8722 0x741c6803b0276) (w 0xe4400280350042 0x9840b7403b813e 0xe44002813f087e 0x1c6130826e80d7)) (q (w 0xe44003800502de 0x8409c80350156 0xc34166409f813e 0x1ac04f814f068a) (w 0xd41c881cf0076 0xec03883e28077 0xe4400280070156 0x5a40c38182800b))) (q (q (w 0xe440028035002a 0xd60bd8142800b 0x3a01dc0b507e1 0x3e219819303c6) (w 0x55401a807d087d 0x142ed815b02ca 0x540f380210722 0x56c00e8395001e)) (q (w 0xe4400280210bb6 0x25a002c39703ce 0xd4a007c42f072a 0x3c0af838b072a) (w 0x11da00ec39705ca 0x40c010c48b01be 0x152c1cb815f097a 0x41c01040358a42)))) (q (q (q (w 0x152c2908035094a 0x11c2010c01d0756 0x41c022803581be 0x1ae29b8519093e) (w 0x11c4127815107fd 0xddc2c88173008a 0xe940e981d10206 0x57c16d83a7096a)) (q (w 0x146429b806b03ca 0x741d58021072a 0xe5c0e480fb0722 0xdc41b1401d83ce) (w 0x1ae103828c8043 0x183a005c2010015 0x46400d409783e6 0x2e102800a8037))) (q (q (w 0x27e13e84070705 0xd0201dc03b03d5 0xcdc2d840a58132 0xe4413c80708153) (w 0x1140bb83e68157 0x2ac037836706da 0x6e40ed801d01f2 0x7640f181690152)) (q (w 0x79c0e980050722 0x22c08884fe80df 0xe441b3825504fa 0x2ae1f38297000a) (w 0x4b409881f506d1 0xfc41b685970156 0xf9c14b81eb0a36 0x76c00e8391008a)))))) (q (q (q (q (q (w 0x140dc81d902d2 0x2a4037805303a6 0x79c0e981e30722 0x29a037c1d902d2) (w 0x6940c7826900c2 0x22c0db85c90162 0x104c1f5837b052e 0xf3a030c597089e)) (q (w 0x334038408b872a 0x9e41c8806f00e3 0x22c2d5406f802a 0x16c17b40a7819a) (w 0x264045405b80de 0x5a402d80930662 0x1c40ec405b80de 0x5413c805b0722))) (q (q (w 0xa4c0a3405b872e 0x1c6091851880df 0x24e0f181e105f9 0x1cc11d833503ad) (w 0x24c039c3a5068a 0xe442d8837102c2 0x2ae1cb827903ce 0xd12056c28f07ce)) (q (w 0x24c10583a50476 0x2c61b88329064e 0xe5c1b8827900e5 0xea039c39103ce) (w 0x76c04981c3010e 0x2c41c481b100e6 0x2ac2d2807d04d6 0x95405683e70b62)))) (q (q (q (w 0x74002839103ea 0xe5c02d827903ce 0xec2c483e68077 0x6ba01dc1e70722) (w 0x83c0a440738b1e 0x15c41fb8190810f 0x24e05982470842 0xa02055c31303d9)) (q (w 0xa055c0ab00ce 0x9340ee8033002e 0x7ac0e08615034e 0xe1fb83bd07d6) (w 0x99c0bf80010155 0xbec1d9844b07ba 0x7ac0c683d5076a 0xedc1f881a7049a))) (q (q (w 0x6d404883c9078e 0x5c14a809e802f 0xc032841308ae 0x2440da80c107c2) (w 0xfc40ef81ea802f 0x158c0328615078e 0x2ae252803383ca 0x741c88355002e)) (q (w 0xe5c0e481e70736 0xec00281e9036a 0x152426a805b067a 0x2aa00bc3950a3e) (w 0x7240f3839b003a 0xcf401d81b5072e 0x135400281e900b6 0xb12055c3950a92))))) (q (q (q (q (w 0x5fc168822904b2 0xf5404f83df0522 0xfc40f581dd0266 0xf1c209841508ae) (w 0x3041f0800300ca 0x152428f80170156 0xe441aa839509aa 0x6d41cb81c9003a)) (q (w 0x16c19e80910076 0xa0200bc00503d2 0x5fc0008067010e 0x4cc1ac83df07b2) (w 0xc4032842b03ba 0x34c29a84cd0122 0x6d428b80030826 0x121c01a83aa8063))) (q (q (w 0x96c04f85d50526 0x104c28c85370122 0x6d428b800308ae 0xe1c883550392) (w 0x159c02381dd0b89 0x2440da80030bda 0x2fc29a8517099a 0xe441aa8031017a)) (q (w 0xe5c0e481e7003a 0xcf401d800503d2 0x127a001c01700b6 0xe6c00e80030066) (w 0x6d41cb81c903ce 0x7a402d833d0076 0x5c29a84cd000a 0xc18484028007)))) (q (q (q (w 0x5e18c807c8007 0x113c1c1836d06ca 0x97c06840318722 0xc4403e836b072e) (w 0xec41ec81a30292 0xc03c835506b2 0x3a4046808f0722 0x77401883c7055a)) (q (w 0x34c00e81eb03b6 0xcfc00a403181ce 0x15941c1836d00ea 0xc61c8803107e6) (w 0xc42a483950a69 0xc6002842703d2 0xec41ec80010291 0x7ac18181dd06b2))) (q (q (w 0xedc1f88381034a 0x10ac1e483c70aca 0x1fc144400181d2 0xdb403e83110002) (w 0x741aa836706d6 0x7a41c8800300f2 0xa3c1cb81c9000a 0x76c06840018062)) (q (w 0x3bc1cb80e701a6 0xd941b683fb003a 0x412f839100fa 0xe4400180790632) (w 0x13541ca84cc8003 0x6d40f440018002 0xbda019c0050063 0xcec30083ab0212))))))) (q (q (q (q (q (q (w 0x100c00c81db074e 0xfdc1dc834d03d6 0xe0422b8455002a 0x7401ac3910646) (w 0xe442d281e704ba 0xcf400180790066 0xdb40fa831907f6 0x400b836506d6)) (q (w 0x127a000c0330722 0x57c01dc4a5072a 0xe42023c1e7072e 0x79c1cb81e500ee) (w 0xe54026405b8a42 0x11dc11c801a809b 0x13401282150416 0xa7402280a10056))) (q (q (w 0x14841238571051e 0xd34201814d072a 0xcd416c84768037 0xde4004801b0756) (w 0x74c1d383a506da 0x97400e801502ca 0xe4400180790b4a 0x79c1cb81e50066)) (q (w 0x401d839500b6 0x79c1cb81e503a2 0x7c2004c0010076 0xeac0228085053a) (w 0x2421c82db0016 0x741ca852100b6 0xc03c85a503ce 0x140f480330722)))) (q (q (q (w 0x401d8047067a 0xedc0ef81a48013 0x21409080e90792 0x6e08c80568017) (w 0x35c02082a3016d 0x46401481d30036 0x1464075804308e2 0xdd41fd401b8142)) (q (w 0x9841b2834b06da 0xf24012c5650722 0x14d400580450036 0xe6c0f481c9099a) (w 0xec0f381e50012 0xe5c0008047067a 0xc03c83910b4a 0x54019801d000a))) (q (q (w 0x794004851900ee 0x79c00083970076 0x5c2d840018722 0xe440f3800107ce) (w 0xe1cb85630003 0xcc0f5802507e5 0x7640b480a907ce 0x78c00a80010176)) (q (w 0x79c1cb800303b6 0xe5a000c391003a 0x24a001c005030a 0x100c0f481b7053a) (w 0x98a002c04507ce 0x24a004c10f02ea 0xc7c1fd400b836a 0xe140a283210646))))) (q (q (q (q (w 0xfcc15685650346 0xf9c07d81eb012a 0xa0c15482f50372 0x8e40ed828f054e) (w 0xf941d083a50c2e 0x79c0f4800102fa 0x6dc04a81e68037 0x574000818503d2)) (q (w 0xd7c00d401d872e 0x5741cb8001030a 0xd2c01a84748037 0x6c1b1836d08ce) (w 0x21419e8109002e 0x3ec00e82ad034a 0x6dc14f828f02fa 0x6140f482a9008a))) (q (q (w 0xf9c1cb815d0002 0x1c40f381fb054e 0x79413a851a802f 0xe841d3836d03b6) (w 0x5c17a824f0472 0x79c03881fb0ba2 0x1140db829f051e 0x40c281e90552)) (q (w 0xa9c1f3839702ba 0x5741848018802f 0x9603f8566803b 0xf9c0ed8289036a) (w 0xe8413183a706be 0x3ec0c281e902fa 0xe5c000801d05e6 0x80c00b81e702ba)))) (q (q (q (w 0x86c035820a8067 0x6a01ac2f1050e 0xcc11c803506c2 0x1c400b801d05e2) (w 0x80c0ae800103ce 0x79c1af83e4802f 0x159a00dc15d0002 0x76c0f2800f036a)) (q (w 0x6140f4817d03ce 0xce1cb815d0002 0x3a400a80bb06e5 0x171c0228431067a) (w 0xfa415683bb089e 0x8c0c281e900e2 0x84c03e836306da 0x87c2da83e70066))) (q (q (w 0x79c144807f050e 0xeac0ae83970002 0x6140184035802e 0xc61cb815d0002) (w 0x40400a80c90075 0xd407d8037067a 0xf9c0198031034a 0x7a40be821f0b6a)) (q (w 0x4bc00b83ab030a 0x1fc0c480710046 0x79c00d82870512 0x8e0ae83970002) (w 0x82c220831b00f9 0x1c400d82870046 0x6e101815d03ce 0xf9c144807f0065)))))) (q (q (q (q (q (w 0x79c1d0826306be 0x5c1d5815d0002 0xac16b80b88047 0xd3410b8005003e) (w 0x1fc1458319002a 0xe740b083e70066 0x3c03481990046 0x79c0e581e503c6)) (q (w 0x57400081850302 0x5c1d58203072e 0x1600d82070402 0xd7c18c8309012d) (w 0x6c1008005074a 0x160ae800103ce 0x3c082821d0679 0x794038839701f6))) (q (q (w 0x3e0f38397001e 0x112002c01d0009 0x43c15781db0146 0x7a40f3800b07ce) (w 0x641cb8001030a 0x2cc21083f702ba 0xeac2018005051e 0x5c1d5800f002e)) (q (w 0x4ac23940058612 0x3e1a4833c8017 0xb6c08b82210b9d 0x3e00780148033) (w 0x6e25c80ff0945 0x57200ec37102c1 0x66c008401f86aa 0x43c2d0801d0616)))) (q (q (q (w 0x11e408584888023 0x43408384a0803b 0x24008401d803a 0x12c04c80f08013) (w 0xe001815c8023 0x126406f838f05d1 0xe4152801b01c2 0x52011c3a90922)) (q (w 0xfc17f402b809e 0xb641278019018a 0x9fa00cc2db05ea 0x5aa018c20f0526) (w 0xd241f34033852e 0x42c08390806b 0x8a003c00d000e 0x37c1a3400d81fe))) (q (q (w 0xe4152801b095e 0x117a006c00d01c2 0x57200dc4630206 0xb2c0ae40238b02) (w 0x86010815c806f 0x12004c00902b9 0x8c40ea40398692 0x37c2344037806e)) (q (w 0x1060838496807f 0x1204086850105b6 0x42c01f85008087 0x10c01fc4fb0a06) (w 0xaac1e984da808f 0x26406c8088809b 0x13ec21c804d0022 0x12c02c404f8a06))))) (q (q (q (q (w 0x13c041804d0022 0x140c27d8439005e 0x125c16d8469015e 0x4607d8043008e) (w 0x13ec28180df015d 0xaac02f84c6805f 0x10e02a80490096 0x26c07b404780ae)) (q (w 0x1740218047007a 0x1ec15c403d84ae 0xa401682ab01c6 0x4407d802f007a) (w 0x4401f84968023 0x4402084808023 0x13ec11682708053 0x12b2014c02901f6))) (q (q (w 0x4424080290206 0xe9a008c2b108d2 0xa60f2811b0472 0x1ba016c1070089) (w 0x141d58079036a 0xe601c8014805f 0xaca01ec1410405 0xf4124403f80e6)) (q (w 0x10e01e80de8083 0xbd200cc03d0031 0x10c020802904a6 0x134a014c2db0442) (w 0xf609281290542 0x2020c27303f9 0x10e00a80d50692 0x150a023c0530029)))) (q (q (q (w 0x4c00a4049826e 0x6608e80188027 0x52025c40906b9 0xf5c00a404d8316) (w 0x14e2d68014809f 0x5202ac0a50029 0xdc00a4035806a 0xde01c8050802b)) (q (w 0x2e00580c30a9d 0x83c01982970591 0x15e08a804c80a3 0xb5202cc12703d5) (w 0xac07d80130016 0xb0418b80088017 0x4f410640098042 0x86011820c8027))) (q (q (w 0x832011c0cf0419 0x334106402b818e 0x1760ea820c80b7 0x83202fc1e50419) (w 0xfbc106406783b2 0x1ae0e5820c80d3 0xce2037c5ab0419 0x14c1064071885a)) (q (w 0x1ce1d7820c80a7 0x832030c42d00c1 0x1c1064075814e 0x1de116820c800f) (w 0x832020c0410419 0xa41064015802a 0x10e021820c8053 0x1e4149809106b5)))))))) (q (q (q (q (q (w 0x100c00283fb048e 0xc240f4833d07ce 0xeac00980ed0026 0x16403c407b8026) (w 0x7a419e8005036a 0x5f40ed80350282 0x17c070803580ce 0xeaa02cc07b00ba)) (q (w 0x16412040678282 0x6d4032807880b3 0x7a419e800502fa 0x2ec0a083e70002) (w 0x12a02cc05900cb 0xc41928411057e 0x91c107800f0122 0x12420b81350526))) (q (q (w 0x1640088037013a 0x22007c0670612 0x1f4002c005000e 0x10c120800f0282) (w 0x260308032800f 0x840ed802500a5 0x3e0be8055002a 0x1574031803d0769)) (q (w 0x10640ee83070b2e 0x83c0d7803f005e 0x44c15d829307f6 0xac01180750076) (w 0x83c0048045001e 0x100c1fd83e7036a 0xe403c800103d2 0xe6c0a08309003e)))) (q (q (q (w 0x79c0a083ab000e 0x10403840098282 0x2c00e80f5009a 0x2412080fb00ee) (w 0x79a003c043000e 0x50403e8005800a 0xdd2003c0070013 0xcbc156836d089e)) (q (w 0x5f403581b5049a 0x41fd81e900f2 0x1c00b833d07ce 0x4c0f380690026) (w 0x2c01a805c8017 0x6400d400b80ca 0x79c07d802900be 0x5040058007001a))) (q (q (w 0x50404080048017 0x14402240058016 0x7a40da8323001e 0xf9c00083fb0806) (w 0x504002803900f2 0x22c037400b8612 0x8c0038115009a 0x112006c00500b6)) (q (w 0x6d4191805100ae 0xfec201807503d2 0xe403c800707ce 0x2c01181410612) (w 0x1cc0004007800a 0x3cc07a804700da 0x1c07d8005009e 0x40a0800c8003))))) (w 0x2c016803a8017 0x1c000802b0282 0x5040018009000a 0x270632))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2575636 : (runProg 5 (evenMask 217) (s2575636,get4 s2575636 0) p2575636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h24 h32 h56 h59 h61 h95 h109 h119 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575636 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u98 Z1735 98),Z3641,(R u1 Z9 1)⟩,⟨Z513,(R (R Z2196 u47 47) u59 59),Z3923,Z513⟩,⟨Z781,(R u34 (R u18 Z2551 18) 34),Z4041,Z781⟩,⟨Z1268,(R (R Z3093 u59 59) u64 64),Z1268,Z1268⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1836 98),Z3764,(R u65 Z128 65)⟩,⟨Z547,Z2252,Z3952,Z547⟩,⟨(R Z826 u96 96),Z2647,Z4094,(R Z826 u96 96)⟩,⟨Z1341,(R (R Z3224 u125 125) u128 128),Z1341,Z1341⟩⟩,⟨⟨Z288,(R (R Z1979 u47 47) u55 55),Z3830,Z288⟩,⟨Z622,(R u61 Z2286 61),Z3980,Z622⟩,⟨(R u82 Z914 82),Z2788,(R Z4132 u109 109),(R u82 Z914 82)⟩,⟨Z1436,Z3351,Z1436,Z1436⟩⟩,⟨⟨(R u1 Z414 1),(R Z2112 u109 109),(R Z3896 u8 8),(R u1 Z414 1)⟩,⟨Z720,(R Z2377 u109 109),(R Z4021 u23 23),Z720⟩,⟨(R u82 Z1011 82),Z2958,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1533,Z3560,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u98 Z1740 98),Z3684,(R u65 Z26 65)⟩,⟨Z521,(R (R Z2219 u111 111) u123 123),Z3931,Z521⟩,⟨Z790,(R u98 (R u82 Z2577 82) 98),Z4048,Z790⟩,⟨Z1280,(R (R Z3119 u123 123) u128 128),Z1280,Z1280⟩⟩,⟨⟨Z172,Z1854,Z3784,Z172⟩,⟨Z555,Z2256,Z3962,Z555⟩,⟨(R u18 (R u1 Z840 1) 18),Z2682,(R Z4114 u109 109),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1370,(R Z3228 u125 125),Z1370,Z1370⟩⟩,⟨⟨Z328,Z2039,Z3848,Z328⟩,⟨Z650,Z2330,Z3992,Z650⟩,⟨(R (R Z940 u20 20) u23 23),(R u127 (R u119 Z2847 119) 127),Z4143,(R (R Z940 u20 20) u23 23)⟩,⟨Z1447,Z3463,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z2137 34),(R Z3901 u8 8),(R u65 Z440 65)⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z2456 u47 47) u64 64),(R Z4025 u23 23),(R (R Z747 u31 31) u47 47)⟩,⟨Z1063,(R Z2963 u125 125),Z1063,Z1063⟩,⟨Z1546,Z3578,Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1769,Z3721,(R u65 Z31 65)⟩,⟨Z531,Z2226,Z3940,Z531⟩,⟨Z807,Z2594,Z4056,Z807⟩,⟨(R u18 Z1303 18),(R u63 (R u61 Z3135 61) 63),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u34 Z1922 34),Z3810,(R Z191 u66 66)⟩,⟨Z588,Z2261,Z3969,Z588⟩,⟨(R u82 (R u65 Z866 65) 82),(R u61 Z2705 61),Z4123,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1394,Z3324,Z1394,Z1394⟩⟩,⟨⟨Z340,Z2055,Z3860,Z340⟩,⟨(R Z666 u109 109),Z2338,Z4000,(R Z666 u109 109)⟩,⟨Z952,(R u56 (R u24 Z2878 24) 56),Z4153,Z952⟩,⟨(R (R Z1495 u95 95) u125 125),Z3489,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2154 98),(R (R Z3908 u8 8) u109 109),(R u65 Z449 65)⟩,⟨(R Z772 u111 111),(R (R Z2482 u111 111) u128 128),(R Z4029 u23 23),(R Z772 u111 111)⟩,⟨(R u82 Z1107 82),Z2992,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3614,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1799,Z3758,(R u65 Z115 65)⟩,⟨Z543,Z2235,Z3948,Z543⟩,⟨Z814,(R (R Z2620 u55 55) u59 59),(R Z4084 u109 109),Z814⟩,⟨(R u82 Z1323 82),(R u63 (R u61 Z3140 61) 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1943 98),Z3823,(R u65 Z237 65)⟩,⟨Z615,Z2269,Z3974,Z615⟩,⟨(R u82 Z906 82),(R Z2751 u125 125),(R Z4127 u109 109),(R u82 Z906 82)⟩,⟨(R u32 Z1413 32),Z3335,(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨Z401,Z2077,Z3866,Z401⟩,⟨Z704,Z2370,Z4016,Z704⟩,⟨Z966,(R u61 Z2919 61),Z966,Z966⟩,⟨(R (R Z1499 u95 95) u125 125),Z3500,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z486,Z2170,Z3918,Z486⟩,⟨(R (R Z776 u95 95) u111 111),Z2488,Z4034,(R (R Z776 u95 95) u111 111)⟩,⟨(R u119 Z1168 119),Z2998,(R u119 Z1168 119),(R u119 Z1168 119)⟩,⟨(R u34 Z1723 34),Z3620,(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1736 98),Z3649,(R (R u1 Z18 1) u2 2)⟩,⟨Z517,Z2198,Z3927,Z517⟩,⟨(R u32 Z783 32),(R u34 (R u18 Z2557 18) 34),Z4043,(R u32 Z783 32)⟩,⟨Z1273,(R (R Z3094 u59 59) u64 64),Z1273,Z1273⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1837 98),Z3765,(R u65 Z129 65)⟩,⟨Z548,Z2253,Z3954,Z548⟩,⟨(R Z829 u96 96),(R u56 Z2652 56),(R Z4104 u109 109),(R Z829 u96 96)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z3225 u125 125) u128 128),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z300,(R (R Z1983 u47 47) u55 55),Z3831,Z300⟩,⟨Z645,(R u61 Z2293 61),(R Z3981 u23 23),Z645⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2802 u120 120),Z4135,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1440,Z3434,Z1440,Z1440⟩⟩,⟨⟨(R u1 Z421 1),Z2117,(R Z3897 u8 8),(R u1 Z421 1)⟩,⟨Z721,(R Z2380 u109 109),(R Z4022 u23 23),Z721⟩,⟨(R u82 Z1012 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1535,Z3561,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 (R Z1745 u66 66) 98),Z3706,(R u65 Z27 65)⟩,⟨Z522,(R (R Z2221 u111 111) u123 123),Z3935,Z522⟩,⟨(R u32 Z793 32),(R u98 (R u82 Z2583 82) 98),Z4049,(R u32 Z793 32)⟩,⟨Z1282,(R (R Z3120 u123 123) u128 128),Z1282,Z1282⟩⟩,⟨⟨Z175,Z1867,Z3787,Z175⟩,⟨Z558,Z2257,(R Z3963 u23 23),Z558⟩,⟨(R u82 (R u65 Z859 65) 82),Z2693,Z4115,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z3229 u128 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z331,Z2042,Z3849,Z331⟩,⟨Z652,Z2331,Z3996,Z652⟩,⟨Z948,(R u127 (R u119 Z2850 119) 127),Z4144,Z948⟩,⟨Z1478,Z3465,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2145 98),(R Z3905 u8 8),(R u65 Z443 65)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2458 u47 47) u64 64),(R Z4026 u23 23),(R (R Z748 u31 31) u47 47)⟩,⟨Z1064,(R (R Z2964 u123 123) u125 125),Z1064,Z1064⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3579,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1780,Z3724,(R (R u65 Z34 65) u66 66)⟩,⟨Z539,Z2229,Z3942,Z539⟩,⟨Z808,Z2604,Z4060,Z808⟩,⟨(R u82 Z1316 82),(R u63 (R u61 Z3136 61) 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1932 98),Z3813,(R u1 Z205 1)⟩,⟨Z594,Z2262,Z3970,Z594⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u61 Z2708 61),(R Z4124 u109 109),(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩,⟨(R u32 Z1400 32),Z3325,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨Z343,(R Z2060 u120 120),Z3861,Z343⟩,⟨Z671,Z2367,Z4005,Z671⟩,⟨Z960,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4159,Z960⟩,⟨(R (R Z1496 u95 95) u125 125),Z3493,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2157 98),(R Z3909 u8 8),(R u65 Z450 65)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2484 u111 111) u128 128),(R Z4031 u23 23),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2994,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3616,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1826 98),Z3760,(R u65 Z125 65)⟩,⟨Z544,Z2240,Z3949,Z544⟩,⟨Z816,(R u119 Z2632 119),Z4086,Z816⟩,⟨(R u82 Z1325 82),Z3177,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1948 98),Z3826,(R u65 Z238 65)⟩,⟨Z618,Z2275,Z3975,Z618⟩,⟨(R u82 Z907 82),Z2753,(R Z4128 u109 109),(R u82 Z907 82)⟩,⟨Z1424,Z3337,Z1424,Z1424⟩⟩,⟨⟨(R Z403 u88 88),Z2089,Z3868,(R Z403 u88 88)⟩,⟨Z706,Z2371,(R Z4017 u23 23),Z706⟩,⟨(R u82 Z998 82),Z2946,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1500,Z3506,Z1500,Z1500⟩⟩,⟨⟨Z497,(R (R Z2191 u47 47) u59 59),Z3919,Z497⟩,⟨Z777,Z2513,Z4037,Z777⟩,⟨(R (R Z1176 u88 88) u95 95),Z3017,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3632,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1737 98),Z3680,(R u65 Z24 65)⟩,⟨Z518,Z2200,Z3929,Z518⟩,⟨(R u32 Z787 32),(R u34 (R u18 Z2560 18) 34),Z4045,(R u32 Z787 32)⟩,⟨Z1274,(R (R Z3096 u59 59) u64 64),Z1274,Z1274⟩⟩,⟨⟨Z139,(R u98 Z1839 98),Z3773,Z139⟩,⟨Z550,Z2254,Z3956,Z550⟩,⟨(R u18 (R u1 Z833 1) 18),(R u56 Z2653 56),Z4105,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3226 u125 125) u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z315,Z2011,Z3832,Z315⟩,⟨Z646,(R Z2298 u47 47),(R Z3982 u23 23),Z646⟩,⟨Z917,(R u127 (R u119 Z2843 119) 127),Z4136,Z917⟩,⟨(R Z1441 u96 96),Z3439,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z2125 34),(R Z3899 u8 8),(R u1 Z423 1)⟩,⟨Z723,Z2435,(R Z4023 u23 23),Z723⟩,⟨Z1051,(R (R Z2960 u123 123) u125 125),Z1051,Z1051⟩,⟨Z1536,Z3572,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1746,Z3716,(R u65 Z28 65)⟩,⟨Z524,(R (R Z2222 u111 111) u123 123),Z3938,Z524⟩,⟨(R u32 Z796 32),(R u98 (R u82 Z2586 82) 98),Z4054,(R u32 Z796 32)⟩,⟨(R u18 Z1293 18),(R u63 (R u61 Z3126 61) 63),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨Z184,Z1888,Z3791,Z184⟩,⟨Z565,Z2258,Z3964,Z565⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2696 u120 120),Z4117,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3317,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z332,Z2046,Z3854,Z332⟩,⟨Z656,Z2332,(R Z3997 u109 109),Z656⟩,⟨Z949,(R u127 (R u119 Z2852 119) 127),Z4150,Z949⟩,⟨Z1479,Z3467,Z1479,Z1479⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2148 98),(R Z3906 u8 8),(R u65 Z446 65)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z2459 u47 47) u64 64),(R Z4027 u23 23),(R (R Z749 u31 31) u47 47)⟩,⟨Z1069,Z2965,Z1069,Z1069⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3602,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1781,Z3741,(R u1 Z99 1)⟩,⟨Z541,Z2231,(R Z3943 u23 23),Z541⟩,⟨Z810,(R (R Z2615 u55 55) u59 59),Z4082,Z810⟩,⟨(R u82 Z1319 82),(R u63 (R u61 Z3138 61) 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1936 98),Z3816,(R u65 Z231 65)⟩,⟨Z597,Z2266,(R Z3971 u109 109),Z597⟩,⟨(R u82 Z901 82),(R u119 Z2727 119),(R Z4125 u109 109),(R u82 Z901 82)⟩,⟨(R u32 Z1401 32),Z3328,(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨Z383,Z2064,Z3862,Z383⟩,⟨Z701,Z2368,Z4007,Z701⟩,⟨Z961,Z2912,Z4160,Z961⟩,⟨(R (R Z1497 u95 95) u125 125),Z3495,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2158 98),(R Z3912 u8 8),(R u65 Z452 65)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2485 u111 111) u128 128),(R Z4032 u23 23),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2995,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3618,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1827 98),Z3762,(R u65 Z126 65)⟩,⟨Z545,Z2242,Z3950,Z545⟩,⟨Z818,(R u119 Z2633 119),Z4090,Z818⟩,⟨(R u82 Z1329 82),Z3221,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z275,(R u98 Z1949 98),Z3828,Z275⟩,⟨Z619,(R u61 Z2282 61),Z3976,Z619⟩,⟨(R u82 Z909 82),(R Z2778 u22 22),(R Z4130 u109 109),(R u82 Z909 82)⟩,⟨Z1428,Z3339,Z1428,Z1428⟩⟩,⟨⟨(R Z404 u88 88),Z2093,Z3881,(R Z404 u88 88)⟩,⟨Z718,Z2374,(R Z4018 u23 23),Z718⟩,⟨(R u82 Z1000 82),Z2947,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u32 Z1512 32),Z3553,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z2193 u47 47) u59 59),Z3921,(R Z510 u66 66)⟩,⟨Z778,Z2537,Z4039,Z778⟩,⟨Z1235,Z3071,Z1235,Z1235⟩,⟨(R u98 Z1730 98),Z3635,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1739 98),Z3683,(R u65 Z25 65)⟩,⟨Z519,(R (R Z2217 u111 111) u123 123),(R Z3930 u109 109),Z519⟩,⟨(R u32 Z789 32),(R u34 (R u18 Z2561 18) 34),Z4047,(R u32 Z789 32)⟩,⟨Z1277,(R (R Z3118 u123 123) u128 128),Z1277,Z1277⟩⟩,⟨⟨(R (R (R Z164 u2 2) u8 8) u20 20),(R u98 Z1841 98),Z3774,(R (R (R Z164 u2 2) u8 8) u20 20)⟩,⟨Z554,Z2255,Z3960,Z554⟩,⟨(R u18 (R u1 Z838 1) 18),Z2681,Z4109,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3227 u125 125) u128 128),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z318,(R u56 Z2019 56),Z3842,Z318⟩,⟨Z647,Z2329,Z3984,Z647⟩,⟨(R (R Z938 u20 20) u23 23),(R u127 (R u119 Z2846 119) 127),Z4139,(R (R Z938 u20 20) u23 23)⟩,⟨(R Z1446 u96 96),Z3460,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z2131 34),(R (R Z3900 u8 8) u23 23),(R u1 Z426 1)⟩,⟨Z724,Z2448,(R (R Z4024 u23 23) u109 109),Z724⟩,⟨Z1058,(R (R Z2961 u123 123) u125 125),Z1058,Z1058⟩,⟨Z1545,Z3575,Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1763,Z3719,(R u65 Z29 65)⟩,⟨Z529,Z2223,Z3939,Z529⟩,⟨Z804,(R u98 (R u82 Z2587 82) 98),(R Z4055 u109 109),Z804⟩,⟨(R u18 Z1297 18),(R u63 (R u61 Z3127 61) 63),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z185,Z1905,Z3792,Z185⟩,⟨Z586,Z2259,Z3968,Z586⟩,⟨(R u82 (R u65 Z864 65) 82),Z2700,Z4119,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3318,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z334,Z2052,Z3858,Z334⟩,⟨Z658,Z2333,(R Z3998 u109 109),Z658⟩,⟨Z951,(R (R u119 Z2855 119) u120 120),Z4152,Z951⟩,⟨Z1481,Z3488,Z1481,Z1481⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2151 98),(R Z3907 u8 8),(R u65 Z447 65)⟩,⟨(R Z771 u95 95),(R (R Z2460 u47 47) u64 64),(R Z4028 u23 23),(R Z771 u95 95)⟩,⟨Z1072,Z2990,Z1072,Z1072⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3613,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1795,Z3756,(R u1 Z100 1)⟩,⟨Z542,Z2233,Z3944,Z542⟩,⟨Z812,(R (R Z2619 u55 55) u59 59),(R Z4083 u109 109),Z812⟩,⟨(R u82 Z1322 82),(R u63 (R u61 Z3139 61) 63),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1942 98),Z3817,(R u65 Z232 65)⟩,⟨Z613,Z2267,Z3972,Z613⟩,⟨(R u82 Z903 82),(R u119 Z2739 119),(R Z4126 u109 109),(R u82 Z903 82)⟩,⟨Z1404,Z3333,Z1404,Z1404⟩⟩,⟨⟨(R Z400 u88 88),Z2065,Z3864,(R Z400 u88 88)⟩,⟨Z702,Z2369,Z4008,Z702⟩,⟨Z963,(R u61 Z2918 61),Z4161,Z963⟩,⟨(R Z1498 u125 125),Z3496,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨Z471,(R u98 Z2160 98),(R Z3913 u8 8),Z471⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2486 u111 111) u128 128),(R Z4033 u23 23),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1121 82),Z2997,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3619,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1828 98),Z3763,(R u65 Z127 65)⟩,⟨Z546,Z2250,(R Z3951 u109 109),Z546⟩,⟨Z821,(R Z2644 u123 123),Z4093,Z821⟩,⟨(R u82 Z1332 82),Z3222,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z287,Z1959,Z3829,Z287⟩,⟨Z620,(R u61 Z2284 61),Z3979,Z620⟩,⟨(R u82 Z910 82),Z2787,(R Z4131 u109 109),(R u82 Z910 82)⟩,⟨Z1429,Z3341,Z1429,Z1429⟩⟩,⟨⟨(R Z405 u88 88),Z2106,(R Z3895 u8 8),(R Z405 u88 88)⟩,⟨Z719,Z2375,(R Z4020 u23 23),Z719⟩,⟨(R u82 Z1010 82),Z2948,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z1525 u22 22),Z3559,(R Z1525 u22 22),(R Z1525 u22 22)⟩⟩,⟨⟨Z512,(R (R Z2195 u47 47) u59 59),(R Z3922 u23 23),Z512⟩,⟨(R u32 Z780 32),Z2539,(R Z4040 u109 109),(R u32 Z780 32)⟩,⟨Z1260,(R (R Z3092 u59 59) u64 64),Z1260,Z1260⟩,⟨(R u98 Z1732 98),Z3639,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2575636 ok2575636)
