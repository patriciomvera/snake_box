import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2261232 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126458199326806) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12685025453) (lf 52232775721043) (lf 3162419)) (node (lf 113811198713999) (lf 16443187381) (lf 6510338135) (lf 3441009)) (node (lf 48932092846103) (lf 1540272) (lf 9150666052579048063144) (lf 10201415704)) (node (lf 1876149) (lf 14027432077) (lf 66528306077785) (lf 11677876270))) (node (node (node (lf 2617434119) (lf 1876074) (lf 2617434119) (lf 2617434119)) (lf 97318524477583) (lf 118761685827734) (lf 3178821)) (node (lf 114908697059465) (lf 101167352037526) (lf 15101296848) (lf 3506553)) (node (lf 10537361547) (lf 1876169) (lf 68727060930637) (lf 15369207836)) (node (lf 127005338427527) (lf 13893157006) (lf 14020102025498824900700) (lf 12214829110))) (node (node (node (lf 900812294115631238) (lf 16643981418) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879702697) (lf 136903762043093) (lf 3359063)) (node (lf 12013756563) (lf 12416622745) (lf 1892455) (lf 3539327)) (node (lf 8117414155484147122316) (lf 127007486173319) (lf 62129856946281) (lf 13825064995)) (node (lf 12416524455) (lf 132506252353743) (lf 8657969249) (lf 14362001475))) (node (node (lf 112709673787531) (lf 63225878470707) (lf 1810587) (lf 3359079)) (node (lf 10268893319) (lf 68723570860085) (lf 62129454243881) (lf 9664610320)) (node (lf 352291) (lf 14027399305) (lf 64329148424243) (lf 16643981347)) (node (lf 96218878664843) (lf 12470386349580669698066) (lf 3522841) (lf 16644595832)))) (node (node (node (node (lf 1597575) (lf 136353804124246) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 48934106488855) (lf 3424567)) (node (lf 11745222791) (lf 34638441930803) (lf 53332555800657) (lf 3539313)) (node (lf 101715094462613) (lf 581699) (lf 59930565173323) (lf 10201563160)) (node (lf 56628003282983) (lf 44535523139655) (lf 13872528070710125068344) (lf 12214362166))) (node (node (node (lf 10134610055) (lf 1876082) (lf 10134610055) (lf 10134610055)) (lf 96768768688270) (lf 53332287348809) (lf 3293509)) (node (lf 936828446616682632) (lf 66524279136309) (lf 106993846205060452603936802) (lf 3375485)) (node (lf 1269907) (lf 1026937276964864194) (lf 130307430383788) (lf 10469916700)) (node (lf 8486322021408760414342) (lf 53331750412361) (lf 1056879) (lf 14362001466))) (node (node (node (lf 5033287691) (lf 16107143280) (lf 5033287691) (lf 5033287691)) (lf 16174686383) (lf 136903762043081) (lf 3244381)) (node (lf 99516339626131) (lf 16711622809) (lf 13208364209916567371814) (lf 95667175669776)) (node (lf 10335993998) (lf 8486466154191170060422) (lf 62129722695729) (lf 15033172003)) (node (lf 15637815465) (lf 123709085556881) (lf 3326211) (lf 1876035))) (node (node (lf 918828892453707914) (lf 98968060313746) (lf 68725987057741) (lf 3211625)) (node (lf 118209782161559) (lf 68723570745373) (lf 66528037642281) (lf 10200834072)) (node (lf 1400995) (lf 58829174317131) (lf 1666395090623021106) (lf 100067235512366)) (node (lf 1417261) (lf 7852433491) (lf 3309861) (lf 123159127523406)))) (node (node (node (node (lf 1335443) (lf 126458870415456) (lf 1335443) (lf 1335443)) (lf 25841409253391) (lf 12617996333166656897094) (lf 3359035)) (node (lf 7600842263877932630150) (lf 11437260579666835849238) (lf 106390194929471084095537232) (lf 3506547)) (node (lf 828746454143238280) (lf 1630403) (lf 13355938164705535279146) (lf 100066027552796)) (node (lf 56628003266567) (lf 100949364644900102929465358) (lf 136905574121688) (lf 123157516910646))) (node (node (node (lf 13355901063) (lf 1876092) (lf 13355901063) (lf 13355901063)) (lf 62125695688749) (lf 66526963769429) (lf 3244363)) (node (lf 1204243) (lf 66524279119897) (lf 827491) (lf 3473789)) (node (lf 103914386186389) (lf 47834057990151) (lf 7584210991) (lf 11678277678)) (node (lf 2751782921) (lf 62128917192781) (lf 909375) (lf 15435874362))) (node (node (lf 9597722763) (lf 16174686377) (lf 123709622493337) (lf 3440993)) (node (lf 1237015) (lf 33539064422427) (lf 127558852821190) (lf 13087408144)) (node (lf 10335993998) (lf 7047159881) (lf 111225898279995991730552880) (lf 15435874339)) (node (lf 1400875) (lf 132505178546321) (lf 3482023) (lf 15436636262))) (node (node (lf 43433863553039) (lf 4094107701) (lf 12839366271999003951132) (lf 3391851)) (node (lf 12282159239) (lf 103915929829532) (lf 136905372803303) (lf 10201022488)) (node (lf 1384611) (lf 1679437) (lf 66528306159669) (lf 113261375242286)) (node (lf 4094042157) (lf 7852499029) (lf 3162411) (lf 13825294414)))) (node (node (node (node (lf 1006706695) (lf 136354475212896) (lf 1006706695) (lf 1006706695)) (lf 91277957943850287122137102) (lf 119311441649815) (lf 3522875)) (node (lf 82209907429036952849055752) (lf 100617327796375) (lf 123709890961617) (lf 3408249)) (node (lf 972878684850651272) (lf 1679555) (lf 62129722712141) (lf 113260167282716)) (node (lf 127005338443943) (lf 13960339654) (lf 1121530463204868280) (lf 12214681654))) (node (node (node (lf 22541666230281) (lf 136354877866086) (lf 22541666230281) (lf 22541666230281)) (lf 62125695639569) (lf 53332287234073) (lf 3490127)) (node (lf 10134659219) (lf 12416639145) (lf 1876195) (lf 3408255)) (node (lf 846763051944411276) (lf 127007486189767) (lf 7449927759) (lf 1335354)) (node (lf 7046897705) (lf 123709085573325) (lf 8658067569) (lf 16643981370))) (node (node (lf 11476787339) (lf 32439284441139) (lf 136904298930329) (lf 3539297)) (node (lf 47832446984211) (lf 11584834534455803985946) (lf 127008761233574) (lf 15369109520)) (node (lf 53328528744465) (lf 15638012103) (lf 132506990543024) (lf 16107044899)) (node (lf 58827831894059) (lf 8855378520966094717072) (lf 3375377) (lf 16107724912))) (node (node (lf 9731956871) (lf 12148170901) (lf 14832803997) (lf 3342701)) (node (lf 7896026202252887867526) (lf 12685090993) (lf 136904835915945) (lf 117657945423896)) (node (lf 1482921) (lf 6241787981) (lf 112434676557187076642734132) (lf 15369355310)) (node (lf 11879686315) (lf 16443482325) (lf 3440943) (lf 13825441870))))) (node (node (node (node (node (lf 1138823) (lf 14362165334) (lf 1138823) (lf 1138823)) (lf 11879686285) (lf 48934106587207) (lf 3391797)) (node (lf 11745222795) (lf 12685058197) (lf 6510338127) (lf 3457393)) (node (lf 84628054144109948558278664) (lf 1507504) (lf 8855486620552901755048) (lf 131951596797976)) (node (lf 1026919682631073954) (lf 15906611405) (lf 66528306077753) (lf 136351119769646))) (node (node (node (lf 9597689991) (lf 16107044965) (lf 9597689991) (lf 9597689991)) (lf 96218744414351) (lf 14430027926) (lf 3195205)) (node (lf 114910844559503) (lf 100617260679318) (lf 15101264080) (lf 3539321)) (node (lf 1286299) (lf 1745101) (lf 68727060930605) (lf 126454307012636)) (node (lf 127005875298439) (lf 1712209) (lf 14020102025498824900668) (lf 548922))) (node (node (node (lf 900812294652502150) (lf 1015914) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524493969) (lf 123709622509769) (lf 3424599)) (node (lf 29139004497941) (lf 16711622837) (lf 57731273482311) (lf 83572547584016)) (node (lf 990895282651824268) (lf 127008023044231) (lf 62129856946257) (lf 13825761358)) (node (lf 15637749927) (lf 123709085573265) (lf 3162371) (lf 14362894422))) (node (node (lf 95118293049483) (lf 63225878437907) (lf 1802394) (lf 3408231)) (node (lf 12282175639) (lf 68723570860077) (lf 66527500755017) (lf 136349106503696)) (node (lf 417827) (lf 15638143177) (lf 1666395641519816786) (lf 16644333688)) (node (lf 95669055742114) (lf 12470512450370236071954) (lf 3244321) (lf 1015875)))) (node (node (node (node (lf 1204363) (lf 14362312790) (lf 1204363) (lf 1204363)) (lf 15906218125) (lf 52232641470535) (lf 3473719)) (node (lf 13892706439) (lf 31339772698647) (lf 53332555800609) (lf 3359091)) (node (lf 101715094462601) (lf 614467) (lf 58830516477995) (lf 10469269532)) (node (lf 56628540153895) (lf 44535523106831) (lf 13872528070709319761976) (lf 13087719478))) (node (node (node (lf 11208351879) (lf 16643981413) (lf 11208351879) (lf 11208351879)) (lf 96768768655502) (lf 66526963769431) (lf 3342661)) (node (lf 936845489248256140) (lf 31339772715033) (lf 106994141352965631956762658) (lf 3391869)) (node (lf 1269899) (lf 1630279) (lf 7584211051) (lf 136349911810076)) (node (lf 1384489) (lf 62128917192783) (lf 1056863) (lf 15033172026))) (node (node (node (lf 2885902347) (lf 16643981426) (lf 2885902347) (lf 2885902347)) (lf 11879686289) (lf 119311441666201) (lf 3318163)) (node (lf 99516339658901) (lf 9150418326558640242840) (lf 13208364209916567142438) (lf 100065222246416)) (node (lf 1261718) (lf 1646665) (lf 111225898279995991999184976) (lf 15033720928)) (node (lf 12416524425) (lf 132505178579089) (lf 3350935) (lf 1597541))) (node (node (lf 1171471) (lf 1482805) (lf 68725987057693) (lf 3309929)) (node (lf 12282159251) (lf 11658617006051033448476) (lf 108807456308923179341512744) (lf 10939990040)) (node (lf 1466531) (lf 58829174300683) (lf 2007157) (lf 11677417518)) (node (lf 3288703019) (lf 5704933397) (lf 3326245) (lf 13825253454)))) (node (node (node (node (lf 1597587) (lf 15033253984) (lf 1597587) (lf 1597587)) (lf 91276186993368266130636814) (lf 12617996333166656897046) (lf 3391803)) (node (lf 1187857) (lf 11437260579116744491030) (lf 106390194929471084095537184) (lf 3342709)) (node (lf 972861642219094152) (lf 1859779) (lf 13355938164155175485482) (lf 10469457948)) (node (lf 56628540137479) (lf 100949364644900102929432590) (lf 136905574121656) (lf 12214640694))) (node (node (node (lf 13356032135) (lf 15435907174) (lf 13356032135) (lf 13356032135)) (lf 26941189333009) (lf 53332287332377) (lf 3359055)) (node (lf 5570224147) (lf 66524279021593) (lf 860261) (lf 3506557)) (node (lf 103914386186381) (lf 56630687883271) (lf 7449960551) (lf 12214255651)) (node (lf 7046766631) (lf 62128917192777) (lf 778303) (lf 868410))) (node (node (lf 10403029131) (lf 16174686353) (lf 136903762026649) (lf 3473761)) (node (lf 30238247673875) (lf 32439015923739) (lf 127558852821158) (lf 113259361976336)) (node (lf 18143888220177) (lf 99135754527527676485877768) (lf 132506789224625) (lf 15436374118)) (node (lf 32438747504683) (lf 132506252353681) (lf 3514795) (lf 868419))) (node (node (lf 43433863536651) (lf 93091568025198314593337364) (lf 15101305045) (lf 3457387)) (node (lf 14429642887) (lf 4228341815) (lf 132506789404873) (lf 10201096216)) (node (lf 1417379) (lf 5436448843) (lf 68727329415221) (lf 117659421818926)) (node (lf 7315267629) (lf 14832836821) (lf 3244331) (lf 131955220676686)))) (node (node (node (node (lf 1543626759) (lf 15033401440) (lf 1543626759) (lf 1543626759)) (lf 91277957943849737030778894) (lf 14497276102) (lf 3244349)) (node (lf 97316511015053) (lf 828762948696850582) (lf 123709823844560) (lf 3424633)) (node (lf 1269787) (lf 1745091) (lf 62129722712109) (lf 117658213859356)) (node (lf 127005875314855) (lf 114363102445710) (lf 70926889558125) (lf 131953610063926))) (node (node (node (lf 40133852274697) (lf 15436054630) (lf 40133852274697) (lf 40133852274697)) (lf 11879702701) (lf 66526963769369) (lf 3162451)) (node (lf 10403094675) (lf 12416639129) (lf 1908965) (lf 3441023)) (node (lf 990878240020267148) (lf 127008023060679) (lf 7449927727) (lf 1597475)) (node (lf 7046766601) (lf 132505178595533) (lf 8658067553) (lf 1015866))) (node (node (lf 11476885643) (lf 63225878454323) (lf 9150593986187843240136) (lf 3162467)) (node (lf 10256777027746147745798) (lf 11584834533905444192282) (lf 1908841) (lf 126453501706256)) (node (lf 1297089471455658000) (lf 13490512009) (lf 132506722107568) (lf 16107462768)) (node (lf 58827831861259) (lf 63227757764691) (lf 3522833) (lf 933955))) (node (node (lf 96216999387271) (lf 16443154611) (lf 14832738461) (lf 3285391)) (node (lf 1253401) (lf 12617973936) (lf 136905372803273) (lf 123155503644696)) (node (lf 1876137) (lf 7315628109) (lf 136905641074869) (lf 126455514972206)) (node (lf 12684992683) (lf 14832803989) (lf 3457327) (lf 123159664394326))))) (node (node (node (node (node (lf 1204359) (lf 131955757547606) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 52232775721031) (lf 3359031)) (node (lf 13892706443) (lf 16443220149) (lf 6376054863) (lf 3482023)) (node (lf 84628054252200188107210772) (lf 12617973936) (lf 9150634525732254580904) (lf 10201481240)) (node (lf 1368103) (lf 14832738445) (lf 13872528070710125199448) (lf 11677958190))) (node (node (node (lf 11208302727) (lf 16108003440) (lf 11208302727) (lf 11208302727)) (lf 792729753094504590) (lf 1777753) (lf 3227973)) (node (lf 114910844559497) (lf 1515577) (lf 1859683) (lf 3187075)) (node (lf 10537361555) (lf 1876173) (lf 110016824881924623227781164) (lf 10469851164)) (node (lf 6715398561535624495238) (lf 53331750412365) (lf 14020102025498824769596) (lf 1597498))) (node (node (node (lf 1138699) (lf 16107061360) (lf 1138699) (lf 1138699)) (lf 132503030849705) (lf 136904298930391) (lf 3490135)) (node (lf 46731190542357) (lf 12416524441) (lf 57731273482279) (lf 85771570872336)) (node (lf 10403111055) (lf 7896134315035445444742) (lf 62129856913489) (lf 14362001443)) (node (lf 12416589993) (lf 132505178595473) (lf 3187075) (lf 15033172035))) (node (node (lf 95118293082253) (lf 92484965266054652776169490) (lf 1810525) (lf 3424615)) (node (lf 14429659287) (lf 68723570860061) (lf 66527500754985) (lf 9664692240)) (node (lf 811043) (lf 14564270217) (lf 1666395641519816754) (lf 1015843)) (node (lf 94569476931722) (lf 1744981) (lf 3178789) (lf 1597564)))) (node (node (node (node (lf 1335435) (lf 15033213024) (lf 1335435) (lf 1335435)) (lf 1433647) (lf 52232641470487) (lf 3506487)) (node (lf 113811198697607) (lf 11437260579666835947558) (lf 53332555735073) (lf 3391859)) (node (lf 119307280507017) (lf 680003) (lf 13355938164705535475786) (lf 10940022812)) (node (lf 30239724199943) (lf 52232104534087) (lf 136905641238745) (lf 113261912113206))) (node (node (node (lf 13355835527) (lf 16644874360) (lf 13355835527) (lf 13355835527)) (lf 96218677297294) (lf 53332287348761) (lf 3211591)) (node (lf 936845489248256136) (lf 66524279136297) (lf 125359560868002) (lf 3416479)) (node (lf 1286173) (lf 47834058006599) (lf 7584211047) (lf 10469998620)) (node (lf 3288670247) (lf 53331750412305) (lf 1056831) (lf 827450))) (node (node (node (lf 5033385995) (lf 1015922) (lf 5033385995) (lf 5033385995)) (lf 16174686381) (lf 136903762043033) (lf 3375457)) (node (lf 954862087250813074) (lf 34638710399019) (lf 13208364209366475784230) (lf 9664151568)) (node (lf 1261710) (lf 7047028807) (lf 111225898279995991999184944) (lf 1876003)) (node (lf 15637881001) (lf 132506252353737) (lf 3416479) (lf 1876163))) (node (node (lf 25839664226315) (lf 3825639475) (lf 68725718556701) (lf 3342697)) (node (lf 14429642899) (lf 12685058205) (lf 108807751456828358694338600) (lf 95667712540696)) (node (lf 1859747) (lf 12175202411205714526218) (lf 68727597867123) (lf 11677491246)) (node (lf 4094009387) (lf 6241853525) (lf 3260711) (lf 15369617486)))) (node (node (node (node (lf 873787397950750854) (lf 131956428636256) (lf 873787397950750854) (lf 873787397950750854)) (lf 91277957943850287122169894) (lf 12617996333166656798742) (lf 3440955)) (node (lf 82209907429036952849072140) (lf 101717107957911) (lf 106390194929471084095471648) (lf 3252619)) (node (lf 972878684850667668) (lf 11953940565911115726914) (lf 1941613) (lf 10469531676)) (node (lf 88858040197222780681601030) (lf 100949364644899552838074382) (lf 136905573990584) (lf 15369420854))) (node (node (node (lf 7305658333200028598407) (lf 131956831289446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688745) (lf 66526426865689) (lf 3440975)) (node (lf 5570256915) (lf 12416639157) (lf 893029) (lf 3359103)) (node (lf 121508719730837) (lf 98531217821732469624815622) (lf 7449960527) (lf 12215148598)) (node (lf 3825606697) (lf 53331750363153) (lf 1720445433782452286) (lf 16107044922))) (node (node (lf 11476770955) (lf 8855234388183685070992) (lf 136904298930377) (lf 3490145)) (node (lf 30238247673863) (lf 11584834534455804051498) (lf 1044962122311188646) (lf 117657408552976)) (node (lf 53328528777241) (lf 14027399367) (lf 132506990739664) (lf 868387)) (node (lf 58827831877675) (lf 8855446076609906966728) (lf 3547567) (lf 1597546))) (node (node (lf 9731956875) (lf 12416622771) (lf 15101305037) (lf 3178861)) (node (lf 14429905047) (lf 4228341807) (lf 132506789404841) (lf 13087473688)) (node (lf 1482915) (lf 6241755211) (lf 68727597867093) (lf 123156980039726)) (node (lf 7315365933) (lf 16443449557) (lf 3359023) (lf 13825359950)))) (node (node (node (node (lf 2617368583) (lf 15436914790) (lf 2617368583) (lf 2617368583)) (lf 97318524510375) (lf 118761685827734) (lf 3350935)) (node (lf 114908697059469) (lf 101167352135846) (lf 123709823844560) (lf 3449251)) (node (lf 32437539397643) (lf 1679561) (lf 68726792478797) (lf 123155772080156)) (node (lf 100617059360903) (lf 13960339598) (lf 68727329366109) (lf 12214747190))) (node (node (node (lf 84122371432583) (lf 16107044970) (lf 84122371432583) (lf 84122371432583)) (lf 97318524526737) (lf 66526426767385) (lf 3277139)) (node (lf 10403111059) (lf 16711622839) (lf 1941733) (lf 3473791)) (node (lf 990895282651873428) (lf 127008023109831) (lf 7449731119) (lf 1335363)) (node (lf 89464347826477860678582280) (lf 123709085573321) (lf 8658034801) (lf 13825065027))) (node (node (lf 15944059559947) (lf 63225475784723) (lf 8265118743802991411352) (lf 3309923)) (node (lf 10268893331) (lf 1548349) (lf 66528037642343) (lf 9664544784)) (node (lf 1335331) (lf 14564335817) (lf 1085497268139327664) (lf 933923)) (node (lf 90067113590792198824411146) (lf 63227623530515) (lf 3162391) (lf 1597554))) (node (node (lf 11745239183) (lf 12685090997) (lf 123709890928797) (lf 3375473)) (node (lf 31338296188951) (lf 12617973936) (lf 136905372803241) (lf 15369175064)) (node (lf 1482925) (lf 14832771277) (lf 134705476960436) (lf 11677810734)) (node (lf 11611234445) (lf 16443416725) (lf 3506479) (lf 14362124374))))) (node (node (node (node (node (lf 1335431) (lf 14362230870) (lf 1335431) (lf 1335431)) (lf 12684992653) (lf 52232775720983) (lf 3408183)) (node (lf 113811198697611) (lf 1499191) (lf 1843297) (lf 3506545)) (node (lf 84628054252200188107210760) (lf 1597507) (lf 9150666052578913616040) (lf 136349643374616)) (node (lf 30239724216359) (lf 1695823) (lf 13872528070710125199416) (lf 12214288438))) (node (node (node (lf 13355786375) (lf 933989) (lf 13355786375) (lf 13355786375)) (lf 96768768688294) (lf 53332287348821) (lf 3260741)) (node (lf 792713258540826760) (lf 31339772813337) (lf 63229100089443) (lf 3219847)) (node (lf 10537361547) (lf 1876181) (lf 132507057627309) (lf 131951865233436)) (node (lf 8486285992611741450374) (lf 62127843434573) (lf 14020102025498287898684) (lf 13825065018))) (node (node (node (lf 5033271307) (lf 136355548954736) (lf 5033271307) (lf 5033271307)) (lf 11879702673) (lf 123709622509721) (lf 3539287)) (node (lf 86321931657363) (lf 16711622825) (lf 13208364209916567371846) (lf 10939924496)) (node (lf 10335993998) (lf 8486430125394151096454) (lf 62129722695761) (lf 14362632278)) (node (lf 11879653513) (lf 132506252353741) (lf 3293443) (lf 15033983072))) (node (node (lf 918828891648401546) (lf 100617462112403) (lf 68725987057749) (lf 3457383)) (node (lf 118207768879239) (lf 68723570810909) (lf 66528037642313) (lf 85772107743256)) (node (lf 1368227) (lf 15638012041) (lf 1666395641519685682) (lf 1335420)) (node (lf 95668988559498) (lf 6241820755) (lf 3227941) (lf 117661569302606)))) (node (node (node (node (lf 1597579) (lf 15369764960) (lf 1597579) (lf 1597579)) (lf 34637770743847) (lf 47834326425623) (lf 3522871)) (node (lf 13892968591) (lf 11437260579666835947542) (lf 53332287299617) (lf 3424627)) (node (lf 119309428007063) (lf 811075) (lf 13355938164705535475754) (lf 95667980976156)) (node (lf 56628540203047) (lf 100949364644900102929465414) (lf 136904835801273) (lf 117659958689846))) (node (node (node (lf 11208417415) (lf 1015909) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 66526426882073) (lf 3424585)) (node (lf 936845489248239752) (lf 66524279136281) (lf 1876069) (lf 3441021)) (node (lf 33537050976269) (lf 56630687948871) (lf 7584211023) (lf 11677319203)) (node (lf 3825541159) (lf 62127843434513) (lf 909407) (lf 1876026))) (node (node (node (lf 5033517067) (lf 16644014200) (lf 5033517067) (lf 5033517067)) (lf 11879653521) (lf 136904298930389) (lf 3408225)) (node (lf 954862087519248530) (lf 33539064487963) (lf 128108608413863) (lf 9664225296)) (node (lf 1228942) (lf 7047094345) (lf 111225898279995991998988336) (lf 1876131)) (node (lf 15637749897) (lf 123709085524113) (lf 3449251) (lf 15435874371))) (node (node (lf 43431850270727) (lf 4094074931) (lf 68725718491165) (lf 3359083)) (node (lf 118209782145171) (lf 12684992669) (lf 108807751488355205353373736) (lf 100065759117336)) (node (lf 10773348927599370633250) (lf 12175328511995280900106) (lf 66528306159701) (lf 13087653934)) (node (lf 7315234859) (lf 7852466261) (lf 3522857) (lf 126457662455886)))) (node (node (node (node (lf 1105927) (lf 15033319520) (lf 1105927) (lf 1105927)) (lf 91277957943850287122169870) (lf 12617996332616565440534) (lf 3473723)) (node (lf 82209907429036952849072136) (lf 101717107859607) (lf 106390194929471083827036192) (lf 3375481)) (node (lf 972878684850667656) (lf 1646787) (lf 68727060930667) (lf 13087506460)) (node (lf 100617059377319) (lf 114912858267791) (lf 136904768684216) (lf 126456051843126))) (node (node (node (lf 13745036271623) (lf 15435972710) (lf 13745036271623) (lf 13745036271623)) (lf 62125695688721) (lf 66526963769417) (lf 3457359)) (node (lf 5570453523) (lf 136901614297269) (lf 958565) (lf 3383707)) (node (lf 121508719730829) (lf 118211393167559) (lf 7449960495) (lf 475171)) (node (lf 7046832169) (lf 62128917192721) (lf 8658067577) (lf 933946))) (node (node (lf 10403045515) (lf 1466419) (lf 123709622395033) (lf 3514795)) (node (lf 47832447000599) (lf 11584834534455804051482) (lf 127558852591782) (lf 123154966773776)) (node (lf 53328528777233) (lf 14564270279) (lf 132506990739632) (lf 1335402)) (node (lf 32438747488267) (lf 8265082710607389065360) (lf 3383707) (lf 16107044931))) (node (node (lf 96216999387275) (lf 12685058227) (lf 15101304989) (lf 3244397)) (node (lf 118209782145159) (lf 4228309039) (lf 136904835915977) (lf 113259898847256)) (node (lf 1417385) (lf 7315497035) (lf 68727597867061) (lf 11677769774)) (node (lf 7315234829) (lf 14564368533) (lf 3408175) (lf 136353267253326)))) (node (node (node (node (lf 4764852231) (lf 868453) (lf 4764852231) (lf 4764852231)) (lf 97318524510351) (lf 14497276054) (lf 3547567)) (node (lf 97316511015049) (lf 101167352135830) (lf 15101296856) (lf 3473785)) (node (lf 10537361555) (lf 1745097) (lf 68726792478765) (lf 10469810204)) (node (lf 127005875364007) (lf 114363102445710) (lf 68726792364093) (lf 136351656640566))) (node (node (node (lf 110512261177481) (lf 933994) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849709) (lf 123709622509781) (lf 3342675)) (node (lf 12013723795) (lf 136901614297241) (lf 2007269) (lf 3506559)) (node (lf 990895282651873420) (lf 118211393151111) (lf 1974385) (lf 1597603)) (node (lf 11879653543) (lf 132505178595529) (lf 8658034785) (lf 13826023502))) (node (node (lf 24740957921293) (lf 32439284424723) (lf 9150562459341049888920) (lf 3342691)) (node (lf 118207768879251) (lf 33539064504349) (lf 62129454243913) (lf 131951059927056)) (node (lf 319523) (lf 15638077641) (lf 64329148555347) (lf 1335410)) (node (lf 90068884478223274941366282) (lf 63227757748243) (lf 3490073) (lf 16643981379))) (node (node (lf 13892722831) (lf 12416622741) (lf 123709890863261) (lf 3408241)) (node (lf 48929945346057) (lf 1540280) (lf 132506789159081) (lf 126454038577176)) (node (lf 1876141) (lf 15906513101) (lf 2039929) (lf 131953073193006)) (node (lf 15906218155) (lf 1761367) (lf 3522863) (lf 15369683030))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214636b82370ee9 0xeac2978483071d 0x14b429787ee90a7 0xc2418784c690ab) (w 0x57c0b284c890af 0x216e1ae832890b3 0x21761d083550739 0x217e41a85310ef5)) (q (w 0x217c296853b0efd 0x218635b866090bf 0x1994431c69d0bf1 0x204426e881890cb) (w 0x21a621d86fe90cf 0x211c40a843b0e05 0x20e4434881090d7 0x21b634e869a90d3))) (q (q (w 0x21be34d869d0d01 0x19422fac6b70be9 0x125c438c69b0d3a 0x21d626e858490e7) (w 0x21de2eb86b50b69 0x162243cc6b70d2d 0x193243dc5cf0d36 0x1adc35a487d8d6e)) (q (w 0x22062da864d10ff 0x218434b4883892e 0x14b426e8875098e 0x184635b8610910b) (w 0x221e41a83b70db5 0x1334444c5d10ccd 0x21fe43f86969117 0x21e4302488d8b6a)))) (q (q (q (w 0x223e0e1850690f3 0x1ad4448c6b70cf9 0x22560c782149127 0x85444bc5f50cf9) (w 0x1afe35f85b49133 0x226e0a780bd0299 0x125a44ec0e1029d 0x107a44fc3b702b2)) (q (w 0x14cc41a48a181ca 0x76410b48a38a56 0x1b5419e86da914b 0x18063528600914f) (w 0x1412454c0f502a1 0x168a455c359099e 0x22b62db857705c2 0x22be11a84e90a99))) (q (q (w 0x22c61aa835d0841 0x1532330c8910cc1 0x145c26e858b10de 0x1552459c5330b6e) (w 0x1a5431248b58782 0x11c623883150c92 0x193a324c4570945 0x128a45bc6ab0d5a)) (q (w 0x3940a748b98782 0x22f6072814a9177 0x23c0a648bf8ee6 0x1f0c3a380149183) (w 0x1da4047878c9187 0x231e0418014918b 0x23263b4878b0e6a 0x1d9c3f288c70f09))))) (q (q (q (q (w 0x232e32b8654918f 0x166231bc6850c6d 0x12fc41682c908b2 0x94418148cd8976) (w 0x23461e684a2919f 0x17f431cc6570c71 0x23562e7860891a7 0x235e09281270029)) (q (w 0x235a46cc6ad0c25 0x5246bc7a50e72 0x5246dc7670fca 0x523a5c74b0f8e) (w 0xbc239cc7a50e72 0xbfc18188dd8402 0xc542e5862a91bf 0xef419448e18bd6))) (q (q (w 0x239619e839891c7 0x16d2471c47511c5 0x17442fd46bb8d76 0x1d2c04287e891cf) (w 0x1f9c042801491d3 0x23a424087c30e8e 0x120c24287fa91d7 0xa42475c8eb11db)) (q (w 0xee419448ef854a 0x1d3e3a7801491e3 0x4ac00a48f38652 0x1f0c3a388f58252) (w 0x1adc30248f7890a 0x174e2e9860c8c0b 0x1902321c69d0c85 0x1cd400a46418d6e)))) (q (q (q (w 0x1a1435e48f98f16 0x8642fdc5b50bf6 0xaec071811091f7 0x17fe2ea85fe91fb) (w 0x8a247fc6430c69 0x8ec180490183c2 0x1e3c215879e9207 0x190432649058f22)) (q (w 0x242635686aa920f 0x532485c4730651 0x8ec0c1490d810a 0x20c43b38785121f) (w 0x244e04782289223 0x244648882410f09 0x1d1e3ff87470305 0x60a48ac6210629))) (q (q (w 0x13aa3b3c8310ece 0x17aa48bc5310a76 0x5322e5c16f0b96 0x3740a545eb8106) (w 0x243e120890e9233 0x246e3d584810f51 0x247604280830ee1 0x247e0b3816b0545)) (q (w 0x542490c3110845 0x92417e4923811e 0x249e46c8606924b 0x52a494c29305ae) (w 0x4a400a492b8252 0x24be35b8632925b 0x2122498c3930c9a 0x2122499c7f90782)))))) (q (q (q (q (q (w 0x200249ac7850492 0x206249bc80509e2 0x1dfa49cc5bb0b6e 0x182249dc77b09e2) (w 0x7240c1460990c6 0x8042ca8597050a 0x24f6126830090c7 0x24fe38485b90e05)) (q (w 0x25060b3816b0539 0x15fc22c88cd10c6 0x218e15d82ff0606 0xa0c1fd8135019d) (w 0x250e1888348826b 0xe624a2c2770539 0x2e409a49478772 0x46408b849f1293))) (q (q (w 0x67c4a2890e9297 0x4c4067490f9282 0xfdc14189418176 0x38c47e894b0296) (w 0x13624a2c2bb05fe 0x89a4a5c3110626 0xf0411f855903fe 0x253e26e84ca929b)) (q (w 0x52330c6610aa1 0x524a8c7310ede 0x5248fc921123e 0x204a3a1c7bf0e86) (w 0x59c0d34953894e 0x155c1af8504834f 0x14b441e49558ab2 0x12fc2c949578a66)))) (q (q (q (w 0xd8c2ad49598976 0x1744341495b86ba 0x20f429b877e8d07 0x14c4295877c92bb) (w 0x10ac3c1495d92ba 0x14dc409495f8ee6 0x1adc33749618eea 0x2596437858a92c7)) (q (w 0xd041cf49678a96 0xb940ec82d892d3 0x5dc0be82ca92d7 0x25be01883a092db) (w 0x29a347c69d0d1d 0x19ba02ac05500b2 0x1adc345466f9122 0x155c1bf85288d6f))) (q (q (w 0x25c60bd81cd0ab6 0x52337c66f0a1d 0x1adc33e49738116 0x1a34356860692eb) (w 0x25e613e82f092ef 0x1aba4bdc6970b15 0x1a6e34d85a50b9e 0x25f607980ed0029)) (q (w 0x259a4bfc4bd0a51 0x16bc2d5851709ba 0x2606484869892cf 0xa324c1c2490aad) (w 0x102c26649858c12 0x1a942e149878ad2 0x5bc00085e51313 0x263621d85889317))))) (q (q (q (q (w 0x1a32474c08b11d1 0x1adc34b498f8d5a 0xa3a4c9c5651323 0x25de2d9856512ee) (w 0x181c2c48407051d 0x1a342eb85cd0d2e 0x101e2d985ab0d16 0x175e14788790b11)) (q (w 0x101c2b3840d0802 0x86a203c5b30b56 0x3ac0a5440d83b2 0x1a3435686628d17) (w 0x265604f81108cc7 0xe624cbc3650081 0x4a434549998746 0x17142e180009337))) (q (q (w 0x17161aa89428b87 0x53243dc87b0d5d 0x242433f499d8246 0x2686017814e933f) (w 0x1d2a4d1c56d0acd 0x21e42c549a58252 0x17141ce48798522 0x7e40f245c58742)) (q (w 0x26a635685f6934f 0xbc417e46138c26 0x5e44d6c2511357 0x7643c149af82ee) (w 0x120c3fa49b18f72 0x120c3c649b3902e 0x120c40d49b58f22 0xefc19449b78ff2)))) (q (q (q (w 0x16cc13082da9373 0x26f60c7821a9377 0x26322eac5d50c31 0x3440a84619855e) (w 0x26fe0c784cc931b 0x53a4e0c6110d51 0x174430549c38116 0x15641af83d68ba3)) (q (w 0x15b420343d78aae 0x1fa424087e6880f 0x271e26e858a938b 0x18ca4e4c56b0ac9) (w 0x25942a846339122 0x259615786f89123 0x85a4e5c3670b31 0x120c3df49cd80d6))) (q (q (w 0x23b44e249cf8f8e 0x16cc2d789bc91db 0x26a64d4868c937b 0x8a2339c6850ce5) (w 0x8a2342c1fb0402 0x174433349c5837e 0x199e13082d68ba3 0x1d0a4e8c6ad0ce1)) (q (w 0xb524e9c74b0906 0x225c10b49d58baa 0x26d40428972912f 0x155239ac78b0e6a) (w 0x120c3f749738a2a 0x1a9431d49d79022 0x1a3433289868c77 0x17dc2fc85cd0b9e))))))) (q (q (q (q (q (q (w 0x1a362d985af0436 0x24b24c3c56d0ff1 0x11cc471492d8fc2 0x276624f84a311c7) (w 0x276e045808f12a1 0x162a4eec08b1139 0xd9405749df89b6 0x2786117854e86cb)) (q (w 0x169a4e3c5ab138d 0x11cc23149e38a2e 0x144c1c684cc93cb 0x17342e786710cca) (w 0x76410d85f70bf2 0xe362d985af094e 0x19922e6c5170a9d 0xcf41d045cf8d3a))) (q (q (w 0x19c623a83288ccb 0xe624f3c08f0739 0x7242824337866e 0xca24f4c5550ab2) (w 0x8524f5c43f0886 0x115419449ed8c12 0x26464c8858893df 0x16442cb82810af9)) (q (w 0x27ce239867093e3 0x118a4fac42f0b11 0x249c14749f78256 0xa424fcc2d5124f) (w 0x140a2e8c4cb0ba2 0x27ee2c88595039a 0x23c24fec1c90b2d 0x225c2a748f1877a)))) (q (q (q (w 0x276c28b823703b2 0x1f943ea87a500d6 0xf0436887d90742 0xc441cc83a30786) (w 0x16bc2d5800f0026 0x1fc1cd49ff8b66 0xe82500c3c30737 0xf041cc4a03811e)) (q (w 0x1bd43758014940b 0x281e11783028dd7 0x16cc4dd8261124d 0xc0c13e8300924f) (w 0x93c02180a89413 0x1882505c0750156 0x188618a80011312 0x262a4c4c27705fd))) (q (q (w 0x1322506c25904be 0x16ac26e818f0cc2 0x5c400a46618b5e 0xbfc0e282ca82e3) (w 0xf341944a0f8602 0x164425f89f09423 0x285603a814c9427 0x53c50bc02d0845)) (q (w 0xdf424f4a1981e6 0xc8c22f8a1b8946 0x184c4dd4a1d863a 0x1ffc24287ec9377) (w 0x1d0c24288c2943f 0x2386470816e9443 0x288e181820105fd 0x2896250835d093d))))) (q (q (q (q (w 0x289e3e184850f7d 0x28a63f884851005 0x28ae36a84850da5 0x28b63b884850ee5) (w 0x28be40284850fe5 0x16bc2d989ed0525 0xfc19449ed831e 0x120c409403f82f6)) (q (w 0xd5c1a24a318fe2 0x28d61db84969467 0x1a1a51bc085029d 0x7342ca46878cae) (w 0x99c14f4a398b22 0x28f61e484a09477 0x21fe2da887f0b11 0x22042494a3f8ada))) (q (q (w 0xe415981069483 0x14a61c185289487 0x291629585170a19 0x9e013835b0085) (w 0x13c42ad435b8396 0x10544838496948f 0x115c22883289493 0x293626d855a9497)) (q (w 0x28424f7c44f13dd 0x8142944a11878e 0x162a527c55b0aaa 0x21ce26e843b10e6) (w 0x2bc05580230085 0x294e19e842294a3 0xe724e2c9c50459 0x1a1c32a4a5580ae)))) (q (q (q (w 0x137c1d9854a8cab 0x174e2e986448d0f 0x125a52bc3ab0a95 0x10ec2494a598752) (w 0x2976127830294b7 0x16d252fc1bf034d 0x11ac5204a618d72 0x1aac35686b894c7)) (q (w 0x168435cc5b50d57 0x18ae315831494cb 0x1242533c6a90b45 0x191235ac6b510fa) (w 0x1aac2d346458cae 0x175436046ab8b6a 0x29a62da82db10fb 0x23d6398876f11e9))) (q (q (w 0x137443a886f0a95 0x29ae3bd877f10be 0x1b04307c61f0c1d 0xabc536c5b5051e) (w 0xb943874a6f81ae 0x29ce1d1854a94e3 0x29d620d8031083d 0x29de1ce802d0731)) (q (w 0xc0a53cc2e505ad 0x7341814a7b854a 0x29fe307829294fb 0x2a0653a83470835) (w 0xd22541c4250835 0x27ea1a4c39914ee 0x111424d49fb888a 0x2a1e4468874950b)))))) (q (q (q (q (q (w 0xa7414f802f034d 0x224e44985b49513 0x165a545c4dd098d 0x2a3627c84d30382) (w 0x1682312c6250629 0xd12547c54b133e 0x2a4626884d30066 0x1362549c34109b1)) (q (w 0x1642447c4d1111e 0x1cc44be4a9589e2 0xbcc3b547318ede 0x2a5e0e1850292fb) (w 0x128254cc56b0b49 0x18a418a4a9b8746 0x13340d984ee8c53 0x37c37641b3898e))) (q (q (w 0x13be212843b083e 0x125a35ac6b50b69 0x21f42da49319262 0x1dfc42f8a8690fb) (w 0x10fc5404a878ef6 0x21f643e82d6953b 0x2a7e25083f30945 0x106a429c32f10a5)) (q (w 0x15c0a74aa1867a 0xaf43b44aa38296 0xcac1c94aa592fa 0x2aa615e8594954f) (w 0x692134c16b04d1 0x12fc2be41a582ce 0x12b60b684ac8afb 0x78a1a2c3110689)))) (q (q (q (w 0x5a40f241e382d2 0x6a60b381a883cb 0xd1a455c4bb1155 0x5a40f343478622) (w 0x140625d850083cf 0x141a281c4bb0a05 0x12ec28245078976 0x276e04289da8a0b)) (q (w 0x28ca4d3c169134d 0x5840ef4a338622 0x21d62de887483bf 0xcd2275c4b309d5) (w 0xc2c1b743358612 0xdb6185836c86df 0x15e2276c4b309d9 0x58c1324579896e))) (q (q (w 0x6560af819484cb 0xf8a292c4b50a49 0xc341f043e3861a 0x7760b081dc87c3) (w 0x12a2255c1650955 0xaec3c344a982ca 0x245e25989169557 0x227a30cc5bf0c31)) (q (w 0x16f4457489f8b82 0x22162de8884915f 0x28d2496c7631259 0xbe44874a358b82) (w 0x2ab623e849e921f 0x2922494c2f31251 0x16fc4394a498902 0x171e2e3800090e7))))) (q (q (q (q (w 0x5ba000c5c90001 0x179c0b745c98bca 0x5be2f4816e8bcb 0x9ca0dec5ef0379) (w 0x188c18a42738c06 0xc5631383148bcf 0x16d21a9c62f06a5 0x1af42da45e98d82)) (q (w 0x9ce35682728b6b 0x177a1a9c69d06a5 0x187c2ed45df8cae 0x178630f85e08bb7) (w 0x196a0dec61f0379 0x1a942ee45ef8d4a 0x17c635285f08bbb 0x17922f3c6a70bcd))) (q (q (w 0x1a5431245e58d2a 0x17b633d85ec8c07 0x171a18ac67b0629 0x192c31445c78c96) (w 0x630e80008c3f 0x520b3c1670029 0x5b400a417582ea 0x5760ae801482db)) (q (w 0x520b4c1690029 0x5cc00a416b82d6 0x187639e801482e7 0x52311c7530029) (w 0x1d6c00a46258ebe 0x18a638680148c4f 0x52317c7630029 0x1b1c00a464b8eae)))) (q (q (q (w 0x1e0038182802b 0x60a006c00d0305 0x1cfc0c140118022 0x12ae18784aa8307) (w 0x12aa254c30f0951 0x12c425444ab8962 0x195e3e6874e8953 0x22aa256c4b90959)) (q (w 0xc4c0b6465b8386 0x57639d815c82db 0x60a183c3070c39 0x1f4431141838f9a) (w 0x188e3ee86248c3b 0x18a2312c7d90c4d 0x1f8431746278e2e 0x18be3ea864a8c53))) (q (q (w 0x22ba00ac6d10029 0xbd44b5464b8a62 0x1a5619583988cf7 0x8140bb85050ab5) (w 0x1da234ec9e912fe 0x5aa352c2f301ea 0x21d2353c00d000e 0x139447046ad9302)) (q (w 0x3c452f44e589c6 0xc0c35ec29f053a 0x1b063b582f30ed2 0x153a363ca710b49) (w 0x46c0a6470d9126 0x156c102897e8e7b 0x19cc2da42058aaa 0x1df43bf895d148a)))))))) (q (q (q (q (q (q (q (w 0x534028813a8e7f 0xbbc180474f8242 0x2e414180cc8ea7 0x1d5e0a5813b027e) (w 0x168a3adc47f1479 0x1d8e2a7875f933e 0x254231fc0010c7d 0x34455c011000e)) (q (w 0xb14160824d115f 0x25ae3bc82ff0602 0x1dfc4ae85170d55 0x3ac14f46ab8efa) (w 0x2abe2788a4e94e3 0x1c32558c5170efd 0x48c387470d8a2e 0x2ad61a184229567))) (q (q (w 0x2ade11782dd0601 0x29ea55cc2a505fd 0x1a943b54abb845e 0x1dbc3bc890a8d4b) (w 0x3c40758950957b 0x2b0615282fc957f 0x139c27481f111c1 0x152c2a785a3115a)) (q (w 0x29aa561c67d0d52 0x59a535c56d0a2e 0x1a6c2c44ac58056 0x2b1e30f866a8d37) (w 0x1dfa564c0010cd9 0x1e40a74a6b94d6 0x2b3605e89509597 0x29f628381c914f9)))) (q (q (q (w 0x127a567c0f1029d 0xbb44554ad1957a 0xc0c17f824d04a2 0x3440a748ab8ef2) (w 0x238256ac06b15a7 0x154256bc5230a42 0xa942c18303045e 0xbfc100825495b3)) (q (w 0x2b642c54adb8606 0x1a5c2c2867d0d2e 0x46c068814a95b3 0x2b7e16e82fe95bb) (w 0x1dbc5358a7d1521 0x441344ae18f06 0x804128827715c7 0x2a4418182ff0d82))) (q (q (w 0x16142c484db054a 0x1592572c7790ede 0x1dec36084a704ae 0x1dbc18185531522) (w 0x2b5420a46c18f02 0x4ac0484ad58726 0x2b9e14b814b029e 0xcbc3bd84d90346)) (q (w 0x1adc3608ad50656 0x2b9434b892f0c82 0xbcc3b48ae107a6 0x15b43b583a30ee6) (w 0x1dc429a87830f02 0x147428f88e08d83 0xb743bd85a309c6 0x161426d82ff1522))))) (q (q (q (q (w 0x1aa415282b10566 0x1b0443b887f0d2e 0x1ddc3b787710a6a 0x1e042b6872f0eda) (w 0x23d423146c18f06 0x29ac447834115c3 0x1e1436083c114d7 0x12841d1877d095a)) (q (w 0x1e043c18abd07ca 0x1144376843f084a 0x1dbc3bc832915a2 0x12b453587848d83) (w 0xe8c51683c10efa 0x127c2508425087e 0x1dbc3bc83290f02 0x1b063608783157a))) (q (q (w 0x152a535c8930a95 0x113c5684abd8a2e 0x1b043b787790652 0x2b9615d82fe95a3) (w 0xc0c10081c704a9 0x2ba64a282bb05fe 0x804457c779115d 0xcd600f833495d7)) (q (w 0x2bb626d818509a5 0x1ad629783ab0d69 0x1614577c1b909d5 0x172c33c4af190fe) (w 0xe3c31683348cf3 0x10dc24485e70722 0x15440da8586866b 0x145c2d0462d89d2)))) (q (q (q (w 0x168426d897295e7 0x3a40d249738b0a 0x2bde129830095eb 0x2be62ac835f0aad) (w 0x65257dc2530ab5 0x162c0d880190516 0x138c1a983930996 0x1ddc2f683150752)) (q (w 0x21b42e785390eda 0x6561528ade8033 0xf8c2b68a3f0b46 0x1e1423480190c7a) (w 0x18e453089090a2a 0x105405983e70d7e 0x14e435d86430822 0xdd41c741b1865e))) (q (q (w 0x1bc000428b86f2 0xe4c1c786c90092 0x1db42aa83a307a2 0xe8c4f443158e5e) (w 0x21a9c4c10ef2 0xe4c1c780490036 0x6c18a83528037 0x257c20a84110166)) (q (w 0x1cbc29c8773065e 0x136c271862b0eda 0xf8c3c2856d0b0a 0x6c414580190c7a) (w 0x104420a83e70166 0x1afc321886d0c72 0x1ddc29c832f0d76 0x257c3b987830eda)))))) (q (q (q (q (q (w 0x6c609181488033 0xc5635d886d15e1 0x6c6068806b0361 0xc562f386690629) (w 0xcb420a81b10725 0x15b438783150752 0x1e043c2846b08d2 0x1dcc3c1876d0eee)) (q (w 0x190c00c853f12be 0x6635f86390d76 0x6600c84670f09 0x6c62c28aef0b11) (w 0x641a9c5350ef9 0x179c33481b08033 0x153c0f885a286f3 0x1594136816f0a46))) (q (q (w 0x139c30f865d0952 0x15b451f862d0b0a 0x242435d886d0d1e 0xf462da868314c2) (w 0xf8e2a5859d0b09 0x2b0c13881f105d5 0xbae2b68a3f0b46 0x7ac0b788ad03b9)) (q (w 0x12ac39f850f06d6 0x1df428b854f05d6 0x21dc397876d0eee 0x1a0c530890913a2) (w 0x19743bf852f0b6a 0x187c2f9861b09ba 0xf8c27484e70c06 0x1ddc235846908ce)))) (q (q (q (w 0x1a0c35d886d0eda 0x1dfc1d5852f0b6a 0x1e0c4af80190f0a 0x158c05b83e08033) (w 0xbb400643e38aca 0x22ac17f8251049a 0x1de451f82a50606 0x1c3c1a987830f02)) (q (w 0x94c18145e788d6 0xa941d686c90bdb 0xe3c024836e8c7b 0xf8c26184a70726) (w 0x2454318863b0c7a 0x15b42c284e30c06 0x1a3c3b68777147e 0x1afc31c86bb10da))) (q (q (w 0xc543bf846708d2 0x1db43bb83a90756 0xc562b6846708d2 0x145c30d82eb0a9d) (w 0x21d427383d10c06 0x161418a85e70efe 0x11a423387810ada 0x1cbc3b6877708d6)) (q (w 0x21dc00c83ff0f06 0x298448486bb10da 0x1e141a985b50d06 0x3de07b8ab485d7) (w 0x14242d182dd12d5 0x1ddc3be84a7066a 0x11a421883ff0eda 0x10ec37683530ada))))) (q (q (q (q (w 0x1424561876a862b 0xffc39783350952 0x11a430f865d0912 0x10dc218876d0eee) (w 0x129c3be433586a6 0xf8c18a877f066a 0x21dc34789090c72 0xd4c35d8a610d7e)) (q (w 0x11a42b689150c76 0x10dc1ff876d0eee 0x1e0c17587850862 0xdd428640198032) (w 0x643c042eb86f6 0xb7412983048033 0x1562182c5a5054a 0xc1443f431584a6))) (q (q (w 0x1e02182ca611212 0x1e1418283358ada 0x232c24883ad0d92 0x1ad43bf83530d7e) (w 0x124a00cc0190f06 0x2282182c5a5116e 0xd4e21d86ed084a 0x663c1801912be)) (q (w 0x15941f180b70c7d 0x1142c081930ac6 0x25443b484c7099a 0x106c53a80e90656) (w 0x1cbc3b684ef083e 0x1bb4218842b084a 0x15b457940458876 0x134a074c785016f)))) (q (q (q (w 0x10821b7c4d906b2 0x37c4a8437b8686 0x30414f43d181ce 0x128a277c0bd0987) (w 0x28442504509884a 0x1de43b783230bcf 0x1b1a30dc0190eea 0x81231ec46508ee)) (q (w 0x1b041e6849b06c6 0x186e00c87750c36 0xb7454d89e10601 0x186c3bf85170b46) (w 0x1e042b680190eea 0x298448487830f0a 0x1df429a85b50d06 0x14d453089090c7a))) (q (q (w 0x15b400c87750efa 0x1dac3c187850f02 0x186e28a855c8033 0x12aa31ec32f0829) (w 0x252408c463f8bde 0x152a334c2ff022e 0x10fc24f46c18a42 0xd5420d46c78bce)) (q (w 0xc7427982048e7f 0x2424436897289e7 0x18f6068863c9157 0x11e623d84790651) (w 0x1b2437682c90bd9 0x77a23dc15702aa 0xdea0efc5e50be6 0x220424a45f381e6))))))) (q (q (q (q (q (q (w 0x1d40ac86c89103 0x22fc0a687310dda 0x23d2398c7730296 0x19a245fc73114ea) (w 0x2b1c27649498592 0xd44233846912e7 0x153c24a8497036e 0x1afc34188cb0a96)) (q (w 0xaf417e49e18b6a 0xeac28b89e0956b 0xcc57049e18efe 0x6427884d309a2) (w 0x169a561c76f095a 0xb9424a88b7916e 0x2b0c4f04ac788d6 0x15fc3b687770982))) (q (q (w 0x1df429a87750032 0x3b43b949e18f0a 0xa403a832f12a2 0x19ac0a5814d0366) (w 0x1db43bb84670c3e 0x1b241d283ab0752 0x10b437641b3875a 0x254407680dd0ee6)) (q (w 0x52c0a6802900ea 0x642bf81b31482 0x1b2435d85cf0f0a 0x145418a41b3875a) (w 0x1c3c23582e50b4e 0x1dfc36481b30246 0x1e141d183ab075a 0x118a18aca611212)))) (q (q (q (w 0x11ac38783a58246 0x232c18a84951587 0x27843bd84a70d7e 0x14d43ba87810ed6) (w 0xe4a18ac7850efa 0xcac0a689e180d6 0x13c438784d10246 0x1ac0a64aef88f6)) (q (w 0xcac019839311ea 0x152c26d84d309a2 0x1a0c577877f0a2e 0x1aaa577c5350c6e) (w 0x1c3c235847b05ca 0x1e1418a876b074a 0x69218ac7750032 0x2bc626984d10066))) (q (q (w 0xa8c150827504d1 0x2bce07881a304eb 0x1334210832f0ee5 0x3c415181850066) (w 0x2bf612b82610ed2 0xe8c1d58aaf0efd 0x2bbc24a4aff8ef2 0x14d42da86bf1196)) (q (w 0x6457f80190efa 0x29e2577c78508ca 0x48c3b5870f15fa 0x109453cc11b11ea) (w 0x1e1424a8a410366 0x298446c86bb0b9e 0x52a0d9c6bf1196 0x1c3c09187310c7a))))) (q (q (q (q (w 0x123c1d5877f08f6 0x53419789e088f7 0x12442128a790e62 0x18dc46581b308f6) (w 0x1afc32185cf11b2 0x129c35d8a610b6a 0x643c28aef0ef6 0xc54232877d0a6a)) (q (w 0x1dd43c0876f095a 0x10840358aa68367 0x1104194431582a2 0x109c248447b8892) (w 0xd5c548448f88ce 0xb24181463d89a2 0x29e61fc89f093c3 0x216e1f9837d10b5))) (q (q (w 0x2a9e18f84fb13e1 0x27c2577c2c90b2d 0x6ca57ec31f06be 0x2bf42514aff893e) (w 0x17242f881dc9603 0x11d45808ad083bb 0x1de400c81b315fe 0x1aec34785628be3)) (q (w 0x152c26d84d095ff 0xcac19785170ef6 0xe8c5088ad50efe 0x1dbc3bc84250942) (w 0x18e443b867d089e 0x1df429a86bf0c8a 0x1e1400c84450ee6 0x1de44f784ad08ea)))) (q (q (q (w 0x6cc00c85f10ede 0x6ce26d84ca8033 0x2b422f8c2850af9 0x24ea56ac31f0646) (w 0x2bc249dc5390a5e 0xd742794a8d951a 0x2c0e23285a69603 0x128a55ec3ab1579)) (q (w 0x11dc24f4b058746 0x2c2603f814c960f 0x14cc4ae84f10ef5 0x2acc3984b0b8efa) (w 0x11343768a4102aa 0x1aaa559c42507fe 0x1dbc1a484f115be 0xd8c2c780190ee2))) (q (q (w 0x21dc32684910746 0x2acc21287751616 0x1aae3c287751616 0x2c22559c33d09a1) (w 0x2c363648adf8246 0x2c3e0aa81590e1e 0xb242c985f105fd 0x1dc458786ed08a6)) (q (w 0x114e2128a410032 0x2c463bc8a4f15c1 0x1dbc588885b15c1 0x643b883410ef2) (w 0x5643764ae189a2 0x2574570877a9623 0x1df425684530a66 0x114e3ba876f0d56)))))) (q (q (q (q (q (w 0x1aae1cc83570691 0xcac3bd84a7098d 0x1652570c39911ca 0x2acc3bd4b138af6) (w 0x1df42568b0b0a66 0xaf45464b158ede 0xb242ca4b178b2e 0x2c6e2b18b198ad6)) (q (w 0x643b88aa10ee5 0x165c15f8a8c963b 0x145c58c85a0857f 0x1bb415f84f10efe) (w 0x21dc354842d057f 0x2c3c15f4a8d8efa 0x643b88a8d1482 0xafe3be88770d52))) (q (q (w 0x1e1415f8b0b162d 0x1dd43b78b1d095a 0x81455842bf88a6 0x27c42b583230b42) (w 0x1e143be87790b22 0x2c5457084db13e3 0x1252546c7810efa 0x2a3245fc773117e)) (q (w 0x1aa42e788bf0746 0x2c5443b86bb0c9a 0x22fe00c87710ee6 0x27c426d8695098d) (w 0x1aa425380190ee2 0x14cc35d85cf10ee 0x12524f8c7810efa 0x1dea546c3b702ae)))) (q (q (q (w 0x136c57749f193e2 0x1bb458d8403098e 0xe8c24a8491161e 0x19342e7868f13e2) (w 0x14cc25388770d76 0xafc3bd88bf0efa 0x1e043ba80190ee2 0x15ac2cc42bf88a6)) (q (w 0x166632a854e88a7 0x15b42c285410b41 0x193c45586508a83 0x22fe19c83989157) (w 0x21dc484886d0a81 0x1244326864f0ca2 0x10841e886ec8a83 0x2bd21e8c4250876))) (q (q (w 0xf4421086ed0006 0x1e121e8c4250876 0x194443685850ada 0xf4447283a30922) (w 0x2acc26c84db0386 0xafc3c18775067a 0x1dc43b784ad0f02 0x1aa407443d18032)) (q (w 0x1df43bf895d10ee 0x8141b8837881d3 0x16141ed84db069e 0x1abc320886d0822) (w 0x25ac16e85a50d52 0x124c2488b0f0dda 0x1ddc3c2856d1156 0x3a429f84c10eda))))) (q (q (q (q (w 0x643b883990656 0x1622074c7810ee6 0x1e142b685a5032a 0xde62b685a4869f) (w 0x1944484886d069d 0x3a41d184910c9e 0x1e0c3ba83d112be 0x124a074c781057e)) (q (w 0x23d4398434f90e2 0x1dc45208399067e 0xffc3bd85330032 0x1a3c2e784a7008a) (w 0x1e0c3bd85330d76 0xd4c24840458f02 0x21dc32680450746 0x1163c1877b0a66))) (q (q (w 0x146c2a681eb0a1d 0x132430f81af02de 0xec42b785710b16 0x1dfc54384dd0766) (w 0x129c397876d0eee 0x173c43b86970cfa 0x14cc53089d10d76 0x266424841af8ef6)) (q (w 0xdcc0278620867f 0x155428a850d0a1e 0xf7c01084db09c6 0x104420a84c707b6) (w 0x6bc19f832b099a 0x1dcc4af84910746 0x1cbc3b68777008a 0x193425380190ee2)))) (q (q (q (w 0x173c35f864510ee 0x14cc53089d10d76 0x1e043be87830ef6 0x11615f877501d2) (w 0x15142d089810b09 0x3a62b685410a86 0x135a0d7c2bd05fd 0x3bc20f42bf89b6)) (q (w 0xcfe1dd89b881df 0xe621a9c31d0691 0x82418043bb86ae 0xefe1df833687a3) (w 0x2aca271c42b092d 0x27c020451b89e2 0x150e2328ac28a83 0x1163ba8785008a))) (q (q (w 0x294a2a2c1db0a25 0xd8c447456f817a 0x1a5c2c2473189a2 0x22ae0df81a490e3) (w 0x154247ac8bf0651 0x25ae1db8a350caa 0x5224ccc4650749 0x11dc2504149823e)) (q (w 0x11d41dd8ad09373 0x1dc40228ad511e2 0x12843b787790032 0x1dc40228ad511e2) (w 0x27c63b787790032 0x128a543c4750941 0x11456a88f113e2 0x1dbc3bc80190ee2))))))))) (q (q (q (q (q (q (q (q (w 0x11612b829c8033 0x15524f8c5d505b1 0x1e12558c3290706 0x2b8600c8ac38b76) (w 0x179a57ac4f109a1 0x1e0c4f7844f08ea 0x1dbc2dc85b70efe 0x1dd400c87850ef2)) (q (w 0xee44f74ae195c2 0x2b0c25187749617 0x127a561cae10032 0x1dfc5088b0f88e6) (w 0x1e142dd85b90eea 0x2b8400c87790ede 0xb1c2cb40199586 0x2b86095814c9587))) (q (q (w 0x3ac4a88b1580ea 0x1da414e829f0346 0x2b6c13b876b05e6 0x7241008503115e) (w 0x163c1b1830305fe 0x11ac45b8492962f 0x2c5e58b8018916f 0x29f658b836314f9)) (q (w 0x164c58bc3f50af9 0xedc2cc8a349633 0x2c6e14285928b33 0x2bae58d8aeb0605) (w 0xa7415080eb04d1 0x1dac1798769163b 0x2c6c5758303037e 0x11ac1824aeb8032)))) (q (q (q (w 0x11ac0ab8304963f 0x16c42d68762860b 0x29f457582fe8ec7 0x53a53ec019154a) (w 0x1662575c76901c6 0xa8436480e31622 0xbcc0df824f0ed2 0x16b4176876b115e)) (q (w 0x80411780190b62 0xd0452a8acc9623 0x1fc1cf814d029e 0xedc3bd87710d92) (w 0x153c26e83a30756 0x169c35886830a9a 0x145c588870f08d6 0x16b4181822f0efa))) (q (q (w 0xb7421280190b62 0x1dee3c1877505fe 0x15941ee828904c9 0x197c30084a90ac6) (w 0x99656b85cb0b92 0x1dc2144c77b0efd 0xeac1db870f161a 0x145c05b854f08d6)) (q (w 0x1a64484822f0b62 0x15b42c4869f0d06 0x1df415280190b5a 0x18063c08301084a) (w 0x22bc17982b90ed1 0x1dee13e82ef0ed6 0x1a6e2d6856d0d35 0x1e02566c07f029d))))) (q (q (q (q (w 0x1c3c2358b0d8d36 0x6430082dd0ef6 0x1e0c14482a5084a 0x1dd43c2877f14fa) (w 0x15dc2ba8ad68513 0x13a427382648c03 0x21d417482e705ca 0x2dc2d085890b0a)) (q (w 0x1adc2d6856d0b4a 0x21b432789090c9a 0x2bac37642658ca2 0xacc156807f05cf) (w 0xedc56b87710d92 0x15342c583ab0766 0x1cbc3b687770aa2 0x162c0da85b10b5a))) (q (q (w 0x15420dac5ad09d2 0x16c42d683b309ce 0x29f40da860094fb 0x16543c185770aea) (w 0x21b42d285a70ad6 0x193c32886831212 0x1cbc3b687770ca6 0xb74181822f0b5a)) (q (w 0xb9a0dac01905fe 0x1c3c179807f02aa 0x93c45782ed0ed6 0xeac1db87710d92) (w 0x16b40da84930922 0x6417f83030402 0xa144fe88ae836b 0xbfc18182010b2a)))) (q (q (q (w 0x71c04f8ada85cf 0x1bb40728117029e 0xb9c3c1895f0876 0x1dfc1818543036a) (w 0x6d614487750f0a 0x1622144caa50031 0x16b4328886d066a 0x25f43b442e78032)) (q (w 0x92c45782b5066b 0xb9c24883b70d92 0xc040e282890f06 0x193e15280190b5a) (w 0x1fc45782070155 0x1b243768771058a 0x55c0aa83a30756 0x1e0c17384930922))) (q (q (w 0x9f43bd870f154a 0x642d6864f05f2 0xb9e3bf8543054a 0x10ec37682bb0669) (w 0x6417382890f06 0x6d63ba8785036a 0xa263cc85350f19 0x1082173c11f11f1)) (q (w 0x3b45294335888e 0x193e07286ee8a87 0x193a3b6c029142d 0x121c3cf89050876) (w 0x1dee123822a8c9f 0x2b5a4afc2e50b4d 0x173253ec4e709d2 0x48417345cd8a56)))))) (q (q (q (q (q (w 0x11fc23e832885cf 0x4400688f8954b 0x9244ad4aeb8f2a 0x14bc3cd853d0ed2) (w 0x1e341ae83ba9623 0x8844554b119622 0x1c57548ab8056 0x8fe11f82289643)) (q (w 0x1e3429b8a030ed1 0x8a2591c7990a6a 0x216c231805b0492 0x1e2c3ca8087073a) (w 0x1e6c2958798964b 0x8b2592cb25164f 0x1e62594c9c50352 0x2c9659287690a6e))) (q (q (w 0xf0429b89e70ed1 0x2cae3cc852b0f36 0x8b2338c3f30ce1 0x118a596c22b134e) (w 0xd0447c8b2f8252 0x2c8c3cc85330f2e 0x2abc22d4b25964a 0x2cac59283f310b6)) (q (w 0x1e6c58887950f16 0x14cc3cb833d0a56 0x1612588cb230f32 0x2c441444b2390da) (w 0x2c96047839e9623 0x2c82595c64112f5 0xf0c2504b218f2a 0x2cce16283029663)))) (q (q (q (w 0x2bae17782ed15d5 0x2cd617682c105fd 0xbfa59bc24b0ea5 0x71c0134b3985da) (w 0x2c82013c0a90156 0x50a59dc2ef05da 0x294259ec13f0176 0x2cfe05781cf06ce)) (q (w 0x89a5a0c1c30351 0x1fc3c64b438332 0x2d161db83ab0d96 0x4ec09e820700cd) (w 0x2c04557845e968f 0xebc3654aaf87e6 0x29e42c84b498f36 0x2d2e130856494f3))) (q (q (w 0x158a4bac9750a95 0x61443c46638cc6 0x21e626884d909b6 0x225a5a6c5ff042d) (w 0x54244bc5cd03b2 0x26da5a7c0ed0252 0x203c23c871d05ca 0x3cc3a54b518f8e)) (q (w 0x5ae05f816a96a7 0x7925aac0311405 0x2cb459481a902ee 0x2cb40198a0296af) (w 0x2ca402d8b5696b3 0x2d6e02d8b2c96af 0x534079812b13a5 0x2d3e4768b4f029e))))) (q (q (q (q (w 0x274c5aec0ed1255 0x23b45a780830112 0x2d861ab834696bf 0x274a5b1c423083e) (w 0xa824e9c12b0252 0xdf42314b65833e 0x2da64608b5e96cf 0x2dae0b481670459)) (q (w 0x2daa5b6c3111405 0x4ac5b6812916b2 0x2d665af808f16d2 0xe825afc33d1405) (w 0x70c0d24b69810a 0x204a0d2c4d109b2 0x3cc0a74b6f83b2 0x269609589a496e3))) (q (q (w 0xe1c34588e90299 0x26940458ace91d3 0x2dbc3d548e991d2 0x274c0a28a16959f) (w 0x2dd613087aa96e7 0xcec16a8b5108c5 0x20442fb81a511b2 0x16bc2d989ed042e)) (q (w 0x3cc0688b590eea 0x27b647680f5136a 0xc0c16e82a513f1 0x12b44f6822f0602) (w 0x26cc5ba87ab159e 0x52c06880f5136a 0x2d643ba87c70b66 0x26d65a7806b11da)))) (q (q (q (w 0x16bc2d989bb042d 0x2d3c5b989b49377 0xc41d089b591da 0x27b60a7814d134a) (w 0x1a360c784a70d19 0x235410b8abb051d 0xb5430b861511ce 0x11e438e89f985ca)) (q (w 0x20440d2833908c6 0x205c25682610d1a 0x16cc40d8acf0f56 0x1dd43e3880f0b5e) (w 0x204c474879116b2 0x3b43fd80d100d6 0x2143a589a50296 0x1a364da89ed0116))) (q (q (w 0x63c4de86090525 0x285c4e946098b66 0x1a3424184810fce 0x3b40a548e9828a) (w 0x1be407686ea936b 0x3d434588ea937b 0xcf426c49d3828a 0x24a417288da93db)) (q (w 0x46c313873904c2 0x230a494c14d133a 0x53c095812912de 0x27e438d496f829a) (w 0x69419c846308f2 0x34413086091002 0x4a4345814b0f1e 0x25bc035808b11d6))))))) (q (q (q (q (q (q (w 0x201c40584ad03b2 0x1f0c3b9891b1006 0x16bc2d988ed0ffe 0x23ae346848116b2) (w 0x1874476c33d0349 0x274c39a82610c12 0x5b40358b5901a2 0x276c31781d90c46)) (q (w 0x2d7404580850e72 0x8bc180491b91d6 0x5d439a89bb05e2 0x247c08d812302e6) (w 0x76448d814b1242 0x22c39c862f0c46 0x23ac5ae89db010a 0x23a6474891b80d6))) (q (q (w 0x118c23c89f90e31 0x18244eb81a50676 0xa44e9873504c2 0x764474814b01a2) (w 0x28c44d989b7095a 0x1fb44e787710f4e 0x16bc2d9806b1236 0x2d74346848316b2)) (q (w 0x63c30e447991d6 0x23e4311833d1252 0x3d407989510742 0x5340a7812b01a2) (w 0x23ac5ae8479169e 0x9a414f447996b2 0x9d40d381790382 0x6440c4898a8c13)))) (q (q (q (w 0x158e25385628323 0x20b2346c2370d99 0x1194231473592b2 0x198611b866091d3) (w 0xa32475c5ff0429 0xcf426b491b84c2 0x107c0168b609253 0xac13a49b38846)) (q (w 0xb426c49b78c12 0xedc42249bb8056 0x3c407588c2939f 0xc00580f893a7) (w 0x101e130840693af 0x85416a81850089 0x5aa022c5ff0baa 0x27e6150829d01e2))) (q (q (w 0x20424c0c9810b45 0x13c42694a17831e 0x5dc0df89aa9463 0xa7407881a702f2) (w 0xe8c52649ab853e 0x96417082d4959f 0x22c4b44b4f85e6 0x21ee43d80b692d3)) (q (w 0x11e424f8b0b0941 0x2d661ac894296a3 0x28025b0c5170b45 0xd5c4a14027804e) (w 0x250c0cf822c96e7 0xc5b4805b13ae 0x262a5bac14d029e 0x159202ec05d00be))))) (q (q (q (q (w 0xebc2a8405f894e 0x285e50b879096ef 0x295a5bcc3ab0721 0x27542f44a578b82) (w 0x2dee12386e093ab 0x20a400680070c45 0x90411d800696fb 0x90411d86a696ff)) (q (w 0x3400387388d4f 0xbcc39c4b818f5e 0x38404188c91707 0x2e16106814b029a) (w 0x3845c3c089029d 0x2e0e5c188f89713 0x2e145c48b8b8256 0x2e3e0948918971b))) (q (q (w 0xbdc4be4b91971a 0x2aac17a876892fb 0x89a555c2bb12fa 0x34003816902ce) (w 0x232c3484b938306 0x89c02b8ac48d23 0x24645c24ac58452 0xaec5c68aaa970b)) (q (w 0xaec5558b850252 0x2e160088b809557 0x161a5c9c0111725 0x26042c349939326) (w 0x2e5628b84dd0b5a 0x155c2ad837f12fd 0x20c0448174972f 0xd3e1a785889733)))) (q (q (q (w 0x53c4e1808f034d 0x2e761b783449737 0x2e7e15180c10d15 0x2e860e281c1044d) (w 0x8925adcb5b0459 0x1fca5d1c1c50382 0x1ce25d2c3ad076e 0x3dc4d94ba78256)) (q (w 0x3d4094891e81ef 0x1c3c0aa86ec9367 0x1bc40aa87129753 0x1cac21d86e69757) (w 0x26ce09589b2975b 0x1725d7ca110ab5 0xeb44984bb18072 0x24c62d985b10b5a))) (q (q (w 0x26ce4d980f50295 0x21ce0ac83b710e5 0x53a5d9c2ef1701 0x3d44d989c301ee) (w 0x2240418b8281ef 0x2e041798b20976b 0x2ede0fd83009703 0x4459082f30f5d)) (q (w 0x3b40798b8a9773 0x2e2e07b814f029a 0x2e2c0448b5d1191 0xbcc07b82f50ed2) (w 0x2240e081a89193 0x12aa5c5c229044e 0x2ed25ddc5cb0cbe 0x47c4da4bbd96ba)))))) (q (q (q (q (q (w 0x3b40798ba6936b 0x25f45de814f029a 0x232646480f70f0e 0x11fc25083810285) (w 0x2ef608f813892fb 0x5345d1805b03c9 0x1f404180149747 0xb1c0034bbf8112)) (q (w 0x1e448f4bc18586 0x1fd25e1c0f500ea 0x15b441f4bc5930e 0x1b942b686e0978f) (w 0x16cc2d6834e9793 0x2f2e2538796869f 0x19a498c32f1261 0x2f3609c813d070a))) (q (q (w 0xc0a10fc21f0601 0x119443d4bcf858e 0x16b425184a1084a 0x109424f487b8ada) (w 0x6841154bd188ca 0x8925eac9bb17a7 0xf3c194407b80f6 0xbc1154bd78792)) (q (w 0xd8c54b4bd98052 0x165a5edc5930b2a 0x15f41fa831f152e 0x14c42a8457d97b6) (w 0x2f761d58494952f 0x2f7e115805903c9 0x7140e081771742 0x2f8626e854c9743)))) (q (q (q (w 0xc7c18b8a1109e5 0x2f8e278855689e7 0x29aa331c663098d 0x141a535c5b90a2e) (w 0x2f962c781cd06c6 0x8625f3c1d90a1d 0xe447048d391a6 0x2041ce4be98076)) (q (w 0xc0c278896c97d7 0x16fc4274bed8aae 0x16d249cc9391036 0x452445c4a71116) (w 0x10bc3784bef9556 0x10bc3774bf18f72 0x1e5457e4bf38f3e 0x1f41ec4bf58946))) (q (q (w 0x1a142788bf7811e 0x8ec18081fb1716 0x16442ca82c31642 0x2fd419483f91472) (w 0x1e5450d84a3093e 0x23243c74a398f16 0x28e43c8842d17eb 0xcc20d4bf9884a)) (q (w 0xbd45fc876897f7 0x2fcc5fa4bf985e6 0x2fce17986ef17f2 0x2fd618182970449) (w 0x3dc3ff87c31215 0x127c230814c9217 0x10bc3144bf9884a 0x8244aa4bfd8dd6))))) (q (q (q (q (w 0x25e40cf8bff82fe 0x1a2c060811f0546 0xc0c15e8bfd01d6 0x23c03e83d90492) (w 0x128c5fc80890106 0x2ff25fcc4251436 0x2dd40a780eb01e2 0x91c15e83d9011e)) (q (w 0x2fe418082ff0492 0x128c5f980f71216 0x242e212849f1436 0x5325bac1e117e9) (w 0x9dc14e84610442 0x165a5fac2b505fe 0x445fe4bf9857a 0x2fd45bf800d0e8e))) (q (q (w 0xc8417f83030402 0x3c40ce80349803 0x8ec5ba40358112 0x2dd6041800d029e) (w 0x266c5ba8bfd1185 0x2fe460082b5006a 0xd7c1aa836101ee 0x128c24f890b0642)) (q (w 0x27e201acbf3084a 0x34008890b82ce 0xa141008b7f0306 0x25642ca82ff0606) (w 0x10bc37d4c01857a 0x10b440c4c038856 0x2022601cc030e0e 0x10ec37c4c0581ee)))) (q (q (q (w 0x301407b8c078ff6 0x109401a8c011806 0xae4181403597e6 0xd4602c2411803) (w 0x3ac5cf403597e6 0x302607a841e973f 0x8a2605c12b02a1 0x30361af85030aa6)) (q (w 0x303e18f832307b1 0x3046094812b02cd 0x300e6018c071011 0x230a603c27b0539) (w 0x11d42314c13923e 0x106c1ac8a80982b 0x204c216870086b3 0x1c142168816982f))) (q (q (w 0x306e1048b929833 0x22c202cc059044d 0x1e0c217877301ea 0x128c194835f17f2) (w 0x1dbc2128ad51436 0x30243b94c1d8ef2 0x1bb460e8775085a 0x16b42128bf3006a)) (q (w 0x71c457403585ea 0xbfc18182010506 0x1da40718bef022e 0x1025f9caab084a) (w 0x2fbc08c864f1396 0x1e445908283050a 0x33a4e5caab084a 0x10405d8131063e)))))))) (q (q (q (q (q (q (q (w 0x2fbc08b814b0506 0x91c5c489cb01c6 0xbfc18182410476 0xbcc17a842517e6) (w 0x102067c0351556 0x904123811786c2 0x128c24f83030cd2 0x128a4e5caab1712)) (q (w 0x286c4a2832906c2 0x1dbc3bc876915aa 0x16b421280cf1396 0xd601a82f305ea) (w 0x234202cc0590455 0x8aa067c31d1496 0xe7a5f7c1c90386 0x2e5a5accb59181a))) (q (q (w 0xb2417f4bf389fa 0x34008862e9813 0xb1c16188211782 0x10942cb8c029783) (w 0x307e0cc8b92983b 0x30860b38b6d0e85 0x12cc184832d12e5 0x21d4296888c92e7)) (q (w 0x92c1278b209847 0x128421f88f09643 0x309e4f584a2984b 0x30a65088bd704a9) (w 0x19c2452c5371149 0x12143c78c2b8886 0x30b623c87950f16 0x30be06e80e111f1)))) (q (q (q (w 0x12b2618c08515c1 0xfe42f844ad8626 0x27fe4ff84788be3 0x24ea294c4bd0a51) (w 0x3d44e9493b8a7a 0x30be0718c2e93a7 0x295a2e6c5b90b99 0x16dc1bc4a578a5e)) (q (w 0x30ce2dc89e286f3 0x2e0261ac0e11595 0x14b43434b819772 0x123e240848e8d0f) (w 0x6d2553c321154d 0x14bc5bc41b588f2 0x2ee62e08bdc96f3 0x2bca5bbc52f16ed))) (q (q (w 0x170455e4af3800a 0x2f6e4ac8bda957b 0x25ca5eec17717e5 0x16f46114973865e) (w 0x282e0018a0a97e7 0x2a3a51fc5b7147d 0x170435a4a8f8b72 0x18b62de862c8d6b)) (q (w 0x166256bc4b515ad 0x12cc53e45998b82 0xc162dd830494fb 0x642300c4b50c01) (w 0x12cc272419182be 0x29ae2958a6a89cb 0x225a445c5331115 0x16bc07448978a6e))))) (q (q (q (q (w 0x2b662de8ad881d3 0x1a1a022c2f50089 0x16ec24746878b82 0x2de62418b78891f) (w 0x2f9a5dcc4831771 0x16f405b4be78a6e 0x2af629a8abc816f 0x2b1a35ac4830d69)) (q (w 0x16e444b4ac78b76 0x3a62d480e8912f 0xe4a4e2c9c516b1 0x120419783ad00e2) (w 0x2e163d78b8496b3 0x190c20a80d11255 0x16cc2d883930c6a 0x9f45d08b928c6b))) (q (q (w 0xc0c1808aab12da 0x1e5417a87690492 0x2b5a611c57f05e6 0x1c443d0837908da) (w 0x88415f8550986f 0x30e62d885ad045e 0x11545f284ad1521 0x14fc61c83031472)) (q (w 0xffc009808f0cfa 0x18d419787970656 0x231401a806b176a 0x30ee17982f50ed2) (w 0x13c461ec4ad09a1 0xcbc3cb8c3b0f36 0x1ac01a86350656 0xbd43b48bb5118a)))) (q (q (q (w 0x111451c4c3b85e6 0xbd43b48c3b0f1e 0x9f460f4c3b85e6 0xc0426b8aab12da) (w 0x2b6461c84db0606 0xcbc3cb8c230f36 0x2d743c786350656 0xd42d88c3b0f3e)) (q (w 0x2314035867d0f2a 0xbcc17a8769176a 0xbfc1208aea8c6b 0x1bbc3888aab0606) (w 0x16b424b815902ae 0x1b2c04480350b66 0xbcc17a876900fa 0x2bac31a879095d7))) (q (q (w 0x30da31ac64d05e6 0x1ccc3c482dd05da 0xbc07c4c1f84d6 0x2324181822b1556) (w 0x53405e82491847 0x2f46114c37829e 0x307a611c14f029a 0x164c3cf84e709d2)) (q (w 0x307e26d82ff050a 0x3e40d0803109ad 0x1e7c26e87971192 0x136c60f8aab0586) (w 0x9042a8854f1702 0x1e6c611822f0476 0x53405e879d186e 0x1da42d885ad029e)))))) (q (q (q (q (q (w 0x1aa433e82f305ea 0x2e443b446358c6a 0x1e625c8c2f305ea 0x16643d08c1f8a2e) (w 0xd411786ef02b2 0x91c36585b10b66 0xbd43b482490f36 0x1da46118b9105e6)) (q (w 0x135a2ccc2f305ea 0x1e5c19581cd0382 0xe4c464878f065e 0x18d449785b10b66) (w 0x307c5634c3785e6 0x1c445f687a10f36 0x30dc5c08b3b0412 0x1e3c0ac832f0f2e))) (q (q (w 0x2aac464827d0dde 0x1b2c1c983030602 0x16cc035876900fa 0x231431a892f0b62) (w 0xbcc3c8859905ea 0x11c0fb898a97db 0x25c04a80370376 0x153c2a8826b02b2)) (q (w 0x2e443cd8b810dde 0x8bc124823b0482 0x194c2ed868317da 0xe4405886cb0cb2) (w 0x23145da807d15d6 0x16b43c8859900d6 0xbd43b485b30b62 0xbcc3c987330f12)))) (q (q (q (w 0x2f32023c635125e 0x2c17680c9023e 0x25c5d880948193 0x1e5c61c86890bb6) (w 0x3b43c7832f0662 0x8bc3c987330f12 0x2e0413582490f36 0x54c058823b0482)) (q (w 0xbd43b482470d96 0x16cc1c9832b05e6 0x24ac31a892f0b62 0x2e0406487111136) (w 0x1da4123823b0482 0x226c03582f305ea 0xb0c58d82fe8377 0x275c0178b2c83ef))) (q (q (w 0x53c464859981f2 0xbcc17a8769176a 0x6ee17986ef0376 0x16cc20a832b1405) (w 0xbcc17a8769006a 0x2ca24c5c14f01a2 0x2e0c5b4805b067a 0x226c4c5878f01e6)) (q (w 0x1e34462814f029a 0xbcc17a87690376 0x2e320ddc6350c82 0x104141811101ba) (w 0x272c5c482ff08ae 0x9045c081bb1556 0xbd43b482470476 0x28e20ddc04705e6))))) (q (q (q (q (w 0x2e8423a82cb13de 0x9f43ca80bd08c6 0x2ed40098aab0602 0x6ec18180471846) (w 0x24ac17982f50ed2 0x1da40dd8c23176a 0x1322023c2f305ea 0x25b417e41bb894e)) (q (w 0x262e1d1839c8c6b 0x272e12382491691 0x1da44c5878d1846 0x262e02382f305ea) (w 0x28e601984cf1681 0x15642ad81cd1835 0x1e6c18183011412 0x1f44e586cb075e))) (q (q (w 0x11c1d1898b118a 0xbcc17a87690f2a 0x8245c988ae808f 0xbce2ad85590976) (w 0xc0c1808a090572 0x23161d1804705ea 0x22de2d985ad116d 0x262e3fc83ad0dc9)) (q (w 0x272e36283ad0e31 0x2bae15c82b51725 0x25fa594c9ef1551 0xcbc265497f863a) (w 0x28ee0758a3a8997 0xa9415e858b0f05 0x145456387849693 0xae415a88ae9707)))) (q (q (q (w 0xc0c18082ef171b 0x155c43689de9723 0x1e0c24b8b830ca2 0xa9455582bd1752) (w 0x11c01a85b30b5a 0x231617a870f118a 0x277e1348005034d 0x155a462c8c50605)) (q (w 0xc0a5c1c4bb097a 0x67c2828ba9857a 0x824113855715f2 0x28245c9804703f6) (w 0xcbc41d4af99706 0x2be41804bb18ff2 0x231257cc0471802 0xbd457c80471722))) (q (q (w 0x28741e68ad0918b 0x232415c82bd05e6 0xc0c1808a091556 0x2be402382f50b5a) (w 0x2e4613b829e85e7 0x2be417988c50ee9 0x65c4aa42f385ea 0xa415048c5833e)) (q (w 0x25fe4bf850495f3 0x2c7e2d985ad163d 0x1a2a5dacba9008d 0x67c5ed4bcd823e) (w 0x306e07a8b6297db 0x307e006818302cd 0x141a562c05b1589 0x12b41b7c4d306de))))))) (q (q (q (q (q (q (w 0xbcc15082b90a0f 0x5a2611c047176a 0x164611802901d6 0x11c4a5822b044e) (w 0x9a4060814a9847 0xa5602382b5052a 0x274c20a832f0e85 0xa5415180d101d6)) (q (w 0x13742c586970c82 0x11c01a85b30b5a 0x2e7c30e4295854a 0x18a214ac047052a) (w 0x2ed40238295173e 0xa545cf8624852b 0xbcc0238089011e 0xa5611580591846))) (q (q (w 0x2c74611c27705f5 0xa560238295053a 0xcbc26e8b2b0829 0x2a6a595c5b30b5a) (w 0x28ec0084a9b88ca 0x20ec26e884e986f 0x3ac261868a9873 0x30ee090814c8987)) (q (w 0x21cc3754c3f8106 0x2efc312861d0c52 0x16cc0a5814f00ae 0xf6422f84a29883) (w 0x59c50e83170636 0x53c02b807d0e96 0x24ac5cd8c410296 0xa9455582971192)))) (q (q (q (w 0x65c0ce819f0606 0xbcc5da8295008e 0xebc4f387e8852b 0x279c3694b9b8dae) (w 0x217445489429883 0xc1242ec05b0742 0x16cc4a1c2e50ada 0x30444544c43806a)) (q (w 0x311e071814a988b 0xa5417a82f30369 0x28942328b0c85e7 0x232416e8a1d15a2) (w 0xbcc18183011556 0xa543c180350b5a 0xa543c282f5176a 0x25a14aca7b05ea))) (q (q (w 0xbd40da406f80de 0x2ed6243853f05e7 0x5e4624c1bf1639 0x172431f850e9897) (w 0x169c45680b7059a 0x19f433f89631212 0x16c42d685170b9a 0x1ddc3978295045e)) (q (w 0x21ec3c042cd85ea 0x13043be82cd0746 0x28942328783054a 0x2aac4648a1d15a2) (w 0xbd42d68047057a 0xaf43c184e90f0a 0xa540f4820105fe 0xbd45da8775008e))))) (q (q (q (q (w 0x13441ab8670859b 0x2bcc4a8800f095a 0x153c1d184a30942 0x145c61986b10d06) (w 0xa5411785b10efa 0xb7426185ad0ef2 0x11c5c6878505fe 0x312c614463f85ea)) (q (w 0x12845128ad10632 0xb345c6863f08ca 0x16b45da877515aa 0x11c17a8779052a) (w 0x284410242cd89b6 0x2afc071800f143a 0x9dc2c9829f0d4a 0x16b456a82ff050a))) (q (q (w 0x11c5c684db0ef2 0x1dfc1268251115e 0x1ac617a8295059a 0x1c3c3c18c430f01) (w 0x24d414282ed0b26 0x94c36484db05fe 0x9444578047171a 0xa54166877f049a)) (q (w 0xb3617a86b10eea 0xd8c358c0531415 0xbfa397c63f142a 0x2d223bbc29511ba) (w 0xbd402380350b5a 0xbd45da877e8efb 0x2d26278859290f7 0x15ac3c08c430f06)))) (q (q (q (w 0xd42d982e5060a 0x1dd443d82530d92 0x24d417a82950e1e 0xa543ba887b0a7e) (w 0x1a94557493585ea 0x30a425084a301c6 0x9dc14f8abf001e 0x2b5414a804705fe)) (q (w 0x5e40be87790b5a 0x1a9617a89350eee 0x1a943bf872f04a9 0x30a425184a108ca) (w 0xa7c55f80e3001e 0x24d456a82ff04ee 0x16b43bb817902fa 0x11c17a8779052a))) (q (q (w 0x2b441dd84a28d4b 0x15443b88a1d0746 0x21ec3418b770eea 0x93434f86c90efe) (w 0x2e34464877d0496 0x16b43528aab057a 0x11c14a822f0b62 0x2afa166c2f5059a)) (q (w 0xa8406684650e9e 0x7240df89450c7e 0xbfc10088af038e 0x11c14a8b390986) (w 0xbcc56a877f059a 0x28921ddc2f50b5a 0x232450e8ad108ee 0xbcc1dd8aab057a)))))) (q (q (q (q (q (w 0xbd416680470b5a 0x2e3459c88ae85e7 0xb34179824d04a2 0xb3617a8295008e) (w 0xbce17f82771355 0x9444578b39059a 0x11c14a824d171a 0x2ce417943bb85ea)) (q (w 0xeec0da42f3856a 0x14404843bb85ea 0x1a2c3ab89db15f2 0x11dc091899d128a) (w 0xbc412781c7037e 0xbfc1798201115e 0x1e141728b0c85e7 0x289423284770e1e))) (q (q (w 0x232450e878315a2 0xbcc1528aab057a 0xd42d683bb15aa 0xbd41668295008e) (w 0xbce1238c40859b 0xeee4fc819d02cd 0x18fe07580f116d5 0xeac17946a5829e)) (q (w 0xe8c1668295076e 0x23c5b686a485e7 0x226c07880148d4b 0x8845cf46c9829e) (w 0x1d0a364c6c9177e 0x2240478221173e 0x226c07887428e1f 0xebc38786a5029e)))) (q (q (q (w 0xb3414a80470d92 0x1a961668295048e 0x1b62364c08315c1 0x2fd45ba87ed075e) (w 0xe8c02384a113ce 0xb343528241048e 0xa541238b9b052a 0xbce17983a3059a)) (q (w 0x1a9636b83af0fd1 0x4406082b50535 0x1c3e07580c18d16 0xa7a397c07d029d) (w 0xde23b8c59304f6 0x2c8c340477585ca 0x20dc26e884a8d03 0x340088b6a8eef))) (q (q (w 0x8ec120818316fe 0x16b434085508efb 0xa5411780350b62 0x4430e468185e6) (w 0x90411d8b7f001a 0x16c42d688908eff 0xbcc14a822f006a 0x207415a877e8f0b)) (q (w 0x34008862890f7 0xaf4448c82d000e 0x22be0e2823b056a 0x11a49acb9d09b1) (w 0x2abe1668295115e 0xeec31f84ef1245 0xb32491cb6d011e 0x243144abf8d92))))) (w 0x2b564168c370776 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,95663820357678),(13,556757449782777159774275282973507859963922),(19,68009752131186249732046988),(26,5973205051),(31,7822338328240803946633),(34,8782738975628045114824239985582122),(35,12214329403),(42,792727552393306248),(44,96768768655499),(46,16616688715103144019930474951534026758),(47,13651113095330943262770),(55,673463562802440916150167601159),(61,6494042137350181625991),(91,114852565094406983399596124),(96,68915524001076346679902355),(100,815246101091344528),(103,8892357587951592947865),(116,2535600816706752643054070257090622),(119,118761685704851),(123,1761463),(139,941344690761965702),(154,121508719665298),(164,86321730314382),(174,80273610948643),(179,873790146729820294),(180,873792345753075846),(181,873796744135131270),(182,124804368777350),(183,14905419600110310195234),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(193,107214464712872),(200,2089335797133173826439968242941962),(202,499769),(210,8523413684433464967302),(211,1035923583082487942),(212,1035927981128999046),(215,16711647415),(216,7627077366491404415415201427030088),(217,13208918155969268596774),(218,131956429144110),(221,108203104102101054196080678),(222,130870057148278909912268808),(238,2028384577127457100133599765872650),(239,2150183021712667094620374800023562),(241,11678351531),(242,11544125578),(243,11678343306),(251,16712007861),(258,132506722107596),(271,103365838463119),(287,1085463729074946190),(306,3936251688831021646868733900778557884997058589),(308,12081062034),(313,126034796609696959604080660),(314,100616455241874),(324,113261912383542),(325,100949364644907249755070534),(330,11811676219),(351,127006881923177),(358,11677458491),(371,819741454247182390),(373,13355938164155175641165),(377,62127843303483),(386,309520072249205630018011766801),(387,80273610948675),(394,6774859662702074282938582587539535),(410,1013428126947156118),(411,118211460325577),(415,8892357580805304344770),(418,963883583378350214),(419,1035941177416278150),(420,8486466158589753491650),(423,299616551934913580619765579808),(425,8486466158589753532610),(428,8597218685024632160450),(429,109413823348873),(434,8006823787225169404044),(438,1486230763086635018),(439,9150666051479267508390),(444,14020088512500852293692),(445,1040450275608019079),(454,2332742054721694262400277683683342),(461,114363102445713),(466,1802397),(477,7158165463547801387146),(479,132505581248713),(488,15906242733),(491,72846488503903778604712080),(496,1522263958689046546),(497,111838108835827811588161620),(515,309521584070567438007828676663),(518,747749033136291575730863915022),(553,1121523865061097589),(568,247617025508219547944967749660),(572,1835103),(573,9187505488733838868674),(583,12987070831177098764368),(596,194620672491619),(597,194621209362531),(598,227),(609,12349530259),(613,108202919607636519172038694),(625,871548477747684348347026112544),(626,2454431560583041301546289728946210),(629,13282160193960348811304),(630,13282196222757367775272),(631,101167351947411),(633,1085494519091962057),(640,1117024664621465768),(641,1080992019110232232),(642,1117020816129196200),(643,1117024664486740134),(644,15101198425),(653,9187564043226314367183),(658,13429788193594314162220),(660,15906611372),(672,7379494858986439647366),(673,127008023109779),(674,109411845440759197577207819),(689,13651113095330943262802),(695,1040449725315375251),(700,13724936103172250435636),(702,75264487744119317680521383),(716,64684246752438998931751054),(730,1909596618132013118),(737,14351864145614343323654),(738,1035945575932084358),(739,14942159955973048975366),(740,14315123789751604543522),(741,15089887040847405711394),(742,13577366650333239574576),(743,3449191),(744,2231322579062277784232364159057942),(745,2810167),(746,3547451),(747,2596448045819016551326959614181398),(749,3547409),(750,3186967),(751,3514649),(752,3547417),(754,14647165183078376472610),(755,8892357587952868163778),(756,1945625415150977086),(757,11745312907),(758,16174743697),(759,3187043),(760,16443482301),(761,127008090284167),(762,3383599),(765,1364661063220183102),(767,3547439),(768,2535600817311215543840439949131810),(769,14647165200672710262850),(770,3383607),(772,8486326528305781686406),(775,3547447),(776,3383611),(777,2580783),(780,13872496542762679066649),(781,1085495067505197165),(782,1035908187906162790),(783,14942313105852063088706),(784,2028448957264014187361744988487686),(785,80273610948722),(786,1080944184179867760),(787,702641815480746012),(788,1116972981198831736),(789,15052993570294320398402),(790,931042135182645058132490453033),(791,80273610948714),(793,3023183),(794,9150431837357253959832),(795,3481935),(796,3514703),(797,3187027),(798,70126220951343373106135234),(799,7158160955548516860042),(800,3383639),(801,3449175),(802,3514711),(804,123709018415257),(805,13577348635934796931113),(807,9150404798711757217846),(810,3023201),(811,125903880405126),(813,136355079839911),(816,2454451367624186462040841685164049),(817,287236849790274271574143680582),(818,127008023109774),(819,94904919870141509616984090),(820,995414277253963912),(823,13614192581737469198378),(824,8412728729038313029826),(825,3481963),(828,13466573562360965169186),(829,94905289007684416478355482),(832,4464634545523873275963),(833,3481969),(834,103915594293390),(835,13577312604388663763017),(837,12282183827),(838,648580472641036335),(839,3449203),(840,3039585),(842,13960339527),(845,309521584070553927758970847288),(846,74962293182703809416757448),(850,8265069165717538734161),(851,68915929865480813361356946),(853,8486479672687237652674),(854,14056963983500848717912),(856,7674746339811000459403),(858,4169401060405654708286),(859,3383667),(860,1715941834155081790),(861,1891582219622531134),(862,8486331036855090684078),(863,1927611016641495102),(864,911162559152462536124746301517),(867,8892357587952868188354),(868,1433739),(885,684627416971264024),(902,2596457948433448329080305776836656),(903,8412539550912639975571),(919,11745280145),(920,74962256293719262833090758),(922,15369437304),(924,80273610948666),(926,1163291),(927,118761685917897),(929,927821796849270862),(931,963869287847886934),(933,1008886590141939808),(935,120956816359563),(937,11812577437),(939,8117522241875204046988),(941,123708816728209),(943,13614273655877214765116),(945,309520072839564486373655674928),(947,98967590600828),(950,14429577351),(952,9187523484988258820246),(954,114852565094406981989916701),(955,1117019159076413545),(957,96218408689806),(958,1026919682966675598),(959,8486529193589360418918),(962,4464621029774437343288),(1064,8264925050529462878257),(1065,100949475365906288218857546),(1066,126457662546031),(1067,1612349146718330947),(1068,1612349146718330915),(1069,1026942225639678146),(1070,69520872404140442883547270),(1071,131956831797359),(1072,3383655),(1073,136904298651801),(1074,2941231),(1075,9150621011627119288416),(1076,9150621011629736509529),(1077,9150666047626010296409),(1078,3449209),(1079,3088753),(1080,15200693644017212915800),(1081,299615645461932319828600889361),(1082,13872496542763753201752),(1083,1860057022230937662),(1084,38386042693122816755359914631568482326),(1085,8486335540454650929254),(1086,316945898985363894700081561626),(1087,316949224343240765649289986104),(1088,316945899096188491924010156064),(1089,316945899096188489724986900512),(1090,36574286196931022469922886),(1091,8855473062466563088465),(1092,3481959),(1093,316947410622438425180156444710),(1094,1697927435645599806),(1095,74962256293719262832951494),(1096,1116991675178483832),(1097,1661898638626635838),(1098,747749032988717620942231429162),(1099,2535581007247054731934273276076046),(1100,111527465422395325798498342),(1101,1204366),(1102,10268819591),(1103,106389641527148872540037137),(1104,14497276057),(1105,131956831281259),(1106,91277847263391892245962766),(1107,7637848342013284106256),(1108,118209782169742),(1109,100067437764751),(1110,14020088512500382261301),(1111,833266548257185912),(1112,118211527385238),(1113,309521583996834513706558095408),(1114,1085497268139466959),(1115,309517654397539365418002808861),(1116,132506252411087),(1117,14429659278),(1118,14429667481),(1119,127007553347785),(1120,13892968602),(1121,963850593868234838),(1122,614091105974070521880817033383),(1123,657604169671082030),(1124,1761343),(1125,3514721),(1126,125909182128248),(1127,16174743721),(1128,132506252411081),(1129,101251595955670977813463054),(1130,3449143),(1131,86322065752122),(1132,3416379),(1133,80273610948732),(1134,103915929870492),(1135,12349505692),(1136,2028448957264014187371642338213922),(1137,8412728729037776216258),(1138,127008023118031),(1139,3481903),(1140,1261661),(1141,130870278536229392593797158),(1142,69823804979453883109982342),(1143,11437814525719537303574),(1144,8412728724089973891266),(1145,64080595611984007657504902),(1146,69823878752919930499858626),(1147,963855541401804879),(1148,819735405792378934),(1149,316945898985363888102206390286),(1150,100615582810248),(1151,2810191),(1152,792729753295634571),(1153,12617900205),(1154,9150593984536427307062),(1155,2892119),(1156,3416445),(1157,7158165463545855164550),(1158,13892796555),(1159,8523422686684984516783),(1160,98967925784622),(1161,113811266068650),(1162,14315123807345938333762),(1163,13282155690358707970088),(1164,10336018579),(1165,93695994050526330485137446),(1166,78624410157102),(1167,7932924192900087103622),(1168,14430003350),(1169,932346290217803914),(1170,132503769120943),(1171,284754923200821343185946230806),(1172,1044962121573064870),(1173,1228947),(1174,1116977929001156728),(1175,3383631),(1176,2089328376143321538249571944243214),(1177,1013424823445880910),(1178,8523413693231168536710),(1179,9187528005075795230806),(1180,16644833409),(1181,1121524411997741135),(1182,16174776493),(1183,131951596937240),(1184,954867036932235413),(1185,2535600816706162270677567868739601),(1186,123707340300424),(1187,123708951339206),(1188,1121517817746890888),(1189,15503745190),(1190,8892344067255361183910),(1191,108203325476542386792874022),(1192,783706608773414958),(1193,1008869545362612320),(1194,74962293209726508034556072),(1195,16107036775),(1196,16711983288),(1197,132505715417264),(1198,16107552879),(1199,114852675792881974466011165),(1200,123156980162656),(1201,3383659),(1202,7895891077217273716791),(1203,2535600816102068336287974356025400),(1204,127007553347719),(1205,21269940117222110898404196886589472785),(1206,1116994424628682904),(1207,117661636870230),(1208,1085469226834428073),(1209,297137346941367964621597106216),(1210,112132592644706963880214608),(1211,287236849347511855567058911254),(1212,103916265373852),(1213,15200693644016407478328),(1214,1013422628717961364),(1215,9150652541780165492904),(1216,13909421561056567590972),(1217,132506990739631),(1218,11179006162634902224934),(1219,927808051544481870),(1220,12349513907),(1221,927820696397815889),(1222,10335928343),(1223,3416435),(1224,13688060629973029552184),(1225,316949224343263289145656016946),(1226,55617118538808251510825103),(1227,977373487780929670),(1228,1286237),(1229,1499283),(1230,1286286),(1231,3121521),(1232,11208343687),(1233,13651153631026661179442),(1234,123155705282656),(1235,11879669898),(1236,3039535),(1237,8486331036855090659484),(1238,8892159404827030659228),(1239,132503500562588),(1240,1116988373153439787),(1241,14429905030),(1242,14429692051),(1243,8486326528305781686415),(1244,15101198493),(1245,127008760782983),(1246,5608490317826732245016),(1247,108202919603130169624551471),(1248,3121467),(1249,13892763783),(1250,576949579437753854169768378502),(1251,113643491664804369251631160),(1252,1666466560019808306),(1253,7600761199081552486428),(1254,91279175645139630714904618),(1255,1080926589241925649),(1256,3416427),(1257,100615448510550),(1258,316945898985363894700081561642),(1259,963870386017198219),(1260,1026944424595808450),(1261,113809252540462),(1262,13892788359),(1263,8486313020257289437351),(1264,16711549081),(1265,114852675792884724251983932),(1266,15101239450),(1267,13960339631),(1268,74962293209726508034818248),(1269,8412728726839155589314),(1270,1040455773166624934),(1271,9187505493132019597506),(1272,15975159623998677270554),(1273,1026944424931295426),(1274,113643749955257344492765209),(1275,1802379),(1276,873799495061913738),(1277,616567892894588977933727752392),(1278,1121515066820534441),(1279,13893132383),(1280,123708951281809),(1281,13893157039),(1282,132506252337350),(1283,1507377),(1284,1482928),(1285,7674746338161263214731),(1286,16616688732438838669006218255830958086),(1287,1116996073896181912),(1288,8892357587952331268290),(1289,136904768684244),(1290,10335953035),(1291,8486511180284925698087),(1292,1761415),(1293,15101264077),(1294,1117016417008984216),(1295,125908444364895),(1296,7896134285344537362527),(1297,1507501),(1298,15101296841),(1299,117661570195551),(1300,117661569466463),(1301,963883579619401744),(1302,963883581632667694),(1303,1080981572138434655),(1304,1121528813870399654),(1305,977398780709625990),(1306,106389641527148872540094481),(1307,13892763787),(1308,128106460790951),(1309,101167352160403),(1310,123709823754385),(1311,309521584070634995852476137528),(1312,316945899096188491924547026976),(1313,693282995252667918627511648273),(1314,13356005721448725102666),(1315,1121528813870252208),(1316,316941969755201819257287737366),(1317,8412728726838417309849),(1318,132505111232617),(1319,1085495068847743184),(1320,62871522110316104501043340),(1321,127008023109782),(1322,114363102093451),(1323,13577312604388730871887),(1324,871548476862227118711013711904),(1325,871548477747684348347361263641),(1326,12349415569),(1327,1035925232752582790),(1328,1873567821113049150),(1329,2596457947526274290473322548559901),(1330,316950433269060387975448985662),(1331,15200693646216236204092),(1332,316945898985363894149721702426),(1333,37783101309060161110409278),(1334,316945898985363892500789870614),(1335,2596448044005849295427189585887257),(1336,101167352135827),(1337,111228886720091576758796392),(1338,14497276039),(1339,13960339591),(1340,1121523865866707160),(1341,1441849),(1342,2535600816102142132265419658395682),(1343,15975159621249294188566),(1344,8486475169637231820994),(1345,14430027865),(1346,1121520017039089872),(1347,15101198541),(1348,8486331036855090659496),(1349,108203325476542386793103430),(1350,871548477452536443168008413201),(1351,309520072839573508968824930384),(1352,70126220951341723301773506),(1353,1040455772629418119),(1354,1121530463808970968),(1355,111225898279992691584794671),(1356,14020628948305098539068),(1357,15100256337),(1358,69521536631065378542911682),(1359,15101239504),(1360,127008090284239),(1361,1228939),(1362,8412728729037172129949),(1363,136905372664009),(1364,136905573990583),(1365,12416393279),(1366,123709555384477),(1367,101712879149115),(1368,596757225045801650684908077250),(1369,1044962122311327951),(1370,136901815623856),(1371,499761),(1372,1540153),(1373,466993),(1374,111225787599529900205940815),(1375,9328648251),(1376,12617908281),(1377,136904768684201),(1378,7158129430351393734795),(1379,309517654397566396361548759069),(1380,13318846477486608433158),(1381,10067517575),(1382,13892763793),(1383,132502963167313),(1384,8301953677456122576942),(1385,1163287),(1386,614073876825547444773763235960),(1387,2535581007851665260734022372622370),(1388,124523824041339880718663760),(1389,1080965077316993168),(1390,221207),(1391,13892821137),(1392,1163403),(1393,1026919683100868776),(1394,12617965721),(1395,62266505829715075560243334),(1396,8855450565913735274640),(1397,8412548564159745613996),(1398,127008760471591),(1399,136904768684185),(1400,8560329705972183711912),(1401,15503646855),(1402,1121528813870399686),(1403,16174776465),(1404,828762947891355783),(1405,132506722107537),(1406,1121521666038046921),(1407,316947713149072761414828572734),(1408,132506655072457),(1409,14020520861914041778236),(1410,15101263953),(1411,15101264029),(1412,13892796561),(1413,75264044999737504878420162),(1415,15101264085),(1416,119309226336310),(1417,1121515068766748853),(1418,1187979),(1419,16443449524),(1420,1121523865128206516),(1421,1121523863249158325),(1422,101167352152230),(1423,309520072249178594676352221213),(1424,819754100107386934),(1426,114363102445743),(1427,131953610055734),(1428,75264635309063060177043639),(1429,2454451367623817491130021256298518),(1430,96218408665226),(1431,1802387),(1432,123709823770769),(1433,11812544665),(1434,12147990681),(1435,11611119761),(1436,12349513885),(1437,851280396406726710),(1438,990895282651816076),(1439,8597119583838369095820),(1440,1049465169229701254),(1441,1040428282691272873),(1442,6715258919705907961910),(1443,66498447057536491931697290),(1444,1121530463808970936),(1445,13651113095330338922551),(1446,130870278536229392593797134),(1447,11585118260682304167978),(1448,9187505490382569357407),(1449,8265109701964690702432),(1450,113811198763143),(1451,8486322025256245641350),(1452,826977195503139602116999766033),(1453,96218408771726),(1454,1761427),(1455,127008023109807),(1456,114852675792886373922201660),(1457,1035946125620854918),(1458,1040432681274695830),(1459,14027432090),(1460,13893157003),(1461,7158124910807975280774),(1462,13893132463),(1463,1008859097048932395),(1464,14429569159),(1465,1035947225669755014),(1467,111225898279992691517685777),(1468,12322934001327489499150),(1469,97318524043280),(1470,810742502202163314),(1472,819754099772031039),(1473,16175112368),(1474,98967590600762),(1475,11745280135),(1476,11745304711),(1477,8486335539904828006570),(1479,1253523),(1480,851281496925184150),(1481,8412526042313250930856),(1482,2535600817008984079946625629782072),(1483,132506721845420),(1484,873797845257437327),(1487,12282282131),(1488,12416573609),(1489,833262149875081358),(1490,1080977166776803345),(1491,85221950144570),(1492,16711606448),(1493,702645111263543329),(1494,9150287705671201398812),(1495,72846340947976033335263408),(1496,1035941172315086919),(1497,6973680000164651221050),(1499,11812577451),(1500,12987016787981905813536),(1501,282281160255261575416230772770),(1502,846763051541749900),(1503,96217066496016),(1504,136901614207082),(1505,968374534997680271),(1506,113257818792014),(1507,68727597867114),(1508,79172958330896),(1509,8486321992267675230262),(1510,12282208403),(1511,16711549097),(1512,15100256345),(1513,1040428282691043463),(1514,1040455770549117063),(1515,8412728724089973784721),(1516,96768768532615),(1517,9187577558973266985127),(1518,136905372336297),(1519,792729753228763302),(1520,911162559004888583535338512432),(1521,1121528814205984944),(1522,131957033476281),(1523,13355929156955920621615),(1524,16617053857904990317674203731435069449),(1525,114363102257297),(1526,75264635363083714307678375),(1527,128104850071694),(1528,1116976276444995642),(1529,36574286196931022201487422),(1531,8855378519866314449039),(1532,136904768684215),(1533,118761685573767),(1534,74959009283906837427200087),(1535,74962293182682366792278184),(1536,12282364073),(1537,1117015867252736089),(1538,12282355881),(1539,1103483076057931942),(1540,16711647385),(1541,10067493003),(1542,70428415436174596618125454),(1543,1080981022584717456),(1544,106663836344454),(1545,6752183951195412414550),(1546,15101173914),(1547,1008889886528970839),(1548,1008889887065841751),(1549,1035946125621125254),(1550,8560298174177856389209),(1551,68915413320611904489668742),(1552,6457112607209724887118),(1553,101167217926320),(1554,68917073743778261719703746),(1555,8412728725739174199490),(1556,4624946526731039330177480918401192),(1557,8412728729038313152706),(1558,8154438261760695328822),(1559,84122774093878),(1560,1695883),(1561,14020088508102268911676),(1562,10268844167),(1563,8412544060559849750675),(1564,1117019159747502185),(1565,10537255051),(1566,15571148998),(1567,11745337483),(1570,7932973750639339356294),(1571,12282183833),(1572,828762948831158441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261232,get4 s2261232 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261232 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119423584a10e95 0xf6448482e51866 0x236c31785cd0cfe 0xbcc29f822f1246) (w 0x189c18c8317048e 0xeec00481831672 0x2afc56a8959186e 0xb3411d8241155e)) (q (w 0x248233fc047052a 0x2abe00488c313a6 0x2afe16680831815 0xa8c26984b915c5) (w 0x136c26e887b033e 0x19fc02382a50f0a 0xa5416682410476 0x88427781508547))) (q (q (w 0x60c15182a10776 0xb34120823b008e 0x262414f42a3852a 0x11c55f82a3056a) (w 0x157c5b487f48547 0x16c419784c91842 0xb340c280f101d6 0xcac2098861008e)) (q (w 0x34433e8641082a 0x1a0401a85b30546 0x2b8430e47858cfe 0x3c40758785157f) (w 0xb3414a819f0442 0x2afa3c2c2a3008e 0x3ac33f878509ba 0xa540cf822101e2)))) (q (q (q (w 0x1e1602382a3059a 0x30e426e85cd1065 0x16b43c285510afe 0x19fc179822f0b62) (w 0x11c1668295033e 0x1e1457088c28f0b 0x3d407880eb0442 0xa5416680470546)) (q (w 0x201c2b6880a8f0b 0x8b442e87f4957f 0x188c41b8083065e 0x2ec442e822c95ab) (w 0x2b542b688db118e 0xbd42d98abf082a 0x3ac06882cd006a 0x11c15180f501e2))) (q (q (w 0x190433f86810f0a 0xa5411785510cfa 0x141c2d685b105e6 0xb34120857f0a7e) (w 0xd63c2867f052a 0x8ec40e89890019 0xa5443d829d0482 0x3ac078861d0f0a)) (q (w 0x137402382cd0546 0x1e14283867f006a 0x14fc33f857f0482 0xb3201ac2cd052a) (w 0x1c3c31242a38bd6 0xa8c0a680890442 0x2094120823b008e 0xd414a82cd0492))))) (q (q (q (q (w 0x51406086248547 0x90411d80890442 0x1892060c249104a 0xd412482a30252) (w 0xeea110c295059a 0xad411080050012 0x209402380c10efa 0xd414a82cd0492)) (q (w 0xd6151812b0546 0xe7a023c2b505fd 0xd3a060c22b0cb6 0x27aa110c43b08d6) (w 0x13745bb429588fe 0xb3625c8aea8547 0x20b4414856d1061 0x236c2b68b7c85e7))) (q (q (w 0x1c00680110c52 0x440b642f585e6 0xd3e25c8007001a 0x341ddc01102cd) (w 0xebc3fa45078306 0x15b4422467f8dc2 0x15b43cf46819092 0xe623c2c79d0e1f)) (q (w 0x1aae355885d8622 0xe7a4c4c4dd0b0d 0x16b45464ad58066 0x1a0c54b4a8d8b66) (w 0x267e4cf85cc95d7 0x19542e64b0d9866 0x264e2d689928cab 0x296e2d985ad14b5)))) (q (q (q (w 0x2e5a57cc02b15f1 0x67c14e497f92fe 0x2dd62178bf29647 0x1ae62db86b906f1) (w 0x2d0a58ccb1917f1 0x2c5c2cb4b438482 0x13e616384f90b26 0xc0c24f81c70cd1)) (q (w 0x2e36163859296ff 0xd3a5cdc261051d 0x2e362c98b8d0586 0x1bc253acb1714e9) (w 0x1aac37b4b17806a 0x238a5cec6f9090a 0x11e45dac6f50dfa 0x11cc23a88f497eb))) (q (q (w 0x11e437a86fd17ea 0x2fd6251847891eb 0xca419b88f5173a 0x11d437a86fd08e6) (w 0x1bd437e88e308f2 0x27ac20d433788f2 0xd5437c86f50dfa 0x1bf423a84730652)) (q (w 0x1bdc24286f508f2 0x1be44f58bf5066e 0xcdc37b848508ea 0xcde37a86fd08f2) (w 0x23d61ff80f31379 0x1baa060c08f0181 0x1c37e800d0022 0x1c31749bd8dfa)))))) (q (q (q (q (q (w 0x2e764108011001a 0x302e008800702d1 0x4400680070e85 0x63c3c64c378fda) (w 0x14dc4194c418fde 0xd43b54c438a76 0x2bc2626c0191897 0x26a410a4c4f89e2)) (q (w 0xbdc3c349a98aca 0x9445e74c51806a 0x31565c18b9298a7 0x174262bc0710fe9) (w 0x7643cc45d1831e 0x1c3a54c598f0e 0x5262dc00d0022 0x1b0a62ec62702ae))) (q (q (w 0x19a62fc15702aa 0x4f60a1813d00a6 0x246a630c5bf1105 0x794114491b806a) (w 0x3196006801498c7 0x187262dc80f18b5 0x340088c67800e 0x445be4c69903a)) (q (w 0x23ae47585e896fb 0x16d2635c0b50ad1 0x21f2636c0350b72 0xa40a5487d806a) (w 0xaf414e4c6f829a 0x161c262891a98e3 0x21dc2f486970c1e 0x15cc0b744c5806a)))) (q (q (q (w 0xd84050804098e7 0x12fc25d85908143 0x31d60c78832897f 0x31de10c88a50f32) (w 0x31e629e85370fe1 0xc0263dc51717cd 0xd43d34c7d848e 0x3206125830098ff)) (q (w 0x320e19785390725 0x32162dc83af0e19 0x230a446c88d0b0d 0x119c30f4c87971e) (w 0x53409088c29913 0xec61d886c09917 0x1b0623484670c55 0x322252cc43714b1))) (q (q (w 0x15dc5dd4c8988d2 0x6845494c8d8ada 0x1cbe068872e9527 0x172a569cad30521) (w 0x168a647c2ad0552 0x24622c1c54d0b06 0x2afc5a54919823e 0x167c24a4b4b900e)) (q (w 0x1f40a64c918a9e 0x325603e822a9927 0x226a64bc6730a1d 0x14ac3864c99811e) (w 0x1a4634885648e1b 0x285264dc9bb1269 0x18ec1f14c9d8242 0x22de0aa88b6993f))))) (q (q (q (q (w 0x32865f181ff172d 0x14ac28b8c9718d9 0x27c64f885e89947 0x252652c3c30945) (w 0x3740a4405d80ba 0x11ac1d68880812b 0x20c64341498e36 0x6141494c878112)) (q (w 0xbbc3a34ca781a2 0xbbc16287469953 0x32ae59a83010606 0x89a656c1c10e8d) (w 0x2f3c6544caf830a 0x25e2658c3011412 0xc0465583030d0a 0x90411d87469967))) (q (q (w 0x3242655ccab166a 0x1afc1db86831196 0xd423c87fb18da 0xbb46544c918b72) (w 0xa340fd8cae9953 0xc0418182a512f2 0x32de643814c996b 0x300c6304cb98236)) (q (w 0x32ee3fd84791012 0x267265ec68318d9 0x200a65fc0c91732 0x330612488050a56) (w 0x1fec1db846b1101 0x32da661c5b908f2 0x2ce247bcb8911ee 0x1f0c65f4cb78586)))) (q (q (q (w 0x23c4b74cbf8e8e 0xb9443e88f70fce 0x16e459a871b1972 0xebc4748b0c91ef) (w 0x23c5cc87e70252 0x25be36a88050f86 0x25bc0a7889b0b31 0x32fc38d82e51006)) (q (w 0x201c1308cc111ee 0x91c11d88050e8e 0x1e3c11782490482 0x321c65945998f52) (w 0x1f9c29a880291ef 0x1a14656496f811e 0xc0c504896f0456 0x32ea4b7c5990602))) (q (q (w 0x4ea643c7fb075a 0x52c03380b908ee 0x47c6438067943a 0x22436a87e71186) (w 0x164115807d011e 0x32a417781c1058e 0x321e1808303006a 0x46c40188e91865)) (q (w 0x2e2c5f182d7100a 0x8244b688d91212 0x32d4178860703f6 0x201c47b8261190e) (w 0xc041818a0905ba 0x1e3c01a859912de 0x19c3fd496f8f52 0x1b544618159023e))))))) (q (q (q (q (q (q (w 0x164115807d0112 0x32a417781c1058e 0x19e37c83010606 0x54c342807d0da9) (w 0x1be4033871b05e2 0x16641808a0911ee 0xee4525406792de 0x23de2328a988b33)) (q (w 0x265a4b7ca4b093d 0xa0c08a8111004a 0xac5a04a9984fa 0x32b60e88cae990f) (w 0x12a22bcc3e90af1 0x8a2659c52b0a5a 0x13ec5d74cb580d6 0x32e6227849e89f7))) (q (q (w 0x300c43f4cbb8bce 0xd43334cbf88f2 0x12842288bd68ccf 0xb0c17f4cc1893e) (w 0x202a663c747198b 0x14dc401406780ce 0x2672665c7731993 0x333e10c8ccd80d6)) (q (w 0xca2668c51d09c9 0xe0e2ac895b0706 0x2842255c4ab17cd 0x2cfc2ae495b88e6) (w 0x84e4c28212967f 0xa3615681870519 0x28324c2c47513dd 0x74c0eb818d030e)))) (q (q (q (w 0x1cf6035873c99a7 0x36a182c2e50609 0x177410a8a6d031a 0xbfc2e4822f054a) (w 0xb5416e82e30602 0x17fc53088d9169e 0x200a06dc0350bd2 0x1ff405a80db03b2)) (q (w 0x17a4307828d0e8a 0x9843fd85bb08f2 0x131425440db806a 0xbfc2e482a50bde) (w 0x7640e982dd05c2 0x186406d8a690cce 0x1a5c5a58567051a 0x21dc46c898f0c1e))) (q (q (w 0x9846648a610bd2 0x1ff44048807157e 0x1dcc3c780350e8a 0x16ec23c87a900ce) (w 0x331a06dc80b0ff6 0x1316128824d1952 0x9441268b8d15e1 0x1454402893717c6)) (q (w 0x16942d38c330ad6 0x333444b45679002 0x14dc0ec89d48bbb 0x131465849d5806a) (w 0x11e44ea8802898b 0x201c13087fb0b76 0x1b540ac8c90969f 0x14c43a386f90496))))) (q (q (q (q (w 0x8bc16182c9058e 0x131418082ff100a 0x2d3c16e82e50e36 0x1e3c3d487fb01b6) (w 0x36e40580670ee6 0x53c18180d111dd 0x86c10a806b045e 0x534035821291df)) (q (w 0xd408d82d1059e 0xb3e091814a8427 0x17e446a829101a2 0x2342168c18f199e) (w 0x46c16c4b4f93de 0x1ac303814d11b2 0x76401a821b11de 0x2e364f784a291df))) (q (q (w 0x201436a82370b99 0x27bc1d183c70792 0x159c232849f0942 0x185c30886830d52) (w 0x159e3b987c30ffe 0x1284251847f13dd 0x199c56e82929923 0x17dc2fc88d911aa)) (q (w 0x17242f784a89963 0x16242288964998f 0x128440284251422 0x168c2328517093e) (w 0x184443686a906f2 0x1ffc0ec82d50c2a 0x16dc13080350f86 0x202c3c788071006)))) (q (q (q (w 0xb42308c809157e 0x2012168c0350a76 0x172c23e84e91422 0x109432f849f0946) (w 0x16242c381d90952 0x263c34b82db1696 0x84c303860511b2 0x1d143ff87fd1236)) (q (w 0xb8c13080350f86 0xc0411782d105c2 0xb7455c82e50e36 0x202c40385b7157e) (w 0x161c1a889168427 0x263c34b8a610b12 0x2b7453442db8d6e 0x12a429b81d914da))) (q (q (w 0x98401a82db1696 0x2afc40585b7100e 0x229439e892685b7 0x182c25488e703b2) (w 0xb3c068828f12ee 0x172c32f866d05b6 0x8bc1688213030e 0xb8455c83010e36)) (q (w 0x184416e82e505c6 0x1d143fe8809157e 0x201c130880b006a 0xd465842138f1e) (w 0x23bc40142d184c2 0x201c0c782d185a2 0x1ea43b98ccb0f1e 0x159c16a42db80ce)))))) (q (q (q (q (q (w 0x202c01a880303b2 0xb6c3c7880704c2 0x19c3b980db0426 0x12b4269447d8f52) (w 0x61423e85b9126e 0x202c16d880105a2 0x84c665878f100e 0x19c06d87a90ee6)) (q (w 0xe8c2ee880285a3 0x8bc2628c91100a 0xb7417283010e36 0x202c06d821305a2) (w 0x1ea401a87c30ffe 0x15a2033c0670ee6 0x1a4c25485650af2 0x36e2e485cb0bde))) (q (q (w 0x1592109c0b307c1 0x19740b784a90ae2 0xb6e117821885a3 0x12821f0c22f05f9) (w 0xfcc1c1447d87a6 0x131612688048707 0x13522b3c3c10ab5 0x76416a4579895a)) (q (w 0x1645ec816a8bbb 0x17be0cf8b65053a 0x15f2303c4a71945 0x89a305cbdb04f6) (w 0x19e42924611918a 0x9dc13e829c8cbf 0x1ae45e88bf28cf3 0x13fe27f83288d27)))) (q (q (q (w 0xf261e489ef093d 0x128a39ec96318f5 0x12823a2c4a1130a 0x184c16c43c98792) (w 0x2a2309c1d9114a 0xf3c32440a9821a 0x5e454c829a821b 0x32043a3477384ee)) (q (w 0x19c15a82b91952 0xc0c1278ca88ffb 0x2a223fec7fd05fe 0x231615e84f10492) (w 0x228e45189571065 0x23be41f85350fe9 0x1fda0fec1fd0281 0x124c24a842b075a))) (q (q (w 0xc241868416922f 0x2360468bd2924f 0x2f8a49bc32f137d 0x1b8a4b2c2090402) (w 0x245e48b84930856 0x25de29a852b0fe5 0x2a6639589cb09c5 0x11ac427898b09c5)) (q (w 0x102271c9171532 0xeac36f436786ce 0x1fba48bcba50da6 0x207254cc53d0a76) (w 0x1f343f68a910a72 0x2ae625c83210976 0x2b761db85311101 0x124c1db842b108d))))) (q (q (q (q (w 0x9945464b4b892a 0x17c42ca426588d6 0x2e962dc88148be3 0x302e0c1800d1815) (w 0x23ee29d818f11f5 0x222a658c1bf15e1 0x2df2664c18f065e 0x14c43f94b7d9052)) (q (w 0x234c6414ccb8a7a 0x66c58e48d3831e 0x33562788596999f 0x335e189831109a1) (w 0x3196003801118c9 0x2a5a4d8c9b11081 0x98443e4cd994fa 0x3376070874299b7))) (q (q (w 0x1332265c18f0995 0x4c30e44cd865e 0x145c3f94cdf801e 0x216c09d4ce18fe2) (w 0x1c008862699c7 0x443124ce5801a 0x2382673c00d000e 0x33a63ac88230fae)) (q (w 0x2e5a675c1210c5d 0x1882676c5570412 0x8242ab4cef87b6 0x7e60fc8c0a99e3) (w 0x202a679c18f0375 0x1ee20a4c6d50292 0x33d63d887b51312 0x33de2e085bb1091)))) (q (q (q (w 0x33e63da81d91079 0x225a67dc2370dc9 0x1fa436b86a500e2 0x5e40be825499fb) (w 0x1a3634687b484ab 0x2f9a628cc511899 0x14c43124cff894e 0x340e1db88829a03)) (q (w 0x20d2673c82519cd 0x10ec3fb4d05865e 0x346334d078dee 0x342621d87b898cf) (w 0xeb4371843b0d85 0x341e24984951a0e 0x342e37c81590da9 0x1b12632c6d918c9))) (q (q (w 0x317e62f86e702b2 0x3436384843b109d 0x1caa684cd090de1 0x11ac3934d0f88d6) (w 0x10b44054d119092 0x94c6734d138e12 0x343c4274d158496 0x345e1278bce9a1f)) (q (w 0x1c62467c2b9119d 0x2df268cc6f702aa 0x19e458e4d1b947e 0x202455f85a49a3b) (w 0xfec0664abf9016 0x2b8a68fc139027e 0x92c17d4d218e6a 0x34964ae8a409a47)))))))) (q (q (q (q (q (q (q (w 0x2d8a693c5371085 0x34a615084230066 0x348a695c3ab1105 0x16342684d2385de) (w 0x33c417e458d8836 0xbb460f4d2d849a 0x224260fcd2305fe 0x118a68dc7671a36)) (q (w 0x1dc458c4d2f824e 0xeb43704d31857a 0x28fc4224d338fea 0x7644214d359092) (w 0x181c4234d378f76 0x212c41c88411362 0x304a303c7b9109e 0x182269cc2750346))) (q (q (w 0x2b5613a89b715aa 0x33fa667c179199d 0x1b8437286cd0a2e 0xbf267fc6dd0dbe) (w 0x12ec26842db85b6 0x34d669a88469a77 0x221c36f8bc910e9 0xae46674d3d8dc6)) (q (w 0x60c00383ba9a7f 0x21dc4bd43bb801a 0x1b326a0c4dd12f7 0x1ee43d887b510e6) (w 0x350e26e87ee90e7 0x94427ac4f5172d 0xbbc6734d4582ee 0xbbc5ce4d47966a)))) (q (q (q (w 0x59c6384d49966a 0x60c57180070022 0x2b8e59a82ef001a 0x352e01884191465) (w 0x210436e89430e49 0x14dc69387b3107e 0x256457182fe9287 0x336666c854e95c7)) (q (w 0x3362693c4f117f1 0xa1455a4cd98a62 0x2b743714d4d84aa 0x2dda56ec8471a1e) (w 0x224e11b853b1126 0x2c6457181c913c1 0x15f458e4ae3966a 0x9dc5444d4f92b2))) (q (q (w 0xedc11b8a969aa3 0x277c58e4d5389ba 0x145c5f049df9512 0x355637286dd0dbe) (w 0x211441e868100bd 0x2f1e28b8bc69aaf 0x20dc419856d16c1 0x25aa5b0c8351076)) (q (w 0x145c532496b846e 0x138c0a487e69ab3 0x33920a4c8770c9a 0xedc68844e38e42) (w 0x1a5c52088831a7a 0x330c405472190ee 0x10ac36a88050e36 0x1f9e2bf84870e42))))) (q (q (q (q (w 0xbfa443c8870b99 0x34a25d9cb391766 0x5dc4d64cc381ea 0x76402285e8935b) (w 0xbbc1178b9d0a6e 0xbfc181803505ba 0x2ece5e68b391766 0x34c41fa841908b9)) (q (w 0x13c45a48af51602 0x242a1fac4ad1a4e 0xe741cc80850622 0xe8c2328b2f15eb) (w 0x250c0a488831482 0x2ecc62f8af31806 0x52624383f51a7e 0xb6e2ff827705b5))) (q (q (w 0x341c005865904d2 0x2c06035820d0122 0x2c13482db0bd1 0x1ac5298c790122) (w 0x24840c28c1102a2 0x52407a829f0542 0x40a0a4caf3041a 0x1ac097815101a2)) (q (w 0xed460880970132 0x136c0d884d30076 0xbf42c2866d045e 0x176c2f0886d0b96) (w 0xacc15882dd05d2 0x88458f86590ca2 0x3424235856d14b6 0x1b3438987b70f72)))) (q (q (q (w 0x1cdc3d687a50f76 0xfd40a480350de2 0x34fc2568bb318be 0x14fc24384c115e6) (w 0xc0c12889de812f 0x11ac4e540999672 0x3c457a41039316 0x40c441412f95aa)) (q (w 0x1c449841499482 0x1b343d887a90f4e 0x4bc6618149006a 0x2aa42c984250aa6) (w 0xbf413d8a3b1886 0x26ac4d789df04ee 0x2eb2159c20d0132 0x341c16dcd0d08d6))) (q (q (w 0x21dc3268c5f0292 0x220416d88828293 0x317c0a4812f0746 0x15b43488a5a825f) (w 0x1edc3dc84a708d6 0x1eec3d987b10e26 0xacc09780350de2 0x26bc12b89df1476)) (q (w 0x83404c8c5f1356 0x201204bc0971886 0x1c9a04cc703085a 0x200a097c6c5076e) (w 0x4844864149982e 0x1bc421687a88567 0x220c531812e85b7 0x1b946818848876b)))))) (q (q (q (q (q (w 0x10b438d43f5876a 0x312456d45e18dce 0x25c1068b390606 0x26ac12a8c228cdb) (w 0x35342c946919a9e 0x342413249319632 0x1e8c3d687370f72 0x2a5c26d8931006a)) (q (w 0x8dc54686530d06 0x1edc3da846b076e 0xd43dd86cd0e26 0x25ac3934653841a) (w 0x2574531498b8d8a 0x25ac42449cb841a 0x262c4e5896b8dca 0x1b524c5c20d12ba))) (q (q (w 0x12541db86c3085a 0xb942d286b31196 0x344c04c85e108d6 0x2c74267858d05b6) (w 0x10942ca856b1a9a 0x83449884db1316 0x19b432984ad18be 0x11ac0974099812e)) (q (w 0x317c4ae8d251106 0xedc630412f841a 0x4bc372884f1092 0x4be106895d18be) (w 0x61419e8b011889 0xa7c15089210842 0x2eb4601846b01ea 0x26409784251a1a)))) (q (q (q (w 0x257462f848715e6 0x83404b866d0ca6 0x19cc6a98cfe8133 0x16d4434886b0d06) (w 0x26434887210c0e 0x19b462f865312ba 0x25e243820d012e 0x53c0908af91215)) (q (w 0x30e44b540998296 0x4be106885f1092 0x2f3407a89210131 0x1a0418286de8133) (w 0x14c442487b50e4e 0x27e2182cadd07ea 0x2b2a1fac90b0346 0x2c54485449581e2))) (q (q (w 0x345c59c81828b1b 0x307c26a46539a46 0x161430e84db199e 0x194c314856d17e6) (w 0xc4421686bb10da 0x188c04c890b0ffa 0x195c2f6862502da 0x125464e8739006a)) (q (w 0x236c3758531179a 0x17b45e68c9d0c4a 0x163226ac097092a 0x3d427b845d0636) (w 0x2e444d585950b26 0x92c1788277050a 0x130c24a81af0606 0x14c423586b888bb))))) (q (q (q (q (w 0x236c3138629006a 0x163631187390c4a 0xc0c16e8253162a 0x1174261849505fe) (w 0x834243809709aa 0x189c172858c812f 0x53a22ec73911b6 0x45226acbc301ea)) (q (w 0x9e418b831b08b6 0x2be4485809904d2 0x52c0a78057053e 0x2665718bcd01c6) (w 0xc5c667804111f9 0x242c4db826904f2 0x15c261829f15f2 0x9e6071814b029e))) (q (q (w 0xbfc181877311b9 0x21f222dc0e30132 0x189c12b853d05ca 0xa7c39c88db0e86) (w 0x53c02b811b0986 0x30d403f80990296 0x25c071814f08b6 0x21cc3784097890e)) (q (w 0x95e07882ce8133 0x121c60183b5025d 0x4be106885f18be 0xed61268cf10601) (w 0x15c048856f123d 0x140d38b9e8b1b 0x2ac1b080428ca7 0xd44bd4043814e)))) (q (q (q (w 0x236c01a8a3e8cdb 0x1a4631186290e72 0x343c1d18a4d0b15 0x21dc52088830d2e) (w 0x1c4c2b682208d67 0x1bc43dd87b70f72 0x14dc3174221806a 0xa5c49a80850d22)) (q (w 0x2674091814b095a 0x1c865e68af3054a 0x1c823fec2ef1279 0x4840a547219806) (w 0x1c841ff80f51a72 0x1c8615e82bb179a 0x250c68d824d0d65 0xae415a84871806))) (q (q (w 0xaec15e8c5f0442 0x53a359c097054a 0x163607a814b0b1a 0x25c24387210d65) (w 0x21ce1068af30b1a 0x346a498cd010d21 0x332c1778b85006a 0x53402880851a3e)) (q (w 0x250e5e689310242 0x250c62f82210609 0x2bcc2c68c0310e6 0xad41528487041a) (w 0x25c15c82bd0576 0x14ec40e8c66860b 0xbd401a843b10fe 0x1ff44de8b851122))))))) (q (q (q (q (q (q (w 0xaec15a82a5179a 0x25c15e83050572 0x26dc0a746b38d66 0x194e07a865310e7) (w 0xd409782571285 0x194c60186b30132 0xa94243820d060a 0xae415e82bb056a)) (q (w 0x252c0b94099812e 0x24b2097c0eb052e 0x121c6018c7912f6 0xd45d5822084af) (w 0xc165ae84d48443 0x4bc0a5822104ae 0x136c021807500fe 0x1c844bc83b5040e))) (q (q (w 0xaf415d82a5090e 0x2bdc24a80970572 0x1872097c09904a6 0x2f3464e86910a76) (w 0x2ffc4bc4257892a 0x4bc3298c0304ae 0x121c1068af704a6 0xae415e82bb054a)) (q (w 0x300a097c099012e 0x12545e6894309aa 0x34542988d1a84af 0x53402980430496) (w 0x300c4cd845d00ea 0x4bc12b8221092a 0x121c15a82b90132 0x25c15282bb057a)))) (q (q (q (w 0x1b82021c099060a 0x8c050405398ae 0x26607288f4812f 0xb5a050c24f1a29) (w 0xd416c412f806a 0xb5601a82d484af 0x2aba16bc32109e5 0xd445242d9801e)) (q (w 0x117640e877e860b 0xd4a279c4851905 0xd443b43538632 0x1ace15b87708d23) (w 0x322390c53d16b1 0xc5c06740c982fa 0x13e60bc84f8819f 0xec23b8c2c516fd))) (q (q (w 0x120c52c43b18b72 0x1dfe27e88c48907 0x184a452c5bd17c1 0x14e449b4613806a) (w 0x23d65c18954918b 0x772496c32115f9 0xd444b41dd82c2 0x24de0b28c8c912f)) (q (w 0x13ea3b9c27d0ee5 0x58c66944fb863e 0x23ee17b88fa9287 0x197a265c5390995) (w 0xd4534465f896a 0x3a62d880e892ab 0x17424b5c03518ed 0x58c50645d185ee))))) (q (q (q (q (w 0x262e01a89f082c7 0x3322240c4811695 0xaf458c49ab890a 0x27c60bb8ba29397) (w 0x32122bec9590af9 0x25643054a0d8a6a 0x234e29c88d28c17 0x355251dc03519f9)) (q (w 0x16dc66c495792ae 0x29662d98c50949b 0x2a2a16cc01305b1 0xc840674a5b8a5a) (w 0x29a601a8b9a819f 0xa32241c5bf0905 0x14b4452428d85ee 0x177601a85dc914b))) (q (q (w 0x24da496c35d1259 0xc5c27d4937896e 0x25ae621896a89f7 0xe0a386c5b90e19) (w 0xbdc4d543839706 0x234e17b88d29357 0x1fcc3f78bc510e9 0x211c6ab88349517)) (q (w 0x201434089f4951b 0x1baa54bc703108e 0x302a557c62702aa 0x5643784add83fe) (w 0x93c6004ae38d9a 0x26dc15c84c295fb 0x26de07a814f0ca6 0x15c2618af9123d)))) (q (q (q (w 0x247e07a814b029e 0x168a580c5171025 0x2424236858514fa 0x298435c82b110da) (w 0xd41728a3f0d76 0x34b45cb4b198ada 0x161402284db045e 0x28fc2f48697054a)) (q (w 0x204c4b081d910ee 0x10c40d856d041a 0x18cc2794b1f806a 0x83c264463396ee) (w 0x258c43b84a70a1e 0x145c452867d10c2 0xaec22d420f8a62 0xd45f98c0308b7))) (q (q (w 0x205c40d856d0f56 0xfd25a5c8151032 0x333c56d4b598986 0x15b465f82a516ff) (w 0x14c440c88171036 0x8345a58811102a 0x2d2e02187ab006a 0x8345a582bb04f1)) (q (w 0x1a2c03a874a84f3 0x1d2a5a5c495029a 0x26945a54b91993a 0xb7458f49a5892a) (w 0x2c7e02187ab05fe 0x2c7c1528961147d 0x1eac01a845b1806 0x205c40d89a504f2)))))) (q (q (q (q (q (w 0x9e6021820d1032 0x117a107c4dd041d 0xf6422dc4a3153e 0x1d3c0b849a5943a) (w 0x289422f83f70636 0x83c4014a9f893e 0x2c7e4058801100a 0xa6c0788477153d)) (q (w 0x6fc1788bcd04d2 0xc0c56d820104aa 0x83413c8ae905fe 0x267e4cf80b68537) (w 0x1ae454fcbd1147d 0x1a34180803505ba 0x1a4434b4b4b845e 0x19b25cdc7b5152e))) (q (q (w 0x1c243dd8c39085e 0x1ec410787b28cdb 0x1c0458285cc841f 0x21fc3418425085e) (w 0x15b4107803518da 0x83442f8b1f0cda 0x83c5a58cfa841f 0x83442f8b9b0c0e)) (q (w 0x19b65f887a8841f 0x1a6e35c80350d36 0x83413c8ae9041d 0x25ea107c29b054a) (w 0x211421780350eee 0x1c14403884b0f6e 0x217c14d82a5041e 0x83e106827915d2)))) (q (q (q (w 0xae40a5829706dd 0xa6e5fe8930852f 0x2bcc57482970256 0x24c61068b7f054a) (w 0xa5c498812b1185 0x8345bf8af31336 0x83e13c820f095a 0x25140a7809f0605)) (q (w 0x2d6204fc0e30576 0x2ce41788183193a 0x2c645f986270c3a 0xc1c2b68531006a) (w 0x236c39c8bfd02ba 0x230c37586290c4a 0x80458a899b0c46 0x2bf424a82ff0606))) (q (q (w 0x57613c820f013e 0x1d1c01a842f10fd 0x2e144de82f51122 0x266c14d88c28307) (w 0x5741528495162a 0x57613c820f013e 0x53c011809f0081 0x233c07180cf128a)) (q (w 0x3c457c814e813f 0xa5e26d8556841f 0x117c1fb874f0121 0x128424f8a250782) (w 0x2bd214dc99d08ee 0x293a183c99b0782 0x128c250845b06c6 0x4ac4f249318302))))) (q (q (q (q (w 0x1e9439c89e59422 0xc6c4fb817495d3 0x1f7218dc49f08be 0x1f843df853d0d72) (w 0x11942398a110fca 0xf3457480350636 0xbc40c083071262 0xb7410082530536)) (q (w 0x83417f8303041e 0x2e7214dc99b013e 0x116a183c1830a6e 0x24c6251855d06c6) (w 0x162a34dca9f0d35 0x1c24405842f052e 0x279431442978d36 0x21dc34b82970fc2))) (q (q (w 0xa5e4988ae9006a 0x1a6e0788af310e5 0xa5c3ee89e50c45 0xf0434d8c791262) (w 0xc0416e82091262 0xad4183817f049a 0x27c4cd829b054a 0x83413c815d119e)) (q (w 0x25ec51f8c3882bb 0xa9415c818284f3 0xa6e52584a2852f 0xc1e24f84510bcd) (w 0xd42f48b6f0089 0x10c40a85310f56 0xaf4181822f05ba 0x272a022c15d035e)))) (q (q (q (w 0x307a34dc1790392 0xbc458e80070022 0x2f5c0308a0a9263 0x25643d287391652) (w 0xaf42ca844f10c6 0x5343ea8c1080c3 0x239c0ec821900d6 0x18401a85b511d6)) (q (w 0x614022822f0986 0x164c33c84f70346 0x24c413b8a89050a 0x6bc4ac820115b6) (w 0x83415e83030d36 0x2804665406182ba 0x2a242c984cf00c2 0x24c413b82850cf2))) (q (q (w 0x2564106804515b6 0xc0c34d81af0402 0x164a022c15d057a 0xaf413b82850efe) (w 0x272c27889de80c3 0xc0c34d804500c2 0x8340ae82bd035e 0x57628b88a4808b)) (q (w 0x192c45684b11775 0x13ca258c51718f6 0xebc44b477f875e 0x1c41d78632915b) (w 0x1b343d887a709ba 0x18ce3d487b90f6a 0xd96251836514a1 0x21be452886f10e9))))))))) (q (q (q (q (q (q (q (q (w 0x1952498c98110e9 0x21043718481076e 0x2064404884f108e 0x145c2b6886e8903) (w 0x205440988110cab 0xdba437c81b102e 0x10ac3d54981833e 0x14e43f949cb8f52)) (q (w 0x229242ac855106a 0x19be25385170cde 0x279637f87050e12 0x202c403866f1001) (w 0x1dda337c9e5085e 0x1bfa13cc97b04f2 0x19524f2c801085e 0x1edc3da87b1085e))) (q (q (w 0x1ecc37887a90f76 0x20ec1728b608cab 0x1c143ba870894a3 0xb9455f47758dce) (w 0x1dd4217880b0e36 0x15441d1849b08ca 0x137443b867d0d52 0x2a7e21280350a5a)) (q (w 0x1eac36682650e25 0x1ed43d687a30e6e 0x99601a87bb0f6e 0x1bec38e8b190f55) (w 0x1d2440d8817102a 0x228c13287e70f8a 0x15b449842659806 0x1ed43d8851717e2)))) (q (q (q (w 0x1ecc3d487bb0f6e 0x67c4a585ee8f53 0xd411087aa8fcf 0x24c64bf88f48443) (w 0x21ec0c1852d19cd 0x8ec12082a5056a 0x99462f886e8307 0x55424042659806)) (q (w 0x2064687872b0e0e 0x996123822f04ca 0x12e41a7890f008d 0x11e11d82411302) (w 0xbc4240c0e30ee5 0x99415d82ff0ee7 0x996123823b008e 0x213c4208d0f13c5))) (q (q (w 0x34d435482791032 0x88416e88a310ee 0x67c11342219806 0xa9415d81fb0442) (w 0x2824180830305e2 0xd45f9422184ca 0x339c44882f508ba 0x60c17f82ed170a)) (q (w 0x8ec12082211806 0x10ac5f94265808e 0x224417a845d006a 0x2cd46a38b8518b6) (w 0x11c1328ae51956 0x99611082410476 0x21be296881d1725 0xb3414b8ce71302))))) (q (q (q (q (w 0xc0c17782bb0572 0x8841328a090602 0x2c92110c045036a 0x2a2c22d84a306ae) (w 0x137456c8b770746 0x1392132c6970cfa 0x1614237846d0a3e 0x20f434083790b46)) (q (w 0x1d643eb88490e4e 0x1a5c4518265108a 0xde2132c6a916c2 0x127c422884908ca) (w 0x255c1328425153e 0x21dc33e86a916c2 0xb744518655006a 0x9ac123822f0442))) (q (q (w 0x60c17f823b05e2 0x9960228c4d008e 0x83c3148b9915c1 0xbc413287e11336) (w 0x11c0c182ff0476 0x2dd2107c045189a 0x339c44882f5006a 0x32a45c2845d137a)) (q (w 0x60c17f820f05da 0x3134023823b0482 0x45c08c4183808a 0x91c3b941178946) (w 0x83e15d82ff0476 0x2df429680350d25 0x24445c2845d05ea 0x88410782ed1a8e)))) (q (q (q (w 0x3134023823b0482 0xaec17f82dd008a 0x1204448420f8306 0x60c15d82ff041e) (w 0x313412082470476 0xd43d44183808a 0x99613c8d34841f 0x10bc3ba42799146)) (q (w 0x2a5a166cabf17e2 0x1abc43b886d0a5a 0x127c23282cd0d52 0xb741078279084a) (w 0x2154047868484f3 0x20ec41b89e5147e 0xb74178820f04f2 0xa5c4378ce6841f))) (q (q (w 0x1a1213cc2b90576 0x28742508a2517ee 0x1aa44208c3308ca 0x1ee4296803510ee) (w 0x83c42788471072 0x3134110827905de 0xc0416e8a09008a 0x60c18182bb054a)) (q (w 0x83c2568980841f 0x31340c183030572 0x282462a4183808a 0x83e4678c4d0492) (w 0x313410481fb0c21 0x83c0bf824d0602 0x3502022c0450306 0x2a6c2a541838a5a)))))) (q (q (q (q (q (w 0x242434182dd1866 0x8bc34c869f0602 0x137428b88b30b16 0x9e617789028443) (w 0x223214bc8511029 0x206440d856d10ce 0x1b6a166c817102a 0x339a1abc835046e)) (q (w 0x8bc22e8b9d02ba 0x31a20aec23b0482 0x339c17a858709ba 0x339c65e815c85eb) (w 0x8344518b851222 0x1c8a0aec23b0482 0x11222ec7b114a2 0x5743294481923e))) (q (q (w 0x120415c82b5008a 0x574457860682bb 0xdcc30f415d8902 0x10f40ec816f0a22) (w 0x20fc3db864b0a96 0x15b42bb8bc70e0a 0x23821b9c3ef096e 0x143c26485190312)) (q (w 0x34dc2b884a7087a 0xdcc42688430e12 0x21642c384b707de 0x2f9a1b9c4dd10ae) (w 0x129c21a825b19a2 0x1c0c54687b50b0e 0x1f5c4248681107a 0x11741b988450eb2)))) (q (q (q (w 0x109417a81e9160e 0x1aa44e8898f0b9e 0x994166867d0d2e 0x232443b8a610d76) (w 0x228c0228c4d0086 0xae415d82b5054a 0x13c0ee43738902 0x143428788a5035a)) (q (w 0x21844b186830992 0x264c34b869f04de 0x129c5ca81e919ea 0x2e142b684dd0a2e) (w 0x1ed43d687b30f62 0x228c01a87bb0f6e 0xe8c25182cc835b 0x2f1c382854b0876))) (q (q (w 0x994212867d0ada 0x228c43b86970b0e 0xcac07a842083bb 0x213442184a714b6) (w 0xaec02284dd03ba 0x99421286bb0b9e 0xae41b9820d035a 0x120415288a3056a)) (q (w 0x21a4583845c83bb 0x109445188770d52 0x14742378a64859b 0x96c58384e50e4e) (w 0x1ed44358587086a 0x1a0441e8703151a 0x21143ac87d71092 0xbd40f482cd03ba))))) (q (q (q (q (w 0x99434b898f084a 0x8340d6887714c2 0xad415288a306e6 0x6b624082b90576) (w 0xbac1f8857311c1 0x776172895f0b46 0x137c0ee87530e55 0x20ac3ef876109c2)) (q (w 0x1aa40f484a70a2e 0x77663686730d22 0x7440ee8caf0991 0x129c44486730a1e) (w 0x181c4488c6d0a2e 0x211c41c87b91082 0x5740d6884b109e 0x228c24082b50572))) (q (q (w 0x6b611b88ac82bb 0x52c2c6812909a9 0x5740eecaf301ea 0x7ec4bc42cd808a) (w 0x11c1818301044e 0x11e0ae82cd033e 0x4840a7876d1825 0xffc07a8bcd0296)) (q (w 0x1eac51d881282bb 0x11c0ae8044859b 0xae412085ee808f 0xbd608d846282bb) (w 0x1121b9c2b51671 0xb5c19443ef936e 0xfba21ac47308ea 0x26b2022c04503ba)))) (q (q (q (w 0x1fba0eec1790572 0xf4410743ef8a6a 0x9241068c0511ea 0x2e4a1e8c047008a) (w 0x5742f782b5176e 0xf440cf82271296 0x11c02282491706 0xb740e882d4808b)) (q (w 0x5765ef8226808f 0xc0a1e8c9cb0f71 0xcac541443d8482 0x1326608814c8903) (w 0x347a043c0870b89 0x18e0b98063024e 0x2daa093c3ab09e5 0x265c08844d596da))) (q (q (w 0x327431444e1822a 0xfbe1f788328ae3 0xfbc29985390fe1 0x163602b85c487df) (w 0x33ba2f7c0bb0225 0x276423c460787be 0x9d40ce88728c23 0x676078800515e6)) (q (w 0x16bc20084050cc5 0x1a044c88a8c84eb 0x30c432b44018b56 0x135604784d4880b) (w 0x6744e984850e85 0x1df4480800c8c97 0x296c2408584801b 0x1aa4357886110da))))))) (q (q (q (q (q (q (w 0x2dc26e84a70b56 0x208441882f3105a 0x120640e88251052 0x29ca329c445097d) (w 0x21d434f86ab0d06 0x145c2d785ab084a 0x4c312465589ba 0xc4420d4663801e)) (q (w 0x145c4ba85628d03 0x1fda2b1c5af0b56 0x1952349c809090a 0x18bc30e86230ada) (w 0x195646d86250c52 0x22141d1840b0ac5 0x1374253849b04ea 0x187431186550ada))) (q (q (w 0x189446186290c5e 0x1712205c47911b6 0x2cbc2058563810a 0x9d4356440b833a) (w 0x145c2d084dd094e 0x18bc30e86230ada 0x236c31288c30c52 0x1714042868b0b56)) (q (w 0x674205846508c2 0x288213ac19d1366 0x9d40ce840b93ee 0x266c5708a208cab) (w 0x2a2a356c275033a 0x16ac337845d0546 0x1a4c5148a2f0b5e 0x17d4484886d0cfa)))) (q (q (q (w 0x76418285f70bf2 0x18cc3048a2901c6 0x1ac0418a2d046e 0x285423b8a2b0d5a) (w 0x266c51086550256 0x67423c85ab145e 0x67413a8c1b04ea 0x195c4ff8b5084eb)) (q (w 0x6742b18275033a 0x276c39e86a88547 0x129c39c85c512be 0x187431186270a2e) (w 0x16ac46d86250c5e 0x158c23c847708ca 0xa8e4cd819d0546 0x111451b80ef1825))) (q (q (w 0x11e415183ff01ea 0xf62077c275033a 0x27bc25182a3925a 0x3c0958a15182a) (w 0x266c50f84791442 0x306c0778275033a 0x1a72077c19d01de 0x22e213ac2050976)) (q (w 0x3bc23c83c10d56 0x12f42aa430581ee 0xd8c13a445d8976 0x11e42508475149e) (w 0x2cbc5104563943e 0x17d625084788b8b 0x52c4cd800f0c95 0x11542fa84610ce2))))) (q (q (q (q (w 0x287c23c80ef0ac6 0x158e23c84a3060a 0x17e600780131441 0x1712205c99b0815) (w 0x11cc4fb847908e6 0x287c2fc85631422 0xc1423c80ef033a 0x3bc0ce8c1a81df)) (q (w 0x34ec39840ef860a 0xce434588f2860b 0xe741cc80850622 0x11d4077819d08c2) (w 0xce62fa847908e6 0xc122b1c0850739 0x3bc25684a31466 0x171623c819d0672))) (q (q (w 0x171422a84f717f1 0x17d423a84730652 0x17e450f80ef08f2 0x12822e2c19d0672) (w 0x287c2fc85c5086a 0x3bc0ce84790672 0x22642e6433981ee 0x102a2e2c5af0b66)) (q (w 0x11e2205c0f7033a 0xd5461e4609893e 0x11d4239832906be 0x11e450f85f90816) (w 0x3dc19c80ef033a 0x17e64fb88f28817 0x132414e8be509a5 0x223c18d839704d2)))) (q (q (q (w 0x17e41938451089e 0x3bc1e080f7033a 0x12b420583b9077a 0x3de23c83391336) (w 0x61411b81d90b89 0x1dbc3ea87a5002a 0x252c5b687e50cc6 0x6744cd80f7001e)) (q (w 0x11e41e183c10746 0x127c077840b0672 0x21447940ef88f2 0x266c230814d13fe) (w 0xef40ce80ef08e6 0x11e419c840b0772 0x3de05e846281df 0x3440cec2a514d1))) (q (q (w 0x20b43f0832884d3 0xcda18dc4450886 0x10945258589055e 0x6b219cc4790b56) (w 0x3cc56541ad80e2 0x171608f87568817 0x17e60778c2d0f19 0x1f543f2822119bd)) (q (w 0x9d424086710cc6 0x344079841910f2 0x16ac23084ad0296 0x119421285af0b66) (w 0xc6c2238337055e 0x9d623c843f08ea 0xcde5fa85f50bf2 0x1fe220ccb5d0cad)))))) (q (q (q (q (q (w 0x27cc2504461890a 0x17d650f8a270903 0x1bda19bc479066e 0x3b420f4633885e) (w 0x11e433884a08c97 0x19565fa833710ba 0x19543ca82750941 0x9d6077847917ea)) (q (w 0x117c5c789dd0809 0xcdc5fa8655064e 0x5c41b7427584ea 0x25a40b6896902ce) (w 0x11e42218bf482cf 0x1184405433784ea 0x201c24287f4880b 0xc5c19c85f888c3))) (q (q (w 0x28a219cc321063a 0x14542aa8a2f016e 0xce434c89090b42 0xd8c23284610ada) (w 0x11e42d58bf5144a 0xcdc202869304ea 0xce445f82748673 0xcdc355833884eb)) (q (w 0x9d623c84a304ea 0x41408380c317d1 0x1e3c242878c866f 0x121437c433981de) (w 0x19ec3c345a18dee 0x2f722fcc7990e22 0x313c27884d3037e 0x115422285f48cab)))) (q (q (q (w 0x17d623c82750946 0xe740478af10691 0x27cc25c817b0976 0x115422284a101de) (w 0x17d413a84790946 0x246a13ac5f510ba 0x111c24f4349830a 0x198232bc4790beb)) (q (w 0x129c330c2750746 0x1f7466f88f9002a 0x2db43f0876f0faa 0x3bc004800f0026) (w 0x198e13a84790786 0x12fc1fc8aa113f5 0x3e40a743f9888a 0x27cc363466f9136))) (q (q (w 0x9d423c8671879a 0x4fe091813e8d17 0x15b413082af0bad 0x23e421280d10132) (w 0x1f8449087dd0f4a 0x16ac004800f0d02 0x27ca2ebc0ef0b66 0x9d423c84990e7e)) (q (w 0xd0c09586248d3b 0xabc200830508c6 0x182432b84250e06 0x21143da82610d3a) (w 0x175c345879b108e 0x10062568b5d01de 0x10043f2868b1091 0x1ebc0c7838c8803))))) (q (q (q (q (w 0x12ec0bd8af1103a 0x2b4403880ef0f2a 0x16ac1928b830492 0x11e41e986d90642) (w 0x2084412882904ea 0xe3625684010fda 0xd0c231812b0c45 0xabc1108837060a)) (q (w 0x1e74425883f0e0a 0x14fc07785af0b56 0x18242128657095a 0x11e45ae85d70d3a) (w 0x168c55b85cc8443 0x1a6434f89090d06 0x145c13a83a30b56 0xb743af85cc8687))) (q (q (w 0xa9418182ff045e 0x16ac28b83430b12 0x18ba1a1c2750746 0x53c0a5876d0256) (w 0x1a8c3078a6901a2 0x1ecc38082af0b12 0x16ac2b683430f32 0x18a2200cb5d01de)) (q (w 0x2d74231812b1432 0x195c21282210802 0x2d742eb869d0c12 0x286446d4221871a) (w 0x1a745ae84630256 0x25e2110c2210fca 0x1006181830112da 0xf6458a840b0831)))) (q (q (q (w 0x14fc1108321064a 0x27ca110c275071a 0x9d423c83bd13fe 0x27fc4f58610871b) (w 0x88413a84790772 0x53c0798b568833 0x19843bc808f029a 0x2df4559881d094e)) (q (w 0x1e5441088250db2 0x5ec0bf84bb105a 0xf0c20c81810972 0x3bc23c82210782) (w 0x24b44f9422184ea 0x1a0425f841984ea 0x111424f8479088a 0x2a3a110c22108f2))) (q (q (w 0x13442b684851a86 0x16bc256846100ce 0x27cc1aa835f01de 0x287c5088a2f0a2e) (w 0x28a42028473144e 0xe8c23284790442 0x175e110869304ea 0x182641287d90651)) (q (w 0x254411b899f0fb9 0x1f843f287d5002a 0x24007801316da 0x18241e184650746) (w 0x11cc2eb83c1077a 0x195e13a837d08f2 0x1ebc46f82a5080d 0x20b43ca88311052)))))))) (q (q (q (q (q (q (q (w 0x195c47181810ffe 0x175c23b822101de 0x1e9a2ebc27508f2 0xabc0338485080e) (w 0x101424f8a4b0b42 0xf1c349833901de 0x287c513847908c2 0x195e11085d704ea)) (q (w 0x1094330c56d0685 0x28a423c849f08c2 0x28bc34985d70442 0x88420282210cae) (w 0x101c15787028caf 0x184442287b51496 0x1e6c3ec88250772 0x3bc13a84790782))) (q (q (w 0x201442383871266 0x11e432b83c10442 0x694331461184ea 0x3bc004831116da) (w 0x198e25686110cae 0x21e41cb83410cdd 0x1c144b380d7106e 0x3bc2d985ab107e)) (q (w 0x195c11082750746 0x1eca345c4ad0c22 0x1a2c2b684070686 0x3bc11080670c22) (w 0x1c043308704880f 0x101e3088407055e 0x292c41082f30685 0x9d432b83b9080e)))) (q (q (q (w 0x11e424f84250c22 0xd0a179c6630bae 0x3bc17987990f0a 0x11e424f84250c22) (w 0x2e8416542f38bae 0x282418187830687 0x26c2203c22f046e 0x199c16a811b1182)) (q (w 0xa3c15282ff05ba 0x1734344860f0baa 0x98438380d7080e 0x1b8c42587b91496) (w 0xbcc3cf882d1082 0xf0c1dc83a30b66 0x19c30882750cae 0x11e424f80ef0442))) (q (q (w 0x1322179c6630bae 0xc1426983970682 0x271c2c5883b09b6 0x35c53486050d2e) (w 0x1eec5258709055e 0x20c442787a1109a 0x127c212866305e6 0x3bc2d584ad00ce)) (q (w 0xf041dc85d70442 0x184413a84790cae 0x1f644718b5085e7 0x11e41e082f3104a) (w 0x1064179440784ea 0x88450f8a2708f2 0x30dc0fd8b8a8833 0xc0c1808a2d0c7a))))) (q (q (q (q (w 0x8dc26d8a09179e 0x16ac2a7854b045e 0x28ac1d180ef0b5e 0x287c179844f17ae) (w 0x88423c8275144e 0xbd433345ab895a 0x29a415282ff05ba 0x16ac344860f0baa)) (q (w 0x179c517833908c2 0x289c179849f089e 0x33841108a1f08f2 0x106424f844f0bce) (w 0x168420287a701ae 0xbcc5138339143e 0x3bc1108067090a 0x12fc1c6433988f2))) (q (q (w 0x9d423c849905e6 0x8dc0358896871b 0x1e943b783a1002a 0x4c5b687e50faa) (w 0x23c40048311001e 0x113c13a83c30746 0x2672202c2f308f2 0xc043bc82f1011e)) (q (w 0x5fc0c0822f046e 0x25640ce88288833 0x10642e686890c1e 0x20c43d786fd01ae) (w 0x10143ca88210db2 0xf0c203838d093e 0xe8c07780670672 0x11e4179822104ea)))) (q (q (q (w 0xca41b0894881df 0x88413a8a27143e 0x116424f84731436 0xe3423c80ef05e6) (w 0xbcc0778459093e 0x96413940ef88f2 0x27cc4b7419d8186 0x1072110c3cd078e)) (q (w 0x2122139c3d906aa 0x20f213ac5bd0b6e 0x1c02179c9770a5e 0xa42104339855e) (w 0x16e4423438d805a 0x2adc61944058b6e 0xabc43c44078b9a 0x63c2fd821a8833))) (q (q (w 0xbcc3f8441d81de 0x1d4317442192ee 0x11e60fd81e288c3 0x121616389fd179d) (w 0x20522d0c275109d 0x9045e745ab9602 0x16ce162843c8b5f 0x204a2ebc3cf0945)) (q (w 0x16822fdc7e90a6a 0x63c3654405880a 0x5dc27a45a18db6 0xdee073837a89eb) (w 0x1fe43f88ce10a1d 0x16ac40d46118842 0x20d40c7879a8b57 0x33dc5d2881a8caf)))))) (q (q (q (q (q (w 0x1fe429a88428cc3 0x4bc4e083788cc7 0x104607784108ccf 0x124a24bc0ef092d) (w 0x3bc44f449381de 0x124607784908d17 0x105a20ac0ef0829 0x3bc209441781de)) (q (w 0xe4607783908827 0xe3a1c9c0ef0725 0x3bc1ca438f81de 0x1a4e0778a40872b) (w 0x28fa34ec0ef1469 0x3bc53646a381de 0x1abe0778a6e8d5b 0x21fa398c0ef10ed))) (q (q (w 0x3bc2f4473d81de 0x1aee07786ba8bd3 0x1afa3afc0ef14c1 0x3bc2da46bf81de) (w 0x6e077801a8b6b 0xa2a3b0c0ef12a9 0x3bc18a428b81de 0x1dbe0778ac6862b)) (q (w 0x62348c0ef0d21 0x3bc441401981de 0x1dd60778a6a8ee7 0x2bfa3bcc0ef1115) (w 0x3bc440478381de 0x1e3e0778bf28f0b 0x31323d4c0ef14c9 0x3bc35c482b81de)))) (q (q (q (w 0x2126077887c8d73 0x31b242bc0ef1419 0x3bc651485981de 0x219e07789d490c3) (w 0x23aa386c0ef0e19 0x3bc47d486b81de 0x21ce07788d290df 0x249a43bc0ef1315)) (q (w 0x3bc66d487981de 0x10e077804290f7 0x60a132c0ef04c9 0x3bc6ac418381de) (w 0x21fe077889290fb 0x25ea107c0ef041d 0x3bc531488181de 0x11607780449107))) (q (q (w 0x2132077c0ef1a55 0x1f744f948858b76 0xf04445c4a11052 0x223422a8aa6911b) (w 0x1f744148744911b 0x1ff465b8b7c8e8b 0x32e4508489398a6 0xf343ee8829154a)) (q (w 0xac5d481a89133 0x25940fd8685044e 0x25e4589489f82ee 0x13f456148a596fa) (w 0x226444f88a4915b 0x1d14508844f115a 0x2c4a44cc7dd1052 0x35c2e8489f8586))))) (q (q (q (q (w 0x1c1454e8807065e 0xa9415e82c90f3a 0x1e042ab84db0606 0x22343fa85a91132) (w 0x259441b8209079a 0x113c456889f16fa 0x1f7441487451422 0x22b444f8b7d049a)) (q (w 0x20a43a28a11089e 0x24f45be43cd8fba 0x284422788ad113e 0x1d141e687dd1052) (w 0x17463228414879b 0x1aae22283c10d55 0x1d1639182e50f61 0x2236544827713bd))) (q (q (w 0x126a44cc02b0351 0xb0c5c9489f93e6 0x321c11448a5858e 0x17c424d48ad844e) (w 0x339c2dc87668be3 0x22ce16382c3115f 0x53c07980ed0c45 0x27cc24f48bf9876)) (q (w 0xef41fc88f091a7 0xadc603859487f3 0x23ae25684d891c3 0x50247dc3830945) (w 0x2d431041418416 0x47c31140b587ce 0x188a310c14b0417 0x1cc203ac07900ea)))) (q (q (q (w 0x12443fa864d0a7a 0x124203cc3a3078a 0x16fc21586bf1196 0x21bc27c88369203) (w 0xbfc117820116fa 0x221416489e1196e 0x34ba481c9011096 0x1e74403890308ca)) (q (w 0x14f407180e514b2 0x1e043fa8d330e0a 0x1ac041808502b2 0x38e64e8c3b0dc2) (w 0x240e07080dd0c45 0x56437080751339 0x244607189030e0a 0x247e09c809b0601))) (q (q (w 0x1e426d861b0b4d 0x211415788810d52 0x16ec35a884b0e62 0x2df4426824f1a2e) (w 0x247c16e82ef05da 0x1f43c0853d05ee 0x3da03ccb090fea 0x53460c807908ca)) (q (w 0x3ac05e88070f3a 0x1b8448880ed0172 0x38c481870502b2 0x2c544814079890e) (w 0x5540ab87050dc2 0x2df203cc0790e52 0xb045be40bd849e 0x1e40a540e3858a))))))) (q (q (w 0x44c42d80ae81ef 0x1b8409480748227 0x53c091872902ae 0x1d203cc07901ee) (w 0x3de0a7814b023e 0x2cdc59c80bd0605 0x26c17c8138817b 0x250c11882169223)) (w 0x183c12c82910bca 0x21642f486ad11ce 0x12cc2f70b72 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,8412526041763025109131),(8,1026919682631073939),(10,657604719695413264),(12,11677450286),(13,67963555881682433734205539306254295058),(19,68009752131186249732046988),(26,516155),(31,7822338328240803946633),(33,100613904670767),(34,16644497536),(35,1414234198319259698),(41,927820695726317583),(42,792727552393306248),(44,96768768655499),(46,203543699298603833271004418297796624095009789440016390),(47,13651113095330943262770),(48,9187564020133684224177),(49,480377561397856509824909590662),(51,14362787926),(55,673463562802440916150167601159),(58,80274080784498),(60,7651205153),(61,6494042137350181625991),(67,8486466158037849694342),(70,1040445325188653191),(74,86321931640974),(75,114910240563337),(76,118207634554904),(79,132506252140697),(80,98967925956720),(84,65591900248762061748813964),(90,16617236416925606785221221818539524102),(91,114852565094406983399596124),(94,101165607034994),(96,9150634513636217192623),(100,99516339609744),(103,132506252288153),(109,4125806661722910743014263376384913609589063714),(113,101716369547378),(116,309521584070648515997811310680),(119,316946806270182057412131274784),(123,86321730297970),(129,7600761199081552584785),(134,123708548259985),(137,37887480772766443021092091777892057224),(139,557138306461838821665126088838),(147,100949475365906288218857486),(151,1414163272303001626),(154,121508719665298),(158,66498447197157976588845200),(159,120958896808076),(160,71636972226331059042861204),(164,1008923974476578905),(174,96768768704678),(177,2028404386284037923462673126735878),(179,614090803558058118689227686026),(180,873792345753075846),(181,873796744135131270),(182,124804368777350),(183,14905419600110310195234),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(193,38690090848697359949873208),(200,2089335797133173826439968242941962),(202,499769),(206,8458052024947925037261734990290969),(210,8523413684433464967302),(211,1035923583082487942),(212,1035927981128999046),(214,37783101309046414865981457),(215,16711647415),(216,7627077366491404415415201427030088),(217,13208918155969268596774),(218,131956429144110),(221,108203104102101054196080678),(222,130870057148278909912268808),(238,132503433453724),(239,2150183021712667094620374800023562),(241,11678351531),(242,11544125578),(243,11678343306),(251,16712007861),(252,1026919682966642856),(254,66497856833793073716871316),(258,132506722107596),(261,707150362910441586),(263,132503433478190),(265,1522263958689046551),(271,103365838463119),(272,8892357587952129818777),(287,1085463729074946190),(298,1080963428250927248),(299,1414163272302936090),(300,297082088052112143019916412984831162948922239172657166),(306,5030631862442428786990951046823992),(308,11437814574651831443511),(313,594276508784283039207630487696),(314,16107184249),(316,11745468573),(324,113261912383542),(325,12322920488329584156742),(326,11437526291494759424041),(330,68917073748281861346967709),(331,8855446057364291846193),(333,8412728721890614984857),(337,9187559527530716823696),(345,13892821131),(351,127006881923177),(358,554659402592785821867927011375),(359,1286294),(360,549957784193497929607120731413282958934050),(362,1414163272303001642),(363,132506655137993),(364,13087727702),(365,963853889651286074),(371,819741454247182390),(373,13355938164155175641165),(377,131955220668495),(378,1802267),(386,9150666051479267909830),(387,8892357587952868016281),(394,827009236169686802116526080079),(397,8302012232500166361208),(410,1013428126947156118),(411,209530010094338696736556621852831749666599765115322385),(412,684613670927802423),(415,8892357580805304344770),(417,9150418326558640300184),(418,963883583378350214),(419,1035941177416278150),(420,11437733490063571353655),(423,124806650757288),(425,1035945575999725773),(427,8855473062466562695215),(428,8597218685024632160450),(429,109413823348873),(434,68009751991583457846370444),(435,1049431081818857606),(438,1486230763086635018),(439,9150666051479267508390),(441,12282405021),(444,14020088512500852293692),(445,1040450275608043655),(449,8892326058356624605360),(454,118761685377159),(455,12322920481182758551622),(456,12322920481182758551566),(457,12322920481182758518798),(458,12322920480632667160590),(461,114363102445713),(466,1802397),(472,111225787599531549473382477),(474,16175136941),(477,1026919682631073959),(479,132505581248713),(484,9187505493132220842129),(486,1121528813466951794),(488,1117015867252219962),(491,72846488503903778604712080),(496,12617973809),(497,111838108835827811588161620),(503,15436726383),(506,8523269561548874596490),(508,5050914271445196666375578582638786),(512,1116992774958448792),(514,16644964481),(515,114861530230040104836759632),(517,14429593735),(518,747749033136291575730863915022),(520,1540279456911474758),(521,1540279456911474710),(522,1540279456911376406),(523,1540278906820018198),(524,38386042693122816755359914631501127702),(526,316945899317405285277269049358),(528,16107815023),(538,8892371100401353334978),(542,12349464745),(553,1121523865061097589),(557,9150598488137800417432),(558,16175112400),(560,657605269786771562),(568,247617025508219547944967749660),(572,12685000875),(573,9187505488733838868674),(574,132506252443793),(576,1026944424058880194),(577,12987052816778052313120),(578,16711876777),(583,12987070831177098764368),(584,12987084341976316444752),(585,12987084341976316444704),(586,12282110087),(587,12987084341976047943712),(596,194620672491619),(597,896375582583995310105178890287),(598,227),(600,34714767716475112885402438281566097306805923577890),(607,16711983320),(609,12349530259),(610,963867638647095382),(612,106663836237958),(613,108202698242195238399959087),(614,108202919603130170765598758),(618,932341339932147846),(624,55616786497414924738887814),(625,810742502202245148),(626,2454431560583041301546289728946210),(629,13282160193960348811304),(630,13282196222757367775272),(631,101167351947411),(633,12322888959833724805134),(634,132506654736553),(636,16711999657),(637,9187564041576979701936),(639,72846377841457033391915177),(640,1117024664621465768),(641,1080992019110232232),(642,1117020816129196200),(643,8412526040113757872262),(644,15101198425),(653,9187564043226314367183),(658,13429788193594314162220),(660,15906611372),(672,7379494858986439647366),(673,127008023109779),(674,109411845440759197577207819),(689,13960339595),(691,1085495068646301872),(695,1040449725315375251),(696,9150292205975515480184),(700,127558852591782),(702,9187559539074112323751),(705,517290344804090521445893640713561082110000),(710,8486466158036507517062),(716,68917073730263064254103705),(720,8486322008206566809616),(725,131956428611680),(727,16711540905),(729,11745435801),(730,233105055924286),(737,14351864145614343323654),(738,8117522241875069788300),(739,14942159955973048975366),(740,14315123789751604543522),(741,15089887040847405711394),(742,13577366650333239574576),(743,3449191),(744,1932092624492609558),(745,2810167),(746,3547451),(747,123709555286161),(749,3547409),(750,11585037196439035723823),(751,3514649),(752,7895909108658951888924),(754,14647165183078376472610),(755,8892357587952868163778),(756,237503102435390),(757,11745312907),(758,16174743697),(759,7969691581907475783816),(760,9187491977384731058360),(761,127008090284167),(762,123709823836313),(764,94907392157221485462020122),(765,123159127646304),(767,3547439),(768,2535600817311215543840439949131810),(769,14647165200672710262850),(770,3383607),(771,19109680895795185690677187267669344262),(772,1080980472493310064),(773,9187559539074112315559),(775,3547447),(776,13356523686532559257642),(777,32340979549718945017839630),(780,13872496542762679066649),(781,1085495067505197165),(782,1035908187906162790),(783,14942313105852063088706),(784,707147614131372146),(785,80273610948722),(786,1080944184179867760),(787,702641815480746012),(788,1116972981198831736),(789,15052993570294320398402),(790,931042135182645058132490453033),(791,80273610948714),(793,7600743172038122463310),(794,9150431837357253959832),(795,3481935),(796,3514703),(797,3187027),(798,70126220951343373106135234),(799,7158160955548516860042),(800,3383639),(801,3449175),(802,3514711),(804,123709018415257),(805,14497276051),(807,9150404798711757217846),(809,136904567431383),(810,9187564043226314096814),(811,8855473083357954695207),(813,136355079839911),(815,307042983687456028022492430370),(816,16107962497),(817,13825441903),(818,127008023109774),(819,309521584070553912365539541018),(820,995414277253963912),(822,1117010365533331514),(823,963870386017124486),(824,8892357587952532594882),(825,3481963),(828,103916131229862),(829,94905289007684416478355482),(831,927820695726858321),(832,14497276099),(833,3481969),(834,103915594293390),(835,13577312604388663763017),(837,12987016787981636935697),(838,1080943079298834479),(839,3449203),(840,227057741971515),(841,38689684948264096987856928),(842,13960339527),(845,136901480030377),(846,12987016787981636993041),(849,37783396492997435614281784),(850,8265069165717538734161),(851,68915929865480813361356946),(853,9187564042676491460815),(854,38689684790618316605898774),(855,316949224121776236378945110041),(856,7674746339811000459403),(857,1121523862846480534),(858,4169401060405654708286),(859,3383667),(860,37783396492997435882717244),(861,230906032668734),(862,8486331036855090684078),(863,235304079179838),(864,123315045737123898500644930),(867,8892357587952868188354),(868,1433739),(885,684627416971264024),(902,4612194984014522073136),(903,9150404784419448447030),(912,100949106403997718168330257),(919,11745239063),(920,227057741971518),(922,15369437304),(924,80273610948666),(926,38690090862212007122681912),(927,118761685917897),(929,927821796849270862),(930,1035913684591624253),(931,963869287847886934),(933,1008886590141939808),(935,120956816359563),(937,11812577437),(939,8117522241875204046988),(941,123708816728209),(943,228707009413182),(944,4722861911267604774938),(945,309520072839564486373655674928),(947,98967590600828),(950,14429577351),(951,37782916796570231252451357),(952,123709555024025),(953,38689684948261897427730464),(954,4612194984016132833342),(955,1117019159076413545),(956,38689869460746876463071270),(957,96218408689806),(958,1026919682966675598),(959,100949475365900790123339790),(961,38689906390267671071047742),(962,38689684948264096450986016),(967,4464634545523806371902),(980,38690238436164598141517886),(1011,1040432681274704047),(1022,16174653597),(1045,1425454),(1060,4722861911817964634138),(1064,8264925050529462878257),(1065,100949475365906288218857546),(1066,131956832059503),(1067,37783101309046415067316241),(1069,1026942225639678146),(1070,13960339651),(1071,131956831797359),(1072,4612194984015730008106),(1073,136904298651801),(1074,2941231),(1075,4722848401019082522671),(1076,9150621011629736509529),(1077,38689684790613918022451238),(1078,3449209),(1079,4722830383871055749134),(1080,15200693644017212915800),(1081,255041945181199821217651351566),(1082,13872496542763753201752),(1083,4722861911817964568602),(1084,188022327369750),(1085,38689869474234035106930714),(1086,316950433269073899874715140158),(1087,316946806048848145176437579793),(1088,38690090835187110823575608),(1089,316950433047640901298514296861),(1090,8657977441),(1091,61149356153906950567452909233089814576),(1092,3481959),(1093,123709018407026),(1094,8486353555403318870184),(1095,74962256293719262832951494),(1096,1116991675178483832),(1097,136905372180594),(1098,747749032988717620942231429162),(1099,309519165923712734181814820878),(1100,1035927981128999055),(1101,1204366),(1102,10268819591),(1103,8412728726288929980610),(1104,14497276057),(1105,16108011631),(1106,9187505471139035340972),(1107,7637848342013284106256),(1108,118209782169742),(1109,100067437764751),(1110,8597218666330316988586),(1111,1080962878159519873),(1112,118211527385238),(1113,1121528261027135617),(1114,1085497268139466959),(1115,309517654397539365418002784281),(1116,132506252411087),(1117,14429659278),(1118,14429667481),(1119,118208037240946),(1120,13892968602),(1121,963850593868234838),(1122,108202661326189092844003375),(1123,657604169671082030),(1124,1761343),(1125,3514721),(1126,125909182128248),(1127,16174735529),(1128,132506252411081),(1129,1026944424595751106),(1130,3449143),(1131,86322065752122),(1132,3416379),(1133,80273610948732),(1134,103915929870492),(1135,12349505692),(1136,1121515066753458342),(1137,8412728729037776216258),(1138,127008023118031),(1139,3481903),(1140,1261661),(1141,15503769766),(1142,69823804979453883109982342),(1143,13825359983),(1144,8412728724089973891266),(1145,64080595611984007657504902),(1146,9150670557827942449320),(1147,14020628999432590827580),(1148,819735405792378934),(1149,8892344074954157342896),(1150,100615582810248),(1151,2810191),(1152,36574064763938495865159742),(1153,84122774093938),(1154,9150593984536427307062),(1155,2892119),(1156,3416445),(1157,7158165463545855164550),(1158,13892796555),(1159,8523422686684984516783),(1160,55919350011728506337239183),(1161,113811266068650),(1162,14315123807345938333762),(1163,1080977169931051089),(1164,10537345171),(1165,11437499272096421175334),(1166,78624410157102),(1168,14430003350),(1169,932346290217803914),(1170,132503769120943),(1172,1044962121573064870),(1173,1228947),(1174,16711819465),(1175,3383631),(1176,9150670554525783654568),(1178,8523413693231168536710),(1179,37783396502000237560561704),(1180,16644833409),(1181,1121524411997741135),(1182,16174776493),(1183,131951596937240),(1184,954867036932235413),(1185,247607957310063223079140941863),(1186,123707340300424),(1187,123708951339206),(1189,15503745190),(1190,8892344067255361183910),(1191,108203325476542386792874022),(1193,1008869545362612320),(1196,16711983288),(1197,8892357587952935248066),(1198,16107552879),(1199,114852675792881974466011165),(1200,123156980162656),(1201,3383659),(1202,1121528813870096557),(1204,127007553347719),(1205,91282385702865980080119822),(1206,1116994424628682904),(1207,8412728728487684751513),(1208,1085469226834428073),(1209,297137346941367964621597106216),(1212,103916265373852),(1214,1013422628717961364),(1217,132506990739631),(1218,9187505493132288139458),(1219,927808051544481870),(1220,113643749955257346237980728),(1222,10335928343),(1223,3416435),(1226,55617118538808251510825103),(1228,1286237),(1229,1499283),(1230,1286286),(1232,11208343687),(1233,13651153631026661179442),(1234,614090803336724210853124178064),(1235,11879669898),(1236,19276138688362129712189646713336971302),(1237,316947410622438421332469669935),(1239,132503500562588),(1240,136351119769643),(1242,14429692051),(1244,15101198493),(1245,127008760782983),(1246,810742502202212376),(1247,108202919603130169624551471),(1249,13892763783),(1250,576949579437753854169768378502),(1252,1666466560019808306),(1254,91279175645139630714904618),(1255,1080926589241925649),(1256,3416427),(1257,100615448510550),(1259,963870386017198219),(1262,13892788359),(1264,16711549081),(1267,13960339631),(1268,74962293209726508034818248),(1269,8412728726839155589314),(1270,1040455773166624934),(1271,9187505493132019597506),(1272,101716571005070),(1273,1026944424931295426),(1274,113643749955257344492765209),(1276,873799495061913738),(1280,123708951281809),(1281,13893157039),(1282,132506252337350),(1283,1507377),(1284,1482928),(1285,7674746338161263214731),(1287,1116996073896181912),(1288,8892357587952331268290),(1289,136904768684244),(1291,8486511180284925698087),(1293,15101264077),(1294,1117016417008984216),(1297,1507501),(1298,15101296841),(1304,1121528813870399654),(1308,128106460790951),(1310,123709823754385),(1313,693282995252667918627511648273),(1314,13356005721448725102666),(1315,1121528813870252208),(1316,316941969755201819257287737366),(1317,8412728726838417309849),(1318,500916415749506919409726149589796422803490),(1319,1085495068847743184),(1321,127008023109782),(1322,114363102093451),(1323,13577312604388730871887),(1324,12215238719),(1325,13208413754460270772294),(1326,12349415569),(1327,1035925232752582790),(1331,15200693646216236204092),(1332,11437499272096421175318),(1336,101167352135827),(1338,134704604283015),(1339,13960339591),(1340,1121523865866707160),(1341,1441849),(1342,2535600816102142132265419658395682),(1343,15975159621249294188566),(1344,8486475169637231820994),(1346,1121520017039089872),(1347,15101198541),(1348,8486331036855090659496),(1350,13651707639209487368242),(1352,70126220951341723301773506),(1353,1040455772629491847),(1354,1121530463808970968),(1356,126457662529583),(1360,127008090284239),(1361,1228939),(1362,8412728729037172129949),(1363,136905372664009),(1364,136905573990583),(1365,12416393279),(1366,123709555384477),(1367,47153715432770366409023521),(1368,596757225045801650684908077250),(1369,1044962122311327951),(1370,136901815623856),(1371,499761),(1372,125908444364911),(1373,466993),(1374,111225787599529900205940815),(1376,12617908281),(1378,7158129430351393734795),(1380,13318846477486608433158),(1382,13892763793),(1383,132502963167313),(1385,11437620870935627620390),(1386,69520909405721580576882834),(1387,2535581007851665260734022372622370),(1388,124523824041339880718663760),(1389,1080965077316993168),(1390,1067478468093370536),(1391,13892821137),(1393,684626314707550241),(1394,12617965721),(1395,62266505829715075560243334),(1397,128453091209501157324357679),(1398,127008760471591),(1399,136904768684185),(1400,8560329705972183711912),(1401,15503646855),(1403,16174776465),(1404,101167351849095),(1405,132506722107537),(1406,12282306705),(1409,14020520861914041778236),(1411,15101264029),(1412,13892796561),(1413,75264044999737504878420162),(1414,37783101309053563100954672),(1415,15101264085),(1416,119309226336310),(1418,1187979),(1419,10201063448),(1421,1121523863249158325),(1422,101167352152230),(1424,819754100107386934),(1425,1040432681274720431),(1426,114363102445743),(1427,131953610055734),(1428,75264635309063060177043639),(1429,2454451367623817491130021256298518),(1430,96218408665226),(1431,1802387),(1432,123709823770769),(1433,11812544665),(1434,12147990681),(1435,11611119761),(1436,12349513885),(1437,851280396406726710),(1438,990895282651816076),(1439,72846488431829688402452620),(1440,1049465169229701254),(1441,127005338452137),(1442,6715258919705907961910),(1443,66498447057536491931697290),(1444,1121530463808970936),(1446,130870278536229392593797134),(1447,75264524628598617919791298),(1449,8265109701964690702432),(1450,113811198763143),(1452,1040438178900009098),(1453,96218408771726),(1454,1761427),(1455,127008023109807),(1457,1035946125620854918),(1458,1040432681274695830),(1459,14027432090),(1460,13893157003),(1462,13893132463),(1464,14429569159),(1465,1035947225669755014),(1467,111225898279992691517685777),(1468,12322934001327489499150),(1469,97318524043280),(1470,98967590600818),(1472,819754099772031039),(1473,16175112368),(1474,98967590600762),(1475,11745280135),(1476,11745304711),(1477,8486335539904828006570),(1478,9187505493131415617730),(1479,1253523),(1480,8264848490437457002592),(1481,8412526042313250930856),(1483,132506721845420),(1484,873797845257437327),(1486,98967590600810),(1488,12416573609),(1491,85221950144570),(1492,16711606448),(1495,72846340947976033335263408),(1496,1035941172315086919),(1498,8302030243599804989464),(1500,12987016787981905813536),(1502,846763051541749900),(1503,96217066496016),(1504,136901614207082),(1508,79172958330896),(1509,8486321992267675230262),(1510,12282208403),(1512,15100256345),(1513,1040428282691043463),(1514,1040455770549117063),(1515,8412728724089973784721),(1516,96768768532615),(1517,9187577558973266985127),(1518,136905372336297),(1521,1121528814205984944),(1522,131957033476281),(1523,13355929156955920621615),(1525,114363102257297),(1526,75264635363083714307678375),(1527,128104850071694),(1532,136904768684215),(1533,118761685573767),(1537,1117015867252736089),(1538,12282355881),(1540,16711647385),(1541,1026919682631098536),(1542,70428415436174596618125454),(1543,1080981022584717456),(1544,106663836344454),(1548,1008889887065841751),(1549,1035946125621125254),(1550,8560298174177856389209),(1552,6457112607209724887118),(1554,68917073743778261719703746),(1555,8412728725739174199490),(1556,4624946526731039330177480918401192),(1557,8412728729038313152706),(1559,84122774093878),(1560,1695883),(1561,14020088508102268911676),(1562,10268844167),(1563,927840490828922958),(1565,10537255051),(1567,11745337483),(1568,8486430115490425069607),(1569,15435948079),(1571,12282183833),(1573,11677458478),(1577,16712081577),(1580,100059182391339),(1581,1008905284121591904),(1582,47153494062834282639663137),(1583,702645114417979425),(1585,792729753228525706),(1586,810742502202146832),(1588,1035926881885814886),(1589,13651108582381641228307),(1591,1261703),(1592,136901480038566),(1593,1000293334991506301463919132706),(1594,1035886192102858791),(1596,13825335343),(1597,109412398870107956040917039),(1598,12617900177),(1599,13825065023),(1600,12617883793),(1604,122408351372412926619615298),(1605,7895913608963064643670),(1607,123617129618052973334986786),(1608,9187505493131415535773),(1609,11745312913),(1610,96768768655505),(1611,15680227917992938979370),(1612,13892968595),(1613,8523413693231168536719),(1614,10537279627),(1615,117581687070618017579319380),(1616,9187564043776405405867),(1618,123709555335313),(1619,11437733509854981972018),(1620,963874235381686358),(1622,96768767647783),(1624,70126220951324129169359015),(1625,194621142327395),(1626,96768768688143),(1627,16711590045),(1629,9187564041576979857602),(1632,8412728728487013326993),(1634,16711647413),(1635,262474119626695491017844785186),(1637,131955220668463),(1638,1286159),(1642,1121528813870317752),(1643,15571148995),(1646,7600747692134249873486),(1649,564566249851460306447029665932),(1652,594245071879327059109264850984),(1653,707150363447312490),(1654,132506721951920),(1657,886399828804411835974293053487),(1659,16107184225),(1660,131948911910955),(1666,8855473044873370263623),(1668,1116976276981882938),(1669,7895891089862395871265),(1671,1116978477548707933),(1673,963853891463290969),(1675,16711491729),(1676,7600761203479598972961),(1678,103916198355110),(1679,56826155056903920744022156),(1680,6789212565475876470904),(1681,101166680875153),(1687,14765236363),(1689,927820695726727249),(1691,8321884203),(1698,16175128745),(1700,851272699087102058),(1701,119310837670039),(1703,9187559539074112348340),(1704,69520208325863988654358696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261232 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4c23e8137015d 0x211412c87b6826f 0x21340d581cb026e 0x24441808a0916fa) (w 0x2e4075853d0f3a 0x1fc03a87810fea 0x209c035814500fa 0x34459b875d0fb6)) (q (w 0x3dc4ce80bd054a 0x1e440b815b0bc6 0x205a05ec093025a 0x1df207bc0791372) (w 0x3e409e8bd905da 0x53c61d863f07ee 0x23c1dc88f11136 0x2df207cc27910b6))) (q (q (w 0x4de13c8cb70b5e 0x3e61ae80f91349 0x2241c085c50c45 0x22fc4f5843f0106) (w 0x1e440b813701f2 0x3dc42d853f017a 0x1d5a07cc8290fba 0x27ac21f83810246)) (q (w 0x3dc42d8079102e 0x2d1a09bc8290fba 0x4f61fb874f0246 0x1e440b8a1d08be) (w 0xd7441487dd10b6 0x4de09b80bd01ee 0x25f416e8613107d 0x46c08f80cd0f6e)))) (q (q (q (w 0x2c2c1c080530eae 0x205c65b89ef089e 0x1f7407b885b00f2 0x3e43c082371052) (w 0x3de09b80bd0dc2 0x4f207cc9430521 0x20a436385e7143a 0x3dc42288930fba)) (q (w 0x2f605e8079102e 0x2f207bc2510705 0x2f603c881708ee 0x4de03c8477102d) (w 0x1eda09ecbf90089 0x4dc24f4145806a 0x2f603c8817017a 0x1b843ee8b0f17ad))) (q (q (w 0x1c1405e872902a6 0x4de4148079102e 0x2b5c2a7822f0801 0x19f427484e70aee) (w 0x1f6c39888810e7a 0xabc0a280bd0eba 0x212c38280450f3a 0xf9409b8425089e)) (q (w 0x1f7441483a317ae 0x54c3708079102e 0x14bc38280bd0e52 0xe9c2a741378fea) (w 0xc040b7822f0c3e 0x2b5c2d382dd05d2 0x13a427385770aea 0x220439e867d0d52))))) (q (q (q (q (w 0x1e740a282af0e62 0x1f6c413884b008a 0x11944c2852f0eba 0x4dc25184a1084a) (w 0x1e440b87dd1052 0x1fd405e87050e52 0x16e44264137909a 0x19944eb816682b7)) (q (w 0x5141578183106e 0x1f7442580450f3a 0x59e212853f0e0a 0x59c4f78385004d) (w 0x3294598889b029e 0x56c09b807f0786 0x1e440b87dd1052 0x2f439481530dc2))) (q (q (w 0x81c1b240278e0a 0x282425180f716fa 0x94c1e9847d15ee 0x54c3708027108a) (w 0x1f7438280bd0e52 0x862013c079102e 0x212443b85ff1286 0x1fd4029853d0bd2)) (q (w 0x222a05ec7db104e 0x9c03c8817019e 0x454070811681ef 0x59e041823e826f) (w 0x1f74414822101ed 0x3de0138079102e 0x58c3c082390179 0x2e3c31180171712)))) (q (q (q (w 0x21dc31c8391009e 0x1fd429786bf1092 0x1e7455587db104e 0xb2442585bd0576) (w 0x1ac07b8845004e 0x53c0a580570236 0x17ba027c3a30dc2 0x27741dc86231496)) (q (w 0x1f744148097009e 0x52c02b81e9004e 0xb7403c8817029e 0x1202027c1770f6e) (w 0x1f7441480bd8c92 0x72e0138079102e 0x33045eb83fb0225 0x81c0e58097009e))) (q (q (w 0x9c3ee88290402 0x1e440b814f02ee 0x44e386883e809f 0x2aac1d18845109a) (w 0x2f407b8027045e 0x1f74414804f0602 0x13e0138079102e 0x14bc00c891d0019)) (q (w 0x360bb817d0a62 0x1aa44268407107d 0xe8c00687310cfa 0x43c24f84a308ca) (w 0x212c2de804f1206 0x205c4148aab0592 0x3dc422802700f2 0x2c0c250400d9446)))))) (q (q (q (q (q (w 0x145c39883a30d52 0x213441f852b0e1a 0xbfc16e8303045e 0x1e440b800d01c6) (w 0x21142de8027028a 0x4da027c84b01ee 0x1dc43348135014a 0x13c22c849f0946)) (q (w 0x38c17f830301ba 0x1e440b8027001a 0x1dc404b8668809f 0x1502052c49f0946) (w 0x2df414181110046 0x71c4a08110817b 0x115c22880bd02f2 0x13c0a7814b014a))) (q (q (w 0x34071830305fe 0x360138079102e 0x9e481892b0c45 0x1d82027c00b1589) (w 0x218c022407983b2 0x2f60f885ca814b 0x27d2071c19f09b1 0x81c05740f78ada)) (q (w 0xc043410f8402 0x26a2043c1e303ca 0x16b42d4818f04c2 0x4de2788cd6826b) (w 0x72e0fa81ef04ad 0xfd20f7cbd70941 0x335c54841f5856e 0x3c00980148443)))) (q (q (q (w 0x8fe1958b248473 0x25ac3d8886f0f0d 0x2a441aa84d084b3 0xba634185b48577) (w 0x105a1aec5b90ff1 0xf3c4f943a78c8a 0x20242db804487eb 0x94c4058303057a)) (q (w 0x2c5446143fb80ce 0x11424a82bd0986 0x2014033880b0b72 0x25464543fb87f6) (w 0x342c36a81570e36 0x19a20bc3fb0ff6 0x105c4618057188e 0x1b540ab871b1232))) (q (q (w 0x105e1fd87fb1a16 0x19c47e813115c9 0x3840a5814f0046 0x55c685871b082e) (w 0x105e1fd86d50ff6 0x53c011894500cd 0x1312228c41701c2 0x202402287470b7a)) (q (w 0xbfc0d782b908bf 0x1c6c03383730602 0x1b5422886f902a6 0xae457c448187f6) (w 0x274c0a784811952 0x1be40a9871b00ce 0xfec36a800308a2 0x1264607875688a3))))) (q (q (q (q (w 0x2140228c910b2e 0x16e461d805700a2 0x1c6c5e6880b1186 0x1f0c4a286f902a6) (w 0x105c1fd86d50ffe 0x71c467880508a2 0x114615c83030392 0x27c43184050149)) (q (w 0x32a438d81530df2 0x105c1fd86d508a2 0xae415a845e813f 0x27c18082ff035e) (w 0x274671409f80ce 0x29613e8b1a813b 0x299a1fdc6730b69 0x105e28b85b90e62))) (q (q (w 0x89a228c4650941 0x125a22fc2291132 0x18e435f44818756 0x126629d8894892b) (w 0x18aa261c0350f0d 0x7e2213c4270852 0x71618082ff038a 0x7e62dd846b0f09)) (q (w 0xcbc262c5d10d7d 0x14bc07745c58a72 0x17460448b7081df 0x27ca2f1c56d0f51) (w 0x10122f7c8250fb2 0x128425185ef08aa 0x1f6464884048bdf 0xe8c2f74613904a)))) (q (q (q (w 0x2241164649902a 0xfee1fd85128dab 0x14a237cc5ff0bd1 0x29fc2f4474f8412) (w 0x1ea601a87aa8efb 0x1b8a404c2610ec1 0x29a242cc6c3055e 0x35c2e9c4150ba6)) (q (w 0x16c606488b885e 0x2712449c08f14aa 0xc44988a9010e 0x5e404782b71246) (w 0xd8c281408782fa 0x353c2c98179056f 0x20fc0ec886a9127 0xf3442548958f6e))) (q (q (w 0x22662dc85b7108a 0x2b4057805100d1 0x2be55683d480d3 0x1c321eac85b0705) (w 0x254c408489b8756 0x22fe21686c29153 0x23f648b86a51029 0x1afa488c2491705)) (q (w 0x21743df491787de 0x2476508855490bb 0x2cb248fc3af0725 0x67c49a80031376) (w 0x24ce1238302924f 0x1ce24a0c1370fb1 0x53c09581290062 0x280c04780351182))))))) (q (q (q (q (q (q (w 0x252606b8414928b 0x251463f4951885a 0x1dae01a82f70ed6 0xd457c80570e71) (w 0x1140a782bd09de 0x133c50049458b5a 0x2940d3825512a7 0x237c0bc867900c2)) (q (w 0xc0c3d387390242 0x251407887ab035e 0x11415e803509de 0x243439c44ef8b5a) (w 0xd407880eb0f4e 0x10c277814b09de 0x1dac62584c30b5a 0x1dae3b584c289df))) (q (q (w 0x18fc2c6890f0605 0xaf44ac81af01e2 0x534022814f1192 0x1dac0478b6d0b5a) (w 0x2dcc1d040f189de 0xc0478087027a 0x21e02282bd1246 0x2db4123804f1181)) (q (w 0x3c60788c7e809f 0xa8414f8b650c15 0xc0a09ec045057a 0x13be02282bd0476) (w 0x30dc2c6c285035d 0x11415e819717da 0x23ac281419789de 0x9ec6a5859306c6)))) (q (q (q (w 0x256412086a711c2 0x31c405f87bf057a 0xaf40cb8303008a 0x21a05fc13d008a) (w 0xaf40cf8d4f01ea 0x34740d74087808a 0x11415e808701eb 0xe82043c13d017e)) (q (w 0x6ba05fc593099e 0x25640df85070402 0xc0c0178045057a 0x2fa09ec045057a) (w 0x1140d78285057a 0xbc09e8179034e 0xaf452f8302817f 0x66c56d413d805e))) (q (q (w 0x141a09ec13d057a 0x65e57e83030402 0x11405f807f0279 0x4f615e80f4817f) (w 0x11415e80bf01e9 0x3d61008d20817f 0x9dc2bf8303037e 0xaf414f82a1035e)) (q (w 0x2b6a05fc0bf008a 0x3d2150c303037e 0x6bc1818afd04ee 0x347207ac2bd0afe) (w 0x21c15e81af0542 0x11d451e42a1808a 0x80461b82851652 0xa840d7830315fa))))) (q (q (q (q (w 0x10c05f87bf0fd2 0xaf44ac80870032 0x1fca043c0f1008a 0x254c05240bf86ba) (w 0x6bc18181970d7a 0xa7c01789591266 0x2fc3308c71057a 0x21c20280f5010e)) (q (w 0x1f64478861281eb 0x1f944788c90832f 0x113c05f81970b72 0x21c330848511be) (w 0x101415c817b02f2 0x10140434197810e 0xa8615e8d4e810f 0xd7615e858d17b5))) (q (q (w 0x31c4470827b1125 0xa8615e82a106ba 0xa843f3890f035d 0xaf456d82bd12b2) (w 0x21e07a8197010e 0x3d615a867905fd 0x65e44885b70ecd 0x12841c1824d01ea)) (q (w 0x24e41e0885d1172 0x3482150c087027a 0x31c407a8303049a 0xa84022857f057a) (w 0x154c56a42a1810e 0x99c13d86b31692 0x242a14cc2bd0532 0xaf44ac833f0ac6)))) (q (q (q (w 0x25045a4857b01d6 0xa6414f86bd005e 0x2a22075c2bd0a7e 0x2ad413b82851692) (w 0x141a075c2bd01d6 0xa7c544802f12ca 0x34844b2888c8533 0x25642bf8ab50532)) (q (w 0x9341dd4299857a 0x3ac15e89590532 0xac21a8a5e81d7 0xf0422e84a1073a) (w 0xae07580451272 0xac2b3865b0731 0x11449c83c110ba 0xae04382a101d6))) (q (q (w 0x112075c8991099 0x233c01542999272 0x16dc3fb402b810e 0x30da1aec0450543) (w 0x6bc1818061049a 0x1fe41ae82bd119e 0xae015835d810e 0x28121c1c2490605)) (q (w 0xaf42b3894d0cb6 0x2e0c15a82b91726 0xaf402289390492 0xac124835d0606) (w 0x13fc5d7402b810e 0xae62158492810f 0x156a1aec42b092d 0x12f456e439989fa)))))) (q (q (q (q (q (w 0x93c16282fa8743 0x13be58a862e886b 0xbca27ecb8f186a 0x10fc18d42f3870e) (w 0x13ee19084fa8637 0x12620b3c1e102cd 0x14bc48f41e185ee 0x12062e084808933)) (q (w 0x3da27fc52d129d 0x2e0c1ea40f78b6e 0x140e22e8a4e87ab 0x2a0222ec45d13d1) (w 0x335c31e45078d02 0x159e25f8a788ac7 0x3c21acc68106b1 0x14ec20e457b9656))) (q (q (w 0x67616f819c883b 0x77a15dccd70575 0x14cc679416182c2 0xb7e157888a83bf) (w 0x220a309c5b910f9 0x5f4031463d8b76 0x2d618680b480c7 0x2ba303c30d0c0d)) (q (w 0x1a044f940af863e 0x99613a82648c7f 0x101213ac153066d 0x16f40c143379166) (w 0x107617b841c8307 0x178a0cec2a70339 0x14ac20b45e38b6e 0x184e2958612882f)))) (q (q (q (w 0x2ba077c5c101dd 0x15fc13240af8646 0xb14160800684cb 0x23b44dd8664800f) (w 0x19e66a888de8b83 0xd8c33c82f90ab9 0xa6416b874f0946 0x1576022840503ba)) (q (w 0xc0415a824d032d 0x157433cc40505fe 0x256c23b81dd83ba 0x11d423988310652) (w 0x11420285b70fca 0x7fc47a455d8532 0xca44ad81dc8d4f 0x11cc2ae882d0fc2))) (q (q (w 0x114202847508ee 0xf5446841dd8532 0x2e0c3f0855d93e6 0x11420281dd0492) (w 0x1f942ae46b38532 0x9245c186b30b6e 0xa64022840503ba 0x83417c8d5083bb)) (q (w 0xed410789311122 0x77451285050cf2 0xa640228405119e 0x2bcc57389348abb) (w 0x1ace2a98303124e 0xf4c2ae84ad0442 0x1f8436384a1144a 0x7740158387105a))))) (q (q (q (q (w 0x157614c8045080a 0x128411083d30d65 0x77401583870d8e 0x15742db87e51062) (w 0x11420284ad05ae 0x9dc35e46b38532 0x1d9c498820d056a 0x16dc33c83b5041e)) (q (w 0x77451285050aba 0x11420288cf0d66 0x149c2ac40458532 0x1b942db86e283bb) (w 0x8ec3428300841f 0x1ee42db87ba8533 0x149e0288d1e856b 0x237c1428bdb01e9))) (q (q (w 0x11415e84c1035e 0x2c540fa455d825a 0x237c48782551336 0x15fc39a81af0606) (w 0x1f940968045057a 0x7d62ae85b91076 0x1cd469083bb0539 0xa7602282bd0afe)) (q (w 0x2fb42278c290bdd 0x5e407a82851552 0xc0c511866111be 0x4b40fa87d9035e) (w 0x11415e857f0e6a 0x1cb42dc872683eb 0x6fc14e83730abb 0x11415e83031446)))) (q (q (q (w 0x23fc20a41bf83ea 0x20ec0388bb10efe 0xe1c2dc86e51016 0x15741b98b1c8bdf) (w 0x11415e81bf03ea 0x7d63038412837f 0x13142da838b15d5 0x2d6461486b086e7)) (q (w 0x1ac1b987c3029a 0x218c0df857f0e6a 0xac49d84db045e 0x9dc14f80d106c6) (w 0x20ac2278445084a 0x3d45ed8bed15b6 0xa741428aa9014a 0x6bc15e83030402))) (q (q (w 0x1be410c4373808a 0x2fb449d882b06e6 0x3d40c280a5050a 0x8bc0d78201053a) (w 0x6fc02282bd0606 0xe1450543738056 0x7bc5ac8c2913de 0x15fc39a80350f4a)) (q (w 0x113c052836310c6 0x80414e82851552 0x1140d782bd0606 0x19140eb81f4870b) (w 0x1afc4358331065a 0x18244028371098a 0x208c3ac87b5108a 0x20ac56d838506e6)))))))) (q (q (q (q (q (q (q (w 0x3442128445089e 0x2f6c5f6893b06c6 0x2940c2829f1552 0xa7407a8277050a) (w 0x80411781bf0056 0x1140d782bd0606 0x11415e83030d36 0x7d65d4804481eb)) (q (w 0x11415e860b1511 0xaf40bc857c84ef 0xaf44fc8277008a 0x6d402187c7008a) (w 0x27e213bc0f5037e 0x10c3e38045057a 0xa7e07a81bf036a 0x1cd41338a230021))) (q (q (w 0x29c402282bd0afe 0xa7c0cd81a30e96 0xaf40da804304ee 0x66e07a81bf008a) (w 0x252c0b58af91659 0xaf40cf8b2316ca 0xadc2c9416b808a 0x353c602827b11c2)) (q (w 0x31c40cd816b057a 0x145c3b741a3808a 0x16342be42678756 0x1140b582bd17b6) (w 0x306a0b5c19b0346 0x5ac001802b070e 0x307401a85c48337 0x7243d588110ff6)))) (q (q (q (w 0x6d456d80d10086 0xc0c2f58c470296 0x11415e802b0242 0x66c0b580f5037e) (w 0x344c0fc85e08347 0x17ac0da42778ee6 0x4ac07a81bf0086 0x23dc231427b82d6)) (q (w 0x3442e284251552 0x1aa4279806b02a2 0xd42da87310c6e 0x1a9438e87fb05ca) (w 0x205440d87ab1022 0x3d40df804504f6 0x4ac015838710aa 0x5460d1819b02d6))) (q (q (w 0x24ca0cdc8d70e25 0x68e0a88045057a 0x69a09ec13d0089 0x5440d1813d1a2e) (w 0x5460b58003008a 0xac1c388510599 0x6d4021881b102a 0x6fc0a8813d033e)) (q (w 0x2c540b5402b81ea 0x1840d7402b8056 0xac1268251053a 0x1a4a015c1f5008a) (w 0x1cf2021c7730206 0x7ec1134045855e 0x1e629b807880c3 0x1e7207acd050fe5))))) (q (q (q (q (w 0x137c30341038056 0xfcc42d8ab0827b 0x5ae015806682a3 0x53a0cfc3ab0f69) (w 0xe62011c0e10046 0x21cc41a41a3848a 0xea436041a78fe6 0x5820d7c493092e)) (q (w 0x4bc16a804b03d6 0x2f5c1e980ae825f 0x1d6c61389eb0786 0x586355889e815f) (w 0x6d619784a714b5 0xfe127803f00d1 0x1072034c1d910ed 0x291a039c1d700e6))) (q (q (w 0x316a0dfcbe306fe 0x1ec20ebc27d0412 0x1e620f5c7b3094e 0x10ac3b941f59796) (w 0x9ee0ec81e0849f 0x231213ec5370929 0x107435d850b0b9e 0xcbc29b827d072a)) (q (w 0xa7608689f284fb 0xa7e424894310ed 0x2f4a0e7c1cf06cd 0x48c63742b78112) (w 0xeb40ac8772857b 0x14141b188b8859b 0xd7440843678a02 0x104a1aec8011072)))) (q (q (q (w 0x16ec42143738c8a 0xc5a0805886ff 0x117c0fd81e5172e 0xe16492824917ba) (w 0x189a1ccc10d11a5 0x2a8438c43a9962a 0xf0e296852f0e46 0x193424885470bc5)) (q (w 0xb8c38943f38e62 0x151c2d182710b96 0x12560dc870b0e3e 0x168c2a782710179) (w 0x29f413682d0817b 0x125405e85170a46 0x6e427386c11912 0x1c2c38f878f0b0a))) (q (q (w 0x19f4233856d0e2a 0x1a3c39886a90d2e 0x1c42136c5bd0d76 0x148c24ac02b191e) (w 0x1224360862d017a 0x1a5c354826d086e 0x1c2c38f87310cfa 0x2f62b685bd0e2a)) (q (w 0x1c7c38982e30929 0x14ac392426d8e16 0x1a8a05ec0bd092b 0xf8a280c72b092a) (w 0x141635b87311966 0x1c444d18213051d 0x7c42e5802b04de 0xf8c25484170e1a)))))) (q (q (q (q (q (w 0x17a435d860f0d1e 0x161c4c484e9092a 0x197431d85050d2e 0x12243608c89122a) (w 0x2f4280842b086e 0x1c2c38f846708d2 0x1cac2b685bd0e2a 0x9bc16840bd8e3a)) (q (w 0x161c4c484e914fa 0x9b4291856d0b7a 0x1a3c290862b0c3e 0x1c7c35d86b90bc6) (w 0x184c2de87150e16 0xf0c39886970ada 0x10ac21884370e36 0x1c7439585bd084a))) (q (q (w 0xfcc4384213817a 0x2f410980e90e62 0x1cac2b685bd0e3a 0x15b43098724817b) (w 0x145c39240e98e56 0x153c16e83e08427 0x1a8c15282130b46 0x127c25084250746)) (q (w 0x1cc4354867d08ca 0x3a405e856d0b7a 0x127a05ec4950e56 0x18a2074c4a10b32) (w 0x52109c0f301da 0x3b4079809902b2 0xeec1a78a308133 0x9be220850684db)))) (q (q (q (w 0x5b2168c73f0a0d 0x199404580850a86 0xbb41778010869f 0x17ac04487388023) (w 0x259445643c3829a 0xdc03743e183f6 0x1be35388ac806f 0xfce363895b184d)) (q (w 0x9d613a83eb0209 0xfae29882e91499 0x14c29e86f9042d 0x75449b44318fea) (w 0x11c41ba82eb0a22 0xb1c42584dd09ce 0x105c3db8b7d07e2 0xc0c18082dd05de))) (q (q (w 0x101c11781b71412 0x12841d1870d0eea 0x1a0c339890908ee 0x1f6c0a285b50ebe) (w 0x3ac243812d104e 0x213442285170a56 0x10de0d086d487e3 0x1fc181835b0159)) (q (w 0x14dc2f440ad8736 0x1dc21adc145107e 0x1974255439b88b2 0x97c0b185c70396) (w 0x1b40a6811b0ec2 0x85c0c6818700d6 0x1f6c3ae886b04f6 0x764015879d104e))))) (q (q (q (q (w 0x19cc1ad85d50bfe 0x1b60a285370b6a 0x250c14f81950d59 0x17a42ff82170432) (w 0xa9414f829086b7 0x8bc180830305ba 0xa7e2f4860f06b6 0xaf403a8d2f0121)) (q (w 0x21342358729133a 0x18a03ac465171e 0xaf465b8b7d05de 0x7e442640638fba) (w 0x2d7424280630e52 0x306421d88071096 0x1dcc21280750e0a 0x3424383870f0a))) (q (q (w 0x51444287810a7a 0x8241038b3e80c7 0xc0c0e68afa80eb 0xf4013435b84a6) (w 0xd6c5be810f00ea 0x2c541298af71412 0xe8c1d58d33108a 0xc1a013c38700c6)) (q (w 0x1b2031c0cf13e6 0x1b8411b883f01d6 0x1f7403188451982 0x6b441f40759052) (w 0x43442680cf8dc2 0x18c422807513e6 0x1d63db88290fba 0xaf405783450af1)))) (q (q (q (w 0x100437082cb0382 0x8bc11b8a071412 0x136c2bb857507d6 0x109456c804504ca) (w 0x128424f8a250746 0x1cc442687db0eba 0x1f741c3853d01d6 0x212c15781451052)) (q (w 0x1d4382802b0f3a 0x21143c08027102e 0x6f407f8290821b 0x180453e81871102) (w 0x8bc2d285770aea 0x1ca420082e512be 0x11944f984770696 0x1f6c3ae8845021a))) (q (q (w 0x24242f4860f109a 0x5143db80eb0ebe 0xabc29e88290fba 0x1c14015879d1096) (w 0x1e04013881700ea 0x1abc07c843081ff 0x201c117825301ae 0x11d423b83f30802)) (q (w 0x17a430788270fb6 0x1f740a287b701d6 0x1e7442582af1052 0x2b2207cc7050056) (w 0xd3419884eb009a 0x290c1c8829f04be 0x35c2e286af098a 0x201c37080531102))))))) (q (q (q (q (q (q (w 0x1b1c23e83a3084a 0x14fc07c84a1093e 0x1d7442582af01fe 0x18e42ef88270fb6) (w 0x1edc29e80eb0d7e 0x205c03a8705001a 0x20a43ee8387004e 0x5143c0802b0f3a)) (q (w 0x11d45a789f280a7 0x24b425140759976 0x1f7423a89f313de 0xf2406740f99052) (w 0x14c03a884501f2 0x1edc3ee8829109a 0x9e3c08027102e 0x14e11b815b00d9))) (q (q (w 0x1284036822f07a9 0x1f741e080eb1172 0x1ac20e883680db 0x46c165814d0caa) (w 0xb746768877039a 0x1e741808a090606 0x76429b84ad0056 0x8bc3c087b7107e)) (q (w 0x1b440b888501f6 0x1edc41f80270fea 0x254440340cf8f02 0x20dc26c89ed0656) (w 0x33c44a827b030a 0x1aec2da864311ce 0x5140368817110a 0x12b43db802b0f3a)))) (q (q (q (w 0x9c3fa883f0a6e 0x14c422406d8f02 0x1edc3c0883f00da 0x236433d884c80a7) (w 0x26743af811b0e52 0x51403f815b029a 0x1b6422883f0a6e 0x1b41e282530159)) (q (w 0x9c3fa87b70f02 0x14e02986e101f6 0x27745c78c310c45 0x9c3fa80530e0a) (w 0x14e47d84a0804f 0x1b6197842b0829 0x2e2461f89030c41 0xe8c11f40ad804e))) (q (q (w 0x3e60478026819f 0x205a07fc2af0521 0x9a075c88501d6 0x10bc4a4410d93ce) (w 0x56e090820a821f 0xf04422852b107d 0x20a447141878942 0x61c07c839d0fba)) (q (w 0x21dc47780eb10ee 0xfc441f418781d6 0xb9418087290492 0x61e013818705ba) (w 0x6f607588ef10ed 0x1e1433e859f0a9d 0x924422852f0e62 0x31f46998301045e))))) (q (q (q (q (w 0x5143fa81bd05ba 0x61c40b80eb004e 0x21141db8112837b 0x514117824916f6) (w 0x44e0c38817004e 0x61e013808f0379 0x66413c8a0916f9 0x44c01381870456)) (q (w 0xbc407c8684830f 0x6f40c383011412 0x117a0c3c113004e 0x2824178817703f6) (w 0x82e01580270602 0xbb45be81c10605 0x1d4c07c822b0602 0x44c01381bd0416))) (q (q (w 0x1c1207cc84d030e 0x70c0ae40ad815a 0x9244e7411382ee 0x117a0aec02716f6) (w 0x2df416e815b03fa 0xff4403841714ea 0x30642b58281058e 0x2bbc2c885971426)) (q (w 0x9c2bf84ed0982 0x1ca42328425090e 0x322433584db03f2 0x1e143b983510056) (w 0x17343ba81b70fb6 0x20fc42687310cfa 0x209c0a2800d110a 0x212c21d80ac830f)))) (q (q (q (w 0x7e43948187015b 0x340a28773109a 0x13c46504187910a 0x74417a80f8837b) (w 0x5143c287b708ca 0x117a0e1c885001a 0x9c5ee81c30056 0x5020e1c187108a)) (q (w 0x56c6768b9707fa 0x13c45f18a950652 0x2a9c0e181bf17aa 0x119421287dd1052) (w 0x9c0c388450ee6 0x21340fc8729095a 0x221400681450f0a 0x21340fc8729015a))) (q (q (w 0x221400681450ee6 0x153c1358a7c815b 0x9044228b7d0aa2 0x1f6c3ae82490476) (w 0x1cc433e822f004e 0x1dcc056878507da 0x21340068885028a 0x136c2cb41419096)) (q (w 0x2df42a882c302b7 0x92411d8241108a 0x1094398867d004e 0x3444281450ee6) (w 0x2b60a080ad045e 0x22b40ff88a50605 0x20a42ad8a470ab2 0x1fd20a0c02b004e)))))) (q (q (q (q (q (w 0x50442283ab17d6 0x5741d180270dc2 0x28241d04141815a 0x68c5238559115a) (w 0x5041db88450ab6 0x2b40ae83a3004e 0x8245be41418056 0x15646998a0915ee)) (q (w 0x5743fa83ab108a 0x2fba0c3c0ad0746 0x21142ad818700fa 0x9c3fa8d330756) (w 0x61e056815d0746 0x201c215872f0989 0x211427f8837067a 0x614195865b0ab6))) (q (q (w 0x9c040822b073e 0x51444286bb0b9e 0x504425815d0746 0xe7a0d1c187015a) (w 0x156a0dfc22b1472 0x1b841db88450182 0x5740a081870346 0x2b601380ad0746)) (q (w 0x20fc29582491089 0x23020a0c0ad004e 0x74400680f90236 0x156a006c0271226) (w 0x343db40f9837e 0x3605688ef0282 0x291c278839709a1 0x5060158400815b)))) (q (q (q (w 0x7920aec8d11549 0x89c02cc05903f6 0x52a0c3c0270602 0x183c14880d11822) (w 0x244c07588ef0bd2 0x6640d08b7d03f6 0x28241528187030a 0x5143ee83010606)) (q (w 0x61e015879d004e 0x1c343fa83a313cd 0x20fc0a2884d10ae 0x9244228b7b045e) (w 0x21320c3c027030e 0x8bc12488450e1a 0xe8c41f8027028a 0x99426d8cec8347))) (q (q (w 0x35c2e241c39102 0x2c2c38288070fea 0x70c42589e1088a 0x5143ee8829084a) (w 0xa941808187106e 0x3ac00688170606 0x127c552820a8387 0x205c3ee88290386)) (q (w 0x68e0d18187001a 0x205c3ee83d50941 0x68c0138249001a 0x70c294849a8387) (w 0x156c2ac88ad03fe 0x3440b80270492 0x70e0d18287030e 0x31f4203810d0cfd))))) (q (q (q (q (w 0x19f43548c3305ba 0x119442680eb0e62 0x68c41f8027028a 0x68c25081c3108a) (w 0x24c2075c00d102e 0x81427d808700de 0xc7c18e8a110492 0xabc284818280df)) (q (w 0x20dc0068817028a 0x128c40b4087830e 0x21c42541a3801a 0x61c143806f108a) (w 0xc7414d8705004e 0x1f74006881701d6 0x27bc0d140879052 0x205c075831d010e))) (q (q (w 0x21e41487dd001a 0xe8c3ba892d0eed 0x21340378845010e 0x205c01387dd1052) (w 0x20fc1438187001a 0x432013c14501d6 0x211429c87f50782 0x3440b88370a5a)) (q (w 0x360818027030e 0x15a2013c5270299 0x170c301825d07ba 0x149432f86750cee) (w 0x7c0f981b70a92 0x86c435834d0092 0x22242f485ff0376 0xddc3af898f0b6a)))) (q (q (q (w 0x1be29b84a707f6 0x10943c7856d0e11 0x34222870701e2 0x9c40f684e4810f) (w 0x19cc2c285a30a1e 0x16d41f386970d52 0x1a8c2f187830e62 0x1c2428a856d0b6e)) (q (w 0xdc437986e908ba 0x1bfc25387070a66 0x3ac043870281d7 0x110c21286ff001a) (w 0x23c407889eb088a 0x10fc37e86f50dee 0x1bdc47888e50e02 0x21e21f86fd0dea))) (q (q (w 0x136c38185151239 0x1bf42c284170b46 0x15b400640eb8dea 0x10fc21280eb0207) (w 0x1aa434b84450e0e 0x1c0429a8b170e62 0x282406640eb810e 0xe0442b8b3d045e)) (q (w 0x1b0c2f384a10e06 0xb9437380af12fa 0x10fc4f580eb05ba 0x1bc458b8701010e) (w 0x110c37e86f513e6 0x16dc38440878e12 0x21e2228707010e 0x105a066c2e50d71))))))))) (q (q (q (q (q (q (q (q (w 0x18d45cb40eb8ada 0x436015824919da 0x1694172815d0dcd 0x21c37a86fd08ca) (w 0x14cc39886a9093e 0x1c242db80870e02 0x1bc401a86ff0e0e 0x51638387090206)) (q (w 0x51404382d11509 0x574468863e82bb 0x5820aec0870dfa 0x5140ae83c1077e) (w 0x27ca0a2c6f50dfa 0x1bf424d841b0676 0x19c437a8087028a 0x127a0a2c6fd0dea))) (q (q (w 0xdf4151415d810e 0x5842eb89f282c3 0x21c37a86fd02ba 0x57604384a3028a) (w 0x127a0c3c0870945 0x1bf40ae818707f2 0x5760a280870dea 0x234a0c3c0871541)) (q (w 0x21c37a86fd063e 0x22c465385788347 0xf620dbc35506be 0x68c5eb81b71436) (w 0x3413085e90c1e 0x2c5c04386f50dfa 0x57438385bd0de2 0x1bdc297802b0dde)))) (q (q (q (w 0x5160a28703030e 0x5760438bb5093d 0x574043814505a1 0xb52043c0870946) (w 0x183c2ea891b195a 0x47c0b4414584c2 0x26d4375415d8242 0x1bfa0c3cc9d0816)) (q (w 0x6140c7832b11d6 0x183c31c82930726 0x1bc42f486bf04c2 0x14f4384800d0b76) (w 0x1bdc06886ed075a 0x1ac042814b0bd6 0x2d744ce81230dd6 0x1bec0c386c3057a))) (q (q (w 0x61e0158b170dde 0x2c542058b5d0dd5 0x61e37d818718be 0xac1808255141d) (w 0x6de2df84968347 0x204c41087d500e9 0x34da0e1c83d06fe 0x8340e189b10b6e)) (q (w 0x7b42dc884283db 0x1eac2dd8d3683db 0x2420f9c1ed03b2 0x52c0a689d70052) (w 0x16dc3f040918056 0x5ec0cb41fd8fca 0x16e43f242058302 0x12841dc8b0b0c12))))) (q (q (q (q (w 0x2fe2278455017e 0x1e6c36f8071034d 0x35c38441a7870e 0x19c2dc85ef0f42) (w 0x19240d3420b8056 0x69e01580670416 0x18fa105c2a10ff1 0x16e436f421b897e)) (q (w 0x16e43cd42378dca 0x1ed211fc02b0f42 0x34dc15a85b900ea 0x7b40ec87a50f5e) (w 0x316c2dd876683db 0x7b60f681f284bb 0x7ce3f285b90fb1 0x97e41185b9105d))) (q (q (w 0x99640885bb1075 0x9c60f0886503bd 0xac3c885bb0f41 0x1e842db879e8503) (w 0xa862568654853f 0xb4641d85b91069 0x1eea14fc02b053d 0x97217ac7ab0b76)) (q (w 0xc1e49c8d4512ca 0x23540f08abb1235 0xb5430b861511ce 0x3418ec18f04c2) (w 0xb7414081ed063f 0x294183428185ea 0x24e4140826509e2 0x99601582a0814b)))) (q (q (q (w 0xa060528cc51271 0x24e4629893d04b9 0xa7a052c281014a 0x1d212ec1ed063e) (w 0xc74140c7950f16 0x7b4015825d079a 0x1d212ec2dd014a 0x97415a87a50f5e)) (q (w 0x16dc41c425d814a 0x1f4403a42a19076 0x12b432a82b5903a 0x29412e802b05eb) (w 0x18c2004307841a 0x65a18fc1fd0056 0x2e0c18f82ed05de 0x97418382a11a8a))) (q (q (w 0x29212ec301014a 0xbd6106802b05ea 0x29417a818f0501 0xac14042f58056) (w 0x2e142cd81348503 0x143c26d81f70ece 0x27441e684a704e2 0x16a42d682150bee)) (q (w 0xbd414081c3056a 0x83401584ad0caa 0x8bc12682510a7e 0x4d60f6825d014a) (w 0xf041b385030941 0xe8c27980668387 0x85601584a10d8e 0x14a425183630aa9)))))) (q (q (q (q (q (w 0x1c410a895b13e6 0x17f431c81c30416 0x8bc12882a103c2 0xa7c0fe81ed014a) (w 0x94c107824d040a 0x27ca0e1c13504ba 0x12b457841e183fa 0xac0f084a10aa6)) (q (w 0x9341028251041a 0x70c16b813504ba 0x28143df40a5814a 0x58424f41358622) (w 0x78622281c38946 0x134a0b1c16305a9 0x48c048420b9962 0xe6c24284451616))) (q (q (w 0x83456d817b1922 0x1014049866103e6 0x11dc09f420f814a 0xcdc17783010406) (w 0x4fe0528661041e 0x8bc0d384ad0415 0x29467b820d0056 0x69c18e868c8407)) (q (w 0x34256822105a2 0x2fc101830105ba 0x1094222858f1616 0x7b4512849f0942) (w 0x198467b81f3047e 0x5fc20282c90126 0xa8a05fc0a5066e 0x101450d84a311c6)))) (q (q (q (w 0x294049866103e6 0x101433081f3130a 0x2fc052833702fe 0x4fc17882fe817f) (w 0x2fc56d81791446 0x24e0528093041a 0x6040bd817f115d 0x2fc4c283c8817f)) (q (w 0x8dc0f98661080a 0xa142ca80a50126 0x101419b88af05fe 0xfd41b2413f814a) (w 0x320412582c9040e 0x2fc1e4813f1446 0x10140f98093046e 0x8dc68b80a50cc2))) (q (q (w 0x24e05284050126 0x29618b84450a0d 0xac0cb82cb1445 0x65e0bf8204827f) (w 0x24c00c83830809 0x2ccc08641a78b5a 0x6412481a7039a 0x69e20285ad0126)) (q (w 0x10141248a09027d 0x69c2d680930032 0x10140fe819700c6 0x65e4f0813f9272) (w 0x30241418b89022d 0x91c33088af08b2 0x65c12482410476 0x16b404980190592))))) (q (q (q (q (w 0x165409f4117827e 0x2cba0cbc2ff050a 0x2fc0f98b9913e6 0x22bc19b819708aa) (w 0x92433082410476 0x4fc2d680930032 0x19bc017822c834f 0x65c22281a7029e)) (q (w 0x8ec33088af066e 0x6401582490482 0x45c09f85ad0126 0x24c1148018832f) (w 0x16e43b241a78b5a 0x30c062827519d2 0x104c1b880390076 0x10944f78107020a))) (q (q (w 0x97c0f98661027e 0x21e42ef8153017e 0xa4430681c30c8a 0x198411f813f030a) (w 0x6403e82370aba 0x19c11385ad0126 0xa9448980d101da 0x5cc13c81e90056)) (q (w 0xcdc0d380890106 0x16b404980190606 0x20c0b9892b03e6 0xc0c19b81a70112) (w 0x24c00c81f3127e 0xe60cb81170b5a 0x314c452896508bd 0x4fc01583030602)))) (q (q (q (w 0x6401c81971706 0x229201cc5ad0126 0x4fc181830103f6 0x641248b830072) (w 0xcda01dc5ad0126 0xec180830303f6 0x1b244d3403b8072 0x24c00c803b0072)) (q (w 0x111c1cc40398b5a 0x24e0ac86ea8077 0x1ed205fc24713c1 0x1eec3d987a71136) (w 0x14bc17485508187 0x27340a640c58072 0x1df2082c301045e 0xbdc40482610422))) (q (q (w 0x1c462041078072 0x34408341178b42 0x1ac0a6814f0236 0x4fe58a88f8820f) (w 0x125a0cbc1b30b2d 0xe424941a78072 0x70e01c85888367 0x16120e6c0390b15)) (q (w 0xe42c341ed8072 0x7f601c854e83e7 0x169a101c0390a95 0xe42a642058072) (w 0x82e01c85a2840f 0x1692107c0390921 0xe42a842158072 0x8fe01c8a48846f))))))) (q (q (q (q (q (q (w 0x1ab2125c0390d25 0xe4357425d8072 0x9c601c873084bf 0x6c213ac0390e79) (w 0xe42f441b18072 0xa1601c86ba8503 0x1afa14fc0390ebd 0xe42da42a18072)) (q (w 0xad601c86908547 0x1de2168c0390ee5 0xe45bb42e98072 0xbde01c878485eb) (w 0x21aa183c03910cd 0xe4437431d8072 0xcc601c8876863f 0x21ea19bc0391355))) (q (q (w 0xe443f433b8072 0xd4601c8880868b 0x10721aac03912bd 0xe420c435b8072) (w 0x96601c825886bf 0x17121b2c0391011 0xe41fd43778072 0xae601c82b886fb)) (q (w 0x9da1bfc0390989 0xe448b42778072 0x10e01c80428723 0x11203cc03900f1) (w 0xe40d740458072 0x1ce01c8072835f 0xd72034c03900d1 0xe413e435d8072)))) (q (q (q (w 0xe6601c83ea84fb 0x93a166c0390599 0xe4037424f8072 0xe601c858280df) (w 0x25c214ec29d1981 0x13c41f7439d82ee 0x25043f043a18842 0xc4c3df835f0a5e)) (q (w 0x1e9c29a87b28773 0xa8c2538c96877f 0x14a402d8462879b 0x6f202dc1ff03ca) (w 0x620ffca31043a 0x6ea10ec5b10a6e 0x72408941bb89ba 0x103c211816a8227))) (q (q (w 0x1e1a1eac0d10656 0x77e3d987b103be 0x1e9a1eec40b1721 0xfae3da87ab01de) (w 0x1e21f8c26104b9 0x55412543f984c2 0x1e1c06687a087f7 0x130c232879f0e22)) (q (w 0xfec3c843fd9622 0xff422684450dde 0x130c588842508ca 0x55431e43fb8e22) (w 0x11b41588a7c87fb 0x334351820b03da 0x1e2439982e50e1e 0x1e7c2618711084a))))) (q (q (q (q (w 0x2c4415a86a90d2e 0x1e6c3d084058f0e 0x111c043843f0bce 0x1e2c3ca83fb088a) (w 0x103e077879a87f7 0x2c4421283fd0f41 0x1c441fd87910986 0x106623580cc882f)) (q (w 0x1bbc226879f0f42 0x1e1c1fd8791082e 0xfee26187111622 0x4fe61a8b8f027d) (w 0x105e0ab86ef0d96 0xcb43c6441d82aa 0x76c00b8a030c0e 0x17e412b88f90032))) (q (q (w 0x118c08d812b0252 0x1e6419587330f26 0x11d4388878705ca 0x1e2c3ca89ef06e2) (w 0x191420982810baa 0x130c212837f0542 0x2c441fd80670f42 0xff420b863c802f)) (q (w 0x1c4421280170f22 0x5e58884c30f42 0x17e447c80890031 0x52c02b811b0252) (w 0x95e14085d5029e 0x2c443d0801701a2 0x95c3d040178986 0x95e0688b110986)))) (q (q (q (w 0x18c3cc80eb0f35 0x1e1a20bc78b0f2a 0x130c3d087110832 0x108e00b879f1622) (w 0x105c217c2e50f0d 0x1e7c21187910e22 0x105e00b84c30f42 0x72c199811d0169)) (q (w 0xac420285cb09d6 0x1e1c33584170dde 0x82c237862b0c3e 0x1ccc3c9842f06f2) (w 0x175435487110f12 0xd3435181b90502 0x1a5c3cf81ed06fe 0xf6c00b870f04e2))) (q (q (w 0xa8432282570826 0x109458884c30f42 0xe9200bc3fb00ce 0x1e2c3ca8457154a) (w 0xe043ab41cb802e 0x2745a342578652 0xc8c21f83f713ae 0x12840a6814b04ae)) (q (w 0x2760918477144a 0x5c3ca878b0396 0x345c59d83008397 0x6641218c9484af) (w 0x26d464e88f88487 0x72c00642b18816 0x1e42199ca1b0653 0x1c44199834d883a)))))) (q (q (q (q (q (w 0x1e541e484008667 0x1bbc0aa87910f16 0x1da21bcc711027e 0x2c84123826b0732) (w 0xe8c3cf8379045e 0x12841e483e50f36 0x5543c881ef08fa 0x1e24399813f0dde)) (q (w 0x1e84261878b0f2a 0x25bc3c841ef8e22 0x1b2c0a981570dde 0x1c443c5879503de) (w 0xd3438841ef8666 0x1e2c3ca829c84d7 0xfd45c6434d84d6 0x7bc3c5879506f3))) (q (q (w 0xfa1c0c33304d6 0xb2c4f98473079e 0xc0c504838112da 0x9ac0f7878b0f2a) (w 0x3201fc333069a 0x1e7c217834d8d72 0x130c3d0879b0a62 0x94c38881ef08ca)) (q (w 0xde401f82470ed2 0x7bc3c587950666 0x25c44e403f84d6 0x128c33483610082) (w 0x1061cd84590592 0x1e2c3ca84750535 0xfc36581530dde 0x25e38881ef04d6)))) (q (q (q (w 0x1e343cd852f0699 0x130c4718063085e 0x1043cf84650f42 0x1e2c0f7809704d6) (w 0x1b2c0a986ef0f2a 0x23e201fc711007e 0x25e4ee82e7121a 0x1e620f7c03f1232)) (q (w 0x1e1c128879b035a 0x4e459d8b3304d7 0x48461d876900a2 0x7bc3c687a1187e) (w 0x7be09f86cb007e 0x7bc14dcc2f059d 0xa6c01f41ef807e 0xc0c1358b3a8537))) (q (q (w 0x1da40a5810905fe 0x1e8414d8c3f0242 0x7bc09f86cb007e 0x7bc06380970f1a) (w 0x1e2c04e8097807e 0xfa084c03f0f2a 0x1732084c109160e 0x814258848d0462)) (q (w 0x19cc27386010f32 0xd4413a867d0d52 0x14c413882a30d46 0x60c3cb82430ed2) (w 0x1e8426187890e66 0xb743cf82b11806 0x2cec0d58303054a 0x2c8412b8a0f0f0e))))) (q (q (q (q (w 0x4243c881590d96 0x48601f80970dde 0xc0c090839d0f35 0x2c8412b8a0f1676) (w 0x1e4401f81590d96 0x48604b86ef0212 0x26c09c413f9412 0x2ce413f8123133a)) (q (w 0x56409f86cb05da 0x25c377803f0f22 0x127a01fc1090242 0xef46134097984a) (w 0x25e04b8aa508fe 0xc7a04dc329160d 0x46c19d410980e2 0x4fe13d88108243))) (q (q (w 0x1e003803d0231 0x2d4a01ecae30f55 0x2d743a541ab81da 0x138a0f7c40b162a) (w 0x1b3212bcc6502ae 0x6c2135c71302ae 0x49423141b18cd6 0x10944cc824a824b)) (q (w 0x1e4400b8b11007e 0x8820e5c4c30396 0x1eea110c3210976 0x1e84384884f05be) (w 0x1e34207879084eb 0x35c534427f807e 0xaea14dc7910f56 0x241c0db42b1895a)))) (q (q (q (w 0x1eac16d83ea85bf 0xca645f86d685cf 0x2e9a199cb8f0785 0xd865c4834d8252) (w 0xa7a1bcc249148d 0xe062958c331212 0x5fc0bd81811701 0xe6e28b83cc8733)) (q (w 0x20941d2c52b1041 0x12f425d88b4877b 0x2bc429d8c68879f 0x5ec25c81810032) (w 0xf6e01584bb02fe 0x2e041ed89110779 0xac0bd818102fe 0x119c53e8236877b))) (q (q (w 0x3ac105812f076e 0x24cc16e86d90d72 0x15b415682a905fe 0x1d3425782a50e6a) (w 0x1e5413087670f92 0x1ebc15a86a90cfa 0xef414085d5001a 0x604015817f1702)) (q (w 0x31ca097c20d02f6 0x1a1c0ea85651912 0x208428b839b094e 0x1d9c3e4874d095e) (w 0x1ebc15a867d04c2 0xef4142868f001a 0x134c634818b1702 0x5fc25c84bb030a)))))))) (q (q (q (q (q (q (w 0xac3ca818102f6 0x5bc05985c68417 0x15cc17181db0ad2 0x184c1c0839b094e) (w 0x9843e4874d095e 0xa14347802b0f2a 0x31a40c5820b1042 0x12e425d818509a6)) (q (w 0x4bc534891b0042 0xef4140860f0f2a 0x1ebc0158b81001a 0x6040bf817b0ece) (w 0x13fc1ea89a28043 0x246c14982a50e6a 0x645788c69031e 0x1d9c25d84b90042))) (q (q (w 0x1ebc3ca800d04c2 0x1a3c2e782810c1e 0x5fc5c083bd050a 0x860bd81810056) (w 0x2bc4634827b1041 0x2e0c488822f0032 0xa042ff8021104a 0x12e43d78b81077a)) (q (w 0x5ec01587950976 0x2bc2010c18102fe 0xac25d817b0972 0xcec0ca8a688167) (w 0x246c55d831e825f 0x14c4140860f020e 0x203c1cc83cf104a 0x2cc634818f0042)))) (q (q (q (w 0x6040bd817f041a 0x2ce3d7802b0f2a 0x1e54140860f025d 0x53c06888c10236) (w 0xe640598019011e 0x20941d287af0056 0x34010880f079e 0x194c06b87468167)) (q (w 0x60415282cb0522 0xe643ca817f02f6 0x1bf40158021101e 0x3141c5831e825f) (w 0x1cd450384dd09fe 0x1e5414285cf031e 0x2cc3f680190a7a 0x1ffa105c02b0732))) (q (q (w 0x13fc265832b066a 0xa4446680d109ba 0x173c10582a5025e 0x14f414082850c1e) (w 0x1e540c780b30fda 0x8440783990032 0x42436c412f8056 0x15545c183d3045e)) (q (w 0xac3ca84bd0976 0x2cc3f68021101e 0xe6400c812f104a 0x2bc440e412f8056) (w 0xac25c84bb025e 0x111c165412f82f6 0xe8c63284a31266 0xcac31b83930932))))) (q (q (q (q (w 0x244426882a3104a 0x5fc0bd84b90302 0x1fb401583990976 0x203c329812f0166) (w 0x794112420b8042 0x896097817f048e 0x128c497842515b1 0x1b641ec83af0932)) (q (w 0xc019802d044a 0xc94190832b068e 0x194c41684dd0a7e 0x82c6348021101e) (w 0x5fc05987ed0a6a 0x20c2016c18102f6 0xe6436c83af0eea 0xce05987ed0056))) (q (q (w 0x23cc03b80550451 0xcd406f80e70216 0xcc49982470596 0xc9419084dd005a) (w 0x4bc01587cd064e 0x844078653105a 0x1fb429a820b18d2 0x6040bd817f0166)) (q (w 0xce488812e805b 0x2084019802d1049 0xb403588ba805b 0x46c19d800c80ab) (w 0x283c16e814d0f5e 0xac3ca818100aa 0xcc412852f0ca6 0x2cc3f68021101e)))) (q (q (q (w 0x882016c02d00d6 0x15601680b30972 0x128c212872f0829 0xcc412877f18ca) (w 0xcbc1428643025e 0x15463484f30746 0x5ec0c0817f0e8e 0xe6415186370fda)) (q (w 0x2ae40158021101e 0xdda03bc0b3005a 0x53c25180d1084a 0xe64192832107b2) (w 0x1fb40158021101e 0x31a401687470166 0x6040bd817f00aa 0x8603b806b0066))) (q (q (w 0x324c08d833b0f5d 0x2cc0168ab90f2a 0x31f416e800d0056 0xa82010c12f0042) (w 0x121456d402d874e 0x15601080ae8067 0x1de01082791725 0x2d32057c24d03b9)) (q (w 0x2a6418e8281022e 0x37e01088f08167 0x223a073c02113d5 0x8423d410b8042) (w 0x4be01086c6822f 0x2c2a0bdc02110b5 0x84471417f8042 0x776010833e8303)))))) (q (q (q (w 0x302a105c0211725 0x844f942218042 0xa560108294844b 0x71218fc021184d) (w 0x841dd41c58042 0x54601081508643 0x42136c02104d9 0x8407440118042)) (q (w 0x18e010806281d3 0xfca03ac02100e9 0x841e443258042 0xa76010829c864f) (w 0x2e3201dc0210075 0x8404e43358042 0x25e0108096813b 0x30aa003c021000d))) (q (q (w 0x51400640218042 0x8cc0c68162867f 0x1a410b840d023a 0xcfc00c81d900e2) (w 0x1b5c14085ff0baa 0x7741e585fb0fd2 0x316c15281e9015e 0x1f1c5048b330606)) (w 0xd4409880d0f8a 0xc8c015879105ca 0x15f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(3,7969768143101006848135),(6,114),(8,103915124400275),(10,657604719695413264),(11,977381185167450166),(12,11677450286),(13,67963555881682433734205539306254295058),(16,1013431426757615810),(17,10268778631),(19,56826155056903920744022155),(21,183),(22,4058675554468357455894),(25,9187559531377530880144),(26,516155),(27,673463562802440916150704545799),(28,63145794036039231774494875204129857584),(29,1013428126678720657),(30,1008889889078853665),(31,12214255649),(32,1121520017105690768),(33,510078449605699386315834376224),(34,36574286183411974834413593),(35,1414234198319259698),(39,113811198713995),(41,1085491219214647472),(42,1013428126678753425),(44,851277098341720230),(45,1941675),(46,203543699298603833271004418297796624095009789440016390),(47,13651113095330943262770),(48,851277098341736614),(49,132506252230809),(51,14362787926),(52,4058765614365538639898),(54,103367622153040725921095702),(55,11327920130544305618217787722030965290764719144994),(57,3800385095994014294027),(58,136905372737730),(59,810744701695361181),(60,481917599077490714),(61,6494042137350181625991),(67,123709487775768),(70,1040445325188653191),(72,7896134300738774040720),(73,45944568216195854193926161),(74,86321931640974),(75,1013428127551471773),(76,7932780074412939157537),(77,123707273224246),(78,8302012220953280618648),(79,14362001441),(80,98967925956720),(82,9187514500331140137155),(84,65591900248762061748813964),(86,75264524642109966758838415),(87,4888615373581594620817602240798749),(89,569514684466248475120794722346),(90,2028471242300489109506482273075206),(91,114852565094406983399596124),(94,74959156763271189135605788),(95,136900942962833),(96,9150634513636217192623),(97,8855364950234298269744),(98,4169432579005372416048),(100,99516339609744),(102,309521584070634994751219654685),(103,113811198189639),(109,4125806661722910743014263376384913609589063714),(111,1013426478418354370),(113,1040455772025577647),(115,1013429227600052418),(116,1013430876330541209),(117,37783396492999086156791868),(119,4169401058206027333664),(120,639039),(122,8855473096552094556231),(123,113643639274792352479641625),(124,72845455409661261185933454),(127,93696215411453014768295958),(129,8389599349),(130,91280836050291037397442602),(131,4243246565351492018191),(132,3800385093794521276433),(133,9150666051479267770566),(134,1117025214309720216),(135,12618117929805699014681),(137,15637799081),(139,1121515618656944322),(144,5719008637284275150903),(146,14765236371),(147,100949475365906288218857486),(151,1085491220020125890),(154,132506252238926),(155,136905372786883),(158,156548666258980209387730866219538066784262),(159,6125857220424669676987534625079343),(160,136351254282392),(162,1072109273214080734491128037431),(164,1008923974476578905),(168,8892375600152152965314),(173,136903694680169),(174,873792346491412614),(176,9187559534127987933328),(179,132502896615563),(180,873792345753075846),(181,1753174),(182,124804368777350),(183,14905419600110310195234),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(189,121510599205058),(191,9187491977934554128578),(192,1013431426220679362),(193,4464621029226359275576),(195,1008924524231794712),(200,2089335797133173826439968242941962),(202,499769),(203,886440331730425450147913187366),(205,85221144215580),(206,126034796605192810220724249),(207,1080917242319331386),(209,9150666027836277719184),(210,8523413684433464967302),(211,1585320401054597152),(212,1035927981128999046),(213,1008924524165546080),(214,37783101309046414865981457),(215,8276094665860160089353458796740640),(216,1000369195234265582234898202696),(217,1585320401323098144),(218,886401642377635721902182555727),(219,12987052816778656350240),(221,886401642377635723551718563878),(222,1121528813869990059),(223,70427603770432002836521102),(225,1693419988130136120),(226,12617941163),(229,119309226369078),(230,1693419987324829752),(231,128102769434758),(235,8744765601171123798112),(239,108207347177501578609770543),(240,9187559536327413842064),(241,11678351531),(242,11544125578),(243,11678343306),(245,126451555524666),(246,1693419988130267224),(247,123159731904608),(249,1693419988130267192),(250,1035927977571672118),(251,16712007861),(252,37782990583546526291984413),(254,13577312605488510795824),(255,9187564043226314039467),(257,13577312605488510992464),(258,1711436585126035516),(259,13577312605488510992432),(261,810744701695393960),(263,1585320401323098192),(265,1117010915222438008),(266,1711436585662906428),(269,9187491980134047211720),(270,11677851755),(271,103365838463119),(272,98967590625448),(274,123709890822338),(283,13577312605488242360368),(284,107212048482320),(287,29319698144468883111936022),(289,127005338443921),(293,4058720595963397259296),(295,36574064763935746616180768),(298,1080963428250927248),(299,54408008319310177917214753),(300,11142869348493644128270),(302,4058562950183015301142),(303,36574064718886004769308697),(306,136905372786862),(307,309519165923789306371334471709),(308,11437814574651831443511),(309,702640713217032225),(310,9187564043223227007144),(311,9187514494833447780552),(312,27716862014),(313,594276508784283039207630487696),(314,74960116115565159908040774),(315,529885490529413375893036318752),(316,11745468573),(317,91277847448039477437923375),(318,264950301457015742814237351950),(319,72543814246064357064032310),(320,28991930430),(322,28186624062),(324,113261912383542),(325,12322920488329584156742),(326,11437526291494759424041),(330,8302030247998388715677),(331,8855446057364291846193),(332,11745468558),(333,767590530917966999241062023193),(334,123708078497937),(335,27918188606),(336,28723494974),(337,28455059518),(344,1044962121505972430),(345,13892821131),(346,27716862011),(347,127005405601927),(348,12987052816778924843040),(349,8560329705974331482318),(350,1286279),(351,127006881923177),(358,33249039104112804036288529),(359,1286294),(360,4058720593763837132832),(362,1414163272303001642),(363,132506655137993),(364,13087727702),(365,963853889651286074),(367,12655011423451884421152),(371,594278926599015239823334522912),(372,4243233078742872473638),(373,13355938164155175641165),(377,16107036751),(378,13577312602188029493265),(379,4058720595962860388384),(386,9150666051479267909830),(387,481918149437308975),(394,827009236169686802116526080079),(397,1013429227600052344),(398,4058562945784431853606),(399,1013428127618662594),(400,98967590600871),(402,1085491219684491458),(403,1121520017038917777),(404,8264825971336050040848),(408,495428948319354906),(409,96217603448890),(410,1121520016233693378),(411,34760565381070958293868591),(412,684613670927802423),(413,4243246565901516333082),(417,9150418326558640300184),(418,34155991790794802261778449),(420,11437733490063571353655),(422,10402971706),(423,127008828481743),(424,4464607518977232977976),(425,1035945575999725773),(426,14020088505352482938909),(427,8855473062466562695215),(428,1049465171511795918),(429,463901001343385614),(430,871584749544235018415329902624),(431,4685796227187585439156907070922774),(432,96217670557754),(434,4243246565351491977242),(435,9150634525732053311656),(438,1486230763086635018),(439,9150666051479267508390),(441,1932092624492707862),(443,3800425643785434152982),(444,1121528813870252207),(445,1040450275608043655),(446,4058765635257266323498),(447,4058680060816763895830),(449,16174743727),(450,9187564042673739710639),(454,118761685377159),(455,12322920481182758551622),(456,235310925070398),(457,12322920481182758518798),(458,12322920480632667160590),(461,309519770608118604761708085290),(462,132503567728809),(464,136904835711087),(468,702641815950508060),(472,111225787599531549473382477),(474,16175136941),(476,38385637044950992860495099250960703510),(479,13825335354),(481,96217603391546),(486,34760676084064395414978602),(488,1117015867252219962),(491,72846488503903778604712080),(494,8265109705263225643104),(496,616566985941785177053134708909),(497,111838108835827811588161620),(501,72543814246012678272663584),(503,15436726383),(504,34760675876872421122695190),(508,4243233054552609906714),(510,37782990583550924338470937),(515,114861530230040104836759632),(517,14429593735),(518,747749033136291575730863915022),(520,1540279456911474758),(521,1540279456911474710),(522,1540279456911376406),(524,309521584070634997499998724125),(528,16107815023),(531,123314123386405015691821122),(538,103365435662481),(539,127005338452103),(542,12349464745),(552,15101198429),(553,1121523865061097589),(557,9150598488137800417432),(559,8486322025807343861928),(560,657605269786771562),(572,12685000875),(576,12987016787981637378080),(577,12987052816778052313120),(578,16711876777),(583,12987070831177098764368),(586,85769491177500),(588,12322933991431280402446),(598,227),(612,106663836237958),(614,108202919603130170765598758),(618,932341339932147846),(624,55616786497414924738887814),(630,13282196222757367775272),(631,80274080710762),(633,12322888959833724805134),(634,132506654736553),(636,16711999657),(638,10268844138),(641,132506722214096),(643,1035946675981107400),(653,9187564043226314367183),(672,7379494858986439647366),(674,109411845440759197577207819),(689,8560329705974532849870),(691,136904768725208),(695,1040449725315375251),(696,9150292205975515480184),(700,127558852591782),(701,299615645461891783584133873686),(720,8486322008206566809616),(725,131956428611680),(727,16711540905),(729,11745435801),(736,8523413693780991590574),(737,14351864145614343323654),(740,14315123789751604543522),(742,13577366650333239574576),(743,3449191),(744,14429839495),(745,284752808613717738307371589654),(746,3547451),(747,123709555286161),(749,3547409),(750,11585037196439035723823),(753,37783396492997436956704830),(754,14647165183078376472610),(757,11745312907),(758,16174743697),(760,9187491977384731058360),(761,127008090284167),(762,123709823836313),(767,3547439),(768,2535600817311215543840439949131810),(770,3383607),(771,2332724718724998253256490438705158),(775,3547447),(776,13356523686532559257642),(780,13872496542762679066649),(781,1085495067505197165),(782,1035908187906162790),(783,14942313105852063088706),(786,1080944184179867760),(787,702641815480746012),(788,1116972981198831736),(789,15052993570294320398402),(791,80273610948714),(793,7600743172038122463310),(796,3514703),(797,3187027),(798,37782990583550924338495517),(800,3383639),(801,3449175),(802,3514711),(805,14497276051),(807,9150404798711757217846),(810,9187564043226314096814),(811,8855473083357954695207),(817,13825441903),(819,309521584070553912365539541018),(822,1117010365533331514),(825,3481963),(832,14497276099),(833,3481969),(834,103915594293390),(837,12987016787981636935697),(838,1080943079298834479),(839,3449203),(842,13960339527),(846,12987016787981636993041),(849,37783396492997435614281784),(858,4169401060405654708286),(868,1433739),(902,4612194984014522073136),(912,100949106403997718168330257),(924,80273610948666),(929,927821796849270862),(930,1035913684591624253),(933,1008886590141939808),(939,8117522241875204046988),(945,309520072839564486373655674928),(950,14429577351),(954,4612194984016132833342),(957,96218408689806),(980,15033172031),(1022,16174653597),(1045,1425454),(1065,100949475365906288218857546),(1066,131956832059503),(1067,37783101309046415067316241),(1068,9150269686871960772624),(1070,13960241230),(1071,131956831797359),(1072,4612194984015730008106),(1076,9150621011629736509529),(1078,3449209),(1082,13872496542763753201752),(1091,61149356153906950567452909233089814576),(1092,3481959),(1099,309519165923712734181814820878),(1101,37783101309056311812931632),(1104,14497276057),(1105,16108011631),(1107,7637848342013284106256),(1108,1035951067315855456),(1109,100067437764751),(1115,309517654397539365418002784281),(1116,132506252411087),(1117,14429659278),(1118,14429667481),(1120,13892968602),(1121,963850593868234838),(1123,657604169671082030),(1124,1761343),(1125,3514721),(1130,3449143),(1133,80273610948732),(1134,103915929870492),(1138,127008023118031),(1139,3481903),(1140,1261661),(1141,15503769766),(1148,819735405792378934),(1150,1080987069696835665),(1152,36574064763938495865159742),(1154,9150593984536427307062),(1156,3416445),(1161,113811266068650),(1162,14315123807345938333762),(1164,10537345171),(1165,11437499272096421175334),(1168,14430003350),(1172,1044962121573064870),(1174,16711819465),(1177,12349464721),(1178,8523413693231168536710),(1187,123708951339206),(1192,12618009843414642122777),(1198,16107552879),(1200,123156980162656),(1201,3383659),(1204,127007553347719),(1205,91282385702865980080119822),(1209,297137346941367964621597106216),(1212,103916265373852),(1217,132506990739631),(1219,927808051544481870),(1222,10335928343),(1223,3416435),(1226,55617118538808251510825103),(1230,1286286),(1232,11208343687),(1233,13651153631026661179442),(1235,11879669898),(1239,132503500562588),(1240,136351119769643),(1242,14429692051),(1246,810742502202212376),(1247,108202919603130169624551471),(1249,13892763783),(1252,1666466560019808306),(1256,3416427),(1262,13892788359),(1264,16711549081),(1272,101716571005070),(1281,13893157039),(1284,1482928),(1289,136904768684244),(1291,8486511180284925698087),(1293,15101264077),(1298,15101296841),(1314,13356005721448725102666),(1321,127008023109782),(1323,13577312604388730871887),(1324,12215238719),(1326,12349415569),(1332,11437499272096421175318),(1339,13960339591),(1341,1441849),(1342,2535600816102142132265419658395682),(1347,15101198541),(1350,13651707639209487368242),(1353,1040455772629491847),(1360,127008090284239),(1361,1228939),(1363,136905372664009),(1365,12416393279),(1367,47153715432770366409023521),(1369,1044962122311327951),(1371,499761),(1374,111225787599529900205940815),(1376,12617908281),(1382,13892763793),(1383,132502963167313),(1385,11437620870935627620390),(1387,2535581007851665260734022372622370),(1389,1080965077316993168),(1391,13892821137),(1398,127008760471591),(1399,136904768684185),(1403,16174776465),(1411,15101264029),(1412,13892796561),(1414,37783101309053563100954672),(1418,1187979),(1421,1121523863249158325),(1427,131953610055734),(1430,96218408665226),(1433,11812544665),(1434,12147990681),(1435,11611119761),(1436,12349513885),(1437,851280396406726710),(1441,127005338452137),(1442,6715258919705907961910),(1443,66498447057536491931697290),(1450,113811198763143),(1453,96218408771726),(1454,1761427),(1455,127008023109807),(1457,1035946125620854918),(1459,14027432090),(1460,13893157003),(1462,13893132463),(1468,12322934001327489499150),(1472,819754099772031039),(1474,98967590600762),(1475,11745280135),(1476,11745304711),(1477,8486335539904828006570),(1479,1253523),(1483,132506721845420),(1486,98967590600810),(1488,12416573609),(1500,12987016787981905813536),(1502,846763051541749900),(1503,96217066496016),(1504,136901614207082),(1508,79172958330896),(1512,15100256345),(1518,136905372336297),(1522,131957033476281),(1523,13355929156955920621615),(1533,118761685573767),(1552,6457112607209724887118),(1560,1695883),(1563,927840490828922958),(1565,10537255051),(1567,11745337483),(1568,8486430115490425069607),(1569,15435948079),(1577,16712081577),(1580,100059182391339),(1581,1008905284121591904),(1582,47153494062834282639663137),(1583,702645114417979425),(1585,792729753228525706),(1586,810742502202146832),(1588,1035926881885814886),(1589,13651108582381641228307),(1594,1035886192102858791),(1596,13825335343),(1597,109412398870107956040917039),(1598,12617900177),(1600,12617883793),(1604,122408351372412926619615298),(1609,11745312913),(1612,13892968595),(1613,8523413693231168536719),(1614,10537279627),(1615,117581687070618017579319380),(1626,96768768688143),(1627,16711590045),(1635,262474119626695491017844785186),(1637,131955220668463),(1638,1286159),(1642,1121528813870317752),(1646,7600747692134249873486),(1653,707150363447312490),(1660,131948911910955),(1668,1116976276981882938),(1671,1116978477548707933),(1675,16711491729),(1676,7600761203479598972961),(1681,101166680875153),(1687,14765236363),(1698,16175128745),(1700,851272699087102058)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2261232 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47618382610019 0x204c05782490032 0x1e4438e82e5006a 0xb9408e40af8056) (w 0x135a08ec02b0f22 0x5d44b480310aa6 0x94c61d80c9029e 0x47608e881a8193)) (q (w 0x1c43f480c90e3a 0x61450b821700d6 0x764140831d0bfe 0x644b086d718b6) (w 0x9241288253049a 0xd440987c7045e 0x62038c7ab0056 0x3fa064c035023a))) (q (q (w 0x46c03440ff81ae 0x324409411d85ba 0xc0c1ce8c5a8193 0x32438e87fd1412) (w 0xc0c5d0820a8193 0x6363fe81639412 0xf841eb80af0595 0x75c1da808f00fa)) (q (w 0xc0440d8c5b0d0a 0x2e84064802b1412 0x1c43d580c9031a 0x2f740de81a8815f) (w 0x2bc18140c98056 0xa6c033407180e2 0x2e3c5ae86fb001a 0x235404180890e96)))) (q (q (q (w 0xd4409852b050a 0x61456940af8f56 0x14ac14288d516b6 0x1eac0388035102a) (w 0x6f601587911026 0x6f4057c0af1029 0x2ba0dec02b00e2 0x6f40a6802b00e2)) (q (w 0x8bc16e8038815f 0xe6152830305fe 0x14ac138867d0d52 0x206c40988150b56) (w 0x1ea403880af1032 0x316c26d8b1a837b 0x8bc120823b040e 0x19f40de830305fe))) (q (q (w 0x16ac29587a904e2 0x2bc1528071102a 0x7641be40af9026 0xc3c185882b043a) (w 0x10420dec7a3006a 0x1f140ab842b05be 0xf141e087df0d9e 0x8ac07c80c90746)) (q (w 0x63404789130e2a 0x326124830d0612 0x32207cc27902c5 0x2d7c3e040c9850e) (w 0x236124808d0192 0x18e40e88cb50729 0x14d4064c2a106fa 0x6f4124808d0f7a))))) (q (q (q (q (w 0xc2c18487a3006a 0xc24064408d861e 0x32629a830f0616 0x1da0ebc1171541) (w 0x2bba03bc5b3166a 0x2343e941dd89e2 0x85e01a87a2811b 0x9243d180350191)) (q (w 0x14544c140c98fa6 0x19cc263850d09b6 0x3c414282a30b9e 0xc3c18583090192) (w 0x2343e787d30a66 0x1f8a046c7d3037a 0x14ac1518673148a 0x1f5c187830b0fa6))) (q (q (w 0x1e22046c217011a 0x8aa046c08d0056 0x1ea064c199048a 0x102c2b8407b847a) (w 0x7ec11041bd936a 0x8865558382842f 0x282418180750685 0xed2115c2490056)) (q (w 0xe745c082cb07c2 0x9241808a090606 0xac52c82210056 0x8ce1208b808443) (w 0x8ca11ec225093d 0x8ce0158a590476 0xcb4522836b0c0d 0x109420984150abe)))) (q (q (q (w 0x258c3d58037093e 0x11bc23585db0c82 0x1d8c344867d08ca 0x1cdc28b85cd161a) (w 0x19c06b87bb0f5a 0xebc01587871192 0x88401a87b501e2 0x2ce438987b302a6)) (q (w 0x8bc12382330d9a 0x296417f830305ba 0x8ee01580350de2 0x127c26d8abd0f55) (w 0xcac232830509a2 0x2424341810f016e 0x1a6434f87b10c82 0x19b407b857b0d2e))) (q (q (w 0x8843da80f10f72 0x19c37880d70f76 0xa9401587871192 0x12b401a87b30476) (w 0x13dc5f2823c816f 0x158c2b3849c81ef 0x22da07bc0f70576 0x8f601a86f105b6)) (q (w 0x8f43d580f708bd 0xbbc0fd82dd0e26 0xb1c1198b810602 0x12b428b80b70586) (w 0x296407883870f66 0x1eec3d282210f6a 0x8ec464802b006a 0x2dc1b08332816f)))))) (q (q (q (q (q (w 0x34015803514b2 0x2de26e81cc806b 0x57c0b284cd0ea1 0x10c1d6832881e3) (w 0x6da07bc03504ee 0xd414041658856 0x88621681a6836f 0x257415188e70209)) (q (w 0x4a441e830705ba 0x1e6c13080350032 0x3400c8cf90056 0x41664c80350f6a) (w 0x11e113804705f5 0xa9417f843d0021 0x4a40a580d104ba 0x1ed4015879b04c2))) (q (q (w 0x2052119c035001a 0x3de40287f301ee 0xde046803700b9 0xdc1d18a870669) (w 0x211c181822f01ee 0x97c15282ab054e 0x1ac40286df04ba 0x5345ae8c9301a2)) (q (w 0x1d6405880130296 0x4143f981291046 0x2e3c38182b50bb2 0x1ed4015879b04c2) (w 0xd41198727001a 0x54c64986de806f 0x4a41198727006e 0x24d201bcb8f0e06)))) (q (q (q (w 0xa4c0c28657095a 0x140a58b5d01a2 0xa1446a81050252 0x1ed4015879b04c2) (w 0xd401b8019001a 0x660828421000b 0xde01a818f01fd 0xa3a02ec0350431)) (q (w 0xd414840b1806a 0x41601a829281ef 0x1a8a10cc0350495 0xd412e4233806a) (w 0x8f601a82708477 0xa12120c0350d69 0xd414f4245806a 0x97601a82a08497))) (q (q (w 0x212fc0350545 0x23430f4001811a 0x9de046891484e3 0x170a140c08d0c55) (w 0x23400d4285811a 0xa1e0468ad68037 0x1802147c08d14f9 0xd41684291811a)) (q (w 0x64604681908527 0xba214dc0350ee9 0xd417b429f806a 0xa8e0468c888543) (w 0x1c3215ac03510ad 0xd418e42c3806a 0x60e01a818285a3 0xd4216fc0350689))))) (q (q (q (q (w 0xd431e42e9806a 0x3be01a80ee85ef 0x2402182c03506bd 0xd42f14309806a) (w 0xc3601a83768617 0xdf2187c08d084d 0xd40fc431d806a 0xc8e01a837e83f3)) (q (w 0x10a194c0350721 0xd40224043806a 0x6be04681ae808b 0x2f213ec03504f9) (w 0xd416640bd806a 0xcb601a889a859b 0x1be046803500dd 0x312046c0350185))) (q (q (w 0xd412740c3806a 0x3ae01a80ea818b 0xb9a059c0350165 0xd420c424f806a) (w 0xcce01a839a85cf 0xff2066c0350199 0xd4016433f806a 0xd0e01a83f0805b)) (q (w 0xf321a2c03507d5 0xd42064347806a 0x9fe01a827e86a3 0x3fa1afc0350771) (w 0xac59d4035806a 0xd1e299834681ff 0x6ea199c52d0665 0x2c01341bb8a56)))) (q (q (q (w 0x9e01583848017 0x26ba0d4c1770351 0xa2c1874361873a 0x6e06c84090036) (w 0x146427682710cd5 0x36611b81fd0372 0x60624f81810945 0x8ec12e856106e5)) (q (w 0x6e615780d7008a 0x1bfa187c36b0a89 0x521b9c6db02b2 0xabc37b40938126) (w 0xa142e443778fee 0x1f404786d2850b 0xacc4d084d486fb 0xdfe1be86d31932))) (q (q (w 0x9243fe8a0918c9 0x14bc1b986df0332 0x3ec62f837f0a72 0x5740a6437f82b2) (w 0x6642f6883482bb 0x1ff417941998382 0xdfc50481990416 0x91c392852f0a72)) (q (w 0x6661bf81550a6a 0x706566802f09a9 0x3ec68c8c99009e 0x326415981c0809f) (w 0x51c0998af68383 0x940178855014e 0x704123807d0342 0x8a40e087bf02ba))))))) (q (q (q (q (q (q (w 0x664027807d048e 0x1f43bd402586fe 0x13545aa814e809f 0x1b4c64c82b3014f) (w 0x13c62f815906fa 0x1b720a3c0fb004a 0x9402781470a6a 0xb1c136402582b2)) (q (w 0x51c27a82ca828f 0x94c3fe85ed1412 0x1fca0a3c02b01f6 0x14c429e814715be) (w 0x4cc05541479056 0x2bdc03f8b09078a 0x51c42f87ef04a6 0x1c94415853b0a7a))) (q (q (w 0x1b74012821d02aa 0x960ac8025043a 0x9438089190c5d 0x2ae15e821d0566) (w 0x29e0478c99014d 0x26f2055c2b30156 0x32412487fd1412 0x14bc41586ff0e06)) (q (w 0x32637b853d0a72 0x53a03bc24900ed 0x20ac29e8c3b19ba 0x1dc2104095812a) (w 0x189204ac0c9012a 0x22448c87430a5e 0x2cca041c0770106 0x2cd461b808984a2)))) (q (q (q (w 0x20ac29e8ccb0ffa 0x14d438040838106 0x2ac04a80830dee 0x14bc3694083804a) (w 0xbbc1768c64812b 0x14d41be82988157 0x1c62064c6dd043a 0x1c9410e85351226)) (q (w 0xc040fd80c902ae 0x2241608257049a 0x3172064c08318be 0x277427080dd1862) (w 0x1b7206ecc5f0e32 0x95c14180dd02ae 0x20ac10e824d0a7a 0x3241c1830305fe))) (q (q (w 0x3260418c5f0112 0x32436f852b0db9 0x55c24a872681bb 0x20e04180c901ba) (w 0x46c46a898d0209 0x9840e88365048a 0x136411181850e72 0x3260b681690622)) (q (w 0x136406485351841 0x18bc0b4831102da 0x38c0f340c983ce 0xc440b680c90f16) (w 0x1f62064c00d02d2 0x14ac29a80dd826a 0x5a45b687be81c7 0x6a4596413383ce))))) (q (q (q (q (w 0x133416c413583ca 0x4d444484a7030a 0x3412f862f165a 0x1ac30e81330a72) (w 0x51e0b480c903ce 0x48c19882e50c4d 0x13cc461415d8236 0x1f842ac80a50746)) (q (w 0x189c19980cd0fb2 0x119423b862f134e 0x574231800d00b6 0x74446d825d0c72) (w 0x18740998539070e 0x5a40648739028e 0x1f6464983d6814b 0x269c46d833302ba))) (q (q (w 0x744006805b0c5e 0x4cc29c83870632 0x3240f387390c3a 0x87a052c0a502d2) (w 0x46c16a814d05ba 0x3260e8836504c2 0x1a5c01a8aed0399 0x105432386410c1e)) (q (w 0x35c25683050656 0xefc1744133855e 0x3dc0c284d309b6 0x198a0a3c4ad14d2) (w 0x1a5c0db81c30ada 0xcf40a386050c1e 0x4cc03382af060a 0x198a0a3c4ad0056)))) (q (q (q (w 0x70c26d856d1566 0x183c34b81b7039a 0x5020aec4ad0c0a 0x3ec2108249031a) (w 0xd243dd41698afe 0x8cc17484db09a6 0x5b4529816882db 0x12b40a380d102ba)) (q (w 0xac0998067055e 0x51e00980a48267 0x5762058b5d0751 0x10ec022416998be) (w 0x1120b6c6e31792 0x236c21d80458ada 0x5b42058c9d037a 0x94015803f136a))) (q (q (w 0x5540b4800d02b2 0x5404c89c282d3 0x246c07e810482db 0x24cc41540fd84c2) (w 0xcec0ca823a8333 0x46c006819584c2 0x1fc566814d01a2 0x26d4159816c8343)) (q (w 0x66c0a6416d98be 0x5b403f840b0342 0x564012802b007e 0x2cdc5c2416d82aa) (w 0x345c0aa8713196e 0x225c317419b82d2 0x327411780a10756 0x32050c82b196e)))))) (q (q (q (q (q (w 0x28418182a50686 0x324c068806b11b6 0x26d464e814b029a 0x2cdc61b81230816) (w 0x94015803f196e 0x5a40cd8d1702da 0x262050c15502ba 0x41204cc14f1876)) (q (w 0x6dc13085a10c1e 0x2c055803d09f2 0x340a5809301a2 0x2efc4158123057a) (w 0x317c65b89b50132 0x121c015803f0142 0x61c0b48159004a 0x21c37d400b890e))) (q (q (w 0x24e4da83dc810f 0xacc0d589c30e95 0x6b440a4099936a 0x1b5c3d5881300e2) (w 0x30fc415881b0126 0x1fa4091814b0356 0x1b5a049c00b0132 0x24c38e815303de)) (q (w 0x1eea049c00b010e 0x18ba022c7b9008a 0x2d741a6800d07f2 0x102c015811b007e) (w 0x28c22285f08133 0xabc17f83030c52 0x34130823b054a 0x1fc39c87430a7a)))) (q (q (q (w 0x52c0a680d101da 0x21c015803f0132 0x2c5420580930016 0x1b340a987128133) (w 0x111403a80328143 0x98411d82a510b2 0x4b40a980a1001a 0x2c043802b007e)) (q (w 0x3440078099041a 0xce049812b0296 0x12143918cd515b5 0x3f4395818f088a) (w 0x8ec30782a5055e 0x8340508261036e 0x1d5a051c02b007e 0x28c583843f052a))) (q (q (w 0x2c0438033001a 0x52c068800f0132 0x4ac0a680510126 0x54c23b87188067) (w 0x14f466586d3025e 0x4ac0a680850066 0x24c0058087001e 0xaf43a140338132)) (q (w 0x37404b89b50a7a 0xc7a028c53d0a62 0x1b7c45383c1128e 0x14439281530da6) (w 0x14c410e853b01ba 0x14610683ff0a7a 0x54412888e506cd 0x4bc0298443088a))))) (q (q (q (q (w 0x1c9a029c3c11172 0x1b6a042c6df02a6 0x239437188590306 0x25e2518425088a) (w 0x28e06f843f0301 0xabc0c14097812e 0x239439587230157 0x28c2518425088a)) (q (w 0x14c042809702a6 0x2c043802b007e 0x1c9204bc0990126 0x1c64362872d035a) (w 0x2c04380990142 0x33437140a3812e 0x119400681610dca 0x237206ec49f0946))) (q (q (w 0x11140d1814104aa 0x14fc051815301ba 0x24c0198051041a 0x2c04380990142) (w 0x286c1924097812e 0x25c042812f0042 0x264049800b010e 0x1b440a98716812f)) (q (w 0x2640058087012e 0x3411987e4812f 0x1a04212831b055e 0x21c015803f0632) (w 0x272051c0930016 0x28c04ecb070056 0x21c0198051012e 0xce04c80930016)))) (q (q (q (w 0x14637281530e59 0xe1c02983c110b9 0x1cac0a986e280a7 0x91c03e8228812f) (w 0x3c0098009014a 0x14e41af87d08027 0x109449080d10146 0xc445b687bf0d02)) (q (w 0x2c043802b007e 0xad204cc0331056 0x24b410d40a3845e 0x54c04a80cc814b) (w 0x5041248085017a 0x3402880a5012e 0x20ac04c809d0142 0x128c00580870066))) (q (q (w 0x604049849f08ca 0x128204ac0990126 0x24c04c80950042 0x1b740a987248043) (w 0x1440a0822f0586 0x841d183c7010a 0x27404a844501ce 0x264049800b010e)) (q (w 0x25e40fd82288017 0x31f4123807d00aa 0x26400580219266 0x2e04980331056) (w 0xce39680bd0e4d 0x1592028c1850209 0xbea02ac28d198e 0x2161628111038e)))))))) (q (q (q (q (q (q (q (w 0x22ea043c2a302dd 0x4c427040938eda 0x184180409585fe 0x112c011854080c3) (w 0xbfc14181150222 0x5e407288bb1412 0x212011c00b0582 0x5c448c80bb05e2)) (q (w 0x22ec02b80e502ee 0x4c44ca4085917a 0x248404282f1012a 0xbfc18182011176) (w 0x1d2a042c8bd01ca 0x199c232846b0bea 0x189c1a6826105ca 0x18a446d82cf0236))) (q (q (w 0x3401180850592 0x15c5ae802b007e 0x2c07288bd1176 0x15e23c81c48047) (w 0x2e00580930045 0x118a011cb2d1055 0x7c4102408588ee 0x80c103816f091a)) (q (w 0x15d41d8829104e2 0xc242ce82028127 0xaa40f680930766 0x242433e8697055a) (w 0x10ac125823d05d2 0x2561628a5c8127 0x118204bc2bd09dd 0x2545ce40298052)))) (q (q (q (w 0x2e7204ac2ef05da 0x25421a8065166a 0x2b3401480a88133 0x348c0038cea8053) (w 0xa412087f0800f 0x1194003842502f6 0x32c41e81390286 0x348c17d8b9d04a6)) (q (w 0x26404a84350faa 0xb046408b9c800f 0x1e04a8435000e 0x26400380c71779) (w 0x2e40a54007812a 0x20f412084650276 0x121c00581490bda 0x1c08f8b090fe2))) (q (q (w 0x13d4120883c8053 0x4ec00882f908ca 0xa40a580b90272 0x2c243f8830d1066) (w 0x35c2438149023e 0xac3cc800b013e 0x4604b80070e02 0x21040c282bf05d1)) (q (w 0x35c1528bc101ee 0xac0db860f0f32 0x20f447482408053 0xc3441980290bda) (w 0x25c08f8b090fe2 0x2544195801100ca 0x35c012825d0c8a 0x121c00387010292))))) (q (q (q (q (w 0x2c0158799013e 0xaf4697862e800f 0x20f41db820f08ca 0xbb41778b9d0112) (w 0x20c12e88cb05fe 0x1b740ac87011232 0x114c10a4011800e 0xbfc6a482dd0392)) (q (w 0x10ac245884113c2 0x27c4218011084a 0x92c48481590e02 0x1c36e800b0106) (w 0x210c2bb80868023 0xedc27384e9041e 0xba40f487fd107a 0x21045ce842b0386))) (q (q (w 0xa9416482c50582 0x1c0446586970022 0x20c0ac825d047a 0x207c3aa80070dba) (w 0x1c02003c00b013e 0x55c36e815509fa 0x2d6a003c0070e4a 0x230404789dd0992)) (q (w 0x1c3ea80ef0fe2 0x30c43174011907a 0x1fc44ee8b8f004b 0x1b740038293075a) (w 0x2774012402989fa 0xa941728144804b 0xe0c12486590e4a 0x20ac00681a700ee)))) (q (q (q (w 0x943f88c79075a 0x1b740158799000e 0x210c5c7802909fa 0xa4008895c804b) (w 0x7744204011804a 0x310c55088030856 0x200a012c42518f2 0x210421580299142)) (q (w 0x9441583830592 0xe8c0fc4025884a 0x352410487250ab2 0x1c5048301173a) (w 0x1552032c8430112 0xe8c28a80e1039e 0x11ac1aa81150232 0xbfc392828303f2))) (q (q (w 0x9345ce82c1166a 0x22427e800700ca 0x9411e86a91086 0x8da012c011084a) (w 0xb244f0822f02b6 0x1c062884100cb 0x20f41db8011084a 0x19f427e86dd004a)) (q (w 0x442128029047a 0x10ac57788408053 0x2d6c4018b69099e 0x23040478aa10c5e) (w 0x108445189dd1932 0x1094012802912ba 0x20aa008c7b30022 0xe345964025817e)))))) (q (q (q (q (q (w 0x18ba001c00317f6 0x524001864b0d92 0xa60088487084a 0x20cc27882b106f1) (w 0x1c077830d107a 0x1de40187f10052 0x1c19180cf0525 0xe8c4658220810f)) (q (w 0x16c05885590c1a 0x314c013845f054a 0x35c01588a30492 0x7fc0568228811f) (w 0xe8c0df40958492 0x23ac26882210446 0x174c306832b1196 0x7ec17e82a50162))) (q (q (w 0xa4003891303ca 0x1c0440180d70d92 0x1ecc13084ad0022 0x23aa04bc02b0f32) (w 0x1964195860f00a2 0x1b741db868b047e 0x25441e8097048e 0x1ecc1308087011e)) (q (w 0x35c014800700ee 0x1e6400887011006 0x14600684ad0056 0x228c36e83b70525) (w 0x1c1248247107a 0x1b7412380f880ef 0xa4c17b83b70e4a 0x15bc5b34087800e)))) (q (q (q (w 0x2a4c0eb862f11ca 0x3bc3f880871146 0x1b2400387d5107a 0xa40288843095a) (w 0x4d41cb841a810f 0x155c2ac858f0006 0x146c013845f00b6 0x314c12484ad0056)) (q (w 0xe841da8b968007 0x3e439240278492 0x924001802705ee 0xa40038843010e) (w 0xba2001c0510d92 0x20f2013c293159e 0xabc4198183021a 0xac3cc80110e02))) (q (q (w 0x14601480031082 0x232c0d383a30181 0x14426d81cd0d42 0x60c41e802707de) (w 0xabc003883300ee 0x1e6400887011082 0x4cc01480030056 0xc4208029001a)) (q (w 0xac3cc80110e02 0xac1a785c08007 0xcac0cb40278006 0x34407b841b054a) (w 0x6dc122860f0b9e 0x4943174029883e 0xe8c392846514ee 0x1094149833f0432))))) (q (q (q (q (w 0x4438080070052 0x9c419818f1886 0xac3cc80031056 0x2542013c8431862) (w 0xa4c32283a30d2a 0x1c043cc800704ba 0x9c0a4802b1006 0x310a013c4870022)) (q (w 0x20ac013895d04ca 0x99441e40278006 0x35c18680ef1066 0x1c24388030292) (w 0x44380802b0f32 0xa600180270fe2 0x40400081af1085 0x246c08280d501a6))) (q (q (w 0x340c7807304c2 0x1c40f87551066 0x44380802b0f32 0x8f432687b30fe2) (w 0x9c63c81b70c1e 0x36a028c0031056 0x295c06182870462 0xaac153859709b6)) (q (w 0x3441308a69054a 0x18bc0958315001a 0x10cc21c864b0be6 0x20f424083ab084a) (w 0x183c02884c104ca 0x193433e8639131e 0x8f412e824b036e 0x1e64003881f0eaa)))) (q (q (q (w 0x15fc00887010056 0x20ac0138c790fe2 0x9e3d980290006 0xa63028a690019) (w 0xa434b81030c31 0x52c06888430f66 0xac3cc82af0246 0x4438080271082)) (q (w 0x294c63c40298e4a 0x210a028c82b1886 0xc003805105ee 0xa401388410876) (w 0x1e6406b880301a2 0x14600887010056 0xa6014846b1085 0x135c401832b021d))) (q (q (w 0x7340c284db1252 0x183c320886d01ee 0x31e432c864d0ca2 0xa410c81b31886) (w 0x10ec15780031056 0x1c04013884100a2 0x1c01587990022 0x7400f829e8007)) (q (w 0x12c026831c8023 0x7e16e8120803b 0xd12013c4df0501 0x181c016402987a2) (w 0x12e26e8092805b 0x1c443cc82670f35 0x1fda028c78d0f0e 0x6c202dcbb90572))))))) (q (q (q (q (q (q (w 0xae43d540738546 0x16c42340778f72 0x12d452b405b8572 0xb4c08240878966) (w 0x1ed407587ba811f 0x143a049c7b90f66 0x1e9a04bc1d50a3e 0x11245534099833e)) (q (w 0x127c2eb82248143 0x2a6057882a814b 0x2102056c4570449 0x18cc3fb40b18672) (w 0xc5c188810a8177 0x25432a40bd8626 0x128204ac02b095a 0x2fe0c0822502fe))) (q (q (w 0x1aa428b80390465 0x109411e87bb0cfa 0x1ee43da81810f66 0x6e437840c18f4a) (w 0xc9c22a82248187 0xcac2bc40c5814a 0xbd424c818509b6 0x1ed434686cd00ba)) (q (w 0x128451283d880bb 0x8740038960818f 0xa940c28046800f 0x91446a823b020a) (w 0x1e82023c1b70baa 0x1e643cd8c5910c2 0xc40940cb83ea 0x8bc56080f68007)))) (q (q (q (w 0x31a2067c27b031e 0x34e59a82790b66 0x23e0c7808f06b5 0x12e005804b013d) (w 0x35612d82e1060d 0x2da025c04b0f75 0x1fbc3fb83770176 0x29436640b78fe6)) (q (w 0xd43dc40a5884a 0x140a01ac18f0de2 0x1d4250845b06c6 0xf0403180530302) (w 0x2ee129814080a7 0x1ee206dc2490281 0x1ec43da86f10156 0x91c14c8c628157))) (q (q (w 0x46c58440818102 0xb6c17b87ba81bb 0xd3438980e10816 0xfe400640df8f56) (w 0x204415800301be 0x1fc4ce8acd1862 0xe7a040c0dd1612 0x1bc40b582210746)) (q (w 0x270c045803101e6 0x4fa018c34d13ba 0x3763d58071052e 0x645a3865506a5) (w 0x1a741d184650e26 0x114110821905ee 0x2e437882db02d6 0x22c39c8b8f16ba))))) (q (q (q (q (w 0x1eec018814b029a 0x974465802b0d9a 0xc62568c31014e 0xb740a5826905fd) (w 0x9841fc85dd0236 0x11401887aa808b 0xc0db85d50c1e 0x3461880a71056)) (q (w 0x1bc4df40318102 0xbfc00f814a80df 0x246c08282a501a2 0x1a544df401f84c2) (w 0xa040c1eb0f62 0xc02045c82b01ba 0x1ac117814d023a 0x6dc2ff835105a2))) (q (q (w 0x87400140b983b2 0xc461880dd814e 0x4a45a2814c8063 0xd0426d88f90536) (w 0x3406588eb09a6 0x2e44308185094a 0x316406e87910f0e 0x1e8461880a71056)) (q (w 0x32e01580030f36 0x1240348ab712d5 0x1474318836d009a 0xd1c04b85130bca) (w 0x1ccc3c981f501aa 0x92c4e881b70bfe 0x1e84006802b0f2e 0x31641c387970312)))) (q (q (q (w 0x30c4053882b0172 0x23aa024c02b0f0e 0x52c06883230656 0xe8c4b488f90252) (w 0x2a840b5890502ca 0x3404a81cb0f3e 0x32c46581850092 0x374415825d0172)) (q (w 0x1e1c61880a70006 0x12601580310f22 0x1361098b870c51 0x143128b890e05) (w 0x10c212838c800b 0xaf4079840b029e 0x15c0be81e28087 0x256684834480af))) (q (q (w 0x32e0a58b870699 0xf44241856d00e5 0x1e9c3dd87b900ee 0x974465816b0f5a) (w 0x82a039c23d0d2e 0x1d0c29e882b0492 0x1de0b8817302ea 0x9b206ec249056d)) (q (w 0x314c27883b503ee 0x63c065882a81bf 0x1ee404a81bb01ca 0x652073c7b10f6a) (w 0x2a8c2f580d10236 0x1fdc4c3805e81db 0x137455e405f8fde 0x174402688db0c3a)))))) (q (q (q (q (q (w 0x3e6022882a81e7 0x6dc2ea860f01e6 0x98402f823d0cfa 0xfe2079c2450d1e) (w 0x20ac0358869011e 0x1b240a688bd01a2 0x3bc079812b1546 0x39c1308a8d00be)) (q (w 0x173c0db860f16ba 0xc21082450d1e 0x13cc6668d0e811f 0x3bc1d5842b06ba) (w 0x16c1308a8d00be 0x18e4047816b0052 0x914347825d1196 0x16e02480030842))) (q (q (w 0x2d202fc3590b21 0xdc40ca83b3003a 0x45c06882930432 0x15ac02f8b63084a) (w 0x64c2b285690ba2 0x11400f84a71056 0x1fac3a087f304c2 0x175430787a70fde)) (q (w 0x1084122868f036e 0x17c2b583e2803b 0x141c1a582770c76 0x2ee421283ed05d6) (w 0x1eb43da81eb068a 0x914347825d1196 0xffc210824b13a2 0x129c4e4805e811f)))) (q (q (q (w 0x17445ae86c90c3a 0x91434780ef084a 0x3b4312405f8842 0x20ac2e8805f0032) (w 0x740478261008a 0x10840db85d50c1e 0x66024800300b6 0x25c2b981db0509)) (q (w 0x15a41ef87f90c22 0x129c0c581930aca 0x1fac3a08261003e 0x6dc30787a70fde) (w 0x92c4e882450d1e 0xb200ec16b0842 0x6c145836b0022 0x214c0938bb90852))) (q (q (w 0x1ed41a28099065e 0x232c31c87ad0f62 0x9142e780f104ba 0x1ac27980d88023) (w 0x46c181814d045e 0x6c5348195054a 0x21c5dc83ed0852 0x232c31c80ef0756)) (q (w 0x19f40db860f04ba 0x1b24002402d847a 0x20ac01680f512a2 0x740788011008a) (w 0x16c2bf801902d6 0x183c12e86450006 0x9142e781b70baa 0x2f9a008c0490842))))) (q (q (q (q (w 0x285c0ec8c7b00de 0x2bc40888a91056 0x20343d58749102a 0x9142e780030056) (w 0x1084008824b13a2 0xdec1a640118092 0x2540148425117a 0x44c1b74019868a)) (q (w 0x7c415818509a6 0x175430784ad008a 0x10840088019036e 0x20aa00cc0490006) (w 0xf0c58a806b00ba 0x2d741a68739029a 0x17fc12e86390be6 0x108411e867d036e))) (q (q (w 0x19412740298f4e 0xd1404c84250052 0x108411e867d0f6a 0x1fcc14d87f88053) (w 0x1ac5ad814c805b 0xcac47e802d0726 0x134c26c804f09b6 0x11400f882b030a)) (q (w 0x97431c84ad0006 0x10840db85d50c1e 0x4402480190052 0x1eac05780f88023) (w 0x6dc30785d50022 0x4600180490842 0x2d741e185d10699 0xbac64f82768033)))) (q (q (q (w 0xa4c15083ed0b02 0x92c4e882450d1e 0x1434129861a8053 0xe8c1d683890d9a) (w 0x77c4df84db0052 0x173c01580191056 0x1eb412589d1048a 0x232c24181eb0f62)) (q (w 0xc0a014c3ff04ba 0xb601582491716 0xfbc03880290005 0x32a014c7b90f4e) (w 0xcdc036882b01a2 0x1ec43dc802902d6 0x97432280030f4e 0xc02014c3ef00e2))) (q (q (w 0x614124802d00b2 0xa4022801f1056 0x6dc2ea860f0006 0x85c180402987de) (w 0x166124802d1412 0x109437882cd0d99 0x1ce450988bd162a 0x10c5ae826f069a)) (q (w 0x5ac26d80a10f4e 0x1e9c3d8833703be 0x16441585cf0056 0x11462983ef048a) (w 0x314c03880591056 0x6dc30785d50052 0x58a014c00307de 0xd3445e405b8492))))))))) (q (q (q (q (q (q (q (w 0x15b430c86f10086 0x14fc3dc80730f76 0xa406f80710982 0x16a021c23d0d2e) (w 0x20ac0c2824900c2 0x10c02ec045003e 0xc0db860f0baa 0x36c5c780768087)) (q (w 0x37402d818d02ce 0x37c021821d0492 0x4400180490052 0xa611780b28023) (w 0x2e2008c0110019 0x310405c405b831e 0x9f202fc02b0f4e 0x1ff44ce8c6900d6))) (q (q (w 0x52c163864e80c3 0xc0c180812301fe 0x1e34196827f045e 0x14401587910f36) (w 0x1e8402480030f22 0x1b2a028c02b0022 0xa4c15283ad0bda 0x48c0a5864f0466)) (q (w 0xac3cf82e70e22 0x98c635807880cb 0xc3c05c80d50322 0x1e5c0fa882b012e) (w 0x1e4c62980df00b2 0x2744122868f0056 0x1e8402880650496 0xc3c687910f0e)))) (q (q (q (w 0xac02480110512 0x6c0b54011801a 0xc0c152868114d2 0x183c33e81fd045e) (w 0x8f415084250c72 0x1cec077825d036e 0x1efc1d587a50f96 0x183c2ea80448037)) (q (w 0x1f642958049836e 0x1460068b6d1056 0x1443f285170035 0xc29587a50f8e) (w 0x6e00680110fb2 0x6c00185350085 0x3400880310f7e 0x145c23583548037))) (q (q (w 0xac1b0845e8063 0x7440ec882b0492 0x11463a801e8087 0x1460db85d50c1e) (w 0x1ec43dc84dd03bd 0x173c01580510f6a 0x2aa032c8a3048a 0x43c380406d8cda)) (q (w 0x10424f406f9082 0x29443a404188b2 0x20ac26e856d05be 0x1eec3d887b90f4e) (w 0x128a038c7b50032 0x3942238a1b04e6 0x29c032882a80e7 0x1e605680e880ef))))) (q (q (q (q (w 0x1de61880770019 0x18bc30e81b50c51 0x1b245c480050e86 0x9142e780651056) (w 0x21e5c780fb1146 0x1374047c3af0535 0x5ac043800c812b 0x25e03b829d00e6)) (q (w 0x236c3a1808f0c5d 0x1342e884dd002a 0x20ac54686c90042 0x2d74038806504c2) (w 0x1a3c11e8697001a 0x8603b88a3048a 0x131c1b484b70279 0x291418785650ad2))) (q (q (w 0x9d42538a8d0326 0x183c0158261003e 0x92c4e8868f036e 0x1bc12285cf01e2) (w 0x228c12e8645065e 0x1be123882a809b 0x1b405b804d0019 0x8f434b802102d6)) (q (w 0x8604b80771146 0x3ac3a281230109 0x20e4419883b001a 0x1ca010c021106a) (w 0x34c415403b8076 0x1a34084406d8e46 0x2fa038c7a70d9a 0xc32039c18108aa)))) (q (q (q (w 0x5ac068849f084a 0x101c00c80cb08ca 0x1b3403883af1056 0x1ed43dd87a70f66) (w 0x7600e87f08033 0xe8c279806b0459 0x24b419a40718942 0x74038822508ea)) (q (w 0x20ac0c2816b0192 0x18e4028801f03c2 0x6dc2ea860f04ba 0x1aa406280730032) (w 0x66451823d0cfa 0x35c1178a7b14d1 0x20ec36d86ff056a 0x743d888351066))) (q (q (w 0x340f0801902d6 0x183c062804100e6 0x101a00cc8a3036e 0x31c3688465075e) (w 0x210401b870080a3 0xabc02186f0806f 0x53c06880f70162 0x9644d8806b0422)) (q (w 0x50405d822f0166 0x18c115809d1056 0xfbc0db860f0bfe 0xda021c02b00a6) (w 0x183c0c780350172 0x30c3dc4035836e 0x15a01bc16b0cda 0x89c41540578192)))))) (q (q (q (q (q (w 0x1de124882a80e3 0x20aa042c22d1055 0x8344ae407d80fa 0x25e501882a811f) (w 0x20aa050c20d0349 0x27c441540a59712 0x2b663e882a8157 0x20aa057cc931055)) (q (w 0x30fc41540b38532 0x2461068090816b 0x20aa05bc2431055 0x63441540bb886e) (w 0x1ee03d882a817f 0x20aa061cb431055 0x36c41540138026 0x1e1068006818f))) (q (q (w 0x20aa045c20d0115 0x11c415402d805a 0x13e027882a808f 0x20aa053c0a71055) (w 0x1644154005800a 0x326364882a80b3 0x51a065c5af1055 0x27a007c009001e)) (q (w 0xacc39c409f8016 0x12c3da40d39232 0x1eb439b87ab0f72 0x1bc4070834c8097) (w 0x1ac4a8814d029e 0x1ed43d38127065e 0x30c405340d58f56 0x35606a87b081b3)))) (q (q (q (w 0x2ac1658059010d 0x1bc03e81991412 0xdca055c02b01b2 0x35400e8087009a) (w 0x191431c80a90016 0x27c05580d90652 0x2fc1b0404d8036 0x32043c07700b2)) (q (w 0x1ea026c087009a 0x25e455781fb005e 0x6640948123029e 0x94057807d015a) (w 0x401340258192 0xfa41ef800506d2 0x131c4a8838f096e 0x64c18785650ad2))) (q (q (w 0x190c06484a7065e 0x2744122868f0b9e 0x98412e86390496 0xdcc018806c8003) (w 0x2013c83b106a 0x183c00e801f01e2 0xfbc12285cf036e 0x23f4013800d01b2)) (q (w 0x190c31c80d5004a 0x91412e80590d52 0x2c02680cb047a 0xfbc0548003013e) (w 0x202000c01b01b2 0x341fc8065078a 0x9142e78b090236 0x7600180010a6e))))) (q (q (q (q (w 0x183c19b80450f61 0x3429b81b70baa 0x27c00e802580be 0xc00085370036) (w 0x6c02d804a803b 0x9e00180010a6e 0x20ec41a8357110d 0x22c11e867d004e)) (q (w 0xc29b81b70bfe 0x1ce2013c01d0002 0x16c017cb8f13ba 0xc66188537006a) (w 0xdcc5c789dd0c39 0xc604f8c310062 0x18e4390805b0d99 0x18201ac53704ba))) (q (q (w 0x55c0448723166a 0x17c01a86db06e6 0x17fc04580270062 0x6c04f801d036e) (w 0x7600180010a6e 0x1c4c4ee81550de1 0x32013c7ab069a 0x26740138031808a)) (q (w 0x1754307807f1612 0xc0008537036e 0x429b80250036 0x9600d809f0006) (w 0xbe618802f0079 0xdcc0ec802913c1 0xac02f80350f62 0x34a014c537013e)))) (q (q (q (w 0xd601e826b13ba 0x1c8c48c82b30c39 0x16841b9815713ba 0xa401a80b900b6) (w 0x6dc2ff80250116 0x14dc00d802b003a 0x33a000c0030002 0x46c068806905ba)) (q (w 0xd6c035814d029e 0x14dc0db860f0bfe 0x2cc190401d83b2 0x1bc03e804f1412) (w 0x2d439c4025816e 0xf413580a51232 0x326c01140298f56 0x29c256801f030a))) (q (q (w 0x183c00580c9001a 0xa40128083036e 0x400d80a9004a 0x74c17182d48047) (w 0x175434782a900aa 0x6dc12282330c1e 0x2ce4135402584c2 0x24c6a285ed170a)) (q (w 0xbfc18182dd0402 0x1ee43dd8233054a 0x175402283d10f56 0x400581b70c1e) (w 0x6c01180070006 0x114017400b801a 0x183c001800d1612 0x8c00381b70baa))))))) (q (q (q (q (q (w 0xdd44b940298036 0x123c2038393046a 0x2640468abd16f2 0x1eac3dd87b50f4e) (w 0x406f857f0006 0x8f4354867d0c9a 0x27c005825d0c72 0xc400d8023000e)) (q (w 0x2674091806b0052 0x6dc2ea860f0006 0xbe00d8023000e 0x340148045004d) (w 0x6dc2ea860f0006 0xbc00d8023000e 0x1c4c2358406804f 0x1eac3dd87b50132))) (q (q (w 0xc01780270062 0x1aa433e800101be 0x6dc2ea860f047a 0x6c01180070016) (w 0xfc3c580108003 0x2102000c02b0002 0x109403c80b10466 0x210c3ea818100e6)) (q (w 0x4060800c8007 0x29c0228002800f 0x17543078c31001a 0x14c0038001036e) (w 0xe00080730002 0x25c00e80a10fa1 0x2418887a50faa 0xe01580030626)))) (q (q (q (w 0x1e00080430041 0xb411c80950fb1 0x1f443f2805b0026 0x1e943df87d50fc2) (w 0xc0038009001e 0xc2c5e88232800f 0x1aa401c800d0013 0x1ed428b823d0cfa)) (q (w 0x43dd87b90f66 0x5405187428017 0x1c404288c70c5e 0x1606480050176) (w 0x268c2b684030049 0x20f442186dd0932 0x41c3f8881f1082 0xa740338005008a))) (q (q (w 0xac07d8b8f0076 0x1a3c2ea825d0c72 0x61413084c1048a 0x6dc307801f02be) (w 0x46061836e800b 0xf9c0f9819d051d 0x1c0405880cd0012 0x92c002809d0066)) (q (w 0x20f40af823d0d2e 0x91434782611346 0x11442088430ada 0x12b400f81850022) (w 0x15c0db860f0baa 0x1c0db85d50006 0x16006800b0002 0xda004c0630001))))) (q (q (q (q (w 0x240068225025e 0x4002800705ae 0x1754307805c8017 0x18c0024011836e) (w 0x2c411940158002 0x4421288411086 0xb5c112800d093e 0x2c0038001000a)) (q (w 0x440064005802a 0x143d287d5017a 0x2ec49a4005800e 0x101c15d8450800f) (w 0xa6c33e86a909b6 0x1425681e1047a 0x1b341d787b30002 0x31400187a70f6a))) (q (q (w 0x1eec00080050032 0x11c4558c9a8017 0x46c06b8091029a 0x9840f0833b00ce) (w 0x34020802b095a 0x210c380872505ca 0x27400580190006 0x400280c50082)) (q (w 0x15c0c280068023 0x183c2ea801f008a 0xc25681e1036e 0x440068001000a) (w 0x40028019018a 0x1400080750016 0x1efc18c8050800f 0x124006400b8fb2)))) (q (q (q (w 0x1e943f2800b0026 0x1aa433e87d50006 0xe0008007047a 0x4dc3e8805b0059) (w 0x3c3d287d50006 0x1082001c005000e 0x16001808f01b2 0x31a003c00100a6)) (q (w 0x31e403b80bf0012 0x1d40028003000e 0x1f52002c001000a 0x4001800501c6) (w 0x119406687a08007 0x26c3888017093e 0x2c9c00680058056 0xc3cf80010f0e))) (q (q (w 0x22e414440078056 0xac04d8017000a 0x1e1c3cf8007001a 0x16000802b0006) (w 0x127c251892d0449 0xac04d878b002e 0x40018005001a 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h79 h80 h95 h96 h101 h105 h109 h125 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have good : Claims4 f s2261232 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4118,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1113 82),Z2171,Z3553⟩,⟨Z336,(R u82 Z1329 82),(R u63 Z2388 63),Z3828⟩,⟨Z575,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2695,(R Z3935 u117 117)⟩,⟨(R u82 Z914 82),(R u98 Z1944 98),Z3085,(R Z4031 u121 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4144 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1161,(R (R Z2221 u111 111) u123 123),Z3632⟩,⟨Z386,(R (R Z1392 u95 95) u123 123),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3863⟩,⟨(R u79 Z646 79),(R u98 Z1737 98),Z2767,Z3954⟩,⟨Z962,(R (R (R Z2010 u101 101) u111 111) u119 119),(R Z3198 u61 61),(R Z4049 u126 126)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4160 u117 117),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u96 Z1213 96),Z2252,Z3716⟩,⟨(R u65 Z449 65),(R u96 Z1432 96),Z2594,Z3886⟩,⟨Z722,Z1791,Z2860,Z3993⟩,⟨(R u82 Z998 82),Z2045,(R u63 Z3272 63),Z4081⟩⟩,⟨⟨Z277,Z1248,(R u125 (R u109 Z2312 109) 125),Z3784⟩,⟨(R u79 Z543 79),Z1507,Z2654,(R Z3915 u121 121)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),Z2922,Z4013⟩,⟨Z1052,(R Z2086 u45 45),Z3439,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4122,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1120 82),Z2179,Z3575⟩,⟨(R u79 Z343 79),Z1342,Z2446,Z3832⟩,⟨Z594,(R u34 (R u1 Z1663 1) 34),Z2706,(R Z3939 u126 126)⟩,⟨Z924,Z1959,(R Z3094 u59 59),Z4036⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4148 u121 121),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1179 u95 95) u119 119),Z2228,Z3639⟩,⟨(R Z401 u80 80),Z1398,Z2511,Z3873⟩,⟨(R u109 (R u79 Z657 79) 109),(R u98 (R Z1745 u66 66) 98),(R (R Z2804 u117 117) u126 126),(R Z3958 u121 121)⟩,⟨Z967,Z2016,(R u63 Z3234 63),(R Z4054 u93 93)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4164 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1217 96),Z2257,Z3745⟩,⟨Z491,(R u96 Z1439 96),(R Z2616 u59 59),Z3900⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1796,Z2872,Z3999⟩,⟨(R u82 Z1009 82),Z2052,Z3327,Z4088⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1286 u93 93) u121 121),Z2343,Z3794⟩,⟨Z548,Z1520,Z2665,Z3920⟩,⟨(R u82 (R u65 Z862 65) 82),Z1855,(R (R Z2938 u59 59) u61 61),Z4017⟩,⟨Z1076,(R u34 Z2125 34),Z3495,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4135,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1141,(R Z2191 u59 59),Z3589⟩,⟨Z349,(R Z1366 u59 59),Z2456,Z3840⟩,⟨(R Z612 u80 80),(R u98 (R u65 Z1689 65) 98),(R Z2724 u61 61),Z3944⟩,⟨Z936,Z1982,(R (R Z3118 u123 123) u128 128),Z4041⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4152 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1186,Z2235,Z3665⟩,⟨Z406,Z1410,(R u34 (R u18 Z2551 18) 34),Z3877⟩,⟨Z703,Z1764,(R u63 Z2815 63),Z3982⟩,⟨(R u18 Z973 18),Z2025,(R u63 Z3245 63),(R Z4059 u93 93)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1226 96),Z2262,Z3760⟩,⟨Z512,Z1455,(R (R Z2641 u119 119) u123 123),Z3905⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1813 34),Z2884,Z4005⟩,⟨Z1023,Z2056,Z3335,Z4092⟩⟩,⟨⟨Z310,(R u18 Z1299 18),(R Z2351 u45 45),Z3803⟩,⟨(R u79 Z555 79),(R (R Z1551 u93 93) u126 126),Z2678,(R Z3924 u93 93)⟩,⟨(R u82 Z901 82),Z1905,Z2969,Z4022⟩,⟨(R u18 Z1087 18),(R u34 Z2134 34),Z3517,(R Z4109 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4139,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1154,Z2205,Z3596⟩,⟨Z379,Z1381,Z2472,Z3859⟩,⟨(R Z617 u80 80),(R u98 Z1731 98),Z2756,Z3949⟩,⟨Z950,(R (R (R Z2005 u101 101) u111 111) u119 119),(R Z3123 u128 128),(R Z4045 u117 117)⟩⟩,⟨⟨⟨Z158,Z4156,Z158,Z158⟩,Z1201,Z2241,Z3686⟩,⟨(R u65 Z434 65),(R u96 Z1425 96),(R u98 (R u82 Z2577 82) 98),Z3882⟩,⟨(R Z718 u80 80),Z1778,(R u63 Z2823 63),(R Z3986 u93 93)⟩,⟨(R u18 Z985 18),Z2039,(R u63 Z3266 63),(R Z4063 u93 93)⟩⟩,⟨⟨(R u65 Z232 65),Z1236,Z2268,Z3764⟩,⟨Z528,(R Z1471 u61 61),(R (R Z2646 u119 119) u123 123),Z3911⟩,⟨Z795,(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128),Z4009⟩,⟨Z1038,Z2060,Z3392,Z4096⟩⟩,⟨⟨(R u79 Z331 79),(R u82 Z1322 82),(R u109 Z2362 109),Z3817⟩,⟨Z562,(R u96 Z1643 96),Z2682,Z3929⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),Z2991,Z4027⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),Z3539,(R Z4113 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4119 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1114 82),Z2172,Z3564⟩,⟨(R u79 Z340 79),(R u82 Z1331 82),(R u63 Z2390 63),Z3829⟩,⟨Z587,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2696,Z3936⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1948 98),Z3086,Z4032⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4145,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1167,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3633⟩,⟨Z389,(R (R Z1393 u95 95) u123 123),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3864⟩,⟨(R u109 (R u79 Z648 79) 109),(R u98 Z1739 98),Z2768,Z3955⟩,⟨Z963,Z2011,(R Z3199 u61 61),(R Z4051 u93 93)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4161 u117 117) u126 126),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1214,Z2254,Z3719⟩,⟨Z471,(R u96 Z1433 96),Z2597,Z3895⟩,⟨(R Z723 u80 80),Z1792,Z2862,Z3994⟩,⟨(R u82 Z1000 82),Z2046,Z3317,Z4082⟩⟩,⟨⟨Z281,Z1254,(R (R u109 (R (R Z2324 u101 101) u105 105) 109) u111 111),Z3786⟩,⟨(R u79 Z544 79),Z1509,Z2655,Z3916⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61),Z4014⟩,⟨(R (R Z1071 u93 93) u117 117),(R Z2089 u45 45),Z3471,(R Z4101 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4123 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1121 82),Z2181,Z3577⟩,⟨(R u79 Z344 79),Z1349,Z2448,Z3833⟩,⟨Z599,(R u34 (R u1 Z1666 1) 34),Z2719,Z3941⟩,⟨Z926,Z1965,(R Z3096 u59 59),Z4037⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4149,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1180 u95 95) u119 119),Z2229,Z3641⟩,⟨(R Z403 u80 80),Z1402,Z2512,Z3874⟩,⟨(R u109 (R u79 Z659 79) 109),Z1746,(R u63 Z2808 63),Z3959⟩,⟨Z970,Z2019,(R u63 Z3235 63),(R Z4056 u93 93)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4165 u121 121),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u96 Z1222 96),Z2258,Z3756⟩,⟨Z497,Z1444,(R Z2619 u59 59),Z3901⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1799,Z2880,Z4000⟩,⟨(R u82 Z1010 82),Z2053,Z3328,Z4089⟩⟩,⟨⟨Z300,Z1288,Z2345,Z3799⟩,⟨(R u79 Z550 79),(R Z1521 u32 32),Z2670,Z3921⟩,⟨(R u82 (R u65 Z864 65) 82),Z1868,Z2965,(R Z4018 u93 93)⟩,⟨(R u18 Z1077 18),(R u34 Z2126 34),Z3496,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4136 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1150,(R Z2193 u59 59),Z3591⟩,⟨Z353,(R Z1367 u59 59),Z2458,Z3849⟩,⟨(R Z613 u80 80),(R u98 (R u65 Z1695 65) 98),(R Z2726 u61 61),(R Z3945 u93 93)⟩,⟨Z937,Z1983,(R (R Z3119 u123 123) u128 128),Z4042⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4153 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1188,Z2236,Z3680⟩,⟨(R u1 Z421 1),Z1414,(R u34 (R u18 Z2557 18) 34),Z3878⟩,⟨Z705,Z1766,(R u63 Z2817 63),Z3983⟩,⟨(R u18 Z974 18),Z2028,(R u63 Z3246 63),(R (R Z4060 u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1228 96),Z2265,Z3761⟩,⟨Z515,Z1464,(R (R Z2642 u119 119) u123 123),Z3906⟩,⟨Z788,Z1824,Z2904,Z4006⟩,⟨Z1025,Z2057,Z3337,(R Z4093 u117 117)⟩⟩,⟨⟨Z316,Z1311,(R u109 Z2356 109),Z3806⟩,⟨(R u79 Z556 79),(R u63 Z1566 63),Z2679,Z3926⟩,⟨(R u82 Z902 82),(R u34 Z1906 34),Z2972,Z4023⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),Z3521,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4140 u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1155,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3601⟩,⟨Z382,(R Z1388 u95 95),(R (R Z2482 u111 111) u128 128),Z3860⟩,⟨Z618,(R u98 Z1732 98),Z2757,Z3950⟩,⟨Z952,(R (R Z2006 u101 101) u111 111),Z3188,Z4046⟩⟩,⟨⟨⟨Z159,(R Z4157 u126 126),Z159,Z159⟩,(R u96 Z1210 96),Z2242,Z3697⟩,⟨(R u65 Z437 65),(R u96 Z1426 96),(R u98 (R u82 Z2583 82) 98),Z3883⟩,⟨(R Z719 u80 80),Z1780,(R u63 Z2824 63),Z3990⟩,⟨(R u18 Z986 18),Z2040,(R u63 Z3267 63),(R (R Z4064 u93 93) u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z1242,Z2270,Z3765⟩,⟨(R Z534 u15 15),(R Z1473 u61 61),Z2647,Z3912⟩,⟨(R (R Z801 u15 15) u32 32),(R u98 Z1829 98),(R (R Z2910 u119 119) u128 128),Z4010⟩,⟨Z1043,Z2067,Z3399,(R Z4097 u121 121)⟩⟩,⟨⟨Z332,(R u82 Z1323 82),(R u109 Z2364 109),Z3823⟩,⟨Z565,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2690,Z3931⟩,⟨(R u82 Z909 82),(R u34 Z1922 34),Z3007,Z4028⟩,⟨(R u82 Z1107 82),(R u98 Z2161 98),Z3540,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1115 82),Z2175,Z3572⟩,⟨(R u79 Z341 79),(R u82 Z1332 82),(R u63 Z2399 63),Z3830⟩,⟨Z588,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2697,(R Z3937 u121 121)⟩,⟨Z917,(R u98 Z1949 98),(R Z3092 u59 59),(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4146,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1176 u95 95),Z2223,Z3635⟩,⟨Z398,Z1394,Z2488,Z3866⟩,⟨(R u109 Z651 109),(R u98 Z1740 98),Z2779,(R Z3956 u117 117)⟩,⟨Z964,Z2013,(R Z3200 u61 61),(R Z4052 u93 93)⟩⟩,⟨⟨⟨Z194,(R Z4162 u121 121),Z194,Z194⟩,Z1215,Z2255,Z3722⟩,⟨Z472,(R u96 Z1437 96),Z2598,Z3896⟩,⟨(R u79 Z761 79),Z1794,Z2865,Z3995⟩,⟨(R u82 Z1007 82),Z2047,Z3318,Z4085⟩⟩,⟨⟨Z287,Z1256,Z2329,Z3787⟩,⟨(R u79 Z545 79),Z1510,Z2656,(R Z3917 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61),(R Z4015 u126 126)⟩,⟨(R (R Z1074 u93 93) u117 117),Z2117,Z3488,(R Z4102 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4133,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1129,Z2183,Z3578⟩,⟨Z345,(R Z1363 u59 59),Z2450,Z3835⟩,⟨Z600,(R u34 (R u1 Z1668 1) 34),(R Z2721 u61 61),Z3942⟩,⟨Z934,Z1969,Z3111,Z4038⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4150,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1181 u95 95) u119 119),Z2230,Z3644⟩,⟨(R Z404 u80 80),Z1403,(R (R Z2539 u117 117) u121 121),Z3875⟩,⟨Z671,Z1751,(R u63 Z2811 63),(R Z3960 u126 126)⟩,⟨(R u18 Z971 18),Z2020,(R u63 Z3236 63),(R Z4057 u93 93)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4166 u121 121) u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1223 96),Z2259,Z3758⟩,⟨(R Z509 u66 66),Z1449,(R Z2620 u59 59),(R Z3902 u93 93)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 Z1802 34),Z2881,Z4002⟩,⟨(R u82 Z1011 82),Z2054,Z3331,Z4090⟩⟩,⟨⟨Z303,(R u18 Z1290 18),Z2348,Z3800⟩,⟨(R u79 Z551 79),(R u96 Z1538 96),Z2671,Z3922⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1874 u45 45),Z2966,Z4020⟩,⟨(R u18 Z1081 18),(R u34 Z2128 34),Z3503,Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4137,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1151,(R Z2195 u59 59),Z3593⟩,⟨Z377,Z1370,Z2459,Z3854⟩,⟨(R Z614 u80 80),(R u34 (R Z1729 u2 2) 34),Z2753,Z3947⟩,⟨Z938,Z1984,(R (R Z3120 u123 123) u128 128),Z4043⟩⟩,⟨⟨⟨Z139,Z4154,Z139,Z139⟩,Z1189,Z2239,Z3683⟩,⟨(R u1 Z424 1),(R u96 Z1421 96),(R u34 (R u18 Z2560 18) 34),Z3880⟩,⟨Z716,Z1770,(R u63 Z2820 63),Z3984⟩,⟨(R u18 Z981 18),Z2029,(R u63 (R (R Z3247 u59 59) u61 61) 63),(R Z4061 u93 93)⟩⟩,⟨⟨(R u65 Z226 65),Z1231,Z2266,Z3762⟩,⟨Z520,(R Z1469 u61 61),(R Z2644 u123 123),Z3907⟩,⟨Z790,(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),(R Z4007 u117 117)⟩,⟨Z1032,Z2058,Z3339,(R Z4094 u117 117)⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1316 82),(R u109 Z2357 109),Z3810⟩,⟨(R u79 Z557 79),(R u63 Z1568 63),Z2680,Z3927⟩,⟨(R u82 Z903 82),(R u34 Z1910 34),Z2977,Z4025⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),Z3536,(R Z4111 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4142,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1156,(R (R Z2218 u105 105) u111 111),Z3613⟩,⟨Z383,(R (R Z1389 u95 95) u123 123),(R (R Z2483 u80 80) u111 111),Z3861⟩,⟨Z626,(R u98 Z1735 98),Z2761,Z3952⟩,⟨Z960,(R (R (R Z2008 u101 101) u111 111) u119 119),Z3194,(R Z4047 u121 121)⟩⟩,⟨⟨⟨Z172,(R Z4158 u117 117),Z172,Z172⟩,Z1211,Z2243,Z3703⟩,⟨(R u65 Z443 65),(R u96 Z1427 96),(R u98 (R u82 Z2586 82) 98),Z3884⟩,⟨(R Z720 u80 80),Z1789,(R u63 Z2826 63),Z3991⟩,⟨Z995,Z2042,(R u63 Z3269 63),Z4079⟩⟩,⟨⟨Z249,Z1245,Z2271,Z3773⟩,⟨(R u79 Z539 79),Z1500,Z2652,(R Z3913 u117 117)⟩,⟨Z830,(R u98 Z1836 98),(R Z2911 u128 128),(R Z4011 u121 121)⟩,⟨Z1044,Z2074,Z3422,(R Z4098 u121 121)⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1325 82),Z2368,Z3826⟩,⟨Z571,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2691,Z3933⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),(R (R Z3016 u121 121) u126 126),(R Z4029 u117 117)⟩,⟨(R u82 Z1108 82),(R u98 Z2163 98),Z3542,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4121 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1119 82),Z2177,Z3574⟩,⟨Z342,Z1341,Z2435,Z3831⟩,⟨Z590,Z1659,Z2699,Z3938⟩,⟨Z922,Z1958,(R Z3093 u59 59),(R Z4034 u93 93)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4147 u121 121),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1177 u95 95) u119 119),Z2224,Z3637⟩,⟨(R Z400 u80 80),Z1397,Z2499,Z3868⟩,⟨(R u109 Z653 109),(R u98 Z1742 98),Z2795,Z3957⟩,⟨Z966,Z2014,(R Z3201 u61 61),(R Z4053 u93 93)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4163,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u96 Z1216 96),Z2256,Z3724⟩,⟨Z486,(R u96 Z1438 96),(R Z2615 u59 59),Z3899⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1795,Z2871,Z3996⟩,⟨(R u82 Z1008 82),Z2051,Z3325,Z4086⟩⟩,⟨⟨(R Z296 u66 66),Z1264,Z2341,Z3789⟩,⟨Z547,Z1519,Z2664,Z3918⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),(R Z4016 u126 126)⟩,⟨(R (R Z1075 u93 93) u117 117),(R u34 Z2122 34),Z3491,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4134,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1140,Z2185,Z3579⟩,⟨(R u79 Z346 79),(R Z1364 u59 59),Z2453,Z3837⟩,⟨Z601,(R u34 (R u1 Z1669 1) 34),(R Z2722 u61 61),Z3943⟩,⟨Z935,Z1979,Z3117,Z4039⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4151 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,Z2233,Z3654⟩,⟨(R Z405 u80 80),Z1404,Z2541,Z3876⟩,⟨Z688,Z1763,(R u63 Z2814 63),Z3981⟩,⟨(R u18 Z972 18),Z2021,(R u63 Z3244 63),(R Z4058 u93 93)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4167 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u96 Z1225 96),Z2261,Z3759⟩,⟨(R Z510 u66 66),Z1453,Z2630,Z3904⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 Z1811 34),Z2883,Z4004⟩,⟨(R u82 Z1012 82),Z2055,Z3333,Z4091⟩⟩,⟨⟨Z307,(R u18 Z1293 18),Z2349,Z3801⟩,⟨Z554,(R u96 Z1540 96),Z2673,Z3923⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1877 u45 45),Z2968,Z4021⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),Z3515,Z4108⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4138 u121 121),Z88,Z88⟩,Z1153,(R Z2196 u59 59),Z3594⟩,⟨Z378,Z1375,Z2460,Z3858⟩,⟨(R Z616 u80 80),(R u98 Z1730 98),Z2755,Z3948⟩,⟨Z948,Z1991,(R (R Z3122 u123 123) u128 128),Z4044⟩⟩,⟨⟨⟨Z146,(R Z4155 u121 121),Z146,Z146⟩,Z1192,Z2240,Z3684⟩,⟨(R u1 Z426 1),Z1424,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨Z717,Z1777,(R u63 Z2821 63),(R Z3985 u93 93)⟩,⟨(R u18 Z983 18),Z2031,(R u63 Z3265 63),(R (R Z4062 u93 93) u121 121)⟩⟩,⟨⟨(R u65 Z231 65),Z1235,Z2267,Z3763⟩,⟨Z522,(R Z1470 u61 61),(R (R Z2645 u119 119) u123 123),Z3909⟩,⟨Z792,(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),(R Z4008 u117 117)⟩,⟨Z1037,Z2059,Z3341,Z4095⟩⟩,⟨⟨Z329,(R u82 Z1319 82),(R u109 Z2359 109),Z3813⟩,⟨Z558,(R u63 Z1571 63),Z2681,Z3928⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),Z2978,Z4026⟩,⟨(R u18 Z1095 18),(R u98 Z2158 98),Z3538,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4143 u117 117),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1158,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3620⟩,⟨Z385,(R (R Z1390 u95 95) u123 123),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3862⟩,⟨(R u79 Z645 79),(R u98 Z1736 98),Z2762,Z3953⟩,⟨Z961,(R (R Z2009 u111 111) u119 119),Z3197,Z4048⟩⟩,⟨⟨⟨Z186,(R (R Z4159 u117 117) u121 121),Z186,Z186⟩,Z1212,Z2250,Z3706⟩,⟨(R u65 Z446 65),Z1430,(R u98 (R u82 Z2587 82) 98),Z3885⟩,⟨(R Z721 u80 80),Z1790,Z2859,Z3992⟩,⟨(R u82 Z997 82),Z2043,(R u63 Z3270 63),Z4080⟩⟩,⟨⟨Z261,Z1247,Z2273,Z3774⟩,⟨Z542,Z1506,Z2653,Z3914⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),Z2920,(R Z4012 u121 121)⟩,⟨Z1046,Z2080,Z3437,Z4099⟩⟩,⟨⟨(R u79 Z335 79),(R u82 Z1328 82),Z2370,Z3827⟩,⟨Z574,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2692,Z3934⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),Z3071,Z4030⟩,⟨(R u82 Z1109 82),Z2170,Z3543,Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
