import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2014703 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 133603213598867) (lf 132507057627309) (lf 141838208024582)) (node (lf 1187857) (lf 1745101) (lf 139104664527069) (lf 1187857)) (node (lf 32437673615371) (lf 12470512451469814947858) (lf 3514795) (lf 32437673615371)) (node (lf 127005875364007) (lf 8389369947) (lf 131951999451166) (lf 127005875364007))) (node (node (lf 7305658333200028598407) (lf 1499317) (lf 1085498367919390896) (lf 7305658333200028598407)) (node (lf 14161207443) (lf 13490512009) (lf 3514795) (lf 14161207443)) (node (lf 120409073868947) (lf 14295916693) (lf 3391869) (lf 120409073868947)) (node (lf 95669055742090) (lf 1135028616763637916) (lf 126456320278586) (lf 95669055742090))) (node (node (lf 11476885643) (lf 102816351084699) (lf 2007157) (lf 11476885643)) (node (lf 30238650343447) (lf 119860593516682) (lf 3211559) (lf 30238650343447)) (node (lf 8117414157133615939724) (lf 119311441649815) (lf 136349106503696) (lf 8117414157133615939724)) (node (lf 1433647) (lf 7047274535) (lf 1753174) (lf 1433647))) (node (node (lf 25840603750411) (lf 16980091061) (lf 942135) (lf 25840603750411)) (node (lf 1261056275853262868) (lf 8191291231262545068174) (lf 3342663) (lf 1261056275853262868)) (node (lf 999887088878010510) (lf 136903762043093) (lf 113260167282716) (lf 999887088878010510)) (node (lf 16174686381) (lf 66528037642281) (lf 1966192) (lf 16174686381)))) (node (node (node (lf 9799024774) (lf 1482931) (lf 138554371571884) (lf 9799024774)) (node (lf 88520417992845) (lf 127008023060679) (lf 139104597278908) (lf 88520417992845)) (node (lf 87421711769739) (lf 133605361377491) (lf 3457393) (lf 87421711769739)) (node (lf 1035923583082487942) (lf 8389369933) (lf 102266795671606) (lf 1035923583082487942))) (node (node (lf 900812294652502150) (lf 2039991) (lf 7852679251) (lf 900812294652502150)) (node (lf 7748434236364146507923) (lf 15638143177) (lf 3244301) (lf 7748434236364146507923)) (node (lf 8043618171440365453450) (lf 16443482325) (lf 3383707) (lf 8043618171440365453450)) (node (lf 7315234829) (lf 14967038159) (lf 136351925076026) (lf 7315234829))) (node (node (lf 9887797121270329483274) (lf 102816283967642) (lf 136905641320629) (lf 9887797121270329483274)) (node (lf 118207768879239) (lf 14832738507) (lf 3326259) (lf 118207768879239)) (node (lf 157232243359766) (lf 122609976533143) (lf 102264782405656) (lf 157232243359766)) (node (lf 96218744414351) (lf 128108608643239) (lf 138552827412566) (lf 96218744414351))) (node (node (lf 96216999387275) (lf 139100905906333) (lf 2039929) (lf 96216999387275)) (node (lf 10805780631) (lf 5436465229) (lf 3162451) (lf 10805780631)) (node (lf 10805829777) (lf 136903762043033) (lf 1277980) (lf 10805829777)) (node (lf 16174686353) (lf 132506789404841) (lf 133057014022256) (lf 16174686353)))) (node (node (node (lf 9597689991) (lf 12685058197) (lf 16040911055) (lf 9597689991)) (node (lf 7674638256168252850316) (lf 127008023044231) (lf 3162371) (lf 7674638256168252850316)) (node (lf 102814874558603) (lf 1744981) (lf 3309941) (lf 102814874558603)) (node (lf 15637815465) (lf 139103053766861) (lf 126456051843126) (lf 15637815465))) (node (node (lf 2885787659) (lf 1384601) (lf 134706483716275) (lf 2885787659)) (node (lf 86321931657363) (lf 1663051) (lf 3490077) (lf 86321931657363)) (node (lf 10478164998020038606868) (lf 5973401683) (lf 100065222246416) (lf 10478164998020038606868)) (node (lf 15906218155) (lf 6241853521) (lf 126457662455886) (lf 15906218155))) (node (node (lf 95118293082253) (lf 12685107373) (lf 1117027414004367540) (lf 95118293082253)) (node (lf 118209782145171) (lf 14832738445) (lf 3391803) (lf 118209782145171)) (node (lf 88521357615247) (lf 999917878962077846) (lf 126454038577176) (lf 88521357615247)) (node (lf 1450033) (lf 131407143297191) (lf 133055537627226) (lf 1450033))) (node (node (lf 113809185431687) (lf 12685025441) (lf 16712114409) (lf 113809185431687)) (node (lf 14563942553) (lf 132505178595533) (lf 3391835) (lf 14563942553)) (node (lf 725166411895472272) (lf 122610379350171) (lf 138548935098396) (lf 725166411895472272)) (node (lf 11289920813158069854226) (lf 136904835670185) (lf 138554706460786) (lf 11289920813158069854226)))) (node (node (node (lf 13355835527) (lf 12282388647) (lf 1657386792527724592) (lf 13355835527)) (node (lf 10403094675) (lf 5973352521) (lf 3260675) (lf 10403094675)) (node (lf 120407194820755) (lf 7852433429) (lf 3449251) (lf 120407194820755)) (node (lf 102816082665643) (lf 139103053652125) (lf 138550679928886) (lf 102816082665643))) (node (node (lf 10403029131) (lf 1531963) (lf 134156727894194) (lf 10403029131)) (node (lf 954862087519273109) (lf 120410416439435) (lf 3440927) (lf 954862087519273109)) (node (lf 103914654638229) (lf 122610110882003) (lf 119856431841296) (lf 103914654638229)) (node (lf 12684992653) (lf 23623041104) (lf 136353267253326) (lf 12684992653))) (node (node (lf 1171471) (lf 103916399599773) (lf 991319) (lf 1171471)) (node (lf 118209782145159) (lf 1504246261309030414) (lf 3547567) (lf 118209782145159)) (node (lf 122606218076311) (lf 5973401625) (lf 138548666662936) (lf 122606218076311)) (node (lf 11879702697) (lf 1071984270166769830) (lf 131956831289446) (lf 11879702697))) (node (node (lf 7600770206283894702214) (lf 696397) (lf 2072701) (lf 7600770206283894702214)) (node (lf 32437673631771) (lf 941365585509941392) (lf 3408225) (lf 32437673631771)) (node (lf 1368103) (lf 999920078253801626) (lf 117658348077086) (lf 1368103)) (node (lf 133602810945683) (lf 1941613) (lf 133602810945683) (lf 133602810945683))))) (node (node (node (node (lf 1138823) (lf 837769598330101906) (lf 139104127393965) (lf 1138823)) (node (lf 10035389073414974177288) (lf 14228750536) (lf 139104664395965) (lf 10035389073414974177288)) (node (lf 50029859659787) (lf 120410953392339) (lf 3539297) (lf 50029859659787)) (node (lf 127005338427527) (lf 6241869853) (lf 136350046027806) (lf 127005338427527))) (node (node (lf 13745036271623) (lf 12282405017) (lf 1085498367650955440) (lf 13745036271623)) (node (lf 12013756563) (lf 14564335817) (lf 3547567) (lf 12013756563)) (node (lf 8043492070650799079562) (lf 14832836821) (lf 3416479) (lf 8043492070650799079562)) (node (lf 102266125508746) (lf 14967070935) (lf 1523770) (lf 102266125508746))) (node (node (lf 13624369291) (lf 103366643826858) (lf 13724918087124272185396) (lf 13624369291)) (node (lf 47830836387863) (lf 1679437) (lf 3359023) (lf 47830836387863)) (node (lf 8117414155484147122316) (lf 122609976631495) (lf 138548129792016) (lf 8117414155484147122316)) (node (lf 1360113478899417102) (lf 6912794663) (lf 131955757547606) (lf 1360113478899417102))) (node (node (lf 25840603750407) (lf 12684992669) (lf 843863) (lf 25840603750407)) (node (lf 1261056275853262856) (lf 8781587041621250719886) (lf 3359055) (lf 1261056275853262856)) (node (lf 999886538786652302) (lf 119311441764505) (lf 117658213859356) (lf 999886538786652302)) (node (lf 132503030833297) (lf 13282196222757367775272) (lf 1982578) (lf 132503030833297)))) (node (node (node (lf 1105927) (lf 16443154611) (lf 16175194343) (lf 1105927)) (node (lf 114909770817679) (lf 118210990497927) (lf 139104060407996) (lf 114909770817679)) (node (lf 102815008792731) (lf 133605092909203) (lf 3482023) (lf 102815008792731)) (node (lf 7046766631) (lf 8389369885) (lf 113261912113206) (lf 7046766631))) (node (node (lf 900812294652559497) (lf 12282306713) (lf 64329148424243) (lf 900812294652559497)) (node (lf 1220629) (lf 14564270217) (lf 3522833) (lf 1220629)) (node (lf 8043618172539877081226) (lf 14832803989) (lf 83572547584016) (lf 8043618172539877081226)) (node (lf 11879686315) (lf 14967038111) (lf 138550948364346) (lf 11879686315))) (node (node (lf 9887797121271134789642) (lf 1548349) (lf 139104664576213) (lf 9887797121271134789642)) (node (lf 118209782161559) (lf 14832771277) (lf 3424567) (lf 118209782161559)) (node (lf 157232243359758) (lf 999917878962176198) (lf 113259898847256) (lf 157232243359758)) (node (lf 1071953480082866342) (lf 131407143526599) (lf 126458467762266) (lf 1071953480082866342))) (node (node (lf 113809185431691) (lf 9298010295745849426076) (lf 8121131113) (lf 113809185431691)) (node (lf 10805780629) (lf 7583965263) (lf 3277139) (lf 10805780629)) (node (lf 10805813401) (lf 1117012018828214424) (lf 131951865233436) (lf 10805813401)) (node (lf 8855234388183685070992) (lf 136904835915977) (lf 136355548954736) (lf 8855234388183685070992)))) (node (node (node (lf 13355786375) (lf 1499191) (lf 16040911023) (lf 13355786375)) (node (lf 7674638256168252833928) (lf 1035941177416278150) (lf 3187075) (lf 7674638256168252833928)) (node (lf 120407060603019) (lf 5973385299) (lf 3342709) (lf 120407060603019)) (node (lf 1384585) (lf 121510733389981) (lf 1490998) (lf 1384585))) (node (node (lf 2885902347) (lf 2039977) (lf 134706483585203) (lf 2885902347)) (node (lf 117108525703317) (lf 50033081294923) (lf 3522845) (lf 117108525703317)) (node (lf 10478164998020038606860) (lf 5973401623) (lf 102264245534736) (lf 10478164998020038606860)) (node (lf 12685025453) (lf 193520221225040) (lf 1687630) (lf 12685025453))) (node (node (lf 112711552966797) (lf 12685107357) (lf 1135043461982617780) (lf 112711552966797)) (node (lf 100615985488007) (lf 8707854109071898132620) (lf 3506491) (lf 100615985488007)) (node (lf 122606352326811) (lf 999917328870719638) (lf 1245208) (lf 122606352326811)) (node (lf 62125695688721) (lf 1071984270166999238) (lf 136354072559706) (lf 62125695688721))) (node (node (lf 113810124955787) (lf 1450145) (lf 16712114393) (lf 113810124955787)) (node (lf 14563877001) (lf 114912858316945) (lf 3539291) (lf 14563877001)) (node (lf 1417385) (lf 121510733439131) (lf 100066161770526) (lf 1417385)) (node (lf 102816619602099) (lf 1080992019110232232) (lf 138555109113976) (lf 102816619602099)))) (node (node (node (lf 11208417415) (lf 12282388631) (lf 1657386792259289136) (lf 11208417415)) (node (lf 12013707411) (lf 14027399367) (lf 3326211) (lf 12013707411)) (node (lf 102815008776331) (lf 14564368595) (lf 3187075) (lf 102815008776331)) (node (lf 96218878664843) (lf 1135028616763703500) (lf 113262180548666) (lf 96218878664843))) (node (node (lf 10403045515) (lf 1414163272303001626) (lf 134156727763122) (lf 10403045515)) (node (lf 1237015) (lf 119860593524939) (lf 3473695) (lf 1237015)) (node (lf 121508719763613) (lf 119311441748167) (lf 126453501706256) (lf 121508719763613)) (node (lf 15906349229) (lf 1884387) (lf 138552290541646) (lf 15906349229))) (node (node (lf 25840603766799) (lf 139100906021037) (lf 991287) (lf 25840603766799)) (node (lf 6715326495144419672198) (lf 131405666967751) (lf 3178821) (lf 6715326495144419672198)) (node (lf 720663361889681550) (lf 5973385241) (lf 86871887822876) (lf 720663361889681550)) (node (lf 11879702673) (lf 1071983720075411622) (lf 133056342933606) (lf 11879702673))) (node (node (lf 7600842263877932630150) (lf 178126521466952) (lf 1711436585663037532) (lf 7600842263877932630150)) (node (lf 50029859676187) (lf 1080978823360118928) (lf 3440993) (lf 50029859676187)) (node (lf 10847144912192706764806) (lf 999919527894007962) (lf 119857371365406) (lf 10847144912192706764806)) (node (lf 102816619585683) (lf 68727060930605) (lf 102816619585683) (lf 102816619585683))))) (node (node (node (node (lf 1204359) (lf 1089973376486105234) (lf 138554573168844) (lf 1204359)) (node (lf 10035389090457605750796) (lf 1630279) (lf 139104597410012) (lf 10035389090457605750796)) (node (lf 50031738740763) (lf 133605092925651) (lf 3211625) (lf 50031738740763)) (node (lf 127005875298439) (lf 68725718605853) (lf 138549069316126) (lf 127005875298439))) (node (node (lf 40133852274697) (lf 1499305) (lf 1085497268139327664) (lf 40133852274697)) (node (lf 14161240211) (lf 15638077641) (lf 3178765) (lf 14161240211)) (node (lf 8043618172539944263826) (lf 16443449557) (lf 3506557) (lf 8043618172539944263826)) (node (lf 102266259726474) (lf 14967070927) (lf 131953878499386) (lf 102266259726474))) (node (node (lf 13624500363) (lf 103366643826842) (lf 139104933028083) (lf 13624500363)) (node (lf 47832447000599) (lf 5436448781) (lf 3506479) (lf 47832447000599)) (node (lf 8117414157133615890572) (lf 122609976631447) (lf 85772107743256) (lf 8117414157133615890572)) (node (lf 1360113478899384334) (lf 131407277777123) (lf 133055269191766) (lf 1360113478899384334))) (node (node (lf 43433863667727) (lf 16980091053) (lf 843831) (lf 43433863667727)) (node (lf 1261056275853246472) (lf 8781650092566125265038) (lf 3457359) (lf 1261056275853246472)) (node (lf 10805829789) (lf 136903762043081) (lf 119857237147676) (lf 10805829789)) (node (lf 11879653521) (lf 136905372803303) (lf 2031736) (lf 11879653521)))) (node (node (node (lf 4764803079) (lf 1548469) (lf 16175194319) (lf 4764803079)) (node (lf 6493974569610265067656) (lf 127008023109831) (lf 1958111) (lf 6493974569610265067656)) (node (lf 120407194837147) (lf 981902380739747986) (lf 3506545) (lf 120407194837147)) (node (lf 1384615) (lf 139103053766869) (lf 117659958689846) (lf 1384615))) (node (node (lf 1138699) (lf 1482905) (lf 7718199347) (lf 1138699)) (node (lf 15944596496403) (lf 15638012041) (lf 3424537) (lf 15944596496403)) (node (lf 1286173) (lf 9003002018649834406036) (lf 85771570872336) (lf 1286173)) (node (lf 12684992683) (lf 14966972575) (lf 117661569302606) (lf 12684992683))) (node (node (lf 95117487743115) (lf 68723570860061) (lf 139104664576181) (lf 95117487743115)) (node (lf 100615985488019) (lf 15906513101) (lf 3506487) (lf 100615985488019)) (node (lf 157232243326990) (lf 999917878962176150) (lf 117657945423896) (lf 157232243326990)) (node (lf 1071953480082866318) (lf 131407143526567) (lf 1785946) (lf 1071953480082866318))) (node (node (lf 87420906365063) (lf 1548465) (lf 8121131097) (lf 87420906365063)) (node (lf 119307817394325) (lf 5436465169) (lf 3342675) (lf 119307817394325)) (node (lf 10805813393) (lf 1794139) (lf 133051376877596) (lf 10805813393)) (node (lf 1466419) (lf 136904835915945) (lf 138554572243056) (lf 1466419)))) (node (node (node (lf 10134610055) (lf 3691307031) (lf 1080995317645164718) (lf 10134610055)) (node (lf 1543675923) (lf 1646665) (lf 3195139) (lf 1543675923)) (node (lf 120409073885339) (lf 7852433491) (lf 3252619) (lf 120409073885339)) (node (lf 1908905) (lf 139103053766813) (lf 131953610063926) (lf 1908905))) (node (node (lf 5033385995) (lf 2039961) (lf 133605898215603) (lf 5033385995)) (node (lf 954862087250813074) (lf 50033081278475) (lf 3359007) (lf 954862087250813074)) (node (lf 121506840682651) (lf 5839151175) (lf 113259361976336) (lf 121506840682651)) (node (lf 11879686285) (lf 23623073880) (lf 131955220676686) (lf 11879686285))) (node (node (lf 918820095555379338) (lf 16980091067) (lf 991347) (lf 918820095555379338)) (node (lf 118208171532423) (lf 1695823) (lf 3522875) (lf 118208171532423)) (node (lf 122606352326807) (lf 1777753) (lf 131951596797976) (lf 122606352326807)) (node (lf 11879702701) (lf 1071984270166999206) (lf 138553095848026) (lf 11879702701))) (node (node (lf 113810124955783) (lf 12617908384) (lf 16712016089) (lf 113810124955783)) (node (lf 7969714099905612644488) (lf 114912858284177) (lf 3318163) (lf 7969714099905612644488)) (node (lf 1482925) (lf 999920078253867210) (lf 102265185058846) (lf 1482925)) (node (lf 133602945179827) (lf 1117020816129196200) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 13355901063) (lf 12282290327) (lf 1085498367919587536) (lf 13355901063)) (node (lf 10403111059) (lf 14564270279) (lf 3449251) (lf 10403111059)) (node (lf 120407194820747) (lf 14832804051) (lf 3219847) (lf 120407194820747)) (node (lf 102815948431499) (lf 995415378645057692) (lf 117660227125306) (lf 102815948431499))) (node (node (lf 11476787339) (lf 1414163272302936090) (lf 1099011914909499570) (lf 11476787339)) (node (lf 17044108140563) (lf 113263389532298) (lf 3490079) (lf 17044108140563)) (node (lf 6936696433977169445004) (lf 119311441748119) (lf 1179664) (lf 6936696433977169445004)) (node (lf 15906218125) (lf 1982691) (lf 119861129461846) (lf 15906218125))) (node (node (lf 43432789811215) (lf 139100906021021) (lf 942183) (lf 43432789811215)) (node (lf 1253401) (lf 131405532717255) (lf 3293509) (lf 1253401)) (node (lf 999887088878043286) (lf 5973286937) (lf 100066027552796) (lf 999887088878043286)) (node (lf 16174686383) (lf 1908841) (lf 136354877866086) (lf 16174686383))) (node (node (lf 7600842271574581174410) (lf 1679561) (lf 1711436585662906428) (lf 7600842271574581174410)) (node (lf 50031738724379) (lf 1080978823360086160) (lf 3473761) (lf 50031738724379)) (node (lf 127004935774343) (lf 1810525) (lf 126454441230366) (lf 127004935774343)) (node (lf 133603213631667) (lf 139104396091597) (lf 133603213631667) (lf 133603213631667))))) (node (node (node (node (lf 1204363) (lf 7852171315) (lf 131957301805228) (lf 1204363)) (node (lf 10035389090457605750792) (lf 12027736550504451858438) (lf 139104597409980) (lf 10035389090457605750792)) (node (lf 87421711769747) (lf 133605361361107) (lf 3285391) (lf 87421711769747)) (node (lf 819750800968704134) (lf 8389369941) (lf 1425454) (lf 819750800968704134))) (node (node (lf 900812294115631238) (lf 1499289) (lf 1990771) (lf 900812294115631238)) (node (lf 14161436819) (lf 14027399305) (lf 3195149) (lf 14161436819)) (node (lf 8043618172539944263818) (lf 14564368533) (lf 3539325) (lf 8043618172539944263818)) (node (lf 1417261) (lf 14967070879) (lf 133053390143546) (lf 1417261))) (node (node (lf 7453250302387237781643) (lf 103366643761306) (lf 136905641320661) (lf 7453250302387237781643)) (node (lf 118207768879251) (lf 7315496973) (lf 3522863) (lf 118207768879251)) (node (lf 1288046537603203086) (lf 118211661586583) (lf 86871619387416) (lf 1288046537603203086)) (node (lf 1360112928808026126) (lf 128108608643271) (lf 136353804124246) (lf 1360112928808026126))) (node (node (lf 87420906365067) (lf 16980091037) (lf 712759) (lf 87420906365067)) (node (lf 10268893333) (lf 1712209) (lf 3539279) (lf 10268893333)) (node (lf 10805829785) (lf 119311441666201) (lf 126454307012636) (lf 10805829785)) (node (lf 16174686377) (lf 132506789404873) (lf 2064508) (lf 16174686377)))) (node (node (node (lf 1543626759) (lf 2007221) (lf 16175194287) (lf 1543626759)) (node (lf 7674638247921714299016) (lf 118211393151111) (lf 1949918) (lf 7674638247921714299016)) (node (lf 102814874558611) (lf 1089990970819895442) (lf 3539313) (lf 102814874558611)) (node (lf 15637749927) (lf 121510733455517) (lf 119858981978166) (lf 15637749927))) (node (node (lf 1006739467) (lf 2039989) (lf 134706483716307) (lf 1006739467)) (node (lf 46731190542357) (lf 8560262142083443769480) (lf 3522841) (lf 46731190542357)) (node (lf 10478164980977407000588) (lf 1761367) (lf 86871082516496) (lf 10478164980977407000588)) (node (lf 11611234445) (lf 1004422578034032798) (lf 119860592590926) (lf 11611234445))) (node (node (lf 95118293049483) (lf 12685107381) (lf 1135043461982863540) (lf 95118293049483)) (node (lf 118208171532435) (lf 15906611405) (lf 3359035) (lf 118208171532435)) (node (lf 88521357615255) (lf 972895731106496662) (lf 119856968712216) (lf 88521357615255)) (node (lf 1071953480082833550) (lf 127008828350631) (lf 131956025983066) (lf 1071953480082833550))) (node (node (lf 96216999387271) (lf 1548449) (lf 1693419988130267224) (lf 96216999387271)) (node (lf 10268876937) (lf 7583965201) (lf 3359067) (lf 10268876937)) (node (lf 10805780625) (lf 1558296054712647706) (lf 136349911810076) (lf 10805780625)) (node (lf 32439284441139) (lf 136905372803273) (lf 136355683172466) (lf 32439284441139)))) (node (node (node (lf 11208351879) (lf 1396146124410372118) (lf 1657386792527921232) (lf 11208351879)) (node (lf 5570453523) (lf 4899528713) (lf 3227907) (lf 5570453523)) (node (lf 102815008776339) (lf 5704933397) (lf 3424633) (lf 102815008776339)) (node (lf 1400875) (lf 139103053717661) (lf 136351656640566) (lf 1400875))) (node (node (lf 9597722763) (lf 1116992775226982552) (lf 134156727894226) (lf 9597722763)) (node (lf 954862087519248530) (lf 120410282221707) (lf 3408159) (lf 954862087519248530)) (node (lf 121506572230805) (lf 5839151127) (lf 117657408552976) (lf 121506572230805)) (node (lf 15906250925) (lf 23623073872) (lf 133054732320846) (lf 15906250925))) (node (node (lf 918828892453732493) (lf 139100906021045) (lf 991335) (lf 918828892453732493)) (node (lf 118209782210711) (lf 1504246261309063182) (lf 3350935) (lf 118209782210711)) (node (lf 122606352326799) (lf 8120901719) (lf 136349643374616) (lf 122606352326799)) (node (lf 132503030849709) (lf 1044962122311188646) (lf 1884262) (lf 132503030849709))) (node (node (lf 6420178585566483398790) (lf 630857) (lf 136905574121688) (lf 6420178585566483398790)) (node (lf 1269787) (lf 132505178579089) (lf 3375457) (lf 1269787)) (node (lf 12081004712) (lf 999920078253867162) (lf 113260301500446) (lf 12081004712)) (node (lf 133603213615283) (lf 1117024664621220008) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 13356032135) (lf 100617260679318) (lf 1085498367919587504) (lf 13356032135)) (node (lf 12013723795) (lf 15638012103) (lf 3482023) (lf 12013723795)) (node (lf 120409073901723) (lf 16443416787) (lf 3375485) (lf 120409073901723)) (node (lf 102266259734699) (lf 1135028616763703452) (lf 119859250413626) (lf 102266259734699))) (node (node (lf 13624270987) (lf 1414162721943142426) (lf 133605831098546) (lf 13624270987)) (node (lf 17044108140551) (lf 119860459298954) (lf 3522847) (lf 17044108140551)) (node (lf 8117414157133615939732) (lf 122610110881991) (lf 133050571571216) (lf 8117414157133615939732)) (node (lf 8707709976289488486540) (lf 1892455) (lf 126458199326806) (lf 8707709976289488486540))) (node (node (lf 43433863553039) (lf 12685058205) (lf 942167) (lf 43433863553039)) (node (lf 48929945346069) (lf 8781650092566125297862) (lf 3211591) (lf 48929945346069)) (node (lf 999887088878043278) (lf 8120901657) (lf 102265050841116) (lf 999887088878043278)) (node (lf 11879686289) (lf 66528037642343) (lf 138553901154406) (lf 11879686289))) (node (node (lf 7600842271574581174406) (lf 1745097) (lf 1711436585126035516) (lf 7600842271574581174406)) (node (lf 32437673615379) (lf 1728595) (lf 3490145) (lf 32437673615379)) (node (lf 100617059360903) (lf 6241869901) (lf 1294366) (lf 100617059360903)) (node (lf 133602945163411) (lf 139104396091565) (lf 133602945163411) (lf 133602945163411))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d22fac2a30505 0xd7c2a844b58a52 0x17ac1af85548bef 0x17de2fb85dc8bf3) (w 0xdaa28bc5190a2d 0xd9c14145fb8546 0x130e29484c28bfb 0x5342ffc4b509ed)) (q (w 0x133e29484ce8c03 0x17662ec82ef0a75 0xa0a301c18f07ed 0x128c25f460585a6) (w 0x173c1c1856a897f 0x181e17783b88ad7 0x16fe22b84590b7d 0x16fc2ee84630b8d))) (q (q (w 0x182e082814a8c13 0x183622c84670b2d 0x18342e3845b0b19 0x115c22d85908b1b) (w 0x165c23285dc8b23 0x80400445918b22 0x183e06b81628bbb 0xd42308c20f08a5)) (q (w 0xa0a309c29b0546 0xbc614d829305e2 0xf4624783d106a1 0x80a30ac0c10299) (w 0x6c424346178412 0x111421d4619835a 0x187611681768c37 0x187e290852309f1)))) (q (q (q (w 0x1392310c50109fd 0x9840bb44e58a16 0x127624e84ca8a17 0x51c265c5ff076d) (w 0x43c0888008828f 0x13be29484ee8c47 0x148c268462589ee 0x189e14682de89a3)) (q (w 0x99424581b704e9 0x1876118861c8c53 0xd2a1b1c3630bf9 0x1c09245fd8612) (w 0x4740044125824e 0x18ae0f6823a824f 0x18b62e484590be5 0x18be2dc845b0b15))) (q (q (w 0x732263c4a3098d 0x75413a419b8336 0x87a319c2650c63 0xe4414146358302) (w 0x148629185208723 0xeda25ec4a10979 0x5da250c4a109fe 0x136c13d463783aa)) (q (w 0x18ee11881768c73 0x18f62ce84590b51 0x18fe2bc84590b05 0x15ce2b9845b0b05) (w 0x90a0ecc1d90c6d 0x2231bc2450082 0x13da320c11b022e 0x572261c1c50986))))) (q (q (q (q (w 0x14a427146438232 0xb64294c4f709c7 0x13c2323c3b70c8b 0x111423b46498a46) (w 0x19360f082748c97 0xb9416f803f00ed 0x60420983d880ef 0xcac09b80b685bf)) (q (w 0xa941fa40b78132 0x159a09bc421083e 0xb962d0857d01f2 0x193e12781f30485) (w 0x194615182a90845 0x8da24fc49f0a11 0x1022284c17302ea 0x194e211841f059a))) (q (q (w 0xddc1bd82c90579 0x195e14780208cab 0x49a32cc20d04d5 0x682093c09d01aa) (w 0x196e1228249035a 0x232ec51b0921 0x1352248c4930922 0x93423e44938946)) (q (w 0x1356267851e8947 0xbe223dc38b08f5 0x197e20f8421054a 0x11421c6c38d0721) (w 0x9541234391864a 0x6b40d981cc8cc3 0x199613084888cc7 0x13a2333c3290915)))) (q (q (q (w 0xdea274c4db0a36 0x1044313451b8612 0x6c00f83528c4f 0x19ae19182828cd3) (w 0x19b600b801f05c1 0x1074210819107e9 0xc9415582828323 0x19c614783528cdf)) (q (w 0xfce23b819507e5 0x87c339c18d0311 0x19de10682748ceb 0x9ec000865d09b5) (w 0x2b4012802309b7 0x8e07080e3015e 0x51232ec06702bd 0x7f410f467984c6))) (q (q (w 0x19f612882468cf7 0xe7e1cf82810741 0x10da1d0c5010a19 0xd9423b450d8652) (w 0x65423b43f187e2 0xb2c168808e8cff 0x1a0e2ff83b48d03 0x3dc1be86858292)) (q (w 0xb241bb468786ea 0x30c0a442c986f6 0x1a2e0fe843e8d13 0x12da346c22103b1) (w 0xad426d45238a46 0x10c15e468f8566 0x114215ec37706ea 0x1022348c20b0866)))))) (q (q (q (q (q (w 0xd041964693859e 0x14a41d94347868e 0xa234ac2eb05ae 0x64c009c0130542) (w 0x1a5e1f284228543 0x13c234cc1050291 0x6dc34944f18a46 0xa0a291c423083a)) (q (w 0x194420f86938802 0x1a6e2ff83b88ca3 0x174176869d8296 0x1a8607c81488d3f) (w 0x24c04880110051 0xea414683528023 0xdbc31283b48127 0xe861d084fe8c4b))) (q (q (w 0x52227fc1fd0871 0xd7c1da46a38d36 0x19c0b4815a8d4b 0x1a9e2ff814882b7) (w 0x761a5801d0699 0xd2a354c24d0475 0xf52355c01d0526 0xf6a0c6c3ed031a)) (q (w 0x11da1f6c3d30c06 0x1114242460387ca 0x137626e827a890b 0x10dc21f820b08a5) (w 0x9ee274827a8d5b 0x1072274c28d0695 0x1740a546af87ca 0x1ace14282d88d63)))) (q (q (q (w 0x189a28dc3a30a35 0xea433846278752 0x126e24d80008ce3 0x224ac4950001) (w 0x12640004497892e 0x126628c84ac8003 0x12aa256c5010961 0x136425744ab89b2)) (q (w 0x12c626c84b2895f 0x1252253c51d094d 0x145424b44958a3a 0x62838000892f) (w 0x1322259c4f509b9 0x135c24d44c989ae 0x135e18f86908937 0x29c00482910619))) (q (q (w 0x137607e86a889b3 0x108227ac21b0c2d 0x1040d04501859e 0x1405086748a0f) (w 0x91402081228a2b 0x1c052865a8a33 0x143618e850c8a3b 0x1a4621c831f087d)) (q (w 0x1022354c40b091d 0x102620e8423036e 0x9d235ac4470c05 0xf40d046b784c6) (w 0x1aee0f081768d73 0x7b435ec2ff0875 0x1b061f285228d7f 0x22361c2550915))))) (q (q (q (q (w 0x22362c0d101b2 0xa441a946c78522 0x1b2e11981768d93 0x13c41b746cd845e) (w 0x1374215836e8d9f 0x5c00446d188fa 0x1b5603681608da7 0x9d236bc25f02ed)) (q (w 0x11f236cc1e104a2 0x10b421484dd09aa 0x3f43684429870a 0xe141b7442d870a) (w 0x8940f544d581f6 0x1456053851489bb 0xc02368c01906a5 0xe64141427b84f6))) (q (q (w 0x28418746db872e 0xf4a36ec3510696 0x1b7e144840b07ce 0x1082370c1e904e9) (w 0xa241e946e383d2 0x1084152841e8dcb 0x1ba60f484228dcf 0x1bae2258305086d)) (q (w 0x1022376c44d0871 0x1bbe205827d07ce 0x5da050c0a10011 0x36436446f183ca) (w 0x11f430f83b48d93 0xf6c14f83d48de7 0x1bde14883508deb 0x109237cc4cb0291)))) (q (q (q (w 0x29c28e46fb87f2 0x9fc14486dc8a3b 0x1b3e36781488dbb 0xe3e1c9838f0505) (w 0x11fa1c9c0d50ded 0xe2c12683b70c3e 0xf4c00f81868c3f 0x82410246fd87aa)) (q (w 0x34c0c286ff843e 0x1b0620586c08e03 0x1c0e1b283610505 0x1bda372c3eb0dc9) (w 0xb2c2fa470581b2 0x8340bb45f58646 0x1c1e0fd821e841b 0x522384c26502ed))) (q (q (w 0x6d40a2470b8182 0x1c3e0fe82448e1b 0x1214243825d0739 0xffc2434711888a) (w 0xa0c1fe84848e27 0x10b6126842c8e2b 0x1c5e208828d07a5 0x142a38cc09f0489)) (q (w 0x9fc1ce450b84ca 0x12cc28884428e37 0x14461ee83d88967 0xd3238ec1df0c39) (w 0x10da38fc30b01a2 0x5da390c305088e 0xc2c1a6472383ce 0x1c9e131863a8e4b))))))) (q (q (q (q (q (q (w 0x105e20b83a10771 0xc3a394c3570771 0x274049472b8636 0xaa41f6472d814a) (w 0xffc0bb472f87a6 0x1cce14084068e63 0xbbc30383a10835 0x1cd613181768743)) (q (w 0x1c8a39bc0cd02b9 0xb3c20e472383c2 0xffc366441d8506 0x1cee00d80da8e73) (w 0x68239ec1b7090d 0x3f41b7473f8356 0x28600d80a08e83 0x191a322c6450765))) (q (q (w 0x76c0e74647850a 0x1d16126847e8e87 0x1d1e07f81010935 0x10da3a4c3830c49) (w 0xa0c3a5c3250636 0x1be03781ce8e9b 0xb5a3a7c1d70399 0xf400445298a52)) (q (w 0x914123809f002a 0x1b5a3a8c15d02be 0x77c35b46d784c6 0x1d4e10082448d6f) (w 0x2660a080990289 0x1d560fb84490871 0x1d5e12380a30485 0xaa3acc0fb0295)))) (q (q (q (w 0xdda015c0f30326 0x2841a840f3871a 0x1cac1a841938696 0x1d6e04f80088e57) (w 0x10fc21b820b0405 0x1d7e0d881768ebb 0xa4a321c0cf0c85 0xd4c1a68761853a)) (q (w 0x1d96184843e8ec7 0x61a3b3c1b1083d 0x1da61e983db031e 0xa3c338831b06a1) (w 0x1dae067815c8637 0xa0a3b6c28d07b5 0x19cc37f476f8512 0x121c167839c8ce7))) (q (q (w 0x5a429e47718912 0xaa414f83508ee7 0x125c2548048853f 0x6c40de80468eeb) (w 0xd3400c87608eef 0x5c37f476186a6 0x641ed47798ce6 0xdac1a6477b802e)) (q (w 0x1dfe206848e8efb 0xc1e141830701e5 0x5ea3c0c1bf02ed 0x14ba0bdc4950982) (w 0x14d2260c05f00ca 0x1306260857700b6 0xee220bc2eb082d 0x1582294c2eb0a52))))) (q (q (q (q (w 0x1e0e2cd857701f2 0x68a3c2c38b0769 0x1b4a3c3c1cb035a 0x1b4e0e681cb0076) (w 0x5da3c4c25102ed 0x46c123478b8332 0x1d5c369478d833a 0xc74187478f848e)) (q (w 0x1a44308479186e6 0x6b412247938872 0x199c22842498492 0xb3c20784068ccf) (w 0x186424484870342 0x101c20781a08f2b 0xa04194848b0362 0x28c10f47958f2a))) (q (q (w 0x199e333844e8f2f 0x1e6617682ef0b69 0x15c61c083830ae1 0x4a23b0c6c90ec1) (w 0xd7c2a2479b8612 0xd7c2a7479d8ade 0xa7c1fa479f8ba6 0x1e86209848e87eb)) (q (w 0x1e8e2d484570b41 0xb5a302c2fd0c09 0x45c3b547a589c6 0x7c395476b8756) (w 0x5fc10f46698cd2 0xae155802a8f4f 0x1ea6033806d0011 0x1d400c872b0ec1)))) (q (q (q (w 0x1cae08d811f0012 0x58a3b0c01902c5 0x1d823adc75b00f6 0x1df23b0c3ab01aa) (w 0xc3e13e8281061e 0x8943bec22102ed 0x15941c585d48f57 0xf412347ad8ae2)) (q (w 0xeea3d7c11b02be 0x6ac0bb47b18816 0x1ed622284868f67 0x101a3dbc1990d99) (w 0x101e2448487059e 0x1af23dcc1d9039d 0x7406d46bd8882 0x6c0e747bb869a))) (q (q (w 0xe723dec48d002a 0xca436d82cb071a 0xbec13e82fc8f7f 0xbf614082f885f7) (w 0x12340d881b70395 0x1f0e17583b68f83 0x122a3e2c2cb0739 0x107a3dfc4870f7e)) (q (w 0xfda3e3c3e50816 0x65623a81950552 0x123a23ac0430255 0x123417147c98822) (w 0x103421142e185c2 0xa9615283f685c7 0xd661ab83590aad 0x1cda3e5c35f0a99)))))) (q (q (q (q (q (w 0x812066c0cd0f2e 0x1e5e1058433014e 0x1f2e1ac87cb0b8d 0x72a3e6c0d10011) (w 0x183a3e7c1cf007a 0xbac34e46418c82 0x1f4e17583b88fa3 0x17f23c8c0a50f21)) (q (w 0x102c35745fd8746 0x183e1d5860e8d5f 0x190a274c3a909d1 0xea418d46438756) (w 0x1db6208876c8637 0x1c023d3c0d90f4d 0x24c32a4701800a 0x1f4001807e8fab))) (q (q (w 0x1fe1d5864080fb 0x1f52214c24d0851 0x114c21c46418746 0x5436847d58d22) (w 0x16ec1768542802b 0x14b417685608da3 0x1f3c0d881a28a5b 0x98c3d541a38396)) (q (w 0x1cda3ecc2750faf 0x1043694737820e 0xf5437a83f68da7 0x177c1ef85f28fb7) (w 0x1f7e13287aa8fbb 0xd32105c20b02ed 0xab4014431f863e 0x43e08780088fc3)))) (q (q (q (w 0x193c283c5070489 0x1f12327c24f02ea 0x1e4a3e2c4210896 0xffc24547e383fa) (w 0xffc33387128fcb 0x1fa60d882428fcf 0x6fa3f5c3dd07ad 0x5da02ac40500aa)) (q (w 0xc2421b440583e6 0x76184801c8fdb 0x5da3f7c1fd0485 0x199c24347f1844a) (w 0x135c3c884888fe7 0xd4c14e866a8feb 0xe40df466b869a 0x1fe614e836a8fef))) (q (q (w 0x1f323fdc25b02ed 0x1ccc22847a78f4e 0x1fea399c4070fe6 0x6dc3f9425784ae) (w 0x74c29747cd8e66 0xdbc35e847c8ff7 0x1ff61d1848e8d7b 0x6823ffc3a9091d)) (q (w 0x146a400c1b10826 0x10ea022c041008a 0xea42d7451b8a3a 0xff417c48038746) (w 0x15921fec41f0846 0x52c305842381f2 0x108e0828422900b 0x121a403c2550485))))) (q (q (q (q (w 0x11942ed480984aa 0x107c205859308c2 0x8a4243847103c2 0x1ce436682650f6a) (w 0x1ce61af85e4883f 0x4142ad480b8aa6 0x3ec2af455b81fa 0x15d4061859c901b)) (q (w 0x11542e9480f8a92 0x19ac1bb45d18ba2 0x20461d183090592 0xa8e14d82a30bf9) (w 0x204e3e180650c01 0x72a40ac16904e9 0x62c1f141b38366 0x13c426a418b8782))) (q (q (w 0x110c26485128783 0x1e020f8c20703e2 0x9d2103c03d006e 0x8640e543e383b6) (w 0x6743f744438486 0x7f421d44c984a2 0x1e060ef82748a27 0x52a40bc1810f81)) (q (w 0xeda40cc10500b6 0xe2c2b1481b8702 0x207e032814a903b 0x28232ec1090cb9) (w 0x40424840a18572 0x208e07c85629043 0xc3621f86910619 0x1af629086490d79)))) (q (q (q (w 0x1c9e116872704e9 0x136a40dc2ef1035 0xc6404a800f0532 0xedc23e82c5005e) (w 0x4c40a58149076a 0x12f4310851f0266 0x8ec26984cf095a 0x3e12680f90716)) (q (w 0xbe08283810df1 0xffc24586e70db5 0xb160da813c812b 0x1d0218cc6e70719) (w 0x1114244438d8706 0x136e07f8820895b 0x18ac1c081050d79 0x2ec34c451f820a))) (q (q (w 0x171622a85c48c57 0x12220fac1f50dd9 0x19430546ed86fa 0xe0434188189043) (w 0xc40d48774904b 0x11fc05e80bf058e 0x14843508133047a 0x13e425f84b10926)) (q (w 0xc607c824d0a06 0x4ce22c845f0bdd 0x6a62f983810ba5 0x16e211ec6010771) (w 0xed41db835705da 0x117e0d88246858f 0xcdc35347758376 0x1b3a19bc625076a)))))))) (q (q (q (q (q (q (q (w 0xcce19b83310666 0x183219bc2ef0bd9 0xd5c2a0460d846a 0x1ca2163c2c7076a) (w 0x1ca21abc56f0a5a 0xd5c1c585f30da2 0x1e6429e42c7858e 0x1a9e07b86a686af)) (q (w 0x1832342c0fb0d09 0x4d4122460d844e 0xbb42d746cf8276 0x1ca61da83b90702) (w 0x30c413c0650299 0x1fa612d87e89053 0x16ca342c3830d09 0x141c121482b85d6))) (q (q (w 0x122c1b882448a0f 0x117e12d845e905b 0x1fca417c25b0fc9 0x9140bb81fd08be) (w 0x17b41c085ce88bf 0x150c1c085389063 0x108416582f89067 0xec09142f98dce)) (q (w 0xbdc1ce4835811e 0xc6424542f78842 0xca417b4319891a 0x123438983ff105e) (w 0xdf41db41e383c6 0x20de22a856c85ef 0x15fa41cc1050665 0xcd41c6483b875a)))) (q (q (q (w 0x157422d856e866b 0x20f61be848a8abb 0x141a41fc7e902ed 0x14091484183ee) (w 0xe2c2b648438006 0xc002812a908b 0xb4c04c84748257 0xe64201848a8133)) (q (w 0x82c244447584d2 0x17cc1c088388417 0x1dd420248478ba6 0x11542db48498842) (w 0x212e148834e8b6f 0x21361d283ad0af5 0x21342bb83a70b5d 0x213e0c28008909b))) (q (q (w 0x17142e34851822e 0xeea099c1330b8b 0x18dc08b830d109e 0xe9c0fe867b048a) (w 0x213e2338592861b 0x179c429c3810b99 0xca436d839c90ab 0x1234243848b0dce)) (q (w 0x3dc0a5857e8dcf 0x216613287e690af 0x52a42dc1df02ed 0x11842c9485d81f2) (w 0x1aec13a485f8bc6 0x8b4431c70910c3 0x8d42c848658462 0x15fc40c853c90cf))))) (q (q (q (q (w 0x206429a48698b46 0x19442e486b8aee 0x168c2d9857f0ad2 0x15ec032880490bb) (w 0x5da436c59f0b5e 0x8d42c6486f8c52 0x2172439c3ab10e3 0xfa40bb4875897e)) (q (w 0x994130827107fa 0x31c185834e84e3 0xf64023817d0012 0xd9c14480570576) (w 0x9c40cf83e904fa 0x5bc24682650a16 0x16341d1886502d6 0x32442540c7883e))) (q (q (w 0xc1421d81f90012 0xe7415d8363008e 0x122424382cf00ae 0x7840bb819f089a) (w 0x21940b7816b03ce 0xb2c37340478746 0x18741ff848b0842 0xe8c09280c7008e)) (q (w 0x5ac0b7807d0b1a 0x217c246841f10ca 0x1872023c87310ce 0x1284262405784ca) (w 0xdf42608357038a 0x5e40bb862903be 0x8c411681d10fb6 0x123402b8275046a)))) (q (q (q (w 0x11c43988670b0e 0xe0c2658758818f 0x174c22d858e824b 0x15741d18125033f) (w 0x13040fcc5730b1a 0xd9e1ab823504e3 0x51a1fec16b02de 0x2ec073813d01ee)) (q (w 0x1b6c1b18289069e 0x10bc138837d08ea 0x6dc2608357090e 0x187431481df036a) (w 0x15cc2c6805704ea 0x11c1fe80c7046a 0x219c42f858710e6 0x15e34d885c808f))) (q (q (w 0x31e0ba8261080d 0x61c156801b01e9 0x1bf43ed819507ee 0x202405b84310b22) (w 0x6ac0db867d100e 0x8b430e86d90c52 0x123413a82350462 0x2104391401b84aa)) (q (w 0xbe441740b783c2 0x123405b861d07fe 0x20fc41640e784aa 0x9863fd8580828f) (w 0x1bf4142842f069d 0x9f427183f705b2 0x112c1db839d09ee 0x1234361880906fa)))))) (q (q (q (q (q (w 0xd3c1be8646855b 0x1f6c21884350912 0x20fc3ba8843030e 0xab612a848d055a) (w 0x200c2bb81250ac1 0x982156c3af055a 0x131c25f81c50296 0xbe61d1858c84c3)) (q (w 0x3a430e8591055a 0x8d4118822d01e2 0x59c26080e706ae 0x161c00d816b02de) (w 0x217200dc04710be 0x39e1db80478bfe 0x39a156c3ab0b19 0xb9c17c82ad0f5a))) (q (q (w 0x9d413181bb0842 0x8c4116817703c2 0x6c2c3848d046a 0xab63ac886c81cf) (w 0x116c23684a30b11 0x148427b85e5076a 0xe8c15684b7096a 0x14b42b9858d0716)) (q (w 0x130411a82710da2 0x39c0b5816f02ce 0x52a073c01b0b0e 0x106c2f04271897e) (w 0x50407b82710a1e 0xfdc13e827f0736 0x10ea17cc35707ba 0x2c41a184530406)))) (q (q (q (w 0x5e409e83d90166 0x131c13881c501ee 0xeac2b98591091a 0x10ec058861686c7) (w 0xcfc148802701ea 0xabc14483490686 0x2cc04c84530506 0xdf40a2814101de)) (q (w 0x140c1dc83b706aa 0x16442b982f906c6 0x6dc1ab82fb0982 0x5dc13681df036a) (w 0x8b439381d10462 0x1662013c3a30756 0x179422d846d08fa 0x16415684b70a42))) (q (q (w 0x92c13581b90122 0xb9c1da82750cee 0x15cc2ae8047076e 0x11c1db83570e3a) (w 0xeac1d180270f5a 0x217c2c3823510e2 0x1612013c01b01ce 0xd9a04cc5ab0c16)) (q (w 0x2c60b5816f02ce 0x9e2c380e7004e 0x18ec33b824f016d 0x116c2f940b38db2) (w 0x1bbc14140b78b32 0x11ec17f8441065a 0x14841fc840109aa 0xb9c25b84210c92))))) (q (q (q (q (w 0x2dc0cf81250eb2 0xe7c2c885730aba 0x3c407585c10746 0x59c0b582350c76) (w 0x8b4391848d0c1a 0x2cc0b781670982 0x9c00d885f0b0e 0x9d411887888167)) (q (w 0xd541a740e7845a 0xf4c28183b3086a 0xa4413882f90702 0x16442b980b7033e) (w 0x4441d785dd0192 0x13041ab848d022a 0x91c12181f901ee 0x6ac0da83570982))) (q (q (w 0x18740b9825103be 0x21cc07381d1046a 0x2cc013885f0b0e 0xe8c2e0401b8036) (w 0x2cc058801a804f 0xbdc245401b8b0e 0x2ce22a85e28163 0x3262cd80650ae9)) (q (w 0x14d2073c3a30b95 0x6a075c5b503a6 0xab42af401b844e 0x16e207ac80501df) (w 0x208c2ce411188b2 0x6d643485cc833f 0x6e00d83a910e1 0x7e60ba844d080d)))) (q (q (q (w 0x8c641c880d0665 0x82a00dc2270035 0x20842a3420b905e 0x9ae2a5854f0a92) (w 0x1df20c6c48d0319 0x5b413a81df03ca 0xffc22687f083cb 0xdf42f5848b0912)) (q (w 0x12fc28183b50c0e 0x7942a0805b029a 0x170413380c308b2 0x70400d87cb0266) (w 0x70400d855284db 0x20ec1d4822904da 0x174c342856e84db 0x158c34285bc855b))) (q (q (w 0x155a157c2ad08b2 0x4ba17cc4590186 0xc0413c83170092 0x125c00084a909d6) (w 0x1d6402d800180c2 0x189428184bf0962 0x3ec1c181a7076a 0x16f40bb80bd017e)) (q (w 0x89417c854d0ac6 0x4cc21382af0442 0x70400d82290f96 0x154c06185c08093) (w 0x9b41d48048825f 0x252024c83b074a 0xbac34d426d83c2 0x17842d982799052))))))) (q (q (q (q (q (q (w 0xbac07c869c855f 0x15542a5854900ca 0xabe15782f98a8a 0xaba0cfc19f103d) (w 0xc62157c1c10036 0xabc0bb81e107fe 0x155c1ef8550855f 0x1f6c2d98279082e)) (q (w 0x82c1de83f90bc2 0xdc410c81fd0916 0x1234157845f028e 0x70400d87cb075e) (w 0x88411482250a16 0x1f442f041478b82 0x5c2157c5b300ca 0x16e20f1c6d903c6))) (q (q (w 0x1e7a17dc54b06be 0xbec03282eb024a 0x78c157879d0bf2 0x6c22f817701ee) (w 0x8840a383a30382 0x20640004125844a 0x140c25f84b10eb2 0x2f405f83b50c4a)) (q (w 0x69c342838308aa 0x16e43c181771006 0x6197859b0ac2 0x15e2f082eb00ad) (w 0xed41dc82eb0ad5 0x19407a84b509ee 0x70400d82f90002 0x42a541e38746)))) (q (q (q (w 0x5da000c1c10036 0x13dc1da837d0fca 0x403280f5096a 0x49440583a303c6) (w 0x8840a381c10036 0x8841128709044a 0x1062000c57f0452 0x127c2e1853703a6)) (q (w 0xd5c1dc84fd08b2 0x4940b6886e824b 0x496133848b07f2 0x155c2e382790bd5) (w 0x1f2c09281478f96 0x1cc42d981c10036 0x99c1d783950916 0x18a40b68356824b))) (q (q (w 0x20fc202820b03c7 0xed41dc837d0916 0x1940a584b509ee 0x99c22f80f70b66) (w 0x86c26b834e8417 0xa142458489107e 0xbac3e182d906fa 0x20bc09a86d884f3)) (q (w 0x13dc13c85f902ee 0x52c25d84b509ca 0x82c1aa82fb00ca 0x70400d845f01ee) (w 0x894114822104ce 0xee41be81e28417 0x5b43c041e3876a 0x13dc13681e284f3))))) (q (q (q (q (w 0x9e4260814b096a 0x5dc2cd8803020a 0x14e2136c267091a 0x5ea157c5331042) (w 0x74c20d81c507c2 0x169441085ce82f7 0x5ee22b817a85f3 0x5ec2e981050b51)) (q (w 0x2fc01a82af05f2 0x5340a582d7017a 0x12fc271849f04d6 0x140c27b84fd098e) (w 0x6c13c81e306ae 0x5dc03282670382 0xd6092826d0746 0x9e41ff81e10cbd))) (q (q (w 0x78e133848d08ea 0x16a201ac03502ee 0x9ac410826d86be 0xd218bc79f05f6) (w 0x894092820b1016 0x6c10982210452 0x2c2000c0010382 0x99c0f181b706ae)) (q (w 0x15041af852a806b 0xed41db82fb05da 0x124000857e8163 0x106c28886088003) (w 0xd5c16c82850bc2 0x138c246827903c6 0x99c27e849f09ee 0x131c0e881c502f2)))) (q (q (q (w 0x14da024c1770a06 0x9e4092c54108b2 0x12402f817704ce 0x99c0b282750452) (w 0x1702024c3ad0756 0x78e1d581d188b2 0x15bc2d483350b8d 0xb6427783ab03c6)) (q (w 0x1f3413a41e389c6 0x117c0ac8153061a 0x12427b83ab03c6 0x1f14245415384ca) (w 0xffc38981e10fce 0x174a0acc265091a 0x54c0f1c5bd08b2 0x12411481590756))) (q (q (w 0x77c40a4153874e 0x54c0ac83568417 0x1241d683a70452 0x14f2024c2650416) (w 0x124105815380be 0x9d2024c17704ca 0x82c1d68165006a 0xd5c1dc403584ca)) (q (w 0xd411487cb02b2 0xeac1d382650416 0x6c0248177075a 0x8841d685b30382) (w 0x9941054035844a 0x601a80008093 0x12c14380250105 0x126c29984a509c2)))))) (q (q (q (q (q (w 0x9e422b82b30922 0x2f405f8103034e 0x5dc2d482d705b2 0x2084032814d0296) (w 0x12ac25f812d0afe 0xd627b84e30a06 0x40e0bb82790a5d 0xabc0acc27902ed)) (q (w 0x12fc01a82ed0206 0x20ca01ac36d0a06 0xee41da82ed02b2 0x12fc135410386da) (w 0x40c01ac503006a 0xdb40e0801b05aa 0x20ec40c85368417 0x166a135c86b0752))) (q (q (w 0xc3631e82b38752 0xe042dd83a90b91 0x9ac25a84f7076a 0x82c186817704f2) (w 0x9ae159859c8417 0xcbc22c88470c79 0x5dc13c852a8567 0xc3608288190d12)) (q (w 0x12d427b88550769 0x16c299431986da 0x5dc4078279029a 0xebc41d8319061a) (w 0x70400d820b065e 0x6c01a420b86da 0x17ca01ac36d0382 0x2c2186c55906be)))) (q (q (q (w 0xc341c081e5006a 0x1f2c1ac83a905f6 0x8840e0801b0416 0x32407740358452) (w 0x11c1da40ef8aea 0x158c40c80308417 0x20ec135854d0b92 0x70400d82d50752)) (q (w 0x140c25f836d0f5a 0xdb43d683b50416 0x11fc43a85268417 0x1522135c79d049a) (w 0x1b8c2fc426d84da 0xedc3e183f905ce 0x1234023826b0162 0x9b43e583a905f6))) (q (q (w 0x6c18681c10036 0x11e1b687ad0382 0xcbc1d782311075 0xd43d680470416) (w 0x20a01ac22906da 0xa1c13b80250096 0x124416c84e1094a 0x40405f82ed0e8e)) (q (w 0x534157808381fe 0x69c13c84570296 0x153c0bb85d300ca 0x4b40e0801b0af6) (w 0x138c28184ab097e 0x20c29b426b89ee 0x9e422b814b029a 0x5dc2e38065034e))))) (q (q (q (q (w 0x9ac1d185790a9a 0x12fc09681c10036 0x13dc27185030956 0x69e40185ac8107) (w 0x9ae0bb82790a71 0xe8c0bb82790a6d 0xe8c2cf426b84d6 0xbb41dc80830c7a)) (q (w 0x155a041c1a704d6 0xcbc22c863f1052 0x532135c503097e 0x5dc06182790982) (w 0x12fc135884d0a96 0x7942a042778a06 0x9dc1dc82ed08b2 0x88411480350106))) (q (q (w 0x20c08881c10036 0x20e01a82290442 0xea441d82b30b79 0xd41148083074a) (w 0x1f2c1d1879e8107 0xe8c0cf857884ef 0x17220cfc1a710da 0xace3d683a3103a)) (q (w 0x67c1d283a90b79 0xacc1da8503097e 0x152c3c18688833f 0xc6606186a085ab) (w 0xe942a7859f0aca 0x12fc135884d05aa 0x6c13b819f0a06 0xe2c2b7426b8382)))) (q (q (q (w 0xcbc22c862d05ab 0x15841c585ba865b 0xcfe19683b4866b 0x9dc041819f04d6) (w 0x8a40e0801b006a 0xed41c086d0806b 0xe8c29b40838772 0xd660d382ed0a72)) (q (w 0xe9441986071061 0xd8e1dc83b506ae 0xc3201ac2250069 0x21221b3c0b10702) (w 0x45412286bb091a 0xd6419782c7075e 0xb9c114822106c6 0xb542f941158772))) (q (q (w 0x56419682b2858f 0x6c13b83b5022a 0x8a411080350382 0xb561b38082822b) (w 0x15c41c081030b75 0x1f8441a4103876a 0x6c40de88430eae 0x1ba421081770eea)) (q (w 0xedc2fc885b05ce 0x79417d85710f86 0x4541b682d50206 0xd40e0801b091a) (w 0x179a081c2290442 0xed40f181158702 0x40c1d283a90f96 0x40e0e0801b0452))))))))) (q (q (q (q (q (q (q (q (w 0x7f409983a30ba1 0x16dc2dc41e5848a 0xb9c35983da865b 0xd662468421026e) (w 0x1f6c16c83c30bad 0x71c196835906ae 0x7f40cb81ab077a 0x91412387750432)) (q (w 0x215c11484e3091a 0x13dc25f84c702ee 0xd408185030442 0x8840ac43598982) (w 0x30c0d3415986b2 0x52c0a480650a96 0x6c0f280f70afe 0x140c11484bf0382))) (q (q (w 0x20da0f2c0350206 0x3dc2b7824503fa 0x18421acc14b0eb2 0x115428983010622) (w 0x13b417f85b9065a 0x1a1426a80bd0936 0x15842dd854b05f6 0xd64032806100c6)) (q (w 0x15fc19781c10036 0x5640f2836d075e 0x8a427b84ef097e 0x18601a81030a06) (w 0x4ca031c12f0299 0x1702097c24503fa 0x4bc07b87ad0666 0x18c02d853d04f2)))) (q (q (q (w 0xea441d81e302ee 0x8841148061074a 0x6c0818503097e 0xd611280350382) (w 0x9ac13b833f033d 0x82a030c1c10036 0xdb402383af065e 0x9ac1da404780c2)) (q (w 0x1860bb82630f5a 0x82a023c6d7008d 0x18436b85710462 0xe941d4883b0f96) (w 0x1e240e0801b008e 0xd601a82210452 0xbec023c2eb0bf1 0xd2030c3b5076e))) (q (q (w 0x1b5c4304035844a 0x40e08885ac80c7 0xeac088c1d10bc9 0x14e201ac0350452) (w 0x712097c5af00be 0x173c29c812f03a6 0x56617585e0825f 0x67e2dc84570b61)) (q (w 0x4f40a0832b0169 0xe043418698827b 0x600080348283 0x160c30486a9028d) (w 0x98c0b68274806b 0x8a43e48608828f 0x166c0a085ae83a3 0x7960b686e08283))))) (q (q (q (q (w 0x82e26083570479 0x37411480350205 0x7440008459065e 0x216201ac32f0002) (w 0x1ec43f1410382ea 0xc941a641d1891e 0x18243f683090c22 0xeec11487930436)) (q (w 0x17fc03042318d52 0xdd407b837d0292 0x1943c1426b86f6 0x1aaa13cc14d0292) (w 0x17f2180c27f064a 0x10ec1e58611064a 0xdaa188c3090f26 0xd3414483cb0e96))) (q (q (w 0xc44195c21b06a6 0x123c2e08309082a 0x8c611481c10462 0xaf2180c3010c21) (w 0xa0630882810652 0xd406e80010461 0x17f416e83748463 0xaf6184874b0a1a)) (q (w 0xeec15e82290d59 0x1704184848f0f92 0x8c601a80010462 0xabe15781d305f1) (w 0x13dc1dc82d50f3d 0x13041ab814b096a 0x50c0a280f702da 0x1b443948538828b)))) (q (q (q (w 0x12d427b83b90106 0xaec3bb80f70296 0x8413e84250012 0xac19d836b0bf6) (w 0x1e7c394402186aa 0x2c416a88330baa 0x9f41cd81428057 0x20e0048293009e)) (q (w 0xa0c2008053037d 0x20c001828b034a 0x140c25f814b01ee 0x1f401083510056) (w 0x98c13a816d0982 0x3d2010c1e10382 0x23c2818059097e 0x1f61aa82ab076a))) (q (q (w 0x12d427b86a50bc9 0x41431240838f5a 0x20c18b80ef10da 0x1a02077c0dd0f5a) (w 0x534105805903be 0x140c01484bf062e 0xdf41cd806104fa 0x364004804f028a)) (q (w 0xf34131821f0176 0x2d420587930fe2 0x2642ea40f58442 0x98c13982c48133) (w 0x70c16c80ea834b 0x6fc1eb8197050a 0xe6c13e82cf07ee 0xd5c2608263028a)))))) (q (q (q (q (q (w 0x13dc2718503098e 0xa7c1eb41c38056 0x13c14184d90517 0x3dc0d2429f80a6) (w 0x12fc26081c30296 0x5141be80610a06 0x5b400841a584c6 0xb2c13e81a503be)) (q (w 0x98c14f81450736 0x10d410c821b02ee 0x102c11080b501ea 0xc14185848f01ba) (w 0x170411482ff01de 0x461188001006a 0x5dc05a83f50041 0x1e4c11082190436))) (q (q (w 0x3bc00884150776 0x37417f830b060a 0xd42e08229091e 0x460e080010462) (w 0xf2c22983250695 0x88419587930876 0x1704114848f01ba 0x860088001006a)) (q (w 0x1ab413f874b0d55 0x8a400880210776 0x4600080350b82 0x8626086010055) (w 0x3be2dd82fb0281 0x20a07ac3bb0f25 0x77c032814d028e 0x37401080ef02ee)))) (q (q (q (w 0x20e192843c8043 0x12fc0e282af01d5 0x13040158503098e 0x46112801081d7) (w 0xed44198853066d 0xa9403b40ef8772 0x176422b85ea80ef 0x15020a0c3b90c0e)) (q (w 0xd7c3cf85f91036 0x17920a2c0dd061a 0x1cbc1a8414788ae 0x70e00087c8834b) (w 0xb2c1cd429f8022 0x98c0278142855f 0xaee0b686b6809f 0xa7c07a42bd82ee))) (q (q (w 0x158a14fc2290436 0xed429b80310576 0x5dc3e58381104a 0x3742de85c90b3a) (w 0x44000877e858b 0x5160a280ee85ab 0xb7628184bf0369 0x175a0a2c231028a)) (q (w 0xd4217cc5e508ae 0xa8601482a10556 0xbd4179874d06a1 0x13404742db85b6) (w 0xa8600482a100d6 0xd4432b82ab06d5 0xa84147831b00e2 0x123c0bb81df05b6))))) (q (q (q (q (w 0x51407a81ff0432 0xb1416a87c90776 0xd406e8001053e 0x8a411080110462) (w 0x14e408285328023 0x1c60a6814900b6 0x1f4a008c2250021 0x13dc2d685c30f96)) (q (w 0x52400484b501b2 0x132412280f7013a 0x8a40e8817704a2 0x5160fe864f0176) (w 0x8a43f183cd0775 0x1f241dd41d18cf6 0x74411481450faa 0x8940fe864f091e))) (q (q (w 0x37400081c10022 0xdf43414011806a 0xb2415b8686828b 0xa7e22e85ee8463) (w 0xa8606e835f0bee 0xaae22a84570bb5 0xade0bb82bb055a 0x17a2162c8450be1)) (q (w 0xee422a833505d6 0x12d427b85e500c2 0x1dc38b42d584f2 0x10440e08133051a) (w 0xd1c349842080ef 0xee405581e105ce 0x113c05d80e102ee 0xbec1d882d885b7)))) (q (q (q (w 0x1b7c1ed828505b6 0xbce1be80dd0816 0x14b40048113009d 0xee405586d10716) (w 0xbcc15080e102ee 0x139427b80b106fa 0x12e425d84b50932 0x130406880d9029a)) (q (w 0x2ec06e81330042 0x88400883bd0452 0x11542a04021843a 0x53402d81138a7e) (w 0x43bf802080b7 0xed41be82da8043 0x12e425a849909ee 0x2ec0bb82bb04f2))) (q (q (w 0x102c37a83db0e72 0xaac2f242a1877a 0x1dfc09982a105b7 0x4411480010042) (w 0x1502010c21d0442 0xee40a085d908ae 0x16c0a0c4b509ee 0x36439c820b00ee)) (q (w 0x16e1de80bb0266 0xb1a03bc2bd05a9 0x17e40bb88130576 0x37403b835f05f6) (w 0xb9422b829e80ef 0x4c047429f8d46 0x13414f82e705c2 0xaec00482b900d6))))))) (q (q (q (q (q (q (w 0x1ce40bb82b703be 0x34406c80770eda 0x874010805b0b82 0x37400083bd0442) (w 0x8a405d8011006a 0x166c43585ae8027 0x16e00086a88043 0x44035c22905b6)) (q (w 0x138c16c802080ef 0xac28184f7097e 0x15ba010c4c106ae 0xa7e2d485f3001e) (w 0xcd2150c4550bd1 0xade1da83b905d6 0xed415b82a1058d 0xb1c018856e856f))) (q (q (w 0x14a215cc5a90be6 0x29c32042bd80ca 0xb5637f821f000e 0x17940bd84550a7d) (w 0x5e40e385e10066 0x127c0a580f705aa 0x140c27e84c7097e 0x82c1dc80bd017e)) (q (w 0x84c39c84c106ae 0x4c11480770266 0x28c16a40338022 0xc205ec6ff043e) (w 0x169c2f8856d0716 0xb1a018c2b908aa 0xc403082b706be 0x20411081770576)))) (q (q (q (w 0x1dc00880dd0452 0x87c05383528063 0x840bc82850dfe 0x4cc018803301d6) (w 0x4400982290002 0x692010c07701ba 0x842088031851a 0x1dc2e083bd0002)) (q (w 0xd400880130452 0x8611482da8027 0x189a009c0130022 0xa9427486dd0142) (w 0xa3438b872f07da 0xa5414340338fb6 0xde42b784e1071e 0x174c07b80f90e8e))) (q (q (w 0x20840a582d9017e 0x13dc25f84e3029a 0xaf41dc82b10a06 0x17c2040c06505d6) (w 0x2042dc40a188aa 0x19ca040c5a90bd6 0x3ae28a86ff003e 0x8f2009c2250025)) (q (w 0x16b407cc06505d6 0x7cc327417b8b86 0x91435382b6834b 0x86c0bb82510576) (w 0x8a405d820b0442 0x7ce008801300ee 0x1bdc152c19507ad 0x8640ce80090522))))) (q (q (q (q (w 0xae6122824703f6 0x12fc15ec14b01ee 0x13041ab83b90a06 0x9442e283bd0002) (w 0xcb403282bc85ab 0xaec15b8503097e 0x17140bb825105aa 0x41de81f30442)) (q (w 0xd400880130452 0xa842f5401380ee 0x17041de803283e7 0xef401840338822) (w 0x4c20880330b82 0x4401a80010452 0x46008802100ee 0x4e19682eb03e5))) (q (q (w 0x42019c1c10829 0xbb43d24011844a 0x8a439c407789ee 0x122a008c0110543) (w 0x1941ff814d028a 0x107c28585b902ee 0xffc41e8624828b 0x172c0bb810504ca)) (q (w 0x1d9417f84570b42 0x107c304821b087e 0x7d405d81450816 0x4247840d0f62) (w 0x109430987be828b 0x182215bc3ff03c2 0x99415b42bd883e 0xfd43d881f502ee)))) (q (q (q (w 0x7d6247840b083e 0x123c2058145057a 0x210a0a2c2250002 0x1b0c15bc13506e6) (w 0x240d086d907fe 0x201c12285150082 0x5140fe82550d16 0x704247840b0f62)) (q (w 0x40c0bb41458002 0x40e1108225083e 0x107c39c8011028a 0xa8c04741458022) (w 0x10c01f83070cde 0xd2c21d81df009a 0x1b140bb826b0462 0x123c3b283090796))) (q (q (w 0x15aa01fc0bb0f92 0x13dc1da83b91056 0x5dc15d8279096a 0x4142d7408f8416) (w 0x5340a480650192 0xfc05d808e8193 0x2ec10d817b0416 0x8a411080010f92)) (q (w 0x1bac1b5403f844a 0xd341a9829d0796 0x140c07b8260811f 0x5c426083b9009e) (w 0xe0c2b0420b86ae 0xaec03e80570b5e 0x122c13981bd0416 0xb7202bc2650c52)))))) (q (q (q (q (q (w 0xdf41ce83b50576 0x17ec13e817700ae 0x61400483d106d6 0x8943e4821f02f2) (w 0x88418280b50612 0x123c114808f0616 0xa2414540578002 0x122424382cf0506)) (q (w 0x10d43cb817704ca 0x23c18280570432 0x8a4112803f0b82 0x51401a80dd0442) (w 0xfe0088001091e 0x1c202bc73d080d 0x1a142e540718282 0xaec15684570ace))) (q (q (w 0x17043b2807102ee 0x8a4112821b0776 0x51401a80bb0442 0x5140194071807e) (w 0xce01f8001091e 0x1f61a687f906a5 0x17ec13e82bf0cd9 0xc147819306d6)) (q (w 0x82e10f86750327 0x101c15d81410369 0x1c243b8414184ce 0xc2410587970282) (w 0xeec2e086eb00fa 0x88411482250066 0x3740e0803f00e2 0x440008145006a)))) (q (q (q (w 0xbac19640338542 0x204c13286ec807f 0x11440f9832d02ee 0xa92038c0bb0606) (w 0x10c07941418682 0x5041a582890012 0x3741de807104d6 0xee2021c0bb02f6)) (q (w 0x7cc25a84f7007e 0x89410e80430192 0x36406882210452 0x4401a800102f6) (w 0xfe05d8033028a 0x8a4112821d0fb5 0x51401f8411077a 0x2cc040403f8066))) (q (q (w 0xcc0a280350452 0x1702021c001077e 0x10c20882290062 0xcc1de8035007e) (w 0xc615081450002 0x114201fc415091d 0x82021c391063e 0x1f2010c0330062)) (q (w 0x16b40c280090a3a 0x52c05d80650cf6 0xed428184bf0292 0x1e5436187b506fa) (w 0x424781c11002 0x7f4122804101ee 0x22018c2550fde 0xd543e5871f0e0a))))) (q (q (q (q (w 0x105440080310f6a 0x424780dd0382 0x1fbc0fe82450082 0xadc004403184aa) (w 0x6ac28a86c304ea 0xeec0d0868b0362 0x91402080310822 0x70424781fd0fde)) (q (w 0x9540a280350002 0x1222018c0110042 0x1fd42e080430cd6 0x6c412186610436) (w 0x8a439987f30806 0x70400081a504aa 0x440108145006a 0x194a008c57f0062))) (q (q (w 0x860b981e707d2 0x7aa018c3bb0fc5 0x3ec2cf4033836e 0x89c2a940358abe) (w 0x2060e983a080e3 0x2ce35086990ac9 0x1702008c01100e1 0xb12064c5d708c6)) (q (w 0x17b206ec2c708aa 0x17b43ee85430102 0x50606986d481e7 0x1cdc0a0865d0011) (w 0x1ea406b8160828b 0x59439b800882f7 0x4f20d0c0110002 0x4240af80370fae)))) (q (q (q (w 0x59439b82270442 0x4461148110836b 0x9d20f3c4f70055 0xe6c0bb82630e1a) (w 0xc141b580b504fa 0x8840888351002a 0x1cdc1128229044e 0x58400c815d021a)) (q (w 0x6d40d0816501a6 0x442086c0010022 0x15a20d0c01101ae 0xfe42d185e70c3e) (w 0xf3c04141b585ce 0x19d4041c35300fa 0x7fc185871f043e 0x40e081110012))) (q (q (w 0x7ae0d08229044e 0x86e114805b0c11 0x14842b487450bcd 0x1dfc180421d89f2) (w 0x8c61dd87ed0612 0x109417885fb06a1 0xac10e830507f2 0x9863d683f50ec6)) (q (w 0x103417181b5026d 0xfd4139822704c2 0x16c11881a1044a 0x43400082290436) (w 0x4de114805b0f46 0x1fda08ec11d1021 0x5dc103860f0082 0x1eb4015821d07f2)))))))) (q (q (q (q (q (q (q (w 0x4442d181c3023a 0x89411482210022 0x9cc1378227021a 0x159a0dac1eb0342) (w 0x179411d8457049a 0x3cc07785030926 0x3bc0a385f681df 0xfc039860f01ee)) (q (w 0x7b43d180c9023a 0x4dc0da8189043e 0x40e081a103d6 0x43411282290022) (w 0x10d41eb4073844e 0x1c1414886c9032a 0x61410f805b0222 0x4403980d30002))) (q (q (w 0x17ec37d821c81df 0xd441a983050b46 0x1eb4094802b0ec2 0x1dfc304823107ea) (w 0xa02079c0050006 0x4de18487ed0ce2 0x4a40b18075007d 0x3cc06483bb026e)) (q (w 0xc00280d301de 0x40e0827300e6 0x89411482270022 0x1cb4004403f821a) (w 0x1b22039c03b00f6 0xec03980050f36 0x44406b815d02c2 0x43400880010382)))) (q (q (q (w 0x624066407b807e 0xc2400a40d3800a 0x58401d81290012 0x34c06480d702ba) (w 0x704086803f00f6 0xfe11280110002 0x23404882a70051 0x1c7c04180cc8053)) (q (w 0x35c0bd81ff0616 0x8a411380010222 0x1ee008803f02d2 0x57c01c885b0051) (w 0x1ec069800900ce 0x70401f81690282 0x89c11080110002 0x10b42e94039844a))) (q (q (w 0x16a42f9856f0bde 0x7140bc80bc807f 0x74c02f8503098e 0x374089832d0162) (w 0x35c00087c903e6 0xe40b2805b0266 0x1ee00882270452 0x11f42d3824d0ad9)) (q (w 0xfc23580a108aa 0x20424984ef0a42 0x44c28184f709f2 0xfe3d683b503e6) (w 0x1d0414684ef03cd 0x1e7c1a6835105fe 0xfc1aa879d04da 0x4cc06b807b0f5a))))) (q (q (q (q (w 0x440b2800100b6 0xb6c11382290072 0x193201fc0390452 0x1cc0b0407b84c6) (w 0x4f2041c0d702ba 0x4240af80370e6a 0x4ca01bc7370012 0x40e087010106)) (q (w 0xfc01c82290022 0x34c3bc8160807f 0xfc16d408381ae 0x2201fc0390452) (w 0x6e4014806701a6 0x7a402d81450cb2 0x89411381c10dc2 0x4401f81690282))) (q (q (w 0x50401b405b8002 0x8a4099403782d2 0x1912048c039011b 0xa141aa832d0026) (w 0x2943968353069a 0x190c02c87ad0106 0x35c0bd815d02c2 0x5a402d80370122)) (q (w 0x8a41128039007e 0x40e08221044e 0x8a43ea40138022 0x7f424781a50f62) (w 0x761d1801c806f 0x20a01cc2010a35 0x9a404a403f8756 0x20e13f82fc80b7)))) (q (q (q (w 0x4009803700d5 0x1cac0b040378382 0x742035c76b02ba 0x9bc2478245029e) (w 0x44009813303fa 0x9d2048c2290002 0x1eac12887ef0356 0x2360098091011a)) (q (w 0x54408f866900fd 0x1d420a407f81ae 0xf40fd82b90012 0x91c24782450d72) (w 0xef401ec60f01ae 0x1540bb40758382 0x1fc187821f0482 0x1d408f811b022e))) (q (q (w 0x59c0b4816501ae 0x8a41398221044a 0x4c008800104de 0x4035808d006e) (w 0x4404680d70026 0xc44288244806f 0x1eac11482510992 0x35c01b81fd0cf6)) (q (w 0x4e0088013011a 0x218a018c0fd0e91 0x1cfa01bc2250442 0x9543f782750f5e) (w 0x1ae11387ca80ab 0x19aa024c0490fe1 0x1224167803d0f22 0x35c02187f3077a)))))) (q (q (q (q (q (w 0x105201ec2550442 0x45c00481850326 0x9140208795023e 0xf40fe867b0fde) (w 0x59c06b8255091e 0x29c049875a807b 0x10e10280070146 0x1c5c0e2805f0659)) (q (w 0x20428183dd098e 0x7cc08981d30c0e 0x1c04021821f02f2 0x5a411080d705b6) (w 0x4c088803d077a 0x1d60e080010022 0x1c0402183d1043d 0xd541a8834d01d6))) (q (q (w 0x5a411080d700ea 0x440098111007a 0x1dc2021c1c10002 0xc24105843304de) (w 0xeec20a86eb00fa 0x440b3816501ae 0x4021848f0382 0x15a203ac0130222)) (q (w 0x87c0bc812f071a 0x13bc137877109ae 0xee428184f7098e 0xc2418283570b46) (w 0x1d404787c905fe 0x59c0b4816501ae 0x123c0e08011007a 0x4c08880010086)))) (q (q (q (w 0x150422b853a80eb 0xedc05882ef0f92 0xe341c184ef09ee 0xd3417f83090f3e) (w 0xd543ce826d0bf2 0x70401e804300ea 0x44406b80130002 0x440b3816902ca)) (q (w 0x10e07e8568807b 0x7d203ac4930475 0x35c01e8103044a 0x400981110022) (w 0x1ea426e403d8452 0x1fcc3b58275036e 0xfa03ec22104aa 0x124039403f844a))) (q (q (w 0x88403e803f0e02 0xfe06b815d02c2 0x99c243803304e9 0xc2410f81290866) (w 0x1ea40048015002e 0x35c0ae81610076 0x23c0694015844a 0x123c02a80150616)) (q (w 0x89c11280d7007e 0x44401e8229006e 0x70400080110026 0x1fbc3d982748023) (w 0x1f6a00ac22104aa 0x123a019c1810826 0x1a343ec4037881e 0xfe33b8176807b))))) (q (q (q (q (w 0x1e1a024c2630c61 0x60420982750f9e 0x442c340558d1a 0xeec0d287d480e7) (w 0x1afc3a0407d83fa 0x1fe26784ef0476 0x23617c87a100e5 0x1c2047c4bf0c55)) (q (w 0x89400a407186be 0x24610c80f4802b 0x10fa049c10b0ea1 0x5da04ac0a3014a) (w 0x10fa050c1d90336 0x154a052c1ff0616 0x33c39240a78182 0x2f63b785fc8163))) (q (q (w 0x1792064c45b0b25 0xdbc2e640cd88b6 0x68c21040d38c92 0x1943a1858681af) (w 0x4141b740dd80b2 0x1a64077c4f101d7 0x3d604182ae81e7 0x234081c0cd0b25)) (q (w 0x43615d86ca8217 0xe6a088c05d0c29 0xeda089c27d04fe 0x1de176805f00ee) (w 0x40a097c4490c05 0x59403d86cd00e6 0x4de1cf83ab006e 0x50617684cb0d61)))) (q (q (q (w 0xaba0a2c2cb0a01 0x15fa0a3c6c10d6a 0x22c03d4137826e 0x73c1cd87ab0106) (w 0x7740c0814501ae 0x162c041c0130b0e 0x102c1cf85b908b6 0x794298408b8472)) (q (w 0x5b401f414f8dae 0xfe2a081e90576 0xfc22d8083029d 0x8e41be808b0282) (w 0x102c0108105073e 0x12340468590807f 0xe6c16582cf0322 0x44c01f83bb0a1a))) (q (q (w 0x20e0f4853c807f 0x161c17f80ef1041 0x514246840f0d56 0xdf42d981410106) (w 0x14341cd81050226 0x4dc01f81470776 0x3ac2bf403f8b9a 0x5b40a0853c8107)) (q (w 0x4142c385d700aa 0x17942bf801308ae 0x16cc08583ab0206 0x173411c837d073e) (w 0x15618582028027 0x22e2eb84650b25 0x11da075c09f09e9 0x3be194850d078a))))))) (q (q (q (q (q (w 0x105409bc0490d99 0x185c1e28438829f 0x17820a8c22908ee 0x149431081678f86) (w 0xeac1c9417b88fa 0x4f408480090313 0x11040bd824b046a 0x16cc1cd82d102a2)) (q (w 0x2c411c837d01de 0x8bc0b283ab091e 0xe7c0b2814f073e 0x4c01f83ab091e) (w 0x426268851e81df 0xf1c21b413d896e 0x304017414f88ee 0x17842a9859305d6))) (q (q (w 0xbe11a85b30afe 0xba0a8c0c11025 0x3bc009803f0452 0x10e411780548027) (w 0xd2a017c229086e 0x4c2e6403f829e 0x8cc03140138bce 0x12c253850480ab)) (q (w 0xad401283fb0316 0x21c20c81c5010a 0x74c03b808100be 0x127c28184ab098e) (w 0x12e17583b309fa 0x14f2031c22f0219 0x4b42a980630096 0x104c045404b88d2)))) (q (q (q (w 0x123c2f0804b0b0e 0x8bc2d980550452 0x12e161837d02ca 0xdc2c380110115) (w 0x15fa01bc2cb0d82 0x17842a9859302a2 0x22c3d0858700ab 0x12c2d980370452)) (q (w 0xe6c1cf835506fa 0x42c2e683690646 0x12431d40378026 0xdac00d816b045a) (w 0xc8c01b8113073e 0x18c29e404b8026 0x17342bf81050d3e 0x12c1aa85b3073e))) (q (q (w 0x179c00980370756 0x18640d984868027 0x5dc10f8431102e 0x32c11581810066) (w 0xce246801b0446 0xbfc281808f069d 0xde0828625076a 0x6c01983e705bd)) (q (w 0x1b6c144803705f6 0xdf42bb819f0c5e 0x9f438d40338756 0x18e03a85028097) (w 0x32c37c8047006d 0xde08280bb0692 0x11e1a280eb0c35 0x35a03ac14f069d))))) (q (q (q (w 0x142c0bb87c10f7e 0x14341dd82250302 0x7741108145073a 0x8e4039804b091a) (w 0x37440240778026 0xa4a042c4bf0302 0x7640e7801f0302 0x201405d8059069e)) (q (w 0xdbc17f857f0166 0x140c27b84bf09de 0x156c24681f900c2 0x1fc2b4401f8756) (w 0x92c241806109ee 0xeac2ad804b003e 0x21429c401f86fa 0x115c34f85030b96))) (q (q (w 0x15ec13b80610846 0x89c00f85af0ba6 0x7e1d5848d06fa 0x7c03fc0010b0d) (w 0x40c085801300ee 0x88402d8176803f 0x40c03f822503ba 0x4c085801f091a)) (w 0xb7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14966775855),(7,562982392370028573),(8,1499183),(9,76171292748756839694975035),(10,1139544308938367136),(13,14966702233),(14,1094495120471548039),(15,5030639287365902246972649398042683),(16,1135039613222314153),(17,693273021171880193123770572810),(19,14967070806),(20,435805674616520401644369838214),(21,106394770402113085169139856),(23,9187577560622266245306),(24,409875950105747485),(25,2821381868101933294903245282483320754587418683),(26,8043618171433854951451),(27,2765619112746653285823803443728704686266998815),(28,1099011912291958931),(30,100617059303581),(31,616567893005273942676473569490),(33,85768014356507),(34,1094495120404078731),(35,76473745663671322084327575),(36,96218878574749),(37,121510666248348),(39,8117346601489736564875),(42,72542264503372890942070831),(43,1139544862250991793),(45,5030639293410642034517987143827515),(48,12987624852554333225052),(49,1589803657770450970),(53,136353804640345),(55,8781442908838572466311),(56,12281913433),(57,1499310),(58,616567893005273939377871536278),(61,132502762291357),(62,76171477315283363783172270),(64,508963938403475473),(65,12765858518331776712763),(69,1884342),(70,16644817079),(72,9298276039463301210279),(73,8191201148272062488733),(74,133605830647955),(76,86447494243346119557873678),(80,8781460923237216141451),(82,1094498968694874259),(83,83566574952471),(88,8966117537701803843731),(89,10552519480646496935958),(91,138555109589116),(94,73450766923757856256327884),(99,139104597442741),(100,1491065),(102,2031671),(105,1878120897555611674),(115,1035950524270952538),(117,12483715223),(121,3394610782212584628246),(122,9298154428528057761936),(124,4169360520859430936598),(129,2031798),(132,126039482375444899532595231),(133,2031838),(135,842259452384067718),(136,10551893424771076136977),(137,138553297944777),(138,16912195675),(142,8966104026349407748235),(146,136353804320784),(147,986406526565703831),(149,981886983952621703),(151,9187573055923462799541),(153,16644980950),(155,136900943020189),(158,86749393237969451354644511),(160,414374598507970577),(162,1085498366912733360),(163,623997044398305783556748296408),(167,75264635376620353927921863),(168,34155548960837447029350425),(169,79170139185167),(172,16106790991),(173,716157013214765195),(179,193530153369679),(196,1040450275608092807),(198,1121523315976691881),(202,16108036313),(211,1004415972641783886),(212,1135043460169924701),(236,12081045679),(241,136354073329754),(248,36272091640008663909163026),(262,12684984488),(286,396360749754269710),(292,102816283992218),(299,139100906021032),(312,238046348001294),(315,1117015313335664729),(317,34457559077345613054541842),(335,76171477058537498595442719),(341,16242229369),(345,1135029712113606742),(349,11611119761),(356,999919527894032538),(367,1044962120432017583),(379,23624130640),(380,2031846),(396,10551929455767118389273),(427,131955220938833),(454,1558295504352665629),(463,138553297944732),(480,10588994098295986184221),(497,103365838373009),(504,1121530462063894697),(505,9187577558973267247304),(516,9298244511517264969932),(526,72846562326917117336223944),(527,16980582641),(529,981870484633411611),(532,4612203982417885093917),(545,71938023085115898131243178),(578,1139547611231781084),(586,216055242899462),(590,3449143),(592,28790456400),(598,1139547611231649980),(599,3547417),(600,3547421),(601,36272091640008665385730100),(602,3383583),(606,3514655),(607,3547423),(608,927828394320977935),(609,1589797059895279630),(616,3416379),(621,1751932692720738310),(625,3383631),(631,3383643),(639,1099011914909311159),(643,846779546229653676),(644,136351657074840),(645,16980091048),(646,133605831188693),(649,1099011913835569335),(651,3449209),(652,539798683541831705747122258066),(654,116011027513491),(656,3416445),(657,9298244511517265076432),(685,711654509138894875),(712,16644882614),(735,15436791929),(762,14832836817),(767,2892063),(769,1121530463808970968),(770,4868362679073686027381537489682572),(772,16644882646),(773,1288079525166702606),(776,138555110105300),(778,1288059732078305294),(779,102266796662930),(784,3514721),(785,102814874558598),(786,414381199403401242),(788,139102986281120),(790,138555109851260),(793,139099966382240),(794,1040432131183337622),(795,103366643826827),(796,213310893555784),(798,136353804664890),(799,136353804435486),(805,1139547611231748312),(808,72846562326914918312706221),(810,8191340772507981660298),(813,842270998531358858),(816,139100771664026),(817,1071960626908471438),(818,139104597278901),(819,9150688575525389566132),(828,8117346603139205333132),(829,1094477526070509718),(830,102815948423322),(831,136905573990569),(833,19260997720),(834,409875946682949654),(839,27506161805062804009533446),(840,133605831123122),(842,4169378540207890579470),(843,9187564047074940551344),(844,1288079525166702614),(847,396360199998488593),(852,16175128798),(854,9298276039463033012434),(855,1121528814205984976),(856,1288072926217846801),(858,9187573055923462799573),(861,132503232192680),(862,1032515441575152628765896966170),(864,9298280541963484373200),(867,1040449724778430602),(869,16711581868),(870,2039980),(871,995398333932773533),(873,8781442908837834277003),(877,139103053611165),(879,1085494518957662409),(882,9187550532427432255689),(888,98967926177937),(889,563013731270459452),(892,414375148263784470),(894,71939646596776408078729384),(897,136903762043084),(899,842273746773524627),(901,1288059732078313497),(903,1094478076094898330),(904,626472924476854018960980017339),(906,76473745663681218024734920),(908,846779544618852499),(912,1121529913046393045),(925,6715367030839668039826),(935,8892402596458196713614),(937,1094478076094660755),(938,1121529913046163637),(939,103366643761299),(942,8966135548799832473746),(943,130304208887976),(947,8892402627794479456427),(948,71939609680754869359984774),(949,968376734960574611),(952,9335151499467107565724),(953,10805829648),(957,1071983720074961031),(962,193522435817501),(965,842272098110234792),(966,846779545893986443),(967,8781496958631842013354),(972,131955220422673),(979,7932924208295196156042),(981,1499308),(982,138553096110173),(985,98967926169768),(986,1139547611231781052),(987,136901748449451),(988,1071955679106089102),(989,549710667370013839713662861458),(990,1004399485672153223),(992,1067475718978773158),(993,193521630543951),(995,1121528814205984944),(996,15503966415),(997,136353804386393),(999,1071953480082833547),(1001,193521630511183),(1007,16980091063),(1012,1139541010403442861),(1013,1040455772025438313),(1015,1094478076094898346),(1016,12282396844),(1022,15973703895),(1023,15973671119),(1026,10552519480646496935950),(1027,139100771729578),(1028,139104597409979),(1030,6862891406993494630427),(1032,1094495120403939478),(1033,4169378535257940418582),(1035,8744797145060078903469),(1043,1288072927291629590),(1057,981871590655615111),(1063,1491031),(1066,16913219677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2014703,get4 s2014703 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2014703 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xdc1a7828905f1 0x20c17f86db0afe 0xcc03084f709de 0x40c11383ab06fa) (w 0x4c085805b003e 0xde0b683e28067 0x125426f8457050d 0xb6408080ff017e)) (q (w 0x14e402e86b1029a 0x13dc01b84bf09c6 0xecc14a85870a06 0x153c36d801105d6) (w 0x174c2e7857b04ee 0x89c02d80330b5e 0xeac081801f04ce 0x4c1be832f0216))) (q (q (w 0xd2c023834e8023 0xfac1e38283063a 0x142c3da83bb059e 0x111423b867f005e) (w 0x4600982390022 0x12c1b582270205 0xbe200fc0110646 0x234000858705be)) (q (w 0x1b6c154829d0206 0x60098011003e 0x107c06382650d95 0x111400883230ee2) (w 0x4c36d80130002 0x6008800106ca 0xdaa008c61109fd 0x4e08983230d82)))) (q (q (q (w 0x91c00fc1f70f15 0x168c09a813b0d9e 0x102c07a852307d2 0x91c00f8244805f) (w 0xce0c1806e803f 0x11e0c280d90cf5 0x1fbc3878041021d 0xe6c16580128083)) (q (w 0x4e0a3832306d2 0x5dc15d802f0091 0x10ec1dd82090042 0xe6c18e83290a1a) (w 0x40ee840f028a 0x16e00085a2805f 0x18628381f702ed 0x1ec09a870f0a11))) (q (q (w 0x84354801b00c2 0x24a030c2530816 0x1642037c25302ca 0xbc02d806100fa) (w 0x4c045402f873e 0x4e0178229005e 0x104c148818307b5 0x1860ac82d8805f)) (q (w 0x209a03bc0470081 0x16042aa807b8182 0x104081407d8b2a 0xe7c00085a304a6) (w 0x168c02381028083 0x4da020c0410002 0x94c119801f026a 0xdf402a85b2808f))))) (q (q (q (q (w 0x1ba02ac587046a 0x1dc02ac0550756 0x1042d18253008e 0x106009839f0002) (w 0x42d180110b21 0x4602083bb0a1a 0x7c023c13504e9 0x7e129823303b2)) (q (w 0x1d5400f822900a9 0x4c1cf80010b46 0x600880410776 0x4618e83290a25) (w 0x4e12a8519100d 0xeda00fc30b0866 0x36a020c4e309ee 0xfc03a83ab1086))) (q (q (w 0x12c3b883f3063a 0x8d43af86610eae 0xb3c381867f045e 0x16c20f82551012) (w 0xfe0008103088a 0x1d7c02b80470cc1 0xfc423b83ef045e 0x97438886db0e06)) (q (w 0x111401f8399072e 0xfe000805b0206 0xdac1a74047811a 0x1c1c11383bb079e) (w 0x4c00f80d1014a 0x440fe87710096 0x1b3c00a401184aa 0x402383ab0022)))) (q (q (q (w 0x8a401f805b03fa 0x1e9c10f4001807e 0x4e14f85828023 0x560a486991019) (w 0x7e189833104f5 0xeda01fc06505b1 0x1d3a023c2e906fe 0x102c34b404b881e)) (q (w 0x15e35781b700ab 0x139a02dc0070da5 0x1d9c025407784e2 0x3dc1b7404b83ae) (w 0x1de03b82d680ff 0x5605980150b3d 0x1ee2041c3850d79 0x3ec3854085891a))) (q (q (w 0x23e42785c0810f 0x66412881d50f1d 0x2ce17783b68127 0x110a05fc3c1010d) (w 0x12340ea819904a2 0x48428e8654818f 0x27438c40cb800e 0x34619380b4813b)) (q (w 0xe001804d0051 0x89411080c702ed 0x1ffc000402980e6 0x18fa026c48d0ffa) (w 0x18cc05d8155029a 0xf5421881770c6a 0x214237805907ba 0x13ec0c084bf0a2e)))))) (q (q (q (q (q (w 0x12341da85bf0a06 0x89c02687cb0882 0x122c1be82210cce 0x31e3ef8225090e) (w 0x1a4424080b5009d 0x1c02d82ab0872 0x55c0b883bb02ea 0x12340ea81b1039a)) (q (w 0xea4304405b8c66 0x7340ab805b00f2 0x18cc24681d50362 0x16fc05282aa80b7) (w 0x16c03480090776 0x89c10c817f039a 0x7543e088170362 0x179424680c70f56))) (q (q (w 0x174c061869880b7 0x1a61d683a50b06 0x9dc18c85ff0f09 0x160c1d185c70aae) (w 0x29611385d3074e 0xbb402e80c30479 0x5ac2a0855704ee 0x2942b7803d02da)) (q (w 0xe8c2c185b90b8e 0x1762e983a7074a 0x171c3e5868300d1 0x4140a085b90752) (w 0x5942a085570b06 0xe0401e816d02d6 0x17cc01485a900ba 0x10ac0f8403d80b6)))) (q (q (q (w 0xc43798097062a 0x11a018c24d0702 0x17bc00f86bd09f2 0x9341c080970852) (w 0x155a00fc1ed01fa 0x12c4098822701be 0x3f41c680f309e6 0xea400f85b8808f)) (q (w 0x89c2ab87cb06ba 0xe042c18013008e 0x16a42b785f3049a 0xeac03540138052) (w 0xc403140138026 0x93410980130f0a 0x16a42b780fd0be6 0x17cc02e803d0052))) (q (q (w 0x4e02d80290b52 0x24200fc0290b45 0xc60ba80850302 0x6b40e581810c11) (w 0xeac0ea848d04ea 0x55c0188132807b 0xf602d83ab007a 0x2140c080310555)) (q (w 0x11e0ba805b0026 0x12d427b80710769 0x4c02380590c16 0x18b202ec03d0afe) (w 0x12d427b802b0752 0x1eb404c82bb02d6 0x16c014805d0702 0x11c02c836d007a))))) (q (q (q (q (w 0x182c35e84b680bb 0x8642f1857d0bbe 0x72c22a84570302 0x1eb42ad824b035a) (w 0x16402e804904ea 0x75400f803d008e 0x16c246836d0f56 0x16fa00fc5870026)) (q (w 0xd3a01ec45701ce 0xa4405a8321064e 0x7fc07b80090286 0x44402814b01d6) (w 0x9c0f1857b009a 0x6bc0d687cf02ea 0x55c24681810396 0x44013859e8023))) (q (q (w 0x1641da8503097e 0x72c13b81ad04ea 0xf40c082270062 0x123422a84590bc6) (w 0xa402d801303aa 0xe941d481e28023 0xd3c0688142804f 0xc600281e30256)) (q (w 0x2ac01284af01c9 0xee40a186390a06 0x1a7c17680f709b6 0x15340928389070e) (w 0xe8c31f863d0c5a 0x6410f84350062 0x1e400587bd0ef6 0xacc15d8027034e)))) (q (q (q (w 0x55c22a84590bc6 0x6bc113827504ee 0x2143e781cb035a 0x7540ba848d0302) (w 0x7c008803d06fa 0xa4114805b0026 0x1cc11087f10382 0x463db81cc8017)) (q (w 0x2c2005c00b0119 0x102c01040138756 0x7e20980328033 0x1222001c1730005) (w 0x464363402184ae 0xe8c08e881106a6 0x3541a940258612 0xa6217834a804f))) (q (q (w 0x9d2018c4d10475 0x2a019c1d50cc6 0x3ac21d400b8452 0x11e223814e807b) (w 0x9340f784b308f9 0xba41af835b001e 0x16bc2a785650b1e 0x9342b4400f8532)) (q (w 0xedc1da800f0212 0x12d429084f70bce 0x109c402800b096e 0x16e2d1800f8f5a) (w 0x164a02ec3ab0afd 0x42031c685014e 0x5429c858703b6 0x304088805900ca))))))) (q (q (q (q (q (q (w 0x18c2a7858f0c2a 0x2c1da8503097e 0x15a402e83a3091a 0x163a008c3a90b66) (w 0x172031c54f0182 0x16e1d183a900b6 0x122034c00b0205 0x1c84034404982d6)) (q (w 0x1c60fe810280d7 0x5dc24680930ed1 0x1bf2039c1fd031a 0xd0c21b84710126) (w 0x1c40c6817700e6 0x24a038c1fd091a 0x127410b4073891a 0x3040f688270972))) (q (q (w 0x2460f68216811b 0x3dc02882590285 0x21c0a484c10ac2 0x24426684bd0c2a) (w 0xea4060808d0b5e 0x5e402683ab0746 0x7f42c9848d07b6 0x80403580b50aa6)) (q (w 0xa441ed817d02ee 0xbc00d8587091a 0x122a017c05d00e2 0x10e2028c25b0fd2) (w 0x10fc1a183d308e2 0x1442298071891a 0xf4c1ed818f02ee 0xbc21f84390686)))) (q (q (q (w 0xbe035804d091a 0x15dc2d781050b35 0x23608285a2810f 0x80a038c07100d1) (w 0xbc038830b0016 0x10dc22281028123 0x16a04bc0910016 0x198c131809980b2)) (q (w 0x2240df40a5891a 0x134a044c0790392 0x168c211823f0942 0x50c17387ad00ba) (w 0x7340cb81af05a6 0x1341d5848d0112 0x2261d183a90582 0x6f40e681430131))) (q (q (w 0x29413a80890ebe 0x61c026848d03aa 0x11c41ea4089846a 0x1b940bb82830112) (w 0x26c04b86ad031a 0x1d740028007012a 0x7b404884370016 0x1ac246802f00e2)) (q (w 0x201401a814a805f 0x12e246804a806b 0xbe005802f0115 0x16002800700f1) (w 0x24c0fe801b046d 0x5da003c177091a 0x21541db406b80e6 0x5640a584b509ee))))) (q (q (q (q (w 0xe8c2d9805d00ca 0x78432840718752 0x1c430183e506c2 0x1c03585870776) (w 0x5dc246824701ee 0x13401784310042 0x1ae3e38236800f 0x1f403181150f85)) (q (w 0x18e25e8621104e 0x1d405d88551025 0xf642f083a3032a 0x18c26281c702f2) (w 0xe8c1d5848d00ca 0xeac2bf83a90b66 0x161c148806b046e 0x67400483bb0036))) (q (q (w 0x65c0cc81b10f66 0x80421a8177000e 0xbc218802103fa 0x1e0bb8251009a) (w 0x8623983390875 0xc141f582bb0c09 0xe421d84770246 0xeec124804d0756)) (q (w 0x18dc160848d0126 0x6bc0d883a30752 0xe601082510486 0xd3c1ec809d0e75) (w 0x16ca031c3ab091a 0xedc27b84e3007e 0xb4c3d6805d05ce 0xa2414882830c46)))) (q (q (q (w 0x111c2388063050a 0x1f1c0108039085e 0xb040d881af0f66 0x161c00d86370486) (w 0xea4246809304a2 0x1c02883a30492 0xbc1dd804d02ee 0x16ca003c00b0206)) (q (w 0x5425a84f702ce 0x12c185834f0176 0x7c1e483cf0012 0x840b880850142) (w 0x16c13a8059046e 0xea424680a500ba 0x754003800b0756 0x1eb401783bb02ee))) (q (q (w 0x8d4034401f8746 0x50200fc01f0043 0x215401cc53d011a 0xb9c02b8798807f) (w 0x14d41c080c10df2 0x162c2dd80870a96 0x8dc2bf85cd007e 0x7c13180370092)) (q (w 0x1c1d183a90776 0xbc0bb800b0756 0xe415d800e803f 0x15fc2d9885500ca) (w 0x3e2c385cd0b46 0xea400f801b8036 0x1c0bb83ab0746 0x108c1258030803f)))))) (q (q (q (q (q (w 0x168c0b783e3096e 0x164002803500b6 0xc61d183ab0752 0xd540788011046d) (w 0xcc04283cf069e 0x5dc24683bb0062 0x27c017843503da 0x7c00580070406)) (q (w 0xea400d83a30f5a 0x1c0bb83ab0746 0x734007401180ba 0x140b58273035e) (w 0x98c15d813f0286 0x80c051809b0022 0xe8c1d4848d003e 0x1c0bb804d0756))) (q (q (w 0x3a41a740058016 0xa0c11b80f10512 0x100c217844b0776 0x18a42458489095a) (w 0x134005800504ca 0x1212002c02f02ee 0x40a003c4ad0376 0x1600580050466)) (q (w 0x199405b400f845e 0x83c002804d001e 0x12fc088400f800a 0x4601585410a06) (w 0x16e200dc20f0009 0x17aa008c5570022 0x76c0f4858702a2 0xbfc05f401f8b06)))) (q (q (q (w 0x5b4104856f0876 0x4f42d4402b84ea 0x92c127825f002a 0x304008801f0056) (w 0x165c2dc81a90aae 0x32423c85830ba6 0xeac007801b045e 0x8b400283a90746)) (q (w 0x1072002c00b000a 0x164a007c3230bea 0x111433f40118016 0x1f1c1668054802b) (w 0x12b400a820c8037 0x7e00c86ba802b 0x123a00ac0070029 0x8bc35d402b800a))) (q (q (w 0x102c00787150032 0x3e1f2836106ca 0xa0c14d80290dbd 0x6620580050812) (w 0xf94325812f003d 0x180c3258018803f 0xf9400d87030d6a 0x64007801e8033)) (q (w 0x119c2e084610bc6 0x84c045845b0bca 0x66109808a801f 0xc14223803d0699) (w 0x143e4401b800a 0x185c239843a803f 0x16ca014c0cf067a 0xa4066402f82a6))))) (q (q (q (q (w 0x170423085e30472 0x10e2014c21308ce 0x57408380318406 0x10f2019c00502ca) (w 0xec094830b0146 0xd6002815d02c2 0x58c02c82d90b65 0x10f414282030146)) (q (w 0x119c2e0800506a6 0x8e423085e30426 0xc61858030806f 0xee427b84e3006d) (w 0xa41aa801f0062 0x119c2e082390032 0xd5c23085e30426 0x8e4019803502d2))) (q (q (w 0xa4007801f004a 0x170423085e30032 0x334239821308ce 0x19e2018c0cd045e) (w 0x1732019c16500a6 0xed427c80d30086 0x1b3400380330f5a 0xd4c17f830b016a)) (q (w 0x4117848f0796 0xa401880250e06 0x11842f18005003e 0xd841b483550032) (w 0x1e23385c1019a 0xc2401281270591 0x5a40014019800a 0x11c1a5400380ce)))) (q (q (q (w 0x7e00287030506 0x3140b183ab0b81 0x130c05940258176 0x10416b402983a6) (w 0xdec1bb82b106fa 0x13dc17b83748063 0x52c03b84b50562 0x54a018c03101ee)) (q (w 0x40a019c5b303be 0xba01ac00b045e 0xbe01980350de2 0x178a019c3090bc5) (w 0x10d42f14035886e 0xe618585e2806f 0x178a01dc2010bc5 0x742f1403d8ea6))) (q (q (w 0xfe02285e2803b 0x178a000c0010bc5 0x4c2f14041817a 0x10e04185e28027) (w 0x178a002c0050bc5 0x542f1401f803e 0x6e00d85e2802b 0x178a00cc0190bc5)) (q (w 0x84405c402b8056 0x2a407683270272 0xec01e8039069a 0xe61d580cf0ed6) (w 0xee005800f0b25 0x58a002c005075d 0x5442a403d80da 0x118401c404586fa)))))))) (q (q (q (q (q (w 0x11840084039822e 0xeac1d183a9000a 0x461b0801a800b 0xc200dc005091d) (w 0x2c427403180ca 0x104c01540478b82 0x164c230808b011e 0x6c047402b8016)) (q (w 0x104404540498016 0x102024c00b0092 0xb24381801f04fe 0x12fc03d857f023e) (w 0xcc2f087d30a06 0x164c230808b0d52 0x161c01085530016 0x1402485b30056))) (q (q (w 0xfc33e401f808e 0x1eec0048177023e 0xcc00e822f0466 0x14005859308c2) (w 0x84065801f06aa 0x11c002802b0092 0x1c00c8040803b 0xc42bf401988c2)) (q (w 0x178400882eb0032 0x1184045800f0066 0x11c002801d0b46 0x1242d9800b0b26) (w 0x112007c02b0b0e 0x161c0a880f906aa 0x3c02485b30056 0x154c00585930182)))) (q (q (q (w 0x3434740198042 0x38c05780ad052e 0x154c030869501c2 0x138c28184af0042) (w 0x15a41c183b709ee 0x118400c857f00de 0xbac2e6800b0b26 0x11c002803b0bc2)) (q (w 0x3602485b3001e 0x16402f877302bd 0x16cc0158587001a 0x178400c857f0092) (w 0x118402380050076 0x9a006c00b0b26 0x46c1b7800905fe 0x22c1e5800d01ee))) (q (q (w 0x13dc27780390036 0x1bc2b48383076e 0x164c23080190afe 0x178417585cd0016) (w 0x3c02380050076 0x202006c0490b66 0x58c29e80170fd6 0xbfc31280f7007a)) (q (w 0x1406a829106a6 0x56c011853c802f 0x642bf80210aa6 0x12bc005859308c2) (w 0x17341c183b70a06 0x16cc01d85e105d6 0x1c0c16183550092 0x6e016800f008e))))) (q (q (q (q (w 0x6c19e84730069 0x3400b80090236 0xe4045802b0b0e 0x15fc03785690706) (w 0x2c2c984610032 0x1401d85e10b9a 0x361aa800f008e 0x9429e80590051)) (q (w 0x2c2c9811b02b6 0xac2c380210aa6 0x3dc32d401b8176 0xd4c17f80370c4a) (w 0x6c0048291002e 0xd5400680bb042a 0xe4045802b0b0e 0x15fc03785690706))) (q (q (w 0x118401d85e10032 0x11c002800b0b26 0x1e32006c00f0b9a 0x8bc0bb800904a2) (w 0xe400682330312 0x178400c857f0116 0x164c23080470076 0x934021400d8016)) (q (w 0x2d4027856901fa 0x2c10185a30022 0x17c001853c8023 0x42001c5b3005e) (w 0xa141a582ff00fe 0x138c277800300c2 0x242f384f709f2 0x8bc00a83b702ee)))) (q (w 0x11411981890026 0x15fc00685a3000e 0xec2f082eb0032 0x164c230808b0002) (w 0xac2c380210016 0x142e680490b66 0x2c081800f008e 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h16 h53 h59 h92 h95 h96 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2014703 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1280,Z2795,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z353,(R u98 Z1739 98),Z3220,Z353⟩,⟨Z632,(R Z2088 u33 33),Z3763,Z632⟩,⟨Z961,(R u48 Z2332 48),Z3977,Z961⟩⟩,⟨⟨Z139,(R u96 (R u92 Z1421 92) 96),(R Z2909 u128 128),Z139⟩,⟨(R u65 Z447 65),(R u98 Z1829 98),Z3337,(R u65 Z447 65)⟩,⟨Z663,(R u98 Z2152 98),Z3874,Z663⟩,⟨(R (R Z1072 u81 81) u117 117),(R Z2379 u112 112),Z4059,(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨(R u65 Z237 65),Z1490,Z2965,(R u65 Z237 65)⟩,⟨Z518,(R (R Z1904 u97 97) u117 117),Z3500,Z518⟩,⟨Z721,Z2205,Z3916,Z721⟩,⟨Z1129,(R u59 Z2603 59),(R (R Z4119 u53 53) u117 117),Z1129⟩⟩,⟨⟨Z314,(R u96 Z1539 96),(R u63 (R u59 Z3031 59) 63),Z314⟩,⟨(R (R Z588 u16 16) u28 28),Z2006,Z3651,(R (R Z588 u16 16) u28 28)⟩,⟨(R Z775 u95 95),Z2252,Z3949,(R Z775 u95 95)⟩,⟨(R u96 Z1223 96),Z2665,(R (R Z4158 u53 53) u117 117),(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u92 (R u82 Z1316 82) 92),(R (R Z2804 u114 114) u117 117),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z381,Z1780,(R (R Z3226 u125 125) u128 128),Z381⟩,⟨Z646,Z2102,Z3829,Z646⟩,⟨(R Z966 u81 81),(R u48 Z2343 48),Z4034,(R Z966 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),(R u96 (R u92 Z1427 92) 96),(R u59 Z2915 59),(R Z191 u66 66)⟩,⟨Z455,(R u98 Z1839 98),Z3375,Z455⟩,⟨Z669,(R u98 Z2160 98),Z3881,Z669⟩,⟨(R u18 Z1095 18),(R u127 Z2425 127),Z4063,(R u18 Z1095 18)⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1499 u95 95) u125 125),Z2995,(R Z270 u2 2)⟩,⟨Z547,(R u98 Z1936 98),Z3561,Z547⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2214,Z3924,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1167,Z2624,Z4123,Z1167⟩⟩,⟨⟨Z329,Z1546,Z3071,Z329⟩,⟨(R u92 Z597 92),(R u48 Z2013 48),Z3697,(R u92 Z597 92)⟩,⟨(R u96 Z811 96),Z2259,(R (R Z3956 u53 53) u117 117),(R u96 Z811 96)⟩,⟨(R u96 Z1228 96),Z2680,Z4162,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1331 82),(R u127 Z2849 127),(R u65 Z115 65)⟩,⟨Z403,Z1792,Z3317,Z403⟩,⟨Z652,Z2117,Z3848,Z652⟩,⟨(R u82 Z1009 82),Z2363,Z4044,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z200 1),(R u96 (R u92 Z1437 92) 96),Z2947,(R u1 Z200 1)⟩,⟨Z486,Z1852,Z3456,Z486⟩,⟨(R Z694 u16 16),(R u59 Z2173 59),Z3901,(R Z694 u16 16)⟩,⟨(R u82 Z1109 82),(R u48 Z2446 48),Z4108,(R u82 Z1109 82)⟩⟩,⟨⟨Z287,(R u96 Z1528 96),(R Z3015 u114 114),Z287⟩,⟨Z554,(R u98 Z1949 98),Z3591,Z554⟩,⟨Z752,(R Z2221 u123 123),Z3934,Z752⟩,⟨Z1182,Z2639,Z4130,Z1182⟩⟩,⟨⟨Z333,(R u96 Z1646 96),(R u92 Z3112 92),Z333⟩,⟨(R u92 Z610 92),Z2040,Z3735,(R u92 Z610 92)⟩,⟨(R Z825 u112 112),Z2306,Z3960,(R Z825 u112 112)⟩,⟨(R Z1259 u17 17),Z2693,Z4166,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u92 Z1369 92),(R (R Z2883 u55 55) u64 64),(R u65 Z127 65)⟩,⟨(R u65 Z437 65),(R u34 Z1810 34),Z3323,(R u65 Z437 65)⟩,⟨Z657,(R u34 Z2137 34),Z3861,Z657⟩,⟨Z1051,Z2375,Z4049,Z1051⟩⟩,⟨⟨(R u65 Z225 65),Z1447,(R (R Z2960 u123 123) u125 125),(R u65 Z225 65)⟩,⟨(R Z511 u66 66),Z1893,Z3463,(R Z511 u66 66)⟩,⟨Z709,Z2197,Z3908,Z709⟩,⟨(R u82 Z1119 82),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z4112,(R u82 Z1119 82)⟩⟩,⟨⟨Z300,Z1534,(R u63 (R u59 Z3024 59) 63),Z300⟩,⟨Z558,(R (R Z1983 u47 47) u55 55),Z3620,Z558⟩,⟨Z763,(R u48 Z2230 48),Z3939,Z763⟩,⟨(R u96 Z1213 96),(R Z2645 u123 123),Z4154,(R u96 Z1213 96)⟩⟩,⟨⟨Z348,(R u34 Z1723 34),Z3177,Z348⟩,⟨Z621,(R Z2059 u112 112),Z3759,Z621⟩,⟨Z917,(R Z2326 u125 125),Z3970,Z917⟩,⟨Z1271,Z2753,Z1271,Z1271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1282 u81 81),Z2799,(R u65 Z24 65)⟩,⟨(R Z375 u16 16),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3222,(R Z375 u16 16)⟩,⟨Z633,Z2091,Z3764,Z633⟩,⟨Z962,(R u48 Z2333 48),Z3979,Z962⟩⟩,⟨⟨Z146,(R u92 Z1423 92),(R Z2910 u128 128),Z146⟩,⟨(R u65 Z449 65),(R u98 Z1836 98),Z3339,(R u65 Z449 65)⟩,⟨Z666,(R u98 Z2154 98),Z3875,Z666⟩,⟨(R (R Z1074 u81 81) u117 117),(R u127 Z2420 127),(R (R Z4060 u53 53) u117 117),(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1495 u95 95) u125 125),(R Z2989 u50 50),(R u65 Z238 65)⟩,⟨Z519,Z1905,Z3536,Z519⟩,⟨Z722,Z2207,Z3917,Z722⟩,⟨(R (R Z1153 u31 31) u55 55),(R u59 Z2614 59),Z4120,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z317,(R u96 Z1540 96),(R u63 (R u59 Z3035 59) 63),Z317⟩,⟨(R (R Z590 u16 16) u28 28),Z2007,Z3680,(R (R Z590 u16 16) u28 28)⟩,⟨(R Z776 u95 95),Z2253,Z3950,(R Z776 u95 95)⟩,⟨Z1224,(R Z2671 u50 50),(R (R Z4159 u53 53) u117 117),Z1224⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1323 82),(R u127 Z2837 127),Z88⟩,⟨Z388,Z1781,(R (R Z3227 u125 125) u128 128),Z388⟩,⟨Z647,Z2106,Z3830,Z647⟩,⟨(R u18 Z974 18),(R u48 Z2345 48),Z4038,(R u18 Z974 18)⟩⟩,⟨⟨(R Z193 u66 66),(R u92 Z1428 92),Z2922,(R Z193 u66 66)⟩,⟨Z459,(R u98 Z1840 98),Z3399,Z459⟩,⟨Z670,(R u98 Z2161 98),Z3895,Z670⟩,⟨(R u82 Z1103 82),(R u127 Z2427 127),Z4064,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z272 u2 2),Z1500,Z2997,(R Z272 u2 2)⟩,⟨Z548,(R u98 Z1942 98),Z3575,Z548⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z2217 u123 123),Z3928,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R Z1177 u95 95),Z2632,Z4127,(R Z1177 u95 95)⟩⟩,⟨⟨Z330,Z1551,(R u59 Z3073 59),Z330⟩,⟨(R u92 Z603 92),(R u48 Z2019 48),Z3703,(R u92 Z603 92)⟩,⟨(R u96 Z815 96),(R Z2275 u112 112),Z3957,(R u96 Z815 96)⟩,⟨Z1231,Z2681,Z4163,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1341,(R u127 Z2850 127),(R u65 Z118 65)⟩,⟨Z405,(R Z1795 u97 97),Z3318,Z405⟩,⟨Z653,(R u34 Z2119 34),Z3849,Z653⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2364,(R (R Z4045 u53 53) u117 117),(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u1 Z211 1),(R u96 (R u92 Z1438 92) 96),Z2948,(R u1 Z211 1)⟩,⟨Z498,Z1854,Z3458,Z498⟩,⟨(R Z695 u16 16),(R u59 Z2180 59),Z3902,(R Z695 u16 16)⟩,⟨(R u82 Z1113 82),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (R Z4109 u53 53) u117 117),(R u82 Z1113 82)⟩⟩,⟨⟨Z293,(R u96 Z1529 96),(R Z3017 u114 114),Z293⟩,⟨Z555,Z1955,Z3595,Z555⟩,⟨Z754,(R Z2222 u123 123),(R (R Z3935 u53 53) u117 117),Z754⟩,⟨Z1192,(R Z2641 u123 123),Z4131,Z1192⟩⟩,⟨⟨Z341,(R u96 (R u92 Z1649 92) 96),(R u92 Z3113 92),Z341⟩,⟨(R u92 Z611 92),Z2041,Z3741,(R u92 Z611 92)⟩,⟨(R u82 Z906 82),Z2309,Z3964,(R u82 Z906 82)⟩,⟨Z1262,(R Z2696 u114 114),Z4167,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u92 Z1370 92),(R (R Z2884 u55 55) u64 64),(R u65 Z128 65)⟩,⟨(R u65 Z440 65),(R u98 Z1826 98),Z3327,(R u65 Z440 65)⟩,⟨Z658,(R u98 Z2145 98),Z3866,Z658⟩,⟨Z1052,(R Z2376 u112 112),Z4053,Z1052⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1470 u31 31) u61 61),(R (R Z2961 u123 123) u125 125),(R u65 Z231 65)⟩,⟨Z512,(R (R Z1899 u97 97) u117 117),Z3464,Z512⟩,⟨Z713,Z2198,Z3912,Z713⟩,⟨(R u82 Z1120 82),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z4113,(R u82 Z1120 82)⟩⟩,⟨⟨Z308,Z1535,(R u63 (R u59 Z3025 59) 63),Z308⟩,⟨Z559,Z1990,Z3632,Z559⟩,⟨(R Z771 u95 95),(R u48 Z2236 48),Z3940,(R Z771 u95 95)⟩,⟨(R u96 Z1216 96),(R Z2646 u123 123),Z4155,(R u96 Z1216 96)⟩⟩,⟨⟨Z349,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3198 u61 61) u64 64),Z349⟩,⟨Z622,(R Z2061 u112 112),Z3760,Z622⟩,⟨(R Z941 u17 17),(R Z2328 u125 125),Z3971,(R Z941 u17 17)⟩,⟨Z1273,Z2768,Z1273,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1286 u81 81),(R (R Z2800 u114 114) u117 117),(R u65 Z25 65)⟩,⟨(R Z377 u16 16),Z1746,(R (R Z3224 u125 125) u128 128),(R Z377 u16 16)⟩,⟨Z634,Z2093,Z3794,Z634⟩,⟨Z963,Z2339,Z3980,Z963⟩⟩,⟨⟨Z159,(R u96 (R u92 Z1425 92) 96),(R Z2911 u128 128),Z159⟩,⟨(R u65 Z450 65),(R u98 Z1837 98),Z3372,(R u65 Z450 65)⟩,⟨Z667,(R u98 Z2157 98),Z3878,Z667⟩,⟨(R (R Z1075 u81 81) u117 117),(R u127 Z2422 127),Z4061,(R (R Z1075 u81 81) u117 117)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1496 u95 95) u125 125),Z2992,(R u65 Z239 65)⟩,⟨Z522,(R u34 Z1918 34),Z3542,Z522⟩,⟨Z723,Z2209,Z3918,Z723⟩,⟨(R (R Z1154 u31 31) u55 55),Z2621,Z4121,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z320,(R u96 Z1541 96),(R u63 (R u59 Z3036 59) 63),Z320⟩,⟨(R (R Z591 u16 16) u28 28),Z2009,Z3684,(R (R Z591 u16 16) u28 28)⟩,⟨(R u96 Z806 96),Z2257,Z3951,(R u96 Z806 96)⟩,⟨(R u96 Z1225 96),Z2678,(R (R Z4160 u53 53) u117 117),(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u92 (R u82 Z1325 82) 92),(R u127 Z2840 127),(R u1 Z92 1)⟩,⟨Z400,Z1789,(R u127 Z3260 127),Z400⟩,⟨Z648,(R Z2112 u97 97),Z3831,Z648⟩,⟨(R u92 (R u82 Z998 82) 92),Z2361,Z4039,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨Z194,(R u96 (R u92 Z1432 92) 96),(R u59 Z2928 59),Z194⟩,⟨Z460,(R u98 Z1841 98),Z3434,Z460⟩,⟨Z671,Z2166,Z3896,Z671⟩,⟨(R u82 Z1107 82),(R u127 Z2428 127),Z4103,(R u82 Z1107 82)⟩⟩,⟨⟨Z276,Z1510,Z2998,Z276⟩,⟨Z550,(R u98 Z1943 98),Z3578,Z550⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R Z2219 u123 123),Z3929,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R Z1179 u95 95),Z2633,(R (R Z4128 u53 53) u117 117),(R Z1179 u95 95)⟩⟩,⟨⟨Z331,(R u96 (R u92 Z1643 92) 96),(R u59 Z3074 59),Z331⟩,⟨Z604,(R u48 Z2020 48),Z3706,Z604⟩,⟨(R u96 Z817 96),Z2276,Z3958,(R u96 Z817 96)⟩,⟨Z1235,Z2682,Z4164,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u59 Z1361 59),(R Z2855 u117 117),(R u65 Z125 65)⟩,⟨(R u1 Z408 1),Z1799,Z3319,(R u1 Z408 1)⟩,⟨Z654,(R u34 Z2125 34),Z3854,Z654⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2365,Z4046,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 (R u92 Z1439 92) 96),Z2958,(R u1 Z212 1)⟩,⟨(R Z509 u66 66),Z1867,Z3460,(R Z509 u66 66)⟩,⟨Z701,(R u59 Z2184 59),Z3906,Z701⟩,⟨(R u82 Z1114 82),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z4110,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z295 u66 66),(R u96 Z1530 96),(R u63 (R u59 Z3019 59) 63),(R Z295 u66 66)⟩,⟨Z556,Z1958,Z3596,Z556⟩,⟨Z757,Z2223,Z3936,Z757⟩,⟨(R u96 Z1210 96),(R Z2642 u123 123),Z4132,(R u96 Z1210 96)⟩⟩,⟨⟨Z344,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u92 Z3117 92),Z344⟩,⟨Z613,Z2044,Z3756,Z613⟩,⟨(R u82 Z910 82),(R Z2323 u125 125),Z3965,(R u82 Z910 82)⟩,⟨Z1265,(R Z2697 u114 114),Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u92 Z1375 92),(R Z2906 u128 128),(R u65 Z129 65)⟩,⟨(R u65 Z443 65),(R u98 Z1827 98),Z3333,(R u65 Z443 65)⟩,⟨Z659,(R u98 Z2148 98),Z3868,Z659⟩,⟨Z1057,(R Z2377 u112 112),Z4054,Z1057⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1471 u31 31) u61 61),(R Z2962 u123 123),(R u65 Z232 65)⟩,⟨Z513,(R (R Z1901 u97 97) u117 117),Z3465,Z513⟩,⟨Z718,Z2200,(R (R Z3913 u53 53) u117 117),Z718⟩,⟨(R u82 Z1121 82),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4114,(R u82 Z1121 82)⟩⟩,⟨⟨Z309,Z1536,(R u63 (R u59 Z3029 59) 63),Z309⟩,⟨Z565,Z1996,Z3639,Z565⟩,⟨(R Z773 u95 95),(R u48 Z2241 48),Z3944,(R Z773 u95 95)⟩,⟨(R u96 Z1217 96),Z2647,Z4156,(R u96 Z1217 96)⟩⟩,⟨⟨Z350,(R u98 Z1735 98),(R (R Z3200 u61 61) u64 64),Z350⟩,⟨Z628,(R Z2062 u112 112),Z3761,Z628⟩,⟨Z953,Z2329,Z3975,Z953⟩,⟨Z1274,Z2793,Z1274,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1297 18),(R (R Z2802 u114 114) u117 117),(R u65 Z28 65)⟩,⟨(R Z378 u16 16),(R Z1770 u33 33),(R (R Z3225 u125 125) u128 128),(R Z378 u16 16)⟩,⟨Z645,Z2096,Z3823,Z645⟩,⟨(R Z964 u81 81),(R u48 Z2341 48),(R (R Z4029 u53 53) u117 117),(R Z964 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),(R u96 (R u92 Z1426 92) 96),Z2912,(R Z190 u66 66)⟩,⟨(R u65 Z452 65),(R u98 Z1838 98),Z3373,(R u65 Z452 65)⟩,⟨Z668,(R u98 Z2158 98),Z3879,Z668⟩,⟨Z1076,(R u127 Z2424 127),Z4062,Z1076⟩⟩,⟨⟨Z244,(R (R Z1497 u95 95) u125 125),Z2994,Z244⟩,⟨Z542,(R u34 Z1924 34),Z3543,Z542⟩,⟨(R (R Z746 u16 16) u47 47),Z2211,Z3919,(R (R Z746 u16 16) u47 47)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2623,Z4122,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z328,(R u96 Z1542 96),(R u63 (R u59 Z3037 59) 63),Z328⟩,⟨(R u92 Z594 92),Z2011,Z3688,(R u92 Z594 92)⟩,⟨(R u96 Z809 96),Z2258,Z3955,(R u96 Z809 96)⟩,⟨(R u96 Z1226 96),Z2679,(R (R Z4161 u53 53) u117 117),(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u92 (R u82 Z1329 82) 92),(R u127 Z2841 127),(R u1 Z99 1)⟩,⟨Z402,Z1790,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z402⟩,⟨Z650,(R Z2115 u97 97),Z3832,Z650⟩,⟨(R u82 Z1000 82),Z2362,Z4040,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u96 (R u92 Z1433 92) 96),Z2946,(R u1 Z195 1)⟩,⟨Z472,Z1850,Z3439,Z472⟩,⟨(R Z693 u16 16),Z2170,Z3897,(R Z693 u16 16)⟩,⟨(R u82 Z1108 82),(R Z2430 u112 112),Z4104,(R u82 Z1108 82)⟩⟩,⟨⟨Z281,(R u96 Z1527 96),(R Z3013 u114 114),Z281⟩,⟨Z551,(R u98 Z1948 98),Z3589,Z551⟩,⟨Z751,(R Z2220 u123 123),Z3930,Z751⟩,⟨(R Z1180 u95 95),Z2636,Z4129,(R Z1180 u95 95)⟩⟩,⟨⟨Z332,(R u96 (R u92 Z1644 92) 96),(R (R Z3097 u28 28) u64 64),Z332⟩,⟨(R u92 Z605 92),(R u48 Z2031 48),Z3733,(R u92 Z605 92)⟩,⟨(R u96 Z820 96),(R (R Z2299 u47 47) u61 61),Z3959,(R u96 Z820 96)⟩,⟨Z1236,Z2690,Z4165,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1362 u28 28) u31 31),(R (R Z2880 u55 55) u64 64),(R u65 Z126 65)⟩,⟨(R u1 Z426 1),(R u34 Z1803 34),Z3321,(R u1 Z426 1)⟩,⟨Z656,(R u34 Z2126 34),Z3860,Z656⟩,⟨Z1023,Z2374,Z4048,Z1023⟩⟩,⟨⟨(R u65 Z221 65),(R u92 Z1444 92),(R (R Z2959 u123 123) u125 125),(R u65 Z221 65)⟩,⟨(R Z510 u66 66),Z1887,Z3462,(R Z510 u66 66)⟩,⟨Z704,(R u59 Z2186 59),Z3907,Z704⟩,⟨(R u82 Z1115 82),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z4111,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z299 u66 66),Z1533,(R u63 (R u59 Z3023 59) 63),(R Z299 u66 66)⟩,⟨Z557,(R (R Z1982 u47 47) u55 55),Z3613,Z557⟩,⟨Z759,(R u48 Z2229 48),Z3938,Z759⟩,⟨Z1212,(R Z2644 u123 123),(R (R Z4153 u53 53) u117 117),Z1212⟩⟩,⟨⟨Z347,(R u34 Z1719 34),(R (R Z3118 u123 123) u128 128),Z347⟩,⟨Z618,Z2053,Z3758,Z618⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2325 u125 125),Z3969,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1268,(R Z2699 u114 114),Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1393 u95 95) u123 123),(R Z2907 u128 128),(R u65 Z130 65)⟩,⟨(R u65 Z446 65),(R u98 Z1828 98),Z3335,(R u65 Z446 65)⟩,⟨Z660,(R u98 Z2151 98),Z3873,Z660⟩,⟨(R (R Z1071 u81 81) u117 117),(R Z2378 u112 112),Z4055,(R (R Z1071 u81 81) u117 117)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1473 u31 31) u61 61),(R (R Z2964 u123 123) u125 125),(R u65 Z233 65)⟩,⟨Z517,(R (R Z1903 u97 97) u117 117),Z3467,Z517⟩,⟨Z720,Z2201,Z3915,Z720⟩,⟨Z1126,Z2594,Z4118,Z1126⟩⟩,⟨⟨Z310,(R u96 Z1538 96),(R u63 (R u59 Z3030 59) 63),Z310⟩,⟨Z569,Z2005,Z3644,Z569⟩,⟨(R Z774 u95 95),(R u48 Z2242 48),Z3945,(R Z774 u95 95)⟩,⟨(R u96 Z1222 96),Z2652,Z4157,(R u96 Z1222 96)⟩⟩,⟨⟨Z351,(R u98 Z1736 98),(R (R Z3201 u61 61) u64 64),Z351⟩,⟨Z630,Z2064,Z3762,Z630⟩,⟨Z960,(R u48 Z2331 48),(R (R Z3976 u53 53) u117 117),Z960⟩,⟨Z1277,Z2794,Z1277,Z1277⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
