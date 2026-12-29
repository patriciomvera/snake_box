import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 33539064487963) (lf 3162371) (lf 9518817198302440800262)) (node (lf 47830433718279) (lf 1712331) (lf 3391835) (lf 47830433718279)) (node (lf 1859747) (lf 16980353243) (lf 10603446296) (lf 1859747)) (node (lf 1360113478899417126) (lf 1062978719843958954) (lf 126455514972206) (lf 1360113478899417126))) (node (node (lf 891803995751907463) (lf 8389107757) (lf 3359007) (lf 891803995751907463)) (node (lf 32437673631771) (lf 13960339658) (lf 3539307) (lf 32437673631771)) (node (lf 127005338427527) (lf 1712289) (lf 102265050841116) (lf 127005338427527)) (node (lf 132503030849705) (lf 1974385) (lf 113262180548666) (lf 132503030849705))) (node (node (lf 2080514059) (lf 1441222253529661472) (lf 3440943) (lf 2080514059)) (node (lf 85835946946058649289785356) (lf 50033618231379) (lf 3309941) (lf 85835946946058649289785356)) (node (lf 58827026571307) (lf 1612345848116297798) (lf 10604027934) (lf 58827026571307)) (node (lf 133602945179827) (lf 1666395641519685682) (lf 131955220676686) (lf 133602945179827))) (node (node (lf 936845490254913676) (lf 7047028807) (lf 3473729) (lf 936845490254913676)) (node (lf 2214846481) (lf 12617996332616565440534) (lf 9663873040) (lf 2214846481)) (node (lf 8633913990596238000266) (lf 16175145191) (lf 15435874339) (lf 8633913990596238000266)) (node (lf 16443220149) (lf 2007273) (lf 16107044965) (lf 16443220149)))) (node (node (node (lf 1204363) (lf 1414163272302936090) (lf 3260675) (lf 1204363)) (node (lf 47832446984211) (lf 1810641) (lf 3162467) (lf 47832446984211)) (node (lf 1482925) (lf 2072797) (lf 12482723864) (lf 1482925)) (node (lf 1450033) (lf 62129722712109) (lf 138550143057966) (lf 1450033))) (node (node (lf 221195) (lf 139100905906333) (lf 3522847) (lf 221195)) (node (lf 32437673615371) (lf 62127843434513) (lf 3285391) (lf 32437673615371)) (node (lf 8486322021408760414342) (lf 106993846205060452603936802) (lf 126454307012636) (lf 8486322021408760414342)) (node (lf 797232803100295312) (lf 13577380161132188794928) (lf 126456320278586) (lf 797232803100295312))) (node (node (lf 3154370571) (lf 811075) (lf 3162419) (lf 3154370571)) (node (lf 8117414155484147122316) (lf 50033618214931) (lf 3187075) (lf 8117414155484147122316)) (node (lf 58827026554891) (lf 128108608643271) (lf 133051511095326) (lf 58827026554891)) (node (lf 133603213598867) (lf 134156727894226) (lf 15435874390) (lf 133603213598867))) (node (node (lf 5570256915) (lf 50033081278475) (lf 3227973) (lf 5570256915)) (node (lf 10805829789) (lf 12765570287955624935450) (lf 95667175669776) (lf 10805829789)) (node (lf 7315267629) (lf 131957033582760) (lf 16107044899) (lf 7315267629)) (node (lf 30239992635415) (lf 14020102025498824900668) (lf 131956831289446) (lf 30239992635415)))) (node (node (node (lf 1105927) (lf 12550758555) (lf 3449251) (lf 1105927)) (node (lf 47832446984199) (lf 1810573) (lf 3424615) (lf 47832446984199)) (node (lf 56628540203047) (lf 6376087639) (lf 15435874328) (lf 56628540203047)) (node (lf 7583703087) (lf 16175177963) (lf 12214517814) (lf 7583703087))) (node (node (lf 10403029131) (lf 1532063) (lf 3260709) (lf 10403029131)) (node (lf 120407194837147) (lf 16174948559) (lf 3539313) (lf 120407194837147)) (node (lf 860201) (lf 133056343859362) (lf 10603487262) (lf 860201)) (node (lf 63225878454323) (lf 132506990543024) (lf 138550948364346) (lf 63225878454323))) (node (node (lf 5301854215) (lf 56630687899719) (lf 3522871) (lf 5301854215)) (node (lf 10551960966121102983190) (lf 16242073746) (lf 3416479) (lf 10551960966121102983190)) (node (lf 90068884532266470469812234) (lf 127558852821158) (lf 12214255651) (lf 90068884532266470469812234)) (node (lf 4094074931) (lf 2007157) (lf 16912449622) (lf 4094074931))) (node (node (lf 14161240211) (lf 14698537163) (lf 3457359) (lf 14161240211)) (node (lf 1335331) (lf 120960977617098) (lf 9664380944) (lf 1335331)) (node (lf 15906218155) (lf 1630362445917470762) (lf 16912769148) (lf 15906218155)) (node (lf 100617260679318) (lf 139104597409980) (lf 133057014022256) (lf 100617260679318)))) (node (node (node (lf 4764917767) (lf 4094124061) (lf 3383707) (lf 4764917767)) (node (lf 100066162565254) (lf 5302214727) (lf 3342697) (lf 100066162565254)) (node (lf 88859811084653856798556166) (lf 6376054815) (lf 16912449560) (lf 88859811084653856798556166)) (node (lf 7583703081) (lf 16980517101) (lf 128655075131446) (lf 7583703081))) (node (node (lf 13624500363) (lf 102266796621982) (lf 3309863) (lf 13624500363)) (node (lf 120409073901723) (lf 1712273) (lf 3506547) (lf 120409073901723)) (node (lf 15637815465) (lf 893029) (lf 102265185058846) (lf 15637815465)) (node (lf 63225610002451) (lf 64329148424243) (lf 16912449603) (lf 63225610002451))) (node (node (lf 9961593105863934033926) (lf 127007486173319) (lf 3506491) (lf 9961593105863934033926)) (node (lf 18144022470681) (lf 1540282755446358086) (lf 3441023) (lf 18144022470681)) (node (lf 129205167055019) (lf 62129454243913) (lf 704547) (lf 129205167055019)) (node (lf 7852236853) (lf 16980549875) (lf 131956025983066) (lf 7852236853))) (node (node (lf 17044108140563) (lf 15772246155) (lf 3473751) (lf 17044108140563)) (node (lf 811043) (lf 120410617757850) (lf 131951059927056) (lf 811043)) (node (lf 15906349229) (lf 129758144512202) (lf 113261375242286) (lf 15906349229)) (node (lf 450585) (lf 25636634718) (lf 450585) (lf 450585))))) (node (node (node (node (lf 1138823) (lf 32439015923739) (lf 3187075) (lf 1138823)) (node (lf 47832447000599) (lf 1810635) (lf 3490139) (lf 47832447000599)) (node (lf 10773348927599370633250) (lf 14832853149) (lf 286744) (lf 10773348927599370633250)) (node (lf 11879702699) (lf 129207784521898) (lf 128654538260526) (lf 11879702699))) (node (node (lf 92918464454791) (lf 8389107741) (lf 3408159) (lf 92918464454791)) (node (lf 50029859676187) (lf 13960339654) (lf 3178861) (lf 50029859676187)) (node (lf 127005875298439) (lf 14765654176) (lf 113260167282716) (lf 127005875298439)) (node (lf 132503030849681) (lf 62129722695761) (lf 12482953274) (lf 132503030849681))) (node (node (lf 3154370577) (lf 581699) (lf 3457327) (lf 3154370577)) (node (lf 88521223397517) (lf 63227757764691) (lf 3342709) (lf 88521223397517)) (node (lf 58827831877675) (lf 1612345848116297766) (lf 126454441230366) (lf 58827831877675)) (node (lf 133603213615283) (lf 1666395090623021106) (lf 138552290541646) (lf 133603213615283))) (node (node (lf 1204243) (lf 7047094345) (lf 3522881) (lf 1204243)) (node (lf 2214830105) (lf 1794139) (lf 85771570872336) (lf 2214830105)) (node (lf 3288703019) (lf 132506789404841) (lf 15436374118) (lf 3288703019)) (node (lf 1499191) (lf 1999080) (lf 16241279077) (lf 1499191)))) (node (node (node (lf 1335435) (lf 1414162721943142426) (lf 3293443) (lf 1335435)) (node (lf 30238650327047) (lf 1941713) (lf 3309923) (lf 30238650327047)) (node (lf 98967590600866) (lf 1810589) (lf 13825064984) (lf 98967590600866)) (node (lf 3288719405) (lf 68726792478765) (lf 102266795671606) (lf 3288719405))) (node (node (lf 352267) (lf 851282596235411612) (lf 3178789) (lf 352267)) (node (lf 50031738740763) (lf 1712335) (lf 3375473) (lf 50031738740763)) (node (lf 335911) (lf 106994141370980030466244642) (lf 131951865233436) (lf 335911)) (node (lf 1466419) (lf 13577380161131920359472) (lf 128655343566906) (lf 1466419))) (node (node (lf 5301854219) (lf 1459221260487163970) (lf 3277107) (lf 5301854219)) (node (lf 8117414157133615890572) (lf 63227757748243) (lf 3219847) (lf 8117414157133615890572)) (node (lf 58827831861259) (lf 128108608643239) (lf 138549069316126) (lf 58827831861259)) (node (lf 6863008549520194945170) (lf 134156727894194) (lf 15704342614) (lf 6863008549520194945170))) (node (node (lf 10403094675) (lf 58829174300683) (lf 3293509) (lf 10403094675)) (node (lf 10805829777) (lf 12765570287405265141786) (lf 100065222246416) (lf 10805829777)) (node (lf 11879686315) (lf 1925227) (lf 16107462768) (lf 11879686315)) (node (lf 1396146124410372118) (lf 14020102025498824769596) (lf 138553901154406) (lf 1396146124410372118)))) (node (node (node (lf 188423) (lf 1548349) (lf 3482023) (lf 188423)) (node (lf 86871553228934) (lf 1941645) (lf 3457383) (lf 86871553228934)) (node (lf 56628003266567) (lf 6376087631) (lf 15704342552) (lf 56628003266567)) (node (lf 3288702993) (lf 16980484331) (lf 119858981978166) (lf 3288702993))) (node (node (lf 11476770955) (lf 1499311) (lf 3309861) (lf 11476770955)) (node (lf 120407060603027) (lf 14027448465) (lf 3391859) (lf 120407060603027)) (node (lf 11879653543) (lf 133056612294818) (lf 10940039198) (lf 11879653543)) (node (lf 63225475784723) (lf 132506722107568) (lf 704579) (lf 63225475784723))) (node (node (lf 5301985287) (lf 56630687948871) (lf 3359035) (lf 5301985287)) (node (lf 10805829787) (lf 7852433491) (lf 3359103) (lf 10805829787)) (node (lf 129204361732267) (lf 127558852591782) (lf 12215148598) (lf 129204361732267)) (node (lf 7852171315) (lf 68727329415221) (lf 14630559834) (lf 7852171315))) (node (node (lf 14161436819) (lf 15772278987) (lf 3490127) (lf 14161436819)) (node (lf 319523) (lf 990912328639266970) (lf 119856431841296) (lf 319523)) (node (lf 12685025453) (lf 1630362445917274154) (lf 100067235512366) (lf 12685025453)) (node (lf 450613) (lf 139104597278908) (lf 138554572243056) (lf 450613)))) (node (node (node (lf 13355786375) (lf 8389107771) (lf 3211535) (lf 13355786375)) (node (lf 1677910037) (lf 12322848423588720623686) (lf 3359083) (lf 1677910037)) (node (lf 88859811120682653817520134) (lf 6375989279) (lf 86871887822876) (lf 88859811120682653817520134)) (node (lf 7583703057) (lf 139104396091565) (lf 131953610063926) (lf 7583703057))) (node (node (lf 15944059559947) (lf 499761) (lf 3162411) (lf 15944059559947)) (node (lf 120409073868947) (lf 16174948497) (lf 3539315) (lf 120409073868947)) (node (lf 1044931881915957384) (lf 958565) (lf 113260301500446) (lf 1044931881915957384)) (node (lf 63225878437907) (lf 63228563054643) (lf 13825130574) (lf 63225878437907))) (node (node (lf 5436219409) (lf 15436726471) (lf 3522875) (lf 5436219409)) (node (lf 2214846493) (lf 12617996332616565440534) (lf 3473791) (lf 2214846493)) (node (lf 129204361715851) (lf 62129454243881) (lf 1335382) (lf 129204361715851)) (node (lf 12685058227) (lf 16443662517) (lf 138553095848026) (lf 12685058227))) (node (node (lf 47830433718291) (lf 129207314800843) (lf 3490135) (lf 47830433718291)) (node (lf 1368227) (lf 1810525) (lf 133050571571216) (lf 1368227)) (node (lf 1433647) (lf 129758144512170) (lf 11677646894) (lf 1433647)) (node (lf 434201) (lf 8658067569) (lf 434201) (lf 434201))))) (node (node (node (node (lf 1204359) (lf 1414163272303001642) (lf 3195139) (lf 1204359)) (node (lf 30238650327059) (lf 1941707) (lf 3318163) (lf 30238650327059)) (node (lf 1417385) (lf 16980353243) (lf 11677319192) (lf 1417385)) (node (lf 11879702695) (lf 1941613) (lf 131953073193006) (lf 11879702695))) (node (node (lf 11275411590) (lf 139100906021021) (lf 3440927) (lf 11275411590)) (node (lf 50031738724379) (lf 13893189830) (lf 3244397) (lf 50031738724379)) (node (lf 6715398561535624495238) (lf 1859683) (lf 10469687324) (lf 6715398561535624495238)) (node (lf 132503030833297) (lf 62129722695729) (lf 119859250413626) (lf 132503030833297))) (node (node (lf 5301854225) (lf 614467) (lf 3522863) (lf 5301854225)) (node (lf 103914654638235) (lf 63227623530515) (lf 3252619) (lf 103914654638235)) (node (lf 32438747488267) (lf 1612345848116068390) (lf 128653464518686) (lf 32438747488267)) (node (lf 133603213631667) (lf 134706483716307) (lf 14630469718) (lf 133603213631667))) (node (node (lf 3422740499) (lf 1663051) (lf 3547567) (lf 3422740499)) (node (lf 2214830097) (lf 50033349713947) (lf 86871082516496) (lf 2214830097)) (node (lf 4094009387) (lf 15638257833) (lf 15704342563) (lf 4094009387)) (node (lf 3691405351) (lf 2072701) (lf 16912449637) (lf 3691405351)))) (node (node (node (lf 1335443) (lf 103916399648939) (lf 3326211) (lf 1335443)) (node (lf 47830836371463) (lf 1712269) (lf 3342691) (lf 47830836371463)) (node (lf 56628003282983) (lf 16980353181) (lf 704536) (lf 56628003282983)) (node (lf 3288719401) (lf 13429788193594314358828) (lf 12214362166) (lf 3288719401))) (node (node (lf 614411) (lf 1532087) (lf 3195173) (lf 614411)) (node (lf 50031738707987) (lf 16174948559) (lf 3457393) (lf 50031738707987)) (node (lf 401449) (lf 133606435250403) (lf 133051376877596) (lf 401449)) (node (lf 32439284441139) (lf 132506990739664) (lf 131953878499386) (lf 32439284441139))) (node (node (lf 5301985291) (lf 1630279) (lf 3309875) (lf 5301985291)) (node (lf 1302559) (lf 133605361344659) (lf 3375485) (lf 1302559)) (node (lf 90067113590792198824411146) (lf 128108608413863) (lf 11677319203) (lf 90067113590792198824411146)) (node (lf 8929061900174174208146) (lf 134156727763122) (lf 16107044950) (lf 8929061900174174208146))) (node (node (lf 12013723795) (lf 58829979607051) (lf 3342661) (lf 12013723795)) (node (lf 10805813393) (lf 121510733439179) (lf 102264245534736) (lf 10805813393)) (node (lf 12684992683) (lf 59930564976683) (lf 16241279011) (lf 12684992683)) (node (lf 12282388647) (lf 14020102025498287898684) (lf 131957099724906) (lf 12282388647)))) (node (node (node (lf 319495) (lf 4094124085) (lf 3514795) (lf 319495)) (node (lf 100066162565266) (lf 1062970472298791052) (lf 3506535) (lf 100066162565266)) (node (lf 56628540137479) (lf 6376087583) (lf 16107044888) (lf 56628540137479)) (node (lf 7583703085) (lf 139104127639725) (lf 12214640694) (lf 7583703085))) (node (node (lf 11476885643) (lf 1499295) (lf 3326245) (lf 11476885643)) (node (lf 120407194820755) (lf 132505178595473) (lf 3424627) (lf 120407194820755)) (node (lf 11342766217) (lf 827491) (lf 95668115193886) (lf 11342766217)) (node (lf 32439284424723) (lf 1085497268139327664) (lf 16107044931) (lf 32439284424723))) (node (node (lf 5301985311) (lf 47834057990151) (lf 3391803) (lf 5301985311)) (node (lf 87971601793174) (lf 7852499029) (lf 3383707) (lf 87971601793174)) (node (lf 129205167038635) (lf 127008761233574) (lf 12482723875) (lf 129205167038635)) (node (lf 499765) (lf 13724904574675183108148) (lf 126458467762266) (lf 499765))) (node (node (lf 12080816274) (lf 15772377291) (lf 3408215) (lf 12080816274)) (node (lf 352291) (lf 120960977617050) (lf 9664503824) (lf 352291)) (node (lf 11879686285) (lf 1630361895557480490) (lf 102266258800686) (lf 11879686285)) (node (lf 3691421721) (lf 139104060407996) (lf 138554706460786) (lf 3691421721)))) (node (node (node (lf 13355901063) (lf 68723570860061) (lf 3244303) (lf 13355901063)) (node (lf 1269787) (lf 114363102478534) (lf 3391851) (lf 1269787)) (node (lf 127005338443943) (lf 1810641) (lf 95667980976156) (lf 127005338443943)) (node (lf 91882494582086001678942224) (lf 16175177901) (lf 133053121708086) (lf 91882494582086001678942224))) (node (node (lf 24740957921293) (lf 499745) (lf 3244331) (lf 24740957921293)) (node (lf 6862900449933387776138) (lf 16174948497) (lf 3178869) (lf 6862900449933387776138)) (node (lf 1400875) (lf 1892455) (lf 10603905054) (lf 1400875)) (node (lf 92484965266054652776169490) (lf 1666395641519816786) (lf 119860592590926) (lf 92484965266054652776169490))) (node (node (lf 97317584773261) (lf 13826056326) (lf 3350935) (lf 97317584773261)) (node (lf 18144022437905) (lf 1540282755446358038) (lf 3506559) (lf 18144022437905)) (node (lf 129205167022219) (lf 13282128667113555558440) (lf 14630469667) (lf 129205167022219)) (node (lf 12148170901) (lf 139104664576181) (lf 15435874405) (lf 12148170901))) (node (node (lf 30238650343447) (lf 120410416439435) (lf 3539287) (lf 30238650343447)) (node (lf 1400995) (lf 68725718605853) (lf 138548129792016) (lf 1400995)) (node (lf 26941189349415) (lf 1062978719843958954) (lf 119858445107246) (lf 26941189349415)) (node (lf 335897) (lf 1056893) (lf 335897) (lf 335897))))) (node (node (node (node (lf 1335431) (lf 1414163272303001626) (lf 3227907) (lf 1335431)) (node (lf 47830836371475) (lf 1663117) (lf 3514795) (lf 47830836371475)) (node (lf 1482921) (lf 139103053766813) (lf 12214255640) (lf 1482921)) (node (lf 96768768688294) (lf 68727060930667) (lf 133052584837166) (lf 96768768688294))) (node (node (lf 11275468937) (lf 139100905971869) (lf 3490079) (lf 11275468937)) (node (lf 32437673615379) (lf 1712209) (lf 3342701) (lf 32437673615379)) (node (lf 8486322024707362447522) (lf 63229100089443) (lf 119857237147676) (lf 8486322024707362447522)) (node (lf 132503030800529) (lf 13577380161132188991536) (lf 12483076154) (lf 132503030800529))) (node (node (lf 5301985297) (lf 680003) (lf 3211569) (lf 5301985297)) (node (lf 8117414157133615939724) (lf 63228026216531) (lf 3449251) (lf 8117414157133615939724)) (node (lf 58827831894059) (lf 1612345298024710182) (lf 131951999451166) (lf 58827831894059)) (node (lf 133602945163411) (lf 134706483585203) (lf 827478) (lf 133602945163411))) (node (node (lf 3422773267) (lf 58829979639883) (lf 3178821) (lf 3422773267)) (node (lf 2214797329) (lf 12765570287955625000986) (lf 10939924496) (lf 2214797329)) (node (lf 7315234859) (lf 16175145129) (lf 15704809578) (lf 7315234859)) (node (lf 3691405335) (lf 68727329366077) (lf 128658296356966) (lf 3691405335)))) (node (node (node (lf 89070240874630) (lf 12550824107) (lf 3350935) (lf 89070240874630)) (node (lf 47832447049751) (lf 1941725) (lf 3408231) (lf 47832447049751)) (node (lf 30239724199943) (lf 16980353181) (lf 14630469656) (lf 30239724199943)) (node (lf 3288719377) (lf 139104396091627) (lf 113261912113206) (lf 3288719377))) (node (node (lf 2885902347) (lf 1532079) (lf 3227941) (lf 2885902347)) (node (lf 50031738707979) (lf 14027448465) (lf 3482023) (lf 50031738707979)) (node (lf 7046832169) (lf 128658297348258) (lf 138548935098396) (lf 7046832169)) (node (lf 63225610018867) (lf 132506990739632) (lf 133053390143546) (lf 63225610018867))) (node (node (lf 3154370567) (lf 47834058006599) (lf 3424567) (lf 3154370567)) (node (lf 2080595991) (lf 14631461010) (lf 3391869) (lf 2080595991)) (node (lf 90068884478223274941366282) (lf 127558852821190) (lf 11678277678) (lf 90068884478223274941366282)) (node (lf 434227) (lf 133605831098546) (lf 16241279062) (lf 434227))) (node (node (lf 14161207443) (lf 12175328513094792527882) (lf 3342667) (lf 14161207443)) (node (lf 88521290514576) (lf 120410684874907) (lf 113259361976336) (lf 88521290514576)) (node (lf 11611234445) (lf 1630362445917470794) (lf 16912449571) (lf 11611234445)) (node (lf 12282388631) (lf 139104597410012) (lf 138554169589866) (lf 12282388631)))) (node (node (node (lf 581639) (lf 4094124077) (lf 3547567) (lf 581639)) (node (lf 100065692762246) (lf 1695823) (lf 3211625) (lf 100065692762246)) (node (lf 88858040197222780681601030) (lf 6376054863) (lf 16241279000) (lf 88858040197222780681601030)) (node (lf 3288670225) (lf 15906726061) (lf 126456051843126) (lf 3288670225))) (node (node (lf 13624369291) (lf 1433759) (lf 3162407) (lf 13624369291)) (node (lf 120407194820747) (lf 1974481) (lf 3473779) (lf 120407194820747)) (node (lf 15637749927) (lf 860261) (lf 100066161770526) (lf 15637749927)) (node (lf 63225878470707) (lf 1990771) (lf 16241279043) (lf 63225878470707))) (node (node (lf 9961593097067841011718) (lf 56630687883271) (lf 3473723) (lf 9961593097067841011718)) (node (lf 1318945) (lf 47834326425623) (lf 3408255) (lf 1318945)) (node (lf 129204227498123) (lf 1908841) (lf 12483584058) (lf 129204227498123)) (node (lf 958517) (lf 13724936101521842143284) (lf 128657491050586) (lf 958517))) (node (node (lf 1237015) (lf 14698504331) (lf 3424599) (lf 1237015)) (node (lf 417827) (lf 120960977551514) (lf 128652524994576) (lf 417827)) (node (lf 15906250925) (lf 130307900137643) (lf 11677491246) (lf 15906250925)) (node (lf 450601) (lf 1139544861982818492) (lf 450601) (lf 450601)))) (node (node (node (lf 13356032135) (lf 8389107765) (lf 3375389) (lf 13356032135)) (node (lf 17044376608787) (lf 114363102478534) (lf 3457387) (lf 17044376608787)) (node (lf 127005875314855) (lf 1810593) (lf 100066027552796) (lf 127005875314855)) (node (lf 132503030849709) (lf 16980484269) (lf 138550679928886) (lf 132503030849709))) (node (node (lf 774704907479523466) (lf 401441) (lf 3309867) (lf 774704907479523466)) (node (lf 1286173) (lf 1728595) (lf 3277173) (lf 1286173)) (node (lf 32438747504683) (lf 56631493189671) (lf 119857371365406) (lf 32438747504683)) (node (lf 92487031301390908245950482) (lf 1666395641519816754) (lf 126457662455886) (lf 92487031301390908245950482))) (node (node (lf 936845489248239752) (lf 15436669062) (lf 3375425) (lf 936845489248239752)) (node (lf 2214846489) (lf 1540282755446259734) (lf 3539327) (lf 2214846489)) (node (lf 6862972516324592599178) (lf 13282160193960214593576) (lf 1335397) (lf 6862972516324592599178)) (node (lf 16443154611) (lf 16980549813) (lf 15704342629) (lf 16443154611))) (node (node (lf 47830836387863) (lf 129206509461643) (lf 3359067) (lf 47830836387863)) (node (lf 1466531) (lf 1810651) (lf 10469212184) (lf 1466531)) (node (lf 3288719403) (lf 129758144315562) (lf 11677769774) (lf 3288719403)) (node (lf 33539064487979) (lf 1056881) (lf 33539064487979) (lf 33539064487979))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17de0cd819109d1 0x108622f84d50841 0x9022fcc4d508bd 0x2ac06844218842) (w 0x17f615782a08bf7 0xd3a231c41708c5 0x134c1fc45ff865a 0x135422946018832)) (q (w 0x11ac242843288a7 0x124a301c24b0206 0x181e1a386058826 0x10a2304c2810545) (w 0x4440c0460b882e 0x183e26e83f88c1b 0x10a41fc841709bd 0x184e10c852a8c23))) (q (q (w 0xa9230ac24d0545 0x72400746098c12 0x132422441c981fe 0x112608181bf0856) (w 0xc8a30bc45308bd 0xf3230cc2f70502 0x12bc238461b87b2 0x11ce24384728c3b)) (q (w 0x14fa208c411089d 0x135423f444f8622 0x116620a84588c3f 0x108c22ac4d108a9) (w 0x116622c84828c43 0x3a311c61f0999 0x13641fc45578aae 0x189e13882f68c4b)))) (q (q (q (w 0xc5c2e24629860a 0x104c221462b8626 0x14ec18c85ba8887 0xc6c18b853c8c5b) (w 0xa04178462d8c5a 0x11da317c3010646 0x18ce2128631898e 0xa2c1f7463585be)) (q (w 0x154e2a9800e8c6f 0x133a222c4170889 0x105421344cf89a2 0x109e2ad810a882b) (w 0x10d22adc5710215 0xf2a207c103081e 0x1344240443587b2 0x17ca31cc4750ae3))) (q (q (w 0x172231dc5eb06c2 0x11e231ec5cd06c2 0x113c29e463f8c0a 0xc6418a85c4889f) (w 0xaac150444f889e 0x86c10c852e8c83 0x9042fc84d28c87 0x191611185f987f2)) (q (w 0x191e2d482190a51 0x192628e82230b11 0x1512325c54f001d 0x4dc1d9464d864e) (w 0x121c26e464f8266 0x194e20984ac8ca3 0x19560b6817906fd 0xa8a24dc4d50935))))) (q (q (q (q (w 0x131c25a44d584b2 0x164c08885d4896b 0x196626484008caf 0x196e08180010856) (w 0x12ca32ec1410292 0x100400044b389a2 0x7415144018806 0x100e30b8208803b)) (q (w 0xbd2093c0fb024d 0x105c22d46178172 0x197e1c283ec882f 0xcc2330c111068d) (w 0xe3c1bd43318202 0x104e20984608cc7 0x12b2230c3d107dd 0xe3c1f744138826))) (q (q (w 0x127e257849e895b 0x19961fa81e107dd 0x1272333c1b7040d 0x105c102449d89a2) (w 0x16140c784f88cd3 0x19b60bd81910cd7 0xfb2335c5f70cd5 0xbfc17b466f870e)) (q (w 0x19ce1c383a88ce3 0xbc233ac4c70921 0x3a4191467785fe 0x19ee138829e8cf3) (w 0xfb233ec0370541 0x119a20cc419099a 0x119e12580010cb2 0x6b60d681b50cb5)))) (q (q (q (w 0x18ac2de83110b75 0x19660c483b48c57 0x19fe2bc83170af5 0x1492340c417040d) (w 0x15f2341c5c5014a 0x143a342c57b0622 0x1412343c50d0622 0x13aa344c57303f2)) (q (w 0xbd2345c5730086 0x34217cc2f90506 0x108a346c31900fe 0x15c426b44d189a2) (w 0x1a461ff83f88d1f 0x80e1ba82030785 0xdba23fc41908fd 0x6c0124693870e))) (q (q (w 0x961b083b28037 0x119a240c4d10901 0x45a164c2c90582 0x119e1a3834106b6) (w 0x12bc268c4db07f1 0x121421c84670926 0xc6c04680010816 0xb84043826904a6)) (q (w 0xd0400a83590592 0x131c23b8491068e 0x9a4129831b09b2 0x99c05182e8811b) (w 0x119e14783ac8637 0xdf6140828b06f9 0x11ba34ac0a101a1 0x4137840d08ba)))))) (q (q (q (q (q (w 0x11be1c9837884df 0x18d4068469784e6 0xfe4328847a8c6b 0x17ea34cc2df0ca3) (w 0x135c1fc469b8c22 0x1a76112851c89af 0xfa2236c46d0495 0x1844068469f899a)) (q (w 0x1a8e15882a08d43 0x11ea352c21b0ae9 0x86c20c46a7890e 0x8c41fc857509a6) (w 0x5740e444198a6a 0x2ac10d868082bb 0x8d41fc853509be 0x72c004815e8393))) (q (q (w 0x1a0620b84de89a7 0x14d2354c3f90416 0x119422846ab8462 0x1ab615882a288a3) (w 0x1a9629a82310d49 0x1a42357c21d040d 0xb7c23d848709ba 0x17ea23dc5730106)) (q (w 0x15d429a842900fe 0x137c116823508ca 0x94c28283f908f6 0xc4c191857b01ae) (w 0xa1415085790853 0x16141fd828b051e 0xe4c2c483910b02 0x141403f869888f7)))) (q (q (q (w 0x11ec178857c89bb 0x134a23dc28f050a 0xd4400f811f02ba 0x77c0858365069e) (w 0xcb41e483cf0706 0x153c142839708f6 0x134e04780d088f7 0x94c348c65105b1)) (q (w 0xa842bc867f0d33 0xe4c145858907f6 0x15ec15f8585050a 0x1ac61c8858108f6) (w 0x1ace1ed83970215 0x1ad61b2811f06a1 0x1ade1ed81c10795 0x141a782a104b9))) (q (q (w 0xb3c1b282850516 0x1ac4196854f0d66 0xb3a359c47b05c6 0x1aee1e586b980e6) (w 0x1ac419682e30d66 0x8440af447b88f6 0xe5c1c182f7006a 0x11ec2be8285051e)) (q (w 0x11ee358832d0a9e 0x972234c4690495 0xd3c358c351003e 0x1af613f82a08d67) (w 0x81410580ab0d49 0x1b061ec83ee8d7f 0x1b0e15582730541 0x1624362c3090d81))))) (q (q (q (q (w 0x1062364c3fb0d8f 0xc941a083a309ba 0x10a417d828306f2 0x131c2488253054e) (w 0x1b242c083f909b2 0x15d21d1c47b0b0a 0x7a429a86bf0462 0x45416482e1011e)) (q (w 0x4f41a0834706b2 0x9a41bc837f064a 0x11c41d1829b04ca 0x12bc22d84770922) (w 0x136426d8465098e 0x15342bb83f909be 0x94c33f85730afe 0x1b242bd86c30af2))) (q (q (w 0x7a62c0847b0b0a 0x15f4134c2750ced 0x11ec36381e906b3 0x106609b836883d3) (w 0x10a61ed81c10799 0xf3c14d83250119 0x72425781ab08e2 0xfe429a857509b6)) (q (w 0x15dc11a822d0746 0x7a40f1857f0a9a 0x1b0c2bc82530cfe 0x11ec2c286c90af6) (w 0x11ec36383590b02 0x726235824a811b 0x1a8a0f4c4130481 0x5ac0af424b84e6)))) (q (q (q (w 0xde41bd820f04f2 0xff41fc4279879e 0xd0424984af09b6 0x15ec1298279064a) (w 0xadc1d683b106ae 0x153c12585790626 0x9e6046858108f6 0x19541d683670215)) (q (w 0xfc4141828903b6 0x16241ec86c1079a 0x23423d854f04f2 0x28c34e857484f3) (w 0x5ac1d843598156 0x84401a828902be 0xdfc2a782f905e2 0x23413c857d04ea))) (q (q (w 0x121c241408d88f6 0xe8e355857484f3 0xd02209c68107f1 0x2941d1445b86ae) (w 0x104c10343a38146 0xfe434782e68827 0x11ae18483ee88cb 0x1aca238c2530535)) (q (w 0xf24139847787c2 0x11ec046832d06f2 0x120e1b083ac811b 0x732197c101065d) (w 0x3ec09241cd81fe 0xcce0808332824b 0x5820afc0fd02bd 0x3ec094416181fa))))))) (q (q (q (q (q (q (w 0x72e07f81ca8253 0x5420a7c0f5029d 0xcdc1ae415181ea 0xd7e19b835e86bb) (w 0xf521ebc33b07ad 0x3dc0df43d58676 0x6f607b81bc837f 0xe3208bc0f3022d)) (q (w 0x3d40a6438d8672 0x46e079811a829b 0xca208cc0f30231 0x3e4195432981f2) (w 0xc5618a85fa8657 0x9ba224c0f70891 0x3d432e4245848a 0xb2612382c884df))) (q (q (w 0x2243c3fd0c89 0x1034000440b8816 0x10162028000881b 0x2203c4070001) (w 0x10ac08140018812 0x10ae21681028813 0x40a216c42f0205 0x10cc081442f8862)) (q (w 0xfe626f83f88207 0x10da218c4c90911 0x132421d44338992 0x10162658404886f) (w 0x101a215c4cb0855 0x13142164407898a 0x10ee2628468885b 0x10ba000c4a90001)))) (q (q (q (w 0x1214205442f8952 0x72624281c88817 0x3a206c45d0819 0x40400740fb81f6) (w 0x3c6078800e8203 0x3a07ec0fd001d 0x157c00740ff81fe 0x11a6299800e88bb)) (q (w 0x3a242c563001d 0x159c00744898ad6 0x3e273800e8923 0x42a003c0070215) (w 0x34085400b8016 0x42e1248328801b 0x42a124c2490655 0xcd4124410b866a))) (q (q (w 0xc6618c84d28493 0x1a42194c63f0681 0x1622195c08d057e 0xf84235849387fa) (w 0x1b242c282b7075a 0x1b0c2bc82530656 0x160423d86850af6 0x13a402286a48657)) (q (w 0xa5422a82b90412 0x15d40af816f09ae 0x4f401a809d0422 0x9d41bf82ff05ee) (w 0xf14235858907fa 0x1b0c1bc867f0af2 0x23423d832b04ea 0x48e09181ca82df))))) (q (q (q (q (w 0x9cc35c84770795 0xcb41bc808d04ea 0x11c2046c16f08f6 0x8462bc816f84ce) (w 0xf22195c0a50d5d 0x3fa1e2c08d065e 0x1a32238c00b000e 0x3a428285350156)) (q (w 0xaac108447781ae 0xc2c23b8323054e 0x105422a832b0a3a 0x134430784d70c3a) (w 0xcbc35d83c48423 0xa3c1d843c5811a 0x12a61cc846a88f7 0xdba257c5890b0a))) (q (q (w 0xb24081826d0716 0x45419f82510392 0xb7c160812b03ea 0x15cc04182dd03d6) (w 0x12743538451038a 0x135c30783f90aea 0x15ec34285050422 0x15dc2bf83cf0356)) (q (w 0x15f42c0832f0a9a 0xf642c4808d0b06 0x180422f4115878a 0x14d411a85728393) (w 0x1a9c16e807f0106 0x1a140fac5050c1e 0x45608a82bf0af6 0x454108c3d90925)))) (q (q (q (w 0x86c1034115878a 0x14d405c857504a3 0x183c22a84150d1a 0x15ec33f850509ae) (w 0xc8c06b83d90b12 0x2740d582710502 0xbe41e483cf05e2 0xbda160c2ff065e)) (q (w 0x9c415042c984ee 0xaac34c8578867f 0x94c33d8578878b 0xf1432882d9049a) (w 0x1316155833e878b 0x15ec1e284c78cfe 0x2342c082c1057e 0xff42574115822a))) (q (q (w 0x454108c21107fe 0xb0631c82ea822b 0xba21e2c221081d 0xbf405283ed0c46) (w 0x86c0f444af843a 0xbf423f831a83d3 0xc6e1f2851d0c92 0xc2c15c80ed0645)) (q (w 0x8c418d853488ff 0x99c05f84af0aea 0x14d411a8688817f 0x11fc27480450637) (w 0x16141c380bf0a3a 0xfb205fc08d0b06 0xba430f84cd0446 0x10821d1c2fd0746)))))) (q (q (q (q (q (w 0x8b42ba84770436 0x11fc2fb857b0d12 0xc8c06b83a30a3a 0xaac32082650506) (w 0x16141c380bf0af2 0xc5205fc08d0b06 0x8b42ba821b0842 0xc6c282807f0d12)) (q (w 0x119c0c4832301ae 0x4542bd83610766 0xf3205fc0bf056e 0xd6435043a3857e) (w 0x141418d80d700fe 0x1b041f9828b0646 0x1624184857b07b2 0x28c34640bf817e))) (q (q (w 0xd6633585f88637 0x1612210c28507e9 0x2c429a4477875a 0x39c120868d0c92) (w 0x118c3058505013a 0x19ac1c383a90962 0xadc27482f70b0a 0x160c15382b90502)) (q (w 0xd62058c58905fe 0x35c07580e90c92 0x27415f82f4895f 0x14d403f868d05ba) (w 0x183c20a86a7095e 0xb5430144b181ae 0x8241f683e90286 0x15e42ba824f0436)))) (q (q (q (w 0x7ec0fe822d053a 0x133c31882db049a 0x1a34211842508aa 0x15342bb857f00fe) (w 0xbc417b82bf013a 0xbfc2588322853b 0x14d414e868885b7 0xe1414282f701a6)) (q (w 0x141416d8361075a 0xbfc058832301ae 0x1a32058c5830b12 0x3ac1ac429d8c22) (w 0x35c04e829d0a6a 0xbdc19182130a0a 0xe64142828b07e6 0x15ec05886c107b2))) (q (q (w 0x23405f857d05fe 0x131c342408d822a 0xb9a046c211011a 0x2c61f5832b0772) (w 0xb641b7849f08f1 0xb1c1338253064e 0x2e605c82f6817f 0x192a06ec0dd0d19)) (q (w 0xbda08ac0b7016a 0x2c2108c265013a 0xfd2058c2fd014a 0xa0c1bc42db83c2) (w 0x108e20784a68773 0x95612a801305bd 0xd3a253c32d06f1 0x122c08544b1849a))))) (q (q (q (q (w 0x131e20784988917 0x132617b807105a1 0x9a617f827504d2 0x17e2265c2b70645) (w 0x94c16c44d38436 0x136e147837889b3 0x10b6216843d029d 0x49417b82810c9d)) (q (w 0xd4411a801f022a 0x49208ac361069e 0x10f61a8834f003e 0xeb226ec39106f1) (w 0x132417844df8722 0xe5432a83f48993 0x13a605982f489cf 0xf8a299c21b0481))) (q (q (w 0x12d41de454d87be 0xc9c22d454f8c4a 0x6242c083b504a6 0x14742578487022a) (w 0x160c312867501d2 0x45619180d70b12 0xb7404e82bf05f1 0xed629a807f01a2)) (q (w 0xa1419180d7022a 0x141417f84c90502 0x183c35384150666 0x161c2bd857d04d2) (w 0xd6432c8240822b 0x84c1da80d701d6 0xfbc1fa80d707c2 0x132414082850646)))) (q (q (q (w 0x117c20a86a7022a 0x15ec28286010c1e 0xd1208ac57d05fe 0x7a41d5435986ae) (w 0xeae16384d883d3 0x7d62bd82c703e9 0x137a08ac1150b0e 0x19441d543b5856e)) (q (w 0x12be16683ce88b7 0xfca26cc3050d81 0xa1417844df82f2 0xe643604505851e) (w 0xf222afc3050a3b 0x10c420445638d76 0x23408a45678492 0x2c610e80b0822b))) (q (q (w 0x13222b5c27b0541 0x5c40af457584e2 0x93419383408aef 0x137613984dc8aff) (w 0x17de0ca8199081d 0xd02224c1cf0891 0x9cc2fe45fb849a 0x184614283ac8c07)) (q (w 0xc5230ec2850541 0xab419f461f811e 0x6f622581bc8c47 0xdd2152c2590549) (w 0xb34274414b8296 0x13a635384b88897 0xb7231fc36507c5 0xb1c16c4645858e)))))))) (q (q (q (q (q (q (q (w 0x7d60fa857c8c93 0x15e2325c4590411 0x4560fa8115098a 0x45608a808d0b0d) (w 0x4520fac2ff0991 0xc2419144938926 0xc7c1c983ee8c9f 0xf841f7465187c2)) (q (w 0x4541ff85848cab 0xeac19383288cb3 0x19442c0858304a6 0x161c1d6835706c2) (w 0x193c04683990af6 0x196424985790afa 0x8222bcc659056e 0x19541d6457d882e))) (q (q (w 0xffc2c285818732 0x15e408a83090556 0xffc23b44938926 0x132414283ef07c2) (w 0xff42c48301011a 0x132223bc1150926 0x11dc04685798502 0x4541fe85890602)) (q (w 0x29417341158926 0x102421b815088ef 0x160e0cd859a8927 0x6722c2c0470ae5) (w 0x6762158447008a 0x111e05380a90819 0x162610f81d707d5 0x19460c5818d0811)))) (q (q (q (w 0x196610d84030a65 0x19760c5818d0205 0x11433bc2370a6d 0xb4122467b8ae6) (w 0xbdc03882f0848b 0xbc611383f280e3 0xb0616382c10755 0xeae175863905b1)) (q (w 0x1ae063806b0195 0xf2a063c1370251 0x163a094c1c307b6 0xc1417a4639808e) (w 0x1a0633a83428cff 0x3fa201c4030481 0x59432d406d80da 0xd5409b81248d0b))) (q (q (w 0x15dc1bc4125869e 0x43432d45778706 0xe141bf41138226 0x12cc1e0468984ca) (w 0x1a3e22281808783 0xd4234cc18f0a65 0x7e4343469d86c2 0x1a9614183228d0f)) (q (w 0x113c34382350b25 0xaac32746878622 0x1abe15583228d57 0x196a35dc3d90ac5) (w 0x72a01dc03b007a 0xa0c0ed8381041a 0x1cc1c983ef07e2 0xf61ec83cb0792))))) (q (q (q (q (w 0x8361bd82850705 0x170427c80450a8d 0x1140f4854a8703 0x7a61ff82a90336) (w 0x1394278829d09c1 0x19620f4c3ff03d2 0x7a427785c30336 0x14e20f4c3ff0c5a)) (q (w 0x7a42d084ed008a 0xc8c04e80d70702 0x1ae400d82f700be 0xa84090823706aa) (w 0x41c09e80fd02be 0x1cc10781cb0212 0x1af412e81248037 0x6a0f4c00302b6))) (q (q (w 0x72c084815f0306 0xda40f48073041e 0xa2c14282930722 0x83c0e58107051e) (w 0x6e1ab8073041a 0x6c1bc82750ac5 0xf2c1e4803d07c6 0xf602384f88037)) (q (w 0x15427241078b82 0x10c2774183808e 0x148a107c1830a76 0xa4e2d0853b0142) (w 0x16b42a380a10a55 0xaa61ff85f2853b 0xd426d82f70ac5 0x19a41fc43698072)))) (q (q (q (w 0x10fa277c21b0703 0x155a0a6c14d0816 0x19a6006800b000e 0x34003800b08d1) (w 0xebc14583b28d73 0x1afe19683548d7b 0x168226fc4df07dd 0xa3406546c7808e)) (q (w 0x13aa065c30b0646 0xf641f846398c72 0x1b2e19385968d93 0xfca1d1c3d10745) (w 0x1ae2366c3f1051e 0x10641f146cf82e2 0x6940d386b88833 0xe3c16d84ac8da3))) (q (q (w 0x12b618483f485b7 0x12a21d7c361075d 0xe641d644a987c2 0xdc2254c4a90512) (w 0x1b4e0a384d7093a 0x12a436ac2b70b01 0x1b5e0a383708953 0x4740e580090aed)) (q (w 0xf6c0ae86b9023e 0x1b6619683c9079e 0x1cc1e3836908d1 0x7a60f4846886d3) (w 0x7a416686870d21 0xf2c1ed86b9023e 0x83436c82bf06d2 0xe5c145853d065a)))))) (q (q (q (q (q (w 0x129c1c9854b07f6 0xf2a0f4c54704e6 0xd421b4c3c906d2 0x13741b483e103d2) (w 0x83412c824d065a 0xd941a841e9865a 0x97400282ce86d3 0x60a1e3c275072f)) (q (w 0xd94367405f80be 0xf1c359820d094e 0x60e1ed81e9065a 0x7c08e815d02bd) (w 0xcb435c836506a2 0x7c0e3846889bb 0x54c1f08351087a 0xf6c10684dd020a))) (q (q (w 0x4160c1832d079e 0x60e1e581c10035 0xf1c2bb443d865a 0xf2c03981cb0466) (w 0x6a1e3c32d0792 0xf2c21e83c7038a 0x4160f4832d020a 0x1ad435c81570419)) (q (w 0x71619681050382 0xf6c0e5815d0419 0x4140048003065a 0xcb40e2801b038a) (w 0x4cc09a805e8013 0xcc35c828b0a6a 0xce29d817102b6 0xca02fc32d0419)))) (q (q (q (w 0xd4401c84a703d2 0x17c0ab86b906ca 0x241e583db020a 0x1adc35c4009865a) (w 0xc0ad8157024a 0x17fc1968355026e 0x48423440038012 0xf241e5815f00e6)) (q (w 0xc08483db0252 0xce196800906aa 0x1cc02fc12308d1 0x4141f083ca820b) (w 0xcc35c81550006 0x17fc1968355026e 0x71c09241058012 0x17e1aa805f000a))) (q (q (w 0x55402f8105079d 0xc01986b902a6 0x17fc1968355026e 0xe196820d0012) (w 0x26193860709a1 0xce15882bd041d 0xb1c32284e90785 0x4161b386bc80bf)) (q (w 0x14ca091c39307e9 0xfec339412587fa 0x4ce00684708253 0x191209ac3fb0cdd) (w 0xc4c0b741378622 0x55606c831a82a7 0x5320abc31308b5 0xc5c12a414d81ea))))) (q (q (q (q (w 0x57618982c082b7 0x16220b7c3110755 0x3cc08941c587fa 0x25400280988227) (w 0x2661888648812b 0x1a620f4c3fd0cb1 0xff4269425587fa 0xc4e1fe84ee8583)) (q (w 0x16205fc317017d 0x1ac202cc407083a 0xd0a18dc5ff065a 0x9ec3384355864e) (w 0x7c1a680c68757 0x31e1298344803f 0xd362e182530bd5 0xdec1bc803902bd))) (q (q (w 0xd76263835c82bf 0xef21e3c22b07e5 0x340804407858e 0x3ea20ec0070016) (w 0xc84150443d801a 0xb9c1d183ea8643 0x183c3008279099a 0xe8e129853a85cf)) (q (w 0xe2a480030a89 0x116e006800701f9 0xf8a234c0a10a4d 0x1b1c276447187b2) (w 0x11a60558468898f 0x1f6047807d0a19 0x134e2c581470b31 0x137605280ab0a35)))) (q (q (q (w 0x168a274c0a30a41 0x13be284853900fe 0x1f4283807f0b21 0xdce13283728a67) (w 0xeca29ac68f07f1 0xfec2684589856a 0x60401586848c0f 0x192609e81808c8b)) (q (w 0x7aa32cc1910481 0x192c174466f836a 0x87e10f83c48c97 0x130a0a8c02b02a1) (w 0x5440c043c58bee 0x75c1e283d482a3 0x60400a811a83af 0xf1602a853c8237))) (q (q (w 0x46e20484330235 0x1c2339c49f06e1 0x8441ba468584f6 0x846229849b0412) (w 0xf8a347c0a90801 0x4741b4469186c2 0x16440fc850c86d3 0xe1c33986068b23)) (q (w 0x15f62be83f88c0f 0x17f234cc27306fd 0x37c28646a58d4a 0x1ac616783ce8a1b) (w 0xdb61f6836d05d1 0x100235cc28b0ad5 0x8a4213408b8116 0xb4c1eb46c7844e))))))) (q (q (q (q (q (q (w 0xf5e246810a85a7 0x77e0ed81df07e5 0xfca367c30d0a49 0x114c33346d987b2) (w 0x18f435e466788be 0x1542dd463d8b9a 0xd1c130835e8db7 0x11ec26543438686)) (q (w 0x1b761b083b486bf 0xaf4191829100c1 0x63c2e684f101d6 0x13c2030c1890322) (w 0x29c34742918086 0xa4236fc4090d1f 0x21404546e18566 0x16ec30184f08117))) (q (q (w 0xe02371c0550086 0xc2c3574381828e 0x1b9618583228d5f 0xb4e1df82d30785) (w 0x103c21884c30216 0x12420546e78812 0x4fc0c046e9809e 0x1bb603981ca8dd7)) (q (w 0x13c415e838f0761 0x6240c8818f0b9a 0x3ac15e83228ddf 0x1bce299853c8de3) (w 0x84c10c86cf0db1 0xfdc1ef80748d9f 0x32c146828b00d6 0x149418680e90dca)))) (q (q (q (w 0x1642035c2130432 0x8d42c840cb8466 0xfde11a853c851b 0x19c2146c28d0a79) (w 0x9ec2bb8383006a 0x15de0c882c0806b 0xe741d846f58b9a 0x51c10246f78576)) (q (w 0x81403384488df3 0x8cc2bd44498412 0xc9c1e146fb8b22 0x71c2af82ce8dfb) (w 0x157e1ec83cb0792 0xe32187c30f0db1 0x8c09d44238846 0x47c2c4835304ba))) (q (q (w 0x6442fc402386c6 0x60408684228277 0x134424e84430dae 0xc3c2e7832709ae) (w 0x85c10c82150a4a 0x15642e385f90426 0x168c0a383a107ca 0xc3e2af8590821b)) (q (w 0x12740d884230dad 0x173c19384d70702 0xf942ac85c7061e 0x62c0c685a30742) (w 0x8c213410d821a 0x63c1d784f10736 0xd842a685f90312 0xf7c36640238b22))))) (q (q (q (q (w 0x135c24e8374861f 0x12641a1439b864e 0x7261fe81c887bf 0x1b9224cc235089d) (w 0x16ec2acc2b301da 0x157e021805509e2 0x15ec2c882350789 0xf1612585bb0196)) (q (w 0x15ae36d86e10ad5 0x168c2e883c50de9 0x1aba1e2c0cb0af6 0x131422746cd81d2) (w 0x1b8611a86db8c5a 0x197a1e2c591078a 0xaf429283b105fa 0x13342e684f10abe))) (q (q (w 0x114c0c48191031e 0xff4055820903d2 0x15ec0a383f70436 0x16442d185c50196) (w 0x197e1e285cb0ba2 0xc0c30c80ed0521 0x82404e80a10a4a 0x109a148c14708a6)) (q (w 0x41419786b70dee 0x13c431e85cd067a 0x49412a81890322 0x86c2c8829108be) (w 0xf142e585a30ba2 0xc9c1c286d2820b 0x173415e863d0762 0x9540c4819109e2)))) (q (q (q (w 0xff42e781c9024a 0xf142e585a30ba2 0x72408283f68393 0x4162c8865f0df6) (w 0x184366868303d1 0x51c262844f0c56 0x8d431685d10b96 0xf1408280cb0af6)) (q (w 0x1972030c5910b46 0x71c25741058dd2 0x8cc371857a8393 0x7a62c882350a7a) (w 0x157c10482190a49 0x51c11a853d0156 0x114c2c880cb0af6 0x17140f485cb0b46))) (q (q (w 0x8d42b5853c83d3 0xf162c882330af6 0x1322148c6cf0521 0xc041fa838506e6) (w 0x172435a86c686e7 0x84405083270a4a 0xccc1b982130412 0x172c0a382910b9e)) (q (w 0x14f4119857b078a 0x126c0f48301046a 0x164403085a308a6 0x1494186812283d3) (w 0x48e12082130432 0xe3c1da83090ca9 0x1bbc09183ff0b9a 0x1842d182330af6)))))) (q (q (q (q (q (w 0x8c2e441238b22 0x9040c885cd021a 0x157c29e40238b96 0x8c10c806b0a4a) (w 0x32c2bd80610666 0x7a422f81230b46 0xcbc34885cc821b 0x1b3c12080230322)) (q (w 0x1842d1810d07b2 0x15ec0f4845f0246 0xd5c2bf40238196 0x120c1d682a30b92) (w 0x181402a80330b76 0x334055820908ae 0x172c2d183f7028e 0x1b142e7857b0b8a))) (q (q (w 0xffc2e685910732 0x193a086c0610246 0x10c01984f101da 0x86403585250a7a) (w 0x8c1ff85cd021a 0x1842d180cb0af6 0x1732019c1e908be 0xc0401183ff0daa)) (q (w 0x1642011c0610066 0x18b2019c0230932 0x8c0198235098a 0x143414640238b22) (w 0x1b92011c0230067 0x94c3304061856e 0x32e0f9840880d7 0x4360bc8173075d)))) (q (q (q (w 0x48e2cb83610b35 0x14020f4c36506a5 0x152a108c5330106 0x116a146c5c300aa) (w 0xe4c34c42918016 0xebe319813686e7 0xf160d281a70265 0x128a1fbc0550a8d)) (q (w 0x15429c44278802 0x6ac209444f8b42 0x16f4052852288a7 0xb040bf857c88af) (w 0x162a22dc0ab0436 0x78411544998156 0xd8c1d941e187de 0xece1fe845a86c7))) (q (q (w 0x104a09dc3ff0275 0x444063445b836e 0x126e02384fc818f 0x89e11482270cd1) (w 0x1222114c30707e9 0xc1e0058007001a 0x12be0db82c70785 0x2b605680af0815)) (q (w 0xa42057c3990905 0xd52278c13902d6 0x34358450d8222 0xfdc2e0400d8266) (w 0x16b40a385ec87ef 0x13f4022854a8a4b 0xa4c346453d8b86 0xe3c0af42938a16))))) (q (q (q (q (w 0x16c405585da8abf 0x13cc05584ec8ad7 0x17ba2bdc0d10086 0x10f22bfc5b1028e) (w 0x1062003c00b000e 0xc54293400b87b2 0x3f41c144198d2a 0x9d426d84c881fb)) (q (w 0x8460f18210887b 0xd72113c225044d 0xce4211435d866e 0x6b607b81ac8847) (w 0x1bda02fc31100bd 0x5c41484311834a 0xe8e1d1854289b7 0x14ba293c07f0d29))) (q (q (w 0xbf429045a3814a 0x36429545bb8b4a 0x15e419140d98a8e 0x14a405285d48af3) (w 0x600081bc8b7b 0x14542a385270a55 0x4520dec5cd0b5a 0x36428a45278466)) (q (w 0xa4e149853a81b3 0x171626e84690a7d 0xa822e4c1910301 0xb1c37e40398072) (w 0x198c0b6855e8b97 0xbce13882f28abf 0x11aa1e3c4df078d 0xa1426444df8726)))) (q (q (q (w 0x18ae06480ee8b9f 0xb220acc1590351 0x19f417b40b7816e 0x187424142c984fa) (w 0x84610886f28c5b 0x16c2018c031007d 0x39c28a403f8462 0x1b842c8463d89f2)) (q (w 0x135408046558d0e 0x7e428544d5865e 0xc5c331c58f0cbf 0x189a18bc6e10b22) (w 0xc5c32a831f01a6 0xd8435946698db6 0x4e40b581588cfb 0x4e61d8837b075a))) (q (q (w 0x195433482ff0645 0x5ae0fc851482b3 0x7e428c46558b36 0xc5a341c59f0cd3) (w 0x14820acc1590556 0x176a18bc50901c6 0x37c27f45a38b46 0x56422982e68d0f)) (q (w 0x56416042e7814a 0x114e144847a8583 0x149e0ac80550a4d 0x1a1a173c21d05cd) (w 0x564300468781b6 0x17e60ac85f88c03 0x1a1c28080e30a35 0x1a561fe85da8d0f))))))))) (q (q (q (q (q (q (q (q (w 0xaa208ec11d03d1 0x62432441e987fa 0xa0c147845306fe 0x17a4088859a8553) (w 0xc941ab868086ff 0xaa41bc83ad0882 0xaa6141828f0512 0x12b2220c15908c9)) (q (w 0x5640684453871e 0xb660ac82d881a3 0xb7a174c15905d1 0x56417042df82b2) (w 0xb760ac82dc85c3 0xa6a175c15905d5 0x564243429b82b2 0xfe60ac83f888cb))) (q (q (w 0x135a243c1590c49 0x56430744ad82b2 0x13460ac84d089af 0x1a82307c1590d51) (w 0x564058462582b2 0x4560ac81148163 0x11da189c1590625 0x564004447782b2)) (q (w 0x153e0ac854e8013 0x192a209c1590825 0x564303464982b2 0xdb60ac836c8c0f) (w 0x15da1c0c1590701 0x5641cd457782b2 0x14d60ac85348737 0xeca2bec1590af9)))) (q (q (q (w 0x56409d43b382b2 0x116e0ac845a8277 0x6f220cc1590831 0x5642bd41bd82b2) (w 0x18d60ac86348af7 0x4520acc1590d35 0x18741d8464b8466 0x1fc31a461d8562)) (q (w 0x1a0618485808c6b 0xadc34083fd0be9 0xe44348832e8beb 0x1a0e1fe86828d33) (w 0x2343418235041d 0x147420e83c5033e 0x1a6e35382de833f 0x68c1fe82370a79))) (q (q (w 0x67c0e086828d43 0xcbc1b386c30a3a 0x1a641d88483075a 0x67e1e683c9056e) (w 0x84629982110a6d 0xb621e6c3fd0ba1 0xca61a685eb0652 0x1b0c1ab83cd07fa)) (q (w 0x1a44192832f076a 0x17460cf82bf0a3a 0xac4164825901f5 0xd8433e8351069e) (w 0x6140f6812684b3 0x70c0758238824f 0x3ba0c2c1330352 0x1d406481c38462))))) (q (q (q (q (w 0x4240b981a50396 0x68c11b862a80eb 0x4cc0c281db03ba 0x9c010407580ea) (w 0x1d40e081ef078a 0xec41b380ff024e 0xa1c30882ef04ee 0x188c12d8073050a)) (q (w 0x30c01840218646 0xec414a805d02ea 0xc61fe854a804f 0xb7423e860b01a2) (w 0x4cc0e085910422 0x9c1ce83e306ce 0x8417b809d01a6 0xafc28e832301ae))) (q (q (w 0x67c1e5807304b2 0x8615b85d10ac6 0x1462013c3fd0b3d 0xff42f5407587fa) (w 0x13f4023808c8187 0x32630882a0811b 0x170c0d081a70119 0xe7415083fd0ab6)) (q (w 0xadc35e8611075a 0x841f083db0a3a 0x158c1ed800c8043 0x2361fe85c2801b) (w 0x17d2069c2370229 0xff424d40218042 0x4441544109822a 0x3411a832f004e)))) (q (q (q (w 0x45414681090622 0xd9c04683fd0d42 0x30c23d83ad0542 0x17d4141828f0906) (w 0xbfc010831d0042 0x8742d4400d8042 0x116423b40218a52 0x34418a84e8804f)) (q (w 0x42611781148187 0x2ba093c04701a5 0x8b42d740af856e 0x61632c864a82e7) (w 0x6020cfc0430c95 0x85c0b941818256 0x120c0bb802482e7 0x4c6098835c82ef))) (q (q (w 0x12b208dc1810235 0x11fc27d41a1899e 0x145c071852d01ce 0x7060a3860e834b) (w 0xbaa0e5c2c70881 0xebc34641dd8902 0x7be28c80df00fe 0x9661da83330d65)) (q (w 0x11e430486050bf5 0xd5c31d8137064e 0x9c42f786110d2a 0x1fc29e82a104e6) (w 0x1b9423f80e90a96 0x1d41e6800d0742 0x7ba03ac1e9056e 0xa8413886950146)))))) (q (q (q (q (q (w 0x7a415b83cd001a 0xfa0f7c0750a5e 0x7bc01880750b46 0x18540b7403f84e2) (w 0x9c434a82c7007e 0xadc1e6800d04ca 0x7a415b82a103d2 0xc9c1bc85ee807f)) (q (w 0x17ac19883570652 0x1a5424183ad058e 0x341db82ff051e 0xfc0f482b7079a) (w 0x6a411b80ee83df 0xa541b3817500ba 0xadc19183ad0762 0x7d434a405d83d2))) (q (q (w 0xe141c885ef017e 0x341db85eb00ba 0xfc0468075079a 0x96202ec1e903de) (w 0x341db805d06c2 0xe3202ec03f03d2 0x59c0158175884e 0x12740ad836f06ea)) (q (w 0xb2c24a848f0d4e 0xeb41ab83290682 0xe8400685ef064e 0x99404685b90ade) (w 0xa14241834d0bd6 0xf340f482b700ba 0x1bc409c415b807e 0x28c2d180310b62)))) (q (q (q (w 0x56c134869502ba 0xa0c24185eb0662 0x23402e8265050a 0xedc03a852f007e) (w 0x7a415b83cd001a 0xffc2f8400d87fa 0x8ac0ef83ca8063 0x3bc05c80b709aa)) (q (w 0x1b6426f80c5073e 0x132419184d907b2 0xc0417b80710556 0xef201fc271001a) (w 0x640ba405d88c2 0x2640a0814900f6 0x1a9c1b78375026e 0x1d625b84b9093e))) (q (q (w 0x34046c2830b01 0x1d402e40b78c82 0x16d42b483e5022a 0xfc202ec2c70bda) (w 0xef42d683d1044a 0x11d430584b3062a 0x3bc03f813708fa 0xc9c02e82370a8e)) (q (w 0x14542f68031058e 0x2dc2e685d90bd2 0x193c14280d70d82 0xfc00682830d86) (w 0xaac1ff864104ca 0x1d611281c280bb 0x14aa05bc3ff0b59 0x2940b740b987fe))))) (q (q (q (q (w 0xffc2ec40c5858e 0x5061ff85468273 0x5bc05c80ab0cf2 0x8c05b82c7018a) (w 0xf841a7824d00ea 0xfbc1fa83330062 0x2bc14281390d82 0xaac14183230d86)) (q (w 0xfc320826500ba 0xffc28a403f801a 0x28c314813880bb 0x173203ac00d013a) (w 0xb1c01840af87fe 0x131414281390d82 0x18c416e800d0642 0x1d406b868d084a))) (q (q (w 0x17403f80ed0172 0x2bc01f80eb0282 0x1d600683230b02 0x1d201fc2b3007d) (w 0xfe006803f0612 0x1d615b86810019 0x8441178315016d 0x128411981410c16)) (q (w 0x193c1b7823701ae 0x1aec1c2828b064a 0x3403a83090d82 0x89c1f940b785c6) (w 0x2bc0aa83150172 0x3403a830900ba 0x31611b81408173 0x2e603a80d70172)))) (q (q (q (w 0xf8405c86370645 0xc2401f83690d66 0xffc2f440b9801a 0x54033814c8293) (w 0x17c1ba820302ce 0x94c05f83470052 0x18142da85e9064e 0xbac2598479093e)) (q (w 0xb1c16e84750ae2 0x182c05c83ff04ce 0xccc0bd82dd08fa 0x2dc01882c706d6) (w 0x17e03a80af04ce 0x2bc02f807f0189 0xc8a02fc07500ba 0xf4033c0eb0572))) (q (q (w 0xffc02a8141016f 0x45400680750612 0xc2405b405f80be 0xffc0698075001a) (w 0xb7431980d0816f 0x141417b82bf013a 0xd3c0a440b9850a 0x12cc1de8327017f)) (q (w 0xb74002847504ba 0xc401f82bf05a2 0xf441b586c10666 0x37c05c83ef07c2) (w 0x2dc0a0805d00fe 0xc2402f8139015e 0x2fa002c075001a 0x27431a824d04a6))))))) (q (q (q (q (q (q (w 0xccc1f0800505f2 0x37c05c86c107de 0x2bc05b814100fe 0x4e41b5830900ba) (w 0x16006807500be 0xfe01f83ff0b81 0x182c117847f0379 0x11423e811509f2)) (q (w 0x1fc06f813700aa 0xf408a405f819a 0x17c0a0823700ce 0x1b0401882690272) (w 0x2bc1ff85ed0726 0x14006830900ba 0x7aa002c075007e 0xb1c170400d836e))) (q (q (w 0x106406185a48063 0xfe1408378807b 0xb8202ec2fd05cd 0xf04256405f8d4e) (w 0x2be15a83b080eb 0x42205bc00509ad 0x127c26840b980aa 0xfec300869e817f)) (q (w 0xabc19f40c3870e 0x34623984d6818b 0xfb2084c2310421 0x50c32d41398342) (w 0x1894104802b0026 0x54a0a0c4ad08aa 0x142fc40d181a2 0x135a0a6c2190293)))) (q (q (q (w 0x4e20a9c2530d36 0x1425641398436 0x2fe05f837482ab 0x5820adc1b70c1d) (w 0x61c01c817106ee 0x57600285348073 0x5862ce81f90a2d 0x8cc0b04167846a)) (q (w 0xfa416a83d482c3 0x1804266821b0272 0xfd40b6837a8273 0x32e34780ca82db) (w 0xa84151801f0071 0x8cc0d18589015e 0x854204401f856a 0xe6067808b040e))) (q (q (w 0x6b401c80cb0c49 0xe600283f9082e 0x85c0fb804b00a2 0x14300845f0482) (w 0x32e0c88128815f 0x2da018c2530061 0x8bc34541298d36 0x5c6357858e82df)) (q (w 0x13b2098c2630261 0xf6c3484175833e 0x67e15b8024830f 0xf220d0c24d05bd) (w 0xffc32c41a387b2 0x6b614785ce8353 0x6120dec0f50859 0x14120418587fe))))) (q (q (q (q (w 0xfcc14786c88387 0x7be14582a083d3 0xfc1d884f10759 0x1b0201fc20d0722) (w 0x13920bcc6d902f2 0x16c20fac5470336 0x80e32185210446 0xb62111c3dd05e1)) (q (w 0x136c1c1422584a6 0xacc352422786f2 0x96614484668457 0xb742cb80830a21) (w 0xf6c0c14225844a 0x19ac2fc4183844e 0x7140b48408844f 0x716120812d07da))) (q (q (w 0x81401781630379 0x7d42fc4241840e 0x96e267815483eb 0x148212cc36104b1) (w 0x11a42d280a309ba 0x97610c85228147 0x13ca131c1470af9 0x12642c9427781c2)) (q (w 0x7d600281f4850f 0x1022146c1910751 0x7cc0fb86510dd6 0xa56044866e851f) (w 0x14d20b6c39502d9 0x86c0a3838103ca 0x16ac19385a88553 0xace3658598855f)))) (q (q (q (w 0xee215ac1470c19 0x2ac17542c9871e 0x101c2e342d1858e 0xcec19a85d30bc6) (w 0x9de13b853e85bf 0x1a320f4c3d903d1 0x6340c581fb0dbe 0x16d42f085690a8e)) (q (w 0xb8609d85f90a2a 0x1054051847f0af5 0x28e00280b70c4a 0x14642a5856b0d19) (w 0xb840c4861c85c7 0x1054008821b024a 0x141fc8463016e 0x1a8c158808c85cf))) (q (q (w 0xa841418420811b 0xb84141c2ab0426 0x105417382e3011a 0x8c0028011016e) (w 0x14e2008c233022a 0x45400884ef0146 0x1abc34340118466 0x8d4008808d81ae)) (q (w 0x502008c22d098a 0x1940f385950b1a 0x18940cb81cf01ea 0x86c160857d0826) (w 0x107434e40a387fa 0x130c09c4007800e 0xbfc26541398bee 0x62c0b985f885c3)))))) (q (q (q (q (q (w 0x18020b9c0050b0e 0x11fc29642e3800a 0x100403c8625013e 0x5cc024804f0812) (w 0x7f40fc81fb0b3a 0x59c2a4804309f6 0x142b685b70bc6 0x5842c38517034a)) (q (w 0x6cc16283c280f3 0x128c25284010876 0x4bc1d2838d0846 0x984016801702d2) (w 0x134430283550a6a 0xc9c05f84ad0966 0x66c07082c0813f 0x58635f8078825f))) (q (q (w 0xd7a0b3c1e900f1 0xf3c03c41698562 0xafc19283bb02e7 0x6ce30d8078834b) (w 0x17e20f4c1370b21 0x142d6861301b2 0x139406f84e084c3 0x39c0708500858b)) (q (w 0x2ac12842c5858a 0x6dc0f9824084a3 0xedc0e642e7825a 0xbae1e58078839b) (w 0x1e2178c3c900f1 0xedc1994311865a 0xc861ec8078863b 0xea2166c2cd00f1)))) (q (q (q (w 0x141f64329800a 0xcce00283a6865b 0xfaa19fc00507d1 0x71c03c4341800a) (w 0xcc61db8330838f 0x1e21a6c6c100f1 0x17fc03c434f8852 0xd5600283f886a3)) (q (w 0x13421aec005090d 0x14312435f800a 0x2c600280b086cf 0x13221b7c4a700f1) (w 0x158c03c4375876e 0x9a61db826886f7 0x1e20abc00502ad 0x6c03c43838896))) (q (q (w 0x2600280088037 0x1e21c6c0050a9d 0xc6c03c4391886a 0xe5636480788637) (w 0x104a1cec47100f1 0x141b6439f800a 0xe06002838086db 0xe6a1d3c6d900f1)) (q (w 0x142be439b800a 0xeb6002845a8753 0x10f2005c00b00f1 0x72403c43af876e) (w 0x56600281588393 0x1720d6c3b70359 0x72a02ec079000a 0x68c03c41cb800a))))) (q (q (q (q (w 0xec628e80788347 0x5020adc00502b5 0x140a94141800a 0x2fe00280be82a7) (w 0x3421dcc3b70ae9 0x61c03c40d1800a 0xeee1db8578830f 0x1e203ac00500e9)) (q (w 0x88c03c417982f2 0x89e00282268447 0x7120e0c0050381 0x60c03c41c5800a) (w 0x60e002826280f3 0xa32131c3b705bd 0x14154428d800a 0x4e600281388553))) (q (q (w 0x27a16fc0050805 0x184c2d64005800a 0x8741b68208813f 0xcaa10ec0a505fa) (w 0xc9c3394027804e 0x242d4432b86be 0x193436b436d8b56 0x1d21dbc5430a8a)) (q (w 0x105c0d886f903b2 0x4c419941d986aa 0x14342c541318652 0xb4a194c5ab0b52) (w 0x6dc0e043bd897e 0x72e05281ca8783 0xe641fa810d03c1 0x7861098148821b)))) (q (q (q (w 0xe6613a830506e9 0x4da1e2c0e30a0d 0x164c05b86a70212 0xec06041098b22) (w 0x2940fd81fd0136 0x1654084858b0432 0xb8c20f858d0aa2 0x147c04c8019078a)) (q (w 0x1a9c09b850700f6 0x662c88593016e 0xbec09d86f10b35 0x162a01dc1cb0432) (w 0x45401d807b8462 0x84400c84eb046e 0x2dc3538137078a 0x6628f85930b22))) (q (q (w 0x13ac24185830385 0xfd407582250426 0x9c40d682110b1e 0xbbc140861901ae) (w 0x117c00c830106ea 0x164405b86a705c6 0xd4c09082268077 0x84c1f0810d0aa6)) (q (w 0x185c07580b5044a 0x163c1fa83ef01ae 0x9c40d6862f0422 0xdc12680b70d4e) (w 0x164416b803b05ea 0xde00c830106ea 0x84c275805b0385 0xfd406b80eb0536)))))))) (q (q (q (q (q (q (q (w 0x6b431782110b1e 0xdc16c82bf04e2 0x2dc22f84730d4e 0xdd4132859105c6) (w 0x165a01bc0190602 0x54c1f081290962 0xe642c783ef063a 0xdd401b8271035a)) (q (w 0x662c880190602 0x166c0a681fb0bed 0x11b430b84830b16 0x54c12785370b2e) (w 0xa0404e858f06ce 0xdd417a81ad0772 0x4a42c685510b2a 0x38c16e82c3057e))) (q (q (w 0x4dc2c982ff0a0e 0x147c2c880b70d4e 0xacc08b8342806f 0x9421984970b2e) (w 0x166c204842b056e 0x65c0c7819303f6 0x13ac23281890336 0xbfc134806701c6)) (q (w 0x19d428f85510b2a 0x2c403d403b86ba 0x844040803b0b26 0x133428f80370a0e) (w 0x105c05b827905c6 0x164400c859f06aa 0x274179858e8033 0x11fc27580dd008a)))) (q (q (q (w 0x4dc16e8593057e 0x141c05b84150d4e 0x642c885330616 0x18c41ae40378a6e) (w 0x19c09384ea8077 0x3a419182ab0b1e 0x1b9202dc0370032 0xdc074805b0512)) (q (w 0x38c28f40198032 0x161201bc47f0a0e 0x39c283405b846e 0x15ca01bc03709d6) (w 0x11c33d407b8cee 0x2062c7847f09d6 0x11fc275805b02e1 0x189c2c9405b81d2))) (q (q (w 0x14da04cc09d0156 0x11fc275805b025e 0x7841d3409b8b36 0x66c04d859f061a) (w 0x13ac00c858b006e 0x166204dc59b08fe 0x2642cf80a30496 0xac4372831f0762)) (q (w 0x11fc275809b0102 0x6402d8537006e 0x14dc23f816f0b16 0x7941df405b80b6) (w 0x2660fc85108103 0x7aa04dc235006d 0x85c37340c1821e 0x17e02f80b681bb))))) (q (q (q (q (w 0xcaa084c25b0269 0x18c416e410d870e 0x2ac0ee411786ba 0x45c0114121862a) (w 0x25415f8077045a 0x176c09085b0812b 0x7403780968243 0x7604a82350556)) (q (w 0x4240a482d503ad 0xb9c092406f8186 0x59424940958436 0x9ec35c8378812f) (w 0xd7431882d88187 0x4262d982470486 0xd4418883e10035 0x4d6188820c824f))) (q (q (w 0xc440f683e105d5 0x49e093835102c2 0xe5c17883e10635 0x9cc093c1270622) (w 0x7bc093413786de 0x49e09a813706ee 0x2f617b80710179 0x424029804d0801)) (q (w 0xfc16482da80a7 0x9840bf83a8807f 0x27409ac09f0b5a 0x45405980b50176) (w 0xd9c0f3839e826f 0x166c04f85ad02c3 0x2ec04e81370466 0x2d405980d90a8e)))) (q (q (q (w 0x70c0968448813f 0xbe2059c463082e 0xbb433840b5813e 0x57204fc09f0c4e) (w 0x2d205dc109020a 0x149c2e0409f813e 0x27e32a8547013e 0x27a05ac0d701a9)) (q (w 0x35632a809f846a 0x56206cc2350ca9 0x8b42d685cd00fe 0x151c06f80d50bb2) (w 0x14540b5859b01b2 0xe441a5839c81ab 0x9ba005c1f10016 0x42420540d98212))) (q (q (w 0x416084840c81bf 0x101209bc1090801 0x42422341598212 0x44e084811282df) (w 0x1ba20b8c1090c89 0x424045417f8212 0x64e084868e8117 0x502056c1090159)) (q (w 0x42401c41418212 0x2be08480ae8073 0x202cc10900b1 0x42400240018212) (w 0x7e117801e800b 0x1902084c0a10751 0x1a1407e419784fa 0x1c40cb8101032e)))))) (q (q (q (q (q (w 0x3f614e813480e3 0x81a09ac26b0295 0x70a017c205005e 0xac0de414b8cce) (w 0x106020808a835b 0x8120dec27b00e1 0x6dc1aa8417047a 0x16002832a8387)) (q (w 0xda0d3c1a706c5 0x39c27641cb83f2 0x75e2e283ac81cf 0x36e29080db0a71) (w 0x4520eec23d0759 0x8cc01b401f803e 0x1440b74037822a 0x5400b800882df))) (q (q (w 0x606096818083c3 0x69208ec11d0229 0x44403581eb0356 0x6ae10b811a834b) (w 0x46608c80df0871 0x7b60db82c70b49 0x320f7c23b05cd 0x27c244400d811e)) (q (w 0xb8c22f8094813f 0x16c204ac15508aa 0x81e2ed859f0c3e 0x1ba112c5770129) (w 0x16642cd806f8436 0x8be2ca85510b16 0x1232059c18b0165 0x1132082c249020a)))) (q (q (q (w 0x74403281bf02fe 0xd5405982c0837f 0x182c020831483a3 0x6dc20486e70976) (w 0x52c10b821503ee 0x106055833d0336 0x52e19b83390665 0x10fa08dc1470235)) (q (w 0xe20a7c14f01be 0x6540cc804b00a2 0x2741d540af815e 0xbfc1528070832b) (w 0x17242b4419b84f6 0x5bc1b3423381e6 0x1542bb85c282df 0xeea11bc0cd07ee))) (q (q (w 0x86c05942438602 0x17842f985250582 0x502059c3550b5a 0x422123c1cf00ca) (w 0x21c12241098432 0x44a043c01305a2 0x158408d42458376 0x102208dc5e70bba)) (q (w 0xe2c1b8424f8326 0x44c05d41438286 0x4c01680de8177 0x8040ff8367017e) (w 0x40c26182d30376 0x12d410a8217081e 0xafc33f402d86ba 0x6b60d68108817f))))) (q (q (q (q (w 0x5020dec3030379 0xd9c1cf80650362 0x33e067815280cb 0x50619d8339067d) (w 0xcb2100c1950631 0x1a12dc2e90d12 0xd840bb81a70a9a 0x29c08940078576)) (q (w 0xe3c1a641778152 0x4940c4819e834f 0x9862af8452833f 0x9ae2ef80950bdd) (w 0xfba137c3130bd5 0xf0c1e882bf0a0a 0x181c2b74273877e 0x9f607a80f90aca))) (q (q (w 0x46609580f30231 0x7aa095c47f041d 0x29e0db80a70232 0x1b600e806d02e5) (w 0x2dc353808f0341 0xb1c17e80268233 0x9e2ec852b0be6 0x53a03ac3d100e9)) (q (w 0x21407a802b02ca 0x21600983ad02b6 0xd9a07cc0f90209 0x4160e08183037e) (w 0x362002c10d0009 0x6e40d7800504ae 0xca40f5836d06b6 0x16a42aa85a70222)))) (q (q (q (w 0x19d420885ab0b16 0xc42d0400586ba 0xc601d85a90b4a 0xee02b81590835) (w 0x15e25780ad0915 0x16f4104813d04b5 0x862ea85a90042 0x6c40ec82e50415)) (q (w 0x17a086c355082e 0xa5407c8091034a 0x444129806b009a 0x19d41aa845106d6) (w 0xc14038404d86ba 0x42e08583c2829f 0x5661c886ed0345 0x13f4271821d09e5))) (q (q (w 0x16940ab85a082b7 0x65c13880bc82af 0x5ce0bd8238817b 0xd20afc17b02bd) (w 0x5ec130403582f6 0x4561b481148343 0xc420bdc17b044d 0x37a0d2c325095e)) (q (w 0x92433040df8122 0x3d40488170835f 0x44430681eb052a 0x6c60f1817282e3) (w 0x16a4306802b012d 0x1584373402b8aaa 0xac0db821702e2 0x64409d81f703aa))))))) (q (q (q (q (q (q (w 0x12d41aa8451088a 0xcd41df409786ba 0xcc434b41718676 0x17c04e80be837f) (w 0x182c04783190062 0x16a42d0825306aa 0xc406985388063 0xc60f18591037e)) (q (w 0xc6400a80f3049d 0x85c280805f801a 0x7e40f981ef0292 0xd5420b84510c16) (w 0xd7425a81b702e2 0xc406980bf83ee 0xc61b581e30b22 0x94c14d826508dd))) (q (q (w 0x1aac01985a90b42 0x3ce06b864f054e 0xb140e0c47f0d0d 0xc40f7c0d303b3) (w 0x82619084de8063 0x7cc01540318062 0x16b40c8813b03ee 0xae1aa84450b4e)) (q (w 0x5c40f180970b21 0x6dc0b5835d096a 0xc41f2836b0056 0x2dc23980f2812f) (w 0x4da079c0970662 0x44414a81eb0026 0x3d409f86e70812 0x7dc0f9802f040a)))) (q (q (q (w 0x6dc0b88033047a 0xdac04b80f30027 0xd5420b845107ca 0x824018835d096a) (w 0x151c2bb854a8063 0x3ce2bb8668812f 0xd5420b84510025 0x2d2009c35d096a)) (q (w 0xb2c085407780ee 0x103c2048137091a 0x42e0fc8508816b 0x152c2b5808506cd) (w 0xd7425a8171012a 0xdac0618085836e 0x82e08583310062 0x8762f980af0b85))) (q (q (w 0x5c404a854b0ade 0x6dc105835d096a 0x34c018836b0216 0x38423f84ec8417) (w 0x77206dc53901b6 0x1b92070c54b0ad6 0x75c09e822786fa 0x9a4070821b0626)) (q (w 0xcc401880db036e 0x34c105823981ae 0x24401781368417 0x92614781eb052a) (w 0x15a41bf85910436 0x11140f180f30be6 0x5c41aa841708a2 0xd7425a802b036e))))) (q (q (q (q (w 0x93e105803106d6 0x44428842398472 0x27403b81eb03f2 0x6dc009821b075a) (w 0x114412782390216 0x82e1b5820b06aa 0x78c2a582010b21 0x582100c3550c16)) (q (w 0x81c2c84195832a 0x182c0f180310a96 0x5c1a2420786aa 0x2bc02c83a50b7e) (w 0xd7433a812f0272 0x7cc26681410582 0x86c17181610152 0x5bc07c83de80b3))) (q (q (w 0x1642f485c100a2 0xd7433a81610152 0x6d40f381e501ee 0xd5420b81f30482) (w 0x13340a082c1025a 0x1762028c21b05c6 0x65202cc5770766 0x42c01882010436)) (q (w 0x15bc2f2821c815f 0xc41b580af00a2 0x1402028c10b0416 0x14602880af83f2) (w 0x7e40b080ab0a1d 0x14408582070436 0x1460f18173015e 0x5ec07cc0eb0455)))) (q (q (q (w 0x1642097c6cd0406 0x78c2f585c3009a 0x15dc0b5413981a6 0xac097813902d7) (w 0xc41b5805101a6 0x1342e1402b8416 0x5c0d740318bd6 0x514147803b0862)) (q (w 0xa5411f860d01ea 0x114422280330222 0x3341ae867506aa 0x5e019836b009a) (w 0x34c263847f062d 0xee01586c303b2 0x13400b80e50a45 0x13428840178066))) (q (q (w 0xec0e5804d8a16 0x78c36181d901a6 0xae105802b0066 0xee30f862104a1) (w 0x197c028c24b0055 0x17ac0478152819b 0x14c14740e58a96 0x17ac0888295025f)) (q (w 0x7aa09cc5c30ade 0x5f432e829501be 0xb040f980f5028a 0x6dc0b881390626) (w 0x12d41aa8451088a 0x1ac2d040df86ba 0x254334406b8b52 0x42c0db8171007e)))))) (q (q (q (q (q (w 0xcc41b5835d096a 0x37c2c840958056 0xcc401581a103c6 0x25602880950216) (w 0xc6206fc309034d 0x34c29c8591019e 0x182c2d085a903c6 0xed2067c05106aa)) (q (w 0x33c2c880c706ae 0x16a42d0835d0cea 0x31e0f1802b00a2 0x79c067c1530a21) (w 0x50409681f30482 0x3940fc821b0582 0x133406f836b019a 0x16441aa841705c6))) (q (q (w 0x25406981e3018e 0x7e402640cd8056 0x25406380cd0b22 0x36a026c05103c6) (w 0x75a04ac04d01a6 0xfc04a820301a6 0x13406b833105c2 0x13406b80610056)) (q (w 0x55c2d440958056 0x1dc08881ea818f 0xd5422881d70b7a 0x1841d6809d036e) (w 0x25406386690436 0xcc0288331007e 0xac02680d705c2 0xd041e8801a807f)))) (q (q (q (w 0xcc03585b1064a 0x132c17d80df0406 0xd7433a82e3099a 0x78c030868701a6) (w 0xfc015804d01ae 0x50400b401b80a2 0x9e400d80310042 0xd5405b84cd082e)) (q (w 0x1a1c17d80d305c6 0x37c03084cb0406 0x35c01982e1007e 0x5e0158051009a) (w 0x30200dc2ff00e1 0x4fc05a40218122 0xc61b286b28057 0x12d41df81ed0719))) (q (q (w 0x454148403f86ba 0xc24106815f0cca 0xc240b6404d8726 0xe4c332404d809a) (w 0xc9401f859080a3 0xe4c1f783d104d2 0x78c00b804d0612 0x23c1638120807f)) (q (w 0x372026c54b0bb6 0x1ae09d81f703e6 0x6dc0b8856f0be6 0xbc07a802a80e3) (w 0x8f40f981f7040a 0x105c25a802102e2 0xcc1aa835d08a2 0x117c0cf402b836e))))) (q (q (q (q (w 0xf9c040402f85c6 0x12d421b813102a2 0xd7420484ab088a 0x7cc0fb82e306aa) (w 0x16b42d881910276 0xcf41b585550b4e 0x13f203bc03f002e 0x13402082650bfa)) (q (w 0x17942f985db0a96 0x164401f836b0ade 0x42c0f180170336 0x140401d850e8083) (w 0x66c2c8804103f2 0x42c0db81e3002e 0x9a020c0d30077 0xec36682030276))) (q (q (w 0xfc020810b036e 0x78c00b819b0b22 0x36c3668316804f 0x23401580d28077) (w 0xcf41b580270076 0x9e00b86dd002e 0x16ec01e808b0389 0x114276847f0406)) (q (w 0x117c266860b0096 0x168429c82e306aa 0xfc2aa85a70b62 0xfc1b58085004e) (w 0x9e0f1817304d2 0xf5c03b404181a6 0x10409d8221043e 0x169c2d685b103ee)))) (w 0x5c19e836b0aaa 0x41807e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,143617366974359995321851920390),(1,1040418382992457758),(2,38884584291486334148847883814657450006),(3,139104396042385),(4,517972787932479526),(5,9335133465824862584946),(6,93695994163116321102151711),(7,657604719695413264),(8,13893034119),(9,37480943636604457398427681),(11,129208052826167),(12,12214755382),(13,1058466322848497798),(14,14161666199),(15,132505043869742),(16,11437373169107428827143),(17,1523798),(18,132506654998704),(19,8670807471043316736032),(21,34760528483063816473927713),(22,168799163815690331263025957999762150260767),(23,1085494512178389024),(24,127008761299113),(25,704545),(26,8670987648569691291695),(27,3624255521),(28,16616546745664767841152858179516841990),(29,113811936198689),(30,86446239720617418101612566),(31,1139539910824190007),(32,72544219984325150473904160),(40,139103993299125),(41,1751943688910815250),(43,503637012845616319352831089184252593659910),(44,72543592520276280015585311),(45,12215099446),(46,563012631691485213),(47,3457004807909685036328169793717562286308327455),(48,16174547101),(50,19109822904841900322993826641530314778),(51,14765252753),(53,33798608166028105161355130081367771127682250850336),(54,8338860649461973041266),(55,309519468376650186454288580640),(56,503659778592941499542463048040747549188128),(58,134697892593714),(60,1058470170803372146),(61,100059182383134),(62,3691241495),(67,57491443557272826046170042417633550359),(70,13892829217),(75,76171181784478198463201310),(76,15435874359),(77,10670751777),(79,8855423544313554976880),(81,450647957179610338971116322833),(83,421969244703354975981790823339307602886662),(86,14942272559708702466054),(87,10603651102),(88,940939013525403965817992208413),(89,5111761502068101079089819372871712),(91,428),(92,12550004767),(93,17115838815451127618241579473118052362),(94,8117553794562533867676),(95,391223812942595676690186616864),(97,129207784661199),(98,14698537105),(100,132506722107599),(101,13577366650333239574575),(103,1035875748352819222),(104,3948067152569081397327),(105,1302574),(106,16107331696),(108,264949393471234821048244518918),(109,102265185058849),(111,139104396075122),(112,5111707018198229714351691856797729),(115,837748699420696601),(120,80273610948643),(121,9297667952346791272480),(124,13892837521),(125,91819019944070),(126,8855274911783164182575),(127,98416089710726),(128,124804368777350),(129,14905419600110310195234),(130,2312459631818345799072432349503514),(131,1080977169931173935),(132,32438411845661),(133,12482723895),(134,284758551158957378383563317290),(137,255045873156951779398740230154),(139,5839142934),(140,109407245885471),(141,50183103494211076549632043348065116204),(142,127006881947694),(145,1049438776252481590),(146,1441220604195110944),(147,129208120197234),(148,5839044630),(149,113260302147631),(151,6125535312189123445000494219804690),(152,911158025053400111273719726114),(153,98968060395688),(154,13355924648407215857675),(155,1751918947952836614),(157,62126433886240),(160,208915598712892),(161,13356005718149585920045),(164,4026925088),(165,202317723639856),(166,32438814507037),(167,9335110967619881615494),(169,56630687948822),(170,416),(172,9335070417079615520882),(173,63145348291008882482235112238170464272),(174,26391433527334),(176,2213875031461878554650),(179,16980082802),(180,132505044123808),(181,8855000137773290479648),(184,203417369485362),(185,102266796490799),(186,837770145669005343),(187,2089335795017553642114367187312667),(188,139102986281074),(189,1080943079433035808),(191,1823983689890258962),(192,166029410254889),(193,481918149437284378),(194,1441252493656293408),(195,132506654777458),(201,14351832620417824284678),(203,14698537099),(206,18611220377559431438428876180721778719),(209,139103389237362),(210,916146661986501892092209881143),(212,1441214007192444960),(213,411078048925831928424744229995170410872866),(214,2150183023828508648882609380909085),(216,102265185034287),(217,139102315233394),(222,1058466322848129158),(223,1139539913777733747),(224,10604388385),(225,517946396431958049),(227,100617327632498),(228,1017933924591100018),(230,837768498751094899),(232,2535583481010775235092725908193312),(235,65892287042749350055206967),(236,1294369),(238,517946396431884314),(239,139102986346675),(240,63229100089351),(244,1540331135837102102),(247,376865),(250,8855148803290573307934),(257,138550948626493),(260,16980467826),(263,113260302041135),(264,12215107607),(273,1139531664151781490),(274,309519770608100586511955058720),(275,1058470168655823005),(276,1139540462795194525),(279,594281947880438507037562159136),(281,1360219032015683619),(283,76171182000650980576985119),(289,139102919065715),(290,19109741775203183226652356906829799434),(291,145657469609199642369751622630723811491863),(292,3501638996484675094176444622394032837978538018),(293,16175161551),(298,11806479189566281744401),(300,16175128797),(302,927827290380279867),(305,203424281813093),(308,15772377203),(309,623992506203507665308861448224),(311,9298194897142962077738),(313,111834973357766817956511794),(315,981871589849776161),(316,3514715),(318,138554169499683),(321,16980238397),(323,8043618185727237677083),(326,1657386792527724591),(329,708163969013848120573620240416),(330,11437373171306787553299),(340,4612167936026800947247),(343,8634112156672665083962),(346,91277847448039477437923375),(352,68723436552224),(354,10604380193),(358,120410684416114),(361,112443752373284640605503538),(367,2213875027614258954266),(368,16175030432),(369,413),(373,134155586650226),(387,1080962878159519856),(391,16980082869),(392,129208120270962),(393,68723436568618),(395,102265050841121),(396,10551929453568162258970),(400,16980549746),(404,7261682063565781206096727329161263),(405,517973337956999210),(407,15705358563),(408,15436898419),(422,139104060407922),(423,115461003321458),(426,432),(428,1612416766616059942),(430,420),(431,424),(435,17594266632214),(441,139103993192618),(445,134155586977906),(448,481918149437308975),(449,990912325082046578),(454,63779392733266),(456,139103388975218),(458,139104060145778),(461,517972787932512298),(462,16980443250),(463,32989308665882),(465,8486430102296889712670),(467,139102986403954),(471,129207784661107),(475,7342811701979354568379362254905374),(478,120906233110587044828446770),(480,4243233054552609906714),(483,9335151500564874297500),(507,1080977170870698031),(516,14315123789751604543522),(522,3514655),(523,3547451),(526,124806650757288),(535,14794739135668052885538),(545,3481903),(546,3547439),(551,927843788423381039),(552,3547447),(555,8043708243427744768027),(558,80273610948709),(565,16980541676),(575,1286289),(578,1035908187906162790),(580,1080944184179867760),(584,1053922586415644778),(590,3416427),(596,2072817),(601,3416435),(602,3449203),(613,16175038624),(617,8633913996085943459883),(627,1139539913106604205),(665,12214067223),(683,837749804301860922),(684,13892821137),(691,282282369181081190045405478946),(693,9298140900131283918875),(696,3416411),(699,563012079788089376),(703,9298212957725321977899),(712,1491030),(740,1360149213027319846),(741,111829881547431942942285874),(766,13893189777),(769,15772278929),(770,3481959),(772,1695942),(773,3547423),(776,132506722107595),(785,16175030479),(790,132506654998735),(796,927841588460568623),(798,131951059927073),(799,16376455337),(803,1035930179346415677),(804,27808651491857247890653210),(805,1499182),(806,8633787858466026315806),(807,16980246688),(808,14315123789751940145186),(809,3481969),(811,8486484158686758821927),(816,13208332681418425950255),(817,13825917006),(820,16912449591),(822,131951059410991),(826,3449191),(835,10604478497),(841,13356005721448725102666),(851,3514711),(853,16980238496),(854,16174932166),(862,16175136944),(870,13892837533),(872,8892141388778314014750),(878,16175161575),(882,13959954589),(883,503638508409663170661393010583121042931746),(888,132505916399761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xd7425a816b00e1 0xdac013804101a6 0x1b7401f8017067a 0x11fc13b4027802e) (w 0x4f40eb8227034a 0x38418984b50436 0x6dc06b801706ba 0x9c01980db04d2)) (q (w 0x39c284403f807e 0xfa020c31708fe 0xdac020802b01a6 0x9e0138017067a) (w 0x30c018827500f1 0x9c00b8311024e 0xc9c0a182d2802f 0x29c0f984bd0072))) (q (q (w 0x23c18c81930152 0x12741aa84510c16 0x12d40db817102aa 0x2fc2c8402786ba) (w 0x262015c0d303c6 0x7e42894031864e 0xc0413980310073 0x6dc00b835d096a)) (q (w 0x17c2c840318216 0x7e40a183d30a02 0x114430581e30cd2 0x5c40aa849d06aa) (w 0x6dc1ae84b5077e 0x9ac04c832703ee 0x34c08580170062 0x9e0f080268063)))) (q (q (q (w 0x42a01fc5cb0b21 0x9c2c8402b8056 0x157429f81e303ee 0x34c04c802b007e) (w 0xc41ae84b503c6 0x9e0f7810b036e 0x36421781b90779 0x7cc2e4816503c2)) (q (w 0x16b4088835b0352 0x16a415783290b56 0x117c0f185550b4e 0x19d41aa844505c6) (w 0x9c00b835d096a 0x7e400b85128057 0xe0411d82b48063 0x8a432b403f836e))) (q (q (w 0x40c0878385015a 0x6440fb85c90262 0x85c01f85e90c8e 0xe041198213042a) (w 0x5c401881470782 0x12ac0f1802b036e 0x12d41aa844505c6 0xae1f2802706ba)) (q (w 0x3641e181d30719 0x24404485c905ae 0x14088866106b6 0xabc19485ab0b5a) (w 0x11140f185a70b52 0xd7425a867506aa 0x9a002c027002e 0xcc00283e50026))))) (q (q (q (q (w 0x51c0e140138056 0xcc00280130083 0x1682002c0270056 0x99414c82a7053e) (w 0x198434980cb049a 0xabc2d585ad0b62 0x19d417184ab0b52 0x5c0aa849d06ba)) (q (w 0x17b2009c005004e 0x14013801701e6 0xfc137402b8026 0xca01fc1b7028e) (w 0xac10d81110492 0xfc2b285ef0bce 0x1400981b702e2 0x114420b84b5004e))) (q (q (w 0x5c1aa835d088a 0x2a400a80a6800b 0x1404006808f0632 0x114430581e30b22) (w 0xcf408581f906aa 0x34c0ec80d3000a 0x4e0f18173001b 0x4c200ac0f50465)) (q (w 0x17b2013c3870442 0x12d40db817100d6 0xd54222801506ba 0x1a403a83f08057) (w 0x43c0148385026e 0x7dc2e484090262 0x5c417184ab0322 0x111400a835d096a)))) (q (q (q (w 0x84c1e0814706aa 0x6dc1c08217042a 0x1b3423f81068053 0xe0401482190a56) (w 0x1419e83e50056 0x6dc0098017001a 0x8942f740138216 0x12d40db81710bda)) (q (w 0xc4c334402986ba 0x6dc0098029028e 0x4e00b800d0216 0x1694284808303d1) (w 0x2dc35381e30486 0xa6009803301ae 0x12d42eb805703b9 0x90c020803306ba))) (q (q (w 0x11440db802101ae 0xa4019801706aa 0x1114002833d002a 0x16009800d06aa) (w 0x8606b86e5062d 0x16b42d880cb054e 0x4c17184ab0b56 0x160068017000a)) (q (w 0x1400980410061 0x76c1874005801a 0x78c006c39102b2 0x84c0b34013800a) (w 0x46408e40298276 0x3b411181f5083a 0x84c0bc832f01a6 0x6cc15f81168057)))))) (q (q (q (q (q (w 0x193c01583c703be 0xc2423581670516 0xc8406985910422 0x1400b81e30026) (w 0x1454281806e8027 0x86c0fc81410a26 0xb8c26686690057 0x5c002810b0026)) (q (w 0xb8c266802a8027 0xc60d880128057 0xe9c033821302f5 0x4c00280310612) (w 0x17b42bb85ee8063 0x4c079810a807f 0xac2f940138062 0x5c002810b0026))) (q (q (w 0xae0f780138062 0xa9c146838508d5 0x35c00283210c9e 0xac00982e30956) (w 0x18f415c864e800b 0x1600980d7000a 0x7e428c82a90071 0x5c002810b0322)) (q (w 0x38c28a40318056 0xaa4336847f0a56 0x1401885f30bda 0x5c08580130056) (w 0x19440da8052800b 0x4e0f981490702 0x182015c4a90009 0xa9c068403181d2)))) (q (q (q (w 0x9341ac86108083 0x11615686ad0542 0x1642025c6230a1d 0x78c03e850b019e) (w 0x584055804b03f2 0x14334821b03f2 0x12e057810b0056 0x4bc2e1404d81a6)) (q (w 0x78c2c88045052a 0x141ae867508a2 0x42c08885e50ade 0xac2f58355088a) (w 0x3ac2704045809a 0x115a029c00505c2 0x4c018815b01f2 0x144c0c1838101ee))) (q (q (w 0x5040fc825500a6 0x13402580450436 0x133422f80050216 0x9e41aa841705c6) (w 0x4e00b802b016e 0x1162f5823f0569 0x4c06b80610d0d 0x1042d2404b800a)) (q (w 0x16ac2d485a10042 0x34c02540218066 0x8601d80208067 0xe4022823f0551) (w 0x111400282e10042 0xcc00b802b06aa 0x1462009c01301ae 0x6240fc85090582))))) (q (q (q (q (w 0x4c1b0802b0d7a 0x9642654017800a 0x14009801701ae 0x4e15880c8800b) (w 0x5e002864b0a6d 0x6b2010c22f0b3d 0xe7c0b18199039e 0x28410c81090292)) (q (w 0x16542c5836b0057 0x1402d851f0b36 0x192019c00500f6 0x15442c581490332) (w 0x3ba01cc0050b2a 0xc241a682850bfa 0x28401c80210d56 0x147c10c859b0a6e))) (q (q (w 0xcc2cc858b00b6 0xdc32580d3000a 0xce1258021800a 0xa1a01cc0050031) (w 0x342cf80a30c46 0x8400f84eb0072 0x1419785990b16 0x36002807b0066)) (q (w 0x841d081230025 0x192c006833d000a 0x6aa006c005006e 0xd5409d8445042a) (w 0x1404d40138322 0x860b9800c803f 0x164021860309f9 0x3419880350067)))) (q (q (q (w 0x340198096806b 0xde13d814e8067 0x54009813d06e5 0xd54259844504c6) (w 0xdc19e800502aa 0xee00680210022 0x80a020c2190275 0x10c0a484ed0ab2)) (q (w 0x16b429c80458322 0x6fc01a804b801a 0x340df804b012e 0x80c09d40358412) (w 0x340cb81bd013e 0x13601a80210022 0x1162d680450019 0x13401980350095))) (q (q (w 0x1fc01e4033806a 0x5d428484150ab2 0x8c0108539016e 0x47c04981f0806b) (w 0x73413f84e7060e 0xd401d80d50912 0x4401b830900a2 0x6a01ac0330042)) (q (w 0x6e010801104f6 0xd9c0aa8571010d 0x1642b7856b0bb6 0xa5c01a804b012e) (w 0x6c011836b001a 0x234019801b024e 0x426082d28037 0x754027804902fe))))))) (q (q (q (q (q (q (w 0x18c0aa813b0966 0x142aa82af0aae 0x4404f800d0036 0x2ea000c1970042) (w 0x3c27a814700c6 0x5408d80c509ee 0x85410b80430092 0x141aa813b088a)) (q (w 0x65c008809f0322 0x400d8021001a 0x8a428d400187ca 0x14e41db8219070a) (w 0x4ec000849d0426 0x27c006801b02aa 0x60cb80210022 0x57410a821702ed))) (q (q (w 0x64409d8147020a 0x155c24280f108ba 0x65c0e4809f0922 0xcbc0068011000a) (w 0x15ac082803e801f 0x9e0ea80268067 0x64401380290b61 0xcf42d585ad030a)) (q (w 0x5417184ab08be 0x9e0068355088a 0xa60e382cd0365 0xa408080ff05d5) (w 0xa61908011032e 0x5e41a482890545 0x6cc1a78133073a 0xd6190863f0346)))) (q (q (q (w 0x51c19381810059 0x4ea016c355088a 0x3f201bc00d0506 0x3402184f90ab2) (w 0x17ac2f2802c8077 0x15dc09d827d007e 0xdc025800d0036 0x15fc009402d8076)) (q (w 0x12c00a81250296 0x117c25584450322 0xb419e82e306aa 0x6c002803b006e) (w 0xcbc1bd402d801a 0x1cc00540378642 0xdc01a801d059e 0x3c010400b8052))) (q (q (w 0xca007c01b005a 0x111400a80450aee 0x2c006800506aa 0x3c010801b005a) (w 0x2c00680050166 0x3e010801b005a 0x7c200ec3830179 0x40407f80fb00da)) (q (w 0x440cb82ff003a 0x6c013401d8042 0x3e016800f0042 0x10c101855909f9) (w 0x342b5857f05be 0x3c02c800c804f 0x2c013802d003a 0xb400e80210036))))) (q (q (q (q (w 0x2cc0068191001e 0x84002802d0016 0x2007c00d0036 0x1404b8013067a) (w 0x51c2a385410a62 0x14e4006801b0a8a 0x6ec1e14001801e 0x43416384b30226)) (q (w 0x5540ae838904da 0x1934195839b0046 0x151c0c885410a86 0x3400d8545028e) (w 0x3c000853f0a72 0x14c419e80128003 0x151c00280010a82 0x3400d8545028e))) (q (q (w 0x25a000c00f0a72 0x3c29c80010016 0x234006801b0042 0x2e017854a8003) (w 0x84008825f0c11 0x4610d81d0801f 0x4158862d001d 0x16c020851e8003)) (q (w 0x8d4007c58b0b36 0x6e000800d000a 0x63c0b480eb09d5 0x147c10c81490312) (w 0xc400680050b16 0x411a801b0002 0x600280010136 0x163c011853302a5)))) (q (q (q (w 0x192c00080050a6e 0x343258596801b 0x3a006c0d3000a 0x6e006800f800a) (w 0xfda00ec001089d 0x410740218002 0x97409d4027801a 0x9c23f80fd00aa)) (q (w 0x9e0068001003a 0x4ec10c812b0a35 0x400e80270a8e 0x3600d8235001a) (w 0xd9c1cf8199048d 0xac0508219029a 0x166c02d85370a3e 0x142c585510b2a))) (q (q (w 0x3c00dc0d30c96 0x83c23f84fe801f 0x8da013c00103fa 0x9c3738003072a) (w 0x51c0ff8131070a 0x84c10a8219042e 0x4ec160814b0026 0x140c8801d002a)) (q (w 0x110c329800d067a 0x6c1ae84b506be 0xe00782350002 0x3c00182350041) (w 0x1431c40038036 0xbfc033400d8002 0x7041628002801f 0xe001801f0006)))))) (q (q (q (q (w 0x58c09681cf0339 0x8640848149073e 0x16542c7851f0142 0x4002858b0aa2) (w 0x1402d80030742 0x4ac14940138c96 0x15405b84150002 0x5c009c0230026)) (q (w 0x5e2548002802b 0xe0400481350489 0x14fc1d785450c9a 0x146c28080b103f6) (w 0x9540c584e508fe 0x5c2a5821b0582 0x14ec2a085390662 0x117c01183a30a86))) (q (q (w 0xd5420b82e3099a 0x40aa849d0ae2 0xd1a004c0150026 0x51c0be81fb0ace) (w 0x44280818b031a 0x24254854b0582 0xe8c1af8605002a 0x14c42a085430046)) (q (w 0x400280130a72 0x192c00c40098006 0x1c1074011800a 0x4400580010006) (w 0x4c29c80090006 0x1b4415e8024800f 0x61c325804709ca 0x4c29b853b000e)))) (q (q (q (w 0xc00080050012 0x26069800783b2 0x2e00382350071 0x1c007800d01a5) (w 0x37c02e859e801f 0xc428f858b0016 0x3c2c98003000e 0xbec324400b800a)) (q (w 0x2400684d30de2 0x294005859904ce 0x147c10c800f0b26 0x142c5858f0062) (w 0x8d400380030002 0xe1168001800e 0x2002c2310001 0x7e429b40018172))) (q (w 0x433140078a02 0x60028003000e 0xaac151824d0251 0x400185910422) (w 0xa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h28 h32 h55 h59 h61 h95 h97 h108 h112 h114 h124
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u107 := (R u124 (R u112 (R u108 Z2255 108) 112) 124)
  have u106 := (R u124 (R u112 (R u108 Z2261 108) 112) 124)
  have u100 := (R u124 (R u112 (R u108 Z2266 108) 112) 124)
  have u76 := (R u124 (R u112 (R u108 Z2268 108) 112) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u102 := (R (R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u106 106) u114 114)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1453,Z3317,(R (R u1 Z18 1) u2 2)⟩,⟨Z521,(R u102 (R u98 Z1932 98) 102),Z3735,Z521⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 Z2358 112),(R Z3919 u76 76),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2751 u125 125),Z4028,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z139 u71 71),(R u32 Z1515 32),Z3460,(R Z139 u71 71)⟩,⟨Z621,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3809,Z621⟩,⟨Z962,(R u112 (R u108 Z2479 108) 112),Z3945,Z962⟩,⟨Z1215,Z2859,Z4053,Z1215⟩⟩,⟨⟨(R u7 Z302 7),(R u32 (R Z1630 u31 31) 32),Z3539,(R u7 Z302 7)⟩,⟨Z692,Z2065,Z3848,Z692⟩,⟨Z1027,(R (R Z2615 u55 55) u59 59),Z3973,Z1027⟩,⟨Z1265,(R (R Z2935 u59 59) u61 61),Z4110,Z1265⟩⟩,⟨⟨(R Z403 u71 71),(R u34 Z1802 34),Z3617,(R Z403 u71 71)⟩,⟨(R u32 Z785 32),(R Z2196 u59 59),(R Z3895 u76 76),(R u32 Z785 32)⟩,⟨Z1074,(R u124 Z2678 124),Z4005,Z1074⟩,⟨(R u82 Z1332 82),(R u124 (R u108 Z3111 108) 124),Z4145,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1471 u31 31) u61 61),Z3323,(R u65 Z28 65)⟩,⟨Z528,(R u102 (R u98 Z1942 98) 102),Z3765,Z528⟩,⟨(R u82 Z910 82),(R u112 (R u102 Z2369 102) 112),(R Z3924 u76 76),(R u82 Z910 82)⟩,⟨Z1182,Z2757,Z4033,Z1182⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1546,Z3467,(R u7 (R u1 Z205 1) 7)⟩,⟨Z632,Z2021,Z3823,Z632⟩,⟨Z967,Z2511,Z3955,Z967⟩,⟨(R Z1229 u96 96),(R Z2883 u55 55),Z4059,(R Z1229 u96 96)⟩⟩,⟨⟨(R u7 Z314 7),(R u34 (R u1 Z1669 1) 34),Z3553,(R u7 Z314 7)⟩,⟨Z722,Z2077,Z3866,Z722⟩,⟨Z1039,Z2623,Z3978,Z1039⟩,⟨Z1280,(R (R Z2959 u123 123) u125 125),(R Z4118 u107 107),Z1280⟩⟩,⟨⟨(R u1 Z424 1),Z1867,Z3635,(R u1 Z424 1)⟩,⟨(R u112 Z807 112),(R Z2300 u61 61),Z3900,(R u112 Z807 112)⟩,⟨(R u18 Z1089 18),(R (R Z2696 u100 100) u114 114),Z4009,(R u18 Z1089 18)⟩,⟨Z1355,(R Z3199 u61 61),Z4154,Z1355⟩⟩⟩,⟨⟨⟨Z88,(R u95 Z1487 95),Z3333,Z88⟩,⟨Z532,(R u102 (R u98 Z1949 98) 102),Z3787,Z532⟩,⟨Z935,(R u63 Z2394 63),(R Z3934 u76 76),Z935⟩,⟨(R u32 Z1191 32),(R u102 Z2782 102),(R Z4039 u107 107),(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z225 65),(R u127 (R u95 Z1595 95) 127),Z3493,(R u65 Z225 65)⟩,⟨Z648,(R u112 Z2045 112),Z3832,Z648⟩,⟨(R u28 (R u18 Z985 18) 28),(R (R Z2538 u97 97) u114 114),Z3961,(R u28 (R u18 Z985 18) 28)⟩,⟨Z1242,(R (R Z2909 u119 119) u128 128),Z4064,Z1242⟩⟩,⟨⟨(R u7 Z318 7),Z1754,Z3579,(R u7 Z318 7)⟩,⟨(R Z747 u31 31),(R (R (R Z2114 u97 97) u106 106) u107 107),Z3875,(R Z747 u31 31)⟩,⟨Z1048,(R (R Z2642 u119 119) u123 123),Z3983,Z1048⟩,⟨(R u18 Z1293 18),Z2965,(R Z4123 u107 107),(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z450 65),(R u102 Z1880 102),Z3684,(R u65 Z450 65)⟩,⟨Z830,(R (R Z2323 u111 111) u125 125),(R Z3907 u107 107),Z830⟩,⟨(R u82 Z1109 82),(R (R Z2722 u55 55) u61 61),Z4016,(R u82 Z1109 82)⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R Z3225 u125 125) u128 128),Z4162,(R (R Z1391 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1503 32),Z3341,(R u1 Z103 1)⟩,⟨(R (R Z563 u76 76) u107 107),(R u7 Z1971 7),Z3800,(R (R Z563 u76 76) u107 107)⟩,⟨Z940,(R u63 Z2401 63),(R Z3939 u76 76),Z940⟩,⟨(R u32 Z1200 32),(R u102 Z2793 102),Z4045,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z239 65),(R (R u95 Z1600 95) u96 96),Z3505,(R u65 Z239 65)⟩,⟨Z660,(R u112 (R u102 Z2052 102) 112),Z3840,Z660⟩,⟨(R u82 Z1009 82),(R u34 (R u18 Z2560 18) 34),Z3965,(R u82 Z1009 82)⟩,⟨Z1251,Z2922,Z4101,Z1251⟩⟩,⟨⟨(R u7 Z323 7),Z1791,Z3595,(R u7 Z323 7)⟩,⟨Z778,(R (R Z2191 u44 44) u59 59),Z3883,Z778⟩,⟨Z1064,Z2653,(R Z3995 u107 107),Z1064⟩,⟨(R u18 Z1306 18),(R u124 Z2992 124),Z4129,(R u18 Z1306 18)⟩⟩,⟨⟨Z513,(R u102 Z1888 102),Z3721,Z513⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2328 u111 111) u125 125),Z3914,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1120 82),(R (R Z2747 u119 119) u125 125),Z4022,(R u82 Z1120 82)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1464,Z3318,(R u65 Z24 65)⟩,⟨Z522,(R u102 (R u98 Z1936 98) 102),Z3739,Z522⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 Z2359 112),(R Z3920 u76 76),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u95 Z1157 95),(R (R Z2752 u119 119) u125 125),Z4029,(R u95 Z1157 95)⟩⟩,⟨⟨Z173,(R u32 Z1516 32),Z3462,Z173⟩,⟨Z622,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3810,Z622⟩,⟨Z963,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3949,Z963⟩,⟨Z1218,Z2871,(R Z4054 u107 107),Z1218⟩⟩,⟨⟨(R u7 Z308 7),(R u34 (R u1 Z1663 1) 34),Z3540,(R u7 Z308 7)⟩,⟨Z699,Z2067,Z3849,Z699⟩,⟨Z1032,(R (R Z2616 u55 55) u59 59),Z3975,Z1032⟩,⟨Z1268,(R (R Z2938 u59 59) u61 61),Z4113,Z1268⟩⟩,⟨⟨Z406,(R u34 Z1811 34),Z3619,Z406⟩,⟨(R u32 Z789 32),Z2276,Z3896,(R u32 Z789 32)⟩,⟨(R u18 Z1077 18),Z2680,Z4006,(R u18 Z1077 18)⟩,⟨Z1341,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z4147,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1473 u31 31) u61 61),Z3325,(R u65 Z29 65)⟩,⟨Z529,(R u102 (R u98 Z1943 98) 102),Z3773,Z529⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u112 (R u102 Z2370 102) 112),(R Z3928 u76 76),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R u32 Z1184 32),Z2762,Z4034,(R u32 Z1184 32)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1547 u96 96),Z3488,(R u7 (R u1 Z206 1) 7)⟩,⟨Z634,(R u112 (R u102 Z2039 102) 112),Z3826,Z634⟩,⟨(R u28 (R u18 Z972 18) 28),Z2513,Z3957,(R u28 (R u18 Z972 18) 28)⟩,⟨Z1235,(R Z2884 u55 55),Z4060,Z1235⟩⟩,⟨⟨(R u7 Z315 7),(R (R u34 (R Z1729 u2 2) 34) u38 38),Z3559,(R u7 Z315 7)⟩,⟨Z723,Z2080,Z3868,Z723⟩,⟨Z1043,Z2624,Z3980,Z1043⟩,⟨Z1282,(R (R Z2960 u123 123) u125 125),(R Z4119 u107 107),Z1282⟩⟩,⟨⟨(R u65 Z437 65),Z1868,Z3639,(R u65 Z437 65)⟩,⟨(R u112 Z812 112),(R Z2302 u61 61),Z3901,(R u112 Z812 112)⟩,⟨(R u82 Z1103 82),Z2700,Z4010,(R u82 Z1103 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z3200 u61 61),Z4157,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1500,Z3335,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z560 u76 76) u107 107),(R u102 (R u98 Z1950 98) 102),Z3789,(R (R Z560 u76 76) u107 107)⟩,⟨Z936,(R u63 Z2396 63),(R Z3935 u76 76),Z936⟩,⟨(R u32 Z1196 32),(R u102 Z2787 102),Z4040,(R u32 Z1196 32)⟩⟩,⟨⟨(R u65 Z226 65),(R u127 (R u95 Z1597 95) 127),Z3495,(R u65 Z226 65)⟩,⟨Z651,(R u112 Z2046 112),Z3835,Z651⟩,⟨(R u82 Z997 82),(R (R Z2539 u97 97) u114 114),Z3962,(R u82 Z997 82)⟩,⟨Z1245,(R (R Z2910 u119 119) u128 128),(R Z4081 u107 107),Z1245⟩⟩,⟨⟨(R u7 Z319 7),Z1763,Z3589,(R u7 Z319 7)⟩,⟨(R u95 Z753 95),(R u34 Z2125 34),Z3880,(R u95 Z753 95)⟩,⟨Z1053,(R (R Z2645 u119 119) u123 123),Z3984,Z1053⟩,⟨(R u18 Z1297 18),Z2972,Z4125,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z452 65),(R u102 Z1881 102),Z3686,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2324 u111 111),Z3908,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1113 82),(R (R Z2724 u55 55) u61 61),Z4017,(R u82 Z1113 82)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z3226 u125 125) u128 128),Z4164,(R u32 (R u28 Z1395 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1504 32),Z3384,(R u65 Z118 65)⟩,⟨(R u28 Z568 28),(R Z1979 u55 55),Z3801,(R u28 Z568 28)⟩,⟨Z941,(R u63 Z2402 63),Z3940,Z941⟩,⟨(R u32 Z1202 32),Z2794,Z4046,(R u32 Z1202 32)⟩⟩,⟨⟨Z249,(R u32 (R u28 Z1617 28) 32),Z3517,Z249⟩,⟨Z663,(R u102 Z2053 102),Z3841,Z663⟩,⟨(R Z1021 u92 92),(R u34 (R u18 Z2561 18) 34),Z3969,(R Z1021 u92 92)⟩,⟨Z1254,Z2932,(R Z4103 u107 107),Z1254⟩⟩,⟨⟨(R u7 Z363 7),(R (R (R Z1793 u97 97) u100 100) u107 107),Z3596,(R u7 Z363 7)⟩,⟨(R u32 Z780 32),(R Z2192 u44 44),Z3884,(R u32 Z780 32)⟩,⟨Z1065,Z2654,(R Z3996 u107 107),Z1065⟩,⟨(R u82 Z1319 82),(R u124 Z2995 124),Z4132,(R u82 Z1319 82)⟩⟩,⟨⟨Z516,Z1892,Z3722,Z516⟩,⟨(R u82 (R u65 Z859 65) 82),Z2329,Z3915,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1129,(R (R Z2748 u119 119) u125 125),(R Z4023 u107 107),Z1129⟩,⟨(R u32 (R u28 Z1406 28) 32),(R u63 Z3266 63),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1469 u31 31) u61 61),Z3319,(R u65 Z25 65)⟩,⟨Z524,(R u102 (R u98 Z1937 98) 102),Z3756,Z524⟩,⟨(R u82 Z906 82),(R u102 Z2363 102),(R Z3922 u76 76),(R u82 Z906 82)⟩,⟨(R u95 Z1160 95),Z2753,Z4030,(R u95 Z1160 95)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z1536,Z3463,(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨Z628,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3813,Z628⟩,⟨Z964,Z2488,(R Z3950 u107 107),Z964⟩,⟨Z1224,Z2872,Z4055,Z1224⟩⟩,⟨⟨(R u7 Z309 7),(R u34 (R u1 Z1666 1) 34),Z3543,(R u7 Z309 7)⟩,⟨Z700,Z2074,Z3854,Z700⟩,⟨Z1037,(R (R Z2619 u55 55) u59 59),Z3976,Z1037⟩,⟨Z1274,Z2946,(R Z4114 u107 107),Z1274⟩⟩,⟨⟨(R u1 Z420 1),Z1852,Z3620,(R u1 Z420 1)⟩,⟨(R u32 Z791 32),Z2294,Z3897,(R u32 Z791 32)⟩,⟨(R u18 Z1081 18),(R u124 Z2682 124),Z4007,(R u18 Z1081 18)⟩,⟨(R u28 Z1343 28),Z3177,Z4151,(R u28 Z1343 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1478,Z3327,(R u65 Z31 65)⟩,⟨Z530,(R u102 (R u98 Z1944 98) 102),Z3774,Z530⟩,⟨Z924,(R u112 Z2371 112),(R (R Z3929 u76 76) u107 107),Z924⟩,⟨(R u32 Z1187 32),(R Z2779 u38 38),Z4036,(R u32 Z1187 32)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u127 (R u95 Z1592 95) 127),Z3489,(R u7 (R u1 Z207 1) 7)⟩,⟨Z637,(R u102 Z2040 102),Z3829,Z637⟩,⟨(R u28 (R u18 Z981 18) 28),Z2525,Z3958,(R u28 (R u18 Z981 18) 28)⟩,⟨Z1236,(R (R Z2906 u119 119) u128 128),Z4061,Z1236⟩⟩,⟨⟨(R u7 Z316 7),Z1746,Z3560,(R u7 Z316 7)⟩,⟨Z724,Z2109,Z3873,Z724⟩,⟨Z1044,Z2630,Z3981,Z1044⟩,⟨Z1286,(R (R Z2961 u123 123) u125 125),(R Z4120 u107 107),Z1286⟩⟩,⟨⟨(R u65 Z446 65),Z1872,Z3641,(R u65 Z446 65)⟩,⟨(R u112 Z818 112),Z2307,Z3902,(R u112 Z818 112)⟩,⟨(R u82 Z1107 82),Z2710,Z4011,(R u82 Z1107 82)⟩,⟨(R u95 Z1378 95),(R Z3201 u61 61),Z4158,(R u95 Z1378 95)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u32 Z1501 32),Z3337,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z561 u76 76) u107 107),(R u102 Z1955 102),Z3791,(R (R Z561 u76 76) u107 107)⟩,⟨Z937,(R u63 Z2398 63),(R Z3936 u76 76),Z937⟩,⟨(R u32 Z1197 32),Z2788,Z4042,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z237 65),(R u127 (R u95 Z1598 95) 127),Z3496,(R u65 Z237 65)⟩,⟨Z657,Z2047,Z3837,Z657⟩,⟨(R u82 Z999 82),(R u34 (R u18 Z2551 18) 34),Z3963,(R u82 Z999 82)⟩,⟨Z1247,(R Z2911 u128 128),Z4095,Z1247⟩⟩,⟨⟨(R u7 Z320 7),Z1764,Z3591,(R u7 Z320 7)⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 Z2134 34),Z3881,(R (R Z772 u71 71) u111 111)⟩,⟨Z1058,(R (R Z2646 u119 119) u123 123),Z3985,Z1058⟩,⟨(R u28 (R u18 Z1299 18) 28),(R Z2989 u60 60),Z4127,(R u28 (R u18 Z1299 18) 28)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R u102 Z1886 102),Z3718,(R (R (R Z509 u66 66) u76 76) u106 106)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2325 u111 111) u125 125),Z3910,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1114 82),(R (R Z2726 u55 55) u61 61),Z4018,(R u82 Z1114 82)⟩,⟨(R u28 Z1397 28),(R (R Z3227 u125 125) u128 128),Z4166,(R u28 Z1397 28)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1510,Z3385,(R u65 Z129 65)⟩,⟨Z618,(R (R Z2005 u111 111) u119 119),Z3803,Z618⟩,⟨Z950,(R u112 (R u108 Z2472 108) 112),Z3943,Z950⟩,⟨Z1205,(R u102 Z2795 102),Z4047,Z1205⟩⟩,⟨⟨Z261,(R u32 (R u28 Z1618 28) 32),Z3521,Z261⟩,⟨Z665,(R u112 Z2057 112),Z3842,Z665⟩,⟨Z1023,Z2594,(R Z3970 u107 107),Z1023⟩,⟨Z1256,(R (R Z2933 u59 59) u61 61),Z4104,Z1256⟩⟩,⟨⟨Z393,(R (R (R Z1794 u97 97) u100 100) u107 107),Z3613,Z393⟩,⟨Z782,(R (R Z2193 u44 44) u59 59),Z3885,Z782⟩,⟨Z1069,(R Z2671 u60 60),Z3997,Z1069⟩,⟨(R u82 Z1322 82),Z2998,Z4141,(R u82 Z1322 82)⟩⟩,⟨⟨Z518,Z1893,Z3724,Z518⟩,⟨(R u82 (R u65 Z862 65) 82),Z2339,Z3917,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1130,(R Z2749 u119 119),Z4024,Z1130⟩,⟨(R u32 (R u28 Z1411 28) 32),(R u63 (R u32 Z3268 32) 63),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1470 u31 31) u61 61),Z3321,(R u65 Z26 65)⟩,⟨Z525,(R u102 (R u98 Z1938 98) 102),Z3763,Z525⟩,⟨(R u82 Z907 82),Z2365,(R Z3923 u76 76),(R u82 Z907 82)⟩,⟨(R (R Z1178 u71 71) u119 119),Z2755,Z4031,(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u76 76) u100 100),Z1545,Z3465,(R (R (R Z193 u66 66) u76 76) u100 100)⟩,⟨Z630,Z2011,Z3817,Z630⟩,⟨Z965,Z2499,Z3951,Z965⟩,⟨Z1227,(R Z2881 u55 55),Z4057,Z1227⟩⟩,⟨⟨(R u7 Z310 7),(R u34 (R u1 Z1668 1) 34),Z3546,(R u7 Z310 7)⟩,⟨Z721,Z2076,Z3861,Z721⟩,⟨Z1038,(R (R Z2620 u55 55) u59 59),Z3977,Z1038⟩,⟨Z1277,Z2948,(R Z4116 u107 107),Z1277⟩⟩,⟨⟨(R u1 Z423 1),Z1866,Z3632,(R u1 Z423 1)⟩,⟨(R u32 Z794 32),(R Z2299 u61 61),Z3899,(R u32 Z794 32)⟩,⟨(R u18 Z1083 18),(R u124 Z2691 124),Z4008,(R u18 Z1083 18)⟩,⟨(R u28 Z1344 28),Z3195,Z4153,(R u28 Z1344 28)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u95 Z1484 95),Z3328,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z531,(R u102 (R u98 Z1948 98) 102),Z3786,Z531⟩,⟨Z934,(R u102 Z2375 102),(R Z3930 u76 76),Z934⟩,⟨(R u32 Z1190 32),Z2781,Z4038,(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z211 1),(R u127 (R u95 Z1594 95) 127),Z3491,(R u1 Z211 1)⟩,⟨Z638,(R u102 Z2041 102),Z3830,Z638⟩,⟨(R u18 Z983 18),(R (R Z2537 u97 97) u114 114),Z3960,(R u18 Z983 18)⟩,⟨Z1239,(R (R Z2907 u119 119) u128 128),Z4062,Z1239⟩⟩,⟨⟨(R u7 Z317 7),Z1751,Z3575,(R u7 Z317 7)⟩,⟨(R u7 Z735 7),(R (R (R Z2112 u97 97) u106 106) u107 107),Z3874,(R u7 Z735 7)⟩,⟨Z1046,(R (R Z2641 u119 119) u123 123),Z3982,Z1046⟩,⟨(R u28 (R u18 Z1290 18) 28),(R (R Z2964 u123 123) u125 125),(R Z4121 u107 107),(R u28 (R u18 Z1290 18) 28)⟩⟩,⟨⟨(R u65 Z447 65),(R Z1875 u38 38),Z3670,(R u65 Z447 65)⟩,⟨(R (R Z824 u76 76) u96 96),Z2320,Z3906,(R (R Z824 u76 76) u96 96)⟩,⟨(R u82 Z1108 82),(R (R Z2721 u55 55) u61 61),Z4015,(R u82 Z1108 82)⟩,⟨(R u95 Z1379 95),(R (R Z3224 u125 125) u128 128),Z4161,(R u95 Z1379 95)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1502 32),Z3339,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z562 u76 76) u107 107),Z1958,Z3794,(R (R Z562 u76 76) u107 107)⟩,⟨Z938,(R u63 Z2399 63),(R Z3937 u76 76),Z938⟩,⟨(R u32 Z1199 32),(R u102 Z2789 102),Z4044,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z238 65),(R u127 (R u95 Z1599 95) 127),Z3498,(R u65 Z238 65)⟩,⟨Z659,(R u112 (R u102 Z2051 102) 112),Z3839,Z659⟩,⟨(R u82 Z1000 82),(R u34 (R u18 Z2557 18) 34),Z3964,(R u82 Z1000 82)⟩,⟨Z1248,Z2912,Z4097,Z1248⟩⟩,⟨⟨(R u7 Z322 7),Z1766,Z3594,(R u7 Z322 7)⟩,⟨Z777,Z2185,Z3882,Z777⟩,⟨Z1059,Z2647,Z3986,Z1059⟩,⟨(R u28 (R u18 Z1303 18) 28),(R Z2991 u60 60),Z4128,(R u28 (R u18 Z1303 18) 28)⟩⟩,⟨⟨Z512,(R u102 Z1887 102),Z3719,Z512⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2326 u111 111) u125 125),Z3913,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1115 82),Z2736,Z4020,(R u82 Z1115 82)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z3229 u128 128),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u32 Z1513 32),Z3451,(R u65 Z130 65)⟩,⟨Z619,(R (R Z2006 u71 71) u111 111),Z3806,Z619⟩,⟨Z952,(R u112 (R u108 Z2474 108) 112),Z3944,Z952⟩,⟨Z1212,(R u102 Z2799 102),Z4049,Z1212⟩⟩,⟨⟨(R Z294 u66 66),(R u32 (R u28 Z1623 28) 32),Z3524,(R Z294 u66 66)⟩,⟨Z671,Z2064,Z3847,Z671⟩,⟨Z1025,Z2610,Z3971,Z1025⟩,⟨Z1259,(R (R Z2934 u59 59) u61 61),Z4108,Z1259⟩⟩,⟨⟨(R Z402 u71 71),(R (R (R Z1796 u97 97) u100 100) u107 107),Z3614,(R Z402 u71 71)⟩,⟨(R u32 Z783 32),(R (R Z2195 u44 44) u59 59),Z3886,(R u32 Z783 32)⟩,⟨Z1070,(R Z2673 u60 60),Z4003,Z1070⟩,⟨(R u82 Z1323 82),(R u124 Z3004 124),Z4143,(R u82 Z1323 82)⟩⟩,⟨⟨Z519,Z1894,Z3733,Z519⟩,⟨(R u82 (R u65 Z864 65) 82),(R u112 (R u102 Z2357 102) 112),(R Z3918 u76 76),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u7 Z1132 7),(R (R Z2750 u119 119) u125 125),Z4026,(R u7 Z1132 7)⟩,⟨Z1452,(R u63 (R u32 Z3273 32) 63),Z1452,Z1452⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
