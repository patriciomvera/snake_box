import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2546832 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 4094107701) (lf 133056612303075) (lf 119857237147676)) (node (lf 30238650327059) (lf 4228309039) (lf 1666395090623021106) (lf 15435874371)) (node (lf 10805829789) (lf 15906513101) (lf 3309867) (lf 10805829789)) (node (lf 129205167038635) (lf 712777) (lf 3457393) (lf 129205167038635))) (node (node (lf 1400975) (lf 11437260579666835947542) (lf 127008828350631) (lf 126454441230366)) (node (lf 50031738740763) (lf 1679561) (lf 134706416615636) (lf 14362280022)) (node (lf 1876149) (lf 114363102478478) (lf 3522875) (lf 1876149)) (node (lf 15906218125) (lf 12765570287955624935450) (lf 3416479) (lf 15906218125))) (node (node (lf 25840603750407) (lf 66524279021593) (lf 1630362445917470794) (lf 113261375242286)) (node (lf 85837127663781805736280076) (lf 5436416071) (lf 3260675) (lf 1015909)) (node (lf 126455515512999) (lf 114912656949392) (lf 3457359) (lf 126455515512999)) (node (lf 96768768655502) (lf 6241820701) (lf 9664225296) (lf 96768768655502))) (node (node (lf 7674638256168252850316) (lf 1548349) (lf 110016824868412175078228012) (lf 12214829110)) (node (lf 86441664369572064459407374) (lf 12175328519691929477186) (lf 3408159) (lf 86441664369572064459407374)) (node (lf 15637815465) (lf 958549) (lf 3514795) (lf 15637815465)) (node (lf 32439284424723) (lf 6376087583) (lf 548888) (lf 32439284424723)))) (node (node (node (lf 4764852231) (lf 12685058227) (lf 893029) (lf 133051376877596)) (node (lf 84023517546404981246148614) (lf 1548465) (lf 134156727763122) (lf 117661569302606)) (node (lf 319523) (lf 44535523139599) (lf 3522863) (lf 319523)) (node (lf 15772016811) (lf 696345) (lf 3391859) (lf 15772016811))) (node (node (lf 1663147) (lf 101717107957911) (lf 127008761233574) (lf 10604216350)) (node (lf 10671595675) (lf 1876181) (lf 8121032761) (lf 126458467762266)) (node (lf 56628003282983) (lf 5436465229) (lf 3350935) (lf 56628003282983)) (node (lf 26941189316623) (lf 120960977617050) (lf 3408255) (lf 26941189316623))) (node (node (lf 10671497359) (lf 1531963) (lf 129758144512202) (lf 11677925422)) (node (lf 8117414157133615939732) (lf 14027399367) (lf 3350935) (lf 15436021862)) (node (lf 3825541159) (lf 102157552558725185994768402) (lf 3277139) (lf 3825541159)) (node (lf 3288719401) (lf 105181121517887267174711324) (lf 15369109520) (lf 3288719401))) (node (node (lf 1812127763) (lf 68723570860061) (lf 7315726417) (lf 119859250413626)) (node (lf 87971601793166) (lf 14698537163) (lf 3178789) (lf 87971601793166)) (node (lf 8560118009301034123400) (lf 14295916693) (lf 3342691) (lf 8560118009301034123400)) (node (lf 92487031319405306755432466) (lf 761937) (lf 827416) (lf 92487031319405306755432466)))) (node (node (node (lf 9740205143287027277830) (lf 12416622741) (lf 1941733) (lf 95668115193886)) (node (lf 14362787991) (lf 1450145) (lf 66528306159701) (lf 126457662455886)) (node (lf 434217) (lf 100948774286038799349235726) (lf 3408183) (lf 434217)) (node (lf 4094009387) (lf 991257) (lf 3375481) (lf 4094009387))) (node (node (lf 11611119757) (lf 101167352135830) (lf 7047274537) (lf 14630469667)) (node (lf 120409073885339) (lf 56630151012359) (lf 1711436585662906428) (lf 14630748250)) (node (lf 56628540137479) (lf 5436465169) (lf 3227973) (lf 56628540137479)) (node (lf 11142112670088899641358) (lf 1810525) (lf 3539327) (lf 11142112670088899641358))) (node (node (lf 113811198713999) (lf 11584834534455804051482) (lf 129207784521898) (lf 113261912113206)) (node (lf 1302559) (lf 14027399305) (lf 3547567) (lf 16241328242)) (node (lf 7046897705) (lf 133605361361107) (lf 3473755) (lf 7046897705)) (node (lf 11879702697) (lf 121510666338460) (lf 9664659472) (lf 11879702697))) (node (node (lf 5570256915) (lf 12685107381) (lf 202317388120112) (lf 128655343566906)) (node (lf 18144022470681) (lf 6241755211) (lf 3326245) (lf 18144022470681)) (node (lf 58827831877675) (lf 5839052823) (lf 3457383) (lf 58827831877675)) (node (lf 133603213631667) (lf 1859683) (lf 16241279000) (lf 133603213631667)))) (node (node (node (lf 1269901) (lf 16443154581) (lf 1612345848116297766) (lf 117658348077086)) (node (lf 50029859676187) (lf 680003) (lf 68727597867093) (lf 13825441870)) (node (lf 1482921) (lf 114912858300615) (lf 3359035) (lf 1482921)) (node (lf 15906218155) (lf 51133398212635) (lf 3187075) (lf 15906218155))) (node (node (lf 1171471) (lf 66524279136309) (lf 128108541542600) (lf 983075)) (node (lf 14698373275) (lf 127008023060679) (lf 3162371) (lf 15705350250)) (node (lf 127005338443943) (lf 663569) (lf 3342663) (lf 127005338443943)) (node (lf 792729753094504590) (lf 6241869853) (lf 9663963152) (lf 792729753094504590))) (node (node (lf 113811198828687) (lf 103366643826842) (lf 7315742765) (lf 15369420854)) (node (lf 17044242358287) (lf 58829979623499) (lf 3211543) (lf 17044242358287)) (node (lf 11342766217) (lf 133055538430163) (lf 3375457) (lf 11342766217)) (node (lf 1466419) (lf 778327) (lf 286744) (lf 1466419))) (node (node (lf 17044108140551) (lf 12684992669) (lf 64329148424243) (lf 13825065027)) (node (lf 2214846481) (lf 14027432139) (lf 3326247) (lf 2214846481)) (node (lf 102816082665643) (lf 14430126230) (lf 3539307) (lf 102816082665643)) (node (lf 1482805) (lf 106994141370980030466244642) (lf 95667980976156) (lf 1482805))))) (node (node (node (node (lf 1006706695) (lf 7852204085) (lf 1876069) (lf 15369207836)) (node (lf 47830836371475) (lf 4228309023) (lf 133605898215603) (lf 15704342595)) (node (lf 10805829777) (lf 14027432077) (lf 3326251) (lf 10805829777)) (node (lf 15772000427) (lf 991319) (lf 3482023) (lf 15772000427))) (node (node (lf 1663119) (lf 11437260579666835849238) (lf 127558852821190) (lf 128653464518686)) (node (lf 50031738707987) (lf 1745097) (lf 134706416615604) (lf 14362312790)) (node (lf 125356406571176) (lf 114363102445710) (lf 3178813) (lf 125356406571176)) (node (lf 8707709976289488486540) (lf 12765570287405265141786) (lf 3473789) (lf 8707709976289488486540))) (node (node (lf 43432789794823) (lf 12416639157) (lf 1630362445917470762) (lf 119858445107246)) (node (lf 121506840682637) (lf 598087) (lf 3285391) (lf 1876092)) (node (lf 126456052383911) (lf 1728595) (lf 3490127) (lf 126456052383911)) (node (lf 96218677297294) (lf 8389369933) (lf 113259361976336) (lf 96218677297294))) (node (node (lf 7674638256168252850312) (lf 33539064504349) (lf 130307900154029) (lf 12482797626)) (node (lf 88521357615255) (lf 13893214411) (lf 3473695) (lf 88521357615255)) (node (lf 12416524425) (lf 7852433429) (lf 3539297) (lf 12416524425)) (node (lf 63225878470707) (lf 6376054815) (lf 13825064984) (lf 63225878470707)))) (node (node (node (lf 2617434119) (lf 12148170901) (lf 958565) (lf 10469965852)) (node (lf 118209782210711) (lf 1548449) (lf 133605831098546) (lf 119860592590926)) (node (lf 352291) (lf 44535523106831) (lf 3277107) (lf 352291)) (node (lf 15772115115) (lf 8120868889) (lf 3424627) (lf 15772115115))) (node (node (lf 909820593553129612) (lf 101717107859607) (lf 1908841) (lf 12214255651)) (node (lf 120407194837147) (lf 125358554317000) (lf 1693419988130267192) (lf 128657491050586)) (node (lf 56628540153895) (lf 5436465229) (lf 3547567) (lf 56628540153895)) (node (lf 25841409253391) (lf 120960977551514) (lf 3441023) (lf 25841409253391))) (node (node (lf 11745239183) (lf 33539064422427) (lf 129758144512170) (lf 11677958190)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 3449251) (lf 15436054630)) (node (lf 7046766631) (lf 102158438002440724053245970) (lf 3342675) (lf 7046766631)) (node (lf 3288719377) (lf 121510733455517) (lf 126453501706256) (lf 3288719377))) (node (node (lf 3422740499) (lf 68723570810909) (lf 7315726385) (lf 12483076154)) (node (lf 87971601760398) (lf 15772278987) (lf 3227941) (lf 87971601760398)) (node (lf 1400875) (lf 16443482325) (lf 3359079) (lf 1400875)) (node (lf 102816619602099) (lf 761889) (lf 1875992) (lf 102816619602099)))) (node (node (node (lf 13422952585) (lf 16443187381) (lf 2007269) (lf 100066161770526)) (node (lf 1269787) (lf 103366442483872) (lf 66528306159669) (lf 128656685744206)) (node (lf 434221) (lf 12322848423588720623630) (lf 3424567) (lf 434221)) (node (lf 7315234859) (lf 8120770585) (lf 3408249) (lf 7315234859))) (node (node (lf 95118293082253) (lf 101167352037526) (lf 66527500754985) (lf 1876003)) (node (lf 12550660251) (lf 98530627489893313900199942) (lf 1711436585126035516) (lf 15435874405)) (node (lf 88859811084653856798556166) (lf 5436465169) (lf 3293509) (lf 88859811084653856798556166)) (node (lf 11142112669538808283150) (lf 6241869909) (lf 9663873040) (lf 11142112669538808283150))) (node (node (lf 11745353871) (lf 11584834534455803985946) (lf 1941613) (lf 117659958689846)) (node (lf 18144022454295) (lf 15638012041) (lf 3383707) (lf 1015928)) (node (lf 89464347826477860678582280) (lf 133605361377491) (lf 3490139) (lf 89464347826477860678582280)) (node (lf 11879702673) (lf 121510666272924) (lf 9664692240) (lf 11879702673))) (node (node (lf 14228553877) (lf 12685107373) (lf 202317387923504) (lf 133053390143546)) (node (lf 2214846493) (lf 6241787981) (lf 3162407) (lf 2214846493)) (node (lf 58827831894059) (lf 118211661586583) (lf 3359083) (lf 58827831894059)) (node (lf 102266796671155) (lf 63229100089443) (lf 983064) (lf 102266796671155)))) (node (node (node (lf 1400973) (lf 1499191) (lf 1612345848116068390) (lf 119857371365406)) (node (lf 50031738724379) (lf 811075) (lf 68727597867061) (lf 119861129461846)) (node (lf 1876137) (lf 114912858267791) (lf 3391803) (lf 1876137)) (node (lf 12685025453) (lf 50033349713947) (lf 3219847) (lf 12685025453))) (node (node (lf 25840603766799) (lf 66524279136297) (lf 128108407095464) (lf 1015843)) (node (lf 1286173) (lf 127008023109831) (lf 3187075) (lf 16242221170)) (node (lf 127005875314855) (lf 114912858316945) (lf 3244363) (lf 127005875314855)) (node (lf 96768768688294) (lf 68725718605901) (lf 95667175669776) (lf 96768768688294))) (node (node (lf 6493974569610265067656) (lf 103366643761306) (lf 68726792478765) (lf 126456051843126)) (node (lf 86441664369572614550798358) (lf 58829979639883) (lf 3244315) (lf 86441664369572614550798358)) (node (lf 15637749927) (lf 696403) (lf 3408225) (lf 15637749927)) (node (lf 32439284441139) (lf 778319) (lf 11677319192) (lf 32439284441139))) (node (node (lf 30238650343447) (lf 4228341815) (lf 1666395641519816786) (lf 14362001475)) (node (lf 2214830105) (lf 14832738507) (lf 3424553) (lf 2214830105)) (node (lf 11745468587) (lf 14430027926) (lf 3244397) (lf 11745468587)) (node (lf 3825639475) (lf 133606435250403) (lf 100066027552796) (lf 3825639475))))) (node (node (node (node (lf 1543626759) (lf 7852236853) (lf 827491) (lf 126454307012636)) (node (lf 30238650327047) (lf 4228243487) (lf 134156727894226) (lf 983107)) (node (lf 10805813393) (lf 15906611405) (lf 3359023) (lf 10805813393)) (node (lf 12550791339) (lf 712729) (lf 3506545) (lf 12550791339))) (node (node (lf 1400987) (lf 11437260579116744491030) (lf 127558852821158) (lf 133051511095326)) (node (lf 10404224882845128286226) (lf 1745101) (lf 134705476960436) (lf 14630559834)) (node (lf 1368103) (lf 113813011087502) (lf 3244349) (lf 1368103)) (node (lf 1433647) (lf 121510733439179) (lf 3359103) (lf 1433647))) (node (node (lf 43433863667727) (lf 12416639145) (lf 1630362445917274154) (lf 15369355310)) (node (lf 6936696433977169445004) (lf 7047028807) (lf 3293443) (lf 128658296356966)) (node (lf 1384489) (lf 63228026216531) (lf 3539279) (lf 1384489)) (node (lf 1450033) (lf 6241755165) (lf 119856431841296) (lf 1450033))) (node (node (lf 7674638256168252833928) (lf 68723570860085) (lf 130307833233612) (lf 113262180548666)) (node (lf 88521357615247) (lf 15772262603) (lf 3490079) (lf 88521357615247)) (node (lf 15637881001) (lf 14832804051) (lf 3162467) (lf 15637881001)) (node (lf 63225610002451) (lf 6375989279) (lf 14362001432) (lf 63225610002451)))) (node (node (node (lf 4764917767) (lf 16443154611) (lf 1876195) (lf 10469998620)) (node (lf 12215107735) (lf 1515697) (lf 2007157) (lf 13825253454)) (node (lf 417827) (lf 43435743043599) (lf 3309875) (lf 417827)) (node (lf 1417261) (lf 991305) (lf 3309941) (lf 1417261))) (node (node (lf 10537279629) (lf 100617327796375) (lf 8121032807) (lf 12482723875)) (node (lf 12550643867) (lf 1630279) (lf 1711436585663037532) (lf 133055537627226)) (node (lf 30239724199943) (lf 5436465225) (lf 3178821) (lf 30239724199943)) (node (lf 11142112670088899674150) (lf 990912328639266970) (lf 3473791) (lf 11142112670088899674150))) (node (node (lf 13892722831) (lf 32439015923739) (lf 129758144315562) (lf 102266795671606)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 3482023) (lf 15704457322)) (node (lf 3825606697) (lf 120410953392339) (lf 3359067) (lf 3825606697)) (node (lf 11879702701) (lf 121510733389981) (lf 128652524994576) (lf 11879702701))) (node (node (lf 5570224147) (lf 11658617006051033448476) (lf 7047094321) (lf 15369453626)) (node (lf 87421510402190) (lf 15772377291) (lf 3260709) (lf 87421510402190)) (node (lf 32438747504683) (lf 14832803989) (lf 3408231) (lf 32438747504683)) (node (lf 133602945179827) (lf 663585) (lf 15435874328) (lf 133602945179827)))) (node (node (node (lf 13423149193) (lf 12685058197) (lf 1892455) (lf 102265185058846)) (node (lf 17044376608787) (lf 581699) (lf 68727329415253) (lf 133054732320846)) (node (lf 10773348927599370633250) (lf 12322848423588720590862) (lf 3473719) (lf 10773348927599370633250)) (node (lf 4094042157) (lf 1794139) (lf 3449251) (lf 4094042157))) (node (node (lf 112710479126669) (lf 100617260679318) (lf 8121032777) (lf 15435874339)) (node (lf 14698143899) (lf 98531217821732469624815622) (lf 778303) (lf 15436914790)) (node (lf 88859811120682653817520134) (lf 663629) (lf 3342661) (lf 88859811120682653817520134)) (node (lf 97318524510375) (lf 6241869901) (lf 85771570872336) (lf 97318524510375))) (node (node (lf 13892837519) (lf 11584834533905444192282) (lf 8389501035) (lf 119858981978166)) (node (lf 18144022454287) (lf 1663051) (lf 3211529) (lf 18144022454287)) (node (lf 11879653543) (lf 119861130461395) (lf 3342685) (lf 11879653543)) (node (lf 11879686289) (lf 121510263619740) (lf 10469212184) (lf 11879686289))) (node (node (lf 1237015) (lf 12685107357) (lf 202317119488048) (lf 12483231802)) (node (lf 18144022437905) (lf 5436448781) (lf 3211559) (lf 18144022437905)) (node (lf 10994520702001000833058) (lf 14430126278) (lf 3391851) (lf 10994520702001000833058)) (node (lf 133053122248883) (lf 106993846205060452603936802) (lf 1015832) (lf 133053122248883)))) (node (node (node (lf 1663117) (lf 30239992635415) (lf 1612345298024710182) (lf 10604027934)) (node (lf 32437673615379) (lf 630857) (lf 112434528969722038816768052) (lf 15369683030)) (node (lf 1482925) (lf 114363102478534) (lf 3473723) (lf 1482925)) (node (lf 15906250925) (lf 12765570287955625001034) (lf 3375485) (lf 15906250925))) (node (node (lf 43432789811215) (lf 66524279136281) (lf 1925227) (lf 100067235512366)) (node (lf 51131384569883) (lf 126457663258823) (lf 3195139) (lf 983141)) (node (lf 127005875364007) (lf 114912858284177) (lf 3342667) (lf 127005875364007)) (node (lf 792729753094504590) (lf 68725718605853) (lf 100065222246416) (lf 792729753094504590))) (node (node (lf 7674566190327676371080) (lf 846779546229620890) (lf 8389501005) (lf 128655075131446)) (node (lf 86441664369572614550798350) (lf 12175256455500821782594) (lf 3490077) (lf 86441664369572614550798350)) (node (lf 12416589993) (lf 7852433491) (lf 3473761) (lf 12416589993)) (node (lf 63225610018867) (lf 778271) (lf 12214255640) (lf 63225610018867))) (node (node (lf 47830836387863) (lf 4228341807) (lf 1666395641519816754) (lf 14630469699)) (node (lf 2214830097) (lf 15906480331) (lf 3162411) (lf 2214830097)) (node (lf 129204361732267) (lf 118211594469526) (lf 3285391) (lf 129204361732267)) (node (lf 4094074931) (lf 128658297356515) (lf 102265050841116) (lf 4094074931))))) (node (node (node (node (lf 2617368583) (lf 12416622771) (lf 860261) (lf 128653330300956)) (node (lf 47832447049751) (lf 1548473) (lf 134156727894194) (lf 1015875)) (node (lf 88521290514576) (lf 1695823) (lf 3457327) (lf 88521290514576)) (node (lf 129205167055019) (lf 991317) (lf 3359091) (lf 129205167055019))) (node (node (lf 1663131) (lf 101717107957927) (lf 127558852591782) (lf 10604183582)) (node (lf 10404369013426366930962) (lf 1876173) (lf 8121131113) (lf 15369715802)) (node (lf 30239724216359) (lf 1712209) (lf 3309885) (lf 30239724216359)) (node (lf 26941189349391) (lf 120960977617098) (lf 3383707) (lf 26941189349391))) (node (node (lf 9961593105863934074886) (lf 101717040857256) (lf 1630361895557480490) (lf 128654538260526)) (node (lf 8117288054694580748428) (lf 663625) (lf 3326211) (lf 133056342933606)) (node (lf 3288670247) (lf 63228026183699) (lf 3162451) (lf 3288670247)) (node (lf 3288719405) (lf 8389369885) (lf 9664503824) (lf 3288719405))) (node (node (lf 1543675923) (lf 68723570860077) (lf 130307430383788) (lf 117660227125306)) (node (lf 87971601793174) (lf 129207314800843) (lf 3522847) (lf 87971601793174)) (node (lf 15637749897) (lf 16443416787) (lf 3309923) (lf 15637749897)) (node (lf 92487031301390908245950482) (lf 778333) (lf 14630469656) (lf 92487031301390908245950482)))) (node (node (node (lf 4765048839) (lf 12685090997) (lf 1908965) (lf 10603487262)) (node (lf 14362591383) (lf 1515681) (lf 68727597867123) (lf 15369617486)) (node (lf 811043) (lf 12322848423588720623686) (lf 3359031) (lf 811043)) (node (lf 3288703019) (lf 598041) (lf 3252619) (lf 3288703019))) (node (node (lf 11611021453) (lf 101167352135846) (lf 7047274569) (lf 13825064995)) (node (lf 14698127515) (lf 43435608825863) (lf 1711436585663037500) (lf 14630715482)) (node (lf 56628540203047) (lf 663631) (lf 3195205) (lf 56628540203047)) (node (lf 11142112670088899674126) (lf 120410617757850) (lf 3506559) (lf 11142112670088899674126))) (node (node (lf 113810124972175) (lf 11584834534455804051498) (lf 1062978719843958954) (lf 12214362166)) (node (lf 8117414157133615890572) (lf 15638077641) (lf 3514795) (lf 15704490090)) (node (lf 7046832169) (lf 133605092925651) (lf 3391835) (lf 7046832169)) (node (lf 97318524526737) (lf 121510666338508) (lf 133050571571216) (lf 97318524526737))) (node (node (lf 3422773267) (lf 11658900734476825231388) (lf 202317388120144) (lf 126456320278586)) (node (lf 1318945) (lf 5436448843) (lf 3309861) (lf 1318945)) (node (lf 58827026571307) (lf 1761367) (lf 3424615) (lf 58827026571307)) (node (lf 133603213615283) (lf 1585318752055590944) (lf 15704342552) (lf 133603213615283)))) (node (node (node (lf 1171597) (lf 16443220149) (lf 1612345848116297798) (lf 113260301500446)) (node (lf 32437673631771) (lf 614467) (lf 68727329415221) (lf 13825409102)) (node (lf 1417385) (lf 12322848423038629232654) (lf 3522871) (lf 1417385)) (node (lf 7315267629) (lf 51133398278171) (lf 3473785) (lf 7315267629))) (node (node (lf 918828892453732493) (lf 1515577) (lf 8121032745) (lf 15704342563)) (node (lf 120409073901723) (lf 118211393167559) (lf 25636356158) (lf 15704342629)) (node (lf 100617059377319) (lf 663625) (lf 3211591) (lf 100617059377319)) (node (lf 97318524477583) (lf 8389369947) (lf 86871082516496) (lf 97318524477583))) (node (node (lf 13892968591) (lf 103366643826858) (lf 7315742797) (lf 12214640694)) (node (lf 18144022421519) (lf 50033081294923) (lf 3244303) (lf 18144022421519)) (node (lf 12416524455) (lf 133055269994707) (lf 3318163) (lf 12416524455)) (node (lf 11879653521) (lf 778331) (lf 10603446296) (lf 11879653521))) (node (node (lf 17044108140563) (lf 12685058205) (lf 1990771) (lf 12483264570)) (node (lf 2214846489) (lf 7315628109) (lf 3309863) (lf 2214846489)) (node (lf 10994736874783114616866) (lf 118211594469526) (lf 3457387) (lf 10994736874783114616866)) (node (lf 133053390684339) (lf 106994141352965631956762658) (lf 86871887822876) (lf 133053390684339)))) (node (node (node (lf 1269903) (lf 11437260579666835947558) (lf 128108608643271) (lf 15369224222)) (node (lf 50029859659795) (lf 11953940565911115726914) (lf 112434676557187076642734132) (lf 128657222615126)) (node (lf 1876141) (lf 936862535504150670) (lf 3506491) (lf 1876141)) (node (lf 15906349229) (lf 12765570287955625000986) (lf 3391869) (lf 15906349229))) (node (node (lf 43433863553039) (lf 66524279119897) (lf 59930564976683) (lf 11677491246)) (node (lf 85837127663781805736280084) (lf 126458200129735) (lf 3227907) (lf 1876088)) (node (lf 100067236446375) (lf 114912791199944) (lf 3359055) (lf 100067236446375)) (node (lf 96768768688270) (lf 8389369941) (lf 102264245534736) (lf 96768768688270))) (node (node (lf 7674638247921714299016) (lf 102816283967642) (lf 8389500973) (lf 12214796342)) (node (lf 86441664369572614550765582) (lf 12175328513094859710530) (lf 3359007) (lf 86441664369572614550765582)) (node (lf 11879653513) (lf 761941) (lf 3490145) (lf 11879653513)) (node (lf 63225878454323) (lf 6376087631) (lf 12482723864) (lf 63225878454323))) (node (node (lf 47832447000599) (lf 4228341791) (lf 1666395641519685682) (lf 1876035)) (node (lf 2214797329) (lf 14832771277) (lf 3244331) (lf 2214797329)) (node (lf 12550774955) (lf 712789) (lf 3375473) (lf 12550774955)) (node (lf 7852171315) (lf 133056343867619) (lf 113260167282716) (lf 7852171315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3a36ac35306e9 0x1b6619786d787b6 0x1b6e084810f0831 0x1b7619282c90641) (w 0x137a36fc5a70ad5 0xe442f646e18b4e 0x1b22372c42d0dc7 0xfec21146e38dc6)) (q (w 0x14162d385048dcf 0x1ba635480a10cdd 0x37c375c6e10ab1 0x16be2d784b68ddb) (w 0x1bc627286ef899e 0x169425b46f381be 0x1bde2c886f589a6 0x1be62ac85a70b49))) (q (q (w 0x169c28c46fb896e 0x1bf619c85ca8a33 0x107437fc4cd0ae1 0x1c0e0ab82308e03) (w 0x12aa382c2e7074d 0x56c21d46f78dee 0x1c261a983a68e0f 0x1694385c5a70afd)) (q (w 0x10b425b84750b4b 0xc9436e82be8e1b 0x139e26884e6857f 0x1184298858f0af5) (w 0x61c0e14461853e 0x15ee09781ac8a63 0x95a387c5050afd 0x160c271471183e2)))) (q (q (q (w 0x1d411847138a0e 0x1c5e05080dc8e2b 0x1c661eb83dd0c35 0x1aa238dc173035d) (w 0x3b238ec69b0576 0xd3c1bc471f8116 0x1c8e10984a48e43 0x1c9624d8265095d)) (q (w 0x1c9e0e4843708e1 0x15aa394c2c906f5 0x106c2b5c46f0e16 0x1132385c455085a) (w 0x81c0f9472b8046 0x134c2ac83ee8e5b 0x1cbe06f84df89be 0x3a2398c13d0849))) (q (q (w 0x14c325473380b2 0x1cde269859c8e6b 0x150239cc5610abd 0x93411245418b06) (w 0x150e2b085428e77 0x1532265c4cb0a25 0x168428d45138b4e 0x2b405786688a9b)) (q (w 0xa7c26485348e7b 0xaec18e473f89e2 0x16ae2d584b68e83 0x16723a1c4cd0a0d) (w 0xf5c35847458a0a 0x143e2d3850e8e8f 0x16b23a4c1d904a1 0x141e25b85070b06))))) (q (q (q (q (w 0x1344284474b8362 0x1d360bd81be8a13 0x13923a7c5a10b3d 0x73409144cf899e) (w 0x1d46361864b09cb 0x13b40f484c30a15 0x1d440e8864a8987 0x142e34e812289db)) (q (w 0x48a325c52d053d 0x132427847518d86 0x15c0e144c9822a 0x1d4e02980e889e3) (w 0x1d562068413090d 0x1d5e12c802504ad 0x1d66059805301d9 0x14423adc1870899))) (q (q (w 0x144611282510a9a 0x112a3aec3f30bd9 0x169c29f475f87f6 0x153a3b0c5590a7f) (w 0x8c18e47638b42 0xba41d347658646 0x1da609e84268ecf 0x106a3b5c13d0385)) (q (w 0xf7430c476d885a 0xf74310476f87b2 0x1dce1f986228ee3 0x1dde1ee87758c4a) (w 0x12123bcc3dd0c3d 0x6fa3bdc40d0826 0x37a3bec057030a 0x1dfe14281b10e26)))) (q (q (q (w 0x119a2c0c4cd0b01 0xd023c0c4110602 0x15ca3c1c2a3054a 0x5cc12947858b4e) (w 0x474123478784d2 0x16542c54789822e 0x169e2d385868b17 0x1e2e32a812f0d51)) (q (w 0x161a3c6c5a70afd 0x83c12c45878e6e 0x1d3c2c9420f840e 0x143e287859c8b27) (w 0x13a439bc5990971 0x5bc3c7c1150002 0x1e4e24786268f23 0x16422c4c5a10b11))) (q (q (w 0x6ca3cac47d0b4e 0x1e4c314479782e6 0x12ec25c80008f27 0x12ee08080e88973) (w 0x134e26985730885 0x19222b9c48f08fd 0x1a523ccc67502e6 0xf6c328479b87b6)) (q (w 0x1e7e1ed86968f3b 0x1a2a3d0c3db0d31 0xdda3d1c3d707b6 0x13442904377855a) (w 0x148622984b289a3 0x10723d2c2e70891 0x10341ff47a7825e 0x1ea628c859c87ff)))))) (q (q (q (q (q (w 0xf1c25647ab84a2 0x133626685148f5b 0x9428ac02708a1 0x8401184508f5f) (w 0xce40e584748f63 0xf6c1ee86168f67 0x1ede38c82e70f6b 0x178a3dcc187037d)) (q (w 0xce423a47bb847a 0x1efe0f184808f7b 0x1f06012802101d1 0x188a3e1c3dd0c21) (w 0x160c2bb47c587ba 0x160e0aa81be8aef 0x15d2266c4cd0ae1 0x134412745718b42))) (q (q (w 0x1c3e38781ae8aeb 0x151a3e3c3db0cc9 0x1a622a3c52d0b32 0x115425947c9891e) (w 0x1f361a983ae8f97 0x15ba3e7c45508e5 0x1c0c0a0456f8b2a 0x1f4615d83248e07)) (q (w 0xc823e9c01f0641 0xbec1d447d580b2 0x1f5e0ec823485f7 0x12ca3ecc1890385) (w 0x5cc22a81af0e8a 0x1641924745896a 0x1c0e38182348fb7 0xa7c00087370a59)))) (q (q (q (w 0x76c0f0878e8a5b 0x1f7610b84a48e6f 0x97a3efc04901d1 0x9cc12d47e183e2) (w 0x1cfe39f81148fc7 0x1a4a1fec40d07f9 0xf6c32047e587b6 0xf4415283d28fcf)) (q (w 0xf4e2b0858487a3 0x12123f4c35306f1 0xd441d487eb86d6 0xc76173831c86a3) (w 0xeba261c4c30229 0x10841ff42fb85f6 0x1fbe2d084e08fdb 0xe743f8c7630b51))) (q (q (w 0xf5c1db87f3896e 0xb5e16b852c8feb 0x1fde16782c9084d 0x1fe61d48027074d) (w 0x523fdc4550881 0x58e0b182cd859a 0x1ff6050827f01b5 0xe843fe87ef0a9d)) (q (w 0x2641d0454f8142 0x85c12b47ef85b6 0x25c06d4217841a 0x5403247ff84fe) (w 0x200e15d837c9003 0x70a402c3b70741 0x9c3e945838b06 0xf4e1e9855e8fa7))))) (q (q (q (q (w 0x11ba2afc1f1090d 0x3a2403c42f066e 0x81c24448098156 0xcbc237480b8426) (w 0x1f860c587e0901b 0x12da407c6f10ff9 0xe442ed48118b52 0x167c2d085a89027)) (q (w 0x16a6256859f896e 0x18f229ac535053d 0x204c324463d8506 0x1bbe3778552902b) (w 0xc9240bc05501d9 0x16b425b481980aa 0x15ae2b584168b5b 0x12dc12a84d10b61))) (q (q (w 0x145e295851684ab 0x14ae25b82210b62 0xdd240dc5170449 0x834252481d857a) (w 0x8ba40fc4850916 0x4640a048218282 0xfec40f4823845e 0x209e04380da904b)) (q (w 0x105a2d2c5a5096d 0x9141174829885a 0x114401283aa9057 0x108c3838428905b) (w 0x146c2d088108e0f 0x113a2d0c2530a37 0x2841d042e585ca 0x14ce299829e889f)))) (q (q (q (w 0x1212417c3e1096d 0x65c230483187e2 0xc4c3b083ee832f 0x151e2a3829e88c3) (w 0xeba2a9c5610aa5 0xa422448338172 0x94241bc44b106b 0x18f4308451b8a36)) (q (w 0x20bc37c83ee8c23 0x1fc41cf463d876e 0x9d412c46f9896e 0x20be15d83748fe3) (w 0x1d7e3af83fb1069 0x3aa41ac1250831 0x128241cc0e7003e 0x104c25144a18826))) (q (q (w 0x1c8e20987228947 0x10e2252c4130949 0x103c21d4439881e 0x119e20884668877) (w 0x1f72232c41108c9 0x42c0bb47dd86d6 0xad614a82b482ef 0xb7a170c29705c1)) (q (w 0xa5c16e42df852e 0x127e205849e85bb 0x7a224ec40b0939 0x4340f341e9821a) (w 0xd2614c834883cf 0x5d21a5c2990695 0x42409a41758216 0x4ce0848132826b))))))) (q (q (q (q (q (q (w 0xfda159c2950565 0x43c1fa43f7821e 0xfe608783f887eb 0x1f623fec3e10ff9) (w 0xf5c402483b80a6 0x209e1418826900b 0x1e42288c27b0a21 0xa5c16b47918216)) (q (w 0x18f61ee863c85af 0x207ac0f50ff9 0x131c00044c5898a 0x12f625e8000898f) (w 0x225fc4bf0001 0x13a408a40018982 0x13a627581148983 0x54a08ac4ef0229))) (q (q (w 0x14bc14f415389f6 0x12de2d884b6853f 0x13720a9c59502a5 0x16642b244dd8ac2) (w 0x13be2cc84f289d7 0x12f2279c59909f9 0x166c14f44bd8b36 0x12fe2c784be853f)) (q (w 0x2274c58f09d1 0x155c26240018afa 0x13ee2ab8532898b 0x140a27cc52909f1) (w 0x14a426344fd8a52 0xfde14d83f6898f 0xfe21fac29b07e9 0x10141fb43f98536)))) (q (q (q (w 0xfd620283f487ef 0x10021fcc40507f1 0x104c3ee4401881a 0xf8e1f188268a07) (w 0x153a294c27d0f0d 0xb6c3f9452f87c2 0x153e163873e8a67 0x14322abc5a508e5)) (q (w 0xd943f54561898a 0x121c1b3848a8acb 0x163e2bb85ac8afb 0x2a40748017018d) (w 0x16662d2846e8b2b 0x20c22cdc3bd0fdd 0x129424445a58686 0x32c10a80728b63))) (q (q (w 0xd0c2444215818e 0x1bc637880da8f0f 0xea22abc4550aad 0x15b23eec0930686) (w 0x664233456d8e9e 0x1fbe22484510fd7 0xdd4417831907fe 0x1fce03a837a8633)) (q (w 0x1cfa38ac1d90e29 0x11ba413c45f08ba 0xb9c3f7483188aa 0x20f61a183788fdf) (w 0xd2a15ac5370569 0x494212434b8a8e 0x11d40a684aa8a8f 0x1154256483f886e))))) (q (q (q (q (w 0xab41a183749083 0xdd2421c6d9073a 0x1264256484586b2 0x21261fd8448908f) (w 0x212e18a8005098d 0x2bc426c2ed0755 0x21462b383f4909f 0x65a429c0af0755)) (q (w 0x10b4237847505ee 0x2156156837a832f 0x215e17b82f10881 0x1f32420c48f1081) (w 0xb541894859815e 0x2176246848690b7 0x217e21482cb0849 0x208e25287231045))) (q (q (w 0x97c12d820903e9 0x137e26f80da90c3 0x62c431c0ad04b5 0x1224049874890cb) (w 0x60412d48678752 0x1174237486984e6 0x2112195c32b10d7 0x20f2422c2a30572)) (q (w 0x7c4117483d80ea 0x21761f8885c90db 0xf361e683cb0555 0x112422883050fd5) (w 0x21be37d83ee8fd7 0x109210ac3690429 0x81c0fb4369827e 0xe9a438c2350466)))) (q (q (q (w 0x7d412b435786ae 0x1304279817490e7 0x21d6215842289e7 0x210e29f85131085) (w 0x20c243bc2ff0555 0xd542424831865e 0x21e60f8882086ab 0xd5a43dc0d9073d)) (q (w 0xd5e3f787eb054a 0x3a243ec2bb0845 0xfcc20b487f809e 0x7fc24f4881855a) (w 0x1c1224fc47b0902 0xc821b3c36b06ce 0x8c1914883809a 0x21ba442c2bb0e82))) (q (q (w 0xb9c1ab4887864e 0x125c0ee847c86af 0x22261758740892f 0xbac22880210641) (w 0x223617487409117 0x14da447c48f0961 0x4ac20c4891853e 0xb54190412b8866)) (q (w 0x13ec2c6849c8867 0xc821b0c20506c2 0xd84256449d85d6 0x9c07443618966) (w 0x1d9244ac3251127 0x8240f94897856e 0x226e16a83249133 0x11d244ec3010555)))))) (q (q (q (q (q (w 0x10b423a489f87a6 0x228e0ec822e9143 0x209a452c04f01d5 0xe7a453c49b0932) (w 0xfec38348a98136 0x129408e84669157 0x22be05480e8915b 0x22c632f83910bb9)) (q (w 0x197a459c18704bd 0xfec22848b58722 0x22e60e981c0916f 0x22ee21a8437104d) (w 0x131245ec09d098d 0x82412f48bf813e 0x196409148c184b6 0x2316058825a9187))) (q (q (w 0x177243ac3f110e9 0x15c192407d80fa 0x160c0a181c2918f 0x1fb2465c1891193) (w 0x7bc12b47ed88ee 0x1840af82cc919b 0xb4c400415f80ba 0x12b2467c06502ce)) (q (w 0x16943fd48d1894e 0x4e609c81ba8b4b 0x372469c09b0a51 0xc9246ac09907c2) (w 0x1ed43b782bb003e 0x236607e85f691af 0x122425981d90f55 0x113418c84530f57)))) (q (q (q (w 0x4940e281bc8633 0x14a420e87cf0f86 0x1ddc28c86df0b02 0x1f2c2b2859d0b46) (w 0x9a418c87c507fa 0xc6c05c80250c2a 0x18a42fb8771055a 0xf3404988d706ea)) (q (w 0xe9c1d783b106d6 0xaac1a68327096a 0x1de43b787b50e32 0xcf438c87b505d2) (w 0x1f2a0dec7b50676 0xc6613485290f52 0x6f60de88830f69 0x6f218dc3af0e31))) (q (q (w 0x6f638c87b505d2 0xd023b8c3750edd 0xc6c3e988db85fe 0x1ed43b882b7037a) (w 0x1c643da87670ede 0xc6e3da871905d2 0x10b423d878d08dd 0xce422a86270f26)) (q (w 0xd0c1a986250eee 0x1c643b787c50636 0xc6e31481bd0b6e 0xadc15583011115) (w 0x1ed4224876f0ef2 0x1e0418e447b8f6e 0x1124228819908f6 0x1dbc1a9834d07fe))))) (q (q (q (q (w 0xc763db87190f6a 0xffc22982690f55 0x2e4228844d0c2a 0xbfc1558367004a) (w 0xebc04983b1096a 0xadc1e685f70f6e 0x1ed4382876f06ea 0xebc3e987790e32)) (q (w 0x18a418d87b7063a 0xc6e20a87190f6a 0x11342bf845308e5 0x72c0d884010a0a) (w 0xba438c431d90fa 0xf341ea44498f6a 0x11341d5834d060a 0x1fdc214840106ea))) (q (q (w 0x235c3e687410ef2 0x112419280210e32 0xc6c310876f0576 0xb3c18e447b8f6a) (w 0xc9c1d582ff0556 0xaec19280390e82 0x16dc3bc84b50f9a 0x8438c88d7037a)) (q (w 0x112419280570f86 0xc6c310876f0576 0x6f623d81250f6a 0x18840de834d105d) (w 0x1c643da876f0636 0x133420e41bd87ba 0x1f3c0b9870e8637 0x112614881c0863b)))) (q (q (q (w 0x97a23dc291037d 0xd9443b44cd845a 0xb2616483af0756 0x7ca282c7db0faa) (w 0x18962458485041a 0x11ee075802508f5 0x12ea22dc45b095d 0xaec46444bb8152)) (q (w 0x9c01287db0e1f 0x2d4074471981d2 0x1e8c3b8c1bd0edf 0x122a3bbc1bd00a6) (w 0x834245477986a6 0x122a106c353090a 0x1eae1a9820d03e6 0x1dda3dac18510c1))) (q (q (w 0x11260de80530892 0x1ede3d180b50379 0x1b543e1c42107f9 0xe443cf47c58f56) (w 0x89428787ca8f3f 0x1e6c2ff81e304d2 0x12d41f387c50202 0x1ddc3d183d90d12)) (q (w 0x1d422481250436 0x1edc0de805301da 0x1a643f283db0cca 0x30c01b43e787b6) (w 0xeac0158305033a 0xbb40c4844d037e 0x1ddc3d1810307ce 0xae0de87b700a6)))))))) (q (q (q (q (q (q (q (w 0x61401bc28b04b5 0x1ddc3db802b0187 0xf9e029871e8057 0x6f4015879d0f6e) (w 0xae1ec83db0d12 0x22c34e82e90a09 0xac02c80ed07b2 0xdcc1d74449837a)) (q (w 0xba43ed805901da 0xac02c80ed0122 0x6f405a8449037a 0x16423d80ec8893) (w 0x892076c1bd0056 0x1ab40f183f30636 0xff408c81f30916 0x1c7415d83730286))) (q (q (w 0xa435587db055a 0x6fc33481250312 0x12d4148877d0382 0x22c32a807500b2) (w 0x11241ec869b01da 0x1c640de802b07ae 0x112434d80ed0116 0xf641eb802b00b2)) (q (w 0x15444a402b837a 0x10a40ad813e81db 0x10b4357413f8846 0x179c1c886ae8637) (w 0xf52282c3d70893 0x178a1eac44d060a 0x10a2287c3db0f3e 0x154287469d8576)))) (q (q (q (w 0xab420e4719837a 0xc9416483208eef 0x1c643b885048593 0x1dc615d813e8e33) (w 0x4640ab81f70461 0x17123cdc8710282 0x1d0c0d681030396 0x1c640de84b50a3a)) (q (w 0x14761eb802b0c86 0x5cc28e85290e8d 0xf5c32180930d56 0xc6c2b5451d8056) (w 0x114422683f108a6 0x1c74097851d0637 0x1f4c1928327055a 0x190c013802506de))) (q (q (w 0xf5c33480a90c02 0x6f4059802b016a 0xc6e193831a8ad7 0x1474092828f0465) (w 0xc94156871d0636 0x9c012836f0fa6 0x2cc33480a90c02 0x38c05a856b0caa)) (q (w 0x38e1eb81bd0e32 0xc6e14a88910565 0xc9419082b711b5 0x1c6417483ab0206) (w 0x38e28281bd01c6 0x6b2282c58908fd 0x78c10f451d8a12 0x103c43e86b48ad7))))) (q (q (q (q (w 0xaec1bd471d881a 0xb8e17183208e8f 0x1e3e14d84050f1d 0xfd23cec2bb084d) (w 0x38c287479f825e 0x4041ed85fe81c7 0x143e38c81bd04d2 0x119a3dbc7eb0755)) (q (w 0x123c25547c5833e 0x1fde1ed85c28fab 0x96c3e3850f0e89 0x4041ea828b0fca) (w 0x1fdc0e580210072 0xec401587e70092 0x8c3d180e50756 0xebc1a681bd0e32))) (q (q (w 0x38c3d1802301ca 0xae3d081bd0e32 0xaa1a6c729112d 0xae0de80e300aa) (w 0x38e2f283910d41 0x10ca015c3d90056 0xec41d541bd864e 0xf663f5882c87ab)) (q (w 0x93a219c593095d 0x143e13d81db04ca 0x48a2c9c1250fad 0x13d409a47198346) (w 0xbf42284745897a 0x1142db42fd8896 0xec2e1403f807e 0x184a01fc03f0c2e)))) (q (q (q (w 0x1bca3d0c2850502 0x25c2ff47a3808a 0xc4a3e3c6650c2e 0x17c01f47d7865e) (w 0x112c3e2825a8fcb 0x15d425b47c585fa 0x5d426285008aeb 0x1fde35d81228fcf)) (q (w 0x48a272c1d109c9 0x7c0df482d8cda 0x18463d0861090e3 0x48a3d0c87104b5) (w 0x1e54255461f8c3e 0x10b421984aa8f2b 0x15f4391443388aa 0xb6c2304877890e))) (q (q (w 0x6ea230c4b50662 0x1832448c15d02ae 0x175244ac3b70772 0x19d244bc60b0722) (w 0x23762ef88d78722 0x237e416827b1185 0xc3a13dc27b1161 0x2cc074430f85b6)) (q (w 0x190c140865491c3 0x18041e386b091c7 0x1f2434a48e5912a 0x1ab624786ac8f93) (w 0x2cc074802104b5 0x23a614088b091cf 0x2182475c3f30cb5 0x24407348ed8042)))))) (q (q (q (q (q (w 0x8c3e648ef8c22 0x184407488ed11e3 0x1d3c29048ed91de 0xfbc323855b089a) (w 0x190419c80fd08c2 0x1cd444a85f90b76 0x8401180550092 0x22c407482810072)) (q (w 0x184425a826104ea 0x184447388ed11c6 0x175a230c6110166 0x118225ac5dd0506) (w 0x148625a846180a6 0x12d629088e10969 0x148630f82831185 0x1e1a230c46101d1))) (q (q (w 0x2cc23045bb891a 0xa0c45a84b488c3 0x190604683788bf3 0x12d4323c3910c4d) (w 0x6fa230c4610bf2 0xcfa25ac1850096 0x153a2fcc301059e 0x6540a6820105e6)) (q (w 0x11c425784ad08de 0x153e19783ee829b 0x55c44880210381 0x10b4238415d82ba) (w 0x224616d861a8f0f 0xea245ac2db0741 0x11542cc48c38162 0x23860b984428b33)))) (q (q (q (w 0x175a476c3b70c35 0x1292477c5f701f6 0xc822bec4870afa 0x1c042d648f385ce) (w 0xb3c21d470187e6 0xe0c1c285f2859f 0x161c25740e381c6 0xdd4165881c8b0f)) (q (w 0x15b62b6841891eb 0x6ea47bc3850bdd 0x7dc11748f98042 0x23f632385d691f7) (w 0x22c1f3805308f5 0x9ec13f88fd01c6 0x70213dc27d102a 0x1fc2eb427d91f2))) (q (q (w 0x11ee059871e87cf 0x23e61d883a911c9 0x194247fc32f0ca1 0x1f43294901808a) (w 0x113e1f0844e80fb 0x1c5a2cdc3df0b35 0x43c3c743e187c2 0x1c5e3bd881e8ca7)) (q (w 0x1f9a1a5c2990695 0x1024413478f8216 0x207e20388ba8fcf 0xf82413c409114d) (w 0xf6c3eb427f84fe 0xf6e1ed854e87c3 0x11a299c3df0a65 0x177a2a7c4bf09ae))))) (q (q (q (q (w 0x229e32687d780f6 0x106245dc3b10751 0xb9c164490387e6 0x9141218122920b) (w 0xe409281c0920f 0x103420888369213 0xaf615e837a9217 0x21c2486c029057d)) (q (w 0x217c21d490f804a 0xab43b4443b884a 0xa419047698856 0x1b2c21686d290bf) (w 0x244e01481be9223 0x119a48ac0ff0bad 0x48a17ec44b05fa 0xbac15f49178d7e))) (q (q (w 0x246e16d84469233 0x5248ec1870f41 0x9c43ab42d385a6 0x906120873e923f) (w 0xff239fc1f110ed 0x21b4490c57d0276 0x15b4257492383e2 0x21b22b6c45507e6)) (q (w 0x241a492c87902aa 0x123c3614907881a 0x48c493c6bf0d76 0x24ae20681229253) (w 0x1a52496c1eb0245 0x11c2199c5cf0666 0xfcc216847d0f1a 0x1a560c884f28b9f)))) (q (q (q (w 0x13a6274852504d9 0x149647e82831161 0x96a3c6c48f0cbd 0x10b4255492f804e) (w 0x24ce14887a09263 0x131a49ac3530909 0x1e42634095812a 0x24e614188fc926f)) (q (w 0x20ca49dc2eb08a1 0x75c496493d85da 0x13940dd493f83aa 0x250e22a85ce9283) (w 0x15b6247842d0ad9 0x251617e819d0895 0x22ea0b0c1610875 0x8442f48bb8686))) (q (q (w 0x8cc09d892c90bf 0x167c44749478462 0xe7c2dd84b08b3f 0x1bd42a9859d0b77) (w 0x10b420c49498b5e 0x167a3bac7751297 0x74409c494d8056 0x253e0f182208273)) (q (w 0x1f322c3c58708f9 0x177a4a8c0250052 0xeba4a9c27b08c2 0x17ac09149558046) (w 0x256635c812292af 0x9144adc92b0af9 0x257e347812292bb 0x2586348812f0ca1))))))) (q (q (q (q (q (q (w 0x37413f80970c01 0x9ec140864c92c7 0x21c03d85e492cb 0x19340b9865c8bcb) (w 0x25a603a837892cf 0x16ca4b5c3910be1 0x15aa07ec0fd01f6 0x179403e456b84f6)) (q (w 0x179603d85ec80fb 0x1ad4091496d825e 0x25c616a844492df 0x1b5228ec51d096d) (w 0xba447a42cb8596 0xaac2b286d5083e 0xea417d87cd0596 0x11437642cb86a6))) (q (q (w 0x9ec2d642fb87b6 0x146e13d851a883f 0x45247ac1810e21 0x80e20581490406) (w 0xf3a3bfc0450efd 0xd606480c5006a 0x1c624b9c28511f9 0x1b1238cc021002e)) (q (w 0x6c438d865d025e 0x25de22a88e092eb 0x25e612b82270375 0x5fe139817f0e21) (w 0x1c460d0819d00c1 0x3724bdc1250875 0x1bd24bec0a10076 0xefc27d497f8056)))) (q (q (q (w 0x21ae19a886a9303 0xbf44a2819f0f41 0x20da0cfc1870896 0x5ac4b8444b88a6) (w 0xf0c1df853492e3 0x15f40c58216877f 0x260210bc55f03e2 0x4f413e49818786)) (q (w 0x26162b383f69307 0x260c398813d02c1 0x6bc003813482c3 0x25c412d4135835a) (w 0x4ca0d6c0b10756 0x1f430c47318016 0x261e4c088d092e3 0x262611d82390991))) (q (q (w 0x4d2256c9810959 0x13c209ac4c109de 0x6240df44ef8312 0x21ba4c5c7b109e3) (w 0x134c2c8498d8772 0x1d36025874c89a7 0x110a4c7c2610525 0xedc1f749918aee)) (q (w 0x265602b81be9327 0x14d23b4c7690629 0x260442349979312 0x11bc435833709f6) (w 0x261a423c59d0afe 0x211e2ce8847086a 0x211c4c3c7250229 0x11544bb87850b3a))))) (q (q (q (q (w 0x2a43ef4847838e 0x24ce14589329333 0x239e13a810111cd 0x266e22a8991083d) (w 0x10fe259843f0741 0x16ee3a787630b75 0x107a4cec9810229 0xce44c9499f8b02)) (q (w 0x268604284b89327 0x19c00282c70a59 0xfbc25882f506c6 0x30405f80dd01b6) (w 0x137426787390b3a 0xf1c128851f0a32 0xf7413d8269012e 0x2841db84de80cf))) (q (q (w 0x22a205fc3dd04f6 0xce423940c18772 0x1b7446d832085eb 0xf7613d898c86c7) (w 0x137611d8127043d 0x14660d980d90449 0x147e470885d095d 0x130442ec09d0971)) (q (w 0x1464133812d024e 0x142412a824f0a1e 0x9ec25b84d10a2e 0x236e04089a08a1f) (w 0x15d613d81730ae9 0x4541fa849308f9 0x104262498d8ace 0xedc05085ba9343)))) (q (q (q (w 0x16ee13d80a10e92 0x1bc23a4c3f31335 0x11413f49a38e2a 0x269e13d86f4934b) (w 0x18324d4c13711f5 0x7a2304c609091e 0xedc35741e98ac2 0x61443145618da6)) (q (w 0x12fc26d80a68c1b 0x37c38981b2814f 0x6a40e088148e27 0x6a60e28039024a) (w 0x1be086806f03d1 0x160a0f4c2ad063d 0xedc258486380ae 0x118e231844c9357))) (q (q (w 0x26b619c832f0b85 0x1bca4d7c33910dd 0x240430949b1807a 0xdbc03e83e69203) (w 0x26ce02280de87cf 0x1d2a49dc18b1275 0x104296474b825e 0x23541a3835b05de)) (q (w 0xb1c273839f0742 0x204443784b70ec6 0x1aea1a3c0990772 0xf4c40649b58ef6) (w 0x227c1ed43d387b6 0xedc2e2489f865e 0x23b431449b78ba6 0xf141e0853491db)))))) (q (q (q (q (q (w 0xf160ec851a8783 0xe824dcc13b11f5 0x2044437876305de 0xc9c26f49bb876a) (w 0x26fe050864c937b 0xefa3ccc7990d99 0x136404449c1917a 0x13660f1851a8113)) (q (w 0x29625f84db0149 0x1a4a26dc1250a39 0xedc35549c388aa 0x201413749c58d9e) (w 0xeb61d883ac938f 0x240a455c2a11155 0x3cc4b149c9825e 0x1a2c30d8601008a))) (q (q (w 0x24c433a46018cd2 0x3e42da49cb8cde 0x234c35749cd81e6 0x19d436686d30c16) (w 0x235646a860091a7 0x23664e688d90b6d 0x273633280450c29 0x1ffa4e7c1cb0b85)) (q (w 0x23542fe49d181e6 0x25f24b1c96311ab 0x133c22789b701f2 0x26942eb444f8aa6) (w 0x25f62f185e70bbe 0x274e07b80f30ba9 0xe4434b48ef91de 0x25cc4b149d58bc6)))) (q (q (q (w 0x16fc4d285c492c7 0x10dc084874493af 0x1d160e584750362 0x276635780a10ce9) (w 0x235a4edc6a70245 0x11244ea897d134a 0x17441c885b291af 0x27764d683ee92fb)) (q (w 0x3f42ea80ff0b69 0x22dc0cc884881fb 0x17d41c886d28333 0x18544e688d48b6b) (w 0x23561e3860a916f 0x277e2ff83c70d31 0x27864ee83b70b69 0x275246ac8d50da5))) (q (q (w 0x24524f1c3ef065e 0x3dc2d9491581f2 0x1a624f2c9150b6e 0x89c21d49e79386) (w 0x27ae1db85f493d3 0x27b64db80ff0bce 0x27be34c89c30965 0x314065836d00e5)) (q (w 0xdb604782308197 0x27c608281d50525 0x27ce23a881f08e5 0x85a4fac03b0b89) (w 0x9cc47a421787f6 0x27e649f882093ef 0x27ee09d808f0465 0xeac1d784830fd5))))) (q (q (q (q (w 0x4644dc83fe8fd7 0x1c84116877893fb 0x1dec1fd843b104a 0x1bac4f1482586a6) (w 0xe9c04983b101b6 0x1d417687eb13ff 0x2806412882106f2 0x1b524ffc9ff075d)) (q (w 0xd4c117848b0842 0x36c02287c68dab 0x158c1e684e701be 0x8b421389e30572) (w 0x1fe43f482cb0762 0x1dec4b989ff004e 0x1d43f442cb86a6 0x2072165c6d50596))) (q (q (w 0xde21e6c7230546 0x1f1e24486d58452 0xdac3fc43cd879a 0xd4c5004a038e46) (w 0xd4401389fe9403 0xff41bc871700ea 0xd4c50083518596 0x3dc4b981a501c6)) (q (w 0x122411487e89403 0x280407183531406 0x1d417689fe9403 0xd444ffc35306f2) (w 0x280412280e306a6 0xc721a8c0f712e6 0x280601d83390396 0x8cc03a89bd0fa5)))) (q (q (q (w 0x1c8a4dec0930282 0xec44de87c706ce 0xb9c38287cd104a 0x15943b3436786a6) (w 0x20bc382c3fd0e2e 0x11321b3c35306ce 0x25443e987678f02 0x20bc38282e70f9a)) (q (w 0x38c1a98367022e 0x3dc4b981a506a2 0x1b842ac83da86a3 0x199c34483b7134a) (w 0x18021b3c69b0d46 0x158c27388b70ffa 0x20b41db852e8d13 0x278a297c9db0ea2))) (q (q (w 0x1a264b988e50d12 0x180234dc1cb13ad 0x139c289896310f6 0x1a244f185630ab2) (w 0x1122300c97311ca 0x1b842ac86a393c2 0x24c082803f01ba 0x3364b980cd019e)) (q (w 0x3341e7830505c9 0xb9613c80310306 0x23742da80bf0891 0x256416d852e8e0b) (w 0x234a3e3c9db12be 0x21ee270854d0722 0x273a45bc391122d 0x41440048d3862a))))))))) (q (q (q (q (q (q (q (q (w 0x22ac456480183aa 0xd3c118848706e6 0xb92455c41107f6 0x22ac0f6812300e6) (w 0xd3c1fd88370822 0xfc37686a285cb 0x9dc3e3441192e6 0x1dfc0e2829304f2)) (q (w 0x494208810513aa 0x1bb6118822f00ea 0xfc4d688d30361 0x14fc156880112e6) (w 0x158c2ac87070a12 0xf3c17f89e30542 0x49401880cd0762 0x1cc21d811f04f2))) (q (q (w 0x1bb40f68483116e 0xe141b3834f05ca 0x3dc1a883430c02 0xcc16788ce819b) (w 0x1d41b98411084e 0x10841bd4235846a 0x8d643b82350456 0x22dc11a848313d1)) (q (w 0x334121828f051a 0xd441b383430c02 0x1a22066c0f7070a 0x122c03a83fb0dda) (w 0x9e44f842358462 0x25a4344841105cb 0x8d40f684218246 0x18c20842358ef6)))) (q (q (q (w 0xcfc1bc80750e32 0xa8c152801508ca 0x21dc24483fb0e46 0xa3414386d50ef6) (w 0x33411a8243051e 0x3dc1c2835106ce 0x158c27388d680c7 0x22dc17280cd8d46)) (q (w 0x108211ac0f70c02 0x7b411a83430ef6 0xd441b381a51042 0x8d603180f7070a) (w 0x68a066c0f70199 0x7c1e782ff0e22 0xcc01a80cf004a 0x180445b8073019a))) (q (q (w 0xd441b38343069e 0xa3c12180f7070a 0xf3411a8287051a 0xd441b38063046a) (w 0x10a2019c0f7070a 0xc52031c48306e6 0x18c1ba82ad065e 0x11406f84e30a82)) (q (w 0x1d4415897313aa 0x18e122813b0466 0x19402d87810e55 0x5ac3448105005a) (w 0x4940ac83fd0366 0x45c08c882b0afa 0x138c3a1841103ae 0x25cc4ea804501be))))) (q (q (q (q (w 0x19dc1db873c819b 0x207211ac09304a2 0x31c03982a3069e 0xb41498261046a) (w 0x278c34483b1020a 0x15342ac80cd03b2 0x11406f84e10dc2 0x1d420889d503ae)) (q (w 0x18c122811912e6 0x6c434d89ce818f 0x1a8c2b1850909ce 0xaf2066c973007e) (w 0x41401680650e52 0x5541a18601019a 0x8cc1bc812502b2 0x18e0318245018e))) (q (q (w 0xe1407b83670066 0x284358403386a2 0x28042e840658cee 0x23742da83910d9a) (w 0x23744e88896818f 0x2fc36740cd90f6 0x26da11ac6710d56 0x15640d983ef0076)) (q (w 0xbfe27186e10e86 0xbfc06f87fd13e9 0x1b9c11a88dd02e6 0x4943b28327059e) (w 0x694410822f0576 0xb3c3b2423592e6 0xdd217fc2bb084e 0xbac19287b10906)))) (q (q (q (w 0x11244c985d086cf 0x1bca1e6c5b50722 0xd0424e84118072 0x1dec091818308c6) (w 0xbac1b382b706e6 0x3dc11a81ed018e 0xd4401980e300ea 0xd3c417423592e6)) (q (w 0xc8c17c833d0556 0x1c7415d804d0fa2 0xa2c02d4421882a 0x119400a81d50346) (w 0xa400e833d0a5e 0xc8c16a82eb05f2 0x17a00ec04d064a 0xb9401788e5110e))) (q (q (w 0xb343bd812303aa 0x7b4026801d06e6 0x1d411a84211042 0xcc07180f7034a) (w 0x50202fc97306a2 0x38c02f82330e8e 0xf3202fc033034a 0xd4407b89730df6)) (q (w 0x58e0b1837a8283 0x37c37085590799 0x1d407b849d0072 0xe4472872e8347) (w 0x1cc1e786dd019e 0x68c19387830682 0x60c231844d0342 0x3dc17f83fd05d6)))))) (q (q (q (q (q (w 0xb3402d418380ea 0x60c00e804d005e 0x8a4115887712ba 0xa3c12180f700ea) (w 0x16a00ec287051a 0x22dc0b1804d005e 0xa3c146801d0282 0x25cc02f824301c6)) (q (w 0x16c200ec03306a2 0x1274192878306e6 0x3dc208802f85d6 0x21ba02fc0750232) (w 0x1cc18180cf11ca 0xd8c19387830682 0x10441758973093a 0x10e40b482910512))) (q (q (w 0xd9c15b82bb0026 0xd4407b805f045a 0x1d412281190066 0x4e4b980e3003a) (w 0x127402fc3270e09 0x3dc03a8013009a 0xde2009c03306a2 0x1e0441b80cf8906)) (q (w 0x58c067888a82c7 0x45c01980130462 0x4e071801d048a 0x33e08c89211055) (w 0x414016805f00c1 0x31c0eb804d019a 0xcc1a880f700ea 0x4e00e801312e6)))) (q (q (q (w 0x134155833b05c5 0x4c1a681410e42 0xcc00e811b01c6 0x76121895c8027) (w 0x137c02d802f1359 0x2e400c801f11ca 0x56414582750126 0x24943ab87e10232)) (q (w 0x1d407182171042 0x27dc00e886d0462 0x5fc495402d83e2 0xbe0f8891f0afa) (w 0x247c01782451245 0x4c0f8802d005f 0x4e07b8973034a 0xce1e380970631))) (q (q (w 0x277a02fc04d0fa1 0x214c46a40c7865e 0xf341f782ed0762 0xe442e886fb0672) (w 0x1aba066c0f712e6 0xec41db88d5109e 0xbac02f41418da6 0xe440a082fb0d2e)) (q (w 0x17e07b8973019a 0xaec43e82cf0645 0x1c4c01c80450d2e 0x2112066c1a50f32) (w 0x21f438382cf111a 0x58e20a82bb0e3a 0x10ec09283910199 0x3dc4b9805f0802))))) (q (q (q (q (w 0xe2429a405f80ea 0x10445e8335066e 0x1bcc378855907de 0x18e435e86f50282) (w 0x33607b86750d0a 0x3320b4c2e707b1 0x1d22066c9730722 0x1b4436486cd0f32)) (q (w 0xe440bfc6750da6 0x69403a805f019a 0x270202fc0e30026 0x37c06e89e300f2) (w 0x151429f84e70ab2 0x2754022832f062a 0xe3c1bd82ad0576 0x1a1431c86bd0da6))) (q (q (w 0x17c1c880f70cea 0x1e6a066c97301c6 0x33402f8013034a 0x33608c89b880bf) (w 0x1e040d9849d0fc9 0x20dc0b580210036 0x12dc284817f05fa 0x23ec092815902aa)) (q (w 0x9144fe80cd0722 0x69402f8119022e 0x1a5a02fc01312e6 0x7ac48f41558f46) (w 0x21a449587c482b3 0xbac0c587d1003e 0x38c0b1840102b2 0x21a40c0851482b3)))) (q (q (q (w 0x9d4082829282ff 0x62c3b387408303 0x60e34e840105d6 0xc5c18a82ef0a59) (w 0x1dc03c837b055a 0x27540aa804500ea 0x38c1c7838901ee 0xe4435e86390d0a)) (q (w 0x150442d83aa82ab 0x235427184490e7a 0xbec06f83b1076e 0xcbc02285b50492) (w 0xf1c1db80a68343 0x139c2ac80dd13c6 0xab418a85450a7e 0x1d403b807906f6))) (q (q (w 0x2754022832f0342 0x16d407186850c72 0x17c12480f712e6 0x17c00981590722) (w 0x11cc19a831a80f3 0x110c0d581a7083a 0xbf20acc3f308aa 0x564366817f0316)) (q (w 0x1af403a86f30082 0x20442b886f50afe 0x56618385ab0ade 0x12041f9817f0d99) (w 0xd0c38181d9125a 0x16240aa815906f2 0x1b442d788110a86 0x16d407186e30d7e))))))) (q (q (q (q (q (q (w 0x25cc0d2807907fe 0xe2402f801301ee 0x1e61c28391071e 0x1d40d081830d2d) (w 0x45c09d894701c6 0x1b320bfc2450236 0xab409287011276 0x5540ac837b0466)) (q (w 0x1b8c36885af0a86 0x5fc1ff85b501c6 0xe3c1c88079048a 0x25cc009805f0712) (w 0x1a2a009c38501ee 0x36c02289cd0142 0x32202fc97301be 0x75c4fc4079820a))) (q (q (w 0x5664f4887682ab 0x1d5a009c0130c8d 0x1cfa0bfc293127e 0x23ba0c1c8f507fa) (w 0x23a0d0c95704ee 0x7b4118848b1156 0x23e1fd8957106e 0x27ec34e89ff00c5)) (q (w 0x18e09d897307f6 0x136a0d1c2610ae9 0x17bc0e2822f02e6 0x255c047829303da) (w 0x4c2ef89730342 0x68647782e501de 0x20dc00d85f9119d 0x27ec17e869d084a)))) (q (q (q (w 0x25ea09dc13b07f6 0x5cc4cd851d07e2 0x15c40ec851e8453 0x1bd440885750b3a) (w 0x8ce0ef898c8457 0x8d6270854d0a51 0x6642f382d5089d 0x11cc04788250b0a)) (q (w 0x3e419c81cb00c6 0x114c2ef89730b66 0xfec0718013106e 0x23c0eb813a80c7) (w 0x4c03182e5020a 0x1a4005874480c7 0x72c06e86f30362 0x86c07c803b0672))) (q (q (w 0x133c37a857f082a 0x2e25b85090b5e 0xfa444483ed13c5 0xa4c0e289f3064e) (w 0x4144ab81f904ee 0x15fc00585b305ca 0x38c1c386f50ab2 0x25cc03180cd0be6)) (q (w 0x4c2fa85e10bb2 0x25c4d180668017 0x17d400589d30baa 0x17a42ec85e10bbe) (w 0x1742005c01312e6 0x16ca01dc8d5135e 0x177c2fa85ef1402 0xb2c0f686ec80c7))))) (q (q (q (q (w 0x38c21089570342 0x177c019889705ca 0x25cc03185f50bde 0x68a047c0130016) (w 0x75c067829303b2 0xcc44b8105011e 0x18c2ef85f50bde 0xce4b980130016)) (q (w 0x71c2ce8981130d 0x8a437a85a90392 0x17c422a838d091e 0x177c2fa85ef0be6) (w 0x25cc2f485d90bc2 0x4c0058033019a 0xce21687b28017 0x16cc2f686f50afe))) (q (q (w 0x2c00989730be6 0x20840f6895680c7 0x3361768858811f 0x9842dd85e701c6) (w 0x41404781d70526 0x12dc268881105ca 0x19c38a89d08277 0x17642f489d30baa)) (q (w 0x112c0a641998bc2 0x10b424784ab070e 0x66409d83ff0be2 0x15fc2c8859d099e) (w 0x17cc2f686f50b5e 0x17642f085df0bea 0x4c4b981a50bd2 0x8aa09dc0630016)))) (q (q (q (w 0x23c22a81d7131e 0x69403182e5020a 0x17bc2fa85df12e6 0x18e00580130276) (w 0x17540cc80970469 0x18c3a485f0811f 0x17bc2f68173011e 0x4ec00985df0bea)) (q (w 0x11543c3400b8016 0x23e2e985cd00c7 0x18cc33f80670c05 0x48c41687510806) (w 0x2c2eb406783b2 0x211c09a400b8026 0x15fc2ce87270e4a 0x25dc2bc87850a12))) (q (q (w 0xfec2f7817308aa 0x86c20a815907e2 0x17842ec85e912e6 0x90c4ab818d0be6) (w 0x2c2ef85f5048a 0xc00841358026 0x4a40e481530362 0x13ec24d84d5022a)) (q (w 0xcc43584ab053e 0x16442848387071a 0x1bd425b85ab0afe 0x25cc09a85ed085a) (w 0x17842ec85e9046e 0x90c4ab818d0be6 0x4c00585f5048a 0x260411987e68007)))))) (q (q (q (q (q (w 0x1674247859f095e 0x4640885890dea 0x4a608a87e70959 0x99439284550021) (w 0x12ac21684370252 0xe1c1c685910b3a 0xc2f8848f0dea 0x17642f4823712e6)) (q (w 0x255c0c685f30bc2 0x177c2fa82450486 0x17ca001c0130016 0x11542d4400b8026) (w 0x4a60f887568023 0xec41db88c30bcd 0x17bc23f80110686 0x16243ab886503b2))) (q (q (w 0x4a42f8848f1022 0x4c001897304ea 0x7c410b802e826b 0xb9c3a0402f8006) (w 0xc9c07185ef13c6 0x21bc00885e70ab2 0x17c424783470dea 0x4d42ea83c7005e)) (q (w 0x17642f4800b12e6 0xbe00985f50bc2 0xcc2d981550301 0x25cc0d286f50afe) (w 0x4c2f685eb0006 0x21e401680ce826b 0x1e944f1402d83e2 0x179c2ac84530bde)))) (q (q (q (w 0xd1c37a85a90022 0xb42f883ff091e 0xbc09a85d5078e 0x2c0018973034a) (w 0x17d42f085d90bd2 0x1cf412c402d8026 0x4421d83b7044e 0x92443285ef0802)) (q (w 0x17c424786f6819f 0x17b4216813b8306 0x9144ab8273005e 0x25cc01682370486) (w 0x4c2fa800b0006 0x7c40568258805b 0x5fa017c9d304ea 0x914067414d84ea))) (q (q (w 0xbc2f8848f029a 0x3e42d985f50bd6 0xbe4e9827501de 0x90c122813b12ad) (w 0x17b42168135046e 0xb44e98275005e 0xc00989730bea 0x1bf43e740038016)) (q (w 0xb617a85d08017 0xe00980030bad 0x27742da83c7112d 0x4e37a855901fa) (w 0xbe19383231359 0x199a067c8f70d3d 0x16ca09ac5df070a 0x237209dc3910066))))) (q (q (q (q (w 0x2a4073414d84f6 0x55604580e282a7 0x54e001810102a6 0x4a0acc0550939) (w 0x54c071808b0e8e 0x4ec37140138006 0x54c07e803b0277 0x53400985ad0b02)) (q (w 0xee08189988027 0x3aa0a9c0490edd 0xc081804902aa 0x12444940138026) (w 0x5fe045883882ab 0x16c03082d10029 0x1860b382d2802b 0x1d320b3c1090405))) (q (q (w 0x86c1f34199839e 0x68e13d82508343 0x93a0e7c27b04a5 0x9ec38d420384f6) (w 0x8a635a84e4842f 0x302115c3df061d 0xf5c4c940c187ae 0x8d608584f28467)) (q (w 0xc72127c10b0d29 0xa043a5425184f6 0x95613d825484a7 0x1cda155c27b12e9) (w 0xf943d142b7821a 0xb3613d85a08597 0x1462167c27b10cd 0xf5c2dd42d1850a)))) (q (q (q (w 0xb8e080880885a7 0x137217ac27b129d 0xf7c45a42fb8502 0xb2e14282ca85ff) (w 0xda181c0b301cd 0x11ea01bc71f0042 0x4c001803701ca 0x22c009830301c6)) (q (w 0x1aba001c00301c6 0x4e35485c50066 0x17f201bc0b10fe1 0x245a072c669077a) (w 0x2312181c27304e2 0x228c2c3430f84ea 0x123c22a83f3024a 0x250c35a43198ada))) (q (q (w 0x24b449386c30d76 0xc7649686b903b2 0xc8e22a83f309a5 0xcde139818705f9) (w 0x12cc25783bd0c11 0x1ef219dc4af0d5a 0x8ba047c08f085a 0x15fc0ec86df106a)) (q (w 0x1064007831a867b 0x72e0e585ca8683 0x11543e583d50675 0x123c1f985868677) (w 0x1154216846f0666 0x1aa41a188328667 0x1814247859b08fe 0x160419986c70d22)))))))) (q (q (q (q (q (q (q (w 0x16742d185130b4e 0x18c4ac43338676 0x18e0e881c50452 0x18a19dc7750c41) (w 0x10b44b74063839a 0x1fca1a3c9290956 0x267c031434d855a 0x7440d2882d09da)) (q (w 0xcf43c34063839a 0xfcc21684550b9e 0x19cc338866f091e 0xaca19ec27b0cee) (w 0xc6433743518a72 0xc6613d86730ce2 0x181a0fbc20903ed 0x19c44ac87ff04f2))) (q (q (w 0xb0424c831a8413 0x166425782f30616 0xb0600484550f96 0x8243ff82770c0d) (w 0x1bcc20282c10ce2 0x4dc19d84190836 0x8bc03a808b024a 0xdbc21681f70462)) (q (w 0x1bd42ce84b709ce 0x98418c85ab0ade 0x1e1c0a3823483ef 0x1e142c084190886) (w 0x16442cb81fd0dbe 0x10cc0c689cb0f2a 0x123c216845507e6 0x19ac338866f105a)))) (q (q (q (w 0x63613d86770ce6 0x166c1d0889b0cc9 0x19a42fe80e50132 0x22c07a862881cb) (w 0x8c435885f500ea 0x74c0f6820d0ba6 0x3d633b83fd00c6 0x8261c883390b65)) (q (w 0x161410687390799 0x7340e887cf122e 0x174419c86d3038a 0x46608c89a88583) (w 0x21f434e815b02c5 0x227c29f876882b7 0x1a8c4d689d50ab2 0x3c607885f282c7))) (q (q (w 0x245a08cc2450231 0x17ba185c50b0706 0x22c1bd85f11102 0x1d442a84168633) (w 0x17c42f787ff07e6 0xc6a19dc8970bae 0xdec42b80751362 0x16cc156800f10de)) (q (w 0x41420b84190412 0x17bc2f4833b07e6 0x10b418c85d70be2 0xe1c1c880ef06de) (w 0x15c42d784cf071a 0x9ec2d5856f1022 0x164c20e42098dc6 0xdec1a182ad0902))))) (q (q (q (q (w 0xc40a431986f2 0xcee0c289328637 0xc76496831d0d7d 0x61c1b1c9450525) (w 0x21c42664337866e 0x95a1b3c18504fa 0xd1a12bc22f036a 0x25644b787510646)) (q (w 0x5ac0bc87f7122e 0x914143891d12f2 0xc8e11b8243051a 0x1d5c138827312b5) (w 0xd1e0f8886d026e 0xd1c14381830039 0xcdc18e401d83e2 0xa440e681d104ae))) (q (q (w 0xa4c00e83ff038a 0x1d440ec83328307 0x8c4011830312b2 0xd9c0df8871026e) (w 0x12d40c2877d04fa 0x9d4138827311fa 0x5fc0c182610512 0x38c1ff833b066e)) (q (w 0xc8a0c1c31b003a 0x7618d8183003a 0x8bc4c181eb09c9 0x5e44bc4183827a) (w 0x60c1468287120e 0xc6c00e8161081a 0x9ec19e8674803b 0x1b3422a802c8307)))) (q (q (q (w 0x6244a2402d8da6 0x1b2c00586c483d7 0x16b42c0802d011e 0xffc0e281eb0306) (w 0x2e18d81d3003a 0x7440e68063122d 0x1f3c04786c4805b 0x16b4267858101ea)) (q (w 0x18e0e981c50b5e 0x17442f989150581 0x237413d80630d9a 0x8bc1b981b7005e) (w 0xb40f682310916 0x741fe80e302fe 0x2c18d81d30522 0x17242c087bc805b))) (q (q (w 0x245c091842d083e 0x7140f6882d0452 0xbe0e881d3039a 0x18e193849d1359) (w 0x15bc37186e50831 0x21bc0a080f58b56 0x12720a0c8dd04f6 0x5020c1c2eb0ece)) (q (w 0xbf41f8806313ca 0x8bc09281b7036a 0xb4071817f005e 0xa440e681d30016) (w 0x38a005c01d0636 0xffc4c5802d8412 0xc6c005829311ba 0xfcc18c402f803a)))))) (q (q (q (q (q (w 0x9f44c5822d0d9a 0x15bc01786c90da2 0x9ec40885ab0b12 0x38c1ff831b11ba) (w 0x1b32017c01d0016 0xb436986d10e92 0x1b8c01c81bf02d6 0x262c46e827b0de6)) (q (w 0xc6c071808b11fa 0x74005829301de 0xbc118807507fe 0xbe00e88dc805b) (w 0x26b402b89130641 0x1c2c2da4141864e 0x120c4c586e3138a 0xdec1bc87e9055a))) (q (q (w 0xbc13d80ef10de 0x9f4071822d024a 0x2c01681410526 0x1bac13f402f8636) (w 0x1fa431386af0466 0x5ec0df803900a6 0x1b4c33a85d1122e 0x4dc11680e3005e)) (q (w 0xc6c00e81ed04fa 0xb4005829301de 0xfc43bc8704805f 0x5ee0a680f511fa) (w 0x2bc1fe82ed0f99 0x189c05f86af0ef2 0x5040bd86d30cea 0x494071808b020e)))) (q (q (q (w 0xbc118822f00ea 0xa4c077831b003a 0x187a017c02d0016 0x19e0f6819900ce) (w 0x40c13e813706da 0x3bc016802f020a 0xc6c00e800b0526 0x19dc0728670817f)) (q (w 0x144c37a827b11fa 0xdcc19289e30ab2 0xa41fe88e50916 0x12c0df818912a2) (w 0x4dc0338231017e 0xbc082810304fa 0x2c14980ef005a 0x48a005c01d0636))) (q (q (w 0x7da016c27904ee 0xe442fa85ed1316 0x2c14480e307fe 0x2352017c31b003a) (w 0x174419c886f005a 0x237413d802f0d7e 0x2c00e831b0232 0xbe00e814c805b)) (q (w 0x25440df887111e1 0x2fe26882d280cf 0x179c2eb863d0be9 0xa2c0bf802f0722) (w 0x38c01680670282 0x39618d800b0512 0x8cc2b180bf0ab5 0x1b4c33a85d10c4e))))) (q (q (q (q (w 0xb403380e50d5e 0xc6c1448261003a 0x2c14580e302fe 0xa2c071817f13ca) (w 0x12c278402d8016 0x6fc00d801480cf 0xa2c13e81370096 0xb418d800b0512)) (q (w 0xeac47281628017 0x113446c8467060a 0x5c00f8023018a 0x20ec0c484ef0072) (w 0x73414881c50fb2 0x1004105828903a6 0x260c20684e503da 0xc6c09e8161045e))) (q (q (w 0x262c0c6400b8016 0x1f5200ac3ff034a 0x16d42c885f1085a 0x5437a83910dc6) (w 0x90c11b801d0636 0x560058245051a 0x89c43b83f101e9 0xa3418d827d024a)) (q (w 0x5601780150016 0x235401880af0195 0xce407f83cd10de 0x245c143828f0ba2) (w 0x2c2f982450486 0x19d413d86f50ab2 0x245c18d8199003a 0x5400582450486)))) (q (q (q (w 0x541468982802b 0x7a2005c00b0636 0x6743c04015864e 0x15c0df844d0642) (w 0x1f9a00dc18905d6 0xcbc115401d8402 0x4340878480805b 0xc64a281be805f)) (q (w 0xafa025c3b90c09 0xf3a05fc027003e 0x6844b840c58aca 0x39605a884c8197) (w 0x19742fd85290c99 0x41e0c288c881eb 0x1ac208cc7b101d1 0x4de367869905fe))) (q (q (w 0x17d20a0c7cb0d55 0x14cc311416180f6 0xe7a0b1c61b0c2e 0x174a0bdc02b0142) (w 0x22c15e417f807a 0xe44e782508117 0x1d4c45789ad102a 0x2a634980a90076)) (q (w 0x18a40c6c0f70be9 0xbfc01586ee8333 0xbfc12587ca833b 0x15dc2a9859d088a) (w 0x9ec20f85af0dea 0x68616d802b08aa 0xac13d83c51291 0xa8415183ce836b))))))) (q (q (q (q (q (q (w 0x4bc28381b2836f 0xc1406241e98056 0x5ea062c75f07f6 0x20416383870696) (w 0x203c31e89bb0ec6 0xac050827b1022 0x9a404d81b483d7 0x2a608080a8836b)) (q (w 0x170c0e9872d0525 0x19440f580ef01f2 0x3e6346824906de 0x3e40f6813d1281) (w 0x23844cd881502d6 0x121424483f107fa 0x2a430b817b0686 0x27bc2d48261091a))) (q (q (w 0x1a3c4e186930d2e 0x1d3c2b8876308ee 0x2a6015827b1022 0x3e636683910bdd) (w 0xec41e880a90342 0x4425385988153 0x1aac09ec02b065e 0xec4054868b0d5e)) (q (w 0x4c43b640a984f6 0x4043e0844c8343 0x20741a1839d05aa 0xac13d88110ec6) (w 0xb5c15881a083d7 0x183c309838d070e 0x7ac30e86210c2e 0xe741e780a3060a)))) (q (q (q (w 0xd0c1b2817b073e 0xf441d8800b103a 0x15bc4088763036e 0x9ec05480c50b56) (w 0xac416b41a18056 0x17cc18a8389071e 0x24c05180e90072 0x5ec1cf839d0c4e)) (q (w 0x1af431c881d0686 0x3bc01586c90d2e 0x68434b832f07b6 0x16bc3b185430e72) (w 0x6dc13d83b11022 0x28e01580a9018a 0x1f9c25882010955 0xfe420c8147104e))) (q (q (w 0x11d41c3864b09d6 0xcac197880d071a 0x1d3c2bf85910ade 0xec440886f50b56) (w 0x19f421e827b08ee 0x10b434586310d4a 0x1abc05480c50d52 0x21d2051c02b0146)) (q (w 0x8ac2208831055a 0x168c29f87850b02 0x1f2c22a832f0b3a 0x153416940a985b6) (w 0x6860158842828f 0xec2e980ff0be9 0x6842ac83db0332 0xf4406286cf05b6))))) (q (q (q (q (w 0x28c34c86b10762 0x7a4097873a818b 0x39c01c873500ea 0x145c1cf809301d2) (w 0x198440884b70ec6 0x9ec1d881010116 0xf6a045c02b0d96 0x5ec2898559031a)) (q (w 0x20741a1808b0c52 0xec406283d1036e 0x22e05186990d62 0x3e2051c02b10dd) (w 0xac4f140c58a66 0x5ee197861681cf 0x6362af81f11045 0x14cc2b8848d0b49))) (q (q (w 0xac16d88110022 0x68611e85de8333 0x6de2e5812f0b79 0xd2a0f5c07b0595) (w 0x234441841ed870e 0x11543c2857f0b3a 0x1a4c4e1844283e3 0x25940cc41f78d32)) (q (w 0x19943388677102a 0x15a427e81748333 0x1fec22283f70322 0xb6c22a80a903e2) (w 0x199433886770cea 0x69420a84770762 0x5d613a860c8153 0xc0cc40a98152)))) (q (q (q (w 0x7da0ccc02b102a 0x19020f8c02b0b1e 0x82613a82590906 0xe7c168812d117d) (w 0x1d8c26587430ace 0x20442d585ad07ee 0x18bc30b865103e2 0xd0c062802b0cf2)) (q (w 0xec410485650e2e 0x96c0b5841508ee 0x2054056825903b2 0x9d409488e70c22) (w 0xec404580a90332 0x238c09e40a987a2 0x1abc0ba86430006 0x1a2c35886690d56))) (q (q (w 0xf4404583b10152 0x160441840038056 0xb6c216839d0aa2 0x19c433b86750cde) (w 0x2a601583b10cca 0x3164b082d10ca1 0x11436281e90cb9 0x5ac0ec80c50a66)) (q (w 0xe7c049825b04b2 0x16b43b184cb0e86 0x58c40a88110b56 0x239c0ba818d0a4a) (w 0x22c1d880a904ea 0x159438b834307a2 0x1124015800307fa 0x22e04588dc8007)))))) (q (q (q (q (q (w 0x2192054c1c7132d 0xf44045800304ea 0x22e07b85de8007 0x188a062c02b0df1) (w 0x1f2434b41299122 0x68c3d4888e82c7 0x36e01580da82eb 0x37206fc02b01bd)) (q (w 0xac07040dd8056 0x63601583a081c3 0xfba0ccc02b0739 0xac1d141f18056) (w 0x89e01583128413 0xc42114c02b0629 0xac18b422d8056 0x8c601586f2845f))) (q (q (w 0x12da121c02b0a55 0xac2d542458056 0x95e015881084a3 0x16b213cc02b0b5d) (w 0xac425427d8056 0x9560158254850f 0x269a144c02b0de1 0xac454428b8056)) (q (w 0xa3e0158700851b 0x146a150c02b0b51 0xac4cd42a38056 0xafe015843e857b) (w 0x155a160c02b0ae9 0xac28742d38056 0xc0e01583dc85af 0x94a182c02b0a39)))) (q (q (q (w 0xac4dd42538056 0xb3601582cc8623 0x1362189c02b13b9 0xac00843158056) (w 0xc5e01586a28023 0x2a02fc02b00bd 0xac386400b8056 0xc6e015880e8633)) (q (w 0x184a015c02b1365 0x19ba03ec07d0196 0x37a065c60504d2 0xd34114431d807a) (w 0xe241c785348647 0x7c417b84728657 0xbde19a85590afe 0x8a2199c96b0da1))) (q (q (w 0xed40f84337808a 0x25c06e433b8652 0xd1e3b081f0867b 0x3841a5c4e70489) (w 0xc06180844c81c3 0x160a1a6c74f04ad 0x5cc12a4367830e 0xe1605b83aa86db)) (q (w 0xe262a284e701b9 0x89a1c7c0211219 0x94c32643898712 0x942155c2ab0cde) (w 0xec40f8439d8b16 0x11d44bf857e873f 0x6d61de81b48743 0x95a1d1c34d095d))))) (q (q (q (w 0x43c22343c58a0a 0xd343e543cd8216 0xf3e13a825a869b 0x5e413981cd0f41) (w 0x9ce2bb827c82f3 0x6ea1d1c4550745 0xedc1ed41438286 0xf5619c81f087a3)) (q (w 0x2521ebc54304f1 0x25606e80df010a 0x14b21ecc3b70145 0xc44146806d06b6) (w 0x133c06e80050aa6 0xb1c04b828904f2 0xbbc16e40978146 0xdfc1c08534851b))) (q (q (w 0xbbe1e380a2858f 0x111a188c48f0541 0x206c122427384e6 0xe060f1825486ff) (w 0xa5c14d84410d05 0xbac0c4845087bb 0xbae19782d28313 0x188c30b88310c51)) (q (w 0xcfc17c830087bf 0xc0647680a285f3 0xc6a13fc34b04fd 0x24e4070431b84f6) (w 0x1c3c04840e181a2 0x23f410d8059030a 0x53447e87db0eb2 0x437)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(1,1094496220117393614),(5,183),(8,563013732277125182),(9,13577839586020957044783),(10,932356183070220359),(13,15772278959),(14,2535571096775121856218275600728098),(21,86441110967258649668608022),(22,1504261105521385542),(23,203417369329699),(24,1058470168991449230),(25,1657391190238421009),(26,539805937133561809179447034001),(27,120409074057373),(29,10671595665),(31,927828394320977935),(37,1035913683048046683),(47,5801308950768048777592174132060182),(48,1908873),(49,129202281103441),(50,981886981669904411),(51,129204428857489),(55,34456821090472030252523526),(60,8117414155484147122321),(62,117659959279639),(68,118477903405421912725274630),(69,102258473967647),(71,13577857559735992901680),(74,67962582217077293945117595999240691726),(75,16617216154320021078601439025490550813),(81,50582904094752),(82,163425615864568328805763137542),(83,222849156487367541195838472198),(84,164713282643592123120496281015056517685282),(95,126458200187035),(96,1558295504352665629),(97,102816082567322),(98,414381199000584218),(99,113260167405649),(101,8486340029207381065789),(102,1094503916765896861),(103,15705227370),(109,10551816850933027127318),(110,10551816850933027127310),(111,10551816850933027094542),(112,247715023680618510),(113,214),(114,129207382007967),(115,193527871668256),(118,113812742340767),(120,65972912513053),(122,6369256027706776000641441565368346),(124,1917034),(126,10470162465),(131,1035930730847658126),(138,14905419600110310195234),(140,1058470167984726170),(148,8634058098081557733406),(149,13208413748962376736809),(153,10847144907794660253702),(154,14362820666),(155,104580717454789896468922394),(156,127005338452137),(157,1657451116374204463),(158,4612231012812346482750),(159,1040455772025569454),(160,114856586921469712085499964),(161,8486322025807343861928),(163,126039482375444899532595231),(166,1523775),(169,120407261962385),(170,111611168940177),(172,129206576603295),(173,1089998118585032911),(174,12416573609),(175,7674741838959682371724),(176,68173412163607),(177,133054732345422),(179,1819518574713471015),(180,129207784661199),(186,309521584070553912365539541018),(187,1342130966160048171),(188,12550791341),(189,113260301525022),(191,648586521364127759),(192,842274297200484497),(193,1058459723429658766),(196,129207784562863),(198,1558296054712582170),(203,500916249595990120877827675837286534676546),(204,1558296054712647754),(206,3948017612972643303450),(207,129207784399023),(208,837736055037173815),(209,1414163272303001626),(212,3288653839),(214,896335087443214807461178212459),(218,1094443435035156509),(219,8486322008206566809616),(222,113808983597131),(229,1035907085977919535),(231,1414163272302936090),(243,11289920813158069854226),(244,3800308532600788828174),(245,2914833287466285522969),(246,299615947582657213401764790290),(248,193520221159456),(251,13356496664934795034666),(257,1414163272303001642),(260,1558295504352788506),(262,1094498968963571893),(263,102816753819802),(266,66498705325465972417667212),(267,11142315338119512449038),(269,7637861869851978948638),(275,1504246261309063182),(276,1504246261309030414),(277,12322906976431257542726),(278,12322785372643846045710),(279,1504245711217672206),(280,279240771163570190),(281,1585335794418319377),(282,30225285546890752019488808),(288,164713282643592123120496281013406914592793),(289,279253966913945622),(290,3539006),(295,30225396254380090710122536),(296,3440702),(297,463901001410535438),(298,32438948806682),(299,3407934),(313,481939041164967978),(316,3506238),(317,516155),(318,3473470),(319,3357586677029776121870),(323,8296332496021207130562548075782162),(324,279240771163602966),(325,3383355),(326,1486237360491970635),(327,4243233078742872473638),(335,14499591248083033849922),(336,563013732344234046),(337,32989308665882),(341,747786514375157185341655736334),(345,12027664488512367419398),(346,14462706768234112671750),(347,247607957310063223078939590662),(350,563008783870550058),(351,7708172341677700124820318760296474),(352,481918149437308975),(355,1837523629387644994),(356,8412701699742960402574),(357,355810211233259542),(358,32989308600346),(359,777500098112323837167787278395),(360,6288294709540321106910483858055195),(361,563008782662615088),(363,20771215838525594552040946039781605407),(366,1486237360290627659),(367,1486246156383649867),(368,1486246157188956235),(369,120407194837134),(370,101166680875153),(373,563008782595506224),(375,562993938047434781),(378,11437499272096421175318),(379,226504563097632),(380,1058460825223233706),(381,11437526291494759424041),(382,129207784276138),(383,12765628834750780792858),(384,8043492028863115165726),(385,409871550515511325),(386,279249568330498086),(389,117659825176744),(391,120409073991837),(392,4612231017211466842174),(393,1585380328196505632),(394,517946946456313882),(395,1585386929427447840),(396,544992185129877552),(397,409860003831472150),(398,86441110967250403264217105),(401,12323393359143632035854),(405,1837523628649365529),(409,1982578),(411,12322785372643577421855),(413,1585317101915709472),(414,86440483764441098257408014),(416,487301631484064890391735115939970007236679),(419,184174372323360),(420,12470404365078758055954),(421,2351166),(422,563008783467921468),(424,15052930516600733884422),(426,9003105606939157643476),(427,8929282601847367581903),(432,63140865398124028221031242143631999042),(433,8670987631525717426336),(435,1058448728514699406),(436,8560329705972183711912),(438,481917599077490714),(443,118211594076231),(447,279253416822489110),(448,517946396431958042),(450,990912328102273183),(452,198094285300995596590237564942),(455,126458200187051),(462,3039294),(463,193528878202912),(464,57179973861424),(465,563013732276879420),(470,986403780672307293),(479,15053106169082238533698),(480,15052993575241854238749),(482,522480784197009458),(486,199018785882147),(487,102815746990234),(488,1585335794418704416),(489,486445940535320608),(490,193520220766225),(491,2744382),(492,562999986569592864),(493,193520221151264),(494,199027308986435),(495,13577857593823336398878),(496,183623744045070),(497,10551929453568162258970),(506,194620672491619),(507,194621209362531),(508,194621209395299),(510,15705358563),(511,16242229475),(512,16242262243),(548,1785946),(557,14020088509751536091181),(560,102816552321087),(563,15906472108),(587,13651153627726985224245),(591,921139219441970303187357958226),(592,16443654356),(593,16443654324),(594,16443408564),(602,102816149790865),(604,1751936541212688390),(605,10671595662),(606,1769950939722170374),(607,1787965338231652358),(608,14315123789751604543522),(609,2312442300355490579888528234397714),(610,1823994135250616326),(611,1842008533760098310),(612,15089887040847405711394),(613,3449143),(615,3514655),(616,3547451),(626,125356406612143),(627,3547423),(628,247606446115881701997610811420),(629,3187043),(632,129204428857486),(636,3350823),(637,14942313105852063088706),(641,16443482301),(644,3547439),(645,963869287847886934),(648,18136064257745605194104854),(649,3383643),(651,3547447),(656,6715425585332479049791),(658,12215107647),(664,1058448728514674830),(665,3948017612972844769342),(666,15052993570294320398402),(671,3383631),(672,3481935),(673,3514703),(675,127558852821031),(678,3416379),(679,193138595101796551330933891078),(681,3514715),(688,14630715485),(690,133605831188693),(693,11437499272096421175334),(695,3449191),(696,3416427),(697,13651153631026661179442),(699,3481963),(701,91277699689437103546294314),(704,3481969),(709,3449203),(714,990879889623326868),(730,124),(754,1035883993079472151),(783,810742502202261534),(786,1094498968359354550),(800,118211594338462),(805,14315123807345938333762),(809,3652689537967054798854),(875,1504246261309063238),(876,183623744045126),(877,196819561537571),(878,113813011112078),(880,3383583),(881,1884262),(884,8486484160886587252763),(895,3481959),(900,1094495670428688586),(910,125908511481958),(914,14020088512500382261301),(920,10847144907794660253719),(921,932341340871843994),(924,3514721),(931,127008023109782),(935,3416445),(936,98967590600828),(937,96218006151322),(938,16309330098),(941,1062978718233223343),(942,1035891143395270680),(945,3416411),(949,1040432130981970062),(950,1612355193964904486),(952,8523413693780991590574),(953,8633787858466026315806),(955,1612398074918617126),(960,15906513068),(962,3383659),(963,1657391190574424112),(964,12416630957),(965,8486484158686758821927),(966,819723859510845494),(967,19949416053143706691321862),(968,2170465435547780508135207559380998),(969,86869271273502),(971,91277847263391892178780174),(974,1044962121573064870),(975,13060772240176380764199),(979,13208332681418425950255),(981,8966135553749580988598),(982,1711436585663037469),(983,15772434587),(986,1089973926376104090),(987,1058470171944501402),(988,1058448728581857422),(989,927808048926761015),(991,13651108582383788974135),(993,128658095792295),(997,1711436585058926652),(998,1094495120404332698),(1000,1040449725315760270),(1001,13960339611),(1003,837701420219359255),(1006,120960976576539),(1007,87971601793169),(1009,102815948423322),(1011,309517956149306867213540851746),(1012,133605361377430),(1013,8966176086145354850458),(1014,124807925784691),(1015,1058470171944542412),(1016,102816283861146),(1018,562999986703908926),(1020,14765744338),(1021,1630371791766306890),(1025,1040449725517127830),(1026,1558314196654440474),(1027,202317388111945),(1029,133604757151925),(1030,202317388120143),(1033,11677933614),(1034,1425454),(1035,113810125045910),(1036,113813011087519),(1039,309521583849251543470790049826),(1044,1612355193965133894),(1047,127008023134415),(1052,10738720918),(1054,14429085719),(1055,13873608934620693921833),(1056,14020088512500852416604),(1060,1094504467595583690),(1064,222108463186019),(1065,120960977551517),(1066,14429634631),(1067,1630361895557636173),(1070,117570471193471488694116358),(1071,13960339627),(1072,1089973926376063130),(1073,113811198918825),(1077,202318528970829),(1080,96768768688283),(1081,8929070911221921120426),(1087,932333094467485841),(1089,114363102478481),(1090,127008023118031),(1098,10469744731),(1099,1277980),(1100,103916332564659),(1102,1067478470241165512),(1104,1657391190238691376),(1106,932333094467453073),(1107,837769590141607959),(1111,87971601817742),(1112,1490998),(1113,1058448728716075162),(1116,96218408689806),(1117,120406858768467),(1118,123615100291544634567647238),(1119,122407096840658888262115334),(1120,102816485294234),(1122,986391685037899933),(1123,113813011087535),(1124,1035927981598785678),(1125,1058472368484507790),(1126,1094478076094881962),(1128,14020088512500382638172),(1130,10469965917),(1132,86871888756769),(1133,14351864157160289329175),(1134,1523770),(1135,6863008549519725232191),(1136,13355929156955920621615),(1138,14631010397),(1139,12550660253),(1140,12214329391),(1141,8486321992267675230262),(1143,10604478497),(1145,1058466322915647630),(1148,115459191160925),(1150,1294366),(1151,113261912137782),(1152,7600878300365559554063),(1153,13208386729564038815782),(1154,8670996655768945770638),(1156,96768767614991),(1157,1925349),(1159,11812593819),(1160,15436054633),(1161,111612242813070),(1163,98967590600824),(1164,1058472370632253582),(1165,13355924648408021327914),(1171,16242221173),(1172,1089970077414260853),(1173,124806650757288),(1175,111613048217770),(1176,1693419988130259000),(1177,102816082641057),(1178,1099011914909573335),(1179,123615100178952994213257234),(1180,10603716663),(1182,129207314825403),(1189,1612355193965133862),(1190,4612231017210392854588),(1193,100066296061976),(1194,120410617364623),(1195,98967590600728),(1200,8486430115490425069607),(1203,8633913996085943459883),(1206,8485749997727039873047),(1207,1035926881885814886),(1211,13356005718149585920047),(1214,1179664),(1215,3383358),(1216,14942425704639981224002),(1218,222109000056931),(1220,123617129618052973334986786),(1222,549957784193497929607120731413282958934050),(1223,101166882226237),(1224,1914089222441812010),(1226,113811266068650),(1230,2535548816574497813501294384840738),(1232,122406174417886809864421391),(1237,1711436585662898236),(1238,13825605713),(1242,15369650290),(1243,119856431865872),(1247,6863008500583537827867),(1251,7018496128474099116123375454617626),(1252,108203104088588605979025455),(1254,7600896314764337471503),(1258,1687630),(1260,981886981401468955),(1266,10604380193),(1267,128656685768782),(1269,6241869848),(1270,119856431865889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546832,get4 s2546832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cca19fc1871265 0x1644898291004e 0x1664ea88fd0436 0xa0432482811025) (w 0x2c458405980b2 0x1cca02cc0590437 0xa4608181d3121e 0xf96012876b017d)) (q (w 0x3441f3c00b0a49 0x40c452405980b2 0xae142802a87df 0xcf2142c2810af5) (w 0x34402f433d84f6 0xf9600f83e480bf 0x25a04ac2830129 0xa040f4409784f6))) (q (q (w 0xa0e281848883d3 0xc8636e889d0641 0x18a2208c26708b5 0x25fc2ac417f82fe) (w 0x108603d85e2883f 0x10962f3807b0ca9 0x199220fc41f01cd 0x10a630b868b0142)) (q (w 0x3720a1c17d0285 0x1494180417d8696 0x10ce1c885e28603 0x10e631089310c4d) (w 0x279a04bc3b9012d 0x10ee23a8471065e 0xe2c1c9823f0481 0xe3400e89aa847f)))) (q (q (q (w 0xab420d401d870e 0x4bc01c846d063e 0x90619381e9050a 0x12d21c5c2ed0e11) (w 0xb6c113439383a6 0x10fe00f825a8837 0x1952221c1730599 0xd0420b4447937e)) (q (w 0x112e1a181988683 0x5460a881490831 0x113e33883f30cdd 0x233222dc8eb0cb9) (w 0xe74240446384e2 0x1e4c21c446583b2 0x41e02b81068873 0x2612237c3430789))) (q (q (w 0x5cc10b82851342 0x26840f483f6842f 0x724260811509d6 0x5cc4bb8217038e) (w 0xa0e44c8282842f 0xfde40a800b11d1 0xfdc005833f08c1 0x118c1ff433f829a)) (q (w 0x61c3dc84e50062 0x11c61c886cc8063 0x2940a7826b049d 0x11cc259800900e2) (w 0x6641e683dd088a 0x1d3c115841b05fe 0x14fc28987850b02 0x9ec2ac855d0ab6))))) (q (q (q (q (w 0xcfc1fb81a501a2 0x26b41ca810111ca 0x53423083070206 0xb6c20383e70016) (w 0xf6c038c45500b2 0x3bc19f805908e2 0x534230810111ca 0x2961ca83e70016)) (q (w 0x2394077845507a5 0x118402c83950202 0x93e1f3800b029a 0x296052833f08e2) (w 0x17bc0f88071049d 0x40447280ef067e 0xc1c08189ad072a 0x2c0a6846100b2))) (q (q (w 0x18da038c0a507ce 0x296085810f1236 0x536027810301d1 0xcaa127c1030fbd) (w 0x9ae13c87390676 0x27c144806d0411 0x89a036c2790aa6 0xea416a83b1068e)) (q (w 0xe7c1d342ff875e 0xe2437082d50ab2 0xbfe17f809301ba 0xbba19fc23d0445) (w 0xa41924347865e 0x240c23583048713 0xb3a1cfc27d0dfe 0x123c1d142cf86a6)))) (q (q (q (w 0xdac1b284888747 0x8ae1eb822a86cb 0xdae01e83230639 0xe9e1d983b50c95) (w 0x85a16bc17305ad 0x15dc0f181db03c2 0x91413e82d70a12 0xe043ee83c483b7)) (q (w 0x2bc03c41e183c6 0xd4c32040798432 0x1e410cc4a3042f 0x86203cc03b0016) (w 0xec005807904ee 0x4406685ee80f3 0x1e41d883cb0942 0x17d40058953091a))) (q (q (w 0x2c10b407981de 0x85e2378640819b 0x177419985df03c6 0x9640ec82168433) (w 0xccc24782190162 0x17d401d8953019a 0x2342066c00b0be6 0x12ac1f58387103e)) (q (w 0x25fc2ce8591091e 0x33607780cc842f 0x9841a98283059d 0x11fc04988ba8433) (w 0x123c0f18315129a 0x13442c582190666 0x177c2f9824504a2 0x1e4066826104ea)))))) (q (q (q (q (q (w 0x17d400589530bba 0x15cc2f9407981de 0x78c2c583af0686 0xccc43085df04a2) (w 0x8401187cd0bea 0x1e44f282e30156 0x3bc00589530bba 0x23bc0a980fc8047)) (q (w 0xe82011c0ef0046 0x17402d8327038a 0x2c4a9842b00c2 0xbe411585ee80b7) (w 0xab415c815f064e 0x178c0058953084e 0x144413485f480bb 0x78c3e8805d024a))) (q (q (w 0x17600585dd0666 0xee4228819d0bdd 0x11441b685ee80c3 0x1842f182910bb6) (w 0x5544a9805d07fe 0x3ac03a80250126 0x16c05985df03c6 0x6400585dd0666)) (q (w 0x17d200cc04901d2 0x3a405985df036a 0x23bc02485e70032 0x6601180ef0baa) (w 0x150c03a8377066d 0x31413c80e10686 0x2c2ee8045065e 0x80426040498bae)))) (q (q (q (w 0xadc46d82a3043e 0x94c0f481c9031e 0x21440185ed12da 0x17842ec80e100ea) (w 0x16e12285170bd2 0xc94156876d0be5 0xe43e885ed025e 0x154c0c682d500b6)) (q (w 0x31413c856f0686 0x2c4a985dd04a2 0x8c2f380a101de 0x2c4a980490bc6) (w 0x8c2f380a101de 0x12600c803b0bae 0xc5402dc1470665 0x5742ed405d8142))) (q (q (w 0x184405895680c3 0x8dc3c482170666 0x17413082650526 0x17d41db80c50686) (w 0x17842ec85db03a6 0x95c01d85d70142 0x642f980230bce 0x3bc00589530bba)) (q (w 0x1744f5804880bb 0x1a5a024c0230bce 0x68a02ec5d1007a 0x1d4a030c26303be) (w 0x9c4634079816a 0x24e41a540ab8576 0x182a066c00b0cbe 0x3341f140eb81e2))))) (q (q (q (q (w 0xf9435080eb0cbe 0x2cc0558627015a 0x2c08340ab8126 0x66c4ca40ab8156) (w 0x218c460825b122e 0x3ae0e985d0819b 0x5f2055c0ab0199 0x117415040cd808a)) (q (w 0x6ac1bf40f18776 0x51e140838103c6 0xcca0aac3530665 0x121c199415d83de) (w 0x5f6242833282bf 0xcca0cdc4890665 0x11dc20041a387f6 0x77e23b81f4836b))) (q (q (w 0xcca0f7c47706b1 0x1f3419941f5869e 0x98e23b83fe8433 0xcca141c5650665) (w 0xd5419942919092 0xa8e23b83568543 0xcca15cc7ab0665 0x11dc430420d841a)) (q (w 0xb8e23b87b4859f 0x249a17cc9350665 0x11dc494432588ee 0xd3e31283328697) (w 0x56a1a9c7e90665 0x1fac199415b88ee 0xe001833286ab 0x58a1abc7090665)))) (q (q (q (w 0x11dc439416388ee 0xdde3aa833286b3 0xcca1bfc38b0665 0xd94199438b88c6) (w 0x30e06187528667 0x1c603883bd0339 0x73a061c0b30185 0x26c1de8269057e)) (q (w 0x67602988ca8137 0x73e13e83f31321 0x9a6338828f0cdd 0x182a15fc28b0afd) (w 0x10b448140c18182 0x19bc4e4864c86cb 0x78c1b643a18ce2 0xeee03e82ca875f))) (q (q (w 0x130a060c0c10d5d 0x87c111806b03fe 0x884398821e83ff 0x195413f8612877b) (w 0x51c070427f8c9a 0x49c0e481b0828f 0x49e06b88db0982 0x8041378195035d)) (q (w 0x59c23e41af8496 0x80c160816d07ea 0x13142b38527035e 0x35404e812f025a) (w 0x78c0a38243044a 0x91426885170a12 0x11f206ac2510b16 0x804102856b0f3e))))))) (q (q (q (q (q (q (w 0x5b426281270ace 0x34c1b683150702 0x162c06a80850102 0x91412885090a2e) (w 0x82c0ef40d383c6 0xc4a06ac2590192 0xd141e2412d8762 0x6c600582ce835f)) (q (w 0xdda101c455039d 0xb2102c12103e6 0x1c74211868f055a 0xb6207840d0d6a) (w 0x65427d852704d9 0x1e1c40382d90132 0xb43fa80c50c3e 0x26d415083430186))) (q (q (w 0xd34420849b0932 0x103435383b70022 0x19fc20182a90826 0x16742bf86bf0492) (w 0x115413e854112fe 0x48408f811b0ea2 0x210417c830a805b 0x46c3a88413081a)) (q (w 0x167435f8121023e 0x9d40d6409992fe 0x2641d883c70c06 0x1d4422a82570ae2) (w 0x266090811f0236 0x76443580a9043d 0x10b40978787100e 0x21044b7849906ee)))) (q (q (q (w 0xedc40a83690022 0x115404c86a7005a 0x18cc2078403081a 0x1d4400586590cfe) (w 0x1afc090811f0236 0x145c4bf859d0afe 0x242c35c402d848a 0x30c322402d805a)) (q (w 0x2c32c85210502 0xb4090811f0236 0xfcc1a5847c805b 0x196410281e30e3a) (w 0x237c128858b0cda 0x484005811f005a 0x47c18540998236 0x2672054c11b0242))) (q (q (w 0x4f439284350822 0x18cc20186bf064a 0xbac0a7859d0cfe 0x264347880d11be) (w 0x19b4145857f0152 0x1154005802d040a 0x48408f811b0ea2 0x7611d801c8133)) (q (w 0xc442c8859d0956 0x18cc38e828b085a 0x237c33686590cfe 0xb410283250d7e) (w 0x1fbc35383b70016 0x103415380990d72 0x48408f811b0ea2 0x2a40d7850a8153))))) (q (q (q (q (w 0xa9c20687ef0d4e 0x46c090811f11be 0x1ae4336865903c6 0xb410283250132) (w 0x1f9c40640998016 0x19fc31982390952 0x47c3a883870cb2 0x164441f811b0242)) (q (w 0xc94336828b0afe 0xcbc005802d040a 0x1afc1c680990d1e 0x15ac2a386b48133) (w 0x164428b80991262 0x1afc192828b048a 0xb433688df040a 0x47c08d840d0242))) (q (q (w 0xb60058659081e 0x185204cc00b0119 0x76c2e940a98116 0x17042e385b90b9a) (w 0xdcc076411b8b7e 0x4ec0608674823f 0x15fc13c855304be 0x12c0cc40c192fe)) (q (w 0x764112878b025e 0x132c13c85530182 0xee41ea404b84a2 0x3062de86550bf6) (w 0x9e440a87390096 0x12e18380591192 0x221419388e50145 0x3a408181010096)))) (q (q (q (w 0x16402a80270052 0x2c1a18075060e 0x26407182e905aa 0x12e1b980e2804f) (w 0x9e04c80271032 0x3bc005811f0121 0x12ea013c099004e 0xb4164409180aa)) (q (w 0x4860168122823f 0x2412091c02d0641 0xb4018413b805a 0xc603f833e805b) (w 0x1fe41780270e8d 0x4f614c829b0f7d 0x1e9a0a7c0c31271 0x1a020cac29b052a))) (q (q (w 0x9442b7819500fe 0xe0c34241958502 0x65631f81950cf6 0xa5c14a83d70db1) (w 0x18fc0ca86790502 0x4f61ce813c832b 0x1a120ccc1a30ee1 0xa54128856f1052)) (q (w 0x16434081ad8536 0x9ec09e4059860e 0x1a0413d81ac827b 0x14c41ee41ad8cc6) (w 0x1b5c092803908d2 0x15dc20b841d045e 0x94413e856f0a82 0x65414d8297052a)))))) (q (q (q (q (q (w 0x6b402c86790d02 0x53e0a7819480b3 0x47a02cc1ad00b2 0x53c33141ad85d2) (w 0x6be13c814f84f6 0x24c10480b90cf9 0x81614c82971166 0x9f42bb87fb0d0d)) (q (w 0xa5c10282098d06 0x6bc2a9814f0536 0xa6414d8465032a 0x4f43314205829e) (w 0x1b6433c413d840a 0x68c0c48194840b 0xa541028059027a 0x8240d78543052e))) (q (q (w 0x1660a7829b052e 0x16602c800b0c9d 0x1de02c8077126d 0x86209ec3a506f1) (w 0x7410b414f85ce 0xc4400582651162 0x17d42ec848f129a 0x16741c885df0bce)) (q (w 0x174200ec05912fe 0x17cc07f81898076 0x45c0a1401d803a 0x2140a88220822f) (w 0x11040c9878f046a 0xfcc23c839b04e6 0x15bc26582570ae2 0x50e02c809f04a2)))) (q (q (q (w 0x23741fb80c307cd 0x65613c815184f6 0x8aa0d7c1510489 0x5441f483a70586) (w 0xcb415a420580b2 0x214113822f097a 0x16413c82310a86 0x4bc018420982a2)) (q (w 0x5440d9403182a2 0x36e0a880da8367 0x37206fc15101bd 0x54411140dd82a2) (w 0x87e0a882248417 0x1e42110c1510461 0x544121422380b2 0x8be0a8897e844b))) (q (q (w 0x95a118c15104a1 0x54413e423582a2 0x9160a885328487 0x2128c059097d) (w 0x164262400180b2 0x9b602c84c684af 0x13ea0cbc059032d 0x164325427980b2)) (q (w 0x9f602c853484f7 0x12e2140c059053d 0x16425e429580b2 0xa1e02c8286852f) (w 0xd82144c1510511 0x1643f3429980b2 0xa7e02c88be8537 0x1e3a150c0591179))))) (q (q (q (q (w 0x54414742a780b2 0x28e0a880a2851f 0x2532154c0591301 0x1641df42b582a2) (w 0xb260a882d28583 0x236a169c0591341 0x16415b42d980b2 0xbae02c885c856f)) (q (w 0xf02182c1510609 0x164053430b80b2 0x1be02c806e814f 0xc62008c1510021) (w 0x544062431382a2 0xc660a8831c818b 0x25218ec0590655 0x544188409580b2))) (q (q (w 0xb1e02c82c68623 0x25a139c15104e5 0x544177409780b2 0xc8602c854e85df) (w 0x8fa192c151083d 0x544135423f80b2 0x54417f426b80b2 0x1b60a8806c85ff)) (q (w 0x76a195c151068d 0x3c20edc05902a2 0x5441cf40f182a2 0x3360a880cc867f) (w 0x7821a2c059074d 0x54411541e182a2 0xd1e0a8836a8457 0x85e02c8151042d)))) (q (q (q (w 0xb5a1a5c1510745 0x54410142d780b2 0x9fe0a8827e8407 0x73a1a6c15107b1) (w 0x5443cb41cf82a2 0x9a60a8826886c3 0x49a0ffc15103fd 0xef2093c05902a2)) (q (w 0x544069436982a2 0x54408d405980b2 0x760a8801c81a7 0xd4a08dc1510285) (w 0x3cc04b40998132 0x50e19382c8812f 0xba43e880251191 0xba408f800b00ae))) (q (q (w 0x16f202bc0e300ae 0x34c2db411f87aa 0x54619380a281a7 0x6b402a804d13c9) (w 0x28c19c80d28593 0x84026811f0362 0x1ce416481ad00aa 0x20541318169032a)) (q (w 0x2c174821900ae 0xba41d583b100fe 0x4743c0404d81c6 0x48c1ab833303e6) (w 0x1134479891904c6 0x9400582e902d2 0x9602680b9003e 0x34e2fb82ef0c51)))))))) (q (q (q (q (q (q (q (w 0x941fe82b9017d 0x2fe005804d0172 0x9cc29e845705b9 0x259c326826d11c2) (w 0x20c315845b0cba 0x47e11a8571010e 0x2bc04980f50cc1 0x13405c81af09a2)) (q (w 0x15c40a80250016 0x10bc1a8828e81eb 0x18b41d0812f04da 0x17bc091c3af0cde) (w 0x47c07a808100f6 0x133c2b780dd000a 0x2fc0ca82310512 0x20540498395060e))) (q (q (w 0x13405c802500ae 0xae407140f58016 0x188c30a83af023f 0x87a0d6c3fd0c26) (w 0x104097812303ca 0x51c070866f0ce2 0x8c42b781af0a2e 0x71c030812681c3)) (q (w 0x18dc35b86710c0e 0x21406b81230556 0x38c1b780e10102 0x8c428484d10ade) (w 0x3d445880bf035e 0x2c1838025035a 0x2bc0498057102a 0x9602680b50172)))) (q (q (q (w 0x9402bc7d101c5 0x96026801f05d2 0x1db2026c1550751 0x64c153406190aa) (w 0x2fe3dd8696815f 0x13c4029806713c9 0x19e0d1834e80a7 0x73a06bc32f05fd)) (q (w 0x145c0d740e1867e 0xe3416c834481eb 0x48e1db863b0d82 0x9b20c9c0930189) (w 0x8841448043013e 0x18ac32b826b00ee 0x89c17880a2835b 0x7ce0ca85430652))) (q (q (w 0x2416182950689 0x27c1cc86d7044e 0x89e1db83108433 0xb64135c38704f5) (w 0x3de07b88fc8557 0x26da164c03b1359 0xe440c442dd8076 0x3dc07d80ff112e)) (q (w 0x3ee07788ae81ef 0xc542848265024d 0x22c402c8147035e 0x99c18a40ff8016) (w 0x2c458805901fe 0x1e2417240598142 0x16c11a40ff8016 0xa4c2ef82610bea))))) (q (q (q (q (w 0x16e2f381d70302 0x2212093c3ed0625 0x6642f785f50286 0xa442f741478016) (w 0x11cc20d82d508a6 0x178c022832f07c2 0x150c09385ed028e 0x179c11781950afe)) (q (w 0xa4c0e98815038a 0x17cc02d895704ee 0x3fc07780230bae 0x16e07b88ef13ca) (w 0x51e10982070335 0x2794024c0490bbd 0x71c0ff418181ee 0x17b409781271262))) (q (q (w 0x5140b281570f3a 0x49e11b85d90bd2 0x83c0b2c3430325 0x9240938247028e) (w 0x6bc2c885170302 0x22c42f98815045e 0x17d41db805b0016 0x49e07b80230bce)) (q (w 0x14c0af87c30711 0x55c1238213040e 0x74c02881bf0382 0x16c4f2800b024e) (w 0x51c0b280c880a7 0x24c01a40c98422 0xd0c0fa8073018a 0x14c00180c90c82)))) (q (q (q (w 0x2794477800b01de 0x179c2fa83b700b6 0x12201ac0f70046 0x23bc07b803504ea) (w 0xedc0ba403593ca 0x177c2fa80a103c6 0x2632024c26104ea 0xe341c3893104f2)) (q (w 0x16442c5845f03ba 0x8c4113821701e2 0xedc2478011045e 0x17642f482370bea) (w 0x8c2f385f3006a 0x255c0a2800b1162 0x279407b88ef01fe 0x3bc4ab81d70526))) (q (q (w 0xd402489e501fe 0x179c47785d70be6 0x2c45880f70046 0x8ec22f84e880a7) (w 0xedc10b82b5044e 0x2ec2ec85e90bea 0x16400588b111de 0x3bc14981d3102a)) (q (w 0x2ec4f285d90bd2 0x22c447785d70092 0x85c2fa40498016 0x7e402482370bb2) (w 0x8c2f385f3006a 0x3f201ac0f700a6 0x239c00e40198032 0x6401d802313da)))))) (q (q (q (q (q (w 0xdd200ec03501ee 0x5c00f8595042a 0x6542a18229055a 0x2442f180030662) (w 0x16cc07d8039003a 0x8c01a80190076 0x1302001c0ef01ee 0x5b423e82950816)) (q (w 0x5e329810b03c6 0x82a00cc2970a6d 0x76097806100ea 0x2052011c1b91029) (w 0xc067403580a2 0xa2441e80c48093 0x864155828880a3 0xe340518543076a))) (q (q (w 0x18dc349832f032a 0x28a024c0490d6e 0x10c1504053865e 0x16e04f828880b3) (w 0x1860038009051d 0x1ce0418371050d 0x2052041c1791029 0xc343fd40bb86ce)) (q (w 0x2c0e68116818b 0x4cc12b84f68193 0xbd410f823b019f 0x3be0d7851703c6) (w 0xa54190834507a9 0x42c08481b281e3 0x1ce03982c681ef 0x3ee1fc826d0ad1)))) (q (q (q (w 0x63207ec1bf1029 0xaaa07fc0a30612 0x19ac33a864d071a 0x45e0ca87390676) (w 0x15841db81230cc1 0x133c06e828901fe 0x7b412240ff832a 0x19d43388383071a)) (q (w 0x19419d83b70cd6 0x38a04fc0a1013e 0xb4c286412780fe 0x4ce0fe806b03ce) (w 0x4d20a2c03906c1 0xf0c0f8413580fe 0x95c28041478652 0x150c1a3415782ee))) (q (q (w 0x57e0d7819509ce 0x10c19682af0459 0xfd42b382570552 0xeac1a182d50902) (w 0x59621e83b10752 0x15641508147058d 0x88411782890086 0x14e029866482eb)) (q (w 0x20320afc33102bd 0x9f20bcc4070812 0x6060a3838d070e 0x12ac2b5814b06d1) (w 0xb5c0c084f91312 0x52e0f1848f0822 0x38a0c4c08501bd 0x164144418d86a6))))) (q (q (q (q (w 0x20413640598442 0x87a0c9c059010a 0x1340714199849a 0xe1c1c681968367) (w 0x19ac11780530afe 0x3fa029c665065e 0x3fe0ca85530142 0x6e6197821907b5)) (q (w 0x196a0c6c0750319 0xec41bf41cd8bca 0xedc02841d787b6 0x7b63eb828883cf) (w 0x65e14e82f3032d 0x177a0fac2bf02f1 0xcbc33241f9863a 0x626021818883fb))) (q (q (w 0x814158806d0529 0x19c411580a305b6 0x18b4337866503fa 0xc8c06f406d8cd6) (w 0x156429f856309ce 0x18dc15e863a83ff 0x1ca102c10b021e 0x198447f8175028e)) (q (w 0x194432b864d0c56 0x6542a1822f0ab2 0x52408480ce80e7 0x1a4c04d85fe819f) (w 0x15640c086b08137 0x1a94318822f00b2 0xc6c357868b0636 0xa242ac809e8293)))) (q (q (q (w 0xc24225409f845e 0xd341db834f0aa6 0x19a433b81950442 0x19a4332809f0346) (w 0x60204fc00b0292 0x18c435286b10326 0x8bc2ac80ff0d5e 0x1a620bac00b0293)) (q (w 0x5d4345842903ce 0x45c332419381a2 0x27c0c9862d0cd2 0x177204fc0e30016) (w 0x27c32a8651035a 0x1c077409f8016 0x87c4ec809d0c62 0x884144831b00be))) (q (q (w 0x8c42658195099e 0xebc1b4405f83c6 0x9bc0888239131a 0x1a5c346809703ce) (w 0x95c29184f502ea 0x42c0c882d9052e 0x10540508381062a 0x78c118858b0996)) (q (w 0x38c21280850102 0x27c20a800b00be 0x16c14a826a80bf 0xe3419d8189022e) (w 0x18b433a86690cca 0x1564267805f0cd6 0x17e005822f032a 0x193432880ff0ca9))))))) (q (q (q (q (q (q (w 0x52a02fc05f0016 0x5dc02e817f0b8e 0x9440df84ff03a6 0x42c0b581910072) (w 0x3441c0831501ba 0x16442ac80850102 0x654267828b0b3a 0x27e40a82310996)) (q (w 0x9ec24884950da5 0x8a4175840b065a 0xd0c156802f08fe 0x6542a1837906f6) (w 0x3640f982310b16 0x21403a8415013e 0xf22017c15f03c6 0x7d40ed83db06be))) (q (q (w 0x14f42aa820905c2 0x3340f9833d0542 0x1424017804501ee 0x6540d78559099e) (w 0x21c1ca84150516 0x38c2ef80850102 0x3aa017c05f00f6 0x49408481c101de)) (q (w 0x10c04e8815043e 0xb2c2658039007a 0x78c11882210512 0x684105409f882a) (w 0x16fc0e981c1024a 0x132c01c803d102a 0x19d411882210596 0x1084017c02f013e)))) (q (q (q (w 0xf405f8224807b 0xbe017866503c6 0x17c068809901c5 0x33c10f402f805e) (w 0xf60f182f5013a 0x19840c080770bb9 0x1944005862b0cae 0x2c11785590cbe)) (q (w 0x604330405f805e 0x8bc2ac805f00b2 0x193432b86510cbe 0x49c005802f0c56) (w 0x1d8c2a6809a805f 0xc07140598e9e 0x263a017c02f00bf 0xaf43304077846e))) (q (q (w 0x26622d865d12ce 0x4bc35982d70d95 0x78c1d782d10212 0x8c426581730132) (w 0x2c01781af0a12 0x205408f809981f2 0x26e005802f07fa 0x27e35981db0d95)) (q (w 0x2fe0e481c7056d 0xbc1fe800b023d 0xdb40998442819f 0x18ac068827f0636) (w 0x3e400584470caa 0x26604d88150132 0x19431886a503b5 0x101420c40eb8142))))) (q (q (q (q (w 0x15bc04f80bf080e 0x5cc182810d0462 0xa241b68085043a 0x3e4017809901d6) (w 0x26602f809b102a 0x12043e583430759 0x1fec126824b05aa 0x24c32d845b0406)) (q (w 0x8bc2ce80f9023e 0x8d42b882310b16 0x2c330802f07fa 0x80c0b588c88137) (w 0x2c32d809901f2 0x37408f8039005e 0x65426786610136 0x26e017800b07fa))) (q (q (w 0x19841db805101c5 0x26c32a844700a3 0xbc2f6409b8016 0x11f41ae8348813f) (w 0x27c1f980eb8902 0x21403d82a10a96 0x284118858b010e 0x27e10281e3013a)) (q (w 0x59c22c8171039d 0x95c01e83f308fa 0x88417a821f000e 0x132c0d28205013e) (w 0x78c04e82310b16 0x3e41fe800b023e 0x1e017809b0132 0xf6c125828d0889)))) (q (q (q (w 0x14f416081410146 0x15c4117859d0ab2 0xf622a86a5046a 0x884004876d13b1) (w 0xf415080850262 0x1943188455100e 0x3e405080070dd2 0x8c42b7822f0afe)) (q (w 0x3aa003c02f0136 0x42c00085490eba 0xe5415c81e30702 0x38c118858b0016) (w 0x1aa40f386ca807b 0xf6c1ea8046813f 0x94413684d70582 0x79c40386a5008f))) (q (q (w 0x8bc2bf855908aa 0x3be0ca84cf01ba 0x69407c82050bea 0xa2403d80850102) (w 0x21403d803d013e 0xf8c14480e30102 0x26407c83fd000e 0xbc04d8195099e)) (q (w 0x5941ed400780be 0x78c3db82e70d22 0x1acc04e809304c6 0x150c11785590c6a) (w 0x1b2c118858b032a 0x53c0eb8690807b 0xbc117855901c6 0x2c32d8093007a)))))) (q (q (q (q (q (w 0xf6003802f0dd2 0x4f41f0816303c1 0x6542a1807501b2 0x228402e409985aa) (w 0x4940d488b9135a 0x264110821f0072 0x8c4265828b0afe 0xf4071816b03c6)) (q (w 0x1edc17380c905fa 0x1c01782630126 0x11a02ec0a10892 0xf8402186d90586) (w 0x1edc16a82e70ca2 0x195c31584470cc2 0x6542ac854300ba 0xbc00582630516))) (q (q (w 0x2740498007034a 0x1341d883248087 0xd02023c0e3029e 0x15a41fc838d070e) (w 0x8c42b781490542 0x21ac05086a50c62 0x136117857f085a 0x4c411080090ed9)) (q (w 0x26118856f010a 0x2415082c70099 0x1a944ec842d10d6 0x10f402380650c62) (w 0x15fc01e80a10126 0x2c0038043045e 0x28a01ec00b1162 0x55a021c335032e)))) (q (q (q (w 0xe04040810b0322 0x222023c005062a 0xe1c11f838d0502 0x1e34216893110d6) (w 0x2c31586570cbe 0xdbc1518072809b 0xb340358267009a 0xbf4330816b04aa)) (q (w 0x16442bf82630192 0x11c32d80050516 0xa240ca84cf01ba 0x10f40d2803d005e) (w 0xa22002c00b000e 0xf40028047831a 0x79c00d8698800b 0x38c0a48289084a))) (q (q (w 0xf40058007000a 0x195400580508037 0x1401e800b0036 0x14f417083e0800b) (w 0x108407b81f30542 0x6542a180d9010a 0x87a00dc1af0a12 0x6a01ec2cb12c2)) (q (w 0x5a401e8395087a 0x132c0f1800704c6 0xbc00288150462 0x3342f1401b8016) (w 0x5a401e807b0036 0x132c40a80070016 0xbc13180050462 0x109410f401b83c6))))) (q (q (q (q (w 0x205400580a10f16 0x78c01782310996 0x25c16f89c6809b 0x14635e86af05ee) (w 0x80402882fb002d 0x9442b585230a76 0x5b40d581a7052a 0xe0404080850216)) (q (w 0x33414480dd062a 0x10f40f1801b009a 0x133c1178815000e 0x162c26581950aa6) (w 0xa1200bc0050462 0x1a3400dc24d017e 0x10409d803d0d22 0x63411082cb0072))) (q (q (w 0x142411884cb0126 0x109201ec047035e 0x6a023c0a10016 0x11c110821f0082) (w 0x284374878b0d4a 0x142411884cb0016 0x3ea00dc02f035e 0x4bc3bb4047821e)) (q (w 0x38c02381cd06f6 0xa2403a8081010a 0x2c00b803d0036 0x15bc40a8007087a) (w 0x86c01780050462 0x6640f4400580be 0x1dc1054007825e 0x7040b58125059a)))) (q (q (q (w 0x5e11884cb037e 0x132c1108909043d 0xb0c185401b8462 0x7f41ed80a70452) (w 0x1564335866500da 0x3640ca8543045e 0x1934040808504da 0xb14159403d8c5a)) (q (w 0x19c433782691206 0x44c1538272808f 0x1204075811b0736 0xc1c023821d08fa) (w 0xa5c2a48537007a 0x21c04280810002 0x1934337862d0cd6 0x113c118858b0ade))) (q (q (w 0x79405740018ce2 0xb5424082730882 0xec41d483ab0686 0x199403683db0cd2) (w 0x162c11785590c9a 0x113c11a85710462 0x19c4005822100c2 0xf601780050cde)) (q (w 0xecc1a2838d093d 0xa541ea8233072e 0xa7c02d858d0642 0xf418380250cd2) (w 0x113c000822100c2 0x19c4337862d0cd6 0x8c42c5822f0ab2 0x694002802f0016))))))))) (q (q (q (q (q (q (q (w 0x2c45340018126 0x6cc334403d800a 0x19941ed81b90762 0x8bc2ac862d0cd6) (w 0x11e04981950a86 0xc8419a80090531 0x8cc1a683b7100e 0x16742bf855908aa)) (q (w 0x19a402d8677045e 0x8840238307019e 0x18b43358001007a 0xbc005864d0cde) (w 0x7b40d280050ce2 0x6002800b0c9a 0x21404080190565 0x7741114019810e))) (q (q (w 0x88410f804103ca 0x3843eb82310996 0x19c433583a10862 0x193409782310ade) (w 0x136017866f0016 0x82c02081fb00dd 0xa241108041843e 0x2054097804d007a)) (q (w 0x132c326866f0002 0x14017800b0462 0x600280d10152 0x3c2020c12f0081) (w 0x10433a8009071a 0xc1c09d866900b6 0x88404980470072 0x1564265803d0512)))) (q (q (q (w 0x18b4335822f0462 0x2c326802f0cde 0x140458001000a 0x11e0c080528013) (w 0x10e117857f0085 0x6a413682f703f1 0x19bc316866b0262 0x14005864d005e)) (q (w 0x177c11e8674809b 0x8bc326804d0416 0x19a402d82310996 0xa2404980010276) (w 0x2c00282210072 0x9b4023404d807a 0x74c00d81e50cea 0xc640c488150b7e))) (q (q (w 0x8840268665139a 0x18b433580d1007a 0x421e864d0cde 0x133c11785590012) (w 0xbc0058005032a 0x600280d10152 0x145c06d804101bd 0x16434c400589ce)) (q (w 0x21fc47e40098d16 0x28a00dc0010126 0x447e402f8762 0x5ac11b8362807b) (w 0xc541c082f504c2 0x74c00b404184c6 0x20140de834c802f 0x11e097878b0d96))))) (q (q (q (q (w 0x136354894b0d5d 0x1b2c04880cb1355 0x13407682ad0f4e 0x87c0ec819b091a) (w 0xfc400b8815008e 0x2c46e8041069e 0x6bc28b81950aa6 0x8c42b7822f0b3a)) (q (w 0x1d402780250036 0x10601e83ef004e 0x8dc14981d50305 0xe0417a826102d6) (w 0x1040338135062a 0xfbc0278075004e 0x6bc28b800b007a 0xc9c44140418036))) (q (q (w 0x18a4402834d05aa 0x11e0ca85530c36 0xff413982d500ad 0xebc0b9834f07e2) (w 0x9c46e8017102a 0x11c1f7804f00ea 0x6c02080f9004a 0x1b2a00bc0010016)) (q (w 0x6e09781b70466 0x1f4c020c8e502a1 0x3b2023c7330122 0x8cc33b404d8576) (w 0x18a2027c6690b7e 0x14630d85b70466 0x1540318303112d 0x14402784490122)))) (q (q (q (w 0x14e00081950e72 0x4c074801b0289 0x4e1d7807f0126 0xff41a780271071) (w 0x11c40a8013009a 0x144071805301f2 0x1ce4000800b009e 0x15fc0d78509032a)) (q (w 0x22c40128017045e 0xa6c40640138016 0xe3421682390476 0xd7c31486270872) (w 0x5ec2bf85910146 0x185430b86210516 0xba00bc0010c1e 0xbe0a980e5135a))) (q (q (w 0xc0200bc013002e 0x4023c00b02f6 0x13e3d78118809b 0x4c00b804d04c6) (w 0xaa4428847c802f 0x28c2c586290f26 0x5ec0f18231071a 0x430e86150c4e)) (q (w 0x5c21e802f082a 0xec44a40178026 0x13618b844901ce 0x4c02381950e72) (w 0x9e200bc0170002 0x11f41fa856706b6 0x189c1c687930ae6 0x51c118858b0c3a)))))) (q (q (q (q (q (w 0x1460ca87390c52 0x9f424984590991 0x215c23e835f101a 0xf6c216838d0256) (w 0x188431381e30ee6 0x187430786150c2e 0x8bc2bf81950e72 0x15c4118858b0ade)) (q (w 0x1c1d74053846a 0x1d440a80390dc6 0x2d441c807901d2 0x14c0d7851711ba) (w 0x14c026800101f2 0x65439c80f90002 0x2552003c0170026 0x2d409f80e90096))) (q (q (w 0x134005883900f2 0x1ce40da800111fa 0x4c00b8195000e 0x5e005819c800f) (w 0x10c13d404b807a 0x9e2021c38d070e 0x13ac021886b070e 0x4bc20c83f90ace)) (q (w 0xe34216804b102a 0x4c348868d0d2e 0x8bc2bf843d000e 0x2392021c2310ade) (w 0xce1ed803305ba 0xcc354834d0d95 0x5c40a802f065e 0x65439c803d0026)))) (q (q (q (w 0x5e021822f0afe 0x5c1ed802f0ac1 0x1ce401e80130086 0x68c0274017832a) (w 0x5e01e8007002e 0xaa439284110229 0xf6c22a8437094e 0x189c31483df071a)) (q (w 0x187430786150c2e 0x16742bf81950e72 0x54c096402f845e 0x65439c81550ff2) (w 0x3e4000802f01c6 0x1e00380170026 0x1a2c00482c90699 0x2611a86650d32))) (q (q (w 0xf6c472803b062d 0xbc00481950e72 0x4c00380f90002 0xd3432a4001802e) (w 0x2c00088b0800f 0x2603f86e28003 0x25f2009c2ef0b69 0x40444b80130672)) (q (w 0x6000803d0206 0x2052004c00901c5 0x61c40a401783a6 0xce0dd8814805f) (w 0x205201dc1c31029 0x74440a403d830a 0x12e3ad88148087 0x1dc2026c2e31029))))) (q (q (q (q (w 0x14c440a404f834a 0x156438881480a7 0x205202bc8b31029 0x41c40a40598726) (w 0x1760cf881480b7 0x2052016c02d1029 0x30c40a40618156 0x19609c881480c7)) (q (w 0x28a000c05f0001 0x55406b406791ca 0x1e003866080d7 0x172036c2490001) (w 0xd52037c00104c6 0x10c02a805705da 0xbc041838b1256 0xbe037800100ba))) (q (q (w 0xf6c18680950615 0xf601e80008087 0x10a02ac05911b1 0x102433086290c76) (w 0x80c0fb82731052 0x8bc2ac83f3039e 0x15dc37f81af09ce 0x1a42021c38d0486)) (q (w 0x10c02bc6cb0656 0xd40e2808e8087 0xd94092803b0066 0x98446288968067) (w 0x1154247834b0f5a 0x403080330d96 0x1bfc117859d0afe 0xc3c00040338486)))) (q (q (q (w 0x88403482a6806b 0x63c011803901ba 0x10ec092800f038a 0x10b41b2882907be) (w 0x139c117857f07e6 0x1b412186ff035e 0x2007c04300ae 0x23541ed402380aa)) (q (w 0x225c011800f0d2e 0x156407c8033006a 0x3e017803d045e 0x2017c2030c51) (w 0x9c4000403382ba 0xee0c58000806b 0x2021c0b90001 0x2dc00040558162))) (q (q (w 0x166059800080af 0x202ec0ad0001 0x96c000406184ea 0x1ce12e800080df) (w 0x203bc2590001 0x12c000407984be 0x21e0d880008097 0x2026c04d0001)) (q (w 0x14c00040898fc6 0x22e49e800080a7 0x29a047c92f0001 0x239c000409180da) (w 0x25e1ac8000812b 0x204cc3850001 0x1fc4000409b879e 0x28605d8000813b))))))) (q (q (q (q (q (q (w 0x2041c0830001 0x10fc00040a7859e 0x2ae1c580008153 0x202dc05b0001) (w 0xdc000402d805a 0x2b64608000806f 0x2057c0d50001 0x1b4002400180c6)) (q (w 0x129414187f8800b 0x18e10682f902aa 0x38c007808d06a5 0x80c330400f8016) (w 0x5e4346406d8cb6 0x1e47f8006811b 0x26c058c8e50649 0x2ce01e805b001e))) (q (q (w 0xf4059809b11dd 0x37401c802c8137 0x3c0d784e7008e 0xb602d809b0126) (w 0x3bc3588123026d 0x6542a9842d0db6 0x21404082430dfe 0x3bc36940b38512)) (q (w 0x21404080b30c72 0x12435540b38512 0x38c04f80b30d9a 0x3c0168047000e) (w 0x17c02d809b0126 0xf6c0528218800f 0x150c1178559065e 0x2341218577032a)))) (q (q (q (w 0x1a007c22f0afe 0x188a003c0010016 0x1aaa016c621005e 0xbe35486b10406) (w 0x1ba024c06d0cb9 0xf403c405b82d6 0x1be01e808880db 0xcc03780650241)) (q (w 0x1c01e804d00da 0x282021c0430067 0xd4495401f803e 0xcc00f87af0106) (w 0x1d41be807c803f 0xa940f788fd0512 0x14c02587ed08ce 0x25c054808f023a))) (q (q (w 0x1ebc01e8093003e 0x38a00fc0330086 0x7c0da800702b6 0x1ce400b83168097) (w 0x37401c80fd032a 0x10c01e80330126 0x5e0258195099e 0x18a4038805d0bed)) (q (w 0x5c311861b0c2e 0x24c00f80430096 0x17401140178066 0x48200bc033002e) (w 0x1c03280ab0106 0x4005803d002e 0x9400180408003 0x1dc030838f10be))))) (q (q (q (q (w 0x6c3c5400383be 0xc940638012800f 0x225c47e80f3112e 0x29c0ef809d0006) (w 0x1b3c48889c88007 0x2b2009c6610d96 0x3e200bc0030076 0xd942f9401b8406)) (q (w 0x76410f807b01f2 0x4c00d816b00e6 0x8c426582430dfe 0xba009c12f006a) (w 0x111416a83ab044e 0xec422a82430aee 0x167436586c51082 0x5ac056401b845e))) (q (q (w 0x4e00986c90036 0x188c09783650c4d 0x90c37f80130c42 0xd402d80488027) (w 0xc00080170026 0x1db416180188007 0xc13187ae8027 0x24c2f28288802f)) (q (w 0x10bc2ec80188037 0x1ec07c89c9051e 0x33412186ff025e 0x5c00d80930512) (w 0x7c200cc0010006 0x1ce4129846d0552 0x4bc14782c5032a 0x1874016816f022a)))) (q (q (q (w 0x162c3148773092e 0x2724218860f0462 0x5c12186ff0c46 0x6e00080190c42) (w 0xe40d38143063d 0xb43fd82d50036 0x18a43b982430aee 0x5c311828f055a)) (q (w 0x400c8621025e 0x185c062801a803f 0x1dcc1218577003e 0x5c311828f0c52) (w 0x400c8621025e 0xb5400a841c8033 0x1fec0d581a708e6 0x8bc2bf804908aa))) (q (q (w 0x8d42b882310ade 0xe432e865b08b6 0x33406e86510cc2 0x6bc27380190c26) (w 0x400180170126 0x5601d80868007 0x139c06e80178126 0x76401b4019835e)) (q (w 0x11c0bd805101a6 0x105400c801b8c2e 0x10ca00cc003087a 0x40228697008a) (w 0x105400d40198032 0x6600c8003087a 0x3e195800f0121 0x2040d7850901ee)))))) (q (q (q (q (q (w 0x133c06e8221010a 0x8840b08001032a 0x6e110807b0bc6 0x2f42ff8105015d) (w 0xec4000803f0126 0x1084144401f84c2 0x16740b184af003e 0x1a5c4f38311045e)) (q (w 0x6400d80450d32 0x4a41f0401b8002 0x34c16a8852803f 0x150c00f817b07c2) (w 0x441d88617032a 0x18a400c86230f26 0x15405740198036 0x34c1d88061020a))) (q (q (w 0x185c0bd83db008e 0x6401f81950e72 0xc09380010036 0xec442985fa8033) (w 0xf841ed83c705aa 0x33200dc5630a8a 0x5e0008651002e 0x3c2a1800d066d)) (q (w 0xac06e8069032a 0x18ac47f801b09ce 0xf42006c0010ca2 0x195407188ff03fe) (w 0x5c3288661001a 0x6430980011202 0x17c0058003024e 0x40c4d680a28007)))) (q (q (q (w 0x8404c80e90762 0x3600180870052 0x93c0ca8739062d 0xc02c8003001a) (w 0x28c12081ca801b 0xa40b58007060a 0x25405388e50182 0x6bc28481950e72)) (q (w 0x2c00082310ade 0x940068003029a 0x2c00081b5009e 0xa003c00d002a) (w 0x17c071800700b2 0x1e0aa808a8007 0x179a006c0f50061 0xc0ff83d100d6))) (q (q (w 0x17d41978001008a 0x41dd800103d6 0x2c45889d50016 0x56093800f91fa) (w 0x1ec2ec80130be5 0x15bc004812f000a 0xc0008231035e 0x1862002c00f060e)) (q (w 0x8f4265856f003a 0x18843138231001a 0x5400080050bae 0x39a000c00b1162) (w 0xc9c0ac400591ca 0x4003809500ce 0x25400380b10006 0x1e07180010006))))) (q (q (w 0x28c00883390ba5 0x205c013817d091a 0x23941fe80f9029a 0x2602c8003012a) (w 0x15c0aa88f901cd 0x15640008095000a 0x1fc002c003045e 0x1403180088017)) (q (w 0x4001800b07fa 0x2f80e3000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h48 h55 h56 h59 h61 h69 h76 h95 h96 h97 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546832 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u18 Z1299 18),(R (R Z2539 u81 81) u97 97),Z3951⟩,⟨Z524,(R u63 Z1571 63),(R (R Z2938 u59 59) u61 61),Z4091⟩,⟨(R u96 Z806 96),(R u98 Z1943 98),Z3524,(R u96 Z806 96)⟩,⟨Z1058,(R u48 (R u44 Z2228 44) 48),Z3829,Z1058⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R Z1364 u59 59),Z2636,Z3975⟩,⟨Z634,(R u98 Z1735 98),(R (R Z3012 u124 124) u126 126),(R Z4122 u124 124)⟩,⟨(R u82 Z914 82),(R (R Z2008 u111 111) u119 119),Z3596,(R u82 Z914 82)⟩,⟨(R u82 Z1121 82),(R Z2300 u61 61),Z3875,(R u82 Z1121 82)⟩⟩,⟨⟨Z317,Z1414,(R (R Z2721 u55 55) u61 61),Z4022⟩,⟨Z695,(R u34 Z1800 34),Z3323,(R Z4151 u126 126)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2063 u112 112) u120 120),Z3684,(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u48 Z2342 48),Z3904,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z403,Z1500,Z2778,(R Z4049 u126 126)⟩,⟨Z750,(R Z1877 u5 5),Z3462,Z750⟩,⟨(R u82 Z1009 82),(R u44 (R u34 Z2131 34) 44),Z3763,(R u82 Z1009 82)⟩,⟨Z1247,(R u63 Z2398 63),(R Z3926 u76 76),Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1319 82),(R u34 (R u18 Z2560 18) 34),Z3958⟩,⟨Z536,(R u128 (R u96 Z1647 96) 128),(R (R Z2961 u123 123) u125 125),Z4103⟩,⟨(R u18 (R u1 Z833 1) 18),Z1962,Z3543,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u69 Z1065 69),(R u48 (R u44 Z2236 44) 48),Z3835,(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1370,(R (R Z2646 u119 119) u123 123),(R Z3980 u126 126)⟩,⟨(R u69 Z646 69),(R u98 Z1742 98),(R u44 Z3091 44),Z4127⟩,⟨Z924,(R u48 Z2013 48),Z3613,Z924⟩,⟨Z1135,(R (R Z2325 u111 111) u125 125),Z3882,Z1135⟩⟩,⟨⟨(R u69 Z328 69),Z1447,(R (R Z2747 u119 119) u125 125),(R Z4032 u124 124)⟩,⟨Z720,(R u98 Z1826 98),Z3328,(R Z4156 u124 124)⟩,⟨(R u18 Z972 18),Z2086,Z3703,(R u18 Z972 18)⟩,⟨(R u56 Z1189 56),Z2354,Z3911,(R u56 Z1189 56)⟩⟩,⟨⟨(R u1 Z417 1),Z1510,(R u56 Z2871 56),Z4055⟩,⟨(R (R Z774 u95 95) u111 111),(R u69 Z1893 69),Z3488,(R (R Z774 u95 95) u111 111)⟩,⟨Z1021,(R u98 Z2152 98),Z3774,Z1021⟩,⟨Z1260,(R u48 (R u44 Z2446 44) 48),(R Z3932 u76 76),Z1260⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),(R u82 Z1328 82),(R u98 (R u82 Z2586 82) 98),Z3963⟩,⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R u128 (R u96 Z1652 96) 128),Z2968,Z4108⟩,⟨(R u18 Z891 18),Z1980,Z3574,(R u18 Z891 18)⟩,⟨(R u18 Z1081 18),(R u48 (R u44 Z2242 44) 48),Z3858,(R u18 Z1081 18)⟩⟩,⟨⟨(R u69 Z281 69),(R (R Z1390 u95 95) u123 123),(R u56 Z2654 56),Z3997⟩,⟨Z654,Z1765,(R (R Z3200 u61 61) u64 64),(R Z4132 u126 126)⟩,⟨Z937,(R u48 Z2020 48),Z3635,Z937⟩,⟨(R Z1154 u55 55),Z2329,Z3886,(R Z1154 u55 55)⟩⟩,⟨⟨Z336,(R Z1470 u61 61),(R (R Z2752 u119 119) u125 125),Z4038⟩,⟨Z724,(R u98 Z1838 98),Z3339,(R Z4165 u124 124)⟩,⟨(R u18 Z985 18),Z2096,Z3738,(R u18 Z985 18)⟩,⟨(R u96 Z1213 96),(R (R Z2378 u112 112) u126 126),(R Z3916 u124 124),(R u96 Z1213 96)⟩⟩,⟨⟨(R u1 Z424 1),(R u96 Z1527 96),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4060⟩,⟨Z778,(R u34 Z1910 34),Z3496,Z778⟩,⟨Z1032,(R u44 Z2179 44),Z3789,Z1032⟩,⟨Z1274,Z2488,(R Z3937 u76 76),Z1274⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u82 Z1334 82),(R (R Z2616 u55 55) u59 59),Z3970⟩,⟨Z622,(R u34 (R u1 Z1668 1) 34),Z2977,(R Z4113 u126 126)⟩,⟨(R u82 Z907 82),Z1985,Z3589,(R u82 Z907 82)⟩,⟨(R u82 Z1109 82),Z2285,Z3866,(R u82 Z1109 82)⟩⟩,⟨⟨Z300,Z1398,(R (R Z2694 u120 120) u124 124),(R Z4013 u124 124)⟩,⟨(R u69 Z664 69),Z1780,Z3317,Z4144⟩,⟨Z950,(R u56 (R u48 Z2031 48) 56),Z3651,Z950⟩,⟨(R Z1176 u95 95),(R u48 Z2333 48),Z3898,(R Z1176 u95 95)⟩⟩,⟨⟨Z346,(R (R Z1496 u95 95) u125 125),(R u56 Z2757 56),Z4043⟩,⟨Z735,Z1860,Z3424,Z735⟩,⟨(R u82 Z999 82),(R (R Z2115 u73 73) u97 97),Z3758,(R u82 Z999 82)⟩,⟨Z1235,(R u63 (R u48 Z2388 48) 63),(R Z3920 u76 76),Z1235⟩⟩,⟨⟨Z517,(R u96 Z1540 96),Z2922,Z4079⟩,⟨(R u48 Z786 48),(R u98 Z1932 98),Z3506,(R u48 Z786 48)⟩,⟨Z1051,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3809,Z1051⟩,⟨Z1288,Z2513,Z3943,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u18 Z1303 18),Z2541,Z3954⟩,⟨Z525,(R u63 Z1572 63),Z2958,Z4093⟩,⟨(R u96 Z811 96),(R u98 Z1944 98),Z3525,(R u96 Z811 96)⟩,⟨(R u69 Z1059 69),(R u48 (R u44 Z2229 44) 48),Z3830,(R u69 Z1059 69)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R Z1366 u59 59),(R (R Z2641 u119 119) u123 123),Z3976⟩,⟨Z637,(R u98 Z1736 98),(R (R Z3013 u124 124) u126 126),(R Z4123 u126 126)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2009 u111 111) u119 119),Z3598,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1126,(R Z2302 u61 61),Z3877,Z1126⟩⟩,⟨⟨Z318,(R u96 Z1421 96),(R (R Z2722 u55 55) u61 61),Z4024⟩,⟨Z712,(R u44 (R u34 Z1801 34) 44),Z3324,(R Z4152 u126 126)⟩,⟨(R (R Z967 u67 67) u81 81),Z2064,Z3686,(R (R Z967 u67 67) u81 81)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u48 Z2343 48),Z3906,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z404,Z1506,Z2789,Z4051⟩,⟨Z751,(R u69 Z1882 69),Z3464,Z751⟩,⟨(R u82 Z1010 82),(R u34 Z2137 34),Z3764,(R u82 Z1010 82)⟩,⟨Z1248,(R u63 Z2401 63),(R Z3928 u76 76),Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1322 82),(R u34 (R u18 Z2561 18) 34),(R Z3959 u124 124)⟩,⟨Z557,(R u128 (R u96 Z1648 96) 128),(R (R Z2964 u123 123) u125 125),Z4104⟩,⟨(R u18 (R u1 Z836 1) 18),Z1965,Z3559,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u69 Z1069 69),(R u44 Z2239 44),Z3837,(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 Z244 69),Z1375,Z2647,Z3983⟩,⟨Z648,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3093 u59 59) u64 64),Z4128⟩,⟨Z926,(R u56 Z2014 56),Z3620,Z926⟩,⟨Z1141,(R (R Z2326 u111 111) u125 125),Z3883,Z1141⟩⟩,⟨⟨(R u69 Z329 69),Z1455,(R (R Z2748 u119 119) u125 125),(R Z4033 u126 126)⟩,⟨Z721,(R u98 Z1828 98),Z3333,(R Z4157 u126 126)⟩,⟨(R u18 Z974 18),Z2088,Z3706,(R u18 Z974 18)⟩,⟨(R u56 Z1192 56),Z2362,Z3912,(R u56 Z1192 56)⟩⟩,⟨⟨(R u1 Z420 1),Z1519,(R u56 Z2872 56),Z4057⟩,⟨(R (R Z775 u95 95) u111 111),(R u69 Z1894 69),Z3491,(R (R Z775 u95 95) u111 111)⟩,⟨Z1023,(R u98 Z2160 98),Z3784,Z1023⟩,⟨Z1262,(R u48 (R u44 Z2448 44) 48),(R Z3933 u76 76),Z1262⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R u82 Z1329 82),(R u98 (R u82 Z2587 82) 98),Z3964⟩,⟨Z618,(R u96 (R Z1653 u95 95) 96),Z2969,Z4109⟩,⟨(R u18 Z894 18),(R Z1982 u55 55),Z3575,(R u18 Z894 18)⟩,⟨(R u18 Z1083 18),(R u44 Z2243 44),Z3859,(R u18 Z1083 18)⟩⟩,⟨⟨Z287,(R (R Z1392 u95 95) u123 123),Z2656,Z4002⟩,⟨(R u69 Z658 69),Z1768,(R (R Z3201 u61 61) u64 64),Z4141⟩,⟨Z940,(R u56 Z2021 56),Z3639,Z940⟩,⟨(R Z1155 u55 55),(R u48 Z2330 48),(R Z3895 u76 76),(R Z1155 u55 55)⟩⟩,⟨⟨(R u69 Z340 69),(R Z1471 u61 61),Z2753,Z4039⟩,⟨Z725,(R u98 Z1841 98),Z3341,(R (R Z4167 u124 124) u126 126)⟩,⟨Z995,Z2102,Z3739,Z995⟩,⟨(R u96 Z1216 96),(R (R Z2379 u112 112) u126 126),(R Z3917 u126 126),(R u96 Z1216 96)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R u96 Z1528 96),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4062⟩,⟨(R u48 Z781 48),(R u34 Z1916 34),Z3498,(R u48 Z781 48)⟩,⟨Z1038,Z2211,Z3801,Z1038⟩,⟨(R (R Z1282 u73 73) u81 81),Z2499,(R (R Z3938 u76 76) u124 124),(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1341,(R (R Z2619 u55 55) u59 59),Z3971⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),Z2978,Z4114⟩,⟨(R u82 Z909 82),Z1991,Z3591,(R u82 Z909 82)⟩,⟨(R u82 Z1113 82),Z2294,Z3868,(R u82 Z1113 82)⟩⟩,⟨⟨Z308,Z1403,(R (R Z2699 u120 120) u124 124),(R Z4015 u126 126)⟩,⟨Z671,Z1789,Z3318,Z4148⟩,⟨Z952,Z2041,Z3665,Z952⟩,⟨(R (R Z1177 u95 95) u119 119),Z2337,Z3900,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z400,(R (R Z1497 u95 95) u125 125),Z2762,Z4044⟩,⟨Z747,Z1866,Z3445,Z747⟩,⟨(R u82 Z1000 82),(R u44 (R u34 Z2119 34) 44),Z3759,(R u82 Z1000 82)⟩,⟨Z1236,(R u63 (R u48 Z2390 48) 63),(R Z3922 u76 76),Z1236⟩⟩,⟨⟨Z518,(R u63 Z1566 63),(R (R Z2933 u59 59) u61 61),Z4081⟩,⟨(R u48 Z790 48),(R u98 Z1936 98),Z3510,(R u48 Z790 48)⟩,⟨(R u69 Z1052 69),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3813,(R u69 Z1052 69)⟩,⟨(R u18 Z1290 18),Z2525,Z3944,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u18 Z1306 18),(R u34 (R u18 Z2551 18) 34),Z3955⟩,⟨Z529,(R u63 Z1573 63),(R (R Z2959 u123 123) u125 125),(R Z4099 u124 124)⟩,⟨(R u96 Z817 96),(R u98 Z1948 98),Z3536,(R u96 Z817 96)⟩,⟨(R u69 Z1063 69),(R u48 (R u44 Z2230 44) 48),Z3831,(R u69 Z1063 69)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R Z1367 u59 59),(R (R Z2642 u119 119) u123 123),Z3978⟩,⟨(R Z639 u5 5),(R u98 Z1739 98),(R (R Z3017 u124 124) u126 126),Z4125⟩,⟨Z917,(R (R Z2010 u111 111) u119 119),Z3601,Z917⟩,⟨Z1129,Z2307,Z3880,Z1129⟩⟩,⟨⟨Z320,(R u96 Z1425 96),(R (R Z2724 u55 55) u61 61),Z4027⟩,⟨Z718,(R u34 Z1802 34),Z3325,Z4153⟩,⟨Z970,Z2076,Z3688,Z970⟩,⟨Z1182,(R u48 Z2344 48),Z3908,Z1182⟩⟩,⟨⟨Z405,Z1507,(R (R Z2800 u120 120) u126 126),Z4053⟩,⟨Z752,(R u69 Z1888 69),Z3465,Z752⟩,⟨(R u82 Z1011 82),(R u98 Z2148 98),Z3765,(R u82 Z1011 82)⟩,⟨Z1251,(R u63 Z2402 63),(R Z3929 u76 76),Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1323 82),(R u98 (R u82 Z2577 82) 98),(R Z3960 u126 126)⟩,⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R u128 (R u96 Z1650 96) 128),Z2965,Z4106⟩,⟨(R u18 (R u1 Z838 1) 18),Z1971,Z3560,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1076,(R u48 (R u44 Z2240 44) 48),Z3848,Z1076⟩⟩,⟨⟨(R u69 Z275 69),Z1381,(R u56 Z2652 56),Z3985⟩,⟨(R u69 Z652 69),Z1746,(R (R Z3198 u61 61) u64 64),Z4130⟩,⟨Z934,(R u48 Z2016 48),Z3632,Z934⟩,⟨(R Z1151 u55 55),(R Z2327 u125 125),Z3884,(R Z1151 u55 55)⟩⟩,⟨⟨(R u69 Z330 69),Z1464,(R (R Z2750 u119 119) u125 125),Z4034⟩,⟨Z722,(R u98 Z1829 98),Z3335,(R Z4160 u124 124)⟩,⟨(R u18 Z981 18),Z2091,Z3733,(R u18 Z981 18)⟩,⟨(R u96 Z1210 96),Z2364,Z3913,(R u96 Z1210 96)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1521 u32 32),(R u56 Z2878 56),Z4058⟩,⟨(R (R Z776 u95 95) u111 111),(R u69 Z1898 69),Z3493,(R (R Z776 u95 95) u111 111)⟩,⟨Z1025,(R u98 Z2161 98),Z3786,Z1025⟩,⟨Z1265,(R u48 (R u44 Z2453 44) 48),(R Z3934 u76 76),Z1265⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R u82 Z1331 82),Z2594,Z3965⟩,⟨Z619,(R u34 (R u1 Z1663 1) 34),Z2971,Z4111⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1983 u55 55),Z3577,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1087 18),Z2276,Z3861,(R u18 Z1087 18)⟩⟩,⟨⟨Z288,(R (R Z1393 u95 95) u123 123),(R u56 Z2664 56),Z4005⟩,⟨(R u69 Z659 69),Z1770,(R u63 Z3246 63),Z4142⟩,⟨Z941,(R u56 (R u48 Z2025 48) 56),Z3641,Z941⟩,⟨Z1156,(R u48 Z2331 48),Z3896,Z1156⟩⟩,⟨⟨(R u69 Z341 69),(R Z1473 u61 61),(R u56 Z2755 56),Z4040⟩,⟨Z726,Z1852,Z3352,Z726⟩,⟨(R u82 Z997 82),(R (R Z2112 u73 73) u97 97),Z3749,(R u82 Z997 82)⟩,⟨(R u96 Z1222 96),(R (R Z2381 u112 112) u126 126),(R Z3918 u76 76),(R u96 Z1222 96)⟩⟩,⟨⟨Z512,(R u96 Z1529 96),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z4063 u124 124)⟩,⟨Z782,(R u34 Z1918 34),Z3500,Z782⟩,⟨(R Z1044 u5 5),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3803,(R Z1044 u5 5)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2511,(R (R Z3939 u76 76) u126 126),(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1355,(R (R Z2620 u55 55) u59 59),Z3973⟩,⟨Z630,(R u34 Z1719 34),Z2989,Z4117⟩,⟨(R u82 Z910 82),(R (R Z2005 u111 111) u119 119),Z3594,(R u82 Z910 82)⟩,⟨(R u82 Z1115 82),(R Z2297 u61 61),Z3873,(R u82 Z1115 82)⟩⟩,⟨⟨Z309,Z1404,Z2700,Z4017⟩,⟨Z681,(R (R Z1795 u67 67) u97 97),Z3319,(R Z4149 u124 124)⟩,⟨Z961,Z2044,Z3670,Z961⟩,⟨(R Z1178 u119 119),Z2339,Z3901,(R Z1178 u119 119)⟩⟩,⟨⟨Z401,(R Z1498 u125 125),(R u56 Z2767 56),Z4045⟩,⟨Z748,(R Z1874 u5 5),Z3456,Z748⟩,⟨(R u82 Z1007 82),(R u34 Z2125 34),Z3761,(R u82 Z1007 82)⟩,⟨Z1239,(R u63 (R u48 Z2392 48) 63),(R Z3923 u76 76),Z1239⟩⟩,⟨⟨Z519,(R u63 Z1568 63),(R (R Z2934 u59 59) u61 61),Z4083⟩,⟨(R u48 Z792 48),(R u98 Z1937 98),Z3517,(R u48 Z792 48)⟩,⟨Z1053,(R (R Z2222 u111 111) u123 123),Z3823,Z1053⟩,⟨(R u18 Z1293 18),(R (R Z2537 u81 81) u97 97),Z3945,(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u82 Z1316 82),(R u34 (R u18 Z2557 18) 34),Z3956⟩,⟨Z531,(R u128 (R u96 Z1645 96) 128),(R (R Z2960 u123 123) u125 125),(R Z4101 u126 126)⟩,⟨(R (R Z825 u76 76) u112 112),Z1958,Z3540,(R (R Z825 u76 76) u112 112)⟩,⟨Z1064,(R u48 (R u44 Z2235 44) 48),Z3833,Z1064⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1369,(R (R Z2645 u119 119) u123 123),(R Z3979 u124 124)⟩,⟨(R Z643 u5 5),(R u98 Z1740 98),(R u44 Z3085 44),Z4126⟩,⟨Z922,Z2011,Z3603,Z922⟩,⟨Z1132,(R (R Z2323 u111 111) u125 125),Z3881,Z1132⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1444 u76 76) u124 124),(R (R Z2726 u55 55) u61 61),Z4029⟩,⟨Z719,(R u44 (R u34 Z1810 34) 44),Z3327,Z4155⟩,⟨(R u18 Z971 18),Z2083,Z3697,(R u18 Z971 18)⟩,⟨(R u56 Z1186 56),(R u48 Z2345 48),Z3910,(R u56 Z1186 56)⟩⟩,⟨⟨(R u1 Z408 1),Z1509,(R (R Z2805 u120 120) u126 126),Z4054⟩,⟨(R (R Z773 u95 95) u111 111),Z1892,Z3467,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1012 82),(R u98 Z2151 98),Z3773,(R u82 Z1012 82)⟩,⟨Z1259,(R u48 (R u44 Z2436 44) 48),(R Z3930 u76 76),Z1259⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1325 82),(R u98 (R u82 Z2583 82) 98),Z3961⟩,⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R u128 (R u96 Z1651 96) 128),Z2966,Z4107⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1979 u55 55),Z3572,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1077 18),(R u48 (R u44 Z2241 44) 48),Z3854,(R u18 Z1077 18)⟩⟩,⟨⟨(R u69 Z276 69),(R (R Z1389 u95 95) u123 123),(R u56 Z2653 56),Z3993⟩,⟨(R u69 Z653 69),Z1753,(R (R Z3199 u61 61) u64 64),(R Z4131 u124 124)⟩,⟨Z935,(R u56 (R u48 Z2019 48) 56),Z3633,Z935⟩,⟨(R Z1153 u55 55),(R (R Z2328 u111 111) u125 125),Z3885,(R Z1153 u55 55)⟩⟩,⟨⟨Z335,(R Z1469 u61 61),(R Z2751 u125 125),Z4036⟩,⟨Z723,(R u98 Z1837 98),Z3337,(R Z4161 u126 126)⟩,⟨(R u18 Z983 18),Z2093,Z3735,(R u18 Z983 18)⟩,⟨Z1211,(R (R Z2376 u112 112) u126 126),Z3915,Z1211⟩⟩,⟨⟨(R u1 Z423 1),(R Z1526 u32 32),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4059⟩,⟨Z777,(R u34 Z1906 34),Z3495,Z777⟩,⟨Z1027,Z2170,Z3787,Z1027⟩,⟨Z1268,(R (R u48 Z2459 48) u64 64),(R Z3935 u76 76),Z1268⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u82 Z1332 82),(R (R Z2615 u55 55) u59 59),Z3969⟩,⟨Z621,(R u34 (R u1 Z1666 1) 34),Z2972,(R Z4112 u124 124)⟩,⟨(R u82 Z906 82),(R Z1984 u55 55),Z3579,(R u82 Z906 82)⟩,⟨(R u18 Z1089 18),Z2283,Z3862,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z299 u66 66),Z1394,(R u56 Z2665 56),Z4007⟩,⟨Z660,Z1777,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4143⟩,⟨Z948,(R u56 (R u48 Z2028 48) 56),Z3644,Z948⟩,⟨Z1161,(R u48 Z2332 48),Z3897,Z1161⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1495 u95 95) u125 125),(R u56 Z2756 56),Z4042⟩,⟨Z729,Z1854,Z3385,Z729⟩,⟨(R u82 Z998 82),(R (R Z2114 u73 73) u97 97),Z3756,(R u82 Z998 82)⟩,⟨(R u96 Z1225 96),(R u63 (R u48 Z2385 48) 63),(R Z3919 u76 76),(R u96 Z1225 96)⟩⟩,⟨⟨Z513,(R u96 Z1538 96),Z2912,(R Z4064 u126 126)⟩,⟨(R u48 Z784 48),(R u34 Z1922 34),Z3505,(R u48 Z784 48)⟩,⟨(R Z1046 u5 5),(R (R Z2218 u108 108) u111 111),Z3806,(R Z1046 u5 5)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2512,Z3940,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z1363 u59 59),Z2623,Z3974⟩,⟨Z631,(R u34 (R Z1729 u2 2) 34),Z2991,Z4119⟩,⟨(R u82 Z912 82),(R Z2006 u111 111),Z3595,(R u82 Z912 82)⟩,⟨(R u82 Z1120 82),(R Z2299 u61 61),Z3874,(R u82 Z1120 82)⟩⟩,⟨⟨Z310,Z1410,Z2710,Z4020⟩,⟨Z694,(R (R Z1796 u67 67) u97 97),Z3321,(R Z4150 u124 124)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2058 u112 112) u120 120),Z3680,(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u48 Z2341 48),Z3902,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z402,(R (R Z1499 u95 95) u125 125),(R u56 Z2768 56),(R Z4048 u124 124)⟩,⟨Z749,(R Z1875 u5 5),Z3460,Z749⟩,⟨(R u82 Z1008 82),(R u44 (R u34 Z2128 34) 44),Z3762,(R u82 Z1008 82)⟩,⟨Z1242,(R u63 Z2396 63),(R Z3924 u76 76),Z1242⟩⟩,⟨⟨Z522,(R u63 Z1569 63),(R (R Z2935 u59 59) u61 61),Z4088⟩,⟨(R u48 Z795 48),(R u98 Z1942 98),Z3521,(R u48 Z795 48)⟩,⟨(R u69 Z1057 69),(R u48 (R u44 Z2224 44) 48),Z3826,(R u69 Z1057 69)⟩,⟨(R u18 Z1297 18),(R (R Z2538 u81 81) u97 97),Z3949,(R u18 Z1297 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
