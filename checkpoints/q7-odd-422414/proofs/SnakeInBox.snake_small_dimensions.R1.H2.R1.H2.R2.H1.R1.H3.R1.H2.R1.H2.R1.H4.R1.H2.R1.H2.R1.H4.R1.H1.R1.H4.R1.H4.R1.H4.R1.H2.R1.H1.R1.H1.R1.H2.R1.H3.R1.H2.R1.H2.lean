import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 155655) (lf 12282306727) (lf 15101272217) (lf 15369175064)) (node (lf 1187983) (lf 16443187381) (lf 128108608413863) (lf 131953610063926)) (node (lf 101715631349911) (lf 68723570860061) (lf 1693419987324829752) (lf 15435907174)) (node (lf 18144022470681) (lf 1663051) (lf 3293509) (lf 18144022470681))) (node (node (lf 10134610055) (lf 15637749897) (lf 14698504347) (lf 126454307012636)) (node (lf 1204243) (lf 101167352037526) (lf 9150634525732254580904) (lf 123158187999296)) (node (lf 32437673631771) (lf 1581121) (lf 1711436585663037532) (lf 32437673631771)) (node (lf 35736342700049) (lf 13624729743) (lf 3359079) (lf 35736342700049))) (node (node (lf 1006739467) (lf 15906349229) (lf 121510733455517) (lf 10604068894)) (node (lf 117108257235091) (lf 106115288719513) (lf 925799) (lf 16107044931)) (node (lf 120407194820747) (lf 1630403) (lf 3522845) (lf 120407194820747)) (node (lf 123705863938201) (lf 133604958691475) (lf 3219847) (lf 123705863938201))) (node (node (lf 95118293082253) (lf 92487031301390908245950482) (lf 15101264032) (lf 16107044899)) (node (lf 10671562903) (lf 1414163272303001642) (lf 1666395090623021106) (lf 126458870415456)) (node (lf 8117288054694580748428) (lf 15503794375) (lf 3408183) (lf 8117288054694580748428)) (node (lf 1368227) (lf 14564253847) (lf 123154966773776) (lf 1368227)))) (node (node (node (lf 1335431) (lf 12282290311) (lf 136904298930389) (lf 133051108442136)) (node (lf 10671480967) (lf 31339772796951) (lf 127008761233574) (lf 105565599039546)) (node (lf 101715094446217) (lf 106115557187741) (lf 136905574121688) (lf 138553901154406)) (node (lf 18144022437905) (lf 14698504331) (lf 3162451) (lf 18144022437905))) (node (node (lf 13355901063) (lf 10994736873683535806474) (lf 53332555817037) (lf 136349911810076)) (node (lf 12013707411) (lf 35737953558569) (lf 7315742763) (lf 131954281152576)) (node (lf 32437673615371) (lf 1441187618913386528) (lf 16980484317) (lf 32437673615371)) (node (lf 88521357631641) (lf 1622158) (lf 3359091) (lf 88521357631641))) (node (node (lf 5033517067) (lf 1392806) (lf 139103322218701) (lf 138549069316126)) (node (lf 117108525703317) (lf 106115288703129) (lf 925801) (lf 16643981379)) (node (lf 8043618171440365453450) (lf 598083) (lf 3490079) (lf 8043618171440365453450)) (node (lf 106113677861009) (lf 8929206032956583854226) (lf 3441021) (lf 106113677861009))) (node (node (lf 918828891648401546) (lf 102816485367955) (lf 1089996469384528034) (lf 16643981347)) (node (lf 10671546515) (lf 12685107379) (lf 68727597867123) (lf 136354475212896)) (node (lf 8117414157133615890572) (lf 1630343) (lf 3391803) (lf 8117414157133615890572)) (node (lf 10773348927599370633250) (lf 14497136790) (lf 131951059927056) (lf 10773348927599370633250)))) (node (node (node (lf 1597579) (lf 8486322021408760414342) (lf 123709622395033) (lf 100066027552796)) (node (lf 3288473615) (lf 1396146674501730326) (lf 108807456308923179341512744) (lf 126456320278586)) (node (lf 119309428007049) (lf 106115557138589) (lf 2072819) (lf 16912449642)) (node (lf 53328528793617) (lf 630797) (lf 3318163) (lf 53328528793617))) (node (node (lf 84122371432583) (lf 837764100167843978) (lf 68725987057749) (lf 102265185058846)) (node (lf 14161207443) (lf 66524279136281) (lf 1941613) (lf 14631329882)) (node (lf 120407194837147) (lf 12953551032) (lf 3326211) (lf 120407194837147)) (node (lf 88521357598865) (lf 7584096273) (lf 3252619) (lf 88521357598865))) (node (node (lf 11476787339) (lf 11409866894) (lf 139103053652125) (lf 1335363)) (node (lf 30238650343447) (lf 136902151184553) (lf 16175169768) (lf 123159932829786)) (node (lf 121506840682651) (lf 1745091) (lf 3227941) (lf 121506840682651)) (node (lf 7084274890716363292816) (lf 14564368595) (lf 83572547584016) (lf 7084274890716363292816))) (node (node (lf 87420906365067) (lf 8929061900174174208146) (lf 958565) (lf 105565330604086)) (node (lf 12282224791) (lf 846779546229620890) (lf 136905641320629) (lf 868453)) (node (lf 1288047087694561294) (lf 7047159881) (lf 3375425) (lf 1288047087694561294)) (node (lf 1417385) (lf 66526963769417) (lf 86871619387416) (lf 1417385)))) (node (node (node (lf 1543626759) (lf 12416524455) (lf 1794139) (lf 13087506460)) (node (lf 720655664502898824) (lf 101717107859607) (lf 136904835915977) (lf 136351925076026)) (node (lf 7969822186296669536392) (lf 139101174472861) (lf 1990843) (lf 136355683172466)) (node (lf 53328528777241) (lf 15906611405) (lf 3490145) (lf 53328528777241))) (node (node (lf 110511187435657) (lf 12684992683) (lf 123709890978005) (lf 119857371365406)) (node (lf 7748434236364146507923) (lf 106115288719541) (lf 132507057627309) (lf 15435874371)) (node (lf 120407060603019) (lf 1597507) (lf 3547567) (lf 120407060603019)) (node (lf 123705863954577) (lf 12470404363979179180050) (lf 3449251) (lf 123705863954577))) (node (node (lf 13624500363) (lf 1466419) (lf 1585320401323098144) (lf 15435874339)) (node (lf 100615582834835) (lf 9150418326558640242840) (lf 64329148424243) (lf 133055537627226)) (node (lf 121506572230797) (lf 1745101) (lf 3244331) (lf 121506572230797)) (node (lf 319523) (lf 16443449557) (lf 100065222246416) (lf 319523))) (node (node (lf 9731956871) (lf 12685058227) (lf 2007269) (lf 123157516910646)) (node (lf 84628054252200188107210772) (lf 35738222026781) (lf 2039929) (lf 16241279077)) (node (lf 87971601793166) (lf 15638143177) (lf 3522881) (lf 87971601793166)) (node (lf 1876149) (lf 16711885013) (lf 105563317338136) (lf 1876149))))) (node (node (node (node (lf 9518817198302440800262) (lf 11342766215) (lf 16711885001) (lf 126454038577176)) (node (lf 10671480971) (lf 12685058197) (lf 127558852821190) (lf 133053121708086)) (node (lf 119307817394327) (lf 68723839311901) (lf 136905641238745) (lf 131956831289446)) (node (lf 18144022470673) (lf 12175328511995280900106) (lf 3342661) (lf 18144022470673))) (node (node (lf 11208351879) (lf 1400875) (lf 990912328639266970) (lf 10469851164)) (node (lf 1543675923) (lf 100617260679318) (lf 9150666052578913616040) (lf 15369502784)) (node (lf 50029859676187) (lf 35738222010417) (lf 1711436585663037500) (lf 50029859676187)) (node (lf 53328528744465) (lf 1654982) (lf 3211625) (lf 53328528744465))) (node (node (lf 2885787659) (lf 15906218125) (lf 121510733389981) (lf 131951999451166)) (node (lf 99516339626131) (lf 136902151184567) (lf 876647) (lf 16107724912)) (node (lf 120409073901723) (lf 1663171) (lf 3359007) (lf 120409073901723)) (node (lf 106113677893777) (lf 16309248211) (lf 3375485) (lf 106113677893777))) (node (node (lf 112710479126669) (lf 102816619602099) (lf 123709823844512) (lf 16107462768)) (node (lf 10268893319) (lf 1414163272303001626) (lf 16309313715) (lf 15033253984)) (node (lf 8117414157133615939732) (lf 15503794375) (lf 3424567) (lf 8117414157133615939732)) (node (lf 1400995) (lf 14161600663) (lf 15369109520) (lf 1400995)))) (node (node (node (lf 1597575) (lf 15503646887) (lf 123709622493337) (lf 136349643374616)) (node (lf 10671480967) (lf 31339772698647) (lf 1908841) (lf 12482797626)) (node (lf 119309428007061) (lf 139101174472891) (lf 136905574121656) (lf 16107044970)) (node (lf 35736342749209) (lf 981896882577490058) (lf 3359067) (lf 35736342749209))) (node (node (lf 13356032135) (lf 12550774955) (lf 68725987057755) (lf 138548935098396)) (node (lf 14161191059) (lf 35737953558553) (lf 59930564976683) (lf 133053792796736)) (node (lf 50031738740763) (lf 1441187618644951072) (lf 1139544861982818492) (lf 50031738740763)) (node (lf 88521357631633) (lf 13557612686) (lf 3391859) (lf 88521357631633))) (node (node (lf 10403029131) (lf 11409866894) (lf 123709890863261) (lf 12215148598)) (node (lf 954862087250813074) (lf 136902151184565) (lf 7584161841) (lf 16644595832)) (node (lf 8043618172539877081226) (lf 11953940565911115726914) (lf 3522847) (lf 8043618172539877081226)) (node (lf 123705863905425) (lf 7852433491) (lf 3506557) (lf 123705863905425))) (node (node (lf 1171471) (lf 102816619585683) (lf 827491) (lf 16644333688)) (node (lf 12282159251) (lf 12685107371) (lf 112434676557187076642734132) (lf 138553498501216)) (node (lf 1302559) (lf 15503777927) (lf 3506491) (lf 1302559)) (node (lf 1384611) (lf 14094483606) (lf 133050571571216) (lf 1384611)))) (node (node (node (lf 1335443) (lf 3288670247) (lf 136904298930329) (lf 102265050841116)) (node (lf 79724190736521) (lf 1396146124410372118) (lf 136905372803303) (lf 12483117114)) (node (lf 6789122479188201341064) (lf 139101174472885) (lf 2072795) (lf 133057014022256)) (node (lf 53330676293663) (lf 14832738507) (lf 3375457) (lf 53330676293663))) (node (node (lf 92919001325703) (lf 3288703019) (lf 68725987057741) (lf 105563719991326)) (node (lf 12013756563) (lf 66524816023605) (lf 110016382146554406048989228) (lf 15033172035)) (node (lf 102814874558611) (lf 106115490054304) (lf 3350935) (lf 102814874558611)) (node (lf 106113677910169) (lf 1513271052548505616) (lf 3375481) (lf 106113677910169))) (node (node (lf 13624270987) (lf 35737416605713) (lf 9298167940976811344028) (lf 1597603)) (node (lf 30238650327059) (lf 136902151184537) (lf 1974508) (lf 126458467762266)) (node (lf 86322065875085) (lf 1679561) (lf 3309861) (lf 86322065875085)) (node (lf 8264866511433774596240) (lf 14832804051) (lf 85771570872336) (lf 8264866511433774596240))) (node (node (lf 9731956875) (lf 3825639475) (lf 1876195) (lf 12214362166)) (node (lf 12282159239) (lf 1548349) (lf 139104933028021) (lf 1876074)) (node (lf 720663361889681550) (lf 14564270279) (lf 3408193) (lf 720663361889681550)) (node (lf 1482921) (lf 53332287234073) (lf 10939990040) (lf 1482921)))) (node (node (node (lf 2617368583) (lf 15637749927) (lf 1558296054712647706) (lf 119857237147676)) (node (lf 87970662170764) (lf 100617327796375) (lf 136904835915945) (lf 138550948364346)) (node (lf 7969822190145161576584) (lf 139100905971869) (lf 1794235) (lf 138554706460786)) (node (lf 35736342732817) (lf 14832738445) (lf 3514795) (lf 35736342732817))) (node (node (lf 756688309946753158) (lf 11611234445) (lf 123709890977997) (lf 123155906297886)) (node (lf 15944596496403) (lf 101717107974297) (lf 1135039063399366828) (lf 15436636262)) (node (lf 102815008776339) (lf 614467) (lf 3424537) (lf 102815008776339)) (node (lf 123708011454623) (lf 12470512450370236071954) (lf 3506553) (lf 123708011454623))) (node (node (lf 42333143965709) (lf 32439284441139) (lf 15101296856) (lf 15436374118)) (node (lf 10268893331) (lf 9150449853405299277976) (lf 63228563054643) (lf 136354072559706)) (node (lf 103914386137229) (lf 1026937276964864194) (lf 3326251) (lf 103914386137229)) (node (lf 352291) (lf 14564368533) (lf 105562780467216) (lf 352291))) (node (node (lf 9731956871) (lf 12148170901) (lf 1892455) (lf 15369420854)) (node (lf 84628054252200188107210760) (lf 68723839311931) (lf 1693419988130267224) (lf 16242221170)) (node (lf 87971601760398) (lf 14564270217) (lf 3547567) (lf 87971601760398)) (node (lf 1026919682631073954) (lf 14564368537) (lf 10201096216) (lf 1026919682631073954))))) (node (node (node (node (lf 1138823) (lf 15503532199) (lf 14564270233) (lf 10201415704)) (node (lf 10671480971) (lf 16443220149) (lf 127558852821158) (lf 136351656640566)) (node (lf 101715094462601) (lf 106115557187765) (lf 136905641107641) (lf 133056342933606)) (node (lf 35736342749213) (lf 14698520779) (lf 3342667) (lf 35736342749213))) (node (node (lf 13355835527) (lf 58827831877675) (lf 1810525) (lf 131951865233436)) (node (lf 10134659219) (lf 1515577) (lf 7315742819) (lf 126456722931776)) (node (lf 50031738724379) (lf 1441187618913452080) (lf 1711436585662906428) (lf 50031738724379)) (node (lf 53330676293657) (lf 13557612686) (lf 3342701) (lf 53330676293657))) (node (node (lf 5033287691) (lf 1062952877763674252) (lf 139103322218709) (lf 133051511095326)) (node (lf 117108525670547) (lf 136901614297257) (lf 201218144944230) (lf 16241279043)) (node (lf 120409073868947) (lf 1728707) (lf 3408159) (lf 120409073868947)) (node (lf 123705863938193) (lf 14698569875) (lf 3391869) (lf 123705863938193))) (node (node (lf 112711552868493) (lf 100617462112403) (lf 106993846205060452603936802) (lf 16241279011)) (node (lf 12282175639) (lf 1414163272302936090) (lf 1099011914909499570) (lf 131956428636256)) (node (lf 8117414157133615939724) (lf 13490512007) (lf 3506487) (lf 8117414157133615939724)) (node (lf 1466531) (lf 14497235142) (lf 126453501706256) (lf 1466531)))) (node (node (node (lf 1204363) (lf 15503515783) (lf 136903762026649) (lf 86871887822876)) (node (lf 1171591) (lf 1396146674501828646) (lf 66527500755017) (lf 13087752250)) (node (lf 101715631349897) (lf 103916399665309) (lf 136905573990584) (lf 16241279082)) (node (lf 53328528793625) (lf 1679437) (lf 3391835) (lf 53328528793625))) (node (node (lf 13745036271623) (lf 11611234443) (lf 53332555816989) (lf 10940039198)) (node (lf 10403111059) (lf 66524816023607) (lf 7181459499) (lf 136352327729216)) (node (lf 87421711769747) (lf 106115557171361) (lf 3162371) (lf 87421711769747)) (node (lf 106113677910173) (lf 6510190609) (lf 3539315) (lf 106113677910173))) (node (node (lf 13624254603) (lf 1392782) (lf 139103322218653) (lf 12886237248)) (node (lf 954862087519248530) (lf 136901614280857) (lf 925745) (lf 16912449603)) (node (lf 85837127663781805736280084) (lf 1646787) (lf 3178789) (lf 85837127663781805736280084)) (node (lf 123708011454617) (lf 5973385237) (lf 3539325) (lf 123708011454617))) (node (node (lf 17043571204107) (lf 133602945163411) (lf 860261) (lf 16912769148)) (node (lf 100615985488007) (lf 12550824107) (lf 139104933028083) (lf 15435874405)) (node (lf 1288047087694594070) (lf 15503777927) (lf 3522875) (lf 1288047087694594070)) (node (lf 1417379) (lf 1777753) (lf 136349106503696) (lf 1417379)))) (node (node (node (lf 1597587) (lf 3825606697) (lf 136903761928345) (lf 105563585773596)) (node (lf 88520417992841) (lf 101717107957927) (lf 132506789404873) (lf 131953878499386)) (node (lf 7969714099905612644488) (lf 106115557073053) (lf 2072763) (lf 136355548954736)) (node (lf 18143888220177) (lf 15906480331) (lf 3408225) (lf 18143888220177))) (node (node (lf 110511187370119) (lf 3020251149) (lf 68725987057693) (lf 10603749406)) (node (lf 14161240211) (lf 66524816023593) (lf 139104396091597) (lf 15033983072)) (node (lf 120407060603027) (lf 12953551008) (lf 3449251) (lf 120407060603027)) (node (lf 123705863954585) (lf 1728595) (lf 3408249) (lf 123705863954585))) (node (node (lf 11476885643) (lf 35737416572945) (lf 9298167940976811278492) (lf 14631067738)) (node (lf 30238650327047) (lf 136901614182553) (lf 1974504) (lf 14630600794)) (node (lf 103914386186389) (lf 1745097) (lf 3326245) (lf 103914386186389)) (node (lf 8265006124671624773776) (lf 14295916693) (lf 86871082516496) (lf 8265006124671624773776))) (node (node (lf 9731956875) (lf 3825639445) (lf 1908965) (lf 13087719478)) (node (lf 6715326495144419672198) (lf 35738222026805) (lf 9298262528114529304756) (lf 16107044965)) (node (lf 720663361889681550) (lf 15638012103) (lf 3440961) (lf 720663361889681550)) (node (lf 1482925) (lf 66526963769369) (lf 100065759117336) (lf 1482925)))) (node (node (node (lf 9597689991) (lf 12416524425) (lf 1558296054712582170) (lf 123155772080156)) (node (lf 87970662170760) (lf 101167352135846) (lf 136905372803273) (lf 12885450816)) (node (lf 7969822190145161560200) (lf 139100905906333) (lf 138554707230906) (lf 138555109113976)) (node (lf 53328528777233) (lf 15906480269) (lf 3539297) (lf 53328528777233))) (node (node (lf 900812294115631238) (lf 15906218155) (lf 139103322218715) (lf 15369224222)) (node (lf 46731190542357) (lf 136901614297269) (lf 1135037413527748780) (lf 868419)) (node (lf 120407194820755) (lf 680003) (lf 3391773) (lf 120407194820755)) (node (lf 88521223381137) (lf 16309199059) (lf 3539321) (lf 88521223381137))) (node (node (lf 86321394720907) (lf 63225878454323) (lf 123709823844512) (lf 868387)) (node (lf 87421443301511) (lf 1531963) (lf 1666395641519816786) (lf 138553095848026)) (node (lf 121506572181645) (lf 1630279) (lf 3162419) (lf 121506572181645)) (node (lf 417827) (lf 16443482325) (lf 9664225296) (lf 417827))) (node (node (lf 10671497359) (lf 12685090997) (lf 7047274595) (lf 126456051843126)) (node (lf 84122774184073) (lf 33539064504349) (lf 1693419988130267192) (lf 16643981413)) (node (lf 87421510402190) (lf 15638012041) (lf 3178821) (lf 87421510402190)) (node (lf 1368103) (lf 15101272265) (lf 13087473688) (lf 1368103))))) (node (node (node (node (lf 1204359) (lf 127005875314855) (lf 16711884953) (lf 131951596797976)) (node (lf 1171595) (lf 1499191) (lf 127558852591782) (lf 138550679928886)) (node (lf 119307280507017) (lf 106115557187757) (lf 136904835801273) (lf 136354877866086)) (node (lf 53328528793629) (lf 13758980235) (lf 3244369) (lf 53328528793629))) (node (node (lf 11208417415) (lf 58827831861259) (lf 53332555817045) (lf 133051376877596)) (node (lf 10403094675) (lf 35737953558581) (lf 7315742795) (lf 12885770304)) (node (lf 32437673615379) (lf 1441187618913452064) (lf 1711436585126035516) (lf 32437673615379)) (node (lf 53330676293649) (lf 1654926) (lf 3162479) (lf 53330676293649))) (node (node (lf 2885902347) (lf 11476983951) (lf 123709890928797) (lf 136350046027806)) (node (lf 99516339658901) (lf 136901614297241) (lf 1974385) (lf 16241942642)) (node (lf 120409073868939) (lf 1859779) (lf 3440927) (lf 120409073868939)) (node (lf 123708011454621) (lf 16309182611) (lf 3416479) (lf 123708011454621))) (node (node (lf 112711552966797) (lf 133602945179827) (lf 1035953273856082082) (lf 16241680498)) (node (lf 100615985488019) (lf 1414162721943142426) (lf 2007157) (lf 133055940280416)) (node (lf 8117414155484147122316) (lf 1892551) (lf 3359035) (lf 8117414155484147122316)) (node (lf 1859747) (lf 14497235094) (lf 9664544784) (lf 1859747)))) (node (node (node (lf 1335435) (lf 127005875298439) (lf 136904298930377) (lf 10940022812)) (node (lf 1302671) (lf 1396146674501828630) (lf 66527500754985) (lf 123157785346106)) (node (lf 119309428072601) (lf 103916399599773) (lf 136904768684216) (lf 16643981418)) (node (lf 35736342749201) (lf 630859) (lf 3490139) (lf 35736342749201))) (node (node (lf 40133852274697) (lf 12550758539) (lf 68725718605853) (lf 100066161770526)) (node (lf 12013723795) (lf 66524279136297) (lf 7181262891) (lf 14630469699)) (node (lf 87421711769739) (lf 106115490054304) (lf 3187075) (lf 87421711769739)) (node (lf 123705863954589) (lf 6510157841) (lf 3342709) (lf 123705863954589))) (node (node (lf 10403045515) (lf 1360014) (lf 139103053717661) (lf 548899)) (node (lf 1237015) (lf 106115288604825) (lf 16175169768) (lf 16913031292)) (node (lf 85837127663781805736280076) (lf 1679555) (lf 3195173) (lf 85837127663781805736280076)) (node (lf 123708011454609) (lf 7852433429) (lf 3383707) (lf 123708011454609))) (node (node (lf 17043571204103) (lf 8929043885775664726162) (lf 893029) (lf 102266795671606)) (node (lf 10671546503) (lf 12550758555) (lf 136905641320661) (lf 15436914790)) (node (lf 1288047087694594062) (lf 729161) (lf 3350935) (lf 1288047087694594062)) (node (lf 1482915) (lf 53332287332377) (lf 85772107743256) (lf 1482915)))) (node (node (node (lf 873787397950750854) (lf 7046832169) (lf 9150593986187708924056) (lf 10469531676)) (node (lf 720655664502898824) (lf 101717107957911) (lf 132506789404841) (lf 133053390143546)) (node (lf 7969822190145161576596) (lf 139101174472877) (lf 1990875) (lf 138554572243056)) (node (lf 35736342732825) (lf 13758980237) (lf 3440993) (lf 35736342732825))) (node (node (lf 92919001391241) (lf 3288702989) (lf 68725718491165) (lf 13087522846)) (node (lf 14161436819) (lf 66524816023577) (lf 139104396091565) (lf 1876163)) (node (lf 102814874558603) (lf 12953518240) (lf 3514795) (lf 102814874558603)) (node (lf 106113677910161) (lf 63228026200147) (lf 3424633) (lf 106113677910161))) (node (node (lf 13624369291) (lf 62126769446929) (lf 1843297) (lf 15033720928)) (node (lf 87421443301523) (lf 7084382990303170461848) (lf 1990771) (lf 131956025983066)) (node (lf 103914386186381) (lf 1876169) (lf 3162407) (lf 103914386186381)) (node (lf 8265006124671624741008) (lf 14832836821) (lf 10939924496) (lf 8265006124671624741008))) (node (node (lf 87420906365063) (lf 12416622771) (lf 1941733) (lf 119858981978166)) (node (lf 1253401) (lf 35738222026797) (lf 9298276040562678857908) (lf 16108003440)) (node (lf 87971601793174) (lf 13490512009) (lf 3506497) (lf 87971601793174)) (node (lf 1876141) (lf 15101272277) (lf 102264782405656) (lf 1876141)))) (node (node (node (lf 10134560903) (lf 15637881001) (lf 1558295504352788506) (lf 15369207836)) (node (lf 87970662154376) (lf 101167352135830) (lf 136905372803241) (lf 13087801408)) (node (lf 1269787) (lf 9298010295745849426076) (lf 2072701) (lf 1269787)) (node (lf 53330676293661) (lf 1062970472097464460) (lf 3162467) (lf 53330676293661))) (node (node (lf 900812294652502150) (lf 12684992653) (lf 123709890977949) (lf 126454441230366)) (node (lf 86321931657363) (lf 106115288719529) (lf 925803) (lf 1597546)) (node (lf 102815008776331) (lf 811075) (lf 3490077) (lf 102815008776331)) (node (lf 106113677893785) (lf 14295916691) (lf 3187075) (lf 106113677893785))) (node (node (lf 112710479093899) (lf 63225878470707) (lf 15101296800) (lf 1335402)) (node (lf 100615985504407) (lf 33539064487979) (lf 1666395641519816754) (lf 15369764960)) (node (lf 6936696433977169445004) (lf 1646791) (lf 3359031) (lf 6936696433977169445004)) (node (lf 811043) (lf 14564352151) (lf 13087408144) (lf 811043))) (node (node (lf 10671497359) (lf 12416622741) (lf 13208337187768711561254) (lf 12214681654)) (node (lf 101715094462613) (lf 33539064438813) (lf 1693419988130136120) (lf 16644874360)) (node (lf 1318945) (lf 1044953874296258696) (lf 3227973) (lf 1318945)) (node (lf 10847144904496058220550) (lf 16711950553) (lf 123155503644696) (lf 10847144904496058220550))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x150a2d0c5cf0b41 0x1c7e2b885438b9e 0x1441d3472182da 0x1c961fa86028e47) (w 0x1c5437283f50c0d 0x1ca6095816c8e4f 0x15e2395c081074d 0x1c9437045798a72)) (q (w 0x14dc2bb47258e0e 0x16da396c5490656 0x1cc62ba872f8b72 0xd6a399c0210751) (w 0x16e42cb4735880a 0x4ac34845b78b6e 0x150c2c947378da6 0x1cee2e785b28e73))) (q (q (w 0x159a39ec06b074d 0x16442a945678b9e 0x157a2a9c1e90b02 0xd9c1d145818e76) (w 0x1cee10d84a28b23 0xea239fc3b10bcd 0xe1c1ad474180a6 0x1d1602783a68e87)) (q (w 0x18922a5c5390a95 0x1fc1d4474785f2 0x1d2e047824e8e93 0x1c0e25f84c30e05) (w 0x64c3a6c12b02dd 0x64c0c785e08e9f 0x15342df855c8ea3 0x5f2130c1e904c2)))) (q (q (q (w 0xab414640f181e2 0xdd424084a08abb 0x1d5614084f68ea7 0x1d5e0c680d102e1) (w 0xb843acc5670ae1 0x64c17d83270eb7 0x1d7e2a381708ebb 0x124c3b0c20b0909)) (q (w 0x1ab435486710d4a 0x1d9620884608ec7 0x1d9e2e285c70b29 0x5e23b4c0e102f5) (w 0x166c2cc476b811e 0x158a2bbc5770b33 0x171c2b945358a6a 0x173c2c5476d8b8a))) (q (q (w 0x15a62e385688b17 0x195400b476f8a8a 0x1b3c00b46558d62 0x193400b466d8cda) (w 0x1ad400b464d8d3e 0x11141ad46578cae 0xc5c19a44458892 0x1b3e1fd87348d63)) (q (w 0x157a39ac43d08bd 0x1604148455f8b9e 0x1dce39884fe8ee3 0x15923bac55f0ae1) (w 0x1dde2a482910a6e 0x5a3bcc5350a8d 0x932325c6750c96 0x82c151477b845a))))) (q (q (q (q (w 0x1dfe2e385c48efb 0x143229bc5370a91 0xab43744549880e 0x5e23c0c6790d42) (w 0x23c1264783810a 0x1e1e2be834a8f0b 0x14ce0f485330aa9 0x9d61a582750aa5)) (q (w 0x154e117808704a1 0xcc22aac0d702ed 0x15dc1944789860e 0x1e361e283e68f17) (w 0xa8a3c7c0850c99 0x5f23c8c1e103ca 0xd141f547938106 0x23c0be47958682))) (q (q (w 0x1e6609e81768f2f 0xea23cdc5c70b19 0x13b4284479d86ce 0x1e7e25a84d289db) (w 0x1e861028497090d 0x158e2b185b90ebd 0x23c1d3839308bd 0x1e8e0e683368ebf)) (q (w 0x1e9632184bf0c81 0x18aa3d3c20b04a1 0x12223d4c2fb05f2 0x5c23d5c341068e) (w 0x1e4400b47ad8e5a 0x9ec06647918f2a 0x187409186d0819b 0x1ec6117824c8f5f)))) (q (q (q (w 0xefc1f347b3810e 0x1c2a3dbc3fb0f6b 0x18823dcc4c30982 0x1eee348863f0242) (w 0x1ef623a84790a15 0x1b423dfc37909a9 0x1f0630e86eb085e 0x13523e1c36b0751)) (q (w 0x1f1e28087c58916 0x1f260f881f505b1 0x13422d4c5cf0b51 0x87c26a45cf8962) (w 0x1f361b483a88f97 0x1f3e1a083430745 0x1db6292876d064d 0xc7a3e8c21f06fd))) (q (q (w 0x16cc28047d384fa 0x1f5e23b84bc8fab 0x16d23ecc0290751 0x13f429085b58efe) (w 0xc9c3ac82e28fb7 0x1f7e2df852c8fbb 0x1f860f480030a9a 0x191a3f1c48b09f9)) (q (w 0x171c2d547e589d2 0x1f963f286488b57 0xa3f3c49f09a9 0x195a296c52f0a5a) (w 0x1604280452f827a 0x182a3f4c2910b03 0xcc23f5c2ab055a 0x1fb60f881f3063e)))))) (q (q (q (q (q (w 0x149a29cc5390ad9 0x13a4292456d8962 0x1fc604783a68fdf 0x17fa3f9c08b02f5) (w 0xa1c3c082b10366 0x16dc28047f58dd2 0x7f411182508fef 0x1fee1d886428ff3)) (q (w 0xe8a3fec2ad0c65 0x1dd414747ff86be 0x8e41264775864e 0x200e12f82e29003) (w 0x1622402c2bf0661 0x201e2be85898b7e 0x190a404c37b013d 0x96414f480b89aa))) (q (q (w 0x203e15886ac901b 0x2046045802702f9 0xf9c1af83f706b5 0xd7c1f4481387d6) (w 0xd9c1d5481587fa 0x206621d835a902f 0xd6a3b8c77109f9 0x22c3c7481b87ae)) (q (w 0xfdc1fe835a8f1f 0x207e207835a903b 0x13d2410c1f105b5 0x208e284850f0502) (w 0xeaa40cc4391031 0x17cc00b4825811e 0x9f419a45f38bfa 0x1f7c2be4827866e)))) (q (q (q (w 0xb42bec34b0006 0x3ec05e80bb005e 0x5a016c19501f2 0x1c40bc402f83d6) (w 0x2f623984668177 0x115207cc78b08b1 0xf9a07dc45306b2 0x11620f5c3eb06e6)) (q (w 0xa7a229c16d0e72 0x171c2a2445584ca 0xb8c3b7816e88cf 0xb923c5c2fb031e) (w 0xffc1f347df8ede 0x158e2b1828e9053 0xc9a415c303064d 0xe6425e47738ee6))) (q (q (w 0x20b624984d4897b 0x1632417c1bf0665 0x1074394846788ce 0x102c1ad458d8256) (w 0xadc3e3440b8822 0x1026204881e8f8f 0x17ba40fc12102d9 0xfa418c5d10306)) (q (w 0xfe04f809b003a 0x1072419c36707d5 0x15c3a248358856 0x20de10e803c8e8b) (w 0x5ca41cc1b102f5 0xa3a41dc0710362 0xcca41ec16d0ef2 0x160c1a5483f8632))))) (q (q (q (q (w 0x21060e584608b07 0x210e1d380250745 0x149a422c2c70a19 0xcca2e2c5c70b8a) (w 0x5fc22f4847839a 0x212e1f6845a9093 0x116a426c3ed08b1 0x2c414f484f87fe)) (q (w 0x121410c850e90a3 0x81c24248538936 0x15fe2bf834a90ab 0x12221b5c36b0911) (w 0x142239dc4830e76 0x4ac20e48578926 0xfac072841690b3 0x201c1a5485b87ca))) (q (q (w 0x163e2cd858e8697 0xcc2403c731064d 0xd9c1f2485d85e6 0x218624984ce90bf) (w 0x332431c2c30a19 0x79c05e40a98152 0x3360f28270817b 0x11a2138c47909e9)) (q (w 0x794137446983ce 0xf261a283c884df 0x842118c1e30461 0x11d43a9421183c2) (w 0x1d4e23c875489eb 0xe2a23cc47909ed 0x11d4251438b8686 0x12ee23b84ba8947)))) (q (q (q (w 0x8a2250c4750941 0x11b4248422983b6 0xe0e19d83828923 0x12ca275c47109d5) (w 0xcf41dc44b388de 0xeee19e83ba8773 0x11920ecc1d903fd 0x36c3db41df83be)) (q (w 0x9860ee826083ff 0xa232c7951025 0x15340f440038a62 0x14c62a781e889ef) (w 0x13120f4c55103d1 0x171c29e44c58b4e 0x14ee2dc853a8a7b 0x150229fc59b0a7d))) (q (q (w 0x16fc2cf45418af6 0x153e2df85568a9b 0x14c2262c5bf0989 0x16c40f445318b82) (w 0x15462d8857e83d3 0xa2abc56f0ab5 0x78400b40038ade 0x7be0f7801683c3)) (q (w 0x5a0f3c1e7002d 0x79400b41e383c6 0x7b60f6801683cb 0x5a2adc651002d) (w 0x196c00b456f8c5a 0x15fe33380168af7 0x5a2cdc663002d 0x19ac00b459f8c1e))))))) (q (q (q (q (q (q (w 0x16c632f80168b4f 0x7ea00bc5d7002d 0x3c0fd40098012 0x4e00981fa801f) (w 0x77a0fdc65303f5 0x2f20efc46b067e 0x11cc23440bd868e 0x11ae10d84f488d3)) (q (w 0x156a0f3c34703cd 0x1adc0fd44f58672 0x156e31b856e83f7 0x15fa2b7c6bb0af5) (w 0x1b0c2cd457b8d8e 0x166e30c859e8aff 0x16c22cfc6cb0b4d 0x177c00b45a78d7e))) (q (q (w 0x7c425084d4802f 0x16e626985b18fae 0x16fe007800903c9 0x134a2e0c44b08bd) (w 0x14c1c545c78732 0x183e1d483a30baf 0x32a30cc3150669 0x5840b280a50506)) (q (w 0x71422f40cb82ee 0x1cc4280462d8896 0x1c0a446518656 0x196e152885c8ca7) (w 0x20f232fc4670835 0x8c0f0466384be 0x14c42d184908ccf 0x14c603b817a8923)))) (q (q (q (w 0x168e2a3872f0f8d 0x1432335c3070669 0xeea35bc2a509ce 0x3841f3434b8696) (w 0x113c228835a8777 0xf9405883c8889f 0xc6419a445187d2 0x1d560e183348e63)) (q (w 0x14943dbc76708b1 0xc9c2bb84588f8f 0x12241ba84849027 0xdb61b683e890bb) (w 0x117a432c0b3053d 0xd8c2284867838e 0x125426a486986aa 0x110c220835a90d7))) (q (q (w 0x7a42ac82288883 0xa8413b80cc83d3 0x12741ad44438546 0x100c1fc835a8ab3) (w 0x1054206835a90db 0x10561698336881b 0x124c42b83dd1045 0xd5424e882290df)) (q (w 0x21c617d83269047 0xa8a439c2fb0651 0xaf4286487584d6 0x21e6142827090ef) (w 0x5b243bc4f110ed 0x6ac0bc487b81a2 0xd9c241487d80fe 0x220603f817890ff))))) (q (q (q (q (w 0xfa2441c3850b21 0x1142442c3690e66 0x137a443c35506be 0x16dc22c480d901a) (w 0x22261c9881a8b6f 0x222e1e380eb07cd 0xd6c24ec49d09a9 0x223e1e383e6911b)) (q (w 0xd9c2c885d70751 0x173e2e785268baf 0x22461a9835f0c1d 0x16c626983950b61) (w 0x1342449c1ad0669 0xdd426a4895892e 0x2266249887e912f 0xfac44dc3a10845))) (q (q (w 0xbec12f8774913b 0x83e107836a8eeb 0x217a44fc3d10791 0x22861b383e90162) (w 0x228e05a80ad1065 0x229624183790e75 0xb5624d82d50a1d 0x1dca453c3730c1d)) (q (w 0xd4c453477389d2 0x22a60738176914f 0x133a2b1c0d10ac5 0x143a455c35b0732) (w 0xf7443c48ad85a2 0x9c243cc50d0666 0x22c628588af87b2 0x1f1a459c4350f8d)))) (q (q (q (w 0x5ea3e3c435033a 0x49420d48b580fe 0x9c05881e0916f 0xe441e682749173) (w 0x53c0a68215046e 0x9d6096864a846f 0x1a121e6c40107d1 0x1540f148bb856e)) (q (w 0x9d60978274917b 0x204a45fc087074d 0x932409c3f5056e 0x111c1ad48c18102) (w 0x230e22d84478896 0x19ec009800f0c95 0x137627484dc918b 0x19fc25f84d50d01))) (q (q (w 0x1a0425f867e918f 0x1a04435867c9193 0x232e33f84bf0986 0x59c30883010f8d) (w 0x19bc27482430482 0x146c21086870fae 0x183c1eb83db0a26 0x19ec269839506b6)) (q (w 0x17641d188cb07da 0x124c34283a90102 0x19f425f8681118e 0x19d4341867f0986) (w 0xe5440e46878cf2 0x19ec33a868709a6 0x19fc1d184bf0d02 0xd6428b860e8d0f)))))) (q (q (q (q (q (w 0x231e1ca84d28f8f 0xe8c34387c706b6 0x1a04465867b0cea 0x932343c67f097e) (w 0x2446247c780b2 0x232e03c824e918b 0xeaa466c4e909f5 0x1f1c45f48cf810e)) (q (w 0x117c33c47c7810e 0x234e254852291a3 0x92e26a84810495 0x19fc26183670cf9) (w 0x81424246878d0e 0x235e04783a891ab 0xcda462c67b1189 0xb2419948d9859e))) (q (q (w 0x118246ec31111b7 0x18b420548df8d0e 0x238e099816291c3 0x93a472c3110665) (w 0xc4446248e78102 0x30c47148e9862a 0x594053816891c7 0x23ae10d8210814f)) (q (w 0x922476c1b7066d 0x8fc03448ef840a 0x2312478c16102c6 0x5ba479c2c9059e) (w 0x67430648f58246 0x17543fd863a91ef 0xf9445c83e88ff7 0x122c0fe87e891f3)))) (q (q (q (w 0x7923f4c4830912 0x7c411848fb815e 0x154127824d0422 0x3a43cc48fd849a) (w 0x23fe10582a08f33 0x24060f181e104a1 0x240e1a083431049 0x2092482c08f0f99)) (q (w 0x86402c821106ce 0x241e047824f049a 0x14ba247c48f0fc1 0x3a40bb452f8282) (w 0x242607485f28fc3 0x5e2485c3670911 0x1ef437f490d8282 0x244612f828c921f))) (q (q (w 0x11cc23a887f0ddd 0x245626786f69227 0x245e1bc837507d1 0x13f235bc6b70a49) (w 0x23ea48cc72f09d2 0x246e150829d01da 0x247626a83750751 0x102a48fc4930909)) (q (w 0x22c3e145c18b82 0x248e09781789243 0x176a492c3030c39 0x249e35086330322) (w 0x1a5432181210c49 0x24ae21a84589253 0x15ea3d6c0d10f59 0x24b637d800f0012))))) (q (q (q (q (w 0x1552497c0dd0fe5 0x7841244931827a 0x24ce007800903c6 0x13c333493583f6) (w 0x9ba333c24d0492 0x24d249bc2f10a32 0x3c2ad49358026 0x18f4009863d0012)) (q (w 0x24ee11e84d29273 0x193249ec5b709fd 0x92249fc13b027e 0x6c429849418432) (w 0xd601a81149287 0x18aa4a2c4b709a5 0x1282315c42b085a 0x4b43f04917922e))) (q (q (w 0x1f404180168fc3 0x2240be49478112 0x252e1d8870a9293 0xa8a4a6c4e91279) (w 0x141c43f494f8412 0xefc1ad45079142 0x186c21a86dc92a3 0x2bc49b462b8c56)) (q (w 0x1dfc2b646dd85e2 0x20401b809c8adb 0x1a61cd806892a7 0xcda1cdc62b0f81) (w 0x80c46547c185a2 0x8ac11781e31272 0x1cc0f042038c6e 0x80c126824900f2)))) (q (q (q (w 0x843ec42038c6e 0xa74465c8fb0fb3 0x82c31f49558542 0x5fc23049578986) (w 0x93c028823092b3 0x8640f8894112b7 0x257e01c811492bb 0xcc24b0c1cf08c1)) (q (w 0x130c320430b8616 0x135424989638c7e 0x14ac13e850a92cb 0x73422f452b89e6) (w 0x25a612084d292cf 0xcc24b5c2bf066d 0x90449a496d862e 0x144124496f89a6))) (q (q (w 0xa7405780cc92e3 0xc4449c40cd8542 0x25c41274973862a 0x25d6205846092e3) (w 0x25de16882cb1271 0x25e606682e90539 0xe9a4bdc21b049d 0x21ea4bec3530716)) (q (w 0x252c2f3487b8302 0x25fe2ab85849297 0x18ea4c0c3770079 0x1d463a885d5034e) (w 0x25d24c1c43f08bd 0x37432549858896 0x6e422f498781ae 0x11a61a384689313)))))))) (q (q (q (q (q (q (q (w 0x12f245cc3451171 0xb0447944bd88ee 0x1d463a889268583 0x236246ec1bf11b9) (w 0xd0c44448f38392 0x249e06f89869113 0x16fa471c30d11c5 0x3744a145bf8026)) (q (w 0x253e079894e9287 0xd2a1abc3571045 0x14483434b867a 0x16fe0fd85be9047) (w 0x204a483c403110d 0x9c0bd4813834a 0x194e0028652930f 0x262e015848111d5))) (q (q (w 0x263615c83130661 0x8f4118498f926a 0xcc24c8c24912e2 0xd4c3eb49938572) (w 0x265e0fe824e932b 0x266623a847709a1 0x12824cdc99109a5 0x66430a4995932a)) (q (w 0x267e02a8666933b 0x128e242885d0945 0x8ee126823b0135 0x20fa42ec0df02ed) (w 0x8240f0483f835a 0x3b4480491b9236 0x4c48040ed81ce 0x1e5c07388649343)))) (q (q (q (w 0x240c047891b01da 0xd541ac85b890cb 0x16de2db85008b73 0xea248dc0ad01e9) (w 0x24d24d1c24f08d6 0xa7a4d2c307060a 0x112c40e49a781ca 0x3c00981e69353)) (q (w 0x128a239c4730012 0x98c2df49ab8416 0x16fe00981e084c7 0x1c4a4d6c1fb001e) (w 0x1b624d7c71709d2 0x94236cc627085e 0x2b414f49b18412 0x13524d9c26b05e2))) (q (q (w 0x3ac14f4995932a 0x26de105829c936b 0x1d9e22c87670fdd 0x258a4dcc49709a9) (w 0x24e43d284d5092e 0x143a24bc307060a 0xa3a457c50b115e 0x3bc484428f84be)) (q (w 0x268e04789a29377 0x180400780130be5 0x169a4dec6010012 0x1bcc009800f0012) (w 0x4c00481e2937f 0x186e090861a9383 0x1a424e1c16f0e9a 0x24ca4e2c6930986))))) (q (q (q (q (w 0x7ec27c890f0026 0x243e1988313062e 0x243a499c4c3137d 0x4ac30d490f8fce) (w 0x11dc25b89348c37 0x243e48782d10596 0x25c24e3c9991269 0x88c12449c98422)) (q (w 0x243c26949cb83fa 0x4c0048656921f 0x67400b49cd801e 0x6642e849cf8b36) (w 0x8c412649d1833a 0x18324e9c0050046 0x184a4eac1250256 0x6342f049d78246))) (q (q (w 0x3c00b49d98312 0x1b7e36f89cc93b7 0x3c00980090add 0x4c49649cd8dde) (w 0x4400a814a925b 0x277e090887a93bb 0x1d4a4f0c1b70669 0x62c19349e387b2)) (q (w 0x38c0f149e58556 0x12fc37249e781b6 0x9324f5c6e313d3 0x6d43b249ed80fa) (w 0x20860fa88208ecb 0x10ce21984310b05 0x57a1b5c20d06d5 0x4b42aa49ef80ba)))) (q (q (q (w 0x1ee03d87c28aab 0x9323d8c0730f61 0x23412749f1810e 0x234104824e93e7) (w 0x27de09780ba93eb 0x14b24fcc3891171 0x124c28549fb8252 0x238647084608a17)) (q (w 0xb8c067811f0f2d 0x97c2af8567051e 0x149c255841c93fb 0xc9c4fe85708957) (w 0x15b42a249fd85f6 0x864473456d89a6 0x13c4165850c93ff 0x280e06a852c9403))) (q (q (w 0x28c00c836f0af9 0x14941c88041079e 0x5340b7816d08b2 0x14dc2cc85c3029e) (w 0xb8c2b585670a7e 0x1061808121086a 0x28e13c82770661 0x23aa0a6c40b08b9)) (q (w 0x70422f42778046 0x10b445b4279889a 0xf3e1e584ea8723 0x200a275c2230f09) (w 0x244229fc5710ace 0x15f60fe848b0b02 0x9222c0c1b311b1 0xe641ad48b792b6)))))) (q (q (q (q (q (w 0xd6a3dfc4d30f7e 0x49c4fd495b90d6 0x280e0698a0293f7 0x1492502c2cb0665) (w 0x102423045258856 0x282622f8a078896 0x77c26f83cf09c1 0x13dc299854d0b5e)) (q (w 0xf3e1eb87be83bf 0xb92299c20b049d 0x12e42ac44ab8956 0x232a2a6c4d309aa) (w 0x82c47f829d12e2 0x16be4b889548ab3 0x3323dfc21f10a9 0x72c22f48558402))) (q (q (w 0x41e08380989197 0x1c024aac06102d1 0xc9a505c7030f72 0x130c2d34a0d855a) (w 0x16ba508c56f141f 0x9422d7c00b0412 0x12fc3124a13811a 0x130c3874a158c46)) (q (w 0x265a50cc707142f 0x2343e1499780d6 0x286e25f87108f87 0x1b5a50ec24110c1) (w 0x1ce447a4a1f897e 0xdf61be803c8e73 0x121a229c12308a5 0x8ac126449b8936)))) (q (q (q (w 0x1fac45d85f49443 0x1fac40785f89177 0x16de21585b68fd7 0x203e0fd800f1381) (w 0x24b2229c42d08a5 0xab42ec492d8df6 0x78414e49c18bda 0x189409186d69447)) (q (w 0x289e10380cc944b 0x143a426c42b1099 0xd042414a298926 0x1840b24a2b868e) (w 0x17403a8098945b 0x28c6084809e945f 0x276e004801313b5 0x33218ec31d1459))) (q (q (w 0xc6c0b140cd8436 0x7945114163818e 0x67c0d385d28637 0x28b606c855a9447) (w 0x28ce16684f10a19 0x15be00880150add 0x28d6187830d1271 0x3c00480130b35)) (q (w 0x20ee097883a946f 0x3c00480130afd 0x1c4421586d49473 0x142e278850a9477) (w 0x1852430c4b510c1 0x9042684a3d830e 0x290609b864c947f 0x1c3a521c12102dd))))) (q (q (q (q (w 0x2916388870b121e 0x291e0c381910ba5 0x236a524c1c90669 0x23dc2ea48db8626) (w 0x60c30e48f7948e 0x29364b983329497 0x293e30381a50d51 0x29460c9818d0bf1)) (q (w 0x294e0c981a50be1 0x29560c681870bdd 0x29542f881990c19 0x1bde37b8a3894ab) (w 0x27442f781a30ba5 0x28e618b89e093a3 0x17c23e0c1c30f81 0x174252bc1910346))) (q (q (w 0x295e52b85d5031a 0xcda52cc3111259 0x120426a4a5b8386 0x297e463859094bb) (w 0x22941f445d78bae 0x70e0e1861894c3 0x298e07580f303cd 0x1352532c4bf0e1d)) (q (w 0x244c5304a67922e 0x27e42c84a6186ce 0x229439d885f10d2 0x128c23d83671226) (w 0x27e623d8a609227 0x120a513c1f3144d 0x81c4bc4a6188ea 0x81e15f833103e6)))) (q (q (q (w 0x16fa4bcc36707d1 0x16fe00781fb0012 0xf9c1f58373082d 0x29a61ca860e882f) (w 0x291c2f188dd13b5 0x36422a49db8322 0x45c1ea80a888ab 0x2a607289a707ce)) (q (w 0x28da523c1c9066d 0xe2418d461f8c3e 0x4bc3c14a378686 0x2436038890c94d7) (w 0xcd2536c1ad14d5 0x4f44544a3f947e 0x29c6097817694df 0x26ea539c07f0135))) (q (q (w 0x6ac4fb49bb81c2 0x23860de88e08357 0x1532020c1870081 0x26641e741f783ee) (w 0x114e0c38452879f 0x203a2a6c3b1002d 0xafc06649f7847a 0x195a066c91703e6)) (q (w 0x6242e949178356 0x20c641885f094eb 0x29de32181810c49 0x29d6418818114e9) (w 0xfe2308809007d 0x1562404c26b03c9 0x1c2253cc20b0f56 0x1c12384c7110986))))))) (q (q (q (q (q (q (w 0x24d253dc70d0986 0x26542694a7d9276 0x1fb42698241132b 0x24d410088b694ff) (w 0x2a0e23584d49503 0xbc4027838b0746 0x134c14a851b0972 0x24d41158249049a)) (q (w 0x266440283311326 0x1784525863a852b 0x11a44d544b991ee 0x25ac41389c6900b) (w 0x1cfe040873e92d7 0xcc24c9c42b08b1 0x86c45b49c794fe 0x29fe26a89951497))) (q (q (w 0x2a1631084c30c45 0x1b4e36984c30da9 0x29fa543c20b1335 0x146419889c7062a) (w 0x29de53b86069513 0x216a545c1810c39 0x21521a8c34106a2 0xc54198485583e6)) (q (w 0x27e410d891290b7 0xb8a489c87f1216 0x2a3618089f98242 0x2a3e30481810c4d) (w 0x2014548c2bf0ab1 0x2016505820b0f56 0x138c151897114c5 0x1eac54889ab100a)))) (q (q (q (w 0x256a271ca0b0416 0xa7221cc4390876 0xcb44d282e90402 0xa562718999052a) (w 0x138c14a866b12d5 0xa6406684d4852b 0x134c4e380cd9322 0x216a21dc4e3052a)) (q (w 0x10ec53f84d3019a 0x299a066c4e3052a 0xafc26989910532 0x138c06685191512) (w 0x156415c8a7c819b 0x82c12487ab1522 0x3362718999019a 0x20c430681950ba9))) (q (q (w 0x186c31c42bf94ea 0x2634540443b93aa 0xa5450589451332 0x251449a4295819a) (w 0x13541038475131a 0x33414a84e30a22 0x81e13589b4819b 0xa561a6834506a1)) (q (w 0x26d21a8c20112e1 0x3ac3c644e384da 0x294452986328ab3 0x20160d185da8f1b) (w 0x1e3e3c781a7128d 0x5ea418c1a50be5 0x251e0bf80df0f1e 0x20e24adc0e50f21))))) (q (q (q (q (w 0x1edc292483980fa 0x2dc22147b78856 0x240c48044438546 0x26360de89ee92d7) (w 0x61c30a81331481 0x28b249fc93f0c66 0x20142fc49c781be 0x5fc42e80bb100b)) (q (w 0x156c4e3817690bb 0x6642fc49c78be6 0x4bc0bd861501be 0x18ca4f7c04f02fe) (w 0xfb41f34a2d947a 0x2b407285f2947b 0x4bc06f85ee9483 0x29d6075887494c7))) (q (q (w 0x57a4adc95b0be5 0x13243284a7d837a 0x3dc16d44c9899a 0x256c18d802f03de) (w 0x64c306402f852a 0x18fa266ca2d033e 0x271a31fc6a50326 0x64c2ad4651834a)) (q (w 0x133449f8133138f 0x271e4e3864c927f 0x20c632689471061 0x123a073c0e70f2d) (w 0x10742808019008a 0x162c397874f0e52 0x165c17b82f50a96 0x1164409859d0b26)))) (q (q (q (w 0x11fa247c2b70256 0xd74173841f09b6 0xe9c1d482230702 0x162c2d08997049a) (w 0x14042de85b30a72 0x1b41d9435d80d6 0x15442c185870006 0x1ca400c835d091a)) (q (w 0x10a415b812b0e9e 0x221a00cc48f084e 0x54367835b1116 0x42c16d435d83fe) (w 0xa8c05c820104fe 0x9b41e384e31116 0x14444f143b381d6 0x130c353442989ca))) (q (q (w 0x164391447f8d4a 0x1ce039824c891b 0x1c2453d842b1299 0x21d41008a66891f) (w 0x115c066802f01d6 0xd6a26dc7b31416 0x130c30245518f3e 0x1eda2c3c7250b07)) (q (w 0x168638484e905f6 0x16f630788c70745 0x13fc23e82a51019 0x165c2d4872f09f6) (w 0x10ac27484590b26 0x11f634886970d36 0x33423e85a108fd 0x154223eca7b01d6)))))) (q (q (q (q (q (w 0x168c00c459786b2 0x19042cb835d0c0a 0x1bcc35e80e71122 0x131c261865d0de2) (w 0x11fc0508457052a 0x257442a4019819a 0xf6c05c8265139a 0x165c1ad83bf07ce)) (q (w 0x29ec00c86ef1122 0x136c23e8945138a 0xbc07582951416 0x6606684570f8e) (w 0x10ac27482fb0ed9 0xa94066870908fe 0x15cc3bf85ce8173 0x1c6c21582fb064e))) (q (q (w 0x282c06680b90d56 0x24cc4e640b9854a 0x2e44a285870576 0x26d4100846b138a) (w 0x28f41f480b70886 0x3ac00c83ed07ea 0x136c22b80cd005e 0xba00cca0b0f8e)) (q (w 0x3343e380190766 0x804124401988ae 0x6600c86d28173 0x1c2214ac0cd08fd) (w 0x621aeca7b0ece 0x2dc42843b38a36 0xefc45f831a877f 0x59a18dc423068a)))) (q (q (q (w 0x90e26982430482 0x28dc05f8455137e 0x4a1dfc4c30c0a 0x28dc05f84550486) (w 0xc6c1df86ef0c06 0xa9415b8a8510aa 0xd743b98425086a 0x11fc4e28a7b05f6)) (q (w 0x33450580190766 0xe2445f42438e12 0xfb42ac802f0637 0x6422b80cd0486) (w 0xece2d487d48487 0x145c00c85130485 0xc0c54240198032 0x18ac1ae870908fe))) (q (q (w 0x90e00c80cd026e 0x81c152848f0da5 0x115c0668243005e 0x81e006899e805f) (w 0xf9a121c7450031 0xfb400c82431482 0x256a121c02f07ea 0xfd412180b50e8a)) (q (w 0xbe28e8019005e 0x5160a281471421 0x2a1427487a91165 0x29ec38489c508fe) (w 0x5143a28a11026a 0x75415280a8828f 0xbec21a80730eda 0x11fc542858709d2))))) (q (q (q (q (w 0x4e453d8709138a 0xfd422b80550282 0x156450883ed019a 0xbc0a2814707da) (w 0x982017c019019a 0xc043b340558466 0x2a628a802e80e7 0x640a48011133d)) (q (w 0x4bc50841398152 0x52a09cc0190272 0x2a400c81390e8a 0xfac54182a28153) (w 0x2a405980ad016a 0xba054c0191416 0x2842017c0a90a26 0x16e43a940a98e8a))) (q (q (w 0x2b405a84e5053e 0x282c28880a90166 0x6605e802f0032 0x1742017c4291369) (w 0x2ec054c1a7034a 0x2ee0bf885d01be 0x5dc05d86510c99 0x2ee0bf816b1152)) (q (w 0x5ec0cf81a514c5 0x37e0bf804f13de 0x4e62668137127d 0x1934098819f0b35) (w 0x5fc53780bb01be 0x5161c284228283 0x51e14a819312c5 0x2ee06680190176)))) (q (q (q (w 0x288c30a819d0bb5 0x4b40bd807d0297 0x5fc06f8831015a 0x90e4cf89c681bf) (w 0xf9c08880810139 0x2cc05680b5136a 0x1d4409c89dd0486 0x33405d80df0f1a)) (q (w 0x2ee00c817f08ae 0x51a06fc0810751 0x33400c80bb0282 0x25aa05dca190033) (w 0x1dec0074139811e 0x544a884648283 0xd041f24147902a 0xff42a84243868a))) (q (q (w 0x2984452429587ee 0x23e40f3890a86bb 0x289a1dfc3671142 0xe1440e43db8f7e) (w 0x1b2c1ad44438686 0xff61ff83fd0dfe 0x1742232c81d08c1 0x3bc298447d8336)) (q (w 0x65c0d085d2891f 0x14c6074888e89b7 0x1db223ec47d0bdd 0x5a2a8c30309d2) (w 0x266444645598342 0x6d60da845c8b0f 0xf761e983dd09c9 0xcdc19a87c90fa5))))))))) (q (q (q (q (q (q (q (q (w 0x165e50f86d488bb 0x19c223ec4db08f9 0x841f444db8fd6 0x6142e94025804a) (w 0x4ac20d459b831e 0x17fc4ec863a8837 0x276c36f45a194ae 0x1b8c0c986a68b73)) (q (w 0x174e0d385e68b9f 0x28122e7c5cf0c81 0x604319462b8622 0x17ba328c6150bf2) (w 0x69430246918316 0xdc04f46a58d4e 0x1c8e15887e88dff 0x1c823a9c18b0d3d))) (q (q (w 0x1b8a3b3c9e501a2 0x6842f045d38ba6 0x269a054c0a90bfe 0x71c504477b858e) (w 0x1a460c286908f53 0x18ea352c6a50dc5 0x1334350861d030a 0x1dde3bb816c899b)) (q (w 0x1ede05f80db0229 0x1efe05488050d41 0x1aa23eac17f0669 0x12fc34a47478e8e) (w 0x65c30647eb8d26 0x194632886910be2 0x21ea348c40108c1 0x81424d48058246)))) (q (q (q (w 0x20364d484608937 0x57a409c22f03c5 0x6e423040ff81fe 0x18340cd85d48373) (w 0x18940cf86e4902b 0x19e40c9862e9063 0x21761ef829e90a3 0x78a2cdc59b1029)) (q (w 0x2056151894f01d6 0xa8c15282590fb9 0x26c2151c20b11fe 0x1e6c20e47dd8042) (w 0x22c424f88ac90eb 0x243c0f9849f05a2 0x217642e84e4910f 0x842446c81908b5))) (q (q (w 0xffc446488f8046 0x224624e87cf111b 0x229616882cb1269 0x9de12482770499) (w 0x22a60b6872913ad 0xb5a456c8e10c4d 0x1c7c43842818502 0xffc23042d78e9a)) (q (w 0x22ce1e784609163 0x1ed245fc2651369 0xf1441947b581d6 0x5dc096857a91f3) (w 0x15ea41dc83b1286 0x262499c07700e2 0x20ec2f5415982b2 0x18240cf8627034e))))) (q (q (q (q (w 0x5fc0c98645034a 0x3740d5857a9077 0x189c2f5883b01ae 0x67c0d386450c12) (w 0x29aa41dc193034a 0x35c2bd493f82fe 0x55c04b494781ba 0x5e400f833502af)) (q (w 0x1aac0bf89330af6 0x18240d185eb1076 0x21f24a6c93f128e 0x68c2f5894d015a) (w 0x24fe49f89470c12 0x1c40bc804b0135 0x67430485eb128e 0x5fc49f86270332))) (q (q (w 0x25c0828336927f 0x17402785eb0d56 0x24b204bc5eb0c12 0xcbc4a6c2cf0592) (w 0x7c0ab809900c2 0x2b404b857b0042 0x189c2f586090d56 0x25e4a68336803f)) (q (w 0x18418a80ff14b5 0x17ac313801f012e 0x6340c881870c12 0x1aac0bf893f0c8a) (w 0x28c40af401f9076 0x25e030831514b6 0x25c06386ff1259 0x57c01b8a5881ff)))) (q (q (q (w 0x25c4a680ff0226 0x25340ad832e81ff 0xdc472892c82af 0x3fc0ab86ff8226) (w 0x17ac3138097129a 0x5dc3228191030e 0x7c41d86ab02fe 0x3fe4a686fe812f)) (q (w 0x253407f8155065d 0x61c2f586270386 0x20ec355817f0322 0x15ea07fc097003e) (w 0x5ec027812d0116 0x67403f85ea82ab 0x19140bd81550c4e 0x7c0bf809701fe))) (q (q (w 0x4b4499817a812f 0x19142f5862702ee 0x18240c681a30332 0x7e0bf801f012e) (w 0x5fc00f845f0dcd 0x3fe1e7845e812f 0x1b9c316881d12c1 0x55637d86c7003e)) (q (w 0x117c223837311ad 0x1b9c0bf86c70df6 0x17ac0c48645003e 0x5fc230860902aa) (w 0x1c120aac01f0dce 0x191403f84c10f3a 0x189c0ca85eb151e 0x26220abc60902aa)))))) (q (q (q (q (q (w 0x17ac0ab87131166 0x189c54781950c8a 0x5fc363860902aa 0x1fc20aac01f0dce) (w 0x11843b2845f1112 0x7c373817f0df6 0x12fc386415782aa 0x1c160bf83368dff)) (q (w 0x189c0c1809f0bd5 0x44419a823f062a 0x25340ab864502fe 0x5fc23081550e0a) (w 0x117a088c01f0dce 0x1d943224155930a 0x66c3138447031e 0x7c37386c70df6))) (q (q (w 0x55e2f581110d56 0x251c025810708c1 0x5fc03f817902f6 0x12e0ab801f0dce) (w 0x12c32281851159 0x7c37386c70df6 0x25c0ab81110d56 0x6e41b987488097)) (q (w 0x1b9c36386fb088e 0x17ac0c58645003e 0x18240cb86270342 0x262408886ab0096) (w 0x7c373818b0c8a 0x12c30481a10bd6 0x53200fc1110d56 0x6cc0bb404b8396)))) (q (q (q (w 0x41e11f809e812f 0x1222088c1890bf1 0x3a432641578416 0x130c370483b81de) (w 0x22ce4b28646915b 0x2682233c467083d 0x8c2472c00f0012 0x1f3c436492d891a)) (q (w 0x24fe2498a2a9267 0x214a26dc8bb09b5 0x13b624f84ed08d2 0x214e09584670e99) (w 0x4c00780091421 0x12dc3f384f3001f 0x22ee4cc84cf0a12 0x127c4cc84b7001d))) (q (q (w 0x266a007c4d31176 0xaf424f82110a2a 0x22ec00784f30a1a 0xaf413b88ba893f) (w 0x145411884f30a1a 0x127c002800f03ea 0x1ebc3b3400f905a 0x127e35086790bfe)) (q (w 0x8a225bc18b0ecd 0xcc23b3c38312fe 0xc243aa48bb860a 0x1e4018809c928f) (w 0x254646c89a4929b 0x2624adc17f104d 0x1cb40b7407980f2 0x1424140850e8e5b))))) (q (q (q (q (w 0x93444782488503 0x9be05b826e8a13 0x1114208c4111081 0x10b420e48419196) (w 0x8361068a12911f 0x1242435c86b0889 0x7040aa4217842e 0x149c253841c82ab)) (q (w 0x1fde3fb892a8923 0x24d24b0c2c90661 0x19f24b5c30f061a 0x223a4bfc67f0986) (w 0x3fc230488f824a 0x5de13a817681ff 0xeb61d683af0f0d 0xe9c1d483731111))) (q (q (w 0x74086803a875f 0x121c1d48219012a 0xd84230850f06fe 0x282a00ec40f0932) (w 0x2562a9803b8416 0x25413589f30afd 0x1df450540958076 0x94204ac095021b)) (q (w 0xa5c14c86c3102a 0x29d42bf4361812a 0xa644b883610042 0x1c841934299812a) (w 0x21c3d38a0a86c3 0x1f7414c89b30afe 0xec14e437f812a 0xba614c837f05d2)))) (q (q (q (w 0x91c01088fb0539 0x254361822f0532 0x8601d82e9049e 0xee07580f30afd) (w 0x20404ac3af08c1 0xab434440f388be 0x4ac34a42998d32 0x294435042e98dae)) (q (w 0xebe45686e286ff 0x15a43bf88d305c1 0x121e3b78a8c881f 0x22ea287c25f13be) (w 0x1d1407842b98572 0x23c15e886501e3 0x1e9e040879c8e43 0xc9a3eec82d0e31))) (q (q (w 0x84c10a828d05be 0x6f60de895e8427 0x158a16fc2ab0f59 0x206a2b1c2ab0316) (w 0xdee089811706f6 0x5623d6c13302bd 0x72404f415182a2 0x283c3d5856e82b3)) (q (w 0x16bc13581e50536 0x62c1bf41e5852e 0x9ae3c685ff0c76 0x79614d855303c9) (w 0xcda14bc9250d41 0xaf4285429b8366 0x13c442e88768a17 0x2172133c2bd04ce))))))) (q (q (q (q (q (q (w 0x73c19b44f18a06 0x140e49f86c2839f 0x23c3b580ad02f5 0x15be4c584d48aa7) (w 0x240c0db82070ed5 0x1e241008262840f 0x282a131c2a1053e 0x16be06682c314f2)) (q (w 0xeae1a083430755 0x22d2243c487103d 0x229c222478d836e 0x1eae230873508be) (w 0xb8c20d84d90a49 0x15142b4879b0efe 0x106e215874d0256 0x263a26cc2c30199))) (q (q (w 0x37c0e9481b92da 0x1c84431810307c2 0x28c1428311053e 0x33426c83370662) (w 0x1364198899912de 0x7cc0f88a8081bf 0x2a0206fc99901be 0x14720f9c99903e6)) (q (w 0x2654448886309e2 0x24d40518285017a 0x134c12081f31036 0xcc453c80df09aa) (w 0x37e2d7899909b2 0x80410482b91359 0x1e2413181e5053a 0x37c06682c30f7a)))) (q (q (q (w 0x37e0f282a0819b 0xd9c1e380eb07d5 0x37e06f829c83cb 0x27da0f9c86d001d) (w 0x60c2ed420988ee 0x98e2cd86150c66 0x115214fc3f707f9 0x6a42aa42a18576)) (q (w 0x3ce0e580f28573 0x23920e5c18b05bd 0x76c0f441fb83f6 0x7a6236821683b7) (w 0x6210bc07f074d 0xb24004401989f2 0x6ec39a42bb859e 0xb7e3fe862e8587))) (q (q (w 0xcd21fec1250c39 0x25a419844559002 0x295454585fe88db 0x45c0e4803c89b3) (w 0x6fc30c44f18232 0x186c3ef89c28b37 0xb7e16f86468b5f 0x1c5214cc2990cdd)) (q (w 0x186e34086a9055a 0x18621ecc3d908f1 0xab4438447982fe 0x1cd617d84b68e43) (w 0x1f323dec6cf0f6d 0x237425c47cd811a 0x1934490847e8fbf 0x1b6636c871a8ffb))))) (q (q (q (q (w 0x17821ebc3d71155 0x52c30e86a10336 0x11c11981da8297 0x8da023c2e305c2) (w 0x1d043ff423786de 0x25342ad436f86be 0x87c26a87a48bc3 0x1ffe0bf89528e83)) (q (w 0x146c316838b0e55 0x5fc00683350ca2 0x207e19a826a9037 0x18ec135830914a9) (w 0x73c3a0893890bb 0x258a3a0c305060e 0x19444738a35040a 0x207a3a0c85d0e82))) (q (q (w 0x1ec3d8855b1036 0x1d063a0817f12c6 0x174178827b02bd 0x24e213dc137045e) (w 0x236419a8305060e 0x1ffe3ff8740860f 0xc1c31e80f30999 0x1eb2183c17f0e82)) (q (w 0x24e41018061017e 0x12fc3214203946a 0x238c25e87ad89a6 0x9ec2f081f50c82) (w 0x28d40bf87410406 0x80e28a87ff060e 0x74213dc62d08c9 0xc0425541d18ef6)))) (q (q (q (w 0x138c28284e4860f 0x2f4017888b04da 0x222c13683c703ca 0x1834328882a805f) (w 0x20b43d244ab8c66 0x124c1eb886e89c7 0x17c415b84aa8a0b 0x39447f42b78c66)) (q (w 0x132c40540e5854a 0x39427e83250916 0x17242bc872f056e 0xc0c3f287ef0b9a) (w 0x192430680cd0c66 0x14644cd40e58c8e 0x191432087a512ae 0x111422384e301ca))) (q (q (w 0x396212863d0c6e 0x171c4cd898b0c1d 0x18dc40c851909aa 0xade3d280e50c7a) (w 0xb7c15887a30be1 0xc96323862f054a 0x134c24584b10fb5 0x191c3f2832509aa)) (q (w 0xadc32287a50a0a 0x1114324842501ca 0x3964b1863d0c6e 0x111215bc5830c05) (w 0x282c1a08999112e 0x10f4224860e864b 0x9fc08a4325864a 0x197c0b6427f8236)))))) (q (q (q (q (q (w 0xa3c32d8802887b 0x151c29a85450ad2 0x19c40c785d88957 0x190c0c286248997) (w 0xea402983be830b 0x1162029c8850b22 0x164c1948327046e 0x15142a1853d0ae2)) (q (w 0x135c1ab423785f2 0x5fc22f875086af 0x17fc0cf85f889c7 0x65c30e45058bde) (w 0x9f412086de832f 0x36c071864c8af3 0x17863a287928b07 0x27b449780d71179))) (q (q (w 0x206206bc8391102 0x8841be44118822 0x17a40c7864286fb 0x132c31745ef8d52) (w 0x176c0aa81108997 0x552088c6a30d3e 0x63c2e885df0bc6 0x98c3a881110316)) (q (w 0x1dc06e81748223 0x1aa425f86a682ab 0x18b61e881148bc7 0x12822d8c5b1074d) (w 0x1c7c394463d92f6 0xe640b2465b90e2 0x18b20b2c067048a 0x23ac4b8424587aa)))) (q (q (q (w 0x8e411884d5000a 0xe6619887e70a12 0x1334328840112b1 0x121410f84a28c5b) (w 0x15de2bb88708947 0x1a9a04bc0e1012d 0x5a32fc5e704ae 0x3a407789bb0346)) (q (w 0x16fc239891e8d47 0xf1c074883288e7 0x1e74045808503ce 0x1c7e047879c810b) (w 0x22406e865302e5 0x5f40d6865281bb 0x9da3a0c0ef02f6 0x5f23bdc239143a))) (q (q (w 0x258449a417d819e 0xcd23c9c999134a 0x43c4bc47a392a2 0x1e2413b81018202) (w 0x1e8c26a80cd0456 0xe6c2b6410f9332 0x2a122b6c4190a3e 0xbcc24b856d11ea)) (q (w 0x87c4bd833100d6 0x6fc08787931372 0x26643d1817f0366 0x1f0c2ad410f89aa) (w 0x3441fa8722892f 0x19d42fe86cb0d6a 0xbbc33384970682 0x146423481370266))))) (q (q (q (q (w 0x125e1fa85b6826f 0x24f42b6c3ed1141 0x10ac24b860909d2 0xd9c12383a88b6f) (w 0xbc423486679216 0x26540518519026e 0xcc410f87c905b2 0x135406681d30612)) (q (w 0x13544d1851f021e 0xcc411588a48147 0x1f9c24989a50a12 0x13544cc80cd0146) (w 0x19ac10f89348147 0x43e4cc8337104e 0x14642a389190dcd 0x17fc37487af10f6))) (q (q (w 0x4de31d861d0cf2 0x16de24b85b70be5 0x167c068856d08a5 0x182c34286290c8e) (w 0x1ec28c81370b6e 0x266406688a5132a 0x6dc4a3817f0916 0xa9405181c90f62)) (q (w 0x106426a821f021e 0x124c13b407b8a3e 0x33403d822b0f92 0x135408780a30392) (w 0x2694040897a80f7 0x43c051807b0662 0x25c203dc99909aa 0x8e411889950436)))) (q (q (q (w 0x12bc43a40a384ee 0x10643a685af0a8a 0x8c402c88ce826f 0x1ac127824d1316) (w 0xbcc31d86e3026e 0x275420c851f0736 0xfb406784f0826f 0x20144c988a90bee)) (q (w 0x19bc34786130c62 0x12bc32041b7819a 0x88c126806b0e9a 0x275409b82e5106a) (w 0x14e42c58599036e 0x17342e185cb0a96 0x134c4e984b10a4e 0xcdc0bf82f31336))) (q (q (w 0xc441cd8283092a 0x26e44cc846d126a 0x33403d84d50146 0x268c20c851f0662) (w 0x144e440a389aa 0x124c3bd85090462 0xcc426a80a30fce 0x9da051c07b019a)) (q (w 0x124c45281379276 0x28e0518999019a 0x27ea0dbc4eb0c8d 0x1be0b8816d00de) (w 0x4720e2c1c504f5 0x199c53d421b82ba 0x92c46b427b88d2 0x29741d4424b811e)))))))) (q (q (q (q (q (q (q (w 0x149a229c2510507 0x134c4b584b10db2 0x1ac0b885450efe 0x1c4c125864508a6) (w 0x1c6c53d84bf11de 0xbc428a851b05e6 0x1c34067801f0df6 0x15ec05686c711f6)) (q (w 0x7e3ec827b0f66 0x92e546876f1485 0x1c4a229c79d14f5 0x155c2d2446d8dfe) (w 0x16c25482290966 0x53c29382350086 0xac4068802c8453 0x89c38c860907da))) (q (q (w 0x29ec41681cd08b6 0x10dc21a86e70e1a 0x1bfc3898229084a 0x1b1433280810bd6) (w 0x14ec3bf853d0df2 0x15142b482e50a8e 0x1a0c52183010242 0x1c6c313806b019a)) (q (w 0x1c62016c64502fe 0x135453d82ad0926 0x95c050871304c2 0x20404385eb0af6) (w 0xc9c1198273042a 0x8c01686ab0652 0x15c417282230492 0x92c2a285430ad2)))) (q (q (q (w 0x484229806b1486 0xc040bf86f90c8a 0x8e38d86970c4e 0x8c047828314f5) (w 0x8c047824f0e26 0x93c2b783a88047 0x10c02d8766805b 0x53c172841d046a)) (q (w 0x10e29e85690f36 0x292a011c6ff0045 0x6fc46c405b83e2 0xefc1ca86ce829f) (w 0x8ce4c588eb0746 0x1f7211ac08f08a5 0x16440b42618562 0x9841484273810e))) (q (q (w 0x3443ab85470a6a 0x134a11ac2350c8a 0x1f0c36386fb0466 0x1a0c11a86090416) (w 0x27c4126806b03fa 0x1c4c53d82490416 0x29ec43f870d097e 0xeb2119c27b08d2)) (q (w 0x3e617d80f90862 0x8cc373886b08b5 0xa5423686fb0d8e 0x1b9c36386fb08da) (w 0x297c40e42358466 0x8cc37386c70df6 0x98611986e708b6 0xf9c00f802308c1))))) (q (q (q (q (w 0x21a41ad844707a6 0x98421c85c7079e 0x8cc37386c70df6 0x1e1200fc46d046a) (w 0x7344ba40238472 0x7e00f8a7a839b 0x11a410584d30945 0x12fc3b1423394f2)) (q (w 0xa1c119823589f2 0x33423486a708f6 0x8d2119c20b1322 0x11a4353847b050e) (w 0xbb41194235819a 0x1a7c11788148467 0x364410422f819a 0x25c4066823103da))) (q (q (w 0x26dc014822f0d3e 0x11a40ab82330efa 0x92411a80cd0416 0xbc326422f8416) (w 0x8bc066808d010e 0x181a119c20b049e 0x16441c284bf0bae 0x17f440e8605056e)) (q (w 0x2f41ee42358c02 0xadc1b3805284c3 0x26da13dc5fd046a 0x12fc302432784b2) (w 0x1adc43843d38c0e 0xa43a443dd85f6 0x1f40bd80ad0be6 0x1414218ca6b1102)))) (q (q (q (w 0x2a42ff8a530642 0x267c0bc40a982fe 0x123c2fe85f300e2 0x10dc07488b4886f) (w 0x10de2ff817f14aa 0x1f040e1862b1379 0x114e28c801e8873 0xfa236c0d104f5)) (q (w 0x17da01fc4610826 0x12ac0b644a381a2 0x12841ba85bc8953 0x12ae288801e86eb) (w 0xb8a01fc23f007d 0x1fb212ec2fd04ba 0x43c26a42fd8f96 0x12ce25f89be821f))) (q (q (w 0x146c25f85d70e29 0x13ae50b87070e1e 0x30c0af806911c5 0x1a60fa8133061a) (w 0x1a413187a3057d 0x1242034c1f902fe 0x1362099c79b0efe 0x5ac0bf837f0c32)) (q (w 0x7e605485f883eb 0x2932131c1a30be5 0x1f0421c818d12ee 0x5fc52a85a108f2) (w 0x276c49c437f88ae 0x17540c585d08873 0x6840c785f088f3 0xbec171447988f2)))))) (q (q (q (q (q (w 0xa9c02342e38256 0x7a023c21504be 0x145c00f42158786 0x1246272801e8787) (w 0x11a2138c4d704e1 0x135c1e4446989ae 0xef61de801e8793 0x7a1e0c3c1003d)) (q (w 0x135c28e43c7878e 0x13be277801e89cb 0x1142136c26d003d 0x135c483445189ae) (w 0x141626b887889e3 0x244a288c4d7135d 0x135c42a451789ae 0x10a6214801e8a33))) (q (q (w 0x7a1edc4d707b5 0x135c443451d8a62 0x14c6500801e8a4f 0x22ba285c50b003d) (w 0x135c44f453b89ae 0x99e133801e8a7b 0x7a0f2c1e5003d 0x21400f402f805e)) (q (w 0x9be26b826e810b 0x7a117c4d7045d 0x28cc00f426184c2 0x135e4e085da803f) (w 0x1a52208c4111195 0x2243a045578e8e 0x241409f81388adb 0x241409c413b8276)))) (q (q (q (w 0x15461568550827f 0x1e5a2b7c7c509f9 0x4ec09f857b81d2 0x10bc183413b8f8e) (w 0x30c0b3413f824a 0x142c05e82668187 0x151418185c484cf 0x258c03d88f508fe)) (q (w 0x1a41cd8709150a 0x1f9c42782090186 0x1ac1ce84bd0962 0xbac17781e30102) (w 0xe9c42186d3011e 0xe5424682310a36 0x1a611e87d7069e 0xc0c2a281330cfd))) (q (q (w 0x10bc09188f50aa2 0x1c24542896308fe 0x3442d181708187 0xfb44b1847f0d0e) (w 0x2fc1f38417046a 0x30c0b380ab014a 0x13ac10f833109c6 0x2054369806906ea)) (q (w 0x1ac1ac839d097a 0x210c0f182470102 0x114c28d82ef069e 0x23c11882ed05d6) (w 0x12341ca83a709aa 0x11a4333823d0fae 0x8f4246823108a6 0x29628a892c80d3))))) (q (q (q (q (w 0x12ea034c23d00d2 0x1a611e8069014a 0x2a2052c5130b2d 0x123c48b40a9834a) (w 0x188c0c386408157 0x28e41608a468187 0x5de49381768247 0x8f618c89550581)) (q (w 0x250c498890d0c95 0xbae31785f50bb2 0x93a176c8410bb1 0xc0e10282ef80fa) (w 0x66433887310c21 0x6e2183c17f034a 0x6042ec862f0d0e 0x19e42268611032a))) (q (q (w 0x7320dcc5f5060e 0x17640ce86790892 0x6e433a867b0246 0xbb61768678860f) (w 0x19d433d819f0336 0x61c0c182ec8337 0x18ba176c6750cf6 0x66c33882ed060e)) (q (w 0x1ac416043078372 0x18bc338883f073b 0x6e40bf8191034e 0xc1c308844d0cf2) (w 0x5cc02e8926882f 0xe403e81510132 0x54633d8675089e 0xb040acc06102b1)))) (q (q (q (w 0x214433883190666 0x105c2ec803902a2 0xc1c308844f089a 0x5fc33a867b0372) (w 0xb04084815882a3 0x19c418c8333047a 0x21040a8817f10a2 0x5da0acc6750cf6)) (q (w 0x1c604e807100ee 0x9d418e81631189 0x5640388031006e 0x18ba038c15102fe) (w 0x66c17686710246 0x2342038c0710c22 0x5440bf86110332 0x278203bc0710bea))) (q (q (w 0x262433c409d8632 0x27433881a50247 0x1dc03885f502a2 0x18bc0c688d080ef) (w 0x5fc03885f500ee 0x1704231407182a2 0x6240c885f50cf2 0x5fc33a867b0c5e)) (q (w 0x1de03885d902a2 0x19e40d1839d0be9 0x5440bf883f08be 0x1de03b80710bb2) (w 0x27633881a711a1 0x17640a8817f00ee 0x674468407780e2 0x1c42ec80770c22))))))) (q (q (q (q (q (q (w 0x118a038c17f02a2 0x7ea03bc17f0d0e 0x23cc03e882708aa 0xb040328a7282a3) (w 0x17640c3862f11da 0x19e40cc85f5033a 0x1960bf861100ee 0xb0408381050f19)) (q (w 0x1de0bf833713c2 0x1dc2fa81990245 0x102c0da40778c22 0x6540ce85f50cf2) (w 0x19d433d80770bb2 0x176203bc0650c22 0x60c2fa86790096 0x1dc3178181030e))) (q (q (w 0x184433a867b00ca 0x6740c382ea8097 0x5fc33c80fb0332 0x1184308804b00e2) (w 0x237a025c68702fe 0x67c33c806582fe 0x12e308804b0ce2 0x1c6205821b08c5)) (q (w 0x192c338815510a1 0x56c0a980bf065e 0x1de025805d02fe 0x41e0bf86870239) (w 0x1da08ec8e110a1 0x19ec04f806300e2 0x41c025817f0cea 0x54c0aa864a80e3)))) (q (q (q (w 0x5fc4938115017e 0x474025805d0d0e 0x19ec03082c10ce2 0x176038804b0cea) (w 0x17602e817f013d 0xd6c325805102c9 0x19ec0af80c9017e 0x1c6025817f0cea)) (q (w 0x23a4338878510a1 0x1c602580710472 0xc44338807f10a1 0x1c446280c714fa) (w 0x70c16040718096 0x214433888e9065e 0x12c0bf807104ea 0x24c01b80310072))) (q (q (w 0x19d433d88e100ba 0x19d447040718096 0x5e203bc67b0096 0x23a4338885104ea) (w 0xdc018804b02fe 0xde03b807100ba 0x5d407e898d124d 0xc4025817f04ea)) (q (w 0x24e01b807100ba 0x214433881050665 0xdc0bf80770126 0x1c404d409f80ba) (w 0xb041bd407182fe 0x19ec038806300c2 0x19c4025817f0cea 0x27c03b809310a2))))) (q (q (q (q (w 0x5fc084832e80e3 0x184160832e813f 0x19c404f807102d2 0x1dc01b809310a2) (w 0xde025817f00ba 0x1604317819111a1 0x12c0bf833311d2 0x19e202ec0370bb2)) (q (w 0x224c3178191029a 0xb0418a816900ce 0x5fc33a867b00ba 0x27401b85d90096) (w 0x17601b85d902fe 0x69c33c8765088d 0x19d433d86710996 0x17401b85d90096))) (q (q (w 0x1c622581cc80cf 0x24bc13a87830c95 0x18bc15c817f00ef 0x17403886790322) (w 0xdc2ec867b0cea 0x212202ec0670096 0x5fc33a867b130a 0x1dc31740678096)) (q (w 0x2fc03386790322 0x5fc01b85d900ba 0x104c00f40378096 0x1304181867c803f) (w 0x68c2ec833511d2 0x19c40bf818d0c5e 0x17d40328679034a 0x1a0202ec04b006e)))) (q (q (q (w 0x23a419b805d0f96 0x19c4025817f066a 0x17d40328679034a 0x20344334037806e) (w 0xc2419a404b838e 0x19611689f080bb 0x19e0f8822b0a11 0x13f2038c3fd0da1)) (q (w 0x21b203bc2ad100e 0x3c35d86ef0f3e 0x271c35a40939416 0x1ef204ec00b0022) (w 0x64400b409f802a 0x6940cb40c78cae 0x3f44ce86a081fb 0x12cc37b40fd83f2))) (q (q (w 0x2243c78656820b 0x69c32640898106 0x44a083c0170cae 0x13b414040338066) (w 0x47627487e28213 0x11d448a84bf0de5 0x10041dd412388ee 0x664fa8018829b)) (q (w 0x1d40a9c9c70cad 0x1d0c1d140758ea2 0x1d420aac12306de 0x4ac233415988c2) (w 0x1184135415b8e52 0x58e0c986a882bf 0xe8a063c0c70ab5 0x1f64508416587c6)))))) (q (q (q (q (q (w 0xe2445c890b0162 0x59610a846902ca 0xd141f183df00a5 0x11441ac860e80a7) (w 0x5960b283df07c6 0xd141f183bd02a9 0x1ccc508415582ca 0x2c40aa805307c6)) (q (w 0x2c605e849080a7 0xcda05ec1231185 0x48c0e24155837e 0x48c2cd893482cb) (w 0x5ce091835a82d3 0x1b3a0bac1230889 0x48c40e41778246 0x65e091873a82f3))) (q (q (w 0x4a0cdc1230811 0x48c00440138246 0x69e091886c8013 0x10320dac1230881) (w 0x48c22741b98246 0x71609188888387 0x26920e6c1231269 0x48c50342158246)) (q (w 0x8b609188e08437 0xa5211cc123101d 0x48c0a3423d8246 0x9d60918442828f) (w 0x20620a0c1230281 0x48c4d442818246 0xb060918464852b 0x7ea175c123088d)))) (q (q (q (w 0x48c45241fb8246 0xc1e091893285db 0x2102079c12301e5 0x48c54043098246) (w 0xcbe09185be863b 0xaea0f9c12303e5 0x48c44642bb8246 0xd6e09183d68667)) (q (w 0x1e8a04ac1230129 0x48c239437b8246 0xe7609187aa8713 0x5421dec1230821) (w 0x48c02541518246 0xf5e09187a88097 0x73204fc123013d 0x1864413833712ba))) (q (q (w 0x134a1efc1ad0247 0xff619a83e38af2 0x1b82204c13f0da1 0x1f24205c4c3105a) (w 0x8c2206c0cd0dc6 0x1034208c7851046 0x3344ae83fd0366 0x1f9c416821087fb)) (q (w 0xf0c038440d819a 0x15a417082e504be 0x10343fa82910ac2 0x25c4028817d03fa) (w 0x88c11880050e8a 0xf7c06686790f0a 0xcc4179868f066e 0xff4198802307fa))))) (q (q (q (q (w 0x93422a8230800b 0x23c01689ea8047 0x25741f14051819a 0x27ac19a8337021e) (w 0x5f620586e280e3 0x1e6c3bf83c30811 0x290c12f85450ad2 0x1874148c06b0496)) (q (w 0x216c40086eb0d1e 0x19e437189450f12 0x5fc028863b019a 0x9321efc33100e2) (w 0x9cc11842918522 0x1a3c188861d0522 0x1bac4dc82150dbe 0x14431d86790dc6))) (q (q (w 0xcc4066807102fe 0x2642139c3df075e 0xc2c36f8895040a 0xebc1ef82730626) (w 0x144c36842738662 0x22dc0fe87770256 0x1b7c4b085ff01a2 0x14431d868f12ba)) (q (w 0x9cc19682a502fe 0x33433c894500e2 0x146c36842918a2a 0xc2e14886eb00f6) (w 0x4ac27483c30da1 0x17fc06887770ee2 0x22dc245896103fa 0x18ec33c84d50dbe)))) (q (q (q (w 0x1ba4066817f00a2 0x1c419682a502fa 0x9cc14887cb0dd6 0x1f22028c30b0d1e) (w 0x5f403880510202 0x2652028c273019a 0x14445641018f96 0x14637189e90dc6)) (q (w 0x4fc21d83010085 0x1ec3d24043885e 0x145428d86490c72 0xcfc26e417d8c62) (w 0xa942b74273867a 0x16a410a83310b66 0x1b344dc84e904e6 0x1b2210ac4530a2a))) (q (q (w 0xb210ac215105a 0x14c4bc4291811e 0x1c8c364430b90be 0xf0c1c28469034e) (w 0x17ec48d86af0846 0x33c029810302b6 0xa1c19e83390676 0x18d418583ed06ce)) (q (w 0x13d447c86ae80a7 0x1e74035808710a6 0xcf419d863500a6 0x1b2424587f680a7) (w 0xc5c50e8a3f0d9a 0x48c15281cd0c2e 0x1c419a8337104e 0xd9c3d0805301fe)))))))))) (q (q (q (q (q (w 0xce418583cf07da 0x14e3e1868b0e3e 0x1c409181870c2d 0x18d4029817f01fe) (w 0x14e10a83390e3e 0x9ca038c1a70615 0x122c36482ad0766 0xc2c43f889907da)) (q (w 0x14c34e85150d9a 0x1aba081c45308d2 0x64c441806b10a6 0x10040bb86b30752) (w 0xd9c19e83390676 0x140436442158616 0x151c41681e90e5e 0x1d5c2ee825b04a6))) (q (q (w 0x1ac04085630396 0x11ec26383490c9e 0x17ec155830b07da 0x1a74081868b042a) (w 0xd9c35983a900a6 0x72c13a83a28397 0x62c068815b0d5e 0xcf419d82150bf6)) (q (w 0x40c34580530d3a 0x18d2029c30b06ce 0x5a2029c0530e3e 0x1af2081c14f11ba) (w 0x14c0a7c6b90986 0x56e1ff830a80a7 0x5a636084bf0d79 0x114c543405380a6)))) (q (q (q (w 0x72e0a780530ce6 0x5a20f4c84d07b9 0xbe44fc41698396 0x5a4234890a8397) (w 0x14c339814f0416 0x11a41b3815680a7 0x5a62348452829f 0x18ca10ac17f0581)) (q (w 0x11e42fc85db0312 0x18dc3a985fc84b7 0x27600a809c84e7 0x21fa13aca1b0e2d) (w 0x23e2160c30b06f2 0x12ac38b431781d6 0x1ce21a8072865b 0xd720e4c1c90829))) (q (q (w 0x101c28b433986ce 0x87408b433b8616 0x2fc20081c10f6e 0x1aa42ab84b6843b) (w 0x143c2898716867b 0xcfe34a86250c86 0x17a2056c0ad11f1 0x61c0c186e5077a)) (q (w 0x60e312864314ee 0x226a056c0ad1415 0x26ac24c824f036a 0xf6c3b0820b02ae) (w 0x55e5058469002a 0x69a1a4c0ad0af5 0xefc28b81b5028a 0x540038a0b0582))))) (q (q (q (q (w 0x2b41e28469001a 0xcec50541458786 0xcfc160c60708d2 0x5161e18349028a) (w 0x2bc14e82a506c1 0x282c151820b019e 0x190c00a81831252 0x1c5c17d80ad01ce)) (q (w 0x3343548419014a 0x55c34a81450d02 0x2b41e281450d02 0x1bda052c51b0786) (w 0x282a056c2cf0592 0x1f82057c08f0f3a 0x4fc38540e782fe 0xf9a0a2c4ab0e2e))) (q (q (w 0x55e06d83c70802 0x117a04ac09508bd 0x540c1c461052a 0x1a541748734853b) (w 0x12ac38b8453067f 0x190c052802f0d02 0x1aa40e08607015e 0x13941a4c29d038e)) (q (w 0xd76010851f014a 0x9944ae882905b5 0xec066877d016e 0x3401d88ff001a) (w 0xd7438b85151416 0x2de1ae871704f2 0x23c20e0c1c10d21 0xc2c50540c5818a)))) (q (q (w 0x1a54174866284cb 0xffc28b8a0a84f3 0xaac13c826502d2 0x5fc30381c70d52) (w 0x1a040e0846d053a 0x2bc3218349016e 0x1240ed40b7814a 0xabc17382ff095e)) (q (w 0x9e412f825d1006 0x15a431286f50d2a 0x1454512816d0a8a 0x107c212884f0e2a) (w 0x15143cd86d7087a 0x29405b8a2502da 0x24c0af0c86 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(2,8892339555959890501728),(4,98967590600839),(7,139104932995288),(9,98967590600851),(11,657604719695413264),(12,126456119107681),(14,136904701649097),(15,1121520014421336178),(16,131953946189936),(17,869296993402470538),(18,14496686215),(22,16174727310),(23,12282126450),(25,55616823422429918951276679),(26,65289410570967669760229511),(27,12214255649),(29,1080964526017429616),(31,75263934157119284028113041),(32,2535548817783202240660741470543901),(33,38094624035527350563450348921659253937490022866961),(35,52174531574135881825911143057186021425),(36,42041703702120290827032192143581249558),(37,123708078825629),(40,15033966688),(41,67),(42,2312442299146564760276648040136722),(45,15637889193),(46,106115422748829),(50,1417355),(51,126456388042925),(52,1941675),(55,7890565457472423925014783756255249),(56,136904701477058),(57,309521584070576445756839034909),(58,67706930159792553322397729),(59,36574286156377732552253472),(60,720655664368648327),(61,8892339555959957332059),(66,127008828022898),(68,8265006123571307733025),(73,139104932905062),(74,15100805262),(75,106113543651481),(78,1008913531800895521),(79,7526992244335807979656),(81,75264524651116065562009691),(82,131956093378672),(83,8117414157133615882380),(84,1008889885924794401),(85,67705749572681483053834336),(86,8855306451825036828784),(87,1966239),(88,1099004767009914994),(91,1080987616164339824),(92,12282314921),(93,1117019163707097185),(94,1013428676837523613),(97,711654510145839137),(98,4462657536921223530864991035064458),(99,67705675727151245697269793),(101,544757696257681158551681302668),(102,1581239),(107,873786299311661201),(110,65893320078456071998611591),(111,102816686727334),(114,1013431425616298014),(115,87421711704097),(118,7158160946752423837834),(120,100615985414283),(121,15100747921),(124,528139004677211781937263213393462801203217),(125,1135030266232520860),(126,1008911880117485601),(127,132506252230816),(128,9298276038363789598892),(129,12953297049),(130,131953476337832),(131,67706930105748257946779681),(132,5132066196709777698117437411999896),(134,131953677713558),(135,132504104689824),(136,864777999537676319),(142,13873000950870357991480),(145,106115355639965),(153,126035128862779262621941786),(155,1085495618737455277),(156,87420973432966),(157,1532063),(159,940939013525403961419945697309),(160,98967321952395),(162,7708172398804352034625892760641565),(163,123708749562003),(165,1008911880117420065),(166,123709152288921),(167,15503646835),(168,869282699684290705),(169,67706930159792552986853409),(170,106115221397657),(171,123705326985330),(172,7969858218942516035617),(173,16711999713),(175,7969858218942516101153),(177,8855301908088200896543),(178,123708078530705),(185,116561924391106),(186,1139534415615557826),(187,119310703411353),(188,123709622419650),(190,1008912430006747166),(193,123708078555293),(194,8855148809891133005857),(203,9150666051479267770566),(205,1121520016837673154),(211,136903761952962),(213,87421711687819),(218,995415927595483293),(219,136347495260190),(220,1121515617918664857),(222,65289410557456870878118033),(225,1139532215182966941),(226,121510599155912),(228,136902150922385),(229,11584848044704326213661),(230,12081004712),(231,123708011643025),(232,616552174755770939332808114320),(236,1324114368224616454),(239,4125806661722910743014263376384913609589063714),(240,873790146729820294),(241,873792345753075846),(242,127005875134578),(243,124804368777350),(244,517287690242628605853346771535619414253600),(245,14094508182),(246,873793445264703622),(247,873797843311214726),(249,1139547611097301186),(250,8264920551324593168415),(251,1121528812595069101),(252,1008911879848075288),(253,98967590600846),(255,14295441555),(257,842260001467932702),(259,106113543577739),(260,130304208887976),(262,15503540359),(263,127008761110663),(264,1035927981128999046),(265,6491138615640113003696900110884896),(266,123708749922337),(267,13557293201),(269,9187491980132570366109),(270,8301796027828255506579),(276,517276387849255355810583870719605722005521),(278,1013416579323601041),(279,127005874872384),(280,102266125508746),(281,15503646784),(282,123709621993496),(283,390660774542806199975480254115423709274138),(284,98967590625448),(285,95118494408846),(286,1139543211977154754),(289,1769667),(290,7859263322892843270280),(293,37781108803955435071840270),(301,864778000075456545),(304,1035949424625729650),(305,45944568216195854193926161),(306,1966296),(307,1121528810648805490),(309,1008911880251703329),(310,100617327632498),(311,950359589014364275),(312,1135041810500321395),(313,878307491057958945),(314,16913399932),(315,128108541165738),(316,39881261899389527615064919489227513878),(317,15100739608),(319,7969808679346279465096),(320,1013431426891710658),(321,132506654662798),(327,11437499272096421175318),(328,16174727327),(330,1013431426757443741),(331,8265006121920630620221),(332,9150449853955188408377),(333,106115221414041),(335,123709622419576),(336,100617461899411),(337,571983612040409045366091284506),(347,15436283928),(348,87421711753363),(349,869296444452053127),(351,711654513233231905),(352,131949113770008),(353,1139534415481282719),(362,1121523315305160857),(363,309512515282083774287235506190),(367,9150449851754554531870),(369,94905288935630121780789279),(373,1013431425616593053),(374,136902151184556),(375,11141374097),(382,9298244486775166017692),(385,127004935708817),(387,16711885004),(388,1139534413803233425),(389,1892568),(395,127008291348627),(397,1794187),(398,102266863780012),(402,139103657795805),(403,127005942538291),(406,131949717766256),(407,98967590600871),(409,1121520016971858114),(412,1117024664487215321),(413,1080990919329783923),(414,4868253730072292988437552492134425),(415,4868318102953192130084776423186457),(421,34458075586179676921987090),(424,12282306699),(427,9298280541962477576307),(429,8892375600152152965314),(437,15503999111),(438,127008089751687),(439,1646731),(442,9150670556178675351720),(445,106115422748825),(446,128102769434758),(447,9187347830307059146785),(449,1486246156249423882),(452,9187564043223227007144),(453,119860459298954),(456,12765583798204147130397),(460,75264524637588223780389046),(461,1135030266030686301),(462,139103321997472),(469,1597582),(470,14315123814493300736017),(471,15436873824),(476,1522266157712302098),(477,118761349963929),(479,1040450274198634630),(480,117112149532786),(481,1794162),(483,14161174642),(484,981901281160478835),(486,123708346933398),(489,16107372568),(491,1121520015294079133),(492,1135043461982658740),(493,8523413677836462268531),(494,7708108006276379231926934898696224),(518,1121528811319779462),(519,126035128903319903525101618),(520,837771247731703967),(525,2535585955985303143781221217329166),(532,74961739721824905826025586),(536,5903674262249672941592),(537,123315045737123898500644930),(539,8264843990136363687960),(540,3914950763908924189811467533164577),(542,27808651527870649867649046),(553,1532018),(554,106114483224718),(558,623996740321928747606865051800),(564,1859699),(565,136355079839911),(566,1013393482733314071),(574,702645114417717281),(575,15436611648),(579,37781108803955435071840278),(582,1400971),(587,309521583664748077784295014425),(589,136904701427881),(590,16712081609),(591,37222805922695227471906260298668179487),(592,1117020816129196200),(593,6862873374452841963543),(596,477879613958434222971333853206),(597,2072690),(603,2398346975798534291481),(604,1008893188419747873),(610,213862528663654),(612,4464621020978478514208),(614,1008911880251736097),(619,9150449851753615007760),(620,8264852999535111446559),(621,1116998272919207993),(626,138553096355955),(631,136905641074802),(632,136903829037171),(635,14315123789751604543522),(641,136904701403248),(642,623997043586536433429639331955),(643,1121523315976380563),(644,126456052400296),(648,9298239943588489093232),(651,1117024664487215219),(652,837770698042974323),(654,118757927313522),(658,14020088509750865256508),(659,1121528811319795827),(661,9335174027362191507637),(662,14351864145614343323654),(663,8265127720761850642528),(664,1121515067424546930),(665,15503646862),(666,3449143),(667,3514655),(668,3547451),(669,9298280537012527595635),(670,981904029939548275),(671,11843327642267988451354),(672,3547421),(673,3383583),(676,136905573728409),(677,3547423),(678,5387097863744826253409),(679,3186983),(680,309521584070553915114050027549),(681,10738720915),(682,720663362091032723),(684,44131105699797613446176793),(685,711649014735487006),(686,11437526296992653131814),(687,3383607),(689,2398324455051618361358),(691,3383611),(692,3416379),(694,981890834122399879),(699,13023964301730452537376),(702,576930535424586147048366473271),(703,1080944184179867760),(704,106114214781081),(705,864775251229229120),(707,1121528812595151042),(708,3187027),(709,3383643),(710,27808651491856696322809878),(711,3514715),(712,1892554),(715,16107913306),(716,3514721),(719,1116972981198831736),(720,1008893188151312417),(723,80273610948714),(725,3416435),(728,9298276038363789721742),(730,3121529),(732,4543737650481146651058823999266847),(734,16175022278),(743,1008911880251326497),(745,1008885488482263073),(747,16175128794),(752,10671538315),(753,16107700288),(759,8855301933380123099169),(780,106114483224733),(781,9150666030035837517881),(783,810742502202245148),(790,105563720744993),(798,1117020816129196174),(799,8486367051903113371681),(806,864771402066083904),(808,864778000343957537),(809,981886983818403975),(810,981864992377716826),(811,1008886590141939808),(813,309512515282083774287235506198),(815,864770300876505137),(819,15503999147),(821,106115422855328),(822,1134987379708313724),(835,14564114486),(840,15100805273),(849,5866744738157469376545),(850,1008911879848673313),(856,139101174341792),(873,15436824666),(878,56826413423925238221193367),(879,1008905284121591904),(897,16108011627),(898,12953518113),(900,16913318012),(911,1892511),(912,96718677800160054364004384),(913,571996609764109550677863374870),(914,9150621011629736509529),(915,9150666047626010296409),(916,10551947470165694996502),(917,1654929),(918,19647110820264355939172366),(919,3449209),(923,8486484160886587252763),(924,13023811161199300812814),(926,1654799),(927,78622665556065),(930,1269899),(933,1360031),(934,10551947470165694996494),(935,86441775180659589822799886),(936,1008911880251637793),(938,106115489833105),(939,10551974489564368805902),(940,2629947),(941,1445688469694595114),(942,309514328670813196232205615135),(943,123708816752799),(948,87971601784974),(949,10738720922),(950,37783211921949166198521888),(953,309521584070535900715876286496),(954,309519768837001462063827255318),(956,2547999),(958,127005875388566),(959,3416445),(960,9150593972441799458873),(962,1392799),(963,14315123807345938333762),(964,106115422945453),(965,309504657042854804172140847118),(966,106113543618705),(968,824241204979908742),(969,8892199941071967682713),(970,1597590),(971,10671571094),(972,120407261962387),(973,3416411),(974,1892494),(975,16980517069),(978,16107421726),(979,1892497),(982,129752976154654),(986,118761551487123),(987,7969714102104837218440),(988,1966183),(989,8486340030308973068315),(991,1008911879848984609),(993,1892487),(994,1974377),(995,139),(996,1116994424628682904),(998,135),(999,195),(1000,7969898772231695442056),(1001,9298010295746184970396),(1002,12953550881),(1004,1237127),(1007,67706967156870089911959585),(1008,87971601817747),(1011,16712081577),(1012,571996609764109550677930729494),(1013,16107651130),(1015,14020088512500852293692),(1016,1654943),(1017,87971601760391),(1020,9529810983),(1021,1080987066475610142),(1022,864778549428568128),(1024,12684992654),(1025,11585073225236054728730),(1026,10551947467966604615705),(1028,7158178974346951868550),(1032,91819892490375),(1033,873801143523885190),(1034,7158160957199126675594),(1035,15503802510),(1042,13557612703),(1043,12953493664),(1046,16712081639),(1047,869298094524833945),(1048,8855446047466539458593),(1049,15503868054),(1051,900821639964467334),(1053,864778549764112448),(1054,16926990841650492131721238),(1058,1121530462130856089),(1059,1013416031648415897),(1060,15101296673),(1061,15101296729),(1063,16711950556),(1067,1121530463808970968),(1068,12765561280205473407007),(1072,1139547611097522381),(1080,11806479192865622130720),(1081,11806479192865622065184),(1086,87421711761553),(1087,15571149026),(1089,15503941837),(1090,1769607),(1095,12765583798203610259485),(1100,136905372786914),(1102,8117553796209653760143),(1105,15503417491),(1112,16711950496),(1113,132501755330590),(1115,12483657894),(1119,101167352160403),(1120,1392785),(1123,16174915787),(1124,16107618358),(1126,13872514559911175979096),(1130,127558852821161),(1131,1622175),(1132,106114214789273),(1133,1139516820744831129),(1134,106115020071065),(1139,1360017),(1141,1049465169229701254),(1143,15503540393),(1145,106114214731921),(1147,711654512695975969),(1148,127008291078291),(1150,8486340043503045820550),(1152,873778601589293190),(1153,1597599),(1156,5866749245605387747352),(1157,15503999142),(1159,139104932995265),(1160,11437499272096421175334),(1166,16174882958),(1169,720663362090942603),(1173,12987070831177165439005),(1174,12483657899),(1175,87971601784967),(1176,986376289995923603),(1179,56826413423925238221193362),(1180,810742502202261534),(1182,36574286124867380446691360),(1183,136905372786883),(1184,12416532649),(1186,16980517037),(1188,87421510402183),(1189,131951059877985),(1191,12282380423),(1196,15101263905),(1197,12953493537),(1198,12483764393),(1200,106115490029721),(1201,15436333086),(1202,136905372188702),(1203,123709823656089),(1204,16174784685),(1208,1360011),(1209,7121294485151041167390),(1214,119860257472650),(1215,15436529718),(1216,896308694488260742),(1217,123709756276893),(1219,752189109372567687),(1221,128106460790951),(1225,12987070831177367224352),(1226,9298276038363789492392),(1229,16174760102),(1237,9150666051479267631272),(1243,127005942538418),(1246,810742502202212376),(1247,98967590600810),(1250,15436562490),(1253,352295),(1254,1035926881885814886),(1255,47153494062834282639663137),(1256,702645114417979425),(1263,10551803352778528759833),(1267,873792346222944394),(1268,131956428595296),(1269,16107962464),(1272,1392779),(1274,1499271),(1277,117570471193471488694116358),(1278,393702715667657787947958591520),(1279,12416524433),(1281,117570471175457090184601610),(1285,1966310),(1286,11806461178467179749408),(1288,126453636219014),(1290,16107405340),(1292,16644882552),(1296,12550774926),(1298,8855419025868774957083),(1300,1121528813870317752),(1303,720662261773983880),(1309,1135026959979126877),(1313,10551803340134145040398),(1314,869262905857409130),(1316,106115489800337),(1319,8855301930079440609313),(1322,711654513232846881),(1325,106115221397649),(1330,16643981425),(1332,130306759286982),(1333,87971601817739),(1334,106113543676043),(1336,720663362091008139),(1339,8855148809893817745441),(1346,15436316700),(1347,132506654818487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x186c17988470c0d 0x9e440182a50562 0xa1c27c85150d2a 0x28940b685450ad2) (w 0x2bc32180a5016e 0xc941b1817482d3 0x1c541ff884f07ca 0x5402483b502d2)) (q (w 0x1c1ff83be8093 0x1c2a0b4c00d002a 0x5a45054175894e 0x5d429085110e2a) (w 0x12438b842f083a 0x1dfc3cd86250dae 0x2dc512816d0a8a 0x1260578643014a))) (q (q (w 0x1240bf869114ed 0x282a024c0af016e 0x342368401077e 0x2bc3218049002a) (w 0x2942724007800e 0x8600386810042 0x11a4024c3391415 0x11240a3416987fe)) (q (w 0x1c340800d0076 0x360b4845b0042 0x114c34a402182ae 0x1dfc3cd8569028a) (w 0x33434088050a8a 0xcf201dc6070dae 0x794512868108a6 0x84303803b1416)))) (q (q (q (w 0x2bc32180b70c4a 0x432006c00d014a 0xcb2010c26d01d6 0x1b5c00686e50856) (w 0xe341c1403b814a 0xc0bb87030b0a 0x1141f388330c0e 0x107406780d101aa)) (q (w 0x152c2c5816d02de 0x5422c859d0b26 0x190c36b86610142 0x29400686e5015e) (w 0xf1c340803b00a6 0x714395403b8042 0x17a403181eb014e 0x36c1f381770322))) (q (q (w 0x6343038015078e 0x2bc32181870c4a 0xec0bf800d0dca 0xc540568154814f) (w 0x1aa43038625014e 0xec0c9818d030e 0x3437280af0c86 0x29e06d83e68077)) (q (w 0x3401d83ed0e4e 0xe3c20e403b878e 0x10f42a2834b0f36 0xfbc1f9842b02da) (w 0x12ac3038717031a 0xfb41f380cf01b6 0x190c36b86f50142 0xf1c00686e5015e))))) (q (q (q (q (w 0x264c19640ad814a 0x3440b685430b26 0x101c05340b7831a 0xec05680b70c0e) (w 0x1b5c0108681078e 0x1b940578643014a 0x14c001400d801a 0x8602987868007)) (q (w 0x10ca01dc0530a59 0x14c02040a780a6 0x2b60298a028083 0xeb2057c05313f5) (w 0x14c11b40b780a6 0x1be029806e81d7 0x15fa029c05301f1 0x5ac26c40f9810e))) (q (q (w 0x2a622b80a8821b 0x127a0a2c13b0ad9 0x33422e410d821a 0x55e0668398828f) (w 0x5a6185853d1065 0x8420b6c4690675 0x20dc08b417583e2 0x45e1e883d5048a)) (q (w 0xcd44138123063d 0x8601d80208247 0x21ca0c8c20b11cd 0x8b430341c18eb6) (w 0x17bc0c9818b0dca 0x1aa432186c3030a 0x71629f8328830b 0xb0415580d104f1)))) (q (q (q (w 0x76e03680ac838f 0x7320f2c263002d 0xec27b41cd904e 0x29ac4c381388077) (w 0x5fc4e8808f0aa6 0x9c09c422d81ee 0x18542a982070f1a 0x9e0d2819902fe)) (q (w 0x209c10c82ed05b1 0x1f4066823b066e 0x154c53587fc840f 0x5fc1168027040e) (w 0x9e3a581a501ee 0x204102823b0399 0x9ac2d088e712c6 0x3dc22b817f004e))) (q (q (w 0x1f6409c4027831a 0x3de047855302f6 0x81e0bf81cd94d6 0x186446e88d90871) (w 0x115c10cc5a102fe 0x115c1038218845b 0x1dac3a289ce840f 0x27440bf892f0aa6)) (q (w 0x4e2103c20711ee 0x4e6535892f0aa6 0x81c0fc87510296 0x7e6013845702fe) (w 0xe920b1c1630c85 0xd040f38489048e 0x78e50881e30686 0x5d61188175049d)))))) (q (q (q (q (q (w 0x86623483670e45 0xc6c48588f903c1 0xdac10c80cf0f2a 0x540f1421988d2) (w 0x20f2118c815129e 0x8de12f82b101a2 0x8ee40187591419 0x15ac2ae89cb05cd)) (q (w 0xfc401042458aca 0x11641c78045076e 0x16640b788590722 0x8621685370b1e) (w 0x92415281fd0519 0xb9c17982230662 0x97c2b2856b1006 0x7563c981d4808b))) (q (q (w 0x976071803104fd 0x5fc0bd89230d45 0x3343e48a5a84c7 0xc444ff89bc84f3) (w 0x9e401387050faa 0x115c2d08a5506fe 0x115c21b89d084f3 0x29b404581e484ff)) (q (w 0x9fc3f0843104c6 0x22e0bf802704f2 0x2aa0f2c27b0bfd 0x22c02840ab8fc2) (w 0xfdc14a80ca84c7 0x3fe3e780fe8197 0x9e61a7829f0485 0x5e213dc95904c5)))) (q (q (q (w 0x98c481827b0ebe 0x7c401f426382fe 0xcd413e831f028e 0x187a01fc165039e) (w 0x80c335818113fe 0x98c04581e5007e 0x73c0bf833504fa 0xfe0bf839d02ca)) (q (w 0x78c27c894105b1 0x2c008801504f2 0x73c19a827d007e 0x177a01fc0cd02fe) (w 0x60a0a3c6370312 0x22c0f2814702fe 0x144131803f057e 0x5fc348803f8116))) (q (q (w 0x51e524803e8117 0x51c18c83150245 0x1760bf805d02fe 0x187c49c81870dbd) (w 0x9043d680c28247 0x1f5401f82cf0246 0x1c1402e808b0c76 0x48c479803e828f)) (q (w 0x1f544b4808b00ba 0x1740c38a148247 0x48c4f58123028e 0x1f7c02ec95b0116) (w 0x22091c03f0116 0xce07182bb0066 0xfc06d87c7018d 0x25ca0a3c08b00ba))))) (q (q (q (q (w 0x12e418a82cf0b72 0x101407180348303 0x10141bb83e8806b 0x60c46c803c8307) (w 0x51c02e803f02fe 0x44c0c08334807b 0x1740918147007a 0xf60bf803f0116)) (q (w 0x48c01e86190065 0x17401f817f0972 0x8b425c40338116 0xfc0718146807b) (w 0x1740aa84b88227 0x31a091c03f0116 0x8444b8824f004a 0xfa4066830b06d2))) (q (q (w 0x17425c80bf059e 0xcc091810b0116 0x4a019c113007e 0xb0c297405d8b02) (w 0x1740818149139e 0x13c09d86b1125e 0xcc46d80970ed2 0x1da403f817f007e)) (q (w 0x22e01f803302fe 0x195a063c07f0ed1 0x1da4027805d040e 0x24bc0638691012e) (w 0x1760bf803f0066 0xf6421480850161 0x2cc28e8337080e 0x24bc02e81ed078e)))) (q (q (q (w 0x25c0bf8769009e 0xcc07087950116 0xe7a02ec95b007e 0x1da4120823f0742) (w 0x256c19b82cf0026 0x1e540ff817307d6 0x53407d80e103d6 0xfc15c8097016a)) (q (w 0xcc0bf87990116 0x13fa042c17f066a 0x195c1f685250b6a 0x2ce070814d07ce) (w 0xf241aa807f022d 0x13c07086550166 0x4c43e940b389d2 0x1f5417980b30286))) (q (q (w 0x214336859f03da 0xcdc15282d30f2a 0x5fc3b4804f01c2 0x22c01f8033012e) (w 0xfc019892f00ba 0x5fc3f9403382fe 0x65430a403f81de 0x1f4202ec47d0bb6)) (q (w 0x1840b9800906ca 0x262004c00b00c6 0x5640bf8031004a 0x57c01f803302fe) (w 0x9601f803302fe 0xfc019817f02bd 0xbac0ae803480c3 0x2201ac00b08c6))))))) (q (q (q (q (q (q (w 0x97408d81150192 0x38c01a87510062 0xcc0bf802500c2 0x11842664009807e) (w 0xfc019817f0012 0x9631f86e08013 0x18c0bf803100f1 0x1d44266800b02ee)) (q (w 0xfc00484010066 0x19440b2825a8013 0xcc004826b0063 0x173a004c03f0016) (w 0x4d42114035897e 0x1fc0a5403f878a 0x3840bf817b0066 0xc2a030c03301fa))) (q (q (w 0x5fc055407987da 0x2a441d408580c2 0x1840d5803301c2 0x5fc03f817b010a) (w 0x240738106810b 0x3840bf8a710066 0x18404280330f7e 0x5340d0890880c3)) (q (w 0x4434f85df0f2a 0x2160048033068a 0x1004097805f0195 0x17c2ac864c80bf) (w 0x1f842318401046a 0x24019817f0896 0x100402e823480bf 0x1760bf84610066)))) (q (q (q (w 0x21402e805f0429 0xe5c04d405d80c2 0x11841a1817f02f2 0x1840bf807f042e) (w 0x1c2bf405d80ba 0x5c0c7864c800f 0x63c2f340178ab6 0x13bc058405f8c82)) (q (w 0x96c348875080c3 0x135203fc03302fe 0x13040c280810c7a 0x1744ac802500fe) (w 0x27c0a940858066 0x2141a98039145e 0xcc0bf8959099a 0xe602e807f0012))) (q (q (w 0x18c0bf80810135 0x27420283fb02e6 0xe420084cd00fe 0x173a01cc05d0066) (w 0x59432840858986 0x1fc01c826b04e6 0xc201cc05d0066 0x92018c26b04e6)) (q (w 0xcc0bf88b1010a 0x1642012c05d0072 0x7fc00a81730726 0x10140de4039804a) (w 0x18c451816080ff 0x5fc03f81730072 0x940ff80db002a 0x26043db4039817e))))) (q (q (q (q (w 0x1d44200821d079a 0x24019817f0072 0xcc31680db00ba 0xc2c012403980ba) (w 0x2401c807480c7 0xcc02e80630802 0x17401880250f3a 0x4b42d340098066)) (q (w 0x188c497887d025e 0x173c35285d3033e 0x960bf84570d4e 0xc4418a88d9137d) (w 0x2924012817f0063 0x9c3024033804a 0x20bc30240278066 0x9401385e70346))) (q (q (w 0x940d186050062 0xc601385e702fe 0xb3c1648619137d 0x179c0d186050062) (w 0x9e012817f004e 0x6642f381510c09 0x9c31180c3033a 0x542012c17f004a)) (q (w 0xc64a580278366 0x236446d8945137d 0xc6c2d340338366 0x1760d9892f0073) (w 0xb242d380830281 0x2364081829b01ba 0x17616e805d0366 0xc04092822905c9)))) (q (q (q (w 0x14e43bf81030c46 0x264c2ce85950a82 0x17449886d51476 0x179c0d98025098e) (w 0xc40198711004e 0x1dac04788fc804f 0x2d42d34031925e 0xeec04b836d009e)) (q (w 0xfb40d9876901c2 0x6cc06680270062 0x6cc1bd402785ba 0xc2a013c0270d26) (w 0x114c0ab4031880e 0xce16980311416 0x55c19b878903a9 0x282c29381c90206))) (q (q (w 0xcc20382d30616 0x1b52019c02708ae 0x145428d871100f6 0x144c01086d4809f) (w 0x12a438880d501a6 0x4840208021808a 0x188c027869304be 0x1bc432e8a0b0206)) (q (w 0x33433f802508ae 0xcc38780270c82 0x8202ec30b008b 0x40c311812100e6) (w 0x19fc01286f10cba 0x1c3c0138641019a 0x8602e83ed0066 0x5b4010804f0d25)))))) (q (q (q (q (q (w 0x134a010c04508ae 0xce284802780d2 0x334229810305fa 0x1ee401084ab0042) (w 0x1cfc3ce40458e02 0x11202ec0450e16 0x841e1805d0bae 0xf1407483e68043)) (q (w 0xfc1d0802c808b 0xd7c18581b51416 0x188c01c83c507ca 0x1bc432e86410082) (w 0x97c28987110d7e 0x33433f83c30d26 0xfe1f6851b110a 0x221401f80450071))) (q (q (w 0x220c038403987da 0xca01fc6bf1416 0x149c23480cd1132 0x190201fc03f0786) (w 0x8641e140418eae 0xe401f870f008b 0x33433f80210c0a 0x135401382768073)) (q (w 0x4dc496403f819a 0xfc385405d84ee 0xe601c87010982 0xcc423d821f06e9) (w 0x1c2c262890f09aa 0x1d542f383b1016e 0x1bc451d84270632 0x10201fc0390daa)))) (q (q (q (w 0x33433f806b011e 0x282a020c0210c0a 0xe9c1b3838b118e 0x16742a580410752) (w 0x943e3803f08b2 0x23ac26a403f8072 0xe0440b8a0b049e 0x51409d8693111e)) (q (w 0x162c40280410c82 0x11642ce85930a96 0x9401f8623085a 0x8430280cd0cfe) (w 0x142201fc0390daa 0x20b429884d10412 0x13c52284e50146 0x334263890f0fce))) (q (q (w 0xfd4132870f0daa 0x181422b803f07da 0x169a010c0390042 0xf9c1f483c506d2) (w 0xc9422d40398636 0xbec3b9403f88f6 0x13e2bb89928083 0x1b8a031c2c50a31)) (q (w 0xc8c02340758042 0x1fe1ed89aa808f 0x2942bf408388d2 0x22e1d884d6810b) (w 0x1a1438e82fb1005 0x33c15140978d5a 0xb8c15283268133 0x1ca42a285690cb6))))) (q (q (q (q (w 0x27617d823a8137 0x4ac17d80990135 0x89c109803a8133 0x15a429a857105ce) (w 0x1cb42a285470a86 0x20f406a80d30e9a 0x26e035879c8077 0x25c2b585370e9a)) (q (w 0x78448540978256 0x1cbc3e284fa813f 0x134c25885230b92 0x15f2051c4e905f6) (w 0xc2c485887f07da 0x1faa055c4690153 0x1e426440b18bae 0x20e2eb80828167))) (q (q (w 0x20c2eb81c70d01 0x1a6414c84c8816b 0x76c39440b780f2 0x77c2d6854b0e9a) (w 0x1cb2061c25f09ee 0xbd406182a90136 0x11ec12b81c505ee 0x1e9c2f6409b8256)) (q (w 0x1a1404b851f0136 0x2dc25f86fd0cd2 0x1e0205bc083016a 0x2dc3d380b30116) (w 0x2ca045c083016a 0x1b6c36b8677055a 0x22e04185d70116 0x19a437e84bf0135)))) (q (q (q (w 0x20f204dc6850d32 0xc2426d80b788da 0x97c28f809b0bda 0x1a6434280970256) (w 0xab446440978d96 0x2da04bc0970137 0xc2c343840104be 0x2d4058812b012e)) (q (w 0x165c04580830bae 0x5ac0c240838bae 0x1b940b580348117 0x2404140358326) (w 0x9d2041c5d70bc6 0x175c3f580990956 0x25e2eb85970106 0x1e7404cc08d01f1))) (q (q (w 0x4ac04185d7001a 0x1e9c32f40838162 0x26c035872d097e 0x20c532812b0f3a) (w 0x165c04b85d70162 0x20e2eb85e30bae 0x12fc02f80f30c09 0x175c0c580350116)) (q (w 0x175c2f1816b0106 0x17e056806e806b 0xa9c2b584f70a6e 0x20e12a8253008e) (w 0x1bc432e8003014d 0x242c18b81e08007 0x2a2045c20f0636 0x25e1858687055a)))))))) (q (q (q (q (q (q (q (w 0x22e23487cf0115 0x144c26d87750e39 0x78447c80cf01b6 0x1b2c18d890b06d6) (w 0x22c23486990d0a 0x128c3f4409b806a 0x1a34185836702ee 0x1e433782991106)) (q (w 0x26c01a808b08d2 0x22c234809b012e 0x12fc042408b806a 0x26e0c88750810b) (w 0x26c016c0810059 0x27a4045816b0ea2 0x5ac04585cf0326 0x23e42c184da814f))) (q (q (w 0x19c4356831b0152 0x8bc054c7c30c9a 0x1a2401a831b08d2 0xf0c01a40a7814e) (w 0x260c31640a7814e 0x5fc053803502d6 0x11a4543807e814f 0x299203fc0350786)) (q (w 0xf0a058c61b055a 0x2a2045c0350116 0x1a2401a831b08d2 0xd41e1807f0116) (w 0x1fe4e28035814e 0x64045c0351431 0xd41d7897f006a 0x1d3429b8244814f)))) (q (q (q (w 0x97c1d3812b00d6 0x2d61d085bc8153 0x13402b80c902cd 0x1e7c0e1838b02e6) (w 0x1341b7897c809b 0x181405480b5009b 0x8ec17982370d7e 0x13439e40578256)) (q (w 0x196435d803b00d6 0x15c26186030dda 0xbcc12f82ad046e 0xbe454282f705ea) (w 0x22c369812b0476 0x144c03f80a7006a 0xd438480351416 0x35420780028077))) (q (q (w 0x15cc094812706e2 0x1dc02087750eda 0x97c1568721013a 0x22c274801912fe) (w 0xd44e2803b05f6 0x8f2001c035075e 0xd4192845b0f9e 0x282c01a87090006)) (q (w 0x212c0514019806a 0x1ac5218a848077 0x11ac1ba83a9087e 0x17342a5899b00b6) (w 0xec21284d50fde 0xd404589c505f6 0xd450580190006 0xc01a847e8007))))) (q (q (q (q (w 0x6629b816e8007 0x16c201dc3810e55 0x11bc2914041923a 0xc255404d88e2) (w 0x5ba02bc0350e12 0x154439405b81d6 0x15c417182e5009a 0xacc05085690efe)) (q (w 0x15142a182b5055a 0x2343a682d71422 0x104095806b010e 0x147c0018a190da6) (w 0xd403f805705f6 0xf0a026c0351416 0xd423f804d0006 0xaf445f40038012))) (q (q (w 0x18843dd805a806b 0x1360b586ed0cb2 0x13602684350c41 0x3d202ac40306ad) (w 0x543ca8243080e 0x139c2a440578016 0x1e540f3809e80b7 0xa0a03bc31b11f2)) (q (w 0x1fe29b817100d6 0x97c34c88cd0d35 0x1fc2dd85650526 0xdac2898077019e) (w 0x242c43f81fd0916 0x1a1c1f684690092 0x1261e180cd0616 0x26203bc4690a2d)))) (q (q (q (w 0x4ac25f83a9001a 0x1241b385970042 0x1242eb87eb00ee 0x1fe18989608043) (w 0x175a045c6870615 0x179a03bc0770092 0x10bc09f858d0076 0x165c0b58a150086)) (q (w 0xee3bf879b0ad2 0xd1c1a68341032d 0x277c01d8544811b 0x100450a846d046a) (w 0xc2c02882750096 0x12401088c90956 0x1fac03b808d019a 0x120453483a28043))) (q (q (w 0x8426a899b09a6 0x1f0c04240218092 0x121a01dc31b00ea 0xa0450a896708da) (w 0x1c25f86bf07ae 0x232413a87c304be 0xec00e85130fd6 0x1e01080cd0636)) (q (w 0x5b430380d10951 0x1fac464812b097e 0x334003859700ea 0x84416802102b6) (w 0x12fc006857e800f 0x1e7403a87cd010e 0x165c3f5812b02b6 0x20b400380210786)))))) (q (q (q (q (q (w 0x1b8a003c0090042 0xf2c1dc400d804a 0x26f200ec4e109be 0xb4c16882cb03ea) (w 0x1352010c7050642 0x9600380cd00ba 0x1e01280071415 0x502011c0810045)) (q (w 0x8c19a895d04fa 0x3da011c3370102 0x24e2012c76b0e8a 0x209c19a895d12d2) (w 0x9400387a5066e 0x1c002863a8077 0xfb41858724800b 0x12e00387a48093))) (q (q (w 0x1c0a02ec7c30afd 0x1d602580750e3e 0xa4203bc00712c5 0x24b43c24085819a) (w 0x23603b8075128a 0x135417e891d0941 0x1084412409d811e 0x1034408802b0ca6)) (q (w 0x6b4046874b013a 0xae03a803b00ee 0x17c415880ab0955 0x18c4015803b037e) (w 0x23603a80071166 0x814197807f03a5 0x33404688b7005a 0x1d44a2802b0076)))) (q (q (q (w 0xc4c208833080ff 0x1fc45b8205065e 0x1d44a2802b019a 0x1dfc021863880ff) (w 0x16541e185390b16 0x24ac039859d0b26 0x18e2021c6470c1a 0xac42458497008a)) (q (w 0x10c0df85f109aa 0x192401d864700f2 0x1754318802b00fe 0x1c0668075005a) (w 0x21403a802b105a 0x1603a800500ea 0xcca015c1bb01fd 0x8c01e403b893a))) (q (q (w 0x8e003863b02fe 0x140bf802500ed 0x209c22a832e807b 0x10e181807d05de) (w 0x7e2011c0230009 0x144011817f0086 0x1d2a002c005007a 0x23244bf808f0506)) (q (w 0x33400280070c5e 0x140dd8024800b 0xe540bc40238096 0x262c07283a308b6) (w 0x134c26a899b092a 0x1400380cd12c6 0x14011802b0046 0x6a409c40058f9e))))) (q (q (q (q (w 0x8e2aa814a800f 0x2122012c08f0129 0xae316817f0436 0x16642b885c303d1) (w 0x252201ec56b0ace 0x35a021c7d90ca6 0x4f43cb40458362 0xb5416683888097)) (q (w 0x1ce49f81b91452 0x541a1872b002d 0x2e015800b0022 0x5d2008c3c51421) (w 0x47c3cb80290f8e 0xa600285e2802f 0x23c3d2856307a5 0x11a419d879d00d6))) (q (q (w 0x282c01487eb04be 0x22401187be80eb 0x172011c07d02fe 0x58a02ec31b014a) (w 0x1b944188a4f000e 0x1e2f1800d097e 0x299203bc0750955 0x13c2cb407d8166)) (q (w 0x1c5c37280790786 0xa1c01480b100fa 0x1403b87eb00ea 0x14003404f9416) (w 0x1dc13a404f809e 0x34432d859680eb 0x181444186410556 0x1afc01880710e3e)))) (q (q (q (w 0xa402787eb097e 0x13a038c0751416 0xcfa027ca0b0062 0xa4027860700ba) (w 0xa603880751416 0x1c4014871f0c85 0x1e00280071416 0x1e92014c1af0399)) (q (w 0x140018a0b0e3e 0x1c0ad8a0a809f 0x1c7c23f4007809e 0x13e00280030c66) (w 0xc318871f1389 0x11a404b405d800a 0xa1c02e8647009e 0x13e002800312c6))) (q (q (w 0x13c00382870521 0x101c302404f8956 0x1b4a02ec28f01a2 0xcac048874f0a26) (w 0x15942af85370ae2 0x2714002847f00ba 0x12ac007802d0bce 0x1c02780930986)) (q (w 0xa444b2405d850e 0xa1c003804f00ba 0x18143cf81b880bb 0x3c35f805d0556) (w 0x11fc04983af0986 0x1760278007000a 0xd6c29584b5034d 0xe24279885706e6))))))) (q (q (q (q (q (q (w 0x2514234848311aa 0x13c24984c70a06 0x1742558071800e 0x24c1ff803e80bb) (w 0x42201fc05d009e 0x124c430819b00e6 0x1402e803f0a06 0x1c4a284c7050e)) (q (w 0x130c049403f809e 0x13e01f804f001a 0x5fc027832508bd 0xfe2558071007e) (w 0x27f2027c7e70a11 0xc50c8963055a 0x1423f803f0e12 0x2274128405d938a))) (q (q (w 0x47c18d8011036a 0x15c02a87cd03fa 0x200c54286d30446 0x72c171875d1222) (w 0x33c4b1855f0ace 0x21c43ba89fd0ae2 0x1c2417d8007050e 0x97c002847f007e)) (q (w 0xe2008c05d138a 0xa4c02980cf07da 0x150c2af805f0da6 0x7142b881290256) (w 0x1bc412f82fb10e6 0x1b400c40398cba 0x11c041856b0252 0xb8403587f88033)))) (q (q (q (w 0xa2c2a1856702e2 0x6443980390ae2 0xbec378865d0bce 0x16c291401984be) (w 0xb842b385c30073 0x11e12f84a5095a 0x6c2d5841b0039 0x1bc0ec85450002)) (q (w 0x627b854f0b12 0xbec11282530381 0x97c14580008037 0x2bc036878a8003) (w 0x1ba00ec0d5015a 0x400e82930ef2 0x1794023801b09ee 0x130c32c86ed0c06))) (q (q (w 0xa9412f82fb0032 0x615482ab054e 0x44000829112c5 0x1740038287005a) (w 0x1c24002847f138a 0x180a000c3af007e 0x7e435d863f008a 0xebc23f84c3034a)) (q (w 0x60028001001a 0xffc427842507b9 0xb8c2b385710b86 0x10c02c8174801b) (w 0xa404787f10f0a 0xec369800d12c6 0xfc384828700ba 0x97c002847f0f9e))))) (q (q (q (q (w 0x460038001138a 0x5fc012811112c5 0x14000802d0022 0xca000c007050e) (w 0x12c401c40118fce 0x23c020401989a6 0x140018963000e 0x41e1401b807e)) (q (w 0xb94111804e803b 0x1b4c51d803d0256 0xfc38482fb003a 0x6c002847f138a) (w 0x1ca2014c007050e 0x151417188710512 0x10ac099803d0ae6 0x130c00e86d30e6e))) (q (q (w 0xfc38482fb0052 0x6c002847f138a 0x116c13081f6803b 0x7c20989bf0053) (w 0x2732019c7e70c0a 0x180c00f84130052 0x12dc12c80330986 0x1f9c369812b001a)) (q (w 0x741d787cf0076 0x271401f870905f6 0x6c003800508fe 0x5c17240018002) (w 0x271401f870905f6 0xea4111800508fe 0x3604782870f0a 0xa941558019056d)))) (q (q (q (w 0x159c2b885c310e2 0x1c0008963001a 0x271401f870905f6 0x600d800508fe) (w 0xebc3e780250055 0xb4000817f03f2 0x1c14380050036 0x361c283a68003)) (q (w 0xc000871f0c65 0x1c7c3184017800a 0x6600280030002 0x121200dc71f0c91) (w 0xb840fe81b7023a 0x157c2b3872f1222 0x443885710aea 0x97c23480050006))) (q (q (w 0x1c7c16f401d85f6 0xc0008287003a 0x401f801b000a 0x6400b80050006) (w 0x41e185d6802f 0x20b40048017000e 0x2324000c001000e 0x240200bc533000f)) (q (w 0x23c18d80ed0096 0x19418e40199206 0x2642a686568037 0x1a00ec0870102) (w 0x282a00fca0b029e 0x21c413a4017802e 0x33c0b885430ae2 0x9b44db877d054a)))))) (q (q (q (q (q (w 0x1ac04087fb003a 0x8cc4fa87eb002e 0x282c003801f0956 0x282c003820b0e96) (w 0x404d8036802f 0x8c127401d800a 0xdc505820b003a 0x5e0008005002e)) (q (w 0x56c00280030f49 0x82c3a58a0b002e 0x25fa003ca0b000e 0x404540178002) (w 0x1ed40b94001802e 0x46200bc055034e 0x14ec138837d0182 0x6e442282a101b2))) (q (q (w 0xc4b1401d858e 0xd43c84003800a 0xe9c1f081fb070e 0x7cc1fc83a903ee) (w 0x3a00fc9f5000e 0x1e7c0018007060e 0x5c4804023800e 0xc01184e50636)) (q (w 0x3400089f5000e 0x2842006c02309ca 0x8c272831b13ea 0x6d406240258002) (w 0x3aa014c355026a 0x92c26181dd0de2 0x13409084351486 0x1c2423f83af150a)))) (q (q (q (w 0xa44e28963000a 0x142c3801d03ae 0xd400940058636 0x94002835903ee) (w 0x27d4006806b0102 0xc01184e500c6 0x163e78001000e 0x139400287cf0075)) (q (w 0x1600380030046 0xeba006c08f01e1 0x116a00ec9f50176 0xdd41f084cf0a52) (w 0x1e7c1c583510bc2 0x6400e83a711ae 0x23c000800713ea 0x23c0038041000a))) (q (q (w 0x7c0074023800a 0x27d4031801909ca 0x1404789030046 0x2402002c001000e) (w 0x18200cc3ab005e 0x1f9c009401f8782 0x54136801f03ee 0x99c00d8a1104ce)) (q (w 0x1c002800313ea 0x3400c40038002 0x14001808f13ea 0x266c00340038002) (w 0x2400180010416 0xccc00783568003 0xb74000400387fe 0x1e28a8000800b))))) (q (q (q (q (w 0x2004c18d0041 0xc14000400d84d2 0x561868000801f 0x200cc2f10001) (w 0x114c000401b8a36 0x861158000803f 0x2011c30f0001 0x24dc00040258dba)) (q (w 0xae3c480008053 0x2017ca210001 0x1ec000403381be 0xe64098000806f) (w 0x201dc0670001 0x43c000403d8276 0x16002817c807f 0x142000c8090001))) (q (q (w 0xca002c0050012 0x1d42004c2c50402 0x9dc26a4005800a 0x181426180488087) (w 0x88405f8118808b 0x13544ca81010072 0x11402189e70f9a 0x24f454283ed07ea)) (q (w 0x10ac23f82ad0aa2 0x1b4c384803709d2 0x282c3e3803b1432 0x7c4bf801b000e) (w 0x461d78a0b0022 0x440bf803f0ea1 0x74008ca0b005a 0xb6040802e803b)))) (q (q (q (w 0x20426980690499 0xde1ac81f6805f 0x2401a8017137e 0xe44f8403b800e) (w 0x27d401d803f9422 0x8e415e80328077 0xce0048021048e 0x4400e803b1415)) (q (w 0xfe4fa803e8077 0xd400b80371399 0x1c00484c3007e 0x4400e803b1416) (w 0x282a008c03d003e 0x10c5054017804e 0x91c0204017802e 0x12340008231000e))) (q (q (w 0x135200ec01713ea 0x6c00e80b906ea 0xd411c401d802e 0x244fa80210072) (w 0x40e84009802e 0x13c44f888b1017a 0xbc4fa80cd07fe 0x7c00880030012)) (q (w 0xf4505801d002e 0x7c23485170003 0x6c2eb80008007 0x1f1c0f740038006) (w 0x423486668013 0x5a419d80f48023 0x200404381ec802f 0x444778029020a))))))))) (q (q (q (w 0x20ca004c0090002 0x8c00c802504de 0xc1b3849b0026 0x7600480110002) (w 0x11642cb87391429 0x1bac14b810c8043 0x1ac01587fb0042 0xc4283839b07da)) (q (w 0x1c0ad830b0f3a 0xb423480010006 0x400888ef0026 0x4e004801b003a) (w 0x1ac3d280210219 0x56c3ce80310736 0xfb40008003000e 0x3c13e82850a1a))) (q (q (w 0x3400c82f3002a 0x4400180090026 0x228c00b40098036 0x2400084690036) (w 0x259c20985048013 0x2c1eb82bf05a6 0xc00388c1000a 0x44106800902fe)) (q (w 0xc416801f0002 0xcc12440058002 0xc002820b049e 0xd04000c03d0002) (w 0xe8c1a180008007 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h40 h55 h59 h61 h87 h88 h95 h103 h107 h117 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u107 (R u103 Z2425 103) 107) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u87 Z948 87),(R u107 Z2256 107),Z3933⟩,⟨(R u103 (R u87 Z336 87) 103),(R u82 Z1329 82),Z2630,Z4046⟩,⟨Z597,Z1510,(R (R Z3096 u59 59) u64 64),(R Z4153 u117 117)⟩,⟨Z778,Z1852,Z3639,Z778⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1012 82),(R u125 Z2322 125),Z3955⟩,⟨Z406,(R (R Z1392 u95 95) u123 123),Z2697,Z4070⟩,⟨Z621,Z1606,(R (R Z3198 u61 61) u64 64),Z621⟩,⟨Z794,(R u103 Z1997 103),Z3784,Z794⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1120 82),Z2362,(R Z3976 u117 117)⟩,⟨Z489,Z1426,(R u63 (R u55 Z2811 55) 63),Z4095⟩,⟨Z659,(R u98 (R u65 Z1689 65) 98),Z3458,Z659⟩,⟨Z816,Z2100,Z3868,Z816⟩⟩,⟨⟨Z287,Z1259,(R (R (R Z2486 u104 104) u111 111) u128 128),Z4009⟩,⟨(R u107 Z545 107),(R (R Z1469 u31 31) u61 61),(R (R Z2938 u59 59) u61 61),Z4135⟩,⟨Z719,(R u103 Z1778 103),Z3574,Z719⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z2205 107),Z3909,(R u82 (R u65 Z859 65) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u87 Z960 87),Z2261,Z3937⟩,⟨(R u87 Z343 87),Z1344,(R (R Z2646 u119 119) u123 123),Z4050⟩,⟨Z605,Z1529,(R (R Z3118 u123 123) u128 128),Z4157⟩,⟨Z782,(R u103 Z1893 103),Z3697,Z782⟩⟩,⟨⟨(R u65 Z129 65),(R Z1046 u23 23),Z2331,Z3959⟩,⟨(R u65 Z440 65),Z1399,(R u55 Z2704 55),Z4075⟩,⟨Z632,(R (R Z1630 u31 31) u64 64),(R u125 Z3211 125),Z632⟩,⟨Z804,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3833,Z804⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2369,Z3980⟩,⟨Z498,Z1432,(R u55 (R u40 Z2865 40) 55),Z4099⟩,⟨Z669,(R u34 Z1714 34),Z3465,Z669⟩,⟨Z820,Z2115,Z3876,Z820⟩⟩,⟨⟨(R Z296 u66 66),Z1267,(R Z2539 u117 117),Z4013⟩,⟨(R u107 Z551 107),(R u125 Z1480 125),Z2966,Z4139⟩,⟨Z723,(R u107 (R u103 Z1790 103) 107),Z3591,Z723⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3914,(R u18 (R Z900 u2 2) 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z967,Z2267,Z3944⟩,⟨(R u40 Z363 40),(R (R Z1366 u31 31) u59 59),Z2670,Z4059⟩,⟨Z611,Z1538,(R u127 (R u125 Z3151 125) 127),(R Z4161 u117 117)⟩,⟨Z786,(R u40 (R u34 Z1918 34) 40),Z3756,Z786⟩⟩,⟨⟨Z172,(R Z1074 u117 117),Z2341,Z3965⟩,⟨(R u65 Z447 65),Z1404,Z2753,Z4084⟩,⟨Z648,(R (R (R Z1654 u88 88) u95 95) u128 128),Z3327,Z648⟩,⟨Z808,(R u40 Z2031 40),Z3854,Z808⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R u87 Z1181 87) u95 95) u119 119),Z2375,Z3991⟩,⟨Z518,Z1438,(R (R (R Z2907 u88 88) u119 119) u128 128),Z4124⟩,⟨Z701,(R u98 Z1732 98),Z3491,Z701⟩,⟨Z824,(R u98 Z2145 98),Z3895,Z824⟩⟩,⟨⟨Z328,Z1286,(R u34 (R u18 Z2561 18) 34),Z4035⟩,⟨(R u107 Z557 107),(R Z1494 u95 95),Z2995,(R Z4143 u117 117)⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1813 34),Z3614,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z906 82),Z2240,Z3919,(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z998 82),Z2276,Z3948⟩,⟨(R Z401 u104 104),Z1375,Z2681,Z4063⟩,⟨Z615,Z1542,(R u127 (R u125 Z3163 125) 127),Z4165⟩,⟨Z790,(R u98 Z1948 98),Z3762,Z790⟩⟩,⟨⟨Z185,(R u82 Z1107 82),Z2356,Z3971⟩,⟨Z455,Z1421,Z2795,Z4091⟩,⟨Z653,Z1659,Z3339,Z653⟩,⟨Z812,(R Z2086 u43 43),Z3861,Z812⟩⟩,⟨⟨(R u65 Z239 65),Z1235,(R (R Z2458 u47 47) u64 64),Z4005⟩,⟨Z541,Z1444,Z2922,Z4130⟩,⟨Z706,(R u98 Z1739 98),Z3521,Z706⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2157 98),Z3901,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u87 Z332 87),(R u82 Z1319 82),(R u98 (R u82 Z2587 82) 98),Z4041⟩,⟨Z588,Z1503,Z3071,Z4147⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1839 98),Z3619,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z914 82),(R u107 Z2252 107),Z3925,(R u82 Z914 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u87 Z949 87),(R u107 Z2257 107),Z3934⟩,⟨(R u87 Z340 87),(R u82 Z1331 82),(R (R Z2641 u119 119) u123 123),Z4047⟩,⟨Z598,Z1516,Z3111,Z4154⟩,⟨Z779,(R Z1875 u39 39),Z3641,Z779⟩⟩,⟨⟨(R u65 Z126 65),Z1023,(R Z2324 u111 111),(R Z3956 u117 117)⟩,⟨(R u1 Z408 1),(R (R Z1393 u95 95) u123 123),Z2699,Z4072⟩,⟨Z622,Z1617,(R (R Z3199 u61 61) u64 64),Z622⟩,⟨Z795,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3794,Z795⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1121 82),Z2364,Z3977⟩,⟨Z491,Z1427,(R u63 (R u55 Z2817 55) 63),Z4096⟩,⟨Z660,(R u98 (R u65 Z1692 65) 98),Z3460,Z660⟩,⟨Z817,(R u107 Z2102 107),Z3873,Z817⟩⟩,⟨⟨Z288,Z1262,(R (R Z2487 u104 104) u128 128),Z4010⟩,⟨(R u107 Z547 107),(R (R Z1470 u31 31) u61 61),(R u125 Z2956 125),(R Z4136 u117 117)⟩,⟨Z720,(R u107 Z1780 107),Z3575,Z720⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2211 107),Z3911,(R u82 (R u65 Z862 65) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u87 Z961 87),Z2262,Z3938⟩,⟨(R u103 Z344 103),Z1349,Z2647,Z4051⟩,⟨Z607,Z1530,(R (R Z3119 u123 123) u128 128),(R Z4158 u117 117)⟩,⟨Z783,(R Z1903 u117 117),Z3733,Z783⟩⟩,⟨⟨(R u65 Z130 65),(R u87 Z1051 87),Z2332,Z3960⟩,⟨(R u65 Z441 65),Z1400,Z2710,Z4076⟩,⟨Z634,(R (R Z1631 u31 31) u64 64),(R Z3229 u128 128),Z634⟩,⟨Z805,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3835,Z805⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R u87 Z1178 87) u88 88) u119 119),Z2370,Z3984⟩,⟨(R Z509 u66 66),Z1433,(R u55 Z2866 55),Z4100⟩,⟨Z670,(R u34 (R Z1729 u2 2) 34),Z3467,Z670⟩,⟨Z821,(R u34 Z2125 34),Z3878,Z821⟩⟩,⟨⟨Z300,Z1273,(R u34 (R u18 Z2551 18) 34),Z4014⟩,⟨(R u107 Z554 107),(R u125 Z1482 125),Z2991,Z4140⟩,⟨Z724,(R u103 Z1791 103),Z3595,Z724⟩,⟨(R u82 Z901 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3915,(R u82 Z901 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z971 18),Z2268,Z3945⟩,⟨Z380,(R (R Z1367 u31 31) u59 59),Z2678,(R Z4060 u117 117)⟩,⟨Z612,Z1539,(R u127 (R u125 Z3153 125) 127),Z4162⟩,⟨Z787,(R u98 Z1936 98),Z3758,Z787⟩⟩,⟨⟨Z175,(R u18 Z1077 18),Z2343,Z3966⟩,⟨(R u65 Z449 65),Z1407,Z2776,Z4085⟩,⟨Z650,(R (R Z1655 u95 95) u128 128),Z3328,Z650⟩,⟨Z809,(R u40 (R Z2034 u39 39) 40),Z3858,Z809⟩⟩,⟨⟨(R u65 Z233 65),Z1196,Z2378,Z3992⟩,⟨Z524,Z1439,(R (R (R (R Z2909 u88 88) u104 104) u119 119) u128 128),Z4127⟩,⟨Z702,(R u98 Z1735 98),Z3495,Z702⟩,⟨Z825,(R u98 Z2148 98),Z3896,Z825⟩⟩,⟨⟨(R u87 Z329 87),(R u18 Z1290 18),(R u98 (R u82 Z2577 82) 98),Z4036⟩,⟨(R u107 Z558 107),Z1500,Z3004,(R Z4144 u117 117)⟩,⟨(R Z771 u95 95),(R u98 Z1827 98),Z3615,(R Z771 u95 95)⟩,⟨(R u82 Z907 82),Z2241,Z3921,(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1000 82),(R (R Z2299 u47 47) u61 61),Z3951⟩,⟨(R (R Z403 u88 88) u104 104),Z1381,Z2682,Z4064⟩,⟨Z616,Z1545,(R u127 (R u125 Z3166 125) 127),Z4166⟩,⟨Z791,(R u98 Z1949 98),Z3763,Z791⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1108 82),Z2357,Z3972⟩,⟨Z460,Z1423,(R Z2801 u117 117),Z4092⟩,⟨Z656,(R u34 (R u1 Z1666 1) 34),Z3434,Z656⟩,⟨Z813,(R Z2088 u43 43),Z3863,Z813⟩⟩,⟨⟨Z262,Z1236,(R (R (R Z2482 u104 104) u111 111) u128 128),Z4006⟩,⟨(R u107 Z542 107),Z1446,Z2932,Z4131⟩,⟨Z714,(R u98 (R Z1745 u66 66) 98),Z3525,Z714⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2158 98),Z3903,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u103 Z333 103),(R u82 Z1322 82),Z2594,Z4043⟩,⟨Z590,Z1504,(R (R Z3092 u59 59) u64 64),Z4148⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1840 98),Z3620,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u107 Z2253 107),Z3926,(R u82 (R Z916 u66 66) 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u87 Z950 87),(R u107 Z2258 107),(R Z3935 u117 117)⟩,⟨(R u103 Z341 103),(R u82 Z1332 82),(R (R Z2642 u119 119) u123 123),Z4048⟩,⟨Z599,Z1527,Z3113,Z4155⟩,⟨Z780,(R u103 Z1880 103),Z3670,Z780⟩⟩,⟨⟨(R u65 Z127 65),Z1032,Z2329,Z3957⟩,⟨(R u65 Z434 65),Z1394,(R u55 Z2701 55),Z4073⟩,⟨Z628,(R (R Z1628 u31 31) u64 64),(R (R Z3200 u61 61) u64 64),Z628⟩,⟨Z796,(R (R (R u103 Z2007 103) u104 104) u119 119),Z3817,Z796⟩⟩,⟨⟨(R u1 Z207 1),(R Z1126 u88 88),Z2367,Z3978⟩,⟨Z492,Z1429,(R u55 (R (R Z2829 u23 23) u39 39) 55),Z4097⟩,⟨Z663,(R u98 (R u65 Z1694 65) 98),Z3462,Z663⟩,⟨Z818,(R u107 Z2103 107),Z3874,Z818⟩⟩,⟨⟨Z289,Z1264,Z2511,Z4011⟩,⟨(R u107 Z548 107),(R (R Z1471 u31 31) u61 61),(R Z2962 u123 123),Z4137⟩,⟨Z721,(R u107 Z1781 107),Z3578,Z721⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3912,(R u82 (R u65 Z864 65) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u87 Z962 87),Z2265,Z3940⟩,⟨(R u103 (R u87 Z345 87) 103),(R (R Z1363 u31 31) u59 59),Z2655,Z4052⟩,⟨Z608,Z1532,(R (R Z3120 u123 123) u128 128),(R Z4159 u117 117)⟩,⟨Z784,Z1905,Z3735,Z784⟩⟩,⟨⟨Z146,(R u87 Z1052 87),Z2333,Z3962⟩,⟨(R u65 Z443 65),Z1401,(R u55 Z2713 55),Z4077⟩,⟨Z645,Z1644,Z3317,Z645⟩,⟨Z806,(R u40 Z2026 40),Z3841,Z806⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2371,Z3988⟩,⟨(R Z510 u66 66),Z1436,(R u55 (R u40 Z2869 40) 55),Z4101⟩,⟨Z694,(R u98 Z1730 98),Z3488,Z694⟩,⟨Z822,(R u34 Z2132 34),Z3879,Z822⟩⟩,⟨⟨Z302,Z1277,(R u34 (R u18 Z2557 18) 34),Z4016⟩,⟨Z555,(R u125 Z1491 125),Z2992,Z4141⟩,⟨(R (R Z747 u31 31) u47 47),(R u107 Z1792 107),Z3596,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z902 82),Z2223,Z3916,(R u82 Z902 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z981 18),Z2269,Z3946⟩,⟨Z384,Z1369,Z2679,Z4061⟩,⟨Z613,Z1540,(R u127 (R u125 Z3154 125) 127),Z4163⟩,⟨Z788,(R u98 Z1937 98),Z3759,Z788⟩⟩,⟨⟨Z176,(R u18 Z1082 18),Z2345,Z3967⟩,⟨(R u65 Z450 65),Z1412,Z2793,Z4086⟩,⟨Z651,(R (R (R Z1656 u88 88) u95 95) u128 128),Z3333,Z651⟩,⟨Z810,Z2064,Z3859,Z810⟩⟩,⟨⟨(R u65 Z237 65),Z1199,Z2379,Z3998⟩,⟨Z529,Z1440,(R (R (R (R Z2910 u88 88) u104 104) u119 119) u128 128),(R Z4128 u117 117)⟩,⟨Z703,(R u98 Z1736 98),Z3496,Z703⟩,⟨Z827,(R u98 Z2152 98),Z3897,Z827⟩⟩,⟨⟨(R u103 Z330 103),(R u18 Z1302 18),(R u98 (R u82 Z2583 82) 98),Z4037⟩,⟨Z559,Z1501,Z3016,Z4145⟩,⟨(R Z772 u111 111),(R u98 Z1828 98),Z3616,(R Z772 u111 111)⟩,⟨(R u82 Z910 82),Z2242,Z3923,(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1010 82),(R (R Z2300 u47 47) u61 61),Z3952⟩,⟨(R (R Z404 u88 88) u104 104),(R (R Z1389 u95 95) u123 123),Z2690,Z4065⟩,⟨Z617,Z1546,(R u125 (R Z3175 u117 117) 125),Z4167⟩,⟨Z792,(R u98 Z1950 98),Z3764,Z792⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1109 82),Z2358,Z3974⟩,⟨Z472,Z1424,(R Z2804 u117 117),(R Z4093 u117 117)⟩,⟨Z657,(R u34 (R u1 Z1668 1) 34),Z3452,Z657⟩,⟨Z814,(R u107 Z2093 107),Z3864,Z814⟩⟩,⟨⟨Z275,Z1242,(R (R Z2484 u111 111) u128 128),(R Z4007 u117 117)⟩,⟨Z543,Z1447,(R (R Z2933 u59 59) u61 61),Z4132⟩,⟨Z715,Z1746,Z3553,Z715⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2160 98),Z3904,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u87 Z334 87),(R u82 Z1325 82),(R u55 Z2595 55),Z4044⟩,⟨Z593,Z1506,(R (R Z3093 u59 59) u64 64),Z4149⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1841 98),Z3632,(R (R Z776 u95 95) u111 111)⟩,⟨Z917,(R u107 Z2254 107),Z3927,Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z952,(R u107 Z2259 107),Z3936⟩,⟨(R u103 (R u87 Z342 87) 103),Z1341,(R (R Z2645 u119 119) u123 123),Z4049⟩,⟨Z600,Z1528,Z3117,Z4156⟩,⟨Z781,(R u103 Z1882 103),Z3691,Z781⟩⟩,⟨⟨(R u65 Z128 65),Z1043,Z2330,Z3958⟩,⟨(R u65 Z437 65),Z1395,(R u55 Z2703 55),(R Z4074 u117 117)⟩,⟨Z630,(R (R Z1629 u31 31) u64 64),(R (R Z3201 u61 61) u64 64),Z630⟩,⟨Z797,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3818,Z797⟩⟩,⟨⟨(R u1 Z211 1),(R u87 Z1167 87),Z2368,Z3979⟩,⟨Z497,Z1430,Z2859,Z4098⟩,⟨Z664,(R u98 (R u65 Z1695 65) 98),Z3463,Z664⟩,⟨Z819,(R u107 Z2106 107),Z3875,Z819⟩⟩,⟨⟨Z293,Z1265,(R Z2537 u117 117),Z4012⟩,⟨Z550,(R (R Z1473 u31 31) u61 61),Z2965,Z4138⟩,⟨Z722,(R u107 (R u103 Z1789 103) 107),Z3589,Z722⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R u107 Z2219 107) u111 111) u123 123),(R Z3913 u117 117),(R u82 (R u65 Z866 65) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z963,Z2266,Z3942⟩,⟨(R u103 (R u87 Z346 87) 103),(R (R Z1364 u31 31) u59 59),Z2656,Z4056⟩,⟨Z610,Z1534,(R (R Z3122 u123 123) u128 128),(R Z4160 u117 117)⟩,⟨Z785,(R u40 (R u34 Z1906 34) 40),Z3739,Z785⟩⟩,⟨⟨Z159,(R u87 Z1063 87),Z2339,Z3964⟩,⟨(R u65 Z446 65),Z1403,(R u55 Z2716 55),Z4083⟩,⟨Z646,(R (R Z1653 u88 88) u95 95),Z3318,Z646⟩,⟨Z807,(R u40 Z2029 40),Z3849,Z807⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2374,Z3989⟩,⟨Z512,Z1437,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4102⟩,⟨Z695,(R u98 Z1731 98),Z3489,Z695⟩,⟨Z823,(R u34 Z2137 34),Z3881,Z823⟩⟩,⟨⟨Z305,Z1285,(R u34 (R u18 Z2560 18) 34),Z4034⟩,⟨(R u107 Z556 107),(R u125 Z1493 125),Z2994,Z4142⟩,⟨(R (R Z748 u31 31) u47 47),(R u40 (R u34 Z1810 34) 40),Z3613,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z903 82),Z2236,Z3918,(R u82 Z903 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u18 Z983 18),Z2275,Z3947⟩,⟨(R Z400 u88 88),Z1370,Z2680,Z4062⟩,⟨Z614,Z1541,(R u127 (R u125 Z3162 125) 127),Z4164⟩,⟨Z789,(R u98 Z1938 98),Z3760,Z789⟩⟩,⟨⟨Z184,(R u18 Z1088 18),Z2349,Z3968⟩,⟨(R u65 Z452 65),Z1413,Z2794,Z4090⟩,⟨Z652,(R (R (R Z1657 u88 88) u95 95) u128 128),Z3337,Z652⟩,⟨Z811,Z2070,Z3860,Z811⟩⟩,⟨⟨(R u65 Z238 65),Z1202,Z2435,Z4000⟩,⟨Z539,Z1441,Z2912,Z4129⟩,⟨Z705,(R u98 Z1737 98),Z3498,Z705⟩,⟨Z828,(R u98 Z2154 98),Z3899,Z828⟩⟩,⟨⟨Z331,(R u82 Z1316 82),(R u98 (R u82 Z2586 82) 98),Z4040⟩,⟨Z565,Z1502,Z3017,Z4146⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1829 98),Z3618,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z912 82),(R u107 Z2250 107),Z3924,(R u82 Z912 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1011 82),(R (R Z2302 u47 47) u61 61),Z3954⟩,⟨(R (R Z405 u88 88) u104 104),(R (R Z1390 u95 95) u123 123),Z2691,Z4066⟩,⟨Z618,Z1551,Z3177,Z618⟩,⟨Z793,(R Z1955 u104 104),Z3765,Z793⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1119 82),Z2359,Z3975⟩,⟨Z486,Z1425,(R u63 (R u55 Z2808 55) 63),(R Z4094 u117 117)⟩,⟨Z658,(R u34 (R u1 Z1669 1) 34),Z3456,Z658⟩,⟨Z815,(R u107 Z2094 107),Z3866,Z815⟩⟩,⟨⟨Z282,Z1248,(R (R (R Z2485 u104 104) u111 111) u128 128),(R Z4008 u117 117)⟩,⟨Z544,Z1452,(R (R Z2934 u59 59) u61 61),Z4134⟩,⟨Z718,(R u107 (R u103 Z1777 103) 107),Z3572,Z718⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z2200 107),Z3905,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u103 Z335 103),(R u82 Z1328 82),(R Z2618 u59 59),(R Z4045 u117 117)⟩,⟨Z594,Z1508,(R (R Z3094 u59 59) u64 64),Z4150⟩,⟨Z777,(R Z1850 u104 104),Z3635,Z777⟩,⟨(R Z940 u23 23),(R u107 Z2255 107),Z3931,(R Z940 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
