import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 11677777966) (lf 155655) (lf 155655)) (lf 1044931881915957384) (lf 1053962173196812426) (lf 136905641238745)) (node (node (lf 112710479126669) (lf 15369715802) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622125) (lf 14564352199) (lf 3162411)) (node (lf 48932092846103) (lf 3691307031) (lf 827491) (lf 3244397)) (node (lf 1288046537603203086) (lf 7084401006900703232156) (lf 9298240007367613317292) (lf 102265050841116))) (node (node (node (lf 4764852231) (lf 131953610063926) (lf 4764852231) (lf 4764852231)) (lf 129204227498123) (lf 5033746447) (lf 139104597409980)) (node (node (lf 96217938927759) (lf 1876070) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849705) (lf 14564368537) (lf 3522875)) (node (lf 32437673615379) (lf 66524816023577) (lf 62129454243913) (lf 3391869)) (node (lf 105563720745112) (lf 811075) (lf 1085498367919587504) (lf 100066161770526))) (node (node (node (lf 92919001391241) (lf 138550948364346) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 131955422757064) (lf 3514795)) (node (node (lf 1543675923) (lf 133056611369066) (lf 1543675923) (lf 1543675923)) (lf 102816619602099) (lf 121510733373595) (lf 3375433)) (node (lf 120407060603019) (lf 102816283967642) (lf 130307900334251) (lf 119856431841296)) (node (lf 1417385) (lf 6912811079) (lf 134156727763122) (lf 12214255651))) (node (node (node (lf 11476770955) (lf 1597536) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417102) (lf 1744981) (lf 3490077)) (node (lf 29139004497941) (lf 4094107701) (lf 1135028616763703452) (lf 3490139)) (node (lf 33537051025421) (lf 106115557187765) (lf 110016382146554406048989228) (lf 10201096216)) (node (lf 819750800968704162) (lf 15638012041) (lf 9150688575524852891828) (lf 16107044899)))) (node (node (node (node (lf 1204359) (lf 136351119769646) (lf 1204359) (lf 1204359)) (lf 32438747488267) (lf 7315496973) (lf 16712007896)) (node (node (lf 1171471) (lf 133055537627226) (lf 1171471) (lf 1171471)) (lf 35737416622097) (lf 14899937490) (lf 3408175)) (node (lf 10330573028832560988168) (lf 12282380454) (lf 1876195) (lf 3375473)) (node (lf 122056462254222) (lf 1581121) (lf 131957436268718) (lf 119857237147676))) (node (node (node (lf 11208302727) (lf 105565599039546) (lf 11208302727) (lf 11208302727)) (lf 129205167022219) (lf 183623408467982) (lf 1958111)) (node (node (lf 783705509597364358) (lf 16241279077) (lf 783705509597364358) (lf 783705509597364358)) (lf 106114751766673) (lf 136903762026649) (lf 3408193)) (node (lf 50031738740763) (lf 11584825526706189451290) (lf 132506789159081) (lf 3539325)) (node (lf 319523) (lf 1859779) (lf 1990771) (lf 13087522846))) (node (node (node (lf 900812294115631238) (lf 12885688384) (lf 900812294115631238) (lf 900812294115631238)) (lf 11611234445) (lf 1728595) (lf 3293453)) (node (node (lf 5570224147) (lf 136355548954736) (lf 5570224147) (lf 5570224147)) (lf 133602810945683) (lf 999920078253801626) (lf 3408207)) (node (lf 102815008776331) (lf 35738222026781) (lf 1071986469458690250) (lf 128652524994576)) (node (lf 1876141) (lf 109964519030918) (lf 68727597867123) (lf 12885426211))) (node (node (node (lf 13624270987) (lf 15704342595) (lf 13624270987) (lf 13624270987)) (lf 131403519221931) (lf 5973385237) (lf 3473695)) (node (lf 810733705035423890) (lf 12685058227) (lf 14967070879) (lf 3408225)) (node (lf 12684861595) (lf 103916399665309) (lf 132507057873101) (lf 10201374744)) (node (lf 1384489) (lf 58829979623499) (lf 991335) (lf 16643981347)))) (node (node (node (node (lf 1335435) (lf 12214362166) (lf 1335435) (lf 1335435)) (lf 90067113590792198824411146) (lf 13758980237) (lf 208915598835772)) (node (node (lf 3154255887) (lf 1876064) (lf 3154255887) (lf 3154255887)) (lf 35737416572945) (lf 1777753) (lf 3162419)) (node (lf 17044376608787) (lf 35737953558569) (lf 7047274595) (lf 3506545)) (node (lf 10671562897) (lf 175926223011888) (lf 1657386792527724592) (lf 128653330300956))) (node (node (node (lf 13356032135) (lf 12483035194) (lf 13356032135) (lf 13356032135)) (lf 8633913990596238000266) (lf 7583965257) (lf 3195139)) (node (node (lf 1187857) (lf 16912449637) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 190221619183690) (lf 3547567)) (node (lf 85232590957988797898440714) (lf 1414162721943142426) (lf 1117020815994978472) (lf 86871082516496)) (node (lf 1400995) (lf 1679561) (lf 7718199347) (lf 15369224222))) (node (node (node (lf 1006739467) (lf 128655746220096) (lf 1006739467) (lf 1006739467)) (lf 15906250925) (lf 14698586323) (lf 3277077)) (node (node (lf 10403094675) (lf 138555109113976) (lf 10403094675) (lf 10403094675)) (lf 133603213598867) (lf 121510733455517) (lf 3162451)) (node (lf 120409073868939) (lf 68723570860061) (lf 1071985919098699946) (lf 138548129792016)) (node (lf 56628003282983) (lf 99135754527527676485877768) (lf 136905641320661) (lf 14630469667))) (node (node (node (lf 7453250302387237781643) (lf 16241279043) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 131403384971431) (lf 16443416787) (lf 3195173)) (node (lf 17044108140563) (lf 16443220149) (lf 23623114840) (lf 3539297)) (node (lf 12684861581) (lf 139100906021021) (lf 130307900154029) (lf 131951596797976)) (node (lf 3825606697) (lf 99740291233316286277107722) (lf 843831) (lf 100067235512366)))) (node (node (node (node (lf 873787397950750854) (lf 12214640694) (lf 873787397950750854) (lf 873787397950750854)) (lf 96218878664843) (lf 15906611405) (lf 139104664527037)) (node (node (lf 87420906365067) (lf 16241279072) (lf 87420906365067) (lf 87420906365067)) (lf 97318524526737) (lf 53332287234073) (lf 3359035)) (node (lf 32437539397651) (lf 35737953542169) (lf 6913024039) (lf 3252619)) (node (lf 12953297049) (lf 1597507) (lf 132507192074417) (lf 138548935098396))) (node (node (node (lf 84122371432583) (lf 128655343566906) (lf 84122371432583) (lf 84122371432583)) (lf 7315234859) (lf 62128917192781) (lf 3326211)) (node (node (lf 14026940559) (lf 16241279078) (lf 14026940559) (lf 14026940559)) (lf 8855234388183685070992) (lf 1558295504352788506) (lf 3342661)) (node (lf 120407194837147) (lf 102816351084699) (lf 1630362445917470762) (lf 102264245534736)) (node (lf 10773348927599370633250) (lf 1876173) (lf 134706483585203) (lf 133051511095326))) (node (node (node (lf 5033287691) (lf 138551351017536) (lf 5033287691) (lf 5033287691)) (lf 1433647) (lf 14698569875) (lf 3522841)) (node (lf 14161436819) (lf 3825639475) (lf 139103053717661) (lf 3277145)) (node (lf 8043618172539944263818) (lf 68723839311917) (lf 68726792478765) (lf 10939990040)) (node (lf 100617059377319) (lf 14564335817) (lf 139104933028053) (lf 835619))) (node (node (node (lf 86321394720907) (lf 16912449603) (lf 86321394720907) (lf 86321394720907)) (lf 1071953480082866318) (lf 16443482325) (lf 3326245)) (node (lf 30238650327047) (lf 31339772698647) (lf 1859683) (lf 3391851)) (node (lf 17044242358287) (lf 139101174472877) (lf 139104127393965) (lf 86871887822876)) (node (lf 15637749927) (lf 129207314768011) (lf 8121032793) (lf 13087653934))))) (node (node (node (node (node (lf 155659) (lf 128654538260526) (lf 155659) (lf 155659)) (lf 1400875) (lf 1679437) (lf 136905574121688)) (node (node (lf 112711552966797) (lf 14630568026) (lf 112711552966797) (lf 112711552966797)) (lf 26941189365777) (lf 14967054535) (lf 3244331)) (node (lf 31337759285257) (lf 12282380454) (lf 860261) (lf 3309933)) (node (lf 10671579279) (lf 9298023808194401697964) (lf 16175194347) (lf 105563585773596))) (node (node (node (lf 2617434119) (lf 133053121708086) (lf 2617434119) (lf 2617434119)) (lf 102816082649227) (lf 183623811153990) (lf 139104597278908)) (node (node (lf 96217938911371) (lf 15705350250) (lf 96217938911371) (lf 96217938911371)) (lf 106114751783057) (lf 16711885001) (lf 3277117)) (node (lf 50029859659795) (lf 94300641405253634983526424) (lf 108807751456828358694338600) (lf 3416479)) (node (lf 105563720745104) (lf 1630403) (lf 1085498367919390896) (lf 102265185058846))) (node (node (node (lf 110511187435657) (lf 12885450816) (lf 110511187435657) (lf 110511187435657)) (lf 7315234829) (lf 114912656949392) (lf 3547567)) (node (node (lf 5570207763) (lf 136355146301546) (lf 5570207763) (lf 5570207763)) (lf 100617462112403) (lf 122610245001371) (lf 3162443)) (node (lf 120409073885339) (lf 1548349) (lf 130307900137643) (lf 9664462864)) (node (lf 1482921) (lf 6912794631) (lf 1099011914909499570) (lf 12215148598))) (node (node (node (lf 13624254603) (lf 1876163) (lf 13624254603) (lf 13624254603)) (lf 1360113478899384334) (lf 5973385299) (lf 3522845)) (node (lf 46731190542357) (lf 3825639445) (lf 1135028616763637916) (lf 3539291)) (node (lf 1279055281468424212) (lf 106115557187757) (lf 110016824868412175078228012) (lf 13087473688)) (node (lf 783718705347707014) (lf 8560262142083443769480) (lf 9298262528114529304756) (lf 16107462768)))) (node (node (node (node (lf 1335431) (lf 138550143057966) (lf 1335431) (lf 1335431)) (lf 58827831894059) (lf 14027432139) (lf 2072701)) (node (node (lf 1140973575) (lf 136354072559706) (lf 1140973575) (lf 1140973575)) (lf 62126769446959) (lf 14497235142) (lf 3457327)) (node (lf 14563877013) (lf 1499302) (lf 1908965) (lf 3408241)) (node (lf 10671595673) (lf 35738222010417) (lf 1974385) (lf 10469769244))) (node (node (node (lf 13355786375) (lf 12482797626) (lf 13355786375) (lf 13355786375)) (lf 6862972516324592599178) (lf 1712209) (lf 1949918)) (node (node (lf 783713206245908618) (lf 16242221170) (lf 783713206245908618) (lf 783713206245908618)) (lf 132504104607917) (lf 136903761928345) (lf 3473729)) (node (lf 50031738707987) (lf 1414163272303001642) (lf 136904835670185) (lf 3383707)) (node (lf 352291) (lf 11953940565911115726914) (lf 7852679251) (lf 119857371365406))) (node (node (node (lf 900812294652502150) (lf 12885729344) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218155) (lf 63228026200147) (lf 3326221)) (node (node (lf 3422773267) (lf 138554572243056) (lf 3422773267) (lf 3422773267)) (lf 102816619585683) (lf 990912328639266970) (lf 3457359)) (node (lf 120407194820747) (lf 68723839311931) (lf 1071986469458690218) (lf 131951059927056)) (node (lf 1876149) (lf 1646665) (lf 68727597867061) (lf 12886237248))) (node (node (node (lf 11476885643) (lf 15705071722) (lf 11476885643) (lf 11476885643)) (lf 97318524477583) (lf 7852433429) (lf 3490079)) (node (lf 954862087250813074) (lf 12148170901) (lf 1826975) (lf 3473761)) (node (lf 14832345243) (lf 139100906021045) (lf 132507057873069) (lf 15369175064)) (node (lf 3288670247) (lf 7181393995) (lf 991287) (lf 16644333688)))) (node (node (node (node (lf 1597579) (lf 13087719478) (lf 1597579) (lf 1597579)) (lf 90068884478223274941366282) (lf 14832771277) (lf 208915598770236)) (node (node (lf 2080497675) (lf 835680) (lf 2080497675) (lf 2080497675)) (lf 62126769446953) (lf 66526963769429) (lf 3309875)) (node (lf 17044376608779) (lf 35737953558553) (lf 7047274567) (lf 3539313)) (node (lf 12953313433) (lf 175926222979120) (lf 1657386792259289136) (lf 131951865233436))) (node (node (node (lf 891803995215036551) (lf 12483076154) (lf 891803995215036551) (lf 891803995215036551)) (lf 1417261) (lf 7584096337) (lf 3227907)) (node (node (lf 44533509398541) (lf 16913309820) (lf 44533509398541) (lf 44533509398541)) (lf 132503030800529) (lf 1558295504352788506) (lf 3178821)) (node (lf 87421711769747) (lf 103916399648939) (lf 1925227) (lf 10939924496)) (node (lf 1466531) (lf 1745097) (lf 63228563054643) (lf 10604036126))) (node (node (node (lf 2885787659) (lf 131954281152576) (lf 2885787659) (lf 2885787659)) (lf 12684992653) (lf 16309199059) (lf 3162391)) (node (lf 12013707411) (lf 6863008549520194945170) (lf 139103053766861) (lf 3277139)) (node (lf 6862900449933387776138) (lf 35738221977629) (lf 1941613) (lf 85772107743256)) (node (lf 56628540203047) (lf 14027399367) (lf 136905641320629) (lf 14631067738))) (node (node (node (lf 15944059559947) (lf 16241942642) (lf 15944059559947) (lf 15944059559947)) (lf 131403384938639) (lf 14832836821) (lf 3227941)) (node (lf 17044108140551) (lf 1098981675319574676) (lf 23623114832) (lf 3178857)) (node (lf 14832607389) (lf 106115557138589) (lf 139104396091597) (lf 133051108442136)) (node (lf 7046897705) (lf 129207314784459) (lf 2039929) (lf 102266258800686)))) (node (node (node (node (lf 1105927) (lf 15369420854) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 14832738445) (lf 139104664395965)) (node (node (lf 96216999387275) (lf 16643981408) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849709) (lf 66526963769369) (lf 3391803)) (node (lf 50029725442067) (lf 66524816023605) (lf 6912794663) (lf 3187075)) (node (lf 12953297041) (lf 581699) (lf 132507057856689) (lf 10603487262))) (node (node (node (lf 92918464454791) (lf 131953878499386) (lf 92918464454791) (lf 92918464454791)) (lf 4094042157) (lf 62128917192721) (lf 3350935)) (node (node (lf 11879456905) (lf 16643981414) (lf 11879456905) (lf 11879456905)) (lf 1466419) (lf 122610379350219) (lf 3162439)) (node (lf 102814874558611) (lf 103366643826858) (lf 1630362445917274154) (lf 105562780467216)) (node (lf 1384611) (lf 1876181) (lf 133605898215603) (lf 136350046027806))) (node (node (node (lf 2885902347) (lf 14630469699) (lf 2885902347) (lf 2885902347)) (lf 26941189349391) (lf 16309182611) (lf 3244315)) (node (lf 945853788618653843) (lf 4094074931) (lf 139103053652125) (lf 3359067)) (node (lf 8043618171440365453450) (lf 68723839311901) (lf 68727060930637) (lf 100065759117336)) (node (lf 96218610196615) (lf 15638077641) (lf 139104933028021) (lf 1335398))) (node (node (node (lf 95117487743115) (lf 16913031292) (lf 95117487743115) (lf 95117487743115)) (lf 1071953480082833550) (lf 16443416725) (lf 3162407)) (node (lf 10256632912558071889926) (lf 3825655847) (lf 63229100089443) (lf 3457387)) (node (lf 157232243359766) (lf 139101174472861) (lf 9298240007368016167084) (lf 10469269532)) (node (lf 11879653513) (lf 1053962173263995074) (lf 8121032761) (lf 119858445107246))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953073193006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026571307) (lf 7315529805) (lf 16712106216)) (node (node (lf 774704907479523466) (lf 128657491050586) (lf 774704907479523466) (lf 774704907479523466)) (lf 35737416622121) (lf 14967005383) (lf 3309867)) (node (lf 48932092846101) (lf 12282380454) (lf 893029) (lf 3342701)) (node (lf 14966579355) (lf 9298010295745849426076) (lf 16175194287) (lf 10469531676))) (node (node (node (lf 4764917767) (lf 136351656640566) (lf 4764917767) (lf 4764917767)) (lf 129205167055019) (lf 183623811153934) (lf 139104060407996)) (node (node (lf 96217938911367) (lf 16107044965) (lf 96217938911367) (lf 96217938911367)) (lf 132504104607919) (lf 14564270233) (lf 3350935)) (node (lf 32437673615371) (lf 1531963) (lf 136905372803273) (lf 3473789)) (node (lf 105563720712336) (lf 1663171) (lf 1085498367650955440) (lf 105563719991326))) (node (node (node (lf 110512261177481) (lf 13087801408) (lf 110512261177481) (lf 110512261177481)) (lf 11879686315) (lf 131955422757008) (lf 3383707)) (node (node (lf 1812127763) (lf 138554169589866) (lf 1812127763) (lf 1812127763)) (lf 133602945179827) (lf 999920078253867210) (lf 3342667)) (node (lf 102815008776339) (lf 35738222026805) (lf 131407411962059) (lf 15369109520)) (node (lf 1876137) (lf 12027736542807803314182) (lf 133605831098546) (lf 12482723875))) (node (node (node (lf 10403045515) (lf 835651) (lf 10403045515) (lf 10403045515)) (lf 1360112928808026126) (lf 7852433491) (lf 3359007)) (node (lf 10182981059645284720658) (lf 7852204085) (lf 1135028616360984732) (lf 3318163)) (node (lf 1279055281468424204) (lf 106115557187741) (lf 110016824881924623227781164) (lf 119856968712216)) (node (lf 819747502366670982) (lf 1663051) (lf 9298276040562678857908) (lf 16241279011)))) (node (node (node (node (lf 1597575) (lf 102266795671606) (lf 1597575) (lf 1597575)) (lf 58827026554891) (lf 14832738507) (lf 208915598835820)) (node (node (lf 25840603766799) (lf 138553095848026) (lf 25840603766799) (lf 25840603766799)) (lf 62125695688721) (lf 14899937478) (lf 3506479)) (node (lf 118757524668552) (lf 12282380454) (lf 1941733) (lf 3457393)) (node (lf 10671595665) (lf 1441187618913452080) (lf 1657386792527921232) (lf 10469810204))) (node (node (node (lf 11208351879) (lf 13087752250) (lf 11208351879) (lf 11208351879)) (lf 8633913991695816810658) (lf 6510223437) (lf 3162371)) (node (node (lf 783713206245908614) (lf 16643981413) (lf 783713206245908614) (lf 783713206245908614)) (lf 132503030833297) (lf 1117012018828214424) (lf 3506497)) (node (lf 50031738707979) (lf 1414163272303001626) (lf 1117024664621449384) (lf 83572547584016)) (node (lf 417827) (lf 1679555) (lf 64329148424243) (lf 10603986974))) (node (node (node (lf 900812294652559497) (lf 15369502784) (lf 900812294652559497) (lf 900812294652559497)) (lf 12685025453) (lf 63228026183699) (lf 3375377)) (node (node (lf 5570256915) (lf 136355683172466) (lf 5570256915) (lf 5570256915)) (lf 133603213631667) (lf 999919527894007962) (lf 3490127)) (node (lf 120409073901723) (lf 68723570860085) (lf 1071986469458493610) (lf 133050571571216)) (node (lf 1026919682631073954) (lf 5973352521) (lf 112434528969722038816768052) (lf 1335363))) (node (node (node (lf 13624369291) (lf 16107044931) (lf 13624369291) (lf 13624369291)) (lf 131403519221927) (lf 14564368595) (lf 3522847)) (node (lf 954862087519248530) (lf 16443154611) (lf 193520556769360) (lf 3490145)) (node (lf 121508719730843) (lf 103916399599773) (lf 139104127639757) (lf 10201382936)) (node (lf 3825541159) (lf 6107521035) (lf 942183) (lf 16912449571)))) (node (node (node (node (lf 1335443) (lf 119858981978166) (lf 1335443) (lf 1335443)) (lf 90068884532266470469812234) (lf 15906513101) (lf 1711436585663037500)) (node (node (lf 2080497671) (lf 15704342624) (lf 2080497671) (lf 2080497671)) (lf 62126769446929) (lf 53332287332377) (lf 3326259)) (node (lf 32437673631771) (lf 66524816023607) (lf 7047274535) (lf 3309941)) (node (lf 12953313425) (lf 12953559217) (lf 132507192107185) (lf 133051376877596))) (node (node (node (lf 13745036271623) (lf 15369453626) (lf 13745036271623) (lf 13745036271623)) (lf 3288703019) (lf 6510223377) (lf 3260675)) (node (node (lf 10035389090457605750796) (lf 15704342630) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132504104607889) (lf 190221619183642) (lf 3260741)) (node (lf 87421711769739) (lf 103916399648923) (lf 59930564976683) (lf 95667175669776)) (node (lf 1859747) (lf 1876169) (lf 134706483716307) (lf 128653464518686))) (node (node (node (lf 1812062219) (lf 133053792796736) (lf 1812062219) (lf 1812062219)) (lf 15906349229) (lf 133605361361107) (lf 3211543)) (node (lf 12013756563) (lf 8929043885775664726162) (lf 121510733389981) (lf 3342675)) (node (lf 8043492070650799079562) (lf 68723839311925) (lf 68727060930667) (lf 86871619387416)) (node (lf 56628003266567) (lf 14564270279) (lf 139104664576213) (lf 786467))) (node (node (node (lf 24740957921293) (lf 16643981379) (lf 24740957921293) (lf 24740957921293)) (lf 792729753094504590) (lf 16443449557) (lf 3260709)) (node (lf 30238650343447) (lf 1499191) (lf 193520556769360) (lf 3342697)) (node (lf 8117414155484147122316) (lf 139101174472885) (lf 139104396091565) (lf 136349643374616)) (node (lf 11879653543) (lf 120410282221707) (lf 8121131097) (lf 105564793733166)))) (node (node (node (node (lf 1543626759) (lf 12214648886) (lf 1543626759) (lf 1543626759)) (lf 102815948431499) (lf 15906480269) (lf 139104127525053)) (node (node (lf 87420906365063) (lf 16912449632) (lf 87420906365063) (lf 87420906365063)) (lf 106114751783081) (lf 12691900403601361141784) (lf 3473723)) (node (lf 32437539397643) (lf 35737953443865) (lf 1908841) (lf 3219847)) (node (lf 12953264273) (lf 614467) (lf 132506789224625) (lf 10940039198))) (node (node (node (lf 110511187370119) (lf 133053390143546) (lf 110511187370119) (lf 110511187370119)) (lf 3288702989) (lf 132505178579089) (lf 3416479)) (node (node (lf 14026940553) (lf 16912449638) (lf 14026940553) (lf 14026940553)) (lf 32439284441139) (lf 121510733439179) (lf 3211591)) (node (lf 120407060603027) (lf 103366643826842) (lf 1630361895557480490) (lf 9664225296)) (node (lf 1417379) (lf 1026937276964864194) (lf 134156727894226) (lf 138549069316126))) (node (node (node (lf 5033385995) (lf 14631329882) (lf 5033385995) (lf 5033385995)) (lf 11142049619144025096206) (lf 133605361344659) (lf 3375389)) (node (lf 1220629) (lf 3557187605) (lf 1135028616763703500) (lf 3391835)) (node (lf 8043618172539877081226) (lf 68723570810909) (lf 68727060930605) (lf 102264782405656)) (node (lf 100616656707719) (lf 15638143177) (lf 139104664330421) (lf 15704342563))) (node (node (node (lf 112710479093899) (lf 14630518874) (lf 112710479093899) (lf 112710479093899)) (lf 1071952929991475342) (lf 9003002018649834406036) (lf 3211559)) (node (lf 1253401) (lf 3825655831) (lf 1053967672365564066) (lf 3506539)) (node (lf 157232243359758) (lf 139100905971869) (lf 8855504637150434525356) (lf 10940022812)) (node (lf 15637815465) (lf 981896882577490058) (lf 8120901689) (lf 11677728814))))) (node (node (node (node (node (lf 1138823) (lf 133052584837166) (lf 1138823) (lf 1138823)) (lf 58827831877675) (lf 5436448781) (lf 16712106200)) (node (node (lf 918828892453732493) (lf 131956025983066) (lf 918828892453732493) (lf 918828892453732493)) (lf 26941189333009) (lf 122060287918278) (lf 3359023)) (node (lf 10330573028832560988180) (lf 1499314) (lf 958565) (lf 3285391)) (node (lf 14966579343) (lf 9298023808193998979228) (lf 16040943791) (lf 13087506460))) (node (node (node (lf 9597689991) (lf 138550679928886) (lf 9597689991) (lf 9597689991)) (lf 129204361715851) (lf 183623811121166) (lf 1139544861982818492)) (node (node (lf 711647915559436422) (lf 16108003440) (lf 711647915559436422) (lf 711647915559436422)) (lf 132503030849681) (lf 16711884953) (lf 3375425)) (node (lf 50029859659787) (lf 33539064422427) (lf 136905372803241) (lf 3506557)) (node (lf 105563586494608) (lf 1728707) (lf 1085497268139327664) (lf 10603749406))) (node (node (node (lf 900803498022609030) (lf 119859653066816) (lf 900803498022609030) (lf 900803498022609030)) (lf 12684992683) (lf 131955422724240) (lf 3244301)) (node (node (lf 3422740499) (lf 133057014022256) (lf 3422740499) (lf 3422740499)) (lf 133603213615283) (lf 999920078253867162) (lf 3359055)) (node (lf 120407194820755) (lf 35738222026797) (lf 131407411962027) (lf 9664512016)) (node (lf 1482925) (lf 13490512007) (lf 2007157) (lf 12483584058))) (node (node (node (lf 11476787339) (lf 1597542) (lf 11476787339) (lf 11476787339)) (lf 97318524510375) (lf 7852466261) (lf 3408159)) (node (lf 117108525703317) (lf 7852236853) (lf 1827035) (lf 3375457)) (node (lf 10537361557) (lf 139101174472891) (lf 139104396091627) (lf 10201333784)) (node (lf 819750800901554310) (lf 6107537483) (lf 991347) (lf 16241680498)))) (node (node (node (node (lf 1204363) (lf 105565330604086) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 15906480331) (lf 1711436585663037500)) (node (node (lf 2080514063) (lf 827488) (lf 2080514063) (lf 2080514063)) (lf 62126769446957) (lf 14899888326) (lf 3522863)) (node (lf 1269787) (lf 35737953558581) (lf 2007269) (lf 3482023)) (node (lf 12953313437) (lf 175926223011896) (lf 1657386792527921200) (lf 10469818396))) (node (node (node (lf 13355835527) (lf 119859250413626) (lf 13355835527) (lf 13355835527)) (lf 8633859947400709554314) (lf 6510223433) (lf 3187075)) (node (node (lf 783713206178758790) (lf 16644874360) (lf 783713206178758790) (lf 783713206178758790)) (lf 106114751733905) (lf 1794139) (lf 3522881)) (node (lf 85231410240267290920763402) (lf 1414163272302936090) (lf 1080992018976014504) (lf 85771570872336)) (node (lf 1368227) (lf 1745091) (lf 7718330451) (lf 10604027934))) (node (node (node (lf 1138699) (lf 12885737536) (lf 1138699) (lf 1138699)) (lf 11879686285) (lf 12470512450370236071954) (lf 3490065)) (node (node (lf 5570453523) (lf 138554706460786) (lf 5570453523) (lf 5570453523)) (lf 133602945163411) (lf 139103053766869) (lf 3539279)) (node (lf 120409073868947) (lf 68723570860077) (lf 1062978719843958954) (lf 136349106503696)) (node (lf 1368103) (lf 7047159881) (lf 139104933028083) (lf 1597603))) (node (node (node (lf 13624500363) (lf 16107724912) (lf 13624500363) (lf 13624500363)) (lf 96218744414351) (lf 14832804051) (lf 3178789)) (node (lf 954862087519273109) (lf 12685058197) (lf 193520556769360) (lf 3514795)) (node (lf 12684861589) (lf 139100906021037) (lf 139104127639725) (lf 128653061865496)) (node (lf 7046766631) (lf 58829979607051) (lf 942135) (lf 16912769148)))) (node (node (node (node (lf 1597587) (lf 12214599734) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 14027432077) (lf 139104664527069)) (node (node (lf 3154370575) (lf 16107044960) (lf 3154370575) (lf 3154370575)) (lf 106114751783085) (lf 66526963769417) (lf 3211577)) (node (lf 50029859676187) (lf 66524279136281) (lf 6913024071) (lf 3342709)) (node (lf 10537345169) (lf 12953551024) (lf 132507192074449) (lf 136349911810076))) (node (node (node (lf 40133852274697) (lf 12483084346) (lf 40133852274697) (lf 40133852274697)) (lf 4094009387) (lf 7583965201) (lf 3293443)) (node (node (lf 10035389090457605750792) (lf 16107044966) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 7084346957107568115856) (lf 190221619118106) (lf 3293509)) (node (lf 102815008792731) (lf 103916399583387) (lf 1630362445917470794) (lf 100065222246416)) (node (lf 434221) (lf 1745101) (lf 134706483716275) (lf 131951999451166))) (node (node (node (lf 2885804043) (lf 136352327729216) (lf 2885804043) (lf 2885804043)) (lf 15906218125) (lf 16309248211) (lf 3277079)) (node (lf 14161240211) (lf 8929061900174174208146) (lf 139103053766813) (lf 3178841)) (node (lf 8043618172539944263826) (lf 35738221912093) (lf 68726792478797) (lf 10200834072)) (node (lf 88859811120682653817520134) (lf 15638012103) (lf 139104664576181) (lf 1335392))) (node (node (node (lf 9887797121270329483274) (lf 16644595832) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1071953480082866342) (lf 14564368533) (lf 3309861)) (node (lf 30238650327059) (lf 3825655859) (lf 193520556769360) (lf 3359083)) (node (lf 1302559) (lf 106115557073053) (lf 132507057627309) (lf 138548666662936)) (node (lf 11342766217) (lf 129206375243915) (lf 8121131065) (lf 11677491246)))) (node (node (node (node (lf 2617368583) (lf 128655075131446) (lf 2617368583) (lf 2617368583)) (lf 129205167038635) (lf 8707854109071898132620) (lf 139104597410012)) (node (node (lf 96216999387271) (lf 835685) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 16711885013) (lf 3506491)) (node (lf 50031738724379) (lf 66524816023593) (lf 66528037642343) (lf 3375485)) (node (lf 86871888822416) (lf 680003) (lf 1085498367919587536) (lf 95668115193886))) (node (node (node (lf 110512261111943) (lf 136351925076026) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 132505178546321) (lf 3482023)) (node (node (lf 7674638247921714299016) (lf 131957099724906) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 92487031301390908245950482) (lf 121510733439131) (lf 3342663)) (node (lf 102814874558603) (lf 103366643761306) (lf 131407546245347) (lf 13087408144)) (node (lf 1482915) (lf 1630279) (lf 134156727894194) (lf 11678277678))) (node (node (node (lf 10403029131) (lf 786499) (lf 10403029131) (lf 10403029131)) (lf 1360113478899417126) (lf 8929206032956583854226) (lf 3391773)) (node (lf 15944596496403) (lf 7852171315) (lf 995415378645057692) (lf 3473755)) (node (lf 1286173) (lf 95509714816837451367415836) (lf 68726792233005) (lf 105563317338136)) (node (lf 100617059360903) (lf 14564270217) (lf 9298276040563618513076) (lf 15704809578))) (node (node (node (lf 95118293082253) (lf 14630559834) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 14967054547) (lf 3326247)) (node (lf 48929945346069) (lf 3691405335) (lf 1089996469384528034) (lf 3178861)) (node (lf 157232243326990) (lf 139100905906333) (lf 9298226494919463764140) (lf 100066027552796)) (node (lf 15637749897) (lf 1053954476615417994) (lf 66527500640313) (lf 15369355310))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ff2469c457090d 0x158a46ac743051a 0xa543fa45638a0a 0xa2c39d47f5851a) (w 0x108a3fac7f50e6a 0x232444d88d78866 0x236e2f488b691b3 0xf641de48dd9192)) (q (w 0x23862f8882491bf 0x1a9c471c72b0cc9 0x224c28f889a91cb 0x23a624d876c91cf) (w 0xe42475c72b0d4d 0x126c3b848ed91ca 0x5ea477c8c9112e 0x17a43b648f18252))) (q (q (w 0x224c2f4889a91e7 0x23de32186ae91eb 0x23a444948f98726 0x190435648e99176) (w 0xcf247dc66b0726 0x4a441848fd821e 0x24061ec84ac91ff 0x1a1a252c4a50779)) (q (w 0x238c37349038e56 0x13d4483c17f120b 0x23862f488e09213 0x2072485c5e90f75) (w 0x238647088bb0bd6 0x1a62486c90509e9 0x243e37386998e56 0x244645b843b0e8d)))) (q (q (q (w 0x6e435b86e50ced 0x224a48ac3ab1227 0x23ac34349178bd2 0xe941d4854891d7) (w 0x230c2f488b49233 0x247622b84c49237 0x1c2248fc40b11bd 0x107c1de49218e56)) (q (w 0x19b6321866c9247 0x1bbc327492582fa 0x249e112827c8c9f 0x43c494c203067d) (w 0x1994343817d04c2 0x77c185492b8c8a 0x24be4818708925b 0x19a2498c28b0725))) (q (q (w 0x20fa499c68b0e1e 0xc3249ac8370bd2 0x10ec27a4937839e 0x24ee2f4884e9273) (w 0x4a40be493d90ae 0x25061058260927f 0xe4c27a85ff0b25 0x17fe35386e70e12)) (q (w 0x250e0d982d10031 0x1a424a2c5e91105 0x6e415f866f0e36 0x251e014804a8d23) (w 0x25261e983d90919 0xf224a5c03103c5 0x1a42a6494d87a6 0xa6c2b5894f84f2))))) (q (q (q (q (w 0x24cc0be49518436 0x25561a188fc92a7 0x1a9c334838f02fa 0x1a1c34586450c7e) (w 0x255e07a817e8d0f 0xcac4acc6990d4d 0x21224adc34b071e 0x159c2cf495d8332)) (q (w 0x18fc345826292bf 0x258e0bf866912c3 0x17024b2c4a70c11 0x159c2a449678b9e) (w 0xe44472817e92d3 0x21641b2884092d7 0xdec1b8882892db 0x1c8c374496d92da))) (q (q (w 0x25c6279896f8e42 0x1ab44b9c6ef0dd9 0xe444bbc4f312eb 0x1b2e38786ca92f3) (w 0x1a34366c6ef0d99 0x25f6131842712f7 0x1aa24bfc90509e5 0xe424c0c7210e46)) (q (w 0x260e37686410d5a 0x1b9c4c2c72b0db5 0x2626320869e930f 0x199c4c5c7230d35) (w 0x26264c486e0931b 0x1f4e42e87d30031 0x624c7c9850e3d 0x6243dc7ef10f6)))) (q (q (q (w 0x623e5c8450f96 0x623ebc7d710c2 0x19d23e3c82d0f8e 0x3940dc86510e0e) (w 0x128625084a481cb 0x1aaa252c63f0d15 0xe04310465192c2 0x7240e5850d0a1e)) (q (w 0x56400781568d17 0x4c00b815282af 0xe941d384c482b3 0x264615d832c92c3) (w 0x264e286850f0c3d 0x1c4a332c9210cc9 0x1abe35785930c86 0x1f0e40987c30031))) (q (q (w 0x9e2347c6430d1d 0x134c1de49218432 0x265e3918720932b 0x181a320c6410cd5) (w 0x7e40e6466b894e 0x212418a889a9333 0x1c74338499b902e 0xeaa4cec1b90d2e)) (q (w 0x143c310499f8d66 0x1fbc0e649a18a1a 0x17ac3dd47ef9166 0x18ec33c49a38f42) (w 0xb8c489463b8372 0x19413e46798756 0x26962e786069227 0x182428785d31331)))))) (q (q (q (q (q (w 0xcea4ccc1af0c0e 0x1b9a4d3c33d00d6 0x26ae13189a99206 0x26b60d781b30619) (w 0x5244d7c0a30311 0xe8c1d3848e9363 0x191436384269367 0x26de112854c936b)) (q (w 0x13cc4dac9b50dcd 0x203c2f588569373 0x205c2f5889a9377 0x26fe1528396937b) (w 0x16fa27bc96f09ed 0x19441c849c18b9e 0x1b1e39586c69387 0x1c8c36e49c58dce))) (q (q (w 0x27263658668938f 0x55c03849cb884e 0xd2c1a48798939b 0x20dc1a4878e939f) (w 0x1e541a4883c93a3 0x23ee47d817e93a7 0xcfa4cec99d0645 0x244e31482231226)) (q (w 0x27563df87f90031 0x26b64d989ad0031 0x21f24ebc2eb01d9 0x16f24ecc78b022e) (w 0x9e24edc5090a1e 0x6bc0f149dd8446 0x16841ed853083c7 0x4543c749df8b46)))) (q (q (q (w 0xcea4f0c8370f66 0x18124f1c3610582 0xc1a4f2c50b0a1e 0xf742d249e78596) (w 0x18fc38649e987b2 0x15324f6c59313d7 0x16024f7c24704aa 0x1bda4f8c50d082a)) (q (w 0x82c19749f38e56 0xa241c949f586a2 0x27e64c0838e93ef 0x27ee40a81d31105) (w 0x18b24fec50d0afd 0x1433789ff8e36 0x8141068a018372 0x280e13f85a2840b))) (q (q (w 0xe42502c20b04c9 0xc0a475c26111d6 0x18b400243038576 0x1bdc29d462d8c5e) (w 0x1bde4cb870a8c5f 0x8c2317c6450c5d 0x1c8c3444a07848a 0xc543ba4a098d36)) (q (w 0x25641974a0b8626 0x7860d781e092b3 0xac4506c385072d 0x28460e081c3141f) (w 0x284e41f820b1011 0x184a321c6430d41 0xd4430846a18aa6 0x6d428484fe942b))))) (q (q (q (q (w 0x285e34c871e89ff 0x2866035806d0aa1 0x16842d183db0885 0x19c03485509437) (w 0x287e18a8392943b 0x1aaa510c5670a95 0x11e426f463f8c7e 0x18fe31f870c9447)) (q (w 0x159c30f4a258726 0x28a60448260944f 0x1bea267c4cf1329 0x93413c49958e1e) (w 0x82c29d4a2b848e 0x1be639186f8945b 0x18f41a1869b065d 0x1a6e321832a8c7b))) (q (q (w 0x1892497c92f04c1 0xe9c2664a2f88f2 0x1c6c3684a31874a 0x1c6c36146d18d66) (w 0x28ce2d288528d87 0xa2c40282890e95 0x15543094a3584b2 0xc5e18b8856946f)) (q (w 0x164251cc4570999 0xd443c14a3b8aaa 0x28fe018848e947b 0x14c2520c4730779) (w 0x290e2cf85a303fa 0x180a501c5531405 0x1822522c51d0b8e 0x1d6400c4a478a3a)))) (q (q (q (w 0x1c7c30947598ec6 0x27fc35946458c8a 0xd4359c3ab000a 0x42407180df006e) (w 0x161c27e4037820e 0x186c17885e4820f 0x6ee0dd80188213 0xd024ffc2cd0619)) (q (w 0xd8c19f4a49859a 0x293623a861e9497 0x13f2527c6430659 0x1141de44fd8a12) (w 0x260c2784045838a 0x13841db84e29307 0x138e377871089c3 0x1322528c4570911))) (q (q (w 0x16f2529c4d307e6 0x128c3014a5588f2 0xf542444a578a56 0x106c05f4a59891e) (w 0xa8c13c4a5b8826 0x1024121891494bb 0x184c18d831f08d6 0xe3c0b181650c22)) (q (w 0x297e353865d0e3e 0x5ec482c90509e1 0x133420684c694c3 0x299616685c494c7) (w 0x199a533c2c3060d 0x26340be4a698e46 0xf9c1f686b294d7 0xd6c08b8a5e94db))))))) (q (q (q (q (q (q (w 0x29be4c6832e94bf 0xffa538c2550c3d 0x29ce26384c500da 0x15fa53ac35b071d) (w 0x191436d457f8832 0xac42d046458962 0x10944e284ec94ef 0x14de2aa853694f3)) (q (w 0x23c4534ca690db9 0x12da53dc129096e 0x15fa53ec3eb022e 0x15fe2d2859f04a2) (w 0x12c437d870f0dbd 0xef237dc3eb0a7a 0x29fe4f485a10aee 0x2a0617682f10675))) (q (q (w 0x10d4486c90d02f9 0x4540bd4a83811e 0x2a1e4c384f0950b 0x15b42a44a89896a) (w 0x138e27186ec9517 0x108a376c2cd0b7d 0x2002546c4f5138a 0x181a547c7f10be2)) (q (w 0x1632548c5d1093e 0x8a45244a938866 0x20242f48800952b 0x13d254cca91152f) (w 0x126c2784a9b885e 0x2a7e0fa81e2953b 0x13c2550c5e91011 0x1c843918aa38dd2)))) (q (q (q (w 0xc2a553c60d154b 0x138c2c64aa983ba 0x1ae41d54aab89e2 0x2ab64c086128d73) (w 0x13ca557c34b071e 0x1b9c2794ab18856 0x2ad611489429567 0x29d255bc90f09e5)) (q (w 0x2ae627886f111ee 0x184a55dc3510659 0x182255ec7230e42 0x2afe276851d0922) (w 0x1222560c4330b1a 0x10cc2794ac38922 0x2b1e018830a958b 0x2b02564c4330b21))) (q (q (w 0x1c8439186e90e16 0x16f42e385e50c1a 0x2aaa385c7ff1016 0x181c30284910a3a) (w 0x16dc2198aa11583 0x154c54782c50e16 0x15b42b48801100a 0x1ffc3fc8a99077a)) (q (w 0x2b2e3748ac48e17 0x1834566c7210e46 0x154c38585c10b8e 0x15b44058569100a) (w 0x1ffc3fc8a99077a 0x16e4560470b8ffa 0x1ba424884ec9533 0x1c8439183051332))))) (q (q (q (q (w 0x2a642df85c70c1a 0x1c2c2a9853f0866 0x261c279453f900a 0x2a6609484b50e43) (w 0x18aa560c9710c25 0x15c44058a8f0a7e 0x114c1de453f8ada 0x1fe43ff853f151f)) (q (w 0x1bac279453f8e16 0x1634567c70d0e1e 0x1c3c37584f495a3 0x14fc550470d8e1a) (w 0x2a3a29fc7fd1002 0x1fe43ff853f0ad2 0x16e4183453f8e16 0x1fc423f86070e1f))) (q (q (w 0x1c2c2f485f11012 0x16fa29fc53f1002 0x13c2385c5d3058a 0x2a1c2584a8f8dce) (w 0x1fe41e4848e95a7 0x2b5451f830a95ab 0x2b5640085f10fe2 0xcc256bc5cf0c3d)) (q (w 0xc42454ad98252 0x2b76166830695b7 0xcc456fc2bb060d 0x1e7c56e87f30252) (w 0x1fc427387fb09d6 0x2adc10188010be2 0x14fc55bc54d0ffa 0x20143fe84330c52)))) (q (q (q (w 0x2b8e167830695c3 0x235c24883bf0915 0x1c8c37386c909da 0x12dc36d86dd0e56) (w 0xf9456e87f30252 0x1fec275879f15c2 0x20143fe843309ce 0x2b5440085f10fe2)) (q (w 0x1b760fc852e8db7 0x1cae2e982c50b81 0x12da56ac6dd0615 0x1adc1d54ae18252) (w 0x2b961f984c48d6f 0x16f42e282ed0bc9 0x2ba6190838e95cf 0x18aa575c43d0b45))) (q (q (w 0x2bbe36d8aed8b06 0x1094578c9c509e5 0x2bd621a808f15e7 0xab42a6873507ca) (w 0x168c29381cd048a 0x160c3ff87bf0b3e 0x10ac2058ab68f7f 0x17c43f8872b0f7e)) (q (w 0x1fe41de86db0b06 0x1e7c40087ff0a7e 0x2a843fe8aef09d6 0x139c31546db9002) (w 0x1b4636883aa8f7f 0x12224dac9b509e9 0x12a43034ab7893e 0x1b8637786e095df)))))) (q (q (q (q (q (w 0x133257bc4730989 0x2a4436d4af982a2 0x2bee2c18a428db7 0xff2487c90f0659) (w 0x2bf62a5854900de 0x1b6e40086db1541 0x12d2550c6cd084d 0x91c1154aff821e)) (q (w 0x285c3084b018666 0x2c16047817c9607 0x1fc2583c3bf084d 0x2c2640085f1060e) (w 0x5f2585c3130725 0x13fa586c08f1396 0x7dc4a344ff8752 0x275e06989d6928f))) (q (q (w 0xb5a27ec1b509f9 0x6bc0f342d78366 0x178628785e083cf 0xb522f1c50f0bc5) (w 0xe9c22f42d58366 0x8ae0d8822a88bf 0x8c2116c1b10459 0x6c411742318362)) (q (w 0xff61d283fc845f 0xf220f2c1af03c9 0x143c2ef43c98746 0xb4e0d982d28bbf) (w 0x15f22f2c50f0bc9 0xe941ff457d8a1a 0xfee1d283fa87ff 0x247a200c3a50801)))) (q (q (q (w 0x142c296491f874a 0x14be285852e8a5b 0x15ea2c0c50d0b01 0x142c298457b8a1a) (w 0x28e62738a388a63 0x41a503c1b1140d 0x11e40844107836a 0x2c060d98b008213)) (q (w 0x252a109c1ab0425 0xe6c1e2494b835e 0xfc61ce83f0878b 0x148a10ac1ab0429) (w 0x141c2e645238a06 0xafe0d682be8b9b 0x15822b2c5050ac9 0xe7c22745618a0a))) (q (q (w 0x8460d58210889f 0x25420ebc1a903ad 0xe8c4a649518b0a 0x2c3e275848c929b) (w 0x812348c1ad0d21 0xe7453642058356 0x18de31b800494db 0x1231cc6390009)) (q (w 0x18cc00246318c62 0x1631a80048c67 0x6e231ac66f0371 0x19cc0dc466f8ce2) (w 0x19ce33a81b88ce3 0xeaa0dcc6770371 0x1b041e843ab8d6a 0x197e391865e87a3))))) (q (q (q (q (w 0x1962330c6ef0cc1 0x1ac433146598d62 0x19d638d86ba8cc7 0x19ea329c71b0ca5) (w 0x1c6c34046778e36 0x18c638e86308cf7 0x18ca337c71d0cdd 0x1c6433846338e32)) (q (w 0x1638380048ce3 0xeaa339c7070ce5 0x1b9432443ab8e0e 0x18de37286368c93) (w 0x192a340c6e50d6d 0x1a9433f464b8d4a 0x1a5635286948cff 0x6231cc6a50c71))) (q (q (w 0x6fc00c41af835e 0x6d60da8018837f 0x620d8c1b10031 0x6f400c41b38366) (w 0x1a963e68018837b 0x62358c79d0031 0x1f9c00c46b58fb6 0x1aee3f180188d6f)) (q (w 0x62360c77d0031 0x1f7c00c46e58fd6 0x6639980188ddf 0x732005c00b0399) (w 0x540e640118022 0x7363e781cc802b 0x41a383c3a909f9 0x143c08441078a12)))) (q (q (q (w 0x6d61d481b48213 0x732352c3990d49 0x1ea435841cd90c6 0x1ad643386b48d63) (w 0x1aea35bc8730d6d 0x1e1c36046bb90de 0x1b9643b86e48d83 0x62377c86b0ddd)) (q (w 0x271c36440198e7e 0x1c6e4c5832c8e33 0x9440e085310b49 0x2aea38eca4313fa) (w 0x13f42de4723823e 0x1df601481e28e67 0x1e1e008800b0365 0x8ba3cec4190b45))) (q (q (w 0x91c11747cd80d6 0x35c3e7c341067a 0x255425a47db801e 0xc9c29d47df8c22) (w 0x12dc29a86148fc7 0x262c4e38997065e 0x1f9e534817c8c2b 0x199a3f5c1cf0615)) (q (w 0x11bc52a471b8e36 0x16fc23885c490c7 0x29564e4817c92ab 0x9444fe4abb8852) (w 0x12e2588c59f0b4a 0xd6431d4b1394d2 0x184c4c784b6962b 0x171258bc351023e)))))))) (q (q (q (q (q (q (q (w 0x29ac19744f989f2 0x5400589d494d7 0x11242e049d58022 0x2a0258dc2bb1633) (w 0x29542124b1d8406 0x56a58fc08f14ab 0x10dc52a4b218012 0x112427c4b23811e)) (q (w 0x4a459144f98576 0x2c9e1b38624964b 0x29b2594c9970c21 0x154c3064b2b889a) (w 0x2ca65948666965b 0x19162aa83eb0c89 0x2cbe30985530b45 0x2cc640385ed1001))) (q (q (w 0xe3a599c6cb0851 0x154c2a44b3591ca 0x2ce61258580966f 0x1c0a59dc02d035d) (w 0x904381c5610d02 0x2cfe08a8b04967b 0x156e2ae855b1229 0x1c8a5a0c5550b19)) (q (w 0x2d0e2d885ab1606 0x181a5a2c4490911 0x1abc1c94b478b8e 0x2d2608b84b48d5f) (w 0x18925a5c0d9060d 0xbc2474b4d85e2 0x2d462068548969f 0x113a4eac7ff13a9)))) (q (q (q (w 0xfac25846d18da2 0xf125aac44916a7 0x18e435f4b578042 0x13ac2444b598042) (w 0x136426d83bc96b7 0x2d7e22484b096bb 0x2932382c63b0e09 0x11fc3154a4d88e6)) (q (w 0x2d8e4cb860c96c3 0x15825b2c5550c19 0xbb419e4b678e02 0x2dae22484b496d3) (w 0xf4c2cf4b6d821e 0xf6c2d04b6f87ae 0x2d5c2114b718b46 0x25cc2784b57884a))) (q (q (w 0x2dd6162830696e7 0x2dde2ea84530b79 0x2de616285d70b7d 0x15225bdc40f07fd) (w 0xfc25bec56907e6 0x166213842300b2 0x257a5bfc43309e9 0x139c528495f8b06)) (q (w 0x1bd631d86f49703 0x13c2552caa50c21 0x2e161c78b8392ea 0x13225c3c1411471) (w 0x4325c4c15107f2 0xf942124b8b93ae 0xd041b7822e971b 0x2e461b3833e971f))))) (q (q (q (q (w 0x17925c9c3491305 0x2dbc2434b9585e2 0x2e664bf817a972f 0x2e6e1ec83dd12bd) (w 0x2e5e2c18567172e 0xcfa5cec5b50c41 0x2bf25cfc229027e 0x3541834afd973a)) (q (w 0x1f6e06c87da973b 0x15442a4821f0b01 0x2e8e10f833e9743 0x271c5a44ba586c6) (w 0x18ec38b4ba78cce 0x135426883bc9753 0x154420c8b3889a3 0x171c3024b398a92))) (q (q (w 0x19c434182129757 0x2eb61e3848c8d07 0x168a560c3511581 0x15cc30f4baf856a) (w 0x2ece24886069763 0x6242468089160d 0x2ede29283bc976b 0x2ee6251849f0779)) (q (w 0x12a625584a90779 0x237e239841311bd 0x18425ddc5250c11 0x181a5dec34b168e) (w 0x27bc3124bbf8bc6 0x15b41de4bc18ade 0x2f161a5838e9787 0x18125e3c34b0721)))) (q (q (q (w 0xfcc5454bc98bb6 0x15bc1b786249517 0x189419b854e9797 0x18a41f98a530ada) (w 0xf9459b4a539516 0x12245b68bb49517 0x2db6165830c966f 0x27ac3068a450b19)) (q (w 0x163637489970dd6 0x29161b482c10679 0x2cda5e6c2f10bc5 0x2cde55986c7130a) (w 0x14da5e7c5270c11 0x16342794bd193e6 0x2f56219855517a7 0x2caa2bcc5790c49))) (q (q (w 0xd2c4c1444b8896 0x2d842c18ad49657 0x1ffc40085f10fe2 0x181256ac3dd0db6) (w 0x128c36d83070b72 0x2f662dd830697af 0x20042f88bd70fe1 0x2f5e5988a9715aa)) (q (w 0x122a5edc4330e41 0x2f645eec6db07ae 0x12c42248bdc97b3 0xf5c2434bdd8e42) (w 0x10cc5ee4bdf8db6 0x2f862e9860697bb 0x2f661f28bd90a91 0xab439a4bdd97ba)))))) (q (q (q (q (q (w 0x2f8e21584350b46 0x2f645f2c7210961 0x275436d844917c6 0x2f7440285270a4a) (w 0x10cc5e946db97c2 0x154c29f8525100a 0x17c43f8880b0db6 0xb34584453f9002)) (q (w 0x1b6e40085f10fe2 0x1fcc0948b370f3d 0x112439084b50db6 0x160c402843317be) (w 0x2cc45eb853f0c52 0x27e4308453f952e 0x2a5c29f86088db7 0x11742e2453f97ae))) (q (q (w 0x14fc5c087fa93f3 0x14fe59887fd17ae 0x181c2e78ad50c09 0x2a5c598853f0b9e) (w 0x10cc2aa8aaa8a7f 0x2c262248ad295ab 0x2cc43fc84fd0b7a 0x200c248860107d6)) (q (w 0x2f443734b37952e 0x10cc56a84ed0a22 0x145c193853c95ab 0x265c21184b70c22) (w 0x1ba4363898513e6 0x2f461f584ed0dce 0x169a5ebc605152d 0x2f762bb8bd9855a)))) (q (q (q (w 0xacc2d38553154d 0x10d439a8bdd13aa 0x2b544028bd10856 0x2b743f94aa787d6) (w 0x2f5c2e385d3154e 0x1fe43ff8bb91662 0x2a5c40085f10fe2 0x202c59b88030922)) (q (w 0x2b4a553c7fd0a7e 0x18aa56ac4490922 0x2b542de4b378b12 0x200c1f587f909fa) (w 0x2a9c5988a970b9e 0x2a5a553c7fd0a7e 0x1c8425b4bd18c0e 0x1fcc3cf87218252))) (q (q (w 0x1e7e2448a6509d6 0x2f8c3cf844917c9 0x15dc40085f10fe2 0x18a438784888f3f) (w 0x2f442e883bd0f3e 0x17c43f88be113aa 0x149c292880109fa 0x1ffc3fc8bd5100a)) (q (w 0x200c1f58a971662 0x10cc2aa8ad08e1f 0x1c3c3048a968f3f 0x2a5c59889a51016) (w 0x1c3e29f87fd154e 0x2a9e3fc86010e65 0x265c30685c70e65 0x10cc2aa84ed0dd2))))) (q (q (q (q (w 0x2f4607a817a95a3 0x108c5ebc3bf091d 0x115c27686e70d8e 0x13125efc4e71662) (w 0x27525f1c419081e 0x169c39a82b317ba 0x183239ac42b086a 0x190c4cb83310a6a)) (q (w 0x13b45ef86f10dd2 0xaec16687f30e6a 0x13f42f885c50fe2 0x1ccc2e385d31002) (w 0x200c5538ad1100a 0x2f8c531810f0922 0x1fe43ff8a971772 0x1cce598845709ce))) (q (q (w 0x202c39ac4d315ad 0x139c5dc8be30e66 0x2a5c3ff87f908ae 0x1fec29f87fd1662) (w 0x25cc37e453f8e1e 0x139c5f18bb88e67 0x104c1de47f388ae 0x1ff6166833c8ff3)) (q (w 0x1fec29f8b811661 0x10cc5a0453f8e1e 0x174c16385c08e1f 0x2ee43f987348fff) (w 0x1fce1aa838e8e6b 0x2b5c310837109bd 0x15d431048018b9e 0x20161b183969007)))) (q (q (q (w 0xef2405c1fd0a5d 0x92c11549d58ad2 0x2a9e2ec8606952f 0x78a568c4710779) (w 0x15bc3104b318a4e 0x15ac15685a29683 0xbb4178833c97bf 0x2f9e271859097c7)) (q (w 0x18425f4c4d10991 0xecc26f4beb8b92 0xa3c149863a97db 0x2fc6087817c97df) (w 0x17325f9c2d90d21 0x290238ac6810e2a 0x2ea42e64bf5881a 0xb9c23387149753))) (q (q (w 0x2fde22d848885cf 0x114c5fcc5d10b79 0x184c173860c97f7 0x11740a784cc85cf) (w 0x2ff61eb848c88bb 0x159c5cd8a4d0779 0x23e647c86f0949b 0xd025cdc2e905a5)) (q (w 0xb242e04bff85a2 0x300615d85be8593 0x12b2601c46d08bd 0x138c2c94c058316) (w 0x302621d8939180f 0x181a605c989065d 0x3d453d4c0d8bb6 0x304613f8396981f))))))) (q (q (q (q (q (q (w 0x1814609c4750bc5 0x10ec5f38938982b 0x301e60384f4982f 0x164a60cc11f0969) (w 0x89427e4c1b8a3a 0xb8c06180e4983b 0x7c411e810508d2 0xe440b28163096a)) (q (w 0x23dc3318985071e 0x3961a486f10dce 0x8f420384690cf1 0x4160b2816303e2) (w 0x209211ec35b1305 0x17b440e46798642 0x1bc42794c1f9046 0x1b1c583848c9843))) (q (q (w 0x30964bb8bc69847 0x2f1a613c3510c25 0x18fc51d4aad955a 0x126c1908b848c7f) (w 0x30ae24989149853 0x30b609081250c71 0xd541c782e50c21 0xa041428634985f)) (q (w 0xd2c4ac8bc69863 0x48c093863692b3 0x13cc4c384b29867 0xd1418c838e8967) (w 0xa0414281b8986b 0x30e61a18390986f 0x206c00a80110f85 0x30f618f863a9877)))) (q (q (q (w 0x30ea61fc143067d 0x11b42de4c3b8016 0xdc419f4c4188ea 0x311604f827a9887) (w 0x3092623c225067d 0xa6c13c4c498512 0x313617486229897 0x281e13d8a0704f9)) (q (w 0x313e0a481450f85 0x15442a5840f07f9 0x30ee40d8c3a98a3 0x792629c2d10679) (w 0x250c4fc4c5583f2 0x16fa62bc8130f86 0xcea62cc2c70ba6 0x27d262dc33f01aa))) (q (q (w 0x25c43084c5d823e 0x317e08b817c92e3 0xc4c4cd84a70ecd 0x27d450b8a369337) (w 0x133c2634a1786a2 0x70414d89de98c3 0x28ec105892e98c7 0x31962058442925f)) (q (w 0x934633c2e9070d 0x31ae601848c98d3 0x1334264846f0ff1 0x16f417682d28ff3) (w 0x1ac5034c6d8b8a 0x31c61ea83c898df 0x1164639c48f0912 0x31de22b85c498eb))))) (q (q (q (q (w 0x115c2de82ed0b89 0x31ee11b8a0098f3 0x115c63c82d30b89 0xa5431f8bc698fb) (w 0x31fe2c282788c7f 0x32060d881af04f9 0x16024cdc99b102d 0x28241954c838832)) (q (w 0x154454b8548990b 0x321e2978604952f 0x78c0e182d7060d 0x7445004c898616) (w 0x1c3451d41d183aa 0x322e20c84de8e1b 0xcd4646c6230c42 0xa3439c4c8f8b7e))) (q (q (w 0x324e4f288ae9923 0x188233dc67b0c69 0xa2c5854c9585da 0x325e15588049617) (w 0x2bda5fec3dd17f9 0x191c03b45458a8a 0x160c54b46478c66 0x326630d8bcc95ef)) (q (w 0x123c244802f18e1 0x326e12a858098e3 0x322464ec02d0615 0x32166428264993f) (w 0x1222650c34311d5 0xa245e34ca3895a 0x2e3e5c7833c994b 0xcac181c1cf0605)))) (q (q (q (w 0x329e347864304be 0x69a654c1d31125 0x27a44ea4cab89a2 0x1cc03a8a0093ab) (w 0x46c06f816280e7 0x46e2e786ec80eb 0xba42a7833305a5 0x15b430f8621081a)) (q (w 0x12f4199854e9403 0x2ee225ec61f0c42 0x3645008cad874e 0x32be2e785bf0b7a) (w 0x143416984bd1001 0x28046208caf0396 0x173c2df85bd01b2 0x154225ec5cf0c0e))) (q (q (w 0x1cc2400c54b081e 0x16f2500c091012e 0x129c0d04b6196c2 0x280405f8081195f) (w 0x17c44074cb18112 0x2d243d64cb3909e 0x164c219887d0f16 0x1a2448189c70e12)) (q (w 0x32d6659828b04c2 0x1e943af8957101d 0x1a3c33682610516 0x224a65bc4f10de2) (w 0x32dc65cc8170be2 0x7f46588491094e 0xf741de852f03fe 0x142c2de83a71882)))))) (q (q (q (q (q (w 0x32de21985929963 0x14fa65dc4370b25 0x17c445b4cb19962 0x32c66588cbd9042) (w 0x205c4248b0b0ecd 0x1a9c3848cb7094e 0x32f43fa82611206 0x62404e80890a3a)) (q (w 0x2d843148cb10a7e 0xce455a8333072e 0x7f41d38203044a 0xf7429781c305a6) (w 0x2c2e2df85bd01b2 0x32e4555c4331555 0x205a5b0c553197a 0x10cc53c4ca99952))) (q (q (w 0x22465e8cb91963 0xf941fb81b30066 0x12442408b610a9e 0x14bc0ff86dd0a3a) (w 0xf741de85bf01b2 0x142c2de83a71882 0x115c2de43f79616 0xfde1fb86049617)) (q (w 0x20ec3db81150f25 0x32de23f85bc96c3 0x32f265fc0f511f5 0xe5c044809d196a) (w 0x147436e81fd0066 0x3ac0ba803b0c0a 0xccc19c821f0f0e 0x11241d38c59156a)))) (q (q (q (w 0x120425385bf01b2 0x104c1dc84470b7a 0x102c2a78203082e 0x31045858441082a) (w 0x321a20bc3f707b2 0x14fa220c2d30386 0x18ac2c38441082e 0x3641fb83d9196e)) (q (w 0x2bb21fbc5bf0b7a 0xfde2de83f708fe 0x1eca20bc28b1449 0x12063d084418be2) (w 0x209a1fbc3f70c0d 0x321e45e8a258be2 0xcfa65ac4330849 0x326e400854b1936))) (q (q (w 0x1a1265bc0970f49 0x1ada108c2110c6e 0x330645580110016 0x330e14e82970015) (w 0x331614e82971981 0x331e14e82970f0d 0x20d4008800b0f8d 0x12dc38c84249993)) (q (w 0x6c40d782769997 0x33360e680110016 0x9e413b80651675 0x332600a8cc89677) (w 0x2cea667c149067d 0x546664cd198b6 0x3346668833e999b 0x11bc22f4cd3842e))))) (q (q (q (q (w 0x443584cd5897e 0x1ec400a87b10016 0x188423c85e099af 0x4400a87ca99b3) (w 0xc3266dc84d0016 0x2943e54cdd83be 0x33862c2827699bf 0x16842d2841513f9)) (q (w 0x28c05281be882b 0x337e0518cde93fb 0x338e0a281490f95 0x33961a082470679) (w 0xdbc2b78cd91795 0x31be637827c99b3 0x339e2668a6307fd 0x281a2f0ca2f0bc1))) (q (q (w 0x318a517c27d0436 0x177a631c5750b0a 0x2b3c2c945df8bc2 0x2b3e08385be8bc3) (w 0x33a63cb849b0ea5 0x33ae445849b0ec9 0x1092676cbfd0a61 0x159c2d04cef8d8e)) (q (w 0x33ce1f5842299e3 0x31ca67ac3eb0849 0xc46354cf788b6 0x2940c44cf9947e) (w 0x339a67ec4eb19f7 0x28c467e81b108b2 0x89411184eb029a 0xefc59986de99ff)))) (q (q (q (w 0x161c6284b338962 0x26404e89ac9a03 0x53419f4d0389d6 0x341e01781889a0b) (w 0x341a684c0a90311 0x117c6514d0789d6 0x1c1a651c3b1076e 0x173c3104d0b8b06)) (q (w 0x1a864cb86a09a1b 0x3402687c4190af9 0x161c4934d01844a 0x2c662e38b18924f) (w 0x188a688c5550f69 0x305a687c6211a1e 0x76c6224d138936 0x345604f8274988b))) (q (q (w 0x137a0edc29f03b6 0x11e45ae8413099e 0x181c1ee86dc9a2f 0x1b743044d198c0a) (w 0x34642f184750766 0x11141d884469a37 0x111e2e7845e888b 0xcf268ec3b70885)) (q (w 0xbb41788a8100d6 0x92c12882769503 0x34343dd4d1f8c52 0x34862f685e90f72) (w 0x348e13d80670461 0x349615682b319ad 0x30fa693c5b709fd 0xd9c1cb4d2986e2))))))))) (q (q (q (q (q (q (q (q (w 0x159c5a68a269a57 0x188468b8624969b 0x34b62f687b29a2f 0x54a690cd210f65) (w 0xdac3104d2f80da 0x17b43dc4d318bb6 0x1ecc27e8c591a67 0x13f669885670f52)) (q (w 0x181430b861b1a41 0x15cc5dc4d218a4e 0x1ec43d4861f1a6b 0x34e669687b89a6f) (w 0x348469bcd370b9e 0x348666b85270c12 0x303466b44fd89fa 0x16f43dc4d3b979e))) (q (q (w 0x168c2248d0b0bda 0x1e945c9827f1512 0x47c2b9862106ea 0x11cc3d58779077a) (w 0x34dc2678b5d11be 0x180466b87b30f5a 0x1ec43d485270a4a 0x34ec24884fd0f46)) (q (w 0x13f45e48d2089fb 0x34861f587aa89fb 0xef269bc3eb096d 0x241e44d3b887e) (w 0x188a69ec45f091a 0x82c29c4d3f86fa 0x2940ef80328a73 0x350e06c82d69a83)))) (q (q (q (w 0x31fa6a2c2ed0b72 0x16761ed852f0b3a 0xc1263fc3eb1189 0xf8405f4d4785da) (w 0xa5c1bc83969a93 0x353603382769a97 0x30626a7c5870c55 0x1ef26a8c4490dc2)) (q (w 0xbc466b8d4b12e2 0x13ca4b8c5c70686 0x6743988d538876 0x253e113894e9aab) (w 0x335a6a6cd4d04f5 0x1eca6abc2b10556 0x11d44ea4d598bd2 0x275630484150c0a))) (q (q (w 0x356e0fe81f904f5 0x6240a481451359 0x357e29384149abb 0x121e24383d70c11) (w 0x30ea4eec0a313b9 0x20826b0c2b10556 0xabc61d4d638866 0x171c1794d658552)) (q (w 0xcb430880dd0576 0x197c4c5899702c6 0x17741de40dd86a2 0x17761a4897885e7) (w 0x3262083c3a9020d 0x35c66a497988f2 0x1b7628586dc9933 0x2df2469c4e711a5))))) (q (q (q (q (w 0x161c4db4b7d8b06 0x33562758188936f 0x2f725fac3a517e9 0x543c34bdd887a) (w 0x318e0e48c628f0f 0x266a678c58319e1 0x18a4639499b8712 0x33660e38cd89acf)) (q (w 0x121a4a7c587129d 0x258453944878946 0x2b9e4ed8ae694e7 0x1c52368c39f0da1) (w 0x28c43fc47158a0e 0x8460d582108ff3 0xc2a68cc9e51a31 0x7046af4d6983f2))) (q (q (w 0x29fe0e48a7e9abf 0x7422adc5050ab5 0x13ac5da41d18352 0x2ac00380ac976b) (w 0x152c03783fc8157 0x7343c340ad8a92 0x294e2698a528f0f 0x2d0a6aec4eb1ab9)) (q (w 0x3460e4b4386a2 0x35560c98d54983b 0x39257ec3a715f9 0x20d466440e5823e) (w 0x25542f285be9993 0x1c00481529ad7 0x35be2b388209adb 0x624590c0071641)))) (q (q (q (w 0x1cdc21d88169ae3 0x10d43a84d73832a 0x35de21a872e9aeb 0x9dc6a6824b0461) (w 0x35e61f58b168463 0x35ee00980170f95 0x2b26bec40b07f9 0x36061dc8d7f8a1a)) (q (w 0x35416b4d838a12 0xb5c00481e29b0b 0x142c28685a09b0f 0x362e1e4848c9b13) (w 0x36363748997146d 0xb3c66d82190379 0x36126bdcd7b058a 0x36160c4830705da))) (q (q (w 0x211a6c7cd190615 0x10cc3d64d918272 0x3656274862a9b27 0x152c2a4806f0455) (w 0x1bd637a85229b2f 0xc2c6ccc1df035d 0x367617886049b37 0xc1a6cfc4370e85)) (q (w 0x368e3028da185da 0x36962a588010b01 0x446d3c0151901 0xa5c14e81cd1986) (w 0x4400a86b49b53 0x36ae14e82971986 0x2c00880150dc9 0x13ac4d94dad915e)))))) (q (q (q (q (q (w 0x36c61f5853c9b5f 0x12a6d9c4710911 0x1f3419e4db587c2 0xd840e389e30f9b) (w 0x36e615883969b6f 0x200a6ddc5750c49 0xcea6dec5750bbe 0x540da4dbf8496)) (q (w 0x3706284800b0022 0x6ba6e1c2c10f0d 0xa5c4024dc5802a 0x278c13383969b8f) (w 0x19cc3514dc986c2 0x372e14e83968d47 0x316c19f806d02a9 0xe941d68ba09b9b))) (q (q (w 0x3840394ba18752 0x1ce0b2816301be 0x37e08981110c71 0x18e26c6cd8d1589) (w 0x50c2644dcf81e6 0x374e33181629ba3 0x28ea6eacdc31b6d 0x9e237bca370dee)) (q (w 0x37662c28dd7854e 0xd0419f836d1b85 0x377604f827c9bb7 0x370a6efc4ff0a9d) (w 0xcea6f0c2a9055e 0x370c1834de3859a 0x1eb26f3c1dd1bcb 0x177c3104de9958a)))) (q (q (q (w 0x26cc1ea8a409bd7 0x3362520c489091e 0x33661b1821f1bc6 0x18226f6c4c11b99) (w 0x35326f7c3db07b2 0x9442a54df1849a 0x35543d64df39b4a 0x37d614687309aab)) (q (w 0x1eca6fbc7091475 0x2c643084df99216 0x25bc5f54b19896a 0x30543044dfb89e2) (w 0x34e26fec527182b 0x12046ffc307059a 0x380e2e581b89c03 0x304e6098db30bc5))) (q (q (w 0x28e26d9c36b0679 0xe32702c06b00de 0x543ac4e078ca2 0x1dac005876b0022) (w 0x382e3ed85c09c13 0x1bba538ca710c45 0x228c00a80110016 0x38360ec830a9147)) (q (w 0x2c344f585131975 0x10dc49f81290cd2 0x85c62d4b0d811e 0x5400581b09c1f) (w 0x16942b984429c23 0x102c2d34e138b42 0x385e2f887c29c2b 0x166c3024e198d6a))))) (q (q (q (q (w 0xfac53c4e1b8c42 0x17b435a4e1d8122 0x38862f688829c3f 0x24fc711c1150f11) (w 0x17b441b4e2582fa 0xe5a714c83d1c4f 0xc146b04e1b9c36 0xaac0e681af0bde)) (q (w 0x54008800b1982 0x143c2e785db0f0e 0xe5c1558db91c36 0x2eae28e8baa9ac3) (w 0x1e1c4e085ef1981 0x17cc64980151b82 0x386e6b0837506f2 0x6bc70d83051875))) (q (q (w 0x443c380150016 0xde40e685f31926 0x79a70dcd6106ea 0x67c02382011b0a) (w 0x10f405484a70012 0x18a42c28def077a 0x173c2ec8a770b4e 0x3c30286090c32)) (q (w 0xdec1b38009002e 0xac46b08527038a 0x173c30240479c36 0x149c4b2819e8153) (w 0x79e6b0837b1c36 0x20c44178e1d0e71 0x13ec4414e1d9072 0xcbc29e811f1112)))) (q (q (q (w 0x1bc4373864313e6 0xfac43e44ef89de 0x38ae0038c7289f7 0x38ac0dd8d07091d) (w 0x1fe60e287f908be 0x262c19785ed1079 0x38ae28d84269a0f 0x341c34486c904ca)) (q (w 0x2442f6874c8d93 0x17bc45c46c98d92 0x38a2364c6c9103a 0x22d2364c6c90416) (w 0x38a64608d078bda 0x43c0c18d850d92 0x14fc22183ad0ff2 0x16142158def18ca))) (q (q (w 0x176453b85a70c52 0xd0c0f386050c32 0xac46b08cf106ce 0x386c29380a9008e) (w 0x37bc21e83bc83cf 0x358430c85d90b4e 0x386c29382b1038a 0x33c443586050d93)) (q (w 0x386c158852703ce 0x388e0948e228ff3 0x38b670d85270c09 0xfac248820b09dd) (w 0x1b043eb86090a7e 0x10ac53987d30f8e 0x4c1d686290b0a 0x29dc2d3800d074e))))))) (q (q (q (q (q (q (w 0x38b430d86190d92 0xd9c1a181e70ff2 0xac46b08cf106f6 0x386c29380a9008e) (w 0x79e1f58a7a808f 0x2882277c3670675 0x17c435a461b8b06 0x1fe62f88c3a8d93)) (q (w 0x14fa510c3670c41 0x17c445c4d618b0a 0x307e60f8e1b8bde 0x220a716c5f10ed9) (w 0x17bc40e4e2f8be2 0x82c40f4e318bda 0x2c3eb4e33901a 0x209271ac011002a))) (q (q (w 0x208a71bc8cd0bde 0x38de71b85e70bd6 0x226471cc5e71135 0x47c09487789c77) (w 0x22242f3888a9c7b 0x390667a881e9c7f 0x390e1308933127d 0x38d2722c0110031)) (q (w 0x26a41304e359122 0x5400586b49353 0x39264508e478022 0x3302725c5e71131) (w 0x74c4b14cc1802a 0x20dc3d180f5011a 0x1092726c75d0e72 0x390a4bdc26112f6)))) (q (q (q (w 0x179c3ca4e4f811a 0x1ce421a8e1c9ca3 0x394e046893e9c3b 0x1ee472ac20b1c9d) (w 0x131a72bc8c10e9a 0x139c22b8a631482 0xf4c1ec88d29cb3 0x2b1404b890687b3)) (q (w 0x396e04b8428920f 0x98c12f805718f5 0x397e14583909cbb 0x84a730c313071d) (w 0x84e195832d00b6 0x148a731c41d0b01 0x258a0f7c51503de 0x25c0bf4523812e))) (q (q (w 0x22642e9889a92c7 0x368440b85ef0bd6 0x173434a87169ccb 0x2eca34ac2df057e) (w 0x399e30884f10b8e 0x39a6287850b0c05 0x28d651a87f510a5 0x2b9a735c00f05a5)) (q (w 0x39b61d483a7075e 0x366a737c2cd0b81 0x27764ee8e7193ce 0x12da6ebc0a11bad) (w 0x157431a4e739816 0xd561aa8b149ceb 0x250a58ac6c71969 0x39de6a6827b013e))))) (q (q (q (q (w 0x1c5202bc0570429 0x171c600421588ce 0x39e61fc85509803 0x15e12f805704c5) (w 0x75a54dc4971535 0x7e12f8261003e 0x28ea73dc4930d01 0x1aac4f58e7d8866)) (q (w 0x19dc00f4e7f8722 0x89c13c401f8c6a 0x18e435f83c48c6b 0x2a4c5458cb49d03) (w 0x1c9c2fe8b729517 0x2e12741c6110db6 0x17de74185f70bea 0xe425b3c67116cd))) (q (q (w 0x1532501c6131406 0x29725c2c56907e6 0x271c58c4a5d8406 0x1b9c5624b19932e) (w 0x602742c8e31d07 0x1aca0c0c32f131a 0x11ac060801d079a 0x13cc308840700a2)) (q (w 0x58c0be817b09e2 0x19044b9871f02ca 0xcb434f86990cc2 0x2e62028c351022a) (w 0xba44df40c18252 0x11ae4bb8392880f 0x15d43128b7116b9 0x2e664b984f2931b)))) (q (q (q (w 0x29f2743c4930d71 0xf742974e8994d2 0x2ecc2784e8b8c0e 0x31560168c549d1b) (w 0x2f4447186a71cc1 0x149c254860897a3 0xcb2747c5730953 0x173c3114e91822a)) (q (w 0x3a5617b832c9d27 0x2ac42d14e97871e 0x3a663368b049563 0xef274dc09711d5) (w 0x3a762d189e90832 0x98a74fc2f902fd 0x3641694ea184fe 0x3a962c185a29d47))) (q (q (w 0x11cc74e4ea78ace 0xa240468e069d3b 0x26440948b189c0f 0x1aa434c8ea98252) (w 0xfac5704eab8d4e 0x3abe15385a29d5b 0x1532307cbab0c1d 0x39fa5d5c24504a2)) (q (w 0x2eda73fc34b0516 0x15de2d185a50aee 0x15dc5dbc43d1a75 0x3ac6105832a9a77) (w 0x1c540db82df0e06 0x184c308840508ce 0x1aa41e68699132e 0xe446128b2b0d4e)))))) (q (q (q (q (q (w 0x32c5f94eb38696 0x85275ac32f0656 0x30bc308842f085a 0x69210ac4f309e2) (w 0xbb468d4eb7855a 0x2b7c1964eb99a32 0xe4435386991d77 0x2dc468b4ebd8252)) (q (w 0x2a41ee880a9d7f 0xf745ae480b934a 0x3b064d280a91d26 0x2f265e485db1d15) (w 0x13c22b2c7050ac9 0xfac4bd47058bfa 0x3b0e2ed8d0e9d17 0x1532762c2e90609))) (q (q (w 0x25c49f4b8d971a 0x27e616789f89d8f 0x992516c3eb1459 0x14541314ec98fd6) (w 0x27564ea85a09d97 0x102402982430c8d 0xcbc30980f101e6 0x190c4cb8a8502ca)) (q (w 0x1bc4374866d0cc6 0x1e62029c11506a2 0xe3a121c7950b92 0x102642c8827062a) (w 0x287a2e4c0290219 0x30cc0dc46478512 0x80c0e7825c943f 0xd0c087833f0616)))) (q (q (q (w 0x1a3c336839102fa 0x91c1c3425d91ee 0x4c2766c33d0682 0x992098c6330cb6) (w 0xcfa499c17f1266 0x3b4612a8ecf8496 0x2082769c5ed1175 0x399a76acc3b0a4e)) (q (w 0x238c3738667132e 0x3b5e29385a49ccf 0xa4618882910725 0xd7a76cc4911305) (w 0x2344b5435f8d46 0x4342e889d68d47 0x15c42a64edb8c0e 0x3b7e29389d49dbb))) (q (q (w 0x100c1de4ee18566 0x37761128ddc9dc7 0x3b962dc85bb07ed 0x14ae1de852b0c11) (w 0x1a8a773c21f1db9 0xac476f46a38512 0x10d4219874a9dbf 0x3bae21a87469dd3)) (q (w 0x292e40282451495 0x2982776ca810021 0x5ac19e4a61822e 0xc2a778c1731ddf) (w 0x2447454ef38dba 0x3bd614c82789d17 0x37bc6a44ef7842e 0x3be604b87a09a93))))) (q (q (q (q (w 0x1d6a77dc09b04f1 0x1d7a33cca0b0cf2 0x4c218bca0b062e 0x76413d4a0b8fa2) (w 0x179c4574efd853e 0x7340088e109dff 0x181c2ec8b8a9c23 0x39a460687870082)) (q (w 0x106020810c9e03 0x3c0e00a801102a9 0x1892782c28b1305 0x3c1e5ae83bd0ae6) (w 0x3c261b7836b1c69 0x27dc785c2fb04c5 0xab415987869e1b 0x3c46144825c9e1f))) (q (q (w 0x3c4e46485671185 0x36fa78acc33186d 0x36843104dbf86de 0x276c4554f1786d6) (w 0x3c6e14588969e33 0xcea78ec35b0bed 0xacc2d047cd8f9a 0x330278fc6290a4e)) (q (w 0x38442a54cc19156 0x2e8a790c6291b82 0xdbc7674ba386de 0x3c8e4d484f29d9f) (w 0x23aa792c33f0406 0x15da793c2890122 0x200c12285d91d7e 0x18a41b78ecf067e)))) (q (q (q (w 0x3b3e1b78dba9d7f 0x24c2747ce8f1e3d 0x1692794c43312ee 0x150c5bd4f2b8a52) (w 0xa2c564454380de 0x25cc55f85929593 0x2afe35586ad13d6 0x2c00881af0609)) (q (w 0xeec26f899296f7 0xfac2594f2d8772 0x3cbe40a881f0967 0x17c444184b31169) (w 0x15dc2158cb91e5e 0xcec122821f0a5e 0x112423885e30b72 0x124006802b0916))) (q (q (w 0x71c314810d07c2 0x181c4b281c90382 0x50c1b68167094e 0x1260c2810f0346) (w 0x10c05d8d3b0a5d 0x55476d85d10026 0x18a419d8c5b05aa 0x6140e481c1038e)) (q (w 0xf22259c607032e 0x1f6c057848b1a92 0x91412481550012 0x65c0c284b300d6) (w 0x2b12259c965094e 0x2aea271cac909c6 0xa2c65b4d4987d6 0x43406880ec9db7)))))))) (q (q (q (q (q (q (q (w 0x3b2797c3b30086 0x14ba798c0d108f6 0x43405e8f338b46 0x12cc12682551e5e) (w 0x3cc44b281c10c52 0x71c0cb84a70c0e 0x3cd621985e08967 0x373416a85b70aa1)) (q (w 0xb56314833b18b6 0x43405e80bb1e65 0x7040e386291e5e 0x87c16a8255032e) (w 0x71c0cb8f31030a 0x129c4b286070966 0x1a32024c4e70092 0x28d479144b39732))) (q (q (w 0x122a62dc53f1dd2 0x178c2dc8af1160e 0x168c2158443076e 0x28043148c5b0a4a) (w 0x32e4253853f0406 0x92c25389650c0e 0xdb419f833d048a 0x178e02481c70316)) (q (w 0x178c578c4eb0345 0x2c1e1458f348bc7 0x232c791c35b1ccd 0x1edc3c9809718be) (w 0x275a797cb07110e 0x3a1462f4f3188f6 0x32dc3c188531e6f 0x3cbe79787a5108e)))) (q (q (q (w 0xab42d180bd0219 0x64429f86291e5e 0x181c79889650a3a 0x317a79cc197094e) (w 0x1e2c04b835b1652 0x22743d6884910fa 0x129c30385c71e72 0x139c0c881970a7e)) (q (w 0x178c0cb8ecd1da2 0x98a024c1c70092 0x178e35389030602 0x232a594c43512ed) (w 0x221a79cc79306b6 0x1d1a79dc793022e 0x3cfe39b8f3d8be2 0x238c37384f3086a))) (q (q (w 0x3d0e17e88209e83 0x13cc2158b2d0b45 0x2cb631486e70e3e 0x3d1621a82fd0e6d) (w 0x15843e0862d0dfd 0x184430682fd06b2 0xef42018a0b07d6 0x265c24583a708e2)) (q (w 0xe7402e83bf004a 0x13cc21284270dd2 0x171c59686c71e8a 0xda45b44025818a) (w 0xadc01287ee86b3 0x39a47a185270a4a 0x5fc0be851d160e 0x11aa012c53f1e82))))) (q (q (q (q (w 0x11ae29f8ee9146a 0x149c3c38e110681 0x43c1ac802508d6 0x57c1928f4102fa) (w 0x14fc50084811cd2 0x62c4b284a70c0e 0xd662f8884e804b 0x9602480251965)) (q (w 0x19b44fb8e9f04c5 0x11ae14488f70d1e 0x2bc465c84e70049 0x15861e4848a804b) (w 0x282e0aa800901ae 0x282c5f187871d99 0x3cbc29385251dda 0x39a44b286070a3a))) (q (q (w 0x64465c84e7094e 0x14fc0248025032e 0xcfc3368bf0804b 0x316c27982030de2) (w 0x17ac3a740499dd2 0x2bc2596c43515e3 0x2cb427986f108d6 0x222c2f58814965b)) (q (w 0x3e421686b296d3 0x5fc27981110226 0x125c471897302fa 0x29d435386ad0926) (w 0x216c3c483151572 0x446445887f0fa2 0x265c35386e70429 0x317c2f7866711c6)))) (q (q (q (w 0x25c43a879706b6 0x44604b81110bd6 0x4443bf8f1d1049 0xd4c2168c2a8223) (w 0x13c414082850227 0xe4c2048a9b09e6 0x317c47186a70dce 0x22344138799062a)) (q (w 0x21e445887ed11a2 0x1de2088c0970222 0x10263de87bb1e3a 0x44627389bb0222) (w 0x3082012c02511c1 0x3cf4235c43508d6 0x8dc0f6835e892f 0xe44130826305c2))) (q (q (w 0x1bc447b868f13ee 0x1cdc21a828909e6 0x14fa359c8190f82 0x8dc1af4497892e) (w 0xe44130830f06bf 0x23dc34789f70522 0x10d414484f30de2 0x125c3cd87af0e62)) (q (w 0x280430583250d66 0x2f3c66d42918a7e 0x19b40be810f1d7e 0x12421a84f30de2) (w 0xa443d2873b108a 0xdc429f8a011cd2 0x13ac60681a302be 0x1aca024c025094e)))))) (q (q (q (q (q (w 0x57c3058325165a 0x191a148c53f1376 0x1e843dd87311652 0x14fc50082910f4a) (w 0x39045648d6e8523 0x125e2a986cf0e26 0x98418f831b06bd 0x23dc34789f70722)) (q (w 0x13ac14881a286bf 0x12665c80250092 0x3972148c92b0d4d 0x3dc07c82f90d1e) (w 0x10cc27989070de2 0x25dc18783110722 0x3de14584331e52 0x15bc10f82d50c41))) (q (q (w 0x3844068804081f3 0x269c19d833d02aa 0x129c60684e71e02 0x259428e8b068083) (w 0x25c744817c81a3 0x1edc79d8887117e 0x10f426f42d58f26 0xab42ec82f98b46)) (q (w 0x18a476788030aea 0xc467448c5e861f 0x32dc423864790a2 0xb5406887830f4a) (w 0x3cb402080f9061e 0x3462538c0d09ce 0x1aac4f58a470b25 0x3e6219828b0722)))) (q (q (q (w 0x1ace41085ef118d 0x24ae7088f030681 0x3e440785ef10a9 0x24ac4b285270d66) (w 0xd0c1b78f01134a 0x129c7968c0d01a2 0x3460c8819709ce 0x225c1458f0b1261)) (q (w 0x205c4488041061e 0x238c3538669094a 0x1eb427389d902fa 0xe447478f1a8083) (w 0x224402083431e12 0x5f447186a710c2 0x25c3d684e713b2 0x65c06888490f5a))) (q (q (w 0xa441c940418322 0x3e62168e8681a3 0x2a6c27984f101be 0x1ab4471897302fa) (w 0x3e427840df8d4e 0x1fa407b40f989e6 0x3ca418a8875115a 0x317c47185fe81ef)) (q (w 0x3dc40a877f104a 0x3de04b84330516 0x2a6c279811309e1 0x1b9c1408285071e) (w 0xc5447180d10d4e 0x1f8445288c902fa 0x1e4c410886d1e76 0x11e417c4113812e))))) (q (q (q (q (w 0x18a440185751d9e 0x188421e8a228523 0xbe62b38ea70c4a 0xa42187c5eb0f2d) (w 0x2c746d64291855a 0x188413f82b304c2 0x29f44618f1305f2 0x199c33489c7094a)) (q (w 0xa4404b888b18be 0x139c29f830f0bd6 0xacc2eb8c3a887b 0x207c2b382f90c42) (w 0x199c41189c714fa 0x1dfc4128c5f0bce 0x44c148843d102a 0x14fc273809701ee))) (q (q (w 0x2b1207bc9bb1346 0xe44356811392e6 0xc5459a42918516 0x208479d88c902fa) (w 0x17fe2168914887b 0xb8c2348281085e 0xe3c1c884f309e2 0x197c35386e702c6)) (q (w 0x317c0f4866711c6 0x1e5c4458dad022e 0x25c43a88ad0fd2 0x11a414085fe8d67) (w 0x2a6c27984f105c6 0x1b9c0b1838f0722 0x199c471865f0d4e 0x30ec62f811703d2)))) (q (q (q (w 0x1f0440888150efe 0x25c35985eb1032 0xdbc1b589bb1346 0x14fc27380f70686) (w 0x65c0c88041137a 0x9629f80250092 0x129c07385c903c5 0x1064b2830b03f2)) (q (w 0x117c024c94b0915 0xb3418581f90082 0xc1c25389650346 0x944f384eb09ce) (w 0x43401c81e28083 0x181c18581f91e62 0x65c18384a712ca 0x3e2020c0250082))) (q (q (w 0x97431d86f11536 0xd4c1ab80d1063e 0x98a073c0970686 0x1a9c06f89030046) (w 0x25c073839112d6 0x10d47888c2081bf 0x1c12073c74f0f76 0x35d207bc25d0de2)) (q (w 0x1ab44b984f30bee 0x3dc06883930686 0x99207cc4eb1402 0x1a1c101825d839e) (w 0xb8e1668de313fe 0xb8c234c5e70e99 0x1d442fb83430716 0x13ac50080f90512))))))) (q (q (q (q (q (q (w 0x28040738d590a7e 0x3e647a853f09d6 0x342073c0e71135 0xa2423440d181ee) (w 0x13ac5008add01a2 0xd7a068c3710a7e 0x3446ac40f78512 0x2b7472540d189d6)) (q (w 0x9407c80e701a2 0x13ac50081a30082 0xefc55040d18a7e 0x104068893c81cf) (w 0x18442d5821481a3 0x265c35386e71692 0x317c33388e3138e 0x2344445879706b6))) (q (q (w 0x394207cc8751136 0x233a10ac5f706b6 0x2b7472582150bce 0x3e6273809701f2) (w 0x13ac07c84090f59 0xab41598dac81f3 0x232478985a31e2e 0x29f42798ac50856)) (q (w 0x199c47189c70dce 0x226c445879718be 0x85629f80970c52 0xbe2171c5e71111) (w 0x231c46080df04fe 0x2b143f288711152 0x271c37385e714fa 0x394462f866711c6)))) (q (q (q (w 0x33c446040df812e 0x271c2f38a7d118e 0x7d47288c5f0cce 0xc1c6e1830b03f2) (w 0x37c1a1836f0522 0x2b7404b8f2d05c6 0x85456e8e4b09ce 0x1ee206fc53f09ce)) (q (w 0x1eec56e82158bce 0x10429f80f901be 0x3440cb802509d6 0x179c56e885481a3) (w 0x9402080d110ae 0x10621a8c48804b 0x2672068c737104e 0x98c1a9835703da))) (q (q (w 0x1a3435683910726 0x3e61bf8dba81bf 0xb8e1318a090659 0x98a15bc1fd056d) (w 0xd4e34782f98fd6 0x1ce421a84f50de2 0x25c11e8781032e 0x122c073868c847b)) (q (w 0x181c0e78d4504c6 0x11ac406830b060e 0x39e21a8289094e 0x8f427985fd11f1) (w 0x8f407b8c20847b 0x39c41f85eb101a 0x20cc39c8289086a 0x68c0af8a010f8a))))) (q (q (q (q (w 0x1a9c78640e789d6 0xc0470340f7894a 0x22341a586a305fa 0x3dc413423d902a) (w 0x3b1c612866911c6 0x3de21a8289047a 0x80c36584971719 0x390c334866d103e)) (q (w 0x11ac40a8ec71caa 0x18a4144843501ee 0x13ac50084e71e7e 0x35140fc804881ef) (w 0xc1c4b286070616 0x14fc25380f70093 0x8f6578873681ef 0xd5e33484a505f1))) (q (q (w 0x25fa1afc34b0bed 0x10d45cc438b886a 0xe4419382608813 0x5f420486ad0d1a) (w 0x3b1a1c5c2890716 0xd2c754435786ae 0x17a43a344099316 0x3dc1c584698e9e)) (q (w 0x9429f8a0101ce 0xc2c65440e789d6 0x19a42528263039e 0x21f43a18ec70512) (w 0x14fc50080e71062 0x39e27384eb004a 0x210207bc5f1106d 0x37c13f8f231d4e)))) (q (q (q (w 0x1f1407e85f301ee 0x13cc21586411066 0x37e62f88e30dce 0xe4411b82e11879) (w 0x3a9c13f82610726 0x124c52f86b91082 0x10bc41d80df107e 0x2b1441c842b085a)) (q (w 0x1b9c53e84f309e2 0x238c4e384a50d4e 0x25c62f86670cd2 0x20ac419882f0f02) (w 0x96c19740df8f8a 0x96e356869f0722 0x3cc459880390219 0x17c440a83070616))) (q (q (w 0x221c4b286071106 0x129c3c483490522 0x17c43c7438b89ce 0x2064348446b8efe) (w 0xa1416e85b105ee 0xcb40b180cf0502 0xd2460c8391071e 0x271c4c5865f08d6)) (q (w 0xb7647186a70cce 0x122c02180390791 0x181c7988d45021a 0xe2c09482dd060e) (w 0x14fc04b8e25094e 0x10b403b403989ce 0xca427981650412 0xc1c61b82bb0c92)))))) (q (q (q (q (q (w 0xe3c40a82810636 0xd2408a85eb0722 0x222c43f87d10f12 0x1a9c333898b0cbe) (w 0x25c71288e30dce 0xc3c3bf420989ce 0x10ac753881e85bb 0x29f421e827f05ee)) (q (w 0xe441c7832d09e6 0x44416e83490522 0x1a9c33389c71316 0x389409488e30dce) (w 0x13c41f38e7a8223 0xe3a187ca9b15c2 0xc3c61b831b068a 0x1e143c6877b0f2e))) (q (q (w 0xc3c1a48eba861f 0x824094811105f2 0x129435386e70072 0x19a4471898b138e) (w 0x37c04b8e250cce 0x139c27580250a7e 0xe607381970162 0xe3c17b8307102d)) (q (w 0x262c353832d0576 0x3b1c1a4866711c6 0x20c443e878b13b2 0x14fc07381970072) (w 0x1e8201cc4e7004a 0x13ac25384410092 0x13ac01280391bf2 0x1b6449d849c8073)))) (q (q (q (w 0x10d427940498756 0x12206fc8490e76 0x13cc278842f08c6 0x2b841f388431096) (w 0x37c0cb87831832 0x199c47189c70dce 0x1e9465b8847127e 0x139c01c88491052)) (q (w 0x3f4012853f09d6 0xe61018264804b 0x183430884051679 0x37e16387cc8093) (w 0x552073c21d067d 0x3ce2088c0070012 0x152a104c38f1262 0xc3e3148ed1043e))) (q (q (w 0xca60088dc31b65 0x39a1c5c7871255 0x149c45b40e786da 0x10160e781d30402) (w 0x10f600580151c89 0x168a220c2ed0f0d 0x132a249cb7118ca 0xebc1d283ad09ca)) (q (w 0x240ae4497874e 0x4a440644cb800e 0x168c15b859e8b63 0x136c2bc42b78c52) (w 0x35a4304457986fe 0x17fe3c38b7a8b93 0x148a324ca131185 0xf2217ec2fb05fa))))) (q (q (q (q (w 0x1a1e2458523800e 0x3a5a32ac65501f5 0x199c471898b0d4e 0x15bc1bf8d0c8d47) (w 0xe6c1ce8aba8d67 0x1dee3148bde8e0b 0xc0e195830304c9 0x4ba3c6c0291661)) (q (w 0x4be06686330cb6 0x3142319c3eb0f21 0x13ac240465b8c52 0x12dc22584b48fd7) (w 0x18a42b48aea8897 0x23e6163833c9007 0x1b0248ac7091835 0x24ae008800b002a))) (q (q (w 0x26764f286291dc1 0x4400580150d75 0x1df60fb877c9377 0x18a42a582471b2d) (w 0x16f475185be93ef 0x4c1d28af69413 0x1c1c2de4a5f8752 0x152420686249537)) (q (w 0x18a4056862913ee 0x2bae553852a9543 0x10d42d182ad0e75 0x1812578c6290856) (w 0x12ec3124af78ba6 0x12ee314854913ee 0x2bc256cc20b15b1 0x2c1e21988530aea)))) (q (q (q (w 0x183225dc4bb1541 0x9147084aa1931e 0x992594c1fd163b 0x3b1c3da4b2d812e) (w 0x2cf60c98024966b 0xc425a4c11502f9 0x25c62f4b7b812e 0x2e664c484b8971b)) (q (w 0x2f7e1f581171645 0x12ac50481c30a5d 0x11c4d285cf0152 0x1e4404b8b488957) (w 0x38925f1c8390f6a 0x2fc641787ab012e 0x307c38384ab11c1 0x116c24544ab804a))) (q (q (w 0x30ae4bf8c5e9837 0x268c16e84e716d2 0x36b2624ca01187b 0x343a628c37906ea) (w 0x1f3262dc1c706ea 0x32a615882ab0f0e 0x34ac06fc2ab01be 0x23826acc3671342)) (q (w 0x34ac60f8d591016 0x1eda255c4ab004a 0x98c0be8d599bea 0x16fa6b7c68f0cda) (w 0x36ee1748db385e2 0x23443cb8c5d1115 0x27d262ec83f1186 0x23443cb87bb022a)))))))))) (q (q (q (q (q (w 0x1c1c6dd4df5907e 0x17c47234dbb870a 0x19ac2e982b11876 0x27940cc8dbb072e) (w 0x2fc467a8be29877 0x1bc4373866d0d8e 0x168c21584e709e6 0x30ec155839704aa)) (q (w 0x6642558c1f0c52 0x940c9819d1402 0x317c5f84c3b8a7e 0x17d450a880c9b77) (w 0x1b9c62e84f10bd6 0x199c471898b132e 0x35dc4d184e71b76 0x280461d8c491aea))) (q (q (w 0x940cc819d0326 0x22fa50ac4ab0a7e 0x1d2a61dc83b0416 0x1ce43a48751125e) (w 0x210449f87bc9893 0x30ac712878098bb 0x1bc43368bf10fd6 0x280477484e709e6)) (q (w 0x28540cc819d0326 0x2c4250ac53f004a 0xed41dc850b0886 0x72c1b080de9c0f) (w 0xe2a06fc361072e 0x357c4028e4589ce 0x66447086291b12 0x381c6544e478326)))) (q (q (q (w 0x67406f8e47072a 0x12ac60f80250c52 0xa343a840df942a 0x265c16a86111e6a) (w 0x13cc2e3851d0dd2 0x139c774866b12ca 0x280461e83970686 0x7f44b24c1f9dd2)) (q (w 0x24942404e478572 0x292c08784f30de2 0x280461e8c1f1c8e 0x6640ce81931dd2) (w 0x942558a1501be 0xc4443e40df8a7e 0x1e2c3d68a0109ce 0x22540cc819d0326))) (q (q (w 0x37e29f802501be 0x2212255cf2d0f0d 0x1e4421a8c2b09ce 0x17fa492c7b50e92) (w 0xc1a2ffc1cd002a 0xecc4f48a159716 0xc2c0fc81f71c26 0xdd42ff8199033a)) (q (w 0x18a46c4839706f2 0x6fa4f4c0df004a 0xebc239846f15b6 0x21c1fd84df00e2) (w 0xbb431186210832 0xc1c0ab830b0586 0x139c18384ab09ce 0xe5415582b1045a))))) (q (q (q (q (w 0x64c055819913d2 0x21e01280df033a 0x1a6a0dfca011249 0x13d470e86f10416) (w 0x34c5bb82d6845b 0x8b4248810d142a 0xaec2ff81f70e0e 0x139c1838f2d0616)) (q (w 0x64c04381bf1dd2 0x14fc06f8199033a 0x941ba83790686 0x70c0e382b8845b) (w 0x12ae2598262872b 0x2804259c30b039e 0x6740438ee90326 0x8b41cb827f0a7e))) (q (q (w 0x432043c02501be 0x275c253830b0f1a 0x16845b88443076e 0xba42ff82550b46) (w 0x18a46c483071abe 0x37c0ce8199072e 0x277a116c087004a 0xba41c281c104aa)) (q (w 0x3624043822d060e 0x37c1cb81990c52 0x18a4703422d804a 0xc1c176866a8d37) (w 0x179c72b883c8f1b 0x98c344898b1bea 0x2dd41858e3f039e 0x28040df878d09ce)))) (q (q (w 0x17fc0cc81930a7e 0x9fc15582b10d36 0x9406f819d045a 0x25c3d1422d810e) (w 0x249673e8b608f1b 0x1eda4ebc19d0049 0x27a63d187bd125e 0x199c4c5820b0605)) (q (w 0x3212181c669094a 0x324441d4adb8416 0xc2c15d81cf15b6 0x20ea5c5ca01060e) (w 0x2b6c48188411bee 0xc2c15d81cf04c6 0x28047748b8b060e 0x1717))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,411078048925814595148352666896638757109794),(18,122608432824473),(27,3122240455364105195389349438561857214248787978),(28,1360181098864492558),(32,4612122903329330552849),(34,7822338328240803946633),(35,139104932995265),(36,63140865388219903370051411937302478914),(40,2535548817783202240660741470543901),(41,7160000095048313897303615301951504),(43,747805852612901954708832616486),(44,100957481266341228285886534),(57,386577385510921004679042050606237191643142),(58,10478160494420411228179),(67,76473192171256774533521505),(84,139104933011688),(85,95668115996815),(86,8781713157805590659276),(96,3579078221850168516630),(104,623976791237723302306901311535),(110,126037453485817062244982810),(111,1053964920566431897),(114,874015894238677117328211329053),(115,842268248611438731),(123,12482723895),(124,1139543211641249949),(130,3166841945927421368051857362902655245186474010),(131,16040878255),(132,136355885326525),(136,981871590655615111),(137,28790628449),(141,9335174031210079281335),(151,1683603422718953213516427619811334),(152,1825580289944514897476308764278790),(171,981886983952629915),(172,878304192523108507),(192,18136064199188363872485390),(215,873790146729820294),(216,873792345753075846),(217,873796743799586950),(218,124804368777350),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(223,579423341829875252235319648303),(230,107214464712872),(232,2089335797133173826439968242941962),(235,10847144912192706764806),(237,788223404620783751),(240,100067236446375),(241,95668787273862),(242,100066833784966),(243,481935191867383830),(247,1621361843598065703),(258,2170465435547780508135207559380998),(260,96723363809133160428929071),(264,163425616307353245215308726278),(265,777516413555760094553181634604),(266,133051511152670),(277,837765199746654346),(278,72846414712412887009402977),(279,1053937981860438154),(280,71939831077705953421156518),(286,136351656837136),(289,9298248970029465772060),(301,129357461045743320324849679),(302,1360178899841269774),(328,508960088569380911),(347,596758433787095266784433242256),(351,11289920813158069854226),(356,1099011913835520147),(361,837769598330101906),(362,72544183234975837207789615),(363,1089973376486105234),(366,136351656935452),(369,148570638214975554762364370958),(371,63140865398124028221031240494364557378),(377,76473598022154291630325941),(380,1360187696001441806),(382,256735418551492639),(385,86747179547598770418343950),(391,8670987650767372263578),(392,481935189988319246),(395,1116998270905163831),(404,626466575550026989830371754123),(425,1950159247186976782),(426,123617277192009961460531234),(427,55311713820529469329498126),(428,12885426231),(431,563016480384884795),(453,564566551271195428713596698780),(458,1080963428250927248),(469,14794739153262386675778),(482,1468229558448218118),(484,13423403142),(488,124523196739434889154707464),(492,133605361328329),(504,12175328519691929477130),(507,9187577560622870315190),(509,128657491853515),(510,119860459298954),(511,128656552321162),(512,128657491845258),(514,616547338535794468622944296999),(515,1085473625216540847),(516,126039482375444899868139551),(522,76171219038350535755694252),(523,1661890389269217327),(542,8412526040113757683728),(544,1103507265045233832),(546,16107839632),(547,76473745672675772358877330),(549,856689267492555752711668318214),(551,1522279351851835410),(558,8966117539350199099539),(559,1089990970819895442),(564,16644177936),(565,12215091228),(576,12215107614),(579,136904097546441),(585,8892402629995314675856),(587,1135027515708113050),(592,1026940025743884441),(594,3481903),(596,75264524628587072376348825),(597,3579028664661276147726),(601,6751945224125237551118),(605,76473266012298258421334190),(606,9335174031210683580598),(613,981886983952621703),(615,9335079443522806939842),(616,8412710713539151020189),(624,138553297944732),(625,508966138030858287),(631,1139516821147631786),(635,209463475372112),(636,133597307232307),(637,119853948862539),(638,9335174030106943537182),(639,1982691),(657,13423403147),(661,75264044959202359117365417),(662,136355549880488),(663,131957033337000),(664,136355079848104),(667,13356005721448725102666),(668,13355929156955920621615),(671,1425454),(673,15906463915),(674,591806371546135859858295660754),(685,2535581007851665260734022372622370),(688,118761350299782),(689,13429788191944845393964),(690,2515296122368525333366585419956258),(699,5050916750347700426100897631043757),(700,139101979648157),(701,1135039063399415980),(702,1080994218401956012),(703,623994626362167588914137374928),(704,1135039063399170220),(710,106696891032385978597474384),(718,8597124086889448800398),(728,6863008500583537827867),(740,136903694672041),(742,13724918087124272185396),(750,3579028674007930372125),(751,9150688575525389566132),(752,508963939007725616),(753,11843057419692470886414),(754,1135043461982617780),(763,563016480384884796),(767,1026921332435419304),(775,14020646961053199835196),(778,1032479775975996666720129867802),(781,1139543212648317098),(790,14351864145614343323654),(791,1860046026913169450),(792,14499438098204019736582),(793,1053928080819183644),(794,8781708621766947094667),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,1878104952422088730),(799,37783101309046965024546833),(800,3514655),(801,3547451),(802,4612194984015260434492),(803,70729244407042863731548174),(804,9150639005139001606187),(805,3350797),(807,3514641),(808,1445681871819423758),(809,3186967),(810,14462490561363849658374),(812,3547417),(813,8670987650769452613770),(815,3416349),(816,3514653),(817,3547421),(818,3023135),(821,16712106137),(822,3547423),(823,14499591230488700059682),(824,14647165183078376472610),(825,14794739135668052885538),(826,3187015),(827,3186983),(828,1116992773347090489),(829,11031603344631304355874),(831,3350823),(832,14942313105852063088706),(833,2150183021712667094620374800023562),(835,118761350299787),(837,1139536612692541596),(839,3547439),(840,282280554095039643588122443794),(842,36272091640008663909163026),(844,3383611),(845,9298244509318040510608),(848,229264080216124),(849,10588723865274370416666),(850,80273610948675),(855,4169432579004432842800),(856,711649014735487006),(857,9335174031210683146397),(858,80273610948710),(859,1089951383434608754),(860,15052993570294320398402),(861,1080944184179867760),(864,702641815480746012),(865,3187019),(867,3383631),(868,80273610948663),(869,3481935),(870,3514703),(872,34458075586179676921987090),(877,563013729458290744),(878,131957033336999),(880,3514715),(882,1116972981198831736),(886,1099011914909311159),(887,1053922586415644778),(890,2434149150677748454006948261855266),(891,4612194984014522056752),(892,3416427),(893,481939042305982506),(897,2271899778577775247328590166507564),(898,36835720118286),(899,1917155),(901,1121529913046130869),(902,37783101309056312417058864),(903,13577366650333239771233),(906,297140974714950986839901093940),(908,2842959),(909,1292566082363998234),(910,5111781311226268831379221902885064),(912,3579078221851175378975),(913,11585118278274758623261),(917,1121529911972389045),(921,2974049),(922,76473745663674071132086466),(940,684627416971264024),(957,8892389112049942503569),(958,11678310537),(963,1026919683100868776),(966,837756396002205711),(974,8892402621749313249456),(975,563012083009781857),(991,1949915),(993,819735405792378934),(995,837749804301860922),(997,864771402066083904),(998,8633923006042299809964),(999,8633918497494601515146),(1001,981864992377716826),(1003,80273610948704),(1005,1053958323832209555),(1007,940939008840169667375252856914),(1009,109411771653769707727052827),(1011,190767348006926),(1013,14966767646),(1015,1135006073687965820),(1017,1441220604597829685),(1018,864786795631353905),(1020,819754099772031079),(1022,1094478076094898330),(1023,1121529911972421813),(1024,1071985919098724522),(1025,8892389112049741201553),(1026,106115422879917),(1029,1139547611231813809),(1073,133605831188693),(1085,1134987379708313724),(1105,1053941280395296874),(1129,133605361385670),(1130,783705507583754289),(1131,1504264404458881094),(1132,12323542065895017365574),(1133,16107118704),(1134,16644964464),(1135,1026942225639678146),(1136,2031798),(1137,3383583),(1138,2629919),(1139,136347026006112),(1140,136349643227225),(1141,2398346971951317467150),(1142,157784281153584),(1143,1117024659184681049),(1144,1288079525166702614),(1145,10201538584),(1146,2031712),(1147,3547457),(1148,1094478076094881946),(1149,2398328957551734079502),(1150,103366643826715),(1151,837722313356206107),(1152,1117012018828288152),(1153,3383599),(1154,19261038680),(1155,508960087361183766),(1156,3579064711049407283214),(1157,136350045888542),(1158,3579064711049407315982),(1159,1589803657770450970),(1160,1080943082252017745),(1161,8228094636420488282251),(1162,1855611147165237296),(1163,991328),(1164,130857723322563),(1165,16644915306),(1166,1094496770007457994),(1167,1026940026280878283),(1168,8781442908839042203787),(1169,4787213233618450788608549353701516),(1170,61149356044972459494460272009263054875),(1171,1058448728514674830),(1172,103366643630123),(1173,8412526040113757782044),(1174,12282355847),(1175,309519165923712734181814820878),(1176,1441214007528063023),(1177,1734183115005848895502),(1178,16644522042),(1179,12282380327),(1180,1585329197751664657),(1181,12885893184),(1182,16644571200),(1183,1288079525166702606),(1184,11142315338119512449038),(1185,8965991420966902775942),(1186,14630723674),(1187,109962371203209),(1188,14899880137),(1189,109413085282471),(1190,14027382918),(1191,1062978716488294539),(1192,1085496714558021771),(1193,166578092195854),(1194,133605831123122),(1195,1288059732078305294),(1196,4611978784841981575194),(1197,4611978784842518511658),(1198,86321931223104),(1199,1139543212648366288),(1200,122060556427459),(1201,157233317142550),(1202,16712007833),(1203,1139547611231568050),(1204,9335137999664885547210),(1205,2398346971950243561486),(1206,851266649557827642),(1207,3121505),(1208,4969668254878025504561819802009630),(1209,3514721),(1210,2892097),(1211,21542740048),(1212,134706416558269),(1213,2951812344557387202574),(1214,2951794330158877687822),(1215,19261038672),(1216,3121473),(1217,436897546729127984),(1218,3383643),(1219,2892123),(1220,2842939),(1221,3416379),(1222,5132046388762307026720897019256989),(1223,3121499),(1224,1414228693312036890),(1225,16980418780),(1226,3481963),(1227,3416445),(1228,1121529912374952103),(1229,977381181140508729),(1230,623997044324437722124363571345),(1231,14315123807345938333762),(1232,16980418748),(1233,136351656951838),(1234,139104933011672),(1235,103366643826827),(1236,1589797059895312398),(1237,1589797059895279630),(1238,999899732389216390),(1239,999895335215251595),(1240,999901933358801035),(1241,1818819),(1242,436897547735842830),(1243,1062978718233223343),(1244,53331683229710),(1245,8855464075063215849584),(1246,16644489312),(1247,132504104698031),(1248,1139547611231699122),(1249,2398346971951317434382),(1250,2892111),(1251,3416411),(1252,2744607),(1253,157785287868430),(1254,4422065477593258662771390460035211),(1255,1134992872366907451),(1256,837755299443515453),(1257,8929061886975671803965),(1258,5111783787106347393132571506639020),(1259,122607224692881),(1260,981870487116439579),(1261,16309330130),(1262,71938244446044782645862559),(1263,74962293218737005824180392),(1264,837756402579324955),(1265,869297544702107818),(1266,2040037),(1267,12550856851),(1268,41875550106091177529371455989481717774),(1269,3481969),(1270,1914091971019407408),(1271,1071985917487980717),(1272,1135039063399211180),(1273,3383659),(1274,94905289007684416478355482),(1275,71335294344913888814252206),(1276,1094498968963309715),(1277,981884780365078567),(1278,7158151948349799022735),(1279,133603213631654),(1280,86871082655759),(1281,940931152814860793854227390524),(1282,11142315338119445266446),(1283,71939720181062681064751242),(1284,9003105606937009897652),(1285,65894427063243929910730890),(1286,76169447916702588443394204),(1287,623994624701744420907103101084),(1288,9298244486775166017692),(1289,9150422825756194070571),(1290,7969948303579313021064),(1291,37783101309035418944249882),(1292,1071985919098314891),(1293,8892402629995381784720),(1294,1071985919098216587),(1295,16617195810009183558124995084640542726),(1296,1139544861982597307),(1297,1103503419372044444),(1298,138550679928935),(1299,1139544862318485724),(1300,1360165705768886314),(1301,1071960626908471438),(1302,13355929156955450859567),(1303,71937949244090909535092874),(1304,122060489121946),(1305,71939646493174924548374592),(1306,8855301942176215605295),(1307,1711436585461702716),(1308,133605361270938),(1309,13577366650333239574576),(1310,7084252354570109820987),(1311,122059884912775),(1312,1026942775663935692),(1313,74962293218737005824442568),(1314,842273747780214938),(1315,16711876713),(1316,1094477526070542490),(1317,106115422855322),(1318,76473450479740094625972418),(1319,1950091627960090650),(1320,133605562736856),(1321,9335110971468977643707),(1322,360328654200455182),(1323,136905573867689),(1324,14899888329),(1325,8154384215269987958920),(1326,8781519470030828453931),(1327,1085496715900305582),(1328,3579078226246335963158),(1329,999919527894032538),(1330,1094498968359362743),(1331,12282405011),(1332,2842911),(1333,2213875024314985824270),(1334,247615514018863101733507317766),(1335,1292566082363932698),(1336,139104597278893),(1337,8634076146574324023500),(1338,1441220604597829661),(1339,8892402629997260972201),(1340,436897547735875598),(1341,409868251980619798),(1342,1558304301049438237),(1343,596759038582087010818897346733),(1344,134702725243019),(1345,436897544447148049),(1346,1288061931101593622),(1347,23287570520),(1348,436899197540253722),(1349,7464753750029814604696945645330446),(1350,436897547735875654),(1351,27649646680),(1352,16712098005),(1353,1657386792527921249),(1354,8966176068551893532811),(1355,71939757254709658328088714),(1356,3579078222951089659935),(1357,134156727959762),(1358,193522167455769),(1359,97318457368710),(1360,190773656977516),(1361,27918082136),(1362,563013731606003772),(1363,139104932790485),(1364,12282306695),(1365,508966138500882520),(1366,4612172442925298835504),(1367,563009331411771448),(1368,12987593326259443466337),(1369,27649646672),(1370,73450914385104509913620614),(1371,136904097571026),(1372,4612122915974116999197),(1373,333304857412976654),(1374,229256563884092),(1375,11843931153757664575536),(1376,4612172460518827057181),(1377,14899888217),(1378,23623245921),(1379,13356163207),(1380,13577312604388260847663),(1381,27918213217),(1382,25569402977),(1383,9003105614084372316335),(1384,9039931532844889342146),(1385,436899197540253770),(1386,977397124126433354),(1387,1139547611231781084),(1388,94904624852840169098043423),(1389,32340979549720044529565710),(1390,16308986039),(1391,1499187),(1392,1558295503815794719),(1393,16308953235),(1394,8670969634721743126733),(1395,9298276039463033012434),(1396,1441218405574606873),(1397,76473745596113478644940969),(1398,16175161566),(1399,136905573965977),(1400,596758433787023198739866722368),(1401,53331683262478),(1402,53331280257041),(1403,136905507012789),(1404,8191340772507713495179),(1405,74962293209729256813887688),(1406,5132051340522759500811255714250940),(1407,190225914224722),(1408,851278747542053002),(1409,173181470933052),(1410,157232243359761),(1411,76472786203268412481347648),(1412,950312853796749386),(1413,134156727894235),(1414,34155954843252463258296337),(1415,14497136799),(1416,76171219038350535755956428),(1417,1292583126337929242),(1418,1860048775021150222),(1419,4612172457219889520669),(1420,126039482614154373561286682),(1421,134156726722611),(1422,1026919682966642856),(1423,360328654200455185),(1424,981886983818403975),(1425,508947441903681553),(1426,4169374028910339285009),(1427,1139540462862344379),(1428,1049464069583937707),(1429,4612122915974117023792),(1430,1360112928808026143),(1431,114856845266004371936616508),(1432,9187564044322335940742),(1433,896266359129325582),(1434,86446829890299503409848367),(1435,131957100626094),(1436,76171182144862937690120394),(1437,71938244396500788295458962),(1438,122607224742041),(1439,1288061931101593617),(1440,1139544861915447469),(1441,4612203982417885093917),(1442,14899937363),(1443,16711876725),(1444,1288061931101593614),(1445,14161469587),(1446,1139543212648267957),(1447,122059884716167),(1448,8781713157805590683853),(1449,190222692999250),(1450,190229672452187),(1451,12323893270796965593160),(1452,98832305488410670100766730),(1453,14497235103),(1454,9335079443521531822237),(1455,190229672321098),(1456,8855274911783164182555),(1457,229256563949676),(1458,1711436585663078507),(1459,2271899778577775211286597128749090),(1460,136354073067610),(1461,190229672321050),(1462,102816619479187),(1463,1085498367919333575),(1464,1085498367919333552),(1465,28790497368),(1466,16308953269),(1467,139104530219221),(1468,1139544311555612853),(1469,481935191062077469),(1470,1085496717980950733),(1471,193521630584920),(1472,16309248216),(1473,21542740056),(1474,8892402629446632841386),(1475,1094495119531548811),(1476,8670969634721742938251),(1477,41875550106098735197600205755298316335),(1478,1288079524361396253),(1479,76473192009122789901680778),(1480,1139516821147566234),(1481,3579064702804949336093),(1482,1135043461982617789),(1483,9335137998014745559241),(1484,1418683915904303130),(1485,851282596369686674),(1486,12282192019),(1487,1058449279075721355),(1488,9298240007917838819515),(1489,1139539910891774106),(1490,1058452027854921882),(1491,1292583126337576989),(1492,2434178864865468816020628893401122),(1493,1071985917487882413),(1494,122060287844487),(1495,8892402629995650359441),(1496,1139544862318362829),(1497,16712106073),(1498,1504321033469116496),(1499,8892357580805304238225),(1500,1121521666105114818),(1501,136905372664009),(1502,14020647011082119422011),(1503,9298280542512233480372),(1504,9335124487215729164461),(1505,76473302905787504613982402),(1506,1441220604597854264),(1507,1441220604597854256),(1508,1139547611030003880),(1509,1139539913106481325),(1510,1135041812513849533),(1511,136905372663977),(1512,2398346975798534291481),(1513,75263601827462591728590928),(1514,9187451394953929646177),(1515,14899888199),(1516,8892393620597372199057),(1517,23287701601),(1518,1085495067303846033),(1519,4169446095848346984465),(1520,136905506881717),(1521,86446830016428884641005615),(1522,436899197137584202),(1523,1589832798117167152),(1524,564567761377705758646892470426),(1525,1711436585998639164),(1526,995415378108162204),(1527,123616834470152191827386402),(1528,86446239720618525935222831),(1529,282280554205729115229634494482),(1530,1026942225639629000),(1531,133605562712211),(1532,1121529913046376658),(1533,136905506963669),(1534,15638184137),(1535,1094477525197996179),(1536,133605830336563),(1537,1089990971155439762),(1538,9150562458240732618909),(1539,4169432588351825379376),(1540,4169432588351825117201),(1541,1562782060006162458),(1542,139104932790453),(1543,3357640720226848071705),(1544,12953550897),(1545,1135041812513931444),(1546,1135044011537268916),(1547,4169450602750334599185),(1548,1558295504352665629),(1549,133605159911571),(1550,1022419931495751815),(1552,28991823952),(1553,1860108706390867982),(1554,4612122911576070512688),(1555,1711436585125765149),(1556,544988885588344857),(1557,3579078221848289452046),(1558,123615100291544634567647238),(1559,1711543788650373173),(1560,117269494144196338226946082),(1561,122407096840658888262115334),(1562,1441187618846318617),(1563,122105197422654854925770786),(1564,175934544551984),(1565,8855491099955487432747),(1567,986391685037899933),(1568,133605831155925),(1569,1139513521471725722),(1570,8781442908838773792903),(1571,1058449279075868826),(1572,41875550224941885146564326238527291406),(1573,8892402596458196713614),(1574,1139544860908757171),(1575,6899902026121131114550),(1576,9335169500120178032760),(1577,1094478076094660755),(1578,128105319817359),(1579,601707171482019217629267410998),(1580,1121529913046163637),(1581,9335151511563211907253),(1582,86447494099215536037257230),(1583,1288079523287638030),(1584,626466576841461225469494444186),(1585,1139547061341249709),(1586,114912589840528),(1587,9298023808193931870364),(1588,9298023808193931911324),(1589,8929224050653628252306),(1590,8966135548799832473746),(1591,71939720181062681064857742),(1592,14899888271),(1593,14899888262),(1594,122060488728710),(1595,133605831172274),(1596,133605831172277),(1597,16616688737389691836617105506075492358),(1598,8966135553747634798738),(1599,1135035757280059467),(1600,71938244391981243870298246),(1601,1135039063399309484),(1603,16912924796),(1604,8929061901823105974406),(1605,1067474622353146012),(1606,9335151499467107565724),(1607,5132053817913626334644123978662043),(1609,1876088),(1610,1139540460714762419),(1611,132504104689837),(1612,133055739748507),(1613,623994324130717185555184304282),(1614,12282093703),(1615,8929061901823105974415),(1616,6973162020229423120398),(1617,74962330040157662057005202),(1618,11806479192865622056977),(1619,130872971751863002314694698),(1620,4888640139334331138165801559138478),(1621,564567459146241844491674910864),(1622,1121521666105172172),(1623,1121515617113063580),(1624,508960090112999438),(1625,12886392896),(1626,1504264404458881038),(1627,864777994169081871),(1628,1491040),(1629,1657386792259026961),(1630,16107618416),(1631,19647110851798349423779854),(1632,1089970077414260850),(1633,8412584591307564245127),(1634,73147133340642768407642226),(1635,564559297937638673671957897362),(1636,837768498281513018),(1637,409871551522095118),(1638,71939498793112749145948328),(1639,846779545692659851),(1640,71938244450550581296488618),(1641,71938244450550581296488621),(1642,10671571086),(1643,810742502202261534),(1644,76473708734137883092770989),(1645,864790096045736000),(1646,100617260753031),(1647,7084337941660231131200),(1648,1085464278964977830),(1649,7084391984856363483200),(1650,102816283992218),(1651,8634076146023963771018),(1652,9150287705671201398812),(1653,9150566928848098377817),(1654,136355080028328),(1655,227054520451086),(1656,1139543212648366256),(1657,1504261105521393734),(1658,1504261105521393678),(1659,133605562146950),(1660,8929224050650675036295),(1661,999895335215251591),(1662,96217939001479),(1663,986391134476787871),(1664,8670987648018593210506),(1665,824246152782291087),(1666,986391685037899935),(1667,15704416362),(1668,67101803171706582932209798),(1669,16175194339),(1670,1139547611231781052),(1671,9335151511563211866284),(1672,8633787863964255625246),(1673,36574175493945280184918033),(1674,6494042137350181625991),(1675,76473265980763713637466300),(1676,136905574187175),(1677,76171514204273411884482727),(1678,117112015749264),(1679,1067475718978773158),(1680,981871587366625310),(1681,589330187723269991831885406374),(1682,8892141388778314014750),(1683,16443531443),(1684,1139531114798727325),(1685,139101174456496),(1686,10604142622),(1687,7490215850328657715346),(1688,1139547610761617589),(1689,133051511005214),(1690,76473745654671820283650242),(1691,190222692999194),(1692,16241639454),(1693,5050916750347700426093199841665169),(1694,73148203422957272362016968),(1695,1139544860908757149),(1696,7305734908138730094727),(1697,1089987120784113843),(1698,134704335896755),(1699,134702456807590),(1700,3948013097824922320910),(1701,139101174358189),(1702,1071953480082833547),(1703,15772401839),(1704,1932160244726063133),(1705,193521630584849),(1706,12987377109491294019614),(1707,8892199937224012447774),(1708,8855148803289835233310),(1709,1071984816164249742),(1710,842273746303697030),(1711,76171514199768713148104873),(1712,16175194158),(1713,1080963972637270070),(1714,7121262966551994310710),(1715,16040738950),(1716,15637864617),(1717,9298276039463032750258),(1718,837756402579759239),(1719,1072128615400135867292757213198),(1720,67103426606785008896163975),(1721,7121262955002826727478),(1722,1134986279256858705),(1723,702640713217220636),(1724,4612172466017123393565),(1725,4929100957977402469016370397888576),(1726,119860794843274),(1727,8781708650907428405452),(1728,1071985919300223194),(1729,130857656164570),(1730,74055635675429096513593486),(1731,73146875086226835918618791),(1732,132507124932784),(1733,122060287836294),(1734,563012083009724476),(1735,136905574187191),(1736,7084265882967285121088),(1737,86869002559518),(1738,15973703839),(1739,71939794188743396533059756),(1740,7158160955549590634634),(1741,873798944769065098),(1742,136904768463029),(1743,79172421288017),(1744,16443170997),(1745,136904768413877),(1746,76171182144862937689718954),(1747,39549157744366023161490262293113553030),(1748,71939498851661743459262606),(1749,8412584591307564245094),(1750,1116991675178483832),(1751,1597599),(1752,1630361895557619754),(1753,1094498966950027442),(1754,1049431082355728518),(1755,70729281732942006387622062),(1756,132504104698025),(1757,5801308944722386652843701201772558),(1758,76473708765689468830515373),(1759,1139541010403442861),(1760,124806650757288),(1761,8412557571359201657000),(1762,564559297457987292910505246854),(1763,106115422871725),(1764,7121285486199667286183),(1765,106115489980585),(1766,65893947393870761792094364),(1767,1012654900665982928595003260938),(1768,8191345281055143190685),(1769,1950091625946628116),(1770,4746648406249975715556685142917288),(1771,8892402596457995296913),(1772,1085463728873414798),(1773,68915671624569631903293594),(1774,71939757079054428111249543),(1775,1090000867967975594),(1776,68915893003520062491336849),(1777,1094478076094898346),(1778,1026923531660001448),(1779,8412557571358731853959),(1780,193524650614814),(1781,9335169527061367193780),(1782,547230857286301562250231775387),(1783,16711819465),(1784,8781501455634198216843),(1785,76171182144862937689759914),(1788,16644292638),(1789,4612231017210728611900),(1790,9298280542513910939817),(1791,102816619413534),(1792,12550651934),(1793,1000293335139089261252850286626),(1794,133605361016971),(1796,810742502202212376),(1797,73753441168057331587858579),(1798,12282355881),(1799,846779546028318867),(1800,1026919682631098536),(1802,8892393620597171118256),(1803,819735405792378983),(1804,100065357152390),(1805,1982519),(1806,579421831705564333041326178351),(1807,80273610948723),(1808,14630674522),(1809,981870484633411611),(1810,10552519480646496935950),(1811,12483190842),(1812,16242262122),(1813,1504258905759604750),(1814,10200997912),(1815,14630469687),(1816,1491059),(1817,8633913996085943459883),(1818,98967590600800),(1819,16644980918),(1820,16643940448),(1821,16644980832),(1822,711654509138894875),(1824,100953939833753197487767566),(1825,27505239328232134907518990),(1826,564568062428469947000065081500),(1828,98967590600806),(1830,460561452792494988758448734255),(1831,27505239328232134907518993),(1833,10551947470166701629457),(1834,32342123247851515010080785),(1836,133605965389978),(1837,1504242962169978911),(1839,1441214007528095791),(1840,1441187618913443865),(1841,1135039063398908045),(1842,16443154528),(1843,1292669990642393148),(1844,16711983320),(1845,837769598330101899),(1846,138555110088899),(1847,1099011913835569335),(1848,873801144329429130),(1849,3357640720776872411162),(1850,960679253586773158480243392546),(1851,4929214851785857893864218459160721),(1852,8781708649257690808459),(1855,37783101309056310873382959),(1856,252561531298705554139634548742),(1857,27649777761),(1858,19261169761),(1861,32342123342427107184951313),(1862,193530758594657),(1864,11584825526706189361181),(1865,1139547611231649980),(1866,11584825526706659319834),(1868,238046348001297),(1869,2398346971951317467167),(1870,596759038434531075377449156784),(1872,1360184397399375886),(1874,1085497268340654256),(1875,1139543212648169648),(1876,1032536902406527517464153514015),(1877,97025262704693799339647007),(1878,1558304301049667615),(1879,8892402629995650211985),(1880,11585037196439035723823),(1881,170161124192878029081595670322694876168239),(1882,52174511276858908223245567086349860904),(1883,8892195431974849200280),(1884,76171514204273411884474535),(1885,1414230892335292442),(1886,55311713847557664968933407),(1888,76473745663674069454127261),(1889,76473745650166568704188588),(1890,103916131229862),(1891,1288079525166833695),(1892,1360187695934291982),(1893,11142306355109513519118),(1896,130304678666394),(1897,16643981427),(1898,75264229273503114548084790),(1899,9187564047073396785321),(1900,977334449815912496),(1901,7084261355171288047631),(1902,8781708637711677890730),(1903,5111783787106347375099481232343209),(1905,1026937276696379469),(1906,9187573052623585460403),(1907,8781708637711678005421),(1908,131951059804241),(1909,79171683098705),(1911,995398884292706461),(1912,121508585685149),(1913,131957033337015),(1914,8781438404139701903502),(1915,8781492448434943303822),(1916,819741997224288271),(1917,8781442908838840901771),(1918,8781474434036165386382),(1919,16644874355),(1921,564566551012904980684949651611),(1922,4169401058205087793199),(1923,626470506071704371203474423965),(1927,8892357563211104788625),(1929,9335169524304802873450),(1930,136128068075627420567365118791552516448262),(1932,15369650290),(1934,563016480384884765),(1935,9187564045974891733137),(1936,71335294353921087464898728),(1938,465521977735404035126071779342),(1939,292766964282376209),(1940,508960088569348143),(1941,8892402614602017669289),(1942,139103590629532),(1944,134702188167317),(1945,71939794179726302613209256),(1946,62129387085872),(1947,4169401059852073279502),(1948,9298239962829606625341),(1951,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f449281610f31 0x193c3208709016a 0x73c131868d1206 0x9fc62489e90616) (w 0x6fc5c58343072e 0x3ba40cc81931402 0x14fc043822d13ae 0x1f32043c02501be)) (q (w 0x26841558ca90582 0x17fa05ac3671a56 0xe5c20a83611ad2 0x67434d8629100a) (w 0x370c6db85fe82c3 0x1a6c0b082ab0562 0x9406f819d016a 0x2b143db4161810e))) (q (q (w 0x8b627382d4837f 0xc44327c4e71105 0xa343a6872f0bda 0xc1c1668e29045a) (w 0xc2c0e784ab1402 0x6745008ee91c02 0x21c0b081930332 0x21e01280df0a7e)) (q (w 0x12941a18c111281 0x1eb20b0c6690606 0x6640c9878b167e 0x6743a1809102c2) (w 0xd846b48e34845b 0x18a44028397082a 0xac46ea8e348607 0x20c405a83030556)))) (q (q (q (w 0x2244012853f045a 0x139c43e40b5912a 0x6743a18bdf045b 0x6640c9878b0f5a) (w 0x21c44a80b5112e 0x27da043c02501be 0x11c47040b58a1a 0x15ac24989ee81bf)) (q (w 0x1a842d143038c52 0xd44733823c8927 0x13cc6bb8d75086a 0x1a6e71288e30dce) (w 0x1e0441784351855 0x139c240869b0e72 0x64c06f853f1402 0x37e0128199033a))) (q (q (w 0x389434dcdbb0f01 0x664240897f0d43 0x3ba429f81931402 0x37c2738025033a) (w 0x4541f28b2281bf 0x37e06f8cb8924b 0x154435d89250031 0x2c00a80111256)) (q (w 0x37046cb850d1c22 0x663148cc919ae 0x2496310840d1445 0x2384495c4a7179d) (w 0x6641cb83611c8a 0x18a46c488050326 0x1494505833c93af 0x129c1b082ed1502))))) (q (q (q (q (w 0x6641c5866b12ca 0xaac0c984e713ca 0xe2a4ebc9d70562 0x27a66e086291b02) (w 0x2da461584350479 0x28044d1823d85ba 0x6644eb84e7137a 0x14fc06f819d0326)) (q (w 0x360470849bd804a 0x275e6e086290cb6 0xd841b184e713d1 0x2eac2618dcc9417) (w 0x67415c8ba5043e 0x6640c98a0b072e 0x37c01280870c52 0x3ba44dc44c3937a))) (q (q (w 0x3b460d8bcc9373 0x4344dc847b077e 0x19ac4b284a703fe 0x28040cc823d0386) (w 0x26f465c8367033a 0x2cf4700853f0986 0x8f627380df004a 0x25fc0be810f1e49)) (q (w 0x11ee5008ee91346 0x19a44f588e71975 0x1e2c3a1887d18be 0x259423d87ad112e) (w 0xe5c13f8a010332 0x8f41cb81fd09ce 0x26f42618b3d033a 0x37e012853f01be)))) (q (q (q (w 0x18a46c483030bfd 0x370405a8786847b 0xc1c174823d049a 0x9404380df033a) (w 0x8f61748306816b 0xa3439c81150e5d 0x3ba4579430396c2 0x2c8a23dc19d1402)) (q (w 0x1eb444b874313b2 0x644f783e508f6 0x674273830705d2 0x14fc31480b50332) (w 0x9404380df0326 0x3cb422086208033 0x1c8c3d140b58ace 0x31742798d771b76))) (q (q (w 0x262c320897317e2 0x98c50086890d1a 0x1c6c712447b9402 0x276444e878b06a2) (w 0x280423d88310f5a 0x2d615580b488f7 0x9445d589250c49 0x73c23d80b50572)) (q (w 0x18a4183830b0576 0x66404381930a7e 0x641cb827f033a 0x66273802501be) (w 0x14342a58333060d 0xd841b185ff1b82 0x37345d540b58c52 0xc1c16089e9043e)))))) (q (q (q (q (q (w 0x2d41cb87bf0c52 0x18a400c81990326 0x6601280df010e 0x2d63978c2b0e81) (w 0x11ee3c98c2b110d 0x2d423d828d0955 0x2d65008ee91bf2 0x224c23dc8d51619)) (q (w 0x1eb444b874310fa 0xe1467880b51062 0x7d40fc89650332 0x70c043830b039e) (w 0x640c9819d0382 0x139c01280df0a7e 0x130e0fa830a8957 0x64255871b872e))) (q (q (w 0x2852255c02501be 0xe942508c650766 0x36942a888010b4a 0x13fc69583970666) (w 0xb340fa81f903ee 0x70431483070616 0x12ac0cc819d038a 0x9404380df0032)) (q (w 0xde41ba85fe8033 0xcf44d38154804b 0x37e56f8050810f 0x229443687931076) (w 0x37a0aac8cb0fc2 0x223443f87d110b6 0xe5a255c82f0f12 0x3b1c406472f8556)))) (q (q (q (w 0x3b1c3aa4925902a 0x1d6a4d3c7650eba 0x2c3e949b99c5a 0xc1a4dec0150022) (w 0x27a61cb819f1bc2 0x282e1cb82b5033d 0x33aa4ddc8a71375 0x23bc04b84331856)) (q (w 0xfac5f14a2399d2 0x13d4378866d17e2 0xb5616a84331962 0x2a0604b89050d41) (w 0x25c79b4b0d89ce 0x27a45118b0c967b 0x3cb412c80191416 0x35a42d24a2389ce))) (q (q (w 0x288c1b38a80961b 0x126c3b74a8189ce 0xac42d18ea71e26 0x30ac215843311de) (w 0x33a467580970622 0x18a451180251502 0x139c79682590032 0x188424f8c8a9447)) (q (w 0x17fc2ed86070c46 0xe5c0cf82a9055e 0xb52540c4e71e5a 0x186469384bb012e) (w 0x1244183830b1a32 0x2a041b380250b92 0x139c7968a23008e 0x85216ac2590032))))) (q (q (q (q (w 0x16442a986210bae 0x126c27a86eb13d6 0x1eea10ac0190eaa 0xabc66b82151502) (w 0x67c13f8d930552 0x6450583970f6e 0x12ee16a8df8842b 0x17b43dc8d690151)) (q (w 0x85401284bb0f66 0x9612c82d50f62 0x85639c8ec70e81 0x286a16ac8811379) (w 0x15e40cd85750556 0x126c41f44bb8c52 0x33ac4d38ec70af3 0x18660b586248b23))) (q (q (w 0x12ec4decee909e5 0x1d3c24d872c8977 0x286e27884f3086a 0x96400c82b9008e) (w 0xe5c0cd86f10976 0xac44de44bb86f6 0x28041a986f10976 0xdec1cb819b04fe)) (q (w 0x147c6044025804a 0x20a45d188508977 0x139c423893f07d6 0x1b1c0be8425021e) (w 0x288e37886e70cda 0x2154540c5ed109d 0x10ac2198a32967f 0x24fc4144a338c52)))) (q (q (q (w 0x2c1c51184f29717 0x288e01287a5196e 0x139c5228b8b108d 0x215a583c17d021e) (w 0x13c4248849b181a 0x1d7c58388e30dce 0x6401287a5196e 0x25b44944b8b84b2)) (q (w 0x73c49f82651052 0x43c273830b108e 0x24a6347866d02fa 0xacc51985271279) (w 0x10cc21a88530e76 0x269459f496d89ea 0x25b4248849b10ae 0x2e2c66d89290de2))) (q (q (w 0x32dc3af860b1446 0x96400c80250f4a 0x96400c80250342 0x24a670884ee804b) (w 0x9221ec7450879 0x126c468402589d6 0x3b1c6fc47458eee 0x1a6a4b6c6f10cda)) (q (w 0x25b434dc7a30f1a 0x288e378866d095e 0x16446fc4a3389e2 0xd4430987290cda) (w 0x1d725c5cce9095e 0x2ebc47745798af2 0x13cc56285530856 0x18a45118b8b1436))))))) (q (q (q (q (q (q (w 0x1d1412c80190af2 0x28cc511c2590032 0x2e2e273882e9467 0x2fc25d1c4e719d5) (w 0x1bc43368baf89ce 0x645d184f1179b 0x1dec4654bdf84b2 0x28041a94c1b918a)) (q (w 0x286c61ec6f1183f 0x307a624c2590032 0x17fa60fc6f104fe 0xaac642c30705da) (w 0x12444de860713ca 0x312460f8c8b89e2 0x139c3d54c1f84fe 0xe5c0cd8c1e9923))) (q (q (w 0x26ec06e8792983f 0x199c4658b611076 0x2ebe5e68baf158a 0x288c7348c850c0d) (w 0x3b1a511c4f10922 0x335a642c6f10cda 0x32143de877901ba 0x1ba4257869b1c7a)) (q (w 0x2ebc51186f10cda 0x307c505819f0552 0x37612c8019072e 0x282e24886091891) (w 0x30f4511cee909e9 0xabc15881fd1416 0x37606e839704fe 0x96400c8c8b1435)))) (q (q (q (w 0x27a456288a69417 0x64505819b056a 0x282e1cb80dd04b2 0x27a60cd801913d1) (w 0x27a43d8809706a5 0x1ec61cb827f04b2 0x1a3c3d88a0105f1 0xb5217cc39704fe)) (q (w 0xbe437847b189ce 0x37638d80dd1416 0x12aa17cc159092d 0x2ac40df449789ce) (w 0xddc5e68629092e 0x125e06e8255049a 0x168c0df8ac502a9 0x55631484f30856))) (q (q (w 0x82c1f289ef17c5 0x1a6c71e832f096e 0x1b9c3368643130a 0x125c25781550de2) (w 0x17fc1bb824d04aa 0xd0c31489e5047a 0x8f406e415581ba 0x58449f87b0837f)) (q (w 0x143404b89f71146 0x17fc66b8dc11992 0x28cc5ef423d84b2 0x5540df823d06ee) (w 0x37ec455415581ba 0x143c64986ed0936 0x17fc3f78e091b82 0x640aa836106c6))))) (q (q (q (q (w 0x55606e834304b2 0x288c21582b11dad 0x22120dfc62909ea 0x2ee4101820b1002) (w 0x139c417885d0656 0x18243028c150b6e 0xc2c18381f90576 0x7140e183430c52)) (q (w 0x6fc378864306ca 0x6fe0aa819b01ba 0x6fc11ec4910b91 0x35a430241bf82aa) (w 0x265c3088c5c892f 0x12ae37886e90cda 0x124430485271379 0x125c2e384ab09e2))) (q (q (w 0xd0c0cd8a01037e 0x6fe06e836502aa 0x139c34dc9451115 0x30cc70147b1837e) (w 0x3cc3e2882b107e 0x141c0bf817d127e 0xfac1f38b66937b 0xa3421a84250b96)) (q (w 0x26f43cd87310f76 0x31744d38613047e 0x19b436389970a0e 0x1bc437386e90956) (w 0x1ec42578c491436 0x96400c81bf1402 0x3741b281e90686 0xc2a0dfc1550336)))) (q (q (q (w 0xb3475c44ab9d72 0x217476f830b060e 0xe140e2862909ce 0x5540e081c3037e) (w 0x8f427845cb81ba 0x2e343cc423d82aa 0x19b44cb86110f63 0x171c11e86f10dd2)) (q (w 0x38041a185cb092e 0x7040e181bf070a 0x2cba11ec0dd02aa 0x13c427987450856) (w 0x199c47189970dce 0x2b7444444978c52 0x172e445888d17d6 0x184c2a98d6914ed))) (q (q (w 0x1ec427886e9132e 0x13c437489970b96 0x70c1c28e010c52 0x55415884970382) (w 0xd0c11e81bf09ce 0x269e12c801901ba 0x269c5d18b8d19d1 0x96400c82b1092e)) (q (w 0x70c1c28e010686 0x8f406e81550382 0x10cc4774497837e 0x27a627884f3134f) (w 0x1e5c18382cd0485 0x1ec4308809718be 0x1ba433689970b96 0x139c24b89e90de2)))))) (q (q (q (q (q (w 0x38041a182590032 0x7040e181bf070a 0x37611e80dd02aa 0x3720aac0910e81) (w 0x241458340dd89d6 0x9406e87a5196e 0x8f66d08606837f 0x6fc248849b10ae)) (q (w 0x6401280dd0ebe 0x37c3c141bf84b2 0x210c3e48859037e 0x3743d288291096) (w 0x1dec39d41bf804a 0x2144215843510a6 0x1b9c69b84f3158a 0x3b1c33388e3138e))) (q (q (w 0x20a427388470252 0x6fc66d42438f4a 0x13ac01280dd0486 0x2c1c62f8782837f) (w 0x126c30388568487 0x238c37384f10922 0x139c4238cb70486 0x3743d2875f1b42)) (q (w 0x90e12c8019004a 0x9942f681eb03ad 0xb34101885504c2 0xdb419e833f0cfa) (w 0x1e0c08781270c62 0x317c0be80c501e6 0x1bc4347866d02fe 0x210c3e482f509e2)))) (q (q (q (w 0x96400c875f108e 0x34da24bc02501ba 0x1ec60be85cb94d2 0x1dec7688851021e) (w 0x10d4429873b15e2 0x282e2798ac50856 0x29b435c842d0849 0x31407981270c72)) (q (w 0x19b4363817f02fa 0x126450586f10dce 0x211c65b8497092a 0x1e941218cdb09ce) (w 0x1f2412c80190ebe 0x9406e884b1086 0x1cea0dfc4eb037e 0x10d44298857133a))) (q (q (w 0x13c42798ac50936 0x211c76388e30dce 0x643af87a509ce 0x9640df81c1108a) (w 0x13ac01280dd1052 0xc1c1668b3e837f 0x960df802501ba 0x342c183870b0f0d)) (q (w 0x6fe649878681bb 0xb52121c19b0e8d 0x242224bc37706e6 0x365a484ca011dd2) (w 0x2f724cec5830ace 0x2fec24483bd0c02 0x29ca505c50f090e 0x282c2f28109076e))))) (q (q (q (q (w 0xe5c1bb82f9033e 0x115c28787870556 0x1c1c18382c51616 0xc4639410995da) (w 0x2cda17cc30b091e 0x282e1c4802504b2 0x5cc511c457098d 0xac41cb838502d2)) (q (w 0xbe2519c1c10386 0xe240128a7788ae 0x10ec146892e95e3 0xabc0cf492f811a) (w 0x7040e18385072e 0x1814251852e960f 0x351417c4b2f8c0e 0x160c59fc307165e))) (q (q (w 0xc2a5c6c389004a 0x5d25d7c25903c6 0x2f361bb8397049e 0xaa405f8253072d) (w 0x13745e6819e97bb 0xec41da878717ba 0xa424684ad1202 0x132c64e830b0062)) (q (w 0xc1c16280eb175e 0x943158b8d1203 0x2e36229845b0712 0x36b45d7c5e91141) (w 0x3f45c64bcd8f0e 0x9417c4b8d95e2 0x3ba44da4bdd8712 0x2e345ee4bdf9402)))) (q (q (q (w 0x78c0038400971b 0x165c270830b083e 0xddc1298255195a 0x35141cb86070c0a) (w 0x18ac06e83070556 0xbe4315858913ca 0x114c22d890081bb 0x165e62e888c84a7)) (q (w 0x2e3406e80fd04a5 0x9641c4802515e2 0x2b9c620848884a7 0x37412987071203) (w 0x945788259171a 0x351430240dd8712 0xc1c18582f903f2 0x2e361c4802504a7))) (q (q (w 0x38525eec19b160d 0xfee57683fb081e 0xf941fd8ee90849 0x1b1c132820300e2) (w 0x286c37886e70d1e 0x5c40b48a010156 0x964583839717ba 0x7e40ee81f5135a)) (q (w 0xc1c18582cf039e 0x3745c68389004a 0x2232038caf101fa 0x1d3a06ec8410252) (w 0x3f424d88ef1aa6 0x103e20984dc87f7 0x2cba038cadd00e1 0x17b44664b0795da)))))))) (q (q (q (q (q (q (q (w 0x3f4484849b11d2 0x179c2f488b89213 0x2e362f3874e9173 0x1d325f1cda31829) (w 0x17b47754beb886a 0x1a344b984f517d6 0xad42488a0104c6 0xbb41cb860704fe)) (q (w 0x2cc400482d705d2 0x2f8c75c81cf04b2 0x2cc64f283070616 0xd0c24b89bd0c21) (w 0x9fc1438283072e 0x1a842cb821504c6 0x1ba4347866d132e 0x3f45008a1b0de2))) (q (q (w 0xe240128aec842b 0x1a344b98a1a8507 0xba41cb827f04c6 0x280418581cf060e) (w 0x116406a8ce6850f 0x85414382d7001e 0x3f45988389004a 0xa0c18581cf060e)) (q (w 0xba46c3421580e2 0xc2c10a82b5072e 0x8560388259060e 0x22b446880510f2d) (w 0xa1e41f88750fd2 0x98a24bc5e7118d 0x17b446746a1812e 0x1afc2a983c50c26)))) (q (q (q (w 0x4c431c8ddf064e 0x80c02d83e502be 0x99421283030356 0x35bc363899704c6) (w 0x1bc437386e90d1e 0x24241cd84f501e2 0x12bc5008bdf1dd2 0x234402987968263)) (q (w 0x1afe41f88750fd2 0x125c3f4c0971961 0x13241f284f10d7e 0x2c40cd8d6d09ca) (w 0x12b41d883cb0262 0x1234248846d08be 0x2400d8031147e 0x96418581cf03c6))) (q (q (w 0x1c45988389004a 0x1e52098c21501fa 0x20f43f288cf00a6 0x14e35f85e710e2) (w 0x1d3c461892f1191 0x2cc445c883f11a2 0x125e10a813100e2 0x1afe420820b1189)) (q (w 0x33a408a8a171185 0x15e43a2849b11de 0x2c40cd805309e2 0x2cc410a8131092e) (w 0x2332029c07101fa 0x4c645c80b19da6 0x322210ac20b1659 0x125e5a5830b0062))))) (q (q (q (q (w 0x3224484cb4b05f1 0x7741c4802504b2 0x14e03880530616 0x27944decc971bc9) (w 0x14c0388131142f 0x2cc61608db6965b 0xd943478ea1072d 0x3ba427a819f0de2)) (q (w 0x12ac1834bdf9402 0xf745df44ab93ca 0xb0460a852f0766 0x2cb40988bbf860e) (w 0x37f2029c05300e2 0x2f8e0988b2d8386 0x231c60fc5ed116d 0x312668d830a987b))) (q (q (w 0x2f8c0e28c5d8386 0x14e03880530262 0x1c6373843519dd 0x1cba5f1c5ed1179) (w 0x252468b4c8586f2 0xde42ba82ab0b4e 0x26cc6858b790bfe 0x322e315804719da)) (q (w 0x2c2c310837b09bd 0x143c1dc850d1326 0x18ac6858b771916 0x2b6a656c389004a) (w 0x20fc4618ced812e 0x20dc67688b499df 0xc1c15d8cef0bd2 0xe5c1a1830b039e)))) (q (q (q (w 0x2bb40238cad0562 0x442656c389004a 0x15d4593816b097e 0x2d2c03581b1045e) (w 0x2994277833d074e 0x342c65682cd06ce 0x9457682590c56 0x2c6e2422f8712)) (q (w 0x4c225fc011039a 0x8be029822f008e 0x6fa5a0c3791681 0x32b618385ff175e) (w 0x23244458b3d0f2d 0x2d845448886967b 0x20dc763888296c3 0x13d437885e90cda))) (q (q (w 0xdec59e8b610866 0x2d0465681f5072e 0xbe42248d451a32 0x8bc12c858915e2) (w 0x14c1c480250c56 0x2bc618382c50616 0x122424783d50959 0x32b62e78d1896c3)) (q (w 0x1642677c5e9106d 0x10cc22b83bf1396 0x23bc17c848d012e 0x945788491134a) (w 0x8bc02980fd0712 0x2c1c17682d68b23 0x94c17c8b4b060e 0x96459b8389004a)))))) (q (q (q (q (q (w 0x94e0988389004a 0x78c183800905ad 0x181c2ed830b03f2 0x8bc12948ef8c12) (w 0x164656e82538b22 0xc2c6f081cf17bd 0xd9c4d08397060e 0x2bc60b58ba49397)) (q (w 0x37846e1819f1796 0xe5c30481fd060e 0x370a583c3671342 0x34ac183830b03ea) (w 0x4c25efc3671342 0x12443158589160e 0xe2401282591396 0x14c129822f01fa))) (q (q (w 0x17b43a340538b22 0x3ac45b9869e845f 0xb146ab83970686 0x2bb43da83070576) (w 0x14c3d18389004a 0x109a129c0531a72 0x28042c8c5930a26 0x2cfa4e5c7b71ab2)) (q (w 0x943d989cb17ba 0x1edc21980fd0712 0x1b1c4f58df900a6 0x10cc27a86e70dd6) (w 0x94e02982530f6e 0x181c1838d450911 0x124424d87bb1397 0x14c1c4802504a6)))) (q (q (q (w 0x2c1e71e832c84a7 0x11c59fccad0615 0x14c3d98d3316e7 0x94e0298df904a6) (w 0x94a5eecb2d142d 0x1d4a029c0531bfe 0xa344d542538336 0xae2699c08d1272)) (q (w 0x45c4174d3984a2 0x35660be8e250f02 0x1d3a6b7c5e70ee9 0xe5a6bbc8c91a66) (w 0x394c13f86670c7a 0x18f6094820b1caa 0xe5a6c0c08d1d91 0x1cb26d0c39505e2))) (q (q (w 0x1ddc3b8876f125e 0x17b43b9492f8eba 0x34cc28a8c089b47 0x38ac1314db7851a) (w 0x1c4c384868f0d8e 0x32ee1468cbb0e27 0x36dc24886090a3a 0x23457687710876)) (q (w 0xe24012872d0eda 0xc0c3504db780a6 0x19b4185817d039e 0x66427a86f10d1e) (w 0x432181cee91402 0xc1c2978f3107c2 0x124430481990c0e 0xe240128aed0606))))) (q (q (q (q (w 0x7f450646a19b6e 0x2f840cc86a10382 0x2bb418184910c12 0xc0e1c480251b6e) (w 0x12aa350c9e51891 0xe240128aed0606 0xaec02882528607 0x1d843ae8777060e)) (q (w 0xc0c0ce87690eae 0xa342c9425380a6 0x1dd2181c51f0876 0x23ce02984ab91e6) (w 0x17a445b8d330e8d 0x312618581cf1aee 0x35de129819911e5 0x312612982831891))) (q (q (w 0xc2c0e78a510169 0x2d62488389004a 0x1c6e0e083850e35 0x35dc14182530169) (w 0x252c18540b59892 0x7dc50a4283891a 0x3126244830b08a6 0x2d612980b50261)) (q (w 0x1d5c3b480df0ea5 0x94c47940df8ec2 0xc1c6c3830a84a7 0x2d40ce82528ea7) (w 0x18f40848764816b 0x24bc3ae876f0e5a 0xe240128053016a 0x1cb431e87651466)))) (q (q (q (w 0x1d741c48025125e 0x66c02980b50ede 0x1ddc3b680df1b46 0x66405ac0530eba) (w 0x227c028878e81bf 0x20dc45e87d910ca 0xbe46a286068213 0x94129c307094e)) (q (w 0xa1a05ac0b50712 0xaec08480b50bd2 0x242a05ac0df060e 0x1d541c4802504a6) (w 0x2d605a87b300a6 0x2d402980470955 0x1dac76084aa81bf 0xdec0cc80530ec6))) (q (q (w 0x24543044109816a 0x34cc13184911206 0x10ec046830b039e 0x1cb408487731ade) (w 0x1d541cb819b04fe 0xdec0cc80df0ee2 0x2d2084c053016a 0x14c25580df167e)) (q (w 0x94e2f6876c81bf 0x14e02980df0ee6 0x2bb459f8a771679 0x312206fc389004a) (w 0x2a0c6d684ab8922 0x1e5c3a78b79022a 0x6746428d0b107e 0x1d3a31ec62b008e))))))) (q (q (q (q (q (q (w 0x1a742528d81033a 0x192418382bb0662 0x1e5c08a825901be 0x9431e8b3f107e) (w 0x124446940df8712 0x1b9c21384f5077e 0x5f433488e30d96 0x232459e80970866)) (q (w 0x14c08480de8c7b 0x12ac64540df816a 0x22844f087471506 0x14c084819d0bd2) (w 0x37c05a8389004a 0x1a7622b88828957 0x25c21982f91856 0xe24012878f116e))) (q (q (w 0x37c25581090bd2 0x4261468c0881bf 0x12ae09884a711dd 0x37c02980b504b2) (w 0x2d45b9890a81bf 0x14c25580df0f66 0x3cd2029c259016a 0x2b7402940b584fe)) (q (w 0x2f7462e8bbe81bf 0x37c098805313ca 0x12ae4a9826081bf 0x1cb61b389a11379) (w 0x2c9c5c88c9905f1 0x1cb415c8d39048a 0xe24012825915ba 0xae602980df1a56)))) (q (q (q (w 0x14c15c81c117bd 0x25c25542b981be 0x13bc19e8203021e 0x34ac13f82b91bc2) (w 0x37c02983671342 0x37c6ff805281bf 0x2b6a06fc18f00a7 0x56c66a42b98122)) (q (w 0x115c0f18007193a 0x13be57182f90616 0xe24012818f04b2 0x704507472d80a6) (w 0x63c18382c50e5a 0x1664315472d80a6 0xbb41c480250c0a 0x28443a982e9072e))) (q (q (w 0x14c12c818f060e 0x221a2ccc72d0262 0x1c6c277472d946e 0xe240128307058a) (w 0x37e06f825900a6 0x22f238dc5551581 0x1d8646887578bd2 0xc1c1ca82e9072d)) (q (w 0x166406f81310d42 0x37e029819504b2 0x16663c48a2d0f21 0x115c0a589db1cb1) (w 0x2d842a28c408ec7 0x1e3a2a2c45714a2 0x1d3a3b4c7970bd2 0x2443a6476b8122))))) (q (q (q (q (w 0x234e0ff8db48edf 0x28d2477c2571cc5 0x4fc07348f384b2 0x242e4508daa81cf) (w 0x277a48ac5851bad 0x140c37a492f9b12 0x254e0e38dbc8deb 0x382a381c5050e05)) (q (w 0x14145b349bd85a2 0x1596282856493bf 0x15da507ca3117d1 0x72469d45778392) (w 0x28ce6f6833e945b 0x3ae251ac9e51a35 0x7244c64a7793ca 0x2cf60238ede931b))) (q (q (w 0x37724eacd8913a9 0x362474e4b3f8b0e 0x28b61568a2c96cf 0x2cf24c6c37f1319) (w 0x10d42124b3d838a 0x2fa61d98d1c96e7 0x37c56e8bdd0261 0x30262aa874897bb)) (q (w 0x60c0a68cf91ab9 0x10642648ca298bb 0x2cdc5d28ddf0b02 0x6bc03380690326) (w 0x317466a8daf193a 0x28d418583070596 0x964183830b0582 0x37c0298389004a)))) (q (q (q (w 0xbc6354b3797ba 0x2b7459b4bdd969e 0x92c70840df81be 0x24a63c38928966f) (w 0x12ea635c11f1511 0x20dc41f8739051a 0xe541cb44bb9076 0x261c4f44ca386ea)) (q (w 0x162267ccceb1832 0x33645ef4d1b84b2 0x222c181888699b3 0x31ca181c8830e82) (w 0xc0a68ecc711ae2 0x26144f587691832 0x12ec27a86e70dd6 0x33e42bc43039dd2))) (q (q (w 0x3474224830319d2 0x18ac66c81310a8a 0x37c1c480251416 0x14c0c98195031e) (w 0x70464589528607 0x12ee1b389a117be 0x15161838d4305f1 0xe5c18385951929)) (q (w 0x12ec315854506ea 0x1da663587688b2b 0x1da4442815515b5 0x293c37141559c3a) (w 0x15e46758c19023e 0x32341a1815519d2 0xc2c15d85b9039e 0x11243838b77060e)))))) (q (q (q (q (q (w 0x16545bb8b6108ae 0x64c0ca818f0e0e 0x14c18184bb15da 0x5561c4802501be) (w 0x2f7c1658c5d1495 0x3422181c30b060e 0xb5c004800f01aa 0x11c65183070606)) (q (w 0x11c1858cad032a 0xe24012825902aa 0x22520aac05301be 0x66c3a143038aaa) (w 0x13141678d2e8977 0x16f22bcc5c5098e 0x82c2554595874e 0x254e0468c5e8ed3))) (q (q (w 0x282e1b183611981 0x220a527c365187d 0x6ca61fc78f023e 0x2e846684c8b8596) (w 0x1eea64ac587044a 0x1e3a66cc89b050e 0x64c6aa4ceb8336 0x65446a889699f3)) (q (w 0x1c1c5988d6a9a67 0x55447a4b31859a 0x2cea6a1c53f1a77 0x278c6b54d5581ae) (w 0x18ac16689ff04e2 0x350c6a787070262 0x35be166813093c7 0x1db43a38d131125)))) (q (q (q (w 0x329a689c1990336 0x344c3c74ca78416 0x17a441b8c271a27 0x242a6b8c27f0aaa) (w 0xd44653853f16ea 0x35c43948d1304fe 0x22d42aa883704fe 0x674474490b8bd2)) (q (w 0x224c56084f11222 0x224a560c8370f1e 0x66c47487471272 0x1c9c4b98ac10332) (w 0x242c1cb8343146e 0x17a445e88b50aaa 0x242e46d813113c6 0x1e5a560cce90f15))) (q (q (w 0x27a444d4c27984e 0xaec143889a994f 0x2324653830719f2 0x1554613872712e6) (w 0x234441f88c91186 0x1c444b983fa850f 0x155413f8a3b182e 0x23243a7843b11a2)) (q (w 0x25cc1fd89388e23 0xe5c1a18a370e4e 0x226c3a787750e22 0x2324468819b0332) (w 0x278c48588c3050e 0x14fc0aa8916850f 0x9e21fdc2871a9e 0x2c6c60c47118436))))) (q (q (q (q (w 0x242e34c8985065a 0xddc49cc297072d 0x14fc0aa889a93c7 0xa1e14383fb1a9e) (w 0x2d121fdc3511d21 0x254c39c4c178922 0x2b9a4a9c82f0f02 0x309e22b857910c6)) (q (w 0x1a4433e800103ad 0x14e2000c1ad0cde 0x7ac00085010a0a 0xcbc132823b05b6) (w 0x1294105894115b2 0x199c334898b0df2 0x161431540018252 0xa1c0f5cd43035b))) (q (q (w 0xb6e56e8130850f 0x9da280c375072d 0x352c72445399a46 0x4c43838b791c1a) (w 0x19f61438d431a9e 0x112422b8c6b1115 0x63c0c98b610f2e 0x115c0ce8b609283)) (q (w 0x29f4541888b0e9e 0x39644454ad9822a 0x23c582893f021e 0x2b643cb819b0e9e) (w 0x19b44c289410f76 0x10cc27a86f10dce 0x19f42f488af1186 0x353c098870716ee)))) (q (q (q (w 0xb6c49a82871a86 0x1e1a33ec8dd11ea 0xc1c62489419a96 0x124445088e90332) (w 0x2b144c38d3695b3 0x2c943dd4c49823e 0x1e5c0cd818f0e9e 0x226c44583eb1892)) (q (w 0x294449a85e91186 0xb6c0988b7915b2 0xa1c6a18d4f0e0e 0x231a33ec67d0922) (w 0x7642f689bb16f2 0x1c1c45b8d4b0616 0xa1c6a18d4f0cfa 0x19f608f8d36850f))) (q (q (w 0x2a163d98a850f1d 0xa1a4a9c9530f45 0x476341eb83d6 0x99c19d4001812e) (w 0x3532133cdc3060a 0x26c31a428783b2 0x2b660d88da48c6b 0xb3c2e0847516c1)) (q (w 0x68223ac45b17ee 0x2fa653c0bf00f2 0x3b6c132417182e2 0xd7c49a4ce984be) (w 0x1d1c0c887b299f3 0x24ec67c87569a27 0x348e0f582db19f3 0xca26a1c43319e5))))))))) (q (q (q (q (q (q (q (q (w 0x69a6b8c33f06de 0x7644ff4d778142 0xdac1b781511e06 0xb341118de30682) (w 0x35c410e83289b03 0x19c62181a6843b 0x3282194c1890132 0xd0419e8c438406)) (q (w 0x35c647b89309943 0x24c435689731539 0x14fc2f4876d0642 0x368e0cb87469b0f) (w 0x35c26d5c1971221 0x13d460386f10bf6 0x1e3c6d58c078516 0x35c629f828b1726))) (q (q (w 0x17e42fe84170b25 0x35c421984178516 0x24ec6c385e9106e 0x35c616d853f03d6) (w 0x26b26c3c3e50fd1 0x35c446d4147828e 0x36ae0518cd49ae3 0x35bc1a04db59ae2)) (q (w 0x3f45b04d6f8446 0x195c22780fb08c2 0x32431c80050daa 0x19b4478893f003a) (w 0x13c454486f10892 0xa546d140058252 0xbd40028882803b 0x21943ec85e7009e)))) (q (q (q (w 0x228472c404f8bd2 0x4a45ed84b48caf 0x2b0c5b0c4490dab 0x37e432b8883009e) (w 0x35bc45c89350bd2 0x2b0e1138e78809f 0x13e6b88db5009d 0xa546148d130ed9)) (q (w 0x17a43c789d11726 0x344e0f5893b126a 0x64448880e509e5 0x20dc474878f1106) (w 0x24ec2f487d9113e 0x52409a814b1a26 0x4c2072c1eb02ee 0x4fc2f488a11b02))) (q (q (w 0x112421084b89a27 0x164a210c3bf091e 0x350a6dac3930bf6 0x359c45a869d0842) (w 0x36d413f8b3b0b0e 0x1b1c4c289eb02fa 0x1b9c37588f70cda 0x43c27a88b90de2)) (q (w 0x1abc00e81568843 0x22e42fc85fd08ae 0x108424888e90912 0x24ec2f487b30866) (w 0x348c0f580e51a26 0x1ac00780131ae2 0x114c2e0401d809e 0x1ad457188b8809f))))) (q (q (q (q (w 0xd0200ec01d0bd2 0x135c26340e58596 0x108600e88da82af 0x202414584330bb9) (w 0x14544be45f9907e 0x10ec65d85fd8a26 0x63466a874f0112 0x1a760f588570516)) (q (w 0x19a44f586cb0b21 0x1eec2198ec7012e 0x202441f828b0d3a 0x222c2fc87971176) (w 0x23240f5885705b6 0x22bc0988e590842 0x17e66b785918842 0x10842fc89e70dc9))) (q (q (w 0x26145b58c728bf3 0x4a434ecac50dce 0x17e441f88c91116 0x10842c88dab0f76) (w 0x108445781311cb2 0x1b9457181308b23 0x18d22c8c4210b22 0x1a7444545f98b0e)) (q (w 0x108446481510c6b 0x18d246dc591021e 0x10844648591021e 0x1c6638c8cf28c6b) (w 0x134c520493b8972 0x115c613857912fb 0x15e645787070262 0x202231ec63d0261)))) (q (q (q (w 0x1eec2bc863d1a9e 0x236c31a814b0282 0x15e62c8810f0842 0x10842bc8b9d0dc9) (w 0x11b46c544218b22 0x14ea236c45f0766 0x37622bcc2030aa6 0x11b463945918136)) (q (w 0x10d4144897a88db 0x33540c680890e8e 0x463587b30f1e 0xbd4639844907d6) (w 0x82c0f5884f0b52 0x274461f8e728c6b 0xfac00087b30316 0x22d4105863511d2))) (q (q (w 0x14fc49a85e9109e 0x16a416d81eb05ea 0x2bb421081ad0262 0xa8414346358842) (w 0x18f60ec8276850f 0x2512404c5850542 0x91c4ce46358c6a 0x6cc5c748db8c36)) (q (w 0x344e5a58c88971f 0x22f2626c2ed1899 0x17a432b4d2386be 0xf8a31ac6350262) (w 0x51a022c529008a 0x11245cc41478296 0xaec639833107d6 0x17a445a820b060e)))))) (q (q (q (q (q (w 0x14fc31a810f126a 0x10840d682db128a 0x35406b85c485b7 0x13144be8c268caf) (w 0x276c0d9806d0282 0x115c63b814714ca 0x1c1c16d86571366 0x108457686350262)) (q (w 0xb6e69b87b48367 0x335231ac86309b9 0x19c66a4b998132 0x1a7c75d4c279a0a) (w 0x35be19a83969a87 0x377a6b8c2bb1d61 0x2f726c5c21f0ae2 0x88c1a04bdd8012))) (q (q (w 0x13e2ea804e9b6f 0x24866d489210021 0x17126ddc0eb02e9 0x37161678dbd88b6) (w 0x132422c80691359 0x37560a38c730312 0x1c76588850b0e39 0x142e285850d0b3d)) (q (w 0x2c461fa81510991 0x19426ebc3d70791 0x163a328c9310516 0x80c3174ddd8516) (w 0x2d8e2aa8b628c5f 0x46608c811d0c59 0x1bda08ec1bd15b1 0x6d408e46f7852a)))) (q (q (q (w 0x2b661ad86f6823b 0x37b6453886f0779 0xea41d3801718d9 0x37de2b380ac9beb) (w 0x1d4444686bf1d15 0x1c6469b4dfb918a 0xc5e18b880e8e33 0x37fe4628d371119)) (q (w 0x2212700c0f71019 0x37fc25a872d8e5a 0x168a701c997138e 0x7c433942318462) (w 0x30bc11a85070da6 0x1844232844f178e 0xbc246444f871e 0x238c76388848ce7))) (q (q (w 0xe444ac86a70416 0x21642aa8d788da7 0x214c3c1884710a2 0x381e067844e9af3) (w 0x12d2705c5eb1185 0x38565348e138252 0xd2c6144e1d91e2 0x123433983c89c53)) (q (w 0x38bc40a4e2d99aa 0x103e5f4840e9c5f 0x1eb25f4ce0b103d 0x22543b384fb181e) (w 0x38a43aa4c0f902e 0x382e3d687a50f76 0x22d271fc20b1c85 0x1c62722c81f0be2))))) (q (q (q (q (w 0x367c37b47198252 0x225c44a87430696 0x263c51b46f79092 0x13ec3d6834b15c2) (w 0x212444b887d112a 0x392e3708d429c8f 0x14ec0448a5d0a7d 0x26543a1893f1d8e)) (q (w 0x1b8c36f8b230cda 0x1eb42aa8ae10252 0x225c43e889509f6 0xfac71e8e7294bb) (w 0x47c1a88e729647 0x138272bc3eb1ca3 0x3a643714e5d831e 0x66c57081290e86))) (q (q (w 0x129c3bb4e638f5a 0x159418f831d11a2 0xe4c6ff83270a76 0xd1447b898513e6) (w 0x260c37886e7068e 0x1fb4462849109e2 0x214c219870c863f 0x15645d445659656)) (q (w 0x7c43f088a508ca 0x2f1451b86110c26 0x1f8a386c34b185e 0x1c344298a370aaa) (w 0x34dc1f584b10aca 0x27cc4c286f111ee 0x13c437489970dce 0x211c1a5872c8acb)))) (q (q (q (w 0x1cb60c687488e1b 0x10cc27b4b2b852a 0x1e9227bc8870e1a 0x2f1c42388511d5a) (w 0x1bc437388f7130a 0xd7c3d24e7989e2 0x26141f5856515c2 0x113a73dc4f10dce)) (q (w 0x384c1a5832f0192 0x1f74428812911e2 0x26144cb8e7b0f6a 0x1ba447b866d0c86) (w 0x13dc27886f10dce 0x113e048897a8193 0x39ee4438ead0f6d 0x26141f587e31a6d))) (q (q (w 0x23c4ab47e393e6 0x3ba46088a3a9cfb 0x1bac4f581730336 0x3a1e2f587c29823) (w 0x395a744cd610c55 0xd2c7934e8b8416 0x211c3a08e8f8416 0x82c5914e91910a)) (q (w 0x3c9c09487309647 0x82c1f5834b1ce6 0x24fc5348ae09d2f 0x3a5e1f58e970f4a) (w 0x4a41a582890da5 0x3a5c3da88510e92 0x35fa369ce911402 0x17c440a4d7f8a12))))))) (q (q (q (q (q (q (w 0x3a5e4c88b189d23 0x13721afc35f1d65 0x18aa74cc3b10766 0x5ac7164e9d89d6) (w 0x13ac74c84e11d3f 0x14f427c84b09d43 0x1a641f5820b1d62 0xd7a27cc9f3130a)) (q (w 0x141c27c889510d2 0x1a9c35489970c22 0x14f61a585a9178e 0x10d4048807109e5) (w 0x1d441448dfa80e3 0x14fa6fdc3251aea 0x1aa2751c5850da6 0x2f845e38cd70812))) (q (q (w 0x290c13f81fd0536 0x218c26e84190b46 0x142c2bf8e990e0e 0x1b4c29f840f1d46) (w 0x4a42e58b048aff 0x15fc3d288510e76 0x23dc4cb8a028aff 0x10d427986f10dd2)) (q (w 0x21f442387410696 0x103c751857f0b97 0x14f429f457f9d42 0x10642d1827f054e) (w 0x1c1c43184dd0826 0x24fa369c57f0b16 0x1b8c370866d04b6 0x3ad2501c1291c26)))) (q (q (q (w 0x1b8c751cbc50c86 0xa1414084b10d4e 0xfac10584f90be2 0x1e9c3da87b306be) (w 0x112450187ad0f5e 0x18a42c284890a7e 0x3a842c585a90da6 0x82c74d435f8696)) (q (w 0x9fc153853f0da7 0xb9416f895a9407 0x184421784670e2a 0x1bc439484f309e2) (w 0x23dc75142df8696 0xa1414085f105be 0x14fc105809711d6 0x106450185a30b0a))) (q (q (w 0x218c26e84030826 0x22142fb87071106 0x21f442d887f0f56 0x3a842d4834b06be) (w 0x17d417342df8afe 0xa9c2d185530c1a 0x10ac216842f0b0a 0x3b1c27984f10a7e)) (q (w 0x261433686e70e3e 0x21440948d370dc6 0x211c42188490f4a 0x3a842d482df1096) (w 0xb3c0d842df8afe 0x124c37442e5813e 0x10d461284f304fe 0xd7e1a587ad0e62))))) (q (q (q (q (w 0x11e432189910b81 0x184c26e872908de 0x3a5a249c5530832 0x15fe35386a90d32) (w 0x124c2d1827f178e 0xd2c207835f0252 0x26460cb8e0a86bf 0x1374501c4790c0d)) (q (w 0xa9c0d688031c17 0x149c2b58cd69d2f 0x3a6e2c185a50b46 0x3a6c751c4131c15) (w 0x13844c88be11a4a 0x3b1a4c8c58306be 0x2f1c29f86a711c6 0x24ba692c27f054e))) (q (q (w 0x349474dc5a11ad2 0x3a8c2d14ead91c2 0x4a42498ead1a4a 0x160c750835f1322) (w 0x2c121afc34b05be 0x384a249c43512fe 0x12243338449138e 0x3a5c29f80251d8e)) (q (w 0x17a42f88857101e 0x213c42484930e76 0xd7c3d2812905be 0x103c2e5435f9d42) (w 0x103e1af82df0b06 0x172e15982ad05a9 0x382c3cec4130f39 0x103c5f085cb1323)))) (q (q (q (w 0x211c1a585f71116 0xb7c2c1835f10fa 0xd7e5f08d5685bf 0x161429f81550901) (w 0x218c26e835f0f3a 0x3a843d68df90e0e 0x29a4763440f85be 0x2c1425d4a699a6e)) (q (w 0x225469b86e30cda 0x25c3b444bb8252 0xad415287490a7e 0x3854763476984fe) (w 0x122429f84491a4b 0x1da43ce86290b0a 0x4a427084bb0926 0x103c383886309ba))) (q (q (w 0x106457d440f85be 0x3a846fc44bb8826 0x1da41af89908ed3 0x103c2c182df1d42) (w 0x1da60b989be86bf 0x238427080df0a7e 0x1e724c8c2df11ea 0x38d46abc40d1756)) (q (w 0x182423c852709ba 0x103c2c1860717c2 0x26fc29f440f9322 0x1d1c2f8873701be) (w 0x4a424981730336 0xb7c270835f081e 0xaac5f08dc086bf 0x10643ce85490562)))))) (q (q (q (q (q (w 0x242b0440f8b06 0x278c29382d49c2b 0x37c5f086090a7e 0x21f444189911d22) (w 0xb7e27082df06be 0xd7e3ce87070c69 0x3b1c29f8585054e 0x1d446ff86e30cda)) (q (w 0x1ef444681290926 0x2f3c3f74635913a 0x112421584891836 0x271c3738e1309e6) (w 0x14fc763866711c6 0x17a44688be11d2e 0x1d4431a8533117a 0x4a444e858b0926))) (q (q (w 0xb7c4468ea10f7a 0xcb4600861085bf 0x26460f588e08c6b 0xc942f48cf91125) (w 0x33e62758e9e9803 0x33e43dd84091595 0x300444d88c910ae 0x3a5e16f84e11d32)) (q (w 0x1d1a74fc45b05a5 0x3ab60cd8ea38926 0x124c3a74eb39126 0x3acc2f4889b0336) (w 0x3ace2758df90252 0x138475cc8e103d6 0xcb274bc69b1d2e 0x190c701832f1c0e)))) (q (q (q (w 0x25bc56286f10dd2 0x10bc3684e07958a 0x25cc25884f31d7f 0x3b3635386ad130a) (w 0x2f1c61781f11751 0x15942338ecd178a 0x18442ab855907d6 0x10b475f45578c26)) (q (w 0x25cc25884f308c6 0x155c38f8727130a 0xcb22abc3eb0aca 0x23c42ab8643018e) (w 0x4a420486e30cce 0x1f8445287b71cf6 0x15fc70345578b52 0x22fc42887b50252))) (q (q (w 0x39122acc5a90fba 0x2a8469b4ba987d6 0xa543a34aa18aaa 0x15645ea85569c0f) (w 0x164a2abc5f31c8e 0x14fc674828b0a2a 0x1eb42c382030866 0x2ce42a787b30f6e)) (q (w 0x156622485b51c26 0xcbc0948de90f6d 0x1224314854d0406 0x26144f589730ab2) (w 0x1064206868f0c86 0x1ca438f87250e4e 0x171c23c861109ba 0xb7c74b8ea10aae))))) (q (q (q (q (w 0x34da2abce970c0e 0x18422acca37131e 0x181c2e38725959a 0x155c4298849131f) (w 0x1c522abc2df1d2e 0x119c26e83c10806 0x32443187191542 0x210c2d4870710a2)) (q (w 0x21244298433109e 0x1582233c7a50252 0x14fc2db8acd99ba 0x122431480250a92) (w 0x137420c840d16c2 0xb7c4298e9908f2 0x203c23386071092 0xd343d2884f0be2))) (q (q (w 0xb7c75085570696 0x3974233ce970be6 0x155e4c58ea888f3 0x3d44834b618cce) (w 0x344668887b697ab 0x4a42498d370e91 0x26144cb860d1a22 0x3ba427986e70dd2)) (q (w 0x29762e3819b14ba 0x2f4a6f4c0970a7d 0x1edc3d68d931a22 0x1834604874a97a7) (w 0x2614336871f160a 0x2f4c0948e130dc6 0x5543d0474b8336 0x2f4e3d987ad0be2)))) (q (q (q (w 0x15242c3853f1a4a 0x122422485b50e96 0x181a3a5c6070b8e 0x1202604c62914ba) (w 0x17c439b4d25860e 0x4a465c8ead0926 0x34941838d938336 0x18a460485490b6e)) (q (w 0xef420c840d0e96 0x138474c86071406 0x119c73482df08f2 0x263c43e44679d2e) (w 0x221c74b88470696 0x14fa23cc2df08ce 0xc1c40a474b8b0e 0x12246a2898f8be2))) (q (q (w 0x3a5c30384671106 0x2ce44424c09864a 0x263c2798d271822 0x18a444188870866) (w 0x181c26e840d1812 0x11e4270887d1406 0x119e16f8e9708ce 0x14fa23cc3eb0e41)) (q (w 0x2a643de498f99ba 0x1224219844919f2 0x22342708e99113a 0x2a6616f84671196) (w 0x16dc29f84491599 0x2ce47638e130c0e 0x19b44c288d1104e 0x1b9c2f485f1118a)))))))) (q (q (q (q (q (q (w 0x13cc1f283eb0de2 0x22743de84330e42 0x2a6431484eb1d32 0xb7c465888d117a) (w 0x124c3a842df88ce 0x119e3de81290336 0x2b82064c0c91c8d 0x2a661f58a87950e)) (q (w 0x226c3dd84091545 0xc0c44b4aa390ae 0x13de27b887c8607 0x153237bc18d0ded) (w 0x11cc6024acd8456 0x2a8e6008aa29673 0x138434d84911672 0x35c259cc2df1d32))) (q (q (w 0x1bc429f85bf0c86 0x2a9427881ad0b8e 0x26247584c018696 0x16fc22482bb0962) (w 0x1c7c30885c70b7a 0x22541a583eb09f2 0x13e454749899092 0x14f4144872c89f3)) (q (w 0x26242c5834b09f2 0x2c2417c44f98e0e 0x213c1f585f1101e 0x14fc4c484f910a2) (w 0x22fa27cc707035a 0xd2c2b289831656 0x14f62f984910b52 0x1bdc29e856510a1)))) (q (q (q (w 0x17cc27085a909f2 0x13e616f84911672 0x21f44428c0109ed 0xb7c24884f9108e) (w 0x262474444f78e0e 0x14f65a987b489f3 0x14fc2de8ec70892 0x2d9c2d385850c02)) (q (w 0x1b9c13f866d130a 0x13e42788e790de2 0x300444244f98922 0x32427c884710fa) (w 0x12442d4870709ee 0x11cc26e84190826 0x24da27bc2df1672 0x22463889c30b76))) (q (q (w 0x205c2bf810f0312 0x224c14585f1178e 0x340c3a144f98696 0x37140878f270312) (w 0x153c40b857f0406 0xa2c27c85f1178e 0xd2c4498d4f0a7e 0x13e64248aed112e)) (q (w 0x3ad22b2c58316cd 0x1d2a37bc32b05ee 0x80c4ef854d0516 0x7c411f86f70356) (w 0x265c5e28c2f0c26 0x1ba428388f70c86 0x13c44c18aa50de2 0x1244283c34b0a66))))) (q (q (q (q (w 0x1d2e0b58cd48e5b 0x146c68187f504c5 0x224638842708b6 0x10cc6a7853f0e96) (w 0x1a3c3638aed10a6 0x17c437886e7101e 0x213c16f849109e2 0x13842d484f90e5a)) (q (w 0x106420684f70806 0x13e616f847309ba 0x159429f828b110d 0xd2c4c1827f1a9e) (w 0x124427c884710fa 0xb7c23984dd0826 0x353c29f44f989ee 0x159444b828b0e5b))) (q (q (w 0x4a42bf8bc704fe 0x21f442487ad0696 0x15fe23984dd0826 0x103420c84030a0d) (w 0x3b1c39645078922 0x19b428388470f4a 0x13e42bf84f10de2 0x137424885a909ee)) (q (w 0x398a27bc2df08e6 0x21f444a83eb031e 0x66425644f989c2 0xb7c2398e9909c2) (w 0x2dcc398457f89ee 0x19b436383eb127e 0x280437886e71c8a 0x6b429f84f102aa)))) (q (q (q (w 0x1f8c55e47f58336 0x155427686e70dd2 0x1f8e7228cbd0866 0x278c4dd81731b95) (w 0x228c13f8a3a9313 0x27ac0b98dcb072e 0x262421984ed0dd6 0x18ac08389e30e16)) (q (w 0x1fd43f180530a7e 0x13e42708491031e 0x17c40aa89248fc7 0x1fd60d688830a7e) (w 0x19b43fa8c11110d 0x63c3d584f10de2 0x13e42bf87e3110a 0xb7c2708491064a))) (q (q (w 0x10cc44344f989ee 0x66c23d87428aff 0x224c57688971a9e 0x13e443e818f0f5a) (w 0x1cb223dc4f709c2 0x364c240472d80a6 0x63c39687e39c5e 0x13dc27c84e108f6)) (q (w 0x664551869a88f7 0x13842758491095a 0xb7c239847b1d32 0x1c1c30085bc89ef) (w 0x16a406444f98b3e 0x1fd673d88be8193 0x13c229bc3eb0a6d 0x21f444288871822)))))) (q (q (q (q (w 0x1c1c52e85bc924b 0x13e406484e1124a 0x237c23984dd0832 0x1244314847f13b6) (w 0xb7c23d84eb09ee 0x211c09487a48193 0x23dc3218bc70662 0xb1465c84f10de2)) (q (w 0x149c2e08f210576 0x167c13f8bab0c02 0x276c46f84910aca 0x13e6314854d0406) (w 0x24961838d271b1d 0xd2c0948bd1102e 0x21f442487670f5a 0xcc456f880e9313))) (q (q (w 0x213c32181290be2 0x141c37888470f4a 0x16a427c898909e2 0x13dc25384eb0922) (w 0x3242a682030a92 0x3a6423f89db17ea 0x11ec26e84190c52 0x1eb227cc2df08e6)) (q (w 0x13c4283c87d1d8e 0x984346864112e6 0x9fc152853f1402 0x1596248819b0aca) (w 0x13e42b289250fc5 0x3242a4854d0406 0x237c5fa841909ee 0x276c2708e9909ba)))) (q (q (w 0x11ec314847f09d6 0x1d84064c2df08e6 0x16f430085a688f7 0x162c18f870704fe) (w 0x23141f584b10892 0x13c43738985111a 0x2f5c46b431f8922 0x1124275831f1196)) (w 0xfac09484b10f7a 0x1b1c44688c51bfe 0x124427886e7130a 0x63f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486287045049480241183),(2,2765594594303089621904275896576861399538720778),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,14966702233),(14,614090803225904095234697863265),(15,411078048925814595148352666896638757109794),(18,1004403328727646255),(27,3122240455364105195389349438561857214248787978),(28,1360181098864492558),(32,4612122903329330552849),(34,40047374898444427758836872034806734993),(35,139104932995265),(36,63140865388219903370051411937302478914),(39,139104530112690),(40,2535548817783202240660741470543901),(41,869295344000442415),(43,747805852612901954708832616486),(44,100957481266341228285886534),(56,53331280388113),(57,386577385510921004679042050606237191643142),(58,10478160494420411228179),(67,65893393987040002270527634),(84,139104933011688),(85,95668115996815),(86,8781713157805590659276),(88,16644980856),(90,97314363211873),(96,3579078221850168516630),(100,76171292748756838285025339),(104,623976791237723302306901311535),(110,9298140900131283918875),(111,1135013221251162159),(114,842273747041992851),(115,102815948316811),(123,12482723895),(124,1139543211641249949),(130,3166841945927421368051857362902655245186474010),(131,16040878255),(132,4169432588351825109009),(136,981871590655615111),(137,28790628449),(140,117570471193471488559898630),(141,9335174031210079281335),(142,623994324130717167960246534278),(151,1683603422718953213516427619811334),(152,2031858),(163,8191340757661420576902),(170,106115153797167),(171,9335052420824926757018),(172,878304192523108507),(176,86747548824779654812786702),(184,62871116281940435107168392),(192,18136064199188363872485390),(214,16175055023),(215,873790146729820294),(216,873792345753075846),(217,9150584960291521372257),(218,124804368777350),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(223,810746350761476216),(230,107214464712872),(232,2089335797133173826439968242941962),(235,10847144912192706764806),(237,788223404620783751),(240,100067236446375),(241,95668787273862),(242,100066833784966),(243,481935191867383830),(245,136354341593271),(247,1621361843598065703),(258,2170465435547780508135207559380998),(260,96723363809133160428929071),(264,163425616307353245215308726278),(265,777516413555760094553181634604),(266,11142315338119445266463),(270,76472970648196653763477643),(277,837765199746654346),(278,14966063194),(279,9664618512),(280,596759038655833440422230089894),(286,136903694672053),(289,106113409007632),(297,10201489432),(301,129357461045743320324849679),(302,1360178899841269774),(307,564557484327561832542917460136),(321,999917876814397608),(323,8892402600856377434251),(328,508960088569380911),(347,596758433787095266784433242256),(348,32340979549720044529565713),(351,11289920813158069854226),(356,1099011913835520147),(361,837769598330101906),(362,981883686357368922),(363,1089973376486105234),(365,12766200828187340161050),(366,136351656935452),(367,76171292748756839761985595),(369,148570638214975554762364370958),(370,4929105909737559610537468450955402),(371,63140865398124028221031240494364557378),(377,76473598022154291630325941),(380,14899888311),(382,256735418551492639),(385,1080992561818869856),(391,8670987650767372263578),(392,481935189988319246),(395,9150449851754151936057),(399,23021427561532615643940653520376606144039332880443),(404,626464762345783015874449571979),(425,1950159247186976782),(426,123617277192009961460531234),(427,55311713820529469329498126),(428,12885426231),(431,623995230935775876168533360816),(453,564566551271195428713596698780),(458,1080963428250927248),(469,14794739153262386675778),(482,1468229558448218118),(484,13423403142),(488,124523196739434889154707464),(492,133605361328329),(504,12175328519691929477130),(507,9187577560622870315190),(509,11585118260681968443421),(510,119860459298954),(511,128656552321162),(512,128657491845258),(514,616547338535794468622944296999),(515,1085473625216540847),(516,126039482375444899868139551),(519,5050921703014810227286796473548993),(522,76171219038350535755694252),(523,4464621021529241034799),(528,9150666046528579223649),(542,810742502202146832),(544,1103507265045233832),(546,16107839632),(547,76473745672675772358877330),(549,856689267492555752711668318214),(551,2951812344557387202577),(558,8966117539350199099539),(559,1089990970819895442),(563,623980116300506325016784887867),(564,16644177936),(565,12215091228),(566,1089993170245271686),(570,9150679557327461482643),(572,3948040130970847240223),(573,76171477315278418061312059),(576,12215107614),(579,136904097546441),(585,53328394534929),(587,8929174500610688868526),(592,1026940025743884441),(594,3481903),(596,75264524628587072376348825),(597,1771099123350428139534),(601,6751945224125237551118),(605,74962293205221808426033352),(606,9335174031210683580598),(607,1026919682631073959),(609,12282372265),(613,981886983952621703),(615,9335079443522806939842),(616,8412710713539151020189),(624,138553297944732),(625,508966138030858287),(631,601705961338696475340719775900),(637,119853948862539),(638,9335174030106943537182),(639,1982691),(640,139101174407344),(643,10552519481748491821103),(645,132507124932816),(657,13423403147),(661,75264044959202359117365417),(662,136355549880488),(663,131957033337000),(664,136355079848104),(667,13356005721448725102683),(668,71939720181063231424790694),(670,12766200828187340587038),(671,1425454),(673,15906463915),(674,1089993168098091188),(683,126039482375444899532595231),(684,4612194984015260254234),(685,2535581007851665260734022372622370),(688,118761350299782),(689,13429788191944845393964),(699,616566986126356214876518875309),(700,1630433368712503370),(701,1135039063399415980),(702,1080994218401956012),(703,1080983763846643793),(704,1135039063399170220),(710,106696891032385978597474384),(712,1085463728873414795),(714,134156727894211),(715,86447494243346119557873678),(716,896339318646545811890508259356),(718,8597124086889448800398),(728,6863008500583537827867),(740,136903694672041),(741,8892312527214696603738),(742,13724918087124272185396),(750,3579028674007930372125),(751,9150688575525389566132),(752,508963939007725616),(753,11843057419692470886414),(754,1135043461982617780),(763,563016480384884796),(764,1058442681200550027),(766,3874280170224311721998),(767,1026921332435419304),(775,14020646961053199835196),(778,1032479775975996666720129867802),(780,1139540460714565787),(781,1139543212648317098),(790,14351864145614343323654),(791,1860080661596823626),(792,14499438098204019736582),(793,1053928080819183644),(794,940929339499864259375680413722),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,8781474434586324058281),(799,37783101309046965024546833),(800,3514655),(801,3547451),(802,4612194984015260434492),(803,70729244407042863731548174),(804,9150639005139001606187),(805,3350797),(807,14966112346),(808,4169256925423617753102),(809,3186967),(810,14462490561363849658374),(811,133605830647955),(812,3547417),(813,8670987650769452613770),(815,3416349),(816,3514653),(817,3547421),(818,3023135),(821,16712106137),(822,3547423),(823,14499591230488700059682),(824,14647165183078376472610),(825,122060287369351),(826,3187015),(827,3186983),(828,1116992773347090489),(829,11031603344631304355874),(830,1558304301049667613),(831,3350823),(832,14942313105852063088706),(833,2150183021712667094620374800023562),(835,118761350299787),(837,1139536612692541596),(839,3547439),(840,282280554095039643588122443794),(842,36272091640008663909163026),(844,3383611),(845,16644784218),(846,8190957913206025838618),(848,9298280542513843855540),(849,10588723865274370416666),(850,80273610948675),(855,4169432579004432842800),(856,711649014735487006),(857,9335174031210683146397),(858,80273610948710),(859,1089951383434608754),(860,15052993570294320398402),(861,1080944184179867760),(863,9298212957725321977899),(864,702641815480746012),(865,3187019),(867,3383631),(868,80273610948663),(869,3481935),(870,3514703),(872,34458075586179676921987090),(873,32341164021669329121959967),(874,4169401059855496077343),(877,563013729458290744),(878,131957033336999),(880,3514715),(882,1116972981198831736),(886,1099011914909311159),(887,1053922586415644778),(890,297137347494716228791800496162),(891,6368958896100940945220405467365416),(892,3416427),(893,481939042305982506),(897,277331515939597768003812868140),(898,36835720118286),(899,1917155),(901,1121529913046130869),(902,940906974040124003450159317051),(903,13577366650333239771233),(904,8781708621766947348622),(905,13614161041142954975246),(906,297140974714950986839901093940),(908,3948013103325097975839),(909,37783101309056311880015901),(910,623996742093050394454129213640),(912,3579078221851175378975),(913,11585118278274758623261),(914,563013732679819324),(917,1121529911972389045),(918,8670969619875919806561),(919,132504104698029),(921,2974049),(922,76473745663674071132086466),(930,9298275989428407902297),(933,121506706464910),(937,8929061901823508857000),(939,16912449657),(940,684627416971264024),(944,16913465468),(945,133605360918667),(948,1085489019184603293),(949,1116971880478531599),(951,1089950282311655439),(957,8892389112049942503569),(958,11678310537),(963,1026919683100868776),(966,837756396002205711),(974,1085498366912733360),(975,563012083009781857),(984,481935189988294670),(991,1949915),(993,819735405792378934),(995,837749804301860922),(997,864771402066083904),(998,8633923006042299809964),(999,8633918497494601515146),(1001,981864992377716826),(1003,80273610948704),(1005,1053958323832209555),(1007,940939008840169667375252856914),(1011,190767348006926),(1012,4169401058205691666463),(1013,14966767646),(1015,1135006073687965820),(1017,1441220604597829685),(1018,104580938887782974373101627),(1020,819754099772031079),(1022,1094478076094898330),(1023,1121529911972421813),(1024,1071985919098724522),(1025,8892389112049741201553),(1026,106115422879917),(1028,1085468127255675049),(1029,1139547611231813809),(1073,133605831188693),(1085,1134987379708313724),(1105,1053941280395296874),(1116,1982585),(1129,128103306305670),(1130,783705507583754289),(1131,1504264404458881094),(1132,12323542065895017365574),(1133,76473450479738993235148974),(1134,16644964464),(1135,1026942225639678146),(1136,2031798),(1137,3383583),(1138,2629919),(1139,136347026006112),(1140,136349643227225),(1141,2398346971951317467150),(1142,157784281153584),(1143,138554573168781),(1144,1288079525166702614),(1145,1080969473349263407),(1146,2031712),(1147,3547457),(1148,1094478076094881946),(1149,2398328957551734079502),(1150,103366643826715),(1151,837722313356206107),(1152,9298276039463033094354),(1153,3383599),(1154,19261038680),(1155,508960087361183766),(1156,14899667091),(1157,1022612225890248079824574980122),(1158,3579064711049407315982),(1159,1589803657770450970),(1160,1080943082252017745),(1161,8228094636420488282251),(1162,1085463728873529489),(1163,991328),(1164,130857723322563),(1165,16644915306),(1166,1094496770007457994),(1167,1026940026280878283),(1168,589328374592813001318297878667),(1169,4787213233618450788608549353701516),(1170,136905305645239),(1171,1058448728514674830),(1172,76472970675220451356410024),(1173,136905372278937),(1174,12282355847),(1175,9150670558927856730280),(1176,1441214007528063023),(1177,1734183115005848895502),(1178,16644522042),(1179,12282380327),(1180,106115489980589),(1181,32342123351451900437905434),(1182,16644571200),(1183,1288079525166702606),(1184,76472970675216602998628520),(1185,8965991420966902775942),(1186,14630723674),(1187,109962371203209),(1188,14899880137),(1189,109413085282471),(1190,14027382918),(1191,1062978716488294539),(1192,1085496714558021771),(1193,708167595791306964464969400367),(1194,133605831123122),(1195,1288059732078305294),(1196,4611978784841981575194),(1197,4611978784842518511658),(1198,86321931223104),(1199,1139543212648366288),(1200,122060556427459),(1201,157233317142550),(1202,16712007833),(1203,1139547611231568050),(1204,9335137999664885547210),(1205,2398346971950243561486),(1206,13024518295614057308207),(1207,3121505),(1208,4969668254878025504561819802009630),(1209,3514721),(1210,2892097),(1211,21542740048),(1212,134706416558269),(1213,2951812344557387202574),(1214,9335079444072697127122),(1215,19261038672),(1216,3121473),(1217,436897546729127984),(1218,3383643),(1219,2892123),(1221,3416379),(1222,76473450493232199058694301),(1223,100617260425262),(1224,16644817089),(1225,16980418780),(1226,3481963),(1227,3416445),(1228,1121529912374952103),(1229,977381181140508729),(1230,76473450479738993033724076),(1231,14315123807345938333762),(1232,16980418748),(1233,136351656951838),(1234,139104933011672),(1235,9150666008039900520529),(1236,1589797059895312398),(1237,1589797059895279630),(1238,999899732389216390),(1239,999895335215251595),(1240,999901933358801035),(1241,1818819),(1242,436897547735842830),(1243,1062978718233223343),(1244,12215058456),(1245,1080962878159519856),(1246,9003105611335123452051),(1247,132504104698031),(1248,1139547611231699122),(1249,2398346971951317434382),(1250,2892111),(1251,3416411),(1252,2744607),(1253,1121518367502975159),(1254,4422065477593258662771390460035211),(1255,1134992872366907451),(1256,837755299443515453),(1257,8929061886975671803965),(1258,623997044324505297010971508908),(1259,71032620132100024831377546),(1260,981870487116439579),(1261,16309330130),(1262,71938244446044782645862559),(1264,837756402579324955),(1265,106114617548957),(1266,2040037),(1267,12550856851),(1268,1585403424383631457),(1269,3481969),(1270,1914091971019407408),(1271,1071985917487980717),(1272,1135039063399211180),(1273,3383659),(1274,94905289007684416478355482),(1275,71335294344913888814252206),(1276,1094498968963309715),(1277,981884780365078567),(1278,7158151948349799022735),(1279,133603213631654),(1280,86871082655759),(1281,136904030486741),(1282,11142315338119445266446),(1283,71939720181062681064751242),(1284,9003105606937009897652),(1285,8929093430319905046642),(1286,76169447916702588443394204),(1287,68916963058801972490772634),(1288,9298244486775166017692),(1289,9150422825756194070571),(1290,7969948303579313021064),(1291,9187564022332975931560),(1292,1071985919098314891),(1293,1585403418477985889),(1294,1071985919098216587),(1295,16617195810009183558124995084640542726),(1296,1139544861982597307),(1297,1094496770007457946),(1298,138550679928935),(1299,1139544862318485724),(1300,1360165705768886314),(1301,1071960626908471438),(1302,75264524673627466696597649),(1303,71937949244090909535092874),(1304,122060489121946),(1305,66800641758581733673123996),(1306,9298280542513843830951),(1307,1711436585461702716),(1308,133605361270938),(1309,13577366650333239574576),(1310,7084252354570109820987),(1311,122059884912775),(1312,1026942775663935692),(1313,74962293218737005824442568),(1314,842273747780214938),(1315,16711876713),(1316,1094477526070542490),(1317,106115422855322),(1318,76473450479740094625972418),(1319,986394433816969373),(1320,133605562736856),(1321,9335110971468977643707),(1322,360328654200455182),(1323,136905573867689),(1324,14899888329),(1325,8154384215269987958920),(1327,1085496715900305582),(1328,3579078226246335963158),(1329,999919527894032538),(1330,1094498968359362743),(1331,12282405011),(1332,3948013091778682150938),(1333,2213875024314985824270),(1334,247615514018863101733507317766),(1335,1292566082363932698),(1336,139104597278893),(1337,8634076146574324023500),(1338,1441220604597829661),(1339,9298280542513843822759),(1340,436897547735875598),(1341,409868251980619798),(1342,1558304301049438237),(1343,596759038582087010818897346733),(1344,12885844032),(1345,436897544447148049),(1346,10552249264671740616726),(1347,3579078226249221890079),(1348,436899197540253722),(1349,7464753750029814604696945645330446),(1350,436897547735875654),(1351,27649646680),(1352,16712098005),(1353,1657386792527921249),(1354,8966176068551893532811),(1355,71939757254709658328088714),(1356,3948040130971384111135),(1357,134156727959762),(1358,193522167455769),(1359,97318457368710),(1360,4612208498113751244826),(1362,563013731606003772),(1363,139104932790485),(1364,12282306695),(1365,508966138500882520),(1366,4612172442925298835504),(1367,563009331411771448),(1368,12987593326259443466337),(1369,27649646672),(1370,73450914385104509913620614),(1371,136904097571026),(1372,4612122915974116999197),(1373,333304857412976654),(1375,11843931153757664575536),(1376,1116978479696125980),(1377,8781708649257690849419),(1378,23623245921),(1379,13356163207),(1380,13577312604388260847663),(1381,27918213217),(1382,589330793994077818007768629386),(1383,9003105614084372316335),(1384,9039931532844889342146),(1385,436899197540253770),(1386,977397124126433354),(1387,1139547611231781084),(1388,37783101309046965024301073),(1389,32340979549720044529565710),(1390,16308986039),(1391,1499187),(1392,1558295503815794719),(1393,16308953235),(1394,8670969634721743126733),(1395,9298276039463033012434),(1396,1441218405574606873),(1397,76473745596113478644940969),(1398,16175161566),(1399,136905573965977),(1400,8670965116276560994461),(1401,53331683262478),(1402,53331280257041),(1403,136905507012789),(1404,8191340772507713495179),(1405,74962293209729256813887688),(1406,5132051340522759500811255714250940),(1407,190225914224722),(1408,851278747542053002),(1409,173181470933052),(1410,157232243359761),(1411,94906506713487256108621874),(1412,950312853796749386),(1413,134156727894235),(1414,8892402614600809709737),(1415,14497136799),(1416,8191345281055344517259),(1417,1292583126337929242),(1418,1860048775021150222),(1419,4612172457219889520669),(1420,126039482614154373561286682),(1421,134156726722611),(1422,1026919682966642856),(1423,360328654200455185),(1424,981886983818403975),(1425,47758325740864041715720239),(1426,4169374028910339285009),(1427,1139540462862344379),(1428,1049464069583937707),(1430,1135044011537342633),(1431,136905574187176),(1432,623996742166819333809060110510),(1433,896266359129325582),(1434,86446829890299503409848367),(1435,1067478468093370536),(1437,71938244396500788295458962),(1438,75264524673617571024830633),(1439,8670811983992216232071),(1440,1139544861915488429),(1441,4612203982417885093917),(1442,14899937363),(1443,16711876725),(1444,1288061931101593614),(1445,14161469587),(1446,1139543212648267957),(1447,122059884716167),(1448,8781713157805590683853),(1450,190229672452187),(1451,12323893270796965593160),(1452,98832305488410670100766730),(1453,14497235103),(1454,9335079443521531822237),(1455,190229672321098),(1456,86749393237969451354644511),(1457,1878069771875786859),(1458,1711436585663078507),(1459,72846562277375322143342768),(1460,136354073067610),(1461,190229672321050),(1462,102816619479187),(1463,1085498367919333575),(1464,1085498367919333552),(1466,16308953269),(1467,139104530219221),(1468,1139544311555612853),(1469,481935191062077469),(1470,1085496717980950733),(1471,193521630584920),(1472,16309248216),(1473,21542740056),(1474,8892402629446632841386),(1475,1094495119531548811),(1476,8670969634721742938251),(1477,122608029483066),(1478,136349106462736),(1479,5132029044302060292531397067882630),(1480,1139516821147566234),(1481,3579064702804949336093),(1482,1135043461982617789),(1483,9335137998014745559241),(1484,87421510361227),(1485,851282596369686674),(1486,12282192019),(1487,1058449279075721355),(1488,9298240007917838819515),(1489,9150589446846235230297),(1490,1058452027854921882),(1491,1292583126337576989),(1492,128655075008587),(1493,1071985917487882413),(1494,122060287844487),(1495,1876089),(1496,1139544862318362829),(1497,16712106073),(1498,1504321033469116496),(1499,8892357580805304238225),(1500,1121521666105114818),(1501,136905372664009),(1502,14020647011082119422011),(1503,76171514204273409133043880),(1504,9335124487215729164461),(1505,76473302905787504613982402),(1506,1441220604597854264),(1507,1441220604597854256),(1508,1139547611030003880),(1509,1139539913106481325),(1510,1116991675648278696),(1511,136905372663977),(1512,2398346975798534291481),(1513,106113475665950),(1514,4169401040061937737753),(1516,8892393620597372199057),(1517,23287701601),(1518,1089993170245247111),(1519,1139516821147672748),(1520,136905506881717),(1521,16912449651),(1522,436899197137584202),(1523,1589832798117167152),(1524,136355146809450),(1525,1089950282312065105),(1526,995415378108162204),(1527,123616834470152191827386402),(1528,86446239720618525935222831),(1529,282280554205729115229634494482),(1530,1026942225639629000),(1531,133605562712211),(1532,1121529913046376658),(1533,136905506963669),(1534,15638184137),(1535,1094477525197996179),(1537,1089990971155439762),(1539,36574175444400738629328943),(1541,1562782060006162458),(1542,139104932790453),(1543,579421831558053461083539857467),(1545,1135041812513931444),(1546,1135044011537268916),(1547,14898896979),(1548,1558295504352665629),(1549,623989185088899911247272476778),(1550,1022419931495751815),(1551,16107069552),(1552,28991823952),(1553,1860108706390867982),(1554,4612122911576070512688),(1555,8080520683829738029195),(1556,544988885588344857),(1557,3579078221848289452046),(1558,123615100291544634567647238),(1559,1711543788650373173),(1560,117269494144196338226946082),(1561,122407096840658888262115334),(1562,1441187618846318617),(1563,122105197422654854925770786),(1564,175934544551984),(1565,8855491099955487432747),(1566,16242311280),(1567,981870487519322139),(1568,133605831155925),(1569,6973639411135840378894),(1570,8781442908838773792903),(1571,1058449279075868826),(1572,4169446099150908645405),(1573,8892402596458196713614),(1574,139102986346675),(1575,6899902026121131114550),(1576,9335169500120178032760),(1577,1094478076094660755),(1578,128105319817359),(1579,601707171482019217629267410998),(1580,1121529913046163637),(1581,9335151511563211907253),(1582,599230081297019199089445920914),(1583,1288079523287638030),(1584,626466576841461225469494444186),(1585,1139547061341249709),(1586,114912589840528),(1587,9298023808193931870364),(1588,9298023808193931911324),(1589,3579078226249758760989),(1590,8966135548799832473746),(1591,71939720181062681064857742),(1592,14899888271),(1593,14899888262),(1594,122060488728710),(1595,133605831172274),(1596,133605831172277),(1597,16616688737389691836617105506075492358),(1598,8966135553747634798738),(1599,1135035757280059467),(1600,71938244391981243870298246),(1601,1135039063399309484),(1602,139104395731117),(1603,16912924796),(1604,8929061901823105974406),(1605,7158178974346951868550),(1606,9335151499467107565724),(1607,5132053817913626334644123978662043),(1608,122606150434846),(1609,1876088),(1610,76171182131326297667141807),(1611,132504104689837),(1612,133055739748507),(1613,623994324130717185555184304282),(1614,12282093703),(1615,8929061901823105974415),(1616,56523849801464234482458638),(1617,9335133471322622247056),(1618,11806479192865622056977),(1619,4219216619733198953004432920502408),(1620,4888640139334331138165801559138478),(1621,564567459146241844491674910864),(1622,1139547611231813799),(1623,1121515617113063580),(1624,508960090112999438),(1625,12886392896),(1626,1504264404458881038),(1627,864777994169081871),(1628,1491040),(1629,34155991790795351010713614),(1630,16107618416),(1631,19647110851798349423779854),(1632,1089970077414260850),(1633,8412584591307564245127),(1634,73147133340642768407642226),(1635,564559297937638673671957897362),(1636,837768498281513018),(1637,409871551522095118),(1638,71939498793112749145948328),(1639,846779545692659851),(1640,71938244450550581296488618),(1641,71938244450550581296488621),(1642,10671571086),(1643,810742502202261534),(1644,76171477058538600523563058),(1645,864790096045736000),(1646,100617260753031),(1647,7084337941660231131200),(1648,1085464278964977830),(1649,7084391984856363483200),(1650,102816283992218),(1651,8634076146023963771018),(1652,91280983642259673844105254),(1653,106112603701276),(1654,32340979549720044529565727),(1655,12483239994),(1656,1139543212648366256),(1657,1504261105521393734),(1658,1504261105521393678),(1659,133605562146950),(1660,995414278327754909),(1661,999895335215251591),(1662,96217939001479),(1663,986391134476787871),(1664,8670987648018593210506),(1665,824246152782291087),(1666,986391685037899935),(1667,15704416362),(1668,67101803171706582932209798),(1669,16175194339),(1670,1139547611231781052),(1671,9335151511563211866284),(1672,8855491084563197567006),(1673,8929174493463661887622),(1674,6494042137350181625991),(1675,76473265980763713637466300),(1676,136905574187175),(1677,131957436268591),(1678,8191336268907012153500),(1679,1067475718978773158),(1680,981871587366625310),(1681,9297704004786128953403),(1683,16443531443),(1684,1139531114798727325),(1685,139101174456496),(1686,10604142622),(1687,7490215850328657715346),(1688,1139547610761617589),(1689,8855306445776849993777),(1690,76473745654671820283650242),(1691,190222692999194),(1692,8855504605810728960144),(1693,136352395354159),(1694,73148203422957272362016968),(1695,1139544860908757149),(1696,7305734908138730094727),(1697,1927641249855528986),(1698,134704335896755),(1699,134702456807590),(1700,3948013097824922320910),(1701,139101174358189),(1702,1071953480082833547),(1703,15772401839),(1704,1932160244726063133),(1705,193521630584849),(1706,71938871666864637804363931),(1707,8892402629446767059117),(1708,10552519497145680912398),(1709,1071984816164249742),(1710,842273746303697030),(1711,76171514199768713148104873),(1712,16175194158),(1713,1080963972637270070),(1714,7121262966551994310710),(1715,16040738950),(1716,15637864617),(1717,9298276039463032750258),(1718,837756402579759239),(1719,869297544433631387),(1721,7121262955002826727478),(1722,1134986279256858705),(1723,7084337941660902293647),(1724,623994323983066653078063677499),(1725,4929100957977402469016370397888576),(1726,119860794843274),(1727,1071985919300157644),(1728,5132051337498636936644635561001099),(1729,130857656164570),(1730,74055635675429096513593486),(1731,7489887054016190734367),(1732,132507124932784),(1733,8929282590301354418349),(1734,563012083009724476),(1735,136905574187191),(1736,7084265882967285121088),(1738,15973703839),(1739,71939794188743396533059756),(1740,7158160955549590634634),(1741,873798944769065098),(1742,136904768463029),(1743,79172421288017),(1744,9039985566143269421200),(1745,86321931272208),(1746,76171182144862937689718954),(1747,39549157744366023161490262293113553030),(1748,71939498851661743459262606),(1749,96217939001483),(1750,1116991675178483832),(1751,1597599),(1752,1630361895557619754),(1753,1094498966950027442),(1754,111232981865750740874043440),(1755,842270998598467723),(1756,132504104698025),(1757,4462655056206179551408873255616652),(1758,133605830836371),(1759,1139541010403442861),(1760,124806650757288),(1761,8412557571359201657000),(1762,133605830877331),(1763,106115422871725),(1764,7121285486199667286183),(1765,106115489980585),(1766,65893947393870761792094364),(1767,1012654900665982928595003260938),(1768,8191345281055143190685),(1769,1950091625946628116),(1770,8191345281053867892870),(1771,15637995654),(1772,1085463728873414798),(1773,68915671624569631903293594),(1774,13577312604388730609711),(1775,1090000867967975594),(1776,68915893003520062491336849),(1777,1094478076094898346),(1778,1026923531660001448),(1779,8412557571358731853959),(1780,11677196303),(1781,9335169527061367193780),(1782,1080980472493310064),(1783,16711819465),(1784,8781501455634198216843),(1785,76171182144862937689759914),(1786,133603750527158),(1787,76473450493254742402875596),(1788,16644292638),(1789,5111746641950376894593562957013039),(1790,9298280542513910939817),(1791,12766281934770598281242),(1792,12483739706),(1793,1032518163946133988449536409626),(1794,133605361016971),(1795,648580475593957425),(1796,810742502202212376),(1797,9298280530967495639244),(1798,12282355881),(1799,846779546028318867),(1800,1026919682631098536),(1801,1558295504352665631),(1802,118761350299795),(1803,819735405792378983),(1804,100065357152390),(1805,1982519),(1806,409872650027130902),(1807,80273610948723),(1808,14630674522),(1809,981870484633411611),(1810,10552519480646496935950),(1811,12483190842),(1812,4612231007312976240665),(1813,1504258905759604750),(1814,999917877955125402),(1815,14631223386),(1816,1491059),(1817,8633913996085943459883),(1818,98967590600800),(1819,16644980918),(1820,16643940448),(1821,16644980832),(1822,711654509138894875),(1823,32342123247851515010080782),(1824,100953939833753197487767566),(1825,27505239328232134907518990),(1826,15704965226),(1828,98967590600806),(1829,1562849680038518810),(1830,460561452792494988758448734255),(1831,27505239328232134907518993),(1832,4612095886679368613917),(1833,10551947470166701629457),(1834,32342123247851515010080785),(1835,4612167953619255377949),(1836,133605965389978),(1837,1504242962169978911),(1839,1441214007528095791),(1840,1441187618913443865),(1842,16443154528),(1843,1292669990642393148),(1844,16711983320),(1845,837769598330101899),(1846,138555110088899),(1847,1099011913835569335),(1848,873801144329429130),(1849,3357640720776872411162),(1850,960679253586773158480243392546),(1851,4929214851785857893864218459160721),(1854,1288059732078305297),(1855,37783101309056310873382959),(1856,252561531298705554139634548742),(1857,27649777761),(1858,19261169761),(1859,819735405792379001),(1860,16175054894),(1861,4612167953619255418909),(1862,193530758594657),(1863,4612167939325604257809),(1864,119858982084698),(1865,1139547611231649980),(1866,11584825526706659319834),(1868,138553297944777),(1869,9150670558927856787632),(1870,1949855),(1871,8966067981611013931187),(1873,648574427944181786),(1874,1085497268340654256),(1875,1139543212648169648),(1877,97025262704693799339647007),(1879,8892402629995650211985),(1880,11585037196439035723823),(1881,9150589469390250139707),(1882,52174511276858908223245567086349860904),(1883,8892195431974849200280),(1884,1116998820996800571),(1885,1414230892335292442),(1886,55311713847557664968933407),(1888,76473745663674069454127261),(1889,76473745650166568704188588),(1890,103916131229862),(1891,1288079525166833695),(1892,1360187695934291982),(1893,11142306355109513519118),(1896,130304678666394),(1898,75264229273503114548084790),(1900,977334449815912496),(1902,8781708637711677890730),(1905,1026937276696379469),(1906,9187573052623585460403),(1907,8781708637711678005421),(1908,131951059804241),(1911,995398884292706461),(1912,121508585685149),(1913,131957033337015),(1914,8781438404139701903502),(1915,8781492448434943303822),(1916,819741997224288271),(1917,8781442908838840901771),(1918,8781474434036165386382),(1919,16644874355),(1922,4169401058205087793199),(1923,626470506071704371203474423965),(1927,8892357563211104788625),(1930,136128068075627420567365118791552516448262),(1932,15369650290),(1934,563016480384884765),(1935,9187564045974891733137),(1936,71335294353921087464898728),(1939,292766964282376209),(1940,508960088569348143),(1941,8892402614602017669289),(1942,139103590629532),(1944,134702188167317),(1945,71939794179726302613209256),(1946,62129387085872),(1948,9298239962829606625341),(1951,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2241458ecb0b25 0x13de6a7874b0a7e 0x1cac77e8a2f0fdd 0x14fc224858703be) (w 0x384c04480070ea2 0x4a434e8b051d8e 0x10cc27b87bd0b2e 0x13844468aed1196)) (q (w 0x2614378866d0d1e 0x13c437589eb0dce 0x124419285f1104e 0x216423d831f117a) (w 0x11cc26e84030832 0xb7c45988df113a 0x86c79044f78192 0x1ef4763853f1c1a))) (q (q (w 0x11fc275854d0e56 0x17c441384f70c52 0x1bc4336831f117a 0x124442c847b09e2) (w 0x2fd444e88df111a 0x100c06488b31d32 0xb7c23984dd0832 0x63c54387bc863f)) (q (w 0x124444688c507d6 0x63c3968a2488f7 0x119c44644f7913a 0x11ec45e84f709d6) (w 0x324270889d063e 0x17a43cb40c985be 0x350c16fc9d10692 0x2cd218fc8e1064a)))) (q (q (q (w 0xc7a233ce3d1a6e 0x13de25a847b8dc2 0x2fa223dc47b1a6d 0x26145b482dd0cfa) (w 0x56c291848c85bb 0x137c1d8815b9c5a 0xc945fb870716ee 0x12340448b3289f3)) (q (w 0x1a6c48d874b07d6 0x32427c84890892 0x148e1a48e7289f3 0x13ec1058565823e) (w 0x301a33ec8950f16 0x4a45344417882e 0x6b429f8df91236 0x14f234ec69b09f2))) (q (q (w 0x235c45b453d9c26 0xefc46c85e91126 0x34dc36f848d0d96 0x37e448d812907d6) (w 0x13e634d869d09f2 0x268c1a48e4b1a6d 0x38f43bc87a50f6a 0x1cb6153827a8d3b)) (q (w 0x38f449e847b1235 0x2c640447b89d6 0x18a42858c630022 0x14fc0448e0d11ba) (w 0x10cc3368ec7127e 0x34dc39086e30856 0x2de46e2812907d6 0x1c1c4708df91236))))) (q (q (q (q (w 0x13e427580c911ea 0xc9416f44f98d36 0x159c2c18b7085bf 0x22ce1d88bec8fc7) (w 0x22cc1928bf702b5 0x38f427b893c82b7 0x1224224815b0d36 0x13de21987b682b7)) (q (w 0x1232457cbaf115d 0x10842b3858316de 0x23844578b5d175a 0x23d427c80c902b6) (w 0x236615d890e82b7 0x345c02784f30686 0x12ec57d84df0856 0xc7a027c8b30ace))) (q (q (w 0x22dc18fcac512e6 0xc7c464490f8bd2 0x37e4711804f121e 0x13ac0648f2d127a) (w 0x384c1a18e4a809f 0x2dbc245844915fa 0xc7e09488e10ace 0x188410d85d71b81)) (q (w 0x3702487c0ad0a9a 0x185c2de85c1058a 0x3834487c90f0ade 0x384c1a1853f0892) (w 0x19b44c28d431d8e 0x1bc4373897307ca 0x23742198ac50e42 0x23846fc8129063e)))) (q (q (q (w 0x35fc26c83bd09d6 0x56c02784db0c52 0x1a6c06484f911ea 0x1aba0adc0c9134a) (w 0xc7e42488971b3e 0x24ca26cc20b0df5 0x26440ad44f981ea 0x20545ea87648df7)) (q (w 0xe5c0cd83949267 0x38344a08306872b 0x2384796894196ea 0x23d24c4c0c902b6) (w 0x262429f89df804a 0x1bec0ad88e10712 0x36244c68ccc9313 0xdec6dc82a50a02))) (q (q (w 0x14fc1c489de931b 0x262431488e1131a 0x263606486fb02b6 0x4ac65a8b5916ad) (w 0x17a41f58cf3025a 0x1eec3cd87b505b6 0x4ae219853d073e 0x4ac0948d371235)) (q (w 0x56c75989888257 0x17a41e2412d8df6 0x48407986310d7a 0x2c140bf8427024a) (w 0x19b43638741011e 0xf2c37886e70336 0x1d945ae843309da 0x21f444387ab1746)))))) (q (q (q (q (q (w 0x216c3e888811116 0x26240cc898d025a 0x3240ad86fb09d6 0x2122096c0c9134a) (w 0xb74373415b8cfa 0xfac58442dd89e2 0x19f648d8d1d0a7b 0x1b9c336898508cd)) (q (w 0x56c33e84f10de2 0x4b40d6853f0922 0x22cc25d415b864a 0x119c0ad869a88cf) (w 0x11cc192868b09be 0x31c20adc0c9025a 0x12443a5891b0a7a 0x12444b684f088cf))) (q (q (w 0x23d40d684670a7e 0x2932233c15b025a 0x1a6a25dc5831afe 0x56c26d84bb08ce) (w 0x350a0adc12d0192 0x14f6278846792e6 0x261448d8b551a39 0x64477484ed0dce)) (q (w 0x1f74002467d8922 0x26147128d370126 0x1bc4373839f0cda 0x38f42788a890d3a) (w 0xbd419285a90cfa 0x56c47a849105ba 0x4b423988b3095a 0x153410d8786800b)))) (q (q (q (w 0x161c66e8b751552 0x164c2fd879685bb 0x14fc14585dd071a 0x1bac47b89eb05ba) (w 0x108421984ed0de2 0x238449e88dd05be 0x56c248800511ea 0x137c20684190772)) (q (w 0x72002c12d08e6 0xc5440a830b03be 0x1bc429f88f7071e 0xd245c984f10516) (w 0x211c43e8789110e 0x4b424880051116 0xc9c4d4400582b6 0x3ba454484ed1306))) (q (q (w 0x224681844911e6 0x14fa00ec74b1482 0x384c6fc801d1a82 0x29043738449130a) (w 0x11d4210843309da 0xf54470893d11ba 0x124425683b507be 0x22bc250401d88e6)) (q (w 0x56c09688f5003a 0x1a6c064800509b6 0x11ec02788f4800b 0x2a6a00ec69b000a) (w 0x276c46f859f0c2e 0x13c09587f4809f 0x1b1c1ee83cb0c52 0x124427886e7130a))))) (q (q (q (q (w 0x276c00e8b5d11ea 0x4b400284eb08fe 0xd0c487404f8192 0xf946a1853f1c1a) (w 0x238454381291d8e 0x25cc336804f1bf2 0x124447a84f10de2 0x7426d84eb0c52)) (q (w 0x4b4002847f0192 0x250447040058d36 0x12b41dc89910032 0x11cc06488b309be) (w 0x1475c8005025a 0x1c1c4e040058d36 0x1b8c321832d0576 0x22543c5811f1a6e))) (q (q (w 0x39145aa85bc803b 0x2c6c25a404f8e0e 0x1bc43218e3d160e 0x12c2095c6e7130a) (w 0x16f42248c190c66 0x13c437389850e0e 0x32341a1801d0922 0x4b400285cf08e6)) (q (w 0x4ac278401d8192 0x47c485415b89d6 0x14fc2778bf085bb 0x2d9c29386290b0a) (w 0x9fc26f8413064a 0x2054054866d1306 0x1bc447b838f0626 0xd0c43e849109e2)))) (q (q (q (w 0x3242e78473191a 0x4b400284a70eca 0x20546c78315908e 0x1bc447b838f0626) (w 0xd0c248884709e2 0x3242e78473191a 0x7443e84a70eca 0x20521c6c12d000a)) (q (w 0x7e444185f10616 0x316c1bc82d50152 0x323400e838d008e 0x142e7812d08e6) (w 0x27945ae401d8192 0x1425180c9003a 0x354434f401d825a 0x80c174832f0b82))) (q (q (w 0x149c2a689ef1c6a 0xd0c2e7895f0b06 0x14841e8438d823e 0x40c35c84310782) (w 0x225c1c8838f17de 0x58c07080e3071a 0x47c48586a70cba 0x1d9c3c588931092)) (q (w 0x1244447885f0faa 0x40e1a184a70b9e 0x1e0c08f8c0b1831 0xba42e084491306) (w 0x27bc13f8dc10406 0x3a9c29385490a9a 0x173c248895f0b06 0x3c143c9438d8686))))))) (q (q (q (q (q (q (w 0x353c29f82dd0f06 0x13c4373812b09d6 0x173c2488103071a 0xd403941038686) (w 0x1d0c6cf8091016e 0x217c44781951a66 0x384a01ac8970faa 0x262c4e38b071636)) (q (w 0xd43d685070cce 0x1974326811f0a7e 0x60201ac78b05ba 0x205c101808901ea) (w 0xc2c2a68d5b0f5a 0xd46a7858709d6 0x47c0f480a9195a 0x11c3b3878b1c6a))) (q (q (w 0x1dfa01ac5cf1682 0xb743c781550be2 0x56c6a74073951e 0xdd401a80730a7e) (w 0x129c2e784910206 0x3b141c040358686 0xc4c4f78cad102a 0x23dc29f838f0b0e)) (q (w 0x260c44386f10516 0xc94423831509e2 0x129c3b283430922 0x1064206803510fa) (w 0x323426f84030826 0x32400e85cf08e6 0x58a039c12d000a 0x16407083c30232)))) (q (q (q (w 0x1bfc38086c30ce2 0x2a4c79a823f0ac6 0x198c36389eb0a3a 0x1bc437386eb0152) (w 0xb542198ac503d2 0x11c5a08375110e 0x1d943c4888300e6 0x216c43f87d110fa)) (q (w 0x10642068343006a 0x137c64684030826 0x3242e784730c16 0x14cc0968005094e) (w 0x3c144264035803a 0x161c1a1837b0a7e 0x22446bf89a11bda 0xd426d8b5d0976))) (q (q (w 0x11cc00284a3003a 0x16064812d0922 0x761d683af09b9 0xe9c2458491150d) (w 0x21846d787a90746 0x152442e886b07d6 0x7430b848f0c52 0xe9c1d183a50b7a)) (q (w 0x2382002c0050752 0x1449a403595ba 0x1ce59888e080b3 0x1e043d18ba712a5) (w 0x317c24040b7905e 0x32630887290cda 0x1edc410840509f1 0x32423540e18ee2))))) (q (q (q (q (w 0x40e1f580708193 0x20e429f87391062 0xb1c10b87868233 0x56e1f58af4825b) (w 0x34dc02a808b025d 0x1b1c4c284250962 0xfac21a84f30dce 0x1e9c3cd87310117)) (q (w 0x4b419e412f8f6a 0x40c39d412d867e 0xacc664418190a2 0x1124599423f855a) (w 0x6c218ac489091a 0x378c3fe806b0276 0x1401a8934871b 0x1ce457a808a806b))) (q (q (w 0x1374418879d054e 0x1f1441c882b07d6 0x218c270815f000a 0x3202045c5850e0e) (w 0x2c00a8011014e 0x1e74150829b054e 0x316427584dd0772 0x218c2c2808b035a)) (q (w 0x462045c0350e0e 0x2b5417c43a5831a 0x8fc3ce8629062a 0x46407b880d0e16) (w 0x137441883a50f1a 0x1441c853f07d6 0xd4383886309c2 0xd0c30840f78116)))) (q (q (q (w 0x181c2dc85c7067a 0x124438f8c870912 0xfac2588ad3130a 0x1cda08cccb91c8a) (w 0xfac1c980710626 0x1bc472289b911ee 0x9fc7878cb909e2 0x16f424886010b4e)) (q (w 0x46422484890b8a 0x60208cc70718b2 0x14fc08c8849031a 0x106420983b90116) (w 0x62c383886309ba 0xd407b84e1026e 0x46607b8add09d6 0x2b4c04b84910629))) (q (q (w 0x255c39b41818902 0x3c3c3368a01025e 0x13c44dc85a70de2 0x16f424884a70c02) (w 0x60422484890b8a 0x1c1c72283eb00e2 0x6920c0c53f1972 0x1ec40878ca11e1e)) (q (w 0x9fc7228481012e 0x18a400c85a31966 0x31640af80050302 0x137420c84130772) (w 0x218c270803501ee 0x22c08c853f0e0e 0x2052045c0f715ba 0x20bc44185f115ba)))))) (q (q (q (q (q (w 0xd7a045c0050116 0x16207bc2a50b0a 0x1ce04580f700e6 0x14fc41880df1c01) (w 0x57c0c781808233 0x106420983b918b2 0x1c1c431811909ba 0x1384039800501ee)) (q (w 0x32a43ce41818116 0x285a1afc3b90c52 0x13741af81811b72 0x218c08c836518b2) (w 0x1407b80730e0e 0x1372039c08b09c2 0x3de15285850f3a 0x21f43fd80df1d21))) (q (q (w 0x1c1c441886301ee 0x6d2039c08b00e6 0x10cc45f408b8276 0x46608986fc81ef) (w 0x4ee424899b063d 0x3da045c13f0115 0x3de214842707d6 0x22720c0cd1109c5)) (q (w 0x367c22743038606 0x225444b874307d6 0x39e0738010863f 0x1d9c1458097197d) (w 0x205c44b899b0f5a 0xbec00f435f9092 0x397c28182e10482 0xa2c79a8f2909c6)))) (q (q (q (w 0xc04720401f8352 0x4b60b5812c874b 0xc7e44b88d5063d 0x1b1c13283a512c5) (w 0x1bc4373868f0cda 0x4be500812f09e6 0x66c19f8203063d 0x4ba18fc36502d6)) (q (w 0x66c19f8ee90406 0xc7c1b2815f02d6 0x622097c18f0a7e 0x4dc67d415f826e) (w 0x235c28b853682d7 0x2b1437386c713e6 0x210441d883907d6 0xd0218fc8371062))) (q (q (w 0x88c0d843a59286 0xf2e2dc8606876b 0x18bc19f43d18912 0x2a84306810f0e3e) (w 0x2dfa1eac55507d6 0x13c4c28cb90dce 0xe44424404f8922 0x6c1088235158a)) (q (w 0xe7c066805b18e6 0x25cc322853b0892 0x1c9c1a188f713e6 0x18341ea87290e3e) (w 0x155402785c71542 0x321c12c83eb197a 0x2f6c65e404f9c8a 0x3914066c3eb0962))))) (q (q (q (q (w 0x13c24484491972 0x13e0398005063e 0x18244cc81fd04ed 0x14ec2e282030f0e) (w 0x1c7c32289f30892 0xf54306834306da 0x31641f58cbd0aaa 0x181c2e38e450e0e)) (q (w 0x21244cd86da880b 0x171c1ea8343154a 0x11fc72285bd197a 0x18a464384050922) (w 0x218c26e83b9009e 0xd4002831f0e0e 0x1ba2027c4e100e6 0x13c465e840596c6))) (q (q (w 0x16f424485c70922 0x321c72280cd0892 0x2122066c7071972 0x23dc4b98ac51cbe) (w 0x18341a187290e4e 0x181a1eac55507aa 0x171c2de843188fe 0x321c7228cbd07aa)) (q (w 0xc7c027853f019a 0x1cc3838005006a 0x5b41da8340806b 0x13e1668cdd071a) (w 0xc7c01a82cd1de1 0xd600284e100e6 0x3361b28dcb0259 0xd40668add025d)))) (q (q (q (w 0x1418f84dd0772 0x1c1c431807309c2 0x3a446e2804e806b 0xd4417888309c2) (w 0x21f2027c707000a 0x22342aa884709c6 0x37c5ea8814819b 0x6643d5876510fa)) (q (w 0x13c3fd80cd031e 0x1cc01a8885110e 0x10344db403589c2 0x11cc244404f8832) (w 0x2b1440b407388de 0xeec26e40cd9042 0x3bc4270412d8772 0x164470812f859a))) (q (q (w 0xc7e0028e0082db 0xe364e389970fbd 0x17c4674801f1125 0x1a2437480cd197a) (w 0x32cc643838d0d52 0x6c40f4867302be 0x80c114821f1c22 0x171c2e985b50a9e)) (q (w 0x181c1e8844908b6 0x5cc19f401f8912 0x2b1465c438d826e 0x98434689730773) (w 0xe34101815f0112 0x32f4659853f0516 0x30bc18e8e7482bf 0x265c3168f2909c6)))))))) (q (q (q (q (q (q (q (w 0x1f0440c880f11ee 0x3cc078839d07da 0x1fa45ea86f10dd2 0x12044dc84f1120e) (w 0x57c1af8c87197a 0x14fc00f8491094e 0x12242da8606803f 0x44e089868c82bf)) (q (w 0x7a1c6c3131e51 0x4b40b684e115da 0xc7c027840d0832 0x7e01a807309ba) (w 0x3bba1eac10f0955 0xcfa1e8c36507a2 0x109c087851b0072 0x1a3c33686c702fa))) (q (q (w 0x2f5437886e7103a 0x12044dc84ed012e 0xd9465e8cb90866 0x14fc1e884910073) (w 0xc7c0c7819915da 0x5b4270801f1a9e 0x2ee4501401f806a 0x4b402783d189ba)) (q (w 0xda416388fc889f 0x149c04b8dc10956 0x80c209859f0902 0x15242a68ee704fe) (w 0x137420c840d0f3a 0x3c7c708446f9406 0x10643ff82b70a9a 0x2ee446f847f1dce)))) (q (q (q (w 0x14fc237862917ea 0x4b474c84e1089e 0x7c31484eb1c02 0xade002803502da) (w 0x3cd21e8c12d07a1 0x32f465c828b148e 0x1f0450f444f9966 0x14142ae84ab073a)) (q (w 0x2f5418c80f303d2 0x138c79480970fd2 0x12044dc8e11120e 0x321c65e87ff0516) (w 0x113c248847f06be 0x6429f82031966 0x10340278ee70a9a 0x380415b83d10832))) (q (q (w 0x4b401a816d000a 0xade00f84eb0c52 0xd7e705840d081d 0x10643ff82b11e41) (w 0x2ee446f847f16ce 0x18a40968af106be 0x181c6938ef086bf 0x152429f80390922)) (q (w 0xf4420c840d009e 0xadc18f819906be 0x138400f862909d6 0xd200fc03502da) (w 0x160c6ab403995da 0x2f3c6648e0b009f 0x370215bc00517c2 0x167c39585490a4e))))) (q (q (q (q (w 0x237c23f8419009e 0xe415b8bf51772 0xd474c816d0b06 0x98201cc01f025a) (w 0x153c3c682030226 0x14fc145815f19f2 0x15a027c83b1a9e 0xc7418c85150cf6)) (q (w 0x3ca479a868f0aba 0x13b43ae86f109c6 0xa2c0278491094e 0x1f142998d4f0a7e) (w 0x10cc41488371066 0x1e34130404f9076 0x2b8c6cd40578516 0x1a3c02b853f044e))) (q (q (w 0x15341018ac50de2 0x1034027862909d6 0xe441d83d10832 0x1442088291062) (w 0xd474c816d09c2 0x2b7400f4039803e 0x24942a440398072 0x1da41e88419081a)) (q (w 0x20c406f853f0b0e 0x5b400f803915ba 0x7e01a84e1000a 0xd61b280b51929) (w 0x20bc097801f1c5d 0x1e0a00fc01f000a 0x13ac0b540398c8e 0x15e69087b4809f)))) (q (q (q (w 0x129c0d08d770311 0x1c1c5bb8c8f0c0e 0x7c47085cf063e 0x6ec04e81a6816b) (w 0xdbc0c483290f0e 0x270462c8c8f191a 0x27942e78d0b00e6 0x7c470831f0c56)) (q (w 0x2d431589bd0b12 0x7c470831f0b9e 0x129c4d240b58342 0x2d600f88e1016a) (w 0x19ac089c4eb0341 0x7c47085cf016a 0x260c79a8852816b 0x4b624888f30276))) (q (q (w 0x2640c1809d0749 0x14740ff812d14b6 0x18ac40585470152 0xd0c6a7853f15da) (w 0xdbc6e0860709be 0xc7c0398c8d06d6 0x7c2e780b5097a 0x181c25381a111c2)) (q (w 0x26600f88e10b9e 0x181c096c47f12cd 0x1874206854d0666 0x18a42e78c8d09be) (w 0x4bc2398606825f 0x173c18f80b50132 0x181a04cc01f11c2 0x268420c80b59772)))))) (q (q (q (q (q (w 0xc7c04c83671442 0x26600f88e10b9e 0x2641b889a11d81 0x26600f831f11c2) (w 0x4be3fe806b1bc5 0x16604c8add00b1 0x269209dc7071b89 0x16f42248ad30922)) (q (w 0x20e41f585cf0e0e 0x7c02c8831105e 0xa2c76c415f800a 0xd0c576883b0c0e) (w 0x173c4188073191a 0x353c29f80051052 0x5ae00f805902be 0x2ee452b8be11991))) (q (q (w 0x173c26d86b316ba 0x1cac1c0416d906a 0x2fd423f8c8d13de 0x18a4459860708e6) (w 0x20d40af816d02d6 0x1642e78099000a 0x11c6c7415f803e 0x1642e78add02be)) (q (w 0x3a1a00fc01f0132 0x34009801714ca 0x173c43b83a9074e 0xe9c416801d0b7a) (w 0x16002801f0752 0x5e3148df11225 0x1e3c44183110f65 0x35541a0401d8112)))) (q (q (q (w 0x7e31482cd14ca 0x22243ca83110f71 0x9e4044801d0bda 0xdb42998707003e) (w 0x222200ec62919a2 0x15e42d1401f94fa 0x231c2c28dd9054e 0xfac2798ac50856)) (q (w 0x25c3a6853f1132 0x1b9c62f8b050112 0x1b7c4c2866d132a 0x222408b801f0dc6) (w 0x16613c853e803f 0x165204cc0471659 0x15cc1de815f8752 0x5ae4c98ad70b9e))) (q (q (w 0x20320b6c2c5037d 0x2eac2d141839c9a 0x34c07442278ad6 0x20da074c47d0b86) (w 0x1e8a15bc78f06a2 0xc7e3d587b51646 0x20bc41c83110f01 0xc1c174875286bf)) (q (w 0x5645184365942e 0xe9601681e482b3 0x7946a680a704f5 0x338462a827887a3) (w 0x1066047817e881f 0xa2c49885e311f5 0x113e04b828b05fa 0xe4a237c35b0c21))))) (q (q (q (q (w 0x1ae2239c8fb0bc6 0x25ea23ac4950932 0x181a23dc3eb0416 0x19046a1447d9a8e) (w 0x12ee0ba81a0895b 0x208c0aa828b10a9 0x182226ec8991c36 0x1fc0d044ef87c2)) (q (w 0x118c3684521817e 0x151e21c8ab288c7 0x5f401180c501f5 0x240c04b817f04c6) (w 0x194c1d5854711c6 0x3f424e86d70db2 0x1ee470d88711152 0x1ee207dc5f31132))) (q (q (w 0x291c2c7454f812e 0xc6418e81b90482 0x151c4988e5f0d02 0x21c445486a70e12) (w 0x208c0aa88550fca 0x27b22a3c8991c36 0x267c35581ef0872 0x16c31683930de6)) (q (w 0x98407880f30202 0x153c0bf826302fa 0x1dcc2a388e31206 0x21c445485f301f6) (w 0x55442a84910fca 0x22643dc8e1b1046 0x3b8c1d540fb8262 0x122429286d908e2)))) (q (q (q (w 0x644b2849d0c0e 0x3f62f9849101fa 0x1824303852515a1 0xeae04b842683df) (w 0x233c2ed82331981 0xc741aa86070c76 0x22a41c983910632 0x2f3c14144398fca)) (q (w 0x231c0988491093b 0x386c411825901f6 0x43c1018dda8a8f 0x5f41308795107a) (w 0x238c4818c5f127e 0x153e70d88231156 0x1ae42aec42d09e5 0x153c35386e70872))) (q (q (w 0x151c2738889012e 0x4c45e780fd0ee6 0x55442a80fb118e 0x22a443988ab04b2) (w 0x226470d882310e2 0xd5207dc7b90922 0x352c66040fd863a 0xc2c1838a7705da)) (q (w 0x208c44c81550a7e 0x14bc30284399c36 0x151e42a858b0946 0x14fc18581d90871) (w 0x386c411889902aa 0x10e642a86070b16 0x14fc21c8e0d0a8d 0x386c411885502aa))))))) (q (q (q (q (q (q (w 0xc1a21cc1311132 0x91c6608547880e 0x231c15283970132 0x22640aa853f0872) (w 0x386c41188550262 0x158e27585448a9f 0x171c30384a7033e 0x13cc37489970c22)) (q (w 0x9542d1842b0172 0x9e42a38cc113c6 0x233c1a18a0b0a9e 0x4c40238099072e) (w 0x10e44638585054a 0x208c42a81550a7e 0x158a04cc8991c36 0x127c70a40b993ba))) (q (q (w 0x2d2c0538a2d0766 0x744604439801e 0x208c43984e7061e 0x2cec16b81ad1c36) (w 0x77c27f83070872 0x9e405c81d91982 0x21cc70d88230b0a 0x181c25381a4803b)) (q (w 0xc1c21cc2ed0173 0xe240d789fd0b22 0x9e40ef88730132 0x7470d88230b0a) (w 0x386c411801d14ce 0x274c08a853c803b 0x2ee43ce81750f2a 0xbb417586070922)))) (q (q (q (w 0x208c43988ab05d2 0x226404c883d1c36 0x1ac66a87b9060e 0x299c0d7822300c2) (w 0x208c0ef858510e6 0xbae00e826f1c36 0x189c3ca8051119d 0x385446f860102ea)) (q (w 0x34c15d8cd50f72 0x6bc1838b4b01aa 0x2dc42d185a1107a 0x85c12482470432) (w 0x9bc1758cc1166e 0x22ac0ec81df003a 0x22643f288711152 0x16144398e1b1046))) (q (q (w 0x7670d88230616 0xb5c175c2ed1a31 0xc1c185801d0a8f 0x153e0078e1b1046) (w 0x11b453b81510439 0x153c11182790c52 0x764183801d1156 0x386c411830b03be)) (q (w 0x2b643ca454f801e 0x233c64d88c11bb6 0x208c04c88ab043a 0x151c46384ff1c36) (w 0x26c032874d17d6 0x3c2a7827300ce 0xc2c0ec8307003a 0x9ce44c8e1b1046))))) (q (q (q (q (w 0x24fc2a3c9c91969 0x196c44488c107d6 0x224137854509ce 0x7446384ff1132) (w 0x279c41e83070586 0xc2c0ef8273035e 0x153e4398e1b1046 0x10cc27384791111)) (q (w 0x208c46388990a8a 0x86c460883d1c36 0x359c660854f04f2 0x6bc4f38b4b0586) (w 0x77c0ec801d04e6 0x208c43983070616 0x51c6d5401d9c36 0x31cc5a586b708da))) (q (q (w 0x77c00e87b909d6 0x7670d88230616 0x13ac5ce814708d9 0xc2c0ef826b19aa) (w 0x9ae00e8e1b1046 0xa9c14d84391981 0xc1c04c826b0712 0x208c00e830b03b2)) (q (w 0xbac18542739c36 0x9cc70d8823060e 0x230400f87948587 0x87450c8151027e) (w 0x22ac00782d714ee 0xb0c27f826d060e 0x208c139830b03b2 0x9ac3dc801d1c36)))) (q (q (q (w 0x4342778b5c803f 0x5d40d288cf094e 0x34c41e89d3178e 0x7c0d789e701aa) (w 0x1d3421d8abf0722 0x330414c824d049e 0x77c13988c70586 0x9ac185830703b2)) (q (w 0x21cc455801d04fe 0x208c04c83891132 0x2ff4297401d9c36 0x4fe0788638803f) (w 0x9ae27a84911769 0x312a139c4e718e9 0x50c6ed42c38b0a 0x7600e813085d7))) (q (q (w 0x2f3c2d08d3513a9 0x3ea21cc1c10a4e 0x201c44c8499092a 0xcfc41e40fb803a) (w 0x8c0f68c7a89df 0x98c13080c500b6 0x19b4347817f02fa 0x80c76441ed85c2)) (q (w 0x208c1a2883d067e 0x43c04c80971c36 0xd0c00e88070d1e 0x13c44e28428868b) (w 0x17413281d70a36 0x1a3c04b863700b6 0x19dc3368963018a 0x80c19384ee80bb)))))) (q (q (q (q (q (w 0x30c402e802304ca 0xe3c1a18345186e 0x386c3f288711152 0x2641428899012e) (w 0x19b44b1868f021e 0x3b2202ec01d100e 0xc8c079863700b6 0x30dc33786971172)) (q (w 0x208c3f288711152 0x201c14082851c36 0xc8e04c80c5003a 0x259425385270505) (w 0x23343b983278032 0x174191831b0632 0x208c347866d12c6 0x201c04b80991c36))) (q (q (w 0x1bc4278405d803a 0x22645c1889900ba 0x174482817c80bb 0x226400e8807012e) (w 0xc6e27384c880bb 0x314011805b0c71 0x258c0be826304c2 0x8e04b88e31206)) (q (w 0x1bc447b81ed0725 0x25c02e84f11306 0x22643f288711152 0x17600e88070132) (w 0x1ee2130cbb90c11 0x1274098405d80ba 0xc8e00e8e1b1046 0x1adc29080651da1)))) (q (q (q (w 0x122c06c8cc11a26 0xf24469830708fa 0xe2470d882303c6 0x7400c81310132) (w 0x43c3d888c0868b 0xc346e18ed10ef6 0x25c455802d193e 0x2427388890f72)) (q (w 0x168c2d28525068a 0xa243a683230c52 0x9fc04c801d100e 0x4c470d8823179e) (w 0xc2a1a2c05d0922 0x386c4118521128e 0x7400c80990712 0x10a411e8cc08853))) (q (q (w 0x18a42d28525068a 0x9fc144874d0646 0x2f3c00e88070132 0x124470d88230262) (w 0x64141423d80ba 0x2f3c11e80fb0ee6 0x7470d88230262 0x1b3a11ec05d0922)) (q (w 0xeac1c9839103da 0x123461183bf0d4e 0x22a407d87730032 0x124404c87e510e2) (w 0x1ee400e8807012e 0x22646118ab28507 0xc8e00e8807012e 0x109407980f114d9))))) (q (q (q (q (w 0x1b9c33686c712c6 0x222424c84f30de2 0xc8c00c84e70ee6 0xa243a68bb708c2) (w 0x25c11e842b0506 0x22ac3dc805d0922 0x22643f288a910e6 0x17600e88070132)) (q (w 0x4c427581ef0911 0x17424888731156 0x534716423d876e 0x122424b8b4b08be) (w 0x4c42758bbb091a 0x208c02e801d047a 0x127211ec4911c36 0x17400e813109d6))) (q (q (w 0x14f2141ce1b1046 0xd2c64f8189021e 0x8f404c8899107a 0x7402e84eb1212) (w 0x208a11ece1b1046 0xc2a191ce1b193a 0xc8c0c4834598ba 0xc8e2758e1b1046)) (q (w 0x340c655442980ba 0x11b435b8d5d1622 0xe24484823d0852 0x13ac70d88230132) (w 0x22ac5dc84a700ba 0xa0c09884a310e6 0x1adc0a48328847b 0x7404c83891912)))) (q (q (q (w 0xca62758e1b1046 0x129c11e88cf0646 0xc8e02e82830262 0x28fc64c8d851761) (w 0xc8c64f830b0312 0x386c411801d0652 0x2ee4253805d09d6 0x21cc14188ab0262)) (q (w 0x13ac484823d119e 0x17670d882300ba 0xe420f9c1f30de9 0x7b647b839303da) (w 0x123430483d71de5 0xa0e00c84a7047b 0x208c02e823d0261 0x1bc427a423d9c36))) (q (q (w 0x1ee407d809703da 0x2643f288711152 0x2264219880709ba 0x4c41418773118e) (w 0x386c411801d00ba 0x63462e89d281f7 0x2243b78cd50616 0x1bc447b83530722)) (q (w 0x242411e849109ea 0x137421980fb09d6 0x386c411805d118e 0x7440380991132) (w 0x17605182c2803b 0x2aea04cc3df0095 0x10cc4da40a3812e 0x8f61ad8e5e81f7))))))))) (q (q (q (q (q (q (q (q (w 0x1322141ca331bbd 0x6cc42b4323829a 0x9601288488653 0xd121ebc3eb15a5) (w 0xd160a284eb15ba 0xff21efc7330a6d 0x2c6d34429881a 0x86c16144618022)) (q (w 0x39543d6447d88c2 0xcc224bc743112a 0xcba24ec20b0576 0xc5a11cc2410472) (w 0x176469e42418cf2 0xf940878a54862f 0x1692264c4c518c2 0x2c4c49f44dd8a4a))) (q (q (w 0x133c31144ef8252 0x224c2f688988a43 0x1d9c4ec8bd08a8b 0x39222a7c849102e) (w 0x246468b45638ff2 0x102c05645798ace 0xa6c66945918a92 0x7f429645958b0a)) (q (w 0x170e10d8ef48a5b 0x17763148da904f5 0xba617882e90b81 0x371c6e58267072d) (w 0x1eac62487b484cf 0x1de43d187ad0f6e 0x25c17e84728bc7 0xd8c14b8cd088e7)))) (q (q (q (w 0xe9413b45fb842e 0x71c76143a584f2 0x342c6d987cc8c2f 0x189e16381c70b06) (w 0x131a317c11f096d 0x1082319c4c51a5e 0x378c61e46478c52 0x7644538de48c9b)) (q (w 0x197619a83068ca7 0x91c32e8a491879 0x1ff461e46538ca6 0x1ac326465d8ca6) (w 0x1974329886f1ce2 0x1ac4ff8c3c80d7 0x1e24570878080d7 0x15d4497464d8ef2))) (q (q (w 0xa2c12f46538382 0x19762f6801c84bf 0x3c0a787db19cd 0xf601e810c8cdf) (w 0x249a338c313197d 0x8942c3827903ea 0x19ee1148cce8ce7 0x123233ecbe709e5)) (q (w 0x23b458246898032 0x167405f468b852a 0x2aac3d6459d91a6 0x34e430c819e8d2f) (w 0xdbc0238a4b1a56 0x18a44f88590833f 0x1a7621b8cba8c33 0x1ace1c889810c21))))) (q (q (q (q (w 0xa0a22fc47108bd 0xe5c0d042838452 0x1a5e34b87b688e3 0x163c4298f390721) (w 0x19a447189eb0d4e 0x300c22f86068d6f 0x1ef414586b28d7b 0x1ef41ad87b70f4a)) (q (w 0x225a361c7a50ef2 0x1ef2368cee91b3e 0x1edc3d687a50302 0x8a450c8c9a8303) (w 0x29dc18546d78c52 0xb0416687871bfa 0x6160c28a4a8db3 0x7041668c97177d))) (q (q (w 0x1bd606f8e3a8de7 0x67c6f546fb8a7e 0xb3440282511bc2 0xd8c0e481c10582) (w 0x38ea0cfcdc70032 0xb3429f80df0de6 0x6140cf40df9b8e 0x6165ef80df81be)) (q (w 0x67e0c282cd0de9 0x14fc1338eff1989 0xb0416582cd033e 0x179c0df419f872e) (w 0xa7431e42679982 0xb04166862904ce 0xb340cf83330df6 0x1b620cfc18501be)))) (q (q (q (w 0x6140cf85f31926 0x22e206fc30701be 0x120c2c6210bae 0x177c0cfc6290f7e) (w 0x6163108625030a 0x38342ff84e71e59 0x6141bc837b06ea 0x99e70685fe830b)) (q (w 0xdee286837906ea 0x26fc13f8ee90cf9 0x372c2ff85010546 0x6141bd850d0aa6) (w 0x6141bd89bf11ba 0x5b405841859a96 0x352c0c28dcb060e 0x2c47068c508163))) (q (q (w 0x139c44540b1830a 0x1eec0948492830b 0x6140cd818f0e9e 0x124a1bdc0df107e) (w 0x6141bd8797023e 0x177e3a780df107e 0x177e2ef84eb0f75 0x33c23285ad0d29)) (q (w 0x18f61a88c6b154a 0x118c58c86e90ab9 0x22b40678b43119a 0x19f615d811f06a2) (w 0x387437180ff1ba5 0x18f424c867d1832 0x6743dd8cd90eea 0xd4417a85df032a)))))) (q (q (q (q (q (w 0x6141bd8797023e 0x37c41f80b111a2 0x383445785fe81ff 0xc1c16288b8830b) (w 0x61629f818501fe 0x37c29f8cef01fd 0xe5c0c38a2a86f7 0xe5a0c3c2970c52)) (q (w 0x177e14b86291456 0x168c2a9860d1179 0x13cc278842b0bea 0x199c47189970dce) (w 0xa5c3148df9127e 0x6743b645f58bd2 0x13cc278849b1222 0x17a449f88e30dce))) (q (q (w 0x13ac2ef80890bea 0x13ac6fc80b101fe 0x2c629f818506f6 0x3fc0c2c5e90c9d) (w 0x232a07fc2590162 0x18441bdc4f30866 0x17d668c85c70bbf 0x17d412a86291561)) (q (w 0x238c3738667132e 0x91c13b8d4b0686 0x3fc14b8629072e 0x10ac2d184f681ff) (w 0x4ac64845f58c52 0x17d427989710cba 0xa5c0e08b490f66 0x9541a1818713c6)))) (q (q (q (w 0x17d63148a2b0112 0x17d43d18c5f1715 0x61c3148a2b0112 0x1de42738e248beb) (w 0x28ac04485f50f02 0xe5c4f181870c52 0x3fe07f829701be 0x199c4c58adf07f5)) (q (w 0x1e2c3d680891692 0x278c0c38a2b113a 0xa5c31483971a96 0x3fe06f80ff1062) (w 0x15120c3c3eb14a9 0x383471a8307058a 0x363c09845f581fe 0xc1c20382ed058a))) (q (q (w 0x17cc6498266880f 0x2c470682d484cf 0x3fc12c84e704ce 0x2b6a058c4070bea) (w 0x20c43a187ad011a 0x16dc4fb8053112a 0x73c0fc8605182a 0x14fc183830b0576)) (q (w 0x3fe1a180df0162 0x1d0c10188d51c9d 0x3694418889710fa 0x18a42bd805317a6) (w 0x14e06f80b10a7e 0x14c6af8a5f0871 0x16dc1c2819b01fe 0x7d43028c15072e))))) (q (q (q (q (w 0x139c183830b03f2 0x37c058862909d6 0x14e2f98c930bfe 0xc2c65681550a89) (w 0x14fc029804701ff 0x190476340538162 0x99e094832d0d3e 0xc2c08f81cf05c5)) (q (w 0x23540c780910f16 0x99c3d681950e86 0x225c41884e710fa 0x99e06f80b10a7e) (w 0x189420685d909bd 0x225444e8bab1682 0x1e2c048847b06a2 0x13a40c7887d1b3e))) (q (q (w 0x94413f83430c52 0xd5a171c2a90e86 0xb8c3d6808d04fe 0x2c429f8831112e) (w 0xe5c154874301be 0x8b611680530686 0x8b61168adf04cd 0x27bc0e78adb1129)) (q (w 0x31943a1830b0122 0x2c429f8629032a 0x99e1a180df1062 0x1a7c04b86411691) (w 0xaec13387ad07f6 0x1e2c5b885a3060e 0xe5c44e837704aa 0x20c411682ab190a)))) (q (q (q (w 0x2c406f853f0c52 0x2c429f815500a6 0x8b60aa87ac80a7 0x20c43a182b91129) (w 0x14fc0298d3a84cf 0x55429f42a98162 0x20c424b887c8573 0x140413f82b50572)) (q (w 0x2c415c42e38a7e 0x25c0b08ec68573 0x20c43d6887d112a 0x2c406f853f0572) (w 0x2274745878a82c3 0xd5e418887d112a 0x14fc0b0818f02aa 0xb8a0b0c0df0162))) (q (q (w 0x2c406f816109d6 0x55473241618552 0x365c2cd839685c7 0x2dd430284ff06ca) (w 0x38ec0e381c30c52 0x2c415482b91cca 0xaa45ba816101be 0x28c29f416189ce)) (q (w 0xae614c853e8147 0x14e21b2c437084d 0x15121fdcccd03b2 0x176c62d440782da) (w 0xc141ee86dc881b 0xf761628be115ee 0x12dc32683511119 0x199c4c589c7065a))))))) (q (q (q (q (q (q (w 0x184221bce231c4a 0x265c1968e130b5a 0x4a4333898b138e 0xdcc1ca4497927e) (w 0xe56160830686e7 0x27fa26fc6d9060d 0xe9c5324539805a 0x16922a2c1b1036a)) (q (w 0x1764290459b8b0a 0x149c2cd45218766 0xef45dc8bac8b37 0x17662868b368b5b) (w 0xa1a2edc28b1875 0x161c56142878b0a 0x18f6273891c8beb 0xc8a326c5cf0b79))) (q (q (w 0x1614313432389d2 0x51e275814689d3 0x172139c00904e5 0x160c5c2405d8432) (w 0xeee1dd85208c4f 0x89a254c1c50951 0x161432342278b06 0x142e2858a428a43)) (q (w 0x103a323c4a71429 0x734230440f8b0a 0x11860d58682839b 0x7ba06cc0d91c29) (w 0x139c6ea41ef874e 0x19760a48c268c9f 0x8c2022c3b30089 0x160c23e42318b0a)))) (q (q (q (w 0x7160e2843888fb 0x21f2141cb9f0505 0x180418b4439981e 0x19f6048869c862f) (w 0x9e2264c4cf0991 0xeea341c2250b0e 0x17cc0d943bb875e 0x1a760e08b3c8367)) (q (w 0x11236cc5831bed 0x19ec1414045887e 0xc5e2e783168507 0x23414488ed02f9) (w 0x1bce2538b80811b 0xdae1b7836b1b81 0x5fa37ac1511b6d 0xdac31145478a8e))) (q (q (w 0x14fc171862286d7 0x7ac15480b106ea 0x1bee27381ea85c7 0xb1458c86671c49) (w 0x13ac1168e3b012e 0x20c443e811f06a2 0xdcc0aa878b113a 0x37c15480b10a7e)) (q (w 0x1bec17181eb02c2 0xb8e0b081ea845b 0x19a44f588e70b1d 0x154c3d680971692) (w 0x1404310819504fe 0xdcc3c583751946 0x20c41548e65112e 0x37c058853f02aa))))) (q (q (q (q (w 0x139c270437583d6 0xaa4058837306ea 0x7ae171822d03d6 0x8b625c85b31b61) (w 0x22404b87110a7d 0x22ac002861e85c7 0x24a21b9c50f0a1a 0x421bac3671342)) (q (w 0x12e631489d71b06 0x324c0df84bf0609 0x38340dfc1eb0be6 0xd840df450d9a96) (w 0x1d4a2c7c805072e 0x130c5e481bf1a96 0x14fa2d9c1eb1016 0x140428681eb01fe))) (q (q (w 0x10a2280c5b301ff 0x16246ef82830982 0x2e446f18251164e 0x9b41ca8b1d037e) (w 0xd9c06f81f50c56 0x324c07f85010616 0x123a06fc1eb0be6 0x14c183894b0b72)) (q (w 0x37c0e381c1146a 0x29da029c1eb1a32 0x7ac2f9830702da 0x2b8c3eb40ff81be) (w 0x3fc0e181dd146a 0x14fc0aa81eb00a6 0x1c6a029c30b01be 0x1f1c36080ff8866)))) (q (q (q (w 0x1f5c43d86bb0dde 0x6fc4f18dc715c6 0x76406f81eb07ba 0x5b6029830b03be) (w 0x37c0b68a77060d 0x2c46a7830b03d6 0x351468c405380a6 0x7ac183830b18e6)) (q (w 0x2c7a0b6c053000e 0x9b643e84fb0252 0xaa405883dd1911 0x3c00381eb02da) (w 0x2b7451a40b180a6 0x346406f8da102db 0xa0e0f580b10616 0x371c0ec8dc9037d))) (q (q (w 0x2c6058830b0506 0x37c0f181c302d9 0x7ac1858053000e 0x764151858e82db) (w 0x5b6058830b02da 0x237c48f863d1399 0x16743048099017e 0x6fc2e8827100f6)) (q (w 0x76417886a11242 0x37c2f98c931a32 0x26c0b68013000e 0x66c0ca839700a6) (w 0x2c40f582a3033a 0x9d410c838480f7 0xe5c0cd807b1d8a 0x14c06f82a30136)))))) (q (q (q (q (q (w 0x283203dc16d0162 0x2a7c0e181c10336 0x5b403d830b03c6 0x14c00380df0162) (w 0x11c64b84de80a7 0x7ac2f98c9300a6 0x266576805280f7 0x6543d68ced1061)) (q (w 0xc1c15d8267112a 0x73c0aa83970686 0x14c0b0809900f6 0x17cc203830680f7) (w 0x1ec02982ab0562 0x1ee185815503d6 0x1eca04cc5ed1125 0x3a22058c9e11d46))) (q (q (w 0x14e029816100f6 0x6403dc4eb0349 0x10b41f840df80a6 0x5860c6874682ab) (w 0x1afa0b6c26d0e85 0x262c4cb832f0c6a 0x11ea0dfc17d0cce 0xd7c3d141eb8512)) (q (w 0x388c38381be84cf 0x139c13389cf063e 0x13ac029853f004a 0x18942a98598837f) (w 0x1be46a183430692 0x388c71286670c82 0x940cf84e706be 0xfac291426d80a6)))) (q (q (q (w 0x1de43d18e3d0416 0x6fa138c7ab0f6a 0x14fc012827104da 0x6fe27384eb00a6) (w 0x1e4c3c58ac116fd 0x350c1a183491d26 0xe4423426d833e 0x37fc38386348073)) (q (w 0xe413689cf04e3 0x262c4e389970dce 0x389433388e30c82 0x13ac2f1835f1c46) (w 0x9c2136c4e700a6 0x199c4c589c7132e 0x99c4e78e231c4a 0xaf438a861084e3))) (q (q (w 0x126c24a805106a2 0x1d943c48815085a 0xf343e8885b10fe 0xd443d887908507) (w 0x13cc27882830aae 0x271c4cb86e71bfe 0x14c33388e30872 0x388c2d480391c4a)) (q (w 0x9c6138826784ce 0x154c29f8eaf0e61 0x2c5c18f842b086a 0x38f41f583511996) (w 0x1ed43de87790f46 0x9c613887ab0f5a 0x38c03b864b0d71 0x58c0b28207041e))))) (q (q (q (q (w 0x2a743dd4077865e 0x15d427e40e38f5a 0x1b9c071820795ae 0xc9431785e3130a) (w 0x1eac3bc87b507d6 0x38c10387b6841f 0x2a2071c7ad158a 0x13f43db8a930a3a)) (q (w 0x2b5c749855304aa 0x2922103c6eb13d6 0x14ec08789a30406 0x1a5c28f87b28507) (w 0x1e82151c7b70f76 0x2ba42f587a500a6 0x1e8a154c6250686 0x83c16d83eb0506))) (q (q (w 0x154c15185670f6a 0x81c3dd849b0552 0x1b9c47b898513e6 0x1eac3d680e30de2) (w 0x14c78e87a481c7 0x1e8a103c7bb1346 0x181c095847f1cde 0x1eb42788aa50b8e)) (q (w 0x1e941ad84e70f56 0x4ae275877900a6 0x1ba44cb8b4708dd 0x114c2e880e8841f) (w 0x335c3bd8a2d0e0e 0x10ac21a8bcf0e62 0x83c56284f30f6e 0x1e94095849117c2)))) (q (q (q (w 0x81c3d4862900a6 0x1de40cf80e30f7a 0x13ac3aa84e70f5a 0x19ca071c4eb0902) (w 0x1532074cd01143a 0x254414d85a31afa 0x12d2095c56b0436 0x3aac5e342078fce)) (q (w 0x2d8449f420f8696 0x1b5c68042838696 0xaa62c080ac8547 0xaf650e8df304f1) (w 0x16442d18b290b3d 0x196a178c8010ad2 0x1604125831f8d0e 0x139c056845316ee))) (q (q (w 0x31041d98629076e 0xc7e273831e872b 0x96418f86870455 0x1e8c1908aae863f) (w 0xf763aa87bd0f76 0x9ec0d8802f0915 0xa8440481d9050e 0xebc166831f0a7e)) (q (w 0xecc4aa80d908a6 0xe542b584b91882 0x139c31483b7015a 0x1d9407a8814863f) (w 0x2fec18f88e0872b 0x27a4215871c863f 0x2fec47043af89e6 0x6144748a9887e3)))))))) (q (q (q (q (q (w 0x185437444078bd2 0x2344094834b075e 0x246c49a84071116 0xebe3148df9127a) (w 0xbc0188007140d 0xebc00c848b0792 0xfc402982cd11ea 0xedc1d984eb0c52)) (q (w 0x171c4aa8bfb1882 0x139c18f84530b7a 0x3746ff431f96ee 0x25c0df43af8f7a) (w 0x20fa1d9c0e30a7e 0x38a190c75d0642 0x13ac1c484e704ce 0x16f4300848a84cf))) (q (q (w 0x1fc1b681748713 0x101e77b853e87e3 0x10e61b78dbf0c49 0x1ce439d8c250ea1) (w 0x1ef461287a488df 0x280421b447b8f46 0x641d9449b816e 0x388c5378e248767)) (q (w 0x1e0408b8aa089bf 0x20bc42088391076 0x60c35b8e2489fb 0x5d44798a010d86) (w 0x286450e8ca701d6 0xe5c32d800f0dae 0x95412885d904ae 0x37bc1f080ad0aa6)))) (q (q (q (w 0x18a40e0852f0762 0x140629f80190a3a 0x3263c480c90f31 0x14364ec81171265) (w 0x27ec58c8ac51139 0x238c25286e704ca 0x14340be86670cd2 0xcc04480e10192)) (q (w 0x171422d8485023a 0xe1436b8ba10666 0x38c0d083970686 0x18044cc853f0032) (w 0x7fc3148da50406 0xfdc28084b903fa 0x139c275819f063e 0x1b1c4f58a8a8193))) (q (q (w 0x18a456286e70dd6 0x13ac65c80e107ef 0x20447780ac81c3 0x22450080bf0a1b) (w 0x7fc0fe80c901c2 0x369430c84b90406 0x18a400c853f0a02 0x13ac18f819f09ce)) (q (w 0xfdc65e40c98a3a 0x86c1d240e19972 0x2ca46f943f78972 0x18a41fb45018c52) (w 0x3cc46de80ec87ef 0xd2c094868a8a3f 0x225c4ae88310e86 0x65c3d6887d113a))))) (q (q (q (q (w 0x20ec14188528a47 0x3822c0c8cb110e 0x14041fb8d5b0112 0x139c6c1851d0192) (w 0x23c79f40c98c52 0x10442a445018902 0x14022a4c629083a 0x14022c7c089017e)) (q (w 0x18642a4858f053e 0x2ee4400821b1c22 0x13ac3148d830c12 0x7ec708450189ce) (w 0x251c400827b0436 0x25942808bb90946 0x139c6c180890c12 0x144c40e45018c52))) (q (q (w 0x32f433680fb12ae 0x13d437884811372 0x16662198cbc8b1f 0x12440708cb90b1e) (w 0x1676275860912ca 0x36622d80d90b89 0xa8c6fa85010b39 0x39ac115450189ce)) (q (w 0xcc3478a288b3b 0x9fc0fa81fb0de2 0x3ac0ba847109e2 0xb441998ab50672) (w 0x11fc24185c50b3a 0x152465c86090922 0x36941548203075a 0x67c27386290382)))) (q (w 0x140429f8019063e 0x271456241fb89d6 0x11c604b83ad996a 0x3ac0ba8cbd01c6) (w 0x67c27380090996 0x13ac29f8019063e 0xb3b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282282671486287045049480241183),(2,16309264602),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(11,8228090126223656927371),(12,14966702233),(14,1982578),(15,131957033517224),(17,124836680609126723541549087),(18,1004408282301333551),(26,41875550227419882432167304620816531553),(27,3122240455364105195389349438561857214248787978),(28,70730204092648838742138894),(30,972888030699487367),(32,4612122903329330552849),(34,596752388456989396940082192529),(35,139104932995265),(36,63140865388219903370051411937302478914),(39,842269348257308807),(40,2535548817783202240660741470543901),(41,1581239),(43,1053962170175938590),(44,1071953479747092526),(46,1085463729074856075),(53,1080966727188471920),(56,53331280388113),(57,14899978453),(58,10478160494420411228179),(59,28685136484094631051983799917461345535257603153936),(61,122608432644240),(67,65893393987040002270527634),(69,1022419930287661190),(70,2398346971400487780369),(76,942176),(81,783667021790568474),(84,139104933011688),(85,95668115996815),(86,8781713157805590659276),(88,6862900449932649218145),(90,1121530462936334530),(91,539798078008911648117070708783),(92,1121530460520038544),(96,3579078221850168516630),(100,343046003006894592616827733871043437559924),(102,193530154106934),(104,623976791237723302306901311535),(108,1094498968762122387),(110,9298140900131283918875),(111,122607828844688),(112,72544220164528517518524430),(113,1094497315467755550),(114,842273747041992851),(115,8412557569709195894923),(116,71939757254718454488228009),(123,100954161428872561898864654),(124,1139543211641249949),(125,508960090112966670),(126,1012672734756945604285812719641),(127,4612194984015662899229),(129,481938492549881873),(130,3166841945927421368051857362902655245186474010),(131,16040878255),(132,4169432588351825109009),(136,981871590655615111),(137,122608432677016),(140,24361443425),(141,9335174031210079281335),(142,623994324130717167960246534278),(149,8892402629446565486765),(150,9335174031209878200498),(151,1094478076094898315),(152,2031858),(157,133606367748243),(159,1012654900665982928595003195398),(163,986388934379659398),(170,99740291264849180652822538),(171,9335052420824926757018),(172,8191340764260302307484),(173,481938492549750801),(175,16376553667),(176,87421711335440),(181,76473745663681218024734920),(182,65891770313228460428320799),(184,62871116281940435107168392),(192,76171182126824895115812894),(193,460568706568809681494231875631),(194,14966267994),(195,3948013103322480459790),(207,16309280989),(214,16175055023),(215,873790146729820294),(216,873792345753075846),(217,999899731583770721),(218,124804368777350),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(223,601709589481227896429837778958),(226,9187564047072457261225),(230,71939498793112199188775054),(232,2089335797133173826439968242941962),(235,10847144912192706764806),(237,788223404620783751),(240,100067236446375),(241,95668787273862),(242,100066833784966),(243,481935191867383830),(245,264946674421239429850191765518),(246,8782530966338704686193726175043598),(247,9187564041576375804108),(249,297137347494716231541116469282),(253,343046003006894592616790840382896018456745),(258,2170465435547780508135207559380998),(259,409872648148041742),(260,96723363809133160428929071),(263,73446855637470453929738271),(264,163425616307353245215308726278),(265,777516413555760094553181634604),(266,11142315338119445266463),(270,76472970648196653763477643),(275,1085496716772851885),(277,837765199746654346),(278,7343088965789655503639749220188186),(279,9664618512),(280,72846414644858892733243558),(284,1414190210337841178),(286,11806479219254303776797),(287,8892168412026620747834),(288,1116998272919207993),(289,106113409007632),(297,10201489432),(301,129357461045743320324849679),(302,1360178899841269774),(303,11142342363015744405542),(304,1121523865866567874),(307,5111768929709702206257982612897806),(309,12988012117588576051280),(310,4929219815636601428633961297543182),(312,343045006045327982659677536241164580225038),(313,1794195),(321,73446855637470453929598990),(323,1085468127255666827),(328,508960088569380911),(337,623994324019996187069093732527),(340,623994324130717185557264957612),(347,837755300987322429),(348,97318390079534),(350,623994324130717185554378997899),(351,11289920813158069854226),(353,1085463729074946190),(356,1099011913835520147),(361,837769598330101906),(362,981883686357368922),(363,1089973376486105234),(365,12766200828187340161050),(366,124830593980743173806710813),(367,1116978473857425467),(369,8781708621766811967503),(370,4929105909737559610537468450955402),(371,63140865398124028221031240494364557378),(372,133604757184693),(373,68916852234211894783967389),(376,596759038692817022555247976628),(377,76473598022154291630325941),(380,14899888311),(382,256735418551492639),(385,1135039063197065312),(391,8670987650767372263578),(392,481935189988319246),(394,999917870639562766),(395,626472924550627486656362078408),(397,120960977551514),(399,1094498969231990964),(400,9150422813657874776121),(401,990912328102273183),(403,1121528810648748185),(404,74961592035267478635159616),(418,102816619421851),(425,1950159247186976782),(426,123617277192009961460531234),(427,76170960693835117894565935),(428,12885426231),(431,70730204065627240575262734),(434,1504264402646474766),(437,9335151504415446753448),(441,139103590629490),(442,9334921798841533825192),(445,1585405623406657633),(452,9187573051525080694982),(453,564566551271195428713596698780),(454,4169401045560032878617),(458,8043600154838469697559),(466,8781469930986696687784),(469,1504246260704862239),(470,62128917135374),(471,104581381609640745281765500),(473,73450877622220202200907932),(474,7158178969948368552070),(476,23623811185),(477,1139547609620979900),(482,1468229558448218118),(484,13423403142),(485,1121529912375271603),(488,589314471318675612729565380742),(490,5718706861473416863758),(491,481938492550217810),(492,133605361328329),(494,623996740063548213289200132126),(495,13023964328121953173595),(504,66497819940297229514997905),(507,581899224122172415016483283112),(509,4827792910523117849955081175556268),(510,119860459298954),(511,128656552321162),(512,128657491845258),(514,1589839395724075115),(515,8781492447333552603182),(516,126039482375444899868139551),(518,9335174029561348759733),(519,8892380082308551925930),(522,76171219038350535755694252),(523,4464621025927287545903),(524,157232243326993),(528,9150666046528579223649),(532,121510666264714),(536,136905574047955),(539,41875103893079899000376032823240548366),(540,1139531664554606765),(542,810742502202146832),(544,1103507265045233832),(546,16107839632),(547,76473745672675772358877330),(549,856689267492555752711668318214),(551,508942495712141343),(558,8966117539350199099539),(559,1103514964244193426),(560,262473513392659557448776220682),(561,34458075608697675058839570),(563,1589871277802741786),(564,16644177936),(565,12215091228),(566,1089993170245271686),(567,623979815102010527847522107408),(568,508960089173254175),(569,292764215570456607),(570,123314123386405014953541657),(572,3948040130970847240223),(573,623979815102073578242305294366),(574,596758131740044746872449204366),(576,12215107614),(579,136904097546441),(585,53328394534929),(587,37783175023954670305665038),(589,343040851092110532613663108654292753834015),(590,11585361481450729627674),(592,1026940025743884441),(594,3481903),(596,9187564028380759531673),(597,1771099123350428139534),(598,1292633702396289050),(601,6751945224125237551118),(604,8670974137219241312424),(605,544751652661596248284513599628),(606,9335174031210683580598),(607,1026919682631073959),(609,12282372265),(612,42041460305799170941305638798668062734),(613,981886983952621703),(615,9335079443522806939842),(616,8412710713539151020189),(620,3948044634570608828463),(622,9187564047073396990128),(623,65892212823396703455666190),(624,138553297944732),(625,508966138030858287),(628,1094507216642728117),(631,3357676757270472679438),(635,1080950778497736734),(636,16624464202816157001129998),(637,119853948862539),(638,5111761502069281994993903371501599),(639,1982691),(640,343046003006894592616790840382896018456751),(643,10552519481748491821103),(645,9150670558927856992456),(646,5111761503278835184085111378419853),(655,74055672586945935891988629),(656,9150661521487938240609),(657,623994323392626708839652335712),(661,75264044959202359117365417),(662,136355549880497),(663,131957033337000),(664,136355079848104),(667,13356005721448725102683),(668,1094477526070321287),(670,6751945228524089466906),(671,1425454),(673,15906463915),(674,73449143448125039587704966),(675,4169401050506224386062),(676,1058470172212961421),(679,539799892283084789997877297183),(683,126039482375444899532595231),(684,4612194984015260254234),(685,2535581007851665260734022372622370),(686,23623114829),(688,118761350299782),(689,100067639132328),(690,3357640723525651480605),(699,616566986126356214876518875309),(700,626470506440742850863264497852),(701,1135039063399415980),(702,1080994218401956012),(703,1080983763846643793),(704,5111768931522906463735586698289166),(710,106696891032385978597474384),(711,4868228962808878938074956788531214),(712,8781713157805590659281),(714,8892204445222357557421),(715,86447494243346119557873678),(716,131953609941073),(717,9187564030578574876841),(718,22199232514039227485459897377813710104347611504714),(726,75264044986223956881588359),(728,6863008500583537827867),(737,8781708621217057087630),(740,136903694672041),(741,8892312527214696603738),(742,13724918087124272185396),(748,130304208887976),(749,72544183090809514660061227),(750,68916999835184433292689550),(751,114860940506256718399545404),(752,508963939007725616),(753,72544183234991230505156638),(754,1135043461982617780),(762,1058470171944280203),(763,563016480384884796),(764,1058442681200550027),(765,8781523983528879317165),(766,3874280170224311721998),(767,1026921332435419304),(775,14020646961053199835196),(779,9335174029561348718773),(781,1139543212648317098),(787,1085496717511073962),(790,14351864145614343323654),(791,1558295503815794717),(792,14499438098204019736582),(793,549711876443407409131537268882),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,133605428519114),(799,37783101309046965024546833),(800,3514655),(801,3547451),(802,4612194984015260434492),(803,9187433412444143427720),(804,9150639005139001606187),(806,1139547611231699154),(807,990912326826975366),(808,4169256925423617753102),(809,9335169526511745499309),(810,14462490561363849658374),(811,133605830647955),(812,3547417),(813,8670987650769452613770),(814,986391685037809803),(815,3416349),(816,3514653),(817,3547421),(818,3023135),(821,16712106137),(822,3547423),(823,8634076146022420430995),(824,2398324453952106733582),(826,3187015),(827,3186983),(828,1116992773347090489),(829,1058449279075737739),(830,508963939410108433),(831,3350823),(832,14942313105852063088706),(833,1058448728581857422),(836,118760544780441),(837,4169256927621567168529),(839,3547439),(840,282280554095039643588122443794),(842,36272091640008663909163026),(844,3383611),(845,16644784218),(846,9187564047072457400489),(849,10588723865274370416666),(850,80273610948675),(855,4169432579004432842800),(856,711649014735487006),(857,563013729458290736),(858,80273610948710),(862,1121529362753675410),(863,9298212957725321977899),(867,3383631),(868,80273610948663),(869,3481935),(870,3514703),(872,16107307089),(873,32341164021669329121959967),(874,4169401059855496077343),(875,76171182131347190804078731),(876,9335137998015014060236),(877,563013729458290744),(878,131957033336999),(880,3514715),(882,1116972981198831736),(886,1099011914909311159),(889,136905506906265),(890,986391134678147211),(891,6368958896100940945220405467365416),(892,3416427),(897,277331515939597768003812868140),(898,36835720118286),(899,1917155),(901,1121529913046130869),(902,940906974040124003450159317051),(903,13577366650333239771233),(905,13614161041142954975246),(906,297140974714950986839901093940),(908,3948013103325097975839),(909,37783101309056311880015901),(912,3579078221851175378975),(913,11585118278274758623261),(914,563013732679819324),(918,8892402596457726746766),(919,132504104698029),(922,76473745663674071132086466),(930,9298275989428407902297),(939,16912449657),(940,684627416971264024),(944,16913465468),(945,133605360918667),(949,1116971880478531599),(957,8892389112049942503569),(958,11678310537),(963,1026919683100868776),(966,837756396002205711),(975,563012083009781857),(984,481935189988294670),(993,819735405792378934),(995,837749804301860922),(997,864771402066083904),(999,8633918497494601515146),(1001,981864992377716826),(1003,80273610948704),(1009,1139543212648112304),(1013,14966767646),(1015,1135006073687965820),(1017,1441220604597829685),(1018,104580938887782974373101627),(1023,1121529911972421813),(1024,1071985919098724522),(1025,8892389112049741201553),(1073,133605831188693),(1085,1134987379708313724),(1105,1053941280395296874),(1111,2031845),(1132,1589869078779486234),(1133,76473450479738993235148974),(1134,16644964464),(1136,2031798),(1137,3383583),(1138,2629919),(1141,2398346971951317467150),(1144,1288079525166702614),(1145,1080969473349263407),(1146,2031712),(1147,3547457),(1148,1094478076094881946),(1149,2398328957551734079502),(1151,837722313356206107),(1152,9298276039463033094354),(1153,3383599),(1155,508960087361183766),(1156,14899667091),(1158,3579064711049407315982),(1162,1085463728873529489),(1163,991328),(1165,16644915306),(1167,1026940026280878283),(1169,4787213233618450788608549353701516),(1173,136905372278937),(1174,12282355847),(1175,9150670558927856730280),(1176,1441214007528063023),(1178,16644522042),(1179,12282380327),(1180,106115489980589),(1181,32342123351451900437905434),(1182,16644571200),(1183,1288079525166702606),(1186,14630723674),(1188,14899880137),(1189,109413085282471),(1190,14027382918),(1191,1062978716488294539),(1194,133605831123122),(1196,4611978784841981575194),(1197,4611978784842518511658),(1200,122060556427459),(1201,157233317142550),(1202,16712007833),(1204,9335137999664885547210),(1205,2398346971950243561486),(1207,3121505),(1209,3514721),(1210,2892097),(1211,21542740048),(1212,134706416558269),(1214,9335079444072697127122),(1215,19261038672),(1217,436897546729127984),(1218,3383643),(1219,2892123),(1221,3416379),(1223,100617260425262),(1226,3481963),(1227,3416445),(1228,1121529912374952103),(1230,76473450479738993033724076),(1231,14315123807345938333762),(1232,16980418748),(1234,139104933011672),(1235,9150666008039900520529),(1237,1589797059895279630),(1238,999899732389216390),(1239,999895335215251595),(1240,999901933358801035),(1241,1818819),(1244,12215058456),(1245,1080962878159519856),(1248,1139547611231699122),(1249,2398346971951317434382),(1251,3416411),(1253,1121518367502975159),(1255,1134992872366907451),(1256,837755299443515453),(1258,623997044324505297010971508908),(1261,16309330130),(1264,837756402579324955),(1266,2040037),(1267,12550856851),(1268,1585403424383631457),(1269,3481969),(1271,1071985917487980717),(1273,3383659),(1274,94905289007684416478355482),(1275,71335294344913888814252206),(1276,1094498968963309715),(1279,133603213631654),(1280,86871082655759),(1282,11142315338119445266446),(1283,71939720181062681064751242),(1284,9003105606937009897652),(1287,68916963058801972490772634),(1288,9298244486775166017692),(1289,9150422825756194070571),(1292,1071985919098314891),(1293,1585403418477985889),(1297,1094496770007457946),(1299,1139544862318485724),(1301,1071960626908471438),(1302,75264524673627466696597649),(1307,1711436585461702716),(1308,133605361270938),(1309,13577366650333239574576),(1310,7084252354570109820987),(1311,122059884912775),(1312,1026942775663935692),(1314,842273747780214938),(1316,1094477526070542490),(1317,106115422855322),(1319,986394433816969373),(1320,133605562736856),(1321,9335110971468977643707),(1322,360328654200455182),(1323,136905573867689),(1324,14899888329),(1327,1085496715900305582),(1328,3579078226246335963158),(1329,999919527894032538),(1330,1094498968359362743),(1331,12282405011),(1333,2213875024314985824270),(1334,247615514018863101733507317766),(1335,1292566082363932698),(1336,139104597278893),(1337,8634076146574324023500),(1338,1441220604597829661),(1339,9298280542513843822759),(1340,436897547735875598),(1341,409868251980619798),(1343,596759038582087010818897346733),(1344,12885844032),(1345,436897544447148049),(1346,10552249264671740616726),(1347,3579078226249221890079),(1348,436899197540253722),(1350,436897547735875654),(1351,27649646680),(1352,16712098005),(1354,8966176068551893532811),(1355,71939757254709658328088714),(1360,4612208498113751244826),(1362,563013731606003772),(1363,139104932790485),(1364,12282306695),(1365,508966138500882520),(1366,4612172442925298835504),(1367,563009331411771448),(1368,12987593326259443466337),(1371,136904097571026),(1372,4612122915974116999197),(1373,333304857412976654),(1378,23623245921),(1379,13356163207),(1380,13577312604388260847663),(1381,27918213217),(1382,589330793994077818007768629386),(1383,9003105614084372316335),(1385,436899197540253770),(1387,1139547611231781084),(1390,16308986039),(1391,1499187),(1393,16308953235),(1394,8670969634721743126733),(1395,9298276039463033012434),(1397,76473745596113478644940969),(1398,16175161566),(1399,136905573965977),(1401,53331683262478),(1402,53331280257041),(1403,136905507012789),(1404,8191340772507713495179),(1405,74962293209729256813887688),(1407,190225914224722),(1408,851278747542053002),(1409,173181470933052),(1410,157232243359761),(1412,950312853796749386),(1413,134156727894235),(1414,8892402614600809709737),(1415,14497136799),(1418,1860048775021150222),(1419,4612172457219889520669),(1420,126039482614154373561286682),(1422,1026919682966642856),(1423,360328654200455185),(1424,981886983818403975),(1426,4169374028910339285009),(1431,136905574187176),(1439,8670811983992216232071),(1442,14899937363),(1444,1288061931101593614),(1445,14161469587),(1446,1139543212648267957),(1447,122059884716167),(1448,8781713157805590683853),(1453,14497235103),(1454,9335079443521531822237),(1455,190229672321098),(1458,1711436585663078507),(1461,190229672321050),(1462,102816619479187),(1466,16308953269),(1468,1139544311555612853),(1469,481935191062077469),(1470,1085496717980950733),(1471,193521630584920),(1472,16309248216),(1475,1094495119531548811),(1476,8670969634721742938251),(1478,136349106462736),(1479,5132029044302060292531397067882630),(1482,1135043461982617789),(1483,9335137998014745559241),(1484,87421510361227),(1485,851282596369686674),(1489,9150589446846235230297),(1490,1058452027854921882),(1492,128655075008587),(1493,1071985917487882413),(1496,1139544862318362829),(1497,16712106073),(1499,8892357580805304238225),(1500,1121521666105114818),(1501,136905372664009),(1502,14020647011082119422011),(1504,9335124487215729164461),(1505,76473302905787504613982402),(1506,1441220604597854264),(1507,1441220604597854256),(1508,1139547611030003880),(1509,1139539913106481325),(1510,1116991675648278696),(1511,136905372663977),(1513,106113475665950),(1514,4169401040061937737753),(1516,8892393620597372199057),(1518,1089993170245247111),(1520,136905506881717),(1521,16912449651),(1522,436899197137584202),(1529,282280554205729115229634494482),(1530,1026942225639629000),(1532,1121529913046376658),(1533,136905506963669),(1534,15638184137),(1535,1094477525197996179),(1537,1089990971155439762),(1542,139104932790453),(1545,1135041812513931444),(1546,1135044011537268916),(1547,14898896979),(1548,1558295504352665629),(1549,623989185088899911247272476778),(1550,1022419931495751815),(1551,16107069552),(1552,28991823952),(1554,4612122911576070512688),(1556,544988885588344857),(1557,3579078221848289452046),(1558,123615100291544634567647238),(1559,1711543788650373173),(1560,117269494144196338226946082),(1561,122407096840658888262115334),(1562,1441187618846318617),(1563,122105197422654854925770786),(1564,175934544551984),(1567,981870487519322139),(1568,133605831155925),(1569,6973639411135840378894),(1570,8781442908838773792903),(1571,1058449279075868826),(1572,4169446099150908645405),(1574,139102986346675),(1575,6899902026121131114550),(1577,1094478076094660755),(1579,601707171482019217629267410998),(1580,1121529913046163637),(1581,9335151511563211907253),(1584,626466576841461225469494444186),(1586,114912589840528),(1587,9298023808193931870364),(1588,9298023808193931911324),(1590,8966135548799832473746),(1591,71939720181062681064857742),(1592,14899888271),(1593,14899888262),(1595,133605831172274),(1596,133605831172277),(1598,8966135553747634798738),(1599,1135035757280059467),(1601,1135039063399309484),(1603,16912924796),(1604,8929061901823105974406),(1605,7158178974346951868550),(1606,9335151499467107565724),(1610,76171182131326297667141807),(1611,132504104689837),(1614,12282093703),(1615,8929061901823105974415),(1616,56523849801464234482458638),(1618,11806479192865622056977),(1623,1121515617113063580),(1624,508960090112999438),(1625,12886392896),(1627,864777994169081871),(1628,1491040),(1630,16107618416),(1633,8412584591307564245127),(1635,564559297937638673671957897362),(1636,837768498281513018),(1637,409871551522095118),(1638,71939498793112749145948328),(1641,71938244450550581296488621),(1642,10671571086),(1643,810742502202261534),(1645,864790096045736000),(1646,100617260753031),(1647,7084337941660231131200),(1649,7084391984856363483200),(1650,102816283992218),(1651,8634076146023963771018),(1653,106112603701276),(1656,1139543212648366256),(1657,1504261105521393734),(1658,1504261105521393678),(1659,133605562146950),(1661,999895335215251591),(1662,96217939001479),(1663,986391134476787871),(1665,824246152782291087),(1666,986391685037899935),(1667,15704416362),(1668,67101803171706582932209798),(1669,16175194339),(1670,1139547611231781052),(1671,9335151511563211866284),(1674,6494042137350181625991),(1676,136905574187175),(1677,131957436268591),(1679,1067475718978773158),(1681,9297704004786128953403),(1684,1139531114798727325),(1686,10604142622),(1688,1139547610761617589),(1691,190222692999194),(1695,1139544860908757149),(1697,1927641249855528986),(1700,3948013097824922320910),(1702,1071953480082833547),(1703,15772401839),(1705,193521630584849),(1708,10552519497145680912398),(1709,1071984816164249742),(1711,76171514199768713148104873),(1712,16175194158),(1713,1080963972637270070),(1714,7121262966551994310710),(1716,15637864617),(1717,9298276039463032750258),(1718,837756402579759239),(1719,869297544433631387),(1721,7121262955002826727478),(1722,1134986279256858705),(1724,623994323983066653078063677499),(1725,4929100957977402469016370397888576),(1728,5132051337498636936644635561001099),(1729,130857656164570),(1731,7489887054016190734367),(1733,8929282590301354418349),(1734,563012083009724476),(1735,136905574187191),(1736,7084265882967285121088),(1738,15973703839),(1740,7158160955549590634634),(1741,873798944769065098),(1742,136904768463029),(1745,86321931272208),(1746,76171182144862937689718954),(1749,96217939001483),(1750,1116991675178483832),(1751,1597599),(1752,1630361895557619754),(1754,111232981865750740874043440),(1757,4462655056206179551408873255616652),(1758,133605830836371),(1760,124806650757288),(1761,8412557571359201657000),(1762,133605830877331),(1763,106115422871725),(1765,106115489980585),(1766,65893947393870761792094364),(1767,1012654900665982928595003260938),(1768,8191345281055143190685),(1771,15637995654),(1772,1085463728873414798),(1773,68915671624569631903293594),(1774,13577312604388730609711),(1775,1090000867967975594),(1777,1094478076094898346),(1779,8412557571358731853959),(1780,11677196303),(1786,133603750527158),(1788,16644292638),(1789,5111746641950376894593562957013039),(1792,12483739706),(1793,1032518163946133988449536409626),(1794,133605361016971),(1795,648580475593957425),(1796,810742502202212376),(1798,12282355881),(1799,846779546028318867),(1800,1026919682631098536),(1801,1558295504352665631),(1803,819735405792378983),(1804,100065357152390),(1807,80273610948723),(1808,14630674522),(1809,981870484633411611),(1811,12483190842),(1812,4612231007312976240665),(1813,1504258905759604750),(1815,14631223386),(1816,1491059),(1817,8633913996085943459883),(1819,16644980918),(1820,16643940448),(1822,711654509138894875),(1823,32342123247851515010080782),(1825,27505239328232134907518990),(1826,15704965226),(1828,98967590600806),(1829,1562849680038518810),(1832,4612095886679368613917),(1833,10551947470166701629457),(1835,4612167953619255377949),(1836,133605965389978),(1837,1504242962169978911),(1839,1441214007528095791),(1840,1441187618913443865),(1843,1292669990642393148),(1844,16711983320),(1846,138555110088899),(1848,873801144329429130),(1849,3357640720776872411162),(1851,4929214851785857893864218459160721),(1854,1288059732078305297),(1855,37783101309056310873382959),(1856,252561531298705554139634548742),(1857,27649777761),(1858,19261169761),(1860,16175054894),(1862,193530758594657),(1863,4612167939325604257809),(1865,1139547611231649980),(1866,11584825526706659319834),(1869,9150670558927856787632),(1870,1949855),(1871,8966067981611013931187),(1874,1085497268340654256),(1875,1139543212648169648),(1880,11585037196439035723823),(1882,52174511276858908223245567086349860904),(1883,8892195431974849200280),(1885,1414230892335292442),(1886,55311713847557664968933407),(1891,1288079525166833695),(1893,11142306355109513519118),(1896,130304678666394),(1898,75264229273503114548084790),(1902,8781708637711677890730),(1906,9187573052623585460403),(1907,8781708637711678005421),(1908,131951059804241),(1915,8781492448434943303822),(1916,819741997224288271),(1917,8781442908838840901771),(1918,8781474434036165386382),(1923,626470506071704371203474423965),(1927,8892357563211104788625),(1930,136128068075627420567365118791552516448262),(1932,15369650290),(1939,292766964282376209),(1941,8892402614602017669289),(1945,71939794179726302613209256),(1951,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ba4248858f01c1 0x47405f80d91402 0xec42ce80af0096 0x2a5c2c880ad07ca) (w 0x9241258cb91bea 0x87c12282470442 0x13ac29f80190c52 0x32e2025c4e70972)) (q (w 0x5d40718cbd08e2 0xf94031825501d6 0x15442a5800f1432 0x7ec25c804b0cb6) (w 0x32428080190a7e 0x18a4273831f033e 0x286425d40af91c2 0xaa411583830a92))) (q (q (w 0x13ac029819f0c52 0x371456e801901d6 0x326273831f015e 0x884124815d0975) (w 0x14c0cf80c9048e 0x2b7400c80eb09d6 0x139c18f80af1b8a 0x18c12a84ba8193)) (q (w 0x196c2a8854b1432 0x6407580c91b4a 0xc7c0cf84e70c52 0x13ac05780531b8a) (w 0x18341bd889c8193 0x199c47189970dce 0x3860c2888a81b3 0x86c08ece0d0971)))) (q (q (q (w 0x6942868174830b 0x92e15e865a83f7 0xaa670684b90436 0x139c31480af0192) (w 0xa8c1548a08815f 0x92a064c6290032 0xa8c50481850c52 0x61605785c709ce)) (q (w 0x8ac125c2cd11c1 0x7ee0fd81a08547 0x286450480530706 0x369430382a30dae) (w 0x3ac23f85bf0c52 0x116c18f84e70192 0x2bc2e381850b7a 0x7ea151c4eb033e))) (q (q (w 0x28242a5805304aa 0x18a436b8a190442 0xc7c27380c901d6 0x2bc2e385bd08b6) (w 0x7ee15184eb033e 0x92426580530975 0x2c040de821f0096 0xa8c0e081fb0cb6)) (q (w 0x116c06480eb030a 0x171c0af85bf0b7a 0x67c27584e7015e 0x2aa42a2404b863e) (w 0x1140d240af9b8a 0xef45dc83c70193 0x13ac00c800d0d3a 0x2b42b584b9063e))))) (q (q (q (q (w 0x12c3148d8305e2 0x25c27c418589ce 0x1ad4358875903a6 0xb442e241d38f86) (w 0x1a3c12e41fb88b6 0x2ac50086f10066 0x11fc65c80451436 0xef4573803f078e)) (q (w 0x7ec0e9800d030a 0x196c1158203015e 0x2b42b584b9063e 0x139c3148d8305e2) (w 0x13ac025853f0032 0x2be4e784de807f 0x11fc242869d0191 0x12e45048c6d0bca))) (q (q (w 0xef427580ad0ad6 0x360c02582f10026 0x6418f800f0c52 0x326273803f0452) (w 0x11450080af016d 0x13ac224847f090a 0x98457340af89ce 0x5d407180af016f)) (q (w 0x32402980250706 0x67c101822900c2 0x3c0758a190a7e 0x4c1de85290032) (w 0x15ac25c831f007e 0x18a46c182f1015a 0x126a030c04b09ce 0x112423f8485008a)))) (q (q (q (w 0x9846b58ae70576 0x2a541c1817501c6 0x13ac29f819f00a6 0x6400780eb1432) (w 0xc7c00983bd0a52 0xbc4056856b0972 0xf9402584e71b06 0x18a4030855100c6)) (q (w 0x1a740d24061807e 0x11fc242804511c2 0x4c1de801909d6 0x2b42b584b9063e) (w 0x12c2738d8305e2 0x2dc01f80610c52 0xfc00983bd0a52 0x2b42b584b9063e))) (q (q (w 0x12c3148d8305e2 0x2edc0d2401389ce 0x1794254869d0b36 0x13ac18f8df51412) (w 0x12e400980e90542 0x360c17880ad0ad6 0x383431484e70096 0x2b42b584b90026)) (q (w 0x12c2738d8305e2 0x35a420a40138c52 0xfe0e086290986 0x5d43e380790349) (w 0x5f42cb810f178e 0x1a3448186410d4e 0x6fc2c0828b04c6 0x139c1c18181012e)))))) (q (q (q (q (q (w 0x14fc0128019033e 0x3ac56e805309d6 0x73c0ee81d90032 0x4c01f81c11b8a) (w 0x248a01fc30b063e 0x14c03d404587c6 0x13ac0298eb68097 0x335c1078cda80c3)) (q (w 0x18e3f78cc905aa 0x18614d801900c1 0x69203cc06502b9 0x86413e40af80fe) (w 0x14c08940b7940e 0xf842dc85608193 0x191c18384a712ca 0x640ef831f0bca))) (q (q (w 0x273c32240e98616 0x228c3f78cc905aa 0x14c10c8d7b1376 0x2f429885a51df6) (w 0x19ac0d180bb0086 0x6bc224847f021a 0x3a40af85bf0b7a 0x3b4064801903be)) (q (w 0xc7c27584e70c52 0xfc6e280530026 0x28ec2cb40438616 0x246c33689eb011e) (w 0x13cc37886eb11ba 0xa64774846f08f6 0x2ee47a827f00c6 0x2ea05ec2191799)))) (q (q (q (w 0x9e413f80630586 0xfac27740638c52 0x1ef44468841118a 0xfac2778df88177) (w 0x2142064c0e1126a 0x1ed444288390506 0x18c04480bb0192 0x6bc224866b017a)) (q (w 0x4c0af85bf0b7a 0x13ac0298dc509ce 0xc2c00c81df007e 0x16e46eb848a80c7) (w 0x179418384a712ca 0xc7c00c81df00c6 0x8640ae40638616 0x2ee515827902ea))) (q (q (w 0x1ac43e582830f8d 0x22404d887b0fa6 0x2bc14c80ba8137 0x39a423f89da817b) (w 0x69404d80bc8193 0x270a05ec05303be 0x60404b85810516 0x28b40ba834301d3)) (q (w 0x9400684cb0096 0x2bc05e853f03c6 0x139c31480c9097e 0x13ac0298013033e) (w 0x10c18581cf007e 0x371418f806301d6 0x95449780e88097 0x132c0ba8343049a))))) (q (q (q (q (w 0x2f429f81e3004a 0x73c0298629015e 0x336c7148dac815f 0x2bc3f78e091992) (w 0x18c075804b11ea 0x4c18f819f0086 0x13ac0298dc509ce 0xfe56e830b007e)) (q (w 0x10e5dc83cb0915 0x2b9c296847f07c5 0x111420f83bd0086 0x165412782510676) (w 0x67c66982171dee 0x12e3148a2b0392 0x388c6bc89cf1c05 0x38c27984fd0dd2))) (q (q (w 0x3ac65c80bb1dd2 0x28ac49c84eb033e 0x18a41d28249017e 0x11fc30486dd07b6) (w 0x17940048c6d0892 0x10040258a090b8e 0x3401884e7000e 0xb418f801303c2)) (q (w 0x70401f81e50052 0x27ac38783ae80c7 0x391437386eb130a 0x3ba4057c4f3197a) (w 0xf428f85230177 0xe9412480bf00c6 0xf6c314851d09d6 0x31b423f86090dba)))) (q (q (q (w 0x12c50485e50012 0xc427380070802 0x7940068029005a 0x4c01f81c103c2) (w 0x2ec65c403d863e 0x1474275803d0532 0x24636847f0c12 0x10040258a090bca)) (q (w 0x340148031000e 0xb418f84e70026 0x70401f81e103ca 0x18e0ad8e2e807b) (w 0x2ee2408e451e7e 0x1eb444a816d1061 0x28b42bb842b0176 0x28242f2803d0536))) (q (q (w 0xb401884010096 0x794003800d0052 0xc7c275862903c2 0x70401f84e70026) (w 0xf631480b68053 0x224500804b8a7e 0x18a451680ba816f 0x139c65c80af1972)) (q (w 0x17946fa84eb0026 0x147418f803f1412 0x2f65b283ae815f 0x28b453f82ab0349) (w 0x26144cb80bd197a 0x13d472286e70dd2 0x18a424884a71972 0x37d427584e70026))))))) (q (q (q (q (q (q (w 0xc7c50485e50b8e 0x37a205ec03f015e 0x38c13380890bba 0x1e632b80788193) (w 0x265c37385df0605 0x36633388e301b2 0x356404480970095 0x13f46bc89cf01b2)) (q (w 0x10ac057404b8bc6 0x347c14d82310b42 0x28b405b82710032 0x4c27386290096) (w 0x171c6fa802909d6 0xc7c01f8a090bca 0x9dc12383968097 0x3663148019052e))) (q (q (w 0x724009804b0192 0x2ea41ca404b8052 0x32e45e983ad120e 0x1cbc27584e7197a) (w 0x66c00980b706ee 0xa401f80d90096 0x246dd40b789d6 0x9dc1e880790492)) (q (w 0x2dc29f803d052e 0x18a406c819b06ee 0x13ac009819f09ce 0xc7c01f80290382) (w 0x34c2e240b78096 0x26c123845b02ea 0xa6403f809f04ee 0x13ac03c819f0c52)))) (q (q (q (w 0x3ba4057407f89ce 0x179414d852312ca 0x1fc0d2803f1412 0x4c014803d09ce) (w 0x13ac18f804b016e 0x8c477485228193 0x3244b280af0856 0x139c01e807f034a)) (q (w 0x1794014801309d6 0x12c18f803f1412 0x34c6de403d816e 0x2dc03d404b81d6) (w 0x182201ec03d0032 0x32f421980af017a 0x179401e8a2d1972 0xc7c3148df51412))) (q (q (w 0xfc40d0403d807e 0x13ac0cf8a4b034a 0x1fe18f804b007a 0x295472283eb1c5d) (w 0x85c13e40af89ce 0x2de0448a010a7e 0x1eac3da83eb1995 0x2be27384eb015e)) (q (w 0x101a05ecc7f1119 0x2de04480b7012e 0xe9c1d183890b49 0x238479f8a2d055a) (w 0x18a421a8433197a 0x2ba064ccb90856 0x43c24080c9016e 0x4c18f862900fe))))) (q (q (q (q (w 0xf401484eb007e 0x114021852c80ff 0x1114006841f0942 0x29c013802f0676) (w 0x93c12682990536 0x85c20083a504fa 0x1fc00c8d1f002e 0x7040e48029007a)) (q (w 0xc7c0cf84eb0c52 0x5e01f84e70026 0x158a014c03f11c1 0xfc014896503fa) (w 0x59c19e4029802e 0x4342dc851f02de 0xc7c253848b0c0e 0x29c013802f11c2))) (q (q (w 0x18a4014827b1a9a 0x9e00c84eb007e 0x9ec6a6809f1c31 0x643148029853e) (w 0x5c01f80270ac6 0xacc6af402783f6 0x3b541598414807b 0x25c1f583ad197a)) (q (w 0x139c31487a1102a 0x10e72288e109d6 0xfac2a3803d1979 0x1ecc441809701ea) (w 0x26e472280430be2 0x7ec014853f11c2 0xfc00b80270ac6 0x18a427384eb0026)))) (q (q (q (w 0x3cfc0318480804f 0x4c01380ba8053 0x32e4275803f09ce 0x2d946434027807e) (w 0x124427a86e9132e 0x34644cc84330b8e 0x10544708e45197a 0x158c31481f903ea)) (q (w 0xfc00980271972 0x10145624027802e 0x32e465e8c871c8a 0x357c1598028807b) (w 0x32e43148e450ac6 0x179401e84e709d6 0x5c0138a090b8e 0x4e18f8013007e))) (q (q (w 0x5e50485cf11c1 0x2b5c49740278026 0x18a40e0857500c2 0x382014c013033e) (w 0x18a474d403d8252 0xef45db8f2a807f 0x17a443b40438c52 0x17fc06f804310ce)) (q (w 0x18a41fd803f0ae6 0x16a40098373063e 0xfe013802909ce 0xdcc01f84c30bfd) (w 0xa427385a90026 0x295c3c3403f804e 0xfc4e085cf02d6 0xc7c0cf80270052)))))) (q (q (q (q (q (w 0x139c2d4801306e6 0x37e414586d2804f 0x9446e89351236 0x3af4070402980a6) (w 0x9fc49e89351bf2 0x18a4014853f07f6 0x6201fc1c100a6 0xf540ba40459c1a)) (q (w 0xa2c16f820b012e 0x237449a891b1bf2 0x18602980250686 0x14fc1fd829f0349) (w 0x18942be841d00c2 0x67c314803f0686 0x139c2d4801306e6 0x7042758053004e))) (q (q (w 0xfe18f80450096 0x1934030c47f0b91 0x1e1a01fc013007e 0x27047498ad704aa) (w 0x356471184ac80c7 0x178c13c808906be 0xdfc12682470766 0x13ac27386290686)) (q (w 0x27e01e8d4280ff 0x21f4053cac5110d 0x27c3208973127e 0x2be0448df9126a) (w 0x2bc13c80290a7d 0x132c25d40298c52 0x9e400c81e30096 0x13ac029831f0c52)))) (q (q (q (w 0x189412882570bb2 0x67c2ff802700fe 0x16a40098373007e 0x5d413640af89ce) (w 0x189412b831f0096 0x67c2ff802700fe 0x16a40098373007e 0x139c27580790112)) (q (w 0x4a46a4891a8097 0x16e424583bf0d36 0x37e40ba810b060e 0x2de275819f09ce) (w 0x12c05b82df0071 0x22403c8df9126a 0x944014862300a6 0x1fc31285d904ae))) (q (q (w 0xdcc01f80630bfe 0x67c00980270b52 0xc2a013c4e709d6 0x4c00b8027015e) (w 0x9e17886d8802f 0x105c014ce0d0a7d 0x23d446e893d0866 0x1994564403980a6)) (q (w 0x2324014803f9d8e 0x1eec41f888b10ae 0x15bc25c88f50072 0x139c01380ad0aa6) (w 0xe627580530c52 0x18944fb82470239 0x238401c88010ada 0x16a41b98017033e))))) (q (q (q (q (w 0xe631484e70026 0x193425e806100c5 0xdcc0cf80170072 0x5e27385a90026) (w 0x4c2e784310c99 0x5c37688e08027 0x4c47040398026 0xe42dc83070027)) (q (w 0x12e3148e768073 0xe400b8a650025 0x17ec14c80b88027 0x37041d4862919a6) (w 0x92c00985b709d6 0x14bc3bd81a4802f 0x2ee42518edd0816 0x13ac31486070c0a))) (q (q (w 0x13424180328073 0xec40cd86070156 0x1b41fe8dcd036a 0x6419f84eb09ce) (w 0xcc77380b48067 0xea431481e10072 0xb341688dc10a12 0x16dc00b80190496)) (q (w 0x5e00987070026 0x370400b821f0e0d 0x1c1c00940178026 0x1bc447b82088067) (w 0x24bc12089e9127a 0x128c48f8f328073 0xe43038605093e 0x6429f80e30a9e)))) (q (q (q (w 0x95401989ef07ee 0xd0c1b1836d18d2 0x16dc166836b002e 0x14240cf84e70c52) (w 0x122a00bc0131b82 0x17041e485e5195e 0xff422d83b1076e 0x27bc088806d036a)) (q (w 0x87c19d836306da 0x10e427584e70c52 0x370400b8ce5033e 0x5e00987070026) (w 0xa5c01cc3f70e0d 0x139c02980131b82 0x199c37c8db0809b 0x1b61e6846280c3))) (q (q (w 0x3cfc1a8819b08d5 0x4a402984931632 0x380449f8667190e 0x25c71780531972) (w 0x14c275848100a6 0x5c026853f09ce 0x15ac5628cbc80f3 0x1b9c19882030a9a)) (q (w 0x199c47183e51316 0x13ac3148d59086e 0x380404b84e71c46 0x13429f87071972) (w 0x1e415d80131b82 0xb6a026c053002e 0xa5c1fb869f0dc2 0x1de471e80190e46)))))))) (q (q (q (q (q (q (q (w 0x1eac3de87a301c6 0x370427584e7009a 0xaec02980170026 0x1534383404d80f2) (w 0x92412b808307fa 0x34c026837702ea 0x1e4169800f01aa 0x37040cf84e70c52)) (q (w 0x13602980170026 0xde4312856f0e0d 0x4c6e0819f009a 0x3a4c12a8ad6809b) (w 0x1fe2c087b680f3 0x38bc7008b251e7d 0x11ba041c07f0902 0x1202055c7431dd2))) (q (q (w 0xf9404180ab011e 0x9441268bab0c4a 0xfdc095827f0532 0x139c31480190066) (w 0x4c6e0819f09d6 0x3cfa041c04d002e 0x120471781290926 0x1ea056ccb90306)) (q (w 0x1d9a03dc083009a 0x3d406040838ce2 0x370414c8038815f 0xe600984e700f6) (w 0x38bc70082831965 0x14fc2408c87012e 0x13400b84e70072 0x1e4470403989d6)))) (q (q (q (w 0xe40098dc1033e 0x1ee03c88f48073 0x2a1c3908653134d 0x15bc1f28625049a) (w 0x1e431487071782 0x1e449a819f00f6 0x1e427380e1033e 0x67c03c8df9033e)) (q (w 0x9fc171407b89d6 0x1d743bb8283041e 0x1d4205ac75f0eca 0x25c047853f0532) (w 0x35d42198c1a816f 0x83c05b8a550856 0x1d0a05bc27f0252 0x141c582853f0532))) (q (q (w 0x22745e386a711c6 0x2de13f8129016e 0x4ac14c8af50155 0x2dc01288490a7e) (w 0x18a413f8bab07ca 0x2b142c040b78a66 0x94424853f0256 0x30dc13140b98c52)) (q (w 0x126424a851b0d02 0x14fc21584f5084e 0x1604095856b1d4a 0x1fb445888bd1d0a) (w 0x4a4382855d0506 0x1b9c33486cb094a 0x24fc47186a7186a 0xd2c6a140bb85c6))))) (q (q (q (q (w 0x1b9c05c80bb113a 0xb8c49f88e30c82 0x1ec38380b5016e 0x4a431484e709d6) (w 0x20ec3bd87388173 0x13cc562842b086a 0x5f478a81ec8177 0x19b44b1809701e6)) (q (w 0x144c14985928193 0x5e461984270372 0xa6439c40d381e6 0x5fc20c80d585c6) (w 0x3540be40d98c52 0x10cc06c80d30926 0x32429f812b1076 0x1b1c4f58997185e))) (q (q (w 0x1bac37488f70cda 0x20dc05d86f10dce 0x20ac41988411052 0x8cc05c88310f8a) (w 0x139c03d8707016a 0xae43a040b98c52 0x2c1404b80bb85c6 0x1c1c31484ad02fa)) (q (w 0x399a064c34b09ce 0x3cc0bf40d38696 0x9fc0dc82e30c6e 0x18a45e28bc703e2) (w 0xafc10940d58466 0x18dc61886850d26 0xb8c0bf80f30c5a 0x14cc119862904fe)))) (q (q (q (w 0x84c0e889c281b3 0x18dc3428693057e 0x2ea06fc17f01e6 0x37a05dc097011e) (w 0x354353869901b2 0x3561a585330466 0x146c1d581551cb5 0x9fc55840d99386)) (q (w 0x4ac2b5853f01b2 0x1ab43638973014e 0x1b1406a8c350d4e 0x2ec0bf80f3185a) (w 0x324090812501a6 0x2514441834b1116 0x21fc446882f108e 0x2e443e87d110b6))) (q (q (w 0x2d429982f50b52 0x18a4273807b0e0e 0xf942328ad2814f 0x80c38b854d0b9a) (w 0x11ea05ac6f70c76 0x181c24880b503e2 0x184430985c70aa6 0x190c4cb8bc5185e)) (q (w 0x13cc37886e911ee 0xd2c3d587af0f36 0x1eec3d187a50f7a 0x10d43bd8730816b) (w 0x30a405a842b09ee 0x1e8c3d287550696 0x1c1c05387ad0f7a 0x13ac11986290b52)))))) (q (q (q (q (q (w 0xe203dc4e700f6 0x3ba421340a795c6 0x27c47a83bf0d9a 0x16dc2dd866b0916) (w 0x253c2b884a1060e 0x22405381b50136 0xea413b827903be 0x18a409584eb0a12)) (q (w 0x1ec00c87070436 0x4c6e0804d0072 0x221a04dc01709ce 0x1a9c047887d162a) (w 0xe4405583e5016e 0x26c13f8bab0532 0x64383812b09d6 0x5c026803900f6))) (q (q (w 0x18a427380131b82 0xc1c2db8d8e8137 0x26e1a5809a813f 0x1eec468883f10ae) (w 0x1c1c095809f09d6 0x1ec31484e70032 0xe46e08017009a 0x26c49a40b58026)) (q (w 0x1c1c095809f127a 0x1ec31484e70032 0xe46e08017009a 0xa642fc409b8026) (w 0x1edc14a8730816f 0x1d5a05cc47b0f4a 0x13ac77480b90136 0x1ec00c87070256)))) (q (q (q (w 0x370400b804d0072 0x2d431484e70026 0x2dc6cc8276816b 0xb3c47a80b50532) (w 0x4ac04f821b0752 0x1ec31480190e0e 0x4c01c8dc1009a 0x227205cc01709ce)) (q (w 0x2dc05a87ad0136 0x2e466e80a7036a 0x1ec383801909d6 0x370400b804d0072) (w 0x16dc18340178026 0x370401c801714e2 0x9da00bc013033e 0x76477e830d05ca))) (q (q (w 0xa7c00983a90c52 0x18a46224039802e 0x2b5c470404d853e 0x67c31482770a82) (w 0xa7c2fc80130072 0x2a4470407b802e 0x17e401c807b03f2 0xee203dc017053e)) (q (w 0x32546ac88e30dce 0x22c5ff409b870e 0x3d440740a7844a 0x26e414180c10153) (w 0x16647008c871c5e 0x29c65c819709ce 0xe40e084e70136 0x4c1d4804d0376))))) (q (q (q (q (w 0x1ec00b829f0bf2 0x3041a580a8809b 0x38bc70089b9154a 0x20405f842b190e) (w 0x238468c8bb90b8e 0x26e28483a90922 0x32e404d899911c1 0x139c0e08013032e)) (q (w 0x238204dc01703ee 0x26c0d080a792ca 0x2246ad868304f6 0xe42758629009a) (w 0x1ec00b829f0bf2 0xa7c2fc8039197a 0x1504207404d802e 0x1ee3148ea50b4a))) (q (q (w 0x200c0218a9111c1 0xea401c8509009a 0x5c14f85f90026 0xa7c2fc80390902) (w 0x2f0a01cc4eb002e 0x173c56b8a9114ae 0x4c28483a9033e 0x1364708043802e)) (q (w 0x43c47b8c39188d 0xa0c24986f11c02 0x32e414a808f1aa6 0x321c7178cbd1e7e) (w 0x1fac273804d1966 0xe600b8e0d0072 0x26e00b8e0d11c1 0x18a4293804313a9)))) (q (q (q (w 0xa840e080130752 0xe601c809b002e 0xc141c185b7144d 0x26e0e081f913fe) (w 0x292404581dd13fd 0x16841c383830a82 0x67c314809b19e2 0x26e00b81c10026)) (q (w 0x2a65d182830e89 0x25c054803d1219 0x378c47a83dd126a 0x33c42d085530a82) (w 0x26c6b480250c52 0x4c00b84e711c2 0x13ac01c80190a7e 0xf426188e0807b))) (q (q (w 0x80c255403d802e 0x328448f810f0a9a 0x2ee42b480ad0b3e 0x18143048a010b6e) (w 0x139c314827f0566 0x4c28483a909d6 0x26e00b8a910a4e 0x181c1e985b50915)) (q (w 0x16842b48bb9077a 0x1204659809b0b4a 0x4c28483a90c52 0x13ac01c80190a7e) (w 0xf400b8a910a4e 0x26c26181c48137 0x4c1d48629007a 0x130c586403d802e))))))) (q (q (q (q (q (q (w 0x5c01e842b0c52 0x168c0fe859e8137 0x149c47040a98c52 0x2382056c0170136) (w 0x15a404d80ad04c2 0xea401e842b0152 0xf600980170a12 0x26e659828b1979)) (q (w 0x205a054c4e31979 0x1bc406640838106 0x11cc40887c103da 0x26c04180a90a0a) (w 0x26e27584811966 0x1202054c0970f59 0x14fc275809b012e 0x26e01e80390032))) (q (q (w 0x194420b85151175 0x10cc14580970d5e 0xc842a9803e815b 0xc1c2db82cd0c3e) (w 0x139c46e869b015a 0x4c47a8025033e 0x14fc04d803d0032 0x10c6fc80430072)) (q (w 0x2b7423d403f89d6 0x1eb427b87b70516 0x4a021c02509d6 0xc1c04d409f813e) (w 0xa2c21984b2815b 0xb3447a809700fe 0xfc021809f015a 0x14fc01e809b004a)))) (q (q (q (w 0x1c1c27584e70072 0x1a7447040258026 0x5c00983a90c52 0x29a01cc02500a6) (w 0x18a4112827703f2 0x6640e0838500a6 0x5c00c829d072e 0xf60098707004a)) (q (w 0x4c01e804d0e0d 0x13201ec02500a6 0x4c383802500a6 0x940298480807f) (w 0x361c2a6404389d6 0x170402583330a7e 0x181c68c849108fe 0x184430985c70aa6))) (q (q (w 0x66c1cb8343070a 0x10c0e08629055e 0x32f456286e9132e 0xe401f83a911c2) (w 0xcc0128053002e 0xd429f40138026 0x1dfc40684950212 0xf0c1e08a6d0a26)) (q (w 0x2074615893f0246 0xd9457a87c11032 0x3cfc73e808f160a 0x1b9c33686c70026) (w 0x26e42198ac50de2 0x14c01e8039197a 0x10c019803f004a 0x5e0298e2e8027))))) (q (q (q (q (w 0x139c00b8013190d 0x32e401f802500a6 0x3032009c02500a6 0x4c0cf8c4d025a) (w 0x170423f8be0802f 0x23d4012c0130ba6 0xcc1628cb88067 0x174c47040338026)) (q (w 0x3804729853e806b 0x14bc15a82a51e7e 0x70c27886f10cda 0x1ffc57b84a30922) (w 0x2f8423f82e9072e 0x1fac009803311c2 0x238201cc4e71c5e 0xf600980350cd6))) (q (q (w 0xfe009845b0591 0x3802012c02511c1 0x1ba46438e2f0aae 0xb1c303849109e2) (w 0xf40718033004a 0x238400b80130ba6 0xd6c420402589ce 0x21a021c9cf0f02)) (q (w 0x941a18043058e 0xfc00b84eb09ce 0x5e00988e10ba6 0x1e0c07a8bb314c1) (w 0x174c40788470ebe 0xf407188e1002e 0xe4019801309ce 0x962eb8d3e802f)))) (q (q (q (w 0x1ba201ec4e71c5d 0x32cc2788e010812 0x23843038491190e 0x9401c8033007a) (w 0xb1c176819f002e 0xe627584810026 0x81c04b8c1d0a7d 0x1ffc2248c591c5e)) (q (w 0x22c19e810f0676 0xda419e88e118b2 0x4c00b80390902 0x1ea00bc4e709d6) (w 0x384c700403d854e 0x3cfc01e8cbc807f 0x3804763853f0e0e 0x13cc562842b086a))) (q (q (w 0x1b8c4c2866d0dce 0x16fc2e08449007e 0x13ac01980390902 0x38bc0098035002e) (w 0x2dd4009401789ce 0xd2c5564013802e 0xce2198852802f 0x20ea01ac3f9170d)) (q (w 0xa842cd40398866 0xcb40878e58807b 0x18442e385c10576 0x265c4c588a108ae) (w 0x16c11a8460807f 0x1182025c32d0656 0x412001c6910006 0x17b4433404d879a)))))) (q (q (q (q (q (w 0x22404b805880b7 0x16c440a40598c52 0x1fe24884f080f7 0xe3c279804d09e1) (w 0x197c35386e70722 0x1361a4866711c6 0x33da043ca390009 0x2a32045c0090026)) (q (w 0x4c315409b8866 0x29e581832e813f 0x6c2056c5ef101d 0x2f74422806713ce) (w 0x62425785a9015a 0x7040f140ad89d6 0x33540728cdf005a 0x295c1948848816b))) (q (q (w 0x25e46338dc3099e 0xc8c32e834102e6 0x13ac56e8845109a 0x2de66a8069005a) (w 0x3943e580b508da 0x33542758add005a 0xb2c23640b58616 0x13ac42380ad0682)) (q (w 0xc2c0168add10aa 0x9546ef40b999aa 0x19c03480b70cf6 0x2e41858add19aa) (w 0x2dc4f387ca816f 0xb666a830b005a 0x1f3c1658c9d0f95 0x19c056884719fe)))) (q (q (q (w 0x2b7442a802d016a 0x115c5a7402d99aa 0x2d4436c406789ce 0x23e2056c5830ace) (w 0x113474040b586c2 0x34dc258802100aa 0x1b1c4c28cf50846 0x104c262402187d6)) (q (w 0xf6422b844318ca 0x22f41ad878e80ab 0x2f1447288f0816f 0x2ee4f78acc8173) (w 0x3063118a710701 0x1e3a064c94b0d11 0xbd447040cd8bda 0x3564ba8bc481a7))) (q (q (w 0x134206cc34b0d45 0x219c4508013090e 0xfc37440df88ae 0x22f4278803f856e) (w 0x2e0424887351126 0x219c450832501be 0x7417a88e10be2 0x17bc00e80050bde)) (q (w 0x4c229848881bf 0x2f3c5f08e4881c3 0xbd447085ef003a 0xf5c71740e38be2) (w 0x1244224845701cb 0x160c72285ef003a 0x22c63640e985ea 0x7468580e9020b))))) (q (q (q (q (w 0x3a617a83250bde 0x17bc084c09f0039 0x4462f8889301d2 0x66405840e381c6) (w 0x2c62f8819d0326 0x14406c82ff1509 0x2194192878f13c2 0x17c43d987d9113e)) (q (w 0x3645828da280a3 0x2c442780510f66 0x38c03c88bd064a 0x37c44985ef003a) (w 0x1462f882f511c2 0x43c0948a231c5d 0x4c2f887b300a2 0x37c2f7801d05ea))) (q (q (w 0x3660c58c3e80a3 0x23dc3218e951789 0x38bc06c84b50dc6 0x1445ad8a510892) (w 0x129c058884f0696 0x22f444983250026 0x238406f80e300f2 0x17c42f7801d05ea)) (q (w 0x171c4b98e8c80a3 0xc4c1c786db0d5a 0x1e445e88930696 0x7447080df01c6) (w 0x1444dc85f10bde 0xadc03b40b185ea 0x126421a82430f1e 0x1b9c27884f30aba)))) (q (q (q (w 0x1b8c4c286630c86 0x213c5768e451a6e 0x219419280130162 0x1e445e8893113e) (w 0x7447080df01c6 0x1444dc85f10bde 0x4445c0407785ea 0x30fa03cc5ef003a)) (q (w 0x2c44278077031e 0x17c417a80791c5e 0x39141f2822680ef 0x1ecc07a81e714f6) (w 0x26e403c8e2f00ee 0x17c417a80e300a2 0xfac5768e4480a3 0x13cc37389850962))) (q (q (w 0x10ac00984890892 0x1442f7801d1126 0x398203bc5f105ea 0x3a431540798696) (w 0x17c4449801300ee 0x38ba03bc5ef003a 0x2a445db807700aa 0x2384450886700a2)) (q (w 0x7417a80130be2 0xfc27640518bde 0xfcc45e863d09aa 0x22842488bb90e6a) (w 0x32f42f8843310ce 0x115c082870700a2 0x17bc00e832511c2 0x17bc00e8b8105ea))))))))) (q (q (q (q (q (q (q (q (w 0x1eca01fc5f11126 0x1c9202ac8930daa 0x32f42f8884f0696 0x63c2e382f500a2) (w 0x38bc0288cbd00aa 0x224c01f89a5117a 0x23842f7801d0be2 0x740098b4505ea)) (q (w 0xadc39240558bde 0x32f419285c700aa 0x269445e889300a2 0xbd447085ef003a) (w 0xb7474140558be2 0x742f8878f056e 0x14465e83250bde 0x1de17a803f1c5e))) (q (q (w 0x28dc14982f70095 0x30941c78c2f1cbe 0x227c0288cbd0696 0x1eca025c2f50be2) (w 0x12242248e13031e 0x26144cb804b109e 0x1b9c37488f70c86 0x15403b8ac50de2)) (q (w 0x269445e88930866 0x38bc0288cbd0026 0x74470803f0be2 0x1da025c2f50bde) (w 0x213c05787b3031e 0x13b437888f700f2 0x10cc248803f1c5e 0x26e44498051197a)))) (q (q (q (w 0xbd4470804b094e 0x63c15b40558be2 0x1ecc02a85c70c22 0xc9403c884f015e) (w 0x1bc447b84a71372 0x38bc27686e9132e 0x32f42198491007e 0x2384025889300a2)) (q (w 0x3a7a02ac5f105ea 0x147432685bf1b3a 0x154c2b68aab0e0e 0x321c56b8e930b9e) (w 0x12445dc889300aa 0x17bc00e80050096 0x23840288cbd064a 0x17c443388a105ea))) (q (q (w 0x116c5cd403f807e 0x12e2e7864d0b7e 0x3a4a028cb451c25 0x18fc3a1404b8096) (w 0x226a02ac18d0da2 0x1de496809f0a42 0x1e614689ab1aa5 0x8f204fc4d71ba1)) (q (w 0xf9457940af91ee 0x25fc0be40b1899a 0x1892058c0b1021e 0x1f8c2bc40d98a86) (w 0x38e09f847481bf 0xb206fc0df1d4d 0x1e0a016c05319c6 0x3841de40e9823e))))) (q (q (q (q (w 0x31dc00e40e19772 0x4462ab801c820b 0x1d3a089c08f0e6d 0x31c40c4408f811e) (w 0x143c220411d89d6 0x4ae2e2801c8243 0x2baa096c5d718b5 0x303209fc9e51772)) (q (w 0x22c00e41559772 0xa7c14c81cc8117 0xd2c196415d8c52 0x15b40aa41678252) (w 0x5560e5840d1a62 0xb5a0b5c4570039 0xb1400e416d8b52 0x6062de801c82f3))) (q (q (w 0x720c1c5c10039 0x173c00e41858b6a 0x6762ea801c8317 0x720cfc4550039) (w 0x16e400e41a388b6 0x6e6166801c834b 0x720ddc5d10039 0xb3c00e41bf85a2)) (q (w 0x71651c801c8383 0x720e6c5a909fd 0x2b9c00e41d394ca 0x78e56b801c83c3) (w 0x720f2c9ff0039 0x218c00e41e795c6 0x7de4aa801c83eb 0x720fecbfb0039)))) (q (q (q (w 0x2f8400e42098e6a 0x84e56e801c841f 0x7210cc45d0039 0x31f400e421b9882) (w 0x8962d48c888443 0x72113cc790039 0x316400e411b8236 0x8c62d48c9e8457)) (q (w 0x72119cc570039 0x270400e423d98a6 0x90e567801c8483 0x72123cb810039) (w 0x1bb400e42499616 0x93e6f1801c8497 0x72128cd0d0039 0x16a460942579cda))) (q (q (w 0x986702801c84bb 0x377a133ce590039 0x1c2c00e426d8b52 0x9de5bc801c84e3) (w 0x29da13ccb190039 0x16a4098427b8b52 0x9f63b1801c8263 0x11b214ac9f90039)) (q (w 0x360400e42978b52 0xa7e2d48d8a853b 0x38da150c6570039 0x1400e42a38b52) (w 0xaa631e801c800b 0x72097c12f0039 0x3b9400e42ab9bea 0xabe524801c855b)))))) (q (q (q (q (q (w 0x72159c64d0039 0x13a400e415f82be 0xade2d48c14856b 0x7215cc5a90d79) (w 0x16a460142bd8a8a 0xb0e379801c857f 0x117a162c5390039 0x2fe400e42c78b52)) (q (w 0xb364d2801c8593 0x72043c0870039 0x18c00e4025804a 0x4e009801c80c7) (w 0x7201ac0350039 0x7ec00e413b8276 0xa0e141801c83f7 0x72025c04b0039))) (q (q (w 0x1dc00e40b5816a 0xb3e528801c80ef 0x72168c9010039 0x19c00e42d59522) (w 0x386070801c80cf 0x37a00ec12d0039 0x4c400940df8b06 0x224c2f6808a825b)) (q (w 0x32e45448e2e85af 0x112424881df021e 0x123467d814d147e 0x24ea16dc4eb0062) (w 0xefc7178e4507d6 0x43c0d384a7091a 0x2ee429542dd8da2 0x7f4115841f0016)))) (q (q (q (w 0xae44f280850af6 0x41c00680091b8e 0x161c00384010b0a 0x161c02784e105ba) (w 0x11142758cfb029a 0x9d2042c4490b0a 0x372c6618375042e 0x341b381551342)) (q (w 0x2a9c223860682ab 0x240aa81a7094e 0x29467d814d009e 0x21416d858509d6) (w 0x35ba042c2db0616 0x8ac78c812b1986 0x122425381a71c62 0x13c67d830b010a))) (q (q (w 0x13e16d810709d6 0x13c470813103c9 0xc2c470404f85b6 0xc5c244408585b6) (w 0x4ae68782010c02 0x321c12185c71541 0x38c47178cbd1c8a 0x4aa0aac5870b0a)) (q (w 0x2c247803b078e 0x343c1208617058e 0x9a410b833702aa 0x41c087800d0012) (w 0x2a006c5870b0a 0x76c14c801f1b3a 0x53400682750676 0x279416d858519f6))))) (q (q (q (q (w 0x13ac0278085014a 0x7c0908604801b 0xce413a81db0532 0xb6c2c28cfb001a) (w 0x21427580a5009e 0x3674e82db0616 0x26b201dc3eb0459 0x1b24627404f89d6)) (q (w 0x5240068145009e 0x4860b58ce6810b 0x11dc0b782ef01dd 0x68c24480db0216) (w 0x36e27581bf047a 0x342f885ef0d6a 0x13c3e140ef810a 0x21471880da8217))) (q (q (w 0x2db4137834081b7 0x42c0c480db0596 0x21400684eb01de 0x3427589b0801b) (w 0x21609a89ae801b 0x33ec4d989af035d 0x15cc17940db89d6 0x3be0e586250c46)) (q (w 0x4ae4288e570f05 0x2f220a2c70704e1 0x14c71841558386 0x6be0cd877e82df) (w 0x6020dfc2bb0305 0xa9c26e41c38892 0x20942f4881c8397 0x80621f8bd883b7)))) (q (q (q (w 0x2d7407c422d8a4a 0x7262ba81c9045a 0x222a074c0e9108d 0x99a116c797023e) (w 0x2382110c2210542 0x206c409823d9772 0x90e009816b14c6 0x208439b8f0f017d)) (q (w 0x9a640d8433086a 0x123a121c243048d 0x682137c16b0026 0xac08980bf1aca) (w 0x1e840be8089091e 0x13c4373814d11c6 0x106c12382c30922 0x54427282330826))) (q (q (w 0x784121810f0286 0x884113816b0026 0x205c4be81f51036 0x78640d816b0026) (w 0x205c20882691519 0x124410d891f077a 0x19c12383c70056 0xf940a883bf0466)) (q (w 0x78415484c704de 0x204c08282270442 0x7860b580131036 0x204c38383f30479) (w 0x91c15481e11036 0xcb42e381be83eb 0x209c4068351154a 0x1fc459f8706837f))))))) (q (q (q (q (q (q (w 0xefc07d8ef90226 0x6d451f848f0f42 0x6fc10c8151029a 0x2fd43bf8087021e) (w 0x5ac00984d1099e 0x2dfc378864303c2 0x204c40d81f5102e 0x128c0ed40fb8922)) (q (w 0x1dfa07dc82101f6 0x290426a84d3037e 0x190c0b58013021e 0x206c40b84f10de2) (w 0x206c13381f50922 0x206c2608266837f 0x1cb43f841db83ea 0x19c51f87371df2))) (q (q (w 0x43c0da849302fa 0x76c043821915f2 0x342c0df8d950f42 0x7840b5801301f6) (w 0x205c27886f10cda 0x4c16781f50922 0x1c3c2aa860e810f 0x1ba44cb86eb13d6)) (q (w 0x10c51e885881f7 0x6fe38f8bbc836b 0x182c1a58d910369 0x7864f288ae83b7) (w 0x20a20fac92d0841 0x3802021c1b50086 0x1c6c42c41b5807e 0x212442888531052)))) (q (q (q (w 0x7841de42198f06 0x8ce0f084ce8437 0x4200ac1e10029 0x784005401183c2) (w 0x8f60f08bb88017 0x1342104c1e10411 0x7845ae424383c2 0x9be0f0878684d3)) (q (w 0x331a150c1e118c1 0x78466642c783c2 0xb3e0f08dc28597 0x379a16dc1e11bb5) (w 0x78452042dd83c2 0x99e0f0826685c7 0x283a172c1e11c21 0x78410e42e983c2))) (q (q (w 0x39e0f080e6843b 0x2bea176c1e11e1d 0x78423e42ef83c2 0xbce0f08bb685e3) (w 0x132217bc1e10715 0x78417542ff83c2 0x7be0f081ee85d7 0x16b2182c1e11639)) (q (w 0x784031431783c2 0xc7e0f08f0680c7 0x382013c1e1004d 0x7840ae40e183c2) (w 0xa760f0829c82bb 0x88206fc1e101bd 0x14c65c41e183c2 0xc861aa838e8443))))) (q (q (q (q (w 0x71c16ec2dd0615 0xca62f88864838f 0x21d20dac2f50369 0x67c164432d8bd2) (w 0x91c248809a833f 0x21b442f839d0736 0x25c6ec87f68137 0x194249873d1576)) (q (w 0x26c1ce839b021e 0x984133885f0f4e 0x8f4196406584fa 0xe6412383f310ca) (w 0xbb405f427d8552 0xac20584110e7a 0xffc08282271506 0x91c3838491091e))) (q (q (w 0x1e9c032885f00ce 0x131c08782a90136 0x19e13e801302d6 0x9f4033813b0d49) (w 0x19e03283291022 0x4ee194813b1021 0x79417184d502a5 0x20443528a3f04ce)) (q (w 0x1940b580130652 0x29c43c406580ce 0x189c26983490406 0x43c41587850b8e) (w 0x4f409d818305c6 0x1940e08267029e 0x2044029884300ce 0x5ac009809b0652)))) (q (q (q (w 0x123c563814680cb 0x4c0b5806504ce 0x2f92032c3291022 0x8f2033c39f073a) (w 0x140c582cd1762 0x1364109882a8137 0x6b43fb8aed10d2 0xca4408839f0742)) (q (w 0x29e032885b0026 0x19a03fc07f1779 0x21b442d885f0866 0x2192032c065014e) (w 0xb92032c0650bda 0x29ca033c1c71552 0x49c0be40a789ca 0x3c46e740938126))) (q (q (w 0x145c6d840f180ca 0x1b7c36589951cb6 0x1e9409484b707d6 0x4ee1f5820b109e) (w 0x9642c48a810211 0x26c49e413d8a66 0x4f454084af108a 0x2124038873a827b)) (q (w 0x4f442c812b031a 0x4ec1f5820b0a66 0x4ee17985a28257 0x93a005caa90015) (w 0xa6468a413d82d2 0x60e228821a82d3 0x5ea04ec09d0311 0x706094818994de)))))) (q (q (q (q (q (w 0x3c004818d1a11 0x2b45a641338266 0x7961b7833e815b 0x1b9a13ec29b0aed) (w 0x1264216855d0042 0x220c44f87d908ea 0x168c45b402180ca 0x8453c8cb10856)) (q (w 0x6c1f5876d0c72 0x85c64588b50032 0xc147688ce5061e 0x18a472482db01ce) (w 0x220c0e687d910ce 0x6e0328a451126 0x136c1b8807d1b75 0x182415b823d093e))) (q (q (w 0xc2c4f386b503f2 0x291443380451552 0x6c10b8de88043 0x29140108e4905b6) (w 0x49c09188370f1e 0x1ecc4418129022e 0x4c471884eb09ce 0x2b4013401b821e)) (q (w 0x9e60f80128043 0x3ad2022c2131979 0x190c1c8838f03e2 0x25dc5e2407d91ee) (w 0x39e60f808a815b 0x45e0bd809301e1 0xda093c0650409 0x194340403780ca)))) (q (q (q (w 0x7e6032899e82f7 0xb9a102c0650c61 0x19438a429980ca 0xade032855a8537) (w 0x842164c0651865 0x1940e8421180ca 0xb6e032870283a3 0x7b2024c0650091)) (q (w 0x19423a41ed80ca 0x8e032802285c7 0x38a026c0650099 0x4f4157406580ca) (w 0x4f60298d7281c7 0x76a157c5870b85 0x139c09041db864a 0x1d0c04687ac8243))) (q (q (w 0x18fc39b42e79092 0x207c407880d104e 0x38c40f043059042 0x131a194c707061f) (w 0x7ec0f0432d82d6 0x2f406e8aba83c3 0x7ee00981ac81bb 0xcce38985fd0b25)) (q (w 0x4d60a481350085 0x5260f8823517e5 0x184a0e1c5c70385 0x9e20f8c34f0472) (w 0x10cc05842358576 0x1ad415e8e168163 0xaaa11cc6b50bda 0x18a40d88e1f135a))))) (q (q (q (q (w 0x24fa084c1090472 0x17b408441b192fe 0x135c0ac41098d6a 0x34b4009415992c2) (w 0xf3c0f9423989d6 0xe441c98b7f05c2 0x3ba0f9c6a70dce 0x112a077c37d04d2)) (q (w 0x1f6400d817d012a 0x261421785ed04d3 0x13c437886e70cda 0x6a15ec2390026) (w 0x22d2170c0130bda 0xbc643382f11a6e 0xaec1608331106d 0x376410182f1060e))) (q (q (w 0x25c29f8e0d045e 0x8e4170890d0112 0x1bc432180130bda 0x9c27a86e7130a) (w 0xec1984027857a 0x16441b88b50406 0x5745158cd3055e 0x22443386291c92)) (q (w 0xc1a01dc0970a7e 0xec0aa830b04f6 0x243404b853f1c1a 0x27cc09687470036) (w 0x1bc43738643130a 0x9c2c58b7f0866 0x9e00985ed0472 0x8e4013801b1505)))) (q (q (q (w 0x7e2013c0130bda 0x10941e283e70cea 0x13cc37386c7084e 0x1254336817f01e6) (w 0x10cc61084330932 0x13cc4c3844a8077 0xec04a87d90036 0xee24c85ed0866)) (q (w 0x22dc45e89691169 0x26141344059839a 0x13cc37886e70cda 0x126400985ed0472) (w 0x12402c415d804e 0x34dc25b85ab07ca 0x199c4e38997096a 0x17b4314801b022e))) (q (q (w 0x125400982390076 0x57421682e30932 0x4c2f687d9004e 0x17b444180131c62) (w 0x17b444f84e70026 0x2d2c15c401b8026 0x25942538dd70916 0x4c1298019125a)) (q (w 0x20a200cc01b09ce 0x4b200dc8470252 0x81432a40198032 0x4c00c8e30804f) (w 0xee2b4821a8033 0x4e00c80990025 0x123a00cc3f505d1 0x1260098b0f057e)))))))) (q (q (q (q (q (q (w 0x14fa02cc9150a7d 0x15b40f1411784ea 0x12441df8b0e825b 0x5fe0298e4482bb) (w 0xde03c82fb006d 0x14fa0f1c2c9186d 0x54410e41f9842e 0x85e1a38390840b)) (q (w 0x2dfa06ac0d509e1 0x23fc43e40fb81f6 0x6ac0d48264843b 0x207c07f8820845f) (w 0x211a07fc80d0efe 0x176c13142399d8e 0x4c0d6425384ca 0x215c14188d084d3))) (q (q (w 0x9ee4b9825a84eb 0x7ce21981f30b25 0x18ec15ec2e309e1 0x13c215fc55d0632) (w 0x1c240f9406580ca 0x230a0f9c6a7042e 0x640c14215842a 0x660098141098e)) (q (w 0x1f820c1c2bf1789 0x95a0d4c1a904be 0x20fa0acc01302b2 0x160c0104215842a) (w 0x7d600981f48043 0x24d410bc1290d35 0x1e5c26b832c84af 0x4c08a810f11a2)))) (q (q (q (w 0x22f40ab89e0822b 0x4c08785e902d6 0x5dc12b8935022a 0x61446d41158262) (w 0x55e2b38a270c4a 0xbbc04682f30e9d 0x18945cb819d0686 0x21dc2b38157144e)) (q (w 0x36c2046c0130a7e 0x246c32482150a32 0x19a437c84a5011a 0x22ec0028ec70cce) (w 0x4c0d6853f1116 0xa2c04b8332811b 0x14fa10ac8c9030b 0x22ec219821500ee))) (q (q (w 0x23410ac89b1192 0x45409888d111c2 0x1c4a6408d926a 0x86c205848f0176) (w 0x18945cb819d0a16 0x159c52f8157144e 0x4c00281ad0b06 0x246c00088828177)) (q (w 0x14fc17a80bb0bd2 0x4c44708013035a 0x224c49681b28177 0x10cc44941578026) (w 0x23742f4828b1b6a 0x55e0ab853e833b 0x27ac35385e9033a 0x55a0cec66911c6))))) (q (q (q (q (w 0x6740be85e9012e 0x24d404680bb02af 0x2343ab88e1022a 0x159c5cb82ee811b) (w 0x10ac17f40bb8026 0x2ee0098b970176 0x1c1c48d849d0209 0x5f4333898b0176)) (q (w 0x5dc0ac816b012e 0x2ee00981ad0a7e 0x1d8405d81570429 0x23408a8131126a) (w 0x4c058408d91c2 0x79c2fc81088163 0x14fc153892d1bb2 0x9d40448097011e))) (q (q (w 0xa047c88b0c16 0x397c16c828f0526 0x262c3538167178e 0x23c40c4866711c6) (w 0xe094834b0172 0x20fc046808f0429 0x31c0a4408f8262 0x59c1978bc5178e)) (q (w 0x199c471898b0d4e 0x238205cc1290696 0x17dc48b408f811e 0x23c49a80bb8696) (w 0x2e4763408f811a 0x1dc509853f0312 0xd2c17a88ad1116 0x24d410b80bb1236)))) (q (q (q (w 0x2384098808f011a 0x4c4087826680ef 0xf94051408d80ee 0x90c1df82a9125a) (w 0x31cc52c848f1ada 0x5ac0bb815904ce 0x1dc098808d0026 0x305c278407791c2)) (q (w 0x238c4e386e7096a 0x5f2046c0130cce 0x764137404d809a 0x23e183830b02f2) (w 0x18cc313807309c9 0x5ac0078261006a 0x1dc49e400f8026 0x1ce04b80dc806b))) (q (q (w 0x7b203bc0130c55 0x1a2a051c68f045e 0x1d0c44e88970696 0x1c3205dc831043a) (w 0xf2206ec4f312de 0x12342c281cb125a 0x2a1c04b84910a7e 0x4c1f581290f62)) (q (w 0x10d42f68d070e8e 0x25c74441098856 0x341c1f58a55022b 0x389c08480130252) (w 0x860e680350042 0x2f8c1a58115092d 0x8600980211c4e 0x4260c5815f0135)))))) (q (q (q (w 0x4565e7820f1991 0x1bc4752827f03d9 0x124411e84f10ad2 0x14fc516878d022a) (w 0x20b40bb8d4f0b06 0x1ce421587c51066 0xb2a08ac013086a 0x5262c2803d145a)) (q (w 0x31c4247802b02e1 0x204224817518e6 0x129c11e8ad301d6 0x43c04583150922) (w 0x14fc3c6835f0f62 0x20e411f83eb0292 0x10d439c8115028a 0xb54002882d0856))) (w 0x15c01302ee 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,282282671486287045049480241183),(1,170160127251583925510346532044370612576278),(2,14832844914),(5,100617394946183),(6,12550791327),(7,623994626251419545184003776626),(8,98967590600843),(9,223),(10,98967590600851),(11,563009331411771440),(12,8117553790714780033163),(13,8043645209524696244251),(14,9335133493863415980146),(15,131957033517224),(16,40047415413739383623604012276878155807),(17,15238852603523117629471),(18,1139531664151781490),(19,16321753051493542756696070),(20,12282306606),(21,2776770845644010232245724708780301758314790943),(22,842273746303631424),(25,1080969470195408960),(26,136352328269855),(27,1716479571543991877332878174572623287111002877565463543818),(28,1080966171660525626),(29,8892398125846535667906),(30,1121528812326477993),(31,483383),(32,4612122903329330552849),(33,1135012671697158205),(34,131953945624688),(35,139104932995265),(36,981893581089423475),(37,76473745587108477205397618),(38,2028481140380009843845909081964558),(39,824246152782233734),(40,12766146816877649158175),(41,1581239),(42,4868172017263844267532968933204027),(43,1053962170175938590),(44,1085460979356147758),(45,1597555),(46,1085463729074856075),(48,1292591923504832554),(49,76473745587108476802629746),(50,58488060295680002041264579008350208006),(51,842273747176349831),(53,1080966727188471920),(54,34458075608697675394416658),(56,53331280388113),(57,623992510003897268198353264671),(58,10478160494420411228179),(59,238),(60,4169401035663287132174),(61,8043618185727237677083),(62,8782565638935674197615565276020778),(63,114860940492682696323506235),(65,55011733035045336729772046),(66,999895335215276171),(67,120408737988662),(69,1204338),(70,157786428891162),(71,100617059401842),(73,157236269932555),(76,942176),(77,9335174030110030839922),(78,999886538786611335),(79,9335052420824390131869),(81,130869909614858717284786190),(83,623992510151619887963641053340),(84,86867861430287),(85,76171181937670411291852816),(86,4612122911576070512696),(87,15975443379912662442013),(88,8080619722335448195086),(90,869297544567668850),(91,1134992874849968189),(92,47688589932264868859384327930470719511),(93,623994323392626701138976579615),(94,1135035763588563019),(96,76473561092630749182853276),(100,972873188299301017),(102,10469924892),(104,623976791237723302306901311535),(105,2031671),(106,4612122915974117023800),(108,1139531665628430507),(109,788221754682327186),(110,4868357726708327741440873363800123),(111,1139543212648005808),(112,1121508470824648818),(113,842273747042017394),(114,8043600130099928301650),(115,16107331696),(116,8043645193032022056987),(119,9335137978771412787357),(120,15089589791725851959306),(123,100954161428872561898864654),(124,1139543211641249949),(125,75260244465994681788596284),(126,1012672734756945604285812719641),(127,594281947880438524080730939446),(129,481938492549881873),(130,124259512238194),(131,16040878255),(132,1139547611097415794),(133,716152614362857526),(136,126035128894303908177338399),(137,819734300642762767),(139,792727004046802990),(140,24361443425),(141,9335174021861613166706),(142,14094164122),(144,1053962719663833202),(147,264949393471234821048244518918),(149,7084031659496670978095),(150,9335174026811630264434),(151,846779546564911218),(152,2031731),(153,999894785459462291),(154,9298023791699646570557),(157,72846562344926566835159185),(158,869282146840879158),(159,1139547608614191273),(162,1121524962358108274),(163,986388934379659398),(164,5050916742488944647762671949963409),(170,139104932987061),(173,481938492549750801),(174,10671038535),(176,87421711335440),(180,6457139642003507781767),(181,14698569842),(182,837768498751094899),(183,1581171),(188,100617462112370),(189,1824012830304206920),(191,15705055338),(192,134155586912370),(193,479170744280061570974512946715636774748185),(194,4169428075404805398559),(195,3948013103322480459790),(197,139104933027954),(207,1121520566727778418),(209,14161174642),(210,134704335839346),(212,11142914320168420458531),(214,16175055023),(215,869294793371861020),(216,3579078221850168516622),(217,999899731583770721),(218,1523767),(220,102816619585650),(221,136905641074802),(222,873793445264703622),(223,15201238631799530725435),(224,3357577669831192469526),(225,124252666609747),(226,120410080493682),(227,102816619602055),(228,76473745654648177092173969),(230,1859699),(232,255045873156951779398740230154),(233,1017928977057505394),(235,10847144912192706764806),(237,58034306104244307782770747),(240,1017933924523991154),(241,16617195807533303664053200469329403910),(242,1139513521673158810),(245,264946674421239429850191765518),(246,1072086299564922611997169934350),(247,1121528812863643852),(248,14020939695025690091546),(249,8356649896469834682721456196288546),(250,1117024661265571937),(251,124259109585010),(252,102815948431406),(253,16174669938),(254,136904366006386),(256,8892393620596902437009),(258,9335038892432046751883),(259,409872648148041742),(260,9335174018015335825522),(263,136903694655602),(264,17531121683048928624328710),(265,12550856818),(268,623994323982949556189217292352),(269,116561924391106),(270,981886979790856219),(272,1581152),(274,6863013049819072610419),(275,124259512262770),(277,1121520564580032626),(278,9150566931048664883227),(279,166029410197518),(280,6863013049819072684147),(281,1139532216458084546),(282,126035128894303908177272858),(284,86446239747588440143028255),(286,136903761952962),(288,1139547610090455154),(291,14698610802),(292,134155586986098),(293,1099002566443196530),(295,846779546565165170),(296,1139547610761625714),(297,747788327911460495553596801038),(301,129357461045743320324849679),(302,1135041811171410035),(307,14698102898),(308,1974447),(309,12988012117588576051280),(310,1062978718233084019),(311,98968060395688),(312,1121520564311597170),(313,1794195),(315,1139534962821079154),(316,126037084298727963754987546),(317,106690101927969023299108879),(318,616566986126356214876518867117),(321,37783138130469271665631246),(323,1085468127255666827),(328,508960088569380911),(330,1017933924591100018),(331,999918973842669683),(332,7707625170669437038700102599409736),(333,36272091640008665385730100),(334,626454183912765950797248815218),(335,8670893063630325391475),(336,76472749431397802879500442),(337,16644489331),(340,120960977551474),(341,107214867447922),(342,9187537010630480781426),(343,1058442131310518414),(345,1139547610090717298),(346,1085498914386649202),(347,309519165997517732022256468002),(348,1121516168143847539),(350,15054128486197920104473),(351,7139655797812094524398122706419737),(353,136903895752818),(354,842273745229897842),(355,58640023505268317957251218),(358,139104932790386),(359,842273747646120104),(360,9298276030116915724402),(361,837769598330101906),(362,16711852146),(363,1204320),(365,33853944816845430664527916),(366,102816619528327),(367,1116978473857425467),(370,98967590625448),(371,58034269161200619530608666),(373,8080516178031825715357),(374,1085466478256726161),(377,1085484072456175761),(379,65893357062023359596052636),(380,14899888311),(382,256735418551492639),(385,1135039063197065312),(386,5111761502068322764316366005207094),(391,124259512303798),(392,481935189988319246),(394,999917870639562766),(395,9187478464386557296775),(397,120960977551514),(399,76473450376141908490027165),(400,1012731670813146649329471389730),(401,990912328102273183),(403,1121528810648748185),(404,128657558814902),(406,999920078253408370),(409,4169428075403664547854),(418,102816619421851),(425,1950159247186976782),(426,123617277192009961460531234),(427,76170960693835117894565935),(428,12885426231),(434,1504264402646474766),(454,4169401045560032878617),(466,8781469930986696687784),(469,1504246260704862239),(474,7158178969948368552070),(477,1139547609620979900),(495,13023964328121953173595),(523,4464621025927287545903),(528,9150666046528579223649),(532,121510666264714),(542,810742502202146832),(551,508942495712141343),(561,34458075608697675058839570),(563,1589871277802741786),(564,16644177936),(572,3948040130970847240223),(576,12215107614),(585,53328394534929),(594,3481903),(609,12282372265),(625,508966138030858287),(637,119853948862539),(643,10552519481748491821103),(663,131957033337000),(667,13356005721448725102683),(670,6751945228524089466906),(671,1425454),(684,4612194984015260254234),(686,23623114829),(690,3357640723525651480605),(703,1080983763846643793),(710,106696891032385978597474384),(741,8892312527214696603738),(752,508963939007725616),(762,1058470171944280203),(781,1139543212648317098),(791,1558295503815794717),(801,3547451),(807,990912326826975366),(812,3547417),(814,986391685037809803),(816,3514653),(817,3547421),(822,3547423),(823,8634076146022420430995),(827,3186983),(828,1116992773347090489),(830,508963939410108433),(831,3350823),(839,3547439),(842,36272091640008663909163026),(844,3383611),(856,711649014735487006),(857,563013729458290736),(858,80273610948710),(863,9298212957725321977899),(867,3383631),(869,3481935),(872,16107307089),(877,563013729458290744),(880,3514715),(882,1116972981198831736),(890,986391134678147211),(899,1917155),(908,3948013103325097975839),(909,37783101309056311880015901),(912,3579078221851175378975),(913,11585118278274758623261),(949,1116971880478531599),(958,11678310537),(966,837756396002205711),(975,563012083009781857),(997,864771402066083904),(1003,80273610948704),(1017,1441220604597829685),(1018,104580938887782974373101627),(1132,1589869078779486234),(1133,76473450479738993235148974),(1134,16644964464),(1136,2031798),(1137,3383583),(1141,2398346971951317467150),(1145,1080969473349263407),(1146,2031712),(1147,3547457),(1149,2398328957551734079502),(1153,3383599),(1156,14899667091),(1165,16644915306),(1173,136905372278937),(1174,12282355847),(1176,1441214007528063023),(1178,16644522042),(1179,12282380327),(1182,16644571200),(1183,1288079525166702606),(1188,14899880137),(1196,4611978784841981575194),(1197,4611978784842518511658),(1201,157233317142550),(1202,16712007833),(1205,2398346971950243561486),(1209,3514721),(1217,436897546729127984),(1218,3383643),(1221,3416379),(1223,100617260425262),(1227,3416445),(1230,76473450479738993033724076),(1238,999899732389216390),(1241,1818819),(1244,12215058456),(1249,2398346971951317434382),(1251,3416411),(1253,1121518367502975159),(1256,837755299443515453),(1264,837756402579324955),(1269,3481969),(1273,3383659),(1274,94905289007684416478355482),(1282,11142315338119445266446),(1288,9298244486775166017692),(1311,122059884912775),(1319,986394433816969373),(1321,9335110971468977643707),(1329,999919527894032538),(1331,12282405011),(1333,2213875024314985824270),(1335,1292566082363932698),(1338,1441220604597829661),(1340,436897547735875598),(1344,12885844032),(1347,3579078226249221890079),(1348,436899197540253722),(1351,27649646680),(1362,563013731606003772),(1363,139104932790485),(1364,12282306695),(1367,563009331411771448),(1371,136904097571026),(1372,4612122915974116999197),(1378,23623245921),(1379,13356163207),(1381,27918213217),(1385,436899197540253770),(1391,1499187),(1394,8670969634721743126733),(1398,16175161566),(1399,136905573965977),(1407,190225914224722),(1412,950312853796749386),(1415,14497136799),(1419,4612172457219889520669),(1423,360328654200455185),(1424,981886983818403975),(1431,136905574187176),(1444,1288061931101593614),(1455,190229672321098),(1461,190229672321050),(1469,481935191062077469),(1470,1085496717980950733),(1471,193521630584920),(1476,8670969634721742938251),(1478,136349106462736),(1479,5132029044302060292531397067882630),(1482,1135043461982617789),(1484,87421510361227),(1490,1058452027854921882),(1501,136905372664009),(1506,1441220604597854264),(1507,1441220604597854256),(1509,1139539913106481325),(1511,136905372663977),(1514,4169401040061937737753),(1534,15638184137),(1542,139104932790453),(1548,1558295504352665629),(1551,16107069552),(1554,4612122911576070512688),(1557,3579078221848289452046),(1559,1711543788650373173),(1560,117269494144196338226946082),(1563,122105197422654854925770786),(1569,6973639411135840378894),(1572,4169446099150908645405),(1591,71939720181062681064857742),(1593,14899888262),(1601,1135039063399309484),(1603,16912924796),(1606,9335151499467107565724),(1611,132504104689837),(1614,12282093703),(1618,11806479192865622056977),(1624,508960090112999438),(1625,12886392896),(1627,864777994169081871),(1628,1491040),(1630,16107618416),(1642,10671571086),(1653,106112603701276),(1657,1504261105521393734),(1658,1504261105521393678),(1662,96217939001479),(1665,824246152782291087),(1666,986391685037899935),(1667,15704416362),(1669,16175194339),(1677,131957436268591),(1681,9297704004786128953403),(1684,1139531114798727325),(1686,10604142622),(1691,190222692999194),(1697,1927641249855528986),(1703,15772401839),(1705,193521630584849),(1712,16175194158),(1713,1080963972637270070),(1718,837756402579759239),(1734,563012083009724476),(1741,873798944769065098),(1749,96217939001483),(1751,1597599),(1774,13577312604388730609711),(1788,16644292638),(1789,5111746641950376894593562957013039),(1792,12483739706),(1795,648580475593957425),(1798,12282355881),(1799,846779546028318867),(1807,80273610948723),(1808,14630674522),(1811,12483190842),(1813,1504258905759604750),(1815,14631223386),(1816,1491059),(1817,8633913996085943459883),(1820,16643940448),(1823,32342123247851515010080782),(1825,27505239328232134907518990),(1826,15704965226),(1828,98967590600806),(1829,1562849680038518810),(1832,4612095886679368613917),(1837,1504242962169978911),(1848,873801144329429130),(1849,3357640720776872411162),(1855,37783101309056310873382959),(1863,4612167939325604257809),(1874,1085497268340654256),(1880,11585037196439035723823),(1882,52174511276858908223245567086349860904),(1885,1414230892335292442),(1891,1288079525166833695),(1893,11142306355109513519118),(1916,819741997224288271),(1939,292766964282376209),(1951,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576109 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7b40be83c303c5 0x20cc0bb878d0756 0x522075c66d0f8a 0x56c39c82f3054e) (w 0x14fc6a781451072 0x1b1c4cb8c2f01d6 0x1bc437386e911ee 0x20b416a802b09e6)) (q (w 0x4c0848841106e 0x3ae0098aec8057 0x1cc763851700c1 0x23140fd853f0d7e) (w 0x4240758061917a 0x1b84248805080e7 0x14fc374825b09e2 0x4a46a782830222))) (q (q (w 0x9f2028c0130696 0xf42c2843d0e7e 0xa9c4d98148807b 0xf60098145007a) (w 0xf429f80970505 0xf602881290926 0x10ac27981110dd1 0x1cc1a582d5007a)) (q (w 0x8601a80210056 0x217404d402b9c42 0x15a429280e0807b 0x1462c18ea50b4a) (w 0x172c4e18179126d 0x10d43a0805104fe 0x14fc04b885d0856 0x38aa039c0131a9e)))) (q (q (q (w 0x25c05189c30d9e 0x144179874081c3 0x38442e827f0512 0x21fc44182d500e6) (w 0x20bc01e888d0696 0x1ce0098d4f0a7e 0x1f4415f83270ec9 0x19401340e190fe)) (q (w 0x2814063812503aa 0x238c481896302fa 0x3845e2895b0d4e 0xa0403e86f10aba) (w 0x25c10588eb050a 0x220c17a82690a7e 0x22341a5887f0fa2 0x1cc442882f007a))) (q (q (w 0x8601080350056 0x7ca013c0131a9d 0x17b460f87d90516 0x2b12015cec711c6) (w 0x9c29f403d88ce 0x389c2f9802b00cb 0x341c21984788057 0xd40158e27183e)) (q (w 0xcca015ce210042 0x5dc3c680738516 0xe4032807d9076 0x8f416640c7906e) (w 0x21bc46580e1825a 0xa2c19981f28213 0x129411781090866 0x25c33488e30506))))) (q (q (q (q (w 0x9c29f85f31d8e 0x8401a80c7000a 0x383403140278056 0x13cc28883de80c7) (w 0x1403188410f3e 0xe441c807d0a7e 0x1c1c13888371076 0x232c21987208073)) (q (w 0x392c3fa407d817a 0xd2c01e812902ee 0x1c1c138806300fa 0x1f600280390252) (w 0x3dc28d80011169 0x19a425286cb04a6 0x1f429f8ec7012e 0xd4013803905ea))) (q (q (w 0x192000c02b0042 0x220c2bf8887030a 0x18c06e888c804f 0x61429f882f000a) (w 0x9c4441857f110e 0x401a80270e0e 0x142000c0210056 0x2f1c173827f05e6)) (q (w 0xb5404d889d0696 0x14fc28388e30d4e 0xd40bb80991a9e 0x410e88611062) (w 0xabc04740218026 0x141c49f853f0112 0x227405d80030172 0x225c2f6800501c2)))) (q (q (q (w 0xd40bb85330042 0x224c430883105ea 0xe000887d111e 0x141c10580b90381) (w 0x22741a582690a7e 0x20c417a81770136 0x225443e888f10c2 0xd2c2ac4021806a)) (q (w 0x38fa013c063113a 0xae0bb80a90516 0x9c443e8005004d 0x8444b802b0a7e) (w 0xc38388950132 0x4418887d043a 0xe7188001806a 0x321c1a581111595))) (q (q (w 0xaac00280e1197a 0xc0758e2f1c02 0x6fa010c001006a 0x12dc54389850922) (w 0x4a4722806107d6 0x1c1c002804b1c02 0x358c23c40279c5e 0x9c700803f1c8a)) (q (w 0xd401080031c5e 0x60008cb90002 0x186c4ce824501bd 0x2784026400391b6) (w 0x5dc44f87d90f1e 0x9e26b85ed0043 0xd0c4e883bb063d 0x1ad40ee83088057)))))) (q (q (q (q (q (w 0x72400c816d1c92 0x29bc5a4401981de 0x1d1c00c878f13c2 0x25c0bb802b1e4e) (w 0xc683820b0bda 0x4c0d6853f039a 0x274479387468033 0x39242ba80f90402)) (q (w 0x128c2928bcf181a 0x17b4683820b0032 0x6b40e680030a7e 0x389c13980270026) (w 0xd40d6853f012e 0x114455b40038026 0x128c5dd40198026 0xc2c3be80be804f))) (q (q (w 0x86c04082f30462 0x3c9c475874704fe 0x22f4105834b0042 0x2df413985ed1a0e) (w 0x73401380190436 0xd4134853f012e 0xe00080031c4e 0x660aa816d060d)) (q (w 0x22f4010c34b1b19 0x1ad42fa8d070032 0x389c0e68035125a 0x307c2f6800104e6) (w 0x1bc456240198006 0x14fc04b828b0146 0x17b460f889f0032 0xbe2001c05b0006)))) (q (q (q (w 0xc00cc01302d6 0x82424440038002 0x396a013c01302d6 0x13541df82a907ca) (w 0x6400180988057 0x7bc24440398002 0x734187403f8026 0x2b92026c0390002)) (q (w 0x6ec577405b8026 0x1f6029832880c3 0xacc12081a305a5 0x1dfc0cd81128103) (w 0x1ec046893f06a2 0x1f440a8221104e 0x209c1108d8d00a6 0x236029882102fe))) (q (q (w 0x23400ec01d0101 0x14c40e85ed11c2 0x4c6a781b50e0e 0x23602980868103) (w 0x5dc6b18ef90361 0x5bc29f808d102a 0x14c0da8081102e 0x23600981ad0103)) (q (w 0x1c1c029830f00f5 0xfbc0e8407b836a 0xcc425b8a05019e 0xd344c589c7094a) (w 0x29ac33386690476 0x3be449f8e43040e 0xc3c0238815104e 0x207440c807b11c2))))) (q (q (q (q (w 0x23429f820b036a 0x5dc029870702fe 0x2bb4040407b8102 0xea03dc01300f6) (w 0x14c700403b8a4a 0x6dc16d407b80f6 0x24476540818536 0x123a046c67d051a)) (q (w 0x4c4a4408f8026 0x2e600984888153 0x28fa05dc0131359 0x4c53140c78026) (w 0x3760098b88819f 0x2ff206fc0130541 0x4c63940ef8026 0x426009825c81ef))) (q (q (w 0x6ca088c01305f1 0x4c21041138026 0x4960098296822b 0x7a094c0130629) (w 0x4c484401f8026 0x526009866e825b 0xb420abc013062d 0x4c04241598026)) (q (w 0x29e00980a6810b 0x4ca04fc013013d 0x4c04e41338026 0x57e009832c813b) (w 0xe92009c0131395 0x161415280531422 0x59e101820b0a7e 0x14fa0b6c1df0a7d)))) (q (q (q (w 0x88c29f40a5814a 0x286050853e82e3 0x892083c1070a7d 0x964118417584b2) (w 0x5e6163853e82ef 0x14fa0c2cd9b0a7d 0x36ac29f41899c1e 0x68e12c8b8e833b)) (q (w 0x14fa0d6c2690a7d 0x9643be41b3850e 0x6ee738853e836f 0x14fa02ec05d0a7d) (w 0x9640a4406b80d6 0x6fe37a853e8293 0x14fa064c2590191 0xa7429f41c199fa))) (q (q (w 0x72e1da853e8393 0x14fa06dc0db0a7d 0x21429f400d801a 0x746637853e810b) (w 0x4ca0b4c1690a7d 0x7d429f413384b2 0x18e031853e83ab 0x720ecc92d0a7d)) (q (w 0x244199401d80a6 0x20744108d63051a 0x207c029806501d6 0x1e840ca8737102e) (w 0x77602981b500f6 0x1f60ee853300f9 0x238471880470039 0x14c0ee85330e0e))))))) (q (q (q (q (q (q (w 0x1dfc09e871a803b 0x13ca023c053031e 0x1d460c84f100da 0x1a7c33086e112e6) (w 0x59c728832f07d2 0x64c3ad88191c62 0x63c3bf811f06a2 0x77441380471042)) (q (w 0x203403d87a1102e 0x1f440a81b500a6 0x7602981b5003a 0x11e07080270009) (w 0x1a644b9871f00fd 0xb6c14c406d8d3e 0x4ec01d85a480eb 0x154c271403b85e6))) (q (q (w 0x1ee148834304a2 0x1f63d287ad0f6e 0x37e203fc0270135 0xc1204dc01d006a) (w 0x208400e87370876 0x63459040e1836a 0x24f204ec09d0277 0x74540413d803a)) (q (w 0x203c02687a082cf 0x34b20eec1b5003a 0x59c0ee801d0072 0x1e84043800083bb) (w 0x77e0da801d101e 0x78e00e8845008d 0x211c058c16b0161 0x21240198cb70362)))) (q (q (q (w 0x7441488530f4a 0x1ef20f3c1dd00ca 0xa2c04d807d184a 0x1e8c3db87ad0866) (w 0x7740ef81e70072 0x211a0f3c01d00ca 0x61e00e801b030e 0x9dc013800500c5)) (q (w 0x1f2a0f6c01d108a 0x22c133814103b2 0x1c620f7c01d0072 0x7bc423879f0a26) (w 0x1c1c0f688590432 0x21244288033109e 0xd401c882910a6 0x7740ef81e7003a))) (q (q (w 0x120f6cdf9006b 0x41c0aa80630492 0x1ef2083c18b00ee 0x1ed40f681070042) (w 0x1e8c3d287b70f5a 0x77c0f3801d006a 0x2c40c3402183ba 0x21244288033196e)) (q (w 0x79c00e803910a6 0xce01081dd03be 0x105c3de807d0f75 0x1eb43da84331cfe) (w 0xcc3d187a50f6e 0x740f381dd0042 0xce0ea82a28043 0x209c070818d01fd))))) (q (q (q (q (w 0x7ca01ac021036a 0x334363818d1c0e 0x1f662487d919e6 0x22403e815d14f1) (w 0x4941f580d719aa 0x36a03ec0f71106 0x20da058c273028e 0x1b442f68d0700fa)) (q (w 0x49406b8cd50142 0x59c07b830b0162 0x76403280330be6 0x492019ce310042) (w 0x1f60ec830b0162 0x84718803301ce 0x205c16b807c8067 0xce0108033036a))) (q (q (w 0x98c5bf89d104f5 0x43c48184910272 0x7cc0e78b0f0092 0x1f64185803119aa) (w 0x4b40ba8177106e 0x42a03ec28b0bda 0x37c18d845900d2 0x10c14840b18466)) (q (w 0x1f40b340cd803a 0x38c401981310be6 0x23cc1a940338042 0x307a03ec0891a06) (w 0x612019c0990066 0x1c1c0254085810a 0x21c0028813008e 0x23840328035036a)))) (q (q (q (w 0x1c0c240358066 0x36bc04581150097 0x554383806281af 0x2bfc0ce406380ca) (w 0x36e07b80bb0892 0x2b14373898503b2 0xf206fc08b105e 0x2ec0ce8135021e)) (q (w 0x18c06f804b003a 0x36bc0458019000a 0x84019803501ae 0x309403d8826806b) (w 0x20346b1828b11c2 0xf60da801d101e 0x2243b5813b19a9 0x10cc20b88bb0666))) (q (q (w 0x45409e828b0032 0xd40108033007a 0xc3446c8b7e8097 0x31c248810f03b6) (w 0x91c133885901ee 0x36bc257802702d6 0x1c8a063c01d1052 0x1e0c0748043046a)) (q (w 0x190c046873b031a 0x2b1437886e90d1e 0x4ac42881e310b2 0x20a442780c7108e) (w 0xd401e8021003a 0x1da021c04b0066 0x37e02380c79a36 0x2441a986f11aa5)))))) (q (q (q (q (q (w 0x37c066818d0156 0x36bc02580430516 0xcc010801d007a 0xcc06b4035806a) (w 0x840da80351042 0x261400380da807b 0x10e27986e7030a 0x1e4c0878e4b0c5d)) (q (w 0x1b44050818d19aa 0xfac465834b0086 0x64002888700c6 0x7442980e710de) (w 0x6d441080211076 0x19445f803d0066 0xd446e403d806a 0x1b444798c248087))) (q (q (w 0xd441d801d10a6 0x1b845b5404b807a 0x47c5908d4301ee 0x634681879319aa) (w 0xd2c07388870096 0x8402180df1196 0xf443781b51042 0xd4429883b0066)) (q (w 0x20840198019003a 0x2e6201ac1b5006a 0x1543c5403d8296 0x225418184fb162e) (w 0x21f4031889d00ca 0x23d400c8897000a 0x8400e88491062 0xcc0da8035102e)))) (q (q (q (w 0x12e01a88f48087 0x340c66a810f1d75 0x240c34c808d0e86 0x22741a58bc70d4e) (w 0x218441880df025a 0xcc0da88170042 0x225c021828b1126 0x12c00e80351092)) (q (w 0xce0e0804e8043 0x6d440e85ed010d 0x20a411c87a4806b 0x2b1c0924043803a) (w 0x82025c12d0092 0x134043404f835a 0x6d400e80390002 0x24ac064830a8003))) (q (q (w 0x44078039894e 0x13c01081b5003a 0xac047404d8136 0x5ac0a087cb02ae) (w 0x27d400788508057 0x1b2c015878302a6 0x5f433386691316 0x32dc4148267021e)) (q (w 0x1fc42c808b05aa 0x74010884f0bda 0xae04d804f0002 0x10b4217849500e9) (w 0x265c37384f103e2 0x238c09581b11316 0x10c00d88470cce 0x17b403f88590056))))) (q (q (q (q (w 0x20a42f980210b16 0x1d7c65b88491096 0x13c000884f009a 0x1d52000c01d0136) (w 0x13546b6401b8072 0x1ac40ab826700b6 0xb54010807f001e 0x3e0b5808b0136)) (q (w 0x1a9c14082850305 0x1a7c34c895912e6 0xaec133832b021e 0x1c1c3da81050416) (w 0x6c3d7879b001e 0xd2c0da87a1009e 0x1eb42f6807f0f7a 0x1e8c04d80210f66))) (q (q (w 0x3e00e80010f4a 0x126424a842d0101 0x3540568aaf0db6 0x157c14d402b8696) (w 0x5c3598499092a 0x5e1a582811306 0x9fc2a982f31d49 0x32945e386130e62)) (q (w 0x1bc437488f7132e 0xc7418c8017057e 0x1e6c2c585330056 0x1a52015c34b0f5e) (w 0xd2c06a86db092a 0xc6400b8eb48087 0x39cc0658043063a 0x1ed402b820b1d62)))) (q (q (q (w 0x3c3d5806d0056 0x1fc16a87bd0696 0x1e8c2f987ad0bda 0x1ecc00e87a50f5e) (w 0x6d43d0804f0036 0x6010809b0002 0x1f5a007c55d0579 0x5ec61b40178226)) (q (w 0x335409c804a8037 0x13c718813302ee 0x124429e402b8002 0xc466a8b0f021e) (w 0x224c0ba830b02ee 0x4b4427883713a2 0x13c015801d0bda 0x64015c0011c62))) (q (q (w 0x44a018c8e10033 0x10d40f5400b8016 0x2c3a7876b1116 0x940d680f91236) (w 0x7449e802101d6 0x2e0158005126a 0x348a012c0850001 0x10446840438bd2)) (q (w 0x24f400580430e9e 0x940c68935003a 0xac00080310116 0x694183400b91c2) (w 0x274234402581ee 0x82c0608f27004a 0x6b4685891b04ee 0x14010807701d6)))))))) (q (q (q (q (q (q (q (w 0x24d447a800b05be 0xac0008031127a 0x118a002c01d11c2 0x13cc27880c3085e) (w 0x25cc0b18c190aba 0x8b46a186610dc2 0x10c45687971116 0x23d400582df000a)) (q (w 0x74018893d126a 0x1ce2002c8e10056 0x2e41788390206 0x22743a18e8f1129) (w 0x2f435f8564804b 0x342018c799111a 0x4010807f031a 0x7440780050056))) (q (q (w 0x13c0da8817101a 0x9fc21580508087 0x1aa43748bc709e6 0x1b439182bb04f2) (w 0x14010807f104e 0x7440783490056 0xd440a811f102e 0x6d4021877f101a)) (q (w 0x13cc05987368097 0x1b9c02c839102ca 0x80c71988f70cc6 0x34dc2b286e3130a) (w 0x47c025881f07d6 0x1dfc1a48035102a 0x401088170086 0x6d4406801d101e)))) (q (q (q (w 0x211a00cc019006b 0x214402780190256 0x84075801d1052 0x2940b681d08087) (w 0x3ac0da810b0066 0x846b080350002 0x3ac0c6800a8067 0x20c401080010032)) (q (w 0x14015807e8097 0x12c027404d8042 0x1b456f8eb08097 0x1461a58f270e92) (w 0x14410580410e91 0x10c0758dfb0083 0x63400c804d0096 0x1402780350002))) (q (q (w 0x3ac0c680250042 0x13402580430042 0x42012c001009e 0xca008c05d0366) (w 0x514008802b0116 0xd4002802b01d6 0x4a008c0210002 0x11240878a890922)) (q (w 0x27468180f719aa 0x1341ab882f0016 0x22c07580250032 0x4401a80010056) (w 0xc2a005c021000a 0x17c17680bf036e 0xbcc05d830719aa 0xc4020809d1a06))))) (q (q (q (q (w 0x10c16a808b0016 0x1340088357028a 0x407580250032 0x840158035000a) (w 0x204c00187a88003 0x218400e8845036a 0x36bc00040038002 0xe19280018006)) (q (w 0x2002ca4f0001 0x8a4000400b843e 0x4e0a880008023 0x200cc14f0001) (w 0x534000401d8286 0x9619c80008043 0x2015c3350001 0xcfc0004031826e))) (q (q (w 0xd619e80008067 0x2020c3710001 0x6e400040438682 0x1360fc80008097) (w 0x2027c1710001 0xdbc000405186ce 0x15e0e9800080ab 0x202cc0dd0001)) (q (w 0x294c000405b8426 0x17e5d2800080bb 0x2031cbcb0001 0x8ac000406d8236) (w 0xe001821080eb 0x2040cd050001 0xb3c00040859a52 0x27612580008137)))) (q (q (q (w 0x2050c24f0001 0x325c00040a58312 0x2b60d180008157 0x2059c29f0001) (w 0x6ec00040bb825e 0x2fe17b8000817b 0x2060c2eb0001 0xd1400040c38646)) (q (w 0x1ae03580008193 0x2065c1490001 0x6fc00040cd856a 0x356162800081a3) (w 0x205ac0b50001 0x724000402d805a 0x36e32e800081af 0x206ec1cb0001))) (q (q (w 0x71c000400d801a 0x19e033800081bf 0x2070c2dd0001 0x27c00040e381c6) (w 0x39e0f28000813f 0x2022c0450001 0x135c06c4001840a 0x482020c041013e)) (q (w 0x1c1c0278105004a 0x562012ce3100ca 0x9c470404f82d6 0xac1cb40279c62) (w 0x140bc80a7019e 0x33c0b980a6800b 0x27e0b5803302be 0x391442780b701f5)))))) (q (q (q (q (q (w 0x124465c85f1190e 0x1404f801d048e 0x414113804f033e 0x114043816b03c2) (w 0x9471880650e0e 0x12c0824005804e 0x19400287070262 0x37453382e4803b)) (q (w 0x14014804d00ce 0x17b44c786b4804b 0x9402180d10032 0x363445e4019800a) (w 0x9e01980e70686 0x341c01380130179 0x19400c809b0bda 0x14012802900d6))) (q (q (w 0x9e0b681688033 0x45a00cc0190131 0x6f4126816d01aa 0x28413880d1070e) (w 0x64025806d052a 0x7401480250182 0x1402980650e0e 0x5c3724005835a)) (q (w 0x12440728e44802f 0x38c41598449059a 0x1447080650e0e 0x48c11b80028033) (w 0x33d425b853b012a 0x1b1c4c289f30126 0x363437886e70cda 0x10cc2aa83eb09e6)))) (q (q (q (w 0x32f47228c871c5e 0x1400c848100ca 0x2e52001c1ad1972 0x37405d80e301ae) (w 0x7dc4c7808b002e 0x1c1c098804b013a 0x37200bc00300ca 0x29200cc04d00ce)) (q (w 0x49200ac01500aa 0x43c58f8747004e 0x392421983eb01ce 0x17b468387b31106) (w 0x5400c806b00ca 0x12c200ac02902aa 0x1b9c29b89850b5e 0x22f41f58ac50232))) (q (q (w 0x542f68d071106 0x5c032800500d6 0x16c04c81ad0006 0x212001c00d0006) (w 0x7fc29740058082 0x6ac0d487c8801b 0xfe4008826c802b 0x660938264802f)) (q (w 0x5c01982551905 0x4602c80130022 0x2009c0531501 0x2a9c0ab8e1f027e) (w 0x4b40e6805d047a 0x15bc214826c802f 0x387c070800b00c6 0x1c092400b825a))))) (q (q (q (q (w 0x38c409680170016 0x8f41f980b2800f 0x384084801f0c06 0x4470f8aa901be) (w 0x424597400b825a 0x2c0928aa901be 0x4c47188007025a 0xa003c003018e)) (q (w 0x140d0400b818e 0x4b402981110572 0x38c400380030072 0xa1415f8320800b) (w 0xe42008c00f0502 0x4200bc39301fa 0x99200ec6a70dce 0x19fc07881d7041a))) (q (q (w 0x75c00c401f81e6 0x661428c310cee 0x23dc00c83190fe5 0xa1400f800f0de2) (w 0x5f44b180c501e6 0x240c04b801d11c6 0x1a9c00b4019803a 0xd4c378800f0046)) (q (w 0x224c01c876d0032 0x17b43ec889f117a 0x3ac17a80971a0e 0x38c400180050026) (w 0x12445474005800e 0xfac72d81290d8e 0x140984007812e 0x377445240059a5a)))) (q (q (q (w 0x9aa009c5030a0a 0x335403e86cf0de2 0x307c4498433025a 0x38c400280030bda) (w 0x5e0028e310192 0x3bc2d3401981d6 0x2c4261861d0152 0x417a8cd50c9e)) (q (w 0xc06580ad01b6 0x327466a4001800a 0x38c400b8001003f 0x184a000c0050032) (w 0x3c9c29a83530e52 0x234446180710512 0xe471c85e7171a 0x30c1a18173034e))) (q (q (w 0xf4044806901b6 0xbd466a802d0216 0xc000801f0196 0x647188017000a) (w 0x335401780488003 0x40968124802f 0x2400b40199c62 0x32400280010032)) (q (w 0x60b78e31000a 0x16a002c8e1008e 0x1600280098002 0x26e400bc023001d) (w 0x25cc353828b1972 0x4c24089310d5a 0x1aac48189eb002a 0xc65989310d4e))))))) (q (q (q (q (q (q (w 0xcca009c001008a 0xbf465c881d1ac6 0x4022828b012e 0xc4c3d040158006) (w 0x32cc00a80198eaa 0x4441340138026 0x4640c88170eb6 0x32e44dc889f0039)) (q (w 0x8bc00885f1190e 0x238c25286a70dce 0x25c47d89630cd2 0xa2401d87368023) (w 0x562c1800304fe 0x28c35386f1002d 0x1f0440c80150726 0x32e44dc82d501ea))) (q (q (w 0x404b801111c2 0x25aa00bc4810006 0x13c4007810106aa 0x206400a80a30de2) (w 0x26e4189831d0f82 0xc04b8c871972 0x19e416a80190cf2 0x32cc0008013002e)) (q (w 0x20a002c009000a 0x1fc022828b00f6 0x238400180970002 0x3d4008400f9966) (w 0x2c2404740118626 0x1c09483bf0922 0x440438e2f07d6 0x25c7228cb91372)))) (q (q (q (w 0x1400780010006 0x1600484811966 0x1e000805b1965 0x310a007c02104cd) (w 0x335401a80430112 0xa2c08e82ad0006 0x140018007008a 0x2bc3bf40118002)) (q (w 0x321c562838d0de2 0x440188cb91372 0x11c02280070006 0x464708001000a) (w 0x1bc05381730101 0x7140af8121019e 0x2a009c02102d6 0x58405b400b8022))) (q (q (w 0x26145af81808023 0xe3c36d86a70b8e 0xc4c1f580710022 0x26e46438e2f0be2) (w 0x4600080031c8a 0x12444c28b5f0171 0x5653a8ab90d4e 0x171c201801b0d65)) (q (w 0x125424c8607007e 0x70c55240178922 0x5418c801715a6 0x1cdc0c6877f06b6) (w 0x209c40a83eb00e2 0x1f0440c881f0eb6 0x1dc68580030022 0x3ac03f82d50026))))) (q (q (q (q (w 0x1c0028cb90002 0x1600488e10016 0x14c0018bd51971 0x400280eb008a) (w 0x26e400280530902 0x3cfa003c00500a6 0xccc3bf828d0336 0x205c40a8d631856)) (q (w 0x1e8477c881d010e 0x1140018053000e 0x1e000800501d6 0x2ac1cb82b104dd) (w 0x33413381050056 0x33ac79f400b80ee 0x32e42f8815b0622 0x346c00580531c5e))) (q (q (w 0x25c383800100ee 0x14003817f0006 0xc440d78f3e8017 0x2052008c05302b6) (w 0x205c0298011010e 0x14c0058ef9103e 0x1c0018001000a 0x1e00280530902)) (q (w 0x1d1a005c09100f1 0x22dc6588091032a 0x65403887468023 0x171c1ae8610802b) (w 0x12642c68607056e 0x1ba44cb8491092a 0x24401b401783d2 0xf9c1f681951e7e)))) (q (q (q (w 0x2d472480170022 0x10cc075800300be 0x17c43c787d9113e 0x2b143788659031e) (w 0xd92008c00100a6 0x23c79f83bf0122 0x43c25a8449032a 0x65479f401780a6)) (q (w 0x44180800b0033 0x1b9c3638985002e 0x26e465c8e2f158a 0x11c0078045190e) (w 0x3ac00380530006 0x2e0698001000a 0x1440c582491919 0x4009400f83fa))) (q (q (w 0x38bc1f580148023 0x440bf80530be2 0x63c383800f03fa 0xc0008005000e) (w 0x140298cb90016 0x23400c400b81a6 0x1bc4347881d0006 0x14c0758821158a)) (q (w 0x3e00280070016 0xc0ca81030e6d 0x440b8087102a 0x1c007817f00a6) (w 0x2c0028053102e 0x1e1f0800c800b 0x2e00082c30009 0x36000805b11c2)))))) (q (q (q (q (w 0x114001844f06b1 0x358c039400f8002 0x3c4078ef9103a 0xc00080451972) (w 0x3e07580090902 0x460018b7b0f1d 0x140ad81971e7d 0x17c400880139c5e)) (q (w 0x3c7228cb91c5e 0xc443bf40118016 0x20540018ef90026 0x2c0088817103e) (w 0x244708481001e 0x240c880048013 0x178428e89648013 0x244798cb9000a))) (q (q (w 0x11400486d10006 0x2e07588e10002 0x3cfc72281031c5d 0x1425382471972) (w 0x2c00080030012 0xe000805b11c2 0x83c07680070219 0x664253808b12ca)) (q (w 0x4001800500c2 0x1e001805311c2 0x24ac05f400981d6 0x140cc80750156) (w 0xc0038707001a 0x14c47080090002 0xc00281930006 0x2001c3a90003)))) (q (w 0x15c4094005874e 0xc00285ed0be2 0x88670002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  intro h39 h46 h59 h75 h80 h92 h95 h107 h112 h115 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4028 u115 115),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1021 u92 92),(R Z1904 u103 103),Z3111⟩,⟨⟨Z288,Z4126,Z288,Z288⟩,Z1184,(R u107 Z2198 107),Z3517⟩,⟨Z575,(R u59 Z1361 59),(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨(R (R Z750 u31 31) u47 47),Z1547,Z2805,Z3945⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4046,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1059,(R u39 Z1971 39),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z334,(R Z4142 u115 115),Z334,Z334⟩,Z1215,(R u107 Z2253 107),Z3596⟩,⟨Z630,Z1413,Z2653,Z3874⟩,⟨(R (R u80 Z826 80) u112 112),(R u34 (R u1 Z1669 1) 34),(R Z2907 u128 128),Z3964⟩⟩,⟨⟨⟨Z184,Z4064,Z184,Z184⟩,(R u18 Z1094 18),(R (R Z2058 u103 103) u112 112),Z3337⟩,⟨⟨(R u1 Z408 1),Z4159,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1262,Z2311,Z3652⟩,⟨Z653,(R (R Z1499 u95 95) u125 125),Z2733,Z3908⟩,⟨(R u82 Z906 82),(R u39 Z1752 39),(R (R Z2961 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4086 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1153 u31 31) u55 55),Z2117,Z3456⟩,⟨Z471,(R u18 Z1299 18),(R Z2378 u112 112),Z3739⟩,⟨Z679,Z1527,Z2776,Z3926⟩,⟨(R Z965 u115 115),(R u98 Z1841 98),Z3015,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,(R u34 Z1924 34),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z300,Z4130,Z300,Z300⟩,Z1190,(R (R u107 (R Z2219 u75 75) 107) u123 123),Z3538⟩,⟨(R Z590 u16 16),(R (R (R Z1391 u75 75) u92 92) u123 123),(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨(R (R Z776 u75 75) u95 95),Z1606,(R (R Z2855 u103 103) u115 115),Z3951⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4050,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1069,(R (R (R u39 Z1984 39) u47 47) u55 55),(R u127 Z3260 127)⟩,⟨⟨(R Z349 u103 103),Z4147,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1222,Z2265,Z3615⟩,⟨Z634,(R Z1468 u31 31),Z2692,Z3879⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1695 65) 98),Z2912,Z3968⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4070 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1108 82),Z2064,Z3378⟩,⟨⟨(R u1 Z421 1),Z4163,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1271,(R Z2326 u125 125),Z3682⟩,⟨Z658,Z1503,(R Z2747 u125 125),Z3913⟩,⟨(R u82 Z912 82),(R (R Z1795 u103 103) u115 115),Z2966,Z3987⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4093,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1159,(R u34 Z2132 34),Z3464⟩,⟨(R Z506 u66 66),(R u82 Z1319 82),(R u127 Z2424 127),Z3759⟩,⟨(R u80 Z700 80),Z1532,Z2782,Z3932⟩,⟨Z970,Z1860,(R u63 (R u59 Z3023 59) 63),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1044,(R u98 Z1938 98),(R (R (R Z3200 u46 46) u61 61) u64 64)⟩,⟨⟨(R u39 Z310 39),(R Z4134 u112 112),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1199,Z2223,Z3553⟩,⟨Z619,Z1399,(R u59 Z2596 59),Z3831⟩,⟨(R u80 Z808 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2883 u55 55) u64 64),Z3956⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4056 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1074,(R u39 Z2017 39),Z3319⟩,⟨⟨Z353,Z4151,Z353,Z353⟩,Z1226,(R (R (R Z2297 u46 46) u47 47) u61 61),Z3620⟩,⟨Z643,(R (R Z1473 u31 31) u61 61),(R Z2697 u115 115),Z3897⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),(R u59 Z2928 59),Z3974⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4074,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1115 82),(R u107 Z2091 107),Z3417⟩,⟨⟨(R u65 Z437 65),Z4167,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1280,Z2362,Z3697⟩,⟨Z664,Z1510,(R Z2752 u125 125),Z3917⟩,⟨Z924,Z1824,Z2994,Z3997⟩⟩,⟨⟨⟨Z244,Z4097,Z244,Z244⟩,Z1168,(R u98 Z2151 98),Z3489⟩,⟨Z513,(R u82 Z1332 82),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3764⟩,⟨(R u80 Z711 80),Z1536,Z2789,Z3936⟩,⟨(R u18 Z981 18),Z1877,(R u63 (R u59 Z3036 59) 63),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4042,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1052,(R u98 Z1948 98),Z3221⟩,⟨⟨Z328,(R Z4138 u112 112),Z328,Z328⟩,Z1211,Z2241,Z3589⟩,⟨Z624,Z1406,(R u59 Z2609 59),Z3854⟩,⟨(R u80 Z815 80),Z1659,Z2892,Z3960⟩⟩,⟨⟨⟨Z172,Z4060,Z172,Z172⟩,(R u18 Z1083 18),Z2025,Z3327⟩,⟨⟨(R u80 Z388 80),(R Z4155 u115 115),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1231,(R (R Z2302 u47 47) u61 61),Z3641⟩,⟨Z648,Z1490,(R (R Z2722 u55 55) u61 61),Z3902⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1740 98),Z2948,Z3978⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4078,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1129,(R u107 Z2103 107),Z3439⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),Z2374,Z3729⟩,⟨Z668,Z1515,Z2762,Z3921⟩,⟨Z948,(R u98 Z1836 98),Z3003,(R Z4005 u115 115)⟩⟩,⟨⟨⟨Z275,Z4101,Z275,Z275⟩,(R Z1179 u95 95),(R u98 Z2160 98),Z3496⟩,⟨Z529,Z1349,Z2488,Z3803⟩,⟨Z735,Z1541,Z2799,Z3940⟩,⟨(R u82 Z1000 82),Z1898,(R u59 Z3079 59),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4029,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1023,Z1905,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z293,(R Z4127 u115 115),Z293,Z293⟩,Z1185,(R u107 Z2201 107),Z3521⟩,⟨Z579,(R (R (R Z1388 u75 75) u92 92) u95 95),(R u34 (R u18 Z2557 18) 34),Z3816⟩,⟨(R u80 Z752 80),Z1548,(R u127 Z2834 127),Z3946⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4047,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1063,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z340,Z4144,Z340,Z340⟩,Z1216,(R u107 Z2257 107),Z3602⟩,⟨Z631,Z1418,Z2671,Z3875⟩,⟨(R (R u80 Z827 80) u112 112),(R u98 (R u65 Z1689 65) 98),(R Z2909 u128 128),Z3965⟩⟩,⟨⟨⟨Z185,Z4065,Z185,Z185⟩,(R u18 Z1095 18),(R (R Z2059 u103 103) u112 112),Z3339⟩,⟨⟨(R u1 Z415 1),Z4160,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1264,Z2317,Z3661⟩,⟨Z654,Z1500,Z2736,(R Z3909 u112 112)⟩,⟨(R u82 Z907 82),(R u39 Z1765 39),(R Z2962 u123 123),Z3984⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4090,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2119 34),Z3458⟩,⟨Z472,(R u18 Z1302 18),(R Z2379 u112 112),Z3741⟩,⟨(R (R Z694 u16 16) u46 46),Z1528,Z2778,Z3927⟩,⟨(R Z966 u115 115),Z1850,Z3016,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,(R u98 Z1932 98),Z3177⟩,⟨⟨(R u39 Z307 39),Z4131,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1191,(R (R u107 (R Z2220 u75 75) 107) u123 123),Z3540⟩,⟨(R u80 Z604 80),(R (R (R (R Z1392 u75 75) u92 92) u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3827⟩,⟨(R u80 Z804 80),Z1617,Z2859,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4051,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1070,Z2011,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R Z350 u103 103),Z4148,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1223,Z2269,Z3617⟩,⟨Z637,(R (R Z1469 u31 31) u61 61),Z2693,Z3881⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),(R u59 Z2915 59),Z3971⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4071,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1109 82),Z2070,Z3380⟩,⟨⟨(R u1 Z423 1),Z4164,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1273,(R Z2327 u125 125),Z3684⟩,⟨Z659,Z1504,(R Z2748 u125 125),Z3914⟩,⟨(R u82 Z914 82),Z1799,Z2978,Z3988⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4094,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1161,(R u34 Z2137 34),Z3465⟩,⟨(R Z509 u66 66),(R u82 Z1322 82),(R u127 (R u107 Z2427 107) 127),Z3761⟩,⟨(R u80 Z701 80),Z1533,Z2783,Z3933⟩,⟨(R u18 Z971 18),(R u39 Z1866 39),(R u63 (R u59 Z3025 59) 63),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4037,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1046,(R u98 Z1942 98),(R (R (R Z3201 u46 46) u61 61) u64 64)⟩,⟨⟨(R u39 Z315 39),(R (R Z4135 u112 112) u115 115),(R u39 Z315 39),(R u39 Z315 39)⟩,Z1200,Z2235,Z3560⟩,⟨Z620,Z1400,(R u59 Z2602 59),Z3832⟩,⟨(R u80 Z809 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z3957⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4057,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1076,(R u39 Z2019 39),Z3321⟩,⟨⟨Z369,Z4152,Z369,Z369⟩,Z1227,(R (R Z2298 u46 46) u47 47),Z3632⟩,⟨Z645,Z1478,Z2700,Z3899⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),Z2932,(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4075,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1119 82),(R u107 Z2093 107),Z3422⟩,⟨(R u65 Z440 65),Z1282,Z2363,Z3703⟩,⟨Z665,Z1512,Z2753,Z3918⟩,⟨Z935,(R u98 Z1826 98),Z2995,Z3998⟩⟩,⟨⟨⟨Z249,Z4098,Z249,Z249⟩,Z1174,(R u98 Z2154 98),Z3491⟩,⟨Z517,(R Z1337 u92 92),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z3793⟩,⟨(R u80 Z713 80),Z1538,Z2793,Z3937⟩,⟨(R u18 Z985 18),Z1886,Z3071,Z4018⟩⟩⟩,⟨⟨⟨⟨Z88,Z4043,Z88,Z88⟩,Z1053,(R u98 Z1949 98),Z3222⟩,⟨⟨Z329,(R Z4139 u112 112),Z329,Z329⟩,Z1212,Z2242,Z3591⟩,⟨Z625,Z1407,(R u59 Z2614 59),Z3866⟩,⟨(R u80 Z817 80),(R u34 (R u1 Z1663 1) 34),Z2898,Z3961⟩⟩,⟨⟨⟨Z173,Z4061,Z173,Z173⟩,(R u18 Z1087 18),Z2031,Z3328⟩,⟨⟨(R u80 Z396 80),(R Z4156 u115 115),(R u80 Z396 80),(R u80 Z396 80)⟩,Z1235,Z2304,Z3642⟩,⟨Z650,(R (R Z1495 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z3903⟩,⟨(R u82 Z901 82),(R u98 Z1742 98),Z2958,Z3979⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4083,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1132,(R u107 Z2106 107),Z3445⟩,⟨(R Z455 u75 75),(R u18 Z1293 18),Z2375,Z3733⟩,⟨Z669,Z1516,Z2767,Z3923⟩,⟨Z949,(R u98 Z1837 98),Z3004,(R Z4006 u115 115)⟩⟩,⟨⟨⟨Z276,Z4102,Z276,Z276⟩,(R Z1180 u95 95),(R u98 Z2163 98),Z3498⟩,⟨(R Z536 u43 43),(R u59 Z1350 59),Z2499,Z3806⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1542,Z2801,Z3941⟩,⟨(R u82 Z1008 82),(R Z1899 u103 103),(R u59 Z3080 59),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4030,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1027,(R u34 Z1917 34),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z294 u66 66),Z4128,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1187,(R u107 Z2207 107),Z3524⟩,⟨Z581,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3817⟩,⟨(R u80 Z754 80),Z1551,(R u127 Z2841 127),Z3947⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1064,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z343,Z4145,Z343,Z343⟩,Z1217,(R u107 Z2258 107),Z3613⟩,⟨Z632,Z1447,Z2690,Z3877⟩,⟨(R (R u80 Z828 80) u112 112),(R u98 (R u65 Z1692 65) 98),(R Z2910 u128 128),Z3966⟩⟩,⟨⟨⟨Z186,Z4066,Z186,Z186⟩,(R u82 Z1103 82),(R (R Z2061 u103 103) u112 112),Z3341⟩,⟨⟨(R u1 Z417 1),Z4161,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1265,(R Z2323 u125 125),Z3670⟩,⟨Z656,Z1501,Z2738,Z3911⟩,⟨(R u82 Z909 82),(R Z1770 u43 43),(R (R Z2964 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4091 u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),Z3460⟩,⟨(R Z483 u2 2),(R u18 Z1303 18),(R Z2381 u112 112),Z3756⟩,⟨(R (R Z695 u16 16) u46 46),Z1529,Z2779,Z3930⟩,⟨(R Z967 u115 115),Z1852,Z3017,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,(R u98 Z1936 98),(R (R (R Z3198 u46 46) u61 61) u64 64)⟩,⟨⟨Z308,Z4132,Z308,Z308⟩,Z1192,(R (R u107 (R Z2221 u75 75) 107) u123 123),Z3542⟩,⟨(R (R Z615 u75 75) u92 92),(R (R (R Z1393 u75 75) u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨(R u80 Z805 80),(R (R Z1628 u31 31) u64 64),(R (R Z2880 u55 55) u64 64),Z3953⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4052,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1071,(R u39 Z2013 39),Z3317⟩,⟨⟨(R Z351 u103 103),Z4149,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1224,(R Z2275 u112 112),Z3618⟩,⟨Z638,(R (R Z1470 u31 31) u61 61),(R Z2695 u115 115),Z3895⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1731 98),Z2922,(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4072,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1113 82),Z2083,Z3392⟩,⟨⟨(R u1 Z424 1),Z4165,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1274,(R Z2328 u125 125),Z3686⟩,⟨Z660,Z1507,(R Z2750 u125 125),Z3915⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1810 34),Z2989,Z3991⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4095,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1162,(R u98 Z2145 98),Z3467⟩,⟨(R Z510 u66 66),(R u82 Z1323 82),(R (R (R Z2456 u46 46) u47 47) u64 64),Z3762⟩,⟨Z707,Z1534,Z2787,(R Z3934 u115 115)⟩,⟨(R u18 Z972 18),(R u39 Z1867 39),(R u63 (R u59 Z3029 59) 63),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,(R u98 Z1943 98),(R (R Z3202 u46 46) u61 61)⟩,⟨⟨(R u39 Z318 39),(R Z4136 u112 112),(R u39 Z318 39),(R u39 Z318 39)⟩,Z1202,Z2236,Z3561⟩,⟨Z621,Z1401,(R u59 Z2603 59),Z3848⟩,⟨(R u80 Z811 80),(R u80 Z1646 80),Z2889,Z3958⟩⟩,⟨⟨⟨Z146,Z4058,Z146,Z146⟩,(R u18 Z1077 18),(R u39 Z2020 39),Z3323⟩,⟨⟨(R Z377 u16 16),(R Z4153 u115 115),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1228,(R (R (R Z2299 u46 46) u47 47) u61 61),Z3637⟩,⟨Z646,Z1479,Z2710,Z3900⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1737 98),Z2946,Z3976⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4076,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1120 82),Z2096,Z3424⟩,⟨(R u65 Z449 65),Z1285,Z2364,Z3706⟩,⟨Z666,Z1513,Z2755,Z3919⟩,⟨Z936,(R u98 Z1827 98),Z2997,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z261,Z4099,Z261,Z261⟩,(R Z1176 u95 95),(R u98 Z2157 98),Z3493⟩,⟨Z518,Z1341,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3800⟩,⟨Z722,Z1539,Z2794,Z3938⟩,⟨(R u82 Z997 82),Z1887,(R u59 Z3074 59),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4044 u115 115),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1057,(R u98 Z1950 98),Z3223⟩,⟨⟨Z331,(R Z4140 u112 112),Z331,Z331⟩,Z1213,(R Z2247 u43 43),Z3594⟩,⟨Z626,Z1411,Z2647,Z3868⟩,⟨(R u80 Z820 80),(R u34 (R u1 Z1666 1) 34),Z2904,Z3962⟩⟩,⟨⟨⟨Z176,Z4062,Z176,Z176⟩,(R u18 Z1088 18),Z2053,Z3331⟩,⟨⟨(R u80 Z397 80),(R Z4157 u115 115),(R u80 Z397 80),(R u80 Z397 80)⟩,Z1236,Z2307,Z3644⟩,⟨Z651,(R (R Z1496 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3904⟩,⟨(R u82 Z902 82),(R u98 (R Z1745 u66 66) 98),(R (R Z2959 u123 123) u125 125),Z3980⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4084,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1150 u31 31),Z2109,Z3451⟩,⟨Z459,(R u18 Z1296 18),(R Z2376 u112 112),Z3735⟩,⟨Z670,Z1519,Z2768,Z3924⟩,⟨Z951,(R u98 Z1839 98),Z3010,Z4007⟩⟩,⟨⟨⟨Z282,(R Z4124 u112 112),Z282,Z282⟩,(R Z1181 u95 95),Z2166,Z3500⟩,⟨Z565,(R u59 Z1351 59),(R Z2537 u115 115),Z3808⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1545,Z2802,Z3942⟩,⟨(R u82 Z1009 82),(R Z1900 u103 103),(R u59 Z3081 59),(R Z4025 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4031,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1032,(R u34 Z1918 34),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z299 u66 66),Z4129,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1188,(R (R u107 Z2217 107) u123 123),Z3536⟩,⟨(R Z588 u16 16),(R (R (R (R Z1390 u75 75) u92 92) u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨(R u80 Z759 80),Z1552,(R u127 Z2847 127),Z3948⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4049,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1065,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3229 u128 128)⟩,⟨⟨(R Z348 u103 103),Z4146,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1218,(R u107 Z2259 107),Z3614⟩,⟨Z633,Z1455,Z2691,Z3878⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 (R u65 Z1694 65) 98),(R Z2911 u128 128),Z3967⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4069,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1107 82),(R (R Z2062 u103 103) u112 112),Z3375⟩,⟨⟨(R u1 Z420 1),Z4162,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1268,(R Z2325 u125 125),Z3680⟩,⟨Z657,Z1502,Z2739,(R Z3912 u115 115)⟩,⟨(R u82 Z910 82),(R u107 Z1781 107),Z2965,Z3986⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4092 u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1156,(R u34 Z2131 34),Z3462⟩,⟨Z498,(R u18 Z1306 18),(R u127 (R u107 Z2420 107) 127),Z3758⟩,⟨(R u80 Z698 80),Z1530,Z2781,(R Z3931 u112 112)⟩,⟨(R Z969 u115 115),(R u39 Z1854 39),(R u63 (R u59 Z3019 59) 63),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4035,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,(R u98 Z1937 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u39 Z309 39),(R Z4133 u112 112),(R u39 Z309 39),(R u39 Z309 39)⟩,Z1197,(R (R u107 (R Z2222 u75 75) 107) u123 123),Z3543⟩,⟨Z618,Z1395,(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨(R u80 Z806 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2881 u55 55) u64 64),(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1072,(R u39 Z2016 39),Z3318⟩,⟨⟨(R Z352 u103 103),Z4150,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1225,Z2276,Z3619⟩,⟨Z639,(R (R Z1471 u31 31) u61 61),(R Z2696 u115 115),Z3896⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1732 98),(R u59 Z2926 59),Z3973⟩⟩,⟨⟨⟨Z194,(R Z4073 u115 115),Z194,Z194⟩,(R u82 Z1114 82),(R Z2088 u43 43),Z3397⟩,⟨⟨(R u1 Z426 1),Z4166,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1277,Z2361,Z3688⟩,⟨Z663,Z1509,(R Z2751 u125 125),Z3916⟩,⟨Z917,(R u34 Z1813 34),Z2992,Z3992⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4096,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1167,(R u98 Z2148 98),Z3488⟩,⟨(R Z511 u66 66),(R u82 Z1331 82),(R (R (R Z2457 u16 16) u46 46) u47 47),Z3763⟩,⟨(R u80 Z709 80),Z1535,Z2788,Z3935⟩,⟨(R u18 Z974 18),Z1872,(R u63 (R u59 Z3031 59) 63),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4041 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1051,(R u98 Z1944 98),Z3220⟩,⟨⟨(R u39 Z320 39),(R Z4137 u112 112),(R u39 Z320 39),(R u39 Z320 39)⟩,Z1210,Z2240,Z3582⟩,⟨Z622,Z1404,(R u59 Z2608 59),Z3849⟩,⟨(R u80 Z814 80),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2891,Z3959⟩⟩,⟨⟨⟨Z159,(R Z4059 u115 115),Z159,Z159⟩,(R u18 Z1081 18),(R u39 Z2021 39),Z3325⟩,⟨⟨(R Z378 u16 16),(R Z4154 u115 115),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1229,(R (R (R Z2300 u46 46) u47 47) u61 61),Z3639⟩,⟨Z647,Z1481,(R (R Z2721 u55 55) u61 61),Z3901⟩,⟨(R u18 Z894 18),(R u98 Z1739 98),Z2947,Z3977⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4077,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1121 82),(R u107 Z2102 107),Z3427⟩,⟨(R u65 Z450 65),Z1286,Z2365,Z3725⟩,⟨Z667,Z1514,Z2761,Z3920⟩,⟨Z941,(R u98 Z1828 98),Z2998,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4100,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1177 u95 95),(R u98 Z2158 98),Z3495⟩,⟨Z524,(R u59 Z1345 59),(R (R (R Z2461 u16 16) u46 46) u64 64),Z3801⟩,⟨Z724,Z1540,Z2795,Z3939⟩,⟨(R u82 Z999 82),Z1888,(R u59 Z3075 59),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4045,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1058,Z1955,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z332,(R Z4141 u115 115),Z332,Z332⟩,Z1214,(R u107 Z2252 107),Z3595⟩,⟨Z628,Z1412,Z2652,Z3873⟩,⟨(R (R u80 Z825 80) u112 112),(R u34 (R u1 Z1668 1) 34),(R Z2906 u128 128),Z3963⟩⟩,⟨⟨⟨Z177,Z4063,Z177,Z177⟩,(R u18 Z1089 18),Z2056,Z3335⟩,⟨⟨Z402,Z4158,Z402,Z402⟩,Z1259,Z2309,Z3651⟩,⟨Z652,(R (R Z1497 u95 95) u125 125),Z2727,Z3905⟩,⟨(R u82 Z903 82),Z1746,(R (R Z2960 u123 123) u125 125),Z3982⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4085 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1151 u31 31) u55 55),Z2115,Z3452⟩,⟨Z460,(R u18 Z1297 18),(R Z2377 u112 112),Z3738⟩,⟨Z671,Z1525,Z2773,Z3925⟩,⟨Z960,(R u98 Z1840 98),Z3013,Z4008⟩⟩,⟨⟨⟨Z287,Z4125,Z287,Z287⟩,Z1182,(R u107 Z2197 107),Z3506⟩,⟨Z569,(R u59 Z1357 59),(R Z2538 u115 115),Z3810⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1546,Z2804,Z3944⟩,⟨(R u82 Z1012 82),(R Z1901 u103 103),Z3091,Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
