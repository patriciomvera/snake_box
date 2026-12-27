import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2576210 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 12215148598) (lf 548875) (lf 548875)) (lf 8486322024707362447522) (lf 14564270217) (lf 1958063)) (node (node (lf 3154255887) (lf 136351925076026) (lf 3154255887) (lf 3154255887)) (lf 62125695688749) (lf 6241853525) (lf 942171)) (node (node (lf 14429642887) (lf 133056342933606) (lf 14429642887) (lf 14429642887)) (lf 1499191) (lf 6241869899) (lf 3522871)) (node (lf 53328528777233) (lf 35738221977629) (lf 1612345848116068390) (lf 3449251))) (node (node (node (lf 2617368583) (lf 16107044899) (lf 2617368583) (lf 2617368583)) (lf 12416589993) (lf 14832771277) (lf 7852679219)) (node (node (lf 114908697059469) (lf 737347) (lf 114908697059469) (lf 114908697059469)) (lf 106114751783057) (lf 1540279456911474758) (lf 1958111)) (node (lf 6789122479188201341064) (lf 35737953558581) (lf 139103322218709) (lf 3342667)) (node (lf 88521223381137) (lf 1597507) (lf 66527500755017) (lf 13087408144))) (node (node (node (lf 84122371432583) (lf 11677769774) (lf 84122371432583) (lf 84122371432583)) (lf 11745452171) (lf 7583965257) (lf 139104933028083)) (node (node (lf 14161207443) (lf 123159664394326) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 1777753) (lf 3293453)) (node (lf 85837127663781805736280084) (lf 136902151184567) (lf 53332287299617) (lf 3473761)) (node (lf 1400995) (lf 1876169) (lf 9150634525732254580904) (lf 105563317338136))) (node (node (node (lf 10403045515) (lf 126456051843126) (lf 10403045515) (lf 10403045515)) (lf 1433647) (lf 1080978823225868432) (lf 1693419988130267224)) (node (node (lf 47832447000599) (lf 15033213024) (lf 47832447000599) (lf 47832447000599)) (lf 3825639475) (lf 123709622509721) (lf 3162411)) (node (lf 14966595727) (lf 9150449853405299277976) (lf 1859683) (lf 3244397)) (node (lf 30239724216359) (lf 963880284776317062) (lf 13429788191944442740780) (lf 102265050841116)))) (node (node (node (node (lf 1204359) (lf 12886237248) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 6107521035) (lf 1657386792527921200)) (node (node (lf 9731956871) (lf 117660629778496) (lf 9731956871) (lf 9731956871)) (lf 62126769446959) (lf 7852433429) (lf 8389566573)) (node (node (lf 1253401) (lf 136355548954736) (lf 1253401) (lf 1253401)) (lf 1396146674501730326) (lf 53332555817045) (lf 3375425)) (node (lf 53330676293657) (lf 68723839311901) (lf 128108608413863) (lf 3187075))) (node (node (node (lf 11208302727) (lf 16643981347) (lf 11208302727) (lf 11208302727)) (lf 15637749897) (lf 14832738445) (lf 134706483716307)) (node (node (lf 7674638247921714299016) (lf 827459) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607917) (lf 122610110882003) (lf 3227907)) (node (lf 7969822190145161576584) (lf 66524816023607) (lf 139103322218653) (lf 3490127)) (node (lf 123705863938193) (lf 811075) (lf 136905372803303) (lf 15369109520))) (node (node (node (lf 110511187435657) (lf 133052584837166) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 62128917192781) (lf 139104664576181)) (node (node (lf 15944596496403) (lf 131955757547606) (lf 15944596496403) (lf 15944596496403)) (lf 133602945179827) (lf 66526963769431) (lf 3375385)) (node (lf 121506572230805) (lf 106115288703129) (lf 1585320401054597152) (lf 3162467)) (node (lf 10773348927599370633250) (lf 1026937276964864194) (lf 15906660555) (lf 10201284632))) (node (node (node (lf 13624369291) (lf 138550679928886) (lf 13624369291) (lf 13624369291)) (lf 1360113478899384334) (lf 63228026216531) (lf 136905641238745)) (node (node (lf 100615582834835) (lf 133055940280416) (lf 100615582834835) (lf 100615582834835)) (lf 4094107701) (lf 136904298930389) (lf 3359023)) (node (lf 14966513807) (lf 3959775259) (lf 827491) (lf 3375473)) (node (lf 88859811120682653817520134) (lf 5436416009) (lf 16980484301) (lf 117658213859356)))) (node (node (node (node (lf 1335435) (lf 14362001443) (lf 1335435) (lf 1335435)) (lf 3825606697) (lf 1679437) (lf 132507057856689)) (node (node (lf 11745222791) (lf 15369502784) (lf 11745222791) (lf 11745222791)) (lf 62126769446953) (lf 14295916693) (lf 8389369917)) (node (node (lf 84628054252200188107210772) (lf 138555109113976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107859607) (lf 51133398294557) (lf 3522881)) (node (lf 12953329821) (lf 1441187618913452064) (lf 1071984270166999206) (lf 85771570872336))) (node (node (node (lf 13355835527) (lf 100067235512366) (lf 13355835527) (lf 13355835527)) (lf 102816082665643) (lf 183623811153990) (lf 134156727894226)) (node (node (lf 3422724115) (lf 16107044931) (lf 3422724115) (lf 3422724115)) (lf 132503030800529) (lf 122609976631495) (lf 3350935)) (node (lf 10537361547) (lf 35737953443865) (lf 1008927826794610844) (lf 3424599)) (node (lf 123708011454617) (lf 1859779) (lf 136904835915945) (lf 136349106503696))) (node (node (node (lf 900812294652502150) (lf 105565330604086) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234829) (lf 123709085556881) (lf 139104664330421)) (node (node (lf 99516339658901) (lf 15033172058) (lf 99516339658901) (lf 99516339658901)) (lf 102816619585683) (lf 66526963769429) (lf 3178789)) (node (lf 8117288054694580748428) (lf 136902151184553) (lf 123709890961617) (lf 3359079)) (node (lf 1417385) (lf 6912925767) (lf 130857723248842) (lf 126454038577176))) (node (node (node (lf 42333143965709) (lf 117660227125306) (lf 42333143965709) (lf 42333143965709)) (lf 131403519221903) (lf 118211795902611) (lf 136905574121688)) (node (node (lf 14429659287) (lf 16107044965) (lf 14429659287) (lf 14429659287)) (lf 7852171285) (lf 123709622395033) (lf 3522863)) (node (lf 122056529363086) (lf 12550815898) (lf 1876195) (lf 3506545)) (node (lf 100616656707719) (lf 14027399367) (lf 139104396091565) (lf 126454307012636)))) (node (node (node (node (lf 873787397950750854) (lf 15033172003) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879653543) (lf 14027432139) (lf 1085498367650955440)) (node (node (lf 44532435656719) (lf 136352327729216) (lf 44532435656719) (lf 44532435656719)) (lf 132503030849709) (lf 16443482325) (lf 16980541676)) (node (lf 101715631349911) (lf 101167352135830) (lf 53332555767837) (lf 3293509)) (node (lf 15100813465) (lf 12953518256) (lf 1071983720075411622) (lf 100065222246416))) (node (node (node (lf 7305658333200028598407) (lf 13087653934) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550774955) (lf 1712209) (lf 2007157)) (node (node (lf 10403094675) (lf 16644595832) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 999917878962176150) (lf 3547567)) (node (lf 12550627475) (lf 101717107974297) (lf 15101321431) (lf 3359067)) (node (lf 352291) (lf 1679555) (lf 132506789159081) (lf 10939990040))) (node (node (node (lf 5033517067) (lf 12214550582) (lf 5033517067) (lf 5033517067)) (lf 11879686285) (lf 132505178546321) (lf 9298276040562678857908)) (node (node (lf 1237015) (lf 16107044954) (lf 1237015) (lf 1237015)) (lf 6863008549520194945170) (lf 136903762043093) (lf 3309861)) (node (lf 10805797015) (lf 9150449853405433594024) (lf 1013431976714764448) (lf 3539303)) (node (lf 1876141) (lf 118210990497927) (lf 130857051963562) (lf 138548666662936))) (node (node (node (lf 112711552966797) (lf 15369453626) (lf 112711552966797) (lf 112711552966797)) (lf 1071953480082833550) (lf 1089987672217763986) (lf 1121530463204868280)) (node (node (lf 12282159251) (lf 16644874360) (lf 12282159251) (lf 12282159251)) (lf 12416622741) (lf 8265118743802991411352) (lf 3359031)) (node (lf 18143888220177) (lf 35738222026805) (lf 1892455) (lf 3342709)) (node (lf 127005875364007) (lf 14564335817) (lf 1974511) (lf 138548935098396))))) (node (node (node (node (node (lf 548883) (lf 12482723875) (lf 548883) (lf 548883)) (lf 8486285992611741450374) (lf 15638012041) (lf 16040911023)) (node (node (lf 3154239499) (lf 138550948364346) (lf 3154239499) (lf 3154239499)) (lf 35737416622121) (lf 7852466261) (lf 942139)) (node (node (lf 14429905047) (lf 136354877866086) (lf 14429905047) (lf 14429905047)) (lf 31339772698647) (lf 6107586635) (lf 3211577)) (node (lf 53330676293661) (lf 68723839311925) (lf 1612345298024710182) (lf 3473785))) (node (node (node (lf 2617434119) (lf 16107462768) (lf 2617434119) (lf 2617434119)) (lf 11879653513) (lf 15906513101) (lf 7718330451)) (node (node (lf 114910844559501) (lf 1597530) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607919) (lf 1540279456911474710) (lf 1949918)) (node (lf 7969714099905612644488) (lf 31339772813337) (lf 123709890928797) (lf 3359055)) (node (lf 106113677893785) (lf 581699) (lf 66528037642313) (lf 117657408552976))) (node (node (node (lf 92919001325703) (lf 15369355310) (lf 92919001325703) (lf 92919001325703)) (lf 12550758539) (lf 7584096337) (lf 136905641320661)) (node (node (lf 12013756563) (lf 14362124374) (lf 12013756563) (lf 12013756563)) (lf 32439284424723) (lf 53332287348821) (lf 3457297)) (node (lf 85837127663781805736280076) (lf 101717107875993) (lf 1585320401323098192) (lf 3490145)) (node (lf 1466531) (lf 1745101) (lf 9150666052578913616040) (lf 10201096216))) (node (node (node (lf 11476787339) (lf 131953610063926) (lf 11476787339) (lf 11476787339)) (lf 26941189316623) (lf 1728595) (lf 1693419988130267192)) (node (node (lf 47832446984211) (lf 15369764960) (lf 47832446984211) (lf 47832446984211)) (lf 4094074931) (lf 136903762043081) (lf 3195179)) (node (lf 10403111055) (lf 1531963) (lf 13060808269526108487714) (lf 3309933)) (node (lf 30239724199943) (lf 1035937878814244998) (lf 16980517101) (lf 105563585773596)))) (node (node (node (node (lf 1335431) (lf 548899) (lf 1335431) (lf 1335431)) (lf 3825541159) (lf 12175256454401242972170) (lf 1657386792527724592)) (node (node (lf 96216999387271) (lf 12885639232) (lf 96216999387271) (lf 96216999387271)) (lf 62125695688721) (lf 14564368595) (lf 8389566557)) (node (node (lf 48930482233367) (lf 138554572243056) (lf 48930482233367) (lf 48930482233367)) (lf 1396146124410372118) (lf 53332555817037) (lf 3440961)) (node (lf 53330676293649) (lf 95509714816837451367415836) (lf 131407143526599) (lf 3219847))) (node (node (node (lf 13355786375) (lf 16644333688) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123400) (lf 15906480269) (lf 134706483716275)) (node (node (lf 7674638256168252850316) (lf 1876163) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833297) (lf 119311441748167) (lf 3285391)) (node (lf 7969822190145161560200) (lf 31339772715033) (lf 139103053717661) (lf 3539279)) (node (lf 123708011454621) (lf 1630403) (lf 132506789404873) (lf 126453501706256))) (node (node (node (lf 110512261177481) (lf 136351119769646) (lf 110512261177481) (lf 110512261177481)) (lf 7315267629) (lf 53331750363153) (lf 134706483601589)) (node (node (lf 29139004497941) (lf 133055269191766) (lf 29139004497941) (lf 29139004497941)) (lf 102816485367955) (lf 53332287348761) (lf 3424537)) (node (lf 121506572230797) (lf 136902151184565) (lf 12986944727638820388896) (lf 3228003)) (node (lf 1384611) (lf 1630279) (lf 15906660523) (lf 123155503644696))) (node (node (node (lf 13624500363) (lf 105565599039546) (lf 13624500363) (lf 13624500363)) (lf 1360112928808026126) (lf 50033618214931) (lf 136905641238713)) (node (node (lf 118207768879251) (lf 136354475212896) (lf 118207768879251) (lf 118207768879251)) (lf 7852204085) (lf 123709622493337) (lf 3440943)) (node (lf 87971266216078) (lf 102816351084699) (lf 860261) (lf 3441009)) (node (lf 100617059377319) (lf 7047159881) (lf 16980484269) (lf 10469720092)))) (node (node (node (node (lf 1597579) (lf 14362632278) (lf 1597579) (lf 1597579)) (lf 3825541129) (lf 7315497035) (lf 1085498367919587536)) (node (node (lf 783705509597364358) (lf 126456722931776) (lf 783705509597364358) (lf 783705509597364358)) (lf 62126769446929) (lf 14832836821) (lf 68727329366077)) (node (lf 84628054252200188107210760) (lf 100617327796375) (lf 51133398229021) (lf 3547567)) (node (lf 15100813469) (lf 1441187618913386528) (lf 8781695141208057757862) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 102266258800686) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 183623811153934) (lf 134156727894194)) (node (node (lf 3422740499) (lf 16107724912) (lf 3422740499) (lf 3422740499)) (lf 132504104607889) (lf 118211661586583) (lf 3449251)) (node (lf 12550643867) (lf 66524816023577) (lf 1135030266232471708) (lf 3473751)) (node (lf 123708011454609) (lf 696397) (lf 128108608430249) (lf 138548129792016))) (node (node (node (lf 5033271307) (lf 12214362166) (lf 5033271307) (lf 5033271307)) (lf 11879686315) (lf 132505178579089) (lf 9298276040563618513076)) (node (node (lf 117110136316053) (lf 827482) (lf 117110136316053) (lf 117110136316053)) (lf 133603213631667) (lf 66526963769417) (lf 3195173)) (node (lf 990879889489084564) (lf 136902151184537) (lf 123709890961569) (lf 3424615)) (node (lf 1482921) (lf 5839052807) (lf 130857723248810) (lf 131951596797976))) (node (node (node (lf 9887797121271134789642) (lf 12482986042) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 792729753094504590) (lf 133604958691475) (lf 136905574121656)) (node (node (lf 100615582834823) (lf 16108003440) (lf 100615582834823) (lf 100615582834823)) (lf 12416622771) (lf 136904298930329) (lf 3277107)) (node (lf 122056529330318) (lf 12550750362) (lf 1908965) (lf 3539313)) (node (lf 127005875314855) (lf 14564270279) (lf 132507057627309) (lf 131951865233436)))) (node (node (node (node (lf 1543577607) (lf 15033720928) (lf 1543577607) (lf 1543577607)) (lf 12416524455) (lf 14832738507) (lf 1085497268139327664)) (node (node (lf 82209907429036952849072140) (lf 138551351017536) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751783081) (lf 14832803989) (lf 16980541660)) (node (lf 119307817394327) (lf 101167352037526) (lf 68725987057741) (lf 3342661)) (node (lf 12953329809) (lf 12953518240) (lf 1908841) (lf 102264245534736))) (node (node (node (lf 1122313) (lf 117659421818926) (lf 1122313) (lf 1122313)) (lf 11611234443) (lf 6510223437) (lf 68727597867093)) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (lf 8855301943827497320592) (lf 972895731106496662) (lf 3211529)) (node (lf 12550627467) (lf 136901614297269) (lf 1843423) (lf 3318163)) (node (lf 417827) (lf 1745091) (lf 136904835670185) (lf 95667712540696))) (node (node (node (lf 9597722763) (lf 123157516910646) (lf 9597722763) (lf 9597722763)) (lf 15906250925) (lf 132506252353681) (lf 2039929)) (node (node (lf 30238247673875) (lf 16241279066) (lf 30238247673875) (lf 30238247673875)) (lf 8929043885775664726162) (lf 119311441764505) (lf 3326245)) (node (lf 10805797007) (lf 9150449853405433594008) (lf 1013431976714698912) (lf 3309929)) (node (lf 1876149) (lf 127007083520135) (lf 1941613) (lf 10940022812))) (node (node (node (lf 918828891648401546) (lf 126456320278586) (lf 918828891648401546) (lf 918828891648401546)) (lf 1071952929991475342) (lf 1744981) (lf 1024115)) (node (node (lf 14429642899) (lf 16912449637) (lf 14429642899) (lf 14429642899)) (lf 16443187381) (lf 9150562459341049888920) (lf 3424567)) (node (lf 35736342732825) (lf 35738222026797) (lf 57731273252903) (lf 3252619)) (node (lf 127005338427527) (lf 15638077641) (lf 16175194343) (lf 11677319203))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483584058) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486322021408760414342) (lf 1663051) (lf 1974385)) (node (node (lf 3154239495) (lf 12885450816) (lf 3154239495) (lf 3154239495)) (lf 62125695688745) (lf 7852499029) (lf 745531)) (node (node (lf 118209782145159) (lf 138553901154406) (lf 118209782145159) (lf 118209782145159)) (lf 1396146674501828646) (lf 12765561280206010400794) (lf 3277117)) (node (lf 35736342700049) (lf 35738221912093) (lf 131407277777123) (lf 3506553))) (node (node (node (lf 9597689991) (lf 16241279011) (lf 9597689991) (lf 9597689991)) (lf 15637815465) (lf 14027432077) (lf 7718330419)) (node (node (lf 6493974569610265067656) (lf 15033172035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849681) (lf 1540279456911376406) (lf 3162371)) (node (lf 7969822190145161576596) (lf 35737953558569) (lf 139103322218701) (lf 3440975)) (node (lf 123705863938201) (lf 614467) (lf 66528037642281) (lf 9664413712))) (node (node (node (lf 110511187370119) (lf 126455514972206) (lf 110511187370119) (lf 110511187370119)) (lf 6862972516324592599178) (lf 6510223377) (lf 136905641320629)) (node (node (lf 14161240211) (lf 15369683030) (lf 14161240211) (lf 14161240211)) (lf 92487031319405306755432466) (lf 66526426882133) (lf 3490065)) (node (lf 121506840682651) (lf 136901614297257) (lf 1585320401323098144) (lf 3514795)) (node (lf 1859747) (lf 1876173) (lf 16040960227) (lf 13087473688))) (node (node (node (lf 13624270987) (lf 133053121708086) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417126) (lf 50033618231379) (lf 1693419988130136120)) (node (node (lf 47832446984199) (lf 126458870415456) (lf 47832446984199) (lf 47832446984199)) (lf 3557187605) (lf 119311441666201) (lf 3244331)) (node (lf 14966546583) (lf 4094124075) (lf 16309346531) (lf 3342701)) (node (lf 56628540203047) (lf 1646665) (lf 16175177933) (lf 10469531676)))) (node (node (node (node (lf 1597575) (lf 1335363) (lf 1597575) (lf 1597575)) (lf 2751782921) (lf 13758980235) (lf 1657386792259289136)) (node (node (lf 11745239183) (lf 123158187999296) (lf 11745239183) (lf 11745239183)) (lf 62126769446957) (lf 14832804051) (lf 8389566525)) (node (node (lf 48929945346057) (lf 136355683172466) (lf 48929945346057) (lf 48929945346057)) (lf 101717107957927) (lf 68725987057755) (lf 3473729)) (node (lf 10805813401) (lf 1581121) (lf 131407143526567) (lf 3383707))) (node (node (node (lf 10134610055) (lf 16912449571) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 5436399631) (lf 134706483585203)) (node (node (lf 7674638256168252850312) (lf 15435874371) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751733905) (lf 119311441748119) (lf 3293443)) (node (lf 1269787) (lf 66524279136281) (lf 139103053652125) (lf 3342675)) (node (lf 106113677861009) (lf 1663171) (lf 132506789404841) (lf 131951059927056))) (node (node (node (lf 110512261243017) (lf 138550143057966) (lf 110512261243017) (lf 110512261243017)) (lf 4094009357) (lf 62128917192721) (lf 139104933028053)) (node (node (lf 86321931657363) (lf 136353804124246) (lf 86321931657363) (lf 86321931657363)) (lf 133603213615283) (lf 66526426882121) (lf 3522841)) (node (lf 121506572181645) (lf 136901614280857) (lf 123710025212121) (lf 3309923)) (node (lf 1417379) (lf 5839069255) (lf 16040878251) (lf 10201374744))) (node (node (node (lf 15944059559947) (lf 12482797626) (lf 15944059559947) (lf 15944059559947)) (lf 97318524510375) (lf 102158438020455122562727954) (lf 136905641107641)) (node (node (lf 10268893319) (lf 138553498501216) (lf 10268893319) (lf 10268893319)) (lf 4094074901) (lf 136903762026649) (lf 3457327)) (node (lf 999887088542466190) (lf 102816283967642) (lf 893029) (lf 3457393)) (node (lf 96218610196615) (lf 5973286921) (lf 15906480301) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 737315) (lf 1335443) (lf 1335443)) (lf 7046897705) (lf 7315628109) (lf 1085498367919587504)) (node (node (lf 1187857) (lf 131954281152576) (lf 1187857) (lf 1187857)) (lf 106114751783085) (lf 16443449557) (lf 139104664527069)) (node (lf 101715094462613) (lf 828762948696850582) (lf 68725718605853) (lf 3178821)) (node (lf 10805780625) (lf 1441187618644951072) (lf 1044962122311188646) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 105564793733166) (lf 13355901063) (lf 13355901063)) (lf 11745468587) (lf 183623811121166) (lf 134156727763122)) (node (node (lf 5570224147) (lf 16241942642) (lf 5570224147) (lf 5570224147)) (lf 7084346957107568115856) (lf 999917878962176198) (lf 3482023)) (node (lf 102814874558611) (lf 94300641405253634983526424) (lf 1135030266232406172) (lf 3490135)) (node (lf 8265006124671490523280) (lf 11953940565911115726914) (lf 136905372803273) (lf 85772107743256))) (node (node (node (lf 2885804043) (lf 13087719478) (lf 2885804043) (lf 2885804043)) (lf 11611234445) (lf 132506252353737) (lf 9150688575524852891828)) (node (node (lf 954862087250813074) (lf 1876058) (lf 954862087250813074) (lf 954862087250813074)) (lf 133602945163411) (lf 66526963769369) (lf 3227941)) (node (lf 990879889489084556) (lf 136901614182553) (lf 123709890896033) (lf 3457383)) (node (lf 1876137) (lf 98531217821732469624815622) (lf 130857723052202) (lf 133051108442136))) (node (node (node (lf 86321394720907) (lf 123157785346106) (lf 86321394720907) (lf 86321394720907)) (lf 1071953480082866342) (lf 133605092909203) (lf 136905573990584)) (node (node (lf 118207768879239) (lf 16241279077) (lf 118207768879239) (lf 118207768879239)) (lf 12148170901) (lf 136903761928345) (lf 3309875)) (node (lf 122056126677134) (lf 102816283967642) (lf 1941733) (lf 3178869)) (node (lf 127004935774343) (lf 15638012103) (lf 139104127393965) (lf 133051376877596)))) (node (node (node (node (lf 2617319431) (lf 15435874339) (lf 2617319431) (lf 2617319431)) (lf 11342766217) (lf 15906480331) (lf 1990771)) (node (node (lf 82209907429036952849072136) (lf 14362001475) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524493969) (lf 16443416725) (lf 16980476124)) (node (lf 119309428007063) (lf 100617260679318) (lf 53332555702301) (lf 3211591)) (node (lf 15100813457) (lf 12953452704) (lf 66528037642343) (lf 105562780467216))) (node (node (node (lf 9740205152083120300038) (lf 11677679662) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 102816082649227) (lf 7583965261) (lf 68727597867061)) (node (node (lf 10403111059) (lf 16913031292) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497287824) (lf 999917878962077846) (lf 3260681)) (node (lf 837755303000948874) (lf 106115288719529) (lf 1827031) (lf 3375457)) (node (lf 811043) (lf 1679561) (lf 9150666052579048063176) (lf 100065759117336))) (node (node (node (lf 10403029131) (lf 12214640694) (lf 10403029131) (lf 10403029131)) (lf 15906218125) (lf 1080987069898653896) (lf 66528306077753)) (node (node (lf 30238247673863) (lf 16643981402) (lf 30238247673863) (lf 30238247673863)) (lf 8929061900174174208146) (lf 123709622509769) (lf 3162407)) (node (lf 14966595739) (lf 9150418326558640242840) (lf 1013431976446263456) (lf 3178861)) (node (lf 1026919682631073954) (lf 127008023044231) (lf 68727060930637) (lf 95667980976156))) (node (node (node (lf 918828892453707914) (lf 131953878499386) (lf 918828892453707914) (lf 918828892453707914)) (lf 1450033) (lf 6241820755) (lf 1024091)) (node (node (lf 118209782145171) (lf 16913309820) (lf 118209782145171) (lf 118209782145171)) (lf 16443154581) (lf 9150593986187708924056) (lf 3473719)) (node (lf 53328528777241) (lf 35738222026781) (lf 1612345848116297798) (lf 3375481)) (node (lf 127005875298439) (lf 14027399305) (lf 16175194287) (lf 11678277678))))) (node (node (node (node (node (lf 1138823) (lf 12885426211) (lf 1138823) (lf 1138823)) (lf 8486322024707295297670) (lf 6107537483) (lf 1657386792527921232)) (node (node (lf 9731956875) (lf 13087801408) (lf 9731956875) (lf 9731956875)) (lf 35737416622097) (lf 6241820693) (lf 2072701)) (node (node (lf 7896026202252887867526) (lf 133057014022256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396146674501828630) (lf 1810525) (lf 3350935)) (node (lf 53328528744465) (lf 68723839311917) (lf 131407277777063) (lf 3539321))) (node (node (node (lf 10134560903) (lf 16241680498) (lf 10134560903) (lf 10134560903)) (lf 15637881001) (lf 15906611405) (lf 7718199347)) (node (node (lf 7674566190327676371080) (lf 15033983072) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 1540278906820018198) (lf 3187075)) (node (lf 7969822186296669536392) (lf 35737953558553) (lf 123709890863261) (lf 3457359)) (node (lf 106113677893777) (lf 680003) (lf 108807751488355205353373736) (lf 123154966773776))) (node (node (node (lf 92919001391241) (lf 131953073193006) (lf 92919001391241) (lf 92919001391241)) (lf 4094009387) (lf 7583965201) (lf 139104664576213)) (node (node (lf 14161436819) (lf 126458199326806) (lf 14161436819) (lf 14161436819)) (lf 102816619602099) (lf 53332287348809) (lf 3522833)) (node (lf 86322065875085) (lf 136901614297241) (lf 1585320401323032608) (lf 3539297)) (node (lf 827437) (lf 1876181) (lf 16040960171) (lf 117657945423896))) (node (node (node (lf 11476885643) (lf 136351656640566) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417102) (lf 47834460741651) (lf 1693419987324829752)) (node (node (lf 10268893331) (lf 131956428636256) (lf 10268893331) (lf 10268893331)) (lf 7852171315) (lf 136903762043033) (lf 3326251)) (node (lf 14966546575) (lf 3959840811) (lf 8929260084949279064226) (lf 3285391)) (node (lf 88858040197222780681601030) (lf 4899528713) (lf 16175177901) (lf 13087506460)))) (node (node (node (node (lf 1204363) (lf 1597603) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 112163810721930) (lf 132507057856721)) (node (node (lf 11745222795) (lf 12885729344) (lf 11745222795) (lf 11745222795)) (lf 35737416572945) (lf 16443416787) (lf 8389501021)) (node (node (lf 48932092846089) (lf 138554706460786) (lf 48932092846089) (lf 48932092846089)) (lf 101717107957911) (lf 53332555816989) (lf 3506497)) (node (lf 10805813393) (lf 1441187618913452080) (lf 1071984270166999238) (lf 83572547584016))) (node (node (node (lf 11208351879) (lf 16912769148) (lf 11208351879) (lf 11208351879)) (lf 10994520700901422022666) (lf 5033746447) (lf 133605898215603)) (node (node (lf 7674638256168252833928) (lf 15436636262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607913) (lf 122610110881943) (lf 3326211)) (node (lf 10537361555) (lf 35737953542169) (lf 1135030266232471756) (lf 3359063)) (node (lf 123705863905425) (lf 1728707) (lf 136904835915977) (lf 133050571571216))) (node (node (node (lf 900812294115631238) (lf 102266795671606) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315365933) (lf 132506252353741) (lf 139104933028021)) (node (node (lf 99516339626131) (lf 138552827412566) (lf 99516339626131) (lf 99516339626131)) (lf 133602810945683) (lf 66526426882073) (lf 3522845)) (node (lf 720662262378037388) (lf 106115288604825) (lf 123710025212065) (lf 3342691)) (node (lf 1482915) (lf 6912811079) (lf 15235375275) (lf 15369175064))) (node (node (node (lf 24740957921293) (lf 13087752250) (lf 24740957921293) (lf 24740957921293)) (lf 131403519221927) (lf 133605092925651) (lf 136904835801273)) (node (node (lf 12282175639) (lf 15436914790) (lf 12282175639) (lf 12282175639)) (lf 7852236853) (lf 136904298930377) (lf 3506479)) (node (lf 122056529363094) (lf 12550815914) (lf 958565) (lf 3482023)) (node (lf 127005338443943) (lf 7047028745) (lf 139104396091597) (lf 15369207836)))) (node (node (node (node (lf 1597587) (lf 1335386) (lf 1597587) (lf 1597587)) (lf 7046766601) (lf 7315496973) (lf 1085498367919390896)) (node (node (lf 26940249612303) (lf 133053792796736) (lf 26940249612303) (lf 26940249612303)) (lf 97318524526737) (lf 14564368533) (lf 139104597410012)) (node (lf 119307280507029) (lf 101167352135846) (lf 68725987057749) (lf 3227973)) (node (lf 12953329817) (lf 106115288670369) (lf 1071984270166769830) (lf 95667175669776))) (node (node (node (lf 13356032135) (lf 11677491246) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 183623408467982) (lf 133605831098546)) (node (node (lf 10134659219) (lf 16643981379) (lf 10134659219) (lf 10134659219)) (lf 8855301943827497320616) (lf 8191327264458147414166) (lf 3514795)) (node (lf 102814874558603) (lf 106115288719541) (lf 1135028616360984732) (lf 3539287)) (node (lf 319523) (lf 1646787) (lf 136905372803241) (lf 10200834072))) (node (node (node (lf 5033287691) (lf 117659958689846) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 123709085524113) (lf 9298262528114529304756)) (node (node (lf 954862087519248530) (lf 15435874394) (lf 954862087519248530) (lf 954862087519248530)) (lf 133603213598867) (lf 123709622509781) (lf 3260709)) (node (lf 990879889489035404) (lf 7084382990303170461848) (lf 1013431976714764496) (lf 3506535)) (node (lf 1482925) (lf 127008023060679) (lf 129757540335786) (lf 136349643374616))) (node (node (node (lf 95118293082253) (lf 12483076154) (lf 95118293082253) (lf 95118293082253)) (lf 1071953480082866318) (lf 963886882651390098) (lf 136904768684216)) (node (node (lf 118209782161559) (lf 16242221170) (lf 118209782161559) (lf 118209782161559)) (lf 16443154611) (lf 9150593986187843240136) (lf 3326259)) (node (lf 1318945) (lf 102816283967642) (lf 2007269) (lf 3309941)) (node (lf 100617059360903) (lf 13490512009) (lf 9298240007367613317292) (lf 136349911810076)))) (node (node (node (node (lf 1543626759) (lf 15436374118) (lf 1543626759) (lf 1543626759)) (lf 15637749927) (lf 13758980237) (lf 7852679267)) (node (node (lf 97316511015053) (lf 14362894422) (lf 97316511015053) (lf 97316511015053)) (lf 132503030849705) (lf 1761367) (lf 139104597410012)) (node (lf 119309428007061) (lf 1515577) (lf 68725987057693) (lf 3244363)) (node (lf 15101075617) (lf 106115221553312) (lf 62129454243913) (lf 9664225296))) (node (node (node (lf 9740205152083657170950) (lf 123156980039726) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12550791339) (lf 6510223433) (lf 112434676543674628493180980)) (node (node (lf 12013723795) (lf 14362034262) (lf 12013723795) (lf 12013723795)) (lf 8855301943827363070096) (lf 999917328870719638) (lf 3326217)) (node (lf 1286173) (lf 106115288719513) (lf 1843297) (lf 3440993)) (node (lf 1368227) (lf 1745097) (lf 8855486620552901755048) (lf 102264782405656))) (node (node (node (lf 11476770955) (lf 15369420854) (lf 11476770955) (lf 11476770955)) (lf 1062946280693907596) (lf 1008921229187940496) (lf 66527500640313)) (node (node (lf 47830433718279) (lf 16912449626) (lf 47830433718279) (lf 47830433718279)) (lf 1482805) (lf 136904298930391) (lf 3326247)) (node (lf 14966595735) (lf 9150449853405433495704) (lf 1013430876934635680) (lf 3195245)) (node (lf 1368103) (lf 1035945575462789314) (lf 68727060930605) (lf 100066027552796))) (node (node (node (lf 1171471) (lf 133053390143546) (lf 1171471) (lf 1171471)) (lf 35737416622125) (lf 7852433491) (lf 1024059)) (node (node (lf 12282159239) (lf 131956831289446) (lf 12282159239) (lf 12282159239)) (lf 1098979476296319124) (lf 6241869907) (lf 3506487)) (node (lf 35736342732817) (lf 68723839311931) (lf 1612345848116297766) (lf 3424633)) (node (lf 6715398561535624495238) (lf 15638143177) (lf 1958119) (lf 12214255651))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x244e3d3828b107d 0x20d248ac56d0bc1 0x1e7248bc28b0526 0x245e48b87970512) (w 0x15fa48cc4430861 0xf2248dc1b7037a 0x245c306491d87f2 0x24863c68750923f)) (q (w 0x1e0437549238e12 0x23aa493c753124b 0x1f42494c8e50b3a 0x24b62ce892b89aa) (w 0x1f4a497c78d0e11 0x24c648488e709aa 0x1d5433186b50f05 0x1c4635c87108f07))) (q (q (w 0x24ac4724933872a 0x1e043bf492b9206 0x198c49bc70b126b 0x1daa49dc3951273) (w 0x24fe3bf893d8f02 0x15942c749418c1a 0x251627283c89287 0x1cfa4a3c78d0dd1)) (q (w 0x252e3bf89498f02 0x253e332894d8a92 0x1df24a8c59d0cc1 0x1e3439e49538f1a) (w 0x255e490877c92ab 0x25662ce89510afa 0x256e47f844d0f55 0xc624aec6b50ea9)))) (q (q (q (w 0x1ba24afc31d0436 0x254c37c46e9925e 0x1e0e3c1857e925f 0x1da24a9c21f0b85) (w 0x1dec3b049618f1a 0x25962f086d512c7 0xed42f089630e2d 0x1b163a286c492c7)) (q (w 0x9924b3c23f04f5 0x8b41b9496983ca 0x11344a0895092d7 0x1da24a0c59d0526) (w 0xa241ca496d928e 0x236428787f292df 0x160c0ef831c92e3 0xeb41d885d092e7))) (q (q (w 0x11340c3854892eb 0x25e607a84bc92ef 0x1fa248fc59d123d 0x22fc3e3850f031a) (w 0x15242a384c909aa 0x197c306497b82ee 0x1cf43b483950a92 0xb5c00c465f8e12)) (q (w 0x6740b9497d8386 0x2606081817492ff 0x19624c1c3290609 0x1694304498585f6) (w 0xfe425e4285850a 0x25843a8498787e2 0x9dc03285d49313 0x262e11a82990bce))))) (q (q (q (q (w 0x1a624c6c2f305b1 0x67c0b9498f84ae 0x178c30949918a76 0x265627386769327) (w 0x17424cbc6410c69 0xd240ee49998bc6 0x2676278855c9337 0x624cfc0f102e5)) (q (w 0x1d0a4d0c89f1026 0x269638789a38e8a 0x1dbc39349a78a8e 0x26a622a855c8e4f) (w 0x1bbc394c7450e51 0x26b613484351357 0x1ce24d7c6b30df5 0x26c639e87398f1a))) (q (q (w 0x21cc4d9c67d1105 0x228c40b8018936b 0x21cc09a8137102f 0x26e64d38392936f) (w 0x26ee41788bd0031 0x202644388090031 0x206e40d88a70031 0x201643788050031)) (q (w 0x1c6a4dec12f0262 0x26fe36d83b50d62 0x270629285210791 0x270e34e825b0739) (w 0x25124cdc34f1335 0x7e413a494589b6 0x1bb635a86ec938b 0x1a624e3c70d04d2)))) (q (q (q (w 0x272e2ba89c98aee 0x19924e6c78d0df1 0x273438449cf926e 0x1bfa4e9c30913a3) (w 0x15dc34b46b78d6e 0x1e0439849d58aea 0x27663c6872e93af 0x1ae43b949db8efa)) (q (w 0x200400c49dd8c1a 0x1ae437849df90aa 0x27864eb87248d73 0x23324f1c2950739) (w 0x279644488570652 0x219a4f3c1f90639 0x27a642d88570992 0x7724f5c9d90e79))) (q (q (w 0xca447549ed843e 0x1b4a4f7c85b111a 0x1b4e0e487030f16 0x20bc426829503b9) (w 0x4ec00c470391fa 0xb1435586f293e3 0xa6c42646ab8dae 0x204c0ee47038e06)) (q (w 0x1c541da49f3918a 0x7040e1836e93eb 0x27dc4e5899a93ef 0x23f441781dc9337) (w 0xd241a7899b105f 0x72435886da93ef 0x1b6e030827a8d63 0x5c24fcc72f0949)))))) (q (q (q (q (q (w 0x39c0b749fb811e 0x19d24ffc13913fb 0x14e43514a018c82 0x204c44f89f09407) (w 0xe64129836e9027 0x15dc32289ec93e3 0x27b60df86750cee 0x28161b8806706dd)) (q (w 0x9a4503c9470e79 0x62505c5471413 0x213c42a880113fe 0x28364d283929003) (w 0x283e0df81c30639 0x284609d8139102d 0x5d2509c23f04e9 0x12fa50ac13b011e))) (q (q (w 0x175250bc3ab075e 0xa8c1cc4a19847e 0x25964b281c89437 0x174a50ec6410c65) (w 0x1e343914a1f8aca 0x10d4511c73d1443 0x289e3a98580944b 0x156a514c6410ce1)) (q (w 0x22541e489c1089e 0x28ae44388911136 0x185a359c6b3144d 0x16b42cb4a278bde) (w 0x25743994a2d83de 0x1bee49286fa945f 0xe6a492c2a90739 0x7e413d4a318362)))) (q (q (q (w 0xeac1d885989467 0x28de2ce8580946b 0xdca19ac6d30669 0x1b4e350823d0db6) (w 0x1b6e3fe88390031 0x283e50b8a0f0031 0x2e424d814901ad 0x28ee17a80d69473)) (q (w 0x28f62b885770c61 0x1702101c1bf0405 0x28fe30b861507f6 0x19ca520c2c706dd) (w 0xc62521c5730aee 0x1862522c0e905a2 0x1db2523c3f907fe 0x1a42ea4a498d6a))) (q (q (w 0x20ec264884a9497 0x23b428a88d0949b 0x24fc33345158fda 0xd7c0e9835a949f) (w 0x7440eb835c86b7 0x2946143839486bf 0x294e078818d02dd 0x29560e881d706b1)) (q (w 0x80252bc2210569 0xebc25b4a598436 0x79446b4a5b8756 0xdba52fc85914bb) (w 0x298e1168a618582 0xdc22a5c94b0a95 0x1e243524a6585e6 0x72400286d114cf))))) (q (q (q (q (w 0x29ae2cd866294d3 0x2844536c0890f49 0x29c626a866494df 0xe4a539c49701ad) (w 0x1253ac2670dd2 0x199a352c6a70d4a 0x1f5a353c309125e 0x80253bc3270652)) (q (w 0xabc1cc4201837e 0x20c4194883494f3 0x29f6196866494f7 0x13542a5832d14e1) (w 0x29c60f285828a97 0x159e0e285710acd 0x176253fc6b50df9 0x117a540c06700d2))) (q (q (w 0x2a0e30a861707f6 0x2a1603180650bb1 0xe52543c96d04d1 0x178c2e94a898652) (w 0x25864b087229517 0x1a5a35ac6b50e19 0x12642984a8d8c72 0x2a4611f8276951f)) (q (w 0xe5435ac6b50ed9 0x2a5631c869a9527 0x22e254bc5e30d2d 0x195254cc8870652) (w 0x27441834a9b892a 0x2a7e17b869a953b 0x2a52550c5db1519 0x86413b4aa38a0e)))) (q (q (q (w 0x1d5653f8754954b 0x176c53fc6390d31 0x2aa62ed869c954f 0x99a555c5ab0c25) (w 0x7941824aad92da 0x2ac624c869c955f 0x5ba559c0e10f95 0x10040574ab5833e)) (q (w 0x2ae630c8894956f 0x2aee42382870f59 0x2aea55ec2610512 0x27643b44abb922e) (w 0x2b061968898957f 0x12fa561c7810ea5 0xf22562c033006e 0x8942e04ac78926))) (q (q (w 0xf22564c6130c2e 0x13741e44acb892a 0x64c2ad4acd89ae 0x2b4627783c8959f) (w 0xf22569c1d106c1 0xbec32b4ad5891a 0x199256bc6710cee 0x74415d4ad9899e)) (q (w 0x27343b442bb857a 0x16043aa8308857b 0x19d411385be8eab 0x89433b4adb8ce2) (w 0x2b7e31c866295bb 0x182a570c24104f5 0x27743784aad955a 0xc6410d82028de3))))))) (q (q (q (q (q (q (w 0x30c571c31d13bb 0x62572c0f902de 0xe723dcc7c50f72 0x2b9e0e981d70572) (w 0x29a574c76b0c19 0x21c05582ad00a2 0x14533871495d7 0x26341cd4a67876a)) (q (w 0x12e4246855895db 0x72e0e5801895df 0xd72138c2710739 0x2bc61ce839b0442) (w 0x5c2579c4550791 0x15843194af5810e 0x2be6169831c95ef 0x2bee2ae84210ab1))) (q (q (w 0x2bf61de83c309f6 0xe6a57fc2d306ed 0x26fc0e44b01867a 0x156c1fc8558937f) (w 0x2c1624a86969607 0x2c1e043819d02e1 0x12e0ea804b0791 0x1512584c3f307c1)) (q (w 0xf0c29a4a0d941a 0x11342a445338a66 0x20cc342883c8a6b 0x1dc2586c13b1617) (w 0x2be44184b0f8e8a 0x2c4e16983709623 0x25e258ac0090125 0x12643184979928a)))) (q (q (q (w 0x2c661218372962f 0x2c6e29d819913fd 0x151258ec3d11089 0x138c3384b1f8996) (w 0x89c33a4b218b76 0x27441ca4b238ce2 0x2c9634d884c93a3 0x1884355c6ab0391)) (q (w 0x1a1446c4b2785ce 0x108421480a89653 0x287e2ff8a1e9657 0x18da596c251137d) (w 0x11442ad4b2f85a6 0x10245334b318366 0x15943184b33880e 0x2cde1c48390966b))) (q (q (w 0x2ce617b862d0ca9 0x18624e7c9cf0721 0x27ac2a44b3b8b52 0x68c1cd4b3d894a) (w 0x11ac2328a66967f 0x13c427583c89683 0x2b462748ad09687 0xdba579c44f15e5)) (q (w 0x25343334b4585ee 0x1424a6c59d09aa 0x14605780ab004a 0x5ca552caa504f5) (w 0x2c3c3a14b47832a 0x2d261698632961f 0x151a5a5c4430c15 0x19f441e4b4d8886))))) (q (q (q (q (w 0xbdc1b982d8969f 0x19dc2f5865896a3 0x2d440f9830d03ba 0x1644318863705ee) (w 0x2c241df83f508ee 0x159435085d307c2 0x7742f385c296a3 0x20ca5a9c64b0c86)) (q (w 0x20f45898b558d0a 0x163c2cc821f03fe 0x2d5e2b286a10ffa 0x191c5acc67d1099) (w 0xf5c31883c916b7 0x20f45ab8b510962 0x1ff42ec840d00d2 0x159435088391086))) (q (q (w 0x2c644194b51801e 0x5aa5abc83d0d0a 0x10c25aec087032a 0x1cd25afc5491446) (w 0x2d8618386b78d6e 0x211a5b1c2c1060d 0x1a8421c84470c32 0x2d9e2f1884c96cb)) (q (w 0x179c0ee4b698cfa 0x19d45918adb05e6 0x19cc18f830696d7 0x1bfc3ab857d0b36) (w 0x20c425287350e8a 0x3843dd4b6d8582 0x20ec1e88b6d09da 0x15845b584c109b2)))) (q (q (q (w 0x1ff432186310c6a 0x2dae42288311086 0x15125b3cb67108d 0x181a4a4c7311292) (w 0x2dbe2ce8b6d8886 0x15f433e859d16cd 0x14ec41f4b678eae 0x2c365868b5696e3)) (q (w 0x164257fc24315fd 0xab41cf4b578b5a 0x1d342b1857c96e7 0x18d41698b0a96eb) (w 0x2de6169836e96ef 0x25f431b85cb06ed 0x2132585c8391616 0x18d43238b7b969e))) (q (q (w 0x2c3400c8b0b0186 0x27e2585c7fd1072 0x143459249f98f1a 0x190c5bb8b6a961b) (w 0xb4c2e5836e96d7 0xd0c18d4b77965e 0xcfc1cd4b7d83e2 0x2c362838b0c96ff)) (q (w 0x2d5641e8b7716a9 0x110c2a28b0f0c0d 0x191c4238b0d0b3a 0x176c33e884d0bc6) (w 0x1c6e38d83b496ef 0x7725aacb551061 0x22402080ad0562 0x1eec42387970bce)))))) (q (q (q (q (q (w 0x38421c8443088a 0x1cd43a184a50a86 0x2ddc5b381770e8a 0xb341e888430ffa) (w 0x482586cb5b161a 0x3643cb87bb0082 0x20d4252818b0312 0x5dc3a2839b0e6a)) (q (w 0x263417a8b7716ce 0x18d42b08b0d05b2 0x1ff441e8b5b0c62 0xc0441d83d10012) (w 0x2dc44258a4d16aa 0x21145858b6b0a7a 0x2d5641c840e961b 0x7742fb81f516ad))) (q (q (w 0x2d9e01b859096af 0x2d5c0e88b530b1e 0x1594318864b0c8e 0x1a845858b0d0786) (w 0x1eea325c8430ffa 0x255c3334b0b81ee 0x2114423859d0afa 0x1be64aa86f8961b)) (q (w 0x1a8a5a9c60f0ce1 0x2dc63188b6b8b8a 0x2dde07081891679 0x262630389890af9) (w 0x1cd25c0c59d0886 0x2d6c5b84b838e8a 0x2e16121897c96e3 0x192e41e864b16e1)))) (q (q (q (w 0x12d25b8c1af0ab9 0x24fc3034b8787c6 0x2114423859d12a2 0x1d1c3888b369713) (w 0x1c063898700966f 0x2e2e25a80350971 0x2e2642384431711 0x2e363038b0f0a85)) (q (w 0x3b40b980250245 0x2e1e5c58b86971f 0x5dc13e80ab0f2d 0x19da04bc07f012e) (w 0x17a45ac4b91868a 0x20e432583c91727 0x137c56d464b9086 0x2e5e26f8556972b))) (q (q (w 0xc645ccc0330405 0x74c5cc4b9b862e 0x26225ccc3170632 0x192c41e4b9d8b36) (w 0x2e7e2478ada8c97 0x210c5c983c90916 0x12825d0c64b1072 0x110c1e88607157e)) (q (w 0x11bc41d8a4d157f 0x212c2ce8b930792 0x20e442188471742 0x211432584630bb6) (w 0x2afa5b4cb69107e 0x2e4e4258a4d0b3a 0x10d25d0c3d10941 0x1c942a4860b012e))))) (q (q (q (q (w 0x1e343c0873d0ed2 0x110c250872f0e62 0x19dc2b18b9c812f 0x77439d83550e9a) (w 0x1eec1da86450e32 0x131c26584c315b6 0x2da65b4883c973b 0xf2421384230aad)) (q (w 0x2e962f48b7a9747 0x2e7e1e48ad1173d 0x20e43258b69174a 0x2d4c2ab4ba79086) (w 0xf24568848f091a 0x20e44218ba70bca 0x1c525a9cb690c96 0x1c561da87490f12))) (q (q (w 0x15f4220863b0ac6 0x1df43ab860712a2 0x1cd43c687450ed2 0xf442ce84a10e5e) (w 0x122c24685568883 0x2e9442188390792 0x1c5239ac64b16d2 0x12842038563099a)) (q (w 0x1c8c1e884311312 0x1da43b7878d0e66 0x1cd421c86070eda 0x11ec237883d1076) (w 0x211c2ce8ba50792 0x210c42087fb106e 0x118c2ed861d1072 0x21145a9884b0c96)))) (q (q (q (w 0x1cd62fc86a288f7 0x2e941e4447b88f6 0x192c41c884308de 0x13045ce8a4c8edb) (w 0x10ac22183d1012e 0x20dc20884230bda 0x210c42087fd0ff6 0x192c23185db0c3a)) (q (w 0x1db441d8847108a 0x1c6439d8776812f 0x2e4a5a9c3b50c7e 0xf24245848f15b6) (w 0x210c3b6883b012e 0x192c23185db1072 0x15f204bc847108a 0x24f4303476d8b3a))) (q (q (w 0x1104250843d0e62 0x1e5a220c59d07a2 0x10e45b2855f035e 0x1c8c20284308abf) (w 0x1da42b0878d0bb2 0x1eec2af86071312 0x96c12b8441099e 0x1fec41b86870bee)) (q (w 0x1a842ed88431082 0x167429c883b07a2 0x88418d4441908e 0x16f42208b248abf) (w 0x122c247848d1096 0x210c5d283c9173e 0x192c231861d1072 0x211423d8097107e)))))))) (q (q (q (q (q (q (q (w 0x25c2f18b7a812f 0x11060608318812f 0x164423dc21b0ced 0x9142ec45bd8b62) (w 0x191416486328e63 0xf24246869a927b 0x1a8a592c5e90c82 0x2da604b8b658bfe)) (q (w 0x2d6238bc7170769 0x210c41c864b164a 0xdc1f04b25907a 0x16625acc58f0b22) (w 0x181a4a9c58f12a6 0x1da45ac84430b36 0x2934250872f0f1a 0x20e45b484b11076))) (q (q (w 0x211c32584630bb6 0x17fc59289530796 0x2da642180970aca 0x12c423784ab1745) (w 0x12c632588391086 0x123c246869b16ad 0x74c0e884770786 0x2d641f085c30012)) (q (w 0x192c41c87fd0962 0x15942ff8b2512a6 0x2da441f8843012e 0x2c962d486708963) (w 0x1662398c40f0e61 0x1cc400383e103fe 0x16b40ee82c9059a 0x18cc2ff856516b2)))) (q (q (q (w 0x17941e4846f091e 0x210c3fe84b10bce 0x25c2b2864b1072 0x12c63208698812f) (w 0x192e04b867d109a 0x20f2398c6410d2d 0x137c5c34b698c96 0x2e7633683189727)) (q (w 0x1ab42cf873b16e9 0x11ac00f80051682 0x10d425084a50812 0x1d5c391872f1232) (w 0x1d0c39e87450f1a 0x167e22183d10a86 0x19dc356c21f0b7d 0x1914164863496eb))) (q (q (w 0x12944f58542973f 0x12fc07b84fc93d7 0x1c641da4ba3896a 0x15f439d83cf174b) (w 0x18c40e485610db2 0x18e431d863d0422 0x1dc44a886670c1a 0x1d0c3a287850eae)) (q (w 0x16745c685430bbe 0x158431843cf8886 0xbdc32c463b8c72 0xf3a31ec6310c6e) (w 0x67c57d43cf8a1a 0x2ea62808918974f 0x1e0439e87250a86 0x110c3a887530f1a))))) (q (q (q (q (w 0x2ba61258ae88ea7 0x1d743bf85e10f02 0x18e43c486611712 0x15842b186310e92) (w 0x187442087fb106e 0x211c22188450b3a 0x150c28386968bc3 0x1d4431c878d0e7a)) (q (w 0x21142ce857d12b2 0x2a323aec8470886 0x1df42a189510a0e 0x18ac1b7477f8e7a) (w 0x175c546c69912b3 0x103434288330486 0x12fc07a80eb0032 0x13f42f0875d0796))) (q (q (w 0x1ff441f8b870982 0x20e41e48411012e 0x21345b4884b1086 0x270434e4bab969e) (w 0x20e404b8bab175b 0x2eae5a7884d1086 0x17861e885e10eb9 0x10444228097149a)) (q (w 0x1d76426883b1096 0x2eac3ae8bad107d 0x25c5a7884d107a 0x2da442188390792) (w 0x2eae12589628ebb 0x181c30684d309a2 0x210441b87690efe 0x19823bfc84d0b3a)))) (q (q (q (w 0x18e42a18baf9296 0x167434e86990a0e 0x211c4228443109a 0x103412185d49763) (w 0x12ec07a80eb0032 0x1d342b1857d0796 0x1eec1da87190e76 0x130426a84d309a2)) (q (w 0x20dc34288331762 0x20e442087fd0ff6 0x1e343a8859d0c3a 0x104442384430efe) (w 0x20fc41e867d108a 0xed6350884b0a72 0x21043fd8837079d 0xf3e4258411108a))) (q (q (w 0x29341e785e11099 0x212c4238411108a 0x21321dac3b51076 0x20fc33e83cf975a) (w 0xf245b4875d076a 0x20f404b88431072 0x10362298616876b 0x15f42c1820f0b4d)) (q (w 0x12e407587ba841f 0x10ca25dc4c109aa 0x1a7442645a78a02 0x119459945e18cfa) (w 0x12842d0802308d6 0x1cbc2be85830862 0x1d143c687570e46 0x150c4f587430e7a)))))) (q (q (q (q (q (w 0x10842f0402387a2 0xf2404b864b1592 0xed42fc88431072 0x1a6442643b5907a) (w 0x17e4564464b8cfa 0x1c8e26b8b868e33 0x103a397cb370a89 0x1d0e2e985d100d6)) (q (w 0x1d16422876d108d 0x20d453d83331615 0x199c49b83908ebb 0x191c29086968eff) (w 0x143434b884c8f1b 0x1fec41b80230a0e 0x25543a847fd9082 0x20f45ad864a8ea3))) (q (q (w 0x15721dac097076a 0xdc2325c55b0926 0x141c2a149558266 0x2cde4e086969617) (w 0x2d525adc3d11231 0x20f25aac3c300d6 0x2d541e4841b0bc2 0x17fc2e888391086)) (q (w 0x25c1da8a1f0aca 0x178621c8548876b 0x5ca5aac5a90c25 0x1a845b4c16f00c2) (w 0x2ec64ed84a0975b 0x20e44218b4f079d 0xf2c21a43cf812e 0x2ece1938394969f)))) (q (q (q (w 0x2ed618c8033062d 0x159a5dbc3410ce9 0x2ec51d45678762 0xb760e182dc9477) (w 0x81a0ffc1bf03fd 0xebc23b4207837e 0x19562bb865488ef 0xf7a32bc5770cad)) (q (w 0xeac1f043df8756 0xb6e0e182da87c3 0x91223cc3af08f1 0xeb420742458382) (w 0x8160df8204881f 0x194a1f1c3ab07c5 0x70c16c46538aee 0x26162bb898485b3))) (q (q (w 0x16fa32cc5770cb1 0x15cc2e145bf8ae6 0x17de2ba85f68b87 0x26322e0c5730b81) (w 0xe3455d498d8386 0x29660df8a589577 0x2c2254dc5771535 0x15dc59c4b098756)) (q (w 0x2e9e29d8ba69673 0x18fa5cbc539172d 0xe8c1ea463f8ade 0x102e1d2840a87ab) (w 0xb12117c1b9045d 0x6dc0f342c58376 0x11b61d3846c83cf 0x158a0f4c1b703d1))))) (q (q (q (q (w 0x14ec5834563837a 0x2b860478ae0960f 0x262a5bec0f316f9 0x70c576498b8bfa) (w 0x2ee609d8b1895db 0x2cca593c56f164d 0xe9c5a04b33874a 0x2dde2658b769683)) (q (w 0x8a5abc00b16ad 0x1abc00240238992 0x1635480048d5f 0x722354c6d10391) (w 0x1b5c0e446d18daa 0x72636c81c88dab 0x1b0a365c7810d95 0x1c4c36346c38ede))) (q (q (w 0x1b3638986cc8d8f 0x1d22367c7130d9d 0x1e2436e46d78f12 0x1b763c486e08db3) (w 0x1b8a370c78b0ebd 0x1dec3a546e38f16 0x163bd80048e27 0x1c5a368c77b0da1)) (q (w 0x1d9c35e47178ef6 0x1b563b386d48d7b 0x2e92360c73b0d81 0x1c1c35f473b8e76) (w 0x1b7e38386de8d7f 0x1bda373c7070dcd 0x1c1c35746f78e0e 0x6fe0df80188d5f)))) (q (q (q (w 0x620e7c1cf0031 0x70400c41c5838a 0x70e0e180188383 0x620e6c1cd0031) (w 0x207c00c4707901a 0x1d2e41380188e93 0x623afc8230031 0x20ac00c47678fb6)) (q (w 0x663ca80188edf 0x772005c00b03b9 0x540ee40118022 0x77640781dc802b) (w 0x158e2b483a90ac5 0x7123bdc48f1671 0xe8438341c58762 0x77645581dc8e0f))) (q (q (w 0x1d223c0c60115c1 0x22d43a54749915e 0x1d7e459875e8e97 0x1dba3b3c7e70ecd) (w 0x1e8400c476f9172 0x1e260dd8b268033 0x2d5a3c5c0671495 0x131439d47958aea)) (q (w 0x2ec44a847db899a 0x203e0148202901b 0x70a40fc02f0639 0xe42411c0110016) (w 0x109c30b482786fa 0x240608ae29057 0x2b862f78ac89497 0x18da58bc48d162d))))))) (q (q (q (q (q (q (w 0x254a593c633091e 0x16c0a84b398796 0x7125abc13102e2 0x11da5d2c0ff01f2) (w 0x31c23b4bb18182 0x11440d4855a9777 0x24dc3334bbd8a4e 0x166c5dfc395126f)) (q (w 0x2f0630b861304fa 0x1b6a5e1c5fb0d45 0x2f1600880150016 0x2bda5e3c4470c15) (w 0x3e418c4af78582 0x1b6a5e5c2d51793 0x86418b4bcd87ba 0x2124340883c979f))) (q (q (w 0x2e4a5e9c3cf17a3 0xd445e24b938a72 0x10c25eac8430696 0xe6a5ebc60712c2) (w 0x95c2fb4bd993ee 0x2f764a9884497b7 0x6fa5efc0e10945 0xf345994be1805e)) (q (w 0x2a543324b3387a6 0x5ca54ac9d90efa 0xf445ee4be38112 0x267a5eec8430796) (w 0x3640b94be58332 0xe7c13e860c97cf 0x1df4333831f0cba 0x19763be86610ed2)))) (q (q (q (w 0x1ad61ca86b50c19 0x292a5f4c33d0571 0x45c0a84a4b818e 0x2e406a411782de) (w 0x12fa5f5c15702aa 0x106c2e84bed8062 0x2b2421c87fc97df 0x15842b28629108a)) (q (w 0xed404b884b1086 0x210c5e247fd8bf2 0x2fc60c18a0c978b 0x18a45648421152d) (w 0x1a725f9c5f90aca 0x17fc5ee4bf58a0e 0x12841e888450aca 0x254a5fbc3b508c6))) (q (q (w 0x15942ff8243179a 0x11d404b8843143e 0x19245e24bcd876a 0x2b243098a970b5a) (w 0x174c20c841b0472 0x210c41c87430ba2 0x150a5fcc5f9012e 0x3c425c4bfb9346)) (q (w 0x14b41e44bfd8a7a 0x8444b24bff8a56 0x199c306824b05d6 0x30064a8859d171a) (w 0x1eea582c4931609 0x6241c84c038312 0x12d40608478980b 0xacc1ce4c07897a))))) (q (q (q (q (w 0x302e1eb858e9813 0x184a606c3bd0e85 0x1852607c3f507e2 0x12f2608c61707f6) (w 0x17fc4a14c1381e2 0x30562b285d09287 0x2ce448c4c178bfe 0x17443a18405077a)) (q (w 0x18fa59cc5ff0aca 0x18c260cc66705d6 0x198260dc64708de 0x19243194c199832) (w 0x15c00f86ae983b 0x1cb460fc4350862 0x128425280b508da 0x10c402b840a816b))) (q (q (w 0x107c053446d886a 0x264e2fc89928e5b 0x181c30684151755 0xf5c25a4bab8b3a) (w 0xe444d285449843 0x250c1ff84b49847 0x552612c3b507ae 0x307c3904c2780ea)) (q (w 0x166c4a14c1f88da 0x128430383cb1853 0x1cf43a089d91492 0x16641fa85909857) (w 0x30be2f1869c985b 0x2e62618c443108e 0x2fc25ccc659130a 0x8c4224bf186fa)))) (q (q (q (w 0x1d0c5b285611867 0x17e42f18bf51862 0x1fec41b88411072 0x306261ac3bd107a) (w 0x13fc23285431296 0x2afa232c67d0d02 0x1dd4232880d1542 0x1d4c2be85630dae)) (q (w 0x2d9442283d10b3a 0xed461a88470886 0x19f442686811092 0x1ff45fc4465907a) (w 0x20ec4258c350daf 0x21243428833149a 0x20f433e884d0d02 0x10c428085428ea7))) (q (q (w 0x1ccc4eb87270e7e 0x2d9458e47758942 0x1d4c42384430eea 0x20ec425846508c6) (w 0x30ca232c83d149a 0x1d0c5fa85610aca 0x1fec41b88411072 0x2d423a9c6a1107a)) (q (w 0x2f140fa86db170a 0x18dc61682cd05ae 0xed435088390aca 0x167431d89888ffb) (w 0x1ff44228b8907a2 0x176c2f185eb108e 0xed41de8c310ea6 0x18a46068bf88c77)))))) (q (q (q (q (q (w 0x1d4e41c85e3152e 0x17ac0638c1d0029 0xef41df874308ee 0x15944a18bdd0b66) (w 0x1dd41e583d1108a 0x118c3a988470886 0x20e423286a10c76 0x293441d884b1086)) (q (w 0x1a0442486851066 0x119641e867d109a 0x159459c86950c61 0x167c2038b5a8c77) (w 0x1cf4510863b108a 0x1cd442384430a86 0x20dc42088431072 0x2124526883b0ff6))) (q (q (w 0x20f433e884d0d02 0x1d0a2cfc4650a0e 0x18ee2b28c150836 0x17fc31d85db1855) (w 0x150c3ba83d1108a 0x118c39a88470886 0x293441d88390b3e 0x141c41e86811092)) (q (w 0x18ac34c459f88ca 0x14c43a1813306e2 0x1b5c3fec3bd077e 0x20f429f88390bc6) (w 0x21141ed858e8daf 0x166c2ce8b850b96 0x4cc5c6837306e2 0xefc3fe85310bb6)))) (q (q (q (w 0x1cf44ec8bf7077a 0x1b5c42384430a86 0x1194283859f0d42 0x19f44198849109a) (w 0x293441e86850d02 0x14fc42588391076 0x11961ee84bc87b7 0x30622cfcc0f0969)) (q (w 0x1d943bc89150766 0x92c10882eb0d62 0x24d430689510cce 0x2e343a0873f1492) (w 0x264a108c59d0a86 0x2d8a125c3f907fe 0x92c2cf42eb8e02 0xc1a2cfc5f90bc6))) (q (q (w 0x210410846d7865a 0x211c42284430ff6 0x1ddc49a8c188ecb 0x14245d5873b0ed6) (w 0x1ff62ce82110a16 0x2f5c2b184070e29 0x1c56221859d1702 0x134425a83cb1552)) (q (w 0x211c22187fd0982 0x30941f2859f108a 0x1fec41b8841076a 0x2036424884d107a) (w 0x2ba23a9c5f90ea5 0x1d163a289151586 0x19f442680970d39 0x262641e86811092))))) (q (q (q (q (w 0x293632482cd0c65 0x1d0c2d985eb178a 0x15942ff83d71286 0x304a2d9c3bd1072) (w 0x2afe26a87bb0982 0x18b42eb806906ed 0x176c34b82430c52 0xf2c1ec87150db6)) (q (w 0x21143fe84d1157e 0x110c4c483e50b66 0x203423a8753108e 0x212c3fd88371082) (w 0x2124342883307b6 0x20f433e884d0d02 0xf223a9c3db0a7a 0xed45fc846f17e6))) (q (q (w 0x1ff62f188431072 0x20363a186290d31 0x178c3fe83bd0b3e 0x8423fec8390bf2) (w 0x21045e68845157e 0x141c424884b0ff6 0x4dc1b94989908e 0x1b6c574c243157f)) (q (w 0x12d43dd847512f2 0x211410884c109aa 0xef41df85b30a62 0x210442188391312) (w 0x211c283884b0ff6 0x14fc424884d0ffa 0x1d8c2b187448423 0x104438a873b0e9a)))) (q (q (q (w 0xf242ce84d309a2 0x2f3423788450eca 0x21044218839076a 0x20cc33e884b106e) (w 0x110c34088490d0a 0x11d425d4715908e 0x14c43b28ae90db6 0xef41df85b307b2)) (q (w 0x110c10883cb0e2a 0x14fc42587fd108e 0x19f442686851066 0xf6c41e86811092) (w 0xe52108c7530a0e 0x14f410844bb8e12 0x30c18c421187b6 0x16ce579855a87b7))) (q (q (w 0x17da38ac3d10949 0x1d162ec85d10472 0x15623a9c23906e5 0x1d8e29c85b309ae) (w 0x12f423a83d90db5 0x92c4d447658972 0x1d0c2d585668ff7 0x1d0e2f185f91326)) (q (w 0x20fc5e887fb079d 0xc5a3fecb7b0422 0x29ec0ef884185a6 0x24841ca8581063e) (w 0x5fc3b987690e22 0x1e5c41a891f122e 0x2b7c34c49898b3a 0xae43b585eb126a))))))))) (q (q (q (q (q (q (q (q (w 0x9f418f82210c1a 0x261a53dc39d0736 0x1c4441d83950eba 0x26240bf877307a2) (w 0x29ec41a891f122e 0x250c3cb88450b3a 0x10e41fd845707e2 0xf3c58185290fba)) (q (w 0x37c0f3475d908e 0x160436f829101c2 0x24843a78395094a 0x1df42b1871113b2) (w 0xccc3338b0d0f0e 0x211c422859d02f6 0x3840ef8b1081bf 0x2484252858101b2))) (q (q (w 0xc7c333877d13b2 0xf4406f88350736 0x1eec4a188450b3a 0x13c41f983ff1076) (w 0x1d742ae84c109ba 0x187442586851066 0x2c0c41e85290fba 0x84441f8bd1079e)) (q (w 0x79e3fe884716f6 0x4a409580b701ad 0x37e26780de8dbf 0x84441f853b03cd) (w 0x1d766178b7a83cf 0x1f743dd80df1069 0xf440c98199033e 0x18744258943108a)))) (q (q (q (w 0xfc41fd875d03ce 0x84441f8bd1079e 0x1f76614860c81bf 0x37c3fec53b0aad) (w 0x1b6a06fc211107e 0x1a144198bb90202 0x261c25a84751313 0x14e42ab883d07e2)) (q (w 0x20fc1e780df1076 0x182a06fcbd10422 0x24d452486651542 0xccc1ca870b0e1a) (w 0x1e5c41a8917088e 0x13040bb819d033e 0x2dec0f3875d108e 0x37c27887bb1096))) (q (q (w 0x84441f8bd1079e 0x178c2fc8bc081bf 0x247c2ff88448ebb 0xe543868a490d46) (w 0x1d744238abb088e 0x15542a78177099e 0x6743cb8b7b01be 0x212c0cf88350666)) (q (w 0x20fc0f381990f76 0x3ec4c4475d8422 0x2ee43ae883b0eca 0x154c2a78bd1079e) (w 0x20f4342883303ce 0x37e108883f01be 0x17442ec842717b5 0x846080846483cf))))) (q (q (q (q (w 0xe622a7c3d90979 0xacc30b475d8682 0x163c01b81fe8ecb 0xbcc16e47978b22) (w 0x7f4425c31d0636 0x1fc5a7498981fe 0xf2253dc175097a 0x13641e44aa18b6a)) (q (w 0x16bc6054adf89c6 0x145c2618542961b 0x163c1f98b589623 0x13d427683c8963b) (w 0x2d3e1a9839e9673 0x16a4592849915ad 0x124c210891c95af 0x2c9656a8b86923b))) (q (q (w 0x1a725a8c5e50c25 0xdfc1c84b638bd6 0x86c18881fe9703 0xc4625e85950066) (w 0x1656327833b0ce5 0xb6a5c4c64f0d35 0xdbc5d5c3730186 0x159a5ebc5c7179b)) (q (w 0x1abc3904bdb8bfe 0x2fce19d867497bb 0x19da5fbc2c706e1 0x17e42db86150442) (w 0x300c41a4bf98bc6 0x302e12982b49807 0x20c2606c3bf17a5 0x16ec5e24c0f81c2)))) (q (q (q (w 0x264a2ddc5eb17a6 0x264c4234bd395e6 0x2c2260ac4390886 0x2bcc5a84b09806a) (w 0x2c7425583b496a3 0x250c2b285ff07e6 0x2e743194c199072 0x2fce3228bf2973b)) (q (w 0x1cc2612c5bd0f2d 0x17fc2d780970c76 0x26942a440979072 0x30ae58785469853) (w 0x1522618c0d9097d 0xb3431a4c339346 0x17a434c4c358c8a 0x210c41c8adf186f))) (q (q (w 0x2f445bd80df0c82 0x15844ae857c9087 0x31c25086330e66 0x118c245847707a2) (w 0xffc04b83b5108a 0x20ec32084c10b36 0x1eec1698c0e812f 0x118c1da863509ea)) (q (w 0x1dd441984ff13d6 0x21141e884c10d0a 0x20fc04b8c19182a 0x2f445bd80df0c82) (w 0x25e41e88431076 0x2f145ea834d1805 0x119c5ee840a876b 0x128402b801f0766)))))) (q (q (q (q (q (w 0x276448c8435016a 0x150c4f5873d1442 0x1dc05247758886 0x181c1da8c2a9087) (w 0x20fc25885db0bd6 0x19c42cd86751646 0x25c41f84430c82 0x25e06f8b7b17a2)) (q (w 0x1a621dac5f10d31 0x2f5632088458bc6 0x211c06f8b7b17a2 0x141c34d4097812e) (w 0x2f445bd8641012e 0x2eec319409781be 0xb4c5cd4bbb8c62 0xbcc5b5863297bb))) (q (q (w 0x19c433a86990b76 0x2f441e784ef0c82 0x2dae5bd809701be 0x172c601c2f306dd) (w 0x1a1441986990b76 0x303429c883d1776 0x2dec32086710cea 0x2f4404b83cf09de)) (q (w 0x16fa04bcb6b01be 0x17941e440df844a 0x20ce12b82448b77 0x2dae1df864d15b5) (w 0x185a5bdc5eb0d31 0x2f7a5e8c5e70556 0xd1c6124bdf8996 0xfec3384c0d8cee)))) (q (q (q (w 0x3056587860a981f 0xf2460cc5e90d39 0x92c58284f6984b 0x27642504c2b8bc6) (w 0x252e4a585449873 0x1ac261dc3bf0a61 0xe6a61ec28d0522 0x106c5634c3f8682)) (q (w 0x11d407e84b8958f 0x310e23a84b89883 0x178c1258b050791 0x24ce4998746988b) (w 0x13da623c2210c31 0xe72624c3bd0786 0xb5c1bb4c4b8322 0x2b5620d8ad4989b))) (q (q (w 0x1a842b285a91819 0x181c5878548981b 0x31462648548989f 0x1522629c48b08f1) (w 0xd5433b4baf975e 0x2c3c3064c558b62 0x3166226853518af 0x304a62dc4690945)) (q (w 0x25f41b84c13928a 0x317e07c816e98bb 0x3092630c0e10611 0x193c33a4c639382) (w 0x319e24c83c898cb 0x15742ad84ef1381 0x31ae324869a98d3 0x184a636c6490d31))))) (q (q (q (q (w 0x19da637c3c9084e 0x305429a4c7186a2 0x315c2a44c73889a 0x31de077817298eb) (w 0x254a63cc4430c19 0x3040df4c7b8aca 0x4040ba40c18066 0x31fe11e837298fb)) (q (w 0x2162640c12f13bd 0x138425e4c838cfa 0x1cbe28f872e990b 0x321e1c4851f1419) (w 0x24a644c33310cd 0x8fc1bb4c8b84c2 0x323e5108434991b 0x1762648c0670381))) (q (q (w 0x11142a34c938aca 0x32060988c80992b 0x308a64bc67f109d 0x1412611c4d50666) (w 0xf224d8c5471362 0x2fc264cc5270a46 0x114c5134bf18a1e 0x9fc14181c8944f)) (q (w 0x5400889de9937 0x148434e4c9d90be 0x32760058c9c993f 0x328624a848b0c61) (w 0x9da045c08b04f1 0x8fc1b94ca3854a 0x329e2b28ca0994b 0x11da654c29904ed)))) (q (q (q (w 0x2d445684cab8916 0x7bc2c84cad89d2 0x4cc0c98170995f 0x122c5d84cb18a76) (w 0x32d6166836e9967 0x32de2e9841d081d 0x288c2194cb98bb2 0x327642f8c9c9447)) (q (w 0xab465dc34f073d 0x32fe1a4839a997b 0xdc2660c2a70739 0x16745df4cc385ae) (w 0x255c2c04bbf8512 0x331e2ce8cc58cce 0x812664c25b0d39 0xffc1e44ccb843e))) (q (q (w 0x15942ff8ca7163a 0xb343228632999b 0x5cc01884bc999f 0x334e0cd839e99a3) (w 0xdba66ac1ef04e9 0x327266bc3730186 0x18fa66cc349069e 0x1bd43bb82c50cfe)) (q (w 0x104c30346f585ce 0x1d5c394843d0862 0x23a2209c9210ed2 0x19fc33d887505a6) (w 0x181e0ef8268887b 0xb6a3bbcac30afd 0x30425e4cdb85ee 0x77c35340c1896a))))))) (q (q (q (q (q (q (w 0x33762c785990b36 0x337e05f802d0385 0x33860e88299147d 0x9a2671c7690c19) (w 0xc4c1bb46f18de2 0x274e4e9839499cb 0x206a673cc530979 0x2fc0e14ce98202)) (q (w 0x18c417b82d899d7 0xfcc1f14ced8c6e 0x33c625f84b919df 0x33ce3b589350cc5) (w 0x9ea67ac1f90635 0x274a67bc1c1037e 0x3ec40b49d3864e 0x87c0ff4cf98202))) (q (q (w 0x1f2267dc58f0b32 0x167446e4cfd8312 0xdf40bf839299ff 0xae4110839a9a03) (w 0x34160f282689a07 0x20ce2ec88330ba1 0x165a683c0fb02dd 0x3ec3dc4d0987fe)) (q (w 0xb7418c4d0b8f8e 0x212c10181d30436 0x343e21385309a1b 0x1e6a688c69b0d32) (w 0x290c47c4d138516 0x345e36e86a89a2b 0x99268cc28913a5 0xbdc34c4d1b8d72)))) (q (q (q (w 0x2ece1448bb29a3b 0x29a268fc6e904c9 0xe62690c3a90ad2 0xfd425e4d238552) (w 0x27341824d2587fe 0x2041344d278e12 0x34ae2fc88329a53 0x12fc25c803119dd)) (q (w 0x3434017884a99df 0x171c3bd86989a1b 0x16623bdc37306e2 0x12f2696c02f0062) (w 0x3e44d04d2f87ae 0x3c0834d3181fe 0x34c40ba4d33800e 0xc5c07f8cea9a6b))) (q (q (w 0x7944724d378636 0x34ee31a88e89a73 0x34f607380ed102d 0x16ea69fc5f50d39) (w 0x1bc53445bb948e 0x19045a4406d80da 0x29a62da861280df 0x30dc1d78adf1775)) (q (w 0x30de65086410c62 0x190461b85750d31 0x15cc5bd8822986f 0x19d4591867105e6) (w 0x18c41d780c7186e 0x176261bc6410c66 0x2eea20ec5d3083a 0x32843518d418952))))) (q (q (q (q (w 0x19f444d4d438c62 0x23426a3c88b1a8b 0x10d26a4c8ed0cfa 0x111c3064d4b87a2) (w 0x23626a7c7a71a9b 0x32ca6a8c90b0cfa 0x2ecc3e54d538202 0x137c273885b111a)) (q (w 0x1c243b48c791776 0x354448b8267128e 0x5d4044807f0b36 0x32846a9816f02ee) (w 0x350c35080970c62 0x8fc1b58b850732 0xebc3378c37045a 0x16fc0e982d9044a))) (q (q (w 0x18cc31880c707fe 0x313e2218c4e9a87 0x216a6a9cd511a92 0x111c3d34d399a72) (w 0x110c51185489aab 0xdcc16c4a239a92 0x18cc06385bf03a6 0x72a6abc63107fe)) (q (w 0x12ac0ad80390276 0x32841d78bbb095a 0x18c406381d305b2 0x7944e94d598c66) (w 0x35766508bba9ab7 0x10142eb85db1aa5 0x5cc03f8d511446 0x35646ae84df095a)))) (q (q (q (w 0x1ab42cd84c1186e 0x16fc6ab86a10452 0xffc1e48d43083a 0x15cc31883af1942) (w 0x354e33e89049447 0x9a40f28d5991ae 0x353a6aec7730d72 0x320c4344c7998f2)) (q (w 0x239a6aecd5d1a9f 0x357463c87ad0316 0x1fc0448d471576 0x12b40b980610386) (w 0xebc61b8bbb09be 0x18cc31880c71942 0x166c5118177012e 0x8946ab83990d42))) (q (q (w 0x1074300866f0b7e 0x32841ff83c91a86 0x288e2b98631075e 0x5ca557caaf012d) (w 0x1f244bb816f14de 0x4cc0b74c7982ee 0x143428787f91a87 0x150c2a4817718f2)) (q (w 0x268c6a48d510886 0x31e62608aaf0dfe 0x35626abc67d10d1 0x1a8c3008d4f18f2) (w 0x137c27384ad0952 0x19cc18f898d1776 0x31c1608c371446 0x12a665086330c62)))))) (q (q (q (q (q (w 0x32843188d4116c9 0x88433944a98952 0x12a46a087349447 0x174a254c6311942) (w 0x103a63cc5f90bce 0x10742ec837300d2 0x2c8c17988230472 0x18cc0638675131a)) (q (w 0x12a43388573075e 0xf8467d4d418c62 0x70a6aec40f000e 0x26341b9813b0202) (w 0x31e42ff8adb1a4a 0xbcc411898d0472 0xebc0638b230cea 0x19c42b986330c62))) (q (q (w 0x357e6a086a10952 0x2eea6b0c4430865 0x17fc56d83bf1abe 0x208c11c8c791a82) (w 0x19c44c682f30ae6 0xebc25486751646 0x12a63198631018e 0x2d6c359c6b30e49)) (q (w 0x188c2be498d87a2 0xf444ec89210942 0x1ebc15088968c47 0x44005874a9a83) (w 0x176c5fa4d5f91ee 0xa6c14a8d5e97eb 0xa6c14a88229ac7 0x4400588049acb)))) (q (q (q (w 0x2440b94d6790f2 0x180c1024d6981da 0x9d2139c27704e6 0x4400581c1037e) (w 0x1845f04d6b83ba 0x359a5f0c27704ea 0x4ec1b94d67802a 0x35be66b8be09adb)) (q (w 0xdca6b5c0151ad5 0x35c61188d6f9ade 0x35ce34c84990ca9 0x2c00880151011) (w 0xa645f04d759122 0x3cc18e4d778bfa 0x17f46704d7983ee 0x18cc593898499c3))) (q (q (w 0x35ee0488808930b 0x5d26bec5fd04e9 0x73a6bfc0e70272 0x35ea6c0c08f0122) (w 0x2440e04d7b811e 0x35f42fe82790466 0x13244464d838532 0x361629e853b1112)) (q (w 0x20226c3c94b0cc9 0xf826c4c1390276 0x15942cc4d8b985a 0x224c1e888889b1b) (w 0x36462b285909b1f 0x364e110821b04e9 0x35ce2f58d7316c5 0x15fa6cac19517c5))))) (q (q (q (q (w 0x123423b4d979242 0x14f434d86351b33 0x2ac655886549b37 0x5d26cec0c30639) (w 0xf4461c4d9f8126 0x33862f88ce09873 0x8d46d0c5eb0ba5 0xdca6d2c6011b47)) (q (w 0x2ac43294da78462 0x143428787f88ca7 0x4ec09c881a9563 0x6640b94da990ea) (w 0x179c51f4dab8a76 0x110c2a44dad83b2 0x36c61e1845e9b5f 0x36ce46e84d50f91))) (q (q (w 0x18626dac4471299 0x61c6da4db795e6 0x21d428787e09b73 0x36f651084329b77) (w 0x341a6dfc5e30c29 0x10940ab4dc1825e 0x33c26e1c5270ab6 0x4e46834dc588ea)) (q (w 0x23c00c4d078a7a 0x339a6e3c091011a 0x2a562cac5006e 0x32e26e4c34b06a2) (w 0x2245074dcb8c02 0x3736081853d010e 0x367a6e7c5ff0b2d 0x147c46f4d9f99d6)))) (q (q (q (w 0xdca6e8cab10fd6 0x374e09d817100c6 0x37562ac8afb0a6d 0xdc26ebc2f306d9) (w 0x27e266fc17119be 0x252462d49f987a2 0x37660048d9e98b7 0x294056842500f9)) (q (w 0x337e6e98cde9bb7 0x4826eec0810f31 0x10c539c12914e6 0x8fc6014ddf81da) (w 0x378e11181209bc3 0x5aa6f2c29b03b9 0x1ea6f3c13901ce 0x37a60a781530852))) (q (q (w 0x259a6e5c23f1b95 0x8fc2ec49678c02 0x37b626589ea9bd7 0x37be1de83bf0a6d) (w 0x2c0a28acdd10a29 0x8fc6c94df19bde 0x37d61a8839e9be7 0x37de66180c50c69)) (q (w 0xe6a6fcc23f1af9 0x61c6394de19bc2 0x7ec13c4dfb89aa 0x7b40454dfd9a5a) (w 0x114422b83c88117 0xfec307845c9bff 0xcc13c460f8846 0x33ac3508e01805a)))))))) (q (q (q (q (q (q (q (w 0x14c2701c31b062e 0x12645ff84211382 0x32a63008ca89c0b 0x1ab2703c23518f1) (w 0x1ab6339867507fe 0x195c24a83bf16e9 0x10e42ae46578d5a 0xfa5bac60d02ee)) (q (w 0x36c200ec3ed003a 0x19c1b843ed877e 0x18226d8c2f7168a 0x382e1448e098b3a) (w 0x48a706c62b0acd 0x27842184e0f8092 0x2aa430549e18942 0x15243a08a491c23))) (q (q (w 0x321629c8c849c27 0x14c2555c5fb1555 0x381434e4e158842 0x17ec30a4e058d32) (w 0x17e46084e178b52 0x186c2fd85c09c33 0x193c34c4e1b8c2e 0x24ce49985449c3b)) (q (w 0x155a70fc3510731 0xa1c4d64e2195e6 0xf224d6c3d103ca 0x241f14e2388b2) (w 0x32aa603c479180e 0xffc2e14e2595be 0x250a337c66f044e 0x1642713c3ff07e6)))) (q (q (q (w 0x170c3cb4e298b62 0x38ae2ff81d1046a 0x9a2716c2270635 0x261418c4e2f9356) (w 0x38b671685909c63 0xf22719c565186d 0xd0418b4e358b5e 0x220426787be9c6f)) (q (w 0x219c26787bc9c73 0x1ee4267876e9c77 0x38fe1a086769c7b 0x390626484cf0f95) (w 0x39043eb84cb11d5 0x230426a87c69c87 0x391e19e839e9c8b 0x367607c8d9d18bd))) (q (q (w 0x2bec2ac83fb18cd 0x1602633c53b0aba 0x39144664e4987a2 0x283c4d04e439c86) (w 0x28ce3018a329c8b 0x392e25a83f5170d 0x39363ea84cb11d1 0x9d2727c2950731)) (q (w 0x2fc16e4e5180c6 0x155a729c31b062e 0x18043514e558872 0x394672882789caf) (w 0x39661de8b431351 0x19dc33984950b75 0x89410f82788b77 0x4ec09c8e449cb7))))) (q (q (q (q (w 0x28c272ec1031302 0xb2c1b84e5f86a6 0x8f46754e618272 0x1a8a731c37106e6) (w 0x1a3c3054e658c06 0x288439e87690a86 0x39a634785429ccf 0x102c11786e70e41)) (q (w 0x99c33e867f00b2 0x177c73487470d72 0x8ba2eec60b0bba 0x1c8438b86e7038e) (w 0x16428d840b0e3e 0x19f433f8b110a86 0x1dc435c89a304ce 0xe941e685dd0ee6))) (q (q (w 0x110c7338433086a 0x71e11f8b4480b3 0x3272205c44310c5 0x15722eec2a7055a) (w 0x37fc15c46e7959a 0x60c4dc471795e6 0x3b44ef472186fa 0xf0c27c4b1181ce)) (q (w 0x32ca734c3bd1ccf 0x180450c44ad895a 0x2d562fd8b549433 0x2602659c1031a61) (w 0xcfc66c49818a7a 0x34c60d18cbe99b3 0x2b1a65ec1ad1979 0x83400e4ac7875a)))) (q (q (q (w 0x8361d78ad4803b 0x2f9256ac0ef1621 0x17ec5164b118a7a 0x208e00a8822945b) (w 0x3352310c6210de9 0x3b46ca46f58c06 0x33560ec8ce097cb 0x36fa670c2351951)) (q (w 0x260469a4d958bf2 0x34860de8d209a6b 0x35ca6dfc3af1c49 0x344bc4d7383ae) (w 0x18f651e863c92f3 0x26225b5c3c716d5 0x17e465649898012 0x30366068734995b))) (q (q (w 0x319a609c53d1825 0x290c3564c678ae6 0x321e0c18c868d5b 0x377a6d6c1d11b59) (w 0x1c5754ddf83a6 0x2d462fc8b5095d7 0x29ea3a1c3b70e85 0x1ac2074a7b8a7a)) (q (w 0x208a712c5d10ba6 0xb5c6fb482383ba 0x36b62fc8dac9bef 0x39726efc0091bbd) (w 0x66c5754e5d8a7a 0x18ee2ff863a95d7 0x308a3a1c3bd0e85 0x17fc63d4c238312)))))) (q (q (q (q (q (w 0x20361d7880c98f7 0xf4422280810869 0x39b61af83989cd7 0x18ca6b3c8791acd) (w 0x2fb2737cb270cb2 0x4bc6f44bed805a 0xf82067c00f019e 0x250e4a1856516ce)) (q (w 0x162601b85891995 0x1eca5b3c3370731 0x11143c84de9888a 0x4c00b88089ce3) (w 0x39d620c840e9ce7 0x3892733ce6708bd 0x39e61e28e778aea 0xcdc5e24e7b8ae2))) (q (q (w 0x241014bc5867a 0x15d430a4e7d85ba 0xf444824e7f8ae6 0x3a0e016831a9d03) (w 0x1ab2742c12f18bd 0xb5418e4e8783f2 0x8cc0e64e8981f2 0x39cc16482d51aea)) (q (w 0x39ce743831a8467 0x170a743c17d0fc5 0x2ad2745c591185a 0x16744884ab58a76) (w 0xf6c62f4e8d920a 0x4c40b84e8f81f2 0x3a4e1e88a369d23 0x5ba74acb171775)))) (q (q (q (w 0x1ac1224e9781de 0xe6a74cc5d30ba2 0x24843b64e9b8322 0x2344bf4e9d8ed2) (w 0x174c20e85f692ff 0x24042ce890c9d3f 0x3a8e00a8cf69d43 0x2c00880150edd)) (q (w 0x362c2cc4ea591f2 0xf6e07c83da9b17 0x2684659853d142d 0x67c1cd4ea7801a) (w 0x252e4a586669d53 0x323a755c639129d 0x10ac03e4c8f87a2 0x3abe05e83709d5b))) (q (q (w 0x1852758c0f70631 0x191c70a4eb38b96 0xb4c4c24e158c2e 0x17c432983b49d6b) (w 0x3ae612b836e9d6f 0x210275dc5271599 0x71275ecbdd0432 0x15c40058011002a)) (q (w 0x3b06116836e9d7f 0x6fa761c2c71045 0x111c3d74ec5802a 0x1b5636a87049d8f) (w 0x123e248848f05fd 0xd44382c29b0731 0x38ee71d88569d93 0x35ba765cb450ce9))))) (q (q (q (q (w 0x3052766c23f0c02 0xee43a24ecf889a 0x1b23a2c3b1075a 0x50c0a080c90196) (w 0x17545ed85d680db 0x210401983188197 0x3b0c18c414185a6 0x1c6a0a1c03303e2)) (q (w 0x194c34c4bdb987a 0x8e45bc8d729da3 0x193424986749da7 0x3b5e4d18dae9dab) (w 0x19da741c02f1d05 0x176276cc3fb07f2 0x18045424edb8c02 0x96c2e94edd92ce))) (q (q (w 0xc62770ce9f1dbf 0x7e418b4ee381fa 0xc6c0f98ec29dcb 0x7cc6c54ee78632) (w 0x3bae2ce857e9dd3 0xe7a05ac3d10169 0x3bbe1a78eed8362 0xcb426780e10d4d)) (q (w 0x300c6c98ebe8d4f 0xcec1a28ebe9de3 0x3bd61ab86749de7 0x342e24f81011a15) (w 0x1f3c00880150f71 0xc6a77bc7cf0016 0x335a77cc34303d6 0x2c0e04efb8462)))) (q (q (q (w 0x3afc7374efd802a 0x117a77fc341067a 0x117e30a86190bde 0x9a22f7ce050c2d) (w 0x18443394927924e 0x2a2a780c3990d32 0x54008800b0382 0x15dc3278ebf03ba)) (q (w 0xe641548a791e02 0x1a0c6b34a798bf2 0x3c0e32086729e03 0x1f52782c685117d) (w 0x2342783c7c90d02 0x2a2a784c8e90d02 0x3afc0e08f0b8bf2 0x29e41a5835103ba))) (q (q (w 0x3c344e4800a9e1b 0x178c53c83510696 0x3c344e480109e1b 0x29e41a583510bc6) (w 0x3c344e480149e1b 0x29e41a8834b0bc6 0x1a643358d949393 0x178c4e482a914f2)) (q (w 0x1d560f287548cd7 0x1d9c40d850f102d 0x54005881a9393 0x5f43c74f0d8022) (w 0x17403d4f0f8302 0x6202ec15702a6 0x238c786407b8022 0x3c4650382669e1b))))))) (q (q (q (q (q (q (w 0x10ca6afc0151abd 0x240a4d5c2671356 0xe72789c86703ca 0x2a4c7054f158336) (w 0x187c2bf4a938512 0x18e457b461f8cc6 0x2b0c33189830afe 0x368257bc935135e)) (q (w 0x8e45bc4da18472 0x3c6611682649e2f 0xe4a78dc02d02dd 0x50c18d4f1d8512) (w 0x3c86161830a9e3f 0x3c8e07580f50381 0x3c96476864911d1 0xcc6d88eaf037d))) (q (q (w 0xbdc17d83170632 0x3c9e34288d09b63 0x2344340867d1e49 0x1bde37b87789e4b) (w 0x13cc33a8c670ced 0x15dc2b9867098cf 0x2af448b88949e53 0x3cae11082b6957b)) (q (w 0xe72796c00f05b1 0xc3413a4f2f8542 0xeec31e4f3186de 0x18d2799c3b1075e) (w 0x2a745d94f3585a6 0x2346514f37864e 0x1a1411f88809947 0x26760cc899c9e73)))) (q (q (q (w 0x1d92569c1d715a5 0x2aa3b2c5f90bc6 0x5aa79dc25d04b6 0x260a79ec09101da) (w 0x8fc6b74f3f8e02 0x145e28b873a9e83 0x35a47a1c1311341 0x3d0e7a181709e8b)) (q (w 0x4cc66fccdf02dd 0x3d2634088be9e8f 0x8ba3bccc3d0ef1 0xa744f94c3d80aa) (w 0x30f41344f4b852e 0x146c28b4c3d84ca 0x163c1f88b588a2f 0x99c01081e88a37))) (q (q (w 0xfc41f0402184ca 0x164472d8e8a83d3 0x3d3e09a89a09e9b 0x3d46099819319bd) (w 0x1a4e33186930c11 0x824fec12f13f9 0x151a010c6a90db2 0x1c34524860b0d1e)) (q (w 0x5c2347c70f1346 0x19f445f46d9811a 0x258e20a89629ea7 0x30b42cc8d2d07c1) (w 0x3d5e0988af49eab 0x3d66099819119bd 0x19d27adc5a90ce5 0x7bc7144f5d89e6))))) (q (q (q (q (w 0x27ca714c6010aca 0x37fa7afc29f0532 0x3d862ae85590a46 0x35327b1cbbd1686) (w 0x27f43f44f658526 0x26840c2817f0f8e 0x234048808f0f46 0x4bc0b54f6782ee)) (q (w 0x2c9c23b4f6981ce 0x3d143f44f6b8c6e 0x2f40c2817f0f8e 0x3d9c0bb817302e2) (w 0x3d9e0d1839c9e8b 0x27ca7b6c5fd0d45 0x3d9c698829b052a 0x3d9e1a58e9a9a63))) (q (q (w 0x286a7b7c53b1181 0x269c1ca4f7185e6 0x182c5fa85469ee7 0x1c343878a491346) (w 0x29ae31c8a6a9eeb 0x3dde20183fd0c31 0x332a782cf0510e1 0x1a0c4654ccb805e)) (q (w 0x16d46db4f7990e2 0x3dee34288709b6f 0x3d160c58f6f1e89 0x1a6a7b7c49702ad) (w 0x11343054f7d892a 0x1c8628787209eff 0x15642ad84eb1bfd 0x3e0e320869a9f03)))) (q (q (q (w 0x1a6a518c3491461 0x65c65d4f8585f6 0x3e1e221894c9977 0xf222f7cc110bdd) (w 0x3e2630b8a47084e 0xe6a7c5c4d30a85 0x1fc1344f8d8696 0x34a60f28d289f1f)) (q (w 0x156c2ae852715a1 0x382c15e89829f23 0x3c543d142bd83ca 0x3e4e06382d89c17) (w 0x185a7cace9b0fd1 0x3e227cbc5e30bf2 0x27042ac4f898926 0x3e6e1a98f5c9f33))) (q (q (w 0x17527cec5651b15 0x2a827cfc25304b6 0x17ce30b86190be6 0xc6a229c4531c45) (w 0x380467546078c0e 0x7e467a83171ca2 0x1ab417b86569543 0x388e17d86989c03)) (q (w 0x18d418c848d1761 0x380a5d8c2c90c92 0x30447024e039ca2 0x3e8e2268f749f43) (w 0x280478183ff01bd 0x3e0c1ff8bfe81bf 0x14c27d2ca011e06 0xffc33a4fa797fe)))))) (q (q (q (q (q (w 0x16562ca864f0b7e 0x15947d4c2c91839 0x199c241863e9f57 0x2043d144838cc6) (w 0x16ac22c86189f5b 0x16bc27a86768b57 0x166c7814faf868e 0x16e62dc83c89f63)) (q (w 0x3e027d9cad10ab1 0x16ec30a4f81835e 0x16a41518b9a8b77 0x2041334fb58682) (w 0x3ee644d8fb7850e 0x23727ddc32910c5 0x236a7dec9110cfa 0x243a7dfc67d0cf6))) (q (q (w 0x3f067df88df0d02 0x3f0e488850d11b9 0x2a224e7c68b139d 0x25ac1334a89850e) (w 0x2afa4b5c7470d72 0x6fc18e4abf847a 0x77400a800b0022 0x2d344844fc59d86)) (q (w 0x3f2612b83729f8f 0x3f2e1d183a7094d 0xa3e192828f0729 0x28ea1c5c6d50715) (w 0x1b5633a81270c86 0x17527e6c5650839 0xf4453845ed8bda 0x3f462db85ba9f9f)))) (q (q (q (w 0x3146554fd38562 0x19a401a86d49fab 0x19a631585910b32 0x1b56316862f0951) (w 0x9f41438a91012d 0x151c3a387110726 0x5dc0b087a5088a 0x19f43f58389032a)) (q (w 0x147c3f54a91831a 0x6345488ab19562 0x131c21f8b3c9523 0x3ee404b43cd879a) (w 0x1ae41b9822d047e 0x14543d985470e8e 0x57454881951bd2 0x17b2548c18d02ee))) (q (q (w 0x2a446a34fb98472 0x13242a24a919a92 0x151426487b09faf 0x39c46284c95992a) (w 0x37a46284e718fee 0x3254738851f1222 0x3f461578fd08a3f 0x3f6646b8c0d11b1)) (q (w 0x3f6e22284430f59 0xe647eec25306e5 0x2a460cb8a909fbf 0xdc27f0c43d11d9) (w 0x19f43d24fe3828a 0x3f9e33e87c89fcb 0x19cc24983ff09f1 0xa5c13b4fe98cea))))) (q (q (q (q (w 0x3cda7f6c2311fd7 0x32243de4fef81c2 0x2b043e04c8994ee 0x19f43ec4a7794ee) (w 0x31e27f8c7c91583 0x19ec3ea4c798472 0x7ac13c4ff38fb2 0x4477e4ff5853a)) (q (w 0xd3433a4efd83ba 0x19045dd4ff78c9e 0x3e0c68784b09ff3 0x3fee5918ebe9a1f) (w 0x49a7fec641143a 0x2ba43a54fff81ae 0x2a8c2a250018d02 0x1c3c49a89a30cca))) (q (q (w 0xc7c5284aa38e16 0x40162f18908a007 0x1e9446c84c918e5 0x3f12803c5db11ba) (w 0x1a62804c3430672 0x402418c4db19b62 0x18e42838d86a013 0x403634088e8a017)) (q (w 0x2eae0eb82571755 0x357a709c4431c25 0x3bf42e94d5f91ee 0x2ce2807c6a11d7e) (w 0x2eec1d890118bd2 0xb344118b2309da 0x2362809c5750c82 0x2ab280ac9070d02)))) (q (q (q (w 0x2ab63d288d90102 0x1a0480bc0810f5d 0x40663b986b904ce 0x182c80dc681120d) (w 0x3f6c55e8aad2032 0x176c1b9822d0bc6 0x1a044454aad812e 0x2ab280fc897203b)) (q (w 0x2ab624f8fc92026 0x141c1168f110a8d 0x1d1a810c69d06e6 0x15140ef8d1b9a36) (w 0x2d542608dcf157a 0x17442b38c550b62 0xef4210841b07c2 0x141c24c822d0a62))) (q (q (w 0x1a7434c83731046 0x387404b86a11396 0x12c416d8009093e 0x2ab65568e1d0ea6) (w 0x408e143808114e9 0xdc2812c6810f5d 0x1a845488177155a 0x2ab60ca815d031a)) (q (w 0x403432090130d31 0x1d4c1b888d1093e 0x1a84548815d155a 0x19347d085f2955b) (w 0x3f241b983b504a6 0x247c3d545f38d42 0x9940408f130f5a 0x3f6c55e895304ce)))))))))) (q (q (q (q (q (q (w 0x25f40938e1b0056 0x312421086b91492 0x1d1c3a083bd0772 0x18ac64a8a3b0a62) (w 0x94c11b85070932 0x3b4434e8699045a 0x29547e4837306e2 0x1a840eb81d103b2)) (q (w 0x39c27d0c097093e 0x2a2264acc950a1e 0x1e9426484451852 0x4012614c8dd10b2) (w 0x29241ca860b1f76 0x32543a387410e22 0x178c7ed8abd200e 0x1e62738c0970bb6))) (q (q (w 0x2047ddc7b10652 0x1d1c38883952042 0x3f6c55e8c29192a 0x2d62810ce71012e) (w 0xee42108ac90b5a 0x14c4411862b077a 0x1a6424c82f70caa 0x1a844e583710d3a)) (q (w 0x2d6624f8e712042 0x163c526821f1df9 0xf2c2b285990bb2 0x10d444b8893080a) (w 0x28843408e6b0866 0x325422280810e7a 0x2d64448888b0f3a 0x2d6604b86a11f42)))) (q (q (q (w 0x324c20e8c2d1ab9 0x77c0f288e50aca 0x99c13488e9045a 0x20438489470d02) (w 0x27bc3d38a51050e 0x2d6444688d110b6 0x6340ae815f032a 0x1a84548849f02ee)) (q (w 0x25ba556caad012e 0x2d6614484431eea 0xc5a6aec2891695 0x2c0088e71837e) (w 0x290c0798f1e9f43 0x110c44a4f1f868e 0x2af468d8548a043 0x130427a845f1fb6))) (q (q (w 0x1a8410c821f0cee 0x409e0ef8347012e 0x3f6c55e8d1b0a8d 0x141c29883b90be6) (w 0x3f244c7869d0c9a 0xdcc11690271d86 0x77c1a38a43012e 0xc6418d82d31e12)) (q (w 0x6340ae815f032a 0x1a845488177068e 0x35743af45f3955a 0x2af480390190486) (w 0x3b442ed822d012e 0xefc5238ffe9a37 0x86410f8d1b08be 0x3f244118143043a))))) (q (q (q (q (w 0x1a844e583731da2 0xc6416382d3148a 0x3f24768445f8636 0x272c1b8882305a6) (w 0xf1c29889d49a37 0x1a0444b4fff878a 0x117c169901ea00f 0xce468d445f8632)) (q (w 0xb4c78450198686 0x65480c831908be 0x5dc0c6815d02be 0x17cc55686a11522) (w 0x17ce3a3854888bf 0x2d32548c23906dd 0x2db2556cd5d161e 0x35a587cb4d161e))) (q (q (w 0x2d3280cc0b9093a 0x409e2218c5798ae 0xe2448550298512 0x26944b7502b8fe6) (w 0x3dca816cb4d134b 0x3dce04b8fdb157a 0x208c817cefd06dd 0x26e61c489b8a063)) (q (w 0x169a819cf53119d 0x25ac2a345a78e56 0x5743f488bf0a1e 0x11140408287031a) (w 0x117c0bb88890f46 0x23024b5c53d012e 0x117e22f896b0a7a 0x146628e85190e35)))) (q (q (q (w 0x147613586fb1305 0xe4438d83810d61 0x117e0ca845e8df7 0x282a4b5c5070a8d) (w 0x282e18d850f03be 0x40d63d2867d0f65 0x151a81bd0250f49 0x40222d3c7470b4e)) (q (w 0x402281cc2d31e2e 0xc7c33b503b9d86 0x1a1433f88dea07b 0x21ea820c9b5207f) (w 0x288443f8e6b1c66 0x143c2a3873d0d02 0x11140c687e110e6 0x410e0bb88750f36))) (q (q (w 0x235c2b089211f9d 0x34047198c370e12 0x1a1434187eb11b6 0x1a143d25045850e) (w 0x411604b9045208f 0x1f7c22282870e41 0x63482288590f32 0x3c148209043012e)) (q (w 0x410c793845f012e 0x117c04b90411e0a 0x249e4938580a087 0x38be0f28e2f1a95) (w 0x3f3a822c5ab1285 0x65482150498ac2 0x2204544879aa087 0x32543a387110d0a)))))) (w 0x3c9c43a4c299852 0x5dc0c68c292097 0x1853 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,1188999232510689289),(16,411078048925814595148352666896638757109794),(17,164713781428663573040849659881202540625954),(37,7822338328240803946633),(40,515043509127709532471063355532),(44,309519165554813896897805541390),(46,66498447125093785481150608),(54,25942769225118331704186684376394212782683042488326),(55,9335174031210079281335),(61,564555065922452710034360025104),(69,8781442908838773792903),(75,1425454),(90,465561775529117575924051373723523234676770),(96,67103352950434546278785162),(101,133056746307754),(103,6678496061790232928400),(111,76473745663680668939780273),(139,549711876369395236912143474828),(160,1094477526137757831),(161,68915671629080378624761991),(223,873790146729820294),(224,873792345753075846),(225,873796743799586950),(226,124804368777350),(227,134702725243055),(228,14905419600110310195234),(229,873791246241448070),(230,873793445264703622),(231,873797843311214726),(238,107214464712872),(243,9298240007917235052746),(244,117661771554950),(255,819750800968704134),(256,1035927981531660455),(257,1035923583082487942),(258,1035927981128999046),(259,1035927981531652230),(262,1026942225236975816),(263,7302553858654636807934968194465862),(264,1040453574210543751),(279,1342104577746755594),(281,4929100957977402469016370397888576),(290,837765199746654346),(293,139104395927753),(312,1076466425558990991),(313,55012618834602977764950150),(322,13577348635934796931113),(327,11806208971389213605905),(349,1080969475564880016),(350,299615645646426766220475121711),(354,11289920815357093109778),(364,837769598330101906),(365,1089971177462849682),(366,1089973376486105234),(373,1950157048700657686),(392,4706091024657837519533771406647470),(410,2434136757675242939008448914014232),(429,1116998273120780440),(431,1116994424628682904),(453,2515266397298923014271456770277404),(474,139104597450925),(486,436896997509955606),(487,1094498417932353582),(490,12027736550504451858438),(493,101167351947411),(495,126458200129735),(496,117661167575174),(497,126457260597382),(502,123159598211216),(517,1080963972637270070),(518,8892402629995448893585),(519,13691871370),(521,1616854395612930118),(526,130857051988138),(542,1008906933858443360),(544,950360688727310483),(553,8892357580805304238225),(559,67708074011070052714160281),(562,8523395679932774531207),(566,12323911278598405324870),(571,117661972979858),(572,133055135768722),(573,1121523865060974759),(577,931043344219167655751412285492),(583,959382731456159922),(596,1121530463943147702),(598,14564352151),(600,139104933011692),(605,1855518784363036704),(650,138553498763357),(651,122408351372412926619615298),(652,123314123386407213708361757),(653,71939646596776410226499778),(654,299601136580997818180438376462),(655,871585959133831136440144814112),(665,138553499295900),(666,12987016787981636993041),(677,299616551934913576221182001177),(679,8191327264457543041159),(687,824256049930616982),(689,23757471843),(691,16242229475),(708,128106460790951),(714,626472924366146514227314466984),(719,9335137990867450216649),(723,15938423778882055569422),(725,8892402627246401388689),(729,596756016009306079611418329248),(732,72846377841457033391915177),(733,616566986126446297864182628528),(734,9187550532427432263849),(735,1080992019110232232),(736,1117020816129196200),(737,1117024664621220008),(750,7121262966551994310710),(752,1585381974309797920),(758,1071969424813433002),(759,76473450493255292292710576),(761,1945608371244236832),(763,1135039063399170220),(771,91280688606964826207805454),(775,130307766091985),(783,931039112868091513011654033446),(784,1819518576525467666),(785,15237528576022754820183),(797,1094504467327066306),(798,9298276039463033012434),(799,13724936101522781667380),(805,1013431976244936864),(809,1117027414004564148),(810,1117027414004367540),(811,5111783787408652626005323712725159),(812,1135043461982617780),(814,1020120928945452853645913292880),(815,1020099166546597742856454406176),(820,2776776294316773258251795111304064685933920391),(821,139104932995265),(823,131957033476281),(839,97020909219052508233990176),(841,7627097172625338603273428251639856),(850,14351864145614343323654),(851,4464580488031405129753),(852,14315123789751604543522),(853,2312442300355490579888528234397714),(854,9187577558973266985127),(855,15089733908562725388294),(856,15089887040847405711394),(857,1508763056686546982),(858,34155991687204313848217632),(859,2810167),(860,3547439),(862,3285257),(863,3350793),(864,3318029),(865,3481873),(866,3514641),(867,3547409),(869,3449113),(870,3547417),(871,3547421),(872,14647165183078376472610),(873,1004405532986228875),(874,1121529912039489715),(875,11437526291494759243798),(876,999895335282360465),(877,783706608773414958),(878,3186987),(879,534854176828936409132123234440),(880,3219821),(881,3219755),(883,564568668182809485254904529056),(884,2629935),(886,3481903),(888,34155991687194967395319822),(890,1040428282691272873),(891,3055923),(892,2892087),(893,29231147898225489307122973059942490050185186770973),(896,3547447),(897,9298028306845622304814),(898,106115221545129),(899,80273610948675),(904,3547457),(905,3252579),(906,1540287703315832854),(907,4624946526731039330177480918401192),(908,74962293209726508034818248),(909,15052993570294320398402),(912,29319808793399880902377501),(913,569520428339951009103682797762),(915,3481935),(916,3514703),(918,62871706699349633019265160),(919,37782510927659966457446429),(920,1139547611231781084),(922,1974494),(924,3383643),(925,14942313105852063088706),(929,1139543762806636745),(930,1135039063466205371),(932,1035908187906162790),(933,1089951383434608754),(936,2941281),(937,12550774938),(938,31435871654542306642878486),(942,136902151168176),(943,1080944184179867760),(945,72846193360509896198996128),(946,1139543210836107409),(947,702641815480746012),(950,13208413754460270772294),(951,1116972981198831736),(954,18943791092408440063662364318220435490),(955,1896072624640639014),(956,112736502093620529255030818),(957,9335169525410422022298),(959,36573843362462369485094944),(960,11745411211),(961,36574286156398625823326246),(964,4316799350066922192914),(965,130857722667147),(966,1139544312227045589),(970,5111756551216299013700069774164103),(971,71939646596776408078729384),(988,684627416971264024),(1005,122408203798455938494070850),(1006,111230141562606080072745008),(1021,9335137992517187346592),(1022,123709823844560),(1024,549700389471148537887999868982),(1026,837749804301860922),(1028,864771402066083904),(1030,9335147006864207274188),(1031,1035923583082487945),(1033,7896048721899956518998),(1035,80273610948698),(1037,1008886590141939808),(1039,824256598411174023),(1041,1026919683100868776),(1043,11806208973589243494429),(1045,8892402621749313249456),(1047,1135006073687965820),(1049,8781668103664690380938),(1056,1094477526137757862),(1057,53199119357155448965939336),(1058,16980541681),(1061,8929061901822569136274),(1161,8264925050529462878257),(1162,1639378441399271468),(1163,864786795631353905),(1164,1504264404458881094),(1165,196819561537571),(1166,1026942225639678146),(1167,911181903773496907051444265040),(1168,3383655),(1169,2941249),(1170,132504104575136),(1171,31435871654537908059422734),(1172,9150621011627119288416),(1173,9150621011629736509529),(1174,69518842983037269615321177),(1175,3088695),(1176,9150666047626010296409),(1177,29319845722916825139118112),(1178,3449209),(1179,1445722007819452472),(1180,1445722008624889912),(1181,36574286156377732283760672),(1182,1121529913046130869),(1183,3088753),(1184,299616552525258935523852427281),(1185,8966189604093008986312),(1186,8412692696941886718105),(1187,3383599),(1188,1544788004676763680),(1189,36573843403009611417452576),(1190,299615645461932312132019552281),(1191,36574286124865180886564896),(1192,13872496542763753201752),(1193,614090803816416130059610947782),(1194,12550815901),(1195,3088743),(1196,1103515514603790506),(1197,8855473062466563088465),(1198,3481959),(1199,100617260703894),(1200,3023183),(1201,307042076661126502511570075692),(1202,307042076661049923723839471650),(1203,102816082608270),(1204,11142297321521979711530),(1205,1585388571379499040),(1206,3023151),(1207,11806425149669892284448),(1208,1080949679992873053),(1209,108205613165563492789141574),(1210,15973843139),(1211,12987016787981636935697),(1212,68916963040788673358667911),(1213,12987471686730588627024),(1214,8965991420966902775942),(1215,1013431973694324881),(1216,118209782169742),(1217,11437526296992653131814),(1218,9298276039463032791218),(1219,999917328803635350),(1220,1089998115900416135),(1221,132502896615563),(1222,34155991790804699544371238),(1223,139104596893867),(1224,123708011364494),(1225,139104396050640),(1226,1121523864993988761),(1227,1139547611231568050),(1228,1139543212849643722),(1229,9334921798841869369497),(1230,1013431975909335193),(1231,999917325514907790),(1232,963850593868234838),(1233,3514721),(1234,13023910258534722691104),(1235,1445708812874547232),(1236,8892344075504450085024),(1237,2951812344557387202574),(1238,255041945181136770822800809998),(1239,3449143),(1240,240188176272891670371462545434),(1241,138550948094010),(1242,16912957498),(1243,707150362641645626),(1244,309514329667031956752364208157),(1245,1134987379708313724),(1246,837755852756664378),(1247,2028448957264014187371642338213922),(1248,9335079445721964413122),(1249,1139531664957218976),(1250,8781690611216795689130),(1251,1445681871819423758),(1252,8264843986837359870045),(1253,2072805),(1254,3383607),(1255,309521583258879161472656015392),(1256,1400655221998616608),(1257,19647073926779507122053142),(1258,16980418780),(1259,3449175),(1260,3383639),(1261,3088727),(1262,69519986937908557633470598),(1263,819735405792378934),(1264,3247018815225808371782),(1265,106114617548960),(1266,9150548936445525671993),(1267,1040432131183337622),(1268,9150593984536427307062),(1269,29319845722928921377816598),(1270,9187573042176412975271),(1271,9150593972441799458873),(1272,869297544769192109),(1273,963869287847886934),(1274,14315123807345938333762),(1275,7121285487298574753916),(1276,1860043276859138070),(1277,999895335282360459),(1278,999887088743817363),(1279,999901932352118931),(1280,1139547611231617208),(1281,15973753047),(1282,12550815883),(1283,2892079),(1284,1589797059895279630),(1285,250478231186815917481022404504933477097486),(1286,29319845722916825407553568),(1287,67103315912804819283296390),(1288,102814740168794),(1289,1071959527463968934),(1290,999901933358727307),(1291,122060220686486),(1292,129755929600175),(1293,132504104665263),(1294,1139547611231699122),(1295,133606502359210),(1296,3383631),(1297,1121530463204548777),(1298,194069171585038),(1299,9335137999662871871633),(1300,1139547611231748312),(1301,4564091870279516556214114538356800),(1302,1085494517078286505),(1303,2941271),(1304,123708011618457),(1305,1040432130981970062),(1306,130857387450534),(1307,13208413754460270542886),(1308,121508115734677),(1309,116560246309013),(1310,16309330130),(1311,614091106047893552814687125672),(1312,102816619602090),(1313,16711983288),(1314,842274297670213779),(1315,1085498366644265136),(1316,3481969),(1317,1035943925054292115),(1318,1139544311555645621),(1319,1661894789933236280),(1320,11806208971939372072977),(1321,999917325313589401),(1322,1116998273120780461),(1323,7084382987553988771984),(1324,1035929631336022183),(1325,999917878962053270),(1326,1035877396009836583),(1327,1035927975893524519),(1328,12550750259),(1329,12549775403),(1330,102816753819802),(1331,2028448957264014187361744988487686),(1332,9187564047075276095689),(1333,1693488165703065656),(1334,78624141819920),(1335,842258352066740240),(1336,13208332681418425950255),(1337,455616342022563348727372857480),(1338,19647258394225192691040270),(1339,1116998270905163831),(1340,1139547611097211064),(1341,12323397936965328486480),(1342,13872496542762075086873),(1343,16980476021),(1344,130857051578507),(1345,72846562344933164576014480),(1346,130857051480203),(1347,1661854653933207566),(1348,96718529974000387191210001),(1349,1139543212849643690),(1350,9335147005764091469994),(1351,1103505068840812700),(1352,12550815917),(1353,299615645646426766220542205984),(1354,12655605966224877092920),(1355,139104597450972),(1356,1116999922856960055),(1357,1117027414004408500),(1358,1445686270402904086),(1359,139102986346675),(1360,71939609536631984769859759),(1361,97025631621564175435104288),(1362,1071952929991499918),(1363,16979501165),(1364,16980344941),(1365,1085497268072218825),(1366,34156139337732941200875552),(1367,11437765008663691845682),(1368,1134992876393734237),(1369,8264825944947636494359),(1370,123708011397270),(1371,65591900464948588764602508),(1372,71939646493174924548374592),(1373,1080959577744744497),(1374,8855301942176215605295),(1375,102816082534539),(1376,138548666392600),(1377,3449191),(1378,73148203409419531283742855),(1379,1026942225639629000),(1380,614091106047893552814687387848),(1381,9039931536143424225474),(1382,8412728726839155589314),(1383,1013431976714698909),(1384,9187505493132019597506),(1385,1116998273120706712),(1386,84122774093878),(1387,623997044361412295409798979800),(1388,13872496542762007986201),(1389,75264635363109006095352008),(1390,1121515066820534441),(1391,9187505488733838868674),(1392,5132063720829920483788770644697288),(1393,8486326530506415587462),(1394,69521425806464304645562502),(1395,8855306449626147848336),(1396,12550643851),(1397,62871522186868501603516555),(1398,7121280982050149761170),(1399,68010268680587349425651862),(1400,9150454355355659141272),(1401,8892357587952331268290),(1402,999887088542425227),(1403,8539496118570289373311757392994342),(1404,1094477526070509718),(1405,1013431976446238880),(1406,74961702850856956909060248),(1407,1094477526070411403),(1408,106115154387104),(1409,1013431976714641568),(1410,139104060383445),(1411,123705394077835),(1412,119311374540951),(1413,1585388571379564624),(1414,9187550532427432255689),(1415,4169450606599229636640),(1416,123709487784078),(1417,133603213631642),(1418,783707158931955850),(1419,133605831188693),(1420,12550619275),(1421,123707608735891),(1422,71939646596776410427867330),(1423,12986944727638752886809),(1424,1121530462063894697),(1425,136905573990569),(1426,4665518776601335753301451318296770),(1427,133605831123122),(1428,16107044923),(1429,8154384215269987958920),(1430,18112759891526742782501742838389424141),(1431,1094498968359362743),(1432,8302034753246612430993),(1433,247615514129584100224161562642),(1434,134156727935186),(1435,76473561164708137047490754),(1436,9187505488733100589209),(1437,9187564047074940551344),(1438,29319698144468883111936022),(1439,106115221397657),(1440,2028466291749516060052333485178886),(1441,8412728726838417309849),(1442,134702725243050),(1443,999883239983292558),(1444,1099011914909311159),(1445,1657386792527863856),(1446,1585329197751697440),(1447,1121502421899804825),(1448,72846340947976033335353538),(1449,2515308503280075497729613917339700),(1450,1121528814205984976),(1451,8191345248616529952907),(1452,76468727491670855400153120),(1453,12322934004627232448586),(1454,693638465322098827),(1455,3579064711052293357600),(1456,1544765462205054998),(1457,16980345005),(1458,1892574),(1459,106115154485424),(1460,122056529330315),(1461,9335174029561080512725),(1462,1657386792527921249),(1463,13577348635934797389921),(1464,8302034751047790174353),(1465,869295894494970001),(1466,911191879182720413592772280353),(1467,29319661219450040407744537),(1468,133603213631658),(1469,16980541613),(1470,100616656593031),(1471,106115154313369),(1472,11806479192865622130720),(1473,3514711),(1474,8965991420966903046278),(1475,69521425955105635693035714),(1476,139104932823221),(1477,999917878962176135),(1478,34156139369260889183813712),(1479,8191327234217752035463),(1480,1121523865061089449),(1481,75264118786712700272050370),(1482,616567892894588977933727752392),(1483,1121520017039089872),(1484,623996742240588306150480822446),(1485,8486331036855090659496),(1486,75264598406563314047271062),(1487,1121529911972389045),(1488,1540287703315832914),(1489,5030592245946530158944270576828599),(1490,124806851911818),(1491,123709555318977),(1492,12322934001328429162566),(1493,8929291587603662266541),(1494,131402378166411),(1495,36574286156395326617550880),(1496,76473524203658295884832949),(1497,96718234826095207838384153),(1498,101167352135815),(1499,1121530462130938039),(1500,1532043),(1501,1099011914909532372),(1502,1013431975707648145),(1503,299615645461891771489036132384),(1504,4888650045273050160963861810184224),(1505,16175128798),(1506,7121276478999942758446),(1507,1657386792527462417),(1508,101167352135827),(1509,133603012305043),(1510,1089973926376145066),(1511,828762948696940713),(1512,1085498366040055953),(1513,76473450466229296280797378),(1514,139104933011697),(1515,8929300622291043270836),(1516,7121285480150943867004),(1517,18777373889419200718953653516160606242),(1518,73450729886136926427529384),(1519,12618009843415447429145),(1520,71938244396500788295458962),(1521,999887088273989767),(1522,122056059527303),(1523,122056529264663),(1524,594269556353898501132059508880),(1525,66498742309027761852973196),(1526,999917328870269063),(1527,1071986468854669517),(1528,29319808829428677921341469),(1529,1121529912375042229),(1530,16979435613),(1531,102816619602074),(1532,1139547611097399465),(1533,1932097572630626384),(1534,118761685926041),(1535,9335079443521531822237),(1536,34349391983192909070833691958862412966622522867746),(1537,102816753819818),(1538,11806353092076122865689),(1539,599232500440079158687003467976),(1540,132504104468625),(1541,7084346957107501006992),(1542,75264598474125007253782681),(1543,1121530462131069129),(1544,1085498367919333552),(1545,8412683683694915371161),(1546,1589832798117167152),(1547,133606502359242),(1548,16980345037),(1549,1139544311555875029),(1550,1139544311555596466),(1551,6774547661008049902727911199399954),(1552,8523395679932775022793),(1553,4464548965583463874585),(1554,9335079442972581363906),(1555,8117288054694580723851),(1556,337597330142431778518529086185812800233519),(1557,9335169526510806311126),(1558,1071983720075436198),(1559,16980517084),(1560,999917328870719511),(1561,1932097572362125344),(1562,1121529911972421813),(1563,139104933011682),(1564,1860043276859138130),(1565,1008927826257715356),(1566,91284893901607603404111910),(1567,136902151168160),(1568,8966117537701804040339),(1569,8966117537701803770003),(1570,9335137994166119268546),(1571,8892402627796627038377),(1572,1117015867454570701),(1573,12953452701),(1574,1094477525197996179),(1575,4169450606599229603872),(1576,12987052816778589241376),(1577,133055471313042),(1578,1121523315305160857),(1579,34155991763780352531103776),(1580,34155991763778151360233489),(1581,284755528881373903497283764246),(1582,8965991420965225054342),(1583,999899733328871571),(1584,11437373169657520111641),(1585,9335079445721360433346),(1586,1139547609419415733),(1587,9187491965288492302489),(1588,626472923923402159352547131552),(1589,139104530170037),(1590,139104530301109),(1591,4888650044064862661540323073261762),(1592,1121523865061171369),(1593,34156139337730741036646417),(1594,34155991763778153507848224),(1595,999899733328863374),(1596,132506319282349),(1597,74962367014717751138255046),(1598,999917325112164487),(1599,102816082509963),(1600,819741454247182390),(1601,12214837302),(1602,1013428126947156118),(1603,4612122915974116933661),(1604,1116992773347090489),(1605,648596970684858415),(1606,102816284008602),(1607,1860043276791971854),(1608,873792346357121158),(1609,1094505566838538410),(1610,871584746813756543213958258720),(1611,102266796220470),(1612,8412728729037172129949),(1613,122105197422654854925770786),(1614,819754099772031030),(1615,139104060448981),(1616,133605831155925),(1617,1085498363825438865),(1618,12550791322),(1619,133606166700245),(1620,1085463729074946190),(1621,119311374639250),(1622,75264524646614667106132162),(1623,8781695141208057569449),(1624,123707608768654),(1625,100615448510550),(1626,133603213615274),(1627,1071980969752608906),(1628,130857051701386),(1629,106114684625049),(1630,106114214731921),(1631,106115020095641),(1632,106114483224721),(1633,133603213394067),(1634,36573843430029008950460454),(1635,36574175471422335722389542),(1636,139102986313901),(1637,1049465169229701263),(1638,73450766964290802591301826),(1639,1121529913046163637),(1640,8191327264454791577735),(1641,106115221553297),(1642,9335169526511208620205),(1643,12550750355),(1644,869296444452053046),(1645,1103514961828012178),(1646,4827785482278861670450123736801302),(1647,999905782454812826),(1648,132502896615566),(1649,1855545175863590960),(1650,6899906535768877908119),(1651,73148203409443723760812178),(1652,8265109701964690702432),(1653,873796744135131270),(1654,8966135548799832473746),(1655,8486502191235264069775),(1656,8486502191235264069766),(1657,1661894790738673720),(1658,1040432681274695830),(1659,71938244391981243870298246),(1660,118207634554970),(1661,71939609680754869359984774),(1662,684600475714592801),(1663,1116954837042126938),(1664,11806208973588706598929),(1665,72542670417323005469524112),(1666,11142297321521979711502),(1667,118210050654355),(1668,8781690629910171271334),(1669,968357492902936600),(1670,599232499111764944048062873743),(1671,9335174031209945268380),(1672,1139544861177446556),(1673,6862837375892594237487),(1674,15369437304),(1675,11031603344631304355874),(1676,279794095952418218034696757270),(1677,76473708517959602950963354),(1678,139104060088499),(1679,1445681871819456550),(1680,29922832695026112912244742),(1681,132504104665261),(1682,1049460773398061206),(1683,1445686270402904102),(1684,11142297321521979711505),(1685,8892348568106947690634),(1686,1071983720074961031),(1687,8523395679932774949014),(1688,7896075754493575372886),(1689,963870386017198219),(1690,8191178612130775646294),(1691,873799495061913738),(1692,8486511180284925698087),(1693,9003020029747459407968),(1694,84122774093914),(1695,139102986543277),(1696,8929021365024385925136),(1697,999901932352151702),(1698,138551350747200),(1699,16913006656),(1700,16913268832),(1701,1504258906229702670),(1702,1657386792259026961),(1703,16912924726),(1704,16913399920),(1705,138553900974171),(1706,1008885488952279121),(1707,138550679658550),(1708,16913317990),(1709,255035295166715121084143968278),(1710,13577312604388260847663),(1711,1089970077414260850),(1712,1504264404458881038),(1713,73147133340642768407642226),(1714,564559297937638673671957897362),(1715,837768498281513018),(1716,999895335282352263),(1717,71939498793112749145948328),(1718,12550750347),(1719,8781523980229606236330),(1720,8781523980229606236333),(1721,139104865894573),(1722,864790096045736000),(1723,72844938756707061037490322),(1724,824256600088977543),(1725,864787345521631296),(1726,1085464278964977830),(1727,999901931882307726),(1728,873797845257437327),(1729,8892204438074592379026),(1730,1004408278140788800),(1731,36574286124867380446691360),(1732,864793943195304000),(1733,8781690634858845749382),(1734,1094505566838505638),(1735,1035945574924869696),(1736,1094505566905884838),(1737,1071958427885191337),(1738,139104396050608),(1739,1860043827621675046),(1740,121510397894802),(1741,9335151513211741028498),(1742,999899733731573907),(1743,549704016949678240965426495622),(1744,1139541562776576173),(1745,1139541562776477869),(1746,139103388950701),(1747,102816082665626),(1748,1008891537675518010),(1749,123705327009934),(1750,1117025214175510701),(1751,1585329197751664672),(1752,9335115457474271305909),(1753,1116976276981891161),(1754,299615645461932298936269348881),(1755,5050916750347700484649892280025264),(1756,36574175471427282584936465),(1757,8264979100320718872634),(1758,227054520451086),(1759,9187505488733570433170),(1760,999917325514940563),(1761,8302034744997255028884),(1762,73450730043779953600913542),(1763,96217066496016),(1764,9187505475537685807239),(1765,124257364729994),(1766,968374534997680271),(1767,127558852591782),(1768,138548934877277),(1769,122058341351563),(1770,76170628670472686065156252),(1771,842274847291949210),(1772,549704016949678240965627871370),(1773,435806883542358030672054009992),(1774,819734300642893839),(1775,6789163015433541066887),(1776,869297544567840928),(1777,55617118610871343442477204),(1778,7195099482442733838508),(1779,842261101517365390),(1780,1134986279256858705),(1781,1071980969685639343),(1782,29319845718421472788291606),(1783,138553297805468),(1784,9298172445125053251740),(1785,1071959528067948713),(1786,1121502421899878560),(1787,134156727574675),(1788,1085470326346080422),(1789,36574175493945280184918033),(1790,8781690634856295686279),(1791,8412728724089973784721),(1792,5111783787408652626005323712716967),(1793,589326863472449989976341733542),(1794,9335115476167445512386),(1795,132506319184045),(1796,13577348635934797389872),(1797,963876434941231120),(1798,134705611301043),(1799,65289410570967669760229521),(1800,13577943169909817737264),(1801,76472675166977817615663136),(1802,42041805158762564794876512124622209180),(1803,1121528814205984944),(1804,132506990485680),(1805,74962293209714411527602344),(1806,139104932954293),(1807,136902151110825),(1808,596756016009306079611686912194),(1809,139104060121269),(1810,130857723248844),(1811,133606166700233),(1812,1121529913381609641),(1813,614090803558139179633424572587),(1814,71939609680746622150295702),(1815,31133049948863736691679246),(1816,76171477315281164491440278),(1817,139104933011687),(1818,75264229494205887253414082),(1819,1121502422369714342),(1820,9150422813659485626426),(1821,9150548930945954291766),(1822,74959009283906837427200087),(1823,1121523865061171383),(1824,1008889887535603799),(1825,1117015867252736089),(1826,67102135172563114608607318),(1827,869295345208991904),(1828,1612345848116207654),(1829,70428415494743934782554306),(1830,8929233021562488823895),(1831,106115221545133),(1832,1071953480082833547),(1833,8929061902373466046630),(1834,1013431976714764369),(1835,1818799),(1836,596756016009306069164849627289),(1837,1071984816164249742),(1838,7932942225440269975638),(1839,136904298733721),(1840,12550840467),(1841,7158178969947227742342),(1842,15503966383),(1843,67707852749232456374354064),(1844,1008925627905581208),(1845,12322888965331752443921),(1846,9150454355355390812312),(1847,9298276039463032750258),(1848,58639691477385238230941830),(1849,75264635363083714307678358),(1850,14027415690),(1851,130857253486796),(1852,15973785826),(1853,1949925),(1854,599232499111751435999570624679),(1855,132507124932784),(1856,1135033558256771143),(1857,101167351849095),(1858,999899733328896147),(1859,7084252339176946802713),(1860,133602945056915),(1861,74962256325246109491724454),(1862,9298276032309361516649),(1863,999900284628238483),(1864,999887088743727243),(1865,13208413754460270682150),(1866,1099011914909589718),(1867,999899733328871577),(1868,8781713152855103619244),(1869,12953518237),(1870,13614242124081880907846),(1871,9298240007917234651306),(1872,9150675058121249792105),(1873,39549157744366023161490262293113553030),(1874,1116991675178483832),(1875,878302542450212950),(1876,15101075640),(1877,74051171000359422397972512),(1878,1067447680156934282),(1879,102816283811987),(1880,968375087236792473),(1881,8892402627797902033067),(1882,76171477315281164759933111),(1883,9335169527061702672557),(1884,130304678707373),(1885,68917073748281861346967709),(1886,73450729886136926427553966),(1887,124806650757288),(1888,12550815787),(1889,8412557571359201657000),(1890,564559297457987292910505246854),(1891,1089950282312196177),(1892,136902151102633),(1893,9187451429043555442858),(1894,106665178693807),(1895,13023910282176974159889),(1896,1139547061408858292),(1897,1139547057717436589),(1898,1139547609755197624),(1899,1932106369059192864),(1900,136903225057464),(1901,124258371362986),(1902,1017916331868340363),(1903,1071980968007803050),(1904,9298240007917234692266),(1905,968375087236792467),(1906,1040432681274720431),(1907,69823878640316744065187990),(1908,71939609680763665520074886),(1909,13208413754460270772262),(1910,1013416031379914905),(1911,1013416030842986649),(1912,71939461931154746920763562),(1913,1121521114201645228),(1914,616567892008974100318041473176),(1915,810742502202212376),(1916,824254950418882710),(1917,102816082665619),(1918,1026919682631098536),(1919,623995229164649726271867469996),(1920,837768498281513075),(1921,1139547611231748280),(1922,14362820694),(1923,16241590296),(1924,16242180192),(1925,139104396001450),(1926,1008905284121591904),(1927,684626314707345437),(1928,1589797059895312398),(1929,9150620988537844391975),(1930,12953452689),(1931,133603213631661),(1932,1360181098931675174),(1933,999887088542408839),(1934,11806425149670160719904),(1935,9187320822454532907143),(1936,11437247068317056942099),(1937,7932973744041330139274),(1938,134705208270944),(1939,15033172027),(1940,16711983320),(1941,8855301948225745174700),(1942,837769598330101899),(1943,106114617442449),(1944,71937986182620551457398954),(1945,138555110088899),(1946,1099011913835569335),(1947,279794095952431733781381193750),(1948,1116988926331912283),(1949,8744693534779314937998),(1950,788217906056077447),(1951,15975425339125202829350),(1952,1071963376492871855),(1953,549710060877723473718491005014),(1954,7895994640765840269329),(1955,999905782454812829),(1956,14362239062),(1957,7896017208799139078230),(1958,614090803816416128956676489358),(1959,64684431138816591129526358),(1960,1013431974969696413),(1961,14362320982),(1962,8781690634858845749391),(1963,999887088743751819),(1964,999905782857687197),(1965,1121530463808970936),(1966,1121530462734844057),(1967,8892294512816187367510),(1968,564568668182813981154997411985),(1969,564568668182714883271296229521),(1970,1657386792259166225),(1971,136902151151773),(1972,720662262310920334),(1973,1094498968627724434),(1974,16175055023),(1975,8117544790660069171340),(1976,1085473625216540847),(1977,4868253726445072740202244775280672),(1978,97025631585535377879203872),(1979,1085498365570318473),(1980,133055269781590),(1981,117660227166294),(1982,139102986641621),(1983,13577312604388260708369),(1984,68917073752787108832157841),(1985,139104933011676),(1986,139102986379445),(1987,36574175471427282584993817),(1988,596759038434531075377449156784),(1989,12987052816778924785737),(1990,136902151151776),(1991,1360165705768886310),(1992,616563056637872157411526312093),(1993,950361788171845811),(1994,963876435478102044),(1995,139104395854000),(1996,626466576952155204009168748704),(1997,1121530462734917785),(1998,8966189603542111928454),(1999,130855441146029),(2000,4624869765985163605556354891448466),(2001,97025631585535375731589137),(2002,76473745663674069454094493),(2003,626466576915257210063367504066),(2004,1139544311555612853),(2005,1139544311891157173),(2006,963849490866233359),(2007,1121523314298642585),(2008,1139547611231354985),(2009,616563056637872164009267445920),(2010,616566985941803192001534238888),(2011,1360122824748253201),(2012,1071969424813547693),(2013,9150404794861318774800),(2014,16913465464),(2015,1982589),(2016,2064626),(2017,1135043453593067613),(2018,68915671624575129729958038),(2019,106394622792077815088644128),(2020,130304678666394),(2021,188022327369750),(2022,1094505566838562986),(2023,13208332681419566800943),(2024,616566986126428264773908365481),(2025,616566986126428264773304262801),(2026,119311374639259),(2027,12987052816778924843040),(2028,616567589777438115919972581466),(2029,131951059804241),(2030,102816216883354),(2031,869297544769151130),(2032,1135030263682064480),(2033,995398333932773533),(2034,9664700432),(2035,10201571352),(2036,75264635291046463315312792),(2037,8781438404139701903502),(2038,8781492448434943303822),(2039,279800745413397015364444094489),(2040,16912678936),(2041,138554706690072),(2042,8781474434036165386382),(2043,1139547609419391129),(2044,9335174031210079502548),(2045,9187577551825501847724),(2046,76473745663667471444754604),(2047,139103590678684),(2048,8929066391127203037275),(2049,11806749408842458857489),(2050,1139547061072363632),(2051,133053792608320),(2052,68915671624574030218207382),(2053,74054860457265503704383520),(2054,133055940132955),(2055,8707890146113576337576),(2056,76473745636652473233457305),(2057,5132066197314424998788351638470809),(2058,16242311280),(2059,1089950282311655439),(2060,1103480875222524053),(2061,133057014005851),(2062,12885844032),(2063,16241918016),(2064,1080969470195408960),(2065,2398346971401226027025),(2066,133050571382800),(2067,4169432588352093552672),(2068,34155991763780351524462624),(2069,9298239962829606625341),(2070,34155733486830477442932768),(2071,8412557569709867106472),(2072,1026923531458674856),(2073,16913186902),(2074,16912613392),(2075,16241524752),(2076,8966144543354501931158),(2077,68915671624570731414888598),(2078,136904768684089),(2079,2064443),(2080,2064570),(2081,41376765180742666655304419306336624705),(2082,601711705655021736216002691217),(2083,9664159760),(2084,13208891130522139811887),(2085,15033909344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576210,get4 s2576210 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576210 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1c3ef8bf110b1 0x213c3cc89e9031a 0x3c1404b8c2910b6 0x30a60ca904308be) (w 0x410e43586851115 0x410a826ca211cd5 0x21ca614c45f1852 0x6340af87e11416)) (q (w 0x11140408a0b82ee 0xd1c04b879b050e 0xcd2827c45f1852 0x9a41c083850416) (w 0x1bbc3878393072a 0x413e0ca904e866b 0x3e9427683b11775 0x41465218a010c82))) (q (q (w 0x280419a84c11865 0x236c14384450102 0x1fac46988150f4a 0x4243428683031a) (w 0x40fc32d830102ee 0x25c614904f068e 0xcd622f904b032a 0x2fc2827c1f31ca5)) (q (w 0x15ac33050538992 0x1c4480150558ade 0x111404087471416 0x21cc3cd8c95050e) (w 0x282e0bb818d032a 0x1ec43c890530f49 0x237439087f6992b 0x1c4468087eaa007)))) (q (q (q (w 0x400c4bd87470d0a 0x282c0c68c95088a 0x25c7828c29066a 0x411a4bdc19508be) (w 0x282c4bd8287032a 0x30a422f8f05012e 0x410c22f904b066a 0x208c7fe433588be)) (q (w 0x25ee18f831a88bf 0x282e134839503be 0x19da19ac53d0669 0x28140e24c298b52) (w 0x325616981411ed6 0x34061b78eb91df9 0x272c6808bab1045 0xec41d5858e9757))) (q (q (w 0x3e5c155900e8b1f 0x8e45e64d018bc6 0x3fdc7198bab201e 0x343a5d5c9cb18aa) (w 0x273a62aca0109da 0x7147b546918d22 0x2e6a4e7c2d30282 0x4dc7a74eb99d86)) (q (w 0x3ff603b81549e9f 0x22fc801c6811195 0xe444b7902aa01f 0x48424b8a3aa057) (w 0x3b0c1b850538252 0xdcc12a814ea0af 0xdc4574897c84ab 0x2c00a807aa0b3))))) (q (q (q (q (w 0x416e17b882280f7 0x2ed418d802920a5 0x16dc33b505381e6 0x4c1d68832a0bb) (w 0x48282fc6a10762 0x14b469f506181a2 0x3e864118fa09a7f 0x4182068c0d102a5)) (q (w 0x2df418d800b0052 0x70c73840f381e6 0x418e33d887e9ce3 0x2372551caa30729) (w 0x1d405250658d0a 0x41a600383e2a0cf 0x3afc835c5eb0961 0x3fdc3208c371646))) (q (q (w 0x3892836c90b120e 0xb24758506f8762 0xac468050718672 0x11665ff84591822) (w 0x2f42513c6a1144d 0x3c943294bd18d42 0x1a842b28ee89e4b 0x89c10d85909dd3)) (q (w 0x178c2f750738d42 0x41d631d869c8bdf 0x4cc5748d3d02d5 0x235c2b1820ea0ef) (w 0x10b4606874d0eb6 0x151c46c843b0e76 0x1c3c49089a3169a 0x131c26183930e12)))) (q (q (q (w 0x60c64383890982 0x187483b8dd10fd6 0x234c45f865b00fe 0x21cc7e088df1142) (w 0x130e0238120841f 0x132464390770fd5 0x22fc43988df11ba 0x83e03f820f098f)) (q (w 0x4cc83b8d2d20b1 0x1d6e2b288a30d42 0x1d6c6e889b90fd5 0x62c2228e2f11ae) (w 0x22482c475b91be 0x26e6451813320ee 0x9a45a681e51fb1 0x1c2438789471346))) (q (q (w 0x321c1c484c10726 0x26e46e887eb0306 0x237c7e0875b0f4a 0x83c45f887310b2) (w 0xdca606c335012e 0x3f6643984c702ce 0xdc44be875b14d9 0x3f047ec816700c6)) (q (w 0x21cc4518859098e 0x25c1078c0d117e 0x4ec207420f866a 0x1d6e07689ba898f) (w 0x379c0998ae902d6 0xd341aa800a94db 0x41b421c812917a2 0x15145a685470982)))))) (q (q (q (q (q (w 0x30d406b4c0d8082 0x4a409084ed1956 0x1d1c3888395063e 0x4ec4dd8041181a) (w 0x60c6e888fd02ca 0x90c3ad4c0d8ff2 0x1d6e6f3837302d6 0x244426483291265)) (q (w 0x1fe40c1875b181a 0x2043d98a6d1ba2 0x233c43488831bce 0x1fc33e86811f82) (w 0x3f661078335012e 0x4cc0b580ed20b1 0x15946968b84a0db 0x19f410750798d42))) (q (q (w 0x77c01d8668a0f7 0x2747b584a9063e 0x1b1c2b2839504d2 0x169c48287110d72) (w 0x30343d98de91c5e 0x60c4dd86811f82 0x29b43ad87f90276 0x233c43486a11bce)) (q (w 0x1ecc73589048b4f 0x26ec006808920f2 0x1bbc3948fc11986 0xdcc116806304ce) (w 0x233c2d3816706e2 0x1fe40c189328b4f 0x38bc48246699ba2 0xdcc04490791bd2)))) (q (q (q (w 0x4cc536905906e2 0xca47e08f330cd2 0x21a42d389110992 0xcd404b907b119e) (w 0x3d522d3cfd9041e 0x169c4d946698d42 0x183c338420f841e 0x404c2fa8f3b1672)) (q (w 0x272c32084b11b36 0x1a8465c45a79bce 0xc2c0718d208c1f 0x18941928321070a) (w 0x1c242c183950726 0x1bac4a389af1586 0xf44307822d04ca 0x20c46b856703ca))) (q (q (w 0x29a312c8db010a 0x17a434e8e050852 0x18945d584f51672 0x272c09d8a110082) (w 0x1fac04087a51146 0x34f2312c07f20ee 0x18941b9816b0486 0x169c83b87eb0306)) (q (w 0x1e9445188bf00fe 0x10b42a146258102 0x2e0c4d18507094a 0xc1c02f86ff02aa) (w 0x5ac16080d91a7a 0x1fac099837106e6 0x13241948aa30306 0x25c45f862511ba))))) (q (q (q (q (w 0xdba02fc07f066a 0x30dc2f585cb2026 0x40447fb442d8962 0xd546ef46259c3a) (w 0x8e45088efd0eb7 0x41dc16d836f06e2 0x130c04949339bce 0x3bf400480bb06aa)) (q (w 0xdcc3a982db0486 0x24cc0b3816906e2 0x228c4e5842d0c4a 0x16442e586988987) (w 0x199c332859b0c72 0x77c0f2893511ae 0x8b4133851d0dd6 0x4cc1b883730582))) (q (q (w 0xca455181830fd6 0x22fc26188dd0992 0x25c350885900be 0x62c3c8405f866a) (w 0x169c7b984c38306 0x3154687831f0776 0x404c1da8fc90266 0x190419a8de71b36)) (q (w 0x169e7c185070962 0x59c1b88fc92025 0x14c22d3c4b10b4e 0x3fdc5c4842709da) (w 0xdcc5e681331c3a 0x3bf4099875a9267 0x34076862502d6 0x1a043a5475b8472)))) (q (q (q (w 0x272c6f3875b1367 0x2ffc60c475b8486 0x1d2a536c4f51672 0x15125d5c00d002e) (w 0x29b43fa81830a1e 0x2ec0924a6d8982 0x3bf416d835514da 0x268c3408bab0c4a)) (q (w 0x5a41b882670dde 0x8e43ad807f02ce 0x24cc11689cb0486 0xcd404b805f0b4e) (w 0x10c24981228c4b 0x109c51c800b0a62 0x18ac34c869b0bd6 0x4cc09d860f038a))) (q (q (w 0xdcc66b82cd02ca 0x1d7a3adc9cb06de 0x1d242ed85e3057a 0x22e41608cfb0ba2) (w 0xec400683ab075a 0x1a84099906d06e2 0x31240914a6d9bce 0x3bf434e80430a62)) (q (w 0x191c80c85cb038a 0xdac6cd8f6b0c92 0x8e412189cb02ca 0x13245514bab8eb6) (w 0x1dbc54c8c0d8306 0x3b45c287671342 0x29b45d5837102d6 0x18943ad82431bce))))))) (q (q (q (q (q (q (w 0x240a536c335012e 0x41e43d88a999cd6 0x23343b788b90112 0x172c74a4c498486) (w 0x231a65cc6990d36 0x18ac33286690992 0x77c0f28cb90c72 0x1ca462483290a3a)) (q (w 0x1bac37782c1126a 0x59c13383711986 0x1d6c1168a6d00fe 0x14763128335012e) (w 0x109c24980450791 0x49409083b1038a 0x300c30786990d36 0x59409d82f5168a))) (q (q (w 0xdbc1b98cd7179a 0x1a0448640459396 0x232c60687f494db 0x4cc53683290d02) (w 0x5ac07689b294db 0x1141218de714da 0x303668e8ed094db 0x1da43408d5d120d)) (q (w 0x176c2f18267128e 0x1fc0b38371181a 0x1474022822d14da 0x17c19a80970c4a) (w 0x14763408864808b 0x29b609981391755 0x218437787291cd5 0x22469682670f32)))) (q (q (q (w 0x5ac31589df00fe 0x2b5453683711986 0x1d6c1168cb90486 0x189428e88570d42) (w 0xcd404b805f008a 0x2ce47fb8ffa808b 0x12c461b85eb0bd2 0x357443e405f8c82)) (q (w 0x21fa28ec5db0bc6 0x21e402f86258d02 0x29fc3324bab90e6 0x29fe3b4877d0a3a) (w 0x158443d83d10ed9 0x21f4207860f1926 0x17ac2f185e9048a 0x8841ac4c498d42))) (q (q (w 0x28e40a58121014a 0x312434c869d0c92 0x4bc09888050082 0x343e440816502ce) (w 0x110c4d18b0b02a9 0x312443e877100ea 0x312626485e30a3a 0x389268ec5610b05)) (q (w 0x18ec296887b2092 0x1a846878c490d3a 0x132453f892120be 0x189442788810652) (w 0x60c0c587e10f36 0x220419484c91546 0x213c439905f1756 0x25c10780451e0a))))) (q (q (q (q (w 0x32547e04045866a 0x414c0e2860e841f 0xd1c522820e8c4b 0x38c42b89008841f) (w 0x3bc7e08f1705a6 0xdac312420f841e 0xc6452281330276 0x26cc40b462581de)) (q (w 0x1d4c1218f1f1757 0x169c522862506e6 0x169e19a820f068e 0xb443128b191755) (w 0x40ec804834316fa 0x3bc2d390391ae6 0x83e19a820f1396 0x21fc2d3d05118a9))) (q (q (w 0x189643983470d02 0xa45b18a390241 0x21e4098880501e6 0x1472079c0ef0636) (w 0x15142ea87411492 0x4f40c1806700d2 0x1a8407987e11b76 0x14742ea40f390e6)) (q (w 0x251c03180650ed2 0x1fc7418269100a 0xb240ef80f302d6 0x1a8418c831b1796) (w 0xf444b940f381de 0x389443d85610c56 0x1a6434e8d3f0c76 0x24840c185eb0fc2)))) (q (q (q (w 0xce453f8aa31ace 0x21fc079831f0686 0x189444084c90d02 0x21bc43980ef0d42) (w 0x1141078f05136a 0x3e2a022c335012e 0x298c4c140f3887e 0x11629e8044841f)) (q (w 0x19d221fc35520b9 0x103228ec34d0c8a 0x2d2206c6a10bca 0x392205aca2113b2) (w 0x140c218462583ca 0x2e0c30c84a10872 0x1bf437f859b0e4e 0x7941e88983198a))) (q (q (w 0x8aa4b9c3290d42 0x1752103c00d040e 0x8e42f38373098e 0x123c23b44c78d42) (w 0xb3461a8371018a 0x5c3a4448f869a 0x16a48224a458026 0x2ce421f903094ff)) (q (w 0x228c3d2840d098e 0x16ea624c6a11cfe 0xd542db8047040e 0x1a8473f84c7105e) (w 0x19f43d98a7f081a 0x3f042478d511892 0xa1c144827d0d42 0x123e1448d50840f)))))) (q (q (q (q (q (w 0x2c9c2f382cd1045 0x250c2b285ad1c4a 0x1cba263c3c90d42 0x13243f5872f8306) (w 0x23743d289b90652 0x26e646f8859117e 0x1a8473f85ab098d 0x4e47b544c7881a)) (q (w 0xdbc1b886150b96 0x25cc66282c10b36 0x131c4828e8103ca 0x1ecc48883290992) (w 0x26e433e88cf10d2 0x81c2478fc11e66 0x114143827d0d42 0x4052103c335012e))) (q (q (w 0x387477e44c7885a 0x131c6ca85e30b6e 0x272c21689330472 0x3b4044816a898f) (w 0x29b466182430ebe 0x236434089070eb6 0x9f414484c71576 0x3814210906e898f)) (q (w 0x178c1fd85ab8d3a 0x131c499cd951f2e 0x25c35082071396 0x81e022827d066a) (w 0x3e5c2f183fb1c09 0x19f444184c79b2a 0x21e4437887d10e6 0x114144827d040e)))) (q (q (q (w 0x40e47e04207812e 0x1a8413e8e7f01de 0x25c022848f136a 0x40e480d448f840e) (w 0xa24479887d11b2 0x39fc499497381de 0x1a84103848f12e6 0x14f4022827d012e)) (q (w 0x81e75f860e808b 0x81a247c67d119d 0x2372103cefd0022 0x3a924b9c8590652) (w 0x40b24dacc9d0652 0x543b349b98a1e 0x2c2a536c0110016 0x1d443124a7f8872))) (q (q (w 0x31261e8887a8ea3 0x2d7262ac67d11a9 0x24fc6ae4b5d8262 0x1a7431c85db0cca) (w 0x1a847e9493f8d36 0x543af4d0f9486 0x112690c0110016 0x22c44df4dbba07e)) (q (w 0x236a4dfc82111e2 0x1a0c45188d500be 0x17e6dd80450d0a 0xf4452487dd11ad) (w 0x150c3ba87410796 0x110c46d88a1102a 0x1f74283893e8fbb 0x192422c493f8992))))) (q (q (q (q (w 0x23642f186990d3a 0x62c3f587a5127e 0x228c3508aa30306 0x116626488db11aa) (w 0x9f414485ef11b1 0x23744b984590bdf 0x1a1434188a311aa 0x25c3508dbb00be)) (q (w 0x17e02283631e0a 0x276405a847d0941 0x16743ba860d0ed2 0x11f61e884c90886) (w 0x1a1434185a711b5 0x17ac41145a7868e 0x141c46b869d03e6 0x228440a87dd08fa))) (q (q (w 0x236c16484c911aa 0x18ec10e880e8eeb 0x178c615869d0252 0xc6c18c877511b2) (w 0x23744518459063e 0x228c46a85ef11b6 0x3bc2d386850d06 0x25c350805f1b76)) (q (w 0x1141b18f05066a 0x18c47c98632808b 0x304424c8fa680bf 0x116635086990d3a) (w 0x34aa022c53d0089 0x169e1d88013075a 0x1a722f7c0451e4d 0x1dd671285d10836)))) (q (q (q (w 0x3c223eecf250d31 0x23b2407c53d085a 0x2344407893f8cfa 0x203e02285ef10ea) (w 0x229c47185e308b1 0x239c3d3893f081a 0x234413e8289050e 0xef420c8ac888b3)) (q (w 0x25ce3508e250ba2 0x1ae4132822d0eb5 0x25ce2f189729547 0x18942b0892911ce) (w 0x23b455187591f9e 0x239478481e50cfa 0x116446088d111c6 0x41d43ee44598a7a))) (q (q (w 0x16b44c947dd914e 0x389411c8efd0832 0x1a842f18a8b182e 0x4a2545c565149a) (w 0x8a48398d8b01da 0x17ac6668f0d043e 0x238c35087dd0bd2 0x1594526853d114e)) (q (w 0x36a482c86de8fbb 0x8740fa821b077e 0x16443cb8b1d1286 0x23a42b28a4d0fba) (w 0x14f445386a10d02 0x21d442d845911a2 0xcd4407893f107e 0x116602285ef11a2)))))))) (q (q (q (q (q (q (q (w 0x234447190392019 0x40e46b947dd81de 0x21d43ee8458901f 0x33ea022c0450bde) (w 0x36407684a50796 0x87409444598d42 0x1f762c88b1d0bdf 0x21aa3bac6a10ee9)) (q (w 0x11482148e38d0a 0x226c21688969547 0x222c29e867d0d02 0x10ec0418b40885b) (w 0x3940798543086e 0x128425284ff0a06 0x1d5a5a0cb831346 0x2634312850117f6))) (q (q (w 0x2fee0f284430b3a 0x3f3c3ab87291681 0x2fec44a89730ac2 0x22646c2867d1136) (w 0x201c4478891085a 0x224c445888910a2 0x2234551853d1b1e 0x225a216c045106a)) (q (w 0x19f4340889b1c66 0x41e41b849739116 0x1f8c099906d0eb6 0x7d4005475b8a1e) (w 0x141c67d859916c6 0x268c5a085430796 0x1f72551c6a10e52 0x1a843cb90730d42)))) (q (q (q (w 0x18e431d86968fbb 0x166c5c686610bb6 0x1cf44ec84590fba 0x1d6c2b2853d0a86) (w 0x22542218aa30f0a 0x225c2b28a8b149a 0x361433e86811136 0xcd482189731132)) (q (w 0x2234403888f1122 0x22244288887106a 0x10b4022888b0a7a 0x10b63508da0866b) (w 0x11662e785c91519 0x19ca2e4c2c10615 0xef463d45cf8c8a 0x1e165bc886a8eb7))) (q (q (w 0x11444b80452039 0xc6416988e28fbb 0x1141a380ef1116 0x203c804488f866a) (w 0x1a1444d886b05a6 0x2244077888b0cfa 0x11419a87dd111e 0x35d42f58774808b)) (q (w 0x3bf219ac5651f56 0x1f76112877584a6 0x203e41180151ed5 0x223e43d8e6b0f35) (w 0x203a4b9c8231ed5 0x19fc4174a8b8a7a 0x3afc5454aa39ace 0x2d06077831a9517))))) (q (q (q (q (w 0x2fee0ee80151f41 0x2ec63248bb10d35 0x30ae0e981d70571 0xc6a4b5c96b0d39) (w 0x65c1cd4ccd8432 0x21f26c2c33f1a57 0xe6c0224d139a26 0x377e823879a9b77)) (q (w 0x36ea718c67f1215 0x3a626ddc045032e 0x392675f82070aea 0x3a96341867f121d) (w 0x3a9675290631105 0x1ec278fc67f10e9 0x150c26487f70302 0xe7228fcfdb0a3e))) (q (q (w 0x3cee0228f25832e 0x5aa724c6a11c91 0x4c4032814f022a 0x103c69f9040822b) (w 0x3e7c12c8397022a 0x36ec1a783491c92 0x4563508f3b008a 0x270c34c841b151d)) (q (w 0x96c7cf81152082 0xd241a786a11c92 0x1146dd8f3b072e 0x81c75f8e78822b) (w 0x1a840cb8cbf151f 0x183c73c8efc9c93 0x39e65748ebf0d42 0x3c9415782a91c91)))) (q (q (q (w 0x29741824f25808a 0x18347468c830cfa 0x1d043808a491aa2 0x6045a64c838e8e) (w 0x147c46487e90f46 0x14546a48fdb1906 0x183c22c82c1143e 0x9f412d82a71f3e)) (q (w 0x4cc09d8bcd06de 0x39243a98239073a 0xd24350853d032e 0x25c6dd831f06a6) (w 0x4567928115008a 0x11408a834f1a55 0x2ed407481be822b 0x45222cc319062e))) (q (q (w 0x23fa022c0451b0a 0x46c18d41159cd6 0x320e7f4869a8a3f 0x36163e981891129) (w 0x21fe340868510fd 0x21fc439868311b5 0x1f2434287be9b77 0x3c960998a649c93)) (q (w 0x3cee3208fe91f05 0x3d5642c8685109d 0x25ce00a8ebf12e5 0x54008800b102d) (w 0x34864798d209ee7 0x23fa7c5c683120d 0x25c42a24f9387a2 0x98e131858092e3)))))) (q (q (q (q (q (w 0x3dca7d0c1a71981 0xaa45414f7391aa 0x1a8469f8fa10be2 0x359c3428f729f4f) (w 0x3f4e26a88809f93 0x25ae12d8fdb12d5 0x31627ecc53f1f4e 0x110c55c4ffb8b3a)) (q (w 0x319255cc6a10872 0x10147cf4c658676 0x3e847d38fdb0866 0x1cf451086a10a7e) (w 0x359c574860ea013 0x402475f8f730d0a 0x1d1c35c8267045a 0x3aac34c500984fa))) (q (q (w 0x3e9c12d87b11fb6 0x359a755c53f1f42 0x3aac7b986851cf2 0xd0472190090102) (w 0x64474d839d063e 0x14f429f8261008a 0x17ac31d8b629cf3 0x1a1443f886f10f6)) (q (w 0x14f47bd8a211a96 0x1a72755c73d1da6 0xed41548eb71c2a 0x2dea70ac6a10be2) (w 0x3aac46e86650c72 0xd0418f873f126a 0x40361538f149d57 0xd047558e151fb5)))) (q (q (q (w 0x3aae8068e790a7e 0xe640af827d0c0d 0x390c75546078736 0x98402286070682) (w 0x1d1c35c853d0a7e 0x1a14769879a8c0f 0x3cec8124eab8f4a 0x2043d28eab0682)) (q (w 0x3ffc1038607201a 0x14fc13080451cf2 0x3f641ce46078a7a 0x152273cd00d0322) (w 0x14fc7218e151fb6 0x29e44b5875c9c2b 0x403473c8e150682 0x2754103496b8a7a))) (q (q (w 0x27cc26585450a0e 0x114303896b1dee 0x81e29e853f04c2 0x57c18c82c71b75) (w 0x81c19b8bb10736 0x3b0c81742078a7a 0x57c66646079396 0x25ae19e839b0732)) (q (w 0x81a4eac19b16e5 0x2046ef420792d6 0x1e8a4b5c3372012 0x270a5b9c7c7030e) (w 0x2c2e15c8fdb1616 0x61c03dc7a900f5 0x25ac5858fa71dee 0x1141a08e43066e))))) (q (q (q (q (w 0x5dc1ce853f04c2 0x25ae3428d668f53 0x14f43d482a71f91 0x81c0bb839d066e) (w 0x1ea40998d1a8f53 0x1e423d4c341066e 0x2c2e78787b5030e 0x29b677b817d14d9)) (q (w 0x1ea47ff8b0b201a 0x14fc1308045066e 0x81c0bb839b040e 0x3a6c4ea8b0a8f53) (w 0x11410387a9067a 0x401a103c53f04c2 0x28847358893066a 0x222c22285490e7a))) (q (q (w 0x98402287c10996 0x14f410388890a7e 0x1ea605d80d4866b 0x3ff40a783710a56) (w 0x1dc342886b0266 0x984022888b1aea 0x238a03bc18f0a7e 0x222c03b89d59e4a)) (q (w 0x1de10383350f3a 0x1904342898f0f09 0x1148038d7506c2 0x81c130888b0a7e) (w 0x109c2398530866b 0xbcc34d8d9b0c6a 0x401c19a82fb1c46 0x81c445853f00ee)))) (q (q (q (w 0x222c4ea833480ef 0x1f0403b817d0fc6 0x81c29f8261008a 0x2f2c64a88e280ef) (w 0xcd629e888b200e 0x2de203bc20700ee 0x1a14803886b1972 0x11ce445894f0c72)) (q (w 0x225c3c2c2d312a9 0x1f8c342868110d6 0x132c445847302fa 0x226455c853d1112) (w 0xc7c1a28221044e 0x14fc13080450f82 0x81c19a8077040e 0x81e2ce889280ef))) (q (q (w 0xcd629e8bcb1929 0x11ce6498257182d 0x238e3ec84d51221 0x233a4eacfd30f7d) (w 0x357a55cc7d90996 0x110c498467b8cf6 0x2ec629f85450a8e 0x1e9264ac67d105d)) (q (w 0xa2c1344ccd8102 0x346e46c87a5199a 0x366e19b8f171dfd 0x3f04820833505a6) (w 0x38560998372866b 0x29b477b817d0fdd 0x1ec454c88cc94db 0x1dc19a8d469533))))))) (q (q (q (q (q (q (w 0xcd60998bf680ef 0x53c0aa849b01a9 0x39e668a882297ef 0x2872755c1a71811) (w 0x75c75b4a1d9046 0x17e42f18e989d6f 0x2f0c75b85671e1f 0x3e9e0168af89d6f)) (q (w 0x3bfa7e9c3c309f9 0x3af41cc4eff866e 0xb4c78b8eff16ca 0x3f408281c49fb3) (w 0x9847ec90409fff 0x20ba7ecc38d00ee 0x110c48350078cf6 0x212c0fe8e44a013))) (q (q (w 0x404e0e9904ea023 0x36f27eccfd91f81 0x2b8a6dec73d088a 0x3b1280dc8230016) (w 0x3b1600881dd0016 0x161418d84ad0c61 0x19047818a010b0e 0x162c60d84fc8b0f)) (q (w 0x162e25c84bf07e6 0x13f280ecb2910f9 0x409625c84bf07e6 0x357a356c6410d59) (w 0x2416e4f019e02 0x394c10f82031736 0x40e671f86750c9e 0x70281dc1a702a5)))) (q (q (q (w 0xebc525833d0282 0x17347d48b2f1dfa 0xdc403389cb1e2e 0x3b0a7d4cb7905a6) (w 0xe6418c831b0432 0xcf480d50459396 0x1524311873ca037 0x96c15c46238886)) (q (w 0x41262d48e3ea08f 0x28ea827cc2b0eb9 0x3ac425c81250922 0xa2c306505181ee) (w 0x80a829c59d089a 0x39f4729505d806e 0x3340904e7d9736 0x1ab428f8b4ea0bf))) (q (q (w 0x147e19f8a0101be 0x161427684e71775 0x3c0c50086410a3e 0xa2c62c451f867e) (w 0x31660bb839a8b0b 0xcfc53c851f0d45 0x29e611285908a3f 0x39c2826d04d0e79)) (q (w 0x4f469a50638486 0xc6c10180071d06 0x34d65e5849f0206 0x21c2836c0070279) (w 0x132c464488f911e 0x3fc5f1506f8fa6 0x37340818172a0eb 0x41e633e8816a0ef))))) (q (q (q (q (w 0x24a83dc6850fd5 0x80c6ce507d80c2 0x34340b942038012 0x1ec26cec1030406) (w 0x974756507f8102 0xbf617e901884bb 0x342a55ec2611579 0x17fc6494d0b81e2)) (q (w 0x11ce2ff84729927 0x3972753c0131d4d 0x14ec4ce4e5d893e 0x328e2fe8ca2933b) (w 0x2ac2756c18d1ed1 0x63c7ab4ab18d0e 0x2d461e28b509eaf 0x3aba4a1c5ff1285))) (q (q (w 0x75c0674eaf817e 0x39661db8e58819f 0x2a82778c6011de1 0x16dc7da4aa18c06) (w 0x380e3508e029ed3 0x28fa7dac53d20ed 0x148434d4a3f9cfe 0x36de1df8db6a033)) (q (w 0x3d8a4b1c56d12c5 0x400443f4f638342 0x195e5218656a003 0x3672521ca431c01) (w 0x39fc2dd4d9d8a7a 0x1b60bc806c8b77 0x65c4cfc53d133d 0x3a9e00b8ea69c03)))) (q (q (q (w 0x2d424bfc53b12fd 0x6440674b518772 0x39661e08e58819f 0x36da80cc6472031) (w 0x39fc7c44db7876e 0x3f460ea8fd09f13 0xb4c18c815906e1 0x418a6cdc2d31b36)) (q (w 0x3e40e050638e8a 0x4ec57f507781fe 0x5047998e712103 0x2b1472e50839796) (w 0x339a562c10302b6 0x1a8a673cbed0062 0xb1c7688e5d8b8e 0xe3403b837306e2))) (q (q (w 0x143c3c850859fb2 0x3b4c82250878f4a 0x42167ec908502b2 0x13e41db82431a6d) (w 0x89433986770c9a 0xdcc7ef8efd0432 0x19361cc81971396 0x3b54298841b0195)) (q (w 0x411412d82530d3a 0x19ac615864d02b2 0x14fc1308399210a 0x19360cd81911fb2) (w 0x3b0a76ac2571df9 0x3b4476a836f1ae6 0xcf419b8341210b 0x19367ec89cb0c9a)))))) (q (q (q (q (q (w 0xcf419b8ed32061 0x272c326839b187e 0xa2c7fd464d9fb2 0x21f443d88810f36) (w 0x243482989009ff7 0x1a0c52487af120e 0x3fec7ed85490e82 0x1dc1308eb716ca)) (q (w 0x5dc3268fd9071a 0x14fc0cb8e430336 0xcdc7804eb78736 0x3f646b98eb7067a) (w 0x30ac5b34eb78c9a 0x1ebc73589009e03 0x28844478f790d06 0x3f6c26085490e7a))) (q (q (w 0x9840cd8b652072 0xd04326838d00ee 0x5dc7ec8eb70cd6 0x3daa326ceb7187e) (w 0x2de41b881390b9a 0x98c23e488f85a6 0x1eac2ce8d4b07a2 0x1e8c3d6879f0f26)) (q (w 0xda403642639fb6 0x99c28383d306ca 0x176c040869d086a 0x1f44456881d0fe2) (w 0x414c2c285a518e6 0x28843a386cf0d72 0x15243a08a490e7a 0x152439e8a21022a)))) (q (q (q (w 0x232482988c680db 0x454145806c86cb 0x2a6482a826306ca 0x28844908a49126a) (w 0x1cf43a0873f0d0a 0x1cd47fd8fdb0a92 0x187429f8e4316ca 0x65c0cd819102ee)) (q (w 0xe3403b86a3111e 0x3cea036cfd90c9a 0x14fc0cb806d0682 0x390a036cfd90c9a) (w 0xab4723411596fe 0xd9619b839a84c7 0x288449a86651531 0x18e42a1873d0e7e))) (q (q (w 0xae45b18b7b0a0e 0xe6c18f833d073a 0x1cd408a8b651fb6 0xe3403b8fd900da) (w 0x3f2208ac2610a7e 0x3ea408a900d04c6 0x1934351826116ca 0x1b41b2838d00ee)) (q (w 0x161c06f41159fb2 0x4541a0866b073e 0x1dc32686a300da 0x367a036cfd9071a) (w 0x36ca08ac00f0186 0x41121b4c9d50d0a 0xf4e4e58ed32036 0x1e9446e905311b1))))) (q (q (q (q (w 0x2924342847d91ae 0x3f6c7fd85490e82 0x3c045b283d306d2 0x3f641c6807704c2) (w 0x66c0bb806d0206 0xe3403b8735032e 0xb445628fde86d3 0x40c18d8319208a)) (q (w 0xb74004811487a7 0xc6424f8ea707a6 0x19ac78081030682 0x161c35641158336) (w 0x19ac18d81150d46 0x1dc13083690682 0x1b40818fd9071a 0x96c6e68be8822b))) (q (q (w 0x3b44683839b073a 0xcf474742dd86ca 0x40c0b98d9d1a1a 0x40941e3801486d3) (w 0x3148068263067e 0x2624808907d1d1e 0xd9424f82dd06d2 0x40c0b7817300c2)) (q (w 0x3a3c7418a0e84c7 0x40c0b7817300c2 0x1a64823839c85bb 0x2fb4017831d0c5a) (w 0x5cc0308dcd141e 0xb7419e810302de 0x11d42c5820286d3 0x40c13186a306d2)))) (q (q (q (w 0x1cd416e833f067a 0x1b408a82dd0682 0x98429f80771fb2 0x25846a5406d871a) (w 0x204131c60d022b 0x2d946aa88e51252 0xb763d382611226 0x230416e873511cd)) (q (w 0x161e036819f0336 0x3c2208ac1151a99 0x366c78f458b80da 0x1696036858b11da) (w 0x162c2d2851f1e75 0x412228fc5870682 0x67c28f4587995a 0x162e1d786308a3f))) (q (q (w 0x13ea2d2cf571035 0x2bf4230855d0c96 0x21c2326cdf10c97 0x4dc0e146cf9c72) (w 0x1e4e1b9836f19ae 0x20762918f6f0ab1 0x223e2ac84eb0b65 0xdba4c4c51f0735)) (q (w 0x272c84249d59d86 0x262419e8dbb1533 0x262628f8fc106ca 0x2dfe6af86811ee5) (w 0x262628f8c3f1311 0x3bfa580c51f1601 0x2fa61698b7904a6 0x3532551c3371545))))))))) (q (q (q (q (q (q (q (q (w 0x21ec2ce8a4f949e 0x343604087b2995b 0x21f471c8cad0f35 0x293a656c8711102) (w 0x1f643d98e8d099e 0x38c433f88cf1222 0x2a8c1538b65195a 0xc7c19f8be904fa)) (q (w 0x2c0428f839d0736 0x452527c7351312 0x3f2c44e4115888e 0x157455b80509547) (w 0x3c3415382dc80a3 0x32b216ec8c111ce 0x2ade13e8d67054e 0x2b642238c8f0ef9))) (q (q (w 0x237446c88d7199a 0x377c7248685117e 0x98415c8b7b0c72 0x1a6c2908bba97d3) (w 0x323c2bb880e991f 0x2adc5f482a71d7e 0xe7418f833f05ba 0x147c1b2806d0736)) (q (w 0x26245b286a31f52 0x17e45808261149e 0x180c74542dd8d46 0x132443a451f83f2) (w 0x1d146b7480f90e2 0x25a3a2c601047e 0x27e43be48719cae 0x28d4550498992a2)))) (q (q (q (w 0x13a4fcc1f90c06 0xb7404b404f9eee 0x2ade30085d2949f 0x233a580c601012d) (w 0x21d25f4c8ed0992 0x239a647c8811296 0x244e0cd819f1226 0x274331810f0cc1)) (q (w 0x1dcc3b586c7126a 0x1eaa087c4471a9a 0x420a656c8ff0516 0x3f041698f171dfe) (w 0xeac1dd8ba29b37 0x36762ce810e9747 0x4f26cdcd9b2081 0x404a6cfc16f175a))) (q (q (w 0x2b345774dcd867a 0x2bbe2288a171bfe 0xf4a610cc210791 0xf4e6cd8a4f072e) (w 0xe645b3833d0c0d 0xf4e6cd8d7307a6 0xd941cd833d1531 0x1a8a1e9cd9b07a6)) (q (w 0x395c6cd83d31f52 0x2e6a303cdbb07a7 0x86469a4a4f979e 0x2a6608181910636) (w 0x235a5e7c06d2095 0xe6269ac87b0d0a 0xf4c04b82dd1532 0x18e408743d38c0e))))) (q (q (q (q (w 0x1e9c4948b7b0102 0x239c47587cb1e1a 0x5dc0cf819b1226 0x15d44118632821f) (w 0x2a665bd86991d7e 0xcdc19f833d021d 0x366c04b806d07a6 0x80e1018368821f)) (q (w 0x80a1b4c10f0735 0x181c0878369067a 0x395c6cd809705ba 0x80e341887c821f) (w 0x242446484c911cd 0xda614d839e85bb 0x43e5b28735021d 0xdba1e9c2d11dc5))) (q (q (w 0x3bf2303c31704da 0xebc5d14e318462 0x3b0c3034ba3876e 0x38e60f58e508c0f) (w 0x3f431a84952049 0x391e23a8c4105aa 0x1ee4728c333177d 0x3a3e3a488090ebe)) (q (w 0x199a753c1870f39 0x1c4449a896f040e 0x81e2a487470e7e 0x3ade6bd818b1b8d) (w 0x3b4e43581890f7d 0x277616989dd15f1 0x3b8e16880fd15c5 0x27fa76bced70e1d)))) (q (q (q (w 0x3dc7224eff832a 0x1a343458a0c9c8b 0x71475a8e708d17 0x2345a34a0d9e66) (w 0x3c262878c5a9e03 0x222a79dc23d16f1 0x2bfc44488971e12 0x40c4048f570fc6)) (q (w 0x1e7406c8d8901f2 0x1354449859d0b0a 0x407a784c0970f82 0x337a784cf0913ba) (w 0x221c78481771b12 0x288453d88889e13 0x16143b484c10992 0x6543ce844d20a6))) (q (q (w 0x16746c480ef1d2e 0x415a53dc0971126 0x3a5a11bc373046e 0x3c2453d8d8902ee) (w 0xccc3c74a7b821e 0x3c262ce8bbf0b0a 0x1f444ad8333040d 0x188c3ea495b9e12)) (q (w 0x16745df83330f8e 0xccc22182068c47 0x40c57f86230fa2 0x21c4ad4207821e) (w 0x25c087820702ea 0xb441b8420794f6 0x25c08782071d1e 0x4ec09c8e8e840f)))))) (q (q (q (q (q (w 0x81e04b810f040e 0x188e29f81031c85 0x3a3e21a8a210cbd 0x135431189dd1e0d) (w 0x1f147a34207840e 0x5dc0c181890f6a 0x22d2103ca7b040e 0xdc40e082d30d02)) (q (w 0x188e074881706e6 0x27741b882d11755 0xb440e046238c46 0x188a53dc37306e2) (w 0x4ec311c2071632 0x4e44d98a109633 0x188c58c80ef13ba 0x25ec4b74207840e))) (q (q (w 0x25ee00b8a7a8c47 0x26ce09c81330ecd 0x2bfc80a4b198276 0x3dbe4ee90149757) (w 0xe4a5d5c2071755 0x25ec3af4d1f9a3e 0x3dba4bdc2071756 0x25ec09d875f017a)) (q (w 0x363c59e4207840e 0x40c78280d90886 0x2efc1998e4892f7 0x235c5f887f09757) (w 0x3d5c1448bab10f6 0x40c721897b12b6 0x81c04b853f021e 0x1354724495b81de)))) (q (q (q (w 0xccc4d2497b9e12 0x25ec49587d10a92 0x1c44311497b8a7e 0x188e04b891f0ee6) (w 0x21ec46b87210fe1 0x77c4bd818d0c46 0x410c32f894704d2 0x3f6c48b807f012e)) (q (w 0x43c0b78175010e 0xa242218c748c47 0x256c31147218b3a 0x1a0c44b4623840e) (w 0x3a5c57a878e8d07 0x5dc821818b0312 0x25ee75387c092b7 0x81c087895b0c45))) (q (q (w 0x81c08790428c47 0x2014342881692b7 0x26963908096900b 0x3c146dd8c411009) (w 0x34d44d284c10992 0x256e4ad8623040e 0x256c0bb8c5f1009 0x3a3a311c2070c46)) (q (w 0x6546ef8fdb0102 0x3dc25e81730796 0x132426a8f051c92 0xa2469a87210982) (w 0x188c821809700c2 0x3c12390c10f040e 0x256e26084c90972 0x256c5df831f07b5))))) (q (q (q (q (w 0x201469a80bd018a 0x188c8218721012e 0x1ed205ec10f040e 0x1840b9813101de) (w 0xf6c572880487b7 0x2f40bb81830312 0x81c08786232086 0xf6e61c873c817b)) (q (w 0x2f605e82072039 0x120a103c50f1699 0xe441ca82ef0ef2 0xc6c30e831f0cc6) (w 0x1db40ef85691096 0x24d42ce891b146e 0x1da43b587111242 0x395c05e44838ee6))) (q (q (w 0x3cec2b38eda817b 0x1ee2033c06700d2 0x4241b045699c8a 0x15a473881cb039e) (w 0x1e0a2b4c49f1746 0x29ec44046238ac2 0x1c8645c88dd0d0a 0x1a044408aff1219)) (q (w 0x22023bcc8dd0d0a 0x1de43904783a0ca 0x4ec3b74721817a 0x2f439087798272) (w 0x3a5a05ec0bd0f06 0x3b8c2b44721831a 0x246e57083c89097 0x33c24adc29f1c71)))) (q (q (q (w 0x19f44dd49a59496 0x2b8620d840e9497 0x17f414f81eb04e9 0x2eae63f8a7a9747) (w 0xf8a5dfc1c306e1 0x31c2204bf187ee 0x110657f8a0c818f 0x283606180c50c6d)) (q (w 0x2e1a62fc7350179 0x6243c74c7f8926 0x60c4d94e398316 0x264a4d9cd890276) (w 0x39162fc891b1a4a 0x14ba341c68310d5 0x6043ce4e8f962e 0x38c274bc4c30fc6))) (q (q (w 0x38c613c827b0442 0x3d9201bc0370979 0x246734ea78b3a 0x3b6e3218b9499cf) (w 0xb5616a84750c6d 0x3b8e1d783ab0969 0x39c418e80ef06c1 0x73c0e581bf0386)) (q (w 0x15cc2ba86129ce3 0x25bc14489c69e13 0x3dbe14986b49e77 0x3b8a7bbc27d04e9) (w 0xaa477e4f7989be 0x18f410681e69f53 0x28046f741e7962e 0x260a08cc1a50232))))))) (q (q (q (q (q (q (w 0x5fc3c7463d83ca 0x2f8e0808be29fbf 0x3fee0bd81850f21 0x18f6431863d11fd) (w 0x1ed2621c0fb1885 0x96403e4fdf9fbe 0x2f1e1498bc6a023 0x21f2423c63d108d)) (q (w 0x1562809c79b1eca 0x67c2ac501b8332 0x4e409d875ea073 0x41261f884b4a08b) (w 0x415e47988b30791 0x36aa36bc2c10dad 0x5c676506581da 0x2c1a83ec3b1075e))) (q (q (w 0x90c0e050838276 0x4a417c80d6a10b 0x178c71250898246 0x3f7e7fd8fdea117) (w 0x42363df817b0fc1 0x12f2847ca7710a1 0xf8c848c031005a 0x424e0818981097a)) (q (w 0x42563d2818b1115 0x425e3e4817b0fd5 0x33aa67eccfd1115 0xcb466e4ceb8202) (w 0x32640c989a8a133 0x109c58b8536a137 0x39da84ec63b0aca 0xefc2974e778ae2)))) (q (q (q (w 0x36f42a3509f877a 0x1e9a6dec4450102 0x38e671c87cb030a 0x3a3a850c2af1be9) (w 0x3a3e31d8565084e 0x1c62415c4211055 0x20aa38cc421084e 0x3082851c41b1f3e)) (q (w 0x41b41f14c21947a 0x40c25e8def2126 0xf8c0a28cd0a0db 0x429622b855c99a3) (w 0x39ba853c1930a72 0xb62854c1db0ae2 0x3d5c57350ab88ea 0x3ca471a8670a15b))) (q (q (w 0x3e42857c5230a4e 0x14f45ca8193181e 0x424c66884bca163 0x3ac2668c53d0206) (w 0x3ca456d50b3868e 0x84629e821095b7 0x18c4319834b2155 0x3e425dbcbb70cea)) (q (w 0x19c46f783fb0356 0x42ae29c8f29172a 0x2b761a88add1be9 0x19dc18886031619) (w 0x2c360d490a48623 0x5ca85ac10f05b1 0x26060818981028a 0x6285bc29b1be9))))) (q (q (q (q (w 0x110c46c50b98102 0xda61a78368a177 0x42f64ce83f11825 0x25e25b8c45716e1) (w 0x41a425e50bf87b2 0x41a68498103027a 0x15c40ea85730f2d 0x33b405f86368ae7)) (q (w 0x178c70c50938972 0x109c60d85309c33 0x377a860c63b0aca 0x10e4223855d033a) (w 0x167414483330d6a 0x235c46c80970f92 0x2d9439a8e57217a 0x14e446a89c106c6))) (q (q (w 0x222c468903f0a4a 0x246a861c68511ba 0xef461d50c58bf2 0x39145a688d89877) (w 0x1f2438780f11346 0xdf41948c230722 0x237444587eb10b2 0x141c62190690d0a)) (q (w 0x14c421083c506c6 0x430461d8b87091a 0x41a6861853f207e 0x15c42bb82d90c65) (w 0xb666688bff03b6 0x53452a8f2b015d 0x424405e40af8252 0x40c4c089871c8a)))) (q (q (q (w 0x167a0a6c3c10a56 0x178c2fc859f901a 0x23648168870901b 0x3d5446e8329101a) (w 0xb640a690430d0a 0xd8c2838c4316ca 0x40fc834852d2186 0x153e082854e901b)) (q (w 0x1e92406c53d1019 0x1fac6ff898182fe 0x234429085290aba 0x5dc34288d51116) (w 0x1faa52ad03f101a 0x2034342888b0306 0x167c1e44cd194aa 0x167e2f185f91cee))) (q (q (w 0xb62722c52b0a5a 0x2ffc2ba863b1886 0x261c057812285b3 0x3c40248e57029a) (w 0x2d943428cfd212a 0x29546688e4505b2 0x20340bb903f06c6 0x171471140af8a7a)) (q (w 0x40c61b83570d46 0x34946348119029b 0x3ca44e0811987f6 0x28043208b230ce2) (w 0xb6624686411a22 0x203671c897b1119 0xfd46928c130299 0x392c16c852d17fe)))))) (q (q (q (q (q (w 0x2c8c7948a0116ca 0x40fc05786410ce2 0x5365ea8ada815f 0x42d2057c53d015d) (w 0x15c451e863308ea 0x2bc216cc9c103b6 0x48a1facd9f01e2 0x304c0b783f70292)) (q (w 0x14b40c88af101e2 0x15dc1e443f797fe 0xb66290852505b2 0x15746ff8ae707e9) (w 0x310c72b819f0d46 0x1cd416c83c10a42 0xb661b1903f015e 0x30b425e803319f5))) (q (q (w 0xfd62ff856507ae 0x346a4bdc1b32149 0x33e223ec47d12da 0x66c6cf80f115d6) (w 0x235c0f2847d0d46 0x10a434288d110b2 0x11d424685310842 0xb6461d90c1170e)) (q (w 0x2bc72b80970e6a 0x2a6216cc363207e 0x11f60ed81d50aee 0x6441fb90ad0389) (w 0xd8c5c590931886 0x14b4295847d0b3e 0x40fc0578e5705b2 0x388c2e28c1c8a57)))) (q (q (q (w 0x3a6c1fb86a315da 0x14ac23a847d0322 0xd8c81f80af05b2 0xb6629e80af021e) (w 0x11f61a58b7b1d7d 0x19045008b23176e 0x40fc1b180af05b2 0xb6626e89c0815f)) (q (w 0x14ae61d90c10e31 0x25b62fc8e771889 0xe5252ac9cb05b1 0x14b42954b8b9912) (w 0x17143194bb7988a 0x2bc43248e2305e6 0x30025eace9b0d46 0x430429888d70822))) (q (q (w 0x292440a88d30d0e 0x150c39f89350e82 0x300646885070886 0x16744a88aa71719) (w 0x30045ff8e2711ae 0x110c2a1873f126a 0xb644688bb711b2 0x141c34288d511ba)) (q (w 0x2bc24984c1207e 0x150c2218d849803 0xab46fa45438a8a 0x33462498d109827) (w 0x300481f864109be 0x272c5ff4e4b815e 0x2bc60084e31c96 0x14e47bc40afa07e))))) (q (q (q (q (w 0xee41dd8f330a5e 0x4c00b88049803 0xd8c0578e4b801a 0x2d241698b98815f) (w 0x1ee4841878e9733 0x3fea73bc17b02fe 0x1ed43b3813b160e 0x2247ef47679cee)) (q (w 0x14e43b3810102e6 0x2b3459247679a0e 0x17e473d85390e32 0x14e42468722964b) (w 0x2be401b89dc8e47 0x39de22386b4806f 0x6743ec90350666 0x3a3414481770332))) (q (q (w 0x19f46a889111136 0x410450c83cf164a 0x1c8c29b84270836 0x3de66f78533213a) (w 0x1f627fdc5391ba9 0x375426084e11ca2 0x3544488889b120a 0xf3c59285390cfa)) (q (w 0x109c20d90411432 0x14cc84e87230a6e 0x351281fcf791bde 0x40fc7fd84e10ece) (w 0x427439190411ef2 0x5ba7bcc5331bde 0x1f2458880f114de 0x40fe29c817b02fe)))) (q (q (q (w 0x198c0d783330f91 0x38247b286890f4a 0x1c2c38689351492 0xa242ce81771e3a) (w 0x216482887c8a0d3 0x130418f83290666 0x382434486610cc6 0x1c2c38689351492)) (q (w 0xa24834903f1e3a 0x109c20d8a19079e 0x235c46c85370b3a 0xe2484e8b250e46) (w 0x21cc46e87eb1116 0x37bc0578f7911be 0xe6a7bcc5330a72 0x15fc1608561130a))) (q (q (w 0x1df43808921155e 0x79419686670f0e 0x241474687d910d2 0x138433e8d511222) (w 0x366c0cf8ffb0982 0x2c948208a19079e 0x14dc20d84271ef2 0x37bc299909d0e46)) (q (w 0x205c0448990955f 0x346c1848aeb01b2 0x199c3c386b90e02 0x130427087c9065a) (w 0x16740cf8d071ff6 0x2bae46b81e511b2 0x251c223828b19c5 0x338e46c8d1b0f4a)))))))) (q (q (q (q (q (q (w 0x216450c8aeb079d 0x106c557887311ba 0x366c21084270852 0x427459287230a6e) (w 0x14cc6f780af1ef2 0x2bae29c8734955f 0x7943cc4b258a66 0x408c68f8d9b8f56)) (q (w 0x40c01b4d1f8712 0x3de6299853920da 0x19f43f58d1f1115 0x2044e34d1f957a) (w 0x1ecc0f28bb3138f 0x241448588690fb2 0x2af47bc8d1f1136 0xf3c0bb8199033a))) (q (q (w 0x2e9c1168def0a66 0x18a42e885d70c02 0x37542138b2515b6 0x1c8c23a820d0a6e) (w 0x137c794909d1726 0x37bc2998539155e 0xb341188822841b 0x5147f18373079f)) (q (w 0x1c8e55f8c5c8a67 0xf3e1b983cf06e1 0x2e72529c53d14a5 0x4cc5294aaf895a) (w 0x6ac579855c94a7 0x712592c53909be 0xf5c1884b93826a 0x3ca43148c990b5e)))) (q (q (q (w 0x149c26f90af1842 0xdba188c5390a46 0x4d64be81350382 0x2e4a391cabf0e46) (w 0x4dc09a4abf826e 0xb4c5578b2e826b 0x68e0d1835c826f 0x31f2557c53d1eb1)) (q (w 0x8f40e04b938266 0x308613e8d6e973b 0x286263ec6011405 0x2e1a68fc4270836) (w 0x14bc24684930a7a 0x31f484f8e8f1a3e 0x3aec1fa4f79a082 0x17fc2b2857303ce))) (q (q (w 0xca457b41e78a72 0x1dac5ba896e8ae7 0x79419485730e16 0x21a44888e8d0512) (w 0x19f46a8889b120a 0x2bac0f38539012e 0x79e1068ebb1ef2 0x261c85f8f230f25)) (q (w 0x1574573822106ba 0x25ec1ce8ae90736 0x3aec64c81e70356 0x149c29c8f792082) (w 0x23f20f3caeb041a 0x11020f3c1e70cfa 0x3264620854f157e 0x2d948548b991d76))))) (q (q (q (q (w 0x14e429181e705a6 0x79e7bc9041041a 0x2e4a220c48d18fd 0x175c5c28793a122) (w 0x13f45c383710c5e 0x109c20d813314a6 0x410410684410a5e 0x79c317ce8f213e)) (q (w 0xf1c29741e78a7a 0x41c475f4abf878a 0xdc57c84fd03e2 0x1754121884b1ffe) (w 0x17345bc484b9f72 0x109c20d884b15ef 0x427c220852f1732 0x126479a484b9d1e))) (q (q (w 0x14f44254b75891a 0x6a42f38a569097 0x26a45348db70cee 0x3ca42fc8af30b6a) (w 0x90c316837694af 0xb41f88093096a 0x42c47c890a702de 0x14e40c981331962)) (q (w 0x137c7948c990622 0x148c29c84b594ae 0x83426f8f291932 0x295e0f3904118fa) (w 0x94c2eb8e0d06dd 0x42ac38b840f04b6 0x2b74574839d1f22 0x31f452b81ab164a)))) (q (q (q (w 0x149c29185392082 0x137c794820d0622 0x9f478c431183ce 0x109c2fc882b0baa) (w 0x3abc0e045278836 0x1c5e0998b9302ea 0x295e47f81e510c5 0x29a65c3862915b5)) (q (w 0x175c12187931375 0x1e4e5c38a6908ea 0x2c960c483272059 0x2c943ec84e70f25) (w 0x354444d88ed10d2 0x83428387350cfa 0x25c20d842703ce 0x110429790411a3e))) (q (q (w 0x1e4e188909f1d1e 0x8343c98aaf2081 0x3afc6bb82548f27 0x18d459182d70a66) (w 0x126c24c8b17186a 0x347c2978adf091a 0x3bd212acabf047e 0x123424c8c351646)) (q (w 0x1e4e29e87928a67 0x2b7c5ccc49915b5 0x2afe55f909f0a5e 0x2d3263fc5f92145) (w 0x3bcc75e4a07940e 0x17e44158c7f0ba2 0x20ae68f841b084e 0x310408290850bad)))))) (q (q (q (q (q (w 0x4da534c03714d2 0x427c3518a6915ee 0x20ac68f841b084e 0x3a3c3c98b750a5e) (w 0x418a09bc1e70622 0x3ee4779814107a6 0x4dc35085d10baa 0x14bc213841b1056)) (q (w 0x3a3c0f3904116ea 0x426a09bc7930622 0x2c3467141e791aa 0x7940f388d90b3a) (w 0x31f41fa883d11ae 0x83429c8ebb1932 0x79e09b885911aa 0x23740f3853d0c5d))) (q (q (w 0x31f425a41e7826e 0x14e429184df1932 0x2bc43988d5041a 0x1dda188c13703ce) (w 0x184c37585610b36 0x10842fc85270ba2 0x1f2225ac41b084e 0x148e4458b2514a6)) (q (w 0x79429184b511b1 0x21cc2838d1f107a 0x14cc12a8044896b 0x14bc56f8441157e) (w 0x3a3c46888d7096a 0x23541068311213e 0x4dc42c80af10e6 0x21cc1068aaf03ce)))) (q (q (q (w 0x205a0f3c0af026e 0x31042a789b715fe 0x235429c8ebb1932 0x1b9461e425590e6) (w 0x210436886b903be 0xcc419787470bbe 0x40b45a68aad063e 0x20ac46c43118512)) (q (w 0x42cc3e48cfd0622 0x234c283888b1096 0x234416988df102a 0x14bc68f883d1d1e) (w 0x79c5ba820d04aa 0x3f6409b80af10e6 0x23442978d1f107a 0x21cc0f38b7504aa))) (q (q (w 0x4de057820d026e 0xe548098b712119 0xa242b9870b0ed6 0x794575887d0b3a) (w 0x31f404b83f510f6 0x14e442788810652 0x46433841e790d6 0x190408cca011642)) (q (w 0xb644e0853903ce 0x2bc09b852910f2 0x16745438d4c83cf 0x220439a887d1a26) (w 0x25c057879b0102 0x2c8423e420d9cae 0x8343208c371402 0x25c1fa887b03ca))))) (q (q (q (q (w 0xb640f38e5712f6 0x21e409b85391382 0x1bea0f3c0af109e 0xa4426884d30e22) (w 0x409c6478747051a 0x14ac43e859d169a 0x200c43c85070822 0x60c440886d10ee)) (q (w 0x430443d88750fc2 0x2c3a106c0af026e 0x176c2f1887d0b3a 0x83429884990d32) (w 0x1f84860818310f6 0x79c43a81370a0e 0x2204427886b0652 0x391409b420d815e))) (q (q (w 0x18342b9876a84ab 0x21f4221859d0512 0x395c04b81e504aa 0x2d9443d886b1102) (w 0x21d4106884f015e 0x83629e80af03ce 0x95613e8f151a25 0x1efc35c8f8f1c01)) (q (w 0x409c306817d0ee6 0x167443e844304aa 0x25c29581e510fa 0x141c2208e570a62) (w 0x30ec43a888110f2 0x4dc860887b0fc2 0x79c427853d015e 0xfd212ac20d015e)))) (q (q (w 0x13941fb428d9c4e 0x64474d8bd50692 0x954057887917fe 0x83629e8137041a) (w 0x190461d8cd10299 0x3b4c587887c829b 0xd342cd85b50bb6 0x3afc50086711c46)) (w 0x2ffc8358adf1642 0x21e4283814d0a5a 0x38cc61b864110ea 0x29b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,1188999232510689289),(16,411078048925814595148352666896638757109794),(17,164713781428663573040849659881202540625954),(27,4929195053208780138374133886337174),(34,123160269013145),(37,7822338328240803946633),(39,72846562074686396581355654),(40,4564091869069705184797558127599756),(44,309519165554813896897805541390),(46,66498447125093785481150608),(47,9003105606937009897652),(51,8486344547653771288715),(54,106115153797167),(55,9335174031210079281335),(59,1004403328727646255),(61,810742502202146832),(69,8781442908838773792903),(75,1425454),(87,133605495595067),(90,68623707732133950399835851584589807650),(94,74962256289212361784475745),(96,67103352950434546278785162),(99,116010826260627),(101,133056746307754),(103,869294244422115472),(104,8117382631936224346265),(111,76473745663680668939780273),(121,1585333595798208585),(135,136354341593271),(138,34155991790799199368519694),(139,549711876369395236912143474828),(140,23112771415228089496831324527940940134085937348800),(154,8965991420965426520198),(155,1135040711592960194),(160,1094477526137757831),(161,68915671629080378624761991),(166,42041886288395840839540955146714824762),(209,614076596982460083579682824349),(223,873790146729820294),(224,873792345753075846),(225,873796743799586950),(226,124804368777350),(227,134702725243055),(228,14905419600110310195234),(229,873791246241448070),(230,873793445264703622),(231,873797843311214726),(238,107214464712872),(243,73450545571835619831136438),(244,117661771554950),(255,819750800968704134),(256,1035927981531660455),(257,131953878524016),(258,1035927981128999046),(259,12987016787981838319645),(262,74962366929140559843377334),(263,93698650647388621143105574),(264,127008090284167),(279,1342104577746755594),(281,4929100957977402469016370397888576),(283,8412557571358463312011),(290,837765199746654346),(293,139104395927753),(302,130302598029450),(305,34155991790799201516257294),(312,1076466425558990991),(313,55012618834602977764950150),(322,13577348635934796931113),(326,73450766937268104442855598),(327,11806208971389213605905),(349,1080969475564880016),(350,299615645646426766220475121711),(354,11289920815357093109778),(362,1094498968694874259),(364,76472970819354333613318338),(365,1089971177462849682),(366,9150666047630171045977),(373,1950157048700657686),(382,134700644655253),(410,102816619602077),(429,1116998273120780440),(431,1116994424628682904),(434,106115154485408),(436,869290946692645017),(453,2515266397298923014271456770277404),(474,139104597450925),(486,436896997509955606),(487,8966144543353965183130),(489,968376736571383955),(490,12027736550504451858438),(493,1589827299216908370),(495,126458200129735),(496,117661167575174),(497,126457260597382),(502,123159598211216),(517,1080963972637270070),(518,1085490119501545617),(519,13691871370),(521,1616854395612930118),(526,130857051988138),(534,1139534965505482925),(542,1008906933858443360),(543,1121528812863299737),(544,69521425977623634031214786),(553,8892357580805304238225),(556,7158165463548002771082),(559,626472924476817989062301679784),(562,8523395679932774531207),(566,12323911278598405324870),(569,133606166577325),(571,117661972979858),(572,133055135768722),(573,1121523865060974759),(577,4114740689619022274366627751609853525120000032),(583,138552827142230),(596,1121530463943147702),(598,14564352151),(600,139104933011692),(605,1855518784363036704),(609,702640713217089569),(611,1139543212178292912),(650,138553498763357),(651,122408351372412926619615298),(652,123314123386407213708361757),(653,71939646596776410226499778),(654,1121529912375025817),(655,74962256293718160435437736),(661,344406966321081347120323441844115306201244),(666,12987016787981636993041),(673,106394327428017445808078936),(677,299616551934913576221182001177),(679,8191327264457543311495),(687,824256049930616982),(689,23757471843),(691,16242229475),(692,5030592245946530068857430998073478),(697,1042418959786412277015595376678),(706,34155991763778151293124625),(707,5050916748534422449210336013197495),(708,128106460790951),(709,134156727894211),(711,130857454854339),(714,626472924366146514227314466984),(719,626471111014274568678329123010),(722,67708036959933376402341984),(723,132504238899374),(725,9335124487766021906632),(729,596756016009306079611418329248),(732,72846377841457033391915177),(733,75264524673638461812965552),(734,9187550532427432263849),(735,1080992019110232232),(736,1117020816129196200),(737,1117024664621220008),(740,1396214294466838550),(743,1121529913448792245),(750,7121262966551994310710),(752,1585381974309797920),(758,1071969424813433002),(759,65288783422209257534333078),(761,1945608371244236832),(763,1135039063399170220),(771,564557181985426464443366473896),(775,124259780608138),(783,931039112868091513011654033446),(784,1819518576525467666),(785,68611004897670781668360230),(786,13208337187767973240879),(797,1094504467327066306),(798,6288141257870824601636739226157103),(799,13724936101522781667380),(805,5030631860934739919242770175426704),(806,41875712499085784736389143178505289872),(809,1117027414004564148),(810,1117027414004367540),(811,623997044361407791257462669479),(812,1135043461982617780),(814,1020120928945452853645913292880),(815,1020099166546597742856454406176),(820,8523413698179507732623),(821,139104932995265),(823,131957033476281),(829,1089970077414260861),(833,133053793386560),(837,37783248837967956473675808),(839,97020909219052508233990176),(840,37783396393906147640672288),(841,7627097172625338603273428251639856),(850,14351864145614343323654),(851,4464580488031405129753),(852,14315123789751604543522),(853,2312442300355490579888528234397714),(854,76473745663680668939780263),(855,15089733908562725388294),(856,15089887040847405711394),(857,1508763056686546982),(858,34155991687204313848217632),(859,2810167),(860,3547439),(862,3285257),(863,3350793),(864,3318029),(865,3481873),(866,3514641),(867,3547409),(869,3449113),(870,3547417),(871,9150548933144977547322),(872,14647165183078376472610),(873,1004405532986228875),(874,1121529912039489715),(875,11437787536557365993494),(876,999895335282360465),(877,783706608773414958),(878,3186987),(879,534854176828936409132123234440),(880,3219821),(881,3219755),(883,564568668182809485254904529056),(884,2629935),(886,3481903),(888,34155991687194967395319822),(890,1040428282691272873),(891,3055923),(892,2892087),(896,3547447),(897,9298028306845622304814),(898,106115221545129),(899,80273610948675),(904,3547457),(905,3252579),(906,1540287703315832854),(907,549710364363692096121757352074),(908,74962293182703810289180872),(909,15052993570294320398402),(912,999899733127544985),(913,8965991420966634496134),(915,3481935),(916,3514703),(918,62871706699349633019265160),(919,4612122915974116999197),(920,1139547611231781084),(922,1974494),(924,3383643),(925,14942313105852063088706),(929,1139543762806636745),(930,1135039060043497647),(932,1035908187906162790),(933,1089951383434608754),(936,13023869747030877724719),(937,12550774938),(938,31435871654542306642878486),(941,74962367014717751138296006),(942,136902151168176),(943,1080944184179867760),(945,72846193360509896198996128),(946,1139543210836107409),(947,557138004341028355302605987873),(950,13208413754460270772294),(951,1116972981198831736),(954,1026919682966642856),(956,1116995522328051832),(957,9335169525410422022298),(959,36573843362462369485094944),(960,11745411211),(961,16644522104),(962,133603213631645),(964,4316799350066922192914),(965,130857722667147),(966,1139544312227045589),(970,5111756551216299013700069774164103),(971,71939646596776408078729384),(980,954862089062776981),(988,684627416971264024),(1005,122408203798455938494070850),(1006,1049464069583937707),(1021,9335137992517187346592),(1022,123709823844560),(1024,549700389471148537887999868982),(1026,102264380407942),(1028,864771402066083904),(1030,1008911879848984609),(1031,8265105217604838694970),(1033,7896048721899956518998),(1035,80273610948698),(1037,1008886590141939808),(1038,8302034749395301539980),(1039,824256598411174023),(1041,1026919683100868776),(1043,11806208973589243494429),(1047,1135006073687965820),(1049,8781668103664690380938),(1057,53199119357155448965939336),(1058,16980541681),(1059,6288141257870824840332470433357874),(1080,1818670),(1087,16241868891),(1095,596756016009306079610210091161),(1137,9298275989428407902297),(1161,8855306445776984211505),(1162,1639378441399271468),(1163,864786795631353905),(1164,1504264404458881094),(1165,42041866001038708603197611320584765634),(1166,1026942225639678146),(1167,911181903773496907051444265040),(1168,3383655),(1169,2941249),(1170,132504104575136),(1171,31435871654537908059422734),(1172,9150621011627119288416),(1173,9150621011629736509529),(1174,69518842983037269615321177),(1175,3088695),(1176,9150666047626010296409),(1177,1139543212849660080),(1178,3449209),(1179,1445722007819452472),(1180,1445722008624889912),(1181,36574286156377732283760672),(1182,1121529913046130869),(1183,138553498271835),(1184,299616552525258935523852427281),(1185,1094502268303753416),(1186,8412692696941886718105),(1187,3383599),(1188,1544788004676763680),(1189,36573843403009611417452576),(1190,299615645461932312132019552281),(1191,36574286124865180886564896),(1192,13872496542763753201752),(1193,614090803816416130059610947782),(1194,12550815901),(1195,3088743),(1196,1103515514603790506),(1197,8892402600856377434251),(1198,3481959),(1199,100617260703894),(1200,3023183),(1201,37480722217142522764345388),(1202,307042076661049923723839471650),(1203,102816082608270),(1204,11142297321521979711530),(1205,837768498281513051),(1206,1139543211440177346),(1207,11806425149669892284448),(1208,106394327265865868990152736),(1209,8966144558197707735208),(1210,15973843139),(1211,12987016787981636935697),(1212,68916963040788673358667911),(1213,8302034751047320739985),(1214,8965991420966902775942),(1215,123706803404945),(1216,648567828726947869),(1217,11437526296992653131814),(1218,9298276039463032791218),(1219,999917328803635350),(1220,36574286196931021798826006),(1221,132502896615563),(1222,34155991790804699544371238),(1223,139104596893867),(1224,123708011364494),(1225,139104396050640),(1226,1121523864993988761),(1227,1139547611231568050),(1228,1139543212849643722),(1229,9334921798841869369497),(1230,123709018415257),(1231,118208238657678),(1232,963850593868234838),(1233,3514721),(1234,569519521387187744467288481926),(1235,1445708812874547232),(1236,8892344075504450085024),(1237,2951812344557387202574),(1238,255041945181136770822800809998),(1239,3449143),(1240,240188176272891670371462545434),(1241,7084391982655930638369),(1242,74960116241692341310070841),(1244,279803768687221783065086132253),(1245,1134987379708313724),(1246,837755852756664378),(1247,594245071879327059109264850984),(1248,9335079445721964413122),(1249,1139531664957218976),(1250,8781690611216795689130),(1251,1445681871819423761),(1252,8264843986837359870045),(1253,2072805),(1254,3383607),(1255,73450139590326567721648266),(1256,1400655221998616608),(1257,19647073926779507122053142),(1258,8412557571358731878568),(1259,3449175),(1260,3383639),(1261,3088727),(1262,73450729886136376067539078),(1263,819735405792378934),(1264,3247018815225808371782),(1265,106114617548960),(1266,9150548936445525671993),(1267,1040432131183337622),(1268,9150593984536427307062),(1269,29319845722928921377816598),(1270,9187573042176412975271),(1271,9150593972441799458873),(1272,869297544769192109),(1273,963869287847886934),(1274,14315123807345938333762),(1275,7121285487298574753916),(1276,1040432681274704047),(1277,999895335282360459),(1278,999887088743817363),(1279,999901932352118931),(1280,1139547611231617208),(1281,15973753047),(1282,12550815883),(1283,1364652816010543136),(1284,1589797059895279630),(1285,6491118844266153468700924303376398),(1286,133605830647955),(1287,67103315912804819283296390),(1288,102814740168794),(1289,1071959527463968934),(1290,999901933358727307),(1291,122060220686486),(1292,129755929600175),(1293,132504104665263),(1294,626472924476817994559859818664),(1295,133606502359210),(1296,3383631),(1297,1121530463204548777),(1298,194069171585038),(1299,9335137991416534663313),(1300,1139547611231748312),(1301,4564091870279516556214114538356800),(1302,1085494517078286505),(1303,2941271),(1304,123708011618457),(1305,1040432130981970062),(1306,130857387450534),(1307,13208413754460270542886),(1308,121508115734677),(1309,116560246309013),(1310,16309330130),(1311,74962293218737005958398120),(1312,102816619602090),(1313,623997044361407791257462661287),(1314,126456924520550),(1315,1085498366644265136),(1316,3481969),(1317,1134987379708313691),(1318,1139544311555645621),(1319,8486331036855090684078),(1320,11806208971939372072977),(1321,118210050629785),(1322,9335065932723790733506),(1323,8855473083357954695207),(1324,1035929631336022183),(1325,999917878962053270),(1326,1035877396009836583),(1327,1035927975893524519),(1328,12550750259),(1329,12549775403),(1330,102816753819802),(1331,2028448957264014187361744988487686),(1333,1693488165703065656),(1334,54408008319310178454085665),(1335,842258352066740240),(1336,13208332681418425950255),(1337,455616342022563348727372857480),(1338,19647258394225192691040270),(1339,1116998270905163831),(1340,8781690634856362746022),(1341,7158178974345274146950),(1342,13872496542762075086873),(1343,1585388578895831128),(1344,130857051578507),(1345,72846562344933164576014480),(1346,130857051480203),(1348,96718529974000387191210001),(1349,8966144563145510060200),(1350,9335147005764091469994),(1351,1071979318941679784),(1352,12550815917),(1353,299615645646426766220542205984),(1354,12655605966224877092920),(1355,139104597450972),(1356,1139544862452252840),(1357,1117027414004408500),(1358,1445686270402904086),(1359,139102986346675),(1360,8523269561548874842287),(1361,188030850195478),(1362,1071952929991499918),(1363,16979501165),(1364,16980344941),(1365,1085497268072218825),(1366,34156139337732941200875552),(1367,968380585466093725),(1368,85770296369245),(1369,8264825944947636494359),(1370,123708011397270),(1371,129757540114602),(1372,9298122867041077305433),(1373,1080959577744744497),(1374,1080969473349263407),(1376,138548666392600),(1377,3449191),(1378,4908892834447809662257727370649746),(1379,1026942225639629000),(1380,614091106047893552814687387848),(1381,9039931536143424225474),(1382,8412728726839155589314),(1383,1013431976714698909),(1384,9187505493132019597506),(1385,1116998273120706712),(1386,84122774093878),(1387,623997044361412295409798979800),(1388,13872496542762007986201),(1389,9187577558973267247304),(1390,1121515067424448672),(1391,9187505488733838868674),(1392,14832722058),(1393,8486326530506415587462),(1394,69521425806464304645562502),(1395,8855306449626147848336),(1396,12550643851),(1398,7121280982050149761170),(1399,564568668182809485801707192465),(1400,9150454355355659141272),(1401,8892357587952331268290),(1402,999887088542425227),(1403,1094506116325793975),(1404,1094477526070509718),(1405,1013431976446238880),(1406,74961702850856956909060248),(1407,1094477526070411403),(1408,1957934),(1409,1013431976714641568),(1410,139104060383445),(1411,123705394077835),(1412,119311374540951),(1413,702645114417979425),(1415,4169450606599229636640),(1416,123709487784078),(1417,133603213631642),(1418,783707158931955850),(1419,133605831188693),(1420,102814740168732),(1421,123707608735891),(1422,71939646596776410427867330),(1423,12986944727638752886809),(1424,1121530462063894697),(1425,136905573990569),(1426,34155733486830477375823897),(1427,133605831123122),(1428,16107044923),(1429,8154384215269987958920),(1430,18112759891526742782501742838389424141),(1431,1094498968359362743),(1432,8302034753246612430993),(1433,247615514129584100224161562642),(1434,134156727935186),(1435,76473561164708137047490754),(1436,9187505488733100589209),(1437,9187564047074940551344),(1438,29319698144468883111936022),(1439,106115221397657),(1440,101167352037529),(1441,8412728726838417309849),(1442,134702725243050),(1443,999883239983292558),(1444,1099011914909311159),(1445,1657386792527863856),(1446,1585329197751697440),(1447,1121502421899804825),(1448,1085495068646342861),(1449,2515308503280075497729613917339700),(1450,1121528814205984976),(1451,8191345248616529952907),(1452,76468727491670855400153120),(1453,12322934004627232448586),(1454,707149264204210315),(1455,3579064711052293357600),(1456,1544765462205054998),(1457,16980345005),(1458,1892574),(1459,106115154485424),(1460,122056529330315),(1461,9335174029561080512725),(1462,1657386792527921249),(1463,13577348635934797389921),(1464,8302034751047320412305),(1465,7895891089862395871265),(1466,1094496219781619895),(1467,29319661219450040407744537),(1468,133603213631658),(1469,16980541613),(1470,100616656593031),(1471,133052987965608),(1472,11806479192865622130720),(1473,3514711),(1474,8965991420966903046278),(1475,69521425955105635693035714),(1476,139104932823221),(1477,96723215973969593341706272),(1478,34156139369260889183813712),(1479,8191327234217752035463),(1480,1121523865061089449),(1481,8191322745461800026247),(1482,616567892894588977933727752392),(1483,1121520017039089872),(1484,75264487744115471537578184),(1485,8486331036855090659496),(1486,7158178969948368552070),(1487,1121529911972389045),(1488,1540287703315832914),(1489,1085468127255675049),(1490,124806851911818),(1491,123709555318977),(1492,12322934001328429162566),(1493,7158178974346683564166),(1494,131402378166411),(1495,36574286156395326617550880),(1496,106394622792095407274688544),(1497,96718234826095207838384153),(1498,101167352135815),(1499,42041866005991375380898857647121031362),(1500,1532043),(1501,1099011914909532372),(1502,1013431975707648145),(1503,7158178958401818673286),(1504,4888650045273050160963861810184224),(1505,16175128798),(1506,7121276478999942758446),(1507,1657386792527601681),(1508,101167352135827),(1509,133603012305043),(1510,1089973926376145066),(1511,1008912431886819375),(1512,1085490119702847633),(1513,76473450466229296280797378),(1515,8929300622291043270836),(1516,7121285480150943867004),(1517,18777373889419200718953653516160606242),(1518,73450729886136926427529384),(1519,12618009843415447429145),(1520,71938244396500788295458962),(1521,999917325514842247),(1522,122056059527303),(1523,122056529264663),(1524,9298167937122211668057),(1525,66498742309027761852973196),(1526,999917328870269063),(1527,1071986468854669517),(1528,126457192980614),(1529,1121529912375042229),(1530,16979435613),(1531,54407565547911714012545164),(1532,1139547611097399465),(1533,8412544060560386654376),(1534,118761685926041),(1535,9335079443521531822237),(1536,1135040711592960195),(1537,102816753819818),(1538,11806353092076122865689),(1539,599232500440079158687003467976),(1540,132504104468625),(1541,7084346957107501006992),(1542,1139547061408858291),(1543,1121530462131069129),(1544,1085498367919333552),(1545,1121502421430042769),(1546,1589832798117167152),(1547,133606502359242),(1548,16980345037),(1549,1139544311555875029),(1550,1139544311555596466),(1551,6774547661008049902727911199399954),(1552,8781523980229539086385),(1553,4464548965583463874585),(1554,9335079442972581363906),(1555,8117288054694580723851),(1556,1121528813870317752),(1557,1080963428250927248),(1558,1071983720075436198),(1559,16980517084),(1560,999917328870719511),(1561,1932097572362125344),(1562,1121529911972421813),(1563,139104933011682),(1564,1860043276859138130),(1565,123160135016604),(1566,91284893901607603404111910),(1567,136902151168160),(1568,8966117537701804040339),(1569,1094496769738989715),(1570,9335137994166119268546),(1571,8892402627796627038377),(1572,1035930174715650106),(1573,12953452701),(1574,1094477525197996179),(1575,4169450606599229603872),(1576,12987052816778589241376),(1577,133055471313042),(1578,1876093),(1579,34155991763780352531103776),(1580,12953518113),(1581,284755528881373903497283764246),(1582,8965991420965225054342),(1583,9150621010532305518689),(1584,11437373169657520111641),(1585,9335079445721360433346),(1586,1139547609419407541),(1587,9187491965288492302489),(1588,626472923923402159352547131552),(1589,139104530170037),(1590,139104530301109),(1591,4888650044064862661540323073261762),(1592,1121523865061171369),(1593,34156139337730741036646417),(1594,34155991763778153507848224),(1595,999899733328863374),(1596,132506319282349),(1597,74962367014717751138255046),(1598,15101255855),(1599,132505983885485),(1600,819741454247182390),(1601,76473745668175471400386712),(1602,1013428126947156118),(1603,4612122915974116933661),(1604,1116992773347090489),(1605,648596970684858415),(1606,102816284008602),(1607,5030592235062102064729209459638304),(1608,873792346357121158),(1609,133606166577322),(1610,1135006073687965787),(1611,102266796220470),(1612,8412728729037172129949),(1613,122105197422654854925770786),(1614,819754099772031030),(1615,139104060448981),(1616,133605831155925),(1617,132502896590993),(1618,12550791322),(1619,133606166700245),(1620,1085463729074946190),(1621,119311374639250),(1622,8855473062466562695215),(1623,8781695141208057569449),(1624,123707608768654),(1625,100615448510550),(1626,133603213615274),(1627,1071980969752608906),(1628,1139544862452531371),(1629,106114684625049),(1630,106114214731921),(1631,106115020095641),(1632,106114483224721),(1633,133603213394067),(1634,36573843430029008950460454),(1635,36574175471422335722389542),(1636,139102986313901),(1637,1049465169229701263),(1638,79170877382671),(1639,1121529913046163637),(1640,9335151502766246666396),(1641,106115221553297),(1642,9335169526511208620205),(1643,12550750355),(1644,869296444452053046),(1645,1103514961828012178),(1646,4827785482278861670450123736801302),(1647,999905782454812826),(1648,132502896615566),(1649,8855085730907570954278),(1650,6899906535768877908119),(1651,8929224049000266719367),(1652,8265109701964690702432),(1653,968380584526274698),(1654,8966135548799832473746),(1655,8486502191235264069775),(1656,8486502191235264069766),(1657,1661894790738673720),(1658,1040432681274695830),(1659,71938244391981243870298246),(1660,118207634554970),(1661,71939609680754869359984774),(1662,864774697849143329),(1663,1116954837042126938),(1664,626470506071753915196482322577),(1665,72542670417323005469524112),(1666,11142297321521979711502),(1667,118210050654355),(1668,8781690629910171271334),(1669,118207634554904),(1670,1134986279256449039),(1671,75264524606063576010268817),(1672,1139544861177446556),(1674,15369437304),(1675,11031603344631304355874),(1676,279794095952418218034696757270),(1677,11142914363602015477798),(1678,1612413468081176614),(1679,121509793718447),(1680,1080962878159519856),(1681,132504104665261),(1682,1049460773398061206),(1683,1445686270402904102),(1684,11142297321521979711505),(1685,12953518233),(1686,1071983720074961031),(1687,8523395679932774949014),(1688,7896075754493575372886),(1689,963870386017198219),(1690,15436562534),(1691,873799495061913738),(1692,8486511180284925698087),(1693,9003020029747459407968),(1694,84122774093914),(1695,139101979648157),(1696,8929021365024385925136),(1697,999901932352151702),(1698,138551350747200),(1699,16913006656),(1700,16913268832),(1701,1504258906229702670),(1702,1657386792259026961),(1703,16912924726),(1704,16913399920),(1705,138553900974171),(1706,1008885488952279121),(1707,138550679658550),(1708,16913317990),(1709,255035295166715121084143968278),(1710,13577312604388260847663),(1711,1089970077414260850),(1712,1504264404458881038),(1713,73147133340642768407642226),(1714,564559297937638673671957897362),(1715,837768498281513018),(1716,999895335282352263),(1717,71939498793112749145948328),(1718,12550750347),(1719,8781523980229606236330),(1720,8781523980229606236333),(1721,139104865894573),(1722,864790096045736000),(1724,824256600088977543),(1725,864787345521631296),(1726,1085464278964977830),(1727,999901931882307726),(1728,873797845257437327),(1729,8892204438074592379026),(1730,8855301930079440609313),(1731,36574286124867380446691360),(1732,864793943195304000),(1733,8781690634858845749382),(1734,1094505566838505638),(1735,1035945574924869696),(1736,1094505566905884838),(1737,1071958427885191337),(1738,139104396050608),(1739,1860043827621675046),(1740,121510397894802),(1741,8486322008206566809616),(1742,2454458798286920979104228333199374),(1743,72241508914100322320957586),(1744,1139541562776576173),(1745,1139541562776477869),(1746,139103388950701),(1747,102816082665626),(1748,1008891537675518010),(1749,123705327009934),(1750,1117025214175510701),(1751,1585329197751664672),(1752,9335115457474271305909),(1753,1116976276981891161),(1754,299615645461932298936269348881),(1756,36574175471427282584936465),(1757,1982650),(1758,3579082722150455705617),(1759,9187505488733570433170),(1760,999917325514940563),(1761,8302034744997255028884),(1762,73450730043779953600913542),(1763,96217066496016),(1764,9187505475537685807239),(1765,124257364729994),(1766,8929264569304701395113),(1767,127558852591782),(1768,138548934877277),(1769,122058341351563),(1770,76170628670472686065156252),(1771,842274847291949210),(1772,549704016949678240965627871370),(1773,435806883542358030672054009992),(1774,819734300642893839),(1775,12483428368),(1776,869297544567840928),(1777,55617118610871343442477204),(1778,7195099482442733838508),(1779,842261101517365390),(1780,1134986279256858705),(1781,1071980969685639343),(1782,29319845718421472788291606),(1783,138553297805468),(1784,9298172445125053251740),(1785,1071959528067948713),(1786,1121502421899878560),(1787,134156727574675),(1788,1085470326346080422),(1789,36574175493945280184918033),(1790,8781690634856295686279),(1791,8412728724089973784721),(1792,118210453250190),(1793,67404772608979124358602918),(1794,9335115476167445512386),(1795,132506319184045),(1796,13577348635934797389872),(1797,963876434941231120),(1798,134705611301043),(1799,65289410570967669760229521),(1800,13577943169909817737264),(1801,76472675166977817615663136),(1802,12550750365),(1803,1121528814205984944),(1804,139104395796656),(1805,74962293209714411527602344),(1806,139104932954293),(1807,136902151110825),(1808,596756016009306079611686912194),(1809,139104060121269),(1810,130857723248844),(1811,133606166700233),(1812,1121529913381609641),(1813,614090803558139179633424572587),(1814,71939609680746622150295702),(1815,31133049948863736691679246),(1816,589328374371474593181169139854),(1817,139104933011687),(1818,75264229494205887253414082),(1819,1121502422369714342),(1820,1008889889078911009),(1821,9150548930945954291766),(1822,74959009283906837427200087),(1823,1121523865061171383),(1824,1008889887535603799),(1825,1117015867252736089),(1827,614091709994231467421266542739),(1828,12483493912),(1829,1597626),(1830,8929233021562488823895),(1831,106115221545133),(1832,299615645461891771488432029721),(1833,8929061902373466046630),(1834,1013431976714764369),(1835,1818799),(1836,8892344075503443116185),(1837,1071984816164249742),(1838,15906619563),(1839,136904298733721),(1840,12550840467),(1841,7158178969947227742342),(1842,15503966383),(1843,67707852749232456374354064),(1844,1008925627905581208),(1845,12322888965331752443921),(1846,9150454355355390812312),(1847,9298276039463032750258),(1848,74960559017599351705911430),(1849,75264635363083714307678358),(1850,14027415690),(1851,34155991619645371098333201),(1852,6789212565475876470904),(1853,1949925),(1854,599232499111769452597506064552),(1855,132507124932784),(1856,1135033558256771143),(1857,101167351849095),(1858,999899733328896147),(1859,7084252339176946802713),(1860,133602945056915),(1861,74962256325246109491724454),(1862,9298276032309361516649),(1864,999887088743727243),(1865,13208413754460270682150),(1866,1099011914909589718),(1867,864776900026572833),(1868,8781713152855103619244),(1869,12953518237),(1870,13614242124081880907846),(1871,9298240007917234651306),(1872,9150675058121249792105),(1873,39549157744366023161490262293113553030),(1874,16913416378),(1875,13577348635934461534225),(1876,15101075640),(1877,132504104444049),(1878,86321931640974),(1879,12550594707),(1880,968375087236792473),(1881,8892402627797902033067),(1882,76171477315281164759933111),(1883,7084337934513203847201),(1884,569521333742904006832356163752),(1886,73450729886136926427553966),(1887,124806650757288),(1888,12550815787),(1889,8412557571359201657000),(1890,1026919682631073959),(1891,1089950282312196177),(1892,136902151102633),(1893,9187451429043555442858),(1894,106665178693807),(1895,13023910282176974159889),(1896,1139547061408858292),(1897,7084387477404552478753),(1898,1067478468093370536),(1899,1445717609303179296),(1900,136903225057464),(1901,5050921702712394336472547949453512),(1902,1017916331868340363),(1903,1071980968007803050),(1904,9298240007917234692266),(1905,122060287959235),(1906,1040432681274720431),(1907,69823878640316744065187990),(1908,73450766941771153106346118),(1909,13208413754460270772262),(1910,1013416031379914905),(1911,1013416030842986649),(1912,8375664084311025746090),(1913,1121521114201645228),(1915,810742502202212376),(1916,824254950418882710),(1917,102816082665619),(1918,1026919682631098536),(1919,999901931882307729),(1920,999895334812565649),(1921,1139547611231748280),(1922,14362820694),(1923,16241590296),(1924,132507124932816),(1925,139104396001450),(1926,1008905284121591904),(1927,9335137993064527020204),(1928,1589797059895312398),(1929,9150620988537844391975),(1930,12953452689),(1931,133603213631661),(1933,999887088542408839),(1934,11806425149670160719904),(1935,123157785583712),(1936,11437247068317056942099),(1937,7932973744041330139274),(1938,102816753819805),(1939,15033172027),(1940,16711983320),(1941,8855301948225745174700),(1942,837769598330101899),(1943,106114617442449),(1944,71937986182620551457398954),(1945,138555110088899),(1946,1099011913835569335),(1947,279794095952431733781381193750),(1948,1116988926331912283),(1949,34154552733070276633559054),(1950,788217906056077447),(1951,15975425339125202829350),(1952,1071963376492871855),(1953,549710060877723473718491005014),(1954,7895994640765840269329),(1955,999905782454812829),(1956,14362239062),(1957,7896017208799139078230),(1958,614090803816416128956676489358),(1959,7896048723000072126550),(1960,1013431974969696413),(1961,14362320982),(1962,12483739702),(1963,122056327962763),(1964,999905782857687197),(1965,1121530463808970936),(1966,1121530462734844057),(1967,8892294512816187367510),(1968,564568668182813981154997411985),(1969,68917073752772812697968785),(1970,1657386792259166225),(1971,136902151151773),(1972,75264524651099022461124785),(1973,1094498968627724434),(1974,16175055023),(1975,34155991687204313848086545),(1976,1085473625216540847),(1977,98967590600794),(1978,97025631585535377879203872),(1979,1071952929991475249),(1981,117660227166294),(1982,139102986641621),(1983,13577312604388260708369),(1984,68917073752787108832157841),(1985,139104933011676),(1986,139102986379445),(1987,36574175471427282584993817),(1988,72846562277375322143342768),(1989,133057014005819),(1990,136902151151776),(1992,616563056637872157411526312093),(1993,1080990361923018823),(1994,963876435478102044),(1995,139104395854000),(1996,626466576952155204009168748704),(1997,1121530462734917785),(1998,8966189603542111928454),(1999,130855441146029),(2000,106114483200145),(2001,97025631585535375731589137),(2002,76473745663674069454094493),(2003,8965959893569615552647),(2004,72846193216372715340259496),(2005,1139544311891157173),(2006,963849490866233359),(2007,1121523314298642585),(2008,1139547611231354985),(2009,616563056637872164009267445920),(2010,968374535937212561),(2011,1360122824748253201),(2013,9150404794861318774800),(2014,16913465464),(2015,1982589),(2016,2064626),(2017,1135043453593067613),(2018,68915671624575129729958038),(2019,106394622792077815088644128),(2020,102266662387880),(2021,188022327369750),(2022,1094505566838562986),(2023,13208332681419566800943),(2024,75264524673617571024928937),(2025,9150593986187239162008),(2026,119311374639259),(2027,12987052816778924843040),(2028,1135013221251162159),(2029,131951059804241),(2030,102816216883354),(2031,702645114417717281),(2032,1135030263682064480),(2034,9664700432),(2035,10201571352),(2036,75264635291046463315312792),(2037,8781438404139701903502),(2038,8781492448434943303822),(2039,279800745413397015364444094489),(2040,16912678936),(2041,138554706690072),(2042,8781474434036165386382),(2043,1139547609419391129),(2044,9335174031210079502548),(2046,8117346603139205382289),(2048,1089957431285432411),(2049,133055269003350),(2050,1139547061072363632),(2051,1135040159085330600),(2052,1090003058870198353),(2053,74054860457265503704383520),(2054,12953428113),(2055,16242098262),(2056,918831641232777354),(2057,111230030679449967165710394),(2058,16242311280),(2059,1089950282311655439),(2060,139104530211029),(2061,1013431976714764441),(2062,16107651184),(2063,16241918016),(2064,1080969470195408960),(2065,2398346971401226027025),(2066,614085967522769794793001386134),(2067,4169432588352093552672),(2068,34155991763780351524462624),(2069,792357796324418850233786949664),(2070,34155733486830477442932768),(2071,8412557569709867106472),(2072,1026923531458674856),(2073,16913186902),(2074,16912613392),(2075,16241524752),(2076,1013431976714764481),(2077,8117436673482283974801),(2078,136904768684089),(2080,2064570),(2081,12886425664),(2082,1080966725309087856),(2083,8855504605810728960144),(2084,8191327264458147504329),(2085,15033909344),(2086,13023865240132715405329),(2087,75264487577461392254812304),(2089,111225640025575111036100625),(2090,206716307021912),(2091,1080980472493310064),(2092,8965991420965426512006),(2093,1103507265045233832),(2094,1035937327380496551),(2095,55616491367525793297227912),(2096,55617266144289887205113992),(2098,123705326944391),(2099,53198639728292136364368008),(2101,139104933011629),(2103,8855401009271242760281),(2104,1094492919233421465),(2105,1040455773703315625),(2106,999899733328797831),(2107,873798944500670602),(2108,80273610948733),(2109,10469466140),(2110,133603750527158),(2111,1116971880478531599),(2112,133603213631627),(2113,123707608670347),(2115,702640713217318928),(2116,534854175943384603354314457224),(2117,1139543212849643724),(2118,6862891440529069260833),(2119,9150449851754151936057),(2120,999917878961627271),(2122,864770299802632225),(2123,702645110793838625),(2124,4827785482278861670450123669446678),(2128,1121528811319795872),(2139,1121502421832769696),(2140,5387097863744825712655),(2141,131947905630289),(2142,68917073721253115817640089),(2143,68916963040788673559994503),(2144,626471110645348697702128959644),(2146,5132063720829625326867595944067266)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576210 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190461d8cd115b5 0xd2c54c42558cd6 0x2ffc5908fa50523 0x1904719814d04aa) (w 0x2bc43c81e7041a 0x14e45e1414d826e 0x115c0ce855c83cf 0x9561498e76841b)) (q (w 0x299a188c6cb0e15 0x21404180b309a2 0x260c18485a10a8a 0x27342b989a304d2) (w 0x1c24385870f128e 0xfd619481e5072a 0x15d4732828d0791 0x18ec60d85390a4a))) (q (q (w 0xa3609b85652182 0x148429285390b3d 0x15cc38543f7826e 0x26d40f2859d072a) (w 0x76447788f90512 0x270482b81db03aa 0x1eb223ec5210a4a 0x1c7225ac8ff1a52)) (q (w 0x10241ea822f0dc6 0x10d4133824903c6 0x20430582690866 0x15ca1eac7ab088e) (w 0x41fc13444d38b3a 0x12d41ea81e509a6 0x1c344a38a211492 0x2aec1ca87090e16)))) (q (q (q (w 0x127c85e820d14ee 0xf941e080970a72 0x134c38543d589ba 0xca40f2896f07cb) (w 0xf5446e88d711b2 0x25c29280af08fa 0xa341fb85391cae 0x20437843d5826e)) (q (w 0x1e7455e844708fb 0x167410684b5912a 0x22544e082d903ca 0xf5444888931132) (w 0xfdc29c8e57012e 0x1e621eac137051a 0x42f41068c891cee 0x1674144885f0a72))) (q (q (w 0x214443189c105b2 0xf54433885f10c2 0x14e472b80970a4a 0xf5609b828d07ee) (w 0x27040bb90bd0ecd 0x134e09b85251396 0x37fc42881e50969 0x225416c859d0aba)) (q (w 0x134c44888931132 0x148404b83d502ee 0x14e472b828d07ee 0x26fa1eac137029a) (w 0x1514079838109a2 0x3ce385873f0722 0xf8c01590911655 0x1e2433243e3897a))))) (q (q (q (q (w 0x36405983e30982 0x24d44d7863d0612 0x2af4141827f01e6 0xca40f283f504fa) (w 0x22c43f988ff11ce 0x141c48488f11042 0x7942b940f38822 0x25bc47289290e16)) (q (w 0x2d1a141c329205a 0x1fc83f83e381e2 0x29dc3a386b904d2 0x23ac789902d169a) (w 0x141c07982890506 0x40a2079cc3b015e 0x218443182838b3a 0x14ac079886710b6))) (q (q (w 0x395c2988097078a 0xa3409b85070882 0xe52079c3d51876 0x14f407943f59842) (w 0x1fcc0c188e681e7 0x2f946d4816e87ef 0x5fc3e587a701e2 0x14f40bb87ed02f6)) (q (w 0x1bc40f287de89a3 0x1ed41f1859d00fe 0x130c22187f70fe2 0xa2426881830312) (w 0x395c39a809707ee 0xa3405780f30a7a 0x1c4c3b040f387aa 0x15fc5b68563122a)))) (q (q (q (w 0x1d0414089211492 0x16745a690270e7a 0x104429581e5112a 0x110472b8531012e) (w 0x4dc343861d0a0e 0x226444988911876 0x5ba140c53d111a 0x1e740788be51b12)) (q (w 0x5f40c0853d0f82 0x2144446828102ee 0xa340a680f30fc6 0x167481340f387aa) (w 0x1dec5f687168503 0xdc457486a3170a 0x3cc0a6813306e6 0x253a079c53d026e))) (q (q (w 0x33044cd43d59b66 0x2b9c57844c38736 0xef40cf90bd09a3 0x17342e28a8c89a7) (w 0xb644bd84d289cb 0x1cd472b89cb1382 0x1e9a269c13701e6 0x239c3e589131b3a)) (q (w 0x148e0cd817711ca 0x149e5d88fdb1449 0x5dc293852311d5 0x152c3cc45238336) (w 0x41fc3d3878f1fb6 0x12f41e585230102 0x66c5c3877b02b2 0x395c57884fd02ee)))))) (q (q (q (q (q (w 0x65c5ec45238e6a 0x175c11c86870a46 0x3444213841b0c72 0x134c60d8c3b0a62) (w 0x395c04b84e5149a 0x5343518507051a 0x3cc557813701e6 0x35c44cd40f3829a)) (q (w 0x3ea2269ca1b0546 0x14f407944e5855e 0xb3414d882281e7 0x272c11f836f1ade) (w 0x149e11080de8a47 0x2872299c4411a21 0x4644e0454b9d7e 0x30dc2b8864109be))) (q (q (w 0x14ca08cc13701e6 0xa3432081191876 0x46629e813701e6 0x2b7c5008b230521) (w 0x46434c89cb084e 0x46609b80f30c82 0x17ac2e58c031d7d 0x19047d28b21186e)) (q (w 0x46425889cb17fe 0x3ce09b814d01e6 0x2c4c5bc854f1921 0x2d242bb89c105b2) (w 0xf2c241411985aa 0x42f425e9013211a 0x167443c8103041a 0x2d9443d873510fa)))) (q (q (q (w 0x149452a89c11882 0x21ac43c81370d0e 0x53605780f31102 0x14c4295828310f9) (w 0x43040c1887b0882 0x25c0a688751876 0x21e409b85071cae 0x2bc3f0886b1102)) (q (w 0xccc2ce8c8e829b 0x2edc3df8ed310fa 0x21ec2a790bf0982 0x2ffc43a8b6518be) (w 0x141c0a6852d0a52 0x21ac43c80f3026e 0x53629e80af1102 0x4dc08c8af71405))) (q (q (w 0x15a208cc0f3029a 0x13f401b81052102 0x2c4ee40379c8e 0x3dc8388eb10686) (w 0x14c41e28d1f006e 0xb4c08c8c3b2182 0x53409b8f1716ea 0x3cc0a6878501e6)) (q (w 0x14f408740378a7a 0x349201bc0f3006e 0x29544e086710206 0x14ca07bc8790c82) (w 0x190407b8c3b2182 0x4dc01b80f3015e 0x2c845f98d6681ef 0x14b48358bff15be))))) (q (q (q (q (w 0x3da08cc8790c82 0x3cc05781190a7a 0xc6207bc137006e 0x3c5c7798a01095a) (w 0x190403782d31e6a 0x4dc079803701ee 0x13044978950806f 0x79477188b31306)) (q (w 0x291441c86a10bf2 0x221c60b8a190ba2 0x5c59789df075a 0x18dc160800d0026) (w 0xec41d786310c72 0x154c57840f39172 0x47459f40f789c2 0x285c07b853109fa))) (q (q (w 0xee41dd83b71dc6 0x3dc35085d081ef 0x18c434a864101e6 0x21bc6008a4d165e) (w 0xdc1d883af075a 0x11046034037815e 0xc62057c037170e 0x3ce7e28ec31806)) (q (w 0xc4c0e1802d04f5 0x8846af40f785a2 0x24947c68d5e8233 0x16dc638411da142) (w 0x5361d8858a826f 0x39e2141c53b0d45 0x3e7c30b428d8592 0xbc10242918bce)))) (q (q (q (w 0x35f46658276884f 0xe641a58bcc8883 0x12b61a98d2a8907 0xd5a12fc23104bd) (w 0x2a8404b452b85f6 0x3c741c8831f04fa 0x3e242ae45338726 0x151c20a860a8a9f)) (q (w 0x1056224873d0ed2 0xe522b4c44d0139 0x94c08c458b9eea 0xcc412780208233) (w 0x1ae41ca839305d2 0xc4408840218e22 0x17ec59d431192de 0x16865aa825b0b3f))) (q (q (w 0x5ba2efc0091349 0x282a317c133031e 0x1d2a31dc7110d72 0x2d745f2816f025e) (w 0x224043874a8c7b 0x62c31e87ae8dc7 0x6243ea81830fea 0x3d5c3a5463d82ee)) (q (w 0x1ebc31e80e701da 0x60c0c587d50fea 0x3d646dd463d8312 0x18f631e8897116a) (w 0x1b9607680e70e95 0x21fa37dc1331b75 0x21c0b888db0276 0x6043ea87af0dca))))))) (q (q (q (q (q (q (w 0x5dc31e87f502fa 0xd3c1a48d5e8c7b 0x18f40bb816e8e27 0x1b8c09c8dba8e2f) (w 0x1bec3fa81810f5e 0x18f40bb871702e6 0x27e04f814e8c7b 0x1c5e2ac897b1931)) (q (w 0x154438ec14b014d 0x156c05181568aa3 0x326420085508147 0x125c051839c8aa3) (w 0x23a438b855b1bfe 0x23dc45a81770c7a 0x18f447487170aa2 0x28e47b88b502ee))) (q (q (w 0x156c6ff84972075 0x23dc45a81770e2e 0x3f022a8c63d11d2 0x28c2a887178a52) (w 0x156a051c63d11d2 0x18f447481770e2e 0x37fc050881c8aa3 0x23dc45a80a30aa2)) (q (w 0x28e0bb863d11d2 0x2b3421286fb02a9 0x247431e88e902ee 0x1d2e47b88b50aa2) (w 0x18f447481770c95 0x28c2a883f90c0a 0x3546e1474b8e96 0x13a42128155025e)))) (q (q (q (w 0x23a40bb8f6715a2 0x22d42a8891d0c7a 0x1720aac74b11ee 0x1d8c2d98afd092e) (w 0x47449288b511ee 0x18f44748155120e 0x23a438b81770146 0x1c5c474405d8c7a)) (q (w 0x38fc08740a38c7a 0x1740518558823b 0x17631e88e902ee 0x37fc2908f7d0ab1) (w 0x23a40bb88b511ee 0x1fd40bc87af0c7a 0x29a051c05d0faa 0x55609c807d0dc6))) (q (q (w 0x10046dd8cdf1ba6 0x15742ad89c10a4a 0x3efc487900d0146 0x23a40bb88b511ee) (w 0x1fd40bc87af0c7a 0x48a02ec7d500ba 0x3f02051c5591472 0xe6c02e83531ae6)) (q (w 0x1c4c1cd455182ee 0x1760bb805d0aa2 0x13c40bf8b710f5d 0x23dc29489c10fea) (w 0x225c31e88e9116a 0x3e022a8cfc100ba 0x18f447488b511ee 0x109408b46e38aa2))))) (q (q (q (q (w 0x1b8c3d7817f0fea 0x156445a88f71686 0x18f4474855102ee 0x5dc2ad805d112e) (w 0x1bec2a8863d11d2 0x1b8c3d7817f0fea 0x1fd208bc05d112e 0x45c3ea817b0e2e)) (q (w 0x18f4474805d112e 0x125434d8fc08aa3 0x3d842a8855b1bfe 0x6140bd87af0fea) (w 0x17444b81170faa 0x23dc0bb863d11d2 0x8fc552405d916a 0x3b5c4b741178c02))) (q (q (w 0x13bc03688e88aa3 0x21245a28a9b17ae 0x18f635186010b8e 0x1214178844916a5) (w 0x15242a285a30d16 0x24d44d186670cca 0x25bc188870b0e1e 0x1f52224c2890666)) (q (w 0x1a6a242c189008a 0xb12345c4950926 0x3c7231fc63f0dee 0x65c0b746e38712) (w 0x3e5c70c8e048def 0xa2426389068df7 0x3f0445a88f704fa 0xc5c07b831a898f)))) (q (q (q (w 0x1c5e300823f03d6 0x103a3a5c8f713a9 0x1dde50c8d1f0f16 0x1a842f58b630ea6) (w 0x364c36987168ef7 0x1a8445a874b03d6 0x36ec7e0877b047e 0x121624288e88da7)) (q (w 0x350a3a5cfaf0acd 0x207c571477b8326 0x7dc16881be8f0b 0x1db23c4c31b0632) (w 0x180c2cc478b92ba 0x369c55280108f27 0x7e42cc47e3847a 0x1de03b888c8b33))) (q (q (w 0x14f40a08ac50635 0xc6240ec1010272 0x149434e481f8672 0x4d609a90589057) (w 0x20e623184691a75 0x1a842db8a230c31 0x212e59c843e9083 0x113c5a885ad2189)) (q (w 0x2f4a43fc3bd0786 0x10e421845b98b72 0x193c711867491df 0x440058ea2921f) (w 0x3bf24a8cce11227 0x2f324bdc355069a 0x17ec2c749a59806 0x38442849b58b52)))))) (q (q (q (q (q (w 0x322484749b78f82 0x6746ff855a937f 0x6741068f9893ab 0x287606b81229417) (w 0x288e29481930ab1 0x3e62512cee3113d 0x17e44ba49a99352 0x27042aa874292eb)) (q (w 0x4c00b80188e87 0x299e09d8236948b 0x16aa234c469094d 0x106471245ab8bc6) (w 0xa646b84a698ba2 0x300c33a4a878bfa 0x282a54cc64f151b 0x7ac7014a9b8a76))) (q (q (w 0x1ad2557c3451543 0x1a45704abf8512 0x1a847cf8b630ea6 0x19a472d8590958b) (w 0x3faa334c6a11d16 0x1a847e64ae7846a 0x1c1619e870495d3 0x393c38286070731)) (q (w 0x19f47b9460783b6 0x2b8434e848e95d7 0x2a9415f8f9f04b6 0x227c300823f17c2) (w 0x4e409d89a10122 0x259257bc0951e0a 0xba41c2820b00e2 0xe4c134809b0c16)))) (q (q (q (w 0x1b1c3b486e312de 0x1cac51087110d72 0x2bdc652407182fe 0x1b741178267012e) (w 0xba412682130d52 0xe4c1ca809b013a 0x230c38886b90d8e 0x18141b188891022)) (q (w 0x82e2048f05088e 0x1d8403986e31229 0xba40e486d10d82 0x32a039c251072a) (w 0x15ec11688c7143e 0x26a126c26904ce 0xe54362821500e6 0x1bbc4a387090726))) (q (q (w 0x176c50c883b049a 0x1dcc21a8d4d0c16 0x2044461820b0e56 0x101478284471112) (w 0x3d1a105c409080e 0x62c3f488c10a76 0x227c105817702fe 0x215a105cf051112)) (q (w 0x287c46381e516f2 0xc6c5848676849b 0x3dec12690028d83 0x1da4134860b0bb6) (w 0x1cac510822d0d72 0x93622384331356 0x22244608a310f8d 0x1b8e0bf818102f2))))) (q (q (q (q (w 0x268257bc53b1ec5 0x1145f28f571dfe 0x2bde462889f15ee 0x2c6c5f290831341) (w 0x29a57ec8c10a76 0x97420089a10112 0x374c48e89c10272 0x1a64505869b06e2)) (q (w 0xbec17988c52066 0x5dc782853b0736 0x4cc04f4b09913e 0xbe41ce8b091962) (w 0x27e0bb8f050736 0x23040be8f250fd1 0xe6c1a487c7013e 0xe7204fcf0502ee))) (q (q (w 0x330404f89f3055a 0x2bf43e3409f82ee 0x2224782817b0306 0x3abc4d04afd813e) (w 0x32c4583862f0112 0x2bf43f48f050a76 0x2bf43f48f050266 0x5ac0768e628c5f)) (q (w 0x1f1c57b8133011a 0x1fa431788c10312 0x27c782888915fa 0x3d0a04fc177113e) (w 0x34c402281771d5a 0x62c44481810fd2 0x27c4608b730f46 0x18c1b98f048c5f)))) (q (q (q (w 0x27f431789a100c2 0x6043f48d31008a 0x2dcc3d1818b1112 0x18be0bb809f1182) (w 0x1bdc4fec1331e09 0x34c4022862f01da 0x6045b988890fd2 0x27c3d188c10316)) (q (w 0x3b44fe816e8c5f 0x27f6317853b02ee 0x96c33e882b119d 0xd3c05189f31686) (w 0x227c1ce839b1462 0x22fc0bb862f118a 0x3b40b9816f004a 0x1fa40bf88890a76))) (q (q (w 0x27c3d1817713fa 0x3c6c658482b8c5e 0x43a4fec53b0266 0x27f47824af7987e) (w 0x5e43f481770c5e 0x27c3d1882b0f8e 0x2bde0bb8af69057 0x1dd40bc8e150fd1)) (q (w 0x23141a9834b0f8e 0x884782809f0f46 0x2bf60bb839d0736 0x5dc4ff8d6d1341) (w 0x2bc43ba8f051056 0xe6c1108af7118a 0x2bf657e8177073a 0x3d3c0b780cf020d)))))))) (q (q (q (q (q (q (q (w 0x2bf41a486e30fd2 0x27c3d181770736 0x14ec57b8f051056 0x326444740cf8c5e) (w 0x82c12641079cb2 0xa1c08388c9117e 0x32c47a2807f1076 0x5fc3e387e90a76)) (q (w 0x33c7828889030a 0x5dc04f87a30c5e 0x151204fc8c5113e 0xbec1ac40cf8a1a) (w 0x17ec30c420b8cda 0x3340a8424d8b5a 0x126e24d80d682a3 0x18be1df83f91439))) (q (q (w 0x1b8e0e981d7056d 0x233a415c53b1ea1 0x1436283850d1f06 0x287611882951add) (w 0xf822e7c34b0b9d 0x11427c4af78062 0x227c58e85bc95fb 0x19da584c6a10b62)) (q (w 0x333a295c6710a56 0x2d92586cf050aca 0x38d2584c5651612 0x12a43cb8ae90c86) (w 0x15945b285ff0472 0x27cc462889f1e0a 0x287a574cb0d1612 0x8c45f08b2184b6)))) (q (q (q (w 0x2ba430183cf1df6 0x227c5868b0913e6 0x112574cf05118a 0x2c5c34d4b098362) (w 0x253c46786391776 0x11472184430cfa 0x27c29d88bf1182 0x31423b4b0d919a)) (q (w 0xdc431b8b27162f 0x2ba45864b27859a 0xe6a586c56516ca 0x279419687c71612) (w 0x233442b8b0d063e 0x1d12574cb6515d2 0x1bd2216c42d04b6 0x10b44f981ef14f2))) (q (q (w 0x2c9c574823f143e 0x3c142b28b650bfe 0x3ddc7044a798c0a 0x1c342b98a4903be) (w 0x27942ce83f50e16 0x30dc29188cd1112 0x8fc2e98e9f0bb6 0x3c1442b809f113e)) (q (w 0x1a8453c88c70c0a 0x27942ce8e7695d3 0xa4c444809f119a 0x7445744b0d9112) (w 0x9dc213827495d3 0x27cc1188edf084f 0x29e47828b2715d2 0x2dec2474ae98d42))))) (q (q (q (q (w 0x8fc1b78e0d117e 0x8fc65a448f9e0a 0x27ca59dcf051657 0x2564339448f891e) (w 0x364c14d8225161a 0x2cec7a587a3091e 0x2ba411f86a1118e 0xfd2247cf0514f2)) (q (w 0x22244f288cd07ca 0x3d4c46785230d5a 0x181442b809f113e 0x9d410d81df118e) (w 0x8fc247842703a2 0xf9653c86a11e0a 0x40b44a6850d1199 0x123e221809f064e))) (q (q (w 0x2224286c19b0735 0x2043e387a3091e 0x14ec45f88c1008a 0x123e80788571076) (w 0x4cc3f489b9117d 0xc9c4e980d902ea 0xa2403f809f0f8e 0x2f9440981708a47)) (q (w 0x3eb4356cd7f032a 0x20ec42b81e50a46 0x148e782848f00fe 0x27c2a3850f1f29) (w 0x3ec446647e9889a 0x414c30688cb119e 0x1d0452486810cfa 0x1fa6145844d0fd2)))) (q (q (q (w 0x22fc3f4850d0f45 0x148e41d85231112 0xe6a3f4cb391401 0x204e41d8fad0366) (w 0x5cc3e380d913a5 0x3eb404f819d0d5a 0x230440988890512 0x3c1403f848f0a46)) (q (w 0x123e41d885703ca 0x2682291c53b0089 0x148c4ff8be51ba6 0x3cec19387c7032a) (w 0x79404f8f051112 0x123c286883b10ae 0x85c1f7803e8a1b 0x1b1422685690de2))) (q (q (w 0x1ab614582690dde 0x13cc223891f1199 0x268401281290736 0x2c6c6d5816f00c2) (w 0x204e29d87a30332 0x1f1c5d98ea91111 0x36441d809f1026 0x1ab435f871a9027)) (q (w 0x6c1f7810d0902 0x15a429a86f10a8e 0x204c460844d082a 0x1b1404f889d1186) (w 0x1da438486ef1346 0x1e8c1458269128e 0x2cb200dc83b03ca 0x26c10b83ef0902)))))) (q (q (q (q (q (w 0x14d4378860b0a8e 0x1b1422684150ad2 0x251c3b486ef1346 0x2452086c28b04d2) (w 0x94436887611ea6 0x2044461860b082e 0x79413489470ed2 0x1b1404e809b0426)) (q (w 0x79414582690dde 0xc2c1708447013e 0x1bac4d7801b0612 0x14343d1828b04d2) (w 0x215c78281e5091e 0x29e4807401b9076 0x6e00d8217918e 0xc12128c44d0a8d))) (q (q (w 0x79413282e194c6 0x251c1448857042e 0xc7c4b78709139a 0x3c1404f883b0036) (w 0xfbe2788b70842f 0x81a20acf811382 0x3b42103c70f1346 0x175a247c9a504ae)) (q (w 0xdbc34c8e0d15c2 0x374c53c825304b6 0x65c247839d1386 0xd4c1a489f70a46) (w 0x85c44486870036 0x36d43d1448f9e0a 0x27c0cf819b1182 0xbec2e586328a1b)))) (q (q (q (w 0x2bc41798e231806 0xc7c53c88c70a1a 0x143646687c71e0a 0x15a613e828b1c15) (w 0x123c00d850d201d 0x2692247c2171112 0x1436129825b0962 0x3c1425882391349)) (q (w 0x1ab61a8834b13e6 0x3e0c3208c3b15b5 0x31cc24184c114f2 0x230435685db04ae) (w 0x14341ce8c4b033e 0xd2c4f9900d0f46 0x22242b4848f06a2 0x181404f8f05042e))) (q (q (w 0x6e819801b1076 0xfd210bc2e30d55 0x395a12bc23f0c02 0x3d2400d88cb07ca) (w 0x9445fa860a8037 0x2d1434c43e5889a 0x123e7118ed08907 0x9e42c983f115ed)) (q (w 0x17f42d681ef049a 0x41e0d2810687e3 0x184c13e859b1275 0x24745fc45698c2e) (w 0x74c2f1869d1da2 0x164e2b385ad1326 0x3652356c5e31c45 0xabc1cc86d1844e))))) (q (q (q (q (w 0x1c6e00d88c913e6 0x2c245e185f9147d 0x24941548d2306be 0x227c0e885f1150e) (w 0x6c464866b1e0a 0x18d46fb8d988ec3 0x204e32488118d36 0x1d8438d88c3859a)) (q (w 0x3d0238dcf05201e 0x227c2fe86491ebe 0x2324782900f108a 0x247442047618036) (w 0x1afc28c48c79646 0x23044d38a888d7f 0x10e42298af30f46 0x227c34e85690a0e))) (q (q (w 0x27942f188c5013e 0x18e43208647119a 0x403c00d88c910ae 0x1d8441d871b1112) (w 0x6c42288c88e37 0x6c46485f90e36 0x1c6e2468b168037 0x365a00dc01b2065)) (q (w 0xdba3b0c7090ac2 0x6e468b47a3847e 0xe544b48c3d064a 0x8843ba432583ca) (w 0x152241dc39d0736 0x2a9410248578996 0x32040b748c584f6 0x247e56a816e919b)))) (q (q (q (w 0x12841d98467183d 0x1a1451089d9016a 0xece1e885490e7a 0x1d7a233c5650c1d) (w 0x2eac0fc8cd700ce 0x19e11f81f71166 0x2be467a85671db9 0x18411b493b80ce)) (q (w 0x23cc300827b1b26 0x8de033823d1276 0x1e2611b88b30f11 0xb1c03380911c61) (w 0xb443af88f30f12 0x19c18e8601046e 0x9ec03080f680cf 0xdcc30080f78626))) (q (q (w 0x8fc03388b306de 0x3f4082875e80cf 0x2204194886a846f 0x2434194896e8627) (w 0x3f3a3c4c865112e 0x17c451f489792ba 0xa2413248f383a2 0x25663008d929277)) (q (w 0x269e3c7832d0f61 0x181a4dcc29f0de9 0x8c47984607866e 0x27963508e4f052a) (w 0xf2402583f90151 0x27043a187fa93e7 0x1cb23a1c8f7116a 0xabc6af44198832))))))) (q (q (q (q (q (q (w 0xbec6af472d8552 0x298e1ce839b0442 0x176c2f18aad120d 0x6860d08e0e94f3) (w 0x2a1e7cb82251325 0x40da0c9c1931605 0x1fc0408171031e 0x35743b986b904ce)) (q (w 0x8b465280970512 0x2ba62ed813306e6 0x64474d8a651075 0x405257bc13306e6) (w 0x2bdc80f85e315d2 0xc6a574cdbb0aea 0x336c83b834503e2 0x194c6528dd90382))) (q (q (w 0xdcc11c82f71dfa 0xdc4574818f0aee 0x228a584cdbb0266 0x2c3600680172002) (w 0x2c3466f8b090d31 0x2ba66dd813315d2 0x2c2634c806d19b5 0x5c4053813b2021)) (q (w 0x6746588401015a 0xef403f9017041a 0x2c5e3458c24961b 0x155c45a88f71f82) (w 0x3f0445a88f71382 0x39445b28900965b 0x13bc48684c100ba 0x92c48384f11e0e)))) (q (q (q (w 0x395c42444ef9f82 0x1ca277c4ef09e3 0x2741ca860b0426 0x1b1438487690136) (w 0x1bbc4a384070812 0x407c13389ab2046 0xfec483811d122e 0x405c4ce843908aa)) (q (w 0x17446d88f5104a 0x22d41de88f71686 0x25c11683ef0f5e 0x1ca109cdbb047e) (w 0x26c30584070812 0x23d44128ec71356 0x1bbc36287af2046 0x99c4a387690e12))) (q (q (w 0x1c42194901a02e 0x1ebc47a8825202e 0x32c20284f11d8e 0x1340cc86de9677) (w 0x18047a082bf03a6 0x23dc5a183bf1b76 0x4a2026c8b5077a 0x6646e9803b0dca)) (q (w 0x13404b9017013a 0x1c443638395063e 0x176c2f5860b0ee6 0x1746dd901f1676) (w 0x22d41de88f71686 0x3b1c29487f50f5e 0x1367e083ef120e 0x28c472f810f1799))))) (q (q (q (q (w 0x6942ad43ef9b76 0x13bc59646c78a52 0x1a6c31e8b168dbf 0x155c36f901f0d3a) (w 0x3f0445a88f71b76 0xae40aa8a648c7b 0x269411081190486 0xe741cd8d73021e)) (q (w 0x14942a98ad10802 0x22d44e0874304c2 0x4667e08dbb11ee 0x46608c819f0ab9) (w 0x24044a383310975 0x18ec432415584ce 0x1dcc0ac87111766 0x2cec2ed860b06e6))) (q (q (w 0x6747638155045a 0x407c27784c70aba 0x1d0c58689070232 0x1fd402e88db1b76) (w 0x23dc45a8fc11382 0xcc62678e508233 0x27044ce81191e0d 0x1b7c2ab84bb8a52)) (q (w 0x407c7e088b511ee 0xccc33b890c89df 0x1dcc388896f063e 0x8b459d85db0c16) (w 0x131c02e88db02aa 0x1c241474553a02e 0x99c4808865128e 0x1f54026822d0426)))) (q (q (q (w 0xfec3d790170aa6 0x270448e87f51bfe 0x22d447b85290a42 0x131c02e8fc111b6) (w 0x13bc21c8907203e 0x17a45a1901a809b 0x3f0445a88f70d3a 0x1b9670a87f48427)) (q (w 0x405c0aa8553045a 0x36ec1fc83fb08ae 0x10e4263805d11b6 0x3f0460c846082ab) (w 0x37fc3458a0a8aa7 0x84c78381550aa6 0x241c7e088b511ee 0x13680f84ef009a))) (q (q (w 0x17e447b84550b55 0x1d0c2ab41559f82 0x407c02681550dbe 0x1d0c617404d9f82) (w 0x156c294811882ab 0x23dc20a81b31e0e 0x84e7e0804d116a 0x3d6478381190c79)) (q (w 0x1ae4133822d07de 0x3b1c80b860b0ee6 0x176c10987af0516 0x1340aa8907116a) (w 0x1a7208ccdbb1f82 0x22d447b81190976 0x143424741199f82 0xe741cd8a63023a)))))) (q (q (q (q (q (w 0x381448e855507f6 0x22d447b86990d3a 0x4647e08dbb009a 0x37fc681839c823b) (w 0x298a109c5210aaa 0x17ac109869b033e 0x1340aa8119023a 0x3f0445a88f704c2)) (q (w 0x46654f836e809b 0x13629d804d09e1 0x3d0208ecc2f120d 0x260a0aac601116a) (w 0x72a1f7c32913a2 0x45c047809119ae 0xfee6dd823f116a 0x4647e08b6316fd))) (q (q (w 0x3f046dd823f07f6 0xfee80b82668233 0x12144658e4d1c25 0x23a47e0853d0a46) (w 0x46404b84c7009a 0x143c5548aac8977 0x12ec02e8ae90fea 0x13447488db1f82)) (q (w 0x36ec1218119012e 0x3f0208ecfc1023a 0x38447e044bb985e 0x23a43a08a490886) (w 0x46404b84c7009a 0x23a208cc4bb120e 0x12ec483804d0886 0x143c0c181190a8e)))) (q (q (q (w 0x36ec08e8e150fea 0x46602688e911b6 0x176c2f1860b120d 0x2bdc3fa411d9f82) (w 0x268c2a3850f0977 0x236c47b811d0ee2 0x5dc34e804d11d2 0x407c5b1869b14c6)) (q (w 0x110c6dd8fc10232 0x30bc483804d11d2 0x69c3d744ef9f82 0x253c287844d0fea) (w 0x387c48684d51b0e 0x1c4c17d8f071abe 0x13bc13e8399063e 0x241c31c8a6302ee))) (q (q (w 0x407c617869b16c6 0x23a446d8fc10232 0x3e5c8044119809a 0x1344748fc10872) (w 0x3a82277c27d034f 0x172c4838b8d0b22 0x3b446ca84d50bb6 0x387c113821b121a)) (q (w 0x3c1c277850703a6 0x1b44d282390e26 0x407c1cc804d11d2 0x4640aa8097098e) (w 0x13be6dd827d1f82 0x241c1458f150f5d 0x13c613e83990d5a 0x387c27785c71da1))))) (q (q (q (q (w 0x269411c84f11abe 0x131c80f839900da 0x36ec13e8155012e 0x131e02688e91f82) (w 0x4763a08a490239 0x69c70f85471da2 0x141c02688e91f82 0x13be0e984c70232)) (q (w 0x134474811d0a8d 0x47626381190a0e 0x1344748a791f81 0x13c604b81190a0e) (w 0x3c1c3a383270041 0x148c556902d169a 0x164c2bc8b65120e 0x209457085d10ace))) (q (q (w 0x23a445a88f711ea 0x25c2638507009a 0x13c46dd8243045a 0x2592010c1191f82) (w 0x14c41c083850822 0x3dd457483930fea 0x17e44838aad0886 0x1a6424c80210d42)) (q (w 0x23d44128fc11f7e 0x464283804d11d2 0x36ec1218097098e 0x407c010c4f10412) (w 0x13be6dd815509de 0xccc3c484590fa9 0x22d47e0858b1eea 0xe34263804d11d2)))) (q (q (q (w 0x1344748443121a 0x11666dd8243012e 0xbdc22c86fb120d 0x13c470e86991c46) (w 0x3bf47e08155116a 0x23dc6dd823909de 0x69c08e8e2288b3 0x3bf422c901f0732)) (q (w 0x8e447b8fc109de 0x8541c544599b76 0x241c305860d049e 0xf24174813f1c32) (w 0x12641c983950a62 0x1a643888a490836 0x4743a387410196 0x3f047df81a70a8e))) (q (q (w 0x23d44128dbb06c6 0x13447488b511ee 0x116426381190a0e 0xe6403689a4834f) (w 0x25c22c81a7203e 0x1344748dbb02aa 0x178c804811c834f 0x1344748bcd0906)) (q (w 0x212222ccdbb1f82 0x11640368a411ac6 0x69c02688e919ae 0xfea22ccdbb203e) (w 0x1ebc12887470d72 0x1cb477e8907055a 0x131c08c850711ee 0x25c11c822d034e))))))))) (q (q (q (q (q (q (q (q (w 0x23a46dd8459047e 0x361a1fdd01f009a 0x131e783832d09aa 0x18e4531890d035a) (w 0x46428386991c3a 0x1b443282391f82 0x36ec22c823f012e 0xfec80f804d11d2)) (q (w 0x476221811c89df 0x23a430282b909de 0x8fc11c81a7009a 0xfec0e98dbb08b2) (w 0x18e40cb84c689df 0x1ab434c890d0736 0x13bc48385e30cd6 0x25c036886507f6))) (q (q (w 0x36ec80f8459047e 0x141c02688e91f82 0x2ed443243fb8232 0x15a409c83290382) (w 0x193c2298371121a 0x18e424c82fb05ee 0x8434c82b51dfa 0x69c08c88b511ee)) (q (w 0x178c2fc83fb071a 0x11666dd82431f82 0x3afc15883ed150d 0x106c70a84830a62) (w 0x36ec22c8f0b0196 0x178c0d38119009a 0x10146de43ed9f82 0xfb41558f9f0f5e)))) (q (q (q (w 0x141c02688e90bf2 0xfb604b81a70232 0x126420d8e150a61 0x8e42f586990196) (w 0x4640268fc11b76 0x2f3409d8d3688b3 0x22d46dd802106e6 0xadc10c8f2b0dc6)) (q (w 0xfec1c683ed08b2 0x120c5bf4021834e 0x3f042f1829f0532 0x1dda15bcdbb047e) (w 0xadc483811d0c02 0x23a46dd8021194a 0x860d38119009a 0x407c783817d0975))) (q (q (w 0x23dc6dd8485008a 0x8402e804d11d2 0x6240c38d408233 0x69e65f8bcc823b) (w 0x69c80f81830dc9 0x554369811d0faa 0x5dc02e8119047e 0x36ec02688e90042)) (q (w 0x13670a87ea8043 0x14ec468405d8306 0x84340805d0233 0x13202ecdbb047e) (w 0x284436c404d82fe 0x17402687a517ca 0x36ec11f80210d02 0xcfc4d2405d82ee))))) (q (q (q (q (w 0x5dc02e901f0736 0x94202ecdbb047e 0x141c2ed88d11d9e 0x1e9454f84831462) (w 0x236413e82a11aca 0xdbc2698f4119ae 0x8fc30088a311aa 0x126409f8530823b)) (q (w 0x93c10a86990716 0x2924305860d0bb6 0x141c68f82510e82 0xba4226853f06c6) (w 0x86407b831a82ab 0x1a6c15f8cdb034f 0xe4c18f815516c6 0x3efc2268f750b16))) (q (q (w 0x47480f881511a6 0xdbc6528fc100ba 0x236413e823f19ae 0x228c3008f41056e) (w 0x25401086811b76 0x336c6c981a682ab 0x3d045b1869b057e 0x335c1b78ca50c02)) (q (w 0x1d2c55b41a7847e 0x1a545a28cdb0caa 0x93e11f8cd706de 0x88c5e680f7024d) (w 0x17ac15f81d312b2 0x2d0c51d824f0d32 0x14a429285211382 0x2540aa88d1034e)))) (q (q (q (w 0x3f0402e811d11aa 0xadc11f836f194a 0x1a0445186011e82 0x4aa02ecdbb0042) (w 0x6bc4e08b430092 0x36ec70a8c3a81ef 0x124c0ca812a823b 0xbd407b811d0792)) (q (w 0x2a7c68f88d51806 0x1e9414e829716fe 0x228c3008f4100ba 0xdbc7e080210d02) (w 0x284207bcdbb047e 0x1743d280f70082 0x36ec0108681194a 0x228c13e8f4080bb))) (q (q (w 0x36ec30080210d02 0x8fc6c9871681ef 0x32940308bcd0c02 0x1a0445181d3022e) (w 0x4766dd823f0042 0x1a040308091102d 0x8fc66b8ca50042 0x159c6d141559b76)) (q (w 0x69e3008ec303f2 0x1c243f5817b0729 0xc9c18289cd1c2a 0x259c0ef81a710b2) (w 0x4741b782c102aa 0x8434088d51f82 0x1747838dbb047e 0x19e46d9411d81ee)))))) (q (q (q (q (q (w 0x30ec2df8c730926 0x67c0fd88d11a22 0x5140bb88d91422 0x300c15087a50536) (w 0x37841b98a9f168a 0x359424185db0546 0x3d041b788d519ae 0x55611f88a30c02)) (q (w 0x35940aa8d8104f5 0x407c1b78f4119ae 0x8fc02e80f7023a 0x23547e08dbb0c02) (w 0x17601086811146 0x1b42f18c2b05b5 0xbcc41d40f79612 0x35cc079411d8736))) (q (q (w 0x23544d28341067a 0x3f046dd80210d02 0x13941f288d881e7 0x268c3b480f70596) (w 0x8b413386ef128e 0x67c3d2837311a2 0xe6c0bb819b02b6 0x8434088d50732)) (q (w 0x36ec03f805d012e 0x37ec46c41559f82 0x23747688d950bb6 0x23445bf8351044e) (w 0x67c3d28f070ea6 0x66c0cb815b072e 0x3f046dd80210d02 0xdcc0b180f2834f)))) (q (q (q (w 0x55417981a71076 0x36ec010868111aa 0x2dfc36888d882ab 0x56c3d287530516) (w 0x25c01086811e2a 0x9f41cc839d00ba 0xe641798dbb1f82 0xae20aac15504fa)) (q (w 0x20ec04a82210d5a 0x23540ad8a6f073a 0xdc402e80210d02 0x36ec7e0836f0472) (w 0x69c0ad839a834f 0x5560aa8dbb06e2 0xbc10d830d03fd 0x1a7457080ca834f))) (q (q (w 0x7fe11c81af8bd6 0x93e7e08dbb16fe 0x14ec2918cfd11a1 0x22fa15bc17702de) (w 0x3c1c0708b650a7a 0xafe010868110b2 0xc1c15f852316c9 0x1c240f289cd11ae)) (q (w 0x1fc15b83951e76 0x55480f828910b2 0x89c6ca88d9012e 0x174061824f0442) (w 0x2fc01086811f82 0xc7c17982db001e 0x299c0ff424f8582 0x1a0446a8fc116fe))))) (q (q (q (q (w 0x36ec12782f30042 0x235c2ce86b483ff 0x1e946e78185088e 0x8434080890062) (w 0x25c0aa901f0512 0x1dcc30542bf80ba 0x32c31d84470bb6 0x21c03282b70f4a)) (q (w 0xafc7388a110486 0x17404b88a30512 0x36ec0aa901f00fe 0xafe010868111ba) (w 0xafc186cd9511b1 0x88411383431e0e 0x1a047e081ff068a 0x1740d3831f0042))) (q (q (w 0x93c1878dbb05a2 0x1847418816834f 0xb44010868106e6 0x7020ffc1a71b76) (w 0xb4445182431d06 0x8434081a703fe 0x14f45b241ff9b76 0xafe66b8dba849f)) (q (w 0x48445f8fef1e0d 0x23640128ce7009a 0x56c537816702c6 0xdcc17a88451422) (w 0x36ec15f82db19b6 0x407c02e80971f82 0x21640d382c102aa 0x136010868103fe)))) (q (q (q (w 0x182c20b805300e5 0x1c243b4809b051e 0x26ac37789470d8a 0xadc53a8267088e) (w 0xb446c87a5157a 0x336c0e088450112 0x205446988a31f82 0x407c03f805d012e)) (q (w 0x1a040ff885902aa 0xdac121822d0042 0x432029cdbb009a 0x23443d28b6514ba) (w 0xc842918b1b1dfe 0x1c245d9896f1e0e 0x234c1448267128e 0x1fc04b88151142))) (q (q (w 0x8b40ff8859203e 0xdac02980bf056e 0x1740aa8dbb009a 0x2a1a039c0210d02) (w 0x17e42f1859314d2 0xb2c00a807311b2 0x228c46a8fc100a6 0x13411c80210d02)) (q (w 0x4e41b8404d9b76 0x1ce2768d1080a7 0x48409488dd05fa 0x947e0831f0652) (w 0x407c69e8053102e 0x2814010868102aa 0x36ec099815b009a 0xf9c35f801c8137))))))) (q (q (q (q (q (q (w 0x10d404e85470a92 0x288436189a304d2 0x1c24386870f128e 0xc5442c401d888a) (w 0xe5418f809b017f 0x228446988d1003a 0x4cc3f5802f0212 0x2243d2828706e2)) (q (w 0x281469e8053102e 0x13403f805d012e 0x1a046dd8155203e 0x149434d409b8042) (w 0x4a417e8b43021b 0x1a0445188d50242 0x3f046dd81330042 0x251c7608266834f))) (q (q (w 0x69c18f8a510e12 0x941b8815b0136 0x205c04487a5050e 0x281403f8d3d00a6) (w 0x843408dbb009a 0x55480f805d012e 0x5fc09987ea8137 0x2243d2809b056e)) (q (w 0x1a0469e8053102e 0x55480f805d0042 0x14e6dd804d140a 0x5ec468882b0fd5) (w 0x2fa04dc8a319fa 0x1c241ca831f064e 0xbc1438267128e 0x28445378163045a)))) (q (q (q (w 0x26c03f837106de 0x407c02680531e0e 0x843408dbb02aa 0x5d2026c05d012e) (w 0x235a029cd3d0a46 0x17ca05fc1e516ca 0xa1c04084450c76 0x407c6d588d102ee)) (q (w 0x25c69e8173032e 0x2ee440b8be50f4a 0x174291804d1afe 0x5566dd80210d02) (w 0x1cd42cd81df19c5 0x69e1a386770636 0x333418f801d14a1 0x237426488bf103a))) (q (q (w 0x234c0aa84c1034e 0x4cc3f581091142 0x36ac468817700a6 0x5cc0cb901f050e) (w 0x2f943d280971a7a 0x1346bf8bb9102e 0x1a0402e85231b76 0x30542a341558042)) (q (w 0x120c28385db034f 0x211446c844d153e 0xdbc0aa82db19b6 0x36ac46881771f82) (w 0x5cc0cb901f050e 0x2f943d280971a7a 0x1346bf8bb9102e 0x1a0402e85231b76))))) (q (q (q (q (w 0x132445f41558042 0xac23c88dd096e 0xbfc09386510c9e 0x34c688402b8982) (w 0xae468802b05fa 0x49c17e849b0d35 0x3f040158b7f0086 0xae26080210d02)) (q (w 0x29442f18fa311b1 0x3f0418f897b091e 0xa1c010868111aa 0x36ec11c805d012e) (w 0x49e666826681a7 0x14620ffc709128e 0x268c2a285490896 0x2d9446b83250dde))) (q (q (w 0xa3c19083850d62 0x234c0ff83950726 0x1e9414388151142 0x7fc069802a83ff) (w 0x5dc09987eb06c6 0x65c80f8dab11a2 0x1e9404b8d3d02e6 0x148c6bf881717ca)) (q (w 0x5541b58239045a 0x1346dd8bb900a6 0xae010868100ba 0xc641a183391ee5) (w 0x8e41b5802b10b2 0x1a040298d3d02aa 0x2ee4026805d0042 0x17475c402b9b76)))) (q (q (q (w 0x228c5dc90771dce 0x1a0446a8dbb0472 0x7c450840538042 0x34da069c371062a) (w 0xdac53d815583e2 0x228c83b805301a6 0x36ec5dc80210d02 0x205c451815480a7)) (q (w 0x84340805319ae 0x3dca069cdbb1772 0xdbc16380d3035e 0x843408fc100a6) (w 0x2eca029cdbb1772 0xe3404d83271a4e 0xe6c0cd82b881a7 0x314c61841558732))) (q (q (w 0x235c29e821107ba 0x34c07081e5117e 0x55480f809b1e6e 0x74c0eb884511b2) (w 0x2f341608cdb1422 0x3f041b7837319ae 0x3c1c6dd805d012e 0x1a0402988590056)) (q (w 0x10845aa40d38042 0x361c4aa853111ba 0x141c31c8cdb0932 0x23642f1869d108a) (w 0xe3404d832716b2 0x17404b8fc11b76 0x14ec46884cb10b2 0x14f445f802b1e0e)))))) (q (q (q (q (q (w 0xdc20d7c0210d02 0x66c0ae80f781ee 0x6bc80f83990736 0x1a047e0853b11a2) (w 0x36ec02e80970042 0x18e46c341af80a6 0x30bc805884483ff 0x6be0d78b648423)) (q (w 0xa3e5d986e91275 0x1a7415bcae10ba1 0xae65dc85f90bc6 0x2ee47e08ae10d39) (w 0x281c68d42bf9b76 0x407c4c8819b11a2 0x1a740bb8507051e 0xafc2e886a102e6))) (q (q (w 0x8b40158f07009a 0x17404b81e501a6 0xae446c805310b2 0x843408dbb1f82) (w 0x1fac0be88d0857f 0x5ac0b981330a76 0x1da47bf42cb82ee 0xab413287a5128e)) (q (w 0xe640aa88d104fa 0xb2c147901f1322 0xae446c82bf0bb6 0x6bc2b388d703ca) (w 0x13402e80971f82 0x14c42c802b1e0e 0x1a040698239045a 0x2f7a15fcdbb0042)))) (q (q (q (w 0x3cdc384862713b2 0x56407b42cb9766 0xe640aa839b055a 0x3f0446c82cb203e) (w 0xac783805d012e 0x34c11c805310b2 0xafc67c88bf01b2 0x843408dbb1772)) (q (w 0xae40d7856681ef 0x1a047e088d101ee 0x1cd207bcdbb0042 0x2fc14741558a76) (w 0x3aa480f40bf8d02 0x14ec0aa88d9017e 0x3c1c02e809701ee 0x8b402988590056))) (q (q (w 0x2fe010868101a6 0x1a046dd809b203d 0x26e0158f070042 0x25da07bc1770736) (w 0x1e9466688d91e22 0xe64156827d055e 0x303476c85aa835f 0x3cdc46c85e3150e)) (q (w 0x132c07081af203e 0x14f400a88d1117e 0x398416086a10a76 0x4e4757837102ea) (w 0x8b411c80f7017e 0x3f04029885901a6 0x25c010868111aa 0x3c1c6dd804d00ba))))) (q (q (q (q (w 0x26c5ac40538056 0x25c029831f203e 0x1a0446c8fc100ba 0x39d47cf40bf8042) (w 0x164c5aa8e171ee6 0xae4711848f0ace 0x228c46a85f90bc6 0x8b409340d39772)) (q (w 0x176c64f80cb1bfe 0x235421c8e750c16 0x2fc46882891146 0x1c345248709128e) (w 0x2ee406988d912de 0x843408dbb1f82 0x17404b809b203e 0x10d207bc053063e))) (q (q (w 0x346c2238d4d0af6 0x31a40ce87a5199a 0x228c46a8b6511ae 0x235a093c53b11b2) (w 0x123c5b285db1c12 0x3dc09341af91ba 0x6bc3848a21128e 0xc7c4b7870d1492)) (q (w 0xa2405f88d10a76 0x407c04d80d311b2 0x1a04029805d012e 0x26e6dd8fc10042) (w 0x2dfc1a883d511b9 0xc7c015863905f6 0x1e94222817700a6 0x26c0cf88d10336)))) (q (q (q (w 0x69a05fc0210d02 0x23642ed85070516 0x2fc42286990d36 0x66c46887a5088a) (w 0x843408177033e 0x3f0404d805d012e 0x84c61d845c817f 0x17a412e869b014e)) (q (w 0x388c17d8c2b004e 0xe7441d8a110d5a 0x8e405f817302e2 0x2ee4026805d1146) (w 0x235404d8af700a6 0x3f046dd80210d02 0x269418780f2804f 0x26c0298dbb06de))) (q (q (w 0x16743cb88d6809b 0x172c46e8c4f0b36 0x5f46d988d90bb6 0x1ab471183370696) (w 0xe7441d88d10442 0x9c05f86a10a76 0x2bdc3f5804d0472 0xac78380530136)) (q (w 0x1a0446a8fc11b76 0x1d52010c05d0042 0x51438e40278b3a 0x12f464280448057) (w 0x166c2ce830c809b 0x1d643c3861e80a7 0x25c7ec8fe080bb 0x2fe14c88228137)))))))) (q (q (q (q (w 0x82069c6011bd5 0x6a47d940f385a6 0x11a207bcc99177a 0x41bc473412787a2) (w 0x242c144889a835f 0x3f6c6aa88e684bb 0x90c54083728573 0x8fc55b42bf8d42)) (q (w 0x181c0f58bfa8597 0x206c03686da85a3 0x2ed41688a051d5e 0x3522168c9f10632) (w 0xc5a16dc0971fb2 0x19ea168c0f305a2 0x27c40ed85711692 0x15d434c88fd03aa))) (q (q (w 0x76e07982d10aee 0x15d45a48699200d 0xcdc2b8857703b2 0x40ba168c1db067a) (w 0xbd619e833713ca 0xcdc786806d1789 0xb4417a8a91067a 0x174a0edc1db01e6)) (q (w 0xc5c772826d0ace 0x19247118b6705ee 0x2fea136c6990d42 0xc7c0ff42d19c9e) (w 0x278c54541ff85a2 0xdc72181ff02ee 0x9b432982d1067e 0x1c1434c869d0a0e)))) (q (q (q (w 0x37ec77b41ff9396 0xa8419f8d2100f6 0x35ac5fd827d0546 0x3f6c0d3426d8d42) (w 0x57e0af8318834f 0x57c54f8507034d 0xa8450d827d02ee 0x9b41b2833716ce)) (q (w 0x7fc2ba85db0e0a 0x57c1648f8a834f 0xcdc50d81a710fa 0x176c2ba826d06ca) (w 0x17ac0ed81ff0e0a 0x76c3c1415f83fe 0xb2440f415f82be 0x7fe0af9040834f))) (q (w 0xe7a136c1db012e 0x76c0ff42d1832e 0x7fc1a08e4e83ff 0x412a17ac1db2096) (w 0x57c75242fd83b6 0x3dc417b82c91ce6 0xcdc17e81db0632 0x2bf))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,14362787926),(14,436939176443989452683625968299425346494478),(16,242),(17,164713781428663573040849659881202540625954),(19,299615645461810701747874029590),(21,66800826086393288456257672),(27,16309264599),(34,123160269013145),(37,7822338328240803946633),(38,7969961822625740300438),(39,72846562074686396581355654),(40,4564091869069705184797558127599756),(41,9334845201358951080026),(44,309519165554813896897805541390),(46,130568453148416927244681254),(47,9003105606937009897652),(51,1080966727188471920),(54,106115153797167),(55,9335174031210079281335),(56,455997149047937053395895111328681188007950),(57,76473745668175471601483929),(59,8265145753304180457519),(61,810742502202146832),(69,8781442908838773792903),(75,1425454),(77,9298167925581299474606),(79,14362001441),(81,4564091871487704361947860422541448),(87,69521425977624183921246402),(90,68623707732133950399835851584589807650),(94,74962256289212361784475745),(95,72846193157825370428661928),(96,67103352950434546278785162),(99,116010826260627),(101,133056746307754),(103,12987070831177367224352),(104,8117382631936224346265),(105,124258371461295),(111,76473745663680668939780273),(121,12550856883),(123,616563056637872153013479776401),(131,72846193360510994301034649),(134,139104597319885),(135,136354341593271),(138,34155991790799199368519694),(139,102816082632846),(140,14966063194),(142,1026926829926441120),(147,12618090917005437362198),(154,1094481374629568646),(155,1121528812863496361),(160,1094477526137757831),(161,68915671629080378624761991),(166,16376553667),(168,66496823744058005826723980),(170,1974497),(175,67708074015571453788151958),(201,1013431976714641565),(208,65289410557456870878118033),(209,614076596982460083579682824349),(211,1094475326912929942),(215,8855446079355061403737),(223,873790146729820294),(224,873792345753075846),(225,873796743799586950),(226,124804368777350),(227,134702725243055),(228,14905419600110310195234),(229,873791246241448070),(230,873793445264703622),(231,873797843311214726),(237,1008928925031030967),(238,107214464712872),(243,132506655138007),(244,117661771554950),(255,74961665961860862768963681),(256,1035927981531660455),(257,131953878524016),(258,1035927981128999046),(259,11843318655411846119453),(261,9039881982802352586920),(262,1013431976446206097),(263,93698650647388621143105574),(264,76473449966257710435860512),(265,42041703709571509027373613434075988140),(267,2312442301262406305528384630046738),(279,1342104577746755594),(281,4929100957977402469016370397888576),(283,8855405529915917942896),(290,837765199746654346),(293,139104395927753),(294,1085494517749383337),(295,1892567),(296,12987016787981905428497),(298,4169432570757491458065),(299,96721223748140275230769184),(302,9298239982621621100591),(303,8707705472689995358348),(305,34155991790799201516257294),(310,74961665961860862768324654),(312,1076466425558990991),(313,55012618834602977764950150),(320,36574175471427285001044000),(321,1949921),(322,13577348635934796931113),(326,73449032767664997121982584),(327,279794095952418220234122723353),(328,1085498366040293549),(347,1071986468854669450),(348,131956428898385),(349,1080969475564880016),(350,299615645646426766220475121711),(351,124259780747403),(354,11289920815357093109778),(357,129757540212911),(360,106115221553305),(362,1094498968694874259),(364,76472970819354333613318338),(365,1135030264353185966),(366,9150666047630171045977),(368,11437823529620257202214),(373,1950157048700657686),(378,8265145753853937180845),(382,1008928925030998112),(392,2292130182306663800595177550299156),(393,9150449853946866901047),(408,299615645461887267888804659225),(410,102816619602077),(429,1116998273120780440),(431,1116994424628682904),(436,869290946692645017),(453,2515266397298923014271456770277404),(473,155185875094005305429377068496044394020887),(474,139104597450925),(486,436896997509955606),(487,8966144543353965183130),(489,968376736571383955),(493,1589827299216908370),(495,126458200129735),(496,117661167575174),(497,999917325045080206),(503,36572404367797585294180384),(504,72846304045474636931391657),(506,6490960391267036498490452380942368),(507,8855446047466539458593),(517,1080963972637270070),(518,1085490119501545617),(519,13691871370),(521,1616854395612930118),(522,76472970819354881825120401),(524,7564079388915934544008),(526,130857051988138),(531,71939572589096243238879400),(534,72544293951504812692857005),(542,1008906933858443360),(543,1121528812863299737),(544,596759038619039029267589882026),(548,1349350272047792569611518550783156927389179926),(553,8892357580805304238225),(559,626472924476817989062301679784),(562,8523395679932774531207),(563,1094501718010708106),(566,12323911278598405324870),(569,133606166577325),(571,117661972979858),(573,1121523865060974759),(574,34155991687194967395319825),(577,1139540460647653546),(596,1121530463943147702),(598,16711688345),(600,139104933011692),(602,72542633375177580191539238),(609,9334921798840191492241),(616,614090802155988457352766619792),(646,76473745411448850015985837),(650,138553498763357),(651,122408351372412926619615298),(653,71939646596776410226499778),(654,1121529912375025817),(655,74962256293718160435437736),(657,14966702233),(659,76473745663680668939722921),(661,75264192533143952200892568),(665,792351447766887042228163149856),(666,12987016787981636993041),(673,106394327428017445808078936),(677,76473745663674068514472104),(679,4888650041949021116283637539930272),(680,34155733468816078933450784),(687,824256049930616982),(689,23757471843),(691,16242229475),(692,4888650045273050160979254972973088),(697,1042418959786412277015595376678),(706,34155991763778151293124625),(707,5050916748534422449210336013197495),(708,128106460790951),(711,130857454854339),(714,626472924366146514227314466984),(716,8781690634857772146863),(719,1121528813870252208),(720,1121528813870252205),(722,67708036959933376402341984),(723,132504238899374),(729,596756016009306079611418329248),(732,626470506071762924596371144873),(733,75264524673638461812965552),(734,9187550532427432263849),(735,1080992019110232232),(736,1117020816129196200),(737,1117024664621220008),(740,1396214294466838550),(743,1121529913448865973),(750,7121262966551994310710),(751,69521425950584441463292051),(752,1585381974309797920),(758,1071969424813433002),(759,65288783422209257534333078),(763,1135039063399170220),(775,124259780608138),(784,1819518576525467666),(785,68611004897670781668360230),(786,13208337187767973240879),(791,4239521313466557384883049461858440),(797,1072111387911702669827462397966),(799,307044495029234019142147137554),(805,5030631860934739919242770175426704),(806,41875712499085784736389143178505289872),(811,623997044361407791257462669479),(812,1135043461982617780),(814,1020120928945452853645913292880),(815,1020099166546597742856454406176),(820,614090803558139192279955792038),(821,139104932995265),(823,131957033476281),(833,133053793386560),(839,97020909219052508233990176),(840,37783396393906147640672288),(841,7627097172625338603273428251639856),(850,14351864145614343323654),(851,4464580488031405129753),(852,14315123789751604543522),(853,2312442300355490579888528234397714),(854,139104395665589),(855,15089733908562725388294),(857,1508763056686546982),(858,34155991687204313848217632),(859,2810167),(860,3547439),(862,3285257),(864,75264192524140601371189414),(865,3481873),(867,9335065933272942092441),(869,3449113),(870,3547417),(871,9150548933144977547322),(874,1121529912039489715),(875,11437787536557365993494),(878,3186987),(880,3219821),(883,564568668182809485254904529056),(886,3481903),(888,34155991687194967395319822),(890,1040428282691272873),(891,999905230484349078),(892,2892087),(896,3547447),(897,9298028306845622304814),(898,106115154436265),(899,80273610948675),(904,3547457),(906,1540287703315832854),(908,74962293182703810289180872),(909,121510397894811),(912,999899733127544985),(913,8965991420966634496134),(915,3481935),(916,3514703),(919,4612122915974116999197),(920,1139547611231781084),(922,1974494),(924,3383643),(925,14942313105852063088706),(930,1135039060043497647),(932,1035908187906162790),(936,13023869747030877724719),(938,31435871654542306642878486),(941,74962367014717751138296006),(942,136902151168176),(943,1080944184179867760),(944,1445780281935847462),(945,72846193360509896198996128),(946,1139543210836107409),(947,557138004341028355302605987873),(950,13208413754460270772294),(951,1116972981198831736),(954,1026919682966642856),(956,1116995522328051832),(957,1013431974499688598),(959,36573843362462369485094944),(960,11745411211),(961,16644522104),(962,8486326530506415587471),(965,15680277460337350688838),(966,1139544312227045589),(969,1040455772025512102),(970,5111756551216299013700069774164103),(971,71939646596776408078729384),(977,12550815919),(980,954862089062776981),(988,684627416971264024),(1005,122408203798455938494070850),(1006,1049464069583937707),(1009,589328374371452072432843735179),(1012,626472924476817982466171535513),(1021,9335137992517187346592),(1022,123709823844560),(1024,549700389471148537887999868982),(1026,102264380407942),(1028,864771402066083904),(1030,1008911879848984609),(1031,8265105217604838694970),(1032,9335151513211137122482),(1033,9335146993666779160754),(1035,80273610948698),(1037,1008886590141939808),(1041,1026919683100868776),(1043,11806208973589243494429),(1045,123708078776477),(1047,1135006073687965820),(1049,8781668103664690380938),(1052,73752739939530917873901651),(1053,1026926829993549984),(1056,9187577559522553233577),(1057,53199119357155448965939336),(1058,16980541681),(1059,6288141257870824840332470433357874),(1061,75264524628587072376348825),(1067,12986944724889504055321),(1080,1818670),(1087,626472622171576114059650023593),(1095,596756016009306079610210091161),(1099,15680196387296646717487),(1121,1139544310750339253),(1122,71939572589095693147291782),(1123,616567892931473456132844437673),(1126,67102098324117011582468150),(1137,9298275989428407902297),(1143,183632468197446),(1145,76473708761184222754242733),(1159,1139547610761855157),(1161,589328374629706489465985630350),(1162,1639378441399271468),(1163,864786795631353905),(1164,1504264404458881094),(1165,42041866001038708603197611320584765634),(1166,1026942225639678146),(1167,8191075029340084322358),(1168,3383655),(1169,2941249),(1170,132504104575136),(1171,31435871654537908059422734),(1172,9150621011627119288416),(1173,9150621011629736509529),(1174,69518842983037269615321177),(1175,3088695),(1176,9150666047626010296409),(1177,1139543212849660080),(1178,3449209),(1179,1445722007819452472),(1180,1445722008624889912),(1181,11142342363015744405542),(1182,1121529913046130869),(1183,138553498271835),(1184,299616552525258935523852427281),(1185,1094502268303753416),(1186,8412692696941886718105),(1187,3383599),(1188,1544788004676763680),(1189,36573843403009611417452576),(1190,299615645461932312132019552281),(1192,596759038434409457844330233998),(1193,614090803816416130059610947782),(1194,12550815901),(1195,3088743),(1197,8892402600856377434251),(1198,3481959),(1199,100617260703894),(1200,3023183),(1201,37480722217142522764345388),(1203,102816082608270),(1204,11142297321521979711530),(1205,837768498281513051),(1206,1139543211440177346),(1207,11806425149669892284448),(1208,106394327265865868990152736),(1209,8966144558197707735208),(1210,16175169731),(1212,68916963040788673358667911),(1214,8965991420966902775942),(1215,123706803404945),(1216,648567828726947869),(1217,11437526296992653131814),(1218,9298276039463032791218),(1219,999917328803635350),(1220,36574286196931021798826006),(1221,132502896615563),(1222,34155991790804699544371238),(1223,139104596893867),(1225,139104396050640),(1226,1121523864993988761),(1227,1139547611231568050),(1228,1139543212849643722),(1229,9334921798841869369497),(1230,123709018415257),(1231,118208238657678),(1232,963850593868234838),(1233,3514721),(1234,1089973926577488042),(1235,9150269686871960772624),(1236,626470506071762930094734590112),(1238,255041945181136770822800809998),(1239,3449143),(1240,240188176272891670371462545434),(1241,7084391982655930638369),(1242,136905372786883),(1243,7084369463005371957271),(1244,1085494515534741673),(1245,1134987379708313724),(1246,837755852756664378),(1247,1116998272919207993),(1248,9335079445721964413122),(1249,1139531664957218976),(1250,8781690611216795689130),(1251,1445681871819423761),(1252,8264843986837359870045),(1253,2072805),(1254,3383607),(1255,73450139590326567721648266),(1257,19647073926779507122053142),(1258,68917073752787110040453265),(1259,3449175),(1260,3383639),(1261,3088727),(1262,73450729886136376067539078),(1263,819735405792378934),(1264,3247018815225808371782),(1265,106114617548960),(1267,1040432131183337622),(1268,9150593984536427307062),(1269,29319845722928921377816598),(1270,9187573042176412975271),(1271,9150593972441799458873),(1273,37887399687702333822171507468845301900),(1274,14315123807345938333762),(1275,7121285487298574753916),(1276,1040432681274704047),(1277,999895335282360459),(1278,1013412731234263175),(1279,999901932352118931),(1280,1139547611231617208),(1281,15973753047),(1282,12550815883),(1284,1589797059895279630),(1286,133605830647955),(1287,67103315912804819283296390),(1288,102814740168794),(1289,1071959527463968934),(1290,999901933358727307),(1291,122060220686486),(1292,129755929600175),(1294,8781523983528879317165),(1295,133606502359210),(1296,3383631),(1297,1139534415682797725),(1298,122060287795286),(1299,9335137991416534663313),(1300,1139547611231748312),(1301,4564091870279516556214114538356800),(1302,1085494517078286505),(1303,2941271),(1304,123708011618457),(1305,1040432130981970062),(1306,130857387450534),(1307,13208413754460270542886),(1308,121508115734677),(1310,16309330130),(1311,74962293218737005958398120),(1313,623997044361407791257462661287),(1314,107212048482320),(1315,1085498366644265136),(1316,3481969),(1317,1134987379708313691),(1318,1139544311555645621),(1319,8486331036855090684078),(1320,11806208971939372072977),(1321,118210050629785),(1322,9335065932723790733506),(1323,8855473083357954695207),(1324,1035929631336022183),(1325,999917878962053270),(1327,1035927975893524519),(1328,12550750259),(1330,102816753819802),(1332,130857723248849),(1333,1693488165703065656),(1334,54408008319310178454085665),(1336,13208332681418425950255),(1337,455616342022563348727372857480),(1339,1116998270905163831),(1342,13872496542762075086873),(1343,1585388578895831128),(1344,130857051578507),(1345,72846562344933164576014480),(1346,130857051480203),(1347,139104395853993),(1348,96718529974000387191210001),(1350,9187577545776241746090),(1351,1071979318941679784),(1353,299615645646426766220542205984),(1354,12655605966224877092920),(1355,139104597450972),(1356,9335174016364055011498),(1357,9335079445721628819601),(1358,1445686270402904086),(1360,67404772608979124358602921),(1361,188030850195478),(1362,1071952929991499918),(1363,16979501165),(1365,1085497268072218825),(1366,34156139337732941200875552),(1367,75263860392666485421891753),(1368,85770296369245),(1369,8264825944947636494359),(1370,123708011397270),(1372,9298122867041077305433),(1373,1080959577744744497),(1374,1080969473349263407),(1375,34155991687204313848209440),(1376,138548666392600),(1377,3449191),(1378,1139533313822040237),(1379,1026942225639629000),(1380,614091106047893552814687387848),(1381,9039931536143424225474),(1382,8412728726839155589314),(1383,1013431976714698909),(1384,9187505493132019597506),(1385,1116998273120706712),(1386,84122774093878),(1387,623997044361412295409798979800),(1388,13872496542762007986201),(1389,9187577558973267247304),(1390,1121515067424448672),(1391,9187505488733838868674),(1392,14832722058),(1393,8486326530506415587462),(1394,69521425806464304645562502),(1395,1071952930192629902),(1397,98967590600829),(1398,7121280982050149761170),(1399,564568668182809485801707192465),(1400,9150454355355659141272),(1401,8892357587952331268290),(1402,999887088542425227),(1403,125357279109277),(1404,1094477526070509718),(1405,1013431976446238880),(1406,67708074123674889355853998),(1407,1094477526070411403),(1408,1957934),(1409,1013431976714641568),(1410,139104060383445),(1411,123705394077835),(1413,702645114417979425),(1415,4169450606599229636640),(1416,123709487784078),(1417,133603213631642),(1418,783707158931955850),(1420,102814740168732),(1421,123707608735891),(1422,71939646596776410427867330),(1423,12986944727638752886809),(1424,1094501714923724970),(1425,136905573990569),(1426,34155733486830477375823897),(1427,1094498968627798197),(1428,16107044923),(1429,133603213615279),(1431,1094498968359362743),(1432,8302034753246612430993),(1433,247615514129584100224161562642),(1434,134156727935186),(1435,76473561164708137047490754),(1436,9187505488733100589209),(1438,29319698144468883111936022),(1440,101167352037529),(1442,134702725243050),(1445,1657386792527863856),(1446,1585329197751697440),(1447,1121502421899804825),(1449,2515308503280075497729613917339700),(1451,8191345248616529952907),(1452,76468727491670855400153120),(1453,12322934004627232448586),(1455,3579064711052293357600),(1456,1544765462205054998),(1457,16980345005),(1458,1892574),(1459,106115154485424),(1460,122056529330315),(1461,9335174029561080512725),(1462,1657386792527921249),(1463,13577348635934797389921),(1467,29319661219450040407744537),(1468,133603213631658),(1470,100616656593031),(1472,11806479192865622130720),(1473,3514711),(1475,69521425955105635693035714),(1476,139104932823221),(1477,96723215973969593341706272),(1479,8191327234217752035463),(1480,1121523865061089449),(1481,8191322745461800026247),(1482,616567892894588977933727752392),(1483,1121520017039089872),(1484,75264487744115471537578184),(1485,8486331036855090659496),(1486,7158178969948368552070),(1487,1121529911972389045),(1488,1540287703315832914),(1489,1085468127255675049),(1490,124806851911818),(1491,123709555318977),(1492,12322934001328429162566),(1494,131402378166411),(1495,36574286156395326617550880),(1496,106394622792095407274688544),(1497,96718234826095207838384153),(1500,1532043),(1501,1099011914909532372),(1503,7158178958401818673286),(1504,4888650045273050160963861810184224),(1505,16175128798),(1507,1657386792527601681),(1508,101167352135827),(1509,133603012305043),(1510,1089973926376145066),(1511,1008912431886819375),(1512,1085490119702847633),(1513,76473450466229296280797378),(1515,8929300622291043270836),(1517,18777373889419200718953653516160606242),(1518,73450729886136926427529384),(1519,12618009843415447429145),(1521,999917325514842247),(1522,122056059527303),(1523,122056529264663),(1524,9298167937122211668057),(1525,66498742309027761852973196),(1526,999917328870269063),(1527,1071986468854669517),(1528,126457192980614),(1529,1121529912375042229),(1531,54407565547911714012545164),(1533,8412544060560386654376),(1534,118761685926041),(1535,9335079443521531822237),(1537,102816753819818),(1538,11806353092076122865689),(1540,132504104468625),(1541,7084346957107501006992),(1543,1121530462131069129),(1544,1085498367919333552),(1545,1121502421430042769),(1547,133606502359242),(1549,1139544311555875029),(1550,1139544311555596466),(1553,4464548965583463874585),(1555,8117288054694580723851),(1556,1121528813870317752),(1558,1071983720075436198),(1559,16980517084),(1561,1932097572362125344),(1562,1121529911972421813),(1563,139104933011682),(1564,1860043276859138130),(1565,123160135016604),(1567,136902151168160),(1569,1094496769738989715),(1570,9335137994166119268546),(1571,8892402627796627038377),(1572,1035930174715650106),(1573,12953452701),(1574,1094477525197996179),(1576,12987052816778589241376),(1578,1876093),(1579,34155991763780352531103776),(1580,12953518113),(1581,284755528881373903497283764246),(1582,8965991420965225054342),(1583,9150621010532305518689),(1584,11437373169657520111641),(1585,9335079445721360433346),(1586,1139547609419407541),(1587,9187491965288492302489),(1588,626472923923402159352547131552),(1589,139104530170037),(1590,139104530301109),(1591,4888650044064862661540323073261762),(1594,34155991763778153507848224),(1595,999899733328863374),(1596,132506319282349),(1597,74962367014717751138255046),(1598,15101255855),(1599,132505983885485),(1600,819741454247182390),(1601,76473745668175471400386712),(1603,4612122915974116933661),(1604,1116992773347090489),(1605,648596970684858415),(1606,102816284008602),(1609,133606166577322),(1610,1135006073687965787),(1611,102266796220470),(1612,8412728729037172129949),(1613,122105197422654854925770786),(1614,819754099772031030),(1615,139104060448981),(1616,133605831155925),(1617,132502896590993),(1618,12550791322),(1619,133606166700245),(1620,1085463729074946190),(1621,119311374639250),(1622,8855473062466562695215),(1623,8781695141208057569449),(1624,123707608768654),(1625,100615448510550),(1626,133603213615274),(1627,1071980969752608906),(1628,1139544862452531371),(1629,106114684625049),(1630,106114214731921),(1631,106115020095641),(1632,106114483224721),(1633,133603213394067),(1634,36573843430029008950460454),(1635,36574175471422335722389542),(1636,139102986313901),(1638,79170877382671),(1639,1121529913046163637),(1641,106115221553297),(1642,9335169526511208620205),(1643,12550750355),(1644,869296444452053046),(1646,4827785482278861670450123736801302),(1647,999905782454812826),(1650,6899906535768877908119),(1652,8265109701964690702432),(1653,968380584526274698),(1654,8966135548799832473746),(1655,8486502191235264069775),(1656,8486502191235264069766),(1657,1661894790738673720),(1659,71938244391981243870298246),(1661,71939609680754869359984774),(1662,864774697849143329),(1663,1116954837042126938),(1664,626470506071753915196482322577),(1666,11142297321521979711502),(1667,118210050654355),(1668,8781690629910171271334),(1669,118207634554904),(1670,1134986279256449039),(1671,75264524606063576010268817),(1672,1139544861177446556),(1674,15369437304),(1675,11031603344631304355874),(1676,279794095952418218034696757270),(1677,11142914363602015477798),(1678,1612413468081176614),(1679,121509793718447),(1681,132504104665261),(1683,1445686270402904102),(1685,12953518233),(1686,1071983720074961031),(1687,8523395679932774949014),(1689,963870386017198219),(1690,15436562534),(1691,873799495061913738),(1692,8486511180284925698087),(1694,84122774093914),(1695,139101979648157),(1698,138551350747200),(1699,16913006656),(1700,16913268832),(1701,1504258906229702670),(1702,1657386792259026961),(1703,16912924726),(1704,16913399920),(1705,138553900974171),(1706,1008885488952279121),(1707,138550679658550),(1708,16913317990),(1709,255035295166715121084143968278),(1710,13577312604388260847663),(1712,1504264404458881038),(1715,837768498281513018),(1716,999895335282352263),(1720,8781523980229606236333),(1722,864790096045736000),(1724,824256600088977543),(1725,864787345521631296),(1726,1085464278964977830),(1727,999901931882307726),(1729,8892204438074592379026),(1730,8855301930079440609313),(1731,36574286124867380446691360),(1732,864793943195304000),(1733,8781690634858845749382),(1734,1094505566838505638),(1735,1035945574924869696),(1736,1094505566905884838),(1737,1071958427885191337),(1738,139104396050608),(1741,8486322008206566809616),(1743,72241508914100322320957586),(1744,1139541562776576173),(1746,139103388950701),(1748,1008891537675518010),(1749,123705327009934),(1750,1117025214175510701),(1751,1585329197751664672),(1752,9335115457474271305909),(1756,36574175471427282584936465),(1758,3579082722150455705617),(1759,9187505488733570433170),(1760,999917325514940563),(1761,8302034744997255028884),(1762,73450730043779953600913542),(1763,96217066496016),(1764,9187505475537685807239),(1765,124257364729994),(1766,8929264569304701395113),(1768,138548934877277),(1769,122058341351563),(1770,76170628670472686065156252),(1771,842274847291949210),(1773,435806883542358030672054009992),(1774,819734300642893839),(1775,12483428368),(1776,869297544567840928),(1777,55617118610871343442477204),(1778,7195099482442733838508),(1779,842261101517365390),(1780,1134986279256858705),(1782,29319845718421472788291606),(1783,138553297805468),(1784,9298172445125053251740),(1785,1071959528067948713),(1786,1121502421899878560),(1788,1085470326346080422),(1790,8781690634856295686279),(1791,8412728724089973784721),(1792,118210453250190),(1794,9335115476167445512386),(1795,132506319184045),(1796,13577348635934797389872),(1798,134705611301043),(1802,12550750365),(1803,1121528814205984944),(1805,74962293209714411527602344),(1807,136902151110825),(1808,596756016009306079611686912194),(1809,139104060121269),(1810,130857723248844),(1811,133606166700233),(1812,1121529913381609641),(1813,614090803558139179633424572587),(1814,71939609680746622150295702),(1815,31133049948863736691679246),(1817,139104933011687),(1819,1121502422369714342),(1820,1008889889078911009),(1821,9150548930945954291766),(1822,74959009283906837427200087),(1824,1008889887535603799),(1825,1117015867252736089),(1828,12483493912),(1829,1597626),(1831,106115221545133),(1832,299615645461891771488432029721),(1833,8929061902373466046630),(1834,1013431976714764369),(1835,1818799),(1836,8892344075503443116185),(1837,1071984816164249742),(1838,15906619563),(1839,136904298733721),(1841,7158178969947227742342),(1842,15503966383),(1843,67707852749232456374354064),(1844,1008925627905581208),(1845,12322888965331752443921),(1846,9150454355355390812312),(1847,9298276039463032750258),(1848,74960559017599351705911430),(1850,14027415690),(1853,1949925),(1854,599232499111769452597506064552),(1855,132507124932784),(1856,1135033558256771143),(1858,999899733328896147),(1859,7084252339176946802713),(1860,133602945056915),(1861,74962256325246109491724454),(1862,9298276032309361516649),(1864,999887088743727243),(1865,13208413754460270682150),(1866,1099011914909589718),(1867,864776900026572833),(1868,8781713152855103619244),(1869,12953518237),(1870,13614242124081880907846),(1874,16913416378),(1875,13577348635934461534225),(1877,132504104444049),(1878,86321931640974),(1879,12550594707),(1881,8892402627797902033067),(1882,76171477315281164759933111),(1883,7084337934513203847201),(1886,73450729886136926427553966),(1887,124806650757288),(1889,8412557571359201657000),(1890,1026919682631073959),(1892,136902151102633),(1893,9187451429043555442858),(1894,106665178693807),(1897,7084387477404552478753),(1898,1067478468093370536),(1900,136903225057464),(1901,5050921702712394336472547949453512),(1904,9298240007917234692266),(1905,122060287959235),(1908,73450766941771153106346118),(1909,13208413754460270772262),(1910,1013416031379914905),(1911,1013416030842986649),(1912,8375664084311025746090),(1913,1121521114201645228),(1915,810742502202212376),(1916,824254950418882710),(1918,1026919682631098536),(1919,999901931882307729),(1920,999895334812565649),(1921,1139547611231748280),(1922,14362820694),(1924,132507124932816),(1925,139104396001450),(1926,1008905284121591904),(1927,9335137993064527020204),(1929,9150620988537844391975),(1930,12953452689),(1931,133603213631661),(1935,123157785583712),(1936,11437247068317056942099),(1937,7932973744041330139274),(1939,15033172027),(1940,16711983320),(1941,8855301948225745174700),(1942,837769598330101899),(1943,106114617442449),(1945,138555110088899),(1947,279794095952431733781381193750),(1948,1116988926331912283),(1949,34154552733070276633559054),(1950,788217906056077447),(1951,15975425339125202829350),(1955,999905782454812829),(1958,614090803816416128956676489358),(1961,14362320982),(1962,12483739702),(1963,122056327962763),(1964,999905782857687197),(1965,1121530463808970936),(1966,1121530462734844057),(1969,68917073752772812697968785),(1970,1657386792259166225),(1971,136902151151773),(1972,75264524651099022461124785),(1973,1094498968627724434),(1974,16175055023),(1975,34155991687204313848086545),(1977,98967590600794),(1985,139104933011676),(1986,139102986379445),(1987,36574175471427282584993817),(1990,136902151151776),(1992,616563056637872157411526312093),(1993,1080990361923018823),(1995,139104395854000),(1997,1121530462734917785),(1998,8966189603542111928454),(1999,130855441146029),(2000,106114483200145),(2002,76473745663674069454094493),(2003,8965959893569615552647),(2005,1139544311891157173),(2010,968374535937212561),(2011,1360122824748253201),(2013,9150404794861318774800),(2014,16913465464),(2017,1135043453593067613),(2019,106394622792077815088644128),(2020,102266662387880),(2021,188022327369750),(2023,13208332681419566800943),(2024,75264524673617571024928937),(2025,9150593986187239162008),(2026,119311374639259),(2027,12987052816778924843040),(2030,102816216883354),(2031,702645114417717281),(2034,9664700432),(2035,10201571352),(2036,75264635291046463315312792),(2038,8781492448434943303822),(2040,16912678936),(2041,138554706690072),(2042,8781474434036165386382),(2043,1139547609419391129),(2044,9335174031210079502548),(2046,8117346603139205382289),(2050,1139547061072363632),(2054,12953428113),(2060,139104530211029),(2061,1013431976714764441),(2062,16107651184),(2064,1080969470195408960),(2066,614085967522769794793001386134),(2069,792357796324418850233786949664),(2070,34155733486830477442932768),(2072,1026923531458674856),(2074,16912613392),(2076,1013431976714764481),(2078,136904768684089),(2080,2064570),(2081,12886425664),(2082,1080966725309087856),(2083,8855504605810728960144),(2084,8191327264458147504329),(2085,15033909344),(2086,13023865240132715405329),(2087,75264487577461392254812304),(2089,111225640025575111036100625),(2090,206716307021912),(2093,1103507265045233832),(2094,1035937327380496551),(2095,55616491367525793297227912),(2096,55617266144289887205113992),(2098,123705326944391),(2099,53198639728292136364368008),(2101,139104933011629),(2103,8855401009271242760281),(2105,1040455773703315625),(2106,999899733328797831),(2107,873798944500670602),(2108,80273610948733),(2109,10469466140),(2110,133603750527158),(2111,1116971880478531599),(2112,133603213631627),(2115,702640713217318928),(2116,534854175943384603354314457224),(2117,1139543212849643724),(2118,6862891440529069260833),(2120,999917878961627271),(2122,864770299802632225),(2123,702645110793838625),(2124,4827785482278861670450123669446678),(2139,1121502421832769696),(2140,5387097863744825712655),(2141,131947905630289),(2143,68916963040788673559994503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576210 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41020ffc1ff05f9 0x46c64142ff83b6 0xbfc632864f095e 0xe6c0af833703fe) (w 0x34545fd411b866e 0x2fea0afc65b0682 0x196c1a08d150e0a 0xbf417a826104da)) (q (w 0x149c729411b8236 0x2f3c04b41ff8432 0x21d2136c1db0236 0x6747da42f58d0a) (w 0xbfe223843485fb 0xc3610d8a651df9 0x12545238af309f1 0x39fc7ad8c290b3e))) (q (q (w 0x384252430f8bf6 0x293a190c4cb062b 0xb1c19b81db16ca 0xbc7d342c796ce) (w 0x7141d78b2e864b 0x2de475783378382 0x18042c689dc867b 0x3abc18e8b13141a)) (q (w 0x25ba19fc2d30012 0xa7c1f843659272 0xf560eb8bcc872f 0x18621f2cd2712dd) (w 0x3cc18b43e78bfa 0xf9e2db83e687db 0xfc60f8834507d9 0x3b5219ed0810679)))) (q (q (q (w 0xcfc35143fb8aea 0x105e2fe895a867f 0x18c2210c53d1885 0x17fc6c8444b8c82) (w 0x11a601b8e9488b3 0x8321f1c53d07c5 0x14a4567420d8a76 0x12160cf89fc88f3)) (q (w 0x32ba0c9c53b0325 0x3b8c060448f8c06 0x126e1de90be8183 0xa42257c1d51095) (w 0x10b416542918bf2 0x12de7848ac8885b 0x2c7225dcee3170d 0x272c70244c78b1e))) (q (q (w 0x13961a88fd089a7 0x3b6a277ca871a01 0x2457244f1877e 0x14860bb87668a33) (w 0x367a22fcf2908bd 0xef438c45538d42 0x11062fe84408af7 0x21fa2c5c1d50b71)) (q (w 0x163c28d4593878a 0x7760ee89128a37 0x1b9a2d5c53b13a9 0xff431745b98a72) (w 0x174e29c8aee87fb 0x1f8a2f9c5f912a1 0x7544f946078276 0x2be77180ae83ab))))) (q (q (q (q (w 0x112200ec0810039 0x180413b444989aa 0x14ec511461f847e 0x11e629d84788c4f) (w 0x126a317c53d1725 0x31e4216449b8782 0x13c61e384f0885b 0x422a1e2c3c50af5)) (q (w 0xee42c9457b8bf2 0x165619d85948b27 0x181a07ec0fd0bbd 0x14e405745df811e) (w 0x760c0801c815f 0x181e1a783490015 0x18fa318c5cd0d45 0xc1c17384890162))) (q (q (w 0x3841968a7d0222 0x1cdc38086cd099e 0x1a9a173c9d90efa 0x13246c3463d8b3a) (w 0x193e05886aa8c7f 0x43a0d5c1ab0ab1 0x144439d465184da 0xdc34b45118a26)) (q (w 0x144e2bb857511ee 0x25ac2bac9cb2061 0x16c5fb46539ee6 0x19e65bc80208cab) (w 0x21f233dc6a1151d 0x14ec328468b8d0a 0xd040ff410f821e 0x37320ffc1d3021e)))) (q (q (q (w 0x43c1a085b11e06 0x57e0af810e8ca3 0x43a0ffc65103fd 0x30fc08746518eba) (w 0x393c73e46b1833e 0x37c0ff859502be 0x2d920ffc10f0682 0x194435881ff04da)) (q (w 0x32c5dc8ae083ff 0x57c5bc825b0d3a 0x1a8c13782c70eea 0x7fc1f681db0432) (w 0xd0432d8d150ca2 0x3c7a065c6b1021e 0x75c0e8865717ba 0x32c04b806d11da))) (q (q (w 0x57e08783410d62 0x196c5cd828d1485 0x76e065810f0682 0x9b440d833f05e9) (w 0x76c0e981f10cae 0x1b4087834102be 0x234435880cb012e 0x57e358809700da)) (q (w 0x57c0edc43d1c6d 0x25c03688ed021e 0x43a0afc0cb0d62 0x25c03688ed03b6) (w 0x26a0edc0cb0d62 0x206c5e480cb0d62 0x1b40af81db03fa 0x1ac40878341012e)))))) (q (q (q (q (q (w 0x26e14a8de480db 0x1ac4036811b1cad 0x57e065904080db 0x8f40ffc0f306d9) (w 0x195a11ec06d0276 0x4ec11e904f15fe 0x43c1a0815f07da 0xb6a036c06d0196)) (q (w 0x57e35880cb8196 0x1b40af82a10ca1 0x76c08d8e6480db 0x32a08dc06d0d62) (w 0x1ac4036811b03f2 0x2040cd87b280db 0x9b439a806c8197 0xaa4157828c8237))) (q (q (w 0x1b408783410cb6 0xf443598d4a82bf 0x3da44da858683b7 0xd0432d8d15149e) (w 0x1b4151811b021e 0x57c0798ea48237 0x1b4087866b0236 0x2d7a036c10f0eba)) (q (w 0x3b4c43a410f8996 0x372c54281168237 0x19ec2d6848e82bf 0x3cb4737423d9c0e) (w 0x8d42168da508ce 0x159411e867b0a3e 0x185c73a85d484db 0x179c11a898b0532)))) (q (q (q (w 0xa3615f8dca84df 0x9da15fc5f71c49 0x184a163ca851dc2 0x179453486170fba) (w 0xccc44042db883a 0x89437a42f58f7e 0x8d4213433f891e 0xdb6350867b0683)) (q (w 0x1a84215841f0ba1 0x1a84163860e883f 0x11d416b8636858f 0x10b610c855e8857) (w 0x2532189c313109d 0x3e1c44a443d8666 0x223444988990f82 0x157e1968db88a3f))) (q (q (w 0x19622c3c4230d39 0x35846aa4595892a 0xdc5b145e78866 0xa74350808a8ca3) (w 0x195e1968f868117 0x244232ccec9012d 0x21ca358c6450c92 0x355c52f46b38cfe)) (q (w 0x2fa35fcd5903ca 0xdc01040bf853e 0x208a368c69d0d8b 0x270c1cd839d0442) (w 0x17441fd85d88da7 0x1b6e0708dec8db3 0x311451446df8886 0xf041de83b70042))))) (q (q (q (q (w 0x325c43445b58b6a 0x124c48e8c6e8dc7 0x235434288788dcb 0x123459a8b6a8dcf) (w 0x2ffc4e08d110926 0x19040a687350dce 0xbcc75f448d8042 0x129a373c44b132e)) (q (w 0x3842be86e9945e 0x158401b8f0507a2 0xd3461b8f551c92 0x16bc69a859b0676) (w 0x17ac3738463091a 0xd36591854b0042 0x17ac5688a291402 0x84320814d1876))) (q (q (w 0x1bd624683c1077a 0x12c237dc0e10fa1 0x152a37ac0210dea 0xf0427a8ff706aa) (w 0x3e941a68a288e0b 0x19040a6848d0782 0x8425886f50bd6 0x25747e78870869b)) (q (w 0x3841e884a50e66 0x2eec2b08ef31eaa 0xd3426084e31e0a 0x17ac69a87051c92) (w 0x12c437a8fa516ca 0xefc0108641029a 0x1e9a1a6c48d0782 0x3a5c3f6888d02fe)))) (q (q (q (w 0x12362498b988783 0x4102271c4471c5d 0x1594234434d869a 0x1bd601090410c82) (w 0xef43f4906b0e09 0x3c1437a8c488e0b 0x344237ac34d0a7a 0x13d4279871397fe)) (q (w 0x21e44378ff70926 0x1c5e01090410c82 0x1b6c38cc44310f9 0x3fa47798f55108a) (w 0x14f4782850710ea 0xd34820864108d2 0x14ec38b8e490042 0x1b7c7aa46db869a))) (q (q (w 0x141c7248fe91de6 0xd34234853d1e0a 0x13d438946df8042 0x153443e88750dbe) (w 0x152c59188c70926 0x21e4437906b0db6 0x841a690410c82 0x33f45ac454d8dea)) (q (w 0x364c1a880972086 0xc7c2a686850d42 0x190423484b10b96 0x2f7a36dc021069a) (w 0x173c2318cfd1292 0x3d5436d89730dce 0x23647248fe91de6 0x41ac2da870507fe))))))) (q (q (q (q (q (q (w 0x14f4782850717fe 0x13042a6868511a2 0x5341a684690ae2 0x124c68880210c82) (w 0x2c3a2dac0210c82 0x117c382834b19fa 0x176c2f58adb11b2 0x2c8c2cd84b1108a)) (q (w 0x23442da8a291402 0x5342a686850a0e 0x190423485650ae2 0x41041a6853b0042) (w 0xf9e14f83e6869b 0x117e322893d0951 0x1fe22a6c72916b5 0xe22dac7e10cfe))) (q (q (w 0x48a36dc0ed0122 0x1c5236fc041032a 0x30c4cb46e79706 0x3c9c08d46f5818a) (w 0x46e8218e490312 0x841a68f832081 0x1c163c58732869b 0x36ba389ce2f11fd)) (q (w 0xd343c143db87b6 0x1c5e74e8e088e2b 0xc7c38ec1030631 0x1d0e14f8aa08e5b) (w 0x1ea23a5c14113b9 0x12760a98371093a 0x3de7c8845701ed 0x9ea22bc2cd0041)))) (q (q (q (w 0x1b9456b475383f6 0x98a372c5a90bf6 0x38bc3d542638b3a 0xa2c717475d8f32) (w 0x1cac21a47678102 0x227c29c8a248ee3 0x1e0e25880208eef 0x138c3d2478784b6)) (q (w 0x14ec80d44e3999a 0x1e2e5dd80208f13 0x1ea609482f90245 0x823d7c6951c49) (w 0x22444e046358c6a 0x1f9c4e047d5910e 0x2bc23eec5290fde 0x1b40eb839d0f0e))) (q (q (w 0x1f8e3208b228f0f 0x2bc230ec61d0041 0x1e342c547ef80da 0xc9c445458b8bc6) (w 0xbec3f7478d8f92 0x1f8c2a547f58d36 0x1a3c1ca481d8042 0x1ec420a88ea8d1f)) (q (w 0x5ec0bf81830fae 0x1ec240fc8f91172 0x3712412c8eb0316 0x20ea424c0090a7a) (w 0x212e1b88373059a 0x167a432c0e31e41 0x28322cfce170846 0x38b474548718aca))))) (q (q (q (q (w 0x11bc26d84b890f3 0x30461644db8a7a 0x159429e83d71c4e 0x14f435140c18bfe) (w 0x1f2c0c187c087af 0x5ec3f6487f8f6a 0x22d64c98894913f 0x2af42b08f0b1135)) (q (w 0x9a47e7867d045a 0x1c9435c8ac304d6 0xad2463c1e50e56 0xa446a28f97150e) (w 0x10d420288950872 0x984463843705fe 0x3632148c3d1012a 0xa443ce48c78bfe))) (q (q (w 0x36fc2f487308523 0x111c378859d1132 0x214444a8abd03ca 0x19f4192889b0e6a) (w 0x224c448807f2086 0x222c004802f118e 0x2243ce8091012e 0xc401684bd006e)) (q (w 0x1da465c53d17da 0x2be482148db8a76 0x232c444829110a2 0x244044888b012e) (w 0x231c449802d00fe 0x3232016c02f0062 0x167445a402f92fa 0x2fbc2bd42918b36)))) (q (q (q (w 0x387a2bdc5f90bc6 0x204465a88230a4e 0x2b447f445278c82 0x1fa632087e91402) (w 0x22d66538e270791 0x232e04480ed02d9 0x48e248848b0245 0x25ba245c28918e9)) (q (w 0x23a619984cf126e 0x2cbc7b580c51625 0x417402640c585a6 0x3ca42e9855c809b) (w 0x14ec20a42d38a72 0x34b40fd8f4c882b 0x21e60fe887891eb 0x16462c882271d15))) (q (q (w 0x100e20182290b85 0x23de098808702d9 0xae237bc0f10ded 0x6247cc439172e) (w 0x3ec0808d0b030e 0x16dc62386769203 0x136423784ba920f 0x12ea486c53d077e)) (q (w 0x1e40ab44bba092 0x63c47b40798322 0x646301859882af 0x37022ccc2c91ed5) (w 0x25846a649138a7a 0x4562ce8114926f 0x15646ea84990ce1 0x1f2c35388ea8ce3)))))) (q (q (q (q (q (w 0x3b843a246a790b6 0x337a3a2c23f0c02 0x94249cc53b033e 0x2b42128c28b1412) (w 0x20ea49ec5591662 0xbe40a749499f1a 0x153e2a7855a85f3 0x25361e884c90949)) (q (w 0xc524a7c32d0611 0xd1c18c4315899e 0x25661b1834c92a3 0xe5c4dc85ad1d65) (w 0xb421cbc29f0d42 0x184422042d18546 0x258611f867892b7 0x3e40368d7b1465))) (q (q (w 0x221c83b40f993ce 0x1b44f380f90482 0x37f4113823281f3 0x7e403689f904ea) (w 0x2c846ba42338c06 0xb2411982250eea 0x1b444884590aca 0x258434180f903f2)) (q (w 0xbfa07cc06d106a 0x17fc7ce4233926e 0x1a0e03688da84eb 0x3fc232ac65502e1) (w 0x1a747f848918bd2 0x1f3c3e28acd1122 0x318c7f94891806e 0x137444887c50f9e)))) (q (q (q (w 0x11bc25d44d789ae 0xdc29c85571c42 0x135c3e287cf03ce 0x108401041e78042) (w 0x20403882fe8843 0x1f343db83cb088e 0x14e425e87c10512 0x1eec26b81e70fa6)) (q (w 0x342c09987b518fa 0x1c458a817480e3 0x14e463e8d0b012a 0xbfc84887b885ff) (w 0x135c29c807102ea 0x341c3dc40719a16 0x1c43c7819d17c6 0x26bc2e440718a72))) (q (q (w 0xbfe13486eb06ee 0x1c67248bb900e1 0xfb226ec0371fe5 0x13742ac455783f2) (w 0x14e403884d7033e 0x2bc46f0821289bb 0x15642ae84dd0f0e 0x14e43e287cf033e)) (q (w 0x1c403681e709ae 0x1e1c54c857483cf 0x2f5a109c94915ba 0x1b434e8f831712) (w 0x1c429c86a30d8a 0x79e7248ff103ce 0x178c1258b0509f5 0x5ac099811a8497))))) (q (q (q (q (w 0x1376463802089af 0x12747068695056d 0x385465c88c7059a 0x1a847f8802112aa) (w 0x59400381770a7a 0x21fc08d80350066 0x21fc04484d7071a 0xd61c681771c72)) (q (w 0x1f1408d81350041 0xd61c6803510fe 0x3d5c5f189130f71 0xade0988c26826b) (w 0x5dc3e28f470235 0xd601a838d10fe 0x3922166cc370041 0x1ee404381710276))) (q (q (w 0x341c72444d797c6 0x15d226bc17709ae 0xc3410d836b1026 0x32d4411430d9396) (w 0x27aa27dc36f1b26 0x229c4e483d1088a 0x22bc0cf8af71b8e 0x13ec18682790f26)) (q (w 0x27dc3e28e3d01c2 0xe741cc89cb0d0e 0x5c00983ab001a 0x112c036801b10aa) (w 0xc3676683b1075e 0xd7e036819706bd 0x22bc45986391311 0x180c2fe80e1029a)))) (q (q (q (w 0x27dc18687c51c7a 0x215422588b906be 0x341d78013002e 0xe641ce8ecd0762) (w 0xc36343806d0036 0xa6c14a8b2b0ae9 0xeb4069430d861a 0x2b84069435f8762)) (q (w 0x1a6c65286011502 0x13ee09d8ca481a7 0x70c0fd815b12cd 0xd7c069856709f6) (w 0x329411f836f19ae 0xa6c2ba8de1061a 0x34e14d8575038e 0xe64036823f1349))) (q (q (w 0xf52069c30d01a6 0x1b418680d30462 0x56e5c1832081a7 0xc36036823907a9) (w 0x263c12986411cd9 0x143457843d580da 0x75c036839b073a 0x3e0c8238e6c89f7)) (q (w 0x14360e8806d0d3a 0x25f44e080ed07f9 0xff41d685d687fb 0x2b1c2eb43fd8272) (w 0x18ac1fe855d133a 0x13ec12d836f0d32 0xe746e9884b1076 0x14ec0cf8af71386)))))))) (q (q (q (q (q (q (q (w 0xff618681d71396 0x14c41dc8b8f12f9 0x1a6461d864709ee 0xd4c12d8a3906de) (w 0xe746e9884b1076 0x65c57b89c30736 0x11418681d71396 0x175a29cc3fd01a6)) (q (w 0x191c31585310836 0x96c2868699028a 0x34c1cc8d23054e 0xdbc1b984fb07fa) (w 0x516186853907aa 0x7440eb906b06b9 0x1b41868539028a 0x30dc2e58526828b))) (q (q (w 0x5144e584b11c66 0xf56010830d8cd6 0x239c47282b90ecd 0x239a1fec85b0f4e) (w 0x239442d87a70ece 0x1342258c2b9107e 0x34c0cf84d180da 0x300a0aac15507aa)) (q (w 0xe6c5788e231cba 0x1b429d81550366 0x2044010415587aa 0xe6c57882fb05e6) (w 0x1a9a27dc3d500da 0x34e447288e70b3a 0x384431450d91d6 0x414c3e845278fa6)))) (q (q (q (w 0x1e6229cc7d70f1e 0x384433886120a6 0x2d2a2b3c5270a72 0x240c6568a7d154e) (w 0x3e4c1e8853910c2 0x292449a8567167a 0xae42a487410e7e 0x6c04b850d0336)) (q (w 0x13ec0bb8e4300da 0x14e6069815507aa 0x5dc2b3d04d0a91 0x25c3e8819b0f1e) (w 0x5541ea8e4309f6 0x1114069806d0036 0x172627d819b0f1e 0x21843cc84450acd))) (q (q (w 0x25c0bb85c901c2 0x6c0aa83d51c86 0x13ec036819b01a6 0x1726559885a8acf) (w 0x554036801b0ace 0x17f637386fe8acf 0x216c3e5832d0612 0x25c4758d3911ca)) (q (w 0x6c0aa83d51c86 0x1a562b380d300da 0x846481832d0421 0x1c9c1848e6b134d) (w 0x129439b87330e02 0x25c353c1e507a2 0x6c0aa83d51c86 0x1a542b380d300da))))) (q (q (q (q (w 0x5dc10884fb0336 0xf5472184fb0a72 0x1a9a108c69502aa 0x1f4434a85670336) (w 0x390c27d80970422 0x1b400d815507aa 0x111459e40d381a6 0x66c3cc821187a2)) (q (w 0x159c34a80d310c2 0x55472184fb02ee 0x34e03683d50036 0x2d920aac4590041) (w 0x421c2a243d58a76 0x89422c44fb8a6a 0x159483983990432 0x84461857516ca))) (q (q (w 0x34aa069c0d3028a 0x5160a280d31336 0x1bf229ac9cd0d91 0x1c4a29cc309112e) (w 0x159e43187ad0102 0x3ca405780370dc9 0x33bc0ba40af8eee 0x15dc82d46958a7a)) (q (w 0x18de31b80208d4f 0x74469181a31249 0x68e335806d03ae 0x134a358c6b10041) (w 0x22ba30bc6171822 0x6c4447458f8b1e 0x1b9e1578eee8dcb 0x334a389c9970041)))) (q (q (q (w 0xdc39842b38566 0x37e71980de806f 0x19323bbcebf0e89 0xa841cd87770696) (w 0xa6e29d829b052a 0xdbc31889850041 0x14ec1cd834b05e6 0x252462a88fc8543)) (q (w 0x1b4110835d06de 0x9a21a5c1090542 0x1bf43768b650d7e 0x9f46a780e1060e) (w 0x3772326c06d063e 0x3a02376c06d0bba 0x33042528ccd0cfa 0x28f433888230982))) (q (q (w 0x2e0c5b286d50b7e 0x36437683070dfe 0x2f34326807f02e6 0xc7c14d80970036) (w 0x1b4110810906ba 0xd2c160853b1be2 0x24e209fc13f0542 0x4fc4a4836b1156)) (q (w 0x424150835d0696 0x1d9a09fc06d0442 0xa8681a829b888e 0x1dba09fc13f0735) (w 0x329403080c30122 0x821a5c23f06de 0x2124010436b989a 0x1036152840c894b)))))) (q (q (q (q (q (w 0x23d41e186111c49 0x33b422c86d508ee 0x246fe81fb1ed6 0x11662b2853d0d42) (w 0x254c712861104e5 0xefc1e18241150a 0xbdc1678bbb039e 0x15943508e7b04da)) (q (w 0x14f413a858903de 0xb1e11a82c684e7 0x1a8473d875b057d 0x16b44b942f78aca) (w 0x159429e8b2718f2 0x162610c824c88ef 0x35c43f4804506ad 0x1a6c34c825b0bea))) (q (q (w 0x15c41d886a11d7e 0xc3629d853d061a 0x1a841ce809b1439 0x16b601a87c08137) (w 0x7722fac1870f71 0x776350829d052e 0x3cea308c6430041 0x1a844e246438d7e)) (q (w 0x19c612c8bea8c9b 0x2f323adcb330865 0x1b43ba85750ca2 0x2046cd4575828a) (w 0x1d9e50f80208ca3 0xa9c3b7c0811fc9 0x1ecc2ba8dde8eef 0x75c0ec81d10eee)))) (q (q (q (w 0x117a2bac2a70102 0x18e442247778aca 0xb2616480208f0f 0x82167c2cf0041) (w 0x192401046458c8a 0x18ce31980208c93 0x822b2c5650041 0x18ac010478f92fa)) (q (w 0x18a631480208c57 0x82320c6410041 0x11bc01046478c8e 0x11d623a802088df) (w 0x82316c62d0041 0x27b401042d785ae 0x1ed659780208f27 0x82398c7310041))) (q (q (w 0x2e7c01047b795f2 0x1f3680c80208f77 0x823e7cc1b0041 0x305c01048119796) (w 0x20ee5f980209027 0x82422cc7b0041 0x1bc01048499942 0x12a6254802080df)) (q (w 0x82425cccf0041 0x389c010487f9986 0x224675a8020911f 0x8244bce6f0041) (w 0x3af401048ab9286 0x5060a080209187 0x82463cc1d0041 0x3c0c01048db9e66))))) (q (q (q (q (w 0x24de61a802091eb 0x8249ccced0041 0x293401049439e2e 0x254e7c180209293) (w 0x824b0ca010041 0x3dac01049659f56 0x25de719802092d7 0x824bdcc930041)) (q (w 0x273c010497d9c52 0x17e02f8020930b 0x824c4cee90041 0x11cc010498b9972) (w 0x264659a802088e7 0x82278c4f10041 0x1c8c01042d585aa 0x265e84080208e47))) (q (q (w 0x821e7c3cf0041 0x15cc01049a5a0d6 0x269e83e80208ae7 0x8236ac6d50041) (w 0x25cc01049ab98ba 0x26e67fc802092e7 0x82225c44b0041 0x28a4010414d829a)) (q (w 0x272e5938020938b 0x82233c4670041 0x2c4c01045cf8b9e 0x11a62348020939f) (w 0x8219bc3370041 0xc94010433d867a 0x1bd637a8020864b 0x822a5c54b0041)))) (q (q (q (w 0x31ac010458b8b16 0x117e22f802093a3 0x82136c26d0041 0x10ac01047e38fc6) (w 0x1d2e3a580208857 0x82060c0c10041 0x166401047e98fd2 0x21c643880208b33)) (q (w 0x8245ac8b50041 0xbc010402d805a 0x136e26d8020805f 0x82486c90d0041) (w 0x3a2401040c5818a 0x9d613a802093ab 0x824eecc6d0041 0x37c0104037806e))) (q (q (w 0x147628e802081bf 0x820d3c1a70041 0x9cc010445988b2 0xbde17b802084e7) (w 0x8223bc4770041 0x1ddc010430d861a 0x1dde7dd879c8043 0x27967aa83290e29)) (q (w 0x15624f3c24912d1 0x17e449949eb8a76 0x27b629e84bc9267 0xe24f8c12f0781) (w 0x409427e84ab0802 0x12ae30083d68073 0x137c27ec6c50ab1 0x23124f9c53d033e))))))) (q (q (q (q (q (q (w 0x1804003808f0482 0x234426488dc93ef 0x14d629a811093f3 0x3c344fec1890069) (w 0x2f8c2d24a019aea 0x281e2218b5e8b4b 0x3f4a466cad51199 0x10543cc4a09877a)) (q (w 0x28360a288689417 0x27043ef817d10b5 0x286e42a885f17fe 0x1f7c50fcaf71ea9) (w 0x217c0c4817d10a2 0x28960a28f549447 0x21443cc820d05b2 0x14a43ef817b02f2))) (q (q (w 0x1ef450d8a2310b6 0xe6a106c85510be 0x216a16cd00d19b2 0x217c0c1817f1416) (w 0x1b145124a0b90aa 0x286e1068a0b10a2 0x217c0c58a1f10a1 0x286c3ef852910b6)) (q (w 0x68406689de943f 0x3d5c56a48f791ee 0x215442f8bff11ee 0x3b40a481a091ef) (w 0x21545ff88f71196 0x22401548f790be 0x1d456a48cb9196 0x5b60b680a71447)))) (q (q (q (w 0x32040b68087123d 0x12447b891d1196 0x232e42f885517fe 0xac0538a2302d5) (w 0x3b47318f548057 0x23de046885502d6 0x23dc0a481650341 0x114046802b123a)) (q (w 0x2ffc02485291196 0x287c3cc885f10aa 0x5dc1068a1b0fbe 0x32040a889de8057) (w 0x5c405080870112 0x1245f28c808093 0x1a6c110820a8093 0x51c56a86df0242))) (q (q (w 0x29c0b680751902 0x12602482d9015a 0x12404380891199 0x3ff40688c9c8093) (w 0x10602080471902 0x5ac0ee906715a9 0x327203ac08d01a2 0x28642f81dd1086)) (q (w 0x22c0508f8520c1 0x23403a8c8102ca 0x5dc0208049008a 0x215442f84150056) (w 0x282c16c88508083 0x1060bb80410fbe 0x5f442d87cd0b55 0xac42a885f0fbe))))) (q (q (q (q (w 0x1772024c0410f7a 0x1d674d8f151f0a 0x216c29d8f471ea9 0x1d442881890117) (w 0x1ef4015817710aa 0x1fba020c0490082 0x370c33682fb023e 0x3362024c1ab0d36)) (q (w 0x12203ac7bd1386 0x1d40c3885b0a76 0x1043cc802b02ee 0x2b2c34d40499d36) (w 0x28629d8b030356 0x28442d818700e9 0x215442f8e9b0092 0x1043cc802b02ee))) (q (q (w 0x21440c5808a8093 0x1e640bb88550092 0x2d9443040498082 0x9f441886ed04c6) (w 0x336464e8eed06d2 0x218c00d88671386 0x10e427084f31462 0x14ec2ad87890dca)) (q (w 0x5fc3de885b10a2 0x1243ef81790302 0x217c01580410f32 0x277a015c17710aa) (w 0x353a020c0870112 0x161c363402b8056 0x15943a240498a76 0x97c0a583ce80eb)))) (q (q (q (w 0x269c67d8531017e 0x17ec00683ab0772 0x15ec34e408b9046 0x29e54e8b8a8143) (w 0x2fe44c881f0fed 0xec40458955134d 0x289c47986170a62 0x7640e881d70556)) (q (w 0x191c34e853b0d42 0x46a045c5f10d32 0xa643ba80451c2a 0x22c1e08d3f1506) (w 0xc04350853b124a 0x17c40ec81d103ae 0x209444c408b82ee 0x412c0c58dde81a3))) (q (q (w 0x1dd470a8147a086 0x7640e881d70552 0x24941e081d91266 0xaac499414982ee) (w 0x15720a4c14903b2 0x52e70d861b07fe 0x1f74006817f1489 0x2bcc22d81518faa)) (q (w 0x5441e4416b88aa 0x52c15587fb0a4a 0x191c492814902d6 0x7640e8869d0d32) (w 0x22e04581770be2 0x21ac3f0818310e9 0x52e2f887828293 0xdd4825408b8116)))))) (q (q (q (q (q (w 0x39d44d1854700d2 0xe542b4870f0872 0x36f43ce41518652 0x10142fc8151111a) (w 0x23ac6de87b082a3 0x25c785862b02a2 0xaac14c8775080a 0x17e44998f9f04fa)) (q (w 0x22c0ec81d103ae 0x1a7429485070296 0x68c2f886990c72 0x386c2aa85308297) (w 0x386a0a8c3b70772 0xd740d88c3b09a6 0x1a6424c81511a46 0x17c40e881d70d3a))) (q (q (w 0xc0449282a90cd6 0xa4431141518296 0x224c0f285f91b42 0x5b64ce8a7682d7) (w 0x410a0d0c5f112e9 0x25c31c889902d6 0x2bcc4e08aab19aa 0x1a7434c84990342)) (q (w 0x5442f8878303b2 0xe543b08f0a82d7 0x1dd42cd89031e26 0x36b44c9856904fa) (w 0x7640e881d70bf2 0x18e4045816b0be2 0x27045558cd5012e 0x1a6424c81a115e6)))) (q (q (q (w 0x17c43c181d90d3a 0x2704579816d0602 0x1e0c0a881d90342 0x17c434e86990932) (w 0x22c63f85308117 0x52c34e86990932 0x178c4ee408b8be2 0x5461f98d088297)) (q (w 0x244c7ab8be31011 0x3ec674416b8a7a 0x6860c4889e82db 0x16b40d08e871119) (w 0x76629e84d68347 0x82e29d80450b59 0xa2448b8be51011 0x36240ff420d84c2))) (q (q (w 0x18c032897a84bf 0x2262032c02d1012 0x3641bb8cf10daa 0x12d417f853d0b3a) (w 0x224c14d81e51112 0x2af412f885100ca 0x362404380630f3a 0x35ec41a802d1012)) (q (w 0x2e82016c07f0c0a 0x276422180b508fe 0x2d61df88aa80cb 0x206a12fc53d17c5) (w 0x23e04780911d6e 0x151a148c6f91fad 0x23b43d98de90302 0xedc2e1858e8303))))) (q (q (q (q (w 0x7ec6c142a98d42 0x7ee004800d0016 0x1d4a021c0430241 0x167c1e442d98122) (w 0x3e217fc4f7136a 0xaac187407780ee 0x2a40da40f9936a 0x34cc0cb89fa8153)) (q (w 0x25a155ca150276 0x14ec3bd430f8956 0xdde124822e86bb 0xf1c2bb85710f15) (w 0x19f428988fc878f 0xf1e1e388d50c3a 0xfce0f283d1198d 0x199a22ac0d912fd))) (q (q (w 0x2fa4488447f93b6 0x226c6ad87d88933 0x97612e8869120a 0xf2c25984a70035) (w 0xb6a253c46301b2 0xf1c1e442db878e 0x12ce1e389c08793 0x25e2269c3c71289)) (q (w 0xf1c56644d7878e 0x144e1e38af289ef 0x2b422aac3c71729 0xf1c00a4569878e) (w 0x461e38010802b 0x2cda005c3c70015 0xf1c56f4571878e 0x163e1e387628aef)))) (q (q (q (w 0x16ca2cfc3c717a5 0xf1c63445ab878e 0x170e1e38b388b67 0x208a2eec3c71089) (w 0xf1c6ff45f1878e 0x188e1e38dbe8c37 0x3722335c3c7158d 0xf1c76146c7878e)) (q (w 0x50e1e381428dbf 0x13ba376c3c71ec5 0xf1c77e44ef878e 0x174e1e385d28df3) (w 0xf3a3a9c3c71235 0xf1c64c43cf878e 0x17ce1e385f28ec3 0x25ca229c3c708a5))) (q (q (w 0xf1c54d4763878e 0x177e1e385de8eeb 0x2bda3bdc3c71351 0xf1c0834799878e) (w 0x16e61e385b8820f 0x3b1220ac3c70829 0xf1c30347cd878e 0x152e1e3854a8c0f)) (q (w 0x3da3eac3c71039 0xf1c36940f7878e 0x1f761e387e88da7 0x4723f0c3c71169) (w 0xf1c49e411d878e 0x1b961e386e48fd3 0x11da109c3c70425 0xf1c0ee4477878e))))))))) (q (q (q (q (q (q (q (q (w 0x20761e3893283bb 0xbfa0fdc3c703f5 0x1d842d542ff878e 0xee61dc83c3077a) (w 0x10d21e3c0e1129d 0x1a1445044358eb6 0x1d8633e88a08eb7 0x19fc436481f9176)) (q (w 0xe5413e881c9047 0x16240aa48258652 0x272c23b867b0a36 0x159463c85fb1786) (w 0x1d6c4364477849e 0x22ea23bc4770a37 0x259c4c9886d0cfe 0x77c03f84390b36))) (q (q (w 0x10dc21885898afa 0x1c04393895d0612 0xe8c55187370e66 0x11dc45683a9074a) (w 0x10c42c485828bf7 0x1ccc393895d086e 0x16261d483a50746 0x22dc28e83e70be5)) (q (w 0xe846d588a50992 0x264c40f45f38982 0x1c94561857d0b36 0xe942f9807f086e) (w 0xe9c2c484a10752 0x37e441144a18746 0x41a2f9cd951176 0x1f9445287278a76)))) (q (q (q (w 0x1e7c1ca817f0316 0x9f415182a5110a 0x15f40ef859b0be6 0x1c943888ac30b06) (w 0x128421c84310e56 0x17ec06c80e10f86 0xe841d283a3113a 0x128623b88ad0752)) (q (w 0x12842f9c53d1ed9 0x17ee1a688b68943 0x1c041828a610a35 0xea40f285830eb2) (w 0x22b425088370746 0x23bc7cb472b88ee 0x1cac116826504fa 0x1ca4450867d1176))) (q (q (w 0x160c3ac87570d72 0xe8c250883703ca 0x11dc45683a9074a 0x1f0c2e186768943) (w 0x22141948327116e 0x186430982a30bca 0x128418f85f90742 0x3d7422288a48bcb)) (q (w 0x2d1421888b70f86 0x3afc3948329064e 0xb2c3ab88850f3e 0xa64151829f054a) (w 0x166c220895b0afa 0xc041d483a50746 0x8fc23b88ad063e 0xc0c2f98aa28547))))) (q (q (q (q (w 0x10c43928ac30b06 0x162415185e50872 0x12841d483a50746 0x1f0a151c477115a) (w 0x148c44e8aa301c2 0x2f9c55142a58a7a 0xb2e1f181950a46 0x1f0c19382b31109)) (q (w 0x1fc040879f0596 0x1ca418f83a5086e 0x7942c187571706 0x22b41d183a9106e) (w 0xa8e15184a108ee 0x1f0a159c3290bf5 0xd3445b832d05a2 0x128418f82b3110a))) (q (q (w 0x1d943cf42d18546 0x10c421b84390102 0x221445d83a50746 0x1d5c39482b30cfe) (w 0xb4441b81e50b06 0xe8c25082a310da 0xa8e23b88ad0752 0xace1d483a314e1)) (q (w 0x1a8a168ca611305 0xacc3ab8b83054a 0x25dc40f42a5906e 0x25a2152c2a5115a) (w 0x1d6435c8701041e 0xea41d181e50eda 0x83e15188b10512 0x166c1778cf30c11)))) (q (q (q (w 0x77c0f081550d52 0xa8c458880b1152 0x86410e80ac85df 0x166c3cf81550f2e) (w 0x182c30484390132 0x9a437e807f1492 0x22c4144830105a2 0x176c0bb85650546)) (q (w 0x20dc10788ad0ece 0xc14142821685a3 0x1bac4a389af0ed2 0x176c36e82ef05a2) (w 0x8b41238767045e 0xc000880b1152 0xa8c458828906c6 0x20dc10788ad0652))) (q (q (w 0x1f0c10d85ee8003 0x130408581550f2e 0x18e433186650b36 0xc1406c82c10c66) (w 0x5dc2b283010612 0x2292001c9af126a 0x22ec2a086390ae2 0x183433186670bb6)) (q (w 0x30b42cd86090d26 0x1da400181df02aa 0xe843758947126a 0x85e2b282a31162) (w 0x4a4183810b0f85 0x264431984a70582 0x198c33386390982 0xc0449a89af13ae)))))) (q (q (q (q (q (w 0x1e7a085c1770aca 0x183421c8099015a 0x100c112810b0ed6 0x55474585910b36) (w 0x99c0ef807f09ba 0xa24000821704ca 0x159419482a31162 0x20dc45b820f115a)) (q (w 0x100c085400182ee 0x13740aa85910b36 0xe3c385800303be 0xa8c45882890002) (w 0x83c45685650652 0x2b82000c837116e 0x1d9c409869f0486 0x18e434485db1176))) (q (q (w 0xa8c45886630c12 0xb8449d4003916e 0xc2cd815503be 0x251c4e689351492) (w 0xe54384870b0e1a 0xca410788ad0002 0x221414482a5116e 0x187441b82a31162)) (q (w 0x1d9c11c86f88003 0x166c2d886090bb6 0x2eca001c5651096 0x32c43e187e502f6) (w 0x204452879f0596 0x2e0c134891900fe 0x1d5c38886b90e52 0x22b40f282b30eb2)))) (q (q (q (w 0xa241d283a30bfe 0xa8c4588837110a 0x29542ad40018002 0x10e43cf81b30eea) (w 0x24642188081114a 0xe841d283a3086e 0xacc2ff88ac8133 0x1a8404c87251586)) (q (w 0x22ec0a282a31162 0x51440f40998ec2 0x2641eb410b8002 0x146c41b80010216) (w 0x422a8aa28003 0x14f472b80008133 0x111c04c879e8217 0x2e0c48c8431114a))) (q (q (w 0x22c41d283a30e52 0xba04cc10b0546 0x27dc04887070272 0x418083a112ce) (w 0x1d5c2c181df0a36 0x22b41d183a90132 0xcfc3e68e8a8133 0x8fc4bb89491b42)) (q (w 0x42e2b2860300ea 0x26400082a30a36 0x22dc06c89508003 0x132c2648aa30f86) (w 0x110c39289e113ae 0xe9c1d283a31232 0x26644e800110a6 0x27120d9c29f04f1))))) (q (q (q (q (w 0x29fc54b420f92da 0x1a1443642179326 0x28145d2895e845f 0x250c0628db11d7e) (w 0x1a142f1886d01e6 0x22ec00088530742 0x254a123c8a10cfa 0x14f439a42858d8a)) (q (w 0x27f40874247848e 0xe941d188a50886 0x4429806d110a 0x43e3e182471162) (w 0x214c06285cd0cf1 0x3cc38e42a38002 0xa96151800110a6 0xcec1a289430f99))) (q (q (w 0xa960008853054a 0xa8c15281030639 0xa8e000885301e6 0x3bc4a842a587ae) (w 0xa8c0798283021e 0x442982a5113a 0x214c082833c821f 0x1c147e541058002)) (q (w 0x22dc1d483a3115a 0x4140628565113a 0x22c4000885301b2 0xf5a082c10f048e) (w 0x1c1a151c7b70b1a 0x7f4151842b132e 0x442981050f6e 0x10c472a88a483fb)))) (q (q (q (w 0x331439484c11232 0x22b43b6859d0eae 0xe8c29e86c503fa 0x43c45b83a9074a) (w 0xc6418f87b703be 0x442980f3020a 0x18c2082c2471162 0x26433c88a50a76)) (q (w 0x91c4588105018a 0x8bc000885301e6 0x51444640019142 0x41c230409991da) (w 0x2c0c20a80490ab6 0x33ea024c5290a76 0xd7c3da81058bfe 0xec400683af0756))) (q (q (w 0x43e65b897a820f 0x6ce30181ef0365 0x2a0fec61b172d 0x50c0e0422f87e2) (w 0x720a1c2430472 0x6d41438a510212 0x1b444d88fb0f66 0x447687f902ee)) (q (w 0x91e0c4828e803b 0x9ac13e80cb073d 0x26ea065c1e512d2 0x812147c10101f6) (w 0xc6a102c967022e 0xf4c1218143046e 0x172c3e783c88547 0x11d40e042a58bd2))))))) (q (q (q (q (q (q (w 0x3c8c24d84b90567 0x10aa165c3bd09a6 0x702168c53d0c62 0x22cc12182d10202) (w 0x1bbc0c38c3285c3 0x22413587ad0572 0x6d2177c8e700fe 0x1f410c839903aa)) (q (w 0x5cc3178a590402 0x8b452b82ef0072 0xefc11f80970472 0x130416587d30182) (w 0x12fc25e862309ee 0x90c0e083d905c2 0xef4168853d1166 0x5cc03e80a88073))) (q (q (w 0x3cc1928f2b12aa 0x100401c806d0546 0xb844c384bd09ee 0xb2c16881c107b2) (w 0x8fc121853d077a 0x1b4201cc8b30472 0x22cc01c8d51054a 0x1f60e883408073)) (q (w 0x2844408814319c9 0x8bc1a283ed0632 0x228c0e881d301e6 0x347431b40a9869a) (w 0xf6c39e84631242 0x14ec1e888d11b5e 0x13040ef853d117e 0x50e10d821f0cee)))) (q (q (q (w 0xf943c684f30089 0x1d1404b83991116 0x235c0a182c11c1a 0x8640ef834d0c0a) (w 0x87c339867711ea 0x50e10d80a910b2 0x1d41ea888f15f9 0x19dc33986110286)) (q (w 0x14f410f821b11ea 0x55203ac34d0c0a 0xab427141438b62 0x8ac13e89d31a8e) (w 0x297c3e4840101c2 0x22fc04b804515fa 0xdba0dac85911ae 0x6d411f87450c56))) (q (q (w 0x14ec30886050a7a 0xd3405488f50ce6 0x37ca0dac0750286 0x297c68c41d58d42) (w 0x75404b820190b2 0x222c42c87c901c2 0x8be1a8834506aa 0x50c11781b50ced)) (q (w 0x14f445f834d00ea 0xa8e3508a12836b 0x16144458cd30f49 0x1f2407084cb0402) (w 0x14f445f88d1008a 0xa8c29d809710b2 0x2a40da859b044a 0xd3403a8143045e))))) (q (q (q (q (w 0x186203ac53d117e 0x1bfc13e89a30bc2 0x1e34070830913a6 0x222c350885914be) (w 0x1aca054c7c90996 0x23d446f85bb1186 0x14f445f80a9068a 0x1d446c84e50b6e)) (q (w 0x2a641e88a30d42 0x1a842b284c70b79 0x2a20dac5b70a7a 0x6d429d88d1008a) (w 0x193a054c07511b2 0x237c1bf8383070e 0x83c6028111060e 0x1d1c38886cd0e02))) (q (q (w 0x1e3426580e10a92 0x108c46884af0f92 0x185442c84390a76 0x2a414f8aaf07ce) (w 0x236427285b71116 0x205410486a100ea 0x14f445f88d31146 0x10fc276845280eb)) (q (w 0x1a842728cfd212a 0x2a629d88d11146 0x11c052842508b9 0x3b6484a808d053a) (w 0x23440bb835506d2 0x462054c0a90a76 0x23405641b599fa 0x234484a829d008e)))) (q (q (q (w 0x42dc0da80a90a76 0x462054c07502ee 0xe7c15687a5030e 0x148c3e481b506a2) (w 0x1d603a81770152 0x2a60bb83510735 0x72c0b3887f0699 0x12c0568089010e)) (q (w 0x20341fc81771cd2 0x2a429d853d15fa 0x20fc0c488348097 0x2bf41db804a8233) (w 0x24fa025c53b0a7a 0x1a6c44d42018d36 0x125410081890cfa 0x16b403a804b0926))) (q (q (w 0x226a025c0a90a76 0x80633e88ed0312 0x7440e9804b0faa 0x2a429d85ad00ea) (w 0x226c11682468097 0x354435f85d511da 0x34dc01586a10cfa 0xadc1db8151081e)) (q (w 0x184429785f715fa 0x19dc33988f51cd2 0x86411082250562 0x20342d681190096) (w 0x744350853b0346 0x2a429e817700ea 0x3b6430884f88097 0x87410d80ad0ce6)))))) (q (q (q (q (q (w 0xa740468e5b04f2 0x5dc29e86a1101a 0x46602580a90a76 0x23472d847b04f1) (w 0x46429d880d053a 0x12e35080a90096 0x1a84022808f04f1 0x4ac09480b70a76)) (q (w 0x1e4c33b8229044a 0xd540bb81d115ba 0x57c4d340a98096 0x29421285c30762) (w 0x11c0468ff5015a 0x13cc0bb80450d42 0x1e82052c04b0152 0x2b645388870316))) (q (q (w 0x5dc047816920bd 0x90467b40b7808a 0x9e45528ead03da 0x10a40a741198d42) (w 0x23c0b380cd02a6 0xf0405683c90232 0x11485b84f5014a 0x2a427684f302ee)) (q (w 0x3bc21640a58096 0xf7c36d81ca819b 0x3ab4066897d13ee 0x88c1e080ad016e) (w 0x42dc0528219053a 0x2a427a84f3008a 0x14f40bb804b06aa 0x2960b3802e8097)))) (q (q (q (w 0x1b6c1a6835f040a 0x1e0433b84f507be 0x8641118225019a 0x1144be83550a7a) (w 0x59c1b581be8153 0x187c151823f0122 0x4646ed40ad86be 0x744023808d032a)) (q (w 0x27dc056834c816f 0x2a602280a912fa 0x11405481eb1681 0x165a054c53b06aa) (w 0x1a841a281f30d82 0xa6c43440cd8b62 0x19f46ac90351aa2 0x13941dd84f88233))) (q (q (w 0x1a841578137148e 0xab40a181188257 0x6c03a8e1f0432 0x2a429d812b00da) (w 0x37c1cc41198a7a 0x14ec09583510232 0x37e32c853d0152 0x46629e88491371)) (q (w 0x4ae3f1849312a5 0x295c43185270a71 0xb04389413791fe 0x2734251830708c6) (w 0x3f3c3e8414f93b2 0x14f400d814f01c2 0x357442d41519242 0x1c243868a4902a2))))) (q (q (q (q (w 0x5463c185db12de 0x53c39e90210a91 0x54444689b710a2 0x14f400d8561026e) (w 0x25c0ea834c826f 0x23d418f8345026e 0x1f8409584f907fe 0x39a40a6811912da)) (q (w 0x14f43f186410982 0x37c29d80a90096 0x21a4070825c8257 0x75404b867d1fe2) (w 0x6c0258075069a 0x5343f080df0256 0x2a429d8e690cda 0x318443441378a7a))) (q (q (w 0x53e33e8ff10d7e 0x18542e58d7d012e 0x1a8425487e1026e 0x2a429d8e6900ea) (w 0xc7c095853d0036 0x534110821b044e 0x242a09bc9cd0cda 0x21041f482ed17b6)) (q (w 0x142421c81130222 0x38460283950a16 0x1f6444d85450a92 0x441688fb11da) (w 0x2a402580750cfa 0x4ac29e801b0a76 0x21a20a8c31f01be 0x1cf40a8885b019e)))) (q (q (q (w 0x19b409b87090d92 0x1304095804b00ea 0x19f403a41378a76 0x14f473487e082a3) (w 0x14ec0958151117a 0x343c6a841538152 0x8445bb90350886 0x3840a989051d02)) (q (w 0x23b445e87d91136 0x6c09b8d5702a2 0x2a402580750a7a 0x130409580df0a76) (w 0xf6c2818a06826f 0x1d0c461834c82a3 0x54448585b70b76 0x12c03a86a11d02))) (q (q (w 0x23b409b83450982 0x233c48288bd0a76 0x2612025c12b0a7a 0x12a0a9c0f3140a) (w 0x12e09b853d019a 0x336408853d02a5 0x12e03a867d0095 0xd143c983ed0699)) (q (w 0x3a0209bc04b03a2 0x10e410d8b770286 0x1a842db89070cee 0x3a042b285bc8287) (w 0x50c485844316ee 0x23b43ec889b10d2 0x4dc29e801b0d42 0x14ec06f812b0096)))))))) (q (q (q (q (q (q (w 0x6ec355404b8152 0xc9c5ef830708d6 0x19f402540a981c2 0x14245a9404b80ea) (w 0x97206fc0010a16 0xc040848b650e6a 0x233c0708189071a 0x53c35b83208257)) (q (w 0xc0446f81091d02 0x26ec3ca8e24826f 0x242c5dc8c7905b6 0x41044b582c11e6e) (w 0x50e2b288cf01c2 0x272c0a1887110fd 0x410435081370aca 0x4ac1938189119e))) (q (q (w 0xc845b28e808257 0x5f42a2873d13b2 0x22f47ac8dd10ff2 0x1b5c44b4143a082) (w 0x10741e441539222 0x19ec30885af0472 0x1a8402584a90f2e 0xf2c0ad415f8aca)) (q (w 0x24440a990990dfe 0x22f42b289cb02be 0x38418090410c3a 0x226c0a186a104c2) (w 0x4244678ab90256 0x1584502860e82a7 0xc2c7e7822d0582 0x1ae4380895d0196)))) (q (q (q (w 0xc8418f87370e66 0x241474086bf026e 0x4ac44d814302a6 0xc0482081091572) (w 0x292065c8cf01c2 0x77c4b380a58122 0xc84399895d0b06 0x32c04b89f71d02)) (q (w 0xc0482088cf117a 0x14ec476412b920a 0x15842b2812b026f 0x32c09b412b8a7a) (w 0x14f4095828d109a 0x37440c040cba082 0x13da095c7f90a7e 0x40d481c81379662))) (q (q (w 0x5ec0bc88ed1136 0x50e45e87f902fa 0x61414780872069 0x4cc44d816f02e2) (w 0x41040bb88bd1eb2 0x25a0a1c6c50286 0xc1c0a782c10f46 0xc5407087370e02)) (q (w 0x32c0a188cf1d02 0x42418088df2082 0x37d20a7c911065a 0x3e3439a882f027e) (w 0x5e481a900d029e 0x5dc45e8f590ff2 0xf5482080cb0286 0x40d407b814e827f))))) (q (q (q (q (w 0x226c0bd81850ff2 0x5dc45e83d5027e 0x3d6444d413f8196 0x23b40be81890ff2) (w 0x32c82088bd027e 0x5545358632827f 0xc2416081df0aca 0x53e4d78935060e)) (q (w 0x285c1e487e11a5d 0x119415941538a7a 0x55629e8a170972 0x123c114866f0241) (w 0x281c74c85f102ee 0xf2c050901d1c56 0x12fc82582cf0176 0x11d421582d50c6e))) (q (q (w 0x130420283bd0a7a 0x107403581551412 0x17a440980370bfe 0x15943e7815307aa) (w 0xf7461785dc8143 0x106c01b80a10382 0x17a420e881300d6 0x285c3e78153077a)) (q (w 0xde2ff85650a7a 0x1be44258bc30bb9 0x30401b90410472 0x107426e81f5000e) (w 0x159450b84650fc2 0xde29e83dd0bfe 0x1cf438089d90151 0x149c62d85450e8e)))) (q (q (q (w 0x1f4c478801b035e 0xe2c288886311ce 0x149c10483cd0392 0x25246d080c50ec6) (w 0x19f448585650bfe 0x2084478868510fa 0x239c1c68d851192 0x29dc053406b8002)) (q (w 0x273c431852712ee 0x4cc4aa82c1071a 0xe14485887d0fe6 0x23241c3837b04fe) (w 0x149c29a83068143 0x21f409989cf10c6 0xde417182ed0fe6 0x284035832f0702))) (q (q (w 0x1f4c464853f20de 0x195c2c2883080d7 0x17b2050c59d09aa 0x263c3ee83ff0cd6) (w 0x19044a988f512c2 0x1c6c7c240a78d42 0x192416483190c6a 0x2ee2bd8c2e8153)) (q (w 0x4cc0c585151361 0x40d4202889b025a 0x3e7c56283cf0572 0x14ec3508299052e) (w 0x3bc476540c18cfa 0x2b411f80c10ec6 0x14f4025828d13ee 0xa477881288183)))))) (q (q (q (q (q (w 0x259c562815d02ca 0x27dc0568ca5040a 0x24443eb8f39051a 0x19f406081538696) (w 0x132c26484c10e2a 0x15e430e853d0036 0x19f40a987148183 0x18ac1de8ada82a7)) (q (w 0xa647cf836f081e 0x27dc056823f1d7e 0x54c0258937051a 0x30423186a10e2a) (w 0x132c26484c10af2 0x2b630e853d0036 0x2d2060c67d0d61 0x304319878b04e6))) (q (q (w 0x11646c581ef04da 0x22e43508565051a 0x240c29e801b0992 0x2b429e801b0992) (w 0x8f4163867a816b 0x12c4bb85650042 0x96c3c18d528183 0x1f4428e867b06da)) (q (w 0x2b405a804b0182 0x6c26084cb0c3a 0x1e0c49f40ad8a7a 0x12c33d836d04b6) (w 0x1ba205ac53b0182 0x384179857d1072 0x1f2c2b086750b36 0x147422f86450a56)))) (q (q (q (w 0x14f400d853b10b6 0x23941e880b50096 0x14f400d853b0182 0x1d3420887da816b) (w 0x1a842b085631c4a 0x231c6a441538002 0x2ac02386a703ba 0xf0c20f84190f16)) (q (w 0x14ec2e88a691c4a 0x23457381950a7a 0x1a5c24c40ab8d42 0x412c33e86391a3e) (w 0x1db4490877d0cc6 0x55647288eb1252 0x14f40aa840d05b9 0x2864825415b8a76))) (q (q (w 0x23941e8815b081e 0x54c055856513ee 0x390c475801b11c2 0xb72055c53d0a76) (w 0x328c1e8827d0e2e 0x15942e588e504ee 0x23ac29e86a10ac2 0x54e2ed808d0a76)) (q (w 0x54c0adc28d2095 0x14f400d853b0156 0x54e29d815a8157 0x56e29d823f2095) (w 0xef40aa84b705b9 0x14f43508e75081e 0x56c2ea41558a76 0x23941e886a102aa))))) (q (q (q (q (w 0xa4c38b41558a76 0x19f424c85e305ba 0x23941e881550bb6 0x54c2b0856513ee) (w 0x23ac4f780ab0f4e 0x2b444684c1016a 0x187429e801b0a76 0x14ac093804a8157)) (q (w 0x1d5437f859b1706 0x239469c83d10612 0x1f2c070888d064e 0x14f400d853b10b6) (w 0xe0018714815b 0x16a447386fd1492 0x16a400188e6816b 0x1c544aa81a08007))) (q (q (w 0xc9c3b9871112de 0x2d418382c10006 0x14ac2d488e70512 0x384056861d0096) (w 0x216c44687cb064e 0x6c72080970982 0x14ec05585231c86 0x254c7f840038a7a)) (q (w 0xa242218c570a0e 0x178c487830c815b 0x1c547f88641059a 0x166c056906f0b6e) (w 0x14ec7218e410982 0x2b629e801b0996 0x2b429586810095 0xc265820b0f82)))) (q (q (q (w 0x2ac04b85231c86 0x14f400d853b0982 0x16fc81e868e8007 0x103c3c183bd11be) (w 0xa5c7cf825b212a 0x1f446c90bb04fa 0x1a8406089f704de 0x1d429d88d11116)) (q (w 0x187428e80751ee6 0x132c46e87c9008a 0x6c00188d10992 0xe260853b0a7a) (w 0xd145c8821f07d9 0x2ae36f836e80eb 0xe5412b8c9b012d 0x8dc4cb901c815b))) (q (w 0xe44a180aa816b 0x19c3db8ae303e2 0x407405a824f01e6 0x2d601c836e80cf) (w 0x70a093c3dd09b9 0x2d416b88b31772 0x2a7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,122608432889945),(2,14647012050793696149510),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(13,14362787926),(14,5111721872572117598799596379111471),(16,16711999669),(17,164713781428663573040849659881202540625954),(19,299615645461810701747874029590),(21,12214255649),(22,7084391977708732424256),(23,7158178969947227635846),(26,1008889883777048600),(27,127008022642823),(28,1080982120619663472),(32,819735406262214710),(33,55616823422429918951276679),(34,123160269013145),(36,9335065917876558078105),(37,136904164319346),(38,569517707998417786829486104726),(39,72846562074686396581355654),(40,4564091869069705184797558127599756),(41,9334845201358951080026),(44,309519165554813896897805541390),(46,130568453148416927244681254),(47,1099002566376079540),(50,562165912425303196434723922727003249721378),(51,131955825238128),(53,326709458043291237177571974314865044348960),(54,1581239),(55,1139547610090528951),(56,1013428126544494616),(57,76473745668175471601483929),(58,1121515067021910185),(59,8523404690978776735808),(60,8117490736470296862868),(61,810742502202146832),(62,8781686107067412504749),(69,139104395567159),(71,8265006132367400755233),(75,1425454),(76,8265105218154795892800),(77,67404735729000126487044256),(79,14362001441),(80,3691829387572450800921345603608593),(81,4564091871487704361947860422541448),(82,8228121658018252316810),(83,76473745573594380325290157),(84,9335016372234752319638),(85,842273747176341672),(86,67132504638588676330614029746851561504),(87,5111783787105867728240463496937558),(90,1080982120619720816),(91,552179896917573048919536050314),(93,16980517090),(94,74962256289212361784475745),(95,76473708675590536100249633),(96,1121523315774972018),(98,124259176767671),(99,116010826260627),(101,1135029709965811737),(102,122608097362103),(103,12987070831177367224352),(104,9150593972439249518625),(105,1139528366422450328),(111,2515308503280075556285756197109812),(121,12550856883),(123,75263934305749616066535569),(124,616566985868110791848290877585),(126,8486502191233452327059),(130,8523413684433464967302),(131,15503745211),(133,131956899012783),(134,139104597319885),(135,1071983720075182218),(138,36574175471421784489861134),(139,102816082632846),(140,1139547610090823897),(141,1008911882130751521),(142,106114885968032),(145,7859263322892843270280),(147,127008022773895),(149,12987642820769193361505),(154,67103315809225876547182616),(155,557140121178954527385664888977),(159,1134975279509544985),(160,102816686727303),(161,9298158930472712019993),(162,139102583791803),(163,1008911882130685985),(164,8265006138415385100321),(165,16980517045),(166,1999043),(167,15533198908101577072662),(168,279805582297429245078545154080),(169,1080982120619360368),(171,999885439006548107),(175,5050891987012188403739242718937202),(181,7932964730795029831744),(182,1008924524165546080),(200,1040455772025577647),(201,123709823721629),(208,1008892082800304153),(209,1008911880117485601),(211,100617461899414),(213,8302034753247350628509),(217,1085494515534733454),(218,1004408280221171745),(224,873792345753075846),(225,873796743799586950),(226,124804368777350),(227,134702725243055),(229,873791246241448070),(230,873793445264703622),(231,873797843311214726),(236,968357492499423256),(237,3837386685927330725902),(238,8228058602125911007374),(243,123709487775768),(244,117661771554950),(253,8892371074009718390919),(254,75263934296753965173850257),(255,102816619511962),(256,9298167925025368449049),(257,131953878524016),(259,11843318655411846119453),(262,549703411527411632230201958447),(264,31133418919791599013773329),(265,76473745542057637591646360),(267,106394807277599480206860376),(281,4169432573505733533710),(290,837765199746654346),(293,9335169526510336524440),(294,1085494517749383337),(295,1892567),(296,279803768724034196522601160718),(298,4169432570757491458065),(303,118208238592135),(305,36574175471421786637598734),(310,9150625514681487712424),(312,1076466425558990991),(314,127007955665030),(320,36574175471427285001044000),(321,1949921),(322,16980582615),(326,124259780747439),(328,11474419802734741610528),(333,4169428079252425007121),(336,76167639806978254937972783),(340,9150666047079140622438),(341,67103279064373011519234187),(348,131956428898385),(349,1080969475564880016),(350,299615645646426766220475121711),(351,9298240007917234913452),(354,11289920815357093109778),(355,9298240001319963582637),(356,12282405043),(358,16980582626),(361,75263934278739563174346897),(364,1071983716652630151),(371,6957173539756478022558477596229657),(373,1950157048700657686),(378,9150422813657874776121),(379,76171477301773117072916652),(380,6826110546776555733132),(382,1013428125940465809),(383,596756922666754781139208569008),(390,5132066197616287559342931588841640),(391,1761326),(392,2292130182306663800595177550299156),(393,9150449853955188408377),(394,12618117929805699014681),(400,12618009843414642122777),(402,102816619290759),(408,299615645461887267888804659225),(410,102816619602077),(411,6899906536317224304774),(414,102816619356294),(422,2039994),(429,1116998273120780440),(430,123707608768662),(431,13087760559),(434,299616552525263421529146122272),(436,869290946692645017),(443,1342132616232787978),(459,8892371097651835691177),(473,155185875094005305429377068496044394020887),(474,139104597450925),(476,8892344075503711551645),(480,1008911880117420065),(482,1117025214175879373),(483,11437526309087280939033),(484,116561924391106),(486,436896997509955606),(487,102816082624666),(490,1892577),(491,1949911),(496,117661167575174),(497,118207768830094),(498,279794095989347741577211330592),(503,36572404367797585294180384),(505,299615645461891783583664103471),(506,6490960391267036498490452380942368),(507,8855446047466539458593),(509,130304208887976),(510,594280740356571452454466150447),(517,1080963972637270070),(519,13691871370),(521,1616854395612930118),(522,1139534413803233425),(523,1085468127255666827),(528,14497276051),(531,71939572589096243238879400),(538,6774572423133787505701352387002382),(542,299615645461932312132623532057),(548,164715609380834053906844411840907626881046),(549,139104932872402),(555,12550840499),(556,8523400167037513097351),(559,16711958709),(563,127008559677578),(564,16376414429),(566,12323911278598405324870),(567,14430150867),(569,15503802541),(570,14430134419),(572,139103322112157),(574,34155991687194967395319825),(575,1544801199621603384),(577,1139540460647653546),(578,1013416031581085831),(581,279805884528870633537433624608),(582,9187559539076595622088),(588,9298276029016866521177),(590,606657117069808158776946278552),(594,126458266828947),(597,1761455),(598,16711688345),(600,594280740356571468950361866327),(601,1139534415615557826),(602,72542633375177580191539238),(603,74962293218737005958660296),(605,8486502191785355919569),(609,9334921798840191492241),(616,74962256122552785749344400),(619,8191322754810400415879),(621,118211795427478),(631,9335137991416736022673),(632,9187559539076864073941),(635,1013429227600052418),(637,106391228158818840012849184),(638,1013431976446320800),(646,5030631862445970836595770831593519),(649,1085491219483205826),(650,138553498763357),(651,122408351372412926619615298),(652,8486502173640662188179),(654,136903694655641),(655,5030631862445970881631764957560864),(656,68010010295533488610746401),(657,14966702233),(665,792351447766887042228163149856),(673,106394327428017445808078936),(677,1139547607003398312),(678,15827815378632047255626),(679,596759038323855109586077221024),(680,34155733468816078933450784),(681,8818381424735257018514),(682,75264635363109005894017224),(683,1040434330609311919),(687,36574175471427282517827601),(689,23757471843),(690,1892579),(691,4868347812305910135883642096189487),(692,1121520016837673154),(697,127243907094936548807204902),(698,869292046471782415),(699,1121515618656944322),(707,139102986576077),(709,9335137992515979329705),(711,8892344074404871291040),(713,9335169526510873321641),(714,1135043461982658740),(716,1017931175812309138),(719,9335137996365679460546),(720,1121528813870252205),(722,554664240915659589030952181856),(723,132504238899374),(725,72846082666534654858248352),(726,1008911879848075288),(729,76473745582605978566148256),(730,138550948626460),(732,8302003221452083970208),(735,1080992019110232232),(736,1117020816129196200),(737,1121515617918664857),(740,8264961083723387428887),(743,136904768495797),(745,8302003221998886633617),(751,1071959527732404363),(755,12323433926726932578318),(760,98968060395688),(762,45944568216195854193926161),(766,1400676114867347478),(771,869296444452053127),(776,16712114389),(779,9335137999664952393904),(781,1013426478418247825),(782,115),(784,1819518576525467666),(786,13208337187767973240879),(787,139103322177693),(788,16443531475),(789,16443531443),(790,16443400371),(794,16376283314),(795,15168323762),(797,1072111387911702669827462397966),(798,36574175471421784959795225),(799,36574286124867380379582496),(800,16980582645),(801,5111736727548586271152211988054030),(802,16712114357),(803,16980549845),(804,16980549813),(805,5030631860934739919242770175426704),(806,8523400165387843002538),(808,8486322008206566809615),(809,139100301918376),(810,549699785008256753769223700619),(811,36574175471427282517884953),(814,1020120928945452853645913292880),(815,1020099166546597742856454406176),(820,614090803558139192279955792038),(824,544757696995631995089851752600),(828,12550856874),(829,122607627501736),(833,122607827943471),(837,131953878499419),(840,37783396393906147640672288),(842,1035946125889323158),(850,14351864145614343323654),(854,139104395665589),(855,15089733908562725388294),(858,34155991687204313848217632),(860,3547439),(862,3285257),(863,1135033562148757543),(865,3481873),(866,1810647),(867,1121502422503882887),(869,3449113),(870,3547417),(871,9150548933144977547322),(873,9335043399330007769248),(874,136903359119539),(876,1071980969685581992),(880,3219821),(881,138550948839478),(882,72846082666534653650280601),(883,1085491218207809689),(886,8302034738949739716753),(888,34155991687194967395319822),(890,139104932290707),(891,999917327729508505),(892,98967590625448),(893,8486186877130685997079),(896,3547447),(897,9298028306845622304814),(904,3547457),(905,139104932741298),(906,1523832),(908,1080966171660525626),(909,121510397894811),(912,999899733127544985),(913,873801143792410758),(915,1085491218274820249),(916,3514703),(918,118209782366265),(919,4612122915974116999197),(920,139104932954332),(922,1974494),(924,3383643),(925,14942313105852063088706),(932,1035908187906162790),(933,8486344548204064129174),(936,13023869747030877724719),(937,5132063720829920483779974551634114),(938,31435871654542306642878486),(942,4665404862538723675837768451358734),(943,1080944184179867760),(945,117659825176744),(947,15839584426),(950,13208413754460270772294),(951,79173226192911),(952,237499880882190),(954,1139534415279964305),(955,9150449851753615007760),(956,1116995522328051832),(957,76473450434700799750193312),(959,36573843362462369485094944),(961,16980582636),(962,8486326530506415587471),(963,16980516981),(964,123709823844505),(965,134155586945236),(967,873801144060690566),(971,71939646596776408078729384),(972,12953542813),(977,12550815919),(980,7969808679346279465096),(983,9335156014062791008460),(986,124258908332215),(987,102816619479190),(988,684627416971264024),(989,136903292018869),(998,98967590600871),(1002,1139547609419382956),(1009,139104932790441),(1012,616562149832817967101484728465),(1015,1116998822540869784),(1018,76473708666583888547807384),(1021,9335137992517187346592),(1022,123709823844560),(1024,549700389471148537887999868982),(1026,102264380407942),(1028,864771402066083904),(1030,1008911879848984609),(1031,8265105217604838694970),(1035,80273610948698),(1037,1008886590141939808),(1038,16980517040),(1042,96723400707105666021908512),(1043,11806208973589243494429),(1045,123708078776477),(1047,1135006073687965820),(1049,8781668103664690380938),(1053,136903694672053),(1059,6288141257870824840332470433357874),(1067,12986944724889504055321),(1074,11437373171306787553299),(1084,614090803816416128957213229191),(1087,12550619283),(1096,9298276030114566709431),(1099,1135043460707287218),(1109,127558852722888),(1122,71939572589095693147291782),(1133,16913465539),(1137,9298275989428407902297),(1140,299615645498780756036223762457),(1148,9187559533578634264657),(1152,7932780074412939157537),(1158,136904634458325),(1161,118208238690451),(1162,1639378441399271468),(1168,3383655),(1169,2941249),(1170,132504104575136),(1171,31435871654537908059422734),(1172,9150621011627119288416),(1173,9150621011629736509529),(1174,69518842983037269615321177),(1175,3088695),(1176,9150666047626010296409),(1178,3449209),(1179,136903292051637),(1180,1017928976990388370),(1181,11142342363015744405542),(1183,138553498271835),(1184,299616552525258935523852427281),(1185,12550856877),(1187,3383599),(1189,36573843403009611417452576),(1190,12618117938603604238358),(1192,1121496924475826326),(1193,16980582620),(1194,12550815901),(1195,3088743),(1196,2039867),(1199,100617260703894),(1200,139104932790456),(1201,37480722217142522764345388),(1202,139103724560565),(1204,11142297321521979711530),(1205,124259176693906),(1206,1139543211440177346),(1207,11806425149669892284448),(1208,106394327265865868990152736),(1211,16980582631),(1213,15503802538),(1216,648567828726947869),(1220,8523400182430742945926),(1221,139104597229739),(1222,34155991790804699544371238),(1223,139104596893867),(1226,1121523864993988761),(1228,1139543212849643722),(1229,9334921798841869369497),(1230,123709018415257),(1231,118208238657678),(1232,963850593868234838),(1233,3514721),(1234,16980582573),(1235,13087752374),(1237,873801142382968966),(1238,255041945181136770822800809998),(1241,7084391982655930638369),(1243,7084369463005371957271),(1245,1134987379708313724),(1246,837755852756664378),(1247,1116998272919207993),(1249,1139531664957218976),(1251,1445681871819423761),(1252,8264843986837359870045),(1253,124259176767669),(1254,3383607),(1255,12550856858),(1256,16980345013),(1257,19647073926779507122053142),(1258,12282282131),(1260,3383639),(1262,16980476085),(1263,819735405792378934),(1265,106114617548960),(1266,102266795728953),(1267,91277921235013572783104045),(1268,9150593984536427307062),(1269,123709823844512),(1270,118761685827734),(1271,9150593972441799458873),(1272,8265006121372351594529),(1273,136904298913985),(1274,14315123807345938333762),(1275,126456052441227),(1276,1117015858930720855),(1277,999895335282360459),(1279,999901932352118931),(1280,67706930258886040453578785),(1281,15973753047),(1282,12550815883),(1286,7896075761092322623542),(1287,67103315912804819283296390),(1291,122060220686486),(1294,8781523983528879317165),(1296,3383631),(1301,4564091870279516556214114538356800),(1302,1085494517078286505),(1304,123708011618457),(1306,130857387450534),(1307,13208413754460270542886),(1311,74962293218737005958398120),(1315,1085498366644265136),(1316,3481969),(1317,1134987379708313691),(1321,118210050629785),(1322,9335065932723790733506),(1323,8855473083357954695207),(1325,999917878962053270),(1327,1035927975893524519),(1330,102816753819802),(1334,54408008319310178454085665),(1337,455616342022563348727372857480),(1342,13872496542762075086873),(1348,96718529974000387191210001),(1350,9187577545776241746090),(1353,299615645646426766220542205984),(1354,12655605966224877092920),(1366,34156139337732941200875552),(1368,85770296369245),(1370,123708011397270),(1372,9298122867041077305433),(1373,1080959577744744497),(1374,1080969473349263407),(1375,34155991687204313848209440),(1376,138548666392600),(1385,1116998273120706712),(1388,13872496542762007986201),(1397,98967590600829),(1398,7121280982050149761170),(1402,999887088542425227),(1405,1013431976446238880),(1408,1957934),(1409,1013431976714641568),(1410,139104060383445),(1411,123705394077835),(1413,702645114417979425),(1416,123709487784078),(1420,102814740168732),(1421,123707608735891),(1423,12986944727638752886809),(1425,136905573990569),(1426,34155733486830477375823897),(1428,16107044923),(1438,29319698144468883111936022),(1445,1657386792527863856),(1446,1585329197751697440),(1447,1121502421899804825),(1451,8191345248616529952907),(1455,3579064711052293357600),(1456,1544765462205054998),(1457,16980345005),(1458,1892574),(1460,122056529330315),(1462,1657386792527921249),(1463,13577348635934797389921),(1467,29319661219450040407744537),(1470,100616656593031),(1472,11806479192865622130720),(1483,1121520017039089872),(1486,7158178969948368552070),(1489,1085468127255675049),(1490,124806851911818),(1491,123709555318977),(1492,12322934001328429162566),(1494,131402378166411),(1495,36574286156395326617550880),(1496,106394622792095407274688544),(1497,96718234826095207838384153),(1500,1532043),(1503,7158178958401818673286),(1504,4888650045273050160963861810184224),(1507,1657386792527601681),(1512,1085490119702847633),(1519,12618009843415447429145),(1521,999917325514842247),(1522,122056059527303),(1528,126457192980614),(1531,54407565547911714012545164),(1534,118761685926041),(1537,102816753819818),(1540,132504104468625),(1541,7084346957107501006992),(1543,1121530462131069129),(1545,1121502421430042769),(1553,4464548965583463874585),(1556,1121528813870317752),(1559,16980517084),(1561,1932097572362125344),(1564,1860043276859138130),(1573,12953452701),(1576,12987052816778589241376),(1579,34155991763780352531103776),(1580,12953518113),(1583,9150621010532305518689),(1587,9187491965288492302489),(1594,34155991763778153507848224),(1595,999899733328863374),(1601,76473745668175471400386712),(1603,4612122915974116933661),(1604,1116992773347090489),(1605,648596970684858415),(1606,102816284008602),(1610,1135006073687965787),(1615,139104060448981),(1617,132502896590993),(1620,1085463729074946190),(1621,119311374639250),(1624,123707608768654),(1625,100615448510550),(1629,106114684625049),(1630,106114214731921),(1631,106115020095641),(1632,106114483224721),(1634,36573843430029008950460454),(1636,139102986313901),(1638,79170877382671),(1641,106115221553297),(1642,9335169526511208620205),(1643,12550750355),(1646,4827785482278861670450123736801302),(1653,968380584526274698),(1659,71938244391981243870298246),(1663,1116954837042126938),(1666,11142297321521979711502),(1667,118210050654355),(1669,118207634554904),(1670,1134986279256449039),(1675,11031603344631304355874),(1677,11142914363602015477798),(1689,963870386017198219),(1690,15436562534),(1692,8486511180284925698087),(1694,84122774093914),(1699,16913006656),(1700,16913268832),(1701,1504258906229702670),(1702,1657386792259026961),(1703,16912924726),(1704,16913399920),(1708,16913317990),(1715,837768498281513018),(1716,999895335282352263),(1724,824256600088977543),(1727,999901931882307726),(1729,8892204438074592379026),(1730,8855301930079440609313),(1732,864793943195304000),(1735,1035945574924869696),(1741,8486322008206566809616),(1746,139103388950701),(1748,1008891537675518010),(1749,123705327009934),(1750,1117025214175510701),(1751,1585329197751664672),(1771,842274847291949210),(1775,12483428368),(1777,55617118610871343442477204),(1779,842261101517365390),(1783,138553297805468),(1784,9298172445125053251740),(1786,1121502421899878560),(1792,118210453250190),(1802,12550750365),(1803,1121528814205984944),(1815,31133049948863736691679246),(1821,9150548930945954291766),(1825,1117015867252736089),(1828,12483493912),(1829,1597626),(1831,106115221545133),(1832,299615645461891771488432029721),(1835,1818799),(1836,8892344075503443116185),(1839,136904298733721),(1843,67707852749232456374354064),(1844,1008925627905581208),(1848,74960559017599351705911430),(1850,14027415690),(1856,1135033558256771143),(1858,999899733328896147),(1862,9298276032309361516649),(1864,999887088743727243),(1865,13208413754460270682150),(1869,12953518237),(1875,13577348635934461534225),(1877,132504104444049),(1887,124806650757288),(1900,136903225057464),(1905,122060287959235),(1909,13208413754460270772262),(1913,1121521114201645228),(1915,810742502202212376),(1916,824254950418882710),(1919,999901931882307729),(1920,999895334812565649),(1922,14362820694),(1925,139104396001450),(1926,1008905284121591904),(1927,9335137993064527020204),(1929,9150620988537844391975),(1930,12953452689),(1943,106114617442449),(1947,279794095952431733781381193750),(1949,34154552733070276633559054),(1950,788217906056077447),(1951,15975425339125202829350),(1955,999905782454812829),(1961,14362320982),(1962,12483739702),(1963,122056327962763),(1970,1657386792259166225),(1971,136902151151773),(1974,16175055023),(1975,34155991687204313848086545),(1977,98967590600794),(1987,36574175471427282584993817),(1990,136902151151776),(1993,1080990361923018823),(1997,1121530462734917785),(2000,106114483200145),(2010,968374535937212561),(2011,1360122824748253201),(2014,16913465464),(2017,1135043453593067613),(2019,106394622792077815088644128),(2020,102266662387880),(2023,13208332681419566800943),(2026,119311374639259),(2027,12987052816778924843040),(2030,102816216883354),(2031,702645114417717281),(2035,10201571352),(2036,75264635291046463315312792),(2038,8781492448434943303822),(2040,16912678936),(2042,8781474434036165386382),(2050,1139547061072363632),(2054,12953428113),(2062,16107651184),(2064,1080969470195408960),(2066,614085967522769794793001386134),(2069,792357796324418850233786949664),(2070,34155733486830477442932768),(2074,16912613392),(2076,1013431976714764481),(2080,2064570),(2081,12886425664),(2082,1080966725309087856),(2085,15033909344),(2090,206716307021912),(2098,123705326944391),(2106,999899733328797831),(2107,873798944500670602),(2108,80273610948733),(2109,10469466140),(2111,1116971880478531599),(2116,534854175943384603354314457224),(2118,6862891440529069260833),(2120,999917878961627271),(2123,702645110793838625),(2140,5387097863744825712655),(2141,131947905630289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576210 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x674498897111cd 0xfbc55d8be517c6 0x242403388630a7a 0x1484270878882ab) (w 0x1bfc4d1815507ee 0x295c01c8e15108e 0x242403384ab012e 0x65c0cf90248073)) (q (w 0x1a6c369862d0c8e 0x33ac4a98039112a 0x1b146a8853d1166 0x1c05a84570582) (w 0xcc093403982a6 0xce0a98039006e 0x90c4bd806906e5 0x24017868a806f))) (q (q (w 0xbe46c800f002e 0x407477f80931afd 0xe6017800f0012 0xe4033d0452039) (w 0x2403340398012 0x2d60fc89d480d3 0xe42918069005d 0x2ca4019887c805f)) (q (w 0x1a60f283c68073 0x14ec2dc85250ab5 0x184430d8460824f 0x3e6c2ae8afb1db2) (w 0x54e0d884f306a6 0x354480e803301a5 0x8e00080228067 0x1aba002c0010009)))) (q (q (q (w 0x439d40d38002 0x56e00089f482ab 0x145a0c0c0010d49 0x44b141af8002) (w 0x7260008448837f 0x1920e8c0010765 0x138427e40018002 0x74e0808ab480cb)) (q (w 0x272a0eac13910fd 0x1b403b41eb8a7a 0x7b629d903880ef 0x1fea0f9c06d15d9) (w 0x14ec2d941f58a76 0x82629d877a840b 0xaaa105c1d70ce1 0x180403e420f80da))) (q (q (w 0x30630e80c080fb 0x39c210cc53d1311 0x14f44c5421d80da 0x3e0078654843f) (w 0x32aa0adc18102b5 0x20ec3dd833b018e 0x6064a1882e818f 0x148c5f2801d02e5)) (q (w 0x4cc18f806d15a6 0x26ec0fb8097064a 0x3cc50289cf0272 0x10bc2c1401d8f6e) (w 0x1ce4490826b0a0a 0x118c3a3873d0d72 0x8b447186350a8a 0x20bc601833905f6))))) (q (q (q (q (w 0x26ec0fb8097003a 0x4e409988df0a2a 0x3cc2b28905140a 0x86c0ef88910ac2) (w 0x220c4e7812d0f6e 0x343479d401d8a7e 0x25c0b9890b033a 0x14ec0fb83250e6a)) (q (w 0x77c09c88ed1376 0x2e943db89cf003a 0x220c0798891140a 0x7618f806d1136) (w 0x3cc0a0833d0631 0xcec1a28180825b 0x4b60968363003a 0x3fc3ec8dab11d9))) (q (q (w 0x26ec0bd8183064a 0x4cc09d81390ff2 0x1b444d812d139e 0xda404d882e825b) (w 0x65c0b98cbf0a46 0x137c09588ec8137 0x1bbc74690911346 0x111c13486f1119e)) (q (w 0x1ecc03f828b0536 0x842095c90503ca 0x1f6407088cf1572 0x38bc3814141919e) (w 0x12645a78f8d04fa 0x352c510873d0a92 0x1b4434853f119e 0x83c35088c48303)))) (q (q (q (w 0x25c07689bb173a 0x1fc0408de70136 0x1b443481410302 0x30e204dc905117a) (w 0x15245af873d0a06 0x26ea0c0c00311be 0x25c0b88d690276 0x7de03f80811bce)) (q (w 0x35a44dd813b13f5 0x26b404b420f93fe 0x226c0c081f7041e 0x50418088cf0136) (w 0x2044d6409b920a 0x220c34288de83ef 0xf442bc84450136 0x60472b409b919e))) (q (q (w 0x7dc04b83d10602 0x26c22281971136 0x21a204dc8cf0282 0x26e820809b025a) (w 0xdca0a0c12d2081 0x4760998955023a 0x3d9c3c185eb0a95 0x620c0ce9b0442)) (q (w 0x3afc36c41f78bea 0x41611f8104841f 0x198210dc9a70381 0x364260830b125e) (w 0x912110ca171dc6 0x71410d819108e6 0x6460e083ad0756 0xeac082421b866e)))))) (q (q (q (q (q (w 0x64410d81c1038a 0x6461af81c0820b 0x18944048f3f0eb1 0x167436289a1028a) (w 0x1cd42e3875f0d3a 0x22e40c8809703ca 0xb0483c88bd0896 0x71419b863713be)) (q (w 0x4143a481c1075e 0x221a0c8c8050d42 0x644141421b9e2a 0x22e45b7875e8447) (w 0x22f43b4844b1332 0x9ac112c67d128e 0x7941d683af038a 0xebc0e28224844f))) (q (q (w 0x24ec10d4225875a 0xeb40e289990ebe 0x8944b4827d1496 0x206c40b82272172) (w 0x8b42e885db0446 0x20cc19b89df03ca 0x7140e083ad0322 0x41604b81050e92)) (q (w 0x4140c8c35f1009 0x3e4c18a41c18382 0x5c0e0421b8fa6 0x8966d282c68447) (w 0x1faa113c9d10fdd 0x410433e8229823a 0x5f40bb853d0286 0x89e36282268287)))) (q (q (q (w 0x3a6a0a1c14302ee 0x3e34536422f8fea 0x8de0bb8c13201a 0x3e8437c8e151acd) (w 0x50c60982371ece 0x8de0a1895902ee 0x14f40b98e911201 0x58c25c423d82ee)) (q (w 0x82c5fb846f09b2 0x14f403d8c4b04b2 0x40d203dc9131ece 0x1b1403d8df50302) (w 0x50c11b8b0b047a 0x2c2a03dc177030e 0x184007414383b2 0x8f4489909103ee))) (q (q (w 0x3d9c0bb853d026a 0xe6a0b1c07b0286 0x2d5c03c81f70d8e 0x58c26c857701aa) (w 0x244c36287c51ece 0x5dc29e8143026a 0x8bc7f840d580f6 0x1ec0a186c501aa)) (q (w 0x79c3e5407b82ee 0x244c29e85a481ab 0x16c17c800e826b 0x14f40b7817102da) (w 0x4cc825405b9d36 0x1ec0bb805b00f6 0x36a457a881a80b7 0x97c29e83631a0e))))) (q (q (q (q (w 0x1e9c0b1d04b0287 0x5dc02d87ed02f2 0x4da02dc07b01aa 0x5b629e877514aa) (w 0x4f609e80172082 0x16c09e89131009 0x201209ec17704be 0x4f455a80fb04be)) (q (w 0xdba07dc17700b6 0x97c6838261020a 0xab417985f0820b 0x40340828f150736) (w 0x410207dc17701f6 0x4c583816d0276 0x377a07dc05b01f6 0x5e43f9410582f2))) (q (q (w 0x89c2da413d8f5a 0x1b140f6416d89be 0x41402d817702da 0x41603d80d501f6) (w 0x5b63d081790fcd 0x1b41d883af1271 0x13420c0c1771226 0x14f426f84f70772)) (q (w 0x1b140d541d984c2 0x14f4082818103b2 0x41607d805b02ee 0x98432d817709a1) (w 0x1b142c7418181f6 0x7660bb80130357 0x14f40e9809302e1 0x4cc0b681aa83a7)))) (q (q (q (w 0x3540c081d903a6 0x41407d826100f6 0x1ec20b6c17700b6 0x11820bcc7f702f2) (w 0x15741098def015e 0x5e426f81ed174e 0x1ec06a853d093e 0x5dc02d810501f6)) (q (w 0x375c007407b82da 0x12141cd809300c6 0x14f403d8cb10266 0x3ec130805b02ee) (w 0x1e5a007c30f020a 0x156202dc5ff0aca 0x19203dc53d026e 0xd2462c40658a7a))) (q (q (w 0x181c021800a815f 0x5dc138404381ea 0x181c74d80d681ab 0x35e00480438086) (w 0x270c4e880d50126 0x3c426d83d70d8a 0x1bdc0bb899f00c2 0x378a06ac00f0a7a)) (q (w 0x2e400a8cbb069e 0x130c8068805002b 0x3c465f80d504be 0x1bdc0bb899f00c2) (w 0x2baa05cc00f0a7a 0x18400a89bb0396 0x285c12f86f7002b 0x403429e80f1133e))))))) (q (q (q (q (q (q (w 0x7140e1889681ab 0x3ee52f8d1a81eb 0x1afc33e8cff0de1 0xa2c5b2812b1ab2) (w 0x47c81a803900f2 0x1b449282b90736 0xc426b806500fe 0x24404b80d50d8a)) (q (w 0x14f44cf909109ce 0x3c426d80090086 0x1bdc00a899e8063 0xc429e80f1142e) (w 0x1b4015800f0172 0x165431a401582ee 0x11d4061842109ce 0xac0188015039a))) (q (q (w 0x5dc4cf806100da 0x3c450b80b90dee 0x3a00ac53d001e 0x28a007c015015e) (w 0x51a00ac53d09c2 0x3c04483c114a6 0x5bc01280150063 0x560bb853d0202)) (q (w 0x543d484e10061 0x56012810102ee 0x224c3d5818b11c9 0x14f400a8172804b) (w 0x4f200ac10102ee 0x79c2c78521005a 0x5bc40686c50266 0x5dc29e825f02e6)))) (q (q (q (w 0x4040068009001e 0x5dc12f4009802a 0x377c0c290428063 0x20340f380090087) (w 0x26018800f002a 0x1c468584e114b5 0x4c44387a1030a 0xd6200ac00f0a7a)) (q (w 0x4940238fb5039e 0x2ff4248812308e2 0xb4c004800f0c36 0x14f42708a5b02ee) (w 0x14f4270855d01e2 0x3ac252403182ee 0x13dc08189a6808f 0x156c2ac84510ba6))) (q (q (w 0x79c02186c50a7a 0x3c08d800f02ee 0x55c83d81488087 0x60c0a38047100a) (w 0x14f412790432096 0x10c0788009001e 0x1384362878880f3 0xdcc021c04300f2)) (q (w 0x14f409d817100c6 0x3bda031c04302ee 0x72c0e681851622 0x5400c8093039e) (w 0x10c68388090956 0x56004800f02ee 0x540188e150a41 0x3c03188090382))))) (q (q (q (q (w 0x10c0bb8d070012 0x50c4d9816e802b 0x14f40d183c101e2 0x10c004800f02ee) (w 0x6240b54009802a 0x294c2d6880d026a 0x3c02180150012 0x70470a400982ee)) (q (w 0x560e780f4801f 0x215a00cc5e90e61 0x2342018c4391346 0x1fac44588df190e) (w 0x14f43208e428087 0x18e29e87cb1572 0x1e629e834d1c85 0x22619d83fb0cf1))) (q (q (w 0xc34532871b126d 0x11a429e86990112 0x2c8c34d80790127 0x2ae403184c10cea) (w 0x3f9c29e8e430f96 0x2584320809280c7 0x3c1403a80a392a6 0x2ae203ac53d0036)) (q (w 0x18c26580751ea6 0x18e29e84c11c86 0x12c03c80a3127d 0x187472184c111a2) (w 0x2a32031c53d00c6 0x21a203ac23f038e 0x2be33e80798196 0x2f02031c53b00c5)))) (q (q (q (w 0xc438740b98872 0x1a842f188251782 0x30e05483608063 0x273c4af80a90f99) (w 0x28144a18cb30f6e 0x22fc079867d119e 0x1d9a054c53d1e0a 0x8643e685eb0476)) (q (w 0x1c29e896504ea 0x1b41999042800f 0x2d440240d58e2a 0x41dc2a88879012e) (w 0x1c05d8467203a 0x2d7a003c6a10aca 0x8e21c80230a02 0x178c05d8bc10ac2))) (q (q (w 0x34d41e88f87203a 0x200c43b886f000e 0x35482186a10d0a 0x18c38a80a900da) (w 0x3ae0e88b3c81ab 0x40742f18bc10872 0x1c69a83d11f0e 0x228c44588730666)) (q (w 0x1b435080d5102a 0x18c30e87150152 0x257c0614007a082 0x28145d280cd139e) (w 0x30e18f80cc8153 0x314079806d0151 0x4cc4e740a98a7a 0x19f439787eb01ab)))))) (q (q (q (q (q (w 0x30c0548d47025a 0x1e0368063000e 0x14f405a859904d9 0x19a429e83970aca) (w 0x30e0fc853d0aca 0x1a44611868d0c7d 0x19f400e40f58666 0x412c1b180cd0152)) (q (w 0x46a003c00711a2 0xcd475f401d80da 0x3fd400e80c51fda 0x1a843418097011a) (w 0x1b40d1880d0a7a 0x22ac1df878a819b 0x1a080c53d0aca 0x1c0d180d5003a))) (q (q (w 0x167480e400780da 0x4162b28cdc803b 0xc844a683cb1a6a 0x46e19680e10d42) (w 0xb0c310843b02a9 0x151482a8a7d090e 0x1df4088830710ae 0xb9c36687010e7a)) (q (w 0xf3408d873713b2 0x3d5434380e1065a 0x187403187152082 0x47e29e80070036) (w 0x412091c5650175 0xfa406f41058d42 0x33c82a8ad905e2 0x1df408881130a8a)))) (q (q (q (w 0x1cdc4ec86cd0e7a 0x33e0708321167a 0x2ec04b85511211 0x277427740df851a) (w 0x1ec421c8909200a 0xf441088b7702a2 0x244406f85651206 0x2374433867d01c2)) (q (w 0x218a06fc53d0036 0xa3405d80970aa2 0x178c0118bc0824b 0x21841e88f8710c6) (w 0x21a409285610aca 0x3d435087ff10ba 0x25a011c53d0036 0x1c440a6821f07ea))) (q (q (w 0x1d1c2b786390392 0x41458f863f0436 0x2f7c01883cb09fe 0x38417380cb019e) (w 0x3d41b186a10046 0x8e031853d0036 0x25341e5810511ad 0x216407082e70642)) (q (w 0x18c06f80f50046 0xd8c29e801b0c3a 0x8e0038c89023e 0x226433e81451221) (w 0x2834428403191ba 0x363c0a28e808197 0xcb406783cb020a 0x6c33e80cb01c2))))) (q (q (q (q (w 0x2d8419040cb8a7a 0x7ac44b83cb0582 0xcb40708565020a 0x3aac5588544819f) (w 0x276481a80330e7a 0x235c4a682111f0e 0xcb40a288df019e 0x32c42c888b01c2)) (q (w 0x47c01180310c3a 0x14f403180070036 0x4141e888e48047 0x19f417383150796) (w 0x38419688d10d0a 0x18c01188eb10b6 0x14f4003801b0c3a 0x226408e87148047))) (q (q (w 0x6240be81770fee 0x7469a40318046 0x18e42cd8101042e 0x1cf43be8a7d0cce) (w 0xcb4820811b13b2 0x222c5d48542803b 0x1c940a283cb1b0a 0x33c08280bb0e7e)) (q (w 0x740c48565029e 0xac01880e1065a 0x8c03180070036 0xbac39b40cb8a7a) (w 0x363c0d1832112aa 0x33e0c480e1028a 0x4fc33e82290369 0x5f4003802b02ee)))) (q (q (q (w 0x32c06740df8046 0xc4196801d01be 0x1c00d802b00c6 0x1eba003c0230a7a) (w 0x2fdc315849d0852 0x38540ea8457043e 0x2640d089550266 0x1a84825867d11da)) (q (w 0x1c46881770a7a 0x3922003c53b0046 0x1f2456080070152 0x42c04b401d800e) (w 0x2ec3e985511c92 0xd43e580630aca 0x26fc00387c10a76 0x10e46194023803a))) (q (q (w 0x178c4128bc10e1e 0x1f441e881510fa6 0x1f5c03186a10046 0xd43e5853d0f8e) (w 0x1ef43e487c10a76 0x2b0400e89bf000e 0x392200ec0070f92 0x1c29e801d028a)) (q (w 0x32aa003c0071fe2 0x14f405187130dea 0x30a476c8e66803b 0x1c29e85a101f2) (w 0xc629e80c68047 0x1c29e86411905 0x32347ea80748133 0x1d629e8457126e)))))))) (q (q (q (q (q (q (q (w 0xdc433e801d119d 0x6c78288bf01e6 0x76003804b0a7a 0x1aa054c021000d) (w 0xed4326809712de 0x1c441c8839504fa 0x3fa42a2831f0e8e 0x19044a9898f0a0e)) (q (w 0x1ae00380630a7a 0x122a063c977000d 0x30404b805b0b36 0x50202dc00700c6) (w 0x1ae33e807700d6 0x14ec03580c7127d 0x1ae003804b0cf6 0x1ac1ab8099015d))) (q (q (w 0x187402580a90a76 0x154404b406b800e 0x9f41da864d11b2 0xc7c3a38711072a) (w 0x263c2838fe90a8a 0x18c29e864112a6 0x385a03bc8d1000e 0x2e0413e88730112)) (q (w 0x215c3a38711072a 0x16840118439063e 0x234400e80070096 0x1fac06a8872803b) (w 0x1c44299838906fe 0x7446c8daf0e8e 0x228c031807711be 0x16a00ec53b11a2)))) (q (q (q (w 0xd5c01188d92176 0x1ac44588d1003a 0x12c29d80a90cf6 0xd3200ec61d000e) (w 0x254c7f480238126 0x1c29e864100b7 0x1d8c4a1834c80d7 0x1c025853d0062)) (q (w 0x8c05340778c3a 0x1c025864112a6 0x8e49f853d114e 0x14f402d408991a2) (w 0x12c02dc0070c8a 0x6bc2a24093800e 0xd34388873d015a 0xc841e6873713b2))) (q (q (w 0x21641e880e1064e 0x19f440a88d311ae 0x18c0498d4700f2 0x1dc29d853d0036) (w 0x19140a682df003a 0x23b2049c61d000e 0x24c468867d00b6 0x14ec003861d0096)) (q (w 0x42ec5e890348127 0x3845bb82110872 0x19f446b885907a2 0x18c0358d4700f2) (w 0x7403b853b0036 0x12c29e80930ec6 0x1d8c044861d000e 0x1c025853b0126))))) (q (q (q (q (w 0x80200ec53d0c3a 0x8a03bc3570132 0xc40668a010312 0x7430e804b036a) (w 0x16c0574023800e 0x1c30e804b036a 0x8c03b801d0046 0x6d4003861d0096)) (q (w 0x57a00ec53b003a 0xd3408380210182 0x1b400380218c3a 0x66c6044023803a) (w 0x2cf410890bb206a 0x234442c83d101c2 0x51403c8d590cfa 0x1c0318023069a))) (q (q (w 0x14f400e806d0036 0xa5403e40318a76 0x747c6800680b7 0x1d8a031c03102ee) (w 0x5dc031853d124a 0x1c30e804b0062 0x1b402d4077803a 0x12c40c3875c80b7)) (q (w 0x9f42ba82a70572 0x16c1ce809700da 0x1b400d803102ee 0x18c3b18023003a) (w 0x1874003804b0a7a 0x1f6200ec53b00ee 0x1f24025867d00d6 0x14ec30e801d000e)))) (q (q (q (w 0x761a38556800f 0x5c1d681c10bb1 0xce416483168047 0x702018c00703f2) (w 0x2df420b8ba301d2 0x1d8a031c0071df2 0x18c05a8a351b06 0x14f435081f90062)) (q (w 0x1ae091904080c7 0x1de32484690d35 0xbdc15f83bd07c1 0x1a842b2845900ee) (w 0x11401881d70a7a 0x9d2018c06b000e 0x14f4136845903de 0x1c02280310186))) (q (q (w 0x1c07781a68063 0x1e60a5904080d7 0x19ec1d8829f0c2d 0x410466a80bb0bc6) (w 0xc400380450d42 0x255c3b6407980f2 0x27942ce83d10cce 0x410c38a8d35203a)) (q (w 0x158403b904080fb 0x14f40188f0500fa 0x1ae035800300f2 0x1db4202854d0ead) (w 0x17ac1e885610baa 0x34d480e8225046a 0x1c02286a10e2a 0x1e4018853d1e0a)))))) (q (q (q (q (q (w 0x3be433d904b00ef 0x1ac003804501de 0x2340ee80b68113 0x1d8c4a089f71bbe) (w 0x410c38a8d35203a 0x269c003804500ee 0x1f42b0805f0c72 0x3c1401880790006)) (q (w 0x412c03580890a7a 0x65c65f4031a082 0x19ea02fc0070062 0x65c1b4805f13c6) (w 0xd3400380450062 0xc42b281ea8063 0x291c24b82fe80bf 0x5840b481290242))) (q (q (w 0xa646518ca9009e 0xd643b181fb0462 0x18c018853d0d42 0x7a2027c007008a) (w 0xa7c516824d0122 0x14f402f804f0366 0x732027c007008a 0x1d8c11882d919ae)) (q (w 0x177c2bc853d0552 0x159433440638d42 0x13c02f806303de 0xc400380450a7a) (w 0x19041868118809f 0x17e30e804b0146 0x114027801d0041 0x1e8a00ec0070062)))) (q (q (q (w 0x4e40e2402188ae 0x3140798d7903fe 0x29ca027c0070a7a 0x574462827b0052) (w 0x3f7409c816702ca 0x8c40278359084e 0x177c003853d0ec6 0x45a014c6a10042)) (q (w 0x177c14683b1014a 0x8401486a100c7 0x1c0228031003a 0x40d433e809a80d7) (w 0xa5c02183c11ab2 0x17c001842704fa 0x1d8c11885df009e 0x1a84035804b00ea))) (q (q (w 0x1c022861d0a7a 0x1c8a001c01d0062 0x3cf40034043802e 0x12c021800e8097) (w 0x840c681330bbe 0x1c02286a10006 0x17c49f40038062 0xa47868231009e)) (q (w 0x842ef800311a2 0x1c0228031003a 0x8403140038d42 0x1a8400380450062) (w 0xc09983ce801f 0xc40038045001e 0x28741a988da8007 0x51400386a11c9e))))) (q (q (q (q (w 0x32fc3b1400f8a7a 0xc007819706d2 0x1c022853d0062 0x158c069874e8007) (w 0xe29d8002800f 0xc39a400f9cae 0x860018b64803b 0x25a014c3150f81)) (q (w 0xc351400f801e 0x10e7eb8fc68063 0x1162b5856d16d9 0x12e0db893b1041) (w 0x162a027c09b0f65 0x11347b7405f8b26 0x1ae3628c2e80c7 0x1e6c3df84151105))) (q (q (w 0x1a14451407590de 0x392434386ed00ea 0x1de00190411bbe 0x3c2c78782531039) (w 0x156c581846080f3 0x6f4003407d8006 0x2260018f6c800f 0xcb4048c47f0629)) (q (w 0x3c1444087bf0d9e 0x26619686668127 0x8e00680130045 0x235c46e8eeb11b1) (w 0x28e0018b688137 0x29639b870100d1 0x136c7e480d70395 0x11c07889c30146)))) (q (q (q (w 0x2023ccbf0d8a 0x19745d78151102a 0x11c78284c907a2 0x110c2ce86571c92) (w 0x1c5430e901d1a6a 0xc5b2904b2082 0x1b47aa4001803a 0x18da000c001008f)) (q (w 0x5c1d783b103e6 0xa2c68240018002 0x1fcc3c887f10102 0x22042af887a802f) (w 0x3aa051c7bf0f36 0x2846ef40a787a2 0x395c46e8d351c92 0x65c03680a30d0a))) (q (q (w 0xcc00180010336 0x841a68001032e 0x2647244001a096 0x1cd400040998e2a) (w 0xc25f40018006 0x28e001855c8143 0x5ca054c0030ab5 0xc0ba40ad8006)) (q (w 0x2d6001816e815f 0x27fa05bc00302e1 0xc51540bb8006 0x30e00188008183) (w 0x16aa063c003141d 0xc6b440cb8006 0x33e0018be4819b 0x3962069c0031be1))))))) (q (q (q (q (q (q (w 0xc74240d58006 0x146001805081af 0x3d5a06fc0030c95 0xc83a40e98006) (w 0x2f600180bc81d7 0x3bfa07cc0030a31 0xc39041018006 0x41e0018c5e820b)) (q (w 0x3c0207ec00301f9 0xc07b410b8006 0x45e00184ba81ef 0x1fa208cc00318ed) (w 0xc372411b8006 0x47e001854e823b 0x2fa090c0031e8d 0xc10640bf8006))) (q (q (w 0x49600181528247 0x882094c0030ded 0xa2c23e40038006 0x1c546ef859d0257) (w 0x10e469a81e50066 0x2a403d809709c2 0x1b1430089a713d6 0x4b60cf806d1406)) (q (w 0x3f2209ac40f041d 0xa6c04b89e306d2 0x67c20a901d1bbe 0x4de518812d1e0a) (w 0x403689a71a6a 0x27643be8098827b 0xf4426783150b3a 0x3c140198e490e2a)))) (q (q (q (w 0x4b409e8d350133 0x142096d0410002 0x173c2148763054e 0x12342df861b0a6e) (w 0x46c60980d30d8a 0x12da028c12501ee 0x7d4069c96d089e 0x17e42f1819f0412)) (q (w 0x392c09680010237 0x1fc05b4125a082 0x4961a68124825b 0x25a09ec2610569) (w 0x98415d408d811a 0x50e67b80968283 0x169a066c0cd012d 0x98407c414984c2))) (q (q (w 0x1e6130807881f3 0x25a044c089012d 0x984605414b9e5e 0x5461308784829f) (w 0x25a07ec26101f9 0x42c04b415386d2 0x556130874a8217 0x25a026c2610099)) (q (w 0x23c04b415793ee 0x16e02d8096811f 0x88a04bc191012d 0x27a009c00d0026) (w 0xec4011409f8012 0x54c65f8fc88047 0x412c6ef81871c92 0x40bb805b0296))))) (q (q (q (q (w 0x32fc65e8fc880b7 0x52e806800102ee 0x1c5480e863d1c91 0xa6c6ef415383ca) (w 0x27c0a9814b203a 0x7402d8d350002 0x16e07380b48003 0x1b47aa80210001)) (q (w 0x34d409b80988003 0x410409280090002 0x26408d90408133 0x61a680210002) (w 0x11c000806d134d 0x25bc2b9870a8003 0x4180831310d6 0x11e0f288810b3a))) (q (q (w 0x50a04cc0012085 0x23408580cf01ce 0x10f403187bf0f36 0x46e43d87190b3a) (w 0x18c69e810b1bbd 0x34d47c3859d1c92 0x264194811b0d0a 0x2c0418081570046)) (q (w 0xae47b787a680c7 0x1f2c72180908237 0x18c82540919182 0x23c0a14063a03a) (w 0x39c0858146824b 0x62401a80cd024a 0x27c201ac1770002 0x206c07380b50216)))) (q (q (q (w 0x24a41e88091019a 0xca401a88e511ce 0x5dc004809f0132 0xc040ab800100c6) (w 0xd638a8b010046 0xf92031c4c9014d 0x794023896906ce 0x25bc38489470512)) (q (w 0xca480e80351a6a 0x1438f40478132 0x1c04394846d10ca 0x2143ac87570826) (w 0x76c51b868500ae 0x363c2ce81e5131a 0x224c44688952042 0x16000886b100e))) (q (q (w 0x4074264832907e5 0x2404f80051a6a 0x56a02bc035008e 0x20c20984c5099a) (w 0x189466280e301ca 0xa241e88755124e 0x23944738d391252 0xca402b881911c2)) (q (w 0x11c004809f000a 0x1638a80350602 0xd626480b918a1 0x16a023c0890009) (w 0x1ac0024057825e 0xd47e788e480b7 0x24844d1805b0036 0x209419487090e1e)))))) (q (q (q (q (q (w 0x15842f185f90602 0x264002804700f2 0x1e1c33240358e2a 0x27c7e789210efa) (w 0x27c2648d350652 0x11c82580790ac2 0x1c5404c8035000a 0x15c1e04005a082)) (q (w 0xa66c78028806b 0xc5435a829300ed 0x6c1e8859d152a 0x40748218d3513ca) (w 0x14a426084391406 0xc04000862708f2 0x133c23f40479602 0x95403a4057862a))) (q (q (w 0x6c1e880930212 0x21ec43e859d1406 0x16e19486870602 0x29243ba8f651bbd) (w 0x209c3bf870d0982 0x40743f5859d06fa 0x1a1419480470046 0x14580809900b6)) (q (w 0x167412a40479a6a 0x16e43d887d0f36 0x2cc43e80071dd5 0xc241b3801f00aa) (w 0x7944b483ef04d2 0x1c2449089cd128e 0x17200fc329072a 0x80c2ce896f0e22)))) (q (q (q (w 0x7c144901c80bb 0x26419481e500ba 0x6a00fc0471a6a 0x267472484cf1406) (w 0x327c28987531782 0x178c011904313ca 0xc04000801f0bf2 0xf4402b401f800a)) (q (w 0x7e00f9040808f 0x7d464f85c10b3d 0x2b202bc5e300be 0xa4c073823300fe) (w 0x10540668ddf100a 0x16741e880471c92 0x26480e8d350652 0x2c040118157013e))) (q (q (w 0xc04002801f02ee 0x5dc580802300ae 0x1dd2011c005003e 0xa6c6628ddf0982) (w 0xca40f2859d07a2 0x27c69a901d0132 0x269c002801f0046 0x34c10440578602)) (q (w 0x17e42f181f50292 0x5dc002802300ae 0x1638a9041003e 0x1f5200fc45b023d) (w 0x62011c9a50a3a 0x6601185c30a5a 0x3da002c34d0009 0x8400240578352))))) (q (q (q (q (w 0x1fe40bf87b2800b 0x1ae4c087ea80bb 0x175a03ac1951a65 0x4e1d883ad0026) (w 0x1dd4093845109ed 0xd44064077833a 0xd60468177011e 0x1e0c28385db1559)) (q (w 0x14a40c9407992a6 0x240bb8fdf01be 0x11e42c3807c810b 0x5ec3f9407d8a52) (w 0x13ac06040898fa6 0x18140cc820901aa 0x18ea046c8870d0e 0x26f4846408f81de))) (q (q (w 0x24e00286e28123 0x3d52059c63b0ee1 0x13418d40b9800a 0x2afc5be84c1063e) (w 0x10f42ce8e490916 0x26469a87150886 0x3c05c8103017a 0x1e44f4404d869a)) (q (w 0x102c43080a70126 0x4428884f0ffe 0x3c14007861d000a 0x18c44c4079809a) (w 0x21ac40390211126 0x167424540638002 0x24e440880f10f6 0x132472180cf20fd)))) (q (q (q (w 0x122c2ce88288183 0xf4405980c1014e 0x34d4221828901fe 0x2f403184430126) (w 0x134782800f0c3a 0x4074010834d00f2 0x3a9c3cd404da096 0x7f2031c88110f6)) (q (w 0x23a03cc4f10d8a 0x1e6c3b982f50102 0x21f4440806300b6 0x40078abd0172) (w 0x1c541988e4880b7 0x46480e8f051a6a 0x3e410e8fb5010e 0x2e404c819d01d6))) (q (q (w 0x1dca026c04d001e 0x14c6668f650c76 0x1a1438a90411bbe 0x50455e81031a6a) (w 0x2e402d800f0002 0x1674666823280a7 0x1a1438a8ddf07a2 0x16c0298f051a6a)) (q (w 0x4074000800f157a 0x392c1a68099009a 0x2f4825404d8042 0x134015817701d6) (w 0x48c1314053800a 0x464098807f006a 0x9415c80d7020a 0x41e0880d01a2))))))))) (q (q (q (q (q (q (q (q (w 0x134015809f02ee 0x425a000c053000a 0x3a408c80910d0a 0x3e410e8087160e) (w 0x134015817701d6 0x40078099000a 0x3bc03e8552806b 0x3e404c8031010a)) (q (w 0x14026802b02ee 0x400780352082 0x61a6901d0042 0x186a002c0891129) (w 0xd63ba820509d2 0x600e8e4b0001 0x2412026c6c50ff9 0xd8c000404f809e))) (q (q (w 0x41eb814480a7 0x18e22b800080b7 0x203ec2390001 0x4ec00040898f1e) (w 0x2460998000811f 0x2049c1390001 0xdcc000409986de 0x2ce1ba8000814f)) (q (w 0xb1205cc3710001 0x3cc00040bd80a6 0x2ee05d80008183 0x30a066c99b0001) (w 0x1ed400040c380a6 0x34e58d800081a3 0x206bc7b70001 0x14c6d4406f80de)))) (q (q (q (w 0x38e6c4800081bf 0x2072cd070001 0x24dc00040e78cf2 0x3ce4a1800081d3) (w 0x207bcbbf0001 0x1de400040f98202 0x40658c800081ff 0x2082c82b0001)) (q (w 0x1e64000410b94a6 0x47e4d580008233 0x2091ca050001 0x385400041258906) (w 0x4be4e78000824f 0x2098cbb90001 0x14c173413392aa 0x4e60aa8000826f))) (q (q (w 0x2062c0c50001 0x484000413b828a 0x50e4d980008243 0x2029c05306ed) (w 0xd7400041458986 0xb60168000828f 0x2055c0ab0001 0x7540004037806e)) (q (w 0x13e02788ec8003 0x37a09bc1370629 0x3844e940df8286 0x52660785548287) (w 0x3afa014c0291131 0x52e78585e3024a 0x14e1248d1700a5 0x201a0a2c1ad0289))))) (q (q (q (q (w 0x2232025c1b90096 0x3dca083c06d020e 0x1e945188cbd1982 0x63c09041538f92) (w 0x40842658b3c82ab 0x22346c787c1136e 0x1d405b4157893e 0x225203ac087015e)) (q (w 0x66c12f402d805a 0x38c0bd87b882b7 0x406049808f0202 0x224c3ce829b1129) (w 0x57e00d815d90a2 0x3a42e5871b0165 0x254c1ab869900c6 0xb3432089610fc6))) (q (q (w 0x2ce086856880c7 0x1f0444980a50051 0x2961428d468053 0x2400e80210a3d) (w 0x43605289bf01d3 0x43400d802102ad 0x4840d1410d803a 0x351a086c10d02ee)) (q (w 0x6c0ae819d006a 0x3c00e8021014a 0x38c05b4035821a 0x39412f80e3805a) (w 0x7942ce84b5033a 0x225400783d51126 0x6c010802881cb 0x434428800f01ca)))) (q (q (q (w 0xa600e80351132 0x847798ba50271 0x48c00780f300de 0xa401acd470182) (w 0xc6418f80e880df 0x1bc01480c10206 0x147c3568d4681cb 0x24418f83610346)) (q (w 0x35c097831903e2 0x3142b28ba5020e 0xa4060812301ca 0x77c25a406f80de) (w 0x40c07e80d705fa 0xf54449859d001e 0xd444c801d112a 0x77c0ce84b481cb))) (q (q (w 0x2e9406b8151015a 0x224c2ce80e5018a 0x74091889507aa 0xd444c80c1001e) (w 0x353a014c02900de 0xd635f8ff113a6 0x1be144800901b2 0x3fc46a48b251a9d)) (q (w 0x2e2056c0910a2a 0x2b412786950daa 0xe4014800f00de 0x14c2037c24f050a) (w 0x39a45828731024e 0xb3403185c50b9a 0x6242d640b98062 0xef42d888aa81cb)))))) (q (q (q (q (q (w 0x17fc03e82bf0df2 0xdc087856508be 0xd201bc5ff0aca 0xa4072800f0512) (w 0x38bc37d40359a92 0x1fc2e484431a9e 0xa2401a80d9015e 0xd66a88029001e)) (q (w 0xdc01a80ad1aa1 0xa4037801b0172 0x279c4334035801e 0x12041f5892d037e) (w 0x15445a586b51256 0x251c1448bb10886 0x268c3868a490e12 0x15ca01bc96f0e1e))) (q (q (w 0x34e447288eb1252 0xdc037c00f10b6 0x25bc38586870042 0x1f600780390012) (w 0x3fc45d88f871f85 0x1f4010806f1ab2 0x25bc385870f1346 0x3c01480090072)) (q (w 0x2422037c035137e 0x1f4c03ecf93026e 0x143430e803710c6 0x3d44844037801e) (w 0x39401b85510fa6 0x6c72180210a1a 0xa401a89bf00de 0x99a01ac01d001e)))) (q (q (q (w 0x175c116893b0ca2 0x182c09185db1cea 0x251c52486d50c52 0x1c243868149022e) (w 0x2ecc1448b9711f2 0x137c01c80790d8a 0x74010802900e2 0x18a01bc00f006a)) (q (w 0x50a031c6410166 0x354435f8ff10512 0xdc00d806300df 0xd400e80210052) (w 0x15c3f54037801e 0x5ec0c2867d206a 0x240318ff1027e 0xde01a8029006e))) (q (q (w 0x353a02bc2851a9d 0xd401b805700c6 0x8ac75f85d6806f 0x176c01d8405024a) (w 0x274219822d0b36 0x2047db8d4d178e 0xa240ef8d9b088e 0xb0404c403b801e)) (q (w 0xec13283e5045a 0x1c2451089470512 0x25bc38686c31492 0x1dc0a08b63001e) (w 0x3a3201dc00f0072 0x1c04d857f0cfa 0x3cec06d80dd00aa 0x1afc6ac89d304ca))))) (q (q (q (q (w 0x1c244a389210076 0xf5401c828912de 0x7430e86c5001e 0x26fc01a802900e2) (w 0xf2003c03706b6 0x2f408986f30d7a 0x130418882e50162 0x1b2c30e80950eea)) (q (w 0xee007896f0e16 0x111c04080c90869 0x41543f881110912 0xec6cd8133099e) (w 0x1b2c4748ad90b46 0x7840f28a21126a 0xb040f18f1314be 0x274c384870b0376))) (q (q (w 0x1f4144896f1e6e 0x1a1c007861d01c2 0x25bc49186248077 0x1f5c3e987d10b3a) (w 0xee007806f0076 0x52c51f8775029d 0x178c02f824b0116 0x7a01ec5f9001e)) (q (w 0x9f41439035033a 0x38400786bf13a6 0xec2fc803d1fe2 0xa41ea80070036) (w 0x1e01b89bf006a 0x3843f883d1004d 0x1f4200fc09f02f6 0x2fc260801f07e6)))) (q (q (q (w 0x2140908775000a 0x3c04f81770052 0x23742ce8046800b 0x4fc6a88d590cfa) (w 0x147f8801f813e 0x425a002c9bf006a 0xa409f867d020a 0x1401e8ff1006a)) (q (w 0xd4003800907aa 0x10e40264005806e 0x394455f84c11c76 0x1ef4015800f0b3a) (w 0x74431400790ce 0x140108861000e 0xd40148037137e 0x251c116893a800b))) (q (q (w 0x77c0f887090156 0xe406380d712de 0x3c081872d01fa 0x8407980c10246) (w 0x3142e680e6800f 0x140148031000e 0x4040758fde800f 0x1c0bb812f0122)) (q (w 0x160148005003a 0x9f41458cd32069 0x25a40418052800f 0xc8c003860b04d2) (w 0x1140dd831f0656 0x1c04524830b0612 0x2d343a387410d72 0x20412840078886))))))) (q (q (q (q (q (q (w 0x3e3483c882e8053 0x40340ad8c13175a 0x129401490350336 0x14546a4800701b2) (w 0xe46ac8ff10d7e 0x464036800f050a 0x1400e80310042 0x352407080068063)) (q (w 0x3fc435f85150066 0xc409d801b1ab2 0x464036800f003a 0x282003c021000a) (w 0x72c1ec81590c5a 0x194c1e480a70132 0x17a42e386470fde 0x4c434d89d116c6))) (q (q (w 0x16c36280010d3a 0x13544a54031800a 0x14546a4859d065a 0xc46ac8fbd1fe2) (w 0x1408c801d0066 0x1a201ac0070042 0x3fc428a8d490522 0x4ec00d8d591f7a)) (q (w 0x1b40078021006a 0x1e00380050232 0x1446ac82a10065 0x744f9813b0036) (w 0x840cf806d001e 0x10e40954035800a 0x1ec054859d206a 0x1afc36280331f7a)))) (q (q (q (w 0x3c018801d1ab2 0x14010819f00da 0xf1c26785fc8067 0x3fc435f8fbd01c2) (w 0xcc09d801b1ab2 0x1b40078021006a 0x1e0038033800a 0x15a01acc130ec5)) (q (w 0xc46a7403780da 0x140368007006e 0xc409d8d4e8063 0x1e002806d000e) (w 0xc67c68cc10069 0x740188b0b07f9 0x27c0048177001e 0x1403680070232))) (q (q (w 0xcb400f40358042 0x4ec0158ff11f7a 0x1403680070012 0xcc00e80350042) (w 0x1403680070056 0x28fa003c023000b 0x17e42f1805f027a 0xf540028415001e)) (q (w 0x22542ce84b4803f 0x1427980068047 0x6600c80048067 0xd600281a50091) (w 0x33c03380750ebd 0x1cc003402f805e 0x1e32080050032 0x3fc19489c92059))))) (q (q (q (q (w 0x2d401680870082 0x3c401c816307c6 0x3e40678195001e 0x110c7174019800a) (w 0x2dc3a480c300fe 0x33c0ca800f00ea 0xde00d800501f2 0x23c04481c512d5)) (q (w 0x1d401b881a8077 0x38c144803b006f 0x55407c8019005e 0x140078195019e) (w 0xf600380198042 0x224c44c81e50045 0x10242f3402390a2 0x2d2c10a82e900a6))) (q (q (w 0x25bc02580fb04ce 0x1ae45108a490726 0x1cf43a0856b0e22 0x2af427d8c750e8e) (w 0x46a020c0230572 0xa2022c9ef1252 0x1fdc46e87b10a1e 0x81c00b40299e26)) (q (w 0x197c4a3832912de 0x21842878280802f 0x251c07d80170fbe 0xe402280290cbe) (w 0xae455e80050216 0x11600780210046 0x33342ce801710c1 0xa4264804118ea)))) (q (q (q (w 0xff401182b9157a 0x3c00380450036 0x48200bc021007a 0x159a014c005031a) (w 0xae4022801b002e 0x84007803d157a 0xba003c029000e 0x422200bc0050072)) (q (w 0x139c48689ed17e2 0x33c0ca80f10216 0x47a014c00501f2 0x33c014803b00ea) (w 0x57a014c00501f2 0x84014800f014a 0x40ac18f8994805f 0x315c3a3859b0e22))) (q (q (w 0x14085800f0a8e 0x1408585151a92 0x840038029157a 0x38ba017c02f001e) (w 0x19f46a788d7199a 0x2af4017801b009e 0x1c01482b9001e 0x159c00d402f8042)) (q (w 0x2af415c802f0072 0xbe00780210052 0x19f44fc8ccd00b1 0x6c02783fd0ace) (w 0x8400382b9008a 0x3c0178019157a 0x140678036800f 0x5c071828901be)))))) (q (q (q (q (q (w 0x24010800f019e 0x1400381770176 0x38bc048812c8033 0x9455e83c10572) (w 0x5dc04f802b0032 0x74010800f000e 0x1afc4e38a88800f 0x6681a82871f7a)) (q (w 0x1054007808d0045 0x8e00380050066 0x1602012c0650009 0x16744b783d11246) (w 0x1eb43bb8d9b0f56 0xa6c484402f8f62 0x3b401d40379206 0x6640698dab016e))) (q (q (w 0x1b8435d4039800a 0x274203803f122a 0x111c2d182490866 0x78c0f08f65178e) (w 0x3ec134826714ae 0x251c5108a490d86 0xdc54487090e1a 0xde0028109001e)) (q (w 0x218c433811510c1 0x1a1c55e802f006e 0x8c019800f082a 0xe403f801b0042) (w 0x1c0028199004a 0x12cc6648dac804b 0x8401280d5003e 0x1c00280330332)))) (q (q (q (w 0x38c0169064803f 0x32a012c19901a6 0x35410484b309d6 0x159c03f8642805b) (w 0x1b1455e801b0072 0x94014831f0872 0x7463387890146 0x84002819909e6)) (q (w 0xa60078007003e 0x2a4c09186891375 0xfbc19483650582 0x356435f8fbd0b3a) (w 0x33c00b82891a9e 0x7c01080d3001e 0xbe0028007004a 0x9401780191a9d))) (q (q (w 0x84014800f000a 0x6600e8007003e 0x322a00fc3d5000d 0x1eaa014c00f0262) (w 0xbe3d68d9b1d26 0x5fc3f9829b0fe1 0x1fc6d54037813e 0x1ae4013826901b2)) (q (w 0x1eac01783d10eb2 0x2af401b87ad1b36 0xca40028415013e 0xac007801f0046) (w 0x1c0198035017e 0x1c0cc802d0032 0x2c1c07b401f800a 0x1406980cf0076))))) (q (q (q (q (w 0x19f403540238012 0x3b4014402780ba 0x2401c8027028e 0x7c0118005004a) (w 0x351a012c0070032 0x6400f8023004e 0x1c01280050e4e 0x874079800a800f)) (q (w 0x69c04780930686 0x3bc097831912a2 0x1e00280070182 0x141cd89c30199) (w 0x140cb86c5000e 0x76a005c0070276 0x356435f8fbd0b3a 0x66003806d001e))) (q (q (w 0x40d435f82511aa1 0x1c03685151a92 0x5200fc00f0016 0xf8c0948061095a) (w 0x1406781970176 0xc40034023800e 0x10c2ce8750804b 0x846a48d591f7a)) (q (w 0x8c00d80251a9e 0x140cb806d002e 0x4640058515001e 0x93c00f4017800e) (w 0x4640028e0100fe 0x7a011c017000e 0x8c010804f0ede 0x1c08c800b002e)))) (q (q (q (w 0x1d400a4017801e 0x1b406780250076 0x1400381970176 0x12b400340098012) (w 0x20400c4015800a 0x3e00790351aa2 0x2415c8021002a 0x740058017013e)) (q (w 0x330464a81528013 0x42404a8145197a 0x1c0048a310362 0x111c007400b800a) (w 0x1b400d8e5f07aa 0x19409d8d51206a 0x1400481b10016 0x4409a400b800e))) (q (q (w 0x1b9c49285f9078a 0xf5472f800b023a 0x140048a310362 0x1e1d88005800e) (w 0x12004c00d0009 0x4ec443400b875e 0x22e42ce82bd0006 0x112c0f286390582)) (q (w 0x21542ed814d0c6e 0x19f40688013117a 0x228c01088af0ebe 0x4c40058007000a) (w 0x2404b80090002 0x740988001000a 0x0 0x0)))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h39 h55 h59 h61 h79 h94 h95 h109 h117 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576210 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3984,(R u1 Z14 1),(R u1 Z14 1)⟩,Z965,(R u98 Z1840 98),(R u127 (R u117 Z2847 117) 127)⟩,⟨⟨(R u39 Z310 39),Z4063,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1186,(R u34 Z2128 34),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨(R u79 Z556 79),Z4155,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1341,(R u61 Z2284 61),Z3579⟩,⟨Z792,Z1512,(R (R Z2619 u55 55) u59 59),Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4009,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1007 82),(R u98 Z1942 98),(R u61 Z2919 61)⟩,⟨⟨Z383,(R Z4083 u109 109),Z383,Z383⟩,Z1216,(R (R Z2191 u47 47) u59 59),(R u127 Z3260 127)⟩,⟨Z612,Z1395,Z2367,Z3670⟩,⟨Z814,Z1659,Z2655,Z3905⟩⟩,⟨⟨⟨Z172,Z4026,Z172,Z172⟩,(R u117 Z1065 117),(R u39 Z2017 39),Z2992⟩,⟨⟨(R u65 Z447 65),Z4115,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,Z2223,Z3378⟩,⟨Z694,Z1427,Z2453,Z3761⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1737 98),Z2697,Z3925⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4044,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1129,(R Z2060 u103 103),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z522,Z4133,Z522,Z522⟩,(R u18 Z1290 18),Z2256,Z3517⟩,⟨(R u79 Z759 79),Z1446,Z2488,Z3813⟩,⟨Z922,(R Z1794 u103 103),(R Z2778 u53 53),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3988,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u39 Z1867 39),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u79 Z331 79),Z4068,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1191,(R u34 Z2137 34),(R u61 Z3182 61)⟩,⟨⟨Z565,Z4163,Z565,Z565⟩,(R (R Z1366 u31 31) u59 59),Z2330,Z3614⟩,⟨Z796,Z1516,Z2630,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4013,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1012 82),(R u98 Z1949 98),Z2946⟩,⟨⟨Z402,Z4087,Z402,Z402⟩,Z1223,Z2197,Z3321⟩,⟨Z616,Z1401,Z2371,Z3686⟩,⟨Z818,(R u34 (R u1 Z1669 1) 34),Z2678,Z3911⟩⟩,⟨⟨⟨Z185,Z4031,Z185,Z185⟩,(R u18 Z1083 18),Z2025,Z2998⟩,⟨⟨Z460,Z4120,Z460,Z460⟩,Z1265,Z2229,Z3432⟩,⟨Z704,Z1432,(R (R Z2460 u47 47) u64 64),Z3765⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R Z1745 u66 66) 98),(R u117 Z2732 117),(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4049,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1154 u31 31) u55 55),Z2076,Z3111⟩,⟨⟨Z541,Z4138,Z541,Z541⟩,(R u18 Z1299 18),Z2261,Z3536⟩,⟨(R u79 Z768 79),(R u61 Z1467 61),(R u34 (R u18 Z2551 18) 34),Z3826⟩,⟨Z941,(R u34 Z1812 34),(R u117 Z2787 117),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3995,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z981 18),Z1905,Z2898⟩,⟨⟨(R u79 Z343 79),Z4072,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1200,(R u98 Z2152 98),(R u61 Z3187 61)⟩,⟨⟨Z588,Z4167,Z588,Z588⟩,Z1375,Z2336,Z3619⟩,⟨(R u79 Z806 79),(R (R Z1629 u31 31) u64 64),(R Z2642 u123 123),Z3896⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4017,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1051,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z414 1),Z4095,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1227,Z2207,Z3328⟩,⟨(R u79 Z646 79),Z1411,(R Z2377 u109 109),Z3719⟩,⟨Z822,(R u98 (R u65 Z1695 65) 98),Z2682,Z3916⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4035,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1095 18),Z2052,Z3010⟩,⟨⟨Z497,(R Z4124 u109 109),Z497,Z497⟩,Z1273,Z2235,Z3488⟩,⟨Z719,Z1438,Z2472,Z3784⟩,⟨(R u82 Z906 82),(R u39 Z1763 39),(R (R u117 Z2747 117) u125 125),Z3934⟩⟩,⟨⟨⟨Z262,Z4054,Z262,Z262⟩,Z1165,Z2094,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u79 Z545 79),Z4145,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u18 Z1308 18),Z2267,Z3543⟩,⟨(R (R u79 Z774 79) u95 95),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3831⟩,⟨Z951,(R u98 Z1826 98),Z2794,Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3999,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z997 82),(R u98 Z1932 98),(R Z2910 u128 128)⟩,⟨⟨Z362,Z4077,Z362,Z362⟩,Z1212,(R u98 Z2160 98),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z597,(R (R Z1390 u95 95) u123 123),Z2342,Z3639⟩,⟨(R u79 Z810 79),(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2646 u123 123),Z3901⟩⟩,⟨⟨⟨Z139,Z4021,Z139,Z139⟩,(R u117 Z1058 117),Z2011,Z2965⟩,⟨⟨(R u65 Z437 65),Z4100,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1231,(R Z2219 u123 123),Z3339⟩,⟨(R u79 Z656 79),Z1423,(R u127 Z2414 127),Z3733⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1731 98),Z2692,Z3921⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4040 u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1114 82),Z2056,Z3017⟩,⟨⟨Z512,(R Z4129 u109 109),Z512,Z512⟩,Z1282,Z2252,Z3495⟩,⟨(R u79 Z751 79),Z1442,(R Z2484 u128 128),Z3792⟩,⟨(R u82 Z912 82),Z1781,(R (R u117 Z2752 117) u125 125),Z3939⟩⟩,⟨⟨⟨Z293,Z4058,Z293,Z293⟩,(R Z1180 u95 95),(R Z2115 u109 109),(R Z3123 u128 128)⟩,⟨⟨(R u79 Z550 79),Z4150,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u82 Z1328 82),Z2271,Z3572⟩,⟨Z788,Z1501,Z2594,Z3849⟩,⟨Z961,(R u98 Z1836 98),(R u127 (R u117 Z2834 117) 127),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3985,(R u1 Z16 1),(R u1 Z16 1)⟩,Z966,(R u98 Z1841 98),(R u127 Z2850 127)⟩,⟨⟨(R u39 Z316 39),Z4064,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1187,(R u34 Z2131 34),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u79 Z557 79),Z4156,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1349,(R u61 Z2293 61),Z3582⟩,⟨Z793,Z1513,(R (R Z2620 u55 55) u59 59),Z3862⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4010,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1008 82),(R u98 Z1943 98),(R u61 Z2929 61)⟩,⟨⟨Z395,(R Z4084 u109 109),Z395,Z395⟩,Z1217,(R (R Z2193 u47 47) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z613,Z1397,Z2368,Z3680⟩,⟨Z815,(R u34 (R u1 Z1663 1) 34),Z2664,Z3907⟩⟩,⟨⟨⟨Z175,Z4027,Z175,Z175⟩,(R u117 Z1069 117),(R u39 Z2019 39),Z2994⟩,⟨⟨(R u65 Z449 65),Z4116,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1247,Z2224,Z3395⟩,⟨Z695,Z1428,(R (R Z2456 u47 47) u64 64),Z3762⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1739 98),Z2699,Z3926⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4046,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1135,Z2064,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z528,Z4134,Z528,Z528⟩,(R u18 Z1293 18),Z2257,Z3519⟩,⟨(R u79 Z761 79),Z1447,(R Z2513 u53 53),Z3816⟩,⟨Z934,(R Z1795 u103 103),(R u117 Z2781 117),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3989,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z972 18),(R Z1877 u53 53),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z332,(R Z4069 u109 109),Z332,Z332⟩,Z1192,(R u98 Z2145 98),(R u61 Z3183 61)⟩,⟨⟨Z572,Z4164,Z572,Z572⟩,(R (R Z1367 u31 31) u59 59),Z2331,Z3616⟩,⟨Z797,Z1525,Z2632,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4014,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1021,(R u98 Z1950 98),Z2947⟩,⟨⟨Z403,Z4090,Z403,Z403⟩,Z1224,Z2198,Z3324⟩,⟨Z617,Z1402,Z2374,Z3688⟩,⟨Z819,(R u98 (R u65 Z1689 65) 98),Z2679,Z3912⟩⟩,⟨⟨⟨Z186,Z4032,Z186,Z186⟩,(R u18 Z1089 18),Z2029,Z3001⟩,⟨⟨Z471,Z4121,Z471,Z471⟩,Z1267,Z2230,Z3434⟩,⟨Z706,Z1433,(R Z2461 u64 64),Z3769⟩,⟨(R u82 Z901 82),Z1746,(R u117 Z2733 117),Z3931⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4050,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1155 u31 31) u55 55),Z2077,Z3112⟩,⟨⟨Z542,Z4139,Z542,Z542⟩,(R u18 Z1303 18),Z2262,Z3539⟩,⟨(R (R u79 Z771 79) u95 95),Z1490,(R u34 (R u18 Z2557 18) 34),Z3828⟩,⟨Z948,(R u34 Z1813 34),(R u117 Z2788 117),(R Z3951 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3996,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z984 18),(R u34 Z1911 34),(R Z2906 u128 128)⟩,⟨⟨(R Z349 u103 103),Z4073,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1202,(R u98 Z2154 98),Z3195⟩,⟨Z590,Z1381,Z2338,Z3620⟩,⟨(R u79 Z807 79),(R (R Z1630 u31 31) u64 64),Z2643,Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4096,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1228,Z2211,Z3333⟩,⟨(R u79 Z647 79),Z1413,(R Z2378 u109 109),Z3721⟩,⟨Z823,(R u34 Z1723 34),Z2683,Z3917⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4036,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1103 82),Z2053,Z3013⟩,⟨⟨Z501,(R Z4125 u109 109),Z501,Z501⟩,Z1274,Z2240,Z3489⟩,⟨(R Z720 u94 94),Z1439,Z2474,Z3787⟩,⟨(R u82 Z907 82),(R u39 Z1764 39),(R (R u117 Z2748 117) u125 125),Z3936⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4055 u109 109),(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1176 u95 95),Z2100,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z546,Z4146,Z546,Z546⟩,(R u82 Z1316 82),Z2268,Z3559⟩,⟨(R (R u79 Z775 79) u95 95),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3832⟩,⟨Z952,(R u98 Z1827 98),Z2795,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4000,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z998 82),(R u98 Z1936 98),(R Z2911 u128 128)⟩,⟨⟨Z377,Z4078,Z377,Z377⟩,Z1213,(R u98 Z2161 98),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z598,(R (R Z1392 u95 95) u123 123),Z2343,Z3641⟩,⟨(R u79 Z811 79),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2647,Z3902⟩⟩,⟨⟨⟨Z141,Z4023,Z141,Z141⟩,(R u117 Z1059 117),(R u39 Z2013 39),Z2977⟩,⟨⟨(R u65 Z440 65),Z4101,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1232,(R Z2220 u123 123),Z3352⟩,⟨(R u79 Z658 79),Z1424,(R u127 (R u79 Z2418 79) 127),Z3756⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1732 98),Z2693,Z3922⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4041,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1115 82),Z2057,Z3071⟩,⟨⟨Z515,(R Z4130 u109 109),Z515,Z515⟩,Z1285,Z2253,Z3496⟩,⟨(R u79 Z752 79),Z1443,(R Z2485 u128 128),Z3799⟩,⟨(R u82 Z914 82),Z1782,Z2753,Z3942⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4059,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1181 u95 95),Z2117,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u79 Z551 79),Z4151,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u82 Z1329 82),Z2273,Z3575⟩,⟨Z789,Z1502,Z2604,Z3854⟩,⟨Z962,(R u98 Z1837 98),(R u127 Z2837 127),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3986,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z967,Z1852,Z2859⟩,⟨⟨(R u39 Z319 39),Z4065,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1189,(R u34 Z2134 34),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z558,Z4157,Z558,Z558⟩,(R (R Z1363 u31 31) u59 59),(R Z2298 u47 47),Z3602⟩,⟨Z794,Z1514,Z2621,Z3863⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4011,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1009 82),(R u98 Z1944 98),(R u61 Z2930 61)⟩,⟨⟨Z400,Z4085,Z400,Z400⟩,Z1218,(R (R Z2195 u47 47) u59 59),Z3317⟩,⟨Z614,Z1399,Z2369,Z3683⟩,⟨Z816,(R u34 (R u1 Z1666 1) 34),Z2665,(R Z3908 u109 109)⟩⟩,⟨⟨⟨Z176,Z4028,Z176,Z176⟩,Z1070,(R u39 Z2020 39),Z2995⟩,⟨⟨(R u65 Z450 65),Z4117,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1260,Z2226,Z3397⟩,⟨Z701,Z1429,(R (R Z2458 u47 47) u64 64),Z3763⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1740 98),(R u117 Z2727 117),Z3927⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4047,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1151 u31 31) u55 55),Z2065,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z532,Z4135,Z532,Z532⟩,(R u18 Z1296 18),Z2258,Z3521⟩,⟨(R u79 Z763 79),(R u61 Z1456 61),(R u117 Z2525 117),Z3817⟩,⟨Z935,Z1799,(R u117 Z2782 117),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3991,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z973 18),(R u117 Z1888 117),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u79 Z334 79),Z4070,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1197,(R u98 Z2148 98),(R u61 Z3184 61)⟩,⟨⟨Z574,Z4165,Z574,Z574⟩,Z1369,Z2332,Z3617⟩,⟨(R u79 Z804 79),Z1606,Z2633,Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4015,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,(R u39 Z1965 39),Z2948⟩,⟨⟨Z404,Z4091,Z404,Z404⟩,Z1225,Z2200,Z3325⟩,⟨Z618,Z1404,Z2375,Z3706⟩,⟨Z820,(R u98 (R u65 Z1692 65) 98),Z2680,Z3914⟩⟩,⟨⟨⟨Z187,Z4033,Z187,Z187⟩,(R u18 Z1093 18),Z2031,Z3003⟩,⟨⟨Z486,Z4122,Z486,Z486⟩,Z1268,Z2231,Z3439⟩,⟨Z715,Z1436,Z2462,Z3773⟩,⟨(R u82 Z902 82),(R u39 Z1751 39),(R u117 Z2739 117),Z3932⟩⟩,⟨⟨⟨Z249,Z4051,Z249,Z249⟩,Z1156,Z2089,Z3113⟩,⟨⟨(R u79 Z543 79),Z4140,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u18 Z1305 18),Z2265,Z3540⟩,⟨(R u79 Z772 79),(R (R Z1494 u94 94) u95 95),(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨Z949,(R u34 Z1814 34),(R u117 Z2789 117),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3997 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z985 18),(R u34 Z1922 34),(R Z2907 u128 128)⟩,⟨⟨Z353,Z4075,Z353,Z353⟩,Z1210,(R u98 Z2157 98),Z3220⟩,⟨Z594,(R Z1388 u95 95),Z2339,Z3632⟩,⟨(R u79 Z808 79),(R (R Z1631 u31 31) u64 64),(R Z2644 u123 123),Z3899⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4019,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u117 Z1053 117),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4098,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1229,(R Z2217 u123 123),Z3335⟩,⟨Z650,Z1418,(R Z2379 u109 109),Z3722⟩,⟨Z829,(R u34 (R Z1729 u2 2) 34),Z2690,Z3918⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4037,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1108 82),Z2054,Z3015⟩,⟨⟨(R Z509 u66 66),(R Z4126 u109 109),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1277,Z2242,Z3491⟩,⟨(R Z721 u94 94),Z1440,Z2476,Z3789⟩,⟨(R u82 Z909 82),Z1770,(R (R u117 Z2750 117) u125 125),Z3937⟩⟩,⟨⟨⟨Z275,Z4056,Z275,Z275⟩,(R Z1177 u95 95),Z2106,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z547,Z4147,Z547,Z547⟩,(R u82 Z1322 82),Z2269,Z3560⟩,⟨(R (R u79 Z776 79) u95 95),(R (R Z1498 u94 94) u125 125),(R u98 (R u82 Z2586 82) 98),Z3842⟩,⟨Z953,(R u98 Z1828 98),Z2799,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4005,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z999 82),(R u98 Z1937 98),Z2912⟩,⟨⟨Z378,Z4081,Z378,Z378⟩,Z1214,(R u98 Z2163 98),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z601,(R (R Z1393 u95 95) u123 123),Z2344,Z3644⟩,⟨(R u79 Z812 79),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2652,Z3903⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4024 u109 109),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1063,(R u39 Z2014 39),Z2978⟩,⟨⟨(R u65 Z443 65),Z4102,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1233,(R Z2221 u123 123),Z3355⟩,⟨(R Z669 u109 109),Z1425,(R u127 (R u79 Z2427 79) 127),Z3758⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),Z2694,Z3923⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4042,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1121 82),(R Z2058 u103 103),Z3086⟩,⟨⟨Z520,(R Z4131 u109 109),Z520,Z520⟩,Z1286,Z2254,Z3498⟩,⟨(R u79 Z754 79),Z1444,(R Z2486 u128 128),Z3810⟩,⟨(R u82 (R Z916 u66 66) 82),Z1792,Z2767,Z3943⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4061,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1182,(R u34 Z2122 34),(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z554,Z4152,Z554,Z554⟩,(R u82 Z1334 82),Z2275,Z3577⟩,⟨Z790,Z1503,(R (R Z2615 u55 55) u59 59),Z3858⟩,⟨Z963,(R u98 Z1838 98),(R u127 Z2841 127),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3987,(R u65 Z24 65),(R u65 Z24 65)⟩,Z969,(R u39 Z1854 39),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u79 Z328 79),Z4066,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1190,(R u34 Z2135 34),Z3177⟩,⟨⟨Z562,Z4162,Z562,Z562⟩,(R (R Z1364 u31 31) u59 59),Z2329,Z3613⟩,⟨Z795,Z1515,Z2627,Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4012,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1011 82),(R u98 Z1948 98),(R u61 Z2931 61)⟩,⟨⟨Z401,Z4086,Z401,Z401⟩,Z1222,(R (R Z2196 u47 47) u59 59),Z3318⟩,⟨Z615,Z1400,Z2370,Z3684⟩,⟨Z817,(R u34 (R u1 Z1668 1) 34),Z2673,Z3909⟩⟩,⟨⟨⟨Z184,Z4030,Z184,Z184⟩,(R u18 Z1081 18),(R u39 Z2021 39),Z2997⟩,⟨⟨(R u65 Z452 65),Z4118,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1262,Z2228,Z3399⟩,⟨Z702,Z1430,(R (R Z2459 u47 47) u64 64),Z3764⟩,⟨(R u18 Z896 18),(R u98 Z1742 98),(R u117 Z2730 117),Z3929⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4048,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1153 u31 31) u55 55),Z2068,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u79 Z539 79),Z4137,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u18 Z1297 18),Z2259,Z3525⟩,⟨(R u79 Z765 79),(R u61 Z1465 61),Z2538,Z3823⟩,⟨Z938,(R u34 Z1803 34),(R u117 Z2783 117),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3992,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),(R (R Z1900 u103 103) u109 109),Z2897⟩,⟨⟨(R u79 Z340 79),Z4071,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1199,(R u98 Z2151 98),(R u61 Z3185 61)⟩,⟨⟨Z585,Z4166,Z585,Z585⟩,Z1370,Z2333,Z3618⟩,⟨(R u79 Z805 79),(R (R Z1628 u31 31) u64 64),(R Z2641 u123 123),Z3895⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4016,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1048 u53 53),(R u39 Z1971 39),Z2958⟩,⟨⟨Z405,Z4092,Z405,Z405⟩,Z1226,Z2203,Z3327⟩,⟨(R u79 Z645 79),Z1406,(R Z2376 u109 109),Z3716⟩,⟨Z821,(R u98 (R u65 Z1694 65) 98),Z2681,Z3915⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4034,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1094 18),Z2051,Z3004⟩,⟨⟨Z491,Z4123,Z491,Z491⟩,Z1271,Z2233,Z3458⟩,⟨(R Z718 u94 94),Z1437,Z2465,Z3774⟩,⟨(R u82 Z903 82),(R u39 Z1752 39),(R u117 Z2745 117),Z3933⟩⟩,⟨⟨⟨Z261,Z4052,Z261,Z261⟩,Z1162,Z2093,Z3117⟩,⟨⟨(R u79 Z544 79),Z4142,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u18 Z1306 18),Z2266,Z3542⟩,⟨(R (R u79 Z773 79) u95 95),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨Z950,(R u34 Z1815 34),Z2793,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3998 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z986 18),(R u34 Z1924 34),(R Z2909 u128 128)⟩,⟨⟨Z361,Z4076,Z361,Z361⟩,Z1211,(R u98 Z2158 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z595,(R (R Z1389 u95 95) u123 123),Z2341,Z3635⟩,⟨(R u79 Z809 79),Z1649,(R Z2645 u123 123),Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1230,Z2218,Z3337⟩,⟨Z652,Z1421,(R Z2380 u109 109),Z3724⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1730 98),Z2691,Z3920⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4039,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),Z2055,Z3016⟩,⟨⟨(R Z510 u66 66),(R Z4127 u109 109),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1280,Z2250,Z3493⟩,⟨(R Z723 u94 94),Z1441,(R Z2482 u128 128),Z3791⟩,⟨(R u82 Z910 82),Z1780,(R (R u117 Z2751 117) u125 125),Z3938⟩⟩,⟨⟨⟨Z287,Z4057,Z287,Z287⟩,(R Z1179 u95 95),(R Z2112 u109 109),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z548,Z4148,Z548,Z548⟩,(R u82 Z1323 82),Z2270,Z3561⟩,⟨Z777,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3848⟩,⟨Z960,(R u98 Z1829 98),Z2805,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4006,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1000 82),(R u98 Z1938 98),(R u61 Z2917 61)⟩,⟨⟨Z382,Z4082,Z382,Z382⟩,Z1215,Z2170,(R (R Z3229 u94 94) u128 128)⟩,⟨Z607,Z1394,Z2345,Z3665⟩,⟨(R u79 Z813 79),(R (R Z1657 u95 95) u128 128),Z2653,Z3904⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4025,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u117 Z1064 117),(R u39 Z2016 39),Z2990⟩,⟨⟨(R u65 Z446 65),(R Z4114 u109 109),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1234,(R Z2222 u123 123),Z3359⟩,⟨Z671,Z1426,Z2435,Z3760⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),Z2696,Z3924⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4043,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1126 u94 94),(R Z2059 u103 103),Z3091⟩,⟨⟨Z521,(R Z4132 u109 109),Z521,Z521⟩,Z1288,Z2255,Z3506⟩,⟨(R u79 Z757 79),Z1445,(R Z2487 u128 128),Z3811⟩,⟨Z917,(R Z1793 u103 103),Z2768,Z3944⟩⟩,⟨⟨⟨Z300,Z4062,Z300,Z300⟩,Z1184,(R u34 Z2125 34),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u79 Z555 79),Z4154,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1337 u94 94),(R u61 Z2282 61),Z3578⟩,⟨Z791,Z1504,(R (R Z2616 u55 55) u59 59),Z3860⟩,⟨Z964,(R u98 Z1839 98),(R u127 (R u117 Z2843 117) 127),Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
