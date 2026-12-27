import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2571060 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 101717107859607) (lf 3359055) (lf 17314234374)) (node (lf 117659959279767) (lf 14027399367) (lf 133051108442136) (lf 117659959279767)) (node (lf 2214846481) (lf 118761685926038) (lf 2214846481) (lf 2214846481)) (node (lf 12684992683) (lf 130307900334251) (lf 12684992683) (lf 12684992683))) (node (node (lf 1400987) (lf 101717107875993) (lf 3490145) (lf 1400987)) (node (lf 7969822190145161560200) (lf 128657491853515) (lf 100067235512366) (lf 7969822190145161560200)) (node (lf 12081004712) (lf 1558295504352788506) (lf 12081004712) (lf 12081004712)) (node (lf 96768768688294) (lf 133605898215603) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 3154370575) (lf 12685107357) (lf 3424633) (lf 3154370575)) (node (lf 14698373275) (lf 1728595) (lf 128657222615126) (lf 14698373275)) (node (lf 3825541159) (lf 121510666272924) (lf 3825541159) (lf 3825541159)) (node (lf 797232803100295312) (lf 3326211) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 99516339658901) (lf 1450145) (lf 102264245534736) (lf 99516339658901)) (node (lf 1302559) (lf 14832804051) (lf 1302559) (lf 1302559)) (node (lf 1342130966965354539) (lf 1612345848116297766) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 12416622771) (lf 3309867) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 92919001391241) (lf 101167352037526) (lf 3342675) (lf 92919001391241)) (node (lf 119307280507029) (lf 14564335817) (lf 117658213859356) (lf 119307280507029)) (node (lf 88521357631641) (lf 5973401685) (lf 88521357631641) (lf 88521357631641)) (node (lf 15906349229) (lf 129758144315562) (lf 15906349229) (lf 15906349229))) (node (node (lf 10537279629) (lf 32439015923739) (lf 3359079) (lf 10537279629)) (node (lf 32437539397651) (lf 14832738507) (lf 117659958689846) (lf 32437539397651)) (node (lf 56628540203047) (lf 120410617757850) (lf 56628540203047) (lf 56628540203047)) (node (lf 96218677297294) (lf 133605831098546) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 95668115996815) (lf 4228341815) (lf 3416479) (lf 95668115996815)) (node (lf 85837127537679366701088780) (lf 120410953392339) (lf 1785946) (lf 85837127537679366701088780)) (node (lf 11342766217) (lf 23623041056) (lf 11342766217) (lf 11342766217)) (node (lf 63225878470707) (lf 3514795) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 1237015) (lf 1745097) (lf 128652524994576) (lf 1237015)) (node (lf 10551816850933027127310) (lf 16443449557) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12550774955) (lf 127558852821190) (lf 12550774955) (lf 12550774955)) (node (lf 12685090997) (lf 3522863) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 109962438312073) (lf 3825655849) (lf 3359067) (lf 109962438312073)) (node (lf 101715094446217) (lf 15638012041) (lf 95668115193886) (lf 101715094446217)) (node (lf 88521223381137) (lf 729113) (lf 88521223381137) (lf 88521223381137)) (node (lf 26941189316623) (lf 15906717868) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 112710479126669) (lf 11584834533905444192282) (lf 3457387) (lf 112710479126669)) (node (lf 102815008792731) (lf 15906611405) (lf 117660227125306) (lf 102815008792731)) (node (lf 127005338443943) (lf 6241869853) (lf 127005338443943) (lf 127005338443943)) (node (lf 3288719377) (lf 16443408564) (lf 3288719377) (lf 3288719377))) (node (node (lf 6493974569610265067656) (lf 4228309023) (lf 3441023) (lf 6493974569610265067656)) (node (lf 121506572181645) (lf 119861130461395) (lf 1917034) (lf 121506572181645)) (node (lf 15637749897) (lf 194621209362531) (lf 15637749897) (lf 15637749897)) (node (lf 133603213615283) (lf 3359007) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 30238650327059) (lf 5839069255) (lf 86871619387416) (lf 30238650327059)) (node (lf 88521357615247) (lf 1761367) (lf 88521357615247) (lf 88521357615247)) (node (lf 15772016811) (lf 1908841) (lf 15772016811) (lf 15772016811)) (node (lf 9002857885867424759956) (lf 3522871) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 1663117) (lf 12416639157) (lf 3318163) (lf 1663117)) (node (lf 6789122479188201341064) (lf 7181393995) (lf 119857371365406) (lf 6789122479188201341064)) (node (lf 160532187676712) (lf 1794139) (lf 160532187676712) (lf 160532187676712)) (node (lf 11142112670088899641358) (lf 1990771) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 2080514063) (lf 102816283967642) (lf 3482023) (lf 2080514063)) (node (lf 120409073885339) (lf 22414966798) (lf 133053390143546) (lf 120409073885339)) (node (lf 126455515512999) (lf 121510733455517) (lf 126455515512999) (lf 126455515512999)) (node (lf 11879702697) (lf 3162371) (lf 11879702697) (lf 11879702697))) (node (node (lf 1812127763) (lf 1548449) (lf 83572547584016) (lf 1812127763)) (node (lf 8117414157133615939732) (lf 6241820755) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 58827831877675) (lf 16242229475) (lf 58827831877675) (lf 58827831877675)) (node (lf 133053390684339) (lf 3195173) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 118208171548823) (lf 6912794631) (lf 117657945423896) (lf 118208171548823)) (node (lf 87421510402190) (lf 119311441748119) (lf 87421510402190) (lf 87421510402190)) (node (lf 4094009387) (lf 1925227) (lf 4094009387) (lf 4094009387)) (node (lf 11437260579666835947542) (lf 3350935) (lf 11437260579666835947542) (lf 11437260579666835947542))))) (node (node (node (node (lf 1543626759) (lf 100617327796375) (lf 3457359) (lf 1543626759)) (node (lf 1253401) (lf 14564270279) (lf 1245208) (lf 1253401)) (node (lf 2214830105) (lf 118761685827734) (lf 2214830105) (lf 2214830105)) (node (lf 15906218155) (lf 129207851638955) (lf 15906218155) (lf 15906218155))) (node (node (lf 1663131) (lf 12416622745) (lf 3514795) (lf 1663131)) (node (lf 1269787) (lf 6241755211) (lf 102266258800686) (lf 1269787)) (node (lf 1368103) (lf 120960977617098) (lf 1368103) (lf 1368103)) (node (lf 792729753094504590) (lf 134156727894226) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 10671497359) (lf 12685058205) (lf 3449251) (lf 10671497359)) (node (lf 981886983952629915) (lf 63228026216531) (lf 133055269191766) (lf 981886983952629915)) (node (lf 3825606697) (lf 23623073880) (lf 3825606697) (lf 3825606697)) (node (lf 1466419) (lf 3350935) (lf 1466419) (lf 1466419))) (node (node (lf 117108525703317) (lf 103366442483872) (lf 117657408552976) (lf 117108525703317)) (node (lf 18144022454287) (lf 16443416787) (lf 18144022454287) (lf 18144022454287)) (node (lf 102816082665643) (lf 1612345848116068390) (lf 102816082665643) (lf 102816082665643)) (node (lf 12685058227) (lf 3359023) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 110511187435657) (lf 100617260679318) (lf 3359063) (lf 110511187435657)) (node (lf 101715094462601) (lf 14027399305) (lf 119857237147676) (lf 101715094462601)) (node (lf 10805829789) (lf 729175) (lf 10805829789) (lf 10805829789)) (node (lf 8707709976289488486540) (lf 129207784521898) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 11611119757) (lf 11584834534455804051498) (lf 3424615) (lf 11611119757)) (node (lf 32437673615379) (lf 15906480331) (lf 119858981978166) (lf 32437673615379)) (node (lf 56628540137479) (lf 1810525) (lf 56628540137479) (lf 56628540137479)) (node (lf 1450033) (lf 2007157) (lf 1450033) (lf 1450033))) (node (node (lf 26939175854093) (lf 4228341807) (lf 3359103) (lf 26939175854093)) (node (lf 103914386186389) (lf 133605092925651) (lf 128658296356966) (lf 103914386186389)) (node (lf 15637749927) (lf 1859683) (lf 15637749927) (lf 15637749927)) (node (lf 11289920813158069854226) (lf 3547567) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 30238650343447) (lf 1745101) (lf 133050571571216) (lf 30238650343447)) (node (lf 10551816850933027094542) (lf 14564368533) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 129205167038635) (lf 127558852821158) (lf 129205167038635) (lf 129205167038635)) (node (lf 16443187381) (lf 3211569) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 1171597) (lf 3825639449) (lf 3391835) (lf 1171597)) (node (lf 119307280490633) (lf 8560262142083443769480) (lf 100066161770526) (lf 119307280490633)) (node (lf 10805813401) (lf 119311441764505) (lf 10805813401) (lf 10805813401)) (node (lf 25841409253391) (lf 15906472108) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 1171471) (lf 103366643826858) (lf 3285391) (lf 1171471)) (node (lf 120407194837147) (lf 8707854109071898132620) (lf 119859250413626) (lf 120407194837147)) (node (lf 127005875314855) (lf 6241820701) (lf 127005875314855) (lf 127005875314855)) (node (lf 11215841098488869093392) (lf 206715971502168) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 7674566190327676371080) (lf 4228243487) (lf 3473791) (lf 7674566190327676371080)) (node (lf 121508719730837) (lf 133055269994707) (lf 1982578) (lf 121508719730837)) (node (lf 8560118009301034123400) (lf 194621209395299) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 133603213631667) (lf 3490079) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 30238650327047) (lf 6912811079) (lf 95667712540696) (lf 30238650327047)) (node (lf 87971601793174) (lf 1540279456911474710) (lf 87971601793174) (lf 87971601793174)) (node (lf 15772115115) (lf 860263) (lf 15772115115) (lf 15772115115)) (node (lf 1499191) (lf 3211577) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1269903) (lf 101717107974297) (lf 3375457) (lf 1269903)) (node (lf 7969822190145161576596) (lf 14698520779) (lf 126454441230366) (lf 7969822190145161576596)) (node (lf 1417385) (lf 1558296054712647754) (lf 1417385) (lf 1417385)) (node (lf 11142112669538808283150) (lf 64329148555347) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 3154255887) (lf 1548349) (lf 3506545) (lf 3154255887)) (node (lf 12550660251) (lf 22414934030) (lf 1523770) (lf 12550660251)) (node (lf 126456052383911) (lf 121510733389981) (lf 126456052383911) (lf 126456052383911)) (node (lf 11879702673) (lf 3187075) (lf 11879702673) (lf 11879702673))) (node (node (lf 3422740499) (lf 12416589985) (lf 85771570872336) (lf 3422740499)) (node (lf 8117414157133615939724) (lf 7852433491) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 58827831894059) (lf 16242262243) (lf 58827831894059) (lf 58827831894059)) (node (lf 133053390700723) (lf 3309861) (lf 133053390700723) (lf 133053390700723))) (node (node (lf 118209782161559) (lf 127008023060679) (lf 119856968712216) (lf 118209782161559)) (node (lf 1318945) (lf 119311441649815) (lf 1318945) (lf 1318945)) (node (lf 7315267629) (lf 59930565173323) (lf 7315267629) (lf 7315267629)) (node (lf 11437260579666835849238) (lf 3547567) (lf 11437260579666835849238) (lf 11437260579666835849238))))) (node (node (node (node (lf 2617368583) (lf 101167352135846) (lf 3490127) (lf 2617368583)) (node (lf 84122774184073) (lf 15638012103) (lf 86871887822876) (lf 84122774184073)) (node (lf 2214830097) (lf 118211594469526) (lf 2214830097) (lf 2214830097)) (node (lf 12685025453) (lf 129758144512202) (lf 12685025453) (lf 12685025453))) (node (node (lf 1663147) (lf 12416524441) (lf 3539297) (lf 1663147)) (node (lf 17044376608787) (lf 7315496973) (lf 1425454) (lf 17044376608787)) (node (lf 30239724216359) (lf 120960977617050) (lf 30239724216359) (lf 30239724216359)) (node (lf 96768768688270) (lf 134156727894194) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 11745239183) (lf 12684992669) (lf 3187075) (lf 11745239183)) (node (lf 1286173) (lf 12470404365078758055954) (lf 1753174) (lf 1286173)) (node (lf 11879653543) (lf 193520221224992) (lf 11879653543) (lf 11879653543)) (node (lf 32439284441139) (lf 3449251) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 116560313385109) (lf 178126521466952) (lf 119856431841296) (lf 116560313385109)) (node (lf 17044242358287) (lf 14295916693) (lf 17044242358287) (lf 17044242358287)) (node (lf 11745468587) (lf 1612345298024710182) (lf 11745468587) (lf 11745468587)) (node (lf 12148170901) (lf 3457327) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 110512261243017) (lf 1515577) (lf 3424599) (lf 110512261243017)) (node (lf 119307280507017) (lf 15638143177) (lf 128653330300956) (lf 119307280507017)) (node (lf 10805829785) (lf 729173) (lf 10805829785) (lf 10805829785)) (node (lf 1433647) (lf 1941613) (lf 1433647) (lf 1433647))) (node (node (lf 13758603405) (lf 11584834534455804051482) (lf 3457383) (lf 13758603405)) (node (lf 50031738740763) (lf 14832771277) (lf 128655075131446) (lf 50031738740763)) (node (lf 10847144907794660253702) (lf 6241869909) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 3288719405) (lf 7852679253) (lf 3288719405) (lf 3288719405))) (node (node (lf 97316510998665) (lf 4228341791) (lf 3383707) (lf 97316510998665)) (node (lf 121506572230805) (lf 133605361361107) (lf 133056342933606) (lf 121506572230805)) (node (lf 11879653513) (lf 63229100089443) (lf 11879653513) (lf 11879653513)) (node (lf 102816619602099) (lf 3383707) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 47830836387863) (lf 14228750536) (lf 1179664) (lf 47830836387863)) (node (lf 10551816850382935736334) (lf 16443482325) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12550791339) (lf 127558852591782) (lf 12550791339) (lf 12550791339)) (node (lf 12685058197) (lf 3309875) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 1269901) (lf 3825541145) (lf 3490139) (lf 1269901)) (node (lf 119309428007061) (lf 1663051) (lf 102265185058846) (lf 119309428007061)) (node (lf 10805813393) (lf 119311441666201) (lf 10805813393) (lf 10805813393)) (node (lf 11142112670088899674150) (lf 24696946792) (lf 11142112670088899674150) (lf 11142112670088899674150))) (node (node (lf 1140973575) (lf 103366643826842) (lf 3375473) (lf 1140973575)) (node (lf 12550643867) (lf 5033746447) (lf 126456320278586) (lf 12550643867)) (node (lf 127005875364007) (lf 6241755165) (lf 127005875364007) (lf 127005875364007)) (node (lf 11879702701) (lf 206715166064696) (lf 11879702701) (lf 11879702701))) (node (node (lf 7674638256168252850316) (lf 1548473) (lf 3506559) (lf 7674638256168252850316)) (node (lf 6936696433977169445004) (lf 133055538430163) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1400875) (lf 133606435250403) (lf 1400875) (lf 1400875)) (node (lf 102266796671155) (lf 3522847) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 47832447049751) (lf 6912925767) (lf 100065759117336) (lf 47832447049751)) (node (lf 87971601793166) (lf 1540279456911376406) (lf 87971601793166) (lf 87971601793166)) (node (lf 1053944579064430763) (lf 128108608430249) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 30239992635415) (lf 3391803) (lf 30239992635415) (lf 30239992635415)))) (node (node (node (lf 1400975) (lf 12416639145) (lf 3440993) (lf 1400975)) (node (lf 7969822186296669536392) (lf 15772262603) (lf 128653464518686) (lf 7969822186296669536392)) (node (lf 1482921) (lf 1558296054712647706) (lf 1482921) (lf 1482921)) (node (lf 97318524477583) (lf 1666395641519816754) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 25840603750407) (lf 12685107381) (lf 3424627) (lf 25840603750407)) (node (lf 14698143899) (lf 14027423888) (lf 119861129461846) (lf 14698143899)) (node (lf 126456052433063) (lf 121510666338508) (lf 126456052433063) (lf 126456052433063)) (node (lf 11879686289) (lf 3260675) (lf 11879686289) (lf 11879686289))) (node (node (lf 5570256915) (lf 1515697) (lf 86871082516496) (lf 5570256915)) (node (lf 8117414155484147122316) (lf 6241853525) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1342104577880981547) (lf 1892455) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 4094074931) (lf 3326245) (lf 4094074931) (lf 4094074931))) (node (node (lf 118209782210711) (lf 14362935495) (lf 126454038577176) (lf 118209782210711)) (node (lf 2214846493) (lf 118211661586583) (lf 2214846493) (lf 2214846493)) (node (lf 7315365933) (lf 1630362445917470762) (lf 7315365933) (lf 7315365933)) (node (lf 11437260579116744491030) (lf 3178821) (lf 11437260579116744491030) (lf 11437260579116744491030))))) (node (node (node (node (lf 4765048839) (lf 101167352135830) (lf 3277139) (lf 4765048839)) (node (lf 101715094462613) (lf 13490512009) (lf 102265050841116) (lf 101715094462613)) (node (lf 2214797329) (lf 1777753) (lf 2214797329) (lf 2214797329)) (node (lf 15906250925) (lf 129758144512170) (lf 15906250925) (lf 15906250925))) (node (node (lf 909820593553129612) (lf 1531963) (lf 3342691) (lf 909820593553129612)) (node (lf 32437673631771) (lf 14027432139) (lf 102266795671606) (lf 32437673631771)) (node (lf 30239724199943) (lf 120960977551514) (lf 30239724199943) (lf 30239724199943)) (node (lf 96768768655502) (lf 134156727763122) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 11745353871) (lf 851282596235411612) (lf 3219847) (lf 11745353871)) (node (lf 85835946946058649289785356) (lf 12470512453668838203410) (lf 126458467762266) (lf 85835946946058649289785356)) (node (lf 12416524455) (lf 23623073824) (lf 12416524455) (lf 12416524455)) (node (lf 32439284424723) (lf 3482023) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 116560313417877) (lf 1679561) (lf 126453501706256) (lf 116560313417877)) (node (lf 10551816850933027127318) (lf 14832836821) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 129204361732267) (lf 127008828350631) (lf 129204361732267) (lf 129204361732267)) (node (lf 16443154611) (lf 3506479) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 109962438246537) (lf 3825655861) (lf 3490135) (lf 109962438246537)) (node (lf 119309428007063) (lf 14564270217) (lf 1277980) (lf 119309428007063)) (node (lf 10805829777) (lf 729161) (lf 10805829777) (lf 10805829777)) (node (lf 26941189349415) (lf 7315742765) (lf 26941189349415) (lf 26941189349415))) (node (node (lf 95118293082253) (lf 11584834534455803985946) (lf 3391851) (lf 95118293082253)) (node (lf 10671595675) (lf 15906513101) (lf 1490998) (lf 10671595675)) (node (lf 100617059377319) (lf 6241869901) (lf 100617059377319) (lf 100617059377319)) (node (lf 3288719401) (lf 16443654356) (lf 3288719401) (lf 3288719401))) (node (node (lf 114910844559497) (lf 4228309039) (lf 3408255) (lf 114910844559497)) (node (lf 103914386137229) (lf 133605361377491) (lf 1884262) (lf 103914386137229)) (node (lf 15637815465) (lf 194620672491619) (lf 15637815465) (lf 15637815465)) (node (lf 133602945179827) (lf 3522845) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 47832447000599) (lf 1630279) (lf 85772107743256) (lf 47832447000599)) (node (lf 88521357615255) (lf 14832803989) (lf 88521357615255) (lf 88521357615255)) (node (lf 129205167055019) (lf 127008761233574) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443220149) (lf 3424567) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 1400973) (lf 11511025036863824265240) (lf 3342685) (lf 1400973)) (node (lf 119309428007049) (lf 7181279307) (lf 117658348077086) (lf 119309428007049)) (node (lf 10805780625) (lf 119311240331416) (lf 10805780625) (lf 10805780625)) (node (lf 11142112670088899674126) (lf 24696913968) (lf 11142112670088899674126) (lf 11142112670088899674126))) (node (node (lf 25840603766799) (lf 103366643761306) (lf 3457393) (lf 25840603766799)) (node (lf 14698127515) (lf 22414966854) (lf 128655343566906) (lf 14698127515)) (node (lf 100067236446375) (lf 12839352759550854397980) (lf 100067236446375) (lf 100067236446375)) (node (lf 97318524526737) (lf 3129406) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 7674638256168252833928) (lf 1548465) (lf 3539327) (lf 7674638256168252833928)) (node (lf 8117288054694580748428) (lf 5973385299) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 32438747504683) (lf 15705358563) (lf 32438747504683) (lf 32438747504683)) (node (lf 133053122248883) (lf 3178789) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 100615985504407) (lf 5839052807) (lf 102264782405656) (lf 100615985504407)) (node (lf 87971601760398) (lf 1540278906820018198) (lf 87971601760398) (lf 87971601760398)) (node (lf 3288703019) (lf 15638003880) (lf 3288703019) (lf 3288703019)) (node (lf 11437260579666835947558) (lf 3522875) (lf 11437260579666835947558) (lf 11437260579666835947558)))) (node (node (node (lf 1663119) (lf 12416639129) (lf 3473761) (lf 1663119)) (node (lf 7969822190145161576584) (lf 15772377291) (lf 1294366) (lf 7969822190145161576584)) (node (lf 1482925) (lf 1558296054712582170) (lf 1482925) (lf 1482925)) (node (lf 792729753094504590) (lf 1666395090623021106) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 2080497671) (lf 12685107373) (lf 3375481) (lf 2080497671)) (node (lf 120409073901723) (lf 14027391120) (lf 126458199326806) (lf 120409073901723)) (node (lf 1384489) (lf 121510666338460) (lf 1384489) (lf 1384489)) (node (lf 11879653521) (lf 3293443) (lf 11879653521) (lf 11879653521))) (node (node (lf 15944596496403) (lf 1515681) (lf 100065222246416) (lf 15944596496403)) (node (lf 8117414157133615890572) (lf 14564368595) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1342130966160048171) (lf 1612345848116297798) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 7852204085) (lf 3309863) (lf 7852204085) (lf 7852204085))) (node (node (lf 100066162573463) (lf 15436677319) (lf 128653061865496) (lf 100066162573463)) (node (lf 2214846489) (lf 118761685926086) (lf 2214846489) (lf 2214846489)) (node (lf 11879686315) (lf 1630361895557480490) (lf 11879686315) (lf 11879686315)) (node (lf 101717107957927) (lf 3342661) (lf 101717107957927) (lf 101717107957927))))))
set_option maxRecDepth 65536 in
private def p2571060 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b226ac2cf05fd 0xdc0cb44d78512 0x10a6226842889b3 0x11021e8c44d07a1) (w 0xc5413644db8886 0xf8e22683e289bb 0x110426fc4430839 0xeca270c3490883)) (q (w 0x2b425a44e386e6 0xf4420d44e5898e 0x112c1db43d181d6 0x113420d43cd879a) (w 0x106c226844a89cf 0xd24275c3b709d3 0x10b61e3842c89db 0x52c1bb436586ca))) (q (q (w 0x112c226843489df 0x13ce159826c89e3 0x6a227ac3cb07a9 0x4a40ca44f782de) (w 0x13ee0e9823289f3 0x115a27ec455076d 0xf561ea83b70796 0x3a227fc1070691)) (q (w 0x56c0cb4501815a 0x141624884950a07 0xec2283c07d01f1 0xa2418141eb83d6) (w 0x7c1c442818502 0x752284c1a50513 0x4d41b5450b83c2 0x143e03c80f68a1b)))) (q (q (q (w 0x1082288c0470949 0x8a40fe45138846 0x101621184048a2b 0xf141f743e787ce) (w 0xfbe1248494878b 0x106c208c44d0821 0x9941e183fe8a2f 0x11441db451987ba)) (q (w 0x137618984dc88a3 0x103228dc3c707c9 0x1134205451d8886 0xf9421c84528a3f) (w 0x14860cc83e5876e 0x6921f4c3cb07d1 0x147c20d452382ca 0xf261e483d28a4b))) (q (q (w 0x12941e9c1b50241 0x14a60dc84a48a4f 0xff413245278a4e 0x4641e183dc8a57) (w 0xf7620582f48787 0x8ca205c04701e9 0x106a296c2350042 0xe221f1c19907c6)) (q (w 0x1134200452f82de 0x104a298c41b0803 0x34c03344138892 0x128a0f6c1ed05de) (w 0x1252251c491049a 0x128e25182530496 0x131a299c13506d9 0xd8a266c4cd0586))))) (q (q (q (q (w 0x794033453586e6 0x14e619d80d68a6f 0x3aa22ac42308a9 0xf1c21b453b87aa) (w 0xabe1578392878f 0x14221bc4430879 0x131a21ec017003a 0xed2263c4ab0252)) (q (w 0x11141dc453d887e 0x46400083d7088b 0x15060ad819a8a7f 0x3a033c2eb00cd) (w 0xee4000428f851e 0xf2c1fb42eb8776 0x84011838a8773 0x7400f838a8777))) (q (q (w 0xfde21c84308797 0x6160c081850349 0x10ba218c1450349 0xee4115442f8892) (w 0xa1c14281528a87 0x151e16783288a8b 0x3d2215c4430855 0x9b2221c1a50042)) (q (w 0xaa4192454985ce 0x15360b881a88a97 0x994000844507f9 0x7140e3853e87fb) (w 0x71e0f783b0838b 0x1116015824501a9 0xe922a7c04301e9 0x74c11c45518696)))) (q (q (q (w 0x155611f82368aa7 0x9f228cc5190231 0x9ac1a045578506 0x108c21d433f867e) (w 0x156616783008683 0xc942adc2ed0745 0x152c19442cd859a 0xd9e1b383588a97)) (q (w 0x113a275c4eb0689 0x15761db831b0826 0xc8e19280230645 0x149617a85250691) (w 0x157e056824d01cd 0x7be0f381ef0465 0x158612680a701cd 0xdcc18884e10769))) (q (q (w 0x10c621881a889c3 0x158e18e85170689 0xe921a0c3410841 0x137c1a2442183a6) (w 0x5cc2a9440d881a 0x154e188834489bf 0xbd41db8455081d 0x157e1ea855e88ab)) (q (w 0xf72227c44f076d 0xffc13243dd889a 0xffe12884a084cb 0x112e22584e70685) (w 0x1152207c423081d 0x115a226c07504a2 0x8c61db82310772 0xfc222ac27f05fd)))))) (q (q (q (q (q (w 0x7e422b83f187f6 0x9f41b444e7876e 0xfc40fe456586ee 0x15a609c82048acf) (w 0x15ae102811d0271 0xe8c1d481e70761 0x15be03a80e68adb 0xd7a278c4f1076d)) (q (w 0x1474179457186e6 0x8741024573883a 0xda4277836e8aeb 0xfd4224844e89df) (w 0xeca224c22f07eb 0x112c1db43b38882 0xae429883468883 0x105621184148897))) (q (q (w 0xeda211c0c10651 0x100c21c845388a6 0x10e603a81f88807 0x14c61c380250709) (w 0x12421fac3f50459 0x13a41a343ff87fe 0x90411a4491876e 0x15de091836089d3)) (q (w 0x15e6079801b01ed 0x71a2bdc26f0575 0x11c2a6457d85da 0x15be128856e8aff) (w 0x2251c4a30a09 0xf0400043bf877e 0x61de80008783 0x4621dec3d70231)))) (q (q (q (w 0xf6c08c43d787b2 0xede22b83b68233 0xf5a1e7c3fb079d 0x10cc00043d7888e) (w 0xefe20c83be8003 0xc821e0c3f90781 0x104c22743218532 0xf6e14c855c87b3)) (q (w 0xea21fcc2e10ab5 0x39a171c3a505c6 0x9e415d43fb87aa 0x60c1c94035806a) (w 0x9bc16082fe84f3 0xbfa18dc2b70636 0xd541c2441985aa 0x2dc14f83268867))) (q (q (w 0x115e1218120888f 0x14161af826f0605 0xdaa2adc5370139 0xd12142c36f050a) (w 0x7ac2b5455d8ae6 0xd5429841eb8762 0x8dc0f181d68ad7 0x2d411b45738472)) (q (w 0x8da2c1c1730b03 0x10620b5c23f02d6 0xc9a20cc26904f6 0x74c1024585852a) (w 0xcec19c826c8b0f 0xe2c15882788673 0x7840ec4279870a 0x135a105c20b0412))))) (q (q (q (q (w 0x8ca19dc2e7055a 0x2404f438583ae 0xd1428b831e89af 0x1004208831a8a2f) (w 0x1046156826c8637 0x15a22c4c02f00a1 0xd341af458b83a6 0x163e03a80ea8b1b)) (q (w 0x2b427e8415063d 0x164e0f181d48b23 0x16561ca83410691 0x13ba2cbc30b0691) (w 0xd22146c369051a 0xd041cb43b38766 0x166616182f28683 0x13aa2cdc373072d))) (q (q (w 0x5bc11c459d8656 0x16861aa838a8b3f 0xf0218fc299063d 0x78c11c45a38156) (w 0x2e411b45a5846e 0xd9e1cc83668b4f 0x8ca2d4c13106d5 0x91422b45ab83a2)) (q (w 0x16be09881a08b5b 0x16c611182250241 0x8e22d9c1050909 0xb8420845b58406) (w 0x9fa208c329064e 0x16de18283010506 0xb3c1d181e70751 0x79c0ea83a883cf)))) (q (q (q (w 0x5b42b945b9859e 0x16f609a82088b77 0xda41b7814b026d 0x16fe12e805086d3) (w 0x81a2e0c27b04d9 0x4e408e814703b2 0x6c423041478416 0x6561f481948417)) (q (w 0x8da2e1c1c903ed 0x9e419345c584b2 0x17260c483928b8f 0x108c16982e1064d) (w 0xb4e17082d28b97 0x7622e6c18b0241 0xaac1c545cf83c6 0x10422e42ab870e))) (q (q (w 0x93c24945d18076 0x10429d45d384a6 0x175e03a82f28bab 0x8da018c03100ad) (w 0x172615583870b92 0xf822a1c543076d 0x5760ae85d9877e 0x124a1e9c1b907a5)) (q (w 0xc2c2b143ef87de 0x176e00d81a48ac7 0x1776128824d094d 0x3ca1ffc5d307fd) (w 0x17741f745d38176 0x17762ed823687df 0x9f2225c2990895 0x7a411945df850a))))))) (q (q (q (q (q (q (w 0x158e161856283d3 0x112a2f0c2e105a1 0x61411b444b8662 0x7840f4418582c6) (w 0x7a6198848e83c3 0x12ba2f1c31108dd 0x109c1a845e58492 0xade14c82b686a3)) (q (w 0x8da0f4c1e90991 0x2ec2f3c0f5003a 0x17ae12784ae8bd3 0x1662292c2750a49) (w 0x93c288440d881a 0x2ec1ff84af01ea 0x94425745ed87fe 0x2ec07a45ef893e))) (q (q (w 0x17b602385ec8be3 0x17ba225c1050895 0x17c42f745ed8bda 0x40c2b145ed8bda) (w 0x17c603f83008ac7 0x17ce0b680450349 0xaf615e8267057d 0xafe27e84050571)) (q (w 0x17d61d282e30761 0xd961a6836508a5 0xd8a2fbc31108f1 0xc2c2fb436384ea) (w 0x17e614c84d08bef 0x6822fdc0470a0d 0x76410245fd803a 0x180613f83028bff)))) (q (q (q (w 0x176a301c31108e1 0x11c01080f704c2 0x180c2fb807d0bf6 0x11ca2fdc5e5049a) (w 0x11ce12585fb0622 0x17ee08680770af1 0x11c07b44a18942 0x12842578077021a)) (q (w 0x127c125824908e6 0x5c42844473849a 0x14262fe81a68943 0x13322fec0bb0a0d) (w 0x3a266c2f504ea 0x180e181809f050e 0x1402302c0610141 0x9442c74501849a))) (q (q (w 0x181e07e848e8b1f 0x1462304c32b0649 0x31c199833502fa 0x17e054805f0192) (w 0x482054c34d06c1 0x133a063c21d0432 0x842ed40c984ea 0xdac142837682fb)) (q (w 0x182e28984fe8a33 0x18361b8826f0a65 0x3da307c24d093d 0x134c1d285110406) (w 0xeac25084d1069a 0x133c1b084e30696 0x11cc1258395071a 0x179428481350246))))) (q (q (q (q (w 0xf1c20d84290c1e 0xe9620e84db083e 0xe94250c373099d 0xe962f28509026a) (w 0x7a4205c0bd0815 0x183c23983a50686 0x184605780f4874b 0x11c2214613808e)) (q (w 0x98c2d683a48887 0xe962f28509025e 0x14241d282010af1 0x17a100c60f0bca) (w 0xeb41df8265054a 0x2f428342a58986 0xc0c16f804705aa 0xb7e09a807d0b6e))) (q (q (w 0xb7c13980350549 0xfac1f981b3042e 0x77c08c83c307ae 0xed4137817b0286) (w 0x136c29a8397072a 0xf3c2008429078e 0x109420d841f083a 0x11cc12583490766)) (q (w 0xdcc2f281230492 0x5f60be85068287 0x142409a84bf008e 0x14240a181b38bca) (w 0x14d20a1c20101f6 0x133c20d842904ea 0x85e09184730692 0x3ec0a185e5026a)))) (q (q (q (w 0x85a0a1c2010a12 0x142409a820101f6 0x5f42f242178bca 0xdec15c417d808e) (w 0x109c02f83530096 0x9cc0bd83c30a7e 0xd429a8361072e 0xf3c2008429078e)) (q (w 0x106c20f82150426 0xd242ca84e1084a 0x11cc0be847908c6 0xdcc1cc810d0246) (w 0x80407d810f0286 0x123c10b81b30a12 0x93424f82010216 0x129201ac24b094a))) (q (q (w 0xcc428b404b8496 0x50e2a8836080bf 0x5ee1c382ab0725 0x3d20bec5df06dd) (w 0x67407b41b384c2 0x179412e82610412 0x676307804b006a 0x1a413a83dd0869)) (q (w 0x11f2100c473033a 0x1dc100846709fe 0xd409a81bb0c1e 0x10ec28985e50096) (w 0xe5a100c473033a 0x6ac10082138942 0x17940258035026a 0xe5c305843a8403)))))) (q (q (q (q (q (w 0x118c23c84bf06e6 0x6ac23981350402 0x17940ce807d00ee 0xd402581bb0c1e) (w 0x6a401081b2833b 0x183c0258035008e 0x8f40904035833a 0x8f4296404b847e)) (q (w 0x6ce03d8206833b 0x8062fa813306ad 0x8562c581450b0d 0x8da10bc1cd0241) (w 0x5bc2ee42498046 0x93613085dc8497 0xf02139c2cf0745 0x2e419340a5814a))) (q (q (w 0x6f40df8216854b 0xc1414185488557 0xa6402f42838602 0x5ec0c3838680bf) (w 0xcc60d8845c85bf 0x18221a9c2950651 0x4cc10b436f8582 0x5f21bdc2070412)) (q (w 0x6e42d743a38266 0x7e60e481f8874b 0xeb601080250a8d 0x129a1dac0a70915) (w 0xed21e1c035049e 0x1ac23c43b5815a 0x40c22c43cf80ea 0xd42e143d7820a)))) (q (q (q (w 0x11d403684a887bb 0x6541db406d879e 0x152c1418324832b 0xd42294283859e) (w 0xfae1068262879f 0x6621f9c03507e9 0x77c08c43f58082 0xba41d741198282)) (q (w 0xba6129849e8283 0x107600e80130b99 0x140c25681290995 0x7fc0d0443b8332) (w 0x5a427d41ff8466 0xdc0744473847e 0x17d40b981ee88eb 0xd220f7c42103a6))) (q (q (w 0x53c2844479861e 0x122e28681350a32 0xf2c254c1710349 0x130e0228522897f) (w 0xdf226dc23b04c5 0x183415d437d87ee 0x1386057854e87ef 0x17a2126c2590499)) (q (w 0x14ea27dc2410216 0x29c244450d80d2 0xea417182d08a2f 0xb8e03982ea85a3) (w 0xea60cd80e503f9 0xb8a175c0ab05d5 0x56c2a142e380e2 0xf41df4523806a))))) (q (q (q (q (w 0x152603684968a87 0x14222a5c15b0455 0xec2314551826a 0x113c217837e8b2b) (w 0xf322e6c34d0b87 0xf441a445df806a 0x16060b6858087a3 0x48c0c881a70949)) (q (w 0x3a0c8c1ab0066 0xe429d42918522 0x17a6020819a8bcb 0x11c2304c0410925) (w 0x1be178806d00de 0x1482178c4f1072d 0xec23544f18252 0xd061a0834688d7))) (q (q (w 0x99619a833304c9 0x1242199c1330bfd 0xbc06d4335865e 0x182e00480508a43) (w 0x822306c0ad094d 0x88426b460f8292 0x135e1f2819a8443 0x86e10d81cf0365)) (q (w 0xfca1d1c3550745 0x2404c43f38392 0x185e09181948c2b 0x8d21b1c12906c5) (w 0xb0c1cf461983a2 0x183c04f461b8392 0x187609480a88c1f 0x187e0a7814506d5)))) (q (q (q (w 0x188607e810108b5 0x127a311c10108c1 0x156c0d946258c0e 0x47c0e0455b80f6) (w 0x16cc22e4627823a 0x10424a45b38c42 0x17b41e184a48c53 0x1184053845a8787)) (q (w 0x145c25845ed8362 0x3fc07e846e8a2f 0x11c408184848c57 0x41c22d44858c56) (w 0x10ca1ebc3d708de 0x120a0c1c5a10306 0xc4423b44338622 0x11be219834888b7))) (q (q (w 0x11d62318475092d 0x125e080810708e1 0x125c22e80ff08b1 0x125e01d846488bb) (w 0x119424b81b10331 0x18b608384828c57 0xbbc032462f88da 0x98a032c0d501b6)) (q (w 0x18ce08a8631837a 0xf4617485d107a1 0x7ba31ac2e90ba9 0xe8413c41ef86aa) (w 0x37a13cc3270652 0x914015818b04b6 0x96e15480268317 0xa22319c2450c65)))))))) (q (q (q (q (q (q (q (w 0xa402b8051055e 0x12ec05684c88513 0x91401580dc8c6f 0x12ea06ec18b0042) (w 0x11820c5c4d10a96 0x39c01b8465015a 0x8042ba40e781d6 0x11cc0904201823a)) (q (w 0xba41fa454b833a 0x12ec0ad84d087eb 0x18d603486348aeb 0x18e617480ff09d9) (w 0xcca31dc2e909d9 0x7340ce4333823a 0x46c31a837a833b 0x15ee2bd830286f7))) (q (q (w 0x3fc2ea804100d2 0x101404185f7060e 0x20e31c82e909fa 0x127a29ec3cd0a79) (w 0xbec2ab40838106 0x484121848485f7 0xd240d883e2890b 0x20c24143e3806e)) (q (w 0x18d60c381c08aaf 0x18e608985ad04c5 0x484133821b0ac9 0xf8a2b2c3550726) (w 0xdc28682090246 0x6240c3826287c7 0x61e1aa85310aca 0x812298c10108d9)))) (q (q (q (w 0x15960e781ab0c2e 0x185e06f832b0881 0x48431c815b0ac9 0x61c31984bb09a2) (w 0x18ec07d85310c4a 0x98a0c3c55705d2 0xee40c54247848e 0x98c11d81c3076e)) (q (w 0x3ec080846d037e 0x81403d83a30c76 0x155c0c381330412 0x145c23a418785d2) (w 0x1a41fd418b85d2 0x36402680a30132 0x17440cc404d81be 0x17fc1e781230a36))) (q (q (w 0xba40c6862708c2 0xa430b43a38356 0x18ec08083a300c2 0x120c08985ad04c6) (w 0x61c19982e90106 0x98c1d186330242 0x120c08983330b5a 0x18ec0808083030e)) (q (w 0xe8e1f1846c830f 0x18ea1e7c2e90b66 0x61e0c383e38c4a 0x131223ac07b0c05) (w 0x1840ec45178616 0x145c03d81b30136 0x3c0f2809c8a37 0x6cc181827b03b2))))) (q (q (q (q (w 0x159618584c500f6 0xc0404d82e50a6d 0x14de28b807b0366 0x9ec089800f0ab5) (w 0xc0c165813308ea 0x131403d83010412 0x185e183830b0906 0x131410dc21b0241)) (q (w 0x145a313c6330616 0x189c110863b80f6 0x45c29b8117060e 0xc1c04186170aae) (w 0x15942414221830e 0x146a199c333060e 0x45c29b8117060e 0xc1c11083330906))) (q (q (w 0xfd20c3c083030e 0x82407481230bda 0x109403483e909ea 0xe5a110c34907a2) (w 0x10d4199c3730362 0xba422c847d079a 0x1ec0a343d18106 0xfd603d85b6828f)) (q (w 0x1096174853109d9 0xb7c1d083f50a2d 0x16b413181c102fe 0x11f6089818d0ad2) (w 0xc1c23e863b0c1d 0x61c1e88113084a 0xba42e88220884b 0x822110c4250b66)))) (q (q (q (w 0xc2c262807b0272 0xb2c0a4855a88fb 0x146e03d83010412 0x884183847d0a2e) (w 0x61c1e8818d084a 0x7040bf82de8443 0x17a2212c5ad04c6 0x17fc0bd812302aa)) (q (w 0x44c212811d0236 0xfa41ac83d1079e 0x61c11082e9076e 0xc2c0c543cf831a) (w 0x51c28b418b8b66 0x63411083cf028f 0x482110c18707a2 0xa221e7c569039e))) (q (q (w 0xf3c00481bf087a 0xbc2144c633022e 0x63414442f186e6 0x61c11083e30513) (w 0x6fc12343d18aae 0xf42123c11d0236 0xe841fa84c50616 0x98c0c08189070e)) (q (w 0x91c2b483cf037a 0x45c0c3818d0512 0x17fa0c0c2210aae 0x8406a42898272) (w 0x90c030817b002e 0x6fc21e817a87a3 0x18cc1e882890012 0x65a1e8c359022e)))))) (q (q (q (q (q (w 0xedc0aa83e90082 0x78c13181ab05be 0xf4412385690512 0x155c08b818106b2) (w 0x8840c382e9031a 0x10d4199846c8303 0x1432110c4cf079a 0x11b41048101006e)) (q (w 0x6341e74333828a 0x12ec29184d0879f 0x80413181c30476 0x88431983cf037e) (w 0x6040c382e90226 0x11f41d143d18aae 0x155c0c382e9031a 0x62a1f1c3d10b66))) (q (q (w 0xe8c1e483070a36 0xba42d983e309fa 0x13b20c5c3d10aae 0x91c0c683a388fa) (w 0xf442ab818b022e 0x121a1f1c18705d2 0xf8c07e848d0a46 0xf3c0de82630476)) (q (w 0x45c12385690386 0x61c0c683d10316 0x1320c5c5570302 0x38c118404d8b3a) (w 0x12ec1db83e90a06 0x51c02684d10aea 0x18413181ab0382 0xa240e1811f0486)))) (q (q (q (w 0x136089818d0ad2 0x138c1b0839b09a5 0x10fc228842b06e6 0x1a426282f3079a) (w 0x13f420782070366 0x48c0a384cf03b2 0x634026811d0bfe 0x155c0c3818105d2)) (q (w 0xba4110404d8316 0x6ac178411d830e 0xa240f18263099e 0x47408b82470ad2) (w 0x6342ab818b009a 0x13624f818705d2 0x20c026821f0905 0x7bc100854a809b))) (q (q (w 0x2d42aa408383a6 0xdaa0a3c169023b 0x4720c0c133029e 0x904131812102fe) (w 0x160c1ad8181033a 0x87c120811304c6 0x3040f48490823b 0x67409081690aaa)) (q (w 0x1342ab8083023a 0x87c026837b05d2 0x165c26241818aae 0x98a0c3c3cd0836) (w 0xe8a0c5c2410226 0xba42ab8181043e 0xccc0c541d9831a 0x764174804d043e))))) (q (q (q (q (w 0xb9404e41e38aae 0x82418081490ab6 0x61c276807b060e 0x155c10f81d903c6) (w 0x9042c1409d85d2 0xaac11f826283b3 0x78e2b481cd0242 0x14da0f7c117043e)) (q (w 0x6fc0c584ed060e 0x87c04e811703de 0x634174804d0aae 0x8fc318409d8302) (w 0x5400d80508303 0x5240c584df0c42 0x17d42c5821506ae 0x74c2c3819d0106))) (q (q (w 0x2720cec0fb043e 0x47424741ef8a62 0x2740c6819d01fa 0x78a08ec04d0aae) (w 0x6760c6804d01f6 0x6740df818b0c49 0x87c04e81ef023a 0x13624f804d0aae)) (q (w 0x13b204ec43309d9 0x2bc079411d8c5e 0x1f42fb811c833b 0x476026810b033a) (w 0x141c09080230305 0x8240e781330796 0x4ce1aa807d040e 0x10cc08e83d709d9)))) (q (q (q (w 0x78e01a84ba823b 0x43c270411d823a 0x17dc0f4844083df 0x80c05e82d0842b) (w 0x146402180f701ea 0x3d2099c3550266 0x17a05ec043017a 0x121c25b84b30206)) (q (w 0x17dc10a803508ee 0x3dc07a807d0146 0x91c0998043017a 0x474026810f03de) (w 0x12d4081852480bf 0x85401a8477090e 0x1a403e84c50bee 0x17c09c80bd0412))) (q (q (w 0x43c0c681ef048e 0x47202fc04d023a 0x12ca099c04d03de 0x11dc25c84870ac6) (w 0x7a40518215006a 0x131402180bd01ea 0x1f407b4139821e 0x4cc02f81390086)) (q (w 0x17ec08e804d021e 0x914063405f809a 0x2bc07a801300ca 0x134085821f0432) (w 0xd427640af80be 0x17a099c4bb023b 0x17dc099413984be 0x17c10f80af07ae))))))) (q (q (q (q (q (q (w 0x85603e8578815f 0x2be09c804d015e 0x14402a828b0021 0x5406381bd0023) (w 0x87410f804301ea 0x134057810f00be 0x17e0de81208087 0x125c235840d0b29)) (q (w 0x4e6266855c815f 0x1224260844b0979 0x147c057813908c6 0x130a057c3450836) (w 0x7cc0374139836e 0x6de01a822c80df 0x8aa0f9c035045d 0xd42814221806a))) (q (q (w 0x8b612784f08457 0x10ea117c0350461 0xd42244231806a 0xa2612983a8848f) (w 0x10e20fcc03503f1 0x94c2ea428b84a2 0x2be0f480ae8557 0x8d2168c01f0b95)) (q (w 0x74c10380ef04b2 0xec23640ef84be 0x3bc2e582950572 0xd2420d84010086) (w 0x3ec087810d0bee 0x80c0be403b809a 0x7407c425f86b6 0x8dc0b9825f01f3)))) (q (q (q (w 0x10c0778259046a 0x1a4057425f809a 0x96411b81730076 0x17dc07d810b021e) (w 0x10c077825f021a 0x96411b80f9009a 0x10c05d8043009a 0x1664269403b809a)) (q (w 0x106c264851f098a 0x1a403b85f70692 0x10c02680bb01e6 0x9042f340af8076) (w 0xb4407a40ef8162 0x1dc2e940f9817e 0x3bc07c80af07ae 0x1de01d8043009a))) (q (q (w 0x13403b80bb0a9d 0x80201dc03b0086 0x20c2c580bb09be 0x1340c6803b03a6) (w 0x11cc06340778086 0xee02180770076 0x1de283801d0b89 0x13403b80f10bf9)) (q (w 0x10c2e9803b0086 0xee026803b00fa 0x11a2021c0b909d1 0x14f2026c15b0362) (w 0x9042d340778942 0x2be0c4817a8107 0x12c2063c1cd07a5 0x3ec0c340ef8616))))) (q (q (q (q (w 0x3e60b6823281e3 0x10ac2e785770409 0x12ec1a6803508a2 0x134c26884cf0942) (w 0x127c01c846c821f 0x61e0dc85508073 0x106c1a0840107ed 0xec252418988de)) (q (w 0x736251849c8077 0x80611d81550441 0x120423f826f0b19 0x97e03e810d0606) (w 0x15841a680690a09 0x178c238848108fe 0x48c29a42d1860e 0x87c181820904de))) (q (q (w 0x1a42f242e580f6 0xd7c22c826f0606 0x11fc168834d022a 0x97c17284710902) (w 0xc4407d830706e6 0x114421584fd0792 0x74c296425f806a 0xb960b6824c85a3)) (q (w 0x31e13180c701f1 0x5b428485db0b69 0xec17280c704ae 0x3e60dd85f2818f) (w 0x98a10bc1b5042d 0x81c09782170096 0xec17280c70412 0x7fc0b181208097)))) (q (q (q (w 0x86412e821d04aa 0x84a025c03b0096 0x12c0f18453078e 0x5406f40c78356) (w 0x3c60f180f083ff 0x3ec276825f099d 0x12fc025803501e2 0x31c13184bb06b2)) (q (w 0x1072103c04b0076 0xf1c0d28395071a 0x4841b9841f02ca 0x4740b2c4b50692) (w 0x476262830b01f6 0x9fc16582870ab5 0x116c18183010226 0x80c07d8165060e))) (q (q (w 0x73c284812f023a 0x12c0638263040e 0x940d241658076 0x7a408984328427) (w 0x13b424883070ab2 0x80c0b2803501f6 0x73c284812f023a 0x31c103804b04c6)) (q (w 0x12c078411d8076 0x50a078c0c704c6 0xecc20d83ab0852 0x11dc22d837309fe) (w 0x27401a84b508c2 0x81409180f10366 0x98c07d804b023a 0xf3204ec207018e)))))) (q (q (q (q (q (w 0x7a41a3841b03c6 0x3c402281a5075a 0x3ec103809d022a 0x12c01d80c704c6) (w 0x31e0258132813b 0x16b2078c4c50616 0x16cc2848115825e 0x95c12c844301e2)) (q (w 0x120a08ec03b013a 0x31c183831108ea 0x474284812f04b2 0x31e01d809d04ae) (w 0x117403d81150411 0x47410a80c70b66 0x31e04e82590076 0x12a208ac30b09d9))) (q (q (w 0x12c087411d808a 0x27412b80c7023a 0x86c008410f8076 0x4e402281a5002e) (w 0x3c4284812f021e 0xec04e825704b2 0xed41234011818e 0x15431c8411090e)) (q (w 0x8401280170016 0x12140d28155087a 0x95c11d8139008a 0x4bc24f80fd04b2) (w 0x96402584430a12 0x31c01d809d04ae 0x1ec0c4400b8022 0xc9c29981e904fa)))) (q (q (q (w 0xe4c13382b106ee 0x7c06a83890b66 0x5c401980130036 0x6ac0c3854d0afe) (w 0x95c0dd81b504c2 0xf4c0e7835b03ca 0x122c10285510b7a 0x2e005803b026a)) (q (w 0x12c0f1843300ed 0x46005821f041a 0xec008825d0aa1 0xa3c04c400b8016) (w 0xb7c0d240118136 0x12e1fc833c8077 0xca203bc0c10b95 0x1bc2a4407b85fa))) (q (q (w 0x2762e084d480df 0x1322063c3cb01e9 0xa82078c4d1063e 0xf6c24e40fd8552) (w 0x2b418e410f8932 0x1f4300411d87b2 0x4be2c8849e80fb 0x4ce13382690679)) (q (w 0x42608480790339 0x12a09ac12909ad 0x12e2b583550562 0x7bc23681090c59) (w 0xc6c20d8347025e 0xcfc02584d10532 0x12e26480350656 0x1a409a81290a29))))) (q (q (q (q (w 0x3d407980330a22 0x104c1f8831d0146 0x1f4257844f076e 0x133c01a832b0216) (w 0x1f408e849e80fb 0xcfc09984550582 0x132401a832b0096 0xc1c01a84408097)) (q (w 0x11fa025c32b0096 0x13f41ed85130aa6 0x754285860480fb 0x10840e981ea8213) (w 0xaec1f381968217 0x4be1208580823b 0x174408e41398976 0x9bc0c581ab037e))) (q (q (w 0x5542f882ff044a 0xffc2528241046e 0x1744137811c8287 0x2240d581bf060a) (w 0x44c11280d50316 0xe840a182e7062e 0x90411b8155046a 0x1f208ec3ff094a)) (q (w 0x62a03ec0fb0226 0x5c03282250c3e 0x2d411a81d1046e 0x15b4160807d0482) (w 0x5c195811d07f2 0x13ec1ff80b5046e 0x5a4090824105a2 0x2d411a81d1046e)))) (q (q (q (w 0x4cc09c84bb0482 0x196264833f0096 0x12b203ec2250315 0xf6c02084cb026a) (w 0xc74051823702aa 0x43c252844f0826 0x13ec097810b0bde 0x12c19584bb0482)) (q (w 0xfe42b682c1067e 0x196264806506ae 0x192025c04b0975 0x12e19f804b03b2) (w 0x196036806f0925 0xd1a036c0410575 0x29c074406f865e 0xb6402e83fc8217))) (q (q (w 0x43e185844080bb 0x3b208ec04101d9 0x24c02b412f87aa 0x5bc218409381ae) (w 0x50e0ad822e8273 0x13620b2c10d01e5 0x61e07082e90362 0x5b40c284310241)) (q (w 0x6260f08384830b 0x7f203bc02500ed 0x1dc0ba419d8392 0x12d411684a680ef) (w 0x90411b41b38462 0x8fc0da85dc839f 0x104074416382c6 0x75609d81a083a7))))))))) (q (q (q (q (q (q (q (q (w 0x3a407580730149 0x12b41618320814b 0x13410540eb8956 0x4ea026c1990336) (w 0xeda09dc1a90862 0x72411741998ace 0xbdc16b82c68337 0x94424f41a985ea)) (q (w 0x7861ba829283b3 0xbca0f1c11700ad 0x114428e84eb06de 0x80e14e838883d7) (w 0x4ba102c3d50a01 0x27a097c0e103b2 0x894131406780ce 0x13e20ecc117037e))) (q (q (w 0xd40854207849e 0x39e12980e68217 0x612104c0350abd 0x94405241858176) (w 0x8560b781a4814b 0x61209ac24f0269 0x15f41d34185808e 0x86600585ee842f)) (q (w 0x1ae23d806b0955 0x16ba061c1ff0185 0x7520ffc5a9029e 0xa4c279416782ce) (w 0x86e2fc84c883ab 0xf240e9421d8572 0x2c1f741d389fa 0x30e06180d8843f)))) (q (q (q (w 0x8be19382d30651 0x91a118c01b046d 0x1834255423f82b6 0x94e2a3804a84a3) (w 0x58212ac15b040d 0x8f430c416187c2 0x97e11e85aa84b3 0x612130c1510521)) (q (w 0x6160b680bb0b4a 0xe1a133c4030575 0x164c10b40af815e 0x59603c8164842f) (w 0xf4c01d825f06b1 0x92a01dc16f042a 0x8560b780af05be 0x9f619585850571))) (q (q (w 0xbd2049c1110125 0x3b2088c2750616 0x100c15b40ed815a 0xcb4197852a84eb) (w 0xa3e02080ec84ff 0x66c0e481930331 0xb3c2694193849e 0x7460e884d28333)) (q (w 0x134a127c3a709a5 0xe641d7429186aa 0xa861cc835a8533 0xb520ebc39903ad) (w 0xb2c26942b78732 0x76e1cc81da8577 0xd62161c54709a5 0xb3426942c78732))))) (q (q (q (q (w 0xb362b684d28597 0x1062167c3f909a5 0x135426942d18732 0xb562dc84d285a7) (w 0x15ca0f3c1e709a5 0xe642dd42d78732 0xb7e2fa84d285b3 0x134a139c27309a5)) (q (w 0x156426942e5875a 0xa0e14184d285cf 0x134a174c5a109a5 0x9e426941838306) (w 0x12e02584d284f3 0x1da04ec09d09a5 0xe640c440778732 0xbc61cc83848313))) (q (q (w 0x8ba0a0c3990281 0x94c269422f8732 0x96612c84d284a7 0x134a12fc25f09a5) (w 0x17440264217842e 0x11c0b8813a809b 0x114c1a6837c808f 0x12dc1b284b48277)) (q (w 0x2a61b980a885eb 0xb3217bc1c90285 0xdc11642cd8582 0x12ac10284928607) (w 0x17041b44205894e 0x64e0c9812e8623 0x8d406c81e503ad 0x6c60d88302862f)))) (q (q (q (w 0x117c233861d08d1 0xcc4076820a8607 0x35e08980d68637 0x119c08080370a75) (w 0x35c10b80d4806f 0x12ea10bc1130016 0xf2424f84c901da 0x72431140ed89fa)) (q (w 0x39c257812903fa 0xf1427e83c9006e 0x4a40ce403788a2 0xdc24d8493092a) (w 0x93a01bc451078a 0x21403083b10212 0x39e06d80d505de 0x30c2c981c7049d))) (q (q (w 0x30a084c00b0096 0x14415681bf08ae 0x6c016863300a6 0xe420cec0b5016e) (w 0x71e06182b3048a 0xe2c0e3832b0685 0x87c16384fd0a26 0xa84146424f857a)) (q (w 0x80e01082b10406 0x17441f9812f0929 0x1294098854c851b 0x90c1228121051a) (w 0x80c06181c70476 0x2c08484af049e 0x6c051802d060e 0x2d401080b70046)))))) (q (q (q (q (q (w 0xc4c089819d057a 0x87c220410989ba 0x90406b832b060e 0x1374016811301aa) (w 0x224047808d0212 0x20403482fb05f2 0x99a044c00b00fe 0x1292046c21f0ba2)) (q (w 0xbfc137808d0a12 0x240a4814d011f 0x16c409082b70142 0x90c12082450096) (w 0xb429c80d501ae 0x1292084c11304d6 0x4c01b819d833e 0xb841b680d7002e))) (q (q (w 0x87c034800b05fa 0x234252408f811e 0x5c009826f0346 0x23c15d821705fe) (w 0x224040810904da 0xc8a009c00b00fe 0x62c00982c90672 0x5440a4814d04da)) (q (w 0x224084800d0012 0x2c03f808b0102 0x76c14c81f0801b 0xadc025401385a6) (w 0x2c16b8012811f 0xa1c00c82530266 0x36406a800f04d2 0x5c09080290226)))) (q (q (q (w 0x342d680d50056 0x1fc08980810116 0x16c2006c0890016 0x44c00680a1088a) (w 0x36044800b00fe 0x5ac009c2d1006d 0x5e005804b01fa 0xa8418883e50365)) (q (w 0x2741ab4037894a 0xa7c0e7803705aa 0x9c154826d002e 0x129402480db0ba2) (w 0xac0bf86330786 0x98c0d5800b036a 0x6407340178226 0x66416182e5039e))) (q (q (w 0xda015c1130016 0x44c1e1829b053e 0x34419340378016 0xaf403d8292813b) (w 0xdc04e80db0672 0x21401581d70086 0x53c0ec81ab00c6 0x98c03081210372)) (q (w 0xae0058113010e 0xde016825b01b5 0x8dc01b801304d9 0xedc1f4819702aa) (w 0x4e08980690016 0xa4c01bc26f04cd 0xb415e826d00f7 0xac009804b01b6))))) (q (q (q (q (w 0xf0c25280490ba2 0x4840ec814f0372 0x1a413181ab002e 0x21c04481130102) (w 0x340318061010a 0x1ea009c00b00fe 0x63c0c34017829e 0x1340d9849f0606)) (q (w 0x10ac2e8844705a6 0x87c1db83e908a2 0x4a418d862a8057 0xac25784cf045a) (w 0x13f41db83c907d2 0x5c2a2815306e2 0x16b4034800b027a 0x90410f84a50ba2))) (q (q (w 0x9ec0f04017857a 0x5e15e85ad002e 0x111c14d8175004d 0x9c14a82be8057) (w 0x12942e8804902ea 0x9bc046402d843e 0x9c159838109de 0x124252802d053a)) (q (w 0xa3c3154027857a 0xcc410583c907d2 0x8b409484fd076e 0xac2578027099e) (w 0x1242e8801704da 0x914034800b094a 0xbd200bc241043e 0xb7c0ea81c904de)))) (q (q (q (w 0x5c401283570722 0x69401980ec804b 0x1a425781fd004a 0x52c09182bd048a) (w 0x14240988451078a 0x18c06780170372 0x204044808500c2 0x34c03f80870b5a)) (q (w 0x87c0058593001a 0x84a012c0130482 0x6e40128327003e 0x21c0448081002e) (w 0x2c03f8063010a 0x4c06780d30b5a 0x101410e4017801a 0xe24120821f09fa))) (q (q (w 0xabc08980510066 0xc9c12281bf03c6 0x6fc21e8051003e 0x16b406980cf002e) (w 0x44c00680850026 0x732006c00b00fe 0x12942e8812f0662 0x12bc10f83b707d2)) (q (w 0x1744097849e8027 0x534257819f094a 0x16c405080090292 0x2c12285ad0196) (w 0x8400d80a30226 0x4e0058012802f 0x96097822d0935 0x12bc012803706d9))))))) (q (q (q (q (q (q (w 0x87c25285d10016 0x514013c2630356 0x764131814f0372 0xae0518113044a) (w 0x4bc27381c90929 0x21c06e802d8096 0x2dc0518069041a 0x18d401380b5043e)) (q (w 0x4dc05181130382 0x2c03480b50056 0x21c01680c2804f 0xb610f8069041a) (w 0x18400781330185 0x6d4007c1210c0a 0x44c0168263004e 0x2d400b802b0146))) (q (q (w 0x1fc044800d016e 0x12bc034800b0102 0x16c400740278016 0x3e08981a5036a) (w 0x9b416881830025 0x48401282bd0566 0x28430280cd00c6 0x6ac00a802704c2)) (q (w 0x12bc01682630c6a 0x44c05184a50ba2 0x204011802b001e 0x2d40108069002e) (w 0x224006801b016e 0xa62007c00b00fe 0x12c0ed81f105da 0x97404281210186)))) (q (q (q (w 0x44c02a8053037a 0x5c01580150036 0x22400680b7016a 0x1a4005808100fe) (w 0x13c30281208027 0x8608982630c66 0x4c010808b0b7d 0xac00a801b0226)) (q (w 0x22400680b5002e 0x3c034800b00fe 0x3e08d8166801b 0x1292009c0ff093d) (w 0x86200ac00b0bd6 0xd425d8015030a 0x13f200bc403002b 0x541db4021802a))) (q (q (w 0x9e00a83d4804b 0x9fa015c01509d9 0x5415f402d85c6 0xa4401185c8806b) (w 0xefa011c17305d2 0xa2c0fe81190256 0x88201bc01500ea 0x80413140498476)) (q (w 0x541e6404d8342 0xb623c802c809f 0x3a2029c015032d 0x540fd4055802a) (w 0x1fe00a81f680f7 0x14ea042c01503f9 0x542734087802a 0x22e00a84408113))))) (q (q (q (q (w 0x113a046c01508a1 0x54229409d802a 0x33600a83fa8143 0x1732068c0150921) (w 0x540ca40d3802a 0x36600a833481af 0x170a06ec015021d 0x540f540e7802a)) (q (w 0x3b600a81d281d3 0x45207ec01504e9 0x5410240ff802a 0x43e00a811c8213) (w 0x150208ac0150275 0x23c2f04015802a 0x46e0cc8324811f 0x3b200bc0170439))) (q (q (w 0x9c087411d8146 0x4ae183802a804f 0x342016c5130059 0x8420282b90546) (w 0xac186852a8263 0x7bc236413385c6 0x40c2478013020e 0x55c29f40138906)) (q (w 0x91c0ab81c48207 0x41e01283b9036e 0xa406a81e50a59 0x18a409741378486) (w 0x41c252413b8326 0x2b4097804500e6 0x127c25d84c90066 0x137402882a70822)))) (q (q (q (w 0x7b40678093062a 0x3404c80cb013e 0x24112807d0476 0x4c09f81bf03b2) (w 0x11607d800b095e 0x30c04885890b61 0xa406d405184c6 0x24e02285ac80fb)) (q (w 0x98c11180450241 0x26600980fb0126 0xce4048828100ad 0x3405b80db01aa) (w 0x98c0098099005e 0x23a017c0fb0126 0x15e061830105c2 0x137404b833b0061))) (q (q (w 0x482018c0c300ae 0x23c028801b0a42 0xc403180950602 0x4c00682630446) (w 0x16b4017804501f6 0x51c090402f808a 0x4c017818b0446 0x2d409b402f808a)) (q (w 0xbc02280fb00be 0x76c0a081f08063 0x35406f80b70096 0x18400680290136) (w 0xc4090800b0446 0x6f402280fb0026 0x189402285ad005e 0x11b4080849e8053)))))) (q (q (q (q (q (w 0x143a014c029005f 0xa40b280fb0036 0x28c08740298026 0x11609582e68063) (w 0x212028c0a301d1 0x58c25240578392 0x18609c84a480bf 0x3e00581b5001d)) (q (w 0x84409683bf07bd 0x7240fc8063810a 0x15a047c02507e2 0x15bc075405780ea) (w 0x24e03a84ae8123 0x4ca04ac1a50949 0x144c03784a708f2 0xb4257406f8042))) (q (q (w 0x25e01080cd01a2 0x16c0e5854307d9 0x17640af405b83ba 0x26e14184c48133) (w 0xc2c03a80510199 0xbac1de4051898a 0x25e0568096813f 0x26e03480750135)) (q (w 0x1322049c0930989 0x132205bc4bb0412 0x30e0058097812e 0x2dc061806f0965) (w 0x6ec01c406f8016 0x1540aa8033034a 0x841e480e10336 0x10142bd4039894a)))) (q (q (q (w 0x39405bc12b0042 0xcda01cc0690072 0x105c015834705ba 0x3b4098810b0b46) (w 0x106c1e480390082 0x1cc18c85df0042 0x1bc03a84c50976 0xfc055808e8073)) (q (w 0xd7404380cd0556 0x11201cc0390976 0x131401c806f00d2 0x34141403f80ea) (w 0x11607f84c4801b 0x28c053848f001a 0x3603780e1019a 0x28c195811b01dd))) (q (q (w 0x3406680d10056 0x3601f803900de 0x7240fc80ab00c5 0xfe00584ae8073) (w 0xf041a8400d801a 0x14a031c15b01ce 0x14e01283e90206 0x6ac0c7804904c5)) (q (w 0xd3c0ef839c8093 0x109c024822b00a6 0x15c09381250b46 0x10dc1f483b9041a) (w 0x22407180ab078a 0x72409d808d004a 0x1d407d835d01c2 0xa4262800b095e))))) (q (q (q (q (w 0xa8c02e4049801a 0x22c13882770bae 0x14e010840f089a 0x8420282b901de) (w 0x38402486290276 0x131400584af00ea 0xba024c00d0052 0x48c026805d8376)) (q (w 0xf141dc820d00ae 0x72404680250112 0x12bc03a80fb01c2 0x12ec01484c50016) (w 0x12602484a5001a 0x14aa026c20d0515 0x9c42eb82970612 0x102419481a90582))) (q (q (w 0x18c17585a3052a 0x38c0558015024e 0x103c26880750146 0x131401283e90042) (w 0x1d408783190052 0xa426280210792 0x12bc252804906ba 0x43a02bc00b001a)) (q (w 0x841e480570c6e 0x131400584af00ea 0x15e252800d0052 0x1294036826f06d1) (w 0xa440058021080a 0x136a024c04900ae 0x55403d81f3041a 0xcc0d381a50246)))) (q (q (q (w 0xf1403a80fb025e 0x131401283b9011a 0x15e00584af0052 0x38c15c830b00a5) (w 0x84202805d00ae 0x131400584af01c2 0x12ec024800d0052 0xa2409484ce801b)) (q (w 0x56c25781c905ee 0x941f4808d078a 0x126005800d09a2 0x6bc0d681c50109) (w 0x134426782550252 0x941f4808d078a 0xf242c7803d00ea 0x712029c4a50042))) (q (q (w 0xfa02ec1af035a 0x12416a84c500a6 0x340058357094a 0x18e09a84ce80a7) (w 0xfac03d406d82b6 0x1be12a81290356 0x38c11f823b099e 0xfa404683c500da)) (q (w 0x2c25780fb004a 0x14c036c4af00ea 0xd5c00582d5098a 0x129402484d1001a) (w 0x50c02d823e80a7 0x12ac07081090412 0x124268800b04a2 0x35a024c053094a)))))))) (q (q (q (q (q (q (q (w 0x1cc0fa815b00ba 0x12431b80cd0286 0x12602984a509a2 0x124014806d0989) (w 0x1344006800b094a 0x14e00684ce8093 0xe7c1ce82db0589 0x1024029834d00b7)) (q (w 0x10dc03a80730b46 0x72405580ad011a 0xe3c0ac811480db 0xe41a6839d0232) (w 0x7e40428005077e 0xf140c6806d010e 0x724055808d086e 0x1416a8050800b))) (q (q (w 0x12426883570016 0x1631b800d007e 0x16c01cc34d099d 0xb540e48001080e) (w 0x23421b800b0632 0xb8c2954001898a 0x364015830f061a 0x1cc00080cd0992)) (q (w 0x142b780cd00e2 0x841e484d106ae 0x34a000c00d007e 0xdc1948159052a) (w 0xd341cf839d0582 0x12bc01484c50392 0x1605580a30016 0x145c2eb82cb0599)))) (q (q (q (w 0x2c2578029098a 0x103c2688357000a 0x23421b83c50042 0x14c051800d0002) (w 0x6ec23640058c6e 0x4002810100ae 0x39415c40018092 0x1614a8021080a)) (q (w 0x21c04281910b35 0xf142ef8435000a 0x171c02981c9011a 0x400682c70146) (w 0x3c0b8817a800b 0x3e00682c70002 0x46c01bc32b01a1 0x3c0518097008a))) (q (q (w 0x5e404c400f8016 0xc1f9819b00e2 0x841e48055095e 0xde40c6800f019a) (w 0x16da001c00b0002 0x33403480930332 0x3c006800b0006 0x3b2001c00b012e)) (q (w 0x1600184a5000a 0x8b40d580af04c5 0x1ac0aa820d022e 0xa241ee846501ca) (w 0x139426381b1010a 0xf14252800b015a 0xb1c01283e9011a 0x1407681c9001a))))) (q (q (q (q (w 0x600184a50002 0x16114805d040d 0x3b4051809b0555 0x1fc107809e801f) (w 0x8b41148157035e 0xf140728073026a 0x3426384e5011a 0x12024c0ad0016)) (q (w 0x1240438085007a 0x2c05684e5098e 0x941f4808d078a 0x400780ed001a) (w 0xd1a000c003094a 0x28c128860904fa 0xaa002c4a501c2 0x14076400f861e))) (q (q (w 0x177c010841b080a 0x4001800b094a 0x103c08884ce8003 0xa426280750042) (w 0x400584af0007 0x1d40134001801a 0x600084ba800b 0x8b40bb83bf02c1)) (q (w 0x1c403980e5026a 0x9e000849e801b 0x11ba01ec3bb018d 0x84289857900f2) (w 0x60228001093e 0xaa024c61b0991 0x9c08680518866 0xd4c07340018002)))) (q (q (q (w 0x23421b839f0582 0x10ac1b9836280a7 0x6ec2524057811a 0x32407e84c880b7) (w 0x1ae0b784a480bb 0x1292036c16d0949 0xb6425240718a5e 0x1e627b84a480e7)) (q (w 0x129203dc5db0949 0x63403b407f849a 0x2262cf84a480ef 0x1292047c24b0949) (w 0x7fc252409381f2 0x2660c284a4812f 0x129204dc6130949 0xec252409f842a))) (q (q (w 0x11e02384a48077 0x1292053c3a50949 0xa426240ab8816 0x2c0238057015b) (w 0x11e26780270002 0x407d80ab004d 0x134400080ad00ba 0x8ec0374057808e)) (q (w 0x3dc0518069047e 0xfa409a803301ea 0x133c0ad802507e2 0x11c26880570976) (w 0x11e00080fb004e 0x274217821b06fd 0xdbc045405782b6 0x11b202ec51705e6)))))) (q (q (q (q (q (w 0x123c08280fb017a 0x3cc034805c80df 0x174059806e80bb 0x9c056802901f6) (w 0x176000808d0a3a 0xf41a580490521 0x2b407d808d086e 0x12ec01380470002)) (q (w 0x15a01ec4d100ba 0x54091817d0696 0x3ec04d86110066 0x12ec01380470052) (w 0xf401283e906f2 0x37200ac00100ba 0x2b402e801503d2 0x89c000c03f0002))) (q (q (w 0x4163809e802b 0x22414f8278804f 0x97c090852900f6 0x9c000806b00be) (w 0xad40528264804f 0xe4029403d868e 0x405c80430386 0x12bc01e849e8073)) (q (w 0x106c1a680e70ae2 0x10b401284f5009e 0x3e267800f0142 0x3c01ec0930b65) (w 0x5542688039091e 0x20c00040398002 0x21c02c815c807f 0x5dc0ce803300aa)))) (q (q (q (w 0xe5c09180070356 0xdcc0548571093e 0x13d40278435069a 0x54050842d004a) (w 0x2003c00f099e 0x123c003800f807a 0x9c01c84d1007e 0xe60e88000800f)) (q (w 0x201ec23d0001 0x2e400040478182 0x13e05f80008093 0x2029c0bb0001) (w 0x2c40004057816a 0x176120800080b3 0x2035c2330001 0x8d4000406f846e))) (q (q (w 0x20e11c800080f7 0x2036c06d0001 0x5ac000408982d2 0x1c603880008117) (w 0x2046c4230001 0x1554000407380e6 0x1e603c80008127 0x204dc2490001)) (q (w 0x604000407f80fe 0x27e27d8000813b 0x2050c2a50001 0xbc400040a58312) (w 0x2ae0e780008153 0x2047c08f0001 0x17c000406180c2 0x2be16b800080bf))))) (q (q (q (q (w 0x2058c2310001 0x97c00040b384b2 0x26604c8000816b 0x201dc03b0001) (w 0xc5c00040438086 0x601180008173 0x282006c0150019 0xc8a00ac2950656)) (q (w 0x9cc0cc83b1059e 0x1c013835703ce 0x3140074007808a 0x1b401f86248047) (w 0x11ba003c00b000e 0x2ac24740278226 0x2ee0f480d08143 0x2ae03680070156))) (q (q (w 0x1b405580230141 0x154019803a8047 0x28c01284f5093e 0xb4078403b8046) (w 0x33401084150992 0x1c01d849f095e 0x127a003c0230146 0x2c00384af0006)) (q (w 0x1b404140038132 0xd1c01381e8800f 0x9e03680928047 0xe401380a70241) (w 0xc0368073000e 0x182013c047000f 0xf4090401b8036 0xb6003801b00be)))) (q (q (q (w 0x1a4182801100c9 0x16c03f849f019a 0xd9c1c9826b056e 0x47c0f2807900e2) (w 0x1ac05280b10136 0x6c016808f0152 0x9c1dd806d0146 0xc1c3014011800e)) (q (w 0x8c237802b0446 0x84289805b0a4e 0xcc04a809700d2 0x3340488055098a) (w 0x1b400380a30006 0x10541e480270542 0x4624f80110042 0x1c0088057001d))) (q (q (w 0x2d402f8120800f 0x1b40038003014e 0x18a001c0990016 0xc257849f0082) (w 0x45c30a400782aa 0x1c057400f844a 0x21c0068054800f 0x133c02080210792)) (q (w 0x21c03480b6801b 0x127c0438075098a 0x4624f80030082 0x6e26485170b31) (w 0x460058011095d 0x48c1428383045d 0x70c05c80850672 0x124021803f00ba))))))) (q (q (q (q (w 0x181c257802901f6 0x941f884af00ea 0x6a011c011015a 0x8420784af00ea) (w 0x8c00dc029015a 0x22403b40238022 0x8c0148607007e 0x4400d80030022)) (q (w 0x12bc00280ac8037 0x6c00380a30006 0x1624f800b0022 0x142003c01d015d) (w 0x46022800502ca 0x4402780590175 0x2c0034011800a 0x4407d800501ea))) (q (q (w 0x24a002c00500a6 0x4c02840078112 0x600280008023 0x6409082570c15) (w 0x2cc0378093003e 0x66402382e5011a 0x4e0088117000a 0x11c00cc0b30241)) (q (w 0x174033401b800a 0x16c40ec8009001e 0x11c05980070036 0x45c00580050102) (w 0xd2003c0130022 0x17440cc808d052a 0x2600280070006 0x101406e80150571)))) (q (q (q (w 0x131402285b30042 0xc00385d10012 0xde40068002800f 0x2c00084af093e) (w 0x28c04580188003 0x10403a8005025e 0x2c25780ad0006 0x189402e81d9093e)) (q (w 0x2004c0110002 0x2ea000c009005e 0x45c03e4009800e 0x12c08e805d0022) (w 0x127c02280050006 0x1894004c009000e 0x70c026809c801b 0x14059807b0242))) (q (q (w 0xc400881d9022e 0xf2425780ad00ea 0x2401283f10042 0x3402e80030016) (w 0x1c00b4005893e 0x1400185d10002 0x7c01b83268003 0x44086804f01ea)) (q (w 0x404f80bb0002 0x123c082846c8007 0x4086809f017a 0x2b2002c0030022) (w 0x1404f81e901ba 0x10006 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2571060 : (runProg 5 (evenMask 217) (s2571060,get4 s2571060 0) p2571060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h48 h55 h56 h59 h61 h62 h67 h73 h95 h96 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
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
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u60 := (R (R (R Z4167 u62 62) u124 124) u126 126)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2571060 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z1375,Z3680,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R (R Z564 u67 67) u73 73),(R u98 Z1826 98),Z3937,(R (R Z564 u67 67) u73 73)⟩,⟨(R u48 Z786 48),(R (R Z2219 u111 111) u123 123),(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R u82 Z1107 82),Z2733,(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1428,Z3762,(R u69 (R u65 Z237 65) 69)⟩,⟨Z617,(R (R Z1899 u97 97) u103 103),Z4017,Z617⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2302 u47 47) u61 61),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2958,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z320 39),(R u96 Z1529 96),Z3860,(R u39 Z320 39)⟩,⟨(R u69 Z664 69),Z2064,Z4119,(R u69 Z664 69)⟩,⟨(R u18 Z972 18),(R (R Z2379 u112 112) u126 126),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1231 u120 120),Z3327,(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨Z497,(R u128 (R u96 Z1652 96) 128),Z3902,Z497⟩,⟨Z724,(R u98 Z2148 98),Z724,Z724⟩,⟨(R (R Z1048 u5 5) u17 17),(R (R Z2616 u55 55) u59 59),(R (R Z1048 u5 5) u17 17),(R (R Z1048 u5 5) u17 17)⟩,⟨(R u82 Z1316 82),Z3524,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1392 u95 95) u123 123),Z3706,Z184⟩,⟨Z595,(R u98 Z1836 98),Z3950,Z595⟩,⟨Z804,(R u48 Z2224 48),Z804,Z804⟩,⟨(R u82 Z1120 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u69 Z275 69),Z1464,Z3784,(R u69 Z275 69)⟩,⟨Z624,(R u98 Z1936 98),Z4039,Z624⟩,⟨Z935,(R (R Z2328 u111 111) u125 125),Z935,Z935⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2964 u123 123) u125 125),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z351 u67 67) u103 103),(R u63 Z1566 63),Z3875,(R (R Z351 u67 67) u103 103)⟩,⟨Z693,Z2091,(R (R Z4132 u62 62) u126 126),Z693⟩,⟨(R u82 Z999 82),(R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1248,Z3337,Z1248,Z1248⟩⟩,⟨⟨Z512,(R u98 Z1736 98),Z3913,Z512⟩,⟨(R Z748 u47 47),(R u98 Z2157 98),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u69 Z1057 69),(R (R Z2641 u119 119) u123 123),(R u69 Z1057 69),(R u69 Z1057 69)⟩,⟨(R u82 Z1325 82),Z3543,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u60 Z1403 60),Z3733,(R (R Z191 u66 66) u67 67)⟩,⟨Z605,(R u98 Z1841 98),Z3963,Z605⟩,⟨Z814,(R u60 (R u48 Z2242 48) 60),Z814,Z814⟩,⟨Z1135,(R (R (R Z2801 u114 114) u120 120) u126 126),Z1135,Z1135⟩⟩,⟨⟨Z288,(R Z1473 u61 61),Z3806,Z288⟩,⟨Z647,(R u98 Z1948 98),Z4054,Z647⟩,⟨Z950,(R u48 Z2333 48),Z950,Z950⟩,⟨(R u56 Z1192 56),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨Z400,(R u63 Z1572 63),Z3883,Z400⟩,⟨Z715,(R (R Z2112 u73 73) u97 97),(R (R Z4161 u62 62) u126 126),Z715⟩,⟨(R u82 Z1012 82),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1268,Z3460,Z1268,Z1268⟩⟩,⟨⟨Z524,(R u39 Z1751 39),Z3919,Z524⟩,⟨Z752,Z2170,Z752,Z752⟩,⟨(R u69 Z1065 69),Z2647,(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨Z1337,Z3579,Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u96 Z1421 96),Z3756,(R u69 (R u65 Z227 65) 69)⟩,⟨Z612,(R u39 Z1866 39),Z3971,Z612⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2276,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1154 u55 55),Z2912,(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1499 u95 95) u125 125),Z3830,(R u39 Z309 39)⟩,⟨Z654,(R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55),Z4062,Z654⟩,⟨(R (R Z966 u67 67) u81 81),Z2362,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u96 Z1213 96),Z3317,(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨(R u1 Z417 1),(R u128 (R u96 Z1648 96) 128),Z3895,(R u1 Z417 1)⟩,⟨Z720,(R u34 Z2122 34),Z720,Z720⟩,⟨Z1032,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1032,Z1032⟩,⟨(R (R Z1286 u73 73) u81 81),Z3489,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z545,(R u39 Z1765 39),Z3929,Z545⟩,⟨(R (R Z776 u95 95) u111 111),Z2200,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),Z2700,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R Z1364 u59 59),Z3613,(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1381,Z3684,(R u1 Z99 1)⟩,⟨Z565,(R u98 Z1827 98),(R (R Z3939 u62 62) u126 126),Z565⟩,⟨(R u48 Z790 48),(R (R Z2221 u111 111) u123 123),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R u82 Z1109 82),Z2745,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u96 Z1432 96),Z3763,(R u69 (R u65 Z238 65) 69)⟩,⟨Z618,(R u34 Z1910 34),Z4018,Z618⟩,⟨Z917,(R (R Z2323 u111 111) u125 125),Z917,Z917⟩,⟨(R Z1178 u119 119),(R (R Z2959 u123 123) u125 125),(R Z1178 u119 119),(R Z1178 u119 119)⟩⟩,⟨⟨(R u69 Z328 69),(R u96 Z1538 96),Z3861,(R u69 Z328 69)⟩,⟨(R Z667 u73 73),Z2076,Z4121,(R Z667 u73 73)⟩,⟨(R u18 Z981 18),(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1235,Z3328,Z1235,Z1235⟩⟩,⟨⟨Z498,(R u96 (R Z1653 u95 95) 96),Z3907,Z498⟩,⟨Z726,(R u98 Z2151 98),Z726,Z726⟩,⟨Z1051,(R (R Z2619 u55 55) u59 59),Z1051,Z1051⟩,⟨(R u82 Z1319 82),Z3536,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1393 u95 95) u123 123),Z3716,Z185⟩,⟨Z599,(R u98 Z1838 98),Z3951,Z599⟩,⟨(R u96 Z806 96),(R u60 (R u48 Z2229 48) 60),(R u96 Z806 96),(R u96 Z806 96)⟩,⟨Z1126,(R (R Z2752 u119 119) u125 125),Z1126,Z1126⟩⟩,⟨⟨(R u69 Z281 69),(R Z1469 u61 61),Z3787,(R u69 Z281 69)⟩,⟨Z630,(R u98 Z1937 98),Z4040,Z630⟩,⟨Z937,Z2329,Z937,Z937⟩,⟨Z1182,Z2965,Z1182,Z1182⟩⟩,⟨⟨Z356,(R u63 Z1568 63),Z3880,Z356⟩,⟨Z703,Z2093,Z4153,Z703⟩,⟨(R u82 Z1000 82),Z2488,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1259 u17 17),Z3339,(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨Z518,(R u98 Z1739 98),Z3915,Z518⟩,⟨(R Z749 u47 47),(R u98 Z2158 98),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1058,(R (R Z2642 u119 119) u123 123),Z1058,Z1058⟩,⟨(R u82 Z1329 82),Z3546,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u60 Z1410 60),Z3735,(R u69 (R u65 Z221 65) 69)⟩,⟨Z606,Z1850,Z3964,Z606⟩,⟨(R u96 Z815 96),Z2253,(R u96 Z815 96),(R u96 Z815 96)⟩,⟨Z1141,(R (R (R Z2805 u114 114) u120 120) u126 126),Z1141,Z1141⟩⟩,⟨⟨Z300,(R (R Z1495 u95 95) u125 125),Z3823,Z300⟩,⟨Z648,Z1955,Z4055,Z648⟩,⟨Z952,(R u48 Z2342 48),Z952,Z952⟩,⟨(R Z1203 u32 32),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R Z1203 u32 32),(R Z1203 u32 32)⟩⟩,⟨⟨Z401,(R u63 Z1573 63),Z3884,Z401⟩,⟨Z716,(R (R Z2114 u73 73) u97 97),(R (R Z4166 u62 62) u126 126),Z716⟩,⟨Z1021,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1021,Z1021⟩,⟨Z1274,Z3465,Z1274,Z1274⟩⟩,⟨⟨Z529,(R u39 Z1752 39),Z3922,Z529⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2193 u47 47) u59 59),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u69 Z1069 69),(R u60 (R u56 Z2652 56) 60),(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨Z1341,Z3582,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1423,Z3758,(R u69 (R u65 Z231 65) 69)⟩,⟨Z614,(R u69 Z1887 69),Z3975,Z614⟩,⟨(R u82 Z906 82),(R (R Z2297 u47 47) u61 61),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1155 u55 55),Z2920,(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨(R u39 Z310 39),Z1500,Z3831,(R u39 Z310 39)⟩,⟨(R u69 Z658 69),(R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55),(R (R Z4064 u62 62) u126 126),(R u69 Z658 69)⟩,⟨(R (R Z967 u67 67) u81 81),Z2364,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u96 Z1216 96),Z3318,(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨(R u1 Z420 1),(R u96 Z1649 96),Z3896,(R u1 Z420 1)⟩,⟨Z721,(R u34 Z2125 34),Z721,Z721⟩,⟨Z1038,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1038,Z1038⟩,⟨(R (R Z1287 u73 73) u81 81),Z3495,(R (R Z1287 u73 73) u81 81),(R (R Z1287 u73 73) u81 81)⟩⟩,⟨⟨Z548,Z1780,Z3930,Z548⟩,⟨Z777,Z2205,Z777,Z777⟩,⟨(R u18 Z1089 18),Z2706,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R Z1366 u59 59),Z3620,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z1389 u95 95) u123 123),Z3686,(R u1 Z100 1)⟩,⟨Z593,(R u98 Z1828 98),Z3940,Z593⟩,⟨(R u48 Z792 48),(R (R Z2222 u111 111) u123 123),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R u82 Z1113 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u96 Z1437 96),Z3764,(R u69 (R u65 Z239 65) 69)⟩,⟨Z619,(R u34 Z1924 34),(R (R Z4033 u62 62) u126 126),Z619⟩,⟨Z922,(R (R Z2325 u111 111) u125 125),Z922,Z922⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2960 u123 123) u125 125),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z329 69),(R u96 Z1540 96),Z3866,(R u69 Z329 69)⟩,⟨Z671,(R Z2086 u33 33),(R (R Z4123 u62 62) u126 126),Z671⟩,⟨(R u82 Z997 82),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1236,Z3333,Z1236,Z1236⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3908,(R (R Z509 u66 66) u73 73)⟩,⟨Z735,(R u98 Z2152 98),Z735,Z735⟩,⟨(R u69 Z1052 69),(R (R Z2620 u55 55) u59 59),(R u69 Z1052 69),(R u69 Z1052 69)⟩,⟨(R u82 Z1322 82),Z3540,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨Z187,Z1394,Z3719,Z187⟩,⟨Z600,(R u98 Z1839 98),Z3956,Z600⟩,⟨(R u96 Z809 96),(R u60 (R u48 Z2235 48) 60),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1129,Z2753,Z1129,Z1129⟩⟩,⟨⟨(R u69 Z282 69),(R Z1470 u61 61),Z3789,(R u69 Z282 69)⟩,⟨Z634,(R u98 Z1942 98),Z4045,Z634⟩,⟨(R Z940 u17 17),(R u48 Z2330 48),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u56 Z1186 56),(R u60 Z2968 60),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨Z391,(R u63 Z1569 63),Z3881,Z391⟩,⟨Z704,Z2096,Z4155,Z704⟩,⟨(R u82 Z1008 82),Z2499,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1262,Z3341,Z1262,Z1262⟩⟩,⟨⟨Z519,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3917 u62 62) u126 126),Z519⟩,⟨(R Z750 u47 47),(R u98 Z2160 98),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u69 Z1063 69),(R (R Z2645 u119 119) u123 123),(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨(R u82 Z1331 82),Z3560,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u60 Z1414 60),Z3739,(R u69 (R u65 Z225 65) 69)⟩,⟨Z607,Z1852,Z3965,Z607⟩,⟨(R u96 Z817 96),Z2258,(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R Z1151 u55 55),(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),(R Z1151 u55 55),(R Z1151 u55 55)⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z1496 u95 95) u125 125),Z3826,(R u39 Z307 39)⟩,⟨(R u69 Z652 69),(R u39 Z1971 39),Z4059,(R u69 Z652 69)⟩,⟨Z961,(R u48 Z2344 48),Z961,Z961⟩,⟨(R u96 Z1210 96),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨Z403,(R u128 (R u96 Z1645 96) 128),Z3885,Z403⟩,⟨Z718,(R (R Z2115 u73 73) u97 97),Z718,Z718⟩,⟨Z1023,Z2525,Z1023,Z1023⟩,⟨(R (R Z1282 u73 73) u81 81),Z3467,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z531,(R u39 Z1763 39),Z3923,Z531⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2195 u47 47) u59 59),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R Z1071 u81 81),Z2683,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z1355,Z3591,Z1355,Z1355⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u96 Z1425 96),Z3760,(R u69 (R u65 Z232 65) 69)⟩,⟨Z615,(R u69 Z1888 69),Z3976,Z615⟩,⟨(R u82 Z907 82),(R (R Z2299 u47 47) u61 61),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1161,(R (R Z2934 u59 59) u61 61),Z1161,Z1161⟩⟩,⟨⟨Z317,(R u96 Z1527 96),Z3837,Z317⟩,⟨(R u69 Z659 69),(R (R (R Z2061 u103 103) u112 112) u120 120),Z4114,(R u69 Z659 69)⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2376 u112 112) u126 126),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u96 Z1222 96),Z3323,(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z424 1),(R u128 (R u96 Z1650 96) 128),Z3897,(R u1 Z424 1)⟩,⟨Z722,(R u34 Z2128 34),Z722,Z722⟩,⟨(R (R Z1044 u5 5) u17 17),Z2594,(R (R Z1044 u5 5) u17 17),(R (R Z1044 u5 5) u17 17)⟩,⟨(R u18 Z1293 18),Z3496,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨Z557,(R (R (R Z1794 u67 67) u97 97) u103 103),Z3934,Z557⟩,⟨(R u48 Z781 48),Z2211,(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R u18 Z1094 18),(R (R Z2722 u55 55) u61 61),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R Z1367 u59 59),Z3632,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z1390 u95 95) u123 123),Z3703,(R u1 Z104 1)⟩,⟨Z594,(R u98 Z1829 98),Z3945,Z594⟩,⟨(R u48 Z795 48),Z2223,(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R u82 Z1115 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u69 Z244 69),Z1447,Z3774,(R u69 Z244 69)⟩,⟨Z621,(R u98 Z1932 98),Z4034,Z621⟩,⟨Z934,(R (R Z2326 u111 111) u125 125),Z934,Z934⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2961 u123 123) u125 125),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z340 69),(R Z1551 u126 126),Z3868,(R u69 Z340 69)⟩,⟨Z692,(R Z2089 u33 33),Z4127,Z692⟩,⟨(R u82 Z998 82),(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1247,Z3335,Z1247,Z1247⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1735 98),Z3912,(R (R Z510 u66 66) u73 73)⟩,⟨(R Z747 u47 47),(R u98 Z2154 98),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1053,Z2636,Z1053,Z1053⟩,⟨(R u82 Z1323 82),Z3542,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u60 Z1398 60),Z3722,(R (R Z190 u66 66) u67 67)⟩,⟨Z601,(R u98 Z1840 98),(R (R Z3960 u62 62) u126 126),Z601⟩,⟨(R u96 Z811 96),(R u60 (R u48 Z2240 48) 60),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1130,(R u56 Z2757 56),Z1130,Z1130⟩⟩,⟨⟨Z287,(R Z1471 u61 61),Z3803,Z287⟩,⟨(R u69 Z646 69),(R u98 Z1943 98),(R (R Z4049 u62 62) u126 126),(R u69 Z646 69)⟩,⟨Z948,(R u48 Z2331 48),Z948,Z948⟩,⟨(R u56 Z1189 56),(R (R (R Z3012 u114 114) u124 124) u126 126),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z398,(R u63 Z1571 63),Z3882,Z398⟩,⟨Z714,Z2102,(R (R Z4157 u62 62) u126 126),Z714⟩,⟨(R u82 Z1009 82),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1265,Z3458,Z1265,Z1265⟩⟩,⟨⟨Z522,Z1746,Z3918,Z522⟩,⟨Z751,(R u98 Z2161 98),Z751,Z751⟩,⟨Z1064,(R (R Z2646 u119 119) u123 123),Z1064,Z1064⟩,⟨(R u82 Z1332 82),Z3575,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z1415 u32 32),Z3749,(R u69 (R u65 Z226 65) 69)⟩,⟨Z611,(R u39 Z1855 39),Z3970,Z611⟩,⟨(R u96 Z820 96),(R (R Z2275 u112 112) u124 124),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R Z1153 u55 55),(R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64),(R Z1153 u55 55),(R Z1153 u55 55)⟩⟩,⟨⟨Z308,(R (R Z1497 u95 95) u125 125),Z3829,Z308⟩,⟨(R u69 Z653 69),(R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55),Z4060,(R u69 Z653 69)⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2354 u62 62),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z1211,(R (R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63) u64 64),Z1211,Z1211⟩⟩,⟨⟨Z405,(R u128 (R u96 Z1647 96) 128),Z3886,Z405⟩,⟨Z719,(R u34 Z2119 34),Z719,Z719⟩,⟨Z1025,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1025,Z1025⟩,⟨(R (R Z1285 u73 73) u81 81),Z3488,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z544,(R u39 Z1764 39),Z3924,Z544⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2196 u47 47) u59 59),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z1077 18),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R Z1363 u59 59),Z3596,(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u96 Z1426 96),Z3761,(R u69 (R u65 Z233 65) 69)⟩,⟨Z616,(R u69 Z1898 69),(R (R Z3980 u62 62) u126 126),Z616⟩,⟨(R u82 Z910 82),(R (R Z2300 u47 47) u61 61),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),(R (R Z2938 u59 59) u61 61),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u39 Z318 39),(R u96 Z1528 96),Z3858,(R u39 Z318 39)⟩,⟨Z660,(R (R (R Z2062 u103 103) u112 112) u120 120),Z4118,Z660⟩,⟨Z970,(R (R Z2378 u112 112) u126 126),Z970,Z970⟩,⟨(R u96 Z1225 96),Z3325,(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨Z460,(R u128 (R u96 Z1651 96) 128),Z3901,Z460⟩,⟨Z723,(R u98 Z2145 98),Z723,Z723⟩,⟨(R (R Z1046 u5 5) u17 17),(R (R Z2615 u55 55) u59 59),(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨(R u18 Z1303 18),Z3505,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R (R Z1795 u67 67) u97 97) u103 103),Z3935,(R (R Z559 u67 67) u73 73)⟩,⟨(R u48 Z784 48),(R (R Z2217 u111 111) u123 123),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R u82 Z1103 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1369,Z3641,Z1369,Z1369⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2571060 ok2571060)
