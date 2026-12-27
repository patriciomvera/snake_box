import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 16241942642) (lf 548871) (lf 548871)) (lf 1360112928808026126) (lf 1540278906820018198) (lf 3473719)) (node (lf 11745222791) (lf 1396146124410372118) (lf 958565) (lf 3408231)) (node (lf 1269787) (lf 138551150198940) (lf 132507057856689) (lf 85772107743256)) (node (lf 434221) (lf 7315497035) (lf 139104664527069) (lf 128654538260526))) (node (node (node (lf 79187223900077411688054791) (lf 786518) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 62126769446957) (lf 103972048106303450790821912) (lf 3408193)) (node (lf 10403094675) (lf 66524816023577) (lf 66528037642313) (lf 3375473)) (node (lf 33537319477275) (lf 581699) (lf 134706483585203) (lf 133051108442136)) (node (lf 100617059360903) (lf 7583948877) (lf 8657838145) (lf 131953610063926))) (node (node (node (lf 1812062219) (lf 827488) (lf 1812062219) (lf 1812062219)) (lf 63225610018867) (lf 53332555817045) (lf 3490127)) (node (lf 30238247673863) (lf 32439015923739) (lf 1630362445917470762) (lf 3449251)) (node (lf 1319063) (lf 1745101) (lf 112434676557187076642734132) (lf 128653330300956)) (node (lf 32438747504683) (lf 63228026200147) (lf 3211543) (lf 136351925076026))) (node (node (node (lf 112709673787531) (lf 136354877866086) (lf 112709673787531) (lf 112709673787531)) (lf 3825639475) (lf 6510321697) (lf 3490139)) (node (lf 31338296188951) (lf 68723839311931) (lf 110016382146554406048989228) (lf 100065222246416)) (node (lf 53330676293649) (lf 598025) (lf 13872528070710125068344) (lf 15704342563)) (node (lf 1053944579064422538) (lf 14832804051) (lf 3162407) (lf 1597518)))) (node (node (node (node (lf 1204359) (lf 16913031292) (lf 1204359) (lf 1204359)) (lf 96218744414351) (lf 48934106603545) (lf 3277113)) (node (lf 3288473615) (lf 101167352135830) (lf 1612345848116297766) (lf 3539303)) (node (lf 50031738707987) (lf 35738222010401) (lf 16175136944) (lf 102264782405656)) (node (lf 56628540203047) (lf 14832738507) (lf 139104597278908) (lf 138550143057966))) (node (node (node (lf 13355835527) (lf 16107044950) (lf 13355835527) (lf 13355835527)) (lf 11879702673) (lf 136354006204616) (lf 3522881)) (node (lf 14161207443) (lf 136902151184567) (lf 136905372803303) (lf 3391859)) (node (lf 103914386186389) (lf 1630403) (lf 1099011914909499570) (lf 95667980976156)) (node (lf 1450151) (lf 6510206993) (lf 3227907) (lf 105565599039546))) (node (node (node (lf 5033385995) (lf 16241279072) (lf 5033385995) (lf 5033385995)) (lf 63225610002451) (lf 68725718605901) (lf 3359063)) (node (lf 47832446984199) (lf 1414162721943142426) (lf 130307900334251) (lf 3391869)) (node (lf 1237135) (lf 56630687899719) (lf 139104933028053) (lf 138548935098396)) (node (lf 58827831894059) (lf 102157552558725185994768402) (lf 3244315) (lf 12885540928))) (node (node (node (lf 112160656171146) (lf 136355146301546) (lf 112160656171146) (lf 112160656171146)) (lf 3825639445) (lf 1859683) (lf 3375457)) (node (lf 84628054252200188107210760) (lf 68723570860061) (lf 132507057873101) (lf 13087408144)) (node (lf 12953329821) (lf 15638143177) (lf 136904835801273) (lf 16912449571)) (node (lf 4094042157) (lf 16443449557) (lf 3359023) (lf 1597530)))) (node (node (node (node (lf 1597587) (lf 827470) (lf 1597587) (lf 1597587)) (lf 96218677297294) (lf 66526426882121) (lf 3440955)) (node (lf 792721505079378056) (lf 35737953558581) (lf 127558852821190) (lf 3391851)) (node (lf 10537361547) (lf 11806492703664571351072) (lf 64329148555315) (lf 10201186328)) (node (lf 10847144907794593103878) (lf 14832738445) (lf 8658067569) (lf 13087719478))) (node (node (node (lf 7305658333200028598407) (lf 786522) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849681) (lf 51133398212635) (lf 3227973)) (node (lf 7748434236364146507923) (lf 12953526425) (lf 16712016103) (lf 3178869)) (node (lf 121508719730829) (lf 598083) (lf 66528306159701) (lf 10469531676)) (node (lf 1515697) (lf 7583932433) (lf 3350935) (lf 12482953274))) (node (node (node (lf 10403045515) (lf 15704342629) (lf 10403045515) (lf 10403045515)) (lf 102816619585683) (lf 68725987057693) (lf 3490135)) (node (lf 100615582834835) (lf 103366643826858) (lf 129207784521898) (lf 3408255)) (node (lf 35736342732825) (lf 98531217785703672605851654) (lf 138555110105300) (lf 12885426211)) (node (lf 90068884478223274941366282) (lf 5973385299) (lf 3490077) (lf 12885729344))) (node (node (node (lf 43433863536651) (lf 138554572243056) (lf 43433863536651) (lf 43433863536651)) (lf 1499191) (lf 106994141370980030466244642) (lf 3514795)) (node (lf 119307280507017) (lf 95509714816837451367415836) (lf 138554371817676) (lf 9664462864)) (node (lf 88521223381137) (lf 58829979639883) (lf 136904768684216) (lf 11677491246)) (node (lf 1433647) (lf 16443416725) (lf 3522863) (lf 1597541)))) (node (node (node (node (lf 2617368583) (lf 16241279054) (lf 2617368583) (lf 2617368583)) (lf 35737416622097) (lf 53332287332377) (lf 3277117)) (node (lf 5570224147) (lf 66524816023607) (lf 127008761233574) (lf 3244397)) (node (lf 12550627475) (lf 106115490054320) (lf 1666395641519816754) (lf 10201374744)) (node (lf 15503581351) (lf 5302181903) (lf 8658034785) (lf 12214599734))) (node (node (node (lf 10268778631) (lf 16107044954) (lf 10268778631) (lf 10268778631)) (lf 132504104607889) (lf 1558296054712647706) (lf 3211591)) (node (lf 116558702747794) (lf 1531963) (lf 16712016073) (lf 3252619)) (node (lf 8117414157133615939724) (lf 1679555) (lf 68727597867093) (lf 10469720092)) (node (lf 1908921) (lf 12396716473472743178256) (lf 3547567) (lf 126456320278586))) (node (node (node (lf 13624369291) (lf 16912449637) (lf 13624369291) (lf 13624369291)) (lf 102266796662930) (lf 138553297895628) (lf 3359067)) (node (lf 12282159251) (lf 1548349) (lf 68726792478797) (lf 3539327)) (node (lf 53330676293661) (lf 598087) (lf 66528305946681) (lf 704547)) (node (lf 129205167022219) (lf 5973385237) (lf 3227941) (lf 133053792796736))) (node (node (lf 9731956871) (lf 30239992635415) (lf 133056612294850) (lf 3260771)) (node (lf 7969714099905612644488) (lf 139100906021021) (lf 62129722695729) (lf 131951059927056)) (node (lf 319523) (lf 129206375243915) (lf 14020102025498824900700) (lf 11677679662)) (node (lf 25841409253391) (lf 1540279456911474758) (lf 3309875) (lf 15705071722))))) (node (node (node (node (node (lf 548875) (lf 16643981379) (lf 548875) (lf 548875)) (lf 97318524510375) (lf 1777753) (lf 3506487)) (node (lf 783705509597364358) (lf 101717107957911) (lf 1892455) (lf 3424615)) (node (lf 32437539397651) (lf 138551351550108) (lf 16175169768) (lf 10200834072)) (node (lf 1315106070263595042) (lf 761933) (lf 139104664527037) (lf 131953073193006))) (node (node (node (lf 11208302727) (lf 827478) (lf 11208302727) (lf 11208302727)) (lf 62126769446929) (lf 103972048137830297449857048) (lf 3440961)) (node (lf 12013707411) (lf 11511308765289750364184) (lf 13282160193960349040712) (lf 3457393)) (node (lf 51129505521691) (lf 614467) (lf 134156727894226) (lf 136349643374616)) (node (lf 127005875364007) (lf 6510207049) (lf 3162371) (lf 133053121708086))) (node (node (node (lf 2885804043) (lf 15435874400) (lf 2885804043) (lf 2885804043)) (lf 63225878454323) (lf 53332555817037) (lf 3244369)) (node (lf 47830433718279) (lf 1414163272303001642) (lf 1630362445917274154) (lf 3187075)) (node (lf 1319055) (lf 116561924391106) (lf 139104933028083) (lf 131951865233436)) (node (lf 58827026571307) (lf 63228026216531) (lf 3277079) (lf 138550948364346))) (node (node (node (lf 112710479093899) (lf 138553901154406) (lf 112710479093899) (lf 112710479093899)) (lf 4094074931) (lf 8657838169) (lf 3539291)) (node (lf 48930482233367) (lf 68723570860085) (lf 110016824868412175078228012) (lf 102264245534736)) (node (lf 10625756950164750401552) (lf 7047159881) (lf 13872528070709319761976) (lf 16107044899)) (node (lf 3288703019) (lf 16443416787) (lf 3326247) (lf 704579)))) (node (node (node (node (lf 1597575) (lf 704590) (lf 1597575) (lf 1597575)) (lf 96768768688294) (lf 53332287348809) (lf 3309881)) (node (lf 6493974569610265067656) (lf 101167352037526) (lf 1612345848116068390) (lf 3211625)) (node (lf 50031738707979) (lf 35738221944865) (lf 132506990739632) (lf 105563317338136)) (node (lf 56628003266567) (lf 15906480331) (lf 139104060407996) (lf 102266795671606))) (node (node (node (lf 11208417415) (lf 16241279062) (lf 11208417415) (lf 11208417415)) (lf 16174686383) (lf 119311240331416) (lf 3547567)) (node (lf 12013756563) (lf 12416639129) (lf 132506789404873) (lf 3424627)) (node (lf 121506572230805) (lf 1663171) (lf 133605831098546) (lf 100066027552796)) (node (lf 1515687) (lf 7583948817) (lf 3260675) (lf 12482797626))) (node (node (node (lf 9597722763) (lf 16643981408) (lf 9597722763) (lf 9597722763)) (lf 63225878437907) (lf 68725718605853) (lf 3408215)) (node (lf 10256632912558071889926) (lf 103916399648939) (lf 129758144512202) (lf 3416479)) (node (lf 87971266216078) (lf 56630687948871) (lf 138555110105330) (lf 11677319203)) (node (lf 58827026554891) (lf 102158438002440724053245970) (lf 3326235) (lf 12885606464))) (node (node (node (lf 1171471) (lf 138554169589866) (lf 1171471) (lf 1171471)) (lf 7852204085) (lf 63229100089443) (lf 3408225)) (node (lf 84122774184073) (lf 68723839311925) (lf 139104127639757) (lf 9664315408)) (node (lf 10805780625) (lf 14564270217) (lf 136905574121688) (lf 100067235512366)) (node (lf 3288702989) (lf 14564368533) (lf 3408175) (lf 786499)))) (node (node (node (node (lf 106662426919046) (lf 15435874382) (lf 106662426919046) (lf 106662426919046)) (lf 1450033) (lf 48934106505241) (lf 3473723)) (node (lf 792721505079361672) (lf 31339772813337) (lf 127558852821158) (lf 3457387)) (node (lf 12550643867) (lf 11806492703664571285536) (lf 64329148424243) (lf 10201251864)) (node (lf 10847144912192639614982) (lf 15906480269) (lf 8658067553) (lf 12214452278))) (node (node (node (lf 1122313) (lf 827482) (lf 1122313) (lf 1122313)) (lf 12953460881) (lf 50033349713947) (lf 3293509)) (node (lf 86321931657363) (lf 16711688377) (lf 136905372803273) (lf 3277173)) (node (lf 6936696433977169445004) (lf 630851) (lf 66528306159669) (lf 13087506460)) (node (lf 1450121) (lf 7584096329) (lf 3449251) (lf 12482986042))) (node (node (node (lf 11476787339) (lf 16107044965) (lf 11476787339) (lf 11476787339)) (lf 133603213631667) (lf 105181121517887267174711324) (lf 3539287)) (node (lf 10268893319) (lf 103366643826842) (lf 1941613) (lf 3441023)) (node (lf 53328528777241) (lf 126457260597442) (lf 2039929) (lf 548899)) (node (lf 102816082649227) (lf 7852433491) (lf 3293473) (lf 126456722931776))) (node (node (node (lf 43433863536647) (lf 136355683172466) (lf 43433863536647) (lf 43433863536647)) (lf 31339772796967) (lf 133606435250403) (lf 3539297)) (node (lf 119307280490633) (lf 95509714830349899516968988) (lf 138554573168844) (lf 9664503824)) (node (lf 106113677893785) (lf 50033081278475) (lf 1121530463204868280) (lf 13087653934)) (node (lf 26941189349415) (lf 48934106587207) (lf 3244337) (lf 15435874371)))) (node (node (node (node (lf 4764852231) (lf 16643981390) (lf 4764852231) (lf 4764852231)) (lf 62126769446959) (lf 66526963769417) (lf 3326269)) (node (lf 3422773267) (lf 66524279136281) (lf 1908841) (lf 3309933)) (node (lf 12550627467) (lf 106115490054304) (lf 1666395641519685682) (lf 126454038577176)) (node (lf 12282290311) (lf 43435743043599) (lf 8658034753) (lf 12214640694))) (node (node (node (lf 10268844169) (lf 16241279066) (lf 10268844169) (lf 10268844169)) (lf 1080969475564880016) (lf 1558296054712582170) (lf 3162443)) (node (lf 1237015) (lf 33539064487979) (lf 1925227) (lf 3375481)) (node (lf 8117414155484147122316) (lf 1745091) (lf 68727597867061) (lf 10469769244)) (node (lf 1908873) (lf 1728595) (lf 3383707) (lf 128655343566906))) (node (node (node (lf 13624500363) (lf 128658296356966) (lf 13624500363) (lf 13624500363)) (lf 133053390700723) (lf 121510263619740) (lf 3391835)) (node (lf 12282159239) (lf 35738222026805) (lf 68726792478765) (lf 83572547584016)) (node (lf 35736342700049) (lf 7047028807) (lf 66527500640313) (lf 737315)) (node (lf 102266259726474) (lf 7852499029) (lf 3260709) (lf 136352327729216))) (node (node (lf 96216999387271) (lf 1396146674501828646) (lf 827491) (lf 3309923)) (node (lf 7969822190145161576596) (lf 139101174472861) (lf 7584194609) (lf 133050571571216)) (node (lf 352291) (lf 112163810721930) (lf 14020102025498824900668) (lf 11677728814)) (node (lf 1360113478899417126) (lf 12617969311018801217558) (lf 3359031) (lf 16107044931))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16644595832) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524510351) (lf 53332287348821) (lf 3522871)) (node (lf 1187857) (lf 100617327796375) (lf 57731273482279) (lf 3457383)) (node (lf 32437539397643) (lf 1581121) (lf 132506990739632) (lf 95667712540696)) (node (lf 1368103) (lf 893005) (lf 139104597410012) (lf 133052584837166))) (node (node (node (lf 10134610055) (lf 15435874390) (lf 10134610055) (lf 10134610055)) (lf 11216124835161333661712) (lf 136903762026649) (lf 3473729)) (node (lf 14161191059) (lf 11511308769138242387992) (lf 13282196222757368004680) (lf 3482023)) (node (lf 85837127663781805736280084) (lf 680003) (lf 134156727894194) (lf 138548666662936)) (node (lf 127005338427527) (lf 7583948873) (lf 3187075) (lf 136351656640566))) (node (node (node (lf 5033287691) (lf 15704342624) (lf 5033287691) (lf 5033287691)) (lf 32439284424723) (lf 68725987057755) (lf 3162451)) (node (lf 47832447000599) (lf 1414163272303001626) (lf 1630361895557480490) (lf 3219847)) (node (lf 1269911) (lf 1630279) (lf 136905641320661) (lf 133051376877596)) (node (lf 58827831877675) (lf 50033618214931) (lf 3293463) (lf 12885450816))) (node (node (node (lf 112710479126669) (lf 131957099724906) (lf 112710479126669) (lf 112710479126669)) (lf 7852171315) (lf 6510288929) (lf 3244381)) (node (lf 48932092911641) (lf 33539064438813) (lf 110016824881924623227781164) (lf 105562780467216)) (node (lf 10805813401) (lf 14564270279) (lf 136905641238745) (lf 16241279011)) (node (lf 4094009387) (lf 14295916693) (lf 3162411) (lf 1597526)))) (node (node (node (node (lf 1204363) (lf 737358) (lf 1204363) (lf 1204363)) (lf 96768768688270) (lf 66526963769431) (lf 3359035)) (node (lf 720655664502898824) (lf 100617260679318) (lf 1612345298024710182) (lf 3309929)) (node (lf 10404224881745549475850) (lf 35737953509409) (lf 1990771) (lf 10201096216)) (node (lf 56628540137479) (lf 13758980237) (lf 3129472) (lf 105565330604086))) (node (node (node (lf 13355901063) (lf 16643981398) (lf 13355901063) (lf 13355901063)) (lf 106114751783057) (lf 51133398278219) (lf 3178821)) (node (lf 14161240211) (lf 16711622839) (lf 16175145191) (lf 3506547)) (node (lf 121508719763613) (lf 1728707) (lf 2007157) (lf 102265050841116)) (node (lf 1368201) (lf 7584096333) (lf 3293443) (lf 13087752250))) (node (node (node (lf 10403029131) (lf 16912449632) (lf 10403029131) (lf 10403029131)) (lf 92487031301390908245950482) (lf 68725987057749) (lf 3424599)) (node (lf 10256777027746147745798) (lf 103916399648923) (lf 129758144512170) (lf 3359103)) (node (lf 1318945) (lf 47834057990151) (lf 136355885498580) (lf 12214255651)) (node (lf 58827831861259) (lf 116562394103954) (lf 3375389) (lf 12885639232))) (node (node (node (lf 25839664226315) (lf 133057014022256) (lf 25839664226315) (lf 25839664226315)) (lf 4094074901) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 119307280507029) (lf 68723839311917) (lf 139104396091597) (lf 9664380944)) (node (lf 12953329817) (lf 1663051) (lf 136905574121656) (lf 102266258800686)) (node (lf 7315267629) (lf 16443482325) (lf 3440943) (lf 1597536)))) (node (node (node (node (lf 1105927) (lf 15704342606) (lf 1105927) (lf 1105927)) (lf 35737416622125) (lf 66526426882073) (lf 3506491)) (node (lf 1204243) (lf 66524279136309) (lf 1044962122311188646) (lf 3506539)) (node (lf 102814874558611) (lf 11806492703664302850080) (lf 63228563054643) (lf 10201284632)) (node (lf 12282355879) (lf 5302214727) (lf 8658067521) (lf 12214517814))) (node (node (node (lf 84122371432583) (lf 15435874394) (lf 84122371432583) (lf 84122371432583)) (lf 16174817457) (lf 1558296054712647754) (lf 3342661)) (node (lf 117108525703317) (lf 136902151184537) (lf 16712081641) (lf 3309941)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 68727329415253) (lf 10469621788)) (node (lf 1908913) (lf 6510157841) (lf 3482023) (lf 12483035194))) (node (node (node (lf 13624270987) (lf 16241279077) (lf 13624270987) (lf 13624270987)) (lf 133602945163411) (lf 139103053717661) (lf 3178841)) (node (lf 12282175639) (lf 103366643761306) (lf 68727060930667) (lf 3473791)) (node (lf 35736342732817) (lf 109964519030918) (lf 66528306077785) (lf 1597475)) (node (lf 129205167055019) (lf 6241853525) (lf 3178789) (lf 128655746220096))) (node (node (node (lf 9731956875) (lf 138554706460786) (lf 9731956875) (lf 9731956875)) (lf 31339772796951) (lf 128658297348290) (lf 3162467)) (node (lf 119309428072601) (lf 106115557187741) (lf 1974385) (lf 126453501706256)) (node (lf 106113677893777) (lf 58829174300683) (lf 2072701) (lf 11677581358)) (node (lf 26941189349391) (lf 48934106587159) (lf 3326257) (lf 15436636262)))) (node (node (node (node (lf 2617434119) (lf 16912449614) (lf 2617434119) (lf 2617434119)) (lf 62125695688721) (lf 53332287234073) (lf 3350935)) (node (lf 5570256915) (lf 35737953542169) (lf 66528037642343) (lf 3342701)) (node (lf 837755303000948874) (lf 106115489988768) (lf 1666395090623021106) (lf 128653061865496)) (node (lf 15503646887) (lf 1504245711217672206) (lf 8657969249) (lf 126456051843126))) (node (node (node (lf 13490069641) (lf 16643981402) (lf 13490069641) (lf 13490069641)) (lf 1466419) (lf 1558295504352788506) (lf 3440975)) (node (lf 30238247673875) (lf 33539064487963) (lf 59930565173291) (lf 3408249)) (node (lf 10805797007) (lf 1679561) (lf 112434528969722038816768052) (lf 10469810204)) (node (lf 1044936280432230536) (lf 50033618231379) (lf 3424519) (lf 131953878499386))) (node (node (node (lf 7453250302387237781643) (lf 131956831289446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133053122240658) (lf 6510321753) (lf 3440987)) (node (lf 819738705199775878) (lf 35738222026797) (lf 68727060930637) (lf 85771570872336)) (node (lf 53328528744465) (lf 729161) (lf 13872528070710125199448) (lf 786467)) (node (lf 128654538793098) (lf 7852433429) (lf 3309861) (lf 138551351017536))) (node (node (lf 11745239183) (lf 1396146674501828630) (lf 860261) (lf 3342691)) (node (lf 7969822190145161576584) (lf 105565801365660) (lf 7584161841) (lf 136349106503696)) (node (lf 417827) (lf 1679437) (lf 14020102025498824769596) (lf 11677769774)) (node (lf 1360113478899417102) (lf 1540279456911474710) (lf 3408183) (lf 16107724912))))) (node (node (node (node (node (lf 1138823) (lf 16912449603) (lf 1138823) (lf 1138823)) (lf 97318524477583) (lf 66526426882133) (lf 3211577)) (node (lf 2214731791) (lf 101167352135846) (lf 1612345848116297798) (lf 3506535)) (node (lf 50031738724379) (lf 35738222010417) (lf 16175169712) (lf 100065759117336)) (node (lf 30239724199943) (lf 630797) (lf 139104597409980) (lf 136351119769646))) (node (node (node (lf 11208351879) (lf 15704342614) (lf 11208351879) (lf 11208351879)) (lf 12953460911) (lf 136903761928345) (lf 3506497)) (node (lf 12013723795) (lf 12953526455) (lf 13282196226605860028488) (lf 3359091)) (node (lf 85837127663781805736280076) (lf 811075) (lf 134156727763122) (lf 10469269532)) (node (lf 127005875298439) (lf 7584096335) (lf 3195139) (lf 138550679928886))) (node (node (node (lf 2885902347) (lf 16107044960) (lf 2885902347) (lf 2885902347)) (lf 63225878470707) (lf 53332555816989) (lf 3293523)) (node (lf 47832446984211) (lf 1414163272302936090) (lf 130307900334283) (lf 3375485)) (node (lf 1269903) (lf 47834058006599) (lf 139104664576213) (lf 136349911810076)) (node (lf 32438747488267) (lf 63227757748243) (lf 3375385) (lf 13087801408))) (node (node (node (lf 112159850864778) (lf 133056611369066) (lf 112159850864778) (lf 112159850864778)) (lf 4094107701) (lf 12987084341976316444704) (lf 3318163)) (node (lf 84628054252200188107210772) (lf 68723570860077) (lf 139104396091627) (lf 9664225296)) (node (lf 10805813393) (lf 15638012103) (lf 136905641107641) (lf 16643981347)) (node (lf 7315234859) (lf 14832836821) (lf 3309867) (lf 737347)))) (node (node (node (node (lf 1597579) (lf 786510) (lf 1597579) (lf 1597579)) (lf 96768768655502) (lf 53332287348761) (lf 3391803)) (node (lf 792721505079378060) (lf 1515577) (lf 128108608643239) (lf 3342697)) (node (lf 10537361555) (lf 11806492703664571351088) (lf 64329148555347) (lf 13087473688)) (node (lf 10846928735012479320070) (lf 15906611405) (lf 8658067577) (lf 12214362166))) (node (node (node (lf 13356032135) (lf 16912449622) (lf 13356032135) (lf 13356032135)) (lf 132504104607919) (lf 51133398278171) (lf 3195205)) (node (lf 14161436819) (lf 136901614297241) (lf 136904835915977) (lf 3539315)) (node (lf 103914386137229) (lf 1859779) (lf 68727597867123) (lf 105563585773596)) (node (lf 1908903) (lf 6510190609) (lf 3326211) (lf 12482887738))) (node (node (node (lf 11476770955) (lf 15435874405) (lf 11476770955) (lf 11476770955)) (lf 92487031319405306755432466) (lf 68725987057741) (lf 3473751)) (node (lf 10268893331) (lf 102816351084699) (lf 129758144315562) (lf 3383707)) (node (lf 18143888220177) (lf 56630687883271) (lf 138554908754132) (lf 12482723875)) (node (lf 90067113590792198824411146) (lf 1744981) (lf 3391773) (lf 12885688384))) (node (node (node (lf 43433863553039) (lf 136355548954736) (lf 43433863553039) (lf 43433863553039)) (lf 7852236853) (lf 106994141352965631956762658) (lf 3490145)) (node (lf 119307817394327) (lf 68723839311901) (lf 131957302051020) (lf 9664413712)) (node (lf 12953329809) (lf 50033081294923) (lf 136905573990584) (lf 105564793733166)) (node (lf 7315365933) (lf 14832803989) (lf 3457327) (lf 827459)))) (node (node (node (node (lf 1543626759) (lf 16107044942) (lf 1543626759) (lf 1543626759)) (lf 26941189365777) (lf 66526963769429) (lf 3522875)) (node (lf 1812127763) (lf 35737953558553) (lf 127558852591782) (lf 3539307)) (node (lf 102814874558603) (lf 106115557171361) (lf 1666395641519816786) (lf 10201333784)) (node (lf 11745419399) (lf 5302214671) (lf 8658034801) (lf 12214550582))) (node (node (node (lf 9731907719) (lf 15704342618) (lf 9731907719) (lf 9731907719)) (lf 16174686353) (lf 12765561280206010400794) (lf 3162439)) (node (lf 116558434312338) (lf 16711622809) (lf 16175145161) (lf 3342709)) (node (lf 8117414157133615939732) (lf 1646787) (lf 68727329415221) (lf 10469687324)) (node (lf 1515657) (lf 7584096273) (lf 3514795) (lf 12483076154))) (node (node (node (lf 11476885643) (lf 16643981413) (lf 11476885643) (lf 11476885643)) (lf 133603213598867) (lf 139103053652125) (lf 3293529)) (node (lf 100615582834823) (lf 102816283967642) (lf 62129722712109) (lf 3506559)) (node (lf 53328528777233) (lf 1646665) (lf 66528306077753) (lf 639011)) (node (lf 129204361715851) (lf 7852466261) (lf 3195173) (lf 131954281152576))) (node (node (node (lf 96216999387275) (lf 138555109113976) (lf 96216999387275) (lf 96216999387275)) (lf 31339772698647) (lf 133056343859394) (lf 3228003)) (node (lf 6789122479188201341064) (lf 139101174472891) (lf 70926084186217) (lf 128652524994576)) (node (lf 106113677861009) (lf 99740291179273090748661770) (lf 68727329235005) (lf 11677646894)) (node (lf 26941189316623) (lf 48934106488855) (lf 3162419) (lf 15704342595)))) (node (node (node (node (lf 4764917767) (lf 737366) (lf 4764917767) (lf 4764917767)) (lf 35737416605713) (lf 66526963769369) (lf 3375425)) (node (lf 10134659219) (lf 66524816023605) (lf 66527500755017) (lf 3285391)) (node (lf 1286173) (lf 106115221553312) (lf 134706483716275) (lf 131951596797976)) (node (lf 15503515783) (lf 6510207053) (lf 8657969217) (lf 128655075131446))) (node (node (node (lf 1138699) (lf 16912449626) (lf 1138699) (lf 1138699)) (lf 32439284441139) (lf 1810525) (lf 3457359)) (node (lf 47830433718291) (lf 33539064422427) (lf 1630362445917470794) (lf 3424633)) (node (lf 1319067) (lf 1745097) (lf 112434676543674628493180980) (lf 126454307012636)) (node (lf 1400875) (lf 63227757764691) (lf 3162391) (lf 133053390143546))) (node (node (node (lf 86321394720907) (lf 133056342933606) (lf 86321394720907) (lf 86321394720907)) (lf 133053390676114) (lf 53332555800609) (lf 3473755)) (node (lf 1253401) (lf 35738222026781) (lf 68727060930605) (lf 95667175669776)) (node (lf 53330676293657) (lf 860233) (lf 13872528070710125199416) (lf 15435874339)) (node (lf 128655344099466) (lf 14564368595) (lf 3326245) (lf 639043))) (node (node (lf 11745222795) (lf 1396146674501730326) (lf 893029) (lf 3359079)) (node (lf 7969822190145161560200) (lf 138551351550138) (lf 13577380161132188991536) (lf 138548129792016)) (node (lf 811043) (lf 630859) (lf 14020102025498287898684) (lf 126455514972206)) (node (lf 1360113478899384334) (lf 1540279456911376406) (lf 3424567) (lf 16241279043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e6378821d0ef5 0x1dba271c47f09c5 0x1b9243dc21d0446 0x21ee43d86df0436) (w 0x21bc42583a71035 0x21fe367867e90fb 0x1a0c440c6c10bd9 0x210c24e884a9107)) (q (w 0x221e367861e910b 0x1afa314c5b90c51 0x157c31188898d82 0x11cc248488b862a) (w 0x223e36785e8911b 0x1afc448c6c10cd9 0x224e24e855c8d7f 0x22562dd86cd0b19))) (q (q (w 0x19a444bc6cf0d99 0x1b3c30648998b1a 0x18cc33385dc8c1b 0x227619a889b8306) (w 0x1234342c5b50d09 0xa340d58288913f 0x225e44b86ba9143 0x229644988a38b1a)) (q (w 0x17a2453c6bb0abd 0x1b3c35045e9910e 0x22ae0ea82109153 0xb52456c18903f5) (w 0x86c18a48af837e 0x20e422387429163 0x1b5e36b858c9167 0x22d62c685b90db1)))) (q (q (q (w 0x22de24681850519 0x4a45cc1c903f9 0x1b0c2fb48bb84ae 0x9360c1824d0baa) (w 0xc3a2fbc29904f5 0x22a433f48bd85c2 0x83402a84ce8cff 0xb0c306861e9153)) (q (w 0x139c28148bf8622 0x230e2a185269183 0x19aa462c4e70995 0x4a463c6c90d96) (w 0x16ec36348c98fca 0x2336338866e9197 0x1a9431f48cf8c4e 0x234e11a831e91a3))) (q (q (w 0x17fa320c6710c81 0x1b2c31045b38b66 0x1b3c32c48d58d92 0x185246cc66911af) (w 0x1b2c30748db8b6e 0x236e46d866091bb 0x237e3d485a10f69 0x1f32470c5951099)) (q (w 0x4a471c8310b42 0x202400948e58fd2 0x23a63e3801291cf 0x4a475c7ed0025) (w 0x1b4c2c648ed8f5a 0x22d645a860491df 0x17ea478c5b50bdd 0x9fc30f85fb8d9e))))) (q (q (q (q (w 0x16de2db860291e7 0x192247ac6c10c99 0x1e4400948f78d9e 0x17bc35286d491f3) (w 0x17c22f7c1ff0b1a 0x23ee0ff85f18b72 0x20b231ec8f50c79 0x23f63e587950532)) (q (w 0x1e9247fc1a30519 0x24063cc8795081a 0x1b22481c8f70cd1 0xa6442549058d96) (w 0x175a483c7990f9e 0x181e0c186070d8a 0x177a484c62d0669 0x226a2d8c1830b62))) (q (q (w 0x15ba134c33504d2 0x6bc2b845df8a86 0x242e17b82d29137 0x2436169805705a1) (w 0x243e23e855f10ad 0x2392488c8cf0625 0x82a489c11b0232 0x8bc18c491583aa)) (q (w 0x246646e85fc922f 0x149248dc281058a 0x11cc266491d8a86 0x2486365865a923f) (w 0x12a443849238c96 0xf0c21c492590c6 0x24a62a1856a924f 0x24ae41484a91049)))) (q (q (q (w 0x24b62c9858f1095 0x24be2cb859d1095 0x1f6a498c4ed0a0d 0x212a499c7cf0b32) (w 0x24ce49985a10b36 0x24d63cc85990f49 0x125a2ffc8810bfd 0xf0c41a48818346)) (q (w 0xb7c3a4493790be 0x221c366493985c2 0xbbc366c58d0626 0x1d1416f87be910f) (w 0xca419784989277 0xfbc09580b8927b 0x1f84009412b8142 0x25062358844927f))) (q (q (w 0x250e421859910c1 0x21ba4a2c1af0a11 0x24be49788470b32 0x251e06882510511) (w 0x1a8a4a4c3690a11 0x10343c345b58b6a 0x112c41846a38eee 0x14224a5c73b109a)) (q (w 0x253e2b1894d8936 0x72416349518d76 0x1b04355495385d2 0x22a4aac6110d57) (w 0x141a4abc04f00a6 0x134c282495989a6 0x25760dc850892b7 0x257e41c83b70ddd)))))) (q (q (q (q (q (w 0x25863cb81891069 0xb424b1c6cb0bf9 0x1a9a4b2c1bf047a 0x1aec2b148cb9196) (w 0x25a61db882892cf 0x168a4b5c61f0621 0x142ea896d8d86 0x70c0e5896f8306)) (q (w 0x25c624d855e8387 0x15824b9c5310ac1 0x1b2c3544975883e 0x25e6109850692ef) (w 0x140a4bdc1c90401 0x1b2c340497d89a6 0x25fe28e848d0d52 0x2e24c0c2d90af5))) (q (q (w 0x6cc07b498387d6 0x7f42f48312930b 0x16942d180048bd3 0x36c06c80128b47) (w 0x261e296857a8b4b 0x17aa4c4c52f0a35 0x183e307898b8d96 0x263614b82990e45)) (q (w 0x263e3e081c90f0d 0x26463b582990edd 0x185a4c9c1690635 0x14bc2be45b98b72) (w 0x25d614d89748c2f 0x1ed24cac1890919 0x265e11e824705ae 0x156029805509a1)))) (q (q (q (w 0x259a4ccc3b7102d 0x139c2664967893a 0x14b416c85889337 0x246648c827a933b) (w 0x7f24cfc4e70b09 0x25a437649a180d6 0x1f1c14c880492d3 0x26961db86ec9347)) (q (w 0x1aa24d3c3e90a99 0x14b42c446a99316 0x1a4a4d5c43f1353 0x6a410646938d4a) (w 0x26be12382c4935b 0x1a424d8c1c90985 0x26d62fe89b38d96 0x23f414d816d0e25))) (q (q (w 0x134c2c549b784e2 0x26ee2dc82c29373 0x12524dec4ab0a05 0x262c3484495830a) (w 0x262e10985088d23 0x19124dfc3ed0b15 0x270631686458d86 0x121a4e1c52d0ac1)) (q (w 0x1b0c31d49c58936 0x271e06287168c77 0x158a4e4c52f1039 0xbdc2c449cb8936) (w 0x273e28487d6939b 0x27463c182190df1 0x27424e9c1f10436 0x61413f49d190f6))))) (q (q (q (q (w 0x275e26a857e93ab 0x1a0a4ecc29b0fb5 0xf9c1a149db8d82 0x140c0da850693bb) (w 0xfa41b5834293bf 0x196e4b1865a93c3 0x145a4b1c23d0519 0x15822ddc5bb0d4e)) (q (w 0x278e29786a7882a 0x1a824f2c23d05ad 0x6d42b849e78bf6 0x27ae0eb821093d3) (w 0x4a4f6c6930985 0x25b431649ef8e1e 0x25ba316c335000a 0xc6a4b6c23f048a))) (q (q (w 0x14924f8c31d0362 0x94c14649f388d2 0x27de24d856c93eb 0x16124fcc25305ad) (w 0x62441249fb87d2 0x207c083873693fb 0xf601e834293ff 0x28062c985a10fb9)) (q (w 0x119a501c36506a9 0xfb429149119222 0x15ac0dc856e940b 0x28262c48788940f) (w 0x1582505c2530a55 0x14bc44bc58d112e 0x283e44c8466941b 0x10d4508c9210da1)))) (q (q (q (w 0x164c2228a138b1a 0x10e432d827c942b 0x18b232dc3c3048e 0xc4250bc36f06e6) (w 0x147250cc59505de 0x157250dc4c50582 0x1e5250ec49b0a5a 0x141250fc7970786)) (q (w 0x135425f4a21846a 0x289625485089447 0x18b2513c1730635 0x2532514c3c5077a) (w 0x28b62b18a2b8426 0x10ea517c2a1062a 0x26b41084a31888a 0x10e446c8466935b))) (q (q (w 0x14242c184f29467 0x67412c81a905aa 0xf3424985230a56 0x13341aa833f06ce) (w 0x6bc24c4a3588e6 0x28d42398a378922 0x1dcc268837900b2 0x9621bcc00d08e6)) (q (w 0x11cc1bc852b03b2 0x5ac0a54a35801a 0x194251dc0751473 0xea436f45b78b6e) (w 0x149c11e827c947b 0x1aec30189750a5a 0x192432886cf0ce2 0xd2c20a80c507fe))))))) (q (q (q (q (q (q (w 0x1c1414d87770ef6 0x28fe3b58a350efe 0x285a520c4e70f11 0xec51e4a438746) (w 0x29163bd8775147e 0x244523c2390edd 0x119c24e81590f06 0x111c3348687090e)) (q (w 0x1ca4367867108d2 0x17c324865109a2 0x2ec04683ff009e 0xd2c0b58a3b00ea) (w 0x291451e877b0eea 0x28fc3bb877b0d46 0x28d43ba877f0aa6 0xa3c13e4a3f8ef2))) (q (q (w 0x1a1c243849b0ada 0xffc32886710c06 0x292611e876b148b 0x292421280c50e09) (w 0x281c20187770696 0x1514291852708d2 0x1e0a524c77f0ed6 0x165c2c78a419482)) (q (w 0x193444884669497 0x1e1c5258a3e9123 0x28fe51a87751492 0x29360dd81b70ad9) (w 0x29062ce85931481 0x139c527c3a70f05 0xec0464a518f12 0x1c140628a4494a7)))) (q (q (q (w 0x8f45038403084a 0x1dac3bf85450a4e 0x1ca42238a0e948b 0x1b7a52ac1110ef2) (w 0x444394815714a6 0x1340628a538e0a 0x1ca252bc14d00a2 0x1b5a52cc1530222)) (q (w 0xffc52dc6510ce2 0x1a8c52a8a5714bb 0xd2c522877b0eee 0x1344234876b0eee) (w 0x1dfc3ba8a3f00ae 0xd2c5224a55946a 0x295452587870eee 0x15c26884690eea))) (q (q (w 0x28d651a877f147e 0x67451fc4ad0925 0x148c2a384f3148b 0xcd252ac34108e6) (w 0xc7a52bc6350746 0x11145284a5f8466 0x232530ca0f14a3 0x1b7c394807500be)) (q (w 0x29840a6815d02a6 0x1dec3828a4d0ef2 0x15145038403084a 0x29843ba4a4d8eea) (w 0x299621f8a0e94c7 0x1dec3518a630ef1 0x52c03a8a3c94cf 0x1b0432683ff0176))))) (q (q (q (q (w 0x6a41454a3d8da6 0xd2c51e858c94d3 0x5343bf87770eea 0x299c3bd86a3147b) (w 0x293651a8a55149a 0x2964533ca610ef1 0x100c212877b0e0a 0x285a535c545140e)) (q (w 0xffc21d801d093e 0x192432c848d090e 0xf1433886cf0d0e 0x119c519866f0cd2) (w 0x4443bc8729088e 0x1df43a587710d46 0x1ddc3ba834b0202 0x11a41e7877b0f0e))) (q (q (w 0x29543bf805709a2 0x13452c8a528cb3 0x19643bd814d00a2 0x28d4526877514d6) (w 0x1966520877a809b 0x1b442c6404d809a 0x28d636486cb0cdf 0x28f45314a418af6)) (q (w 0x1dec3c38a4b0d46 0x1de41bc85230a8a 0x13402d8059098e 0x1661a58a5c809b) (w 0x109438280c50eea 0x11cc503877f0806 0xde62a285230eee 0x52c0358a430739)))) (q (q (q (w 0x18fc1ff80bb0192 0x1b5436086a50c9a 0x5343bc858d0da6 0x1d2c3b886a314ce) (w 0x1dd43bb83cf0efa 0x2543ba834b0ef6 0x1ddc3bf87730026 0x18fe51a8578898f)) (q (w 0x114450746a5888a 0x1dec3528778947b 0x149c29685470f12 0x4c26984c70156) (w 0xde61bc8773009a 0x14ac26888bb03b5 0xa1c0d48508898f 0x157414787830936))) (q (q (w 0x1b2c35e85611126 0x1dfc22285790d92 0x1dec3c386a30ef2 0x14b42a285470f12) (w 0xde43b582550a4e 0x134c26384730cb2 0xde63b9804d0026 0xd041bc877306f5)) (q (w 0xbe4394404d809a 0xde622284470f12 0x297a263c4451412 0x57c36f876f0552) (w 0x1dea35ec14d02ba 0x1af43bc877514c2 0x1c143ba8a490ef6 0x15145038403084a)))))) (q (q (q (q (q (w 0x1c1405d80fa8d7b 0x151c35287888ed7 0xaac14546a58a5a 0x283a521c19b1413) (w 0x10fc2634a49888a 0x1b2436586d0898f 0x18d631a83348d93 0x178c30e86d1873e)) (q (w 0x121c246849f031e 0x1b4c23486c10d06 0x1dc4352858d0a46 0xd2c1e7877d0e96) (w 0x1a9652884668d07 0x1de2369c4610875 0x1ddc00a84d30d06 0x8dc04846838eea))) (q (q (w 0x1e0c36f8079006a 0x3141d383a90e0a 0x534338865107fe 0x1de41a58a610dae) (w 0x1a8c34187750eee 0x13435e877b0f0e 0x67c51f46838efe 0xbc249419f89e6)) (q (w 0x148c2a3819e8d7b 0x1a0a0cfc34108e6 0x136026819f0cb2 0x15fa0cfc46909a1) (w 0x19c4328465991aa 0x1634364857e8ca3 0x1b260ec88ba8d07 0xb2446ac5b90db1)))) (q (q (q (w 0x18a450c4a3f8b1a 0xe9c3ba4a4d8ce6 0x1816315860494a3 0x18ae2c6827d0db2) (w 0x283a529c0c50536 0xabc2b74a5582be 0x297617482c494b3 0xc62530c28f063d)) (q (w 0x29443c14a63846a 0x1341a184e914a3 0x1ca2026c77b0ee6 0xb640808121026e) (w 0x1a942bf8439029a 0x1b0433486c70cba 0xfe4324864d0d9e 0x121a324c7750696))) (q (q (w 0x6c4145464d893a 0x1b3e528877a8d4b 0xd0c1f183df140d 0x1343b986cf09d2) (w 0x299c351864894cf 0xf941dd84d3088a 0x139c3c4877907c2 0x1b3c27483430eee)) (q (w 0x1dec3bf804d0ee6 0x292c50387868c93 0xd0c1ef83e30c92 0x1343b986cf09d2) (w 0x124c0d58570809b 0x67424946498962 0x18c419a4a4b8962 0x124c01783548c63))))) (q (q (q (q (w 0x299e24d802f8922 0xba535c4a90ad5 0x1b3c2398a6d895a 0x1612026c04d0ee6) (w 0x14b42be4a6f8a86 0x18ce319833494e3 0x148a539c4690a45 0x1b542c64a758aa2)) (q (w 0x29de25a85028dab 0x1b3c53cc04d13bd 0x27064e0833494f7 0x1632330c6710cc1) (w 0x293423348d591aa 0x132c02d837a949b 0x23541624a7d899a 0x2a062c2878894ff))) (q (q (w 0x132a541c43f088a 0x2a1e2348a8586da 0x28462c68a110871 0x2a2608982f505a5) (w 0xbc351849b0ab9 0x140a545c7870ee6 0xa5c18a4a8d8952 0xa240158286951f)) (q (w 0x2a4e163876c9523 0x2e223bc32f08ed 0xcb41e64a958146 0xd4e1948352879b) (w 0xdea1aac32906a9 0xc144e8437b8656 0x280e1948a0293a3 0x224a0e8c17b03a1)))) (q (q (q (w 0x11f425148938b2e 0x14fe240853e8947 0x12921bbc32306ed 0x11f425344a588fa) (w 0x15062408540894f 0x93a29ec4810a79 0x5e40c7424f82fa 0x139623f84e4831f)) (q (w 0xf22270c47f09c1 0xc941e543c9864a 0x73e0bd81ce8797 0x6420c9c1790325) (w 0xc841a8419182f2 0x11be0bf846e86a3 0x11c2236c17f08d9 0x16644ba447182fe))) (q (q (w 0x27ae03f89ea92eb 0x20b2521c0d71485 0x5f412649b7936e 0x70e0bd81c2849b) (w 0x244250bc323142d 0xc9451449118b42 0x221e2ca88869453 0x122d6c5ad0009)) (q (w 0x169c00245af8b5e 0x16a62d480048b4f 0x82002c5ab0009 0x17540c140218b7a) (w 0x16f62eb81828b57 0x60a2eac5d90305 0x17740c145d78bb6 0xcd631783348307)))))))) (q (q (q (q (q (q (q (w 0x173a2c6c6d90b19 0x1b0401045cf8d96 0x174633885d08043 0x18da2ecc6c30ce9) (w 0x1b0c2df45db8d86 0x177636185e08b7f 0x169a2f0c6c30bc9 0x1b142de45a78d8a)) (q (w 0xcd636283348b7b 0x16a22f2c6b90ced 0x1ae42ea45a98d72 0x18be35c86308bab) (w 0x12318c69f0cf1 0x1a7c2eb40058d3e 0x171633385c48baf 0x191a2e9c6670ba5))) (q (q (w 0x199c32b46378cce 0x16b633385ac8c8f 0x172a319c6670c65 0x18742f145cb8c3a) (w 0x17d630e85f48bc7 0x16ba30dc61d0c35 0xc9c23745af8c3a 0x11b6193846c88df)) (q (w 0x11ba238c32708e1 0x11ec236446f88f6 0x11c623d847088db 0x4a30ec32f08e9) (w 0x1d540094657865e 0x19c63f880128ccf 0x4a33ac7f50025 0x1ff400946779002)))) (q (q (q (w 0x1a7e39980128cf3 0x4a35cc8050025 0x1ba400946c18ff2 0x1b162ca88bc8d87) (w 0x18ca365c5931491 0xf3236cc411080e 0x41c52e4733815e 0x1fc616f83108eab)) (q (w 0x2272400c3711425 0x127c44e48bd86ba 0x297602b81dc9493 0xb5a54bc0a91141) (w 0x225430f4a9983ba 0x17e62d685f89537 0x28a231ec63d0739 0xf845024a9d8082))) (q (q (w 0x14941f1852a940b 0x2a7e08982d287c7 0x18b2550c2ed0b61 0x195a551c34d068e) (w 0x2272552c0db01b2 0xeec5394aa78942 0x2aae23484be9553 0x299a556c6590625)) (q (w 0x16bc33e4a6788d2 0x2a6c18a4aaf88de 0x2ace1dd85269563 0x140a55ac1010879) (w 0x8f44f94a1d943a 0x95406c8288956f 0x134c1098aac9573 0x2ab625485030a12))))) (q (q (q (q (w 0x15f255dc52d0a45 0xa3c18d4abd920a 0x286654d8a18957f 0x15fa560ca9b0621) (w 0x84c5304ac392b2 0x2b1655e866e94c3 0x15f43aa85130871 0x2b261478318958f)) (q (w 0x4a565c0c507f9 0xd1c50b4acd804e 0x11a42968516959f 0x1a36319868c95a3) (w 0x2b4e27086330d35 0x16f456ac68b0945 0x12fc349864e95af 0xdc41a5846b07f2))) (q (q (w 0x137444e464f8786 0x13bc2c244df89be 0x14b42b74ad98a92 0x112c0838ac695b7) (w 0x14b42978a80958f 0x2a5e0578a969503 0x2b76080823d05a5 0x140a56fc54d0b09)) (q (w 0xd241fc4ae189da 0x17641dd863308de 0xa7c2d585230306 0x12fc3b781c508d2) (w 0x134c3b682fb0986 0x2a0c26385890e52 0x1df421f8443088e 0x2b8e3c2874b0ee2)))) (q (q (q (w 0x1a2c23a84830945 0xe7c1dd83350a46 0x151c571843506be 0x126c5708343079e) (w 0x222449089b30aba 0x23bc337889711ea 0x1df43b9878106e2 0x1e143bc87750ee2)) (q (w 0x1e143c38a7b09ea 0x4245514ae18eee 0x8f41dd82c507f2 0x73423483e30a46) (w 0xb6426184bf0686 0x162426984ed0eda 0x110c1ed8a83098e 0x1dc43be8773087e))) (q (q (w 0x131e1b8852d0e96 0x131425f81e709c9 0x18bc234869915c7 0xef41d1839f0a46) (w 0x26cc26384350776 0x19bc2dc88f51242 0x1df41b8858d11de 0x14b427a87890ee2)) (q (w 0x131c53c8780898f 0x1de43ba877715c2 0x2aaa53cc7850f12 0x12b42814aab89a6) (w 0x5644884ae189da 0x27064e083ca95cb 0x162a573ca7914a1 0x16ba1bcc43f06f2)))))) (q (q (q (q (q (w 0x130c21e8047012e 0x110c31a8ae986e2 0xff421a8347069a 0x23d449089b307f2) (w 0xf3c1b888ef0cde 0x13b427383430f02 0x1dc43be877309a6 0x1dac1fe43cf8e96)) (q (w 0x225c47a828f0542 0xfc417d876f11de 0x2b7c540858b0e52 0x143421f84471506) (w 0x1dd43c383c3079e 0xe5421a476b8ef6 0x19bc47a892107f2 0x29443b58a8191de))) (q (q (w 0x1dd43bd87770786 0x143c251855c8ed7 0x2b8c477888908d6 0xcd4317868b0d32) (w 0x26cc1b888010782 0x1dac3c4450f8cde 0x29461e18a808ed7 0x1de43bd876b15cd)) (q (w 0x115422b83428ed7 0x1daa573c58b15c7 0x1a723b5c77b0d46 0xf0c3bb4aeb8b62) (w 0x1e04577c80115db 0x141a578c78909ce 0xea436f8af3846e 0x27ee1f389fa95eb)))) (q (q (q (w 0x2bc63bd8af115e9 0x19bc4d98a73097d 0x151c1ef8a7386e2 0x13427687810686) (w 0x10a257bc77309a6 0x1e1457b8af993f6 0x1b3c3c4877515e2 0xf3a578c7790ed6)) (q (w 0x2b7a1e7c7770786 0x100c28683cf13f6 0xf3c2018a78879f 0x1dac3678af1087e) (w 0x1e243bc87750ef6 0x1b3e50d843c879f 0x143e1d1839f0a1d 0x13823b5c15f0621))) (q (q (w 0x139c57a44e18d32 0x126c4be46998f12 0x1a64297855d0af2 0x19bc48288ef1112) (w 0x99c26d81828d33 0x283431985790afa 0x200428783c10a5e 0xe8c1cf86990f02)) (q (w 0x1df433789050d46 0x1e0c3c3874b0ee2 0x8e418e43c1874e 0x1b7c39482fb0a1f) (w 0x57c0ae81530ede 0x11741e04699829a 0x141c5178a469437 0x139c5748780948f))))) (q (q (q (q (w 0x29e63a5877109a6 0x1c1256fc33f15bd 0xea436f8171148e 0x29e456f83cf029a) (w 0xfe41a683470c6a 0x26cc3bb83c307fa 0x194433086291112 0x1b5c2c688ef0cde)) (q (w 0x1e1c28687710efa 0x1ca42208443087e 0xf042228789088e 0xf0650d83a70f06) (w 0x2854518809d0795 0x1b7e1b38502879f 0x29d250dc2390a11 0x1041ce4a4788e6))) (q (q (w 0x7450b85a30876 0x19ec23883ff091a 0x19041cf86331212 0x1b5c47a89db1242) (w 0xef41e288ef0cde 0x1dfc53cc34b1502 0xcfc1ab8a4715bf 0x1df425d84e7009a)) (q (w 0xf043c2874b0ee2 0x2a041dd83a70f06 0xe72026c6a30eee 0x291e1a683ff002e) (w 0x11c1d1839f1452 0x26cc320843b0986 0x19bc36b88f51242 0x1343c0837111de)))) (q (q (q (w 0x2a043a5877d09a6 0x1dfa026c6a30eee 0xd5c53e8a7908e6 0x1dcc25d8a7b067a) (w 0x1e143a587710efa 0x13141a5846e94f3 0x1040238ae9873a 0x242433d8a470b46)) (q (w 0x10ec1d1839f0c66 0x23d449089b30c82 0xdc4477866f0dae 0xef40268a790f02) (w 0x1df43bb8a81078a 0x1a8c1e0874b0ee2 0x1a8e23984ca809b 0x14fa53cc45d0099))) (q (q (w 0x125a578c56304d6 0x2bc42ae4af5833a 0xd5c2638a8a95e3 0x11a4237867b0c66) (w 0x139c3c08371097e 0x110c3b8877d09a6 0x1e1422287890882 0x1ddc1d387830efe)) (q (w 0x22241e0804d14f2 0x131e33789b311de 0x12b44c886df15e9 0x14b42a388970686) (w 0x131c2c58a8305f6 0x111c394843f0ee6 0x11143c4878515c2 0x29e41d387830efe))))))) (q (q (q (q (q (q (w 0xf063c383c1009a 0x134c27384c30f01 0xde416c8a92898f 0x28a402184c70b16) (w 0x10bc523839d0746 0x26cc32083f9085a 0x19bc36b85b911ea 0xf041a5858d11de)) (q (w 0x1df43bb83a70f06 0x1e24221843f0e96 0x13653c804d088a 0x18ca1e0c19d0515) (w 0x5d418e442d8746 0x18bc3328452885f 0x131e17d899288a7 0x5d4332c239063d))) (q (q (w 0x1ca62d8868e8dbf 0x1de24c8c3bb1575 0x231c233404d809a 0x233c23348c78afa) (w 0x8f431549938622 0x12641b3849294f3 0x2a2e17b82d486cf 0x2b92549c39907fd)) (q (w 0x27144604abb85be 0x1a8c1c48a7c938b 0x97416b4af788e6 0x2bf64608a4e95f7) (w 0xb5257fc3691181 0x2c060ec8117822e 0x157a581c0ab0511 0xb843664b0589f2)))) (q (q (q (w 0x2c261a583f8960f 0x15f2585c3bb07f1 0x176423745598ab2 0x2c3e27984ca961b) (w 0x285a026c04d0ef5 0x12ac23b4b11869a 0x29f627388c114fa 0xc42589c253050d)) (q (w 0x1ada58ac897133a 0x139c5464b178b62 0x2c6e0268a4f1633 0x36c0d3825f0519) (w 0x2c7e201856e963b 0x2c861888a0f051e 0x2c8e2488365005d 0x2c9621384250685))) (q (q (w 0x141a593c2b5063d 0xb841884b298362 0x2cb617083129657 0xb4416a80ab04b9) (w 0x23bc3558516965f 0x2cce0d885089663 0x293a59ac2510519 0x11b428b852d14d6)) (q (w 0x18cc33d83c30906 0x2cde3b8877d06de 0x15ac59cc49b0915 0x15e450b852d003a) (w 0x132c20084d3012e 0x2cdc3bf84770696 0x276c355836d0872 0x285436386510cc2))))) (q (q (q (q (w 0x101444a86d711de 0x1df41e18a510816 0x12ec3c2804d0e96 0x1dec3bc8789088a) (w 0x2c6c3bd4b378eee 0xab42b84b3b966e 0xfe259fc4b1167b 0x2d061e1834b08ba)) (q (w 0x12d428281b10ae1 0xec07e4b4389ce 0x1dec5a08776968b 0x1e143bc86d70ca2) (w 0x23025a0cb3b0efe 0xe9c24587830936 0x101404b8a17003a 0x10e421a84010816))) (q (q (w 0x1df41e1834b14a2 0x1b5c33086510e96 0x1e143bc88ef13b6 0x2cec3bf8b410eee) (w 0x133259bc77b166e 0x12a45274b3b88d2 0x1e0457787849683 0x1dec3c48779088a)) (q (w 0x2d040264b47966e 0x1b3a5a4c77b1683 0x134c1bc876d15da 0x19243bf846b097e) (w 0x19bc33086ab1366 0x11e43c286d711de 0x2cdc3c083710ee6 0x1345a3877b0ef2)))) (q (q (q (w 0x2cdc3c0878515de 0x29443bb43798ef2 0x11141bc84030f0a 0xb8448846cf8ef2) (w 0x1b3c58d87888edb 0x2d0459183788d9f 0x1b3e367877308f2 0x52a528c02d1405)) (q (w 0x2bbe05d8aed8202 0x1dea58dc0c7142d 0xf0c58446cf8d9e 0x1b5c3288777166f) (w 0x1de420186cf0efe 0x2cda1bcc3790f0a 0x11cc59146cf94b6 0x94c1694a5b8ee6))) (q (q (w 0xe8c1cf8a9c9683 0xdc45238a31073a 0x190432886610696 0x29ec36b877f0f02) (w 0x1d2c3be83690952 0xe9c3c18379009a 0x1dec22287771502 0xd5c56f4a9d8806)) (q (w 0x1df425d8a7b14b6 0xde4286874b0ee2 0x2ba252dc4030ef6 0x18cc02380410cf6) (w 0x28c41d1839f1452 0x194433089b3148e 0xdc436b866f0c82 0xef454e8a5b0f02)))))) (q (q (q (q (q (w 0x1df422287771502 0xde4286874b0ee2 0x148a52dc4030ef6 0x1dfc23a834b1616) (w 0x1e2452d87789503 0x2a760a98a0e94b7 0x1dec57e836914f5 0x1e0a56fc37914b6)) (q (w 0x296c3bd83a715c2 0x1e0c4be8a7295c3 0x1dec40083a70776 0xde452d804d0a86) (w 0x25f65a48adf0f02 0x1c143b786990621 0xadc15982d909de 0x25f421f8a830b12))) (q (q (w 0x2d24570856d051e 0x296c02685430ef6 0x2b7c44a861f06f2 0x1b5c32887771502) (w 0x1342a184030ee6 0x1de456f837914b6 0x1dce1ca84868d33 0xe7c02080190c59)) (q (w 0xe741de83c50746 0x11141b888011462 0xd2c36b86610c82 0x293c2598a7a92fb) (w 0xd2c245897d0f02 0x2d24477877f13b6 0x1d2c3b8877d0936 0x1d2e3bd804d06f2)))) (q (q (q (w 0x1df634c856b0099 0x1342b88b29149d 0x14b42bc84d30d32 0x2254363874b0efa) (w 0x9ea3a5c77b088a 0x1d2c3bb477d847a 0x281a3a5c7790f12 0x1a643a587898a86)) (q (w 0x1492026c04d06f2 0x11a41bcc5230e66 0x1cce04b85ac8d33 0x2b1a3a5c0c70c55) (w 0xbb44b7497d85d2 0x296e2a48342949f 0xd0a539c40f1595 0x7c1a84a8195b2))) (q (q (w 0x2be21a8c3fd07f2 0x16ea541c4e715fe 0x1afc23345bb88d2 0x18e619a86388d7f) (w 0x932110c2210b61 0x1ad429e424d84c2 0xe244ee4ac78c66 0x2b2e58b853c93bb)) (q (w 0x10aa56cc3e114dd 0x27ec1a14adf87be 0x10a2570c4e715fe 0xc72214c33d0682) (w 0x12b45104ae982d2 0x2be612b82d69443 0x1ad2451c8a30ac5 0xa3c4e14afd8c66))))) (q (q (q (q (w 0x13602687749387 0x1ab23bac1cd0989 0xadc2b846ad8ca2 0x1312585c4b115ff) (w 0xd042774b1788de 0x158c27e83149653 0x23bc44a88890c3e 0x2d1e1e183fc89fb)) (q (w 0xb4a5a4c3c307f1 0x22544b34b4b9176 0x2d3611a850892cf 0x16843b78b4f896a) (w 0x16743c185990f0e 0x16e416347838ef6 0x196e062865a8f0f 0x140a5a8c2b30ae1))) (q (q (w 0x2d4e27685850aca 0xc62026c7830099 0xfa42a747838426 0x97a5abc56d16ab) (w 0x2d66143828b01b2 0x2d6e2288157118d 0x2d7629d853909bd 0x10e25afc3ad0c69)) (q (w 0x2a40094b61820e 0x69423a4b638056 0x1e4a23ac1d5041e 0xbe43954b658752) (w 0x2d9e22284470f4e 0x1e4a3b6c4450ed9 0x43c47c4b69874e 0x2db60df81fc96d7)))) (q (q (q (w 0x2dbe3d083a70f31 0x1e825b8c4511499 0x11444884b73874e 0xea43704b7585de) (w 0x2de615087a496ef 0x2dda5bdcb650dc1 0x75416b4b7d80f2 0x2e0623984d096ff)) (q (w 0x8325c1ca9b0d89 0x2da43d04b85837e 0x2dae0888b6a970f 0xb5a32cc6591659) (w 0xa844c94b8983b2 0xbac1884993883e 0x9ac2be4b8b853e 0x16aa5c6c2eb0622))) (q (q (w 0xe142724b8f842a 0x2aee2238aba9723 0x2e4e16d829d0621 0x148a5cac2150305) (w 0x83a5cbc3e907be 0x11cc5cb4b9980f6 0x2e76297855c9737 0x124a5cfc1df0421)) (q (w 0x236421a4ba18332 0x18f459b48d988ce 0x248c1fc463d8696 0xe2c1bd4ba3887a) (w 0x2bc25d2c4d1099a 0xac418f4af195fa 0xb4a5d3c23315fb 0xda41a14ba984ae))))))))) (q (q (q (q (q (q (q (q (w 0x2e6e2398b9b1646 0x82a5d5c16f063d 0x2ac1684bad8332 0x41c4a94baf85aa) (w 0x2ec60c2821092a7 0x272a5d9c2470a31 0x17c40fe4bb58d76 0x1bc41d5880e976f)) (q (w 0x23ce47983149773 0x14aa5ddc0a70025 0xeac3784bbd84b2 0x2f060f2896e977f) (w 0xa2a57dc1d315f5 0xa5c4794bc38346 0x2f160af871491e7 0xb1a5e3c1c903f5))) (q (q (w 0x7244224bc98c1e 0xb7c0aa83129797 0x2f2e5e587b4979b 0xb125e7c4690989) (w 0x76c26849199232 0x2f4e1b4849697a3 0x116a5eac1890ce9 0x16242c38bd7871e)) (q (w 0x2f6e123851a97b3 0x15aa4f2c1bf13c9 0x146a5eec52d0806 0x17c40fd4bdf92ee) (w 0x2f8e123827a97c3 0x25ba547c21b151d 0xb0a5f2c32708f6 0x2fa613d8be783e6)))) (q (q (q (w 0x2fae01380290931 0x23225f6c49b09fd 0x3725f7c0db01b2 0x26925f8c007001a) (w 0x26e426149a582de 0x26860df89a097e7 0xa2c14380db1775 0x2fde0c4884297eb)) (q (w 0xb0a5fcc4a90925 0x23925fdc23f05c6 0x258a5fec0cf01a6 0x12cc2814bff830a) (w 0x300e2a183789803 0x30162a18a07172e 0xe2e266838b09a1 0x1f22603cb9706f1))) (q (q (w 0x1baa604c7cf074e 0x17ba605c3b7074e 0xe9c3eb4c0d8312 0x304636587cc981f) (w 0x2efa5fbcbf70f31 0xbbc39d4c0b9816 0x305603280929827 0x2082604cc090fad)) (q (w 0x2dbc3c94c17874e 0x3066228846696df 0x281a60dc1b10ad9 0xd5451b4c07980e) (w 0x307e1bd8c1d800e 0x1632610c3a71015 0x308e17089bb9376 0x73e0e785ad0bcd))))) (q (q (q (q (w 0x19e22f3c5070f41 0x1445664c25874e 0x1b8a028c20d0416 0x309e3d78acd8752) (w 0x142614c11b05a9 0x1f22615c2d5175e 0x1542616c6e50756 0x23a2617c52507c6)) (q (w 0xea43e44c318102 0x1fc6184c338f9e 0x30ce61986e49863 0x10343e74c3582d6) (w 0x1afc2b04c378f96 0x30e61d486e48d7f 0xa461dc36706a9 0x6c41074c3d8932))) (q (q (w 0x1f4c1a587ca987f 0x310e23984929883 0x1f22622cc390f91 0x149a623c7cb0696) (w 0x6ac10540ad815a 0x312e0ea8c498362 0xf32626c3450931 0x313e2c4852707c2)) (q (w 0x1eba4dfc9bf0a99 0x314637187b50752 0x1ed2629c3a91031 0x152a62ac16b159a) (w 0xea44cc454b937e 0x111422387489333 0x1b0c1d4893e937f 0x46c08c88ea98af)))) (q (q (q (w 0xe9c39a4c598f6a 0xe9c41c4c5b8e86 0x1c5262fc80d18bb 0x122a630c83d083e) (w 0x111c3964c638d0a 0x111c3954c658f6a 0x31a6273850498cf 0x1b0a635c67d08dd)) (q (w 0x31b6040807d00fe 0x2192637c3a70df1 0x9741694c71876e 0x31d61d486ee98e7) (w 0xe9c3884c77901a 0x31ee1d486fc98f3 0x114441f4c7d9036 0x203263fc9bf0e72))) (q (q (w 0x272440c4c818752 0x320e2a185869393 0x3da448c891168d 0x34c01c80fd1306) (w 0xdcc1b78a289307 0xac4113831e990b 0x3226159831e990f 0xe407e4c8b844e)) (q (w 0x323e1c784ee991b 0x83a648c3a90e21 0xec0484c93832e 0x325e0e989ac992b) (w 0x326608c80cf0295 0x2aca64dc1d51749 0x2efc4234c9d8a5a 0xea43764bbf901e)))))) (q (q (q (q (q (w 0x1baa650c80b193f 0x2efc4ccc99918de 0x31be117822d177f 0x328e3f683a90fc1) (w 0x329610781ad0121 0x2ea24a5cc7f1295 0x323c2c440ad815a 0x65c5cc4c8f8b0e)) (q (w 0x32a60d7856c994f 0x32a42a783e91135 0x83c02981de8a9f 0x6c40d58c491957) (w 0x32be24e84fe995b 0x147c23b4cb18436 0x32d617b83189967 0x32d265bc4a90a09))) (q (q (w 0x12d42844cb98566 0x32f60af8ac09977 0x130265fc3710875 0x12c42494cc18392) (w 0x124c0da820e9987 0x331e21f858a998b 0x24b4426859910ed 0x280447087ce925b)) (q (w 0x168414b8ab091c3 0x227c36a4a0182be 0xaa42b8489f88d6 0x103420a87168553) (w 0x1c8c207884a9993 0x107c3894cc99992 0x3326664882d1042 0x97a665c2a7063d)))) (q (q (q (w 0x202a290c521015e 0x1c72666c711081e 0x2122667c845081e 0x1c7a668c721081e) (w 0x25a44104cd3874e 0x14e029820a99ab 0x335e14a823f0c55 0x83a454c1d71151)) (q (w 0xe4c033405380a6 0x2d1c356851c99b3 0x6bc1074cdb8786 0x15c46644cdd836a) (w 0x66430e4cdf8806 0x338e22e843499c3 0x339615a82f50635 0x19bc44b83091579))) (q (q (w 0x162a55ec4450d96 0x111c21d4ce789d6 0x33c06988f899d3 0x19417e858a99d7) (w 0xd042154ced8726 0xcbc23c4cef867a 0x2d8e1968b6288f3 0x2772678c177174d)) (q (w 0x5cc67249dd8656 0x33ae06a8cea99cb 0x185a596c5951659 0x16444eb46178b1e) (w 0x2e2e2c78b8a93af 0x32c25f2c17f17c9 0x16843b54cb18b2e 0x270619289c08ed7))))) (q (q (q (q (w 0x2b1a58ec0091639 0x5ec0e74ac78902 0x2dd60ac8b74839f 0x2832452c5971149) (w 0x11fc26f4a0d8b1e 0x29f619b8a7c89bf 0x2e324c9c5991325 0x164c5ad4b8d8b2a)) (q (w 0x2d7623f8b5c96b7 0x2952524c47d1491 0x166c5174a558b42 0x133402d837a945f) (w 0x95c0564cf38996 0x2bee0068afa815b 0x260a547c59f151d 0xcf453e49838012))) (q (q (w 0x264e0af899294fb 0x2c1a23ac00b08e9 0x16546114b078b2a 0x33b61c88cec9847) (w 0x1b32556c5a11559 0xef450b4cf585be 0x33e627387a099ef 0x223423986bd06a9)) (q (w 0x33ee23584888d7b 0x119a67eccdd0a11 0xea437f4cff919a 0x1cd2681c81d1a03) (w 0x341e36e8d058752 0x122a655ccab0415 0xdc431e4d098696 0x20741a588628c7b)))) (q (q (q (w 0x34360a1831e9a17 0x142687c1530e5d 0xea440d405180ae 0x83402b814a9a23) (w 0x28141bc4d1380fe 0x132c02d81da9a2b 0x129268bc4cd00b7 0x68400947298e52)) (q (w 0x30ec24c4d1997ea 0x2c0e06c8b029877 0x346e4188b471041 0x14bc4174d1d9092) (w 0xdc42624d1f9056 0x1a61c980689a43 0x30ba52eca5d05a5 0x67430e4d2384a6))) (q (q (w 0x34961298b13185e 0x1422693c3c30a2d 0x6a45894d29896e 0x34b6465851a9a57) (w 0x34be3a2844b1075 0xc62698c5d70c31 0x157a699c2b3044e 0xce45874d35893a)) (q (w 0x832587c32f0656 0x94c1684d378462 0x2c4c01582889a73 0x88431a4d3b84a6) (w 0x34fe29685869a7b 0x15322a5c54b0b0d 0x2ca6647854b1652 0x9601380250515))))))) (q (q (q (q (q (q (w 0x185a356c6ad0a35 0x68c1434d41920a 0x232e46586168347 0x350e2c78a350c2d) (w 0x10e464ecc9d0af9 0x1b5c44a86610d8e 0xaa65ab82a89a8b 0x8d45abc4ad0a11)) (q (w 0x141c26986829a8f 0x15b45aa85709a93 0x353615984b11a97 0x9f26a7c2b30ad9) (w 0x19041ce4d51848e 0x36c4f74d538dae 0x65414540d981b2 0x160c2824d558556))) (q (q (w 0x220c0ff4d578ada 0x146435481fa9ab3 0x298c25a8d568d53 0x150c2b64a63846a) (w 0x1ecc31e87b09ab7 0x18f63dd87bf0f72 0x20c26aec68d094d 0x9ea6afc80f06e2)) (q (w 0x11ac0c48cc1136a 0xacc53149b5848e 0xe041e9868c94c7 0x147428c835b094e) (w 0x26d4244848d098a 0x1a4c342846b0392 0x9ec2fe89770c02 0x82a1adc189048e)))) (q (q (q (w 0x283a346c185037e 0x1c844dac599083e 0x54c36d4d619092 0x2f842c64d6382ae) (w 0x1e940c488609acb 0x18b61c1862c9acf 0x2f026b4c5910da9 0x10e0ff81fb0086)) (q (w 0x2ada5e0c16f0639 0x157c2fb84890a5a 0x2ade44485b313b6 0xa026b5c21b0625) (w 0x60a6b6c097048a 0x2d426b7c48104d6 0x26f45714d718962 0x4cc03284589ae7))) (q (q (w 0x13a45924d75826e 0x1cea6bbc571151a 0x5b40b287cf179a 0x2f6e1e18bda9af3) (w 0x18142af848517c5 0x121644a858d0d76 0x1f5a58fc52d163d 0x2e0a43dc9d310f6)) (q (w 0x6cc04649d38b2a 0xa645584b83811e 0x35f6116831c9af7 0xcbc196833b14e9) (w 0x35fe129852694eb 0x34da6c0c05317e9 0x34c0a54d3780fa 0x18ca6c2c0811b07))))) (q (q (q (q (w 0xa843b54d87889a 0x2a861758aa09b13 0xb84596846113ad 0x18d2596c6c70c3e) (w 0x361a6c5c44f089a 0xe142bc4d87889e 0x69c06b828a9b1b 0x36461af855c9b1f)) (q (w 0x7ec0fe80190325 0xeb40f384e28033 0xb6c2d8419389fe 0x138e10d831305ba) (w 0x1ca26c9c2950b61 0x177400c472985da 0x6242444d958b56 0x641ed88929b2f))) (q (q (w 0x17c420b85dd141e 0xb742c686350b56 0xa7c18981c909c6 0x347c5d940199162) (w 0x305c40544e39056 0x16ac2ee81909127 0x17760eb820c8323 0x1302110c22116bd)) (q (w 0x15645074b5f8d26 0x362c2acc8950d8e 0x2e2c18883a30b62 0x22542ac896a9717) (w 0x225430f8b8a8ab3 0x2e2e04088c892d7 0x15b25d9c1a11191 0x13a42834c178952)))) (q (q (q (w 0x366e0cc8cc29b33 0x17542704d9d88e6 0x367e4ac84c089c3 0x256a3c3c7870b19) (w 0x134c5464da18936 0x36961d388289b47 0x2d8a556caad1051 0x1874107814b1152)) (q (w 0x1bb4292852700fa 0x584080852d09a6 0x35142be857f029a 0x1b1c10984450622) (w 0x274c40f88210c3e 0x1f2c1708595112a 0x1dcc50a4b638f62 0x15b423483bb0936))) (q (q (w 0x15f429685250a4e 0x20843638685088a 0x207c44a86d51016 0x20945b1828f11fa) (w 0x1ec43e582e10b2a 0x2ab61d38aac8ee7 0x52a5b1c5951581 0xf326d3c0cf021e)) (q (w 0x32721f1c52b07c6 0x111444a8a150d8e 0x11cc4138371193b 0x1cdc03e8da707c6) (w 0x5643898da98dda 0x2d8c0a6815f02c2 0x208440582e10b2a 0xb845564b63903e)))))) (q (q (q (q (q (w 0x5646d44aad888a 0x1c4c556814d02c2 0x20845b188fd052e 0x1e543b9881f1016) (w 0x1ec43e582e10b2a 0x2ab61d488208ee7 0x2c1c0df82130419 0x1f464f4b639846)) (q (w 0x2d8c64fc80b1042 0x1e5441582470f96 0x1f44d64b638f62 0x20840df81610dda) (w 0x1ec43ca82471846 0x2d8e41587cb16c6 0x84405d81850501 0x1dcc5b14da98296))) (q (q (w 0x8bc11689688ee7 0x36ae0b98afc96c7 0xe141ae83dd158d 0x119c2bf81250afa) (w 0x2d8c41043dd88a2 0x20826d6cdab16c7 0x36c63768daf876e 0x36c26d9cb630ee5)) (q (w 0x20826d8c829045a 0x36d60b78ca19942 0xc7c0d58c9f041d 0x1dce3b98db31b6a) (w 0xf726d9c4ab0a11 0xf5c2104db7971a 0x1114365857d06ba 0xa440c18647103e)))) (q (q (q (w 0x241431483110532 0x19bc2c68c2303c6 0x8f43ac8823160e 0x1e5406f82e10b2a) (w 0xa5c65e44218f96 0x16543ca84210e26 0x1dcc41087cb05c2 0x6fc6d444218f62)) (q (w 0x163461181010c0a 0x191e170859514fe 0x191a65ec3a71255 0x1ec40b086ed00fa) (w 0x1f2c3b9823d0f2a 0x10864108421029a 0xc72217c22d085d 0x2ab4376464796c6))) (q (q (w 0x2ac64f814a955b 0x1dcc0b48259014e 0x36d421047738842 0x327c1808646993f) (w 0x10863b984210aea 0x331a323c4ad18d1 0x14b44b8477389a6 0x6bc2758caa993f)) (q (w 0xadc5038d5b164a 0x36d62c185069b53 0x225a559c5431565 0xaf43154db99992) (w 0x13b469483429b77 0x36f62238b609a53 0x25a21e9c3d30a81 0x25a6410822b0452))))) (q (q (q (q (w 0x6426dfc4b50a09 0x91c2fb8d51003a 0x8320c8c2db05ba 0x12140c84dc180d6) (w 0x1d64411882d11fa 0x14642c686050f96 0x20ac123866f12ee 0x2c942b841918f2a)) (q (w 0xadc27684b51b87 0x371e3f28da51b8b 0x4dc09d817119b1 0x2ef400680ab0146) (w 0x16242c5851f0a42 0x36a4537413b84b6 0x23f4290c7e50a86 0x18a418983110426))) (q (q (w 0x1f2c210882f0b1a 0x1ec43ca82471056 0x1c4c14b8ac099b3 0x33663e5879519b2) (w 0xe726d4c2130d99 0x6141b88281003e 0x834105880b00d6 0x16ac2f085a303a2)) (q (w 0xb0c14881bf03c6 0x190408581090622 0x29fc31486050b72 0x36a42c686cd0dae) (w 0x1d6441187e3103e 0x1f2c0f887950f62 0x168441041d199b2 0x17860b0882083c7)))) (q (q (q (w 0x208266cc10114fd 0x1bb26d4c71302be 0x52a6e4c5e10452 0x2bbc13f4dcb8176) (w 0x18142dc88fd058e 0x8340df858d0a42 0x1f40a6820f030a 0x7446e485e10dda)) (q (w 0x108441787cb03c6 0x7446d487b10f2a 0x26ea6e6c7cb03c6 0x20ac123820d037e) (w 0x1bb403e8dc91b9a 0x1e543d881d10bc2 0x1b420e8c7cb03c6 0x106c20b8dcd8b62))) (q (q (w 0x148441688fd112e 0x78c3ac88230fc6 0x1ec43e582db05ba 0x25a42c4852d1042) (w 0x20bc40581d105b2 0x371c0c845218842 0x162c410852d0a42 0x20bc0f8880b0b12)) (q (w 0x74416c81e30842 0x2ac20c8c7cb0f62 0x1c4c14b81e30426 0x150c6dc882c8a43) (w 0x108441785890a5a 0x36e60858a3e92d3 0x168c105881f037e 0x3045f181850b56)))))))) (q (q (q (q (q (q (q (w 0x16343158605017a 0xa5c3ac88230fc6 0x14844b4882b048e 0x1e540c88713052e) (w 0xb6c16e82d903c6 0x3063d887cb03a2 0x6461f184c919c1 0x148641588b517c5)) (q (w 0x83c10681850322 0x1e5409d8da70b16 0x36a43d88421105e 0xc24376807d1b92) (w 0xb64060814d0bc2 0x3063e581e303a2 0x9140c8c36f1381 0xb1421d83d106ba))) (q (q (w 0x111c55d8dbd135e 0x202c40f89ff1042 0xc4c30f860d11ae 0x1cdc16f87951046) (w 0x84c3e587b10182 0x20820e8c7cb03c6 0x1f2c0e881e382b2 0xb0a0e8c0c10e6e)) (q (w 0x17ec3068be30d1a 0x150c2c4468d848e 0x9141e88190916b 0x36f421d84670746) (w 0x235c34688cd058a 0xc4430f86270c1a 0xb7c3ca882311fa 0x1f2c0ac85a1088e)))) (q (q (q (w 0x20ac1238a7e8323 0x25a606082fc8d1b 0x6444b488b50d19 0x207c4ff88210b42) (w 0x1cdc16f81d11016 0x20bc3ca87b10182 0x26ba060c7cb0842 0x36920c8c61f0c1a)) (q (w 0x7461d486ed0462 0xb04261468d9042 0x198434985f70876 0x23bc36b86d50b66) (w 0x32ac413818506e2 0x1ec428384d309ce 0x168421f868d1b4a 0x20bc3ca882d1042))) (q (q (w 0x202c06087cb0842 0x16042b5468d903e 0x160625989490a0e 0x25a63f28ae31b4a) (w 0x36f4415823d1565 0x183446b89af058a 0xe1c0f588bc9383 0x49c233829107b2)) (q (w 0x19a41888313024a 0x5644e0861f0b9a 0x25a439b89ff05be 0x20842d0868d03a2) (w 0x30421f880b103e 0x1d6441187e30f96 0x108441787950f62 0x6e46348cac8183))))) (q (q (q (q (w 0x7464a28caa824f 0x36d4210882f133e 0x2bf20f5c421105e 0x165c69a438782da) (w 0x20840f58da487b3 0x7ae40580c116c6 0xc645e0812719a9 0x20bc0608b6303d6)) (q (w 0x332454e41eb8842 0xbec39b83870e26 0x20b44108599087e 0x1a365e08aac8b9b) (w 0x7ac5b1880b0b9a 0x7ae210882f0182 0x32222e6ca631b61 0x20845318829134a))) (q (q (w 0x20bc06081eb0b9a 0x24ac28440c18842 0x86c58341eb9052 0x17362348cc08843) (w 0x247c60384d3130d 0x25a62228ac2917b 0x80424681c908e1 0x16fc0668017003e)) (q (w 0x8fc1228b8f0bb2 0x62413d827f17c6 0xb844b4881e930f 0x165444a86c71042) (w 0x20a441789d30426 0x23f441789d30436 0x1ec406087770f96 0x1b2c1b184a692d3)))) (q (q (q (w 0x1434238881f0912 0xe8c25349a58aa6 0x35b4066801f0916 0x20ac12389af0502) (w 0x17642df868f134a 0xa4414b8b8f0b62 0x208c5838311042a 0x6242a982e10eb2)) (q (w 0x16342dc86050c52 0x26962ca88ef13b6 0x207c122810914fd 0x70403985ab0b46) (w 0x7ec0ff8291038e 0x1d6441187e313a6 0x16342f8818905c2 0xc344c349c18b2a))) (q (q (w 0x1d64411815f1382 0x276c2c686050be2 0x26924e0c59511de 0x202c4e08b070436) (w 0x202a4d2c8250976 0x2e3c02085a300e6 0x2fec1638201048a 0x209c0e481fb1846)) (q (w 0x1d6441187e3134a 0x16e42f8818905c2 0x26962ca88250b1a 0x27062c686291641) (w 0x18141228d6d14fd 0x86c0f54a9d8b1a 0x20bc58381eb8426 0x20a44958d76955b)))))) (q (q (q (q (q (w 0xe9c559c4830fca 0x202c0f589d3051e 0x120c556815f0e26 0x7ea0f5c82f134a) (w 0x16342f889d304e6 0x3302556cc230b2a 0x176465b846f09a6 0x84c10d8b8f1052)) (q (w 0x308c5fd8247155a 0x26cc0f588270392 0x208c2c6866f0b72 0x269424185950eb2) (w 0x1ec44108969105e 0x1f2c06087770f2a 0x22f623988bc83d7 0x20a24b4c88912e1))) (q (q (w 0x11c424449a592b2 0x71c0c3896c9643 0xb40a54b638382 0x27fc1aa802902d2) (w 0x40423983670932 0xb6426d857e8053 0x5a42d1831d0b56 0x27fc222810b0212)) (q (w 0x1d6441187e3103e 0x208401488270b26 0x5a439b44db8426 0xb1c16c82e9063a) (w 0x6240c3882509b6 0x7f41008213030a 0x332451e44db97f6 0x5340b4816d0e6e)))) (q (q (q (w 0x327266ac8210b26 0x2374161823d072e 0x16aa69ac5930cde 0x4242d18d3505ce) (w 0x104405881f00e6 0x2fec3ac88230fc6 0x20842c9866f11ba 0x35b6022896c9a6b)) (q (w 0x7ec40f81871462 0xb64173831d0426 0x136c69a82c9058e 0x19843ac88230fc6) (w 0x19bc48288dd0dae 0x20842c9858d0be2 0x19141e5843489b7 0x14ec26785ab06da))) (q (q (w 0x15fc2be84d30a72 0xafc40f84450212 0x198428687591046 0x164c33789050dae) (w 0x209c0e081bf1042 0x11146a243cb8392 0x29fc11e881f0b26 0x27c2322c8210b26)) (q (w 0x20bc0f5864505b2 0x136c1e586458f62 0x3043bb879519aa 0x20b441781eb0f62) (w 0x33241748b5a8797 0x5a40b686ed0e6e 0x33226dc82102de 0x16fc0fd862b030e))))) (q (q (q (q (w 0xc6c2d58213051e 0xb0c16c82e7063a 0x17c433788dd17f6 0x111440f4b5b8b1a) (w 0xafc69acd4319ab 0x1d64411809d16b6 0x2d6e12388210b26 0xa3c2ec848508d9)) (q (w 0xb64171831b0b56 0x28fc4d781c90382 0x138c28d897516b6 0x225446e89770d76) (w 0x347c12384db0cde 0x208c41683cb1056 0x3043bb87950eb2 0x20842c981eb0f62))) (q (q (w 0x5a44ff43cb905e 0x6c0f6896c890b 0x624246820103f6 0x1a8c603882508d2) (w 0x15fc1b6852d09a6 0x11140858c9d0afa 0x1e543ac88230fc6 0x276c2c685f1120a)) (q (w 0x2374161823d11de 0x7b640f85930cde 0x20a426dc2351911 0x209c40f844513ae) (w 0x164c337890503da 0x10404b896e83db 0x7ec0fe862b030e 0xc7418d8213051e)))) (q (q (q (w 0x7b416c82e7057a 0x1d6441187e317f6 0x17c433788dd0f2a 0x52a0f6c5930b1a) (w 0x2ec0ff84e380d6 0x62464482810426 0xb0441388bd104a 0x7b40df81c9057e)) (q (w 0x24143ca8101090a 0x163430285f10cde 0xc6a0f6c8210b26 0xba439b81690566) (w 0x9942be46a385b2 0xba422883dd14fe 0x1f8c0a681690e6e 0x241436b88cd0ba2))) (q (q (w 0x7b432285930cde 0x154c41788210f62 0x1ddc0f5850d0796 0x70456941ed8182) (w 0x10641d7857f0586 0x283c36388dd083a 0x12ec44a866f1b5e 0x11442c988230fc6)) (q (w 0x7244dd43dd9042 0x1cdc1ee87128c8b 0x5bc0b4816d0dda 0x164c3228827029a) (w 0x1ac6e543dd9042 0x2d6e0ff82811377 0x14dc5ad818712dd 0x23c448286050afa))))))) (q (q (q (q (q (q (w 0x20a46b4866f0b1a 0x235416181c109b6 0x42c0848c890426 0x208c3f1881f088a) (w 0x40412385930eb2 0x2084415824707ba 0x23562698cb687bb 0x20842c983dd14fd)) (q (w 0x7b4351882b048e 0x1ddc3ca87b10796 0x7ae0f5882f0182 0x276c6c48987061d) (w 0x23bc31485f10c0a 0x141a0f6c5a10b1a 0x86c41483cb89ce 0xf762d0830f0426))) (q (q (w 0x208c41688fd03d9 0x1e543e588210eb2 0xc3c3b5898683db 0x11a460246a38b42) (w 0x150c2b6849b0912 0x1e5447789db0312 0x36a663488289aef 0x122c109821b0936)) (q (w 0x16b400b801f03fe 0x209c0e381c10306 0x91c32282c30502 0xa3c1488d771056) (w 0x17c430289db0d46 0x23bc54e88dd0c52 0x208c3f1866f0b1a 0x62441085a10eb2)))) (q (q (q (w 0x1ddc3d881ed0f2a 0x7b63e581eb0182 0x72441384e7123d 0x33400b8201037e) (w 0x8fc41481830b8a 0x17dc13f821b042a 0x17c43028d89061e 0x208c2c68a9d0c52)) (q (w 0x1ddc3ca87b10eb2 0x20842d081eb0182 0x16843ca87b10a42 0x131441345219042) (w 0x1242ec846f07ba 0xb1c11f896d171e 0xc3c10a81f30586 0x163446e89b30c52))) (q (q (w 0x208c3f1850d0cde 0x16840f587b10eb2 0x1ddc3ca81871042 0x7cc18743dd8182) (w 0x237431482c30d47 0x20ac123866f0b1a 0x1e543d8852107ba 0x20842d080c10eee)) (q (w 0x1f2c41688fd104a 0x32dc414452183da 0x7ec26982130436 0x11cc41381c90982) (w 0x26cc2f88c0508d2 0xd0a6c4c66f0b1a 0x36244124daf89da 0x209c275891e9b13))))) (q (q (q (q (w 0x1c4c32281bf164a 0xa5c13982c30bbe 0x19bc1ee88dd051e 0x20946c487950fca) (w 0x1ddc0f588210b42 0x14721eec7b10182 0x11b41e9c51907a6 0x16ac2d885d90d6e)) (q (w 0x9ea6d8c2911b13 0xb0c0e08db10d46 0x23744bb86290c0a 0x91c322866f0b1a) (w 0x1d6441183dd1056 0x3043bb87950f62 0x20842d081eb0aea 0x11cc60243dd8aa6))) (q (q (w 0x7b41ee85208d47 0xf6c29f41ed8f96 0x261c20f897514aa 0xaec0fd85b10d6e) (w 0x22244ed85f717c6 0x163447785f10c0a 0xb6c16e85a10312 0x33420f8a2e87bb)) (q (w 0x2e3c18588290b7e 0x8040fd80170436 0x17dc13f82450576 0x148616d87591046) (w 0x11cc2928c9f0925 0x139410d88b8930f 0x13142608381008a 0xaec4b68987104e)))) (q (q (q (w 0x16c434e87e3047a 0xb6c3ac82dd1046 0x158c09d8cc8993f 0x124c1b3849b15c6) (w 0x16843f28473130e 0xb7c39b82d91042 0x20b43e587b103da 0x1cca09dc1eb11fa)) (q (w 0x7242628a3f0092 0x327c315813b104e 0x60c2d585d908de 0x22242908185030e) (w 0x26cc31485f10c0a 0x1434337858d11de 0x209416d82dd0b42 0x7b441688fd07ba))) (q (q (w 0x7ac2ba88210f96 0x1ec43ca80c10eee 0x4ee3f188230eb2 0xf242d681c71b71) (w 0x146428e85310132 0xd9e31b866f12ee 0x1245478b910985 0x25c06685ad02be)) (q (w 0xd9c23681c9147e 0x16c42e285d90d3a 0x2f8c0c381830b56 0x18ac4d986290c0a) (w 0x20ac123866f0b1a 0x208c3f183dd0276 0x3043bb87950eb2 0x20842d081eb0aea)))))) (q (q (q (q (q (w 0x1ec40f682db05ba 0x4ee47e882d0f96 0x62465889e70bed 0x2c94500871287bb) (w 0x126c414856b0436 0x11a430e848909ce 0x22d422a845706f2 0x20843f285431906)) (q (w 0x28ca290c1890906 0x150440f83d707b6 0x5c2d680990a36 0x7fc35b81c7057e) (w 0xc1c0c185b103f6 0x91c5f182810612 0x18144ed85211056 0x163447789770be2))) (q (q (w 0x208c3f181890cde 0x20842d085750eb2 0x1cdc16d82dd05b2 0x1a52290c55305be) (w 0x1c4c660815f19fe 0x11cc2018b25104e 0x12bc1bc856b08d2 0x10fc22a8ae308ae)) (q (w 0x150c64188b509a6 0x209441085a10fca 0xc1c5e38db08d2b 0x1cce12382dd04f6) (w 0x207a4f3c10b103d 0x28fc4f385ad0212 0x1adc1e9846d0392 0x60c2d585b10bb2)))) (q (q (q (w 0x17c43028733030e 0x91c337858d12ee 0x1f8c29086951056 0x16842ba87591046) (w 0xb6c16e82d91042 0x4ec2a982df0e6e 0x1e543d887cb03da 0x4ee0f580c10eee)) (q (w 0x85c0a5816f0dd9 0x1f8c05d801712da 0x1ac08087591046 0xe1c38941ed8082) (w 0x7b4290c27f0536 0xb1c0fd82010426 0x12746d441ed8312 0x7fc24582130936))) (q (q (w 0x31a2399c017003e 0x6c41481ff0426 0x1224246849b093a 0x9fc6c9867d08e2) (w 0x71c0e0896d0e66 0x208c3f1882703da 0x52a00dc1890eb2 0x1ac08080bb090a)) (q (w 0x804109852103db 0x12160e482c703f6 0x70414a873312dd 0xb0c13d8281038e) (w 0x6243ac88230fc6 0x1484123801a8a43 0x18144ed8485104e 0x23bc54e88dd0be2))))) (q (q (w 0x6e0c4866f0b1a 0x7ec290c213070d 0xdb421e881e8e67 0x1ccc0df82c11702) (w 0xeec29689750e26 0x198411e852b0a4a 0x11cc47788890dae 0x23742f88485104e)) (q (w 0x20942c686050cde 0x7fa242c5990036 0xa6c0f687130a42 0x29fc13d87338502) (w 0x163430285f1090a 0x4858b32 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(12,1267249140149159756276875935785492801907950466920224600523183963258912),(13,42040750188700693116492034749004963887),(16,127242025229758921382625287),(18,101167351849095),(20,601709892007862221112120664091),(23,1044962122311205058),(30,954875284208885897),(33,411077715929231053555777641851216659103750),(38,1425454),(40,7158129430351393734795),(41,96768768655499),(42,129207784038539),(44,4722830402015615115286),(45,8707921672960638042283),(52,130302598029450),(86,1099011912359174291),(96,102266796630102),(108,824242304827080728),(139,846779545692643467),(147,9335137971074227372207),(149,14832328853),(157,105565600006230),(193,1819509228529090594),(199,1324087980348203014),(200,11843327642267988451354),(201,61151870920151990288516444850930188331),(207,129206173646947),(209,1040432681274720431),(225,264949393987766175309473398790),(231,163425616307353245215308726278),(232,1085496165540429999),(241,47283362340893),(245,138550948839510),(246,7120830554457245933583),(272,18777373921608059592012769921887248418),(294,34458075464566542386429970),(295,11289920815357093109778),(308,2028448957264014187374391117234197),(340,76171514204269011489194167),(410,14499591248083033849922),(424,846849518089030855946956030024),(425,15436677319),(426,13423403142),(429,163354646046384696539016463816118745096239),(435,36995687607346961306974541890120417255659078344710),(443,12175328513094859710474),(444,134156727894228),(445,13691871370),(451,12953452697),(453,129207784546474),(480,127005942538390),(484,12470404365078758055954),(485,139104396075184),(486,14228807826),(487,7018550608113173041256745646325834),(489,921139219441970303187357696050),(492,13872496542763753201720),(494,299615645646426766220475121711),(497,133605830836370),(528,4612194960923368480800),(532,16644776141),(534,122407429021691294494851138),(535,869298093920854161),(553,2515266406971510306941989988876316),(566,194620672491619),(567,194621209362531),(568,194621209395299),(570,68613440138143526198296711),(571,16242229475),(572,16242262243),(578,344406134539166356158478245592602987847718),(586,1044962122311188519),(593,1621357445551800392),(594,1621361843598311496),(595,1621361844068098120),(611,139101174431901),(621,136905372475552),(623,309519165997517732023196090402),(624,277331515939669825596508438562),(625,87971266215951),(626,13429788193594314162220),(638,38690090848689112069111840),(647,1085473625686147217),(656,12953264177),(670,13724918087124272185396),(671,13724936101522781667380),(672,13724936103172250435636),(677,1139547061408858300),(679,1135044011536875687),(684,316950433453469273119349243936),(704,9335174030110232223920),(710,3539072),(721,14351864145614343323654),(722,106664910053514),(723,14499438098204019736582),(724,14647012050793696149510),(725,1747451634491162658),(726,14942159955973048975366),(727,15089733908562725388294),(728,1842027226665943074),(729,3449143),(730,3481969),(731,2810167),(732,3547451),(733,1860111448459337810),(734,1769969632628015138),(735,3186967),(738,3318039),(741,3350811),(742,13356465085861937504303),(743,3416349),(744,3514653),(745,3318049),(746,1787984031137497122),(747,1805998429646979106),(748,3187043),(749,3187015),(750,1058442681200525451),(751,1139547611231617208),(752,47283362340881),(753,3350823),(754,3252579),(755,1062949579429642294),(756,316932297315451575566866841614),(759,576487143736918030),(760,3547439),(762,3350833),(763,11437526296992653131814),(764,11326598117525976858630),(765,3383607),(767,2548015),(770,3547447),(771,1409681662438375458),(774,3383611),(775,2580783),(779,14020088512500852293692),(781,3350845),(782,15705358563),(788,3547457),(789,576491542320398358),(790,2028471242602572963435951522136070),(791,14647165200672710262850),(792,3285347),(793,14942313105852063088706),(794,15052993570294320398402),(795,3318099),(796,12064621030353373036610),(797,3187019),(798,599233709660911500678794788878),(799,576529479565672540),(800,3514703),(802,4722848401019082522671),(803,1139543212648358064),(804,136904701657304),(806,13208413754460270772294),(807,284758853980834210783664201807),(808,3514711),(811,124804368777350),(812,2596457946921626782605488307961888),(813,2332704912893443004169322554933273),(816,3514715),(818,1085473625417711761),(819,80273610948643),(823,3408000),(824,80273610948709),(826,1035908187906162790),(827,1089951383434608754),(828,1080944184179867760),(831,3023207),(833,576529479028670524),(834,3481959),(838,869298093987381327),(840,2973999),(841,3481963),(842,42041886288384958145472215909275230255),(844,134156727779427),(847,702641815480746012),(849,1139547611231772903),(850,100617193570454),(851,113643749955257344492765209),(852,287236849347309189185243791398),(853,3449203),(854,1544798451580682290),(860,1116972981198831736),(862,1094503917638443208),(863,316949224343182217754622492704),(864,1053922586415644778),(865,657604719695413264),(866,11806479192865622130736),(868,73450914385104509913620614),(869,563003285842886688),(870,576496490458251296),(871,38689869442725882091987023),(872,123314123386402266375848002),(873,12765583798203610046490),(874,3473536),(875,3506304),(876,122408203798455938494070850),(879,1085473625417687185),(916,20771621583289988262575999413108768802),(921,3457026598941566863418557890813189492410990619),(933,4722758326827243421715),(938,11585118278274758623261),(949,11806353092076122865689),(950,309514329630174497402702397472),(953,139100838273117),(954,13355924648406880313355),(958,1396214294534086694),(961,106115490054193),(963,576493741612023834),(964,139104933011672),(1016,96718788228419618752167965),(1024,4722848418613416312911),(1084,783705507583754289),(1085,8855301942176215605295),(1086,16644964472),(1087,3383655),(1088,1044962120432017583),(1089,2941231),(1090,1117019159009239136),(1091,562985690770702365),(1092,3449209),(1093,316949224343213728106459562016),(1094,1094503917638443206),(1095,3383599),(1096,2596433184796295188168745448374294),(1097,925782),(1098,3383424),(1099,576527280542253112),(1100,2891904),(1101,136903694680231),(1102,247613398103517356856889933858),(1103,4722884455657577693222),(1104,12282380438),(1105,576527279736946744),(1106,544999334170386520),(1107,15200693644017212915768),(1108,1062978716488294539),(1109,1058448728514674830),(1110,11142297321521979711530),(1111,103366643630123),(1112,96718788444595699400957984),(1113,1080949679992873053),(1114,1139547611231649980),(1115,108205613165563492789141574),(1116,11142315338119512449038),(1117,8965991420966902775942),(1118,7707932216978113432205202107113532),(1119,316932297315501120111107194912),(1120,139104396075240),(1121,1139547611231568050),(1122,1139543212648317130),(1123,316950433269001832383797231648),(1124,80273610948694),(1125,13688047119174080364604),(1126,3514721),(1127,2892097),(1128,3481935),(1129,132504104665248),(1130,1121528813869989997),(1131,3383643),(1132,316941969902793790644325793824),(1133,2842939),(1134,3416379),(1135,105565599572026),(1136,16913006721),(1137,12885958746),(1138,80273610948698),(1139,1134987379708313724),(1140,864771402066083904),(1141,80273610948704),(1142,837749804301860922),(1143,3440768),(1144,3481903),(1145,316932297130984129881297854486),(1146,3449175),(1147,3383639),(1148,819735405792378934),(1149,1950085030084919310),(1150,1116998272918667321),(1151,1040432131183337622),(1152,136351656386614),(1153,2892119),(1154,3416445),(1155,1116998272918749241),(1156,14315123807345938333762),(1157,1139516821147631770),(1158,103366643826827),(1159,13873068506513700331576),(1160,29319845722916825407553568),(1161,102814740168794),(1162,1058448728581857446),(1163,1085473625686343855),(1164,18136064262251954405949466),(1165,18136064257745605194104854),(1166,1139547611231699122),(1167,1094504467595583658),(1168,3416411),(1169,2842967),(1170,9298280537558256320614),(1171,12765664863547799822362),(1172,1139547611231748312),(1173,1121524407836917846),(1174,16913465473),(1175,16644964481),(1176,139104395829424),(1177,16644571265),(1178,136351656714294),(1179,1089997560506671187),(1180,1134992872366907451),(1181,8929061886975671803965),(1182,15503745190),(1183,80273610948686),(1184,1053905541636317280),(1185,136354877939814),(1186,16174678183),(1187,842274297670213779),(1188,132505715417264),(1189,16912711773),(1190,16174678121),(1191,113647919167122581708537912),(1192,124528251543654244280893496),(1193,94905289007702009469853725),(1194,3039547),(1195,6494024117452704669832),(1196,16174678125),(1197,132506721845357),(1198,16174751920),(1199,131951059804250),(1200,1035927975893524519),(1201,100616455241779),(1202,103366642786347),(1203,4722911480553876947000),(1204,15533207919153485086776),(1205,1427417853996022267681481743029834482729631776),(1206,2028404386284037923462672724082694),(1207,247607957051759257103510880262),(1208,13873000952519625441336),(1209,113643749955256794804297784),(1210,13872496542762679066649),(1211,3416435),(1212,16175169585),(1213,11142315338119445266446),(1214,7708172398800220013494626989596701),(1215,34760417784597621097512998),(1216,14020376746725965987948),(1217,828750302836629639),(1218,6789199044230358679700),(1219,7626787720865035874071287012728888),(1220,13651153631026661179442),(1221,16175136817),(1222,1116976274834137143),(1223,9150422825756194070571),(1224,133605830336595),(1225,4464548965583463874585),(1226,13208332681418425950255),(1227,6272586602632224104499),(1228,16107307105),(1229,1139543212648317098),(1230,139102985822269),(1231,1139544862318485724),(1232,1360181105307025455),(1233,1116999922856960055),(1234,96764540330070),(1235,136355885498585),(1236,139102986403957),(1237,139100838338653),(1238,11745443982),(1239,11585073225236054728730),(1240,13355929156954310008879),(1241,3416427),(1242,544988887400054809),(1243,1116981224045748279),(1244,139102986403949),(1245,87971265175567),(1246,132506990731465),(1247,1134992874514653275),(1248,616567888761919251894818537504),(1249,13873055027051705081944),(1250,108208195993507317894889542),(1251,684599925757370391),(1252,1135040155125456974),(1253,13873000952519625211960),(1254,1139544860908855483),(1255,1044940678478299200),(1256,1080959577744744497),(1257,562985691509096496),(1258,1396207697464320022),(1259,14020088508102268911676),(1260,9150449786876590481433),(1261,3449191),(1262,121510599155912),(1263,1974508),(1264,1103501219409182857),(1265,930969599781064652067789275161),(1266,102814672379947),(1267,47282959638539),(1268,136903694680241),(1269,129204361674891),(1270,1914089222441615402),(1271,684627416971264024),(1272,12953551008),(1273,134156727500899),(1274,1094477526070509718),(1275,136905573728361),(1276,1094477526070542490),(1277,139104060383445),(1278,1035875196986581031),(1279,85767678812187),(1280,436884901674221593),(1281,14564253830),(1282,133605831188693),(1283,16712106200),(1284,100616455266454),(1285,1094498968359362743),(1286,563016481593032760),(1287,576514084792107040),(1288,576511335945879578),(1289,576511335945879626),(1290,563003285842837578),(1291,2028466290842674116885172300431366),(1292,4722929468560952786973),(1293,132506721984657),(1294,113648067033868521261965400),(1295,100063276326966),(1296,132506990731457),(1297,13356005721448725102666),(1298,136905372786864),(1299,869298094524833945),(1300,2028466291749516060052333485178886),(1301,16174096433),(1302,113647918950945949089202225),(1303,931027632500050764523907579929),(1304,12765709902292852490266),(1305,316941969902793790644325449754),(1306,3121280),(1307,15503999174),(1308,693638465322098830),(1309,693638465322098827),(1310,4722929486155286315037),(1311,576493191252230170),(1312,576529479565672508),(1313,12282175623),(1314,132506655146167),(1315,103375480398456633684475911),(1316,2454431560583041301546289728946210),(1317,136904701657271),(1318,2596457943597080882250798084653085),(1319,20771215838527408162140296918876635142),(1320,14564253847),(1321,4722911466257004249113),(1322,436899747295928345),(1323,123314123386402266375880770),(1324,1121530462130856089),(1325,9335174032308114620610),(1326,8633923006042299809963),(1327,106115221422225),(1328,106113609965617),(1329,139104932995265),(1330,995365892903338016),(1331,1040441478105342051),(1332,101167352127638),(1333,1121530463808970968),(1334,1085494518957539522),(1335,1139547611231781084),(1336,14020628948305098539068),(1337,12618009843415447429145),(1338,138555110088899),(1339,16712081644),(1340,806214705802043414),(1341,1094503915490492462),(1342,1139543762806857929),(1343,576493741612089370),(1344,626472924366164548418442690754),(1345,1139547061341741273),(1346,129758144512075),(1347,129758143471691),(1348,106115422896285),(1349,1139516821147566234),(1350,136905372827879),(1351,96718234826095207838384153),(1352,101167352135815),(1353,12617969311018599497743),(1354,116560246309013),(1355,14161469587),(1356,8633918497494601515146),(1357,2629760),(1359,103366643826845),(1360,15089999657227778498594),(1361,16617114724944771795730637837180223498),(1362,124806851911818),(1363,20106865608529699711243525526577840162),(1364,134156726853715),(1365,1630433372470599754),(1366,37781330205429361757511722),(1367,282281160218219458583758716934),(1368,576496490189815840),(1369,75264303281157988875632726),(1370,1558330689328922698),(1371,69955552220664109067963232467118645286),(1372,133603012305043),(1373,29319808829428677921341469),(1374,316950433453554844262793412673),(1375,106115489857593),(1376,576496490458316832),(1377,114856844986737211151712316),(1378,576529479565541436),(1379,297140974714950986839901093940),(1380,106115489988665),(1381,297140974715023048830643175458),(1382,837748702038319162),(1383,16617195862012337906097615151594356742),(1384,1666466567536140370),(1385,2271899778577775247328590166507564),(1386,1765472633627656264),(1387,277330306866276256178634063906),(1388,9335174031210750582995),(1389,136903694680181),(1390,103366642786331),(1391,119311173222552),(1392,9335137998014409965762),(1393,1139532215182966941),(1394,29319845722916825407553565),(1395,9335115460773275992221),(1396,106115489988765),(1397,1643868843061641250),(1398,87970997714971),(1399,87970459901975),(1400,4192714342501109059612010883309064809450373186),(1401,16175169681),(1402,127558852591799),(1403,8966180598543021744322),(1404,1094477525197996179),(1405,8929066404873044705419),(1406,106114684551321),(1407,136904768684185),(1408,1058449279075721355),(1409,101167351947411),(1410,930969599633468180381940777009),(1411,562985691509030944),(1412,12618036865563303231567),(1413,136904701575321),(1414,213862662848611),(1415,138554573152451),(1416,16617195862012337906097615703833329682),(1417,1094477526137757862),(1418,6490997537324055928353631408422944),(1419,109420847483397314911485994),(1420,1139547611097555175),(1421,136128068501605072126751667837006543773702),(1422,1089998115900416135),(1423,136901546647641),(1424,108211921663782136115421222),(1425,1044962122311344322),(1426,1121515617918664857),(1427,1121502421899804825),(1428,9335169527061636006076),(1429,96718788498638895130804256),(1430,1020100375472462402827751743536),(1431,1089974476467519658),(1432,576524531696156754),(1433,16175136953),(1434,842273746773524627),(1435,103367400792108542938767439),(1436,1612416766616059942),(1437,129758144053347),(1438,136904768684215),(1439,136904701575351),(1440,1094478076094898330),(1441,1139547611097555160),(1442,7969822190145161576593),(1443,12618090910408166268950),(1444,12618090910408166268998),(1445,73449401725068866288173190),(1446,16175136961),(1447,16712081601),(1448,136904768684225),(1449,9335174030110165246157),(1450,138554908754137),(1451,16175128752),(1452,1089973376754573478),(1453,6288294741278460830595027017523238),(1454,309521584144435491191459954722),(1455,1914089222441812010),(1456,12765561280206010277917),(1457,2028404386284037923464322595741730),(1458,100062068129809),(1459,57128644878783260614418486),(1460,100063142223926),(1461,819741454247182390),(1462,1360181098931675150),(1463,16107618358),(1464,316950432567985010340633247773),(1465,1080963972637253686),(1466,4612122915974116933661),(1467,819734303528837174),(1468,9150404751430072582169),(1469,100065222598710),(1470,6715258931800535851062),(1471,1058448728716075162),(1472,1094503917571096746),(1473,87970662170764),(1474,96768768458795),(1475,131953609941046),(1476,1058448728715903115),(1477,788210208736362582),(1478,114859759342597481028821024),(1479,117269494144196338226946082),(1481,96718788228419618550841369),(1482,122105197422654854925770786),(1483,133605831155925),(1484,792729752825897095),(1485,8966176092743431454914),(1486,113643749973274493660758104),(1487,8633913992245169733770),(1488,127558852821167),(1489,27506309415048039130251290),(1490,129207784259722),(1491,106113610752145),(1492,1094478076094660755),(1493,106115221553297),(1494,127005405601962),(1495,103366643761299),(1496,96218677100583),(1497,6752296552731505672278),(1498,15201166525826712928312),(1499,1950085030084952078),(1500,9664602208),(1501,873796744135131270),(1502,8966135548799832473746),(1503,1966224),(1504,106115489988753),(1505,1040432681274695830),(1506,684600475714592801),(1508,1364623676401860634),(1509,1053944573828915243),(1510,96718788228419618215272465),(1511,1630427866859126826),(1512,8670987639222433071242),(1513,1040450824424702118),(1514,69518621698681120282239015),(1515,130306960687260),(1516,1139544860371943580),(1517,111829918476942290041921591),(1518,136904767873113),(1519,1878064824006098994),(1520,1950085030084952102),(1521,11437499272096421175334),(1522,3652689537965578338310),(1523,94902890714777104454901799),(1524,6369444156507045711141828766867503),(1525,127008760782983),(1526,13577853047339735679024),(1527,100615448510550),(1528,100065759912075),(1529,109417121718520516639801386),(1530,873799495061913738),(1531,1035927976296177703),(1532,1121528813870399654),(1533,11585118260682304167978),(1534,84122774093914),(1535,100615380688935),(1536,136905372827849),(1537,1139547611231699156),(1538,139104933011682),(1539,136905574211810),(1540,16107700288),(1541,9664602191),(1542,4722830383871055749134),(1543,1080969470195392576),(1544,7084112727590109184032),(1545,702630267789516861),(1546,7563957791726800871560),(1547,1121530463808970936),(1548,106390195055573522660458525),(1549,136905574121649),(1550,127008761249931),(1551,1040455772428394696),(1552,7584096342),(1553,562985691509047338),(1554,8855094756801476567119),(1555,102264245854266),(1556,103366643761291),(1557,7158183480145401471146),(1558,105562780868672),(1559,1135043461848514738),(1560,864787345521631296),(1561,12886081600),(1562,105563922047040),(1563,105561237168192),(1564,864770299802542144),(1565,127008760971398),(1566,127008760971407),(1567,101716570980494),(1568,1035933472713662528),(1569,1094503917638443174),(1570,105562780737600),(1571,105560029061184),(1572,12416573610),(1573,129205167136943),(1574,127008760971335),(1575,9335151513209392218258),(1576,12483428410),(1577,133048558166033),(1578,837758051645251642),(1579,657604719695413345),(1580,85221144526906),(1581,131951865110556),(1582,131947905630287),(1583,16106922074),(1584,1116976276981891161),(1585,1914087023149891622),(1586,837755298839748666),(1587,6715317457704702402614),(1588,1139543212648366256),(1589,224308023312483),(1590,96217066496016),(1591,12953460911),(1592,1080992560543703057),(1593,8929070911221920907410),(1594,79171347497039),(1595,9664471130),(1596,83570467807256),(1597,1116971880478941263),(1598,136349106503777),(1599,138548934877277),(1600,6510297105),(1601,1139547611231781052),(1602,2028466291749516073564784185065478),(1603,106114617442457),(1604,136902151110816),(1605,136902151102624),(1606,7969822190145161576583),(1607,1139544862251368636),(1608,83569393467409),(1609,96768768458887),(1610,792721505616273550),(1611,102816082411659),(1612,842261101517365390),(1613,1058470169796796554),(1614,601692661014597150754736783420),(1616,1179734),(1617,1597457),(1618,792729752423243918),(1619,96768768483463),(1620,136905573728423),(1621,1053944579198673062),(1622,128655344214191),(1623,111225898316026438285582384),(1624,111225640025577860217970735),(1625,134705611301043),(1626,1139516821147680944),(1627,1121528814205984944),(1628,1139547607875936432),(1629,16712081584),(1630,9187527943502137311311),(1631,12765628834750780792858),(1632,13355929156955920621615),(1633,136904701657254),(1634,1040455770481934478),(1635,139104060145757),(1636,16644243545),(1637,106115154444448),(1638,83569393999950),(1639,1053925882802675799),(1640,1089954680358510679),(1641,1080947479962837016),(1642,68725987057750),(1643,4722911450863841484822),(1644,698128315013619762),(1645,34760233285634986286137366),(1646,15637799054),(1647,127555698098265),(1648,128658095595687),(1649,12765583798204617080906),(1650,1121502422637977753),(1651,1139539913106628796),(1652,12765583798203610013722),(1653,84122774093878),(1654,9334975844786243772557),(1655,14564303000),(1656,12953264273),(1657,129758144512204),(1658,4722659249284238802973),(1659,16617195862012035674642712044056494086),(1660,9335119983613550919734),(1661,13208386729564038815782),(1662,132502963740814),(1664,1134986279256858703),(1665,138548129792097),(1666,85768416755729),(1667,85771571437596),(1668,13208337187767973437478),(1669,1135033558256771143),(1670,106115221553295),(1671,7084252339176946802713),(1672,136347495702545),(1673,792729752423284875),(1674,134156727894237),(1675,1062978719843827886),(1676,7158165463547801387146),(1677,1540294300922478614),(1678,1540364119910842390),(1679,1135040155125456982),(1680,13355924648408021327914),(1681,9298276039463032807607),(1682,76171477315285562806436023),(1683,13651113095330339184727),(1684,9335137999113585967280),(1685,1094477526137757873),(1686,1715935237420761138),(1687,1089956880120168541),(1688,1427696060947857442),(1689,136902151209135),(1690,4612231017210728595516),(1691,132502896590993),(1692,1094478076094898346),(1693,1094477526137757831),(1694,18777373889419200718953653516160606242),(1695,139104060145781),(1696,15385147573955359113276),(1697,563016481593065532),(1698,601692661014597148005957599258),(1699,16175128769),(1700,8892123347439554625596),(1701,1135044011537268920),(1702,1135044011537260737),(1703,136905574121665),(1704,11437499272096421175318),(1705,576504187979350030),(1706,100617059246230),(1707,76473745654669068887064752),(1708,1616818657659502606),(1709,1139547611231748280),(1710,297139463225707137219013705794),(1711,7181434955),(1712,8928908745346887942176),(1713,684626314707345437),(1714,576487143736950822),(1715,9150620988537844391975),(1716,28455182449),(1717,96718788444595699669393440),(1718,16616871291457641157460452244946280454),(1719,1819518574713471010),(1720,136904701575361),(1721,76473450484245343789138077),(1722,623985859804967667872587481233),(1723,5132066197312469499768909656145967),(1724,792330290052163064847665594385),(1725,4722911454162376327200),(1726,869298093920878737),(1727,1099011913835569335),(1728,7158165463547868733606),(1729,720660613043437703),(1730,788217906056077447),(1731,122408351372412926619615298),(1732,503638508511097502809358322312611524608034),(1733,123315045737123898500644930),(1734,14020102025498824769613),(1735,1040432681274515591),(1736,13872528070710125068361),(1737,123617129618052973334986786),(1738,50180425894264476946820393908281098274),(1739,13208337187768711438383),(1740,132506923409584),(1741,136904701657263),(1742,1121529913650503855),(1743,13356528173640116355114),(1744,132502963200105),(1745,136905372786797),(1746,131947905597519),(1747,720662262310920334),(1749,106114684526745),(1750,869290945887281238),(1751,9335137999113586016450),(1753,132506654941360),(1755,19084547268775420035348979874608093885045610916422985799933978),(1757,38687876996188294187540502),(1758,12765583798204147130397),(1759,136905372827824),(1760,96768768688143),(1761,9187523495984113320089),(1762,9335174030111305908377),(1766,2028481146123145527934374881099810)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135c2c58d731051 0x19ec2378cc109a6 0xbec4f385ad12da 0x261c163882713fe) (w 0x8f4122827316c6 0x1f943ac88230fc6 0x61c0c288250a1a 0x126c27f8828953b)) (q (w 0x247c249899b09a6 0x6fc0f9891f88e6 0x2a7432282c3104e 0x6c4128485030a) (w 0x222433789b311ba 0x166444a86a111de 0x91c3998be2890b 0x11b429985188e67))) (q (q (w 0x131a54ec67b0306 0x1cdc3158b91851e 0x2a742d68103012e 0x71c0e08733030e) (w 0x91c4d786450586 0x17c430284851056 0x19bc2c688dd12ee 0x1d6441187e30036)) (q (w 0x3043bb87950f62 0x20b42cc813b03d6 0x8d4634401b9042 0x121624d849d1052) (w 0x105c31886b30a7d 0x12242af856308e2 0x1cce44489db0b32 0x35da5e3cbc10dd9)))) (q (q (q (w 0xbec5e04c9f8566 0x84c10e86ed13fe 0x27fe14081ed03fe 0x327c4158247135e) (w 0x163446e85f10c0a 0x16743ca81890cde 0x353a64fca631052 0x35ce2a18cff8962)) (q (w 0x35cc4124d7783d6 0x7ac410813b193e 0x6c3d880c10eee 0x17c44ff8a7e9b53) (w 0x91c2ce858d0c0a 0x64c24d8d4e93ff 0x14b404e85ad0d36 0x1f8c23485190a3a))) (q (q (w 0x20a42ce85750eb2 0x134c5f6419394c6 0x7cc0c984cd0926 0x71c4ff8185030e) (w 0x1a8441382c3037e 0x191453f88dd12ee 0x20ac123866f112a 0x1ec464f88251b52)) (q (w 0x167406087770f2a 0x7ac00d8a631052 0x364a00dc8210276 0xaec39981fb03d2) (w 0x1224238867d047e 0x7ea0c9c9db0312 0x1cce0f4869b8382 0x208c25d84850325))))) (q (q (q (q (w 0x64e28685750eb2 0xe3c1f08dab08b5 0x33242c485870a52 0x16642af85630a5a) (w 0x892294c821105a 0x17544b685f300da 0x9fc00b8529093a 0xc143ac88230fc6)) (q (w 0x8fc11e882d0312 0x64c30e8ac90426 0xaec10081fb0426 0x2084416848305b2) (w 0x64e0c487331112 0x143425d84851641 0x28fc0f68200890b 0x121441381c90a53))) (q (q (w 0x9ec1408d930cfa 0x18144ed87330326 0x16642c688ef0be2 0x20843ac8823105a) (w 0xacc6ad41938312 0x301423484890936 0x17560578258890b 0x167447789db0909)) (q (w 0x1ec40c98a631052 0x6c09d882103d6 0x3043bb87950312 0x16342f885288327) (w 0xa3c4db831a890b 0x16343028be30a53 0x17ce16c882d0b32 0x10c30480bd0549)))) (q (q (q (w 0x6240ff80170bae 0xa04147878304ce 0x17c4302873317c6 0x298c414859d0b1a) (w 0x20ac12385f30aa6 0x208c3f181890326 0x1ddc3ca87b10eb2 0xc1441081eb0182)) (q (w 0x10e00d82d90276 0x25b440f80450879 0x1f8c239852b0776 0x1b5c33087591046) (w 0x181413f8017047a 0x3043bb82010f2a 0x64e3d8858d0be2 0x332304cd6d0989))) (q (q (w 0x14b42e2878392ea 0x11a423785250cf6 0x5c0c988270c12 0x7ec1098ac904fe) (w 0x91415e82bb0402 0x1d6441187e3047a 0x181433789b305b2 0x17c439988ef1112)) (q (w 0x20ac41685990b1a 0x6c02188250be6 0x3043bb88210276 0x9ea0c9c7b10f2a) (w 0x4ec3ca81930a52 0x1634302801b05b2 0x64e410882d0b32 0x130c6608045155d)))))) (q (q (q (q (q (w 0x17ce0f481ef1172 0x139445c852d1609 0x134c1c080450b0e 0x1a742378cc1098a) (w 0x25b42d585b10bb2 0x9cc4c388270be6 0x8f411f82450576 0x15d43ac88230fc6)) (q (w 0x61c0c2882505b2 0x13e427240458a1a 0x16bc296869d0abe 0x134c1c080490b0e) (w 0x31ac2ba8cc1098a 0x25c45c85f30b5e 0x1d643f1827d03da 0x1cda024c2d913ce))) (q (q (w 0x91616c82e5144e 0x17ce30c810305e5 0x9142d585d70b46 0xa3c14d82950e26) (w 0x209c4f38049052b 0x208c3f18a3f0052 0x209418285750eb2 0x18142f8866f1366)) (q (w 0x143447788890b1a 0x7cc48f88268053 0x11401481bf0392 0x17c433789b3104a) (w 0x1a8447788890b1a 0xa60c38185112a 0x3342d8826f12e9 0x17141b3846d0cfa)))) (q (q (q (w 0x25c0fe81e9153a 0x1d6441187e303da 0x16342f8866f12ee 0x91c51f88ef1112) (w 0x14c41e440458b32 0x146428e81070206 0x19f430c846d05e6 0x2a746c985d70c6e)) (q (w 0xa3c14d8713048a 0x12ec0228dbb19ae 0xc142ba87591046 0x91c51f866f12ee) (w 0x9bc3c140458b32 0x168c0f485c30b56 0x7b404b88b9000a 0x1d6441187e31aa2))) (q (q (w 0x22242c686050be2 0x279c14a859911de 0x1f8c51f8045104e 0xc142ba87591046) (w 0x1641582470b32 0x146c33e85330b61 0x2a741b3809908da 0x18aa022c66f12ee)) (q (w 0x2a742d680450a52 0x140e481c70382 0x61c014882b048e 0x166433789770326) (w 0x1d6441187e3105a 0x3043bb87950f62 0xb6409d882103d6 0x20aa002c0430036))))) (q (q (q (q (w 0xa63ca82471ae6 0x20940028d770275 0x7246c440458086 0x9ec1408267090a) (w 0x25dc3ac88230e66 0x163430285f10cde 0x8745e340498b3a 0x3360f681fd0426)) (q (w 0x16c417284c70e6d 0x12920c9c7591046 0x7a40f784ff06be 0x175c2f98be483db) (w 0x1adc1e989e703da 0xa3c13381930d1e 0x208c51f80cd1b76 0xc142ba87950eb2))) (q (q (w 0x298c414855305b2 0x1a842c685f112ee 0x20943378029112a 0x99c04c8d50819b) (w 0x146c236867d0b5e 0x7046c4826f0a32 0x61c06681c9038e 0xa4022882b0092)) (q (w 0x19bc2c689770c0a 0x1ec43ac88230fc6 0x209400d85750f2a 0x3043bb80430aa6) (w 0x1453188290b3a 0x16410813b03d6 0xbcc08281030b59 0x6e0c185d70c32)))) (q (q (q (w 0x83a014c645104d 0x1f46d388a91766 0x15fc376873709a6 0x1b1c0a685e102b2) (w 0x274c44a85590426 0xb844c987130b42 0x10e00288210f62 0x9546118c6d1709)) (q (w 0x327410985e1047a 0x209c1b889d30ab2 0x1ec417085a10086 0x2084222880b000a) (w 0x15fa021c82d103e 0x1b1c109821b134a 0xb842d0889513a6 0x1e446440459042))) (q (q (w 0x112024c14b1476 0x10c3bb881f088a 0x10e3d8882f1042 0x10c022cd351055) (w 0x1ec441782e11042 0x11cc61d4043905a 0x1bb466c80488133 0x11142ac814d02c2)) (q (w 0x354144823d103e 0x20842d080051572 0xa3c3d8882f05c2 0x20b402182a10e26) (w 0xb84410882d008a 0x32ea021c7b1105e 0x30602180458456 0x99456981c90585))))))) (q (q (q (q (q (q (w 0xe141eb8ac70302 0x1834482857f0afa 0x1db430f862106ba 0x111417085a10626) (w 0x15f45c68aca819b 0x4161098cba8207 0x207c0608777019a 0x20bc41088230fc6)) (q (w 0x143402185530f62 0x26c12640c189ea 0x2322066c2c70586 0x2ae402481111486) (w 0x1c4c37682af01aa 0x5640af81610e6e 0x10c41080c1029a 0x224c41440c1800a))) (q (q (w 0x3462060c0c10277 0x29c44e041818222 0x64e44a86c70b42 0x207c22282e10b42) (w 0x1ec4021882f1042 0x6040a541eb8f96 0x60606a807d1b4e 0x6fc2bf84d30999)) (q (w 0x11dc44a8c230d8e 0x1ec417085a11566 0xa2411e882119aa 0xa400282af01aa) (w 0x1ec417088210b42 0xabc06a8289047a 0x1ac5764029800a 0x1ddc1d3802883db)))) (q (q (q (w 0x1bb4157880b0302 0x57c0b087370e26 0x3040f5814d02b2 0x143f2882f0086) (w 0x49a014c8210f96 0x332451740438456 0x1aec30f882d0e26 0x30641085a1112a)) (q (w 0x187c18a8213024d 0x20842d0828f112a 0x6060ca8d80824f 0x14720f5c7e50456) (w 0x262c18a421d88d6 0x49c0f58004848b 0x49e41480290f96 0xf320f5c22b1051))) (q (q (w 0x177c2918b9704aa 0x49a126c5430a4a 0x356a093c7771126 0xda45714255836a) (w 0xa562ef8d5b116a 0x2302172ca9b1161 0xa41e58029036a 0x11dc02d899a86cf)) (q (w 0xf2625688c080b7 0x20841b38c211051 0x1216037880a86cf 0x8dc0b8c1711929) (w 0x1cdc03584850dda 0x16342f88cf51172 0xc42242c7b10b42 0xf5c29f40cd819a))))) (q (q (q (q (w 0x1adc4a6855f0ac6 0x33416d83070b62 0x208c2428213042a 0x15d400282710eb2) (w 0x225435d861f0392 0x1ec42d0858d0b72 0x2bac27240cd8a1a 0x1b3416e82db090b)) (q (w 0x1314269838112f2 0x334415846b1982 0x1d6441184f50182 0x20940e4882d0aea) (w 0x16843d8866f1366 0xecc00c40c19042 0x20a410d8019875a 0x225430f86bb0182))) (q (q (w 0x9c43ac88230fc6 0x20b441085a1000a 0x3652060c8270f62 0x1b342f882dd05b6) (w 0x9c43ac88230b1a 0x72441085a1000a 0x2d5a066c4830f62 0x209c06684a58426)) (q (w 0x1aec00c40c18182 0x86c2d088950c3e 0xd9c41380c11052 0x1d6441187e3105a) (w 0x1f2c00282710f62 0x6609380291042 0x244420182ad0bbd 0x320c53782d9087e)))) (q (q (q (w 0x139c02d84e7000a 0x30610983ca80b7 0xa5202dc1f100b6 0x1212066c7e5055a) (w 0xd9e66084c50702 0x20ac235866f1366 0xb7c16d8737019a 0x1b3416c82dd019b)) (q (w 0x15d400287591046 0x13963d881c909ea 0x93411e828f117d 0x93600287b1123a) (w 0x19144d9824306cd 0x934415846b0cde 0x13d42ba87591046 0x139410a87b10392))) (q (q (w 0x93416c80cc849b 0x18740e484e5042a 0x208c412805b104e 0x168400287b10eb2) (w 0x2c6402dc4f50aea 0x93625286cc819b 0x1cdc34a84791495 0x33412682d905be)) (q (w 0x16843d8805b0906 0x6409d80051042 0x6609387cb0052 0x23240d08229041d) (w 0x1f46d3814b0222 0x139c579405b81aa 0xb22066c80b1b4a 0x6140a5810112c6)))))) (q (q (q (q (q (w 0x72445c81fb00d6 0x2cc54b80b0824f 0xb1c11e81010092 0x23c4093830b0c8a) (w 0x168433786d511ba 0x1bb40ac8737029a 0x57c38980d502c2 0x1ec40e48821000a)) (q (w 0x26f4573413b8eee 0x17c42dc81268343 0x33409d8826824f 0x1c4c0b086ed00b6) (w 0x5340ac873702be 0x131202dc821000a 0x4ee33780cd9366 0xa43e5805b0031))) (q (q (w 0xa624d8d5a8033 0x2d6202dc3711361 0x2f2445c424d832a 0x14bc3a443678392) (w 0x30443ee44a58e8a 0x14a614c872a89cb 0x283c2e2c40d1a21 0x17860a6894b11c2)) (q (w 0x93a2f9c6cb0f2d 0x111441e424f8bf2 0x87c0c145f990ee 0x182618883130522) (w 0x125a08bc1d3022d 0x5942f04619868a 0x1b744a58a4c8bc3 0xa6437f814d02ca)))) (q (q (q (w 0x103437288e10dc2 0x1a3e23983e28c43 0x94c3358d410df5 0x252c14482ef08ce) (w 0x18840b281410dba 0x1bfc37e86e5081a 0x19ae470814d0bc2 0x17862f086210df9)) (q (w 0x17822e2c5c508cd 0xb4a2f0c66b0556 0x256443746218606 0x1a562d68b948cd7) (w 0x28622f0c16b0bc1 0x185a34ec7cf120e 0x212429783c31a5a 0x1a74310823d04a6))) (q (q (w 0xbbc09f894b1062 0x23840a681650e76 0x1784426884b0f9e 0x188625a87a08bc3) (w 0x6140fb820f0099 0x93a34ec21300d6 0x1632127c17d0136 0x363431a4733976e)) (q (w 0x1db620584051b16 0x18d43198aa10c11 0x187c2058405075e 0xbc2304c8950d96) (w 0xf0c50847839a62 0x22fe1d3886c9153 0x265248fc3a710c9 0x8dc65d49638696))))) (q (q (q (q (w 0x100c492857092db 0x24924bac467074e 0x18a46db4987874e 0x16342e78905119a) (w 0x173e177866f0dae 0x264e0ea830305a9 0x1ce24cacb250add 0x340a4d2c9bf08a2)) (q (w 0x11440c949b182d6 0xbbc0b58d06936f 0x5344d28192937b 0x8024d2c9bd11c2) (w 0x26944d849bd808e 0x31124d2c5e102ca 0x146a4d2c9a502d6 0x1aac1fe89b1963e))) (q (q (w 0x1b5c477828f0ca2 0x86436649bf8c56 0x1b1c10f810293cf 0x1b341de83c30c3e) (w 0x2112081c801112a 0x279c02681031326 0x1cec4a5883105de 0x5340b2813f101e)) (q (w 0x1f3c2f0855311c2 0x1bc4426875d1082 0x124a081c16b134a 0x1bf210fcc170a3e) (w 0x17162e28467081a 0x178668384511a05 0x264e40c83a90df5 0x330a10fc4a9043d)))) (q (q (q (w 0x6fc0cf49a588e6 0x40a0cfc48d06da 0x12c424b410382da 0x28662c8884693ff) (w 0x3202513c4b51331 0x8644888a4b888a 0x119a526c04d1822 0xda42154a4b9496)) (q (w 0x29c62b7856d07ce 0x207254bc4451589 0x2abe4388a9d874e 0x2ace4c68b790e0d) (w 0x26364c689d90e15 0x83a4ecc5091331 0x83a562c229032a 0x1b32563c1950d4a))) (q (q (w 0x6fc3994ac98436 0x2996532858a9597 0x2b4e45a8bd71905 0x1d0a532c4eb14c9) (w 0x13b42c54ae79592 0x15242598ae30686 0xb52575c56f0ae2 0x139c6634acb9596)) (q (w 0x15844d5846695db 0x188c3138889119a 0x21bc27388688c4f 0x10fc4d4851a960b) (w 0x2c861558288963f 0x97400681dd175d 0x227e1a5889e96f3 0x29741684b858312)))))))) (q (q (q (q (q (q (q (w 0x2e3625a856c94bb 0x12d45d9c2370a09 0xcbc2758b24976f 0x109425883790c3a) (w 0x150c15b8a071ab6 0x446e28998978f 0x281a5e4cbc704ba 0xcbc1c48bd7964a)) (q (w 0x29bc2a18c05099e 0x10fc4e08c4497db 0x150c6418a6f05b2 0x30464f386ee94df) (w 0x1b341098dbf13a1 0x340ee8baf05b2 0x2f843394c2184ba 0x125c43d8467030a))) (q (q (w 0x2c2c2588a8d0806 0xe241aa84cb08ee 0xfb40df845b067a 0x162c2c382d5087e) (w 0x111c4884355809a 0x2a34201887b15ce 0xb2c26684771616 0x308463b835505b2)) (q (w 0x2f24537825d0012 0x15b21aacc45009a 0x150c3c480f5144e 0x86403785e881eb) (w 0x289e40686ef0bd3 0x2002537c9e70dd5 0x1bdc2238ae78786 0x2f264f386dd0df6)))) (q (q (q (w 0x1b3410983cb13a1 0x289c5378bc917c3 0x6fc07a8c45009a 0xd5416982d705b2) (w 0x4fc0b28103029a 0xb644f340f582d6 0xd562a18bc70b0e 0x17c418a827703fd)) (q (w 0xf0c4df858d0c52 0x20c411e83551092 0xd5603782190f32 0xb5c16c81bf0bd1) (w 0x203c378835505a6 0x4fc0b580f50f9e 0x3d60268103029a 0x29da1aac5a11889))) (q (q (w 0x167c42387ed1b8a 0x40c0b583550f9e 0x37145db40f581ea 0x17142238d0686ab) (w 0x17a610c8d7a8b8b 0x289e3c9881b0dd6 0x31d444cc8990b89 0x30860268a27944e)) (q (w 0x31ae37e82990dc1 0x308662289331841 0x212c3cc85e90de1 0x5940b58c210f9e) (w 0x3d4499804d029a 0x30861d3886e81eb 0xec11b84ad0379 0xa0414781851ace))))) (q (q (q (q (w 0x31163d2823d04fa 0x320644b89ab141d 0x359264ec2371299 0x276264fc6eb0432) (w 0x17ba4ecc1a9035e 0x203c378821900de 0x1344ec85ef8f9e 0x371428249d9830a)) (q (w 0x1f5c660c4b50352 0x330e2d0859d0f8e 0x1f3c2cf8cc1108d 0xa2c4ec8cc30fda) (w 0x40c157814102d6 0x76461249d981ea 0x6a40d785091652 0xb540df8c9f0336))) (q (q (w 0x94c4a38933009a 0x66e14581850512 0x257c18988cf0b89 0x30422e2c04d10f6) (w 0x139c2e2487b9792 0x13341e084768b8b 0xb2c537887b0b8a 0xa24129819b05b2)) (q (w 0x1f320cdc933009a 0x66e499819b1132 0xa2c0cd81850bdd 0x4fc0a0816b0556) (w 0x134081814d02ca 0x3d64ec893301ea 0x19dc33a889f0d81 0x2841f880b88207)))) (q (q (q (w 0x1bfc22286ee8173 0x5ac07a8ca08337 0x17161cb8a3081eb 0x37122f7c6331729) (w 0x20043fb489f8fda 0x17da467c3250fce 0x18ca2ffc2010bfe 0x10b45ca495f873e)) (q (w 0x25164a2828a93b3 0x10ec21a809d0b45 0x29be0398071072e 0x2f2615582371289) (w 0x1b8c3e186090f65 0x1ed43a787ab0f6e 0x64c68146098f16 0x5340b2894b1272))) (q (q (w 0x1bc417089e69823 0x23843048c11109a 0x3412304c019029a 0x304610c86cd05be) (w 0x27045f0854310f5 0x1bbc37582df088e 0x5940268c110dba 0x643048c51029a)) (q (w 0x35e243dc0f5009a 0x21ec37882191536 0x21ee07a804d18a2 0xd2c0c48d590915) (w 0x2304546849b1086 0x41c1b3884509ce 0x1bc10c82df1062 0x1e6437888470e76)))))) (q (q (q (q (q (w 0x16842cf8165101e 0x134304887b11be 0x1cd21b3c0f50032 0x182649c881d136e) (w 0xd9a368c4050da1 0x17a4425436782d6 0x5340b28a270de2 0x1cac55d87968bd3)) (q (w 0x1b8448081650432 0x1342f487990f16 0xd9c49980f50032 0xd9e0b58c3302d6) (w 0x34222f4c0f5184d 0x12a45ac87b9030a 0xabc2b885df0936 0x17a60b585e890f7))) (q (q (w 0xa54212832f06f1 0x29fa4dbc5df0a86 0x72451f4a27847a 0x304625a8c6897c3) (w 0x24ec64184e70e81 0x341a49dc2d905be 0x41c39a4c3385be 0x41c3774c9f901a)) (q (w 0xb1464f806f0dba 0x187c447860d03fe 0x29fa306cc330626 0x1b7437782df020e) (w 0x61411e860d0432 0x5940a0828b0512 0xd9c2f482af029a 0xb122f4c16b009a)))) (q (q (q (w 0x86403781ff0c1e 0x41c0c2823d0c1b 0xa2c14486f105be 0x5ac407873b1062) (w 0x17a43da81650282 0xd9c07a804d055e 0x183e0ce8b588bd3 0x3202447c40d1575)) (q (w 0xf2c40a4c33860e 0x11f42ae4c9f902e 0x86455d4cc18902 0x5ac39a880d0dd6) (w 0x206c3d7840d02ca 0x2aec0b58acc9577 0x1b7444786ee959b 0x2aec0b283a90dfa))) (q (q (w 0x13400c85e9159a 0x1bba447c16b01ea 0x5ac0a681651132 0x64026888f0432) (w 0x279a2f4c5e901ea 0x5ac39d86f105be 0x5342f487b502ca 0x15c22f4c0f5009a)) (q (w 0xa24077888f896a 0x6143064899855e 0x238c14586f1020e 0x5040b582df101e) (w 0x226411e81650e76 0x16842cf82af108e 0x1342f4893311be 0x3d661a836701ea))))) (q (q (q (q (w 0xc540c2828f0515 0x1104319436783fe 0x12a42b845e98886 0xf8c48686568c1b) (w 0x19d244cc2531a76 0x80246fc85b1602 0x2bb423348e3837e 0x279e48087a10f3e)) (q (w 0xb5255dc28f1901 0xca42484acd96da 0x10945694aed865e 0xdfc21d4ad38bbe) (w 0x2db6221866f1242 0xf8a61ac1891025 0x330e1298d3b0cae 0x2a52663c4470e89))) (q (q (w 0x2a5607e80f707d6 0x6f425884b510b9 0x22ea66bc1850312 0x283266cc2d31602) (w 0x8c54a4d05881a 0x8e06b8a910516 0x1fe206bc6cb0f4d 0x2a46197832b09a2)) (q (w 0x2c941a184b30ae1 0x23e45ea81028967 0xcac5e88bbd146e 0xcb4194800f0022) (w 0x2f56026832f0016 0x296a05ac0b50685 0x2c942b8856f0972 0x6bc5ac4a5b855e)))) (q (q (q (w 0x356a5acc5710bbe 0xa2c12f8d11835e 0x18c09a80ed0512 0xabc5ac8a430026) (w 0x6b407b406388ae 0x2cc068828b1a33 0x6b4145406380c6 0x18e15780629a5b)) (q (w 0x189e2d086270629 0x21a2698c05f0115 0x704161498f931e 0xa7c144823d0306) (w 0x1fec34a4d35851e 0xf0234ac21b10a6 0x94c5904d3b8556 0x2d161558b449a83))) (q (q (w 0x353e6d98daf0341 0x15662d084450ab1 0x12fa6acc6a310b9 0xc2c5664d6d92b2) (w 0x28944234acd85b2 0xf8a6b9c2130436 0x10e26bbc28901a2 0x26ae1e1851b1356)) (q (w 0x7f2564c59f1591 0x11a46264d798382 0x36263f683549b03 0x362e0dc81ab0925) (w 0x162a6c6c90713a5 0x31c0e14d9395ee 0x9ec14081c38522 0x6241f18d65047a))))))) (q (q (q (q (q (q (w 0x20cc40f88350c3a 0x20dc2c686050fce 0x1ce40ac85ce9b2b 0x1684080811318fe) (w 0x20e22e7c83f0fce 0x6146ca83a7043e 0x9f414086c9051e 0xb5405d80d3047a)) (q (w 0x18142e7814b05a6 0x154c03985a10b1a 0x14340358c990fd2 0x2c045fe814a843f) (w 0x2c8c32445cf8226 0x20d46d4c4a91b2b 0x11e41d38839170a 0x20ec3f4881f106e))) (q (q (w 0x36be0ac88869b57 0x36ac2e78db18e72 0x1ecc3cb883f043e 0x3da10fc06b0b42) (w 0x87c4064dab8076 0xb4c05d8a78843f 0x1ce453cc1130296 0x20f414c840d16ea)) (q (w 0x207c3d98797107e 0x293c1874b758b42 0x18ac314853b018e 0x293e14c858d112e) (w 0x87e035821f16e9 0x6fc16a81131b61 0x20fc2c685f103fa 0x13410f85a10f66)))) (q (q (q (w 0x3240e1421f81ea 0xb4411e828104f6 0x16343028d65037e 0x13fc17587288387) (w 0x1a8426a89d70766 0x1ca62d088950d8e 0x2c040a580d3127d 0x13025bacc990226)) (q (w 0x12a424984691b46 0x6244098729102e 0x154c0e1818503f2 0x1f7c2d086d50d26) (w 0x2052394c8110eae 0x1ac394873516ea 0x44c3a047299b5e 0x6fc23d82d50386))) (q (q (w 0x6241a58d65091a 0x4326d1c6d50d0a 0xf142d4c5a90b92 0x1d7c1b888011462) (w 0x36c622288cf10b6 0x17c09980ed1615 0xb4c0a580d31776 0x1bdc3fc87410226)) (q (w 0x6fc2f28b1681db 0x40408682d50b92 0x200451883c3078a 0x368c6d880ed06e2) (w 0x1b5c3308445119e 0x36bc2d086d50d26 0xe2c08d837a81db 0x11a416a85c989a2))))) (q (q (q (q (w 0xd2c6b2848d037e 0x179636a86850312 0x1cfc0898d8311bd 0x61461d48df9932) (w 0x8f40698b5b0cae 0x44c58082d30296 0x34c34f4b179932 0x40416a814b03b2)) (q (w 0x179446f8b170b8a 0x1cc03780ed0976 0x18146d7872900e2 0x1b5c2c686610be2) (w 0x11140358c990b42 0x27604e85a881db 0x36bc40086611462 0xdc422285a10dae))) (q (q (w 0x1d643f188270e53 0x34c4644da39016 0x36c60898b010092 0x368c6d88daf0e6d) (w 0x1c4039806f0dda 0x1ac64c80ed1016 0x11a44c3849281db 0x7e40c484c510c6)) (q (w 0x21641b881c3030a 0x168436a8693100e 0xc54147897483f3 0x2c5c63f874902b2) (w 0x7e443585e510c6 0x233431485f10c0a 0x20bc40e86d70b1a 0x3b603585a101da)))) (q (q (q (w 0x1e4c3c7874d0e51 0x33ac0a541f98f4e 0x1caa4bac1131602 0x7e43cf89751b5e) (w 0x1e4c3d3807100e6 0x232076c06b01da 0x23b402f813301d6 0x369c080814b01a6)) (q (w 0x1b8c330872d0b8a 0x1f0c03786d71b5e 0x1342d080ed0f5e 0x236035821f01ea) (w 0x206c39a829914f1 0xa64394886881d7 0x2ec5ad862b02f2 0x17c4169814b047a))) (q (q (w 0x1114467858d0c0a 0x3b62d08daf01d6 0x28c40fcc3710e81 0x198407681010226) (w 0x16846d780eb0dae 0x34c53a86c881db 0xb4c16a814b094a 0x17142068101157a)) (q (w 0x179446f8b170e8e 0x1c403980ed0976 0x17c436b866101d6 0x36bc2d0858d0c0a) (w 0x1ca43cf44a580d6 0x1cac038807312ea 0x1ac3a6878f0f26 0x36c437649879b5e)))))) (q (q (q (q (q (w 0x1cc037873701da 0x261c07584a500e2 0x1ac64c85a11b5e 0x56453c874881d7) (w 0x21dc3d382991af6 0x3ae03585a101d6 0x14ec2e2824f149d 0x1b5c55e8a0d0cc2)) (q (w 0x1c4039840d0532 0x1ebc3c587c30f82 0x643a787ab0f6e 0x1342d0808d01d6) (w 0x239a046c21f01ea 0x2c040a580eb81a6 0x10da076cc990226 0x102c1cf83971452))) (q (q (w 0xadc07e424f88ce 0x10de01a84670806 0xb540a581d901d5 0x7e439a40eb9932) (w 0xb5408081131462 0x19842f881fd037e 0x168436b858d1b5e 0xdb45c0874483f3)) (q (w 0x40421c8a310786 0x2c5c0df873705aa 0x17c430288df03fa 0x1b5c2c68daf0cc2) (w 0x12ec2d08c0d088a 0x52c0698cd8894b 0x12940fc48df8226 0x261e0a38aca894b)))) (q (q (q (w 0x1caa252c5a1094a 0x36bc0fc897592ea 0x293e5be88f883f3 0x7e6252898703f1) (w 0x12962398beb0d91 0x3d402685a103f1 0x18620fcc08d043e 0x19041d3839d124a)) (q (w 0x303436b818510c6 0x21642d083710386 0x10dc6814619900e 0x56447386d7119a) (w 0x31fc3a481450236 0x168464c80ed01d6 0x1e9c40e861910d6 0x3ae2d08987105e))) (q (q (w 0xc3c3a481131599 0x35ec31485f102b2 0x21dc14c85a10b1a 0x1340fc87a701d6) (w 0x3ae046821f01ea 0x1efa076c1cb0e51 0x10e41b683c31702 0x1efa0fcc4451462)) (q (w 0x10345c087c1137e 0x26c50a83fd06da 0x11c2d483c5018e 0x61c07687bb03f2) (w 0x17c40fe81ff037e 0x1b5c2c686510cc2 0x1ebc60687b91b5e 0x1d3c3d5878b0f86))))) (q (q (q (q (w 0x87c04680eb0032 0x189a046c04d0b42 0x2f1c64140eb82b2 0x124c2548c5c83f3) (w 0x62441a81f908f2 0x207c2d081c3030a 0x87e41b87e71066 0x2c2c2018a651649)) (q (w 0x5643f485e5106a 0x168410f85cf0e72 0x2a4a21bc81f00d6 0x2ec13e86030ca2) (w 0x44c169814b047a 0xa6431381590e72 0x207c21b883d081a 0x1ac40680f5009a))) (q (q (w 0x186615b8982886f 0x173c12e82d31226 0x36ac04145cf9932 0x76400480a3056e) (w 0x52416982d504ba 0x87c0fc85cf028e 0x28ec26481dc8107 0x14b405d84930b0e)) (q (w 0x158c2b0827d0936 0x62444485b3106a 0x7f42ff85ed030a 0xb4c16a823d037e) (w 0x58439c86ef0226 0x103414c862702b2 0x10dc40f8083107a 0x1342d0880d0f2e)))) (q (q (q (w 0x58436e408381ea 0x4044d5421f82b2 0xb4200814b04f2 0x204c24c8c3b068a) (w 0x70c1e181850312 0x1f7c40888151032 0x1b5c330865108f2 0xb4a21bc8ef0d56)) (q (w 0xdc421e810116f2 0x93a2e7c85b126e 0x1d843a08159088e 0x331a127c5a110a2) (w 0xdc421e843b0786 0x31cc0808113049e 0x10dc0388073049f 0x2334330806b1932))) (q (q (w 0x124a21bc5a10dae 0x10dc4058825197a 0x17c40c2818903fa 0x168423c858d1aca) (w 0x2dd430c893e886f 0x10e2492cc9903b2 0x261e49b873f088e 0x261c49e86190025)) (q (w 0x31cc0ec81010226 0x35942f28661030a 0x249464c81bf0dae 0x52c08986188bcb) (w 0x1794464461981a6 0x17960ec8c990c32 0x109c5928ae319cd 0x261e0358732924b))))))))) (q (q (q (q (q (q (q (q (w 0x6fc2d084370bca 0x13404181f9165e 0x5646bd443781ea 0x17962d0881b0e6a) (w 0x1d04206829901d5 0x1d1a075c82710d2 0x10ec23084471af6 0x1b5c2f2866106e2)) (q (w 0x1684080811301d6 0xdc45e78c3a81d7 0xa6440d886910c2 0x18ac34981850312) (w 0x2ec06986d51aca 0x6fc2d0806b0296 0xb5411e81bf0e66 0x3ae2d080eb05a6))) (q (q (w 0x116c01c83e701f1 0x161c2c4838f0256 0x46c5d286570a3e 0xb545d781450226) (w 0xf7433c45e585a2 0x132c33a84d309ce 0xcac402823d146e 0xb4c197800b0652)) (q (w 0xf7664c811311be 0xe422d842901f1 0x2e426486570b16 0xb3c62783e30a8e) (w 0xe62f281d9028a 0x268c0ac840d0c4d 0x1b2434f88c90d72 0xe4169814b01a6)))) (q (q (q (w 0x17940ec8c9907ba 0x134041843701d6 0x30d42ff40b981ea 0x6fc3f0881b094a) (w 0x31ea1eec23d00d6 0x12960ec86b900f2 0x161c2c484c91a29 0x30f420688248d73)) (q (w 0x1ae4296851f0ac2 0xa642ff81850312 0x8f444483dd094a 0x7f41698ba90bda) (w 0x6fc05c806b028e 0x20c2d080eb0bca 0x2e621b80f5009a 0x1d1c43984471151))) (q (q (w 0x9e45a340eb905a 0x1cdc3a2840d1356 0x194433086ab02b2 0x1b5c4778d651af6) (w 0x40408980eb0b42 0x6fc64c8c730b42 0x2cbc0df8987165e 0x1342d084370172)) (q (w 0x1e4a05cc08301ea 0x186447c40eb849e 0x1cc64c80eb03b2 0x17c40fe806b00e2) (w 0x1b5c2c68661119a 0x16840fc8b2f037e 0x2e43c987950106 0x10ea075c0f5009a))))) (q (q (q (q (w 0x93e080811318ce 0x1ac0a580bb1525 0x93c16a81bf03fa 0x163432886610be2) (w 0x93e3c983710dae 0xe608981190071 0xe45d48a4f0295 0x1e4c2f281d919d6)) (q (w 0x56403589748073 0x17c446689e703fa 0x163436b81bf074e 0x93c3cf8039165e) (w 0x1e543c980eb1202 0x1342d080830172 0x2aa4400403981ea 0x22d4269843f097e))) (q (q (w 0x20e1b885431906 0x4e41c98dc509dd 0x10fc63281010b16 0x1efc1e18801087a) (w 0xdc433086930106 0x1ecc3dd86d70daa 0x320c2758bd68173 0xe9c3de40eb8a86)) (q (w 0x10d213cc4e7049f 0x14b421f8517150e 0x1aac13c85870b16 0xf0c36b88ef0cc2) (w 0x168405c80eb0f7e 0x72c2d443dd8f66 0x200421d84c3078a 0x16242c3843f09a6)))) (q (q (q (w 0x1984349852d148e 0x225c1b886410ca2 0x1d3c3dd86d70daa 0x10de3d787b30f56) (w 0x225c29682790b0d 0x56421b84a58b42 0x1f0414c840d0c4e 0x1e2c3d78bd507ba)) (q (w 0x168404680390032 0x232201cc0f5009a 0x8c4898677124e 0x404089811b18fe) (w 0x359433081bf05aa 0x226414581850dae 0xabc4a385a101aa 0x8c32b8ba4811b))) (q (q (w 0xb544d0814a87bb 0x1cdc6d7882e886f 0x1ce4493874489df 0x283c20688768bcb) (w 0x19842f281591b5e 0x4040898c7f0dae 0x17c421b45e58b42 0x17fe06a85ed8b1a)) (q (w 0x17fc08985e509dd 0x23406a8d410b42 0x26ac11e8b20811b 0x244c33b88c909df) (w 0x404089811b0046 0x19842f886ab086e 0x251c36b858d11de 0x2342d082af03f2)))))) (q (q (q (q (q (w 0x179607a804d01aa 0xf8c30e81a70cad 0x27d4169890d0232 0x2aec01145ff84a6) (w 0x1ce4472840d02b2 0x33a2011c5a1107a 0x219c3a2861986e2 0x198401184ef1032)) (q (w 0x168447786ab0dae 0x209c30c87368047 0x46c011881f1016 0x10dc08081130232) (w 0x1b5c2c686610be2 0x179406a85ff0b42 0x8e07a804d011a 0x44c08d82cf07b9))) (q (q (w 0x23606a8289128e 0x35401182ab0bda 0x8e07a804d0b42 0x17c4076807303fd) (w 0xf762d0858d1aca 0x134157828b030a 0x1ebc06a87ab0e9e 0x8c3e187bb0f66)) (q (w 0x1040fe44378072 0x10ec07687290bcb 0x194433085f1148e 0x1b5c2c6840d0c82) (w 0x1f0c22284370f82 0x1eac3a780190b42 0x1ecc3dd8371009a 0x10de01c80230f5e)))) (q (q (q (w 0x23b205cc7ad0171 0x319408781111486 0x1eec1b881010876 0x1ebc36b86610f66) (w 0x72c51488008bdb 0x7f41a3839f08c2 0x52c0358367073a 0x18a42f88a470bda)) (q (w 0x163420686410ca2 0x10dc05c87c10dae 0x642d087bb06e2 0x1ecc06a87b70e9e) (w 0x13401c80230f5e 0x4042e2443781ea 0x17c40ff806b0296 0x171636b858d0cc2))) (q (q (w 0x1f0c2e281851411 0x1ebc3d980d50b42 0x133c21389dc8bdb 0x6fc13c887b0b16) (w 0xe9c6b286850f7a 0xa2c0c285a10daa 0x4ac2714619855e 0x6142c580fb03fe)) (q (w 0x1ef414582791506 0x16341d3828f0be2 0x1ebc06a85a1094a 0x18643e0840d0f82) (w 0x10dc2f687af01aa 0x13401c80230032 0x1794518402381ea 0x19842f880ed0e52))))) (q (q (q (q (w 0xf7436b858d030e 0x2cea01cc3710b42 0x6246b28489037e 0x3592076c6d50d0a) (w 0x163430285f712ca 0x33606685ea8257 0x6241a5894d0915 0xf7644a895084f3)) (q (w 0x129614c8437881a 0x283a271c2b7111d 0x2a5c1858aa10eda 0x131423485230a5a) (w 0x28c408082d5037e 0x1984363869310da 0x225436a83bb0786 0x11141b888010dae))) (q (q (w 0x20e43b188530ff6 0x21c44328829102e 0x34222f2c21b0b42 0x4142f245ed8312) (w 0x1a4c21f8bf28c33 0xdc41e186d51002 0x20a440b883910da 0xd54375462790ca)) (q (w 0xd5437746b98fc2 0x1bda394c7e90d93 0x173a399c7f906aa 0xdc413c84c311aa) (w 0x1a1436b86610e52 0x1bb22e7c6d50d26 0x2002394c7e506aa 0xdc450f84c30ee6)))) (q (q (q (w 0x1a4c2e787970f46 0x1ae439987290daa 0x7e459781bf0c4e 0x86c10985a10c32) (w 0x1ee22e7c04d0432 0x262c13c86198952 0x1ef43d786d50d0a 0x16842e780190f16)) (q (w 0x134011821b0426 0x189e2068a2c8b9f 0x1e4c40d86b98532 0x168444a86bb1016) (w 0x1aec35c88688e53 0x20f2399c5a1112a 0x168444a86bb0d72 0x14b45508a968d73))) (q (q (w 0x11bc291876d8cfa 0x1314234817f08f6 0xeec08082d5037e 0x1b5c3308a151462) (w 0x14342d086d50d26 0x1414555802e8ee7 0x10346d985630936 0x1dcc43b88630532)) (q (w 0x29d435c837104f2 0x1a1444a86bb0426 0x21ee2d086d50d26 0x168414c840d0ac5) (w 0xdc41e18a14911f 0x223c41e887710e6 0x1ccc43d85090936 0x168444a86bb0426))))))) (q (q (q (q (q (q (w 0x272a399c5e50e52 0x1b2c43dc98b061a 0x1e5c3d389010f4a 0x22662d088950d76) (w 0x347c2fb81890ee5 0x126c169855f047a 0xdc4518898b0202 0x209c417882d11fa)) (q (w 0x1ca444c8733103e 0x225433086050d76 0x17942d086d70b1a 0x15842968c8e8bcb) (w 0x21bc4148299081a 0x168444a86bb0f42 0x12962d084a48e67 0xec1f383ef01f1))) (q (q (w 0x31142a380bb0b12 0x40445784c28ee7 0x21cc2a589ab09a6 0x36cc11e83430ee6) (w 0x9e4498886114ba 0x201443486fd06e2 0x1984252881b107a 0x1a142c686050dae)) (q (w 0x23bc35586d50d26 0x17a45ca47738b42 0xc3414f8a0f0746 0x24043d285e987ba) (w 0x1d343c787970f26 0x22be2d082130f36 0x13141ce8d811049 0x6140f981f70312)))) (q (q (q (w 0xdc452e823d0bee 0x207c4058827105a 0x1a4c39988af0ee6 0x163436a86410c0a) (w 0x86c10985a10dae 0x3d402685e50432 0x1aec515888e83ef 0x1e2c3de87c1112a)) (q (w 0x16842e781f70032 0x7de02680230436 0xd0c175837d09c1 0x14b42a28a970c7e) (w 0x217423984af180e 0x12ec10a849b0bda 0x1a1422288530ec6 0x168410d87a10daa))) (q (q (w 0x11c43b68c06895f 0x143425d85a108d2 0x17961a5848c8b9f 0x258c42e84731b29) (w 0x1d8c40b84af0b9e 0x1e8436a868510a6 0x12be2d0821b1052 0x14dc06480c70d29)) (q (w 0xb4c11e851b137e 0x285421c83730202 0x1aac257886d0786 0x111436b88ef0cc2) (w 0x20a440b88390ec6 0x16843d08b0f10e2 0xadc56d44af8436 0x11a467984d30c7e))))) (q (q (q (q (w 0x12a440981890912 0x36644c58b250936 0x84c3f0881d088a 0x14de2d086d50d0a) (w 0x12ba2e7c21304f1 0x257c5ca44af820a 0x14ec29c83a30d2b 0x1fec14c840d112e)) (q (w 0x20a440b876310a6 0x16843d0887110de 0x1ae440f47338436 0x12b435e46b98f2e) (w 0x17b444788608edb 0x1aec109894d0ee7 0x168436a8685112a 0x12ae255876c91ab))) (q (q (w 0x11cc2558db3005d 0x84c5ab88d48957 0x18cc1b783ce8edb 0x14bc29c8b950c6e) (w 0xe8c24d855f0a76 0x20bc41688fd1316 0x1db43f188230eb2 0x1b5c44a86610d76)) (q (w 0x168435c87291132 0x13401184af0e66 0x126c57f43cf83ee 0x12be59b85ed0806) (w 0x11a42648d3f0a2d 0x2d241a284b10922 0x12bc42e8b0b0806 0x23bc32886850d56)))) (q (q (q (w 0x21b41e186d70daa 0x1e8441488171072 0x7e45978c1103f2 0x624249885c83f3) (w 0x8f426485f7030a 0x126c08982d305aa 0x56444785870e86 0x320430286bb0a5a)) (q (w 0x16842c68895112e 0x52a257c40d0532 0x20a22fbc0d300f2 0x7e43d0886f095e) (w 0xf2c2d082130436 0x8c109804d079e 0x18643e041f783ee 0x1aec342888f0bda))) (q (q (w 0x262c44a86d50936 0x7e610d87bd0b42 0x7dc00c878b0f5e 0x25aa0fbc04d0046) (w 0xf3e2d0830d060e 0x21942ff8ae710d9 0x12be41c88171052 0x52c12880790025)) (q (w 0x10e408082d31476 0xf0c36b86610c33 0x12bc6a08b0f10da 0x21c44148839088a) (w 0x86c2d087bd13a2 0xf3c50644af81aa 0x1f9c41d883d081a 0x203441f88330eb6)))))) (q (q (q (q (q (w 0x206c2068b9c8c6f 0xf3c2b1476d9032 0x215443988d5881a 0x168444a86bb0eca) (w 0x1d8446a886891bf 0x237c1e1880110a2 0x111424d876d119e 0x168444a86bb1316)) (q (w 0x1b3c52288628edb 0x207443a8877081a 0x11e42d086370eda 0x105c26c86348edb) (w 0x2af431f8aa10836 0x20ac68f8cd51a86 0x207c413882f105a 0x1db43f188230eb2))) (q (q (w 0x84c2d085ff1976 0xf3c5da441781aa 0x1f0444a898b081a 0x1ebc3e18cbb0837) (w 0x643a787ab0f6e 0x85410985a1082e 0x13401181f7095e 0x1ac100441781ea)) (q (w 0x6142f881bf09b3 0xa2c2c682d50296 0x3542d082af011a 0x21cc1e186188edb) (w 0x186606a88050dfa 0x10342b1830d0d95 0x11144c5849b0c32 0x225435d86d70cc2)))) (q (q (q (w 0x12b457a46198b42 0x10341fc83451a16 0x186443a88770786 0x350436b86510c6e) (w 0x262a30cc5a101aa 0x20b468f83cf12e2 0x208c3ac880b105e 0x225435d86190fc6)) (q (w 0x350410c82150b42 0x3ea30cc76d01aa 0x2c94259856f07e2 0x366420d83f1855e) (w 0x1edc3d687af0f86 0x186400c874f0f56 0x168406a84af082e 0x13401182150426))) (q (q (w 0x19e220bc1f701ea 0x52c51d825100f2 0x1aac277810105a6 0x21b436b88ef0cc2) (w 0x274441488391a82 0x106e06a821b0f7a 0x1bac1e18b1f1001 0x124408144af8df6)) (q (w 0xca400787e1096a 0x61449883f10016 0x11e415789470516 0x40e5e486ee8017) (w 0x1bdc2578add09dd 0x10342f444af8df6 0x1ffc42a88730bd3 0x168410988190eca))))) (q (q (q (q (w 0xb5451d81dc8c33 0x12bc30c84ef0202 0x864109800b0206 0x1aac36b866101aa) (w 0x122005c5a111de 0x290c12880130236 0x3543f286ed1642 0x35410c85ff0016)) (q (w 0x2e42f487c08017 0x1eac3db87af0f66 0x84c00580190e9e 0x8c0fb84170836) (w 0xf2c07a85a1009a 0x16840fb84170836 0x8c10980f5009a 0x8e54d830e8017))) (q (q (w 0x135440b40498532 0xe43d040b9902a 0x233c1d3876310ca 0x317c222857f0172) (w 0x2e62d088950d8e 0x2172081c4b11025 0x3b408183a70962 0x14b4269856d0936)) (q (w 0x317c2228a970afe 0xc3c14788950d8e 0x168416c858d0c52 0x2e616c80b9170e) (w 0x17c46b289e516b5 0x2aba081c58d0c0a 0xec04940b98172 0x1320fbcb2500ca)))) (q (q (q (w 0x7dc50340b98172 0x21b4291832f03ef 0x205c40083bb0786 0x20e454b852d088a) (w 0x219458781f6882f 0x14b40ac8743082e 0x20e42228a970326 0x86c4e888711052)) (q (w 0x1342d080b90426 0x8dc66b40b985b2 0x7de08981030076 0x13d43cb87390dde) (w 0x106e2f6873e882f 0x12be54b852d1719 0x584187828f082e 0x16343668daf0c52))) (q (q (w 0x7da20bc2d90b42 0xc3c3a486ff051e 0x1b34314815902c2 0x168420b87a70b1a) (w 0x29320fbc4f505b2 0x100c11b86ef02c2 0x105e25a84e30a12 0x2e408281f70099)) (q (w 0x41629487468173 0x7de3cb82991079 0x13be3c982991035 0x2dcc294c2991841) (w 0x1634314830f09de 0x17a639982d90b42 0x36bc3148105061d 0x2eca2ffc5a10b1a)))))))) (q (q (q (q (q (w 0xa646b386fd095a 0x2bcc37046198206 0x11142bf84d30c32 0x1b1c0b0830f03ee) (w 0x163444a86cd0c52 0xb642d085ff0226 0x1e9c02488768bff 0x17fe16c85a10bfe)) (q (w 0x168435c84451a91 0x129230cc21305b2 0x21dc3d3882f0426 0x2e42f485ff0c32) (w 0x2e600580f5009a 0x3b43de8c170f71 0x1f042b6849b074e 0x15fc147829909a6))) (q (q (w 0x1eec31486c7061e 0xe42c688950a5a 0x1f0c0fc8a97088a 0x1eac3c587af0f66) (w 0x168405c80190e9e 0xe600582d9009a 0x316a05cc1590d99 0xb642d086cd02b2)) (q (w 0xd5463a40ed85f2 0x1b320fcc80d0fd2 0x160c5db86dd02c2 0x168425a82b70ada) (w 0x138a2f4c2f905b2 0x111c48885ff8806 0x7e416c85e902b2 0x1684082802283f3)))) (q (q (q (w 0x31d464e888e8bd3 0x18664068797107a 0xb642d080b90bd1 0x2e607681f905f2) (w 0xc4431a82910b61 0x10142c68629073e 0x1d8c3d085a10816 0x1d0c0ac87fb10a6)) (q (w 0x7e64b1885c81db 0x5642d080ed141d 0x20a440b88b30e86 0x355a076c2150436) (w 0x84c2f4c4b5056e 0x188c44486188c6f 0x1ce40fb81590622 0x186617c82d90b42))) (q (q (w 0x84c3a384a50e55 0x24402580688edb 0x1dca025c5070126 0x1a663486470936) (w 0x1bf4025c03b0095 0x1a44344647881a 0x191c50740698532 0x18643b68159088e)) (q (w 0xbe410982190b42 0x186402586ec8c33 0x84c10c80ed0c6e 0x3d402682f90172) (w 0x93c3d7404b85b2 0x1cb46328ae48173 0x93e3d6835481db 0x1b8c12780490f81))))) (q (q (q (w 0xb642d080b90752 0x1f02024c7af0f16 0x86c3de85e9094a 0x643c580490426) (w 0xe4005804d0096 0x126258856c8073 0x19e2025c543056e 0x23ea05cc9d11476)) (q (w 0x6140a5858d00d6 0x93e144828b059a 0x1684127828f0045 0x2e92011c0d505b2) (w 0x142405c424f80aa 0x251c1458113035e 0x86c1558a430606 0x13406a80230426))) (w 0x8e01c800b01ea 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,12483739734),(5,58035376100984369489387578),(12,12886425686),(13,168796670681530297930579578665281012326406),(16,127242025229758921382625287),(17,623979815139039154771228893242),(18,101167351849095),(20,1139547611231354985),(23,1044962122311205058),(28,58035154740055484974768186),(30,954875284208885897),(33,1139543209359646895),(34,16712081583),(36,136905574113464),(37,1139547611231740057),(38,1425454),(40,7158129430351393734795),(41,96768768655499),(42,129207784038539),(44,4722830402015615115286),(45,109411771653779054783848495),(49,42041886194303329618788725493779873945),(52,281389307126363929310695319907474487550522109026820143),(65,7342858749446381331265598761164879),(70,71031291813405978875093145),(76,1094503917570801798),(78,205517995937372217347250667526),(86,1099011912359174291),(90,7527172408662136397973),(96,139104396075057),(102,1364649517542621226),(107,76169041687463665823301664),(108,824242304827080728),(117,76473745663677917744824473),(118,3772914452891276566928635254489136),(122,105564794527897),(129,463037937407690473673897402406),(130,9150404801458388541468),(139,846779546028187787),(147,1072111388281020389706378379311),(149,3813556033751297404423082386776102),(157,576519582752784426),(184,792719856348831886),(192,873799495061995695),(193,1819509228529090594),(199,1324087980348203014),(200,11843327642267988451354),(201,616532829802469963206494748704),(205,1134986277444886544),(207,108207531289135952628637734),(208,76473450484245341977149597),(209,1040432681274720431),(225,2096524601142153835275577245947235374163419174),(231,163425616307353245215308726278),(232,1085496165540429999),(241,47283362340893),(245,97318524026966),(246,87970996772879),(251,1116992769186340921),(252,7261696918843522134219353565356079),(270,13651108587333000773682),(271,702640713217089569),(272,18777373921608059592012769921887248418),(290,96722957944719348637040672),(294,1089973376754573487),(295,129207784259727),(298,1139547611231355057),(308,2028448957264014187374391117234197),(316,886437912402681890776988180527),(330,76473745663655377353769117),(340,76171514204269011489194167),(370,4722875425365424463904),(410,14499591248083033849922),(424,846849518089030855946956030024),(425,15436677319),(426,9335174030108419891345),(429,163354646046384696539016463816118745096239),(435,53175245572228331539964286925090848782),(443,12175328513094859710474),(444,134156727894228),(445,13691871370),(451,12953452697),(453,129207784546474),(480,127005942538390),(484,139104396075239),(485,139104396075184),(486,14228807826),(487,170161290062386623195773580337697415069730),(489,921139219441970303187357696050),(492,13872496542763753201720),(494,8892123347439286157368),(497,133605830836370),(504,616566984871896539324799459478),(523,41377109904941555600709117810047459388),(525,7261672137677313566294040939716636),(528,4612194960923368480800),(532,16644776141),(534,122407429021691294494851138),(535,869298093920854161),(539,72844274462222632805392440),(553,2515266406971510306941989988876316),(566,194620672491619),(567,194621209362531),(568,194621209395299),(570,68613440138143526198296711),(571,16242229475),(572,16242262243),(578,307042983687564127608225759266),(586,1044962122311188519),(593,1621357445551800392),(594,72844274430684240602996791),(595,1621361844068098120),(597,8966203116541158375600),(599,616566984133729506910945370172),(601,75264524556529478338543769),(611,139101174431901),(620,1360165705701736486),(621,136905372475552),(623,309519165997517732023196090402),(624,277331515939669825596508438562),(625,136905372663961),(626,9298023757610289201184),(631,1116992768381034553),(638,38690090848689112069111840),(647,1085473625686147217),(656,12953264177),(660,74962255690154988343337015),(667,2810232856300071888659530667350267686400958511),(670,13724918087124272185396),(671,13724936101522781667380),(672,13724936103172250435636),(677,1139547061408858300),(679,1135044011536875687),(684,37783396411922195417628704),(704,9335174030110232223920),(710,3539072),(721,14351864145614343323654),(722,106664910053514),(723,14499438098204019736582),(724,163425615864559321056148537350),(725,1747451634491162658),(726,14942159955973048975366),(727,15089733908562725388294),(728,1842027226665943074),(729,3449143),(730,3481969),(731,2810167),(732,3547451),(733,1860111448459337810),(734,1769969632628015138),(735,3186967),(738,26587602594089297776638262128859799590),(740,1058470169796755611),(741,3350811),(742,13356465085861937504303),(743,886437909709385194021698543663),(744,3514653),(745,3318049),(746,116010960470195),(747,1805998429646979106),(748,3187043),(749,3187015),(750,1058442681200525451),(751,1139547611231617208),(752,1134992877668802653),(753,3350823),(754,13208332681419566997542),(755,1062949579429642294),(758,108202698242195238399959087),(759,16617053857906804223007045228454862882),(760,3547439),(761,6715177846115918069792),(762,3350833),(763,720660613043462279),(764,1135043453593067613),(765,3383607),(767,136905372147801),(770,3547447),(771,1409681662438375458),(772,5111783761412614834557063717675040),(774,1121528813870317752),(775,1089998115900424375),(779,14020088512500852293692),(781,3350845),(782,15705358563),(784,1121524412534620214),(787,931003752046149219888627384369),(788,3547457),(789,576491542320398358),(790,2028471242602572963435951522136070),(791,14647165200672710262850),(792,3285347),(793,14942313105852063088706),(794,15052993570294320398402),(795,9335174030108084346929),(796,12064621030353373036610),(797,3187019),(798,599233709660911500678794788878),(799,576529479565672540),(800,3514703),(802,4722848401019082522671),(804,136904701657304),(806,13208413754460270772294),(807,284758853980834210783664201807),(808,3514711),(811,124804368777350),(812,2596457946921626782605488307961888),(813,2332704912893443004169322554933273),(816,3514715),(818,1085473625417711761),(819,80273610948643),(821,1116989472665108589),(823,3408000),(824,80273610948709),(826,1035908187906162790),(827,1089951383434608754),(828,1080944184179867760),(831,3023207),(833,576529479028670524),(834,3481959),(838,869298093987381327),(839,1094503917570900114),(840,2973999),(841,3481963),(842,136129065361742300486356223371937529061410),(844,134156727779427),(845,11142099159290017587238),(846,3288653839),(847,702641815480746012),(849,1139547611231772903),(850,100617193570454),(851,113643749955257344492765209),(852,287236849347309189185243791398),(853,3449203),(854,1544798451580682290),(860,74962292966459001371369521),(862,1094503917638443208),(863,316949224343182217754622492704),(864,1053922586415644778),(865,657604719695413264),(866,11806479192865622130736),(868,76473745654648175749447696),(869,563003285842886688),(870,576496490458251296),(871,38689869442725882091987023),(872,1010189298781429888547600007234),(873,12765583798203610046490),(874,3473536),(875,3506304),(876,122408203798455938494070850),(879,1085473625417687185),(916,74962292966459000566063153),(921,623996742055904629401433022511),(933,4722758326827243421715),(938,11585118278274758623261),(949,11806353092076122865689),(953,511844167832509889593563765195959699955759),(954,13355924648406880313355),(958,1396214294534086694),(961,307039355139028688265558638620),(963,576493741612023834),(964,139104933011672),(1016,96718788228419618752167965),(1024,4722848418613416312911),(1084,783705507583754289),(1085,931003752046149214939348607009),(1086,16644964472),(1087,3383655),(1088,1044962120432017583),(1089,2941231),(1090,1117019159009239136),(1091,562985690770702365),(1092,3449209),(1093,316949224343213728106459562016),(1094,1094503917638443206),(1095,113643491624268673533354039),(1096,2596433184796295188168745448374294),(1097,925782),(1098,3383424),(1099,576527280542253112),(1100,623996742092798117548852166705),(1101,136903694680231),(1102,247613398103517356856889933858),(1103,9335174030111305572448),(1104,12282380438),(1105,576527279736946744),(1106,544999334170386520),(1107,15200693644017212915768),(1108,4722884447410435317786),(1109,1058448728514674830),(1110,11142297321521979711530),(1111,614091103981232125489625571375),(1112,96718788444595699400957984),(1113,1080949679992873053),(1114,1139547611231649980),(1115,108205613165563492789141574),(1116,11142315338119512449038),(1117,8965991420966902775942),(1118,7707932216978113432205202107113532),(1119,1090003058870198351),(1120,139104396075240),(1121,1139547611231568050),(1122,1139543212648317130),(1123,316950433269001832383797231648),(1124,80273610948694),(1125,13688047119174080364604),(1126,3514721),(1128,3481935),(1129,132504104665248),(1131,3383643),(1132,316941969902793790644325793824),(1133,2842939),(1134,3416379),(1136,16913006721),(1137,1360181098864492558),(1138,80273610948698),(1139,1134987379708313724),(1140,864771402066083904),(1141,80273610948704),(1142,837749804301860922),(1143,3440768),(1144,3481903),(1145,316932297130984129881297854486),(1146,3449175),(1147,3383639),(1148,819735405792378934),(1150,1116998272918667321),(1151,1040432131183337622),(1152,136351656386614),(1153,2892119),(1154,3416445),(1155,1116998272918749241),(1156,14315123807345938333762),(1157,1139516821147631770),(1159,13873068506513700331576),(1162,1058448728581857446),(1163,1085473625686343855),(1164,18136064262251954405949466),(1165,18136064257745605194104854),(1166,1139547611231699122),(1167,1080992560543703119),(1168,3416411),(1169,2842967),(1170,626472924181620532192956620953),(1172,1139547611231748312),(1173,1121524407836917846),(1174,16913465473),(1175,16644964481),(1176,139104395829424),(1177,16644571265),(1178,136351656714294),(1179,1089997560506671187),(1180,1134992872366907451),(1181,42041886283432593488581453538317017147),(1182,15503745190),(1183,80273610948686),(1184,1053905541636317280),(1185,136354877939814),(1186,1085468677548408982),(1187,842274297670213779),(1188,132505715417264),(1189,16912711773),(1190,16174678121),(1191,113647919167122581708537912),(1193,94905289007702009469853725),(1194,3039547),(1195,6494024117452704669832),(1196,16174678125),(1197,132506721845357),(1198,16174751920),(1200,1035927975893524519),(1201,108202661326189092844003375),(1203,4722911480553876947000),(1204,15533207919153485086776),(1206,16712081553),(1207,247607957051759257103510880262),(1209,113643749955256794804297784),(1211,3416435),(1212,16175169585),(1213,11142315338119445266446),(1214,7708172398800220013494626989596701),(1215,34760417784597621097512998),(1216,14020376746725965987948),(1217,828750302836629639),(1218,6789199044230358679700),(1220,13651153631026661179442),(1221,16175136817),(1222,1116998270905163831),(1223,9150639005139001606187),(1224,133605830336595),(1225,133050571571297),(1226,9187577539179641766041),(1227,6272586602632224104499),(1228,16107307105),(1229,1139543212648317098),(1230,139102985822269),(1231,1139544862318485724),(1233,1116999922856960055),(1234,1121529913650503846),(1235,136355885498585),(1236,139102986403957),(1237,7505348284329798124371714026913818),(1238,11745443982),(1239,11585073225236054728730),(1240,111834825621627465345155122),(1241,3416427),(1242,544988887400054809),(1243,76473745663652078550229145),(1244,139102986403949),(1245,87971265175567),(1246,11142045110595588571147),(1247,616532829433490040237800701974),(1248,616567888761919251894818537504),(1249,13873055027051705081944),(1250,108208195993507317894889542),(1251,684599925757370391),(1252,1135040155125456974),(1254,1139544860908855483),(1255,1044940678478299200),(1256,1080959577744744497),(1257,562985691509096496),(1258,1396207697464320022),(1259,14020088508102268911676),(1260,136129065361742301695282042986566703767586),(1261,3449191),(1263,1974508),(1264,1103501219409182857),(1265,930969599781064652067789275161),(1268,136903694680241),(1269,129204361674891),(1270,1914089222441615402),(1271,684627416971264024),(1272,12953551008),(1273,134156727500899),(1274,1094477526070509718),(1275,136905573728361),(1276,1094477526070542490),(1277,139104060383445),(1278,1035875196986581031),(1279,136904701427878),(1280,436884901674221593),(1281,14564253830),(1282,133605831188693),(1283,16712106200),(1285,1094498968359362743),(1286,563016481593032760),(1287,576514084792107040),(1288,576511335945879578),(1289,576511335945879626),(1290,563003285842837578),(1291,2028466290842674116885172300431366),(1292,131950053400672),(1293,132506721984657),(1294,113648067033868521261965400),(1295,100063276326966),(1296,132506990731457),(1297,13356005721448725102666),(1298,136905372786864),(1299,806214706070511642),(1300,2028466291749516060052333485178886),(1303,931027632500050764523907579929),(1304,12765709902292852490266),(1305,316941969902793790644325449754),(1306,3121280),(1307,15503999174),(1308,693638465322098830),(1309,693638465322098827),(1310,4722929486155286315037),(1311,576493191252230170),(1312,576529479565672508),(1313,12282175623),(1314,132506655146167),(1315,103375480398456633684475911),(1316,2454431560583041301546289728946210),(1317,106390195055573522660458513),(1320,14564253847),(1321,4722911466257004249113),(1322,436899747295928345),(1323,123314123386402266375880770),(1324,1121530462130856089),(1325,9335174009767455023257),(1326,1053945679448522926),(1327,106115221422225),(1328,106113609965617),(1329,139104932995265),(1331,1040441478105342051),(1332,101167352127638),(1333,1121530463808970968),(1334,1085494518957539522),(1335,7890714018136336792444254701240335),(1336,1121530462466408600),(1337,12618009843415447429145),(1338,138555110088899),(1339,16712081644),(1341,1094503915490492462),(1342,1139543762806857929),(1343,576493741612089370),(1344,626472924366164548418442690754),(1345,1139547061341741273),(1346,129758144512075),(1348,106115422896285),(1349,1139516821147566234),(1350,136905372827879),(1351,96718234826095207838384153),(1352,13087621226),(1354,55617192357313042611093640),(1355,4722929496601251242044),(1356,8633918497494601515146),(1357,2629760),(1358,138546787524705),(1359,103366643826845),(1360,15089999657227778498594),(1361,16617114724944771795730637837180223498),(1362,124806851911818),(1363,20106865608529699711243525526577840162),(1366,37781330205429361757511722),(1368,576496490189815840),(1369,1116992773347090489),(1370,1558330689328922698),(1371,69955552220664109067963232467118645286),(1372,133603012305043),(1375,106115489857593),(1376,576496490458316832),(1377,114856844986737211151712316),(1378,100617059180686),(1379,100617059221646),(1380,508942496047685664),(1382,747772306692326612169568559118),(1383,16617195862012337906097615151594356742),(1384,1666466567536140370),(1385,76473745663652078550220953),(1386,1765472633627656264),(1387,277330306866276256178634063906),(1388,9335174031210750582995),(1389,136903694680181),(1391,119311173222552),(1392,9335137998014409965762),(1393,1139532215182966941),(1396,106115489988765),(1397,626472924402976957477844091037),(1398,15571148995),(1399,87970459901975),(1400,4192714342501109059612010883309064809450373186),(1403,8966180598543021744322),(1404,1094477525197996179),(1405,8929066404873044705419),(1406,106114684551321),(1409,101167351947411),(1410,9335169524304802873450),(1411,562985691509030944),(1412,12618036865563303231567),(1413,136904701575321),(1414,213862662848611),(1416,16617195862012337906097615703833329682),(1417,1094477526137757862),(1418,6490997537324055928353631408422944),(1419,28319961955715032341907254052771905101168116105263),(1420,1139547611097555175),(1421,136128068501605072126751667837006543773702),(1422,1089998115900416135),(1424,100617260572822),(1425,1044962122311344322),(1426,1121515617918664857),(1427,1121502421899804825),(1428,9335169527061636006076),(1429,96718788498638895130804256),(1430,1020100375472462402827751743536),(1431,1089974476467519658),(1432,576524531696156754),(1433,16175136953),(1434,842273746773524627),(1435,103367400792108542938767439),(1436,1612416766616059942),(1438,136904768684215),(1439,136904701575351),(1440,1094478076094898330),(1441,1139547611097555160),(1442,7969817686545534206097),(1443,12618090910408166268950),(1444,12618090910408166268998),(1445,73449401725068866288173190),(1446,16175136961),(1447,16712081601),(1448,136904768684225),(1449,9335174030110165246157),(1450,138554908754137),(1451,16175128752),(1452,9335174016363987927223),(1454,309521584144435491191459954722),(1455,1914089222441812010),(1456,12765561280206010277917),(1457,2028404386284037923464322595741730),(1458,100062068129809),(1459,57128644878783260614418486),(1460,100063142223926),(1461,819741454247182390),(1462,576514084724908058),(1463,16107618358),(1464,316950432567985010340633247773),(1465,1080963972637253686),(1467,819734303528837174),(1468,73148646009691107638010030),(1469,100065222598710),(1471,1058448728716075162),(1472,1094503917571096746),(1473,87970662170764),(1474,316947410622438421332469669935),(1475,131953609941046),(1476,1058448728715903115),(1477,788210208736362582),(1479,117269494144196338226946082),(1480,139101174210617),(1481,96718788228419618550841369),(1482,122105197422654854925770786),(1483,133605831155925),(1484,792729752825897095),(1485,8966176092743431454914),(1487,8633913992245169733770),(1488,127558852821167),(1489,27506309415048039130251290),(1490,129207784259722),(1491,106113610752145),(1492,1094478076094660755),(1493,106115221553297),(1494,127005405601962),(1495,103366643761299),(1496,96218677100583),(1499,136905372827793),(1500,9664602208),(1501,873796744135131270),(1502,8966135548799832473746),(1503,1966224),(1504,106115489988753),(1505,1040432681274695830),(1506,684600475714592801),(1508,1085468125779116177),(1509,1053944573828915243),(1510,96718788228419618215272465),(1512,8670987639222433071242),(1513,1040450824424702118),(1514,58941996714759390503821391),(1515,1121530461325639833),(1516,1139544860371943580),(1517,111829918476942290041921591),(1518,136904767873113),(1519,1878064824006098994),(1520,4722848400468722704410),(1521,11437499272096421175334),(1522,3652689537965578338310),(1523,94902890714777104454901799),(1524,6369444156507045711141828766867503),(1525,127008760782983),(1526,76473745663678470251954329),(1527,100615448510550),(1528,100065759912075),(1530,873799495061913738),(1531,1035927976296177703),(1532,1121528813870399654),(1533,11585118260682304167978),(1534,84122774093914),(1535,100615380688935),(1536,136905372827849),(1537,1139547611231699156),(1538,139104933011682),(1539,136905574211810),(1540,16107700288),(1541,9664602191),(1542,4722830383871055749134),(1543,1080969470195392576),(1544,1139547611097555120),(1545,702630267789516861),(1546,7563957791726800871560),(1547,1121530463808970936),(1548,106390195055573522660458525),(1549,136905574121649),(1550,127008761249931),(1551,1040455772428394696),(1553,562985691509047338),(1554,8855094756801476567119),(1555,102264245854266),(1556,103366643761291),(1557,7158183480145401471146),(1558,105562780868672),(1559,1135043461848514738),(1560,864787345521631296),(1561,42040648776652674636787996076401893408),(1563,105561237168192),(1564,864770299802542144),(1565,127008760971398),(1566,127008760971407),(1567,101716570980494),(1568,1035933472713662528),(1569,1094503917638443174),(1571,105560029061184),(1572,12416573610),(1573,129205167136943),(1574,127008760971335),(1576,12483428410),(1577,133048558166033),(1578,837758051645251642),(1579,657604719695413345),(1580,85221144526906),(1582,131947905630287),(1583,16106922074),(1584,1116976276981891161),(1585,1914087023149891622),(1586,837755298839748666),(1588,1139543212648366256),(1589,9150404794861318774800),(1590,96217066496016),(1591,12953460911),(1592,1080992560543703057),(1593,8929070911221920907410),(1594,79171347497039),(1595,9664471130),(1596,83570467807256),(1598,136349106503777),(1599,138548934877277),(1601,1139547611231781052),(1602,2028466291749516073564784185065478),(1603,106114617442457),(1604,136902151110816),(1605,136902151102624),(1606,7969822190145161576583),(1607,1139544862251368636),(1608,83569393467409),(1609,96768768458887),(1610,792721505616273550),(1611,102816082411659),(1612,842261101517365390),(1613,1058470169796796554),(1614,16174424169),(1615,1139507470265040974),(1616,1179734),(1617,1597457),(1618,792729752423243918),(1619,96768768483463),(1620,136905573728423),(1621,1053944579198673062),(1622,128655344214191),(1623,111225898316026438285582384),(1624,111225640025577860217970735),(1625,134705611301043),(1626,1139516821147680944),(1627,1121528814205984944),(1628,1139547607875936432),(1629,16712081584),(1631,12765628834750780792858),(1632,1693423836756484184),(1633,8965959894120512241802),(1634,1040455770481934478),(1636,16644243545),(1637,106115154444448),(1638,83569393999950),(1639,1053925882802675799),(1640,1089954680358510679),(1641,1080947479962837016),(1642,68725987057750),(1645,34760233285634986286137366),(1646,15637799054),(1647,127555698098265),(1648,128658095595687),(1649,12765583798204617080906),(1650,1121502422637977753),(1653,84122774093878),(1654,9334975844786243772557),(1655,14564303000),(1656,12953264273),(1657,129758144512204),(1658,4722659249284238802973),(1659,16617195862012035674642712044056494086),(1660,9335119983613550919734),(1661,13208386729564038815782),(1662,132502963740814),(1663,136905574113473),(1664,1134986279256858703),(1665,138548129792097),(1666,4612231017210728603704),(1667,85771571437596),(1668,13208337187767973437478),(1669,1135033558256771143),(1670,106115221553295),(1671,7084252339176946802713),(1672,1139547611231355047),(1673,792729752423284875),(1674,134156727894237),(1675,1062978719843827886),(1676,6789154008234084974740),(1677,1540294300922478614),(1678,1540364119910842390),(1679,1135040155125456982),(1680,13355924648408021327914),(1681,9298276039463032807607),(1682,76171477315285562806436023),(1683,13651113095330339184727),(1684,9335137999113585967280),(1685,1094477526137757873),(1686,101167351906441),(1687,1089956880120168541),(1688,53198639728292136364368008),(1689,136902151209135),(1690,4505177955165171637932538483719452170945683490),(1691,132502896590993),(1692,1094478076094898346),(1693,127005875183766),(1694,18777373889419200718953653516160606242),(1696,1094477526070403222),(1697,563016481593065532),(1698,601692661014597148005957599258),(1699,16175128769),(1701,1135044011537268920),(1702,1135044011537260737),(1703,626470506182384832346794098845),(1704,11437499272096421175318),(1705,576504187979350030),(1706,100617059246230),(1708,76473745663680669274734694),(1709,1139547611231748280),(1710,297139463225707137219013705794),(1711,7181434955),(1712,8928908745346887942176),(1713,684626314707345437),(1714,576487143736950822),(1716,28455182449),(1717,96718788444595699669393440),(1718,13356528173640116355146),(1719,1819518574713471010),(1720,136904701575361),(1721,9187518933002199900207),(1722,623985859804967667872587481233),(1723,8966135534505979953305),(1724,11142099159290017587214),(1725,4722911454162376327200),(1726,869298093920878737),(1727,1099011913835569335),(1728,127004733890631),(1729,720660613043437703),(1730,788217906056077447),(1731,122408351372412926619615298),(1732,9335174030105668362336),(1733,15503999161),(1734,614076294640067964114970304560),(1735,1040432681274515591),(1736,13872528070710125068361),(1737,76473524271223838321688764),(1738,1121523866068074690),(1739,13208337187768711438383),(1740,132506923409584),(1741,136904701657263),(1742,1121529913650503855),(1743,13356528173640116355114),(1744,132502963200105),(1746,131947905597519),(1747,720662262310920334),(1748,1121528813870399682),(1750,869290945887281238),(1753,132506654941360),(1758,12765583798204147130397),(1759,136905372827824),(1760,96768768688143),(1761,9187523495984113320089),(1762,9335174030111305908377),(1766,2028481146123145527934374881099810)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaac14581ad1529 0x8c17c80d51642 0x8e01c800b01ea 0xabc2b681af0515) (w 0x1ecc54b852d01aa 0x35ba05cc5a105b2 0x29bc0fe830f03ce 0x141c31989090426)) (q (w 0xe8c1d387bd073e 0x134c05c87c10a72 0x18a42f886c70afe 0x1b5c2c688950cc2) (w 0xb642d08445152e 0x1ecc3db87ab0e9e 0x51c04540b98f5e 0x6a401d8ced00c6))) (q (q (w 0xea437182fd14b6 0x2e43e187af0f5a 0xabc14580f5009a 0x2c01c802301aa) (w 0xb3649883f080c7 0x28c0948a3b0025 0x290c01d828901ee 0xea437180ed0556)) (q (w 0x1ebc06a87ad05b2 0x252405a40ed8f66 0xec5a282fd01ee 0x1ef437189310556) (w 0x3b4109821b0432 0x1f0c03187c1081a 0x643d680d50172 0x2c07a804d0046)))) (q (q (q (w 0x56467a400b8072 0x18d41de83508047 0x12742d585b10bb6 0xeb416e82db0073) (w 0x1aec187888f0766 0x163444a86510c52 0x10342d0880d0dae 0x108454e40638532)) (q (w 0xf0c1de853c816b 0x13741bb80b9942a 0x15fc31d86b3038e 0x175c5968aad152e) (w 0x204440e84450b56 0x2254363880d0eae 0x72469040ed8b42 0xc0e4e98a9c8253))) (q (q (w 0x207407681c11559 0x641848291074e 0xc0c05a85530572 0x2d65b4804d0016) (w 0x15bc270837d1649 0x1114296857f01db 0x1b1c4298839152e 0x14b40764303912a)) (q (w 0x15fc076c1c90382 0x11141708aad0afa 0x1d5c40887e1103a 0x168444a86c7101a) (w 0x105a1bbc28f0522 0x7240e08303095e 0x1341708aad02f6 0x340a181c5a10016))))) (q (q (q (q (w 0xc0c20bc87112da 0xa3c148837717aa 0x2c15c80190b42 0x105a181c0b5009a) (w 0x2d4005830313a6 0x14b4310856c8607 0xb844e9857d051e 0xc0c3cb87a7088a)) (q (w 0x2c44a86c7016a 0x11140c940b58b42 0xc0e2d0880d103a 0x20cc3ad87e70bdd) (w 0x64c222844d089e 0xc0c1d184170b42 0x86c1838291061a 0x8f429288188607))) (q (q (w 0x14b4409864506b6 0x15f425488150c3a 0x11144c582e10a6e 0x1f7c408881d102e) (w 0x22543638553101a 0x35d21bbc21b0b42 0x24c04780f3028e 0x15bc2128b2500ca)) (q (w 0x1be441c8a970a5a 0x12a42f686f481e7 0x1b54342898b0936 0x3cc4b682190b42) (w 0x86410d82130b42 0xddc5ea82e1056e 0xae400c80b50606 0x3d402685a10016)))) (q (q (q (w 0x13405a821b082e 0x11141708ac28607 0x1e5c3d387a106ef 0x2d4109821b0606) (w 0x1342d088950d8e 0x56439a40b58016 0x2f541d380ec8607 0x2ab42be857f0522)) (q (w 0x1cac39e87270e6a 0xc3c0ac828f0e92 0x163431482b90626 0x168449c88950d8e) (w 0x1cd40ac860881db 0x126c20d44178b42 0x1cac3a1898b196e 0x15fc0c984d302b2))) (q (q (w 0x1b5434288950d8e 0x64e10d82130b42 0xef418883a304d1 0x2d840ac8b6d024a) (w 0x201c41f8749020e 0x105c0c9876910b2 0x198431480ed042a 0x31fc36b858d0ba2)) (q (w 0x1342d080b51272 0x2d600582b90032 0x13bc4e987290e65 0xdb405c40ed903a) (w 0x175c43486b3099e 0x5ec0df81c90382 0x9ac2408aad0532 0x2e62d082e1152e)))))) (q (q (q (q (q (w 0x18d45378d790b61 0xe8c29c839f1212 0x2e43a6878f0f4a 0x15fc240826b09a6) (w 0x274c0fb8445152e 0x17c436b866105c2 0x168444a86c70b1a 0x16f40c48ad48173)) (q (w 0x91c1e1851c824b 0x9a611b85088327 0x223c24d83a710e2 0x2e43d38d0310ee) (w 0x2d407688950d76 0x168400582b90032 0x1b1c1bb40b9809a 0x3b610985a1112a))) (q (q (w 0x1ae407684a510ed 0x2e410987331132 0x2c15c8019016a 0x15045ed40b5809a) (w 0x283c40c86b3080a 0xa3c18482950bae 0x23bc35585530aea 0x1f8440887570b42)) (q (w 0x206205cc2db05ba 0x25ba076c52d17b6 0x24fc0c381c7012a 0x1d403c81ff03fa) (w 0x20443ab87df00d6 0x6d40328dc286ef 0xddc64a81b11706 0x2e445881610dd6)))) (q (q (q (w 0x16842c685f10c52 0xb6c16e87e1101a 0x14b45ed4065902e 0x22d407685888173) (w 0x19415b84b286ef 0xddc22b8455087e 0x168447786ab101a 0x3b42b740658fc2)) (q (w 0x194187828f052a 0x16343148457164a 0x1aac40683770fc2 0x8a032c5a111de) (w 0x19439a40238b42 0x1b42032c0230f26 0xc242d88a0f0746 0x58436440ed8b42))) (q (q (w 0xe9c41c80ed062a 0xae45ea858d0c52 0x20cc16d82dd0b42 0x20e220bc7e70eb6) (w 0x10fc2c583a71b8a 0x168415c8bd5082e 0x214c3fd80ec882f 0x9ea20dc3a70ec6)) (q (w 0x16343028d650576 0xef415f8438889b 0x113e537863503fa 0x16ac2d8839f0746) (w 0x5e41d388530ff6 0x1b5c330841b089a 0xb742d0858d0be2 0x17fc507441b85b6))))) (q (q (q (q (w 0xfe2257c5a10612 0xe8c2278321064a 0x16ac2d88465073e 0x17c436b86610ca2) (w 0xd54379444f8b1a 0x11340b08179089e 0x18a420d84af062a 0x168415c8bd50b1a)) (q (w 0x106e20b82db05ba 0x21b429bc4e710cd 0x134c5ed805b074e 0x22d42c4858b0a5a) (w 0x1a4c20b841b087e 0x168447786ab0daa 0x1bbc1aa8838882f 0x7040648be48837))) (q (q (w 0x26fc28e810b0212 0x91c1e189ab0586 0x16342dc86d70cc2 0x1bea29ec8ef0d56) (w 0x14f4436857d86aa 0xae45ea82950836 0x5841478291074e 0x18a420b86cd061e)) (q (w 0xc5220bc5a10b1a 0x163431480ed089e 0x174616d82dd0b42 0x22d42c480b90e89) (w 0x2b4c29e87448173 0x1744187828f0522 0x1c9c39880b9087e 0x18a420b87390e7a)))) (q (q (q (w 0x168447786ab0b1a 0x12bc5b940b98046 0xe9c1aa87a0882f 0x105c18a81610dc2) (w 0x105e2d0858d0c52 0x16c1d38cf90f3d 0xa3c25944af89a6 0xe9c20b87a1061e)) (q (w 0x162c2a4843f08ae 0x1e5c39584af0b0e 0x8c0328bd50172 0x1634314800b0572) (w 0x3d402686d50d26 0xb7c4e040658b42 0x116c39a854902b2 0x1604498843f15c6))) (q (q (w 0x1f843c9881706ee 0x168447786ab101a 0x214c3fd889c8173 0xe7c27183778ec6) (w 0x283c1d18403080a 0x86c2d082db0616 0x20c4324417842a 0xa445f1445b81d6)) (q (w 0x91c29e82c303e6 0x12ce2c685b90c0a 0x15f222dc45b10d9 0x106c22d82b7052a) (w 0x1b5434982b917aa 0x21542028dcc852b 0x283c1d187650ffe 0x1684147830d15a6))))))) (q (q (q (q (q (q (w 0x3ac04187408a7b 0xa4429e40838e8a 0xa5404181590622 0x163431484170966) (w 0x106c10a86d50d26 0x86405c82b917aa 0x20e2d082130436 0x2f6c02d853708b5)) (q (w 0x16242c5852d09a6 0x1a4c041843f116a 0x106c47786ab0daa 0x86405c82b917aa) (w 0x20e2d082130436 0x106c04184af0bcd 0x86c10c80b917aa 0x1b5434980650426))) (q (q (w 0x2c15c804d0b42 0x2d400582b90032 0xb7416d812480cb 0x18a4187844d00c6) (w 0x1aec447835f0b1a 0x205a031c5a1112a 0x18c109821b094a 0x20443c9881b09de)) (q (w 0x2b5a031c7df0eae 0xb7416d81890746 0x7dc447830f089a 0x18a4419875b107a) (w 0x168444a86bb0b1a 0x215c3b380ec8107 0x243a05cc2991006 0x11340bc844f0902)))) (q (q (q (w 0x163431480b9062a 0xb742d088950d76 0x10342b040b985b6 0x134c02d8b050532) (w 0x16842c4858b0a5a 0x68445c8b0481d7 0x1a2c253877314de 0x1b5c33085ab0b7a)) (q (w 0x200c14886850be2 0xd5c437876710ae 0x2e4187829915c6 0x1b5434980eb087e) (w 0x163431488950d76 0x9cc16140ed8b42 0x41407681c11aca 0x3ac21f80b9061e))) (q (q (w 0x16e431483a70106 0x1a4c44a86bb0b1a 0x8c03185a10daa 0x161c50e87a08107) (w 0x24043d284af074e 0x225435d80830f2e 0x18c2d086d50d26 0x20f425288388107)) (q (w 0x215c3b385ee8173 0x3b6202839f1006 0xc2c50783a3081a 0x3b2092c5a105b6) (w 0xa641488a0f0746 0x1dca076c5a1061a 0x1a2c6a78357094e 0x1d1c2de845515c6))))) (q (q (q (q (w 0x68642b876710de 0x18cc25183bd1611 0x2e542de839f0d16 0xe8c66087630ff6) (w 0x684206888f094a 0x225435d86d70ca2 0x84c2d086d50d0a 0x2fa20d0c2150436)) (q (w 0xc440ac81a1047e 0x3ac21f812501da 0x16e430286290172 0x1a4c44a86bb0b1a) (w 0x86c10985a10daa 0x2e445787a08173 0x18c5ea80830436 0x2d403282b90b42))) (q (q (w 0x2c15c8019009a 0x363c6598ca880c7 0x21ac0888ba50026 0x29fc17089391012) (w 0x1ac0a581011606 0x49c6b281ff037e 0xa2411e828b030a 0x16342f882af01aa)) (q (w 0x21c44b686fe80cb 0x3cc3a1408385c2 0x16e443888390eaa 0xa2411e8cbb0b1a) (w 0x6fc54882af01aa 0x86404186450586 0x16e403282130436 0x354144858d047a)))) (q (q (q (w 0x3d402685a1055e 0x4a032c0630016 0x52c6d381111486 0xa2c0c281ff00d6) (w 0x20242c685f101aa 0x168417089390556 0x7fc0f68a7e8107 0xa2c1448185047a)) (q (w 0x20c05ac30f051e 0x16342f8862901aa 0x110431a40838b42 0x16c409283a30886) (w 0x2164403883f103a 0x85416d82e10ed2 0x1564206887a8173 0x203440d881d102e))) (q (q (w 0x3ae2d088950d76 0x20f441c83cf0c4d 0x1aec419875b0fce 0xdda076c5a1112a) (w 0x14ec29c839f0a0e 0x15fc269866b0746 0x1b1c0768445152e 0x3b610985a1112a)) (q (w 0x1aec507830d129d 0x3ce10985a1112a 0x16342dc842d1a69 0x11044a781a18b42) (w 0x21c420680f30886 0x2164403883f10ee 0x2e407580ed0ed2 0x20c109821b042a)))))) (q (q (q (q (q (w 0x19406a88950d76 0x6407a804d0b42 0x196031800b0572 0xecc1d680390ac5) (w 0x19442068a0f0612 0x168444a86bb0dae 0x14b4553855c8073 0x10fc22184410b12)) (q (w 0x225435d840d0072 0x24945ac40398b42 0x49c39a88150107 0x35415782b90046) (w 0x2e63f085a10b1a 0x84c10d82cd102d 0x2e606a87e10172 0x1d0c4d589b710d9))) (q (q (w 0x249457540eb9072 0xabc3f48739106e 0x24ec4db825e81db 0x29fc07580ed1356) (w 0x1ac0a581010156 0x8c09381ff074e 0x8f414581850572 0x1b5c33082af0512)) (q (w 0x23bc355858d0be2 0x52a076c0d50b42 0x3ac08082bf09b2 0x67423b40eb85be) (w 0x28ec3a18ba5136e 0x21940808107037e 0x3ac3228a7f0586 0xa2c0c2883913a2)))) (q (q (q (w 0x19841578289047a 0x16342dc85f10dae 0x86c06a88ef0d56 0x7b63f482cc81d7) (w 0x2f9211fc7f90599 0x1314085810900e6 0x7241b88a3f0402 0x61416d83cb047e)) (q (w 0xabc144823d0516 0x1b54349858d0be2 0x97e10a82130b42 0x97c3228c11047d) (w 0x3b410980eb03da 0xa2411e85a10172 0xe205cc0d5055e 0x2d201cc2dd05b6))) (q (q (w 0x2d62c685f10c52 0x3ae2b08309141d 0x161c2c5852d087e 0x103401c881709ce) (w 0x1d5c408881b102a 0x225435d880d0fbe 0x290c32b40398b42 0x52c6d38111174a)) (q (w 0x7fc6b2806b037e 0x21942f8828b030a 0xaac06a858d024e 0x44436040ed8e86) (w 0x7fc035814b1b4e 0x3541458a43030a 0x16342f887410556 0x146443941ed8b42))))) (q (q (q (q (w 0x11a4296823d0a3e 0x1d1c22b8cf31642 0x3aa12fc4e701aa 0x14b421f825f081a) (w 0x7b427385870b16 0x2d401c83a701da 0x163406a8023024e 0x23bc35588950d76)) (q (w 0x14b46c840398b42 0xc1c69a85890c66 0xf7421f84430882 0x206c40b840d01e6) (w 0x20343ef87571022 0x225435d858d0b72 0x3ae10d82130b42 0x3b62d0830b1865))) (q (q (w 0x8f42c389c30511 0x7b602d864509a6 0x2e9432b80b31a31 0x52c51d8743004e) (w 0xb0c0808107037e 0xa2c144823d14fe 0x20e42c685b901aa 0x97e43280278556)) (q (w 0x20e420680ed03da 0x1aec06a89d110de 0x168436a8693112a 0x16c43440ed8436) (w 0x162c2698437107a 0xc1c09283cb087e 0x84c2d086d50d26 0x110c22081a0824b)))) (q (q (q (w 0x1d8420680f3086e 0x21a441b87f710a2 0x3ce09282130b42 0xa340a5818509b1) (w 0x19143c3823d0202 0x6862c685f10392 0x4940d083cb01e5 0xe410980eb01da)) (q (w 0x19405c80d50b42 0x6407a804d00c6 0x182a01cc00b0572 0x9cc151878f0b5a) (w 0x1cc0be82610136 0x19143c38d6500e2 0x16342f881c91172 0x2c15c82fe80c7))) (q (q (w 0x9cc6b240658072 0x265205cc1c90c8a 0x76a075c58309d6 0x3b65f6825512ae) (w 0x345c23481931032 0x2e440a803b01d6 0x20343f087930dd6 0x23bc35582d90572)) (q (w 0xd5448f40b9851e 0xb6436681610dee 0x64c43640f38b42 0x317407683a70f42) (w 0x23bc35589990076 0x3b615c8d1708d2 0x1b846ad81930df5 0x3b45db84b50dde)))))))) (q (q (q (q (q (q (q (w 0x23bc3558d1708d2 0x3cc15c8bd501d6 0xa3c05c8bd500c6 0x1b343148161061e) (w 0x1342d080df0b1a 0x18e2a982d90572 0x18c05cc0d50169 0x18e16c804d0b42)) (q (w 0x1f843758355102d 0x219402d883881db 0x3cc2768bd681e7 0xae45ea84d30b06) (w 0x21b4234891c81e7 0xdc411e8247098a 0x20e43d081c90c8a 0x3b4079850710ca))) (q (q (w 0x1b54349821305b2 0x258c6ac886c81db 0x2f8a079c7a10326 0x3ac161828f03e6) (w 0x30144368d17048e 0x20e43d080f308d2 0xb6415c8bd50182 0x16342dc86050436)) (q (w 0x23bc35586d50d0a 0x3ac31b881681d7 0x168410c821b01da 0x3b611f886481d7) (w 0x3b4608802713a1 0x35410d82130342 0x642d0806301d6 0x9e02682d90572)))) (q (q (q (w 0x18e1238be717c5 0x3ae29185d50a49 0x12bc02d84a510d1 0x1b54349897909a6) (w 0x20f2076c2130b42 0x3ce1098797094a 0x3b43c984a51035 0x21b2076c21301e6)) (q (w 0x8f4262852d13e6 0x19141b8889700c6 0x1e8420682990392 0x21bc40b88651072) (w 0x181410d82d901da 0x1b54349858d0b72 0x11cc0fc40ed8b42 0x14b443680eb08d2))) (q (q (w 0x103414c889700c6 0x30443788170f42 0x86c16c82b901da 0x1a142c685b90c0a) (w 0x1bda060c5a10daa 0x3b610983cb1792 0x684076825f13a1 0xb642d080c101aa)) (q (w 0xae400c82190436 0xe40328027009a 0x1a2060c0f50016 0x141c26984af00b6) (w 0x1a411b8c6a80d3 0xc3a034c1f709de 0xb642c686290a52 0x13bc0348b730b42))))) (q (q (q (q (w 0x1a4c0b0830f0172 0x1b3431486bb0d0a 0x16842c688950daa 0x19401380c105b2) (w 0x3d402680190072 0x22a005c00b0572 0x9e0788b2500c2 0x211a01cc3a71031)) (q (w 0x864378821b1b12 0x16b2032c77b00c3 0x61c06380698216 0x354416c89ab172a) (w 0x18c288853317c6 0x1612060cbdb0326 0x13142698469140a 0x203c6af81c900b6))) (q (q (w 0x33ca076c5471062 0x3b442284e708e6 0x9e44218db30686 0x1a4c35580c11092) (w 0x198430285b90d0a 0x1b5c2c686d511de 0x194499884b120e 0x1fac3ae88410f32)) (q (w 0x20c440788210fda 0x1dec10d88471262 0x2112032c2130016 0x30626984e700b6) (w 0x24cc36a86930a0e 0x24c403280d507e2 0x3d4109821b108e 0x20c43bd880f0fda)))) (q (q (q (w 0x191442240658016 0x1dec2c382d91a2e 0x2c942b540f18572 0x211427f84eb0936) (w 0x134c060805b108e 0x91c296846901e2 0x1dec3f68bdb0326 0x258c23480ea81e3)) (q (w 0x1a6426240f38a86 0x21146af81c901da 0x150c07988430d46 0x1a4c35580f11092) (w 0x1b5447786a10d0a 0x1dec4078821112a 0x3b63cc88310572 0x72423580cd03f5))) (q (q (w 0x139c68b40cd9abe 0x11dc0c480cd108a 0x212415c877b1086 0x36a4460847881e3) (w 0x3c63f680f10952 0x7fc03783550de1 0x62407986890be2 0x1e6415c880f0fda)) (q (w 0x2c942768a8c81e7 0x150c079884314d6 0x3b42cf884701e2 0x1e64410877b0fda) (w 0xaec3a585ac81db 0x58c03781fd038e 0x11340c381830ba6 0xc3c16f82dd05b6)))))) (q (q (q (q (q (w 0x16346bd86290be2 0x3b4499884b120e 0x1d7442080df0f32 0x1dec40788210fd6) (w 0x20a076c0650016 0x145a041c7ed055e 0x1764319846d0a62 0x60c2d583a50742)) (q (w 0x134c06088471962 0x210442483c30a96 0x212c3bd87eb0eba 0x11a465988b681e3) (w 0x115c4218cf30696 0x1fb42c3858b15ee 0x2e6c5a240f3901e 0x211c65888431772))) (q (q (w 0x3cc26980c109d6 0x1cec041884b01e2 0xb7c16e82db108a 0x1a1434986ab05b2) (w 0x23bc05a81270d42 0x1fb42c688950daa 0xae43bd880f1042 0x210a041c0d51062)) (q (w 0x11e406680b59b52 0x21243bd87ed108a 0x30423b8d168183 0x356a060c4ed0572) (w 0x2a3406080cd896a 0xa2c1f8818509da 0x24cc2cf82af108e 0x19407680d50106)))) (q (q (q (w 0x19600587ed01ea 0x6fc422824f0295 0x191423481010176 0x64c4d789bf1846) (w 0xb8441083c3048e 0x23bc355858d0b72 0x9e442140839062 0x84c10d8d73108e)) (q (w 0x258a060c7990ef6 0x22f42ec884308e2 0x70414888450b56 0x2ab44e981bf0392) (w 0x210404188490182 0x1b1c17088210eba 0x203c36a8685112a 0x2e52041c7990ef6))) (q (q (w 0x254c5fd81630ba6 0x2f42076c2190392 0x11cc6cc8c1f183a 0x210c6d980ed108a) (w 0x18c42388490b9e 0x363418882130436 0x37c3cc8083120e 0x20843ae884101ea)) (q (w 0x18a442682e10572 0x1a142c685b90c0a 0x19447088310daa 0x18e005877b101e) (w 0x112428d824309c1 0x14bc6a183c30af6 0x23bc35588950d8e 0x7d4218839c8107))))) (q (q (q (q (w 0x134c6118a7f0afe 0xb846178cf3047a 0x11a44a6848681db 0x3b6109834b01da) (w 0x3b442184731489 0xfc442580831092 0x85442288471b32 0x2e40d082130436)) (q (w 0x1b1c342806301aa 0x1b5c44a86d50c82 0x1fb43ae884101ea 0x20c43bd880f1042) (w 0x19442682e111c2 0x6fc2e440638016 0x3594081884500cb 0x210c23b8189170a))) (q (q (w 0x20e4248821101e 0x1966b280650205 0x2e61398277137d 0x12c45918ad10ad9) (w 0x1aac04182b71616 0x1fb442483c311de 0x3b641087991062 0x126c25885ed1085)) (q (w 0x1b5434282b71ab6 0x203c410806101da 0x2e1405a40ed8f32 0x1dec3f6884508f2) (w 0x2d6424880f1042 0x30641080c1101d 0x135427f849b1b29 0x11e405a80f1908e)))) (q (q (q (w 0x2d63cc87ed108a 0xb641778b170e75 0x61405c8c3d061e 0x18142f8862900ca) (w 0x208441883c30b1a 0x3ce15b8c168173 0x49627f83a509bd 0x126c093c2b70ad9)) (q (w 0x14d40798847024a 0x147428b82410a5a 0xf0c05a80b908d2 0x1fac3ae88490106) (w 0x23bc35588950d42 0x213436a86850182 0x1dec407883101da 0x15fa041c8210f32))) (q (q (w 0xb6425e81131296 0x258c0e18d650206 0x1a1444a86c70312 0x36a407840b58daa) (w 0x2ad408140b98fda 0x2a3442340f19452 0x11a425f8a2309a6 0x357c05a88430172)) (q (w 0x225435087eb1082 0x1b5434280c10d26 0x1dec40780ed109a 0x19205ac8210f32) (w 0x1a140c4896308d2 0x6144d240b98daa 0x2e4421847300ca 0x30404180b5108a))))))) (q (q (q (q (q (q (w 0x1dec40786d50d0a 0x265a032c8210f32 0x10f428e81bf0202 0x17c4330897703f6) (w 0x258c34486870d02 0x20e0c483c308d6 0x148c1bc889f15b1 0x187404188490a86)) (q (w 0x211441888211086 0x11e415b8d5a8107 0x20c05acda90952 0x1dec3f688451abe) (w 0x139c4ef4083901e 0x3b615b80cc8183 0x18442380c10105 0x3d403288e10b3e))) (q (q (w 0x1e6403187b50ef6 0x1fb453640618016 0x1942348d6c80cb 0x36cc42286d50d26) (w 0x1a1413c88430426 0x203c4228d5f0daa 0x86c42382131042 0x157c5338b3080cb)) (q (w 0x12ac424852f0786 0x1a1413c88431b66 0x213444a86d50d76 0x86c42380650796) (w 0x203c41887ed0426 0x161a032c84b1042 0x6fc26982d10a3e 0x11a423c84c5097e)))) (q (q (q (w 0x44c0dc89828107 0x30f424980d30296 0x21146af80831876 0x2b34037816281e7) (w 0x1cec0c181130ba6 0x213417782eb05da 0x6140c4884301e6 0x1a4c18782d90256)) (q (w 0x1b546bd86290be2 0x1d7442080df0b1a 0x241c032884b101e 0x210a079c7991266) (w 0x194410880f0172 0x1fb46c9854a8207 0x58e2648b2e824b 0x13fc24d849308e6))) (q (q (w 0x49426984e7108e 0xc3c16c812b030a 0x163444a86290d42 0x1e6408180651096) (w 0x2b32092c7b50ef6 0x1cec0898b1700d6 0x181418782d905de 0x16346bd86290be2)) (q (w 0x3cc0818125109a 0x24cc425890700ca 0x1dec07a879900c2 0x18600580630f6a) (w 0x1961a5846b12fd 0x21140328d3b1085 0xa2c0c2823d101e 0xa2412988490786))))) (q (q (q (q (w 0x20c43da80d5055e 0x34ec23b40f39042 0x52c012801300aa 0xa2412980f3011a) (w 0x1ed43f682af128e 0x34b407e402581aa 0x212436784030556 0x203c41088431a82)) (q (w 0x24cc69d80d51062 0x1ed403080d5004a 0x2e07a800b00c6 0x84c1d382790fad) (w 0x62436a8d650d0a 0xf0c1238064804b 0x24cc2a180ea80c3 0x9447080610fb2))) (q (q (w 0x6243e787a90392 0x7d407840618f1a 0xe741cf83a300e6 0x9432086610396) (w 0x1f2c3a887d10dae 0x6243e487cd06e2 0x19442318b36804b 0x18e23589630d0e)) (q (w 0x1f5c03180ed0fb1 0x9447089330b3a 0x1f4c620861d00c2 0x1f243e5878d0f9e) (w 0x6a012c7d50f9a 0x10f4322853303de 0xf0c1238bdb142a 0x23bc35586d70cc2)))) (q (q (q (w 0xffc1a28a368037 0x42403440618176 0x111c51882f280c7 0x10ec164826303de) (w 0x19f430d80630f0e 0x291c00d846f0cf6 0x1f5c6d487db186e 0x16c2628469074e)) (q (w 0x194433085b90d26 0x1b5c2c686d50c82 0x1f1c3e287510fa2 0x1f341b887cb0f1a) (w 0x1dbc0e484830f92 0x167405a87d68037 0x1f1c3e788e11266 0x1f1c6d48c0e80d3))) (q (q (w 0x12c23c408d8f92 0x12a428f81268097 0x135408087d705ae 0x6fc02587dd1462) (w 0x11a423c84c5097e 0x1f343ea8371011a 0x6b407e404b8f92 0x362c25684931646)) (q (w 0x1841d387d7016b 0x1f243e587c701db 0x3c661b86d70ca2 0x2004079c39f1451) (w 0xbe404141038746 0x111422387dd0e5e 0x11a426281cb0206 0x1f6c61b8a4701e2)))))) (q (q (q (q (q (w 0x198434987a90096 0x1b5400d86410ca2 0xdc401280690dae 0x1d443e880f50faa) (w 0x1f243e5876f0f9e 0x2f6a00dc00b0f9a 0x16c2012c6cf17ba 0x14b454b82e705c6)) (q (w 0x3014603867d0fba 0x1f4401287d908e2 0x23bc35584bb0ea2 0x17b424d896308d2) (w 0x963c686d50d0a 0x16bc50b80710739 0xef41e280c90cfa 0x2cdc1fc83ff08e2))) (q (q (w 0x943ed8c37093e 0x194434289630bda 0x1f4436b86d50c82 0x1f2c3c687c50ea2) (w 0x1f2462087d30976 0xd5437240258f9a 0x24cc2ce87d70752 0x1ea4012804b91c2)) (q (w 0x1f2400d87c70f9e 0x338a012c00b0ede 0x101406480c7142e 0xf0c36784010816) (w 0x1a636b86610ca2 0x15e40f784f90449 0x14b42fa8445152e 0x3014603867d0fba)))) (q (q (q (w 0x11a403487d908e2 0x1a141d489630bda 0x2e444a86d50d8e 0x1f2c3c687510fa2) (w 0x1a625d87cd0f92 0x19ec1ce80710b59 0x324238849f19ee 0xffc4b185ed078a)) (q (w 0x1904328868507f2 0x30dc36786d70daa 0x1d443e880690fb6 0x1f343e5878d0f8a) (w 0x1f2462087d30976 0xe245a984e280d3 0x1c627384cb19e6 0x3d4012804b00d1))) (q (q (w 0x1f243e3876f0f9e 0x1f62012c01b0016 0x12e23484730326 0x2343ed8c3701d9) (w 0x23bc32886ab0096 0x1e343e387a90dae 0x12e3e687c90f96 0x303a034cb19181d)) (q (w 0x40416b84c9151a 0x1a43ee84450872 0x1f641e1851d047a 0x1aac046846908e6) (w 0x1f2c36b88ef0cc2 0x12e02587cd0f92 0x943e483c9181d 0x1a600587cf0036))))) (q (q (q (q (w 0x1f2c3e380610169 0x14bc5984061986e 0x11a423987d90786 0x1f741d387d700c2) (w 0x1f2c36b865100d2 0x12c3ed87cd0f92 0x3d43e7801b004a 0x2c643eb404b8016)) (q (w 0x12c47089330b3a 0x2c3e7801b004a 0x9630382a48037 0x192025c1851899) (w 0xa2c1e1823d030a 0x3543e587cd0512 0x6c3e482af00c3 0x2f843d440658016))) (q (q (w 0x52c11e82530202 0x1dbc03580d51aee 0x1f341b88d5280d3 0x1f640348083988e) (w 0x6c07a82af00ca 0x1f2430e87d50fa6 0x1b3c3e640658016 0x1f2461b87cb011b)) (q (w 0x225c4c88ba2816b 0x1f340a583710202 0x311c61b828f0f96 0x1f24035806901aa) (w 0x187405a87d90106 0x1943ed80f50036 0x2c3e987d50f92 0x1a1459c857080cb)))) (q (q (q (w 0x1b3c0c286d50806 0x311c3e587cd0516 0x6c3e482af01aa 0x2c3ec87d30016) (w 0x1f4c206808c80d3 0x1f2c3ed87d90f92 0x1a600587cf00d2 0x171424580290fb9)) (q (w 0x28fc36a81f50d0a 0x94c0c281010f52 0xa24145814b047a 0x1ac06a8c470f9a) (w 0xe72014c2af0f92 0x23443428201033e 0xa2c0c286d511e2 0x1f2415780d5188e))) (q (q (w 0x1dbc3e780f50052 0x1f5a014c01b0016 0x1b941d380bb1792 0x23bc47a83a907fe) (w 0x1f3c20687d30696 0x1a401487db0f92 0x2c00d87d300ca 0x1f62014c00b0f96)) (q (w 0x24cc15787d300c2 0x2c3e480290036 0x150c212837880c3 0xabc47080610bbe) (w 0x1f54014801b1266 0x11da030c61d0016 0x1841578071019a 0x1f3c2ce87d711c2))))))))) (q (q (q (q (q (q (q (q (w 0x6c01489330016 0xa6223872e8017 0x6c030c0d51a75 0x5dc4cc400b8016) (w 0x1960c48cfa8037 0x2f8a034c2b1098d 0xac418d4071830a 0x298c434408382da)) (q (w 0x234a046c86b10ca 0x2e60b680b58562 0x6a424940ed8016 0x16742c9887081e3) (w 0x2c5d3899881eb 0x724432410381da 0x6c08141258f7a 0x2ee200dc00b01da))) (q (q (w 0x2e457e88470466 0x2e00d800b02da 0x1bb200dc1770cc9 0x33c45df40b980de) (w 0x40e538858881db 0x49e38f815f0fad 0x206a095c4e71441 0x1b6a0bbc711083e)) (q (w 0x5dc1d486fd083e 0xe9c4e7419f88ce 0x70e0d881b90343 0xc6c18c814114d1) (w 0x5bc52f41cb854e 0xc7c0a0894483db 0x7b44cc81ef846a 0x57437641f7854e)))) (q (q (q (w 0x57436e41f98e26 0x7b410ccd630e02 0x7dc0e187c8844b 0x5040a480908387) (w 0x6840d781bb0516 0xea43eb86e5046e 0x7dc0e187c9074e 0x1c9420f88768343)) (q (w 0x119c2228d028387 0x67c22281c2847f 0x1c94207882e8387 0x70e0e1823e849f) (w 0x8fe669840f1b49 0x97e11981751911 0x6a40da8b130551 0x103c38d4273854e))) (q (q (w 0x8fe11f8ccc84ef 0xa2c14482530a9d 0xa9c1398c890282 0x1c440a9873484e7) (w 0x1c7c0a9874284f3 0xb5213cc279074e 0xfbc05b42958226 0x143a09cc1330272)) (q (w 0x12e4215417582ea 0xa8e6ad85df172e 0x66c41f8c611495 0x21aa0cfc19f0386) (w 0x1eca0e1c7c30392 0x2cc07b42a598ca 0xaee1d388128553 0x20a2166c4d50c7d))))) (q (q (q (q (w 0x209a168c71f081e 0x103c3d842e3999e 0x103c39b42e78e12 0x69c5fa42eb8e02) (w 0x9e450742f38026 0xcf4278850a84f3 0x35406c43078856 0xc360b28da681b3)) (q (w 0x32ba19ec59f1161 0x5f45b143558b2e 0xe9623f84848743 0x2dc21d6c593152d) (w 0x3c01343cf8b26 0xf766608af0804f 0xf3a1f7c59b1af5 0x3bc01343cf82b2))) (q (q (w 0x1ffc5a487e2804f 0x111c36e40ef8642 0x8cc66543f18dde 0x106e26a8844882f) (w 0x148a216c4a91315 0x11ac66d4431865a 0x2d1c1a58834886f 0x41c41a444d87fe)) (q (w 0x65448a444f8e7e 0x118e128801288b7 0x11fe3d8840d0f69 0x1216426840d105d) (w 0x21bc414840d108d 0x11fe23f87c08917 0x14a24fc4471079 0x1dc2ee44a3832a)))) (q (q (q (w 0x12960ae86e480ef 0x12be618816118d9 0x12ce3d4815f0e11 0x224226ccaa10c69) (w 0x118c16944df888e 0x1296252870a88c7 0x118a014c0290f99 0x98469e446385f2)) (q (w 0x2db453f83b307a2 0x41c6de8311141e 0x187c16f84470046 0x8e36b8661112a) (w 0x2062130c2dd0b61 0x5fc28e43d18696 0xf0c10e44e182fa 0xffc1e8885e843b))) (q (q (w 0x8ac25143d1968e 0x13ae15086a68947 0x13e611581950415 0x144644a861f1629) (w 0x1b6a294cc410f91 0xeb229ac16102be 0x11ac690453785c2 0x1cbc0ab86e48a77)) (q (w 0x86c27f421f843e 0x15264aa89ae8a7b 0x2c8a2a7c18d12dd 0x6a465d45598952) (w 0x2ef22aec4a90926 0x15f6197832d0022 0x1e322c0c4e719e5 0x58437545ad931a)))))) (q (q (q (q (q (w 0x1f322d7c80f0f92 0x1bda2dec6ef02c2 0xafc4eb45c582c2 0x198436384c3197e) (w 0x35a436b88950d26 0xafe1b884d50b22 0x1c722e4cbc50f99 0x49a2e7c7d502be)) (q (w 0xe9c3da45d1874e 0x17565138d448ba7 0x1bc22e2c5c51089 0x56e29a871702b6) (w 0x20c229ac4b51679 0x41c2ea45d798be 0x30b43eb45d585d2 0xacc4f48c888bb7))) (q (q (w 0x106e20d88468bbb 0x83a2e7c5cf1089 0x8c46d945df8462 0x17a610d830e8bcf) (w 0x17be2ce85a10fad 0x12960ad84a50f9d 0x17d640785991035 0x7244c785991089)) (q (w 0x20c22ffc2b9009a 0x1f22303c83d0b32 0x5643a143038606 0x283c18183a70fae) (w 0x182e67f861c8c13 0x2e6230cc1171695 0x22ec54c4627834a 0x203c2c9881c8c6f)))) (q (q (q (w 0x1ebc2e987bc8c77 0x19160cc89fe8ba7 0x45c30c81150025 0x45e20d884c822b) (w 0x82a20dc1d30025 0xb646154619836a 0x2ada323c3110426 0x6243d046658532)) (q (w 0x2864426466b90ba 0x6fc69040f581ea 0x191e32383148cfb 0x952181c303101d) (w 0x15c69c46878362 0x272440d46999682 0x21b453188748d4f 0x2d42359c59d0b26))) (q (q (w 0xcbc21846b9896a 0x1b2646d8b608863 0x18d2368c1af0415 0x212236ec419083a) (w 0x17c41b340398072 0x33c33b43678c52 0x46c5c446f381a6 0x14600680508e4f)) (q (w 0x4d602f81110269 0x1442394c16f1325 0x1acc43945118b36 0x6843e7459b8b32) (w 0x1cc65a387cc8d67 0xa22399c46b0fa5 0x12c200473d855a 0x12e2d988f50502))))) (q (q (q (q (w 0x24cc3e78a770bdd 0x211c53b89328e93 0x1d263a485a10b3e 0xd141a584971085) (w 0x337c32788428e97 0x14240d481b10926 0x150c4248479096a 0x193e4188821108a)) (q (w 0x1d3e25a8c1b0a11 0x167c42380df0c9e 0x138e59284e28c9f 0x134c32747578fda) (w 0x13b43ab871709ce 0x1d243e7859f108e 0x193e407893311c2 0x1d5e1a284911881))) (q (q (w 0xd1413e85b707fd 0x18742938497047a 0x3141a18b9707be 0xab4503878d1292) (w 0x150c14781b10356 0x1f1c27384ed1ab6 0x16843a488e1096a 0x193c20789330bde)) (q (w 0x145c24987328b6f 0x1d3c284852d0352 0x1f545a4864b12ee 0x11e42078933096a) (w 0x23843a485ef09ce 0x16842db87d90786 0x1d5c3e445178c9e 0x1f342db84790a2e)))) (q (q (q (w 0x1d2447084b509ce 0x16843e589330bde 0x2ccc2b845178c9e 0x138c28b870a8b6f) (w 0x17bc2d084ed0f8e 0x24cc47087490c9e 0xf261e484768a2f 0x2f6a2f7c3c30879)) (q (w 0xe241bd45498a92 0x62412386a88713 0x1aa62548aec8c9f 0x1cce38580c50f19) (w 0xb222d6cab30b59 0x1042d14749848e 0xbe576802e8eaf 0x24a43248b4308f1))) (q (q (w 0xf0c2004649896a 0x1ed43f8873a8eb7 0x2ac23b0c5170f9e 0xab40c0476d9316) (w 0x13be27787c88303 0xfba225c44b0ba9 0x30f466245d58446 0x1eae32884008ee7)) (q (w 0xf0c3d6cbdf0cdd 0xa2c52885708f63 0x7541158bac8f6f 0x1ec01a80909023) (w 0x1c4c0a9882080f7 0xc7c17a87370562 0x78e0f187ca90a3 0x219641081f70009))))))) (q (q (q (q (q (q (w 0x219411988510639 0x78e0f18851829a 0x2322432c9ed0da9 0x52c18680d3192e) (w 0x1c4c005811300fa 0x78c39b882102be 0x53442880190f96 0x1cdc6d6800a83c7)) (q (w 0x5840ab81f90f96 0x78e0f186ed1042 0x5c20fcc44508cd 0x2c03e800b0452) (w 0x2c21541718e26 0x21ae56487ca90a3 0x135626a85911481 0x82a437c2d91581))) (q (q (w 0xbdc435487b9a22 0x5c2435c1e305b2 0x2ac40b8c737052e 0x221e3ca81e3110e) (w 0x191a44cc59f05c9 0x1f40a5489d83aa 0x22be0f183ee913f 0x7544cd48b18f2a)) (q (w 0xbdc346880a916f 0x22c43e5868d845e 0x22c600288931052 0x20a245cc5991041) (w 0x1a3600288930d1a 0x84c4498b571051 0x6fc6cf48bd9162 0x1b5430f86930c8e)))) (q (q (q (w 0x22f4412846b112a 0x84c34687cb11fa 0x1f942a988b91162 0x22dc413882b03c6) (w 0x1a3600288931052 0x6fc26084d31b7d 0x1c4c59285729163 0x141414b84ed0b06)) (q (w 0x30ac36886471892 0x1e540f187e51162 0x225430f87cb000a 0x298c28b86d50d26) (w 0x11ac11588931052 0x224c4148827104a 0x22dc346882d1b36 0x224c41480051056))) (q (q (w 0x23f444a88a68ae7 0x343466e46478aa6 0x20a411785090372 0x126c323468d9126) (w 0x163c44988290a12 0x84c45746d1905e 0x1e5434687cb0da2 0x32ec414468d8ae6)) (q (w 0x224c0f588a79126 0x20b20f5c68d105a 0x8ac417852f114e 0x224c414857303d6) (w 0x204423b41eb9056 0x20a400281eb08f2 0xf2423c41eb9126 0x15ce44988290793))))) (q (q (q (q (w 0x140c109849b1115 0xa6c44b45038a0e 0x2cbc2648a208d1b 0x11e423b88931052) (w 0x163c5204811800a 0x3534269882d1a3e 0x20a440882d91442 0x15cc41784771126)) (q (w 0x15fc66a88209023 0x145c41784d3146a 0x2d54306488b85b2 0x32dc0d888a7982e) (w 0x347c28148af905a 0x78c44588af0532 0x222e3e5851708ee 0xa6468f81630a05))) (q (q (w 0x1f2c28b847903c6 0x20a42b988111116 0x58e00287951126 0x32da457cb2f0009) (w 0x11e445784c90362 0x229c3ca88111116 0x11dc2b98163105a 0x188a0b1c8931052)) (q (w 0xbbc0b8457392d2 0x1e540f18313062a 0x125624a882482e3 0x188e44980c11051) (w 0x8e4408c0b903f9 0x347c4c0488b8426 0x12d40dc882d0632 0x134c28488a7905e)))) (q (q (q (w 0x1b1c44588af8a0e 0x222e2c685f1112a 0x20b2323cd1f0c8d 0x20a424d8647096a) (w 0x221c40846479126 0x1f2c32385090426 0x224c41481bf1116 0x16342f88623105e)) (q (w 0x204640581eb0eee 0x84c36682d9165d 0x78c3e586470a12 0x204444988290c46) (w 0x14044534647800a 0x303424a450189a6 0x12561ce834503fe 0x84c24a8a1b0171))) (q (q (w 0xdb432385010a12 0x188c40884d1099a 0x1b5c36385f10c82 0x20a43ca88950b1a) (w 0x1ddc40581631126 0x8d441440b983d6 0x224c41488af1126 0x32d224ac8950d8e)) (q (w 0x133611a85090372 0x224c4148005092a 0x20944958492892b 0x1bc0ff8c0d030a) (w 0xfbc41682370dda 0x17c441481e30426 0x2d5c41245018b1a 0x1404284849b00ca)))))) (q (q (q (q (q (w 0x20ac44988290f2a 0x1b54342882702c6 0x7ac3bb880b0172 0x208205cc4950f96) (w 0x22e441641638b26 0x20a40b1882f14c6 0x2e605c85171126 0x120f5c95d0631)) (q (w 0x12564498829099a 0x207c266c37110c9 0x8ac61581bf1016 0x161c26984e7104e) (w 0x34a2280c5170fca 0x141c3f2822b0a8e 0x1405c85010456 0x14064498829092a))) (q (q (w 0x1d3c311c8fd1581 0xb6428b88931052 0x191e24a87cb03c6 0x23f428285730621) (w 0x14b42a18583105a 0x140416c822b0c8e 0x2e4449882903c6 0x140624a87cb0a2e)) (q (w 0x1db2281c1e30a05 0x140c2768343096e 0x150c2a3882d11fa 0x20a40f187e50a5a) (w 0x1f2c28b80b91126 0x78c1224503892a 0x1f941a184b71536 0x9162c38589071e)))) (q (q (q (w 0x84c13d8b5713f9 0x8f42c683ef0c0a 0x78c12283e10a4e 0x20b2122c7770b12) (w 0xa64122438f8e9e 0x2e428b886f071e 0x78c3ca88931052 0x23f2122c4950f96)) (q (w 0x140c122828f019a 0x125405c88931052 0x12d431140cd8a02 0x334417816303c6) (w 0xb643e588931052 0x20846648c18848b 0x225433481e3070e 0xbd411a84b50e6e))) (q (q (w 0x3344178163048a 0x91600288931052 0x1b4429680ad1715 0x30ac48b81d319ba) (w 0x1406680b90fca 0x224c414882d048a 0x199405c40058372 0x23bc3ca81890936)) (q (w 0x1ddc066882f02c6 0x12b4412882d000a 0xc643e588931052 0x20a425a82450372) (w 0x361a002c1b51126 0x60c2018a0f076a 0xa4417685711042 0x1b34376882d051e))))) (q (q (q (q (w 0x208c0b883ef1562 0x1e540f187e30eb2 0x225430f8213000a 0x2b6066882f02c6) (w 0x20a405682350f95 0x142441440ad9126 0x1605680051126 0x2b6202840b0c69)) (q (w 0x2e630f86bb145d 0x33608382df0f0d 0xfe20b1c2e10d05 0x62c24641719452) (w 0x11cc5d2418b88e2 0xbb61c083a4848b 0x7ea1c0c247147d 0xa6c37e438f8436))) (q (q (w 0x12fc3fb43a58db6 0x27c224ac323064e 0x140617c84b782d2 0x75410681a91155) (w 0xa5617c82948a07 0x2a7a2a3c5c91061 0x764614457385f2 0x14b435683fc8c47)) (q (w 0x23ac2b783c3081e 0x8f433b885111ca 0xcdc12982830176 0x36412880130676) (w 0x10ac4f440d997de 0x52406a80d9041e 0x94400983370676 0x202a06cc2850506)))) (q (q (q (w 0x206440a8813043a 0x2504421421d901a 0x208466d88308c8f 0xd2c3ad46659092) (w 0x1a0e39887ca8cef 0x36c06c46ad8fb2 0x2784276850a81b3 0x74c27c44ed837a)) (q (w 0xa0c25a8d4a8da3 0x10dc3bc473184a6 0x1e143bb87810efe 0x1bd402c86ec886f) (w 0x16449b83fc8e6f 0x78c18987ca8eb3 0x1aac30f821d0eb2 0x145c477889511ea))) (q (q (w 0x125c23b899b0eb7 0x2ec16a82d914a2 0x1cda3b6c40314c6 0x17c40fe821d00de) (w 0x10dc477858d0d56 0x6fc0ec83c9148a 0x13b410982370eda 0x14d428b856d0806)) (q (w 0x46c3988a63096a 0x2ec129823d0da2 0x36400782850506 0x2124323866489db) (w 0x1b4628b86d68ccb 0x1f3c42381170a79 0xb3422e853d8a2e 0x145c44a86a10aea)))))))) (q (q (q (q (q (w 0x14f6127853c8e63 0x24da39bc2d1108d 0x334428c851b08d6 0x9cc17b81ca8a37) (w 0x6d466f875a8397 0xdac21542738426 0x15c42b681bd07d2 0x29c41a08a808edb)) (q (w 0x22ca1a0c56510a2 0x1d6c30481a10436 0x68628b84370cca 0x23bc43586ab0a35) (w 0x6841718737009a 0x12e41a0856f0a5a 0xb6417c82730eda 0x302c10e41a18a2e))) (q (q (w 0x6ec0da86ab0116 0x145c39b8cdf11de 0x1aac1d3821c84e7 0x199430488ef1166) (w 0xb54027813904e6 0x30ec28b800f0342 0x369209cc479000e 0x1944355821d0eb2)) (q (w 0x145c33286d111de 0x1cc409c853c8343 0x225424d852d0d42 0x1cdc66f856f009a) (w 0x30ec0d0840305c6 0x2ec0a48141192e 0x11e408d80d5000e 0x94c11e81cb0a2e)))) (q (q (q (w 0x13b4142828304a2 0x1134406413981b2 0x9460af8c788343 0x94438b80e51a39) (w 0x1b4430f8651061e 0x13410d8ac9112a 0x9ce28b862305b2 0x194435589b10d59)) (q (w 0x1f341e186d111de 0x145c13987d90f96 0x194439b8b4684e7 0x21b441c88290da2) (w 0x4e44f581cb04e6 0xa0c05d8253047a 0x36406a84ed050a 0x4e660987ce81b3))) (q (q (w 0x212441888a91041 0x9ce2cc86be8397 0x105a0f7c2a703dd 0x7dc4238bb902de) (w 0x16643da41ef83de 0x18ea0fbc98f0bfe 0xffa141c5f514c6 0x245a153c40f018a)) (q (w 0x654655434192ba 0x10de2a18c8e882f 0x13b637885990df9 0x282a06cc0d90515) (w 0x146e0098657065a 0x2d5a29ec2531141 0x103423345ff8456 0x36606c82868c77))))) (q (q (q (q (w 0x145a332c33d0099 0x150c291459b8b36 0xa0e14185168d5b 0x35aa35fc5951655) (w 0x3c028459f8b3e 0x4d60b3813480a3 0x278a0b3c59303f1 0x2bb459141f98b1e)) (q (w 0x1cc62c988c68b1f 0xb323acc47d15ad 0x164c51e42cd8b22 0x13f62d084fc8b23) (w 0x18223adc0df0a8d 0x56401146098a2e 0xc1428b83128047 0x1db60ea820c8627))) (q (q (w 0x58a2cbc59712cd 0x1aa42ac41638b2a 0x165603f8c968ab3 0x1872011c5a10045) (w 0x14b44e646a98962 0x130c34882008eef 0x1a46083873a8987 0x1cea3bfc18501b1)) (q (w 0x21343da88310896 0x17862f08a0e8897 0x1ed23c0c40f0d95 0x15428147958966) (w 0x13cc67940559936 0x204627489de8fcb 0x4da413c1a916ad 0xbe408a486585fe)))) (q (q (q (w 0x2e840da8bac90d7 0xe4c1c684ca90df 0xe4e0d486a4871b 0x203c42281170999) (w 0x1602352c0f51062 0x8a465348119022 0x116c0d88b12910f 0x5dc365445b832a)) (q (w 0x20720bbc80d103a 0xbbc3e1488b888a 0x21c2177c9390e5a 0x2032449c7250172) (w 0x29243ac488b9116 0x19661708658914f 0x12457cd2f10e9 0x119a00cc01903de))) (q (q (w 0x31438d45d18ba2 0x22c658483fd0f3a 0x1cec3e781550de1 0x2040184155843e) (w 0x1d2c407421f81a6 0xd5433f864c916f 0x1f4c02c87c88cff 0x77469c48b98a2e)) (q (w 0x227433248bd8d32 0x145c387870b0e3e 0x22761a5864c8ccb 0x1dca460c4150171) (w 0x26745ed48c78332 0x233e4bb88dd135e 0x1f32469c2fb13e1 0x46ac715052e))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1491030),(5,1425561),(12,1523798),(13,1085473625417654417),(16,127242025229758921382625287),(17,2292159902540304564310505339240477),(18,297135834935421606908995584024),(19,616559730283776518244101374091),(20,864776896872423488),(23,127558852821192),(28,16241279089),(30,954875284208885897),(33,1139543209359646895),(34,16712081583),(36,136905574113464),(37,1042415336882693115867868577814),(38,1425454),(40,96768768565387),(41,96768768655499),(42,129207784399023),(44,4722830402015615115286),(45,109411771653779054783848495),(48,15503646873),(49,122407096840672632358789126),(50,108203104088588605979025455),(52,139101174210713),(56,11437733490063571353655),(59,1058442681200550027),(61,6494042131851751071879),(65,12953551001),(70,8633945489401927565418),(76,1094503917570801798),(78,205517995937372217347250667526),(86,123314123386405015691821122),(90,132504104468633),(92,124528251295934270784405529),(96,16980517099),(102,4722776346173823598621),(107,76169041687463665823301664),(108,1121499123901980838),(117,1099011914909302966),(118,16107708569),(119,1540364119575298115),(120,127558852821169),(121,16617317566374386972359879544117739526),(122,16913399937),(129,9335174031757284933784),(130,9150404801458388541468),(138,73449401725068867697614982),(139,1135039063197065312),(146,8855491099955487432747),(147,8855301930079440609313),(148,109411734719758510718410799),(149,1139543212648358081),(154,990878239617589387),(156,864776898751496253),(157,576519582752784426),(170,105563586428961),(173,83572547919905),(177,563009333223759931),(179,12987070831177367224352),(184,465522895143708307142464802077541291606022),(186,1085473625686122641),(187,9298275989426595807264),(192,1121502972125511855),(193,1819509228529090594),(197,886472062269703258505560317959),(199,1324087980348203014),(200,11843327642267988451354),(201,111829881506892948957519927),(205,1134986277444886544),(207,871585959133813122043715788832),(208,103371643597288141908271126),(209,1040432681274720431),(225,9298212957725321977899),(229,1089941485011042330),(231,163425616307353245215308726278),(232,1085496165540429999),(241,704545),(245,132504104698032),(246,12953518225),(247,1581239),(251,9150639005139001679915),(252,113643639274792352479641625),(268,702645114417979425),(270,13651680614313187983410),(271,7305698874393506152583),(272,18777373921608059592012769921887248418),(274,7121271960555431403553),(287,131951596675161),(290,1094503917570834570),(294,1089973376754573487),(295,1134990677303369817),(296,684609272277377057),(298,1139547611231355057),(303,136902150955153),(304,123616354697178089867608098),(308,16175136913),(313,36574286124867380446691360),(315,8486186877131357364311),(316,72541305245646266477281368),(321,16174293070),(330,139100771664029),(337,9335174031210079256728),(338,102265051127866),(339,12618009843414642122777),(340,55616491367525793297227912),(349,126451421331553),(351,37783101309053563839307835),(358,563013732679901276),(360,1080947480969617497),(369,128653061865561),(370,4722875425365424463904),(371,837753100084912186),(373,702645111263797276),(374,37480832969659609914900514),(375,1135009371148263485),(377,8523269561548874596490),(385,105563585888289),(387,623994626214584620877794902168),(390,86321931640974),(393,1441187618913386528),(410,14499591248083033849922),(414,11806425149669892284448),(416,1085473625686278319),(424,846849518089030855946956030024),(425,15436677319),(426,13577348635934797389872),(429,163354646046384696539016463816118745096239),(435,8782736489774992637541603795533838),(443,72539681625894416395173932),(444,134156727894228),(445,13691871370),(448,4722884429266077171738),(451,12953452697),(452,14832722058),(453,129207784546474),(454,129207784546445),(455,11142342363015744405542),(457,12282372246),(464,247607957310063223079140941863),(466,9150269686871960772624),(470,563013731606028348),(480,127005942538390),(484,139104463233251),(485,139104396075184),(486,14228807826),(487,4612122915974116999197),(488,103372086837060417840930838),(489,921139219441970303187357696050),(492,13872496542763753201720),(494,511805950012342414503419243233543486767170),(497,133605830836370),(503,544971292731113504),(504,702640713217318928),(523,1053944579668443311),(525,7158178969948368552070),(528,4612194960923368480800),(532,16644776141),(534,136905372786737),(535,869298093920854161),(536,16376553667),(539,9335174031211019190460),(549,9298253490124116459616),(550,103371643597287042329468950),(551,1035913683047768091),(553,2515266406971510306941989988876316),(557,1094503914618151087),(561,626456299680560257235109888134),(566,194620672491619),(567,194621209362531),(568,194621209395299),(570,68613440138143526198296711),(571,16242229475),(572,16242262243),(575,136351924822074),(578,138546787590233),(581,136355548889177),(586,199027308986435),(591,1116958684795871261),(593,132503433502859),(594,105563317993505),(595,1621361844068098120),(597,8966203116541158375600),(599,7084337934513203847201),(601,7084387477404552478753),(603,12953551005),(609,32644945066118975328665614),(611,139101174431901),(614,4722852930459380867114),(618,563013732679901244),(620,2535548813854562320350264173240354),(621,136905372475552),(623,2596433184796258281169245700333590),(624,203417369329699),(625,1121528812058198169),(626,9298023757610289201184),(629,113643749955257344492838937),(630,136349106577424),(631,1116998272918601785),(636,132503433502890),(638,36574175444400737622622240),(640,139101174456477),(641,129205167054990),(647,1085473625686147217),(648,76472675203001665288863776),(651,1572993),(653,8965959893568273334406),(656,12953264177),(660,126456722677824),(666,136905372663991),(667,4612208489316584267835),(669,109412029908202684592807978),(670,133603213631638),(671,13724936101522781667380),(672,13724936103172250435636),(675,105563317551137),(676,287236849089221411937397956634),(677,1139547061408858300),(679,17115838850115866865028371556230905866),(684,1121528813870399705),(686,136905372786914),(697,139100771729565),(702,133603750527158),(704,1139543212648317132),(710,3539072),(711,127558852821209),(712,563003285641101341),(714,12550791307),(715,544997684231733304),(717,133049564938337),(719,11806425149670160719904),(721,14351864145614343323654),(722,106664910053514),(723,14499438098204019736582),(724,163425615864559321056148537350),(725,1747451634491162658),(726,1116998272919207993),(727,105562780581921),(728,1842027226665943074),(729,3449143),(730,3481969),(731,136905372795096),(732,3547451),(733,1860111448459337810),(734,864770299802632225),(735,3186967),(738,1053921484755968033),(740,864774697849143329),(741,3350811),(742,13356465085861937504303),(743,1053947876122378273),(744,7140002449738292699976076913999951),(745,16107651130),(746,4464621008333423509521),(747,1966170),(748,3187043),(749,131954281414720),(750,136903694753952),(751,1085463728604979342),(752,76168082668461356982403104),(753,3350823),(754,13208332681419566997542),(755,1085494517279613073),(756,96718788444595699669467183),(758,108202698242195238399959087),(759,12765664862997775466522),(760,3547439),(761,6715177846115918069792),(762,16644055118),(763,720660613043462279),(764,1135043453593067613),(765,3383607),(767,16175128751),(770,3547447),(771,16644055130),(772,8855301932277457191000),(773,1121530463339176129),(774,1121528813870317752),(775,1089998115900424375),(779,14020088512500852293692),(780,128104850079910),(781,3350845),(782,15705358563),(784,1121524412534620214),(785,129205234262155),(787,1040428282691068039),(788,3547457),(789,576491542320398358),(790,2028471242602572963435951522136070),(791,14647165200672710262850),(792,3285347),(793,14942313105852063088706),(794,15052993570294320398402),(795,601709588411321238805166506118),(796,12064621030353373036610),(797,106390195037559124419862560),(798,599233709660911500678794788878),(799,576529479565672540),(800,3514703),(802,136904701427887),(803,1053968764360220768),(804,1139547611097522392),(806,13208413754460270772294),(807,2353044271366085089298874074783786),(808,3514711),(811,124804368777350),(812,316950432973831394360954322976),(813,2332704912893443004169322554933273),(816,3514715),(818,6490965355418867812535537433313304),(819,80273610948643),(821,8855473083357954695207),(823,3408000),(824,80273610948709),(826,1035908187906162790),(827,103367400792108542871592982),(828,1080944184179867760),(830,13356212883732445225039),(831,36574175493948582075613232),(833,12618437700773613142038),(834,3481959),(835,139104933011633),(838,4722911482202137485337),(839,1094503917570900114),(840,702614324535320603),(841,3481963),(842,136129065361742300486356223371937529061410),(844,1094478076094898315),(845,11142099159290017587238),(846,3288653839),(847,702641815480746012),(849,1139547611231772903),(850,1135039063196958762),(851,1135043461780512846),(852,136904903041251),(853,3449203),(854,1139547611231699154),(857,12886401088),(860,136905372664001),(862,1094503917638443208),(863,11806479192865622130720),(864,1053922586415644778),(865,657604719695413264),(866,11806479192865622130736),(868,11621863147636018077725),(869,563003285842886688),(870,576496490458251296),(871,38689869442725882091987023),(872,3506368),(873,12765583798203610046490),(874,3473536),(875,3506304),(876,122408203798455938494070850),(878,123314123386405014953541657),(879,1085473625417687185),(889,1089955232597753970),(915,129205167079563),(916,1089977223501201505),(920,37783211944482009621430304),(921,7084369463005371957271),(923,131951596798041),(926,136901480038550),(932,11585073224686030372890),(933,8560036900521772703815),(935,16712106225),(938,11585118278274758623261),(939,117570471080877648846643206),(940,33853797224871843798024226),(941,105559156334617),(944,96721149956649937485103136),(949,11806353092076122865689),(950,1058448728581857422),(953,127008761045158),(954,13355924648406880313355),(955,1139531664957333621),(958,1396214294534086694),(959,1121499123901980711),(960,4612122917624860639257),(961,307039355139028688265558638620),(963,576493741612023834),(964,139104933011672),(970,864793393237540897),(981,1932092074401251350),(982,576524531696025650),(984,4722888963654446407730),(987,9187523493234663153830),(1010,1135039063265132748),(1016,96718788228419618752167965),(1024,4722848418613416312911),(1032,139104396075234),(1043,16175128743),(1064,119311240331438),(1074,623988277804297944960393756820),(1077,76473524082046261934661766),(1079,127008761045162),(1084,783705507583754289),(1085,76473745663649878990250154),(1086,16644964472),(1087,3383655),(1088,1044962120432017583),(1089,2941231),(1090,1117019159009239136),(1091,11745239175),(1092,3449209),(1093,138544975421518),(1094,1094503917638443206),(1095,113643491624268673533354039),(1096,2596433184796295188168745448374294),(1097,8356976724428044529208138765180960),(1098,3383424),(1099,576527280542253112),(1100,508942495779250208),(1101,136903694680231),(1102,108203325476538538166771791),(1103,788217906056052881),(1104,12282380438),(1105,576527279736946744),(1106,544999334170386520),(1107,20106845326115260061128723484765421602),(1108,4722884447410435317786),(1109,1058448728514674830),(1110,11142297321521979711530),(1111,1135040157474242653),(1112,846820506821127387566534443087),(1113,1080949679992873053),(1114,1139547611231649980),(1115,1044926379458224199),(1116,8486367013419199496214),(1117,8965991420966902775942),(1118,8966171565502290649262),(1119,1090003058870198351),(1120,124528251295933721028591641),(1121,1139547611231568050),(1122,1139543212648317130),(1123,15503999151),(1124,80273610948694),(1125,13688047119174080364604),(1126,3514721),(1127,8458391268877788209022059355234330),(1128,3481935),(1129,139101174235293),(1130,864774697379110967),(1131,3383643),(1132,316941969902793790644325793824),(1134,3416379),(1137,1360181098864492558),(1138,80273610948698),(1139,1134987379708313724),(1140,864771402066083904),(1141,80273610948704),(1142,837749804301860922),(1143,3440768),(1144,3481903),(1145,316932297130984129881297854486),(1146,3449175),(1147,3383639),(1148,819735405792378934),(1151,1040432131183337622),(1152,136351656386614),(1153,2892119),(1154,3416445),(1155,1116998272918749241),(1156,14315123807345938333762),(1157,1139516821147631770),(1162,1058448728581857446),(1164,18136064262251954405949466),(1165,18136064257745605194104854),(1166,1139547611231699122),(1167,1080992560543703119),(1168,3416411),(1169,2842967),(1174,16913465473),(1175,16644964481),(1178,136351656714294),(1182,15503745190),(1183,80273610948686),(1185,136354877939814),(1188,132505715417264),(1189,16912711773),(1190,16174678121),(1195,6494024117452704669832),(1196,16174678125),(1197,132506721845357),(1198,16174751920),(1200,1035927975893524519),(1201,108202661326189092844003375),(1206,16712081553),(1209,113643749955256794804297784),(1211,3416435),(1213,11142315338119445266446),(1214,7708172398800220013494626989596701),(1217,828750302836629639),(1218,6789199044230358679700),(1220,13651153631026661179442),(1221,16175136817),(1223,9150639005139001606187),(1225,133050571571297),(1230,139102985822269),(1231,1139544862318485724),(1233,1116999922856960055),(1235,136355885498585),(1236,139102986403957),(1238,11745443982),(1239,11585073225236054728730),(1241,3416427),(1242,544988887400054809),(1244,139102986403949),(1245,87971265175567),(1246,11142045110595588571147),(1250,108208195993507317894889542),(1251,684599925757370391),(1258,1396207697464320022),(1260,136129065361742301695282042986566703767586),(1261,3449191),(1263,1974508),(1268,136903694680241),(1271,684627416971264024),(1272,12953551008),(1274,1094477526070509718),(1275,136905573728361),(1276,1094477526070542490),(1277,139104060383445),(1280,436884901674221593),(1281,14564253830),(1283,16712106200),(1285,1094498968359362743),(1286,563016481593032760),(1287,576514084792107040),(1288,576511335945879578),(1289,576511335945879626),(1290,563003285842837578),(1291,2028466290842674116885172300431366),(1293,132506721984657),(1295,100063276326966),(1296,132506990731457),(1298,136905372786864),(1300,2028466291749516060052333485178886),(1304,12765709902292852490266),(1305,316941969902793790644325449754),(1307,15503999174),(1308,693638465322098830),(1311,576493191252230170),(1313,12282175623),(1314,132506655146167),(1315,103375480398456633684475911),(1321,4722911466257004249113),(1322,436899747295928345),(1323,123314123386402266375880770),(1324,1121530462130856089),(1326,1053945679448522926),(1328,106113609965617),(1329,139104932995265),(1335,7890714018136336792444254701240335),(1337,12618009843415447429145),(1338,138555110088899),(1341,1094503915490492462),(1342,1139543762806857929),(1343,576493741612089370),(1344,626472924366164548418442690754),(1345,1139547061341741273),(1346,129758144512075),(1348,106115422896285),(1349,1139516821147566234),(1350,136905372827879),(1351,96718234826095207838384153),(1356,8633918497494601515146),(1360,15089999657227778498594),(1361,16617114724944771795730637837180223498),(1362,124806851911818),(1368,576496490189815840),(1369,1116992773347090489),(1372,133603012305043),(1375,106115489857593),(1376,576496490458316832),(1378,100617059180686),(1379,100617059221646),(1380,508942496047685664),(1383,16617195862012337906097615151594356742),(1389,136903694680181),(1391,119311173222552),(1392,9335137998014409965762),(1396,106115489988765),(1398,15571148995),(1399,87970459901975),(1404,1094477525197996179),(1405,8929066404873044705419),(1411,562985691509030944),(1412,12618036865563303231567),(1414,213862662848611),(1416,16617195862012337906097615703833329682),(1417,1094477526137757862),(1421,136128068501605072126751667837006543773702),(1422,1089998115900416135),(1426,1121515617918664857),(1427,1121502421899804825),(1428,9335169527061636006076),(1431,1089974476467519658),(1432,576524531696156754),(1434,842273746773524627),(1435,103367400792108542938767439),(1438,136904768684215),(1439,136904701575351),(1440,1094478076094898330),(1443,12618090910408166268950),(1444,12618090910408166268998),(1446,16175136961),(1447,16712081601),(1449,9335174030110165246157),(1451,16175128752),(1454,309521584144435491191459954722),(1455,1914089222441812010),(1456,12765561280206010277917),(1458,100062068129809),(1459,57128644878783260614418486),(1460,100063142223926),(1461,819741454247182390),(1463,16107618358),(1467,819734303528837174),(1468,73148646009691107638010030),(1469,100065222598710),(1471,1058448728716075162),(1472,1094503917571096746),(1475,131953609941046),(1479,117269494144196338226946082),(1480,139101174210617),(1481,96718788228419618550841369),(1482,122105197422654854925770786),(1483,133605831155925),(1485,8966176092743431454914),(1487,8633913992245169733770),(1490,129207784259722),(1491,106113610752145),(1492,1094478076094660755),(1493,106115221553297),(1494,127005405601962),(1495,103366643761299),(1496,96218677100583),(1499,136905372827793),(1501,873796744135131270),(1502,8966135548799832473746),(1503,1966224),(1504,106115489988753),(1505,1040432681274695830),(1509,1053944573828915243),(1510,96718788228419618215272465),(1512,8670987639222433071242),(1513,1040450824424702118),(1516,1139544860371943580),(1517,111829918476942290041921591),(1520,4722848400468722704410),(1521,11437499272096421175334),(1522,3652689537965578338310),(1525,127008760782983),(1528,100065759912075),(1530,873799495061913738),(1531,1035927976296177703),(1532,1121528813870399654),(1534,84122774093914),(1535,100615380688935),(1536,136905372827849),(1537,1139547611231699156),(1538,139104933011682),(1540,16107700288),(1546,7563957791726800871560),(1547,1121530463808970936),(1553,562985691509047338),(1554,8855094756801476567119),(1555,102264245854266),(1557,7158183480145401471146),(1559,1135043461848514738),(1564,864770299802542144),(1565,127008760971398),(1566,127008760971407),(1567,101716570980494),(1569,1094503917638443174),(1572,12416573610),(1573,129205167136943),(1576,12483428410),(1577,133048558166033),(1578,837758051645251642),(1579,657604719695413345),(1580,85221144526906),(1583,16106922074),(1585,1914087023149891622),(1588,1139543212648366256),(1590,96217066496016),(1591,12953460911),(1592,1080992560543703057),(1593,8929070911221920907410),(1594,79171347497039),(1595,9664471130),(1598,136349106503777),(1601,1139547611231781052),(1602,2028466291749516073564784185065478),(1603,106114617442457),(1604,136902151110816),(1605,136902151102624),(1606,7969822190145161576583),(1607,1139544862251368636),(1608,83569393467409),(1609,96768768458887),(1612,842261101517365390),(1613,1058470169796796554),(1614,16174424169),(1615,1139507470265040974),(1616,1179734),(1617,1597457),(1618,792729752423243918),(1621,1053944579198673062),(1622,128655344214191),(1626,1139516821147680944),(1627,1121528814205984944),(1628,1139547607875936432),(1629,16712081584),(1631,12765628834750780792858),(1632,1693423836756484184),(1633,8965959894120512241802),(1634,1040455770481934478),(1636,16644243545),(1638,83569393999950),(1640,1089954680358510679),(1641,1080947479962837016),(1645,34760233285634986286137366),(1646,15637799054),(1647,127555698098265),(1648,128658095595687),(1649,12765583798204617080906),(1650,1121502422637977753),(1653,84122774093878),(1655,14564303000),(1656,12953264273),(1657,129758144512204),(1661,13208386729564038815782),(1662,132502963740814),(1664,1134986279256858703),(1666,4612231017210728603704),(1667,85771571437596),(1668,13208337187767973437478),(1669,1135033558256771143),(1671,7084252339176946802713),(1672,1139547611231355047),(1673,792729752423284875),(1674,134156727894237),(1677,1540294300922478614),(1678,1540364119910842390),(1680,13355924648408021327914),(1681,9298276039463032807607),(1682,76171477315285562806436023),(1683,13651113095330339184727),(1685,1094477526137757873),(1688,53198639728292136364368008),(1689,136902151209135),(1691,132502896590993),(1692,1094478076094898346),(1694,18777373889419200718953653516160606242),(1697,563016481593065532),(1699,16175128769),(1702,1135044011537260737),(1704,11437499272096421175318),(1705,576504187979350030),(1706,100617059246230),(1709,1139547611231748280),(1710,297139463225707137219013705794),(1711,7181434955),(1712,8928908745346887942176),(1714,576487143736950822),(1720,136904701575361),(1726,869298093920878737),(1727,1099011913835569335),(1728,127004733890631),(1729,720660613043437703),(1730,788217906056077447),(1733,15503999161),(1739,13208337187768711438383),(1741,136904701657263),(1742,1121529913650503855),(1744,132502963200105),(1753,132506654941360),(1758,12765583798204147130397),(1760,96768768688143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5439086cf0e35 0x20343d8881891b7 0x13ac38a47b19016 0x145c40f87cd107a) (w 0x1d1c452873e89d7 0x7bc39748df8e86 0x238614d82a10e56 0xd3e1a7818d0919)) (q (w 0xf0c5a3892316c1 0x212c0b086fc91f7 0x5340a5807d11fb 0x341c2238c76921b) (w 0x5bc683490f941e 0xcac268491182d2 0x1872268c1d5065e 0x244e291822b196e))) (q (q (w 0xa445c7869b0b55 0xdfc1c284be8523 0x1c5c0ac870a86ff 0x54439d45ab8e02) (w 0x245e2328b088d37 0x32da491c8bb16fd 0x1e1a492cbf90352 0x3e2493ca7f0742)) (q (w 0x14bc5ed49298166 0x24c600680b69257 0x208a499c3df01f1 0x11ec41988551a4e) (w 0x10341fc48238902 0x211c210884c926f 0x19441fe44218f6a 0xf961f289329273)))) (q (q (q (w 0x14f2499c2fd0b11 0x94c50583e30152 0x16642c9808c8153 0x694662408d8a2e) (w 0xf542bc493b97d6 0x2a8431a8539112e 0x2254363861f061e 0x225435084ff0942)) (q (w 0x28c404e84348a73 0x12d42db409d888a 0x9de13b88428af3 0x122dbc1991875) (w 0x40448646a1818a 0x3584439490d8176 0x2c66886ca9283 0x2a2c43a883b1056))) (q (q (w 0x52a4a2c1191092 0x1d12394c8490e52 0xbd4390894782a6 0x25140a6831d0016) (w 0x7bc11a825d1092 0x29c0a18728928b 0x27c416781ef18e6 0x21b2165c9450596)) (q (w 0xb2e16587298072 0x21224a2c59b1091 0x27c24a3ca89128e 0x22be457894f85ee) (w 0x1c820bac2f502e9 0xacc4a04947928e 0x5d40b78bab115e 0x251c42489930472))))) (q (q (q (q (w 0x5d6394800b0596 0x249c31582d9157d 0x17c40fe81ff0742 0x249c13f41fd8b1a) (w 0xc7418f82d9051e 0x163430281fd0426 0x7f408580f283fb 0xd1c1a6839903fb)) (q (w 0x1c8406282a714e6 0x1ffc3b2814d0016 0x19440f787a310aa 0x212440c882b0dae) (w 0x5d43df883b128a 0x24440fe41ff8f0a 0xe8c1a684470732 0x3141538a73141e))) (q (q (w 0x1ffc3b2872119a2 0x19440f787a310aa 0x7f6424882b0dae 0x264c43682b10035) (w 0x20640ff81fd074e 0x1e1441d89451092 0x229a00dc1750f7e 0x7a41ed835f073e)) (q (w 0x2ac444b88a304de 0x1ffc3b28ac11ac2 0x1f64150815f0a2e 0x13320bac721083e) (w 0x98c13d881903e6 0x280456082150f06 0x139c433858d0c0a 0xae417c858b09a6)))) (q (q (q (w 0x1d1421f88550eca 0x21b42228875088e 0x57c3c2829705ca 0x7f600d85170fb2) (w 0x280456082db13b1 0x1efc40c829702be 0x1d94220844303fa 0x1f643c288550ffe)) (q (w 0x9ea0fec01b0a2e 0x217c2d8818904c6 0x84c10a8a250c6a 0x106420e85b3073e) (w 0x23bc5008ac110e6 0x1ffc3b28175141e 0xa5c172886d10aa 0x1f64390815f0f0a))) (q (q (w 0x7f440c801b0a2e 0x34220fec7211076 0x133441584a703e6 0x142c19a84d30d16) (w 0x291422083a310be 0x100c23c8867141e 0x1ffc25a853518d2 0xe7c47789db10aa)) (q (w 0x84c43984f50a2e 0x13d40ba801b0f0a 0x7f43d1881902be 0x1f6443a87211076) (w 0x1dfc0fd41f38036 0x1e1416e81e50f7e 0x295a0f2c01b0fb2 0xe7c36e8a0f0882)))))) (q (q (q (q (q (w 0x8540f286cc83ff 0x1b5447887d90f0a 0x7ca0f2c01b0a2e 0xa7418a876b1542) (w 0x225430f87650b62 0x7943ff885503fe 0x21cc41d8517055a 0x1e8c40c84f502ea)) (q (w 0x1f64390815f03fa 0x212440c88bf0036 0xd2c20683fe8037 0xd8c2ad8d5c82eb) (w 0x6e005801a83cb 0x1e1a0f9c9450f0d 0x264a0fec94505c2 0xb641748745085e))) (q (q (w 0x6c0fe87d903e6 0x8ac00d41f39092 0x2064266883a83fb 0x141c26984e710ce) (w 0x25140f9887503fa 0x7f6157828883e7 0x212210ac43f0a21 0x3545e1428998a6)) (q (w 0x8c40d58baa8563 0xa2437d807d0bbe 0x133443342cb8036 0x21d428383cb09a6) (w 0x166c41d88190d96 0x6fc118882b19a2 0xa2437d801b1a6e 0x21b416587d902be)))) (q (q (q (w 0xe639088490072 0x1efc0a5810103e5 0x1f403b876d0de6 0x6fc118803902d6) (w 0xa2437d801b1a6e 0x219c4ac84cc8073 0x166c41d88190072 0x34dc0df82311092)) (q (w 0x22fc14486fb0036 0x321a00dc8191092 0x1f4107403982e6 0xa8420a851082e7) (w 0x145c2ab8ac083e7 0x31240d14289860a 0xb2e0038c3a8347 0x185a172c1ef0d65))) (q (q (w 0x26e2090c1230242 0x6ec048412385f2 0x1f40a682310a12 0x94438f42e982b6) (w 0xba638b82e904a3 0x94219ac46500b1 0x126c44787230952 0x1aec38d8251892e)) (q (w 0xb43838895066a 0x168405d80db0056 0xb638b87110e26 0x1e401680370061) (w 0x6fc122403182b6 0xde5f08a3f0e3a 0x11cc1b1c1290e39 0xdc11e83e308d2))))) (q (q (q (q (w 0x117c45440378e22 0xdc00d8b490743 0x1b5c36a86510d26 0xc142e485a10e36) (w 0x5340a581010e26 0x6c1d088da882b 0x117c1fa84388743 0x2c2464286d28833)) (q (w 0xd5c32886610832 0x120c19a83530dae 0x1c0c0188345082a 0x1c4c2e485a10e32) (w 0x1c17487050e22 0x1e5408080150012 0x534016814b0226 0xc142d5815b00f2))) (q (q (w 0x18c423840318e2e 0x8f40658be10b86 0xf145de83e304e2 0x123458484690776) (w 0x194433086850832 0xe8436b86d50a1a 0x1c4c241834b066a 0x2f8c18489ae86af)) (q (w 0x16e434980370036 0x1c1c2c686d50c0a 0x6141ab871b034e 0x40408987950062) (w 0x5403c802d0296 0x16ac2d080070012 0x1c442e4814d02b6 0xc1417487050e2e)))) (q (q (q (w 0x17bc347801a802b 0x72402e871d06da 0x23c1098d65037e 0x17c0a580dd050a) (w 0x1c4c4f7811100ea 0xb60c286d70cc2 0x6fc0e482450e39 0x1e1c1858d648063)) (q (w 0x64c0658b46806f 0x1704454846908be 0x1c742d3801b174a 0x6fc0e481c70062) (w 0xb40068095006e 0x17240a6870d0e06 0x1b5c3288713060a 0x6142d088ef0d56))) (q (q (w 0xe6c4718294805b 0x117c2228b490e4a 0x52a018c5ef1152 0x27e445d8bf100ea) (w 0x255c31b403785ae 0x1c7c10984ab035a 0xdc0df838f1aca 0x12cc08980310036)) (q (w 0x5343878185005a 0x1c1438887130b92 0x1984328858d0be2 0xb62d083050dae) (w 0x26401b867d0e39 0x1c92018c7110e1e 0x1474222823d0ae6 0xc400d83c31152))))))) (q (q (q (q (q (q (w 0x1b5434987130226 0x2d2202ec8ef0d56 0x117c220824b159e 0xf0c2f788a90a3a) (w 0x1aac36b86610ca2 0x2641b1405f91de 0x1743ca805f0036 0x1c0c0168c3b08d2)) (q (w 0x1c4438985c90e32 0x1b5434980150e0a 0x56c18285ab05d2 0xb638b85a1029a) (w 0x6c00e88e31701 0x119438e88a907fe 0xe741b6837108c2 0x19440168073069a))) (q (q (w 0x163436b85f10c82 0x1c4438985c90b42 0xc1417487050e2e 0x30ec2348030805b) (w 0x6a4284871e8063 0xc40c2838f035e 0x163436a85f10d26 0x1c3c01b81bf0e0a)) (q (w 0xc608087170b42 0x52c2d4806b1379 0x2d1c1a680bb012e 0x147201bc1011692) (w 0x1764086846d0136 0xdcc05689090b96 0x117c400843506de 0x5642d0840b080a)))) (q (q (q (w 0x2cd44f7405d8786 0x52c12880750e0e 0xdc1a280bb030a 0x1aac02e8b49168e) (w 0x17c435d86510cc2 0x163444a86d711de 0x1c0c15c80310036 0x5642d087190e1a)) (q (w 0x1c4c2e4814d02b6 0x5417487050e22 0xb408083050e2e 0x11945a340318e36) (w 0x8f4383828d0176 0x30ec234851d0326 0x194400d83c3030a 0x1c4c47786ab0dae))) (q (q (w 0xa445f140378b42 0x168c2d385c10196 0x11945a48b47069a 0x17c43028651006e) (w 0x1c0c00d858d0dae 0x1c4c2d087190e1a 0xde08581090e22 0x17622084431211)) (q (w 0x3cc38883951425 0xd1c1a685a300ba 0x1c4c38c870d0e06 0x17e08581090e22) (w 0xe7c51480731aa5 0x1c6438184330746 0x1c4c18285c90b42 0x26ec1fd40738e22))))) (q (q (q (q (w 0x197446888f5073a 0x2fc206ec4350cbe 0x1d41f1814b050a 0x2642398bd1001a) (w 0x1c441b683710e3a 0x1cc23080dc81e7 0x1c4438985a100be 0x1c1401b80f30216)) (q (w 0xc142e4871b0202 0xc43ca8465029a 0xba40ad871b005a 0x561828717002a) (w 0xe741b8818b1909 0x118448485d914de 0xf0c1de83a3073e 0x19443308685122e))) (q (q (w 0xd2c36b86d50c82 0x1c441748705002a 0x1c3438185c90e26 0x1c5c18285a10e32) (w 0x4d41f58930802b 0x1c8c531871e805b 0x164c39285990b3a 0x20445d890a8063)) (q (w 0x74c0d5820f027a 0xbdc18e83191856 0x83c6518c6c806f 0x4417b83190356) (w 0x2ca201bc227006e 0x32e459781d512ba 0xbdc0f78c6f0632 0x16743cc4037806e)))) (q (q (q (w 0xc438b405f8f42 0x20e42ce88308063 0x3761198bbe80e7 0x1e82079ca631972) (w 0x1b6a086c71f018a 0x4d64a7816f1922 0x31437081ef16c9 0x7bc0b78005026a)) (q (w 0x271c3cc4135929e 0x4d60f78005026a 0x19441ff834b101d 0x1c5c14d827f0c06) (w 0x212c5fb88430f32 0x140798cc9009a 0x4f609a803703de 0x181413f83a90749))) (q (q (w 0x6241a583ff0ca6 0x69e14d881a8317 0x119c2b0843f0eed 0x233435d85f51036) (w 0x69c13f86030bf6 0x1340a681890316 0x7bc00280f31992 0x5bc09e8135006e)) (q (w 0xea440941a7929e 0x253c0b781a70dea 0x62c38841a7827a 0x1c6c09e813502de) (w 0x33244a7804d034e 0xdc0f7800501e6 0x4d40b78b7a826b 0x4d60f7894f027a)))))) (q (q (q (q (q (w 0x1e8209ec1ef0f25 0x4f43cc83a71a8e 0x4d209ec13503de 0xfc4233418b9a8e) (w 0x31468e41a7876e 0x69c45941c78e2e 0x194446681c708ce 0x7bc00285010dae)) (q (w 0x33240b7814d027a 0x3ce0c580f3125e 0x32d40d481b51885 0xb2a09ec4731b16) (w 0x2a2c65a81dd0352 0x147c01b813f1b16 0x3cc09e8a5d191e 0x62c09a803705ee))) (q (q (w 0xde17b8083129e 0x298c092859d1795 0x232041c04d03ee 0x70a046c8450b3a) (w 0x145c04187b50b26 0x20e04681c903e2 0x24b2079c4db0a2d 0x3ce28b80f3129e)) (q (w 0x24bc17b8437165d 0x7bc04180f301ea 0x3d2079c1bf0a2e 0x20c092c517006e) (w 0x20c01b892c826b 0xfa4183413d8a2e 0xc5c25a86b90ada 0x4fc28b8a6305aa)))) (q (q (q (w 0x3cc0b68083037e 0x20e28b8135027a 0x4d2018c0310a2d 0x20e0418517046a) (w 0x192079c6a10501 0x27dc032c8ad1106 0x4f611a8516826b 0x7bc5bc413f81ea)) (q (w 0x10dc12d84370a2e 0x7c428b81ef125e 0x145a09ec13f027a 0x9f209fc13d03d6) (w 0x130434b86050d42 0x96405786ad08d2 0x8f464184d3024a 0x7bc02f808d051e))) (q (q (w 0x145c49782b50062 0x49401b825a824b 0xc6404181ef027e 0x24b2092c13d0a2e) (w 0x4f428b83190566 0x147c23c4125824a 0x1f0209ec55d182e 0x1ab209fc7b50b32)) (q (w 0x96c05785430c16 0x24bc07a82f704b2 0x3aa057c51703de 0x288426985830b9a) (w 0x62e28b82f703de 0x62c4a1818901e5 0x184c30886930b66 0x8d41c382c30062))))) (q (q (q (q (w 0x298c12d8935027e 0xb6411e81ef05ee 0x2d3c49640f38a2e 0x23405780f30317) (w 0x3ce0418517024a 0x2f8a092c18b0a2d 0x23c42d988ad14c2 0x91c16186130c22)) (q (w 0x6a0c5c1890a2e 0x8d428341a78a56 0x16c30341c38a2e 0x126c2f686811366) (w 0x298c0f789350a12 0x7bc0028517046a 0x134c04682830a2e 0x13b202dc1250386))) (q (q (w 0x7ae28b806f1782 0x7ac26183710c0d 0x8d404682830106 0x24d40c481c309a6) (w 0x145c0f7812514c6 0xbdc02d813e8387 0x145c0928a630386 0x16c6a3894280b7)) (q (w 0x16e092851714c6 0x4963de859d0f69 0x70e3a1859d0e75 0xeec2348515034d) (w 0x7de119851683d7 0x193c147852d0269 0x130419184f706b6 0x17ac23e89b3098a)))) (q (q (q (w 0x154c456846b00ca 0x210c2ce885c80cb 0x203c2ce8816826b 0x9460838072848b) (w 0x96e02d81f7177d 0xb22141c0370a2d 0x35442fe88dd04a2 0x2f62142c0c5048e)) (q (w 0x150c46188b507c2 0x5a40e182850036 0xa0c09280050a2e 0xc6414782b50062) (w 0x145c0f7825b063a 0x96e02d80f30106 0x17a141caed0fe9 0x16c28b81ef04b6))) (q (q (w 0x16c0f7805e84b7 0x150c30542858a2e 0x1b45f2428d923a 0x85c1498017017a) (w 0x2f8c14082010a32 0x15b40c2852d03f6 0x91c04184b10926 0xbb2036c5170566)) (q (w 0x131426082170526 0x4d4235806506b6 0x214c3fd86f900da 0x154c02d80830ec6) (w 0x1b409a40bd811a 0x167443c86f100ca 0x16c04181f1017a 0x1484032406d811a)))))))) (q (q (q (q (q (q (q (w 0x16c0418517026a 0x3c41c34065811a 0x1b401880650962 0x23c434985b30d56) (w 0x91c16186130c22 0xa3400d8479024a 0x15d402d80f30106 0x145c12d82f705b2)) (q (w 0xacc5d54065850a 0x24bc032851703ee 0x16e02d80f500b6 0x6a032c3bb1271) (w 0xacc28b406d9186 0x2f625a85710107 0x145c05e85651699 0x2f4041856c817b))) (q (q (w 0x20c4f440bd896a 0x10fc66f88fa81e7 0x2d1a0fbcd5b0036 0x7dc467864b19be) (w 0x6d40628d5b0036 0x5b40e18031020e 0x7bc002805f098e 0x145c07a8037024a)) (q (w 0x920fbc0bd0106 0x1204135817b0382 0x24642a4818b018a 0xc6c08382d91236) (w 0x62426381f70386 0x91c0028553060a 0x49404182550036 0x2f402f80f5006e)))) (q (q (q (w 0x3c2012c51703de 0x3140da8cdb08d2 0x3cc00584030062 0x6c1238025026a) (w 0x1402f81f104aa 0x3d401b812503de 0x9605e80830a2e 0x100c48d8d7117ed)) (q (w 0x36f401881c7018a 0x1854328866102da 0x143412383c3135e 0xb640f7800500be) (w 0xbec0e18107063e 0x49404180250632 0x1cc28b80f5006e 0x2b7c29340f1817a))) (q (q (w 0x16e4162823d02da 0xda40c484890d12 0x356c09a84690936 0x1a8c60285430f12) (w 0x70c08380f10036 0xc6418f82d905f6 0x16c02f8073004a 0x3d401b812503de)) (q (w 0x9605e80830a2e 0x24bc49682350795 0x9628b805b004a 0x134497822f0681) (w 0x13202dc517004a 0x145c02d80251a66 0x20e1e5892e80b7 0xc628b83870061))))) (q (q (q (q (w 0x66466f8d5b07a1 0x1cc1078cdd0d42 0xc41c38143000a 0x7bc02f8c890ca2) (w 0x145c5318025009a 0x6c0df887a80e7 0x1cc30a89af058e 0x17c09281c304a2)) (q (w 0x7bc0418a630566 0x16c17b82fb05b2 0x89c012804d0a2e 0x1ce28b8025009a) (w 0x145c01282270099 0x20c0e8892e8107 0xbdc0398025009a 0x91205ec51700b6))) (q (q (w 0x168c0e684c506ea 0x5e414983d30d62 0xf1c062891b1aa2 0xc940188005069e) (w 0x1a4c2d986ab0a3a 0x26bc30986110d0a 0x154c16c857503de 0x4d423582470106)) (q (w 0x9402684791b36 0x2bc146801b011a 0x1cc02d80bd14c6 0x298c0e182510a2e) (w 0x145c02d82fb017a 0x24d4531805e804b 0x96012851703de 0xbdc0128a630249)))) (q (q (q (w 0x9409f851700b6 0x9628b805b05ee 0x9407a8cbb125a 0x31431540258106) (w 0x11cc49d4031804a 0x17e159822480b7 0x2c0a689f105ea 0x20e17a89f080e7)) (q (w 0x23606280150e65 0x4f2057c0150e15 0x18ac3e98127051e 0x1e343998059074e) (w 0x2bc0af840f0f92 0x8f40f1800b00e6 0x1b92039c02504a6 0x57c0ae88e9110e))) (q (q (w 0x53464580af0b2a 0x1fc672869e817b 0x2c9a078c4af0102 0x360c45d40f3844e) (w 0x5543e385950226 0x2140b0815701e2 0x53412b80bd01e6 0x52c16789ac810b)) (q (w 0x19e2078c14d01a6 0x14b42228bb7059a 0x1fa43fc880909e2 0x3e00783390862) (w 0x95c00785951175 0x3c2ca86c2801f 0x3cc04284af01e2 0x5340398257017a)))))) (q (q (q (q (q (w 0x1ce65d8bbe801f 0x2be464c820500fa 0x260a042c14d0232 0x34c61f814b0226) (w 0x12bc30e8657034a 0x5342ca808507c6 0x2160a68c87001e 0x2a2410c822d1911)) (q (w 0x8c465d40bd829a 0x1f2437283a7024e 0x2f4057815f02ba 0x272042c00f010a) (w 0x198454c8a47007e 0x1b5c08988f50c82 0x1f14397837111de 0x1f243e687510fba))) (q (q (w 0x2bc0af840f02a6 0x2c15c81e30b9e 0x2a2402f403f804a 0x3c042803f0016) (w 0x136c12f8bbe801f 0x119413c403f829a 0x8644a583010a1e 0x2c007814d007e)) (q (w 0x11a4492405f804a 0x134c09d81271172 0x11141b882bf0e66 0x1f343ee86b3099a) (w 0x57c20781c90f92 0x17c2e780af0f2a 0x3c0f1804d0016 0x42c514405f804a)))) (q (q (q (w 0xe7c5238cbf0746 0x1b5c47a86410cc2 0x1114400837111de 0x1f343a887d10fba) (w 0x1e540af840f0f92 0x940f185cf015e 0x8641808d7c810b 0x21402f814d007e)) (q (w 0x3546aa403f801e 0x27601f805f010b 0x1be429684d31225 0xb841d681630776) (w 0x1bfc0cd8801057e 0x17142d785bd0dc6 0x3c02f830502c2 0x30e42d740bd804a))) (q (q (w 0x2c9c1178bbe81e3 0x17c0a680bd01e2 0x8b459340bd807e 0x111415f87d681e3) (w 0x1ea43e487cd1976 0x15c2079c7d50fba 0x4c30e848f004e 0x52c067802b07c6)) (q (w 0xc2411e82c70202 0x16e413f8281051e 0x534477858d0b66 0x2002013c025030a) (w 0x1114690823d03d6 0x1eec3d787b30502 0x9c2d986930f86 0x6fc07988ef0daa))))) (q (q (q (q (w 0x15f4107820d030a 0x3c0a6803f01e2 0x17c05e807d013a 0x8a405e4027804a) (w 0x11a41f1402b80be 0x1cac11e830d1a42 0x1e2c3cb87931846 0x9c0ac879f0f4e)) (q (w 0x1f410681bf01e6 0x3c401586d50d26 0x53402f803f017a 0x9e012809d001e) (w 0x2ec0a5805103bd 0x1f4015820d004e 0x534007805f017a 0x9e01285e8801f))) (q (q (w 0x9422484dd0c7d 0x202c06287108057 0x222c139403f8016 0x149400d40518d4e) (w 0x276291801a80bf 0x6a05ec5270035 0x14342a640f188e6 0x3d645d801a81e7)) (q (w 0x6a092c50d08f1 0x9418a41358a3e 0x4fe012830e827b 0x119a0bdc50d04b9) (w 0x150c00d418b804a 0x70601285608337 0x157a0e1c0250ac5 0x942bf41c9804a)))) (q (q (q (w 0x7de01284fe839b 0x6a0fdc0250af5 0x151400d420184a6 0x89612b801a842f) (w 0x11da113c0250621 0x14344d3422d8a1a 0x9460128972848b 0x18aa129c025141d)) (q (w 0x27d400d4255804a 0x96e0128a5284af 0x6a12ec0251465 0x9444a426b911a) (w 0x9e6012889684e7 0x23ba142c0250b19 0x94337428d804a 0xa4e01286d68523))) (q (q (w 0x200215ac0250da9 0x2ae400d42bf804a 0xb2e0128a3e858b 0x25f2166ca7b0035) (w 0x143458e42cf804a 0xba61bc801a85ab 0x1b3a176c50d14f9 0x2e5c00d42f5804a)) (q (w 0xc060128b9285ef 0x2bea182c02511e5 0x941ee43078a1a 0xc3e0128bcc8617) (w 0x2cc2188cba90035 0x348c00d4315804a 0xc66617801a862f 0x6a19cc6bd0035))))))) (q (q (q (q (q (q (w 0x34e400d43419a56 0xd5e589801a869f 0x6a1adcd250035 0x14342a5436394ea) (w 0xde62868d4c86e7 0x6a1c7c0250c7d 0x356c00d439b9afe 0xe965de801a8743)) (q (w 0x29fa1dbc50d0c79 0x946a943c7804a 0xf7645a801a87a7 0x6a1f0c3e30035) (w 0x330c00d43e39b3a 0xfc60128cc087d7 0x2cba1fdc0251121 0x3ac00d44158a1a))) (q (q (w 0x67e012819e81d7 0x6a077c50d01dd 0x344400d42a38546 0x107601288a28833) (w 0x93220fc50d0c1d 0x14341e8424d8a1a 0x10be01284de87a3 0x6a219c02511b1)) (q (w 0x1a6400d4115822a 0x11260128a10886f 0x6a22fc57d0035 0x9445444658d0e) (w 0x11b64fc801a88cf 0xd9a239c0251561 0x300c00d4367804a 0x11e6356801a88ef)))) (q (q (q (w 0xe02218c4310035 0x943f84381804a 0x1226621801a8903 0x4ea02cc02500b1) (w 0x2d0400d413b804a 0x124e01284cc891f 0x18ea1e4c50d0791 0x345400d44a7804a)) (q (w 0x876286821c8957 0x6a259c51b0035 0x940e544c18a7a 0x112c00d41cb8a1a) (w 0x942f0444b804a 0x131601287ac8987 0x6a266c025121d 0x942e844dd90d6))) (q (q (w 0x13b63c4801a89bf 0x33227bc8bd0035 0x9456040cd804a 0x1406012865889ff) (w 0x1ec2283c0250d19 0x6a28ac0250a1a 0x2e6c00d445b88b6 0x146628688228a2f)) (q (w 0x6a0ffc02503fd 0x9429c451b9246 0x2a6054801a8a3f 0xcd204cc0990035) (w 0x14340e34025804a 0x16e02d801a838f 0x142007c00f0035 0x10843e7401b8a1a))))) (q (q (q (q (w 0xd2c63182b480a3 0x112a19ac80f1042 0x23743da811f059e 0x20c414889051242) (w 0x16cc14642cf909a 0x127e24f884a8897 0x1262286c29704a9 0xa5c27f452193aa)) (q (w 0x149622582808a47 0x26b2293c6c90ea9 0x30ea295c07f03ae 0xf8229cc1d7024a) (w 0x2d7a29ec25919c2 0x20f22a1c2b508d6 0x187a2a2c831081a 0x240c5a4454984e6))) (q (q (w 0x129e223840d094e 0x152e4258dbd0e8d 0x1104110c3b30441 0x155e21f82528a9b) (w 0x15322adc15f0029 0x11cc27f825305b6 0x1536083846685b7 0x1e5a2aec1530b21)) (q (w 0x1e322afc72b088e 0x94c3c58159006e 0x100c2af87970a9a 0x157e3cc80050e56) (w 0x1e343708233164d 0x1c1c0a6815902ae 0x100c3cc855d0b22 0x15762af87a70e56)))) (q (q (q (w 0x114409084670f2d 0x1b1c39584030b22 0x142af87a704e6 0x4863cc855d0f4a) (w 0x2d1c228c8f50519 0xa3c4d482788abb 0xc6e20182fb0636 0x88431a82610625)) (q (w 0x98431a42218766 0x98629885330512 0x97e0af825f0f19 0x5ce0cc822902e5) (w 0xa2639581530f31 0x1cac17d850f170d 0x5740a9878d0dc2 0x1c1c3cc814d02be))) (q (q (w 0x1b840ab87988627 0x1e621d9c31319e2 0xecc3c6450f82b2 0x1a43c643b38a1e) (w 0x1cac3cc831302c2 0x34c467540698766 0xc4e03e814b0452 0x2c189888716d5)) (q (w 0x1e32189c14d0076 0xc4c395850f19e2 0xc4c14487068627 0xbec1198bc08513) (w 0x1e340af87988767 0xa2418987070766 0xa2403486e08513 0x55c67886e080d3)))))) (q (q (q (q (q (w 0x1cac3cc81530e0e 0xa24287878c8513 0x53464342898e56 0x8a44ab88f88627) (w 0xc3401d8887135a 0x1e340b086e100fa 0x5343cc800b0626 0x8f405e43138512)) (q (w 0x2d7423081cc8767 0x107413c86c70942 0x1e9c3c7874d04e6 0xa3c16c87a51992) (w 0x8cc12f89f1063e 0x1e340a6815d0dc2 0xc4c383879902be 0x1e8212fc0690512))) (q (q (w 0x8cc18f825f12ba 0x1e340a6815d0dc2 0xc4c383879902be 0xa2617084fe84bf) (w 0x17b4189c6850569 0x143e47e87da8943 0x1ea439681590f69 0x15861e184c48abf)) (q (w 0x20c22b1c9070ec1 0x10342cb457b8d22 0x15fe1b28bd28afb 0x160e0a688d3015d) (w 0x9542ae82470f65 0x354420787b48b17 0xa143028b910b16 0x7bc01b8069018a)))) (q (q (q (w 0x15722c6c1e30b06 0x16466a888d501ca 0x164e341815f1a35 0x9c4046844b0b21) (w 0x2c44407427183c6 0x100421c84350212 0x21043ae86510cc2 0x102441883c30526)) (q (w 0x78c2c1840f0826 0x11442c9444b887e 0x112e2c685830896 0xafc09382ed0fa9) (w 0xd0c2e487c9074e 0x17243e383c3024f 0x2e5409f42ed82be 0x1aac28e8243057a))) (q (q (w 0x9cc14680630c3e 0x1345e881cb08d2 0xe24087814b00fa 0x20c43ae843f11d6) (w 0x52a0e5c7eb1082 0xb540e580750222 0xbd415f88430b9e 0x1f3c1e1815b101e)) (q (w 0x30c07182ed1062 0x97c22580bb01c2 0x160c0a6879504e2 0x10fc22a845703c6) (w 0x23428640e38b1a 0x1e403a846300d2 0x56c2b9823d0226 0x188c15f884482b7))))) (q (q (q (q (w 0x5ea0e5c7ed1776 0x52c05381cb01b6 0x156c3f6880f02b6 0xbe40898573029a) (w 0x38c2c6875b0786 0x29e0f1843f0b06 0x29c3e381270f9d 0x160c2c6875b0786)) (q (w 0x115c22a843f03c6 0x36e0af869a814f 0x2bc06d8d0f0f9d 0x23ea071c0a701b7) (w 0x41c062865b01ca 0x49e062858a81cb 0x3544119828f1755 0x1cb45a386530c0a))) (q (q (w 0x78c01b82eb018a 0x7bc03481530e72 0x20c20adc0e3014e 0x78c01b87b501ca) (w 0x38c0f78069087e 0x1a6053815b0e76 0xdc384854d0e29 0x10fc034870103c6)) (q (w 0x1cea034c0e3014e 0x8643788717029e 0x1cfa034c0a700d2 0x29e42187d302b2) (w 0x7da071c00b015d 0x167c10d86250b6a 0x53e29683b281cb 0x1e64201825f0be5)))) (q (q (q (w 0x2cdc1df845282b7 0x1e3c3cd879d1162 0x1e8457081250ab2 0x47c20183a70746) (w 0x2c941c187990242 0x1e4c3d38791000a 0x100c12f825302b6 0x47e14688f50f32)) (q (w 0x16220adc3c306a1 0x10fc3cc8b67048a 0x92c08482c88397 0x16fc0c180cb038a) (w 0xd643cf805d0c66 0x15745a48ae1003e 0xa7c11080050f42 0x1e3c3a6879b0542))) (q (q (w 0x23d422184410f22 0x187c14888dd051a 0x72c3c587a504e6 0x94c08f86cb0f4e) (w 0x1e5c12f84030f32 0xd7c130401f8f1a 0x1e3400f841d04f2 0x110c3c7874d0f36)) (q (w 0x1e9c0e5878b0f4a 0x1e64129811f0d96 0x7e3cb825f0806 0x48400f81690635) (w 0x47c3d28253087e 0x1e5c3cc86cb0f4e 0x1e9a00fc25f0806 0x1b2c3d0843f16a6))))))))) (q (q (q (q (q (q (q (q (w 0x1e5c3c983a704a6 0x97c3cc801f0852 0x15cc3d7401f8806 0x9ea065c23d048e) (w 0xe0418481bf1762 0x237414685b3135e 0x5ea08fc2470522 0x48616981370146)) (q (w 0x1fc04084af11d5 0x1f466e857082f7 0xb3c39d41c58016 0x23d40e387988397) (w 0x7bc002828d099a 0x5b40b4816f029a 0x100c6b88cc882d3 0x94a0b4c16d02d2))) (q (q (w 0x321c005416f9992 0x20f414d8a0c83ef 0x886062855d107e 0x14bc50682750989) (w 0x1c9439183c30aba 0x1e62121c7070e2a 0x97c3cb80d781ae 0x1466482430442)) (q (w 0x1e643c087a68487 0x90a122c25f0f2e 0x5a40f781f706f2 0x986223854c8497) (w 0x1c0438b87150e12 0x6c457441f783ee 0x140fb82fb098e 0x92c01b816903de)))) (q (q (q (w 0x71c10c84cc83ef 0x8d40da8cdf16de 0x23d418f84c703da 0x71e0f78005051a) (w 0x3542093c12716dd 0x8663cc87b5018a 0x49c6c5812b0249 0x71c1478219081e)) (q (w 0x37c125803702d2 0x1414685b303ee 0x17fc3de412783de 0x1ed4384800b074e) (w 0x2834486412b8f5e 0x5a62ae825308ce 0x189c03b830d0025 0x1b14287821300fa))) (q (q (w 0x285a03bc8050d7e 0x354421a80c70192 0x187c1e185fb11ae 0x1d1c434807710ae) (w 0x24043b382470a4e 0x5a4206840b080a 0xf0c15f800b024e 0x1dc68287da80ef)) (q (w 0xb846a14077824e 0x49c03b87cf1096 0x5a6355828c80ef 0x1da0e3c4690326) (w 0x6414782ab056e 0x2d24567843480ef 0x248408480c90a62 0x119c12a84c511ea))))) (q (q (q (q (w 0x91c1e1828d0522 0x1e9c22280768213 0x362a03bc2ab0f32 0xa34355819308d2) (w 0x16f203bc01900ee 0x2ec080814d113e 0x1f3412a83c709fe 0x1f3441f824705c2)) (q (w 0x49c03b87971062 0x1de155800b051e 0x206a0fbc8cb1255 0x222c17081f7056e) (w 0x203c3e48793103a 0x49c1558077101a 0xa2439240778032 0x49c03b80af0e16))) (q (q (w 0x334a03bc12b051e 0x1c5c2398213144a 0x4ae14780af0e16 0x1c63c880711279) (w 0x4ae09382b70255 0x2eb465684c906e5 0x280c49441f79b16 0x125c04081490026)) (q (w 0x594197820f00a6 0x362c0d581b9036e 0x49c0fb800b05fa 0x1442029c1b10016) (w 0x332439181f78aae 0x14c057870b0e2e 0x1dc14781270256 0x1c4415b80528257)))) (q (q (q (w 0x492029c0770256 0x6c46c58bad03aa 0x1c7a095c00b00ef 0x1dc382889916ae) (w 0x2bc385828f0362 0x14e09380530256 0x1b2c201860d1991 0x1c5c39283a70e3e)) (q (w 0x12c466f40778e2a 0x86625885708257 0x15942c783c919a5 0x1c4438b82190206) (w 0x10545d782f2846b 0xbc09284c90c46 0x3ce1b980f3067e 0x1c742d684e70cc9))) (q (q (w 0x19cc1b883c10c52 0xfec0c584330176 0x12b4669424b8786 0x92c21f858901e6) (w 0x1c5c11a8cc906e6 0x1dc38987150e1e 0x14c09380af0e22 0x2b3c2d6825081e7)) (q (w 0x19b41a683c11112 0x10cc25380bb012e 0x1c8c217825d0316 0x1c6438180af1992) (w 0x1c5c22387130786 0x19a429685ba846b 0x12c40c5856d0b1e 0x111c11a812b0432)))))) (q (q (q (q (q (w 0x1dc07982f90e02 0x1c4438a87130786 0x14c09380af0e2e 0x3ce08d830680ef) (w 0x49208dc5ff0015 0x20449d81a51156 0x82c0a189848257 0x66400581d51156)) (q (w 0x46406782d70146 0x2c0ea8c9b0cae 0x46409288c68233 0x2c15880f30256) (w 0xe0208cc05300ee 0x6140df828115de 0x1f412385df1a6e 0x317c095c28d0b66))) (q (q (w 0x4643d9883102d6 0x14c00582b10f2e 0x20344188c7501be 0x1ebc06687348433) (w 0x18345df42358f92 0x11fa125c0df00a6 0x100c206824b0a96 0xf0c14884cd1242)) (q (w 0x37c08c80190432 0x1cea125c165029a 0x9c63e787b5019a 0xb1c12382df0f19) (w 0x36f433185b90592 0x2f6a14fcc55020e 0x1cb4395874715b6 0x1aac201840d053e)))) (q (q (q (w 0x9c414684cd046a 0x14c00582b1037e 0x6410c83c3024e 0x5940a680df0232) (w 0xb7c0c8830e846b 0x1e64378873b0af6 0x84c12587cf0f6a 0x50c0b28235041a)) (q (w 0x2c1588119024e 0x13120c8c0df00a6 0x71c3cc42358a5a 0x4643da80190432) (w 0x37c029800b0562 0x14920e3c00b10de 0x30ea125c14b0176 0x20403f82070cae))) (q (q (w 0x641308d06840f 0x71c10c80df0232 0x81c059898484c3 0x315a103c00b0292) (w 0x6140d2824b0222 0x9841038211061a 0x37c029800b048e 0xac45bd81c70322)) (q (w 0x71c06f80530016 0x37c08c81c7184e 0x24f429c8012838f 0x37c08c8c50840f) (w 0x2d246c0851c8497 0xb242dc86530d5e 0xf0c201801f048e 0x284646820684c3))))) (q (q (q (q (w 0x52c080826101f6 0x46400c80530562 0x80c0df821901be 0x81a102c00b040a) (w 0x92c10280cf01a6 0x64400581c70406 0x34c0cc8206838f 0x3f2067c00b019e)) (q (w 0x7142b881910376 0x31f20ccc0df00a6 0x4c0598271081a 0x3f40dd82831a26) (w 0x120c0c881c701f6 0x864029800b024e 0x6fc06f81190032 0x3f2101c0cf0332))) (q (q (w 0x83c0e3816b006a 0x14c0058081034a 0x1d24476420581be 0x15c050811d16d6) (w 0x1f451c80fb0202 0x81e0df800b02d6 0x92e0aa84cd04e1 0x6ec14180130166)) (q (w 0x80c07d80fd1a26 0x2c2418191038e 0x37c08c812700a6 0x33c10281bf0432) (w 0x16cc4d180708407 0x2dac308801311da 0x3ec02b80a1023a 0x5ac03e8a39040e)))) (q (q (q (w 0x49c0cc82050406 0x14c00582b10232 0x23b2038c0cf01be 0xa9412e40a18702) (w 0x43c13883810abe 0xf0c08080570142 0x6ec24b4057837e 0xc34059820901ee)) (q (w 0x28e2050c00b02ca 0x6fc125411d80fa 0x100c00f8057023a 0xac400c821900e2) (w 0x49c06f811900a6 0x195a0ccc00b019e 0x30f40cc8d130142 0x6440e3814b0412))) (q (q (w 0x49c5018057023a 0x33c10c81190032 0xac4038801f0806 0x15e06f80530016) (w 0x83c038c229038d 0x2c02b8081034a 0x15c038820c80af 0x71c5d640718016)) (q (w 0x2c02b807100fa 0x1c6666880e80af 0x20c2050cb57177d 0x143cc80c50aba) (w 0x2ec1b340cf8e2e 0x33c03782850aba 0x20c43e7880f0de2 0x18e40ad406f894a))))))) (q (q (q (q (q (q (w 0xebc22080ef0a32 0x194435583a9076a 0x33e368828d04a6 0x1bac5a4839906cd) (w 0x157406786510176 0x1acc24186d1050a 0x3be03784a518ee 0x1e5c3e68a010e29)) (q (w 0x1b6c53986e08297 0xf0c36880cf0ca2 0x120c03780ef0296 0x6c4306406f894a) (w 0x328403784031992 0x49c02b81f10476 0x2efa037c0a10426 0x284037804d0456))) (q (q (w 0xe9c028406f82e6 0x40c046803f021a 0x2f6c234852d0096 0xa3c46a83c30326) (w 0x91c026828d0d56 0x1bc2e9800516de 0x432028c12700ae 0x95404687331132)) (q (w 0x1ccc2cf810c8143 0xb64234804b011a 0x235402883c30326 0x1aac2e982470142) (w 0x1341428629051a 0x14093806f16de 0x29cc3e7404b80ae 0x235414b80518786)))) (q (q (q (w 0x14602887cc819f 0xb64080843f0241 0x17bc21a814d01b6 0x1cdc50b8a8f004e) (w 0x157403884130812 0x18a436886610786 0x954124817d050a 0x16cc062827f030e)) (q (w 0x175c0028b6f051a 0x12c03b80cf00a2 0x1944355851916de 0x1402b86d1051a) (w 0x12e093806f009a 0x146418842d0295 0x337c20081ab0e95 0x15743288071081e))) (q (q (w 0x14400283c30da2 0x1462548005018a 0x305c1e182470469 0x14c08c87150e12) (w 0x49c002805700a2 0x192412240518096 0x12c0288707003e 0x7ca00fc00500ae)) (q (w 0x1e643d2804b8aae 0x29ca028c78d04be 0x222441884eb0a26 0xa342ae82550ca2) (w 0x1440628cc90da2 0x1c8c10a810880a3 0x1c0c38c87070e12 0x2bc38587110e2a))))) (q (q (q (q (w 0x16b466480050232 0x15c093801f0486 0x33242d6824300a2 0x15c0938005003e) (w 0x206c0af804a803f 0x494522404b901e 0x14623982130796 0x126c4cf81250921)) (q (w 0x212c13c841d0a5a 0x2b3a03bc05102be 0x10d43ae884b04a2 0x1dc21f806904a6) (w 0x2d2406180bf068a 0xa3444483c30aba 0x20c42e4805080ef 0x7cc43e405180ee))) (q (q (w 0x9c4ce827880ef 0x1dc0af88471096 0x211a013c2850c52 0x10fc03482531132) (w 0x19843288051004e 0xd9a013c04b0da2 0xd1c1cc8633172a 0x29541cf84410176)) (q (w 0x200c2ae8b4902be 0xa7441e884b0ece 0x146402580270542 0xa3414286510d56) (w 0x212a013ccc90da2 0x226444940518bf2 0x7e4426815f04e6 0x1de14688890542)))) (q (q (q (w 0x1dc425805114a9 0x2e2013ccc9004e 0x20b41d3882904e6 0x9c41081e31016) (w 0x36420f40279992 0x15c01382ad033a 0x9e093801f0d66 0x9c0298119083d)) (q (w 0x7e037801f009a 0x4fa013c7ab0525 0x103427e40518a92 0x121443b40538532) (w 0xff41dd806c80af 0xa4c12a8651047a 0x3241ff406f818a 0x112421d8c85072a))) (q (q (w 0x198432884610746 0x37041ce40778526 0xa4c09d8641037e 0x2e619383230642) (w 0x134c1f78a8d1005 0x26cc1ce8495010e 0xc8414982910c82 0x351c3e284bb0646)) (q (w 0x2e410982310dce 0x1fac500870c8173 0x19041ce81f50016 0xc8c19086d10276) (w 0x2e402687c5064e 0x122205cc7df1a8e 0x2e43fb84ad104e 0x11440140b9803e)))))) (q (q (q (q (q (w 0x11441fc87eb081a 0x33e3f18321064a 0x1dc40c483130919 0x1fcc1938321019e) (w 0xe9c3f540b98172 0xc8c50a87ea819f 0xc8449b40ef864a 0x33c3ef4103864a)) (q (w 0x147205cc0b90ff6 0x11441fc40cf82d2 0x1c32084c3250642 0x1e3c201840f14b2) (w 0xbdc17441198172 0x200c0cd81188243 0x1b4432881710206 0x1f8c07788070fd6))) (q (q (w 0x1d4c3f783330642 0x7bc19880030002 0x63f380b90f1e 0x41928327019d) (w 0x1c3406a81fd047a 0x424206840f1006 0x1fac3f180b90f1e 0x70429987588003)) (q (w 0x332452a40038386 0x10fc2ad816e8173 0x332411081e2819f 0x1f6c0f787a502de) (w 0x33e21f8723019e 0x157450682751311 0x88438a87250786 0x38450687dc81df)))) (q (q (q (w 0x7bc05785930172 0x25dc06780ef04be 0xa4403481e30ca2 0x10fc66482530526) (w 0x2e627a85d680d3 0xc12067c4b10911 0x1e5c4b080c51316 0x1eca070c7150f9a)) (q (w 0x14241098341160e 0x38415683a1107e 0x2d3c3e684b5103e 0x2c3bc80b91072) (w 0x15fc10b885081c3 0x14242bc874f0352 0x2e441c80e1096a 0x11605c8839008a))) (q (q (w 0x2e601d807d0121 0x151c41885bd0452 0x386022814d1916 0x8cc377815d1061) (w 0x1c542a382b3063e 0x1140a680e10016 0x136c06e831e808b 0x1b4206ec14d0566)) (q (w 0x3141dd83fd0ca2 0x130407a825f0162 0x2c60f1814d10ca 0x614478897b0b9d) (w 0x76c0de82b5099e 0x2f418885670f2a 0x2c405280a3025e 0x2bc06d84f308b2))))) (q (q (q (q (w 0x1ac04983690806 0x4c1bd81470292 0xf4048807900ea 0x2524252814d19de) (w 0x97a01ec0dd10a2 0xe8414782ad00de 0x100c05781e3007a 0xf606e885106d2)) (q (w 0x1be3bd815f0edd 0x1bc42883370079 0xcd201ec0dd015e 0x6bc4218bf517ee) (w 0x1d624d85690962 0xa3c156803104bd 0x1d60f180750ada 0x9543e9828f0091))) (q (q (w 0x1f24399825f00b2 0x8f403a815f0d66 0xf7c1f4802d017a 0x100c01e833b07ce) (w 0x1bc25280db03c6 0xce201ec0dd015e 0x1f4c26f84b11b66 0x1b4402c8445119a)) (q (w 0x1ccc3ee840f001e 0x78c3e786b30f92 0x321425f4049815e 0x7ac2e78b57022e) (w 0xffc01380cf0826 0x1d2c11e8bf7030e 0x6ac12f825504fe 0x78c2b88b3d051e)))) (q (q (q (w 0x203c420875d015e 0x194427680490ab6 0x16cc14889b30da2 0x30541a14075851a) (w 0x2963f684b90376 0x2cf403a808d04bd 0x36c0f1814d014a 0x156c5038217094a)) (q (w 0x11401e84ed0092 0xf606e80af00de 0xffc294855b116d 0x97c06286d10ca2) (w 0xb419b857f17ea 0x33bc10b845910a2 0x15c466f856d0742 0xf40d481b1036a))) (q (q (w 0x78c06d84a5015e 0x1f4652402d81ba 0x3740a684a50452 0x5ec107402d805a) (w 0x3fc07e809f0016 0x226c2b881bb036a 0xb415b814d0bba 0x53405c800a807b)) (q (w 0x5843744049805a 0xaa2037c7ed0f8e 0x2c0a6817b0292 0x4c0eb853c80eb) (w 0x26b418681970836 0xe44099408d841e 0x1a9204fc2ff10ca 0x27c48a800f801e)))))))) (q (q (q (q (q (q (w 0xe841058509037e 0x1d405981bb035a 0x604046817b028e 0x1240aa806f0686) (w 0x2c6458427056e 0xb401e8425029a 0xd4c10f80128093 0x6fc00783e30a56)) (q (w 0x1d41d08211061a 0x6cc0da815500de 0x1240d4822b0452 0xf4213800b1916) (w 0x3e0a6802d056e 0x2efa016c1470a35 0x2c115803d8452 0x1f40b580908093))) (q (q (w 0x124039803b8076 0x45409c40498016 0x1be16c87ed109a 0x6541438201082d) (w 0x6743db849680e7 0x2efa03ac4b1055a 0x2965a782b303da 0x2c615186a90741)) (q (w 0x10ac1f3874f1501 0x10c42768cef0afe 0x12405881ab0336 0x2e617b84768163) (w 0x13b405c80b10c39 0x13fc050878c8163 0x312400282cd0143 0x294007828f055a)))) (q (q (q (w 0x33bc0cd843115c2 0x27ec264833f0092 0xf7416c80b90162 0xf7c036823d07ce) (w 0x365c3c640cf89da 0xa5c31040dd8fa6 0x276c06e8ac90e3e 0x126c00280a1051a)) (q (w 0x217402c88168143 0x1acc00c80bb01ca 0xb34050839b0516 0xe8420c849b0416) (w 0x132416c823d019e 0x27ec1ee806d09a6 0x3c19f83e707be 0x2e42348403014a))) (q (q (w 0x2c4570851708ca 0x66c218804919de 0x258c64f40a189da 0x43413f86010d0a) (w 0x33e42e866b0f42 0x9f41dd823d00d9 0x1b647b85fb07fa 0x31438d8963007d)) (q (w 0x21fc0f8800500da 0xfc5b48798807f 0x33c604833d0c3e 0x176a01fc00508d2) (w 0x24c139861f044e 0xb6417e8131025a 0x312c26485870b0a 0xab401f804d1892))))) (q (q (q (q (w 0xda41b583a1051e 0x145c23280a10856 0x2e405884bb15c2 0x66c2018cef0862) (w 0x294024800f09da 0x1b60188716807f 0x1b40b380310e49 0xf7c05e823d01ae)) (q (w 0x12430e857f0856 0x4840d5828f000a 0x100c13986690ace 0xc6022800f007e) (w 0xd841368d3d10e1 0x110407480e70e9e 0x3143b5813d0886 0x213439287dd0316))) (q (q (w 0x24e000876910b2 0x210c0628059101d 0x24c0b380a18e2e 0x14024800f008a) (w 0x24e14780a5007e 0x24c3cc81670f4d 0x171c33480310a2e 0x159c21882730c3e)) (q (w 0x100c01f800f008a 0x35a018c04919de 0x100c36540938806 0x132058c045001e) (w 0x211c05cc6451132 0x85c2158c0106ca 0x12c428b856d09e2 0x1c5c3e782970142)))) (q (q (q (w 0x33bc20180b10fda 0xfc05280310126 0x14022800f0092 0xd9405c88708143) (w 0x13c410b842b1802 0x33bc25885170ada 0x1f7439282971012 0x29401880930142)) (q (w 0x1140078049007e 0x2c602c881c8063 0x1c94062803110c6 0x11400280930142) (w 0x100c01f8049001e 0x21c44b68d008063 0xfc426881d074e 0xfac393861c8127))) (q (q (w 0x1082050c0a90402 0xb1405040b98d96 0x2460488bbe8143 0x6a40a481411292) (w 0xdac15682871142 0x2e605c86b2817b 0x2e4026803d00e5 0x2f409a84030fca)) (q (w 0xab405082170856 0x24c0248cef00ea 0x3c052803f0062 0x14043da403d808a) (w 0x4dc4a582ef0e62 0x134c0a281410d66 0x142460082130726 0x10ac22c80b7007a)))))) (q (w 0x3c2b6852d042e 0xbfc16280930806 0x12467780750142 0x29401f8031055a) (w 0x7b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,62476170258213150600719049684406337570),(2,1491030),(5,1425561),(7,16711041057),(10,83567246057496),(12,1523798),(13,5111781274953955726828090622935072),(15,1892467),(16,127242025229758921382625287),(17,2292159902540304564310505339240477),(18,3800466176182080249878),(19,47834259308566),(20,864776896872423488),(21,563013732679770189),(22,581890458266250530844067283058),(23,127558852821192),(24,136903761772658),(27,16980123835),(28,106114617417881),(29,96768768549009),(30,136904768692338),(31,16980582514),(33,1139543209359646895),(34,16711041114),(36,2039961),(37,76473708072050456437202969),(38,1425454),(40,35738154893360),(41,36574175444400187866800160),(42,129207784399023),(43,138555109113945),(44,463919145969901590),(45,1058472917770231922),(46,117269494288334069109948482),(47,134155586650226),(48,15503646873),(49,122407096840672632358789126),(50,1932160244524965910),(52,1117014213824241761),(54,5608242591804445614130),(55,623979815139043647926636904509),(56,10201276494),(59,16617317566374689351388726445239181338),(61,6494042131851751071879),(65,106115422748829),(66,12282355865),(70,480375747861562142490792935538),(72,1080960678330744968),(73,16711123058),(76,1058472917166243954),(78,134155586912370),(79,623983744332474390100988608660),(80,1035930730981941362),(82,2040001),(83,1035933477881298977),(84,124257364795506),(86,123314123386405015691821122),(87,105563317084184),(88,9297717516134163079190),(90,132504104468633),(92,41875550120954923285641106521829269536),(96,16980517099),(101,9334759629665683824691),(102,409863304178384925),(108,1121499123901980838),(109,105563586494497),(113,105564793479192),(117,1099002566376079474),(118,16107708569),(120,129208120270962),(121,842273197621600371),(130,9150404801458388541468),(139,1135039063197065312),(141,16175128729),(142,788214607454060689),(143,433321934859523318918655778842),(145,1139531664554434669),(147,15503728755),(148,109411734719758510718410799),(149,72844237712862868809408567),(158,1441187618644951072),(167,115456573587507),(170,105563586428961),(177,563009333223759931),(184,465522895143708307142464802077541291606022),(185,15503581329),(186,103367622153040725921095702),(187,9298275989426595807264),(192,1121502972125511855),(193,1819509228529090594),(199,1324087980348203014),(201,111829881506892948957519927),(207,106394770402076797124223008),(208,103371643597288141908271126),(209,1040432131183337642),(211,124258908258418),(226,1121515066820337809),(228,1693419988130267192),(229,138550948626528),(230,1711436585126035516),(231,163425616307353245215308726278),(232,1085496165540429999),(241,704545),(242,277330306792439746886575341625),(247,1581239),(249,76472675203001115532853273),(251,76469022639588679740751904),(253,1711436585663037500),(255,1010189298781438891347935494169),(256,102816619585650),(266,76469022621574281231269920),(270,13651644583309428244530),(272,76171476738744539442241561),(274,102816350888050),(275,1441187618913452064),(278,15436898419),(287,131951596675161),(294,837770698043023475),(295,1134990677303369817),(296,13872496542212319518776),(297,53332488683552),(298,30790016974870),(299,842273746773524594),(301,544983387359035417),(303,12214255649),(308,16175136913),(309,1058473471284658290),(313,413),(315,1035911484024758359),(316,66528238829624),(322,432),(324,562985691509096480),(326,420),(328,416),(329,428),(330,139100771664029),(339,12618009843414642122777),(346,424),(349,126451421331553),(351,481935743771099215),(357,32438948806682),(360,1080947480969617497),(365,153824247165830560174021884986314386063392),(369,128653061865561),(370,1499200),(371,837753100084912186),(372,134155586928754),(378,4243215057748501389391),(384,11806208973589042167833),(385,105563585888289),(389,62476231120297846563851675032787419202),(390,86321931640974),(393,359),(394,63779392733266),(395,9298276030114566692978),(396,1135043460707270770),(410,57181517643814),(412,1058473471284674674),(423,846779546565165170),(426,13577348635934797389872),(427,842274297670320242),(429,76171477274727327435513970),(433,138555109695602),(443,72539681625894416395173932),(447,199018786078797),(448,517946396431958042),(451,12953452697),(453,129207784546474),(454,129207784546445),(455,68727262249052),(466,8338874179505261527154),(470,563013731606028348),(475,579425458482892567591250247694),(483,32989308665882),(485,139104396075184),(486,14228807826),(487,4612122915974116999197),(488,103371643597288691664085014),(489,43435675926542),(492,13872496542763753201720),(496,124256760512626),(498,7859263322892843270280),(504,206716307021912),(523,1053944579668443311),(526,66527433523256),(528,76171181910599330202771488),(537,29319845736440270149992480),(539,846779546564911218),(550,103371643597287042329468950),(551,1035913683047768091),(552,343),(553,2515266406971510306941989988876316),(557,1058448729051619442),(559,107214867447922),(563,517964540790104090),(566,842273747041992818),(567,194621209362531),(568,194621209395299),(569,35737886392352),(570,68613440138143526198296711),(572,1139547610090717298),(575,136351924822074),(576,11806208973589243494429),(578,138546787590233),(581,136355548889177),(583,846779546565034098),(585,486447589735653418),(591,136347495669789),(592,3837386685927263756335),(593,132503433502859),(594,105563317993505),(597,134155587002482),(601,6899906522572792053874),(603,12953551005),(608,102816619348082),(609,9297861653862831292448),(611,139101174431901),(614,702640713217277984),(616,129205704024239),(618,563013732679901244),(620,2535548813854562320350264173240354),(622,76471716269595242729095282),(624,203417369329699),(625,1121528812058198169),(626,9298023757610289201184),(629,13873068541700488462426),(631,1116998272918601785),(635,8633923006042635354226),(636,132503433502890),(638,36574175444400737622622240),(639,35738154893344),(641,129205167054990),(643,544999332492271641),(648,76472675203001665288863776),(650,63779392569394),(652,24831221861),(653,581890458266250536891381235826),(655,170161290326085189071339066581334964437026),(656,93700274433818186048004118),(657,292766964819165209),(660,126456722677824),(661,15772016779),(666,136905372663991),(667,4612208489316584267835),(669,109412029908202684592807978),(671,13724936101522781667380),(672,13724936103172250435636),(673,517973337956999210),(674,136345482371159),(675,105563317551137),(679,17115838850115866865028371556230905866),(686,517963990832963606),(688,522480784801194034),(689,792356585627846976845457915936),(697,139100771729565),(700,16712081624),(701,85768349900827),(702,4464621029226963460152),(704,1139543212648317132),(714,12550791307),(721,14351864145614343323654),(722,106664910053514),(726,1116998272919207993),(727,105562780581921),(728,1842027226665943074),(729,3449143),(730,3481969),(731,127008761045126),(732,3547451),(734,864770299802632225),(738,1053921484755968033),(743,1053947876122378273),(745,16107651130),(746,4464621008333423509521),(751,1085463728604979342),(753,3350823),(754,13208332681419566997542),(755,1085494517279613073),(759,12765664862997775466522),(763,720660613043462279),(772,8855301932277457191000),(780,128104850079910),(781,3350845),(782,15705358563),(788,3547457),(790,2028471242602572963435951522136070),(791,14647165200672710262850),(793,14942313105852063088706),(794,15052993570294320398402),(800,3514703),(803,1053968764360220768),(806,13208413754460270772294),(808,3514711),(811,124804368777350),(816,3514715),(819,80273610948643),(824,80273610948709),(826,1035908187906162790),(827,103367400792108542871592982),(830,13356212883732445225039),(831,36574175493948582075613232),(841,3481963),(842,136129065361742300486356223371937529061410),(846,3288653839),(847,702641815480746012),(850,1135039063196958762),(857,12886401088),(864,1053922586415644778),(866,11806479192865622130736),(869,563003285842886688),(876,122408203798455938494070850),(879,1085473625417687185),(915,129205167079563),(923,131951596798041),(926,136901480038550),(939,117570471080877648846643206),(953,127008761045158),(954,13355924648406880313355),(958,1396214294534086694),(960,4612122917624860639257),(1032,139104396075234),(1074,623988277804297944960393756820),(1086,16644964472),(1088,1044962120432017583),(1090,1117019159009239136),(1092,3449209),(1093,138544975421518),(1100,508942495779250208),(1101,136903694680231),(1102,108203325476538538166771791),(1104,12282380438),(1106,544999334170386520),(1112,846820506821127387566534443087),(1113,1080949679992873053),(1120,124528251295933721028591641),(1122,1139543212648317130),(1124,80273610948694),(1126,3514721),(1128,3481935),(1129,139101174235293),(1134,3416379),(1135,74962256289176073404088348),(1136,702628066148712473),(1138,80273610948698),(1139,1134987379708313724),(1140,864771402066083904),(1141,80273610948704),(1142,837749804301860922),(1146,3449175),(1148,819735405792378934),(1151,1040432131183337622),(1152,136351656386614),(1154,3416445),(1155,1116998272918749241),(1156,14315123807345938333762),(1160,106113677402140),(1167,1080992560543703119),(1168,3416411),(1177,9335151500565276999836),(1180,1932092624492707862),(1183,80273610948686),(1189,16912711773),(1190,16174678121),(1197,132506721845357),(1206,16712081553),(1211,3416435),(1223,9150639005139001606187),(1236,139102986403957),(1238,11745443982),(1241,3416427),(1242,544988887400054809),(1250,108208195993507317894889542),(1261,3449191),(1263,1974508),(1271,684627416971264024),(1280,436884901674221593),(1283,16712106200),(1286,563016481593032760),(1290,563003285842837578),(1291,2028466290842674116885172300431366),(1293,132506721984657),(1295,100063276326966),(1300,2028466291749516060052333485178886),(1307,15503999174),(1313,12282175623),(1315,103375480398456633684475911),(1337,12618009843415447429145),(1345,1139547061341741273),(1346,129758144512075),(1360,15089999657227778498594),(1361,16617114724944771795730637837180223498),(1362,124806851911818),(1369,1116992773347090489),(1378,100617059180686),(1379,100617059221646),(1411,562985691509030944),(1414,213862662848611),(1421,136128068501605072126751667837006543773702),(1438,136904768684215),(1439,136904701575351),(1443,12618090910408166268950),(1444,12618090910408166268998),(1446,16175136961),(1463,16107618358),(1467,819734303528837174),(1471,1058448728716075162),(1487,8633913992245169733770),(1490,129207784259722),(1491,106113610752145),(1494,127005405601962),(1503,1966224),(1512,8670987639222433071242),(1517,111829918476942290041921591),(1531,1035927976296177703),(1534,84122774093914),(1535,100615380688935),(1553,562985691509047338),(1554,8855094756801476567119),(1573,129205167136943),(1580,85221144526906),(1583,16106922074),(1588,1139543212648366256),(1590,96217066496016),(1592,1080992560543703057),(1594,79171347497039),(1603,106114617442457),(1609,96768768458887),(1612,842261101517365390),(1613,1058470169796796554),(1614,16174424169),(1621,1053944579198673062),(1636,16644243545),(1649,12765583798204617080906),(1656,12953264273),(1657,129758144512204),(1661,13208386729564038815782),(1662,132502963740814),(1669,1135033558256771143),(1680,13355924648408021327914),(1691,132502896590993),(1706,100617059246230),(1711,7181434955),(1730,788217906056077447),(1744,132502963200105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa2c0a481410121 0x12d40dd81b5035e 0xc601882ad007a 0x1c3c3f687811011) (w 0x1ce05c804c807b 0x86c2108b0705cd 0x13435980730e6e 0x218c12780b080e7)) (q (w 0xf40c08073109a 0xd5c14580190176 0x14d42b8889b036a 0x3c02282ad167e) (w 0xc401f80a50092 0x21643b482da807b 0x93c14b80010fba 0x1f743d387c310e2))) (q (q (w 0xa22039c84d0e4a 0x1e643e787b5052e 0x1cc36580758e2e 0x103c29b870a8123) (w 0x24403a800505ce 0x281c296857900e6 0x1d63c0800480e7 0xeb4550802b0159)) (q (w 0x1c0c385871f04a6 0x281c29680750e32 0x15e40008445000a 0x1240528031007a) (w 0xae0228093001e 0x75444d86190ae1 0x51c64940759896 0xb6403782d30426)))) (q (q (q (w 0x1b426a823d08e6 0x22640268075108a 0x1f3c14b8579108e 0x24c01587170f32) (w 0x14b401e800500e6 0x29401f8031140e 0x3e022800f0092 0xae5d681bf0d49)) (q (w 0x8a428f83b10de1 0x211c08b802b0426 0x210442687cf120e 0xb2015c0010eba) (w 0x544240402d8102 0x94c2238c5e8063 0x217201fc8df007b 0x205c41c801f05ea))) (q (q (w 0x1261a582a6808b 0xafa036c1ab04ad 0x1582037c3c308ba 0xadc123856f0a5a) (w 0x21842958c9b0f72 0x7c116871b10b6 0x138450b4073800a 0x24844bb851919c6)) (q (w 0x9c14880c70192 0x103420180730696 0xf0c202840f0816 0x2dda039c00500de) (w 0x240438382b7038a 0x14207840300e6 0x7458d818e80e7 0x19ec238848d02f2))))) (q (q (q (q (w 0xd2c31a86330bc6 0x76000836f06e2 0x7423e847b090d 0x9c49089db19c6) (w 0x10142058291051a 0x1cc00281f10696 0x1ac1158cfc803b 0x21a41b8839d10fa)) (q (w 0x153a03ac0050696 0xa0413382dd0216 0x6fc16182cb04fa 0x69c5d2847f047a) (w 0x16cc14888dd00aa 0x11ca048c001051a 0xe741cf81e50d3a 0x63450b8025074e))) (q (q (w 0x2442348487091a 0x215c3b380750a56 0x234400787a50fb6 0xfd414682b513b6) (w 0xd2c00e83bb078a 0x14202840b081a 0x16da00ec00100e6 0x19f2012c0f100b6)) (q (w 0x1bf433d8d3708de 0x21f41cf83a90c66 0x9443482911366 0x102c206886110ae) (w 0x740398005080a 0x76039800f0002 0x472012c2290419 0xfd421e8bbf0202)))) (q (q (q (w 0x1dcc0c2827f0176 0x17a02dc3711992 0x9ec0e4823d0a5a 0x177c01781850936) (w 0x16cc444807d0bce 0x21c044813c805f 0xad44688371073a 0x148202fc2850c52)) (q (w 0x1bc402f834507ee 0x2114425805b005e 0xa342d982911242 0x11c16081ce805f) (w 0xfcc12a843d0136 0xa44490834d07ee 0x94378405b8002 0x16c1ce805f00d6))) (q (q (w 0x12fc69081bf03ce 0x26cc422837103e2 0x9615a88d10522 0x34dc10983550915) (w 0x16e0df84bd041a 0xf642d8826f00a1 0x190c1dc84d709f6 0x124c1c286350c5e)) (q (w 0x17c03586f100b6 0xbc421834b073a 0x16d4468802508d2 0xa3415a83711112) (w 0x1044420875d108a 0x96000884b080e 0x33cc33d837d0db1 0x425d846908e2)))))) (q (q (q (q (q (w 0xe34114808e805f 0x14603e816b19e6 0x19340c285df0915 0xd2c14689db091a) (w 0xbc02880f11086 0x332442580051082 0x19fc245402f80fa 0x83469b834b0426)) (q (w 0x11a407884c91086 0x146269807d1096 0x1cec186825907c1 0x16e23f8cc9019a) (w 0x340c2877d07c1 0x16cc0df8ba50422 0x14402a828d00b6 0x1e64012807d005e))) (q (q (w 0x1b14242400d800a 0x83424582130b02 0x18a40df83ab0716 0x1bc4425828500b6) (w 0x9402a847f001a 0x82017c0050f32 0x3e40c680c90066 0x1cec1ce80b3142e)) (q (w 0xad4066834b11a2 0x25404c8843051a 0x2e9447581bf0412 0x20403f81490286) (w 0xbc420875d00d6 0x3324201805508fe 0x9442584070822 0x1412010c0050f32)))) (q (q (q (w 0x121c245849b0456 0x212c14689db0c9a 0x1362017c8430696 0x15541c781fb0706) (w 0xa3448289db090e 0x19fa019c0010522 0x15c273848b0446 0xd2c01784d30066)) (q (w 0x8423480f11086 0x101c012800d0de2 0x3c42589070822 0x1e64420875d0f9e) (w 0x18b2006c005003a 0xf4c21a843d0082 0xf0c2088407142e 0x1d5c32a40218002))) (q (q (w 0x285c211839d087a 0x2dfc3da40258002 0x2f6c0808845047a 0xf5c23382bf0ac2) (w 0x841ae802507aa 0x9c06280c70192 0xd2c490897711a2 0x7c4218291056a)) (q (w 0x1d74420800d0786 0x36002801d0f32 0x180c3288677001d 0xa5c4218bf704fe) (w 0x1e6438b80c50f9e 0x7c007401d800a 0x2c664804d003a 0x128413b401d801a))))) (q (q (q (q (w 0x126c1d382d10952 0x1420787071992 0x90434a84728043 0x14b4147800f0ac2) (w 0x1c0c010856b0ae2 0x38c38587070e32 0x74205840f080a 0x34026800b1992)) (q (w 0x3600080050806 0x205400ec0f31935 0xc54123846b0f5e 0x7c11688130a2a) (w 0x8600287930786 0x1c2012c00f1035 0x203c206881b056e 0x14b4010402f800a))) (q (q (w 0x206c012802f0ade 0x1c4407800b081a 0x360028403001a 0x203441881c518e9) (w 0x103c41e8715056e 0x140068831081a 0x17943af400d8806 0x2092010c17902fe)) (q (w 0x48c249402584ee 0x1040858047076e 0x174431873f0b46 0x213c3af8a15088e) (w 0x17bc1e182bf087e 0xdc43208a470cc2 0x194441a8b49068e 0x4412885b0526)))) (q (q (q (w 0x17bc1e1809719c6 0x210c1b882930cc2 0xbe42d8835104a 0x210c017806f0899) (w 0x20d441282930ca2 0x362017c85b1026 0xce1568b3d035e 0x58c22780390fa5)) (q (w 0x132c00e84d30f72 0x285438d836d0016 0x20941e1846714e6 0x20444318835088a) (w 0xa4c328879d045a 0x455140399086 0x20a439b8044808f 0x15e000845280a3))) (q (q (w 0x242202dc0010c65 0x42d1405d8002 0x1c6000830a80df 0x8a031c00100c5) (w 0x40ff40238002 0x1ce089846c8003 0x1d613c814f04a9 0x33ea037c06f00b9)) (q (w 0xb6427f40878626 0x1b603687c28113 0x7bc3ee808909ed 0x169447f4091851e) (w 0x202404881a303a6 0x1f0c18b861d0402 0x1c9c552806c8123 0x1f0c10083170122))))))) (q (q (q (q (q (q (w 0xd5c0ce80a080db 0x244156806c8123 0x57c426406d8572 0x1f7426080d50e4a) (w 0x24e2036c06d03de 0x141c12a82930a26 0x1dd2048c29b018a 0x6e44ad409386ea)) (q (w 0xc7c18e82d9039a 0x1b1c1d486db0472 0x5341d3871f04e6 0x1c9438a8445015e) (w 0x75c0cb8012812b 0x8ac4d6820f061a 0x2665e881e0812f 0x4c32b8329146d))) (q (q (w 0x27bc20782f48137 0x2c47288eb1192 0x28604d8675127e 0x2324475804913dd) (w 0x23e414986510016 0x4c19580990966 0x26c33a80a10cae 0x2664628c248093)) (q (w 0x12600980490fc1 0x10341d1801702e1 0x202423c880502ea 0xb0c474804105c2) (w 0x117c11e81ef0596 0x19442dc839f034e 0x23241a58293050a 0x19c433381bf11da)))) (q (q (q (w 0x19d449f832d0cae 0x5e00988e50136 0x8c42ef81af0a15 0x134c1d487fd0dd2) (w 0x13443608493074e 0x1ac49f81bf002e 0x1fb4024801311ca 0xe5c67140178026)) (q (w 0x232417a83c311d6 0x24fc00b82930cc2 0x5e472809b0cea 0xdc4464834b07a5) (w 0x5c49f809b0cea 0x12400984d10d82 0x31b4562401791ca 0x4c02483a90dd2))) (q (q (w 0xcb432b83a5127e 0x12da020c013002e 0x41c161869f05b2 0x7bc47c8381048e) (w 0x23b402082850b72 0x1260df88e5002e 0x1ae19586570131 0x11140b184d30995)) (q (w 0x124474806b11ce 0x1a4c020853b0ff2 0x6fc00b88ed056a 0x19d449f832b0cae) (w 0x1fb400988e50136 0xe7c02b40178026 0x26d41d18a0d04a2 0x37c41e8cc90542))))) (q (q (q (q (w 0x10641982730d76 0x150414e826f044d 0x15e4a6841c8093 0x2a035c5950015) (w 0x1ac3608c9900fa 0x2a035c1130bee 0x5cc42d4099823a 0x354005800d00b2)) (q (w 0x26e40a80990176 0x26c088810f0d81 0xe941f283cc8137 0x69430e885b05ea) (w 0x2b1c0068b9f106e 0x1e401a88150016 0x26c003800901a6 0x17140ac874100d6))) (q (q (w 0x78c0a687d50b9e 0x1c0a68ba6800f 0x205436f891e8013 0xacc4344035800e) (w 0xa3c42d812700ea 0x16401a81ef0f3e 0xeec06282e3102a 0x78c149865114e6)) (q (w 0x1c7400381ef0f3e 0x2d463840098012 0x534003815d0e3a 0x1c72004c0090dee) (w 0x55c0a986f719e2 0x2600380090e82 0x60a01ac44704a5 0x15e411f406b80b6)))) (q (q (q (w 0x1c5c03cccc90806 0x2860078cc88137 0x10d4085838300dd 0x2fc0618a170bde) (w 0x203c00f80250cee 0x102420988410eba 0x194441883c30136 0x1e441082930cc2)) (q (w 0xd2c00f802480df 0x3140138821101e 0xf0c3da80330f32 0x208404d883100de) (w 0x2842018cc900f2 0x89c0f48002804b 0x218415084fd027a 0xbd41a385291086))) (q (q (w 0xc402040039692 0x20f43d987cd0542 0xa4c32880031062 0x8413986bb0c3e) (w 0x6414689db003e 0x7bc50f88b0804f 0x7c22680c5004e 0x641498651004a)) (q (w 0xc60258176804f 0x940f7880f0f92 0x1e4a019c0270032 0x9c019881b0122) (w 0x210a013c019004a 0x57c019c80f05ea 0x151c00f8b490a52 0x2d1c41e4041804a)))))) (q (q (q (q (q (w 0x7bc12f80c50122 0x9400c80270082 0x20ba013c2930ca2 0x1b2c12982a1042a) (w 0x20b4410881f0f96 0x1be5a381a08097 0x840014079804a 0x1aec30f82930ca2)) (q (w 0xe14689db04e6 0x14a40018031101d 0x7c14986511692 0xe01281ef0096) (w 0x14bc03481f3107d 0x13ac418883d0f9a 0x940f7804b0006 0x1e72001c2730d76))) (q (q (w 0x863c9879705ea 0x7c01080c500f1 0x19440128003000a 0x88412f40038526) (w 0x78c02081ef006e 0xa4c32880270006 0x263c2494003804a 0x277c20b886909a6)) (q (w 0x21dc37e82370182 0x21f440d86cb0752 0xa841724027907a 0xb92025c0270063) (w 0x9c025806983ee 0x15c1bb404b804a 0x9bc1c183db0746 0x94c13c821303d2)))) (q (q (q (w 0xa8423984ff09fa 0x9c02584e502ee 0x2282013c1ef004a 0x1d1a025c727154a) (w 0x1b2c0368573006a 0xd61008025107a 0x12e05482010095 0x15e01a802500d1)) (q (w 0x1ce40898089091d 0x139403686cb079e 0x9c01a803100ae 0x9e0f78003004a) (w 0x13fa018c2731181 0xa8412982790aee 0x211c0788884806b 0x21342888c690956))) (q (q (w 0x126c296821305c2 0x107413c847309fe 0x94025884b0f6a 0x1f3c42582a10006) (w 0x18a025c02703de 0xf6c1fe84390186 0x9bc170853f077a 0x51c23a81dc80af)) (q (w 0x10dc247834f18b2 0x1adc02b87b50152 0xb6413785b10306 0x1944330821303d2) (w 0xa4c13c847309fe 0xc01288310096 0xa8441088410eba 0x7bc01387cf1096))))) (q (q (q (q (w 0xce419f82e8804f 0x9a4423404b81e2 0x4a202bc49b110a 0x2204248804d08d2) (w 0x24c1bf8a28809b 0xeec1af809d08d2 0x291c026834507f2 0x15c02588451abe)) (q (w 0x19444d9849b0a5a 0xa4420e82790c82 0x212c420875d0526 0x78c01287b5101e) (w 0x212c1508547094a 0x9c0f782e502be 0x6c4045404b8006 0x764027835b036e))) (q (q (w 0x15cc26081490b4a 0x1fb4025820100e6 0x129406d82e502be 0xc0f78027029a) (w 0xc427e8870804f 0x234a018c03503ee 0x21dc24f87471222 0x20f43ed86cb04a6)) (q (w 0x131c4704035804a 0x1e5c36584470f4e 0x12e147829b0b5a 0x96c3c68b4d16dd) (w 0x286c62f404d84ca 0x15d436584e5033e 0x16c35a804d0a7e 0x9e424d835f07b6)))) (q (q (q (w 0x1aec1f8804b083a 0xa4c1398383119a 0x14001802504a6 0x1aa01ac035004e) (w 0x1104153830106b2 0x215c3b387a50f82 0x13fc01881e9107a 0x194430f8ab308e6)) (q (w 0xa4c13980350706 0x9c002802504a6 0x127c30d82f08097 0x94c00081e904c6) (w 0x3142918a0104aa 0x215c3d2881b0d96 0x140128031107a 0x9c559804b0572))) (q (q (w 0x19403a4001806a 0xa6c06280318526 0x94000884b0f32 0x601380050006) (w 0xc201ac0250061 0x6bc13540318536 0xa9c07883450932 0xa4c02c865110c2)) (q (w 0x31400180251036 0x4013800504be 0x31400180250062 0x4013800504be) (w 0x17458680928097 0x291c1a383bd1452 0x1641538a73073e 0x19444d987c106e2)))))))) (q (q (q (q (q (q (w 0xa44041881b0c82 0x1d9c3a387db0526 0xc012883d10ae 0x1412f80c5029a) (w 0x240af8153004e 0x9401880010096 0x412f80c50006 0xd2004c027000a)) (q (w 0xa6c00280c50006 0x412f80091096 0x7c38d4001804e 0x1c44389802505ea) (w 0x276c4e240038e2a 0x3c438d834b051a 0xe9c38f881108d2 0xc38887170e26))) (q (q (w 0x234c38040098002 0x2543654027888e 0x1c9401287150e2e 0x438880010012) (w 0xc600080028013 0x110436d8c9d00e1 0xe7c1d483a30d76 0xe9c13982530e3e)) (q (w 0xc439180250e2a 0x1c2c00a87170aea 0x5600087110002 0x1c9401286cb0e29) (w 0x438b8001002a 0x9a00ac001015e 0x94c39284471222 0x9438b87150d96)))) (q (q (q (w 0x5c2018c001002a 0xe8c0858a47008e 0xef41e28077073e 0xafc38486410ca2) (w 0xdc401380370526 0x1c5c3888715012a 0x7bc3838031029a 0x1c4c004871d002a)) (q (w 0x9400087190e06 0x1bb44b680508003 0x202c41083a9074e 0x30468540098002) (w 0xbc1d386cb008a 0x19445a482f51086 0x25b462f40158526 0x5441883a90dde))) (q (q (w 0x560048001004a 0x8f4539873d0041 0x16c35a80490ac2 0x2ec1a484410886) (w 0x15745a482530d96 0x203440788130786 0x146400480150f92 0xa44328861f12ee)) (q (w 0x154c012829304e6 0x2004c01f0002 0x260048015801e 0x240f184510081) (w 0x1ba000c001001e 0x8414680c511ea 0x7bc0028025003e 0x5400180150002))))) (q (q (q (q (w 0x43f084e28003 0x11fc36587c28007 0x21400540098f66 0xbd441f40158002) (w 0x9627280391846 0x9440d84ef0035 0x844088009048e 0x2e940df8019001a)) (q (w 0x54000800b0a56 0x20c2004c01f045a 0x34004801b8066 0x2600a8019003e) (w 0x400582af0499 0x1ecc1238024804f 0x9600c803905ea 0xf0c2748a850865))) (q (q (w 0x9440680031116 0x64010822d1022 0x14ac5d281bf0036 0x7c1168027001a) (w 0x2400c80010016 0x2c042801c8007 0x8b400180098002 0x26a44454003803e)) (q (w 0xe9c1298515087e 0x6fc16182d90036 0x840228ba5048e 0x54006852b0ba6) (w 0x4005829111ba 0x6400f8003045a 0xe00f822d0012 0x222a004c2f518e9)))) (q (q (q (w 0x2400dc21d0196 0x94c1488977099a 0x23c02781de8013 0x5ac03e8d370462) (w 0xbc00680210012 0xc00f80010016 0x742012c015000a 0x64c41840278456)) (q (w 0x1e64323829112ee 0xc00f80250f6a 0x5a012c015000a 0x34dc118807b1932) (w 0x84004816b00fa 0xc00680f3005e 0x54000800b000a 0x20c2004c01f004a))) (q (q (w 0x203c012c00d05ea 0xc64218015000a 0x1cd2004c01f0012 0xf412983a70036) (w 0x25dc0068021008a 0xc00f80090522 0x12001c015000a 0xc00f8843004a)) (q (w 0xe001880f002a 0x162d782f50b79 0x4ac3d782f50f65 0x78c0a68039000a) (w 0x74006800304be 0x4005801f045a 0x40404c4009802a 0x1ebc05d801b823e)))))) (q (q (q (q (q (w 0x78c17a83d10f92 0xa4c328800304be 0x1f400a800d003e 0x1eca010c0010016) (w 0x843e68bfd0036 0x11415d800500fa 0x34295801d0012 0x7c11680010016)) (q (w 0xc00a825f03c6 0x150c6d080868013 0x8c42ef81bf030a 0x47200dc07d1a6e) (w 0x842ae81130176 0x1141d38303101a 0x3401780050036 0x78c00f80010016))) (q (q (w 0xc0048007002a 0xe1a001c01f0062 0x40058003045e 0xc0768000800b) (w 0x34400b4003800a 0x355452184a309f2 0x46c00040058002 0x1cbc0298742800f)) (q (w 0x265b7803d10fa 0x2efc00081730015 0x554261401b800e 0x8ac00683cb0076) (w 0x76000800b000a 0x7400080270015 0x5540028562803b 0x33431481bf1a6e)))) (q (q (q (w 0x20c43da873b050a 0x4005801d0f9e 0x6b45418caa803b 0x4c05980f701f6) (w 0x234040807f0292 0x14115804308be 0x40b2800b0006 0x4cc04f8066803f)) (q (w 0x51c03e80130166 0x25c17f808100fe 0x2192010c00102ca 0x96405580a307da) (w 0x1407583190aa2 0x7c1b180210c3a 0x2c001801d02ca 0x1d1a002c01b0002))) (q (q (w 0x29c0ac81050afa 0x182400480291166 0x212c44e88468013 0x244ed880f1086) (w 0x8c3a34009851a 0x122c3ed88570ece 0x6423f8545081a 0x237c0ac803e803b)) (q (w 0x10fc01489330a5a 0x6c002801d0c12 0xf1c5ff8334803f 0x1cec2bd849d05be) (w 0x210c3da884b108e 0x406a801f0f9e 0xea010c01b000a 0x229442340238452))))) (q (q (q (q (w 0x14b400f88431096 0x34004846901d6 0x6c00c80030042 0x743044009800a) (w 0x14004894b0396 0x6601180008013 0x2efc03e82290119 0x2c001801508be)) (q (w 0x160008009000a 0x14004c16d190d 0xc00780010016 0x560308000800b) (w 0xc054845b0c39 0x18740168502803b 0x133200fc003065e 0x74006801902aa))) (q (q (w 0x400580050036 0x89426e8318801b 0x361400040118022 0x5c14a83628043) (w 0x8400880030026 0x44c2ca800f003e 0xc00d800d02ca 0x3600280010016)) (q (w 0x1bc43cc85d5108d 0x54003884b02aa 0x2c001800f02e6 0x4600687cf0002) (w 0x5442580070055 0x165426e851b001e 0x440b281130042 0x14000800b0006)))) (q (q (w 0x2112003c00d0fda 0x241c378805500be 0x3c00e8019003e 0xd2c41887cf0006) (w 0x3440788211086 0x2c00280070b2a 0x400580090002 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h40 h55 h59 h61 h79 h84 h90 h95 h111 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4098,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3577⟩,⟨(R u79 Z343 79),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3786⟩,⟨Z618,(R (R Z1551 u86 86) u90 90),Z2898,Z3918⟩,⟨(R u18 Z894 18),(R u34 Z1911 34),Z3220,Z4029⟩⟩,⟨⟨⟨Z113,(R (R Z4115 u107 107) u112 112),Z113,Z113⟩,Z1197,Z2247,Z3615⟩,⟨(R u65 Z437 65),Z1413,Z2664,Z3826⟩,⟨Z674,(R u34 (R u1 Z1663 1) 34),Z2948,Z3937⟩,⟨Z960,(R u40 Z2014 40),(R u63 Z3274 63),Z4046⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4133 u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1239,Z2330,Z3686⟩,⟨Z520,Z1464,(R (R Z2722 u55 55) u61 61),Z3861⟩,⟨(R u111 (R u79 Z757 79) 111),(R u98 Z1739 98),Z2991,Z3956⟩,⟨Z1025,Z2070,Z3424,Z4063⟩⟩,⟨⟨⟨Z277,Z4156,Z277,Z277⟩,(R u18 Z1290 18),(R u40 Z2450 40),Z3739⟩,⟨Z571,Z1504,Z2776,Z3901⟩,⟨Z797,(R u40 (R u34 Z1812 34) 40),(R Z3094 u59 59),Z4007⟩,⟨(R Z1075 u81 81),(R u98 Z2148 98),Z3498,(R Z4080 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4102,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1167,Z2227,Z3585⟩,⟨(R u40 Z363 40),(R (R Z1390 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3792⟩,⟨Z637,Z1618,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3924⟩,⟨Z935,(R u98 Z1936 98),(R (R Z3226 u125 125) u128 128),Z4033⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4120 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u84 Z1214 84),(R (R Z2270 u107 107) u112 112),Z3619⟩,⟨(R u65 Z447 65),Z1427,Z2678,Z3835⟩,⟨Z703,(R u98 (R u65 Z1689 65) 98),(R Z2963 u125 125),Z3943⟩,⟨(R u84 (R u82 Z997 82) 84),(R u40 Z2020 40),Z3321,Z4050⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4138 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1251,Z2337,Z3716⟩,⟨Z532,(R (R Z1473 u31 31) u61 61),Z2733,Z3874⟩,⟨(R u111 (R u79 Z768 79) 111),Z1754,Z3003,Z3960⟩,⟨Z1038,Z2086,Z3445,(R Z4067 u103 103)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4160,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R u18 Z1302 18),Z2488,Z3758⟩,⟨Z590,Z1510,Z2782,Z3905⟩,⟨(R u79 Z806 79),(R u98 Z1839 98),Z3117,Z4015⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3536,(R Z4084 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4106 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1181 u95 95) u119 119),Z2231,Z3593⟩,⟨(R Z404 u104 104),Z1395,(R (R Z2641 u119 119) u123 123),Z3803⟩,⟨(R u79 Z646 79),(R Z1629 u31 31),Z2921,(R Z3928 u103 103)⟩,⟨(R Z940 u20 20),(R u98 Z1949 98),(R u63 Z3266 63),Z4037⟩⟩,⟨⟨⟨Z139,(R (R Z4124 u109 109) u112 112),Z139,Z139⟩,Z1218,Z2285,Z3635⟩,⟨Z455,(R u84 Z1437 84),(R u84 Z2682 84),Z3842⟩,⟨Z717,(R u34 Z1714 34),Z2968,Z3947⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u40 Z2027 40),Z3328,(R Z4054 u107 107)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4143,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1273,Z2345,Z3722⟩,⟨Z541,(R (R Z1495 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z3882⟩,⟨Z789,Z1769,(R (R Z3017 u90 90) u114 114),Z3987⟩,⟨Z1046,(R u34 Z2119 34),Z3456,Z4071⟩⟩,⟨⟨⟨Z316,Z4164,Z316,Z316⟩,Z1341,Z2513,Z3763⟩,⟨Z600,Z1525,(R (R Z2804 u86 86) u114 114),(R Z3909 u112 112)⟩,⟨Z814,Z1866,(R (R Z3122 u123 123) u128 128),Z4020⟩,⟨Z1129,(R u98 Z2163 98),Z3543,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4111 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1190,Z2236,Z3602⟩,⟨(R u1 Z421 1),Z1401,(R (R Z2646 u119 119) u123 123),Z3813⟩,⟨(R u79 Z656 79),(R (R Z1654 u95 95) u128 128),(R (R Z2934 u59 59) u61 61),Z3932⟩,⟨(R u84 Z950 84),(R u40 Z1965 40),(R u63 Z3270 63),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4129 u109 109),(R u84 Z175 84),(R u84 Z175 84)⟩,Z1228,(R (R Z2299 u47 47) u61 61),Z3644⟩,⟨(R (R Z510 u66 66) u90 90),Z1447,(R u84 Z2693 84),Z3854⟩,⟨Z721,(R u98 Z1731 98),Z2977,(R Z3951 u109 109)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u40 Z2037 40),Z3339,Z4059⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4151,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1282 u81 81) u90 90),(R (R Z2376 u109 109) u112 112),Z3733⟩,⟨(R u79 Z550 79),Z1500,Z2761,Z3886⟩,⟨Z793,(R u40 (R u34 Z1800 34) 40),Z3087,(R Z3995 u107 107)⟩,⟨Z1069,(R u34 Z2132 34),Z3491,Z4076⟩⟩,⟨⟨(R u79 Z331 79),Z1355,(R (R Z2539 u81 81) u114 114),Z3771⟩,⟨Z613,Z1536,Z2872,Z3914⟩,⟨(R u18 (R u1 Z833 1) 18),Z1888,(R Z3198 u61 61),(R Z4024 u109 109)⟩,⟨Z1141,(R (R Z2191 u47 47) u59 59),Z3560,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4099,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1156,Z2223,Z3578⟩,⟨(R Z349 u103 103),Z1370,Z2594,Z3787⟩,⟨Z624,(R (R Z1552 u86 86) u90 90),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3920⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u40 (R u34 Z1916 34) 40),Z3221,Z4030⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4116 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1202,Z2249,Z3616⟩,⟨(R u65 Z440 65),(R Z1418 u20 20),(R Z2670 u20 20),Z3829⟩,⟨Z675,(R u34 (R u1 Z1666 1) 34),(R (R Z2959 u123 123) u125 125),Z3938⟩,⟨Z961,(R u40 Z2016 40),Z3317,Z4047⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4135 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1242,Z2331,Z3691⟩,⟨Z521,(R (R Z1469 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3866⟩,⟨(R u111 (R u79 Z759 79) 111),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2992,Z3957⟩,⟨Z1027,Z2076,Z3427,Z4064⟩⟩,⟨⟨⟨Z282,Z4157,Z282,Z282⟩,(R u18 Z1293 18),(R u40 Z2452 40),Z3741⟩,⟨Z572,Z1507,Z2778,Z3902⟩,⟨(R Z799 u15 15),(R u34 Z1813 34),(R Z3096 u59 59),Z4009⟩,⟨(R u18 Z1077 18),(R u98 Z2151 98),Z3506,(R Z4081 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4103 u103 103) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1177 u95 95) u119 119),Z2228,Z3586⟩,⟨Z400,(R (R Z1392 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3794⟩,⟨Z638,Z1620,(R (R Z2911 u104 104) u128 128),Z3925⟩,⟨Z936,(R u98 Z1937 98),(R (R Z3227 u125 125) u128 128),Z4034⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4121 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u84 Z1215 84),(R (R Z2271 u107 107) u112 112),Z3620⟩,⟨(R u65 Z449 65),(R u84 Z1428 84),Z2679,Z3837⟩,⟨Z704,(R u98 (R u65 Z1692 65) 98),(R (R Z2964 u123 123) u125 125),Z3944⟩,⟨(R u84 (R u82 Z998 82) 84),(R u40 Z2021 40),Z3323,Z4051⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4139 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1254,Z2339,Z3718⟩,⟨(R Z533 u15 15),Z1478,(R (R Z2747 u119 119) u125 125),Z3875⟩,⟨(R (R u79 Z771 79) u95 95),Z1763,(R (R Z3013 u90 90) u114 114),Z3981⟩,⟨Z1039,Z2088,Z3449,(R Z4068 u107 107)⟩⟩,⟨⟨⟨Z300,Z4161,Z300,Z300⟩,(R u18 Z1303 18),Z2499,Z3759⟩,⟨Z593,Z1513,Z2787,(R Z3906 u103 103)⟩,⟨(R u79 Z808 79),(R u98 Z1840 98),(R (R Z3118 u123 123) u128 128),Z4017⟩,⟨(R u18 Z1088 18),(R u98 Z2158 98),Z3538,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4108 u103 103),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1182,Z2232,Z3594⟩,⟨(R Z405 u104 104),Z1397,(R (R Z2642 u119 119) u123 123),Z3806⟩,⟨(R u79 Z647 79),(R Z1630 u31 31),Z2922,(R Z3929 u107 107)⟩,⟨(R Z941 u20 20),(R u98 Z1950 98),(R u63 Z3267 63),(R Z4038 u103 103)⟩⟩,⟨⟨⟨Z141,(R Z4125 u109 109),Z141,Z141⟩,(R u84 Z1225 84),Z2294,Z3639⟩,⟨Z486,(R u84 Z1438 84),Z2690,Z3847⟩,⟨Z718,(R u34 Z1715 34),Z2969,Z3948⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u40 Z2028 40),Z3333,(R Z4055 u109 109)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4145,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1274,Z2354,Z3724⟩,⟨(R u79 Z543 79),(R (R Z1496 u95 95) u125 125),Z2753,Z3883⟩,⟨Z790,(R (R Z1793 u103 103) u107 107),Z3071,Z3989⟩,⟨Z1063,(R u34 Z2125 34),Z3473,Z4073⟩⟩,⟨⟨⟨Z319,Z4165,Z319,Z319⟩,Z1343,Z2525,Z3764⟩,⟨Z606,Z1526,(R (R Z2805 u86 86) u114 114),Z3910⟩,⟨Z815,Z1867,(R Z3123 u128 128),Z4021⟩,⟨Z1130,Z2172,Z3547,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4112 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1191,Z2240,Z3604⟩,⟨(R u1 Z423 1),Z1404,Z2647,Z3816⟩,⟨(R u79 Z658 79),(R (R Z1655 u95 95) u128 128),(R (R Z2935 u59 59) u61 61),Z3934⟩,⟨(R u84 Z951 84),Z1971,(R u63 Z3271 63),Z4042⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4130 u109 109),(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1232 u86 86),(R (R Z2300 u47 47) u61 61),Z3661⟩,⟨Z512,Z1452,Z2700,Z3858⟩,⟨Z722,(R u98 Z1732 98),Z2978,(R Z3952 u112 112)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2064,Z3341,Z4060⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4153,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1283 u81 81) u90 90),(R (R Z2377 u109 109) u112 112),Z3735⟩,⟨(R u79 Z555 79),Z1501,Z2762,Z3895⟩,⟨Z794,(R u34 Z1802 34),Z3091,(R Z3997 u109 109)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u34 Z2134 34),Z3493,Z4077⟩⟩,⟨⟨Z332,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3773⟩,⟨Z614,Z1542,(R u40 Z2875 40),Z3915⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1900 u103 103) u109 109),(R Z3199 u61 61),(R Z4025 u112 112)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2192 u47 47),Z3572,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4100,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1158,Z2224,Z3579⟩,⟨Z353,Z1381,Z2598,Z3789⟩,⟨Z626,Z1606,(R (R Z2907 u119 119) u128 128),Z3922⟩,⟨Z917,(R u40 (R u34 Z1917 34) 40),(R (R Z3224 u125 125) u128 128),Z4031⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4118 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1208 u20 20),Z2265,Z3617⟩,⟨(R u65 Z441 65),(R Z1420 u20 20),(R Z2671 u20 20),Z3830⟩,⟨Z694,(R u34 (R u1 Z1668 1) 34),(R (R Z2960 u123 123) u125 125),Z3939⟩,⟨Z962,(R u40 Z2017 40),Z3318,Z4048⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4136 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1247,Z2332,Z3697⟩,⟨Z522,(R (R Z1470 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z3868⟩,⟨(R u111 (R u79 Z763 79) 111),Z1746,Z2994,Z3958⟩,⟨Z1032,Z2077,Z3428,Z4065⟩⟩,⟨⟨⟨Z288,Z4158,Z288,Z288⟩,(R u18 Z1297 18),(R u40 Z2453 40),Z3745⟩,⟨Z584,Z1508,Z2779,Z3903⟩,⟨(R u79 Z804 79),(R u98 Z1827 98),Z3111,Z4011⟩,⟨(R u18 Z1081 18),(R u98 Z2152 98),Z3517,(R Z4082 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4104 u103 103) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1179 u95 95) u119 119),Z2229,Z3589⟩,⟨(R Z401 u104 104),(R (R Z1393 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨(R Z639 u15 15),Z1623,Z2912,Z3926⟩,⟨Z937,(R u98 Z1938 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4035⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4122 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1216,Z2281,Z3632⟩,⟨(R u65 Z450 65),(R u84 Z1429 84),(R u84 Z2680 84),Z3840⟩,⟨Z713,(R u98 (R u65 Z1694 65) 98),Z2965,Z3945⟩,⟨(R u84 (R u82 Z999 82) 84),(R u40 Z2025 40),Z3325,Z4052⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4140 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1259,Z2341,Z3719⟩,⟨(R Z534 u15 15),Z1479,(R (R Z2748 u119 119) u125 125),Z3880⟩,⟨Z777,Z1764,(R (R Z3015 u90 90) u114 114),Z3983⟩,⟨Z1043,(R (R Z2112 u107 107) u109 109),Z3451,(R Z4069 u109 109)⟩⟩,⟨⟨⟨Z303,Z4162,Z303,Z303⟩,(R u18 Z1305 18),Z2511,Z3760⟩,⟨Z595,Z1515,Z2793,(R Z3907 u107 107)⟩,⟨(R u79 Z809 79),Z1852,(R (R Z3119 u123 123) u128 128),Z4018⟩,⟨(R u18 Z1089 18),(R u98 Z2160 98),Z3539,(R Z4086 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4109 u103 103),Z88,Z88⟩,Z1184,Z2233,Z3595⟩,⟨Z406,Z1398,(R Z2643 u119 119),Z3808⟩,⟨Z650,(R Z1631 u31 31),Z2932,(R Z3930 u109 109)⟩,⟨(R u84 Z948 84),(R u40 Z1959 40),(R u63 Z3268 63),(R Z4039 u107 107)⟩⟩,⟨⟨⟨Z172,(R Z4127 u109 109),Z172,Z172⟩,(R u84 Z1226 84),(R (R Z2297 u47 47) u61 61),Z3641⟩,⟨Z498,Z1439,(R u84 Z2691 84),Z3848⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),Z2971,(R Z3949 u103 103)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u40 Z2029 40),Z3335,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4147,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1277,Z2374,Z3725⟩,⟨(R u79 Z544 79),(R (R Z1497 u95 95) u125 125),Z2755,Z3884⟩,⟨Z791,(R (R Z1794 u103 103) u107 107),Z3085,Z3990⟩,⟨Z1064,(R u34 Z2128 34),Z3488,Z4074⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4166,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1344,(R (R Z2537 u81 81) u114 114),Z3765⟩,⟨Z610,Z1529,Z2859,Z3912⟩,⟨Z817,Z1868,Z3177,(R Z4022 u103 103)⟩,⟨Z1132,Z2174,Z3551,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4113 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1192,Z2241,Z3613⟩,⟨(R u1 Z424 1),Z1406,Z2652,Z3817⟩,⟨(R Z669 u109 109),(R (R Z1656 u95 95) u128 128),(R (R Z2938 u59 59) u61 61),Z3935⟩,⟨(R u84 Z952 84),(R (R Z1984 u47 47) u55 55),(R u63 Z3272 63),Z4044⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4131 u109 109),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1235,(R (R Z2302 u47 47) u61 61),Z3683⟩,⟨Z515,Z1453,Z2707,Z3859⟩,⟨(R u79 Z752 79),(R u98 Z1735 98),Z2989,Z3953⟩,⟨(R u84 Z1021 84),Z2065,Z3343,Z4061⟩⟩,⟨⟨⟨Z244,Z4154,Z244,Z244⟩,(R (R Z1285 u81 81) u90 90),(R u40 Z2446 40),Z3737⟩,⟨(R Z562 u107 107),Z1502,Z2767,Z3896⟩,⟨Z795,(R u40 (R u34 Z1810 34) 40),(R Z3092 u59 59),(R Z3999 u112 112)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u34 Z2137 34),Z3495,Z4078⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3774⟩,⟨Z616,(R (R Z1547 u86 86) u90 90),(R u40 Z2878 40),Z3916⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,(R Z3200 u61 61),Z4026⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3574,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4101,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1161,Z2226,Z3582⟩,⟨(R u40 Z362 40),(R (R Z1389 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨Z628,Z1617,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3923⟩,⟨Z934,(R u40 (R u34 Z1918 34) 40),(R (R Z3225 u125 125) u128 128),Z4032⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4119 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u84 Z1213 84),Z2269,Z3618⟩,⟨(R u65 Z446 65),(R u84 Z1425 84),(R Z2673 u20 20),Z3833⟩,⟨Z695,(R u34 (R u1 Z1669 1) 34),(R (R Z2961 u123 123) u125 125),Z3941⟩,⟨Z963,(R u40 Z2019 40),Z3319,Z4049⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4137 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1248,Z2333,Z3704⟩,⟨Z528,(R (R Z1471 u31 31) u61 61),Z2732,Z3873⟩,⟨(R u111 (R u79 Z765 79) 111),Z1751,Z2997,Z3959⟩,⟨Z1037,Z2080,Z3432,Z4066⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4159,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u18 Z1299 18),(R Z2458 u47 47),Z3756⟩,⟨Z588,Z1509,Z2781,Z3904⟩,⟨(R u79 Z805 79),(R u98 Z1828 98),Z3113,Z4013⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3524,(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4105 u103 103) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1180 u95 95) u119 119),Z2230,Z3591⟩,⟨(R Z403 u104 104),Z1394,Z2624,Z3800⟩,⟨(R u79 Z645 79),(R Z1628 u31 31),Z2920,Z3927⟩,⟨(R Z938 u20 20),(R u98 Z1948 98),(R u63 Z3265 63),Z4036⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4123 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1217,Z2283,Z3633⟩,⟨(R u65 Z452 65),Z1430,Z2681,Z3841⟩,⟨Z714,(R u98 (R u65 Z1695 65) 98),Z2966,Z3946⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u40 Z2026 40),Z3327,(R Z4053 u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4141,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1260,Z2343,Z3721⟩,⟨(R u79 Z539 79),Z1490,(R (R Z2750 u119 119) u125 125),Z3881⟩,⟨Z788,Z1766,(R (R Z3016 u90 90) u114 114),Z3985⟩,⟨Z1044,Z2117,Z3452,(R Z4070 u112 112)⟩⟩,⟨⟨⟨Z310,Z4163,Z310,Z310⟩,(R u18 Z1306 18),Z2512,Z3762⟩,⟨Z598,Z1516,(R (R Z2802 u86 86) u114 114),(R Z3908 u109 109)⟩,⟨(R u79 Z811 79),Z1854,(R (R Z3120 u123 123) u128 128),Z4019⟩,⟨(R u18 Z1094 18),(R u98 Z2161 98),Z3540,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4110 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1185,Z2235,Z3596⟩,⟨(R u1 Z417 1),Z1400,(R (R Z2645 u119 119) u123 123),Z3809⟩,⟨Z652,Z1644,(R (R Z2933 u59 59) u61 61),(R Z3931 u112 112)⟩,⟨(R u84 Z949 84),(R u40 Z1962 40),(R u63 Z3269 63),(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4128 u109 109),(R u84 Z173 84),(R u84 Z173 84)⟩,(R u84 Z1227 84),(R Z2298 u47 47),Z3642⟩,⟨(R (R Z509 u66 66) u90 90),(R u84 Z1440 84),(R u84 Z2692 84),Z3849⟩,⟨Z720,(R u98 Z1730 98),Z2972,(R Z3950 u107 107)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u40 Z2031 40),Z3337,Z4057⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4149,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1280,Z2375,Z3730⟩,⟨Z546,(R (R Z1499 u95 95) u125 125),Z2757,Z3885⟩,⟨Z792,Z1799,Z3086,(R Z3993 u103 103)⟩,⟨Z1065,(R u34 Z2131 34),Z3489,Z4075⟩⟩,⟨⟨⟨Z329,Z4167,Z329,Z329⟩,Z1349,(R (R Z2538 u81 81) u114 114),Z3769⟩,⟨Z612,Z1530,Z2870,Z3913⟩,⟨Z820,Z1875,Z3196,(R Z4023 u107 107)⟩,⟨Z1135,Z2179,Z3553,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4114 u107 107) u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1196,Z2242,Z3614⟩,⟨(R u65 Z434 65),Z1407,Z2655,Z3823⟩,⟨Z671,(R (R Z1657 u95 95) u128 128),Z2947,Z3936⟩,⟨(R u84 Z953 84),(R u40 Z2013 40),(R u63 Z3273 63),Z4045⟩⟩,⟨⟨⟨Z194,(R Z4132 u109 109),Z194,Z194⟩,Z1236,Z2329,Z3684⟩,⟨Z516,Z1455,(R (R Z2721 u55 55) u61 61),Z3860⟩,⟨(R u111 (R u79 Z754 79) 111),(R u98 Z1736 98),Z2990,Z3955⟩,⟨Z1023,Z2067,Z3422,Z4062⟩⟩,⟨⟨⟨Z275,Z4155,Z275,Z275⟩,(R (R Z1286 u81 81) u90 90),Z2448,Z3738⟩,⟨Z565,Z1503,Z2768,Z3900⟩,⟨Z796,(R u40 (R u34 Z1811 34) 40),(R Z3093 u59 59),Z4005⟩,⟨(R (R Z1074 u81 81) u86 86),(R u98 Z2145 98),Z3496,(R Z4079 u103 103)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3784⟩,⟨Z617,(R (R Z1548 u86 86) u90 90),(R Z2881 u55 55),Z3917⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1906 34) 40),(R Z3201 u61 61),Z4028⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3575,Z4097⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
