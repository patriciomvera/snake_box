import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119858445107246) (lf 90119) (lf 90119)) (lf 12684992683) (lf 63228026200147) (lf 2039991)) (node (node (lf 96216999387275) (lf 131955757547606) (lf 96216999387275) (lf 96216999387275)) (lf 16443220149) (lf 9150562459341049888920) (lf 3522857)) (node (lf 10330573028832560971784) (lf 68723839311901) (lf 958565) (lf 3408231)) (node (lf 1466531) (lf 7047028745) (lf 132507057873069) (lf 10939990040))) (node (node (node (lf 1543626759) (lf 12214640694) (lf 1543626759) (lf 1543626759)) (lf 96768768688270) (lf 7852433491) (lf 16712016057)) (node (node (lf 10035389090457605750792) (lf 131956428636256) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 100617327796375) (lf 1810525) (lf 3350935)) (node (lf 120407060603027) (lf 9298023808193998979228) (lf 15503777959) (lf 3457393)) (node (lf 100617059377319) (lf 7181393995) (lf 1657386792259289136) (lf 10469269532))) (node (node (node (lf 40133852274697) (lf 128655746220096) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783081) (lf 1540278906820018198) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 133056342933606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136901614297269) (lf 139103053766869) (lf 3359055)) (node (lf 10478164998020038606860) (lf 680003) (lf 132506789404841) (lf 3506553)) (node (lf 7046832169) (lf 14027432139) (lf 16443662563) (lf 136349911810076))) (node (node (node (lf 11476885643) (lf 15704342595) (lf 11476885643) (lf 11476885643)) (lf 12282405043) (lf 53332287234073) (lf 3490065)) (node (lf 10268893319) (lf 9150449853405433594008) (lf 15101305041) (lf 3440987)) (node (lf 1843353) (lf 1876181) (lf 129758144512202) (lf 100065222246416)) (node (lf 11745468587) (lf 7583965257) (lf 68727329169461) (lf 1876003)))) (node (node (node (node (lf 9518817198302440800262) (lf 126455514972206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906349229) (lf 50033618214931) (lf 1892567)) (node (node (lf 11745222795) (lf 123159932829786) (lf 11745222795) (lf 11745222795)) (lf 31339772796951) (lf 1558296054712647754) (lf 3309867)) (node (lf 14564139161) (lf 12953559213) (lf 2007269) (lf 3211625)) (node (lf 1417379) (lf 15638012103) (lf 139104396091565) (lf 10201096216))) (node (node (node (lf 9597689991) (lf 131953610063926) (lf 9597689991) (lf 9597689991)) (lf 35737416622097) (lf 16443416787) (lf 68727329366077)) (node (node (lf 1204243) (lf 15435874405) (lf 1204243) (lf 1204243)) (lf 1515577) (lf 68725718605909) (lf 3522881)) (node (lf 14698111123) (lf 174826644226094) (lf 62129454243913) (lf 3359091)) (node (lf 100617059360903) (lf 129207314784459) (lf 132506990739664) (lf 105563585773596))) (node (node (node (lf 900812294652559497) (lf 138551351017536) (lf 900812294652559497) (lf 900812294652559497)) (lf 132504104607919) (lf 14430134423) (lf 3260675)) (node (node (lf 954848893111279762) (lf 133056611369066) (lf 954848893111279762) (lf 954848893111279762)) (lf 101717107875993) (lf 123709890928797) (lf 3490127)) (node (lf 8117414155484147122316) (lf 1728707) (lf 136904835670185) (lf 3375485)) (node (lf 11879653543) (lf 15906513101) (lf 134706483585203) (lf 12214255651))) (node (node (node (lf 24740957888523) (lf 16241279043) (lf 24740957888523) (lf 24740957888523)) (lf 16308953267) (lf 136903762043093) (lf 3522841)) (node (lf 14429642899) (lf 12685041835) (lf 63229100089443) (lf 3318163)) (node (lf 12953297049) (lf 6912811079) (lf 1062978719843958954) (lf 117657408552976)) (node (lf 11745452171) (lf 7583965201) (lf 139104664576213) (lf 15436374118)))) (node (node (node (node (lf 1597575) (lf 136351119769646) (lf 1597575) (lf 1597575)) (lf 3154436111) (lf 120410819158163) (lf 2039929)) (node (node (lf 44531361898509) (lf 128657491050586) (lf 44531361898509) (lf 44531361898509)) (lf 3691307031) (lf 121510733439179) (lf 3162419)) (node (lf 50029725442059) (lf 16980091061) (lf 57731273252903) (lf 3441003)) (node (lf 1876137) (lf 15638143177) (lf 9298226494919463764140) (lf 123155503644696))) (node (node (node (lf 13355835527) (lf 12885450816) (lf 13355835527) (lf 13355835527)) (lf 62125695672337) (lf 16443482325) (lf 1711436585126035516)) (node (node (lf 10403094675) (lf 16107044965) (lf 10403094675) (lf 10403094675)) (lf 31339772715033) (lf 68725718605853) (lf 3293509)) (node (lf 14698111123) (lf 106115557171377) (lf 66528037642313) (lf 3539315)) (node (lf 6715398561535624495238) (lf 1053954476615417994) (lf 1085497268139327664) (lf 119857237147676))) (node (node (node (lf 5033287691) (lf 14631329882) (lf 5033287691) (lf 5033287691)) (lf 106114751733905) (lf 53332287348809) (lf 3449251)) (node (node (lf 47830433718291) (lf 136355548954736) (lf 47830433718291) (lf 47830433718291)) (lf 136902151184565) (lf 9298167940976408625308) (lf 3359063)) (node (lf 10403111055) (lf 1646787) (lf 59930565173323) (lf 3473789)) (node (lf 11879653513) (lf 183623811153990) (lf 2007157) (lf 1597475))) (node (node (node (lf 918820095555379338) (lf 16912449603) (lf 918820095555379338) (lf 918820095555379338)) (lf 3825639475) (lf 123709622509721) (lf 3522845)) (node (lf 7896026202252887867526) (lf 103366039781530) (lf 133606435250403) (lf 3473761)) (node (lf 1008911880117485712) (lf 127008023044231) (lf 68726792478797) (lf 126453501706256)) (node (lf 8633859947400709554314) (lf 132506252353741) (lf 139104664330421) (lf 16241680498)))) (node (node (node (node (lf 1335443) (lf 13087719478) (lf 1335443) (lf 1335443)) (lf 97318524477583) (lf 8929206034056162730178) (lf 1693419988130136120)) (node (node (lf 44533509398541) (lf 138553095848026) (lf 44533509398541) (lf 44533509398541)) (lf 12416639155) (lf 120960977617050) (lf 3522871)) (node (lf 10537361547) (lf 106115557138589) (lf 1612345298024710182) (lf 3285391)) (node (lf 1026919682631073954) (lf 1663051) (lf 62129454063665) (lf 131951596797976))) (node (node (node (lf 7305658333200028598407) (lf 123158187999296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 91880723694654925561987088) (lf 47834326425623) (lf 139104597410012)) (node (node (lf 14161207443) (lf 16644874360) (lf 14161207443) (lf 14161207443)) (lf 66524816023577) (lf 123709890978005) (lf 3162443)) (node (lf 51129237069845) (lf 106115490054320) (lf 108807751456828358694338600) (lf 3408249)) (node (lf 1384489) (lf 6241755211) (lf 1666395641519816786) (lf 126454307012636))) (node (node (node (lf 13624254603) (lf 1597541) (lf 13624254603) (lf 13624254603)) (lf 8855234388183685070992) (lf 66526426882073) (lf 3383707)) (node (node (lf 47832446984211) (lf 138555109113976) (lf 47832446984211) (lf 47832446984211)) (lf 136902151184537) (lf 193520556802128) (lf 3490135)) (node (lf 1581213) (lf 1745097) (lf 1630361895557480490) (lf 85771570872336)) (node (lf 8560118009301034123400) (lf 1712209) (lf 68727329415253) (lf 14630469667))) (node (node (node (lf 1140973575) (lf 14362124374) (lf 1140973575) (lf 1140973575)) (lf 16443154611) (lf 123709622493337) (lf 3309861)) (node (lf 10330428896601853558792) (lf 11946770586) (lf 1876069) (lf 3162467)) (node (lf 417827) (lf 1035945575395639430) (lf 68727060930605) (lf 136349106503696)) (node (lf 7315234859) (lf 1080978823225868432) (lf 9298276040562678857908) (lf 105564793733166))))) (node (node (node (node (node (lf 286727) (lf 123156980039726) (lf 286727) (lf 286727)) (lf 15906218155) (lf 50033483997203) (lf 1990887)) (node (node (lf 9731956871) (lf 133055269191766) (lf 9731956871) (lf 9731956871)) (lf 9002857885867424759956) (lf 9150593986187843141784) (lf 3162411)) (node (lf 12416393367) (lf 68723570810909) (lf 1876195) (lf 3424615)) (node (lf 1859747) (lf 99135754527527676485877768) (lf 139104127639757) (lf 95667712540696))) (node (node (node (lf 4764852231) (lf 15369420854) (lf 4764852231) (lf 4764852231)) (lf 96768768655502) (lf 102762974726248130400632852) (lf 16711884985)) (node (node (lf 11879456911) (lf 133055940280416) (lf 11879456911) (lf 11879456911)) (lf 12282388647) (lf 53332555817045) (lf 3375425)) (node (lf 10537361547) (lf 532535) (lf 1044962122311188646) (lf 3482023)) (node (lf 96218610196615) (lf 6107521035) (lf 132507057856721) (lf 10940022812))) (node (node (node (lf 110512261177481) (lf 131954281152576) (lf 110512261177481) (lf 110512261177481)) (lf 97318524493969) (lf 14564384979) (lf 3187075)) (node (node (lf 15944596496403) (lf 136354877866086) (lf 15944596496403) (lf 15944596496403)) (lf 106115288719529) (lf 139103053766861) (lf 3408207)) (node (lf 10478164998020038557708) (lf 811075) (lf 136905372803273) (lf 3539321)) (node (lf 7046897705) (lf 14832738507) (lf 16443662547) (lf 138548935098396))) (node (node (node (lf 13624369291) (lf 15705071722) (lf 13624369291) (lf 13624369291)) (lf 12148170899) (lf 66526963769369) (lf 3522833)) (node (lf 12282175639) (lf 9150418326558640242840) (lf 15101272273) (lf 3473755)) (node (lf 1581201) (lf 1026937276964864194) (lf 129758144512170) (lf 105562780467216)) (node (lf 129204361732267) (lf 5436416017) (lf 112434528969722038816768052) (lf 1335397)))) (node (node (node (node (lf 1138823) (lf 128654538260526) (lf 1138823) (lf 1138823)) (lf 8707709976289488486540) (lf 63227757748243) (lf 1892535)) (node (node (lf 11745222791) (lf 14630559834) (lf 11745222791) (lf 11745222791)) (lf 3825655847) (lf 1558296054712647706) (lf 3326251)) (node (lf 7969822186296669536392) (lf 12953559197) (lf 1892455) (lf 3309929)) (node (lf 1482915) (lf 14564335817) (lf 139104127393965) (lf 13087473688))) (node (node (node (lf 11208302727) (lf 133053121708086) (lf 11208302727) (lf 11208302727)) (lf 62126769446959) (lf 14832836821) (lf 1711436585663037532)) (node (node (lf 1812127763) (lf 15436914790) (lf 1812127763) (lf 1812127763)) (lf 31339772813337) (lf 51133398294557) (lf 3547567)) (node (lf 1269899) (lf 1581121) (lf 62129454243881) (lf 3391859)) (node (lf 127005875364007) (lf 120410282221707) (lf 132506990739632) (lf 10469531676))) (node (node (node (lf 1138699) (lf 14362001475) (lf 1138699) (lf 1138699)) (lf 132503030849681) (lf 972895731106496662) (lf 3293443)) (node (node (lf 954862087519273109) (lf 136355146301546) (lf 954862087519273109) (lf 954862087519273109)) (lf 136901614297257) (lf 139103322218701) (lf 3539279)) (node (lf 1269911) (lf 1859779) (lf 9150666052579048063144) (lf 3391869)) (node (lf 12416524455) (lf 15906611405) (lf 16309313715) (lf 12215148598))) (node (node (node (lf 24740957921293) (lf 16241942642) (lf 24740957921293) (lf 24740957921293)) (lf 16308920467) (lf 119311441764505) (lf 3244315)) (node (lf 12282159239) (lf 12685041819) (lf 106993846205060452603936802) (lf 3375457)) (node (lf 12953297041) (lf 6912925767) (lf 129207784521898) (lf 119856431841296)) (node (lf 15772016811) (lf 62128917192781) (lf 139104664576181) (lf 15704342563)))) (node (node (node (node (lf 1204363) (lf 138550143057966) (lf 1204363) (lf 1204363)) (lf 11142049619144025096206) (lf 133605361377491) (lf 66528306077785)) (node (node (lf 26939175854089) (lf 131956025983066) (lf 26939175854089) (lf 26939175854089)) (lf 11437233557518980268054) (lf 121510733439131) (lf 3195187)) (node (lf 1270030489893355530) (lf 12684992669) (lf 1612345848116297798) (lf 3457387)) (node (lf 1482925) (lf 14564270217) (lf 9298240007367613317292) (lf 15369175064))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (lf 35737416572945) (lf 14832803989) (lf 139104664527069)) (node (node (lf 14161191059) (lf 16108003440) (lf 14161191059) (lf 14161191059)) (lf 66524279136297) (lf 53332555767837) (lf 3342661)) (node (lf 14698111115) (lf 12953559225) (lf 66528037642281) (lf 3342709)) (node (lf 8486285992611741450374) (lf 1053962173196812426) (lf 1990771) (lf 123155772080156))) (node (node (node (lf 2885902347) (lf 15033172035) (lf 2885902347) (lf 2885902347)) (lf 132504104607913) (lf 66526963769431) (lf 3482023)) (node (node (lf 30238247673863) (lf 138554572243056) (lf 30238247673863) (lf 30238247673863)) (lf 136901614280857) (lf 1843297) (lf 3408215)) (node (lf 10335993998) (lf 1679555) (lf 1630362445917470794) (lf 3506557)) (node (lf 15637815465) (lf 183623811153934) (lf 68727597867123) (lf 1335363))) (node (node (node (lf 918828892453707914) (lf 16913031292) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852171315) (lf 136903762043081) (lf 3178789)) (node (lf 48929945346069) (lf 12617924778) (lf 8634112179769926238370) (lf 3490145)) (node (lf 1335331) (lf 1035945575462789314) (lf 68726792478765) (lf 128652524994576)) (node (lf 1417261) (lf 132506252353737) (lf 9298276040563618513076) (lf 16644333688)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 96218744414351) (lf 8043744303020015894674) (lf 1693419987324829752)) (node (node (lf 44533509398537) (lf 15369764960) (lf 44533509398537) (lf 44533509398537)) (lf 101717107859607) (lf 120960977551514) (lf 3162431)) (node (lf 1286299) (lf 139101174472885) (lf 128108608643239) (lf 3375473)) (node (lf 1368103) (lf 6107537483) (lf 1657386792527921232) (lf 133051108442136))) (node (node (node (lf 1122313) (lf 12885729344) (lf 1122313) (lf 1122313)) (lf 106114751783085) (lf 1540279456911474758) (lf 139104597409980)) (node (node (lf 12013756563) (lf 16913309820) (lf 12013756563) (lf 12013756563)) (lf 66524279021593) (lf 123709890977997) (lf 3391821)) (node (lf 51129237069837) (lf 1597507) (lf 108807751488355205353373736) (lf 3424633)) (node (lf 3288670247) (lf 6241787981) (lf 1666395641519816754) (lf 128653330300956))) (node (node (node (lf 10403045515) (lf 1876163) (lf 10403045515) (lf 10403045515)) (lf 8855301943827363070096) (lf 66526963769429) (lf 3358987)) (node (lf 47832446984199) (lf 136901614182553) (lf 193520556769360) (lf 3539287)) (node (lf 1843357) (lf 1876169) (lf 130307900334283) (lf 9663963152)) (node (lf 1400875) (lf 7583965261) (lf 68727329415221) (lf 14631067738))) (node (node (node (lf 3154255887) (lf 15369683030) (lf 3154255887) (lf 3154255887)) (lf 12685090997) (lf 136904298930377) (lf 3326245)) (node (lf 10330573011789929414664) (lf 1548349) (lf 827491) (lf 3309923)) (node (lf 811043) (lf 1646665) (lf 68726792233005) (lf 138548129792016)) (node (lf 4094042157) (lf 1728595) (lf 2040051) (lf 11677491246))))) (node (node (node (node (node (lf 548871) (lf 11677769774) (lf 548871) (lf 548871)) (lf 12685025453) (lf 63227623530515) (lf 1990871)) (node (node (lf 96216999387271) (lf 136353804124246) (lf 96216999387271) (lf 96216999387271)) (lf 1499191) (lf 9150593986187708924056) (lf 3195179)) (node (lf 14563877015) (lf 68723570745373) (lf 1908965) (lf 3457383)) (node (lf 335907) (lf 14027399367) (lf 139104127639725) (lf 100065759117336))) (node (node (node (lf 2617434119) (lf 126456051843126) (lf 2617434119) (lf 2617434119)) (lf 96218677297294) (lf 14564368595) (lf 1121530463204868280)) (node (node (lf 14026940559) (lf 136354475212896) (lf 14026940559) (lf 14026940559)) (lf 12282388631) (lf 68725987057755) (lf 3408193)) (node (lf 14698127515) (lf 532527) (lf 1908841) (lf 3506545)) (node (lf 127005338443943) (lf 7181262859) (lf 132507057856689) (lf 95667980976156))) (node (node (node (lf 900803498022609030) (lf 133053792796736) (lf 900803498022609030) (lf 900803498022609030)) (lf 132503030849705) (lf 14564384967) (lf 3195139)) (node (node (lf 29139004497941) (lf 138553901154406) (lf 29139004497941) (lf 29139004497941)) (lf 106115288719513) (lf 139103053766813) (lf 3440975)) (node (lf 14832345243) (lf 1630403) (lf 136905372803241) (lf 3187075)) (node (lf 7046766601) (lf 15906480331) (lf 16443662515) (lf 11677319203))) (node (node (node (lf 13624500363) (lf 16107044931) (lf 13624500363) (lf 13624500363)) (lf 16308936883) (lf 66526426767385) (lf 3326231)) (node (lf 118209782161559) (lf 9150449853405433495704) (lf 123709823844560) (lf 3490139)) (node (lf 1843345) (lf 1630279) (lf 1062978719843958954) (lf 9664225296)) (node (lf 11611234443) (lf 7584096337) (lf 112434676543674628493180980) (lf 1876131)))) (node (node (node (node (lf 1204359) (lf 131953073193006) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 63228026183699) (lf 1761463)) (node (node (lf 783705509597364358) (lf 15369715802) (lf 783705509597364358) (lf 783705509597364358)) (lf 3825655831) (lf 1558296054712582170) (lf 3522863)) (node (lf 1269787) (lf 16980123837) (lf 57731273482311) (lf 3359083)) (node (lf 1417385) (lf 15638077641) (lf 9298240007368016167116) (lf 117657945423896))) (node (node (node (lf 10134610055) (lf 136351656640566) (lf 10134610055) (lf 10134610055)) (lf 62125695688721) (lf 16443449557) (lf 1711436585663037500)) (node (node (lf 3422740499) (lf 15704342629) (lf 3422740499) (lf 3422740499)) (lf 35737953558553) (lf 68725718605901) (lf 3178821)) (node (lf 14698111115) (lf 4362575929) (lf 66527500755017) (lf 3424627)) (node (lf 127005338427527) (lf 129207314768011) (lf 132506990543024) (lf 13087506460))) (node (node (node (lf 1812062219) (lf 14362894422) (lf 1812062219) (lf 1812062219)) (lf 106114751766673) (lf 1777753) (lf 3326211)) (node (node (lf 1237015) (lf 138554169589866) (lf 1237015) (lf 1237015)) (lf 136901614297241) (lf 8265136760400524181660) (lf 3391829)) (node (lf 1269903) (lf 827469) (lf 9150634525732254580904) (lf 3416479)) (node (lf 15637749927) (lf 8707854109071898132620) (lf 16309182643) (lf 12885426211))) (node (node (node (lf 42333143965709) (lf 16643981379) (lf 42333143965709) (lf 42333143965709)) (lf 8929043885775664726162) (lf 123709622509769) (lf 3277083)) (node (lf 14429642887) (lf 12684976283) (lf 106994141352965631956762658) (lf 3408225)) (node (lf 12953264273) (lf 5839052807) (lf 1941613) (lf 123154966773776)) (node (lf 129204361715851) (lf 62128917192777) (lf 134706483601589) (lf 15704809578)))) (node (node (node (node (lf 1335435) (lf 105565330604086) (lf 1335435) (lf 1335435)) (lf 97318524510375) (lf 120410953375891) (lf 1693419988130267224)) (node (node (lf 44531361898505) (lf 133055537627226) (lf 44531361898505) (lf 44531361898505)) (lf 101717107957927) (lf 121510733373595) (lf 3277107)) (node (lf 1270064574753816586) (lf 16980091053) (lf 1612345848116297766) (lf 3506539)) (node (lf 1876141) (lf 15638012041) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 13355901063) (lf 117660629778496) (lf 13355901063) (lf 13355901063)) (lf 62125695639569) (lf 16443416725) (lf 139104664395965)) (node (node (lf 10403111059) (lf 16241279077) (lf 10403111059) (lf 10403111059)) (lf 66524279136281) (lf 53332555702301) (lf 3375433)) (node (lf 1286173) (lf 12953559217) (lf 62129453998121) (lf 3252619)) (node (lf 8486322021408760414342) (lf 1679437) (lf 64329148555347) (lf 10469810204))) (node (node (node (lf 5033517067) (lf 15033983072) (lf 5033517067) (lf 5033517067)) (lf 132503030800529) (lf 53332287348761) (lf 3514795)) (node (node (lf 47830433718279) (lf 136355683172466) (lf 47830433718279) (lf 47830433718279)) (lf 106115288604825) (lf 1585320401323098192) (lf 3424599)) (node (lf 1286297) (lf 1745091) (lf 1630362445917470762) (lf 3383707)) (node (lf 12416524425) (lf 183623811121166) (lf 66528306159701) (lf 1597603))) (node (node (node (lf 1171471) (lf 119861129461846) (lf 1171471) (lf 1171471)) (lf 12416622771) (lf 119311441666201) (lf 3195173)) (node (lf 48929945346057) (lf 12617924762) (lf 8929260084949279064226) (lf 3514795)) (node (lf 319523) (lf 963880284776317062) (lf 59930564993069) (lf 131951059927056)) (node (lf 3288703019) (lf 132506252353681) (lf 9150688575524852891828) (lf 16912769148)))) (node (node (node (node (lf 873787397950750854) (lf 119858981978166) (lf 873787397950750854) (lf 873787397950750854)) (lf 792729753094504590) (lf 8929188018558074372242) (lf 16712114361)) (node (node (lf 10035244958226898321416) (lf 126458870415456) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12416639143) (lf 990912328639266970) (lf 3211583)) (node (lf 14698127515) (lf 106115557073053) (lf 15638257831) (lf 3408241)) (node (lf 56628540153895) (lf 7181279307) (lf 1657386792527921200) (lf 136349643374616))) (node (node (node (lf 13745036271623) (lf 15369502784) (lf 13745036271623) (lf 13745036271623)) (lf 97318524526737) (lf 1540279456911474710) (lf 139104597278908)) (node (node (lf 14161240211) (lf 128658296356966) (lf 14161240211) (lf 14161240211)) (lf 106115288719541) (lf 139103322218715) (lf 3440973)) (node (lf 10478164980977407000588) (lf 581699) (lf 136905372803303) (lf 3449251)) (node (lf 3825541159) (lf 7315529805) (lf 1666395641519685682) (lf 131951865233436))) (node (node (node (lf 11476787339) (lf 15435874371) (lf 11476787339) (lf 11476787339)) (lf 1466419) (lf 53332287332377) (lf 3211535)) (node (lf 10256632912558071889926) (lf 7084382990303170461848) (lf 1585320401323098192) (lf 3359067)) (node (lf 1253521) (lf 1745101) (lf 130307900334251) (lf 10939924496)) (node (lf 10994466657705893576714) (lf 5436448785) (lf 68727597867093) (lf 15033172003))) (node (node (node (lf 9961448974183116652550) (lf 126458199326806) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 16443187381) (lf 9150593986187843240136) (lf 3211559)) (node (lf 10330573028832560988180) (lf 35738221977629) (lf 860261) (lf 3342691)) (node (lf 1368227) (lf 7047028807) (lf 139104396091627) (lf 85772107743256)) (node (lf 7315267629) (lf 50033618231379) (lf 2040039) (lf 13087653934))))) (node (node (node (node (node (lf 548883) (lf 15369355310) (lf 548883) (lf 548883)) (lf 15906250925) (lf 63228026216531) (lf 1990839)) (node (node (lf 11745239183) (lf 138552827412566) (lf 11745239183) (lf 11745239183)) (lf 3825655859) (lf 1794139) (lf 3244331)) (node (lf 12416393365) (lf 12953559221) (lf 1941733) (lf 3506535)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 139104396091597) (lf 105563317338136))) (node (node (node (lf 4764917767) (lf 128655075131446) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 14832804051) (lf 2072701)) (node (node (lf 7674638247921714299016) (lf 138553498501216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 828762948696850582) (lf 53332555816989) (lf 3506497)) (node (lf 1269907) (lf 450607) (lf 66528037642343) (lf 3539313)) (node (lf 100616656707719) (lf 99740291233316286277107722) (lf 132507057660081) (lf 100066027552796))) (node (node (node (lf 900812294115631238) (lf 136352327729216) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751783057) (lf 14564384919) (lf 3227907)) (node (node (lf 46731190542357) (lf 131957099724906) (lf 46731190542357) (lf 46731190542357)) (lf 136902151184567) (lf 139103322218709) (lf 3457359)) (node (lf 14832607389) (lf 1663171) (lf 132506789159081) (lf 3219847)) (node (lf 89464347826477860678582280) (lf 14832771277) (lf 134706483716275) (lf 11678277678))) (node (node (node (lf 15944059559947) (lf 16107724912) (lf 15944059559947) (lf 15944059559947)) (lf 12282388627) (lf 123709622509781) (lf 3473689)) (node (lf 12282159251) (lf 9150449853405299277976) (lf 1859683) (lf 3539291)) (node (lf 1843393) (lf 5839069255) (lf 129758144315562) (lf 13087408144)) (node (lf 15772000427) (lf 6510223377) (lf 139104933028083) (lf 15435874339)))) (node (node (node (node (lf 1335431) (lf 133052584837166) (lf 1335431) (lf 1335431)) (lf 26941189349391) (lf 133605361361107) (lf 1117025763931635894)) (node (node (lf 1187857) (lf 126458467762266) (lf 1187857) (lf 1187857)) (lf 3691405351) (lf 1558295504352788506) (lf 3211569)) (node (lf 50029725442067) (lf 12685058205) (lf 57731273482279) (lf 3391851)) (node (lf 1482921) (lf 14027399305) (lf 8855504637150434525356) (lf 119856968712216))) (node (node (node (lf 11208351879) (lf 138550679928886) (lf 11208351879) (lf 11208351879)) (lf 35737416605713) (lf 14564368533) (lf 1711436585662906428)) (node (node (lf 5570256915) (lf 15705350250) (lf 5570256915) (lf 5570256915)) (lf 66524816023607) (lf 51133398229021) (lf 3195205)) (node (lf 1794203) (lf 1441187618913452080) (lf 66527500754985) (lf 3506547)) (node (lf 127005875298439) (lf 981896882577490058) (lf 132506722107568) (lf 117658213859356))) (node (node (node (lf 2885804043) (lf 14630469699) (lf 2885804043) (lf 2885804043)) (lf 132504104607917) (lf 48934106603545) (lf 3350935)) (node (node (lf 30238247673875) (lf 133057014022256) (lf 30238247673875) (lf 30238247673875)) (lf 106115288703129) (lf 9298154428528259072156) (lf 3424597)) (node (lf 1237135) (lf 11953940565911115726914) (lf 1925227) (lf 3441021)) (node (lf 12416589993) (lf 5436432455) (lf 1099011914909499570) (lf 12886237248))) (node (node (node (lf 774704907479523466) (lf 16644595832) (lf 774704907479523466) (lf 774704907479523466)) (lf 1482805) (lf 136904298930391) (lf 3375389)) (node (lf 14429905047) (lf 12013887643) (lf 106994141370980030466244642) (lf 3440993)) (node (lf 15101075609) (lf 6912794631) (lf 68727060930667) (lf 15369109520)) (node (lf 15771984011) (lf 62128917192721) (lf 139104933028021) (lf 16107462768)))) (node (node (node (node (lf 1597579) (lf 12214362166) (lf 1597579) (lf 1597579)) (lf 97318524510351) (lf 133605361344659) (lf 1693419988130267192)) (node (node (lf 26939175837705) (lf 136354072559706) (lf 26939175837705) (lf 26939175837705)) (lf 101717107957911) (lf 120960977617098) (lf 3309875)) (node (lf 10537361555) (lf 16980091037) (lf 1612345848116068390) (lf 3539307)) (node (lf 1876149) (lf 8560262142083443769480) (lf 62129722695729) (lf 128653061865496))) (node (node (node (lf 13356032135) (lf 119859653066816) (lf 13356032135) (lf 13356032135)) (lf 62126769446929) (lf 1761367) (lf 139104127525053)) (node (node (lf 12013723795) (lf 16242221170) (lf 12013723795) (lf 12013723795)) (lf 35737953443865) (lf 68725987057693) (lf 3457353)) (node (lf 33537051025429) (lf 12953526449) (lf 108807456308923179341512744) (lf 3375481)) (node (lf 8486322024707295297670) (lf 5436448843) (lf 64329148424243) (lf 15369207836))) (node (node (node (lf 80396297311661228071944203) (lf 1876035) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 7084346957107568115856) (lf 48934106505241) (lf 3547567)) (node (node (lf 47832447000599) (lf 138554706460786) (lf 47832447000599) (lf 47832447000599)) (lf 136902151184553) (lf 193520556802136) (lf 3473751)) (node (lf 1286289) (lf 1679561) (lf 1630362445917274154) (lf 83572547584016)) (node (lf 15637881001) (lf 183623408467982) (lf 66528306159669) (lf 14362632278))) (node (node (node (lf 1140973579) (lf 123159664394326) (lf 1140973579) (lf 1140973579)) (lf 12685058227) (lf 136904298930389) (lf 3227941)) (node (lf 48932092846089) (lf 12617859226) (lf 8929278099347788546210) (lf 3539297)) (node (lf 352291) (lf 1035937878814244998) (lf 68727060930637) (lf 133050571571216)) (node (lf 4094009387) (lf 1008921229187940496) (lf 9298262528114529304756) (lf 100067235512366)))) (node (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 96768768688294) (lf 8929206032956583854226) (lf 16712016089)) (node (node (lf 10035389073414974177288) (lf 128657893703776) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12416639127) (lf 120410617757850) (lf 3277119)) (node (lf 10537361555) (lf 139101174472877) (lf 15504007335) (lf 3441009)) (node (lf 88858040197222780681601030) (lf 58829040082955) (lf 1657386792527724592) (lf 138548666662936))) (node (node (node (lf 22541666230281) (lf 126456722931776) (lf 22541666230281) (lf 22541666230281)) (lf 132503030849709) (lf 1540279456911376406) (lf 139104060407996)) (node (node (lf 14161436819) (lf 131956831289446) (lf 14161436819) (lf 14161436819)) (lf 101717107974297) (lf 123709890977949) (lf 3457357)) (node (lf 10478164998020038606868) (lf 614467) (lf 132506789404873) (lf 3473785)) (node (lf 7046766631) (lf 100344827939109294114947084) (lf 1666395090623021106) (lf 133051376877596))) (node (node (node (lf 13624270987) (lf 15436636262) (lf 13624270987) (lf 13624270987)) (lf 11289650596080848748562) (lf 66526963769417) (lf 3375377)) (node (lf 10268893331) (lf 9150449853405433594024) (lf 15101305049) (lf 3391835)) (node (lf 1581209) (lf 1876173) (lf 130307900137643) (lf 95667175669776)) (node (lf 10994736874783114616866) (lf 6510223433) (lf 68727597867061) (lf 15033720928))) (node (node (node (lf 9731956875) (lf 128657222615126) (lf 9731956875) (lf 9731956875)) (lf 12685058197) (lf 9150593986187843240088) (lf 3309863)) (node (lf 10330573028832560988168) (lf 35738221912093) (lf 893029) (lf 3359079)) (node (lf 1400995) (lf 4899528713) (lf 132507057873101) (lf 10200834072)) (node (lf 11879686315) (lf 63227757764691) (lf 2040023) (lf 117659421818926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236e3b6822d1005 0x237611682370ff1 0x23743af822b0ec5 0x237e1f283d091bb) (w 0x238619e83430a25 0x1682471c38b06c5 0x1d5437f48e591ba 0x2292473c6a30dff)) (q (w 0x1e52474c89d0a4e 0x118c3cc48eb88c6 0x1aa2476c8d11142 0x23ac44e46a98cae) (w 0x1cf439d48eb9186 0x23c639e871e91df 0x11d41b148f38e76 0xc9419187f688eb))) (q (q (w 0x23de39e86ee91eb 0x23ee26d88f98e76 0x149c30a48fd8c32 0x22fc1f7877091ff) (w 0x1c1632987049203 0xf0447149038a32 0x241e3aa871a920b 0x198232ac6550e81)) (q (w 0x7ac11246618dea 0x224c25387bc9213 0x24361f784da9217 0x1eba472c52711c9) (w 0x21d43c684a702aa 0x136c26c845308c6 0x604135801c921f 0x1a463a286909223)))) (q (q (q (w 0x1672489c0ef02a5 0xdda48ac61b11e6 0x80c31d4917870a 0x12f442449198402) (w 0x158248dc8371072 0xc2c424491d8afa 0x24861678198923f 0x1bb248fc317123d)) (q (w 0x72491c74b0e9a 0x72492c84d0fae 0x1fdc40c87cb0112 0x24a632c8748924f) (w 0x1b1a495c6f50de5 0x1bd436446c78e46 0x24be3aa86dc925b 0x1f6c00e49318dd6))) (q (q (w 0x24bc3a447db90a2 0x1fd4439801c9267 0x20cc3e7801c926b 0x1f7c42a801c8f9f) (w 0xd3c32786b28fbf 0x131c1b149378cf6 0xb5449049398996 0x11ae23584749243)) (q (w 0x7223ac7e50039 0x125a096c129025a 0x18623f2c3470692 0x142431c46558caa) (w 0x1cf436a493b8a0e 0x24fe3aa86d0927b 0x186421f89418e6e 0x20643e5801c9287))))) (q (q (q (q (w 0x195e32b868c8f97 0x1b1232ac6550db1 0xabc442468d927a 0xd8a4a2c8351036) (w 0x114c41644c38986 0x1baa4a3c81f1036 0x1d343a54949927e 0x20e415788a49297)) (q (w 0x9040cc494d903e 0x21ec3eb87ff060e 0x1fd4490494f840a 0x2546184830d1176) (w 0x1fd4409823b0331 0x90440949539176 0x1f5c0cc495392a6 0x1ab41a747d790f6))) (q (q (w 0x5fc0c082f292ab 0x141c284863a92af 0x24864ab892112b3 0x1fd645d87f50331) (w 0x255e16782d51242 0x193e0c3864f0cf5 0x126233dc6d1087d 0xc3417a495b8172)) (q (w 0x257e097815292bb 0x4bc09581270fb5 0x258e0f5821e92c3 0x4ac4b2c08902a5) (w 0x25a619387f892cf 0x25ae09581270039 0x207a4b6c1eb0acd 0xce24b7c8390646)))) (q (q (q (w 0x248c26e49718492 0x24a649486c092e7 0x1bac4bac7550d81 0x1b7a4bcc3d512ef) (w 0x25ee36986df8e9a 0x1cf4362497d8916 0x26060d5822492ff 0x260e4608407111d)) (q (w 0x26163d283011025 0x261e3e387fd0039 0x16ba4c4c4e9113d 0x5f40d9498b922e) (w 0x16ac1c6854c8367 0x904111498d8b5a 0x984179498f8342 0xe442d74991860e))) (q (q (w 0x194c39049938716 0x1ffc22988108ca7 0x229c2588888932b 0x8242b349978f66) (w 0x174c30c49998402 0x26763aa870c9337 0xb86172818f05c1 0xb960c6819305c5)) (q (w 0x1c32396c73d0e59 0x1d54394499f920e 0x26862b685aa8e53 0x16bc2d583c90b21) (w 0xc824d1c19103ae 0x64c16f49a584f6 0x73c12b49a7831a 0xd141a4844a84af)))))) (q (q (q (q (q (w 0x26ae47c84dc9353 0x155a4d6c7370c35 0x1d3a4d7c59f133e 0x194639d862f0ca2) (w 0x26c63bb86050ed1 0xbd24d9c5070b21 0x1ce24dac27504f6 0x1d1432047399296)) (q (w 0x61c0048673136f 0x26ee2ea86189373 0x1caa4dec4630c31 0x1ca439b472b8e9a) (w 0x1e424e0c5bb137f 0x22944a6815f056a 0x1824442494d850a 0x17fc43e49c39186))) (q (q (w 0x220a4e1c9c30bfa 0x22124e2c5fb0bfe 0x27164e288d50c0a 0x271e40d86071105) (w 0x271c30686051055 0x190c3208008938f 0xc240ff83388c83 0x1c342aa464383e2)) (q (w 0x252c38e470d8cb2 0x4a44ad81528e3b 0x27262e985bc92b7 0x8924e5c42709a1) (w 0x1e724e6c17d02fe 0x1fe2156c2ad055e 0x1262157c7f7055e 0xad44de49cf825e)))) (q (q (q (w 0x26ae23189ab13a3 0x13d24e9c0cd02a5 0x18aa4eac1830a06 0x18c2b549d7896e) (w 0x174c45149d980c2 0x276e2ff8605114a 0x16ac2d6838d07ed 0x17402f856a93bb)) (q (w 0x278647c861a93bf 0x149c30d44dd89ba 0x27962be856293c7 0x18e2483c9070d81) (w 0x7ac11049e78ba2 0xe4c0e8804893d3 0x16824f5c4450072 0x17fc40d49ed87de))) (q (q (w 0x17ec27a49ef8c02 0x182c27a49f18bfa 0x130426149f38c0e 0x27d620a849e8987) (w 0x279a4fbc42d0be9 0x12624f3c5b90ada 0x1c8c38949f98262 0x80c103822093f7)) (q (w 0x804102822093fb 0x27f64fe863f13ff 0x6d2500c1c90441 0x88411281c90066) (w 0x1c3e3a6870e9407 0x11260a98449093d 0x28162b685d10c75 0x251415a815f0f19))))) (q (q (q (q (w 0x10a420e4a07850a 0x282e16183389413 0x2712506c5a70b1d 0xbe24e2c9c309d2) (w 0x15b42a94a0f825e 0x284e218863e9423 0x28561a38349093d 0x13761f7852709b9)) (q (w 0x18f235cc7450d71 0x8a43ba4a17861a 0x8a6106822b101a 0x1c6a115c56f0c61) (w 0xad44234a19927e 0x15b431f88489437 0x287e2b7859e943b 0xd8a510c73d0e05))) (q (q (w 0x13a428c4a238976 0x289e26f8498944b 0x16a42d681d30a99 0x119c23683629453) (w 0x11ee23d83629457 0x112a4dfc9bf0c31 0x17f44234a2d9456 0x28c60c682e6945f)) (q (w 0x28b61e184911459 0x28b6516814d0931 0x1862511c4b91445 0x279c2a94a3388b2) (w 0x7b60f6822493cf 0x1e063c587810039 0x196632c87490c61 0xd3c00489b70d59)))) (q (q (q (w 0x28d6020803d136f 0x3f407f80c70186 0x18d414085f8946f 0xfce1f983628c6b) (w 0xbda51cc26905f1 0x24dc0c34a3b8612 0x28f62168638926f 0xd8a279c50309e5)) (q (w 0xdd2021c1910086 0x1bd43924a3f870e 0x290e006808c9483 0x204a522c4bd0c79) (w 0xf0c24c4a478c7a 0xaec07f4a49893e 0x182427a4a4b807e 0xe8c4db44f58c0a))) (q (q (w 0x18c1d84a4d8736 0x1642527c499092e 0x4bc17a45918796 0x122432c86dc94a3) (w 0x1b7612985aa8cb3 0xf4c529c97709a9 0x154a52bc3e514ab 0x252426d4a598ade)) (q (w 0xff44db4a5b887e 0x11dc23d4a5d8812 0xfc61f883f288f7 0x16bc2d482070b21) (w 0x1c4c39186e287e7 0x297e2ac84890e27 0xf242b24a618742 0x15961c5890506c6))))))) (q (q (q (q (q (q (w 0x241613c828105e5 0x23ee23188fb0c35 0x28041124a638a4e 0x122c49884d69403) (w 0x16e437a872e94cb 0x29043794a678dca 0x29a61f2859e9483 0xf42535c3e509b1)) (q (w 0x29be26d8a6d92ee 0x29c6406857d1025 0x23de36a88f709ad 0x135a539c3e50b35) (w 0xf9c3af4a7588c6 0x1bec277851294ef 0x192c374867e94f3 0x144c00481bf033e))) (q (q (w 0x5243d2467f8a32 0x18ac31684b105f6 0x204c18b87a48293 0x19ea53dc4a5094e) (w 0x29ec523467b8eaa 0xd3a523c4a1094a 0x1bb426b46b38d66 0x18ac3a5c74b0e9a)) (q (w 0x17a44098a7d894a 0xf945384a7f8ba2 0x29c626b84db094a 0x1b4428c8291087d) (w 0x1bac37a87550e0e 0x128426b42918de6 0x2a0e37a87529503 0x17042c982030ad5)))) (q (q (q (w 0x1b62542c35d0bd2 0x7bc4884a878dea 0x2a263fe85cf0ad6 0x172c2ae896b05f1) (w 0x265453f896b9512 0x29fe2b687fd0f8e 0x59c170804503b1 0x169c1fa819902c2)) (q (w 0x2a1427285810b46 0x1f1c2f6842d0862 0x200c4b58607100e 0x1ff430285fb14fe) (w 0x1f1c30381b71002 0x6de0b08782808b 0x4b424f43f588b2 0x1163fe87c7008a))) (q (q (w 0x204c2e8856d14f9 0x2a0c0a445a38bd2 0xf444ec80590d92 0x13941ec83af06d6) (w 0x15b43fe85a31006 0x156c1cc880906ba 0x174430288010ffe 0x204c2188435085a)) (q (w 0x6dc40141498bd2 0x5240dbc99508b2 0x17ec40886050ffe 0x10d63fe89108293) (w 0x23d4078815f0ff1 0x4c4ec805f02a6 0x1814303855b086a 0x5262ad81490b9e))))) (q (q (q (q (w 0x11221ac3e514dd 0x1aac34c41498292 0x23d40b387f88bdb 0x1ff43e3812c8d33) (w 0x10c448885ce825b 0x4b424c46c98ffa 0x156c0a483ad0d92 0x26542d14045808a)) (q (w 0xad44a1412d9002 0x5843c1845901ae 0x2024096880306d6 0x18143ff86070fee) (w 0x273c2e885fb1022 0x290426a412d8862 0x156e1f2859b0293 0x15b44068527148e))) (q (q (w 0x1fe22d1c8031012 0x16ba364c15f11ea 0xce40b181d707ee 0x66447a87f904a6) (w 0x172c2b5826505d2 0x160430388070f8e 0x139c1488a708f8f 0x20241b587c70b9e)) (q (w 0x26542d186070fee 0x1ffc2fd8811025a 0x2004401835d0c0a 0x2c1ae87fd075e) (w 0x181c34c4045808a 0x10fa022c045025b 0x1b243c180d711ee 0x1fdc09784990942)))) (q (q (q (w 0xce2148c7ff132a 0x12e44e745a384a6 0x1141b582911006 0x181c30285fb0ffe) (w 0x1392022c6031012 0x26542ad429188de 0x584240455b894a 0x156c40184e50d93)) (q (w 0x125c40888010a4e 0x15b440486050bf6 0x20341e483cb078a 0xd8c2c188130afe) (w 0x180c40387fd008a 0x156e49884d8808b 0xdac2cd8a190875 0x29c23e3c99507ca))) (q (q (w 0x10ec36887550dd6 0xdac21d494386d6 0xf2c1e484e492d7 0x1be43a286ac9433) (w 0xf842ee84ef069e 0x1c1c2cd88ff0a26 0x1d5437a871b0e6e 0x149c21d86d10db2)) (q (w 0x149c28943e186d6 0x1b54478859a89df 0xdac1f0843b07b6 0x24f421e43db8a4e) (w 0xe642b543e18dde 0x204c0db83da8d5b 0x20143e287fb0b06 0x1ffc404856d0a9e)))))) (q (q (q (q (q (w 0x1f1a0dbc80d1022 0x203429387ff0ada 0x1e0a1edc8091022 0x1fdc15782b502de) (w 0xabc1fa861a855f 0x166c39087230e7e 0xf6c40184e507b2 0x6dc1b18425084e)) (q (w 0x1ff4403880d0a4e 0x1141fd856d0b66 0x1ffc30386031012 0x6de2fd88110c0a) (w 0x1ffc40489951285 0xabc34c8802855f 0x15fc1b1840f1002 0x181c30285fb036e))) (q (q (w 0x201c02283fb0c06 0x1ba453c40458ffa 0x2452e864b0a52 0x10fc1d184090042) (w 0x1b4446f83d50876 0x1bd43aa87070d82 0xdac26a86f30dd6 0x252426a41b787ca)) (q (w 0xd3a1edc43f055f 0xae43c143f58d62 0x1b5647c86148d63 0x144c28c81bf0a75) (w 0xf4c4bb84d88db3 0x10241fe8a4c8df3 0xf4421d852d004a 0x1b0436885130a32)))) (q (q (q (w 0x1bac37a87550e0e 0xdac26a83db0de6 0x1b464bc84da8813 0x127a372c6f50dc9) (w 0x294c46f46f38266 0x158403283ae8deb 0x25fc38147218ac6 0x129431c88128e07)) (q (w 0x1fec20487c78942 0xce2478c8050f8a 0x139c478494385f6 0x1ff439083e512f3) (w 0x2024022880d090e 0x26541ae88110ffe 0x18142fd812d1006 0x1ff44bc872092ff))) (q (q (w 0xc2c17a4979890e 0xa2c28a4a478236 0xa2e38387410c36 0x25fc51483d912f1) (w 0x1ffc4048045100e 0x200c4ca835d1022 0x25e630285fb025a 0x12841b583e50de9)) (q (w 0x4bc24f84990732 0x1ffc2fd8995101a 0x4b440188090c0a 0x29b237ac9791002) (w 0xe6425084d506d6 0x2004097849f0932 0x18143ff85fb132a 0x1bd451483d91012))))) (q (q (q (q (w 0x201c096880312f2 0x6da37ac5fb008a 0x20143e287fb0f8e 0x20341da87ff0a9e) (w 0x4bc52441b79012 0x20020dbc1b71002 0x158424b84e711e2 0x28a41ec83c1078e)) (q (w 0x4b44018995036e 0x1ff440386f506c6 0x1ffc40480450b66 0x6de2fd88110c0a) (w 0x237a37ac36b07a1 0x1cf436287c786d6 0xe642e888ff0e76 0x1e9425b84d48e77))) (q (q (w 0x1b043aa811d0dd6 0xebc1b5849907a2 0x10c440983990ffa 0xf641e083630bd2) (w 0x265439d880d1452 0x1584032812d1006 0x201c0db85c10ac6 0x1ffc40480450ffa)) (q (w 0x47630285fb1022 0xd2c4ea41b78c06 0x13ce0c184f289ab 0x106a0d8c17d0361) (w 0x14242fa441b8692 0x17de28485f68beb 0xde227bc18309ed 0xd141b94379868a)))) (q (q (q (w 0xdd61a2837486e7 0x107a136c18104d9 0x5fc0f8441f8692 0xebe1a383ae83e3) (w 0x107220cc3490831 0x5f40da441d8692 0xdde1a28376836b 0x17e22f9c5090be5)) (q (w 0x141c2c745f98a12 0xec61a383b08b1f 0x152a1d9c3470765 0x141c2c9454b8a0a) (w 0x1636283858c8b27 0x28222a6c5050a99 0x14244fb46c18692 0x237e0c189f08e77))) (q (q (w 0x28fa478c18313e5 0x10c431a4979868a 0x13d60c184f48c6b 0x14da0efc17703bd) (w 0x14042f2453789fa 0xe9e19f83a68bcb 0x14ea29cc4fd0a71 0x14042f1453b89fa)) (q (w 0x5e60bc825e8bc7 0x7720cfc175033d 0x5ec27641dd82ee 0x13ae0bd84ea84bf) (w 0x7b2276c5071419 0xd1448b497f8112 0x25464a88956922f 0x190a4abca071109)))))))) (q (q (q (q (q (q (q (w 0x2734501464382fe 0x275622389ea939b 0x29724f5c33f1499 0xd144c549f18682) (w 0x10262298408868b 0x22325c64b0011 0x1914004464d8c9a 0x191e32380088c8b)) (q (w 0x15a004c6490011 0x19cc0c340578cb6 0x196e33a81868c93 0x61a339c677030d) (w 0x1a040e341878cf2 0x19d634f8328838f 0xca233bc69d0651 0x1abc1a743298d36))) (q (q (w 0x19e635b8382869f 0xefa1c1c6b50705 0x1aec1df46818d7e 0xefe35e83be8d37) (w 0x108a34ec6cd0845 0x1d3434d44238d9e 0x1a763a6869c8d37 0x19e2211c73d0845)) (q (w 0x1c8c34046798e46 0x15e3aa80568d03 0x19a2331c6ab0cc5 0x1aac33846698d56) (w 0x71e35581c68ce3 0xca2341c7450d05 0x1d1c34943298e8a 0x1a163a386848d27)))) (q (q (q (w 0x196a322c7470c89 0x1d1c1a7465b8e8e 0x191e39a8646869f 0x22339c7350ce5) (w 0x1ba432540098e32 0xfd637483f48c97 0x1a2a332c6a10cc9 0x1a84326468b8d42)) (q (w 0x5f60be801c8c9b 0x720c5c18b0039 0x5cc00e41838306 0x5fe0bf801c82e7) (w 0x720c0c1810039 0x1f4c00e41898312 0x1a863f1801c8d3f 0x72355c7e90039))) (q (q (w 0x1fbc00e46af8fe2 0x1ade3d1801c8d6b 0x7235dc7f30039 0x1d7400e46bd8fda) (w 0x3e0078198803b 0x66200ac0150331 0x1f540cc40198032 0x97e1a1825e8333)) (q (w 0x97a275c34309d5 0x13ec275425f89f6 0x11d642d847489d7 0x13da35fc34b09e5) (w 0xd2c46f44f78a06 0x1b3e1a588f08d9b 0x13d231ac5090c69 0xd2c0c144f58696))))) (q (q (q (q (w 0x5ce3e881728307 0x1a8219dc33b0d3d 0x216c0cc469f90b2 0x13b61e484ec8333) (w 0x1aba350c85f0d55 0x219c35a46ab90d6 0x1ad63d686b68d5f 0x1af235bc86f0d75)) (q (w 0x1d9c00e46bb90c6 0x1af61868920803b 0x27aa374c3471459 0xe8437a4719821e) (w 0x1c8e36f86c28deb 0x81c0c6854d0b5d 0x3c0c047359366 0xe84247473d802a))) (q (q (w 0x1d1e1e585ac8e8b 0x1d36296852f126d 0x7c23aac06103e1 0x2f417c82f50402) (w 0x250421e475d8026 0x186a3d1c6190ecf 0x1a341eb47d191de 0x1f562c38a288fa7)) (q (w 0x26ca3f1c97b091d 0x1fa62d485af040e 0x1fb631e82090b1d 0x60a3f7c11b05e9) (w 0x106a3f8c0eb01ce 0x193437e47f38172 0x237e02e81f090b3 0x5400c800f130d)))) (q (q (q (w 0x24861d0880a91e3 0xf524c5c30d0c7d 0x27aa4f9c07906de 0x1c8c24449f7881a) (w 0x58435886169407 0x2614317874f11de 0x183434c46b18ff2 0x59c3584a078ffe)) (q (w 0x203429388130ba6 0x4b440784c90942 0x1ff44038363098e 0x24cc24544c99012) (w 0x122c4bd843c8d63 0xdac22c843a9267 0x1ffc20381610f06 0x2826404812d101e))) (q (q (w 0x1fe4504860d11e9 0x18ac3a4893f02ce 0x20042508a290ada 0x4b440785d30972) (w 0x201c1b184c71026 0x204427084c90ffa 0x1cbc372848a8973 0x12e430586988993)) (q (w 0x1e8e06b87a28973 0x12e4504c6010d31 0x15bc1d086588973 0x12243728706941b) (w 0x28b61d0836b0a26 0x201c16882d711e1 0x16e42a8862a947f 0xf422a8c94b0912)))))) (q (q (q (q (q (w 0x261a526c59b120e 0x18f252ec0eb01ce 0x80c2c94a6d8852 0x186c47988e494e3) (w 0x59c3fc82b902ca 0x20243ff84590a4e 0x584305860d0f06 0x35c21e48e58d32)) (q (w 0x13941ec88e494f3 0x239640688110972 0x1e8a53ec02f02f9 0x182c3fb47a3856a) (w 0x1946328861894ff 0x2a0e2e984b10602 0x2a1635482fb065d 0x186c40987430c7a))) (q (q (w 0x5942938a8311ba 0x182c3fc88090572 0x56c3d2869902ce 0x113423c842d0f06) (w 0x201c1b1880d11ca 0x203c40884b90ffa 0x1cac2dc4479825a 0x1fdc30588088e87)) (q (w 0x56c54187a491cb 0x11640b387f90572 0x1c82544c1610f06 0x1b1c37a880b0afa) (w 0x20241b5843b0dae 0x13941ec860b0d9e 0x1e0c22c8a891026 0x201c3fe869902c2)))) (q (q (q (w 0x14da390c407090e 0x13aa29bc65b0e12 0x1c84503485990b2 0x1c86096880f0972) (w 0x154c503c9fb0dad 0xe841b584e90876 0x182c4048a8b880e 0x18e42b6857d1016)) (q (w 0x12e434c8a891026 0x10b4226812d101e 0xd8c39084670ffe 0x204423c87fd100e) (w 0x11e61fc84e4825b 0x126a390c425139d 0xf441cc8a89825e 0xfec21d86d70d8e))) (q (q (w 0x1ffc22c836b139e 0x5841ec87830c1a 0x1a64305880909ca 0x1ff440383630e42) (w 0x4b440088110972 0x12e62e98812825b 0x1a662bc8577126d 0x166a390c94b0c59)) (q (w 0x28240964a8d8ade 0x1fb63f68638825b 0x17d2504c5810b55 0x97417a4a8f8502) (w 0x2a4e39686e09523 0x18fa533ca670911 0x23c2547c639151e 0x2a5610288f1900e))))) (q (q (q (q (w 0x28f254bc605101d 0x18aa51eca8f0856 0x15bc3154a999296 0x2a763048a289537) (w 0x2a7e1c483850b51 0xe362d6838d0b55 0x2022550c4f10ac1 0x2a964078aa38c06)) (q (w 0xee61dd83b907a1 0x16f421e828914fd 0x29fe1e283b08777 0x136a144c28902f1) (w 0xea42b04aa79256 0x1441d34aa98afe 0x136a028c3d507a2 0x174c54b43a787ca))) (q (q (w 0x2aae3a5862e952f 0x126a54dc5d31535 0x17d2556c133075a 0xd5c2c94aaf84f2) (w 0x2a842b580450406 0xc540f8404589e2 0xc3417b4aa185f2 0x18f42e482f49563)) (q (w 0x2ace03283b08b93 0x9b21f0c3e109ad 0xbe417b8ab584ee 0x7bc09182f6956f) (w 0x126c05e841c9573 0x1d7605f875c9577 0x15ac2b081e70b25 0xc240f382f6957b)))) (q (q (q (w 0x2b062c38a8e957f 0x2f4561c3b10935 0x293e527841d0026 0xbe2562c31511e1) (w 0x2ace097849b1566 0x29c2563c64f0e65 0x29c62b0856b0796 0x2552564c5ff0ffd)) (q (w 0x18c2028c0510d72 0xe644f346b99246 0x279e24c849b07f6 0x11a6239846906c5) (w 0x11ce21583c711c5 0x125a471c57f0b51 0xc5431f4abb9576 0xc4431e4acb8b0a))) (q (q (w 0x2ec1364acd8bde 0x772567c2f305ee 0x17da568c6490d06 0xd7409642818502) (w 0x35c3fb412d86b2 0x10044fb4ad38f06 0x135c498848c8803 0x2b561ec85ae93ef)) (q (w 0x238a56bc40712d5 0x12ac4db48e387e2 0x2b6e104863c95b3 0x18ea56eca4109b1) (w 0x24ac38a4adf8ada 0x2a8e1b58aa295c3 0x2b12571c5890c75 0xc2419c4ac584f6))))))) (q (q (q (q (q (q (w 0x2b9e0ac87a495cb 0x2a62574c3c50c71 0x161431d4a998ada 0x29e622a8a7895d7) (w 0x167a576c3ef09b1 0x160c5474aef9482 0x24fc21d458386c6 0x2bce2e9862e95e3)) (q (w 0x133257ac8f909ad 0xacc34c4af786b2 0x14bc0ce85148567 0x274447f88e4833b) (w 0x105c098849e91cb 0x2bee1e285a895f3 0x11f20dbc425036d 0x11f257ec35706ba))) (q (q (w 0xf1439a41b7836e 0x1fa657d87e88e6b 0x1b7239ac7351451 0x9ac17c4afb8a82) (w 0x1a5634a817895ff 0x2c062cd8a4109b5 0x1262581c45309b5 0x1b5426d4b058822)) (q (w 0x2c1e1f685310dab 0x3ea584ca870e5d 0xd745604b0b807a 0x6c60e481b09583) (w 0x1682586c35d0b1d 0xfbc4868b0f9482 0x2c4e203843c9623 0x1e8a58ac4070875)))) (q (q (q (w 0x110258bc5d3080e 0x160a58cc48912f6 0x280c37a45839272 0x17ac31d4b1b8742) (w 0x2c7e4968714963b 0x10723a1c7430da5 0x81c31d4b21817e 0x19e404982389647)) (q (w 0x196c1b4868f07aa 0x20142ec85db0d32 0x16840fe87c50ff6 0x135a049c6530b36) (w 0x23c20fec4b70d72 0x2b2235ccae5060e 0x2c96407844d15ae 0xdac21d83ff00a1))) (q (q (w 0x14a459285ff0ffe 0x1fec40285fd1012 0x204c2b78577089a 0x25d4028c3e5101e) (w 0x167c2d086eb127e 0x113426d86f10ca6 0x20341f28339044e 0x2bbc4864b258bf6)) (q (w 0xe643e34b2787de 0x2c9659288028f8f 0x2a561838a950d71 0x18c440480510125) (w 0x24fc4a5862f0bfa 0x1bc437684b712ea 0xc2c26d87a50dd6 0x6e440782fb0656))))) (q (q (q (q (w 0x204c22683e5152a 0x12dc5554051901a 0xbec18587a50127 0x2c942fd8050952b) (w 0x136a028c6231006 0xc1449b4623961e 0xfac1f685330bba 0x167c2ce862b0c62)) (q (w 0x1bc437686531296 0x23c425b826f09ae 0x9440b5824d0f4a 0x1fec4028b270ebe) (w 0x23921f5c2270f8a 0x1d7c3c1890d11f2 0xeea1f6c16b02d2 0x1a6430487ff07fe))) (q (q (w 0x186418185331012 0x23bc317861511fe 0x1bbc49f87291296 0x12dc26b86eb0dda) (w 0x174c58383ed0f4a 0xeee3e287fb100a 0x6dc1ac815f08fd 0x202c1dd880f0c0a)) (q (w 0x200c19c83eb0ade 0x186a1f5c811089a 0x1fdc293837b0566 0x18143038809036e) (w 0x18c42b7880b0c06 0x1bb4377894b11de 0x177425b880f09ae 0x2a543d285d30bbe)))) (q (q (q (w 0x20141f582fb0616 0x113440187c50ff6 0xa1c0bc41b79022 0x13ac2dc85bb080a) (w 0x193c32486fd0d22 0x6dc40642878d32 0xace2e98650836f 0xe7e2aa839f03b9)) (q (w 0x186429385d31549 0x135c37788ef0c36 0x11340ac87a5096e 0x1a6453443eb8552) (w 0x14cc29885df0bba 0x194c477861b0c32 0x1fec40286f10dde 0x165c30d43ed8f8a))) (q (q (w 0x252c47783ed0c62 0x6da202c6ed0dde 0x2034028881107d6 0x1a62028c8031026) (w 0xa1a0dbc5df0bba 0xc1418185330a62 0x18ac30c861511fe 0x1ca42e9862f1536)) (q (w 0x23bc376894b0dd6 0xeec31542878dde 0xaec30d43bb8ba6 0xe7c40543eb8a66) (w 0x1b43408399008a 0x181c40740458472 0x29e41ff86988473 0x1ffc18185290a56)))))) (q (q (q (q (q (w 0x17fc317880f1012 0x1fdc2e885fb0bfa 0x1fec40286010c4a 0x252c375893f0f8a) (w 0x1e940af87830dda 0x16842928b2702b2 0x194c0b1875f07de 0xce411384d70de2)) (q (w 0xeec2938aa4873f 0xfbc2d0839f1022 0xce411381630ebe 0x252c3788653101a) (w 0x200c02884d70dda 0x1f1c2b040519026 0x17fc36688090ffe 0x25d440688070bfa))) (q (q (w 0x20221cfc4d70dd6 0x10433c860306d2 0xfac1f781b70a62 0x57c0b187830ebe) (w 0xe7c40883bb101e 0x18c42b6856f1016 0x23bc02882fb152a 0x1bc437686ef1296)) (q (w 0x1f143fd880509ae 0x1464098803101a 0x2b221cfc4550ffd 0x57c3c183bb88aa) (w 0x1a64181862e87d7 0x16842cf85330c26 0x1bc437686531296 0x1e943af83ef09b2)))) (q (q (q (w 0x118c3c1816902da 0xfac408845b08be 0x1fec4028339044e 0x6dc31841698f8a) (w 0x6e4376894b0c5e 0x1d7c1f786b909b2 0x117c231878302da 0xbec19a83eb1022)) (q (w 0x1fec402805102d2 0x204c401880d0f8a 0x5a625b8ae680a3 0x146401881300a2) (w 0x4720dbc5fb04d9 0x1c4532835707f6 0x82c13688010bfa 0x434097812b024e))) (q (q (w 0x202c55f81e705e6 0xccc19b856d0ade 0x5640b182d1147e 0x16dc149411d858e) (w 0x35c1ed8a790a22 0x17fc40788090ffe 0x18ac2cd85fb0bfa 0xb643c182a9023a)) (q (w 0x1bac49f86f70bda 0x1bb44a586f10ca6 0x58c3af83ef09b2 0x1e0c1dd82c70fee) (w 0x97c022411d85b2 0x1bf4359868f0d06 0x193c32d86491012 0x149c29885990bba))))) (q (q (q (q (w 0x186440781c10b2e 0x7ec14383030c36 0xfb43d2899d11de 0x56437586f10dde) (w 0x1fec40284d7080a 0xcac409880d0f8a 0x203408e88110552 0x5a4409880300a2)) (q (w 0x472022c8131006 0x114231881102d2 0x2034028815f0f06 0x5f2022c8031026) (w 0x1e9a028c0330172 0x1294253882f062e 0x1e9c0ab8760823b 0x7ee0f482f682d3))) (q (q (w 0x20b2149c1170f95 0x7ac17c42d98572 0xfae0ed82208777 0x13621f6c3a10919) (w 0x464149440587ce 0xa4e0f782f88233 0x1d8425381570f4d 0x117e097849e88b7)) (q (w 0x24fc21d853387f6 0x7ac4e6895e8b33 0xbdc13b82f88b6f 0x27fc13b800e8bdb) (w 0x8940e482f705f2 0x543e546798442 0x1d82341c8230032 0x8640d8468f87ce)))) (q (q (q (w 0x92410f41b1805e 0x1ae62538a648433 0x87a3e3c00f0d05 0x48424e451d8a3a) (w 0x129425b881d0f4e 0x127612582208243 0x882472c1eb05ed 0x23e60f5896d0b4e)) (q (w 0x18f2534c4250835 0x101c4be4a9584ee 0x2f424b497d962a 0x238c23d44978936) (w 0x92c11148e388ee 0x10ac2128498954b 0x2b9e1cc83d69593 0x3344af859900ea))) (q (q (w 0x25d4226836b087e 0xfec54084988b33 0x11342cc843b0dd6 0x207a2ccc36b025e) (w 0xe641f3849b09be 0x21c1eb83d50ec2 0x28da583c15300ea 0xf7403b882d0572)) (q (w 0x1e143b087a70bf6 0x56c20e83d107ae 0x2e41cc810502ca 0x205c26f84990936) (w 0x2b2422688210f92 0x2c1c06686db0cd2 0x23d409786d70d8e 0x2bf42db8ab2961f))))))))) (q (q (q (q (q (q (q (q (w 0xf5c2fd85cd00ea 0x126c05c8399083a 0x4bc5838ac90932 0x24fc36386eb1502) (w 0x113440f85990dae 0xdac21b850b11ea 0x10ec1fd8a268b33 0x11341b58599161e)) (q (w 0x23922ccc437025e 0x2240b883b1028e 0x54c374846b010e 0x11145248499093e) (w 0x11160978443088e 0x86c10b81d90031 0xbd417c83150622 0x126c24f84d1017e))) (q (q (w 0x1bac4ba83d30732 0xe4c0aa810909b6 0x2bf423f83e70722 0x1134411881f08fa) (w 0x1d8403a812f1592 0xeec1d84109810e 0x126424d8357017e 0x4240b084df0902)) (q (w 0x54c044808b124e 0xec2084c12f1592 0xbe4524849f03d6 0x249c05b83938172) (w 0x11ae09780890116 0x137c24c895b0839 0x424235810508fe 0x166441286030bfa)))) (q (q (q (w 0x4bc56484451036 0xc9419588231032 0x10943f9410991ea 0x6941888682888b) (w 0x13dc5418523105e 0x11ae40c86031056 0x173c21f85d10ca9 0x2094279860f06d6)) (q (w 0xe1c3d3846b08fb 0x120415c815b0722 0x113440c882d08fe 0x1114066881b103a) (w 0x27fc08287850212 0xe842ac438791ea 0x1b5c2dbc9fb0b33 0x101c274843d0cab))) (q (q (w 0x17ec2fe882b104a 0x42440e844d070e 0xe1e41380cd1036 0x101c274811d14c1) (w 0x11dc4158825103e 0x11de40d85fb0bfa 0x1ba627985cf0c1d 0x149420387670c35)) (q (w 0x1ba4301846b1056 0xae40ad87a712f2 0x10b423b882d0906 0x7ac413838706b2) (w 0xbd417c89ff03b6 0x113440c800d016e 0x33440d881d11ea 0x4143c28109088a))))) (q (q (q (q (w 0x11de49f89ac870f 0x101c291843d0a4a 0x2064301882b09ee 0x994122800e8ecf) (w 0xbec29382f51052 0x1aa439b832f0c36 0x23d441186db127e 0x281c2ac47f3844e)) (q (w 0x20ac41284e915ae 0xe8422685fb0bfa 0xdac3f9843e935b 0xae43b388250c1e) (w 0x7ac41389ad105a 0x19e411181db03c2 0xe1c0788033006a 0x113441181050f0a))) (q (q (w 0x206c084881d11ea 0x1d9c23e4105819a 0x209c4d6882d0572 0x8940ed82ef03d6) (w 0x38401980350f0a 0x41409580b50f96 0x207447a844d1032 0x42422280cd1036)) (q (w 0x16ac4144105829e 0x8dc1c3c56d0a4a 0xbec19785570c36 0xbd4354870f11de) (w 0x49c36586c30d8a 0x85c1eb87611222 0x1d4043808b124e 0xe84192844d1032)))) (q (q (q (w 0x7a40ed8109103a 0x27c2222c2b911ea 0xf5c21d83dd00ee 0x25d449f87610dea) (w 0x120439b816506f6 0x1744216861908fe 0x29a43e586e9003e 0x11140a9812705de)) (q (w 0x1f2440c87850572 0xe84082844d1042 0x183c41688f503d2 0x207441381db135a) (w 0x206c412836b0212 0x11f61f38a6e888b 0x5740b08761103e 0xdac2228767889a))) (q (q (w 0x20741d0881b104a 0x1222222c8270212 0x129c3f9c4d71262 0x55440f87a71263) (w 0x281430c4a0782c2 0x27ec477882f0aae 0x1e9c37186e11506 0x43408d82ed091e)) (q (w 0x76c084881d089a 0x2a0c31e882e940b 0x56c06087a705d2 0x10ac217842d084a) (w 0x148c1c884810906 0x22c493821b12f2 0x1e1415c8a0502a6 0x20ac27b8407140e)))))) (q (q (q (q (q (w 0x26b441684450c06 0xc94226881903b6 0xe84082881b11ea 0xe464138109103a) (w 0x6423581d30a39 0xae4541882f062a 0x20ac411882d0c1e 0xdac3e98ad6885b)) (q (w 0x207c09082b2885f 0xc5c0ad8147105e 0x20b421682b90f4e 0x1e1421788250bfa) (w 0x98c17d8407140e 0xbe417b882b017e 0xecc4bc812715fe 0x1d4044808b124e))) (q (q (w 0x206c47a8325089a 0x209c084881d0742 0x1f8c56b41218722 0x25ec21d442d880e) (w 0x9941794445891e 0x27f4007831108d7 0x208c25084b1105e 0x14bc56385e48a3b)) (q (w 0x186418082fd05fe 0x1c14477832f0a2e 0x1b9c37186e10d52 0x11141fe851d091a) (w 0x20ac2fd882d0572 0xdac3b38785085a 0x1e9c3e581ad104a 0x49c113819b0392)))) (q (q (q (w 0x894086812b0236 0xe4409081530442 0x113441087c90742 0x206c084881d11ea) (w 0x10b2090c827020a 0x6b441284d50d5a 0x22c33c8225021a 0xe462d981eb1046)) (q (w 0xff609581270f95 0x209426a86ad085d 0xeba297c5b3089a 0x17962b58563078a) (w 0x243433cc161103d 0x91415c88290f0a 0x1aa44958683065e 0x1cc43978227040a))) (q (q (w 0x139c28f85bf043e 0x14bc2fe882d0bca 0x97413182fb0ec2 0x1d40438089124e) (w 0xff40a982f905ee 0xc9422684070722 0x41440d8109103a 0xe4647a812103d6)) (q (w 0x12342b6839912d9 0x20bc372894b0c62 0x147418887070e02 0x66c0e4800f0a32) (w 0x22c4f4822513fe 0x43408d83fd0f4e 0x172c17982f905f6 0x20940f5882309ce))))) (q (q (q (q (w 0x18c0a9451d8c06 0x14be2b585e50112 0x7ac40e836b0a3a 0xe444158603104a) (w 0x23d440d81050242 0x7ac29741058212 0x138c2368a9c8243 0x149c2b6881f1052)) (q (w 0x1bac28a855309ae 0x1b8c497870513f6 0x20b42268823091a 0x10dc4e384e90bfe) (w 0x96a1c8c609104a 0x27f451581651582 0x12c4253882f103e 0x1e9c1d083910942))) (q (q (w 0x43408d81c90336 0x20640a98221044a 0x48441385ff103a 0x181441184f5088e) (w 0xcbc47385148723 0x20a415c8527046e 0x138c23885af0f0a 0x209c27485ff105a)) (q (w 0x271c41184f50242 0x21c3b08825086e 0xff417b82fb088e 0x6d40e681b10336) (w 0xcac08483910116 0x6c6082860911ea 0x295228ec97707a5 0x14be22683e7023a)))) (q (q (q (w 0x1a8c51e899d1421 0x89c102832f0642 0x6c43c2821f0572 0x207c23884df02b6) (w 0xbdc13182fb0a5e 0xe843b083fd05f2 0x1d4043808b124e 0x2074192832b0722)) (q (w 0x209c27485ff105a 0x208c27a84470242 0x271c47a81090c0a 0x4143048825086e) (w 0x1c4429387d08363 0x161c2ac88290723 0x2a0c1e683a1105e 0x5943d3806f0766))) (q (q (w 0x113427184df02b6 0x48441384e9103a 0x271c08484f5088e 0x76c3048825086e) (w 0x23d40d881e103d2 0xae441188191456 0x17fc41684710f0a 0x2a9c38a406f820a)) (q (w 0xe843b0855907ce 0x12321e6c44d010e 0xe8425385590e26 0x54c086811b0f4e) (w 0x76c037881f079a 0x48441384e90362 0x13d422389c7104a 0x207408284370c12))))))) (q (q (q (q (q (q (w 0x1be41188f50212 0x41623f83590905 0xbd2084c8230f8d 0x18244a3412184d6) (w 0x27bc41641b18bfa 0x6d21e6c46308aa 0x7340da44478a42 0x11fe0d2821e88e3)) (q (w 0x120e18483070211 0x148617b80bb05e5 0x14be3fb80870d1d 0xfb2341c6031055) (w 0x158a347c6eb125e 0x8244d386ad8d9a 0x10a42fa47138402 0x75402447678b86))) (q (q (w 0x1f4626184988f8f 0x1f4e1f789730455 0x9b23f1c56d0aa9 0x15b42cf497384f2) (w 0x63411f898c92ef 0x26b61e083f692f3 0x814502c2770641 0x284615082f8940f)) (q (w 0x2ada513c0b70301 0x5f41124a5583d2 0x9240b84a6982fe 0x3b407487da9503) (w 0xbe4183826c953b 0x52450f4aa785ee 0x18ec1e584cc8293 0x13ec4dc4ab38c7a)))) (q (q (q (w 0x93c5724ac18686 0x1c063878700958f 0x185a564c5190ab2 0x8242c94afd8e72) (w 0x2c3e2e9862a960f 0x54a592c41d093d 0x2492594c1290172 0xbd2595c0eb01ce)) (q (w 0x109c24d4aa19542 0x3c2379c6f3083a 0x54a596c00b0026 0x1ce43164b2f9656) (w 0x2cc6213841c8e73 0xd642608a6d0fa1 0x118c32847d1942a 0x76c29046518ba6))) (q (q (w 0x162e2c5863e94db 0x18b2599c4e90aa9 0x1ac4dc4b358ade 0x30c09f406780ce) (w 0x13a42dd406b821e 0x158c1e2856a9373 0x2ce61b583d4966f 0x168259dc3730071)) (q (w 0x25a440a4b3d87d2 0xf94580496991ea 0x2cfe1f4876c9603 0x135a28ec51d09b5) (w 0x16042b14b41896e 0x2d161f283d29687 0x2cdc2b18b0705ed 0xf541088516960f))))) (q (q (q (q (w 0x8461b589750dfe 0x145e253855b0919 0x1a222adc2390fed 0x1aaa344c1dd0c96) (w 0x2d1e45b8015001e 0x2d262b684a11315 0x2d2e120823b001d 0x54007817f043d)) (q (w 0x54007817d0332 0x16b44144b4d8332 0x2d461ec83e9169f 0x882391c72307a5) (w 0x29925a9c1e90112 0x16c53e4b5588a6 0x299253ec221043e 0x18fc4174b57880e))) (q (q (w 0xbda5acc4a10962 0x148453e4b5b8256 0x2d3600c8b4c96bb 0x7845aecb5d05ed) (w 0x124c213841e96bf 0x287c48383d296c3 0x17d25b1c3e90742 0x18fc5b2c63b0862)) (q (w 0x2da614c82f296cf 0x185a4e0c9c10c2d 0x643e747398e72 0x7840f4800f16d7) (w 0x545b54b6d907a 0x29f25b5c83d001e 0x149c39c4b6f847e 0x22c3e74b718ade)))) (q (q (q (w 0x2dc44c6884296e7 0x20f430388450ba6 0x81442382fb107e 0xaa41648b6b0412) (w 0x26ca5b8c15f04f6 0xf262d585af0792 0x2dc44d381550641 0x269e0af827b0c4e)) (q (w 0x87a5b8c08b13fd 0x8041028b71036a 0xb3416d896916d6 0x269e0af827b134e) (w 0x22404585210f9d 0x2dd64b48b6d044a 0xe941b485dd136d 0xf544f98617073a))) (q (q (w 0x1c7c4ba88ef168a 0x15bc2938a730e36 0xf2442145dd87ce 0x2a40b088390bba) (w 0x22c043817f0ec6 0x87c11181e900ea 0x20ec41888330552 0x25a42a786270f9a)) (q (w 0x211c0eb81cf031a 0x54a2eec15f05b6 0x2de606f8b77824e 0x17760af85dd107d) (w 0x145a5bdc15d04b5 0x20e45bec3a107ce 0x20dc3d4816116ff 0x1d8c086812f0236)))))) (q (q (q (q (q (w 0x88c0c98b7b0496 0x25a44d385dd16ea 0x62c070815302be 0x2dd4419822503d2) (w 0x57c4b489a70bba 0x224045818a96f7 0x2dd44b4883316f6 0x2dee0af89a70bba)) (q (w 0x9d45bd812705e9 0x269c0af85dd16ea 0x2dd613382f48bbb 0x16e25b9c08916e5) (w 0x1ea420384b10992 0x434097811b106e 0x21142e984e905ea 0xa643068607106a))) (q (q (w 0x20fc2ee82cd108e 0x1d8a264c9a702be 0x20da2eec16116fe 0x1ea43b1883916fa) (w 0x5740b0810d025e 0x22c4d3c15302aa 0x57c4b481b501c2 0x18625bdc4c90396)) (q (w 0x114c41a4af595ea 0x132414e8b7a96ff 0x49c09587ce8993 0x2e061f386f896f7) (w 0x27fc03a80870ec6 0x6b45b68b7b05ee 0xb34169896916d6 0xb7a5c1c1cb02be)))) (q (q (q (w 0xa5416f4b85936a 0x2dea5c3c1cb04ea 0x6b45bd41af835e 0x127a0d7c1af12d2) (w 0xe8437c4b89817e 0x7844d24b8b87ce 0x2dcc05f82f905ea 0x1824303841c934b)) (q (w 0x109c4d289690eba 0x26960af849f0936 0x26925c6c60b1029 0x2e2c1e988370732) (w 0x25d44d38075029a 0x12dc1f384d90dd6 0x40c3d487631072 0x57c0aa815d02c2))) (q (q (w 0x1326264854f0c4e 0xa642b1820905e5 0x2dac4d2c1e70d9e 0x20f44b482bf0592) (w 0x269e0af84c91082 0x2e3e25b81611071 0x2e4641f836b1069 0x25b25c9c6030c0a)) (q (w 0x21142e9862b0ada 0xf4c1ea83991726 0x1bac37689751296 0x20e45c783e709b2) (w 0x21040aa81610f52 0x21c3b180750992 0x6d25cac15f134e 0x87c1cc8b8f1706))))) (q (q (q (q (w 0xc4c10289990f52 0x78c0b085211072 0xb3416982db16d6 0x22c5b98b95108e) (w 0x57c2648841134e 0x2e564ff82f69707 0xb4c16d8b6b03c6 0x2e0c0a94b9782be)) (q (w 0x20dc5c7848c9707 0x45c09486e50f52 0x18c28a87cf0e0e 0x159c29384e70732) (w 0x8fc10388430ac6 0x210415f81a916d6 0x72c0cd810d0992 0x57c5c181af107e))) (q (q (w 0xbca08bc9a7042a 0x2e3e16f81af84f6 0x72c4d38215022e 0x45e0af8b87108e) (w 0xb4c5b582070d59 0x7ac110883d022e 0x132442089090396 0x179208bc9a702be)) (q (w 0x53408b46ad8d9e 0x2e5c5c241179706 0x24240e58b7b134f 0x38406f896916e6) (w 0x1324420811701c6 0x57c4d3411782be 0x9b2264c9090396 0x269e179863b0bce)))) (q (q (q (w 0xb4c5b58315040e 0x2e0c5c38b8e9707 0x45c42484c9024e 0x72c0f5822102be) (w 0xa76484829d1212 0x13260e781cb043d 0x148413d831516d6 0x212414e8b7303d6)) (q (w 0x2b2a14ec15f022e 0x2b2e18a858516ca 0x79c18a82f304d2 0xafc16682c916d6) (w 0x45c424829d12d2 0x181c2fa429d82be 0xb3431f863b0862 0x2dac08b8849062a))) (q (q (w 0x2d960af82bf0592 0xc545b2820316d1 0xb245b581171092 0x14525b2c15f057e) (w 0x101c5aa4b838dfe 0x240e48186e296ab 0x2df25c3c0751715 0x9d413d82f5021a)) (q (w 0x5743b1829d1082 0x5543d481611072 0x73c5b64b8f82be 0xbca5cbc2250446) (w 0xc545674b9984da 0x72c5b58b6d1737 0x2e1c5c78b9d972e 0x1ea43b18839094e)))))))) (q (q (q (q (q (q (q (w 0x21040aa815d02c2 0x21245b28969053a 0x2e1a5c7c15f022e 0x20e448f87a9094e) (w 0x24440b0876305ea 0x22c044808716f6 0x8825cfc9691066 0x2db418a85e71646)) (q (w 0x2e5c0e58b6b05be 0x2e86213841a972f 0x46c3d4815d0bb9 0x63c1698b85021a) (w 0x20dc5c78b9f172e 0x2d944b4829d1082 0xb4e0af81171092 0x9d41358b73172d))) (q (q (w 0x105c08380c08bbb 0x9ec5cb8b7301be 0x21244b485dd05ea 0x2d94169812f022e) (w 0x148c41f45dd82be 0x25d41ea836506d6 0x20d422984db0dd6 0xba406083e7082a)) (q (w 0x87c42381071072 0x72c06f81610ec6 0x21c0e782db03ae 0x2e745b5807516e6) (w 0x45c424827b062a 0x2d94169812f12d2 0x20cc14e85dd09ee 0x29241d8410782be)))) (q (q (q (w 0x9b405f8117893e 0xbdc17a81e904ea 0xb4c09785dd020e 0xa740af8b6512d2) (w 0xa7650985f4820f 0x22ca169cadb0c71 0x24ec2d584a109ba 0x1dbc44d88ab08a6)) (q (w 0xc8428285071172 0x78410b80190fae 0x182c3068b7505f2 0x80417c45dd82a6) (w 0x5842ee88f116ea 0xaa414c815502ba 0xafc083832502be 0x54a2eec2c9059a))) (q (q (w 0x129c5c54a13811a 0x2b6e1b58af09493 0x54a4bcc58912f1 0x7845ca4af18116) (w 0x2e1630586a096cb 0x1bac4ba83d506d6 0x1f7c1f3845309b6 0x743068161124a)) (q (w 0x22c04480870d6e 0x1774166815300ea 0x26541b586d08bbb 0x1d4404860d0ffe) (w 0x1d7c0b0880307ce 0xc94166860b02ba 0x17760a985dd020e 0x42426a822708fd))))) (q (q (q (q (w 0xbec38985e5065e 0x1aa417b8aff136a 0x136441386f703d6 0xaa424384a7170e) (w 0x14bc044882302be 0xc9447a808b124e 0x148a389c1070646 0x13dc084882503ae)) (q (w 0x7ac0f0821b06d6 0x2fc20a82f91036 0xd941cc849f15f2 0x1d440c83d507a6) (w 0xb6c0844af9936a 0x105417c894703c2 0x136c2508499017e 0x2be44ba86eb09b2))) (q (q (w 0x249c389881d136a 0x22c29787a70ec2 0x134c0a9815502ba 0xc8c2ee88f5064a) (w 0xc8c2ee8679020e 0x6ba081c103020e 0x2df441341af84ea 0x1d8408681eb05b7)) (q (w 0x23d40b0896f02ba 0x207408d87a702be 0x41c1918103025e 0x87233cc1af0bbb) (w 0x20ba389c1cf0396 0xbec180856d134e 0x1aa4329832f0b3e 0xfbc26c86f70de2)))) (q (q (q (w 0xb7c5b78829046e 0x177433c87130212 0x5843b0896f094e 0x22c40e87a702ba) (w 0xff409781270236 0x57c15488f51032 0xb7e08181070646 0x1f0a14ec29d0be5)) (q (w 0x8922eec4a5094e 0x2df44b045f38352 0x49c00e86bb0d6a 0x168233cc10d0256) (w 0xa5417947c395ba 0x53416f822513fe 0x29dc26c48f58206 0x122c49786eb02ba))) (q (q (w 0x1ffc203823892df 0xb7c09788010c1a 0x269e08383250206 0x58440184a712de) (w 0x4bc400811b0f4a 0x434083832511ea 0x129c5aa48f58206 0x1edc44d888d116e)) (q (w 0x3c30381611172 0x1a8c497848e92df 0x179435d832f0742 0x2d3420382fb044e) (w 0x258430386ab05e6 0x25bc23a81810306 0x4bc08d860d0fae 0x66447881270256)))))) (q (q (q (q (q (w 0x41c19282a911ea 0xb3415f8103021a 0x25ba47ac2df0592 0x1f5c0bf812f0236) (w 0x1840868199024e 0x129c4ca8a6492df 0x4340b089a71006 0x46c3d2812f1002)) (q (w 0x23d44b781e1064a 0xb7c15f82cd0592 0xb7c30681070206 0x41e1168b268207) (w 0xfda15fc4a109c9 0x118c3be42cd86ba 0x118c3c742df8f82 0x2df440548f5912e))) (q (q (w 0x269e1f48a6292df 0x1b4253bc3f10b5d 0x269c4064add87ce 0x1e0c3af88091006) (w 0x1c343754af99022 0x2dbe2b68b588e1b 0x16aa5c7c97507a5 0x2ccc4134b958afa)) (q (w 0x14942d58b950ada 0x1bbc4ce88ef0c36 0x34c51b4b338dd6 0x2e761d083d0972f) (w 0x725cfc3a107a5 0x2e8e04580870112 0x7419181630f9d 0x9ec1784ba58f96)))) (q (q (q (w 0x88419b82dd04ea 0x52c5d281e90e26 0x2e8c08180ed01de 0x1c4e2ff82e085bb) (w 0x1a3c26b4ba58206 0x1dcc2ff877908c6 0x1d64253810d03d6 0x884097876b0236)) (q (w 0x58c0b387570eda 0x54c0818ba5066e 0xb763068ba305ba 0xe8426b8ae10ab1) (w 0x45c3b5468f894e 0x2fc23184e90d1e 0x26c417a87790ee2 0x7ac3b985ff0c12))) (q (q (w 0x1d643b682f703b6 0x1d8c0ac833302ce 0x1d5c30687610646 0x49c0748153010e) (w 0x10dc08182dd0026 0x1a3e0768af085bb 0x1a3c0bf8415022d 0x7ac0f4812f142a)) (q (w 0x1c4e30687129363 0x228a570c2f50666 0x2e9e44a87bf1492 0x267444989a10aa9) (w 0x1e3c44b86eb134e 0x40c1548b8b09b2 0x1cec22549a187ce 0x226456e863d06ca))))) (q (q (q (q (w 0x1e3c44b84b708c6 0x2ea625085ff0f62 0xe842ac8b1f07a5 0x40c1f389a11752) (w 0x22824d0c0750bfe 0xf4c1ec83e90b5e 0xe842ac8715125a 0x2e9c27489a11112)) (q (w 0x292444e49a180ea 0x1d44d0888f0f72 0x27ac1e949a18c12 0x17541b4836f12ea) (w 0x136c4d58add0dd6 0x227c1f384a708c6 0x232c3cb88c91122 0x22b441387bb117a))) (q (q (w 0x59c0eb89a10fd6 0x17fc30482e105c6 0x7ac0ed82dd0206 0x99c10b80751362) (w 0x26d457082e91222 0x3a40a980a90206 0xb860f4868f02fe 0x26aa1b7c5d31355)) (q (w 0x2b824d0c3e7096e 0x40c0bf82e1017e 0x219a170c68f03d2 0x262c439856f0b5a) (w 0x1bac4ce85570ada 0x13341f384a709b2 0xcdc0b3885507ee 0xd4c1aa8351011e)))) (q (q (q (w 0x1eb642883a10f5a 0x1f3c191860d1031 0xb8400d88630f5a 0x7a40ed82dd0d1e) (w 0xff2170c9b103d6 0x49c30687cf0646 0x2b863068ba490e7 0x2e9616882d7001d)) (q (w 0x224c5d289a7112d 0x22343c78889111e 0x1bfc28c4ba58552 0x136435c85b50dd6) (w 0xf9c25384631356 0x227c45e88c91196 0x2e9e3dd87971122 0xf9c5be82df14dd))) (q (q (w 0x1c0428c4ba98742 0x228c2748ac88e03 0x2b261d08ba9113a 0x13a42b687010aa9) (w 0x223c5d28895131a 0x15b438647018206 0x2e9c56487008e1b 0xf9c26d47018206)) (q (w 0x112c4cb844d1593 0x123c25083fb0c7a 0x2e9e372892b091a 0x228c3cd84630c35) (w 0x40c15484e90a1a 0x1ee45be889c9753 0x1c542ac89c51752 0x10dc1d08ba70e82))))))) (q (q (q (q (q (w 0x136a4e2c6090c0a 0x118c4c684e90e1a 0x2e9444a889707ce 0x27143c78889111e) (w 0x18242ff86050206 0x145c2008a648e1b 0xf9c253846306d2 0x227c45e88c91196)) (q (w 0x22b43dd87971122 0x7c081870d0fd6 0x1c3630485ff0c0a 0x207c3d382db1039) (w 0x65c13e870d0e02 0x66c0e5803705c6 0x18142ff86090446 0x76c16e81030c1a))) (q (q (w 0xb6e4d881eb03c2 0xb6c0bf87ad0d75 0xbb4570833702ce 0x4340a6814b024e) (w 0x7a40ed82dd05c2 0x1c4a16dc9b103d6 0xb6e08182db02b2 0x22c5b98323124d)) (q (w 0x53417b42dd841a 0xcdc199822105c3 0x23c216dc2db15c2 0xbda380cb6b064a) (w 0xc9c51f470d825e 0xb5c16882c70212 0x1eb60748a128e27 0x20043d2896f1005)))) (q (q (q (w 0x9b417a496f8ebe 0x284e5138a12938b 0xe84501ca0307ad 0x28fe44f8889132e) (w 0x20724e2c9b51389 0x27125b9c801064e 0xccc5d2c60d0c0a 0x1f2a5d3c12b15c2)) (q (w 0x271a5d4c987064e 0x1bbc47786190ba6 0x2e9c5d44bab89ae 0x207a5d3c2db0c1a) (w 0x2eaa5d6c803064e 0x20b441784b708c6 0xaa419387850f4e 0x49c3d64bab8206))) (q (q (w 0x58c16d8ba70026 0x2a5c30c47ad95c2 0x118c26b86ef11de 0x1e944098811096e) (w 0xb6c08182a90f06 0x2a5e57081590bfe 0x17743d884b71131 0x2e9e2e988c88bbb)) (q (w 0x2ebe3bd85d30eed 0x2ec623185d315e9 0x56454b860d1755 0x2a5e2ff8ae1086e) (w 0xb6c54b860d1759 0x25ba54bcae102ce 0x2bd42e8863b0afa 0x204457c8463094e))))) (q (q (w 0x40c15487830f4a 0x76c0d78b9892df 0x269c26b88291666 0x20941e689c7094e) (w 0x1d843c287a7105a 0x2714086896f064e 0x18143048bad16e6 0x10dc08182a90c1a)) (q (w 0xcdc0ac85ff05b6 0x2b840b3833302c6 0xb6e54b87ad001a 0x3416d812f1749) (w 0xb6e57083330f5a 0x2c5a3d6c60d1751 0x96f88b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(33,7822338328240803946633),(34,9298240000218438680622),(40,950366185211486346),(43,124824321182498850242396171),(51,16616688715103144019930474951534026758),(53,85837127803408787347546131),(55,119309225959478),(73,4612208489316382900253),(129,1515673),(130,1117015867454570648),(131,4169450602750334590993),(132,819754099772031030),(139,1053962723422060682),(140,819741454247182390),(142,6973688968326947758134),(144,133603280502931),(150,123709353738286),(164,309519165923789313520106602544),(180,100059182235664),(185,80273610948643),(188,1378131176279400466),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(195,14905419600110310195234),(196,873793445264703622),(197,873797843311214726),(204,107214464712872),(206,13208413748962376736809),(207,10846928735012546469894),(215,12416622762),(216,1040454671439437878),(217,1035923583082487942),(218,1035927981128999046),(219,1121496374854443154),(227,130870057148278909912268808),(238,1342097980676988938),(239,1342130966160048171),(246,1058442130840731787),(248,1053937981860438154),(253,103365838323851),(254,4612172460519363936285),(264,15237479035876024123439),(268,1085473624813813926),(276,1080943079768596527),(277,14020088508102268911676),(284,100616991817774),(299,7084382987553988771984),(303,194621209362531),(310,1089971177462849682),(320,1135041812513849533),(323,480499473734255572127530993747382554083357),(324,11289664106879730769938),(325,129359527279262152077803575),(328,1121520017039089872),(329,129204562903179),(334,9150688575525389566132),(342,1116976274834137143),(343,1544788004676763728),(345,37783396492987540009615416),(351,123709555343453),(358,1008923428546740368),(361,139104597278893),(364,9150404751430072582169),(365,1761465),(366,864791195758510223),(367,9150287705671201398812),(368,12617859215),(370,1116994424628682904),(404,213859307012142),(413,80273610948675),(418,8892375605098747134086),(423,14499591248083033849922),(439,309521584070576447957271765017),(441,126458200129735),(442,117661167575174),(443,126457260597382),(444,126458200121478),(449,124523196739434889154707464),(451,6715407537944660877366),(454,132506990485680),(456,13392881195197366206520),(457,66195256453005795235356810),(463,7895990143215137570841),(467,193521630584920),(471,119860459298954),(472,128656552321162),(473,128657491845258),(476,183624683593798),(477,129204563075226),(479,126941195970631135958482956),(484,9298244509318241452204),(486,819708464468508697),(493,29319845722928921377816598),(496,3579082729849721864214),(501,96768768458795),(502,1558304301117038618),(504,8892357587952331268290),(505,76171219020335037466517712),(506,14942313105852063088706),(510,100065961099318),(512,284756435538809090376894529542),(514,193520556802065),(516,164713781428663573040849659881202540625954),(524,1089990970954121427),(525,981902380739747986),(526,1089988771796639890),(527,1089990970819895442),(529,127243722573444371188432916),(534,34760417753075723381850138),(535,34760417753075723381850126),(538,508960090112999494),(546,27506309415048039130251290),(547,896316392680513670),(548,986406529451376782),(557,6715051743127529766928),(559,14698561738),(564,9187505488733838868674),(565,133603280724138),(568,1049465169229701254),(569,1026942225639678146),(570,125903880405126),(571,1544801199621603384),(572,72543851202621598749753488),(573,9187505493132019597506),(574,436897547333189649),(575,1040428282691272873),(577,869298644146520118),(587,120960977551507),(590,1085463728873414798),(604,9297942706013082640430),(609,9335079443522806939842),(612,101716571013289),(618,16242229475),(622,299615645461932318731236999185),(629,194620672491619),(630,1067481768574460076),(631,13208413754460270772294),(633,128658297348290),(634,15302680791),(635,133056612294850),(651,3579078221851175133210),(654,436897547735875598),(656,12617859219),(663,6715258910908740976686),(665,14698496083),(667,2271889873848535090615370251567138),(668,13282196222757367775272),(669,13282196226605859799080),(677,1117024664621465768),(678,1117020816129196200),(680,69293514628534381390676508779802746962),(685,95665162469422),(690,581900735574752482063663251626),(705,5132063721132041249219137427275970),(709,1139531665762648237),(710,1135039063399416012),(711,1080994218401956012),(712,9298226494919463903404),(713,1135039063399170220),(716,1630361895557619754),(721,1085473625686343849),(731,1914088672081961002),(740,9335146996966924714138),(750,1135026963334570077),(753,13724918087124272185396),(754,1058470171877130378),(758,12148097178),(761,824254950485901447),(762,1117027414004367540),(763,1135041812513849524),(764,1135043461982617780),(785,4169432588351825379376),(794,136355885326525),(800,14351864145614343323654),(801,8633945522390900760714),(802,14499438098204019736582),(803,14647012050793696149510),(804,14315123789751604543522),(805,14942159955973048975366),(806,15089733908562725388294),(807,15089887040847405711394),(808,309521584070576447955929595929),(809,3481969),(810,1544793502637580330),(811,3547439),(812,37782916774058281973399612),(813,14499591230488700059682),(816,3514641),(817,3547409),(818,3350807),(820,3547417),(824,3547421),(825,14647165183078376472610),(826,219906620964910),(827,215508574453806),(828,8633778873259755880545),(829,1860035030454681622),(831,487301465229079083184048208329127470645254),(832,128452353245149422426865676),(833,127005807755318),(834,3219755),(836,163421989456102916485516705798),(837,3350827),(838,2810191),(839,118209245298823),(840,3186995),(841,3219763),(842,1801469541252227090),(844,20771479616325677961960456857401491490),(845,126034501605920164077453324),(846,126034796753829742013726740),(847,80273610948709),(848,1035908187906162790),(852,3547457),(853,1089951383434608754),(854,8670996655217579475082),(855,1080944184179867760),(856,1715922041670615066),(857,15052993570294320398402),(858,702641815480746012),(859,1116972981198831736),(860,3579078226249758515226),(861,1053922586415644778),(862,1139516821013364889),(863,15705358563),(864,1103514963975757970),(867,3481935),(868,9150598489787470610632),(870,16711975139),(871,15302680759),(872,436897547735842830),(874,4464634540575601393744),(876,7302553858654636807934968194465862),(878,1085497268139204777),(879,3416411),(882,3514715),(884,5030641767175432444328564204421298),(889,73148092724470731120984203),(890,12322906983029065572432),(892,436899746759131150),(895,3383655),(896,864790096179986600),(897,2941263),(898,3481959),(902,14698381482),(903,3416427),(905,1121502422503899308),(908,2028466290842526529400892685508614),(910,3121521),(912,1878069771875745852),(913,190770636734478),(916,3383667),(917,3416435),(918,3449203),(922,5111781311226121239412233716981960),(924,37783396497499936803749944),(925,1117027414004408500),(926,68915929865480813025755282),(929,1544798451580813394),(930,1558304301049856026),(931,1085489020191482032),(933,209463475404888),(934,20106703344301110340738612848971055138),(938,1053937981860438171),(942,128657021845651),(947,136355885244596),(960,684627416971264024),(977,36574286084332234618626073),(982,968369587195297926),(993,4169432588352093814832),(995,900821640501395593),(997,819735405792378934),(999,864771402066083904),(1000,9335079442422892560538),(1001,309519165923789313520106438673),(1002,626472622171585122908373622984),(1003,963869287847886934),(1005,981864992377716826),(1007,1008886590141939808),(1009,1630433364417462314),(1010,14765744323),(1012,9298244509318241714379),(1014,9335151511563212128460),(1015,12617924765),(1016,124806851911818),(1017,3579082731499056414794),(1018,1135006073687965820),(1068,262474119589653374185372729350),(1081,968379483403927686),(1133,8264925050529462878257),(1134,864786795631353905),(1135,1053937981860438159),(1136,196819561537603),(1137,616566986015765833424005963970),(1138,129205234163866),(1139,2941249),(1140,9150621011627119288416),(1141,9150621011629736509529),(1142,9150666047626010296409),(1143,3449209),(1144,810743601982406702),(1145,3088753),(1146,9150566928848098377817),(1147,188572754477144),(1148,8892389104352958472334),(1149,4464580493530641137689),(1150,4464634536726706651192),(1151,13872496542763753201752),(1152,8855473062466563088465),(1153,1562805702123634726),(1154,16443154602),(1155,3023183),(1156,129204361674894),(1157,8855419025868775497821),(1158,1585329197751664657),(1159,12987489730266156245072),(1160,1094481374092542086),(1161,118209782169742),(1162,36574175493949131160223792),(1163,126457864577158),(1164,139104596893867),(1165,8154325639884241059904),(1166,1139543212648317130),(1167,103914385932352),(1168,1053937976423833646),(1169,3121505),(1170,963850593868234838),(1171,6715272446999947296814),(1172,3121487),(1173,3514721),(1174,3514703),(1175,3383643),(1176,3579078226249758883869),(1177,27808651554922487624187926),(1178,1134987379708313724),(1179,2028448957264014187371642338213922),(1180,9335079445721964413122),(1181,16980418780),(1182,3449175),(1183,3383639),(1184,3088727),(1185,106115221553213),(1186,9150548936445525671993),(1187,9150593984536427307062),(1188,2892119),(1189,3416445),(1190,1117015859333111863),(1191,7896075762191498395694),(1192,869296444452053116),(1193,9298028306845622304814),(1194,14315123807345938333762),(1195,1117010361103884343),(1196,16980418748),(1197,120960977100942),(1198,139101174382746),(1199,14698070158),(1200,10402971738),(1201,129204428857510),(1202,96217603424395),(1203,11745280139),(1204,12886393006),(1205,1540287703315832914),(1206,129758144315567),(1207,37783396492986990186651673),(1208,1085473625686343855),(1209,1103514961828012178),(1210,3383631),(1211,1657454962584191024),(1212,76473708761179824573505709),(1213,2842967),(1214,34760011924706101771681818),(1215,129204361674891),(1216,1040432130981970062),(1217,8929260079443331440723),(1218,9297942725251046023214),(1219,783706608773414958),(1220,8634085096041432768608),(1221,139104060408001),(1222,74962293209726508034556072),(1223,869295345141883022),(1224,106115154485418),(1225,132505715417264),(1226,9150548926544216793134),(1227,9298167939323382202461),(1228,129206173802669),(1229,13872514559911175847992),(1230,3383659),(1231,3023211),(1232,309521584107469915760302956561),(1233,76171219020309195453202601),(1234,1058471269174272173),(1235,36574175471427282584936465),(1236,118761685803158),(1237,36574286124867379909812249),(1238,1008921229120831632),(1239,34156139382762341008801834),(1240,120410953081003),(1241,1135037413930401964),(1242,12416622746),(1243,2028448957264014187361744988487686),(1244,13651113095330943262770),(1245,13872496542212319518776),(1246,13872496542762679074841),(1247,1670901989993283640),(1248,36574286205938771480215602),(1249,8053899350),(1250,8929070910122409279634),(1251,7651115062),(1252,13651153631026661179442),(1253,9298167940976341516444),(1254,8486322025257252348046),(1255,14765744338),(1256,13872496542762679066649),(1257,10335928343),(1258,537330963343554408828233695367),(1259,14020088509751603503133),(1260,129207784136843),(1261,1008924522420543584),(1262,8892393616199057277072),(1263,129207784038539),(1264,1589837195895308344),(1265,13872496541113814548536),(1266,1139543212648317098),(1267,7505387898412236316570225952514146),(1268,129204428857486),(1269,247615514018863101733507317766),(1270,13577312602189237452817),(1271,16710811702),(1272,2028466291749516060052333485178886),(1273,1504258905759424519),(1274,986406529451376787),(1275,3579082731499056349210),(1276,120960977617043),(1277,3481963),(1278,1139531663749259406),(1279,103915594293390),(1280,96218677321870),(1281,3394610782213591580686),(1282,9298023808193931870364),(1283,9298023808193931911324),(1284,1085496718383251629),(1285,869298094457880745),(1286,37783101309053563839332412),(1287,14698299562),(1288,824252201505603735),(1289,58639506969398910215340166),(1290,14698438810),(1291,139104597278913),(1292,130307229155533),(1293,9150449786876590481433),(1294,8117432186923073249344),(1295,13577366650333239574576),(1296,3449191),(1297,8412728729038447247554),(1298,13208386729563971436582),(1299,873796744135131270),(1300,74962293209726508034818248),(1301,8412728726839155589314),(1302,264950604278852041718247383122),(1303,127006478893120),(1304,9150449853405299318936),(1305,13872496542762007986201),(1306,16617053857904989653505839888341221385),(1307,3122240455364105195389349438561857214248787978),(1308,133602945089690),(1309,106114483306650),(1310,9335169527061367455961),(1311,5111746643766495886253055193694222),(1312,3023201),(1313,783707158931955850),(1314,1139544861244612796),(1315,12953469085),(1316,3948040130967424344078),(1317,84629271881429188815798289),(1318,4169450606598088638534),(1319,599233709292125307270466207938),(1320,14698381490),(1321,1508759207657799760),(1322,8929043883025207804043),(1323,4169401060405654667278),(1324,13356005721448725102666),(1325,3579064714900986707990),(1326,824254399454986286),(1327,32342381650910976496189482),(1328,3948044635120968810538),(1329,36574175471427284195803161),(1330,3579082731499056414746),(1331,35063091961364546388115530),(1332,7158124910807975280774),(1333,193521630584924),(1334,12617670699),(1335,436897547735875654),(1336,9298240006267967611082),(1337,1657386792527921249),(1338,1585333595798208537),(1339,72846340947976033335263408),(1340,12618009843415447429145),(1341,6973652939529928794158),(1342,7158129430352400441490),(1343,130307833028746),(1344,72846045570359781437407376),(1345,309521584070549424159477661725),(1346,1950162546862784560),(1347,3514711),(1348,14765744330),(1349,34760602292582301121052759),(1350,13577366650333239771216),(1351,9335169527061367455956),(1352,12617728051),(1353,3039579),(1354,1139544860908757171),(1356,1878131345130946652),(1357,114852565094406983399596124),(1358,981902926401323098),(1359,132506990485703),(1360,9335106441478050889866),(1361,1094470372801699886),(1362,1085463728604979342),(1363,8929093426470473384082),(1364,1085496717980950733),(1365,4612208489316651565116),(1366,129207382007947),(1367,1117027414004367539),(1368,139101174317210),(1369,76473561110659443088392348),(1370,1089975025887764626),(1371,1089971176791556242),(1372,129205234016395),(1373,8929215044004330766538),(1374,9298240006267967471818),(1375,129205569691802),(1376,245127845437653925773738852358),(1377,8634067138824306376842),(1378,9334903783343110029358),(1379,132504104665261),(1380,193520556769297),(1381,9335169527061300019373),(1382,139104932823221),(1383,1089974476131958954),(1384,247603725590029681966163705866),(1385,6715398552734161813527),(1386,132506721845329),(1387,12618090917005437370455),(1388,136128400889713847613745612530153840263174),(1389,1860043276859138130),(1390,436897547064320014),(1391,139104597016685),(1393,1139544862318100653),(1394,106115221553325),(1395,183632065511438),(1396,1139544860908953803),(1397,1139544861915447469),(1398,1585329197751697425),(1399,1589832798117167152),(1400,96217603424391),(1401,14020088512500852293692),(1402,4464634536726975152184),(1403,8265136760399987286172),(1404,5030631862445970800566977033601070),(1405,1085497268072095913),(1406,1715937986267119672),(1407,133602072543379),(1408,508966138500882520),(1409,1585333595798167632),(1410,990912328840200339),(1411,9298240006267967193242),(1412,3039575),(1413,84628054112583101765001223),(1414,1080994218402029740),(1415,14020088512500852424796),(1416,4169432588351825117201),(1417,12618090910408166268950),(1418,12618090910408166268998),(1420,27808651550416138681237526),(1421,32342566118351713927315536),(1422,1139544312226742453),(1423,2974031),(1424,1089988771796639923),(1425,1139544858761240749),(1426,73148092724476231900414098),(1427,4169450602750334599185),(1428,120410684416142),(1429,963870935705796694),(1430,963870386017198219),(1431,7896030706951422820438),(1432,1089992620221554834),(1434,14020088509751939129404),(1435,129207784546474),(1436,1504258906229702670),(1437,569517102982069618609310728327),(1438,1657386792259026961),(1439,1008885488952279121),(1440,1585335794821431325),(1441,1085496717980573866),(1442,1504264404458881038),(1443,8929034874177625145458),(1444,139101173817437),(1445,8412584591307564245127),(1446,8412526042313250930856),(1447,8707800051580771631158),(1448,8707682954685549297681),(1449,11812593803),(1450,36574249231379233229168666),(1451,34760196396652087829258266),(1452,71333560152741101678542877),(1453,12617859211),(1454,873801693615481002),(1455,873801693615481005),(1456,1089992620019769490),(1457,37783101309053011197304846),(1458,96218878525582),(1459,9335169527061367193780),(1460,103366509650090),(1461,864790096045736000),(1462,7084360468456138932288),(1463,56826228627673894269403165),(1464,103915594293383),(1465,119858982666330),(1466,103366375194771),(1467,10067533966),(1468,10268860558),(1469,105563519238208),(1470,3948040130967424417809),(1471,7896071221203106996288),(1472,436899746356011022),(1473,1860043827621675046),(1474,824239005419749478),(1475,5276250743573549113361),(1476,986399381082292371),(1477,3948040131521340907534),(1478,127006478434358),(1479,227054520451086),(1480,1035945574924869696),(1481,133603548258368),(1482,1139543212648366256),(1483,25577393810342749760629556947743772732714110763015),(1485,9335142472474495918250),(1486,1504261105521393734),(1487,1504261105521393678),(1488,995415378779332754),(1489,96217066496016),(1491,8929278042715825545322),(1492,819750799492071558),(1494,123157517549664),(1495,9298248963432396005392),(1496,37783396492990289057087513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5e41483271019 0x2b8640d83270ffd 0x296a33dc36b0cf5 0x26542d783d91546) (w 0x75c08182a915f2 0x2cce1b58a5a962f 0x269c41485af07b2 0x1d844168947104a)) (q (w 0x180c58b83270f0a 0x27142fd82e303ae 0x2b8415482f5016e 0x2eb44b48337019a) (w 0x2c4a58bc103136a 0x203c22a88f791ee 0x52c58b4b998f06 0xb6c4b4816302ce))) (q (q (w 0x2e960068a12962f 0x54c17a89c500ba 0x2e645b9812f0e1a 0x35c3fe8b1702c6) (w 0x59c5d682db15c2 0x40c193878312d2 0x24fc551843e9733 0x2eb422a84d70dd6)) (q (w 0x1e0c06b896902ce 0xb6c5708103064e 0x2fc3604aa39732 0x126431e82f50b92) (w 0x12dc5b98813025e 0x1e9455184a1094e 0x59c5d68159064e 0x20922e4c2db12d2)))) (q (q (q (w 0x271456e836b0c06 0x1e1422a81630ec2 0x25a40b38bad0b92 0x40c16d8ae100ea) (w 0x2092551cb1702a6 0x2e945514b9989d2 0x25a42e4881902c6 0x54c17b805d05ea)) (q (w 0xdac41245c9962e 0xf544ba83829547 0xe0e1f180410a5a 0x14b615a84590565) (w 0x1c941ea837d0b41 0x28432f866112ea 0x1d8232fc3e90082 0xc9c3b0466180f6))) (q (q (w 0xe6c4f84b178ebe 0xf2c2c74ba58746 0x18f431d81eb1757 0xc1c13182f09767) (w 0x85c11d82410032 0x2ede1b58adc976b 0x20925dcc1eb0bc9 0x4225ddc83f0646)) (q (w 0x15aa5decb6b0646 0x180c3744bbf83d6 0xe841f489ae9783 0x1d841918762935f) (w 0xd5c1ac84ce9787 0x265e2ee8996899f 0x173c0f5860309e5 0x6c09080bd0a42))))) (q (q (q (q (w 0x18ec5d5863c89e7 0xf225e2c27d1757 0x2e825e3c21f03d6 0x173c30284938926) (w 0x2f262318b269743 0x2f2e01680330445 0xb320f1c1e31685 0x149c2ce42cd86b2)) (q (w 0x10ec34683d08b3b 0x9c40568288979b 0xa26186833884e3 0x18ea5e7c53d0b55) (w 0xa225e8c5ef0622 0xfc42724bd385ae 0x2f5e129828897ab 0x12625ecc57d0c75))) (q (q (w 0x11643d14bdb824a 0x1a4634886488f47 0x106020803f126d 0x200a49bc4071631) (w 0x11643ff4995932a 0x1e0c300860d1022 0x18343c64bdd8fee 0x11643c24bdf8f0a)) (q (w 0x21c1fc4be1905a 0x1e0422c86b697c7 0x3ac0d4803897cb 0x11643c84be78116) (w 0x11544524be988a6 0x1e325f5cbe90f3a 0x2cf25f6c87708c6 0xd741fc4bef8ca6)))) (q (q (q (w 0x2fb444243f986b2 0xe844664bf197d6 0x2fd6306892497e7 0x2fde44f84550f2d) (w 0x2fe63cd84551145 0x13925fdc05d043d 0x2dfc4234bfd87b2 0x88a5bfc6010c1a)) (q (w 0x2c242df4bfb97f6 0x88a584c4071626 0xf220e6c1d3039a 0x86c17c4bff8a8a) (w 0x39c13381531803 0x301609581529807 0x46c0b18bb90cf1 0x1f7c0c18153025e))) (q (q (w 0x19e60b38b77180a 0x2dde21f836b1305 0xe842748903091d 0x240c5dc88629207) (w 0x21ac350840706d6 0xc8c1fe86070356 0x21cc0be8183124a 0x4ac4b0812716f6)) (q (w 0x54c0cd810d025e 0x7a451341ab8cf2 0x20d233cc2f505ee 0x265a439c81b0646) (w 0x422602c4a10932 0x1f2a603c24d04a2 0x13da604c0df01c2 0x140c36644f78696)))))) (q (q (q (q (q (w 0x1b3e28186ce8d9b 0x13b227ac50309e9 0xd2402844ed840e 0x2d8605e8b6080a3) (w 0x1ba2c8c5070b21 0x3bc595406f8646 0x111e01b84469657 0x2fb20d8c60b0361)) (q (w 0x38c6044bed97d2 0x1cf600c873c9813 0x25a24bcc19512f1 0x244c59742dd85ba) (w 0x2b060bd8ac0965f 0x2b2a4d2c1951349 0x5dc3444acb8326 0x1f461b087d08d13))) (q (q (w 0x1a625ffc18d17fd 0x13f43a644ff89fe 0xe0e1b483828d33 0xeba3a6c7e5149d) (w 0x293e2b0856300ca 0x13ca39ec1990e79 0x4c52a44f384d6 0xe0e232838294ab)) (q (w 0xdac1f3807b07a9 0x147c2e584d488cb 0x30361728ae49817 0x125a557c5c5155d) (w 0x101c35c4497897a 0x1e41b683d4981f 0x304e03a89d29823 0xce260ac14d0441)))) (q (q (q (w 0xf9c3bd4c1785ca 0x306e1f387589833 0x2d3460ec2bd0671 0x30861ab89b2983f) (w 0x140c1af8507149d 0xb0c15e88f09847 0x141428385aa984b 0x30a61b588c4984f)) (q (w 0x3400d80131425 0x63c30581b29427 0x3086610854c8367 0x296a615cadd0ec5) (w 0xf9c3ba4c2d819a 0x1b42617c4db074e 0x2edc3bc46d187ca 0x149c23b843e976f))) (q (q (w 0xf94599447786d6 0x231429388d89863 0x30d659c88809867 0x11e261bc5d30125) (w 0x11e61ac835d084e 0x25e08080970285 0x28261cc0770c95 0x18ea61dc03d00f2)) (q (w 0x2fbc39f43318662 0x2fbe49f8ad68e7f 0x27da61ec6011021 0x3ac53449f7894e) (w 0x18044234c3f81ce 0x310e20384449883 0x164e2b18b370b25 0x3116460852711a9))))) (q (q (q (q (w 0x54623c01914d1 0x8ec12081991696 0x5400c86a09893 0x2d2e120823b1696) (w 0x312e0d480eb054d 0x3c00a80190d6d 0x194c4bb4c4d9172 0x313e2b78b2692ef)) (q (w 0x31464448b1310ed 0x174c4434c539146 0x183441a4c559106 0x31662318af498af) (w 0x23ea39ac3c10e69 0xc1c5a648fb87ce 0x2d417a4c5b8612 0x26443aa82f4816b))) (q (q (w 0x262a62ec3070326 0x94c5054c5f8afa 0x318620385b89417 0x318e5ee81611329) (w 0x2b8e2c4829d15c5 0x319623184b715e9 0x23fa633c60d0ffd 0x174c45d4c698e7e)) (q (w 0x2d1a45dc8b9116e 0x6435b89350ba6 0x22ee45d800f002a 0x1c62c680710415) (w 0x60a105c1eb0ac5 0x140c00780150032 0x31ae130873c8b1b 0x17da636c23b15c9)))) (q (q (q (w 0xfa43bb44298852 0x234c2e988ce98df 0x264410a833898e3 0x7dc5684c73860e) (w 0x31de2e9882c98eb 0x90419c4c799056 0x2f8440d4c7b85ae 0xbcc29081b698fb)) (q (w 0x4c45c482f4836f 0x31fe22c84769713 0x2af2640c1eb16b9 0x2af61a5834706a6) (w 0x4fc06180c500cd 0x24336413f8282 0x69c1534115822a 0x1c7450f466d84b2))) (q (q (w 0x984178471d8456 0xa1c26b4c83861e 0x9a613482f2990b 0x19025e2c1931789) (w 0x9a4565440d881a 0x2c4a134c30903ce 0x2c342fa4acb88b2 0x23f2586cbab16ce)) (q (w 0x320a643c46307de 0x1ac45794c838246 0x99c17946b18962 0x1ac620386b09913) (w 0x322e586820716cd 0x32362c982070ac5 0xf22516c4071459 0x248c5794c219842))))))) (q (q (q (q (q (q (w 0x90423f492389ae 0xc4417a4c8f83d6 0x39c07587809923 0x5400c87809927) (w 0x32563c9800f0f26 0x6400a800f0d75 0x7842904c97915e 0x64007817e9933)) (q (w 0x32760d1821e9937 0x5c00886011751 0x13a45164ba98036 0x4c0328b24945b) (w 0x1334386812f03e2 0x11ec31e81590856 0x169431285fb0bfe 0x18ec283857d0b0e))) (q (q (w 0xce412789711752 0x3c0bf82f288f7 0x2c960cc8019002a 0x11ec28485ef0e7a) (w 0xc3419c824f0b46 0x14261d0888888f7 0x5f40bf82190e25 0x5400c800f0332)) (q (w 0xb5c16885070b12 0xcc42d5471388f6 0x11ec310861d0e26 0x11ee18682f28663) (w 0x2c4a389c30d0c75 0xabe06b8455055e 0x1ad43ef84a70fb5 0x6400787de9753)))) (q (q (q (w 0x2e7c4134c9f802a 0x328e38785569943 0x327a652c0150039 0x3c3504c9f9136) (w 0x329e45580150032 0x22f25a3c019168d 0xf541e9836b0742 0x8a446e88429953)) (q (w 0x32ae043849c8453 0x88a518c1931461 0x8245ae4cad8346 0x8f412187d6995f) (w 0x1a4634881789963 0xc2c11584b70f5d 0x80c1e4422b85f6 0x8fc3eb4bcf979e))) (q (q (w 0x4340a94cb3848a 0xfae03a83ea996b 0x32de13b827512e1 0x16ba65cc5411729) (w 0x130a1cac395071e 0xbc238438d871a 0x32ee2a18a768987 0x18f265ec3ef0b3d)) (q (w 0xf945314cbf8bce 0x264c1e583629983 0x129431749938b5a 0x33162f4863c9987) (w 0x264a663c57d0b59 0x2f45d049938856 0x9ec31d4ba18b9e 0x13a42df4cc984fa))))) (q (q (q (q (w 0x2b561138ad49997 0xbda666c07b0ed1 0x101c4e44ccf940e 0x334e0f083c899a3) (w 0xbd417c82010641 0x335e1f788d299ab 0x296a66cc2090641 0xf7e1b3845107be)) (q (w 0x1de224ec49d1085 0x336e20284d708a6 0x33763e08c1b1605 0x12dc46c8c191605) (w 0x1dd2581ccdb19ba 0x2bb266dc3e707ca 0x1e1a66ec4b7050e 0x11944474cdf88aa))) (q (q (w 0x338e25288f699c3 0x8f60f0823d0441 0xb6615682d90f09 0xab61568a1b0f0d) (w 0x286e3c383250f05 0x326e0cc80151935 0x339618a8311193d 0x233a5c1cb830dd5)) (q (w 0x2d1a673c777164e 0x1ec3bb4b47916e 0x1942af8a7e99d3 0x33ae03d876294ff) (w 0x33b641c83251005 0x261e4c383250f9d 0x20044078ad71011 0x29ac5208a7299df)))) (q (q (q (w 0x33c61f287c294e7 0x33ce46984a51125 0x33d63bd84a50ed5 0x12ce25a84b30d65) (w 0x185225ac97508c9 0x324267bc50109fa 0x329267cc01518d6 0x1972652c00f0032)) (q (w 0x19ac089465d8c8a 0x19ae05781138c8e 0x13ba67dc4651185 0x139c28c4cfd86d6) (w 0x1234200848a99ff 0x3c00c86b49a03 0x643574d03802a 0xf22682c015001e))) (q (q (w 0x2242683c5ab0412 0x293a684c8cd094a 0x247c3d44d0b89e2 0xffe1ff89b69a1b) (w 0x74c687c1ff1935 0x2c34129873c9a23 0x2b8a689c30d12b2 0x1ec3b84d15863e)) (q (w 0x22f423287729a2f 0x63c0c982589a33 0x347612783389a37 0x6400a800f0fb5) (w 0x34164598d049a3f 0x347a690c36b117d 0x118c3ab4d1f911a 0x135c26c83e70ef2)))))) (q (q (q (q (q (w 0x349664d847a9a47 0x3292693c95918d6 0x118c46c4ca58ede 0x12dc3e04d298f3e) (w 0x135c2528c189a57 0x12946944d2d89b6 0x11544434d299a46 0x34ac46c4d2f8f3e)) (q (w 0x34a66948d2c9a57 0x135c26c83e511d9 0x1f4c46548ed89a6 0x232a696c77911a2) (w 0x1e520a4c8d10292 0x1ec3b54d3188aa 0x224c14388949a67 0x225c3d888990fb2))) (q (q (w 0x33ec4424287909e 0x1bd468b484f8ef2 0x18ba67dcd191952 0x345e443888518aa) (w 0x3424449822d189d 0x313e31384a519ea 0x233a684c1931a29 0x338e469889319c6)) (q (w 0x2f6c17a87d11641 0x2b22262c125098a 0x348c6948cf511ea 0x33d46278cd69593) (w 0x1dda590c4db09ae 0x18044424c4f87ce 0x98462e4cd78c1a 0x1dd45d788fe98bb)))) (q (q (q (w 0x2e3a480c7791202 0x34725c7c6eb07ce 0xb0c5eb4d15863e 0x2c8e5918baa97af) (w 0x161414e831f15d5 0x15041e4429d863e 0x2bae0c68253063f 0xf9426d82110dd5)) (q (w 0x347610382588423 0x167269ac4a51245 0x1dec3b987750ade 0x231c63889b89a6f) (w 0x15bc5d34d39919e 0x22f42e98b34974f 0x2cd645f88c51182 0x1de269dc22d1621))) (q (q (w 0x1edc681416d82da 0x2b940f38c8c8f6f 0x34f622980929a07 0x23043dc887d0ba6) (w 0x12d43754d3f918a 0x231425ac77b1606 0xea45388aba9a83 0x26e445543a986ba)) (q (w 0x350e3008b6694e3 0x32f63bc8cbd11a1 0x306660c84b71835 0x306e3cc84551101) (w 0x1eba5fbcbf710fd 0x234a6a2c77d08aa 0x234c619877b1a76 0x2cac47b87da9a77))))) (q (q (q (q (w 0x351e07380cd0d56 0x33326a4c07b0ef1 0x33366998ce911ee 0x325462688bb18b1) (w 0x1adc5d889349a97 0xf825d8c6ab0f02 0x292443a4b7796ee 0x2ddc3b487af10fe)) (q (w 0x135c375893f199a 0x8a6106822896ef 0x25a2649c0e31925 0x22ac5a54ccd82be) (w 0x2f1613d8bc49697 0xa72684c3311a11 0x2dc05a429d8326 0x2636613898c816b))) (q (q (w 0x11e2571c19315c5 0x5dc5684479884a 0x31d60bb8c7495a3 0x32ea601c1271805) (w 0xc5c2624cbb86b2 0xa1e4458286898b 0x31ca65dc3511975 0x309c4c94c73857a)) (q (w 0xea655483a89327 0x24d2554c99716ed 0x1aac35a86b7186e 0x1943798aa896ef) (w 0xbd417d8b7703de 0x56430582a505f2 0x181c3008bf102c6 0x52c066815f09a6)))) (q (q (q (w 0x1472554c0e701d6 0x128424d83991832 0x185428788aa9a9b 0x22ec64d85bb0426) (w 0x9840ed8b47189a 0xbdc113825304ba 0x195c563833905ea 0x23bc37587290dee)) (q (w 0x18c46a0450f8dde 0xf9c1e948ab9a2e 0x213c30a8baf1a83 0xba4292856b0732) (w 0xbc00782a703b2 0xc1c613808d0052 0x2b1c4ef850f066a 0x1bac4ba860b09aa))) (q (q (w 0x353426b86ef11de 0x4bc554815300ea 0x18045f8815902c6 0x57c269820d0c0e) (w 0x136c60c84d683b3 0x2ebc1f38b389833 0x1bca6a6c61518aa 0x26cc4ee4d4f80be)) (q (w 0x45c20e89dd86ba 0xbe419a82671a9e 0x54c0ec88df05ee 0x8342698607025e) (w 0x7665638aa902c6 0x234174802f054d 0x3140a14d518bca 0x8344ef8d508287)))))))) (q (q (q (q (q (q (q (w 0x22526a8c15309aa 0x18bc2e983d919f6 0x15b425a85250b62 0x213c4558d3f1a9a) (w 0x1bbc47786eb12ea 0x135c376894b1a2e 0xcd46a884d3132e 0x54c03a850f05f6)) (q (w 0x135c55481630c16 0x2fc40ac81d9132e 0x57c26986070c02 0x34cc5aa8768896b) (w 0x66c109807b19d2 0x213c0ed82ef054e 0x1bdc32b84d50bca 0x265c26b86eb12ea))) (q (q (w 0x1cf2287c10d09a6 0x26442b182f30a0e 0xce4113850e8b63 0x76455481630c16) (w 0x181c3008bf102b2 0x12d4095815f09a6 0x309c0d3800e8a1f 0xc1c0d3cb77054e)) (q (w 0x143c17d82eb066a 0x181c3008bf102b2 0x2b1c554815f09a6 0x143e25a81270256) (w 0x325c5a388bb14e1 0xbcc129825d0e7a 0x69a2f2cac70672 0x179417d82eb066a)))) (q (q (q (w 0x49c2878c5d03e2 0x1bac39484b50256 0x2b1c0ec899709ae 0x18045f881590c16) (w 0x57c269820d0c0e 0xa6417a41a79552 0x12d60d3833303b3 0x309c14c89a51649)) (q (w 0x1ec5c58ce08a1f 0x2bd462a8baf1a32 0x143c2698997109e 0x265c26b86eb12ea) (w 0xcdc19984b5025e 0x69c15482c3057a 0x2fc40b181590c16 0x57c26986070c02))) (q (q (w 0x11546a341a78c1a 0x12d60758c93165e 0x5fa287cce31101 0x22fa2f2c0eb01ce) (w 0x15b4455c59f186a 0x89c1e983990ac2 0xba44ba86530672 0x306415386eb0de2)) (q (w 0x58c0ac802f19b6 0x1d40af860117e2 0x2c1c0f785e502a6 0x134c303860b09aa) (w 0x54c04681a7157a 0x2af458381ef0bca 0x182c106860709aa 0x31c24c8c163034e))))) (q (q (q (q (w 0x34b43178631174e 0x234469c88be934b 0x1de41f7814894e3 0x24061f789008293) (w 0x287c2d085271179 0x97453881491202 0xce417a8149844e 0x252c47789a505f6)) (q (w 0x1bb437787290ca6 0x265c59086eb0de2 0x1bca2d0cd3b09a6 0xa9417c864300ca) (w 0x182c4c885a101ce 0x181c300815f17e2 0x5640b1820d09a6 0xd745614901834e))) (q (q (w 0x29c608b841d084e 0x4c0464aa99a9e 0x24040a98aa9001a 0x58c0ac89910b42) (w 0x2fc410681a70c0e 0x182c269815f0c02 0xce40a482f28b43 0x252c47789a505f6)) (q (w 0x1bb437787290ca6 0x135c69d86eb0de2 0x58c300864317e2 0x265c095860702be) (w 0x134c0ac85a1025e 0x526305820d034e 0xbbc0bf866d0671 0x2af4681859305da)))) (q (q (q (w 0x49c0a4860b09aa 0x58c2d0814b0256 0x52610681a70c0e 0x22b44668cdd1191) (w 0x231c46587bb0fd6 0x29941a083ed0ee6 0x2c843758287125e 0x2fc4086812f132e)) (q (w 0x58c0ac81d909a6 0xb1c0d3860702be 0x1dba0ecc1490666 0x13e43f0885719ba) (w 0x31346828b470f6e 0x13e617a8abf18d6 0x31c45d784dd1305 0x336c42788fd18aa))) (q (q (w 0x1bac143897514ca 0x434097899709ae 0x7643058d3b09f2 0xb0c154816302b2) (w 0x57c5f88333057a 0x69c3038149058e 0x2c54425414989a6 0x5220d3c33d10d2)) (q (w 0x2f2435741498c1a 0x7663c0801d0d6e 0x1bc44ba86531155 0x1d466d84db0dd6) (w 0x94c2b682a502a6 0x9846358b670c16 0x256455882f503fe 0x89c0b18149061a)))))) (q (q (q (q (q (w 0x13e6269815f17e2 0x81c0f88d1305e5 0x16861868c5d16ce 0x32f4447859d1125) (w 0x1bc44978653091a 0x1daa321c4d70dd6 0x242c59387691886 0x129c3ac46438c86)) (q (w 0xe64321466d8ed6 0xbbc01c856b06ca 0x15b41538ce703b2 0x9645b381c903a2) (w 0x134c5f882271a36 0x13320ecc4d5021a 0x158431d83c30be2 0x94c2be8c5f1936))) (q (q (w 0x182c26a81d913ca 0x49c0a685a104d2 0x13e40a5812f0256 0xc344ac84d3041a) (w 0xa240af816302b2 0x326a0ecc6010292 0x2d5c35542598406 0x134c4b08ba9124a)) (q (w 0x1de2134c12b021a 0x1ddc3b4876b16aa 0x220460787bc89f3 0x13e22d0c8cf1126) (w 0x41c3b58759094e 0x31ac08685890b42 0x964179870d05ee 0xb1c5b38bf10ada)))) (q (q (q (w 0x57c0ec82c3057a 0x2564269815902c6 0x34920a4c149061a 0x346c64541d98e7a) (w 0xd5c1e38a28858f 0x18fc31d8431099a 0x149c58844f9832e 0x346c60e45a1845a)) (q (w 0x181c0a4431b8636 0x15bc44f41498c1a 0x23a439f86148c87 0x236c3b6860b114a) (w 0x229445385d3041a 0x21dc5f588a302c6 0x22840b3814902be 0x1cfe30381670292))) (q (q (w 0x1f864448509085d 0x353a3a1c7430875 0xfec08b884f8026 0x1cac2a848578e86) (w 0x101c52f45518dbe 0x1bcc44489970a12 0x1f7c17c81db00ca 0x52c07580e7054a)) (q (w 0x182c44e84e910ee 0x142453348699146 0x21dc4448997080e 0x228c27488a70ba6) (w 0x257c1b588568a13 0x13a44348509025e 0x228c2e98877113e 0x1426305889d114e))))) (q (q (q (q (w 0x39c15282930fbd 0x16e242bc14b01d6 0x1cb4286c6150a1a 0x122c4be86e111de) (w 0x143458a4869880e 0x1d3c49f872911de 0x31aa286c4070e92 0xbec17a82990b46)) (q (w 0x43455f850d15e6 0x226c444899710d2 0x182c44e88a70ba6 0x28a454c86c28b47) (w 0xe641ac82cd07ae 0x301424c849f09a2 0x126c3638ae690d3 0x107421d84270dae))) (q (q (w 0xdac006886907f6 0xea403a89df011a 0x215c2d1812f12be 0x226c0b181590a12) (w 0x174c43b815f17d6 0x1b3c45288a71146 0x8340b3860b113a 0xea6303873f0292)) (q (w 0x327a284c2c30511 0xc345718c5d17ae 0x24fc56b88888b47 0x10742af849e8e7f) (w 0x1cfc09787d10e1a 0x72442b82a704ce 0xaa414482c71a3a 0x15b42ce89150e36)))) (q (q (q (w 0x2fac452830d16ce 0x2274451887702be 0x23a40b188db0636 0xb1e30581671142) (w 0x2d9c1308a5109f1 0xb1c18685a30afa 0x59c0ac820d0c16 0x52630383a90292)) (q (w 0x27604e8ad5013d 0x9641018d130a11 0x2d9c4ac8ab105ea 0x18040a442c7861a) (w 0xc6e1d785668293 0x6ce13b81b3054d 0xc6618c831d1899 0xc7618483071899))) (q (q (w 0xea61848307168d 0x10fc589836b111d 0x14261f48b3889f3 0x1e5a2d1c2090b25) (w 0x23fa39fc87f08b2 0x318c2cec59d11e6 0x202c40485d30ade 0x254c407880d1022)) (q (w 0x215e0c782270482 0x87c174814f054d 0x114434c1a1131e 0x52430588570672) (w 0x215e0b382c3050a 0x202422c852718d1 0x174c0b0860b0f06 0x11440887ff0ebe))))))) (q (q (q (q (q (q (w 0x254c128880f101a 0x63c0a482270482 0x236e0d089629157 0x215c0a48167008a) (w 0xa8417848579156 0x30fc25a88549157 0xbbc0a944b58296 0x7a410b84b5054e)) (q (w 0x52c45544b5842a 0x22ae11281a90356 0x1f6c35d8b870fbd 0x22ac0448ba30116) (w 0x265c19b84b51912 0x99c0c044b582b2 0x1c417883531157 0x884044814d0116))) (q (q (w 0x352c64f407183c2 0xce403888f38552 0x11442b84b5183a 0x5644cb81630292) (w 0x174c46044b582be 0x2ebc63884dd118a 0x321c64a44dd95ea 0x3112480c8bb1a0a)) (q (w 0x23bc30d8c330ba6 0x24341f786ef11fa 0x137467a8cf312a7 0x85c2f2895e89bb) (w 0x4bc3868a1503d2 0x5240228339096a 0x24043b78c9a931f 0xaa4038870d1203)))) (q (q (q (w 0xbdc0f0890080e3 0x1c61548071024a 0x88404080851761 0xaa447981e11932) (w 0x1eda092c2c5057a 0x22ec3fa8c9518ca 0x204042818891e7 0x23cc0f08c990442)) (q (w 0xaa409284a10fca 0x1c40b582c5057a 0x1c61628337057a 0x270412e81e105e5) (w 0x22742e988e909d2 0x229c45188a1113e 0xaf41548071193e 0x31340f0870c80e3))) (q (q (w 0x12d44c782bd00e2 0x182c0a4804510ae 0x2160f585b080e3 0x49626a83390476) (w 0x5ae0f58abd16b9 0x11442b8125066e 0x1c630580710292 0x1e52092c0090d29)) (q (w 0x1c225ac87d08b2 0x34f43fa407182ce 0x327c3db87d71176 0xbec18583070612) (w 0x2bb40b68bea8b63 0x18c43a9892b03fa 0x23644528d2b0f82 0x2344465856f0632))))) (q (q (q (q (w 0xbec2d8888511b2 0xc240f5859282db 0x182c26a816d0633 0x1c442b8149008a) (w 0x23bc47f8ca682db 0x15bc22c862d0e9e 0x22ec3fa8d05192a 0xc1c1848c970fae)) (q (w 0x23c218ec31d05f6 0xc7418383090632 0x5b40b7860b09aa 0x1c60a4885700e2) (w 0x174c32482bb18c9 0x203c40287c51006 0xbc20b6c303060a 0x87c1108295029a))) (q (q (w 0x26346138b4d0406 0x282c4b88249057a 0x24c194816c82df 0x200c3c187a50ba6) (w 0xa140b7880f1026 0x5640b788110656 0x1c40af8bf102be 0x1e920b6c60b0292)) (q (w 0x203c4098803186e 0x309c4348c5a82df 0x204215dc3350666 0x5245f882bb02de) (w 0x5b418582fb00e2 0x30844c6407182be 0x11e1ca804682db 0x1c6303816700e1)))) (q (q (q (w 0x28430b80f70c29 0x1c9c38f866311de 0x2b4207bc3e9167a 0xfb202ac1bb00aa) (w 0x183403841bb8dca 0x154c02a855480e3 0x1cdc37f899d0a2a 0x270430d89150bae)) (q (w 0x11ec3c1825d08b2 0x15b412c82a9058a 0x13a40c681f315ca 0x202c5868b671916) (w 0x2014186895918ba 0x20444068527101e 0x2c440b1875e80ab 0x203440485271006))) (q (q (w 0x318c0b382271022 0x15414e8c250672 0xa140a487ff1012 0x181c3068071061a) (w 0xf0c0b384cc80ab 0x18ec2b085f1092a 0x317462f857d028a 0x2b8c6938c6b1922)) (q (w 0xc34505895909aa 0x15603880550c0e 0x2d9c16382591829 0x25641448c1d0586) (w 0x52c1534149861a 0x322c6358c9118e6 0x52419b823b0482 0x154038830d12b2)))))) (q (q (q (q (q (w 0x21412088da8293 0x13540a4830d053a 0x307a042c07100aa 0x526505824912f2) (w 0x1540a486070109 0x156038830d12b2 0x327a038c4e919f9 0x2163eb8c4d08a6)) (q (w 0x225a0a4c2a91981 0x175c34c41f3894e 0x156305805484b3 0x326a14ec4b71909) (w 0x27b469b42bb83c2 0x6845fd42bd8a4e 0xb1e0bf8592858b 0xc660958157199d))) (q (q (w 0xc763e782b90f01 0x20fc42185a10ec5 0xae457c4337864a 0x286c26983370ff2) (w 0x211414e87a8872b 0x20ec3e688431092 0x26140b745a19062 0xe540ab85a1064a)) (q (w 0x1542698bf109a6 0xa8418982f082df 0x2d4c500822504b6 0x5c4095808903d2) (w 0xc74044812b02a6 0x134c5f8805509ba 0xaf459a42f182de 0x1bb411386531296)))) (q (q (q (w 0xa841d3821d0de2 0xbe40a983ad05f6 0x7a404486f30e1a 0x254c00e42bd825e) (w 0x2fc402a82bd063a 0xaf6178816f09a6 0x1e6415c8cdb11f9 0x15415e884318e2)) (q (w 0x1e6a15ec4d317e2 0xae4196879f15e6 0x31545898c4485e3 0x23bc17886190c36) (w 0x1bbc143893f1296 0x265c26b86eb0dda 0x54c06681570b42 0x9a2189c4d317e2))) (q (q (w 0x33428742698236 0x2fc413481530626 0xc6410e431389a6 0x54c0f482f90542) (w 0x28540a98c3f010e 0xaf40438313025e 0xa9a15ec16f00aa 0xc4e13380e71806)) (q (w 0x23f45d7895318e1 0xaa40a9808719b6 0xaf418980e7024e 0x181c0b784d317e2) (w 0xaf615c8cc082df 0x203a0b7c60d02dd 0x1f143fd880d19ba 0x1d7c3d28813100a))))) (q (q (q (q (w 0xc660ae8155066e 0x24d414e81550d69 0x1aac34f81730676 0x40c071831312ce) (w 0x259c357429d8632 0x40c071832d8626 0x5bc18c829d066f 0xc944ca429d80aa)) (q (w 0xc66269860d16fe 0xcee42183251019 0x38c189896717e9 0x40c14e84530632) (w 0x13fa0b7c16f00aa 0x5ba14ec7eb10c2 0x1d2c661416f8c0e 0x30c441a4395894a))) (q (q (w 0x149c10887f889bb 0x1543068835107e 0x286a108c0550632 0xc944048055057a) (w 0x2c443af42bd8422 0x15415e815d11ba 0x84419288090a4e 0x1372108c0550632)) (q (w 0x210215ec0cd0c1a 0xc5467c450f8742 0x129c47b45a185ee 0x6840a482a68b63) (w 0xbe46488b6c8293 0x20dc60787a88d2b 0x1a540868131023e 0x1f3c1338149023f)))) (q (q (q (w 0x183441a82bd12ce 0x52602a883f0f0e 0x20fc06680e509b9 0x135c2748b8281cb) (w 0x20dc2b584a71082 0x48c09980630f52 0x20f40cd81a10b42 0x2c443b1406383d2)) (q (w 0x2fec11282270102 0x47a031c1e900c6 0x183415388350342 0x39403187cf04ce) (w 0x149c0a48103107e 0x21145bf8055107e 0x329a031c4d500aa 0x87465882431862))) (q (q (w 0xc4418a82a102e2 0x33433c82f9062e 0x7a44b3812b0112 0x20630684d3002e) (w 0x1e0418e8cc10d41 0x47e043817081cb 0x49c17a8153062e 0x39413380e70247)) (q (w 0x2c42040c4d30102 0x1a8400e8527046e 0x38c189896702ba 0x249200ec0810206) (w 0x40c071831312ce 0x1834269845317e2 0x315a00ec01d0103 0x181c03140e588a6))))))))) (q (q (q (q (q (q (q (q (w 0x5bc02a8211003a 0x5c4121821c803b 0xbe42d083170542 0x7a409580890cf2) (w 0x22cc07386af002e 0x1abc133812280c7 0x203419b806312ce 0x15400e8843064a)) (q (w 0x54a00ec16f09a6 0x33e2031cb7b00fe 0x5fa03fc5a103ca 0x48e17b82f504ce) (w 0x526093811b0d69 0x126c1fd84a107c1 0x2b6c375416f893e 0x7ac13382f88423))) (q (q (w 0x6040bf82f88487 0xc7618b8122857b 0xcde4208745106d 0x15442383251021) (w 0x23522d0c01d09bb 0x2fc461846798c0e 0x259c44280cd01c6 0x234446184d30c1a)) (q (w 0x2eda393c5a1003a 0x54c5f88075010e 0xc4c07388850206 0x1adc3a5c4d30c1a) (w 0x168400e88c30e4e 0x1d3e04489128b43 0x7439381270d6d 0x4ac35b401d8b42)))) (q (q (q (w 0x119467745a1824e 0x259c4ba893f0ec6 0x135c06686eb00c6 0x211441f84a70b62) (w 0xe845e64063906e 0x20d42038b9107ce 0x1962232c1570ec6 0xbec48f8399094a)) (q (w 0x158c55c856b0ada 0x1194420472783de 0x114c03187a90e4e 0x211441b8835080e) (w 0x2524677406389aa 0x134c4ca87ff09ae 0x38c0b84465864a 0x1c9e0f489671956))) (q (q (w 0x1ede25383250f49 0x1edc3f2c3251001 0x134c393860708ca 0xe8423e446580aa) (w 0x202c3ff875f06d6 0x134c1928809132a 0x141c1fb85a888fb 0x541ad835f0a0a)) (q (w 0x2d4c6418a01047e 0x55c23e81e90112 0x154303806308ca 0x54a23ec4d3003a) (w 0x7bc4ef82f9054a 0x181c26a847d0e4f 0x320c11f8d1e88fb 0x7a40448b531402))))) (q (q (q (q (w 0x18c232847d0fca 0x1834303801d00aa 0x11962b6855680c7 0x1bb223ec1db0fc5) (w 0x101c2e984d70aa2 0x20d4420884901ca 0x26d40d940e5908a 0x1ea420389308367)) (q (w 0x1fca2a8c845106a 0x203c3ff8a7b080e 0x15841cc8551064a 0x247a2a8c3210afa) (w 0x1ede17d88451a6a 0x203c53d86511025 0x286c3db83250572 0x6cc2a8831d02aa))) (q (q (w 0xbe417d820103e2 0x39c30683190246 0x1544c3801b04ce 0x332a2a8c4d5003a) (w 0x18c2a84651880e 0x1ad41808b768aa3 0x40c18989350f9e 0x351c0a9808702e2)) (q (w 0x1ede2698055132e 0x39642484a501c9 0x31545d783e71951 0x1d404382f115ea) (w 0x1bb40a989751296 0xbc626b8d470dd6 0x33d4614807515b9 0x24d4073815702a6)))) (q (q (q (w 0x55417884a5110e 0x20402a80e50f6e 0x1aac56b892481cb 0x5c408183130d42) (w 0x1bac0a9893f010e 0xbc626984d71a8e 0xc4c0a98103023d 0x134c1788ba901ce)) (q (w 0x1a8456f8a8a85e3 0x218c43582f5155e 0xc5c1aa801b109a 0x39402a82f1063a) (w 0x1544040855100c6 0xd1c0c040e58c1a 0x90c0f582f90ad6 0x13542a880e505e3))) (q (q (w 0x1daa072c60700c6 0xdac03a808715ba 0x204073887502a6 0x223c19288010c1a) (w 0x15441b80630fb6 0x1f541b1406381ca 0xb1612282c481cb 0x87a2a8c3c3075d)) (q (w 0x1bca3dbc2450342 0x1c3409180650026 0xdac3a147d5942a 0x1ea42508bdb07f6) (w 0x1f5417d80931556 0x20d4422884109d2 0x48e0fd81228e87 0x15441f860d0e85)))))) (q (q (q (q (q (w 0x1d0e0468b2883f7 0x2f6c0ab8aad0f9e 0x24c55587a90942 0x1bca3f1c7d505f6) (w 0xeb612182f1075a 0x183442285d30fc6 0x174c26a806303f6 0x21245bf8055108a)) (q (w 0xae44df41fb80aa 0x5541fd8a1b0b72 0x2aac3d284a117b6 0x202427485d30126) (w 0xc94407880b1026 0x259c50882248fc7 0x4c379805f00ca 0x20360a78c3e8fcb))) (q (q (w 0xec41ab835f0e69 0xc4a39ac7e50936 0x51c5bb81710206 0x20340a980870e6a) (w 0x1f5417d87e30fca 0x285400e84d300aa 0x261a39ac1fb00c6 0x2ab424c81570e86)) (q (w 0x2aac04984a10f4a 0x204c3ea85d305f6 0x1cd41d68325101e 0x7ec03184d500aa) (w 0x15418c40938c1a 0x20604980810126 0x27ec39584c113cd 0x29c36b86d30086)))) (q (q (q (w 0x5c421f83d904aa 0x3340718b911666 0x353c1d5805902a6 0x285426980130de6) (w 0x20d4422883f09d2 0x99c3e74043898a 0x183402140939542 0x20f4420809300fe)) (q (w 0x2940518cc68087 0x7bc2f2895f011a 0x19a407f409393ca 0x95405386db0076) (w 0x5c421f83d90572 0x38c1b58b331436 0x353c02c8153019a 0x1ffc26980130de6))) (q (q (w 0x99c4c3403b864a 0x131401d40599542 0x1834192880700fe 0x10c192880900b2) (w 0x15450a84d50126 0xc640408063003a 0x18dc1c6403b80aa 0x40c18982bc8087)) (q (w 0x20340a9808702e2 0xc5c3068a150fca 0x2854040803b0246 0xee03184d300aa) (w 0xec202cc2791529 0x181c01d406392ca 0xec30682688077 0x2fd2040c03b024e))))) (q (q (q (q (w 0x204229803b0256 0xec097803b024e 0x1d74060403b8c0e 0x13a42cc408184ce) (w 0x24e42288371082 0x2362051c03b09b9 0x22e447b84a500fe 0x38c5f88679058a)) (q (w 0x1d3c4b28885019a 0x7426986b70146 0x230a03fc03b112e 0x28c01d81718e96) (w 0x102c1ff407f80fe 0x181c3a787e483f7 0x1fc01d86b70146 0x1fc0b880a280ff))) (q (q (w 0x11e420e407f8076 0x8940e782ba8147 0x7a417c41718446 0x4c09986f284ab) (w 0xaee4cf859a84d3 0x2aea15ec1291609 0x2a0a162c35d078a 0xa9417c43198572)) (q (w 0xeae20a89f8871b 0xeb608080c70d65 0x2e5a14ec56f0539 0x26c417c40018002) (w 0x6260c482c687ff 0x1c72163cb2d02a5 0x12e44074479846e 0x6260c181888973)))) (q (q (q (w 0x102260c0c501f9 0x10607e80ff018a 0x1316093812b0d5d 0x27a223cc30108f1) (w 0x19e60f584dd991a 0x2052379c57d149d 0xfb444c42ad855a 0x3b45134735919a)) (q (w 0x1ec5c784d88e87 0xf1c3a3474b87ce 0x190e32188a0878f 0x224a3a3c6df07d9) (w 0xe8452c474f87ca 0x1f961ab8af68fc7 0x1d8c1d0807b07ad 0xfa423c480d9082))) (q (q (w 0x215e1d0874a88f3 0x218e13281e10e79 0x19aa18fc18d063d 0x12241f6804d00f2) (w 0x1bac4ba892f07a6 0x19ae1d083e709b2 0x218e17b886305e9 0x231a434c2451959)) (q (w 0xf5c1ea83a107ca 0x23a632188a6919b 0x5fa478c11b0d1d 0xf0c4b648f383d2) (w 0x149453948ff8796 0x2eac5918c0c9203 0x14444124913861a 0x9245af86bc922b))))))) (q (q (q (q (q (q (w 0x1cf235ec30d12e2 0x11ec5ae82650482 0x24c6186895903d6 0x54a4a9c3271015) (w 0x1c8c244411f823e 0xb411247238742 0xb613382a10302 0xf7403b807913e1)) (q (w 0xdac1d086f507ae 0x263e0ad87a892f3 0x6d204ac09507ad 0x18924c8c221005e) (w 0xb445a648e391c6 0x130c110499585ae 0x32a443f44c3843e 0x2ce443a499f8742))) (q (q (w 0x17f40da49a5911e 0x26fe110821f005e 0xa2418682d1159d 0xc344ac89949383) (w 0x279e4e081e10512 0x270416881e10fad 0x2706443828917a6 0x118622e84610d65)) (q (w 0x23224f6c2370eed 0x180402a45678ace 0xa4e095829280ab 0x18f2505c1eb1401) (w 0x11643c34a1192e6 0x14c0fc81dc942b 0x210419b80931516 0x1b7c36b89fb080e)))) (q (q (q (w 0x20dc4228ad70da6 0x28a6152829280a7 0x29663678bb912ce 0x116441c81610f0d) (w 0x20fc52c805308a6 0x181c300860b108e 0x1a143fc860d106a 0x20e2029c2850cee)) (q (w 0x55c0b287a9094e 0xdac1d08b190cef 0x1ea40878ad88d0b 0xf8c03c883902b6) (w 0x134342876307ce 0x2e741eb83b9066e 0x1b5c36986c70dbe 0x1f3441d84411632))) (q (q (w 0x121c2a783a11062 0x2034194404d86d6 0x115c37189550d8e 0x1e1c19b844501ae) (w 0x20ec0a98161021a 0x111606684871062 0xf643c380f5013d 0x4ec22684e502c2)) (q (w 0x1b7c49e83370876 0x1b2c36186c50cc6 0x12ac222807507ae 0x121c04784a1095e) (w 0x32fc04940f5931e 0xbdc423870f03b6 0xc5c08d84530d86 0x21243d48bcd0dea))))) (q (q (q (q (w 0x20e425284a707ce 0x121c2a783a101ea 0x3d6250804d06d6 0x3d607a86770ec5) (w 0x5940ae8cdf1071 0x1224370893d0876 0x19de1b583a101ea 0x584222844f0f0d)) (q (w 0x1d8c1ee83e71072 0x1d449e843b0cee 0x12245018b1b0dc2 0x153c1d0804d01ea) (w 0x2441e8404d86d6 0x3cc4f5813d1406 0x1b1c49e844101a2 0x1b9c37186e10ce2))) (q (q (w 0x24622b844f0916 0x1392079cbfd07a1 0x884103825b11f2 0x21040f5896d1402) (w 0xe6454488370742 0x21cc0b08a1481eb 0x1b3c36684f5108e 0x310209ec1eb0ad6)) (q (w 0x25a40b0878708b2 0x25a43068835027a 0xe844208399027a 0x3ac51487ce827b) (w 0x2dfc56e444581ce 0x6040418b910ec6 0x1d421b883304ce 0x20c5c88c2a889f)))) (q (q (q (w 0x2dfc30088470076 0x1114305815300ea 0x2e444be4677886e 0x182c5bf8607108a) (w 0x434253860d106a 0x4bc41b811b0f52 0x24f40488ad68d0b 0x2e44203848b0dc2)) (q (w 0x20d43e6883b107e 0x203622c8a2e8123 0x203449980d71719 0x101c086801f0122) (w 0x24641b8835108a 0x1e1c0b084051071 0x122c49786eb0122 0x43441a8845080e))) (q (q (w 0x11546074091906e 0x5940ae88390f0e 0x43442280910ec6 0x2052048c837106a) (w 0x2e941ef80d70d0a 0x20e422a8a6513ee 0x20ec0978165106e 0x101600f810d0f9a)) (q (w 0x1016202815d0f0d 0x1a1609880b9022d 0x123a406c60b107d 0x13247cc5bf1526) (w 0xec4234933880e 0x25064a08a3292ab 0x101c0268bb91081 0x12fc1904a15890e)))))) (q (q (q (q (q (w 0x26d409184bd097f 0xa6417c4a298936 0x876503821c8533 0x29ee56585d31281) (w 0x20dc4b48a15107d 0x20e4258898e9527 0x2a562fe8a92931f 0x2dc09380130725)) (q (w 0x12221c9c0e712d2 0x101c36986df0742 0x128441b88451596 0x211c31a8bc11082) (w 0x18d63c384371066 0x2a5642284f71529 0x2a5231ac6350bf6 0x49c1dd85fb0026))) (q (q (w 0x2e4c21f4a9592d2 0x174430c8737127e 0x211c21b88331782 0xd742408a189533) (w 0x9143f6863906ae 0x6942d882231072 0x1e8c34a87a90ba2 0x101c5498849123e)) (q (w 0x2a6442284f714f6 0x2a5442382ad08b2 0x1e1c40a8013086e 0x49c4b483bb106e) (w 0x25a41dd80130c6a 0x12944c74481824e 0xe4c24082f48c6b 0x2dc05c80df029e)))) (q (q (q (w 0x37e066812701ce 0x24cc4b78a2f107d 0x2e4c58c43939082 0x9145b644818742) (w 0x11dc54c884304ca 0x2f2c42382ad08b2 0x20fc23bc5fb139a 0x211424083fb0c06)) (q (w 0x205406686350726 0x1e1c41b884105ba 0x25a406f87cf01c2 0xb7406684768727) (w 0x37c3e780e10f0e 0x11de301883f12d2 0x2104066848107f6 0x2b2c5174481906e))) (q (q (w 0x122441f86e1127a 0x120442284071266 0xe840708787019a 0x210441b80df0f9e) (w 0x1a541888a108903 0x2d9429181cd001e 0x211427b8933107e 0x210416e8969107a)) (q (w 0x20fc1fd804c8fdb 0x1fb4420860308ee 0xe4c42484810942 0x20dc3e78033006a) (w 0x7721c9c0df0296 0x27c42cc85530aea 0x267437a848904be 0x1a1c37d8975125e))))) (q (q (q (q (w 0x1364323864b0dd6 0xf9c1ef8079021e 0x129c1d08a4916fa 0x20c43e6883b0b66) (w 0x1ea441c8a550096 0x5740aa81610ec6 0x10dc41b8393165a 0x20541938969019a)) (q (w 0x29c2025c8410296 0x25a406f843714aa 0x210a0eec04b0296 0xf9c1f287630496) (w 0x24fc5e586eb09b6 0x25a440a845514f2 0x126a12fc0e10f0e 0x186c29287e907e6))) (q (q (w 0xab449f84590e6e 0x2e442fd8441108e 0x3c43186030622 0x20cc41e824507e2) (w 0xe4e3c38969086e 0x246c2b685c30c71 0xfc650f859f1092 0x24fc22086031721)) (q (w 0x210c1f483f10e36 0x2d945e582270726 0xb744b480cd086e 0x103c07084871082) (w 0x20e40b2876303ba 0x52c08b83fb04be 0x12e06f87cf0096 0x7a45b28a010029)))) (q (q (q (w 0x7a417c826501c3 0x25a441e81dd0096 0x12e0a580df05ba 0x5f455a82650029) (w 0xeec5b28a010066 0x12c0f5890911ca 0x20f44b482dd0296 0x181c025c0df1066)) (q (w 0x24cc134883683bb 0x37c07587cf086e 0x211402584451082 0x1b4c36f848884bf) (w 0x77412f880c8727 0x1941c641dd8096 0x3ac3e78b7b03ba 0x1a42025c04b01be))) (q (q (w 0x37e2df85b904e6 0xbe41338d4f0301 0x77609787d50402 0x2d0c17b8315160d) (w 0x2c0068a7103ce 0x54c21b883303ba 0x182c26a812f0096 0x12f405189ce84bf)) (q (w 0x56c19089e50147 0xbe4130844f1072 0x20c12f860b09aa 0x2c025815314e2) (w 0xfc621b800d025e 0x56c1908b950145 0x19dc173883903ae 0x180408189b504ae)))))))) (q (q (q (q (q (q (w 0x97c1f882e9054e 0x29c40458083005e 0x4bc005804b02a6 0x273a051c437001a) (w 0x95e25e8a450d82 0x1b0c39589c91881 0x273c1cc83fb07ae 0x4bc0a980751512)) (q (w 0x174c07b43f18096 0x15244218229108e 0x288c1cb85250a8e 0x21241f884df09c2) (w 0x20e40b0878704ae 0xbd412e8c6b089e 0x2e443b187f90146 0x20c04580310052))) (q (q (w 0x20cc41e800b001a 0x12c0a98075086e 0x97c422860b025e 0x28e6a787ce8053) (w 0x4bc0d989b50625 0xf14031808081ef 0xaf40598a8f0abe 0xc8425e8a89139e)) (q (w 0x18044aa883902b6 0x28c13382f901ee 0x10dc12f80290faa 0x182c097804b02a6) (w 0x2c7c2aa40298c0e 0x2062b780638a12 0x42c1e38bd5023d 0x187c310830f06c6)))) (q (q (q (w 0xf240238b6b0a86 0x2124040884317fe 0x22c03a8833107a 0x2cc20880870ec6) (w 0x45c20b884509d2 0xa416e89690112 0x2104025812f02a6 0x1d341e285aa808f)) (q (w 0x10e02185451512 0x28842df828f0a31 0x142436186c50e56 0x11c34a80431086) (w 0x105c42284e90c1e 0x210408b83fb0822 0xeec0ed81e1042e 0x20cc41e82f905ea))) (q (q (w 0x22416e881500ea 0x20fc4b480870ec6 0x54c01484371722 0x2812021c04b025e) (w 0x158c0a382090c6e 0x27e408b81eb11ca 0x10c13580bf09aa 0x25a40a9808905ba)) (q (w 0x10e097804b0052 0x1e1c2fe852d108d 0x2e0441c891b02c2 0x27e424f84a10732) (w 0x2bfc17d80bf108a 0x1d40f588e50776 0x21c3b182dd102a 0x4bc0a9802912d2))))) (q (q (q (q (w 0x11e41b80430096 0x58448d852d0f0d 0xbec422881509a6 0x2fc2fe884705ea) (w 0xb740448117082e 0x12c0978153008e 0x20dc021802912d2 0x26ec4db40818942)) (q (w 0x23bc0138367051a 0xe941ce8add02de 0x13645c084530dde 0x1244040883907ce) (w 0x20c43e6883b0942 0x1d8c054881500ea 0x211c4228841010e 0x22408b84170bfa))) (q (q (w 0x4bc0a9804705ba 0x10c01489690096 0x24a41e94027906e 0x174c1f4856f0c5a) (w 0x2a3c2d688491086 0x1d341cc83c50782 0x17f442380271512 0xbd4422821705f6)) (q (w 0x2fc208841705f2 0x10c0238841022e 0xb7404480870ec6 0x54c03a802912d2) (w 0x12c21b8837025e 0x20e42c18848804f 0x1bac244890f0c6a 0xf4c36189750dbe)))) (q (q (q (w 0x121c21b8833107a 0x184401384070b66 0x20e43648bd48053 0xa41f483e71086) (w 0xebc1d9835706ba 0x20cc41e815300be 0x9c243804b086e 0x242014c3990c22)) (q (w 0x20e42c188490c6a 0xd5c1ae86c71a82 0xebc1d987a90dc6 0x4ac5bd811b091e) (w 0x20cc41e8029021a 0x101c2d98487086e 0xa61cc8611004e 0x2f3406a837f136d))) (q (q (w 0x12ac22c8acb013e 0x44409d810f095e 0x56c0b087a90f0e 0x1224247890f1072) (w 0x198c36f893d0dd6 0x1b2c36186c512ea 0x20c43e6883b07a6 0x9c2038487086e)) (q (w 0x28dc088848e8087 0x1b6c36986690dbe 0x205415680d71596 0x101c41887cd1076) (w 0x20fc30587870c22 0x58422687a9085e 0xf9c41c84e502b6 0x9c02183d907ba)))))) (q (q (q (q (q (w 0x212431a8b0e8087 0x25a2023c56d0afa 0x11c4b685610d9e 0x2c54369894b00bf) (w 0x210c41c84e5089a 0xf641e783e907ce 0x20601383a11082 0xeec051c14d1211)) (q (w 0x9744b4851f0167 0x139c26a85bf0c16 0x2fbc38d40f78b66 0x2374305859f107e) (w 0x15840f5856d12d2 0x2b5a085c0270ad6 0x42a0d9cb390d1a 0x210c013840701ee))) (q (q (w 0x5843c3845900be 0x23c4a5872b004e 0x20401383a11082 0x1e1a02fc0290086) (w 0x1ea44f5815501a2 0x1f3441d84a70946 0x9c42de408f804e 0x192c4dd85d50d2e)) (q (w 0x122a07bc3a313d6 0x2c4c07b80ab011e 0xd9c1b6893f11de 0x243c56e86eb0dde) (w 0x20ec02f883908a6 0x121c21b88310f9a 0x10c0408027080e 0x17e39586df0052)))) (q (q (q (w 0x23e3c380d71595 0x2054487883902c2 0x182c0138487086e 0x1b0c36983d51722) (w 0x10c040805f0dda 0x3da014c4370052 0x1ca44778b1506ce 0x135c37586ef127e)) (q (w 0x129c08780d50fe6 0x2fa43d485b1181e 0x5740ab88390f0e 0x20c43e6883b02ca) (w 0x25fa021c027080e 0x285400588410356 0x12c41f84d51266 0x6aa02fc5b3004e))) (q (q (w 0x2dec0a94081835a 0x28742ab40ab8096 0x1b8c04889fb0c6a 0x46c17683370f52) (w 0x12c21b8153021a 0x9c20385b3090e 0xe8405581db1082 0x20448482251082)) (q (w 0x1d467587f900be 0x12c02187630052 0x8a42ce4029804e 0x9c28680471086) (w 0x18044b440478ada 0x17c0448a148217 0x16cc013883f09aa 0x211c08585fd00bf))))) (q (q (q (q (w 0x32c06040298052 0x6a40d5410b8832 0x2ee437f8cfe8413 0x2df426c88410dd6) (w 0x129c202876307ce 0x121c086811b0f52 0x2e440a9800b004e 0x66c04081ab107e)) (q (w 0x3432114c04b086e 0x211212bc635094e 0x186a12fc0290bf6 0x1cdc07f89790702) (w 0x1b5c49f86690d8e 0xdac026843f0db6 0x116401387cd1076 0xa3e301883e84e3))) (q (q (w 0x205415680d704e2 0x5843c381650ec6 0x2ca138c607108e 0x1c1428c85cb0336) (w 0x20fc5c8843f0dae 0x259c5dc84e709e2 0x181c40a896901ae 0x9c43c3884108b2)) (q (w 0x121c025843702c2 0x2422059c847004e 0x53457f42298452 0x25a40f5822905ba) (w 0x2cc41c86070453 0x48412b8b8a84e3 0x1d404382dd0ec6 0x12c187c15312d2)))) (w 0x21040598839004e 0xa4422825f04e2 0x6c7 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,9150666050926625734753),(19,105559156777024),(20,990897478856007744),(22,58639654565881044645634186),(29,9150620989088540336225),(32,25577393810344079191474197003519500690074068238353),(33,7084202812778608255040),(34,9298240000218438680622),(35,2642958203355177389865097576718141422312095791),(37,105563250417728),(38,58032387408654769467310144),(40,116009685147786),(41,981890284164481070),(42,1581239),(43,124824321182498850242396171),(44,139102986346675),(47,8486367061249834541120),(49,2292179712603690545416527254003726),(51,16616688715103144019930474951534026758),(53,85837127803408787347546131),(55,14564114497),(56,108203325485551235583762519),(63,9150620989089882620001),(64,1040427732398424206),(66,74961665921321318558793817),(71,6937059499367602646401258319511607),(72,4908882930625448265634221595820061),(73,896341737088760120866901590058),(74,12322789873494425477129),(75,386607293668238145668766643469147292467217),(78,82215848109282772222312456),(81,129204361674907),(85,864769202774007872),(89,9150679558977332371520),(90,12617703571),(111,61479127529774408629065690526653890578),(112,8412526041762085585035),(114,5132063720829625326867595944067266),(121,12323438472114914017350),(122,4564086919727990009832476213076032),(123,2305150171386361370511715786517308397245064504199054770182),(129,1515673),(130,1117015867454570648),(131,4169450602750334590993),(132,819754099772031030),(133,329429556983314167756427346892381201023123),(137,19948530528354027813552134),(138,27203266064684118037315590),(139,1053962723422060682),(140,819741454247182390),(142,6973688968326947758134),(143,67706930236359245284180118),(144,133603280502931),(145,7158183477946310934662),(146,163424407602926079720237907974),(150,123709353738286),(158,8301899574331505729600),(159,3166841946425577600608726120151796729356886022),(161,85837127663793350608363532),(164,85221413273628),(180,100059182235664),(181,9298240006265417105583),(182,623996742093032377854448730280),(183,66196141802114400809312278),(184,8412548562510410989710),(185,80273610948643),(188,1378131176279400466),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(195,14905419600110310195234),(196,76171182131329593450250374),(197,873797843311214726),(204,107214464712872),(206,13208413748962376736809),(207,10846928735012546469894),(211,12618662935181008764995),(213,788221754078249094),(215,12416622762),(216,127008626122806),(217,34760417753075723381899278),(218,1035927981128999046),(219,1121499673523552426),(221,1932103070188789786),(227,130870057148278909912268808),(230,128104850071694),(236,9335079428127026675880),(238,599229175598828216490814201990),(239,1342130966160048171),(241,1085496717980590253),(246,1058442130840731787),(248,1053937981860438154),(249,9150566911255912357917),(253,19109680895795185690677187267669344262),(254,4612172460519363936285),(260,824254950284640398),(261,129758144512175),(264,1589827299216908370),(268,1085473624813813926),(270,5111642646223656232253289531670670),(276,73450914376094556376195136),(277,7707845546062093132535415213662294),(284,100616991817774),(286,96218878451854),(289,1058446529491320979),(298,97868280184971),(299,7084400957966596661312),(300,20106946762928426961919654196513439778),(303,1121517266379923520),(308,1089991520709853323),(310,1089971177462849682),(312,9150679564474890510400),(320,1135041812513849533),(323,58657297095320941465881648524662882392),(324,139101174431920),(325,129359527279262152077803575),(327,133603548512320),(328,1121520017039089872),(329,15772041355),(332,101717107884186),(334,579393721486876025016562384936),(342,9150449851754151936057),(343,284755528881373902947058376729),(345,37783396492987540009615416),(349,1634868794391068752),(350,120960977641619),(351,123709555343453),(354,8929291605748087439565),(355,7896026203352466571403),(358,123159598211216),(361,139104597278893),(364,1116992773347090489),(365,1761465),(366,105565331275919),(367,9150287705671201398812),(368,12617859215),(370,1116994424628682904),(376,71032730654935730143445126),(391,4929100957674248564283847805198400),(393,101167352111251),(396,309521584070549424159477440537),(397,8707921668563799457930),(398,76471716251570948413669510),(399,9298244509318174343337),(404,213859307012142),(406,72542338402951824741023856),(408,139104932995265),(411,104580717454782197068726298),(413,131954281660528),(418,8892375605098747134086),(423,14499591248083033849922),(433,8117432183626551451712),(439,309521584070576447957271765017),(441,126458200129735),(442,117661167575174),(443,126457260597382),(444,126458200121478),(449,4464575976733182926862),(451,6715407537944660877366),(454,100616723710103),(456,13392881195197366206520),(457,1544785255830536266),(458,4612208489316584456252),(463,7895990143215137570841),(467,193521630584920),(468,1089977225380692082),(469,120960977658003),(470,555387347823282905212107462991795080863752),(471,119860459298954),(472,128656552321162),(476,183624683593798),(477,129204563075226),(479,126941195970631135958482956),(484,9298244509318241452204),(486,819708464468508697),(493,29319845722928921377816598),(495,53332153016342),(496,3579082729849721864214),(501,96768767647759),(502,1558304301117038618),(506,14942313105852063088706),(508,131955691233424),(510,100065961099318),(511,986406527840936090),(512,284756435538809090376894529542),(514,475415826311259910350622425117),(516,164713781428663573040849659881202540625954),(518,963152110539021030930667094022),(524,1089990970954121427),(525,981902380739747986),(526,1089988771796639890),(527,1089990970819895442),(529,127243722573444371188432916),(532,1135041812513841332),(534,34760417753075723381850138),(535,34760417753075723381850126),(538,508960090112999494),(547,109413622153383),(548,986406529451376782),(557,6715051743127529766928),(559,14698561738),(560,123314123386405014953541657),(562,1630433364417265706),(564,9187505488733838868674),(565,133603280724138),(568,1049465169229701254),(569,1026942225639678146),(570,125903880405126),(572,37783101309053562094067729),(573,139101174382762),(574,1630433368712503394),(575,1040428282691272873),(577,869298644146520118),(585,995413179554291858),(587,1139534415481356435),(590,58034896467619659505336384),(601,123314123386407213708361757),(602,8486466127797655748697),(604,9298248979925070422062),(607,623989790031632255904053100716),(608,84628054252211733247762454),(609,8597218666330316988586),(610,131951798304880),(612,101716571013289),(615,1135028616763613340),(618,16242229475),(622,76171182131347187582713998),(629,194620672491619),(630,130307833077937),(631,13208413754460270772294),(633,1099011912359075987),(634,1859799),(635,16242262243),(636,103371644061172647422779414),(639,2535581007851665260734022372622370),(647,1053947872028483648),(651,3579078221851175133210),(654,436897547735875598),(656,12617859219),(663,6715258910908740976686),(665,14698496083),(667,2271889873848535090615370251567138),(668,13282196222757367775272),(669,13282196226605859799080),(677,1117024664621465768),(678,1117020816129196200),(680,121510666264714),(685,95665162469422),(690,581900735574752482063663251626),(691,8929287092249566265450),(705,5132063721132041249219137427275970),(709,1139531665762648237),(710,124806650757288),(711,1080994218401956012),(712,1135037413930541228),(713,9298240006267967209642),(716,1630361895557619754),(720,136349844815992),(721,76171182140359338062487722),(728,34760196392146838866862102),(731,1914088672081961002),(740,846778446986461338),(750,1135026963334570077),(753,13724918087124272185396),(754,873798944500670602),(758,12148097178),(761,824254950485901447),(762,1117027414004367540),(763,1135041812513849524),(764,1135043461982617780),(785,4169432588351825379376),(794,864759854173741120),(800,14351864145614343323654),(801,8855491120847081283680),(802,14499438098204019736582),(804,14315123789751604543522),(805,14942159955973048975366),(806,15089733908562725388294),(807,15089887040847405711394),(808,111829881547431942942285874),(809,3481969),(810,1544793502637580330),(811,3547439),(812,37782916774058281973399612),(813,14499591230488700059682),(814,9998432544218889142278),(815,4169292949821113638926),(816,819734300642893839),(817,3547409),(818,3350807),(820,3547417),(821,264948488252807807000713068561),(822,8043483056850581823504),(824,3547421),(825,14647165183078376472610),(826,219906620964910),(827,71031476276327169196220480),(828,9298240006267967234190),(829,1860043276859138070),(831,487301465229079083184048208329127470645254),(832,128452353245149422426865676),(833,127005807755318),(834,1053962719462580362),(836,19948973322278186973741062),(837,3350827),(839,118209245298823),(841,3219763),(844,2454431560583041301546289728946210),(845,126034501605920164077453324),(846,126034796753829742013726740),(847,80273610948709),(848,1035908187906162790),(852,3547457),(853,1089951383434608754),(854,8670996655217579475082),(855,1080944184179867760),(856,309521584070549423609386082330),(857,15052993570294320398402),(858,702641815480746012),(859,1116972981198831736),(860,3579078226249758515226),(861,1053922586415644778),(862,9335137975472810746009),(863,15705358563),(867,3481935),(870,2040035),(871,1859767),(872,508960090112966670),(874,4464634540575601393744),(876,7302553858654636807934968194465862),(878,1085497268139204777),(879,3416411),(882,3514715),(884,5030641767175432444328564204421298),(889,9335137998015014060236),(890,12322906983029065572432),(892,436899746759131150),(895,3383655),(896,864790096179986600),(897,2941263),(898,3481959),(902,14698381482),(903,3416427),(905,139104597409985),(908,2028466290842526529400892685508614),(910,37783101309053563100954672),(912,1878069771875745852),(913,3948017612972844777486),(915,1058470169528189067),(916,3383667),(917,3416435),(918,3449203),(922,104581381609640741120475162),(924,37783396497499936803749944),(925,1117027414004408500),(926,1026919683100868776),(927,8634040080387332194393),(929,968380584526274698),(930,1558304301049856026),(931,1878059874660343834),(933,436899746356256785),(934,73148646153823890047664332),(935,1080983763846643793),(938,1053937981860438171),(942,128657021845651),(947,136355885244596),(960,684627416971264024),(977,4464634531228745654297),(982,968369587195297926),(987,1085468127255675049),(993,4169432588352093814832),(995,900821640501395593),(997,819735405792378934),(999,864771402066083904),(1000,1139531116543705242),(1001,309519165923789313520106438673),(1003,963869287847886934),(1005,981864992377716826),(1007,1008886590141939808),(1008,4543799527835667981839947006664718),(1009,13356005721448725102683),(1010,1008927827197239452),(1015,12617924765),(1016,124806851911818),(1017,3579082731499056414794),(1018,1135006073687965820),(1063,8929210537651897229451),(1067,3948040131521341153297),(1068,262474119589653374185372729350),(1073,8966144543903720997018),(1076,1085463728806281351),(1081,117660630564950),(1109,873798945037435014),(1117,76171477310752275358351477),(1126,100954161428872561898864654),(1133,1058446529558601897),(1135,1053937981860438159),(1136,196819561537603),(1137,5050924178894888847593540584751288),(1138,129205234163866),(1139,2941249),(1140,9298240005718076661856),(1141,9150621011629736509529),(1142,12987624852550708895836),(1143,3449209),(1144,118209245323399),(1145,873794546454118534),(1146,9150566928848098377817),(1147,34760196396652087829258262),(1148,34760233285631686878838810),(1149,4464580493529030270993),(1150,4464634536726706651192),(1151,129207449002159),(1152,1049400842832846940),(1153,284758551601751306392154980378),(1154,16443154602),(1155,3023183),(1156,129204361674894),(1157,8855419025868775497821),(1158,1585329197751664657),(1160,1094481374092542086),(1161,626472622282310626644432699544),(1162,8486321986767700803623),(1163,126457864577158),(1164,139104596893867),(1166,1139543212648317130),(1168,1053937976423833646),(1169,37783396492990289057349692),(1170,963850593868234838),(1171,6715272446999947296814),(1173,3514721),(1174,3514703),(1175,3383643),(1176,76473524266697696155656364),(1177,58032682574580944667861056),(1178,1134987379708313724),(1179,34760011924705551143452694),(1180,9335079445721964413122),(1181,16980418780),(1182,3449175),(1183,3383639),(1184,12655011433897177579545),(1185,106115221553213),(1186,9150548936445525671993),(1187,9150593984536427307062),(1188,2892119),(1189,3416445),(1190,1117015859333111863),(1191,7896075762191498395694),(1192,869296444452053116),(1193,128654538260535),(1195,1117010361103884343),(1196,16980418748),(1197,120960977100942),(1198,139101174382746),(1199,14698070158),(1200,10402971738),(1201,129204428857510),(1202,96217603424395),(1203,11745280139),(1204,12886393006),(1205,1540287703315832914),(1206,129758144315567),(1207,37783396492986990186651673),(1208,1085473625686343855),(1209,1103514961828012178),(1210,3383631),(1211,1914160141344309296),(1212,55497439296893703018447289698463531025),(1213,2842967),(1214,34760011924706101771681818),(1215,129204361674891),(1216,1040432130981970062),(1217,8929260079443331440723),(1218,9297942725251046023214),(1219,864786795765776518),(1220,8634085096041432768608),(1221,139104060408001),(1222,9150670557827942449320),(1224,69519950035413760916914343),(1225,8892326058356624605360),(1226,75264044855604722401665196),(1227,1135030266030686301),(1228,129206173802669),(1229,13872514559911175847992),(1230,3383659),(1231,827014676889547573699134709774),(1232,309521584107469915760302956561),(1233,76171219020309195453202601),(1234,100953792421997815033102350),(1235,36574175471427282584936465),(1236,118761685803158),(1237,36574286124867379909812249),(1238,1008921229120831632),(1239,34156139382768386577874961),(1240,120410953081003),(1241,1135037413930401964),(1242,12416622746),(1243,2028448957264014187361744988487686),(1244,13651113095330943262770),(1245,13872496542212319518776),(1246,13872496542762679074841),(1247,9187298300608306823336),(1248,5050919218972932671962930429788246),(1249,8053899350),(1250,8929070910122409279634),(1251,7651115062),(1253,9298167940976341516444),(1254,8486322025257252348046),(1255,14765744338),(1256,13872496542762679066649),(1257,10335928343),(1258,537330963343554408828233695367),(1259,14020088509751603503133),(1260,129207784136843),(1261,1008924522420543584),(1262,623994626214548589879336730768),(1263,129207784038539),(1264,1589837195895308344),(1265,13872496541113814548536),(1266,1139543212648317098),(1267,76473745659151227567866031),(1268,129204428857486),(1269,247615514018863101733507317766),(1270,8928872712701510950961),(1271,16710811702),(1272,2028466291749516060052333485178886),(1273,1504258905759424519),(1274,986406529451376787),(1275,3579078226249221644314),(1276,120960977617043),(1277,3481963),(1278,1139531663749259406),(1279,103915594293390),(1280,96218677321870),(1281,3394610782213591580686),(1282,9298023808193931870364),(1283,9298023808193931911324),(1284,1085496718383251629),(1285,129204361699470),(1286,37783101309053563839332412),(1287,14698299562),(1289,806240001146904720),(1291,139104597278913),(1293,105564794454040),(1295,13577366650333239574576),(1296,3449191),(1298,13208386729563971436582),(1299,873796744135131270),(1300,306290521942756347897203502655295724929158),(1301,8412728726839155589314),(1302,34760565385583354886971479),(1303,127006478893120),(1304,1116998273120706712),(1305,13872496542762007986201),(1306,16617053857904989653505839888341221385),(1307,3122240455364105195389349438561857214248787978),(1308,133602945089690),(1309,106114483306650),(1310,9335169527061367455961),(1311,5111746643766495886253055193694222),(1312,3023201),(1313,783707158931955850),(1314,1139544861244612796),(1315,12953469085),(1316,3948040130967424344078),(1317,84629271881429188815798289),(1318,4169450606598088638534),(1319,1062978719844090060),(1320,14698381490),(1321,1508759207657799760),(1322,1089971177127100555),(1323,4169401060405654667278),(1324,129207247495343),(1325,3579064714900986707990),(1326,824254399454986286),(1327,32342381650910976496189482),(1328,3948044635120968810538),(1329,36574175471427284195803161),(1330,3579082731499056414746),(1331,35063091961364546388115530),(1332,7158124910807975280774),(1333,193521630584924),(1334,12617670699),(1335,436897547735875654),(1336,73148646149317537614151818),(1337,508966138500882524),(1338,1585333595798208537),(1339,72846340947976033335263408),(1340,12618009843415447429145),(1342,7158129430352400441490),(1343,15906463915),(1344,72846045570359781437407376),(1345,309521584070549424159477661725),(1346,1950162546862784560),(1347,3514711),(1348,14765744330),(1349,34760602292582301121052759),(1350,13577366650333239771216),(1351,9335169527061367455956),(1352,12617728051),(1355,131953610571888),(1357,114852565094406983399596124),(1358,981902926401323098),(1359,132506990485703),(1361,1035927975692394550),(1362,1085463728604979342),(1363,8929093426470473384082),(1364,73148646149317537614151823),(1367,136355885252787),(1368,139101174317210),(1369,76473561110659443088392348),(1370,1089975025887764626),(1371,1089971176791556242),(1375,129205569691802),(1376,29922832695026112912244742),(1378,9334903783343110029358),(1379,132504104665261),(1380,106394770402113081545195617),(1381,103367622207080622914215958),(1382,139104932823221),(1383,1089974476131958954),(1384,30225064158939170161885194),(1385,6715398552734161813527),(1387,12618090917005437370455),(1390,436897547064320014),(1392,117659959410774),(1396,1139544860908953803),(1397,9298244509318174482601),(1398,1585329197751697425),(1399,1589832798117167152),(1400,96217603424391),(1401,14020088512500852293692),(1405,1085497268072095913),(1406,1715937986267119672),(1407,133602072543379),(1408,508966138500882520),(1409,106394770402078996147478615),(1411,9298240006267967193242),(1412,34760233285634986286137366),(1413,84628054112583101765001223),(1414,626472622208523650349258932396),(1416,4169432588351825117201),(1417,12618090910408166268950),(1418,12618090910408166268998),(1419,100067236249616),(1420,27808651550416138681237526),(1421,32342566118351713927315536),(1422,1139544312226742453),(1423,2974031),(1425,9335151511563211866289),(1427,4169450602750334599185),(1428,120410684416142),(1429,100615448510550),(1430,963870386017198219),(1432,1089992620221554834),(1433,3800466176732373319702),(1435,129207784546474),(1436,1504258906229702670),(1437,569517102982069618609310728327),(1438,1657386792259026961),(1439,1008885488952279121),(1440,1585335794821431325),(1442,1504264404458881038),(1443,1089970077414260850),(1444,139101173817437),(1445,8486371567602402451558),(1446,8412526042313250930856),(1447,8707800051580771631158),(1448,8707682954685549297681),(1449,11812593803),(1452,71333560152741101678542877),(1453,12617859211),(1454,873801693615481002),(1455,873801693615481005),(1456,133055739748507),(1457,37783101309053011197304846),(1458,96218878525582),(1459,9335169527061367193780),(1460,103366509650090),(1463,56826228627673894269403165),(1464,103915594293383),(1465,119858982666330),(1466,103366375194771),(1468,10268860558),(1469,105563519238208),(1470,3948040130967424417809),(1472,436899746356011022),(1474,824239005419749478),(1476,120410080772243),(1477,3948040131521340907534),(1480,1035945574924869696),(1482,1139543212648366256),(1484,8486321992267675230262),(1485,9335142472474495918250),(1486,1504261105521393734),(1487,1504261105521393678),(1488,9003105606939358675099),(1489,96217066496016),(1490,247615514129579596624601300998),(1492,67707889381477186628796509),(1493,9335151511563211866284),(1494,123157517549664),(1497,76473561182700541968744619),(1498,68915892958479666493153423),(1500,1058470171877171338),(1501,126456723587174),(1502,864791196094267560),(1503,129207784521903),(1504,5030641769895663112414069523923122),(1505,105565331259408),(1506,1139542662825058485),(1507,76171219011297048329027750),(1509,96768768532615),(1510,3247018815225808371782),(1511,623997044324487282614945054891),(1512,139104932954293),(1513,1139547607875846313),(1516,1139544862318485692),(1518,783709904019308590),(1519,83568655515672),(1520,9150404799260976144438),(1521,8855378519866314449039),(1522,74959009283906837427200087),(1523,891813343278465159),(1526,1008923974476701785),(1528,1117015867252736089),(1529,1135035757280059467),(1531,8634085150470546735193),(1532,8929233021562488823895),(1533,96768768655499),(1535,9298280541963685331113),(1536,801736952147820687),(1539,7121262966551994310710),(1540,84122774093878),(1541,15235178663),(1543,34760196392146838866862106),(1544,1504250109666402311),(1545,10334953487),(1546,96768768688283),(1547,74960522106096258035064984),(1549,8855401009271242760281),(1553,15772459226),(1555,16175112368),(1556,1135033558256771143),(1558,5571353607808490274886),(1559,1585399019894218840),(1564,122406174359331217676034054),(1565,10035389090458142646279),(1566,100616991866926),(1567,7158160955548516860042),(1569,34759975017706604842237978),(1571,4624869764775942602002249773301894),(1572,8412584591307564245134),(1573,828762948696924295),(1574,1116991675178483832),(1575,1089950282312065105),(1576,846818694760842776950768074774),(1577,846824135148410040490903928854),(1578,9298249001915302977622),(1579,105565397893184),(1580,4464634536726974890009),(1581,8412584596255299461288),(1583,1139543212648267969),(1584,13651113095330339184727),(1585,9150548926543679635502),(1587,100616991588398),(1589,1026921332368310440),(1590,106115221545133),(1591,1089950282312196177),(1594,30225396227355194209665034),(1595,9150404784419448447030),(1596,9150675031733708955702),(1597,1121502422705234089),(1598,9150548930945954291766),(1599,36574175471421785026797590),(1600,1058452577677869231),(1603,36574286196927721115951121),(1606,9298240006267967250602),(1607,1058472918978519209),(1608,139100369076378),(1609,100615448510488),(1610,810742502202212376),(1611,1053941280395296874),(1613,1026919682631098536),(1614,792729753094529159),(1616,100953939833753197487767566),(1617,1878060425422651434),(1618,810742502202146832),(1619,1035926881885814886),(1621,132502896590993),(1623,8744630486034806055082),(1625,8892294512816187367510),(1626,10067492891),(1627,1085473625216540847),(1628,9335137998015349260457),(1629,9187564041576979701936),(1631,1139547611231649980),(1632,4464621029226963206169),(1634,1139544311153205436),(1636,139104060121269),(1638,12215238809),(1640,111830250545370408986271794),(1641,76171219020335033976479915),(1642,9298023803246062305434),(1643,12281905238),(1644,9298226471827102138524),(1645,131951059804241),(1646,170161290366662387679810123562814340833297),(1650,1139533863711998048),(1654,123158188638304),(1655,846824135369770947384649113646),(1656,508963939007823920),(1659,206716307021912),(1664,7017998479299053705291418459914246),(1666,1080962878159519856),(1667,9298244509318241558704),(1668,1139543762806513837),(1669,8966180598543021719756),(1671,1026919682966642856),(1672,1049464069583937707),(1674,1139543209829400749),(1675,940910601334199779885021052988),(1677,1080963428250927248),(1678,8855504605810728960144),(1679,981883686357368922),(1680,1080990361923018823),(1681,12987624804171660402780),(1684,106394770402076797124223067),(1685,9298275991627162722397),(1687,9298122867041077305433),(1688,8486186877131357364311),(1696,1504255606821888014),(1697,9335142502161846821044),(1698,7895909108658951888924),(1700,1116971880478531599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43408d89f70f51 0x21041d0860706c6 0x2cc41c845304e2 0x2114013825f108e) (w 0x174c51940298052 0xe0c2ea871884bf 0x1ea43c3804712fa 0x56c0b0813d003e)) (q (w 0x277c2b08839011a 0x21043b183990cee 0x2e4449980431406 0x211c41f820d00ea) (w 0x1b3c305805302a6 0x181c42284070c02 0x12c21b87cd1076 0xa42508027090e))) (q (q (w 0x11c5788968808f 0x24f404740538096 0x122441c86e102c2 0xa425083a11716) (w 0x1d8c0138407102a 0xc82021c0470086 0xebc4b689990c6e 0x1f3c4728263028e)) (q (w 0x21041dd88ff14aa 0x14c05580750086 0x21140148027090e 0x17c517804712d2) (w 0x10e0238969108a 0x9c059830f1071 0x17ec021804b008e 0xb740a940538086)))) (q (q (q (w 0x14c42081eb15fe 0x12c02389690086 0x11e2fd80b28087 0x181c02382291071) (w 0x1bd41f18978808f 0x13437187630d8e 0x1f3441d83ed080a 0x43401484a1004e)) (q (w 0x10c08d87a916f6 0x11e14780471082 0x9c24384370121 0x1ea45bd80290942) (w 0x9e02380430236 0x1dc0fc827315a1 0x24c2a985bf0b72 0x27ec39683d3033a))) (q (q (w 0x1b8c37086c70e0a 0x3d4420833709d2 0x211442383271772 0x17fc1fd881512d2) (w 0x20fc30684f50c0a 0x138427186090896 0x4ac086883b07b2 0x20d45bd80ed025e)) (q (w 0x5943b1814d004e 0x26ec0fc82588053 0xa2c04985530c32 0x1b8437289fb11de) (w 0x13a441887cd0dc6 0xaea021c8451082 0x210c2a983e90a4e 0x212454785870ada))))) (q (q (q (q (w 0x13a402183ed0c6a 0x28ac42083b50742 0x211441f844d08ce 0x181430484e51772) (w 0x434419883d09ea 0x1d8c09788370256 0x211c4b4881502ca 0x20d40148291055a)) (q (w 0x112a014c161004e 0xa430284df16c2 0x20d45bd860d01da 0x1c0c5ce4029804e) (w 0x24a021c3e909de 0x27540ed80f3163e 0x5940b08223044a 0xe841b8883f06ca))) (q (q (w 0xa401b89091082 0x2dec3068969029a 0x4bc41b8027106a 0x9c3028834808f) (w 0x8940ed80928097 0x12841f686e313f6 0x2424420804b008e 0xa41b88037107e)) (q (w 0x20d40a6860d12d2 0x20dc5bd810d004e 0x9c62b4029825e 0x158c2c08b06808f) (w 0x12f450281170097 0x295455a841513f2 0x1c3417c84f50c0a 0x20d4014815b1362)))) (q (q (q (w 0x1360238969004e 0x133c4218637153d 0x112c1b283770086 0x5943b1815b09be) (w 0x22c2ff8847106e 0x13a40a982dd017e 0x20cc3a18bb91082 0x11c4b4802914aa)) (q (w 0x1814422804d09ea 0x9c41a8609107e 0x112c48b84e480a7 0xe442a9405f8c12) (w 0x28f4072856d1086 0x13a44238833107a 0x23e226883f108a 0x23c42486350565))) (q (q (w 0x1134236846709c6 0x182417d805300be 0x17fc1568847108a 0xb7405f808b02c2) (w 0x13d45dc88410742 0x1d0c0a9804d106e 0x20cc4b4860514aa 0x11c01388350052)) (q (w 0x112c4c9863c80a7 0xfa41b288491086 0xf5c2e885d307b2 0x1cb449685bb07a6) (w 0x85c04987110e2a 0x13a4029852103b6 0x2ee405f88410742 0x1d0c0a9807505ba)))))) (q (q (q (q (q (w 0x5943b1883304ba 0x211427a804d106e 0x25a4014860514aa 0x211c304883f008e) (w 0x14e01388350bfe 0x23e0a980c105b9 0x20d407680e90f9d 0x119c02f4091804e)) (q (w 0x9fc66a80cb098e 0xbd40b0815b011e 0x23e4b481530116 0xfec22182bf0911) (w 0x1b941e9808f07b2 0x24c1d08715125a 0x2104048815300ea 0x14c17c83bb03b6))) (q (q (w 0x18143048a55107e 0x25a401388350052 0xa60268837008e 0x1d0c0a5860514a9) (w 0x20d407789691066 0xe645c0404d804e 0x2ee428740538942 0x259c1cc849f106e)) (q (w 0x25a405f860909aa 0x20d40a982dd04d6 0x23e023804d004e 0x2ee412b8a6d0125) (w 0x1b0c4e7870f106e 0x23c5c083d30942 0xf9c304883f09aa 0x21c13580bf0ec6)))) (q (q (q (w 0x20e40a9807505ba 0x11c4b489670052 0x23e0138835009a 0x145c3b183e50939) (w 0xa441c83a116fa 0x534086804712d2 0x20dc08d87a905de 0x2422055c08f025e)) (q (w 0x2ac4208bb91816 0x134023896912ce 0x11e047814d025e 0x1f34335825705e9) (w 0x210401488391062 0x11c30689690776 0x20d40ab8763026a 0x29243b1404d804e))) (q (q (w 0xa441c8075010e 0x1343d483bb1082 0x18344b483ff106e 0x1360138835008e) (w 0x1340a982550121 0x20d4023860d12d2 0x17ec0494047804e 0x20fc655884703b6)) (q (w 0x1e1c304884314ea 0x5741f289fb0dd6 0x1d8c28b86e3125e 0x153c5be83a107da) (w 0x20d4086860d12d2 0x46c3d484a7004e 0x20e4023812f106e 0x13d45dc40298052))))) (q (q (q (q (w 0x4ac09780291082 0x20d43068969008e 0x101c2474027804e 0x11e594841c8053) (w 0x6d40158447072d 0x540078c46809b 0x2460d78ace811f 0x1c52049c991043d)) (q (w 0x19413440ab8376 0x1b3c5e040b383e2 0xb6415640c18b9e 0x39625e874c8197) (w 0x10bc21680751969 0x73c13a8c9a81df 0x32ec17b82f50c4a 0x162449c86370a86))) (q (q (w 0x155458f8b3881e7 0x4f6203848a81eb 0x293a0a3c4070881 0x2d7a0cec5610782) (w 0x74c2a541af847e 0x8a64cf83d2836b 0x95e0bb817b0ab1 0x11fc28d8a090fad)) (q (w 0x9660f58cb3043e 0x16ba138c4a509ad 0x237c163427f8a82 0x8ec5ae428b83e2) (w 0xdd2147c1e10612 0xc243eb40318062 0x2fc1364291860e 0x2441018b66855b)))) (q (q (q (w 0x21d41868a508577 0xafe25b84a7110e 0xfbc5768b490b3d 0x22144ab8c58858f) (w 0x174413c85ef057e 0x1e340ac87af1756 0xafe0b3887702be 0x12dc50f8a4115d9)) (q (w 0x8ec3eb82bf110e 0x16541138241129e 0x5643d7887f041a 0x21dc0b1876907de) (w 0x78404842bf82ce 0x221463d82d10fae 0x2bb4376894b1536 0x2b8419c85b3096e))) (q (q (w 0x244c2e88c8685b3 0xb6444389c1110a 0x21fc2ca83390552 0x57c3c681590f5e) (w 0x59c43b81630ed2 0x206c57085b3057e 0x1d4c4958aec85b3 0xc34443822b096e)) (q (w 0x1da443b82d90457 0x5640b181670f5e 0x21d216cc87f10e6 0x218c086812f16fa) (w 0xaa4531888518f6 0x21dc1f7822b0672 0x59c3d7878d0ed2 0xafc0ac815f02c6))))))) (q (q (q (q (q (q (w 0x21f443f887b1036 0x21cc57088830c06 0x253c60a422b85b2 0x164c2e583bb05e6) (w 0x7ac10685951262 0x21cc570822b051e 0x323c26a42bf909a 0x7ac18682910b26)) (q (w 0x89216cc84d051e 0xb760a5814d0102 0x2134147859309aa 0xafc16c81eb11ca) (w 0x21cc2ca8ae10456 0xb7616e88e4861f 0x12542a8433783d6 0x13544ec856b06c7))) (q (q (w 0x2b3c1878059066e 0xafc16c88e505e6 0x1654439822b03d6 0x31ec64d405995c2) (w 0x7845d58279161a 0x64c2f78baa8457 0xb66191881a857f 0xc3e18889050c75)) (q (w 0x2d9a19bc1eb13c9 0x184430743719992 0x4bc5c48a7086ff 0x16bc50b83f70fca) (w 0xf9c47e85250ba2 0x1da443b8bed11f6 0x1e340b1815902ce 0x161c1d882a90d7a)))) (q (q (q (w 0xcdc308833906e2 0x9241868b5d03d2 0x220416c8835109a 0x14fc53b42d980b2) (w 0x14da1b8c939098e 0xe1401843838382 0x69413f82230a46 0xcc443940318a82)) (q (w 0xb6444280591102 0xe1628589c285b3 0xbec14889450e71 0x213429285a516ba) (w 0x15b430880591102 0x2f424a89f88723 0x9dc49283af0776 0x258c5ae802f13be))) (q (q (w 0x15ac42685a713d2 0x2f60f58563166e 0x164440824910e5 0xe4405e85ae84ef) (w 0x158c13b847f0fae 0x16444081e303d6 0x16ac65783c8817b 0xe46148887283c7)) (q (w 0x213413b8b5d08fe 0x52c0408222875f 0xa4465b82f5029a 0x9dc18f87d710e6) (w 0x315405e83af03c2 0x221c02c8881070a 0xdfe1bf80bd85b2 0x2ffc4ca82910671))))) (q (q (q (q (w 0x92443d81eb03c2 0x1b0c4a589d6870b 0x1ebc0b383d310ee 0xc2c2b683d90732) (w 0x1b742d780750ad6 0x130c1108bff18f6 0x21cc12483850126 0x164440837f110a)) (q (w 0xdfe05e82d9110e 0x15ac052838b1359 0xb5c2d7862511c6 0x24c261822117fe) (w 0x21ec4268249070a 0x221443980591102 0x2f41bf85d10ba6 0x24e44182d9110e))) (q (q (w 0x213413b839116b9 0x220426a8259031e 0x24c27b81eb00b2 0x22c492409395c2) (w 0x2fc447e85d109e6 0x3312052c88510ee 0xf640528a7709c2 0x21341118bfb0b5e)) (q (w 0xb54154833110f6 0x94c19c81cb03ae 0x24c3eb8ae1061a 0x2632052c0591102) (w 0x6342c4824f0c06 0x16444083310126 0x3042798492817b 0x285c030857d03e2)))) (q (q (q (w 0x17ac23d8c910e26 0xc3405e80a504ca 0x164440884d0662 0x1d5417940618126) (w 0x18443940a585ea 0x22144ab88fa80c3 0x15143b4878d10ee 0xa440b1815f02ce)) (q (w 0x164440881b10e6 0x180c0b640bd8a4a 0x2d740eb899503d6 0x2b841248971035e) (w 0x220443d884d10e6 0x2f4030809300b2 0x6be4f08b40817b 0x206a127c27715c1))) (q (q (w 0x334c0f14259864e 0x9de0938a7c83c7 0xeec48885cb13bd 0x87c110802f04ee) (w 0x18405e81e303d6 0x164440884d0126 0x16612c87ff049e 0x1d12030c2cf12e1)) (q (w 0x20ac40e8827080e 0x17fc2fd8a708127 0x29c205ec00d0016 0x2092127c00d0016) (w 0x9b212cc82d13c6 0x289a148c4150826 0xb3e48483bb0066 0x59c3b0874b103d)))))) (q (q (q (q (q (w 0xb3c3fb896902c6 0x19ec37542d59032 0x209450b84a109ae 0x115406686030b8a) (w 0x1d0c02c8167103e 0x1e1440c830d05ea 0x32dc59142d79812 0x346a145c1930516)) (q (w 0x18ec14582cf0afa 0x271413689730512 0x2ac440c82d70e86 0xa2e18682f5016e) (w 0x209c40e807b1491 0x7a40f784490fee 0x2ac41458065165a 0x1e9c0b18761029e))) (q (q (w 0x57c0b3881f02b2 0x9744dc882680cb 0xbec17b82f503de 0x20944168c7915e6) (w 0x182430285ff138e 0x1fda145cb2d086e 0xe6408b82cf0e96 0x10f440e83fb093e)) (q (w 0x20643a1805911ee 0x58c3b0814f019a 0x1bb44a5828b127e 0xf345a086eb0e52) (w 0x59c40f84b70f0a 0x19441781590f4e 0x10fa145c82b02be 0x27bc2fe82d79546)))) (q (q (q (w 0xbd417d8923105a 0x24fc25b80cd0516 0x1e141e68b410dd6 0x1e9c0b3881f02be) (w 0x194417882b02b2 0x180c16b89c68517 0x1bac49f828b0b66 0x334032882f1682)) (q (w 0x207c1e681590f4e 0x1960af878502ce 0x3b40748a550f95 0x180c4e6428b8c0a) (w 0xcba16bc1e914aa 0x148a16cc6a9044e 0x2c4a1bfc60309ee 0xe1622a84db1292))) (q (q (w 0x3f404981390911 0x1b6c36986690dbe 0x31f406584071596 0x180c2fe882b105a) (w 0x209c1d080590f0a 0x17444a04093903a 0x31f406586e9087e 0x1643c28819105a)) (q (w 0x13a432a84408273 0xe2e2fd882b080e 0x24c412836b0272 0xbe402c882703b6) (w 0x289c07480b9059e 0xff40b08153019a 0x59c0098819103a 0x45c1cc82d48723))))) (q (q (q (q (w 0x2ca424f81530942 0x4c1c8812912b6 0xff416b89668253 0x24a094c1290f96) (w 0x1b6a049c603049e 0x173421f82f5150a 0x2f408b8c7d0196 0x2054006800b14e2)) (q (w 0x2545ce40bd80b2 0x1b5c33486c701fe 0x31f4065843f0db6 0xe2c1d080590f0a) (w 0x20941b580bd103a 0x206416788270126 0x89c02c80cd0016 0x1d8411281db1796))) (q (q (w 0x5840b280ed0066 0xce094815302ce 0x71a049c7a70296 0x149415b803f0466) (w 0x20a433883c9027e 0xc041f684790dce 0x205c410882f0962 0x155a04ac8270f92)) (q (w 0x24bc4ce83ed16de 0x128409f40bd8742 0xcbc06582b7159a 0x20543e488171042) (w 0x1a6430b41c78f0a 0x18f441680cb0ba2 0x128425584af159a 0x93e13787c9102e)))) (q (q (q (w 0x13a42b68b1d1055 0x183a16ac5590aae 0x112c566863d0bd6 0xfb403783fb0942) (w 0xb5438a86e5091e 0xbb41d08109012a 0x88441381db03c2 0x256412810d13d2)) (q (w 0x169449c84df0099 0xc44187863d09da 0x208c084825b120a 0x137c1cb404d9032) (w 0x6d4084c4e11272 0x8fc4ff89fd036e 0x2064411804d0326 0xadc09f404d842a))) (q (q (w 0x1aa433881b5865e 0x12c418083ed0dce 0x2084413804d105e 0x20543b087c9102e) (w 0x239c197404d844e 0xbcc1b582fb0a32 0x13d460580cb00b2 0x1345dc84e70d9a)) (q (w 0x209404a8227042a 0x6b40d1802b006e 0x43400f800b0336 0x20743c288150ec2) (w 0x1c5412781ba809b 0x20540e382d505fe 0x1cdc33786a30742 0xc040da4095817a)))))))) (q (q (q (q (q (q (q (w 0x14941bf419b8962 0x164621861b06ca 0x20ac41680cb18fa 0x6d630185fd0c12) (w 0x15b43618b590e8d 0xfa42cf8365173a 0x9140e888290072 0x6d441280951a1e)) (q (w 0x1c6c39b819b105e 0xe8405e86a30cde 0x76c1768227104e 0x13411282231212) (w 0x20543c2812f103a 0x5940b381610ec2 0x7c019810d0126 0x205c41088230252))) (q (q (w 0x534019c7a70f92 0xe241a28828809b 0x112c113823706ee 0xbe417d80bf065e) (w 0x2982049c60905ee 0x139422584a107f6 0x32841eb83d906ca 0xe842cc8715125a)) (q (w 0x1824412882709d2 0x20740f58437138e 0x53c03a81db1362 0x59c40a803300de) (w 0x18dc54f8828812b 0x2bcc1ea882f07d2 0x252c250836506ee 0x1a9402f844b12ea)))) (q (q (q (w 0x24c17d80bf0d46 0x1bc04a82f705f2 0x22c04487cb00ea 0x1d840268815029e) (w 0x10dc4e38033010e 0x5842ff80cb105a 0x2d3a02fc60902ce 0x12ec41789b308f2)) (q (w 0x209c25084e1097a 0x13941e0874c8127 0x78410b80931512 0x45c20880bf05f2) (w 0x205404580890f96 0x21c3b0804d02ce 0x24e02f87a70066 0x44409d8a35013d))) (q (q (w 0x12bc33186df091e 0x1c8c36586c30956 0x183a04ac3a107a6 0x1644319837101e6) (w 0x208c0f0821716a2 0x20a41ec84e51032 0x8bc1c1409f87d2 0x32c2eb861b065e)) (q (w 0x20942fe882d18fa 0xbec12e836b0b7a 0x280c35488ef0e5a 0x1b9c37082f705f2) (w 0x13942508489013e 0x2541ec83e307d2 0x24c40e84070742 0x1f2440b8821104e))))) (q (q (q (q (w 0x5843c280a900ea 0x17c02c8167102a 0x1343d380870ec2 0xcc044808b0f96) (w 0xb6439840938b66 0x302c2df80cb12c6 0x101c5dc84e70d9a 0x87a04ac25d090e)) (q (w 0x281c025809f9816 0x207424c84bd0642 0xbec13180bf012a 0x24c0f588e50776) (w 0x1640b3881502c2 0x22c3e5804d00be 0x45a049c0330112 0x9641c34095882e))) (q (q (w 0x1c3c47785570c36 0xe841eb86c30d8a 0xdac4138095103a 0x32c0ed81eb042e) (w 0x2bfc412882d18fa 0x16403a86030bf6 0x20ac0378092817b 0x59c40a805f017a)) (q (w 0x22c3e5804d02c2 0xce0ad80330112 0x136c2d883e702d1 0x1fca026cb131292) (w 0x1e1425380d101ee 0x20840ac815f0f4e 0x13420387c9102e 0x18f202fc36d06ce)))) (q (q (q (w 0x174424484a1023a 0x26ec519882f13d6 0x1e1406580d104be 0x20b420387c91042) (w 0x1fcc08780f68127 0x5543d384a714ca 0x17f4416805f0126 0x2c54412836706da)) (q (w 0x24bc39488ef15ae 0x208437586ef127e 0x13420387c9102e 0x135c1f3845a809b) (w 0x2952026c04d09b6 0x2c6c4138bb913b2 0x1e9c3b084a707ce 0x13543c2815502ba))) (q (q (w 0x1340d883cd104a 0xcc40f8487080e 0x109c023404d8b66 0x1d4097849f0936) (w 0x25d41e88b390732 0x17e1b584370b66 0xeec0128a25104d 0x2a405f844101ba)) (q (w 0x22c493893d1442 0x30241e8895f0d8a 0x2a2452a83fb0732 0x16cc106812f139e) (w 0x12cc332836b0f0a 0x17c37584d90942 0x5743d3876107ce 0x1144412878502aa)))))) (q (q (q (q (q (w 0x205c41081b1079a 0x13440e8033103e 0x126403a8052804b 0x2dc05f895f093e) (w 0x4bc47283bb156a 0x1acc2ea86d480a7 0xe94291864d0a4a 0xd941b3821b073a)) (q (w 0x1d421d82f91a82 0x2a459483fb017e 0x209c53884f7022e 0x4bc52a8c1100a6) (w 0x16cc3e488171042 0x20b449f8975086e 0x1bac02f88250bfa 0x20741f3802509b6))) (q (q (w 0x96019881f009a 0x2954167868514e1 0x1d84043812f12be 0x2064026881d004a) (w 0x1d82012c4370b66 0x2df40ed88291956 0x27ec375855914d6 0x13a41f686e3125e)) (q (w 0x2ee425388270742 0xcc40f812f103a 0x2c304882509ea 0x1640768153021a) (w 0x1e9a026c08b004a 0x3b40a9804d0236 0x13601280590116 0xbdc31d84e908f9)))) (q (q (q (w 0x20bc19b8317104e 0x1bac2e88c79133a 0xf9c41484db11fa 0x32c3b083cd134e) (w 0x5640ab81190f0a 0x16cc019881f02aa 0x20944f7882d09ea 0x13401280590c12)) (q (w 0x129c1d5881c80a7 0x2ee4650405f8942 0x35041cc89f5103a 0x17c26c86eb12ea) (w 0x1d429780870ec2 0x295414587cb02a6 0x13402987a707fa 0x16cc012805909ea))) (q (q (w 0x96019881f041a 0x4e2026ca530de9 0x54c06680650172 0x474026852f16f2) (w 0x7ac4138095103a 0x49c57f826b0242 0x251c40f820d0026 0xdac01986050bf6)) (q (w 0x271c4158603104a 0xd5c039404d804a 0xac2a680a702ae 0x88c2d787cb0346) (w 0x8f4655824b03d2 0xf9c1f287611052 0x207c10683d90a5e 0x20ac2fd86030066))))) (q (q (q (q (w 0x2ee2015c04d004a 0x129c413840909ce 0x46c53787a70742 0x1f2440b882102a6) (w 0x17ec4a3882d103e 0x20941b580330c0a 0x944e3882b0c06 0x1f2c045881d0056)) (q (w 0x296c0668967009a 0x18142fd8947103e 0x180c412836b0066 0xac01289c71056) (w 0x257c04587ca80a7 0x30b4029804d12ce 0x17ec4a3881f0056 0x20941b580330c0a))) (q (q (w 0x944e3882b0c06 0xae68d8338804b 0xce18183050c91 0x684682827b0659) (w 0x6a4262404d8352 0x14c15182f880a7 0x48a026c04d0402 0x131402681a910ce)) (q (w 0x814682404d8352 0x13413d821f0992 0xb0c1848d0480a7 0x1804173405f84f6) (w 0x3ba032c05f04f6 0x2ba41d840738742 0x45c51484bd0ece 0x56c19080731126)))) (q (q (q (w 0x54c045803b1142 0x116445f805305da 0xb2c46388d10c16 0x1940c681cf11b6) (w 0x1e6402f860d1102 0x233c433810304f6 0x892029c9670c0e 0xba4357805f8116)) (q (w 0x13402982a704ce 0x13a447c405392ce 0x22fc08688c70742 0x22c4c081531212) (w 0x259c12e82670d5e 0x14c3868893080e 0x181c467860d1102 0x2da41534065809a))) (q (q (w 0x14c02680650127 0xbbc57886ae80cb 0x234a04ac96704ce 0x224c0b88a83178a) (w 0x4bc22c808b0f7a 0xbd446884c50236 0xaa408186010f32 0x1940f58095054e)) (q (w 0x22cc421860d1102 0x14c0268607119e 0x2f14586404d80aa 0x1abc262825480a7) (w 0x19602680e701d6 0xa8411280890059 0xb6026886700ca 0x13443381e90bc9))))))) (q (q (q (q (q (q (w 0x101c1c9402d805a 0x16244c6404d962a 0x157423d4065831a 0x17042e586bf0e26) (w 0x154c43040958c06 0x45a053c33f0686 0x2a600981310eba 0x1fba05bc47f09a9)) (q (w 0x7bc5ad40b9862e 0x32e2158ab2817b 0x127a06ecb45114d 0x264a077c49b1396) (w 0x8fc39e40f388e6 0x9843db821f01ef 0x4764c4889c8233 0x228c43b8b091111))) (q (q (w 0x4c61b581468253 0x4e626583150b15 0xe7c09dc325004d 0x4a20a3ca1b19da) (w 0x2282094c8a3023a 0xc94407414f9836 0x2cfc4504157908a 0x23dc449416999b6)) (q (w 0x6d61f483d48363 0x6ee0e589b51935 0x71e22a80d7087d 0x316c0f089950671) (w 0x17fc408422f8442 0x1e0c22a846315c2 0x8f60b38803199a 0x43408d8c0f0f49)))) (q (q (q (w 0x92e19985c8847f 0x1392127c2091211 0xd6451e85ab17c6 0x914018425986ba) (w 0x96e09783fe8063 0x29c2131c1931735 0x114c26b426b9362 0xade2a285ae8517)) (q (w 0x22c161c0eb02a5 0x54a16ac12f059f 0x4ac0a440b5816a 0xb161e582c48293) (w 0x106216cc0130d09 0x18040db4047808e 0x3ce61380f2836f 0x382047c199011d))) (q (q (w 0xd040fd40e18256 0x7ee18a82ba8333 0x8aa000c0030001 0x964547400383d6) (w 0xee308803a8457 0x213a125c24b12d1 0x22407042598266 0x12e0f5804a81c3)) (q (w 0x20fdc19303f5 0xd2c2e74001800a 0x2545d040c18182 0x25618682f5142e) (w 0x285a099c13304a9 0x118c49142558ba2 0x8a44d242bb896e 0xc344ac81d88453))))) (q (q (q (q (w 0x34bc252878e83b3 0x10dc26d84d908aa 0x16b468885a8862f 0x67659b857f033a) (w 0x374196cbf31131 0x8c32040dd91a6 0x6760ce86f2866f 0xf5a1a2c9751739)) (q (w 0x33021bbc599163e 0xe1e44b8383856a 0x127a07bc24501ed 0x1e521c4c49b1662) (w 0x25ac21e882501ae 0xade12282b68717 0x1e8a108c211074d 0xe842b34391880e))) (q (q (w 0x94c13f43938732 0xd4c2c78a8e84ff 0x5941fc439786aa 0x17d418a863f0b12) (w 0xb4c300873b09ca 0x2f418d42d38326 0xc5409c858503ce 0x350a09cc2d3097a)) (q (w 0x200218dc3150326 0x202440587ff1516 0xa1409d8c630ab6 0xa8c10f860d00aa) (w 0x81c10182f30c02 0x12f409c831b0ada 0x181c305831505a6 0x87e3138b028273)))) (q (q (q (w 0x7ac1a583470ad5 0x7d41078688850b 0x287c0118111021e 0x194c5ce83ed0aae) (w 0x1bc44ba892f133a 0x5a42b78a6b0dd6 0x1db425b87650eea 0x25d45cf41f58742)) (q (w 0x5a453586eb03ea 0x7d63b684b70eea 0x2e74011865d00f9 0x43c375897507a6) (w 0xe8428b84d90222 0x1ddc0908ba280fb 0x76c2da82fb0442 0x155c3158631021a))) (q (q (w 0x252c24483ed0aa6 0x1bac376892f133a 0xb6c4b841218742 0x115462d8769041f) (w 0x48469484d7056e 0x1f41ec85ad0ada 0x2c5c124815f0eae 0x1dbc02a8761064e)) (q (w 0x12dc313875b0eca 0x1de203ec1f50eda 0x24bc3a48af30c02 0x181c3bb84070912) (w 0x2f0c30687690742 0x4863b183010962 0x154a03ec16700f9 0x14520fac3b7077a)))))) (q (q (q (q (q (w 0x209a0dec1c3037a 0x24441dd41c39732 0xb4e183846a8547 0x1dc417d8237065d) (w 0x28cc2e881651756 0x1d04353883f0572 0x24b45cf431b8b2a 0x155c2d7871507b2)) (q (w 0x131c115856d0b1e 0x76c10b81d706ba 0x324417c82e70216 0x12d45188a83118a) (w 0x584306883f0c22 0xaa4133815b0f72 0x23040a980750626 0x22f41d084870c0e))) (q (q (w 0x4ec40481270486 0x1804461410b9776 0x42e5dd810b06bb 0x39416582c5151d) (w 0xc842088ca7097a 0x774528811704f6 0x181c121810b111e 0xc4c093826702a6)) (q (w 0x2eec306885f0d42 0x4ec404815b12ce 0x76c23285a881cb 0x21a41128049071e) (w 0x22fc1b2852517ce 0xae418d8c430c36 0x5843ca883f096a 0x27ec37288c102ca)))) (q (q (q (w 0x123c37088ef0dc6 0x181c4c18153021a 0xe84306887d0352 0x93c45e82d5111e) (w 0x4ec40480e50116 0x2eec1ae8bbb0272 0x66c119813e8217 0x231209fc4b10602)) (q (w 0x1aa4338813f0216 0x4341d0848f0dce 0x54c4478983117a 0x22c16a8607049e) (w 0x56c3dc80e5003e 0x217445481650ee2 0x183443e883f0fce 0x4ec40481610f2a))) (q (q (w 0x318443c40e59776 0x140427d888b116a 0x2b605681248217 0x33443bd413f84e6) (w 0x1ad20cdc76b0ef2 0x158a0eec0e701d6 0x3a435b42c58b46 0x1d41ea431b81da)) (q (w 0x336c29e821e8643 0x228210fc627062e 0x14f40b488e90b36 0x87c3c8896f114a) (w 0xd7629284870c4e 0xe2c1c7cd311139 0x87c1ae881e873f 0x194c49e86eb073e))))) (q (q (q (q (w 0x122437186e1125e 0x5640b1815f132e 0x101c313848702ce 0x1e0c18c8810843f) (w 0x4ec11c43198f4a 0xd7601289688473 0xe7e01383230c16 0x25fc484808b0301)) (q (w 0x44a121c3bb0486 0x299406880d50746 0x35620388f70fe6 0x203c0ad8ced028e) (w 0x1f143fd81350c0e 0x4ec3ff81550f06 0x4ec0ad8802828f 0x2fc403f8128874f))) (q (q (w 0x97415086010486 0x5544b282f9019a 0x5c0f4815b1472 0x4a6306811b0016) (w 0x1fa06ac45501a9 0x46c0a9808b0c02 0x18045f8407f873e 0x227c43b88a30fc2)) (q (w 0x1d40ad8bb900fe 0x1834303815309aa 0x554243839f0252 0x56c3ef407f8236) (w 0x1aac1d08937094a 0x2ee4303836b0d76 0x39c07587f11656 0xe7c094807f019a)))) (q (q (q (w 0xc8c012407f890e 0x181c4604129804e 0x21f444e84a501aa 0x56c1cf87e710ba) (w 0x183403f81550f2a 0x1fe1cf81350252 0x3565018c131631 0x37c0de8233065d)) (q (w 0x1c14396812100d6 0x1b8465586a90ce2 0x76c0fc86e70dc6 0x297c2448659005a) (w 0xc042588323141a 0x37e1d084e9004e 0x1c3c51087e30db1 0xfd436186c50e16))) (q (q (w 0x1d422b845907ae 0x12b4274815300e6 0xdac20380d50952 0x101c06f41218742) (w 0x2ee430386bb0d56 0x2cac64981730d3e 0xe7c24386a10fe2 0x87206fc0eb01ce)) (q (w 0x4ac09182f90542 0x3ac00b808903d2 0x4d406f81dc826b 0x122206fc07f0c4e) (w 0x101c1d0872f0dca 0x249435586bb0ca2 0x4d612e82670d42 0x26d4153821b02a5))))))))) (q (q (q (q (q (q (q (w 0x2ee409a82f919aa 0x1834243860709aa 0x1ac430086b6826b 0x49c49286070d56) (w 0x1fc1cf8135021a 0x12c406f86270c1a 0x232209ac0270602 0xfb42458d17080e)) (q (w 0x1a8c352892f1296 0xaa41118227065e 0x183401382a70c02 0x22c12781a90c0e) (w 0xbbc11241bd821a 0x9c18084b1037a 0x37c09a808b0352 0x4d404581530c4e))) (q (q (w 0x5843be413581be 0x121c06a8121132e 0xdac3d587b50c4e 0x2ee43dd83a1080e) (w 0x121c30384d50f7e 0x1ee430687af12ce 0x13c2ed80ac81ab 0x166422085b90b7e)) (q (w 0x27ec49e872d07ae 0x123c37186e10d8e 0x1eec20383a109d2 0x22c303824f0f7e) (w 0x3540868149003e 0x1e843d587af06d6 0x37c4b381350f72 0xe7c01383230c1a)))) (q (q (q (w 0x9c191802500fe 0x1acc2f0818680ff 0x319a056c5290a56 0xda419040d5880e) (w 0x43408789eb02a6 0x176406a848b0912 0x24bc4a589f30c5e 0x136437586ed12ea)) (q (w 0x574676875f07ce 0x38c303880f02c2 0x20141cf880912d2 0x189c01389850f8a) (w 0x1fc09d87a50962 0x18045ee831881ab 0x9c06a89690646 0x25a206ac07f0276))) (q (q (w 0x35603f80d50472 0x37e09d8c6712d1 0x35403f84a5074d 0x35406f8437028e) (w 0x1a0a03fc07f12d2 0x27ac063869d0bb2 0x20944f886b9021e 0xdac22a8c1106ce)) (q (w 0x1e143e488210dda 0xe8c1cd87a7199a 0xc9c03d83d50e96 0x265c26c86eb12ea) (w 0x2c5c1f3848702b2 0x189c0b38bad02c6 0x1a7206ac07f00aa 0x27ac22e80c70bb2))))) (q (q (q (q (w 0xda46808401021e 0x20944e383e713e6 0xf5406a80590c12 0x20843e487850f4e) (w 0x3334193874b00f6 0x1bac49789750dda 0x58c58b83e709b2 0x2eb42438159132e)) (q (w 0x1fc02a862702ce 0xad425c89bc81ab 0x37e2ff86051022 0x28dc03385710d01) (w 0xad430c85df1496 0x333406f87828243 0x136437788ef0fee 0x265c0b18b1707ce))) (q (q (w 0x59c5d6848702b2 0x1fc02a80590c4e 0x342c40540df81aa 0x1b4340856d0ae2) (w 0x145c08889f1076a 0xd9c4078809174a 0x71c53c82af06d6 0x1e0c3d280df1822)) (q (w 0x3543fb88050f8a 0x1bac3788975127e 0x265c58b83e709b2 0x59c0ac8163175a) (w 0x1543138487199a 0x35c1f040d580fe 0xcd462d40df88aa 0x323c61182dd026b)))) (q (q (q (w 0x35403f848703d6 0x2e0403a89e8828f 0xdb41698ba51696 0x37c1ef8a5b1306) (w 0x1e541f3845501ae 0x7ac0b1815f0ee2 0x121c0a388251152 0x129406a807f00aa)) (q (w 0x230415a899a8293 0x20943ca88c311d6 0x1bbc47786050c12 0x58c0af85ff1a52) (w 0x189c269807f00aa 0x1fc02a814900b2 0x5240a387e68293 0x137416984d4828f))) (q (q (w 0x7ac4f482491892 0x5341a582a28293 0x2240458bb909aa 0x51c2858c230292) (w 0x35403f8627090e 0x2ed405b8134828f 0x2ee43ef88e515fe 0x7ac044808b029a)) (q (w 0x62a05bcc2302ce 0x31240d680bd0a42 0x27a44848149066a 0x59c6118855016e) (w 0x241c59e40b783d6 0x121c0a380b6817b 0x2de06a807f0c4e 0x12320a3c5ff00b1)))))) (q (q (q (q (q (w 0x24bc3448489015e 0x7dc38d807900ee 0x1c7450f8b63135e 0x190c3b688530742) (w 0x2dc06a820d113e 0x5a42438159132e 0x189c0b381630b2a 0x14d41d641bd80fe)) (q (w 0x19cc23082b1007e 0x71e27e86870d16 0x1dc06780c7136d 0x14d405080ff0202) (w 0x28627e8001007e 0x10432f80cf1871 0x61c2bb8001053a 0x1dc02b40418af2))) (q (q (w 0x192c03383a30222 0x10406380fd019e 0x13f400080a1030e 0x71c0ef86630dd6) (w 0x90411d8c9704de 0x1eec3b9815f0f2e 0x2dc41387eb10c2 0x33c437b86690aee)) (q (w 0x354106859f0af2 0x13643788653143e 0x121c0ac8997037a 0x58c2ca8169044e) (w 0x1fc313805502ce 0x232415781468083 0x209c15a88cb0bf6 0x194c50f815f0f2e)))) (q (q (q (w 0x265c0de84d90de2 0x5a4113848702b2 0x1540b381630b2a 0x15e03f80b70c4e) (w 0x118c5fb85ff1195 0x1e5c02b804100cf 0x13643788653143e 0x57c05b8227037a)) (q (w 0x5a42438159132e 0x189c0b381630b2a 0x19c44f404180fe 0x7041818c7480af) (w 0x8c02780af0226 0x29c2ab859f0c62 0x2e7c1f6848904ae 0x2674329894b173a))) (q (q (w 0x1bc43768975125e 0x2dc06a820d0dd6 0x5a42438159132e 0x189c0b381630b2a) (w 0x15bc1d084fd00fe 0x2e7c1f5855680cf 0x5a406a86c713f6 0xe8402081630b2a)) (q (w 0x29e03f81670ade 0x1904069803d01f1 0x2bc08881370066 0x1d441f684890c62) (w 0x8d405386670dc6 0x207c3ee8853037a 0x19c535876d0f66 0x13f402b83a10ade))))) (q (q (q (q (w 0x265c0af8163016e 0x189c02a816702b2 0x1a2201ec48700fe 0x155c011804f015e) (w 0x8c45cf83ed0912 0x6f44ba892f133a 0x29cc38d833d0eda 0xe842b78a8d149a)) (q (w 0x5644cb80d5041a 0x58c2ca8169090e 0x3e603f862702ce 0x59c0af80b700ae) (w 0x250c318411380fe 0xaa42b780a70ea2 0x2dc089803d00ae 0x59c0ac899702be))) (q (q (w 0x104243807f0c4e 0x136403380f8807b 0x57c05b87910f2e 0x5a42438159132e) (w 0x189c0b381630b2a 0x34c585411380fe 0x4dc01980d38c82 0x18c40e080af0222)) (q (w 0x214c0de83ed0912 0x1db43d9881f0fba 0x29ac33386e30ea2 0xe842b78067014e) (w 0x59c0ac899702c6 0x121c03f862700aa 0x19e27e8113007a 0x1fcc0578111066d)))) (q (q (q (w 0x29e28b8a6f14ae 0x23342f180790819 0x1084359837d0a62 0x2be39984fd0b2a) (w 0x1ae4087813701a5 0x29c1cd83a3015e 0xc0c0e086490c9e 0x7f4593862b060a)) (q (w 0x44c01e859502d2 0x21843f5882709fa 0x1bac4ba86f70cd2 0x1eec57686ed1296) (w 0x19c44f81630ee6 0x59c0ac8997016e 0x121c03f862700aa 0x177c1c08538814f))) (q (q (w 0x3141ca8101015a 0x1c2432480330556 0x1914320864b0c9a 0xe0427f40ad89fa) (w 0x122c18180fb0806 0x43c03580c3019e 0x1fac4138113007a 0x1bdc338866910c2)) (q (w 0x1eec57686eb125e 0x19c44f81630ee6 0x59c0ac8997016e 0x121c03f862700aa) (w 0x44428b40af814e 0x2bc05640d38746 0x21843f58827007a 0x30ec2bb85790cd2))))))) (q (q (q (q (q (q (w 0x1bdc33180a70b2e 0x1dcc243899715da 0x1eec44f80d30226 0x5a405b815900ce) (w 0x189c0b381630b2a 0x282056c07f00aa 0x15dc2cb80ad0562 0x1bdc3318669014e)) (q (w 0x1eec44f877315da 0x19c41387eb10c2 0x121c0ac8997016e 0x59c0b1859502d2) (w 0xf403f862700aa 0x31404b40678226 0x33c32086490066 0x22f2000c001146e))) (q (q (w 0x1ac32089f30bfa 0x1924465833905f6 0x415482ab056a 0x8d4334867112ea) (w 0x1bdc37585790aee 0x2bb458080d319e2 0x22b43dd889f0ee6 0x3e441387eb10c2)) (q (w 0x104089803d00ce 0x58c05b859502d2 0x1540b38159132e 0x6243807f0c4e) (w 0x25c44658bff0269 0x92445782a9056a 0x16409a820e807b 0x28dc46580d717fe)))) (q (q (q (w 0x231c124803d11f6 0x58c45688af0ee6 0x9bc047404180aa 0xf242b98ac1039a) (w 0x76c0f085570b32 0x189c1248c270442 0xe8405b80d500fe 0x274c15584c080cf)) (q (w 0xcc0fe85730c92 0x43c32080671162 0xfb403a8023021a 0x34c0208b9d173e) (w 0x5644cb80b701aa 0x4243862702ce 0x24bc4ba86f70cd2 0x1fc13886eb133a))) (q (q (w 0x2dc03e8772812f 0x19a03ec07f02c6 0x2e7403a802300d6 0x20a44138ca10066) (w 0x267404b83291042 0x1bdc375867112ea 0x354106832b04e2 0x59c0ac8997016e)) (q (w 0x34c00084870c4e 0x1fc02a807d07ce 0x17fc16b831a80cf 0x1d408683fb0896) (w 0x2e7c1f6848906ca 0x16402b83a1173a 0x59c226846308aa 0x1bac497897502be))))) (q (q (q (q (w 0x50a02bc05509b2 0x15ec32086490066 0x2e04340810f0046 0xe6c036851714de) (w 0x1bc40698067069a 0x15c26c86f70ce2 0x5644cb807d07ce 0x35405b848702ce)) (q (w 0x1faa019c62700fe 0x19e0bb817b0b32 0x1ae19e8b9d10c1 0x25d44ce80670066) (w 0x1f41f384d90dd6 0x59c0ac8997016e 0xce243807f0c4e 0x1eac3ac866b0f75))) (q (q (w 0xac407f40978f42 0x43c004867513a6 0xfb403a8023021a 0x260c28b9d173e) (w 0x232c5c08075045d 0x10412488fb0736 0x209c45788c7007a 0x6e4106832b0012)) (q (w 0x25c069803f030a 0x25d437b866902c6 0xf9c26c86eb125e 0x121c0b38159132e) (w 0x1bac4ba806b00aa 0xcc1f384d900ae 0x2dc06a809700fa 0x59c0ac899702c6)))) (q (q (q (w 0x4243807f0c4e 0x2dc516821e8047 0x1540b38159132e 0xe84243807f0c4e) (w 0x49c20d80c08067 0x218c1688cb704fa 0x92409a8b4d12e2 0x28fc1fd86e8807b)) (q (w 0x25c403a836b05d2 0x7342fc889d0986 0x63c57581d70a8a 0x10dc44d8159007a) (w 0x59c42a81e3051e 0xa3c4ee824900aa 0x9240b3885502c6 0x228c01981e2807b))) (q (q (w 0x227c42a8487007a 0x8c4508249016e 0x354000862702ce 0x2bf4317403380fe) (w 0x1514452894d13b6 0x25c41e482fb026a 0xcc02c82db158e 0x207c44d88a10492)) (q (w 0x265c05b80d50046 0x189c02a816702b2 0x8e000848700fe 0xaa416d8bed035d) (w 0x4d411789710f3a 0x8840f083c9039a 0x1df4524824900ea 0x1e4c3cb87570f32)))))) (q (q (q (q (q (w 0x2dc06a80230f22 0x57c0b1815902ce 0x8e000807f0c4e 0x78463689bf05c5) (w 0x189c1e48193031a 0xfc004403380aa 0x274c38481210a76 0x434087837d0c8a)) (q (w 0x2e7402b807500f2 0x1e641d08a4916fa 0xcac43288c71052 0x40af80d5041a) (w 0x1bc4069802309fa 0x24bc4ba86f70cd2 0x267403386ef11de 0x1f41f384d90dd6))) (q (q (w 0x5644cb8163012e 0x154243862702ce 0xca004c0b700fe 0x2dc06a80090492) (w 0x8c292807f02be 0x228412481e28013 0x8c292800910aa 0x35405b81670002)) (q (w 0x2d32004c62700fe 0x8e613813500c2 0x5aa00ec01d1149 0xce0f582c5191a) (w 0x60a01ec1ad00bd 0x148417b803d0256 0x13540f58c8f0752 0xbec091403f8066)))) (q (q (q (w 0x2ce436586a9065e 0xc4c46088830552 0xc8c415860b0c1a 0x21c3558c6f024e) (w 0x21ac03a808b0112 0x21ac0914041908a 0x2114191882b0586 0x17e15c8c7e80af)) (q (w 0x10604389ed0081 0x4cc41585e502a6 0x21ac42281570646 0x235c000889505f2) (w 0x220c5fc87d280c3 0xeec4d884b71192 0x58c02288a30eee 0x1efc193816702be))) (q (q (w 0x18402a8a471056 0x165446b8001112a 0x18617a82fb05f2 0x1794153804102e1) (w 0x203c41581e90342 0x326c422813b0646 0x8040308c91061a 0x21ac45b82f505f2)) (q (w 0x48c04580568083 0x4ec191880f1056 0x203a030c86b108a 0x1544158003064e) (w 0x165445b82e900c2 0x22435540618082 0x17c3cd406b8116 0x180406680e311aa))))) (q (q (q (q (w 0x182c460806b02a6 0x20ac30682671106 0x211409d8323101e 0x1040308ab100bf) (w 0x17e02f804080c3 0x45c05f826b156d 0xc9c407803f14aa 0x225402f80551056)) (q (w 0x10403088d70002 0x25dc37840018b2a 0xce45768393044e 0x1ddc44a84a70a2e) (w 0x4bc45181690f7e 0x2440b3815902c6 0xbbc086859500aa 0x17ca01fc00105d6))) (q (q (w 0x203c41586ab00d6 0x211409d83230256 0x405d82ef007e 0x93c5e28170807f) (w 0x3ac0d48c4b11ae 0x2254355806b0012 0x4ac093880f1056 0x211409d8323025e)) (q (w 0xfc0008595116e 0x235c0f5847a8083 0x22545be80091192 0x4bc45187bf0eee) (w 0x59c0ac8163101e 0x10402a882b064e 0x6000810d007e 0x22544f48b7d1191)))) (q (q (w 0x228c086812f029a 0x1ddc0ac87bf02ce 0xc9c407824902c6 0x446780551056) (w 0x220c1fd80de807f 0x12dc44a825b022e 0xeec4ae88d70012 0x1efc1248b53007e)) (w 0x56440788a30f36 0x20ac193816702be 0x10600088cf00aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16241279089),(1,5132048865246848502785161978831019),(4,1024091),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,74962256289213461296103544),(17,72844901867723612891709593),(18,12215246902),(19,1572928),(20,12765664862997775466522),(21,72542670466868099532832912),(22,131953677688944),(24,8892371099301103132841),(25,1135039063265132719),(29,1035928528602734689),(30,127005338452103),(31,133053860241522),(32,133053860429938),(33,299615645609533296217413959697),(34,9298240000218438680622),(35,1089988771796639886),(37,9298217483318605488282),(38,34760011924706101771714630),(40,116009685147786),(41,626472622208523650349258973356),(42,1581239),(43,73147096483182317086556274),(44,14362787926),(49,2292179712603690545416527254003726),(50,9335169526511208628397),(51,199027308847139),(53,1089967326890156146),(55,14564114497),(56,108203325485551235583762519),(57,45338961468627338333454423),(64,1040427732398424206),(66,74961665921321318558793817),(71,8412526041763293757582),(72,1089974476333301930),(73,6936800028314544947350),(74,1139544862452359346),(75,70727916480178482930475036),(78,82215848109282772222312456),(79,1022415533516382378),(81,129204361674907),(82,1053945678844510380),(84,128657558716563),(85,1634865494782337050),(89,73148646149317538956542123),(90,103364428980366),(92,16980000925),(94,1508768004555800593),(101,626471412618535671879473528988),(110,827020117424760866123944001550),(111,3579082729299630284825),(112,125356406595723),(114,1035951622239469670),(119,76170591763467142023053466),(121,1085489020795371696),(122,267427391051787510490409025550),(123,8892357563211104788655),(129,1515673),(130,1117015867454570648),(131,4169450602750334590993),(132,626467785988668796628127727752),(133,1666464917665529957),(138,27203266064684118037315590),(139,1053962723422060682),(140,72846193171336169176514726),(142,8634112177563386011744),(143,67706930236359245284180118),(145,7158183477946310934662),(146,163424407602926079720237907974),(148,12886393007),(150,123709353738286),(152,12618090917005437362198),(153,120408470053003),(154,1026926830597562536),(156,139103321907373),(157,1572911),(158,12765664863547799822362),(159,289697918461280687942646448134),(164,76170997641389553069973646),(167,8855446079355061403737),(180,131956428898385),(182,623996742093032377854448730280),(183,66196141802114400809312278),(184,8412548562510410989710),(185,80273610948643),(188,1378131176279400466),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(196,76171182131329593450250374),(197,873797843311214726),(204,2332724718724998253256490438705158),(205,7505115550092362133623752429551632),(206,76473450479740095230066868),(207,10846928735012546469894),(211,12618662935181008764995),(213,788221754078249094),(216,4868318081494279149040043335278614),(217,34760417753075723381899278),(218,1504264402646474766),(219,136901815599274),(221,8412548558112096051354),(225,8634112154473641828406),(230,128104850071694),(236,1139516820677820584),(246,1058442130840731787),(248,1053937981860438154),(249,9150566911255912357917),(250,1630361895557537869),(253,9335169527057944592557),(254,4612172460519363936285),(260,824254950284640398),(261,129758144512175),(264,4169428084752198066258),(268,1085473624813813926),(276,100953940049995807582715918),(277,42041866003513984292632034447650578575),(286,869294795318304814),(287,430849983790010438696152260654),(289,8670843513588258488474),(293,101717040808090),(295,1058446529491288206),(298,139102986444917),(300,1089991520709369995),(303,113643639274792352479641625),(305,1139543758846927018),(308,1089991520709853323),(310,1089971177462849682),(315,873795096478564507),(319,1085494517749522601),(320,1135041812513849533),(322,15772180655),(323,58657297095320941465881648524662882392),(324,139101174431920),(325,1585333595798208599),(327,106665581338797),(328,8080642294215360282803),(329,15772041355),(332,101717107884186),(337,73450914385097911165862022),(342,1089987120515678387),(343,284755528881373902947058376729),(345,37783396492987540009615416),(347,1121528812326477993),(349,37783396492990286909382681),(350,120960977641619),(351,9335174029561348718773),(355,911230263721087727847162118161),(358,123159598211216),(359,100617059254407),(361,133603616268458),(362,120408805597319),(364,128657558528147),(365,1761465),(367,9150287705671201398812),(368,12617859215),(370,1116994424628682904),(376,71032730654935730143445126),(391,139104060088490),(393,101167352111251),(395,106394770266968805148909648),(398,76471716251570948413669510),(399,9298244509318174343337),(406,1135035763588563019),(408,139104932995265),(413,131954281660528),(418,1860045476083662918),(423,14499591248083033849922),(430,12886392886),(433,121509659238538),(439,309521584070576447957271765017),(440,626470506182456906985476997296),(441,126458200129735),(442,117661167575174),(443,32342381646398030214414350),(444,126458200121478),(447,1053969871657287846),(449,4464621029226963197977),(450,34760196392146288641253398),(451,614084150112145698392319123481),(452,8929210537655118545042),(453,103371643899063401802555474),(454,100616723710103),(455,8486511163792654278743),(456,36574286205931623916429337),(459,626472622208523650351406538924),(469,120960977658003),(472,128656552321162),(476,183624683593798),(477,129204563075226),(479,126941195970631135958482956),(484,9298244509318241452204),(486,819708464468508697),(493,29319845722928921377816598),(495,53332153016342),(526,1089988771796639890),(527,1089990970819895442),(529,127243722573444371188432916),(532,1135041812513841332),(534,34760417753075723381850138),(538,508960090112999494),(559,14698561738),(564,9187505488733838868674),(568,1049465169229701254),(570,125903880405126),(573,139101174382762),(575,1040428282691272873),(577,869298644146520118),(587,1139534415481356435),(607,623989790031632255904053100716),(609,8597218666330316988586),(612,101716571013289),(618,16242229475),(629,194620672491619),(634,1859799),(635,16242262243),(636,103371644061172647422779414),(654,436897547735875598),(656,12617859219),(665,14698496083),(690,581900735574752482063663251626),(705,5132063721132041249219137427275970),(710,124806650757288),(711,1080994218401956012),(716,1630361895557619754),(720,136349844815992),(728,34760196392146838866862102),(731,1914088672081961002),(750,1135026963334570077),(754,873798944500670602),(758,12148097178),(762,1117027414004367540),(763,1135041812513849524),(785,4169432588351825379376),(802,14499438098204019736582),(806,15089733908562725388294),(808,111829881547431942942285874),(810,1544793502637580330),(811,3547439),(813,14499591230488700059682),(816,819734300642893839),(817,3547409),(820,3547417),(822,8043483056850581823504),(824,3547421),(828,9298240006267967234190),(831,487301465229079083184048208329127470645254),(839,118209245298823),(841,3219763),(844,2454431560583041301546289728946210),(845,126034501605920164077453324),(848,1035908187906162790),(852,3547457),(853,1089951383434608754),(854,8670996655217579475082),(859,1116972981198831736),(861,1053922586415644778),(863,15705358563),(867,3481935),(870,2040035),(871,1859767),(872,508960090112966670),(874,4464634540575601393744),(879,3416411),(892,436899746759131150),(895,3383655),(896,864790096179986600),(898,3481959),(902,14698381482),(905,139104597409985),(912,1878069771875745852),(915,1058470169528189067),(916,3383667),(917,3416435),(918,3449203),(922,104581381609640741120475162),(925,1117027414004408500),(926,1026919683100868776),(927,8634040080387332194393),(934,73148646153823890047664332),(935,1080983763846643793),(960,684627416971264024),(977,4464634531228745654297),(982,968369587195297926),(993,4169432588352093814832),(995,900821640501395593),(1000,1139531116543705242),(1003,963869287847886934),(1005,981864992377716826),(1007,1008886590141939808),(1010,1008927827197239452),(1018,1135006073687965820),(1067,3948040131521341153297),(1068,262474119589653374185372729350),(1073,8966144543903720997018),(1109,873798945037435014),(1117,76171477310752275358351477),(1136,196819561537603),(1138,129205234163866),(1140,9298240005718076661856),(1142,12987624852550708895836),(1143,3449209),(1144,118209245323399),(1145,873794546454118534),(1146,9150566928848098377817),(1147,34760196396652087829258262),(1150,4464634536726706651192),(1152,1049400842832846940),(1153,284758551601751306392154980378),(1154,16443154602),(1156,129204361674894),(1157,8855419025868775497821),(1158,1585329197751664657),(1160,1094481374092542086),(1161,626472622282310626644432699544),(1162,8486321986767700803623),(1164,139104596893867),(1166,1139543212648317130),(1168,1053937976423833646),(1169,37783396492990289057349692),(1170,963850593868234838),(1173,3514721),(1174,3514703),(1175,3383643),(1178,1134987379708313724),(1181,16980418780),(1182,3449175),(1183,3383639),(1188,2892119),(1189,3416445),(1192,869296444452053116),(1193,128654538260535),(1196,16980418748),(1198,139101174382746),(1199,14698070158),(1200,10402971738),(1203,11745280139),(1204,12886393006),(1205,1540287703315832914),(1208,1085473625686343855),(1209,1103514961828012178),(1210,3383631),(1213,2842967),(1214,34760011924706101771681818),(1218,9297942725251046023214),(1219,864786795765776518),(1221,139104060408001),(1226,75264044855604722401665196),(1227,1135030266030686301),(1230,3383659),(1232,309521584107469915760302956561),(1233,76171219020309195453202601),(1236,118761685803158),(1237,36574286124867379909812249),(1239,34156139382768386577874961),(1240,120410953081003),(1242,12416622746),(1245,13872496542212319518776),(1250,8929070910122409279634),(1255,14765744338),(1256,13872496542762679066649),(1258,537330963343554408828233695367),(1260,129207784136843),(1265,13872496541113814548536),(1267,76473745659151227567866031),(1268,129204428857486),(1269,247615514018863101733507317766),(1275,3579078226249221644314),(1277,3481963),(1280,96218677321870),(1285,129204361699470),(1287,14698299562),(1289,806240001146904720),(1291,139104597278913),(1293,105564794454040),(1302,34760565385583354886971479),(1304,1116998273120706712),(1307,3122240455364105195389349438561857214248787978),(1309,106114483306650),(1313,783707158931955850),(1314,1139544861244612796),(1316,3948040130967424344078),(1319,1062978719844090060),(1320,14698381490),(1322,1089971177127100555),(1324,129207247495343),(1325,3579064714900986707990),(1326,824254399454986286),(1330,3579082731499056414746),(1331,35063091961364546388115530),(1332,7158124910807975280774),(1335,436897547735875654),(1336,73148646149317537614151818),(1339,72846340947976033335263408),(1340,12618009843415447429145),(1342,7158129430352400441490),(1343,15906463915),(1344,72846045570359781437407376),(1347,3514711),(1348,14765744330),(1351,9335169527061367455956),(1352,12617728051),(1355,131953610571888),(1358,981902926401323098),(1362,1085463728604979342),(1363,8929093426470473384082),(1364,73148646149317537614151823),(1367,136355885252787),(1368,139101174317210),(1369,76473561110659443088392348),(1370,1089975025887764626),(1371,1089971176791556242),(1375,129205569691802),(1378,9334903783343110029358),(1379,132504104665261),(1380,106394770402113081545195617),(1382,139104932823221),(1383,1089974476131958954),(1385,6715398552734161813527),(1387,12618090917005437370455),(1390,436897547064320014),(1397,9298244509318174482601),(1398,1585329197751697425),(1399,1589832798117167152),(1401,14020088512500852293692),(1405,1085497268072095913),(1409,106394770402078996147478615),(1414,626472622208523650349258932396),(1416,4169432588351825117201),(1417,12618090910408166268950),(1418,12618090910408166268998),(1419,100067236249616),(1425,9335151511563211866289),(1427,4169450602750334599185),(1428,120410684416142),(1429,100615448510550),(1430,963870386017198219),(1433,3800466176732373319702),(1435,129207784546474),(1436,1504258906229702670),(1437,569517102982069618609310728327),(1438,1657386792259026961),(1440,1585335794821431325),(1443,1089970077414260850),(1446,8412526042313250930856),(1449,11812593803),(1454,873801693615481002),(1456,133055739748507),(1458,96218878525582),(1459,9335169527061367193780),(1464,103915594293383),(1465,119858982666330),(1466,103366375194771),(1470,3948040130967424417809),(1472,436899746356011022),(1474,824239005419749478),(1476,120410080772243),(1482,1139543212648366256),(1487,1504261105521393678),(1489,96217066496016),(1492,67707889381477186628796509),(1493,9335151511563211866284),(1494,123157517549664),(1497,76473561182700541968744619),(1500,1058470171877171338),(1502,864791196094267560),(1503,129207784521903),(1507,76171219011297048329027750),(1510,3247018815225808371782),(1511,623997044324487282614945054891),(1512,139104932954293),(1513,1139547607875846313),(1516,1139544862318485692),(1518,783709904019308590),(1519,83568655515672),(1520,9150404799260976144438),(1522,74959009283906837427200087),(1523,891813343278465159),(1526,1008923974476701785),(1528,1117015867252736089),(1531,8634085150470546735193),(1535,9298280541963685331113),(1536,801736952147820687),(1539,7121262966551994310710),(1541,15235178663),(1543,34760196392146838866862106),(1547,74960522106096258035064984),(1555,16175112368),(1556,1135033558256771143),(1559,1585399019894218840),(1566,100616991866926),(1567,7158160955548516860042),(1573,828762948696924295),(1574,1116991675178483832),(1575,1089950282312065105),(1576,846818694760842776950768074774),(1577,846824135148410040490903928854),(1581,8412584596255299461288),(1583,1139543212648267969),(1585,9150548926543679635502),(1589,1026921332368310440),(1595,9150404784419448447030),(1597,1121502422705234089),(1600,1058452577677869231),(1607,1058472918978519209),(1608,139100369076378),(1610,810742502202212376),(1611,1053941280395296874),(1613,1026919682631098536),(1614,792729753094529159),(1616,100953939833753197487767566),(1617,1878060425422651434),(1618,810742502202146832),(1619,1035926881885814886),(1621,132502896590993),(1627,1085473625216540847),(1628,9335137998015349260457),(1631,1139547611231649980),(1636,139104060121269),(1638,12215238809),(1642,9298023803246062305434),(1643,12281905238),(1644,9298226471827102138524),(1645,131951059804241),(1646,170161290366662387679810123562814340833297),(1650,1139533863711998048),(1654,123158188638304),(1655,846824135369770947384649113646),(1659,206716307021912),(1666,1080962878159519856),(1667,9298244509318241558704),(1668,1139543762806513837),(1671,1026919682966642856),(1674,1139543209829400749),(1677,1080963428250927248),(1678,8855504605810728960144),(1679,981883686357368922),(1680,1080990361923018823),(1681,12987624804171660402780),(1685,9298275991627162722397),(1687,9298122867041077305433),(1696,1504255606821888014),(1698,7895909108658951888924),(1700,1116971880478531599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872411 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26d410b89a3168d 0xbe41898b290402 0x2944099811714e2 0x183446b8009112a) (w 0x233c42283231056 0x4ec40783bb0002 0xe84651405f8082 0xaf459c88950d86)) (q (w 0x29dc08483d90ada 0x75445185af0b56 0xa9c1bc803b03ae 0x1d4045806b11aa) (w 0x54c30082450342 0xc540ed85e5168e 0x324417a82f901c2 0x232430588c100be))) (q (q (w 0x220c43588b70776 0x2114191882b0c1a 0x4ec4078001119e 0x1284055405f8082) (w 0x18f42b6855700c3 0xbb413e8cc90742 0x8940b888c903b6 0x6a462588d7049e)) (q (w 0x1ac3558009187e 0x4bc0958127112a 0x203c415805f021a 0x104422813b0646) (w 0x462020c86b116e 0xc8c407882b0352 0xbbc35588450276 0x22dc0958127007e)))) (q (q (q (w 0xfe0208001119e 0x3dc02b82e90441 0x154133826100d6 0x233c01f8041116e) (w 0x35c59940578002 0xc44418bf11182 0x13dc5a382db132a 0xba40f581e112e2)) (q (w 0x10465b8249116e 0x228c627815f0f36 0xc8c422816302ce 0x446780571056) (w 0x22541cc845e80bf 0x1d400484b71702 0x17c558822111ae 0xab445187bf0eee))) (q (q (w 0x32dc0b3815902c6 0x20ac19188450492 0x10400088cf00ae 0x1544154001807e) (w 0x440783270276 0xe6425086f88003 0x2a0201fc49f0932 0x2412020c223154a)) (q (w 0x14f45e7405783d6 0x1ae05e81b480bf 0x1e63cf80090f1d 0x2f7c19181670f0d) (w 0x1814000407d886e 0x341c60b83c880ff 0x1e0a050c0550492 0x180c00040a7864e))))) (q (q (q (q (w 0x2b62fd80008157 0x2be38d86eb058d 0xb8c58686090061 0x1e3a018c4f703f6) (w 0x29443be80b796fa 0x9e417a810d02b2 0x1e4418687971646 0x2bbc57640bd80fa)) (q (w 0xc3c50b856d0942 0xfbc05e81eb00ae 0x1e64113807d0f22 0x9040ec82470eae) (w 0x1e3a05ec2490476 0x1bac097892f027a 0x4343ab800115da 0x3040b387908183))) (q (q (w 0x239402b8a170942 0x7643cc8247061a 0x1e34124823b0482 0x2c4c3c740c1817a) (w 0x23f449f828d14a2 0x1e445f883ef015e 0x174413c879d02ce 0x1e340608b23057e)) (q (w 0x1e640ec8757017a 0x924120823b048e 0x1e14000830d044e 0x294405b40af80aa) (w 0x1e2c64087970eae 0x183a05bc77d021a 0x2dc3c8807d06e2 0x9f450b814502c6)))) (q (q (q (w 0x14c3c989b504ea 0x320402a89e703f6 0xc3405783390f16 0xc416d860e80a7) (w 0xce464089e700a6 0xc3402a878b015e 0x22c488895c80a7 0x17ac04a407d829a)) (q (w 0x6ec0e582ef03b2 0x88a057c30d12b2 0x2d740f480af00fa 0x1f61868339051e) (w 0xbcc26482d30e79 0xdac1f383da816f 0x2e8c22f88551752 0x180c42f816702b2))) (q (q (w 0x35c05b80af0446 0x189c4a8878b17ca 0x44186833912b2 0x20641a3801b002e) (w 0xd242fd805500b2 0x57c172401780fa 0xce42fd801700aa 0x17ac5d94017861a)) (q (w 0x90411d81d905a6 0x5e18680170492 0x23944ec8363177d 0x7b2057ca17061a) (w 0xbcc472805b1816 0x28a02dc30d03d6 0x135402d8181035a 0xbcc2908285015e)))))) (q (q (q (q (q (w 0xc345d588e503d6 0x222202dc249002e 0x35c1b28a5b12fa 0x1240128a690072) (w 0x2fc426687e506a6 0x4bc0a5812700a6 0x4250814502be 0x43402a8059002e)) (q (w 0x22244d788a08147 0x35c52d889f0eda 0x29a401c802506ca 0x49c0298bf10092) (w 0x5c0af812f0296 0x163c1ab805500b2 0x28c4c583970ada 0x91c113801702d2))) (q (q (w 0x7a40ed85ef0be2 0xbd44828215042e 0x15c124830d04f2 0x59c12081d900b6) (w 0xd540978ab280af 0x88c0d68a6880b7 0x59c02d814d024e 0x26d413e8a17028a)) (q (w 0x189c4a881e90062 0x1544f3809103d6 0xc3400b80570672 0x15402b89e70c1e) (w 0x7841314031802e 0x5e02a80170062 0xce40c9861d16cd 0x2464101830d03fe)))) (q (q (q (w 0x1fda018c05504c6 0x1d8440f881d10ae 0x179c60b4057904e 0xc3402a891903fe) (w 0x32fc68e8c1680b7 0x63418680551316 0x5c02a8ccc8147 0x15c5be8952816f)) (q (w 0x2eb458b8b73012e 0x1c3426683c30ad2 0x12840a285e90b8e 0x93410380a30c76) (w 0x5c02a82891a2a 0xbcc51d810d02ce 0xc3401880b700b6 0x15c2fd82e280af))) (q (q (w 0x64c0c68031016e 0x2c4064403180aa 0xb4414140578866 0x74c215862480b7) (w 0x7645598bd3039e 0x294402b805b02ce 0x15e186815905ea 0x59c312845f0195)) (q (w 0x2f4c0e781d30abe 0x1540ec8acf055a 0xc345d5871302b2 0x58c68e405b8662) (w 0x16c0c782750512 0x15e198871300ae 0x16e4b982ef1425 0x17f41a98b3b02fd))))) (q (q (q (q (w 0x5340a584cd0fca 0x2945288293024e 0x59c0b1805b05ea 0x2b3c5e981c903a2) (w 0x15c2f7843103b2 0x5c186805502b2 0x200a02bc5fb0062 0x154400823d047e)) (q (w 0x41c1e68784812f 0x2eb454b8b17064e 0x59c52880970147 0x15b4000833100b2) (w 0xbd40ec8bd304a2 0x2b344c580170062 0xc342fd805500ae 0x2b3c5e9825100b6))) (q (q (w 0x15c50b8acd03b2 0x5c18680550bf6 0x346c14440578062 0xc3402a8acf0122) (w 0x17ac132809480b7 0x1e6406b88288123 0x20241938824812b 0x1ec5698b328163)) (q (w 0xdac58b8add07ce 0x1545d680b102c6 0x15c05ecbf1016f 0x15400b805902ce) (w 0x32625082548183 0x29458682791755 0x4bc5c483888197 0x31c2ea8422819f)))) (q (q (q (w 0xd9c068843913d6 0x2074253838506da 0x1f2402c8001019e 0xe6426d86ef1042) (w 0x25d41ea882d0c06 0x25d46a084db0dd6 0x207c1f384db0dd6 0xc340ac81670f4e)) (q (w 0x15c02c8be10182 0x1543fb807b0f0a 0x58c02a8761002e 0x3561b2837e81a7) (w 0x1ec41c880c911ed 0x16c45b940c98f82 0x3260ac80550192 0x3243be85b10f1d))) (q (q (w 0x5c02c8bad02b2 0x15c5f880d300aa 0x1c4a064c0910002 0x33c13c80b30abe) (w 0x2440648a510e1a 0x2460188017061a 0x72c5d680d514b5 0x150465c833907b2)) (q (w 0x2440ec825304fe 0xc400b830d00b2 0x15c5f880c100aa 0x24406b80a68123) (w 0x34c02a801700b2 0x19b426b409182ce 0x35c62940a7921a 0x29c48540c98f22))))))) (q (q (q (q (q (q (w 0x2a1c49580c909ae 0xbd4193809681ab 0x242c0d84097861a 0x216207bc8a1012a) (w 0x3643bf877d0222 0x29e453285bf01b6 0x2dcc2038b13034e 0x3660008bf100b2)) (q (w 0x101c3c789d1112d 0x128450b85d10b7a 0x29c375893f01b2 0x32c2a780c10a16) (w 0x1d0418680170062 0x34c0b180d50e5e 0x15c5f8800101ee 0x15402c809102ce))) (q (q (w 0x56404b825d175a 0x34c02a801700b2 0x18ea04bc00102ce 0x33c3e8855f155e) (w 0x16c04b812f14a2 0xc400b830d0196 0x180c048816300ae 0x17144b940318182)) (q (w 0x333401840578176 0x6da00bc055002e 0x1262018c1930612 0x3424052405b897a) (w 0x2963048016812f 0x29e45382af1131 0x2ee02a8c070cc1 0x3062f688b901c1)))) (q (q (q (w 0x22c5b88a011899 0x17b417b80c11222 0x2ad2060c86f05f2 0xbdc00680c1059e) (w 0x32c29086b68197 0x45c2b6820a81a7 0x1bb444b894b0c62 0x34ac46c8d230012)) (q (w 0xc2c186815f114a 0xc8c013816302ce 0x2fc41680d305f6 0x30426a86b704ce) (w 0x17b407040c18196 0x30617c88b90182 0x17b417b83151899 0x3134102809e8197))) (q (q (w 0x7ac2f682f905ee 0xc8c305882c813f 0x30404f8c8f108e 0x32c626804b03d6) (w 0x20b2025c1eb0bda 0x211c43782430646 0x12c06081a5191e 0x22c2d0404b83d6)) (q (w 0x37a025c04b013f 0x105444280171a56 0x292444b811707f6 0x57c45287c10f3a) (w 0x154416816702b2 0x72065c8cb00ea 0x7666a8bc702b6 0x225c49683a107ad))))) (q (q (q (q (w 0x29fc2aa84970e2a 0x47c084822b0ada 0x75c0ea801d063a 0x86c5ba827b1936) (w 0x13a41b581db042e 0x446180c106f2 0x40c303860b1462 0x183418980e7110a)) (q (w 0x211c191882d04ce 0x27c35b87790196 0x1d40458089010e 0x12c465886f1172) (w 0x45c05f8a0e803b 0x15bc39086c28097 0x1814567409f973e 0x30600b80551a1e))) (q (q (w 0x1dd41c185ff1a91 0x1ec3ab87710eda 0x30412980170c12 0x2ec0b1815f02ce) (w 0x205dc30d12b2 0x173c00040c18c0e 0x34e2d985f48197 0x206ac5b30bed)) (q (w 0x16cc27b40d99222 0x3e62d9826c81b7 0x107207dc5b3083d 0x105c00041018b66) (w 0x4462d9860e821f 0x1cea089c5b309a9 0x16cc54741198b66 0x4ce2d9874c8243)))) (q (q (q (w 0x2a9a09bc5b30b05 0x16cc52a413d8b66 0x5162d982808287 0x27120a3c5b316c1) (w 0x16cc45d41578b66 0x5de2d98b6682d7 0xa1a0bdc5b319dd 0x16cc12c41858b66)) (q (w 0x64e2d98268830f 0x2ca0d0c8630001 0x16cc53840b38b66 0x6be2d98ace834f) (w 0x10a2023c5b3008d 0x16cc00141b18b66 0x6d62d98ab68007 0x2085c5b30215))) (q (q (w 0x16cc15641b78546 0x14e2d980528373 0x33a000c07d0001 0x16cc064407d8b66) (w 0x25e2d980968193 0x47a067c5b31551 0x2e417a8ce50592 0x39c02a8267024e)) (q (w 0x2e604580890fbe 0x47e4448009114d 0x1e3c44783871125 0x1bac497848b103a) (w 0xc8c01341bd91da 0x71e0f988a48383 0x112a0e4c60d0251 0x9f450b814701e6)))))) (q (q (q (q (q (w 0x5b40008b4d0512 0x6b43478249184e 0xdc14785ff0346 0x60e4801101da) (w 0x29f417682db0671 0x7243478011001a 0x1cd400481848023 0x1bac225892f089a)) (q (w 0x47c0de8ac907f6 0x15c03f8913132e 0x4419a821505e6 0x6b401b85ff0002) (w 0x4bc0b1860d021a 0x7240b3815f0d1e 0x3ea000c8f101da 0xe4225804906b2))) (q (q (w 0x23d40c24011801a 0x1bac49787350012 0xde4cb811f1592 0x1bac44b83451195) (w 0x10a01cc4d91356 0x227c3b688a5023a 0x10e444889d1142 0xb7a01cc1690072)) (q (w 0x23bc61789d1038e 0x167c392871f1256 0x18fc2b680431216 0x14c2e880390942) (w 0x441b280371226 0x17fc012807f13aa 0x89c12081690c12 0x894111804105da)))) (q (q (q (w 0x4bc08688f10002 0x57c0b3860d0d1e 0x22c07681c902c6 0x19e402b80ae8003) (w 0xcd412482f309ea 0x72400081eb13d2 0x6347808b0c1a 0x60c124847b0065)) (q (w 0x49c0958a7d0302 0x6da008c28503d6 0x16340708c8f0226 0x17b4142828f0a06) (w 0x134201cc1eb0022 0x2ee42d783ab059a 0x18240b3817d08e2 0x924655821901c2))) (q (q (w 0x82c59b80330a0e 0x4455885ed0072 0x40f5828502b2 0x12144d4401180aa) (w 0x2e043bd404186aa 0x1bb44a58631065a 0xcb41e940439592 0x252c2d68af307b2)) (q (w 0x1bac376856d12ea 0x1fc08f8ac90086 0x7403a89b1132e 0x2bac5ff81cd0986) (w 0x15417d8c5b1a0e 0x59c0ac8249184e 0x10e008815f02c6 0x282024c18d1345))))) (q (q (q (q (w 0x14e008815f0bfe 0x14f44ca81e10985 0x15e1248c2700aa 0x14c02b89b505c5) (w 0x57c02189710092 0x10e124801100aa 0xb34029c0d31565 0x326c0b381d70b5e)) (q (w 0x1944da81631362 0xcc4558830d0512 0x10c03f860902b2 0x1fa021c249184e) (w 0xc344ac895d0006 0x20ba001c0431562 0x12a02bc81d0012 0x1544d8813d0286))) (q (q (w 0xdbc06e40658022 0x24d2057c075003a 0x50c0748a9d0012 0x1bac4ba80af02a6) (w 0x47c02b80791592 0x40b48065132e 0xc021801100aa 0x1fc0af816302b2)) (q (w 0x14a001c5ff02ce 0x326c1aa816718f6 0x1540d781e102fe 0x102008c30d08ea) (w 0xd440b3815f0296 0x24d4008818b0bfe 0x4bc08d89610012 0xc09380010256)))) (q (q (q (w 0xe0e0800180fe 0xe001860d0049 0x2a1c4958ac918a1 0x24400401197e2) (w 0x252458a40419026 0x10e25384530516 0xf9c03d8443007d 0x1fdc4b481630ec2)) (q (w 0x12143f28003025e 0x14e26f881f0856 0x14e02980031999 0x76c30489150425) (w 0x20a40b4862307aa 0x58c11380bb035e 0x25a4144830d0662 0x2f4400182db0fee))) (q (q (w 0x206441184690796 0x1bac4ba86f70cae 0x128426f881f09ae 0x1bc40a4065889a) (w 0x194057c01700df 0x20a4083876080cb 0x262c19881630ada 0x207c00187f712d2)) (q (w 0x113403280af08de 0x11c0c98a4280cb 0xfc1cc84250202 0xf9c03d84b71702) (w 0x58c0b38761103e 0x9409787f712d2 0x19402b882f0bfe 0x59c08240478f4e)))))))) (q (q (q (q (q (q (q (w 0x1960128ccd12d2 0xa2462f8d1b0231 0x207402b8ca1142e 0x25d41e983991512) (w 0xf9c03d84db0dd6 0x58c0b38761103e 0x11343fb896905b6 0x11c03280530006)) (q (w 0x14e2e88618808f 0x5a032c2730249 0x56403740af8002 0x174c4d04047808e) (w 0x24ac58180c880df 0xc9c02b40bb950e 0x3762e987a28193 0x25a2070c5251679))) (q (q (w 0x2d2074c0170c16 0x3b609385210436 0x1aea079c60b0251 0x258401480fb8742) (w 0x3ca082c10d024e 0x2cb2074c0e9002e 0x622083c96702be 0xa1448480ed007a)) (q (w 0x4bc01b403d83d6 0x3840cd4037821a 0x9741bf87250e5e 0xbd401a80bb01ee) (w 0x2fc401b8153034e 0xf402c85fd004a 0x6b40068055020e 0x54c05a80f0806b)))) (q (q (q (w 0xf401a85fd006e 0xcd40b3815902be 0x3a411382470492 0x3c201ac055020e) (w 0x88c0d6808101da 0x325201bc15f00aa 0x336c2ee8d1f055e 0xc2c183848302c6)) (q (w 0x3c416c8037023e 0x2040d2815f02ce 0x15402c8223035a 0x23dc44b403793d2) (w 0xaa43a0811f0c36 0xb644b88011132e 0xf2407881350a4a 0x5640b18bf1184e))) (q (q (w 0xdc02f802302ce 0x6940d68081019a 0xd411189e90442 0x4602a805901d2) (w 0x239418f89b51699 0x9246138971029a 0x316c6478aea8047 0x8e1248c270046)) (q (w 0x265c49180a700f1 0x1df201ac059023e 0x1dfc3cf875719ba 0x29e467b833d012a) (w 0x24fc47783d5087a 0x2c0c37586ef12ea 0x3743c8403780b2 0x45c1fd8037114e))))) (q (q (q (q (w 0x59c0b48bf1006a 0x940af805500b2 0x323c23f801d05da 0x1d402a81070bfa) (w 0x9618582fb010e 0x86c04f804b1119 0x49c64b837f02d6 0xcc1f483750bfa)) (q (w 0x34141ad850508ea 0x2d342c687f5194a 0x1d402a8107004a 0xbec01180870116) (w 0x44012c335060e 0xe406d403581d2 0xdfc1b286d0806f 0x45c0eb811f01ee))) (q (q (w 0x26d40ab80bf05c6 0x57c0a68bed05ea 0x85c19c815902ce 0x17f4170801d0436) (w 0x8c01a80370066 0x16400880750116 0x460748055020e 0xa14640402381e6)) (q (w 0xde0088128806b 0x2cc054860b0369 0x3a40118041025e 0x18a454885ba807b) (w 0x50434d84eb05f6 0x193408a806d0dfa 0xdb41e980770332 0x102c33889750e52)))) (q (q (q (w 0x1bac3768a5b0732 0xf9c0b780df0dee 0x11541ef84b71682 0x200c3d2875f01ae) (w 0x59c0ac81630f06 0x182c4b487f7199a 0x121c097803d0a9e 0x1fec3e288051026)) (q (w 0x3a401187ff0082 0x59c0e0403d8a16 0x12f449d405f9046 0x1de300805e80db) (w 0xb5409984bf0245 0x30430687010416 0x17c446812f00aa 0x140c0cb87f50012))) (q (q (w 0xd841af81950322 0x299a040c85b0a0e 0x13a41d0804d0c26 0x22bc1b58a2d080e) (w 0x18345278ca70fae 0x65c02f80c10c16 0xd7c0ca81910a06 0x128403b88b90a0e)) (q (w 0x204036888d1276 0x41c1d88a88809b 0x1344446820b0006 0xc9c0ac8009100e) (w 0x1540ec88230fea 0x6540c88503032e 0x134283836106be 0x2234042807280bf)))))) (q (q (q (q (q (w 0x22bc01d80eb05aa 0x82c65388b90fae 0x30430586010c1a 0x226c02f8bbd0e02) (w 0x6442818197009a 0x842026c507032a 0x3c3d6405f88aa 0x1b60268019002a)) (q (w 0x6203bc04d0ac9 0x13400a4019809a 0x3e026800e802b 0x1ab2040c04d026d) (w 0x13453b4085809a 0x27e0268c6a812b 0x5c2053c04d18b5 0x1340d040a9809a))) (q (q (w 0x23e026808e8177 0x42206dc04d1329 0x1340dd40dd809a 0x3a6026819c81c3) (w 0x522076c04d0269 0x1440a9404d809a 0x1465a9811f022e 0xcd410a870d023d)) (q (w 0x144097811e81e3 0x2d40d3405181e2 0x7a408f812f0176 0x88c1128241066a) (w 0x18a028c00100a2 0x784008889d023a 0x45c025810f03b6 0x23a40008059023e)))) (q (q (q (w 0x1db402a889f1142 0x1f7c0a6807502c6 0x18e02880890116 0x29440888bff014d) (w 0xa3c08780bf0022 0x240008889022e 0x5343ef80630492 0x229c02880890116)) (q (w 0x6057805510aa 0x37a008c04902d9 0x21c43c487ab096e 0x57c0ac88531096) (w 0xd040b38003015e 0xc9c3fd40518382 0x30440b405180a2 0x15409d406380a2))) (q (q (w 0x21b2053c051102e 0x14440b84530c02 0x7ac2ac88608177 0x1d944fd8cab03b6) (w 0x10d41f386d710ca 0x212c05d8bcd0876 0xcf419287fb0c1a 0x20c41a08343067e)) (q (w 0x214c028881700aa 0x29e05387fa8177 0x5e205dc1610175 0x67c2eb867d0d26) (w 0x23842dc85bf037e 0x1b4c382872b0a32 0x1e2422c843b0dae 0x2174306884b0176))))) (q (q (q (q (w 0x1c0028343067a 0x83402888170682 0x182c031886d014e 0x205c3008051102e) (w 0x20c0a9400580a2 0x2d942f6808e800f 0xcea028c1eb1416 0xbe2016c055005a)) (q (w 0x3b464e827701b2 0x2d4c01a828503d6 0x1dc06a862480c7 0xa140f582cd0d9a) (w 0x2ffc2a282b700c6 0x59c0b180af0492 0xf40884077831e 0x634001820d00aa))) (q (q (w 0x17441fd80ca8107 0x24fc47786150716 0x1bac37782e9003a 0x149426181cd0d7e) (w 0x4050831f1606 0x1dc5f8808300c6 0x2bc0af824912e2 0x1640ac816702c6)) (q (w 0x122031c0550006 0x9240318333006a 0xdc0554049815e 0xd400182e50022) (w 0x36c0f080308023 0x12407689710022 0x154124815f015e 0xc606480408023)))) (q (q (q (w 0x244018812f0495 0x1540088ccd05b6 0x2b405580bc806b 0x1640088167199a) (w 0xe6403e403780aa 0xc9c03d84831a82 0x444375803d12ea 0x58c58b81591606)) (q (w 0xd45638167175a 0x15402c80110062 0xc9c3c24049806e 0x122031cccd0f06) (w 0x16422a80b70bfa 0x18c0b38bad199a 0x1b52024c0550022 0x20bc63b8add0a22))) (q (q (w 0xc9c03d8213105a 0xf9c26d86f70cae 0x204c037881080ef 0x89c03b87f70f4a) (w 0xc1c2f6833903b6 0x17fc30480b100da 0x58c58b815900fe 0xd45638167175a)) (q (w 0x44018812f00c6 0x20b2036c04900aa 0xc9c408406f864e 0x1b423185ff079a) (w 0x18c0b38bad0092 0xfa024c0550022 0x20742df812f07f6 0x25c0e18ca104ba))))))) (q (q (q (q (q (q (w 0x1bac48e89750e52 0xf3428e84db0732 0x2c5c1f3832700f6 0x18c0b38bad02c6) (w 0x13d4052807f061a 0x1540088ccd0122 0xe84386880080db 0x13a42aa855303b6)) (q (w 0x2f64389880b0ada 0x23f437585d1133a 0x8f440882b509b6 0x294058806d0fee) (w 0x58c58b83e700fe 0xc340318167175a 0x4466680910662 0x2042024c04900aa))) (q (q (w 0x1b63d288130576 0x20b441782bb0f4d 0xda036c06d064e 0xe6428e403780fe) (w 0xf42bf807b01de 0x115405b8aeb15f6 0xf9c0ac8ccd00b2 0x59c5d68163162e)) (q (w 0xc40978063158e 0xd402482530512 0x1de01b80550022 0xdc03b85ff00d9) (w 0x94c19c828905f6 0x2eb401a80630092 0x154008816702b2 0x189415d882c8023)))) (q (q (q (w 0x1f0c528852505f6 0xfc25b81b10372 0x8b4023882f0f4e 0x114097832700f6) (w 0x5a40ac8063152e 0x2eb40b18b170022 0x2d201ac05502ce 0xa4407c803f00ea)) (q (w 0xb6c01a830d12ba 0x440b18169025e 0xde02a8167175a 0xdc015c3070055) (w 0xc00882db02c6 0x11e0018030806f 0x15b459380a30479 0x2eb41138d1b02ee))) (q (q (w 0x58c0b38289162e 0x4454b8ccd05b6 0xdc02385ff061a 0x5c01bc00300aa) (w 0x2fdc10888bc808f 0x7f410887b88093 0x189425b890080db 0x15bc036844d1a8a)) (q (w 0x348456e40498092 0x842036c775029e 0x1b402488c51a5e 0xbec19981450222) (w 0x78403a802314a2 0x10440258b29017e 0x408b81a707f6 0x58c02380590022))))) (q (q (q (q (w 0x4bc0ac816702be 0x12601b8055020e 0x2afc02880250225 0x44024803311ca) (w 0x9601b812f008e 0x94125802b0069 0x58c0238011025e 0x17f4447402580aa)) (q (w 0xe1418b81851666 0x47c2ee80d708aa 0x5a4012805700f2 0x58c0af816702b2) (w 0x15401b8059008e 0xae05580258022 0x177406b845507b5 0x45a01ac05700f2))) (q (q (w 0x223c1fd812f020e 0x1e5400484b701be 0xdac61488250f72 0x164057815902be) (w 0xde01580550006 0x11e26d89490715 0xfec02380ad17e1 0xd40978107022e)) (q (w 0x5640af8025006e 0x440b38169015e 0x154001805902c6 0x22c01c40038056) (w 0xce0578033009a 0xac01980030001 0x2042000c01102ce 0x118c588400380de)))) (q (q (q (w 0x89c05680030a4e 0x9400b82db0512 0x2c5c0318011152e 0x2c40b38bad02c6) (w 0x17a001c0550002 0x1fc01f805907f6 0xc4097804500f6 0x2a5c01280b10006)) (q (w 0x440b48b1700c6 0x1540b38bad02c6 0xaca000c02b0002 0x61c4af40038942) (w 0x1b5c2db88008023 0x76c0f280b3002f 0x1ffc066838d087e 0x409d880b0256))) (q (q (w 0x440398800804b 0xdac40584e9004a 0x1c9c000813b0ffe 0xec401816117ba) (w 0x18340e0800b0256 0x204430581131012 0x409d80c10c02 0x158c02d8cd88017)) (q (w 0x4600080850e1a 0x273c40989850005 0x4013813b148a 0x6cc1f4802c8007) (w 0xc020880101d2 0x34c080801105d2 0x200c130812d02b6 0x1d40178add054e)))))) (q (q (q (q (q (w 0xdac00381530ebe 0x44c404860d0ffe 0x2c4c38a5d0c16 0x286c15c81c117ba) (w 0x3043008811004e 0x18f2001c0010276 0x24fc250873700a6 0x2140bd897d05da)) (q (w 0x43409780411002 0x286c5ee82b90006 0x1ffc1b580270382 0x204430588090c1a) (w 0x409d80c10c02 0x58440140038016 0x4ec40087a50086 0x33b2003c1550002))) (q (q (w 0x58403a8c6315ba 0x5743af800712be 0x1ffc1b581c10006 0x204430588090c1a) (w 0x4ec52e80c10c02 0x257a001c0010016 0x1ca003c12f019e 0x202c003880118c6)) (q (w 0x18040058a5d0006 0x18343ff81c10182 0x182c000813b1012 0xec0b288028007) (w 0x18040a98811011a 0x3400980e7024e 0x182c000813b0006 0x1c03987da8007)))) (q (q (q (w 0x5841788be50d76 0x249436780c1029a 0xec3ef86a10c1a 0x259c3058601003a) (w 0x1e001808b0626 0xc11282ef054d 0x1c104800702a6 0x13a432a40078006)) (q (w 0x69c35d885109f2 0x23cc59586a117ca 0xeec1c681db03d2 0xc189860d0c16) (w 0x30407180eb019a 0x2e00382a50c02 0x2f9452c80fb0859 0x4bc4b08b2b0d42))) (q (q (w 0x1804005810d0256 0x1c07580e30182 0xe30580030626 0x304098897b0209) (w 0xa6c0a889611212 0x4ac00180cd01d6 0x13c0688064800f 0x110432885b90042)) (q (w 0x24f439683d70b32 0x1b8c37086c713f6 0x41420383a109d2 0x25840b987810d76) (w 0x4093812b0382 0x4fa005c00506d6 0x19441eb85b9009e 0x7041d084e90b32))))) (q (q (q (q (w 0x14203836b0002 0x1cfc30088ca801b 0x46001810305b6 0x1b1c4fd872d0019) (w 0xa40ba86e30dc2 0x101c1b583a11206 0xdcc3e38be6801b 0x27ac44f837b02ca)) (q (w 0x25f42168c0f0956 0x1e5c3dd801101a2 0xb6c00688ad0fd6 0x7c1b5811b021a) (w 0x142c0898bb90016 0xc081812f0256 0x1dcc0b2889e801b 0x1eec0088a37094e))) (q (q (w 0xe6c1d083a30f2e 0x19c247848b0216 0x19a44fd86df0e56 0x4c436d86d70da6) (w 0xb6c1548407001a 0x44c5dc811b021a 0x40c097812b0a16 0xefa006c0050006)) (q (w 0xe941dc81f50aea 0x19141a7865b00d2 0x30c1c0819f0cfa 0x144c0e280c5018e) (w 0x27ec07f80fd0a32 0x24f433486c70e0a 0x70427c86db0dae 0xdac28580010276)))) (q (q (q (w 0x225a008c00509d2 0x40c3c784590c02 0x88a009c12f0006 0x860d4808b044e) (w 0x26ec1e8839d0d31 0x1c54477892d0c36 0x225c2b685550e22 0x24c3008cc903b6)) (q (w 0xc154809f001e 0x3e00284e90fb2 0x4e4007818f0151 0xbf418082ff1132) (w 0x9c010832f05f6 0x6a404580030552 0x19fa007c8910002 0x29bc37583a50dfe))) (q (q (w 0x704007888909b6 0x1f6400f80010276 0x3e002889109d2 0xf9c3a78aa50ed5) (w 0x186c4dd8698804b 0x15b42aa871111de 0x180466481db112e 0xbfc44c80a9044a)) (q (w 0xf7419782fd0602 0x22240b2876b0042 0xaa4013800f004a 0x40d4808b0006) (w 0x1444884e90fb2 0xf5c0278558801f 0x67c33e8645074a 0x267428c8513037e))))))))) (q (q (q (q (q (q (w 0x3c35189750dfe 0x13a4009801101a2 0x222c3d8878f1122 0x2c00f800d0fb2) (w 0x4ec0e081131772 0x4ac00181030552 0x142c000811b025e 0x304002800706d6)) (q (w 0xdec3008080800f 0x1d7c51b80d113d6 0x1b6c096866902ca 0x12bc25583a31006) (w 0x25f42168c0f15ae 0x20143fe836b0552 0x286c00f813b0f8a 0x1400080030206))) (q (q (w 0x4ec22c8c3c800b 0x400181031436 0x10b400289208017 0x20043d280c10016) (w 0x4ec00389870082 0x49c097812b021a 0x33b2002c0010236 0xf40058139181e)) (q (w 0x202402088010f4a 0x43400182db0276 0x14000811b025e 0xe844fb889c800f) (w 0x22f444787b901ca 0x3ac045824f0c16 0x408d812f021a 0x49c0958b848017)))) (q (q (q (w 0x182c072838e801b 0x1c00680eb0016 0x1400181030002 0x1842cc40058182) (w 0xc4413e81db0c7a 0x21f427480a9044a 0x182c060888710fe 0x22c0d48009049e)) (q (w 0x1ffc4928b2b10ea 0x4ac0978127000a 0x416d813b021a 0x1e16780058006) (w 0xbe2004c00502a5 0x24073829711e6 0x1ffc003884d000a 0x400182db0276))) (q (q (w 0x26404e802c8013 0xcbc11482370136 0x1c543548663125a 0x9c43a85990e2e) (w 0x21c3b480750552 0x76c5ba82fb10fe 0x180417381d70532 0x2240038925136a)) (q (w 0xb6c09d87ff0012 0xc0818001000a 0xaf453f81208017 0x335406e800b092e) (w 0x75c0ea887702b6 0xa6466b82e70076 0x24940818601136a 0x13a41bc884d1156))))) (q (q (q (q (w 0x2404482f110fe 0x1c2858113000a 0xc16d813b0ffe 0x182c43e80c10002) (w 0xdda004c00305b6 0x45c3ed800b8742 0x1a841a484e906d6 0x24002817f0d76)) (q (w 0x16bc016400d83b6 0x1cfc0d983d907d2 0xc08182db0ee6 0x13a4005400f8012) (w 0x3e004836b001e 0x9c11b852700d5 0xf6407a40118002 0xb42d585af0ada))) (q (q (w 0x22443b584e90022 0x3e007800906d6 0xc5e380950171 0x1c1c543896a8027) (w 0x1dcc3ab807108b2 0x1044009802d0022 0xdac007811707f6 0x21c03a80090206)) (q (w 0x180400e803b0036 0x75c00382db0046 0xc00289b50032 0x3c072889c801f) (w 0x39c300801d0076 0x1d410b8023001a 0x76c000800305b6 0x7ac0f481e1000e)))) (q (q (q (w 0x26d4001400d8182 0xc00680a9000a 0x5ec2748016801b 0x202400480c112be) (w 0x182c14f80010276 0x286c0ed800908b2 0x7bc40580030206 0x3e00680010276)) (q (w 0x204416582c10029 0x409d81e5001e 0x54a007c00d0006 0x409d800f14ba) (w 0x278a007c00d000a 0x2e5449f802d0e6e 0xc154804102f6 0x409d88090012))) (q (q (w 0x200c0b2875e8027 0x409d86d10022 0x25ac1cc85328023 0x1cdc4ba893f07ae) (w 0xb45ca881304be 0x75c40880130022 0x79c38082cb039e 0xc0818a1b0552)) (q (w 0x4ec404836b0182 0x2002008c0090002 0x8040058b75019e 0xb6c40581f109d2) (w 0x30403a81db0006 0x409d800f00ba 0x241b58005001a 0x116416588108017)))))) (q (q (q (w 0x2c0f380110e02 0x40c50d80091012 0x4ec00780750006 0x182c4da800d0002) (w 0xc14c80050006 0x30040d54009800a 0x2414d8295000e 0xbd2003c0050006)) (q (w 0x14000813b158a 0xc00482950396 0x804070400b800e 0xbe4005804114a2) (w 0x140048295000e 0xd74000813b0006 0x10382 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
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
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h39 h55 h59 h61 h79 h80 h93 h95 h123 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4024,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1107 82),Z2070,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z329,Z4120,Z329,Z329⟩,(R u82 Z1332 82),Z2273,Z3515⟩,⟨(R Z591 u16 16),Z1516,(R u34 (R u18 Z2561 18) 34),Z3786⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1815 34),Z2783,Z3921⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4042,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),(R u123 Z3106 123)⟩,⟨⟨(R Z378 u16 16),Z4137,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1381,Z2329,Z3613⟩,⟨Z651,Z1552,(R u123 Z2640 123),Z3829⟩,⟨Z948,(R u39 Z1866 39),(R (R Z2884 u55 55) u64 64),Z3941⟩⟩,⟨⟨⟨Z159,Z4074,Z159,Z159⟩,Z1213,(R (R Z2196 u47 47) u59 59),Z3317⟩,⟨⟨Z455,Z4155,Z455,Z455⟩,Z1424,Z2361,Z3680⟩,⟨(R Z695 u16 16),(R u34 (R u1 Z1668 1) 34),Z2680,Z3863⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),(R u123 Z2940 123),Z3959⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4093,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u93 Z1262 93),Z2241,Z3397⟩,⟨(R u79 Z543 79),Z1443,(R u80 Z2476 80),Z3737⟩,⟨(R u80 (R u79 Z810 79) 80),(R u98 Z1742 98),(R (R Z2747 u119 119) u125 125),Z3901⟩,⟨(R u93 Z1051 93),(R u39 Z2017 39),Z2984,Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4028,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1120 82),Z2077,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u79 Z340 79),Z4124,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1344,(R (R Z2297 u47 47) u61 61),Z3524⟩,⟨(R u80 Z610 80),(R u93 Z1528 93),(R u98 (R u82 Z2587 82) 98),Z3794⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),Z2794,Z3926⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4046,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1190,(R u98 Z2151 98),Z3195⟩,⟨⟨Z406,Z4141,Z406,Z406⟩,Z1394,Z2335,Z3619⟩,⟨(R u79 Z657 79),(R u31 (R (R Z1574 u15 15) u29 29) 31),Z2653,Z3833⟩,⟨Z960,Z1886,(R (R Z2906 u119 119) u128 128),Z3946⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4078,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1217,(R u123 Z2212 123),Z3323⟩,⟨⟨(R Z507 u66 66),Z4159,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1428,Z2368,Z3686⟩,⟨Z722,(R u98 (R u65 Z1694 65) 98),Z2693,Z3873⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),Z2948,Z3983⟩⟩,⟨⟨⟨Z255,Z4097,Z255,Z255⟩,(R u93 Z1274 93),Z2252,Z3439⟩,⟨(R u79 Z551 79),(R u93 Z1478 93),Z2499,Z3756⟩,⟨(R u80 Z815 80),(R u39 Z1752 39),(R Z2751 u125 125),Z3907⟩,⟨(R u93 Z1063 93),(R u39 Z2021 39),Z2997,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u31 Z1146 31),Z2097,Z3071⟩,⟨⟨Z357,Z4128,Z357,Z357⟩,(R u31 Z1358 31),Z2307,Z3553⟩,⟨Z627,(R u93 Z1533 93),Z2604,Z3805⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),Z2804,Z3931⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4065,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1198,(R u98 Z2160 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4145,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1402,Z2339,Z3639⟩,⟨(R u93 Z663 93),Z1643,Z2664,Z3841⟩,⟨Z964,(R Z1901 u103 103),(R Z2911 u128 128),Z3951⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4084,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1225,Z2228,Z3333⟩,⟨⟨Z516,Z4163,Z516,Z516⟩,Z1433,Z2381,Z3716⟩,⟨(R u79 Z761 79),(R u98 Z1730 98),Z2706,Z3877⟩,⟨(R u82 Z1008 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2965,Z3990⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4101,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1290 18),Z2256,Z3458⟩,⟨Z562,(R (R u93 Z1494 93) u95 95),Z2525,Z3761⟩,⟨(R u80 Z829 80),Z1792,Z2761,Z3912⟩,⟨Z1072,Z2051,Z3010,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1161,Z2111,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z369,Z4132,Z369,Z369⟩,(R u123 Z1371 123),(R (R Z2325 u111 111) u125 125),Z3579⟩,⟨(R u79 Z646 79),Z1538,(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,Z2878,Z3936⟩⟩,⟨⟨⟨Z139,Z4070,Z139,Z139⟩,Z1203,Z2185,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4150,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1413,Z2356,Z3661⟩,⟨Z678,(R (R Z1654 u95 95) u128 128),Z2671,Z3859⟩,⟨Z970,(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4089,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1231,Z2233,Z3341⟩,⟨⟨Z528,Z4167,Z528,Z528⟩,Z1439,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3722⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3896⟩,⟨Z1021,Z2011,Z2971,Z3997⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4116,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1323 82),Z2262,Z3495⟩,⟨(R Z586 u16 16),(R (R (R u93 Z1499 93) u95 95) u125 125),Z2541,Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1798 u103 103),Z2768,Z3916⟩,⟨(R u18 Z1083 18),(R Z2060 u103 103),Z3017,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4025,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1109 82),Z2071,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u79 Z331 79),Z4121,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1337,Z2274,Z3517⟩,⟨(R u80 Z597 80),Z1519,(R u98 (R u82 Z2577 82) 98),Z3787⟩,⟨(R u82 (R u65 Z866 65) 82),Z1824,Z2787,Z3922⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4043,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1180 u95 95) u119 119),Z2140,(R u123 Z3107 123)⟩,⟨⟨(R u80 Z387 80),Z4138,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u123 Z1382 123),Z2330,Z3614⟩,⟨(R u93 Z652 93),(R u63 (R u31 Z1560 31) 63),(R Z2643 u119 119),Z3830⟩,⟨Z949,(R u39 Z1867 39),Z2897,Z3942⟩⟩,⟨⟨⟨Z186,Z4075,Z186,Z186⟩,Z1214,(R u123 Z2199 123),Z3318⟩,⟨⟨Z460,Z4156,Z460,Z460⟩,Z1425,Z2363,Z3682⟩,⟨(R Z697 u16 16),(R u34 (R u1 Z1669 1) 34),Z2690,Z3864⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R u123 Z2941 123),Z3960⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4094,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u93 Z1267 93),Z2242,Z3399⟩,⟨(R u79 Z544 79),Z1444,(R u80 Z2479 80),Z3738⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 (R Z1745 u66 66) 98),(R (R Z2748 u119 119) u125 125),Z3903⟩,⟨Z1053,(R u39 Z2018 39),Z2989,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4029,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1126,Z2080,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u79 Z343 79),Z4125,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u31 Z1346 31),(R (R Z2299 u47 47) u61 61),Z3525⟩,⟨Z615,(R u93 Z1529 93),Z2594,Z3799⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),Z2799,Z3927⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4047,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1191,(R u98 Z2154 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4142,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1397,Z2336,Z3620⟩,⟨(R u93 (R u79 Z658 79) 93),Z1606,Z2654,Z3835⟩,⟨Z961,Z1887,(R (R Z2907 u119 119) u128 128),Z3947⟩⟩,⟨⟨⟨Z194,Z4081,Z194,Z194⟩,Z1218,(R Z2218 u111 111),Z3325⟩,⟨⟨(R Z511 u66 66),Z4160,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1429,Z2369,Z3688⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 (R u65 Z1695 65) 98),Z2695,Z3874⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),(R u123 Z2953 123),Z3984⟩⟩,⟨⟨⟨Z261,Z4098,Z261,Z261⟩,(R u93 Z1280 93),Z2253,Z3445⟩,⟨(R u79 Z555 79),(R u93 Z1479 93),Z2511,Z3758⟩,⟨(R u80 Z817 80),(R u39 Z1763 39),(R (R Z2752 u119 119) u125 125),Z3908⟩,⟨(R u93 Z1064 93),Z2025,Z2998,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4033,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1152 u55 55),Z2102,Z3085⟩,⟨⟨Z359,Z4129,Z359,Z359⟩,(R Z1365 u59 59),Z2309,Z3555⟩,⟨(R (R Z639 u15 15) u29 29),(R u93 Z1534 93),(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),Z2805,Z3933⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4066,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1199,(R u98 Z2161 98),Z3220⟩,⟨⟨(R u65 Z441 65),Z4146,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1403,Z2342,Z3641⟩,⟨(R u93 Z664 93),(R u80 Z1644 80),Z2665,Z3849⟩,⟨Z966,(R Z1904 u103 103),Z2912,Z3952⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4085,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1226,Z2229,Z3335⟩,⟨⟨Z520,Z4164,Z520,Z520⟩,Z1436,Z2435,Z3718⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1731 98),(R (R Z2721 u55 55) u61 61),Z3878⟩,⟨(R u82 Z1009 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2966,Z3991⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4102,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1297 18),Z2257,Z3488⟩,⟨Z569,(R (R (R u93 Z1495 93) u95 95) u125 125),Z2537,Z3762⟩,⟨Z830,(R Z1793 u103 103),Z2762,Z3913⟩,⟨Z1076,Z2054,Z3013,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1167,Z2112,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z372,Z4134,Z372,Z372⟩,Z1375,(R (R Z2326 u111 111) u125 125),Z3606⟩,⟨(R u93 (R u79 Z647 79) 93),Z1539,Z2624,Z3826⟩,⟨Z917,(R u39 Z1854 39),(R (R Z2880 u55 55) u64 64),Z3937⟩⟩,⟨⟨⟨Z141,Z4071,Z141,Z141⟩,Z1210,(R (R Z2191 u47 47) u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4152,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1414,Z2357,Z3672⟩,⟨Z680,Z1659,Z2673,Z3860⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),(R (R Z2934 u59 59) u61 61),Z3956⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4090,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1234,Z2235,Z3361⟩,⟨Z532,Z1440,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3724⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z1737 98),Z2732,Z3898⟩,⟨Z1023,(R u39 Z2014 39),Z2972,Z3998⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4117,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u82 Z1325 82),Z2266,Z3496⟩,⟨(R Z587 u16 16),Z1500,(R u34 (R u18 Z2551 18) 34),Z3773⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,Z2773,Z3917⟩,⟨(R u18 Z1087 18),Z2064,(R u127 (R u123 Z3045 123) 127),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4026,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1113 82),Z2074,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z332,Z4122,Z332,Z332⟩,Z1341,Z2275,Z3519⟩,⟨(R u80 Z598 80),Z1520,(R u98 (R u82 Z2583 82) 98),Z3789⟩,⟨(R u18 Z885 18),(R u98 Z1826 98),Z2788,Z3923⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),(R Z3123 u128 128)⟩,⟨⟨(R u80 Z388 80),Z4139,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u123 Z1383 123),Z2332,Z3615⟩,⟨(R u93 Z654 93),(R u63 (R u31 Z1562 31) 63),Z2647,Z3831⟩,⟨Z950,(R u39 Z1868 39),Z2898,Z3943⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4076,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1215,(R u123 Z2204 123),Z3319⟩,⟨⟨Z471,Z4157,Z471,Z471⟩,Z1426,Z2365,Z3683⟩,⟨(R u80 Z701 80),(R u98 (R u65 Z1689 65) 98),Z2691,Z3866⟩,⟨(R u18 Z986 18),(R u98 Z1937 98),(R u123 Z2942 123),Z3981⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4095,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u93 Z1268 93),Z2243,Z3430⟩,⟨Z548,Z1445,(R (R Z2482 u111 111) u128 128),Z3739⟩,⟨(R u80 (R u79 Z812 79) 80),Z1746,(R Z2749 u119 119),Z3904⟩,⟨(R u93 Z1057 93),(R u39 Z2019 39),Z2990,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2083,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R Z349 u103 103),Z4126,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u31 Z1347 31),(R (R Z2300 u47 47) u61 61),Z3543⟩,⟨Z618,(R u93 Z1530 93),Z2597,Z3801⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2800,Z3929⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4048,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1192,(R u98 Z2157 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4143,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1400,Z2337,Z3632⟩,⟨(R u79 Z659 79),(R u31 Z1607 31),Z2655,Z3837⟩,⟨Z962,Z1898,(R (R Z2909 u119 119) u128 128),Z3948⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4082,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1222,Z2223,Z3327⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,Z1430,Z2377,Z3708⟩,⟨(R u80 (R u79 Z752 79) 80),(R u34 Z1724 34),Z2697,Z3875⟩,⟨(R u82 Z1000 82),Z1955,(R u123 Z2954 123),Z3987⟩⟩,⟨⟨⟨Z262,Z4099,Z262,Z262⟩,Z1285,Z2254,Z3446⟩,⟨(R u79 Z556 79),(R u93 Z1481 93),Z2512,Z3759⟩,⟨(R u80 Z820 80),(R u39 Z1764 39),Z2753,Z3909⟩,⟨Z1065,Z2028,Z3001,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4035,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1156,Z2103,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z360,Z4130,Z360,Z360⟩,Z1369,Z2311,Z3559⟩,⟨(R (R Z644 u15 15) u29 29),(R u93 Z1535 93),(R (R Z2616 u55 55) u59 59),Z3808⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z2859,Z3934⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4068,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1201,(R u98 Z2163 98),Z3222⟩,⟨⟨(R u65 Z443 65),Z4147,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1404,Z2344,Z3652⟩,⟨Z671,(R u80 Z1646 80),Z2666,Z3854⟩,⟨Z967,Z1905,Z2920,Z3953⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4086,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1227,Z2230,Z3337⟩,⟨⟨Z521,Z4165,Z521,Z521⟩,Z1437,(R (R Z2456 u47 47) u64 64),Z3719⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1732 98),(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨(R u82 Z1010 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2968,Z3992⟩⟩,⟨⟨⟨Z300,Z4114,Z300,Z300⟩,(R u82 Z1316 82),Z2258,Z3489⟩,⟨Z574,(R (R (R u93 Z1496 93) u95 95) u125 125),Z2538,Z3763⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1794 u103 103),Z2763,Z3914⟩,⟨(R u18 Z1077 18),Z2057,Z3015,Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4040,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1176 u95 95),Z2114,(R u123 Z3101 123)⟩,⟨⟨(R Z374 u16 16),Z4135,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u123 Z1376 123),(R Z2327 u125 125),Z3608⟩,⟨(R u79 Z648 79),Z1540,(R u123 Z2629 123),Z3827⟩,⟨Z926,(R u39 Z1855 39),(R (R Z2881 u55 55) u64 64),Z3938⟩⟩,⟨⟨⟨Z146,Z4072,Z146,Z146⟩,Z1211,(R (R Z2193 u47 47) u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4153,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1421,Z2358,Z3674⟩,⟨(R Z693 u16 16),(R u34 (R u1 Z1663 1) 34),Z2678,Z3861⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),(R (R Z2935 u59 59) u61 61),Z3957⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4091,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1235,Z2236,Z3384⟩,⟨(R Z533 u15 15),Z1441,(R (R Z2461 u16 16) u64 64),Z3733⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1739 98),Z2733,Z3899⟩,⟨(R Z1044 u29 29),(R u39 Z2015 39),Z2977,Z3999⟩⟩,⟨⟨⟨(R Z321 u15 15),Z4118,(R Z321 u15 15),(R Z321 u15 15)⟩,(R u82 Z1329 82),Z2270,Z3500⟩,⟨(R Z588 u16 16),Z1512,(R u34 (R u18 Z2557 18) 34),Z3774⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),Z2781,Z3918⟩,⟨(R u18 Z1089 18),Z2065,(R u127 (R u123 Z3049 123) 127),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4027,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z1115 82),Z2076,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u79 Z334 79),Z4123,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u31 Z1342 31),Z2276,Z3521⟩,⟨(R u80 Z603 80),(R u93 Z1527 93),(R u98 (R u82 Z2586 82) 98),Z3791⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2793,Z3925⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R u98 Z2148 98),Z3177⟩,⟨⟨Z402,Z4140,Z402,Z402⟩,(R Z1388 u95 95),Z2333,Z3618⟩,⟨(R u93 (R u79 Z656 79) 93),(R u63 (R u31 Z1571 31) 63),Z2652,Z3832⟩,⟨Z951,Z1877,Z2901,Z3944⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4077,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1216,(R u123 Z2206 123),Z3321⟩,⟨⟨Z472,Z4158,Z472,Z472⟩,Z1427,Z2367,Z3684⟩,⟨(R u80 Z713 80),(R u98 (R u65 Z1692 65) 98),Z2692,Z3868⟩,⟨Z995,(R u98 Z1942 98),Z2947,Z3982⟩⟩,⟨⟨⟨Z249,Z4096,Z249,Z249⟩,(R u93 Z1273 93),Z2250,Z3436⟩,⟨(R u79 Z550 79),Z1446,Z2488,Z3741⟩,⟨(R u80 (R u79 Z813 79) 80),(R u39 Z1751 39),(R (R Z2750 u119 119) u125 125),Z3905⟩,⟨(R u93 Z1058 93),(R u39 Z2020 39),Z2992,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1132,Z2096,(R u123 Z3068 123)⟩,⟨⟨Z353,Z4127,Z353,Z353⟩,(R u31 Z1352 31),(R (R Z2302 u47 47) u61 61),Z3546⟩,⟨Z625,(R u93 Z1532 93),Z2598,Z3803⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),Z2802,Z3930⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4049,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1196,(R u98 Z2158 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4144,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1401,Z2338,Z3633⟩,⟨(R u93 (R u79 Z660 79) 93),(R (R Z1632 u16 16) u64 64),Z2656,Z3840⟩,⟨Z963,(R Z1900 u103 103),(R (R Z2910 u119 119) u128 128),Z3950⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4083,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1223,Z2227,Z3328⟩,⟨⟨Z515,Z4162,Z515,Z515⟩,Z1432,Z2380,Z3710⟩,⟨(R u80 (R u79 Z755 79) 80),(R u34 (R Z1729 u2 2) 34),Z2700,Z3876⟩,⟨(R u82 Z1007 82),(R u39 Z1959 39),(R Z2963 u125 125),Z3988⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4100,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1288,Z2255,Z3451⟩,⟨(R u79 Z557 79),(R u93 Z1490 93),Z2513,Z3760⟩,⟨(R u80 Z822 80),(R u39 Z1765 39),Z2755,Z3911⟩,⟨(R u93 Z1069 93),Z2031,Z3004,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4036,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1158,Z2109,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z365,Z4131,Z365,Z365⟩,Z1370,(R (R Z2323 u111 111) u125 125),Z3560⟩,⟨(R u79 Z645 79),(R u93 Z1536 93),(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨(R u82 Z914 82),Z1850,Z2872,Z3935⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4069,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1202,Z2170,Z3223⟩,⟨⟨(R u65 Z446 65),Z4148,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1411,Z2345,Z3656⟩,⟨Z677,(R u80 Z1649 80),Z2670,Z3858⟩,⟨Z969,(R u34 Z1906 34),Z2922,Z3954⟩⟩,⟨⟨⟨Z218,Z4088,Z218,Z218⟩,Z1229,Z2232,Z3339⟩,⟨⟨Z522,Z4166,Z522,Z522⟩,Z1438,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3721⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3895⟩,⟨(R u82 Z1011 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2969,Z3996⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4115,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u82 Z1319 82),Z2261,Z3491⟩,⟨Z585,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2539,Z3764⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1795 u103 103),Z2767,Z3915⟩,⟨(R u18 Z1081 18),(R Z2059 u103 103),Z3016,Z4017⟩⟩⟩,⟨⟨⟨⟨Z88,Z4041,Z88,Z88⟩,(R (R Z1177 u95 95) u119 119),Z2115,(R u123 Z3105 123)⟩,⟨⟨(R Z375 u16 16),Z4136,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u123 Z1377 123),(R (R Z2328 u111 111) u125 125),Z3610⟩,⟨(R u93 Z650 93),Z1541,(R u123 Z2635 123),Z3828⟩,⟨Z938,Z1862,(R (R Z2883 u55 55) u64 64),Z3939⟩⟩,⟨⟨⟨Z158,Z4073,Z158,Z158⟩,Z1212,(R (R Z2195 u47 47) u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4154,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1423,Z2359,Z3675⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1666 1) 34),Z2679,Z3862⟩,⟨(R u18 Z974 18),Z1929,(R (R Z2938 u59 59) u61 61),Z3958⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4092,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1256 u29 29),Z2240,Z3392⟩,⟨(R u79 Z539 79),Z1442,(R u80 Z2474 80),Z3735⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z1740 98),Z2736,Z3900⟩,⟨(R Z1045 u29 29),(R u39 Z2016 39),Z2978,Z4000⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4119,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u82 Z1331 82),Z2272,Z3505⟩,⟨(R Z590 u16 16),Z1514,(R u34 (R u18 Z2560 18) 34),Z3784⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1803 34),Z2782,Z3920⟩,⟨(R u82 Z1103 82),Z2067,(R u127 (R u123 Z3050 123) 127),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
