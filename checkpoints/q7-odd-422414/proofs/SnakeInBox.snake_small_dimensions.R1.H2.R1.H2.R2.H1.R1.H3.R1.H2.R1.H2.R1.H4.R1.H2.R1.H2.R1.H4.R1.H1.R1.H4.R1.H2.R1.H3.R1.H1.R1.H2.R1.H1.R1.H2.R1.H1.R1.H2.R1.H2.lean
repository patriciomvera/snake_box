import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15704342563) (lf 90119) (lf 90119)) (lf 1450033) (lf 114912791167120) (lf 139104597410012)) (node (node (lf 96216999387271) (lf 16107044931) (lf 96216999387271) (lf 96216999387271)) (lf 1396146674501828646) (lf 1558296054712582170) (lf 3162411)) (node (lf 3959660571) (lf 139100906021037) (lf 62129454243913) (lf 3490135)) (node (lf 1417379) (lf 7047028745) (lf 132506990543024) (lf 3383707))) (node (node (node (lf 2617434119) (lf 15436464230) (lf 2617434119) (lf 2617434119)) (lf 132503030833297) (lf 133605361361107) (lf 1056833)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 66524279136281) (lf 8389369933) (lf 3506487)) (node (lf 837755303000948874) (lf 105565600006318) (lf 132506789159081) (lf 3539297)) (node (lf 6715398561535624495238) (lf 99739700883462732043010058) (lf 134156727894194) (lf 133050571571216))) (node (node (node (lf 900812294652502150) (lf 133053121708086) (lf 900812294652502150) (lf 900812294652502150)) (lf 92487031319405306755432466) (lf 14832804051) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 16912449637) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1531963) (lf 193522637078560) (lf 3547567)) (node (lf 157231907782670) (lf 630857) (lf 68727060930667) (lf 3178861)) (node (lf 15637815465) (lf 1695823) (lf 136905641320661) (lf 138548666662936))) (node (node (node (lf 13624500363) (lf 113262583201856) (lf 13624500363) (lf 13624500363)) (lf 4094074901) (lf 16711868629) (lf 3408159)) (node (lf 3691175943) (lf 35738222026805) (lf 57731273252903) (lf 3359055)) (node (lf 88521223381137) (lf 127007486189767) (lf 138554573168812) (lf 3277173)) (node (lf 3288702989) (lf 113813011087502) (lf 1693423836756607032) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 16241680498) (lf 1204359) (lf 1204359)) (lf 62126769446953) (lf 63227757764691) (lf 1139544861982818492)) (node (node (lf 113811198697607) (lf 119860592590926) (lf 113811198697607) (lf 113811198697607)) (lf 12416639155) (lf 120960977617098) (lf 3211569)) (node (lf 6107127827) (lf 106115557073053) (lf 66528037642313) (lf 3490139)) (node (lf 1482925) (lf 15638012103) (lf 64329148555347) (lf 3506559))) (node (node (node (lf 13355786375) (lf 16644423800) (lf 13355786375) (lf 13355786375)) (lf 132504104607889) (lf 120410953375891) (lf 3227907)) (node (node (lf 3422740499) (lf 14630559834) (lf 3422740499) (lf 3422740499)) (lf 94298575369917379513745432) (lf 139103053766869) (lf 3391803)) (node (lf 6936696433977169445004) (lf 35737953509409) (lf 58830516477995) (lf 3342691)) (node (lf 3825541159) (lf 120410416439435) (lf 68727597867123) (lf 11678187544))) (node (node (node (lf 2885804043) (lf 12482797626) (lf 2885804043) (lf 2885804043)) (lf 133602945163411) (lf 1745045) (lf 3522833)) (node (node (lf 117108257235091) (lf 138553901154406) (lf 117108257235091) (lf 117108257235091)) (lf 32439015923739) (lf 106994141352965631956762658) (lf 3260741)) (node (lf 4362346525) (lf 1745097) (lf 68726792478765) (lf 3285391)) (node (lf 10994520700901422022666) (lf 43435743043599) (lf 134706483601589) (lf 102265050841116))) (node (node (node (lf 94567664820362) (lf 126456722931776) (lf 94567664820362) (lf 94567664820362)) (lf 12685058227) (lf 16711868569) (lf 3522847)) (node (lf 118207768879251) (lf 33539064504349) (lf 1612345298024710182) (lf 3178833)) (node (lf 105563922038928) (lf 127008023109831) (lf 62129722499121) (lf 3375481)) (node (lf 15906218155) (lf 7583965263) (lf 136905574121656) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 12215238710) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 63227757748243) (lf 8658067569)) (node (node (lf 114908697059469) (lf 131955220676686) (lf 114908697059469) (lf 114908697059469)) (lf 828762948696850582) (lf 120410617757850) (lf 3277107)) (node (lf 50031738707987) (lf 139100905906333) (lf 108807751488355205353373736) (lf 3342685)) (node (lf 56628540137479) (lf 1646729) (lf 1666395641519816786) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (lf 32439150206995) (lf 1089988771796639890) (lf 3326211)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 106115288703129) (lf 138553297944788) (lf 3277117)) (node (lf 8117414155484147122316) (lf 11806492703664571285536) (lf 1630361895557480490) (lf 3506535)) (node (lf 3288670217) (lf 128656686538890) (lf 68727329415221) (lf 10201096216))) (node (node (node (lf 10403029131) (lf 12483076154) (lf 10403029131) (lf 10403029131)) (lf 8929061900174174208146) (lf 47834326425623) (lf 3375385)) (node (node (lf 1677910035) (lf 138554169589866) (lf 1677910035) (lf 1677910035)) (lf 1414163272302936090) (lf 133056343859362) (lf 3211591)) (node (lf 4362346513) (lf 56630687899719) (lf 110016824868412175078228012) (lf 3482023)) (node (lf 6862972516324592599178) (lf 1504245711217672206) (lf 1135043461982863540) (lf 117658213859356))) (node (node (node (lf 1140973575) (lf 136352327729216) (lf 1140973575) (lf 1140973575)) (lf 16443220149) (lf 117661972889752) (lf 3260709)) (node (lf 118209782145159) (lf 68723839311925) (lf 127558852821190) (lf 3162451)) (node (lf 811043) (lf 963883583378350214) (lf 13577380161132188794928) (lf 3506553)) (node (lf 12684992653) (lf 5436416017) (lf 14020102025498824900700) (lf 12886237248)))) (node (node (node (node (lf 2617319431) (lf 13825851470) (lf 2617319431) (lf 2617319431)) (lf 132504104607919) (lf 102158438020455122562727954) (lf 1056889)) (node (node (lf 7674638247921714299016) (lf 119861129461846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737953558569) (lf 8389369947) (lf 3359031)) (node (lf 120407060603019) (lf 1581231) (lf 136904835915977) (lf 3440993)) (node (lf 127005875314855) (lf 58829979639883) (lf 134706483716307) (lf 117657408552976))) (node (node (node (lf 84122371432583) (lf 12214640694) (lf 84122371432583) (lf 84122371432583)) (lf 63225610002451) (lf 7852499029) (lf 3514795)) (node (node (lf 14161207443) (lf 15704342629) (lf 14161207443) (lf 14161207443)) (lf 136902151184553) (lf 193522637176912) (lf 3440961)) (node (lf 1812127759) (lf 614467) (lf 129758144512170) (lf 3342697)) (node (lf 12416524455) (lf 7315497035) (lf 112434528969722038816768052) (lf 126454038577176))) (node (node (node (lf 11476787339) (lf 133053390143546) (lf 11476787339) (lf 11476787339)) (lf 4094074931) (lf 1540278906820018198) (lf 3244315)) (node (node (lf 5838675991) (lf 136355683172466) (lf 5838675991) (lf 5838675991)) (lf 12550824107) (lf 893029) (lf 3162443)) (node (lf 4362346525) (lf 98530627489893313900199942) (lf 139104127639725) (lf 3424627)) (node (lf 4094009387) (lf 114363102478534) (lf 2039929) (lf 128653330300956))) (node (node (node (lf 5301723143) (lf 14630469699) (lf 5301723143) (lf 5301723143)) (lf 31339772796967) (lf 51133398278171) (lf 3211559)) (node (lf 10330428900450345598996) (lf 95507501207548606221221916) (lf 127558852591782) (lf 3359063)) (node (lf 1859747) (lf 5436416071) (lf 132507057660081) (lf 3375485)) (node (lf 11879702695) (lf 114912858284177) (lf 139104664527069) (lf 14362632278))))) (node (node (node (node (node (lf 548875) (lf 16107044899) (lf 548875) (lf 548875)) (lf 35737416605713) (lf 131955422724240) (lf 139104597409980)) (node (node (lf 113809185431687) (lf 16241279043) (lf 113809185431687) (lf 113809185431687)) (lf 1396146674501828630) (lf 1558295504352788506) (lf 3244331)) (node (lf 6107144219) (lf 139100906021021) (lf 62129454243881) (lf 3539287)) (node (lf 1482915) (lf 12101532530700077023240) (lf 132506722107568) (lf 3408255))) (node (node (node (lf 4764917767) (lf 15704899690) (lf 4764917767) (lf 4764917767)) (lf 106114751733905) (lf 120410819158163) (lf 3162371)) (node (node (lf 1812111379) (lf 133055269191766) (lf 1812111379) (lf 1812111379)) (lf 66524816023605) (lf 6241755165) (lf 3522871)) (node (lf 1286173) (lf 1581121) (lf 1117020816129196200) (lf 3162467)) (node (lf 8486322021408760414342) (lf 99740291179273090748661770) (lf 134156727763122) (lf 136349106503696))) (node (node (node (lf 1138699) (lf 136351656640566) (lf 1138699) (lf 1138699)) (lf 133603213615283) (lf 16443416787) (lf 3211535)) (node (node (lf 46732801122323) (lf 131956831289446) (lf 46732801122323) (lf 46732801122323)) (lf 33539064487979) (lf 1859683) (lf 3178821)) (node (lf 1318945) (lf 696393) (lf 62129722712141) (lf 3244397)) (node (lf 1400875) (lf 44535523139655) (lf 136905641320629) (lf 10469269532))) (node (node (node (lf 9887797121271134789642) (lf 117660629778496) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7852236853) (lf 14430150809) (lf 3440927)) (node (lf 5838659591) (lf 35738222026797) (lf 1612345848116297798) (lf 3440975)) (node (lf 106113677893785) (lf 113812943986823) (lf 1974385) (lf 3309941)) (node (lf 7315267629) (lf 1712209) (lf 1693423836756508728) (lf 1425443)))) (node (node (node (node (lf 1335431) (lf 16643981347) (lf 1335431) (lf 1335431)) (lf 62126769446929) (lf 63228026200147) (lf 1139544861982818492)) (node (node (lf 1187857) (lf 13825253454) (lf 1187857) (lf 1187857)) (lf 12416639143) (lf 990912328639266970) (lf 3244337)) (node (lf 3959644171) (lf 139101174472877) (lf 66528037642281) (lf 3244381)) (node (lf 98967590600866) (lf 1712329) (lf 64329148555315) (lf 3539327))) (node (node (node (lf 10134610055) (lf 16912859260) (lf 10134610055) (lf 10134610055)) (lf 7084346957107568115856) (lf 133605092909203) (lf 3260675)) (node (node (lf 5570224147) (lf 126458467762266) (lf 5570224147) (lf 5570224147)) (lf 136901614297269) (lf 121510733455517) (lf 3506491)) (node (lf 8117288054694580748428) (lf 11806208974138999439392) (lf 1630362445917470794) (lf 3359079)) (node (lf 2751782921) (lf 129206509461643) (lf 66528306159701) (lf 100065759117336))) (node (node (node (lf 5033287691) (lf 113262180548666) (lf 5033287691) (lf 5033287691)) (lf 133603213598867) (lf 16443482325) (lf 3178773)) (node (node (lf 99516339658901) (lf 131957099724906) (lf 99516339658901) (lf 99516339658901)) (lf 11584825526706189451290) (lf 106994141370980030466244642) (lf 3293509)) (node (lf 270365) (lf 1736904) (lf 68727060930637) (lf 3375473)) (node (lf 10994736873683535806474) (lf 1504246261309063238) (lf 139104933028053) (lf 105563585773596))) (node (node (node (lf 94568470126730) (lf 128655746220096) (lf 94568470126730) (lf 94568470126730)) (lf 12148170901) (lf 16711852185) (lf 3178789)) (node (lf 118207768879239) (lf 68723570860085) (lf 128108608643271) (lf 3211601)) (node (lf 319523) (lf 118211393151111) (lf 62129454063665) (lf 3408249)) (node (lf 12685025453) (lf 5436465169) (lf 2072701) (lf 12482723875)))) (node (node (node (node (lf 89070240874630) (lf 12483674170) (lf 89070240874630) (lf 89070240874630)) (lf 97318524493969) (lf 63228026183699) (lf 1056893)) (node (node (lf 114908697059465) (lf 133054732320846) (lf 114908697059465) (lf 114908697059465)) (lf 1515577) (lf 1810525) (lf 3309875)) (node (lf 85232590957988797898440714) (lf 7084401006900703232156) (lf 136905372803303) (lf 3318163)) (node (lf 10846928731713944436742) (lf 1663051) (lf 1666395641519816754) (lf 102264245534736))) (node (node (node (lf 13355901063) (lf 113261912113206) (lf 13355901063) (lf 13355901063)) (lf 63225878454323) (lf 1744981) (lf 3350935)) (node (node (lf 12013707411) (lf 136354072559706) (lf 12013707411) (lf 12013707411)) (lf 136902151184565) (lf 121510666338460) (lf 3350935)) (node (lf 8117414157133615890572) (lf 11806492703664302850080) (lf 130307900334283) (lf 3178857)) (node (lf 7046832169) (lf 128657491845258) (lf 68727597867093) (lf 113259898847256))) (node (node (node (lf 11476770955) (lf 126456320278586) (lf 11476770955) (lf 11476770955)) (lf 8929061901273685835922) (lf 188022327492678) (lf 3424537)) (node (node (lf 47830433718291) (lf 133057014022256) (lf 47830433718291) (lf 47830433718291)) (lf 1414162721943142426) (lf 133056612294818) (lf 3293511)) (node (lf 270353) (lf 56630687948871) (lf 110016824881924623227781164) (lf 3506545)) (node (lf 8633913991695816810658) (lf 114912858300615) (lf 1117027414004367540) (lf 119857237147676))) (node (node (node (lf 43431850270727) (lf 138551351017536) (lf 43431850270727) (lf 43431850270727)) (lf 16443154581) (lf 136353670561944) (lf 3309861)) (node (lf 819738705199775878) (lf 35738221912093) (lf 127558852821158) (lf 3277139)) (node (lf 1368227) (lf 1035941177416278150) (lf 13577380161131920359472) (lf 3539321)) (node (lf 15906349229) (lf 7583965201) (lf 14020102025498824900668) (lf 548899)))) (node (node (node (node (lf 1543626759) (lf 14362722390) (lf 1543626759) (lf 1543626759)) (lf 132503030849681) (lf 120410953392339) (lf 8658034753)) (node (node (lf 7674638256168252850316) (lf 14362124374) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737953558553) (lf 6241869853) (lf 3408183)) (node (lf 120409073885339) (lf 1532087) (lf 136904835915945) (lf 3473761)) (node (lf 127005875364007) (lf 50033081278475) (lf 134706483716275) (lf 119856431841296))) (node (node (node (lf 92919001391241) (lf 126456051843126) (lf 92919001391241) (lf 92919001391241)) (lf 63225878437907) (lf 6241820693) (lf 3547567)) (node (node (lf 12013756563) (lf 16107044965) (lf 12013756563) (lf 12013756563)) (lf 136902151184537) (lf 193520221159456) (lf 3473729)) (node (lf 157232310468630) (lf 680003) (lf 129758144315562) (lf 3359083)) (node (lf 15637749927) (lf 6241787981) (lf 112434676543674628493180980) (lf 131951596797976))) (node (node (node (lf 13624270987) (lf 136351925076026) (lf 13624270987) (lf 13624270987)) (lf 7852171315) (lf 14430134471) (lf 3490077)) (node (node (lf 47832447000599) (lf 138554706460786) (lf 47832447000599) (lf 47832447000599)) (lf 12550824091) (lf 958565) (lf 3195211)) (node (lf 2214797329) (lf 98531217785703672605851654) (lf 139104396091565) (lf 3506547)) (node (lf 3020251149) (lf 936862535504150670) (lf 66528306077753) (lf 131951865233436))) (node (node (node (lf 9961593089371192508422) (lf 827459) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 31339772796951) (lf 51133398212635) (lf 3260711)) (node (lf 10330428900450345598984) (lf 95509714816837451367415836) (lf 127008761233574) (lf 3408215)) (node (lf 368681) (lf 7047028807) (lf 132506789224625) (lf 3391869)) (node (lf 97318524477583) (lf 132505178595473) (lf 139104664527037) (lf 14630469667))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107462768) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62126769446957) (lf 1728595) (lf 139104597278908)) (node (node (lf 113811198713999) (lf 16643981379) (lf 113811198713999) (lf 113811198713999)) (lf 1396146674501730326) (lf 121510733439179) (lf 3309867)) (node (lf 50031738724379) (lf 106115557138589) (lf 66527500755017) (lf 3359067)) (node (lf 1417385) (lf 14027399367) (lf 1085497268139327664) (lf 3441023))) (node (node (node (lf 4765048839) (lf 16107552880) (lf 4765048839) (lf 4765048839)) (lf 132504104607913) (lf 133604958691475) (lf 3187075)) (node (node (lf 3422724115) (lf 136353804124246) (lf 3422724115) (lf 3422724115)) (lf 66524816023593) (lf 8389369885) (lf 3211577)) (node (lf 51131384569877) (lf 35738222010417) (lf 1117024664621220008) (lf 3228003)) (node (lf 1384489) (lf 99740291233316286277107722) (lf 133605831098546) (lf 138548129792016))) (node (node (node (lf 1006739467) (lf 138550679928886) (lf 1006739467) (lf 1006739467)) (lf 133602810945683) (lf 1810645) (lf 3244303)) (node (node (lf 10182981059645553156114) (lf 133056342933606) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 33539064487963) (lf 63229100089443) (lf 3195205)) (node (lf 2214830105) (lf 696397) (lf 62129722712109) (lf 3309933)) (node (lf 58827831877675) (lf 44535523139599) (lf 139104664576213) (lf 11678220316))) (node (node (node (lf 86321394720907) (lf 119859653066816) (lf 86321394720907) (lf 86321394720907)) (lf 93091568025198314593337364) (lf 16711868617) (lf 3473695)) (node (lf 5838921751) (lf 35738222026781) (lf 1612345848116297766) (lf 3457359)) (node (lf 106113677893777) (lf 127008023060679) (lf 62129722695761) (lf 3342709)) (node (lf 7315365933) (lf 5436465229) (lf 16712114409) (lf 1425571)))) (node (node (node (node (lf 1204363) (lf 16644333688) (lf 1204363) (lf 1204363)) (lf 11215908654132547092496) (lf 63228026216531) (lf 3129472)) (node (node (lf 82209907429036952849072140) (lf 126457662455886) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12282388647) (lf 120960977617050) (lf 3326257)) (node (lf 6107127819) (lf 139101174472861) (lf 108807456308923179341512744) (lf 3277149)) (node (lf 1368103) (lf 15638077641) (lf 64329148424243) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 102266795671606) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 133605361344659) (lf 3285391)) (node (node (lf 3422773267) (lf 128657491050586) (lf 3422773267) (lf 3422773267)) (lf 136901614297257) (lf 139103053766813) (lf 3522875)) (node (lf 8117414157133615939732) (lf 11806492703664571351088) (lf 1630362445917470762) (lf 3424615)) (node (lf 7046766631) (lf 129207314768011) (lf 66528306159669) (lf 102264782405656))) (node (node (node (lf 2885902347) (lf 117660227125306) (lf 2885902347) (lf 2885902347)) (lf 6863008549520194945170) (lf 16443416725) (lf 3277077)) (node (node (lf 117108525703317) (lf 133056611369066) (lf 117108525703317) (lf 117108525703317)) (lf 1414163272303001642) (lf 133606435250403) (lf 3342661)) (node (lf 4362346521) (lf 1630279) (lf 68727060930605) (lf 3441009)) (node (lf 129204361732267) (lf 1504246261309063182) (lf 139104933028021) (lf 10469531676))) (node (node (node (lf 1171471) (lf 131954281152576) (lf 1171471) (lf 1171471)) (lf 16443154611) (lf 16711753881) (lf 3195173)) (node (lf 118209782161559) (lf 68723570860077) (lf 128108608413863) (lf 3244369)) (node (lf 352291) (lf 127007486173319) (lf 13577380161132188991568) (lf 3424633)) (node (lf 11879686285) (lf 7583965261) (lf 68727329366109) (lf 12483584058)))) (node (node (node (node (lf 1105927) (lf 12886327360) (lf 1105927) (lf 1105927)) (lf 132503030849705) (lf 102157552558725185994768402) (lf 8658067521)) (node (node (lf 114909770817679) (lf 136353267253326) (lf 114909770817679) (lf 114909770817679)) (lf 35737953558581) (lf 6241869909) (lf 3326259)) (node (lf 102814874558611) (lf 1581243) (lf 132506789404873) (lf 3375457)) (node (lf 10847144904496058220550) (lf 50033081294923) (lf 1666395641519685682) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (lf 32439284424723) (lf 6241820755) (lf 3449251)) (node (node (lf 10403111059) (lf 138553095848026) (lf 10403111059) (lf 10403111059)) (lf 136901614280857) (lf 138553297895580) (lf 3375425)) (node (lf 2214813719) (lf 869298094524989600) (lf 130307900137643) (lf 3211625)) (node (lf 7046897705) (lf 5436448843) (lf 68727597867061) (lf 117657945423896))) (node (node (node (lf 13624254603) (lf 128655343566906) (lf 13624254603) (lf 13624254603)) (lf 1482805) (lf 188022327492630) (lf 3490073)) (node (node (lf 1677910023) (lf 136355548954736) (lf 1677910023) (lf 1677910023)) (lf 12685107379) (lf 827491) (lf 3342663)) (node (lf 532513) (lf 47834057990151) (lf 139104396091627) (lf 3359091)) (node (lf 8633913990596238000266) (lf 114912858300559) (lf 1135041812513849524) (lf 10469810204))) (node (node (node (lf 5301739535) (lf 13825065027) (lf 5301739535) (lf 5301739535)) (lf 9002857885867424759956) (lf 1794139) (lf 3326245)) (node (lf 963870385950048390) (lf 68723839311917) (lf 1044962122311188646) (lf 3293523)) (node (lf 1400995) (lf 1035945575462789254) (lf 132507057856721) (lf 3187075)) (node (lf 15906218125) (lf 101553901283135817486237712) (lf 14020102025498824769596) (lf 13825064995)))) (node (node (node (node (lf 2617368583) (lf 14631157850) (lf 2617368583) (lf 2617368583)) (lf 106114751766673) (lf 133605092925651) (lf 1056881)) (node (node (lf 7674638256168252850312) (lf 126458199326806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 66524816023607) (lf 8389369941) (lf 3424567)) (node (lf 120409073868947) (lf 1532079) (lf 136905372803273) (lf 3490145)) (node (lf 127005338427527) (lf 58829174300683) (lf 134706483585203) (lf 126453501706256))) (node (node (node (lf 110511187435657) (lf 128655075131446) (lf 110511187435657) (lf 110511187435657)) (lf 92484965266054652776169490) (lf 7852433429) (lf 3383707)) (node (node (lf 14161240211) (lf 16241279077) (lf 14161240211) (lf 14161240211)) (lf 136901614182553) (lf 193522637176864) (lf 3506497)) (node (lf 157232310468622) (lf 811075) (lf 129207784521898) (lf 3391851)) (node (lf 12416589993) (lf 7315529805) (lf 112434676557187076642734132) (lf 133051108442136))) (node (node (node (lf 11476885643) (lf 138550948364346) (lf 11476885643) (lf 11476885643)) (lf 4094107701) (lf 14430036119) (lf 3522845)) (node (node (lf 3691175955) (lf 138555109113976) (lf 3691175955) (lf 3691175955)) (lf 12550758555) (lf 1892455) (lf 3244363)) (node (lf 4362346521) (lf 98531217821732469624815622) (lf 131957302050988) (lf 3539315)) (node (lf 7315234859) (lf 114363102478478) (lf 1693423836756607080) (lf 133051376877596))) (node (node (node (lf 96216999387275) (lf 15435874371) (lf 96216999387275) (lf 96216999387275)) (lf 31339772698647) (lf 1558296054712647754) (lf 3309863)) (node (lf 6789122479188201341064) (lf 139101174472891) (lf 1908841) (lf 3424599)) (node (lf 434217) (lf 7047094345) (lf 132506990739664) (lf 3416479)) (node (lf 11879702671) (lf 132505178546321) (lf 139104664395965) (lf 14631067738))))) (node (node (node (node (node (lf 1138823) (lf 16241279011) (lf 1138823) (lf 1138823)) (lf 35737416572945) (lf 50033618231379) (lf 139104060407996)) (node (node (lf 113811198697611) (lf 16912449603) (lf 113811198697611) (lf 113811198697611)) (lf 1396146124410372118) (lf 120410684874907) (lf 3326251)) (node (lf 3959644179) (lf 139101174472885) (lf 66527500754985) (lf 3391835)) (node (lf 1482921) (lf 1646791) (lf 1990771) (lf 3473791))) (node (node (node (lf 11208302727) (lf 16241770610) (lf 11208302727) (lf 11208302727)) (lf 132503030800529) (lf 133605361377491) (lf 3195139)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 66524816023577) (lf 105181121517887267174711324) (lf 3359035)) (node (lf 85837127663781805736280076) (lf 35738222010401) (lf 1925227) (lf 3309923)) (node (lf 3288670247) (lf 129207314800843) (lf 2007157) (lf 85772107743256))) (node (node (node (lf 1812062219) (lf 105565599039546) (lf 1812062219) (lf 1812062219)) (lf 133603213631667) (lf 2007253) (lf 3457297)) (node (node (lf 86321931657363) (lf 136354877866086) (lf 86321931657363) (lf 86321931657363)) (lf 33539064422427) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 2214830097) (lf 11953940565911115726914) (lf 68726792478797) (lf 3342701)) (node (lf 58827831861259) (lf 44535523106831) (lf 139104664576181) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 12885729344) (lf 95118293082253) (lf 95118293082253)) (lf 12416622771) (lf 14430052505) (lf 3490079)) (node (lf 84023517546404981246148614) (lf 68723839311931) (lf 1612345848116068390) (lf 3490127)) (node (lf 106113677861009) (lf 118210990497927) (lf 62129722695729) (lf 3252619)) (node (lf 12684992683) (lf 5436465225) (lf 136905641238713) (lf 12214255651)))) (node (node (node (node (lf 1335435) (lf 16912449571) (lf 1335435) (lf 1335435)) (lf 11216124826914660876304) (lf 50033618214931) (lf 8658067577)) (node (node (lf 82209907429036952849072136) (lf 128656685744206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12282290327) (lf 120960977551514) (lf 3162419)) (node (lf 6107389979) (lf 139100905971869) (lf 108807751456828358694338600) (lf 3293533)) (node (lf 56628540153895) (lf 1908937) (lf 63228563054643) (lf 11678122000))) (node (node (node (lf 13355835527) (lf 105565330604086) (lf 13355835527) (lf 13355835527)) (lf 32439284441139) (lf 981902380739747986) (lf 3293443)) (node (node (lf 5570256915) (lf 131956025983066) (lf 5570256915) (lf 5570256915)) (lf 136901614297241) (lf 139103053717661) (lf 3244349)) (node (lf 8117414157133615939724) (lf 11806492703664571351072) (lf 1630362445917274154) (lf 3457383)) (node (lf 3825606697) (lf 119860593516682) (lf 68727329415253) (lf 105563317338136))) (node (node (node (lf 5033517067) (lf 119859250413626) (lf 5033517067) (lf 5033517067)) (lf 8929061901273753084066) (lf 1761367) (lf 3211543)) (node (node (lf 1237015) (lf 136355146301546) (lf 1237015) (lf 1237015)) (lf 1414163272303001626) (lf 128658297348258) (lf 3162439)) (node (lf 270361) (lf 47834058006599) (lf 110016382146554406048989228) (lf 3457393)) (node (lf 129204361715851) (lf 1504246261309030414) (lf 139104664330421) (lf 113260167282716))) (node (node (node (lf 1140973579) (lf 133053792796736) (lf 1140973579) (lf 1140973579)) (lf 12685090997) (lf 136353804878024) (lf 3227941)) (node (lf 118209782145171) (lf 68723570860061) (lf 127008828350631) (lf 3260753)) (node (lf 417827) (lf 127008023044231) (lf 13577380161132188991536) (lf 3449251)) (node (lf 15906250925) (lf 7583965257) (lf 68727329235005) (lf 12885426211)))) (node (node (node (node (lf 1006706695) (lf 1425475) (lf 1006706695) (lf 1006706695)) (lf 106114751783057) (lf 102158438002440724053245970) (lf 8658034801)) (node (node (lf 7674566190327676371080) (lf 138552290541646) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 66524279136309) (lf 6241869901) (lf 3391797)) (node (lf 120407060603027) (lf 1581239) (lf 132506789404841) (lf 3408225)) (node (lf 127005338443943) (lf 58829174317131) (lf 1666395090623021106) (lf 9664225296))) (node (node (node (lf 9740205152083657170950) (lf 119858981978166) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 63225878470707) (lf 7852433491) (lf 3482023)) (node (node (lf 12013723795) (lf 15435874405) (lf 12013723795) (lf 12013723795)) (lf 106115288604825) (lf 6241787937) (lf 3408193)) (node (lf 2214780943) (lf 581699) (lf 129758144512202) (lf 3309929)) (node (lf 11879653543) (lf 6241755211) (lf 66528305913909) (lf 119856968712216))) (node (node (node (lf 10403045515) (lf 131953878499386) (lf 10403045515) (lf 10403045515)) (lf 3825639475) (lf 188022327394326) (lf 3522841)) (node (node (lf 3691192343) (lf 138554572243056) (lf 3691192343) (lf 3691192343)) (lf 12685107355) (lf 860261) (lf 3424585)) (node (lf 35736342732817) (lf 56630687883271) (lf 132507057873069) (lf 3391859)) (node (lf 3288703019) (lf 114912858267791) (lf 1135043461982617780) (lf 126454307012636))) (node (node (node (lf 5301723147) (lf 14362001475) (lf 5301723147) (lf 5301723147)) (lf 1499191) (lf 51133398278219) (lf 3162407)) (node (lf 1253401) (lf 68723839311901) (lf 1044962122311188646) (lf 3342675)) (node (lf 1466531) (lf 1646665) (lf 132507057856689) (lf 3219847)) (node (lf 11879702699) (lf 132505178595529) (lf 14020102025498287898684) (lf 14362001443)))) (node (node (node (node (lf 4764852231) (lf 1425509) (lf 4764852231) (lf 4764852231)) (lf 132504104607917) (lf 118211795902611) (lf 8657969217)) (node (node (lf 7674638256168252833928) (lf 128657222615126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 66524279136297) (lf 6241820701) (lf 3473719)) (node (lf 120409073868939) (lf 1499311) (lf 136905372803241) (lf 3514795)) (node (lf 127005875298439) (lf 58829979607051) (lf 134156727894226) (lf 131951059927056))) (node (node (node (lf 900812294115631238) (lf 131953610063926) (lf 900812294115631238) (lf 900812294115631238)) (lf 92487031301390908245950482) (lf 1745107) (lf 3326217)) (node (node (lf 14161436819) (lf 16643981413) (lf 14161436819) (lf 14161436819)) (lf 7084382990303170461848) (lf 1585337443753263136) (lf 3522881)) (node (lf 157232310435854) (lf 598083) (lf 1941613) (lf 3457387)) (node (lf 11879653513) (lf 7315628109) (lf 139104933028083) (lf 136349643374616))) (node (node (node (lf 13624369291) (lf 12885450816) (lf 13624369291) (lf 13624369291)) (lf 7852204085) (lf 118211594469526) (lf 3359007)) (node (lf 5838659603) (lf 1548349) (lf 57731273482311) (lf 3342667)) (node (lf 4362346513) (lf 118211393167559) (lf 138554371817644) (lf 3178869)) (node (lf 4094042157) (lf 114363102445710) (lf 13872528070710125199416) (lf 136349911810076))) (node (node (node (lf 113809185431691) (lf 15704342595) (lf 113809185431691) (lf 113809185431691)) (lf 11437233557518980268054) (lf 1558296054712647706) (lf 3326247)) (node (lf 1269787) (lf 139100906021045) (lf 66528037642343) (lf 3473751)) (node (lf 10773348927599370633250) (lf 5436416009) (lf 132506990739632) (lf 3359103)) (node (lf 792729753094504590) (lf 131955422773448) (lf 139104127525053) (lf 15435874339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20522a8c4d90aa1 0xfa41e548df8416 0x5ac0b884e491c3 0x23961c5834a91c7) (w 0x239e1f0838507b9 0x197a474c7810e55 0x23ae35a865f8f02 0x1e0435a48ed8276)) (q (w 0x23c6087813a91df 0x23ce459885b02aa 0x1af235fc63b0d7d 0x23d633383330c72) (w 0x1ae447bc76f0ed9 0x1db43b7874c91f3 0x23ee1c584728e9b 0xd2a47ec4cd09e1))) (q (q (w 0x197c3b448ff88ce 0x1db43b787189203 0x1784481c4c10edb 0x241e0aa84c0920b) (w 0x1c52484c4ff0bb9 0x1dfc306490b8cbe 0x1e043b4490d8c7a 0x24463c08714921f)) (q (w 0x1c54489c7810efd 0x245e26089158c1a 0x1a9a48cc8e90ed1 0x246e38a86a78f02) (w 0x5fc36587130ce5 0x18dc397491d868e 0x1da2490c4e9123f 0x248e30689139226)))) (q (q (q (w 0x243c34c49259212 0x249e1d38488921f 0xf7a292c1bb0a49 0x1e043a5492991ca) (w 0x24b61fc834a9257 0x1f6a497c63b0cd1 0x1832498c8af0936 0x18ec3c549338f12)) (q (w 0xf82334c6690c1a 0x3944784935869a 0x1f6a49cc155126f 0xd341ef493b85ca) (w 0x24fe1a68452927b 0x13024a0c3f907bd 0x4f20adc3f302b6 0x25160aa8943821e))) (q (q (w 0x4a4a3c7150981 0x1a3a4a4c1770496 0x8fc335868f8eea 0xa74140494b82fe) (w 0xe242768522929b 0xcb6173832c929f 0x183c2da82eb0be5 0x15b4495872a92a3)) (q (w 0x53c06b813e8e57 0x254e133824c9257 0xb344aac6a70d69 0x184c0aa82e7065e) (w 0x25662aa857c92af 0x13ca4adc43f11c9 0x20bc43485130336 0x66e438886d102a))))) (q (q (q (q (w 0x1c5a4aec5bf0b45 0x1c724afc77b0efa 0x258e35e89618e3e 0x1eba4b2c7510dc9) (w 0x1c7c37349678c42 0x25a631087ca8dcf 0x12fa31ac6350d39 0x1df435b469d9216)) (q (w 0x46400946b78ef6 0x1e04382496b822e 0x1aaa4b6c7150e0b 0x1df4354496f8c72) (w 0x1c224b8c6610d53 0x1884423496f92de 0x25d6310886492e7 0x4a3fec7fd0025))) (q (q (w 0x1fb400947f18fe2 0x25de1b483d88fdb 0x23fa4bcc7850c19 0x1e0434c48ff88c6) (w 0x25f647c85e092f7 0xb3a4bfc97b0d69 0x1dbc37e4981845a 0x115c4c2c6631307)) (q (w 0x26263c086f8930f 0x4a4c5c6350cc5 0x260c37147e98fd2 0x20d414e88a48dc7) (w 0x262438a498d90c6 0x26463be877a931f 0x1a4231cc6390ccd 0x18b633882410c5a)))) (q (q (q (w 0xd1a333c7f90315 0x18cc33a47f98d86 0x258c198463382fe 0x264e2df85a08ceb) (w 0x1b824cac4cd0a71 0x266638a89978f02 0xf7a4cdc77d0e0d 0x2594332499d86be)) (q (w 0x188430c8870933f 0x268e28b84f89343 0xea424449a5832e 0xb9c17287e0934f) (w 0xcc4477877e9353 0x13fc27349ab8c1a 0x23d647a813e935b 0x160a4d7c7e50025))) (q (q (w 0x148a4d8c1b70376 0x26ce2c0857f071a 0x26d642981010fad 0x4fa3c4c71f0f11) (w 0xe3c2c149b78cd2 0xe2c20149b98716 0x18dc3a749bb87be 0x79c0f9853a8c6f)) (q (w 0x26fe1a48402937b 0x178a4e0c7810e75 0xf7a3a6c56d0e9a 0x1dbc3ac49c386da) (w 0x27161d983e08eb3 0xf7a4e3c7810ea9 0x23bc39d49c986d6 0xec4248473b865e)))))) (q (q (q (q (q (w 0x272e0de822a91df 0x1a6a4e6c41b0695 0xf824e7c7570efa 0x1da42f149d186d6) (w 0x27561f183de93a7 0x188a4ebc955059d 0x1433589d98eea 0x16ac2f049db82fe)) (q (w 0x1d5e3be875693bb 0x21aa01fc391007d 0x124efc8cf053a 0xdd2311c6250c46) (w 0xcc1ef4625870a 0x278e2d4859493c3 0x18961f0862507b9 0x279614d829d0f7d))) (q (q (w 0x20524f3c95505a1 0xd2a4f4c811053a 0x18ec35649eb87ee 0x27b615085e08c77) (w 0x1de2268c17909a1 0xe9c1f049ef8d4e 0x16041c6840093e3 0x16c29e49f38afe)) (q (w 0x13fc4e949f580b2 0x27de27f85e293a7 0x18024fcc5550a71 0xb7c30249fb8b4e) (w 0x155430049fd8b4e 0x280611b859693ff 0x1224501c4a90695 0x281e22385d2940b)))) (q (q (q (w 0x27ea504c97f0505 0x18124fdc5910a7e 0x1d4439f4a0b8b4e 0x181c13886008e7f) (w 0x283e11b82ce941b 0x157239ec77d0e79 0x18ec1664a118af2 0x285628a857c9427)) (q (w 0x15f250bc53f0a55 0x8042c14a198a7e 0x287622586069437 0x1b0c378c7750de1) (w 0x1b663ba86d8943f 0x28861a383a10d86 0x17da511c3a70921 0xa844384a258a82))) (q (q (w 0x28a61c38372944f 0x10fc1a54a2b88be 0x28be2138490945b 0xf82518c76f0e59) (w 0x15c1ee4a3386d2 0x28de17787ca946b 0x28e6018803508bd 0xe2c51dc4450695)) (q (w 0x28fe1af83d8947b 0x15f42c081c10a45 0x2906223834a8a47 0x290e22383910695) (w 0x1232522c36b08bd 0x29261a58a47888a 0x18f631e87550b21 0x1d5643484c510d5))))) (q (q (q (q (w 0x14ba4fdc9fb0a55 0x27643614a4b8e7e 0x276a4ecc347000a 0x175a526c22f046a) (w 0x16122fec5fd04e2 0xb7c3034a4f8402 0x294e223860094a3 0x1ea252ac63b059d)) (q (w 0x21ca52bc8110536 0xdc252cc6130c42 0x19d425e4a5b870e 0x29761f984c08ceb) (w 0x167a52fc71f0ea5 0x10842468a618896 0x29961d383d894c7 0x20aa533c38708bd))) (q (q (w 0x18b40bf4a698c0a 0x7cc299855c8c5b 0x29ae30286010b3e 0x4ec536c90b0979) (w 0x122407f849314df 0x4ea538c427145e 0x1df43304a7381b2 0xb3c4b8813c94eb)) (q (w 0x178253bc2e702a2 0x16a4489c60d1226 0x29ee48a84bc94f3 0x11f453ec99b0f05) (w 0x184c24c8a7f8c1a 0xe541cd89d89503 0x2a16266859e9507 0x1802543c97105a1)))) (q (q (q (w 0x17c1d84a8983e6 0x4fa545c48d0912 0xcba546c2831316 0xcba547c61505ee) (w 0x165a4bec61b12fa 0x1772548c5310592 0x13c42cf84fd0b4e 0x2a56112857e9527)) (q (w 0x160a54bc5410a55 0x263c2604a998a26 0x29d43834a9b88ae 0x43c24088f114eb) (w 0x103c20389d8953b 0x2a863c3860c953f 0x1cbe3978aa38ea2 0x178c10084fd0b05))) (q (q (w 0x1202552c2a70666 0x157a553c3990206 0x2aa62c1857d03de 0x2aae384871f1265) (w 0x2ab625e83270bc1 0x4f4557c90b0981 0x2ace03a83eb1563 0xeba55ac1010275)) (q (w 0x117a55bc34b0836 0x12642404ab986d2 0x28d602f8a349577 0x2ab62d48aad0be9) (w 0x25b623f896d0979 0xe8c31886b30dbd 0x297c38e4abd800a 0x14041f7856c94bf))))))) (q (q (q (q (q (q (w 0x13044cc83ca957f 0x262e4c582829583 0x8a440a4ac38276 0x2b1e557813a958b) (w 0x29ea564c3e90ad9 0x261c09d4acb8936 0x1302566c0e5130f 0xfc42604acf87ce)) (q (w 0x125c3c083470e2a 0x1b343068a7b0efe 0x37c00286310d66 0x207c3f1881701c6) (w 0x13041f4882495a3 0x1e0441587150aaa 0x183453d877f0932 0x2b560a587c495a7))) (q (q (w 0x1c0256bc14f0f51 0x115c3c4c60d0f12 0x2b6e33488f095b3 0x29ea56ec7830c19) (w 0x2b6c4094adf894a 0x2b8e18187c495c3 0x2b9624c849b1056 0x29ea534c49914d2)) (q (w 0x124c5344ae78932 0x1dec3be878294d3 0x17c4574c60d0ef7 0x1714415849915d7) (w 0x1b341a34aed8b4e 0xf2c35983e50d9b 0x14140c98a830cfe 0x138c274840f0a0e)))) (q (q (q (w 0x1bf439686e508a6 0x1e1c261876f0ea2 0x2bb4306859f0f0a 0x10cc40f87e3102e) (w 0x1de42f9467f86a6 0x2b82578c78115df 0x19a409d4af3829e 0x2af4555848295eb)) (q (w 0x1bdc20b896d092e 0x34400286310d66 0x1ea4579814f01aa 0x149c3f1881708c6) (w 0x204c087844f0866 0x138a06ac0430782 0x1cbe41284ff0e5e 0x92412380d50025))) (q (q (w 0x161c3f284470b46 0x138c48c85e281ab 0x2466410882509fe 0x12f434cc9110d31) (w 0x244606b814f0506 0x244235bc6b70bed 0x24642aa882b0932 0xa84116845f069a)) (q (w 0x244405b80f29223 0x168c40884630f52 0x20a4223859f0986 0x35640e80d508c2) (w 0x138a397c72f1041 0x244627f872b8e56 0x2bcc0a78a6914f5 0x246623587a901b6))))) (q (q (q (q (w 0x2aae408881b0b82 0x100c2ba82890bd1 0x2aac124801300fe 0xf843f285c10b46) (w 0x17c2555c37507b2 0x20ac24c84b912be 0xa0a57bc5a70b8a 0x39414987510d3e)) (q (w 0x24c2b680fd0e9e 0x209420184ff012a 0x29ea049c3e31042 0xb9c409469f82a6) (w 0x126434f4af9902a 0xfec4158afb8f1e 0x8b429f80930aaa 0x3d605b80f48127))) (q (q (w 0x2cc57980930f51 0x3943f280131292 0x1e3c0a989168127 0x3d41f1809300fe) (w 0x24e414881b1022 0x1e3c0a98ad115c1 0x91c009804300fe 0x1f942d180930492)) (q (w 0xf8c57b881b0866 0xdd41ec83e10a7e 0x2a8c3a740939556 0x24a3a7c56d01eb) (w 0x1d32049c81d01aa 0x2bca06ac4ff07d2 0x1ea405b80f3048e 0x33c22384630b46)))) (q (q (q (w 0x11ac3d4474d88be 0x36c0ae8a9a9293 0x2b4c0a789489547 0x13fc1f4872a9293) (w 0x1c0638f87009557 0x2044568c0e515b1 0x502570c35315a7 0x19fc33480e300f2)) (q (w 0x19fe409853f021e 0x1dee306877b0bed 0x2b8413b82470cfd 0x19fe29f8aed0b46) (w 0x2084570cae11031 0x1dfc1738af095db 0xc5c409860d102a 0x169c2e2882b0636))) (q (q (w 0xb9c52a4af18a7e 0x183440a878b021e 0x15544158a55862e 0x8b412388130e5e) (w 0x2bc42cf85a30986 0x2524414835315da 0x20641b9874d1036 0x24e410881d0126)) (q (w 0x1e2a1b9c3e30795 0x1834169874d8c76 0xb3c4f785f69293 0x4c08f881305de) (w 0x1f1407f822d0176 0x20ac2d187e512d6 0x122424984a90896 0x24e29f80930922)))))) (q (q (q (q (q (w 0x167a4b5c9251049 0x2bb629989ef888e 0x1afc54740938126 0x1b043514af18e42) (w 0x1834141878b0d47 0x2bf6552881495ef 0x2bfe24c814f14f5 0xf62580c4630f52)) (q (w 0x2c161a68b0387c6 0x8b41238a551025 0x295640e84470b46 0x2c1e1ee802f07b1) (w 0xf8c584c9150971 0x2b42586cb071617 0x1264586881906a6 0x2c0440d8a551022))) (q (q (w 0x29564108093103a 0x29141b5802b07c1 0xc6c18b8af89603 0x2044078845e95f3) (w 0x35455582a1069a 0x118440c87a91052 0x20a206acb0108c6 0xf841a689191222)) (q (w 0x2c1c1f184030106 0x155441288210a7e 0x2446410881115c2 0x11ac3d480d915e5) (w 0xf841a6872a9233 0x2c1c1f184030106 0x19fc40c472b89fe 0x91c48c88290e56)))) (q (q (q (w 0x35440d85a31222 0x20942e2859f0986 0x14fc41080930aaa 0x2bb440e8a551056) (w 0x35622284888127 0x12e2049caed0126 0x27ba33fc56d14be 0x24e049872b899a)) (q (w 0x20aa488c61d1049 0x24c48885550c26 0xf6458383748127 0x27be18b88149233) (w 0x24e51680930695 0x4ea52ac1530f1d 0x10841a54aab81ca 0x2bb63c4845295c3))) (q (q (w 0xd1c39187750d85 0x1b2c38987628d87 0x138a579c3470b76 0x260c22a4b0d89fe) (w 0x1b1c1a34b0f8e32 0x2c461f48b088d8f 0x2c4e279803506e1 0x2c5e27e8b1589e2)) (q (w 0x130258cc36d09f5 0x149427d4b1b8286 0xb41ef452589e2 0x2c7e08782d2963b) (w 0x2b5a590c5bf0c01 0x1f963f2801301d2 0x12e2591c10f0901 0xd1a4c7c457131e))))) (q (q (q (q (w 0x130c2cf46cb8d96 0x175a593c5a7164b 0x2ca62cf85a504da 0x1772491c9230bc5) (w 0x52c25e4b2b8eda 0x13a40d68510965b 0x2b8c4094b2f89c6 0x2a0a571c10f0206)) (q (w 0x1414010840f080e 0x138c27483cb08a6 0x1e0439886e10df2 0x263c38e87150e3e) (w 0x1b861a986190972 0x20aa37cca1f068d 0x11ac59087a915fe 0x204238ec911088a))) (q (q (w 0x2052398c8130636 0x8a43c749118662 0x287e0aa8153102a 0x24c38e858115ce) (w 0xb6458f881295ff 0x2bea58fc22d0386 0x24c38e8aff07f6 0xe4c1b9857c95f7)) (q (w 0x2c7c271853b09fa 0x1d44356872d0dca 0x1e143c386c10ede 0x20641a9860d0f16) (w 0x208440d871d15f6 0x1c7c38443738126 0x1ab62228b208a77 0x1ab4415861306e5)))) (q (q (q (w 0x167c26184610126 0xdce1a585c10b46 0x115a08fc11f0921 0x1e143b786fd01b2) (w 0x1ab623587a90c1a 0x1ab237ec4a91641 0xe9c40c83530c26 0x2084230881b01aa)) (q (w 0x1ab63a6860c81ab 0x207437e80d51055 0x3561a5809306e6 0x20821b9c0e50505) (w 0x148c41246fd92d6 0x2b9c493881c8e13 0xfa4384471d829e 0x1e0438a84c107c6))) (q (q (w 0x20640a7860d0efe 0x35447f87a90e3a 0xd2c22286011056 0x2a7a384c0931482) (w 0xe4c5408abb021a 0x12e41f183ed1232 0x1e043be87150e0e 0xd441ab877f0f06)) (q (w 0x205c412872f0c1a 0x206c410881f0fc6 0x1a7c3c747078932 0x1264383852307f6) (w 0x249c40e88290126 0x20ac384859f0986 0x290404984450c02 0x1b8234fc34b01aa)))))))) (q (q (q (q (q (q (q (w 0x1cbc29183e30932 0x20a440f87e3102e 0xf2a383c82106a6 0x148c3a883e30dca) (w 0xe4c306872f0f0e 0xd4c383881d0912 0x1c2440d869f1032 0x24c22286011056)) (q (w 0x208406a88290696 0x1a7e520859f0986 0xb3a254c4a90c01 0x43c372c4bd1236) (w 0x2bc425e470782aa 0x14dc03083ae8e13 0x1ab416743af8a72 0x208458688248d5b))) (q (q (w 0x1cb6300882a8e3b 0x1b843a6c4930932 0x1b8640f87e3102e 0x1a7a3bfc0e51021) (w 0x35606a88290c32 0x1a7e3068a7d08fd 0x20a458a84fd0bb9 0xd2c39580d48f03)) (q (w 0x1cae289857c81ab 0x204a3c1c0750279 0x5e4267478585a2 0x9460bb8250899f) (w 0x134a0d0c1730341 0x5d40e844d382f2 0x74e0ba81d283a3 0x68a0eac17503a9)))) (q (q (q (w 0x5dc12941a382e6 0x93e0bb824e84a7 0x254a126c1770499 0x112c2fe478782ee) (w 0x72e0b681ca8bfb 0x1432484c6171211 0x136c2dd450d89ae 0x241e31089068b77)) (q (w 0xe921aec33706b9 0xce41d143a58672 0xe8619c83a08747 0x1442287c4d70a1d) (w 0x136c2de451189ae 0x16e626d85b88b7b 0x8fa120c16f0481 0x5bc11e423f82de))) (q (q (w 0x64e0b58192847b 0x153a2a9c4d90aa5 0xcec20c454f89b2 0x105619d84148833) (w 0x72220bc33b082d 0x5ac0ca41c982da 0xd6e19b835a832b 0x13221acc33706b1)) (q (w 0x5c426344c982e2 0x132e0b884ca898f 0x56a48dc61913d9 0x187452e415b8c3a) (w 0x252e0b7894a92a7 0x2a0a4b5c3391579 0x188433a49ed8672 0x297619d8a9e8ceb))))) (q (q (q (q (w 0x251a33fc61d0cfd 0x18bc00249478c36 0x18c631880048c5f 0x12313c6270009) (w 0x18ac00246298c52 0x18ae335817e800b 0x5fa335c66d02fd 0x19c40bf466d8cde)) (q (w 0x5fe339817e8cdf 0xd1a132c69704c9 0x1b241a346718d8a 0xe0e36b8382868f) (w 0x992306c78b0c19 0x1dbc32942658efa 0xe0e3b783828ca7 0x1952323c7510c8d))) (q (q (w 0x1c7c32d46558e3e 0x192636086488cb7 0x197232bc6c10cad 0x1dd4391465d8d82) (w 0x1a5e3ba86ce8ce7 0x1a0233bc7750ced 0x1ddc36d46818eea 0x189e3bb86268d83)) (q (w 0x19c2335c7770cd5 0x1d9c39246718eee 0x18a63b386288d8b 0x1b1a336c7670cd9) (w 0x1d2433d46c78ece 0x1b263a486ee8cf7 0x19ba002c7490009 0x1d241a3466f8e92)))) (q (q (q (w 0x1b3e38986d2868f 0x1c3a369c7130de9 0x1c4c31746d78e26 0x1b2e38986ca8c5f) (w 0x1a1a31fc6b30c7d 0x1acc34646878d66 0x1a5635986948d1b 0x4a318c6b30c61)) (q (w 0x60c009417382e6 0x5e60bc80128307 0x4a0bac1750025 0x604009417782ee) (w 0x1ace40480128303 0x4a36dc8050025 0x2c0c54013901a 0x3e007818a8017))) (q (q (w 0x1322008c0110315 0xcf4263418b867a 0x132619e84ca898f 0x131a0c5c4d50315) (w 0x135426444c789aa 0x132e0dd894e8993 0x2aca196c6150659 0x184c57346ef82a6)) (q (w 0x1c3e51680d48deb 0x20a2389c40515d9 0xd341ec471f8dfa 0x1c9635482ce8e47) (w 0x5da3a4c4cf0b3d 0xcba3a8c00f0016 0x2fc2d0476785ca 0x141c48e476f885e)))))) (q (q (q (q (q (w 0x243435a47758a0a 0x1df635f83308eef 0x1a4a3c5c0f50ae1 0x40416748058c5e) (w 0x1982406c2e51013 0x11c52e47258e4a 0x29f60818aaa929f 0x1692530c44114c1)) (q (w 0x4f2541c5a10886 0x2a7e1e8899f933e 0xeca559c3171021 0xf7c1ec8abd80b6) (w 0x2bc608881c895cf 0x209454b873f1541 0x2bc43114afb9046 0xefc36587f90d0a))) (q (q (w 0x1241aa834f03ba 0x14ac298847d0906 0x1cfc29d83cd0796 0x207c550893312ca) (w 0x2bc61cc87e3102e 0x181457fc1f30ab9 0x2cc606f8630963f 0x2cd609f8b3381c6)) (q (w 0x276259bc2f50c65 0x26ba59cc355069e 0x10145924b3b86da 0x2cfe261852a967b) (w 0xcc25a0c7770665 0x130c58b46b78d6e 0x2d0e0d98632962f 0x26ba5a2c405127d)))) (q (q (q (w 0x2d1e00780110016 0x8b45a4c4050b45 0x2d360e2891c9697 0x1dea5a7c10314e5) (w 0x2d4641188250a82 0x1ada5a9c5131551 0x15f42c1853f0402 0xc5c3bf46b78a26)) (q (w 0x2d5e2a0878a96ab 0x2d6607780f1135d 0xe825adc57d1049 0x2d7e2968b5d809e) (w 0x1f14173811b1025 0x1232547ca8f065e 0xc6c4094b61880a 0x2d9620989ec96c7))) (q (q (w 0xcba5b3cae90be9 0xae45a34b698d7e 0x1ddc1974b6b8566 0x1c1ba83de96db) (w 0x2dc61d98b6f80b6 0x16342fa4b739232 0x24fe49f852496eb 0x1d5c38085910986)) (q (w 0x4b25bbcadd1266 0x40c30287c5089a 0x2b0a226c0ff15c6 0xc0c3024b79846e) (w 0x14f40f4856096f7 0x20825bfc53716fb 0x14fc2b64b818a4a 0x77c48e4b838c02))))) (q (q (q (q (w 0x17cc4a885090a16 0x1d2c3bc856d0ae2 0xf340238482970b 0xd541a789ec970f) (w 0x2e2e36587369713 0x17725c6c6310e71 0xeba58bc591162e 0x1cd42864b8f8aaa)) (q (w 0x1cfc37f4b918cd6 0xd4c26284530a56 0x24f25c9c40d0732 0x2e0249ec45700da) (w 0x20825c0c34d06a6 0x134c57d8525098a 0x249c1c983d31046 0x26ba5cac8270912))) (q (q (w 0x121e2438a35160e 0x4b25cbc0e50e61 0x152c48e4b99861a 0x15042b64b9b8a9a) (w 0x2c7e58f8600973b 0x3fc2464b9f8b96 0x2e8e2e586009743 0x10145d2c3930911)) (q (w 0x2dfe1d38b7e974f 0x1cb62d385a90e59 0x174a5d4c2710c0d 0xbc22f4bab84e2) (w 0x2ebe27e857c975b 0x23dc58b4bb18bba 0x2c5e37e89790eb2 0x2eae3008bab0c0d)))) (q (q (q (w 0x1d34302809315fd 0x2bfe1a585c50926 0xf341aa804914b9 0xe64578853111c2) (w 0x1cf41f487e3103e 0x2bc649986e715ba 0x114a5d9c3e30af9 0x1014365818b06a2)) (q (w 0x18ac2cf817f0ce6 0x20540e284c30546 0x204c186852f0a56 0x29a430287c50a7e) (w 0x124c24b849b0e9a 0x209c3f18817103e 0x133c26e850c976b 0x1014338859f0e6a))) (q (q (w 0x12e423e837d07ca 0xd2c21985c5176a 0x1cf44b085dd036a 0x244c4c188f71336) (w 0xe644bc8add1266 0x206440b881f1046 0x2ed62b18827103a 0x208429183e30dc1)) (q (w 0x20a426184cd0b32 0x24c1d780d50126 0x20644148bb50dc3 0x2ed640d8827103a) (w 0xb3c22981111671 0x2a0c2cf822d080a 0x14ac1a581c70986 0x14fc40982df0a5e))))))) (q (q (q (q (q (q (w 0x10e43a68a690c0a 0x205c40f8493092e 0x4461cc85a70fc6 0x2ede29581dd0aa5) (w 0x130c3a18bb98a62 0xf9c1f2859f0d8e 0x11f425c8405080e 0x266c39e89610222)) (q (w 0x2b74499863b1306 0x207c1cc860d12f2 0x169c2b1882b102e 0x44437088228223) (w 0x207440c881b176a 0x2cfa370c8271056 0x56433a4bb58a7e 0x2eee37c84168ceb))) (q (q (w 0x2ef62498ae50c0d 0xd4c41084cd1701 0x2e0606a840508a6 0x18c258bc72d162d) (w 0x14bc241804d014e 0x2e1c31840a78732 0x131c2cb80a913da 0x1c9c58b853f014e)) (q (w 0x125c24a86cb0d9a 0xd4c1a783550926 0x258422984550972 0x1d644cd873d0dce) (w 0x25e456e89331306 0x205c40f882507d2 0x206c20688190fc6 0x29fe1cc8a7e962f)))) (q (q (q (w 0x114c23e83c30971 0x24cc4c1899b12c2 0xd725c3c97915ba 0xf34470835d803e) (w 0x75c1684bbf87d2 0x18140bf881305be 0x207c2d385ad14d2 0x16425e0c4930fc6)) (q (w 0x11ec2638bc108ee 0x1b443938bbf0732 0x142c28486710d96 0x207c2b6857109fe) (w 0xfa424a8497102e 0x25e43ac860d0c76 0x24343a589330dce 0x12403c89d8977f))) (q (q (w 0xd341e583d107ce 0x16242ee84fd09e2 0x208422684830826 0x14ac297834b098a) (w 0x1f8c40b881f0a7e 0x161c29384d30732 0x17740da850c889b 0x16245e1c9131783)) (q (w 0x2f164bc88f7098a 0x1b1c39a87431772 0xe6453f840b0ce2 0x14aa5dccadd0e7a) (w 0x15544118399098a 0x10345c34bc78a7e 0x2f2e19788149793 0x181c5e6c4af0695))))) (q (q (q (q (w 0x1f1440a830d179f 0x11f25e8c14b02aa 0x101429b8bd38726 0x117a5eac0d5099a) (w 0x2c444124bd7880a 0x2f6e319874697b3 0x20a45df844f162d 0x2eaa58bc819104a)) (q (w 0x2c5c29f874d088e 0x209a58bc4930b0e 0x20645ec8b1715fe 0xf942264aff9056) (w 0x258447b873d0972 0x25e456e86e70a76 0x208c21984451266 0x20a441585550696))) (q (q (w 0x1f141878602962f 0x20542ee81590b4e 0x88411484fd168e 0x1e3c2c0857d044e) (w 0x23dc25c83e307d6 0x24cc4bc8a7b12c2 0x11145294bdd9056 0x20a458b8bdc94a7)) (q (w 0x1cf4592852a962f 0x171421f839915ba 0x14fc04988230696 0x2f7e5ea8522964b) (w 0x2d1a5f0cbd114f5 0x2f825f1c2270442 0x206458b8827164a 0x2c5e40e8aff1056)))) (q (q (q (w 0x1cf42aa844d1045 0x2b74373853b11ee 0x2eaa226c93312f2 0x161c2268b2594a6) (w 0x1cec295444d9052 0x1ea4261815d054e 0x205437088ff0b3e 0x10fc30282df061a)) (q (w 0x208c1a583990b8a 0x2064414853f0126 0x1b864158827103a 0x1b8439dca530695) (w 0x125424d87c5089a 0x2bfc58b8493092e 0x1136415881d1032 0x2ee2370ca910905))) (q (q (w 0x2bfe25c83e707ca 0x177a58bc15d065d 0x2ee62858573035e 0x2c425f0c5410be1) (w 0xa8c4894be58932 0x814365817f0b5a 0x15b42b8850b0a12 0x125c550863707d2)) (q (w 0xf042264be7892a 0x20525f4cbe508ea 0x103422a8beb96aa 0x2eac29f8bbf17ce) (w 0x2fa41a487010b0e 0xfa449989611636 0x2f944158b110926 0x207c40b87e31052)))))) (q (q (q (q (q (w 0x2f963a1854e977f 0xd945f3c51509e1 0x20ac2aa8bdc97d3 0x2fb627e8a1897bb) (w 0x16a45f7c5dd0be2 0x26444bc88f717ba 0x258425c83e315ba 0x15240bf4bdd9266)) (q (w 0x17c42fa825d036a 0x16a453c86cb0bba 0x208c53f8aff0816 0x12e41f383e517ba) (w 0x2b744b088f71322 0x205c40f893312f2 0x2efc41288290fc6 0x59457e87a895ff))) (q (q (w 0xf8c1f5878f02c2 0x2fa422681430982 0x15545e384d31042 0x20ac2c384750782) (w 0x2bf6414893312c2 0x11345e3c3491755 0x2fc6415814317bb 0xfac3c7816117b9)) (q (w 0x20ac1e08bf10982 0x16045528ac497bb 0xf8c1f5878f158b 0x2f743d4814f0982) (w 0x25842c3847515fa 0x208a57ec8291266 0x205c29f8555014e 0x2b143d440a78fc6)))) (q (q (q (w 0xf8c1f5878f02c2 0x2f1c22681430982 0xd541a786cd014e 0x206c206845508a6) (w 0x1afc47b873d15fa 0x2b74380853b12c2 0x207c499860d12f2 0x161c23a83c1102e)) (q (w 0x125424b84931052 0x1264415849b0f8a 0x29e5df882515fe 0x1334562c36509e1) (w 0x2bfe1cc882295fb 0x105a5dfc4cd17d1 0xe142be4bc7815e 0xe342bf4bdd8712))) (q (q (w 0x2efc0494bf18b02 0x2aec5e3847c97e7 0xf341ae83ca978f 0x2fd6114858286bb) (w 0x5fc17a8bf7902a 0xf0c27184fd0a0e 0x1bcc3938bc70992 0xfac1a386cb0f1e)) (q (w 0x16d42d983e307ca 0x25842f885f70972 0x24cc518899b1322 0x20841bb897915ba) (w 0x15545f980931056 0x1f8c40b881f0a4e 0x2f1e29f844f104e 0x1ea25fcc4330695))))) (q (q (q (q (w 0x2fe40a78bfb88ce 0x2bc1f383e51776 0x266c4b084810972 0x29fc56e893314f6) (w 0x207c5e388230732 0x2f7a5e3c44f102e 0x266c4b084b907c6 0x20a45e38add1266)) (q (w 0x2c4441280a7104e 0xf8c1c7857c97bf 0x2f7c49989610972 0x29c5888825178e) (w 0x10dc5d84bdf9052 0xf8c1f383e51776 0x258424084b9015e 0x2b7449988f71336))) (q (q (w 0x208c1cc8a7f12f2 0x207c2278bc717be 0x20940538829102e 0x13345944a7f9622) (w 0x120402383d09763 0x13a401089ed0c46 0x1fe439384c908ae 0x258425c83e50d96)) (q (w 0x260c518899b0dce 0x103c4bc8add1266 0x27b61a98b87080e 0xddc5d88bbb9042) (w 0x149c2aa80930692 0x209c3f18817103e 0x10145888825014e 0x2f1e53f881b170e)))) (q (q (q (w 0xd5422b801b07a1 0xf9c1f28a5d17bf 0x120429784b9009a 0x266c39e86e712c2) (w 0x25e456e89331306 0x14fc5e388230732 0x206c5c387e3103e 0x13344104bc794fe)) (q (w 0x3541bb83af13da 0x1f8c40b881f0a4e 0x101441384750782 0xd4c0c549ed970e) (w 0x1345fec3d10a62 0x1c9c5ef8623008e 0xf9c1f286cb0ff2 0x1b9c4b084810972))) (q (q (w 0x24cc4c1899b0e7a 0x208c1cc897915ba 0x103c2038bc713da 0x207c53f881b170e) (w 0x27b605387e3102e 0x14da53fc8fd1045 0x2bf40494bc7899a 0x1b441ae83991046)) (q (w 0x15b427e85090ce2 0x113c40b881f0a7e 0x13341d74afd9042 0xd7457f83c117ff) (w 0x11d4414882115fa 0x1b4441283e9089e 0x2bf640b881f0ce2 0x2bfe2f1825f0b75))))))))) (q (q (q (q (q (q (q (q (w 0x1d8457e84ff1212 0x2c6c2268377068e 0x23dc37389610c6e 0xfa44bc89331542) (w 0xf0440b881f104a 0x125424b84751052 0x29c41389ed0932 0x2c6e20e859e95fb)) (q (w 0x130c5f4834b088e 0x2fcc41183990a56 0x66427c4bf38a7e 0x145c4f483651803) (w 0x17145a389130696 0xc44186830f0b4e 0x1cf45f986070e9a 0x126c3e2849315ba))) (q (q (w 0x209c41484991056 0x2fce4f68afd014e 0x177258dc5c51635 0xc345e54aff95fe) (w 0x169c2dd860504c6 0x183435f882b1226 0x20541538bfa9797 0x300e186833497f7)) (q (w 0xa4c5fd81650452 0xfac25b878f1796 0x1d8457f84df0796 0x2c6c1a58377068e) (w 0x208c26783990a56 0x205c40f853f0aaa 0x125424b8493104e 0x1264415849b0f8a)))) (q (q (q (w 0x2b7439e897911ee 0x2f2e41089330dce 0x20a40a18bfb0899 0xcc41f18a4e889b) (w 0x177427e844d0982 0xc342d388151226 0x2f2c303874d05be 0x24cc35f88f712c2)) (q (w 0x2bf45f9860d12f2 0x124c23a88290782 0x1264415849b0f8a 0x2382226c0a713da) (w 0x29fa527c45308ee 0x209c410818b15e2 0x205c40f86cb0e4e 0x1d8457f84fd06a6))) (q (q (w 0x293c1a6834f068e 0x24cc4c188f70dce 0x125c40b881f12f2 0x1e0253fc4950932) (w 0x1c9c36583770222 0xe6429584c30316 0x207c29f85551046 0x125424b83c1102e)) (q (w 0x208441384991056 0x113440d8a7f104a 0x23dc41480a713da 0x44656e873d12f2) (w 0x145c4f48bdd1801 0x17145a389130696 0xc44186830f0b4e 0x124c08886070e9a))))) (q (q (q (q (w 0x20ac413849b0f8a 0x29fc41288210932 0x29c4f6844d1036 0x14bc41141119052) (w 0x1e12578c53f0aaa 0x2bc43038bbd05be 0xf441f38a5d0092 0x11dc23c8bdf0796)) (q (w 0x260c39e86e708a6 0x25e456e89330c76 0x209408883530c1a 0x207c226881b14fe) (w 0x125c24988290fc6 0x29c4f684991056 0x4461b284f8814f 0x2a2a226c5c70b41))) (q (q (w 0x27b61e087858aaa 0x6ac00b827d0325 0xe0c1e784e70bc6 0x19ec1a383e70a0a) (w 0x23dc5188817103e 0x5fc17a8bea8357 0x6d4282825d0d96 0x16a453c85dd0be6)) (q (w 0x12840d586f30832 0x207c29f89ed1056 0x124c40e87e3102e 0x1b9c56e899111ee) (w 0x2ac21a84051266 0x25e44c1845308ae 0xedc1e5438386a6 0x2f8c20044e78776)))) (q (q (q (w 0x2eac1a4857d0afe 0x169c13885dd09fa 0x19ee41486070c02 0x1e3c02580730c61) (w 0xf8c1fe83cf0796 0x1ce3f188170afa 0x29fe26e83e30a45 0xf2c025801b0c61)) (q (w 0x1cc53f4afd879e 0x115c22980ab15fa 0x205c3f1881b06a6 0x177427e85050d9a) (w 0x161c33d882b0b52 0x139c0d586f30832 0x115c21a80ab0706 0x260c47b86e708a6))) (q (q (w 0x207c1a989791266 0x29c41483c1102e 0x244a039c81b0926 0x14340be81b50b76) (w 0x1b2c39a876315fe 0x5f64bc88f70ce2 0xd341e18b3f09e1 0xd2c22981ab8a2a)) (q (w 0x207c0be8433086a 0x260c4108563102e 0xe0e56e873d12f2 0x95417982a502fd) (w 0x20545a383310666 0x207c1008229044e 0x162c29645bb8fc6 0xa9410781d7059a)))))) (q (q (q (q (q (w 0xc1c40988150662 0x169c30282df05fe 0x145c2ee85e3168e 0x129c2dd858309fa) (w 0x1b1c36586890e16 0x124c40b881f0ce2 0x16ee2f5878f0ac6 0x114c28a834d09e1)) (q (w 0x29fe21984350696 0xe0c2c384d30b76 0x17ac2ad85551046 0x183431d86bf1042) (w 0x1cf44bc88f71306 0xe0e1f1853f15ba 0x2aa45d88b4511f9 0x10622ddc3490a2a))) (q (q (w 0x2cfe22984570156 0x24c411852b0786 0x2084413818b0b76 0x29e22ddc3e30a7e) (w 0x1bc42dd85a91782 0x1b2c3fc87350e4e 0xe0c415849d0ce2 0xf9c1f283eb096e)) (q (w 0x29c4148817103e 0x260c03985631036 0x2b7439e897911ee 0xd2c21089ec8707) (w 0x205c40f817d06ee 0x16ee41385eb0ac6 0x14ac1ce80df0c5d 0x13c428684c30e6e)))) (q (q (q (w 0x1454011834d036a 0x115422989130bba 0xd0c21a84390696 0x1f8c40b85bb0866) (w 0x260c41085630926 0x2b7439e897911ee 0xd0e2aa88230a7e 0x114c22b841115f9)) (q (w 0x1c2c38886c7069e 0x134c53f850d894e 0x205c40f83430b0e 0x260c410881d0fc6) (w 0x15542f586e712f2 0x24cc4b084c10296 0x1d7c27e8afe8687 0x20840c5867309e2))) (q (q (w 0x2e345e245bb8986 0x4dc22a47118822 0xd3402485bb0e22 0xf345ef8af10a56) (w 0xd041a283b709ce 0x17ac2aa88230686 0x260c2b187e3102e 0x2b7439e897911ee)) (q (w 0x2584260853f0dce 0x2bf437b43439266 0x114c22b80ab0832 0x208c5d2852a8e23) (w 0x23dc2028a93099a 0x207456e873d12f2 0x23f23afc34d104e 0x14aa4f6c0930a2a))))) (q (q (q (q (w 0x18c44f68823073a 0x62c3af845501be 0xd5436586cd0e4e 0x209c388834d069e) (w 0x20843f18817103e 0x2b7439e89791306 0x29fe29f89330dce 0xc9c40a8a1f0669)) (q (w 0x29e42f9829305be 0x128424e8a7f0b52 0x13040a183431056 0x124c05388290706) (w 0x2b744c880731036 0xd0e29f893312c2 0xf0c4f6852b1045 0x1bc40c58b3f069a))) (q (q (w 0xf9c36587f90e4e 0x14fc4108817103e 0xd3c3884383904e 0x17bc19849ed87ce) (w 0x80411485dd102a 0x1e3c2be858109fa 0x1afc1f183eb096e 0x29fe4bc88f70c1a)) (q (w 0x2a4e4bc88f71785 0x2f1c411839d1661 0x115409b83cd0726 0x130454985ed0ebe) (w 0x62c59f835514fe 0x5f439a87270de2 0x19c436586cd0ff2 0x20842b18493103e)))) (q (q (q (w 0x1b9c4f6882712c2 0x1f8c4bc89831266 0x1d7c22a4a7f902e 0xf341a681370b76) (w 0xeec1db84e70982 0x124c53f84a1077e 0x25e447b89831042 0x1d7e49989610dce)) (q (w 0x29fe33887351525 0x130422b8137079d 0x16a453f83e7069e 0x161c33d882b0942) (w 0xf0440b881f0ebe 0x206c24980a71052 0x23dc4c180730ac6 0x24cc4b086e712f2))) (q (q (w 0x6dc5a3475f8686 0x15fc188830f09f2 0x1774303834d09fa 0x10e43e2882b08a6) (w 0x1d7c24f849d086a 0x25e44c188f70686 0x208440d84931052 0x2f7447e407380e6)) (q (w 0x17145a3834b0a2e 0x18044ca81e704e2 0x123a138c5550c0e 0x2cfa1a1c119075a) (w 0xddc1a3475f8df2 0x2cfc20286f301aa 0x209c40b881f08a6 0xd2c21080d49663))))))) (q (q (q (q (q (q (w 0x2ace5598814968b 0x2e3633887351785 0x15342b881df0be5 0x131c2c9825702fe) (w 0x177428486cb0e4e 0x1d642d48a791772 0x2b744c8897911ee 0x17722a6caa10c6e)) (q (w 0x23f25dcc56d0bda 0x15344138b31069a 0x1f8c40b881f0a4e 0x2f0641089791306) (w 0xca412e81df05f1 0x16a453c85f3170a 0x5fc4a881c885f3 0x2bec296839d03ae))) (q (q (w 0x15042b882f90316 0x205c40f8bc11046 0x264439e890d0fc6 0x2094550863715ba) (w 0x1a0c35784ff0e4e 0x142c28486c70d96 0x128424e8bb909fa 0x23dc40b881f094a)) (q (w 0x1304550863712f2 0x20941f4893312c2 0xca46018814970b 0xefc194c5710402) (w 0x52c3e2850d1773 0x1f8c40b881f0526 0x2f06415814307d2 0x205c40f814b0a19)))) (q (q (q (w 0xc3c5a3450d8fc6 0x169c39686050ab2 0x2f2e08b89ae978b 0x204427c81991789) (w 0x4dc22a858d0506 0x139c3e283cd069a 0x143424984a3076e 0x2f0448985e309fa)) (q (w 0x23dc4c1860d0d46 0x2a8431b86e712f2 0xfa449989610982 0xe3c2784bc59056) (w 0x1c44266834d1702 0x1f8c40b8bc5104e 0x24cc37389791306 0x1cc5c2882507d2))) (q (q (w 0x2e0605388291036 0x14ac09b858908a9 0x14341df83b7079a 0x25e44c18bc11226) (w 0x18dc3738add0e7a 0x24cc4b084c11542 0x1c2c253450d87d2 0x16ec295470b8d8e)) (q (w 0x52c38583bf076e 0x167a2ddc817103e 0xd342dd4bc1880a 0x208c28689ed0e22) (w 0x1f8c40b88211702 0x1cf44bc88f71306 0x258426086e715ba 0x2e1441283e91266))))) (q (q (q (q (w 0x29c414881b00e6 0x114c2c487108a1b 0x13741a989090e5e 0x20a43f188170a1a) (w 0x260c1f4881b014e 0x24cc373897911ee 0x13c2286c073104a 0x20522ddc5910986)) (q (w 0x10d422a8b55120e 0x24cc4c189610a1a 0x1cc41283e912f2 0x2c420a40739036) (w 0x352286c5930b22 0x13e25c0c427177e 0x45c4d7836f1472 0x2734244848d075a))) (q (q (w 0x10a408c89ae970b 0xdbc5e2c489091e 0xe4c5c284d309e2 0xf9c27e837b0796) (w 0x16a453f85dd06ee 0x23dc40b881f0b0e 0x158c49986e712f2 0x3ac22f4b8589ba)) (q (w 0x109c5c08a8a97c7 0x20a41e08b85104e 0x29c40e80730926 0x12943e2849d0942) (w 0x17cc0f183309703 0x2fdc151817f05ea 0xf8c1f584b70f1e 0xe925c2c7e3103e)))) (q (q (q (w 0x2fae1e783cb0096 0x2e1428684df098a 0x1b2c3fc86dd0de2 0x13f428385050d8e) (w 0x207c53c85a90bba 0x1d6430686bf102e 0x2b744c8897911ee 0x127425089330dce)) (q (w 0x2fce47f87a8970b 0x4ec03b863101a2 0xf9c25b86cd027a 0x12843f18817103e) (w 0x1ea25fbc015093a 0xf2c0a7834d17c6 0x45c4d78bf70982 0x12341c980ff00be))) (q (q (w 0x1f1424984270912 0x2e144124be3894a 0x207c1f383e914fe 0x16a424e84a1102e) (w 0x2e045c2882094ff 0x2f8c413844f1052 0x24bc49986e712c2 0x29c40e80730c1a)) (q (w 0x1abc17c85709703 0x14242a686c70a82 0x13045c088251212 0x209c2d485dd14fe) (w 0x1294250849d17c6 0x20a43f18817103e 0x1cc22780a7103a 0x23dc306892f121a)))))) (q (q (q (q (q (w 0x1b9c56e899112f2 0x2a8431b893312c2 0x13041e2813c85f3 0x123c38580ff0296) (w 0x14ac2d58393072e 0x2fa441084c50b22 0x101420d834b06ee 0x155441184d31516)) (q (w 0x205c40f867b0a7e 0x1cc24988290782 0x23dc3ac860d125e 0x258456e873d12f2) (w 0x207417c882b1266 0x1c2a2a6c587014e 0x14240a587c51772 0x207c48985dd0526))) (q (q (w 0x18dc4bc88f7102e 0x13040a1882b1542 0xd72357c93312c2 0x8140bf84ff0d9e) (w 0x1c2c18683b7102a 0x142c284814b0f8a 0x181429f856d0ae2 0x1abc2d385ad0e5a)) (q (w 0x124c3f18817103e 0x20ac55086370dce 0x24cc4b083e90982 0xa4c29f832886bb) (w 0x127c4ee8bab0f8a 0x13040a1835d0866 0x161c2a6882507d2 0x1cc22784931052)))) (q (q (q (w 0x24cc4b0897911ee 0xbe44158aa10c6e 0x25645454329814e 0x1d8c57f835d89fa) (w 0x124c40b881f0d96 0x1772284c82b103a 0x2094284843906ba 0xf8c1f383e907ca)) (q (w 0x20ac24988290782 0xd7640e8827084e 0x14263f280eb15ad 0x13041e5834d08be) (w 0x12341c9805f06ba 0xca441384270912 0x23dc373896105f2 0x1cc24989791266))) (q (q (w 0x14aa039c0a7103a 0xcd217cc3bf076e 0xca616f88150452 0x16a42fa8aad0526) (w 0xc0c409435d94f2 0x169c3188605038e 0x205c40f8b8d0d9a 0x14542dd43038fc6)) (q (w 0xc0c21985ab0696 0xf0c410852f01be 0x11541a6835306aa 0x2a2c3e2840508a6) (w 0x14fc2aa88230296 0x1e3c1ae882b0cf6 0x12e41f383e507d6 0x1cf44c889610286))))) (q (q (q (q (w 0x29ec4c1875911ee 0xf044bc8add1266 0x206c053881d1052 0x161c0398b11104a) (w 0x142e2568ad48607 0xfac3c7835d1056 0x26444b081430972 0x2b744998a7b11ee)) (q (w 0x2074414830312f2 0x1cc5888825014e 0xd7631987388607 0x9740da83771721) (w 0x17742f0878103ca 0x1f8c40f85f10bea 0x2d122a6c8211052 0x2cc233dc8fd0a2a))) (q (q (w 0x19ec2a6834d0b66 0x206c40e8829099a 0x15364128821104e 0x1ce42a4825d0c65) (w 0x17c42fa85dd036a 0x25e447b89131526 0x205233dcadd1322 0x13f411485e3054a)) (q (w 0x15240bf857d0b02 0x62c59f83c30a56 0x1b2c3fc87270de2 0x19ec2da85b30706) (w 0x205c40f854d1046 0x29c41483c10fc6 0xc0c58888251036 0x1cf44bc88f71306)))) (q (q (q (w 0xf9c1f18add1322 0x12e41f5878f07ca 0x1536039893312c2 0x17d414983270651) (w 0x50c56e89911226 0xca42d9875e8653 0x205c40f854d06a6 0x209440d80a71052)) (q (w 0x260c53d83031622 0x1e3c1f283e712f2 0x24cc4b084b907d6 0x287c2c1432980e6) (w 0x23dc2ee84fd0a9b 0x14fc0d5467b92f2 0x10dc30084530696 0x10cc411867b0b4e))) (q (q (w 0x207c410817d04e2 0x260c53d8827102e 0xf8c56e873d12f2 0x258425c83e507ce) (w 0x2c44412882b1266 0x4dc5d283d082fb 0xd4c2298457080a 0x25e44c18a7b02fa)) (q (w 0x20ac28589330dce 0x206c1818a7b0652 0x1cc053881d1052 0x5f60a78bf2814f) (w 0x6ae51781190969 0x1cc138c17d14f5 0x257c25e4073814e 0x258c25e40a78bea)))))))) (q (q (q (q (q (q (q (w 0x2ec41a480d48607 0x299c14784f88653 0x6aa285c3650a2a 0x109c06a83ad0692) (w 0x19ee2d48be08357 0x1f12357c119145d 0x2df45e346cf82b2 0xe242794781899a)) (q (w 0x2c3c25e47e589f6 0x29fe5d784e292bf 0x2cb233ac2e50ce9 0x2a4e08d87c5094a) (w 0x2bfa556c07713b1 0x1d1c3b28551068a 0x78c0d7825f0c66 0x23dc2b989090bc6))) (q (q (w 0x19fc38d87190c6e 0x4ea2a8c4ff0972 0xe3c4ac4ad78d3a 0xc5440a4b0f8716) (w 0x123c05e8430965b 0x20540a4833096fb 0x3fc4c04b81862e 0x26aa5c2c48d0b46)) (q (w 0xe1c47e4ba585ce 0xa841538ab2975f 0xd4c2294ab38f52 0x2ee620284529763) (w 0x2aa22a5c54b0ad9 0x23dc5f74bc78a2a 0xe4c2474be19322 0x2f41d8848e97c7)))) (q (q (q (w 0xec65458431001a 0xcba5f7c5a71225 0xd2a4fec91313fa 0x25842604bf388d6) (w 0x2fee1f4891697ef 0x1ea45f9c46d17e5 0xd2a602c14f1807 0x11941a54c078956)) (q (w 0xa4c2d385e89813 0x1afc4c8832f0bea 0xf8c25f87210e2e 0x1a0c0e546b78d6e) (w 0x144c35b46838cda 0x302e48a84be8d6f 0xfa4412851d12b1 0x2e2c2874c0d87c6))) (q (q (w 0x303e2f6852a9717 0x27ea608c0350341 0x123424784050726 0x13cc60884f093f7) (w 0xfa45a988249823 0x124c53d4c1387c6 0x26bc2148a5a982b 0x305e27884f3006a)) (q (w 0x305c299895b0af9 0x144c246848f075a 0x305e230834a92b7 0x13cc01a8a5b070e) (w 0xa4c2f44c1989e2 0x239440a84470666 0x15fc2be82010452 0x287c26089630a66))))) (q (q (q (q (w 0x10c260dc5330afe 0x122405e843f1812 0x14cc5d98c1a9813 0x3fc377878f1812) (w 0xf04289895b1832 0x3014260495b80e6 0x256c41283e91767 0x256e499896100e6)) (q (w 0x302620880df08b1 0x2ab260dc51d0695 0xf4420483e707ca 0x2f7c60484530796) (w 0x119460b4aad86a6 0x2ab45d38452982f 0x207c60b881b06a6 0x208441387e3102e))) (q (q (w 0x2a844c1896512b6 0x256e40e807312f2 0x13c25d3c05d03a1 0x14645624c1d8a32) (w 0x307e24e84b8958b 0x2c5627883871629 0x26e216ec2dd174d 0x111425e834b143e)) (q (w 0x2f64249893312c2 0x12224adc95b0926 0x26f43034b7d96fa 0x25845d949bd8ab2) (w 0x2e9e03983e91266 0x2a54390877d1029 0x7ac1f18b470982 0x17345e882df0402)))) (q (q (q (w 0x2c3c303857f0afa 0x1df62aa89ff0a26 0x123c4de82dd0a79 0x26f6173832e85bb) (w 0x12325c5c1b31715 0xb9c1984bb3822e 0x30662898c1897b3 0x308626980730782)) (q (w 0x1d2c2b684fd1629 0x53c3d48469121a 0x308e1f480730782 0x3084412854117f6) (w 0x3086415882309a6 0x7242d882330b25 0x1f8c40f86870c66 0x12742d785f08b63))) (q (q (w 0x75c28185b10d9a 0x2afc296856d0ae2 0xfa42a0839d072e 0x205c40f882515f6) (w 0x24343bc874b098a 0x2b7439e89790eb2 0x303c28643979046 0x1bc459783530786)) (q (w 0x127436587f90e6e 0x130453d83e707ca 0x28c44868715098a 0x2b7439e89790eb2) (w 0xd4c5aa84568b5f 0x1ea440a84691036 0x158c2d7814f02aa 0x20844998701072e)))))) (q (q (q (q (q (w 0x205c40f882b1842 0x208c41380730bb2 0x1b9c556439792b6 0xc3430345af8e02) (w 0x308c40a87c50a7e 0xfa426089070296 0x13f42f28b828b63 0x173415585e8955b)) (q (w 0x209448a85b09707 0x16c603983c11832 0x840c9862f0cf9 0x2b4422b839d035a) (w 0x16bc27184e91812 0x1f8c40b881f06a6 0x1b320d6c701098a 0x305c40d45af886a))) (q (q (w 0x25e451881ad1813 0xe5c2d888211266 0x208c269882700e6 0x304c584439792b6) (w 0x206a2d8c49300e6 0x53c0d687a908d2 0x24cc4bc8a7b1462 0x209c03985b11042)) (q (w 0x30520d6c4931046 0x6b425687c50296 0x6b640e895b072e 0xbfe2e682ff0c09) (w 0x20543d48aa31021 0x2d1c5b582bd055a 0x72634081c8872f 0x16c64bc87590b21)))) (q (q (q (w 0x1a062b684fd09e1 0x15644adc3110c0d 0x303e2e68b469547 0xaf43d480db1021) (w 0xc445a34c13855a 0x104c3184c15861e 0x1b3440986e1038e 0x207c24b8495177a)) (q (w 0x14fc29887e3102e 0x102c5b244138a56 0x1cc5e48c088817 0x1b860d68499104e) (w 0x18125b2c0cf0275 0x124c24d87c5182a 0x126c55187c49793 0x30543054aa38926))) (q (q (w 0x126c29f87c51813 0xfa4588856d0926 0x146c48688250e96 0x6b427e85e50a26) (w 0x306603986e11056 0x20944ac8a3d0ef9 0x20ac60c8073174e 0x305c03946e18dc2)) (q (w 0x30641e08b148efb 0x160a370c6e109a6 0x1df43704ba787c6 0x30662068bb08dc3) (w 0x1c0460c877d1035 0x6b437088211266 0x1e2460c41ad904e 0x2c5422d80d48dc3))))) (q (q (q (q (w 0x308647e84cd070e 0x287c611c3e30b01 0x1692612c4bd0972 0x24c5ff4c27885a) (w 0x280c59045198a32 0x1612614c09317ff 0xb9c35b4c2b8442 0x30b61c58bc68d6f)) (q (w 0x2ec14482db0499 0x30be2f485a304ce 0x2fda618c0d70275 0x2ab43e287530296) (w 0x146c4128c1507d2 0x53c37a47538a26 0x2ab603984690f52 0xf441f383e5129d))) (q (q (w 0xe6425c8bdf1576 0x1b9c380853b06a6 0x24cc41088230e2a 0xe3c28980d5121a) (w 0x6b403987e3103e 0x2e1c2028b11104a 0x253e24c8aad1036 0x35461083771775)) (q (w 0x1f8c40b881f0a4e 0x10140d685870782 0x1c9c5fe4bbb970e 0x2974365804d008e) (w 0x2f7c55d83e707ca 0x1c0429d873d0972 0x24cc56e87150dce 0x2eec4118399121a)))) (q (q (q (w 0x206c5c38407129e 0x205c40f8499155a 0x253e0d685870fc6 0x2e72556cb451039) (w 0x2ee42cf4b8787d2 0x144c41084cf06a6 0x1d2c3808b87104a 0x2ab4411890d1266)) (q (w 0x1cc27e838f0bca 0x1df440d81ad129e 0x1c0424e8710955b 0xd4c4998b110dce) (w 0x3643d44b9d87d2 0x115c20280d508da 0x20841a9878908a6 0x6b403983c11842))) (q (q (w 0x1e26556877d1036 0x15c425089ed1715 0x2e1c5ce8b11183e 0x1d2c38a83e90a82) (w 0x24cc38086e7121a 0x17a4157877e93db 0x10142cc87a908aa 0x13042498a8b029e)) (q (w 0xabe40e83c10972 0xf942be8bf90705 0x30b458a82af07c6 0x206c2c383c11042) (w 0xe0e60f8710855f 0x24343bc8a190be1 0x12743af477f87c6 0xe0c1f383e50efe))))))) (q (q (q (w 0x114c202859f0b4e 0xabc26e8353099e 0x1c0439e89ed104a 0x24cc56e87150dce) (w 0x2ab43c48823121a 0x20ac4a7877d1036 0x17643f18817103e 0xabe03981ad0b0e)) (q (w 0x1bfc261891f09c5 0xd4c05f84530b42 0x2084202843f085e 0x13f41c7851901aa) (w 0xe0e40d85bf0782 0x2eec3738701149d 0x308441083531266 0x1cc15784750706))) (q (q (w 0x1df440d83c1035a 0x124c4ff88248a33 0x16fc1c18bbb0a32 0x206c0d682af00e6) (w 0x2faa1c1c4750efa 0x2bf438886df068a 0x1c5406989971312 0xe5a069c4b9131e)) (q (w 0x2c84302855904de 0x20841a980d30926 0x30343d485e91842 0x2074614846d071e) (w 0x149c3be881b0706 0x161c1e087e3102e 0x6b415780730b7e 0x1a7)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1116972981198831736),(31,92368641532038),(57,136351119835215),(73,1094505017351143598),(83,4722929496600915443744),(105,129204294254671),(106,1094503916161794222),(122,3022976),(136,1044962121573015718),(143,986403780672577675),(173,193521629995025),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,124804368777350),(190,14429831201),(191,14905419600110310195234),(192,95117554827398),(193,99515601338502),(197,194621209362531),(201,1324087979945549830),(202,1324114368224616454),(205,68311392898444387619962934),(208,819750800968704134),(209,1035927981128999046),(213,623995230714338377843613221003),(214,133052584951887),(228,1751932143837470730),(229,1342130966025822218),(232,837765199746654346),(233,1053944579064430763),(234,1053944578930204810),(286,11289668611578937106450),(287,11289920813158069854226),(288,11289920815357093109778),(294,837769598330101906),(295,1089973376620331187),(296,1089973376486105234),(297,1089973376620322962),(306,126034796609696959604080660),(312,118209177976924),(343,138550143090767),(366,76473229078274415552708782),(380,1630361895557636173),(383,1139547609687875765),(385,176480206946336),(404,76171477315286115515252910),(406,11806479192865622130736),(417,1058466873409249419),(419,14794739153262386675778),(428,12027664488512367419398),(429,12027736546106405347334),(430,13318999609771288756258),(441,1396163716999209010),(464,12175256455500821782538),(465,12175328513094859710474),(466,12175328519691929477130),(471,1062978719844090062),(472,73148646153823890047664334),(517,2332724719933924086383570313297926),(521,33801262269150900209618390706170380411448702074886),(522,12470404365078758055954),(523,12470512451469814947858),(524,12470512453668838203410),(550,1139544311555596466),(579,66196474086762586370695314),(596,1139544861982810325),(611,194620672491619),(612,194621209395299),(613,136355079839911),(615,15705358563),(616,16242229475),(617,16242262243),(627,1504253408134668358),(644,968369587530842145),(645,8892371093253520957623),(646,916177787583101432530488442964),(647,13282196222757367775272),(648,13282196226605859799080),(657,9150670557827942711496),(658,9150666051479267770566),(669,3514715),(677,111225898334040836526440525),(678,1085495067505180705),(679,13429734148749316948012),(680,174245177351909006016152573797438061150242),(681,13429788193594314162220),(727,123314123368387317909225538),(728,576524531696156754),(732,13724918087124272185396),(733,111834198644043773251575890),(734,13724936103172250435636),(766,136355885326525),(774,3539072),(785,14351864145614343323654),(786,8486466158039661658246),(787,14499438098204019736582),(788,14647012050793696149510),(789,14315123789751604543522),(790,2312442300355490579888528234397714),(791,14942159955973048975366),(792,15089733908562725388294),(793,15089887040847405711394),(794,3449143),(795,3481969),(796,3514655),(797,3547451),(798,1860050425496748114),(799,3350793),(803,3481873),(804,3547409),(809,3449113),(810,3514649),(811,3547417),(813,3514653),(814,3547421),(815,3383583),(819,963869287847886934),(820,2351232),(821,14499591230488700059682),(822,14647165183078376472610),(823,14794739135668052885538),(824,14499591248083033849922),(825,3187043),(826,414366903805804573),(827,3186983),(829,940873120095347694268727517276),(831,508966138500841552),(832,911193692718942731579859763280),(833,262473513392650549699564290058),(835,3350827),(838,3350833),(839,3186995),(842,3350835),(843,3187015),(844,2892087),(846,1292603467974180896),(847,576511335945879578),(849,3547447),(851,3383611),(852,3416379),(854,576493741612089370),(855,8966104026352293486731),(857,1089951383434608754),(859,5050916748228390501083606751338528),(863,3547457),(864,3219787),(865,13097638698481107927106),(866,3252579),(867,14647165200672710262850),(868,3285329),(869,14942313105852063088706),(870,15052993570294320398402),(871,95667981131809),(873,3318099),(875,3318109),(876,3187019),(877,1080944184179867760),(880,4722884453457749270607),(881,2810191),(882,38689020698826112739049498),(883,3514703),(887,70374045990929),(888,3187027),(890,8389353504),(892,12507342888122402275394),(894,8855473078960982532212),(896,3514711),(898,3383643),(899,38689020838441000393728050),(900,38690238328053464582848541),(901,2515266406971510306941989988876316),(903,133606434996398),(905,116007067377734),(910,108207716328588271648784454),(911,9150666050926021705844),(913,114363102478407),(914,1292566082363998234),(917,1121528814205984976),(918,8707854090374562619507),(919,72544035462848368903733318),(920,11677417526),(925,16980476104),(926,3416427),(927,3481963),(932,1099011915446534354),(934,1099008063128182875),(935,576522881959002192),(936,810746350761476242),(937,5132066194291889115845591127031887),(938,8634112159971199967296),(939,3416435),(940,3449203),(947,96718788228419618752167965),(950,3088737),(951,73753441132045579415355603),(954,20106703344301110340738612848971055138),(955,2629760),(957,576529479028670524),(960,9298253519816232853706),(961,1288072926284955665),(962,76473450488742895968469198),(963,837771247731761298),(965,576522881958805552),(1010,127008761258150),(1012,819735405792378934),(1014,837749804301860922),(1016,864771402066083904),(1020,14315123807345938333762),(1022,981864992377716826),(1026,11326598117525976858630),(1028,1414163272303001629),(1030,1414166021082071069),(1135,864786793550454801),(1136,1504264403250921542),(1137,196819561537571),(1138,1736913),(1139,113813011112078),(1140,3383655),(1141,2629919),(1142,176473763954710),(1143,8634062630277010899082),(1144,1288079525166710806),(1145,86447346669393527330840598),(1146,38688024556625685391785998),(1147,3449209),(1148,3088705),(1149,136353670635672),(1150,1094503917638443206),(1151,1761433),(1152,3088671),(1153,207266532425760),(1154,4722911482201600622624),(1155,23622975553),(1156,1693419988130340967),(1157,2892063),(1158,3383424),(1159,3088695),(1160,96721149902591346377883680),(1161,70376865300536),(1162,2891904),(1163,8590589984),(1164,8486466158589753508040),(1165,1693419988129865753),(1166,2028448957264014187371642338213922),(1167,3481959),(1168,1914086473058533414),(1169,70376865202232),(1170,576527280542457959),(1171,1058466873409683663),(1172,116562125701262),(1173,157233853964302),(1174,116562259992721),(1175,3547423),(1176,1080983767806247005),(1177,3506304),(1178,113813010628679),(1179,10551947485560669921312),(1180,10551947485561072607287),(1181,8855139778499468304443),(1182,12618509808945118494735),(1183,846825949127493826192576536658),(1184,932355637073027214),(1185,1288079525166710798),(1186,1288079525569585166),(1187,1855549572299366432),(1188,576493191252230170),(1189,282280554095039643588122443794),(1190,11437526296992653131814),(1192,14020088512500382261301),(1193,193521630052369),(1194,2629947),(1195,4611978784842518511658),(1196,1139543212648366288),(1197,1139540462862180509),(1198,1139547611231568050),(1199,4722780861869622296598),(1200,3514721),(1201,2892097),(1202,3481935),(1203,105563317870616),(1204,105563586306076),(1205,262466865186225991416331452422),(1206,4722780864068645552154),(1207,2842939),(1208,2580767),(1209,105565599572026),(1210,119859653386330),(1211,1040449725382910154),(1212,3440768),(1213,3383607),(1214,4464634519132641361952),(1215,2629943),(1216,1414228693312036890),(1217,3449175),(1218,2810143),(1219,391851652635901974),(1220,3383639),(1221,1292563883072307222),(1222,9150548936445525671993),(1224,3416445),(1225,1139547611231699122),(1226,1094504467595583658),(1227,3383631),(1228,2892111),(1229,3416411),(1230,968388282987126926),(1231,184170345349134),(1232,16644571265),(1233,1085494517078237350),(1234,1085494517078286505),(1235,990912328639307915),(1236,1134992872366907451),(1237,576496490458251296),(1238,13208413754460270542886),(1239,95667310641286),(1240,132505111175335),(1241,9150670557827942449320),(1242,1035930179346415643),(1243,70370891841550),(1244,16174882992),(1245,1080977723311128718),(1246,96718788498638895130804256),(1247,131955691233424),(1248,3383659),(1249,1040445877024571527),(1250,8634058125027579117706),(1251,3383667),(1252,968388282986643591),(1253,7084382987553988771984),(1254,120410953375944),(1255,3039543),(1256,968387732895285383),(1257,15200693644017011580984),(1258,113812742193233),(1259,1445688469694595098),(1260,2028448957264014187361744988487686),(1261,2028404384168011861222355525255174),(1262,13872528070710057934904),(1263,9150639008432972570679),(1264,936862532081139847),(1265,13651153631026661179442),(1266,1116976274834137143),(1267,1445688469694529562),(1268,864791195691196473),(1269,132505379938511),(1271,12282347584),(1272,1058466322848465038),(1273,1085497266394235024),(1274,129207784038539),(1275,13872528070709923864632),(1276,1139543212648317098),(1277,7505387898412236316570225952514146),(1278,792358097817877920940061818912),(1279,1139544862318485724),(1280,13651108582383788974135),(1281,139103053766856),(1282,1139531116342493384),(1283,136355885498548),(1284,1445686270402904086),(1285,139102986403957),(1286,139104060407989),(1287,11585073225236054728730),(1288,1067481768574460076),(1289,1950091627960090666),(1290,1085497268072218825),(1291,1630433364417462346),(1293,132506722107441),(1294,1139545411738575036),(1295,132503030841377),(1296,2028463814962558657141726528421898),(1297,1058466323049865370),(1298,114852675792884724251983932),(1299,9150449786876590481433),(1300,126457663250566),(1301,8486470663288824971398),(1302,1728712),(1303,1094495120404332698),(1304,3449191),(1305,1040449725315760270),(1306,114363102093451),(1307,7084252354570109820987),(1308,118211594215559),(1309,1810632),(1310,1810641),(1311,968388282987135177),(1312,2007240),(1313,2007177),(1314,968389382498336903),(1315,120410819149978),(1316,120410617741466),(1317,1914089222441615402),(1318,16616688732438838669006218255830958086),(1320,139104060407869),(1321,16980476117),(1322,11678122017),(1323,819750799894126649),(1324,16913006721),(1325,117661570228358),(1326,2028466291749516060052333485178886),(1327,3023201),(1328,133605831188693),(1329,1094498968963555482),(1330,1058466322915647686),(1331,118211594494102),(1332,1098981125093302363),(1333,76473561196239931173388491),(1334,157788509274144),(1335,576511331985997846),(1336,73450324183877986296266774),(1337,1288077324331466777),(1338,2842911),(1339,37781330205426611501801486),(1340,576529479901274168),(1341,8590688288),(1342,10551947485560401297437),(1343,108207753249116707321823302),(1344,68725584314442),(1345,133605831123122),(1346,1099011915513651410),(1347,1292566082363932698),(1348,1139544860908822701),(1349,1053963273782313166),(1350,2066283061724913516558),(1351,6490913343499733752652221431349280),(1352,7505387856700126030729720984199195),(1353,106393552642260450390573181),(1354,1085497268139204777),(1355,13356005721448725102666),(1356,1121528813870252208),(1357,4722758340022389440534),(1358,3394610777814538125334),(1359,2914918868503589240846),(1360,3473536),(1361,9335110942878587396187),(1362,7626978365443625776623449991807001),(1363,12765628834750780792861),(1364,1135039612953886928),(1365,1288077325875019802),(1367,157788509175840),(1368,576504734916231182),(1369,95667713155129),(1370,1288061931168702486),(1371,7933050324479804768394),(1372,1040449725517127830),(1373,1558314196654440474),(1374,128657491845263),(1375,13577380161132188983369),(1376,4722726814275510779936),(1377,2066283061724913549334),(1378,1121523315976626377),(1379,576504734916231190),(1380,13577380161132188991567),(1381,70374851346461),(1382,391851654179455002),(1383,1585337442880790560),(1384,70374583222327),(1385,819750798283694150),(1386,11678220321),(1387,4722780858017976107030),(1388,70374583222294),(1389,576510784042172438),(1390,3408000),(1391,70377133047837),(1392,133605361344712),(1393,1139514621251248155),(1394,851283145587925083),(1395,1053962173532463302),(1396,3121280),(1397,576529479565672540),(1398,70374583320646),(1399,15200693646216236204092),(1400,109417121813123051345756202),(1401,2515308503280075497729613917339700),(1402,70370891874326),(1403,576491542320398358),(1404,100616991907901),(1405,72544183036800958848581706),(1407,931043344366755122988932989012),(1408,968389382498762887),(1409,113813011087441),(1410,113813010128967),(1411,114363102478471),(1412,8590688336),(1413,14026801244),(1414,13208413754460270772294),(1415,139104396075209),(1416,70376328233039),(1417,70126220951341723301773511),(1418,1044962122311319758),(1419,11806492703664571351065),(1420,1040455772629418119),(1421,1139544311555875029),(1422,936862535235461255),(1423,1139544862251368668),(1424,1139547611231781084),(1425,1558296054712582203),(1426,1139547061408858332),(1427,133604756594787),(1428,9298276039463033012434),(1429,1589841045327085672),(1430,12550783040),(1431,7302553858654636807934968194465862),(1432,6937165968859814829976138262609990),(1433,15089828501748160061450),(1434,1012721393541574235948188811274),(1435,1012672734756945604285477224482),(1436,16617114724944771795730637837180223498),(1437,8523328116589763641482),(1438,134156726853715),(1439,103375628089504463476916294),(1440,576496490189815840),(1441,123616539322239865447612450),(1442,1094503916765773998),(1443,98967724851368),(1444,134156727500883),(1445,134156726722611),(1446,145657470096019569166547312004427082432546),(1447,10551947485558857768985),(1448,72544183036800958848532540),(1449,9298280541963685781712),(1450,106114549735447),(1451,4722929494952654798896),(1452,968374536876777610),(1453,1062977069368328304),(1454,12175256455500821782571),(1455,7343049349592778218679346689310795),(1456,120960977158227),(1457,12282347578),(1458,157240296472602),(1459,576529479565541436),(1460,15975456864322930016288),(1461,1121502422503899308),(1462,576496490458316832),(1463,69521130771167260804972683),(1464,579425459663930110651060019400),(1465,70730646931632093585334472),(1466,940873120095320660024565923891),(1467,5030631862747316604569720254554194),(1468,34758794281953104350101526),(1469,1139544860908806301),(1470,8929215044004330766538),(1471,9298240006267967594703),(1472,96720817861198019605954589),(1473,1139547610493149365),(1474,777500098112323837167787278395),(1476,2028466291749552967052931537059858),(1478,511805949951482805687534735418538844553282),(1479,9335137998015014060238),(1480,2271889873848535090615370251567138),(1481,34760602292582301121044559),(1482,2765621837830279283924554691233577315851042941),(1483,95663350562839),(1484,76472675527300427052957844),(1485,20771479616325677961960456857401491490),(1487,9335174029561348980949),(1488,120960977616923),(1489,1139547610761887957),(1490,4722929468561154244640),(1491,132506721845329),(1492,1139545411738632373),(1493,9335169527061367455956),(1494,968389378673074311),(1495,1094503917638443209),(1496,1540287703248683087),(1497,990912328638898323),(1498,1630433372470599754),(1499,7383693401798483610300883088785451),(1500,188030649032774),(1502,9335115453625107456091),(1503,8966203116541158547657),(1504,134156727894099),(1505,931039717589282765553613455432),(1506,66499000721093871629738118),(1507,9298244509318174605513),(1508,9335151475274898186331),(1509,8080457616942011859078),(1510,139103053611165),(1511,1139540461520126109),(1512,1139540461520011297),(1513,1558357077675171922),(1514,7018315433057865028918591479316571),(1515,118210788769875),(1516,96718788498638895130738720),(1517,13466573562360965169186),(1518,132506990485703),(1520,8539926957975572309476609511817308),(1521,120960977158219),(1522,14610325769466728251436),(1523,1085494518957547718),(1524,1085494518957662409),(1526,132505110683753),(1527,134698765328440),(1528,132506990485680),(1529,2039961),(1530,1085495067505336465),(1533,70376328126496),(1535,9335174031210750632136),(1536,1044962120432017577),(1537,16711532568),(1538,16711532577),(1539,121510733349021),(1540,76473561164703735578165405),(1541,70374918848544),(1543,9335174032306101125288),(1544,8560329705972183711912),(1545,9187311810307273973783),(1546,1139514621251879069),(1547,2040023),(1548,12618090917005437362255),(1549,136905372803284),(1550,1121523315976511686),(1553,132506990280785),(1554,12987593325155770695772),(1555,1094498968963268755),(1557,8892393620597372199057),(1558,1135039612953878729),(1559,9187577560622668857499),(1560,1288059732145422361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc1a2cc0514f5 0xa0c5a584548707 0xcbc35a897b1312 0xab43d4881102ba) (w 0x2d1c40a82bd1826 0x17a4149826f16d6 0x181416f81f30ea6 0x16fc1c184931642)) (q (w 0x6b41578c171036 0x1c4c2cf42bd80e6 0xaf441084cf06a6 0x16fc0698c171036) (w 0x1ce03981ad055e 0x167a069c55b0c05 0x133456241ad8ede 0xaf61c98722855f))) (q (q (w 0x12441c1c0ff0279 0x26241cbc453080a 0x12f43908715125e 0xda4278451980da) (w 0x1c460278a208ab3 0x1c4e1ec83871231 0x1802391c43f124d 0xf8c15e4753947a)) (q (w 0x14ec25c845308fa 0x243449987150e02 0x103415ec0731032 0x1dbe036813c8ebf) (w 0xf741a6806d072d 0x7a40e8439787b2 0x83c33586888efb 0x20c03f89ae841f)))) (q (q (q (w 0x165c12d85bc8d13 0x1c9c263877f8b22 0x1e261a386cb0ec2 0x253e2258443124d) (w 0x1a22145c28b0341 0xf745be84890846 0x27b65cf834a931f 0x28665018ba30695)) (q (w 0x123a510c0ff0edd 0x8c1ad4a4f980e 0x4fa556c45508a6 0x2bf60368ac5819e) (w 0x1d7c53d817d1035 0x1c625a5c81d104e 0x148a5c3c71717c2 0xf725c5c555161e))) (q (q (w 0xeac29e805980b2 0x2c3c529846e973b 0x130c31e4b9f8aaa 0x12e429284050e2a) (w 0xf8c1c58a3d172a 0x206437e836912ee 0x20a441385a900e6 0x18f60398819074e)) (q (w 0xe2c51e8a2d124d 0xd7c50182dc972b 0xe9c4bb83d909a2 0x206431e882b172a) (w 0x1114391463d80e6 0x263c6038ad48e47 0xd8428c81530f1e 0x20641ec83dd069a))))) (q (q (q (q (w 0x2c2c56ac81b00e6 0x209c2d486fd172b 0x114c34489349747 0xd2c20280bd137e) (w 0xe9c5018927091e 0x1b4228813e9777 0xa9c152803697bf 0x1b54199808f0c7e)) (q (w 0x2d541ad881511be 0x14645ef84550046 0xf843c7806d02a6 0x2eec1bb836107f2) (w 0x1afc49786491312 0xf8c25c87210e2a 0x206c41284dd15aa 0x20641d38ba31056))) (q (q (w 0xde1a2882900e6 0xf741a6814b0a31 0x19fc3e283e307b2 0x14dc16e853f095a) (w 0xdc41084d109fe 0x18f440d8ba31056 0xe9c1a28829104a 0xde03988191696)) (q (w 0x25dc39188ff11f5 0x23e0398819074e 0x20ac28cc5a915d5 0x134429b853f0aaa) (w 0xd14414808f0c7b 0x20645a583a7104e 0x27fa047c03700e6 0xe9c5ca463f9406)))) (q (q (q (w 0x23c31e80731032 0x20a45a583a7006e 0x1cc40c8827068a 0x107c5628ab8806f) (w 0x23e03686890696 0x107e1d38a21091d 0x123c243c0bd090d 0x24d231ec3a7124e)) (q (w 0x101407f84530ede 0x19261d38927091e 0xda44bb8abd07bd 0x1cc40c80370dab) (w 0x16a4529882a91bf 0x156427e88fb8bba 0x1c6447b80731032 0xf8c41388290972))) (q (q (w 0xda4292834b0aea 0x156446f838d068a 0x1cc40c803709a6 0x106c0778ab891bf) (w 0xb41a589af0342 0x25dc1ef838f0752 0xd2a49ac1bb06d2 0x1c642ba88f711f6)) (q (w 0xf8c1c684b90a4a 0x13ec27e88df126a 0xd1441483690ab2 0x206401b84d3104e) (w 0x1d7c40e48df80e6 0x209c40d8ad50ebf 0x5544f781a091f7 0x13c41ef81bb005a)))))) (q (q (q (q (q (w 0x45c36749ef89f6 0x10145aa848d102a 0x114c22b89af1406 0x27bc1a6836d06c2) (w 0x1de4380867b1056 0x209453d890d1266 0x1d7c03988191046 0x3fc06480c08cf7)) (q (w 0x2054552813d0f52 0xc5c35f892f11ee 0x1c64211828f051a 0xd2c4d781a10e42) (w 0x1454036802d097a 0x13c41ef89ef0376 0x326039881909f6 0x17c4146c53f1849))) (q (q (w 0x2e1c2ee876b1322 0x20ac55485a909fa 0x78402289da851f 0x49c19781af0466) (w 0x20541728675059e 0x4ec09e8b5501c6 0x1afc497865d0c76 0x204c0a584bd0e42)) (q (w 0x3fc08b811d0f8a 0x108c1478a03091a 0xd844d7834b0142 0xea433d80c906da) (w 0x1f8c40b881f11f6 0x206c3af80731032 0x20aa064c82709a6 0x17742d4872d1406)))) (q (q (q (w 0x17d2147c4fd0aea 0x2c2c064465d8b52 0xdc1a2882911be 0x19d63b684bc8193) (w 0x19c401286d106b1 0xfbc1f685ab09ca 0x209439786fd09fe 0x20840398817103e)) (q (w 0x2f5a33dc9791462 0xe4c02d847d0a12 0x14b2284c3d907be 0x5fc2a2856f03ae) (w 0x178c27286cb0352 0xfbc1f685ab0b5a 0x207c41286fd09fe 0x1d2c26287e3102e))) (q (q (w 0x25e4518890d0ed2 0x15164108add0e7a 0xf641c9828d0a55 0xa3625c83e31046) (w 0x14b41da804f13b1 0x14142be853f0a56 0x1024208802109fa 0x13a4229845709c6)) (q (w 0xf8c2a2828d069a 0x207c138881b0972 0x1cc40c87e3102e 0x1c044868715098a) (w 0x1cf44bc8a311266 0x208c414882115ba 0x19c4368428d904e 0xdc064828c8d9f))))) (q (q (q (q (w 0xc1c5a34037868a 0xd2425940c98616 0x8141048632851b 0x141c0c784e48ebf) (w 0x1db6072813e8ed7 0x1f14256830d0c09 0x114c1a685ba91bf 0x23ee06486048b77)) (q (w 0x2cb2552c09317a9 0xe4c1ee4abd82aa 0x10ac5408689158b 0x14241af80d5080a) (w 0x2b561b080d49503 0x26bc06a84250695 0x2052575c36d06c2 0x2cb618b8b0b82aa))) (q (q (w 0x6825a5c363135d 0x2cf423e4b87805a 0x1d8c2dc447d952e 0x2c6c1a54b3d8d96) (w 0xabe26682af172b 0xd6a57ecafd1251 0x237c1904ba3803e 0xd3457648df8296)) (q (w 0xd161a2882895db 0x1ea41d4814f14e1 0x1cc40c80ed16b2 0x101415e40ed819e) (w 0x115a538c81b0652 0x18c45acc34d01c6 0x11f41c9839f07b2 0xfb41f785a70d9a)))) (q (q (q (w 0x1cf425c85f107c6 0x1c543bc87010a76 0x24cc56e8407081e 0x208c2a082bd121a) (w 0x1f8c40b881f14e2 0x1cc40c882b104a 0xe9c3c0447d9036 0x62c5af8afa8f03)) (q (w 0x16cc3fc86730db2 0x12e42f883ed07de 0x2b7438a87790e7a 0x1e044118541121a) (w 0x1374138847d103a 0x1cc40c8817103e 0x20ac2ec88250b0e 0x83223ec037068a))) (q (q (w 0xc9c2b781df035e 0x1a344118b510a82 0xfbc3c786cd1502 0x178c1f183f307da) (w 0x1d2c3b4853b0972 0x243449985b30e2a 0x205c40f86f50dfa 0x208427f80731032)) (q (w 0x2f2c25a4327904a 0x2c0424883490356 0x109c1d380d5124e 0x167c2d386fc8357) (w 0x207421381ab099e 0x20ac0398819064e 0x6ae23e8037068a 0x5fc2fb81df0add))))))) (q (q (q (q (q (q (w 0x139436581a91736 0x178c26183ed07de 0x1de4518859f0972 0x16d438a874b0ed2) (w 0x25e420284070b4e 0x207c15e86fd121a 0x208427f87e3102e 0xd345984327904a)) (q (w 0x12e41f183ed07b2 0x24cc2d987150e02 0xe9c41286fd121a 0x161c0398819103a) (w 0x77c0d7863294e3 0xfbc366856f0bc6 0x16cc3a5876907da 0x24345a8867f0b6a))) (q (q (w 0x29c441185410dfa 0x13fc0d5881b064e 0x207c415847d1042 0x209401b87e3102e) (w 0xe3c29241ab868a 0xda426688fd064f 0x10141a4893e88fb 0x2a9233fc59f035a)) (q (w 0x177427e88fd06c2 0x1c1447b867f0b4e 0x206438a87191312 0x11d42ec881b00e6) (w 0x2bac4f7467f899a 0x12f425c83e3173a 0x1cc40c84cd0cfe 0xf645ac8a5c8cff)))) (q (q (q (w 0x15942958393073e 0x19cc3b0818b15fe 0xfb41f787f9068e 0x1c0439e84b907c6) (w 0x2b7420387150ed2 0x208c15e890d1266 0x1f8c40b881f0cfe 0x13742f588250b0e)) (q (w 0x19fe40d80731032 0xd8447e838d07b1 0x2eca49fc3a7168a 0x10b40a587c5095a) (w 0x2ec2464a718d12 0x171421085a31503 0xea4501834b135e 0xf7c1ee836d06c2))) (q (q (w 0xf8c1f9878f14e2 0x207448a84bd0972 0x1cc40c82710cfe 0xdc0d58345104a) (w 0x130c5e0847e8cff 0x14241a6872f021e 0x1bf449985a70a76 0x12e41f18abd1026)) (q (w 0x1cc40c8915097a 0xd3458185508a13 0x133c38e8527074e 0x24242d3859f0986) (w 0x1c5438c88e911ee 0x20942c387e3103e 0x5f425e45519042 0x207421385eb0aa2))))) (q (q (q (q (w 0x142603988190a12 0x43c499853b0901 0x55440a83151026 0x1cc40c83d90726) (w 0x1bf4593872e8aa3 0xd3415e84050dfb 0x12f425c83e30aa2 0xaf6284881b122a)) (q (w 0x1bf42a8c7011771 0x29c41ef834d1266 0x12e41f183f30f1e 0x1cc40c8915097a) (w 0x2074284881b104a 0xd140d5867f057a 0xeac1ee41ab806e 0x167a15ec689135e))) (q (q (w 0xd8c15e45098b82 0x2d1434483f907be 0x1c7621f80d48cff 0x1c3e47e83610e1d) (w 0xd2c1fb851d1551 0x28fe1fb8a3e91d3 0x1cee2aa8b0f0e75 0x13ea552c1bd0b05)) (q (w 0x23c2580c9af005a 0x11ba581cab9019e 0x1c3c21f8b27871e 0x2a0434443298652) (w 0x167c27583df15ce 0x111c222843f0b46 0x1c3c616846e8e1f 0xca455481530f1e)))) (q (q (q (w 0x1c3e38e846e8653 0x1d222a6c38f0a99 0x11bc3878447087e 0x206453d83290a9a) (w 0x17640d5803700e6 0x23c2194c271068a 0xb9c383470f96aa 0x2042383c70f102a)) (q (w 0x2e1407f8af91556 0x1c1c40e470f891a 0x1c1e2d1822d0e1e 0xc5440889e906e5) (w 0x8b43838813048e 0x1a8c31d81530b46 0x1c84223843f125e 0x28f425c878f08de))) (q (q (w 0xca41f183fb07ee 0x6ac01b82711036 0xd142ec80731032 0xd7c57342479056) (w 0x109458083de84e3 0x13345ce834b15d6 0x932194c52301aa 0x301c246446f84d2)) (q (w 0x20743e284050e0f 0x24dc55a845501fe 0xc545aa8aab1026 0x4fa387c3171022) (w 0x2e5a38ecb55127a 0x4f409f881d021e 0xf7c1ec806d074e 0x24f62678b948e93)))))) (q (q (q (q (q (w 0x1812194c5550651 0x3a422f4a81895e 0x2bae1ef86890856 0xca457583691279) (w 0x29c4573493d87f6 0x2a02575c3fb07be 0x52c5a387c504d2 0x15f42c1855b044e)) (q (w 0x17142d1859f09d6 0xf744cd8bd289d7 0x114c344881d0df6 0x2a0620284250842) (w 0x2a042cf84eb099d 0x2bac1a6834b0b8a 0xfec194893d1036 0x53c0a987a90f1e))) (q (q (w 0x1cc40c85d914f6 0x171c12285a28653 0x26c40168b47135e 0x14542be84f90ab6) (w 0x24f62aa8bf089d7 0xca41fb854d14f5 0x20640d58345048e 0x1d8a01bc03700e6)) (q (w 0x297c26041ab8d96 0x24d41f182478ada 0xda42ac84fb09fa 0x14b455f87108653) (w 0x2a8457d873d0c6e 0x205c40f84c515ba 0x208c412854100e6 0x115c5d189b6868b)))) (q (q (q (w 0x4f22a6c9791306 0x71c085852f0096 0x1a5c599854c8e23 0x12741f786cd0ff2) (w 0x144c2ac454d8942 0x138c27e8aa894bf 0x240a540c3df069a 0x2aa2575c5dd07c6)) (q (w 0x107a57cca9b07c6 0xdac39083e1125e 0xe9c1f18bc50982 0x12943e284930c7a) (w 0x206401b8499103a 0xca44104b0180e6 0x208c26983450a82 0x127403988191602))) (q (q (w 0xdc24c881d0942 0xca64158825104e 0x1a24580c36d07c1 0x2f408c89bf135e) (w 0x2dfc2478b7d09a2 0x2cc631e8927074e 0x204c2298a9316c1 0x4388869706b6)) (q (w 0x13041f7854d0ff2 0x124c3f18817103e 0x126440e84a1093a 0x1c542a08073006e) (w 0x24cc3808639121a 0x208c1a28add0e7a 0x2094194881b1662 0x127424980731032))))) (q (q (q (q (w 0x1f1424c881d0942 0x20ac4138037094a 0x24bc4c486488003 0xf8c26087210e2a) (w 0x206401b84930c7a 0x1c8c1a5432980e6 0x124c31e835b87ee 0x206401b8499103a)) (q (w 0x16a4575454d80e6 0x13ec27e8829126a 0x19261b4855914be 0x3fc246841b11d1) (w 0x1c46540806d027a 0x1774286837d0df1 0xf8c38888290b52 0x18e43ab8a310982))) (q (q (w 0x2b744bc87150ed2 0x2084262890d1266 0x124c40b881f0c92 0x126440e84a1093a) (w 0x206c411882b006e 0x300a286c0731032 0x13c41a68af901b2 0x2e32324c4d30a26)) (q (w 0x130437cc5dd06fa 0x1232388c7150ed2 0xdb420289a71796 0x177427e84f10b76) (w 0x3fc211848c8b77 0xb41a5813d135e 0xf7c27d851500da 0x10145d94a5f89e2)))) (q (q (q (w 0xd341b68453135e 0xf8c1cb83a914be 0x16ec3b889610982 0x207425287c50926) (w 0x197c03988190932 0x16a438889c71312 0x1274250856309ba 0x20a440f8817006e)) (q (w 0x1534269850d0c92 0x16ee41380011056 0x138c311837d0ff1 0x4f407184510092) (w 0x101424680ff15ea 0x17b42c985910162 0xe5c1c985310a56 0x1d5c51884c107c6))) (q (q (w 0x1c5431c87010e7a 0x24344998add12f2 0x207c2dd8821098a 0x127424987e3102e) (w 0xdc24c881d0942 0x143441180731032 0x4415854d09a6 0x71c2984001904e)) (q (w 0x15364ea8ac68a1b 0xdac522802b019e 0x123407f8117135e 0x1f142498427134e) (w 0x40398819094a 0xdc4158499103a 0xe5c1c98afa8b77 0x1cc40c84dd0316)))))))) (q (q (q (q (q (q (q (w 0x192649987010c72 0x13e2549c42d1765 0x1b0c3244aeb86da 0x1c5426083e307de) (w 0x205c40f8825121a 0x145458e84f88c93 0x26bc1a5836d07ee 0x123c24683a90842)) (q (w 0x169c2f78b848d87 0x1aa428988290e22 0xb4330865f09f2 0x207c1ef84870ede) (w 0x3fc2b184dd102e 0x26bc1b6811b1026 0xca432486c30232 0x12842c385bb1036))) (q (q (w 0x1f140008a93093a 0x20ac24c881d094a 0x1cc40c80370926 0xb3c12b823e95f3) (w 0x141738a8f0d22 0x4f4387806f102a 0x1afc497863b1312 0x1c8438a80e501be)) (q (w 0xfdc2608ac70f1e 0x5457c83e307f6 0x46c08c8813135e 0xca432486c301fe) (w 0x128424e87e3102e 0x2a4c2dd881b0b0e 0x1f1403988190002 0x20ac24c881d094a)))) (q (q (q (w 0x2d8a11fc0370926 0x39459a88110216 0xf7c366806d0ede 0x1154229834d06a2) (w 0x19263f18817103e 0x1411680491291 0x2cfc1a586f31506 0x4f41a683630156)) (q (w 0x1dbc40983df0276 0x101424680ff0236 0xea44d780150c92 0x1c0426083e3072e) (w 0x243449987150c72 0x8fc4108329099e 0x128424e87e3102e 0x2a4c2dd881b0b0e))) (q (q (w 0x1f1403988190002 0x20ac24c881d094a 0x204a000c0370926 0x14cc581860915ca) (w 0x24a4292843f088e 0x1c8449784930716 0x1cc211fc36907c2 0x1ea42ddc9431256)) (q (w 0xda41ef88ff00da 0xd2a324c0731032 0xe2c11f808f137e 0x1c844978649182e) (w 0x1cc40c881b006e 0x16ea047c001103a 0x1b447f87a90cd2 0x23c26083e307be))))) (q (q (q (q (w 0x1cc40c881b06d2 0xf8c36a408f903a 0x243438a84c1047f 0x206c0398819011e) (w 0x15fc0db84f8811f 0x15543038c150a2e 0xd2c223860a8c93 0x6ec60a86d50aea)) (q (w 0x134c27d84f117d2 0x4249808f0c92 0xdc40e849b0f8a 0x206c039881906d2) (w 0x2f405a8ab8811f 0xaf434489c88c93 0x31c0b0812c857b 0x16ec09e87a915c6))) (q (q (w 0x23fc55945bb80da 0x118441484ff0bc6 0x16ec1ef835f0696 0x1f140008493057a) (w 0x1cc40c80370936 0x24cc31c87691042 0x254c3c784c107c6 0x1cc6412890d0e2a)) (q (w 0x1594272802509c5 0x1dfc23b852b0826 0x20842f584c50a8a 0x1d5c39e89330a76) (w 0x1d8c4bc8a3115ba 0x207c41283ef0d96 0xdc24b8495102e 0x163c33d88288a8b)))) (q (q (q (w 0x120c1a582d308c2 0x18c41c9835f0092 0x1b400d83dd07be 0x3fc409813d11e2) (w 0xaf439880a1022a 0x1e3c36685451046 0x13044a983e307de 0x1c5431c853b0d52)) (q (w 0x2094486893315ba 0x43f18817103e 0x126c3e28495092e 0x1cc40c881b006e) (w 0x14e41d581d0822b 0x15545518bbd0a6e 0x11ec3b783dc8a8b 0x15f429f852b0726))) (q (q (w 0x2b9c1a684e309fa 0x1cf451884c107c6 0x2b744bc87150c72 0x208c262890d1266) (w 0x208426881150a8a 0x440e8827011e 0x23e0398819006e 0x45628d85e51791)) (q (w 0x164452b8b690eb9 0xc342d38199102a 0x181c3a682df182a 0x13c427c84c30a66) (w 0x1f142498bf3022a 0xc9c27841158936 0x169c3b485dc864f 0x6ec5568bc91312)))))) (q (q (q (q (q (w 0x13ec278869709fa 0x2eac1bb85330ff2 0x124c40b881f0696 0x209c2068495092e) (w 0x2dda23dc82909ba 0xd2429285330e5a 0x103401b849308f6 0x1cc40e8827011e)) (q (w 0x45423dc8290002 0x1034039881907b2 0x4413881d011e 0x2cac260467b806e) (w 0x11241c1812a8e5b 0x100c1a580950122 0x1f1424983e100da 0x1e241bb81150936))) (q (q (w 0x17ac40b881f0bb2 0xdc24a84970002 0x137403988190a4e 0x1a241c185ba8123) (w 0x1a5c556409580da 0x11ec1f041158ff2 0x124c1a589bf012a 0x440c849b0f8a)) (q (w 0x13744c4811506ee 0x1cc01b8497092a 0x271c048881f102e 0x1034390892f0e2a) (w 0x1304413881d011e 0x2442048c67b07c6 0x2421c1c2df061a 0x209c047840d15da)))) (q (q (q (w 0x8041c14091903a 0x1d742bf86bf08f7 0x169c60a85910a2e 0x15544ff84c30c0e) (w 0x1f1424980910a8a 0x23c20680370936 0x1cc40c881d104e 0x2541ef40918002)) (q (w 0x114c1f1878f069a 0x18e438084c112a6 0x209448689330e2a 0x206404884d10a8a) (w 0x1f14000849300e6 0x23c20680370936 0x452048c81d104e 0x1c5438084c107de))) (q (q (w 0x207c412890d1266 0x6822ddc073102e 0x6dc0f78b471706 0x13041f185830afa) (w 0xdb422989830e32 0x144c27884f3069a 0xe0c28b8a1a8cf7 0x1c442d386051792)) (q (w 0x114c38189890d7e 0x205c40f8ae7069a 0x158c24d87c50926 0x13742dd867b1052) (w 0x134c01b8497092a 0x209c40e840d0122 0x1cc40c8001011e 0x6642ba8c088e63))))) (q (q (q (q (w 0x2d544f484fb09e2 0xdec2f185dd0b4e 0x11542298115069a 0x1c5438c898911ee) (w 0x205c40f83e30982 0x206433d882909ba 0x173c2ad8b468333 0x30545e4834b0c0e)) (q (w 0x1f1424985170a2a 0x664398467b8936 0x124c03984dd0b76 0x1f1424a84970002) (w 0x23c20680370936 0x244269881d104e 0x104c1cf86308333 0x8c1a880a90d9a))) (q (q (w 0x1d5c22a84530b2e 0x2b74380853b0e7a 0x66441084c51266 0x205c40f80911046) (w 0x125424b80010fc6 0x209c047840d006e 0x2abc20f4023903a 0x18f41d383e307c2)) (q (w 0x20641b480370926 0x3fc5b2408f80e6 0x2abc4e6848d1572 0x13ec49a83e3071a) (w 0xda404784d30ab2 0x206401180370926 0xca4011408f80e6 0x3072048c08f1036)))) (q (q (q (w 0x26c4145419986c2 0x13cc2f4836d07a6 0xd2c28985cb09e2 0xb42145c19913da) (w 0x18c440981c705ca 0x4ec40880e30636 0x1b3438588151556 0xf8c1dd83ef0e3a)) (q (w 0x18e438086a90982 0x24344998add0e2a 0x1f8c40b881f104a 0x24441184750bd6) (w 0x23c40d84110812 0x101424680ff104e 0x1cc40c80370926 0xb3a1cfc0010046))) (q (q (w 0x128c35487110b1a 0x1f14330865f05ca 0x45c09e88151026 0x6844d783170636) (w 0x205c40f806d005a 0x23c40d840909ba 0x123407f89a7104e 0x1014244828b1052)) (q (w 0xe7c2b180370926 0x13ec0dd80230002 0x134c039881909e2 0x240c14744138122) (w 0x145420983df07c6 0xa2c414882709e2 0x24426984050912 0x41cf80370926))))))) (q (q (q (q (q (q (w 0xa3e03988190046 0x95c0eb81c713b5 0xcbc16782d1035e 0x205407182e50662) (w 0x18ec4c4871d0276 0x1c8438a86bf125e 0x20643f18817103e 0x16344be441380e6)) (q (w 0xb9414882cf0526 0x262438e88150642 0x107e409865f0d4e 0x181414880c90641) (w 0x1c442f185a70526 0x13f4265841f0ed2 0x102426e8817103e 0x3fc413808f1036))) (q (q (w 0x244269828b1052 0x12241e9839f0ac6 0x128c05d80b5023a 0xdb44d781170f8a) (w 0x101424689a7051e 0x403988190926 0x1be2148c0370046 0x1a9c47b82cf0b1a)) (q (w 0xb945c086b50d72 0x30441008317102a 0x205c40f82910b06 0xa2c414840909ba) (w 0x128c1cf856309a6 0x47440984130982 0x269c4d781170f8a 0x122414783d306da)))) (q (q (q (w 0x124c202848d01fe 0x208c2088001006e 0x23c40d88270122 0xa4603988190046) (w 0xa4428b89b109e5 0x134c1cf828f07a6 0x206420284890122 0xdc249802300e6)) (q (w 0x15740f98a0a851f 0xd243b48bab0bba 0x13c427e8525121a 0xde41dd81148523) (w 0x1c5421984530982 0x198c32f834b1306 0x20a41488a5f0a2a 0x205c40f84f10516))) (q (q (w 0x137400080370926 0x244269808f1036 0x20641ec83a9051e 0x682048c02300e6) (w 0x2bb4048428b836e 0x23e147808f1036 0x23c048c3e3122d 0x13f42b28b5a811f)) (q (w 0xf7c29f834d09c6 0x1304510852b07c6 0x1c5431c873d1462 0x24344998add12f2) (w 0x249c1c98823098a 0xdc2498489091a 0x208401180731032 0xb72147c827011e))))) (q (q (q (q (w 0xf8c2434291874e 0x1cf43ab84c113f6 0x13144868add0e2a 0xdc24982911046) (w 0x1cc40c80230002 0x209c047882109a2 0xabc23e4023851e 0x101456a83de811f)) (q (w 0xfbc3c78115012a 0x1c04260895307c6 0x243449987150c72 0x125c2498817103e) (w 0x137424d87c5092a 0x8c2668545104a 0x1cc40c80370002 0x13c40dd8b46822b))) (q (q (w 0x167c1b087e504da 0xa3e26680d50b4a 0x151404781151035 0xdc0398819099a) (w 0x23e0008023103a 0xd241af8afd14cd 0x16644ff411581aa 0x1e3c1f988250a8a)) (q (w 0x124c08a842b057a 0x1bf4414411587c6 0xf7c535834d0b7e 0x254c3c7809507ba) (w 0x124c0398819104a 0x126c3e280010046 0xa4626083e3006e 0x181c2be85211829)))) (q (q (q (w 0x124c06a82910aaa 0x126c3e280010046 0xabe26083e3006e 0x1014229834d0e91) (w 0xf8c08a881b055e 0x1c5431c87010982 0x1cc40c890d1266 0x4560008023006e)) (q (w 0x35429083f712b1 0x27fc3038599182a 0x1f1424985450aaa 0x23c08a40d58936) (w 0xe0c303408f903a 0xe4c295853f0ad2 0x25433983dd0316 0xf8c1f7878f0ff2))) (q (q (w 0x1ad439e84c112a6 0x243456e863912c2 0x205c40f88251266 0x161c24980731032) (w 0x125424b80010046 0x208c01b849b0f8a 0x29a45818812822b 0x1c842e2841d125e)) (q (w 0xf8c1fb84c10696 0x45403988190daa 0x8c01b808f09ba 0x168a0c5c81d0002) (w 0x114c20284791302 0x204c35a86a71312 0x181453482df0706 0xd84100834b0b8a)))))) (q (q (q (q (q (w 0x20645738583069a 0x126c3e2849300e6 0x23c26e81150cf6 0xdc000881d0046) (w 0x188a157c18b1036 0x250c07180df00de 0x20a4151862b11e2 0xcbc10182930bd2)) (q (w 0x205c40f870f102a 0x694409892f0fc6 0x2f2453482df0706 0x171435f89890c0a) (w 0x1e3c1a587210e2a 0xf8c1fd83f70982 0x19ec0c5881b055e 0x1cc40c84dd022a))) (q (q (w 0x1f1400080230926 0x23c01b881d0936 0x62e1af834a822b 0xd34229881b1636) (w 0x10143c7809507be 0x124c412829112a6 0x4011849b0f8a 0xf8c0398819006e)) (q (w 0x9c41a540958982 0x2dcc138c4cf1636 0x9740ec86328523 0x80448981a50662) (w 0x20a45a384770a5e 0x114c29f855b0b06 0xe242d385bf0b8e 0x6b4366834d17ba)))) (q (q (q (w 0xa441a4837715ce 0x9c440d871d102a 0x1cf426083e3012a 0x18e438089610d6a) (w 0x133c499890d15ba 0x1f8c40b881f022a 0x401180731032 0x208c01b8495092e)) (q (w 0x1c7a047c81d011e 0xcca04ac5a70b7e 0x1ad426085e30ad6 0x25e4486896111ee) (w 0xac2a641159266 0x2ae432480cf135e 0x246a0d2c0ff06d2 0x3b4408813b1202))) (q (q (w 0x169c1af845f019e 0x133c58d859f08e6 0x3fc47f87a9034a 0x269c24689271052) (w 0xdc2498427182e 0x206404780010046 0x24fc58f40ed80e6 0x12343348a20834b)) (q (w 0x254c3c78689085a 0xd2c1b083df122a 0x23c01180370926 0x171404880731032) (w 0xdc2498825034a 0x206404780230002 0x67c4d141a580e6 0x26bc1268b4706da))))) (q (q (q (q (w 0x168c16b80bb04d2 0x121a0cfc9a7091a 0x10b41a586c307ee 0x18142ad819f0842) (w 0x1664275419f8c02 0xf641ef84f10752 0x17141a583610a2a 0x6940cf85c513d6)) (q (w 0x23c00080370926 0x67e01180731032 0xc4c2c186b508f5 0x2d1c18b8521121a) (w 0xb54134834b049a 0x167c2d08421085a 0x180430281f30aba 0x133c01b84930122))) (q (q (w 0x206c00080230652 0x2460cf808f01da 0x8c048819f0129 0x16bc22941a58002) (w 0x14ac0e284df0c66 0x13f42be853f15e2 0x13042ee83930776 0x1cf415282a3072e)) (q (w 0x18e4380896111ee 0x24cc4bc8add1226 0xc6c18b8813102a 0x20643f18817103e) (w 0x206c194882300e6 0x169c410808f01da 0xd2c1bb85bf1052 0x67c0d280910b8a)))) (q (q (q (w 0x23e01b80010046 0x18e4380871d13d1 0x1cc40c89331226 0x169c076881b011e) (w 0x8c04885bf1052 0x17140d289eb0002 0x403988190122 0xd3456940018046)) (q (w 0x5f42788b2d1036 0x24343a5856d09fa 0x208c25b88250a82 0x126440e84930c7a) (w 0x1cc40c8001006e 0xd2c2118bb28047 0x263c1d489af011f 0x27bc0a9836d0f1e))) (q (q (w 0x2f1c31e84d302fa 0x124c31e84d30046 0x207400084a50f8a 0x206401b882b0932) (w 0x2b4440d402380e6 0x13f42788559069a 0x1504486874b0ada 0xd2c391882309a6)) (q (w 0x2cb43c7881107f2 0x207400084b702a6 0x1cc40c80370932 0x24641280231056) (w 0x1a24295811717c5 0x1cf42c08a810a7e 0x25e456e8a1f1462 0x208c4108345098a))))))))) (q (q (q (q (q (q (q (q (w 0x1274249863d0046 0x54c3c788270942 0x126440e84a50f8a 0x206400080371056) (w 0x1c8c1a2402380e6 0xfe4048834b1042 0x54c3c7802307f6 0x127400080731032)) (q (w 0x20ac24c881d0942 0x2cea011c827006e 0x2461ee83df0752 0x2bec3a584c30d01) (w 0x12241c983d3121a 0x2441fc834b0842 0x12dc0a9878f0d12 0x12943e28a930002))) (q (q (w 0x1e0441185410926 0x8c01b8499103a 0x20ac41280731032 0x67e3448a5481db) (w 0x24407683fb14a9 0x1f140118a93033e 0x20ac24c881d094a 0x206400080370926)) (q (w 0x27dc41440ed80e6 0x25e4235829311ee 0xcc1a580cd01fa 0xea44d783630052) (w 0x1ea40a183dd07be 0x8c549819f029e 0x126440e84a50f8a 0x401b84931056)))) (q (q (q (w 0x209441080731032 0x1a3410641a581da 0x14bc28186cd03ae 0x1cf42b68571157e) (w 0x5544868add0e96 0x150421084890726 0x19fc1fc88230696 0x12dc40b881f0f1e)) (q (w 0x2a4c00084a1093a 0x206425287c50046 0x20ac24c881d00e6 0x20940d280370926) (w 0x3b4410800102a6 0x69650f809c81db 0xf7c1d489af0052 0x50c07683fb07ba))) (q (q (w 0x2a4c0cf81530f1e 0x1cc40c84930046 0x126440e84a50f8a 0x8e00080371056) (w 0x281a014c40d08a9 0x2d5419040ed8562 0x25c0df8c14833f 0x28d4032812f0136)) (q (w 0x4be2068452812f 0x11520dfc4630695 0x5f440d840d033e 0x1c040008b2d157a) (w 0x5f640e88271266 0xf7c1a6819f15b1 0x23fc40d8b2d157a 0x2064000814f0f52))))) (q (q (q (q (w 0xc442ae419f80e6 0x171430086050126 0x1572049c3f90696 0x4cc05e81f5051e) (w 0x31c1868607025a 0x67c0aa8689102a 0x40a1814f0f52 0x8c24d87c50126)) (q (w 0x1cc40c80370926 0x18141868b0a833f 0x1f14249819f012a 0x8c00080370936) (w 0x2074000817d14aa 0xcd415d80ec82fb 0x205418682290c0a 0x1f140a1849302aa))) (q (q (w 0x1ea401b881d0936 0x5f40008023029e 0xe2433d829081db 0x2b9c0aa881517ea) (w 0x1e3c1fd80ed01aa 0x206440e817d02a6 0x8c01b800100e6 0xd84047809081ab)) (q (w 0x45c5a5408f87be 0x1cf441489fb13da 0x25e456e872f0eb2 0xd340478821098a) (w 0x18f41ef80971046 0x40a180370926 0x8c06a80731032 0x253c0fa855c81db)))) (q (q (q (w 0xc345e888df0266 0xd2c0668b2d0286 0xfe4190814f0f52 0x206455e8b2d01da) (w 0x124c01180d500e6 0x2e62076c001006e 0x1a2440a8117018e 0x124c076817d82aa)) (q (w 0x1ea40118143006e 0x206406a8001029e 0x25458f40ed80e6 0x29c404980910cfe) (w 0x206407688271526 0x3540a587c500e6 0xdc24980010046 0x138c5f6852a8123))) (q (q (w 0x25e456e8a310e7a 0xe4c1a68821098a 0x208c1ee83df011e 0x23e03988190c7a) (w 0x53c3d4814302f9 0x692049c14b0f8a 0x209c54989af0072 0xfec0498097011e)) (q (w 0x53c3d481430122 0x52c3e280731032 0x124c000802301aa 0x60008a55006e) (w 0x274a011c5a912f9 0x2c3c5734037921a 0x179447d4073870e 0x1734302408f8a3e)))))) (q (q (q (q (q (w 0x156c1128b470192 0x246047857d0b06 0x1114049c38f0695 0x156c5b585e8812b) (w 0x24404a857d0bf2 0x18644148621102a 0x184c415861d104a 0x181c54a80c88123)) (q (w 0x32622385e8812f 0x25c2ad834b16d6 0x20541c58a3d011e 0x209430c88290c42) (w 0x244309882b0c3a 0x25e06b8a8c8123 0xb42000c0910001 0x10fc54540918c76))) (q (q (w 0x25404740d58696 0x3b60f78602811f 0x2e6a0bec4470ba9 0x1c220cfc5b50b66) (w 0xa9c42141a5894a 0xa3e21f892884e3 0x18c2148ca4506d6 0xcba157c1070216)) (q (w 0x17d215dc2a305e2 0xaf6178832f04be 0xb76084810d0c5d 0xc4e008800f0fd1) (w 0xa2a194c1f909f1 0xc4a145c02d03f6 0x10fc2cf43138016 0xd8e2668345888e)))) (q (q (q (w 0x13c42698c2f0919 0x12c4b543838a26 0x123c05e8488872f 0xf4e1878604873f) (w 0x8a209c19709e5 0x14fc611441f85ce 0x6ae0d58afe88e7 0x68a23dc6211265)) (q (w 0x24c58a41a38376 0x168223ec4cd06c6 0x1602121c2430b86 0x7c4034448783d6) (w 0xd2a0f8c12b025a 0x247c53f44cb86c2 0xdac04183de89bf 0x13ae501848c86d7))) (q (q (w 0x122a281c18d09f5 0xf641f08a3d00ae 0x8444d945458752 0x279c198454d830a) (w 0x16be05b81768acb 0x124424784410695 0x167c136824c8883 0x15242f945bb8b4a)) (q (w 0x175621385a48b87 0x109c2cf826d0b49 0x18f412685a48c7b 0x6ec0d0463d884e) (w 0xcc233dc4f109f6 0x14da0abc2e502ae 0x13e233fc53d0efa 0x299c5244681871e))))) (q (q (q (q (w 0x1b0e1b484fa8d1b 0xf841ee83850881 0x1be61b2834a870b 0xd6237ec3690cf5) (w 0xa021acc3370d9e 0xa3c55c46cf846e 0x116c494428f86d2 0x13544ed445b887e)) (q (w 0xda427c4709867a 0x117c0178a288e1f 0x1c761f18ac48e23 0x1c7e1a5842109d5) (w 0xb32397c51309e5 0xd2a175c22f05d6 0xe1c1ba47319372 0x1d3626285928e93))) (q (q (w 0x6b23b7c51d0af9 0x1814242877d982e 0x168416c82d50a7a 0x17a2242c5bf0b3e) (w 0x1214049c7870126 0x16fc2d0859f017e 0x160c2b04485868a 0x17a415f8185037a)) (q (w 0x2fcc1a588e5071e 0xb6412183150a72 0x167c05f84850126 0x91a049c3450b42) (w 0x1152121c61d07d2 0x54c3ca424781ca 0x215c08087da85b3 0x1e2625284bc8f03)))) (q (q (q (w 0x2a323c7c5570a71 0xfa41e647a981ca 0x1f8e30e8ac88f8b 0x204e1738a130c19) (w 0x44007800b0fd9 0x3c00887f08fdb 0x19d42f048198016 0x1f963f283708ceb)) (q (w 0x218a40ec4cd09f5 0x174a40fc86906a6 0x156c2a645d3943a 0x17462e985d09043) (w 0x15fa2e9c49b0f91 0x10ac51548238aaa 0x237e2df86029057 0x20ea47dc3531065))) (q (q (w 0xe5452e4901898a 0x169c5a449038736 0x15762ae86029223 0x112c5e68a030965) (w 0x7360e6878e922b 0x15ba3c7c3e9097d 0x2ea44ff493589fe 0x2454303493f8aaa)) (q (w 0x144c2bf49158c06 0x121e2ad848692a7 0x12ca4b5c05f0241 0x147c552497d888a) (w 0x268e2aa8602931f 0x12324d7c3fd0695 0x15043a7411b8236 0xe3c5d7474f8c22))))))) (q (q (q (q (q (q (w 0x26fe4b288e09367 0x181a4e4c5150695 0xe9c1ee49d38926 0x2d3c48584ba93cf) (w 0x248455044bb8936 0x2fc128490b898a 0x1a2128c26d0b3a 0x146096813300a2)) (q (w 0x1e2e30f820b0f15 0x1b7a490c1451861 0xfa441946878d0e 0x173c1a549e9907e) (w 0x27be18c88108b9f 0xe2c51e8a410c09 0x282e0f78a1093f7 0xb62344c0850d11))) (q (q (w 0x171425442d982aa 0x284630a8bd88953 0x19723a8c0110ea1 0x1844512465d8c1e) (w 0x1ce1c580729427 0x1c2215dc60f0575 0x18743c7470982e2 0x28763108b168f1f)) (q (w 0x12ea50fc4db1679 0x185c4924145828a 0x24963078a788977 0xaf2510c61d1621) (w 0x13640cf42bd8c2a 0x1dd626b8774833f 0x2afa396c6190e59 0x18545d24a258c3a)))) (q (q (q (w 0x204e30a88129453 0x26aa35bc6210d6d 0x191403d4a2b85ca 0x175c2d046458c52) (w 0xac5d64a359506 0x1c00481209493 0x2956249848c8243 0x295e47e84cd1625)) (q (w 0xe1252fc4c509c9 0x13b40d14a69874e 0x1ca42644035806a 0x13b603086248993) (w 0xaa633586a50551 0x14e429b806103a1 0xd761ae850e83a3 0x4a2b0c5610a71))) (q (q (w 0x1a96005800f0022 0x14c227dc7e509f5 0x21404c47e58732 0x29ae20685908133) (w 0x29c62ad85d101a5 0x2c007801102f1 0x1ac633786b094f3 0x167a53fc0891601)) (q (w 0xeb408f4a81884e 0x2a3e3af86cc823f 0x28ea2e8c5d10c05 0x295254ac45f070e) (w 0x2ba432e4a55880a 0x24442fa465d8c1e 0xe9c48c45f588fe 0x2a8e11b82829223))))) (q (q (q (q (w 0x2a9615582ad14f1 0x15fa544ca890c09 0x160a2fdc5e90bf6 0x89428f8aaf93f6) (w 0xc640478aae9567 0x180c2bb85e8811f 0x2abe08087d28aef 0x30422bbc577011d)) (q (w 0x303c2bb4abd8a26 0x23c10f8ab30632 0x15de18c8b46811f 0x2ace04783070616) (w 0x2aba55fc5bf0bd1 0x147c2fd4aaf821e 0x23e0478ab3044a 0xae4159855b0aed))) (q (q (w 0xbf43014225811e 0xae4159857685fb 0x179c06942b3811e 0xc2c10f808f0afe) (w 0x1ed2047c2250566 0x302a112c0e501ae 0x186448b42b38c32 0x1eac06c88348573)) (q (w 0xfec2c14225844a 0x179e213868c8aef 0x25621380950919 0xa122fdc6111541) (w 0x4044904ab381ca 0x2b2614d8b16958b 0x136c0d4825f02fd 0x29642e689a095a7)))) (q (q (q (w 0x2b8e258812c95ab 0x22643e884ad0c09 0xa745a04ae5914e 0x2bb61a983ce95d3) (w 0x2bc641a822516f1 0x2cda57cc49d0d95 0xfb42a542f185e2 0x2bee3af87648a97)) (q (w 0x2bf6250849d0d99 0x2bee12f8afb0b71 0x65257cc4a115f1 0x67458c4aff834e) (w 0x2c0e01081949603 0xf7a585c08513cd 0x20c4e14b1180da 0x18ac33b81948107))) (q (q (w 0x2c5e39f852c9627 0x2c1a58cc3a7073d 0xea41ee4b07874e 0x42c311407f80fe) (w 0x2cae28985e8963b 0x175a336c66d17c9 0x26345b64b2d888e 0x218c0aa82e70c2a)) (q (w 0x246048860c9663 0xb9c599c15516d9 0x2fcc3da4b378c2a 0x20d45988b370536) (w 0xf8c4834b3190c6 0x1ad409a832e966f 0x2cee48686ad15ee 0x10ba598cb311099)))))) (q (q (q (q (q (w 0x17d2217c5a51506 0x5fa2fac9911336 0xc645984b3d95f2 0x2d1607086229663) (w 0x6345a3c1c303fd 0x9fc166806d1693 0x197c4bd86a7027e 0x126456b427f8d6a)) (q (w 0x199a56bc613021e 0x208a5a5c30f0622 0x2fc45e64b4f8a2e 0x22925a8c55b0c0e) (w 0x6f455f8b5595d2 0x18844538b4b0382 0xad45aa41c18402 0x199c2e380cb04ea))) (q (q (w 0x32e1008211042a 0x15c425f853f13a5 0x1aec35e863712c2 0x2d2e5f9898c856b) (w 0x22841f982b50666 0x20d410081c10196 0x218c3108b31114e 0x7060f681288197)) (q (w 0x32e10d80cb0f31 0x187c5748bf31149 0x20d410080cb1142 0xfb454740cb90c6) (w 0x22944c68bee83db 0x218c30f88df0c06 0x187e5f88a02856b 0x169c2df891b1149)))) (q (q (q (w 0x16fc48988a4951f 0x23ac50e4b558b4e 0x2876172829b158a 0x2725acc06d168d) (w 0x14ac44f4b5b807a 0x14fc26183930a66 0x43c2478898913f 0x18845b64b5f81fe)) (q (w 0x2d2c43182df16c7 0x263430d891296d3 0x18142d385bf114a 0x101434f4b6b90c6) (w 0xad44504b778b46 0x18845bb85f917e2 0x12b45e68899021e 0x32c5b48b6b0926))) (q (q (w 0x2cc44538863109a 0x168444f86008197 0x23dc09d8b5f151e 0x1ad435c865f1382) (w 0xb7c5aa8604856b 0x89431082b51592 0x229c41a87b50536 0x29b215ac84d1662)) (q (w 0x12b444c88f10c42 0x89415a889f8926 0x229c431884d0196 0x18844d540cb9662) (w 0x18845a58b6c856b 0x1f4443182e510c6 0x26324e0c0cb109a 0x28743da4a8f88da))))) (q (q (q (q (w 0x213406587d11382 0x16f2065c863106a 0x19dc31545bd886e 0x38402486228cef) (w 0x23c44a1894901ba 0xfcc3c549c1821e 0x85410988a10f32 0x181c29f81ef0cce)) (q (w 0x18ac4e08ae50b9a 0x1afc45283330532 0x11ec3068ae90c72 0x1fdc44d88770c42) (w 0x20d44518237114e 0xb8c16f82010246 0x80415a886305c2 0x2d2c59d421390c6))) (q (q (w 0x20d4451823710c6 0x199e42688630c42 0xa640ff818d0501 0x2524315806d0386) (w 0x18e408789c11286 0x1e2e30686a31266 0x1c240c682990d9d 0x70c036804903fe)) (q (w 0x252409e80dd01c2 0x226424680ff15ea 0x164c2ca84050f16 0x18343ab86390d46) (w 0x226c43b8add1266 0x188445182370fee 0xb8c17086050b4e 0x2134109866705be)))) (q (q (q (w 0x218c59888a7106a 0x40435642138196 0xb9441a88a3046e 0x84c3e8862110c6) (w 0x84e42680cb10c6 0x199e134826d0c09 0x20d4426898d1675 0x84c5f9822d10c6)) (q (w 0x1a2384c8630c42 0x624096813102c2 0x93c00680bb0166 0x7d4034425384a6) (w 0x2cc096813102c2 0x9442dd800d0176 0x94c30286070b36 0x1c2416f82e50fa2))) (q (q (w 0x2cc4453884d0426 0x32c451406990c6 0x20d4426822d046e 0x804504832a8197) (w 0x20d43da829b044a 0xa6c13f8ac88427 0x18843da8835044a 0x1c9456242138426)) (q (w 0x186c5aa42518202 0x229c30285bf114a 0xb7c41a87b50536 0x32c03488630426) (w 0x2bc2129c84d1662 0x169c2ca84051742 0x1d5c47888990c0a 0x2a8c350869b0c72)))))))) (q (q (q (q (q (q (w 0x84c16f82531146 0x1a43da82250536 0x2cc44538835109a 0x1b92034c0cb10c6) (w 0x12b444c810f0c42 0x4044eb42138926 0x384022862284a7 0x40455a813d01ba)) (q (w 0x18e409381e10c56 0xa5416786ab0cb6 0x21dc198832f0532 0x218c41a87f71136) (w 0x94c31081010926 0x11643182130fa2 0x12c169896f1645 0x37407086230092))) (q (q (w 0x49e087813b027a 0x22840b083fd16b5 0x18ac10382090f32 0x21dc09e812700da) (w 0x80408787f71136 0xc0c547833314da 0x12b45e688990c42 0xb8c17282e10fa2)) (q (w 0x124c4318835008a 0x1f441728250808b 0x1143da8225113e 0x20d442680cb00d2) (w 0x5544318b31114e 0x169c4ff404590c6 0x32e2df860480d3 0x49e35a86a7141d)))) (q (q (q (w 0x786473840307b9 0x84e390863b141d 0x1442022c3190089 0x94627284e906f6) (w 0x18ac129c1071639 0xc0e06e8b4484ff 0x165a022c0451035 0x131c195c5930b7a)) (q (w 0x18ac31986730eca 0x121626684848807 0x5fc26385ad0b25 0x2fc12645118e4e) (w 0x16f62e286048b37 0x15c42b7837d0a1d 0x1602287c1df03ca 0x1114398465b8aaa))) (q (q (w 0x126408785f48ce7 0x206c18f80448beb 0x27d402e83848dcb 0x26042fa47098a7a) (w 0x306c2c145f5821e 0xe3c5e64725935e 0x2852393cabf0196 0x2f6c2a9478b87fa)) (q (w 0xee61dc85528f33 0x1ed628a83fd0b05 0x2f3a1edc39307b5 0x1cf429847d18f16) (w 0x1fde262853195ba 0x2dc2124c249184d 0x1bd4432481b80e6 0xa743e3483590e6))))) (q (q (q (q (w 0x20164028240909b 0x227e46e84991165 0x1da419785ef0bc1 0x18a432c81128bdf) (w 0xcdc19d84588227 0x5bc05688048cb3 0x22961038332900b 0x262c55548a78532)) (q (w 0x1ac417d496f81ca 0xa5431542fb84b2 0x1dc03c81128d63 0x7cc0f589529303) (w 0xd3c1f38a9a9317 0x20ec289883e869f 0x27060818a6e931b 0x17a4222838f08e1))) (q (q (w 0x282624c8b6693af 0xfec28f82270b05 0x279413887aa943b 0x279451387ae84e3) (w 0x6b62df81ac93cb 0x289e53e849b14d9 0x27020dbc1b71821 0x11e422a49c18936)) (q (w 0x24cc53d8af50e02 0x1e8c14e879088f3 0x29f627e8ba694df 0x1d02547c3991575) (w 0x127c3664ae58c46 0x188443144a38946 0x136c26b85dc95e3 0x22640728836963b)))) (q (q (q (w 0x2cc626984f29133 0x302c4cd83b50901 0x27a59dc49715ba 0x9b43a84b4587c6) (w 0x2d56087882c9697 0x160a5adc493127d 0x193c0734b5f8a2e 0x193e1be8a1e81cf)) (q (w 0x148611385210aed 0x11fa50fc2370d59 0x178a205c4810816 0x13a25b3c621053a) (w 0x1243174b6986a6 0x213642687de96d7 0x2dde419829d1129 0x2e06189829d0d49))) (q (q (w 0x1b6a5c2c4ad0c0d 0x2e36007800b0022 0x28ae31081591455 0x200c45d88811239) (w 0x2e565da857e923b 0x1f2a5cbc14b0f95 0x126c5534b998936 0x1e32553c8550f92)) (q (w 0x15725cdc14b02a6 0x10ba183c189060e 0x250c42e442f8ea2 0x2e860a58ab4973b) (w 0x21b2513c14b144d 0x1eba0aec7bb02ba 0x11e25d1c155029e 0xc3c40c447981b2)))))) (q (w 0x4453c842e974b 0x3c00587fc885f 0x8a45c647fd8022 0x87419a4ba7843a) (w 0xe9c33f4ba982ca 0x2eb621c81aa8cff 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1116972981198831736),(17,37783396492972694723559456),(20,1540294300586926102),(26,128106460790951),(27,576527280341049400),(31,92368641532038),(34,117660227911766),(40,66497856829283426775498896),(44,936862535503929483),(52,1139543212648267893),(57,1139543211507310793),(63,986402681496150155),(65,1040445877024596103),(71,139104932995265),(72,576493741612023834),(73,9187577560622870315190),(74,1094502817254269082),(75,2066283061724913541134),(76,62871780364736984255660168),(83,4722929496600915443744),(100,136904768659640),(101,1139547611231649980),(105,1139544862318100653),(106,1053963273782280392),(115,118477903405421912725274630),(118,1139544858761240749),(122,3022976),(136,1044962121573015718),(137,1825580289944514897476308764278790),(138,4722911480551326548000),(141,990912328639144093),(143,1058466323049701515),(144,102265051635847),(147,11843327642267988451354),(151,1540294300586926150),(162,409875400215470105),(171,96718788228419618215272465),(173,193521629995025),(174,1080969473886650401),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,124804368777350),(190,138554908754100),(191,14905419600110310195234),(192,95117554827398),(193,99515601338502),(197,118211728761031),(201,1324087979945549830),(202,1324114368224616454),(204,1121523315976560841),(205,68311392898444387619962934),(207,2535600817311215543840439949131810),(208,819750800968704134),(209,1049465169229701254),(210,4722929468560952786973),(213,511805950012342414503419297276739015213122),(214,76473745663672971553325268),(219,70126220951324129169359015),(223,14430044313),(224,56826044448500371395133588),(228,1751932143837470730),(229,1342130966025822218),(230,1085496717980590253),(232,8707921672960638042284),(233,1053944579064430763),(234,1053944578930204810),(240,1080977723579564174),(246,18777373889420711876228171802628988962),(248,66496823744058005491155082),(263,277328793864097631546246447120),(265,13023919262985399754778),(274,117659959230487),(286,11289668611578937106450),(287,8634116677871190270033),(288,11289920815357093109778),(289,508966138500735008),(291,188022327492663),(292,1094498968963309715),(294,837769598330101906),(295,1089973376620331187),(296,891425031574052344718489354278),(297,14351864159359312551942),(306,126034796609696959604080660),(312,1116992773347090489),(319,2028404386283927211470834052063238),(325,100067437764751),(326,121510666248348),(327,1040449725315334286),(328,968387729405624455),(340,2028399433919380983149711151349784),(343,15089733922307694616582),(345,66526628151328),(346,35738154827808),(348,8120827936),(349,11806479223652350337056),(350,114859759342597481028821024),(364,12886081569),(366,14942272563556993163270),(373,11585118260682304167978),(376,123617277192009961460531234),(380,1630361895557636173),(381,2515266397298923009767857142906908),(382,1139544861982597307),(383,1139547609687875765),(385,14351864157160289263626),(387,9335151511563211907253),(393,819754099772031030),(403,1117024664487215302),(404,1044962120431968431),(405,921139219441970303187357696050),(406,11806479192865622130736),(417,1058466873409249419),(418,16309305557),(419,14794739153262386675778),(423,4722758339472834953238),(428,247614002861602096447494873094),(429,1085496717511106767),(430,2434149150677748454006948261855266),(433,133606435250389),(437,968388282986668167),(441,1396163716999209010),(449,5050924178894851949597395089244358),(450,986402131404865678),(459,262466865186225991416331493382),(463,120960977551507),(464,12175256455500821782538),(465,12175328513094859710474),(466,12175328519691929477130),(471,1062978719844090062),(472,73148646153823890047664334),(476,13429788193594314154028),(489,1139544860908757149),(493,936862535235256395),(513,4125806661722910743014263376384913609589063714),(517,57491443542417847953778846112267059206),(521,1044962122311000233),(522,12470404365078758055954),(523,12470512451469814947858),(524,12470512453668838203410),(527,37783396492972694656450592),(535,8966099522201434030248),(544,120410080870554),(550,1139544311555596466),(557,118211661652110),(567,851282596369686674),(569,132502963200081),(572,576510785921220633),(573,3506241),(574,1094503917571195086),(578,9335174031210683621558),(579,1139543210836074669),(593,15052993575241854238749),(596,1139544312226996437),(605,66528239034471),(611,194620672491619),(612,224308023345251),(613,127007821783239),(615,15705358563),(616,16242229475),(617,16242262243),(623,128457260727661745998151750),(627,1504253408134668358),(629,1139531116342476954),(630,69521130766643865874161798),(637,8523413693231168536710),(641,127008761233447),(644,1121529913046376658),(645,8892371093253520957623),(646,13355924648406880313355),(647,7464818089662154145019176805572648),(648,549957784193497929607120731413282958934050),(652,4722929499351238410332),(656,1085481323140030609),(657,9150670557827942711496),(658,9150666051479267770566),(664,576519582752784426),(669,3514715),(674,986403781008212107),(677,13577380167729594302541),(678,9150670557827942441133),(679,13429734148749316948012),(680,235859404841030),(681,13429788193594314162220),(684,1044962122311327951),(686,9335151511563211866284),(688,9298240006267967209642),(690,316932297315501115712523730970),(699,1085495067438088337),(717,950361788171845811),(727,98416425255046),(728,576524531696156754),(732,13724918087124272185396),(733,8966135548799832473746),(734,1139544311153205436),(737,114852675792886373519163437),(743,139104664223925),(744,9335169527061367193780),(745,837755298839748666),(746,1094498968963571890),(755,1094495120403939478),(759,8357145077019869316715450512900128),(762,1032536902406541046956813680699),(765,28455182449),(766,136355885326525),(774,3539072),(783,9335137998564434337968),(785,14351864145614343323654),(786,8486466158039661658246),(787,14499438098204019736582),(788,14647012050793696149510),(789,14315123789751604543522),(790,2312442300355490579888528234397714),(791,14942159955973048975366),(792,15089733908562725388294),(793,15089887040847405711394),(794,3449143),(795,3481969),(796,3514655),(797,3547451),(798,73450582456316567458594962),(799,9335151512113035043016),(802,193138594659002634868287946758),(803,3481873),(804,1040449725315375251),(807,2434178864865653283477311055216692),(809,3449113),(810,3514649),(811,3547417),(812,188022327369750),(813,1139543212648169648),(814,563016481593065532),(815,3383583),(819,139102986346675),(820,2351232),(821,14499591230488700059682),(822,2271899778577775211286597128749090),(823,14794739135668052885538),(824,14499591248083033849922),(825,16175046832),(826,4722911482202405928992),(827,10884029392041627942946),(829,8523413684433464967302),(831,71032730817082911062605962),(832,127007083511974),(833,262473513392650549699564290058),(835,2711851),(836,113809252556943),(838,986406529988247702),(839,3186995),(842,3350835),(843,3187015),(844,2892087),(846,1292603467974180896),(847,576511335945879578),(849,3547447),(850,1116991675178483832),(851,3383611),(852,3416379),(854,576493741612089370),(855,8966104026352293486731),(856,960671696029278924051612762146),(857,1089951383434608754),(859,616566985867709920896671506464),(863,3547457),(864,3219787),(865,1040455773166624934),(866,3252579),(867,14647165200672710262850),(868,3285329),(869,14942313105852063088706),(870,15052993570294320398402),(871,11437499272096421175334),(873,3318099),(874,8634116677871190278351),(875,3318109),(876,3187019),(877,1080944184179867760),(880,4722884453457749270607),(881,2810191),(882,14362820694),(883,3514703),(887,70374045990929),(888,3187027),(890,8389353504),(892,127008023150791),(894,69823804979453883109982342),(896,3514711),(898,3383643),(899,986403780538114202),(900,8670987648569691422859),(901,2515266406971510306941989988876316),(903,1044962121573064870),(904,8486470663288824971407),(905,1035945575999725770),(910,113808983597131),(911,1139544311085990042),(913,129207314849999),(914,1121528812594921617),(915,9335174031207529119901),(917,1121528814205984976),(918,544999333566218272),(919,1121528813870399654),(920,16174973104),(925,16980517099),(926,3416427),(927,3481963),(932,126458200121478),(934,13651113095330943262770),(935,563012083009781840),(936,98968060395688),(937,139104597410001),(938,8634112159971199967296),(939,3416435),(940,3449203),(943,123616834470152191827386402),(947,96718788228419618752167965),(949,13208413748962376736809),(950,1288077325875019790),(951,1121528814205796553),(954,2454431560583041301546289728946210),(955,2629760),(957,576529479028670524),(958,9187577560622266269908),(959,921139219441970303187357958226),(960,1080966175620202523),(961,1288072926284955665),(962,76473450488742895968469198),(963,837771247731761298),(964,1585337445967462429),(965,1085497268072161425),(967,1585329197416046624),(972,2515296122368525333366585419956258),(980,3209985700644520198158),(986,1085494517279621265),(994,1504264403250921486),(1000,76473450484245341574242449),(1009,1657386792527921231),(1010,13355924648408021327914),(1012,819735405792378934),(1014,837768498281513018),(1016,864771402066083904),(1019,4722884455657577725994),(1020,14315123807345938333762),(1022,981883686357368922),(1026,282270278373146871828672757766),(1028,1414163272303001629),(1030,1414166021082071069),(1033,562985691509047338),(1036,864790096045736000),(1037,5132046387553455102183249538572491),(1038,1094503917571063974),(1039,8486466149785069477952),(1040,9335169526511208620205),(1041,1139543212648366256),(1045,73450730012249808406995078),(1050,1135026965750218784),(1062,9150404801458388541468),(1100,981902378725490711),(1103,1135043460169924701),(1106,96718788228417968478093329),(1107,96718788228417418722279441),(1135,1139547611231781052),(1136,1504264403250921542),(1137,196819561537571),(1138,1736913),(1139,113813011112078),(1140,9298280541963685626063),(1141,2629919),(1142,176473763954710),(1143,8634062630277010899082),(1144,1288079525166710806),(1145,86447346669393527330840598),(1146,38688024556625685391785998),(1147,3449209),(1148,3088705),(1149,7600878270131204579382),(1150,1094503917638443206),(1151,1761433),(1152,8486321992267675230262),(1153,2028466291749516073564784185065478),(1154,4722911482201600622624),(1155,23622975553),(1156,1693419988130340967),(1157,4722884455657577693222),(1158,3383424),(1159,3088695),(1160,71032878391039350506381512),(1161,70376865300536),(1162,139104060244156),(1163,8590589984),(1164,8486466158589753508040),(1165,1693419988129865753),(1166,594245071879327059109264850984),(1167,3481959),(1168,1288059731944095769),(1169,70376865202232),(1170,68727597850680),(1171,1058466873409683663),(1172,116562125701262),(1173,157233853964302),(1174,116562259992721),(1175,3547423),(1176,1080983767806247005),(1177,3506304),(1178,111225898316026438285582384),(1179,10551947485560669921312),(1180,10551947485561072607287),(1181,8855139778499468304443),(1182,1139543212648112304),(1183,1139543212648267957),(1184,932355637073027214),(1185,1288079525166710798),(1186,1288079525569585166),(1187,1855549572299366432),(1188,576493191252230170),(1189,282280554095039643588122443794),(1190,11437526296992653131814),(1191,1103511116020621519),(1192,14020088512500382261301),(1193,1121528814205984944),(1194,2629947),(1195,4611978784842518511658),(1196,1139543212648366288),(1197,1139540462862180509),(1198,1139547611231568050),(1199,4722780861869622296598),(1200,3514721),(1201,2892097),(1202,3481935),(1203,105563317870616),(1204,105563586306076),(1205,914332989407846546),(1206,4722780864068645552154),(1207,3209985700644520198170),(1208,2580767),(1209,105565599572026),(1210,119859653386330),(1211,1040449725382910154),(1212,3440768),(1213,3383607),(1214,14832844956),(1215,2629943),(1216,1825612478804273427330400673480719),(1217,3449175),(1218,2810143),(1219,391851652635901974),(1220,3383639),(1221,1121528813870096557),(1222,9187527987483609186358),(1223,1121528812326559913),(1224,3416445),(1225,1139547611231699122),(1226,1094504467595583658),(1227,3383631),(1228,2892111),(1229,3416411),(1230,968388282987126926),(1231,184170345349134),(1232,16644571265),(1233,1139544862318485692),(1234,1085494517078286505),(1235,990912328639307915),(1236,1134992872366907451),(1237,576496490458251296),(1238,13208413754460270542886),(1239,132505379938449),(1240,132505111175335),(1241,133606435250377),(1242,1035930179346415643),(1243,70370891841550),(1244,16174882992),(1245,1080977723311128718),(1246,96718788498638895130804256),(1247,1914091969341636678),(1248,576510782230208534),(1249,1040445877024571527),(1250,8634058125027579117706),(1251,3383667),(1252,132506789404884),(1253,7084382987553988771984),(1254,120410953375944),(1255,3039543),(1256,968387732895285383),(1257,139104060145757),(1258,113812742193233),(1259,9187577548526832779416),(1260,2028448957264014187361744988487686),(1261,2028404384168011861222355525255174),(1262,13872528070710057934904),(1263,9150639008432972570679),(1264,936862532081139847),(1265,13651153631026661179442),(1266,1116998270905163831),(1267,1058466322915647630),(1268,1080977172481056822),(1269,132505379938511),(1270,9335174029561348980936),(1271,12953501750),(1272,1058466322848465038),(1273,1085497266394235024),(1274,129207784038539),(1275,13872528070709923864632),(1276,1139543212648317098),(1277,16980254908),(1278,792358097817877920940061818912),(1279,1139544862318485724),(1280,13651108582383788974135),(1281,139103053766856),(1282,1139531116342493384),(1283,136355885498548),(1284,576529479565533244),(1285,130307833077937),(1286,139104060407989),(1287,11585073225236054728730),(1288,11806479192865622065184),(1289,14020088508102268911676),(1290,1085497268072218825),(1291,1630433364417462346),(1292,1139547610761879752),(1293,132506722107441),(1294,1121528812259319953),(1295,4722884429816101527578),(1296,7584055375),(1297,1058466323049865370),(1298,1657386792527913033),(1299,576510785921409053),(1300,562985691509030944),(1301,35738087718941),(1302,1728712),(1303,1094495120404332698),(1304,3449191),(1305,1040449725315760270),(1306,9298276039463032750258),(1307,7084252354570109820987),(1308,118211594215559),(1309,1810632),(1310,1810641),(1311,1085485721589465289),(1312,2007240),(1313,2007177),(1314,968389382498336903),(1315,120410819149978),(1316,118211594018951),(1317,1914089222441615402),(1318,16616688732438838669006218255830958086),(1319,986399382491603098),(1320,139104060407869),(1321,16980476117),(1322,120406858768467),(1323,73450914556265487358607560),(1324,16913006721),(1325,117661570228358),(1326,2028466291749516060052333485178886),(1327,13208386729564038815782),(1328,133605831188693),(1329,1094498968963555482),(1330,1058466322915647686),(1331,118211594494102),(1332,1058466322848104590),(1333,13651113095330339184727),(1334,157788509274144),(1335,9150404794861318774800),(1336,76473708765689468830515373),(1337,1288077324331466777),(1338,2842911),(1339,37781330205426611501801486),(1340,124806650757288),(1341,8590688288),(1342,132502963167313),(1343,1040445326933483655),(1344,1099011914909573335),(1345,133605831123122),(1346,1099011915513651410),(1347,1292566082363932698),(1348,139104597278893),(1349,1053963273782313166),(1350,2066283061724913516558),(1351,12765709907790410670106),(1352,7505387856700126030729720984199195),(1353,1094495670428213395),(1354,121510464995478),(1355,13356005721448725102666),(1356,1121528813870252208),(1357,4722758340022389440534),(1358,3394610777814538125334),(1359,2914918868503589240846),(1360,3473536),(1361,11437499272096421175318),(1362,1121521114201645228),(1363,104580717310647218387673146),(1364,1135039612953886928),(1365,1288077325875019802),(1366,103375185313601849316196424),(1367,119857236893723),(1368,576504734916231182),(1369,1396163716999208998),(1370,1288061931168702486),(1371,7933050324479804768394),(1372,1040449725517127830),(1373,1558314196654440474),(1374,75264524642109965081100456),(1375,1139547611231748280),(1376,4722726814275510779936),(1377,2066283061724913549334),(1378,1288061932712206361),(1379,576504734916231190),(1380,11806492703664571342873),(1381,70374851346461),(1382,391851654179455002),(1383,1585337442880790560),(1384,70374583222327),(1385,14905496164052754554914),(1386,134703060787329),(1387,4612095889977903415318),(1388,70374583222294),(1389,576510784042172438),(1390,3408000),(1391,70377133047837),(1392,133605361344712),(1393,623987674079266907793443209364),(1394,13466420430076284846086),(1395,1053962173532463302),(1396,4722911454162376327200),(1397,1044962121035858055),(1398,12322888959833724805134),(1399,15200693646216236204092),(1400,117660630130774),(1401,2515308503280075497729613917339700),(1402,70370891874326),(1403,576491542320398358),(1404,14942425704639981224002),(1405,19940793260981850140194676532354359330),(1406,15053106169082238533698),(1407,1324114368828596230),(1408,1040455772629491847),(1409,1324114368224616471),(1410,113813010128967),(1411,1058466322915647623),(1412,8590688336),(1413,8670956117324985655441),(1414,13208413754460270772294),(1415,139104396075209),(1416,114363102445583),(1417,252569993078367505851036745734),(1418,1044962122311319758),(1419,1914089222441812010),(1420,1058466873409659027),(1421,1139544311555875029),(1422,206716776947813),(1423,1139544862251368668),(1424,1139547611231781084),(1425,1558296054712582203),(1426,1139547061408858332),(1427,136355079962836),(1428,9298276039463033012434),(1429,1121530463808970936),(1430,138555110105268),(1431,7302553858654636807934968194465862),(1432,1089999768255258790),(1433,70373106745400),(1434,1012721393541574235948188811274),(1435,23624032321),(1436,16617114724944771795730637837180223498),(1437,576510785250131994),(1438,2535548816574497813501294384840738),(1439,103375628089504463476916294),(1440,576496490189815840),(1441,123616539322239865447612450),(1442,6493974569610130817105),(1443,792729752825872427),(1444,792729751214448679),(1445,134702188298408),(1446,145657470096019569166547312004427082432546),(1447,9335137998015349260457),(1448,9335137972173134995613),(1449,9298280541963685781712),(1450,837769592356388891),(1451,4722929494952654798896),(1452,792729752825061391),(1453,1139543212647948381),(1454,12175256455500821782571),(1455,1085494517749383337),(1456,120960977158227),(1457,35738154893344),(1458,157240296472602),(1459,1693419987324641335),(1460,13208332681419566997542),(1461,122406174399872410482499590),(1462,576496490458316832),(1463,69521130771167260804972683),(1464,579425459663930110651060019400),(1465,70730646931632093585334472),(1466,940873120095320660024565923891),(1467,9150512902143969075257),(1468,34758794281953104350101526),(1469,1139544860908806301),(1470,8929215044004330766538),(1471,9298240006267967594703),(1472,74960116241692341310070841),(1473,1139547610493149365),(1474,1139540462795194525),(1475,819750800968704143),(1476,2028466291749552967052931537059858),(1477,9335169526511544615120),(1478,1080962878159519856),(1479,9335137998015014060238),(1480,2271889873848535090615370251567138),(1481,34760602292582301121044559),(1482,109416679050727388246532170),(1483,105563585773601),(1484,864776896603971648),(1485,10470162465),(1486,86447494099196842124509198),(1487,1139547061341741270),(1488,157234122432534),(1489,12886147105),(1490,76471642491624498616574016),(1491,7121253957702868148336),(1492,7121289990348513452177),(1493,9335169527061367455956),(1494,4192714342501109067042673581198383764789067842),(1496,1540287703248683087),(1497,990912328638898323),(1499,7383693401798483610300883088785451),(1500,188030649032774),(1503,8966203116541158547657),(1505,931039717589282765553613455432),(1510,139103053611165),(1518,132506990485703),(1521,120960977158219),(1523,1085494518957547718),(1524,1085494518957662409),(1526,132505110683753),(1528,132506990485680),(1529,2039961),(1533,70376328126496),(1535,9335174031210750632136),(1536,1044962120432017577),(1539,121510733349021),(1541,70374918848544),(1547,2040023),(1548,12618090917005437362255),(1557,8892393620597372199057),(1558,1135039612953878729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d20e8c55503a1 0xc245d44b9d973a 0x217408788b49753 0x46608c848a975f) (w 0x1572193c369064d 0x174c42740ed81da 0xfb41f78bac8917 0xae453d84bb0ed2)) (q (w 0x1eca2e9c4ff121a 0x5d429e4bad87d2 0x1e341f987da976b 0x1ae0fa806a8f1b) (w 0x2e9a0fac16b15a5 0x18442a54ad38446 0x24d630b89348a97 0x29c21aec4d706b9))) (q (q (w 0x13643364a718312 0x1e6626c87988cdb 0x2cca482c6191209 0x5ec2874b338c42) (w 0x143e0b78a4c82f7 0x692504c6131411 0x2c740d541a58c26 0x293630c8ace8357)) (q (w 0x2d5a567c61b15d1 0x8843924ae98c22 0x27060a589c08e4b 0x2d420d2c1590349) (w 0x184c2fa4b518622 0x2d5e1a484008beb 0x21da2e7c5cf0c09 0x5cc27d4ba78cb2)))) (q (q (q (w 0x2e005800f0022 0x3e272802506b1 0x20221acc4270911 0x126c459480985de) (w 0x15860ba85609777 0x123c202849312bd 0x58407e495f8922 0x2e644324bbd818e)) (q (w 0x2f0618f80009733 0x21825cbc155172d 0x12b42464bc582aa 0xfe01f80fc978f) (w 0x2daa5e4c1550fe1 0x4c25b5c17f0036 0xb8c319413184d6 0x2f2e25687de84d7))) (q (q (w 0x162414c31f1051 0xa94452405980c2 0x27e40f38a7080c3 0x27e451a48a583a2) (w 0x5e40ba818302ee 0x60e2ab854c82eb 0x155e48686b513f9 0x7464fc81e703a1)) (q (w 0x21820f3c5ff0c3d 0x27ac1ec45ff903e 0x252e0eb894a8c3f 0x1424fec2a5041d) (w 0x15c3124a3582d2 0x2f42d24bcf80be 0xfec03f4bd18176 0x11061d3844080ff))))) (q (q (q (q (w 0x2a2a5e9c0cf1571 0x6042b04bd58842 0x158600383b28303 0x2c520c0c1790301) (w 0x2d844f14bd78a26 0x27964f2882e93c7 0x2d86307861111a9 0x1e9223fc10f08fd)) (q (w 0xb9c5094bd980ea 0x2f7e0aa886a97b7 0x1f025f0c15510c9 0x35c4764be588d2) (w 0xd2425848ed9592 0x2fbe18c800097d7 0x2fd61f5869d0f05 0x2fde14f818f0509))) (q (q (w 0x17d633086a90be9 0x20ba258c4450961 0x2e8c53d4bf9863e 0x22241f488ae97fb) (w 0x1ed610d87b49807 0x2f22602c2a30c55 0x18844364c0980fa 0x23fc5fe4c0d8c3a)) (q (w 0x21b25fec9a10926 0x2fbc5fe493b9276 0x5761f4815c97fb 0x11942588bcd12f9) (w 0x1bd442e44b197fa 0x88411387ec92fb 0x2ff618e80008443 0x261a362c6c50e85)))) (q (q (q (w 0xc6441340d981b2 0xa243c3474390de 0x261e10880008513 0x20ea607c98508b1) (w 0x23d4c89d0f52 0xc5c022489d83fe 0x304e03a813e9823 0x4040ab88eb0279)) (q (w 0x210418f8826982b 0x1ace1d486b29837 0x1d2c25f83bf0ae1 0x12fa60ec3ed0e2a) (w 0x4f260fc3e5092e 0x2bc4ec4c218202 0x28c4ec4c23886a 0x10a455c443b8876))) (q (q (w 0x26664cc84be93b3 0x7be39581ef1531 0x34407c80a30275 0x34630c8b088147) (w 0x27a584c1550e85 0x19a40a0409f947a 0x309e497813e984b 0xd2a020c3910081)) (q (w 0x13cc0cc81b90192 0x18d455940c98a36 0xe1c532451b8cc6 0xa44324c298716) (w 0x1b8e37183d0985f 0x25ba618cc0f0281 0x10342414c33846e 0x29d653a8482986b)))))) (q (q (q (q (q (w 0x262572cae50aa5 0x188440c40998436 0x30e660b89a0986f 0x754003808709d9) (w 0x188443441d383a6 0x30ee310886a89db 0x18844378c33105d 0x160c28e8b729867)) (q (w 0x30da5b9c65b1532 0x30f652c848704de 0x30da61fc10f1865 0x29643038a0d090e) (w 0x310e11b88569883 0x2622c62110dd 0x24a44dc81fd83fa 0x311e1c38349181a))) (q (q (w 0x263e4d0898f1879 0x15e41ea81b91139 0x9bc4c781d3186e 0x156c61c85e905ae) (w 0xe0c275860514a6 0x111c52c8a03087e 0xb5e1d38c470696 0xf7c03682d90279)) (q (w 0x3fc52982d70aea 0xd2c52c843f09d6 0xd1462242d7988e 0x198439e852b098a) (w 0x30ec26784ed05ae 0x280c1d383930706 0x294c29f843f088e 0x268452c8c470696)))) (q (q (q (w 0xb6406c896685af 0xd344d08bf315e2 0x10fc27580ff05ae 0x29646238c390696) (w 0x2b8421840d9981a 0x280c502839f087e 0x36452c8c471872 0xb5e043800081b3)) (q (w 0x272c06581fb1661 0x111c2228b2b131e 0x144c39d81ef0696 0x36448c83dd16e6) (w 0x296461c8c471342 0x262c134842e83f7 0x134c0dc80cb0b46 0x2cac28984f109f2))) (q (q (w 0x340ea889c8373 0x15e416a84ef0512 0x2c842d1859f1316 0xe0e5958a590196) (w 0x25cc36786210335 0x17642b18a5905fe 0x182a0cdc29309ba 0x66c61b855b1316)) (q (w 0x4bc0c687030d46 0x134c62280c909e6 0x6e41a683d70706 0x30e457885131656) (w 0x1cec51e80d912ea 0x27ac21f844714b2 0x29642ad8a528193 0xf564c284548337))))) (q (q (q (q (w 0x147c2ba8a0d186d 0x25ca218ca590bd2 0x418e82d9187e 0x2bc41378c37055a) (w 0x66c21886050526 0x111c51e80d912ea 0x296461c81fb13d6 0x324267859f1342)) (q (w 0x27ac39d8447087e 0x303452c89a103f6 0x296439d8c0c8337 0x36461c8b7083f7) (w 0x9be0fd8c470336 0x5a40a2812b0f95 0x1c02a8bcf0f5e 0x2394224846b0766))) (q (q (w 0x30e4431826f07c6 0x66c51d80d910ca 0x18844d081fb188e 0x2cac4c7860481b3) (w 0x32451d834b088e 0x311c52c89a1181a 0x26400040c981b2 0x7fa035c07f00d6)) (q (w 0x10401380850436 0x74c40d806b0002 0xbfc5f98c170e26 0x263c5958555061e) (w 0x156c61b8ad50c0a 0x303450e8a591882 0x3032013c9a10192 0x2020c0c907f6)))) (q (q (q (w 0x9c339806b8436 0x9e60680c90082 0x305c3a485610e25 0x1884430404195ce) (w 0x137c37f407f804e 0xd4c5c98c190a7e 0x7145724099898a 0x305c57840c9838e)) (q (w 0x1fc4d08c0d0132 0x16fc1a2877c8133 0x29644ba8099188a 0xe3c2f440999342) (w 0x167c57080bf0512 0x25a206cc5bf1326 0x86c16c8c330202 0x2bc430284ad0002))) (q (q (w 0x30dc60b8c3d1706 0x17a42ad8293037a 0x26406c857d0b06 0xb0426784ed1876) (w 0x51652c89a1181a 0x51206aca0301a9 0x1dbc23283b10bf2 0x36406a8349071e)) (q (w 0x296461d84cf0132 0x13b460689a1004e 0x303452c873b0582 0x2645fe89728133) (w 0x13e40fc80008133 0x1814222834b070e 0x16fc55f81bd187a 0x256460b8b1509a6))))))) (q (q (q (q (q (q (w 0x296404c85131532 0x26660689a1004e 0x14fc5c98bd709d9 0x30ec2308af100fe) (w 0x28f439d8a8b12ea 0x111c2cf8c45004e 0x303404c89af087e 0x26bc5298a591342)) (q (w 0x1fe6068a590132 0x6e41b8802f0705 0x1cec26984cf1516 0x1fc2238461087e) (w 0x26840138a59135e 0x303404c838b147a 0x9c04c838b0802 0x7940ee82d0804f))) (q (q (w 0x26613889e480ff 0x2fc206acbc1105d 0x267c1e640d9930e 0x66e28e8582828b) (w 0x256a0e9c5551431 0x280c30241fb8ab6 0xa262aa891484df 0xb062c9875912f1)) (q (w 0x23b217fc493097d 0xd442714371829a 0x10c65bb88608707 0xedc1d186870395) (w 0x11fc24181d9009e 0x18ec29d82d3059e 0x43c2cb875d0eb6 0x13b6380845889bf)))) (q (q (q (w 0x1b9c0a0845107a1 0x5041e4845888a3 0xfec2c041418906 0x20401c809c8793) (w 0x218c18a8c108073 0x292c55044ef82aa 0x147e24c84bc89e3 0x2bba022cbfd0089)) (q (w 0x15862a08611121a 0x132e49684cb07bd 0x130212cc2590c59 0x163c241457587d2) (w 0x6242e6855c8af3 0x17e60d98b908abb 0x24ca128c27904a1 0xa2c1ef42798dce))) (q (q (w 0xe64278428b89ea 0x167416d848c89e3 0x16761cc848285b7 0x276a308cb0d10d1) (w 0xb44024801b038a 0x24cc31c8af5027a 0x18ba343cadd0d52 0x23843e28047003e)) (q (w 0x185c4fb883a8e27 0xd4c56c47499086 0x77c13089da8efb 0x28c07c81b1002e) (w 0x6c609f80fb0666 0x3012130c2e70ef5 0xcc41978203040e 0x1f1652e84528ef7))))) (q (q (q (q (w 0x206e244896b0919 0xcba3b3c1490ecd 0x3c436d41b18362 0x9c56e40ef81de) (w 0x4bc44c8456913b 0x216c14e884691c3 0x2104584876c91db 0x22bc087885692b7)) (q (w 0x25a611b894892cf 0x26f2404c9711011 0x21fa4b5caa312fe 0x25ce19c833d0a56) (w 0x2c2446c829d0229 0x210418c886f004e 0x7524bacc17063e 0x7fc02c81e90a6a))) (q (q (w 0x16041b481a300b3 0xdac1ee83df0b06 0x25d446983fb0436 0x68e042831f063a) (w 0xfcc48b41e98002 0x7a43d08b090c3a 0x236c2498bda83d3 0x10144668bc7091a)) (q (w 0x22c422c87dd13ce 0x24dc07280ff0202 0x2c2418f88411556 0x2cca1b5c3df069a) (w 0x210423487bd0536 0xc6443782e7063e 0x2a644694459904e 0x80426083e307d2)))) (q (q (q (w 0x243435a87151422 0x228c072877d118a 0xc7c437884108b2 0x116658488270632) (w 0x9842f984390b71 0x14d6486877905ce 0xc8c0138b0914f5 0x303c09d45b98926)) (q (w 0xf8407f8405069a 0xdaa3eec48f0912 0x1c0446c89ed0716 0x2b3c46d8779125e) (w 0x28a4486860d1266 0x210407287dd074e 0xc8c0138b09063e 0x16e442c80010ac6))) (q (q (w 0x210407289b68fbb 0x1f740368827063e 0x1f7619180271612 0x181c29f83e90ae1) (w 0x26ac46d874b05be 0x2c244498a29121a 0x16e4191802710b2 0x15c22dcc7dd0ae3)) (q (w 0x16e445181e983d2 0x228c5558c1a8ae3 0x43c30681e9125e 0x216458485711162) (w 0xdaa0f4c323004e 0x68c04288a3166e 0x18ac14a83728347 0x1dc03c82530a1e)))))) (q (q (q (q (q (w 0x22f4441895b1556 0xdae4208b09100e 0x220c14a871302fd 0x2bda2b8c807117a) (w 0xb84162862b0606 0x123c1c98571065e 0x220c07f810b020e 0x1ad45848807117a)) (q (w 0x9c49986e7121a 0xb840bf45718646 0x143c31782cf0b73 0x4f406e80e100ee) (w 0x183431d892f15ea 0x1e3a389c323004e 0x43c45885710926 0x1c040d188930e26))) (q (q (w 0x24cc38a8779125e 0x22f4441890d0c1a 0xc8c0138b09100e 0x209c3d0831f1082) (w 0x7a4104820b040a 0xd402c41a390b2 0x15dc1e483dd07be 0xfec18f821b010a)) (q (w 0x68c4698001006b 0x7a613f813c80b3 0x38414a829905c6 0x26dc5a089ab125e) (w 0x9fe19180270c1a 0xa441c284290d65 0x228c45880ff0d1a 0x33c0728943027a)))) (q (q (q (w 0x2c2430689b7125e 0x18aa1e4c323004e 0x4e418182cf05c2 0x2bdc12986b08ae3) (w 0x18ec287857115ea 0x15c619180270c1a 0x15c410182e31355 0x9c48686b5114e)) (q (w 0xf2403780710646 0x2c2440388bd1106 0x384129813c8793 0x18ac30689b7125e) (w 0xccc197820305c2 0x229c40388bd1106 0x1ac619180271612 0x24bc070820303d1))) (q (q (w 0xa5430689b704fe 0x2c2440388bd1106 0x229c3588323004e 0x210419180271612) (w 0xf240368777063e 0x2164000831f1082 0x1643d08323004e 0xeac0e7853c80b3)) (q (w 0x7a60728456839f 0xeae14e845911b1 0xf261a5855514a5 0x2f7449e85150651) (w 0x27e426883c90aaa 0x13440e983ae8653 0x74e49e855512a6 0x43c2d3863f1161))))) (q (q (q (q (w 0x1a9c47b82d10bbe 0xa7419786b50d72 0xa2416f81d311b2 0x7dc49e882309fa) (w 0x9c58483290386 0x74e18f88410646 0x2c2435a83ab1379 0x236c4868323004e)) (q (w 0x9c18f884103a6 0x444988d30646 0x22c420d8a8a83a7 0xdac38988a3021e) (w 0x2c2440388bd1106 0x1834351892f1126 0xca64208323004e 0x14bc07f8be31161))) (q (q (w 0x75c0f182d109e2 0x1cf4306863b03be 0x1e42b8436b95ba 0x9fc171829900ee) (w 0x243435a83310666 0x1ef213fc323004e 0x35c45188d908d2 0x6bc47889370bc6)) (q (w 0x2a2c19488b10366 0x2334222843f06d6 0x1834497890d0ed2 0x210413f8323004e) (w 0x22f44038b091126 0xb0c19743299106 0x9c0d381af0502 0xca4398436b8646)))) (q (q (q (w 0xc7c420827f0402 0x16444981d3104e 0x22f444181a311a6 0x1d0c42c8b09100e) (w 0x280c4a789fe80b3 0x1c220d1c3f713d6 0x1a140e541d3874e 0xca64978b648397)) (q (w 0x239a1d5c0d715b5 0x35c47a43af874e 0x53404b43c98536 0xe4451d44598536) (w 0xf8c4e1439181fa 0x394607876c89e3 0xb0626282c08c7f 0x260c53d8a5508a9))) (q (q (w 0xc7c412468592f2 0x1ace61788628d63 0x250a384c74d1159 0x11ac15f46698cd2) (w 0x62439285c11656 0x2f0441642bf830a 0x111c4dc847088d7 0xdec2b644719656)) (q (w 0x202455a471386f2 0x1cc610b80008e4b 0x21ba3a1c08507bd 0x9c43588690582) (w 0xd242e5826e8583 0x172e10d858284df 0x23a6c0810001 0x10842d147778112)))))))) (q (q (q (q (q (q (q (w 0x2f1c5cb47a18b8a 0x88c15b83348f7b 0x167e2df859e8447 0x2e8a3eecbef004d) (w 0x59c111480781ee 0x1e2630987888447 0x147a404c6151379 0x18742ba451f8c26)) (q (w 0x20964d38a8a8aeb 0xf22420c61d1839 0x186c03043c9829a 0x21665b7891880c3) (w 0x2fd2053c613014d 0x186433a486f82a6 0x1a0e0b686828ceb 0x17e2441c1491829))) (q (q (w 0x18544b545f989ae 0x11e60a784789127 0x308a309c61315bd 0x113c47048a38676) (w 0x45631081149163 0x29ea064c16d0191 0x186c2ab46218c42 0xc8c01383308aaf)) (q (w 0x4fc32f86b50c37 0xde30b8036918b 0x98228cc60f0a31 0x18745fd42618c2a) (w 0x6e64ff81b88c1f 0xafe4a982bf0abd 0x25122afc2ed0b85 0x20da2e1c2e70bea)))) (q (q (q (w 0x212a2fac7b701ae 0x167230bc889021e 0xfac605461d821e 0x55443848cd82a6) (w 0x2366476882c91a7 0x20fc436829d11a9 0x23b630788d491c3 0x23d606581f31641)) (q (w 0x22cc48cc29d1011 0x256e24c8896928b 0x21724b5c0e90181 0xbde4d487c905ee) (w 0x22221e9c5c707a5 0x8dc46d495b92b6 0xb4e16882d305ce 0x12e246dc0e51075))) (q (q (w 0x1ee20aec4bd02ba 0x2ec422a883b01b6 0x25fe07286e492eb 0x263e43683e910c1) (w 0x215a1d6c3ad0d5d 0x28b42d146af87d2 0xd2a4cfc5c70cce 0x267c3a88a791506)) (q (w 0x91c47d88da8ea3 0x2bf247dc45508a6 0x267e25e84c107ce 0x17dc15e81e30c55) (w 0xcc6198832f035e 0x1344d0c1d70d05 0x20fa026c2cf059a 0x25941e849a7863e))))) (q (q (q (q (w 0x1f400049a99542 0x40c08787c880fb 0x2852081caaf109e 0xb9443049bd8ab6) (w 0x18e422849cb8f9e 0x21c456487be88a3 0xa6c43249db804e 0x2d5441b49e58f6e)) (q (w 0x283610a8b4e93ef 0x138a50ac1490fb5 0x23b444a400f801e 0x286638a84bc91db) (w 0x14aa415c0091055 0x13921dec3b5077a 0x66a0d4c1b50352 0x2f420cdc34b13d6))) (q (q (w 0x12bc2de41b5899a 0x28e428581a08b7b 0x171c30284b1084e 0x13e44d881f914f2) (w 0x14545f489b9137a 0x6864fd834b06ca 0xd9642a84c510a5 0xd2a285c9011079)) (q (w 0x211a480c7231852 0x24bc47889bd863a 0x35c40380270c1a 0x44a50ec7af105e) (w 0xa14551801d008e 0x1a8c495813b0146 0x17843b9892f0cae 0x256443985a90f12)))) (q (q (q (w 0x217c01384c107c6 0x28e06b88070fde 0x35c3518aa31379 0x1e541cf86888227) (w 0x263c0ad83a713ce 0x124c27e80a310da 0x130425e85e307c6 0x219408987210ee6)) (q (w 0x20bc4388027143a 0x28e3d788070132 0x2089c37f0875 0x3ac3f840a38146) (w 0x1b9c1e8415b81d2 0x9c40f89a88d13 0x1bbc08789bc8ee7 0x204044879510c2))) (q (q (w 0x1e260008865004e 0x2922403c0271561 0x1d343ca481f884e 0x2184036880707d6) (w 0x1b8c5d848078eee 0x2bb2371c6df074a 0x42c37183e504f2 0x20bc18d8847055e)) (q (w 0x1fbc42f80270c7e 0xf444cb8a1884f3 0x124424683930926 0x201c07f8279080a) (w 0x54013852700da 0x2184434886308ea 0x20743c4881f0bfe 0xb63bb802d005e)))))) (q (q (q (q (q (w 0x3082017c3930ee5 0xb6213cc60d125e 0x1fc2016c02d0e9a 0x1dca371c057022e) (w 0xe4c511886100da 0x1d3601686e30922 0x1b431f807d05b1 0x137422785ff01aa)) (q (w 0x101421687f105ae 0x1374227802d0e9a 0x25941da8aec80fb 0x308454f8665074a) (w 0x18c436f8b970202 0x40461880df01c6 0x1f2c23a87ef10be 0x20bc5cb863e874b))) (q (q (w 0x17fc1d288470636 0x124420282d710c2 0x149c036804300b6 0xc6e03e84dd089e) (w 0x288c248802f10c1 0x1b418d87f1085a 0xbe26e844f005a 0x2e5c423802704f1)) (q (w 0x1fc408e87cb00da 0xb403e802f00ae 0xa1c351860c805f 0x13ec11680e5031a) (w 0x92451185a5105e 0x27d43f8842d036a 0x113c0178869099a 0x179a017c02d004e)))) (q (q (q (w 0x17543f880b7036a 0x218c01684cd13ea 0x2e8c4db407d805e 0x28bc067805b02b6) (w 0x218c013806d0bce 0xbbc053405b805e 0x2e5c501849310e6 0x1c442d38c29124e)) (q (w 0x2ec05a88470b46 0x1b8c3f887cb023a 0x109c016805b00ae 0xb603e802f10c6) (w 0x275a017c0850001 0xd2a02bc5bf17e6 0x34202dc3631366 0x301c493407d8932))) (q (q (w 0xd2453484210242 0x4860878482814f 0x22a445e8a6b1135 0x29ca0adc4db09aa) (w 0xac4f0427984a6 0xbbe4f58ae68057 0x2078c0f11489 0x15a4130431b839e)) (q (w 0x17ba1b1ca291816 0xe9638189890d7e 0x9ec41c88310d0d 0x81c12b816d0152) (w 0x2db404886ad15ea 0x95e30a82e71452 0xed623785fd0b45 0x1bf45c380310521))))) (q (q (q (q (w 0x10ac23740318d86 0x13ee2df859f0b42 0x11fa2d0c0d711e1 0x11bc098447f880a) (w 0x13ec0654131849a 0xc14184801089f7 0x16961f18bec8023 0x5b40b887e51001)) (q (w 0x14d63b285348bdf 0x14b4409875f0b16 0x17ec39f854105d6 0xb9c2b0860d0c76) (w 0x14d63af85348bfb 0x202435681350505 0x1a8c35f8295045e 0x1b3209ac2e70c1a))) (q (q (w 0x9841dd875f07de 0x193c2b74615826a 0x14b440985fd0b16 0x17ec39f863705d6) (w 0x158421c860d0c76 0x150413083bb05ce 0xbac1be8b4c85d7 0x2ba42b782990776)) (q (w 0x1afc2fd8637065a 0xb9c2b084390c1a 0x1b92175c54104c2 0x114c44a832d864e) (w 0x1b9c29485890796 0x6c22b45298e02 0xe8420a862f079e 0x165c54b8477015e)))) (q (q (q (w 0xdec28088c70a52 0x22fc442880b0d9a 0x1cfc49987010dce 0x2d8456e87570bf6) (w 0xb9c2b084390ac6 0x216c0e3854104c2 0xd72057c6f70dbe 0x2bc1a082f9098a)) (q (w 0x9842fd873f0ad6 0x2d842a085350ebe 0x8140bf885b0ac6 0x2be45f82091016) (w 0x134c05786150e9d 0x14d42c38237141e 0x221440582eb0bfa 0x2d84306863b117e))) (q (q (w 0xb9c2b084390ac6 0x216c467854104c2 0x216c2b18b61026a 0x4ec0388252815f) (w 0x15a43964135827e 0xc7402c42618ace 0x74e0e9867e80b3 0x42457a80ab0905)) (q (w 0xf32175c9330a76 0x12341c984931332 0xbfc244435d8922 0x51432f83930e2a) (w 0x5161ae80ff027a 0x27fa02cc059104d 0x24f414442ff83ce 0x103c06f814086bb))))))) (q (q (q (q (q (q (w 0x158412f8b6c8283 0x2db212fc75f05e2 0x17e2178c2f1053a 0x2be453d437b86fa) (w 0x18410183f102fe 0xfc648686b50576 0x2bda23bc2df06b9 0x9c57a8b6d058a)) (q (w 0x176c5b645018646 0x2052013c323004e 0x1f2a18bc317063e 0xe4c5484529820a) (w 0x12b4202848f0a6b 0x2622b3c0ff178e 0x16a42b045fb9782 0x18563b1877e8bfb))) (q (q (w 0x193e10581511451 0x15da332c68305a1 0x207402c45778436 0x125424b87f88cff) (w 0x125c1f284b88dbf 0x17562ea80588dc7 0x1bf63c880751065 0x1c463d180751129)) (q (w 0x36e3dd80db107d 0x245230cc6190981 0x6dc279472d97e2 0xba411982ce836f) (w 0x13ce4ae805885d3 0x26aa3a6c82b00b1 0x215c436893b142a 0x1de45ba474f8fba)))) (q (q (q (w 0x1f7448686ad0d3e 0x1f7407a85728ebf 0x15ce0f1866c81eb 0x1f7420685a90b61) (w 0x50608481408ec7 0xf32308c61110d9 0xa5402647739712 0x304a026c1af046e)) (q (w 0x1a763ee83eb0d3a 0x4661d48c070231 0x1623bbc99500b1 0x91402c4427884e) (w 0x17262e48058848b 0x1622e3c5c700b1 0x133402c45a38b46 0x134e2c384d2899b))) (q (q (w 0xcca2ccc59900b1 0x1f7426043338fba 0x12f63ee84bc8983 0x1622dfc5bf00b1) (w 0x1f742f045c58b8a 0x178e3ee85e28bc3 0x177a2eec7dd0bb9 0x107402c45df8fba)) (q (w 0x10862108058883b 0x162212c42500b1 0x10ac02c442d885a 0x15b63ee856c8857) (w 0x17da2f8c7dd0be1 0x1f742b745f78fba 0x17ce3ee85f28adf 0x12e225fc7dd097d))))) (q (q (q (q (w 0x161c12744b98fba 0x17062e08058849f 0xcba125c24b00b1 0x1f744db432f8fba) (w 0x1e2651780588eff 0x281a268c58709a1 0x1f744ee48078b0e 0x20563ee8a9a9027)) (q (w 0x16240ec7dd14f5 0x2ca402c482794c6 0x218e3ee8ac09057 0x2bda377c7dd0ddd) (w 0x2c8402c489b8fba 0x24563ee8ac6917b 0x2b424aec7dd12d9 0x161c5d5496d8fba))) (q (q (w 0x263e58d80589313 0x1624cacbbf00b1 0x1f7448648fd91fa 0x244e3ee8912921b) (w 0x18324cbc7dd1785 0x1f744bc460d8fba 0x26663ee8adc92f3 0x2a82499c7dd1265)) (q (w 0x1f744a449a98fba 0x26ae53080589293 0x1624d9ca8300b1 0x1f7457a44a98952) (w 0xec62c383b0936f 0x1624dec58716f9 0x1f7437049d795c2 0x27762c38b248dc3)))) (q (q (q (w 0x1621a2c34500b1 0x18f402c49e19526 0x24e04980588c7b 0x16248bc7dd122d) (w 0x1f740d5471f8e3e 0x55e3ee81568357 0x242a23ec47d00b1 0x1f742d8490b8fba)) (q (w 0x264e4c980588b63 0x1624faca5700b1 0x1f746054a079502 0x28762c38a709433) (w 0x16246fc8df00b1 0x161c2e8444d889a 0x28b655f80588ba3 0x1622ddc5bb00b1))) (q (q (w 0x1f743564a2f97fe 0x25604a80588d5b 0x5f22f3c5e700b1 0x32c02c417d8b0e) (w 0x1c9e39380588197 0x5ea242c48500b1 0x1f743fb417b8fba 0x289e3ee8a268fef)) (q (w 0x2702524c7dd1639 0x1f7459d49c18fba 0x2463ee80909497 0xd3a453c7dd114d) (w 0x1f7423c434f8fba 0x287e3ee8a1e88f3 0x1622e9c7dd0ba5 0x1f744914a55950a)))))) (q (q (q (q (q (w 0x92612480589247 0x2b6a452c5871149 0x1f744af4a578fba 0x5d60ba805892bf) (w 0xdc252ccbd100b1 0x1f7443743718fba 0x29765ea805890df 0x1a7a1acc35900b1)) (q (w 0x1f7460f469f8fba 0x10be217805894c3 0x162531c7dd1681 0x167c02c41ad835a) (w 0x1d9e3ee87668b3f 0x25a2441c7dd1105 0x1f7434349698fba 0xeae3ee83aa8d0f))) (q (q (w 0x6c21e4c7dd0791 0x1f743bd41b18fba 0x1df63ee877c8ef7 0x162298c7dd0a61) (w 0x1f7456542db85b6 0x1a163ee868494d7 0x2b62538c7dd1849 0xafc02c4a738fba)) (q (w 0xb062c382c0857f 0x162389c7dd0e25 0x1f742af47a18f42 0x142628480588abf) (w 0x16253dc7dd1561 0x1f740ae48f591ea 0xf4e1e9805882bb 0x19a2169c58705a5)))) (q (q (q (w 0x1f744cf46698fba 0xeb61d68058933f 0x29b23a8c75100b1 0x1f741984a6d8fba) (w 0x170e2e180588663 0x1620d0c1a100b1 0x16f402c44fb89f6 0x15e02b80588b7b)) (q (w 0x1620dac1b500b1 0xb402c405b80b6 0xed61da8058805b 0x23321b1c7dd06c5) (w 0x161c0ad48cd8fba 0xe963ee83a482b7 0x162053c0a700b1 0x1f740a24059903e))) (q (q (w 0xbae3ee82ea828b 0x97a2b2c7dd0ac9 0x1f74178425f8fba 0xfc63ee83f085e3) (w 0x1e522c3c7dd0dc5 0x75c30d46e394de 0x9ec31582e30596 0x18ec35f8299052a)) (q (w 0x1f7649d88568597 0x23ba40fc4c50fc9 0x131458b48ef884e 0xb9c2f9493b9352) (w 0x2a0627f8a5e94df 0x7b24eac06d13a9 0x8dc16041ed87de 0x183c4254a83905e))))) (q (q (q (q (w 0x8dc44d4a8590ae 0x2640ac8b629523 0xb941918c1711fe 0x5665fe882d0f8e) (w 0x5644f7c9ef105d 0x2a4e307883e82b3 0xec6545843f0761 0x17741bc858908a5)) (q (w 0x160c31984fd0946 0x14bc295820103ae 0x281416f83930c36 0xd24223843f0c0a) (w 0x1c04486876907c6 0xa944d4873f1266 0x14be24985570546 0x26e4295828b0a15))) (q (q (w 0xd2c5938393070e 0x1cfc1d8852f137a 0x134c30689a90d7e 0x27745cf853f107a) (w 0x20c43f388391086 0x20dc2498159008a 0x13041f187c70936 0x285a145cbef105e)) (q (w 0xe4c0cc876f0a16 0x134c41e89bd0696 0x804238850a8a5f 0x186c1c9852b0526) (w 0xb7c502853f16c6 0xd24137843f14a6 0x26a435a873f0a5e 0x24045f9883d121a)))) (q (q (q (w 0x5641d8426f82b2 0x1cec5f7882f04de 0x13041f1883f0516 0x124c3e3849b106e) (w 0x181c16f82b484df 0xe4c295853f0ad2 0xd240cc89bd0a16 0x134c41e856313da)) (q (w 0xad2145c9a90e7e 0xa8c0f6863305e6 0xa2c4218115054a 0xfbc41984a31202) (w 0x2fbc417826f0aea 0x20c43f388390982 0x20dc24f849302b2 0x1c520acc7c70936))) (q (q (w 0x1f1c0a58159121a 0x1f1c0a5881c82b3 0x52c309415982b2 0x5660ac88450f8e) (w 0xa4137c98312f1 0xbce0aa89ee8517 0xbcc238c4931039 0x2ab4261832c8947)) (q (w 0x1b4436684350b62 0x186c171866b0c66 0x15d42b5883b1066 0x1f9c41c883f0976) (w 0x1c5435a882d1062 0xeec4998701121a 0xa94151837d103a 0x186a196c8430bb6))))))))) (q (q (q (q (q (q (q (q (w 0xfbc0f686cd04d6 0x162c2b388368a5f 0xb8c04882cd021e 0x23fc3724567838a) (w 0xde423a88b10ad7 0x18cc38686cd094e 0x27fc41e85670cde 0x16a4422852f107e)) (q (w 0xa8c15285a70b56 0x20e42f185dd0132 0x56409188310fce 0x1da435a8843105a) (w 0x25e43ac89330e02 0x26a439f860d0c76 0x241c40e83bb0646 0xc8e0aa890d0e2a))) (q (q (w 0x1b341718b4314c5 0x16ac2d680270bb6 0x16c44ac850a804f 0x265c21a884509ba) (w 0x18cc39a86cd15fa 0x20c43f388390cd6 0x14be2b1890d0ed2 0x14bc1718a1b0c35)) (q (w 0x244c15182a5065a 0xc8c27e837d004e 0x241c40e83e30776 0x1ad438a89ef02aa) (w 0x1f9c41c8843121a 0x128c5fe882d1062 0x2a2c39d83fe804f 0x168a191c38b084e)))) (q (q (q (w 0x8b42d1432d8176 0xbcc1128a5687ff 0x159e497860c8a5f 0x9322bac4991431) (w 0xb56333860505aa 0x366501855b01b1 0x10022c4c8210001 0x2fc424389eb135e)) (q (w 0x12a406c860703d6 0xff4615458b8ab6 0x184e2f2857e87fb 0x15fc06c85e51511) (w 0x156c06c860703d6 0x156c0f389dc81b3 0x162c06c8a1d03d6 0x16140f58a1c81b3))) (q (q (w 0x28f4222834b071e 0x6244038a890ab6 0x62418085d083cf 0x156c10f872c8313) (w 0x1622180c2d9043f 0x36418084b30fa2 0x156c30185c50c0e 0xc2c5cb41e783ce)) (q (w 0x2e5a0f3c1e70622 0xff2180c1e7011e 0x2f340fd43118a3a 0xc0416c855b0622) (w 0x2af20f3c1e7011e 0xc060c289530422 0x2d42188cbdd17cd 0xc2c10f43fd930e))))) (q (q (q (q (w 0x1f24513884e843f 0x2d8a185c277008a 0x21843e7884b05ca 0x161627e85e28a3b) (w 0x1d8439c82510655 0xa5414c866f0c66 0x184c3a9858084a3 0x156c00082110a9a)) (q (w 0x213410089528a9b 0x21922e8cb63056a 0xa3430345298a52 0xc044c584d30512) (w 0x124c25f428d8ab6 0x177c2d386010603 0x1ae435e88f712c2 0x216c46c8847065e))) (q (q (w 0x12fa2f2c57f09fa 0x84a309c6bd12c2 0x21943e584bf020a 0x22ca109c613065e) (w 0x14a4426829d020a 0x12fc390863b141e 0x179424982770426 0xb7c0f5848707c6)) (q (w 0xff41468189143a 0x79c10f854d01b2 0xcba082c2770ab6 0x27720c4c5df11f2) (w 0x9dc2a6828d020a 0x4161fe80d90ab6 0x17420c4c29d0311 0x28645cc81891776)))) (q (q (q (w 0xff40f380d904ee 0xf8c2bf84fd043e 0x84e2ad85890b02 0x28f42ad848711bd) (w 0x261c082821311ea 0xf8c0f38916820b 0x156c06981eb0b02 0x12ca069c1050b4e)) (q (w 0xb7c30386030896 0x156c06c83fd01a6 0x4161f684b881a7 0x79e1418b030501) (w 0x7ae4168669106d 0x2e5c5cd82290ce5 0xd2c03589b88427 0x84c2578bef05b2))) (q (q (w 0x1c37c867a8427 0xa361c38680843f 0xed21eac3d5027d 0x168c17e8603016e) (w 0x242412185a70a7e 0x1d24419809909fe 0x16c48088ff1076 0x109c54a8b0f107e)) (q (w 0x12f438c88f71406 0x90e42182f30926 0x175452c80b70bcd 0xc5404c42fd8c7a) (w 0x23fc60b88430cea 0xbf450385a705e6 0x109c2468493099e 0x175416d8a06862b)))))) (q (q (q (q (q (w 0xca454a42db85fa 0x109c17984bd0e42 0x90c18a43298926 0x25451c803309ee) (w 0x26ac60b882b0bce 0x87c18a4033884e 0xcc3f4831d023e 0xbf42ea824b084e)) (q (w 0x3fc19440339356 0x20fa019c2db0066 0x218c1f183e90a46 0x20cc2678533182e) (w 0x29141a6836706de 0xcc21382f308be 0x26da019c3590726 0x3fc01980cf05e6))) (q (q (w 0x2902019c427091a 0x2ec22f85a3070e 0x17c01987e9016a 0xce2138359091a) (w 0xca08fc5a707fd 0x261409e40338946 0x18c43788077167e 0x38c36687f9055e)) (q (w 0xc441a5421f81be 0x90e26685550952 0x92e1e0803308f9 0x245c52683e5043d) (w 0x20c43f388391086 0xcc022847505e6 0x2ec210fc93312c2 0xbcc10f84bd086a)))) (q (q (q (w 0x25843808033008a 0x20ec1128bf31266 0x87e41680330496 0x92e2aa8b0f145d) (w 0x182a16dc2f30c1d 0xb6c41f431188de 0x240e6867a85b7 0x26cc52a85bb1696)) (q (w 0xb6c28a834b0842 0x133433f88fd0376 0x87c1a683531076 0x2faa0ddc033008a) (w 0x87e51e8a3b12b2 0xbcc16dc3e3122d 0x20c5d987e8862b 0x245c1f98791062a))) (q (q (w 0x5641a5843f0232 0x466179881d0926 0x24ec29581c70741 0x20b408c883b0a16) (w 0x5641a5843f0236 0x240441e854108ea 0x1b644cc873d0926 0xeec24e83ef0ff2)) (q (w 0xf041798917103a 0x14aa08cc8311072 0x20ec285893b16ba 0x20fc36c8541107a) (w 0xddc0cc88e90ff2 0x17ac41888390692 0xca6269883d1066 0xd441ab82790ff1))))) (q (q (q (q (w 0x144c4c6850b09c6 0x46c4168aa909fa 0xd2c08c843f107e 0x20e441989010652) (w 0xc540ac88310fce 0x28c448b83bb0926 0x18e44cc873d12f2 0x1eac60b80451266)) (q (w 0x207424e85eb17e6 0x46617986f5106e 0x46e41d82250ef9 0x298c4174279808a) (w 0x2cac10082290526 0xd2c22382791532 0x20fc5f98c17062a 0x4641f5879107d2))) (q (q (w 0x2042114c2f3122e 0x1e44114811b0f6a 0x4641f483eb107e 0x305c02282f3122e) (w 0x1024385411997e6 0x20e441d89751832 0x1cec2698bd71062 0xf041f483e7107e)) (q (w 0x2fcc1dd81590246 0x46e4228c17008a 0xc4c14985cd1655 0x8040db84130666) (w 0x7bc289882f09a6 0xc54047873b1532 0x464422890d0d6a 0x6644f6408f85e6)))) (q (q (q (w 0x11e441b41b789a6 0x23c0db82299202 0x1eac60b80450926 0x46c419884517e6) (w 0x245c4bc89830232 0x112047c2f3103a 0x2fcc3d58c170452 0x260c08c811b1066)) (q (w 0xbcc40e891712f2 0x10623a8040836f 0x8a620484390b61 0x1c2c365840d0c29) (w 0xfbc0db850b0452 0x56409188311072 0xbcc48b881d0776 0x1142ec89790eb2))) (q (q (w 0x6de0478119182e 0x1c2c13cc37d0705 0x1cec020850b0452 0x23c41d81b7107e) (w 0x464422811b1066 0x20c441c8c17008a 0xeec18a81590246 0x260c1798917103a)) (q (w 0x2ab2020c9791462 0x104013408f881a 0x106134824e804f 0x4661798a931065) (w 0x266208dc75912f1 0x2a9400541599336 0xcba005c2ad0556 0x1b142a741b7853a))))))) (q (q (q (q (q (q (w 0x28dc4394229898e 0x26444cc426985ee 0x258c25e42ab9426 0x141c2ef42ad836e) (w 0xc5614e81148627 0xca6478810f14e9 0x17e02a805f0255 0x211a095c4ed1265)) (q (w 0x2122134c26905ee 0xe4c1f042f7863a 0xd6614e850086af 0x24a2126c6670499) (w 0x2bea1b3c45d08c6 0xaac5b182b50872 0x23ac55a42ab8ac2 0x5260a480e50ece))) (q (q (w 0x3ea1c1c40509e5 0x44e1dd80f90226 0x2e9a1c3c773079d 0x25ca1dac87701ca) (w 0x1b9c39e83cb08e6 0xce419b89331332 0x1d434443cf8a4e 0x1e5c19c83371266)) (q (w 0x21d400083cf0436 0x1c040728658879f 0xcf411b85970eb6 0xb1419743fd8676) (w 0x217c1b981551556 0x1176616834a87ff 0x144c5958a2d088e 0xffc149829d110a)))) (q (q (q (w 0x1c0c35f892f0d46 0x149c1fe80e50cb2 0x2ff44248bef10be 0x23dc2f1888487ff) (w 0x80c3318c170bf2 0xf244958797045e 0x1fcc036808508b2 0x426e8563067e)) (q (w 0x21dc47f87b10536 0xf3c5fe884907fe 0x1f3219fcbef10be 0x5a407f810103e2) (w 0x11241f183fb122a 0x24a41ef8545088a 0x21e41b4833f08b6 0xcec19c80d70652))) (q (q (w 0x21dc47f87b1029a 0xf3c5fe884907fe 0x4b20b4cbef10be 0xbda096cc07022e) (w 0x1964381892f156a 0xa5433241f181ca 0x229c3b382e50406 0x1aa435a885f02ae)) (q (w 0x3084330865f0632 0x51c18e88490202 0xe001887b00ea 0x106c2d385a914a9) (w 0x13f44e488870312 0x2a642c1865b110a 0x26ba0a3c16910fe 0xdc43d8814708c6))))) (q (q (q (q (w 0x52c18c885f05ca 0xc7442481010436 0x126c34f41478f9a 0x2124080814710f2) (w 0xc3cb833b063a 0x7c443b81690f9a 0xd2a001c7cd0296 0x51e2668995068a)) (q (w 0x28420abc31910bd 0x7c61738809009a 0x1afc31d831910be 0x51c11b85970eba) (w 0x212419d887b067a 0x51e0b4887f063a 0x86c0fc828d0801 0xca62aa89530e56))) (q (q (w 0xccc0db820108ed 0x1a40c4433f853a 0x24f427e82df179a 0x1a62aa857f06ba) (w 0x1a40fb8a010eed 0x221419f86b5138e 0x155418c885f0652 0xc744248147110e)) (q (w 0x5a443f833b067a 0x55a001c0030782 0xcf4500406982aa 0x62642481478676) (w 0x26bc48c8a991109 0xc64413888710be 0x21e40c484cd0486 0x3fc18e8849126e)))) (q (q (q (w 0x1d5c3cb8aab0436 0x1bec03a86bf125e 0x39432c863f0e06 0xcdc034800310ee) (w 0xe0b4887f0676 0xda41d387230c3d 0xff426f887710f2 0xcec19e805b046e)) (q (w 0xc43a816910fe 0xce4090400385ee 0xc40b40698676 0x249c51f8c068007) (w 0x21e2090c427074e 0xc745348849126e 0x18fc09d806d01fe 0x5a6072833b066e))) (q (q (w 0x279c31280a713d5 0x21240348879074e 0x54c3cb4189863a 0x266c0b48189010a) (w 0x2e9c38186fb125e 0x5a643b800301ca 0x13f40c4c5cb0f2d 0xf2c271807507c6)) (q (w 0x1bfc4b2891f07a2 0xce419b80e5174e 0xc43e8877067a 0x6220b4c16910ea) (w 0xf441e5807507c6 0x21e43e6812110ea 0x14ec35f80690ece 0x26a44b289330c1a)))))) (q (q (q (q (q (w 0xc6442f8339066e 0x13f40b4831d1092 0x5a648f89a88243 0xcf419b812109c6) (w 0x51a090c00310fa 0xbdc090811b8236 0x46e08d88488243 0x205a090c121102d)) (q (w 0x17041a54147863a 0x9f42348ba68313 0x1ec44bc8a3109d2 0xcdc14e829b110a) (w 0x90e001887d067a 0x205c090826f02ae 0xf2c2d2852a8243 0x28c44b2873f09c6))) (q (q (w 0xce419b89791352 0x21fc001887d067a 0x57c19941578242 0x183435f89830486) (w 0xfec3cb857f0402 0x28c427184fd0afa 0x14ac29f833712f2 0x21fc19e89a90e7e)) (q (w 0xce4001887d0242 0x217a0abc15710ea 0x14fc2bf81570432 0x1cfc271852b09fa) (w 0xcdc4bc89a91462 0x48443f833d0672 0xe40b800310fa 0x1a2090c15510bd)))) (q (q (q (w 0x56643c815782b2 0x5620afc53b00d1 0x133c18e884905fa 0x21e20acc81704ee) (w 0x51c42481571202 0x394095415782b2 0xcec19b815710ee 0x46e0a3811a82af)) (q (w 0x26fc4d4415782ae 0x55c43a8339066e 0x2e120abc0031102 0x1d9c0db87cd05be) (w 0xc6442f829d02aa 0x15a450c4159902e 0xb7c2498121056a 0x56444288df117a))) (q (q (w 0x25cc18c853f10be 0x18344d486bf0e7e 0x220440b81471092 0x57c42441218006) (w 0xed20a3c31d1266 0x1c04034887905fa 0x212426689330a76 0x205c0ab811b063a)) (q (w 0x51c43c406984ee 0x1cfc54b88870242 0x46c034887f1352 0xc440833d0672) (w 0xc7c4184003902e 0x1232001c8170006 0x6740004069956e 0x48621285088237))))) (q (q (q (q (w 0x51e03b810d0279 0x55e29387550a61 0x18220acc9af0b01 0xcba0afc447095e) (w 0x298a10cc13b11d6 0xcca0a8c20b02a2 0x17e2105c13d11d6 0x90e2f185e10b5a)) (q (w 0x2812137c41b148d 0xd2a13ec34b0836 0xe9c3c442f7931e 0xcbe543813a8653) (w 0x6b219bc8a308a9 0x125457941ad868a 0x11219cc003092e 0xcee1a6836912da))) (q (q (w 0x20fc46a891910ad 0xa3a19ec8d710da 0xf8c1ed4345819e 0x14142ee43b58902) (w 0x5c45b487fe8793 0xc0c36f417182d6 0x207431c83e7028e 0xf2e0018933122e)) (q (w 0x4421e7c0031671 0xecc5194111871e 0xf462348326871f 0x20fa10bc21710d9) (w 0x1f745b143db9782 0x2dac61043fd90da 0x18e411981d7035e 0x1ab404883fd0e9e)))) (q (q (q (w 0x22ec4018933136e 0x28543ee87db10ae 0x133a1ffc00310da 0x2d42ea874d1202) (w 0x3944db44018176 0x10960a587da8837 0x26dc1fe827b0d59 0x20fc1fec7dd10ae)) (q (w 0x3fc5f78001063e 0x47608b8425023a 0x2354150814f0ce9 0x112c1a5849308ca) (w 0x2dc3dd85a30b4e 0x47424685e701d2 0x36c3424447885a 0x20fc22388a1023a))) (q (q (w 0x2fcc3dd444997e6 0x27a224c449029e 0xadc5698b8d00ce 0x168a22cc1650562) (w 0x1cc419a446f965a 0xe4405b846f060a 0x594063803d08b2 0x3940a7868482cb)) (q (w 0x1e7c0a98684860b 0x301c18287bb02ca 0x10b408e848d178e 0x59622388a101ca) (w 0x1f6c2128a6d1569 0x474246849302ca 0x22840728857085a 0x2f1c46b4165888e)))))))) (q (q (q (q (q (q (q (w 0x55415687dd05ce 0x1234249816510da 0x235442b842d023a 0xab45e387dc82cb) (w 0x1afc41f886d067a 0xcf646a84bd0e42 0x2f0441f844902c9 0xf1c48b416597fa)) (q (w 0x21ba223c77f14e6 0x22443c0848d0926 0x81c59e44498f3e 0x23141a7869d0406) (w 0x21b4072807505ce 0x11245e3816311ae 0x243cf803f0286 0x215c08e88bb1006))) (q (q (w 0xd3e001883f1122 0x50c0b087250fb5 0x1f6c21287248893 0x3f401e812d08b3) (w 0x16bc059822d0892 0xcf207ec009001a 0x1094249839102ce 0x13ac5e3848d08da)) (q (w 0xd3c07280fd11ae 0x342d780b3023a 0x20fc42b80bf0012 0x99c12a81870082) (w 0x22845e08165049e 0x2584249815c81fb 0xa6c14186a1091a 0x36c000831910da)))) (q (q (q (w 0x2fc116811d107e 0x3f43dd88a11122 0x1a3206dc001063e 0x2fc004800d0b5e) (w 0x47434640fd823a 0x2400685af01b6 0x64431740db817e 0x3941b9828703ea)) (q (w 0x164c4d3812d8006 0x7143ab86350002 0x13144cc8979038e 0x200c05088c30fee) (w 0x288c4658857045a 0x12441c988a102ca 0x1f720aec11d017e 0xe420b3cbc7060e))) (q (q (w 0x228418287bb02c6 0x21b40aa833c83eb 0x116460381f50332 0x394246849310ae) (w 0x7d64508bc1107e 0x1e0443688e10431 0x157418381670f7a 0x3940fa88d7178e)) (q (w 0x20fc020824f04ce 0x2cc116815d1782 0x134c004800d0b5e 0x2fc08e80db1446) (w 0x10607e88a102ca 0x230a059c78107fd 0x13140c6838d09ea 0xd342cb828707be))))) (q (q (q (q (w 0x25e409587570c6a 0x228420280e51332 0x29a426988cb0852 0xd2c4d38165023a) (w 0xc7442b40bf8846 0xc7c41f80db846e 0x3f60b2806d017e 0x269c05f80db02c9)) (q (w 0x3f40a9877e817f 0x39405f80850f3e 0x10a4450831f107e 0x1aa44cc40bf8002) (w 0x740aa877e81b7 0x94c4bc8635050e 0x200c14c82950c56 0xc42b886d1176))) (q (q (w 0x232c0e282371522 0xb3c16688571446 0x59411b80cf01b6 0x2f1c46b886d05ce) (w 0x36e42b811d017e 0x3f606b814d1125 0x594020826d049d 0x1eec14d80fc8083)) (q (w 0x21b406d80c1018e 0x9dc020885702ca 0x47405f8bc711ae 0x2ca05fc0010632) (w 0x59405080bf0632 0x418e83db0002 0x2ff45e08040817f 0x5545f7886c8083)))) (q (q (q (w 0x2fc44884470183 0x203206dc8a101ca 0x2e3207ecba112e2 0xf6a095c2b70562) (w 0x3bc34640db81b6 0x36c214811d001a 0x2354232870681df 0x2b1444d87db0542)) (q (w 0x24cc31c87bb01ae 0x2ca0a6c83f046e 0x5344b580c717de 0x215c08e80a101de) (w 0x10a4020816517fa 0x1b9c1c3404181b6 0x259c5bc40a19266 0x2edc3f240b390ae))) (q (q (w 0x8b41c140db8732 0xb7c42b82cf048e 0x235c2df80cb16f6 0x22bc24989310932) (w 0x198c4c186610d52 0x2aac32f8715097a 0x10406080ef9142 0x11ba060c6b1107e)) (q (w 0xc345de80b9016e 0xee0c382230076 0x124c46b830d00a1 0x197c38a84bd0a3e) (w 0x1f6c3cf81531556 0x290c5de4051944e 0x171c2e48ae3016a 0x445c6824504ea)))))) (q (q (q (q (q (w 0x58c06380510076 0x22bc0608a270fb6 0x2284358883f0082 0xcd405a81c08077) (w 0x6145d48309007e 0x58c06380090076 0x1044578a270fb6 0xee45086b1107e)) (q (w 0x12f428f825b0671 0xde447b87150bc2 0x24544b786630cbe 0xfe0728aab159a) (w 0xf42258bcd0bad 0x2ec05e809f0b46 0x87403381330252 0x4401f81530f3e))) (q (q (w 0xa4c15b82b10256 0x235445d81630076 0x30451387db018e 0x1ac441f8041115e) (w 0x55401f40119142 0x20fc45d886d11c2 0xa8401f403b91aa 0xec00887bb029e)) (q (w 0x22ec45080c111aa 0x1ac441f8041115e 0x96c1be83388023 0x17842f184bd0a3e) (w 0x198c32f88f70e2a 0x14609d89151586 0x1bb40a3806f07e9 0x125436f86c70606)))) (q (q (q (w 0x23fc3dd40678006 0x235402880d7013f 0x20fc45d8041115e 0x27a05ac0110d62) (w 0x4441f80b50542 0x4204fc6b111aa 0x27c0a787bb11fe 0xc341b8886c813f)) (q (w 0x124c46b80cb05be 0x1f6c38a84bd0a3e 0x35c09d89c10cbe 0x11a43dd40b5829e) (w 0x4404f80b5816a 0x10445786b1107e 0x27e00186288023 0x18ba002c0030009))) (q (q (w 0xc31840b78006 0x2ee0018b348173 0x1b1a05ec0030e15 0xc1a340c18006) (w 0x47600186ca818f 0x1b32094c0030ff1 0xc338412b8006 0x53600186228267)) (q (w 0xb720a9c0030c4d 0xc0cf415d8006 0x59600182ae82c7 0x1dd20b3c0030355) (w 0xc57c41858006 0x67e0018afc830f 0x143a0d5c0030605 0xc12941c18006))))) (q (q (q (q (w 0x876001880483eb 0x174a111c0031301 0xc064422d8006 0x93e001843a8193) (w 0x15c2129c0030d0d 0xc0d842558006 0x9b6001827e8363 0x7b213ac0030c89)) (q (w 0xc4cf41ed8006 0x4d6001813484ff 0x1b7a157c00307e1 0xc08942b18006) (w 0x3e409284bc8007 0x198c32f86530e2a 0xa6c06b83711242 0xb5c36d411382aa))) (q (q (w 0x4961478ab90856 0x226a15bc0870db5 0xd208fc913023e 0x52c5354035863a) (w 0xb3e08080908297 0xb5e4238a1f105d 0xd2c21f8a3d1049 0xea404383dd11ce)) (q (w 0x246446740879202 0x234441e886b10aa 0x21e043800085bb 0x5e40438b191769) (w 0x17e2181c39f010e 0x298c1f3826303be 0x245c48989231666 0xa74407826382aa)))) (q (q (q (w 0x109c2464305908a 0xc260a68128860f 0x8e614188130472 0x297a186c8ff0f81) (w 0xeec451416982d2 0x1634141431986f2 0x211218ec29d0bc2 0xa9431543359782)) (q (w 0xaec15a8a6305ea 0x143219cc90d0d6a 0x8c4132433d873a 0xb8415185b70186) (w 0x19e40a981330cd6 0x6ac31540c38326 0x22ec42b82e10327 0x55443642319006))) (q (q (w 0x1ab413d89b684cb 0x2854093861a84f7 0x215c43687dd0f02 0x247c3ac8250824f) (w 0x25e453184c505c6 0x2b3c51482b51352 0xd1e40188bb1196 0xa6e14d80d70165)) (q (w 0x33c1a7c28f0dc9 0x215c11b80b312de 0x124341438392ce 0x1ab44b4866905c6) (w 0xe1e14a8299046e 0x2aac1c6c4690dc9 0x71c1b582548723 0x25a433486b50d46))))))) (q (q (q (q (q (w 0xd1c1cec90d0c1a 0x232c40188bb1186 0x22441ce826c868f 0x200c45d834707a2) (w 0x2d8a1cec4d31196 0x1eec457839d05c6 0x1b9405980e10536 0x215c11b896712de)) (q (w 0x259c50f88568167 0x259c2b38390873b 0x124c23f85a28723 0x32c2df899b0f0e) (w 0xa6c33080110e4e 0x235c1c887bb0b42 0x215c43687dd05ce 0xb7c457896704ee))) (q (q (w 0x5c24b824e8537 0x3e425e84c106fe 0x1a8432a896101f6 0x25c1418ac3008e) (w 0xa04bc0d7029e 0x12f42608017021a 0x258407d813b1256 0x35c0a786550c72)) (q (w 0x125c2c6895c8007 0x5340638241021a 0x314325864d0d1e 0xe0400c80a5087a) (w 0x96c0a780fb01f2 0xdf411c821c802f 0x1304086801d092e 0x1c8409d892b097a)))) (q (q (q (w 0x5c32886570cbe 0x246c2f1828504b6 0x25c00187710d42 0xfd2001c14f01ae) (w 0x534375806f00ee 0x125424b82b10266 0x660a6862a802f 0x25e58383a70605)) (q (w 0x3022052c21b042d 0x55442340818102 0x31e0aa8872818b 0x2f2207ccbc105e5) (w 0x50c04d803900ca 0xb640408b971746 0x24ca01cc2d9135e 0x20fa032c3530d12))) (q (q (w 0x35c56140819886 0x6da04dc2370542 0xac207dca0f12aa 0x25840a38a4d0356) (w 0x126440788c10c72 0x4ee2fc85de8267 0x53e1878bcd0b9d 0x286210bc4930aad)) (q (w 0x1b9c1f283cd076e 0x1e420542399266 0x43c4234241827a 0x19c120424f90ca) (w 0x39a033c9b7027a 0x23c403c80e782a6 0x1462120c1471286 0xfa4033425b8932))))) (q (q (w 0x14ec31c83e507ce 0x69c10740679266 0x2b3c4a682e105c6 0x86c01c4283836e) (w 0xa861b3828e8073 0xcb21b3c18702fd 0x23fc5d1432d8856 0xe4000437f97de)) (q (w 0xe06533834a8073 0xb5a057c0af11b9 0xd400042d7862e 0xe7e319812a8723) (w 0x17da1d4c45b08bd 0x15bc0bf84b703be 0x152c0b1811d0ada 0x11d8b66)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(1,2454419177554911668129779247448089),(2,1805962143481282566),(5,75264155630656302309892268),(7,59485062437019639940397353020015870024),(8,1080944732324888602),(9,1116972981198831736),(11,18611220412233540745869475321038888966),(12,247603725516224686323537100806),(17,37783396492972694723559456),(19,12214755382),(20,1540294300586926102),(21,114363102060679),(22,8670956108524597166144),(23,13892722831),(24,69823804979453883109982376),(25,986406528108871734),(26,132505044115601),(27,66528037625912),(28,8892285512211921772577),(29,5030631850959625717487836840255514),(31,2454453842597312377631396510040090),(32,131956093378672),(34,14362787926),(38,52174531574135881825911143057186021425),(40,2454453842597312238019256762187798),(43,9335174019114646044786),(44,986406525491798130),(45,15772475506),(47,8117481711128026448011),(48,11806461178465904492561),(50,463918595677175822),(51,2332724719933850299396277808660506),(52,544759813907219026735128592522),(53,16174686353),(57,1139543211507310793),(62,68727597654096),(63,1414190210337841178),(64,8855274924974552252467),(65,1040445877024596103),(67,14698537099),(71,846849518568709254457546358856),(72,32989308600346),(73,9187577556224219463794),(74,1049459124130234482),(75,1058466873409667279),(76,1116998272919207993),(77,36574249060222102464053273),(79,1787947744971800582),(80,2028466291749552971558727704526862),(81,74962071650612846535794752),(82,797233351043711040),(83,581898015011997952937150177394),(87,623996741834561727563032961079),(89,39881586497192807100286871427202080800),(90,616566683045909678281632178202),(91,1823976541990764550),(92,1841990940500246534),(93,123623216985037856403734538),(94,307039356319764441765379637276),(95,1080984320984899696),(96,1787984033285242952),(97,312047499297970129331924029042210458677167662586478598),(98,105565598990369),(99,138551351017505),(100,2515296122368783587787465577086982),(101,1139547609687883890),(104,8120926288),(105,139104395567159),(106,12885426230),(108,139104395944109),(109,7383693401798483610300884095459404),(115,212942008510136900825406062598),(118,9335151511563211866289),(119,5050914268422475807027588722065434),(120,968389382498607239),(122,62129386946608),(124,442401),(125,299616248522722925113529073690),(126,292766414727782422),(129,119859250954267),(130,193521630543949),(136,127008023060646),(137,292764214295216153),(138,544997681681334304),(140,131955221250102),(141,15503515783),(142,34714767393886764349222765445323781439835557085217),(143,7748177509188844838934),(144,1121520566324584562),(146,594281042256097556076757401712),(147,594269254159215454343223762992),(148,1747451636638908488),(149,1837523629186318408),(150,51509958133631061579194132508990128138),(151,1540294300586926150),(152,544749839051600474697813344396),(153,8701777678319803991143162963034135),(154,117578587760863920963895313),(157,511804786775564539324151757568452537450530),(160,104584702257691367991533587),(162,8080619704192298385422),(163,1288079526508888075),(164,3210026235240592629789),(165,745501),(166,1751918947952836614),(167,139101644169373),(168,62126769504273),(169,1769933346462318598),(171,69520318695538267999698986),(172,1085497266796888209),(173,1666451723256750181),(174,1824007879146037254),(175,1139540462392541341),(178,1842004685469474822),(179,930968390707639553604031447112),(180,517972787999858726),(184,1612415116274950179),(185,91819019944070),(186,74962293205176722878677106),(187,98416089710726),(188,124804368777350),(189,111234457600773039487164461),(190,138554908246131),(191,14905419600110310195234),(192,9298240006262598221958),(193,9150670557278186627245),(194,299613227610234533879222730786),(195,1824026575273435208),(196,136905640968306),(197,118211728761031),(201,247604632505755320172889169930),(202,1324114368224616454),(204,1121523315976560841),(205,1121528812595175600),(207,1837537374155546696),(208,76473450461718548955234418),(209,9335137998014544224463),(210,68723839270941),(212,1612345298024603689),(213,1751930493898776586),(214,9335174021863693795442),(216,435608955238972840653011360589239271211018),(218,1058472916428152946),(219,11806461178467179749408),(220,42041886290876859221802490538449584326),(221,581898014015761143379503005719),(223,14430044313),(224,247605841542286926641138581510),(228,1751932143837470730),(229,1819512526527094794),(230,1085496717980590253),(231,1058470171138973835),(232,76473450479738993235148974),(233,8670987648569691291822),(234,1053944578930204810),(240,1080977723579564174),(243,93702598165047054264844328),(244,188022327394359),(245,8043618185727237685262),(246,279804675123404139547209375778),(247,1121528813870252205),(248,53175488817531951890484530488921219104),(250,1751932692922064902),(253,1139543211641249949),(254,1450127),(261,2398328957551801221134),(263,277328793864097631546246447120),(265,139104395960353),(267,9334597487983598174240),(268,2398346976348357214230),(270,34456525915544701768908806),(271,1085496718383620314),(272,8892168412026620747834),(273,222853085496281288740656267279),(274,117659959230487),(276,33853944816855327812714540),(278,37481165033591828967620640),(280,39880612679051971493057484462653366282),(284,43435876941838),(286,11289668611578937106450),(287,8634116677871190270033),(288,47521746761534239977301491585189609490),(289,62476170258213150600646983293805625378),(290,99517816004722),(291,188022327492663),(292,1017933924591100018),(293,9335174030111171895410),(294,9335043395481851289746),(295,981890284365807643),(296,276899572657911084732245871725231149004965029429477410),(297,17780452833154253255857309269333590034),(298,136123747942639491146247041674997001175046),(299,450647957179637375412354629649),(300,2312442301262406305528384630046738),(301,563016481593196635),(303,67959316865511071794822338479277752352),(304,4464634545524208705568),(305,36574138573425640538046498),(306,131954281152545),(308,1135012671697158205),(309,1012665177679282912195445588002),(310,247611886540355916106073128992),(311,120410953392282),(312,1116992773347090489),(314,23575307942155871548686342),(316,13208332681419567013961),(317,2213875032562933694490),(318,1139531116678037704),(319,15054128499942016802848),(321,3568541202006726980070526151502835983642263568),(324,1139543212648104124),(325,63228026216470),(326,15503794342),(327,1040449725315334286),(328,968387729405624455),(333,5050914268421664474547519075311648),(336,1040449725315358862),(340,2028399433919380983149711151349784),(341,20771621605576233774097302412956287008),(342,4464526432741584461856),(343,2535600812172100020686518409756689),(344,1747451637243011144),(345,66526628151328),(346,35738154827808),(347,72543186917134474973069424),(348,8120827936),(349,11806479223652350337056),(350,114859759342597481028821024),(351,41875732783973988881666786822137716850),(352,70730646814484620961644594),(357,589433529093262897542433812401564720250903),(359,32989308600349),(361,777502511240898437642916806682),(362,9335151500564605853842),(363,7084387457061372788762),(364,12886081569),(365,1712160),(366,6490995069910369124448569723273248),(372,11585073224685896048666),(373,50032745381907),(375,8892384605701804777670),(376,8295815049477050233384640035700768),(377,12214255649),(379,1139534964968718450),(380,1630361895557636173),(381,2515266397298923009767857142906908),(382,8338914727845095194738),(383,76473561187229983072297136),(384,193528878202912),(385,8670960626971927199878),(386,623976790499961651590985277505),(387,990912328974418034),(388,247613398103517339262421909510),(389,8043744288722672631863),(390,138552894521368),(392,626471413061253008454340468882),(393,13872496542763081728041),(394,544997681681326112),(395,1499200),(396,2028471242300673572443619741220870),(397,129207784562827),(398,931024605758256125914135322646),(401,76472675644424257424441458),(403,9150666051479267893455),(404,8670956121173276180594),(405,921139219441970303187357696050),(406,1098996516981465202),(407,2213875024315052933142),(408,64475265903537215234865257122017591328),(409,1441187618644951072),(410,16912449590),(411,465522895184270647144995823111639943692294),(412,960679253881880512021227913248),(413,1040445326732214327),(414,13355924648407215857675),(415,792358098593123057195991621664),(417,1058466873409249419),(418,1040449725315268631),(419,21925134060230659347520827065118335169569981939718),(423,8523328109441327415382),(427,113812742193227),(428,4464404832252774842390),(429,1085496717511106767),(430,1139543212648005808),(433,4612194975767178207264),(434,8634112156672665083962),(435,309515236398254119927551426594),(437,6491138615640113003696900110884896),(440,292766964819116057),(441,1396163716999209010),(445,277330306866190676790396420130),(447,1761313),(448,118211728785558),(449,326709458124557071363288025790395789533216),(450,986402131404865678),(451,19109802622441666067871925993744891930),(454,136901681160278),(455,70730683825120790692610186),(456,16174932113),(459,262466865186225991416331493382),(462,72543592795026647973068855),(463,247613398103517349159771635746),(464,12175256455500821782538),(465,12175328513094859710474),(466,103670001262959565684015136),(468,968387732626915470),(469,409860005374984217),(470,8670956121169920614514),(471,1058466322848489614),(472,8634067138824977891443),(474,856717076402198422209696505882),(476,13429788193594314154028),(478,1630361895557537869),(484,1693419988130259017),(485,30226503153601753920045079),(487,2028456387322359838346022978994186),(489,1139531664151781490),(490,391858249705635854),(510,594269254159215452690130927642),(512,8486488680432690946162),(513,4125806661722910743014263376384913609589063714),(521,1044962122311000233),(522,12470404365078758055954),(523,12470512451469814947858),(524,12470512453668838203410),(525,47832447057946),(526,118211795902578),(527,37783396492972694656450592),(528,120410819158130),(531,120410953375858),(534,120410684416114),(535,8043744285425212391538),(536,9150512907648506642489),(544,1058466322848481434),(547,47834057670678),(550,1139534962686836850),(552,129660504260980009196535822),(558,1135039612953878740),(565,12482723894),(568,1810464),(573,3506241),(578,9335174026812368273522),(581,981886983817895994),(600,14832845015),(604,23623073872),(605,66528239034471),(606,23623073824),(607,193520221159456),(608,23622975520),(611,194620672491619),(612,224308023345251),(613,1040448076047851662),(614,129208120270962),(615,15705358563),(616,15436898419),(617,15705333875),(627,1504253408134668358),(629,1139531116342476954),(631,14362001441),(632,1040445322906624081),(633,1139547609016713330),(637,626472923849592661209804882034),(640,2398342472750273396758),(641,127008761233447),(645,8634112154473641828406),(648,549957784193497929607120731413282958934050),(652,563016481593196636),(653,1292580925569687590),(654,62266764097633004798017568),(655,193522435842080),(656,1085481323140030609),(657,9150670557827942711496),(658,9150666051479267770566),(663,7896026202248860622902),(664,58830449360938),(666,7505387883296789250697935456788507),(669,3514715),(680,235859404841030),(681,13429788193594314162220),(683,9335043359739870642208),(684,1044962122311327951),(687,14020088509751536082989),(690,19647258443765338347929626),(693,12483502166),(694,1657386792527921232),(697,277331515939561726011110653986),(698,68725584298016),(699,1085495067438080145),(700,104576326593708772664172570),(706,206723823378488),(707,193520154042445),(709,1139543211574141042),(716,134705409843314),(717,950361788171845811),(718,12765628834200420999194),(719,1139547610090717298),(721,134154512908402),(728,63779392733266),(732,1000285777286429109445917474850),(733,8338874179505261527154),(734,1139527816330846322),(735,139104933027954),(736,136905641074802),(737,4612199478817049763854),(738,139104664330354),(739,139104664068210),(746,1017933926738837618),(750,206716307144808),(753,206716307046456),(755,986406526230118514),(759,1630431714076123171),(760,1711436585663037532),(761,1711436585663037500),(762,981884784526180375),(764,277330306866150144393750085666),(765,136352327991353),(766,4612231017211802509372),(767,8486466157489234174016),(774,432),(775,7583948832),(776,886437612163876186140134916160),(779,981897980947316763),(780,193522167316512),(781,1441187618913386528),(782,12765628834200420999227),(784,6174548000),(786,8486466158039661658246),(789,14315123789751604543522),(790,2312442300355490579888528234397714),(793,15089887040847405711394),(794,3449143),(795,3481969),(796,3514655),(797,3547451),(803,3481873),(804,1040449725315375251),(807,563012080190840849),(810,3514649),(811,3547417),(814,563016481593065532),(815,3383583),(819,139102986346675),(820,50031738748942),(822,277331515939561726010775109666),(826,544999332760715296),(827,10884029392041627942946),(834,986372986628210710),(839,3186995),(842,3350835),(843,3187015),(844,2892087),(849,3547447),(850,1116991675178483832),(851,3383611),(852,3416379),(854,32989308665882),(855,1080966170586767418),(857,103371201321342812893478934),(859,616566985867709920896671506464),(863,3547457),(864,3219787),(865,1040455773166624934),(868,3285329),(871,11437499272096421175334),(873,3318099),(874,8634116677871190278351),(875,3318109),(877,1080944184179867760),(880,517970588104056911),(881,9150449851753615007760),(882,14362820694),(883,3514703),(887,5301813265),(888,3187027),(890,8389353504),(894,927841588460568591),(896,3514711),(898,3383643),(900,916146359274931756155043266610),(903,1044962121573064870),(904,1117005966950203407),(905,1657386792527667271),(910,113808983597131),(911,1139531115671011442),(919,1121528813870399654),(925,16980517099),(926,3416427),(929,936862535235526801),(934,8486470661086043594866),(936,9335043403177761505394),(938,8634112159971199967296),(939,3416435),(940,3449203),(943,37783175028475312430604314),(945,4612231017210795745367),(947,1441187618846343197),(949,13208413748962376736809),(950,1288077325875019790),(957,7870367244415686452791706793541649),(958,56630687948822),(959,2147663886),(960,1080966175620202523),(961,1288072926284955665),(962,76473450488742895968469198),(964,986406529451376754),(965,1085497268072161425),(966,1080949682140225564),(967,1585329197416046624),(972,307042983687456028022492430370),(976,1139531116543623282),(980,569517102317698549896393785358),(986,1085494517279613073),(990,9335038905077034336289),(994,56826525286096902824425371630515077126),(1009,1657386792527921231),(1012,819735405792378934),(1014,837768498281513018),(1016,864771402066083904),(1022,981883686357368922),(1028,11806479192865622130720),(1030,1414166021082071069),(1034,391857152744226838),(1036,864790096045736000),(1037,8117553796211801292946),(1038,753696),(1039,109412029908202684592807978),(1041,1139543212648366256),(1042,1053963273782313099),(1043,1017933926604423282),(1044,16644497528),(1045,9298276030116244635762),(1050,1135026965750218784),(1056,1855545174051389472),(1062,9150404801458388541468),(1068,8486466158589753491595),(1089,2398342468350481932302),(1097,309519768837001462063827255318),(1100,981902378725490711),(1101,30790016974870),(1102,3408064),(1103,1135043460169924701),(1105,2028471242300489109506482273075206),(1106,626472622171607639805522198643),(1107,11806208971389213605905),(1118,1139547610761887858),(1122,2398346971950310670350),(1126,6174662673),(1129,136352327729185),(1132,9150449853955188408377),(1133,1035927976699158551),(1136,9150666030035837517881),(1137,196819561537571),(1138,1736913),(1140,9298280541963685626063),(1142,1117024662808625184),(1143,70730241089747271422132338),(1144,1288079525166710806),(1145,86447346669393527330840598),(1147,3449209),(1149,12618608887593540706386),(1151,1761433),(1152,15772377295),(1153,2028466291749516073564784185065478),(1154,544999331955408928),(1157,517972787932479526),(1158,413),(1159,3088695),(1160,71032878391039350506381512),(1161,8121122872),(1162,43982612807702),(1163,655392),(1164,96718677800160054364004384),(1166,594245071879327059109264850984),(1169,8121024568),(1170,68727597850680),(1171,1058466873409683663),(1174,116562259992721),(1175,3547423),(1177,428),(1178,13577348635934797389872),(1179,10551947485560669921312),(1180,10551947485561072607287),(1181,517973337956999210),(1182,1139543212648112304),(1183,1139543212648267957),(1184,932355637073027214),(1186,6490985157319089344654892337651744),(1187,1855549572299366432),(1188,32438948806682),(1189,2312442299146564760276648040136722),(1190,11437526296992653131814),(1191,1103511116020621519),(1192,14020088512500382261301),(1195,4611978784842518511658),(1196,1139543212648366288),(1197,1135026966689980494),(1198,414381199000338458),(1199,8080583716077746520086),(1200,3514721),(1202,3481935),(1203,1080983769819512859),(1204,517946396431958042),(1206,5839044663),(1207,3209985700644520198170),(1211,1040449725382910154),(1212,420),(1213,3383607),(1214,1135009366786129952),(1215,117660226871319),(1217,3449175),(1220,9335169523761758765171),(1222,9187527987483609186358),(1223,1139534964968824946),(1224,3416445),(1225,1139547610090455154),(1228,416),(1229,3416411),(1230,968388282987126926),(1232,32040223802816536584192010),(1233,1139544862318485692),(1234,1085494517078286505),(1236,424),(1238,13208413754460270542886),(1239,132505379938449),(1240,132505111175335),(1242,1035930179346415643),(1243,2147696662),(1245,1080977723311128718),(1246,8117553798412569755763),(1248,6107144214),(1249,1040445877024571527),(1250,8634058125027579117706),(1253,7600923335263932358715),(1254,120410953375944),(1255,3039543),(1256,968387732895285383),(1257,139104060145757),(1258,113812741693455),(1259,120410684850290),(1260,8523382168583599734931),(1261,96723216019005593306497079),(1263,9150639008432972570679),(1264,990912325082046578),(1265,916142128071627735384957280306),(1266,8043645190834743615543),(1267,1058466322915647630),(1268,1080977172481056822),(1269,132505379938511),(1272,1058466322848465038),(1273,1085497266394235024),(1274,71032952232058840738758770),(1275,981886985562406939),(1276,1139543212648317098),(1277,16980254908),(1278,20106845313730116569565395107298164752),(1279,1139544862318485724),(1281,139103053766856),(1282,1139531116342493384),(1284,68727262109756),(1285,130307833077937),(1286,9335137998015349252265),(1287,11585073225236054728730),(1288,11806479192865622065184),(1289,14020088508102268911676),(1292,6174670880),(1295,517946946456313882),(1296,7584055375),(1298,1657386792527913033),(1300,562985691509030944),(1301,35738087718941),(1302,1139547610493157490),(1304,3449191),(1306,544751652661659300328564228240),(1309,1810632),(1311,1085485721589465289),(1316,25233924197),(1317,50032946708506),(1318,1585333594590093344),(1319,986399382491603098),(1320,139104060407869),(1321,16980476117),(1323,50031738748950),(1325,117661570228358),(1326,8634067138824910782578),(1328,1585317101915709472),(1329,35737886392352),(1330,1058466322915647686),(1331,118211594494102),(1332,1058466322848104590),(1334,19260997664),(1335,14020088509751603241019),(1336,1745010702),(1337,5839044630),(1339,37781330205426611501801486),(1340,124806650757288),(1341,43982612807694),(1342,132502963167313),(1343,1040445326933483655),(1344,108203325485551235583762470),(1345,579425458704555253046377447483),(1346,1080977172749303840),(1348,139104597278893),(1349,1053963273782313166),(1350,2066283061724913516558),(1351,12765709907790410670106),(1356,1121528813870252208),(1358,3394610777814538125334),(1361,11437499272096421175318),(1363,104580717310647218387673146),(1365,1288077325875019802),(1369,1396163716999208998),(1370,1288061931168702486),(1372,1040449725517127830),(1373,1558314196654440474),(1377,2066283061724913549334),(1382,391851654179455002),(1383,544971292731113504),(1387,4612095889977903415318),(1395,1053962173532463302),(1397,1044962121035858055),(1398,12322888959833724805134),(1407,1324114368828596230),(1408,1040455772629491847),(1410,113813010128967),(1413,8670956117324985655441),(1414,13208413754460270772294),(1416,114363102445583),(1417,252569993078367505851036745734),(1423,1139544862251368668),(1425,1558296054712582203),(1429,1121530463808970936),(1431,7302553858654636807934968194465862),(1433,4362567736),(1439,103375628089504463476916294),(1442,6493974569610130817105),(1443,792729752825872427),(1444,792729751214448679),(1447,9335137998015349260457),(1449,9298280541963685781712),(1451,117112015798416),(1452,792729752825061391),(1453,1139543212647948381),(1455,1085494517749383337),(1457,35738154893344),(1459,1693419987324641335),(1471,9298240006267967594703),(1472,74960116241692341310070841),(1477,9335169526511544615120),(1479,9335137998015014060238),(1482,109416679050727388246532170),(1483,12886179873),(1484,981890282352779328),(1486,86447494243346117275418638),(1488,157234122432534),(1489,12886147105),(1490,76471642491624498616574016),(1494,927825093705998360),(1495,1135026965348057115),(1496,1540287703248683087),(1500,188030649032774),(1504,183),(1506,113262583201825),(1507,1139531116342124698),(1509,9335169515515353694236),(1510,139103053611165),(1513,1040449725517127703),(1515,9187564043226314358990),(1516,1134986279256711183),(1519,128655746220065),(1520,119859653066785),(1522,1135044009724444696),(1524,1085494518957662409),(1527,193),(1529,2039961),(1531,11437526317883373985814),(1532,105564860842038),(1534,187),(1536,1044962120432017577),(1537,1080983771161509969),(1539,121510733349021),(1547,2040023),(1552,1288061931168702478),(1555,238046415077390),(1558,1135039612953878729),(1562,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfbc06885ed0ad9 0xa7c14b85dd023a 0x248c4c8874b0ed2 0x271208ec999121a) (w 0x72a003c00706da 0xf2c52b4163816e 0x115c1bc84c08397 0x1e40b243b7833e)) (q (w 0x245c53e8922879b 0x181416f81b687a3 0x241439085a70d7e 0x7c48543db8982) (w 0xd041d043f1803a 0xe8611b82868683 0x22ca1ffc77d1155 0x11c0d840298052))) (q (q (w 0x85e10b881c8817 0x1afc49786570361 0x130448a87210216 0x108e2668b8e8363) (w 0x2922212c4930979 0x43c331805111ee 0x132413c405191e2 0x115213cc9030172)) (q (w 0x23dc31a8983063a 0x11c1dd8336863b 0x20743808379003e 0x24cc53989b70efe) (w 0xa2c3fd88a9122e 0x222c3fa8318866f 0x7c223881d122e 0x11544db877f008e)))) (q (q (q (w 0x29cc00fc9330e02 0x18e435a840a808f 0x26dc3bf89e50caa 0x219441b8933121a) (w 0xac218cc7fb1152 0x4bc1bc808f0d2e 0x24cc40e89170e02 0x2cfc3788128811f)) (q (w 0x2594273849d07ce 0x26a440e89171306 0xe5c09e412f92f2 0x14ec31c8a4b186a) (w 0xc9402642b19266 0x29c2192caa3009b 0x19e40a980770216 0x2a8c143829f032a))) (q (q (w 0x54e30686a3046e 0x5340bf82e30ef5 0x18409f80e3016e 0x42c39086bf125e) (w 0xfac3778619020e 0x1f9c41c86fd0f22 0xc7401441959066 0xa64c186b31306)) (q (w 0x13f42f1890f0d9d 0x102e2898576872f 0x111a1d0c0e50741 0x8041e8442981ca) (w 0x243435a81f087a3 0x21720f8c9990d52 0x10ae45a8845126e 0x26643ab815b011d))))) (q (q (q (q (w 0x52c3e3408f808a 0x1b944db80e51132 0xa740a4415b8206 0x10ee41b87d31166) (w 0x10f624c8a6d126d 0x228a224c29d007d 0xa1430c8379004a 0x25ec4b08457048e)) (q (w 0x1af41d284a10216 0x246415682190d6a 0x210a10cc29d05ce 0xe9641d8839045a) (w 0x472155c2e70555 0x9943f7886709fe 0xc3c4d1444b82aa 0x86c0ac430f8b8e))) (q (q (w 0x20b40ca884282b3 0x25b20cac6e5105e 0x1e8a00fc0e5003e 0x20fa22ac85b14ee) (w 0x1f9c416883d0556 0x2d1222cc82f1072 0x124c60384bf007a 0x6ec419445b82c2)) (q (w 0x19dc0f341bb81ca 0x11b61f5891688cb 0x1db2237c0e50f22 0x292445f44738a36) (w 0x1f1c0a5883688ef 0x28641e284808297 0x1f5414187de88f3 0x122c24d82370f86)))) (q (q (q (w 0x1a8c35f84791732 0xb9407d447d8c1a 0x213c43288b30fa6 0x1e0c18f814b08fa) (w 0x44cd8639027a 0x2e5c2b1889d1266 0x18743ec447d8206 0x122c24a849b082e)) (q (w 0x51c00284790de6 0x1cf431c85ef027a 0x39407080dd1336 0x2e5c4db889d1266) (w 0x6da002c14b0206 0x22cc3e986bf05ca 0x14306884f10ca 0x11f45cb814b00b6))) (q (q (w 0xf4453140059782 0x93c08788d910b6 0x21441e5882c8297 0x22fc1e58842882f) (w 0x135406d88b888fb 0x6ac1e5847f8e82 0x51c4b08a61004e 0x17bc4db89330c72)) (q (w 0x121e11b82828903 0x17ac0a5873b0901 0xc7c44e873d0ac6 0x293417a813a8903) (w 0x6dc2d482bb14c6 0x2ebc3f588d910b6 0x2584127810f13ee 0x1da430686bf1266)))))) (q (q (q (q (q (w 0x4cc422413b921a 0x26dc23c889f0932 0x4ce4998639027a 0x158c26e84810276) (w 0x4ee18f889d1336 0x29340db81df0485 0x22cc41b826d053a 0x1fec454884f10ca)) (q (w 0x158c26e831f0276 0x183435f893312c2 0x8a209dc90d0ed2 0x31c12d876300fe) (w 0x120c5ef83950e76 0x234c206810f0c3a 0xdfc2778be1018a 0x1aa42b184dd0276))) (q (q (w 0x4ee000889d1336 0x532114ca8f10a9 0x20f4094839905d6 0x24cc31c81471072) (w 0x72c0d5847e84b7 0x11f424a8a4d04b6 0x17bc4b08a6108f2 0x4f403c89b7028e)) (q (w 0x105c12dc9330c72 0x158c18f814b136e 0x1cf42f7899b0bd6 0xf0409d8423113a) (w 0xc7c0a543958002 0x22744cd831f0266 0x104a099c001072a 0x145c1138001172a)))) (q (q (q (w 0x7ec5ef842f0732 0xf04109842307a6 0x227439e82d906fe 0x2aec1e2807c8427) (w 0x43c17980e514e2 0x13bc469889d1336 0x31c000831f06fe 0x1409980c50426)) (q (w 0xa741e840058276 0x2f0441b807d959e 0x145f088651166 0x23741738a0e800b) (w 0x2682062c8711086 0x69c23241339072 0x84e17380fa8277 0x22d2113c3e307b5))) (q (q (w 0x1b41a24395883e 0x69c0e38254868b 0x25a436780e105c6 0x295c33480fb159e) (w 0x225444788330862 0x222c3fa884b0c2e 0xf1630686a310c2 0x137404782db0da9)) (q (w 0x145e0873b078a 0x20cc48c889687b7 0x1036430884b112a 0x216c46c892510b9) (w 0x295c1a286688827 0x10340478413068b 0xf6c5e0860d0d7e 0x1eb21edc00509ba))))) (q (q (q (q (w 0x11e606b842391fe 0x1dec03082e30b71 0x29e223ec14d016e 0x1b9223fc1fb07a6) (w 0xb7c07285bd0342 0x10c428e8b630a02 0x21841ed8bc11066 0x30020d0c0051096)) (q (w 0xf4c3f644818a2e 0x10145e9449183f6 0x122c3e4895d1382 0xda424084910206) (w 0x34c3a844818962 0x1204190882d134a 0xf6c1b484b100e6 0x1cc5e644818342))) (q (q (w 0x85411385828917 0x216c24584910a2e 0x20b446c830b105a 0x211c2408bc10642) (w 0x294a113c1a107b6 0x27ac4fd875103e6 0x1cc02d89a50daa 0x1132039c3690962)) (q (w 0x2c042178175048a 0x133450681cd039e 0x122c0ad417580e6 0x6845e0832100e6) (w 0x8545af41cd87b6 0xc84039815a839f 0x7ce1ed81a11782 0x7cc0a781fb085d)))) (q (q (q (w 0x7345738361039e 0x2f04190817500e6 0x168a0e6c3db0342 0x3409886ab0aa2) (w 0x75402e805305a2 0xd341eb81ff0386 0xb7c5058197134a 0x7ec2de8601085e)) (q (w 0x17140ad848b029e 0x43c0e683f713d6 0x5d403986e5044e 0xf6c0d08bc10642) (w 0x2f042188b6280a7 0x2184425889705ce 0x108a02ec053000a 0x1fac42881a50006))) (q (q (w 0x216c42e882d11b2 0x33c48a4003908e 0xf8c4f5841d1572 0xc087805b0daa) (w 0x2f0402e805307b6 0x2d9c0d9862c8007 0x23dc17a833306e6 0x4242da86bf0d46)) (q (w 0x19d43908719055a 0x1b9428f8499007e 0x236442d87eb10a2 0xf6c423885d105a) (w 0x211201fcbc100a6 0x1bd446e88c10892 0x10f4439405d821e 0x1b94029805d105e))))))) (q (q (q (q (q (q (w 0xf6c001803f1782 0x15640c683968007 0xdf4121403f8d86 0xa743fd8b670c32) (w 0x6dc19982e31166 0x25ec4b086b50ed2 0xfc37283730d42 0x158c26e873b09a6)) (q (w 0x22cc14e80051112 0x2f0441b823710ca 0x213c1ca8003109e 0x22cc5e08837053a) (w 0x2052029c00310ca 0x8545af834d07c6 0x122c1e987fd134a 0x1cc37288990876))) (q (q (w 0x1444480d30642 0x2f0441b8865109e 0x130202ec0530006 0x862039c05b047e) (w 0x258403986e51132 0x17445a89190d7a 0x22cc5e0883700a6 0x22a4444884f10ca)) (q (w 0xe00280030ff6 0xb6400283911789 0x8240c940038006 0x295c17182e10092) (w 0x1ab44a4826d0cd2 0x202c42188d5046e 0x72a002c10f117e 0xc41f88031176)))) (q (q (q (w 0x10c408a40538c1e 0x14c448889500bb 0x14e0018bc1150a 0x1ce444860f115d) (w 0x251a029c00300a6 0x1b453d40d387e6 0xe0c03686688263 0xc41f885711c2)) (q (w 0x4520a7cbc100a6 0xd140adc85b11b2 0x14c1e084dd011e 0x20da0a7c14f1782) (w 0x53c45988af062a 0x53e0aa8bc10006 0x21845e081cb105d 0x21940bac8670fde))) (q (q (w 0x1b41504197908e 0x137404781a18cd2 0x4c4150408f8782 0x26c04787ae8263) (w 0x93c4328bc1105e 0xc5a047c197108e 0xa2c27741a5829e 0x69417980e506fe)) (q (w 0x21c4047837f09de 0x20fa047c14f10ca 0x34079414f8396 0x1c14782a1071e) (w 0x56c42b4007810a 0x3ce5e08003001b 0x4920d2c08f00b5 0x1444dd80cf0112))))) (q (q (q (q (w 0x20fc46a8369000e 0xec37240078002 0x23c00188e1000e 0x43c0d28bc100a6) (w 0x3941a7400781e6 0x19a452b806d019e 0x9c2028c8430077 0x94a047c1150342)) (q (w 0xfbc06f812b04d6 0x245c52b8a4b092a 0x20e43f3883d103a 0x43c14e82a3054a) (w 0x14404786e5022a 0x6945e08053000e 0x22415b400781e6 0x1e6c042828e80a3))) (q (q (w 0x54400080cf1132 0x22bc41b829d0a02 0x2f04003884f1166 0x65c003c00300a6) (w 0x23e003831680a7 0x14c047803b105d 0x1e0038865108e 0xf3c22b403b82aa)) (q (w 0x1254050813700ee 0x1c541f485870972 0x1c0429d8141121a 0x13bc306892f1266) (w 0x219c3f7886106fe 0xec001886d10ca 0x25042924003800e 0x14e538833b00da)))) (q (q (q (w 0x12e4066849300bd 0xf841f1892d0766 0x29c419d806d07be 0xb6418b82f301ca) (w 0x1c545cb81431746 0x6941bf84ef121a 0x1c01d824f0006 0xf9425084be8007)) (q (w 0xbfc22184ea800f 0xee1ae893d0696 0x1fb44b08301127d 0xcfc50680d90d7a) (w 0x21742d4890480bf 0x212c1f588d910b6 0x23c02f8000811f 0x216c416879307d6))) (q (q (w 0x17e5e080031096 0x1b8c5c08b5b1199 0x28341088a630862 0x15544f982011782) (w 0x76c031408f8002 0xb3404680070c82 0x1a9c32389610356 0x1ad435d86bd0216)) (q (w 0xb9c5088455118a 0x237411b83eb1106 0x202c42187a30e22 0x28a4567884480c7) (w 0x2252031c063011b 0x4d2031c063011a 0x18ac31c80a18356 0x80c02682950d56)))))) (q (q (q (q (q (w 0x3840b140cd840e 0x41c066889312ae 0x8dc10184550216 0x210c3d1871111ba) (w 0x79a066c8bf1016 0x3ce33e8511139e 0x3cc05b810b0ddd 0x81c54680dd01c2)) (q (w 0x1e9411b829d0406 0x1374422880f1182 0x4ae5e08026824b 0xb9c095829d0045) (w 0x23c03180cd024a 0x8e2938bc100be 0xa7410981391125 0x33401186fd17b2))) (q (q (w 0x2f0402f808f00c6 0x7c444b40238a4e 0x149c011888b1066 0x8e047805f1782) (w 0x24fc1108b4f0fd9 0x155406c878b1406 0x8c5e080030826 0x22fc29381f080bf)) (q (w 0x293a031c84311ba 0xb4a034c34300d2 0x1a407f820b16b2 0x1b943f08111180e) (w 0x25341b9880d031a 0xccc35a897b0d4e 0x90a034c29d046e 0x25ec4b08769149a)))) (q (q (q (w 0x83c0d386cf0d42 0x158c26e82e305c2 0x2304407829d0116 0x75c05b80f2811f) (w 0x2a8c1668021034e 0x1ad44bd86a7129a 0x42c083808f036e 0xa7411b852709ba)) (q (w 0x58a047c8c1101e 0x1aa409e82d300ee 0x1b3c350869b0c72 0x374070820f034e) (w 0x3ec56182e305c2 0x203c4608069011e 0x86c04585630a4e 0x107c14e82370002))) (q (q (w 0x1cec0318027053a 0xc5e0802300be 0x10c420f88968047 0x17c39d80630046) (w 0x2f040ad40239782 0x18e011805f90ae 0x13420182e116c5 0x814104863b0eae)) (q (w 0x8dc136860d113a 0x22fc405884311aa 0xdbc2c284f880d3 0x23dc0ce83730dca) (w 0x1ae436d800112f6 0xccc25683430d6a 0x2532045c041024e 0x165c3ae86a315fe))))) (q (q (q (q (w 0x2dc394867d098e 0x101436d801502ca 0x1e045e384ad0686 0x149c07f810b020e) (w 0x1eea00ac0411006 0x5404d896f0ad6 0x20441f88e10116 0x149c2f580690006)) (q (w 0x8c5e0860f09ba 0xc7c02e401580c6 0x5444888950002 0x7c446e40158046) (w 0x235a020c8bf1086 0x149c02088e1083e 0x18c0118bc10c1e 0x7c44194023802a))) (q (q (w 0x222c44b8001063e 0x18c29380150046 0xb841048464802b 0x1e412a402385c6) (w 0x1dfc102820900ee 0x5402d406384da 0x68c5018096802b 0x22e072831c80d3)) (q (w 0x11c41818a7f0001 0x560018015074e 0x1b92047c5551311 0x28c47f809b803e) (w 0x16c00a8317105e 0x366307886c819b 0x11041f180ff0261 0x3ce1d3897708ce)))) (q (q (q (w 0x3fc48a8b051599 0x3cc37280e512be 0x545e0882f0146 0x28e00180cd074e) (w 0xe1453f81b50fe1 0x28c266802d03a6 0x5406683a7010e 0x3941ac40158006)) (q (w 0x3360aa80148147 0x3ce1b083f907b1 0x301c493843f1379 0x54a079c3a701e6) (w 0x25b412383550822 0xc5c17980fb81ca 0x137443089330e02 0xdfc27788470fde))) (q (q (w 0x3cc00a80cd10e2 0xb645cb837f0006 0x210a00ac05b002a 0x55423840cd8852) (w 0x1f7c11b880c81e7 0x2a2a083c85b1086 0x4462698be9139a 0x211440788c1090d)) (q (w 0x3cc0888002824b 0x5400183b1002a 0xb8409d40f381e6 0x2b3c0db86cf05c6) (w 0x22ec41f88e10102 0x18d448686b51006 0x13643f1412792f2 0x183c093413189ae)))))))) (q (q (q (q (q (q (q (w 0x8dc011413b89ba 0x10c44198b330666 0x1ad409d888b0fea 0x49c4bc8635121a) (w 0x8c0db412789ba 0x23b40938a848047 0x3ce0aa80f31782 0x2a2c3728405048d)) (q (w 0x1c0400184250222 0x1c5418b882f1266 0x6aa088c015121a 0x4a46108ab500ee) (w 0x44406c4127817a 0x3ea088c0f310c2 0xdfc27789330e02 0x3ec18b82f281f7))) (q (q (w 0x211c43888610222 0x3ce26e80f30fde 0x2c0406789d90025 0x145c0c68031050e) (w 0x210c04385590d86 0xb8c0e282cc8063 0x42c00e829904aa 0xe84555876d06e6)) (q (w 0x18d431d80310dca 0x25e430682370c72 0x233c5e088431266 0xc45f880b10b6) (w 0xdea00ec01509a6 0x244c49181df0b5a 0x236448b8acf036e 0xc626e87eb105a)))) (q (q (q (w 0x3ee013829d007d 0x3ec372808b004d 0x2f04018897909a6 0x158c00e860d0d7e) (w 0x114a00ec0f3002a 0xf7c05e834d0812 0x21041f183ef08ee 0x1da438a8917097a)) (q (w 0xc64998701121a 0x2aac07dc0ff0d09 0x18e4421811181ca 0x28ac01841299266) (w 0x132c21981ed1422 0x1da423b86b508ea 0x1e440178917121a 0x20fc08a80d30546))) (q (q (w 0x24344bc808b0fce 0x1b945e0800d0252 0x134c001801d064e 0x1e8a00ec0f3002a) (w 0x12f2018c203006a 0x197c4c18715076e 0x18ac10781350cc6 0x22fc2b180310c66)) (q (w 0xa6446e80e51016 0x3082018c843052a 0x5fc05b8ba10036 0x1ad40e281c70cbe) (w 0x22e080861b0aca 0x26200ec1550039 0x2c4201fc03f11fe 0x245c3b683e30676))))) (q (q (q (q (w 0x1834497803f0dca 0x211c079801509a6 0xc5c00e882f10e2 0xe4416c403f803a) (w 0xe8201fc0f3007e 0xc5c417833b0a06 0xc9c372860d0d46 0x3cc00e8847007e)) (q (w 0x51200ec01509a6 0x22543d1871107d6 0xb9413d8766807f 0x3ce48686b50202) (w 0x12b43c283230b01 0x15422d4135884e 0x3fc3c4830711de 0xb9c404827b13b6))) (q (q (w 0x109c01f813511ba 0x80448687150d6a 0x225445f880b04da 0x1b9201fc0f30fbe) (w 0x74001803f019a 0x2f04421885b11a6 0x234c4768015112a 0x44c47f87be807f)) (q (w 0x269423f40558202 0xc1a066c4ad0642 0x20744db849301fe 0x1c8435f89da8227) (w 0x124c60384bd08ce 0xae1f1802a8277 0xc1c00980ff122a 0x2374173813b13c2)))) (q (q (q (w 0x33c02a87df019a 0xbf41b484271572 0x210c001808710b6 0x1b4c20c83d480ab) (w 0x83c0e0817f00e2 0x7140e3808b093e 0x8d41178a6d0532 0x3f45d08149065e)) (q (w 0x1c6072810105ca 0x1a94009836d1349 0x12b41e9832113c2 0x26da045c0870b16) (w 0x3ee07280cd81f6 0x1b423980311189 0xfdc27c83df031a 0x210c07283610a2a))) (q (q (w 0xcba018c8dd05ce 0x7fc24681c301fe 0x13e44f5857b0842 0x2240ce836d1386) (w 0xc460389e10026 0x22c46e82e70002 0x1b9407280710fbe 0x22fc23a856300aa)) (q (w 0x54467885b1016 0xc600180871086 0x13c202ac0f31085 0x3fc009891500b2) (w 0x21c2568bc713c2 0x1662138ab9019e 0x16431c81110dc9 0x1543ef80af1266)))))) (q (q (q (q (q (w 0x210c01f803111aa 0x54469885b1782 0x1752018c003003a 0x2784412817702f2) (w 0x2a2a01fc427095a 0x236413140559406 0xc426e87eb1096 0x1e9a02cc5631782)) (q (w 0x80406b813511fe 0xa74567850101e6 0x17e449140718066 0x258444b880f149a) (w 0x11ec0ef82e705c2 0xcc14e808d1666 0x2be070813e8117 0x158c26e80710115))) (q (q (w 0x6543da834a80e3 0x29742ab829d0546 0x164038881d0926 0x7401880151782) (w 0x59412940fd8006 0xaec0cf87e7054a 0x37c07182e71012 0x111c18283e701ca)) (q (w 0x1da420682dd08ee 0x207448b890d0d6a 0xc43728bc109ba 0x1c407e8111802a) (w 0xc400e800300b2 0x16600085631782 0xfc1fe407180be 0x117c07f836f022a)))) (q (q (q (w 0x109c28080cf0bce 0x46201fc033053a 0x1c401f86e50146 0x2f04018801d0006) (w 0x215a01fc01500b2 0x22a038c8d9022a 0x462045c033062a 0x1c40458111062a)) (q (w 0x7400184dd007e 0x55402c8bc10062 0x16646c8216807f 0x85a038cbc10062) (w 0x3f6019808b853a 0x18142ad85c71701 0x7d43bd41118c0e 0x73c08882df04a6))) (q (q (w 0x1e4424982a50546 0x38c1f187e7107a 0x12f410b847701be 0x1b9406689170146) (w 0x1ad438a876901fa 0xc840388035121a 0x2f0401f8031002a 0x47a038c003003a)) (q (w 0x109c14e8ab9019e 0xd43c840a38066 0x211404682af0002 0x11dc072882d0fce) (w 0x28c37280cd122e 0x74038890d0ed2 0x2f0401f80310006 0x18142e2834a806b))))) (q (q (q (q (w 0xac0bc407185be 0x33c07f8649122a 0x12f434c82848057 0xc1c3878493031a) (w 0x2ae4067802b012a 0xbf40198427053a 0x7b4515402b810e 0x278426587c70866)) (q (w 0x20c00087e9010a 0xa8c1f184930f22 0x45415c881d01a6 0x20e43f3883f121a) (w 0x2f0401a8087105a 0xc4001801d007e 0xfc01586e501f6 0xc00e80311782))) (q (q (w 0xc618b802b82aa 0xd619087b500a9 0xfe3bf83cd136d 0xfc07080dd0171) (w 0x21cc01a80d8807f 0x1e5419e803f04fe 0xbf4213846d0986 0x21ac42388670fde)) (q (w 0x218444e873d105e 0x1b9202ac90d0e2a 0x218441780550852 0x634164828680ab) (w 0x13e426184510a62 0x145441583c3078e 0x124c60384ab0972 0x25e431a890d0e2a)))) (q (q (q (w 0x1c04123840501ca 0x20e4b6834d1266 0x20c52e89e10071 0x21844358847006a) (w 0x91c20282d9172e 0x13bc4998701105e 0x74018805506fe 0xe60158003002a)) (q (w 0x21b451084931515 0x13bc12384050072 0x24cc380805506fe 0x54001801d10c2) (w 0xe60158031105e 0x109c22f80cf0225 0x3ec372405586d2 0xc4417801d00aa))) (q (q (w 0x15600180390056 0x1e842e2853f0621 0x1b426184cb0a56 0x122453880530726) (w 0x1ef425680ff022e 0x1cf4072886b0006 0x1c041238405113a 0xdfc27783911266)) (q (w 0x1545cb82d9105e 0x7401580310072 0xd9c2f84003802a 0x47438985db0abe) (w 0x21b400188730a82 0x47c14f82970722 0x1de43808247080a 0x2434499896d0e96))))))) (q (q (q (q (q (q (w 0x211c43387ef003a 0xb6401c801510d6 0xdfc27780e510e2 0xac018882f00aa) (w 0x565e084128007 0x764278aa71095 0x20dc41989f704b5 0x14ec39e846b1782)) (q (w 0x13445c78933113a 0xae2b185eb0006 0xc268831f1149 0xe617282ce8063) (w 0xb7c5e380ff0121 0x23c4ff86070886 0xc401c87c7095a 0x15544fc81c308d6))) (q (q (w 0xc6015800309a2 0xe40eb878313f9 0x28ac080876705d2 0x18e448686b50f8e) (w 0x20cc306863b1266 0x14e3f388431072 0x24ec15282c904a5 0x180416f853f1666)) (q (w 0x8ec11985a70c0a 0x2a2c20285970b22 0x20f42858053095a 0x20ec41c88430fce) (w 0x25e43ac846b1782 0x158c001802b0062 0x1f4c3ea81ca8057 0x25a407989cb02da)))) (q (q (q (w 0x14ec081801d141e 0x76306863b1266 0x1dac44d81d705f5 0x105c56781b7103e) (w 0x215446c885306ca 0x21443f5884b10b6 0x243435a8277109e 0x227439e89791462)) (q (w 0x7600e81230006 0x24cc29d810f04b5 0x233411c81268063 0xa0c52685ab00ea) (w 0x22a445988ab0e12 0x1ad413b80310ff6 0x24cc31c890d0e2a 0x8dc4bc87590c6a))) (q (q (w 0x14e1e288888063 0x1cf413b801d0062 0x216a00ec003113a 0x62018c27700b2) (w 0x63c0c8833d01ba 0x131428082e105c6 0x1f5442681b7129a 0x41c3eb87d90f86)) (q (w 0x18d448686b504ee 0x8dc306863b12f2 0x1314463405581e6 0xb7c5b181b713be) (w 0x165c2ca85a70c0a 0x243435a8a8b080a 0x1f3a03ac9790eb2 0x3cc03a84ad00aa))))) (q (q (q (q (w 0x1cf400e8031046e 0xc015873b113a 0x2b3a015c5630bd6 0x2f0441688d907a2) (w 0x28fc13e403190b6 0x1665e0805880ab 0x14c429582eb0191 0x1d652b86690036)) (q (w 0x1d41c982db07b9 0x2274525806d0e7a 0x233c0878669098a 0x158c00188b3118e) (w 0x23e1f182b88107 0x1cf403a839307ba 0x7ac036889d1496 0x20dc4fb883d0a16))) (q (q (w 0x17ac00180831782 0xc439d802b0ac6 0x1b45a3800080eb 0x43c334809592d2) (w 0x17ac03e80828147 0xc403a873b0056 0x4045e5848e80eb 0xd04597407d81fe)) (q (w 0xf8439986dd069a 0x1b4025814d013e 0x26dc09e80e301be 0xe4c02a86e500fa) (w 0x22fc23a83c10ac6 0x28c449986391016 0x29445b1405592f2 0x210c0838251095a)))) (q (q (q (w 0x14ac41481c50a7e 0x18ec39e80550a62 0x183444e8a310eb2 0x231c46784c512f2) (w 0x17ac00188bf1016 0x22c09540558ac6 0x1cec018807500aa 0x101429a402b8056)) (q (w 0x156015805e8063 0x46202fcbc11085 0x225203ac02b1782 0x18aa002c8b3000a) (w 0x185c4b381f50262 0x4f45ac89688107 0x5ac01081a70106 0x140417082e3031a))) (q (q (w 0xa740db894d0402 0x8dc0008005159e 0x1ad4015807504ee 0x24cc31c890d0e96) (w 0xac2002c9790c6a 0xb8c0b1407581be 0x25a450f80dd0092 0x19a400d8bc11086)) (q (w 0x202c45988f3021e 0x3a041c9330c72 0x12542c7858d0792 0x12459184831292) (w 0x14ec48687690096 0x3e4bc8a311266 0xbac32186c10745 0x1d4007827500f6)))))) (q (q (q (q (q (w 0x295c52580d30036 0x27dc41f84ff0cd2 0x20ec41c87e7106e 0x18aa007c003121a) (w 0x1d608781f51152 0x69c03a80950279 0xb8c0c6816b0042 0x2534100850105c2)) (q (w 0x8dc567829d036e 0x1ad40418bc1001e 0x18d44998639121a 0xac00283c112f2) (w 0x4f2002c0550a4e 0x18ac0d581f500ee 0x8240708b6305c2 0x9b4031804d040a))) (q (q (w 0x22fc44a8bc11086 0x18e446a885b1016 0x3e306863b1266 0x1f40e1896900bd) (w 0x216c00783a70a7a 0x2a12007c52709a2 0xf8c58540218056 0x1d2c069856d0f26)) (q (w 0xe9c29b853f121a 0x214c27f802103a6 0x1400784d110ae 0x8c2010c0030056) (w 0xb8c0c787830216 0x6dc28086cf0506 0x2f0441f88e10102 0x224440188bb1186)))) (q (q (q (w 0x24cc31c890d0d6a 0x13600189790c6a 0x82407082e11625 0x18c0db894d040a) (w 0x1ffc41d8237159e 0x243435a888d116e 0x17202ac9790c6a 0x3c0268bc10c1e)) (q (w 0xc010802b000a 0xd345dc86e4809b 0xebc4f889d1140a 0x21c05f80510db6) (w 0x3fc5344051874e 0x20ec3ce8969010a 0x214256878c80bb 0x15b41f189e7012e))) (q (q (w 0x34c5e0805d09fe 0x14fc0e1803900a2 0x74c1d385370a7a 0x24cc3a58701009a) (w 0x3c2688021121a 0x16001802b000a 0xac2f5801d107d 0x2f04029860f000a)) (q (w 0x229c12a400f800a 0x25a40e281c704ea 0x43c33480e101ba 0x22cc46788f31086) (w 0x243435a88bf1016 0x20fa00ec9330c72 0x9d2010c8e10166 0xf84021839305d6))))) (q (q (q (q (w 0xd3403683c1138a 0x142c0f58b0d07e2 0x20f441d87e7106e 0x8406989791462) (w 0xf045e0800d003a 0xc002890d001e 0x7401083150056 0x3c1e08bc1001a)) (q (w 0x8c2007c02b000a 0x2d8c3b5833d05c6 0x238441f84c50a02 0x28c444888c31196) (w 0xc44e873d12f2 0x82401280c2803b 0x2c3419e82f9040a 0x29341f4878f01ea))) (q (q (w 0x20cc41c850b1502 0x1cf44868715107a 0x25e451884ff11c6 0x23b400e8055062a) (w 0x1444e8bc1150a 0x2c7a00ec0030056 0x8dc25685930b4e 0x233c4218107098a)) (q (w 0x18ec4bc8759118e 0xa7401140218c1a 0x1ffc41d8237159e 0x243435a88c3116e) (w 0x1b92011c9790c6a 0xdcc04480cf0522 0x20fc36d80010a02 0x18d405f88e10102)))) (q (q (q (w 0x2012c08712f2 0xd3416d80398e86 0x34c3c8850b161a 0x25e45188023121a) (w 0x8401283150006 0x1400e8bc1001a 0x1600780030056 0x20b446c831305e1)) (q (w 0x212c2d4827f1782 0x1fac42d885d10a6 0x24343b4871510a2 0x17ca006c003000a) (w 0x7d43c1400f8ae6 0x6440d3820f0c56 0x6dc4a682e105c6 0x2114460880f046e))) (q (q (w 0xa942b9401d9192 0x202415d85f30fce 0x16a448c800705ce 0x1034020808d003a) (w 0x1ad42b1800d1782 0x18e448687790e2a 0x144bc86351266 0x1d7a003c0030a4e)) (q (w 0x2374459889f021e 0x7c418f8842801b 0x2374173800d03a6 0x3629388bf10b6) (w 0xb8c024836b0325 0x21140db82d305c2 0x2e7452b8bc1011a 0x22d45d788c1101e))))))))) (q (q (q (q (q (q (q (q (w 0x24cc31c890d0d6a 0x183431d89790c6a 0x78c3fd866c803b 0x17cc50482a50942) (w 0x28a440482bb0c42 0x1ad400e85a905ce 0x18aa010c90d0ef2 0x80c17080e103ea)) (q (w 0x6dc19282d300c2 0x23044078845024a 0x942d48a6e804b 0x14f4046853f0386) (w 0x841d38bc10a6e 0x149c268800d002a 0x18d448687790d6a 0xc306863b12f2))) (q (q (w 0x1e0038563000a 0x217442985a90975 0x72006c85b10ae 0x235c307889716fe) (w 0x5600684d111ba 0x7645f81f100bd 0x2d8c01184bb11c1 0x745e085a905ce)) (q (w 0x14001800d002a 0xfd2003c0070a4e 0x146450c8547055e 0x1b240c3827f0672) (w 0x1a4434986950d1e 0x8f413b8412802b 0xf242c980b1002a 0x25843b487590576)))) (q (q (q (w 0x24344bc85630d7e 0x18342d489330b62 0x21744298365001a 0x21443f5885b10aa) (w 0x28c37b8414801b 0x63406e84370c66 0x165c2c982e105c6 0x1dac100889b06e6)) (q (w 0x8dc14e81b70d9e 0x1d645e08845011a 0x25e435f86a31462 0x203c468860d098a) (w 0x3446488dd1182 0x560018005000e 0x760e285490a59 0x42c31580a1041d))) (q (q (w 0xc7c42180c5052a 0x1cf40d7801d0002 0x28a45b186390c76 0x24cc262860d113a) (w 0x22fc40588c7119e 0x3400a82e70ac6 0x760018005000e 0x128415182a5001d)) (q (w 0x28a43108b630ef2 0x3e40082e7121a 0x20e43f383c9073d 0xa8c152855f1076) (w 0x1de4250849d053a 0x18845b1800f0ed2 0x2f042d482e7121a 0x342b18015003a))))) (q (q (q (q (w 0x3e0018005000e 0x235c5e083151089 0x28940cf401591ba 0x2354509825f0a82) (w 0x22fc40588c7119e 0x7648687790e96 0x2472010c2611195 0x842fe88c30792)) (q (w 0x17cc250849d03c6 0x742d482bb0c42 0xb9c5148809035e 0x1ad43b48779002a) (w 0xc006800f121a 0x14c2002c007000a 0xcac161852d0772 0xb8c31987470eca))) (q (q (w 0x1e4bc875905c2 0x360e281e30a59 0x1c0d981a702d1 0x3e2628b6314c6) (w 0x14c400d804b016d 0xb1416189b7027a 0x5fc3b2832b0476 0x18e417082e30c66)) (q (w 0x564bc87591266 0x764fc81f706b9 0xec3e582151749 0x24407f824f0202) (w 0x60c0e1801d05be 0x211c26888a513f2 0xaa200ec003000a 0xb1c0ec89b70326)))) (q (q (q (w 0x6a4295893b009e 0x8612e89791462 0x1e641de83bf0565 0x17ec07b802103ca) (w 0x211c43387ef04ba 0x6a444e873d10e2 0x1443489791462 0x2f0454140218006)) (q (w 0x3fc247824e8047 0x207424982d7004b 0x227439e852b0726 0x92015c86b0eaa) (w 0x77403f81570726 0x8cc160403b908e 0xbe401d87990b5a 0x84015881d0926))) (q (q (w 0x743aa886b0352 0x21a443888470fde 0x25e4518856310e6 0x227439e860d0c76) (w 0x2062010c003000a 0x8cc1294041842a 0x12e4db86ad0152 0x2dc0bf85070bc5)) (q (w 0x165c00d85ad0156 0xb0c4db813d0582 0x24ec02782c703b2 0x211c43387ef0a56) (w 0x18e4486876910d2 0x1cf44bc87591266 0x1364358755113a 0x13429f89d31039)))))) (q (q (q (q (q (w 0x1f2a026c87305be 0xec1278101095a 0x262201dc84700fe 0x43c08084a70866) (w 0x13e2498873108e 0x4f400d823b0191 0x13c4db80910d5a 0xbe42a987450dae)) (q (w 0xac29f803b103a 0x158c4388847009a 0x183431d89330c72 0x1d54010889d0e7a) (w 0x21cc00e886b0006 0x19a4432401d800a 0x861ef8a6500da 0x21c4308834d011e))) (q (q (w 0xae43089791462 0x93c534808503a5 0x1254060403b81fe 0xe4c432868b1646) (w 0x1b41ee89e7041a 0x26b40d3803b027a 0xfcc0108795069a 0x15b40ef83e307da)) (q (w 0x211c4338a25126a 0x15e44a4402189fe 0xe9c0e18865049e 0x211c29b85390726) (w 0xb5a026c9330a76 0x841f987950076 0xac026853f0ada 0x211c268860f10c2)))) (q (q (q (w 0x21a4438886d09fe 0x14ec31c890d0e96 0x744bc8a311266 0x92010c0050006) (w 0x1f2c2568bc70062 0x211c07f824f0202 0x227439e89790eb2 0xae3078860804b)) (q (w 0xb040ff85a701d9 0x211c0e182c30002 0xd5c0ab403185be 0xc416b403b80da) (w 0x18441a6802b0076 0x21b427f84e5031a 0x1b44bc8a3110d2 0x1d544358025027a))) (q (q (w 0x84499863910e6 0xc0028871003a 0x1234249865c803b 0x16c42c98405058a) (w 0x3fc4bc87590b52 0x124c16289e28043 0x3fc2d485190be6 0x9fc01f80d4804b)) (q (w 0x14fc02688610063 0x13440858021004a 0x21c442388670fde 0x24343bc8715003a) (w 0xc00289790eb2 0x164c11b80d48043 0x25e43ac85a9108e 0xbb40c285dc804b))))) (q (q (q (q (w 0x17cc4a884a1093a 0x16a442387ef0a32 0xee48687790ed2 0x9fc03b823b0171) (w 0x1340e188611292 0x9401d853f0a72 0x844db813d0036 0x1fbc26886f510ca)) (q (w 0x74434884710ce 0x18e4486871510e2 0x8c00180051266 0x211c438801d0b52) (w 0x259a002c003000a 0x2f040a5401d845a 0x216c428801d109e 0x76001800510a6))) (q (q (w 0x2532010cbc113ed 0xb140708075031e 0x6dc28081df05c2 0x43c3fd8acf053a) (w 0x25e431a890d0d6a 0x43c45988ab0042 0x216a00ec003003a 0xf7a010c85d00b2)) (q (w 0x91c421402393d6 0x24cc3808001063e 0x2f1c18384050dca 0x3fc46e87df095a) (w 0x4e43d440258202 0x12b428082c5060e 0x20ec4da829d036e 0xee48686b501fe)))) (q (q (q (w 0xcc17e833f099d 0xd443bd83f4809b 0x18ac5d8845305c6 0x1f9c0fa84050dd2) (w 0x38c15182a5091a 0x11dc24983bb01ca 0x245c25e8685042e 0x2f0401d804d0dca)) (q (w 0x1da438a86b501fe 0x158c4998701121a 0xc1a01dc0050006 0x39419a404f88e2) (w 0x3fc02786e50d0a 0x7401080250076 0xe94470403b800a 0x10e44898001063e))) (q (q (w 0x10142298379017a 0x124c1dd80e5091a 0x245c25e84770d0a 0x40423a804f0dca) (w 0x1c0448687690e2a 0x3fc01080251266 0xec0018005003a 0x9649e871e803b)) (q (w 0x27fc303859903a1 0x26741a5403b8aaa 0x62c177404f925a 0x562028c4cf131e) (w 0x4388825b0aaa 0x24cc29d8669112a 0x22cc1d587bf08c6 0x210c2b180e50dca))))))) (q (q (q (q (q (q (w 0x14e46e8bc1136e 0x1b4029818b0045 0xeac3df84630cd2 0x26dc07286e51166) (w 0x952011cbc11086 0x9b403b8209040a 0x1bc0d582ca80a7 0x1564db860d02a2)) (q (w 0x2254231806d009d 0x235402980550f46 0x3843df86e50046 0x19a41d5873d01ca) (w 0x2f04421889d136e 0x7445f880b1166 0xe2429140238042 0x1bf42e2815880ab))) (q (q (w 0x155419f89ff0642 0x17614e855680b3 0x20dc41e859d1065 0x133c2dd840500ba) (w 0x1ad4258874d00b2 0x4f4067853b121a 0x1664db89330c72 0x1dc5258a4d0f89)) (q (w 0x20e43f3883306a6 0x1b9444c8aab11b6 0x1c04486871500b2 0x24cc31c813d0036) (w 0xc0028bc1136e 0x14639d805080b3 0x256202ec06f08f9 0x5a02ac55500aa)))) (q (q (q (w 0x12f430c885906ee 0xf741ef80550766 0x1f9c02e879107f6 0x226455580df1072) (w 0x6c02c80510dca 0x1c5431c813d00da 0x243449989b70d6a 0x1400185631782)) (q (w 0x22ec0a788ae802f 0x8b202ac60f1006 0x154448888d1116 0x5c00280031782) (w 0x15600e80210046 0x374021805d04e9 0x22ec41f80110db6 0x4600d83c11006))) (q (q (w 0x35c3dc8463009d 0xbda021c83b0f3a 0x34c0218b0d0986 0xa441a6835f0022) (w 0x28c448686b50752 0x18e409e806d12f2 0x144db80cf1266 0x1540108023002e)) (q (w 0x4600e80031782 0x1b9455583a5107d 0x8c00b80050022 0x24cc31c801d0042) (w 0x225a008c0031782 0x22d440788c10396 0x27401e834a802f 0x118c0b08017125a))))) (q (q (q (q (w 0x1f8402e87c10f4a 0x37406b82010dca 0x2114046842b01e6 0x6c35a86391782) (w 0x243449989b700da 0x230440788b50cd2 0x8400e80230022 0x3c40bb85d48023)) (q (w 0x5e1248087084e 0x1b94026803710ad 0x214c41688d901ca 0x86002800310b6) (w 0x1efc23184270701 0x210c07280d70dca 0x10d41844023819e 0x10c447d8077149a))) (q (q (w 0x14840884037897a 0x20f412982df00e2 0xa8c152803713ce 0x85c1f184930776) (w 0x1743c88917097a 0x2aac06f88390fce 0x1c0438a804d0dca 0x18e409e801b00da)) (q (w 0x1ad401080231266 0x2f0400e89b7121a 0x8600180050022 0x206c299815f0701) (w 0x133c5018a0505be 0x179c5338401036e 0xde213803305fa 0x236c41c822d107d)))) (q (q (q (w 0x8401b86e51556 0x1ad400280110046 0x24cc31c80cf121a 0x740018bc1136e) (w 0x35c18686e48023 0x26dc008884501ca 0xc8a008c01d1782 0x299c5c58a0300d2)) (q (w 0x68c4f3401d884e 0x33c00e86e50376 0x1e44053892c803b 0x2d8a010c9e70c4a) (w 0x2f04011c84304f6 0x216c17388b3021e 0x1bd442740378022 0x1ad44fb8919007b))) (q (q (w 0x105c4274043921a 0xa94099404d8fd6 0x23440489190122 0x149c03b804d05ce) (w 0x26dc48686b50576 0x18e401b8043027a 0x442f58bc11266 0x35c0df87ac809b)) (q (w 0x33c1d4835f105a 0x2a402480e6809f 0x1ab404882a70fce 0x13c17388091232) (w 0x1b400d804d081a 0x18e402189b7027a 0x2f0448689330d6a 0xdc00885eb089e)))))) (q (q (q (q (q (w 0x4340c8821c8087 0x23645558ab306e6 0xc429884f105a 0x37c4a5404d800a) (w 0x20e44db86ad0122 0x202448c82a513ee 0x2f0402682e7011a 0x1ad431c86350576)) (q (w 0x1b94486893312f2 0x17ac00280370086 0xf400840378022 0x27dc08789448087) (w 0x9d41208836809f 0x5bc05480490036 0x1ab4048813d04f6 0x3dc0278257136e))) (q (q (w 0x10c17388090132 0xb744998639089e 0x442f5890d0d6a 0x13201bcbc1006e) (w 0x20da021c85b0576 0x10c0278aab0dea 0x18e431a80370dca 0x243449989790d6a)) (q (w 0x17ca01bc0111782 0x88a021c4db09b2 0x48c44d877f015a 0x20b43f585eb096a) (w 0xca4137884b019e 0xbf42f38307099e 0xdc23a80110006 0x3fc5e088d9000a)))) (q (q (q (w 0x2b45fb8258809b 0x2d8c44d863505ea 0x13437280e512f2 0x1fac42880050022) (w 0x20b4001885310b6 0x26dc026cbc111b2 0x13e5e0882d08f2 0x13c02ac41b0dc9)) (q (w 0x1365e0882d009a 0x179c07580e90025 0x133c42680ff075a 0xbf4079891904f6) (w 0x1ad41738b630066 0x4a43724013921a 0xb9c5b180990026 0xc0088bc1009a))) (q (q (w 0x114a027c005006e 0x2ec202819f06f2 0x1a142498139091a 0x24643f384bd122e) (w 0x1ad407f810b009e 0x24cc38086390e2a 0x1b9448687790086 0xb9c5b180990026)) (q (w 0x4401b8bc1009a 0x252a009c003000a 0x2444db82a30152 0x4c011827b0d5a) (w 0x2d8c0d787790086 0x1341738a29121a 0x4600280111782 0x2f04028897f105d))))) (q (q (q (q (w 0x211c432817514ae 0x4e00180050022 0x126456b871d1539 0x4c116886c8047) (w 0x219c00288350bd6 0xc008886910e2 0xde07280d48027 0x12b401d81fb0081)) (q (w 0x961878025178e 0x94018c03110e5 0x3fc080810b0f96 0x1c5442388670fde) (w 0x9fc4394025921a 0xc7c417801d007e 0x26dc09e800100ee 0x24cc38a8639004a))) (q (q (w 0x211c43387ef121a 0x14008802d0006 0x7600888610026 0x74008802b10d9) (w 0x189419687f0803b 0xe9c04380a7129e 0x782012c02d14d2 0x279c01289eb125a)) (q (w 0x1400e802d074e 0x7600980030022 0xc1c2028bb10dc9 0x1f2c01884ad178e) (w 0x1fbc07f81010216 0x1c54434884710ce 0x964998701121a 0x2fe2015c31f05f9)))) (q (q (q (w 0x401586e51556 0x133c0028013004a 0x4400e89330c72 0x5c17e40258006) (w 0x1b9401b80cc802f 0x4c0128861002e 0x7400184cf000a 0x4dc3be40058022)) (q (w 0x461bf84ef00ca 0xeec2b640138732 0x55400240178a86 0x38c13c8aec803b) (w 0x4c3be839b026e 0x28c449986e702e2 0xdfc277840f12f2 0x13bc3708bb10022))) (q (q (w 0x46499870106fe 0x160a009c3b501a1 0x99400083fb014a 0x125c0b384fd09fe) (w 0xd4420380130932 0x25b4123806d069a 0x20bc072802914e2 0x14ec0088bc51782)) (q (w 0x24cc4bc87690e02 0x219c432824f121a 0x21c416c800310d2 0x141bf84ef003a) (w 0x13bc4b680f88023 0x74001837f0bfe 0x12b458f4013800a 0x1d0c06389f107f6)))))))) (q (w 0x42d385a9010a 0x211c1d084e10bba 0x21c416c8869172e 0x2f04417837f09de) (w 0xd3400e8003000a 0x4b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,174),(1,136354945564858),(2,136352328269856),(3,33067857354168633469377840186987115144480955891746),(5,75264155630656302309892268),(6,13355924648405873598509),(7,33067857354168633469377841093755266830647962124320),(8,136354073149626),(9,136353267843258),(10,1382809556954843590091062292451449501923950624),(11,13577312603838975025229),(12,247603725516224686323537100806),(14,136352328269889),(15,113255536582688),(16,2620650656996872815352320560933963897328025616),(17,62567150603373978463764502),(18,7626953608758866437536586021101639),(19,12214755382),(23,13892722831),(25,986406528108871734),(26,344405803064018587364684239058294736863377),(28,114363102445713),(30,981886981737234464),(31,123615579906902096089448458),(34,14362787926),(35,113255536394262),(37,2332742053813708535521707353702426),(41,18777373877036475300431007980816818182),(42,963872578529919002),(43,9335174019114646044786),(45,15772475506),(49,2292159897099179113822144528908310),(51,2332724719933850299396277808660506),(53,16174686353),(57,1080983771161509920),(67,14698537099),(73,9187577556224219463794),(77,963883582437646368),(83,581898015011997952937150177394),(87,1288059732145324039),(90,616566683045909678281632178202),(99,138551351017505),(101,1139547609687883890),(106,12885426230),(109,7383693401798483610300884095459404),(119,5050914268422475807027588722065434),(124,442401),(125,120402362163232),(130,193521630543949),(140,131955221250102),(141,15503515783),(144,1121520566324584562),(149,942134),(150,51509958133631061579194132508990128138),(151,309519467896958272198691831840),(152,202317723639887),(163,1288079526508888075),(166,1751918947952836614),(174,1824007879146037254),(179,930968390707639553604031447112),(185,91819019944070),(188,124804368777350),(189,111234457600773039487164461),(190,138554908246131),(191,14905419600110310195234),(192,9298240006262598221958),(196,136905640968306),(204,1121523315976560841),(205,1121528812595175600),(212,1612345298024603689),(214,9335174021863693795442),(216,2028439050418674239997403782651926),(220,42041886290876859221802490538449584326),(221,581898014753648958112138977303),(228,1751932143837470730),(244,188022327394359),(247,1121528813870252205),(248,309519770349819128640803627040),(254,1450127),(271,1085496718383620314),(274,117659959230487),(276,856725236208682401443369926682),(291,188022327492663),(293,9335174030111171895410),(294,9335043395481851289746),(299,450647957179637375412354629649),(308,1135012671697158205),(310,247611886540355916106073128992),(324,1139543212648104124),(326,15503794342),(333,5050914268421664474547519075311648),(341,20771621605576233774097302412889178144),(346,35738154827808),(350,114859759342597481028821024),(351,41875732783973988881666786822137716850),(361,777502511240898437642916806682),(362,9335151500564605853842),(364,12886081569),(365,1712160),(396,539799892283066741510212100118),(397,129207784562827),(405,921139219441970303187357696050),(408,64475265903537215234865257122017591328),(409,1441187618644951072),(411,981847946524098582),(414,13355924648407215857675),(419,21925134060230659347520827065118335169569981939718),(429,1085496717511106767),(433,4612194975767178207264),(434,8634112156672665083962),(440,292766964819116057),(447,1761313),(451,19109802622441666067871925993744891930),(454,136901681160278),(456,16174932113),(462,72543592795026647973068855),(469,409860005374984217),(471,1058466322848489614),(485,30226503153601753920045079),(511,8486484108109022879766),(517,9187564043225038971025),(522,12470404365078758055954),(533,708177872841491424612241301536),(534,120410684416114),(549,72542633289618535737647137),(556,39881586432819927529369380045145423904),(558,1135039612953878740),(567,6715263409010675810327),(578,9335174026812368273522),(600,14832845015),(605,66528239034471),(607,193520221159456),(608,23622975520),(614,129208120270962),(615,15705358563),(616,15436898419),(617,15705333875),(631,14362001441),(633,1139547609016713330),(637,626472923849592661209804882034),(663,7896026202248860622902),(664,58830449360938),(698,68725584298016),(717,950361788171845811),(719,1139547610090717298),(735,139104933027954),(736,136905641074802),(737,4612199478817049763854),(759,1630431714076123171),(762,981884784526180375),(774,432),(775,7583948832),(794,3449143),(795,3481969),(796,3514655),(797,3547451),(807,563012080190840849),(819,139102986346675),(820,50031738748942),(855,1080966170586767418),(859,616566985867709920896671506464),(863,3547457),(882,14362820694),(890,8389353504),(894,927841588460568591),(896,3514711),(898,3383643),(900,916146359274931756155043266610),(919,1121528813870399654),(925,16980517099),(926,3416427),(936,9335043403177761505394),(940,3449203),(947,1441187618846343197),(958,56630687948822),(959,2147663886),(986,1085494517279613073),(1038,753696),(1041,1139543212648366256),(1043,1017933926604423282),(1100,981902378725490711),(1102,3408064),(1118,1139547610761887858),(1138,1736913),(1140,9298280541963685626063),(1152,15772377295),(1158,413),(1160,71032878391039350506381512),(1163,655392),(1171,1058466873409683663),(1175,3547423),(1177,428),(1180,10551947485561072607287),(1196,1139543212648366288),(1197,1135026966689980494),(1203,1080983769819512859),(1204,517946396431958042),(1206,5839044663),(1212,420),(1214,1135009366786129952),(1222,9187527987483609186358),(1224,3416445),(1225,1139547610090455154),(1239,132505379938449),(1240,132505111175335),(1258,113812741693455),(1259,120410684850290),(1264,990912325082046578),(1268,1080977172481056822),(1272,1058466322848465038),(1274,71032952232058840738758770),(1275,981886985562406939),(1287,11585073225236054728730),(1302,1139547610493157490),(1304,3449191),(1306,544751652661659300328564228240),(1309,1810632),(1323,50031738748950),(1325,117661570228358),(1328,1585317101915709472),(1329,35737886392352),(1341,43982612807694),(1346,1080977172749303840),(1348,139104597278893),(1356,1121528813870252208),(1397,1044962121035858055),(1408,1040455772629491847),(1423,1139544862251368668),(1429,1121530463808970936),(1444,792729751214448679),(1449,9298280541963685781712),(1451,117112015798416),(1479,9335137998015014060238),(1483,12886179873),(1489,12886147105),(1494,927825093705998360),(1504,183),(1515,9187564043226314358990),(1522,1135044009724444696),(1527,193),(1529,2039961),(1534,187),(1537,1080983771161509969),(1539,121510733349021),(1547,2040023),(1555,238046415077390),(1558,1135039612953878729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x21aa014c3fb0071 0x59c4938105002e 0x12ec0638437095a 0xa4436844b09fe) (w 0xd441238405004a 0x1da43808635069a 0x25e44b687150e96 0x21a45cb890d1266)) (q (w 0xdfc277887105b2 0x4c5e0882f0022 0xe00e8003000a 0xad416f838b0511) (w 0x164ac88230402 0x2fcc0be82731469 0xb7c1348b2b043e 0x80453182b50526))) (q (q (w 0x1416d81ef1532 0x2a62002c0030a26 0x11844d7401180d6 0xb6c00840138006) (w 0x8aa002c003000a 0x7bc54c89b103f2 0x134c39782db002f 0x4400ec003000a)) (q (w 0x745eb80130006 0x16001800509a6 0x6f41468a3b0ea1 0x28b40f78a99002e) (w 0x2d5c47240138a26 0x16c5a940178026 0x117200ec003002e 0x16c00b801d16ae)))) (q (q (q (w 0xa00ec003000a 0x296a008c01d0022 0x6e400582d50012 0x144c2f48a8909e6) (w 0xa4c1008a628013 0x2c5e082be8017 0x111421f85e90012 0x444d785c108c2)) (q (w 0x144c002805b003a 0x22ec03340058006 0x300c4b388911006 0x241d58bac8013) (w 0x2f040138a851806 0x26002800308d2 0x1b9419b80e50255 0x24343a540098012))) (q (q (w 0x2448b400b8262 0x4610483328013 0x3ba00ec6af1095 0xdc43d94025816a) (w 0x12c4065846905be 0x43c01283e900aa 0x245c4f48c03003a 0x1bd446b40259782)) (q (w 0x256c1b1402987d2 0x740148891112e 0xa64008401d9806 0x5fc0bd83308023) (w 0xaf40ae814d0e6e 0x1e405740298212 0xa402d82288057 0x26440a380110056))))) (q (q (q (q (w 0x1afc49787050c6e 0x1c8438a871b0e2e 0x215c4168499097e 0x21443f5885d1096) (w 0x1bd4422402989ba 0x295c06b8be48057 0x394031402d8aea 0x203c460802d0dca)) (q (w 0x15d446b88970aea 0x742ec80290056 0xaac456401d804a 0x1fec00185d900b6) (w 0x22d442788af1152 0x140048025003a 0x1d02002cbc10006 0x14ac06d81dd0392))) (q (q (w 0x14c439e8a61028e 0xe6444e87150c72 0xd9442a890d1266 0x1c02540099096) (w 0x28c439e800f0352 0x223c4bc889d098a 0x1764446888b0fea 0x131400a40078006)) (q (w 0x564be884e801f 0xb4c14082011691 0x411b838704da 0x211444b88c1101e) (w 0x19a4087806d0dea 0x183431d89790c6a 0x20dc0f888b4803b 0x2e3c00a801d1152)))) (q (q (q (w 0xe7200ac4d10a4e 0x183c001883f0536 0x12400c401d802a 0x25a406e82e105c6) (w 0x1fd44198011141e 0x6c00e888b1122 0x1ad452b8669021e 0x54306863b121a)) (q (w 0x1400a8a8500e6 0x305c04d40159782 0x155445e4019905a 0x1bd440e88450926) (w 0x22641ff401d9272 0x24cc31c801d004b 0x1eca00ecc170dca 0x295c1d580e5071a))) (q (q (w 0x6400e88891066 0x540018bc1000a 0x295c0728118802b 0x1cc5428c170dca) (w 0x565e08003002a 0x158c427803d0011 0xcac26a83ca8013 0x283c01f82e10eca)) (q (w 0x9c0a385ef046e 0x43c52b86f5000e 0x1d6449986390bb2 0x1cf4306863b12f2) (w 0x242b18003113a 0x37418c87b6800f 0x20dc227841508d2 0x1b94208812c8033)))))) (q (q (q (q (q (w 0xfc21b86f70032 0xcf400687090b2e 0x22b41368237098a 0x1fec4548889106e) (w 0x18d400480071156 0x227439e89790eb2 0x2c02940078006 0x17bc50782e3068e)) (q (w 0x43c306863b004e 0x263348a570036 0x223c008800f141d 0x222c44887f51066) (w 0x43c37a8009111a 0x18ec48686b50bb2 0x1c54280730c1a 0x14001889d0e7a))) (q (q (w 0x7a2003c0151782 0x1c0460b86e506a6 0x214c425882d1266 0x230440783ca8013) (w 0x295c37a8845112e 0x2426784b109f6 0x18e40d6842a8013 0x2437286f51266)) (q (w 0x943724009899e 0x1c0048889182e 0x2f040028003002a 0x1e60b8002800b) (w 0x9c07280470dc9 0x265e080070dca 0x5c01a87b513ad 0xafa005c3210496)))) (q (q (q (w 0x144c10d87b513ea 0x11bc37e877e801b 0x2c00680fb1066 0x240028bc10642) (w 0x2e00386e50006 0x15c3e382930ecd 0x3ec08c400d895a 0x1400386e50016)) (q (w 0x10b412640079782 0x20b4006859f1326 0x4bc422400b8066 0x1b9441c84750016) (w 0x133c48686b50066 0x1b941a9877d0376 0x2e41d88330066 0x363bf89d5122d))) (q (q (w 0x43c39085f5184d 0xdd2007ca7b0982 0xebc4f8834b014e 0x264c2cd859e8023) (w 0x5e5808000802b 0xa000c40b0001 0xd34006401997de 0x305c02280e512da)) (q (w 0x112006c01904ee 0x9dc0068c17003e 0x2fcc5d1400d8032 0x645f7800d0037) (w 0x645f7801a801b 0x7f41a4819a8037 0x761ad80111222 0x7e2e1806d0045))))) (q (q (q (q (w 0x24a011c4990d6d 0x4841a540258312 0x66400b831b0302 0x1a00bc485099a) (w 0x124c58f400797de 0x199c60b80568053 0x564c9801504ce 0x2baa015c82711d1)) (q (w 0x5cc397402d8236 0x30b460389e102f2 0xb6289802d010e 0x211441b849906c5) (w 0x2fbc417882d107e 0x340134031801a 0x14ba01bcbc1006b 0x305c008883717e6))) (q (q (w 0xdc00a84cf105a 0x3a008c019001a 0x1e441f98bf31202 0x133c008806d005e) (w 0x20b400c8037002a 0x82007c00d107e 0xc43278033074e 0x20b45f7882f006e)) (q (w 0x340078845107e 0xdc00c85d908b2 0x345f7800f108a 0xbc32787908023) (w 0x20fc00788450022 0x345f7882f105a 0xa440e400f9782 0x3c01b80170b7e)))) (q (q (q (w 0x116442240118032 0x5c5f785d90022 0x3400c800f006e 0x3e00680f91782) (w 0x20dc5f98225003d 0x20bc01a8c17003a 0xc39d8845105a 0x46006800f17de)) (q (w 0x9c26681990049 0x2fbc0018011001a 0x3fc01589f68023 0xd400a884504ae) (w 0x3c00183910f22 0x20f44168bef105e 0x56008800d099e 0xa4c3d582250361))) (q (q (w 0x4c5168bf307c6 0x20e43f3882d105e 0x13742b1898d006a 0x340018c170002) (w 0x600a800f17de 0x20dc252802d0f8d 0x442280230d6e 0x44416882f001e)) (q (w 0x340018035002a 0x3407c8bc117de 0x345f780d48003 0x14004800a8007) (w 0x40068bef1782 0x1a002c0190006 0x6c00280030002 0x17fa))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h23 h48 h55 h59 h61 h95 h97 h102 h108 h112 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4007,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1182,(R (R Z2059 u102 102) u112 112),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z332,Z4095,Z332,Z332⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3517⟩,⟨(R u15 Z621 15),Z1535,Z2653,Z3722⟩,⟨(R u82 Z902 82),(R u34 Z1815 34),(R (R Z2909 u119 119) u128 128),Z3881⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4028 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1224,Z2096,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,Z1404,(R u48 Z2343 48),Z3578⟩,⟨(R Z665 u79 79),(R u95 (R Z1600 u79 79) 95),Z2692,Z3764⟩,⟨Z964,Z1874,(R (R Z2960 u123 123) u125 125),Z3915⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4047,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1260,(R u98 Z2148 98),Z3372⟩,⟨⟨Z455,Z4151,Z455,Z455⟩,Z1447,(R u48 (R (R Z2460 u44 44) u47 47) 48),Z3620⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1719 34),Z2755,Z3810⟩,⟨(R u82 Z1009 82),Z1958,Z2994,Z3939⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4067,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1305 18),(R u108 Z2252 108),Z3462⟩,⟨(R u15 Z529 15),Z1501,Z2604,Z3680⟩,⟨Z814,Z1778,(R (R Z2805 u102 102) u114 114),Z3847⟩,⟨(R u18 Z1088 18),(R (R Z2010 u111 111) u119 119),(R (R Z3094 u44 44) u59 59),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1200,Z2067,(R Z3228 u125 125)⟩,⟨⟨Z345,Z4104,Z345,Z345⟩,(R u95 Z1368 95),(R (R Z2323 u111 111) u125 125),Z3546⟩,⟨(R u15 Z631 15),Z1540,Z2664,Z3739⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z2920,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4032 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1228,Z2103,Z3321⟩,⟨⟨(R u1 Z420 1),Z4125,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1415,Z2361,Z3591⟩,⟨Z718,Z1623,Z2719,Z3774⟩,⟨(R u18 Z972 18),Z1893,Z2966,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4051,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1277,(R u108 (R u98 Z2158 98) 108),Z3399⟩,⟨⟨Z489,Z4157,Z489,Z489⟩,Z1464,Z2512,Z3637⟩,⟨(R u15 Z780 15),(R u98 Z1736 98),Z2762,Z3823⟩,⟨(R Z1044 u23 23),Z1971,Z3001,Z3945⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z4073,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,(R u82 Z1319 82),(R u108 Z2259 108),Z3467⟩,⟨Z542,Z1506,(R (R Z2620 u55 55) u59 59),Z3689⟩,⟨(R (R Z828 u79 79) u112 112),Z1789,Z2875,Z3858⟩,⟨(R u82 Z1109 82),(R u48 Z2019 48),(R (R Z3119 u123 123) u128 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4017 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1212,Z2080,(R u63 Z3266 63)⟩,⟨⟨Z383,Z4110,Z383,Z383⟩,(R Z1391 u123 123),(R (R Z2328 u111 111) u125 125),Z3559⟩,⟨Z637,Z1546,Z2673,Z3749⟩,⟨Z937,(R u108 (R u98 Z1840 98) 108),(R (R Z2933 u59 59) u61 61),Z3901⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1241,(R Z2114 u97 97),Z3327⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1432,(R (R Z2376 u102 102) u112 112),Z3602⟩,⟨Z722,(R Z1630 u31 31),(R (R Z2726 u55 55) u61 61),Z3791⟩,⟨(R u18 Z982 18),(R (R Z1901 u97 97) u102 102),Z2972,Z3926⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4057,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1286,Z2185,Z3432⟩,⟨⟨(R u15 Z513 15),Z4161,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2538 u97 97) u114 114),Z3644⟩,⟨(R u15 Z785 15),Z1754,Z2778,Z3830⟩,⟨Z1070,(R (R Z1984 u47 47) u55 55),(R Z3013 u114 114),Z3950⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4077,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u82 Z1332 82),(R (R u108 Z2271 108) u112 112),Z3493⟩,⟨Z558,Z1513,(R (R Z2641 u119 119) u123 123),Z3697⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1794 u97 97),(R Z2883 u55 55),Z3863⟩,⟨(R u82 Z1119 82),(R u48 Z2029 48),(R Z3198 u61 61),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4022 u23 23),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1217,Z2089,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z402,Z4114,Z402,Z402⟩,Z1399,(R u48 Z2332 48),Z3572⟩,⟨Z653,(R u127 (R u95 Z1588 95) 127),Z2681,Z3760⟩,⟨Z952,Z1866,Z2946,Z3907⟩⟩,⟨⟨⟨Z172,Z4042,Z172,Z172⟩,Z1251,(R u34 Z2134 34),Z3337⟩,⟨⟨(R u65 Z447 65),Z4143,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1438,(R u48 (R (R Z2456 u44 44) u47 47) 48),Z3616⟩,⟨(R u15 Z735 15),(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z3800⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),Z2989,Z3934⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4062,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1293 18),(R (R Z2196 u47 47) u59 59),Z3445⟩,⟨⟨(R u15 Z519 15),Z4165,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u95 Z1484 95),(R u34 (R u18 Z2560 18) 34),Z3661⟩,⟨(R u48 Z793 48),Z1768,Z2788,Z3837⟩,⟨(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),Z3071,Z3956⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4083,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1343,Z2283,Z3500⟩,⟨(R Z588 u44 44),Z1521,(R (R Z2645 u119 119) u123 123),Z3716⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1800 34),Z2901,Z3873⟩,⟨(R u95 Z1160 95),Z2044,Z3220,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4009,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1196,(R (R Z2063 u102 102) u112 112),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z333,Z4097,Z333,Z333⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3521⟩,⟨(R u15 Z622 15),Z1536,Z2654,Z3724⟩,⟨(R u82 Z903 82),(R Z1824 u44 44),(R (R Z2910 u119 119) u128 128),Z3882⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4029 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1225,Z2097,Z3317⟩,⟨⟨(R u1 Z411 1),Z4121,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1407,(R u48 Z2344 48),Z3579⟩,⟨Z671,Z1606,(R Z2697 u114 114),Z3765⟩,⟨Z967,Z1875,(R (R Z2961 u123 123) u125 125),Z3916⟩⟩,⟨⟨⟨Z194,Z4048,Z194,Z194⟩,Z1268,(R u98 Z2151 98),Z3384⟩,⟨⟨Z469,Z4154,Z469,Z469⟩,Z1452,Z2488,Z3632⟩,⟨Z777,(R u34 Z1720 34),Z2756,Z3813⟩,⟨Z1023,Z1959,Z2995,Z3941⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4068,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1306 18),(R u108 Z2253 108),Z3463⟩,⟨(R u15 Z530 15),Z1502,(R (R Z2615 u55 55) u59 59),Z3683⟩,⟨Z815,Z1779,Z2859,Z3848⟩,⟨(R u18 Z1089 18),Z2011,(R (R Z3096 u44 44) u59 59),(R Z3981 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1202,Z2070,(R Z3229 u128 128)⟩,⟨⟨Z353,Z4106,Z353,Z353⟩,(R u95 Z1372 95),(R Z2324 u111 111),Z3547⟩,⟨(R u15 Z632 15),Z1541,Z2665,Z3745⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u108 (R u98 Z1836 98) 108),Z2921,Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4033 u23 23),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1229,Z2106,Z3323⟩,⟨⟨(R u1 Z421 1),Z4127,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1424,Z2362,Z3595⟩,⟨Z719,(R Z1627 u31 31),(R (R Z2721 u55 55) u61 61),Z3784⟩,⟨(R u18 Z973 18),Z1894,Z2968,Z3923⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4053,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1280,(R u98 Z2160 98),Z3412⟩,⟨⟨Z497,Z4158,Z497,Z497⟩,(R Z1468 u31 31),Z2513,Z3639⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z2767,Z3826⟩,⟨(R Z1046 u23 23),(R (R Z1979 u47 47) u55 55),Z3003,Z3946⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4074,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,(R u82 Z1322 82),(R u108 Z2265 108),Z3488⟩,⟨Z547,Z1507,Z2623,Z3690⟩,⟨(R u18 (R u1 Z833 1) 18),Z1790,Z2878,Z3859⟩,⟨(R u82 Z1113 82),(R u48 Z2020 48),Z3177,Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4018 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1214,Z2083,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z386,Z4111,Z386,Z386⟩,Z1394,Z2329,Z3560⟩,⟨Z643,Z1547,Z2678,Z3756⟩,⟨(R Z938 u23 23),Z1852,(R (R Z2934 u59 59) u61 61),Z3902⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1242,Z2117,Z3328⟩,⟨⟨(R u65 Z440 65),Z4131,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1433,(R (R Z2377 u102 102) u112 112),Z3613⟩,⟨Z723,(R Z1631 u31 31),Z2732,Z3793⟩,⟨(R u18 Z983 18),(R (R Z1903 u97 97) u102 102),Z2977,Z3928⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4059,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1287,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3434⟩,⟨⟨Z516,Z4162,Z516,Z516⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3649⟩,⟨(R u48 (R u15 Z786 15) 48),Z1763,Z2779,Z3831⟩,⟨Z1071,Z1985,(R Z3015 u114 114),Z3951⟩⟩,⟨⟨⟨Z307,Z4078,Z307,Z307⟩,(R u82 Z1334 82),(R (R u108 Z2275 108) u112 112),Z3495⟩,⟨(R Z559 u79 79),Z1514,(R (R Z2642 u119 119) u123 123),Z3703⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1795 u97 97),(R Z2884 u55 55),Z3864⟩,⟨(R u82 Z1120 82),(R u48 Z2031 48),(R Z3199 u61 61),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4023 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1218,Z2091,(R u63 Z3271 63)⟩,⟨⟨Z403,Z4116,Z403,Z403⟩,Z1400,(R u48 Z2333 48),Z3574⟩,⟨Z654,(R u127 (R u95 Z1592 95) 127),Z2682,Z3761⟩,⟨Z961,Z1867,Z2947,Z3908⟩⟩,⟨⟨⟨Z184,Z4044,Z184,Z184⟩,Z1254,(R u34 Z2135 34),Z3339⟩,⟨⟨(R u65 Z449 65),Z4145,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1439,(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3617⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z3801⟩,⟨(R u82 Z1000 82),(R u34 Z1916 34),Z2990,Z3936⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4063,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1297 18),(R u108 Z2198 108),Z3456⟩,⟨⟨Z522,Z4166,Z522,Z522⟩,(R u95 Z1485 95),(R u34 (R u18 Z2561 18) 34),Z3663⟩,⟨(R u48 Z795 48),Z1769,Z2794,Z3840⟩,⟨(R u18 Z1082 18),(R Z2006 u111 111),Z3086,Z3957⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4087,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1344,Z2285,Z3503⟩,⟨(R Z590 u44 44),Z1525,(R (R Z2646 u119 119) u123 123),Z3718⟩,⟨(R u18 Z890 18),(R u34 Z1802 34),Z2904,Z3874⟩,⟨Z1161,Z2047,Z3221,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4010,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1197,Z2064,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z336,Z4099,Z336,Z336⟩,(R (R Z1366 u31 31) u59 59),Z2307,Z3524⟩,⟨Z628,Z1538,Z2655,Z3733⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),(R Z2911 u128 128),Z3883⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4030 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1226,Z2100,Z3318⟩,⟨⟨(R u1 Z414 1),Z4122,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1412,(R u48 Z2345 48),Z3582⟩,⟨Z690,Z1617,(R Z2699 u114 114),Z3769⟩,⟨Z970,Z1877,(R (R Z2964 u123 123) u125 125),Z3917⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4049,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1271,(R u108 (R u98 Z2154 98) 108),Z3385⟩,⟨⟨(R Z484 u2 2),Z4155,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1453,Z2499,Z3633⟩,⟨(R u15 Z778 15),(R u34 Z1723 34),Z2757,Z3816⟩,⟨Z1032,Z1962,Z2997,(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z275,Z4069,Z275,Z275⟩,Z1311,(R u108 Z2257 108),Z3464⟩,⟨(R u15 Z531 15),Z1503,(R (R Z2616 u55 55) u59 59),Z3684⟩,⟨Z817,Z1780,Z2871,Z3849⟩,⟨(R u18 Z1094 18),(R u48 Z2013 48),(R u108 Z3111 108),(R Z3982 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4014,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1203 u23 23),Z2076,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z377,Z4108,Z377,Z377⟩,(R u95 Z1378 95),(R (R Z2325 u111 111) u125 125),Z3551⟩,⟨(R u15 Z633 15),Z1542,Z2670,Z3746⟩,⟨Z917,(R u98 Z1837 98),Z2922,Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,Z2109,Z3324⟩,⟨⟨(R u1 Z423 1),Z4128,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1429,Z2365,Z3596⟩,⟨Z720,(R Z1628 u31 31),(R (R Z2722 u55 55) u61 61),Z3787⟩,⟨(R u18 Z974 18),Z1898,Z2969,Z3924⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4054,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1282,(R u98 Z2163 98),Z3417⟩,⟨⟨Z498,Z4159,Z498,Z498⟩,(R (R Z1469 u31 31) u61 61),Z2525,Z3641⟩,⟨(R u15 Z783 15),Z1746,Z2768,Z3828⟩,⟨Z1053,(R (R Z1982 u47 47) u55 55),Z3004,Z3947⟩⟩,⟨⟨⟨Z300,Z4075,Z300,Z300⟩,(R u82 Z1323 82),(R u108 Z2269 108),Z3489⟩,⟨Z548,Z1509,Z2630,Z3691⟩,⟨(R u18 (R u1 Z836 1) 18),Z1791,(R Z2880 u55 55),Z3860⟩,⟨(R u82 Z1114 82),(R u48 Z2025 48),Z3194,Z3986⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4019 u23 23),Z88,Z88⟩,Z1215,Z2086,(R u63 Z3268 63)⟩,⟨⟨Z388,Z4112,Z388,Z388⟩,Z1395,(R u48 Z2330 48),Z3561⟩,⟨Z650,(R u127 (R u95 Z1583 95) 127),Z2679,Z3758⟩,⟨(R Z940 u23 23),Z1854,(R (R Z2935 u59 59) u61 61),Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1247,(R u34 Z2122 34),Z3333⟩,⟨⟨(R u65 Z443 65),Z4132,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1436,(R (R Z2381 u102 102) u112 112),Z3614⟩,⟨(R u15 Z725 15),(R Z1658 u128 128),Z2736,Z3794⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),Z2978,Z3929⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4060,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1288,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3437⟩,⟨⟨(R u15 Z517 15),Z4163,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u95 Z1474 95),(R u34 (R u18 Z2551 18) 34),Z3651⟩,⟨(R u48 (R u15 Z787 15) 48),Z1764,Z2781,Z3833⟩,⟨Z1074,Z1988,(R Z3016 u114 114),Z3953⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4079,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1337,Z2276,Z3496⟩,⟨(R Z564 u79 79),Z1515,(R Z2643 u119 119),Z3704⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1796 u97 97),Z2897,Z3866⟩,⟨(R u82 Z1121 82),Z2034,(R Z3200 u61 61),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4024 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1222,Z2093,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z404,Z4118,Z404,Z404⟩,Z1401,(R u48 Z2341 48),Z3575⟩,⟨Z663,(R u127 (R u95 Z1594 95) 127),Z2690,Z3762⟩,⟨Z962,Z1868,Z2948,Z3912⟩⟩,⟨⟨⟨Z185,Z4045,Z185,Z185⟩,Z1256,(R u34 Z2137 34),Z3341⟩,⟨⟨(R u65 Z450 65),Z4147,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1440,(R u48 (R (R Z2458 u44 44) u47 47) 48),Z3618⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z3803⟩,⟨(R u82 Z1007 82),(R u34 Z1917 34),Z2991,Z3937⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4064,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1299 18),(R u108 Z2205 108),Z3458⟩,⟨⟨(R u15 Z524 15),Z4167,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u95 Z1487 95),Z2594,Z3665⟩,⟨(R u48 Z796 48),Z1770,(R (R Z2802 u102 102) u114 114),Z3841⟩,⟨(R u18 Z1083 18),(R (R Z2008 u111 111) u119 119),(R (R Z3092 u44 44) u59 59),Z3958⟩⟩,⟨⟨⟨Z329,Z4091,Z329,Z329⟩,Z1349,(R (R Z2297 u47 47) u61 61),Z3505⟩,⟨Z612,Z1530,Z2647,Z3719⟩,⟨(R u18 Z891 18),(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128),Z3875⟩,⟨(R u95 Z1163 95),Z2056,Z3222,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4011,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1199,Z2065,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z342,Z4101,Z342,Z342⟩,(R (R Z1367 u31 31) u59 59),Z2320,Z3525⟩,⟨(R u15 Z630 15),Z1539,Z2656,Z3735⟩,⟨(R u82 Z907 82),(R u108 (R u98 Z1827 98) 108),Z2912,Z3884⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4031 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1227,Z2102,Z3319⟩,⟨⟨(R u1 Z417 1),Z4123,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1413,Z2354,Z3589⟩,⟨Z695,Z1618,Z2700,Z3773⟩,⟨(R u18 Z971 18),Z1892,Z2965,Z3918⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4050,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1274,(R u108 (R u98 Z2157 98) 108),Z3395⟩,⟨⟨Z486,Z4156,Z486,Z486⟩,Z1455,Z2511,Z3635⟩,⟨(R u15 Z779 15),(R u34 (R Z1729 u2 2) 34),Z2761,Z3817⟩,⟨Z1043,Z1965,Z2998,Z3944⟩⟩,⟨⟨⟨Z287,Z4071,Z287,Z287⟩,(R u82 Z1316 82),(R u108 Z2258 108),Z3465⟩,⟨Z536,Z1504,(R (R Z2619 u55 55) u59 59),Z3686⟩,⟨Z820,Z1781,Z2872,Z3854⟩,⟨(R u82 Z1107 82),(R u48 Z2016 48),Z3112,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4015,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1205 u23 23),Z2077,(R u63 Z3265 63)⟩,⟨⟨Z378,Z4109,Z378,Z378⟩,(R u95 Z1384 95),(R (R Z2326 u111 111) u125 125),Z3553⟩,⟨(R u15 Z634 15),Z1545,Z2671,Z3747⟩,⟨Z926,(R u108 (R u98 Z1839 98) 108),Z2932,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4035,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1236,(R Z2112 u97 97),Z3325⟩,⟨⟨(R u1 Z424 1),Z4129,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1430,Z2374,Z3601⟩,⟨Z721,(R Z1629 u31 31),(R (R Z2724 u55 55) u61 61),Z3789⟩,⟨(R u18 Z981 18),(R (R Z1900 u97 97) u102 102),Z2971,Z3925⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4055,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1283,Z2170,Z3424⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2537 u97 97) u114 114),Z3642⟩,⟨(R u48 (R u15 Z784 15) 48),Z1751,Z2776,Z3829⟩,⟨Z1065,(R (R Z1983 u47 47) u55 55),Z3010,Z3949⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4076,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u82 Z1325 82),(R (R u108 Z2270 108) u112 112),Z3491⟩,⟨Z554,Z1510,Z2636,Z3692⟩,⟨(R u18 (R u1 Z838 1) 18),Z1792,(R Z2881 u55 55),Z3861⟩,⟨(R u82 Z1115 82),(R u48 Z2028 48),Z3196,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4020 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1216,Z2088,(R u63 Z3269 63)⟩,⟨⟨Z401,Z4113,Z401,Z401⟩,Z1398,(R u48 Z2331 48),Z3564⟩,⟨Z651,(R u127 (R u95 Z1586 95) 127),Z2680,Z3759⟩,⟨Z950,Z1855,(R (R Z2938 u59 59) u61 61),Z3904⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4040,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1248,(R u34 Z2125 34),Z3335⟩,⟨⟨(R u65 Z446 65),Z4141,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1437,(R u48 Z2450 48),Z3615⟩,⟨(R u15 Z729 15),(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z3799⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z2981,Z3930⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4061,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1290 18),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3439⟩,⟨⟨(R u15 Z518 15),Z4164,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u95 Z1476 95),(R u34 (R u18 Z2557 18) 34),Z3654⟩,⟨Z791,Z1766,Z2783,Z3835⟩,⟨(R u18 Z1077 18),Z1991,(R Z3017 u114 114),Z3955⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4081,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1341,Z2281,Z3498⟩,⟨Z565,Z1516,(R Z2644 u123 123),Z3706⟩,⟨(R u82 (R u65 Z864 65) 82),Z1799,Z2898,Z3868⟩,⟨(R u95 Z1157 95),Z2043,(R Z3201 u61 61),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4026 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1223,Z2094,(R u63 Z3273 63)⟩,⟨⟨Z405,Z4119,Z405,Z405⟩,Z1403,(R u48 Z2342 48),Z3577⟩,⟨Z664,(R u127 (R u95 Z1597 95) 127),Z2691,Z3763⟩,⟨Z963,Z1872,(R (R Z2959 u123 123) u125 125),Z3914⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4046,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1259,(R u108 (R u98 Z2145 98) 108),Z3359⟩,⟨⟨(R u65 Z452 65),Z4149,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1441,(R u48 (R Z2459 u47 47) 48),Z3619⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u34 Z1714 34),Z2753,Z3806⟩,⟨(R u82 Z1008 82),(R u34 Z1922 34),Z2992,Z3938⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4065,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3460⟩,⟨(R u15 Z525 15),Z1500,Z2597,Z3670⟩,⟨(R u48 Z797 48),Z1777,(R (R Z2804 u102 102) u114 114),Z3842⟩,⟨(R u18 Z1087 18),(R (R Z2009 u111 111) u119 119),(R Z3093 u59 59),Z3959⟩⟩,⟨⟨⟨Z330,Z4093,Z330,Z330⟩,(R Z1362 u31 31),(R (R Z2299 u47 47) u61 61),Z3506⟩,⟨Z618,Z1533,Z2652,Z3721⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1812 34),(R (R Z2907 u119 119) u128 128),Z3880⟩,⟨(R Z1178 u119 119),(R (R Z2058 u102 102) u112 112),Z3223,Z4005⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
