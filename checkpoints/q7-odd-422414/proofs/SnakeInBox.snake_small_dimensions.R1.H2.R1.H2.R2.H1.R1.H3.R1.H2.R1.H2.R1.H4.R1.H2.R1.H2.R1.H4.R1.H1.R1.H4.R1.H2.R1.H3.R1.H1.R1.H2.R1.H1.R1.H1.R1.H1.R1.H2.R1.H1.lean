import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12215148598) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 7315628109) (lf 68727597867061)) (node (node (lf 113810124972175) (lf 16107700288) (lf 113810124972175) (lf 113810124972175)) (lf 106114751733905) (lf 133055538421906) (lf 3227941)) (node (lf 828750302635262088) (lf 101717107875993) (lf 6510338127) (lf 3424599)) (node (lf 35736342732825) (lf 680003) (lf 1080992019110232232) (lf 83572547584016))) (node (node (node (lf 13355786375) (lf 16643981347) (lf 13355786375) (lf 13355786375)) (lf 129205167038635) (lf 12322848423038629232654) (lf 16712106216)) (node (node (lf 7674638256168252833928) (lf 14630559834) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133602810945683) (lf 5570617367) (lf 3309875)) (node (lf 87421711769739) (lf 1414163272303001626) (lf 106390194929471083827036192) (lf 3514795)) (node (lf 106113677893777) (lf 127007486189767) (lf 129758144512170) (lf 11678187544))) (node (node (node (lf 2885902347) (lf 16644423800) (lf 2885902347) (lf 2885902347)) (lf 7315234829) (lf 132505178595533) (lf 8658034785)) (node (node (lf 99516071190675) (lf 16241279077) (lf 99516071190675) (lf 99516071190675)) (lf 12685090997) (lf 66526963769369) (lf 3408193)) (node (lf 85837127663781805736280076) (lf 68723839311925) (lf 827491) (lf 3285391)) (node (lf 1859747) (lf 15638012103) (lf 130307833036972) (lf 100066027552796))) (node (node (node (lf 112711552966797) (lf 113262180548666) (lf 112711552966797) (lf 112711552966797)) (lf 11745419407) (lf 8855446076609772716176) (lf 3383707)) (node (lf 3691175943) (lf 828762948696850582) (lf 53332555817037) (lf 3244363)) (node (lf 10551960966121102950414) (lf 1499295) (lf 1044962122311188646) (lf 3506553)) (node (lf 127005875314855) (lf 129207314784459) (lf 1666395641519816754) (lf 102265185058846)))) (node (node (node (node (lf 1204363) (lf 12886237248) (lf 1204363) (lf 1204363)) (lf 11879653513) (lf 13758980237) (lf 136905641320661)) (node (node (lf 96217938911367) (lf 14630469699) (lf 96217938911367) (lf 96217938911367)) (lf 1466419) (lf 7852433491) (lf 3162407)) (node (lf 32437539397651) (lf 136901614280857) (lf 6376087583) (lf 3359067)) (node (lf 35736342700049) (lf 1745097) (lf 59930565173323) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 12215238710) (lf 11208417415) (lf 11208417415)) (lf 129205167022219) (lf 114363102445710) (lf 68727329366109)) (node (node (lf 3422773267) (lf 133055537627226) (lf 3422773267) (lf 3422773267)) (lf 6863008549520194945170) (lf 1540282755110715414) (lf 3424567)) (node (lf 102814874558603) (lf 12550824107) (lf 15101198496) (lf 3342691)) (node (lf 123705863905425) (lf 113263121064070) (lf 1941613) (lf 113259898847256))) (node (node (node (lf 10403029131) (lf 12214362166) (lf 10403029131) (lf 10403029131)) (lf 15906218155) (lf 114912858284177) (lf 3187075)) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (lf 16443154581) (lf 12765570287955625001034) (lf 3522881)) (node (lf 720662262378037388) (lf 106115557073053) (lf 1892455) (lf 3424627)) (node (lf 1417379) (lf 1663051) (lf 132506789224625) (lf 119857237147676))) (node (node (node (lf 17043571204103) (lf 126456320278586) (lf 17043571204103) (lf 17043571204103)) (lf 35737416572945) (lf 63228026200147) (lf 3244315)) (node (lf 819742003801809030) (lf 35737953558553) (lf 68725718605853) (lf 3440975)) (node (lf 720663361889681550) (lf 35738222010417) (lf 66527500755017) (lf 3391869)) (node (lf 127005875298439) (lf 120410416439435) (lf 134706483585203) (lf 119857371365406)))) (node (node (node (node (lf 1105927) (lf 15033172003) (lf 1105927) (lf 1105927)) (lf 15637749897) (lf 1695823) (lf 134706416484532)) (node (node (lf 7600770206283894702214) (lf 123159127523406) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 63225878470707) (lf 7852433429) (lf 3326247)) (node (lf 32437673615379) (lf 136901614182553) (lf 1843297) (lf 3539291)) (node (lf 123705863954589) (lf 5302198343) (lf 1630362445917470762) (lf 123154966773776))) (node (node (node (lf 92919001391241) (lf 13825851470) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 53331750412361) (lf 14020102025498824900668)) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (lf 7852171315) (lf 8120967257) (lf 3277113)) (node (lf 120407194820747) (lf 35738222026805) (lf 63229100089443) (lf 3211625)) (node (lf 8265006124671624773776) (lf 5436416071) (lf 13429720636300764741676) (lf 126454038577176))) (node (node (node (lf 13624270987) (lf 12214640694) (lf 13624270987) (lf 13624270987)) (lf 15906349229) (lf 132506252353741) (lf 3285391)) (node (node (lf 2080579607) (lf 136355146301546) (lf 2080579607) (lf 2080579607)) (lf 31339772796951) (lf 120410684874907) (lf 3227973)) (node (lf 846764701413179532) (lf 1581243) (lf 1612345848116068390) (lf 3277173)) (node (lf 98967590600866) (lf 50033081278475) (lf 132506990543024) (lf 16107405340))) (node (node (node (lf 43432789794823) (lf 136351925076026) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849709) (lf 63228026183699) (lf 3359007)) (node (lf 101715094462613) (lf 35737953542169) (lf 53332555702301) (lf 3211601)) (node (lf 35736342749213) (lf 11806492703664571285536) (lf 136905372803303) (lf 3539325)) (node (lf 1384489) (lf 1053955576194228362) (lf 134156727763122) (lf 128653464518686)))) (node (node (node (node (lf 4764852231) (lf 15704809578) (lf 4764852231) (lf 4764852231)) (lf 58827831861259) (lf 43435743043599) (lf 13872528070710125199448)) (node (node (lf 6493974569610265067656) (lf 133054732320846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92487031301390908245950482) (lf 134154714497172) (lf 3326251)) (node (lf 50031738740763) (lf 33539064487963) (lf 53332287299617) (lf 3375457)) (node (lf 123708011454623) (lf 5302181895) (lf 130307900334251) (lf 136349106503696))) (node (node (node (lf 1138699) (lf 15436464230) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 53331750363153) (lf 25636634718)) (node (node (lf 12013756563) (lf 136354475212896) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 8120901657) (lf 3506491)) (node (lf 8043618172539877081226) (lf 33539064504349) (lf 133606435250403) (lf 3457387)) (node (lf 811043) (lf 7047094345) (lf 130307900154029) (lf 136349643374616))) (node (node (node (lf 9887797121271134789642) (lf 133053121708086) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11879702699) (lf 132506252353681) (lf 3449251)) (node (node (lf 3691175955) (lf 1966204) (lf 3691175955) (lf 3691175955)) (lf 1396146674501730326) (lf 14698496154) (lf 3162439)) (node (lf 18144022421519) (lf 1532087) (lf 128108608413863) (lf 3375481)) (node (lf 10846928731713944436742) (lf 99740291179273090748661770) (lf 64329148555347) (lf 10603487262))) (node (node (node (lf 113809185431691) (lf 123158187999296) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849681) (lf 133604958691475) (lf 3490079)) (node (lf 720660063086346376) (lf 94300641405253634983526424) (lf 105181121517887267174711324) (lf 3277139)) (node (lf 53328528793625) (lf 12953460897) (lf 136904835915945) (lf 3441023)) (node (lf 7046766631) (lf 6241755211) (lf 66528306159669) (lf 10604216350))))) (node (node (node (node (node (lf 1138823) (lf 12482723875) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 7315496973) (lf 112434528969722038816768052)) (node (node (lf 113811198713999) (lf 133053792796736) (lf 113811198713999) (lf 113811198713999)) (lf 132503030800529) (lf 1744981) (lf 3260709)) (node (lf 1269787) (lf 136901614297241) (lf 6510338079) (lf 3473751)) (node (lf 35736342732817) (lf 811075) (lf 1117020816129196200) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 16644333688) (lf 10134610055) (lf 10134610055)) (lf 129204227498123) (lf 114912858300615) (lf 16712106168)) (node (node (lf 1812127763) (lf 126458467762266) (lf 1812127763) (lf 1812127763)) (lf 133603213631667) (lf 1540282755513466950) (lf 3326259)) (node (lf 120407194837147) (lf 1414163272302936090) (lf 1843408) (lf 3539297)) (node (lf 123705863938193) (lf 113812943986823) (lf 1062978719843958954) (lf 100065759117336))) (node (node (node (lf 5033385995) (lf 1425532) (lf 5033385995) (lf 5033385995)) (lf 11879686315) (lf 114912858316945) (lf 8658034753)) (node (node (lf 99516339658901) (lf 16643981413) (lf 99516339658901) (lf 99516339658901)) (lf 12416622741) (lf 66526426767385) (lf 3440961)) (node (lf 88521223397525) (lf 68723839311917) (lf 860261) (lf 3482023)) (node (lf 368681) (lf 13490512009) (lf 131957301805228) (lf 102265050841116))) (node (node (node (lf 918828891648401546) (lf 119859250413626) (lf 918828891648401546) (lf 918828891648401546)) (lf 792729753094504590) (lf 1728595) (lf 3178765)) (node (lf 87421443301523) (lf 1515577) (lf 68725987057755) (lf 3342667)) (node (lf 10551960965571011592206) (lf 1433759) (lf 127558852591782) (lf 3187075)) (node (lf 127004935774343) (lf 120410282221707) (lf 1666395641519685682) (lf 105563719991326)))) (node (node (node (node (lf 1335435) (lf 13825064995) (lf 1335435) (lf 1335435)) (lf 15637815465) (lf 15906513101) (lf 136905641320629)) (node (node (lf 113810124955783) (lf 1966147) (lf 113810124955783) (lf 113810124955783)) (lf 32439284441139) (lf 6241853525) (lf 3211559)) (node (lf 50029725442067) (lf 106115288604825) (lf 778319) (lf 3391835)) (node (lf 53330676293657) (lf 1745101) (lf 59930564976683) (lf 102264245534736))) (node (node (node (lf 13355901063) (lf 12483674170) (lf 13355901063) (lf 13355901063)) (lf 6862972516324592599178) (lf 113813011087502) (lf 68727329366077)) (node (node (lf 5570256915) (lf 136354072559706) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 6510288981) (lf 3506487)) (node (lf 120407060603019) (lf 12550824091) (lf 15101198496) (lf 3424615)) (node (lf 123708011454617) (lf 1035941177416278150) (lf 68726792478797) (lf 119856968712216))) (node (node (node (lf 13624254603) (lf 113261912113206) (lf 13624254603) (lf 13624254603)) (lf 12685025453) (lf 132506252353743) (lf 3195139)) (node (node (lf 17044108140563) (lf 15436054630) (lf 17044108140563) (lf 17044108140563)) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3547567)) (node (lf 846764701413228692) (lf 864795044787683500) (lf 57731273252903) (lf 3506547)) (node (lf 1417385) (lf 50033081294923) (lf 132506990739664) (lf 123155772080156))) (node (node (node (lf 43431850270727) (lf 128655343566906) (lf 43431850270727) (lf 43431850270727)) (lf 1369121227708629008) (lf 7718264915) (lf 3277083)) (node (lf 819742003734659206) (lf 66524816023607) (lf 68725987057749) (lf 3457359)) (node (lf 1318945) (lf 35738222010401) (lf 66527500754985) (lf 3416479)) (node (lf 6715398561535624495238) (lf 129206509461643) (lf 133605898215603) (lf 123155906297886)))) (node (node (node (node (lf 1006706695) (lf 15033720928) (lf 1006706695) (lf 1006706695)) (lf 8560118009301034123400) (lf 44535523139655) (lf 136355885252788)) (node (node (lf 1187857) (lf 13825253454) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 16443416787) (lf 3162411)) (node (lf 50029859659795) (lf 7084382990303170461848) (lf 53332555800657) (lf 3244381)) (node (lf 106113677910169) (lf 56630151028807) (lf 1630362445917274154) (lf 128652524994576))) (node (node (node (lf 110511187435657) (lf 14631157850) (lf 110511187435657) (lf 110511187435657)) (lf 3288703019) (lf 44535523123217) (lf 14020102025498824769596)) (node (node (lf 14161191059) (lf 128657893703776) (lf 14161191059) (lf 14161191059)) (lf 4094107701) (lf 6510288921) (lf 3359035)) (node (lf 120409073868947) (lf 35738222026797) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 319523) (lf 5973286983) (lf 13429788191944442740780) (lf 128653061865496))) (node (node (node (lf 11476885643) (lf 126456051843126) (lf 11476885643) (lf 11476885643)) (lf 15906218125) (lf 132505178579089) (lf 3293443)) (node (node (lf 3691192343) (lf 15704490090) (lf 3691192343) (lf 3691192343)) (lf 31339772698647) (lf 14698561738) (lf 3260741)) (node (lf 1302559) (lf 1581239) (lf 1612345298024710182) (lf 3309941)) (node (lf 1368103) (lf 58829174300683) (lf 132506722107568) (lf 133051376877596))) (node (node (node (lf 9961593089371192508422) (lf 12483264570) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 97318524493969) (lf 102158438020455122562727954) (lf 3408159)) (node (lf 101715631349911) (lf 66524816023605) (lf 68725987057693) (lf 3260753)) (node (lf 53328528793629) (lf 11806492703664302850080) (lf 132506789404873) (lf 3359103)) (node (lf 3288670247) (lf 1053962173263995018) (lf 133605831098546) (lf 16107421726)))) (node (node (node (node (lf 2617434119) (lf 1966115) (lf 2617434119) (lf 2617434119)) (lf 10994520700901422022666) (lf 12322848423588720623686) (lf 13872528070710125199416)) (node (node (lf 7674566190327676371080) (lf 136353267253326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 92487031319405306755432466) (lf 5973368903) (lf 3211569)) (node (lf 50031738707987) (lf 32439015923739) (lf 106390194929471084095537232) (lf 3408225)) (node (lf 88521223381137) (lf 56630151012359) (lf 130307900137643) (lf 9664692240))) (node (node (node (lf 1812062219) (lf 15704899690) (lf 1812062219) (lf 1812062219)) (lf 4094042157) (lf 12396576851988690042896) (lf 8658067577)) (node (node (lf 14161240211) (lf 15033401440) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 66526963769429) (lf 3522875)) (node (lf 1286173) (lf 68723570860085) (lf 128658297348258) (lf 3244397)) (node (lf 1368227) (lf 7047159881) (lf 132507057627309) (lf 10201563160))) (node (node (node (lf 86321394720907) (lf 136351656640566) (lf 86321394720907) (lf 86321394720907)) (lf 97318524510351) (lf 8855446076609906966728) (lf 3482023)) (node (node (lf 30238650327047) (lf 136355683172466) (lf 30238650327047) (lf 30238650327047)) (lf 1396146124410372118) (lf 120410617757850) (lf 3342663)) (node (lf 17044242358287) (lf 1532079) (lf 127008828350631) (lf 3408249)) (node (lf 10847144904496058220550) (lf 99740291233316286277107722) (lf 64329148424243) (lf 10940039198))) (node (node (node (lf 87420906365063) (lf 12885729344) (lf 87420906365063) (lf 87420906365063)) (lf 106114751766673) (lf 133605361344659) (lf 3522847)) (node (lf 828750302635278484) (lf 94300641436780481642561560) (lf 105181121531399715324264476) (lf 3342675)) (node (lf 35736342749201) (lf 869298094524989600) (lf 136905372803273) (lf 3473791)) (node (lf 3825606697) (lf 7315497035) (lf 68727329415253) (lf 1425443))))) (node (node (node (node (node (lf 1204359) (lf 12483584058) (lf 1204359) (lf 1204359)) (lf 15637749927) (lf 14027432139) (lf 112434676543674628493180980)) (node (node (lf 113810124955787) (lf 136352327729216) (lf 113810124955787) (lf 113810124955787)) (lf 132504104607889) (lf 5973385299) (lf 3309861)) (node (lf 32437673631771) (lf 106115288703129) (lf 778331) (lf 3490135)) (node (lf 53328528777233) (lf 11953940565911115726914) (lf 1117024664621220008) (lf 86871082516496))) (node (node (node (lf 11208351879) (lf 1015843) (lf 11208351879) (lf 11208351879)) (lf 129205167055019) (lf 114363102478534) (lf 136905574121656)) (node (node (lf 3422740499) (lf 128657491050586) (lf 3422740499) (lf 3422740499)) (lf 133602945163411) (lf 1540282755513466902) (lf 3359031)) (node (lf 102814874558611) (lf 1414162721943142426) (lf 15101198496) (lf 3162467)) (node (lf 123708011454621) (lf 127007083520135) (lf 129758144315562) (lf 102264782405656))) (node (node (node (lf 5033517067) (lf 102266795671606) (lf 5033517067) (lf 5033517067)) (lf 12684992683) (lf 123709085573321) (lf 8657838145)) (node (node (lf 117108525703317) (lf 1015909) (lf 117108525703317) (lf 117108525703317)) (lf 16443187381) (lf 1794139) (lf 3473729)) (node (lf 103914386137229) (lf 68723839311901) (lf 893029) (lf 3359091)) (node (lf 434217) (lf 15638077641) (lf 132507057856721) (lf 105563585773596))) (node (node (node (lf 1171471) (lf 123157785346106) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 6107603027) (lf 3244303)) (node (lf 87421443301511) (lf 35737953558581) (lf 68725718605909) (lf 3359055)) (node (lf 10805829787) (lf 864793395251757214) (lf 127008761233574) (lf 3219847)) (node (lf 127005875364007) (lf 129206375243915) (lf 1666395090623021106) (lf 10603749406)))) (node (node (node (node (lf 1335443) (lf 14630469667) (lf 1335443) (lf 1335443)) (lf 12416524425) (lf 15906480269) (lf 134706483601589)) (node (node (lf 113811198697607) (lf 16241279043) (lf 113811198697607) (lf 113811198697607)) (lf 63225878454323) (lf 7852466261) (lf 3260711)) (node (lf 32437539397643) (lf 136902151184553) (lf 778271) (lf 3440987)) (node (lf 53330676293649) (lf 14228750536) (lf 58830516477995) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 12886327360) (lf 13356032135) (lf 13356032135)) (lf 8633913991695816810658) (lf 1712209) (lf 68727329235005)) (node (node (lf 5570453523) (lf 14630748250) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 8120901717) (lf 3522871)) (node (lf 120409073885339) (lf 102816351084699) (lf 15101198496) (lf 3457383)) (node (lf 123708011454609) (lf 126457260597382) (lf 68726792478765) (lf 123155503644696))) (node (node (node (lf 10403045515) (lf 119858981978166) (lf 10403045515) (lf 10403045515)) (lf 15906250925) (lf 123709085573265) (lf 3227907)) (node (node (lf 17044108140551) (lf 16108044394) (lf 17044108140551) (lf 17044108140551)) (lf 1499191) (lf 12765570287955624935450) (lf 3178821)) (node (lf 846764701413228684) (lf 864795044787683484) (lf 1612345848116297798) (lf 3539315)) (node (lf 1482921) (lf 58829979623499) (lf 132506990739632) (lf 126454307012636))) (node (node (node (lf 43432789811215) (lf 16107651130) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783085) (lf 6107586579) (lf 3293467)) (node (lf 1253401) (lf 66524279136297) (lf 53332555767837) (lf 3490127)) (node (lf 18144022470681) (lf 11806492703664571351088) (lf 13282128667113555558440) (lf 3441021)) (node (lf 8486285992611741450374) (lf 129207314768011) (lf 134156727894226) (lf 10604027934)))) (node (node (node (node (lf 1543626759) (lf 15435874339) (lf 1543626759) (lf 1543626759)) (lf 1400875) (lf 44535523139599) (lf 2039929)) (node (node (lf 82209907429036952849072140) (lf 126457662455886) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 63225878437907) (lf 14295916693) (lf 3244331)) (node (lf 32437673615371) (lf 1531963) (lf 53332555800609) (lf 3342685)) (node (lf 123705863954585) (lf 6912811079) (lf 1630361895557480490) (lf 16107307024))) (node (node (node (lf 900812294115631238) (lf 15033811040) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009387) (lf 53331750412305) (lf 14020102025498287898684)) (node (node (lf 12013723795) (lf 16107962464) (lf 12013723795) (lf 12013723795)) (lf 7852204085) (lf 8120901705) (lf 3391803)) (node (lf 120409073868939) (lf 35738222026781) (lf 106994141352965631956762658) (lf 3342697)) (node (lf 352291) (lf 7047028807) (lf 132507057873101) (lf 16107372568))) (node (node (node (lf 13624369291) (lf 128655075131446) (lf 13624369291) (lf 13624369291)) (lf 8707709976289488486540) (lf 132506252353737) (lf 3326211)) (node (node (lf 30238650327059) (lf 16242311282) (lf 30238650327059) (lf 30238650327059)) (lf 1396146674501828646) (lf 120410617757850) (lf 3293509)) (node (lf 18144022454295) (lf 1581231) (lf 128108608643271) (lf 3342709)) (node (lf 56628540153895) (lf 58829979607051) (lf 1085497268139327664) (lf 136349911810076))) (node (node (node (lf 87420906365067) (lf 113262583201856) (lf 87420906365067) (lf 87420906365067)) (lf 132503030849705) (lf 133605361361107) (lf 3440927)) (node (lf 101715631349909) (lf 66524816023593) (lf 68725718491165) (lf 3342673)) (node (lf 18144022437905) (lf 12953526449) (lf 132506789404841) (lf 3383707)) (node (lf 3825541159) (lf 1679437) (lf 2007157) (lf 133051511095326)))) (node (node (node (node (lf 4764917767) (lf 1966243) (lf 4764917767) (lf 4764917767)) (lf 10994736873683535806474) (lf 12322848423588720623630) (lf 13872528070710125068344)) (node (node (lf 7674638256168252850316) (lf 13825441870) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133602945179827) (lf 5973368855) (lf 3162419)) (node (lf 85232590831888008332066826) (lf 11584825526706189451290) (lf 106390194929471084095537184) (lf 3440993)) (node (lf 106113677893785) (lf 6912794631) (lf 129207851638955) (lf 86871619387416))) (node (node (node (lf 2885804043) (lf 1966254) (lf 2885804043) (lf 2885804043)) (lf 7315267629) (lf 12396644407632368042000) (lf 8658067553)) (node (node (lf 14161436819) (lf 15704342629) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 66526426865689) (lf 3350935)) (node (lf 33537319477275) (lf 68723570860077) (lf 133056343859362) (lf 3309933)) (node (lf 1400995) (lf 99135754527527676485877768) (lf 131957302051020) (lf 86871887822876))) (node (node (node (lf 95118293082253) (lf 12214829110) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 8265082710607389065360) (lf 3514795)) (node (node (lf 2080563207) (lf 16241361010) (lf 2080563207) (lf 2080563207)) (lf 12416639155) (lf 120410617757850) (lf 3424585)) (node (lf 10551960966121102983190) (lf 1532063) (lf 127558852821190) (lf 3424633)) (node (lf 96218610196615) (lf 120410416455883) (lf 63228563054643) (lf 11678236702))) (node (node (node (lf 96216999387271) (lf 126456722931776) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607917) (lf 119860996235410) (lf 3178789)) (node (lf 828746454143238280) (lf 101717107974297) (lf 6510338139) (lf 3359063)) (node (lf 53328528793617) (lf 581699) (lf 136905372803241) (lf 3506559)) (node (lf 7046832169) (lf 6241787981) (lf 68727329415221) (lf 1425571))))) (node (node (node (node (node (lf 1335431) (lf 12885426211) (lf 1335431) (lf 1335431)) (lf 12416589993) (lf 15906480331) (lf 112434676557187076642734132)) (node (node (lf 113811198697611) (lf 12885917760) (lf 113811198697611) (lf 113811198697611)) (lf 7084346957107568115856) (lf 6241820755) (lf 3326245)) (node (lf 50029859676187) (lf 136902151184565) (lf 6376087631) (lf 3539287)) (node (lf 53330676293661) (lf 1679561) (lf 1925227) (lf 11678122000))) (node (node (node (lf 13355835527) (lf 1335420) (lf 13355835527) (lf 13355835527)) (lf 129204361715851) (lf 114363102478478) (lf 16712007864)) (node (node (lf 5570224147) (lf 16107913306) (lf 5570224147) (lf 5570224147)) (lf 133603213598867) (lf 1540282755513368598) (lf 3408183)) (node (lf 120407060603027) (lf 103916399648939) (lf 1843360) (lf 3309923)) (node (lf 106113677861009) (lf 127007486173319) (lf 129207784521898) (lf 105563317338136))) (node (node (node (lf 9597722763) (lf 105565330604086) (lf 9597722763) (lf 9597722763)) (lf 11611234445) (lf 132505178595529) (lf 3162371)) (node (node (lf 117110136316053) (lf 16108011622) (lf 117110136316053) (lf 117110136316053)) (lf 16443220149) (lf 51133398278219) (lf 3506497)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 958565) (lf 3391859)) (node (lf 10773348927599370633250) (lf 1044949476249747592) (lf 132507057660081) (lf 113260167282716))) (node (node (node (lf 17043571204107) (lf 12483076154) (lf 17043571204107) (lf 17043571204107)) (lf 35737416605713) (lf 7718215763) (lf 3457297)) (node (lf 819742003801809042) (lf 35737953558569) (lf 68725718605901) (lf 3408207)) (node (lf 10671579279) (lf 1581121) (lf 1908841) (lf 3375485)) (node (lf 127005338427527) (lf 129207314800843) (lf 134706483716307) (lf 113260301500446)))) (node (node (node (node (lf 89070240874630) (lf 14631067738) (lf 89070240874630) (lf 89070240874630)) (lf 15637881001) (lf 1062963875027697804) (lf 136905641074869)) (node (node (lf 113811198828687) (lf 119860592590926) (lf 113811198828687) (lf 113811198828687)) (lf 32439284424723) (lf 7852499029) (lf 3309863)) (node (lf 50031738724379) (lf 136902151184537) (lf 6375989279) (lf 3490139)) (node (lf 88521357631641) (lf 1630279) (lf 1630362445917470794) (lf 119856431841296))) (node (node (node (lf 84122371432583) (lf 1425475) (lf 84122371432583) (lf 84122371432583)) (lf 8633913990596238000266) (lf 53331750412365) (lf 14020102025498824900700)) (node (node (lf 10403094675) (lf 15033213024) (lf 10403094675) (lf 10403094675)) (lf 4094074931) (lf 6510288969) (lf 3211577)) (node (lf 120407194820755) (lf 1548349) (lf 1859683) (lf 3178857)) (node (lf 7084274890716363292816) (lf 1646665) (lf 68726792233005) (lf 10201374744))) (node (node (node (lf 11476787339) (lf 123157516910646) (lf 11476787339) (lf 11476787339)) (lf 12684992653) (lf 132505178595473) (lf 3260675)) (node (node (lf 30238650343447) (lf 133056611369066) (lf 30238650343447) (lf 30238650343447)) (lf 31339772796967) (lf 12765570287405265141786) (lf 3195205)) (node (lf 846763051944411276) (lf 864795044787617948) (lf 1612345848116297766) (lf 3178869)) (node (lf 1482925) (lf 58829979639883) (lf 1085497268139327664) (lf 128653330300956))) (node (node (node (lf 43432789794827) (lf 133053390143546) (lf 43432789794827) (lf 43432789794827)) (lf 97318524526737) (lf 7718199315) (lf 3375389)) (node (lf 31338296188951) (lf 66524279136281) (lf 68725987057741) (lf 3539279)) (node (lf 18144022470673) (lf 11806492703664571351072) (lf 13282196222757233557544) (lf 3506557)) (node (lf 8486322021408760414342) (lf 981897982156300426) (lf 134156727894194) (lf 126454441230366)))) (node (node (node (node (lf 2617368583) (lf 15704342563) (lf 2617368583) (lf 2617368583)) (lf 58827831877675) (lf 44535523106831) (lf 66528305946681)) (node (node (lf 114910844690577) (lf 16107814990) (lf 114910844690577) (lf 114910844690577)) (lf 92484965266054652776169490) (lf 16443416725) (lf 3309867)) (node (lf 50029859659787) (lf 33539064487979) (lf 53332555735073) (lf 3318163)) (node (lf 123705863954577) (lf 6912860231) (lf 130307900334283) (lf 133050571571216))) (node (node (node (lf 900812294652502150) (lf 1425509) (lf 900812294652502150) (lf 900812294652502150)) (lf 3020251149) (lf 53331750395921) (lf 1056863)) (node (node (lf 14161207443) (lf 133055940280416) (lf 14161207443) (lf 14161207443)) (lf 7852236853) (lf 5973286937) (lf 3440955)) (node (lf 6862900449933387776138) (lf 68723839311931) (lf 106994141370980030466244642) (lf 3391851)) (node (lf 417827) (lf 5973352521) (lf 132507057873069) (lf 133051108442136))) (node (node (node (lf 13624500363) (lf 16107618358) (lf 13624500363) (lf 13624500363)) (lf 97318524510375) (lf 132505178546321) (lf 3350935)) (node (node (lf 2080563219) (lf 16644964472) (lf 2080563219) (lf 2080563219)) (lf 1396146674501828630) (lf 14698561690) (lf 3342661)) (node (lf 18144022454287) (lf 1581215) (lf 128108608643239) (lf 3252619)) (node (lf 56628540137479) (lf 99739700883462732043010058) (lf 1990771) (lf 10469998620))) (node (node (node (lf 96216999387275) (lf 119859653066816) (lf 96216999387275) (lf 96216999387275)) (lf 106114751783057) (lf 120410819158163) (lf 3473695)) (node (lf 101715094446217) (lf 66524816023577) (lf 105180088500219139439820828) (lf 3162451)) (node (lf 35736342749209) (lf 12953526433) (lf 136904835915977) (lf 3408255)) (node (lf 2751782921) (lf 5436448843) (lf 68727597867123) (lf 136350046027806)))) (node (node (node (node (lf 11208302727) (lf 16241279011) (lf 11208302727) (lf 11208302727)) (lf 129204361732267) (lf 12322848423588720590862) (lf 13872528070709319761976)) (node (node (lf 7674638256168252850312) (lf 123159932829786) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133603213615283) (lf 5973270551) (lf 3277107)) (node (lf 85232590957988797898440714) (lf 1414163272303001642) (lf 106390194929471084095471648) (lf 3490145)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 129758144512202) (lf 10200834072))) (node (node (node (lf 5033287691) (lf 16241770610) (lf 5033287691) (lf 5033287691)) (lf 7315365933) (lf 123709085573325) (lf 8658067521)) (node (node (lf 86321931657363) (lf 1966181) (lf 86321931657363) (lf 86321931657363)) (lf 16443154611) (lf 66526963769417) (lf 3375425)) (node (lf 85837127663781805736280084) (lf 68723570860061) (lf 133056612294818) (lf 3342701)) (node (lf 1466531) (lf 14027399367) (lf 1080994218401956012) (lf 11678220316))) (node (node (node (lf 112710479126669) (lf 105565599039546) (lf 112710479126669) (lf 112710479126669)) (lf 11745452199) (lf 8855378520966094717072) (lf 3547567)) (node (node (lf 3691241495) (lf 16644014200) (lf 3691241495) (lf 3691241495)) (lf 12416639143) (lf 53332555817045) (lf 3162443)) (node (lf 10551960966121102983182) (lf 1499311) (lf 127558852821158) (lf 3449251)) (node (lf 127005338443943) (lf 129206509478091) (lf 1666395641519816786) (lf 100066161770526))) (node (node (node (lf 113809185431687) (lf 128655746220096) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833297) (lf 133055135768722) (lf 3195173)) (node (lf 828750302635278472) (lf 136902151184567) (lf 794719) (lf 3408215)) (node (lf 53330676293663) (lf 614467) (lf 132506789159081) (lf 3539327)) (node (lf 7046897705) (lf 7315529805) (lf 68727597867093) (lf 12214255651))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23861be83830a99 0x238e0d981b90a9d 0x239621583bf084d 0x1afc338c7750ce1) (w 0x23a63ba86be91cf 0x5fc475c11902b9 0x22ac3fb887109fa 0x20c221842691db)) (q (w 0x1b2632f86c891df 0x1b0c478c75f0eb9 0x23d608c886491e7 0x1c7247bc5390ab9) (w 0x23ee3ae88f98ebe 0x23f60bf85030a41 0x18e247fc6710e31 0x1d62480c6610ee6))) (q (q (w 0x1dd43b949038eea 0x241e31c8719120b 0x1dd435949098a42 0x1b5438b86849217) (w 0x1cb2486c385038e 0x243e2a9865b8cb6 0x1d62488c2a5001d 0x244e31c8905920a)) (q (w 0x134a481c9030d49 0x8142c2491587ce 0x110c224838c922f 0x246e32f867a9233) (w 0x1dfa48ec77d0c71 0x19ee33d86390cbe 0x23aa48fc38f0855 0x248627f817f01be)))) (q (q (q (w 0x128a491c3350fa1 0xcd43e44925871e 0x8943f0492786de 0x4640af42258fba) (w 0x1e42495c17f1253 0x3a496c17f02f6 0x1a72153c1bf054e 0xa6433e869d8ec6)) (q (w 0xbac16a492f838e 0x24ce19b836c9263 0x18c249ac2c50c25 0x24de31d86010676) (w 0xefc1d584410719 0x24e615c82a88757 0xc7c49dc90b0d7d 0x18f40bf833706de))) (q (q (w 0x6740cf8878927b 0x1c4c3ab86d0833b 0x1f7227bc4f7070a 0x1faa49fc35706aa) (w 0x19843b34941833e 0x2516390871e9287 0x1d0c37549478d8e 0x1bb24a5c77b1293)) (q (w 0x1964354494d8e42 0x254647f851e929f 0x254e3b4876b0d81 0x3a4aac5050fd1) (w 0x1c224abc1270256 0x256e38c89598eea 0x1ad24aec65d0d71 0x257e33986b58ed6))))) (q (q (q (q (w 0x22ea4aec95d0e1d 0x255c43149618c7e 0x203c0074957900a 0x4b40928129101f) (w 0x25643b3412592ae 0x2026404800e8253 0x3a409c813001d 0x1de431c4805900a)) (q (w 0x258e21f838c92af 0x2596285850d0fcd 0x18724b3c7750d49 0x259c35f496991e6) (w 0x25b6144832092d7 0x19d44b7c75f0e01 0x1bf24b9c4a712e3 0x25de3ac89758eea))) (q (q (w 0x3a4bcc94f0ce9 0x154c3f748019002 0x213c258885a92f7 0x25fe4ba871892fb) (w 0x19e24c0c76b0ed1 0xbac45c465d8cba 0x19fa33cc84f10f2 0x1abe0e386af0eca)) (q (w 0x1a0c14d86510d3d 0x260e36683848ca3 0x1a1a413c82703a1 0x1faa32bc1c70cae) (w 0x3a343c50d09fe 0x1ad435349858172 0x16824c3c2db0642 0x13fc28f49898a72)))) (q (q (q (w 0x1c643ba86e49317 0x263e3b5870a931b 0x264631f863b1109 0x19da4c9c4510a45) (w 0x265e20f89959292 0x188a4ccc65b0e05 0x265c0b0499b85c6 0x1f724cec7dd1062)) (q (w 0x143c3ee499f8a1a 0x14344aa49a19062 0x268e1f484d292ab 0x269619b83350fad) (w 0x18e41b888e90ee5 0x210a4d3c34511d3 0xbe24d4c7bf068a 0x3a17cc8c30d5e))) (q (q (w 0x14c43f849ab8ffa 0x22ca4d7c7f5135b 0xeac2e949b18a62 0x87c2dc85a28757) (w 0x6ec0f649b387be 0x80410285d283db 0x17341e28582936b 0x1c843be49b78ba2)) (q (w 0x26e633d81608efb 0xf1a4ddc4b11081 0x26f622383c78ae6 0x11824dfc40b0b85) (w 0x10a24e0c3890716 0x1d7c3a449c3874e 0x27163ba87448e93 0xdba143c207050d)))))) (q (q (q (q (q (w 0x1dac35349c792a6 0x250c3a249c98e8e 0x250e48587588e8b 0x1d7431986590ed9) (w 0x1db63b186468cb3 0x272e0e380010cfa 0x1d1a4e6c5f70fed 0x27343fc47478ed6)) (q (w 0x19243238000939b 0x19261df83ac8c8f 0x178a4e7c02b0851 0x240c30f49d18bee) (w 0x1924213490385b2 0xbac3dc46498856 0xbac41649d385d2 0x111c1c649d59052))) (q (q (w 0x197e32f86ba93af 0x14f24ecc5a90c69 0xf9c215453d8382 0x13c02885a693b7) (w 0x277e17587e293bb 0xc8239cc7430e71 0x1dac39b49e18522 0x278e249847e8e6f)) (q (w 0x16fa4f2c4470851 0x38c00745bf8b8e 0x197c18f49e781ca 0x27ae2d485ca93d3) (w 0x1bda4f6c2650ba5 0x27be36686f78ec6 0x227236fc7630dbd 0x112c29149f18bee)))) (q (q (q (w 0x22c04789aa93e7 0x27d61f384dc811f 0x20b24fbc2ef1109 0x1d7c39549f986c6) (w 0x27f6026842693f7 0x1f8a4ffc33f0f89 0x82c2c14a0193f2 0x20b2501c5cb0ba2)) (q (w 0xb1430840898112 0x21fa502c6210c4e 0x1602503c87d0a62 0x28263108623041e) (w 0x157a505c7390b25 0x11144b14a0d83d6 0x283e09789aa92c7 0x18d2508c44b0849))) (q (q (w 0x1b32330c6610ece 0x1b361c280010eda 0x1db6145828f1395 0x20c2509c4550719) (w 0x197c1904a158a16 0x28662828832942f 0x286e41482e90f41 0x287631e8645110d)) (q (w 0x135a50fc3e109b1 0x83c3114a2188ea 0x19440e34a238c42 0x100c120890c8ca3) (w 0x18d417982f50922 0xdbc09f81410c66 0x4fe35f866f0ece 0x50628680d102b9))))) (q (q (q (q (w 0x19ca120c55b0a79 0x257c0af44038ed6 0x124619b817b0642 0x18dc08c817502b9) (w 0x18e4482861c8ab7 0x1472482c5f70cdf 0x263c3bb4a25920e 0x28a631c84c9144f)) (q (w 0x28ae27e863d09c6 0x28b61e583d10d99 0x5c41a28107027d 0xefc2b1413f8c86) (w 0x14e42f64a2f878a 0x134c02a83f09463 0x25e40b043f189ae 0xd141b74a3385ae))) (q (q (w 0x25a41b74a358c7e 0x68c22f49698c86 0xe2c1c485230a4e 0x13243308708946f) (w 0x159c2fa86189473 0xda51dc55d0bda 0x174a51ec0210786 0x100c3854a3f8ae2)) (q (w 0x46426688eb0807 0x290e23286cc9483 0x291625384a301ae 0x18e2521c46d1485) (w 0x1cb43a18a478ef6 0x284e2288a129493 0x292e28e836b0c39 0x57c526c8ff0a41)))) (q (q (q (w 0x572527c06d086a 0x138c2664a51820a 0x27f602a89fc94a7 0x12c42fb8a4b0c65) (w 0xd610680349497 0xf6432a86bd0dc5 0x16dc2c2420d8002 0x2956306860903a2)) (q (w 0x2636290898d0835 0xb5a52bc0c50f7d 0x16dc0e8497992f2 0x288c50482b914b3) (w 0x18ec4214a5b8c46 0x1c0447c851c94bb 0x12944b8816091f3 0x2936526815c94bf))) (q (q (w 0x37c4b9c97302b9 0x298e2ba855e94c3 0x210a532c4310a41 0x29a65128a6789c6) (w 0x13a4197814f0f7d 0x1c12535c62f0c62 0x129c3bec6390efa 0x29be33d88ea94db)) (q (w 0x3ea538c7770c71 0x138c5124a738192 0x1da43b5877694eb 0x29e63178a778c72) (w 0x29ee2fa884309c6 0x10bc36bc6d70709 0x28b4348841b0d7a 0x11b42b5856903b2))))))) (q (q (q (q (q (q (w 0x1bac251854d0aa6 0x1d7c3a187010e56 0x17b43bc877b0a5e 0x1fec4178a7b0c72) (w 0x1a461cb8483106e 0x5ac53ec0fb0f41 0x147425382e301de 0x1d6c38d86ff0c3a)) (q (w 0x138c31787690ed6 0x29fe2fa84971086 0x18c2540ca670a39 0x298a541c7750ece) (w 0x78e0e885c303c6 0x29542ae802d0abd 0x17b430681e30396 0x572531c38b0a72))) (q (q (w 0x29242a64a858cf6 0x288c52c8a089493 0x188a543c29f14b3 0x2a1e5438a899272) (w 0xdbc4a9c9530c69 0x20b2545c3370316 0x6ac2934a8d927e 0x2a462e28620951f)) (q (w 0xeb421286091412 0x2a560be8a249527 0x20b454bc3371055 0x1f7449f835d1533) (w 0x1dbc31a8a951537 0x138c28d871f0e42 0x20f422788430f0e 0x10944dd842d0b52)))) (q (q (q (w 0x20aa549ca93075a 0x284441e4a9586a2 0x28641d68a93106a 0x62c5344a119066) (w 0x159c3104a698a0e 0x1d7c3958a938a9a 0x17c254ec6390ef2 0x2a7e3fe860914b6)) (q (w 0x29b2382c7210e09 0xcdc3304a6d81be 0x18e4416882b0ee6 0x19863ee893f06ba) (w 0x141c4148aa194da 0x16a41cb884309c6 0x37403881629547 0x1f7408c86910cf6))) (q (q (w 0xd8441585a90a0e 0x17c455182cd0546 0x1a462d4850714f6 0x1a42114c229054d) (w 0x1efa551c8411376 0x149c330819109d2 0x16a44218a6d0fba 0x20a441883970a0e)) (q (w 0xcdc5414aa59072 0x2a0e31c882d0ee6 0x210c1ac83531056 0x20c428385a90bea) (w 0xcdc50b4aa79066 0x1f74416877f0232 0x285e1b083530c72 0xa24151882b1086))))) (q (q (q (q (w 0x141c5528aa70be2 0x20c454f8aa3106a 0x2a9e41c88331422 0x1dcc2748775027d) (w 0x18e43ee882d0f7e 0x149c0ca81ab033e 0x20dc3fd882f1086 0x126209fc8310a0e)) (q (w 0x2aa62748a5794ae 0x12d425c813f0f41 0x2a8c41a8841154e 0x20cc5088831153e) (w 0x10b420d4a119072 0x1b406f899c953f 0x65421687870fba 0x149c291816b0352))) (q (q (w 0x197c3bf4aa39062 0x2aae31c8325154f 0xb6a508c4d31421 0x20a453f854b0942) (w 0xa9405a86190992 0x3c3ad86a70e12 0x1d9c1f5876b0eea 0x1a4431788310ed2)) (q (w 0xf242d487fd09c6 0x21042f982890bea 0x165c2f688430c12 0x1a464f9883c8a97) (w 0x290a3adc35d0fb9 0x10842b484e7002a 0x186431784a70946 0x1d643b387010dd6)))) (q (q (q (w 0x1dec3ba875f0e86 0x18e41cb87730ef2 0x1a4441883ef0072 0x1fec417854b106a) (w 0xf241c585a9106e 0x20e430488410bea 0x165c2f688431066 0x1dd43b3862e8073)) (q (w 0x18e43df877309d2 0x2e41288253029e 0xfac4f9800f0b86 0x152e42185a90ffa) (w 0x12c02a8a7714d5 0x26ec41a854b07de 0x16a44198a190072 0x125c2fa85f30716))) (q (q (w 0x165c2f686091086 0xfb44c284d68073 0x165c3fe85f30072 0x1b2c35640399422) (w 0x18e416b877f0a97 0x1da606982ef0d5b 0x28461c7842d0849 0x107a535c5a914f5)) (q (w 0x1e1c390806d0dda 0x10b422c891d0fba 0xe5c41e852306c2 0x29ac41a86911062) (w 0x285c41546ed9072 0xa24535c2a3142f 0x28643768a7b8be2 0x9c21246ed9066)))))) (q (q (q (q (q (w 0x241c28d4aad884e 0x2ac65568aaf885a 0x2ac441883971541 0x2a8641485a909c6) (w 0x2ab4558c44b1079 0x2a8441a8aa51567 0xe44198a190dda 0x1ff454346ed9072)) (q (w 0xc0c3114aa18c12 0x18243d085f11542 0xe400289bb0966 0x1e84348813e9543) (w 0x182442084b9096a 0x12e455187a0827f 0x20c41cb8a871082 0x20a409f85f11566))) (q (q (w 0x20e401c80050ffa 0x29ea543caa1106a 0x2a8441a8a87027e 0x4fe4198a190dda) (w 0x1bb61ac83531531 0x1ab209fc13f1085 0xd443ee89d501be 0x1ff4154882906ba)) (q (w 0x210c50c8a6b0512 0x183430482891082 0x4fc2cb85ed0be6 0x4fe01c80051066) (w 0x4fa535c33f0641 0xd4c5414a7b89a6 0x1ff4195882b0552 0x17d43068843142a)))) (q (q (q (w 0xf9c2f685f31442 0x16a409f8a7b0b2e 0x244201cc039000a 0x157c1d481eb07d6) (w 0x92452a85a70aba 0xb6a09fc5390396 0x18bc06487710a96 0x20d44dd84e314fe)) (q (w 0x74c0f089f31052 0x15742af838f0752 0x4fc2e181d10aea 0xe2c2d488331432) (w 0x18342fa87fd14c6 0x182442085f30512 0xe429c85ed1086 0x134c02a8984827f))) (q (q (w 0x298c2f9813f1442 0xe63fe80390a72 0x17b42f8853914b5 0xe452e88410c12) (w 0x2043ee40398ffa 0x2ab41d6413f8f0e 0xd4c4164771884a 0xe342da883c9223)) (q (w 0x8aa01cc039130b 0x1f7252ac04f0452 0x148a531c7bf0322 0x29fe1c68a7b8816) (w 0x147a541c1950fb9 0x4640bf84cb12b6 0xd4c41587dd105a 0x2a1e27e835906c2))))) (q (q (q (q (w 0x282254cc17f0fb9 0x29f2550c38d0926 0x12cc53440ef81de 0xc1c41887a1105a) (w 0x188c52c87710612 0x210c31e87fd1522 0x129406f8a9a94b3 0x1dd43b786fd0c6a)) (q (w 0x1c7c38c88290e42 0x16a4216851b150e 0x1dbe271863d09fa 0x40c09e814b0f7d) (w 0x18d4265816b065e 0x1c643b3870d1502 0x1bf438087750ebe 0x1dc441883970946))) (q (q (w 0x124c52c89bb0ede 0xe3431e84e3092a 0x16a441e85b51086 0x13f441c803908c6) (w 0x5f43ee4a59906a 0x1fc0458a698f0e 0x20c41f58429001e 0x1474251838f072e)) (q (w 0x1bfc52d89bb0ede 0x1c2c3ba876b0e32 0x18f427184c90e12 0x11e424985ef1086) (w 0xf242cb8407071a 0x118c3fe84fd14b2 0x22e41a88390072 0x261252cc0df02b9)))) (q (q (q (w 0xe4045883308ea 0x22c53d8aa08117 0x2a4429149858072 0x26142da838d0926) (w 0x1e824c2c08b0072 0x107c25c806d1506 0x1d0c38086eb0946 0x18e43bc877b0ebe)) (q (w 0x10b422c83970f0e 0x27cc29185271062 0x16d41c684751432 0x26144208a5d107a) (w 0x20e401c84630116 0x5cc0a487be8117 0x1c5c3a9498582d6 0x296e1c286050daa))) (q (q (w 0x133a53dc96f0949 0x35c516842102b6 0x1c0437584a901ba 0x1dac3af87430e16) (w 0x29f63bb87790ef6 0x189a540c2dd0c45 0x2a0e2bc855f0406 0x17ba551c22b0b4d)) (q (w 0x7842af4aa585ba 0xc1d44ab38af2 0x2f423e4ab587de 0xe1255cc5ef156f) (w 0xb41d446d18da2 0x2af62ae8abb8abe 0x159255fc3a70ac9 0x188248bc55d122e)))))))) (q (q (q (q (q (q (q (w 0x29542134ac18ae2 0x14e400783eb0b4e 0x2b1601284289587 0x14e456183a70aca) (w 0x2a8e1f78aa29587 0xc1d481eb0ac9 0x74414e829f1546 0x2a8e29c8abd0aea)) (q (w 0x2b0c41a89bb0edd 0x210c2db87fd13e6 0x20cc2f78ac11546 0xe3423c84750926) (w 0x1ff441e85b70b6a 0x22c29c803908c6 0xe3424986208073 0xf243b8408b8ae2))) (q (q (w 0x1c3428d84c9085a 0x1c043ba875f0e32 0x46454d46fd8dfa 0x2a8e18f83250edf) (w 0x2a32561ca1b06dd 0x134a563c17d031a 0x2b2e4198ac987c2 0x1dc2566c9630a45)) (q (w 0x26a44164acf87be 0x2b4e1ae882a95a3 0x291451681170999 0x129c236846501ba) (w 0x1ddc3b5870b0946 0x29163bc875f0e02 0x18ba56ac5f50c65 0x14bc2a64ad78bea)))) (q (q (q (w 0x2b6e36a838495b3 0x17b42f982bf0c25 0x244e489861e95bb 0x292641883971491) (w 0x17c256fc9d506dd 0x90c0e88a550c16 0x2ab42e585d10afa 0xf7c22085a5084e)) (q (w 0x5e40c58a8c94ab 0xad43a9860295c3 0x18cc38b882b1266 0x2a6c36a835d105a) (w 0xe1413287dd127e 0x10c423285d1148a 0x20bc28d84a3085a 0x141c30a88370ff6))) (q (q (w 0x1c6435f84e30c7a 0x1c043b987750ece 0x15ba522c7790ebe 0x2b8e2a6855303f2) (w 0x1c5c39387330a6e 0x12bc25583850daa 0x1de43af872b148a 0x20bc31e83970c72)) (q (w 0x161c2eb88370ff6 0x141c41c861507ea 0xe3441e8a551062 0x8aa36ac7fd0072) (w 0x168419483e50486 0x14aa1f2c5f30b3e 0x18e431f882d06f2 0x153439687430ef6))))) (q (q (q (q (w 0x159c1cb83e50a5e 0x20d422885cb0ba2 0x295441885070daa 0xe3441c80390ffa) (w 0x63409f4379907a 0x2abc501413f82fe 0x13f427189bb07cb 0x18ec41e8039106a)) (q (w 0x280a36ac3791082 0xe41bc86d508a2 0xde6421883d071a 0x2b2a36ac9ef0709) (w 0x28221bcc38d06f2 0xa143c3472d8c12 0x27be0bf817d105a 0x3141d6802101f1))) (q (q (w 0x1e843df842913ce 0x20b40c58187027e 0x5ac4f787dd127e 0x127426449e78ffa) (w 0x1dd4352870905ae 0x20a441683730d7e 0x188c17182dd06ea 0xf241f589e714ea)) (q (w 0x18242e8877104ca 0x131450c872d0512 0x20aa352c4e30072 0xa2410a83291546) (w 0x266e4cd836e93cf 0x291649f8a9b105a 0xb8c16e82d71051 0x132453a849d0c46)))) (q (q (q (w 0x1c244f385a50792 0x1c843ba86ab0d72 0x2b1c28f871f0e32 0x1a94216844f0f0e) (w 0x286439682890c12 0x1a962718039098a 0x159c1e48a9f0b95 0x1bac4f3854d0b4a)) (q (w 0x1d7c3a186bb0e56 0x1dfc3bc877b0d96 0x1a9441883970c72 0x131450c88390e5a) (w 0x1c8438746a58072 0x210c31e86a48e13 0x27cc52446a5906a 0x1d7c33a855a8e3f))) (q (q (w 0xb5c22c86a90f0e 0x37c41585d10f42 0x24fc1a88375061e 0x20a438f863f105a) (w 0x159c17182dd1086 0x1a943108a090c46 0x20e401c84c51432 0x17c414485ed0a5e)) (q (w 0x2a221bac3790c12 0x137419480b91502 0x1d6c415455b8b4a 0x188c1bb85268d4b) (w 0x18fc41a882d0d53 0xe5c50a8a9d0c7a 0x1ff42ad83e71062 0x2a9c31c455b9072)))))) (q (q (q (q (q (w 0xcb4555882a8e3f 0x169426e82150206 0x156c421472d8512 0x17c401c83751066) (w 0xde430485ed0a5e 0x156e06f82d686eb 0xe44dd83e51079 0xf9642184e306ea)) (q (w 0x129c17180c901dd 0x1d0c3ac87030c3a 0x1b94375816b0eea 0x280c216841b131a) (w 0x20c44dd8397107a 0x20cc26983c907ce 0xdd4420803907ca 0xde424b85f51072))) (q (q (w 0xbdc4d4896881df 0x6b43d0882d0972 0xe2c51b845f0352 0xf96293816b0a46) (w 0x20b44ea8a350f7d 0x1f7449f83610322 0x1afc375841f00da 0x1dcc3bd87750e86)) (q (w 0x11643c3863902d6 0x1a44418839707ca 0x20d42918527085a 0x20e41ba884101de) (w 0x3be1bc88430bea 0x1bae50c89151429 0x2b7c41640ef81de 0x1f7449f8a9b06c2)))) (q (q (q (w 0x20a41ac8a168eb7 0x43c35247698ed2 0x2aa42668a57020e 0x1c2c4f385a50792) (w 0x1ddc365876b0d76 0x1da431c87a10efe 0x21041bc85f10512 0x1c2e01c837501de)) (q (w 0x210a38fc71f0641 0xcac09b470b8e16 0x2c41f6814302ca 0x1264269852709ae) (w 0x146c2798a568163 0x1b943d087750e32 0x10b44c6841b15c2 0x1cb41e4883d1406))) (q (q (w 0x20d44dd8839072e 0x245441888430162 0xde401c870b1066 0x1bac07785f106ea) (w 0x167c02b83ee8163 0x37c41440ef8b42 0x210452e80b0826f 0x289c26540b186ea)) (q (w 0xe5c20d41438c72 0x72c2c28abc86eb 0xfbc26b832d0456 0x1614506437980ae) (w 0x3c11582a50396 0x245c1bc83a7054e 0x17cc2f6838b0c12 0x914115437980ae))))) (q (q (q (q (w 0x12444164327864e 0x1f744d0835300da 0x594154882b0f0e 0x40c05c832d08b2) (w 0xfbc26b85230a4e 0xa2402b87fd1062 0xe2c1bc884313e6 0x17b42f982bf0ffa)) (q (w 0x1b96202852286f3 0x14e42cf8379071a 0x1bae01c80b11312 0x40c19683251055) (w 0xcb614482151442 0x2af44dd85670c31 0x1adc196470b9082 0x17d4385875d0ebe))) (q (q (w 0xfbc2f686090be6 0xcb641a838b00ae 0x1c3c319876f14a5 0x1ae43ba87210ece) (w 0xca44f3882b0d66 0x20cc359c4e309fa 0x2624421832d07ce 0xf242f685f30bea)) (q (w 0x2c401c85390b3e 0x210a196c6eb106a 0xe341f088330d66 0x17d43758835065a) (w 0x17cc2cf83c90bda 0xe405889890a72 0x1ace2b885ca865b 0xe342028add107a)))) (q (q (q (w 0x18f4421437986f2 0xde4375c8350d6f 0x14e44c4859f065a 0x18e2058c0390162) (w 0x1b40af432d9296 0x1b44cb815e86f3 0x1c8603687868e1f 0x1cb62168459083e)) (q (w 0x1dfc36586bb13cd 0x17ac2d088430c72 0x1aee05888330072 0xd840b58adf1081) (w 0x1f7429386211536 0xeec53e893f105a 0x1cac251854d0ace 0x1dd43af86bf0e02))) (q (q (w 0xe5c31c87730ef2 0x20e441b87fb105e 0x1c0634888308d97 0x120c50c84630d96) (w 0x20cc297838d0926 0x124c35d85ef1086 0x1aee50c80b1071a 0x7aa29dc1c10a75)) (q (w 0x70429f41eb8376 0x8ae0de822a8a7f 0x8ba116c1bd0459 0x6ec0f7422f837a) (w 0xaa60df82a883df 0x23a365c1bf1271 0x6fc1934085810a 0x8760da821c811f))))))) (q (q (q (q (q (q (w 0x1812193c5430ad9 0x191447e456d8a8e 0xf6e1bf83da8c0b 0xf5a1ecc37f07b1) (w 0x150c2b743d786fe 0x181e2a386068adf 0xa6a301c5470c05 0x6dc14c429b836e)) (q (w 0xa5e0db82968533 0x16ca0ecc1b303b1 0x15142d845b38a8a 0x11ce1c084728b63) (w 0x76a10dc1b50435 0xdf41cf41db8366 0x14d60dc8534873f 0x14da299c1b90a65))) (q (q (w 0xe844de45378372 0x1d7628488ea8e57 0x24aa3b4c4fd14a5 0x6dc497476b8a06) (w 0xbe641082f88edf 0x28b2106c37f0419 0x143c527477386fe 0x1dde27e8a748eeb)) (q (w 0x29323bcc3811485 0x143c387477b8a06 0x1ff631f89a68e1f 0x78a475c9a11339) (w 0x194c00041e3800e 0x195632a80008ca7 0x2325c64b0001 0x193c000464d8c9a)))) (q (q (q (w 0x193e33e81c68003 0x71a33ec67f038d 0x1a0c0e3467f8d02 0x71e34281c68d03) (w 0xe12341c6cf0709 0x1b741de43858da6 0x18e63bf8638877b 0x199a1dec75f0779)) (q (w 0x1d8c39246678e86 0x1b3e3b186d88d0b 0x1a4a344c7630d11 0x1d9432546938ec6) (w 0x19f63b2867c8c97 0x1932341c7650d05 0x1d5c33f464d8eae 0x1b463ab86d08cff))) (q (q (w 0x1bca346c7410d19 0x1d0400046d38e82 0x1a063a086808003 0x19b21c2c7410709) (w 0x1c5c329466d8e2e 0x1b6638b8ada8ca7 0x1a8a34cc6bd0d31 0x1af432a46a38d7a)) (q (w 0x6ee0dd800e8cab 0x3a0e0c1c1001d 0x6fc00741bd837a 0x7260e4800e837f) (w 0x3a35ec7db001d 0x208c00746dd903a 0x3e40c800e8de7 0x742003c00703a1))))) (q (q (q (q (w 0x340e8400b8016 0x7461c18534801b 0x14da299c3830a65 0x15040e843838706) (w 0x14ce2a0853283a3 0x16fa1c1c5410705 0x18fc49945358816 0x16fe2868a588a6f)) (q (w 0x1dd238bc5091481 0x18f43bb472582fa 0x1d0e2868a6c8e83 0x34c25489990a99) (w 0x1e8441483970a5e 0xc3c17f883101de 0x188431189f30ace 0x18fc420883d105a))) (q (q (w 0x286423186bb0c76 0x124c421883908ea 0x1aee01c80b1071a 0x1aec3abc9931079) (w 0x1d7e1c784248d77 0x133c254815b0841 0x291c4c7896f1292 0x1b2a3b1ca7112ae)) (q (w 0x159431181e90652 0x17bc4f983a7122e 0x11e424983ef037a 0x1b9402b838d08ea) (w 0x14e42cf80b11312 0xdd2194c6bb0072 0x263c3734375879e 0x112c1ba88308d77)))) (q (q (q (w 0x160c2e946e5885a 0x160e2e0824d0396 0x17b23b2c10f14d5 0x20f23bac3290a76) (w 0x1dde52389490dca 0x18ec41c88331432 0x182442085231086 0xca441d838d0eea)) (q (w 0xca43bb883a8eeb 0x6943df47779072 0x18fc264882d09d2 0x1b9c42183cf131e) (w 0x2a844f986e51062 0x149c3bb8a5d1082 0x20ec41988390a46 0x1dd450c84630652))) (q (q (w 0x11d434883f08dcb 0x1b96194838d0dca 0x1b9e0058007037d 0x1b923bac33506dd) (w 0x15ac48646e58eae 0xcb41ba47778ad2 0x240435f432d8a0e 0x1f6e1b087dc8eff)) (q (w 0x1f7440cc3611051 0x208e32986a0903b 0x136247ec3370641 0x25dc252492b87c6) (w 0x414190492f8c3a 0x1dc249cc3351267 0x41c2df494b87ba 0x17bc24985f292ef)))))) (q (q (q (q (q (w 0x210c31d8840931b 0x26660af87dc932f 0x10a4212805107e5 0x46e08d821a933b) (w 0x1de434b8647099e 0x16ac01e86d91306 0x16541cc83910b5a 0x1c2420d841d0b1e)) (q (w 0x291c48e89490e72 0x14bc3fd882f106e 0x148c2168843079e 0x1b43ad421b8906) (w 0x252422c841d0f0e 0x240452383e50d7e 0x148c21688430822 0x20ca1f2c52702d6))) (q (q (w 0x20ec20883f10436 0x170210dc329071a 0x1d6e2e585d3049a 0xf9210dc21b0e01) (w 0x20c41f88833079e 0x17b430488410bea 0xca441d838d0436 0x46c323421b8d22)) (q (w 0x100436c89830d2e 0xf41cc83910472 0x163c2ca84c9099e 0x1ce4384841d0836) (w 0x20dc523891d1292 0x46e1e787fb105e 0x194c085811314c5 0x133c39383990076)))) (q (q (q (w 0x1c240e8841d0836 0x291c48e811b1292 0x20c41e787fb105e 0x120c2a4883b0bae) (w 0x1a442938523085a 0x86c23184751066 0x42e19486e5071a 0x28644cf816509ad)) (q (w 0x86e23a8a188237 0x42c10d811b0a4d 0x35c32a410b871a 0x195a08dc16101ba) (w 0x4a4266421b8686 0xcfc274810f0c6a 0xca63048ac08253 0x10b422c87210839))) (q (q (w 0x42e3ab810a87cb 0xdc2380c77f06e5 0x68c294472192a6 0x267e1ac8a9692a7) (w 0x1bea492c4631249 0x1c4d549a78caa 0x17c24d4c00b001a 0x41c0a049bd88c6)) (q (w 0x6ac0d287a10f7e 0x994390414182d6 0x15c42e585d30b52 0x19d425c8a7a8e43) (w 0x24fc1a9813693cf 0xcdc096882a826f 0x283651a836f0f7e 0x40c50bc46309ad))))) (q (q (q (q (w 0x289e1ac882a9433 0xe3441e8329132d 0x1d5c085c6e50216 0x133423887728dcb) (w 0x18ca3abc5070996 0x1b241b7499794ee 0x24be069892e945b 0xc1e183830d1351)) (q (w 0x17423bfc77f06dd 0x260413286350b52 0x10a23feca710ffa 0xeb60288003075a) (w 0x18cc3b285db0995 0x1d9c35a898f146b 0x43c19f890114e2 0x290e2ed86329483))) (q (q (w 0x10643b984b50945 0x2a140af80d701ba 0x133c48e87050cba 0x170a524ca71131e) (w 0x167c526c5a70492 0x50406889e6949f 0x1e840cc87dd08d6 0x34c25241418356)) (q (w 0x24be177892e93cf 0x297a529c3910ee5 0x295625c80d102ea 0x24bc4b4899f1051) (w 0x267e42182f70bee 0x1f743df81071491 0x1e84524c195033e 0x5ac3fd88370972)))) (q (q (q (w 0x1fec41b8a4894af 0x267c3d04a4982d6 0x5044168a571492 0x27cc418816b08d6) (w 0x16c436c873c8283 0xc9a52bc23f1493 0x20a252cc67d0e62 0x50252ec359019e)) (q (w 0x1b9441f838d0906 0x506420883d0a4e 0x13444fe8aad1355 0x19dc4a483e493fb) (w 0x5943ee806d02be 0x149c0b589f31062 0x40c29184590f0e 0x297e26984d70792))) (q (q (w 0x1e843ee806d14a9 0xde252ac1ab0332 0x5ac0ca87dd0cf6 0x1e8425c899e94c7) (w 0x5ac0818a63133f 0x298e2318a55105a 0xf9648e894d07c9 0x267c41881950fba)) (q (w 0x20b453184d90792 0x20fc52f846314aa 0x5ac4f988310dca 0x148c22c87870a4e) (w 0x5044198841107a 0x3440b68a848283 0x297e3488a14933f 0x4141bc41418282))))))))) (q (q (q (q (q (q (q (q (w 0x6643c387bf0fba 0x298e0b581ad034a 0x58a507c131141d 0xe4424f87730226) (w 0x246c4a6872d0732 0x20dc31c891d07ca 0x11643c3806d0ff6 0x7406b8a528e5b)) (q (w 0x1cb44dc896f0946 0x1fec41b895707ca 0x1cb622c878700da 0x29045428a5d1055) (w 0x1f743d0810709d2 0x28dc0cb81a90f7e 0x20fc293816b08be 0x29061c685230dca))) (q (q (w 0x5ac241846b0e59 0x20c4372883f0a4e 0xe3429188331482 0x242c3b2472d8fba) (w 0x286c1b782910d7e 0x1efc416882b1052 0x6641ae83611536 0x5ac0a98191032a)) (q (w 0x149c372883f0e5a 0xe7a372c8431066 0x1b92396c6550db6 0x40c26b46e58d22) (w 0x4145138a1a9483 0xd144cf86bf06de 0x24043ee882d0f42 0x65c0d681a90f7e)))) (q (q (q (w 0x149c0b5845f146e 0x2a520cbc38d0a46 0x40c26c41ad94c6 0x1e1c1f283790792) (w 0xf9631c891b08b2 0x2a6c0ca83611585 0x6b441683e50fba 0x240431c86bf1236)) (q (w 0x149c421819702d6 0x1a4441886e50a46 0x6b61e484d2832f 0x2534254841b08c6) (w 0xf964ab891d12de 0x2af222fc3e7149d 0x17d431146918ae2 0x13a40878a348dcb))) (q (q (w 0x65e52f8196933f 0x28d608384e90995 0x28a251bc5670b95 0x104c28d4a29879e) (w 0x263c4a284a30992 0x255c538891d12de 0x294e0ff8326949f 0x297e3378a5d8c32)) (q (w 0xd8441582911051 0x29ae2358a4e94c7 0x29b62cf83c90991 0x1e8253ac27f1351) (w 0x2a1c4144a7b8316 0x2a1e23585de94fb 0x16c2544c1371059 0x2a563178633047e))))) (q (q (q (q (w 0x27aa2d8c73b0b61 0x1cee30c862f0ace 0x255c47888430bee 0x146c2168a711302) (w 0x21044dd891d128a 0x64c5684a97907a 0x299c54b4a9d831e 0xf041df85ca952f)) (q (w 0x17441e285cc9543 0x2a9e14285d29547 0x1082554c53915b9 0x1dcc32384cd0076) (w 0xe0c25385530036 0x10bc36c89830e4e 0x263c4a689450a36 0x29c448e896f13f6))) (q (q (w 0x293c232846d12ae 0x2aa441c8ac3872e 0x161c01c8389075e 0x20fc3fd882f106e) (w 0x26ec5278463152e 0x129c00a84209597 0x10bc3bc8ad18732 0x164c28d80410862)) (q (w 0x1cdc4a68945099a 0x29c448e896f131e 0x2b2c41d83cf12ae 0x293c3fd88370b52) (w 0x14e441c4acb9376 0xe1c1d780ef1586 0x20bc41b85870162 0x20fc26284110ff6)))) (q (q (q (w 0x742561ca4f08c6 0x1042108595072e 0x1c9c56886470076 0x10c421786d91306) (w 0x25344a284cd0a36 0x24744b7898f0e6e 0x20ec1e7895714e2 0x11b42328acb1586)) (q (w 0x1fec4178837149e 0x167a527c9bb152e 0xad42b64a978a72 0x293a561c6190c3e) (w 0xb4c0ec4a4f94ce 0x154430f81f70026 0x10c42b483bd083e 0x20bc41b868d070a))) (q (q (w 0x2a22009c8f113f6 0xacc36c81c70686 0x186431881ff0ad2 0x1be423985f7120a) (w 0x16a442184ef0026 0x23c43fd882f106e 0x24744a68a711302 0x128c25380a7090e)) (q (w 0x7661cb895712de 0x7de1fe83f90835 0x1e1c01f806b0ca9 0x10b422b841f0836) (w 0x1ae3fd882f0b96 0xb4e2a4842d1405 0x106c01f80150ca9 0x1ac16943bd883e)))))) (q (q (q (q (q (w 0x129c25180a7077a 0x20bc3fd83971376 0x18642b385690dae 0x1be423988430bee) (w 0x29c0ec81f70026 0x253425184a7090e 0x255c48e896f11e2 0x21044178837072e)) (q (w 0x19ba009c9bb149e 0xc9c0e281ff0ada 0x1b6439887531586 0x1ae4ab88f10d06) (w 0x1d6c554892511ed 0x7161c383890ae6 0x128c25380a708e5 0x20ec2c7841303b3))) (q (q (w 0x20fc0e881c50072 0x71621685a91072 0x7142fb8a5d1209 0x260c39887270dee) (w 0x210c27586830db2 0x20bc41b8431085e 0x4c4dd8a4f1082 0x1cdc4ab88f112de)) (q (w 0x35c40e41c594e2 0x159c56142d381b2 0x744342855d0e9e 0x5a2193c52f1072) (w 0x15b60ac87dd0246 0x29c23983bd0df5 0x163a346c4a3094e 0x28ec29c883b035a)))) (q (q (q (w 0x1cdc4ab88f108c6 0xe3c41f883314e2 0xe42b988f6835b 0x20ec1e9858e903b) (w 0x12941698655103a 0x1b5c39381d1035a 0xe3c1c883990db2 0x20bc41b883f0d1a)) (q (w 0x255c4b788390ff6 0x24744a68a710e6e 0x27bc54d49258b52 0xdac416837b1477) (w 0x241431882e3065e 0x13bc27589250bee 0x714290816b1086 0x4c4dd8a4f1082))) (q (q (w 0x24744a28a711302 0x163c41d41c58b52 0x7641c78413103a 0x260c39386f703a2) (w 0x20bc41b84310db2 0x249641f85a91072 0x297621883910d19 0x1864416862d06e1)) (q (w 0x17442b38265050a 0x10d428b87870b96 0x23c431c86c9085a 0x23c452f4a6792ae) (w 0x1942b64a5f92ae 0x13622b6c0c902d6 0xb4c32a4a898246 0xf2454b883b07a6))))) (q (q (q (q (w 0x6b4252856d083a 0x299c2908a5f0c52 0x7440ec87bf0732 0x1cc439386f709e6) (w 0x1b6436b898300d6 0x251441c88370d06 0x253452e8833107e 0x1fec4ab896f123a)) (q (w 0x6b4252406b905e 0x10741c7856d064e 0xfe40fb87bf0a42 0x13bc278840107fa) (w 0x25bc41c883300d6 0x25144a6895711e2 0x1cc452f406b923a 0x15b420f41ad8d06))) (q (q (w 0x10c41c88521094e 0x13bc2fb87bf035a 0x20dc035884309e6 0x293c4198841105e) (w 0x255c4b780131376 0x71448e8945129a 0x4c27588428027 0x4ac1f684d88027)) (q (w 0x6b636a81d880d7 0x1be405883af0709 0x20dc25181d908c6 0x2c20e2c83f105e) (w 0x135a169c38d08ea 0xe463ee83278246 0x1b5630c8a530c39 0x1b52529c17f1535)))) (q (q (q (w 0x26aa398c6830e62 0x1c4c27c4a5d824e 0x14bc2ae44f98da2 0x4c41e47138bbe) (w 0x16d41f0859e8027 0x106c01f83da94cf 0xfe42c74ac3883e 0xa141bd4acb8802)) (q (w 0xb8c568c32f105a 0x24142fb86331496 0x146c21a87871086 0x23c44c0894502d6) (w 0x255c538891d144a 0x292e009883d1082 0xacc0ff83af14b1 0x186430e870b047e))) (q (q (w 0x1fec41b862f0c66 0xb4a11fc8391082 0x20742b98a9707c2 0x17fc0e243af91ee) (w 0x14e41d7823f071e 0x20e441f88331082 0xacc32b423f907a 0x18640ff87350b5a)) (q (w 0x19bc52f862f0c66 0x29c44c0895711e2 0x187c17a882c875f 0x172c2e88567050a) (w 0x104c2c785ad038e 0x1c9c37b81d103b2 0x17fc49286d91306 0x8fc41d83af0c02))))))) (q (q (q (q (q (q (w 0x10443fd882f106e 0x292c41e8a4f1082 0x1cdc4ab88f112de 0x10c42168a711302) (w 0x146c21a8787085e 0x8fe009891d128a 0x18cc171836b15a1 0x5ac53889810cde)) (q (w 0xebc2ff81ac875f 0x20bc41b823f072e 0x292c41e8a4f1082 0x10c44ab896f144a) (w 0x146c21a8787085e 0x4e009891d128a 0x2a9c4f787db13a9 0x210a11fc5670ba6))) (q (q (w 0x8fc30e40138026 0x28b4391423f8c32 0x2aa41c480b0875f 0x4e4dd80128e17) (w 0x84a3edc1870f7d 0xf2420e481d8062 0x48c03d8168945b 0x1e843df878701ca)) (q (w 0x5ac5708187031a 0x1ee49f882d0fba 0x39626c80530b4d 0x292e2b283c10abd) (w 0x57251bca370a99 0x1afc1b9495192a2 0x136405d847e949f 0xe2c1f08ac914bf)))) (q (q (q (w 0x2b4650985229593 0x20d256dc3bf0a45 0x2b7e1c4801315a2 0x20d2572ca130a51) (w 0x5024c9c0131326 0x4c41a899315be 0x17c4081896c8027 0xcdc474414189ae)) (q (w 0xfbc004847c9327 0x2b9e06e877295bf 0x18ca574c3970945 0x44c5734aeb8c2e) (w 0x2bb626584a90992 0x65a577c8f71071 0x2bc6291845508a2 0x2bce1c385730eb5))) (q (q (w 0x1cee4c088f10e75 0x20f257ac3c909b1 0x2a243df40138026 0x2af42e584f30b2e) (w 0x12a2390c5710e42 0x26a42ec80c714e6 0x15f4318838d0a9a 0x16a42db85b50ace)) (q (w 0x99417185d10ba6 0x2604364837106de 0x29c431c896f13f6 0x1c8441c839712ae) (w 0x2a340098411066e 0xf8404540c78fba 0x262a045c4d709b2 0x1efc35c84f3128a))))) (q (q (q (q (w 0x22c08181230642 0x17661b088290522 0x13cc0b481230f7d 0x32420f851f00ca) (w 0x24741f28949128a 0x17620b4c397148e 0x10b40b488391536 0x31e00987dd018e)) (q (w 0x24fc4168a9b0e41 0x118c19343e58fba 0x25bc27984a30f7e 0xc9e1cb8957144a) (w 0xd842908a1b075d 0x24fc216882d1536 0x12cc193883907ca 0x1f7420880c70f42))) (q (q (w 0xe2450240c78026 0x4c2ecc57b075f 0x2b4c41f8843018e 0x13cc3fe40c78fba) (w 0x2a740c7882d0f7e 0xc9c25987a10326 0x1f7420883e51072 0x17320c9c0131086)) (q (w 0xf842cb845d012e 0x15c455e816509b2 0x63c27987be812f 0x12cc4a287a10a3e) (w 0x25c41c8327123a 0x4c2088193085a 0x25e42187dd106a 0x25c2bd83af0025)))) (q (q (q (w 0x20f441a8013018e 0x12a42b68420812f 0x135c26c84630792 0x1ec0c38a0f0f7e) (w 0x25243ee893f105a 0xe5c4ab8a4712de 0x283c1d7808a818f 0x31c41c857100f6)) (q (w 0x25c41e87dd0026 0x85418f407b906a 0x20a42d482910b42 0xd741b086611056) (w 0x29c435a87dd1536 0x1a5410e408b8a7a 0x241c28f40978cfe 0x2b0c36f8982818f))) (q (q (w 0x1ee03d8832831f 0x26d420285c10b99 0x7ac26c81cb0402 0x157c1b0802d141e) (w 0x20f40c9c5710aba 0x17921d7c013064f 0x20a414883211432 0x2a6c1ae83611056)) (q (w 0x18a42c743e58fba 0x136423183c90bbe 0x13cc3df812309ae 0x1d2435a83e48adb) (w 0x20e4298895714e2 0x20ec3ee8833075e 0x1ec29f883f1086 0xebe01681ea80f7)))))) (q (q (q (q (q (w 0x15721f2c35d14c5 0x20f21d7c55f075e 0x2a0c1d746618ae2 0x1c862fa899a8d2b) (w 0x15c456084931409 0x189c16f83ae8ffb 0x1172483c55f1506 0x17342e5820714ea)) (q (w 0x183c26985971337 0x189c3fe83890716 0x15c44838ac1140a 0x16d422985ca9437) (w 0x4c2088a1a94c7 0x35c2544a1b907a 0x17ec54a4a7388de 0x191c39e898309d6))) (q (q (w 0x1bc0388a730ca6 0x106c2108431085e 0x20dc26983c9072e 0x1cf62c387fb105e) (w 0xafc00281ed05c1 0x124c30889e30afa 0x20a418186230c4e 0x12cc06480df0f42)) (q (w 0x20e41cb84a30952 0x16d42cf41ed88c6 0x18462bd838c85c3 0x210c41f81ed0e79) (w 0x252450d883d1072 0x29c4523896f1302 0x1ec41a801312ae 0x126c2ef407b9066)))) (q (q (q (w 0x1cf62bb855c83db 0x286e27584ab0a35 0x2a262318a410b7d 0x1c8619b87210c65) (w 0x134a54ac2071351 0xc3c3134a5f94be 0x26a413e882c95a7 0x2a8c132820706e6)) (q (w 0x176455e4af785c6 0xcdc1b74af98ae2 0x2bf609384d695f7 0x4c2088af91079) (w 0x2bfe19b837095f3 0xfc257cc53f15f1 0x2814310838b0926 0x159c1cb854c9603))) (q (q (w 0x14c400984111602 0x2be441c895713f6 0x1ec419883b107e 0x2be62b8890680f7) (w 0x2812580c68b03b5 0x20f2581c389078a 0x1ee03d8b0595e2 0x2c1e4ab87490bbd)) (q (w 0x152429983e50bc9 0x1b64393808b0b0e 0x255c51587490796 0x12bc235882f106e) (w 0x1ec2718a6b0956 0x1dca045c7dd107e 0x2bb426583990226 0x28ac04587050e12))))) (q (q (q (q (w 0x11ac3fd8837123a 0x138c53584ab095e 0x20d441f807b1086 0x20b41888a7a8117) (w 0x20b2535c3071352 0x2bc40454a7b94f6 0xe241c581968117 0x22e045883c95db)) (q (w 0xe4c02085ab0d99 0x15342ca858f0736 0x20f42b888390a62 0x1c244fd87370ed2) (w 0x255c538846908e2 0x20bc41b8a29123a 0xf3c41f80130ff6 0x159c03d84e31076))) (q (q (w 0x16a44cd883c88d3 0xe2c2fa860f0c5e 0x281431086270712 0x4c20889010ece) (w 0x210c234807b09c6 0x4a234c08b106a 0x1984502499b8cc2 0x2bc62348aed0026)) (q (w 0x163c2d48397146d 0x20f44fd87371426 0x20e4298895714e2 0x20ec1e7883f15e2) (w 0x11a4576807b0116 0x22e21685d280f7 0x11a63be846b15d1 0x146c4f7842d0ba1)))) (q (q (q (w 0x9fc3c3477d8a3a 0x28de21684350ba2 0x17ca4e3c9c70c65 0x14e44834ae988f6) (w 0x2bc62dd89a8920f 0x2e416e832b0551 0xcae2f882dd8572 0x134a584c0cf02b9)) (q (w 0x62c2904b0b880e 0xbfc3d0882d0966 0x286c3464b0d8606 0x18bc21689ea9437) (w 0x138c38c87670a36 0xc1c1848a7a93d7 0x179c5364a7b9352 0x2a8a536c0b108c6))) (q (q (w 0x138c5368af71476 0x2a8e03d80130c16 0x17543c3820714e9 0x1b622eac42d086a) (w 0x132425784ab0796 0x17b439384630946 0x14bc2eb85870706 0xec00b86cc94eb)) (q (w 0x11942368431085e 0x28a41ba87690842 0x1c244a684e3079e 0x29b21bac397123a) (w 0x18bc2d4883d0af6 0xdd441d8a750bea 0x27ec1cb854d0aa2 0x20e43b387050e12)))))))) (q (q (q (q (q (q (q (w 0x266c480891d12ae 0x1fec41788370ace 0x20d4271801300f6 0x1196310801286eb) (w 0x4c3138aa31079 0x18bc2d486330d7e 0x1d9c1ba84650bea 0x1c2441a84e31202)) (q (w 0x126c54f499b923a 0x18bc2d489eb0b96 0x28a441e84e30ece 0x17d44cd883b079e) (w 0x240448e894d08ca 0x210c1ba883509c6 0xe5c56c8a6686eb 0x15c42bd883905a6))) (q (q (w 0x4c41e84658ace 0x27ec03d83751066 0x14641b7499b92ae 0x36432b83bd0682) (w 0xc0c416882903aa 0x8c436b87a1061e 0x12bc25584b307ea 0x128c254838d1352)) (q (w 0xb8c23184750572 0x20dc31185ed0bde 0x20d400987fb105e 0x1ec1ba88331086) (w 0x28dc20d49eb872e 0x18bc4d485a90b12 0x15444f585f50c16 0x20e429d83970a9a)))) (q (q (q (w 0x20f42b8857d0af6 0x4c2b3899b1076 0x1afc421883500f6 0x1c144a689010ece) (w 0x266e4ab89fb123a 0x28a61c7839715dd 0x1e841878a531059 0x210c28d851f0966)) (q (w 0x18bc31985a90baa 0x188431385f50c16 0x1c643b3899b107a 0x20d4009807b1202) (w 0x2a740b445d59086 0x114c3c3806d0fba 0x16243d0840f0c62 0x107c25985150792))) (q (q (w 0x1fec417868d0836 0x20ec27587670bae 0x1efc03085f50a9a 0x16ec41a884309e6) (w 0x18241c6860b1352 0x159c1cb855113d6 0x255c4fd84650a76 0x17542be85711072)) (q (w 0x1afc48e894d0e0a 0x1ec1ba88331202 0x186009883d0af6 0x18421885130359) (w 0x20f42b88839072e 0x1c142eb882f106e 0x210c27784eb123a 0xdd400985d5106a))))) (q (q (q (q (w 0x12bc368406180f6 0x28a456181c50dc2 0x175c41788370b0e 0x5a428981c482d3) (w 0x172a0b4c5d71452 0x134c1f88b0b080a 0x20e40e583af0bce 0x286c290839714d6)) (q (w 0x175c20887fb105e 0x6b6586860b1066 0xb5416c80d90535 0xcdc1a0865703e6) (w 0x20b4118837306de 0x1a8c188830f1352 0x12cc28a86d70f42 0x2c3441481ad095e))) (q (q (w 0x175c3fd882f106e 0x253c48087190d7e 0xb8c310860b12ae 0x1840b4883d0c4e) (w 0x1c1442184eb09de 0x4c2ea891d129a 0x4e03d883506ea 0x7641cb89250b95)) (q (w 0x10c428983850df2 0x18441e8013085a 0x1c1439b84eb09de 0x20dc48e8a710baa) (w 0x210c41a85d7105e 0x262009c07b06ea 0x16dc54a406180ba 0x189a03dc5cb0ba6)))) (q (q (q (w 0x2ae42f6416985c6 0x4e5828012835b 0x267a0e2c3c90ebd 0x7142644375867e) (w 0x103e4ba89590946 0x155422f838b14bd 0xf9c3b884250ae2 0x40c0b3899888cb)) (q (w 0x25d4251846309ba 0x147439187191236 0x10b40e2416780ca 0x1c2428d84a30992) (w 0x240448e87190e0a 0x26620e2c0131062 0x7122c4c065010a 0x283c4cc45d588d6))) (q (q (w 0x128c23184dd0206 0x109c556838f00ca 0x92411545e7884a 0x1d7e30786228da3) (w 0x9f613e83071352 0x9ae135867d0d35 0x26aa33ec4930719 0xf6234dc07f00f2)) (q (w 0x2a3236fc9830dbe 0xe3c2548155027e 0x1e1a492c425084e 0x20b40a3818d00ba) (w 0x1efc1878a7b018a 0xcbc09e86231446 0x18bc31a838d0bea 0x5ac08188431606)))))) (q (q (q (q (q (w 0xfec1fb851f124a 0x20dc2c386df07ea 0x20fc2358831105e 0x206209ec0430792) (w 0x28c3ee864701c2 0xe3c03284a90236 0x20bc2128427124a 0x28e00988310ff6)) (q (w 0x19843138b0d0d29 0x159c1ce854c9033 0x17d405486210c8e 0x249629885df0bca) (w 0x10b449288191071 0xf344c186d70146 0x20dc09e883b0a7e 0x12bc00987fb105e))) (q (q (w 0x24043b387190956 0x1d244fd87050cba 0x175425987a112ae 0x132426580430792) (w 0x20fc235891d0e12 0xa440bf86a48147 0xc3c414882d027b 0x17942fa8623161a)) (q (w 0x28c41a43cd8bbe 0x1a9624989148147 0xe842328621140a 0x279a232c3e7084a) (w 0x155421548198966 0x270422f86210d36 0x1ff41c5849308ee 0xf9c232891514be)))) (q (q (q (w 0x28c41980131062 0x189c181869488cb 0x12cc330c7a10cc2 0x28945708660924b) (w 0x11dc34d4661924a 0x24962138a5f09a6 0x20d4232853f0cc1 0xe2c3ad883c88cb)) (q (w 0xe2452f4661940a 0x2a424acc3e70ee2 0x26fc1c689998d4a 0x9244ac840b1606) (w 0x14f41f3859f0b4e 0x289431581ec92b3 0x9f4416813f06e2 0x16a41c685d104ca))) (q (q (w 0x20f42c785d90afa 0x109421483c907ba 0x19842b3854d071e 0x14c400988311086) (w 0x1d244fd89010d7e 0x20ec538873712ae 0x20cc41c8959107e 0x20a20f6c0131062)) (q (w 0x2c3441685e1027a 0x18843138ad30bea 0xf3424d854d0ace 0x147c28d8ae10f42) (w 0x27ec3a481ed085a 0x14c448089570e32 0x119441c89591076 0x4c41880a31066))))) (q (q (q (q (w 0xe7a051c83f106a 0x7625284a3003a 0x28c41a89bb0ba9 0x1c7209ec833107e) (w 0x109a0f6c71b0e76 0xfac2d3804f809e 0x2b1c4928786879b 0x1094213838f02ce)) (q (w 0x2abc0b3c0131062 0x4c41883e71376 0x4f60518835027a 0x27f2170c3df05c1) (w 0x245426c84658176 0x162448f462b87ce 0x118c08180bb0946 0x19861f3891509b2))) (q (q (w 0x59c2eac5d51065 0x24440f54167907e 0x10a41028025027e 0x1f6a39dc5650aba) (w 0x4dc26b882d024e 0x128c25389ab08c6 0x1c1439d838f074e 0x4c4188a25123a)) (q (w 0x20c40b383e90baa 0x20fc29f85d50026 0x17562fb863282cf 0x20d44dd8aaf02cd) (w 0x14720b3c13d0146 0x1df449f47db91f6 0x4fc2c7882d0b52 0x20ec21284290792)))) (q (q (q (w 0x1b3247dc51b085a 0x163c2c883f7008a 0x159c2b485cb0b52 0x1534233846f0036) (w 0xe3c2a984a3094e 0x146c216883d11f6 0x20bc41b89bb144a 0x14c400988310ff6)) (q (w 0x247438289010e32 0x29c439b895713f6 0x20fc41d88411072 0x28c41a813d02ce) (w 0x15ac0ea854e8147 0x59e06f8160827b 0x1c4e251838f0e25 0x109a47dc2ad0edd))) (q (q (w 0x11e41c649118792 0xe844d580b1123f 0x2a644164959874e 0x180a1b0c35306c2) (w 0x1a6a301c6d90ea6 0x1234301475388f6 0xfac213499b856e 0x17b24cfc69b1356)) (q (w 0x266c31749bf8c12 0xe8c4cf499b8c6a 0x112634d84490852 0x76a071c0e301f1) (w 0x267e16b82d501c2 0x275a4f3c4070b95 0x15ec3ad49d78882 0x241a4f5c38d088e))))))) (q (q (w 0xe1c56749078ae2 0x189c305807a93fb 0x4fc28e407b8c42 0x103c1c787190852) (w 0x9f441686fd0946 0xe3423185d11066 0x15f4058803905a6 0x241c4fe807b0af6)) (q (w 0x129406f8a7c881f 0x18243648975148a 0x1c6456384631066 0x2c4169838d0e46) (w 0x1104223851b0f0e 0x20c4207842d089e 0x40f8026 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(9,95666102321231),(14,846849518089057878094476066888),(26,900821639964467334),(28,1094505017351143598),(39,936862535503929483),(48,53199119357155448965939336),(53,129207314391179),(61,75264598474127207351058606),(66,113810124980367),(68,864778549227216960),(69,132506721845329),(71,851278747542053002),(75,262473513392650549699564290058),(81,8929233033658056294492),(88,1094503916161794222),(99,4722803383716721328160),(113,5903674260050381267080),(114,1058470171944501387),(119,8707921672962785788108),(133,1094498418201002158),(141,8296213658008196325213164938575882),(146,707150362641645626),(148,316950432973840415854866948125),(155,12953436183),(158,13208413748962376736809),(159,7637735751472508313633),(160,94909679945351480543248443),(161,4722789871818260496410),(179,10551960978765553852430),(180,16712007737),(199,3724368744495445259213762556098501381221564482),(201,616566985978867840577044856991),(203,1013422079767593088),(206,725165861937872960),(214,1099011914909565140),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(226,430841822876631743046754173010),(227,14905419600110310195234),(228,95117554827398),(232,194621209362531),(236,846853145309238580850943754310),(237,1324114368224616454),(241,71637378225854510466957447),(245,819750800968704134),(246,7160287340056840762405949471948888),(247,1035927981128999046),(251,12322848430735546228806),(262,262466865186225991416331452422),(269,1012672734756945604285477224482),(270,1342130966025822218),(274,1058439931279917086),(276,8966176068551625236614),(277,837765199746654346),(278,1053944579064430763),(279,1053944578930204810),(287,511824727061636514161089269794273822965793),(288,133056142303399),(309,30225064172449968842620944),(318,75264524561027029511028904),(323,7084382987553988771984),(331,11289668611578937106450),(332,11289920813158069854226),(333,11289920815357093109778),(339,1094477525801844870),(340,837769598330101906),(361,8966176086145489240238),(366,12416606363),(368,1085496717980852429),(380,614054529363309102598229131288),(387,1121502422503899308),(403,75264266387692935630405791),(404,1121529914053157077),(405,1099011913835552923),(406,4722848424660730249295),(432,100616991678497),(442,63145348290971402350547985950191345693),(444,86441664446133808216096785),(449,194621209395299),(450,14794739153262386675778),(456,986403778793283614),(463,12027736546106405347334),(469,72846340956976084891861126),(470,8486439136441965019275),(471,8560329705972183711912),(478,67963555842068352477073370509482319890),(483,8892371089404626256008),(486,1058470171206344843),(491,12175256455500821782538),(492,12175328513094859710474),(493,12175328519691929477130),(498,95668182868019),(504,1053962723422486732),(513,2842911),(519,338961617642269275320673345764512091570264),(548,8670902070278951682193),(559,8855495625552529318092),(562,8080624278169261031579),(564,38689869442727531560763471),(569,12470512453668838203410),(584,2535533952831065964220534805897230),(635,2028478672963555933725056765018140),(636,2515266406971510306941989988876316),(665,194620672491619),(666,1067481768574460076),(667,11806479192865622130736),(669,15705358563),(670,16242229475),(671,16242262243),(677,3547447),(685,1396146674501828639),(694,503678055052076747761843985121332245045341),(695,1621361843598065704),(705,614091106010991057466671333576),(708,708164270802527116120000036890),(728,1783485382936592428),(729,1639378441399271468),(735,1288059732145463322),(746,114852675792889122835365948),(748,136905439977673),(755,56830298131232406931857391168057442336),(769,2434178864865468816033824912195636),(770,12986944725439260139551),(771,13724936103172250435636),(776,1121528814004502732),(789,1058466322915647662),(796,28992077918),(803,14351864145614343323654),(804,1035941727305842822),(805,14499438098204019736582),(806,14647012050793696149510),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,13909421561056567459900),(813,3481959),(814,3514655),(815,3547451),(816,6937292257183815031111737722732576),(819,3481873),(822,3318043),(823,4722911482202540408888),(824,3383583),(828,9150593972441799458873),(829,19261292638),(830,134704336044232),(831,14647165183078376472610),(832,14794739135668052885538),(833,14499591248083033849922),(834,3187043),(835,15033679967),(836,3186983),(838,3813882065134348640283395877810807422956617762),(840,9187564043226314293448),(841,3186987),(842,9187523510829667762350),(844,3350827),(845,932340790176391311),(846,3186995),(849,3350835),(850,1103511116020621519),(852,136905574064321),(854,4722789852024635015190),(855,11548112178695171801122),(857,1121528814205984976),(858,3416379),(859,11677999201),(861,2842959),(862,711649014735487006),(868,3547457),(869,837771247731761298),(870,2028448957264014187361744988487686),(871,3187015),(872,1067455377946534026),(873,3285329),(874,931039717589282765552942252104),(875,15052993570294320398402),(876,14942313105852063088706),(878,131951194357894),(879,2150183031385254387290908018622474),(882,16711614581),(883,810746350761476242),(885,15033811073),(886,100616991907901),(889,1116972981198831736),(891,3187027),(896,4722789856972504432672),(898,3514711),(900,3514715),(901,9150679564477508763822),(903,24181431293125797785845777),(905,7505338374464209712859844925128786),(907,27808651491856696322809878),(911,4722789854223926706202),(912,7708108006273132604969962017611808),(914,38689205292378633242099729),(917,1085494517682479240),(918,2068998919981883390543564107759622),(920,511805949951482802665146345362475541135426),(923,3416427),(924,3481963),(925,571996610133431802201134342177),(926,1121523315976511686),(928,563003285842886688),(929,576509135513116703),(930,3121523),(931,3416435),(932,3449203),(937,73450324165866339653787791),(939,470969905499487010437540806338517494087686),(941,1085496168627699916),(942,10551947470165694996502),(943,136903493353653),(945,316941063171495054180040097823),(946,11585118278274758623261),(948,12765709902292852490266),(949,86441775180659589822799886),(950,16616688732438838669006218255830958086),(951,282280554095039643588122443794),(952,1035942277397692616),(953,2028466290842674116885172300431366),(954,96718788228419618752167965),(955,20106703344301110340738612848971055138),(956,247615513981974117185715519494),(957,316941969755170267668999782422),(958,58490920459611069998995791778102837279),(959,4722789856972772933664),(1005,113945981302062516437450784),(1022,1121529364297343187),(1024,819735405792378934),(1026,837749804301860922),(1028,864771402066083904),(1031,981864992377716826),(1033,1008886590141939808),(1036,12618009847263738126361),(1038,70124486732194071539032209),(1041,11326598117525976858630),(1043,98967590600828),(1136,196819561537603),(1137,196819561537571),(1138,113813011112078),(1139,2629919),(1140,4722789856972772868128),(1141,510083890288261363375001485326),(1142,5801383230797183359292692140400662),(1143,932357836364963985),(1144,3449209),(1145,3088705),(1146,8264979067335235330075),(1147,1094503917638443206),(1148,103670111835338168452448288),(1149,282280554205729115229634494482),(1150,11585118263981107462170),(1151,2892063),(1152,27717009502),(1153,316949223900419807795522879510),(1154,38690238458685344117882936),(1155,9187573055923731357870),(1156,4722803383716452892704),(1157,3383611),(1158,2028448957264014187371642338213922),(1159,1914086473058533414),(1160,114363101986891),(1161,4722911475605470642232),(1162,129207314825423),(1163,9150666051479267770566),(1164,116562259992721),(1165,3547423),(1166,28723642462),(1167,1094490721619607699),(1168,86441775180659589822996511),(1169,1080949676838461499),(1170,73148092697451885357285521),(1171,6490910862178492698276088439570464),(1172,86441664500191847218667534),(1173,120410281820299),(1174,1008885485730537503),(1175,316949224343168704756314464281),(1176,11437526296992653131814),(1177,11584825526706189361181),(1178,136355885252793),(1179,14020088512500382261301),(1180,11584848044704326213661),(1181,2629947),(1182,309514328670813196232205615135),(1183,1581086),(1184,5940563246797531381790),(1185,3088699),(1186,3514721),(1187,2892097),(1188,3481935),(1189,8486488676587890385096),(1190,3514703),(1191,3449143),(1192,2596388618048186500197491214073878),(1193,123709018054801),(1194,14631026783),(1195,28186771550),(1196,601709892007925292405209022602),(1197,2892123),(1198,2842939),(1199,2580767),(1200,123153960140865),(1201,123709286916303),(1202,13825720415),(1203,3383607),(1204,36574286084320138514333728),(1205,2629943),(1206,1414228693312036890),(1207,3449175),(1208,2810143),(1209,28413003703170326669246486),(1210,3383639),(1211,10551947467966671740957),(1212,1292563883072307222),(1213,108207347069405839422177310),(1214,1117015865104736310),(1215,2892119),(1216,3416445),(1217,14315123807345938333762),(1218,52593955417020788816224287),(1219,18136064257745605194104854),(1220,1094504467595583658),(1221,12987084341976316379168),(1222,133605831123122),(1223,3416411),(1224,136352327803005),(1225,38690238337060664039047200),(1226,2744607),(1227,4722929496601049923644),(1228,616566986089566315569118585039),(1229,4237315833064303522959802078134545244209348674),(1230,8634058125577939419334),(1231,93702598165047054264844328),(1232,113261375897695),(1233,120410617798795),(1234,85766269542459),(1235,12507189738243388162054),(1236,98967724851368),(1237,95667310641286),(1238,8633787858466026315806),(1239,8929278060856559296542),(1240,8634085096041432768608),(1241,8670987641972487217325),(1242,132505111175335),(1243,9150670557827942449320),(1244,4722789838828884639758),(1245,136351119581273),(1246,134156727500883),(1247,1121529913046376658),(1248,1080987070167130256),(1249,1040445877024571527),(1250,3383667),(1251,316950433268979299540374323232),(1252,3039543),(1253,2028404384168011861222355525255174),(1254,1116979576859156510),(1255,936862532081139847),(1256,13651153631026661179442),(1257,1116976274834137143),(1258,864791195691196473),(1259,132505379938511),(1260,14020592919508079575100),(1261,1058466322848465038),(1262,129207784038539),(1263,7084261359569871495198),(1264,11585073225236054728730),(1265,134706416476306),(1266,1085481323140268174),(1267,1085495067505434827),(1268,1950091627960090666),(1269,9187564044874642219212),(1270,132506722107441),(1271,8892127876326069903391),(1272,927808051544481870),(1273,16175079631),(1274,1058466323049865370),(1275,9150449786876590481433),(1276,12886204480),(1277,3449191),(1278,1058472370229600461),(1279,7084252354570109820987),(1280,12885426206),(1281,9150670557827942711496),(1282,136905439903956),(1283,8634112159971199967296),(1284,1121530463741853896),(1285,1914089222441615402),(1286,6490913343499733752652221431349280),(1288,113813010128967),(1289,132506252378321),(1290,13825851487),(1291,14698102867),(1292,14697521179),(1294,12885958753),(1295,129207314784410),(1296,133605361361050),(1297,16712106153),(1298,4722803383716721393696),(1299,12282347578),(1301,563003285842837578),(1302,12323339323644752551950),(1303,127007620407462),(1304,1099011915513651410),(1305,232749654376493142173167042574),(1306,104576695506072249255059485),(1308,2596457946921700691196017059119164),(1309,72844311562878562106581025),(1310,109412682498185),(1311,1121528813870252208),(1312,14698561563),(1313,940873120095320660024565923891),(1314,792356889777709191284121665566),(1315,28455207006),(1316,269902968788159846498022473772),(1317,127008761258150),(1318,8855504637700056121546),(1319,15200693613226860347424),(1320,86441664356061815668711446),(1322,4564020058271003551989583638552593),(1323,269902968788159846498022473789),(1324,259998239548003133278107533346),(1325,2515308503280075497729613917339700),(1326,8080457616942011859078),(1327,133055605539018),(1328,28413003703182971120115738),(1329,1085496718383489169),(1330,871548476862227118711013711904),(1331,1085496717980950733),(1332,783713206245531681),(1335,38689094625413994817773590),(1336,27918336094),(1337,12618090912056225292307),(1339,25569525854),(1340,4722929496601989464156),(1343,130307229122760),(1344,136905573720243),(1345,136904701657257),(1346,4722789838828884672534),(1347,1666395641519816795),(1348,10552523944113681465375),(1349,2596457946921811371646164121616409),(1351,15101075609),(1353,13208990287230585815110),(1355,1094504467595583690),(1357,95665900724254),(1360,132506990485703),(1362,1099011914909294775),(1363,1085495067505336465),(1364,9150679564477508780242),(1365,4722789853673566847002),(1366,114363102478471),(1367,7711315536895518933080),(1368,123709085573294),(1369,1121523315976364201),(1370,8043708269824413597895),(1371,119860996235443),(1373,8560329705973794537671),(1374,1044962122311254216),(1375,1040455772629418119),(1376,136905574195431),(1378,936862535235461255),(1379,95664021446673),(1380,133056679338189),(1381,1630361895557636173),(1382,15101231311),(1384,16175079636),(1385,136904768495769),(1386,14020628948305098539068),(1387,14020628948305098670172),(1389,15101141191),(1390,1117026313418997970),(1391,8043735295270669877451),(1392,95664021446681),(1393,891425031574011810672575840326),(1394,132506252378272),(1395,16617195854583186365523331486006304786),(1396,1094498968963268755),(1397,940873120095347681622732800057),(1398,123709353738368),(1400,8892398109351713554600),(1401,1085496168560591049),(1402,14698102859),(1404,1121528813870399662),(1405,96718788498638895130804256),(1406,120410617389203),(1407,96718788498638895130738720),(1408,1765467131706925062),(1409,136905439715529),(1411,4722888963654916227154),(1412,86441664338047417159204889),(1413,130306826453197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6c305820715e1 0x2b0431385cb0ba6 0x2b540d646fd8ae2 0x252c203877d1536) (w 0x283e1c3838b0ee2 0xeb41f984750bd9 0x27ac1c486090ee2 0x1c643b38a0f075b)) (q (w 0x103c37e853b1202 0x2abc42180131062 0x103e41e80a3106a 0x1b241b98a3b06d9) (w 0x188c416871105c6 0xf24132827d0992 0x118c2e888330c12 0xe4169838d0ee2))) (q (q (w 0x1ec2bd857d0162 0x4c418890713fa 0x45c0eb865480f7 0x18cc3768a9b1052) (w 0x159c2a881ad0bea 0x13342e5846d0936 0x20cc1e484070992 0xfd44a587710dae)) (q (w 0x20bc41b83870716 0x20e425584af0ff6 0x1d9c38489fb075a 0x14ec480891d12ae) (w 0x2104421807b0dfa 0x191a03dc0131062 0x1a432783ad8152 0xd0413482d70076)))) (q (q (q (w 0x8c406f85bf02c2 0x26a4522836f06e6 0x246c2a58829105a 0xc0c18783090d92) (w 0x188c511872305c6 0xe3456386090a3e 0x113c22084470f0e 0x12cc3d0807b085a)) (q (w 0x20bc41b8843081e 0x20c405188350ff6 0x1ee41e88410026 0x103e4d580250ac9) (w 0x2c0228fc0df0eb9 0x101c2c146ed83e6 0x11e420784288b07 0xb841e6838d12b2))) (q (q (w 0xe450180b10a72 0xb4c0e28832881f 0x2c4231840f0882 0x18544dd80131062) (w 0x49c12989848163 0x101c05f899d0b82 0xa140b985d10f7e 0x1a6c040882d0fba)) (q (w 0x7162148425027e 0x155454d89d90b95 0x17d425385ed01be 0x1c6c0f689751302) (w 0x2b5a0f6c38f0e32 0x16a437f85ed1302 0x2a9c3be84a70aaa 0xb4e1c7893f026e))))) (q (q (q (q (w 0x2b1c3c38659047d 0x15544f3875a847f 0x2a6c11f85f50bda 0x20b409f817f084e) (w 0x1e1c42181ed05a6 0x7b61b08829158e 0x18d4171832f06f5 0x1df42b385a90c3e)) (q (w 0x8fe49f8aa7050a 0x2a6c2b389ed06d9 0x20b44ea817f0c3e 0x260438e8759047e) (w 0x1bfc4b789750d92 0x7b423184a30e0e 0x1e1c3d081c5071e 0x5ac563836115c2))) (q (q (w 0x26ec0098831144a 0x71642180b10c2a 0x1dc40f6c5831405 0x18540098831038a) (w 0x285c41940b18162 0x20ac28f84a50206 0xd4449f81370b7e 0x2c20e2c3531052)) (q (w 0x2c630a89bb155e 0x8fe30a89bb1449 0x464266840302c5 0x20cc1a881371056) (w 0xf241f3882d0fba 0x1094032813f0102 0x20656387870852 0x26a43ee80c101c5)))) (q (q (q (w 0xeac2db89ef0506 0x1404083c11542 0x5ac22383890892 0x2b843d080330e56) (w 0x2672040cac70f0e 0xf0456e84290ea6 0x1cac040875b0a76 0x2b843c387a10066)) (q (w 0x111c1c48387158e 0x28c41a80b1047e 0x18540098831107a 0x159c3ad407b80f6) (w 0x109c1c783dd0a9a 0xe9c21540818852 0x246c4ba86608147 0x20d429087230e32))) (q (q (w 0x4c418862b085a 0x169c2db822a8163 0x26ec560853d0b3e 0x4b409586a50162) (w 0x110422384d9071a 0x13cc3df862b07ce 0x20d403d84e31066 0x2be2060c0131062)) (q (w 0xee439840e38a7e 0x1c643ac85210c32 0x268c52e84d6826f 0x157438983a708c6) (w 0x135a09fc6190ace 0x57c4d5810308ee 0x15cc0328025071a 0x8fe2ae84290aca)))))) (q (q (q (q (q (w 0x128c4d5846315f9 0xf7411f838f074e 0x148421685e707d2 0x1efc09f8761128a) (w 0x20c4271883309e6 0x27144ba86710026 0x13bc2a485f7026e 0x20bc41a807b09d6)) (q (w 0x14fc0718841106e 0x20fc41e88430182 0x191c1dc898281c7 0x374250803d0a9a) (w 0x135c0818a8502be 0x17842ef80ad08c6 0xf242ca858f0c52 0x27ec290842d0bce))) (q (q (w 0x197438287370e8e 0x247453889570e32 0x38c41c85311202 0x13ac3fd882f106e) (w 0x1ec271883309de 0x20ec0098831106a 0x20fc41e88430182 0x2a1401d83ac81c7)) (q (w 0x127c1ce85e51372 0x1d1c4fd8ae30936 0x20e42988a7112ae 0x260c36c873315f2) (w 0x38c25889bb095e 0x20f4060883b0a7e 0x13ac3fd882f106e 0x20fc41a807b09de)))) (q (q (q (w 0x8642ca40c19086 0x27141f285e281c7 0x64c42085f7026e 0x14fc41788370a92) (w 0xf9c26b8463107a 0x20c4419812309b2 0x20fc06087dd0026 0x13ac27784f30f7e)) (q (w 0x20d4421807b09c6 0x1cdc3a3856c827f 0xf9c41d853114e2 0x13cc3df812309b2) (w 0x20d403d84e31066 0x26ea0c9c0131062 0x64c41c813f064e 0x48c26c83e70a7e))) (q (q (w 0x1efc41f80c10fba 0x210c271883309e6 0x4c418883500f6 0x4fe23d8afc8183) (w 0x111c2b98ac50ac5 0x11d44d5838d074e 0x136426b83e907ba 0x17d43168140847f)) (q (w 0x1ad42b88841026e 0x9433986710ac6 0x20dc21484650b12 0x20ac0818549105e) (w 0x4ac4d583a7025a 0x13ac277883d047e 0x13cc3df80c1027e 0x20d442184e31066))))) (q (q (q (q (w 0x4de009883100f6 0x1a7c19082ad0531 0x20b40008337141a 0x25d40af81c500ce) (w 0x35c364891b0cbe 0x1e1c391871901be 0x10b422785210ef6 0x26ac3ee8011026e)) (q (w 0x4b409581231056 0x20bc41e823f0206 0x30409f85d70ff6 0x13cc3df80131062) (w 0x20d442184e31066 0x454513413780f6 0x1f7406f811b1052 0x1b5c03280850b12))) (q (q (w 0x128c1c783950852 0x1fec4178837094a 0xa2401e8aaa8283 0xe3437c898d0002) (w 0xe3c1d180a703b2 0x1f74214815d02be 0x4b409185891056 0x50423184d70206)) (q (w 0xfa41ee89ab0022 0x1c14290842d0bce 0x240448e87190cba 0x4dc41c80b10a76) (w 0x13bc27587fb105e 0x20c4060813f0bae 0x20cc27987bf0026 0x1ec41a884309c6)))) (q (q (q (w 0x11d44f5883c8163 0x136426b83e707ba 0xa6209bc0131062 0xf419283230676) (w 0x37c06b815f0caa 0x29c4542865d0d6a 0x1f7400886a3123a 0x4ac091882b1356)) (q (w 0x1b5c09b8103025a 0x4fc05889bb095e 0x20cc3df80c10bae 0x138c27984eb09de) (w 0x1fec41788371086 0x1d2a058c07b106a 0xc4431340c18e0a 0xe8439e41238af2))) (q (q (w 0x15d44da855e826f 0xe3423b8afc8283 0x24941f483dd1356 0x1cec56383a70f0e) (w 0x20f4579862b0a7e 0x2c427987bf0c56 0x1ec42184e31066 0x7160098831106a)) (q (w 0x1a6c2c7812715e9 0x1cdc2e880810b52 0x255c53889ef13f6 0x20f40c985310fba) (w 0x18ac0e2883b1072 0x1efc5638787107e 0x210c271883309e6 0x20c441a80b100f6))))))) (q (q (q (q (q (q (w 0x113c41e40818026 0x20c456387870102 0x20641a80b10026 0x21634d808514d1) (w 0x27c23a89ef0721 0x26ac1d18021071a 0x109c21483e907ba 0x1e1c0b5883d089e)) (q (w 0x20409f8085158e 0x13cc3df80131062 0x1ec42184e31066 0x129203dc8350162) (w 0x11ac251408188d6 0x2c62fb8968810b 0x5820c9c5d70bb1 0x5ac0cc87dd01a2))) (q (q (w 0x20c45768acc838b 0x1baa009c07b0026 0x8fe009807b8a46 0xe6c1c9898f0ead) (w 0x41c1bc870f0ce6 0x6943ee87bf09d2 0x1fec41b816b0332 0x696009863f105a)) (q (w 0x20cc2b888390a4e 0x284c241842d1062 0x11643c3863b1082 0x1154228810b107e) (w 0x210c41e86eb047e 0x14fc34a42858026 0x17340d285b71072 0xc1c17f827d0a4e)))) (q (q (q (w 0x20b441e8627061a 0x18ec42084830c7e 0x1e1c142883f0026 0x114422c84550216) (w 0x20f411f842d1426 0x1bac41888331086 0xddc313410b8026 0x9f632f8322834b)) (q (w 0x8fa142c6b70025 0xa1441a810b1562 0x3441cb88ea8217 0x692142c7dd1062) (w 0x1b414288390ae2 0x6640d587dd0f42 0x11643c3852702d6 0x18fc41a883d105a))) (q (q (w 0x20c400988430c7a 0x28b20d2c23f085a 0x118c33b84d31292 0x1e842168a55038a) (w 0x6643ee806d0356 0x190c416810b0a4e 0x20f422c87871062 0x21043208835047e)) (q (w 0x1ea085c013034a 0x42c35b88351562 0x102403140138026 0x42e08784ca80f7) (w 0x6ea0ccc539122d 0x216a0d2c029016e 0x14e42d341c585ee 0x44408a8654847f))))) (q (q (q (q (w 0xbcc1a0836e850b 0xdbc15a86328533 0xbc41b742d38682 0xf7c47742ff8662) (w 0x340058800860f 0xd8c414430d800e 0xcee043842a864f 0x9021a8c3270fbd)) (q (w 0x2ec26942418bae 0xd5c3ef436189b2 0x77c2af4377908e 0xe4e19b80b08723) (w 0x24721cdc44d0a51 0x82451e439d8c8a 0x5421d5c09b013a 0x7ba057c14d015e))) (q (q (w 0x14e452641ef840a 0x182c2f743ad952e 0x93c03143e5853e 0x1ef2031c1490296) (w 0x74c2b24185830a 0x103e14885e08813 0x1b821e6c40b0799 0x74c48144498cfe)) (q (w 0x11562ae85650ace 0x11960e58271136d 0x6fa24dc40508b9 0xafc15440b5816a) (w 0x18c20dfc5f30bda 0xd8c34344a18b5a 0x159410281ea8a53 0x60c1b841eb8aba)))) (q (q (q (w 0x14a441a456d866a 0x169c368859e8a53 0x14a627f85288b07 0x16922c4c2910bc5) (w 0x178a2ecc3c90b52 0xa4416a45e78e8e 0x9401385648c53 0x196621689108c57)) (q (w 0x10a21d1c3a313c9 0x111e223875b0782 0x1782330c5710abd 0x101c2d346878a62) (w 0x2684009469b8b42 0x1ade06f84a48d4b 0x21e43f1817d0f19 0x1f9c08287c68da3))) (q (q (w 0x4143e846e190c2 0x1682375c86d0fe6 0xea40f546f98b6e 0xe237ec3ef0006) (w 0x1b2c11085a106b6 0x288c31182b90dce 0xe62f785ed017a 0x1a9237fc0df1465)) (q (w 0x6b422f835d06b6 0x17bc2f680bd0d96 0x1be434d80390712 0xae437386cb0442) (w 0x17b405e8a230c46 0x27a431c40398bde 0x1c4024221866e 0x1af21aec00d0016)))))) (q (q (q (q (q (w 0x1a9600680070016 0x1c005800d1011 0x174c20585c08e1f 0x1f6c30e47138b9a) (w 0x1cae52583a88e37 0x21f2398c5390ac9 0x14e42af473b872e 0x1d4e1c785648e7b)) (q (w 0x106a3abca130ba5 0x27c444c475b879e 0x1e1e47c80808efb 0x1de23d0c53110a5) (w 0x26f21e5c3d10796 0x92435243d18bea 0x9d413886a48f7f 0x1fee10f86f88fb7))) (q (q (w 0x1732400c38b08b9 0xf3c266482b8ae2 0x20ce22b838c9063 0x1f72096c12d09ad) (w 0x2a042f74837843e 0xe241cc5970072 0x1fa241dc539154a 0x4b428e883d89c6)) (q (w 0x1d843f087bd128a 0x25a430e8337068a 0x4b60c582f70c76 0x77c15480090b05) (w 0x8a4352876183c2 0x14e42f685f30c16 0x157c0ef87dc9083 0x182c421c6a50af2)))) (q (q (q (w 0x14e41e648eb8a72 0xfac1d683eb152e 0x17bc56080bd0d7a 0xf361d3853911d6) (w 0x2a5c35e83df123d 0xe9c1e682490446 0x11e435e43cd8742 0x169c34d83eb071a)) (q (w 0xe841d38539079a 0x23ae2bc855e879b 0x2a5c2dc88410d4a 0x182c1c6869b07be) (w 0x14e41e685ed0c12 0x1fca1e6c3a1074e 0x1f722dcc53905c2 0x23e62d388ef844e))) (q (q (w 0x14e423c86bd07d6 0x15d43b0855e9207 0xeb412482290d4a 0x1d8629c8a970b4e) (w 0x159c3b289430c31 0x91c0a783af0f7a 0xa24115808f0396 0x173a047c7e10c76)) (q (w 0x1fec3ed86a50aea 0x1a92047c59b011e 0x12c404786f90282 0x23e1f589f30fd6) (w 0x94c128814f0f79 0x1fe42d485c30252 0x87c2c283ae8283 0x130409642478396))))) (q (q (q (q (w 0xd543ce87eb0fc6 0x83c10880fd0a46 0x1a9411581df0abe 0x23c0a08989048e) (w 0x2d415280b90fc2 0x108c1f586bd054e 0x1fe431d87610792 0x183424b87e912aa)) (q (w 0x240c2f689150bea 0x1fdc2dc838d131a 0x14e41d383a1079a 0x8ac0ef872a811f) (w 0x15c04785390d4a 0xebc1e083a8816b 0xa9405a81cb043e 0x23c29c80050542))) (q (q (w 0x72c1af822a816b 0xe2c55b8adc825b 0x14e4047805707de 0x84641b86a48283) (w 0x17b430682a9025a 0x5041f0838d08ea 0x14e405a86bd074a 0xc5411240b580ae)) (q (w 0x1423e40b5816a 0xe341f0812d8752 0x3bc23d86bc8283 0x26340a08387074a) (w 0x166c02b80b50be6 0x1af205ac08f0a72 0x2b7c123c47b07da 0xe241d28add054f)))) (q (q (q (w 0x14e405a869b011e 0xe9e00283a8862b 0x2af40e586f90b09 0x18341d386bd03c6) (w 0x23c1f684750bda 0x1a6c18a838d0b42 0xc5455a8539016a 0x23c29c80b50d36)) (q (w 0xc5629c88f9016b 0x4b629c812d15b9 0x1fac3f184e31515 0x1e74291835505de) (w 0x1f8411587df01fa 0xa7c14e82b9057a 0xeb40f1863b0b8a 0x2a5c12485a90ff2))) (q (q (w 0x14e44c6838b0b4e 0xea4010802b025a 0x14e43f48315157a 0x8605a87f7011e) (w 0x11d42f6860d03c5 0x299c3f9412d8716 0x23c1d4812d071a 0x2d42d38a970492)) (q (w 0x136a010c0210a72 0x4b623d85f30172 0x160a0f1c4b9125d 0x24bc3ef81e506b2) (w 0x2cc07e879d0972 0x24d431d8463034a 0x6b42fa87f915ba 0x259418a86bd025a)))))))) (q (q (q (q (q (q (q (w 0xe241d283c31496 0x14e43fb80b50042 0x9244214021811e 0xe941538a970b4e) (w 0x18240478539070e 0x1efa059c0210c16 0x2af434d8a970af2 0x14e4059838d0282)) (q (w 0x843058609011e 0x157c01688408167 0x2a5c12486a50af2 0x1af205ac0210a72) (w 0x157c1d7802d054a 0x101c35987f2825b 0xe3434d80b5080a 0x14e4010860b0c12))) (q (q (w 0x4b43fd87f2816b 0x15dc42185390396 0x182c05985f3016a 0xe2059c0210a72) (w 0x14e405ac5ef053a 0x2f454082a8825b 0x50629c85ed0bde 0x4b40a082a30071)) (q (w 0x8429c80b30bde 0x168441c85a68167 0x14e401080b30446 0x292c0f287dc825b) (w 0x1a6c0968609071a 0xa7455986a50446 0x4b629c80210166 0xe342bb835b0d29)))) (q (q (q (w 0x182c15482290d36 0x2400185390c12 0xe409680210166 0x860108539025a) (w 0x23c2d3869b054d 0x26342f980b30006 0x2cc47785390042 0x16d42b9838c8043)) (q (w 0x16141c383ac811f 0x263430580b3811e 0x7ac352829d0bde 0x15c1138223152e) (w 0x14e42b282050006 0x1af2096c02111ee 0x17bc11580bd03ce 0x50630583e50bda))) (q (q (w 0xa7c35e81e70455 0x88e2f685ef017a 0x504111860d0165 0x814124859b0d4a) (w 0x8447b85390aca 0xd6411540b3825a 0x25040a5422983ca 0x132408784e30f7a)) (q (w 0x6ac3f142a3899e 0x12c417580fb0fd6 0x1c3447886190c36 0x25540f1879d0546) (w 0x1af412380bb0fd2 0x1f7c3ee81e7044a 0x118c0d2863b0452 0xb141648add0ff2))))) (q (q (q (q (w 0x1fdc2fa860d058e 0x15940e781410446 0x8447b85670a72 0x2cc54b83c9025a) (w 0x14e42b282050422 0xaa2059c02111ee 0x1f740e781e506b6 0xe2430985ef025b)) (q (w 0x23dc2b282050b0a 0x1a6c2e181cf0042 0x50629c80b30b42 0x15dc1c6812d1319) (w 0x159447b85c30282 0x2cc34d85a10042 0x34c22a412d8a72 0x1fac3ce84b105de))) (q (q (w 0xa400f89f301fa 0x1f7c2b281eb0dfa 0x12c02a814e803f 0x1ef400f81e70d7a) (w 0x11d43f489550252 0xae415e85ed0fc2 0x18ec14e829f0576 0x1fdc352898d0c1a)) (q (w 0x15c42b986f9011e 0x159410287f9025a 0xf2434d802111ee 0x2cc2d085a90b4e) (w 0xa844c6401f8a72 0x81437c808f0d4a 0x168401088f70aca 0x15600f85390166)))) (q (q (q (w 0x23e1c486090331 0x23c56e85770719 0x8447b80bd0bda 0x7c29c80b30d36) (w 0x73c2e1401f80aa 0x26341c685770c26 0x1a6c02a801f0bde 0x8447b80b30b42)) (q (w 0xf9c213401f8a72 0x113404184268043 0xd340e7834e80ab 0x28744b08878811f) (w 0x191417487008167 0x243c52340fd8316 0x12e43d241298a62 0xf142c2412d90e2))) (q (q (w 0x12c425c87ac8283 0x1ee425988b8839f 0x1d1431841cf839e 0x84600f87f483cb) (w 0x1c4a111c387088d 0x5b458442258afa 0x91e34c86e28453 0x24b43c2818d0fd5)) (q (w 0xa7e0618100853b 0x14d2150c3551051 0x12c03d42a3849a 0x1ee1a982a08097) (w 0x2bfa14ec29d0da1 0x3437342a78c7e 0xae631d85d48553 0x20215dc50d0d6d)))))) (q (q (q (q (q (w 0x142451a40818a0a 0xb1e2878378857b 0x29ca164c5091251 0x18ec14c42ef8a1a) (w 0x59e28681668533 0x180a18ac5030739 0xdfc36f434d8a8e 0xde62838468869f)) (q (w 0x2412112c1cb0449 0xe1c4a5437f8c76 0xe9e31f89c6873b 0x1dda169c63f05a5) (w 0x143408d43a98a86 0xf0e28787628237 0x39e073800501d1 0x212074c4ff1031))) (q (q (w 0x18fc4c940858a0a 0x88631f8220879b 0x1ce326866500e5 0xf964c686130bdd) (w 0x111e47b85391575 0x136222ac5310a9d 0x15640f7446987ce 0x92411741ef805a)) (q (w 0x1922260c59b00ae 0x292c2c244ff80ae 0x15c11545058abe 0x170a287c5a10b3e) (w 0x159229ac5a10d36 0x16642e645598e56 0x2c00681c08b73 0x340dd45d5800e)))) (q (q (q (w 0x18362fb885a8c07 0x189a051c08d0145 0x3042f14613878a 0x178e3a385e08183) (w 0x199631d8a770571 0xf4626583d10c65 0x247448087090ece 0x1a661cb87e68d2b)) (q (w 0x1dc2346c3970d19 0x7c3f846b787ce 0xa4416b401f8fea 0x7960f285e08da3) (w 0x340058007001d 0x1b433d82c88dbf 0x3400381bc8cf7 0x1bf62be86268dcf))) (q (q (w 0x227a386c1050f91 0x1c32395c891079e 0x1c409470d8232 0x1ef23a2c00b001a) (w 0x1f0a3b0c10f0232 0x3443d14763820e 0x113c2e9477181be 0x1efe06f82d88eef)) (q (w 0xdba114c1050451 0x8723edc2e902ee 0x1f7618f83210082 0x71a206c40d0b85) (w 0x20662a381f5056a 0x1c022c4c46b0b11 0xe5c20f470185d6 0x94c126809c9053))))) (q (q (q (q (w 0x20e627586d8906f 0x1b5a10dc3410435 0x169a420c4ef09d6 0x12fc532484387da) (w 0x20e6277883891df 0x270a47cc1e7157d 0x1ce42c8490380fe 0x241e1f38360920b)) (q (w 0x109a487c3e71559 0x191a03cc07907d2 0x77c4754911822a 0x16c248fc53911d7) (w 0x92438945b18cfe 0x9f431c467f9056 0x24961ce89ea84fb 0x24a6281817f0efd))) (q (q (w 0x1692496c16b0a4d 0x189a497c5b507be 0x17d456049358ae2 0x17cc4c6847c927f) (w 0x250e1948a129283 0xf464c0898f07a1 0x98a4a5c0db0c8d 0x138c4a84955842a)) (q (w 0x140e31e85030232 0x181a4a8c19f0a4d 0x1a2432746078912 0x256618886fc8d13) (w 0x15ba296c4590a59 0xed62a78553076a 0x193c2b7c1111221 0x252e06a894a9223)))) (q (q (q (w 0x17924b0c5a91055 0x14cc303c5e10c0e 0x193c32b86850eaa 0x14cc2fc85e08d0b) (w 0x254a4c2c727038e 0x112c2e9495388b2 0x138c08c83d09327 0x267629c855887a3)) (q (w 0xf4608c896d07a1 0x25b6121824d0b49 0x17442e985bb0c21 0x20ce22988328b77) (w 0x14c42f249a18b76 0x16ce1fd85b29353 0x115e2b984570ba5 0x2ba24d5c7350769))) (q (q (w 0x6a429342a5854a 0xa7e17e829e936b 0xa6a17ec2eb0f81 0x138c455429b9046) (w 0x19a408f482391be 0x118c15d411f8c9a 0x6dc054829a8c9b 0x19a613483728537)) (q (w 0x25e42df49b785ce 0x18ca4ddc0df12f3 0xb9432749bd89c6 0x1bc038811e9387) (w 0x17a42f58038938f 0x944125882a8bd3 0x17ae23582bc8497 0x26e22bcc5790ac5))))))) (q (q (q (q (q (q (w 0x138c4cb49d580da 0x274c0e287a2932f 0x274c4fb87a6838b 0x1dc4069879c93a7) (w 0x1b9e00586e693b3 0x1276384849d0995 0x279613f82830551 0x289448e849d1509)) (q (w 0x22e2b3808a893b 0x279e3cd84e30f1d 0x1b5a41ec83d0ff1 0x1272276c4f109da) (w 0xa2438f449d8232 0x151c2a1861889e3 0x1f7c175877e93d3 0x37c426477f8fee))) (q (q (w 0x18cc1ff8a5693db 0xc242ea49ef8c5e 0x263c1fb84cc93e3 0x27de2708a71018e) (w 0xaa24fec21b1081 0x46442242bf857e 0x2836148871e9407 0x283e184860b0c45)) (q (w 0x191417584b10c3d 0x28761cb85529437 0x1f52513c03d0ca5 0xbac44d42fd85fa) (w 0x3140804a299096 0xa4423585e4945b 0x22fc445890c9467 0x484007488b9036)))) (q (q (q (w 0xd2c12781488243 0x17bc05e86ca8293 0x1abc17d40bd8bda 0x1abe23184da849f) (w 0x1f12486c4670d99 0xf542674a3582e6 0x90c3734a37822e 0x344a0420b8416)) (q (w 0x5f43c142438552 0xaa44a04a3b82e6 0x21cc16487f88553 0x28ec0c28784947b) (w 0x28ee0b787ca830b 0x29163c581050f05 0x29360bf81790f4d 0x294e0bf818b0f39))) (q (q (w 0xaa600685d50551 0x340058007101d 0x203e25987ba801b 0x6860d0827b06f5) (w 0x1d7252ac3e70b05 0x22b252bc08112e2 0xd240d04a3d947a 0x21cc08c88ac8343)) (q (w 0x101e20385d094bb 0x180e00580070c05 0x1ed2532c1bd0b4d 0x12cc3d24a698966) (w 0x94e129840c94d7 0x2762206c1b31031 0x142c4144819859a 0x1d6e283875a9053))))) (q (q (q (q (w 0x23ba284c509146d 0x151452445018a02 0x1bfe28686fe91df 0x149a2d8c5450b61) (w 0x143453049d98336 0x24a63228928946f 0x265a3b6c1b70ed9 0x13f43c349978c7a)) (q (w 0xf4627e83d08f0f 0x26f2280c6410a01 0x141c41849bd8c7a 0x1c0632187009063) (w 0x265a4d0c27f1341 0x141c33d44fd89fa 0xf4631e83d08a0f 0x2002285c50b0d19))) (q (q (w 0x924373467b8712 0x8e611c831e8d1b 0x1f4234cc6990fdd 0x14d2400c7f302da) (w 0x12c4432425184a2 0x1e4451d87ea932f 0x12c445d4185830a 0x200640087b49477)) (q (w 0x96e2d2825b084d 0x22d2499c33f1265 0x21c2524c8d70962 0x1c343f44997932e) (w 0x6f429a4a618ec2 0x293452987e2837b 0x28d651a87e294a7 0x51a421c2271085)))) (q (q (q (w 0xd7c00941478336 0x61c0bf87bc8337 0x1f9a51aca3514db 0x1fba539c87502fe) (w 0x1af253ac87d02fe 0x289a35ec80902fe 0x1d6a513c1c7002a 0x6e42f246bb8d76)) (q (w 0x15c027475b836e 0x15e23589a8809f 0x21d2334c2f50cd1 0x275c21249a98e76) (w 0x221c27987c494ef 0x1dbe119876e94f7 0x17ca53ec3630025 0x1af205cc0b90176))) (q (q (w 0x11bc48640bb824e 0x1e62278078921b 0x14a2540c1770f51 0x14343f94a8b8a46) (w 0xf8e1f184d28a1b 0xfc207cc49501f1 0x112c28643e387c6 0x14364b285291516)) (q (w 0xfc61c5847507e1 0x6f60e081c90379 0x189a4b2c1950a4d 0x2a0c2b8860f0626) (w 0xd8c0cb4a8d9582 0x2a4650b89d0832f 0x167a54ac4751229 0xd8c50a4a998816)))))) (q (q (q (q (q (w 0x18dc0cb4a158a1a 0x2854222843f0a1a 0x20c20cbca8b0a52 0x274c423450d8d76) (w 0x18de0cb877e8a53 0x1e0a35dc06d0f05 0x132a3bfc17b02e2 0x1e6a3c1c1970232)) (q (w 0x100c3c149d380da 0x29cc4484a158eba 0x22cc0bf887e94e7 0x2a6e0bf88769517) (w 0x1fa2286c1190a19 0x2a2c3f84a9b9536 0x1fa40b887c89517 0x2a7e0cb8a24953b))) (q (q (w 0x13c60cb84f10d29 0x2b0234ac19714f9 0xd540094a7d8c16 0x65c1e64aa1832e) (w 0x66e0cb819a879b 0x2894494898115d5 0x1c4a512c19714e2 0x2a8e2b883291342)) (q (w 0x13c2552ca9b113d 0xb62087c33f021e 0x3a278c2ed03aa 0x18fc440400f80ea) (w 0x19cc35a83d080eb 0x18842aa85ec87a3 0x154e1678552954f 0x211a009c1970025)))) (q (q (q (w 0x2ab60cb85290d5a 0x21e43e581710fd5 0x9e422b4aaf946a 0x2ac6179864e88af) (w 0x2202559c0770d79 0x190c44349239246 0x21da4c8c99111be 0x4a55bc8ad0c7e)) (q (w 0x77c2bc4ab986b6 0x1d603a88d88af3 0x1e1255dc06d0f15 0x1fda0c1c7bd0306) (w 0x1f7a55fc8b902fe 0x50a561c84f02fe 0x1dfc0c14143832e 0x1df63be889a8307))) (q (q (w 0x99403281d304c5 0x152c1b9816105b2 0x1dfe0cb86c91236 0x57238dc1970e35) (w 0x65c0b0415d832e 0x128e0cb84a282c3 0x1472290c1970a41 0x65c0af451d832e)) (q (w 0x58e0cb816282bf 0x132a266c1970999 0x65c26444cb832e 0x146e0cb851a8993) (w 0x12a2253c197094d 0x65c25244a9832e 0x133e0cb84ce894b 0x107a20ec1970839))))) (q (q (q (q (w 0x65c20d441f832e 0x10860cb84208837 0x28e24dcc1971371 0x65c2484a39832e) (w 0xdfe0cb837e8923 0x1ab2528c19714a1 0x65c48046ad832e 0x19be0cb866e9203)) (q (w 0x255a31cc1970c71 0x65c5384957832e 0x24760cb891c94e3 0x78a523c197148d) (w 0x65c1de41e3832e 0x2aae0cb8aaa877b 0x2a120ecc19703b1 0x65c1ba4a85832e))) (q (q (w 0x7de0cb81f686eb 0x720c7c197031d 0x65c484401d832e 0x8860cb82209213) (w 0x4a2085c1970215 0x65c5834129832e 0x3f60cb80fc958b 0x29e2063c197018d)) (q (w 0x65c3324a79832e 0x1c7e0cb871e8ccb 0x1c02114c1970451 0x65c4744701832e) (w 0x12760cb849c91d3 0x9f24fbc19713ed 0x65c4ea427d832e 0x28360cb8a0c93ab)))) (q (q (q (w 0x25ca489c1971225 0x65c5374973832e 0x29be384891c832f 0x220c563c355107d) (w 0x2b5646e863f159f 0x1f7a56bc705094d 0x211a3b8c7711032 0x1eea40cc85d0c7e)) (q (w 0x21f256cc7a70c7e 0x90a56fc8cb0c7e 0x4a121c1ad0c16 0x18fc43a4ae184e2) (w 0x25b42e84ae3913a 0x18fc3f14ae98b6e 0xc0c56c4aeb8ff2 0x2bb606f80d11032))) (q (q (w 0x1aa656886090d51 0x246c0b089770d75 0x126423184a90e0e 0x3d60b581af01ea) (w 0x238403780710535 0x5843ae815d0ab6 0x1c0c48d854b0cb6 0x126423184a90e0e)) (q (w 0x67c18982ab0586 0xe5c171881901ea 0x2aea07acaeb02d6 0x1dca161c1610eba) (w 0x11b425b8541002e 0x15342a888290836 0x252425484a711c6 0x19d433b896f13f6))))))))) (q (q (q (q (q (q (q (q (w 0xc0c1ac8ad90586 0x120c5758aed01ea 0x18842b386231446 0x149c0b583970c12) (w 0x2b7c22c842d0d2a 0x148c3548ae30652 0x3d656a8ad113e6 0x2adc23a832b09ad)) (q (w 0x2b44304862301ea 0x4a07acad50d52 0x25c4254425984b2 0xcae31f879a8587) (w 0x3ba24cc2630025 0x42a228c4510b8a 0x1d743b1410b92ba 0x1b40b044b782ba))) (q (q (w 0x17161b187f48aa3 0x19de3fa8363107d 0x57a189c2c50625 0x15b6082856d11ce) (w 0x189c311857b0cf9 0x10bc270898a8cfb 0x116e202845a8d53 0x1b3235dc10502bd)) (q (w 0x2072366c4870156 0x7860f085750602 0x936359824d147d 0x19da381c5b71055) (w 0x251428d470782fe 0x146e32084b1123a 0x18e2383c707159d 0x20760b187639236)))) (q (q (q (w 0x27643e981710ced 0x2b1c4418707116e 0x1f4e4c08a708e0f 0x1c1c3cb817b0ced) (w 0x171233bcac71106 0x220c33b87b702ee 0x1efa2e2c83f158e 0x1e9a33bc675129e)) (q (w 0x11ac0a1470782ea 0x22de14889ba8f6f 0x133a470c46b099d 0x27cc03a44038806) (w 0x65457549778166 0x2cc06980df15b2 0x2b1e29180b29577 0x40c0b2815d15d5))) (q (q (w 0x118c2358ab709ae 0x264403a80f50952 0x246c059852702d6 0x3d6374896f0dde) (w 0x3d455d819b1031 0x1e3207ac0b30a4e 0x3d420f41658656 0x2b1c216897715c6)) (q (w 0x154433b881881eb 0xb8c57681d305be 0x26442b889350ac6 0x3d41c7852702d6) (w 0x2b1c22c816500da 0x25dc57180b300ea 0x1b407a839715be 0x11640b2897715c6))))) (q (q (q (q (w 0x1d60598075158e 0x1d603a869515d5 0xb0451182450dcd 0x21c27f40b38c46) (w 0x3d6116822f0006 0x59618883090dcd 0x4a116c29110d9 0x25c4252424584ba)) (q (w 0xb0613c801284bb 0x1fca195c1c50a51 0x68c29344ff8d2a 0x158e4da87a68a53) (w 0x211a33bc9b50f19 0x241f746e98336 0x10744ca82c68ddf 0x25de2bd85d29033))) (q (q (w 0x2646291842d0839 0x17424cac901149d 0x11ac2654a2395c2 0x293e23584a88997) (w 0x2ade1b789010d7d 0x21e443287750f95 0x101407747cb80ea 0x1d244ab4abb8b3e)) (q (w 0xefc2ae4ac78bc2 0xe542a64abd957a 0x28a65148874872b 0x12e625c80d10949) (w 0x872087c4e9021d 0x1141fc83d9048e 0xc843c184cf046a 0x1d2c32f8709064a)))) (q (q (q (w 0x91e08c85e50e9a 0x1f1a1ecc7050951 0x179c538474b82e2 0x58c20c84a88bcf) (w 0x113c2e84419899e 0x1f4017809e8e9b 0x282e5058a4695ab 0x28256cc4e30a39)) (q (w 0x189a56fc05f08a6 0x291a189c6210626 0xabc32847398e72 0x17762ee84ce95c7) (w 0xed252cc1fd14b1 0x253448e4aeb859e 0x282e1e78a0a95db 0x11ac577c3cf099d))) (q (q (w 0x2bc6426884b10aa 0x21da3e9c7d30c69 0x272a493c075124e 0xc8c01e8015042e) (w 0x247432e8a8502be 0x1b5a4e5ca710d6a 0x2062579c4ab095e 0x2b5c48e481980da)) (q (w 0x1f4a57bc39715af 0x17dc53c47d3866e 0x99c1348ab094f3 0x1dd2558c37106de) (w 0x1d45384af982e2 0x2a7654e887695fb 0x217a39cc7390b29 0x249a57fc87105d6)))))) (q (q (q (q (q (w 0x59a493c863153a 0x2c0642c87f50b8a 0x2c16453811910d9 0x16c2526ca4d10f1) (w 0xa445554b078802 0x2c364af89329613 0x25ae368896b15f5 0x13c124859b045d)) (q (w 0x1214239422f84c6 0x26e2587c4a70952 0xb942ad4b1181be 0x1c42b7876d0c9e) (w 0x223458085bf00de 0x1fd42e2881f1182 0x8ba580c8590d2a 0x1d34213842903de))) (q (q (w 0xd7c13c80830eee 0x235400981ef889e 0xccc488815e845f 0x246c06d82e505ce) (w 0x18e44dc899511d2 0x2c423a6c36700ea 0x1d434a87f50b8a 0xcc432748d586ce)) (q (w 0x2c460ad894b0642 0x2a14356856f1385 0x18e432f876d1622 0x23a23b6c36700ea) (w 0x26dc3b682670666 0xd9c03a89010d7e 0x223446a806700d2 0x1fd42e2881f1182)))) (q (q (q (w 0x4c1af88590d2a 0x8be117879710de 0x89e1f582270b4d 0x18cc3cbc23d160d) (w 0x236c31185f50c62 0xb8c0fd82e505d6 0x1afc3b382a715f6 0xd9c03a85c5103e)) (q (w 0x216446e8901066e 0x161c1b3807506be 0x2c0444c48d58026 0x1d431c854b1236) (w 0x2bd445448db86ce 0xc8c50585930206 0x197c11d8233047a 0x164e53887370c72))) (q (q (w 0x236c0f981fb0f7d 0x226434a87f50b26 0x1d431c854b119e 0x1db22c9c85906ce) (w 0xccc173806f00e2 0x1afc1b883730e9a 0x1d361b380751202 0x1fd444c88590b26)) (q (w 0x230440f85c50d2a 0x10142034593911a 0xb5418b836e880f 0xd9c03a81f303f6) (w 0x20fc1af859285ab 0x2b3c437822f11aa 0x3961f380e4845f 0x98a2c9c6970439))))) (q (q (q (q (w 0x23920eec07d03ba 0xb0c0b345c587ce 0x14c4563481f81be 0x30606084a490b3) (w 0x1eb43f581771499 0x26c445847ad94a6 0x25bc50b84a490df 0xe5c527488d92ae)) (q (w 0x1a1e34388a49133 0x1faa454ca691169 0xf1422d48cf907a 0x26bc2f18afc88b7) (w 0x1fe22f1c7f50fde 0x1fd643987d70d76 0x4a164c7630591 0x138c24e421f843e))) (q (q (w 0x23564a1824c893b 0x10a246dc19b1089 0x255a202c42b080a 0x2c34528494392de) (w 0x26c613b8012935f 0x1f9a505c0830851 0x15c43b4a4d9502 0x293e43f887d1106)) (q (w 0x21fc43e88591105 0x79c525485980ea 0x29a6258851c9107 0xe8a2bec57d0ba5) (w 0x1f4009407f80fe 0x2a0604680128747 0x2b1e140830b06f5 0x1f143f1816f0f19)))) (q (q (q (w 0x2a8403a41838306 0x69e0d38ac6959f 0x782563c63f15f5 0x9cc0ee41e18506) (w 0x9ce31e8ad883bb 0xe6a141c9a307c5 0x190c33443e38352 0x190e320871a8c7b)) (q (w 0x15b204bc1b5012d 0x150c52c456d82e2 0x1c6e31f896a8cd3 0x2432366c3810d99) (w 0x1d4556490d8702 0x19163228a2492d7 0xdc61b3807506e1 0x268e0b086710d7e))) (q (q (w 0x1f4a31dc63b14f1 0x112c22847d38c7e 0xc2c182800688a3 0x47c01d8166800f) (w 0x190e2588642823f 0x29a24efc9df0fbd 0x1f8c3f5836f128e 0x128619e84a0944b)) (q (w 0x1fe250ac46b1429 0x46440c49d393a6 0x1e44208889f0e56 0x203c27187aa8e57) (w 0x12ce290898b0966 0x1daa407c609154d 0x172a1e8c33707a2 0x16d455d85d10416))))))) (q (q (q (q (q (q (w 0x33c426420b8d36 0x5240a5476b8f56 0x1e9417b88708293 0x296608c8aee9033) (w 0x219253cc04d0271 0x1fac44888b30e56 0x1400480908e57 0x5f421a80c68123)) (q (w 0x5ac0a68aae954f 0x2ab655f8884829b 0x211255fc9df0fed 0xbac46b4ad995fe) (w 0x2b1a577c8571102 0x141c42f4afb85d6 0x1d443b88750f1a 0x138c44e45078fc6))) (q (q (w 0x1f0c1a2887295ff 0x29e40a749a5934a 0x2bfc4474047808e 0x2bfe1cb84a294f3) (w 0x169a1a7c3f7069d 0x2372346c59f0d1a 0xc8c19283370522 0x77c13a8212864b)) (q (w 0x15f613a857c91bb 0x1a3405ac60b0169 0x148421888408c17 0x8cc04b468d8a3a) (w 0xc8418f80411603 0x13de20084f6961b 0x215a588c5170fd5 0x29bc4184b1386be)))) (q (q (q (w 0x291c4a484209063 0x41c3b087c294df 0x1e22083c70d10c6 0x1e3a386c84702f6) (w 0x21323b0c87702f6 0x6644d4478f9406 0x5c43e84a03871e 0x15c46341718fe6)) (q (w 0x21d258ac8a7119a 0x12bc2764a4d949a 0x163a276c98b0c0a 0x153a2c7c3f707fe) (w 0x28fa0ffc1ff03ea 0x25da2a7c82b0816 0x188a4bbc38d13ae 0x182423a85f105ba))) (q (q (w 0xb761f389d709b2 0x82a05cc5390171 0x2f4311420b94ce 0x21ac2988868817b) (w 0x1e863d088548be3 0x108258bc4b11211 0x1cec5374b19929a 0x250c254473b80ea)) (q (w 0x20a421084330796 0xd7c42380df15da 0x2343c688751352 0x1d4032801300fa) (w 0x21f4008880710f6 0x1f8c01280270e62 0x1cea210c8770112 0x1d8c0af44338792))))) (q (q (q (q (w 0x13623b1c7e300ea 0x1d8e3b181030866 0x250e31c891b0d75 0x194540876310e9) (w 0x9c39884210112 0xe8c14e4025804a 0x960448025125a 0x22602681271011)) (q (w 0x27d443a80650e75 0x9404484dd0792 0x11ec03588088113 0x2262a480250112) (w 0x21d2028c05109b1 0x11ec4fa84dd0866 0x9403280511012 0x1d44a140518a92))) (q (q (w 0x149c55743a390be 0x1941d1842182d6 0x202409987c50fc6 0x940448051009a) (w 0x152c31c404d93f2 0xa2406f81d305b6 0x27d42f988470ab2 0x202423d80b9054a)) (q (w 0x13443e853913ba 0x27e43f1802500ea 0x1360418012804b 0x22043ca817b0fe5) (w 0x22638687de80a3 0xe8e3c689510e0d 0x5dc0bd89510f01 0x111429243a38746)))) (q (q (q (w 0x40c23488768867 0x111606f815d0eba 0x217a26ec4e30a35 0x2a1c4604445888a) (w 0x146e2a385411142 0x1d72292c7610fd1 0x273a383cac711ce 0x89c009470d8046)) (q (w 0xfac02785a4844f 0x2a7c30b84fc809f 0x113c386473b956e 0x94612885a08ec3) (w 0x5ac0c1839b155d 0x214442489ca8ec7 0xab40da80a505a2 0x9f438f8a8504d2))) (q (q (w 0x18fc19b83cd156e 0x180c2ea86608c7f 0x174412d822a8bab 0x24bc1ef85b515d2) (w 0x15f400948c18882 0x16ee57085ba8afb 0x2242264c95b0991 0x15ba418c8b31062)) (q (w 0x24be0b0815d00d2 0x8ba488c2ff1221 0x39452a422f86b6 0x2a1405384ce9287) (w 0x29e48e87090226 0xb5a4adc05b07e5 0x152c0678a850632 0x8bc41f49cf8c72)))))) (q (q (q (q (q (w 0x24cc4af86ba845f 0xb2e18482ca907f 0x106623680d70831 0x11b612685711579) (w 0x2ada33fc5710cfd 0x19a24eec21b05d6 0x12ec54f49f58772 0x10dc0e388390db2)) (q (w 0xa6431e82670872 0x2af221cc9010d7e 0x29562b88a3f1326 0x2a1455b83190d59) (w 0x2c3a03ac36700ea 0xd7c41643678df6 0x92c1a5482d86a6 0x47e08f815c8497))) (q (q (w 0x8ba3bbc2790eed 0xf2c20d47318e62 0x2bdc25484af0a32 0x2474382894d072e) (w 0x137c270898294df 0x101402f83aa9503 0x16a43e943ab8886 0x1e24036884a8887)) (q (w 0x1e64036889a950f 0x1906320852095d3 0x109a576c72f0769 0x17cc1174b1b8896) (w 0xfc61f8822e8be7 0xce619c828d0641 0x2204491817111d1 0x290a58ecacf10da)))) (q (q (q (w 0x240438f81430ece 0x29f42ea4a43959e 0x1d2c43a4b1f849a 0x1d7e184875e8e97) (w 0x1f8c3fc85370fc1 0x2c8e11e85b09643 0x1e063c281770f01 0x1e040c4817b0f39)) (q (w 0x14e422884468313 0x1e1608c88fc8f03 0x2c3220cc1130831 0x23f60fd829105ca) (w 0x2d24c4c989045d 0x17bc1174b258a72 0x17b62f6822e8bdf 0x14fa29cc539045d))) (q (q (w 0x2b3c1b9453f8bae 0xdb6567836c86e7 0x1472290cacf0a41 0x2b3c30e451d959e) (w 0x187e567861e8c3b 0x186a30ccacf0c31 0x11d4117461b959e 0x11e623c822e88eb)) (q (w 0x120223fc5d708fd 0x11ec11744818bae 0x18be567862e88f7 0x18c231acacf0c69) (w 0x2b3c4c54631959e 0x18ce56786329317 0xdba304c609045d 0x2b3c4dc436f959e))))) (q (q (q (q (w 0x278e2eb89e29373 0x281229ec5d70a79 0x2b3c51c4a058bae 0x2a7e5678a9e9473) (w 0x8ba510ca21045d 0x2b3c3924add95ba 0x1ab656786ac8e4b 0x1d0a3bdcacf0ef5)) (q (w 0x2aa41174743959e 0xca6194822e9553 0xf0a47bc8f7045d 0x2b3c48043c3959e) (w 0x19be567866e9203 0x18e236acacf0da9 0x2b3c4ab4639959e 0x29c65678a7092af))) (q (q (w 0x291a48ecacf1239 0x2b3c0f14a47959e 0x2aae5678aaa83c7 0x8ba385c70b045d) (w 0x2b3c542498d931a 0xdd65678374950b 0x266a54bca97045d 0x175c52f499b959e)) (q (w 0x2c0e2eb8b0294bf 0x2b220d6c1ad045d 0x2b3c1bc4ac98bae 0x6660cc822e86f3) (w 0x8ba17fcacf05fd 0xe4117413f827e 0x242656789088073 0x4a21d6c3ad045d)))) (q (q (q (w 0x20ec1174129959e 0x2b165678ac49077 0x8ba1f2c3e5045d 0x2b3c0634447888e) (w 0x79656781e4818f 0x1c7a0dfc1bf045d 0x2b3c3ed471f959e 0x23a656788e88fb7)) (q (w 0x8ba4a0c941045d 0x247c117423f847e 0x18de5678636923f 0x27ba4f4cacf13d1) (w 0x2b3c4fb49ef959e 0x9f6567827c93ef 0x1e1a4dbcacf136d 0x2b3c4ea4787959e))) (q (q (w 0x28365678a0c93ab 0x244a518ca31045d 0xa941174913959e 0x65e5678196854b) (w 0x8ba3bfcacf0efd 0x2b3c0a14a7d94fa 0x8bc567810e8287 0x17a62f4822e821f)) (q (w 0x1ff23bec5d70ef9 0x2b3c35447fd8bae 0x1ede56787b68d53 0x2652154c2a9045d) (w 0x90c1174995959e 0x2be65678af88487 0x2c222b6cacf0ad9 0x2b3c4e54b09959e)))))))) (q (q (q (q (q (q (q (w 0x1dd656787749397 0x2ac239ec73d045d 0x2b3c57b4ab1959e 0x1ce6567873895ef) (w 0x29a2196cacf0659 0x2b3c4464a69959e 0x2076567881c911b 0x127256bcacf15ad)) (q (w 0x2b3c259449d959e 0x2a8e551822e8967 0x2892527c5d7149d 0x175c42c4a25959e) (w 0x235646a822e90b3 0x179a2f1c5d70bc5 0x2b3c25045e7959e 0x203e407822e8943))) (q (q (w 0x8ba4dfc9bf045d 0x2b3c55b40b5816a 0xc962eb8324956f 0x1a32164cacf0591) (w 0x2b3c276468d959e 0xb7616e822e89db 0x8ba501ca03045d 0x182c11743d187a2)) (q (w 0x2e605c822e8c17 0x20c2012c025045d 0x2b3c5534831959e 0x1cee567873a954f) (w 0x244228dc5d70a35 0x2f411745d7959e 0x244654a822e817b 0x29a4e7cacf139d)))) (q (q (q (w 0x2b3c4ee40a7959e 0x10e6567843893bb 0x8ba54acacf162d 0x2b3c390499d933a) (w 0x29be5678a6e8e43 0x8ba567cb1f045d 0x1e041174a0f941e 0x8be592822e8f03)) (q (w 0xccc18e823306e1 0xb9c17282d10c9e 0x21b218ec65f0d92 0xba455b43719246) (w 0x42e08587649247 0x1d9635f89670da1 0x241652385311209 0x216258bc3370c61))) (q (q (w 0x1ab258fc8470522 0x5cc3f84b258522 0x1c40b147cf8f9e 0x2ca62d48630964f) (w 0x18c2150c2a1108d 0x13de2fb82b909ee 0x204595c96f12ad 0x238601f88e08103)) (q (w 0xdda150cac30541 0x5b63e0818102da 0x60619389b50541 0x5b60c0816d0f45) (w 0x211c0c58529109d 0x5b40c087a306ae 0x5e4293884e82db 0x6043d1816d0fbe))))) (q (q (q (q (w 0x1ec044416d82d6 0x2ada03dc32702da 0x211403d885d066e 0x2a1c3b889b88113) (w 0x67c3ef807b13e6 0x149c42b8529064e 0x1b044c0863082db 0x62e27180c68303)) (q (w 0xa72150c1030d5d 0x2bac30343278d2a 0x1a0432b87510e6a 0xdba1bbc2e505ce) (w 0x1abe175861b11e6 0x1d4636389451315 0x174a2d7c5af0c69 0xbc080457f8afe))) (q (q (w 0x9740b04007800e 0x98c260842a84bb 0x80c186408d811a 0x29f4330846d126a) (w 0x7644b8815e861b 0xa1432a86f700de 0x35c06e86d71306 0x1304275885c8983)) (q (w 0x29a4280852107fa 0x1ec42487ff10a2 0xe2422347a3898a 0x17d430c8add0ace) (w 0x23c425184631462 0x1e8c38c871d12ea 0x14e4186885b12fa 0x1302186c5110822)))) (q (q (q (w 0x25f454a8501085e 0x21243ff885110b6 0x251428884c500f6 0x14bc54944c1923a) (w 0x13044df86090f47 0x255c4fd848308ea 0x114c543841e91e7 0x159c2e58411085a)) (q (w 0x299c2da852f0a9a 0x29a42438afe883f 0x1ec42d897d0982 0x24744a287050a22) (w 0x211c1718ac688a7 0x15ec03d8ad30c4e 0x23cc20f838d08a6 0x255c4a686c913f6))) (q (q (w 0x1dc442e891d0c72 0x215c186885302a6 0x23ec499430d908a 0x1ad435f8af910ba) (w 0x19cc338826704d2 0x2a1c42382c70ada 0x149c4da81ab0f12 0x1dc4208807b10a2)) (q (w 0x1f0408280d702a6 0xc34427884502da 0x143fd81ea8357 0x263451881bf057e) (w 0x299c2b9838d08ea 0x1cc447b820510ae 0xe3c1cb88530a72 0x1ccc36a41ab8356)))))) (q (q (q (q (q (w 0x119c2478ac4861b 0xe561dc8394883f 0xc32229c46b0039 0x212442888390c1a) (w 0x17dc0f1430d90b6 0x123e184835c83c7 0x130631489c91465 0x19022b9c74912ad)) (q (w 0xb142ea45cb92fe 0x9d413889351582 0x183641188b884e3 0xdb236ac2eb06dd) (w 0x1a421b6c6390d92 0x27fc44346918326 0x18b42f34733934a 0xa442358a0d0f6e))) (q (q (w 0x18b64c08a708bcf 0x1ede36a894714d1 0x204a479c56b0c35 0x13244c548fb8d7a) (w 0x1d7408c84028993 0x28bc23a838c8807 0x276c38684050a7e 0x21922b2c0230aca)) (q (w 0x2472201c89f0806 0x5fc44043d987b2 0x4c1ad86ea8ebb 0x112c0b5819f02ba) (w 0x1c34293891d0cba 0x2dc07580e70192 0x112c3f949478336 0x2dc07589470e1a)))) (q (q (q (w 0x269455b49478336 0x5243e5898b14f6 0x1b2c16582e301e6 0x98c1ad80b30c46) (w 0xa7400986210b92 0x3ac011802901ce 0x1b2448e8945085a 0xc3c33e40b38c72)) (q (w 0x39c21584d10166 0xe24230849513c6 0x10144a3870d08fe 0x2dc075802b0046) (w 0xd6c07a40b38336 0x18842c081cb03ba 0xe24059844f0026 0x1c344ed847f13c6))) (q (q (w 0x2dc075802b0046 0x18c37540b38336 0xd6c30980f301e2 0x39c06487f3150a) (w 0x2b4c009829d0006 0xe3448c89d7078a 0x251c07380b308ea 0x10ac268870d080a)) (q (w 0x2dc07580230056 0x28ec46f40b38336 0x1c1452484a481e3 0x118c06480f3923a) (w 0x21e454a88848293 0x11d44eb814883bb 0x66c05b80eb0e1a 0x7720a4c9470166))))) (q (q (q (q (w 0x3d4131826511d2 0xa8c04640f588ca 0x1ccc4d2885e811b 0xcbc025814f03bb) (w 0xd6c04680f508ca 0x8c015842b0052 0x2704009870d085a 0x276c0a4847f092a)) (q (w 0xac21584d10e1a 0x66c05b80eb0046 0x12e4a3829d0166 0x23625885cb0949) (w 0x3ca025caa10095 0x324059804b089e 0x3ac386894708c6 0x612025c19b016e))) (q (q (w 0x1594025406380c6 0x2dc075802b0052 0x2ae425b404b8336 0x324293816b033e) (w 0x1fcc31c88a71236 0x2ce0cd80e70096 0x3ac05984610e19 0x11f41c583890336)) (q (w 0x208a059c0b70096 0x1c64252898b0962 0x3ce33a867112de 0x3cc04688ed1109) (w 0x17242ce8262811b 0x100c0468621017a 0x10ac14e842d0792 0x3241ad83550e1a)))) (q (q (q (w 0x236011802b0052 0x4a031c16b00c5 0x2cc4f98463011a 0x12c240847d0926) (w 0x2360cd80b701d6 0xac00183f30855 0xf2426440bd8046 0xac386842b085a)) (q (w 0xd6c09c80630046 0x1fac41e87e90026 0x2cc4f980bd011a 0x66c075800308c6) (w 0x12c23e84950716 0x137446c4063816e 0x282445a88a711ae 0x10ac21683f30e62))) (q (q (w 0xac01480030e1a 0xe2c1c484810046 0xf8c3b0847d0926 0x3ac073804b00c6) (w 0x260a014c19b016e 0x20344508863125e 0x297427184ef1112 0x242424589e70cba)) (q (w 0xae063891d150a 0xa2025c2eb00e9 0xb8410540298d2a 0x2ac4d3847280c7) (w 0xe5c57b83d9090a 0x26e4542803b00e2 0x104c07084a6811b 0x10c40a184cd0796))))))) (q (q (q (q (q (q (w 0x247438487050a2e 0x2de18c855a8167 0xa9a05ec1270295 0x32619b8ac711fa) (w 0x291a073c363105d 0x182431140f38cb6 0x1f9406f83d881eb 0x39e1c0837d01ce)) (q (w 0x20bc073835f1091 0x4e623a89be81cf 0x148c2f484510331 0x23dc29c8389131a) (w 0x52e0f380128293 0x11e44df414f8e62 0x258c2288141030b 0x8140dd83ef0852))) (q (q (w 0x6fc0a4847c8283 0x8fc34d81410012 0x1cc41ad825f04c2 0x53c29c81eb11ee) (w 0x2b6c1c641418336 0x5260a085390d36 0x524304883b0c45 0x6ec1f58446829f)) (q (w 0x72c2828585005a 0x2ad2016c5390b86 0x262423c802d13e6 0xe240a0869b047e) (w 0x6660a785390292 0xafc2ba83910e15 0x17b40a4898d0df2 0xb40a781990a72)))) (q (q (q (w 0x50434d823f1312 0x53c29c81490712 0x53e21185228293 0x8fc0a4800907de) (w 0x52629c81410d36 0x14e429189631575 0xe2c0a780ee8333 0x50429c8a970332)) (q (w 0x27cc3c08522829f 0x166c1c4838b075a 0x53a0ccc149029e 0x8aa0ddc19914fe) (w 0xebc4a083590012 0x6b41008257057e 0x292c1e083ad0eae 0x166c0a08539070e))) (q (q (w 0x6640a4814f0492 0x45c0af41418376 0x20cc2e8414980de 0x574473836e829f) (w 0xf9c54c890e82bb 0x12bc015419988be 0x5d43f1402b9212 0x6b60c487a70f1a)) (q (w 0x39c27084df14b5 0x79e1c787428377 0x1e6a0f5c53907c9 0x6439642018a52) (w 0xf64257803b0226 0x11ac04089b9150a 0xecc30c420581ce 0x2052105c5690a9a))))) (q (q (q (q (w 0x8ae0d981b9143a 0x2812124c4b10c81 0x252c54042578cf6 0x2a7c32e84310292) (w 0x986073891d1212 0x2ada13bc2771101 0x1aea151c88106e2 0xa3411981fb144e)) (q (w 0x9f41518b1d0cba 0x206c48e8a850e3e 0x1f4443687f3117e 0x39c440817106e2) (w 0x22d44da8794857f 0x1fcc400817302de 0xb4438f416f8fa2 0xdc44368a850546))) (q (q (w 0x2a84009835f10ae 0x5bc3f981330206 0x135c097c12f024e 0x26c41bd413388f6) (w 0x5ce47f8a6882df 0xa8e56b84171211 0xb6c20681d70ca5 0xb2e07380df0ab6)) (q (w 0x231a15fc6eb057d 0x2a3c45a42e18ac2 0x22a2187c05102fa 0x1ed40ba825d159a) (w 0x74c1e282e082eb 0x179416d84290a62 0xf643a3894f071e 0x118c06f8a7112ae)))) (q (q (q (w 0x14fc46683630fe6 0x2c4c099812f08d2 0x97623b83dd071a 0xb86148835b10d9) (w 0x19412e835f10ae 0xcbe09784d90266 0x976097825d09b1 0x2c4c12e82e10265)) (q (w 0x26e418781748267 0x1e54197847708c6 0x215c06f81330106 0x4c1b187f306be) (w 0x1c6a097c12f09ae 0x33e17480cf02ee 0x10bc1cb81f7018d 0x19543478af303b6))) (q (q (w 0x45403882a30ca6 0x24744a68a851372 0x2a84440413381ce 0x9763b2877482eb) (w 0xb862718751158d 0xc3e36a88e702cd 0x572197c7470b11 0x220442b8aef01be)) (q (w 0x9cc15881ba82bb 0x23c438c861d0a3a 0x26ec33a86710762 0x37c2df8a370ef6) (w 0x607380008377 0x1952158c0e70ca5 0x39c08d435981ce 0xd8e07384f88237)))))) (q (q (q (q (q (w 0x1b621b8c0e70709 0x39c4c1437b81ce 0xe0607386d686fb 0x191a1c2c0e70d05) (w 0x39c325438781ce 0xeb607383bc8723 0xd321d7c0e71335 0x39c0c7434d81ce)) (q (w 0xa160738284831f 0x23ba1d4c0e70751 0x39c41c43bd81ce 0xf16073850a8783) (w 0x252a1e5c0e71081 0x39c2b743e581ce 0xfce07389ee87d7 0x271a14dc0e70535))) (q (q (w 0x39c4e5440381ce 0x104e073876c880b 0x2bca20bc0e70e99 0x39c039445181ce) (w 0x117e073868c80e7 0x175a232c0e709d9 0x39c497447381ce 0x10e6073843888ef)) (q (w 0x27f208fc0e7023d 0x39c540447d81ce 0x120607384f688ff 0x7ba046c0e70119) (w 0x54c08340e786b6 0x11e0048046820f 0x60e14e83a30305 0x211a0f7c10504f9)))) (q (q (q (w 0x994474885f141a 0x73e0e789728927 0x1d7c005849304a9 0x6bc3f9815d11d6) (w 0x149c0ee808f0b7a 0x10fc26984750a7e 0x109c58d805512c6 0xc04386490336)) (q (w 0x4d4029810307d2 0x4c41aa87630092 0x11d4407400b8256 0x37c16185be8093) (w 0x118c3f98857011f 0x66c19d838f09a6 0x4c43b1810307d2 0x134a12ac3550256))) (q (q (w 0x275c02482c38ffa 0x1924213833b04aa 0x1261f48003010e 0xe9a0e7c771039d) (w 0x1ef44e687eb09e6 0x95655f87e30ff2 0x125407c803501f5 0x6c423a8255039e)) (q (w 0x239403c89d70506 0x21c213833b071e 0x24075810307d2 0x2c09887630006) (w 0x4ac0ee819b0092 0x1fda004c355026a 0x572005cabf144a 0x2adc3f1403583ba))))) (q (q (q (w 0x7740048035157e 0x4d4081819b0092 0x4ac09883550ec6 0x171c4b685c28013) (w 0x8fc120840b04c6 0xcec00480e50b4a 0xfa40438649084e 0xfa426c800300a6)) (q (w 0x21ac57d88d08007 0x26469885510fe 0x4a01ac463103d 0x241c53240038006) (w 0xd8400181c10006 0x231420288d28093 0x12ac1b14053904a 0x31c30281f7095e))) (q (q (w 0x240438c8a471292 0xadc11d866880f3 0x244c49489950862 0x21e0bf8a950cde) (w 0x39642e82eb104a 0x1152098c38706f9 0x13c46040f381e6 0x1b32027c4410b6a)) (q (w 0xb5a09ac3b107fa 0x576175861d0bb6 0x21720d8c2a31371 0xbd432741c18336) (w 0xa6447489950686 0x100a0e7c9010d7e 0x90644c839705de 0x71c3d301c5)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(3,58337017197027276717432967),(4,792356587177400502835592642592),(5,5030592236878368783466426475479070),(6,981883686357368922),(7,70728027169676516144496746),(9,174),(14,103375185313602399072010312),(15,1040418382992457758),(16,1058466322915647630),(18,8670956108524597166144),(20,14161666199),(21,539798077492137066487460651030),(22,337599989632957480938758012656420830462066),(26,7784841281318064218126),(28,9187577556224219463794),(35,539798683504848137909903155339),(36,1058466322848497798),(37,36572404385814731508932630),(38,13892722831),(39,1085496716705767610),(40,1080969474289565729),(41,38882434044070280378295419985736187922),(42,1013423729169260689),(43,13651108587333000847410),(48,53199119357155448965939336),(49,1085496717980836020),(53,129207314391179),(57,23575307942155871548686342),(58,19647221536770239666315286),(60,168796671310349374268959795590715549147164),(61,12214255649),(63,1085481323139833991),(64,63228026224662),(66,1540294300586934342),(67,2454424131129564447305535643205663),(68,837769590611574838),(69,132502963167313),(70,282281462117691515710375976982),(71,3025581310300999901210),(72,927828394523099279),(75,32040223802813787805122570),(81,1040445326933483655),(83,409868250168680467),(87,846764701413171340),(88,309521584070535900715876286496),(89,16617317566374689130027797560724561946),(90,1121525514999603314),(91,93694001788653921636704283),(92,1058472916428152946),(93,4442323119933164259420824033566753),(94,8080520668986196787347),(96,4280162587441778540566),(99,53332488618016),(100,53175488817531951890484530488921219104),(103,37783174906860529969782809),(113,13355924648407215857675),(114,3691705593568116407497691668946975),(115,132505044115601),(116,1540284404378034201),(119,8707921672962785788108),(120,136354475245657),(121,517972787999858726),(122,136903493353586),(124,7859263322892843270280),(126,436884901674221593),(131,981886983817388059),(133,37782326473739374294351901),(135,563012631691485213),(141,123623216746345976574361610),(143,389297982749022123198839193122598950158342),(144,70728027219221609805037674),(145,136904701190297),(146,707150362641645626),(148,517972787932479526),(150,1116994972370542650),(151,131956093870227),(152,247613398103517339262421909510),(153,136129065260280725194123635321606821298194),(154,2028471242300673572443619741220870),(155,1121523315976560841),(156,1121520566727778418),(158,13208413748962376736809),(159,120407060537458),(160,1058472921126355058),(161,50583642456090),(163,56825306493165181198278796),(164,10551947481160811274251),(165,15503515783),(166,67706930294907139951525921),(167,1085497266796888209),(174,7626953570371634206016490975977494),(175,1288047087694594062),(176,1288047087694561294),(177,1288046537603203086),(178,1121498023584948377),(179,1288059732145463310),(180,16712007737),(182,123707273224246),(183,869298094524858513),(184,1080950782457028641),(185,1292599620019126304),(186,1966144),(192,1445724207648178236),(193,864777999537676319),(194,1121520566324584562),(196,711652313672458273),(197,563003285842821152),(199,55497419007053436558229603100800909382),(201,136905372541043),(203,409860003831472150),(204,8855495625552529318023),(205,183),(206,725165861937872960),(208,869295894763380881),(210,116009685147786),(211,869298093518168209),(213,4766908530817115286564888622915607),(214,864778000075456545),(216,3579064710499718651926),(221,164715609117155299606559870837244823855130),(222,1080993112984207494),(223,8338874179505261527154),(224,1015862),(226,1116992773347090489),(227,14905419600110310195234),(228,95117554827398),(231,960679253881880512021227913248),(232,194621209362531),(236,103375628089504463544025158),(237,1324114368224616454),(238,105565599793213),(240,8892371075658583056529),(241,4612231017209721708569),(242,37783212025555599678210098),(243,109407312994335),(245,9150643533478043730034),(246,74962293200719307437859016),(247,270248416054075421),(251,1504253408134668358),(255,1612345298024603689),(256,123705595232272),(258,2332729673507765100705650724560918),(261,113652235457531251960594505),(262,262466865186225991416331452422),(264,1058472916629209118),(269,123617277192009961460531234),(270,1342130966025822218),(271,15772000427),(272,562985691509047338),(273,1085496166949920910),(274,1121528814071316649),(275,129207784562827),(276,10551803352778528759833),(277,196828017057827),(278,1080966172868272179),(279,1121525515335147634),(284,11585046203638290464813),(287,1058472919582457970),(288,465525387689567027416577501579270093455375),(289,75263971181233261386203250),(290,1450127),(291,2332739577330310856690096788619295),(292,1585333595798110240),(293,75264524642091273853288628),(294,1121528813870252205),(295,2434136759790973803798492227059736),(296,1080993118353334442),(297,16108069005),(299,75264192569182096679108723),(300,1450155),(301,71335294263840300300902575),(302,284745856257174233466464870422),(304,16617317566374689056132723329823137815),(309,30225064172449968842620944),(312,1121528813869998255),(313,12987070831177367224352),(315,1080961229093216320),(318,32989308600346),(322,15089702383366206349318),(323,7084382987553988771984),(331,11289668611578937106450),(332,11806479223652350337056),(333,34456525915544701768908806),(334,1008911880251637793),(335,6752323570481717518472),(336,120410079911963),(338,1017933924591100018),(339,11806479192865622065184),(340,981883686357368946),(344,1823976541990764550),(348,14020088512500852293692),(349,1540279456575709215),(350,12765709898993713274909),(351,72542633564358457529622546),(352,16174686353),(353,9187564043225844498547),(355,10551893412126692425745),(356,409860003831472142),(357,51509958133621389988142747642973274122),(361,114859759342597481028821024),(362,6491138615640113003696900110884896),(366,75264524660120517112094834),(368,309514329630138468605683499040),(375,1540294299177181203),(380,614054529363309102598229131288),(382,9150404801458388541468),(383,11806208973589042167833),(387,1058459725644292241),(390,511825889608668849075781676435295168954422),(391,36572404390318331136303118),(393,9187523489386238115992),(394,235301998436383),(398,589433529093262897542433812401564720250903),(402,94904919883651758474739738),(403,123158188392481),(404,1121528813870293106),(405,1116998272919207993),(406,481941791085035599),(407,15385107038258567012407),(412,11585073224685896048666),(422,36272091640008665385730100),(423,262473514573408822846990909450),(424,12214255646),(428,1841990940500246534),(430,837768498281513018),(432,14698496147),(435,123323051687098433394622482),(438,35738154893360),(439,1441187618913452064),(440,1805998431794724936),(441,1441187618644951072),(442,940939013525403965817992208413),(443,33801217365467661710456948560858443338369357676578),(444,517970588104065103),(445,1824012830304206920),(446,1747451636638908488),(447,563016481593032760),(448,1837523629186318408),(449,194621209395299),(450,1769969634775760968),(451,1751918947952836614),(456,1769933346462318598),(457,309521584070535900715809177632),(458,1612345298024800329),(461,123708950970513),(462,1035948324778795213),(463,12027736546106405347334),(465,8301899610619080089631),(467,37783211921949166198521888),(468,299613227610234533879222730786),(469,62569475050789542951002254),(470,1012735900393213761052850970642),(471,63140865398124028221031242144504447048),(474,108816532174561988472799270),(478,4021867635813772754988),(480,14942425704640249831496),(481,3357676760020258701343),(482,56831271426894235342291425806948884514),(483,8892371089404626256008),(485,15053106169082507141192),(486,562985691509030944),(488,309519467786282299260091490318),(491,12175256455500821782538),(492,5503500310),(493,12175328519691929477130),(497,123708950913169),(498,14351814606019314769930),(501,14351832620417824284678),(504,1053962723623813234),(505,7707625169460216035147098670899272),(513,1825612476385536330874805383479311),(514,145657469609199642671983077534381105168402),(515,132504910127280),(516,127008761233447),(518,1819518574713471015),(519,13651113095330338922551),(521,1115125743146102711470055765401584230054576134),(523,2028436574538595664740951072702495),(524,104584702257691367454269459),(525,1504246261309063238),(526,1504246261309063182),(527,63228496027733),(528,105563720744993),(537,123708951306400),(540,20771641853318679663110293528640749585),(545,1067421837338091579),(546,5801351041031837422464199469301791),(547,8671014676764458287218),(548,12212194965348715659298),(552,1837523630058840140),(553,846849518568709254457613467720),(555,1085494517279613073),(557,8855486617253091852491),(559,1010265462141132823407404638240),(562,8276094658304262959723742994096157),(564,129207314800794),(566,9187564043226314293421),(569,3568255355512842314900971159197495528282857478),(570,120410819158130),(571,963203790936997240536834424849),(572,117112149532786),(573,120410684416114),(574,2535548817784198423395765091368994),(575,14315123814493904920648),(576,517249969361716922252418954640481151582236),(583,75262495293066586417733690),(584,309504657042854804172140847118),(588,96768433111182),(589,8265082710607321956496),(590,4612122917622981591071),(592,14020088509751536082989),(593,188022394601542),(594,188022394601494),(595,188022394503190),(596,188021991850006),(601,12987489696179685031968),(603,86445058993852977741291542),(604,1540297598517370905),(608,34760233285619041287200806),(613,1558308699163549722),(614,1558296054712582170),(615,1558295504352788506),(622,563016480385097808),(632,11437526317883373985814),(638,563013731606028348),(639,1966110),(640,12987052816778052313120),(641,309514329630138465305336471574),(642,9150666051479267508390),(643,539804123892523433964757057568),(644,12765628834200420605963),(646,264946977058590268120166260767),(647,8707921672960638042284),(653,203424281813093),(655,10551947470167238508575),(656,1585320401054597152),(658,8043645194136902647841),(660,15100780689),(662,132506251952273),(665,194620672491619),(666,1080993118353195178),(667,11806479192865622130736),(668,129208120270962),(669,15705358563),(670,15436898419),(671,15705333875),(677,3547447),(679,1121528813870227632),(680,10551893412126692392977),(681,108202661326179745518772275),(684,1040455772562309254),(685,1396146674501828639),(689,1013415479005937688),(694,19647221500728248306376718),(697,371),(700,1121523314097250473),(702,136905372598441),(703,1085481872895901865),(705,8670987639222433071242),(711,1630361895557537869),(713,1819512526527094794),(727,14020088496555383291949),(728,32947139636544433371283490),(729,1639378441399263276),(732,8892389116999019921579),(733,1121528812595183789),(735,1288059732145463322),(738,1058466322848489614),(746,9187564043223227007144),(748,129204025663563),(750,104576326593708772664172570),(753,579425458704447166655320440862),(755,4612203982416274448410),(757,12765709912188456787997),(759,134155586650226),(760,8634112156672665083962),(761,124258908258418),(769,98967590600871),(771,921139219441970303187357696050),(772,136905641074802),(773,9187537018878160076914),(774,1117015867520909405),(776,1121528814004502732),(780,1693419988130267224),(781,1693419988130267192),(782,1693419988130136120),(783,1693419987324829752),(788,11437499272096421175334),(789,127008760782983),(790,381),(791,1711436585663037532),(792,1711436585663037500),(793,1711436585662906428),(794,1711436585126035516),(795,74960116142554318387806238),(796,432),(797,563016481593196636),(798,11806461178465904492561),(799,3691708065215589379378009461702673),(800,12987052816778656350240),(801,4464634536726974890016),(802,309521583406471128460841713695),(806,1540347076943470623),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(811,15089887040847405711394),(812,113808983597131),(813,3481959),(814,3514655),(815,3547451),(816,1121528813870399654),(818,563016481593065532),(819,3481873),(820,31738066224962816346259490),(822,3318043),(823,66528238829624),(824,3383583),(827,1013415479542808592),(828,9150593972441799458873),(830,1121528812528042168),(831,9187564044875917033643),(832,14794739135668052885538),(834,4125806661722910743014263376384913609589063714),(835,916146359274931756155043266610),(836,10884029392041627942946),(840,9187564043226314293363),(841,3186987),(842,159),(844,1035941174596657182),(845,129207784546474),(846,3186995),(849,3350835),(850,810742502202261534),(852,12986944727088460570656),(854,30790016974870),(855,36574286156377732552253472),(857,1121528814205984976),(858,3416379),(859,8671005662968268054728),(861,10551803340134145040398),(862,58034269170230913495998497),(868,3547457),(870,2028471242300489109506482273075206),(871,3187015),(872,11437499272096421175318),(873,3285329),(874,11806461178467179749408),(878,131951194357894),(879,1053941280395296874),(880,7600896314770914394139),(882,16711614581),(883,98967590625448),(884,12885426230),(886,1765467132310904838),(887,981897982156300435),(889,1116972981198831736),(891,3187027),(894,136905372401833),(895,2066283061724913590286),(896,544971292731113504),(897,9187564045425672847533),(898,3514711),(899,309512515282083774287235506198),(900,3514715),(903,864790096045736000),(905,1085496168627437740),(907,27808651491856696322809878),(909,309519768837001462063827255318),(911,32989308665882),(912,940931153109499728499986358304),(914,3579064710499651502097),(917,38884462676264130927647717288361721888),(920,1058472919313989746),(923,3416427),(924,58830449360938),(925,309521583406471142754828648480),(926,1058473471284396146),(928,563003285842886688),(929,48383209693215),(930,1008905284121591904),(931,3416435),(932,3449203),(933,7600923335263932129311),(937,127008760971335),(941,203417369329699),(942,1080969470195015711),(948,12765709902292852490266),(949,8043600154838469697559),(951,2312442299146564760276648040136722),(952,100066162573335),(953,2028466290842674116885172300431366),(954,11806208973589243494429),(955,1085495067438080145),(956,247615513981974117185715519494),(957,29319698112917294823981078),(958,1117005965138223182),(959,8782716688776668839248514517295126),(961,12765561280206010277919),(962,94905288935630121780789279),(963,34760196396652087828807702),(967,8043618185727237677083),(971,32947139713105627372126242),(976,8634112154473641828406),(977,13208990287238907355206),(982,1008911880251703329),(987,36573585126059736060846112),(991,1396146674501730335),(999,8633787881006215995425),(1001,563009333223759931),(1005,11806208974138932191257),(1006,94911671576630870917136428),(1018,86445059002895917297958926),(1021,1085496717980590253),(1022,1121528813870276723),(1026,837749804301860922),(1028,864771402066083904),(1033,1008886590141939808),(1036,9150422813657874776121),(1038,17044175241230),(1041,1117012562409168989),(1043,98967590600828),(1044,1504258905759932430),(1045,1121528814205984944),(1046,1499200),(1048,70730425516595134570651674),(1049,132505379938449),(1051,8744693534779314937998),(1055,37781108803955435071840270),(1057,1058470171944280203),(1068,70730646814484620961644594),(1079,8634112177563386011744),(1089,1040455772226838663),(1093,72538648572195291275821096),(1094,120406858727446),(1100,12618090917005437296662),(1115,34758794281953104350142490),(1127,1008926173902381086),(1130,9187564043226246914162),(1133,12482723894),(1134,72846340961464289745772680),(1136,12765664862993681342475),(1137,196819561537571),(1140,35738154827808),(1144,3449209),(1145,13872496542763081728041),(1146,8264979067335235330075),(1147,1058473471284658290),(1148,1040455772629491847),(1149,67706930159792552986853409),(1150,52174531574135881825911143057186021425),(1152,413),(1153,1040445877024596103),(1154,517973337956999210),(1155,129207314800787),(1156,53332220182560),(1157,3383611),(1158,284756435243629658348332335110),(1159,1058466322915647623),(1160,1058466323251191922),(1161,66527433523256),(1162,129207314825423),(1163,9150666051479267770566),(1165,3547423),(1166,428),(1167,9187537021625127215218),(1168,86441775180659589822996511),(1169,292766964819165209),(1170,616566985978863333128657305807),(1171,792347518684199853932508037176),(1172,436884902009831455),(1173,120410281820299),(1174,1843233),(1176,11437526296992653131814),(1177,11585118260681968443421),(1178,136905372786872),(1179,14020088512500382261301),(1180,11584848044704326213661),(1181,2629947),(1182,309514328670813196232205615135),(1183,136905372786805),(1184,1017933374499733618),(1185,8670987648569691291822),(1186,3514721),(1188,3481935),(1190,3514703),(1191,3449143),(1192,15100780697),(1193,132506251927697),(1194,792729752825872427),(1195,420),(1196,136905372278937),(1197,70730204146717879035895949),(1198,2842939),(1199,2580767),(1200,1121528813869989997),(1202,15100797081),(1203,3383607),(1204,36574286084320138514333728),(1205,74960485185570012660121622),(1206,129206173704365),(1207,3449175),(1210,3383639),(1211,9187564032779678744752),(1212,16926990841650492131721238),(1213,108207347069405839422177310),(1214,1117015865104736310),(1216,3416445),(1218,549957784193497929607120731413282958934050),(1219,18136064257745605194104854),(1221,1585320401323032608),(1223,3416411),(1224,1504325975902076942),(1225,1085495068646301872),(1226,35737886392352),(1227,1117015865373171770),(1228,616566986089566315569118585039),(1230,8671010159418250674290),(1231,93702598165047054264844328),(1232,1121528812594897041),(1233,19647258394216945615552526),(1236,1035941176878358592),(1237,123323642009937538569273382),(1238,8633787858466026315806),(1239,37781108803955435071840278),(1241,8670987641972487217325),(1242,15100747921),(1243,11806208971389213605905),(1244,17594266599438),(1245,2066283061724913590298),(1246,14020088509750865256508),(1249,960671696029278924051612762146),(1250,3383667),(1252,3039543),(1254,1116979576859156510),(1255,18438295717155610491609113),(1256,13651153631026661179442),(1257,711647914283884559),(1258,355801964828868625),(1259,132505379938511),(1260,123705595469969),(1262,8295815049477050233384640035700768),(1263,7084369466306188484638),(1264,11585073225236054728730),(1266,1085466478256726161),(1268,206716307021912),(1269,9187564044874642219212),(1270,981884780364947479),(1272,9187500967539139477657),(1273,16175079631),(1274,31738066265495212992593954),(1275,436899196801646618),(1276,12886204480),(1277,3449191),(1280,12885426206),(1281,5030631863956464109414188489171008),(1282,136904768651379),(1283,8634112159971199967296),(1285,936862535235526801),(1286,517946946456313882),(1287,136901345615986),(1288,113813010128967),(1289,132506252378321),(1290,34760011924690155161772054),(1291,14698102867),(1292,14697521179),(1293,13872496536165609381943),(1295,129207314784410),(1296,120410818691186),(1297,132506990543021),(1300,9150512907648506642489),(1301,563003285842837578),(1302,7859141725703172726920),(1303,127007620407462),(1304,1099007517198532722),(1305,13651108582384392953911),(1306,864778000343506977),(1307,3246942239185514520602),(1308,37782916774058281973399612),(1310,86446239720618523787264014),(1311,1121528813870252208),(1312,14698561563),(1313,37783175028475312430604314),(1314,6862891436128740794384),(1315,424),(1317,127008761258150),(1318,7600923336368410181665),(1319,916146359718113023418067058738),(1320,10551803340134145040406),(1321,864778000075071521),(1322,9187564043226314449072),(1323,34759975017691208860557334),(1324,104576031409769848825667615),(1326,981886981669904411),(1327,120410751975539),(1328,981871590654828571),(1329,1085496718383489169),(1331,1085496717980950733),(1332,1585333595798208544),(1333,837753100084912186),(1334,711654509541597217),(1335,2089335806503787918600783807037446),(1336,416),(1337,8265069192108837552161),(1338,8486367051903113371681),(1339,1085484072322023622),(1340,981897974974750798),(1345,136904701657257),(1346,17594266632214),(1347,7600878292668978028559),(1348,10552523944113681465375),(1349,8634085138376321482785),(1350,616566985868164850988013240472),(1352,111833718681880553656836146),(1354,66526963695648),(1357,8043645194133748531233),(1358,8043645194137707954209),(1359,53332488683552),(1360,193),(1361,75264524655623512339390578),(1362,8265123235304366096417),(1363,436899746691670033),(1364,9150643533480191475826),(1365,32438948806682),(1366,9150593972440189042721),(1367,1008911880251736097),(1368,7870367244415686452791706793541649),(1369,3894655970672827581642032573849633),(1371,35738154893344),(1372,187),(1374,1044962122311278798),(1375,9150449851754554531870),(1376,136905574195431),(1378,63779392733266),(1379,11806479192865622130720),(1380,129207314784371),(1381,1630361895557636173),(1383,9187564043225106022514),(1384,16175079636),(1386,62870636662092568835793031),(1387,5906153494),(1388,9150449853955188408377),(1391,72845344589573134576918664),(1392,16174686381),(1393,2312442301262406305528384630046738),(1394,132506252378272),(1395,16617195854583186365523331486006304786),(1396,9150512881256066441231),(1398,117279012911864392695742502),(1399,1117024661869609017),(1400,856725237389638863760793190426),(1402,14698102859),(1403,56630755057686),(1404,11806208973589243486237),(1405,96718677800160054364004384),(1406,3408064),(1407,1540287703315791951),(1408,32040223802816536584192010),(1409,136903225057395),(1410,1080983769818849307),(1411,32947139713105627036581922),(1412,517946396431958042),(1413,130306826453197),(1414,6368939089060312379133258705018920),(1415,103375628089504462335557650),(1416,8264852964895730442270),(1418,111834493805477350517661746),(1419,14020088509751603241019),(1420,1932087675817869326),(1421,1085491219147604110),(1423,579425458704555253046377447483),(1424,96721149956651034312310814),(1425,32947139636544433706827810),(1426,517946396499173398),(1427,10551893411576601034759),(1428,1711498158918238268),(1429,343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95618f80410641 0x5dc45a89d90f69 0x1fcc0b8805102fe 0xb4454240519102) (w 0x1d241bb41718e3e 0x265429883330cb6 0xf344748a4712ae 0x206c45f88cd0e02)) (q (w 0x2c1445b886c8507 0xade1c3864e8547 0xb5e48783e70091 0x6fa13bc27904ed) (w 0x1d743f941bf8a72 0x1f603e8ab28643 0xcee42f817f0fc1 0xd563fc817f110d))) (q (q (w 0x1ea1b1c3110201 0x12c405983d38336 0x201c2888aad09ba 0x2ce3f1811910f6) (w 0x1af2093c12709b5 0x5ac04e8ad500b6 0xa7403e8a3514a6 0x183c2ea405b8a22)) (q (w 0x2af21f4cac112b2 0x27c13180e70b72 0x98e2ba81df04ea 0x237425882e306fd) (w 0x77c2ba83550e7a 0xc40628363155a 0x5ac529829d146a 0x1f6459141df8a22)))) (q (q (q (w 0xdb43e9842f0c02 0x13743378743066e 0xcec54d80b309c6 0x1ec23c835b024e) (w 0xd54171830106fe 0x12c40f885870426 0xc40628363155a 0x5ac5298275146a)) (q (w 0x20c539839700fa 0x77c53a8511053a 0xc45168203041e 0x144414e8a3514a6) (w 0xdfc1e240b382d6 0x253438287d9157e 0x12c426e891d0e86 0x1ec5398127872e))) (q (q (w 0x27c1af842d089e 0xd541b18aad0906 0xa740188a35018a 0x9d40b58a530a22) (w 0x2f41ad834a813f 0x2ca05ec1cb039a 0x1dc03e80bd07de 0xc456f80c50106)) (q (w 0x294c14e8275146a 0x29d203bc51102d6 0x5ac03b8263013e 0x294c288829d0062) (w 0xa74419805a80ef 0x15fc1c6405b8a22 0xc456f80771066 0x9d414e8a53146a))))) (q (q (q (q (w 0x1e1a03bc51102d6 0x2574265407d89c6 0x1bc421e409f8646 0x12ac3b940b3870a) (w 0x11ac20c83c3095e 0x1c1432e839706f2 0x247205ec91d0e12 0x215a0e6c3971632)) (q (w 0xf403941df845a 0x278449d86d483e3 0x14041f2847e841f 0x231432e89450292) (w 0x186a109c4e3104a 0x11c4106422d8cd2 0x29e43b48143007e 0x2474384880b113a))) (q (q (w 0x10741fc80c6807f 0x50e48e894d085e 0x4a106c6cf06f9 0x46442f426384e2) (w 0x12ec1be427590ee 0x19740a483e504c2 0x7cc1354261923a 0x1c0449883310666)) (q (w 0x9b414e43018daa 0x9e402d426d84de 0x9b6136801280b7 0x2192137ca751161) (w 0x16c00943238676 0xcee1aa88ba80b7 0x26c04e8209006d 0x26e5308a0c806f)))) (q (q (q (w 0x826506836b1649 0x4a1a5c3211169 0x195c1c0435581ce 0x10c4246834c86c7) (w 0x26f4521873b05a6 0xcdc271818b0e82 0x1afc538898113ee 0x1a54545436b9202)) (q (w 0x2fc08043798a22 0x8c00780ea817f 0xd4c04c80bf01fe 0x1b7c18582810062) (w 0x5ac1bc8349068e 0x3c0a28100801f 0xd2436f830b0062 0x3e1bc816b068e))) (q (q (w 0x17436f830502dd 0xde400781a702d6 0x3ec09080ea8047 0x51c0d08353000e) (w 0x5ac0d086df0186 0x8c1bc800f034e 0x8c0b58150800f 0x20cc4664031801e)) (q (w 0xc406280f70142 0x1c18286df04f6 0xde400781a702d6 0x3c01180af0046) (w 0xd5c3f8400782d6 0x1c3d98179001f 0x5f4007400786f2 0x1e1bc80070f26)))))) (q (q (q (q (q (w 0x1c3e7835706f1 0x3e1588592800f 0x1ac419e85af06e1 0x18ca011c2fb049e) (w 0x8e01182b3056a 0x119c2fd84ab0181 0x129c1d885208063 0x17627783cb08a2)) (q (w 0xa1204cc35908a1 0x22c48940a180e2 0x64094408b9212 0x10c39c40af802e) (w 0xa4416d40bf8082 0x35c24f83ac8183 0x3162bc80128187 0x3ae406808d1145))) (q (q (w 0x248a07bc37b0e4d 0x57425240fb866e 0x406478894f12de 0x4d205fc0bf02bd) (w 0x2a7c48488931016 0x26e401d80190362 0x247438284a5150a 0x129a090cad70033)) (q (w 0x2bdc38288910032 0x6c44584019923a 0x21ca00cc019112a 0x11fa03ec86300fa) (w 0x2141d884530d9e 0x247454f89090e0a 0x10b41328a3e810b 0x76437b837c826b)))) (q (q (q (w 0x25240fb84eb0862 0x291c54f890912de 0x9dc51f414592ae 0x1a6456b41479102) (w 0x1f443241518032 0x57c02181cc80fb 0x10c457f890d00de 0x246c4b7894903ee)) (q (w 0x291c54f890901ba 0xe5c57b863912ae 0x76c158868e8087 0x218a0b7c01702bb) (w 0x227a0bcc29108d6 0xda447e417d91ea 0x20720d3c6d10343 0x1a2c1c8806f022a))) (q (q (w 0x1b4416d82ed03b6 0x76631c854b0522 0xe1c0e383331561 0x18f40b080dd0562) (w 0x45439186c91236 0x10d439286410222 0x1ffc4288a870f12 0x15c43bb41f79096)) (q (w 0x30606f80c084ef 0x9ee06f81a7082d 0x22bc4488865109e 0x29c435a88791022) (w 0x295a140c6390a96 0x3741ac42b381be 0x8144fb845101ae 0x10c4254085810a))))) (q (q (q (q (w 0x37c42880df0ffe 0x77c58a415182a2 0x1cba0efca710e8e 0x1afc06442b5870e) (w 0x32653886b51202 0x22b442e851f10e5 0x1f0217dc35b05db 0xc160b6884d0bd6)) (q (w 0x1e3c04288e10591 0x2474384884f108a 0x11ac53887470eb6 0x16fc102817c810b) (w 0x146c3ad808501be 0x2474538865d0e8e 0x16fc578408588d6 0x138c0b9851e840b))) (q (q (w 0xc2e17581ba82e7 0x216a0a7c279029d 0x211c422897d03ee 0xd1e19b863683ef) (w 0x21c43fb84910f31 0x37c0d5884a8693 0xd4e344899e8357 0x24244a680c308a1)) (q (w 0x2a1c21a83150286 0x37c3ff88510f12 0xd1e1a387f8862b 0xd5e1c183590e51) (w 0x13321adc9e91185 0x4c21b4c0c7082a 0x22c4dc84bb00e2 0x2654280826504c2)))) (q (q (q (w 0x219c4018ad910e2 0x464089878f0d52 0x5244a2817d04ea 0xc02045c91d0cba) (w 0xd0c11641318522 0x138c109885c845b 0x57c54283690c1a 0x22ea109c91d0cba)) (q (w 0x22e4130c84f15f6 0x84e109887910ca 0xd7c109835f0115 0x18e43648afd131e) (w 0x105426e408b8026 0x1bb416c42138ed2 0x19e41c8833706da 0x1bc109881110f2))) (q (q (w 0x1ec06f881d164e 0x106431c854b0232 0x1c1432e8afd131e 0x84e0a98aad123a) (w 0x1bba180c54906be 0x8544a0823f0d36 0xda63c2827d0512 0xc8c19d83010025)) (q (w 0x1d2045c1530116 0x66c42682eb13da 0xc0643b88ab10c6 0x22e0458153154a) (w 0x37c4ea85290f15 0xdc406f84b686e3 0x247432e835f108a 0x27821b8c08b0026))))))) (q (q (q (q (q (q (w 0x221442d88df066e 0xdee296818286f3 0x71457c437d82d6 0xe0e54387c1136a) (w 0xd7c28f816d108e 0x1b241b882c90026 0x104448e86390cba 0x22c0a9837d0116)) (q (w 0x249c4a8876a86e3 0x5dc4a887aa86fb 0xe1643b8153153a 0x2134175837d00e9) (w 0x18e4364801306be 0x218c43b88ab070a 0x22e0a9808b06e2 0x22721b8c337041d))) (q (q (w 0x218444d884b15f6 0xdfc439437d90ea 0x4b21c2c87115b2 0xaec28f87c312a2) (w 0x11ac1768305057a 0x263c32e8705010a 0x15240cd8afd123a 0x37c03a40858116)) (q (w 0x1a4157829a857b 0x26e454286ad00ce 0x28a455b4069956e 0x218444e83370336) (w 0x9ca157c08b10ea 0x1942139c865132e 0xdcc2ad8a1b03fa 0x1b242a588f10686)))) (q (q (q (w 0x1c743db81130c02 0x138c0dd86430e46 0x219c432899704e6 0x2b644f988711006) (w 0x21442f8873108a 0x2172089c19b055e 0x231407888bb0616 0x127445c41bb91be)) (q (w 0xc1624e884e84e7 0xc1417580df0e0d 0x9ce08c81bb04e6 0x221c442817310f1) (w 0x65a0b9c273108e 0x148c0b9427381be 0x5ce04281130336 0x37c38385030cf1))) (q (q (w 0x6ee08c81bb060a 0x21e406f84b10ef5 0x112c0dd8847110a 0x44c08c8173085a) (w 0xc040cd82af010a 0x29cc4a8874a810b 0x22c1aa8153149a 0x21604281530306)) (q (w 0x1ea2045c3e50c9d 0x2bbc151411392a2 0x5ce0cd808510ae 0x66c03d80df0411) (w 0x5fc0a9832302fa 0x26d43d2418382e6 0x27643d541bb8f16 0x46410442a38a4a))))) (q (q (q (q (w 0x37c0bb817b0376 0x22ac1758b248377 0x1ec06f81bb10c6 0x5ce0b981830336) (w 0x26ec3398617065d 0x211c14882b30a3e 0x217c13a8877105a 0x6ee0b9882c8307)) (q (w 0x149c43c84b10101 0x5ac0dd807b01be 0x5cc43b88850306 0x65c06f88568103) (w 0x21443688a70336 0x20b4139884682e7 0x2a920c1c85f10ee 0x144ce41bb8546))) (q (q (w 0xa243df894103a6 0x19e431c86ad0a96 0x37c04081410a72 0x2b2a002c17300f6) (w 0x1c9c38a84fb03a2 0x1bc1588359090e 0x20745938a590426 0x204454588310832)) (q (w 0x4ec539832302fa 0x246c03d80df0842 0x247438487050c72 0x24b40a98afd0e6e) (w 0x14040854902fe 0x6ec0b9817f0336 0x5cc0bb81530842 0x2140a088b4800b)))) (q (q (q (w 0x5de0b9817f0102 0x118c39c852f0be5 0x1cc284821907aa 0x1efc00b891d0e12) (w 0x1ab42a58289051e 0x19e4545881d0c72 0xc8c552817d1022 0x37c0bd817f02a6)) (q (w 0x256c01b407380f6 0x10a41f183ab0742 0x113402a80831206 0x54c210816b0746) (w 0x10440cd817700e6 0x4c0408173000a 0x140428880800b 0x10bc277898a800b))) (q (q (w 0x18cc14c8b06806f 0x19c44c086bf0c62 0x9a423e40558ce6 0x1c044948aa7097e) (w 0x21c44018867070a 0x21844398ad9108a 0x1ce0cd878b10ca 0xdc331823700b1)) (q (w 0x25141f2831f012a 0x1b1c08a890b0cce 0xd244d186bf0d8a 0x10d42b68337054e) (w 0x1e6457488df0522 0x1660a9882110b6 0x2061e6870110b9 0x20444d405980b2)))))) (q (q (q (q (q (w 0xf9423b405980b2 0x1ae4327865d0107 0x9a413381a105ca 0x24f406d800e810b) (w 0x45408880850e36 0x237c14882670692 0x208442d879915d2 0x267a042c1531186)) (q (w 0x25634789851392 0x217414882eb0dfd 0x25f417980b082e7 0x1cc19b819b03ee) (w 0x8cc1e0809482ef 0x150c0fe83bb036a 0x1abc49e80b1074e 0x17dc0bb829105d6))) (q (q (w 0x2142a48173066e 0x161c0cd807300b2 0xdc40ad871a82e7 0x5cc54389d305d6) (w 0x1cc02c808502a6 0x227202cc5870336 0x164449884b0192 0x166039819b0b0e)) (q (w 0x122c1dd89810901 0xe9c35780858d82 0xa4457d883f0162 0x19e403683370bee) (w 0x22443c888bb109e 0x1cc02c88af1172 0x1660cd8005098a 0x8b2039c70110e1)))) (q (q (q (w 0x2adc3ac84bf0682 0x2b644018901070a 0x1cc43888730bee 0x66c2a4884510ca) (w 0x230c2c380c880e7 0xc320b9c85b11be 0x251415c85010962 0x1b0c363898111e2)) (q (w 0x18b431841778d82 0x2b1c0fd826b047a 0x17dc0bb8299054e 0x21443ff885d066e) (w 0x259c2ad41778a92 0xbac14883730d7e 0x18a42a586388343 0xccc198826b03e6))) (q (q (w 0x231441282eb0126 0x8cc15880948377 0x1b4418f801b03e6 0x1afc4b3890b1262) (w 0x45408881bb0daa 0xbac14885870a92 0x3a04ac8c5104a 0x1ad40af832500de)) (q (w 0x18a435586a70cba 0x35406d826b03e6 0x83c4bc83330662 0x209446281a1012a) (w 0xbac14880930b0e 0x150c1ac83ca812b 0x4440da80db097e 0x2c435783a7022a))))) (q (q (q (q (w 0x17dc1b8893d0e36 0xa441758095066e 0x24c039817302ee 0x1b3202cc19b00b2) (w 0x36c4e884bf09de 0x271405883a7022a 0xa4419b83710e36 0x28a43be889d0d7e)) (q (w 0x224c405837d1096 0x66c039817300b2 0xe9c082808480b3 0xdc457d80b10d5e) (w 0x213c33c83370bee 0x16445788b91176 0x14262819b00e6 0x216c06488de80b3))) (q (q (w 0x2b6404340739186 0x200c2a489970336 0x1142042c86510e2 0x1c438c8285006e) (w 0x26e40d88901150a 0x230c41088df012b 0x2c425881b08163 0x164002819b0356)) (q (w 0x19e455b40b1810a 0x22ec19b801306be 0x72042c0b1010a 0x118c1dc83fd041a) (w 0x28c430f824914d2 0x17fc4ba88f1128a 0x1afc36186c70bea 0xcdc2a48ac712d2)))) (q (q (q (w 0x66c514401d8962 0x2184449889d003a 0x16404288911136 0x16606f871a803b) (w 0x4c042c0a30091 0x37c08040b187ce 0x28e05180128203 0x7600280b10039)) (q (w 0x211c25880df0241 0x21e4442882d0243 0x284451b4173803a 0x37c26c81030ef6) (w 0x22140cd88470962 0x5cc1f3801d10f2 0x25443ea401d800a 0x237c06789af0f72))) (q (q (w 0x21c442d80df0522 0x5ce0ee8ab6819f 0x4040f186751511 0x5cc4a8812d0f4a) (w 0x33c4228ad910e6 0x4b6002801d0336 0x1f0417e80590fad 0x99c134805480b3)) (q (w 0x2a1c3c4815f0ada 0x217429185f708b2 0x164082820f0ffe 0xcac15e405583ba) (w 0x4b402a895102da 0x66c00e8587019e 0x166149840280ab 0x215c067c0df0095)))))))) (q (q (q (q (q (q (q (w 0x66c02a88d710da 0xb40e5850e80ab 0x7a43988a4b0a0a 0xa942c181bd07c2) (w 0x6fa016c35f0a72 0x2e651084750172 0x414542412d95a2 0xbac55b41738f82)) (q (w 0x5ce46b81dd02e6 0x235c0b9804b02d9 0x66c0d5812d10da 0x2c400e800500aa) (w 0x1c40ec404b800a 0x37c54289b90222 0x201c2a4882d108e 0x12c43a888510be))) (q (q (w 0x5ce025882c80ab 0x280c42188831011 0x118c23d83d90026 0x2e409680df1552) (w 0x15429c8173108e 0x760258005003a 0xc1b080a31011 0x14025801d07ce)) (q (w 0x19e406f8b24803b 0xc8c0cd807b0097 0x7402ac15302fe 0xa401780f8825b) (w 0xf9c48a804914be 0x1d144f280608053 0xbc0f0829f03d6 0xf1a07cc5390c56)))) (q (q (q (w 0x2e41c68833074a 0xbc29c8a6701f2 0xd94441891681f3 0x6fc23183d9071e) (w 0x204c07c802d0356 0x5ac002806b027e 0x54c14e8aaf0f5a 0x4b429c801d02fe)) (q (w 0xf9c042894281f3 0x14096853901f2 0x5ac0a9837a810b 0x74496808481f3) (w 0x4b6496801c810b 0xaec1cc846f03b1 0x20b403d80df0e86 0x152443a891d0e0a))) (q (q (w 0x21e4258885f100e 0xa400e8085110a 0xa743d6816b000a 0x1c3a014c153003a) (w 0xa7c0f589e500c2 0x19340df406183c2 0x2474382806100f6 0x9444284b102d6)) (q (w 0x4fc03586bd005e 0xa4042842110f2 0x743d6829d000a 0x2cac15d402582a6) (w 0xb403d81bf08c6 0x14035813f004a 0x21e425881530842 0xa40428885003a))))) (q (q (q (q (w 0x37c04a401d825a 0x216c45c88df004b 0x982014c8c31042 0x1c641be802914d2) (w 0x117a016c9010d7e 0x2314098402f88a2 0x117a030c85d104a 0xdc28083810976)) (q (w 0x21610b831e80d7 0x5c17384130666 0x16fc0b3855b022a 0x19744a7865f0182) (w 0x24744ab86390522 0x21c4468819b10b6 0x4b600e88c31042 0x244c11d85f913e9))) (q (q (w 0x242438086d50cde 0x21944cb884515b2 0x1862098c5491006 0x21742fb830d0772) (w 0x2a5453484b10202 0x1d6438c89570a92 0x12c42741019202 0x1b240cd81310202)) (q (w 0x156a025c12d0c72 0x15402541018522 0xe3c03280348097 0x110453b842709aa) (w 0xa7201ac38b07ba 0x1024060412d86aa 0x152c416884703ce 0x221443c86390962)))) (q (q (q (w 0x7429f804b10be 0xcd40b88af88097 0x4c648086bf020a 0x21c40a98aad0051) (w 0xd32014c89b0336 0x31c3e9863307fe 0x5ce4808767066e 0x5de1a684a10cad)) (q (w 0x12ac0b984ef00ba 0xb9c172888d095e 0x1c643b387050206 0x240448e8a8500ea) (w 0x4c442d405d81be 0x12bc1cf8b0e82e7 0xa1444686db0df6 0x16fc00881030222))) (q (q (w 0x1c1409f86f301be 0x5cc3ea891d0cba 0x216c01484110006 0x2ab443888b90336) (w 0x13142a481531042 0x21a014c0050096 0x200c4308ad9132e 0x21e0cd80290a92)) (q (w 0x10120b9c0db02c1 0xf2c3ff82f5050a 0x37419b8ac70532 0x39421880df01ae) (w 0xdf4004835b0362 0x2a5448086bf0eb2 0x12c40cd8549005a 0x26043801d0052)))))) (q (q (q (q (q (w 0xb642786790579 0x260cd800910ca 0x21e43280cf109d 0x17d42c8852f0bdd) (w 0x9ac10b84a10b5a 0x5ec19d853703e6 0x1afc0bf88af1022 0x2bf439b89010ece)) (q (w 0x37c356828b0512 0xc8c4ab894f0f7e 0x5fc33c807b02a6 0x54c0cd80091516) (w 0x2232004c04b003a 0x1e2203dca850206 0x20421c801301ce 0x37c42287ff10ba))) (q (q (w 0x12c403d8a9506b6 0xa400289010eb2 0x187a067c19b0012 0x76c1cf81f9096a) (w 0x1b6c37d868f161e 0x45408882850562 0xc3c2df87bf002e 0x259c4ba88f101be)) (q (w 0x2bec35f86c30ce2 0x213c33c88bb066e 0x152406788651022 0x66c0048411098a) (w 0x215c002804b0052 0x12c403d40cf8336 0xa406780e581be 0xa40cd8087000a)))) (q (q (q (w 0xa7407388348053 0x5fc45a817f02a6 0x20b4004c0090052 0x26e40508a848053) (w 0x36c06a8358810f 0x4fc02d40a1810e 0x48414e8aaf07e2 0x7402581530052)) (q (w 0x244428879000a 0x2212025c0091102 0xa4423887901ca 0x2202014c0050012) (w 0x54c14e804b06aa 0x2a1a004c0090052 0xbf435d89b50262 0x2adc32e8ad9038a))) (q (q (w 0x7740cd8009123a 0x200c02c88608053 0x2c9435689b9150a 0x254419580df0276) (w 0x14262802902da 0x1aea014c19b0012 0x2b42025c7c10706 0xa4004801d07e2)) (q (w 0xbf415e4029800a 0x240435f804b0262 0xaf2025c91d0cba 0x21b4025816d15de) (w 0xa6014819b0012 0x1ffc15680a50809 0x4c449c8a5110a2 0x23a417e81fb020a))))) (q (q (q (q (w 0x247432e81dd156e 0x25aa025c6390cbe 0x24cc3e2895101be 0x217c0048291110e) (w 0x66c31c865f108e 0x1e9c0d4878c80b3 0x16e0828229058e 0x68c06f89d50f19)) (q (w 0xfc4572805b0f8a 0x217c004800500b2 0x247432e884710ea 0x220400e80290336) (w 0x244f980058052 0xbf202cc86d0053 0x4c403a81c512a2 0xa402c885701be))) (q (q (w 0x2202014c0090336 0x24002802913e6 0x6b2002c009125a 0x260b589510736) (w 0x7ba014c831113d 0x40c13e4059866a 0x33e4aa801280b7 0x39614882eb0ab5)) (q (w 0x4641f588a10c9d 0x486037815e81cf 0xb5a0d0c10308d1 0x282c00941a9885a) (w 0x2b6447989dc835b 0x17dc035819b108a 0x21c4439886910c2 0x1d6438c88671006)))) (q (q (q (w 0x18c20d8c0051202 0xfac16341bb9646 0x75c0f9826b0c9e 0x1b5449883310666) (w 0x217446288250522 0xbd459141bf9196 0x2b1c14c86310ffe 0x17dc57d8037066e)) (q (w 0xdf40398081037e 0x1c6435f81b10336 0x247432e89010ece 0x142c38957129e) (w 0x18c417a879680e7 0x2b1c1e682990c66 0x22e445d85f7066e 0x1cc0d8c8651022))) (q (q (w 0x161c48086bf0ece 0x208c08c8a4280e7 0x216a0dfc8df1156 0x6fc4a180c906be) (w 0x230c43888df066e 0x12fc1f941bf8b0e 0x138c0c587410976 0x11f20e2c9010ece)) (q (w 0x1b5430d863b0ad6 0x211456c85a9097e 0xf9c0cd859f070a 0x21a42fb81c510c6) (w 0x14f4433880310e6 0x24043ac86bf0b0e 0xf416a808a8397 0x1b5419283310666))))))) (q (q (q (q (q (q (w 0x65c0cd808110ba 0x29744628825147a 0x240435f8153115a 0x255c4a7891d0cba) (w 0x16c2045c6390cbe 0xbd4277823d101a 0xa64322863109fa 0x17dc19b83cd158e)) (q (w 0x24043b386bf0116 0x7461f5864e8117 0x18f4133833101b6 0x18436a81a7064a) (w 0x186462882510ba 0x85403085f7162d 0x167c2d380810b52 0x72c04583e70336))) (q (q (w 0x1afc2c3853d037e 0x255c4a789010ece 0x6c400286390cbe 0x161c48086bf0ece) (w 0x10e421d406180e6 0x73c31d80c70b56 0x1a7436983c100d6 0x1ce34f86a10d46)) (q (w 0x12ec1d4858f018d 0xe1430d834308fa 0xb3417586d5027a 0x17840568073052e) (w 0x1d2439b82990416 0x1b244a2875913f6 0x2b14480895715fa 0x17c431c85f7123a)))) (q (q (q (w 0x21c4435887310d2 0x2172039c8671006 0x18e42a5819b01ca 0x14030807311be) (w 0x85c2d685908117 0x193c041826a818f 0x216c1bc82e5022a 0x7ec063801306be)) (q (w 0x2adc32e865f0e6e 0x14c431c8afd079a 0x208446488d1123a 0x1cc04583371186) (w 0x6ea072c00500c2 0x1d9c27782f305ea 0x24041e68645156e 0xd8a09ec817066e))) (q (q (w 0x214c42887ff0416 0xbcc17a84a10f42 0x27ec27784eb05d6 0x2adc09e87590ece) (w 0xcdc48089570c8a 0x22c072819b0bee 0x1ce002806100e6 0x7ec565848706c5)) (q (w 0x199414c820b0942 0x1d9c4fd8737156e 0xf3456286bf0eb2 0x24044ab8afd066e) (w 0x22e445888bb0bee 0x22cc4328811115e 0x14030807310de 0x16442d9873880c3))))) (q (q (q (q (w 0x1cfc3aa8607062e 0x1d2419883330cae 0x8f42c8407392ae 0x7cc079408b842e) (w 0x2adc4ca807303fa 0x25443d840e58a62 0x19c0af40f38f9a 0x33406584730562)) (q (w 0x71c327826b08ee 0x32c13482008197 0x25443dd82f7132a 0x21cc0ee83310666) (w 0x240435f8825118a 0x2c02066c91d0cba 0x1f5c3fa8059007a 0xbdc17a87bb12a2))) (q (q (w 0x33455b88e905e6 0x21cc0a9891d0cba 0x18446f8587118a 0x24e414a8052827b) (w 0x1eec4a887d7020a 0x2adc17982f705ea 0x21cc31c865f019a 0x14e46f8061027a)) (q (w 0x3a066c2f70f69 0x8cc01e8015052a 0x294435d8939036a 0x197c48e865d00b2) (w 0x25443e8413d8c72 0x336066813d034f 0x254c3cc82670195 0x1f544a887b905fe)))) (q (q (q (w 0xf3456381fb027a 0x1afc461882110e2 0x6c648e865d1202 0x1b431d83f90839) (w 0x1e2c21688610b52 0x14a42e989930b9a 0x99425e85670752 0xdfc30d81dd0686)) (q (w 0x20643d28ab7132a 0x24744a6875900c2 0x240435f82990bee 0x14434880300a6) (w 0xbd427a8b228377 0x2adc47486650c62 0x6ec4a881dd0f86 0xa642fb87671006))) (q (q (w 0x1afc03085870362 0x238a0ddc0531202 0x3cc2e685b10ace 0xbdc2d4823d0802) (w 0x18c413281fb027a 0xcdc1e68ac70cca 0x6c42fb82990376 0x255c35f876713f6)) (q (w 0x18402980051202 0x6041b7413d8b0e 0x32a0d8c5a90303 0xbe2065c1fb05e2) (w 0x1f5416681050672 0x32c3dc89510096 0x1afc32f87370116 0x2bf455b81fb0cba)))))) (q (q (q (q (q (w 0x247448085310c72 0x21c44688337079a 0x1446188211192 0x32e09e805300c2) (w 0x1a7c31885ad0d01 0xbd44a8829703ba 0x200c433881905d6 0x16ac565863a8377)) (q (w 0x186c1a184850752 0x2b40dd8ab706fe 0x1d2439b82990bc2 0x2b1435f87590ece) (w 0x17c4480895715fa 0x17dc401886910d6 0x82c20f83808377 0x1e7c3d885310cae))) (q (q (w 0x27ec48087590f66 0x205c2d841bf92ae 0x25440cd804a8397 0x100411e81bf0396) (w 0xbcc17b86310a8a 0x2adc332876703f6 0xcdc2fb8901079a 0x18409e80cb0376)) (q (w 0x2ada025c053000a 0xf3446b8337019a 0x82c243888a8197 0x32c4638531158a) (w 0xbcc3188401047a 0x1d643b389fb03f6 0x255c1e68ab70cca 0x21b419b85f71202)))) (q (q (q (w 0x14025806111ae 0x66c58f404b80a6 0x186025888680a7 0x21dc13a85dd1555) (w 0x16841e483e7042a 0x2474384885f0b3e 0xd7c06f88468197 0x4f654280cd8026)) (q (w 0x2b12067c265019d 0x6ee08185f7142e 0x17dc31883191521 0x28437441bf8206) (w 0x16a4065887500d6 0x14f408a81bb037e 0x221442f887b100e 0x24043b3871900c2))) (q (q (w 0x1402589570e92 0x178414886e88143 0x255c3a485f710be 0xea425886188377) (w 0x24dc27784eb067a 0x217c403863b0c62 0x24043b387590bee 0x1bc14a8358837f)) (q (w 0x85443a8aab00d6 0x6fc2d485a10196 0x2a140af80150376 0x14f40e288770142) (w 0x21f442f887b100e 0x1c6444280610bee 0x12c48e865d1202 0x2642035c587000a))))) (q (q (q (q (w 0xf241f3887500da 0x1f144a984d90f1a 0x217c0818275020a 0x141a050c91d129a) (w 0xdd43e2852913e6 0x1d9c42f815310ee 0x18e432f87091202 0x77459440cb923a)) (q (w 0x116413c89530ba2 0x21d416380130f1a 0x6ec22580208377 0x2840af80650196) (w 0x1842fb806b10f2 0x19744808767110a 0x19da010c04b123a 0x84440406b858e))) (q (q (w 0x121c24040218096 0x46408283190cca 0x17dc01080528143 0x12c42f888500c2) (w 0x275c2144021800a 0xf64032838f1136 0x216c06f8167011a 0x2084262801306be)) (q (w 0x235c48e865d1192 0x40c26b846308ea 0xbf415e87c08097 0x223406f81c080a7) (w 0x186081851101e2 0x1eec26b84630971 0x1f5c03088bb12a2 0x12c48e8705020a)))) (q (q (q (w 0x8452e810310e6 0x56c046404b800a 0x10cc1c64061839a 0x3c606f8a848197) (w 0x21720ddc0df1089 0x12c0cd8a8501be 0x53e0a780128097 0x2ada0d4c1a90491)) (q (w 0x66c0dfc85b02e2 0x21c419b88ab0232 0x75c14d41c18096 0x16fc3df855b022e) (w 0x21a4431884515b2 0x1dba0e2c021000a 0x2a1438f827d01ae 0x2bec17a878f10a2))) (q (q (w 0x71419b8081158e 0x19744a782990336 0x240448e89570d7e 0x20602580210382) (w 0x112c11181ed1635 0x18657a80608383 0x18c20e2c103098a 0x1f1a0e5c5470a8a)) (q (w 0x13c457141138226 0x1ab44a783430152 0x12c06f8957156e 0x21c440188670042) (w 0x2b64422800510d2 0x66c42280f10336 0x1740e0802c8153 0x226c23488d115de))))))))) (q (q (q (q (q (q (q (q (w 0x37c0b3808d00ca 0x131441088c910b6 0x1d9c0e5891d0cba 0x2a419b8ab71202) (w 0x204002804b0336 0xec425140f18042 0x135c08d84630796 0x29a454a888d02b6)) (q (w 0x1ffc0b6802d12fa 0x45402980f115f6 0x1c6435f8103020a 0x72c48e87050cba) (w 0x2a419b89010ece 0xb602580810336 0x2a1417980a50edd 0x6fc0b8871f04fa))) (q (q (w 0x7ec3b381cb005a 0xcdc1e68901156e 0x84025819b0152 0x12e05b85be805b) (w 0x60a029c1a10b7d 0x196438b4081805a 0x158a052c4e30a06 0x65c0a9850701a2)) (q (w 0xf62054c85f10ee 0x1e9c23189a901a2 0x4143e2895109ae 0x2de09e885f0206) (w 0x1314046819b0355 0x201c081806081e3 0x33403d4061898a 0xb404088850962)))) (q (q (q (w 0x1e9c030806a80f7 0x201c43a808d01a2 0x247432e84c510fa 0xf740ce80ca80c3) (w 0x11d425c84d90f4e 0x41452087c508c6 0x1ba2035c8790206 0x21e4030806b0b7e)) (q (w 0x247432e870500f6 0xb442f88850102 0x154010c0050042 0x13342ec8634805b) (w 0x2bdc25a877880ab 0x7340ac807100de 0x12d45734061899e 0x1842638aff07b2))) (q (q (w 0x1c1420c84e709ca 0xe5c48e87090cba 0x18402a802880c3 0xcec19b827d042a) (w 0x22bc4088153154a 0x247438489010ece 0x2ab4096817f1122 0x1445a815304de)) (q (w 0x840bf817d10ca 0x2ca014c021125a 0x73425a84ad07ee 0x24744a68af71052) (w 0x178410580a080ab 0x17dc16b886f158a 0x27ec48087670eb2 0xa7422789570e92))))) (q (q (q (q (w 0x55c19d805514e6 0x5fc13788af02aa 0xe32030c15302f6 0x11ec23a88fb00fe) (w 0x18426b8003053a 0x40c14e844f073a 0x5540ab805514e6 0x5fc1378aad115e)) (q (w 0x5fc45a815302f6 0x840a9833a80ab 0x1bc25a890c80c3 0x58c57b8b270952) (w 0x168c545406b872e 0x5640e683c90b16 0x18c420085a900d6 0x1d9c29e85f70cca))) (q (q (w 0x2474382865d1202 0x1ae10a815304de 0x1bc056835906cd 0x19740b18b270952) (w 0x16341ca407b8e0a 0x1b8c37a83db087a 0x7341fb804506b2 0x56406e80d71052)) (q (w 0x5ec1cb806b00f6 0x255c4fd891d129a 0x22bc408815304de 0xcdc13e871f02fe) (w 0xa3c0f88162808b 0x440cd884f01be 0xc016813f11f6 0x1c7c13e804514e6)))) (q (q (q (w 0x204402a8061066e 0x54c4328aad155e 0xa4262817f02f6 0x14010891d0cba) (w 0xa449680208053 0x12c43a183d28053 0x144d4888510f2 0x6b2002c0210052)) (q (w 0x1d0c1c78881089e 0x21e42588153053a 0x140cd8847110a 0x2202002c0290042) (w 0x84014800501f2 0x862b88256800b 0x28fc13281691329 0x8600285710042))) (q (q (w 0x22b2014c2c1147d 0x177c2358863066e 0x2b0417185f5156e 0x14bc4ab8749126a) (w 0x15c40108029157a 0x9c41434021800a 0x2af42368a3f126a 0x16dc301402d8ae2)) (q (w 0x1cf403180ef1506 0x1162b8822f0a72 0x1402ac57d159d 0xc0c4a284b280c3) (w 0x9c41b983650d8e 0x1ae49a82e304ca 0xb7c04480df0055 0x1ac2a7845d145e)))))) (q (q (q (q (q (w 0x10b4395893505c6 0x84022815300c2 0xa4002402b800a 0xca441940298056) (w 0x14010802b0052 0x215c19b8a0c8043 0xa658288d910da 0xae431818b10e5)) (q (w 0x225c08c836b11b1 0x5ca022c8a710da 0x84022406180e2 0x227c139884e8043) (w 0x860cd802110ca 0x11648e87051131 0x218402280dd0179 0x116433880310d2))) (q (q (w 0x218a035c5130e41 0x3244564045808a 0xbb203dc8a1109a 0x544fb803f06d6) (w 0x1ec0cb82c90232 0x247432e8587008a 0x6201fc19b0042 0x18406f84190132)) (q (w 0x1c1438486a90292 0x240448e87190cba 0x200c4318861108a 0x127442e401990ce) (w 0x27b4075407b9242 0x1ee48e865d00f6 0x1ec44782731095 0xfc0cd80210032)))) (q (q (q (w 0x247432e82ec8033 0x1ee436803f893a 0x1c2432e81190409 0xb2a03fc045123a) (w 0x22c34385e508de 0x105c148853101c6 0x2284447884d114a 0x11403f88a3101a)) (q (w 0x1cdc4ab8749129e 0x640cd802115fa 0x37c22884a6808b 0x5240308359072e) (w 0x197438280a70d52 0x240448e83cf0e32 0x21a4430884510d6 0xfe01f88671006))) (q (q (w 0x1bf407382310019 0x5c417382e5141e 0x3ec56387ab05c6 0x1afc40688ad066e) (w 0x247432e80611202 0xfc431884d111e 0x34453807b001b 0x840028019008a)) (q (w 0x2b1c45d40198336 0x1afc03783e5063a 0x240431c81970592 0x224444f817d109e) (w 0x644328811115e 0x1ff426b40198336 0xfe17189348043 0xa140174045958e))))) (q (q (q (q (w 0x236404a803701ba 0x24aa017c81b117e 0x1144021407b8256 0x37414288bf0087) (w 0x19740a189b902be 0x10bc03c407f923a 0x22fc15f80430276 0x1c141cb82ef02a6)) (q (w 0x72c0214079923a 0xd6403c8337006e 0xbbc03f807100de 0x24043b38719072e) (w 0x82021c91d0e0a 0x247432e85bf0206 0x20aa010c005108a 0xcdc17185f50362))) (q (q (w 0x217449a8ac104e2 0x22742c3827a80e3 0x14fc42e88c5104a 0x253c32f8691008a) (w 0x24044ab86390d7e 0x1192010c0050042 0x9041ac890d085e 0x12bc17783d900de)) (q (w 0x37c0b385bf00c2 0x21844228151072e 0x54c433880310d2 0x1c1432e89010e32) (w 0x15043034045923a 0x7d417287550266 0x3042ad80870222 0x197414880df0b7e)))) (q (q (q (w 0x255c3a4894f123a 0x22f406488d280df 0xcdc0e5809480f3 0x24043b380df00de) (w 0xa14090835880df 0x25422882ef01ba 0x21740a88397006e 0x8ac037885310a2)) (q (w 0x1974480871902a6 0x255c4fd891d0e0a 0x1940e980ce80ff 0x59c06083cd0442) (w 0x1fc425889d0522 0x255c32e894f008a 0x1430a8021123a 0x5ba010c19b0032))) (q (q (w 0x1d408881b303ea 0x16fc01d886d0182 0x253c42b80df02ce 0x152448e89570cba) (w 0x10a03fc0210336 0x10e429884b0ffe 0x3040d9806f112d 0x255c4a780450086)) (q (w 0x1314002861500fe 0x10e010819b0032 0x21b406081b300dd 0x742022c957129e) (w 0x283417382e50466 0x105c19b8ac70442 0x1afc40d88bf11b2 0x247432e80611202))))))) (q (q (q (q (q (q (w 0x111c551407f8522 0x2062b8827908ae 0x212c18a8a871371 0xb8c33f877e8117) (w 0x37c31c893504e2 0x204016808b0a72 0x10c0cd815306ca 0xbc436402d800a)) (q (w 0x240438c80df150a 0x66c0168857112e 0x114403580c2805b 0x131442e8037028a) (w 0x1afc3ff884510a2 0x253448087670e32 0x1ffc1cb808d123a 0xbe26288531096))) (q (q (w 0xb6c0fa81b302b9 0xde14886d10222 0x14ca01dc03b002e 0x2452035c3b301ee) (w 0x152c060408b8ffa 0x286274810a8133 0x22ca053c9510f91 0x69407f4007800e)) (q (w 0xb6414482e30be6 0x292c01981d305b6 0x14e41f683e1071a 0xf411a800e8067) (w 0x283458480d5036a 0x6e41ab400f802a 0x1714488838c802b 0x218c44c8860807b)))) (q (q (q (w 0x154452240ad90d2 0x19740a98a850dc2 0x11ac51540b3923a 0x30e3a08144817b) (w 0x13cc19f86e50c65 0x103a065c9010ece 0x1f843f789ad139a 0x1fa404d810e819b)) (q (w 0x4a04dc7bd067e 0x26cc00940cf84be 0x35e183801281a3 0x4a06ec7fb0025) (w 0x96c00940e7923e 0x3be56a801281d7 0x4a07bc8f90025 0x51c00940f984ee))) (q (q (w 0x42e17d801281ff 0x4a03bc0770025 0x1c400940818102 0x14bc51985388027) (w 0x43e0e9898680e3 0x46e55080050fe5 0x2b1c36389450351 0x1f8c3f08abf0fee)) (q (w 0x2ea090caa1000a 0xa742278469121e 0x1fac001812114da 0x2ee55080050fc6) (w 0x4b43f183370015 0x1f843fc80bb119e 0x2e55080050fe6 0x10b428b84430b9d))))) (q (q (q (q (w 0x159c3378489024e 0x99450d84b115fe 0x2adc1b687590e0a 0x2c3f38901123a) (w 0x2afc3fc83370fe6 0x1fac3fb87ef0fc6 0x2a8400282cd0fc2 0x10b40c5400b8d2a)) (q (w 0x1f8c1a387e08177 0x4861668aa1000a 0x108422c89510311 0x4b60b5812b8a56) (w 0x1a54005892d0241 0x486007815e8017 0x2192099caa10889 0xa0209ec7e10086))) (q (q (w 0xb343f98aa10086 0x1f8a09fc1750b0e 0x1782099caa10266 0x4ca0a1c5470a82) (w 0x51631c891b0d2a 0x16fc1ec8a1904e9 0x2a8431c891b01be 0x1f820a3c9a91402)) (q (w 0x6cc0e841498d2a 0x59c06085bf002e 0x5464a8879c802f 0x54e31c854b0ab5) (w 0x55631c891b0265 0x36c32783eb0241 0x265403a823b0662 0x50c31c891b1252)))) (q (q (q (w 0x1d614889570e92 0x5d406dc0c911b1 0x161c4ab87490286 0x122090c86d0522) (w 0x168a024c3e70332 0x1f4c10a83c90b52 0x1fac46782211456 0x11ac2f381190fc6)) (q (w 0x566148833b154a 0x168412882530299 0x88450682150206 0xa4419d8881066e) (w 0x48429e8aa10646 0x3c542414d8d2a 0x3243fc8a3d14ba 0x255c48d87490286))) (q (q (w 0x36a007c2910c72 0xa444ab87490286 0x484496814c81b7 0x246c02987f8829b) (w 0x6840b8415b8c72 0x56c19b8ac70fe6 0x1fe20aec9010d7e 0x246c166815f85da)) (q (w 0x2c140b841638c72 0x240435f8ac7066e 0x5d40ae81630fe6 0x544d5415d90da) (w 0x231c44b8061010e 0x27ec48d8171022a 0xb4416781b712ae 0x197c1728b0d051e)))))) (q (q (q (q (q (w 0x2b1c1e681fb0c72 0x24043b381cb0d7e 0x161c46c87f3066e 0x534005861502ba) (w 0x21e34a886d02ea 0xd2a0a6c7a30071 0x57634a80871542 0x21a004c0090841)) (q (w 0x14a043c15d125a 0xd3a0aec6391236 0x16fc2558a2b022e 0xac3a083b708d6) (w 0x1f840ae886310e6 0x10442c3886710ca 0x56a08bc6391236 0x50c2c3800f0192))) (q (q (w 0x45c4ab87490522 0x1c8208bc695028a 0x24043b386bf09c6 0x5760ae87e0828b) (w 0x16c41a1823d11d1 0xb4c1db8437075e 0x218c271818b0e82 0xd543c589b702ba)) (q (w 0x1d9c35f86150b0e 0x217c43388031202 0x21c00588731542 0x57608b88650d2a) (w 0x246c3fc815b0215 0x25da085c2cd0c72 0x2b1c13282e301ea 0x1afc0858155079a)))) (q (q (q (w 0x2c043804f1202 0x42e34a815d022e 0x11041ef80eb0ba1 0x266435b40eb8b6a) (w 0xf9c2cf8193071a 0x16dc51141558a7a 0xef4485823882b7 0x147c4af878482bb)) (q (w 0xf242d48a3882c7 0x8540b7c5a70b42 0x29ac069807c82e7 0x25da03ec8650f4a) (w 0xf435b82450712 0x189a01ec04f05ba 0x56a027c0f50c22 0xc4417082a9085a))) (q (q (w 0x56e507804f05c6 0x2961e880650149 0x2a840858355064d 0x37c50a410b810e) (w 0x42a0bdc7e310ee 0x1f82085c08713e6 0x2a84432885f0042 0x1f8c01288868043)) (q (w 0x626403887910ea 0x1fe4412806f1175 0x50c0c480c9113a 0x18542c389570e92) (w 0x2c55080210522 0x8a037c0870216 0xc428a84af03ea 0x37c3a180c10ab6))))) (q (q (q (q (w 0x1eb407688790fc6 0x18e42a589010ece 0xa444ab87490286 0x106c0ab8b108047) (w 0x16a41e487d3039a 0x283410a85a10b4e 0x8ac01183370442 0x255c19d894d13f6)) (q (w 0x29cc1cb8291123a 0x2a84037826f0646 0x14f4085800b0c2a 0x227406488748063) (w 0xa444ab87490286 0xba4069871a80df 0xc634a803081a7 0x2a8442f887b0311))) (q (q (w 0x1f820abc6950216 0x200c434886101e2 0x287c02740f18d2a 0x2b1c54282e30206) (w 0x42c44e87e701be 0x2c04389010d7e 0xc4456388268317 0x374533804f05c6)) (q (w 0x37c0464193816a 0x8ac3fc88cb032f 0x154a0ccc95713f6 0x9458687ef0d32) (w 0x2b1c0e582e705ca 0x14bc0cc8337079a 0x1afc2c3822b0326 0x18e432f89010ece)))) (q (q (q (w 0x62c262895713f6 0x1a540ab810b01e2 0x96018800b010e 0x3f61e680fd0f75) (w 0x1eec17489cf0fb5 0x64e48086bf0ff2 0xfac00a82cf15d9 0x18458681150222)) (q (w 0x1e7417382e502e2 0x2b1c3d8879f0f5e 0x3f40c980fb066e 0x1afc30a8587004a) (w 0x18e432f891b1202 0x3c40c5895713f6 0x2c34a81570216 0xb4404640158062))) (q (q (w 0x2b1c17382e5161a 0x1fac45d8417066e 0x5440888af1162 0x13140ab80f10316) (w 0xc434a810b0b0e 0x18e432f89010d7e 0x1fac0a287e8802b 0x55c00c87e10ff2)) (q (w 0x1a540858aa1002a 0xfec31740158016 0x53420d818f0bea 0x146428a84ab095e) (w 0x21ec43c87e30e86 0x1d9c1cb8587059a 0x27ec48e894d1202 0x4335402592ae)))))))) (q (q (q (q (q (w 0x95406c80e1023a 0x18e432f86ad0e3e 0x2d406e86a48003 0x16dc4f840b58d2a) (w 0x159c53185cd009e 0x1dc05a852f0a9a 0x1de160869502fe 0x256430489a10e89)) (q (w 0x27ec166814d141e 0x46459340b592ae 0x221c06f802514de 0x2d403b887b0fc6) (w 0x255c48d89fb0456 0x1eb453983970c72 0x541378323053a 0x21c55080310d2a))) (q (q (w 0x51a00ac10b0016 0x1e92012caa10216 0x1e2c1a289b51246 0x1841778551023e) (w 0x1c1431c891b01be 0xc62628803123a 0x1e94030c1dd1245 0xc43f081950322)) (q (w 0xc64398aa10a4e 0xc405680df0291 0x42c4348861072e 0x24743828025002a) (w 0x197c2a5827a8063 0x1d2414881430c72 0x1843dd407792ae 0x149c55081950322)))) (q (q (q (w 0x1bc41280770ff2 0xc414881430192 0x161c55089570e92 0x9601280150216) (w 0x1e2a018c0df135d 0x15440e2810712a6 0x1a543f080df0b7e 0x246c43088691006)) (q (w 0x54012810b0c72 0x2dc0c14061810e 0x17ca037caa10fc6 0x3ca03bca670cfa) (w 0x27ec1158131011a 0x1a644bd408d92ae 0xb4403b852f011a 0xb945868289059e))) (q (q (w 0x2b1c0e581fb05c6 0x66407d8337079a 0x1afc2c384c50316 0x18e432f89010ece) (w 0x1bc030895713f6 0x42c00a80250d2a 0x223a005c00b010e 0x18e448d851f011a)) (q (w 0x1dc0a8809a80ef 0x7ec1728b0d05a2 0xcdc1e68ac70396 0x1bc005815f01f6) (w 0x1afc3b3891b0cbe 0x42c2c389010c72 0x1a540308015059a 0x24b400a400b804a))))) (q (w 0x7427f400b8016 0xd4a00acaa10016 0xccc19881f30366 0x152c55b89950c52) (w 0x255c3a481430c72 0x258522 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1825565434967086706165745885364252),(1,14698537099),(2,136352328269855),(3,128657893703713),(4,1013423728498032673),(5,129208052826167),(6,22747306789301114769585999510279095110609343348767),(7,4422025855047491417214867441377312),(9,616566985867966611231621955616),(10,1117024664755322935),(11,421997657215537715698525214501972268548127),(12,554663031657942712200563261471),(14,9150643533478849101855),(15,1040418382992457758),(16,596754806382348026503324188704),(17,2497944825348013587684853895525926632939601953),(18,34760380742478040651980832),(20,72543592795063481813966879),(21,8043618138999738548256),(22,4685791277847899815895538187108383),(23,2776755873386424866066712439681071240496545823),(24,37781108826483328880467997),(25,3456935409583053020034272996305668249305407510),(26,596753295262052562554144948255),(27,51509917566327511716459643920892116998),(28,9187577556224219463794),(29,51509917566327511716495674917269979151),(30,616566986015756821275740684402),(31,136905372786745),(33,4543769840549461799902350890237983),(34,39880612698874125022642422969746587679),(35,539798683504848137909903155339),(36,1080993118353580239),(37,767609264803806736584045494303),(38,13892722831),(39,1121528812058116210),(40,131954281529377),(41,86446867058562751019614239),(42,1121528813870252146),(43,13651108587333000847410),(44,292766414190927901),(45,85216178167850),(46,20005697620896121648315124561240134716284744237087),(49,1085496717980836020),(52,2312355644552888195229675807752209),(53,262474119626695511361494548551),(56,111834309324524156749307959),(57,4036603680928788252923396045226849947414233122),(58,156547503022130524921509547792790169321503),(60,70726403676010058506231840),(61,120410281844875),(62,554663030919892766233954017312),(63,594245978389174782601524936735),(64,9187564043224971616370),(65,7890565455356656166736593024065546),(66,11585037196439035723821),(68,837769590611574838),(69,75264524660127114852950131),(70,2564891970904575058307277906340993455838396438),(71,3025581310300999901210),(72,927828394523099279),(74,2535548817783681855997861691645974),(75,32040223802813787805122570),(76,15975398314228903624735),(79,34760011924690706729615386),(80,4612095891077415190557),(81,127007486197895),(82,34396309974414803435981546354309849110),(83,1013429773194182684),(84,557138911736513472750294401055),(87,517972787932028935),(88,129208120205519),(89,62266542601589531305304086),(92,71032915284526946693070962),(93,941321048107474976),(94,563013181850214474),(95,86442144147048117584379915),(96,11437499272096353927199),(97,309519467896989797945839239200),(98,136904701427881),(99,13356005718149585920045),(100,309519770349819128640803627040),(101,9187307279764779655197),(102,7505105642341250392962945882972190),(103,1400999),(104,1058470171139219629),(105,37783174906860529969791001),(107,129206509478033),(109,72539792405432002268291104),(113,13355924648407215857675),(114,4036603680928788252924302813378536114420465696),(115,1121525515335049330),(116,1540284404378034201),(117,132506923425997),(119,7674638256168789745799),(122,136903493353586),(123,127008761307271),(124,1121528813870243985),(125,4611978784842451255321),(127,9187518994583374667840),(128,11437499272096421175327),(135,50474866843942231130456086),(137,1013423171090743320),(139,71032656976051871058157600),(141,136355549495454),(144,8855495603555316195360),(145,136904701190297),(146,707150362641645626),(147,2765553771718734384636165637850084502005211191),(148,517972787932479526),(149,72846082531393677063364641),(150,8892344059007882240033),(151,131956093870227),(152,2398342472198974070813),(153,708172734500929679618472337440),(154,1121528813869211697),(155,1121523315976560841),(156,1121520566727778418),(158,4543769840549461993567030472032288),(159,4868360204402311825210544843317280),(160,1058472921126355058),(161,203417369485362),(162,75260244393928289509924896),(164,12482723870),(165,15503515783),(167,132506990575761),(169,30790016974879),(170,616566986015756821275740831859),(172,39050656755415360185345861190825730081),(173,22747306790660250111191101456408018703733557256224),(174,8376905069276337713095357250363442),(176,1288047087694561294),(177,309512515282083773738687660063),(178,1121498023584948377),(179,1288059732145463310),(180,16712007737),(182,123707273224246),(183,581900129045392941349270601788),(184,18136064266755552825303066),(185,581900127385037355377347756075),(186,1966144),(187,306084846928036256627459973148713239285882166704406562),(188,8043618148895544500275),(189,4422040710327962778727221691867168),(190,8265123232001669980187),(192,37783211994006760236449824),(194,1121520566324584562),(196,4543769840548428714662086400466976),(201,47758178243458351986303008),(203,282281462117691527255382294559),(204,569500175216455694426812375072),(205,183),(211,131956496080924),(221,837769590141607959),(222,1080993112984207494),(226,542252195393240659585870848027),(227,14905419600110310195234),(228,95117554827398),(229,208915598712892),(230,56630151036942),(238,105565599793213),(239,72544183289052020098908275),(242,37783212025555599678210098),(255,1612345298024603689),(260,34759015656392787813941270),(263,299616248522722925113529073690),(264,1058472916629209118),(269,123617277192009961460531234),(270,1342130966025822218),(271,15772000427),(272,562985691509047338),(274,1121528814071316649),(275,129207784562827),(277,196828017057827),(279,1121525515335147634),(287,1058472919582457970),(289,75263971181233261386203250),(291,2332739577330310856690096788619295),(293,75264524642091273853288628),(294,1121528813870252205),(295,2434136759790973803798492227059736),(298,1414163272303001611),(300,1450155),(302,284745856257174233466464870422),(305,136905372786865),(309,30225064172449968842620944),(310,1008903634921177121),(311,8486511185786645037089),(314,8043645209524696244251),(321,4868357695575204095682181102698528),(334,1008911880251637793),(336,120410079911963),(339,11806479192865622065184),(344,1823976541990764550),(345,34759975017691210404069407),(346,1625818158386462726),(347,247603725516224686323537100806),(350,2398342472750273396767),(352,16174686353),(353,9187564043225844498547),(355,10551893412126692425745),(357,51509958133621389988142747642973274122),(362,6491138615640113003696900110884896),(393,9187523489386238115992),(400,1080969474289180705),(401,8265006138415519318049),(403,123158188392481),(404,1121528813870293106),(406,481941791085035599),(413,1008911880251473953),(419,74960116142554318320697374),(424,12214255646),(426,16174932113),(430,837768498281513018),(436,234984163611756619906005992062235605587249794872762394),(439,1441187618913452064),(443,33801217365467661710456948560858443338369357676578),(447,563016481593032760),(457,309521584070535900715809177632),(467,37783211921949166198521888),(474,108816532174561988472799270),(486,562985691509030944),(489,442401),(491,12175256455500821782538),(498,14351814606019314769930),(500,9187564043225441599641),(501,14351832620417824284678),(515,132504910127280),(518,1819518574713471015),(521,1115125743146102711470055765401584230054576134),(528,105563720744993),(548,12212194965348715659298),(552,1837523630058840140),(557,8855486617253091852491),(573,120410684416114),(574,2535548817784198423395765091368994),(583,75262495293066586417733690),(588,96768433111182),(589,8265082710607321956496),(590,4612122917622981591071),(608,34760233285619041287200806),(639,1966110),(643,539804123892523433964757057568),(646,264946977058590268120166260767),(666,1080993118353195178),(667,11806479192865622130736),(668,129208120270962),(669,15705358563),(670,15436898419),(671,15705333875),(677,3547447),(684,1040455772562309254),(685,1396146674501828639),(697,371),(702,136905372598441),(733,1121528812595183789),(735,1288059732145463322),(746,9187564043223227007144),(753,579425458704447166655320440862),(760,8634112156672665083962),(771,921139219441970303187357696050),(772,136905641074802),(773,9187537018878160076914),(782,1693419988130136120),(788,11437499272096421175334),(791,1711436585663037532),(792,1711436585663037500),(796,432),(799,3691708065215589379378009461702673),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(815,3547451),(816,1121528813870399654),(822,3318043),(823,66528238829624),(834,4125806661722910743014263376384913609589063714),(840,9187564043226314293363),(841,3186987),(842,159),(854,30790016974870),(857,1121528814205984976),(878,131951194357894),(882,16711614581),(883,98967590625448),(884,12885426230),(895,2066283061724913590286),(897,9187564045425672847533),(898,3514711),(903,864790096045736000),(905,1085496168627437740),(911,32989308665882),(923,3416427),(932,3449203),(937,127008760971335),(952,100066162573335),(954,11806208973589243494429),(961,12765561280206010277919),(967,8043618185727237677083),(976,8634112154473641828406),(982,1008911880251703329),(1001,563009333223759931),(1006,94911671576630870917136428),(1022,1121528813870276723),(1026,837749804301860922),(1043,98967590600828),(1045,1121528814205984944),(1049,132505379938449),(1051,8744693534779314937998),(1068,70730646814484620961644594),(1127,1008926173902381086),(1130,9187564043226246914162),(1133,12482723894),(1140,35738154827808),(1147,1058473471284658290),(1149,67706930159792552986853409),(1152,413),(1154,517973337956999210),(1155,129207314800787),(1156,53332220182560),(1157,3383611),(1165,3547423),(1166,428),(1170,616566985978863333128657305807),(1174,1843233),(1176,11437526296992653131814),(1178,136905372786872),(1183,136905372786805),(1192,15100780697),(1195,420),(1200,1121528813869989997),(1202,15100797081),(1203,3383607),(1206,129206173704365),(1226,35737886392352),(1231,93702598165047054264844328),(1232,1121528812594897041),(1236,1035941176878358592),(1238,8633787858466026315806),(1242,15100747921),(1243,11806208971389213605905),(1249,960671696029278924051612762146),(1254,1116979576859156510),(1259,132505379938511),(1263,7084369466306188484638),(1269,9187564044874642219212),(1272,9187500967539139477657),(1273,16175079631),(1276,12886204480),(1277,3449191),(1280,12885426206),(1282,136904768651379),(1283,8634112159971199967296),(1286,517946946456313882),(1287,136901345615986),(1289,132506252378321),(1293,13872496536165609381943),(1296,120410818691186),(1311,1121528813870252208),(1319,916146359718113023418067058738),(1322,9187564043226314449072),(1336,416),(1337,8265069192108837552161),(1345,136904701657257),(1346,17594266632214),(1349,8634085138376321482785),(1350,616566985868164850988013240472),(1360,193),(1361,75264524655623512339390578),(1362,8265123235304366096417),(1366,9150593972440189042721),(1367,1008911880251736097),(1371,35738154893344),(1372,187),(1374,1044962122311278798),(1375,9150449851754554531870),(1376,136905574195431),(1378,63779392733266),(1379,11806479192865622130720),(1380,129207314784371),(1384,16175079636),(1392,16174686381),(1403,56630755057686),(1405,96718677800160054364004384),(1409,136903225057395),(1410,1080983769818849307),(1412,517946396431958042),(1413,130306826453197),(1423,579425458704555253046377447483),(1424,96721149956651034312310814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1fac258837f0ff1 0x18616687f713be 0x122c261840102b9 0xe4c0c083a70d7e) (w 0x1fe44e68afb066e 0x1fdc2c389510f3a 0x70c3ee406f8522 0xac43478697133e)) (q (w 0x259c48589310036 0x83c35f810d0212 0x1ef419a877504ba 0x1fdc2a4858700de) (w 0x18409682910fb2 0x1fdc4ef87e10fc6 0x2a84005801d059a 0x84200ac695002a))) (q (q (w 0x2c550801d0d2a 0x1b942f04015802a 0x9200ec5730037 0x5e456240618a92) (w 0x1be4ab87490bc2 0x1f84432804510c1 0x5430a8aa110be 0x20941738684808b)) (q (w 0x6240648333004a 0x1141488143063e 0x2c2a485871542 0x1d2431c865f0c2a) (w 0x1de024801512ae 0xa743d680ef0ab1 0xaac22d807702d6 0x33c12c86e70abe)))) (q (q (q (w 0x8542cf86951506 0x2a8402485350b86 0x1a4203bc00b002a 0x2c00a80770116) (w 0xa842f240779592 0x255c3a482911612 0x2a8409e885e810f 0x1f8419180528137)) (q (w 0x85404386951542 0x18e448d83e70b4a 0x2a84191804480a7 0x48c4f88622808b) (w 0xa443d685e10bea 0x14c34a8045027e 0x1dc2e1852f1542 0x544ab87490016))) (q (q (w 0x2c0c160845c808b 0x26a029c6b31056 0xb0a043caa10646 0x11404580530b2e) (w 0x2b2403b800b002a 0x14e34a809a808b 0x219443980bd10c5 0x161c007813280ef)) (q (w 0x1a54045c6391236 0x2b634a81588137 0x2b403886951549 0x2c550809b00e3) (w 0x1182056c9570e92 0x1554212842b009a 0x1bc2fa86250aee 0x16943d2852f02ca))))) (q (q (q (q (w 0x11ac1e480e90b3e 0x2b4432886300ee 0x170c022891d0e0a 0xc8a037c0150016) (w 0x3c44040778d2a 0x1a5443685871542 0x21a05ac045015b 0x1d2403840b78d2a)) (q (w 0x1c60058aa112ae 0x1bc05a80b7008a 0x11404d886c80df 0x1bc55080d7064e) (w 0x2b403880b680df 0x1be022806f00e3 0x1f449a8123091d 0x2c00a806f008a))) (q (q (w 0x1f4022808a80fb 0x2a8407c83270d2a 0x1f600a806f0016 0x98c51f4087810e) (w 0x21a015c02b085a 0x2ec07f40878d2a 0x21e444388770a0e 0x2c2c38aa1001e)) (q (w 0x21c03e8045002a 0x15c41f48a04801f 0x3e34a800e808b 0x3c34a80450f59) (w 0x54005806f1542 0x48c18485d4801f 0x161c06d4045926a 0x2a8408b80531102)))) (q (q (q (w 0x14c570870280a7 0x14e007800b002a 0xc05189070391 0x1be007800b07ce) (w 0x10417282e7012d 0xcdc110871f0002 0x1a5419d87d90fda 0x5fc0c384c50b0e)) (q (w 0x7d44e1407d8522 0x1fac34980c10ab6 0xa442c38695043a 0x1042a588af1022) (w 0xcdc11086390e3e 0x2dc148807d1176 0x3c1188aa102ea 0x25b2020c06f00a6))) (q (q (w 0x1c0c581827f0936 0x1bc020807d849a 0x106007800b002a 0x126438881d30131) (w 0x9b43f1804d0f06 0x1a54271846b053a 0x217c43c888710ee 0x87c02080531542)) (q (w 0x2a8403b406f801e 0x155c0b484c080ef 0x12640e9816f0a5e 0x233c235804d066e) (w 0x2a9414e833b04da 0x21e34a817f043e 0x37c0be810f0931 0xa7413687eb009a)))))) (q (q (q (q (q (w 0x1a5403b821f1542 0xa4404388bb066e 0x2c550806f00ee 0x104029800f002a) (w 0x1340208070809b 0x54007804d00fa 0x1ac047400f8016 0x9d412384e509ce)) (q (w 0x1f8c0bd846b0566 0x2a8443d888710ee 0x2c420885490b0e 0x1eaa020c2910016) (w 0xc60b18031014e 0x11ac4a880a10f79 0x34c01887e90f3a 0x3c058804111b2))) (q (q (w 0x1a5443682910016 0x1a5455080088063 0x27cc00780310013 0x1b437f4031801e) (w 0x14bc4b081e48083 0xc4c54681dd040e 0x1043f189650322 0x221c43a878d0522)) (q (w 0xc41668aa110be 0x149c5028ac10bea 0x148c22c893505c6 0x48400a800b0ae2) (w 0x2444024041801e 0x134c24c8027008e 0x3140d785990b2e 0x17540228a830406)))) (q (q (q (w 0x2a8413187031056 0xb8c0304027926a 0x2a841258041004e 0x281424b852308b2) (w 0x149c5608935058a 0x4842b8800f0ffa 0x1a5400580150062 0x9c496800e804f)) (q (w 0x90c068838c801f 0x3dc11381bd030a 0x14e409b804901ce 0x2c0078015004f) (w 0x217c01688648063 0x25443a40419542 0x201c43d8879110e 0x2a8401688b4808b))) (q (q (w 0x3c2c3801f0062 0xc402080450016 0x3c2c3801f01be 0xb634a8aa10016) (w 0x7c0cf80df0165 0xc4c34a852b136a 0xf841c68577157a 0x2e40248a830c16)) (q (w 0x161c550802d0282 0xb3400580150a72 0x85402d402d801e 0x2e4019823f09b2) (w 0xb34005800f02d6 0xc601686390a96 0xc4552817d06d1 0x5fc19b86390cbe))))) (q (q (q (q (w 0x1eb419d80df02ea 0x161c550801f053a 0x5400780270a72 0x1a5401680770016) (w 0x7e016816b0a4e 0x18241c683bf00a9 0x8bc01c88f700c6 0x3c29c801f0ae2)) (q (w 0x2e166800b002a 0xe001812f0db9 0xfac2fe81f50c9d 0x31c2df80c10ab6) (w 0x280443f8a07163e 0x246c1668807110e 0x29c439b86390a96 0x255c3a482910286))) (q (q (w 0x14c40638606801f 0xdc172874f0826 0x16fc2ad83eb022a 0x152c48d80df02ce) (w 0x50c53887370c72 0xb544ab87490522 0x23643f982830442 0x3c03c881b118e)) (q (w 0x18e42a589010d7e 0x44001400f8522 0x2c550886d001e 0x22d2001c11b0c2a) (w 0x22043f98aa10086 0x293a007caa10006 0x2c4ab87491542 0x3c16680290522)))) (q (q (q (w 0x822007c7f310da 0x7d4165824f022a 0x37c060855b0366 0xa440a186390a96) (w 0x1fcc008c9570e92 0x1cdc2fb80c70bfa 0x179423785e114e2 0xa444ab87490a62)) (q (w 0x1dc3d680ed0676 0x2a840078a8b04de 0xa007c6950016 0x1fc44b40038d2a) (w 0x21b455088810fe6 0xb340ef86950006 0x24b400740038016 0x1406640038006))) (q (q (w 0x7e40eb82b6801f 0x17f4094854d08de 0x26a406380e30bca 0x21d443f8a07163e) (w 0xb34403887d110e 0x50c538873713f6 0x564ab87490522 0x7e00286950199)) (q (w 0x37c0b3803b0b7d 0x152c48d87f30182 0xc43685490c72 0x2a8402840038d2a) (w 0x18c2001c6950006 0x1d4c01140278dca 0x14060861503a6 0x14fc55088070fc6))))))) (q (q (q (q (q (q (w 0x8e00586390a96 0x2802014c6950641 0x46a016caa1000a 0x13140cc40318d2a) (w 0x1745824033913a 0x72c0b8881b119a 0xc46c8337158e 0x5d4018861510da)) (q (w 0x2c48087670d7e 0x12ac0bb400389fe 0xe5c0618451095e 0xe00188b48063) (w 0x2a8400180291169 0x21b409881a68007 0x1ed2014c1750006 0x1fcc014819301f6))) (q (q (w 0x24b434a886d02ea 0x4d44ca40038006 0x2ac08e40299212 0x39403a88b2806f) (w 0x18a401281b303aa 0x29c439b86390a96 0x255c3a482910286 0x1cc04283768073)) (q (w 0x27ec31c865f0a62 0xa440a18a710e6e 0xee17389570e92 0x255c3a48aa1003d) (w 0x19c05f401f8016 0x1ab2020c6391236 0x75c15883e50526 0x71c3278735076a)))) (q (q (q (w 0xdbc1a083430436 0x255c4fd89010d7e 0xed405782b4808b 0xa4c16882cf02c2) (w 0x10402282e3003a 0x841aa878b136e 0x246c48086bf0fc2 0x18544ab89fb0c72)) (q (w 0x219c4018003003e 0x17c4550885f10d6 0x1a5443988690016 0x4040ff80168043) (w 0x221c3f185fd018e 0x21fc42c887d140e 0x27ec31c854b1236 0xa440a18a710e6e))) (q (q (w 0x1fe200bc9570e92 0x240435f8ac70072 0x209401d88ca8073 0x32c01b85e48077) (w 0x1fac3f789ad028a 0x193c135866d0106 0x9540da8233038e 0xcdc1e68221141a)) (q (w 0xb8c17282e70076 0x246c00b80790072 0x50c30a86390cbe 0xde4ab87490522) (w 0x2b1c012882501c9 0x29c439b89010d7e 0x255c3a482910286 0x8434a80368073))))) (q (q (q (q (w 0x7e00f800b1542 0x19b408e402180ee 0x40948a0d081a 0x38c1cb83370022) (w 0x17dc2fe846f0456 0x17842f28a73002a 0x4ec1aa80ed018e 0xa743d6853100ae)) (q (w 0x1a5419d826f155e 0x7c00380031542 0x1cdc4ab874913f6 0x84148800b14e2) (w 0x244fc80168003 0x4550885f002a 0x10402240098016 0x149c0d1878b136e))) (q (q (w 0x240435f836f03ba 0x2c43588671006 0x2a84002861510e6 0xc4f980008023) (w 0x2cc168801c802b 0x1e944a88015136a 0x1400882e305d2 0x240008aa10fc2)) (q (w 0x1a54434800b0be2 0x2c550800e8023 0x20c37285e2801f 0x6d4119864f04d6) (w 0xcdc11083cd04aa 0xb8c17282e70076 0x2a8400786150072 0x1e431c865f1236)))) (q (q (q (w 0x4414881430012 0x1a5400589570e92 0x1942000c001125a 0x1afc4db806901aa) (w 0x6ec16c40099202 0x54c004826b03aa 0xdbc4ca83410686 0x240435f8001059a)) (q (w 0x219c40186390a96 0x2a84439886910be 0x16ec507835c8013 0x1e9407a89d70afa) (w 0x24171885f05d2 0x2a8400280030002 0x21840e28a848013 0x1400481bb001a))) (q (q (w 0x40058003059a 0x21a4550885f1006 0x1e2a004c14910ca 0x149c0d180df00d2) (w 0x1afc000836f03ba 0x3e550885f1202 0x4617180f515a1 0x2a840008005001e)) (q (w 0x2600481490006 0x40c510803513d5 0x62424e85bf10ee 0x21e444387e3000a) (w 0x40018aa110f6 0x2400586391236 0x2a840028346801f 0x16ec4134015859a)))))) (q (q (q (q (q (w 0xaf40044017941e 0x11042be8016803b 0x400180f5009e 0x5c019800c802f) (w 0x22ec0c9801d05c6 0x54000800b059a 0x360048003001e 0x11042e885a9004d)) (q (w 0x24043b38017809e 0x101c1c6401d85c6 0x2884313857b09b2 0xc550801d0032) (w 0xb8c1e682650002 0x2b1c19b81710206 0x3400489010d7e 0x36004800f002a))) (q (q (w 0x5c1fa80310fcd 0xb8c17282e7009e 0xcdc1e68ac704ca 0x1fac3f787ed0fe2) (w 0x185400687f90fb2 0x1afc000800f002a 0x2400589010ece 0x27cc001400d8006)) (q (w 0x2a42628196801f 0x21f43f1800f10ea 0x3e0008aa1100e 0x760c989510fad) (w 0x406f808d0225 0x5c408c80fb0262 0x240435f8ac7066e 0x99417180170012)))) (q (q (q (w 0x7419b83cd158e 0x1afc00080030262 0x3c00a89010ece 0x4456340178012) (w 0x3c00a80170ff2 0x240435f8001001a 0x2634a80030012 0x2682006c9d71249)) (q (w 0x14343878aa50272 0x2bdc28a8519141e 0x37c1128a731352 0x1eb43f182c106aa) (w 0x21f4003853b053a 0x24005869510f2 0xb40018aa110be 0x1dc004400f8002))) (q (q (w 0x16b428b87d28023 0x18042ff826b024e 0x14dc53981fd0cde 0xd540498a1b0962) (w 0x2ab455f87d90fda 0xa7419d826f0fd6 0x24043ac86bf059a 0x2c0018695000e)) (q (w 0x2a84002800f0012 0x11ec47d400f8022 0x3bc2e08b0b00f6 0x4e4419814f1342) (w 0xb043d6842102d6 0x17c2e04011853a 0x17440328837013a 0xcb41e7842d039a))))) (q (q (q (q (w 0xb045398011154a 0x108414e826f06aa 0x1a54003816b0a76 0x2c00080031542) (w 0x22000c00f0012 0x1f82000c001125a 0x1a545508005002a 0x8c43894007805a)) (q (w 0x7f430e860104d6 0x63450d84b10ace 0x2613289010eb2 0x2c84004812b0fd5) (w 0x1fdc3ec87ed0ff2 0x2a8400282cd157e 0x2c00189010d7e 0x1a54016800702d6))) (q (q (w 0x74c01f8628800f 0x18c2004c53f0cc2 0x1d9c41585a9127e 0x3e44382631202) (w 0x1a543f1803f0095 0x246c0008007001e 0xc42f86390a96 0x1a54011400f9542)) (q (w 0x2a84443885f0002 0x3e40404011801e 0x3c0088015864e 0x1c00080031542) (w 0x23541318712801f 0x1c2b8800f0012 0x217c31c854b0002 0x2600580031542)))) (q (q (q (w 0x28fc26a84231579 0x77413287fd024a 0x245508ab7132a 0x2c29f85710aba) (w 0x131400380010006 0x52c432802b007e 0xc005853f0cc2 0x92007c001000e)) (q (w 0x242a4800f007e 0x3e00380010006 0x1a5434880f90539 0x2c550853f001e) (w 0x3e00180070002 0x18bc25789b708f9 0x20ac2fa878b0b52 0x26541328ac11546))) (q (q (w 0x40018029156e 0x1d9c35f8009000e 0x219c401800b1202 0x1c432803f10e6) (w 0x4600780030002 0x2b1c34a82bd0ff1 0x4448086bf0012 0x40018007007e)) (q (w 0x4550800f002a 0x2952004c0070006 0x24003853f04c6 0x2e001800b0002) (w 0x2c1948a1300a9 0x240018001000e 0x40cd87de8003 0x1e55080050007)))))))) (q (q (q (q (w 0x260cd800110ad 0x552005c00107a5 0x5cc04f400f81d6 0x21343c7846b09c6) (w 0x211442e8337001e 0x14000853d108e 0x213c3ef80091542 0x1dc4052400f8002)) (q (w 0x3c01e884d02b6 0x21744228847109e 0x2a843ef800501d6 0x22007c0010012) (w 0x3e34a800f13e6 0x2a8442380130011 0x3e0078001108a 0x3c008c00506a1))) (q (q (w 0x1122007c0011542 0xc7c2d583d7051a 0x5606389050b2a 0x46400a831b0035) (w 0xcdc31f82e303f6 0x197c3a48737054e 0x10435f885d0112 0x240431c895714e2)) (q (w 0x1ffc42288470f42 0x4429885510a2 0x3200acaa1000a 0x18fc081878f1442) (w 0xd543c4801510ba 0x211c0048411000a 0x442a88451542 0x160008351001e)))) (q (q (q (w 0x211c00480130021 0x1400088451542 0x1600083d30336 0x360008aa10dd1) (w 0x644278043005d 0x140008aa10336 0xb1c135400f801a 0x246c11981fb055a)) (q (w 0x16455b88e90e3e 0x1f0408283350c72 0x21143ff88511096 0x1a002c0050002) (w 0x5b4002400f801e 0x66c006800f0002 0x446d40038006 0x340cd8012800b))) (q (w 0x1c0048001000a 0x2ae434a800b0006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h23 h43 h55 h56 h59 h61 h95 h97 h107 h108 h110 h114 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3984,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),(R u34 Z1922 34),Z2978⟩,⟨⟨Z335,(R Z4075 u56 56),Z335,Z335⟩,Z1225,(R (R Z2116 u97 97) u107 107),Z3491⟩,⟨(R Z617 u108 108),Z1428,(R u63 Z2390 63),Z3719⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),(R Z2696 u114 114),Z3895⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4013,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1058,(R Z1984 u55 55),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z405,Z4125,Z405,Z405⟩,Z1271,(R u43 Z2185 43),Z3560⟩,⟨Z646,(R (R Z1470 u31 31) u61 61),Z2460,Z3763⟩,⟨Z817,Z1778,(R (R Z2748 u119 119) u125 125),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4032 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1095 18),Z2040,(R u63 Z3270 63)⟩,⟨⟨Z488,Z4147,Z488,Z488⟩,(R u82 Z1325 82),Z2242,Z3615⟩,⟨Z695,Z1513,(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1828 98),(R (R Z2804 u114 114) u126 126),Z3944⟩⟩,⟨⟨⟨Z293,Z4053,Z293,Z293⟩,(R u95 Z1172 95),Z2063,Z3341⟩,⟨(R u43 Z532 43),(R Z1391 u123 123),Z2331,Z3665⟩,⟨(R Z749 u31 31),(R u127 (R u95 Z1598 95) 127),(R Z2643 u119 119),Z3863⟩,⟨Z952,Z1886,(R (R Z2934 u59 59) u61 61),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3988,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1008 82),(R u98 Z1938 98),Z2994⟩,⟨⟨Z343,Z4083,Z343,Z343⟩,Z1235,(R u34 Z2125 34),Z3498⟩,⟨Z624,Z1436,(R u63 Z2398 63),Z3733⟩,⟨Z794,(R u98 Z1736 98),Z2706,Z3901⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4017 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1069,(R (R Z2009 u111 111) u119 119),Z3194⟩,⟨⟨(R u1 Z423 1),Z4130,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1282,(R (R u43 Z2196 43) u59 59),Z3575⟩,⟨Z652,(R u95 Z1484 95),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3774⟩,⟨Z821,(R (R Z1794 u97 97) u107 107),Z2753,Z3928⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4036,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1109 82),Z2044,Z3318⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,(R u82 Z1334 82),(R Z2297 u61 61),Z3619⟩,⟨(R Z719 u110 110),Z1540,Z2594,Z3837⟩,⟨(R u82 Z902 82),Z1852,Z2904,Z3951⟩⟩,⟨⟨⟨Z305,Z4059,Z305,Z305⟩,Z1199,Z2070,Z3445⟩,⟨(R Z563 u107 107),Z1400,Z2339,Z3683⟩,⟨(R Z772 u111 111),Z1617,Z2655,Z3874⟩,⟨Z963,Z1893,Z2948,Z3971⟩⟩⟩,⟨⟨⟨⟨Z88,Z3999,Z88,Z88⟩,(R u82 Z1012 82),Z1958,(R (R Z3016 u114 114) u126 126)⟩,⟨⟨Z348,Z4105,Z348,Z348⟩,Z1248,(R u34 Z2137 34),Z3506⟩,⟨Z630,Z1440,Z2435,Z3741⟩,⟨Z807,(R u43 Z1751 43),(R (R Z2722 u55 55) u61 61),Z3909⟩⟩,⟨⟨⟨Z184,(R Z4022 u23 23),Z184,Z184⟩,Z1076,Z2016,(R Z3199 u61 61)⟩,⟨⟨(R u65 Z440 65),Z4135,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1297 18),(R u43 Z2229 43),Z3585⟩,⟨Z659,Z1501,Z2499,Z3794⟩,⟨Z827,(R u34 Z1800 34),(R Z2776 u56 56),Z3934⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4042,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1120 82),Z2051,Z3324⟩,⟨⟨(R u43 Z519 43),Z4160,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1344,Z2320,Z3635⟩,⟨(R Z723 u110 110),(R u127 (R u95 Z1583 95) 127),(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1867,(R (R Z2909 u119 119) u128 128),(R Z3957 u56 56)⟩⟩,⟨⟨⟨Z318,Z4063,Z318,Z318⟩,Z1212,Z2083,Z3460⟩,⟨Z594,Z1406,Z2344,Z3690⟩,⟨Z780,(R Z1630 u31 31),Z2678,Z3879⟩,⟨Z970,(R Z1901 u97 97),(R (R Z2961 u123 123) u125 125),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4008,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1043,Z1971,(R Z3092 u59 59)⟩,⟨⟨Z400,Z4111,Z400,Z400⟩,Z1259,(R (R Z2166 u108 108) u110 110),Z3525⟩,⟨Z634,Z1453,Z2453,Z3758⟩,⟨Z813,(R u43 Z1764 43),Z2733,Z3916⟩⟩,⟨⟨⟨Z194,(R Z4028 u23 23),Z194,Z194⟩,(R u18 Z1083 18),Z2029,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z449 65),Z4139,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),(R u43 Z2233 43),Z3595⟩,⟨Z670,Z1506,Z2525,Z3806⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1811 34),Z2789,Z3938⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4047,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u95 Z1157 95),Z2057,Z3333⟩,⟨⟨(R u43 Z528 43),(R (R Z4164 u56 56) u126 126),(R u43 Z528 43),(R u43 Z528 43)⟩,(R (R Z1366 u31 31) u59 59),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3642⟩,⟨Z729,(R u127 (R u95 Z1592 95) 127),Z2630,Z3858⟩,⟨(R Z938 u23 23),Z1875,Z2920,Z3961⟩⟩,⟨⟨⟨Z330,Z4070,Z330,Z330⟩,Z1218,Z2100,Z3465⟩,⟨(R Z613 u108 108),Z1418,Z2354,Z3703⟩,⟨Z784,(R u95 Z1640 95),Z2682,Z3883⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),Z2969,(R Z3980 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3985,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),(R u34 Z1924 34),Z2989⟩,⟨⟨Z336,Z4076,Z336,Z336⟩,Z1227,Z2117,Z3493⟩,⟨Z618,Z1430,(R u63 Z2392 63),Z3721⟩,⟨Z791,(R u34 (R u1 Z1669 1) 34),(R Z2697 u114 114),Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4014,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1059,Z1985,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4127,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1274,(R (R u43 Z2191 43) u59 59),Z3561⟩,⟨Z648,(R (R Z1471 u31 31) u61 61),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3764⟩,⟨Z818,Z1779,(R Z2749 u119 119),Z3923⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4033 u23 23) u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1103 82),Z2041,(R u63 Z3271 63)⟩,⟨⟨Z497,Z4149,Z497,Z497⟩,(R u82 Z1328 82),Z2243,Z3616⟩,⟨Z698,Z1515,(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨(R u18 Z890 18),(R u98 Z1829 98),(R (R Z2805 u114 114) u126 126),Z3945⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4055,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1178 u119 119),Z2064,Z3372⟩,⟨Z539,Z1394,Z2332,Z3670⟩,⟨(R Z750 u31 31),(R u127 (R u95 Z1599 95) 127),(R (R Z2645 u119 119) u123 123),Z3866⟩,⟨Z953,Z1887,(R (R Z2935 u59 59) u61 61),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3993,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1009 82),(R u98 Z1943 98),Z2995⟩,⟨⟨Z344,(R Z4095 u56 56),Z344,Z344⟩,Z1236,(R u34 Z2128 34),Z3500⟩,⟨Z625,Z1437,(R u63 (R u43 Z2399 43) 63),Z3735⟩,⟨Z796,(R u98 Z1739 98),Z2710,Z3902⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4018 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1070,(R (R Z2010 u111 111) u119 119),Z3195⟩,⟨⟨(R u1 Z424 1),Z4131,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,(R u43 Z2224 43),Z3578⟩,⟨Z653,(R u95 Z1485 95),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3787⟩,⟨Z822,(R Z1795 u97 97),Z2761,Z3930⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4038,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1113 82),Z2045,Z3319⟩,⟨⟨Z513,(R Z4157 u126 126),Z513,Z513⟩,Z1337,(R Z2299 u61 61),Z3620⟩,⟨(R Z720 u110 110),(R Z1548 u126 126),Z2604,Z3840⟩,⟨(R u82 Z906 82),Z1854,(R (R Z2906 u119 119) u128 128),Z3952⟩⟩,⟨⟨⟨Z307,Z4060,Z307,Z307⟩,(R (R Z1205 u23 23) u56 56),(R u43 Z2076 43),Z3446⟩,⟨(R Z564 u107 107),Z1401,Z2341,Z3684⟩,⟨Z777,Z1618,Z2656,Z3875⟩,⟨Z964,Z1894,Z2958,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4000,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1021,Z1959,(R (R Z3017 u114 114) u126 126)⟩,⟨⟨Z353,Z4106,Z353,Z353⟩,Z1251,(R u98 Z2151 98),Z3517⟩,⟨Z631,Z1441,Z2446,Z3745⟩,⟨Z809,Z1752,(R (R Z2724 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨Z185,(R Z4024 u23 23),Z185,Z185⟩,(R u18 Z1077 18),Z2018,(R Z3200 u61 61)⟩,⟨⟨(R u65 Z441 65),Z4136,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1299 18),(R u43 Z2230 43),Z3589⟩,⟨Z663,Z1502,Z2511,Z3799⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1801 34),(R Z2779 u56 56),Z3935⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4044,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1121 82),Z2053,Z3325⟩,⟨⟨(R u43 Z522 43),(R Z4161 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1349,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3637⟩,⟨Z724,(R u127 (R u95 Z1586 95) 127),(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨Z917,Z1868,(R (R Z2910 u119 119) u128 128),Z3958⟩⟩,⟨⟨⟨(R Z323 u23 23),(R Z4064 u126 126),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1214,Z2089,Z3462⟩,⟨Z597,Z1407,Z2345,Z3692⟩,⟨Z781,(R Z1631 u31 31),Z2679,Z3880⟩,⟨(R u18 Z971 18),(R Z1903 u97 97),(R (R Z2964 u123 123) u125 125),(R Z3977 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4009 u56 56),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1044 u23 23),(R Z1979 u55 55),(R Z3093 u59 59)⟩,⟨⟨Z401,Z4112,Z401,Z401⟩,Z1260,(R u43 Z2172 43),Z3546⟩,⟨Z637,Z1464,Z2456,Z3759⟩,⟨Z814,Z1765,Z2736,(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4029 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1087 18),(R Z2034 u56 56),(R u63 Z3265 63)⟩,⟨⟨(R u65 Z450 65),(R Z4140 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),Z2235,Z3596⟩,⟨Z671,Z1507,(R (R Z2537 u97 97) u114 114),Z3813⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1813 34),Z2795,(R Z3939 u126 126)⟩⟩,⟨⟨⟨Z275,Z4048,Z275,Z275⟩,Z1158,Z2058,Z3335⟩,⟨⟨Z529,Z4165,Z529,Z529⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2327 u110 110) u125 125),Z3651⟩,⟨Z735,(R u127 (R u95 Z1594 95) 127),Z2636,Z3859⟩,⟨(R Z940 u23 23),Z1877,Z2922,Z3962⟩⟩,⟨⟨⟨Z331,Z4071,Z331,Z331⟩,Z1222,Z2109,Z3467⟩,⟨(R Z614 u108 108),Z1420,Z2355,Z3706⟩,⟨Z785,(R Z1658 u128 128),Z2690,Z3884⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),Z2971,(R Z3981 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1000 82),(R u98 Z1932 98),Z2990⟩,⟨⟨Z341,Z4077,Z341,Z341⟩,Z1228,(R u34 Z2119 34),Z3495⟩,⟨Z621,Z1432,(R u63 (R u43 Z2394 43) 63),Z3722⟩,⟨Z792,(R u34 (R Z1729 u2 2) 34),(R Z2699 u114 114),Z3897⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4015 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1064,(R (R Z2005 u111 111) u119 119),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u1 Z420 1),Z4128,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1277,(R (R u43 Z2193 43) u59 59),Z3572⟩,⟨Z650,(R (R Z1473 u31 31) u61 61),(R (R (R Z2483 u108 108) u110 110) u111 111),Z3765⟩,⟨Z819,Z1782,(R (R Z2750 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4034,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1107 82),Z2042,(R u63 Z3274 63)⟩,⟨⟨Z498,(R Z4151 u126 126),Z498,Z498⟩,(R u82 Z1329 82),Z2276,Z3617⟩,⟨Z714,Z1516,(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨(R u18 Z891 18),(R u98 Z1837 98),Z2897,Z3946⟩⟩,⟨⟨⟨Z300,Z4056,Z300,Z300⟩,Z1182,(R u43 Z2065 43),Z3385⟩,⟨Z543,Z1395,Z2335,Z3680⟩,⟨(R u95 Z753 95),(R u95 Z1600 95),(R (R Z2646 u119 119) u123 123),Z3868⟩,⟨Z961,Z1888,(R (R Z2938 u59 59) u61 61),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1010 82),(R u98 Z1950 98),Z3001⟩,⟨⟨Z345,Z4097,Z345,Z345⟩,Z1242,(R u34 Z2131 34),Z3503⟩,⟨Z626,Z1438,(R u63 (R u43 Z2401 43) 63),Z3737⟩,⟨Z797,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2719,Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4019 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1071,Z2011,Z3196⟩,⟨⟨(R u1 Z426 1),(R Z4132 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),(R u43 Z2226 43),Z3579⟩,⟨Z654,Z1490,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3789⟩,⟨Z823,(R (R Z1796 u97 97) u107 107),Z2762,Z3931⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4040,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1115 82),Z2046,Z3321⟩,⟨⟨Z517,(R Z4158 u56 56),Z517,Z517⟩,Z1341,(R Z2300 u61 61),Z3632⟩,⟨(R Z721 u110 110),(R Z1549 u126 126),(R (R Z2615 u55 55) u59 59),Z3841⟩,⟨(R u82 Z907 82),Z1860,(R (R Z2907 u119 119) u128 128),Z3955⟩⟩,⟨⟨⟨Z309,(R Z4061 u56 56),Z309,Z309⟩,Z1210,(R u43 Z2077 43),Z3447⟩,⟨Z565,Z1403,Z2342,Z3686⟩,⟨Z778,(R Z1628 u31 31),(R Z2670 u56 56),Z3876⟩,⟨Z966,Z1898,(R (R Z2959 u123 123) u125 125),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4005,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1023,Z1962,Z3071⟩,⟨⟨Z377,Z4108,Z377,Z377⟩,Z1254,(R u98 Z2152 98),Z3521⟩,⟨Z632,Z1447,Z2448,Z3749⟩,⟨Z810,(R u43 Z1754 43),(R (R Z2726 u55 55) u61 61),(R Z3914 u56 56)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4025 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1081 18),Z2020,(R Z3201 u61 61)⟩,⟨⟨(R u65 Z446 65),(R Z4137 u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1303 18),(R u43 Z2231 43),Z3591⟩,⟨Z664,Z1503,Z2512,Z3800⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),Z2782,(R Z3936 u56 56)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4045,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1126,Z2054,Z3327⟩,⟨⟨Z524,(R Z4162 u56 56),Z524,Z524⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2324 u110 110) u111 111),Z3639⟩,⟨Z725,(R u127 (R u95 Z1588 95) 127),Z2623,Z3849⟩,⟨Z926,Z1872,(R Z2911 u128 128),Z3959⟩⟩,⟨⟨⟨Z328,Z4067,Z328,Z328⟩,Z1215,Z2096,Z3463⟩,⟨Z603,Z1412,Z2349,Z3696⟩,⟨Z782,(R u95 Z1637 95),Z2680,Z3881⟩,⟨(R u18 Z972 18),Z1905,Z2965,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4010 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1046 u23 23),(R Z1982 u55 55),(R Z3094 u59 59)⟩,⟨⟨Z403,(R Z4113 u126 126),Z403,Z403⟩,Z1265,(R u43 Z2174 43),Z3553⟩,⟨Z640,(R Z1468 u31 31),Z2458,Z3760⟩,⟨Z815,(R u43 Z1766 43),Z2745,Z3919⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4030 u23 23) u56 56),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1089 18),(R Z2037 u56 56),(R u63 Z3267 63)⟩,⟨⟨(R u65 Z452 65),Z4143,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),Z2239,Z3613⟩,⟨Z674,Z1509,(R (R Z2538 u97 97) u114 114),Z3816⟩,⟨(R u82 (R u65 Z862 65) 82),Z1824,(R (R Z2800 u114 114) u126 126),Z3940⟩⟩,⟨⟨⟨Z287,(R Z4049 u126 126),Z287,Z287⟩,(R u95 Z1163 95),Z2059,Z3337⟩,⟨⟨(R u43 Z530 43),(R Z4166 u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,(R u95 Z1368 95),(R (R Z2328 u111 111) u125 125),Z3654⟩,⟨(R Z747 u31 31),(R u127 (R u95 Z1595 95) 127),(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨Z949,Z1880,Z2932,(R Z3963 u23 23)⟩⟩,⟨⟨⟨Z332,Z4073,Z332,Z332⟩,Z1223,(R (R Z2112 u97 97) u107 107),Z3488⟩,⟨(R Z615 u108 108),Z1423,(R u63 Z2385 63),Z3716⟩,⟨Z786,(R u34 (R u1 Z1663 1) 34),Z2691,Z3885⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),Z2972,(R Z3982 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3987,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1007 82),(R u98 Z1937 98),Z2991⟩,⟨⟨Z342,(R Z4078 u126 126),Z342,Z342⟩,Z1229,(R u34 Z2122 34),Z3496⟩,⟨Z622,Z1433,(R u63 Z2396 63),Z3724⟩,⟨Z793,(R u98 Z1735 98),Z2700,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4016 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1065,(R (R Z2008 u111 111) u119 119),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),(R Z4129 u56 56),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1280,(R (R u43 Z2195 43) u59 59),Z3574⟩,⟨Z651,Z1478,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3773⟩,⟨Z820,Z1791,(R (R Z2752 u119 119) u125 125),Z3925⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4035,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1108 82),Z2043,Z3317⟩,⟨⟨Z501,(R Z4154 u56 56),Z501,Z501⟩,(R u82 Z1332 82),Z2281,Z3618⟩,⟨Z718,Z1538,(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1850 u108 108),Z2901,Z3949⟩⟩,⟨⟨⟨Z302,Z4057,Z302,Z302⟩,Z1196,(R u43 Z2067 43),Z3395⟩,⟨(R Z561 u107 107),Z1399,Z2337,Z3682⟩,⟨(R u95 Z764 95),Z1606,Z2647,Z3873⟩,⟨Z962,Z1892,Z2946,Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3998,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1011 82),(R Z1955 u110 110),Z3007⟩,⟨⟨Z346,Z4104,Z346,Z346⟩,Z1247,(R u34 Z2134 34),Z3505⟩,⟨Z628,Z1439,(R u63 Z2402 63),Z3739⟩,⟨Z804,Z1746,(R (R Z2721 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨Z172,(R Z4020 u23 23),Z172,Z172⟩,Z1074,Z2013,(R Z3198 u61 61)⟩,⟨⟨(R u65 Z437 65),Z4133,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1293 18),(R u43 Z2228 43),Z3582⟩,⟨Z657,Z1500,Z2488,Z3793⟩,⟨Z824,Z1799,Z2773,Z3932⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4041,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1119 82),Z2047,Z3323⟩,⟨⟨Z518,Z4159,Z518,Z518⟩,Z1343,(R Z2302 u61 61),Z3633⟩,⟨(R Z722 u110 110),(R Z1550 u126 126),(R (R Z2616 u55 55) u59 59),Z3842⟩,⟨(R u82 Z910 82),Z1866,(R Z2908 u119 119),Z3956⟩⟩,⟨⟨⟨Z315,Z4062,Z315,Z315⟩,Z1211,(R u43 Z2080 43),Z3451⟩,⟨Z571,Z1404,Z2343,Z3688⟩,⟨Z779,(R Z1629 u31 31),(R Z2673 u56 56),Z3878⟩,⟨Z967,(R Z1900 u97 97),(R (R Z2960 u123 123) u125 125),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4007,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1032,Z1965,Z3087⟩,⟨⟨Z399,(R Z4110 u56 56),Z399,Z399⟩,Z1256,(R u98 Z2163 98),Z3524⟩,⟨Z633,Z1452,Z2450,Z3756⟩,⟨Z812,(R u43 Z1763 43),Z2732,Z3915⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4026 u23 23),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1082 18),Z2026,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z447 65),Z4138,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1306 18),(R u43 Z2232 43),Z3593⟩,⟨Z665,Z1504,Z2513,Z3803⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1810 34),Z2783,Z3937⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4046 u56 56),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1156,Z2056,Z3328⟩,⟨⟨(R u43 Z525 43),(R Z4163 u56 56),(R u43 Z525 43),(R u43 Z525 43)⟩,(R (R Z1364 u31 31) u59 59),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3641⟩,⟨Z726,(R u127 (R u95 Z1589 95) 127),Z2624,Z3854⟩,⟨Z937,Z1874,Z2912,(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z329,Z4069,Z329,Z329⟩,Z1216,Z2097,Z3464⟩,⟨Z605,Z1413,Z2351,Z3697⟩,⟨Z783,(R u95 Z1638 95),Z2681,Z3882⟩,⟨(R u18 Z973 18),(R u34 Z1906 34),Z2966,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4011,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1053,(R Z1983 u55 55),(R Z3096 u59 59)⟩,⟨⟨Z404,Z4124,Z404,Z404⟩,Z1268,(R u43 Z2179 43),Z3559⟩,⟨Z643,(R (R Z1469 u31 31) u61 61),Z2459,Z3762⟩,⟨Z816,Z1769,(R (R Z2747 u119 119) u125 125),Z3920⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4031 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1094 18),Z2039,(R u63 Z3268 63)⟩,⟨⟨Z486,(R Z4145 u56 56),Z486,Z486⟩,(R u82 Z1323 82),Z2240,Z3614⟩,⟨Z694,Z1510,(R (R Z2539 u97 97) u114 114),Z3817⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),(R Z2802 u114 114),(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z288,Z4050,Z288,Z288⟩,(R u95 Z1166 95),Z2060,Z3339⟩,⟨⟨(R u43 Z531 43),(R Z4167 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u95 Z1372 95),Z2330,Z3661⟩,⟨(R Z748 u31 31),(R u127 (R u95 Z1597 95) 127),(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨Z950,Z1881,(R (R Z2933 u59 59) u61 61),Z3964⟩⟩,⟨⟨⟨Z333,Z4074,Z333,Z333⟩,Z1224,(R (R Z2114 u97 97) u107 107),Z3489⟩,⟨(R Z616 u108 108),Z1427,(R u63 (R u43 Z2388 43) 63),Z3718⟩,⟨Z787,(R u34 (R u1 Z1666 1) 34),Z2692,Z3886⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),Z2977,Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
