import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 15033172035) (lf 155659) (lf 155659)) (lf 3288719377) (lf 16443416787) (lf 3178773)) (node (lf 116560313417877) (lf 3825655861) (lf 53332555817045) (lf 3195211)) (node (lf 86441664369572614550798350) (lf 1441185969646010416) (lf 1941733) (lf 3383707)) (node (lf 12416524425) (lf 6241755211) (lf 1666395641519816754) (lf 14630469662))) (node (node (node (lf 11342651529) (lf 138552290541646) (lf 11342651529) (lf 11342651529)) (lf 63225878470707) (lf 12617996332616565440534) (lf 3227941)) (node (lf 48932092846103) (lf 33539064487979) (lf 121510733455517) (lf 3359067)) (node (lf 6509830169) (lf 1630279) (lf 7047274569) (lf 123154966773776)) (node (lf 129204361732267) (lf 5302181903) (lf 136905641320661) (lf 1876003))) (node (node (node (lf 17043571204107) (lf 16644784218) (lf 17043571204107) (lf 17043571204107)) (lf 3825639445) (lf 136903762043093) (lf 3162419)) (node (lf 32437673615371) (lf 1548349) (lf 6510338079) (lf 3424615)) (node (lf 1482921) (lf 1646665) (lf 130307900137643) (lf 123155503644696)) (node (lf 12684992683) (lf 794701) (lf 68727329235005) (lf 128654538260526))) (node (node (node (lf 720655664502898824) (lf 2031845) (lf 720655664502898824) (lf 720655664502898824)) (lf 31339772698647) (lf 51133398278219) (lf 3440961)) (node (lf 121506840682651) (lf 139100906021021) (lf 1859683) (lf 3506545)) (node (lf 127005875314855) (lf 58829979639883) (lf 139104127639725) (lf 119857237147676)) (node (lf 11142112670088899674126) (lf 133605361361107) (lf 3162371) (lf 138550679928886)))) (node (node (node (node (lf 1368201) (lf 16241279043) (lf 1368201) (lf 1368201)) (lf 401425) (lf 14564368533) (lf 3277083)) (node (lf 47830836387863) (lf 3825541145) (lf 68725718605909) (lf 3440975)) (node (lf 18144022470681) (lf 581699) (lf 56631493189671) (lf 3506559)) (node (lf 1400875) (lf 630797) (lf 134706483585203) (lf 15435874334))) (node (node (node (lf 1812062219) (lf 15369683030) (lf 1812062219) (lf 1812062219)) (lf 92487031319405306755432466) (lf 118761685926038) (lf 3162407)) (node (lf 7969714099905612644488) (lf 94902964506261946789871642) (lf 123709890928797) (lf 3539291)) (node (lf 123705863938193) (lf 12027664488512367419458) (lf 136904835915945) (lf 133050571571216)) (node (lf 128654538801323) (lf 113813011087502) (lf 9150688575524852891828) (lf 2031651))) (node (node (node (lf 25840603750411) (lf 126458870415456) (lf 25840603750411) (lf 25840603750411)) (lf 12685058227) (lf 123709622509721) (lf 3359031)) (node (lf 50031738707979) (lf 8389107771) (lf 6376054863) (lf 3342697)) (node (lf 1876149) (lf 729161) (lf 129758144315562) (lf 128653061865496)) (node (lf 11879686285) (lf 794641) (lf 1711436585662906428) (lf 102266795671606))) (node (node (node (lf 792721505079361672) (lf 133056342933606) (lf 792721505079361672) (lf 792721505079361672)) (lf 11437260579666835849238) (lf 12765570287955625001034) (lf 3547567)) (node (lf 121508719730843) (lf 516151) (lf 106994141370980030466244642) (lf 3178869)) (node (lf 15503581351) (lf 99740291179273090748661770) (lf 1067481769849749676) (lf 126454307012636)) (node (lf 792729753094504590) (lf 133055538430163) (lf 3260675) (lf 119859250413626)))) (node (node (node (node (lf 1630351) (lf 119860592590926) (lf 1630351) (lf 1630351)) (lf 97318457409680) (lf 9003002018649834406036) (lf 3359007)) (node (lf 47832446984211) (lf 101717107875993) (lf 68725987057741) (lf 3342675)) (node (lf 53328528793625) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 9663922192)) (node (lf 32438747488267) (lf 13758980237) (lf 134156727763122) (lf 16912449566))) (node (node (node (lf 5033385995) (lf 16644751446) (lf 5033385995) (lf 5033385995)) (lf 133603213631667) (lf 53332287348821) (lf 3244331)) (node (lf 7969822190145161560200) (lf 11584834533905444192282) (lf 9298167940976811344076) (lf 3318163)) (node (lf 123156108083344) (lf 13893181639) (lf 59930565173323) (lf 10200793112)) (node (lf 4094009387) (lf 113813011087502) (lf 136905641107641) (lf 11677491246))) (node (node (node (lf 9961593097067841052682) (lf 138553498501216) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 12416622741) (lf 123709622493337) (lf 3359035)) (node (lf 12483526811) (lf 8389107765) (lf 6510321753) (lf 3539307)) (node (lf 56628003282983) (lf 13490512009) (lf 8389501035) (lf 10469228572)) (node (lf 15906218125) (lf 63228026200147) (lf 16980484285) (lf 119858981978166))) (node (node (node (lf 5570224147) (lf 16644915306) (lf 5570224147) (lf 5570224147)) (lf 100617327796375) (lf 121510733439131) (lf 3260741)) (node (lf 8117414157133615939732) (lf 4228341791) (lf 133056612303075) (lf 3252619)) (node (lf 3825606697) (lf 129207314784459) (lf 892977) (lf 138548935098396)) (node (lf 96218677297294) (lf 7852433491) (lf 3350935) (lf 126456320278586)))) (node (node (node (node (lf 891803995751956616) (lf 126457662455886) (lf 891803995751956616) (lf 891803995751956616)) (lf 32439284441139) (lf 47834326425623) (lf 3490079)) (node (lf 14429659287) (lf 136901614182553) (lf 123709890978005) (lf 3490135)) (node (lf 2214830105) (lf 1745101) (lf 127558852821158) (lf 9664225296)) (node (lf 90067113590792198824411146) (lf 1062970472097464460) (lf 68727329415221) (lf 13825064995))) (node (node (node (lf 94568470151309) (lf 15369715802) (lf 94568470151309) (lf 94568470151309)) (lf 1482805) (lf 53332287234073) (lf 3440943)) (node (lf 50029859676187) (lf 103366643826842) (lf 9298167940976408625308) (lf 3539297)) (node (lf 811043) (lf 127008023109831) (lf 1630362445917470762) (lf 10201096216)) (node (lf 3288702989) (lf 647241) (lf 1121530463204868280) (lf 123156980039726))) (node (node (node (lf 113811198713999) (lf 15705350250) (lf 113811198713999) (lf 113811198713999)) (lf 9002857885867424759956) (lf 136903761928345) (lf 3309885)) (node (lf 85835946946058649289785356) (lf 95509714816837451367415836) (lf 12986944728738600517664) (lf 3375473)) (node (lf 100617059377319) (lf 1663051) (lf 8389501005) (lf 102265050841116)) (node (lf 26941189349391) (lf 102158438002440724053245970) (lf 2072825) (lf 126456051843126))) (node (node (node (lf 10182981059645284720658) (lf 16913465468) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 828762948696850582) (lf 120960977551514) (lf 3211591)) (node (lf 18144022454287) (lf 4094107697) (lf 893029) (lf 3375485)) (node (lf 15637749927) (lf 128657491853515) (lf 64329148555315) (lf 12482723870)) (node (lf 3288719401) (lf 7852499029) (lf 3547567) (lf 138550948364346))))) (node (node (node (node (node (lf 1161964990027153418) (lf 1876035) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 401453) (lf 14295916693) (lf 3211543)) (node (lf 1237015) (lf 3825655849) (lf 53332555817037) (lf 3244363)) (node (lf 86441664369572614550765582) (lf 1441185969646010400) (lf 2007269) (lf 3408255)) (node (lf 15637881001) (lf 7315497035) (lf 1666395641519685682) (lf 15033171998))) (node (node (node (lf 13490135177) (lf 119861129461846) (lf 13490135177) (lf 13490135177)) (lf 63225610002451) (lf 119311441748167) (lf 3260709)) (node (lf 84628054252200188107210772) (lf 33539064487963) (lf 139103053766861) (lf 3391835)) (node (lf 6509830161) (lf 47834058006599) (lf 7047274537) (lf 15369109520)) (node (lf 129205167038635) (lf 43435743043599) (lf 136905641320629) (lf 15435874339))) (node (node (node (lf 25840603766799) (lf 138553095848026) (lf 25840603766799) (lf 25840603766799)) (lf 7852204085) (lf 119311441764505) (lf 3277107)) (node (lf 50029859659787) (lf 4094124085) (lf 6376087639) (lf 3457383)) (node (lf 1876137) (lf 598087) (lf 129207851638955) (lf 10201374744)) (node (lf 11611234445) (lf 6510190609) (lf 68726792364093) (lf 133052584837166))) (node (node (node (lf 792713258540826760) (lf 16912449637) (lf 792713258540826760) (lf 792713258540826760)) (lf 30239992635415) (lf 51133398278171) (lf 3473729)) (node (lf 103914386186389) (lf 1135011022429913260) (lf 63229100089443) (lf 3391859)) (node (lf 15503532199) (lf 50033081278475) (lf 130307900154029) (lf 123155772080156)) (node (lf 11142112670088899641358) (lf 133605361377491) (lf 3187075) (lf 12482797626)))) (node (node (node (node (lf 1630345) (lf 2031683) (lf 1630345) (lf 1630345)) (lf 97318524526737) (lf 16443482325) (lf 3326235)) (node (lf 47832447000599) (lf 11511025036863824265240) (lf 68725718605901) (lf 3457359)) (node (lf 2214846493) (lf 614467) (lf 1612345848116297798) (lf 3539327)) (node (lf 32438747504683) (lf 7315628109) (lf 133605898215603) (lf 15704342558))) (node (node (node (lf 2885804043) (lf 126458199326806) (lf 2885804043) (lf 2885804043)) (lf 102816619602099) (lf 118761685827734) (lf 3211559)) (node (lf 7969822190145161576596) (lf 11584834534455804051498) (lf 123709890863261) (lf 3244381)) (node (lf 123705863905425) (lf 12027736546106405347394) (lf 136904835670185) (lf 16644177936)) (node (lf 128655344107691) (lf 113813011087502) (lf 9298276040562678857908) (lf 16912449571))) (node (node (node (lf 43432789794827) (lf 128657893703776) (lf 43432789794827) (lf 43432789794827)) (lf 12148170901) (lf 136903762043081) (lf 3424567)) (node (lf 85232590831888008332066826) (lf 68723570860085) (lf 6376054815) (lf 3359083)) (node (lf 125356406571176) (lf 860233) (lf 1062978719843958954) (lf 133051108442136)) (node (lf 15906250925) (lf 1728595) (lf 1711436585126035516) (lf 12214362166))) (node (node (node (lf 1812111379) (lf 16644882534) (lf 1812111379) (lf 1812111379)) (lf 11437260579116744491030) (lf 12765570287955625000986) (lf 3178821)) (node (lf 121506572181645) (lf 516143) (lf 133606435250403) (lf 3277173)) (node (lf 15503646887) (lf 99740291233316286277107722) (lf 1135037413527748780) (lf 128653330300956)) (node (lf 96768768688294) (lf 1744981) (lf 3285391) (lf 123157785346106)))) (node (node (node (node (lf 1368215) (lf 123159127523406) (lf 1368215) (lf 1368215)) (lf 97318457376912) (lf 1761367) (lf 3408159)) (node (lf 47832447049751) (lf 136901614297257) (lf 68725987057693) (lf 3408215)) (node (lf 2214846481) (lf 1679561) (lf 128108608643271) (lf 95667175669776)) (node (lf 58827831894059) (lf 15906611405) (lf 133605831098546) (lf 11677319203))) (node (node (node (lf 5033517067) (lf 138552827412566) (lf 5033517067) (lf 5033517067)) (lf 102266796671155) (lf 53332287348809) (lf 3309867)) (node (lf 1269787) (lf 103916399648939) (lf 9298167940976811344028) (lf 3375457)) (node (lf 319523) (lf 127008023060679) (lf 59930564976683) (lf 10200834072)) (node (lf 3020251149) (lf 6510207053) (lf 16712016089) (lf 113261375242286))) (node (node (node (lf 9961593105863934074890) (lf 15435874405) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 16443187381) (lf 136903762026649) (lf 3391803)) (node (lf 14631010459) (lf 4094009373) (lf 53332555800609) (lf 3178861)) (node (lf 56628540203047) (lf 15638143177) (lf 7315742797) (lf 10469269532)) (node (lf 8707709976289488486540) (lf 63228026216531) (lf 16980353213) (lf 123157516910646))) (node (node (node (lf 3422773267) (lf 138554169589866) (lf 3422773267) (lf 3422773267)) (lf 828762948696850582) (lf 120410684874907) (lf 3293509)) (node (lf 8117414157133615939724) (lf 4228309039) (lf 1876069) (lf 3449251)) (node (lf 7046897705) (lf 129207314800843) (lf 860209) (lf 286750)) (node (lf 1450033) (lf 6241853525) (lf 3449251) (lf 128655343566906)))) (node (node (node (node (lf 10268844169) (lf 128656685744206) (lf 10268844169) (lf 10268844169)) (lf 63225610018867) (lf 12617996333166656897094) (lf 3522847)) (node (lf 118209782161559) (lf 1116994424628740264) (lf 123709890977997) (lf 3539287)) (node (lf 2214830097) (lf 1876173) (lf 127558852591782) (lf 113259361976336)) (node (lf 90068884478223274941366282) (lf 1695823) (lf 13724904574675183108148) (lf 14362001443))) (node (node (node (lf 112161729937549) (lf 126458467762266) (lf 112161729937549) (lf 112161729937549)) (lf 3825639475) (lf 12691760790363645214744) (lf 3457327)) (node (lf 50031738724379) (lf 103366643761306) (lf 6510338139) (lf 3162467)) (node (lf 368681) (lf 14430101703) (lf 1630362445917274154) (lf 113259898847256)) (node (lf 7315267629) (lf 794703) (lf 2072701) (lf 11677769774))) (node (node (node (lf 13892968591) (lf 16241279077) (lf 13892968591) (lf 13892968591)) (lf 1499191) (lf 9150593986187843240136) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 103916399665309) (lf 15101305049) (lf 3408241)) (node (lf 11745435815) (lf 50033081294923) (lf 8389500973) (lf 10469531676)) (node (lf 26941189316623) (lf 102158438020455122562727954) (lf 2072801) (lf 128655075131446))) (node (node (lf 99516339658901) (lf 101167352037526) (lf 990912328639266970) (lf 3293511)) (node (lf 18144022421519) (lf 4094107681) (lf 958565) (lf 3391869)) (node (lf 12416589993) (lf 128657491869899) (lf 64329148424243) (lf 548894)) (node (lf 3288719401) (lf 6241820693) (lf 3383707) (lf 13825065027))))) (node (node (node (node (node (lf 1171593) (lf 15435874371) (lf 1171593) (lf 1171593)) (lf 3288670225) (lf 14832836821) (lf 3424537)) (node (lf 17044108140563) (lf 3825655833) (lf 68725987057755) (lf 3293515)) (node (lf 86441664369572064459407374) (lf 1441185969645944864) (lf 1892455) (lf 3441023)) (node (lf 15637749897) (lf 761933) (lf 1666395090623021106) (lf 827422))) (node (node (node (lf 92919001391241) (lf 123159664394326) (lf 92919001391241) (lf 92919001391241)) (lf 92484965266054652776169490) (lf 119311441748119) (lf 3309861)) (node (lf 119307280490633) (lf 33539064422427) (lf 121510733389981) (lf 3473755)) (node (lf 88521223381137) (lf 56630687899719) (lf 13282128667113555558440) (lf 126453501706256)) (node (lf 129205167055019) (lf 12322848423038629232654) (lf 139104664576213) (lf 15704342563))) (node (node (node (lf 43432789811215) (lf 15033213024) (lf 43432789811215) (lf 43432789811215)) (lf 7852236853) (lf 123709622509769) (lf 3309875)) (node (lf 50031738740763) (lf 4094124077) (lf 6376087631) (lf 3539303)) (node (lf 1482925) (lf 5973286983) (lf 129758144512202) (lf 15369175064)) (node (lf 15906218155) (lf 794697) (lf 1711436585663037532) (lf 16644423726))) (node (node (node (lf 792721505079378060) (lf 16913309820) (lf 792721505079378060) (lf 792721505079378060)) (lf 11437260579666835947558) (lf 51133398212635) (lf 3506497)) (node (lf 121506572230805) (lf 1135011022027194524) (lf 106993846205060452603936802) (lf 3424627)) (node (lf 12282355879) (lf 58829979607051) (lf 1135037413930598604) (lf 10469810204)) (node (lf 11142112669538808283150) (lf 119861130461395) (lf 3195139) (lf 113262180548666)))) (node (node (node (node (lf 1237135) (lf 16912449603) (lf 1237135) (lf 1237135)) (lf 97318524493969) (lf 14832803989) (lf 3375389)) (node (lf 30238650327059) (lf 101717107974297) (lf 68725718605853) (lf 3490127)) (node (lf 53328528793629) (lf 680003) (lf 1612345848116297766) (lf 83572547584016)) (node (lf 58827026571307) (lf 14832738507) (lf 134156727894226) (lf 16241279006))) (node (node (node (lf 5033287691) (lf 128657222615126) (lf 5033287691) (lf 5033287691)) (lf 133602945179827) (lf 118211594469526) (lf 3309863)) (node (lf 7969822186296669536392) (lf 11584834534455804051482) (lf 139103053717661) (lf 3277149)) (node (lf 123156108116120) (lf 118211393167559) (lf 1117020815994978472) (lf 138548129792016)) (node (lf 1417261) (lf 13893189774) (lf 16712114361) (lf 100067235512366))) (node (node (node (lf 43433863536651) (lf 133055940280416) (lf 43433863536651) (lf 43433863536651)) (lf 16443154611) (lf 119311441666201) (lf 3522871)) (node (lf 85232590957988797898440714) (lf 68723570860061) (lf 6375989279) (lf 3391851)) (node (lf 1368103) (lf 14564270279) (lf 129207784521898) (lf 16644243480)) (node (lf 12684992653) (lf 50033618231379) (lf 16980549853) (lf 113261912113206))) (node (node (node (lf 1812127763) (lf 138553901154406) (lf 1812127763) (lf 1812127763)) (lf 101717107957927) (lf 12765570287955624935450) (lf 3195205)) (node (lf 6936696433977169445004) (lf 516127) (lf 128658297356515) (lf 3309941)) (node (lf 3288670247) (lf 120410416455883) (lf 893033) (lf 133051376877596)) (node (lf 96768768688270) (lf 5973385299) (lf 3293443) (lf 12483076154)))) (node (node (node (node (lf 1630359) (lf 13825253454) (lf 1630359) (lf 1630359)) (lf 97318323159184) (lf 48934106587207) (lf 3440927)) (node (lf 10256777044238889312274) (lf 136901614297241) (lf 105180088500219139439820828) (lf 3424599)) (node (lf 53328528793617) (lf 1745097) (lf 127008828350631) (lf 100065222246416)) (node (lf 58827026554891) (lf 14832738445) (lf 2007157) (lf 12214255651))) (node (node (node (lf 95118293082253) (lf 123159932829786) (lf 95118293082253) (lf 95118293082253)) (lf 133053122248883) (lf 53332287348761) (lf 3326251)) (node (lf 17044376608787) (lf 102816351084699) (lf 9298167940976811278492) (lf 3490145)) (node (lf 352291) (lf 14430052551) (lf 58830516477995) (lf 100065759117336)) (node (lf 7315234859) (lf 647245) (lf 16712016057) (lf 117659421818926))) (node (node (node (lf 11745239183) (lf 15436914790) (lf 11745239183) (lf 11745239183)) (lf 12685058197) (lf 123709622395033) (lf 3506491)) (node (lf 14631256219) (lf 8389107757) (lf 6510321697) (lf 3244397)) (node (lf 10847144907794660253730) (lf 15638012041) (lf 7315742765) (lf 95667980976156)) (node (lf 1433647) (lf 50033618214931) (lf 1139544861982818492) (lf 12214640694))) (node (node (node (lf 5570256915) (lf 16644980850) (lf 5570256915) (lf 5570256915)) (lf 101167352135846) (lf 120960977617098) (lf 3342661)) (node (lf 8117414157133615890572) (lf 4228309023) (lf 827491) (lf 3187075)) (node (lf 11879653543) (lf 119860593524939) (lf 202317388120112) (lf 11677319198)) (node (lf 3288719405) (lf 7852466261) (lf 3482023) (lf 133053390143546)))) (node (node (node (node (lf 11342585993) (lf 133054732320846) (lf 11342585993) (lf 11342585993)) (lf 63225878454323) (lf 12617996333166656897046) (lf 3178789)) (node (lf 14429905047) (lf 1116994424494424216) (lf 123709890977949) (lf 3211609)) (node (lf 6509830173) (lf 1876181) (lf 127008761233574) (lf 117657408552976)) (node (lf 90068884532266470469812234) (lf 5302214727) (lf 13724936101521842143284) (lf 14630469667))) (node (node (node (lf 112161730035853) (lf 128657491050586) (lf 112161730035853) (lf 112161730035853)) (lf 7852171315) (lf 12691792317210304249880) (lf 3506479)) (node (lf 32437673615379) (lf 846779546229620890) (lf 6510338135) (lf 3309923)) (node (lf 10773348927599370633250) (lf 15503843527) (lf 1630361895557480490) (lf 117657945423896)) (node (lf 7315365933) (lf 6510206993) (lf 68727329366109) (lf 15369355310))) (node (node (node (lf 1187857) (lf 16242221170) (lf 1187857) (lf 1187857)) (lf 31339772796967) (lf 9150593986187708924056) (lf 3375425)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 15101304993) (lf 3457393)) (node (lf 127005338443943) (lf 58829174317131) (lf 110016824868412175078228012) (lf 113260167282716)) (node (lf 25841409253391) (lf 120410953392339) (lf 2040033) (lf 133053121708086))) (node (node (lf 117108525703317) (lf 100617260679318) (lf 120410617757850) (lf 3342663)) (node (lf 17044242358287) (lf 4094042145) (lf 1876195) (lf 3416479)) (node (lf 11879653513) (lf 1679437) (lf 63228563054643) (lf 13825064990)) (node (lf 3288719377) (lf 14564368595) (lf 3211535) (lf 14362001475))))) (node (node (node (node (node (lf 1237129) (lf 15704342595) (lf 1237129) (lf 1237129)) (lf 401449) (lf 16443449557) (lf 3244315)) (node (lf 30238650343447) (lf 3825639449) (lf 53332555816989) (lf 3342667)) (node (lf 1318945) (lf 1441185969377509408) (lf 57731273482279) (lf 3473791)) (node (lf 8560118009301034123400) (lf 893005) (lf 134706483716307) (lf 1875998))) (node (node (node (lf 110511187435657) (lf 14362124374) (lf 110511187435657) (lf 110511187435657)) (lf 92487031301390908245950482) (lf 118761685926086) (lf 3326245)) (node (lf 6789122479188201341064) (lf 32439015923739) (lf 139103053766813) (lf 3490139)) (node (lf 123705863938201) (lf 56630687948871) (lf 136904835915977) (lf 128652524994576)) (node (lf 102266259734699) (lf 13893189830) (lf 139104664576181) (lf 16241279011))) (node (node (node (lf 43433863553039) (lf 15369764960) (lf 43433863553039) (lf 43433863553039)) (lf 12416622771) (lf 136904298930391) (lf 3326259)) (node (lf 50031738707987) (lf 4094124061) (lf 6376087583) (lf 3309929)) (node (lf 1876141) (lf 7047028807) (lf 129758144512170) (lf 126454038577176)) (node (lf 12685025453) (lf 6510157841) (lf 1711436585663037500) (lf 138550143057966))) (node (node (node (lf 792721505079378056) (lf 128658296356966) (lf 792721505079378056) (lf 792721505079378056)) (lf 11437260579666835947542) (lf 50033349713947) (lf 3522881)) (node (lf 103914386186381) (lf 516155) (lf 106994141352965631956762658) (lf 3473779)) (node (lf 127005875364007) (lf 99739700883462732043010058) (lf 1135037413930598572) (lf 15369207836)) (node (lf 97318524510351) (lf 133055269994707) (lf 3227907) (lf 117660227125306)))) (node (node (node (node (lf 1368207) (lf 117661569302606) (lf 1368207) (lf 1368207)) (lf 97318457409704) (lf 16443416725) (lf 3490077)) (node (lf 47830836371475) (lf 136901614297269) (lf 68725987057749) (lf 3277139)) (node (lf 2214846489) (lf 811075) (lf 1612345848116068390) (lf 85771570872336)) (node (lf 58827831877675) (lf 15906480331) (lf 134156727894194) (lf 2031646))) (node (node (node (lf 2885902347) (lf 133055269191766) (lf 2885902347) (lf 2885902347)) (lf 133603213615283) (lf 1777753) (lf 3162411)) (node (lf 7969822190145161576584) (lf 11584834534455803985946) (lf 139103053652125) (lf 3342685)) (node (lf 123156108116112) (lf 127007486189767) (lf 1925227) (lf 85772107743256)) (node (lf 3288703019) (lf 13893157006) (lf 136905641238745) (lf 102266258800686))) (node (node (node (lf 43433863667727) (lf 16644833376) (lf 43433863667727) (lf 43433863667727)) (lf 12685090997) (lf 136903762043033) (lf 3211577)) (node (lf 120409073885339) (lf 4094074909) (lf 1843297) (lf 3457387)) (node (lf 30239724216359) (lf 15638012103) (lf 1941613) (lf 138548666662936)) (node (lf 15906349229) (lf 63227757764691) (lf 16980549821) (lf 117659958689846))) (node (node (node (lf 3422740499) (lf 133056611369066) (lf 3422740499) (lf 3422740499)) (lf 101717107957911) (lf 12765570287405265141786) (lf 3227973)) (node (lf 8117288054694580748428) (lf 4228341815) (lf 133056343867619) (lf 3342709)) (node (lf 3825541159) (lf 129206509478091) (lf 7315726385) (lf 16644276252)) (node (lf 96768768655502) (lf 6241820755) (lf 3326211) (lf 15369453626)))) (node (node (node (node (lf 1630375) (lf 15369617486) (lf 1630375) (lf 1630375)) (lf 1466419) (lf 48934106587159) (lf 3473695)) (node (lf 12282175639) (lf 136901614280857) (lf 105181121531399715324264476) (lf 3473751)) (node (lf 6509830175) (lf 1876169) (lf 127558852821190) (lf 102264245534736)) (node (lf 58827831861259) (lf 15906480269) (lf 68727329415253) (lf 12482723875))) (node (node (node (lf 112710479126669) (lf 14630559834) (lf 112710479126669) (lf 112710479126669)) (lf 133053390684339) (lf 53332287332377) (lf 3359023)) (node (lf 32437673631771) (lf 103366643826858) (lf 9298154428528259072156) (lf 3514795)) (node (lf 417827) (lf 15503794375) (lf 1630362445917470794) (lf 102264782405656)) (node (lf 4094042157) (lf 6510207049) (lf 16711884985) (lf 119858445107246))) (node (node (node (lf 13892722831) (lf 15704342629) (lf 13892722831) (lf 13892722831)) (lf 16443220149) (lf 136904298930329) (lf 3522875)) (node (lf 1286173) (lf 8389107741) (lf 6510288929) (lf 3285391)) (node (lf 10847144912192706764834) (lf 1044953874296258696) (lf 68726792478765) (lf 100066027552796)) (node (lf 26941189349415) (lf 63227757748243) (lf 25636356158) (lf 15369420854))) (node (node (node (lf 5570453523) (lf 138554706460786) (lf 5570453523) (lf 5570453523)) (lf 101167352135830) (lf 120960977617050) (lf 3162439)) (node (lf 18144022454295) (lf 4228243487) (lf 860261) (lf 3219847)) (node (lf 12416524455) (lf 128656686547147) (lf 1990771) (lf 12214255646)) (node (lf 3288719405) (lf 5973385237) (lf 3514795) (lf 16644522042)))) (node (node (node (node (lf 13490069641) (lf 16644685902) (lf 13490069641) (lf 13490069641)) (lf 32439284424723) (lf 12617996333166656798742) (lf 3195173)) (node (lf 1253401) (lf 1531963) (lf 139103053766869) (lf 3342681)) (node (lf 2214797329) (lf 125358554317000) (lf 1908841) (lf 119856431841296)) (node (lf 102816082665643) (lf 5302214671) (lf 139104933028083) (lf 15033172003))) (node (node (node (lf 1171471) (lf 133055537627226) (lf 1171471) (lf 1171471)) (lf 4094107701) (lf 123709622509781) (lf 3522863)) (node (lf 50029859659795) (lf 102816283967642) (lf 6510338127) (lf 3342691)) (node (lf 1417385) (lf 15503909063) (lf 130307900334283) (lf 119856968712216)) (node (lf 11879686315) (lf 647185) (lf 68727329366077) (lf 126455514972206))) (node (node (node (lf 6493974569610265067656) (lf 2031717) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 31339772796951) (lf 1794139) (lf 3408193)) (node (lf 103914654638235) (lf 139100906021037) (lf 123709823844512) (lf 3482023)) (node (lf 12282306727) (lf 58829979623499) (lf 139104127639757) (lf 117658213859356)) (node (lf 11142112670088899674150) (lf 133605092925651) (lf 16913465568) (lf 16644489270))) (node (node (lf 116560313385109) (lf 1515577) (lf 1810525) (lf 3162443)) (node (lf 86441664369572614550798358) (lf 3825606689) (lf 1908965) (lf 3359103)) (node (lf 15637815465) (lf 630859) (lf 1666395641519816786) (lf 14362001438)) (node (lf 401455) (lf 14832804051) (lf 3244303) (lf 14630469699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x157243dc3e3084d 0x7fc389487d89f2 0xeec40f487f8412 0x10aa441c84f1103) (w 0x1c0430848858132 0x3fc443c65d0c23 0x222e37986389113 0x3fa446c7010cb9)) (q (w 0x45c447c2ed018a 0x21043c787f70976 0x224e02c83ac9123 0x1992333c5f90ccd) (w 0x225630c83070bee 0xeba44bc0b30571 0x226e2158899801a 0x3143f5489d8676))) (q (q (w 0x22862758516913f 0x10b2451c00d0855 0x113418f48a59132 0x22a63808636914f) (w 0x22ae17582e90f59 0x175a456c6110d65 0x18642fb88af8e12 0x175a459c1031163)) (q (w 0x22de2fd88b58dfe 0x1bfa45cc03f0759 0x175c35988bb8e02 0x19463808650917b) (w 0x189245fc3c90e21 0x230609e86730d62 0x17d436148c38622 0xeba462c5110d87)))) (q (q (q (w 0x232628e88c7801e 0x11d231bc88d0c6d 0xc841d348cb86e6 0x233e13f8276919b) (w 0x14b2468c339074d 0xf8c23a48d382f2 0x235e19d88a491ab 0xeb246cc3c90e4d)) (q (w 0xc7a46dc3a70022 0xb9c45a48dd8662 0xdbc1d648b58bf6 0x186e2fc861a91bf) (w 0x1b52470c057075d 0x15762ae86210de2 0x59436ac1a503e1 0x23960a981de91c7))) (q (q (w 0x213c473c3c90e55 0x23ae118827691d3 0x238a476c16504f5 0x22a436c48e380b6) (w 0x23be11882b69153 0x185a478c1ff060d 0xeba479c63b0dbe 0x6943bc48f58642)) (q (w 0x20c13b48f78eea 0x14440a6827c91f3 0x23f6062810091f7 0x13043c048ff822e) (w 0x131c3c149018976 0x782480c901106a 0x44c39049038326 0xb9c3d74905822e))))) (q (q (q (q (w 0x5a428d490785d6 0x190637a86409213 0x242e09e82270c3a 0x16aa486c2c90601) (w 0x23cc080490f84a6 0x225e16088969223 0x19ba489c6510cb9 0x125418886ab0de2)) (q (w 0x1aae0b385188cdf 0xbb418288870205 0x245e14880a6922b 0x1ad248cc2e70609) (w 0x246e33286b58d6e 0x1a32345c6df0d15 0x17cc325468d8d6e 0x1bec37e865e8be7))) (q (q (w 0x247e38086a0923b 0x184c490c6fd0ca5 0xc442f886749247 0x1c142eb49258c4e) (w 0x128c1b68478924f 0x229e22188a69253 0x78c495c5f50c75 0x1c0432446638cc6)) (q (w 0x9a4496c65d0c93 0x24c610b82ac925f 0x24ce27a84f90a6d 0x185434ac6f30d29) (w 0x18ec36f87068c2b 0x24d60f1863b8bae 0x9f231fc5f90c7d 0x128c18f493782ce)))) (q (q (q (w 0x24ee37e86fa9273 0x187a2fbc5f70c31 0x186609e864f0dee 0x190a49ec5db0fc1) (w 0x17ae31182290bd6 0xc4249fc8290295 0x21940a549418cd6 0x4f42f886269287)) (q (w 0xc4412088c08be3 0x189e17487768483 0x230626584bd0f05 0x13f44a2c5030b1d) (w 0x252648d8304928f 0x4f24a5c1a50a91 0x13ac2a3455d8aba 0x253e37e86a2929b))) (q (q (w 0xce41d746938d26 0x254e19683ae92a3 0x192a4aac68b0c2d 0x59c28d464b9116) (w 0x255e0b381f09117 0x256616482c70ee1 0x175c182888d0dfd 0x21ca4aec2d712b7)) (q (w 0x1dd24afc76b05ae 0x21024b0c2ed05d6 0x207a4b1c78f098e 0x20c24b2c78f099a) (w 0x40a4b3c78f0996 0xa2a4b4c2ed112a 0x1dfa30cc85f0c32 0x230646088250982)))))) (q (q (q (q (q (w 0x1e344b5c4e30f15 0x25be271884a92db 0x211a4b8c24b0101 0x3ba4b9c7870982) (w 0x140c2c64975894a 0x23cc081497789fa 0x1c224bcc2f703c6 0x17d436e47098d6e)) (q (w 0x214424688348beb 0x1c0436546dd8ec6 0x25f619e83ae92f7 0x15d24bfc3cb08f9) (w 0x1bcc37248a99152 0x260619d83ae8dcb 0xcec4c1c05b075d 0x1b2e44686ca930b))) (q (q (w 0xd5a446c3c90e3d 0x541d749878306 0x91c12782b89313 0xc0c48982ac9317) (w 0x192e32581e49227 0x18744c6c6f50bc1 0x6544c7c13d0006 0x1bf43714991831a)) (q (w 0x38e07180a68dc7 0x17862f185e10005 0x6aa2f1c017075d 0x178c0f841ab837e) (w 0x2656142874c9327 0x265e3fb81930f89 0x14422fcc5f90cad 0x13f4277465782a6)))) (q (q (q (w 0x26661b983b089df 0x1c6a4cdc3730759 0x13043be499d8792 0x13343c144bf897e) (w 0x7c225fc4bf1026 0x8842c2499f8312 0x127e24f89389343 0x1dd2454c8a903c1)) (q (w 0x1b7c36749398982 0x7040e381ec9347 0x269e0ba81ec934b 0x1b324d4c2210559) (w 0x17e415546cd8dfa 0x19fe37a867e9357 0x26b618883670cd6 0x172a4d7c37308f9))) (q (q (w 0xcb421549b18aa2 0x26d637986c09367 0x11d24dbc49b063d 0x5c21649b98936) (w 0xc7a4dec0131377 0x5c21549bf880a 0x270e1a684289383 0xc7a4e2c1450429)) (q (w 0x10b24e3c43f088a 0x4fc14e49c98676 0x27361ff831e9397 0x8424e7c499136d) (w 0xea2108c213027e 0x268c29d421386da 0x17ec37c85ca93a3 0xc4c6866a8bf7))))) (q (q (q (q (w 0x87c4c7498d8622 0xefc38f49d38432 0x275e118827c93ab 0xafa4ecc27f04e9) (w 0x130c3db49db8462 0x13f427649dd8f6a 0x25264a484d889db 0x12ce25983190969)) (q (w 0x221225ac3e30851 0x102c2c649df914e 0x278e1f0847713c3 0x10b24f2c373074d) (w 0x17ac09e49c39386 0x11f41c684768bd7 0x132c04480fe93cf 0x27ae118859293d3))) (q (q (w 0x184a4f6c51509dd 0x22f426c49ef8dfa 0x27c64a78702917b 0x12144f9c5d708d2) (w 0xd8c4c649f58976 0xddc23a49f786b6 0x27ee16b830293f3 0x27f612685890b51)) (q (w 0x17ee23485fb0d41 0x1a8a350c5510a6d 0xf344c649ef93de 0x114418f49ff87aa) (w 0x2e4236445188aa 0x1b7c352445586c2 0xd8429e84690d9e 0xbc405b80fe8d9f)))) (q (q (q (w 0x21442ec884e8dbf 0x1a400280649403 0x281619c842c9407 0x7c2503c48508d9) (w 0x196c34349a7934e 0x282600183690bde 0xdbc505c55f0a89 0x148c1038574941b)) (q (w 0x19cc3588625027a 0xfd412282d50622 0x1b6437c85c50b96 0x2846118858e941f) (w 0x15d40b98961060d 0x284e36c865d040e 0x136409e83f51249 0x1eec3c987b11426))) (q (q (w 0x17141e283c10d66 0x249649c86f90f8e 0x249449cc5d90f89 0x249416885ca924b) (w 0x1ee2492c6f90f8e 0xb0415d4a138776 0xeae01f83aa942b 0x285e33a83b70621)) (q (w 0x1c262eb87090d31 0x22c44474a19883e 0x287638185d69437 0x9ea50fc4931179) (w 0x22f2510c15f0522 0x1bf43814a23890a 0x28962eb86fb8df6 0x19d41884a278b8a))))))) (q (q (q (q (q (q (w 0x28a637c85c68ceb 0x145c515c0170a31 0x1c1e38385d6945b 0x6b42eb88bb1249) (w 0x1f1c2b58117090a 0x1ef43ba82f50bb2 0x1ee245dc3190a9e 0x1adc34c4a2f8bba)) (q (w 0x24c17a8a188d33 0x175c37d85ca9433 0xac42fc870a8df7 0x199c4fd4a318bae) (w 0xeec3d94a338d72 0x1936334864c946b 0x19a62eb82670e16 0x28de21380150851))) (q (q (w 0x1f1251cc5a10f89 0x236c51a4a3b8bba 0x28fe51d87b8947b 0x22ec3d64a41947a) (w 0x290e09584de9177 0x1632522ca3d0f71 0x290429f8a399472 0x291e326826a9483)) (q (w 0x292618f838f1479 0x28fe51f87bd1482 0x290613a801304ed 0x27d4525c231120d) (w 0xf2c2ec87c71176 0xd643e28a3f0976 0xc7c29f84010b1e 0x14fe51f87bd071e)))) (q (q (q (w 0x15c38981150ee9 0x1ee429f8a44822b 0x1c4e04980fe8a7f 0x14fc3db83e11491) (w 0x17743dc87bd147e 0x22ee4e0827c8a7f 0xc4435d86f50cd5 0x14fe29f87c48cd7)) (q (w 0x9f251fc17b04f5 0x58428c4a49802a 0x19c41e08310949b 0x9142cd86eb0dae) (w 0x28b2527c6f90b8a 0x1472528c13f0a5a 0x234c28e4a53867a 0x1bf450e48d38a2e))) (q (q (w 0x295615786538ca6 0x9da52bc35911b5 0x31415845b18b62 0x296e1b788da94b3) (w 0x29763de831f146a 0x28ba4dcc3711371 0x3142364a2f94ba 0x297e466850a94bb)) (q (w 0x11d2339c6730621 0x13842c64a6186e2 0x164c12685aa94c7 0x28bc3e24a658b1a) (w 0x299e08684d8945f 0x28da534c1170ee9 0x1adc3534a6b8882 0x292e52588aa8d4f))))) (q (q (q (q (w 0xf04285856d141d 0x1c0445e8433082a 0x1c1437986c10dfe 0xd642348a690bae) (w 0x1c0c37e86a3148a 0x1f1c2428a4b0bae 0x1e4c3d887b90bb2 0x1ed422f89dd0f76)) (q (w 0x138453585dd0f7e 0x28bc2d085910b1a 0xad451887ae8d47 0x152423e81890166) (w 0xdcc51a46c1842e 0x16842c88a4b0d82 0x1ee453587b5097a 0x14fc35187b70bba))) (q (q (w 0x24c13346a3945e 0x104603e84108d83 0x136237ec43f146d 0xdd42a246ff9466) (w 0x1c0e32982ac8e03 0x1f1208ac1150759 0xdcc46d46a38d46 0x27762028a368e0b)) (q (w 0x11aa507c0b308d5 0x69a4f8c5d713e2 0xdd423b82b514a2 0x102c2d088d3067a) (w 0x1ef42c9858d0632 0x176c2ee8a648817 0x13ac2a287bd0816 0x102e29f86a3129a)))) (q (q (q (w 0x28be35184eb1471 0x28bc18f836f1469 0x15143de840b0f72 0x102e29f86a309d6) (w 0xc1a351c0450201 0x140c2d44a2f850a 0x243e281890e8b53 0x15a22d5c5030b55)) (q (w 0x13fc29645698a02 0x15ae280856a8a5b 0x159a2b2c5010ac9 0x140c4fe45678a02) (w 0x66e09a819a93fb 0xda21b5c30b06d5 0xc2c1b343698616 0x67609a819c86cf))) (q (q (w 0x1672292c4f70a49 0x13ec2cd459d89f6 0x8a609b82288b37 0x892113c137044d) (w 0xc341ed4225826e 0xf6618683d887b7 0x55a0ccc1350331 0x4cc0aa41578266)) (q (w 0xcae184832a82ab 0x139a194c3090651 0x4e427244e78272 0x13a609c84e889cb) (w 0x2882447c4c7111d 0x12ec5034a21812e 0x2436173890c940f 0x23fa389c2f50e25)))))) (q (q (q (q (q (w 0x4dc48548ff8982 0x18663d486189217 0x2642504c30b1411 0xc2c4fb4991826a) (w 0x288e25d8a2293ef 0xa4ffc30d13fd 0x17bc00145ed8bda 0x17962f280028bdf)) (q (w 0xa2f3c5e70005 0x187409e40038bd2 0x187630f813c8bd3 0x4f230fc6210279) (w 0x189409e46218c46 0x188e3368310827b 0x175a188c6710621 0x1bcc30245d78e16))) (q (q (w 0x183e35b860e8c0b 0x19da312c6f50d75 0x1bd4314466d8dea 0x18be37a862e8c53) (w 0x1792338c6f70d01 0x1bdc30e45e58dee 0x188e37b86228c3b 0x187a2f3c6f10bcd)) (q (w 0x1b5c001461f8de2 0x188636b86208007 0x19ea188c6d70621 0x1ac434246778d62) (w 0x17b635885ec8cf7 0x182a339c6b10ce5 0x196c31a460b8cb6 0x191e32d86468c6b)))) (q (q (q (w 0x139a2f7c65b0bdd 0xc3c27244e7861e 0x13a618784e889cb 0x1392273c4f509cd) (w 0x13d427444e589ea 0x13c627e84f089d3 0x1c4a32dc40113f9 0xbc447f46818996)) (q (w 0x1ac62658a188d0b 0x11bc21080fd0749 0x1c1c4a786950d16 0x8ca35bca1d124e) (w 0xcfc1f246bb82d6 0x1bc616383028daf 0xafc15c81c10351 0x1bd645b865c8de7))) (q (q (w 0x236a37bc5ed0c89 0xffc4f0470b86da 0x163c20085928e27 0xe944aa810091ff) (w 0x2786080877492ab 0x1f0435089a30e0d 0x286604785ee93fb 0xb542f84a338206)) (q (w 0x28e61ac83ac946b 0x298a522c3231319 0x1bd41834a4b8796 0x12c1dc89fe94a3) (w 0x29ae2f7869094c7 0x230a536c3cb0b21 0x154437d4a6f831e 0x233a538c7c10df7))))) (q (q (q (q (w 0xcc1b348cf842e 0x29d61e5847694e7 0x29de45785f701fd 0x17ea53cc6670605) (w 0xc0a2fdc55106c2 0x15ec2e44a7b8dea 0x29fe0e2856a94fb 0x2a0e2a28a818a9a)) (q (w 0x23e2542c08b0839 0xc8c4fb48f9842e 0x2a261b98478950f 0x230a545c47311b5) (w 0xcaa546c55b0ab2 0x2a0a547c5ef0cfa 0xf2c2144a9186e6 0x2e4246846a9527))) (q (q (w 0x2a5e03f80f4952b 0x27ca54cc0110859 0x12bc18f49f386c2 0x13842c244af895a) (w 0x16941ef84109537 0x2a7e2a885c4953b 0x9da550c2d50279 0xcfc4424aa3851a)) (q (w 0x2a962758a64910b 0x1632553c4eb0a89 0x163a2d2c5a507be 0x1c41ed4aa98b4e) (w 0xdda555c41b083e 0x97c1124aad871e 0x2ac61c88060955f 0xe2e1c583810a6d)))) (q (q (q (w 0x1b22559c3e3146d 0xccc21346c98be2 0x246e48d84d8956b 0x15aa2d4c24d0b51) (w 0x153429f81c50626 0x147229fc4eb154e 0x33c15c4ab7866e 0x95e12b85aa9573)) (q (w 0x1d543ba849314cd 0xe343804a67819e 0x10aa55dc4eb154e 0x92411a4abd867e) (w 0x2b0615f82bb157f 0xc1a561c21704cd 0xf9c4dc4ac58cba 0x1bd448c4ac78632))) (q (q (w 0xc9c20d4ac98592 0x2b3619a842a9597 0x11e2567c0831525 0x8c413a4ad186ee) (w 0x1294250831e95a7 0x15341c98a7e95ab 0x18c40cd4a7f8a8a 0x91c11b4ad78c3e)) (q (w 0x108256cc27d04f6 0xc7a56dc3d7011e 0x69a220c44b0882 0x112e2a2854d0ac6) (w 0x2af256ec5270a2d 0x114c18f4adf813a 0xf9c23a445988b2 0x2b8e164830295c3)))))))) (q (q (q (q (q (q (q (w 0x282a572c2c91231 0x8d415b4a0b86e2 0x2ba62b885ca95cf 0x2bae2f4862f0331) (w 0x2bb649386e50afd 0x284e3e285dd1425 0xa64577c025015d 0x2bce270854695e3)) (q (w 0x2b2a57ac2c91291 0x163a384c70907a6 0x68c15b45b18b62 0x21c07f4acb8462) (w 0xe4c1c7847495ef 0x2bee11882b895f3 0x2bf62d1822f0b21 0x290257fc03500bd))) (q (q (w 0xd644664b018462 0x1a641e989f50836 0xce428b4b03915e 0x2c1e01989ac960b) (w 0x2342584c3fd1195 0xfc4f04b0b86da 0x2c361b68ae093c3 0x10bc587ca691179)) (q (w 0x7140d34b118f72 0x250433f83689627 0x2a1621a8a84962b 0x2c3258bc0570759) (w 0x22743d94b198632 0x2c52588cb111426 0x10c423580310782 0x2c0c4fa894f0866)))) (q (q (q (w 0x1ecc3d887bb143a 0x1f1c29783d31426 0x4544924b038bb2 0x22dc4fa82d506b2) (w 0x2c0c3e08a710aa2 0x17643e38a130f66 0xcf41d8411587a6 0x2c4408a87b49607)) (q (w 0x4563e187b90f6e 0x284c3d983731479 0xb545348924947b 0x1f045388551116e) (w 0x176408a8a3d0f8e 0x2c05641158f72 0x2b5423c4925802a 0x29a6195841a947b))) (q (q (w 0xe9a584c4051611 0xdcc4684b11865e 0x2c7632d85d49637 0xdcc4658a8b08f1) (w 0x2c7e19c88c89517 0x2c8631186790651 0x17c208ac1150f89 0x40a591c203040e)) (q (w 0x8ec4854b258126 0x2ca619883ae964f 0x166a595c9d70f5d 0x1ee2596c6730dda) (w 0xfc1d74b0f961e 0x2cc61c689be965f 0x25f2599c3730a7d 0xf2c4fa4b3580ae))))) (q (q (q (q (w 0xcf445085270816 0x14fc59983590f6e 0x22dc527440b8f8e 0x102c3e0855114e2) (w 0x10cc2bb87b10f76 0x1f1c44e87b50862 0x284c3d9842f0f8a 0x9141fa8b2c8817)) (q (w 0x172c2e283c10a7f 0x16842c64a4f878a 0x172c29f85c494e3 0x1ecc44e87b48a7f) (w 0x1716587842f1426 0xd641b989f50f6d 0x142c1908415074e 0x19cc2b686bd09d2))) (q (q (w 0x1ec43dd83c10a7e 0x26d421884330a5e 0x15dc45b89270df2 0x171450987b30f7e) (w 0x45458787c70816 0x1be4527440b8f72 0x102c3e08551116e 0x1ee43d887bb0f8e)) (q (w 0x176458781150aee 0x108c1d341158f8a 0xc4c18c845a8817 0x1716049888e882b) (w 0x27323e2c3590761 0x190c11249cd871a 0x293e10b85848c87 0x1b3429c83c5160d)))) (q (q (q (w 0x1eec2718a1d13fa 0x1f042a88a130f62 0x1a54195841e960f 0xb40804b0f924e) (w 0x2cce0cb80c10a76 0x25043368a19161d 0x123c26883c50cea 0x11fc5454a198922)) (q (w 0x45424287b7161f 0x2cde50987b30f72 0x13c45838b1f0f7d 0x123c50987b3166e) (w 0x1ee408a84850922 0x29d259bc7c70f86 0xcac3d7841b14ce 0x28644a08b330cda))) (q (q (w 0x1e4c3d887bb078a 0x1edc248848f08fe 0x284c3dc8115090a 0x17dc45b86b30aa2) (w 0x287436688af0d32 0x2a2c3e08b0709a2 0x284c3d98b370f6a 0x1edc248848f08fe)) (q (w 0x1f0c3dc8115090a 0x2c3c08a47c18f8e 0x1dd250cca130f66 0xf8c46b47c18f82) (w 0x1edc3e08a130f66 0x1ee408a87c7090a 0x299e0b58a5291af 0x139c46d835913f9)))))) (q (q (q (q (q (w 0x27f650987b30a0a 0x29d60b5833d0a35 0x1eec1e2866b13f9 0x12442bb8a190f62) (w 0x12143db87c1091e 0x19ae08a87b90f8e 0x28cc3d680c11655 0x278400787750126)) (q (w 0xc941d78675007e 0x107420d80830642 0x1eee3c987b10f76 0xc10b802b1461) (w 0x2aac18f868f11fe 0x404190833100e2 0x1ebc3ba83af01fe 0x11dc05980cf13c2))) (q (q (w 0x236c1b687bb0796 0x13b445785f70d32 0x1ef433587bf1432 0x124424787930f62) (w 0x1f0446b87b50aee 0x124c3aa8a130f66 0x1ee43e384850f6e 0x1ee4268811508fe)) (q (w 0xff41f4466b822a 0x1d5602b89808d1f 0x1dd628b835311a5 0x19aa3c9c32f15b9) (w 0x1ee408a84d51272 0x19ae1e9841c822b 0x4523d7c3d30835 0x85c13a41159476)))) (q (q (q (w 0xd4c0bf852c8f67 0x1ee61c8803a8f6f 0x234a3ddc3c10ce9 0xf243e947bd89d6) (w 0x1f7a3e0c7150f7f 0x235e3f087c78bb2 0x24e62f4862f0339 0x121c3f082e10ead)) (q (w 0xf2438a49e1890a 0x284e2428af493fb 0x90250cc3bb0f99 0x5c40dc838907ee) (w 0x1dda06dc0dd01b6 0x15243ed41b9822e 0x10aa120c54f0aa2 0xefc38a43898892))) (q (q (w 0xeec3e943f78f9a 0x1bfe24986fe9517 0x252616b84931291 0xafa555c1a50fb5) (w 0x4c0f74add834a 0x2c1e275854c95eb 0x172a587c5dd0fbd 0x902595c5710926)) (q (w 0x9063d685511556 0x782555cb0f0fa5 0x3042f746378c6e 0x90c2e44b33817a) (w 0x17a259bc2d10606 0x17b259cc1f503f2 0xc7a59dc0bf0186 0xc0a59ec4ab0952))))) (q (q (q (q (w 0x224a59fc2c3050e 0x92415f4b4186de 0x33c15d4b438576 0x1eb402c89fc968b) (w 0x27f61ac83aa8f5b 0x101e20383fd0b19 0xaea5a3c05503dd 0x13ac2034b49834a)) (q (w 0x2d361fe83e49697 0x7c2504c02d1411 0x10144db4b4f802e 0x7bc0d581f0880b) (w 0x26de0ae85188357 0x1a4e23786930835 0x2d462a3838f06e9 0xbb44574b538a9a))) (q (q (w 0x2d5e005806096ab 0x2a0655384eb1501 0x2d2c5168353063d 0x168c2c74b4b89d6) (w 0x292c3504b59845e 0x2d6e0ae81ea9497 0x3bc07881cd0075 0x2e426381008077)) (q (w 0x2d7e197831e96bb 0x2d8613d85b70855 0xa14427844f0e81 0xcec02b83a896c7) (w 0x127e24f847696cb 0x2d9e25f87551181 0xcec25f88a51181 0x1e0a452c4bf1182)))) (q (q (q (w 0x16e25b4c7110792 0x2d9c5b44b6b8b2a 0x187e30f868296cf 0x7825b6c0130855) (w 0x11044274b6f8c7e 0x12fc4b983a706da 0x22945b384c10846 0x12fa452c8c11202)) (q (w 0x12fe45288c1113a 0xb92452c6a110a1 0x24bc18342498492 0x2406347842a9183) (w 0x164c2c6824d0465 0x25ce1df8720925f 0x164a5b3c3e30b25 0x9361f1858d049a))) (q (q (w 0x164a5b8c1b1131d 0x9361f1824d0466 0x23025b9c16704f5 0x2d8c3e948c1850a) (w 0x27241fe842a96c7 0x2c4c2a24b758676 0xd4c28d4b138a9a 0x2de619c851c96ef)) (q (w 0xc7a5bdc3210a21 0x5444c74b7d8666 0xd642a7854882a3 0x2e0631785e896ff) (w 0x152a590c3091641 0x1b8c2c1454b8a9e 0x2e0e31f81de8b07 0x21525c2c22104c9))))))) (q (q (q (q (q (q (w 0x2e1e27e84ff160a 0xeba517c1ff145d 0x29fc23c44238846 0x2e2e0e7856a9713) (w 0x2e3600780110a39 0xf9a5c7c0150a39 0x54c4244b9187fe 0x86416582aa9727)) (q (w 0x177425f42cb85de 0x151c1c7854c85df 0x22a60ff88a8972b 0x11e023804f0e21) (w 0x11c3be80430e35 0x2e5e02788b2808f 0xeec5c9cb930fa5 0x2e6e049841c9733))) (q (q (w 0x2e7642882d70ec5 0x1df45cfc3bb0f05 0x2e8e1dd88169743 0x13625d2ca8b0f99) (w 0x21c4b44ba78926 0x2eae1dd877c9753 0xaea5d6c3bb101d 0x2e2e5ca85471716)) (q (w 0xb244d5c9ab0bad 0x6642f68632975f 0x2ec63f7814a8333 0x2ece0f6800f03d5) (w 0x2eca5dac3bb0fc9 0x2ede3c3814b033e 0x1df2313c2ed0c4d 0x1e1c0a54bb9877e)))) (q (q (q (w 0x59404b827c9777 0x163c47f890e977b 0x2efe19e8018921f 0xd461aa83510a35) (w 0x14625e0c4eb0a39 0x93c15b4bc389d6 0x5ec0bb81ea978b 0x2f26190851c978f)) (q (w 0x2a25e5c2df15cd 0x6840d54bcd8046 0x15842a34bcf83e2 0x67c4d282ba8ac3) (w 0x2f161238bc497a3 0x1dc25e9c3c90e1d 0x1faa5eac485090e 0x7c25ebc7170792))) (q (q (w 0xf2438b4bd982ca 0x2f76430814a97b7 0x20425efc3bb0eb9 0x91c13e4be18776) (w 0x11f44f3837697c7 0x2f960b2827c86ef 0x240600889011531 0x2f543b084931085)) (q (w 0x1f3c17987b497ab 0x2fa619387cc97cf 0x1c325f5c4e30fb1 0x6945a94bed8792) (w 0x29b62ca8a6c96a7 0x1c6a4b9c9731025 0x25cc5f7c3c90776 0x1b765ea86dc92e7))))) (q (q (q (q (w 0x7ba5eac5510f15 0x2d1a5f8cb8d02d2 0x1540f44bf382b6 0x2fde106815b17eb) (w 0x2eda57ac00d15e9 0x2fe60e5813f028a 0x2d125fdc1c71765 0x1bc5574b4585c2)) (q (w 0xef43884aaf8476 0x2ffe1b0878097fb 0x11da600c36108d9 0x12fc5094c03819e) (w 0xd4c2964a13899e 0x301e0c98538980b 0x2282604c4850f01 0x1462605c353069a))) (q (q (w 0x176c5b44c0d8a52 0x17745cf4b6980c6 0x303e3c7833d0efa 0x2a02608c5b504f5) (w 0x304e2d3852d0626 0x2d6460ac169034d 0x163c1178c14982f 0x15045dd8c171826)) (q (w 0x13ac28e8179038a 0x1e3a609cc0f1142 0x303c28e8145182e 0x10041f24c1589d6) (w 0x16bc18f837116da 0x163c47f85ab0a4e 0x304c55387870d76 0x30545dd85bb0346)))) (q (q (q (w 0x2284275851d02f2 0x1aec28e45af981e 0xd545c68b688d77 0x16bc3c8859f0a5a) (w 0x68c35d858f0b26 0x30545dd81bf0386 0x2284275851d02f2 0x17643c745af981e)) (q (w 0x59c5fc8232954f 0x27d43c14233828a 0x15341ac88ab0bba 0x16341f087810796) (w 0x2284293831f0b42 0x13ac2d78b95181e 0x8c435d4b698f0e 0xc7c47f823316d2))) (q (q (w 0x15ac0a2878f0a4e 0x303c28e88a10f0e 0x13ac2d78b950a8e 0x2942119caa70f22) (w 0x1c1a2d7c121050a 0x203a35dc4e3118a 0x1d22462c73b086a 0x9d2528c84b086a)) (q (w 0x2640574237846e 0x8cc3c64b698042 0x5fc0bc81ee97f3 0xc4c1bc83ac981f) (w 0x4260848af69827 0x1b7623f84770db9 0x241438881230f05 0x2bde03d80b0920b)))))) (q (q (q (q (q (w 0x2bda60ac04f0f99 0x101260bc459052e 0x10945a64405888a 0x29762638a5c969b) (w 0x19aa5cdc4cb1735 0x2745f2466b8986 0x115626284549833 0x2a5254ec4431539)) (q (w 0x13343514a95898e 0x23f626388fc8d47 0x2cfa56dc4cb15b5 0x132c5924b3f85ce) (w 0x2d562608b54964b 0x2cb2532c97714c9 0xc2c58a4b2d89f6 0x1c262628708962b))) (q (q (w 0x28ba0ccc1350331 0xbac4544a2f85d2 0x252608e89489153 0x305a60dc00d1531) (w 0x13143674c178292 0x2a3627c8a8c8d9f 0x2b22349c4c30d25 0xba44604ac985ce)) (q (w 0x2ebe1738bae9183 0x16ba0a8c13302a1 0x132c51945af85d2 0x1ade26686b68997) (w 0x2a12256c4ad1539 0xbc447e44bd897a 0x130e26187ae85e3 0x27ca3d7c2f51649)))) (q (q (q (w 0x7142b448fd898a 0x179c2ff805293e7 0x23fc2d5858e8bff 0x28ce0b28ad88b57) (w 0x1fda542c3731125 0x11fc23b4a9d8bba 0x22842758a2a964b 0x3076271850c9457)) (q (w 0x307e01f814d03dd 0x21b2610c5010e01 0x9ea611c821064e 0x2adc2964c25801a) (w 0x2ee43884c278a32 0x30a61df872a9773 0x151a615c059075d 0x1b242924c2d834e))) (q (q (w 0x30be02d89888d93 0x30c62a38b950ad5 0x9da619c3610a79 0x8c44874c358136) (w 0x16ac0b084ec986f 0x15fa61cc23115a6 0x12ac4e34c3b87a6 0x30fe27e814a987b)) (q (w 0x2baa620c22b0295 0x31160198c438362 0x311e201840104b1 0xeb2624c0d30575) (w 0x16c5814c4b83ce 0x31360d28bb29607 0x264a627c16909dd 0xf8c2c6499380b6))))) (q (q (q (q (w 0x314e067847898a3 0xafc15d82dd1881 0x315e02a81f098ab 0x290262cc3af1755) (w 0x5413d4c5b9882 0x57c620827698bb 0xa3c13a4c5f8026 0x31863c38bbb1882)) (q (w 0x7c2631c5dd0f05 0x2ee40cf8c6580b6 0x189c0b289609773 0x1e3c1498c6098cf) (w 0x25840cf862718ce 0x1e3a630c2e70ef2 0x26fa633cbbb051e 0x26fe214842d069a))) (q (q (w 0x2fea634c3b50ce9 0x1de41278bbb033e 0x2ee25fdc96105ce 0x2edc15b820b04da) (w 0xb9c3bc8145033e 0x9b66338bfb12c2 0x5ec0bb8c6103d5 0x146a136c26d12c2)) (q (w 0x189a5dbc4ed067e 0x3c612426d84da 0x2ee45ec89609773 0x16025fdc62704da) (w 0x72c2a34c258dc6 0xad45204c619862 0x189c13682e70ef2 0x303c6204c6797f6)))) (q (q (q (w 0x1e1c0b28bb904ea 0x25840cf862704da 0x31ae5fd82e70ef2 0x14e42a885d90f21) (w 0x2fec0c486e71346 0x1e041d783768dcf 0x1b9c2c283cb07a6 0xb9c3bc81a50f16)) (q (w 0x1dfc3c78c6717f6 0x9ec10b809d002a 0x25b40b28bb904ea 0x9b463586ab0f12) (w 0x694278878d0c4e 0x2fec173877912c2 0x2fee1ac847c8dcf 0x1b9a633c16704e9))) (q (q (w 0x9b417387791602 0xf2c592426d8c4e 0x11ac53685c88dcf 0x22dc35386f914db) (w 0xc9c3be4b25915e 0x1e34119878a98d7 0x31b611082668467 0x2f165e28bc7187d)) (q (w 0x31be1478293187d 0x31c62a882d70b95 0x52a3a2c7450295 0x205c0a54c7390b2) (w 0x20640a987cc98eb 0x241e483811498ef 0x31e640983611069 0x31ee04980870e79))))))))) (q (q (q (q (q (q (q (q (w 0x2e1263ec0830851 0x3143a84b8585ce 0x2243f340bb8176 0x1f3a63fc7370ef2) (w 0x31ee63d87350112 0x32060a980870e8d 0x52a22ac94f08a9 0x21540a54c83908e)) (q (w 0x321e1ac853a990b 0x21aa5c1cb830bad 0x11da644c7df02a6 0x322e1f189e7137e) (w 0xd3e1a7835310f5 0x1c1a1a9c4cd12a9 0x13c1d2495585ce 0x24c1344c8d864e))) (q (q (w 0x77c0158b70991f 0xb9c3814c9183c6 0x2aa61178aa88e07 0x28422b0c1a30ac1) (w 0x2c5a649cc370b5a 0x7fc1824b1786e6 0xa140878302992b 0x326662f827a992f)) (q (w 0x66a64dc21f04d5 0xb9c15582ad005e 0xe5e1cb856a993b 0x13ec0b782430279) (w 0x32860278812993f 0x9b2651c04f12f1 0xbdc1364ca585da 0x166c32386ee994f)))) (q (q (q (w 0x301a323c23d044e 0x5f41074c078aa2 0x272a654c06500c2 0x72c03249cb828a) (w 0x56c0f74cab83a2 0x32be021877e995b 0x2902658c4bf116d 0x2ebc3f34cb3921e)) (q (w 0x20b265ac2170462 0x13842a785310a8a 0x16b4520453186b2 0x12fc2708cb50b1e) (w 0x29062ec88330bba 0x62429a854d1059 0x2a4265ac35909c2 0x2e0a52dc80f14b6))) (q (q (w 0x32d452087cf02a6 0xbac0ff85dd097e 0x296e1dd8a5a9483 0x7fc5c14cb79046) (w 0x2f9c2ee84bf1973 0x2f9e3e7815303aa 0x19ca659c2311965 0xdcc4114cbb891e)) (q (w 0x28d61688a34997b 0x32fe0d28c611765 0x33062dd82c90fce 0x9ea661c1170efd) (w 0x288462d4cc5812e 0x20a42a381a318b7 0x32de2428cb6998f 0x321a664c1890a75))))) (q (q (q (q (w 0x1640f683ad0312 0x332e59186ee990f 0x33361dd8c87101d 0x672667ccc3060d) (w 0x12fc37a4cd18056 0x334e41885dd0deb 0x20cc66accc315c9 0xa1c1e88a8c99af)) (q (w 0x208c39e89f50512 0x14c452d83c5198e 0x1e6c3fe85750a9e 0x20bc270827f104a) (w 0x176441988b70db2 0x14c641885dd097e 0x203c65eca071979 0x15345c583bb0166))) (q (q (w 0x141c0ef8189196a 0x1ed441985dd104a 0x138441885d9197e 0x151c0c48be6996b) (w 0x32d42ba85310a9e 0x175c457863f0d4e 0x177425f88b70db2 0x20c42ec8cbf0f6a)) (q (w 0x27ac5f3453189c2 0x27d42a383cb0312 0x296c2ba88230a9e 0x1b6431f86a7196a) (w 0x290445b85d7115e 0x1f9c2988cbf0f6a 0x333c27084bf19ae 0x20cc2ee882519a6)))) (q (q (q (w 0x14c641688310bb2 0x290645b86f915d1 0x177441284bf196e 0x14c40ff87b51982) (w 0x20b441885d91066 0x13544d8453189c2 0x1be432e82c915ca 0x82c106893e94b7)) (q (w 0xbec5114ae9990e 0x154424289b10a7e 0xa041f588c297cf 0x2c0419887cf063e) (w 0xebc5f388230e16 0x77c0f1818d007e 0x1f9c5ac8ae90f6a 0x148c407871d14b6))) (q (q (w 0xf041dd83c90a0e 0x333c2ba83c504fe 0x1b6437c863f1346 0x22dc2eb87070cba) (w 0x1e6c41488270ffa 0x177441284bf09c2 0x20c42ec88330aa2 0x141e29884e3105e)) (q (w 0x124424782431659 0x15444d885c70606 0x124424786749053 0xf041fa8b2c9187) (w 0x2c8c4618a27117a 0x1be41e2882905a2 0x20a62a888b70cba 0x2ba61218ccb0b35)))))) (q (q (q (q (q (w 0x138c2838cc31051 0x1e6c41387fd0a62 0x20cc2ee8825097e 0x141e65288310bb2) (w 0x14c60d681891861 0x20a60ef8cd103c5 0x32ea5f3c5dd1061 0x1bd466a4c878922)) (q (w 0x32c237acbe7104a 0x5ac6624cb597ce 0xa243e7873d196f 0xb4416a85f10506) (w 0x209c667827f060a 0x334c39eccc30f36 0x1afc4158be7104a 0x1ed265dc50709ca))) (q (q (w 0x3272663ccbf03fe 0x330c181823b0ca6 0x20940ff82031646 0x1e6c41385dd097e) (w 0x334c41882c90c6a 0x141c27286bf1976 0x194c66387e68ca7 0x32ec41685bb09c2)) (q (w 0x32762ee8cb08ca7 0x230a529c16914a5 0x90c5918cb1878a 0x330c4d885c70606) (w 0x177464e88250df2 0x15443cd88270ffa 0x209466183051977 0x334c4188cc78bba)))) (q (q (q (w 0x2bd45b94ccb8ca6 0xf140b986c899a3 0x1e6c4138ccf0aea 0x333438e4cd58aa2) (w 0x7cc0ff82090f6a 0x154438389a319aa 0x327425f88250db2 0x334c16888310bba)) (q (w 0x332c16a85070ca6 0x194e0ab81de8a0f 0x3342665c47f09bd 0x59c613817f0306) (w 0x17644184ccd8d56 0x141c66ac83319a7 0x14646078c268a0f 0x336662e851c99af))) (q (q (w 0x14c60ef85311051 0x1464613818319b1 0x141e652850699b3 0x20cc25f8cc112b5) (w 0x17744128cc30bb2 0x267e4cf85389983 0x1aac0b38b8f1821 0x123c1dd89ac8d57)) (q (w 0xf1401984850922 0x24ec35085391362 0x2b9452d865f12f6 0x26b62a884918592) (w 0xb54291803315d5 0x15d4350853905a2 0x197436c89a3060a 0x26b42a888b70e0e))))) (q (q (q (q (w 0x330441686ab1056 0x12fc41288331986 0x209c3fe85dd0bb2 0x20c40ea85070f36) (w 0x32fc56487e68067 0x330c2ec8833097e 0x1242355c5dd104a 0x209428388270ffa)) (q (w 0x176441985510bba 0xa0c1408c448923 0x333c18286a10a72 0x22dc383865d1346) (w 0x1544283879b104e 0x330c355882d0922 0x176425f88251066 0x20c43e781d50bba))) (q (q (w 0x160441740338066 0x9d456982170923 0xc140a6827f0b7e 0x1b8c32e81df199e) (w 0x1c1c50e88b71256 0x12fc56487e70a0e 0x151c0c488251986 0x1aae2ee87b50a9e)) (q (w 0x19cc14584371179 0x187409e864f190e 0xf040b982d105aa 0x15d466783050696) (w 0x1c1c45b85f50cba 0x12fc3cd88270ffa 0xa2e2ee88251986 0x208a327c25b0d56)))) (q (q (q (w 0xd6405980cf140e 0x20942dd854d1716 0x193c41846ab8bba 0x330c182464f8066) (w 0x209425f88b70cba 0x2d6424849ad8bba 0x14a42ba893f0b7e 0x68c4158a2d0a3e)) (q (w 0x14c4355815304ba 0x287431f894f0dc6 0x1f3c2dd85070bae 0x327436c85dd097e) (w 0x18bc3da882d0fce 0x197466782830bd2 0x1f3c3cd8827193a 0xb5416885dd104a))) (q (q (w 0x26b416b875f0592 0x14c60678a888923 0x20b432784911061 0xa2c41840338066) (w 0x124612d80330aa2 0x19cc51383f51179 0xf041e2813d190e 0x331c141828105aa)) (q (w 0x209432e8cc3199e 0x1ff42ee8c9d097e 0x193e2a8879b104e 0x12443e780331062) (w 0x124601f899a8067 0x194e2f486290ca5 0x1d7a019c03319a9 0x121424988230a62))))))) (q (q (q (q (q (q (w 0x2a1438e453188fe 0x208c1dd83c9101e 0xaec0598cbc8d57 0x28e23e7c3590a86) (w 0x1bd441949ad807e 0x22f41f68aec8deb 0xf1433a88c30b2e 0x2094661873d0782)) (q (w 0x141c41387fd097e 0xcc275882f17ce 0x20b44198cb50cba 0x15b43e78a5e8e7b) (w 0x287429f86c3129e 0x141c41387fd0e0e 0x203c29883c50782 0x203c29884d90776))) (q (q (w 0x330c18282c10776 0x20c42ee84bf104a 0x1cf441584ef0aee 0xcc41986f50fce) (w 0x32d437c86b30cba 0xa2a019ccd3105a 0x176441985510c9e 0x1aaa019c0331062)) (q (w 0x12fc1648a41090a 0x177441285d91066 0x20b401981ff0f6a 0x7b402c8bac8517) (w 0x209414587e7034a 0x7fc3da81f30bba 0x20b401982090e3a 0xb24622428b9062)))) (q (q (q (w 0x32ec350853905a2 0x3274383865d1346 0x176425f88330aa2 0x141c3cd88270bba) (w 0xa2c019820703fe 0xa2e59187ba8067 0x14e2019c0331061 0x16c0d545079346)) (q (w 0x15b613f87b28a63 0x5940f7464f82ce 0x1aaa37ac05b0d57 0x3294019473d9772) (w 0x1e6e06085e08067 0x25523d9c15d1819 0x29ea3dac5510a0e 0x1522260c4c1022e))) (q (q (w 0x23fc1f247bb86de 0x253c53647cf8b26 0x126c58647e79276 0x5340f4449b8632) (w 0x9ac415c03f03d3 0xfc61f8859c9483 0x13922cec6290bd1 0xfec03c46298d7e)) (q (w 0xfee17389a880f3 0x2c4a458c8b10d45 0x2f43cd49a986e6 0x296e2a885748f37) (w 0x178252fc79b0bd1 0x13a42864a6d811a 0xb9c0c989aa9513 0x2c3632e83009357))))) (q (q (q (q (w 0xfc62c083f10b09 0x18945d6c6ef09ca 0x17b25f3c5e90be2 0x62c0ef4c0d8092) (w 0x2eb635f8bac9823 0x6f42ba834b0a49 0x31ec3bf4525836e 0x23ce47981e0988b)) (q (w 0x327624280c50fcd 0x327265ac90f04ed 0x24c617380c51262 0x10ee311869d0875) (w 0x72e0df81cb0a91 0xabc1558073164d 0x138c2c2462385ce 0x29360c18a4c8d3b))) (q (q (w 0x14f264ec14d04f1 0x32ee2718a1d0d9a 0xbc265ec1ff1591 0x26b429d4cc1809e) (w 0x8a637b8228935b 0x33237bcb3b0279 0x7ba303c5e70c0e 0x182c3484cc380b6)) (q (w 0x33603a83db019a 0x182e184830d0841 0x5340ed81ef0229 0x8a2663c1f3007e) (w 0x175a114c13700e6 0x8141834b6f96de 0x12142e44ccf8506 0x158e2b1854899a7)))) (q (q (q (w 0x206a66ac2d70eb9 0xc9c32b4cdb8776 0x337e14085e899bb 0x315a670c2831469) (w 0x68c2b14c57834a 0xecc218898c8ac7 0x14a428d4ce3876e 0x339e02288b299cb)) (q (w 0x33a60cf820b03d9 0x1dda675c3bb1041 0x26543ef4c15982a 0x31ec045873099db) (w 0x13c081408b8826 0x8340ac81ee99df 0x33ce0ff895a99e3 0x11aa2afc55f0f75))) (q (q (w 0x24d220bc6a7082e 0x58c55b47bb82a6 0x33d619084c2926b 0x22f4457841714ed) (w 0x1a64231841c882f 0x118e45788bd14ee 0x33de0a983270d75 0x1c7a556c5411559)) (q (w 0x1e4267cc72d090a 0xe7c5034c099812 0x105e062841699f7 0x8da67ec2170e05) (w 0x764178423782c2 0x22bc5648a550bee 0x9ea67fc0c50592 0x78c183814d04fe)))))) (q (q (q (q (q (w 0x340e5fe87829a03 0x341641180930fa1 0x2b4a683c0bf1319 0x24b46474d0982c2) (w 0x342e2ec87e0925b 0xc1a686c3450655 0x24b608b82ed125a 0x11b2687c3c51281)) (q (w 0x120c50e894f06fe 0x344e01a80609a23 0x25c02b816b177d 0x28d44614bbf8036) (w 0x1dbc16b88789a2b 0x346651187e09a2f 0x3ba68dc0c50f91 0x1ec0534d1d806e))) (q (q (w 0x34864cb88709a3f 0x2bba16fc2df1595 0x180c04a4aef8522 0x180e03d80aa812b) (w 0x2cb2691c3b71185 0x4c0574d258696 0x192e325826a9a4f 0x2f2267fc2ed19fd)) (q (w 0x8843814bc989c2 0x34ae0b584ec9a53 0x2eea696c3270a21 0x206a697c2dd05b6) (w 0xa042f84d318aa2 0x114c03e80aa9a67 0x8841e985849a6b 0x31c06485ec9a6f)))) (q (q (q (w 0x32623f847a818f 0x263223dc1630a39 0x64c52c4d39879e 0x30c1b2846e94b3) (w 0x34f60df814a9a77 0x1e4269fc1531839 0x1de26a0c7f905e2 0x2b0a6a1c7e5009e)) (q (w 0x288c3e84ac38126 0x45c09087309a8b 0x10d404484629a8f 0x210406287f688c7) (w 0x352e41c814a9a93 0x35363ae84931041 0x20ce3a784351065 0xeec6a7cd311041))) (q (q (w 0x34c42e54d518aea 0x103403f4d539042 0x2062076c0ed01e6 0x344eb440d8776) (w 0x26ee4dd827a9aab 0x210a6abc40714c9 0x3144214d419a82 0x1dd42154d598ff2)) (q (w 0x117618c845c9ab7 0x2e1e19c8b871ab5 0x356e3fc819310e5 0x2e1a6aec013184d) (w 0x50411b4b878a0a 0x357e27f8516846f 0x25c26b0c3c90e59 0x30d421480ab0806))))) (q (q (q (q (w 0x154451340ab8136 0x358e1eb8606986b 0x2b82488c91103c1 0x359618c837114fe) (w 0x20b25f7c3af17dd 0x32ac2b34d6794a2 0x35a61f18c1a9957 0x327a0e8c1d1072d)) (q (w 0x96c04543978266 0xab617382ac8117 0xac2157c2e7055d 0xb9c15442b185ce) (w 0xaae17382aa8553 0x34ea481c2e71205 0xbd408444c7898e 0x32362648c8c8213))) (q (q (w 0x325a64fc4cd1945 0xba46674c9785d2 0x284e1738a129947 0x2baa364c4f70d91) (w 0x4d46214aeb826a 0x1eee17987ba9887 0x1492518c2e71461 0x4dc4e9413b8276)) (q (w 0x274e2668b968a4b 0x33da52ac2e714a9 0xbcc32544c98992 0x2e5e0a08c388c97) (w 0x24c2266c4cd1161 0xbd464744bb8976 0x24c61738c6c9163 0x1b02478c2eb11e1)))) (q (q (q (w 0x131460046c185ea 0x29661738a58898b 0x1bfa260c2ed0981 0xbdc4e946ff823a) (w 0x132617984c893a7 0xf9c1ff831915a1 0x7140a54ad186ee 0x30060df81a8838b)) (q (w 0x1e2261cc5511095 0x22436f4c6b98d6 0x31b610b82ac8dbf 0x30c2305c60b0ff9) (w 0x59c61341cf839e 0x190e0018642991f 0x28da667c68706cd 0x26e61f189b9138e))) (q (q (w 0x2de45c381791ab9 0x2dc1564179960a 0x240a166c2cd160b 0x2ad418f4b798c7e) (w 0x18743158156956b 0x67c0a54157826e 0x18ae0ff81de8c3b 0x2e1e1968929063d)) (q (w 0xeb41ac88f50d25 0x47408b87508d27 0x33de08b877c91eb 0x1e2269dc4a708ed) (w 0x1bc2f04d5d822e 0x35b6253876e9ad7 0x1612113c2c3044d 0x1a726b7c1370272)))))))) (q (q (q (q (q (q (q (w 0x13c481469d87a6 0x35ce38984b09ae3 0x34e26bac1170f0d 0x233c1564d3987ae) (w 0x233e33286550606 0xf9a6bbc2ef12cd 0x5942984d7987fa 0x35ee087873a8a63)) (q (w 0x1872177c2ef12c9 0x25960f781f102f6 0x27226bec3710895 0x2a25bacb7507d2) (w 0xe3c5704d7f8806 0x7fc331438f8632 0x7fc0f1466391e2 0x1dd66af87749b03))) (q (q (w 0x8da6afc1ff0ae9 0x2db455b4237949a 0x271a6c1c333149b 0x361625f886106da) (w 0x17746c2840b08e9 0xbbc44e82ef097e 0x102c2ee89668817 0x271a205c963097e)) (q (w 0x1774205496386de 0x22c622440b897e 0x1114430831e8117 0x136c44e4445888e) (w 0x35dc20582ef097e 0x29944e68a7e85df 0x33b44fd440b8e26 0x19c0e4803c897f)))) (q (q (q (w 0x2df443d496780c2 0x27ee2a8853a939b 0x1d643f98c710ff1 0x2bc128808094ff) (w 0x131442140818152 0x20f25bec8731042 0x2df42358c459362 0x2df6177893b129e)) (q (w 0x1c3a451c0111145 0x1e2a6bbc1130216 0x36163c0877d11fa 0x361e17780c508d5) (w 0x1eea6c4c0450e59 0x33dc4094d8b809e 0x363608b884a99ef 0x2df2571c2e715c5))) (q (q (w 0x1e02549c0831526 0x36343c54b7d822e 0x363e67588509b1b 0x36463c0810b0ec1) (w 0x1d22397c10f0e5d 0xeec3f54d938242 0xb9c67e8b249b2b 0x21c4444cfd85de)) (q (w 0x3082444c2ef192e 0x31b43f34c2189fa 0x2b261778ac898db 0x7924f7c9ef0989) (w 0x18ee17781530c76 0x35ca5becb7d1069 0x2aee55d84eb0726 0x197432f865118d9))))) (q (q (q (q (w 0x19743088cc098db 0x365e1648cfc9ae7 0x17ea4bbc9771569 0x3146cb45fb85de) (w 0x365e1dd884a956b 0x1e3a6ccc3bb1069 0x11fc1648cfd018a 0x31b61778c6c99fb)) (q (w 0x366e0a484fd0b55 0x1df267eccfd1081 0x361c5cf4ab5956a 0x2ad451b847f0796) (w 0x11fc50e894f0bba 0x2ad61778cfd05ce 0x12ea6cec5dd19f9 0x367e30984bb9242))) (q (q (w 0x2ad44088d9d1b31 0x36761dd8850956b 0x367455a85dd10f1 0x1cba55acab51042) (w 0x136c55a472f8216 0x7fc39e89069b43 0x2b9457181f304fe 0x43c4448c6d0fa6)) (q (w 0x1e0c3a082c9018a 0xa7c173847f106a 0x22f2444c2ef089e 0x33f422788891a8e) (w 0x368421782e708fe 0x1a82444c2ef156a 0x36846c7490786c2 0x44c38d48899112)))) (q (q (q (w 0xcd44ef471b8efa 0x31b62ed8888956b 0x28b267ec8fd10e1 0x212a6d0c4fd09fe) (w 0xeec3b14d939b26 0x1d8c08587829b47 0x31b44274da591ea 0x2745664c6d9102)) (q (w 0x369e0ff8300959b 0x31b26d4c1171755 0x360a444c8890bb2 0x2ec1564c6d89d6) (w 0x36ae67683068177 0x241a22ac4551439 0x25ec5328dad89c2 0x29fc2fd86f90796))) (q (q (w 0x1fcc3fc875905ae 0x33b453d45fb8fca 0x4643a84a7b85de 0x1daa08cc72f0e62) (w 0x11ac05c875d11fa 0x189c6c28a1d129e 0x3354410472f85de 0x21cc22a879094ff)) (q (w 0x29ea22ac2ef05ae 0x2b7c53dc6271a2e 0x29ea66ac4b309b6 0x17ec66a84ed1966) (w 0x29ee08c847f1112 0x354a26ec4dd0965 0x29da66ac2ef144a 0x2a4e1778a1d1526)))))) (q (q (q (q (q (w 0x2e43b886fb0ed5 0x1bee177878f1526 0x1bec53f84550edd 0x32d222ac47f0c4e) (w 0x26c13e842b0a2a 0x12cc22484550462 0x1cbc61b80aa88ab 0x11542768a370796)) (q (w 0x17ec53d844909ba 0x2ae23f84b31112 0x1e443c58a2518e1 0x292a22ac2ef0216) (w 0x30d447e86cd0b2a 0x1dac28ac361143a 0x189c22a87710eba 0x26c45d445585de))) (q (q (w 0x112405584550462 0x222423f85fb14f6 0xffc37e409b8966 0x26e259809b0157) (w 0x275a22ac8890fed 0x7fc5b745fb9382 0x6244518ca9008e 0x28ec1ca85490ac6)) (q (w 0x11544a5896109ba 0x2ac25b8393071a 0x136c177809b0966 0x42c3b8409b8966) (w 0x1bee1758c9489bb 0x287237ec10b0f01 0x11fc622893b194a 0x26c421876105ae)))) (q (q (q (w 0x1bf4679472f85de 0xe344a58a3b05d6 0x1cbc05584b70726 0x210c3f4876105ae) (w 0xbbc25988890136 0x2ae17785148137 0x26a25bc91d0df5 0x187204dc4b30bba)) (q (w 0x2bd455e44b3845e 0xaec25982b88a2b 0x18761188c188967 0x1c9a37ec169168d) (w 0xbbc1de810113de 0x1cbe01a81a8877b 0x1d860b5809d13ad 0x21243e98d8b0f05))) (q (q (w 0x2d342d848bb85de 0x12ac61e89768b63 0x253c507491d8952 0x33541608a1d0572) (w 0x11fc2c58cfd05de 0x360c59e49618796 0x25844e0c86109b6 0x187426d862712ee)) (q (w 0x258226dc4ab0952 0x13f448e87611156 0x1fdc2ef89c109b6 0x1f9226dc8890136) (w 0x96461f461d9b2a 0x3940cf85b50a52 0xae415b833f1212 0x2eda072c5870b16))))) (q (q (q (q (w 0xb740a581690a52 0x28dc27e80e505b6 0x2422072c5dd0c3a 0x3942d98587867e) (w 0x206c698853881cb 0x1b3c6cb49099042 0xef61de8bfc8d9f 0x147248ec15d19c9)) (q (w 0x3944b0c33f02d2 0x39604d84db1112 0x1cec090891b145d 0x48617788130f9a) (w 0x2d8c48386cb11e1 0xef4365c8511096 0x3840308905008e 0x1e2a1dec47f0166))) (q (q (w 0x25ec6778791120e 0x136435c86b30c36 0xef407681070d96 0x20c00381150242) (w 0x1d8460d842d1156 0x113c2208395067e 0x13f457e8a37085e 0x177407284e10c3a)) (q (w 0x11fc444809b09b6 0x24ec29f43bd85de 0x33dc51784390cbe 0x34c43e6873b0242) (w 0x204c40a87fb1042 0x186c0808d028d97 0x1843548905008e 0x11fc05980e108d6)))) (q (q (q (w 0x1c36582b905de 0x11fc55e88a30132 0x11e17788ab022a 0xbbc4258d9309b1) (w 0x1aa661c885081c3 0x14dc3548d4709b1 0x268c35980e106c2 0x2cc23586a5123e)) (q (w 0x62436740e185de 0x113c09080e1057a 0x22ac08a8047085e 0x12c41be83950ec2) (w 0xef41e583ff0b16 0x394270861d0aee 0x222404d84db0bba 0x146a023c2ef08fe))) (q (q (w 0x30fc294833f02c6 0x187402382db05ba 0x26c26d85dd1112 0x38625b89b0808f) (w 0xef619f8b6d0a39 0x1d040ff804f1751 0xbbc3e98b630f06 0xeec3c18741021e)) (q (w 0x22ac08a842f0242 0x113c2ee847f0ec2 0x16c44f5412185de 0x4841de44b78462) (w 0x177407280470c3a 0x3662023c88909b6 0x11c40888410bba 0x207c3138cfc808f))))))) (q (q (q (q (q (q (w 0xf2c3fb847f1966 0x11c276871314ca 0x1872072c8411112 0x177407241218bba) (w 0x14fc67b88bc877b 0xba450e893b078a 0x1fec4108d310f9a 0x136e1778813102a)) (q (w 0x365c6ce86270155 0x1c4c258837d09b6 0x15dc02383bd09da 0x2742fd40ab88fe) (w 0x39409080ab096e 0x11e02384ed1112 0x11c40883bd1b31 0x2ae1ff89dc808f))) (q (q (w 0x2d4a072c1f31765 0x69415b8a370b16 0xafc2c58a368243 0x271c09080e91716) (w 0x69404d84ab1842 0xe344a540e9808e 0x2ac25841218726 0x115402380e90242)) (q (w 0x102c61e8c6c81d3 0x36021dec4eb1b42 0x207c3c78c89009e 0xef4383892b022a) (w 0xbbc04d804701d2 0x2cf2074c0e91156 0x8c46cd8c3d159a 0x177c22a809b01d2)))) (q (q (q (w 0x1872074c5dd0137 0x32e21dec0e91112 0x22ea1ffc2ef18ee 0x4541ff81ff0776) (w 0x152417781891156 0xe341c983bd0242 0x11c55d80ab0962 0x274475412181d2)) (q (w 0x15141de856318de 0x2ac2588393071a 0x48402380e90136 0x25a204dc5db008f) (w 0x2ae17780450412 0x1c4204dc09b1105 0xc1a074c7510236 0x45c3c740e581ca))) (q (q (w 0x6e43e9411b909e 0x6e617789f08243 0x26a1decbff0f15 0x3a2023c0470bb2) (w 0x7cc415409b9aee 0x1934183810304d2 0x3a617786670c36 0x9f413f82171225)) (q (w 0x3fa1ffc16716e6 0xbbc08140ff85de 0x102e177841a8207 0x40220dc2ef09b1) (w 0xbbc082410185de 0x1156177846c820b 0x11a2235c2ef08d5 0xbbc20f446985de))))) (q (q (q (q (w 0x10861778420883f 0x11ba20ec2ef0839 0xbbc1d2446d85de 0x11be1778914874b) (w 0x25e2258c2ef1165 0xbbc4b444b785de 0x136e177895c89b3 0x19a22b1c2ef1179)) (q (w 0xbbc45b45b185de 0x175e17785d68bf7 0x2872334c2ef124d 0xbbc45746a585de) (w 0x1b3e17787068d97 0x29da383c2ef1461 0xbbc45a482b85de 0x45617781149113))) (q (q (w 0x2eba457c2ef14d1 0xbbc4a448b385de 0x1aee17786ba916b 0x16ba45bc2ef15d9) (w 0xbbc08445af85de 0x22ee1778a268213 0x2c92381c2ef0e05 0xbbc4aa48bd85de)) (q (w 0x1ed617787b491d7 0x32f2489c2ef1355 0xbbc4ad491585de 0x1f9e17787e69237) (w 0x2e0a493c2ef1975 0xbbc20b494985de 0x1eee17787ba882f 0x331a37fc2ef0dfd)))) (q (q (q (w 0xbbc688494b85de 0x256e1778a5492ab 0x33fa4aec2ef19cd 0xbbc231496985de) (w 0x25de1778cf288c7 0x24424bcc2ef1a51 0xbbc61a491185de 0x1b7e17786de92f7)) (q (w 0x287a4d5c2ef174d 0xbbc30549c185de 0x27761778a1a8c17 0x7c2177c2ef19dd) (w 0x2f624f5c271001a 0x1a9c36549ef801a 0x283e2ee884c93e3 0x107a50dc1ed0229))) (q (q (w 0x22c3bb4a1d8d32 0x5c62e408b98f6 0x2ee4512c3af143f 0x28c61e58420944f) (w 0x108251dc1ef0229 0x32bc38e46158c2a 0x240600689008e3b 0x10de21b84390ce9)) (q (w 0x9fc0f98cd10229 0x10e618286fb0606 0x106a525c47f1361 0x3152332c6650d6a) (w 0x23cc0814a55819e 0xfbc03a898c91e7 0x29a60b781de931b 0x1b4017816f16e1)))))) (q (q (q (q (q (w 0x40c08081e303c2 0x29de11f861b0c7e 0x21f60c98ae510f9 0x194a53dc1730d91) (w 0x29dc182465394d2 0x3fa534c667060e 0x1ae04280a300d6 0x28e333863f1a01)) (q (w 0x4f414082c30601 0x53c0c581910bda 0x199c31f81e303c2 0x45c3c6430185d2) (w 0x2a4e2fb86ca94ef 0x177443a4abb820a 0x29dc576c84d159b 0x2c9649d86a494ef))) (q (q (w 0x16a2586c5fb1619 0x25da2d4c5d50bb2 0x1abc24a497785d6 0x2d360c98706968f) (w 0x27925b7c2d70df5 0x329c2314b71869a 0x2e9e4a7846c9707 0x292a5d4c2b515a1)) (q (w 0xf4c0dc4a4b8582 0x2ede1e9846c975f 0x6a25fec4e310e1 0x2ffe0df83791896) (w 0xa6614c82970295 0x402562c5fb1589 0xf4c2354c1b8086 0x308649182ae88d7)))) (q (q (q (w 0x19a261ac3d30841 0x43c4604c378dca 0x85c36048c1810e 0x12453680fe9873) (w 0x6940724c458216 0x123624687e681cb 0x10823f3c10f13d1 0x24c41549e98d32)) (q (w 0x41420c83a49897 0x160c3524c558d1a 0x341a62ec3d30b07 0x122c244846d098e) (w 0x1a9447e8323129e 0x22da636c3610d6e 0x14f2637c4fb09ea 0x31b264ac1350272))) (q (q (w 0xf4c35b8c6f0612 0xd8435286cd192a 0x31be027810498db 0x11b408283a30841) (w 0x315c1178c4e995f 0x29e653c85d6989f 0x34724e8c9d10d9d 0x25c48b44ab8956)) (q (w 0x121420d40218042 0x32e644380fe922f 0xaea44ac8950201 0x514107472f8e5e) (w 0x268c3674cbb8282 0x15442fd8a28997b 0x23c402786369453 0x7fc460463783fe))))) (q (q (q (q (w 0xebc1b68b5e9183 0xcbc4f24b5f875a 0x17ae03785ea998f 0x2742668c16918c9) (w 0x6a415b49d186c2 0xb7416d814a99ab 0x339e1b0846c99cb 0x1f343ed8cef87a6)) (q (w 0x33bc3c64cf38fa2 0x33be3be87810f16 0xd9a67ecb250b95 0x63c4c74cff86fe) (w 0x17dc08082af0056 0xb9c35289210d96 0x10c42198674931f 0x31a61dc8c689a03))) (q (q (w 0xc9c50eca1d0d95 0x33f61648cfc9a07 0xf0e1e183c71281 0xeb41d7834d1661) (w 0x329408586f09663 0x32e665c83028de3 0x136a683cca50d49 0x1a643654d118216)) (q (w 0x32f665e853c9a2f 0x1e0268ec45109bd 0x34a6261841f1a0a 0x2b12698cca51589) (w 0x2d5c1d74d7784fe 0x2d5e228839100ae 0xcc40e48b3d0079 0x15c00d83af00c2)))) (q (q (q (w 0x236c5ab84df071a 0x2d5e085876e871b 0x1782523ca470bad 0x8843834d81805a) (w 0x36161e5846c9b07 0x107c21083ed07b5 0x171c1fc859a9b17 0x17ec37c82c919fa)) (q (w 0x21bc0c989489b27 0x297c0804d958fea 0x186c1408283058a 0x365e2eb8ac51236) (w 0x29b415682c30bd1 0x1e6c66f4d9981fa 0x14946cc882b0b62 0x12c6ccc5d70bf2))) (q (q (w 0xc1c6cb82c50506 0x365e2fd865d060a 0x277217ac2f504d9 0x314a6cdc2e7010e) (w 0x10042ea4da1894e 0xb842538c030b52 0x2fbe1988bee8803 0x36be142808709b1)) (q (w 0x6940f681750da9 0x22b645680fe9b63 0x28ea6d9c04f0749 0x1eba51dc1f303fe) (w 0x203a30ac0930c2a 0x207440d88190d3a 0x43c3c14db59022 0x21226dbcd470e82)))))))))) (q (q (q (q (q (q (w 0x358c20e496f92de 0x12c441586950092 0x20d421a89c10cd2 0x329c39f87811046) (w 0x1e0c4e988129047 0x158c373841c9ac7 0x2312373c6690d2a 0x274c05986e7075e)) (q (w 0xcc6a38c591056 0x25c1378bb90106 0x329e6538015013a 0x2ee404183af1ac5) (w 0x1e0c087801504de 0x329e65380970e82 0x1b544f78c2f1751 0x8c46538ca5022a))) (q (q (w 0x2741378bb904e2 0x212c6368a0093df 0xeec3c1884d106a 0x147433486e51b6a) (w 0x329436a83af09e2 0xa2437b4ba98066 0x2b1441582d505a2 0x2804087897703fe)) (q (w 0x1e7c3c18741106a 0x1bde65288451002 0x1d0c39985ef1a01 0x329e5c180bf122e) (w 0x208e41f879d1045 0x20ac41183c1194d 0x12c402486cb0d6a 0x19a434a860b1a8e)))) (q (q (q (w 0x20cc3354823994a 0x1a5441188771086 0x1bdc62c8ca50cd2 0x17640198ba9022a) (w 0x9c4041829f042e 0x27404b826f1772 0x329411889ef002a 0x9c61938c3484df)) (q (w 0x9ba37bc3910079 0xbac365426f8bba 0x27be3548d5e9047 0x1e225d4cc090f05) (w 0x35d44234c09809e 0x2c9659289b0986b 0x341a62cc3390065 0x1e343c4896d184a))) (q (q (w 0x329e0d28546984b 0xbc26a3c40307cd 0x248c05d4d639526 0x1d8c3c188350dbe) (w 0x2ee3f58741104a 0x342236fc485082d 0xd2c53d48258526 0x262c0a549238aea)) (q (w 0xbd455d4d0982ee 0x231e00b88c69577 0x15ee6c3857b19a5 0x23e641588f90e05) (w 0x275a137c26f04f5 0x22646bac017002a 0x2264463827c9133 0x3c6aa48998462))))) (q (q (q (q (w 0x272c4b28cd49aab 0x324c2d685a70b9e 0x207a2d3c2310b1e 0x169c276851b0b6a) (w 0xa4c40f45a7902e 0x2bec4c581c118ea 0x18443f380b313b6 0x1b5408a88f10cba)) (q (w 0x203c3be810f0b4e 0x275c04b809d0e76 0x2c0413f8d75194a 0xb743ae45a79aaa) (w 0x208446286ff1596 0x17644098c7516da 0x177414785b7052a 0x2c0413f8d75103e))) (q (q (w 0x329444c85a702be 0x163c2d6881e8b6f 0x169c0b585b709da 0x169e1188b011132) (w 0x25122d6cd7b0ef9 0x276c0e08d09187e 0x2bec12781770462 0x93e118827704fa)) (q (w 0x1cb438784351169 0x2c622dbc7210e1a 0x5145e545cf8946 0x84a2b4c9f30ad2) (w 0x9d2387c05b0676 0xf7424f426f84de 0xa4c137449f862a 0x6c096472182be)))) (q (q (q (w 0x71245ac06500c6 0xb8455c41c58a02 0x111621f8444928b 0xbba2cfc59f0b19) (w 0xbcc47242ef85ee 0x1f9e17687e691cb 0xe3a255c1290955 0xc4c55a438f8726)) (q (w 0xe36095838c8727 0x18aa4e5c10f1b5d 0xc7424f462b85d6 0x244617b8910893f) (w 0x277255aca0b1ac9 0xbdc47949dd85ce 0x23ce09a8ad685ef 0x33f255cc2ed1a21))) (q (q (w 0xad44f54acb85ce 0x198e175866293d7 0x105a2b2c5690ac9 0x444231441785ce) (w 0x15a6186898c88c7 0x34e24c6c4131a51 0x6d443e4ad7861a 0x2c661758c4490fb)) (q (w 0xffa467c2e7119d 0xba407443ff85ce 0x29a61768a6881d3 0xe4a051c2eb0145) (w 0xbcc31d4317862e 0x2ae08980aa8727 0x18da31dc1111705 0x112455942ed85da)))))) (q (q (q (q (q (w 0x2c6658c81008c6f 0x21425c1c44f1565 0x16c6564bcb8bba 0x324e0c1851a988b) (w 0xae24c1c33d1305 0x176c42745d38ba6 0xb3c014822899ab 0xc0c3d786810d82)) (q (w 0xb3e333861b0c9a 0x260267ec94b1161 0xfc4a84d09807e 0x34a66c487909a23) (w 0x1a161648d9f0d09 0x1f4269cc56b0e01 0x8426b2c73f010e 0x5fc5ad421180c2))) (q (q (w 0x31467349b7936e 0x339e0d08bb296b7 0x20aa51fc175147d 0x1aa44e84d7b810e) (w 0x361e41a88131096 0x36926c4c23b0451 0x1c426cfc10701e6 0x32843c14daf8412)) (q (w 0x36e601b83989943 0x1fe26ddc4851041 0x1d664ac875905ae 0x102a4accdbb1021) (w 0xa241834dbb864e 0x19cc33a813d1646 0x2e4423e4dbd8876 0x7142a64b9188f2)))) (q (q (q (w 0x85c49b41c58a8a 0x15dc27084ef0b0a 0x36fe00b86d48a9b 0x37063ec80930f11) (w 0x10742058b9b17d2 0x106a5f4c40b18d6 0x6ec2f44d239a46 0xc0c0b885cb166e)) (q (w 0x6bc47941bb860a 0x370e15682ab005e 0x6485800111e5 0x23ba06dc34901b5) (w 0x8345dd4dc58352 0x176c6db4dc78416 0x9402a80669b93 0x1e3a6e5c1071b8e))) (q (q (w 0x373e6db8dcd8bba 0x372e6e781411b95 0x31826e8cdcd1b49 0x31346e382b7189e) (w 0x23de14f81d511ee 0x115c4d884d50f05 0x20c133878f05f6 0x24ec2f98af7014e)) (q (w 0x1ddc35286690036 0x41c10b822b048e 0x224a22bc07b04da 0x1b343be853b06b2) (w 0x1e2c13686a513a2 0x34bc47b879117aa 0x33c3c08dd11b96 0x115c15b82b90312))))) (q (q (q (q (w 0x34bc47b878b0f22 0x9b66e78dd11b96 0xd40e980551955 0x9b46e38bbb033e) (w 0x372c69788f7020e 0x6c57f41d39ba2 0x74e55381d284db 0xf4c26180a10841)) (q (w 0x23de4f884c488af 0x94605782510151 0x31524f8c1931035 0x64c4ad4af78bee) (w 0x313e02589fe95ff 0x1c7a62ac38508d1 0x346c3e84dc78226 0x5846498ad29a37))) (q (q (w 0x1dbc085878e9927 0x373e04987de9b97 0x341c4118af7174d 0x2e9e0278ca506c2) (w 0x25a2108c1c90421 0x2c842854dd1822e 0x32de14a8cb69643 0xa0c59c8c110bd1)) (q (w 0x1341c94b398502 0x24464d4c118322 0xdfc1c385369937 0x5cc0b7850c9ba7) (w 0xf7c22184289bab 0xccc6058a4c8887 0x138c3f84a4d89d6 0x2fac3ed4c0b8fe6)))) (q (q (q (w 0x375e0c988e497d7 0x2c265848b71063d 0x1b3a5b8c68d0749 0x26d466e4dd98d16) (w 0xe941c986690a6a 0x6726edc3271bb2 0x2a4c0804ddd8c66 0x3786620827c9bbf)) (q (w 0x1caa662c2951989 0x16cc3ba4de38226 0x95407945178a2e 0x1dd6062846c84ab) (w 0x26c5624de587a6 0x9fc4b2898b019e 0x9ca6f3c1ef03e6 0x2e441d882b5002a))) (q (q (w 0x319402d839b0b4e 0x30bc64c427382ca 0x379c0b28c65033e 0x326602d8165194a) (w 0xd64562827f04e5 0x21643c389270226 0x3294391885d10aa 0x7bc0f98c650312)) (w 0x13c4533805b02ca 0x32641cd85a711c6 0x4e7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(1,1805979736741134346),(16,824251651280019604),(25,1753174),(29,66498447071048940483936400),(35,1094496220117393614),(53,5801462419665033234209012604674067),(60,10183021592041931055122),(64,65289816399338940839149704),(69,117659959230487),(74,14462634693044667080722),(77,10470162465),(81,130872972157180921396854798),(85,355815158968401937),(93,37222805977165798126282607023404498976),(99,14942272563558670942235),(100,986403780672307293),(102,282277532887434866873424109578),(109,3166841946426044110890936057734487742502641690),(112,4612167954169078341664),(113,467996951341241270804879163528),(114,96722736381154319212675104),(116,1072108970797892674968132771862),(118,56826155070416369027842188),(127,10551816850933027127318),(128,10551816850933027127310),(129,10551816850933027094542),(130,10551816850382935736334),(132,10551785325185745502233),(138,11677450286),(140,10470228001),(141,16644833313),(144,123157516566561),(157,1657522581810946093),(158,14905419600110310195234),(168,2089335797133173826439968242941962),(170,1324114368627277863),(171,252569993152190516990543462439),(188,1117019716349255887),(204,19949416053143706691321866),(205,10994736874783114616842),(206,10994736881380184383498),(213,1053944579131490446),(220,414381199000584218),(221,64475265903537215234865255472750149664),(226,1058470170803470504),(229,129206173704365),(231,9298226495469085237418),(232,16913375373),(233,842269347316768798),(244,792729753094307879),(264,6530931123546838122632),(265,986402131606552718),(274,11289668611578937106450),(275,92487031332919954129707026),(276,34456821090472030252523530),(281,127001244287006),(283,8929264587446643253417),(288,61057653792546199668441134),(292,1135011021960085660),(294,8966135553749580988598),(295,1094477526070411414),(296,7969808679346279465096),(298,66497598520821549844570252),(299,1135043461982617789),(310,53199119357155449502834830),(311,1121499123901980838),(312,103367400792108542871592982),(313,66196584762712434488500368),(325,247617327407579009581060595746),(332,1121521663957368985),(340,11584825526706189451290),(341,1414163272303001642),(342,1414163272303001626),(343,1414163272302936090),(344,1414162721943142426),(357,11585118260682304167978),(358,11585118260681968443421),(359,589388002770738416113124974973249449615389),(367,9335147005211651268781),(374,2914837791066583990303),(375,10551893420373096783894),(376,10551947470165694996494),(378,516151),(379,14508844018487257410486286),(384,71946493676244855658828510660783128590),(392,14794739153262386675778),(395,14430052505),(404,1468220762757857351),(405,1468229558850879559),(423,1094502817254269129),(424,127007083249801),(425,195616893917576365164294520846),(435,12175256455500821782538),(436,12175328513094859710474),(437,12175328519691929477130),(443,1053962723422486682),(452,1013428126947156118),(453,1630361895557636173),(454,8412728721339046895761),(455,1090001416650145997),(457,463901001343385614),(459,1819518574713471015),(466,1504245711217672206),(469,113813011087375),(478,1053962164874338334),(481,14315123814493300736017),(492,12470512451469814947858),(493,12470512453668838203410),(504,112443752373284640605503538),(507,113261912653878),(509,11585073225236054728730),(511,571983612963129055019895357466),(512,76473487377726891856650397),(514,8412728729038447386839),(515,133605831155925),(517,1540279456911474758),(518,126457662455905),(520,73752592536779443454320793),(522,1117015867454570701),(523,29319845736439718850330655),(525,1585320401323098144),(526,1540279456911474710),(527,1540279456911376406),(528,1540278906820018198),(529,977399330801049742),(539,123314123386405014953541657),(540,11806956639297510801440),(541,247614909629780805311978291224),(544,1121521666105204940),(545,1094492921246458006),(546,123709622509772),(549,8670987640872774353070),(552,1026944424662892697),(554,1558296054712582170),(555,103367400738063147178860569),(556,1121521666105114777),(558,9150593986187239162008),(561,3579078225698660540441),(564,1558296054712647754),(565,12765664863547799822362),(566,1558295504352788506),(567,2213825479221526577166),(573,127008761233577),(582,1032515441575152628214060523546),(584,129207314800655),(589,8929237562002467578061),(591,1139531116678127770),(597,8301958157414907936913),(598,9335146994218279608473),(599,1139536064882999453),(600,279240771163570190),(601,73450656103665879947215002),(602,1094495120471548054),(603,14508844000472858901004302),(605,1032515439619671655611281924127),(606,12618009843415447429145),(607,792356585258758941641546137629),(608,53330340937759),(609,12618090910408166268998),(610,12765628834750780792858),(611,12765628834200420605963),(612,34760565381070958293868591),(613,67962582269071984779177599206112215050),(614,2914864804417272758289),(620,2066251526631850164238),(621,562984041503260701),(622,1134992876326101023),(626,194620672491619),(627,194621209362531),(628,194621209395299),(630,15705358563),(631,16242229475),(632,16242262243),(643,1914089222441812010),(650,1040450275608232111),(651,127008761389254),(658,247607957310063223078939590666),(662,136355079848104),(664,1053956124741918895),(671,63140865383266934065693321275441217602),(677,1058470170803388525),(678,111834013960417611940257874),(686,2515288693821595256373964144181282),(687,1139539912234213546),(688,1139539913509134509),(689,436899747295903776),(690,8929291613443661979830),(691,138554371817644),(692,247616118444883924500303011850),(693,138554371571884),(694,100616454479923),(701,517286689366230118061172669833153459150879),(705,522480784197009458),(707,127558852731055),(717,1675403390463148084),(718,10884029392041627942946),(719,1139547611231699154),(722,1139544311555875029),(723,133603213631566),(724,76473487377727443290259635),(725,9298276039463032750258),(726,113259898847265),(727,53330005327897),(728,279253966913945622),(731,5111721864411536220932986907262992),(738,86441553801713007995387935),(743,9335142492817743012045),(745,1139532214310420634),(747,3539006),(752,1751936541212688394),(753,13892903054),(754,1769950939722170378),(755,1787965338231652362),(756,14315123789751604543522),(757,2312442300355490579888528234397719),(758,1823994135250616330),(759,1842008533760098314),(760,15089887040847405711394),(761,3449143),(762,3481969),(763,3514655),(764,3547451),(765,3383358),(767,193138595101796551330933891082),(769,65288783476248604570755222),(770,3449113),(771,222849156487367541195838472202),(773,188030850195478),(775,3514653),(776,3383583),(778,26297162157928485549760526),(780,74955503988154381854113816),(781,3547423),(782,123159128260666),(783,12212194965348715659298),(784,14794739135668052885538),(785,52174511276858908223245567086349860904),(786,3187043),(787,1491007),(788,224307486441571),(789,166029410254886),(791,3186987),(794,3350827),(795,1094498419207757977),(797,3579078225697653907481),(799,3547439),(800,3186995),(801,163425616602537183590800834570),(803,4317051569788667977746),(804,3383607),(805,16624574905800796888285198),(806,3547447),(807,1040432130981044275),(808,3383611),(809,3367551376800435435113348226649338853659590690),(811,13208332681418425950255),(813,136355885244595),(817,252227420206399502),(818,1445708812874612768),(819,3547457),(820,3440702),(821,12618090910408166268950),(822,3187015),(823,2028478672963555933725056765018140),(824,3219787),(825,14942313105852063088706),(826,15052993570294320398402),(827,3318087),(829,3318091),(831,3187019),(832,10551929453568162258970),(834,73446855664506345344983054),(837,3481935),(838,3514703),(839,133055538471123),(841,62567150450249943745183770),(842,3449175),(844,3514711),(846,111829881547431942942285874),(848,1630371791766306890),(849,86441110967250403264249873),(850,3407934),(851,3514715),(852,1135035763991093344),(853,100617126535310),(856,396364600662482975),(858,3514721),(859,225331384312137681361747558431),(861,4243233078742872473638),(864,11437373169657520209951),(865,3481959),(868,31738066224962816010682402),(869,3506238),(870,3416427),(871,3473470),(874,1058448728514674830),(875,1040451374918820039),(878,9298167934925336166493),(879,309514329630169992153807454239),(881,3416435),(882,3449203),(883,542264284430116438528821035030),(888,1441184320109928477),(889,1053945129088696474),(890,113811735838895),(891,111611974221965),(893,175925887361056),(894,127005405601937),(895,4612122915973915672605),(896,8707921672962785788108),(897,32989308665882),(898,15772377295),(899,32438948806682),(900,34760417753075723381891134),(901,14698537165),(903,986406529787338927),(905,133605831188693),(909,113259361976353),(910,963849490866233359),(912,136901748514985),(919,579412764798945852448534831245),(926,101167352119471),(930,810742502202212376),(938,14430101649),(940,138550948626493),(944,1094501717473976503),(954,12765556771658043711519),(969,1121523315976560841),(973,14351864159359312584731),(982,7637771780269527187502),(983,10551929453568162258958),(985,1121523315976298665),(986,563008783870550058),(987,136355079987377),(988,111611974123661),(989,463901001410535438),(990,74962366992199753001402566),(991,123157516566545),(992,123157517303862),(994,113812742193227),(995,16980033590),(999,1094498968896454834),(1011,1288077324264357913),(1041,3506223),(1042,9187573050422951600297),(1044,6126025544605040431963892701560870),(1045,279240771163602966),(1049,9298122867041077305433),(1085,1094495120471548102),(1086,7383589410300383433029353218596896),(1087,11678122033),(1088,16644685921),(1089,16644833486),(1090,127008090284185),(1091,2629919),(1092,3383355),(1093,1044962120432017583),(1094,119856431898714),(1095,10551947470165694996502),(1096,10552654622728701878294),(1097,113813010899089),(1098,18740416455553384058142734),(1099,102816283074587),(1100,133604555841719),(1101,118761685901510),(1102,14497276111),(1103,8264979067335235330075),(1104,1094503917638443206),(1105,14497276047),(1106,109417084843002236905455690),(1107,1026940026482163865),(1108,486445937515118606),(1109,12215238719),(1110,13023680556810107043862),(1111,846849518089030855946956030024),(1112,11437373169657520111647),(1113,68723436568618),(1114,8264934064327935246476),(1115,522480785270915134),(1116,13893189647),(1117,563013732344234046),(1118,601692660903768064224295092250),(1119,9664471070),(1120,247723820579020825),(1121,123315045737123898500644930),(1122,7896134288640320413774),(1123,1695911),(1124,127008761307334),(1125,1058466873409683663),(1126,13893189703),(1127,129361814882669232803545114),(1128,127008023109834),(1129,9150625517433353994438),(1130,1094495670428688586),(1131,12214829110),(1132,128652524994657),(1133,1695946),(1134,1026937277166223559),(1135,129206509478030),(1136,13893157009),(1138,11142297321521979711530),(1139,16644178017),(1140,16644833424),(1141,3473467),(1142,101167352111254),(1143,1094478076094898346),(1144,175925618925600),(1145,262473513392659557448776220682),(1146,10469777441),(1147,3948017612972643303450),(1148,455617245100933824002987909146),(1149,108205613165563492789141574),(1150,3948017612972844769342),(1151,133605831123122),(1152,133055538454671),(1153,11142315338119512449038),(1154,15033565217),(1155,13356005718149586182223),(1156,109417084888092659004588074),(1157,282280554095039643588122443794),(1158,1441220604195176496),(1159,9298276039463032791218),(1160,14508844018487257410519054),(1161,481918149437308975),(1162,68723436544032),(1163,12987070831177367224352),(1164,1441184870067208224),(1165,34088887386144),(1166,1121523314097250473),(1167,3383643),(1168,3416379),(1169,911156513674562002119505051682),(1170,972886933268275348),(1171,4243233078743140909098),(1172,1139531116141191322),(1173,3481903),(1174,29319661111355401872654367),(1175,1094498968359354550),(1176,11437499272096421175318),(1177,199018786103370),(1178,127008761258153),(1179,1040432131183337622),(1180,2150183023526277184971203076702218),(1181,3416445),(1182,123707272953910),(1183,963869287847886934),(1184,14315123807345938333762),(1185,1135006073687965820),(1186,1139531114798792861),(1187,16309330098),(1188,279249568330498086),(1189,34088149114895),(1190,1094504467595583658),(1191,3416411),(1192,127008023109774),(1193,118211393167502),(1194,436899196801892378),(1195,1040432130981970062),(1196,9298140911124588765262),(1197,32989308600346),(1198,2914864804417272725521),(1199,1135035759427665981),(1200,127008761372847),(1201,71032804631086303169601739),(1202,68915671633582329186009230),(1203,7526992243785515253896),(1204,4612095878432226017311),(1205,1053905541636317214),(1206,1089999759597133854),(1207,8634112177563386011744),(1208,116560246309013),(1209,15034073232),(1210,66196252509633430609363084),(1211,4026916896),(1212,517946946456313882),(1213,563013732277125182),(1214,15503843470),(1215,120410080493651),(1216,14430101646),(1217,15503843503),(1218,14430101679),(1219,7969898772231695442056),(1220,13892771982),(1221,102816753819802),(1222,103371201177185291808202822),(1223,1193225992035504769351963476334033625973735442),(1224,264949393987766175309473579026),(1225,13892968618),(1226,136349642858551),(1227,1116994973847085099),(1228,1058466322848465038),(1229,129207314800782),(1230,113259362132046),(1231,109414243783225349371682914),(1232,13651108582383788974135),(1233,3481963),(1234,103915594293390),(1235,96218677321870),(1236,8670987648569691291822),(1237,12987070831177165439005),(1238,13356375013869389955087),(1239,1058466323049865370),(1240,1711436585058926652),(1241,972895730905194646),(1242,3449191),(1243,1040455770481967273),(1244,8966176091094701007063),(1245,968389380955103382),(1246,14430126247),(1247,8412710711340798935190),(1248,4612122915973915475997),(1249,118211594494102),(1250,99517681959056),(1251,1026944424662982860),(1252,118211594543254),(1253,247724369865023502),(1254,601708682971479263127449272524),(1255,1026944424931451080),(1256,3984978655114472964138),(1257,355810211233259542),(1258,119856431841359),(1259,1094477526070509718),(1260,100617260679225),(1261,1094477526070542490),(1262,409860003831472150),(1263,1026938926232289433),(1264,57128644878783260614418486),(1265,1094498968963555482),(1266,129207314800838),(1267,120410617782426),(1268,1932092074401251350),(1269,6899906540717217112215),(1270,133056142303399),(1271,111230473617524498774097967),(1272,8634004010904221769771),(1273,130307833036971),(1274,4612122917624525439038),(1275,247615514018881117783834509330),(1276,8634067138824709456076),(1277,1630371791766110250),(1278,113812741644303),(1279,247615514129579597174357114890),(1280,15033401440),(1281,96767761850508),(1282,1040449725517127830),(1283,12765709902292852490266),(1284,32039412254177977467813903),(1285,1139539913509396685),(1286,1139539913509298381),(1287,136905438937184),(1288,1099011914909311159),(1289,37782510941183409924735008),(1290,102815746965565),(1291,123314123386402266375880770),(1292,113261912268854),(1293,792727002435534894),(1294,396364600662540310),(1295,13356171447),(1296,12282306713),(1297,4612122917624927993888),(1298,113811803005070),(1299,13893042359),(1300,563013732276879420),(1301,133606435258599),(1302,15571149026),(1303,1441182120482701337),(1304,1540347076876484630),(1305,1089973376687399062),(1306,15089999657227509891106),(1307,14497276114),(1308,13892698187),(1309,91268995072049),(1310,8412701696994047139994),(1311,100617193595030),(1312,6287982784922623065658916853694479),(1313,1013430876934185105),(1314,16617114724944771795730637837180223498),(1315,279253416822489110),(1316,109413689344166),(1317,1711489367120257131),(1318,1094503917571203273),(1319,1666430276136091730),(1320,8634085116382599127127),(1321,127008761307311),(1322,68916852234211894783967389),(1323,1695819),(1324,94904624852840169098043423),(1325,1657393389530578992),(1326,12765561280205473407007),(1327,2028404386283927211470834052096027),(1328,1058466873409683661),(1329,2028466291749516073565331390717967),(1330,9298276039463033012434),(1331,127008761307319),(1332,8782530966338077492384473463119886),(1333,1526756559844163594),(1334,117570471175457090184601610),(1335,145657470096019569166547312004427082432546),(1336,1121529913046376658),(1337,12175256455500821782571),(1338,127558852665527),(1339,16241279009),(1340,34088887451680),(1341,31738066224965565326655522),(1342,114852565067372739238002739),(1343,1135020366264647741),(1344,9298253517067185127626),(1345,1135036313881903306),(1346,1058466322848276625),(1347,2028466291749552967052931537059858),(1348,108211921663782136115421222),(1349,123157516771382),(1350,309517956149306867213540851746),(1351,252563344724350999822212415498),(1352,9298217483321558556876),(1353,2351166),(1354,12765709898993713274909),(1355,544757697290793403921059741836),(1356,118211594076303),(1357,1666456664415027250),(1358,15101018170),(1359,1711436585663029340),(1360,122106119917489475364913186),(1361,824258249557745814),(1362,623996742166823858302160109778),(1363,2072606),(1364,1139544311555645621),(1365,12214599734),(1366,130305953980587),(1367,1378133375638200343),(1368,7564079388915934544008),(1369,133605361385687),(1370,8929282601847367581901),(1371,127008761258150),(1372,68722698215453),(1373,247715023680618510),(1374,127008090284182),(1375,133053592027315),(1376,1089973926376063130),(1377,93698355346359405259448351),(1378,34088618950688),(1379,8929282601297611768013),(1380,68723436552224),(1381,68726725247035),(1382,16242188402),(1383,118761684885527),(1384,8929278094399113904282),(1385,1094477526137757862),(1386,1026942225773822109),(1387,284756435391235138336973930506),(1388,1089973376687325334),(1389,12618090908207934595091),(1390,1058448728716075162),(1391,127008090284215),(1392,8929215044004330766538),(1393,1441220604195176480),(1394,1441220604195110944),(1395,8929070911221921120426),(1396,35365286531782855188946978),(1397,247605539200129040543652315146),(1398,16241279072),(1399,65288746528717261354746001),(1400,75263602025646816876478609),(1401,129758144053347),(1402,11812593815),(1403,8701369146621527943908864100089870),(1404,130306826453197),(1405,1094478076094898330),(1406,1121529911972421813),(1407,481918149437284378),(1408,133603213639863),(1409,127007486197935),(1410,11584825526706189361181),(1411,1094503917571096746),(1412,8670996655769617293516),(1413,1040451924875927757),(1414,34088887451696),(1415,15100985398),(1416,127007486197961),(1417,1058470170803519662),(1418,262473514573395310948597170186),(1419,129207314800785),(1420,529526884168622114921813002184903882940442),(1421,1058472920723677391),(1422,76473708738656327737770163),(1423,127008761372879),(1424,59485062437019639940397353020015870024),(1425,1842027226665984034),(1426,563008783467921468),(1427,282280554205729115229634494482),(1428,13893181582),(1429,14020088499303021420573),(1430,35365286459720864111280180),(1431,13893156879),(1432,1026942225639661710),(1433,15089733922307694649371),(1434,15503843473),(1435,114859759342597480827494432),(1436,64473683330875471024555292341729280034),(1437,14942272563556993196059),(1438,1026944424931295389),(1439,1441184319908610073),(1440,1058459725644292241),(1441,102816485294234),(1442,1139531114798727325),(1443,123313975794438577060413468),(1444,1058449279075868826),(1445,8966176092744169758924),(1446,481917599077490714),(1447,109413152407694),(1448,8670987648019868508330),(1449,8670987648019868377263),(1450,28723388447),(1451,136349911097375),(1452,1121529913046163637),(1453,104576031409769848825667615),(1454,86441553689108172293513230),(1455,8523422703179605336206),(1456,9187446931491174793366),(1457,8265118744350733107257),(1458,118211393175697),(1459,1094498968963571890),(1460,7969961814928823419033),(1461,1121523865061097589),(1462,118761685827751),(1463,1441220603389673501),(1464,1932087675817869326),(1465,1040432681274695830),(1466,1089990971021189270),(1467,1040450824424702118),(1468,15975362285431414972430),(1469,1612398074918617126),(1470,123159932780577),(1471,129204025663563),(1472,11031603344631304355874),(1473,1121529912576630937),(1474,11437499272096421175334),(1475,626466576730762747728709083290),(1476,9298217483321558515866),(1477,9298217483319410770074),(1478,15503999119),(1479,127008760971415),(1480,1089991520709853338),(1481,8486511180284925698087),(1482,129207784546474),(1483,623996742166819330510323900585),(1484,8486511180283784847399),(1485,12617969311018801094687),(1486,1135030261869445181),(1487,15033032734),(1488,15034073118),(1489,15369617505),(1490,123159128227894),(1491,32342123373969347006685210),(1492,1135030266030170142),(1493,13825220638),(1494,1010270902270495160034423898162),(1495,4243165518152533000218),(1496,837768498281513018),(1497,11812593834),(1498,113262180704314),(1499,12765664862997775466522),(1500,12349530255),(1501,98967590600734),(1502,100617260753049),(1503,1040445325658235025),(1504,1094503917571063974),(1505,1094503917638443174),(1506,8375664084311025746090),(1507,101716571013289),(1508,127004733890631),(1509,138555176222816),(1510,7969898751338826875028),(1511,837765749569536142),(1512,842269349196808334),(1513,85771571437596),(1514,128651249950750),(1515,123157785739322),(1516,100617059385486),(1517,102264245854266),(1518,136351522848936),(1519,113260167438364),(1520,119860592648282),(1521,833266548525547670),(1522,100617260753046),(1523,503638508409663170661393010583121042931746),(1524,103371644007166285533864018),(1525,8634112154473641828406),(1526,83572548182040),(1527,932355633449123937),(1528,127008761053359),(1529,96768768680081),(1530,792729753094504593),(1531,96218677321873),(1532,129208119345182),(1533,120410617364555),(1534,1117021358166696035),(1535,8634058125027982057643),(1536,128654740144299),(1537,990912328639144093),(1538,136355079987368),(1539,13356005718149585920047),(1540,1035883994690215951),(1541,8634112156672665083962),(1542,122406174417886809864421391),(1543,128104850071694),(1544,3800385095994014294027),(1545,1053962173465305230),(1546,927841582420713487),(1547,75263159357832243644145800),(1548,118209782366383),(1549,86440483710397902728937489),(1550,13208386729564038815782),(1551,96768767614991),(1552,1292566082363932698),(1553,9298194954321929101383),(1554,8929278100439849910302),(1555,1117019716348870822),(1556,16644177999),(1557,113812742463633),(1558,8707921672960638042284),(1559,13892968599),(1560,1135036313881641130),(1561,13355924648408021327914),(1562,15369764897),(1563,3039294),(1564,11437787517865735675935),(1565,13651113095330339184727),(1566,8412728729038313152669),(1567,124806650757288),(1568,8412557571359201657000),(1569,247606446115881703097323814922),(1570,113811266068649),(1571,7859263338288086687922),(1572,981888085410529436),(1573,3210012722241076453402),(1574,129205167063215),(1575,16617195862012035674647215643683971087),(1576,1099011914909573335),(1577,990912328102273181),(1578,1558295504352813130),(1579,1058448728514674833),(1580,127007486173270),(1581,8412557571909225906329),(1582,4280162589091381624882),(1583,8412557571909225906343),(1584,1135036313881682090),(1585,16710893598),(1586,113811198918822),(1587,1040432681274720431),(1588,1837523629186342978),(1589,1035941169831927838),(1590,309519770386672096487546535967),(1591,86441110967258649601458198),(1592,1711436585058926621),(1593,1053941280395296874),(1594,927840490828922958),(1595,8486430115490425069607),(1596,8265123242997524987979),(1597,963870386016215063),(1598,118761685925911),(1599,963872585039691799),(1600,69518842685763405895426071),(1601,1008905284121591904),(1602,1035926881885814886),(1603,122408351372412926619615298),(1604,1117019163639275559),(1605,8966144560948835467414),(1606,100949106358957323512569887),(1607,9150625516330956480680),(1608,3367548648892281095422663763606074239930875922),(1609,8966158060200966676649),(1610,199018785882147),(1611,1441184869798633497),(1613,93694961032858202682998803),(1614,828762948696719399),(1615,23878056036510077672480790),(1616,1008919572671488015),(1617,1441182120080048145),(1618,63),(1619,1062978719843836079),(1620,6420241644757493858444),(1621,9298226494914899878030),(1622,96768768680078),(1623,471007626116393116615566973361070117437462),(1624,15053106169082507141186),(1625,9298276039463032807607),(1626,76171477315281164491440278),(1627,136904701304985),(1628,18740564065534770753519638),(1629,12148154542),(1630,481939041164967978),(1631,1135036313881764015),(1632,86441553765684210439553055),(1633,113811266068646),(1634,136901479940249),(1635,1058472920723611849),(1636,1630397080600928330),(1637,123709554950237),(1638,1117019716348993711),(1639,15052948530999511834634),(1640,127007485976746),(1641,14020088509750865256508),(1642,16980574304),(1643,9150625516330419536014),(1644,1117019716348993702),(1645,128656685744225),(1646,108202661326189092844003375),(1647,117269494108169190139822114),(1648,123617277192007762168963106),(1649,2028481147634597981883036885729290),(1650,1026924631440031901),(1651,129204428857517),(1652,842269349196734606),(1653,138552290541665),(1654,136351656902713),(1655,856727655831627959765636988954),(1656,824254950418817166),(1657,7018293144695921571928420030791706),(1658,12618469225971206258775),(1659,123159127375905),(1660,9298140877039728304144),(1661,104576695519583047935803407),(1662,767549120781160885580982378511),(1663,1486237360290619402),(1664,123314123386405015691821122),(1665,3800425643785434152982),(1666,8043744286519219970071),(1667,416),(1668,14430101519),(1669,136901412487222),(1670,1468229559589126215),(1671,14315123814493300817986),(1672,127008023109647),(1673,6383294111765278867592),(1674,2535548817784198423396314847182882),(1675,2809918),(1676,623976789503702350425024282656),(1677,8043618185727237677083),(1678,8412728728487684472985),(1679,55617266144289887205113992),(1680,1117021362932006955),(1681,8276094665860160089353458796740640),(1682,35365286554300854601007156),(1683,7969822193993922060424),(1684,1134986279256711183),(1685,128658095661223),(1686,13208332681419566997542),(1687,851283145185796126),(1688,3758489632),(1689,123616354661145993307029538),(1690,75263491412736369298186390),(1691,111829881506892948957519927),(1692,76170997623369657875005612),(1693,1139531116342124698),(1694,1026919682966642856),(1695,108203104088588605979025455),(1696,86447494243346117275418638),(1697,927843781712404495),(1698,539796867865341181457382948896),(1699,133055269986453),(1700,1117012566837813275),(1701,981883686357368922),(1702,9298086840441269624910),(1703,1135035762783133774),(1704,111230473617514603169456176),(1705,114857251076358489888112700),(1706,133603213631631),(1707,9298276039463033053394),(1708,9298140900131283918875),(1709,9298212957725321977899),(1710,126450683093025),(1711,202317388120111),(1712,138548129792097),(1713,3357586677029776121870),(1714,8043600154838469697559),(1715,8634085150470546735193),(1716,133605361377423),(1717,14351864154961266008074),(1718,1139547059999432732),(1719,203417369329699),(1720,91277847339953085911261215),(1721,97019654687312215718232095),(1722,133604018970807),(1723,101708986712096),(1724,133055471337683),(1725,2287643980713756409881),(1726,8670987648569557074094),(1727,65289853522512868277403784),(1728,14351904695604249509903),(1729,517946396431958042),(1730,1558361475654434842),(1731,623992510225402357352665432106),(1732,34456821090474779031592970),(1733,846853145309220564801958363154),(1734,128657893703713),(1735,138553499172988),(1736,119857237147681),(1737,112434713423648675944947764),(1738,599233708037273748723451944998),(1739,16616952421096962606098828193041743903),(1740,1115127104774112050517557689388554705292091402),(1741,3357573164031870754841),(1742,138553498501199),(1743,8265132240304329556001),(1744,1139531115805499549),(1745,123155771940892),(1746,15033663521),(1747,1441185969646010415),(1748,13825220641),(1749,96723215973969593140379680),(1750,13356465095207786602575),(1751,9664077854),(1752,1058448728514699406),(1753,12322780866295170981919),(1754,7505090787060779112545627602010162),(1755,15033630753),(1756,8707854107422428995729),(1757,12618036865563303231567),(1758,29231147905032798423950149634646064928977179656224),(1759,1058455326389821582),(1760,1035927976699158551),(1761,52174349017582079009859655311515041832),(1762,73450877464594764998754476),(1763,981863889644036127),(1764,16979787809),(1765,16644276257),(1766,1843230),(1767,1116992768984735767),(1768,4612122917622981713951),(1769,199018786078797),(1770,1612345298024603689),(1771,91277847448039477437923375),(1772,2744382),(1773,264950301457015742814237351950),(1774,14905446625006609326090),(1775,279240771163602958),(1776,68915671624570731414995094),(1777,136349105791007),(1778,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0c0de861f06cd 0xb4c3b4438389f2 0x14e427a84e30ca6 0xb4099816f0706) (w 0x175c31f81e11292 0x8fc65286cf1346 0x17bc3438cfe8c3f 0xadc10b858507ae)) (q (w 0x4d40c48535032a 0x2b1435286e30c3e 0xc2c652891b0582 0x187e0218a688a6b) (w 0x1e9c391c78d0e52 0x175c185853510b6 0x1c8a29ac09b194a 0xf5c52747239012))) (q (q (w 0x37540c48991056e 0x1b3c36184e3124e 0x1e2242ac6a50dc6 0x8fc2eb88550c3e) (w 0x325448d82c1158a 0x1dea471c6cf1346 0x1c92471c8e31836 0x1c8c471871910aa)) (q (w 0x2b1411f80330bae 0x268c64a891b0582 0x26c29a89330d9e 0x117c05980cf0066) (w 0x14d665286cf1346 0xc3c32988550e45 0x32f40d6871d09f2 0x6240d481e10a76)))) (q (q (q (w 0x246c11f82c10576 0x18fc08a825b158a 0x1b3c4d18c950bae 0x11dc6a3803a8353) (w 0x41c482809b093a 0x2e441ac836d0352 0x208c2fb825b0a6a 0x9cc08a84f114ce)) (q (w 0x7fc1cd85a7194a 0xee6528273022a 0x44c0d4c1fd0c3d 0x215c3d287270f16) (w 0x4542eb803b100e 0xee3828ca504e6 0x1a820fec3fd0151 0x2e4436783591346))) (q (q (w 0x33c3c5896d0f22 0x9ce47a81171aba 0x14d6425896f1149 0x127426f8d7908ed) (w 0x1b3c4d185348c3f 0x33c5c883590c3e 0x2c5c2788a67194a 0xe6c2d38a77020e)) (q (w 0x126c00d89668c3f 0x9cc30f8da50232 0x299c02b8ca5020e 0xe6c2d38b1709e2) (w 0xb5c3b442738076 0x9fc50f449b90da 0x187e01d8057075e 0x7cc47886ab0229))))) (q (q (q (q (w 0x9cc2eb8ac50cce 0x9ce30f8057194a 0x70c63288f10229 0x2b140f988b5007a) (w 0x173c30f80571b4a 0x32942eb866704e6 0x100230fc39b0b4e 0x187c4a28b4513e6)) (q (w 0x169c13985cf162e 0x231c13985db0736 0x16d4137403b8076 0x216c61d882684e7) (w 0x100627d84f5106e 0x25941d7822b1491 0x1e022dac05b02ca 0x378c3c7461f9b8e))) (q (q (w 0x32940ff8ac50d57 0x67c0a182148e33 0x59463285b503de 0x177448245b580b6) (w 0x45443f8719158a 0x3294513827f0b6a 0x1c6600689888b6b 0x9ec13e81831881)) (q (w 0x14242c2471d89fe 0xa405f8c910c86 0x29a411f828908ae 0x7fc4bb88f10fce) (w 0x1ea43a6878f07a6 0x20c440588751082 0x17dc14f825b10d6 0x18fc33388230d32)))) (q (q (q (w 0x1a9437184010bae 0x1e3a22bc03b194a 0x115c321c74d021e 0x115e44c8ca5022a) (w 0xe341088143041d 0x2372391c12b00ce 0x2bbc00c84150812 0x83c0a181750042)) (q (w 0x1c8c04b80670422 0x316a108c0570036 0x199c0f9830704fe 0x8440838ca50bae) (w 0x3122204c4570b6a 0x50c20441bf837e 0x246c16081bf041e 0x41c652803b03e6))) (q (q (w 0x115c2da8211024a 0x102637b88da837f 0x10240e681c30575 0x49406981bf00c6) (w 0x15c00d803b0422 0x15c4be84570b6a 0xc6c6f040638b6a 0x315c6328bff185e)) (q (w 0x33a40b281ef19e2 0x16d401d81bf80ae 0x231c137406380c6 0x73603182950387) (w 0x23c20e1c1c300c5 0x3294108c5d70cce 0x115e2ee8db68813 0x329437bc4090229)))))) (q (q (q (q (q (w 0x70c13f81cd08ae 0xec2da81bf00c6 0x250c5098d4a80c7 0xc6c21a85d91522) (w 0x320c3a28bb1187e 0x6ac5e780330296 0x5940f781f300c6 0x2ea0dfcdb700b6)) (q (w 0xcc2db87590792 0x3b43dc83a88177 0x266417180d50176 0x287c2ec8131042e) (w 0x6fc0bd8cf104ea 0x18c0d58bcf194a 0x16c0b281ef03e6 0xa3c51240bb9b6e))) (q (q (w 0x594662805b0176 0x3b60d485d68177 0x21420d4c8c71989 0x1bda0dfc7eb122a) (w 0x329405d8a2704fe 0x2b8c443888e8177 0x26040078b608387 0x177405d809d0676)) (q (w 0x2ec0d48db68177 0x2ac45b240bb8bba 0x6c02b833b13be 0x347a0d4c107186a) (w 0xcc422d41cd851a 0x84577801900fa 0x734689814b02be 0x6c0d48da5186a)))) (q (q (q (w 0x2ec083890500ae 0x100c0fe4021812e 0xcc4011835682bf 0x6a604e89c88047) (w 0x1f3a010c0211b6d 0x42c3b341cd8462 0xe3403341fd8f0e 0x41c198c0570036)) (q (w 0x7f404d81191b4a 0x36942ee8b5683fb 0x7f60fe875c88af 0x116e56485711595) (w 0x16d62ee8bd30ec5 0x17743b180bb17bd 0x1bde059895a8b6f 0x2d22391c5dd1b45))) (q (q (w 0x1d72124cadd0492 0x1d161dd8bd30eaa 0x16d23b4c5dd0ec6 0x16d6391875d11c2) (w 0xa0c2058a351a01 0x2b1448d83c10d32 0x1d4c3b28da50d96 0x1dc42ee87630eb6)) (q (w 0xf2c2db87570bb2 0x28ec19087690ebe 0x32942da8011002e 0x2cc62587508817) (w 0x1d5c65285d90dba 0x102c2ee8da50b6e 0x2b146708d008817 0x5c51d85631236))))) (q (q (q (q (w 0x1d7c02b83af0816 0x2f4c1e087450eba 0x1d4c3b28da50776 0x1dc42ee87630eb6) (w 0x16dc3ab8ca50bb2 0x7cc0ff8a1a8817 0x16de2ee8da48b6b 0x28da36ec1411389)) (q (w 0x4c5c747239aae 0x2e340b48cd68e8b 0x14640c18c268ea3 0x102e205876e8307) (w 0x6161aa81850a59 0x19341838cfd0f5d 0xeba1aac6670c36 0x73c2a3475398b2))) (q (q (w 0x1f543e5898e839f 0x8ec09a806f04be 0x256c381882b040a 0xb241738ac914f2) (w 0x1d6e6558398840b 0x1af42cb84e5116d 0xd8c1b085ed13ee 0x4e461987a48ebf)) (q (w 0x23dc4094765826a 0x1bbc6c947699096 0x22cc59185790f0f 0x268c2a882cb0a72) (w 0x28a42eb85f911d6 0x1e1a3dcc2e70592 0x99a3c3c2e71646 0x864571870301ee)))) (q (q (q (w 0x175c32686670502 0x1252413c2c905ce 0xfec1e282cd018a 0x1e1c35786750442) (w 0xb9c2eb85f91646 0x209c56583850592 0x15e46928574859b 0xb2c29c88b30f72)) (q (w 0x17e447589a30bea 0xb2451483f90bae 0x1544565838505ce 0xb2c1a58a6e8597) (w 0x24342ba8283070a 0x175c33388eb0bea 0xb9c1648a2907f2 0x1e3a165c5511596))) (q (q (w 0x202c3d482cb059a 0xb2451483f910be 0x21c42a88acb05ce 0x209c3c742cd8fee) (w 0x23f2166c7f7059a 0x12566528489079a 0x13322bccb3f14bd 0x1ca43c68ca50226)) (q (w 0x33440b48c57103a 0xaec05984ef034a 0x21c17744cd834a 0x1f7405d881c8f73) (w 0x1f0c0ff85af0776 0x285a3a5c8750e96 0xecc21b85630902 0x7e41448ac4904f))))))) (q (q (q (q (q (q (w 0x21d43a58a0e90ab 0x33c39780f28e97 0x3ac05840f3824a 0x158c013842f00c2) (w 0x266c079847f15aa 0x2d42f040b1824a 0x2d614185e91632 0x2d43ee87550075)) (q (w 0x2174058876d05a6 0x1b2c2fb884d0e96 0x25dc11f82c104fe 0x2074024803f0422) (w 0x32942eb8a69009e 0x2b3453b81ff1012 0xee3e1885b0f4e 0x1e6c4158d6b1699))) (q (q (w 0x21bc6ca816f0bd2 0xec3fa82c51336 0xfc1088977047e 0x29a4027881d0092) (w 0x7fc4048ca50bae 0x1f0c42d87a714ee 0x1c42f08d0e8077 0xd6452e846d0902)) (q (w 0x1fd44ee80c5075a 0x21341e086cb0d4e 0x13c40e8049007e 0x202465285d714d2) (w 0x1e9c5668a7703fe 0x20a2058c7c310b6 0x2d6319813d02de 0x3ce415807108d9)))) (q (q (q (w 0xd6405a8b3b0bda 0x1b2c353852f075a 0x20ba05ac6cf1256 0x20ac041808f16ea) (w 0x20fc53b8ca5017e 0x15d429984548e5f 0x5cc24380b903be 0x21bc09e82d902de)) (q (w 0x1b2c353884d016a 0x8fc367892b0bea 0x12401f821112ee 0x175c534804f103a) (w 0x29dc0ff8809194a 0x1f0c42d87a7159a 0x2c6058829f0cb2 0xc7c2b1842f0045))) (q (q (w 0x19d401b83eb0902 0x4941e2851f1952 0xb4c0de876d0aea 0x217442d8809035a) (w 0x1b3c2fa89770e96 0x1f0c42681ff0782 0x8e5668a77194a 0x34046de83f5153d)) (q (w 0x374424288290692 0x4f4058816f122e 0x24ac36586b50046 0x1974352893b0d9e) (w 0x8fc42685fb0782 0x17bc41f821112ee 0x1cbc60686330092 0xfc027881d0076))))) (q (q (q (q (w 0x202465285d714d2 0x216c5668a7703fe 0x3ca011c7a70f86 0xee36586a7017e) (w 0x216c40487a701d9 0x1ca453b87c3194a 0xd6450340238046 0x8e011878c8163)) (q (w 0x270453c860f01b5 0x99a05ac4930d96 0x1934043882b0546 0x3436a40ed8bae) (w 0xa5c12c40f38026 0x176c4b941bd80f6 0x99e14a827684b3 0xb4e1ea808f195d))) (q (q (w 0x29e216cc247126d 0x2c8c51a8a290486 0x39457187f487ab 0x14ce53b8023194a) (w 0x154443784cd197d 0x216c40483c10a7e 0x246c16086f90046 0x197443b8ae50fea)) (q (w 0xd2453b8ca50bf6 0x332443744cd89a2 0x33c1ac8b490576 0x20fc23f85c318a6) (w 0x1fd42668a230ac6 0x21dc16b8ae50eda 0x268c2fd865d0046 0x329448d82c10d9e)))) (q (q (q (w 0x176443a44cd94ee 0x1ca2266c4cd09a3 0xeec1e4881d1856 0x1e1c3fa46598046) (w 0x14cc65f87dd0502 0x14ec434886f02ce 0x5344f681890a1e 0xeb40f781ed06b2)) (q (w 0x2074394832100b2 0xf242b885730cb2 0x7cc26888770776 0x8c42d87a7099a) (w 0x17ec32e8669136a 0x8e65286cf1346 0xdcc19d805b0761 0x13462d987b6899b))) (q (q (w 0x5d60bf81750a35 0x2f12011c02315d9 0xa8c2d84533838e 0x362a2b9c82b14f2) (w 0x14cc15b46598d22 0x14ce0b381eb18ce 0xaea394c5f71045 0xd640c484791496)) (q (w 0x1cbe2a886a10a72 0x1b0c60e856f1291 0x44c564474b8d9e 0xfa451b476d8412) (w 0x1e36271890687d3 0x1d323d3cdad1999 0x2f0401147b78bba 0x256c17e89488f87)))))) (q (q (q (q (q (w 0x1204241894085fb 0x2e140eb82aa8907 0x11044e641d78442 0x8a3eec4a50942) (w 0x12ec01147f596ce 0x1c5402287cc8977 0x1cac022881e9013 0x20be04387b6903b)) (q (w 0x8a3e2c3210f89 0x149415545938b26 0x13842be8592907f 0xd3c4e7484d8796) (w 0x43c53c434f808e 0x1e3c160874d19da 0x12c242dc7df05ea 0x21762eb864d1482))) (q (q (w 0x220a434c1f303d5 0x20c443480170712 0x7cc42e80830126 0x1e3c16089931236) (w 0x85c42d87df05ea 0xbd64ed82bb057e 0xb743958bf717b9 0x2d0c17a8b570226)) (q (w 0x30a217ac78f0576 0x207c55f8bd900aa 0xbd615d82f51326 0x14dc47e85bd116d) (w 0xd8465286cf1346 0xbd617a82be8b7b 0xefc40f4831834a 0x21762ed887890b7)))) (q (q (q (w 0x16c42d80550e55 0x21a66d78d3090b7 0x1c0c0dc86f914f9 0x16dc6e5486f8bf6) (w 0x21d60278dde8b6f 0x2a5a43bc0890155 0x1c320e4c1c9038e 0x1cc2386c711021e)) (q (w 0x47e386811f0226 0x4d409b81330c95 0x31416482ac8c97 0x30c1b1846c8e1b) (w 0xb4e05f82d286c7 0x5c411082811b85 0x8840ee8a4690ff 0x8a443c2f31b06))) (q (q (w 0xeec6504899929a 0xf8e1f18022914b 0x8a116c22d0045 0x168c011422f845e) (w 0x163e2c780228b47 0x8a2c6c58d0045 0x13ac01145918b22 0x13c62bb84f089d7)) (q (w 0x8d22c5c58b0045 0xf7c01142358aee 0xf861f0802287bf 0x8a1f3c57707cd) (w 0x8c401145898b12 0x16862d080228463 0x8a277c57709dd 0x299401148c793c6))))) (q (q (q (q (w 0x23864eb802291bb 0x8a471caa50045 0x228401145a58b4a 0x12b625680229143) (w 0x8a389c7130045 0x21ec01148f591fe 0x23de2bb8ae090f7 0x2b1a47ecb010045)) (q (w 0x1ef401148ff8aee 0x101e20380228f7b 0x2b62126c24d0045 0x2a0401149338aee) (w 0x25965ac8022929b 0x8a4b3cb4b0045 0x16ac011490f921e 0x25b651580228b57))) (q (q (w 0x8a4c4cab30045 0x2844011499998a2 0x23be4778022938b 0x8a4e6cad30045) (w 0x2bf401149d7972e 0x24be497802293bf 0x8a45ec8bd0045 0x322c01144b5896a)) (q (w 0x27b6554802293c7 0x8a3e7c7cf0045 0x32d401149f7960e 0x26e64dc8022941f) (w 0xe3a508c5771569 0x15dc480438f8aee 0x284e2bb8b749203 0x8da50bccb30045)))) (q (q (q (w 0x11c01142378aee 0x1d863b08022808f 0x8a46ac8d50045 0xb7c01144b38966) (w 0x276e4ed802285bf 0x2b9a50dc57715a1 0x167c0114a1f8aee 0x16a62bb85a88b3f)) (q (w 0x8a512cbc30045 0x15dc6774a2b95f6 0x15962bb85649483 0x8a2d3c5a70045) (w 0x15dc6da4825904a 0x12362468022948f 0x173a127c24f0045 0x15dc56045cf8aee))) (q (q (w 0x1a3e2bb868e9493 0x3092525cb830045 0x35540114a4f8aee 0x251e4a3802294bb) (w 0x8a52fcd750045 0x15dc5c84a6594e2 0x29c6649802294df 0x8a53bcdc50045)) (q (w 0x293401146858d0a 0x10062bb8400949b 0x8a519c5771465 0x110c01146378c6e) (w 0x1c8e39180228887 0x8a0e6c1cd0045 0x15dc1f44a7d9ad2 0x15de3ee802287d3)))))))) (q (q (q (q (q (q (q (w 0xc12011c34f0045 0x17a416282a9035e 0x199c141828104be 0xf8c1bb42a98bf2) (w 0x1f766768ac4869f 0x141e36784e30a0d 0x2a0665288191036 0x2a7e3ed89d10f99)) (q (w 0x1fcc3f88d3f0f91 0xa2e1e2828a954b 0x16c2375c6eb07e1 0x8845a64aa98442) (w 0x2ad623f85629567 0x1172086c10d0eed 0xff447b445d8626 0x4344e048f788ea))) (q (q (w 0x1f843ab842f0fa6 0x1f7c31387c70bba 0x2afe68b866a821b 0x3c403f824b0571) (w 0x2b061fe810d019e 0x2b1e0198c7b0dcd 0x3bc3ef83910881 0xff456082db00fe)) (q (w 0x33c3eb8c531806 0x4445638ab5021a 0x2c3c3e9842f0e6a 0x3be08680cf0c4e) (w 0x3be077844f0fbd 0x300c1c8c3fd07cd 0x1f4c217856308fe 0x45c0868627161e)))) (q (q (q (w 0x3be0778b0f0fa6 0x40455ac02d176d 0xd0c24185e10186 0x17dc55f808f0ac6) (w 0x263408b86cb0d4e 0x1f5401986cb0d32 0x1f4c21787cb0f2a 0x2b063e88777161e)) (q (w 0x2b1e58781170fa5 0x3d402b80a500c1 0xf243e68715006e 0x158c23f89e10776) (w 0x1f5c56088a7158e 0x2c3c3e9810d085e 0x15e3e887770c4e 0x1cd408887c71a31))) (q (q (w 0x10bc07787d100ae 0x1ddc3138b0f0fa6 0x2965878a8a80af 0x3472077cb0f0241) (w 0x3d60138b3d006e 0x3bc3f082c914f1 0xdc446a41118f92 0x27861b88c528243)) (q (w 0x267a560c4eb197d 0x1543a8816909c2 0x158c1e2853e933f 0x3452563c5fb0df2) (w 0x2b1c566c34b02e6 0x246c56283c10aea 0x1602563c5fb0db2 0xfc3dd4ad184ba))))) (q (q (q (q (w 0x2b6602187ba95a7 0x2dda570c15504c9 0x221c55d434d869a 0x1f5c22087de910f) (w 0x2b9e4c483e313ce 0xf8c22385db11b9 0x167c3ef4407880e 0x22b44d5459f87c6)) (q (w 0x1ddc2cf87e1194a 0x300c23b87570166 0xf8c216808301de 0x21ec20387d3085e) (w 0x11044c4459f849a 0x21ee3eb83e313ce 0x2c404812d00c1 0x20c01f842d1392))) (q (q (w 0x1ddc07780ff0202 0x106c3598611194a 0xe544c48a4b085e 0x21ec05980cf0972) (w 0x9341f180ef11ba 0x4b6389847f099e 0x20c1cacca501fd 0x128c35c89bf0c36)) (q (w 0x101c3e9812d0836 0x3bc3bb8989085e 0x2cc23f87d707c6 0x101c5d2412d95ce) (w 0x4b42cf89890676 0x24f407784be825b 0x3bc07f86110cba 0xeec3e98447194a)))) (q (q (q (w 0xcfc21680830132 0xdb41b887cd09da 0x11dc05988d5025a 0x1ddc60187571312) (w 0x25f44fc440787c6 0xdcc50c44b989d6 0x235409684b909da 0x271c3e983e314fa)) (q (w 0x101e4c487d7080e 0x1f3427689b91515 0x1f5c21689c9067e 0x1dda096c12d07c6) (w 0x101c3e482e71056 0x2cc096808301de 0x2a2a096c3e308ee 0x1f343eb812d080a))) (q (q (w 0x1f5c53e8b30880f 0x4b64c48407025a 0xf24203cb350e29 0x12fe58784b98fa6) (w 0x141c29b819706cd 0x1f2425f87d917d6 0x43418f83fd1806 0x2c243ed855108be)) (q (w 0x1a94366847f0fae 0x123c1e289410cfe 0x10bc0778563070a 0x2c3c3e9839b194a) (w 0x14da1b3c7cb0faa 0x1f645f5850714e6 0x19fc2a887db194a 0x1f541a087931282)))))) (q (q (q (q (q (w 0x13c43ed87cd0f96 0xe143e68b0906ce 0x123c3eb86a50d9a 0x1f4c51187d10ac6) (w 0xeec077842f161e 0xd9e6858b0f0fa6 0x12fe1e783f9116d 0x1f7a2cfc3d3115d)) (q (w 0x28621b3cca506ce 0x288c3e883670e16 0x1f4c21780ef11ae 0x351233fc8ab161e) (w 0x1f8450c889306da 0x10bc22e81310bb2 0xd9c58787d301de 0x1efa098c6270cfe))) (q (q (w 0x4c40928715161e 0x19d202bc057021a 0x123c1e381011666 0xeb43f08715007e) (w 0x1f341b685cf1126 0x1f2c3ca87d50776 0x1f243bb867f06fa 0x17dc2b1836700ae)) (q (w 0x10bc31380ef0d96 0x2eda086cb0f0fa6 0xd0c04789411b02 0x2afc6b18481018a) (w 0x253c08687d1131a 0x158c33486a50d2a 0x1e543ea842f0066 0x2c3c3e980ef0f96)))) (q (q (q (w 0x1ddc313836706fa 0x1f6a086c0570f92 0x11b446f857d197a 0xac01687cd0562) (w 0x253c49080c50096 0x3bc6b1803f0d4a 0x209c1e185fe8263 0x21409885ef0bc2)) (q (w 0x158c6b189dd0902 0x3bc3e587950faa 0xd9c58787d3085e 0x1ddc313867f03aa) (w 0x113c39a80570f92 0x2943e64057821a 0x19fc1b3870f010b 0x1f7c02b87d1021a))) (q (q (w 0x3c4125823480af 0x32946c340a58572 0x4c61628be6821b 0x204a158cbc90b09) (w 0x20c0514367918a 0xf0e4f486ca8147 0x25e45d785c10b05 0x141a1e3c22107a6)) (q (w 0x7fc472445d8aa2 0x17062ee88608afb 0x300a2e7c1b50339 0x127426f4627893a) (w 0x1a965488ba28cff 0x2182387c5d910c9 0x170461a47138bb2 0x202604e8a128f7f))))) (q (q (q (q (w 0x1e8427983d51961 0x17044238ca51006 0x1a9442c4827840e 0x2b942428839104e) (w 0x211c18d84fd08b6 0x1c4c4a187ef0b82 0x30d40a481470286 0x17043f788890cba)) (q (w 0x15d40b98a348637 0x209c461891b158a 0xf1440187a109e6 0x154465285fb0db2) (w 0x36f2352c5c1108e 0x2cdc16a83f50782 0x1a94592897b0ac6 0x200c3d084f3078a))) (q (q (w 0x170442387bf0826 0x21642fd86f90cba 0xc6c28084fd194e 0x205a352c70f194a) (w 0x158c1dd842f113a 0x1efc2e08847194a 0x5240a18bdc8e1f 0x15d2352c6a5028e)) (q (w 0x1e8427985c3159a 0x7fc2e088471006 0x1b643df821112ee 0x329435281150bf6) (w 0x175443242118e1e 0xb04387847f0422 0x1efc352811512ee 0x84665285010a06)))) (q (q (q (w 0x29e448d82430515 0x329440187a109e6 0x51c0a18943091e 0x1c4c2e088470292) (w 0x329c42c8a290f7e 0xc6c652850109fa 0x51c0a187131286 0x30d44bb45018292)) (q (w 0x17046528501022a 0x1f5c17c8ac28a03 0xf9c4e28ac7128e 0x170c3df8bbb1806) (w 0x1d9c2eb864d0a02 0x250c24284931072 0x140c27e847f0e26 0x200c3d084f3063a))) (q (q (w 0xc6c2e08847194a 0x5240a38211127e 0xa2c6bb431b8286 0x2f742188b370b72) (w 0x158c32e86f9085e 0x13fc27985030bf6 0x211c65288030f42 0x51c108893f0b82)) (q (w 0x50e18d81430292 0x30d40a1871310c9 0x80456c41438b82 0x5261c4882e828f) (w 0x8066528b2f0961 0x229a108c143063d 0x50c469431b8286 0xc7e0a18450863b))))))) (q (q (q (q (q (q (w 0x52a228c14311c5 0x50c220414b8286 0x13ce0a18ad48883 0x1ef222cc14308b1) (w 0x50c25744fd8286 0x13fe0a18966895f 0x317a280c1431881 0x50c4f145038286)) (q (w 0x1a960a189b88b83 0x2e1a387c1431479 0x50c4b147138286 0x12ce0a184b28ecf) (w 0x30f23d0c143139d 0x50c59e47bd8286 0xa660a182988f7f 0x33923ebc14314a9))) (q (q (w 0x50c1c647ef8286 0x200e0a18d3c871b 0xcc240bc14316bd 0x50c01143318286) (w 0x15de0a185768047 0x101207ac14301e9 0x29ac1ed41438286 0x340c1e183ed00ea)) (q (w 0x12c44158029064e 0xbec61c82b887b7 0xfe457444058582 0x28a45928a791236) (w 0x20e666384f2904f 0x2412423cdaf1231 0x140c137485983a6 0x2b12281c145051e)))) (q (q (q (w 0x29f44a8486184c2 0x1ff4049860a90cb 0x21ee220889c8c17 0x229e186830f1341) (w 0x1dd2455cdd91b65 0x22aa3bac30d0616 0x1c8a455c30b0612 0x17143ff48ad87c6)) (q (w 0xfc36a899b0fc6 0xc3618683090c2a 0x45c30ac5dd1001 0xbcc2fd48af8ef6) (w 0x1ce46db8a2e918b 0x182c44e844f088e 0x19a445586950ff6 0xbcc3bd88c50cba))) (q (q (w 0x24e2179c80b0f62 0x30dc45347398362 0x229e223889c8f63 0xbca455c4eb163d) (w 0x1a8440348c5930a 0x1764457880d061a 0x1dec179830f0616 0x268c288880b029a)) (q (w 0x1a6c34b861b0d86 0x23143fe877b0c16 0xc26402830f0612 0x202a173c2e70f61) (w 0xc363fd83bb0c2a 0x26dc0a543098612 0x2b040d289ed0ac2 0x33443fd461589d6))))) (q (q (q (q (w 0x1a5e2ed88010776 0x334234dc2e90d95 0x62466847b1834a 0xc2c3d88807197a) (w 0xbcc18482e9061e 0x1ec417387e28f63 0x1ec62ee880a85cf 0x1dea173c2e70619)) (q (w 0x182c3bd430d8eea 0x1a6418687ff049a 0x1f8c275869b0d4e 0xbcc18482e70c2a) (w 0x1a5c40642e784b6 0x1b3c0c489a30d42 0xc241738807197a 0xba4179830f0616))) (q (q (w 0x1f2c05d880a85cf 0x20041dd87fb05ce 0x13ac66642e78f62 0xbce1638b0485d3) (w 0x2342184cb110e1d 0x1c840a5430b8ece 0xf94228430d8a06 0x145c27e8b6d062a)) (q (w 0x176c3e184eb0bba 0x4fc00b8c26861f 0x2264305c4eb0ad6 0x1774275830f172a) (w 0x1b5c22846978bb6 0x11462ed830f0bba 0x114418c833d0e01 0x2532187c30f09d6)))) (q (q (q (w 0xc3c2a085db0632 0x402187c4510d2e 0x83a228c04b0186 0x2c322a0ca03038e) (w 0x29740348ced03e6 0x32a40678901000a 0x15040a0813f05c6 0xdc17581d50582)) (q (w 0xb8e2ed8129088e 0xb8c54b8cbb1405 0xdc18c81d50252 0x1d046bd87828253) (w 0xc66146814a85c7 0x60402f811f14f1 0x52c13f829102f6 0xb6c16e8a5d11fa))) (q (q (w 0x23bc16080df01ce 0x1f9c407405f994a 0x82c5fa40df8e76 0x8240898ac481cf) (w 0xc144f58a148303 0x9fc32e827504f6 0x7cc08088950c22 0x69436a81eb007e)) (q (w 0x302463b444782ce 0x2f445a1814a8a83 0x3fa34bc1a51b62 0x15a420e469b9842) (w 0x22c40148d888ad3 0x193434087af04d6 0x107a36bc2e70c36 0x34643e9441f8742)))))) (q (q (q (q (q (w 0xa2e173828a8e03 0xc8419c86b10065 0x22842d984fc8ecf 0x13f655e833f149a) (w 0xcfc28b858b0859 0x1f545344517957a 0x13c0f1813310c2 0x1b3c49585d713a6)) (q (w 0x7fc3c7877585ce 0x1342f0477b903e 0x13ac695404d85ce 0x1ec604b81cd11c2) (w 0x175c56281db0dad 0xbae04982eb0962 0x3fe1738b3b01fd 0x10cc01480bf151d))) (q (q (w 0x2afc258882b0786 0x2f923e5c2e707a6 0x34b43d147e38462 0x2a4a3f3c1330272) (w 0xb9c52247fb994a 0xfc05986968ffb 0x1f0a3ffc7af0d02 0x4e27e8013067e)) (q (w 0x27d2400c3ed08d1 0x113c0bc4805994a 0x68c50f4807913a 0x5c4311480b85ba) (w 0x199c2fc89190606 0xe8450e4623994a 0x17b41cb43a1994a 0xb9c04986c104d6)))) (q (q (q (w 0x338c1d04397994a 0x329441584b10182 0x32942fd43a185ce 0x158e65285628bf7) (w 0x2a6a406cca5175d 0x3d403248a18796 0x78a032c38d00ce 0x32940f04067994a)) (q (w 0x77e65281de81eb 0xc1a0f0cca503c9 0x329418241e3994a 0x40e652810283cb) (w 0x412080cca50201 0x32941344105994a 0xc0e652830284d3 0x9aa132cca504c9))) (q (q (w 0x3294258426b994a 0xc1e65284da860b 0x288a1c6c2e71321 0x32942d844b1994a) (w 0x16c665286b689b7 0x19a22ebcca50bad 0x32943654669994a 0x1b2e65286ce8d6f)) (q (w 0xa2f3c2e70bcd 0xb9c2f6400385ce 0x17be17385ee8bdb 0x132e65282e70995) (w 0x19ca188c2e70621 0xb9c4a0467385ce 0x19d617386748d9f 0x17922f0c2e70bc1))))) (q (q (q (q (w 0x329441545e585ce 0x1a8e65286a29057 0x2cb229fc2e70a7d 0xb9c33748af85ce) (w 0x23161738a8c8cdf 0x452384cca50e11 0xb9c59d4115994a 0x235e6528b3691a7)) (q (w 0x2d72471c2e71665 0xb9c0cc4919994a 0x54617381508333 0x22da35dcca50d75) (w 0x329441448b7994a 0x24e61738c869053 0x324245dcca51175 0xd4a49fcca505ce))) (q (q (w 0x329445e4353994a 0x230e17388c2917b 0x303248dcca51235 0xb9c536494185ce) (w 0x14961738524928f 0x249a3cdc2e70f35 0x32944a44927994a 0x181e17386069293)) (q (w 0x252a37fcca50dfd 0x32944aa494b994a 0x8a6173822892ab 0x118a4aecca512b9) (w 0xb9c0634463994a 0x258e652897a818f 0x36aa4b3cca51381 0x32940dc497b994a)))) (q (q (q (w 0x26461738a688373 0x10e2329cca50ca5 0xb9c21b4439994a 0xc061738300886f) (w 0x263a035cca500d5 0xb9c6cc498f85ce 0x329468149a1994a 0xb9c6528d969357)) (q (w 0x10ee173843a936f 0x28a24dccca518d9 0xb9c68049bf994a 0x27161738c689383) (w 0x27424e3cca51979 0x329407249c9994a 0x1b9e65286e681cb 0x1b7a4e7cca51439))) (q (q (w 0xb9c2ff46df994a 0xb9c65282ce8bff 0x23e665288f8859f 0x29e22c1cca50b05) (w 0xb9c06d49d1994a 0x278e6528c9a81b7 0x348a4f3cca51ac5 0x329457b49e985ce)) (q (w 0x6ee65281ba93d7 0x21524facca51671 0x32943b44855994a 0x27e66528dda8ed3) (w 0x306a165c2e70595 0x32942da4a15994a 0x15e617385788b6b 0x1d7e1738ca50ebd))))))))) (q (q (q (q (q (q (q (q (w 0x2d61738ca50169 0x28ea1aacca506a9 0x32940764a1d994a 0xee652803a81db) (w 0xbf2437cca510dd 0x32943a542fd994a 0x21d665288748e97 0xf52154cca50551)) (q (w 0xb9c68a43d5994a 0x20fe173883e9447 0x15ca241c2e70905 0x32941694573994a) (w 0x28a66528da685a7 0x11723eecca50fb9 0x32941e1445d994a 0x28ee6528aa88787))) (q (q (w 0x31ba51ecca5157d 0x32945924a45994a 0x141e6528506949b 0x2b8252acca5153d) (w 0x32941e34a69994a 0x4466528110878f 0xf6a25fcca5097d 0x209a173c2e7194a)) (q (w 0x329443043db994a 0x11466528450904f 0x32e2171cca505c5 0x32940c04861994a) (w 0x225665288948303 0x1a6a223cca5088d 0x329436b469b994a 0x1c0665287008daf)))) (q (q (q (w 0x1dea3bacca50ee9 0x329462e477b994a 0x3fe65280fe94d7 0x276a3e5cca50f95) (w 0x1844080405f80be 0x29ce04189d294db 0x29e654a894f1a0d 0x2a2e23b81431311)) (q (w 0x452546c6a509d9 0x225c4e84a8f930a 0x7260a281c8912f 0x3d2405c1451015) (w 0x404548c1e5054a 0x175c2fb86670c7e 0xf2c1e14a939046 0x246c104872a952b))) (q (q (w 0x2a5e34c86b68413 0x11da54dc7af0f81 0x17843674a9f87c6 0x2ac600d8ab09553) (w 0x66255ec7bf09bd 0xd846198537036a 0x2b060d58114957f 0x2b0e60e86c30d95)) (q (w 0x29cc12780b310e9 0x175a539c7f90b4e 0x1d843d84ac59322 0x7042768a2b019e) (w 0xa442d589430346 0x17c47e8295051a 0x8c408785b70e9e 0xa7c53981148383))))) (q (q (q (q (w 0x218404187e2851b 0xadc4ed82c10166 0xa3c1498943033e 0x8c447e827f10f2) (w 0x1e42146c791051a 0x2c9a0e0c28d0382 0x1d860b8828d835e 0x21a416481810e2d)) (q (w 0x17ec32e83031a82 0x1c423d8c6b70bee 0xefc39687170e1a 0x1f8e683892113aa) (w 0x72c296831306e9 0x146c51f871d0bba 0x69452e81eb09de 0x34008816516a6))) (q (q (w 0x1f8c38d431380b6 0x176c13f82170f62 0x5941898bb904fa 0x16c02a800d007e) (w 0x1c5c63f80aa8627 0x21dc3a740ab8fca 0x2ac45988210e5a 0xcc14e8bc70312)) (q (w 0x7cc69840ab84fe 0x21a214ec1a103d6 0xa740a58a210156 0x2ae10b827f02ca) (w 0xdc414ec31f09bd 0x52c0d081eb0396 0x47c04d8a21093a 0x176c11680ab020e)))) (q (q (q (w 0x29f42ee8bb904fa 0x16c02a800d02ca 0x340b289330626 0x2cc22388688157) (w 0x26c65f82bb09de 0x52c3eb85db038e 0x1b7452e827f178e 0x6940f580550626)) (q (w 0x2ae5dc81650156 0x7bc13d817b0295 0x9ec0b28bcf17c6 0x72e0b280ab0daa) (w 0x1eac1ca82890af1 0xb143c8874f10c6 0x246c6988a9d1592 0x17ec2eb865d0c36))) (q (q (w 0x25c04181ef03e6 0x59405586d50396 0x24342b688b28513 0x197408787370e9e) (w 0xa242ee878f0bf6 0x7bc0f981f10312 0x2ac36a81cb012e 0xcc2055c5db02ca)) (q (w 0x138447d41cb8256 0xbc1564289941e 0x97c41543138556 0x17842f444478e06) (w 0x15e6275892e8adb 0x1e4238dc1170ef1 0xbec155471d822e 0x175c2f985f91262)))))) (q (q (q (q (q (w 0x360a396c2210cd2 0x11fc40647b18166 0x1d2e3a585068fc7 0x2d616b80b51235) (w 0x1ada43bc3b31381 0x2dca47dc32716e2 0xac2ff42d985b2 0x246c30780da925f)) (q (w 0x36e5aa85630982 0x402307c02d0bfd 0x209c4a58261112e 0x1ae244bc6b70bee) (w 0x222c08a46b99322 0x252e2f084829117 0x114444785e50129 0x27561058904812b))) (q (q (w 0x283e04c801b04a1 0x164251fc64d04d5 0x452123c253048e 0x13ec2f442539306) (w 0x62c0c885810bc2 0x4f24c1c1350442 0x28fc2eb4a739282 0x179433c4a3f9726)) (q (w 0x2046bf84288cf3 0x113404c8bcc8103 0xcce1998210958f 0x482566c9390279) (w 0x2de42eb412189e6 0x2b0256ac84b0fd6 0x1114352811f0252 0x26f453e89890892)))) (q (q (q (w 0xf8c2db8c03153e 0x2414558831a8d4b 0x41c46a86a51b6e 0x36da352ca7d1312) (w 0x1a943de84f3089a 0x13ca226c5b71312 0x1a966db8da5062e 0x46419a80990711)) (q (w 0x1a96352849d0f42 0x45403f812912e9 0x18403480551976 0x47c2228037087e) (w 0x1a9426f84490232 0x95425547a1820e 0x360c3fb4255806e 0x33c003893301de))) (q (q (w 0x7c40c482550166 0x280c0e4820f0296 0x1e8400e8009000a 0x111408c811f006e) (w 0x177426f8449087e 0x1e352844d020e 0x36dc226c44f0235 0xcd44c346a5800e)) (q (w 0xdc01a82110296 0x1e864518060806b 0x2a4057807d006a 0x26400d86a5141e) (w 0x1c6db8da5120a 0x6c3d04007820e 0xc5c3df46a5820e 0x41c352890509be))))) (q (q (q (q (w 0x1efc00f87a0862f 0xc5c6db811f09be 0xfa40114317820e 0xcd400f8357113a) (w 0x47c26f84a90f7e 0x7e00381071b6e 0x137c3df80eb158d 0x2a403e80348047)) (q (w 0x241400d8a0f015e 0xc5c00f80990046 0x6c040401f820e 0x7c08c809b0132) (w 0x3574424401f820e 0x7c224844c8047 0x1f638d87ea806b 0x32ec094807f0955))) (q (q (w 0x1840348055022a 0x47c01b87bd087e 0x41c6db801f088a 0x1d6a030c0350232) (w 0x95406a86d506f6 0x280c0e4820f0296 0x18400e8009000a 0x11143de80370eaa)) (q (w 0x46408f85db087e 0x1c00f80351b6e 0x5ec4014007820e 0x214200ec1ef03e2) (w 0x270c108401f8e3a 0xde1668878806b 0x1864bc82fb1475 0x452034c3df084d)))) (q (q (q (w 0xa14134407f80b2 0xedc1fa88ae8153 0x12c4669886f11ae 0x24ec4aa82c9090a) (w 0x3562fd865d1a0e 0x2524548802902a1 0x175c31f85fb0cba 0x4660ff8ac481d7)) (q (w 0x4a621584230859 0xf920e4c0630a61 0x83e003810702be 0x27d40c5825d0555) (w 0xbec180804d0bd2 0x18fc17f82830502 0x9562678d8c809b 0xb364158acf0371))) (q (q (w 0xc062f3868306d5 0x2c5218bc0b30dcd 0x2fc41543358186 0xede110826a86d7) (w 0x77e0b8816f03bd 0x4520cfc19f0229 0x247408a43e997a2 0x1e74173883a8847)) (q (w 0x113610b884c887f 0x12a60a98cdd04d6 0x194a255c66b1081 0x1d4408a4683858a) (w 0x1c6e3ff81148d4b 0x1adc1828699083d 0x1a5e34b8114883f 0x1e3c43c89b9103d))))))) (q (q (q (q (q (q (w 0x45238ec84110e2 0xe142b446158c2a 0x158c34c83430052 0x1adc4e7882b060a) (w 0x28f43ce8837106a 0x15a61f08a64870b 0x120a072c0e50229 0x130c1a1859f0cda)) (q (w 0x167e35b85630d32 0x1782336c6a90b8d 0x17b431644c7898e 0xf4c3f4415582aa) (w 0x227c41a462d8442 0x2edc50481008eb7 0x1adc35385f712aa 0x1ef617c887e8f43))) (q (q (w 0x12aa14bc2970c05 0x8dc64744ab8d2a 0xede04983b6846f 0x17ba301c3c90bfd) (w 0x1f2c4aa89c1011e 0x37043e5459f8b3e 0x200e3c487a31076 0x105c241808f098d)) (q (w 0x1e3c43887a907a6 0x10cc3fb88411122 0xf0456b44838066 0x1e2c1e985bc898f) (w 0x1dfc4b587810f22 0x2b243de8ae28b7b 0x341c49085fb0cba 0x1f842e287f8906f)))) (q (q (q (w 0x26e43e8484d9086 0x1ffc426486f8fb6 0x245441b47ff8fc2 0x3dc3f184de90ff) (w 0x41c26183c3085e 0x1f8e1e986b70d32 0x227e09a813303c1 0x346c2cf8ab513cd)) (q (w 0x1adc35387d30f92 0xf4c68386e31ade 0x1a043e5875a923b 0x10046b7891d0126) (w 0x1adc68385f70dc6 0x33ca3e5c03307a6 0x7cc0f2491d8d02 0x25d600e8b729267))) (q (q (w 0x212c4c3c2c907b5 0x1e7c4228851139f 0x28261058ce69407 0x7c5d482c91499) (w 0x28ee5d4845a941f 0x1f6a558c0931055 0x1f543ca87c9130e 0x2b063c382ca956b)) (q (w 0x207a042c0930109 0x2b163d4886b05ce 0x188a2cec59d14d1 0x17bc35f462383ea) (w 0x7b408a4a6989d2 0x2b1e10b826483db 0x22c2567c1ff00cd 0xb644ba4ad785fe))))) (q (q (q (q (w 0x20c01f82d982ce 0x1adc2fb882b0202 0x2aec67d884e92eb 0x253c06280ef0126) (w 0x2b6600380331a0e 0x1c34570c2170f9d 0x21e416483fa95cf 0x20c1ff43fb8fbe)) (q (w 0x70c327870c95d3 0x2ba444786131242 0xca327c0c50592 0x2ba6041809309fa) (w 0x279a185c30b1139 0x33d41d34aed9a22 0x25a4327811495df 0x1d4a57bc87912d3))) (q (q (w 0x17dc17885c5007e 0x3143ef83fb0caa 0x171636f87d287f7 0x45232ac0c512e9) (w 0x1956062865510ea 0x2bee43a89750229 0x81c57ec9470bd1 0x277416282c30056)) (q (w 0x1c0c38389b713ce 0x217c3d487df0442 0x81c4d04b01818a 0x176c4104b058096) (w 0x220c3fb865512d2 0x195458087f68cab 0x176c4214969903e 0x1fa4583c4390592)))) (q (q (q (w 0x2102584c5d70cce 0x167c019496992d2 0x45401f804912a2 0x255e2a189568b3f) (w 0x14144f389750b3d 0x1ea442780c50736 0x2274019459f90be 0x1fdc2cf8968961b)) (q (w 0x176c57b459f9082 0x2c1a57bc7f70b3e 0x167c57b85d70cce 0x2bb43fb459f8fee) (w 0x25a41cd85050f96 0xfea576c8410b3e 0x167c57687f70bb6 0x32721fdc84112d2))) (q (q (w 0x328452280670106 0x1c0c10b8c67022a 0x45c13f82fb05fe 0x167e2eb861b0c7e) (w 0x12fc04187fd0785 0xcc11b84e10a9a 0x18a42c244bf800e 0x28a407a82a10bde)) (q (w 0x12fc08a8ca103fe 0x21143cf85050b3e 0x175c31f8667022e 0x3bc04980608543) (w 0x2d6c1b1835b0542 0x1a9c37182d308da 0x341c406861b0d32 0x1d6c1e985d70d6e)))))) (q (q (q (q (q (w 0xcc67b807d16fa 0xa861fd8007022e 0x21e424487fd0fc5 0x207c16983630bb6) (w 0x1a9c34c85d70c36 0x341c3718d6f0d6e 0xe04003803307a6 0x1a9c371846d0802)) (q (w 0xf4c35b8d07101a 0xcc15087f7018a 0xa8642083fb000e 0x1cda1c0c11b07f5) (w 0x1f8a25fc717177e 0x1a9c2368359119a 0x1c01983d30d6e 0xa841c084bf018a))) (q (q (w 0x12fe1fd8113021e 0x153638b83310e6d 0xebc217832f1579 0x45439580590d26) (w 0x7f42a680c5110e 0xf4c25f80ef0126 0x42c0898033020e 0xe6c1fd8007021e)) (q (w 0x1cfa0fec3810542 0xe040fe861f0662 0xfec083810f0542 0xfc049875283fb) (w 0x2c22150c9e713ba 0x24f2197c8830caa 0x139c1ec89070126 0xfbc2f786bf0d22)))) (q (q (q (w 0xd845ad84c50076 0x1fdc06289dd10e2 0x175c30d84510eca 0x341c36686b70d4e) (w 0xc3c1978841103e 0xcbe0fe85051106 0x34821c0c2c910b9 0xabc01f808305b2)) (q (w 0x184432882f1111e 0x3141c084390cba 0x2554369887c85b3 0x213c49186530bc2) (w 0x8fc0ff885f0f52 0x199c4bb82c50812 0x17ec36c85d70c7e 0x20c27e8033011e))) (q (q (w 0x4544f389dd0092 0x14143fb80c505d2 0xb0c0ab438184b6 0x7fc4a481df058a) (w 0x348421c88f114b2 0x199c31f85f9022a 0x217c43885d712ea 0x1fdc062825b0a0a)) (q (w 0x15d20abc1fd0702 0x1fda0efc4f709f2 0x7f40ab830f05b2 0xa843ef41579082) (w 0x21043fb8157065e 0x4544698ba682af 0x13842738ccd0d7a 0xd842a886cd0a6e))))) (q (q (q (q (w 0x176c3f987f91a0e 0x1e5c3f2807d061e 0x7f400380330a0a 0x2d444fb42a182ae) (w 0x18fc07a818905b3 0x4540ff804f0bae 0xc3c27582e919ee 0x59c01f81aa865f)) (q (w 0x2e9c5ad811513d6 0xcc67b8d8d06c2 0x1adc35380c5000e 0x21e43d381148703) (w 0x207c43885db174e 0x6aa1ecc0070066 0xe021fdc05502ce 0xcbc68386cd07b2))) (q (q (w 0x55c0fe82a1018a 0x4540ff8d708543 0x154431f86cd133e 0x20f442185d71a0e) (w 0x2df430f830f0bb6 0x7f415088110fd2 0xc3c42742a182ae 0x139c1c5432f83fa)) (q (w 0xfbc35e86af092e 0x2b6402585ed0bde 0x1da41698abb16b6 0x1f43ad879f1b1a) (w 0x24c2db80d719ee 0x175c30d803301de 0x1b3435b86a70d32 0x1f3a1c0c0071a0e)))) (q (q (q (w 0x176c01b43d989c2 0x3bc0fe85050702 0x55c08b82a1065e 0x2cd46f141fd9082) (w 0x27a20abc15703fa 0xecc14385f1086e 0x17b431941fd8c32 0x2082197c19b0543)) (q (w 0x255c11b4381906e 0x10de01f804f022a 0x1ef45f382c313a1 0x80c10385f90dc6) (w 0x26dc2eb8d0703fe 0x217c3d487df0442 0x13163718d06897f 0x217c3ef887f10f1))) (q (q (w 0x20ac471887689fb 0x80c582441f883e 0x167e4db83050a9b 0x55a30cc04f0231) (w 0x2b7a30fc8830e0a 0x29b2222c371088a 0x10e408a865d009e 0x2cc21282c907fe)) (q (w 0x176c23c847510f2 0x1fdc2228adf0286 0x50e0ab861f103e 0x2eb423c84370995) (w 0xb2416182a3093a 0x2dc06084390ede 0x19742fb86e50166 0x222435b866915f6)))))))) (q (q (q (q (q (q (q (w 0x14143d4881f0fee 0x187c0a180330a5e 0x7fc549414382ae 0x12fc2dd84fc8547) (w 0x14140a1881f0fee 0x4fc61641438a5e 0x5ac3e18c270c16 0xba42758b1306e2)) (q (w 0x50c0ab861f0bb6 0xba61f08578827f 0x217c3d4859f0fbd 0x93401980850fee) (w 0x55c0a1813f09d6 0x2160ab8705103e 0x4fe38c801b02bd 0xa720a1c6430109))) (q (q (w 0x41c0a1815f893a 0x1c47f810b0816 0x50e30f8157010a 0x137c27f87511af9) (w 0x187c205849d020e 0x13ac0ab80850216 0x88417940858286 0x50e3fb87df0ede)) (q (w 0x299a14ecca10231 0x21444182f389e2 0x1fdc690868287ff 0x8fc08a885f0f52) (w 0x10cc1958420884b 0x34ec373867d0796 0x24c34080b311c6 0x213c3ef8143006e)))) (q (q (q (w 0x1adc34c85f70f52 0xffc3fb85d70bf2 0x55c28281790066 0x220c1cd808509e2) (w 0x220c59a890482f3 0x36e4108417982f2 0x238c667853c87ff 0x264448886d10182)) (q (w 0x25f401f88a90aa6 0x34840ff8a750a3e 0x299c2708531022a 0x55c22f88830736) (w 0x1fdc08d87a910be 0x1bc221bc08510e2 0x197405b82c7088e 0x2cc54f42c78bf6))) (q (q (w 0x20c2b1882b08fe 0x22741f1842f140a 0x10cc1958d8a888b 0x238c373867d0d22) (w 0x24c34080b3017a 0x21942fb86990066 0x1f7c441839b0d6e 0x46c3fb884f086e)) (q (w 0x5e422f85050f52 0x1e7c14e417982ae 0x1704019429d908a 0xc5e18b882a886f) (w 0x20aa23ac1330c55 0x186440f44bf91c6 0x46227ec85f0f52 0x15e63f687971a86))))) (q (q (q (q (w 0x2082305c5db02f1 0x2a4230fc04f122a 0x182c30f810103fe 0x18fc11b81150af2) (w 0x1adc2eb865d0bee 0x8de04284f10bf6 0x197424e87590871 0x20c18246298bf6)) (q (w 0x6ac2c5803f126e 0x25d466680b308ee 0x187c15141ab82ce 0x18a40d581150af2) (w 0x8dc0bc80850c16 0x350c567423782ae 0x13c4f882fc8547 0x18fc1518acf01f2))) (q (q (w 0xfec39542a38bae 0x21c4603887885fb 0x4543fb8d070d9a 0x5e42ed811305fa) (w 0x33621fdc085046e 0xa8c0a683fb09c2 0x8dc08982fd022a 0x2141798237810a)) (q (w 0x55c31481788547 0x109447842f38c16 0x18fc08a843903fe 0x17ec2eb81ab0cba) (w 0x214179825b0a0a 0x1caa0abc1570546 0x55c0898643177e 0xdc5874157846e)))) (q (q (q (w 0x55c0bc80850c16 0x5e602c881682af 0x1241a18d6f1295 0x1a644f384c307a6) (w 0x158c33486e50d6e 0x2dc6b684788357 0x7a408a42378166 0x4540418a3283d3)) (q (w 0x17dc27e88910fbe 0x2c0440f42a38d6e 0x213c151825b1082 0xbce04787a08547) (w 0xbcc17ec9810065 0x224406289e7007e 0x1adc2fb87a91082 0x19c41b442f38736))) (q (q (w 0x17fc029803b0bfa 0xa8c179884e80a7 0x402151c7f70a5e 0x22041b982370922) (w 0x1fdc42786b70bee 0x6ac42042a38546 0x120c1c2808f0fee 0x202408a80330802)) (q (w 0x1adc35385f70a62 0x220415186690dca 0x17fc65189a08357 0x2acc6c1818f032e) (w 0x1f7c06289e7011a 0x1ea442088711122 0x17dc2fd865d10be 0xe6c0d587f70d6e)))))) (q (q (q (q (q (w 0x1b3a0cbc2a31102 0x6ae01d85e107a2 0xe0a0cbc197109d 0x14e402482c31baa) (w 0x138c4bb8409138e 0x21ac4388d210232 0x19a44da885f0f52 0x1b3429887f7022a)) (q (w 0xe6c22f81571a0e 0x1a0401f82fc85e7 0xf2c23b80b30202 0x138c11084a70b0a) (w 0x21ac43887df0286 0x19a437286b70bee 0xbcc3fb85d70bf2 0x65c0ab82a31106))) (q (q (w 0x24ec2bd870c8287 0x197432f8651123e 0x1bd444041978592 0x2b2408a87df03e6) (w 0x21e442f891510fe 0x213c0a1852f0fee 0x63c2ab85388547 0xbce2988114831f)) (q (w 0xf5417ec3c51185 0x1ea443889b106d3 0x5c42fd86f910be 0x21e41648ac915c6) (w 0x50c3fb85fb0cba 0x21740a1c84f0546 0xe0e05581148547 0x14bc41b80ab0fbd)))) (q (q (q (w 0x1fdc48a811510be 0x14841a1850a8157 0xf541c585970cea 0x21c42718a4d137e) (w 0x1b0c4d181710156 0xb244758ac913a2 0x217c3d4886b0fee 0x2ae15181570286)) (q (w 0x1c0c037821d131d 0x31442041439056 0xb0c16280ea843b 0x454690897703fe) (w 0xf044e040eb90be 0x3ac29887df1736 0xeec40f837311c6 0x1a643d4885f017a))) (q (q (w 0xf2c0198cd50d6e 0x1dbc2538d3b153e 0x2cc4358879046e 0x3f417340eb816e) (w 0x3ac3fb423791f6 0x3ae05581571a92 0x10da151c09d0b81 0x8421a1c0830126)) (q (w 0x8b400e438b92a6 0x2740b28c1904f6 0xf564408cd487a3 0x3354267875511d1) (w 0x8b45ee43fb87aa 0x5945de8a21179e 0x24fc2748dd4884b 0xb0c16286bd02a2))))) (q (q (q (q (w 0x25dc20480491282 0x14bc212811503fe 0x19a44da87a910be 0x109601f85d70c7e) (w 0x1f3c4cb82170e0d 0x109427688710a62 0x23c42089e710d6 0xcc41580890e9a)) (q (w 0x26da044c3fb07aa 0x237c10843fb8a9a 0x20c094832d084b 0x1044a382a8886f) (w 0x10641585d70302 0x15f2154c985103d 0x10dc15481151a42 0xcc25683fb103e))) (q (q (w 0x24c01f876f0e9a 0x279c1638d9b0c7e 0x2243ef85d71056 0x1ea443588791082) (w 0x3ac055815710be 0xfc1e840898fee 0x23b40b2801c8553 0x120e13f88f8886f)) (q (w 0x59421b822d04f9 0x133e6848100886f 0x16d2116c22d1545 0xf8c0d444e98312) (w 0x2bfc32282268a63 0x1ea44388941169a 0xf8c0d483d4844f 0x96c11382f28353)))) (q (q (q (w 0xcc04783d50922 0x20ac2fb81010352 0x243c13c41a98d6e 0x21cc5a68217002e) (w 0x20844cd83af09da 0xfc21b8115009e 0x20ac2fb80830202 0x55c3fb81a90d6e)) (q (w 0x6a604480eb0156 0x235401a837109d9 0x129c25683e3049a 0x21c3b780330e9a) (w 0x20c3ef82c70126 0x20ac05580890fee 0xd607581570352 0x270c27681210635))) (q (q (w 0x1d3c1f1824d096a 0x24c04387710066 0xd43fc87e1058e 0x55c0d4882b0106) (w 0xd604480eb0156 0x8ec10182070001 0x19743868ae50df6 0x1a6c30986111242)) (q (w 0x31416481c3111e 0x2262fb88ce8003 0x20c0448cc10705 0x14bc12d88830002) (w 0x31401a82c910be 0x2ac1cd87f71082 0x1f7c22389d08113 0x2b94037876081d7))))))) (q (q (q (q (w 0x197438682af15c6 0xb2430986111242 0x207c00084cf018a 0x217c055852f0112) (w 0x210406280eb04b6 0x601a87f70592 0x27440b8808f0519 0x2b24415895b0e06)) (q (w 0x3ac12d80010066 0x1fdc42082c9018a 0x601a80ab10be 0x274202ac0550229) (w 0x3ae16480898906 0x1092090c8d30279 0x87404441a98886 0x70e01a87f70592))) (q (q (w 0x1214258842f0599 0x17fc04a87d0844f 0x111c09b806f0056 0x1c0c4ad810115fe) (w 0x27c10e82051056 0x1fdc1648ae319da 0x21c435b85f70826 0x401a85fb0cba)) (q (w 0x2c3c2e240018386 0x1fdc10e86810fa2 0x1adc2fb80010066 0x6ea000c0350386) (w 0x1784303847f05ae 0xd64018806d08f2 0x197422f823705ce 0x1b605985fb0df2)))) (q (q (w 0xe941bf80310601 0x25605982a28063 0x2b1419380fd0061 0x1ea435b868d103e) (w 0xe1c4e041bb90d6 0x11fc2658acb0ac6 0xdcc4cd8479007e 0x2cc22f852f0376)) (q (w 0x1adc2fb80bd0182 0x6ee42787a910be 0x36ec07e84cb1381 0x17dc40f8ac50766) (w 0x1ea442f86b70d32 0xe1c84f10d6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117012566837821471),(1,220454363217930),(3,1761313),(9,129208120172658),(14,833264898855452814),(15,138553498501153),(16,123159195344929),(17,126458870415393),(24,6774587278111732264380130509602830),(25,1753174),(26,1116994970491027487),(27,1135043461244207159),(29,409868250168680467),(32,2028387053913787259697558878035983),(35,995415378846400626),(38,589421233734336549391709442841101262397458),(41,144294845125146091801228233523530016350218),(42,9731956782),(43,119309226369078),(47,842273747042017394),(48,4243016879569996300310),(49,117661637238967),(50,68009715026031669142495374),(51,1360113478899384334),(52,972895731307823218),(53,708186330525489717430808944659),(54,2442101759366151978968425057591092927604711451),(60,10183021592041931055122),(62,123157785034785),(63,113809185431598),(64,65289927079803383096459400),(66,1117021915707818015),(68,6751778579393078878234),(69,117659959230487),(74,986406528175980571),(77,10470162465),(81,130872971697813208642543630),(82,544750443698991235197847158899),(84,1396146123604959254),(85,1116994969887047711),(88,12766061198457352970266),(90,37782621648639761320222746),(93,16711803063),(99,1824007880823816219),(100,986403780672307293),(102,282277532887434866873424109578),(106,37782510941178462122278938),(109,2028481148540296019733353320390682),(111,86446092236734625036361754),(112,4612167954169078341664),(113,467996951341241270804879163528),(114,11806974655894640771104),(115,788225053955506321),(116,1072108970797892674968132771862),(117,6752071313368857960474),(118,18438295717155610491609113),(119,12214255649),(121,129205167054999),(122,1360113478899417102),(127,122414291183437625738649622),(128,1288047087694594062),(129,1288047087694561294),(130,1288046537603203086),(132,10551785325185745502233),(134,76170960720874311200276522),(136,1135009372893020214),(138,1425454),(140,3689560502618242146318),(141,16644833313),(143,10201727009),(144,247615512838131851835461591067),(148,968387732626915470),(150,986406528108871734),(152,4125806660891960694058131874778857705832775714),(157,1657522581810946093),(158,14905419600110310195234),(159,7859263348731836309649),(161,19109822904841900322993826641530314778),(163,463901001343295505),(164,68010010345069779467100183),(165,12081004712),(168,255045873156951779398740230154),(170,30829305680793253087166474),(171,136354945515551),(175,8302021233648617103513),(186,127006882013353),(188,8523382166934332498065),(192,3758350353),(193,1117019716349010086),(194,16644907145),(199,13356005718149585920045),(203,794795288396265130347641397279),(204,2140029502325308669962),(205,10994736874783114616842),(206,10994736881380184383498),(207,102815948431406),(212,581896805864785866084664328306),(213,156546505979483799592708013790430352367626),(220,50583642456090),(221,2765612308262551632529154303207811834834051099),(222,75264635128894884081279129),(223,9298167921727169224736),(224,1135009922716500082),(225,2765605501617926873570345053971978297714892810),(226,1058470170803470504),(228,1053959974441902255),(229,123708950913169),(230,8338910223695779127410),(231,1135036313881780394),(232,16913375373),(233,842269347316768798),(235,6369444173129812637842476311650351),(239,24696889392),(240,1360112928808026126),(241,175925618933792),(242,175925887369248),(244,792727002435403815),(246,96768432914478),(254,32155801483842282775756503238527169419511238770720),(256,932353976664580118),(260,136349106012192),(263,8043730759781446647841),(264,14228750536),(265,986402131606552718),(274,11289668611578937106450),(275,64984374927203939310100506),(276,4206118886174890352650),(278,824258247879999602),(279,102816485367922),(280,102816619585650),(281,127001244287006),(282,100067639189619),(283,18943588250979731433796833554649571355),(288,61057653792546199668441134),(291,115461137539186),(292,76170997447705630625464474),(294,8338914727845095194738),(295,842273745968218226),(296,7969808679346279465096),(297,15503843374),(298,128649974784033),(299,1135043461982617789),(300,16980230288),(306,1396146674501828646),(307,1121496924475826326),(308,1396146674501730326),(309,1396146124410372118),(310,53199119357155449502834830),(311,1121499123901980838),(312,103367400792108542871592982),(313,1121524412870746278),(324,7261726634847250969592856341962822),(325,3689785710088743690274),(331,75263602079690012673384598),(332,136901614207129),(334,8265069139324829958175),(336,164379270201354),(340,968374536943583247),(341,1414163272303001642),(342,1414163272303001626),(344,111834161457776018038775858),(355,265742616732360733),(357,309517352276634317415189446690),(358,65289926773522866186215450),(359,8782565635006407011434389515264029),(361,856757880895007686586643243027),(364,71032915316054894205812850),(367,9335110950026084720754),(369,8264825944945488822298),(371,2312449737668424247267662166745110),(372,71032915284526946693070962),(373,282276625233717865230715060255),(374,2914837791066583990303),(375,10551893420373096783894),(376,10551947470165694996494),(377,1053956124741918766),(378,1116995523670524058),(379,14508844018487257410486286),(382,1837537374155579485),(385,175925887434784),(386,17594266599438),(387,68722698223645),(388,8523382164185217736858),(389,1058472921126330575),(390,136901748514988),(391,1058472921126355058),(392,1805998431794724936),(393,1414163272303001611),(395,66192267688615845080326166),(396,833266547921584281),(397,119311441690777),(398,1117019716349132998),(399,123709622419609),(404,1468220762757857351),(405,1468229558850879559),(407,32038231518424479794610186),(408,1013423726350508177),(409,1040449725651321031),(410,17614299410440977953203345825040949275),(417,8080367521303252688919),(422,127008157278374),(423,8634062633025789968498),(424,127007083249801),(425,23879015370781403396653070),(426,15975272211790069760031),(433,12765556771658379026443),(435,8265105228602035347534),(436,2535566149851590451949969908973600),(437,409845160357314579),(443,1053962723422486682),(448,41874860328361451500134634384653664288),(449,129207717257262),(450,554663028300166861996138160150),(452,1013428126947156118),(453,968390482010407054),(454,32342455257719094366240786),(455,1067473522573025395),(456,119311374639219),(457,463901001343385614),(458,1288047087694594070),(459,51509958094007308731010578846201298954),(464,16617317556468447920791208574851399698),(466,1504245711217672206),(469,113813011087375),(475,93695994163116321102151711),(478,1053962164874338334),(481,47834259308566),(483,37783175023969513712836634),(488,968374536943812722),(492,981902378457251939),(493,37783138202546107224178720),(495,118211795902578),(496,120410819158130),(497,120410953375858),(499,117661972979827),(500,842268248410013742),(504,112443752373284640605503538),(507,113261912653878),(509,247611886318976961277103169551),(511,71334740879529738610385041),(512,1666451723256750181),(514,767579347320991775760293568543),(515,1040445325590315024),(516,3758481440),(517,1277980),(518,126457662455905),(520,73752592536779443454320793),(522,1117015867454570701),(523,29319845736439718850330655),(525,1585320401323098144),(526,1540279456911474710),(527,2028481147029839834080958077984790),(528,1540278906820018198),(529,1121523314097201198),(540,1441278886632980512),(541,30226429398166602210934808),(543,4665493985154719288114523450630166),(544,136903762043084),(545,968391028141899890),(546,571994494771501847447356047391),(547,18136064266755552825303066),(549,8670987640872774353070),(550,6644457523),(552,10551947481160811274251),(554,1558296054712582170),(555,10469253151),(556,136903761952921),(557,68725651234848),(558,563013182521401386),(561,436899197472727065),(564,1558296054712647754),(565,12765664863547799822362),(566,1558295504352788506),(567,2213825479221526577166),(570,166029410254883),(573,127008761233577),(582,1032495794575179479080858001434),(584,129207314800655),(586,4612167953621134778447),(589,1135033560404377661),(591,1139531116678127770),(596,7261870192064704909931283600498710),(597,127248593081348227167084566),(599,139103053611165),(600,563003285842886688),(601,6936818041063652671602),(602,986407080079573106),(603,14508844000472858901004302),(604,1040454673117921334),(605,1032479775902164654429017956383),(606,12618009843415447429145),(607,15089702383366273490966),(608,53330340937759),(609,12618090910408166268998),(610,371),(611,284756435760188038057965142026),(612,34760565381070958293868591),(614,1058466323385409711),(616,15638143153),(620,2066251526631850164238),(621,30790016974870),(622,1134992876326101023),(626,194620672491619),(627,194621209362531),(628,9529860139),(629,129208120270962),(630,15705358563),(631,15436898419),(632,15705333875),(633,121510733349021),(638,1117005960439922719),(639,1058472920589369458),(640,842273747646120104),(641,136901748514997),(643,517973337956999210),(650,1040450275608232111),(651,1040449723436286066),(658,30225322453892447099748362),(662,136355079848104),(664,986406529787158642),(665,69823841746828046554751146),(666,896344759403363218228358414410),(671,7707625168855826912316079257256008),(672,69520835506110756309753871),(677,1058470170803388525),(686,2515288693821595256373964144181282),(687,1139539912234213546),(688,1139539913509134509),(689,53332488683552),(690,8744810645413869043827),(691,138554371817644),(692,1121520566727778418),(693,138554371571884),(694,30225064149929771279728650),(697,2176968032515577339926),(699,75264155662188648540119154),(705,63779392602162),(707,127558852731055),(708,134704335839346),(709,124808731189362),(710,134155586912370),(711,134155586650226),(712,134154512908402),(713,124258908258418),(717,1675403390463148084),(718,421967084667289578646179748031015021772834),(719,247611886318976961277103169558),(720,136905641074802),(721,136905640812658),(722,1139534964968824946),(723,102816619053134),(724,76473265944736565080514675),(725,9298276030114096889970),(726,113259898847265),(727,53330005327897),(728,27506272499040244306853919),(730,11409670193),(731,1277985),(734,623992510004023364042332168222),(736,986406526230118514),(743,10994750418568285085706),(745,1139532214310420634),(747,432),(752,213857293451274),(753,13892903054),(754,216056316706826),(755,218255339962378),(756,14315123789751604543522),(757,2312442300355490579888528234397719),(758,222653386473482),(759,224852409729034),(760,15089887040847405711394),(761,3449143),(762,3481969),(763,3514655),(764,3547451),(765,413),(767,23575750736072334194630666),(769,29319329024914531941474314),(770,3449113),(771,27202970916779489044348938),(775,23576820701280601104318479),(776,3383583),(778,1058472918575366190),(780,3689704624953277808671),(781,3547423),(782,123159128260666),(783,76169926960018225027604495),(784,14794739135668052885538),(785,71946777714159531832676183560560132128),(786,3187043),(787,1013430326775996573),(789,166029410254886),(790,65893319875754501448589363),(791,3186987),(794,3350827),(795,1013430327111262322),(797,3579078225697653907481),(799,3547439),(800,3186995),(801,16644243489),(803,4317051569788667977746),(804,3383607),(805,247723820377620494),(806,3547447),(807,571983612963016482071641325599),(809,411078048925822023393198867443441444667426),(811,13208332681418425950255),(812,1010262439420710375717817466898),(813,136355885244595),(817,252227420206399502),(818,1445708812874612768),(819,3547457),(820,420),(821,12618090910408166268950),(822,940910600817609832101204197436),(823,247617025508246573941046968348),(825,1824012830304206920),(826,1837523629186318408),(827,3318087),(828,179772432990218),(829,3318091),(831,1013430327178428573),(832,10551929453568162258970),(834,37783138157505163081015310),(837,3481935),(838,3514703),(839,119861331779699),(842,3449175),(843,1058448727105191982),(844,3514711),(845,18136064199188913963876374),(846,111829881547431942942285874),(848,1630371791766306890),(849,10551893412126692425745),(850,136354945843246),(851,3514715),(852,1135035763991093344),(853,16644177953),(856,396364600662482975),(858,3514721),(859,428),(860,874015892652067958760598134798),(861,517972787932479526),(864,11437373169657520209951),(865,3481959),(868,31738066224962816010682402),(869,424),(870,3416427),(871,1747451636638908488),(874,1058448728514674830),(875,8782565635006407006921444039057430),(878,12148154512),(879,37782510941182860168790047),(882,3449203),(883,66194370657973198062354454),(885,120906233110587044828446770),(889,1053945129088696474),(891,85216178167850),(893,175925887361056),(894,127005405601937),(895,563003285641297949),(896,76170591596771825752129568),(897,32989308665882),(898,15772377295),(899,32438948806682),(900,4243215057748501389391),(901,14698537165),(902,11585118278274758623263),(903,986399382491603098),(905,76472638732920062094139546),(908,1695895),(909,708172733762614003680923615263),(910,76171477274744371341582423),(912,136901748514985),(913,9298276030116445962354),(916,2351151),(918,4243016879570600337430),(919,940943845724080294949532033122),(924,2150183024433192946639856491315210),(926,101167352119471),(930,15503999127),(933,4243233078741328805926),(938,14430101649),(941,8265123232001669980187),(943,170160293181962034983775773326484263157778),(946,1630431714076123171),(947,8523328116583991533599),(950,68723436412945),(954,6714970653592272502815),(957,1117005969499742240),(963,309519468192151197979343462434),(966,109412398879115155631464527),(969,1121523315976560841),(973,1751932692922097691),(982,7637771780269527187502),(983,10551929453568162258958),(984,698121168120897578),(985,1121523315976298665),(986,563008783870550058),(987,15100739608),(988,86441110935733452277014553),(989,463901001410535438),(990,6368961373795883984928796530057262),(991,123709890822301),(992,123157517303862),(994,113808983547975),(995,16980033590),(997,304929226564942226107159912208006857883679),(999,1017933376915914866),(1003,8080516178031825715357),(1006,1116992773346951200),(1009,68006320514335243818508319),(1011,1612415116274950179),(1015,103916399558813),(1018,1017933926738837618),(1021,287),(1022,2028456387322359838346022978994186),(1023,47525012598428574313958704545582546975),(1024,12765561280206480253002),(1025,4665494005707380626330798604795936),(1026,563003285842837578),(1027,1040455773166624921),(1029,8670811987840976789619),(1030,517964540790104090),(1038,1117005966949474319),(1041,3506223),(1042,9187518983037898793074),(1043,247724370401951767),(1044,747805852612901954708832616486),(1045,17594266632214),(1047,1013393482733314071),(1048,1117021912754938010),(1049,9298122867041077305433),(1051,309519770349819125342000234528),(1052,8671010167668145250461),(1055,6368924221690545846916723656425482),(1059,11806564758509762904094),(1062,5801393134317497750423480742182943),(1066,25841274978329),(1068,1008909132612509726),(1069,16644432015),(1070,16644841596),(1072,2213861508018545573910),(1076,79168595558430),(1079,4746623644122356301449358861582367),(1082,355810211233259546),(1085,136903627759820),(1087,37783175091530654948974624),(1088,16644685921),(1089,16644833486),(1090,127008090284185),(1092,3383355),(1093,1044962120432017454),(1094,119856431898714),(1097,113813010899089),(1098,2066251526631850197006),(1099,56523849355593576647745559),(1100,1062978720179241074),(1101,118761685901510),(1102,14497276111),(1103,166029410197518),(1104,1666456670857748530),(1105,14497276047),(1106,1008919571530637327),(1107,136904298913999),(1109,1058472920455176306),(1110,9298276030116714438770),(1111,4317051569790144544820),(1112,11437373169657520111647),(1113,68723436568618),(1114,8264934064327935246476),(1115,63779392733266),(1116,13893189647),(1117,68727262249052),(1118,53801811172330366824841242),(1119,9664471070),(1120,247723820579020825),(1122,37782953631507184999530530),(1123,1017933926604423282),(1124,127008761307334),(1125,1058466873409683663),(1128,127008023109834),(1129,1824007879146070043),(1130,990912328974811250),(1131,14020966716625668972576),(1132,128652524994657),(1133,1695946),(1134,9298276030116244635762),(1135,129206509478030),(1136,842273746773524594),(1137,1842004685469507611),(1138,11142297321521979711530),(1139,16644178017),(1142,101167352111254),(1143,846779546565165170),(1144,175925618925600),(1145,262473513392659557448776220682),(1146,124259109585010),(1147,8117553800061971415155),(1149,463918595677175822),(1150,102816686727282),(1152,119861197004915),(1153,11142315338119512449038),(1154,15033565217),(1156,109417084888092659004588074),(1157,282280554095039643588122443794),(1158,1441220604195176496),(1159,9298276030114432434290),(1161,481918149437308975),(1162,68723436544032),(1163,12987070831177367224352),(1164,10551947455322220896270),(1165,4026925088),(1166,470998320466051795553780915749505871372314),(1168,3416379),(1169,911156513674562002119505051682),(1170,972886933268275348),(1171,517972787932512298),(1172,1139531116141191322),(1173,3481903),(1174,29319661111355401872654367),(1175,23575750776613527068213263),(1176,11437499272096421175318),(1177,175933739204640),(1178,127008761258153),(1180,14942425704640249831496),(1181,3416445),(1183,50180385232885341968731617219062284306),(1184,14942074387581001416719),(1185,1135006073687965820),(1186,1139531114798792861),(1188,26391433527334),(1190,9298217486069330952306),(1191,3416411),(1192,127008023109774),(1194,53332421484570),(1196,9298140911124588765262),(1197,32989308600346),(1198,355801964828868625),(1199,1135035759427665981),(1200,127008761372847),(1201,68727262240860),(1202,1121520564580032626),(1203,563003285641101341),(1205,1053905541636317214),(1206,129208187412594),(1207,8634112177563386011744),(1208,116560246309013),(1209,15034073232),(1211,4026916896),(1212,517946946456313882),(1213,11807033199947459985440),(1215,120410080493651),(1216,14430101646),(1217,61479127524810860449049741262502297618),(1219,37783138202546107157069856),(1220,120411020517490),(1221,102816753819802),(1222,103371201177185291808202822),(1224,1072086298937728802744458010638),(1225,13892968618),(1226,136349642858551),(1228,1099002568590942322),(1229,129207314800782),(1230,113259362132046),(1231,109416937300612231170195563),(1232,16616546745664767841152858179516882954),(1233,3481963),(1234,103915594293390),(1235,96218677321870),(1236,8670987648569691291822),(1237,463919145969901590),(1238,13356375013869389955087),(1239,1058466323049865370),(1240,1711436585058926652),(1241,972895730905194646),(1242,3449191),(1244,37783175096029308653264927),(1245,968389380955103382),(1246,14430126247),(1247,68727262240828),(1248,15052993577442018517068),(1249,118211594494102),(1250,224307083640911),(1251,58830449360938),(1252,486447589735653418),(1253,247724369865023502),(1254,842274297670320242),(1255,4746638482175228900585522350800928),(1256,4026990624),(1257,355810211233259542),(1258,1008903635055517729),(1259,623996741834566266351730892914),(1260,100617260679225),(1261,842273747041992818),(1262,409860003831472150),(1263,1121511768487010418),(1264,8670960626971792859293),(1265,11437373171306787553299),(1266,129207314800838),(1267,409860003831472142),(1270,1139534963089514610),(1271,111230473617524498774097967),(1273,130307833036971),(1274,7870322672225898957079418149060642),(1275,1058472919582457970),(1276,32342566095827116572925966),(1277,1630371791766110250),(1278,113812741644303),(1279,247615514129579597174357114890),(1280,15033401440),(1281,76170960720817129213354016),(1282,1040449725517127830),(1283,12765709902292852490266),(1284,129204361732241),(1285,1139539913509396685),(1286,1139539913509298381),(1287,76170591758910206484160542),(1288,8670987648570161209459),(1289,981902930159517811),(1290,10551749296938616569873),(1291,9298276030114566692978),(1292,113261912268854),(1293,8634062632476034154611),(1294,11141234737),(1295,6936818044912748806259),(1296,12282306713),(1297,309515236545922659105659748386),(1298,1058473471284396146),(1299,13893042359),(1300,175925887434799),(1301,846779546565034098),(1302,15571149026),(1303,1441182120482701337),(1304,1540347076876484630),(1306,15089999657227509891106),(1307,14497276114),(1308,13892698187),(1309,76170591758920102088802334),(1310,517963990832963606),(1311,569520124632220564321810636822),(1312,856725237389638826925274415130),(1313,1013430876934185105),(1314,10551893420373029634070),(1315,7505070978810781986970028349177906),(1316,842273197286178931),(1317,1121516718168154226),(1318,68726658138172),(1319,8634112118189757710366),(1320,8634085116382599127127),(1321,127008761307311),(1322,70729761325728686972256298),(1323,1695819),(1325,1657393389530578992),(1326,102816619290738),(1327,109413957820530),(1328,1058466873409683661),(1329,2028466291749516073565331390717967),(1330,1121520566325100658),(1332,4206335084794386464778),(1333,522480784801194034),(1335,986405979695562867),(1336,8523287577596651708530),(1337,2028369720335754596056372753874959),(1339,70729097265501268822294642),(1340,562999986703556637),(1341,31738066224965565326655522),(1342,120410952818802),(1343,1135020366264647741),(1344,70730646877534465519370282),(1345,1135036313881903306),(1346,1058466322848276625),(1347,2028466291749552967052931537059858),(1348,108211921663782136115421222),(1349,8302021239699286474866),(1350,8486524714731563573362),(1351,14430101550),(1354,116004315774998),(1355,343),(1356,118211594076303),(1357,708169409032399345483604287502),(1358,15101018170),(1359,990912328974418034),(1360,122106119917489475364913186),(1362,7261682063565781206096727329161263),(1363,2072606),(1364,30226244885683268952932362),(1365,12214599734),(1366,130305953980587),(1367,1378133375638200343),(1368,391843406298734618),(1369,4243233054552609906714),(1370,70729023455975085982531616),(1371,127008761258150),(1372,68722698215453),(1373,247715023680618510),(1375,7342497225312352008643822783447050),(1376,2535583483430361052915246993670178),(1377,517972787999858726),(1378,5030607096387571513239377558102038),(1379,1396214294534086694),(1380,68723436552224),(1381,68726725247035),(1382,2535548817784198423388617124937762),(1383,166029410222094),(1384,111829918476946136319320103),(1385,644071375254192175),(1386,70730425426523139070091278),(1387,93694961001327506592374815),(1389,12618090908207934595091),(1390,1058448728716075162),(1392,1017933376915390515),(1393,1441220604195176480),(1394,1441220604195110944),(1395,6369236230338734443477160709021727),(1396,8671010108833265868823),(1397,247605539200129040543652315146),(1399,103370795438887662946811991),(1400,75263602025646816876478609),(1401,129758144053347),(1402,11812593815),(1404,130306826453197),(1406,2028377149487147582856308617043978),(1409,127007486197935),(1413,1040451924875927757),(1414,14497210454),(1415,15100985398),(1418,262473514573395310948597170186),(1419,129207314800785),(1421,1058472920723677391),(1422,76473708738656327737770163),(1423,127008761372879),(1424,59485062437019639940397353020015870024),(1425,1842027226665984034),(1428,13893181582),(1429,14020088499303021420573),(1434,15503843473),(1440,1058459725644292241),(1441,102816485294234),(1442,1139531114798727325),(1443,123313975794438577060413468),(1444,1058449279075868826),(1447,109413152407694),(1449,8670987648019868377263),(1451,136349911097375),(1457,8265118744350733107257),(1460,7969961814928823419033),(1461,1121523865061097589),(1462,118761685827751),(1463,1441220603389673501),(1469,1612398074918617126),(1470,123159932780577),(1471,129204025663563),(1472,11031603344631304355874),(1474,11437499272096421175334),(1476,9298217483321558515866),(1477,9298217483319410770074),(1478,15503999119),(1481,8486511180284925698087),(1482,129207784546474),(1484,8486511180283784847399),(1485,12617969311018801094687),(1486,1135030261869445181),(1487,15033032734),(1488,15034073118),(1490,123159128227894),(1491,32342123373969347006685210),(1492,1135030266030170142),(1493,13825220638),(1497,11812593834),(1498,113262180704314),(1499,12765664862997775466522),(1501,98967590600734),(1502,100617260753049),(1509,138555176222816),(1514,128651249950750),(1515,123157785739322),(1517,102264245854266),(1520,119860592648282),(1523,503638508409663170661393010583121042931746),(1524,103371644007166285533864018),(1525,8634112154473641828406),(1526,83572548182040),(1527,932355633449123937),(1528,127008761053359),(1529,96768768680081),(1531,96218677321873),(1532,129208119345182),(1533,120410617364555),(1534,1117021358166696035),(1536,128654740144299),(1537,990912328639144093),(1538,136355079987368),(1541,8634112156672665083962),(1543,128104850071694),(1544,3800385095994014294027),(1545,1053962173465305230),(1546,927841582420713487),(1547,75263159357832243644145800),(1548,118209782366383),(1551,96768767614991),(1553,9298194954321929101383),(1557,113812742463633),(1558,8707921672960638042284),(1560,1135036313881641130),(1561,13355924648408021327914),(1567,124806650757288),(1569,247606446115881703097323814922),(1570,113811266068649),(1571,7859263338288086687922),(1574,129205167063215),(1575,16617195862012035674647215643683971087),(1577,990912328102273181),(1578,1558295504352813130),(1584,1135036313881682090),(1585,16710893598),(1586,113811198918822),(1589,1035941169831927838),(1592,1711436585058926621),(1593,1053941280395296874),(1594,927840490828922958),(1595,8486430115490425069607),(1596,8265123242997524987979),(1598,118761685925911),(1600,69518842685763405895426071),(1601,1008905284121591904),(1602,1035926881885814886),(1604,1117019163639275559),(1606,100949106358957323512569887),(1610,199018785882147),(1611,1441184869798633497),(1615,23878056036510077672480790),(1616,1008919572671488015),(1619,1062978719843836079),(1622,96768768680078),(1627,136904701304985),(1631,1135036313881764015),(1633,113811266068646),(1634,136901479940249),(1637,123709554950237),(1638,1117019716348993711),(1642,16980574304),(1645,128656685744225),(1646,108202661326189092844003375),(1647,117269494108169190139822114),(1652,842269349196734606),(1653,138552290541665),(1654,136351656902713),(1659,123159127375905),(1660,9298140877039728304144),(1663,1486237360290619402),(1666,8043744286519219970071),(1667,416),(1669,136901412487222),(1670,1468229559589126215),(1672,127008023109647),(1680,1117021362932006955),(1683,7969822193993922060424),(1684,1134986279256711183),(1687,851283145185796126),(1688,3758489632),(1689,123616354661145993307029538),(1690,75263491412736369298186390),(1691,111829881506892948957519927),(1692,76170997623369657875005612),(1693,1139531116342124698),(1695,108203104088588605979025455),(1696,86447494243346117275418638),(1700,1117012566837813275),(1701,981883686357368922),(1702,9298086840441269624910),(1703,1135035762783133774),(1704,111230473617514603169456176),(1705,114857251076358489888112700),(1708,9298140900131283918875),(1709,9298212957725321977899),(1711,202317388120111),(1712,138548129792097),(1714,8043600154838469697559),(1715,8634085150470546735193),(1719,203417369329699),(1721,97019654687312215718232095),(1729,517946396431958042),(1730,1558361475654434842),(1733,846853145309220564801958363154),(1734,128657893703713),(1735,138553499172988),(1736,119857237147681),(1741,3357573164031870754841),(1742,138553498501199),(1743,8265132240304329556001),(1744,1139531115805499549),(1746,15033663521),(1748,13825220641),(1753,12322780866295170981919),(1755,15033630753),(1759,1058455326389821582),(1760,1035927976699158551),(1761,52174349017582079009859655311515041832),(1763,981863889644036127),(1764,16979787809),(1766,1843230),(1767,1116992768984735767),(1769,199018786078797),(1770,1612345298024603689),(1771,91277847448039477437923375),(1774,14905446625006609326090),(1778,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72408a8d210c45 0x23741e581c30393 0x117c0dd84ed118e 0xcc06080b304b6) (w 0xb2404a85d71592 0x7220ddc85f0b76 0xd6411b881f06e6 0x1dbc0dd849d08f2)) (q (w 0x117c42f87a910d6 0x2b2401980b304b6 0xb2405b80950bae 0x2de4768114812b) (w 0x6ee27d84f90b8d 0x405581570129 0x7f204ac0350fee 0x2b9411d8171035e))) (q (q (w 0x248432e86b3055a 0x218434d86130c22 0x1ea442f82c9072a 0x45402783528387) (w 0xc8446a83d106b2 0x2a6421680d109e6 0x70c04185c11386 0x207a068c3e304b6)) (q (w 0x1fd2068c0d10a62 0x24841568217151a 0x9fc04189ba8387 0x197c3098ae3072a) (w 0xb24068884f0386 0x6ec48540d187c6 0x1be4047823b035e 0x20ac381895b02e2)))) (q (q (q (w 0xcc56485fb13a2 0x1fdc164809501a2 0xd4055815704b6 0x2ac401940958002) (w 0x2cc04c85c081a3 0xb244e8812d088e 0x207c4cd80368387 0x24c3d782e7007e)) (q (w 0x16ec3d4886b0fbe 0xcc35b85f708be 0xb244e88ced0386 0x55c01a80950fee) (w 0x6a2000c0ab0002 0x26cc1084035865a 0xd409440958636 0x2ae25d865e806b))) (q (q (w 0x2094c4910f5d 0xc9c3f141a98236 0xcc4358841103e 0x40d481c3800e) (w 0x295c5db41c982ae 0x1adc35380331082 0x40e48d49000e 0x11545bf85ca8393)) (q (w 0x125c18886ac83fb 0x29340fe8d8c840b 0x8760ab886a83fb 0x8de2368a6311f5) (w 0x24c2a786470b8d 0x118443883c30a92 0xc9c11b835906c2 0x17dc2fd86f905a6))))) (q (q (q (q (w 0x217c35b86a70d32 0x8de244848b0f52 0x236c18f836f1a41 0x207c0328a4300b2) (w 0x62445e847f046e 0xb24386895b042e 0x1cac6a485db10f2 0xcc08387f70c86)) (q (w 0x6a40e485b70226 0x1c2eb85f9043a 0x196202cc8410002 0x108402580770bde) (w 0x1de34c85f7020a 0x19fa0e4c85d0351 0x28c423b421d885e 0x1c01980b301ee))) (q (q (w 0x17bc1e789c4846f 0x17dc08284210096 0x41635b869915b6 0x23ec1ac88f70cfd) (w 0xc9c11b810501f6 0x21ac5ab881f093a 0xcc083885f0f52 0x1c35b869900b2)) (q (w 0x3ee0d481570002 0x20c049828901dd 0x8dc381821700ee 0x207c07d82c9064e) (w 0xcc3d4886b0fee 0x26d435b869908be 0x12740ab80070cd2 0x6a4000810b0816)))) (q (q (q (w 0x1660e485bb00b2 0xf2c03bc21d0839 0x41c05980f708ee 0x3ee24e80070066) (w 0x41c32183310e55 0x408981a900b2 0x1a2434a8d8a8003 0x2f447180310d22)) (q (w 0xcc19380f701f2 0x2a1408a4031800e 0x416615811480b3 0x6a631f889f1321) (w 0x279a0e4c5d90001 0x204c41a87d307f6 0x8763f5879f108a 0x256416481970871))) (q (q (w 0x2f841dd87e51042 0x10e46b98114832f 0x20d442882c90c9e 0x78a11bc7eb1026) (w 0x65c11b4207840e 0x2084110870c832f 0x175c1dd85f90fca 0x65c10e8a1917c2)) (q (w 0x2ac21c41978392 0x2ed41dd88210592 0x65c2ec823717c2 0x256422d42378002) (w 0x9e65da83bb1042 0x9e2103c283040d 0x273a13cc0010bb2 0x21443e989dd15d2)))))) (q (q (q (q (q (w 0x1fac3cf8845106a 0x65c2ec823704f2 0x176441042378002 0xeec144c22704f3) (w 0xa360008bb5018a 0x270420683250985 0xb404785ef0cea 0x27744f389550902)) (q (w 0x2ed406284171bca 0x1a9c37284011ade 0xf4c35b86690d32 0x2f8411b828d0066) (w 0x20841548684846f 0x2b92146c5d90776 0x176441082c90156 0xa3408a83bb03fe))) (q (q (w 0x1b7c1dd82788157 0x45da80ab0066 0x2142055cbe1046e 0x1fac00085d901d6) (w 0x2082055c0ab0eb6 0x1eac1fd40eb844e 0x279c06a87e110c6 0x3142ec80eb018a)) (q (w 0x27740498ba481ab 0x2f845da80d50066 0x2ac10e80ab0002 0x123c2cc828a8157) (w 0x208417e845a81ab 0x205408088e30bb2 0x1adc2fb87990fca 0x30405e85fe81d7)))) (q (q (q (w 0x2084164876d0112 0x1e640ea80eb0392 0x2261dd80010fca 0x45408c85d90c3d) (w 0x20543f287990112 0x1cf2044c0010776 0x2b24571827f03e6 0x186408a85d910a2)) (q (w 0x1fac00088890cba 0x22440988450f3e 0xe8427a83f08113 0x12fc05e82810dde) (w 0x88404986810d82 0x1b942f986b70bee 0x20dc43940eb8cd2 0x22cc436421d90ae))) (q (q (w 0xb240dd841e846f 0x17ec37c809301d6 0xfec471810081d7 0x268213cc6b70bee) (w 0x4644bb80c1058a 0x17ec32e82071566 0xa8e0448a18851b 0x4e43d287b50f55)) (q (w 0xa0414542a9826a 0x116c5648ae3091e 0x20543f287991042 0xa8c2fd865d0776) (w 0x4cc07541c98392 0x19a42f98bb5076e 0x2b24103836881d7 0x1e64410887f08b6))))) (q (q (q (q (w 0x2e941dd88150fca 0x180a151c5fb0cba 0x552156c029017a 0x2f820aac16f0266) (w 0xf7419942af922e 0x9aa16bc4290856 0x88449880bd02aa 0x8063b3820082ab)) (q (w 0xfc6b282f10e6d 0xcc44e8951089e 0x842178c093010e 0x17dc17842fd8682) (w 0x13fa178c6b7060a 0x95456a4301882a 0x260c3d842559206 0xf2c1eb8243135e))) (q (q (w 0xedc2c28581029e 0x19a426d85f30dca 0x349a121c0930442 0x9c0a6826904fe) (w 0xdc427f8211156e 0x7dc292402789d6 0xf2c06441f783f6 0xa941ac85851362)) (q (w 0x2fac22e86a1054e 0xec2064c0b30fb2 0xb9c15641fb969e 0x6c419742a5818a) (w 0x360c04681350056 0x31dc13542ad92f2 0x7dc472431193a6 0xc4440c8815054e)))) (q (q (q (w 0xc144e9803f1336 0x17cc05980c10686 0x7de2eb863f0cd2 0x232c530831b0e75) (w 0xf8c217856308fe 0x20c0438033096a 0x7dc43a882b0d02 0x2042043c6b70bee)) (q (w 0x4e453441f78512 0xc1460f826a8273 0xca2144c6690be6 0xa9e049808d0cf2) (w 0x9ac111821b0719 0x8a2188c6690be6 0x27fc0dc42298476 0x281c24283c506be))) (q (q (w 0x1d2a11dc6b70d4e 0x148c111821b071a 0x1fb40a98aa504d6 0x17cc3f987c90fe2) (w 0x9a218fc669136a 0x1d545da42298452 0xcc3f881470e2e 0x9aa192c7c90126)) (q (w 0x8a601481530452 0xbc0d785ed1bb9 0x23407e83930f76 0x25638c80948653) (w 0x40a196ca0d0b4a 0x186c32683950452 0x1442f285fc865f 0xcce1e9880480a3))))))) (q (q (q (q (q (q (w 0x337460889e30271 0x175c326852f02a6 0x16121a0c669136a 0x2fec4e3435389ca) (w 0x19a437285850796 0x5660ac811486d3 0x4520d0c1a10229 0x59408a41a5834a)) (q (w 0x16e02d811482cb 0x4520b4c1690229 0x7ac08a415b82b6 0x7be0f7811483d7) (w 0x4520d3c1d5034d 0x59c08a41f183e2 0x79e0f3811482cf 0x4520aec15d0229))) (q (q (w 0x82c08a420d841a 0xdbe4d281148417 0x4521c3c8930229 0x7542254393934e) (w 0xec65a081148743 0x4521d9cbb30229 0x2d4c08a43cf97ee 0xf565de811487a3)) (q (w 0x4521eec6d50229 0x2bd408a43fb9832 0x105e6078114882b 0x45220eccad0229) (w 0x754616441f999a 0x10b66328114884b 0x26a221bcce90229 0x3a408a443983aa)))) (q (q (q (w 0x112e259811481d3 0x1bca22ac7b30229 0x258408a446183aa 0x120e37e81148903) (w 0x452247c5150229 0x2d2408a44918b0e 0x12b656e8114892f 0x452259cca70229)) (q (w 0x75460044b5989a 0x12fe62281148977 0x29da0e9c1d30229 0x2fcc08a41d583aa) (w 0x132e6df81148987 0x452267cbf10229 0x92408a44e5997e 0x145666181148493))) (q (q (w 0x452079c0f30229 0x14cc08a45319062 0xbd617a81148a67 0x45229cc85b0229) (w 0x133408a454d9326 0x155e4cf8114899b 0x4522bcca530229 0x39c08a457b90b2)) (q (w 0x7600e811481cf 0x4522bec9d50229 0xa2408a45878ffe 0x169658181148513) (w 0x4520fdc1fb0229 0x5e408a45c19412 0x5e60038032822b 0x20e421c88a11195))))) (q (q (q (q (w 0x138469b84ea8b8b 0x10bc21a8b0c8bcb 0x17f6000878e886b 0x252305c2c11235) (w 0x64402844438886 0x188e0a681f08c3f 0x17f2314c9e30bc1 0xab408046478bb2)) (q (w 0x1fa405f86028c9f 0x1ebc014803f1336 0x1e5c3bc87eb0d02 0xcc1cd85d70c36) (w 0x17fc1e4875a8ca3 0xfc099899b0cab 0x1ebc1db8029017a 0x2f6019839b0d02))) (q (q (w 0xa5e14b8af11775 0x23944f18135127d 0xac39c465982a6 0x1e5c3f887bb11ca) (w 0x19643d18be68ce3 0x8fc3388221058a 0x7fc4bb82070812 0x193431f85fb0cba)) (q (w 0x196633486e50bae 0x13ee27d84f50b01 0x6c40ce806f0541 0x994134802b026a) (w 0x54c3dd88e5170a 0xb0c0a78be68cf3 0x1e8c11082c5170a 0x7fc51486790fe2)))) (q (q (q (w 0x7fc33c8a288cfb 0x81c14086708cf3 0x1fb420481ff12ee 0x175c31f85fb0cba) (w 0x17a40a986288ce3 0xaac09a818b17ce 0xbec14182810626 0x88427d81790cfa)) (q (w 0xe2c1f5828a8c53 0xb4438b83b100fe 0x1e5c2608d310302 0x14a0c0c7f90fda) (w 0x266c3f483c90782 0xc14415803f0052 0xe6c3cb852f04c2 0x160c28f8b6a80a7))) (q (q (w 0x10a419083cb0a1e 0x193413580830856 0xa2e33489b50bae 0xe2c25883eb0875) (w 0x1fa41e283c10762 0xc1401f899b17b6 0x113c029828b04be 0x60413f82850e6e)) (q (w 0x1de40e486510826 0x191c3fc87eb0fda 0x193a029c7f10bfa 0x6dc16185e90f36) (w 0x186c2608d310ae6 0x19a437284fb0bae 0x1e6c41541818442 0xb1414585e904c2)))))) (q (q (q (q (q (w 0x1d3c05e891b089e 0x9fc14282810f7a 0x21b40e482070302 0x20dc3c887ab10a2) (w 0x19342fc86e509f6 0x175c334865d0c36 0x191c2fe852f0bf6 0x2682029c0530442)) (q (w 0x1e443d58d410092 0x1bec48a8207058a 0x175c30d85fb0cba 0x60648a8790817b) (w 0x113c14541b78392 0x1d3c0a9828b8066 0x28bc13f886d0cb2 0x17ec32e8409122a))) (q (q (w 0x88433486e509f6 0x14bc02986710717 0x152a029c6470bfa 0x2014565818906b2) (w 0x3143c18ba91166 0x5e45be83d3078e 0x367a062c221003e 0x153c0e88acb08fe)) (q (w 0x6240598547039e 0x7c16488b312f2 0x13bc323807d0442 0x1974314405380a6) (w 0x17e4326863f0bf6 0x73e33486e50bae 0x74635f83d706a5 0xd4e2f885e90bc2)))) (q (q (q (w 0x14e2fe85dd00a5 0x35046ac82ad1055 0x1b9427d88370f22 0x8842eb86690c36) (w 0x278c18985e0855b 0x4a401943c793ea 0xfae35b85f7099a 0x14fc46283591001)) (q (w 0xf141e088d7075a 0x1fa403f84b1090a 0x1e5c02983eb17b6 0x1fe435b86a70fda) (w 0x197410386f90c8e 0x1fac3bc8bb50bf6 0x10a65bd89e487d7 0xcc04180350e9d))) (q (q (w 0x213401f882b1b36 0x1e446a08d591086 0x186c029825b0c8e 0xa432a40358bae) (w 0x2b8c1648305088e 0x87c51d85fb0cba 0xa046e1813704be 0x2b2457181bb02e2)) (q (w 0xe6c38280350592 0x19741f586470a5e 0x175c2fc85fb0df2 0x1db42cf85fe8877) (w 0x30418286f90376 0x17ec32e8ae3088e 0x87c12f81370592 0x175c2fc82811b86))))) (q (q (q (q (w 0x19745718ac902e2 0xb242fd86f90376 0x4de2978d8f1742 0x4da12fc0ab1741) (w 0x4de1f586470876 0x1fc43bc8325065d 0x191c0df805304b6 0x2aa192c1370bae)) (q (w 0x6040438915006a 0x96c09b81bf064a 0x17f42ee80530c8e 0x21e2b88786806b) (w 0x24ba02cc0591209 0x1c3455d895b043e 0x1e7c3c180930eb6 0x4de16485d70bf2))) (q (q (w 0x45c2e08719052d 0x1fc46f8459026e 0x24146db8b7d00ba 0x191c2db807d003e) (w 0xe6c0bc81070bfa 0xbf202cc03500b2 0x156423f866f14c2 0x16542d085c70b92)) (q (w 0x1c0a09bc1bb08be 0x4dc2c882170062 0x1ac41e183cb07da 0xb246d487830126) (w 0x17ec37c852f08be 0xc9c2db80d7003e 0x26d467b87e70046 0x10f2018c1790cd2)))) (q (q (q (w 0x17bc285869f0a42 0x2aec22683cd0096 0x1c3416986b10786 0x36a43c180930eb6) (w 0xc9c3f3803116fa 0x7c6db8cf7013e 0x14c323802300fa 0x17e430d803502f2)) (q (w 0x1adc35386990bae 0x1642fe8669136a 0x10e427084288063 0x18ac30f87ba8097) (w 0x17408b877303fe 0x5e40a989e3120a 0x62c141852480b3 0x18ac514870d0322))) (q (q (w 0xb240dd80590f06 0xd0467b804b16fa 0x8c03e801f02a6 0xd40bc80530c8e) (w 0x18fc2fd86f90cba 0x26d42eb85f90c9a 0x17f42ee80310cd2 0xd600d8c168063)) (q (w 0x19a437284fb0701 0x24c173404b8442 0x1f9c3c8886d00a7 0x325a02cc669136a) (w 0x1e443a7828501da 0x182204fc5fb0cba 0xc4c04880cb0006 0x175c2fc84db0e06)))))))) (q (q (q (q (q (q (q (w 0xc4042878e8007 0x5b4099859c810b 0x34c45c282c50586 0x13ec2eb864d13a2) (w 0x32e11086690dca 0x2432076c37314dd 0x199c32685f903ae 0x175c3c881378592)) (q (w 0xb142ae892282db 0x13ac0c28a2c8317 0x5de0bb814a8323 0x96c0cb8d1105e1) (w 0x22da0cbc0850062 0x19a437285810c5a 0x87e2ec808483af 0x1de43f580eb0fc9))) (q (q (w 0x1eac1418be6852f 0xaac41b82c50196 0x14bc14b822109f6 0x17e410f80310a0a) (w 0x1c1433486e50bae 0x11540a582390312 0xcc10f80311862 0x88445942e7810a)) (q (w 0x624173807d003e 0x30c42b584250902 0x1202173c031043e 0xb9c1b88a110742) (w 0x2cc4bf42e78062 0x1b941108d830b0a 0x7243bc42f18cd2 0x144c21342fd8fd6)))) (q (q (q (w 0x9fc2ca83cb0b72 0x88449885810b0a 0x1b942eb864d09c2 0xb9c30e83258cd2) (w 0x110416b808310f6 0x4a216bc031010a 0x624178877900fa 0x175c30d83730a92)) (q (w 0xa5e03e82968253 0x20dc3c880eb10a1 0x13ec10f852f0096 0x19a437282970442) (w 0x6242a182f081d7 0x188c13542f189c2 0x25e418981548683 0xeec3c182c90126))) (q (q (w 0x884075801f19ee 0x87c0188505052e 0x4a42eb85f90c9a 0x69c2a440eb89c2) (w 0x6dc0df412986e6 0x1e7c0268136834f 0x69c00f8cf70776 0x8842c284fb07ae)) (q (w 0x17e4270821f052e 0x4a433486e50bae 0x3ae01982e701d6 0x3aa094c3bb1029) (w 0x69e10f856b05ae 0x69c1b888d101d5 0xbc430e40eb8062 0xdc4173854901d6))))) (q (q (q (q (w 0x88417e40eb834e 0xf2c33486e50b0a 0xe3c57c80071616 0xb9c270803101d6) (w 0xccc3f440eb834e 0xab20d3c7eb0ff2 0x2df20dbc21f0a5e 0x6dc2bc82978bca)) (q (w 0xab633486e50062 0x16542dc8513074d 0x138422c829903ae 0xd6425e85450e6e) (w 0x1fac3f481a707a6 0x3ac35b8699055a 0x21ec019821f0ad6 0xc920d3c0850062))) (q (q (w 0x16141e5844118fa 0x19a4372822109c2 0xf4c41b884283af 0x13842c281d70066) (w 0x13ec10f80310a5e 0x21411086690dca 0x3ac30e821f1a72 0xa5c06241d7834e)) (q (w 0x31633486e502f2 0x87c07582978062 0x69e0d381d70c3a 0x69c1d881b717ad) (w 0x69c1d8890501d6 0x13ec41b8d9c834f 0x884334804b0dca 0x87c297861d0097)))) (q (q (q (w 0x187410f829683af 0x3ac0d381d7052f 0x1de40cb87ca834f 0xc4282825b0fd2) (w 0x1b9427d80bc832f 0x65c110821f0cd2 0xa0409840bd8736 0x1eac2048977040e)) (q (w 0x1f2098c22109f6 0x31610f8031018a 0x245409840bd817a 0xc4282852f0c3a) (w 0x1b942fd865d043e 0x69c06280bd0cd2 0xdcc2d240c581d6 0x1de2098c03101d7))) (q (q (w 0x2f5c1d8887b0f96 0xc4282825b0fd2 0x65e098839b010a 0x4c60cb8131036d) (w 0x248c41485bf15a1 0x1b6431f86e50c5e 0x17ec2eb86690bd2 0x7fc4bb82810506)) (q (w 0x1e5c3f687f90812 0x87c01885050a5e 0x2c6c1218032832f 0x6b421c84e1032e) (w 0xc409880bd018a 0x10e427081970302 0x6b410f8131017a 0x14bc0254131818a)))))) (q (q (q (q (q (w 0x4c430e8ceb122a 0x21fc428404b843e 0x14bc30e804b108a 0x1712025c131043e) (w 0x1f41108da5098a 0x3ae018804b01d6 0x23ca098c54f1245 0xc01782810506)) (q (w 0x1e1416488b30e06 0x5e4297801f0ee6 0x47608b811d08be 0x13ec155813506a5) (w 0xbec14082830626 0x19a40b685f90dca 0x14bc08b811d0bae 0x337a08ec22102f2))) (q (q (w 0x18bc1db86c102de 0x5e4297819b0f06 0x5b6422879f0442 0xa0c02685f103a1) (w 0x1b940b68a290502 0xbc32e864d0bf2 0x17ec2eb86690e06 0x214440982c91166)) (q (w 0x88408e879f108a 0x87c282852f0c3a 0x12c0bc80c5035a 0x7b2026c0eb0062) (w 0x684482857d00fe 0x13405e804b018a 0x13414b804a817b 0x12e04285dd017a)))) (q (q (q (w 0x248a026c4eb0af1 0xf1436c8431118a 0x12c416882d50506 0x7fc4bb84090bf6) (w 0x14143cb87f90fd2 0x2f601880850bb2 0x81c1e082c30315 0x218c0ff89770812)) (q (w 0x17ec36c865d0f56 0x6fc05e80c5922a 0x1c1402680130066 0x2142ec85050a5e) (w 0x187405ec04b0062 0x2b240f984ce81d7 0x3ac2ec84eb1b1e 0x2f40258031010a))) (q (q (w 0x6fc0628bb481d7 0x141429780bd01d6 0x177401880850bb2 0x62437b40bd810a) (w 0xba401389f71712 0x12c08384eb0bb2 0x175c326825b0062 0x2df2013c085017a)) (q (w 0x175c2fc802715ce 0x36dc00f8ae90592 0x17642978233120a 0x214025800709d6) (w 0x177405e807d0062 0xa045754027810a 0x14dc0c4855501d2 0xa41d68359138e))))) (q (q (q (q (w 0x24c3d78681007e 0x302c3f98779040e 0x186c2fd865d0fda 0x9c68386cd0bae) (w 0x2b32018ca8f0066 0x116c2cc818f078a 0x1e0c4b58a4f0f22 0x63c1f8404b8f12)) (q (w 0xa0437489a109c6 0x1b043cd80c102aa 0x186c04987af0d02 0x341c36685d70c9a) (w 0x19a4372822109f6 0x197415482070096 0x13ec68386cd0bf6 0x87433486e50442))) (q (q (w 0x2a3c01980310c8e 0xfbc5a34031804e 0x2b2c13c858506ba 0x2144409896f0a6a) (w 0xa8c163879f0d52 0x117c68386cd04b6 0x19a4372822109f6 0x18743238ba1004e)) (q (w 0xc430e8647043a 0x1fc51c404b804e 0x12c018825e810b 0xe5c06080608063) (w 0x193404983b70266 0x12e11081790bae 0xb2416582ff0005 0x63c2cc804b0ee6)))) (q (q (q (w 0x160469b8d070d9a 0x138c2c283d709f6 0x5e411086690dca 0x1862ec811a8097) (w 0x369406b804b003e 0xc46c6802300fa 0x336c4254031804e 0x2f6271840c8097)) (q (w 0xc2062c5d91105 0xb4462140e98bb6 0x4762ee800081d7 0x5b63c882c9108d) (w 0x177401bc027006d 0x1baa018c0e90062 0x3a61c686210446 0x1bec140862b0362))) (q (q (w 0x1fcc20481530a46 0x1fb43f88c0b154a 0x17ec32e825b0f2e 0x1b944da85d70c7e) (w 0x5be01880270cd2 0x19640a9827f0515 0x1974433867d0e92 0x88427d864d0bf6)) (q (w 0x19a4018816f0dca 0x21c401385d70c7e 0xc42fd865d145e 0xbe45c2418b804e) (w 0x88448981531bae 0x63c2ec886a831f 0x193431f816f0316 0x5be2dd80310bae))))))) (q (q (q (q (q (q (w 0xe342c2823d116d 0x148c048862b0832 0x1fcc18f81530cae 0x1fb43f88c0b154a) (w 0x26d42eb863f04b6 0xc401386690dca 0x16ec0e780308317 0x65e0b781790316)) (q (w 0x64c0c78dc10e59 0x5bc0bc818b032e 0x175c326863f04b6 0xea43f2416f8062) (w 0xc841ac83a3007e 0x54c32b86a1159e 0x1fc460587f30ff2 0x19a44da85d70c7e))) (q (q (w 0xc40138d070d9a 0xe2c438418b82de 0x62c0b78031004e 0x64c0c78236832f) (w 0xf1c0bc418f8442 0x65c09b82c902a6 0x63c3d2887310ce 0x5bc0c5822109f6)) (q (w 0x19342fc86e50062 0x9c2eb86690c7e 0x1a0406081548063 0x17643fb41378126) (w 0x55e0ab878e82ab 0x25445b1807f17d9 0x55a0b7c89d100e 0x18720c5c0310bb2)))) (q (q (q (w 0xc401384f10af2 0x63bc80010bba 0x167c101831315f9 0x214440982cb0592) (w 0x175c2fc81c90f3e 0x19a4372822109f6 0x63e14182811742 0x2b24459807f09d1)) (q (w 0xcc09b879102da 0x13c412d818f02de 0x193430d85fb0cba 0x9c10e82210bae) (w 0x141406582850316 0x55c2ee80310002 0x2a7403e40018062 0xc22f8a0e8197))) (q (q (w 0x166416582ff0d82 0x175c3268179137e 0x35c33486e509f6 0x22cc09a82c91b4a) (w 0x9c6c68221003e 0x600080cb0316 0xe2ee81570061 0xf1453d40018002)) (q (w 0x25dc6af828105aa 0x1fcc3fc855111e2 0x1b6432e85050f2e 0x6fc01380310bf6) (w 0x21ca018c0010316 0x13ec1548915051a 0x60433486e50442 0x9c000818b0062))))) (q (q (q (q (w 0x32e09a84748063 0x248a018c0030061 0xf9a09bc55105aa 0x129c69d80f10806) (w 0x2440a7856c82af 0x1cb431582c3058a 0x64c55989130052 0x13ec31f8d8d04aa)) (q (w 0x175c11086690dca 0x5b60ff8179004e 0x5be54e807d0061 0x18fc065816d0061) (w 0xc0b780010bae 0x158c1fa859a8003 0xf14511400392c6 0xb4451a86ef0006))) (q (q (w 0x1fb43cb87eb07b6 0x17ec32e8207153a 0x401387f30ff2 0x23449f403182aa) (w 0xb5436c892282ab 0x10244bb85fb0502 0x14fc2b1416d83fe 0xf0414186f91446)) (q (w 0x10244bb85fb078a 0x1f4018416f8aa2 0x120c1044031953a 0x113c44e418183e6) (w 0x63e32385de8317 0x128422983e10821 0x33e208ac1150b42 0x350402082cd0eaa)))) (q (q (q (w 0x9342278d591086 0x13b4000818f04b6 0x218c3d585d70c36 0x9c3238031013e) (w 0x24c15286808083 0x402080330f5e 0x1eac43685d70c36 0xca020c6470062)) (q (w 0x208422f824d00b2 0x412d80410156 0x10601384ed0c8e 0x80c4c388f3107d) (w 0x2b242eb85f90552 0xa0437c82c90376 0x17ec32e8ae30506 0x2b8c22380c10157))) (q (q (w 0xc400080410592 0x9c32385fb0cba 0x2a22020c6470f22 0x15bc35f886704ba) (w 0x1e1c59189870626 0x175c2fc82a90156 0x6ec5648669136a 0x2b8c14086f90592)) (q (w 0x402085fb0cba 0x10601386470062 0xcc42681151ac1 0xb1c04f818b0ee2) (w 0xc4000825b0392 0x175c30d8041031e 0x10632387910c8e 0x6ec56482a9010d)))))) (q (q (q (q (q (w 0xa0416485fb0df2 0x9c323800113a2 0x280c01880410592 0x9c32380310002) (w 0x21cc6eb886c8083 0x175c31f81ff122a 0x9c02086470062 0xa40638cfe810f)) (q (w 0x97427387070a7a 0x17a4315867b0c4a 0x218c6ad8903027a 0xb0c162828310e6) (w 0x245431f86cd0776 0x341c15489770812 0x191c01880010bae 0x7fc0438505004e))) (q (q (w 0xfc4e540878082 0xce43a78791075e 0x21c0df409f8316 0x2932020c6470082) (w 0x363400f82c909aa 0x8643608782810f 0x1aa44288ac10502 0x1934043879f108a)) (q (w 0x191c0bc8d8d0bae 0x10401380010062 0x177401b85db0003 0x7d447240018002) (w 0x7e42f54027831a 0x34c4132826905a2 0x19342fd865d0606 0x121422d40318bae)))) (q (q (q (w 0x1f243e987e10fa2 0xe1c38a40378002 0xda020c3730792 0x43e980410bb2) (w 0x2ec2fe40418bfa 0x1f02020c041010f 0x37540a140ab80fe 0xdc08882c90192)) (q (w 0x1e543bb86470fc2 0x1be45f587db0faa 0x43e487d91112 0x1b3433486e5136a) (w 0x10604380411a0e 0x2ad4323899b006d 0x432387e10082 0x2ec00087d30f5a))) (q (q (w 0x2ac4cd40378bfa 0x116c06a89be8083 0x17643f082c91592 0x1f543ca80410fb6) (w 0x1f2c3e840418fa6 0x15c3bb889d0082 0x17f41cd80010f92 0x17f405d80370a0a)) (q (w 0x191c55a87e08083 0x401b8041009a 0x840774037810e 0x47401bc001006e) (w 0xe0c020c0010eee 0xbcc0204037806e 0x24546854037806e 0x407787c90bfa))))) (q (q (q (q (w 0xde2fe80bb006e 0x24ec020c53f0835 0x1b6c1e283c10d6a 0x102026c5750dc2) (w 0x10635986f90782 0x2e82043c23f026d 0x45d240898112 0xdc04440ab806e)) (q (w 0x17742fe40898156 0x25c05b40898112 0x3bc6db80ab852a 0x3062fe80890002) (w 0x2df2063cc8d173d 0x1c0c059846708fa 0xf2c2ec801f0592 0x9d404182170786))) (q (q (w 0xc9c6db829504f6 0x19a064c35902f2 0x7fc01b8cf7114a 0x3540a680c881ab) (w 0x24ac34580c1018e 0x33dc03e80230d96 0x404480ef02f2 0x17f42ee80370bfa)) (q (w 0x3bc65b8db6806f 0x2242fe80370002 0x2082000c5fd0bba 0xde409875d12ce) (w 0x153203ec29f0001 0x213c4408001034a 0xdcc02d81fa8113 0x2672060c001034a)))) (q (q (q (w 0x31e000869700aa 0x1a5c064c05512e5 0x363a06ac0010182 0x33c0f9840b060e) (w 0x17640d280d50766 0x22600080c10112 0x241406780550d2d 0x22600080890b6e)) (q (w 0x24a432d85650ba9 0xb844a284a71a76 0x226a060c001019e 0x16a423f8563085e) (w 0x33b44e882c10572 0x24a424f8713012a 0x249c43840d58002 0x3544358a6f06b2))) (q (q (w 0x40c489290aca 0xf24307892681ab 0x1e543ec87db011e 0x1e3c34081011056) (w 0x3540598a8f0066 0x175c30d81890736 0x2c7206ac84f0112 0x25142538d3b155a)) (q (w 0x406782e11b42 0x85c2e984788223 0x44e3836906b2 0x225c35d4115817a) (w 0x1f7c080882b0746 0x175c30d881f0f1e 0x103427189c70002 0x62408a80b3056a))))))))) (q (q (q (q (q (q (q (q (w 0x354025884f0002 0x30408840d58112 0x30604480d51b4a 0x306060854d1105) (w 0x356435845d10f1 0x45642486a90a0d 0x1eba060c0c10bbd 0x11741ac87e11172)) (q (w 0x103208ec033124e 0x209bcceb08ba 0x1fc54d41439492 0x3020c7c3ad007e) (w 0x1c6469a41938bb2 0xdb40928b290422 0xfc6b383ad0532 0xcc04987af062e))) (q (q (w 0x67c2eb861b151e 0x496000878b0fb6 0x257c3b58b2b1235 0x1be443988d9024a) (w 0x15444d641258bf6 0x4743ec886d0f5e 0x1b2c4d185d70c36 0x11743c8411d8066)) (q (w 0x4720cdc789032f 0x4940cd8189151e 0x64c0c480c10112 0x45608a884a823b) (w 0x3634011845d003d 0x2240c98115023a 0x8ac000411d8312 0x66e1178000824b)))) (q (q (q (w 0x20d0c2db0001 0x69400041a38346 0x33e0678000834b 0x20d3c2b50001) (w 0xaec00041ad856e 0x6ee15e8000836f 0x20dfc2b90001 0xafc00041c985c2)) (q (w 0x67603e819c839f 0x20e8c07d0449 0x67c00041d78462 0x7b61598000833f) (w 0x2104c2dd0001 0x23f4000421991c2 0x87e5c58000843b 0x662110c9650001))) (q (q (w 0xf44000419980fa 0x8ae03e8aae844b 0x2117c3dd0001 0x300c000423187d2) (w 0x8de5a280008467 0x2121c98b0001 0x904000424d8a02 0x95603e8aea8483)) (q (w 0x212dc8ef0001 0x275c000425f939a 0x9e603e882884eb 0x213dc9df0001) (w 0x1f4303428b93da 0x33603e80cc851b 0x214bc4370001 0x285c000429f9a5e))))) (q (q (q (q (w 0xa9622580008547 0x2154c4610001 0x276c00042ab98a6 0xace50f8000855b) (w 0x215ac4970001 0x1f5c00042b7895a 0xaee3f780008573 0x215ec4b30001)) (q (w 0x28ac00042bf896a 0x39607280008587 0x2162c5a70001 0x158400042c7928a) (w 0xb2e41280008593 0xb3a166c7210001 0x9bc00042cf80fa 0x93e127800084df))) (q (q (w 0x216bca5d0001 0x74c00042db94be 0xb76538800083a7 0x20eac1d50001) (w 0x139400042e18996 0x926124800085cf 0x2139c2730001 0x18c00041cd839a)) (q (w 0x3ce079800080c7 0x2174c72f0001 0x14cc00042f18a62 0xbd617a800085e7) (w 0x217ccb430001 0x29400042df85be 0xbf603e85ce814b 0x2181c6270001)))) (q (q (q (w 0x1014000430793c2 0xc7e2bd80008627 0x2192c5030001 0xc3400043338c2a) (w 0x17e02f8000861b 0x1b5a1a9c6970001 0x1f4175435d80fa 0xda638d800085d7)) (q (w 0x21c0c80b0001 0x1f455f40018382 0x1b603e806c8383 0xca2114c07d0451) (w 0x1f4197432980fa 0x3ae03e80ea865f 0x12a018c07d0061 0x45203ec11d0112))) (q (q (w 0x22403e8193026e 0x52a03ec11d0312 0x6c448d411d8726 0x2fac2c24193835e) (w 0x1be046806f00e2 0x1c601581930331 0x4720c9c0cf0285 0xfc118c2f90462)) (q (w 0xbe634087af0166 0x1f6c3ab849318e1 0xcc17c87d30fc2 0x17ec37c8193151e) (w 0x1f42ec85d70c36 0x7ea0c9c0890182 0x1c44350807f06b2 0x1e443c583c909c6)))))) (q (q (q (q (q (w 0x268c0c987890f06 0x30403e85d90d96 0x1c409b41938112 0x16d455c407199b6) (w 0x176403888510ec6 0x186c080803f019e 0x2cc415806f0bae 0x2e8433486e50286)) (q (w 0x224060807d0326 0x33c27182e880e3 0x36346d28023003e 0x268c06085d900e2) (w 0x2242fd86cb0df2 0x27cc2c485d480e3 0xb1c25389291a76 0x2a7a03ec0cf0392))) (q (q (w 0xb3a060c9990b9a 0x1dbc4e082071a66 0x19742eb8093062e 0x154c2aa87df0bf6) (w 0x32544e3853b09ea 0x304019818f06b2 0x1b2c4d185d70c36 0xcc34087de8183)) (q (w 0x30405981a70fea 0x1f40c484ed10e2 0x1e3c42785d70c36 0x21e2060c08900e2) (w 0x177a09bc87113f6 0x2fbc10840c18182 0x14ea0c7c3ad06da 0x63c1ac884b0d52)))) (q (q (q (w 0x62436589a3075a 0x12fc10685d90ad2 0x304110814b00b6 0x67c038808909da) (w 0x1fd40d3834e8183 0x1e3c0498ac4831f 0x64e019845f174a 0x25cc163c20d0985)) (q (w 0x3040c78192859f 0x64e04484ed00e2 0x204c428806d0d01 0x1e0c42488450f3e) (w 0x14241d1881880db 0x336c2a882e90a76 0xf2c1e18c2306ba 0x1a043d780b306ee))) (q (q (w 0x186c2fd86f90126 0x2eac36589a30bae 0x1b43e942e9974a 0x6242eb861b05d2) (w 0x13b42ec818f0066 0x1c404480c10326 0x8c2060c54d00db 0x304062418f80b6)) (q (w 0x7a601f81e88327 0x10bc17183bb006d 0x2cc06789891496 0x13b409688ad069e) (w 0x64c06080710112 0x1ebc0f4826a806f 0x4b6326861b0126 0x1e2a0f4c2c11265))))) (q (q (q (q (w 0x1dcc3c2879107b6 0x1f841ed87da85c7 0xb8c09687950faa 0x73c160821703d2) (w 0x2d43ab412d836e 0x7a63ca87d50fc2 0x33c0f486811755 0x1974019812d0166)) (q (w 0x4b62eb861b0bf6 0x21243cf80531025 0x117c09687d30f06 0x3040c980370066) (w 0xde038808900da 0x177c2db807d046d 0x14e044803700e2 0x2a52036c0cf0815))) (q (q (w 0x74c19383770126 0x24140118cf7019e 0x22407781790b6e 0x61a029c053006e) (w 0xd64387852b02b6 0x154436589a30a76 0x33c14c820d004a 0x7c2db8db7120a)) (q (w 0x6240cf814b0bb2 0x52a012c2211b1a 0x33c0db8209079e 0x88401285b7120a) (w 0x13b4038803700a6 0x2a3c03140258112 0x85c05e8584806f 0x286c1bb83fb0796)))) (q (q (q (w 0x2eaa029c6690dca 0x69c13e80831056 0x59402580530166 0x14e1dd82c48097) (w 0x22401b884f0096 0x404434404b804a 0x175c30d803f00aa 0x1f606481f080e3)) (q (w 0x94025854d02ca 0x12c0cf830c8097 0x39c4b94089804a 0x22405d830d02ca) (w 0x1532025c0250096 0x46c02540898312 0x940258db70156 0x1e1405a8790804b))) (q (q (w 0x12e340840b0ee6 0x16c594870b0421 0x2d65fe886a8157 0x7a205dc66703c9) (w 0x2e742eb861b0096 0xaf2025c5d70176 0x2ee27782b50ba2 0x2f602d85e30a29)) (q (w 0x92c4c6842f1249 0x6fc19d82350066 0x78c48d827f0582 0x1adc34c86670fba) (w 0xebc19081f30bae 0x30601280bd03ce 0x36940e484af0149 0x79c60980c1020e))))))) (q (q (q (q (q (q (w 0x153401280bb017a 0x2db434789bc8177 0x2ec44140c1802e 0x11743f040bb8bbe) (w 0x2e406d40c98fb2 0xb040e4876f090e 0x239a05cc7a910be 0x210405c82a5058e)) (q (w 0xb1c15240b98f1e 0x36e6d289050392 0x36c01280b9109d 0x43205cc5df0176) (w 0xca05dc189034a 0x1e3c4158a8f1b9e 0x2e608d80b90166 0xcc01f80c103e1))) (q (q (w 0x175c30d891d0202 0x220a060c6b70d4e 0x2edc68240b98172 0xcc35b882b0d4e) (w 0xf4c3ce84c681b7 0x10cc1d783210786 0x1ebc1c2803f0052 0x10042eb861b0126)) (q (w 0x180a073c6690dca 0x404016808f0f2a 0xcc06d83950d02 0x2e2016c5d70c36) (w 0x1fc44640db8bb2 0x1a840c4835903f6 0x20f442184e308ba 0xb9c36589a31076)))) (q (q (q (w 0x1904367412d89de 0x10c411e81d106be 0x1a74350857f0866 0x1f6c5f587e10e02) (w 0x200c1e980e7017e 0x2a3c0198401005a 0x1b2c4d1839b025a 0x13bc17386690dca)) (q (w 0x25ac0428536805b 0x1e443c58bd5117e 0xb9c36589a30f12 0x36c012802d09de) (w 0xd645038586805b 0x26040fd80331a0a 0x253c30d8101007e 0x69468385d71056))) (q (q (w 0x1fc1708104810b 0x63c0598085117e 0x21606d8025034a 0x3582073c2c71119) (w 0x77c4ff4105858e 0x7cc1e1837d0266 0x2f4190837906ba 0x1ebc01f83af075a)) (q (w 0x1b642eb861b0126 0x154429f412d8bf6 0x56e3ea87db0782 0x56c34080c30259) (w 0x41425884850866 0x175c49d861b01ce 0x52c54780331a0e 0x39e2768221033e))))) (q (q (q (q (w 0xf041e2893b0a7d 0x1e445ea8d070ac6 0x153407387851752 0x2e4012802d010a) (w 0x353c540402d81b6 0x2c82073c3bb010b 0x9142cb82550a46 0x354c45d84e30362)) (q (w 0xf0440c8d4f1036 0x13bc17381290776 0x1b2c36185fb0df2 0x89c082c0c3090a) (w 0xe7c2ff412d8826 0x1ebc05f80c308d2 0x4b4019891d07a6 0xf241a480e7026a))) (q (q (w 0x33ac1578be1090a 0x286430d86b30d4e 0xb9c2eb85fb0d6e 0x31a073c4ef1756) (w 0x2f8411383bb0166 0xb8421540c799d6 0xb4063412d9146 0xda2063c02501b6)) (q (w 0x286406380330ff6 0xfc1a940c7805a 0x40e1ca81030166 0xeec1e08d4f0a7d) (w 0x33ac48b84850692 0x1be4359812917c2 0x10fc40841298bf6 0x2eac063812882b7)))) (q (q (q (w 0x9406d802d01ce 0xec401a811c805b 0xd62e081a500fe 0xb60168117063d) (w 0x2d8c1308b7b0855 0x40c07280330106 0x199c30d86c306d2 0xb9c27085d70d96)) (q (w 0x1e0c3e980b90bb2 0x402063c02d1092 0x3ac01f89b108ca 0x6241ac836503f6) (w 0x212c42281150a6a 0x234c34040db90a2 0xb541688033027a 0x214406d83db151e))) (q (q (w 0x21143c180b90bb2 0x186c42588350f3e 0x1b2c4d185fb0df2 0x31c2eb8667040e) (w 0x36e01687d3004a 0x214408680eb07b5 0xec0e0896f0bb2 0x36c4098c7908a2)) (q (w 0x199c30d89a3040e 0x31c42585d70d96 0x21143c187d30172 0x9401688350f3e) (w 0x369401a8904818f 0x31c08380b91b6e 0x320c10681ea806b 0xf2c288827b029a)))))) (q (q (q (q (q (w 0x13bc36583c30d86 0x176419382e709c2 0x241401a85c11026 0x24c42480b9034a) (w 0x1f4c3c180c702f2 0xf4c13d4035805a 0xb1c1e1820f0296 0xebc190800b002a)) (q (w 0x1fe0bc807f052e 0x16c41a483b5189d 0x31e419389ab11f6 0x36dc482807f1026) (w 0x5e404980351096 0x21143cf8835018e 0xb43e987831092 0x892016c0250172))) (q (q (w 0xdc016403589de 0x2e6427888100ff 0xb9a063c3fb0399 0x2cc0dd40db8bb2) (w 0x412072c1890582 0x20840428227078a 0x2eac5f083bb0826 0x354c072846a81cf)) (q (w 0x291c4ac8085042e 0x1a9c37283bb101e 0x19a40738be10df2 0x942ec85fb0d6e) (w 0x2e427780db00fe 0x39e27181c081cb 0xc9c1e983610b61 0x8c5be8cf7063e)))) (q (q (q (w 0x39a075c1791b1a 0x1b2c2fb89a308a2 0x31e440986b70076 0x1e0c42488351096) (w 0x36c03f80eb01ca 0xee05c802509de 0x14a03fc03f0b69 0x2462029c02d0076)) (q (w 0x197c30981e500fe 0x102c05982c1091a 0xadc12d805f0002 0x60eb81a50bb2) (w 0x20d400084ed018d 0x75c01280530f06 0x601680b90076 0x75c00083d51b6d))) (q (q (w 0x21c2000c02d0076 0x6942ed802581aa 0xb600081430312 0x11da01dc5db1159) (w 0x2ac029c49907c2 0xf8c545407f8002 0x162c18140ab8002 0x7ac0e3824905ce)) (q (w 0xadc15a85db001e 0x3e00081a506a6 0x6fc05cc2570b1d 0x3c2ed84ed00a6) (w 0x1f82029c02d0002 0x1666a7855100b2 0x21e423c847f0a7d 0x14ec1ac837f0692))))) (q (q (q (q (w 0x21c45f481df00b2 0x1b6437c86991346 0x117c2fd86b70d96 0x66c0a5841d03e6) (w 0x6241bb83cb00a6 0xcc00785db033e 0x4016807f0156 0x14e3d783f6801f)) (q (w 0x15435b85f70f1e 0xcc0078059807e 0x3e016807f0156 0xcc00780590461) (w 0x3e016807f0156 0x16627785db05cd 0x1e2a063c5db0001 0x20f206dc789032e))) (q (q (w 0x39641d884308ba 0x62400080590049 0xb040db4025818e 0x39e01282f480b3) (w 0x14a075c24114a9 0x14e01986b70bee 0x1a446c58467026d 0xa409980750bde)) (q (w 0x1a043d7835d0786 0x1a642fb85d70126 0x41636589a30d6e 0xcec0198b0f0f1e) (w 0x402d83af0642 0x694063818901ce 0x476049835c822b 0x47401f814d03dd)))) (q (q (q (w 0x3ac3f041298f5e 0x7b405c40eb8fa2 0xa240088148826f 0x3ac0008415083a) (w 0x4dc15281bf042e 0xdec0c4872307be 0x69427680c7022a 0x4a20a1c00f01ce)) (q (w 0xcc2eb86b70bee 0x624073814301d6 0x3c08a837b018e 0x2f544e440eb834a) (w 0x1e2c3c8877d0f02 0x2b409389708253 0x112404c8b69015b 0x6fc0be817b12f6))) (q (q (w 0x1c8c1ef8137054a 0xa04550409983e6 0x234c10381e51a62 0x77c0ad81331846) (w 0x24c340811d020a 0x7cc58780990066 0x17dc08a812901d6 0x1adc2eb865d0db2)) (q (w 0x3c00080c70bf6 0x694276818901ce 0x3243ed400f85ea 0x1c9c22e87248133) (w 0x4ac04040c99a52 0x20bc22480c90036 0x40441586a30106 0x1a0401986b70bee)))))))) (q (q (q (q (q (q (w 0x176c04c808501b6 0x3182040c6b70bee 0x32627783b3018e 0x94206dc0250a99) (w 0x4ac17283890016 0x20bc0198449103a 0xdbc04181010d02 0x39e080803f0fbe)) (q (w 0x37406c810900f1 0x18040d881b30fbe 0x4d401585e10332 0x39c15982390102) (w 0x4080882b00de 0x17dc2fd860d0166 0x36c33486e50d6e 0x31c20580250192))) (q (q (w 0x1e63c7800f019e 0x30200bc01703e1 0x9400780b3006a 0xd63c7807901b6) (w 0x2cc03cc681161d 0x17dc0008a8f0066 0x206007878f0d6e 0x40c308865d12f5)) (q (w 0x2c3c224878f105e 0xafc0f980f3025a 0x3443c740c18002 0x406080c9961e) (w 0x8ba060c00f0166 0x1e3a068c0050012 0x24c587407980f2 0xcc05980d99056)))) (q (q (q (w 0xd406084ed0076 0xee3c78001001e 0x2c2ed82510b55 0x20bc2248389024e) (w 0x11b2005c82b0106 0x2c3be8781077a 0x164c06983cb161e 0x69c05986b70d4e)) (q (w 0x36606c80328017 0x3640c485db0251 0xec01a84ed0016 0x3c05980810182) (w 0x2e40d6400b8002 0x20bc00b8388806b 0x404041803f161e 0x1adc2fb80011056))) (q (q (w 0x1e3c005800f0166 0x400780b30192 0x3e06785b68017 0x9fc67680e30359) (w 0x53413588b1042e 0x2aec326803f045e 0x24c05981a50bae 0x1e3c0778179020e)) (q (w 0xbc42db80d101e6 0x22406a40178016 0x400b85db10e2 0x163420788dc8077) (w 0x1efc08f820f01e2 0x304c0be820d002a 0x16c05e814b075e 0x16dc3e7819b03da))))) (q (q (q (q (w 0x41c0c7807f033e 0x176c00b84ed000e 0x5601d80010016 0x33c3e781a70a99) (w 0x1c01d80150b6e 0x5600b84ed0016 0x102c04d810b03a5 0x70c520403b819e)) (q (w 0x1a9c01680b30076 0x2c0bc80010d6e 0x2fa2016c017002a 0xf2c26f842f152e) (w 0x41c000849d0606 0x2c00a85b702f2 0x67c163814a802b 0x66c35582f500b7))) (q (q (w 0x2c00380150f9e 0x56016801709da 0x1f3c10b81a70681 0x1e3c0498abb007e) (w 0x16dc06785d70c9a 0x13b401680150166 0x1c0bc80ef002e 0x16f43be400b8016)) (q (w 0x6240db40158f12 0x42ee800a802f 0x31d43c689428017 0xb66a58c8518e6) (w 0x1fe00583830001 0x161201bc0370015 0xfec1e58217016a 0x2ac33486e506ee)))) (q (q (q (w 0x286c15140818016 0x204276800b018e 0x2742040c07f006e 0x7405b408993b2) (w 0x24041fd809d024a 0x26e040800b02ca 0x75c16188f5026d 0x1fc276800b0136)) (q (w 0x8e42b6409b818e 0x5640b88203005a 0x114404489d11236 0x1d9435b85f7033e) (w 0x39404286cb1346 0x10040e182c10312 0x13b40e686690dca 0x5e40b28088805b))) (q (q (w 0x6fc160802d05a6 0x17dc04280e50002 0x62435b86a70d32 0x54276800b039a) (w 0x31c04d84ed039a 0x1fc00580370102 0x934163872a802b 0x73404283bf002a)) (q (w 0x6240cf80c70136 0x2c03f803709da 0x82c12640158102 0x5417a402d841a) (w 0xa8a00ac0010bba 0x13b400580c7004a 0xfc0f8402580fe 0x59435b85f70202)))))) (q (q (w 0x1e3c00a80250166 0xec0e140818016 0x401b878f0102 0x23d401a4015802a) (w 0x2c063801503ae 0x1774012807f09da 0x2e12980018002 0x560f7820d0d55)) (q (w 0x9627886a50001 0x6fc16081811235 0x14e400a40358002 0x16dc0d0814b02ba) (w 0xd4000819f037e 0x15839e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1884206),(1,921065172366525468985052790816),(3,1761313),(5,1695790),(7,14698111009),(9,129208120172658),(10,136351388483630),(11,12617728043),(14,833264898251276334),(15,138553498501153),(16,123159195344929),(17,126458870415393),(18,136355146260526),(19,11142315362309238022189),(22,824257149978943534),(24,20771499876439061652454516574141038624),(25,1753174),(32,8356662276172680365885140278771744),(35,995415378846400626),(37,623989486361047529987066036250),(38,2535583483430250372471697940283424),(40,23575307996200166655909898),(41,64685132227675328348413966),(42,9731956782),(43,119309226369078),(44,11409768509),(45,98967523303470),(47,100616723734642),(48,16980377633),(49,14362992823),(50,68009715026031669142495374),(51,1360113478899384334),(52,972895731307823218),(53,708186330525489717430808944659),(54,14698111004),(55,916146359717950851494646571027),(56,644045536126828570),(59,846818997028947997464743002134),(60,86447346700916523484315674),(62,1008919577638518830),(67,911161651793965471962231078946),(69,117659959230487),(74,968390482010407065),(76,76170960747876111647948842),(79,623997043955466818996756996144),(81,130872971697813208642543630),(82,66497856874319423049252979),(84,1396146123604959254),(86,4564077014998454777294213589680264),(88,12766061198457352970266),(93,76170591758964639826444334),(98,16980377806),(101,20267261987),(102,34457706651298199509360650),(103,14698127515),(108,8301998703547261378586),(111,86446092236734625036361754),(112,4612167954169078341664),(116,33798608166027108118653916651565026572798368481314),(118,8670956120623520366707),(119,12214255649),(122,1360113478899417102),(125,103371459598258596007370779),(127,122414291183437625738649622),(128,1288047087694594062),(134,76170960720874311200276522),(136,9335169514414970069149),(140,3689560502618242146318),(141,16644833313),(143,10201727009),(144,247615512838131851835461591067),(148,9298212975323010908190),(152,911195501532244573910389325858),(156,513468638280433674),(157,1657522581810946093),(158,14905419600110310195234),(159,7859263348731836309649),(163,463901001343295505),(165,12081004712),(168,255045873156951779398740230154),(170,3367548648061371598905736111466753174546931735),(171,626463856463079548295373340787),(175,8302021233648617103513),(179,127005875298350),(180,15503515694),(182,37782916819074484688666656),(183,2535583483127871330081559323885600),(186,127006882013353),(187,101716906573991),(188,704545),(193,1117019716349010086),(194,16644907145),(197,136903627759769),(200,1117021915707416690),(205,12148170866),(206,1342130966025822218),(207,11611234350),(208,12685058205),(209,15772000427),(210,15771983918),(211,12013887643),(212,130869909538296972857040910),(213,156546505979483799592708013790430352367626),(214,12617924778),(219,12617859226),(220,50583642456090),(221,103366039781530),(222,75264635128894884081279129),(225,614087781022193188672991666207),(226,1058470170803470504),(228,16980091037),(229,123708950913169),(231,11946770586),(234,8633923003842873409583),(235,12282388594),(239,24696889392),(240,1360112928808026126),(245,96768433111086),(246,12685041835),(248,93469629595694),(251,5050859798153757661099455020261402),(254,63145348068154889000181905631905849370),(256,69823103431138356519755798),(258,307039356430458417006519058460),(259,175925551767584),(264,14228750536),(265,986402131606552718),(268,100616455241842),(270,12349530226),(271,1135036313881624730),(272,136904365744242),(275,64984374927203939310100506),(276,767557282543071790372944527375),(277,168229104672791),(278,824258247879999602),(281,120960977617053),(282,100067639189619),(283,139102919147677),(285,2535566149851590442963660972441610),(289,12416622746),(291,115461137539186),(295,100615649935474),(297,15503843374),(300,16980230288),(303,101167352037490),(306,1396146674501828646),(307,1121496924475826326),(308,1396146674501730326),(309,1396146124410372118),(310,53199119357155449502834830),(311,136901547188390),(312,103367400792108542871592982),(313,136904835522726),(314,76171477274725678100848754),(316,91284894117780385517895718),(317,136903292002418),(325,139103388999794),(326,3320567071050024763402),(332,136901614207129),(334,8265069139324829958175),(335,103915124400158),(336,164379270201354),(338,846769099258085422),(339,193140409412957761349448032266),(340,128654807089199),(341,120960977551517),(342,100616723710066),(344,111834161457776018038775858),(345,846776797584769139),(348,986388935117963421),(349,12684951709),(353,103366375194738),(354,12281856078),(356,139103993348269),(357,1121523313090568306),(358,16711606441),(359,123159128121390),(361,856757880895007686586643243027),(363,12282093682),(364,71032915316054894205812850),(365,13356163186),(366,1040440377856041074),(367,1139539910623338610),(373,34457595844717575797997599),(374,2914837791066583990303),(375,10551893420373096783894),(377,8523418179786486661166),(378,136350851612718),(379,14508844018487257410486286),(382,1342132619454013450),(384,74962071826276326110314610),(385,123709756686493),(386,17594266599438),(387,1058466873409642653),(388,8523382164185217736858),(389,1058472921126330575),(390,16711606444),(391,1058472921126355058),(392,2332742053813524014039424399884310),(393,93697433009155169958764575),(395,66192267688615845080326166),(396,833266547921584281),(397,119311441690777),(398,1117019716349132998),(402,16711606453),(404,262474420197709230964178378775),(405,1468229558850879559),(406,76473229078271665967931506),(407,1072090532207275337998464704534),(408,1013423726350508177),(409,129208119345198),(410,17614299410440977953203345825040949275),(417,8080367521303252688919),(422,127008157278374),(424,127007083249801),(426,15975272211790069760031),(430,1072090531616979522691956727830),(433,12765556771658379026443),(435,8265105228602035347534),(437,409845160357314579),(443,1053962723422486682),(448,1058445979601313907),(449,129207717257262),(454,32342455257719094366240786),(456,119311374639219),(466,1504245711217672206),(469,113813011087375),(473,11812552750),(481,47834259308566),(492,981902378457251939),(493,37783138202546107224178720),(495,118211795902578),(496,120410819158130),(497,120410953375858),(499,117661972979827),(504,112443752373284640605503538),(509,118209782366254),(511,71334740879529738610385041),(512,1666451723256750181),(515,1040445325590315024),(516,3758481440),(517,1277980),(522,11812397102),(523,128104447197230),(527,1117019716348993582),(528,1540278906820018198),(529,1121523314097201198),(534,113810863341614),(538,113805963763737),(544,136903762043084),(545,7933032308978427805810),(546,571994494771501847447356047391),(554,1121523315976249390),(555,10469253151),(561,436899197472727065),(564,1558296054712647754),(565,12765664863547799822362),(566,1558295504352788506),(567,2213825479221526577166),(573,127008761233577),(576,127008761372718),(577,127005405356078),(583,1040450275608231982),(584,127558852730926),(586,4612167953621134778447),(589,1135033560404377661),(596,7261870192064704909931283600498710),(597,127248593081348227167084566),(600,563003285842886688),(603,14508844000472858901004302),(604,1040454673117921334),(605,128654740119599),(612,34760565381070958293868591),(615,127008761053230),(616,15638143153),(620,2066251526631850164238),(621,30790016974870),(622,1134992876326101023),(627,194621209362531),(629,129208120270962),(630,15705358563),(631,15436898419),(632,15705333875),(633,121510733349021),(638,1117005960439922719),(639,1058472920589369458),(651,1040449723436286066),(662,136355079848104),(672,69520835506110756309753871),(678,13892927534),(683,109416937300595736012742702),(687,1139539912234213546),(689,53332488683552),(691,138554371817644),(699,75264155662188648540119154),(700,127008761307182),(705,63779392602162),(709,124808731189362),(711,134155586650226),(721,136905640812658),(726,113259898847265),(727,53330005327897),(731,1277985),(747,432),(755,218255339962378),(756,14315123789751604543522),(758,222653386473482),(761,3449143),(762,3481969),(763,3514655),(765,413),(770,3449113),(773,12683968544),(776,3383583),(780,3689704624953277808671),(781,3547423),(789,166029410254886),(791,3186987),(794,3350827),(795,1013430327111262322),(797,3579078225697653907481),(799,3547439),(801,16644243489),(804,3383607),(805,247723820377620494),(806,3547447),(809,411078048925822023393198867443441444667426),(817,252227420206399502),(818,1445708812874612768),(819,3547457),(820,420),(821,12618090910408166268950),(822,940910600817609832101204197436),(825,1824012830304206920),(826,1837523629186318408),(827,3318087),(828,6491138687271034080913202864381999),(831,1013430327178428573),(832,10551929453568162258970),(837,3481935),(838,3514703),(842,3449175),(844,3514711),(848,1630371791766306890),(850,136354945843246),(851,3514715),(852,1135035763991093344),(853,16644177953),(859,428),(860,874015892652067958760598134798),(861,517972787932479526),(865,3481959),(868,31738066224962816010682402),(869,424),(870,3416427),(878,12148154512),(882,3449203),(883,66194370657973198062354454),(893,175925887361056),(895,563003285641297949),(896,76170591596771825752129568),(898,15772377295),(900,4243215057748501389391),(910,76171477274744371341582423),(916,2351151),(930,15503999127),(933,4243233078741328805926),(938,14430101649),(943,170160293181962034983775773326484263157778),(954,6714970653592272502815),(957,1117005969499742240),(969,1121523315976560841),(983,10551929453568162258958),(987,15100739608),(988,86441110935733452277014553),(989,463901001410535438),(994,113808983547975),(995,16980033590),(999,1017933376915914866),(1009,68006320514335243818508319),(1021,287),(1022,2028456387322359838346022978994186),(1026,563003285842837578),(1030,517964540790104090),(1041,3506223),(1043,247724370401951767),(1045,17594266632214),(1047,1013393482733314071),(1049,9298122867041077305433),(1066,25841274978329),(1079,4746623644122356301449358861582367),(1082,355810211233259546),(1085,136903627759820),(1088,16644685921),(1089,16644833486),(1090,127008090284185),(1093,1044962120432017454),(1098,2066251526631850197006),(1100,1062978720179241074),(1102,14497276111),(1106,1008919571530637327),(1107,136904298913999),(1109,1058472920455176306),(1111,4317051569790144544820),(1112,11437373169657520111647),(1114,8264934064327935246476),(1116,13893189647),(1120,247723820579020825),(1123,1017933926604423282),(1124,127008761307334),(1129,1824007879146070043),(1135,129206509478030),(1138,11142297321521979711530),(1144,175925618925600),(1149,463918595677175822),(1154,15033565217),(1156,109417084888092659004588074),(1159,9298276030114432434290),(1163,12987070831177367224352),(1165,4026925088),(1169,911156513674562002119505051682),(1173,3481903),(1174,29319661111355401872654367),(1178,127008761258153),(1180,14942425704640249831496),(1181,3416445),(1183,50180385232885341968731617219062284306),(1184,14942074387581001416719),(1188,26391433527334),(1190,9298217486069330952306),(1191,3416411),(1192,127008023109774),(1198,355801964828868625),(1201,68727262240860),(1205,1053905541636317214),(1206,129208187412594),(1209,15034073232),(1211,4026916896),(1220,120411020517490),(1226,136349642858551),(1229,129207314800782),(1233,3481963),(1242,3449191),(1244,37783175096029308653264927),(1248,15052993577442018517068),(1253,247724369865023502),(1257,355810211233259542),(1266,129207314800838),(1271,111230473617524498774097967),(1276,32342566095827116572925966),(1278,113812741644303),(1279,247615514129579597174357114890),(1280,15033401440),(1282,1040449725517127830),(1285,1139539913509396685),(1289,981902930159517811),(1290,10551749296938616569873),(1292,113261912268854),(1293,8634062632476034154611),(1294,11141234737),(1296,12282306713),(1297,309515236545922659105659748386),(1298,1058473471284396146),(1299,13893042359),(1300,175925887434799),(1303,1441182120482701337),(1306,15089999657227509891106),(1307,14497276114),(1310,517963990832963606),(1311,569520124632220564321810636822),(1314,10551893420373029634070),(1317,1121516718168154226),(1318,68726658138172),(1320,8634085116382599127127),(1325,1657393389530578992),(1328,1058466873409683661),(1330,1121520566325100658),(1333,522480784801194034),(1335,986405979695562867),(1337,2028369720335754596056372753874959),(1340,562999986703556637),(1342,120410952818802),(1343,1135020366264647741),(1345,1135036313881903306),(1347,2028466291749552967052931537059858),(1359,990912328974418034),(1363,2072606),(1364,30226244885683268952932362),(1365,12214599734),(1368,391843406298734618),(1373,247715023680618510),(1377,517972787999858726),(1379,1396214294534086694),(1383,166029410222094),(1385,644071375254192175),(1387,93694961001327506592374815),(1389,12618090908207934595091),(1392,1017933376915390515),(1399,103370795438887662946811991),(1401,129758144053347),(1406,2028377149487147582856308617043978),(1413,1040451924875927757),(1415,15100985398),(1418,262473514573395310948597170186),(1419,129207314800785),(1423,127008761372879),(1434,15503843473),(1463,1441220603389673501),(1470,123159932780577),(1472,11031603344631304355874),(1476,9298217483321558515866),(1478,15503999119),(1481,8486511180284925698087),(1482,129207784546474),(1484,8486511180283784847399),(1485,12617969311018801094687),(1487,15033032734),(1488,15034073118),(1490,123159128227894),(1491,32342123373969347006685210),(1492,1135030266030170142),(1493,13825220638),(1509,138555176222816),(1514,128651249950750),(1525,8634112154473641828406),(1532,129208119345182),(1538,136355079987368),(1546,927841582420713487),(1561,13355924648408021327914),(1567,124806650757288),(1571,7859263338288086687922),(1578,1558295504352813130),(1585,16710893598),(1589,1035941169831927838),(1595,8486430115490425069607),(1596,8265123242997524987979),(1600,69518842685763405895426071),(1604,1117019163639275559),(1615,23878056036510077672480790),(1616,1008919572671488015),(1634,136901479940249),(1637,123709554950237),(1642,16980574304),(1646,108202661326189092844003375),(1653,138552290541665),(1654,136351656902713),(1659,123159127375905),(1663,1486237360290619402),(1667,416),(1670,1468229559589126215),(1672,127008023109647),(1688,3758489632),(1695,108203104088588605979025455),(1702,9298086840441269624910),(1703,1135035762783133774),(1704,111230473617514603169456176),(1711,202317388120111),(1714,8043600154838469697559),(1730,1558361475654434842),(1734,128657893703713),(1736,119857237147681),(1746,15033663521),(1753,12322780866295170981919),(1755,15033630753),(1763,981863889644036127),(1764,16979787809),(1766,1843230),(1769,199018786078797),(1770,1612345298024603689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1052012c1a50049 0xd628b833f02ea 0x3f4484895d0e55 0x36436580531346) (w 0x1aac4b985db0252 0x13842c58377006a 0xa9412986a500b6 0x6940f680250336)) (q (w 0xbd400a80010312 0x42408a1a802b 0x1f3201ac1a509e2 0x301201bc7e110de) (w 0x262453e8491082e 0x40401f80188077 0x1adc41585f70106 0xcfc0c2878f0033))) (q (q (w 0x5405981690922 0x2ac43c740538002 0x176c0298033174a 0x14e00580150166) (w 0x4a201dc03b0001 0x124419f81850032 0xec0d2818902d2 0x2c00080150166)) (q (w 0x177a00cc053004a 0x2cc019805300f2 0x5400c86b70bee 0x33dc1ec8c328033) (w 0x1c2ed8d8d16fa 0x1c7c2a885568077 0x21c2029c83d1086 0x242402280531866)))) (q (q (q (w 0x40c487cf09c2 0x2aec36589a3000e 0x6940d381790126 0x268c01d81290166) (w 0x69c0c4800b0d96 0x6400a800f01de 0x1534005c1a5004a 0x9667680708033)) (q (w 0x177c01280ad015d 0x71c18a81ad04b2 0x30fc14d84d10a5a 0x1436e81750a36) (w 0x7c402a800d0022 0x640b486a50766 0x400580150166 0xa6c26880ae802b))) (q (q (w 0x47c36e81750a36 0x1540068011000a 0x41c1d9816903e2 0x160058001002a) (w 0xb4216838312e5 0x13c40d281eb05e6 0x4002841f02ce 0x90c16b801c8017)) (q (w 0x34c2006c16704be 0x14b418a83e5001e 0x287416e851b048e 0x3416b82db003a) (w 0x75c12f827f07f6 0x400281670016 0x2ec36c8d50800b 0x2e0d281f30bf6))))) (q (q (q (q (w 0xf4c41e8a5b1085 0x1b6401b80930786 0x147c19085fb0252 0x147401a803303e6) (w 0x15e424084cf0a32 0x400285d902d2 0x360d284f10312 0x133c01981f30095)) (q (w 0x13c42ec80cf0902 0x342ee80b3034a 0x2a006c0050002 0x15e426785190a3e) (w 0x69427885d902d2 0x1400085dd001a 0x1ec3a280a68017 0x36dc48282990036))) (q (q (w 0x177400581071b4a 0x67c27884550296 0x2e0028001034a 0x85436e81c70565) (w 0x7ac02a80110846 0x14005816903e2 0xcf4167400b8002 0x17740cf814b0846)) (q (w 0x1534006c001000a 0x3c0b4807c801f 0x400285dd001a 0x3e30582a4801b) (w 0x3c0f9848312e5 0x40a085dd04a6 0x3e0058005001a 0xf7c023852707fd)))) (q (q (q (w 0x41bd80050922 0x286413f8354802b 0x43462381290bae 0x123a00cc03307ca) (w 0x124400a85b30dba 0x33c0d681890032 0x159c0cd85dd0342 0x3c12985d9028a)) (q (w 0x14006827b0666 0xca00ac00b0002 0xd341ab40198096 0x844293833706a2) (w 0x7cc24180390732 0xf8423984710032 0x5a400a80d307c6 0x9ec2ee800f0166))) (q (q (w 0x176400681450ace 0x40058333000a 0x36dc0d081bc801f 0x66c2d1800f0b6e) (w 0x1400585dd001a 0x44139888a8017 0x14137828f003a 0x6000800b02ce)) (q (w 0x1caa002c4ef043d 0x2e3c7886b028e 0x18aa006c1dd04d5 0x3e365892b1912) (w 0x18ac07a88e50a81 0x3c000401183fe 0x40200ac189001f 0x25da00cc3050652)))))) (q (q (q (q (q (w 0x6e00a800100b2 0x1e3c00ec11719a9 0x19400540258036 0x43dd803f0c86) (w 0x213c0ff886b020e 0x207a005c1170002 0x21c4005886b0992 0x1e3c08580050816)) (q (w 0x9400d817901de 0x9e2002c001002a 0x560d8800b9702 0x6e0da8b8105f9) (w 0x20ea012c5d90009 0x1c1441582d50242 0x2394008882710da 0x197410389771292))) (q (q (w 0x7fc0ef84090502 0x24ac06585fb0db2 0xb0400b80118d96 0x6ac234402d92ee) (w 0x12141e283c106b2 0x237c3e987d11506 0x12460a8b0f0e0a 0x1f543f08119007e)) (q (w 0x1a9c277802d0f2a 0x18bc0ce402d9046 0xb442f4802b006b 0x81c315806705aa) (w 0x1e440a981ff12ee 0x1dcc3c287890eee 0x1b2c32e892b005a 0x21b2016c52f0bf6)))) (q (q (q (w 0x239201bc867010e 0x32c1608037002e 0x1b640ff89770812 0x5e365892b0bf6) (w 0x1aec01f87c51829 0x1f6c08c86a103ba 0x1f643f08beb0132 0x1b3400b87950faa)) (q (w 0xeac3be40179a0e 0xe7403383590073 0x1aec0ff86a10642 0x1e2c3c8815312d6) (w 0x24ac00b87890eee 0xb468386cb0d9a 0x86c1408264802f 0x40128016805b))) (q (q (w 0x960c481ce802f 0xee00085dd1725 0x9ac31582170049 0x5e404981170076) (w 0x17cc365892b01de 0x318a012c0010cd2 0xac00d85cb09aa 0x18ac03382fb0506)) (q (w 0x54c33c81ff005a 0x1dcc3c287890f22 0x24ec077852f004a 0x24ac2fd865d1a0e) (w 0x433485f30d96 0x1162ee8d8c804b 0x9ac1418223071a 0xec458802d0c56))))) (q (q (q (q (w 0x24c0ff811703be 0x1b6407781790002 0x17cc365892b0bf6 0x27f4635403b8cd2) (w 0x7fc35080670642 0x1e444b581530d76 0x9401d87890f16 0x1b2c366892b0bb2)) (q (w 0x3bc0bc80011a0e 0x55a002c005002e 0x13dc1c640178392 0x6403781f91586) (w 0x1adc2fb83050f76 0x19a42f9802d0dca 0x217c49f4019826a 0xd42f440258196))) (q (q (w 0xa0c00a862a806b 0x560ff897711e2 0x148c30c82a70621 0xd1c27b8195026a) (w 0x1aec36586c31a7e 0x12401a403b82a6 0x640ef81b10076 0x23c406582830c56)) (q (w 0x1b6432e81ff12ee 0x54c365892b0bf6 0xd60a989488033 0xee365892b01e9) (w 0x11e01782a10339 0x401f899b1829 0x14e2f98ad68097 0x6a02ac4a90841)))) (q (q (q (w 0x5b4008820705a2 0x1e8c429886d12ee 0x462fd865d0a5e 0x20ac04187051425) (w 0x208c2fb86810066 0x24fa02cc0010166 0xb437d81ff040e 0x54c02c88150f32)) (q (w 0x40404680490022 0x1405988751056 0x17ec32e88230bee 0x19a42f986cb1256) (w 0xb5400540118002 0xb437d81ff040e 0x1e143c4879102a6 0x197429780110ee6))) (q (q (w 0x17cc365892b0bf6 0x2a0a005c0010cd2 0x237c3e987d10162 0xfc60a8b0f0e0a) (w 0x1f543bb87e10232 0x208c353800b0f2a 0x1405984ef0002 0xa04130893e8017)) (q (w 0x23c437d81ff040e 0x1663d188530023 0xb40ff82070049 0x1640a985d912ee) (w 0x1b2c49585fb0cba 0x20ac04686690be6 0x1405980010016 0x1660168014804b))))))) (q (q (q (q (q (q (w 0x19a432e892b0be6 0x1dcc29785fb0d96 0x943c481530f0a 0x1f1c00540258002) (w 0x1484153400b804a 0x1c92012cd3f0d76 0x21d402dc8190eaa 0x1adc2fb8001142a)) (q (w 0xb400c40718166 0x1a04019807102a6 0x1adc2fb80050166 0x400586690be6) (w 0xd641d180388033 0xc840ff86a10f76 0x25ac3c881530d76 0x268c00c87890f16))) (q (q (w 0x66000800b0d96 0x162012c1530049 0x54c065802510ae 0x404019804900b6) (w 0x1a044158a1510ea 0x18fc2fd865d0166 0x26d42eb864d0c36 0x3a2012c0010cd2)) (q (w 0x1b940ec8d3102e6 0x63433489b51a7e 0x19340a9802d0e96 0x175c31f8acf0bae) (w 0x1e143c5896b02a6 0x16ec01287890ee6 0x2c00080050032 0x8ac11f83f08033)))) (q (q (q (w 0x17ec32e88f112ee 0x19145f586690dca 0x20ac03789410dda 0x2cc08086690dca) (w 0x42eb861b000a 0x643bb87950016 0x8fc49f40258b76 0x25dc0ff81dd1baa)) (q (w 0x17ec32e809911e2 0x19a44da85d70c7e 0x1f643ea879517d6 0x20ac080806f004a) (w 0x186c37280190eee 0x2c05985d70cd2 0x42005c001000a 0x2340198951102a))) (q (q (w 0x13c01f882b0d02 0x32c30d85fb0cba 0x4f2008c5d70c7e 0x234c00cc6c70276) (w 0xb6027881e804b 0x42eb863f159d 0xe413088f08073 0xe618285fb0cba)) (q (w 0x1e5408c40598002 0x2a9a02dc0010faa 0x4553802d00b2 0x34345cd406f8bb2) (w 0x19dc4a083d715b6 0x1b6406581df0032 0xa0c14086990c7e 0x25dc35b85d70bf6))))) (q (q (q (q (w 0xe2038c1ff0812 0x2a9c00580011a22 0x24c182403980de 0x2a9c01c80798066) (w 0x2c282800100e2 0xcc037839b154e 0x1dd201cc7c70072 0x2bcc2c0406f83fe)) (q (w 0xec033825d0312 0x10244bb854f0b7e 0x175c31f816d03fe 0x1e4403dc6690dca) (w 0x141400080590ee6 0x11a03ec00b0072 0x11e03381e1035e 0x250412e80750b05))) (q (q (w 0xa042df813d002a 0x199c31f855b0506 0x440b6840912ee 0x1e6440a85050bae) (w 0x2084297800b009e 0xe403e8001009e 0x1df42ee88a480eb 0x1f403a878f0002)) (q (w 0x20846a7816c80eb 0x141402c804f0f32 0x1d400080390016 0x14145ea816c80b3) (w 0x1dcc000800b00fb 0x16401c879100ea 0x1614131804680b3 0x2c7c50284e10796)))) (q (q (q (w 0x24c08080cb0066 0x18fc3728083011a 0x175c33483050bee 0x11e29780010d6e) (w 0x11c2788b1f00f1 0x2c4a88058808f 0xe6c0384075807e 0x141403a80330002)) (q (w 0x11e0058059008e 0xd6410b800d0a75 0xfc00083ad0552 0x341c36685d70c9a) (w 0x12c44f28780801b 0xce444e8783085e 0x22e403d40718616 0x1e4400087730a0a))) (q (q (w 0xdcc023800b0072 0x974535407580b2 0x102416885bf002a 0x18fc333816d0df6) (w 0x1dfc03a87810bae 0x164282800100e2 0xe43c887850ee6 0x16629780470016)) (q (w 0x164005877300f9 0x401c80470f22 0x460a805a808f 0x46202cc0470eee) (w 0x1f543ca87770096 0xcd4234404b8002 0xd241e0880d0862 0x1f4424284b107a6)))))) (q (q (q (q (q (w 0xe6c3ea87770096 0x227401986b70d4e 0x11c3f0805700b2 0x11c555852f0072) (w 0x23c404389768097 0x1b642eb866703fe 0x1e5428280578bf6 0x402587db0fc2)) (q (w 0x2e023800b0072 0xa7201cc111046d 0x11e2ec80011102 0x102413f816b04dd) (w 0x11c2ef800b0002 0xa4c0b0826e8097 0x175c05189d280b3 0x7fc40f805b809e))) (q (q (w 0x12c2ee80718002 0x7fc02d40758016 0x1ee6e68ba080f3 0x11cc51b407580ea) (w 0x87c5ca844106ea 0xc9418681c50346 0x1d427785d9059a 0x1c400540758016)) (q (w 0x23c415407180ea 0x6dc31880b30bce 0x25240c481b1033a 0x203c08c814d0092) (w 0xb0402d81df04de 0x10244bb81ff04fe 0x32c2fd86d90a5e 0x2c00085d70c7e)))) (q (q (q (w 0x13f4000405b80e2 0x1c65d5805b80b6 0x16c0388dcd0f05 0x25dc36c808680b7) (w 0x19d2038c5fb0812 0x288c51a89630b2e 0xf044da83c51baa 0x19a4204897709c6)) (q (w 0x1e6441088131036 0x12c03c8819102a 0x11c02d80010016 0x1ec00084fd0bba) (w 0x13dc27c8d5e808f 0x158c31a89c08097 0x15642e182fd0d52 0x20b449186530bba))) (q (q (w 0x7fc11f808705aa 0x175c31f840912ee 0x42fd86d90096 0x102413f8a2680b7) (w 0x2e00580470002 0x88c1eb82b115b5 0x19c017814d051a 0x33dc6508a450076)) (q (w 0x1adc34c85f70126 0x19a437285d70c7e 0x18fc06585dd02f2 0x42c08b845f0bae) (w 0xbe000800b03fe 0x18cc28f82fd0ae9 0x53419085ed0a36 0xec03380c30786))))) (q (q (q (q (w 0x328452283d305a6 0x17dc0498cf716fa 0x18fc35b86a70d32 0x5e42fd86d90bae) (w 0x175c31f80cb0bba 0x3bc08b81ff005e 0xbe29780010016 0x176c6d280cf002d)) (q (w 0x5e0058007020e 0x73c2a1847b0295 0xe040d08321046a 0xf2c15580a50786) (w 0x33c2ef8303093a 0x24c08380170816 0x42c017817901de 0x332c23440478016))) (q (q (w 0xb4c1e183450ebe 0x17dc083884107a6 0x32c35b86a70d32 0x1b6402585d70c7e) (w 0x12ac21780010bf6 0x207c0bc80930cd2 0x11c00e88790236 0x141400580ef005e)) (q (w 0x102c0678a1a803b 0x2c085801d000e 0x33dc4dc8b7c805f 0x1142ec8bcb0bba) (w 0x116005811702f2 0x11408d85db0e39 0x2c0bc801d005e 0x1ff45438c54803b)))) (q (q (q (w 0x32842ee881e805f 0x24c08b8abb009e 0x4005817901de 0x7600e80050166) (w 0x62415c80590bbd 0x369465081ff0076 0x41c03b4045822e 0x1adc34c83030796)) (q (w 0xe4426f404782f2 0xc0c24e8007020e 0x5c08580450816 0x116000801d0016) (w 0x29ac1ad83f90409 0x2cc10b846d0372 0x16ec0e481b7035a 0x177c1e986b70d4e))) (q (q (w 0x6240a68cc50772 0x32840ff803b00ce 0x369467b8db716fa 0x1b9420085d70c7e) (w 0x45c00381790cd2 0x1142ee80598216 0x1d6000800b003a 0x11a203bc4570015)) (q (w 0xd14017875f07e6 0x1adc3538a3d0786 0xc8c3f1402f87a6 0xbc07b846d0ebe) (w 0x21041e982d306c6 0x1a642fb850510f2 0x18fc06586b70d4e 0x19a437284010bae)))))))) (q (q (q (q (q (q (q (w 0x1d42ed800702f2 0x74000804500b2 0xbe03a881f0016 0x13c47d835914dd) (w 0x8c6d28cf7019e 0x19fa022c179000e 0x1dc18183e707fa 0x2c0038107008a)) (q (w 0x2ba022c001005e 0x10bc14a8cc50012 0x9c4384811b0106 0x8c67b8db716fa) (w 0x5e435b8699020e 0x242ee81c28013 0x2c00e802f008a 0x7606783088013))) (q (q (w 0x13cc108813f0465 0x36dc6d28905020e 0xbc3c985de805f 0x741b9836d09e2) (w 0x2c6d280170012 0x5c0108004802f 0x240058da5019e 0xc5419e831c802f)) (q (w 0xaac1b984f107ce 0x1dc2ee8303093a 0x5c004800b000e 0x33c0318004802f) (w 0x2c003801700ee 0x1c07640178012 0x11b2022c0cf0016 0x1adc3538abb13fa)))) (q (q (q (w 0x102c1e98a7880b3 0x5c0bc8d9109ba 0x371a03ac00b0bb6 0x150c1d34077966a) (w 0x13842c28217039e 0x232427886690dca 0xf0c19080590166 0x3bc049807707a6)) (q (w 0x2c004801702f2 0x1e6003806280ef 0x1c004806300ed 0xc8402c40638016) (w 0x1404980b30786 0xf4c031800901de 0x2c0bc801716fa 0x5e00580090042))) (q (q (w 0x22c44ca80650e55 0x2aec01f804303ba 0x1400780930166 0x175c326810701de) (w 0x17740bc800100c6 0x5c03a800b0012 0x5e0ff803a801f 0x2c0048079001d)) (q (w 0xba007cba10013 0x1141b684f10f26 0x760058da5003a 0x20141ac84d715dd) (w 0x1a643c185d90f22 0x743c083d30d6e 0x7600581790012 0x3c00e80090f1d))))) (q (q (q (q (w 0x134c048866a803b 0xac3c0846b00a2 0x1eec01a80b3019e 0x36943b980ef000a) (w 0x1a640ff87830246 0x5e400086b70d4e 0x2400e87890016 0x3c010800f0736)) (q (w 0x160048dcd0016 0x2663b80a90e75 0x2302005c32700a9 0x22007c7b918ee) (w 0x13643248c15009e 0x2647881ff0cba 0xab200ec5db0189 0xbb444a81890166))) (q (q (w 0x141628b9f009e 0x872010c00103fe 0x86010802f84fe 0x1666db8045800a) (w 0x40404180b3049d 0x14162800105de 0x141628001009e 0xa3203ac7fb00c7)) (q (w 0x118c06f806b0dfe 0x1e6439d83671042 0x13c65086110c0a 0x136432e86610092) (w 0x22c01981ff11e2 0x17d4098889880d7 0x4cc0c481b1047e 0x327c17b846f0c2e)))) (q (q (q (w 0x1414002804f05de 0x1f3203bc00103fe 0x1dc03cc73b050a 0x2fe400e800100d6) (w 0x36dc00280130116 0x207c4e9800080d7 0x1f60028bf900f7 0x127418384ff09bd)) (q (w 0x1418781070b6e 0x22c03585dd00fa 0x198a035c0050026 0x1f3203fc04f1732) (w 0x184403f873b001e 0x1ac5d088f10cba 0x2007cdb70002 0x1dda037c07900de))) (q (q (w 0x3c0378731050a 0xcbc2eb400f9b6e 0x244178b0e80df 0x26035800f0002) (w 0x54c69881f50061 0x1e143bb87890f22 0x7400280090ee6 0x33b2004c06b0002)) (q (w 0x2600780090bba 0x2400ec5dd0c85 0x3e02c8009801e 0x3732018c4090001) (w 0x1ae004800f00ea 0x4162804f002d 0x1e3c002805f0312 0x3c03585b70bba)))))) (q (q (q (q (q (w 0x1dd400040098012 0x1cec2d787cc801f 0x40ff800f1026 0xa14204400f9b6e) (w 0x1ae3988777002f 0x3e0008db7001e 0x1edc0008017161d 0x139c6e94075801e)) (q (w 0x30c1d286bd0ffa 0x1cfc24a836111a6 0x1a64366807301f6 0x27e455d84db0d1a) (w 0x1d3c3a486b71a0e 0x176c325810f0e86 0x22c2ee804f19da 0x5e42db80ef0b5a))) (q (q (w 0x240028075000e 0xc203ac00f0002 0x743bb8731050a 0x164007c00f00ea) (w 0x18e394806280b3 0x202cc5dd00b1 0x1d600281d70552 0x1416288750001)) (q (w 0x1d245d3873e80f3 0x5e4087810b00da 0x14162800100f2 0x2400780750166) (w 0x2402c878e8013 0x3e00280128013 0x68c10889350295 0x87c11088c706e2)))) (q (q (q (w 0x4e00284eb1712 0x68c0a5852912d9 0x13ac16c84eb0442 0x212c038885080b3) (w 0x2036c1ff0f3e 0x33b401840758ef6 0xbe01784088063 0xb1401840798002)) (q (w 0x176400280090736 0x12c0d4407f9b92 0x2062fd85d70db2 0x1cfc042c6b9122d) (w 0x272c3a087430e66 0x2c2c4538001013e 0x10bc4a8803f10f6 0x2143f04089913a))) (q (q (w 0x1e543ea87d10fa6 0xe6c16280010112 0x1443d8b0b114e 0x22742178951007e) (w 0x1e0c3328a2e810b 0x21439887771752 0x2274585842f03fe 0xb1400088a710f6)) (q (w 0x1fc00280090736 0x20cc3998070810b 0x29440ff806d086a 0xbaa044c0330a0a) (w 0x23e0008005050a 0x22404783170e81 0x12e400087050066 0x1ac002839b058a))))) (q (q (q (q (w 0xe6c16280850116 0x4002800900fe 0x1d242a8816c8113 0x404787330e9e) (w 0x2262ee80888133 0x10c42ac80491551 0x5b4182836b0692 0x1ccc3a7873f0962)) (q (w 0x404787410e86 0x1f4431d87d2811f 0x2fe4187808f0e6a 0x22c01985050002) (w 0xb1403f80850112 0x22600280090736 0x264024805b0fc1 0x18fc065806b060a))) (q (q (w 0xcc04580890bae 0xe6c1628001010a 0x141403f80050012 0x216382800880b7) (w 0x110419d8a7d0425 0x22600283e3146e 0x14000806f0131 0x148449c8002811f)) (q (w 0x357c09e86ef0fa6 0xa1c16a8a35161e 0x102442a89770db2 0x1f6c3f085510bf6) (w 0x1e543ea87350fb2 0xcc045806b011e 0xb1400080850112 0x1fc00280090736)))) (q (q (q (w 0x1bc3a3400380b6 0x5e0028001002e 0xa1c16a8151127d 0x25dc1b5863f0092) (w 0x175c18288550812 0x1cd43ec87d10fc2 0x7fc00b87950faa 0xca411340178002)) (q (w 0x234141893e810b 0x1c02044c23f1902 0x22439a8b0f0142 0x1b6431f804b0196) (w 0x175c20489771aca 0xe6c16280170bf6 0x40ff80050012 0xe6c162800100d6))) (q (q (w 0x16c03f80050012 0xe6c16280310006 0x36da001c0050012 0x52001c003003a) (w 0xcbc40c40098502 0x400285d713a6 0x2e0058000802b 0x5e002806f0001)) (q (w 0xa00ec4a5060d 0x2622018c0051496 0x322464f405b800a 0x24c035c1ff103e) (w 0x1fe019806f8002 0x24ac004c65d0011 0x2dbc03b88208113 0x184432e800111e2))))))) (q (q (q (q (q (q (w 0x2e9420580930d02 0x2fe400980b3019e 0xc401985d9000a 0x22e114868080ef) (w 0x1400086110c92 0x24c00a408d8126 0xc4047cba50066 0x4ba03bcba100ee)) (q (w 0x60c0bf80af116a 0x1d145c68163144a 0x282c145803d0296 0x3c0c883010592) (w 0xe4001800509d6 0x128c53040398bbe 0x141f1805b0636 0x1fc3c7403d8006))) (q (q (w 0x177c01c803d174a 0x99a01cc70500ee 0x140eb8003012e 0x8745108318807b) (w 0x1401e85df05be 0x7da01cc0390006 0x1e6440c80150652 0xa7450c80010776)) (q (w 0x1bea00acba10002 0x54c044403d8032 0x1e242fd86cb0812 0x32c339801880b7) (w 0x24ac21984310096 0xa0c14086d90782 0x25dc2fd86cb0402 0x1de04985050812)))) (q (q (q (w 0x1640198bf90002 0xbf203fc005001e 0x1044e086530c6a 0xf0411f82d50092) (w 0x25dc08c892b078a 0x1b2c25881ff0812 0x1f443f084850bf6 0x403f87950faa)) (q (w 0xcc5fc85050a5e 0x1fe2ec8005001e 0xa0c140855b14e5 0xbac0b6811906d6) (w 0x1e7c41a8a010126 0xcc03f87d3108a 0x42828bf9001e 0x5203fc039000a))) (q (q (w 0x14bc001844f113a 0x23a00ac07f0072 0x22a044c01500fe 0x18e431e85f30bee) (w 0x22e04980050002 0x1e8c41d80ff0079 0x1b64141828110a6 0xbac00b85f70cba)) (q (w 0x1404988230bf6 0x27fc402403d8002 0x2042188049162a 0x7fc25883c50782) (w 0x1f543e987d10fc2 0x2241cd803d0f2a 0xe429780150066 0x56000807f0bb2))))) (q (q (q (q (w 0x1dcc3c2805b0eed 0x14bc000807f002a 0x16e049807c802b 0x1f600288ab1105) (w 0x213a03fc0151105 0xcc000807f00ee 0x540028bf900fa 0x25203ec0150fbe)) (q (w 0x237c190831b00d2 0x12dc362803f0a22 0x44358c89065e 0xcb427080050006) (w 0x40ff800300d6 0x30c0804069800a 0x14841d782a7007e 0x17dc288850d0642))) (q (q (w 0x239431c863d136a 0x21ac3d48c891082 0x13842af81890736 0x20c441832d0886) (w 0xe4001800500d2 0x40ff807d002a 0x234045800880d3 0x322442784b7125a)) (q (w 0x7fc42f886b0f52 0x1a401980930002 0x1f7c00a807d0a5e 0x2600a878f002a) (w 0x210443c8085002d 0x443587a9109e 0x1a401e803280d3 0x1f4004878f0fbe)))) (q (q (q (w 0x8401c852f002a 0x562ee8009800a 0xcc3828b0f00b6 0x18da007c009001e) (w 0x2c3a010c003000a 0x84019870500de 0x3e00a8009001e 0x12da010c01500e9)) (q (w 0x10c04040399912 0x40ff87550e56 0xa01ec0150042 0x10c395405b8396) (w 0x402d81ff0072 0x3c0108005061e 0xcc0498009002a 0x37340048b0f007a))) (q (q (w 0x14000802f0012 0x4a007c0610013 0x26d402a4013819e 0x1402c40158d2a) (w 0x2cc0c4821e8043 0x13ac0008abb0076 0x3614532402f800a 0x237c4a6821106b2)) (q (w 0x1e4c017803f01f2 0x2df4683894f0042 0x16dc000801303fe 0x3bc0bc8093001e) (w 0x213c00284eb0012 0x52009c009022e 0xc9c03386390be6 0x40bc8cf71942)))))) (q (q (q (q (q (w 0x2458b8904802b 0x122c29088ae8043 0x7f42e38d5f0912 0xa0c14082fb0036) (w 0x12407c81891162 0x1a9c49d86d90be6 0x17ec33487bb006a 0x845be86b71a0e)) (q (w 0x14bc00281ff002a 0x5e4049800f003e 0x2e4c3cf884501de 0x240098023022e) (w 0x845d540138002 0x4e200ac0130f06 0x40058cdd0122 0x6c2e5400b800a))) (q (q (w 0x6e141828105f6 0x6c134809100a1 0x18ac3dd802b0016 0x40a9817903fe) (w 0x17cc34a89b51256 0x341c33486cb1276 0x17429780151752 0x3c00f80ef120a)) (q (w 0x1e243c287730012 0x2e002801317f2 0x5da007c0970005 0x3c10c8277045a) (w 0x140eb805f0346 0x177400540138006 0x5600485b70026 0x2c083801d02bd)))) (q (q (q (w 0x242db80030026 0x6c187886a8037 0x16dc009800b002a 0x1eea00ec009000a) (w 0x5e4027866900a6 0x400e881f02a6 0x16dc00980ef002a 0xcc4392401d8012)) (q (w 0x44c002830f020e 0x2b4c03240218006 0x17cc45886ab05fe 0x7401081530cd2) (w 0x5e407780010036 0x16dc08380130016 0x1e3c00a80030012 0x15dc54f4009802a))) (q (q (w 0x2082005c0cf000a 0x206c53f8d4d01c2 0x4001818b0776 0x1dc53f40138bb2) (w 0xc141ae81db1236 0xcc04989d30bae 0x176400080050026 0x1aa40b688508027)) (q (w 0x176400980158f3e 0x246a009c5050002 0xcac0ed86770032 0xf0c02580cb06ba) (w 0xa406686d91256 0x10cc21882830502 0x17ec36585d7060a 0x274c37382eb1056))))) (q (q (q (q (w 0x35c282845f000a 0x17640368001019e 0x33c1a185050002 0x4c0058033000a) (w 0x197424d86fa8017 0xcc04985fb002e 0x2c2ec80010062 0x219c02b886c8027)) (q (w 0x33c1a180170f46 0x1400085d90026 0x2862005c0090016 0x288a009c3c9080e) (w 0xf146af80410a46 0x15441ed85fb0db2 0x1f543ca85d90fc2 0x400487db0fa6))) (q (q (w 0x1f4c00980050fb2 0x1e64043400b8016 0xeec4bb86d91036 0x33ac0ff85fb0812) (w 0x428280030316 0x274c03b88208027 0x33fc35040198126 0x1a1c07f84e7107a)) (q (w 0xb5451a813d0d7e 0xd740ed891b0032 0x17dc024804b0196 0xa0436686d91256) (w 0x175c4e983050506 0x341c2fd86cb1046 0x4c019809305d6 0x17640008505000a)))) (q (q (q (w 0x42ec80150012 0x4e282800b0012 0xdc0a98155002d 0x1b64495804b0196) (w 0x17ec36582830502 0x40ff840912ee 0x2400985d9002b 0x176403887e08027)) (q (w 0x243ed879503fe 0x10200cc5050002 0x154402685210bf6 0x17640ff87e1090a) (w 0x43e887d5000a 0x1f4c3ed80190fb2 0x2e004800b0026 0x1dcc2ec816f0f21))) (q (q (w 0x1ddc00280010f0a 0x24005878b0f06 0x1422288828017 0x274c03b881e8027) (w 0x400980330126 0x940084013909e 0x46410388410502 0x19744bb85050812)) (q (w 0x32c2fd86d90096 0x4c00086cb1256 0x2c3ef40118016 0x9c57e40118022) (w 0x21ac1408049002e 0x32c2048119040e 0x1b6432e88710096 0x4365892b0bf6))))))))) (q (q (q (q (q (w 0x1f7c00580110012 0x114005878f0016 0xa0403984da8017 0x6540a786c9051a) (w 0x291401d8067031a 0x1e7c0498cf71942 0x17dc365892b022e 0xd2c59a81791046)) (q (w 0x241428289ef03fe 0x17642fd86d901ae 0x246c685b7022e 0x117c000800b01de) (w 0x163c2ca866c8023 0x28fc458821705f6 0x24c00884ed1726 0x17cc00f85fb0df2))) (q (q (w 0x1408b85d90cd2 0x5e407780090002 0x6543fe40118016 0x125416983b51b66) (w 0x363467b8c79021a 0x253c00f879f108a 0x1a2c33486951a0e 0x5e441185f70d96)) (q (w 0x17644828b3516fa 0x440048001022e 0x2b8451f40138016 0x45c008801309da) (w 0x2400080070126 0x14005817901de 0x241459a8baa800f 0x4600580070f06)))) (q (q (q (w 0xb0417d8ac70375 0x18ac26a8189149a 0x8c0a980138002 0x36342db80cf0022) (w 0x19a42f9801f0f06 0x1c2ec86cb1256 0x24000800b01de 0x2cc0ca823a802f)) (q (w 0x17cc6c680130c56 0x5e4365892b0cd2 0x40a980090016 0x5c5be80110046) (w 0x1e143c185d9003e 0x2c07780070ee6 0x862003c00b0236 0x40f0814d001e))) (q (q (w 0x1b2c4958189000a 0xb2c1488274801f 0x9b2008c003000a 0xc00081d50976) (w 0xa009c00500be 0x4a00bc0071442 0x3c01f804f053e 0x1c162805f002e)) (q (w 0x2c08385b7120a 0x1e00480050002 0x1774003400b8bb6 0xc22488848027) (w 0x342a88878802f 0x1a043d7807b0166 0x208c2fb800b0126 0x2c3c004800110e2))))) (q (q (q (w 0x1c00b8033000e 0x2400a400d8026 0x1c587800b001a 0x16da005c0071b9a) (w 0x36003800b008e 0x21c414182810719 0x2fc0ff8a2901ea 0x12c365892b0cba)) (q (w 0x455d85fb0db2 0x3bc04980130012 0xc4c420800b02f2 0x19a42f98abb0166) (w 0x5e40498013001a 0x4c016800b01de 0x2c08383310002 0x44c39580070006))) (q (q (w 0x1c6e6800b0026 0x2e00080630007 0x3606782bb0585 0x16dc02f800f0005) (w 0xb14000804f0016 0x1e2000c0050006 0x34094400b800a 0x176c02f80110312)) (q (w 0xb141cd800b0b6e 0x240038003000a 0x243c10e40018002 0x177400084ed0bb6) (w 0x24003800303ae 0xa 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h55 h56 h59 h60 h61 h67 h79 h95 h96 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4085,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u56 Z1192 56),(R u98 Z2151 98),Z3412⟩,⟨(R (R Z510 u66 66) u73 73),(R u32 Z1395 32),Z2330,Z3663⟩,⟨Z748,(R (R u32 Z1628 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3881⟩,⟨(R u82 Z1010 82),(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4113,(R u67 Z175 67),(R u67 Z175 67)⟩,Z1248,(R Z2196 u59 59),Z3491⟩,⟨Z575,Z1452,Z2362,Z3733⟩,⟨(R u32 Z796 32),Z1746,(R u56 Z2653 56),Z3909⟩,⟨Z1053,(R u40 Z1965 40),Z2994,Z4002⟩⟩,⟨⟨⟨Z302,(R Z4131 u60 60),Z302,Z302⟩,(R u18 Z1302 18),Z2252,Z3553⟩,⟨Z632,Z1500,(R u63 Z2392 63),Z3787⟩,⟨(R u82 Z907 82),Z1799,Z2736,Z3931⟩,⟨(R u82 Z1107 82),(R u56 (R u40 Z2025 40) 56),Z3196,Z4029⟩⟩,⟨⟨⟨(R Z401 u104 104),(R Z4150 u60 60),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1349,Z2281,Z3616⟩,⟨Z701,Z1536,Z2488,Z3831⟩,⟨Z952,Z1866,Z2788,Z3951⟩,⟨(R Z1153 u55 55),Z2096,Z3317,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4097,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u56 (R u32 Z1202 32) 56),(R u98 Z2158 98),Z3446⟩,⟨Z519,(R u32 Z1411 32),Z2335,Z3683⟩,⟨Z778,(R u34 (R u1 Z1663 1) 34),Z2610,Z3885⟩,⟨Z1023,(R u40 (R u34 Z1918 34) 40),Z2948,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4117,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1260,(R (R Z2219 u111 111) u123 123),Z3498⟩,⟨Z613,Z1468,Z2368,Z3741⟩,⟨Z818,(R Z1768 u3 3),Z2682,Z3915⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2006 u104 104) u111 111),Z3015,(R Z4013 u60 60)⟩⟩,⟨⟨⟨Z314,Z4135,Z314,Z314⟩,(R u82 Z1319 82),Z2256,Z3572⟩,⟨Z638,(R u32 Z1504 32),(R u63 Z2399 63),Z3800⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1810 34) 40),(R (R Z2750 u119 119) u125 125),Z3935⟩,⟨(R u82 Z1114 82),(R u56 (R u40 Z2031 40) 56),(R (R Z3200 u61 61) u64 64),Z4034⟩⟩,⟨⟨⟨(R Z405 u104 104),Z4155,(R Z405 u104 104),(R Z405 u104 104)⟩,(R Z1366 u59 59),(R Z2297 u61 61),Z3620⟩,⟨Z707,(R u63 (R u32 Z1560 32) 63),Z2513,Z3842⟩,⟨(R u67 Z962 67),Z1875,(R Z2802 u120 120),Z3955⟩,⟨(R Z1176 u95 95),(R (R Z2115 u73 73) u97 97),Z3323,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4104,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R (R Z1232 u96 96) u120 120),Z2166,Z3460⟩,⟨Z528,Z1428,Z2343,Z3706⟩,⟨Z784,(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),(R Z3897 u79 79)⟩,⟨Z1037,(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4122 u60 60),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1274,Z2224,Z3521⟩,⟨Z617,(R Z1473 u61 61),Z2376,Z3756⟩,⟨(R (R Z828 u79 79) u96 96),(R u67 Z1779 67),Z2706,(R Z3919 u79 79)⟩,⟨(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),Z3113,Z4020⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4140,(R Z322 u3 3),(R Z322 u3 3)⟩,(R u82 Z1328 82),Z2262,Z3589⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R u32 Z1513 32),(R u40 Z2446 40),Z3809⟩,⟨Z924,(R u98 Z1829 98),(R u56 Z2755 56),(R Z3940 u79 79)⟩,⟨(R u82 Z1121 82),Z2070,(R u128 Z3218 128),Z4040⟩⟩,⟨⟨⟨(R u1 Z421 1),(R Z4160 u60 60),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1381,Z2309,Z3637⟩,⟨Z720,(R u63 Z1569 63),(R (R Z2539 u81 81) u97 97),Z3854⟩,⟨(R u18 Z981 18),Z1886,(R u56 (R u40 Z2875 40) 56),Z3960⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),Z3328,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4108,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1236,Z2185,Z3465⟩,⟨(R u67 Z547 67),Z1440,Z2356,Z3722⟩,⟨(R u32 Z789 32),(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3904⟩,⟨Z1044,(R Z1955 u104 104),Z2972,Z3993⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4126,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1288,Z2241,Z3539⟩,⟨Z622,(R (R Z1496 u95 95) u125 125),Z2381,Z3764⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,(R (R Z2722 u55 55) u61 61),Z3926⟩,⟨(R u18 Z1088 18),(R u56 (R u40 Z2017 40) 56),(R Z3121 u123 123),Z4025⟩⟩,⟨⟨⟨Z336,Z4144,Z336,Z336⟩,Z1337,Z2269,Z3603⟩,⟨Z692,Z1525,(R Z2458 u64 64),Z3826⟩,⟨Z948,Z1852,(R u56 Z2767 56),Z3945⟩,⟨Z1132,Z2088,(R u128 (R u127 Z3291 127) 128),Z4044⟩⟩,⟨⟨⟨(R Z483 u2 2),(R Z4167 u60 60),(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1391 u123 123),(R (R Z2326 u111 111) u125 125),Z3644⟩,⟨Z726,(R u32 Z1617 32),(R u34 (R u18 Z2560 18) 34),Z3873⟩,⟨(R u82 Z1000 82),(R (R Z1903 u69 69) u97 97),Z2921,(R Z3965 u79 79)⟩,⟨(R u32 Z1187 32),(R u34 Z2134 34),Z3339,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4088,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u56 (R u32 Z1197 32) 56),(R u98 Z2152 98),Z3424⟩,⟨Z512,(R u32 Z1399 32),Z2331,Z3665⟩,⟨Z749,(R (R u32 Z1629 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3882⟩,⟨(R u82 Z1011 82),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4114,(R u67 Z176 67),(R u67 Z176 67)⟩,Z1251,Z2198,Z3493⟩,⟨Z588,Z1453,Z2363,Z3735⟩,⟨(R u32 Z797 32),Z1751,(R u56 Z2654 56),Z3911⟩,⟨Z1058,Z1971,Z2995,Z4005⟩⟩,⟨⟨⟨Z308,Z4132,Z308,Z308⟩,(R u18 Z1303 18),Z2253,Z3559⟩,⟨Z633,(R u32 Z1501 32),(R u63 Z2394 63),Z3789⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1800 34) 40),Z2745,Z3932⟩,⟨(R u82 Z1108 82),(R u40 Z2026 40),Z3197,Z4031⟩⟩,⟨⟨⟨(R Z402 u104 104),Z4151,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1355,Z2283,Z3617⟩,⟨Z703,(R Z1548 u96 96),Z2499,Z3835⟩,⟨(R u67 Z953 67),Z1867,Z2789,Z3952⟩,⟨(R Z1154 u55 55),Z2102,Z3318,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z4099 u60 60),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1211,(R u98 Z2160 98),Z3449⟩,⟨Z522,(R Z1418 u60 60),Z2337,Z3684⟩,⟨(R u32 Z780 32),(R u34 (R u1 Z1666 1) 34),(R (R Z2615 u55 55) u59 59),Z3886⟩,⟨Z1025,(R u34 Z1922 34),Z2958,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4118,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1262,(R (R Z2221 u111 111) u123 123),Z3500⟩,⟨Z614,(R Z1469 u61 61),Z2370,Z3745⟩,⟨Z821,(R Z1769 u3 3),Z2693,(R Z3916 u60 60)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2007 u104 104) u119 119),Z3017,Z4015⟩⟩,⟨⟨⟨Z315,Z4136,Z315,Z315⟩,(R u82 Z1322 82),Z2257,Z3575⟩,⟨Z640,Z1507,(R u63 Z2401 63),Z3801⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u40 (R u34 Z1811 34) 40),(R Z2751 u125 125),Z3937⟩,⟨(R u82 Z1115 82),Z2064,(R (R Z3201 u61 61) u64 64),Z4036⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z4156 u60 60),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1367 u59 59),(R Z2299 u61 61),Z3632⟩,⟨Z715,(R u63 (R u32 Z1562 32) 63),Z2525,Z3847⟩,⟨(R u67 Z963 67),Z1877,(R Z2805 u120 120),Z3956⟩,⟨(R (R Z1177 u95 95) u119 119),Z2117,Z3324,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4105,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R (R Z1233 u96 96) u120 120),Z2170,Z3462⟩,⟨Z531,Z1429,Z2345,Z3718⟩,⟨(R u32 Z785 32),(R u98 Z1735 98),Z2623,Z3900⟩,⟨Z1038,(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4123,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1282 u73 73) u81 81),Z2228,Z3524⟩,⟨Z618,Z1478,Z2378,Z3758⟩,⟨(R u18 (R u1 Z833 1) 18),Z1780,Z2710,Z3920⟩,⟨(R u18 Z1082 18),(R u40 Z2013 40),(R u128 Z3114 128),Z4022⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4141,(R Z323 u3 3),(R Z323 u3 3)⟩,(R u82 Z1329 82),Z2265,Z3591⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R u32 Z1514 32),Z2448,Z3810⟩,⟨Z935,(R u98 Z1839 98),(R u56 Z2756 56),Z3941⟩,⟨Z1126,Z2076,(R u128 Z3219 128),Z4041⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4161,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1388 u95 95),Z2320,Z3639⟩,⟨Z721,(R u63 Z1571 63),Z2541,Z3861⟩,⟨(R u18 Z985 18),Z1892,(R u56 (R u40 Z2878 40) 56),(R Z3961 u79 79)⟩,⟨Z1182,(R u34 Z2128 34),Z3333,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4109,(R u67 Z172 67),(R u67 Z172 67)⟩,Z1239,(R Z2191 u59 59),Z3467⟩,⟨Z548,(R Z1442 u96 96),Z2357,Z3724⟩,⟨(R u32 Z791 32),(R u98 Z1740 98),(R (R Z2645 u119 119) u123 123),Z3906⟩,⟨Z1046,Z1958,(R Z2989 u60 60),Z3995⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4127,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u18 Z1290 18),(R Z2247 u60 60),Z3540⟩,⟨Z628,(R (R Z1497 u95 95) u125 125),(R u63 Z2385 63),Z3765⟩,⟨(R u18 Z890 18),(R u67 Z1790 67),(R (R Z2724 u55 55) u61 61),Z3928⟩,⟨(R u18 Z1089 18),(R u56 (R u40 Z2019 40) 56),Z3177,Z4026⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4147,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1341,Z2270,Z3613⟩,⟨Z694,Z1532,(R u128 Z2473 128),Z3827⟩,⟨(R u67 Z949 67),Z1854,(R u56 Z2768 56),Z3947⟩,⟨Z1135,Z2089,(R u128 (R u127 Z3293 127) 128),Z4045⟩⟩,⟨⟨Z497,(R (R Z1392 u95 95) u123 123),(R Z2327 u125 125),Z3649⟩,⟨Z729,(R u32 Z1618 32),(R u34 (R u18 Z2561 18) 34),Z3874⟩,⟨(R u82 Z1007 82),(R (R Z1904 u69 69) u97 97),Z2922,(R Z3967 u79 79)⟩,⟨(R u56 Z1189 56),(R u34 Z2135 34),Z3341,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4091,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u32 Z1199 32),(R u98 Z2154 98),Z3434⟩,⟨Z513,(R u32 Z1400 32),Z2332,Z3668⟩,⟨Z750,(R (R u32 Z1630 32) u64 64),Z2594,Z3883⟩,⟨(R u82 Z1012 82),(R u40 (R u34 Z1916 34) 40),(R (R Z2938 u59 59) u61 61),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z184,Z4115,Z184,Z184⟩,Z1256,Z2200,Z3495⟩,⟨Z606,Z1455,Z2364,Z3738⟩,⟨Z814,Z1754,(R Z2671 u60 60),Z3912⟩,⟨Z1064,(R Z1984 u55 55),Z2997,Z4007⟩⟩,⟨⟨⟨Z309,Z4133,Z309,Z309⟩,(R u18 Z1306 18),Z2254,Z3560⟩,⟨Z634,(R u32 Z1502 32),(R u63 Z2396 63),Z3792⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z3933⟩,⟨(R u82 Z1109 82),(R u56 (R u40 Z2028 40) 56),(R (R Z3198 u61 61) u64 64),(R Z4032 u60 60)⟩⟩,⟨⟨⟨(R Z403 u104 104),Z4152,(R Z403 u104 104),(R Z403 u104 104)⟩,(R Z1363 u59 59),Z2285,Z3618⟩,⟨Z704,(R Z1552 u96 96),Z2511,Z3837⟩,⟨(R u67 Z960 67),Z1872,(R Z2800 u120 120),Z3953⟩,⟨(R Z1155 u55 55),(R (R Z2112 u73 73) u97 97),Z3319,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4101,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1214,(R u98 Z2161 98),Z3451⟩,⟨Z524,Z1423,Z2339,Z3686⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),(R (R Z2616 u55 55) u59 59),Z3895⟩,⟨Z1027,(R u98 Z1936 98),(R (R Z2959 u123 123) u125 125),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4119,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1265,(R (R Z2222 u111 111) u123 123),Z3505⟩,⟨Z615,(R Z1470 u61 61),Z2374,Z3746⟩,⟨(R (R Z826 u79 79) u96 96),Z1777,(R Z2699 u120 120),Z3917⟩,⟨Z1076,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u128 Z3110 128),Z4017⟩⟩,⟨⟨⟨Z316,Z4138,Z316,Z316⟩,(R u82 Z1323 82),Z2258,Z3579⟩,⟨Z643,Z1510,(R u63 Z2402 63),Z3803⟩,⟨Z917,(R u98 Z1827 98),(R (R Z2752 u119 119) u125 125),(R Z3938 u60 60)⟩,⟨(R u82 Z1119 82),Z2065,(R u128 Z3215 128),Z4038⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4157,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1369,(R Z2300 u61 61),Z3633⟩,⟨Z718,(R u63 (R u32 Z1563 32) 63),(R (R Z2537 u81 81) u97 97),Z3848⟩,⟨(R u18 Z971 18),Z1880,(R u56 (R u40 Z2871 40) 56),Z3958⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2119 34),Z3325,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4106,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R (R Z1234 u96 96) u120 120),Z2172,Z3463⟩,⟨(R Z536 u3 3),Z1430,Z2351,Z3719⟩,⟨Z786,(R u98 Z1736 98),Z2636,Z3901⟩,⟨Z1039,(R u98 Z1949 98),Z2965,Z3983⟩⟩,⟨⟨⟨Z287,Z4124,Z287,Z287⟩,(R (R Z1285 u73 73) u81 81),Z2230,Z3525⟩,⟨Z619,Z1490,Z2379,Z3762⟩,⟨(R u18 (R u1 Z836 1) 18),(R u67 Z1781 67),Z2719,Z3923⟩,⟨(R u18 Z1083 18),(R u56 (R u40 Z2014 40) 56),(R u128 Z3115 128),Z4023⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4142,(R u67 Z332 67),(R u67 Z332 67)⟩,(R u82 Z1331 82),Z2267,Z3595⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u32 Z1515 32),(R u40 Z2450 40),Z3813⟩,⟨(R Z940 u3 3),(R u98 Z1841 98),(R u56 Z2757 56),Z3943⟩,⟨Z1129,Z2077,(R Z3228 u125 125),Z4042⟩⟩,⟨⟨⟨(R u1 Z424 1),(R Z4165 u60 60),(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨Z723,(R u63 Z1572 63),(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨(R u82 Z997 82),(R (R Z1900 u69 69) u97 97),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3963 u79 79)⟩,⟨(R u32 Z1184 32),(R u34 Z2131 34),Z3335,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4111,(R u67 Z173 67),(R u67 Z173 67)⟩,Z1242,(R Z2193 u59 59),Z3488⟩,⟨(R u67 Z558 67),(R Z1446 u96 96),Z2359,Z3726⟩,⟨(R u32 Z793 32),(R u98 Z1742 98),(R (R Z2646 u119 119) u123 123),Z3907⟩,⟨Z1048,(R u40 Z1959 40),(R Z2991 u60 60),Z3997⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4128,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u18 Z1297 18),(R Z2249 u60 60),Z3542⟩,⟨Z630,(R Z1498 u125 125),(R u63 Z2388 63),Z3773⟩,⟨(R u18 (R Z900 u2 2) 18),(R u67 Z1791 67),(R (R Z2726 u55 55) u61 61),Z3929⟩,⟨(R u18 Z1094 18),(R u40 Z2020 40),Z3194,Z4027⟩⟩,⟨⟨⟨Z353,Z4148,Z353,Z353⟩,Z1343,Z2275,Z3614⟩,⟨Z695,Z1534,(R u128 Z2477 128),Z3829⟩,⟨Z950,Z1855,Z2778,Z3949⟩,⟨Z1141,Z2091,(R u128 (R u127 Z3296 127) 128),Z4047⟩⟩,⟨⟨Z498,(R (R Z1393 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3651⟩,⟨Z735,(R u32 Z1620 32),(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨(R u82 Z1008 82),Z1905,Z2932,(R Z3969 u79 79)⟩,⟨(R u32 Z1190 32),(R u98 Z2145 98),Z3384,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4093,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u56 (R u32 Z1200 32) 56),(R u98 Z2157 98),Z3445⟩,⟨Z518,(R u32 Z1406 32),Z2333,Z3670⟩,⟨Z777,(R (R u32 Z1631 32) u64 64),Z2598,Z3884⟩,⟨Z1021,(R u40 (R u34 Z1917 34) 40),Z2946,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z185,Z4116,Z185,Z185⟩,Z1259,(R (R Z2217 u111 111) u123 123),Z3496⟩,⟨Z612,Z1464,Z2365,Z3739⟩,⟨Z816,Z1763,Z2681,Z3913⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2998,Z4011⟩⟩,⟨⟨⟨Z310,Z4134,Z310,Z310⟩,(R u82 Z1316 82),Z2255,Z3561⟩,⟨Z637,(R u32 Z1503 32),(R u63 Z2398 63),Z3799⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),Z3934⟩,⟨(R u82 Z1113 82),(R u40 Z2029 40),(R (R Z3199 u61 61) u64 64),Z4033⟩⟩,⟨⟨⟨(R Z404 u104 104),Z4153,(R Z404 u104 104),(R Z404 u104 104)⟩,(R Z1364 u59 59),Z2294,Z3619⟩,⟨Z705,(R u63 (R u32 Z1557 32) 63),Z2512,Z3839⟩,⟨Z961,Z1874,(R Z2801 u120 120),Z3954⟩,⟨Z1158,(R (R Z2114 u73 73) u97 97),Z3321,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4103,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R (R Z1230 u96 96) u120 120),(R u98 Z2163 98),Z3456⟩,⟨Z525,Z1424,Z2341,Z3703⟩,⟨(R u32 Z783 32),(R u34 (R u1 Z1669 1) 34),(R (R Z2619 u55 55) u59 59),Z3896⟩,⟨Z1032,(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125),(R (R Z3979 u60 60) u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4121,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1268,Z2223,Z3517⟩,⟨Z616,(R Z1471 u61 61),Z2375,Z3749⟩,⟨(R (R Z827 u79 79) u96 96),Z1778,Z2700,Z3918⟩,⟨(R u18 Z1077 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3111,Z4018⟩⟩,⟨⟨⟨Z320,(R Z4139 u60 60),Z320,Z320⟩,(R u82 Z1325 82),Z2259,Z3582⟩,⟨Z654,(R u32 Z1512 32),Z2435,Z3806⟩,⟨Z922,(R u98 Z1828 98),Z2753,Z3939⟩,⟨(R u82 Z1120 82),Z2067,(R u128 Z3216 128),Z4039⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4159,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1370,(R Z2302 u61 61),Z3635⟩,⟨Z719,(R u63 Z1566 63),(R (R Z2538 u81 81) u97 97),Z3849⟩,⟨(R u18 Z972 18),Z1881,(R u56 Z2872 56),(R Z3959 u60 60)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2122 34),Z3327,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4107,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1235,Z2174,Z3464⟩,⟨(R u67 Z546 67),Z1436,Z2355,Z3721⟩,⟨(R u32 Z787 32),(R u98 Z1737 98),(R (R Z2641 u119 119) u123 123),Z3902⟩,⟨Z1043,(R u98 Z1950 98),Z2971,Z3985⟩⟩,⟨⟨⟨Z288,Z4125,Z288,Z288⟩,(R (R Z1286 u73 73) u81 81),Z2236,Z3536⟩,⟨Z621,(R (R Z1495 u95 95) u125 125),Z2380,Z3763⟩,⟨(R u18 (R u1 Z838 1) 18),(R u67 Z1782 67),(R (R Z2721 u55 55) u61 61),Z3924⟩,⟨(R u18 Z1087 18),(R u40 Z2016 40),(R u128 Z3116 128),Z4024⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4143,(R u67 Z333 67),(R u67 Z333 67)⟩,(R u82 Z1332 82),Z2268,Z3596⟩,⟨Z671,(R u32 Z1516 32),(R u40 Z2453 40),Z3823⟩,⟨(R Z941 u3 3),(R Z1850 u104 104),Z2762,Z3944⟩,⟨Z1130,Z2080,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4043⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4166,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3642⟩,⟨Z725,(R u63 Z1573 63),(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨(R u82 Z998 82),(R (R Z1901 u69 69) u97 97),Z2912,(R Z3964 u79 79)⟩,⟨(R u56 Z1186 56),(R u34 Z2132 34),Z3337,(R Z4063 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),(R Z4112 u60 60),(R u67 Z174 67),(R u67 Z174 67)⟩,Z1247,(R Z2195 u59 59),Z3489⟩,⟨Z565,Z1447,Z2361,Z3732⟩,⟨(R u32 Z794 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3908⟩,⟨Z1051,(R u40 Z1962 40),Z2992,Z3999⟩⟩,⟨⟨⟨Z300,Z4130,Z300,Z300⟩,(R u18 Z1299 18),Z2250,Z3543⟩,⟨Z631,(R (R Z1499 u95 95) u125 125),(R u63 Z2390 63),Z3774⟩,⟨(R u82 Z906 82),(R u67 Z1792 67),Z2732,Z3930⟩,⟨(R u82 Z1103 82),(R u56 (R u40 Z2021 40) 56),Z3195,Z4028⟩⟩,⟨⟨⟨Z400,(R Z4149 u60 60),Z400,Z400⟩,Z1344,Z2276,Z3615⟩,⟨Z700,Z1535,(R (R Z2483 u104 104) u111 111),Z3830⟩,⟨(R u67 Z951 67),Z1860,Z2787,Z3950⟩,⟨(R Z1151 u55 55),Z2093,(R u128 (R (R Z3316 u96 96) u120 120) 128),(R Z4048 u60 60)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1394,Z2329,Z3661⟩,⟨Z747,(R u32 Z1623 32),(R u98 (R u82 Z2583 82) 98),Z3880⟩,⟨(R u82 Z1009 82),(R u40 (R u34 Z1906 34) 40),(R (R Z2933 u59 59) u61 61),(R Z3970 u79 79)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u98 Z2148 98),Z3385,Z4083⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
