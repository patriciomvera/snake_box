import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 95667712540696) (lf 548871) (lf 548871)) (lf 7046766631) (lf 14027432077) (lf 131957302051020)) (node (node (lf 114910844559501) (lf 15704809578) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607889) (lf 5973385237) (lf 8120901689)) (node (node (lf 119309428007063) (lf 15033983072) (lf 119309428007063) (lf 119309428007063)) (lf 1116994424628641944) (lf 990912328639266970) (lf 3260709)) (node (lf 18144022470673) (lf 1745101) (lf 16309379299) (lf 3514795))) (node (node (node (lf 10134560903) (lf 100066027552796) (lf 10134560903) (lf 10134560903)) (lf 32438747504683) (lf 53331750412361) (lf 1657386792527921200)) (node (node (lf 5570256915) (lf 123156980039726) (lf 5570256915) (lf 5570256915)) (lf 1089973376418857106) (lf 14967054535) (lf 1711436585126035516)) (node (node (lf 50029725442067) (lf 131955220676686) (lf 50029725442067) (lf 50029725442067)) (lf 35738222026797) (lf 123709890977949) (lf 3522871)) (node (lf 53328528744465) (lf 5973352521) (lf 130857454813382) (lf 3342701))) (node (node (node (lf 900812294652502150) (lf 12214255646) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094042157) (lf 132506252353741) (lf 134706483716307)) (node (node (lf 86321931657363) (lf 131953610063926) (lf 86321931657363) (lf 86321931657363)) (lf 101717107957927) (lf 66526963769417) (lf 3260675)) (node (node (lf 120409073868947) (lf 138553498501216) (lf 120409073868947) (lf 120409073868947)) (lf 105565801365660) (lf 9298167940976811278492) (lf 3195205)) (node (lf 1008911880453062800) (lf 50033081278475) (lf 136905372803241) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 12214255651) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622097) (lf 12470512450370236071954) (lf 139104664576213)) (node (node (lf 12282159251) (lf 12885450816) (lf 12282159251) (lf 12282159251)) (lf 66524816023605) (lf 123709622395033) (lf 3424537)) (node (lf 121508719763613) (lf 1597507) (lf 1585320401323032608) (lf 3539279)) (node (lf 1376418) (lf 8634004080183119200394) (lf 1071986469458493610) (lf 102264245534736)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 7046897705) (lf 8707854109071898132620) (lf 1974511)) (node (node (lf 936845489248239752) (lf 16241680498) (lf 936845489248239752) (lf 936845489248239752)) (lf 1466419) (lf 14832804051) (lf 136905641238745)) (node (node (lf 119309428007049) (lf 16107044931) (lf 119309428007049) (lf 119309428007049)) (lf 1414163272303001642) (lf 53332555817037) (lf 3309863)) (node (lf 35736342749209) (lf 13893181639) (lf 893029) (lf 3309923))) (node (node (node (lf 13355901063) (lf 13087506460) (lf 13355901063) (lf 13355901063)) (lf 90067113590792198824411146) (lf 62128917192781) (lf 132507057856721)) (node (node (lf 10403094675) (lf 133052584837166) (lf 10403094675) (lf 10403094675)) (lf 4094107701) (lf 14967005335) (lf 139104127525053)) (node (node (lf 50029859659795) (lf 123159932829786) (lf 50029859659795) (lf 50029859659795)) (lf 68723570860077) (lf 121510733389981) (lf 3506491)) (node (lf 106113677893785) (lf 14027399367) (lf 130857051930790) (lf 3457393))) (node (node (node (lf 614411) (lf 1597470) (lf 614411) (lf 614411)) (lf 3288719403) (lf 123709085524113) (lf 134156727894226)) (node (node (lf 1237015) (lf 105565599039546) (lf 1237015) (lf 1237015)) (lf 101167352135846) (lf 16711885013) (lf 3482023)) (node (node (lf 981886983818403986) (lf 16643981413) (lf 981886983818403986) (lf 981886983818403986)) (lf 1581121) (lf 1843423) (lf 3342661)) (node (lf 417827) (lf 120410416455883) (lf 59930564976683) (lf 3391869))) (node (node (node (lf 3154370577) (lf 12885426211) (lf 3154370577) (lf 3154370577)) (lf 62125695672337) (lf 133605361361107) (lf 138554908754132)) (node (node (lf 48932092846103) (lf 123158187999296) (lf 48932092846103) (lf 48932092846103)) (lf 106115288719529) (lf 1794139) (lf 3391773)) (node (lf 121508719730829) (lf 811075) (lf 123710025212065) (lf 3342675)) (node (lf 96218610196615) (lf 5436448843) (lf 68727060930667) (lf 113259361976336)))) (node (node (node (node (lf 1597579) (lf 128653061865496) (lf 1597579) (lf 1597579)) (lf 15637749927) (lf 8781650092566125297862) (lf 16040943823)) (node (node (lf 1204243) (lf 16912769148) (lf 1204243) (lf 1204243)) (lf 63225878437907) (lf 14564368533) (lf 136905574121656)) (node (node (lf 7969822186296669536392) (lf 16643981379) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399648939) (lf 68725987057749) (lf 3326251)) (node (lf 53330676293663) (lf 1695943) (lf 15638225063) (lf 3309929))) (node (node (node (lf 84122371432583) (lf 128653330300956) (lf 84122371432583) (lf 84122371432583)) (lf 129205167022219) (lf 132505178595533) (lf 1085498367919390896)) (node (node (lf 14161207443) (lf 105565330604086) (lf 14161207443) (lf 14161207443)) (lf 93091568025198314593337364) (lf 999917878626533526) (lf 139104060407996)) (node (node (lf 50031738707987) (lf 133055537627226) (lf 50031738707987) (lf 50031738707987)) (lf 68723839311917) (lf 139103322218701) (lf 3375425)) (node (lf 123708011454621) (lf 14564335817) (lf 13282196222757233557544) (lf 3277173))) (node (node (node (lf 13624254603) (lf 827422) (lf 13624254603) (lf 13624254603)) (lf 130853696299178) (lf 8265082710607389065360) (lf 2007157)) (node (node (lf 30238247673863) (lf 119859250413626) (lf 30238247673863) (lf 30238247673863)) (lf 100617260679318) (lf 15101272217) (lf 3326217)) (node (node (lf 85837127663781805736280084) (lf 138554169589866) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1441187618913452064) (lf 1827023) (lf 3342663)) (node (lf 1466531) (lf 120410282221707) (lf 1630361895557480490) (lf 3539325))) (node (node (node (lf 5301854219) (lf 13825064995) (lf 5301854219) (lf 5301854219)) (lf 97318524493969) (lf 133605361344659) (lf 942135)) (node (node (lf 84628054252200188107210760) (lf 133053792796736) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297257) (lf 1558296054712582170) (lf 3408159)) (node (lf 8117414157133615939724) (lf 1859779) (lf 1013431976714764496) (lf 3490139)) (node (lf 11342766215) (lf 5436448781) (lf 68726792478765) (lf 128652524994576)))) (node (node (node (node (lf 73735) (lf 138548666662936) (lf 73735) (lf 73735)) (lf 12416524425) (lf 1071978771065200838) (lf 16040714415)) (node (node (lf 5570207763) (lf 11677491246) (lf 5570207763) (lf 5570207763)) (lf 133602945163411) (lf 9003002018649834406036) (lf 2072701)) (node (node (lf 17044376608787) (lf 119860592590926) (lf 17044376608787) (lf 17044376608787)) (lf 103366643761306) (lf 105181121517887267174711324) (lf 3522863)) (node (lf 35736342732817) (lf 1646665) (lf 16040878279) (lf 3457387))) (node (node (node (lf 92919001391241) (lf 138548935098396) (lf 92919001391241) (lf 92919001391241)) (lf 3288703019) (lf 114912858284177) (lf 7852679251)) (node (node (lf 7748434236364146507923) (lf 119858981978166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825655831) (lf 122059885166742) (lf 3162371)) (node (node (lf 120407060603027) (lf 128657893703776) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187741) (lf 139103053652125) (lf 3506497)) (node (lf 123708011454609) (lf 8560262142083443769480) (lf 16712016073) (lf 3211639))) (node (node (node (lf 909820593553113227) (lf 16643981342) (lf 909820593553113227) (lf 909820593553113227)) (lf 35737416622125) (lf 8855446076609772716176) (lf 68727597867061)) (node (node (lf 100615582834835) (lf 131953878499386) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558553) (lf 136904298930389) (lf 3277077)) (node (node (lf 121506840682651) (lf 136355683172466) (lf 121506840682651) (lf 121506840682651)) (lf 106115490054320) (lf 53332555735073) (lf 3359055)) (node (lf 368681) (lf 129206509461643) (lf 130307900137643) (lf 9663922192))) (node (node (node (lf 9961593105863934033926) (lf 15033172003) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 132503030849681) (lf 6241820755) (lf 8121131097)) (node (node (lf 101715631349911) (lf 13826023502) (lf 101715631349911) (lf 101715631349911)) (lf 136902151184537) (lf 999920078253867210) (lf 3522847)) (node (lf 2080595991) (lf 1679555) (lf 1013431976446263456) (lf 3375457)) (node (lf 12282290311) (lf 15906480331) (lf 132507057873101) (lf 138548129792016))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 100065759117336) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825606697) (lf 15906611405) (lf 138554371817676)) (node (node (lf 114910844559497) (lf 16107044899) (lf 114910844559497) (lf 114910844559497)) (lf 864788446912512144) (lf 6241820693) (lf 66528306077785)) (node (node (lf 119307817394325) (lf 1597541) (lf 119307817394325) (lf 119307817394325)) (lf 1116998273120665752) (lf 999919527894007962) (lf 3309861)) (node (lf 35736342749213) (lf 116561924391106) (lf 1089999767919411362) (lf 3539297))) (node (node (node (lf 11208302727) (lf 102265050841116) (lf 11208302727) (lf 11208302727)) (lf 58827831877675) (lf 62128917192783) (lf 1657386792527724592)) (node (node (lf 5570453523) (lf 11677769774) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 14967054487) (lf 139104664527069)) (node (node (lf 50029725442059) (lf 133054732320846) (lf 50029725442059) (lf 50029725442059)) (lf 35738222026781) (lf 139103053766869) (lf 3359035)) (node (lf 53330676293657) (lf 7047094345) (lf 130857454813350) (lf 3285391))) (node (node (node (lf 1138699) (lf 12482723870) (lf 1138699) (lf 1138699)) (lf 7315267629) (lf 123709085556881) (lf 134706483716275)) (node (node (lf 117108525703317) (lf 133053121708086) (lf 117108525703317) (lf 117108525703317)) (lf 101717107957911) (lf 53332287234073) (lf 3293443)) (node (node (lf 120409073868939) (lf 15704342629) (lf 120409073868939) (lf 120409073868939)) (lf 138551351550138) (lf 9298154428528259072156) (lf 3227973)) (node (lf 1008911880453030032) (lf 58829174300683) (lf 136904835670185) (lf 3187075))) (node (node (node (lf 112159850864778) (lf 12215148598) (lf 112159850864778) (lf 112159850864778)) (lf 62126769446959) (lf 14698586323) (lf 139104933028053)) (node (node (lf 12282159239) (lf 13087801408) (lf 12282159239) (lf 12282159239)) (lf 35737953443865) (lf 136904298930329) (lf 3490073)) (node (lf 103914386137229) (lf 581699) (lf 1585320401054597152) (lf 3162451)) (node (lf 1368103) (lf 8634058123378647646346) (lf 1062978719843958954) (lf 105562780467216)))) (node (node (node (node (lf 1597575) (lf 113259898847256) (lf 1597575) (lf 1597575)) (lf 11879653543) (lf 1695823) (lf 16175194319)) (node (node (lf 936845490254913676) (lf 16643981347) (lf 936845490254913676) (lf 936845490254913676)) (lf 32439284441139) (lf 16443416787) (lf 136905641107641)) (node (node (lf 6789122479188201341064) (lf 16107724912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1414163272303001626) (lf 68725987057755) (lf 3326247)) (node (lf 53328528793625) (lf 13893181639) (lf 958565) (lf 3342691))) (node (node (node (lf 13356032135) (lf 113260167282716) (lf 13356032135) (lf 13356032135)) (lf 102816082649227) (lf 62128917192777) (lf 132507057660081)) (node (node (lf 12013707411) (lf 136351119769646) (lf 12013707411) (lf 12013707411)) (lf 7852204085) (lf 14161600663) (lf 139104597410012)) (node (node (lf 32437673615371) (lf 14630559834) (lf 32437673615371) (lf 32437673615371)) (lf 68723570860061) (lf 139103053766813) (lf 3522875)) (node (lf 123705863938201) (lf 14564270279) (lf 1908841) (lf 3482023))) (node (node (node (lf 2885902347) (lf 13825064990) (lf 2885902347) (lf 2885902347)) (lf 1360113478899417126) (lf 132505178546321) (lf 134156727894194)) (node (node (lf 17044108140563) (lf 12482797626) (lf 17044108140563) (lf 17044108140563)) (lf 101167352135830) (lf 14564368537) (lf 3514795)) (node (node (lf 981886983818403978) (lf 16912449637) (lf 981886983818403978) (lf 981886983818403978)) (lf 35738222010417) (lf 15101321423) (lf 3162439)) (node (lf 811043) (lf 129206509478091) (lf 1630362445917470794) (lf 3416479))) (node (node (node (lf 5301854225) (lf 12886237248) (lf 5301854225) (lf 5301854225)) (lf 62126769446953) (lf 16309248211) (lf 138555110105300)) (node (node (lf 84626873552489231146975240) (lf 12885729344) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106115288719513) (lf 51133398278171) (lf 3490077)) (node (lf 6936696433977169445004) (lf 1630403) (lf 123709890961617) (lf 3359067)) (node (lf 11745435815) (lf 6241755211) (lf 62129722712141) (lf 119856431841296)))) (node (node (node (node (lf 1335443) (lf 131951596797976) (lf 1335443) (lf 1335443)) (lf 12416589993) (lf 999913480378728646) (lf 16040943791)) (node (node (lf 1543675923) (lf 100067235512366) (lf 1543675923) (lf 1543675923)) (lf 92487031301390908245950482) (lf 16443482325) (lf 136905573990584)) (node (node (lf 7969822190145161576584) (lf 16644595832) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399648923) (lf 53332555767837) (lf 3359023)) (node (lf 18143888220177) (lf 13893165191) (lf 16040927431) (lf 3342697))) (node (node (node (lf 110510650499207) (lf 131951865233436) (lf 110510650499207) (lf 110510650499207)) (lf 837765199679471754) (lf 114912858316945) (lf 1085498367650955440)) (node (node (lf 12013756563) (lf 12214362166) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 122060287918230) (lf 1139544861982818492)) (node (node (lf 50031738707979) (lf 136354072559706) (lf 50031738707979) (lf 50031738707979)) (lf 68723839311901) (lf 123709890863261) (lf 3408193)) (node (lf 106113677861009) (lf 15638077641) (lf 16712081641) (lf 3309941))) (node (node (node (lf 11476885643) (lf 15704342558) (lf 11476885643) (lf 11476885643)) (lf 130853696299174) (lf 8855378520966094717072) (lf 68727597867123)) (node (node (lf 30238650327059) (lf 123157785346106) (lf 30238650327059) (lf 30238650327059)) (lf 1515577) (lf 16711885001) (lf 3162383)) (node (node (lf 85837127663781805736280076) (lf 133057014022256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1441187618913386528) (lf 1843297) (lf 3162443)) (node (lf 1859747) (lf 129206375243915) (lf 131407546245291) (lf 3383707))) (node (node (node (lf 3154370567) (lf 13825761358) (lf 3154370567) (lf 3154370567)) (lf 132503030849705) (lf 8929206032956583854226) (lf 205616728391734)) (node (node (lf 84122774184073) (lf 136352327729216) (lf 84122774184073) (lf 84122774184073)) (lf 136901614297241) (lf 1558295504352788506) (lf 3440927)) (node (lf 8117414155484147122316) (lf 696393) (lf 8302034753247350751392) (lf 3539291)) (node (lf 100617059360903) (lf 7315628109) (lf 110016824868412175078228012) (lf 131951059927056)))) (node (node (node (node (lf 188423) (lf 10469228572) (lf 188423) (lf 188423)) (lf 15637881001) (lf 1071978770998051014) (lf 1974385)) (node (node (lf 3422740499) (lf 13087653934) (lf 3422740499) (lf 3422740499)) (lf 133603213598867) (lf 14967054547) (lf 1711436585663037532)) (node (node (lf 17044376608779) (lf 123159127523406) (lf 17044376608779) (lf 17044376608779)) (lf 102816283967642) (lf 123709890978005) (lf 3162419)) (node (lf 53328528777233) (lf 5973286983) (lf 16040878247) (lf 3506539))) (node (node (node (lf 110511187435657) (lf 286750) (lf 110511187435657) (lf 110511187435657)) (lf 4094009387) (lf 132506252353743) (lf 7852679219)) (node (node (lf 29138736029715) (lf 123157516910646) (lf 29138736029715) (lf 29138736029715)) (lf 3691405351) (lf 1777753) (lf 3187075)) (node (node (lf 102814874558603) (lf 131956428636256) (lf 102814874558603) (lf 102814874558603)) (lf 139101174472891) (lf 9298167940976811344076) (lf 3522881)) (node (lf 864779649611399312) (lf 1663051) (lf 16712016041) (lf 3252619))) (node (node (node (lf 86321394720907) (lf 16912449566) (lf 86321394720907) (lf 86321394720907)) (lf 62125695688749) (lf 1728595) (lf 112434528969722038816768052)) (node (node (lf 10268893331) (lf 133053390143546) (lf 10268893331) (lf 10268893331)) (lf 66524816023607) (lf 123709622493337) (lf 3211543)) (node (node (lf 121508719730843) (lf 138554706460786) (lf 121508719730843) (lf 121508719730843)) (lf 106115490054304) (lf 53332287299617) (lf 3408207)) (node (lf 434217) (lf 129207314768011) (lf 131407411962027) (lf 10939924496))) (node (node (node (lf 1187857) (lf 15033720928) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 7852433491) (lf 8121131065)) (node (node (lf 119307817394327) (lf 14630469699) (lf 119307817394327) (lf 119307817394327)) (lf 136901614182553) (lf 8191345281055680184474) (lf 3178789)) (node (lf 1288047087694594070) (lf 1745091) (lf 1013430876934635680) (lf 3408225)) (node (lf 6715398561535624495238) (lf 13758980237) (lf 139104127639757) (lf 85772107743256))))) (node (node (node (node (node (lf 1138823) (lf 102264782405656) (lf 1138823) (lf 1138823)) (lf 3288670217) (lf 14832738445) (lf 138554573168844)) (node (node (lf 792721505079361672) (lf 16107462768) (lf 792721505079361672) (lf 792721505079361672)) (lf 1080969475564880040) (lf 7852433429) (lf 66527500640313)) (node (node (lf 119307280490633) (lf 15704342595) (lf 119307280490633) (lf 119307280490633)) (lf 1531963) (lf 1810525) (lf 3326245)) (node (lf 53328528793629) (lf 1630279) (lf 827491) (lf 3162467))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (lf 58827831894059) (lf 53331750412305) (lf 1657386792259289136)) (node (node (lf 82814444134824463330082835) (lf 128654538260526) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187605) (lf 14564253847) (lf 139104664527037)) (node (node (lf 50031738724379) (lf 136353267253326) (lf 50031738724379) (lf 50031738724379)) (lf 68723839311931) (lf 121510733455517) (lf 3391803)) (node (lf 53330676293649) (lf 5436416009) (lf 127558517047462) (lf 3375473))) (node (node (node (lf 106507) (lf 12885426206) (lf 106507) (lf 106507)) (lf 7315365933) (lf 132505178579089) (lf 134706483585203)) (node (node (lf 116558434312338) (lf 136351656640566) (lf 116558434312338) (lf 116558434312338)) (lf 101717107859607) (lf 66526963769369) (lf 3326211)) (node (node (lf 837755303000948874) (lf 16107044965) (lf 837755303000948874) (lf 837755303000948874)) (lf 138551150198940) (lf 9298167940976408625308) (lf 3260741)) (node (lf 319523) (lf 99739700883462732043010058) (lf 1117024664621220008) (lf 3219847))) (node (node (node (lf 2080514055) (lf 12482723875) (lf 2080514055) (lf 2080514055)) (lf 62125695688721) (lf 16309199059) (lf 138555110105330)) (node (node (lf 819738705199775878) (lf 113262583201856) (lf 819738705199775878) (lf 819738705199775878)) (lf 66524816023593) (lf 136903761928345) (lf 3522841)) (node (lf 121506572181645) (lf 614467) (lf 12986944727638820388896) (lf 3277139)) (node (lf 10846928731713944436742) (lf 8634058124478159274122) (lf 1071985919098699946) (lf 9664225296)))) (node (node (node (node (lf 1204363) (lf 119856968712216) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 5436465227) (lf 16175194287)) (node (node (lf 936845490254913672) (lf 16644333688) (lf 936845490254913672) (lf 936845490254913672)) (lf 32439284424723) (lf 14832836821) (lf 136904835801273)) (node (node (lf 7969714099905612644488) (lf 16241279043) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414163272302936090) (lf 53332555816989) (lf 3244331)) (node (lf 35736342749201) (lf 1646791) (lf 16040927459) (lf 3178857))) (node (node (node (lf 891803995751907463) (lf 119857237147676) (lf 891803995751907463) (lf 891803995751907463)) (lf 129205167055019) (lf 62128917192721) (lf 1085498367919587536)) (node (node (lf 10403111059) (lf 138550143057966) (lf 10403111059) (lf 10403111059)) (lf 4094074901) (lf 14966907031) (lf 139104597409980)) (node (node (lf 50029859659787) (lf 128657491050586) (lf 50029859659787) (lf 50029859659787)) (lf 68723839311925) (lf 139103322218709) (lf 3326269)) (node (lf 106113677893777) (lf 15638012103) (lf 66528037642313) (lf 3506545))) (node (node (node (lf 10403029131) (lf 14630469662) (lf 10403029131) (lf 10403029131)) (lf 96768768688294) (lf 132506252353681) (lf 134156727763122)) (node (node (lf 17044108140551) (lf 13087752250) (lf 17044108140551) (lf 17044108140551)) (lf 828762948696850582) (lf 15101272265) (lf 3547567)) (node (node (lf 981886983751221386) (lf 131957099724906) (lf 981886983751221386) (lf 981886983751221386)) (lf 35738221944865) (lf 1827035) (lf 3211591)) (node (lf 1368227) (lf 113813212455051) (lf 1630362445917470762) (lf 3473789))) (node (node (node (lf 5301985297) (lf 1335363) (lf 5301985297) (lf 5301985297)) (lf 62126769446929) (lf 14698569875) (lf 991347)) (node (node (lf 84628054144109948558278664) (lf 128655746220096) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 136902151184567) (lf 1558296054712647754) (lf 3522845)) (node (lf 8117288054694580748428) (lf 1663171) (lf 123709890961569) (lf 3391835)) (node (lf 100616656707719) (lf 7315497035) (lf 62129722712109) (lf 123154966773776)))) (node (node (node (node (lf 1597587) (lf 133051108442136) (lf 1597587) (lf 1597587)) (lf 11879653513) (lf 1071971074416656582) (lf 1958095)) (node (node (lf 1812111379) (lf 102266258800686) (lf 1812111379) (lf 1812111379)) (lf 102816619585683) (lf 14832803989) (lf 1121530463204868280)) (node (node (lf 7969822190145161560200) (lf 16912449603) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366643826858) (lf 68725987057741) (lf 3408175)) (node (lf 35736342732825) (lf 13893165191) (lf 16040927399) (lf 3359083))) (node (node (node (lf 92919001325703) (lf 133051376877596) (lf 92919001325703) (lf 92919001325703)) (lf 1053937981793255562) (lf 123709085573321) (lf 1990771)) (node (node (lf 14161240211) (lf 13087719478) (lf 14161240211) (lf 14161240211)) (lf 3825655859) (lf 118761350283414) (lf 1958111)) (node (node (lf 85231410240267290920763402) (lf 138553095848026) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 68723570810909) (lf 139103322218653) (lf 3440961)) (node (lf 123705863905425) (lf 14027399305) (lf 16175145161) (lf 3342709))) (node (node (node (lf 13624369291) (lf 16107044894) (lf 13624369291) (lf 13624369291)) (lf 130853629149350) (lf 8855446076609906966672) (lf 68727329415221)) (node (node (lf 30238650327047) (lf 12483076154) (lf 30238650327047) (lf 30238650327047)) (lf 35737953558581) (lf 14564270233) (lf 3424531)) (node (node (lf 88521223397525) (lf 136355548954736) (lf 88521223397525) (lf 88521223397525)) (lf 1441187618644951072) (lf 53332555800657) (lf 3195211)) (node (lf 368675) (lf 129207314800843) (lf 130307900334283) (lf 83572547584016))) (node (node (node (lf 5301854215) (lf 14630469667) (lf 5301854215) (lf 5301854215)) (lf 106114751783057) (lf 1744981) (lf 2039929)) (node (node (lf 101715094462613) (lf 138551351017536) (lf 101715094462613) (lf 101715094462613)) (lf 106115288604825) (lf 121510733439179) (lf 3473695)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 1013431976714764448) (lf 3244381)) (node (lf 12282355879) (lf 14027432139) (lf 110016824881924623227781164) (lf 133050571571216)))) (node (node (node (node (lf 319495) (lf 10940022812) (lf 319495) (lf 319495)) (lf 15637749897) (lf 1712209) (lf 62129722695761)) (node (node (lf 5570224147) (lf 113261375242286) (lf 5570224147) (lf 5570224147)) (lf 837769598262853778) (lf 14564352199) (lf 1711436585663037500)) (node (node (lf 32437673631771) (lf 13825253454) (lf 32437673631771) (lf 32437673631771)) (lf 1548349) (lf 123709890977997) (lf 3309875)) (node (lf 53330676293661) (lf 7047028807) (lf 15235342503) (lf 3539307))) (node (node (node (lf 110512261177481) (lf 1335326) (lf 110512261177481) (lf 110512261177481)) (lf 3020251149) (lf 123709085573265) (lf 64329148424243)) (node (node (lf 10182981059645284720658) (lf 12214640694) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3691405335) (lf 66526963769429) (lf 3195139)) (node (node (lf 120407060603019) (lf 133055940280416) (lf 120407060603019) (lf 120407060603019)) (lf 139100906021021) (lf 8265136760400524181660) (lf 3547567)) (node (lf 1008894837687255184) (lf 50033081294923) (lf 15638012073) (lf 3342711))) (node (node (node (lf 112709673787531) (lf 11677319203) (lf 112709673787531) (lf 112709673787531)) (lf 35737416622121) (lf 63228026200147) (lf 139104933028083)) (node (node (lf 10268893319) (lf 136351925076026) (lf 10268893319) (lf 10268893319)) (lf 66524279136281) (lf 136903762026649) (lf 3277079)) (node (node (lf 103914654638229) (lf 138555109113976) (lf 103914654638229) (lf 103914654638229)) (lf 106115489988768) (lf 1585320401323098192) (lf 3457359)) (node (lf 10773348927599370633250) (lf 8634058124478226456770) (lf 1071986469458690250) (lf 95667175669776))) (node (node (node (lf 3288604689) (lf 1335397) (lf 3288604689) (lf 3288604689)) (lf 132504104607913) (lf 6241853525) (lf 8121032793)) (node (node (lf 101715094462601) (lf 14631329882) (lf 101715094462601) (lf 101715094462601)) (lf 864792845495894168) (lf 999920078253867162) (lf 3195173)) (node (lf 1318945) (lf 1679561) (lf 1859683) (lf 3473761)) (node (lf 1384489) (lf 14832771277) (lf 139104396091597) (lf 10200793112))))) (node (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (lf 7046832169) (lf 15906480269) (lf 16175194347)) (node (node (lf 936836693155217544) (lf 16241279011) (lf 936836693155217544) (lf 936836693155217544)) (lf 1080961229026295952) (lf 14564368595) (lf 13872496542763149099064)) (node (node (lf 119309428072601) (lf 15705071722) (lf 119309428072601) (lf 119309428072601)) (lf 33539064422427) (lf 53332555817045) (lf 3162407)) (node (lf 18144022437905) (lf 1468213065706651654) (lf 860261) (lf 3195235))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (lf 58827831861259) (lf 62127843434513) (lf 132507192107217)) (node (node (lf 10134659219) (lf 131953073193006) (lf 10134659219) (lf 10134659219)) (lf 7852171315) (lf 14967005383) (lf 139104664395965)) (node (node (lf 32437673615379) (lf 138552290541646) (lf 32437673615379) (lf 32437673615379)) (lf 68723570860085) (lf 139103053766861) (lf 3473723)) (node (lf 88521223381137) (lf 7047159881) (lf 130857454583974) (lf 3408241))) (node (node (node (lf 221195) (lf 548894) (lf 221195) (lf 221195)) (lf 1433647) (lf 132506252353737) (lf 133605898215603)) (node (node (lf 116558702747794) (lf 138550679928886) (lf 116558702747794) (lf 116558702747794)) (lf 100617327796375) (lf 15101272277) (lf 3350935)) (node (node (lf 981870491076804746) (lf 16241279077) (lf 981870491076804746) (lf 981870491076804746)) (lf 138551351550108) (lf 15101321435) (lf 3293509)) (node (lf 352291) (lf 99740291233316286277107722) (lf 1925227) (lf 3375485))) (node (node (node (lf 5301739527) (lf 12483584058) (lf 5301739527) (lf 5301739527)) (lf 62126769446957) (lf 14295916691) (lf 136355885498580)) (node (node (lf 1253401) (lf 119859653066816) (lf 1253401) (lf 1253401)) (lf 66524816023577) (lf 9150593986187708924056) (lf 3244315)) (node (lf 121508719730837) (lf 680003) (lf 123710025212121) (lf 3293523)) (node (lf 100617059377319) (lf 1679437) (lf 1941613) (lf 13087408144)))) (node (node (node (node (lf 1335435) (lf 123155503644696) (lf 1335435) (lf 1335435)) (lf 11342766217) (lf 1504246261309063238) (lf 1958123)) (node (node (lf 7674638256168252833928) (lf 16912449571) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878470707) (lf 16443449557) (lf 136905574121688)) (node (node (lf 7969822190145161576596) (lf 16241942642) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1414162721943142426) (lf 68725718605853) (lf 3309867)) (node (lf 53328528793617) (lf 13490512007) (lf 15638225095) (lf 3211625))) (node (node (node (lf 9740205152083120300038) (lf 123155772080156) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129204361715851) (lf 123709085573325) (lf 1085498367919587504)) (node (node (lf 12013723795) (lf 102266795671606) (lf 12013723795) (lf 12013723795)) (lf 7852236853) (lf 122060287918278) (lf 139104597278908)) (node (node (lf 50031738740763) (lf 131956025983066) (lf 50031738740763) (lf 50031738740763)) (lf 35738221912093) (lf 123709890928797) (lf 3350935)) (node (lf 123705863938193) (lf 13490512009) (lf 66528037642281) (lf 3539313))) (node (node (node (lf 11476770955) (lf 15033171998) (lf 11476770955) (lf 11476770955)) (lf 1071953480082866342) (lf 8855446076609906966728) (lf 133605831098546)) (node (node (lf 30238650343447) (lf 113262180548666) (lf 30238650343447) (lf 30238650343447)) (lf 101167352037526) (lf 16711950553) (lf 3383707)) (node (node (lf 1286173) (lf 136355146301546) (lf 1286173) (lf 1286173)) (lf 1441187618913452080) (lf 14967070927) (lf 3293511)) (node (lf 1400995) (lf 129207314784459) (lf 1630362445917274154) (lf 3506557))) (node (node (node (lf 3154370571) (lf 1597603) (lf 3154370571) (lf 3154370571)) (lf 106114751783081) (lf 16309182611) (lf 991287)) (node (node (lf 84628054252200188107210772) (lf 131954281152576) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107875993) (lf 1558296054712647706) (lf 3359007)) (node (lf 8117414157133615939732) (lf 1728707) (lf 123709890896033) (lf 3473755)) (node (lf 12282306727) (lf 6241787981) (lf 68726792478797) (lf 9664503824)))) (node (node (node (node (lf 873787397950750854) (lf 136349643374616) (lf 873787397950750854) (lf 873787397950750854)) (lf 15637815465) (lf 1071978771065200842) (lf 1958063)) (node (node (lf 3422724115) (lf 105564793733166) (lf 3422724115) (lf 3422724115)) (lf 133603213631667) (lf 16443416725) (lf 136904768684216)) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (lf 103366643826842) (lf 68725987057693) (lf 3457327)) (node (lf 53328528777241) (lf 1630343) (lf 15637995687) (lf 3391851))) (node (node (node (lf 110511187370119) (lf 136349911810076) (lf 110511187370119) (lf 110511187370119)) (lf 1053944578863022218) (lf 132505178595529) (lf 7852679267)) (node (node (lf 14161436819) (lf 113261912113206) (lf 14161436819) (lf 14161436819)) (lf 3825655847) (lf 122060287819926) (lf 1949918)) (node (node (lf 102814874558611) (lf 15033213024) (lf 102814874558611) (lf 102814874558611)) (lf 95509714816837451367415836) (lf 139103053717661) (lf 3473729)) (node (lf 123708011454617) (lf 15638143177) (lf 16175145129) (lf 3162487))) (node (node (node (lf 13624500363) (lf 16241279006) (lf 13624500363) (lf 13624500363)) (lf 1450033) (lf 8855446076609906933904) (lf 68727597867093)) (node (node (lf 10256632912558071889926) (lf 128655343566906) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 35737953558569) (lf 16711884953) (lf 3178773)) (node (node (lf 103914654638235) (lf 138554572243056) (lf 103914654638235) (lf 103914654638235)) (lf 869298094524989600) (lf 53332555800609) (lf 3244363)) (node (lf 434211) (lf 120410416439435) (lf 130307900334251) (lf 85771570872336))) (node (node (node (lf 5301985311) (lf 14631067738) (lf 5301985311) (lf 5301985311)) (lf 132504104607919) (lf 5973385299) (lf 8121131113)) (node (node (lf 119307280507029) (lf 13825065027) (lf 119307280507029) (lf 119307280507029)) (lf 136902151184553) (lf 121510733373595) (lf 3490079)) (node (lf 2214846491) (lf 1646787) (lf 1013431976714698912) (lf 3318163)) (node (lf 11745419399) (lf 14832738507) (lf 139104396091627) (lf 136349106503696)))) (node (node (node (node (lf 581639) (lf 95667980976156) (lf 581639) (lf 581639)) (lf 1400875) (lf 53331750412365) (lf 1657386792527921232)) (node (node (lf 3422773267) (lf 119858445107246) (lf 3422773267) (lf 3422773267)) (lf 1089971177395601554) (lf 14564352151) (lf 1711436585662906428)) (node (node (lf 50029859676187) (lf 128656685744206) (lf 50029859676187) (lf 50029859676187)) (lf 35738222026805) (lf 139103322218715) (lf 3473717)) (node (lf 35736342700049) (lf 4899528713) (lf 16040648871) (lf 3244397))) (node (node (node (lf 900812294115631238) (lf 11677319198) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315234859) (lf 132505178595473) (lf 7718330451)) (node (node (lf 10182981059645553156114) (lf 128655075131446) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11437233557518980268054) (lf 53332287332377) (lf 3227907)) (node (node (lf 120409073885339) (lf 136354475212896) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472861) (lf 9298167940976811344028) (lf 3178821)) (node (lf 1008911880453062808) (lf 58829979639883) (lf 136905372803273) (lf 3424633))) (node (node (node (lf 112710479093899) (lf 11678277678) (lf 112710479093899) (lf 112710479093899)) (lf 62125695688745) (lf 63228026183699) (lf 136905641320661)) (node (node (lf 12282175639) (lf 138550948364346) (lf 12282175639) (lf 12282175639)) (lf 35737953542169) (lf 136904298930377) (lf 3375385)) (node (lf 103914654638221) (lf 106115221553312) (lf 1585320401323098144) (lf 3490127)) (node (lf 1384611) (lf 8043708269824413548682) (lf 1071986469458690218) (lf 100065222246416))) (node (node (node (lf 114908697043081) (lf 15704342563) (lf 114908697043081) (lf 114908697043081)) (lf 132503030800529) (lf 7852466261) (lf 8121032761)) (node (node (lf 119307280507017) (lf 15033172035) (lf 119307280507017) (lf 119307280507017)) (lf 1116998273120780456) (lf 999920078253801626) (lf 3227941)) (node (lf 18144022470681) (lf 1745097) (lf 13060808269526108487714) (lf 3490145)) (node (lf 3825541159) (lf 15906513101) (lf 138554573168874) (lf 10939990040))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ca4afc46b095d 0x9b444b49618b12 0x98c3f1496384ca 0x103a4b1c9630fba) (w 0x191425949658846 0xec41c149678596 0x106c1d4841692d3 0x25b63e986ee92d7)) (q (w 0x25c60bd896f8e62 0x204a4b9c7d30e61 0x25d64aa893b098a 0x6444bbc12f02f5) (w 0x25e6499885911ba 0x1efa39dc6cd0e75 0x25ee39a87bf8f82 0x16824bec12f11a5))) (q (q (w 0x13541c1497f8b02 0x1c4e3e987129303 0x1de24c1c1910ac5 0x1f4c391498592da) (w 0x215421687d88e47 0x1d1c3bb8702930f 0x158a4c4c37503ba 0xf5427c498b834a)) (q (w 0x263e16982ca931b 0x25a24c8c2110b89 0x265620c899387ea 0x1e924cbc3f50831) (w 0x10e41c149998fa6 0xf341c1499b8866 0x1be636686f8933b 0x17cc3a187bb0f3d)))) (q (q (q (w 0x8b412a45f386ea 0x268610f8318933f 0xd524d1c41d0831 0x143441949a584c6) (w 0xc8c41949a7925e 0x26ae06482ca9353 0x106a4d6c0dd096d 0x6343f64995932a)) (q (w 0x1a1431249af8322 0x1de43d283550ac6 0xa6c00b46858e62 0x1f0c38d49b183a2) (w 0x1c6e0ee82930df6 0x1a724d9c325069d 0x18824dac659064e 0x12da4dbc25f0b5e))) (q (q (w 0x1cc24dcc3a90762 0xd4418489bb8e46 0x18b24dec191064a 0x121c4c949bf8bee) (w 0x13fc27e85750aee 0x7d42d149c18a8e 0x271626b86969387 0x1dea4e3c65d0c99)) (q (w 0x15844e4c7c90f96 0x273636787c69397 0x1ce44e7c7810efd 0x1d724e9c56113a3) (w 0x9f41af475d8f56 0x275e223857893ab 0x15823afc7810ebd 0x1f2c39949d9930a))))) (q (q (q (q (w 0x4f400b49db8f92 0x1f4c3b549dd8272 0x1ca24f0c77913bf 0x1f2c39249e38d96) (w 0x1dc24f3c6f113cb 0x277446849e393c6 0x5a4eec8cd10ce 0x4ec43bc8fd10ee)) (q (w 0x27764ee813f026e 0x5a4f4c9df0f8d 0x5a4f5c891122e 0x5a435c8e310d6) (w 0x5a43dc87b1202 0xd6a433c8cd10ce 0xe4420849ed868a 0x14c4296838293df))) (q (q (w 0x27ce112885293e3 0x26024fac2f503c1 0x27441a949818996 0x1c5e364871693ef) (w 0x5260a5800d0291 0x5120a5c42f0705 0x13e24fcc011002a 0xc2a4fdc36d06de)) (q (w 0x266437749fd8512 0x27fe33788b68ddf 0x218c00b4a01924a 0x1b3438c4863916a) (w 0x280e0fa82d08e33 0x1f22502c5270705 0x1b2c37b4a078f96 0x282610881e08def)))) (q (q (q (w 0x22ec47482db127d 0x283639f83749417 0x27d40e781d10629 0x224644881e0941f) (w 0x2104508c66f10b1 0x77436387049427 0x1c1632e86928d8f 0x285618b80530629)) (q (w 0xb4250bc46d0965 0x18b250cc1cd03a2 0xdbc25c4a1b8bfa 0x19b44784a1d86d6) (w 0x19bc4794a1f91e6 0x19bc49f4a219162 0x1dfc2b08a239176 0x9dc1ac46cb8d96))) (q (q (w 0x289e32e864a944b 0x177a4e6c9cd0eb1 0x152c35b4a298b02 0x28b60fa82529457) (w 0x1de4517c7d30eb1 0x28ce3e5876c9463 0x1a3a51ac3910831 0x17f43184a378cba)) (q (w 0x7ac2db85a69473 0x28f61eb84f89477 0x28fe0fa86170b4d 0x20e2520c1f504a9) (w 0x22b2521c3250646 0x16a2522c81f0666 0x5a523c36b06e2 0x5a524c85f1136)))))) (q (q (q (q (q (w 0x5a50cca1d1432 0x12ca439c8f910e6 0x292e265846788ce 0x29360f3826f04a5) (w 0x36606c82950595 0x293e1d883b70c65 0x106c1d883f508b1 0x1b243d44a518832)) (q (w 0x2504287892894a7 0xffc3024a55905e 0x29663e9879494af 0xcac52dc2250619) (w 0x297e12b825294bb 0x180a530c04f0109 0x298e319862f07fe 0xd443cac9730f29))) (q (q (w 0x299e14a831694cb 0xd42141c2130505 0x29643e34a6993b6 0x29b610d83b894d7) (w 0xc2a537c73106a1 0x1ae2538c3511376 0xc37d8a738f86 0x1ae40014a7583ba)) (q (w 0x281c3d346b98d76 0x1e9e01484188d77 0x1c9639287cb0e29 0x29de16c82db102d) (w 0xc3253cc9bb06a1 0x8944554a7b9376 0xb6c44b4a7d91ba 0xb644574a7f9126)))) (q (q (q (w 0x10de21b83829503 0x1a82366c6cd0e55 0x1c8c3e3472b8bce 0x2a1628b869a9507) (w 0x1792543c3d90835 0x106a544c05300aa 0x26643ac4a8b87aa 0x1b2636487368eb3)) (q (w 0x1ea24ccc22d04a1 0x188c1aa86c98d92 0x28162918a048f53 0x2a3642780690fd9) (w 0x1e62547c14109f9 0x1eae39387998f56 0xc2a548c20b04a1 0x8942e7428f851e))) (q (q (w 0x173c3d5830c9527 0x1e5e3e587968f57 0x94a54ac27b0109 0x16d43164a9784e2) (w 0x2a6e24986b09533 0x2a761b6836f0a05 0x1d8e39f87c30ec5 0xf1439f87c30ea5)) (q (w 0x10ec2b8475386ea 0x2a8619d86ae953f 0x98c45382610fe5 0x17a43504aa3848e) (w 0x2a9e2d5868e954b 0x106216ec2dd11e5 0xe2425b438b8716 0x11ac2814aa9899a))))) (q (q (q (q (w 0x2ab62f486229557 0x2abe30a83910835 0xe0a4f7c61513dd 0xcac4124ab18a3a) (w 0x9c01584b89567 0x2ade2468382956b 0x2ae61fe89b90966 0xe0a55dc06d11c9)) (q (w 0x13341c14abd891e 0xe4c25c4abf898e 0x2b0e26f83829583 0xe0a562c28905a1) (w 0x19a43474ac78912 0x2b2e28d8ab09593 0x1a3a566c055082d 0x1a5a567c5ab0ca2))) (q (q (w 0x952568c2d30b56 0x10d40a54ad3845e 0x2b5630c841a8297 0x1ffe40487ff002d) (w 0x1b3e36787c70d41 0xdd40018a730e7d 0xa2c1468a748e7f 0x2b5e353866a94e7)) (q (w 0x2b6625984890ae9 0xc020efc1df002d 0x2b6e1ae835b0426 0xb4256ec4470705) (w 0xff42ba4adf852e 0xa5c18d4ae18af2 0x15dc1d8857495c7 0x2b9e18e86b095cb)))) (q (q (q (w 0x157a574c48f0d55 0xe042a04aeb93ee 0x10b42b1453f8a7e 0x2bb602a841a8a83) (w 0x782577c7810f59 0xa5c16582d1041a 0x2bce23584b295e3 0x19224d6c9811359)) (q (w 0x134c3474af58926 0x86c34945c38b86 0xeac2594af78d1e 0x1a43ef4af98972) (w 0x22257ec89315f7 0x28a257fc3fd080a 0x9d41284a298c1e 0x5ec4c2855e9603))) (q (q (w 0x13e408b85051607 0x11ac2a68aab160b 0x140c1fb84fc960f 0x2cc18981449613) (w 0x2c3614b864e9617 0x15da587c7cb0de1 0x1cfa588c1b90886 0x169a1dec3bd0782)) (q (w 0xc321e0c3b30752 0x133c2594b1393ce 0x13e402a83e0962b 0x2bdc0f04b1789fa) (w 0x2c6e19983509633 0x15c42ba81af08a5 0x180a58ec38106fe 0x1b3c3b54b1f8806))))))) (q (q (q (q (q (q (w 0x18ba590c4ed0d9f 0x17a42e54b2384fa 0x2c9e2d98632964b 0x1db2594c1a906b5) (w 0x13c44bb876d961e 0x136c1c14b0f825e 0x13645614b2b89c2 0x2b762208adc9587)) (q (w 0x2cb61df811f09e1 0x158a597cb1f0c59 0x4740bd4b31930a 0x1f540c087fa9667) (w 0x15441c884b8966b 0x2ce628584f0966f 0x105a548ca9104a9 0x27842af4b3b8776))) (q (q (w 0x1dfa59fc4ef167b 0x9ac310477f95de 0x2d0614b864a95df 0x16a22d7c5af15dd) (w 0x1ad442f85a11412 0x5f41a84a098b02 0x5b418e889714fe 0x207c57883190672)) (q (w 0x2ce4097811f112a 0x1f2c3e987330ed6 0x142c34d87c90f8e 0x125c24988ab115a) (w 0xe0c328865f0cc2 0x12b441f86491142 0x28242538549071a 0x14402a85e7113e)))) (q (q (q (w 0x177c1dd83db07a6 0x1ad444d885f0bca 0x8c414e47c98b02 0x217c2c087c90c9e) (w 0x28c420747d3801a 0x1ac3ee4a098ac6 0x2bc6598817a95df 0x168a598c4230c3d)) (q (w 0x2d160f78b438b6e 0x192433081e10c0a 0x1ad41c0885f0b02 0x2d262108562968f) (w 0xd6a5a5c4c50abd 0x2d1c3e94b4d867e 0x2d1e0c588008fa7 0x8ca5a7c77b0abd))) (q (q (w 0x1ad432785e51362 0x217c44d87d30b02 0xa64337889296a3 0x197c455885f002e) (w 0x226c2ea86490c9e 0x207a3e9c7d316a2 0x14344568b51867a 0xbbc1674b538a16)) (q (w 0x2d5e19c8b2896ab 0x2d0a3a4c74906e9 0x19840f0860503e2 0x1f4c1c085810c92) (w 0x1ada3e9c85f0d6a 0x37c4004b438c22 0x2d6e4ed86a096b3 0x26c2314c6290d1d))))) (q (q (q (q (w 0x6d42bc4b5d8462 0xa74006823296bf 0x1f74035883e96c3 0x27d64fa835e96c7) (w 0x2c6a5b2c98502f5 0x2da63c18b678e76 0x1062390c73d0e41 0xa4259443b8876)) (q (w 0xcac1854b6b895e 0x187c3bf855c96db 0x2dc63ac861e96df 0xd625b9c42312ca) (w 0x1f4c35b4b7584fa 0x12ec34b47d38c1e 0x22c3ee4b778b56 0x1f603e817d04ae))) (q (q (w 0x188a5bcc2f10d2d 0x12ec2af4b7b8846 0x2dfe267857096fb 0x2d825c0c42316dd) (w 0x168c01581ef16ba 0x78433585bb0b42 0x183c324864f0bca 0xe0c1fc85fb0b02)) (q (w 0x1f4e44d885f0fa6 0x1ada5b0c9e10ac1 0xffc2b84b838c0e 0x2e1e1c18b858806) (w 0xb3a5c4c1b51001 0xa044fa4b8b8426 0x62c44b87dd1002 0x217c0be8191031e)))) (q (q (q (w 0x2e3617482c893eb 0x1a5a5c7c60f0d6d 0x2e462dd85a3041a 0x7825c9c191107d) (w 0x2e5630785811722 0x168444e85ab1701 0x179c28584a70aa2 0x2e0630785810fa6)) (q (w 0x16ec5cbc1ef0b45 0x2e6e23587d29733 0x19741c184871631 0x12ec5ca4b198bf6) (w 0x22b42a488a11702 0x2e3c5cd889f1632 0x229c3e9889b10be 0x1d0e3a183749633))) (q (q (w 0x2e0630f86bb0d35 0x15725cac67d0cf2 0xe542d44b9b8ef2 0x16844c885a8973b) (w 0x2e7e2d5861e9323 0x26443e984a7171d 0x2c662c0860f1632 0x105a5d0c5b30d1d)) (q (w 0x11941c14ba387b2 0x1f4c44d8b190bf2 0x2c6620e8b3a8fa7 0x158259dc65d0d55) (w 0x2d1c41f4ba58ef2 0x217c00b80db168f 0x4bc1874ba79136 0x2eae0d287dc9753)))))) (q (q (q (q (q (w 0x2eb61e7851d09f1 0x13c25d7c44316c5 0x37c2734bb1825e 0xdd25d9c4af0972) (w 0x15f432447478e8e 0x2ede3358648976b 0x2ee6173819506a1 0x4bc08f8b511129)) (q (w 0x1d8e3b1837496a3 0x140a3b8c7810ee1 0x25cc3b54bbb8286 0x12624b9c3510ed7) (w 0x2da42af4bbd8186 0x177402b83de96d3 0xb9c5ac4bbf8bbe 0x1aaa5e0c89714fe))) (q (q (w 0x1aac4564bc38a5a 0x12d25e2c5050a16 0x1aaa5e3c3850192 0xc441194bc993e2) (w 0x2a7e2a58a9e9797 0x1ada5e6c5bb03c1 0x226c1ef8bcf8a9a 0x12ba5e8c38100ae)) (q (w 0x154435b4bd38722 0x17745148bd117ab 0x2f4630787d30b02 0x7ea5e6c85f1799) (w 0x128400b8b910532 0x2f342d085a30056 0x15c5e586b1176e 0xfdc42f8a290c9e)))) (q (q (q (w 0x177444d8bd10706 0x1adc30787d30b02 0x16cc316485f8c1e 0x225c0dc87dc9797) (w 0x2f5e16c835497a3 0x31a5ecc2ed0d25 0x74415040ab8156 0x7ee0e681fa8543)) (q (w 0xa7a2c1c1d30b05 0xdbc239429f83a2 0x8ce0e7823288e7 0x8d211bc1cf046d) (w 0xdb41ef4235839e 0xa760e8829c87bf 0xf821f1c36d07c5 0xdb41ee43e186da))) (q (q (w 0xf961b683e487bb 0x2aaa4c9c36d1325 0x15444f74aab8a9a 0x2b5e2498ad693df) (w 0xe1a5bfc54916fd 0xd941e3438786c6 0xf161b283c4878f 0x196a2d8c5870b61)) (q (w 0x724149465b8b16 0x17d62c485f48527 0x8a2230c36708c1 0x7140f24229838e) (w 0x15fe0e5857e83cb 0x28f2525c0db1495 0x15445604a3d8a9e 0x2aa62a48aa89583))))) (q (q (q (q (w 0x1c6a4c6c54f1319 0x287455c471b8392 0x2c762978b1c9573 0xa1dec3650779) (w 0x1b1400146c38d86 0x1af635e80028d8b 0xa35fc6bf0005 0x1b5405240038d82)) (q (w 0x1b0637d81dc814b 0x77236ac6fd03b9 0x1c040ee46fb8dfe 0x77638181dc8dfb) (w 0xdd2158c71f0561 0x1d141ba46ff8e82 0x1c063dc867286eb 0x19ca381c7bd0ce5))) (q (q (w 0x1f2c37446738f6e 0x1b863e086e08dd3 0x1b8a052c7c10149 0x1e0437546e38f02) (w 0x1b9639e86e48dd7 0x1e12376c73d0dd9 0x1f0c3a5471f8f86 0x1b4e3e186d28e7b)) (q (w 0x19ca383c7c30e0d 0x1f143c346738f86 0x1d163e287548e83 0x1b5235ec7c50d79) (w 0x1f1437f46d58f8a 0x1afe3dd86be8dff 0x1d0a37dc7bb0df5 0x1e8c00147438f76)))) (q (q (q (w 0x1bf63d186fc8007 0x1d3a1bac7a306e9 0x1ddc3b3474b8eee 0x1b0e3bb86c28e9f) (w 0x1b423a3c7770e8d 0x1cbc38546d18e5e 0x1c4639787108e17 0x1b12396c72f0e59)) (q (w 0x73400b46c58e5e 0x74e0e98016839b 0x5a0e7c1cf002d 0x21b400b41d183a2) (w 0x1d5643e80168e5f 0x5a3b3c83d002d 0x221400b47779112 0x1e1640e80168f03))) (q (q (w 0x5a3c3c88d002d 0x1f6c00b47a39102 0x2600481e0802f 0x782007c00f03c1) (w 0x21bc0f040138026 0x16141b4857e83c3 0x74e1b881d28aff 0x1d522c2c3610e5d)) (q (w 0x184c569472f9206 0x1d9e42487668eab 0x1e023bbc90f0eed 0x20a43c247819216) (w 0x1e1e48987868f0b 0x5a3d1c9070f45 0xcec50740178fce 0x1ee61fb85708f6f)))))))) (q (q (q (q (q (q (q (w 0x1d6a3ddc549171d 0x4945b647bd9466 0x1f0e161829c8f83 0x1f16007800903a1) (w 0x18c23e5c32306a1 0x1ac44e47db8806 0x20a61738354903b 0x51a41ec0530469)) (q (w 0xc6a436c31700a6 0x3405a886f846a 0xc1e18385ce90fb 0x22061a986c90c45) (w 0x2bd2442c1b916c5 0x122c32748898912 0x185435b488d8c96 0x1ada507c89d1207))) (q (q (w 0x2bd64538ad38c12 0x2db625785990d6d 0x2f6e24684891112 0x226c1c184c716d9) (w 0x180e301862c97bb 0xa5c44a8977107d 0x1d8437c866f1126 0x12cc1c280c9081e)) (q (w 0x2c5c44f83bf095e 0x107432f88ab113a 0x123c2ba817d0ae2 0x2f74324888d17b6) (w 0x1eec452889b0706 0x2f74324848f17a6 0x2f0a5edc89b0706 0x11945ed4bc38c02)))) (q (q (q (w 0x1b1a5edc89b0706 0x29141a94bdd8662 0x27a42784bdf92c6 0xcac28781250d42) (w 0x2f8e32f8ba097c3 0x2cb25f2c2e706a1 0x116c5da4be78a1e 0x2f6a5dac4f30b96)) (q (w 0xfdc20b4bdb8a92 0x1ac1998bd097d3 0x2cb44ef87c70d42 0x141457085e9107e) (w 0x2f4657a8533103e 0x2f445f5cbaf0ae1 0x2fb62be85ca97a3 0x291428786cf1659))) (q (q (w 0x1ea2367c699103e 0x1f744b182e7084e 0x225c0d581af1002 0x2f445ed47a982fa) (w 0x15c25e8c7bb114a 0x2fa6217861517d2 0x22725adcb5b06a5 0x2f465ed8bd117d2)) (q (w 0x207c5f4c1af15dd 0x2f462a48bd097df 0x1e2a5f8c57d0c9d 0x32c5f9c57f0d8a) (w 0x5ec592807500e2 0x1dcc3b786f90f32 0x143c08f8b2d02fe 0x6bc2bb4bf5877e))))) (q (q (q (q (w 0x2bbc5fbc5330886 0x13444008bf5103e 0x229c31a885d1132 0x1aec34e4bf5914a) (w 0x2f6c5fa883e97f3 0x225a5e8c7bb17a2 0x283a367c83f0d9e 0x27bc44e4a0f97a2)) (q (w 0x1c6a5e8c3bb077e 0x15245074bf58406 0x2fee3628768941f 0x2922507cad3141d) (w 0x2ff600780130012 0xa245ffc45b0c99 0x283e2a48a0e9803 0x300e18b883d0629))) (q (q (w 0x2b7c16581ef0605 0x10bc5b1889c980b 0x2072603cbdb0886 0x2c4441f87dd1206) (w 0x16b439f4c098a62 0x1c400d80cb08f2 0x5ec27884f30d0e 0x1cd44b689df0f7e)) (q (w 0xc745a883510e62 0x226c5e486b10ca2 0xf9c42e88991146 0x2f6c50788ad0a62) (w 0x29645da4c0b85ce 0x1a941a8873113be 0x300a5dac5e7063a 0x116c5f84c0d852e)))) (q (q (q (w 0x13cc2e58bf18512 0x1c8c4ef8a590616 0x225419183510e62 0x2ed43378893181a) (w 0x179c3d4881f023e 0x1adc30a889d1816 0x15dc0be84bb17a2 0x2294604889705ce)) (q (w 0x15c426888011156 0x22b45ed8531180e 0x20fc3dd88a7141e 0xd444bd8686976b) (w 0x18b4328831d0b56 0x18242fe8bc90d62 0x302444b82e7176a 0x12ec268817d1002))) (q (q (w 0x22ac60385710aee 0x283c45685311136 0xffc5bf497b97b6 0x14c44bd8b3b176b) (w 0x15245ed8a0f115a 0x283e097883e92f7 0x263a5e8c5b3165d 0x95c5ad4c098512)) (q (w 0x16cc31686330bce 0x302e2f48be096b7 0x1ac2606c7970b95 0x11ac27c4c0f8676) (w 0x2072609c3f51823 0x20fc23584f90792 0x151c28e8b110fba 0x1e745b3881e903b)))))) (q (q (q (q (q (w 0x5f42f48b250f52 0x38c52447a9912e 0x18b42c784b901c2 0x224c3d488a70c12) (w 0x22b45db857d0cde 0x103a3d4c8ab114a 0x12e42e583850c3a 0x5ec32780c90afa)) (q (w 0x187608b883f1616 0x18b2585c3971491 0x18744538b678c12 0x29643df86870b56) (w 0x1cc439a896d145e 0x194418e815706a2 0x22743d48bc90d62 0xeec1e883c907f2))) (q (q (w 0x200458484f905ce 0x207444b84d108d6 0x15dc2b8817d0976 0xe043dd88a51136) (w 0x25ec44f851d0a8e 0x55e60388ab17b6 0x2dfa30ec0df0965 0x1a1e28e85471826)) (q (w 0x55a3d4c5bb001d 0x2f6c4bd889f0d0e 0x1efe23784b882af 0x2f8a40ec3970971) (w 0xc741ae497b89b2 0x117c1de4bc984ae 0x301e1c2840e97b7 0x13ba609c73b06a1)))) (q (q (q (w 0x27342074c1593d2 0x27362f483bf0d36 0x22a460bc66d1155 0x1d6a60dc1571833) (w 0xefc5904c0d981a 0x164c35b4c1d8bd2 0x12343478549095e 0x226c1c184930912)) (q (w 0x1db42774c1f9836 0x49460a869e9843 0x18f42774c158656 0xd42611c69f0f82) (w 0x103a612c17b12de 0x1b3a3acc61f0eb2 0x125c0b746cf8372 0x2d4408f86af103e))) (q (q (w 0xcf43574c27822e 0x30ae60384ae9853 0x187a616c0c9096d 0x26aa617c6ab0bce) (w 0x2b452449ab8512 0x2922618c4b316d6 0x13e427e80ad00aa 0x118c619c4b316d6)) (q (w 0x30de0d78b62986b 0xd7a60ac50f1829 0x281c34e4287850e 0x30ee2f4861e9873) (w 0x307c61ec5490ae9 0x226c1c18c1b09b2 0x31062a58b42987f 0x1b3a621caf717f9))))) (q (q (q (q (w 0x229c2298b1d0bd2 0x136460f8571113a 0x2b4c60d889b0706 0x18a430046cf987e) (w 0x1b3c45686630d56 0x306c26c8c1f0ae2 0x1524452889b0706 0x1854314c89f0f76)) (q (w 0x18a6314854b0d6e 0x198c367c6010d55 0x306c26c8c34987f 0xe0c60f86290a8e) (w 0xeec27c44d99136 0xb4c32886928c53 0x307e16284b29837 0x308a622c6511701))) (q (q (w 0x1892611c50f024a 0x13ba623c3550d92 0x2002624c11f0a1e 0x6ac44b89631052) (w 0x20a60d7817d0362 0xd72625c2eb1651 0x1f4c3004c4d84ae 0x226c1c18661178a)) (q (w 0x118400f8bfa989f 0x13b427882270142 0xefc2e8840f112a 0x1934452857d052e) (w 0x224c232885f0c92 0x28bc4ef8a590cde 0x1984627855d0ef2 0x226444d838308ea)))) (q (q (q (w 0x108c45488ab10ba 0x2f1c5784bfb914e 0xd6a5e3c4231412 0x225c400833f05d6) (w 0x2f1a628c1910316 0x1aac358864116a2 0x29642be85cb0bce 0x158c1c287791322)) (q (w 0x1ad441f8c511412 0x2f1e1df88a70846 0xe1406f8b471411 0x314e21184af0966) (w 0x45c5a8805f02e1 0x277c07184f31492 0x158c1c28779096e 0x11bc41f8c511412))) (q (q (w 0x224c5e38c5308b6 0x1414286881f0cde 0xefc45588a70846 0xdcc2304bc7913e) (w 0x1b143a88769070e 0x13c400f80470142 0x277c629c96509da 0x2f1c2ae8779145e)) (q (w 0x22a442e8899077e 0x227c5fd88a70846 0x26441e98b0a978f 0x1604307846f0bba) (w 0x2f1c45287d310be 0x227444f8bfb1152 0x2f1e5a8883e9617 0x2eac1a94bfb89e2))))))) (q (q (q (q (q (q (w 0x18bc3168257088a 0x2d4c11985de9757 0x14145e286b10c82 0x172c11f85f496a7) (w 0x1ad44b34c558ba2 0x225c5e08a7f1756 0x2f14358831d067e 0x207c28282d30bfa)) (q (w 0x179c5f649678a1a 0x1f744e7898a94ff 0x18b45d584450e72 0x2ff42db862d083a) (w 0x1ac418e833f112e 0x207c28286090bfa 0xb9c609498b8a1a 0x225c400879d0346))) (q (q (w 0xcfc2be80c30b96 0x192424c85e7063a 0x19842328bc50d5e 0x143440f898b0706) (w 0x2baa5d5c89b0a0a 0x16dc5fe4bed833a 0x277c5fd4c138c5a 0x304a5fdc55d0ef2)) (q (w 0x2fee3048bfb083a 0x2fec35883fd1825 0x315e30483bf0bfa 0x118262ccbfb0d59) (w 0x108420f87638ec6 0x13b4278855d0142 0x172c3cd8771139e 0x19242be8c590bce)))) (q (q (q (w 0xe0c23a866108ca 0x226c1df8bab18ae 0x315e45488991146 0x2d4c32083d30bb9) (w 0x2fec3584b53978a 0x16042ee83bb07ee 0x181c232838316a6 0x315c45287d310be)) (q (w 0x2fee45488ab1136 0x2c2a62bc3bf09d9 0x22b444f889d17f6 0x2fee00f83869617) (w 0x1d439f4c5992ca 0x31764e7855c98b7 0x22ac450866d1615 0x7c36287509617))) (q (q (w 0x316422f804718bf 0x318627684f112ca 0x318e29b85390705 0x225c19f8c658d62) (w 0x226c0c28191103e 0x309c29b881e98cf 0x9fc5fe4c27965a 0x109431887dd18d3)) (q (w 0x207a635c561083a 0x226c08f8b5118ca 0x13b25a8c4f1107e 0xe144ef84b508b6) (w 0x187c3ac80df0f4a 0xefc337867d1126 0x20042f387d3114a 0x13b23acc423098a))))) (q (q (q (q (w 0x183c22d85dd0776 0x2d42636c85f0b02 0x31be63688a5077e 0x1584633cc67107d) (w 0x1d646378a330ef6 0x13c23acc89f0846 0x172c3cd8771184e 0x1194324857d107e)) (q (w 0x22941c183bf0cc2 0x226c2f387d30bfa 0x1dec6338c6a984f 0x309c3048c6f1466) (w 0x227c44e8759114e 0x22b460b88a91156 0x19f45b88c588eb3 0x179c3e988a5077e))) (q (q (w 0x183c5a94c278982 0x319e4548c4f10be 0x31641a8873b0ec1 0x319c45283bf0d02) (w 0x1ac418e833f112e 0x141445488a7184e 0x143440f85550aae 0x228c28486ff0e9a)) (q (w 0x319e26084bd1132 0x31ae33084651779 0x17f442f860716a5 0x31c610e811296a7) (w 0xd4416989671782 0xcfc44b8bfd063a 0x207c28285fd0d62 0x2fec20749678a1a)))) (q (q (q (w 0x259c3988a2f18e7 0xe0c5a988a5077e 0x207c3a68c6718d6 0x155c2aa850d0dfe) (w 0x22a43ac85050a12 0x12f42628801182e 0x228c44d8b0b0982 0x227445588a11132)) (q (w 0x1b122abc8ad113e 0x7c3acc7510142 0x13b427889678096 0xefc2e78c5912ca) (w 0x1f4c5b788a50b5a 0x108c42e88990bce 0x277c5178c6f1617 0x19b4454877914b2))) (q (q (w 0x228425d84230aba 0x2d4e45688ab114e 0x1e2462c857f1819 0x303637f87470e9a) (w 0x2d5262cc3bf1411 0x224c06f8c7583de 0xe042738bfd0cde 0x2d4c60b88a9189e)) (q (w 0x22b444e88ab1142 0x2ba62468ae896a7 0x7bc2d384a115a5 0x224c3048bfd0b6e) (w 0x2d42627c8ab0cde 0x2d462ae877913be 0x227c2ab8c4f16a5 0xb9c53285ca8aaf)))))) (q (q (q (q (q (w 0x1924400857d0346 0x2fea532c89b1302 0x155437f840f0e9a 0x68c1a84b538982) (w 0x313e503869a97f7 0x183c35b84a71321 0x19b4454885f0b02 0x1a6a63bc8ab114a)) (q (w 0x116c2574c798bd2 0x25942768c7b870a 0x12bc058847298fb 0x16d42d04c7f896e) (w 0x20fa640c38d0c12 0x116c27749f593ea 0x32161c685a09907 0x5f40c28c51103d))) (q (q (w 0x273c2b0883f18a3 0x19f4449861f0f5a 0x321e21185e70cde 0x155c637817d16c1) (w 0x22b427485530816 0x2efa644cc171152 0x13b41df88a50b02 0x31442b0877913be)) (q (w 0x12d435a845b107e 0x32241be838d096e 0x321c337889301be 0x13a4205889b115a) (w 0x200460b88a90976 0x229c21188ab098a 0x322e1be8bbe990f 0x22942c0860f18ee)))) (q (q (q (w 0x321c5ca85e70bd2 0x13a4455840b1136 0x229c2118c171152 0x321e2c08c8098ef) (w 0x1182646c2f517f9 0xea43164c8f8142 0xecc3174c91875a 0x321c3e94c938c62)) (q (w 0x16745aa8bfc992b 0x19842328649096a 0x37c44d85fd0706 0x11843a7878896ab) (w 0x13b42e580a10afe 0x1f1c4ef8a591672 0x7bc5fe474f8d36 0xe3464cc5a7192f))) (q (q (w 0x1d3c4568b550b6a 0x179c64a88a5077e 0x16a25aac6091152 0x11bc524839703f2) (w 0x17745df885f07a6 0x182444d8581190e 0xa041aa88969937 0x1f7439d8c9d84ae)) (q (w 0x156c21287730c62 0x22b46448c6f083a 0x2d5430486811152 0x31dc33c866f1126) (w 0x22ac25e84c51002 0x13b2637cc170976 0x1f72644cb39191e 0x156c2128631193a))))) (q (q (q (q (w 0x1cec3ae8c73083a 0x1d9464487730ede 0x17bc37f83750e9a 0x182444c88a30e9e) (w 0xbac1414375877e 0x18b4323844b0596 0x324c2da8c81096a 0x22941ba8c6f1922)) (q (w 0x182406f8b551936 0x19bc34086791126 0x130425d84e90816 0x200460b88a9097a) (w 0xa0e63b88ab098a 0x25fa25ec25706a9 0x259c639455b8c1e 0x173c27684f112ca))) (q (q (w 0x16ac2ad88a5077e 0x2c2c5b78399071a 0x108c42e88990bce 0x16046458c6c92cf) (w 0x25fe274889b0c1e 0x25fc45283bf18a5 0x28bc4ef8a5912ce 0x2264211855d0ef2)) (q (w 0x22a4455840b10ba 0x18ca4b3c283182e 0x17f4456497f8502 0x11d423d83830d36) (w 0x2eda585c5e71136 0x325464d4b558b02 0x7c0508bf298a7 0x13c427685cb008e)))) (q (q (q (w 0x277c52c840f17e7 0xefc2ae8779145e 0x2c34507889498df 0x1f1c52c85cb0afa) (w 0x28422d87631616 0x226445184f109da 0x1a6a507c5e71152 0x1e242ab87470cae)) (q (w 0x172c2af857f02fa 0x277c3cc877b0f8e 0x228c507876f1466 0x22942a988ab1132) (w 0x179c27488a918a6 0x273c4fa855e941f 0x32042be85cb0f36 0x31bc210841f141e))) (q (q (w 0xa0c42e88990bce 0x224c62988a5077e 0x259c45388ab0cde 0x102c2748c171152) (w 0x11841b98c72941f 0xc35e87650e9a 0x13b4023801f0142 0x28bc4ef840f09e2)) (q (w 0x304a585c55d0ef2 0x283c585841d0c12 0x224c62988a5077e 0xa0c4b388a70cde) (w 0x22ac205885d1132 0xa0e60b88a909d2 0x183c4b3c5810bb9 0xeec1df88a5141f))))))))) (q (q (q (q (q (q (q (q (w 0x142444c88a316a6 0x16f45fe4c138a0e 0x31be1df88a50ab6 0xe343d28a2f16a6) (w 0x15542f38c270c3e 0x228c26086ff0e9a 0x309e28385091132 0x319e2858c671159)) (q (w 0x116c2798bc70d61 0xefc633838d096a 0x187c312824312c2 0x1d6c5178a330f4a) (w 0x14144538c271826 0x155425d850b115a 0x13043a1879f1152 0x141c28488991146))) (q (q (w 0x1d6c3cb8c548aab 0x314c45283bf16a6 0x224c06f85550c36 0x1e24337867d0afe) (w 0x1d0c3a388010f3e 0x226445184c1098a 0x22a427488ab0816 0x141c2858509182e)) (q (w 0x119432445558506 0xe0c5e3c48f16a7 0x172c2be8c811756 0x179c64a88a5077e) (w 0x142c456898b1136 0xe340f785a69827 0x2d4e3308b52984f 0x13540d3803b0225)))) (q (q (q (w 0x225c5e082e71002 0xa0444b835505a6 0x18242da863304ae 0x225c18e8a6498ab) (w 0x198423281ad0d5e 0x31545d583830aae 0x107421285590fba 0x207c28285531136)) (q (w 0x142c456898b0a1a 0x224c62988a5077e 0x179c20584e90cde 0x1554609879d0e76) (w 0x22ac60b88a90506 0x299606f84b68ab3 0x273c2ac89f50ac5 0xa0c2aa8c130f36))) (q (q (w 0x156660b88a91156 0x2ff41c185b7184d 0x18242ac8bc50cc2 0x142c456889b1316) (w 0x155460b88a90506 0x1566455866f1126 0x28bc2ad87a5173d 0x22a46068c73114a)) (q (w 0x228c37f874d0846 0xe641c68c6f1132 0x155a4fac5e71152 0x1eb44e7856302fa) (w 0xefc60685ad0c3e 0x179c4fa87d3114a 0x154c20588991146 0x142460b88a909d2))))) (q (q (q (q (w 0x1554141850b0a0e 0x156445384231156 0x158c5188c728b5b 0x156c4528b93077e) (w 0xcfc44b8bfd0b7a 0x1d34358838d0732 0x226445183990dfe 0x20023d6c8a70846)) (q (w 0xd444b182e7034e 0x225c3c1873b06a6 0x5f418e833f0ac6 0x154c45585570d62) (w 0x142c456850509d2 0xb3a2abc50d103e 0x1eb42ab49f583de 0x156445384230b5a))) (q (q (w 0x1434456881f0aaa 0x1414284850b0a0e 0x102c60b88a90506 0x15560d6835c8507) (w 0x1f741af827b17f9 0x5f40ce819b112e 0x1d0c3ba85188aaf 0x17e41e785dc8a33)) (q (w 0x11b409e8a488ab3 0x16b62a684f909fe 0x1dd60d6828106bd 0x1262078049078d) (w 0x155c44b8c8d1001 0x26fa1e3c19d032e 0x3745a345578c0e 0x38c40e47ad974e)))) (q (q (q (w 0x41c0848086937f 0x2c5c27382cd07f6 0xeac2ce87dd1326 0x12e4035848f0b02) (w 0x38441f864d0c9e 0x30c44df8a490166 0x11ac27c84fd00aa 0x19bc33688931152)) (q (w 0x154c455840b1136 0xa0c44f854d0a0a 0x28c62368a488213 0x2d1e2a6846b1865) (w 0x12ba5c9c6c70f25 0x27242af4b9f871a 0x2b4a5d5c69f174f 0x27442af4c0d8a9a))) (q (q (w 0x217a60bc3511827 0x1a6a5aacb5506fe 0x22942f4861f0cee 0x1dec5298a0716aa) (w 0x229c211855d0efa 0x11ac0848699181a 0x227c455866d1152 0xedc2574b558506)) (q (w 0x309e42f838d0ab6 0xe041dd8c071765 0x102c58b84f906fa 0x15c5714c318a9a) (w 0x2ccc5838117112a 0x20fc524818b02f6 0x260406480e11002 0xe3440f84af0972)))))) (q (q (q (q (q (w 0x30c450285270a56 0x1de437c8a2f184e 0x229c211855d0f06 0x26fc5aa88ad181a) (w 0x19b444988a908d6 0x22ac44d854d0cde 0x424141889f0aa6 0x22a406f8af28213)) (q (w 0x2004337866d1126 0x42425d84c50a9a 0x4264558283113e 0xa0e0a183db0a01) (w 0x259c3e9837d0c09 0xeb42d145018c1e 0x1be40bd4b078b52 0xcec18c4b558192))) (q (q (w 0x2fb61918bec9863 0x16044b383f7177d 0x314e1cb84b69867 0x5ea62ac3130d61) (w 0xedc2ab49d993b2 0x4ec18c4c678762 0x150a63bc23118df 0x2dc43e4c37986e)) (q (w 0x2f7e5ef889690fb 0x2ee640f8a451771 0x207c44b819917bd 0x2ee45c44bdf8fba) (w 0x22925c4c89717be 0x258c311855b0bd2 0x107422483b30752 0x20a45c44bb982ae)))) (q (q (q (w 0x2bbe2248aee9053 0x15c4223844109b1 0xdfc1d48c7e8883 0xdfc1c68c7e888f) (w 0x67c5ac88929713 0x2f0439d83550cde 0x26e43d787dd12c6 0x225c2a48bb90892)) (q (w 0x31245f74b5982ae 0xe34257845b107e 0x15cc414873113be 0x110444f88a716b2) (w 0x152445688ab168e 0x228460c8157099a 0x2d642bc44418212 0x22b445589d7114e))) (q (q (w 0x30640ab84cd0a92 0x2e7a2b9c1091142 0x13342a4882988d6 0x4244508c1902ae) (w 0x18242da860293af 0x275c61b4b5986fa 0x30640ab837f06fa 0x42445084410ae6)) (q (w 0x15ce2248b628883 0x55c26685490af2 0x275e08488a11832 0x4244508441110a) (w 0x221614b82c88883 0x31a577caef02ad 0x29e0898115014e 0x55c2a485730ae1))))) (q (q (q (q (w 0x133408488a11832 0x306408488a102ae 0x47c610817a96c7 0x12dc22d80c9107e) (w 0x30640ab838d095e 0x15b42b4850502fa 0x227c29a881f13ae 0x4244508b630a3e)) (q (w 0x1b1c3da41098882 0x14a429283828883 0x275e20186048ad3 0x19443484b638bba) (w 0x281c1a8869f05a6 0x15843c1877b0e76 0x2d6e2d98b5b083a 0xd625dcc38f096d))) (q (q (w 0x27243504bc185da 0x2f7e28b832b0ac2 0x1aaa5f7c02b03f5 0x2fbc2d04c198bfa) (w 0x18245e84bef8b46 0x108c610c8a717a3 0x15a440f4c37883a 0x16c4114839917be)) (q (w 0x17343c9870d0786 0x18dc36386fb164a 0x1a8410382410caa 0x17a430f86230d36) (w 0x296442e88a31136 0x281c3be8a530ef2 0xf0e28285610ef6 0x19561c684d3096d)))) (q (q (q (w 0x264a386c4bb0d25 0x84c5fe4c89890e 0x323616986909917 0x323e26984c90705) (w 0x314a642c5b91909 0x13741c14c9181c6 0x15345c744dd89ca 0x1c462d44e5913e)) (q (w 0x32562498ac898b7 0x25a264dc5b31742 0x2b224b4c48d07fa 0x14942b48c9d8b72) (w 0x327e44d8185103e 0x30ae1dd84f51855 0x1a5a650c5fb0705 0x153460f4ca385f2))) (q (q (w 0x1a5c2d18bef08c6 0x18242d98b911592 0xf4451884ae983f 0x16e45b98383070a) (w 0x16b456483bb0b56 0x28c62a6889b186a 0x16c25b9c32506a1 0x28c440f4ca58f22)) (q (w 0x224c64885610a2e 0x22b4211854d0ce2 0xb3a518c8a90212 0x1a5c653c4b70b2e) (w 0x2004654c2f301be 0x30d45644cab8316 0x1df4529861f0b56 0x19c44498cab1462))))))) (q (q (q (q (q (q (w 0x307c45384230a9a 0x13f2518c8a90212 0x29242368c358272 0x16b62a685ad07a2) (w 0x307c45385e91461 0xd4a518c109115a 0x18a45044cab864a 0x153425d8385093a)) (q (w 0x225c17686908c53 0x1a8434d8a450ca2 0x7e42d6881f0a2e 0x323c2d586290b4a) (w 0x294c50388930c3e 0x158c3be877b0ce2 0x12ec08488ad1136 0x135c40045ad8846))) (q (q (w 0x16b4656c1090316 0x28c460688a70bd2 0x229444d85831152 0x20fc450889f115a) (w 0xb140fd45ad89ca 0x12dc2d28027041a 0x30365e681089463 0x1a5c657c2f117f9)) (q (w 0x22a43388893181a 0x264c3164cb18212 0x323c26484f90bfa 0x16cc2d0849d0a9a) (w 0x32b42b14cb38c12 0x30ba656c4230976 0x1692617c5ab0d12 0x62c3148c2f192e)))) (q (q (q (w 0x19c444984d71002 0x108c656877d14a6 0x42444d8cb3114e 0x227c45485ad1962) (w 0x226c2c1883f1142 0xf0c45345ad89ca 0x19d461b8c1f193e 0x226c2c188a90212)) (q (w 0x308260fc8ad114a 0x135c400818b0786 0x22940848675186e 0x307c44d8969115a) (w 0x28c434b43c39152 0x323c2dc8c1f871a 0xf0c50285270a9a 0x226c27285830b5a))) (q (q (w 0x20fc450889f0212 0xc64059829e8787 0xecc56444e5862a 0x2ebc26c45ad86fe) (w 0x151c08485710b5a 0x13625d7c3c3113e 0x2ebc28d851d193a 0x2ebe08483c3113e)) (q (w 0x151c5d7851f17d5 0x13625f5c3c3113e 0x147c2b88beb0ae6 0xf0c44f8547175e) (w 0x2ebe2d585a08ae7 0x4241e184cf0ae5 0x15ce5338a488787 0x12d2533c29505a1))))) (q (q (q (q (w 0xb3c2458beb8b2e 0xbcc06f86970d26 0x1a6c567861e9843 0x1dec503877d14a6) (w 0x325e2dd8b78959f 0x170431782130d2d 0x44a64ec5f70c0e 0xe0426c4c9f8072)) (q (w 0x278c27744d986fe 0x32ce52c8b24995b 0x187c5c087a50c6e 0x16cc45384230bd2) (w 0xefc45481090b56 0x18de1e1850b114a 0x2e0641f812f0451 0x18b42d0841d180d))) (q (q (w 0x11745ed4c078c12 0x3b415480be97b7 0x20fc08f817701e2 0xd2c07840bf8192) (w 0x20fc44b817702f2 0xe7c34f831d06b2 0x13b42078c610c72 0x1b9442e88991672)) (q (w 0x1de44ef8a2f0f06 0x108c2ae877b140e 0xb3a076c2570a16 0x128c2ee81798b22) (w 0x189407683bb171e 0x2dbc3be85e714a6 0x183c45384230aba 0x16ac34686370b66)))) (q (q (q (w 0x224c1e1850b0976 0x22a426b88010ce2 0x2fa076ccb10212 0x1a7c36c8a0d073e) (w 0x117c00186b90972 0x11c22d863908ba 0x2ce42768385003e 0x28bc4ef8a07081e)) (q (w 0x1e0c3bc877b0dca 0x217444c88a30aba 0x31a431940bf8a16 0x109445387dd0c12) (w 0x15ca1a5c41d0846 0x225434f831d18ee 0x4bc08b8639103e 0x13b42c181f9023e))) (q (q (w 0x16842d3883f1672 0x226c05f86b50942 0x277c45486711126 0x15743bd8a070ef2) (w 0x2baa05fc4bb0a16 0x2e3c452439f864a 0xd2c05f8573877e 0xf9c26b880101da)) (q (w 0x32c4084889b191e 0x128464c45918786 0xefc452860f0b22 0x2004076834b017e) (w 0x224c64784d707ce 0x22a41e1889b0ce2 0x2e0205fc1091962 0x18fc36185d10e1e)))))) (q (q (q (q (q (w 0x13b400f804708be 0x277c52c840f09e2 0x15742f68779145e 0x108c42e889916de) (w 0x16460be808681db 0x277c207839d18c1 0x15740768779145e 0x2822076c85d1132)) (q (w 0x7bc0d185a5070a 0x17b619f8bfd112e 0x7bc2d284a5059d 0x17b4357868b17fa) (w 0x12ec282850d103e 0x301a2f6c4d71002 0x1de44538a2f0bfa 0x12ec2f6855d01da))) (q (q (w 0x226c64786711126 0x229c3048a1a81db 0x160c076841d0846 0xf0c6068b8f114a) (w 0x323c45080bf115a 0x226c0848cb11152 0x14142018b5081db 0x158c3be8a53185e)) (q (w 0x12ec2d988a70846 0x17b6269889b191e 0x326231bc9e109e1 0x128441f8c510bda) (w 0x22b41e180ed0d6a 0x19c444988a1017e 0x3b665881091152 0x5e22b9c3c30ae6)))) (q (q (q (w 0x12842518c990d1a 0x183c2fd85dd0ae6 0x3b41dd83bf114a 0x226c3388893191e) (w 0x22b465883c31152 0x2fe08488a1017e 0x2fa076c4a10b41 0x2fe0848cb1099e)) (q (w 0x28cc211877b0ab9 0x1f4c2d98c6d114e 0xedc25d850b02f3 0x227c1e78a0e8787) (w 0x1f4c24383830786 0xf0e44d83b710be 0x156c1d5849d10bd 0x42405f83c3093b))) (q (q (w 0x189403e85608787 0xfec1fa8a530ef6 0x108c5df876f1466 0x229c28087d318da) (w 0x160430785b30b72 0x142c274840b1136 0x2fc08485ab115a 0x15ce534869e80fb)) (q (w 0x16043078b9117dd 0x42403e8697195e 0x1f645683c3017e 0xf0e235854d184d) (w 0x227a2f6c4710c9d 0x2fc450807d0786 0x1f4c5e2817880fb 0x197424e84bb076e))))) (q (q (q (q (w 0x1f4c6198b3a82f3 0x1a3c44d860f0b72 0x228420584e902f2 0x281459d41798cba) (w 0x156a1e1c89b0fa6 0x1a3a24ec3ab076e 0xf0c24e86398b72 0x1f432e8179113e)) (q (w 0x2dba03ec109017e 0x229a0bcc4230bd2 0x16ac0bc83c38b66 0x142c25d88a50212) (w 0x22641a58b0a8c7f 0xd2e05f863510ba 0xd2a345c32512e5 0x12ec36cc8a5077e))) (q (q (w 0x2d6a31fc63f0a16 0x18fc45647d3864a 0x158a31fc8a100fa 0x225c0d1835113a2) (w 0x229c18e833f0846 0x14344c586af103e 0x1a441a582d30a0a 0x323c26b8801179a)) (q (w 0x12ec45283bf1136 0x18fc05f81090cba 0x20fa1a5c07d1142 0x1e944ef84f102ee) (w 0x17a4567861f0ac2 0xf0c28583bf0846 0x5de2d588a50212 0x1d3c4ef847709d9)))) (q (q (q (w 0x2b3c34d855d0f8e 0x142c1df84230bd2 0x22b428586d88787 0x1d3c2f383748c7f) (w 0x2fc31a84c3097e 0x2ff21bac50b077e 0x18fc1ba880105f6 0xf0c453869705a6)) (q (w 0x22b40bb868f0ca2 0x42405f8635114a 0x28bc4ef8c7c82ef 0xf0e32e8c4286eb) (w 0xd2c0bb8109017e 0x16c20bbc07d1142 0x1ec43c7865b06e6 0xabc12086fd0daa))) (q (q (w 0x188c34d86a1040e 0x1df43bd8a53140e 0x108c2f481790aba 0x33c0bd434b8c6a) (w 0x100c1fc84f88c7f 0x228c1a58af48dab 0x12ec452867510ba 0xd2e05f854d0212)) (q (w 0x22b436cc5271675 0x153464786d50696 0x2fc084889b08d6 0x5dc44f807d1142) (w 0x2bc406484b88697 0x13f408b84bb0c52 0x108c57a46298a9a 0x200441f818b0c52)))))))) (q (q (q (q (q (q (q (w 0x2fc235854d09ae 0x5dc44f88a10212 0x323a1a5c34b0a0a 0x18a6235854d0daa) (w 0x229c32485e91889 0x16ac61b85b30b1e 0x12bc28288ad114a 0x4f41e3881e8e9f)) (q (w 0x1f1c5178c2b1556 0x19442b0869b0f5a 0x2d1c282868f159e 0x108c2a6846b0966) (w 0xe0a1e3c8ad0bd2 0x197c1c68bd107fa 0x1d3c1e388a70d1e 0x2d1c235854d095e))) (q (q (w 0xc5a1e3c8a51136 0xf1c05f474f852e 0x227c1a583c30212 0x42405f807d02ee) (w 0x108c61d407d9142 0x323c31486d882ef 0x181c64586328697 0x15e40d785428787)) (q (w 0x32121e3c54916fe 0x2e3a314c5810c1e 0x2efc1ef85d90f92 0x226c2c0860f0a02) (w 0x55c30d837d0816 0x2fca280c0bf00fa 0x1a6c3e389df14b2 0x22942f483bf139a)))) (q (q (q (w 0x18d442e88990a02 0x30343478651115a 0x1f405f815709be 0x15ca280c89f0212) (w 0x20a22ecc897148a 0x42405f815709be 0x140603e85010a8e 0x137c1be84d9078d)) (q (w 0x42405f807d02ae 0x140421387dd083a 0x6bc0dc85d8878f 0xf1c2a3857902fa) (w 0x140420e84270fba 0xb4c3478651115a 0x55c26f8c0d0d2e 0xf1e08480bf00fa))) (q (q (w 0x16fc34b83c316b1 0x226c1e388a715ba 0x2fc0ab84df09b2 0x15ea1e1c10900fa) (w 0x137c41f8aef17d2 0x143c40f85050212 0x227c05f807d02ae 0x14145a383c3115a)) (q (w 0x2fc0ab84df0786 0x1b021e1c10900fa 0x1407243c78e3e 0xf0c32e863889b3) (w 0x2fc03e815709be 0xcac611407d8212 0x4262fc8382817f 0xf0e30a83910b41))))) (q (q (q (q (w 0x105a280cc3f0705 0x1dfc31145bf87aa 0x1b662b484fe8bb3 0x28d23d6c6111745) (w 0x185420c47b18c2a 0x1f761bf853c8f93 0x207e133826b0d8d 0xd642d582570c41)) (q (w 0x6b41ad48298d22 0x1d1c3d9865a90bb 0x217e20e87b08f67 0x25da44ac3f7156d) (w 0x110432d489b8df2 0xabc23f87b28883 0x11bc07084b2855f 0x119432f86489143))) (q (q (w 0x1a84157869a9147 0x11c40a08502855f 0x10c62188436914b 0x17dc6338ae90705) (w 0x229e1098632886f 0x2b1a456c5b71645 0x1dfc2b1497387ee 0x172a4e6c61f1317)) (q (w 0x7e45ce43c5878a 0x29162388c349437 0x29a60fc83950b4d 0x240a3e4c3950f91) (w 0x121c2394ac78a9e 0x18542a88a3495df 0x18542a88a86946b 0x2c45e94af58722)))) (q (q (q (w 0x2c2e1c88551096e 0x2d1e05a80ad166d 0x26425a8c2c50d25 0x1a5a5c0c5a1076e) (w 0x2e8e2dd8b9d85f6 0x2a2e30a854f1515 0x1a425dfc3ff0705 0x22725e2c5bb05e2)) (q (w 0x2f3635b807d0aa2 0x2f325f4c3810c01 0x1f603e889d0c2a 0x18925e6c41d15e1) (w 0x11bc2574bf38efe 0x26c418b4c078712 0xe2e2a5838a981b 0xc32611c14b0831))) (q (q (w 0x33c58749e393c6 0x15dc26f89f0984f 0x1d7c3cd4c2b8af2 0xe0c201862c8ebf) (w 0x30d617b8696985f 0x1a4461bc48f0cd1 0x10b42ec8540987f 0x176610f85cc8a83)) (q (w 0x310e1db82170b89 0x2642622c12509dd 0x2c40e64c518b02 0x7dc1294c61804e) (w 0x31a61c984b698cf 0x1434463833d1041 0x142c1cf4c6d8a16 0x31f626884b6873f)))))) (q (q (q (q (q (w 0x2baa5b4c51716d1 0x2312645c3330a2e 0x8b418d4c9985ce 0x32c602981ce995f) (w 0x32d628589d31955 0x231a65bc5810bc9 0x10cc1f14cb98666 0x87c1284cbb8836)) (q (w 0x1ae436b80bc997b 0x1b5e3648aac817b 0x210265fc077116d 0xb9c60b4cc180ee) (w 0x1dc4494cc3898a 0x49c09586c4998b 0xd44155869e998f 0x97436042ab865a))) (q (q (w 0x29ec655425d84b2 0x4b43614cc9864a 0x14bc1c14ccb8252 0x14345f64ccd8a66) (w 0xc7c16f8350999f 0x28e62228a3899a3 0x334e009800f10c5 0x14cc2988cb91041)) (q (w 0x334e0048cd29973 0x22da5d7c57d175d 0x8bc02c4cd580d6 0x336613c825099af) (w 0x336e0d282611969 0x18de09786370ab9 0x18b266ec581178d 0x12345584cdf8b1e)))) (q (q (q (w 0x338611b82549563 0xd72671c27904a5 0x7ac2d14ce582fa 0x33a61fa83e299cf) (w 0x157c675c9e109d9 0x177c1fc83de99db 0x10f42bb4cef8bca 0x9ec17a835e99e3)) (q (w 0x33d614d831699e7 0x17b24b3c60512cd 0x33de45a88631362 0x93a341c6830d35) (w 0x2cc18a4cf983d6 0x18c0b64cfb8632 0x33f60928a5c80c7 0x203a67fc2f519a5))) (q (q (w 0x282e16c8a0b09ae 0x104a680c19b1035 0x2a0c5524d038726 0x13f252ec32b14ba) (w 0x32543474a83940a 0x12bc63084b6992b 0xe0c24684fc9a0b 0x342653d83529a0f)) (q (w 0x193a685c0af03a1 0x33a420c4d0d853a 0x106464484b699d3 0x343e235864e9913) (w 0x341a688c46b1a19 0x1b5c6554d079612 0x7d416746d784da 0x73c0e682549a27))))) (q (q (q (q (w 0x16a410881fa9a2b 0x68c4064d178b42 0x282e50588ba9a33 0xe4c5608487096d) (w 0x34761c68d169a37 0x1792392c7250611 0xe442d44d1f8466 0x348e1c683829a43)) (q (w 0x1592692c3911a2d 0x14f22b2caad0efe 0x349e35786ad0806 0x16ac3288bf90c41) (w 0x11625fcc6970d26 0x98c5eb445987fa 0x2abc6448b3697af 0x12da694c3911913))) (q (q (w 0x347a695c3b7075a 0x1a9c3344d1f8c0e 0x12cc1c68d069a5b 0x12da683ca1d0972) (w 0x16cc2d14d2f871a 0x34ce297814a9a63 0x2b12084ca4f0211 0x19745a04ac583c6)) (q (w 0x178c188829c9a6b 0x17ec35586ad07ee 0x178c1b78c8e8bc7 0x19743258649016e) (w 0x34de57b87c48bc7 0x19241b780b70bc6 0x17922f1c65d0c96 0x210a1fcc5df07f2)))) (q (q (q (w 0x34e646787e100d6 0x34ee03680770fb1 0x34f642580690fd1 0x108c4e64d3f9a76) (w 0x350603b884e939b 0x1f8a6a1c333105d 0x35164748845031e 0x233c425811d1055)) (q (w 0x352628b855e9a8f 0x34dc324849b171d 0x192c324836f016e 0x352e69f807c9a6f) (w 0x108c6a6c26311c9 0x177a6a7c61f0c42 0x21126a8c3f90c0a 0x1c3a6a9c8e500ee))) (q (q (w 0x23c2387c2290d86 0x1dda6aac7f504ea 0x226abc00f0012 0x9bc3e24d5984de) (w 0x3c00488669ab7 0x73c0e6824e9abb 0x78400780091abf 0x35760098d5c9ac3)) (q (w 0x1d9a6b0c0131ac1 0x358e0098009001e 0x24007801310d5 0x192c446866a9acb) (w 0x35a630982509acf 0xbfa6b5c60d049d 0x16a217fc20d0582 0x8341274d6d8b02))))))) (q (q (q (q (q (q (w 0x2a6c3334d6f8426 0xde01b810c9537 0x8d4201860d0c01 0x8d26b8c6af0d5a) (w 0x124c35886010c1a 0x94a6b8cd710702 0x9326b9c213041a 0x19926bac213041a)) (q (w 0x10b449046659536 0x143441c4a9b884a 0x13144064d778a16 0x1e2c2bf4d799266) (w 0xefc2074d7b8d8e 0x140c58483e09afb 0x7ce0f982d09aff 0x1a3a6c0c2f70011))) (q (q (w 0x183c2d345978b2e 0x20b428b89349b07 0x2b842a14d859aee 0x19743564d878aea) (w 0x362e2f7869a9b13 0x94a6c6c4030c01 0x184c4cf41e983d2 0x2ffa6c7c027133f)) (q (w 0xdfc2a14bff8ca2 0x361452a4d9186fa 0x361617b835e94ab 0x1aba6c9c5e910a5) (w 0x3926c6c6ad1b1a 0xe0a6cac4b316d6 0x14f26cbc4430892 0x318c1fe89f1140a)))) (q (q (q (w 0x4f427f4d998926 0x11541be84569b37 0x115e1c0845088ab 0x33926cec4230ac1) (w 0x9fc6b14ce584ae 0x368601d810c9b3f 0x2d626d1c33b06b1 0x2d661bf837715ba)) (q (w 0x3696319820b1ac5 0x2a6263ec54918f9 0x36643584a998c12 0x18243174d998d5a) (w 0x4946564da78b66 0x36a63048630995b 0x5126d5c547162d 0x19c44204dad80aa))) (q (q (w 0xbc46d8c8571b5f 0x170457b86970cba 0x84c30486329b67 0x36d642489690b82) (w 0x36d434886a316cd 0x17044248db312d2 0x1aac2fe8c8e96cf 0x368a6dbc8491b6b)) (q (w 0x19c442b4db984fa 0x36ce6d98d629b77 0x168a5b3cb671ac5 0x19742c186091b4a) (w 0x155e42485571b6e 0x213c0d289f70ac5 0x3664574831d15ba 0xec420e84bb1092))))) (q (q (q (q (w 0x9f431587d9108a 0x18ae2ab82571b3e 0x1e0c39d8c8d06a1 0x1a424fbc1a30ac6) (w 0x27dc4228c8d85ee 0x213c33186af063a 0x137456183830ffa 0x2124315862f0bfa)) (q (w 0x155c1d8841d0976 0xe0c2228d3e8c57 0x182c3138ae9107e 0x155c1d8862b0c1a) (w 0x16cc6d988491ac6 0xefc426455796ce 0x18ae1df84f08c4f 0x13f24fbc44b0705))) (q (q (w 0xedc2e24ae9827e 0xa4a346c68d0436 0x1c2438e81e503b6 0xc3400e809f0d86) (w 0x1c4c391824b0612 0x27e112834f0e62 0x76e39180470619 0x8941a7809f0e62)) (q (w 0x76e11281da813f 0x21325b3c2250b99 0x2e446b14d998a16 0x36962dd85a29b3f) (w 0x7ac14e800d1a3d 0x358c2db85a303de 0x21242f2896716ba 0x94a68fc5810c1e)))) (q (q (q (w 0x36ce0f585a3042e 0x284a6dbc54d1a0d 0xe5c3b34dbd8532 0x1d9a6dec0571b7a) (w 0x193c6dfc39708de 0x36f62c080571b7a 0x284a6e0c0891a75 0x18142db85a303de)) (q (w 0xe341c18b531ac6 0x21246de85df07f2 0x347a6dec5810c1e 0x16041c0888d16a6) (w 0x85c10e8dc09a3f 0x192c14e81ef0b46 0xffc2fd866b1ac6 0x13c41f8d1f0706))) (q (q (w 0x14006822f0462 0x283c1c8884b1092 0x16043078dbd0bca 0x347c6508bb69b87) (w 0x160442483971b7e 0xe346e18dbd141e 0x347e1d58d9e9943 0xac0f58b5d0465)) (q (w 0x21246b185bb0b46 0xfe465085810c1e 0x197c30788490706 0xe342c0864f1942) (w 0x36fc324402b9b7e 0x358a015c5810056 0x183c2f18b999732 0x2e646504d9f8b02)))))) (q (q (q (q (q (w 0xe0a5ccc5810c1e 0xa745ae83f91a3e 0x160430788490cbe 0x3284015800d000a) (w 0x32842c08d371732 0x82c1078dc09733 0x13c6b18a57107e 0x348a107c84b045e)) (q (w 0x2234307884907f2 0x83a41fc5811732 0x168c02b8a0f0722 0xac41f8d630b76) (w 0x183c2c08ca11b3e 0xe0c5278b90841f 0x168c105820f0bf2 0x15c5078d630b76))) (q (q (w 0xac5cc888d107e 0x160430788491942 0x16a41088d628057 0xac2ad85810c1e) (w 0x83e28286b08057 0x5322fcc5b90705 0x1ad420a483f80aa 0xbb416444138826)) (q (w 0x295e1d985c4882b 0x1ff25ccc2ed0d2d 0xba41af4ca1898a 0x191405b82a09a3f) (w 0xdfc1c084529b3f 0x36fe1df89509b7b 0xa82520c6171481 0x370616782c9015e)))) (q (q (q (w 0xe0429686010d65 0x370e30986b68d67 0x358a6e2c3b5007d 0x16cc5094dc784fa) (w 0x372e01588569b93 0x123c0844dcd8cda 0x42634b8a630d22 0x373e10b821104a5)) (q (w 0x18fa6e8c5c114c5 0x4c3d1463f82fe 0x374e17b8d81001e 0x375625783ad0d2d) (w 0x1ada6ebc1eb1ac1 0x40f24dd98c2e 0x1e343c787070dfe 0x62c382010b62))) (q (q (w 0xbe43c6c33906b5 0x37761d7803e9bb7 0x26bc3ec81a5109d 0x377e13e8cd2935f) (w 0x37864608423116d 0x27026f1c27b19a5 0x2bf442049c18a42 0x15dc263814a9bcb)) (q (w 0x37a655f85789bcf 0x158a6f5ccd50fbd 0x13345584ded8846 0x37be1a086b09563) (w 0x31822c1c3710b05 0x124c6964c6186de 0x257e2a6895e9a5b 0x2f2a2acc6070ab1))))) (q (q (w 0x15445574bcb8c12 0x33fe1758cfe955f 0x33ca4d7c9af1a89 0xdb444a4d458366) (w 0x25ce1b78972912b 0x376a456c6091159 0x15445e94ddb8352 0x28ee3048a3a97a7)) (w 0x1f12681c5511a05 0x154468d47c58026 0x1a37 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,14794586003383372562438),(4,1376391),(7,1376395),(9,1376403),(11,657604719695413264),(21,16309379102),(27,65289410570967669760229511),(36,827043686533867342118183862342),(49,544755278406032920444406988938),(62,1425454),(79,155186539079191546771280519075977541050402),(82,127242468005662085500534803),(83,65289816507427531120648328),(85,116560246309013),(94,1703885830509216127492984450138118),(95,940939013525403965817992208413),(108,842274297670213779),(118,1071984269831430361),(132,5111783787106347415652768666812592),(164,119859250954395),(165,1013426478418354370),(171,1094498417932353582),(187,111225787599529900205940815),(188,309519165923820841466545766479),(230,873790146729820294),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(237,15237492523033526919179),(238,14905419600110310195234),(239,873791246241448070),(240,1597608),(242,1324087979945549830),(244,1071953480082858119),(249,824256600088952967),(253,819750800968704134),(263,139104060145757),(276,10994520702001000833034),(281,102266259726474),(282,128654538793098),(283,128655344099466),(302,117269494144196338226946082),(321,8670960626972128403595),(323,72542670448848202592682128),(327,11585073225236054728730),(329,11289920813158069854226),(334,102266796662930),(335,133053122240658),(336,133053390676114),(341,114859759342597481028821024),(343,517249969341432039186687935647780430217282),(344,128150416794022560659816468),(366,9150449786876590481433),(383,1116998273120755879),(387,109411771653769707727052827),(421,9335174031209609765058),(442,8377184876971746254182651282448458),(451,179225227747334),(453,1071980420332642505),(463,309514329630174497402702397472),(478,2028466290842674116885172300431366),(480,130855911104678),(481,15571108047),(482,7343049349592778218679346689310730),(483,13097638680886774136866),(494,1053962173398221003),(495,981897982156300426),(496,1053955576194228362),(497,1053962173263995018),(498,1053962173398212746),(508,1071985919098724522),(521,114363102478534),(522,1121502422369714342),(536,1085484072456282306),(539,9335137998014409965762),(541,8892402623949276045510),(544,2434178864865468816020628893401122),(547,8929224050653963886793),(554,1080987069898670224),(555,8265100726655300206736),(556,8855446083207178027152),(560,1522279351851835410),(563,999917878827466899),(569,1089990970819895442),(590,133606435135689),(606,1441249191900151840),(620,819738705199775883),(622,1121515617918664857),(626,1089974476467519658),(640,626472924366164548418442690754),(652,2515266406971510306941989988876316),(671,1135030266232520860),(672,34156139337730741036646417),(682,869298093987963025),(683,139104932995102),(684,1085496717980950733),(685,133606435258566),(690,2535581007247682056356713288040480),(692,995415927595483293),(697,37783211921949166198521888),(703,23757471843),(705,16242262243),(706,80273610948675),(712,936828446482432033),(715,1121530462130987175),(726,9298280542512233455817),(727,13577348635934797078569),(728,1621361843598065704),(735,8781708647058667864271),(737,136905573867689),(748,1630397080600928354),(753,9335174031210683580598),(758,1094498968963268755),(761,2515288693821595292415957181939756),(762,13429788193594314162220),(764,1121524414548639938),(769,76171219038350535755956428),(782,999917878626410649),(787,981843547941068830),(788,136905507037385),(789,12765628834750780792858),(795,240188176272918691969226989599),(796,136905573990601),(799,10551785325185745502233),(810,136904097472662),(813,13724918087124272185396),(818,1117027414004564156),(825,213863065600054),(833,114852565094403134571905113),(834,1020099166546597742856454406176),(835,1121529912979316941),(837,12802603372845937917984),(838,131957033476281),(857,76473561182725834091962556),(860,14351864145614343323654),(861,3121521),(862,14499438098204019736582),(863,14647012050793696149510),(864,14315123789751604543522),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,3023169),(869,129666444747635917188628512),(870,3547451),(871,9335151511563212128460),(872,3350793),(873,3186959),(874,1067475172176052429),(875,309519165923712737481087778833),(876,67103463572353292891824282),(880,3449113),(881,3514649),(882,3547417),(884,3416349),(885,3514653),(886,3547421),(887,3023135),(891,3514655),(892,3547423),(893,14647165183078376472610),(894,14794739135668052885538),(895,14499591248083033849922),(896,215512333041718),(897,224308426063926),(898,1139547611231617208),(899,3186983),(901,3350823),(902,136905573728345),(903,1338782648789837784812605715595270),(904,3350827),(905,3383599),(907,3481903),(908,3547439),(909,282280554095039643588122443794),(911,3187043),(912,3547447),(913,3383611),(914,1364623676401926186),(917,1711498158918041660),(918,3350845),(919,80273610948709),(925,3547457),(926,3187015),(927,2028448957264014187361744988487686),(928,3219811),(929,14647165200672710262850),(930,3219787),(931,14942313105852063088706),(932,15052993570294320398402),(933,3318087),(935,1094478076094898330),(937,2028463814962558657141726528421898),(938,129204361674891),(940,98832748210268439733944326),(942,3481935),(943,2974031),(945,282280555201983913344918634514),(947,80273610948638),(949,2842945),(950,2842911),(952,3514715),(954,1085473625417687185),(955,1089951383434608754),(959,3023201),(960,1080944184179867760),(962,702641815480746012),(963,1116972981198831736),(966,869297544769044637),(970,2974017),(971,3416427),(972,3481963),(977,1053922586415644778),(979,8781650092566124880007),(980,16712016011),(981,32644945066126123295129626),(982,1058467972183089291),(984,14899871951),(985,2434178864865468816033824912195636),(987,1139516821147689113),(988,8302034751047790600395),(989,1925345),(990,2842959),(991,1094496768530497683),(992,11585118278274758623261),(993,837771247530205330),(994,13020586152),(996,122059751022727),(997,11806208973589243494429),(1001,5050916750343899878843975983390752),(1005,8892402621749313249456),(1006,8265136760399987286172),(1023,684627416971264024),(1038,122059884773511),(1039,123616834470152191827386402),(1044,911199133549191299056666550380),(1054,128654538793115),(1055,981896331680506002),(1070,869298094524833937),(1071,14899863633),(1073,819735405792378934),(1075,837749804301860922),(1077,864771402066083904),(1078,65893393987040003142942866),(1079,8633918497494601515146),(1081,927821796849270862),(1083,981864992377716826),(1085,1008886590141939808),(1086,1053958323832209555),(1088,34156139261156903793066016),(1090,1094477526137757862),(1092,133605831188693),(1094,133605831123122),(1096,16912810108),(1098,121510599155912),(1101,15975290227836303171606),(1104,1094496769738727571),(1105,136905506963669),(1106,8966117539350199099539),(1107,8892402627796627038377),(1110,132506990420137),(1153,1818831),(1199,133605361385670),(1200,13429788191944845393964),(1201,864786795631353905),(1202,12322934001327489499206),(1203,76171292834336229073453258),(1204,121510599205058),(1205,1071978770998051017),(1206,3383583),(1207,2629919),(1208,1445673074652561430),(1209,121510196502728),(1210,9150666047626010296409),(1211,10551947470165694996502),(1212,708176663915671775896394014742),(1213,1121529914053107925),(1214,8264979067335235330075),(1215,8892402627796627103889),(1216,119310703411353),(1217,12986944725439260139551),(1218,2892063),(1219,1080943081916342302),(1220,2028448957264014187371642338213922),(1221,1661881594719895584),(1222,1058466873409683663),(1223,100617260548153),(1224,9150666055327558467782),(1225,119311240405195),(1226,71939277598836844201033922),(1227,8781650092016235274438),(1228,1071985916481241263),(1229,954878033860771985),(1230,7822351843989569159307),(1231,129205167055014),(1232,103366643630123),(1233,1071978770998018129),(1234,11806425149669892284448),(1235,8855419025868775497821),(1236,8855139778499468304443),(1237,101167351095319),(1238,8191273211915696021639),(1239,123158188392481),(1240,8965991420966902775942),(1241,11806479192865622130736),(1242,14020088512500382261301),(1243,13577348635934796931113),(1244,122059818082454),(1245,2629947),(1246,309514328670813196232205615135),(1247,122059885043847),(1248,8302021228151058964634),(1249,1071984269831102639),(1250,136904768422041),(1251,1139547611231568050),(1252,3121505),(1253,1715924790516776992),(1254,34156139369260888915304480),(1255,3514721),(1256,2892097),(1257,1445708812874547232),(1258,1085473625417785504),(1259,138554573168861),(1260,29319845686869884500394006),(1261,3121473),(1262,707150362641645626),(1263,3383643),(1264,2892123),(1265,1562782060006162458),(1266,3416379),(1267,2580767),(1268,3121499),(1269,1134987379708313724),(1270,9298028310144627245212),(1271,13960339658),(1272,1139534415615557826),(1273,1053874751552184350),(1274,101167352062102),(1275,8892285521561663324305),(1276,107214867234971),(1277,122060556427459),(1278,1414228693312036890),(1279,113261912465486),(1280,136353267761230),(1281,100617260753046),(1282,1139532216458084546),(1283,3416445),(1284,29319698112943136233275424),(1285,67707852650138414185193529),(1286,14315123807345938333762),(1287,133606502392010),(1288,16643448862),(1289,16644489246),(1290,103366643826827),(1291,999919528296235155),(1292,8191178609932020826246),(1293,1071980970021150855),(1294,14899765398),(1295,136355683762240),(1296,136352328237120),(1297,136354475720800),(1298,1085473625686343855),(1299,1139547611231699122),(1300,133606502391978),(1301,15973753039),(1302,130854166069423),(1303,3383631),(1304,70126036465887686671409326),(1305,3416411),(1306,1704143),(1307,1139547611231748312),(1308,9335137999662871871633),(1309,132504440135849),(1310,990912328639307915),(1311,127556637876399),(1312,12282355882),(1313,1134992872366907451),(1314,8966117539901095518355),(1315,15973507238),(1316,783706608773414958),(1317,122060086124691),(1318,1071962826468614313),(1319,1085498366644265136),(1320,594283158208390865837534789776),(1321,3481969),(1322,1135030266030686301),(1323,1117024664621293736),(1324,3383659),(1325,11585037196439035699226),(1326,309519165923766777377276010522),(1327,130853629116465),(1328,6494024117452704669832),(1329,9298244511517399384240),(1330,999917877821104281),(1331,842273746773524627),(1332,1071984268556034183),(1333,3121515),(1334,65289669010057027776749704),(1335,1855518784631537696),(1336,19647258443769736931311642),(1337,16616688732438838669006218255830958086),(1338,2028404384168011861222355525255174),(1339,1116976274834137143),(1340,1418669620776599584),(1341,1445688469694529562),(1342,9150422825756194070571),(1343,1630433372470599754),(1344,6863008486290155315225),(1345,76472749431397802879500442),(1346,14020088509751603503133),(1347,8781708647057862475915),(1348,1071985919098314891),(1349,129207314800838),(1350,123154966773807),(1351,8191345281055680061587),(1352,130853629149353),(1353,13355929156954310008879),(1354,7121204408759574691976),(1355,1071952929924366481),(1356,132506990543049),(1357,1080977166776803345),(1358,122060489121946),(1359,1085491220020134095),(1360,1139544860908855483),(1361,1080943079768596527),(1362,14020088508102268911676),(1363,136905573990505),(1364,123708951306390),(1365,133605361270938),(1366,13577366650333239574576),(1367,1695946),(1368,1013431426891849922),(1369,7084252354570109820987),(1370,122059884912775),(1371,995414828352340162),(1372,999920627405693078),(1373,927847080649941009),(1374,1103501219409232066),(1375,123709622419650),(1376,115462613680263),(1377,1121520016837673154),(1378,100615380688935),(1379,1794255),(1380,9298280542513307254996),(1381,1013431426891710658),(1382,8781650092566124912779),(1383,874060931337305936670510252112),(1384,136903694032953),(1385,1974494),(1386,999912930287337647),(1387,136355885326525),(1388,8302034751048125776022),(1389,9150454358654328242328),(1390,1085491219483205826),(1391,1094477526070509718),(1392,1013431976446238880),(1393,1094477526070542490),(1394,1013431976714641568),(1395,139104060407869),(1396,8191345281055680061597),(1397,29319845722916825407553568),(1398,8781650092015765119115),(1399,1089990971155439762),(1400,29319698112917294823981078),(1401,1094496769940324502),(1402,15772278923),(1403,136905573990569),(1404,122059885191318),(1405,819734300642893855),(1406,819750799357165599),(1407,995408229403074696),(1408,1071962825931702417),(1409,29319845722898681519357974),(1410,36890519250730488161581304996241334294),(1411,130857051955366),(1412,999919527894032538),(1413,14497210515),(1414,1094498968359362743),(1415,27808651491856696322809878),(1416,8302034753246612430993),(1417,1292566082363932698),(1418,1121520017173266582),(1419,579423041886100376785130193090),(1420,1071978770997059659),(1421,11806479192865420607517),(1422,72543851211628798608523421),(1423,138554371817693),(1424,37782916774058281973399612),(1425,8892402629997260972201),(1426,13356005721448725102666),(1427,1121528814340014256),(1428,869298094524833945),(1429,1013429226861772953),(1430,104576031414278396255133725),(1431,76171219038350535756062928),(1432,13577312604388730871887),(1433,10551803340134145040406),(1434,5756068777307792465944),(1435,14094557334),(1436,12765709902292852490266),(1437,1139547611231781084),(1438,1562802403186245664),(1439,29319845736440270149648410),(1440,1099011914909311159),(1441,15772401871),(1442,1085498367248097449),(1443,13892804755),(1444,12986944725439193096224),(1445,12987052816778924392473),(1446,1139516820946157725),(1447,1873550777474809888),(1448,9187577545775973195927),(1449,139104530219221),(1450,1950141653927059482),(1451,869297544769020057),(1452,1135039612953829577),(1453,5050916750343899878843975983398944),(1454,73450914385104509913620614),(1455,8302034751047790174353),(1456,1562802403186180128),(1457,76171182144862937690120394),(1458,1589788262728417302),(1459,13355929156955920621615),(1460,37782510927659966457446429),(1461,122060287918215),(1462,124809469690066),(1463,34156139369260889183813712),(1464,1508768004824694864),(1465,11806479192865622130720),(1466,1085473625686343849),(1467,136901546549337),(1468,1121523865061089449),(1469,13577312604388260962352),(1470,1585386372356341792),(1471,136904298954960),(1472,9150666055327558607046),(1473,16175161566),(1474,1067476821644869837),(1475,71637156846917826660335810),(1476,1089993170245845193),(1477,824256049930616982),(1478,869295345343209638),(1479,1925342),(1480,1121527164267331753),(1481,13318999609771288756258),(1482,37783396483989137116569680),(1483,1071984269831102633),(1484,1121523865061171383),(1485,1855536378965327952),(1486,1121523865060974745),(1487,122060287918281),(1488,136905574195416),(1489,136903694557337),(1490,1855536378965262368),(1491,1715924790516842528),(1492,11584965138294637936671),(1493,37783211944482009621430304),(1494,8670983146620136865997),(1495,130855172120675),(1496,12765561280205473407007),(1497,614085967522756282893936935095),(1498,1121526614444441805),(1499,9298276039463033012434),(1500,999917878022160519),(1501,8191340772507713495179),(1502,73752592536779443454320793),(1503,1067469673946742978),(1504,1121502422705299632),(1505,76473561182725834091962572),(1506,136905573720233),(1507,133605831155925),(1508,106113609998385),(1509,136905372827856),(1510,63169953139549035506647062),(1511,1949915),(1512,9298280541963685699792),(1513,14497235151),(1514,1949903),(1515,96718234826095207838384153),(1516,1121530462130938039),(1517,2332724719933924086383570313297926),(1518,1012672734756945604285477224482),(1519,37782916796570231252451357),(1520,4612172457219889520669),(1521,1121529914053034197),(1522,11806461178467179560985),(1523,104576695564619044209549341),(1524,131957302051029),(1525,1049457474527355030),(1526,29319845722916825340444701),(1527,8781695138456325701800),(1528,133597307232307),(1529,1589832797848731696),(1530,2312442300053332916468614301057042),(1531,1013431975707648145),(1532,616559428347343398083389521968),(1533,11806353092076122865689),(1534,11678318638),(1535,133602609111123),(1536,134156726722611),(1537,1053945679448522926),(1538,614091708813482203124375683222),(1539,8966117537701267316883),(1540,100615380738099),(1541,37783101309053012942479389),(1542,73449401725068866288173190),(1543,1139540462862344379),(1544,1094496770007457994),(1545,1445708812874612768),(1546,4612208486017445355549),(1547,29319845722916825407619104),(1548,1139544862318362829),(1549,136903694131257),(1550,309519165923766794971811274812),(1551,75264192578196443430985902),(1552,1121515068766740633),(1553,71939388301819284595196098),(1554,19647258430245742634549270),(1555,227808473021290068920909422617),(1556,1139544860908806301),(1557,76473745582605978566148256),(1558,122060287819799),(1559,596759038582105025218346549442),(1560,1139516821147566234),(1561,601710798886883554250876108994),(1562,1121523865061171369),(1563,138554908754137),(1564,1878069771875745852),(1565,13577366650333239771216),(1566,123709823844512),(1567,9298280542513307263160),(1568,15772426447),(1569,1117024664621359281),(1570,12765561280206010277917),(1571,34155991687204313848217632),(1572,12765709898993713274909),(1573,869298094457725081),(1574,106115489857585),(1575,1878069771875745884),(1576,74962367014721599898714310),(1577,122060287426695),(1578,9335115471767922434203),(1579,12765628834750780817487),(1580,264948488215900815754013491232),(1581,2028448958170856153064497570111506),(1582,1932097572630626384),(1583,12064490416065755627530),(1584,116009685147786),(1585,1139532215182966941),(1586,9335115460773275992221),(1587,130853696299143),(1588,999917878424813703),(1589,76473524199155797715034265),(1590,57128644878783260614418486),(1591,846779545692643467),(1592,70427898814747242860322966),(1593,12323893258702270578760),(1594,100616656593046),(1595,1058449279075721355),(1596,14020088509751939129436),(1597,122060286877767),(1598,123708346933398),(1599,8929224050653963911366),(1600,16175087817),(1601,1558361475721682970),(1602,136905171419337),(1603,133606837936329),(1604,1071978770998018198),(1605,37782510927659965920575517),(1606,1121530463204679849),(1607,136903761952962),(1608,122060287697031),(1609,1085498367919333552),(1610,9298280542513307295960),(1611,136903694672041),(1612,9150404751430072582169),(1613,9298280542513911275736),(1614,9335174030111171870889),(1615,65288783422205408773849233),(1616,684613670324084766),(1617,1121523865061171353),(1618,1819520227202367528),(1619,8597182656225532633238),(1620,1121518367502950553),(1621,11806479192865622065184),(1622,11621863147636018077725),(1623,1058448728716075162),(1624,873792346357121158),(1625,15237573616967099367498),(1626,309514329630138468605683433504),(1627,1094505567106973866),(1628,68010231737541454230691894),(1629,4827792908710909829262290019557514),(1630,130853696299051),(1631,927841582420713503),(1632,100060860170287),(1633,36573585126059736060657689),(1634,819750794995089439),(1635,123615100291544634567647238),(1636,37781330205425513064038426),(1637,122407096840658888262115334),(1638,1013431425616593053),(1639,29319808829428677921341469),(1640,11806208973589042167833),(1641,12215189558),(1642,927841582420582417),(1643,8670879537985821442187),(1644,1085498363825438865),(1645,309514329630138468605683425297),(1646,133606435135701),(1647,8892402629996925550791),(1648,8781704123664878059658),(1649,1085498363825406097),(1650,106115488948257),(1651,1071984269831037097),(1652,589330189051624733917589323914),(1653,1589821252104241226),(1654,29319845736440270149992480),(1655,71939757254718455763255434),(1656,8302034753246746378385),(1657,869287647553724561),(1658,1094478076094660755),(1659,601707171482019217629267410998),(1660,1071953480082866345),(1661,103366643761299),(1662,94905289007702009469853725),(1663,106115288473654),(1664,702614870398582801),(1665,114363102478471),(1666,8191327255111224582282),(1667,999919527893614742),(1668,19647258443765338347929626),(1669,873796744135131270),(1670,8966135548799832473746),(1671,133605831172274),(1672,8966135553747634798738),(1673,101167352111254),(1674,8781523973630522900614),(1675,8781668101465398689926),(1676,8043465016613079097377),(1677,117111881121927),(1678,8781668103114666131590),(1679,869295345208991904),(1680,130857052004518),(1681,116561924382914),(1682,8781668106413201014918),(1683,76473561110659443088392348),(1684,130856783569046),(1685,128108004450454),(1686,134706416558269),(1687,122060287844502),(1688,1121528814340161702),(1689,8302030243599805333661),(1690,9335174031210079281335),(1691,1121530463943221474),(1692,113262181089338),(1693,9664323631),(1694,113259361976367),(1695,13825605679),(1696,123151745409071),(1697,8264843975289668640829),(1698,106114214731921),(1699,927843788289327131),(1700,12987070831177165439005),(1701,13825851536),(1702,7600923311624432263215),(1703,911186135677808726171221499951),(1704,9298240007917839073450),(1705,113262583087151),(1706,8929021365024385925136),(1707,133052182446194),(1708,106114751783047),(1709,7158205993745558921362),(1710,12483625018),(1711,71938244396500786684706950),(1712,130853696299176),(1713,1376286),(1714,12886278208),(1715,1135043461848514738),(1716,129204428857514),(1717,1085464278964977830),(1718,1094505567106941094),(1719,1071958427885191337),(1720,76473376688251951876759690),(1721,130854300278953),(1722,101716571013289),(1723,1134992874514653275),(1724,9150566928848098377817),(1725,34458075653716626754568226),(1726,12322906976431257542726),(1727,70730351788228314701971594),(1728,136902151184519),(1729,129208187142310),(1730,1121502421899878560),(1731,623989790068521253647527706780),(1732,1139547611231781052),(1733,14020088509751536353357),(1734,1139544862251368636),(1735,1058448728514551943),(1736,1135028616763613340),(1737,1053911039865626654),(1738,8191327261707488919698),(1739,1013426478418247825),(1740,981853444753825822),(1741,8191345281055142944907),(1742,12987016787981905813536),(1743,134704335896755),(1744,65289410570967669760229521),(1745,1139516821147680944),(1746,1121527164266946726),(1747,136905372827824),(1748,132506990543024),(1749,579423948580465087757011222722),(1750,914332989407846546),(1751,12214755358),(1752,16241836062),(1753,130857051742377),(1754,76473745668184817652146370),(1755,120410617364630),(1756,9335137974922652352681),(1757,16240795678),(1758,1080981022584717456),(1759,9298212923638247186507),(1760,1089973376754573478),(1761,15772401839),(1762,941344690761965702),(1763,132504104607774),(1764,132506789003294),(1765,15771516958),(1766,15771574302),(1767,130857521504425),(1768,76171514199768713148104873),(1769,1121524963029229674),(1770,9187478466585983262904),(1771,130853696299175),(1772,1818799),(1773,1121502422637977753),(1774,896308694488260742),(1775,1085473625283633206),(1776,8855364996965891448886),(1777,869294795520090166),(1778,100067236249654),(1779,68010268698602847044386976),(1780,8302034746649475563680),(1781,927841588460568607),(1782,12987016787981637378080),(1783,9335115471768258035868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34826f8c61719f1 0x38c0f94d218c2a 0x31ae2658c6a83e7 0x282a223c3b1088d) (w 0x134c6ea4a0b8692 0x26b600589ac9bab 0x1d8a58bc9fb162d 0x162c3d9476386ce)) (q (w 0x34a62a88d288f67 0x3492387c1c70e1d 0x6746454d258c2a 0x30862648c209917) (w 0xf7a5adc60916b5 0x37ce2ee85df00ae 0x1f125d6c5471759 0x14dc63547c583c2))) (q (q (w 0x301e2a88c0698d7 0x259a694c6151a51 0x183c61949678c1e 0x330e0d18cc29867) (w 0x20e2628c60f18a1 0x15ca6fac941030a 0x273c2af4df78666 0x249c21287f89bf3)) (q (w 0x37f61df8be09bf7 0x37fe3bd8a071549 0x380600781e10399 0x171262cc42318b1) (w 0x1f62701c5a3160e 0x8ca702c84f0372 0x177e2ef85dd00ae 0x192a5c9cb930b61)))) (q (q (q (w 0x109c48d4e078b36 0x7d41644e098fda 0x3c0098d149c17 0x9bc0f08d591c1b) (w 0x3c00987869ab3 0xefc2794e0f8012 0x384e1df85d09c23 0xc5a70ac5471bb1)) (q (w 0x20f418b4e17815a 0x386606f82ca907b 0x221270dc2971acd 0x14cc55f4e1d83de) (w 0x3c00981d29c3f 0x4c0e64e218012 0x38960f0800f1c47 0x24ca713c48b0cd1))) (q (q (w 0xd62714c8370a1e 0x51a715c2f704de 0x38b667d831900aa 0x35a2717c6191455) (w 0x153c2814d69845a 0x38ce23586489c63 0x1b1271ac46b16d5 0x367208cc11b0232)) (q (w 0x334362411b9bfe 0x38de13d8d629bff 0x116c30e4e3986be 0x66c71c87d88c3b) (w 0x38e60ce884502fa 0x2ab271dc9d70bc1 0x336235dcaa50d76 0x1f1418d4cd98c1a))))) (q (q (q (q (w 0x178630785e09c7b 0xc5271fc27b0f89 0x9c1654e41852e 0xb2a721c297110a) (w 0x19943564e458f8a 0x28741d58ab68ccb 0x290255bc4b30972 0x2fa43334e478456)) (q (w 0x169a332cd8d0cca 0x1802333c617072e 0xec434b4be98daa 0xa5c3344e498766) (w 0x393613287d89c97 0x94a727c0ad0ecd 0x3841654e5183ce 0x39560f787c49ca7))) (q (q (w 0x358a72bc2cb059e 0x2ffc34f4e5983de 0x39641644bff89de 0x2e6272dcd6305d2) (w 0x30fc64b4e5d987e 0xba433688590b76 0xcec14b8d6310ae 0xbd43fe4e5b9cb6)) (q (w 0xce440d81971c72 0x1cac3174e5f9ac6 0x281c6b1827d063a 0x397c20e85610ef6) (w 0xcec42d884f0a2e 0x396c6e483391036 0x16fe2a785be8e57 0x396c3958dc90c65)))) (q (q (q (w 0x1cae3048d6304fa 0x215c72fc02b10a5 0x38e45be86969cc3 0x273c50982f70b76) (w 0xac4298aa50f9e 0x1cac42a8dbb0a2e 0xce440d831d109e 0x21046b1833b10b6)) (q (w 0x30dc34b472b9cb6 0x36ee2dd8b7d8d22 0x6dc1af4e3985ee 0x28ae30a8a2a9cb7) (w 0x3882731cd6f1c41 0xbc47104c8d991a 0x185c2e982349ccb 0x14c02b8aaa9ccf))) (q (q (w 0x39ae27a84129cd3 0x2400780130ffd 0x3c00487a29cdb 0x79c1674e6f8026) (w 0x240e74e7185de 0x38846b34e738026 0x15342a889189ceb 0x3c00488729cef)) (q (w 0x4744164e798026 0x39f62d986909cf7 0x73433882c91bbd 0x3c0048d5703c2) (w 0x39f432e87c50026 0x355a5bac35916ea 0x38843e28a270ce2 0xb246694ddf8026)))))) (q (q (q (q (q (w 0x4c00481cd1bbe 0x377e0f0800f0f8a 0x170434886a51159 0x1a42352cddf16ea) (w 0x18346a548ad8cba 0x1eae11287aa96eb 0x377e48d83bf1251 0x334a73dc12f1cf5)) (q (w 0xefc5874e7f8ce2 0x2fbe3048bee9d03 0x1ab2741c33b0629 0x16cc5f746ad8676) (w 0xbb4742c24717df 0x3a1e35282f71c42 0x2ff413b860d1ac1 0x1a9635282f71d0e))) (q (q (w 0x1f25fec21f049d 0x143443b4e878c1a 0x4c004878510f6 0x19c445c4e89801e) (w 0x3a3633888ba9d17 0x3c009800910f5 0x66c0cb87d49d1f 0x3a4e10685a29d23)) (q (w 0x3a564ac86711189 0x3a54336866f1185 0x494097881a9d2b 0x22dc33889229d2f) (w 0x3a6e08f88229d33 0x3a760c3818b0fd9 0x24f274fc00f002d 0x4c6ab4ea18cda)))) (q (q (q (w 0x3a8e03488589aaf 0x341a752c6090b45 0x257a683c54d08d6 0x257a753c3ad076e) (w 0x257a754c3a90762 0xe0c44a88890b1e 0x2c2454e8aab1d4e 0x3aae235854d09fa)) (q (w 0x246a548c22d1521 0x350448d4ead80ee 0x3ac613183529d5f 0x3ace16c818906a1) (w 0x30d2100c2010b61 0x15447564eb58b76 0x157c328870c9d6f 0x258c477470d8d3e))) (q (q (w 0x84c14249639546 0x3ae62f48b669547 0x22c04382150509 0x3aee13a835c850b) (w 0xdc41b7837b176d 0x3afe17d8e789d7b 0x12ca760c2970c99 0x176c11a4ec3815e)) (q (w 0x278c27845db8c2e 0x16fe30885be9d8b 0x27a763c96d0dbd 0x19b4337831f05c2) (w 0x3b2e39d8bfa9d93 0x2fea766c5110e8d 0xcb45ee4ecf85ce 0x2d262608b4897bb))))) (q (q (q (q (w 0x92a766c5151d99 0x18d46e047258e4a 0x194c32c8d7a9da3 0x92c00e81e49af7) (w 0x187c1d38562803b 0x1a0c2ae41e58856 0x144421187528d07 0x2ab40f2850b0a2a)) (q (w 0x281c52989cf154a 0xd4c39987370e72 0x2c1c1c147538bd2 0x1b04383801c9da7) (w 0x3b56064817a8e0f 0x2a3a76bc4bb1305 0x207c3a84a8f88e2 0x17ce1f985f29db3))) (q (q (w 0x158266bc05b19ad 0x30e43994edb8a16 0x3b760fb8ce09873 0x37e276fc3d718c1) (w 0x15cc3e78ee18d02 0x19e460b4ee38d3e 0x105a60bcee30cf6 0x4ac35c4ee387ae)) (q (w 0x3b9627186928257 0x9426d2c1eb1b49 0x10f42bc4ee784ae 0x14bc6cb4ee98a96) (w 0x2cac775c5790aea 0x1ed432d4eed97ee 0x1ed610f8ee68cb7 0x172635085c909e1)))) (q (q (q (w 0x2ffa580c21f1601 0x1ada5ffca071466 0x7ac1294ee78c1a 0x3b6e2168eda9ddf) (w 0x1ae2778cd970af1 0x10bc5954ef381aa 0xe861d0873e9deb 0x11424280930036)) (q (w 0x157c2b0869f07e2 0x1f1c0a9815102f6 0x1c8c37586f7139e 0x47428b830b0e52) (w 0x9d42aa44858656 0x4bc28589d88aab 0x15842f3820e9def 0x1ce452989cf0c46))) (q (q (w 0x375c129420f8e6e 0x3be60a585709baf 0x22b277dc11d0615 0x151c27e4efd8b76) (w 0x3c066cb857a9dff 0x15d42bb84db1b2d 0x3c0e32e86ae89b7 0x3c161a882b50615)) (q (w 0x36743c1873b0d9a 0x25ac22c84169e0f 0x3c263068d7288b3 0xaee12582bb0611) (w 0xaea785c5b90d2d 0x1c9215dc7130e46 0x1cc44d982b5056e 0xe0a15dc3250576))))))) (q (q (q (q (q (q (w 0x1c963188a4f0806 0x3bca093c1270255 0x142c34f412b81a6 0x15e42998ac29367) (w 0x17f41c14ef38aee 0x178e2c085e29e1b 0x32326fccdf90f35 0x2dc14e4f0f8b76)) (q (w 0x18841d185b0816f 0xe8e12082450c46 0x183c2c086611da5 0x33c60dc8cf09da7) (w 0x1692392c48d0e49 0x2ffa6c1cd830b06 0x2902788c50b025e 0x27f47884f1380ae))) (q (q (w 0x17241864f11825e 0x3c5e1df8bb09e2b 0x17a40ed87530b9d 0xd4c3988a59044a) (w 0x27da0edc32504c6 0x8941844445888a 0x27de06489768ea7 0x1c8c4bb89ab0615)) (q (w 0x4bc1a9873112da 0x35ae0fa8d6a9357 0x2a625cbc21b172d 0x17ec7694f198896) (w 0x16d422586329da7 0x3c6e0d381708897 0x319278ec67f0c41 0x1e5c2e84c659e32)))) (q (q (q (w 0x3c7e33b86209e33 0x3702549c3bf1525 0x2b0c2ba4f2183ce 0x3c9622489f09e47) (w 0x28b226dc1b509b5 0x4243174f2784f2 0x20d432988388213 0x257428589328ca7)) (q (w 0x3cae03588e49e53 0x31ba796c06900f9 0x7341684c6f8456 0x7840098009001e) (w 0xd1c18b4f2f8f8a 0x3cc603b8926868f 0x246a799c0771055 0x11405e4f3580d6))) (q (q (w 0x54c0a886590cae 0x1ccc37483330ae6 0x281c38640459636 0x2f64b687790de2) (w 0x1a469f854f0fd5 0x19665d18cd28caf 0x1f12374cd1300f9 0x13c0b9470d8422)) (q (w 0xccc4154f378632 0x3cee03b891e9e73 0x42279ec07700f9 0x3cfe13f81098b82) (w 0x206a7a0c5b31181 0x354c03e4f4380ee 0x3cd679a884e9e8b 0x1fe27a3c0690fe5))))) (q (q (q (q (w 0x12ec75a4f4980d2 0x3d3675a8cd29e97 0x1fca084c27d0211 0x2a6e54d87e90846) (w 0x1fd27a7c211059d 0x35646b04f5180d6 0x47c5814f53949a 0x3d562dd85a69607)) (q (w 0x24927abc0771245 0x56418b4f5980ee 0x124c7254f5b82c2 0x142c21289189ebb) (w 0x94a7afc55f0ac6 0x1dc3fe4f618426 0x32fe65f88409ec7 0x200a7b2c0771241))) (q (q (w 0x201a64cca771932 0x1f8a16eca7705ba 0xb4c25e4a779576 0x2aee03b880a897b) (w 0x3d9e493807710b5 0x39ca728c2711ca1 0x442739c1e1001e 0x198c14f80ab015e)) (q (w 0xe417d8af70e0a 0xbec08840ab8f8a 0x2bdc710429f8072 0x3dae32e8a271ed3) (w 0x3db6009800f028d 0xb94170832f03b9 0xcbe13189a506a6 0x3cba7b7c27f0f89)))) (q (q (q (w 0x2c0a797c2cb05de 0xccc60b4b038a1a 0x3dce03b8e789ee3 0x21627bac07710a9) (w 0x98c5bd4f7780ee 0x18945bb856296f7 0x1cdc39c8a53139e 0x2dde131842306a6)) (q (w 0x3c7bcc1cd0591 0xd4c53b4f7b8012 0xc5a53bc7830e76 0x1dc6b14f7d8f8a) (w 0x3e063bf8d9c9eff 0x98c6a94f8396f6 0x1df452986251f0b 0x3e1e7ba84231b3a))) (q (q (w 0x2fce2118bf31b39 0x5ea7c4c3bf1671 0xccc2b980bd0572 0x212c45b88e51056) (w 0x142c3f540bd924e 0x154469f4f8b8ff2 0x2f27c7c07d1f1b 0x39dc425882b023e)) (q (w 0x3e461318bf2817b 0x216a7c3c5b31f0d 0x47c4974d999b32 0x27444d24f939066) (w 0xc6a7cbcd9d1f2b 0x2f27ccc7c51ce6 0x135c75f86930ca2 0x108c13186ba817b)))))) (q (q (q (q (q (w 0x2d6c015885510a6 0x206c199867110ae 0xd1a7cdc85b1082 0x16ac7c34f9d8f8a) (w 0x3db47ce4f87938a 0x295405e8f8705f6 0x3e3c0d38eaf0a9a 0x2f603e855102fa)) (q (w 0x5ec03980d30089 0x47c58d873112da 0x23dc438882b05b6 0x212c45b88e5124a) (w 0x206a022ce77124e 0x1dc42d88591ee2 0x153452a80451442 0x2f469f81a71446))) (q (q (w 0x1f42a8817d01ce 0x3a6475f8704808b 0x2a414f40bd89ae 0xc5c0a38e7301b6) (w 0x15340558a15062a 0x2e7474440a989ae 0x273c31285610b56 0xd4c39b873914a6)) (q (w 0x254a14fc42304c6 0xc6a5cec8c10ce2 0x23c2744ce731eda 0x2e7414f88b10ce2) (w 0x3a2417d89c50b82 0x2a418e80ab1ed6 0x5f42a684d7017a 0x284a054ceaf034e)))) (q (q (q (w 0x1dc50940ab9e7a 0xa7e0558a00817b 0x1f40228f8f0152 0x11cc5f540458aa2) (w 0x271414b82cf1842 0x153470c84d701be 0x2a602282f301b2 0x248c06cc2971e5d)) (q (w 0x37c4928b9d8cda 0x308606f80d897d7 0x215a74cc7c51e5d 0x21646108f2f8cda) (w 0x2a42a88beb1e7a 0x1dc4214045808a 0x21525f5c8cf0153 0x1dc4674c218aae))) (q (q (w 0x2a6054807c9f0f 0x3e7648c81251055 0x1fb27cfc1ef1b81 0x82c3174fa180d6) (w 0x3dae3e28f6a9f47 0x1ca41a982490619 0xfc41d04fa58e72 0x15842af84810126)) (q (w 0x273c0a8815312ee 0x14347d286eb0dee 0x39dc7ce882b0646 0x1bc47b8871123a) (w 0x15342a8807300ee 0x208433788368743 0x5f41d08f8687e3 0x69c2a8804500fa))))) (q (q (q (q (w 0x154403e8ead1f1e 0x3e6c7838c208903 0x14341918e971082 0x2152375c84d1036) (w 0xbcc5bb89c50b66 0x1544425854d0dd6 0x1ca2375c81b0646 0x3864144830b1dc2)) (q (w 0x37344f94b7785a6 0xd443988723061a 0x1bac42c8a1316ee 0x206c74b83230a1a) (w 0x210c4268f8f034e 0x1f40be8481109e 0x15446a9854d008a 0x16cc34b404580fa))) (q (q (w 0x1f1473983148903 0xdc41b585a08dd7 0x2dde030808693e7 0x51a770cc97001d) (w 0x3a22783c005000e 0xbbc73c4e898f8a 0x240098e9e9f1f 0x20dc199895c9d3f)) (q (w 0x3e9e09788ae9f37 0x5b27d4c03b010d 0xd0c0b84fab80c2 0x1494061816c9f5b) (w 0x1c141088dc09f5f 0x3245e64fb18d2e 0x3ed677e8f9e9f67 0x21ca7bdc7c51ef5)))) (q (q (q (w 0x3de27dbc13d0272 0x29f44a74f7983a2 0x3ee67ac807c94fb 0x15447ddcba31cf1) (w 0x135c7dd4fbd89ae 0x1f403b8fbc9f77 0x3efe63583829f7b 0x3d6274ccc751d31)) (q (w 0x3ef62a8807d1f7a 0x2e7606f85511739 0x327a7e0c66d1245 0x2e7445b4c9f85de) (w 0x31925cec5510cde 0x319635a844b1e1a 0x305a36dc6db01ad 0x1dc5ce4fc38a16))) (q (q (w 0x39da5cec07d1f7a 0x1cc47824fc580ee 0x3c16378896d13ca 0x27fe03b855113fd) (w 0x1f2632cc6b18c9 0x15447c349ff93fe 0x7bc73c4f8780fa 0x3f2616982cf1f8f)) (q (w 0x2b161258ac5061d 0xf7c4c08c9f001d 0x247c2c08cb707f2 0x1c8c562821f044a) (w 0x3f241aa87310e26 0x153435a866d1246 0x3e342a8812f11f2 0x248a1efc19101be)))))))) (q (q (q (q (q (q (q (w 0x98c490866d18ca 0x249c7c683df04ae 0x15440c888f90742 0xc9403e8fc5063a) (w 0x27fc0228f8700ee 0x11603e8b9d1f7a 0x26aa1efc6b51471 0x112c7df49ab9f1e)) (q (w 0x98c49083df1246 0x249c7c689ab04ae 0x154435a88f90742 0x1dc33681911f86) (w 0x1f47e280451f0e 0x1165ce8fbd13fe 0x3a4a1d0c05b010d 0x24e21efc6b50436))) (q (q (w 0x11475b49ab9bbe 0x1b9c09a404580fa 0x13b209ac0a10d7e 0x1ad467746bf8ed6) (w 0x6740d287d68dcf 0x37240bb8854834b 0x2e8c6b1476b8b56 0x372a4ffca1309ae)) (q (w 0x2f6c2774a398ce2 0x3c6438a4ac589e2 0x1c560f1824b0afa 0x2e7648f85e91241) (w 0x2f6e45b82db1249 0x2552632c0c30229 0x4c3c24cef9b3a 0x1f626e5c00f0012)))) (q (q (q (w 0x1144ff4e9380da 0x11406f8e98808b 0x27fe35a8f3e808b 0x3c00480130f01) (w 0x3c660ce882a9d33 0x220c4a289091311 0x2544285892c9313 0x2de05b864a9e7f)) (q (w 0x15446a94f878c92 0x15440228f449f1f 0x2d765ae83f8808b 0x20927dec6430d21) (w 0x8945d44fbf830a 0x3f0e06f8e569753 0x14344124fc585e6 0x3f2e0c28b029f93))) (q (q (w 0x2c927e6c50d1659 0x27a434d475f8ebe 0x3f460d98d3e9f9f 0x3c00986710eed) (w 0x34fa7e9ccd30012 0x18ac4294fd584f6 0x3f667b98d629faf 0x1baa7eacfd506bd)) (q (w 0x1dc42946eb8676 0x3f7603b884c9fb7 0x247a79acf350fd9 0x3f7448c4fdf9fb6) (w 0x33fc3378e0e9fc3 0x9f47104fe385ea 0x3f9e33788b89fcb 0x16ec7104fe99266))))) (q (q (q (q (w 0x3f5617a8fd49fd7 0x3fb60c2818f0fad 0x36327f7cf751241 0x393442a4ff18cba) (w 0x2a605488ce9c9b 0x25326facdf510b5 0x39d27f9c8d9044a 0x15347444ff58f8a)) (q (w 0x231c337895c9fef 0x214c3b5885a9ff3 0x3f567ea8fd89ff7 0x3dee0f080131ef5) (w 0x11403e8fd11fa9 0x3fb468087d8808b 0x248413287e89a03 0x28e651c88409fa3))) (q (q (w 0x216a7eac2f91fc5 0x213a7f1c7f900d6 0x19bc46e4fa19f42 0x1b9a7fec8af1fdb) (w 0x20ba7ffce211ce6 0x154402250018302 0x204c0d188ee808b 0x6440c58806a007)) (q (w 0x6440d187fca00b 0x23043378954a00f 0x1ad40768b90a013 0x3c004887681db) (w 0xcec7da500b8026 0x3dea806c2ed1ef6 0x2f041ad81bd04f6 0x20da806c2ed201a)))) (q (q (q (w 0x1fea807c9331606 0x206a808c18b030a 0x404680887fd032e 0x404e40584c51249) (w 0xba47b9501580ee 0x2c0c0648e56a02f 0x405c03b882b1cee 0x154c1238045202a)) (q (w 0x154c1238045201a 0x40661748d62a01b 0xd6c1ac8e370379 0x3f5a71bc553008a) (w 0x157c3bc8dcd13be 0x1534426850d024a 0x210c3fe8859098a 0x206c80c8e370e56))) (q (q (w 0x91c022900d1096 0x1cac7bd8fb50aa6 0x91c80690191c6e 0x91c02290110aa6) (w 0x131446e4e378aa6 0x1fdc26287d49ef7 0x157c2b09013084a 0x40360d68d3e9faf)) (q (w 0xcfc80b901b86b6 0xcfc80d90191c6e 0x38de2a88d531c6e 0x3a443fd81a10fad) (w 0x406e2a88e789d23 0x13144ae4f7f9efe 0x37347ef501d9032 0x3a5c03b862b10b2)))))) (q (q (q (q (q (w 0x3f7e5f5877913be 0x35e27bdcf7b1009 0x145c493501f8a9a 0x142c6fd50219056) (w 0x3e326fdc5630abe 0x3dfc174835904f6 0x3f5c285901c9f1b 0x408e1408e98a03b)) (q (w 0x249280ed01d1bf5 0x19b46ab50259f82 0x9ec0d68d84a04f 0x1a442518f4ea053) (w 0xd7a7a7c2e917b2 0x40b613d902b835a 0x3dfc174902f9a7e 0x1dc48c50318aa2))) (q (q (w 0xd14395854d2067 0x40d67c685532062 0x40c46bb8f4b0abd 0x3cc27a5cf7f206a) (w 0x3d2c3bd8a070d3e 0x40d46bb8f4f0ca2 0x40c41a2872b063a 0x15447c685531efe)) (q (w 0x403c58186529aef 0x84416788850192 0x1a7c35085e71646 0x157c3bd8a0705d2) (w 0x40cc798855314aa 0x3dfc1a2872b0d6a 0xc746bb90310a9a 0x11480a85531f1a)))) (q (q (q (w 0x3e341a2872b048e 0x194e81885531aee 0x1584809842312e9 0x2ffa591c5530abe) (w 0x20ac812811f052e 0x1dec8198f3100ee 0x153452a86531646 0x1cac18e8247008a)) (q (w 0x3e342a99031068a 0x1ff2329c5511aee 0x1f520d0c18f0342 0x35de0d087d90316) (w 0xba43299011205a 0x154c12380451efe 0x3d2e5ce89268ca7 0x3d3e40581971055))) (q (q (w 0x3dfe40981971065 0x3e364938b9d0d41 0x312807c07711c9 0x40c60b58171092a) (w 0x194e71b86531f1d 0x358a71bc9031fb1 0x1dd469f4f8f8316 0x21723bac359068a)) (q (w 0x1f14513485d867e 0x194c4814a279c42 0x2fa435850338692 0x9ec6cf81bd0a56) (w 0x2fa61ad83591b1a 0x14140bd89851645 0x193a81ac4f9022e 0x40e620a90378b36))))) (q (q (q (q (w 0x257a7dec58d1f79 0x12e281dcb990b26 0x16922cfc2cf0b3e 0x1a24163903d894a) (w 0x40e47de8e332076 0x40dc164503b88d6 0x140e81a8502a06f 0x11ac81ac7c5206d)) (q (w 0x40fe1a486530d6e 0x41060bd80771a8d 0x1664335848f12bd 0x410e2358d670c9a) (w 0xe342cc8bc709cd 0x411616184b90966 0x154c35b846b2086 0x124c58b504785da))) (q (q (w 0x40fa824c66b0702 0x39c1a48653208e 0xba413e8774a07f 0x34fc8168d468eeb) (w 0x1e0c37c817b00ee 0x15427e85051646 0x40ec2818ebd1a16 0x26fc2cf90370192)) (q (w 0x194c23582e90d6e 0x39c81f87750692 0x9ec0de47758316 0x40ee1a2835b06b2) (w 0x3f823bad0330ee9 0x2e627f0cbeb12ee 0xb2c20a849f0b2a 0x1654167503f85da)))) (q (q (q (w 0x367c5ec8691093e 0x367e17686b7207e 0x164e5cc8593095d 0x19242c986892079) (w 0x167c81b82c71f7a 0x164e35b82ed1b3e 0x3e2c49a8d791ebd 0x2cfa2cfcfd7203a)) (q (w 0x383c285812f098a 0x62c80588911aba 0x3d7e0d6808a9b3f 0x194c2c9845b1b3d) (w 0x40d43bac7750692 0x367e1a486530d6e 0x1664335848f095d 0x367c8228d670c9a))) (q (q (w 0x164c35b80e70aa6 0x164e3ba83490ca6 0x40ea3bac59d0971 0x40ac81d4d9fa05e) (w 0x154c6cf4fbd84f6 0x164e073859305d2 0x28c25f84c30ec5 0x1de45d484ef0abe)) (q (w 0x25b41f489e51466 0x25dc5878ef70de2 0xfa6097850b0316 0x367e46f812f1269) (w 0x12da2c9d0330b25 0xff429d501d9702 0x2e360f78b8ca05f 0x1f8281ac5b714c5))))))) (q (q (q (q (q (q (w 0x5ec03487eb025e 0x40f61c084e6a077 0x1adc14b903f2071 0x74a81cc2971cea) (w 0x40e281fc0e101c6 0x194c2c98297171a 0x297441545938692 0x41161eb8aaea073)) (q (w 0x2c1658483d11609 0x2b4a823d0271c1d 0x1fda825c3490ca6 0xbb472e504d8cda) (w 0x39742ca86b69cbb 0x413e2368b369cbb 0x25244ae8485106d 0x414646e89111116))) (q (q (w 0x3f02829c66d12a5 0xe4480e4fc180ee 0x237c1128950a03b 0x2e2476f89eea0ab) (w 0x2e044c88a5717a6 0x295e70183910786 0x105276fcfc11eb1 0xd2432987c51cba)) (q (w 0x1f1470082c89cbb 0x164c72e8ede9c03 0x414e82989549f83 0x18545c7858314ad) (w 0x416657a903ea0af 0x18545c785832039 0x194c72e8fc120ae 0x397682585930692)))) (q (q (q (w 0x255220ac7c50829 0x348476f4fc18cda 0x7bc71c8b8f0b06 0x164c72e83490ca6) (w 0x38e61c884b68b27 0x3c0f080091c45 0x1bac1748db89c47 0xb3c24f86489b73)) (q (w 0x22b438285950b1a 0x1546854e5d8cba 0x11ac81b850309fa 0x140e07180c913f6) (w 0x108c48c8b031055 0x141428189a7934e 0x25b43bc855f0ac6 0x32469f885d2082))) (q (q (w 0x194c35b8e5d1206 0x240c80b8e570692 0x194c825818b01ce 0x139a281c5930692) (w 0x2c0e25984b90756 0x240c35b8e5d2029 0x405280bc3490ca6 0x240c80b905785da)) (q (w 0x140c1a4865301ce 0x16546e045038b26 0x2c140a24dc19732 0x134c24f8c8f1506) (w 0x32435b89fb1b82 0x108c8124a8381c2 0x14144d38a8320a6 0x25b43bc855f0ac6))))) (q (q (q (q (w 0xd24329885d2082 0x3b7a4d3c0c91a7e 0x62c4d38a8385da 0x269e281904b0b26) (w 0x2656557836d1329 0x269a582c3910c2a 0x269e1a486531206 0x140c1658f9f0f89)) (q (w 0x240c2818a83134e 0x1ada4d3c3490ca6 0x39c80a84bb1b82 0x30b61c68c2c9507) (w 0x240c07390571505 0x140c1a48653134e 0x73443e8b028a07 0x1dc56f88f903f2))) (q (q (w 0x1e0c37c817b0192 0x303c6c485050abe 0x91c5c78e671ae2 0xd2432986b70aa6) (w 0xa5c18b8053022e 0x1e1a4d3c33b1c82 0x12ec26288a11922 0x39c73389a71b12)) (q (w 0xd2432986b70316 0x390414b831700a6 0x194c35b86150676 0x269e2c985030692) (w 0x38469f827b1c01 0xbb45e08e5701c6 0x2e3c19d86650676 0x1052541c3490ca6)))) (q (q (q (w 0x105675a8b990b2a 0x16561658e3f1a7d 0x164c281904b1505 0x206a281d033134e) (w 0x2f7c12b8e4d2056 0x164e42a85e9155a 0x164c4d3cb8f10a5 0x210c1a4865305da)) (q (w 0x212c42a842310b6 0x96c1e345938a06 0x2ab44da89b70afe 0x373442985e91d72) (w 0x281c2c988590cda 0x1df43bd8a5914a6 0x215421185630ef2 0x216c428883b2096))) (q (q (w 0x96e281884b1086 0x358a1e3d0291ac5 0x140c07385531f7a 0x6843ec85032032) (w 0x96e28180e704b6 0x36743be8a530b25 0x21645cc85b310aa 0x212c12d84bb098a)) (q (w 0xf1c69f45938a06 0x216c2c985171036 0x140c12d84c510b2 0x6841e387d88b27) (w 0x131442c85932022 0x40cc28180e704b6 0x39342a087d88343 0x9f481a425b90aa)))))) (q (q (q (q (q (w 0x26d633688588b27 0x26de1768e5d0d6d 0xbb44db8f9f1ac5 0x140c1a486530342) (w 0x2a0e74b830a936f 0x1d4c6b1831d17d1 0x210c23590370512 0x1adc3048b8f10a6)) (q (w 0x21342868fde97d3 0x34fc42e881b17d2 0x154c2b187830d9a 0x26dc42c84c501ce) (w 0x215430a884b0846 0xd2432986b70c12 0x404242ec5030342 0x39c42e817d169a))) (q (q (w 0x3cbc28190190342 0x68628189b710b2 0xc5416580ad1961 0xa5c721872b062e) (w 0xc74414485d9092 0x281c34d8aa50ca2 0x157c3be877b14a6 0x17a41e3881b0a2e)) (q (w 0x21542f4825b136a 0x217442d885715a6 0x6845c788530aa6 0x96e28183490ca6) (w 0x206c57484630cd1 0x1a6c54285051b32 0x212a334c65110b6 0x1f3452981771206)))) (q (q (q (w 0x16cc42a85e90cd2 0x21645cc86930b56 0x214c12d84bb098a 0x216c1a48653171e) (w 0x154c28181a110ba 0x5f43c6901084b7 0x40640d080e704b6 0x39642d2425b8a06)) (q (w 0x10543448595094a 0x1adc6c685830cca 0xd243298b8f1206 0x21746dc833b1b46) (w 0x140c2a981a104b6 0x34fa0d0c5032032 0x19b440b425b9206 0x1ff430a8aba882b))) (q (q (w 0x6841a486530d6e 0x140e03587f68343 0x25dc4164595924a 0xbac7e146699666) (w 0x85c2d141a18342 0x2a94497478d83de 0x21762f48bde9053 0x26de3fb806d1249)) (q (w 0x258a542c54d1c69 0x18245a24963848e 0x2d363078cb6968b 0x270a5ccc27b2045) (w 0x182422549c38c2e 0x2f7e2a58cf08897 0x385a076c5bb01d9 0x185c7314be9815e))))) (q (q (q (q (w 0x33c630b8a2c996f 0x2c126b8c6b504a5 0x161c5c94b058aa2 0x72e0e58d7a9727) (w 0x3bb22c4c5890be5 0xbc47d845f3834e 0x36361788fb49af7 0x3b2236cca9d0db1)) (q (w 0x61424241d783ae 0xe8e0ec83a2890b 0x40720e4c1c914e5 0x1a940844a738aa2) (w 0x295e2a88a568213 0x16b25e1c6611785 0x162c0e543b18762 0x16b60ce8b688397))) (q (q (w 0x115a3e9c6090fa5 0x9ec68f445786fe 0x347e2f4893896d3 0x19226dcca2b1a7d) (w 0x49441c4dc186de 0x38060c387d69b9b 0x20e259acb350ff9 0x20ca70bc85b02fe)) (q (w 0x2a3271ac85502fe 0x5fc5994e598342 0x398e59585789cbb 0x136c28d851d1b2e) (w 0x2cd40bf8e009ccf 0x32ce1df8cb29c03 0x1f275cc12514b9 0x3b7e35b8ec98c2e)))) (q (q (q (w 0x3bb60fa86171c05 0x411a797ccf100f9 0x38847764fb185d2 0x213a7dec26f1f6b) (w 0x340668087ed2002 0x204a7decfbd19e1 0x6e469f4e359c6a 0x3f7e0bf882e9f87)) (q (w 0x2eca395cead0e55 0x1fc2800c36b06f6 0x414449f501580d6 0x40662298578a02f) (w 0x277c1858c011889 0x6b45464c458e46 0x684750501d8362 0x29cc1088a569d43))) (q (q (w 0x295e30a83c31a42 0x160c52b8fc31d41 0x33c2539c07d171e 0x29cc77686170f1a) (w 0x39d23c6cb8f0b06 0x3042539c297171a 0x1eac2828a550776 0xcac08e85e914ba)) (q (w 0x20bc469884f1272 0x2e361958efa823b 0x206c426850f1d71 0x96a73ac84310a6) (w 0x1f40d0811d0372 0x4763c68b8f14e6 0x215449d81b91e8d 0x47603e81a1023a))))))))) (q (q (q (q (q (q (q (q (w 0x250442d81b91e91 0x47603e81a1023a 0xb0c32485990971 0x4723c6d0432092) (w 0x9ec72c411d9bb2 0x406272cc1a11d1e 0x16941c684a515c2 0xa1c0f782171cae)) (q (w 0x2da4813428786be 0x4741af8e59050e 0x1f45c7858314ae 0x2afc56c42879f62) (w 0x2b662218a1d1b2e 0x1e3272cce7510a9 0x1e365c78bcf08d6 0x1f41748f731cb1))) (q (q (w 0x27b4481878d1ece 0xa1c5c78a7300fa 0x68480e8dd9023a 0x96c03e411d80fa) (w 0xa1e5cf838284b7 0x47412d8b691c6d 0x9bc678411d80fa 0x4766ec811c84b7)) (q (w 0x383a3c6cf5910b1 0x3a8c3fb81b916d2 0x47445581a1127e 0xe4421d411d9bb2) (w 0x27b637c89f68877 0x2eda08ecad30239 0xdb420d4b9f9112 0x64c3ec4e3786d6)))) (q (q (q (w 0x64e7008b351036 0x1f5259ac06b0fc1 0x39663fe8e0180d6 0x18aa73ac26f06bd) (w 0x14346ce8ea193c2 0x39ec4264ea3824a 0x4943154eb99d2e 0x1adc30a8eae9df7)) (q (w 0x1baa7a4c07d0342 0x1bae19d835b05d2 0x1f27acd01510a5 0x3d240dc8db99b72) (w 0x36e66dc8f489f63 0x28ac6dc8b691fb1 0x37647a48fb100fa 0x36e614a8e5296d3))) (q (q (w 0x394e1bb836f2001 0x285a7a4c1cf1aa1 0x401c4224a1781c2 0x57c0444fb1a00a) (w 0x3e14125415f811a 0x23240d188049f0b 0x40564e78deca003 0x105a78dc05b1e35)) (q (w 0x37c50c501980ae 0x40760e98e1a9433 0x2e9e2858ba71365 0x35f236cc13d0db1) (w 0x35d444250238846 0xc6c0a18f6d03ce 0x26920f3c2970456 0xb9c7ca4d758e76))))) (q (q (q (q (w 0x262e4c58624a04f 0x262c3c1867f1ae9 0x3e926bac2630ac6 0x1b244d2502b8ee2) (w 0x19f434086252067 0x69c085503784c6 0xe400950418182 0x3efe7df8844a087)) (q (w 0x2c0a823c4bb0965 0x118406b847501ce 0x1b1400187690dba 0x1be44bb801b013a) (w 0x157c59f878308b6 0x1b0206bc12f0aa6 0xc7c00d80790da6 0x3674136826b04ce))) (q (q (w 0x1de41aa835112ee 0x1dcc4ef873b0df2 0x189203cc12f09de 0x193223ac3550cfe) (w 0x28643ff46d388ca 0x77c07383028dbb 0x394c36ec6dd1ef2 0x2c0e7e488e69433)) (q (w 0x3efc0ce81911035 0x23940c8884a9ca7 0x3f2629584fc9f7f 0x23b44738e1111c9) (w 0x21ac0c88766a093 0x41461918cc2a097 0x1cc22f6c2990bd9 0x1ef46be5057988a)))) (q (q (q (w 0x416e1928c168f7b 0x10c420c505d8a16 0x10462188410a0bf 0x193a4ccc2571331) (w 0x212a830c0b3016a 0x3592831c8530c56 0x10fc3d650658322 0x41a6444853aa0cf)) (q (w 0x694412819b0fc5 0x182c21f8ee28337 0x27941928f109dc7 0x41b60708d06a0d7) (w 0x1ca41a88c090615 0x365c69f4c098e72 0x9541098e72a0df 0x6bc69f507184a6))) (q (q (w 0x41d61998822a0e7 0x1c68d84731581 0x169c34682cc9a37 0x1a3669086150c8e) (w 0x1b4a83bc22b0635 0x11bc32746d38cc2 0xf4427c50798532 0xdbc1b584aea0f7)) (q (w 0x41fe09d8058a0fb 0x13fa1d8c3b108a5 0x3482229c3d10286 0xe445858d0503a6) (w 0x74c81f87be89ff 0x41ec58b47bf8b06 0x20ac5c688cea0f7 0x2bd42c150819096)))))) (q (q (q (q (q (w 0x42162328bd2a107 0x2ff25cbcb971f3d 0x32440e4bfd84ae 0x421e2638b049f3f) (w 0x133c26689130705 0x422e267907ca113 0x29764968a5d11a1 0x42361c08469162d)) (q (w 0x3d22847c38f0961 0x39ac2b84f4983a6 0x42461998aa49cd7 0x348e4af907d1a45) (w 0x424e3498af705f9 0x235c46c909111bd 0x82c6e850959046 0x37465f785b31d4a))) (q (q (w 0x16cc84bc2fd0d2d 0xe0a84cc6091722 0x1b241a7509b9216 0xdbc00a8d0ca13b) (w 0x45c185509f86e2 0x36066c0835aa143 0x208a851ca4100f9 0x18aa852c805032a)) (q (w 0xb7445847bd8f7a 0x249c315893485bb 0x373449a50a792a2 0x42a61fb83dc9b9b) (w 0x24b253cca790619 0x429c27788299052 0x1bf2855ca071466 0x8e42c587650406)))) (q (q (q (w 0x11ec2308cab0556 0x3cea2c5c3510d3e 0x37f237eccc9044a 0x239447a8cc98bd2) (w 0x23bc41288e711da 0x206c66488549bfb 0x3326426884b10a6 0x21da051c0a30b15)) (q (w 0x1d9c3d188731d02 0x94a43bc0c901c6 0x60c3eb4f3b8b3a 0x2d6466650ad831a) (w 0x42be03587ea96b3 0x3332858c66f129d 0x4bc27750b3871a 0x42de4bb876d216b))) (q (q (w 0x1f7a85cc457205d 0x1b44db90bb8cde 0x42c685888be936f 0x213a15dc2250575) (w 0x24e44078ddf184e 0x2ec46e44c279176 0x1de44ef8f59077e 0x2132613cc271fae)) (q (w 0x213a613cc27215e 0x35de6bb880f1d3a 0x246274ec0cf1d01 0x24e27acc91b1dee) (w 0x246a7ebce811dee 0x6445104fbf9f7e 0x24e40c888eca17b 0x43060c888e6a17f))))) (q (q (q (q (w 0x1c6a3dec12f0f79 0xa8c15c871b8136 0x25dc185820304ce 0x1be43668cab06a2) (w 0xc947c687d10e76 0x248448c88e5025e 0x2a92861c84b123a 0x213c1928bb113d2)) (q (w 0x24ec49489391bbe 0x1dc460450c591d2 0x430442650c78192 0x432685f8852a183) (w 0x1dc2e78b0100f9 0x1dbc03587990fda 0x377c42785e91762 0x2c0649d89291272))) (q (q (w 0x17225e4cbc91549 0x1cc439989df140e 0xb9c7ce8a7916e6 0xc94492880b199a) (w 0x239426784d1099a 0x246c48f89271232 0x277c31545c98a0a 0x1f413c87e294f3)) (q (w 0x20944228cfd00d6 0xd4a67ec2571956 0x33f441c88f50646 0x18ac3b9873b0d9a) (w 0x1faa67ec2571d2e 0x1bf4035807d04f2 0x213449a88e71cf6 0x9e43f850cb84ae)))) (q (q (q (w 0x23b437e806b00fa 0x3a5c67e885312a2 0x1c9466682572196 0x1bf6282856b099a) (w 0x20aa67ec9db16e5 0x1334666880b032a 0x432e48d88e509a2 0x277c3e38aa52011)) (q (w 0x433e6668dfca19b 0x43461df8e971d89 0x434442681831059 0x5fc42250d39486) (w 0x434a86ac825100e 0x60c41850d3844a 0x1f486a90d310a6 0x1c94666819304f2))) (q (q (w 0x14142b584d1099a 0x434e112807c8ad7 0x4bc3928ec504f2 0x213c4d783fd064a) (w 0x24a449c88e91bbe 0x14142b5853b1282 0x1fea2b5d0cb091a 0xcac76250d78312)) (q (w 0x436e1df90d9824a 0x239a86ecb691ff1 0x68c4084d199a32 0x108c2b250df91da) (w 0x1102870c39f11de 0x220c4a2847b0be2 0x2a944d986a10406 0x438e19282ab16e6))))))) (q (q (q (q (q (q (w 0x23bc55285e9060d 0xefc27690e121c6 0x277c3c1873b0c56 0x1dec503877914b2) (w 0xc9441450e18abe 0x31743e750e391ce 0x24bc871842318bb 0x249c7df90c2a1cb)) (q (w 0x2ec482e8844a187 0x1de44ef83bf21c2 0x2742c550e78abe 0x25dc85a8325061a) (w 0x214c43f88ed025e 0x1b344ef8a0721ce 0x1de43bd873b0df2 0x2a922c5c55f0f06))) (q (q (w 0x64442a842318ba 0x108c31b4c5d864a 0xefc62e88ef108a 0x154c872858b2192) (w 0xd741098e788b17 0x281c7c6831d06b6 0x280231bc55f0ef6 0x31342b24c5d96d2)) (q (w 0x2da485850e7863a 0x95c5e088b6a1d3 0x294c7ac8623019e 0x1df454d84e71016) (w 0x157c0b081ad0352 0x14fc25d85050c6e 0x12342a9853b06fa 0x18de4908927173a)))) (q (q (q (w 0x39e401c827b011d 0x63c0c587e91016 0xff4425863702fa 0x12342a9853b080a) (w 0x24bc78b88548c6f 0xefc183862a9eb3 0x42ba183ca5913be 0x2f2455650af835a)) (q (w 0x43ae33788ae9793 0x208c84a89e917cd 0x238a876c8df11ae 0x19bc43150ef8312) (w 0x25ec56e8bd0a1e3 0x43d62a48ad2a1e7 0x160420188890a85 0x3a1c35b50f79866))) (q (q (w 0x3f6c11290d09d0f 0x43647a150f9864a 0x436687483bf044a 0x25c675980cf12e1) (w 0x3b9a69ecd3d00f9 0x1ac3f150fb8a92 0x43fe4fe8bfea1fb 0x44061be837f0a75)) (q (w 0x1d4c2e88bf109d9 0x277c39183bf044a 0x9f46c2475394b2 0x2fc669f8e8684fb) (w 0x3a1e48d8c171249 0x277c83589ab1761 0x32ac39887331b92 0x2f442db8ff49357))))) (q (q (q (q (w 0x2dd685c8b75165e 0x2f6c835873316e5 0x43d45ba4bdb9236 0x1f1c53c894e96eb) (w 0x179c3508a23182e 0x2f6c12b8da9025e 0x2cbc5e889ab1426 0x1ca24d5c3250a0a)) (q (w 0xa24097830b0d96 0x124c5f1864d1426 0x10741fe853b0912 0x1b2e19285051356) (w 0x26ae427905d10b1 0xc944d580771d0d 0x2f6e793807c9357 0x36a62828bd11356))) (q (q (w 0x1f4743c27919e1 0xff429d8be31356 0x1b2c87a85051b52 0x42d2365cb7521ea) (w 0x1b2a4d5c12f2056 0x1f4c49946cb8c12 0xc943658929182e 0xaba365d0f50a0a)) (q (w 0x18c42f3869b0cf2 0x107c210860d04f2 0x15842af807d083a 0x277c3bc87c700ee) (w 0x2114476812f0c56 0x239c47288e111d2 0x18d428286cb11d6 0x2cba365cb7521ea)))) (q (q (q (w 0x2f8c50948eb9b92 0x28b447583fd0a76 0x1ada475d0f504f2 0x213c7d888eb008a) (w 0x23ae87a86cb16ea 0x19341fe84890a75 0xa2432885e70c62 0xc2c34f86a104f2)) (q (w 0x89436687c700fa 0x18ac762877313be 0x141485f812f077e 0x1b2c7df8b7511d6) (w 0x18c6304832521ea 0x2882475c5b314c5 0x3d1413c88eb145a 0x298c3068f4494c7))) (q (q (w 0x24a2318cb750c62 0x1b2c3188a63a182 0x100c8344631a1ea 0x43fa365cc330b02) (w 0x2dd639887330e46 0x26ee18589bb16e5 0x1f6a6d4c27f2015 0x1b2c31847db87fa)) (q (w 0x431c3154631a1ea 0x4bc49c8a231d02 0x4bc4f190b4a057 0x41762be8b9e93c7) (w 0x40be5e88be3205d 0x41a630485931fe9 0x34f614082771a79 0x18c487a902f20d1)))))) (q (q (q (q (q (w 0x3d7a318d0f50d96 0x3d7e20283fd0502 0x9e48178a2d1ff1 0x1fe403b807d0c1a) (w 0x1b2c493885b00d6 0x3e32306c63121ea 0x18aa318c8e5064a 0x42cc25750bfa19a)) (q (w 0x30745f0845b07e2 0xc9485883bf0bd2 0x15242828a212012 0x307422d8286a167) (w 0x214c2978533064a 0x212c6648855108a 0x431e2a4860d0a0a 0x116c32684930cd5))) (q (q (w 0x277c18590b50512 0xc943e887c70d9a 0x4bc28288e50c62 0x43e687c8edea1ff) (w 0x428a881c5490a0a 0x116c4f1821f00ee 0x440c2978533050e 0x278e2a48505064a)) (q (w 0x72c03e81fd1dd9 0x2a4c34d83290afa 0x1e643e38c1d0b96 0xa1c3b789df08b6) (w 0x14cc1df85e90c56 0x23bc47988ed0a5e 0x43fc85989e31bfa 0x183428290c7025e)))) (q (q (q (w 0x7d416649e38a92 0xa2403e82d30192 0x29740c18b1b1666 0xc1473d882d0616) (w 0xb9c5b942cd864a 0x12dc06f880d0312 0x21341668ccd071a 0x1cec37c86cd1fd2)) (q (w 0x239c87189330fa2 0x183428289e3125e 0x18d486142cd8a92 0x29761c28d7c93c7) (w 0x116c3e384af145e 0x428e2118c1d154a 0x42ce51190092162 0x284c85890cd1e2d))) (q (q (w 0x17a42118b949e2f 0x431e429885510b2 0x64460b877b19dd 0x43142c590c720d6) (w 0x141431a832513c6 0x17a45ca858a99df 0x23bc47988ed0846 0x141467788e511d2)) (q (w 0x19f40bb4b958c6a 0x24b487287cd14a6 0x246449790e31266 0x14141668b951252) (w 0x313455642cd8c1a 0x2c843b7831d14a6 0x15e422d841d09da 0x14bc29981b1050e))))) (q (q (q (q (w 0x28041df8be107e2 0x2da487490090bd2 0xb3430685050a92 0x6847de807c9643) (w 0x313648d8a01172b 0x81c341888b1725 0x157430f8aad074e 0xc1c3bc87a50f8e)) (q (w 0xc9c19484230bd2 0x42cc51190092162 0x3394556461f96d2 0xc1c3bc87a50ac2) (w 0x3c5c21185e9063a 0x339651190092162 0x1572677cb951275 0x277c4e78bb1218e))) (q (q (w 0x5e27dec7c70f9e 0x3ef434d86770cf2 0x33bc2f48b010846 0x5e662683bf19ca) (w 0x2ab4103839d1725 0x294c193832902ee 0x1ef47de876f154a 0x222c4aa84231762)) (q (w 0xefc0bc893f10b2 0x2e5449c4179989a 0x187c35a8ce502f2 0x18342828b21189a) (w 0x2da47f44179859a 0x3fa230fc549073b 0x5e430f8929172a 0x15e20bcc60d059a)))) (q (q (q (w 0x80c38d42cd8892 0x1c6e5b98cab12ee 0x2c8a590c7bb02f1 0x246c425880b0316) (w 0x5e459086ca972b 0x2c863dd86ca82f3 0x14bc29985f90d1d 0x248481c891e8bf3)) (q (w 0xa9411e871a989b 0x54c840830d0572 0x1b343348b1b02a2 0x1f440c186f90dda) (w 0xc1448e86311056 0x43e41928e971992 0x3a5c867832516ea 0x18d42828d9121ee))) (q (q (w 0x28c2318c5490c1a 0x190434b85a10c2e 0x333414385b9071a 0x3396299871b8bf2) (w 0x5e42a486310a5e 0x33be1d38b928c63 0x42ac18680a30615 0x36743c1877b0d9a)) (q (w 0x1d8a051cd9d1392 0x13b42b08fbd8842 0x1cc439c89df139e 0xaac1018440a073) (w 0x11fc81c8b731956 0x17bc2f883bf21c2 0x3ef2220c6a10d3e 0x13b42b08477083e)))))))) (q (q (q (q (q (q (q (w 0x1f1c3e789df139e 0x11061df90e10882 0x15740bb820719dd 0x108c3bc87a5155a) (w 0x23b447485e9060e 0xca443488e511de 0xc2a194c325064e 0x25dc22086cd0136)) (q (w 0x41ac0c887730de2 0x251442a8f59025e 0x110647786351106 0x2dd4051447fa146) (w 0x23b4429812f0322 0x28e31a887f129a 0x172c0bb8385175d 0x28bc52c8a531afa))) (q (q (w 0x17a421187c70f9a 0x11042f7c3bf154a 0x430c051847f0d6a 0x18c43658329218a) (w 0x19d430686350a0a 0x2bc3e140a382f2 0x17a47e7862a8653 0x11fe1798e188883)) (q (w 0x17c655289e90c55 0xe3472486411461 0x1dc62646318b72 0x15242828dd900fa) (w 0x183487b8cc91d2e 0xa1c31885788f87 0x14cc0d88ccd0bf2 0x15246ec87c30a5e)))) (q (q (q (w 0x3c42318c1790146 0x163c32447c393ca 0x33c1f448698d1e 0x27a60678fd687d3) (w 0x2dd65ec8e211f0d 0x21525d7ceb5060a 0x18ac3f84c4d9b26 0x1a6c626812f00d6)) (q (w 0x1de43bd89df140e 0x6b45808a9b0ac2 0x110474c4cc982fa 0x39e46b1812f1cde) (w 0x18c43658baf0ca2 0x28c30685051d6a 0x2b3c76d40a382f2 0x24845ce87e91536))) (q (q (w 0x98c76f44419236 0x12ba318c17d1956 0x12242498acf90d2 0x1cec3184baf8a92) (w 0x43dc6c390e30fa2 0x3394473892f0a0a 0x5e43068549175e 0x43046ce46318146)) (q (w 0x1b2c87187cf139e 0x246428286311252 0x18c6051860d125e 0x402a3e7cfdd00f9) (w 0x28c0bc86311d6a 0xd440be8d868147 0x231c7fc82b5175e 0x4154185807d1482))))) (q (q (q (q (w 0x3b1439d86cd043e 0x254485383bf0ee6 0x141487b8dcd1486 0x28c4938935060a) (w 0x216c0c490b682f3 0x18c606480df1032 0x1a5c51886171909 0x3fe42fc85b90c82)) (q (w 0xe3422d84b70c62 0x14bc2998ccd050e 0x28c49a850502f2 0x6445b08bb082f3) (w 0x25441df885b0bf3 0x18c64a086cb0846 0x24d4493850502f2 0x1834051895711ea))) (q (q (w 0x28c61df85f882f3 0x14140bc85490c61 0x255c47a8935124e 0x3b7a0bcc60d0146) (w 0x249c42d863180ee 0x6e47f14c858146 0x33be6a2889099cb 0x1ac0c587f91032)) (q (w 0x429c4ef87791b3a 0x216c09786cb124e 0x5e464285491282 0x1834051893512ae) (w 0x432c2e440a38a0a 0x18242b586fc82f3 0x37f22b5c55302f2 0x5e4282856b21f2)))) (q (q (q (w 0x5e6051855321ee 0x1ccc5038ad321c5 0x20b417381951636 0x5e4499880d11ce) (w 0x1344267850521ee 0x5e60518e1f0146 0x1f22b5c18321ad 0x31741ce8dd921b2)) (q (w 0x28c267850521ee 0x5e60518e1f02f2 0x1b2c2828ad313c5 0x162c86245c982f2) (w 0x14142e48ad30b17 0x5e436584bb0c6a 0x347c49d45c98146 0x3efc8358b4e8c1b))) (q (q (w 0xb4c5fd46fd9096 0x246437e88e493c7 0x315c42946fd9236 0x315e5b48a22969f) (w 0x2a4a642c26f1b09 0x37645e8807d0c1a 0x1dbc3cc8c571272 0xefc282884f1762)) (q (w 0xff4494891b1272 0x172268fc48d0a76 0x41a42e44c5d98ba 0x108c1838b9a9b27) (w 0x40248588f170bd2 0x347c5b48c5d1b26 0x28c25d81790b92 0x17245b48fe90a0a)))))) (q (q (q (q (q (w 0x31762f48a929737 0x22dc5e08d3d0c6d 0x3c440bd831d019e 0x1e0c3bd86f90d9a) (w 0x212c0c5812f0abe 0x18de25d85051016 0x23025e0cf5f17e1 0x253442a894507d2)) (q (w 0x31747ed43e99026 0x108c2ae877914b2 0x18d46ec807d07d2 0xfa40d08ede87d3) (w 0x12ec28286371782 0x347c246853b0a7e 0x42bc87343e989ae 0x2f4449788290846))) (q (q (w 0x62c2af877b140e 0x2464406892d109a 0x347c5cd84d707d2 0xff429f84bb0a0a) (w 0x28c24681790a76 0x108c49743e98b92 0x5e436545c99232 0x28ec710417987d2)) (q (w 0x18d428286fd0b16 0x139c02284a10976 0x126c5db85672202 0xfa6051848d02f2) (w 0x38845cdc2f51ce9 0x1b2c1f44bc18352 0x139c5db80451782 0x159c880849b0a7e)))) (q (q (q (w 0xfa6051848d02f2 0x162e31a858b0df9 0x18de48d86371231 0x253237ec6b51601) (w 0xefc5924b019eb2 0x20444f488be97e3 0x15f45808bf110a6 0x1de432489df14b2)) (q (w 0x33246fd8a9b0ca2 0x3a724f4c17d035a 0x253442a88c10316 0xc1c2f74c5d9026) (w 0xd6a183c853189a 0x3c44315831d1ba6 0x1b344ef8307025e 0x15743c187790ef6))) (q (q (w 0x1ad44f48c5d0846 0x194c37443078dfa 0xd2437e830705da 0xd7418e882885db) (w 0x1dec8578257140e 0x62c211855f0aca 0x24a4496884d125e 0x128c1768505101a)) (q (w 0x2f442c586370a7e 0x141425d849b12d2 0x5e42b383e909ae 0x5e42b386cb0146) (w 0x43dc85341798146 0x6541a8873113be 0x20e42828a4305ce 0x437447a42ed9b9a))))) (q (q (q (q (w 0x387c4ae881905da 0x28c2a484cf09a2 0x2cf45d842ed82f2 0xefc42d83078322) (w 0x250449a892712a2 0x12ec28286cb11ea 0xfa617681790146 0x126c0228bc1176d)) (q (w 0x440429f84e721ba 0x28c24682ed02f2 0x62c59e43e987d2 0xefc282885b1762) (w 0x12ec493893512a2 0xfa436584d71032 0x28c0bc82ed1282 0x5e64db8ede8147))) (q (q (w 0xbb648c90b71095 0x3fa48588e811425 0x1cec1918eb087d3 0x1dcc40d884510aa) (w 0x3f7474b84ef216e 0x3241768dd900fa 0xa1c1c6845b096e 0x5f416681928b17)) (q (w 0xfa4176458b8b16 0x116c25b80c901be 0x2d7a1f4c287071a 0x6343f446378892) (w 0x5e4365c8e51096 0x5f42bc89b901be 0x2b4c2c5863707d2 0x27c429685310a0a)))) (q (q (q (w 0x26b20bcc0a30a6a 0x3bec85843e9871e 0x162e4ef8fe907e2 0x288c510819d07e1) (w 0x1bf686f89388dd3 0xfc48588ea31445 0xc8c76249ada012 0x20bc6ef8225024a)) (q (w 0x40dc6ba49b79272 0x209475188ee9373 0xdd43bc49e991da 0x42c451183bf1b3a) (w 0x19bc40b4b3da012 0x32641918a6e96bf 0x29be1f88a210b16 0x35c4d5868100f1))) (q (q (w 0x21cc259804308b6 0x202c64888a101be 0xc8c6618a010cde 0x20ac4258fbf1242) (w 0x23dc43888e5124a 0x1e631a891b123a 0x20bc42783232055 0x414440840d791d2)) (q (w 0x277c3158831129e 0xd424d5cb230ef2 0x20cc4aa83230d02 0x277c39d87791b3a) (w 0x116c2778b3f0ee6 0x27a44d580df0966 0x2f0674b89ad01ae 0x23a44178183109d))))))) (q (q (q (q (q (q (w 0x2f0403c4c5d9ca6 0x30247f4407998ba 0x36744ec89cf0192 0x24bc1918e7b0846) (w 0x239c4168929109a 0x2b4c62e80791232 0x193a03cc1790a0a 0x2f062598d0d015e)) (q (w 0x213c6318c2d1d01 0x3326282891b1272 0x14141768c2d18c5 0x2d3e85a8b4e85db) (w 0x367406f8d2f2135 0x2d3c4ef87791646 0x116c66482ed167a 0x28c29c8537050e))) (q (q (w 0x299440742ed8a0a 0x213c6318189071a 0x284a59eca2311d2 0xe3425b80df217a) (w 0xbb459e8fb118c6 0x2b4c03c81790146 0xbb61318f2e80f3 0x1cec529847504ae)) (q (w 0x36743c1877d1fd2 0x24a449790c10846 0x1e448c893311ce 0x1e6282817915a6) (w 0x406a06bc0d71235 0x202c02280df1ce2 0x20ac50083231986 0x5e62a488e5124a)))) (q (q (q (w 0x1dc43fe80df1811 0x284c191862b1986 0x206c422885910a6 0x1ed41a94b3d9d2e) (w 0xc8c398804521a2 0x2884858858b14de 0x1123dac6b507e2 0xc8c66188111e4e)) (q (w 0x1ad4418894f0fe2 0x12f41294a6f8a92 0x1f4689873b03ea 0x18ac03b80c90ee6) (w 0x1ac35a8a6f1d02 0x194c5ed44bd9d2e 0x1ac3da84bd0fc6 0x141406b8179167a))) (q (q (w 0xd420bcc5490d6a 0xb44169864320ae 0x39c40fa8d131dda 0x330c405804501be) (w 0x24944158a010646 0x12f674b854911ca 0x11406f8e711f69 0x26ac4f447b58a92)) (q (w 0x35c25e89ad0f6a 0x3a5c2a4850502f2 0x5e613c844a81af 0x116c3c189ed0969) (w 0x112e0978b3f0abe 0x1143da85b5147d 0x318c1c6844b2026 0x141448d884b1402))))) (q (q (q (q (w 0x191c2d444bd8a92 0xe3425a81f505a2 0x3a0403b80c900fa 0x288c49c884f18c6) (w 0x13146fc49ab8a0a 0x11411287fd0ba2 0x320451f857d00fa 0x318c1df838d0b6a)) (q (w 0x141442c88531426 0x29fc54c49e98a92 0x10743cc8c631902 0xefc31585f90ede) (w 0x4bc2828a212162 0x29be51f8f3c93db 0x27a44f6838d0b6a 0x27a635a85491356))) (q (q (w 0x334423a8ed918e5 0x1ff439d8a2f14a6 0x1ed43c187790efa 0x284c1df84231b3a) (w 0x214441d885310aa 0x28c223ac84510b2 0x402451090b10846 0x21fc4a183bc93db)) (q (w 0x2ec403a8477013a 0x277c4ec90b50c56 0x2c8c4ba87790846 0x4bc22589ed0f6a) (w 0xe641c689e908ea 0x12f44d5850518c6 0x28c06b86b50a92 0x36c08643bd80f2)))) (q (q (q (w 0x5e4022444b8182 0x318c0c4880f0f6a 0x26bc51188e9109e 0x284a23ac54918ba) (w 0x1140bc87b513da 0x11d47d88c630a92 0xef47df89af18ba 0x1e42a480a30a0a)) (q (w 0x7d46d4825282f3 0x152402286b50f6a 0x330c3f5880d1fd2 0x24cc416832300d6) (w 0xef642685491252 0x35d423ac2571e5d 0x24bc80f842317e6 0x29bc2d585b50f6a))) (q (q (w 0xef46318fe9071a 0x239c494884d2182 0x15240bc89191266 0x1e6051850500f2) (w 0x181c6494179971e 0x2d4c29e44bd8bee 0x16d661985810806 0x84474746078146)) (q (w 0x16041c68b070ab6 0x1ad42a4860718c6 0x21fe03c80a302f2 0x21523eec37d0fb9) (w 0x2ee24a1c84b0846 0x154c303497581c6 0x156c386864a9357 0x16041c686a3160e)))))) (q (q (q (w 0x1ad429b83831866 0x21fc0bc89ab0a72 0x3e1a03cc0a300f2 0x16e44f841798d46) (w 0x349a29bc65d0d1e 0x2b3c386c4890682 0x28c03c85370cba 0x16e4631487f860a)) (q (w 0x1974347887f13d3 0x271a43fc0a300f2 0x12d24f6c4a90652 0x15247c3858f0e1a) (w 0x29fe43484b49463 0x1c144f6865d0e1a 0x353a386c549060a 0x1c3254cc9a50d92))) (q (q (w 0x1e432e868f13d2 0x16d203cc87f0146 0x18c4509470d8a92 0x60400b487f9402) (w 0x2cf65b4887e93d3 0x9c68b4bb980f2 0x16041c68b07096e 0x6e41664bdb8c1e)) (w 0x2bc79d84b4859b 0x14f444486d3053a 0x152435a82770fb6 0x185b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,14794586003383372562438),(4,1376391),(7,1376395),(9,1376403),(11,657604719695413264),(14,91284746309640615218200616),(21,16309379102),(27,65289410570967669760229511),(34,123160269013145),(36,827043686533867342118183862342),(49,544755278406032920444406988938),(60,601705660287981828782471774267),(62,1425454),(79,155186539079191546771280519075977541050402),(81,76171292748756839090896955),(82,127242468005662085500534803),(83,65289816507427531120648328),(84,113262181335098),(85,136351657082959),(91,9003105606938687652022),(94,136351656304687),(95,940939013525403965817992208413),(107,2765623197962886823022710493098131315919118368),(108,1094477526070403222),(118,136904366088361),(132,75264524673617571024928937),(140,123615100178952994481725446),(141,309519165923789313519502458912),(142,1135043460438958263),(147,117570471193471488694116358),(149,117570471175457090184601610),(154,1683603422718953213516427619811334),(164,119859250954395),(165,1013426478418354370),(171,1094498417932353582),(175,7674696811760307019912),(187,111225787599529900205940815),(188,76473524275722489475580086),(201,85772108693537),(205,864776900026572833),(208,106115153797167),(210,702640713217089569),(228,2028404386284037923462673126735878),(229,4612231018310374096936),(230,873790146729820294),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(235,299613830707999702000601530415),(237,20771479611373918284407259527203119136),(238,14905419600110310195234),(239,873791246241448070),(240,1597608),(242,111234162421339913628229664),(243,8965959893570219638923),(244,1071953480082858119),(249,100617260753031),(253,819750800968704134),(256,1621361843598065703),(263,794833976715789493584905240608),(276,10994520702001000833034),(281,102266259726474),(282,128654538793098),(283,128655344099466),(301,106115154436265),(302,117269494144196338226946082),(318,1121528811319795872),(321,8670960626972128403595),(322,72543223887199210361200780),(323,8191327262808880021698),(327,11585073225236054728730),(329,11289920813158069854226),(334,102266796662930),(335,136353267761326),(336,133053390676114),(341,114859759342597481028821024),(343,517249969341432039186687935647780430217282),(344,128150416794022560659816468),(349,37782879758955350617096239),(358,8302034751047320739985),(366,9150449851754151936057),(374,824255496415879217),(383,1116998273120755879),(387,240188176272918688670088126495),(404,102266997989527),(407,67132504457827065467285634022837059613),(419,9298023807094353002650),(421,9335174031209609765058),(442,8377184876971746254182651282448458),(451,179225227747334),(453,1071980420332642505),(462,1117014768009879642),(463,309514329630174497402702397472),(464,7674566196924947456136),(465,13578425000094364835885),(472,623997044361407779714067169424),(478,5030589768855348512270459773395003),(480,130855911104678),(481,15571108047),(482,7343049349592778218679346689310730),(483,1121502420624613406),(494,1053962173398221003),(495,124259780731049),(496,1053955576194228362),(497,1053962173263995018),(498,1053962173398212746),(500,999911280952418439),(504,136351656935452),(508,1071985919098724522),(520,596759038213129608598327443650),(521,114363102478534),(522,136349643333656),(536,1085484072456282306),(539,9335137998014409965762),(541,1085498367181308111),(544,2776769487173769353358490985398902126799339552),(546,1085484072456175761),(547,1089993170245787849),(549,7969714102104837218440),(553,8191345281055344517259),(554,1080987069898670224),(555,1008923428546789520),(556,594283158208390868036558078096),(560,1522279351851835410),(563,999917878827466899),(569,1089990970819895442),(570,12281323566),(575,136901480038553),(576,136905372663992),(578,2535548817783202240660741470543901),(590,133606435135689),(606,1139543212648112304),(620,819738705199775883),(621,8302034753245873905809),(622,1121515617918664857),(626,1089974476467519658),(639,8191327260059026669702),(640,626472924366164548418442690754),(641,1116971880478793759),(652,2515266406971510306941989988876316),(667,76473745663672421998854338),(671,1135030266232520860),(672,34156139337730741036646417),(682,869298093920854161),(683,139104932995102),(684,1085496717980950733),(685,133606435258566),(690,2535581007247682056356713288040480),(692,995415927595483293),(693,702645109115854879),(697,37783211921949166198521888),(703,23757471843),(705,16242262243),(706,80273610948675),(708,307042076882487431396084695084),(709,8377249255297829481319409094615099),(712,936828446482432033),(713,9298244511517399064745),(714,1117005966950203423),(715,1121530462130987175),(719,7140032177226632345236223594078240),(726,4612122915974116999197),(727,13577348635934797078569),(728,1621361843598065704),(730,5132051339615622351192119685169308),(735,129207314809039),(737,136905573867689),(740,8855419053355559501905),(748,1630397080600928354),(749,131406874632330),(751,8781713157805590397102),(752,129758144315562),(753,1139547611231772854),(758,1094498968963309715),(759,4827523004835021350212966113992764),(760,309519165923766794971609792538),(761,8302034738949739716753),(762,13429788193594314162220),(764,240188176272882659873069162527),(769,76171219038350535755956428),(771,4929207433213820382946179541073979),(774,8855491120847081283680),(782,999917876814225491),(783,1117016417277321306),(787,981843547941068830),(788,136905507037385),(789,12765628834750780792858),(792,14898815007),(795,8302034751047320412305),(796,136905573990601),(799,10551785325185745502233),(809,1004403328727646255),(810,136904097472662),(811,1004381887781003295),(812,1121515066686119990),(813,15053083660431359901748),(818,9335169527061636006076),(819,127555094233223),(820,86446239585456102966550550),(825,213863065600054),(833,7708187196958688130282974519984208),(834,1020099166546597742856454406176),(835,1121529912979316941),(837,12802603372845937917984),(838,4929219810498224067997858599846038),(850,139104932995265),(854,1139544861982597307),(857,76473561182725834091962556),(860,14351864145614343323654),(861,37783101309053563100954672),(862,14499438098204019736582),(863,1445706064028385354),(864,14315123789751604543522),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,3023169),(869,927847086018904097),(870,3547451),(871,9335151511563212128460),(872,3350793),(873,139104530112690),(874,1067475172176052429),(875,309519165923712737481087778833),(876,8191340768109532520587),(877,14462490561363849658374),(878,614085362026738720612035936390),(880,3449113),(881,3514649),(882,3547417),(883,71032730835103358228185226),(884,9150593972441799950369),(885,1139516821147672736),(886,3547421),(887,3023135),(891,3514655),(892,3547423),(893,14647165183078376472610),(894,8634085138375918829601),(895,14499591248083033849922),(896,215512333041718),(897,224308426063926),(898,1139547611231617208),(899,50180385215554181418736295569766285346),(901,3350823),(902,5132051339615585457703972266066076),(903,163425616307353245215308726278),(904,3350827),(905,3383599),(906,68612701957576669935296554),(907,3481903),(908,3547439),(909,41377150551479315115887524218148503709),(911,3187043),(912,3547447),(913,3383611),(914,72846562277375322143342768),(917,67707446826276246600286255),(918,3350845),(919,80273610948709),(925,3547457),(926,3187015),(927,2028448957264014187361744988487686),(928,3219811),(929,14647165200672710262850),(930,3219787),(931,14942313105852063088706),(932,15052993570294320398402),(933,3318087),(935,1094478076094898330),(937,8377236837509392865375709563412527),(938,129204361674891),(940,98832748210268439733944326),(942,3481935),(943,12359881541468409315402),(945,34458075586179676921987090),(947,80273610948638),(949,911194295558210286089262456862),(950,2842911),(952,3514715),(954,1022439175298015382),(955,1089951383434608754),(959,3023201),(960,1080944184179867760),(962,702641815480746012),(963,1116972981198831736),(966,136353267253295),(970,2974017),(971,3416427),(972,3481963),(977,1053922586415644778),(979,8781650092566124880007),(980,16712016011),(981,32644945066126123295170586),(982,1058467972183089291),(984,14899871951),(985,297140974714950986839901093940),(986,1117024663949992089),(987,1139516821147689113),(988,8302034751047790600395),(989,1925345),(990,264946977058590268120166260767),(991,70730536269173252066197638),(992,11585118278274758623261),(993,1032515439619671655611281924127),(994,1466536),(996,122059751022727),(997,11806208973589243494429),(999,119858445107279),(1001,616566981956874076480680189984),(1005,1085498366912733360),(1006,1008927827197239452),(1023,684627416971264024),(1038,122059884773511),(1039,123616834470152191827386402),(1044,940906974040123966614305194044),(1054,8633923006042299809963),(1055,981896331680506002),(1070,309519165923789306921090285597),(1071,14899863633),(1073,819735405792378934),(1075,837749804301860922),(1076,9187577560621595115719),(1077,864771402066083904),(1078,65893393987040003142942866),(1079,8633918497494601515146),(1081,927821796849270862),(1083,38884340952088995459987131235519914016),(1085,1008886590141939808),(1086,1053958323832209555),(1087,136354341699766),(1088,34156139261156903793066016),(1090,1094477526137757862),(1092,133605831188693),(1094,133605831123122),(1096,16912810108),(1098,121510599155912),(1101,15975290227836303171606),(1104,1094496769738727571),(1105,136905506963669),(1106,8966117539350199099539),(1107,8892402627796627038377),(1110,1139547611231748280),(1141,9298280541963954241712),(1153,1818831),(1185,1080977166776803358),(1199,133605361385670),(1200,13429788191944845393964),(1201,1080969473349263407),(1202,12322934001327489499206),(1203,9298253519816232632522),(1204,121510599205058),(1205,1071978770998051017),(1206,3383583),(1207,2629919),(1208,19647258425742143007178777),(1209,121510196502728),(1210,999917878022430855),(1211,10551947470165694996502),(1212,708176663915671775896394014742),(1213,1121529914053107925),(1214,8264979067335235330075),(1215,8892402627796627103889),(1216,119310703411353),(1217,12986944725439260139551),(1218,2892063),(1219,1080943081916342302),(1220,594245071879327059109264850984),(1221,34155991763778153507848224),(1222,1058466873409683663),(1223,100617260548153),(1224,9150666055327558467782),(1225,119311240405195),(1226,8781650097514263208134),(1227,8781650092016235274438),(1228,1071985916481232945),(1229,954878033860771985),(1230,7822351843989569159307),(1231,129205167055014),(1232,103366643630123),(1233,1071978770998018129),(1234,11806425149669892284448),(1235,14899036190),(1236,8855139778499468304443),(1237,4929207432307015283720970253901883),(1238,41210936227060913407693608500800741408),(1239,123158188392481),(1240,8965991420966902775942),(1241,14020088509750865256508),(1242,16643940382),(1243,318541518243955751490058822461470022262831),(1244,36574175444396339576037408),(1245,309504657079788838461712367642),(1246,309514328670813196232205615135),(1247,122059885043847),(1248,8302021228151058964634),(1249,127558516924591),(1250,136904768422041),(1251,1139547611231568050),(1252,3121505),(1253,1715924790516776992),(1254,34156139369260888915304480),(1255,3514721),(1256,2892097),(1257,1445708812874547232),(1258,1085473625417785504),(1259,138554573168861),(1260,29319845686869884500394006),(1261,3121473),(1262,707150362641645626),(1263,3383643),(1264,2892123),(1265,11806749426435853090841),(1266,3416379),(1267,2580767),(1268,44131105699797611298676765),(1269,1134987379708313724),(1270,76473745663671320138162327),(1271,13960339658),(1272,1139534415615557826),(1273,15973810371),(1274,101167352062102),(1275,10552217703737335218207),(1276,107214867234971),(1277,122060556427459),(1278,1414228693312036890),(1279,623997044324437722125168877713),(1280,136353267761230),(1281,100617260753046),(1282,1139532216458084546),(1283,3416445),(1284,29319698112943136233275424),(1285,8265118726203019632697),(1286,14315123807345938333762),(1287,133606502392010),(1288,16643448862),(1289,16644489246),(1290,103366643826827),(1291,999919528296505491),(1292,614085967522666196054358179974),(1293,1071980970021150855),(1294,14899765398),(1295,136355683762240),(1296,136352328237120),(1297,136354475720800),(1298,1085473625686343855),(1299,139104933011624),(1300,133606502391978),(1301,1843407),(1302,130854166069423),(1303,3383631),(1304,23112715662002302066173032942267600004992778600598),(1305,3416411),(1306,1704143),(1307,1139547611231748312),(1308,15772074014),(1309,132504440135849),(1310,990912328639307915),(1311,127556637876399),(1312,12282355882),(1313,1134992872366907451),(1314,8966117539901095518355),(1315,15973507238),(1316,783706608773414958),(1317,122060086124691),(1318,1071962826468614313),(1319,1085498366644265136),(1320,594283158208390865837534789776),(1321,3481969),(1322,1135030266030686301),(1323,1117025764602822863),(1324,3383659),(1325,11585037196439035699226),(1326,12323321316393806856271),(1327,130853629116465),(1328,6494024117452704669832),(1329,1008926176184057889),(1330,999917877821104281),(1331,842273746773524627),(1332,1071984268556034183),(1333,3121515),(1334,65289669010057027776749704),(1335,1044943977482674207),(1336,19647258443769736931311642),(1337,9298276039460818215095),(1338,2028404384168011861222355525255174),(1339,874047934499386903120658685984),(1340,15237492540627860709402),(1341,1445688469694529562),(1342,9150639005139001606187),(1343,9187577560621595115670),(1344,6863008486290155315225),(1345,11585257889863274291250),(1346,133605361385607),(1347,8781708647057862475915),(1348,1071985919098314891),(1349,129207314800838),(1350,123154966773807),(1351,8966117539901095764115),(1352,1071985916481233065),(1353,109411771653779054783848495),(1354,7121204408759574691976),(1355,1071952929924366481),(1356,34231515393912578560979619022712987680),(1357,1080977169931051089),(1358,122060489121946),(1359,1085491220020134095),(1360,1139544860908855483),(1361,1080969476101775534),(1362,14020088508102268911676),(1363,136905573990505),(1364,123708951306390),(1365,133605361270938),(1366,13577366650333239574576),(1367,1695946),(1368,1013431426891849922),(1369,7084252354570109820987),(1370,122059884912775),(1371,999920627405652118),(1372,999920627405693078),(1373,927825089276403736),(1374,1103501219409232066),(1375,123709622419650),(1376,115462613680263),(1377,1121520016837673154),(1378,57491443542417847953778846112267059206),(1379,1794255),(1380,9298280542513307254996),(1381,1013431426891710658),(1382,8781650092566124912779),(1383,9187577560621997818066),(1384,136903694032953),(1385,1974494),(1386,999912930287337647),(1387,136355885326525),(1388,8302034747196278227089),(1389,9150454358654328242328),(1390,1085491219483205826),(1391,1094477526070509718),(1392,1013431976446238880),(1393,1094477526070542490),(1394,1013431976714641568),(1395,139104060407869),(1396,8191345281055680061597),(1397,29319845722916825407553568),(1398,8781650092015765119115),(1399,1089990971155439762),(1400,29319698112917294823981078),(1401,1094496769940324502),(1402,15772278923),(1403,136905573990569),(1404,122059885191318),(1405,819734300642893855),(1406,819750799357165599),(1407,995408229403074696),(1408,856727051368718100774339076155),(1409,8043645193034236928064),(1410,14564360399),(1411,130857051955366),(1412,999919527894032538),(1413,14497210515),(1414,1094498968359362743),(1415,27808651491856696322809878),(1416,8302034753246612430993),(1417,1292566082363932698),(1418,1121520017173266582),(1419,70730351792736862400528588),(1420,1071978770997059659),(1421,11806479192865420607517),(1422,72543851211628798608523421),(1423,138554371817693),(1424,76171292811808883946930370),(1425,871584749913088801011032358944),(1426,13356005721448725102666),(1427,1121528814340014256),(1428,869298094524833945),(1429,1013429226861772953),(1430,104576031414278396255133725),(1431,76171219038350535756062928),(1432,13577312604388730871887),(1433,10551803340134145040406),(1434,837748700830187551),(1435,14094557334),(1436,12765709902292852490266),(1437,1139547611231781084),(1438,136354341699777),(1439,29319845736440270149648410),(1440,1099011914909311159),(1441,15772401871),(1442,132506319249577),(1443,13892804755),(1444,12987052816778052313120),(1445,12987052816778924392473),(1446,133606435012778),(1447,104580716887273118682964027),(1448,9187577545775973195927),(1449,139104530219221),(1450,1950141653927059482),(1451,869297544769020057),(1452,76171219020331188705837213),(1453,616566981956874076480680198176),(1454,4929214864178786508055403566620806),(1455,136349642842136),(1456,1562802403186180128),(1457,76171182144862937690120394),(1458,1589788262728417302),(1459,13355929156955920621615),(1460,14899749047),(1461,122060287918215),(1462,124809469690066),(1463,34156139369260889183813712),(1464,1508768004824694864),(1465,11806479192865622130720),(1466,75264635376612106047013032),(1467,7674768860558251925640),(1468,1121523865061089449),(1469,111225344855148633803726895),(1470,1135044011537268920),(1471,136904298954960),(1472,9150666055327558607046),(1473,16175161566),(1474,1067476821644869837),(1475,71637156846917826660335810),(1476,1089993170245845193),(1477,824256049930616982),(1478,11585118260681968443421),(1479,1925342),(1480,1121527164267331753),(1481,36271648728982117673140258),(1482,871584749913169895494829965390),(1483,8929296112644034846889),(1484,106114751537264),(1485,869290946692645017),(1486,8855491110951476633678),(1487,9298276039463033086162),(1488,136905574195416),(1489,136903694557337),(1490,1855536378965262368),(1491,37783211944481459865616416),(1492,94904624852840169098043423),(1493,37783211944482009621430304),(1494,1058469622188753101),(1495,9187573047126698688725),(1496,12765561280205473407007),(1497,614085967522756282893936935095),(1498,1121526614444441805),(1499,9298276039463033012434),(1500,5030639287668244391348497959895099),(1501,8191340772507713495179),(1502,73752592536779443454320793),(1503,1067469673946742978),(1504,73450582469827917707165878),(1505,76473524289237686672859340),(1506,136905573720233),(1507,133605831155925),(1508,7708226831593123118503808989888592),(1509,136905372827856),(1510,63169953139549035506647062),(1511,1949915),(1512,9298280541963685699792),(1513,14497235151),(1514,1949903),(1515,96718234826095207838384153),(1516,1121530462130938039),(1517,73450914511221243875082414),(1518,123617277192009961460531234),(1519,1013430876330533009),(1520,4612172457219889520669),(1521,1121529914053034197),(1522,11806461178467179560985),(1523,104576695564619044209549341),(1524,103366643605651),(1525,113262180384815),(1526,29319845722916825340444701),(1527,9187564040474582171816),(1528,109412398870107956041179215),(1529,34155991763780352463994912),(1530,2312442300053332916468614301057042),(1531,1013431975707648145),(1532,616559428347343398083389521968),(1533,11806353092076122865689),(1534,1071952929722081323),(1535,1032515441575152628765896966170),(1536,134156726722611),(1537,1053945679448522926),(1538,614091708813482203124375683222),(1539,1094493470600011923),(1540,1059731987518848873676346228762),(1541,37783101309053012942479389),(1542,73449401725068866288173190),(1543,1139540462862344379),(1544,1094496770007457994),(1545,1445708812874612768),(1546,4612208486017445355549),(1547,37783396411922745173442592),(1548,1139544862318362829),(1549,136903694131257),(1550,309519165923766794971811274812),(1551,75264192578196443430985902),(1552,139104931938334),(1553,71939388301819284595196098),(1554,19647258430245742634549270),(1555,185597648379645394283895707886950869037724373633949728),(1556,1139544860908806301),(1557,76473745582605978566148256),(1558,23112704508905782289926975869637017700389157724316),(1559,596759038582105025218346549442),(1560,1139516821147566234),(1561,73450951463258936370118850),(1562,1121523865061171369),(1563,138554908754137),(1564,1445724207648178236),(1565,13577366650333239771216),(1566,123709823844512),(1567,9298280542513307263160),(1568,15772426447),(1569,1117024664621359281),(1570,8377239354492949303023205873852442),(1571,34155991687204313848217632),(1572,12765709898993713274909),(1573,869298094457725081),(1574,1080992561818869790),(1575,1878069771875745884),(1576,9150679567226556186822),(1577,122060287426695),(1578,9335115471767922434203),(1579,1117015867789942880),(1580,279806791223248859707182989344),(1581,2028448958170856153064497570111506),(1582,123158188490785),(1583,12064490416065755627530),(1584,116009685147786),(1585,1139532215182966941),(1586,65289853400915678606860424),(1587,130853696299143),(1588,999917878424813703),(1589,1139544310682984601),(1590,57128644878783260614418486),(1591,846779546028187787),(1592,70427898814747242860322966),(1593,12323893258702270578760),(1594,100616656593046),(1595,1058449279075721355),(1596,14020088509751939129436),(1597,122060286877767),(1598,123708346933398),(1599,8929224050653963911366),(1600,16175087817),(1601,1558361475721682970),(1602,1121502421832769696),(1603,133606837936329),(1604,1071978770998018198),(1605,4612122915974116933661),(1606,1121530463204958401),(1607,136903761952962),(1608,122060287697031),(1610,9298280542513307295960),(1611,136903694672041),(1612,1116992773347090489),(1613,9298280542513911275736),(1614,9335174030111171870889),(1615,65288746528717261354746001),(1616,684613670324084766),(1617,1121523865061171353),(1618,1819520227202367528),(1619,8597182656225532633238),(1620,1121518367502950553),(1621,11806479192865622065184),(1622,11621863147636018077725),(1623,1058448728716075162),(1624,873792346357121158),(1625,124826203070194478018682959),(1626,309514329630138468605683433504),(1627,124806986326186),(1628,68010231737541454230691894),(1629,4827792908710909829262290019557514),(1630,130853696299051),(1631,113261911916591),(1632,100060860170287),(1633,4464548965583463874585),(1634,819750794995089439),(1635,123615100291544634567647238),(1637,122407096840658888262115334),(1638,1013431425616593053),(1639,29319808829428677921341469),(1640,11806208973589042167833),(1641,12215189558),(1642,927841582420582417),(1643,71031845175181499461410955),(1644,132502896590993),(1645,309514329630138468605683425297),(1646,133606435135701),(1647,8892402629996925550791),(1648,8781704123664878059658),(1649,1085498363825406097),(1650,9298172429179449999439),(1651,1071984269831037097),(1652,589330189051624733917589323914),(1653,1589821252104241226),(1654,29319845736440270149992480),(1655,1135013219238289532),(1656,12282364079),(1657,869287647553724561),(1658,1094478076094660755),(1659,601707171482019217629267410998),(1660,1071953480082866345),(1661,103366643761299),(1662,14056981969858187427872),(1663,106115288473654),(1664,123155772473377),(1665,114363102478471),(1666,8191327255111224582282),(1667,133605360877718),(1668,19647258443765338347929626),(1669,873796744135131270),(1670,8966135548799832473746),(1671,133605831172274),(1672,8966135553747634798738),(1673,101167352111254),(1674,8781523973630522900614),(1675,8781668101465398689926),(1676,8043645190835213647905),(1677,1089990970483851399),(1678,8781668103114666131590),(1680,15168299174),(1681,8966117539351138828492),(1682,1017927327454445702),(1683,76473561110659443088392348),(1684,1695894),(1685,128108004450454),(1686,134706416558269),(1688,1121528814340161702),(1689,8302030243599805333661),(1690,9335174031210079281335),(1691,1121530463943221474),(1692,113262181089338),(1693,9664323631),(1694,1085480772847411278),(1695,13825605679),(1696,123151745409071),(1697,8264843975289668640829),(1698,106114214731921),(1699,927843788289327131),(1700,12987070831177165439005),(1701,13825851536),(1702,7600923311624432263215),(1704,9298240007917839073450),(1705,113262583087151),(1706,8929021365024385925136),(1707,16241721458),(1708,130854837166255),(1709,7158205993745558921362),(1710,12483625018),(1711,71938244396500786684706950),(1712,130853696299176),(1713,1376286),(1714,12886278208),(1715,1135043461848514738),(1716,129205167063215),(1717,1085468127322824874),(1718,1094505567106941094),(1719,1071958427885191337),(1720,122607359090854),(1721,130854300278953),(1723,123155504037921),(1724,9150566928848098377817),(1725,9335174016363987919017),(1726,12322906976431257542726),(1727,70730351788228314701971594),(1728,1121502422705111175),(1729,133056477839526),(1730,1121502421899878560),(1731,623989790068521253647527706780),(1732,1139547611231781052),(1733,14020088509751536353357),(1734,1139547607406141609),(1735,1058448728514551943),(1736,1135028616763613340),(1738,8191327261707488919698),(1739,1013426478418247825),(1740,1135026959375114270),(1741,8191345281055142944907),(1742,12987016787981905813536),(1743,9298140900131283918875),(1744,65289410570967669760229521),(1745,1139516821147680944),(1746,1121527164266995881),(1747,136905372827824),(1749,579423948580465087757011222722),(1750,914332989407846546),(1751,12214755358),(1752,16241836062),(1753,130857051742377),(1754,76473745668184817652146370),(1755,120410617364630),(1756,102816686727315),(1757,1135044011536875689),(1758,1080981022584717456),(1759,9298212923638247186507),(1760,134156727894211),(1761,15772401839),(1762,941344690761965702),(1763,132504104607774),(1764,132506789003294),(1765,11275567132),(1767,130857521504425),(1768,623997044324505298112630669486),(1769,1121524963029229674),(1770,1121518367100444856),(1771,15973351599),(1772,1818799),(1773,1121502422637977753),(1774,896308694488260742),(1775,8265123242997524987979),(1776,8855364996965891448886),(1777,869294795520090166),(1778,100067236249654),(1779,68010268698602847044386976),(1780,8302034746649475563680),(1781,927841588460568607),(1782,12987016787981637378080),(1783,9335115471768258035868),(1784,96768768688297),(1785,71939794188743398680805580),(1786,1135030261869674529),(1787,37783211921949165929889821),(1791,1012654900665982928595003260938),(1792,684626313499369496),(1793,9150666055327558205606),(1794,869283245211238416),(1795,1099011915781652647),(1796,8265069165717538734161),(1797,101167352135855),(1798,1071963375687499910),(1799,16644374648),(1800,12765628834200420999194),(1801,13355924648408021327914),(1802,15101288623),(1803,1134992876326101017),(1804,101167352135833),(1805,9298276039463032807607),(1806,1094477526137757865),(1807,1013431426757443741),(1808,1859752),(1809,1376423),(1810,11275657350),(1811,138554908754131),(1812,9150566931049000927325),(1813,1121502422705234089),(1814,8043694750228364476572),(1815,15101190319),(1816,986403781008244890),(1817,134156727894235),(1818,1080949682677350433),(1819,130856783569091),(1820,122060287893654),(1821,76171182144862937354420394),(1822,102815747080346),(1823,106114886017169),(1824,1094478076094898346),(1825,1094477526137757831),(1826,101167352053910),(1827,102816619552907),(1829,9298262511619103187123),(1830,1080943078694838302),(1831,698140964632444958),(1832,1071957328373555345),(1834,12282388647),(1835,12349530262),(1836,83572548034584),(1837,1013416031379914905),(1838,10551803339584254976022),(1839,16308322334),(1840,7651278878),(1841,68010268644552503817666713),(1842,136904432885943),(1843,68010268694086599878844561),(1844,133605361016971),(1845,557140121142056533440534798534),(1846,11275534360),(1848,824254950418882710),(1849,1401000),(1851,14966014030),(1852,13825802318),(1853,981870484633411611),(1854,136905574195384),(1855,12215189619),(1856,264946977058585753522872246294),(1857,1139516821147631786),(1858,9187564040474582122543),(1859,132503433502865),(1860,119859318161564),(1861,119858982183002),(1862,123157517066336),(1863,15033761888),(1864,702645114417979425),(1865,79170139185182),(1866,16644980918),(1867,85768014356507),(1868,16107503728),(1869,6862891406993494630427),(1871,11275468816),(1872,13023883251782714515482),(1873,279806791223248854758038175773),(1874,132506722255014),(1875,133606300934345),(1876,133605361328329),(1877,133606300934298),(1878,1008919572671488031),(1879,123159127523375),(1880,11806425149670160719904),(1881,11806208974138932191257),(1882,136903694753961),(1883,1008928918520324127),(1884,119857236893723),(1885,869298093920878737),(1886,138555110088899),(1887,1121509569329307726),(1888,1099011913835569335),(1889,999917878626377875),(1890,27808651491857247890653210),(1891,2351385),(1892,1957934),(1893,15975317252734481530905),(1894,122408351372412926619615298),(1895,11806461196059701379097),(1896,837770698042949747),(1897,76473598089726430331551910),(1898,1288112508703596570),(1899,12987485162342346924063),(1901,106390084321065885076029457),(1902,8781704123664877830279),(1903,1818670),(1904,136903694672011),(1905,8892330563055696093323),(1906,1121530462734844057),(1907,16175055023),(1908,1013428677307007121),(1909,68010268680575800996765841),(1910,9150666048727602815144),(1911,130853696299177),(1912,68010268680585698883141777),(1913,75263934305757314929655965),(1914,8302012229201295851673),(1915,309514329630138465305336471574),(1916,68010268698602297624223938),(1918,1139547611231355049),(1919,1013430877135978650),(1920,68010194893609404044935313),(1921,1139547611231649980),(1922,86742825904327642453377050),(1923,119857237680263),(1924,132503567720617),(1925,136903694819512),(1926,9335137999113586016450),(1927,1121530462869135529),(1929,111612712575115),(1930,63145348290970494991996903881989120026),(1932,7600761173241754034209),(1933,66497856761726133561598091),(1934,13577348635934797013040),(1935,13577348638134156230704),(1936,8929061902373466005673),(1937,75263934305763912670789792),(1938,9335065932723253690513),(1940,9298276025712023183453),(1941,927847080649809937),(1942,11677196305),(1944,1135020364116910111),(1945,927827288299659292),(1946,123159127916640),(1947,66497856896835771717288075),(1948,7600761188634916823101),(1950,11677589535),(1951,9298212975316300472413),(1952,1121524412534620214),(1953,85767208951836),(1954,113262583988288),(1955,1080943082922696735),(1956,623994324130717167960246534278),(1957,9298240005716868702286),(1958,1121515067424555062),(1959,7600761203479598972961),(1960,1089950282311917599),(1961,130854837215407),(1962,1121527162387898534),(1963,1089984367172116511),(1965,995398333932773533),(1966,9298262516566905512115),(1968,1071958427885183142),(1969,83568185696280),(1970,1080977167783157791),(1971,138552290541615),(1972,136905574080728),(1973,1139547611231617192),(1974,119858042994843),(1975,132503165083793),(1976,37783396411922745173213213),(1977,113260972335135),(1978,131948912173103),(1979,136347495555119),(1980,7158165463545855164550),(1981,9150422813660022513722),(1982,103366643744922),(1983,8855139800492855271457),(1984,13614206086488030568480),(1985,279807093454708262015361998880),(1986,91281500304216125042147366),(1988,104576695564622343550132250),(1989,9298140877039728304144),(1990,940910601039015841510602686524),(1991,92365486563353),(1992,279805884528888647386187292704),(1993,8855419025868774957083),(1994,13023910258534722691104),(1995,279803768724178326555694850080),(1996,12550733978),(1997,9298275991627162460221),(1998,8043708243427744768027),(1999,122059884650519),(2000,123154966773839),(2001,8892402629997260775591),(2002,129357461045743320324898842),(2003,6863008500583537827867),(2004,7674750846159474008204),(2005,66498483964537087903039633),(2006,623988277804297944960393756812),(2007,66196547657538609962229900),(2008,105563317608481),(2009,63171945428472179177283610),(2011,8080601732130087682126),(2012,1117005968963469343),(2013,136903023337550),(2015,1008919579114192929),(2016,136355548913776),(2017,1013423178809352239),(2018,16711606425),(2019,113261979951182),(2020,9335052420824926757018),(2021,3579078226246335963158),(2022,104576031436796394391986205),(2024,8855364976073895190575),(2025,16241836200),(2026,12953526425),(2028,13825802287),(2029,128649974636591),(2031,8264843959342521901081),(2032,708167596529302768272017711126),(2034,132506386440369),(2035,119858982232154),(2036,136354073067610),(2037,16712016099),(2038,136351924568119),(2039,131955220676655),(2040,9335174031211019190460),(2041,8855491099955487432747),(2042,138555110088872),(2043,122608097231004),(2044,138555109589116),(2045,911200039874801269235077734430),(2046,136351925583930),(2047,8670974137220986110090),(2048,7084387477404552478753),(2049,8855301930079440609313),(2050,864774697848676383),(2051,83569393803297),(2052,136355549462640),(2053,14631108698),(2054,927847636916215855),(2055,927847080649941023),(2056,85772108308513),(2058,15827815375332908326944),(2059,5111781306086415285293226949607455),(2060,8781650092566125043851),(2061,14966653006),(2062,623996742166607659126263726214),(2064,9298086840441269624910),(2065,100949475383920686996774982),(2066,136355683876942),(2067,106692168201999357554458649),(2068,1121502421430018193),(2070,869295894494945425),(2071,5111783787710920992409330395070680),(2072,56825417187140972361957516),(2073,13614206068893428342816),(2074,9298244511517398925481),(2077,708167595791243854139286085654),(2078,9150593986187239162008),(2079,124806851911818),(2080,55616380669045303061651592),(2081,84122505715849),(2082,14698537099),(2083,122059884773465),(2084,856725237389638869256136818714),(2085,7084207325725359611937),(2086,136349106462736),(2087,120410416005267),(2089,136355684155504),(2090,9298212957725321977899),(2092,1058470720894853271),(2093,37783396411922745173434400),(2094,9298276039462697451619),(2095,72846562281876172924567746),(2096,133605830647955),(2097,104580717400684026562592794),(2098,864783493941698591),(2099,8892389111500119351435),(2100,9298276039464039825601),(2102,1094495118256455827),(2103,8301989711203091890223),(2104,130854300278950),(2105,1013423176661835823),(2106,6862891425685662310458),(2107,842270998598467723),(2108,133605830877331),(2109,70730351792736862400528523),(2110,14899937475),(2111,7453326872378002735243),(2113,133056142368907),(2114,133605160034511),(2115,15101272271),(2116,1013429227398725752),(2117,136904298971331),(2118,73450877617735296687448270),(2119,8191327261708763971719),(2120,114852565058373786924490781),(2121,9187577545776577298584),(2122,7707939643711617683618049972248634),(2123,75264192533143952200892568),(2124,75264524619586470057263256),(2126,1661864000654606384),(2127,133603750527158),(2128,1414215499172503602),(2129,36890458193024970157681532049365262396),(2130,6862891440529069260833),(2132,1053963823470985419),(2134,702640711069343775),(2136,136355146809450),(2138,12765561280206010277919),(2139,27808651527885493341773846),(2140,76170591772482038329360528),(2141,100065222795280),(2143,41210936098285225640678756406633398298),(2144,981890278393331745),(2148,1053965470992777249),(2150,859205349520126897028248338492),(2153,95664692748331),(2154,864776900563173409),(2157,309517351981630540618521722909),(2161,7707909931336695836263705259753531),(2164,1117021365348081770),(2165,102266796187706),(2166,343044507442723926747875334920051576225823),(2167,878307482668359705),(2168,819735405792379001),(2169,623997044398305785206284198082),(2170,1974497),(2171,623995230714338377293253591196),(2173,16175079599),(2174,864770298594459679),(2176,1135030266232520905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7a05ec0bd1401 0x309a616c305185a 0x34f413b8d01008a 0x100c3ed862d0502) (w 0x30b4244853d07fa 0x28c35a80790a0a 0x28c2da8bb90a92 0x26b2140cbb90a92)) (q (w 0xfc45008a13030a 0x181c4d6cfe91446 0xa065dc85490502 0x9dc5128f091ac1) (w 0xa0419f8bb90d6a 0x181e14f80a300f2 0x2c8c0be8ebb1aed 0x2ca67ea8b28944b))) (q (q (w 0x2ec44ef8779144a 0x42c45008a13077e 0x2b6a613c33f1446 0x1f40228c2da01a) (w 0x181c7f4833f184e 0xa045dc85490a0a 0x37ca140c0a300f2 0x12f62fb84bd1fca)) (q (w 0xc14619858102f1 0x3d4a0bcc2810146 0x39c472242818d6a 0x3aba303c0df05d6) (w 0xd24140807d0ca6 0x5e45dc80790a92 0x14e425e8c6282f3 0x4c462f8c72897b)))) (q (q (q (w 0x418c1df8d7d0266 0x2d3c1b3883b10a6 0x96c7764b4f8846 0x2bdc5ba4bb98b02) (w 0xc1403c81790cba 0x13344f840798146 0x26de4db88e882f3 0x1de25bacf1911c9)) (q (w 0x1ba4500855f0b16 0x95c38a85a68b17 0x1c941db83ab1902 0x8941df896918c6) (w 0x1f48588a010c12 0x1c5612b834e8dd3 0x87c169824f0e76 0x344c30b81f50ee6))) (q (q (w 0x1f406f862b1d8a 0x139c6ef81250646 0x23a441789b71446 0x14143ee89391236) (w 0x28c03c8179091a 0x157c4e78c08936f 0x3e744158b750646 0x98c6674c2791ca)) (q (w 0x317e4768831129a 0x157a4d4c9a911dd 0x317c62e8e971d42 0x37c6138dd900fa) (w 0x12ec28289b70b16 0x12343ee84e715a6 0x16d403c80a302f2 0x162e03c80a302f2))))) (q (q (q (q (w 0xb6c45c80df1a25 0x1f439d835105a6 0x2fb42af82630f06 0x20b4497819d0646) (w 0x162c49988e71252 0x14140bc87dd09ce 0x1e424684bb0146 0x350403e42db95a6)) (q (w 0x246c5118a3f0b17 0x318c1db83ab136f 0xb6c29a8079184f 0x71c2e84c5f8146) (w 0x4c43a086bd0afe 0xd8c00f874d0266 0x29644b28c730c56 0x15743bc8a2f13be))) (q (q (w 0x280480483bf0846 0x3e5403e4131a162 0x68c1738a3f0abe 0x239449289211016) (w 0x1dc5a78b008267 0x157c3bc8a2f13be 0x1f46a98505200e 0xeac0988133147e)) (q (w 0x14142738399076e 0x260424684bb0c6a 0x14e429a8ad300f2 0x1d3662f80a305b6) (w 0x2604246849d09cd 0x14e429a80790e9a 0x3fa23a6c0a305b6 0x317e7cb807d147e)))) (q (q (q (w 0xeac68c880d05ce 0x24bc6318981076e 0x246449988e71252 0xb6c29a85390e9a) (w 0x1e4051850515a6 0x28c2da80d685b7 0xb6c03c856718ba 0x24641de88e681af)) (q (w 0x35e16d850501ae 0xd521dec3b7136d 0x82c710474d9932 0x18b435186490b4e) (w 0x1f24dbc9690e4a 0x29bc5a74c93947e 0x26dc09881331602 0xedc1cc86b50c6a))) (q (q (w 0x157c3bc89df145e 0x26041de84bb1f62 0x126c06b8c630a72 0x1e416d84a10ace) (w 0x318c24e85050146 0x4ce03c80a301ae 0x95c3928c5f125d 0xb9c3c1873b06aa)) (q (w 0x24a4860880d0abe 0x4cc48c893311ce 0x14e46318981076e 0x12842b3896901ae) (w 0x28c28282db0d6a 0x11206bc0790976 0x139c62b8a230c0e 0x35c0bc848d0fba)))))) (q (q (q (q (q (w 0x5e461380a300f2 0x1c92099c0a300f2 0x2b4c35a804504ee 0xff43ee84e701ae) (w 0x154c03c848d0a7a 0x181c4d642db8266 0x139c16d8b3d008a 0x35c03c848d0fba)) (q (w 0x1ba216dc1330aa6 0xb6c03c8ee716d2 0x1ba21dec0d70146 0x293c13b807d0ca6) (w 0x4cc1a483bd0d6a 0xb6c05180d718c6 0x18d409843bd80f2 0x2da43298c928263))) (q (q (w 0xedc1d583bd0262 0x141416d8c630732 0x35c1a480790976 0x4ca098c1330146) (w 0x318a099c1311356 0x28c0988133093a 0xe7406b413180f2 0x181c7f441338262)) (q (w 0x1f742738133008a 0x1e40bc80d7091a 0x3fa206bc1310146 0xedc1d5884d14de) (w 0x1e448c80d718c6 0x376206bc1310146 0xc2c144864d0936 0x1dcc11286cd00fa)))) (q (q (q (w 0x377c092862b1d8a 0x133c48d8939105e 0xff45e541318cba 0x133c246853d0806) (w 0xc32099c07901ae 0x1de436687531f3a 0x400a16dc2250f06 0x157c2ae8b750846)) (q (w 0x2a0c60084ee873b 0x277c3c186cd1d2e 0x2f2c1ce43b78ef2 0xff426b84bb076e) (w 0xc74098853d0806 0x133c32e848d1a4e 0x1414051807901ae 0x3d3c16d855e873b))) (q (q (w 0x49462243bd923e 0xb6e3bc82db1062 0x157c2ae84231efd 0x1f1216dc2db077a) (w 0x126c4e386491e1e 0x1a9416d807d1bb2 0x12ec2828131073a 0x1234693831d09ae)) (q (w 0x35c26780a30cba 0xbb4497413180f2 0x2fec16c88b90266 0x157c12b87830e76) (w 0x12ec28288e715d6 0x19742468d27063a 0x203441681970146 0x133c098892909ae))))) (q (q (q (q (w 0x3bf2099c07901ae 0x4cc805819785ee 0x318c05180d70262 0x1e406b84d30146) (w 0x4ce13d8d848263 0x35c05184cf0b69 0x134c631813100f2 0x1e6051807901ae)) (q (w 0x238c4f283230615 0x202472e835b0de2 0x13442b680c90586 0x1a9c2a4907d143a) (w 0xdec2a1853d0f0a 0x54005801106f2 0x23f4424812f0512 0x35e2a4908a8147))) (q (q (w 0xde41bd8ebd0a76 0x12d425d83068263 0x2c471904b10ee 0x54008836b06de) (w 0x241c1df89011092 0x35aa16dc8f911fa 0x1f410f8a2504ee 0x1de40d08c4b061e)) (q (w 0x1dcc4ef82db0d9a 0x1ad42ee89070c56 0x197429a8bb31202 0x28c09886a30d4e) (w 0x19241448849025e 0x23f447c909f0c9e 0xdbc1b5837b06da 0xc1403c837106ee)))) (q (q (q (w 0x43d429f40798a0a 0x2edc2be8bf08147 0x30743e3845b14b2 0x232446c8333212a) (w 0x233c46b88df1046 0x402484883f084ef 0x1ccc5038ff92162 0xb6e5108c9906a2)) (q (w 0x288465c866f1f35 0x1cca16dc50505b6 0x3e4c1738b1b17fe 0x2554419881310aa) (w 0x1a8403b8c4c860f 0xd4c3998a071f1a 0x17c2183c30704c6 0x23b44128845023e))) (q (q (w 0x3d9c18388e511de 0xc7441e8e40860f 0x150c16d8297060e 0x1e413b8dd902ae) (w 0x28c6c885490a0a 0x65440d42db8a7e 0xc1e86a856b0ffa 0x3ce449342db85b6)) (q (w 0xe761998ff8861f 0x28047fc90bf2161 0xef408f83f0877b 0xe741f843bd9426) (w 0xe762828a21077a 0xb4425b859d1acd 0x15241ce829701be 0x9dc16d853f09a2))))))) (q (q (q (q (q (q (w 0x9de28280a300f2 0x166429f85490d6d 0x122444484c7095e 0x43dc29f854904ee) (w 0xb6e1428d3e84ef 0xe7641c818311e9 0x55a1dec25719e1 0x15246c88eb11bb2)) (q (w 0x20a43e8873b0a7e 0x239c49a882d0666 0x21322aec92f0a0a 0x20b4051855d0306) (w 0x9de87b827711ce 0x1e446e811d21d5 0x157629f82770a92 0x159e2578599173d))) (q (q (w 0x15246ec8fc302ad 0x15b66c8853f0ad7 0x152424484c70acd 0x177618e8ada8acf) (w 0x20e44a88b2d10b5 0x177486646a3924e 0xfc45008a13165a 0x361c2688ff921d2)) (q (w 0x1414539856d0ace 0x28c29f85490d6e 0x3fa2051c2770aba 0x9dc2a480a3023a) (w 0x47c31f40a38a7e 0x28e87b80a2823b 0x212a13bc53f21e6 0x214a2aec82b1892)))) (q (q (q (w 0x15741df88311892 0x43b4421455d89da 0x26922b3c8cf1192 0x47c4b8456d8d7e) (w 0x202c42588b7061e 0x23022eec8e51056 0x3ac458d881305b2 0x194456746bf8666)) (q (w 0x281c2ae869f08b6 0x1afc398873313be 0x17746a98f430666 0x3db41a345dd9ece) (w 0x6d42ee8c97052e 0x37640ab85671a7e 0x15246c880790a0a 0x28c267817d04ee))) (q (q (w 0x276c75843478a7e 0xccc84881570acf 0x239c496892f1bb2 0x14141a38935105a) (w 0x9dc29f85491b22 0x133c5d7415782fa 0xd1e5ce869a84ef 0x9dc6c3856b02ad)) (q (w 0x28c26785491b22 0x139a051d0f70a7e 0x55e880848d17a2 0x34e413bc7c51eb5) (w 0x182485c8b2f0b6e 0x15ae7618d948a7f 0x3ff22eec6092069 0x9e42ee827719e2))))) (q (q (q (q (w 0x303213bcb590a7e 0x1e413b453f98de 0x28ec00442778146 0x9da35fc53f072e) (w 0x9de0518b59205e 0xa7a374c0dd18a5 0x58403c8beb0e9e 0x28c5ac902f02b2)) (q (w 0x3ff213bc27700fa 0x5640b080790d7e 0x3ec0838d1317a2 0x123429d83fd02ae) (w 0x352c13b80a316b2 0x14ec1fe8157034e 0x28c5ac8277091a 0x11c033813481f7))) (q (q (w 0x1de44ef84ed0c56 0x19e1df84250ac2 0x237481787db191d 0x9e474388af0cde) (w 0x1824421806b0fc2 0x41e03c88cf21f6 0x211c41d80670fb1 0x42ec3fb406790a6)) (q (w 0x2804033806b026b 0x53c28280679e6a 0x9de03c80a321f6 0x386c80e822b196d) (w 0x7cc168888501c2 0x9dc35fc29703ea 0x43ec85c8bd1020e 0x4ec09b8d5e84ef)))) (q (q (q (w 0x359460b8e8e8ea7 0x141477788911c1e 0x20b63a9853f063a 0x9e46338b1f1b4e) (w 0x41c87d860904ee 0x9e46eb41078146 0x43ec3048107135e 0x2f4435f8fe8820f)) (q (w 0x9de03c88d12172 0x20b429f831d16b5 0x9dc13c8c670ea6 0x234449488e72182) (w 0x141487d8107126a 0x41e30480a300f2 0x41c05442779a96 0x26c4437475380f2))) (q (q (w 0x41e083829e905b 0x20c60fc80e315bd 0x1d3c0298137039d 0x864042483d9c82) (w 0xc6c7398e1d04fe 0x20c441e815b02d2 0x3ec0518107052e 0x55a07dc75304ee)) (q (w 0x123426b853b07fa 0x43d407d8107a05e 0x20f418e8c1681f7 0x23444998fe91062) (w 0x9de0048e0c82af 0x41a07dd06901f5 0x72a07dc0fb21ea 0x1f1c5f8869b0b5e)))))) (q (q (q (q (q (w 0x1dbc4ef8a530f32 0xefc60e84ed0662 0x387c14341078bd2 0x72e2a4852f0a66) (w 0x1e943e3868302ed 0x17a43cd8a59139e 0x41745f841778846 0x116c0e588d302ee)) (q (w 0x232446c88dd020e 0x141446788d711be 0x1dbc3cc8bf0820f 0x16be2a48dd88397) (w 0x162341ca611a7d 0x41bc2bc47538622 0x14bc2d7807d20e6 0x20f243bc5491c3e))) (q (q (w 0x23f64188b4115ae 0x7dc3338dcf0b89 0x26b609b81d29357 0x19a4dbcc6f0a7e) (w 0x9c47774067935e 0x53c2828ff500ce 0x19e08386bf0c2e 0x28c07d8877053e)) (q (w 0x29846a546bf80f2 0x2b8c7108aa30432 0x56c0b087bf110a 0x1adc41e85990b36) (w 0x21dc03386bf1062 0x1e405180fb020e 0x7bc2548ade8d7f 0x2b5c7fa84a99d82)))) (q (q (q (w 0x1afc14f8831107a 0x3ec083887700ce 0xa7a35fc0790146 0x21dc03386bf11fa) (w 0x3ec0518079020e 0x14cc267871a80cf 0x2ab2083c5490a5e 0x273c3d28d9d069a)) (q (w 0xd36211879b14b2 0x2ab40258a790f49 0x1e2c388881f0452 0xd3459285cf0afe) (w 0x17a42118331065a 0x236446983bf0bde 0x235c46a88df1192 0x185c1238865119e))) (q (q (w 0x2fc45358aa4865b 0xcc64a089391276 0x1afe17d80390229 0xe5c0fb8feb0b4d) (w 0x2e40e9471b8c2e 0x190c6b784ad0456 0x16ec57b86970b4e 0x56c0b38e2103d6)) (q (w 0x1c6e30b871b136e 0x249c48f8b9d0b99 0x1c6c3208f6890ef 0x185c0f58f548e37) (w 0x1c6c2508e2111fb 0x18d4083832d1bb2 0x7dc2d4471b8a0a 0xc524dbc617072e))))) (q (q (q (q (w 0xc564d88137039e 0x36924e3cc6f0a7e 0x56c7cc89db8c2e 0xcb438d89b7138e) (w 0x3ec03c86350a0a 0xcb60518067020e 0x98c211834d0d75 0x2364469807d17e2)) (q (w 0x233c46b88df1192 0x68c6098bd68e37 0x239449088b71016 0x1e544d24a259236) (w 0x23a449d8a0b17e2 0x20423cac9411272 0x23b445f894d17ae 0x1cec52c8a0b9c26))) (q (q (w 0x1e542af87830ef2 0xc64818821f02fa 0x12ec2be81d30276 0x28ec09b8cf49477) (w 0x26b609d89ac94d7 0x2892537cc4d1f05 0x141441e807d14d6 0x101426b84bb020e)) (q (w 0x21c69f4a6b991e 0x215253cc15914e7 0x1dc42d885317e2 0x1e542af877914b2) (w 0x289453c903102fa 0x20c425c802100fa 0x10145358007072e 0x12ec26b8c8f12d2)))) (q (q (q (w 0xcb42be871b16da 0x3ec0518067020e 0xc5a535c50500f2 0x281c1574a83935a) (w 0x3efc5eb84c30e66 0x248445b880b144a 0x23dc49388e5173a 0xc5a567c91b123a)) (q (w 0x1f4629802114f2 0x24e437e855e9603 0x183630689408dfb 0x172c3068fb10abd) (w 0x1e643bc86fd077e 0x45c277876f13be 0x12ec26b8a25062e 0x2a0c418807d1602))) (q (q (w 0x191c29d83fd080a 0x1c6c535845b0912 0x19c083832d0afa 0x141403c80fb0146) (w 0x28ec25d8a2489df 0x191c321804f14fe 0xc5c18c81d301ca 0x1bf641e89ad19ea)) (q (w 0x3d6c1fe840514e5 0x1a4c24986430a76 0x9c2d385bb05fa 0xe5c35a84b50042) (w 0x1e42be871b1062 0x26b6282804500fa 0x1144d686412125 0x1e42be871b1062)))))))) (q (q (q (q (q (q (q (w 0x6243ca49ad8a0a 0x1e56474884f101e 0x282a51dc07720c5 0x28ec08b8319043e) (w 0x1de439d89df14b2 0x1e547d8855f0f06 0x20c44d684bb144a 0x13bc022807d0dfa)) (q (w 0x41c196857d0e36 0x1e407d80a300ce 0x3efc75844ef8a0a 0x22747c687d10e76) (w 0x21ba37ec8e51242 0x1e566ca856b001a 0xa5c73281ef0591 0x21bc341831a935b))) (q (q (w 0x1a5c3218aa30432 0x1c6c03e85bb15ee 0x1a0e28280790afa 0x19447098bab12a1) (w 0x296418d864d043e 0x26c2505c55f0ef2 0x1d4e18e8a0b0ea6 0xefc4768eb11299)) (q (w 0x1cec3a9845b19da 0x15f47d8855f0f06 0x3ac44ab4753863a 0x1d4c1984a0b91ea) (w 0x1a0c25d84d7144a 0x5a40ad831d2152 0x38844d6807d02c2 0x41c2be871b09de)))) (q (q (q (w 0x141403c80fb0146 0xb6a198c32d00ce 0x21bc3238b6b12d2 0xe5c0f885a70d6a) (w 0x16ec03e8331000a 0x56c0b481611c42 0x14142be871b09de 0x19c08380fb00f2)) (q (w 0xdd20b4c32d0146 0x1e94800804509ae 0x108c2f48aad1f06 0x234c03e83bf04c6) (w 0x235c46f88c911b2 0x4dc43942db919e 0x19441a343318276 0x29642dd86950f8e))) (q (q (w 0x87c43b8e731d7e 0x2a921a3c9270632 0x7f45ee43758ace 0xd1c2bf878b1ce6) (w 0x247431a83310632 0xdd4374892710e2 0x19d431a8acf1f7e 0x248448f88e5124e)) (q (w 0x20c441e4347913a 0x1bf21a3c34709df 0x41c2828347063a 0xc5609d8314868f) (w 0x36542b3c6452125 0xc5c18c8e731746 0x41c16d831519ea 0x159c18b46838a0a))))) (q (q (q (q (w 0x314c06e802114f2 0xff403e868316d6 0x141408382db080a 0x141408382db09de) (w 0xc5e53b85608043 0x116c4d786bf0f29 0x24ec7478c1d06ea 0x1f44a0893911d2)) (q (w 0x1fc485187f889df 0x13bc03682850fe6 0x20b2142c31d00fa 0x1692142c2851dc2) (w 0xe5c0048d050b76 0x59c0b08285000a 0xf9c1a3802102b6 0x41c16d840507fa))) (q (q (w 0xc5441640218a0a 0x191453c886e82c3 0x424c0138023096a 0xb6c1cb88310b52) (w 0x582011c07d0a0a 0x3c011882d02b6 0x8435a804501da 0x41c16d840507fa)) (q (w 0xadc38340218a0a 0x3ac42c382a9048a 0x98c5f98f971f06 0x29744764023838a) (w 0x3e140f180230b4a 0x1c645178f750846 0x157c3c187790e76 0x39cc0fe85bb1a82)))) (q (q (q (w 0xc64818821f02fa 0x28940b08315001a 0x135c41e84bb00fa 0x157c4f08a3a8047) (w 0x289408b8d411f62 0x1dc7fd41678976 0x3e120e2c1e30b4a 0x294c7ba81c51342)) (q (w 0x157c3c1877d0e32 0x59c818817d1a82 0xe5c418807d144a 0x41c2828023000e) (w 0x8e26b84bb080a 0x3dd47588aa511d9 0x1dec39d8a071416 0x35047d8855f0f06))) (q (q (w 0x1bf426b84bb00fa 0xb6c0108023063a 0xcb40b488890a76 0x1e42828067020e) (w 0x3f9a010c0fb0146 0x20f47f4402392ea 0x1fac01e83b880cf 0x402c20e84270b7a)) (q (w 0x8c033831d0d76 0xe342d7889f04c6 0x14142a48e1f199a 0x24bc49688e7126a) (w 0x43040ab40239266 0x24d428280231252 0x3e02011c8e711a2 0x169c2d58b312182)))))) (q (q (q (q (q (w 0x185c4e3839703ee 0x93c2be85d8807b 0x95c0f589db14b2 0x20a435d900b0f8e) (w 0x17a430b803d063a 0xf64978423125a 0xf444f90c11f05 0x17a401181071252)) (q (w 0x2344473892d125e 0x14140108919126a 0x8607d80a300f2 0xce41ad8fd515b5) (w 0x6c45b48ffd0047 0x10c114403d8a92 0x1e2c237871110ce 0x8ec4448bb7136e))) (q (q (w 0x2c942e7857d0afe 0xefc2f485ef02ee 0x237c46c88dd11a6 0x18d428288cf11ae) (w 0x271a033c617048e 0x185c03383391356 0x6847fe4067807a 0x8a0abc8d300fa)) (q (w 0xce441e807d201a 0xf4880806702ae 0x28c010807901f6 0x1f441880bc8047) (w 0x4404033807902ae 0x3ec01080a3007a 0x32f2011c02300f2 0x15f42e285cd04de)))) (q (q (q (w 0x271c0fb89b70cce 0x3fa201ec3390c2e 0x5dc01e889f0342 0x17a430f91011252) (w 0x2344496892f1266 0x14140118919126a 0x8407d80a300f2 0x210c2aa8b348047)) (q (w 0x2a430b85ef063a 0x235c46f88d911a6 0x5646c0403d919e 0xce471589c71efa) (w 0x3f4425d854080cf 0x2e7449087e90882 0x40c20abc91b124e 0xc6467a804f201a))) (q (q (w 0x376c19c831502c2 0x6b46c0415980fa 0x212c405818b02ae 0x55e6ed83391236) (w 0x108c6e98aad1121 0x1dbc5298d3f1732 0x58610982571476 0x58408b82350631)) (q (w 0x3504806835d06b6 0x14140ac800502ae 0xf4033807d0672 0x1f3a01ec1070a0a) (w 0xf448c88d100ce 0x28c03c80210046 0x8ac0e7402181f6 0x12242498ec08047))))) (q (q (q (q (w 0x865908020807b 0x19e0d182d91f2d 0x40fa051c4932125 0x14dc7f640fb845e) (w 0x1e40108179115e 0xc7416c8eca820f 0x157c69388050f06 0x141425d848d09ae)) (q (w 0x55e4698823033a 0x1f46ec89ed1461 0x2e8416988d91f2e 0x6740ab87050d1e) (w 0x234c45785051046 0x18e20abc65d1192 0x14e46318159991e 0x3ff432e815702c3))) (q (q (w 0x1e408388cf0042 0x59e03c8ffc82af 0x5a603c8dd90151 0x210c7e6818516c1) (w 0x235c46885051046 0x8435288d90846 0x19740b08079119e 0x234c010815702ce)) (q (w 0x2f6a083c079020e 0x178c0b34157893a 0x3dda083c021020e 0x376403e8a010cde) (w 0x376403e8cc10a92 0x33620b0ca010a92 0x14f436989b10456 0x59e13c8c670fb6)))) (q (q (q (w 0x284c455806b0fee 0x8430480bd0cde 0x5de5008161020e 0x3f320e2c66f1265) (w 0xfc45098d9d13c2 0x71451190b12012 0x14140bb8c5d1402 0x59c449417782c2)) (q (w 0x210403580770fbe 0x376444941678c12 0x277c5968840838b 0x59c4608d9d0ef2) (w 0x22ec45f88b1033a 0x5dc45c88b71042 0x58408380210a0a 0x37640ab838282c3))) (q (q (w 0x16d45a985490a62 0x55e0b080210b02 0x58640d81990fb1 0x59e49f819110b1) (w 0x5de45d81911081 0x7dc33385bd0011 0x1e720fbc33d138e 0x7dc14f42298df2)) (q (w 0x84083815718c6 0xcec4368e8282af 0x93e23786450477 0xc02142c62710a5) (w 0xa7c13a8da31ae6 0x55c19d8adb037a 0x152435a8021020e 0x9bc7fb41bd90fe))))))) (q (q (q (q (q (q (w 0xb6c3db8da285b7 0x41c0ab81bd008a 0x6f643f85490042 0x41c0de81f718c5) (w 0x30b403e41f78042 0x55c19d81bd03ee 0x2d5a0fbc021020e 0x41c0de81f70f6e)) (q (w 0x14da0abc02102ae 0x123405141bd899e 0x3a4454d83168147 0x7de0478fa112c6) (w 0x12ec5518219144a 0x19742dd8af7115a 0x39b216dc1bf00fa 0x334c74c8e7900ce))) (q (q (w 0x2f2c16d8d651d1e 0xc7435483fd080a 0x14140518d270a7a 0x840ab81bd0cba) (w 0x289a033cdd900fa 0x197403384d715ee 0xb6a033c02102ae 0x2f2c57b84a111fa)) (q (w 0x1aa41fe84051fee 0x28c693853d063a 0x28e2a4865d0a0a 0x28c26b8af71d11) (w 0x55c32e810700ce 0x39469540678042 0x28e2a489f11e0e 0x122453f8f0701c9)))) (q (q (q (w 0x30c467d80a31a4e 0x1a3c57b82f91ce6 0x1ab42018c8f0e0a 0x197408380670676) (w 0x562033c02102ae 0x19c63185390cba 0x15b2033c02102ae 0x3764143807d08b6)) (q (w 0xefc852880505ce 0x233c46b88dd1192 0x28e87a88d90a92 0x28c2a486371a71) (w 0x14c4296817913e2 0x3a1c46c40a38a0a 0x1f44ef87791b3a 0x210c69c8beb165a))) (q (q (w 0x208c0ce88cf11ae 0x141405188d31192 0x1e446880670042 0x1f847438f3c8147) (w 0x1d62083c84300d6 0x18ac276807100ea 0x1de451789df18e6 0x41c46c84231b3a)) (q (w 0x232c43288430322 0x234c46b83bf1192 0x28c29a8c630732 0x1e428288d1119e) (w 0x32c2051c0670042 0x5e43a78e4112ea 0x41e45a08ad713e2 0x86483783b8820f))))) (q (q (q (q (w 0x1634442807d1c42 0x27c40bc838d0b36 0xf401081070c2e 0x41e05180670d6e) (w 0x248440590271729 0x39020abc8e5124a 0x55a0acc74f00a6 0xbbc62e81bf03ee)) (q (w 0x3c44282130432 0x56418e86a71c0e 0x37644188a1900fa 0x1adc14b80210a0a) (w 0xf429e840507fa 0x19c051810715a6 0x41e42cc87be820f 0x1adc0838007001a))) (q (q (w 0x16dc7fb410780ce 0x100c1fe86b50c5a 0x12b481f899082af 0x1ad40fa81e715be) (w 0x3c35384a8837b 0x30120fbc297142a 0x3840a34287852e 0x6f40fb882d050e)) (q (w 0x15243ee88310f6a 0x41c2a4853d02ae 0x19c051803d0042 0x5640f98234820f) (w 0x41c19e883d1c82 0x19c01080a3052e 0x82083cb8f0147 0x152405181478b6a)))) (q (q (q (w 0x16ac4e64157820e 0x156c2f388d91ef6 0xe346198c870f6a 0x152446988cf00ce) (w 0x6440ab8c6300f2 0x41c2a488d31086 0x28c01080791192 0x51e2a4814682af)) (q (w 0x2b7c06c81ed0605 0xcf441e80e31c86 0x28c0ab8107028e 0x1552051c0670042) (w 0x277c7e68823067e 0x3dec0c5855f0ef2 0x1f43f08607100a 0x234c421865300d6))) (q (q (w 0xd242828b690a92 0x1c345b440d9919e 0x8446880d911ae 0x41e03c80670146) (w 0x1f408384bd1771 0x1ad42a488d30ca6 0x234406c88d716d2 0x28c010834900f2)) (q (w 0x2da403340d980ce 0x139c25a41078146 0x299c175859d028f 0x93c6dc80e120f2) (w 0xa5c69387dd0476 0x1baa01ec33b007a 0x41c2a4803d1eb6 0x36414b80210146)))))) (q (q (q (q (q (w 0x39cc66c403d80ce 0x1de47288d9d11b2 0x2fac596807d13be 0x233c421806b0fc2) (w 0x323c2e18f6a8147 0x28c411853918c6 0x152446988430322 0x141446b81690d6a)) (q (w 0x8401e865d00ce 0x28e03c88c911a2 0x197463185c31ab9 0x364386816881b3) (w 0x8401e80790146 0x34d44d68e208147 0x1f412d8d5c81b3 0x2f640bc88d30342))) (q (q (w 0xf432e80d90146 0x8603c802100ce 0x4400a8b0d21e1 0x244c1b8836f0016) (w 0x233409886490cba 0x1e4010837106de 0xf685681608043 0x19e337867112b1)) (q (w 0x2e2203cc66d1189 0x73a051cccd1c3e 0x36616881f301c2 0x29c2083d01710b1) (w 0x344c16882d30512 0x170461a413183ea 0x58603b88a882af 0x170417b8c3f02ad)))) (q (q (q (w 0xdc46e041578d4a 0x2cec32e85fd0706 0x5e60c387e282d3 0x21220dec65f15ed) (w 0x27e454e41ed80ee 0x7b60f688f883e7 0x3a6a0fbc2f71ac1 0x24c211dc17b12ee)) (q (w 0x27641c1811f08c6 0x1f2420e84390866 0x2f4c58584b701ca 0x20546d880cf121e) (w 0x93e15983910aa2 0x24c412dc3c913dd 0x12ec6478fcb0866 0x33c033890f049e))) (q (q (w 0x93e40a82b31b62 0x185c08f8bcf1261 0x1dc211807d13b2 0x2054067824f1246) (w 0x6cc49e8db1106a 0x5f415981b9035a 0xa1e30a8bd4849f 0x15242bc42db9eae)) (q (w 0xc06199869e85d7 0x5b218ace271741 0x2e3c2c1431780b6 0xacc5d18fd2865b) (w 0x28a1a3c06709ae 0x16bc0b040a38a42 0x33e21dcc2871246 0x42642c182fd0bae))))) (q (q (q (q (w 0x18cc1ff8c8f0902 0x243c2d982791b4e 0x185c1a3834900ce 0xacc6d882db00fa) (w 0xbc05d80ea884f 0x1d24368881f0d8a 0x1c403a84bf0986 0x1ce437089cf1306)) (q (w 0x62416c80cf0e6a 0x1d2221cc26b0846 0x29d2220c4bf0986 0x1c403a82ad012a) (w 0x158c3c186e501de 0x2e42254c0cf15e2 0x13947e9822d0b06 0x110440f831f11b6))) (q (q (w 0x3acc18e84a90976 0x251c133826b0872 0xb640338887121a 0x185c1a388150312) (w 0x108c15982db00fa 0xa1c49183b9127a 0x4a428c44bd87ce 0x2b2408c86c50d32)) (q (w 0x12ec25f84c30882 0x273c0bd8d9d1306 0x1cc439c85ab12da 0xd54623807100ea) (w 0x251c1c083e7097a 0x33c0338887121a 0xd1c40a818905b2 0x248c1dc893d0846)))) (q (q (q (w 0x7f46524119850e 0x12fc26182fd0e8e 0x188c6ce898307e6 0x16ac52989cf0d2e) (w 0xd5462387370e72 0x12f621181890692 0x8b42c189db1fa5 0xc7418f88db09ca)) (q (w 0x10e42208eb3103e 0x12f416d807d110e 0x24f44878119191e 0xd1c40a82d90772) (w 0x19c33782871246 0x10e64a3890d0566 0x256c6b48b7311b5 0x160c1c683830cc6))) (q (q (w 0xb645c888fd15ee 0x323c30b8347102a 0x2cc2272c90f00ce 0x28bc5298c7307da) (w 0xfb621187790efa 0xfac1f98b7118e5 0x1e4c2d883ed1b3a 0x3f4a1f5c4230ea2)) (q (w 0x95c16d807d09ca 0x243c64784bd0312 0xb641dc893d12a6 0xa1c4918347102a) (w 0x243415980670cde 0x25407543ed928e 0x1c403a86c5005e 0x1cd44b686e102f6))))))))) (q (q (q (q (q (q (q (q (w 0xfac36883ed0e62 0x33c44384c30872 0x323c25e826b0312 0xee449e890f0232) (w 0x248c1a3881505b2 0xacc033866f050e 0xbe4a98947121a 0x12a43c1873b1d65)) (q (w 0x99c135802f0ac6 0x108c08c8c8f097a 0x243c03d842712a6 0x19c443890d128e) (w 0xb6414389230cde 0x24f41a388150312 0x3d441598db10772 0xacc6d882871246))) (q (q (w 0x19c0ab8fd2805f 0x7dc1af40eb8566 0x1dc03e86171aaa 0x37640b0411991e2) (w 0x20d428689310a9a 0x6e40d6824f127a 0x3ac4a982871246 0xacc6d8802f11e2)) (q (w 0xa1c49180670232 0x1fd41598db1005e 0x36c4143892300d6 0x133c2ba402f8566) (w 0xb4c2d58c4680cf 0xd4c758847481d7 0x55e2d7807c8233 0x5860fa90711a25)))) (q (q (q (w 0x3d8418141f78c2e 0x93e30b81f51a26 0x1d8a1a3c0e108cd 0xbcc24043b988ee) (w 0x15440718c6887d7 0xfce070877687db 0x2904164822b0541 0x38c1f942a183ea)) (q (w 0xa447e800887e7 0x243c0fa82c91a16 0xa82213c02f1186 0xbc4618427001a) (w 0x9e613c8f508543 0xbc46182a11a25 0x83e10783548543 0x109e0178a411185))) (q (q (w 0x355a21cc0cb0d89 0xbc46182a105e2 0x119e1098f208543 0x11d601781f71185) (w 0x2abc77682791245 0x15c42b84670b06 0xfcc115822f04a6 0x185c0fa842708ea)) (q (w 0x9e601788c30542 0x1cfa0ffc1ff0495 0x22a2150c483012a 0x2c9a13cc27905b6) (w 0x9e442b42db8c12 0xfce2a88e3884f3 0x2582213ce651cad 0x1b0223ac2251956))))) (q (q (q (q (w 0x8245c944778ce6 0x7fe0ff87068413 0x5ea241c2f10f89 0x25606580ef012a) (w 0x12a60b689690229 0x12f60868969011d 0x312272c6131521 0x5cc0b884910206)) (q (w 0x4ec0068319009e 0x3161998eb0809f 0x40e286826315d5 0x13be14a80ad0635) (w 0x35fa28ccce915a9 0x2f9a296c1410162 0x7d42d441cb8396 0x14ee32988e88a6f))) (q (q (w 0x13ca29ec76d0c7d 0x406402c45558eda 0x27ca02cc3d7159a 0xb722b3c5b30c12) (w 0x6bc2ba42dd9932 0x5400b456d8a6a 0x32742c1458d8022 0x170451b86091722)) (q (w 0x19a411d88d08b6b 0x16f60c489708477 0xd7a2e1c263188d 0x7ac00745c58372) (w 0x1ad46ac82528b9b 0x171613d85c48baf 0x176635a82511e79 0x38c2303c6b51499)))) (q (q (q (w 0xc42c8461f87aa 0x189e285855e8b23 0x31a316c0c102d9 0x3a8c42940c7892a) (w 0x210c4278855109a 0x3a9231cc81b1096 0x84c10586910c86 0xd5415b824a8cd3)) (q (w 0x322a15bc73b0e32 0x7ac2eb46838976 0x1a9e2858d9c8baf 0x27c431bc4e10c6d) (w 0x198c0a546a989b6 0x13c2356c5710d5e 0x2b941c144f18a1a 0x2f7c0dc8b11211a))) (q (q (w 0x39f461b84808d7f 0x18bc5278f0c8da3 0x28dc3268213090e 0x121e32e85c1115a) (w 0x3ba370cacb0ae9 0x27404c817b1d8e 0x494278409988c2 0x9041568a7489e3)) (q (w 0x25407782050032 0x225204ac0f106aa 0x1bae20b84190756 0x13f2373c5810dcd) (w 0xe2a27cc4f91b5a 0x60c3e5438b8c2a 0x7d456f90528dfb 0x1c141788e988e0b)))))) (q (q (q (q (q (w 0x2541a847059a26 0x3840718780812b 0x1c1672387050e0f 0x1c36497812f11b1) (w 0x92a388d00511d1 0x279c5c6424b84c6 0xda42e589048e37 0xc7c40f473586ca)) (q (w 0x1b263648b7a8e7f 0x340a0887d1afd 0x1b263648eb08ea3 0x113a3a9c1a71b41) (w 0x27444c14759963a 0x184e30989988ec7 0x23a019c033010d 0x25a4392408f8366))) (q (q (w 0x185c03b8a488e4b 0x1d9c5578a4710e6 0xa540e8836d058e 0x1f142dd8d828edb) (w 0x1db414b8029058e 0x1dde71f835e8edb 0x213c388c1890e21 0x1e4e7d8878b901e)) (q (w 0x1dde0be8d770eee 0x33345fb81af1e45 0x147c29883e28f2b 0x1ede3048d308f6b) (w 0x1efe16382970b06 0x17841e984370901 0x443df82310bee 0xa5c36882c30eda)))) (q (q (q (w 0xccc1ba44378586 0x1efe723876c8da3 0x1f23e5c48b08e5 0x87405347bf8f7e) (w 0x3b9427186630d2e 0x1802053c17d060e 0x4ec3588171080e 0x1f140538c770a6a)) (q (w 0x5f41ad84370eda 0xec42bd40a78586 0x5c402f805b191e 0x876008813b199a) (w 0x16e410e80df060d 0x1db414b80a716fa 0xb0c0be835b086e 0x29c06f8776814f))) (q (q (w 0x14e402740a78586 0x440078c97191e 0x8763448d82809f 0xd6e1c085271a4e) (w 0x12941ad821d0d5d 0x1f1210ec011191e 0x13c10e835b992e 0x13e14b82c70eda)) (q (w 0xb0c5be85bb0f89 0x16a2027c297009e 0xb1e35a821d895a 0x249c472830f17f1) (w 0x2462203c0771242 0x249c08f8b9d0506 0x14e60bd80771056 0x20ac49380c511c9))))) (q (q (q (q (w 0x25b439880771242 0x101e06484070a72 0x1dc29ccd4d1241 0x133c3498e27080e) (w 0x38fc1d88b7e880f 0xe047ae843706b2 0x13c26786931c96 0x17821d8c2c3052e)) (q (w 0x313411882831c5a 0xccc1318bf90bce 0x2154422881b10b6 0x29c21b87bf080e) (w 0x133c3498f5d1c4e 0xb0c14b876d009e 0x4ec79b40a78762 0x392c7ae80a7092e))) (q (q (w 0x1db416184cf0d26 0x2ed430040a7809e 0x29c35884370462 0x2e1a141c76d009e) (w 0x1f2c26785491baa 0x198c14183190286 0xa5414b86af0d62 0x13c161876d0022)) (q (w 0x137c7854283814e 0x13c053828313e2 0x13e161876d0022 0x29e69687a90d21) (w 0x15342298c8f1dc1 0x1f2c34942838022 0xf4c2f0429595de 0x213c7c888448763)))) (q (q (q (w 0x24ba1e9c8551096 0x101e49d88331f96 0x354c1318aeb1d59 0x32462e83d3080e) (w 0x29541ad84bb063a 0x1efc02780a70506 0x2df42d5876d086e 0x1caa1e9c2c3052e)) (q (w 0x1efc02783d30342 0x246c7e5891887a7 0x2132203c0771056 0x213c422881b0206) (w 0xcec62e840710aa 0x3241ad84bb07a6 0x13c0538283063a 0xb0c3b684370f7e))) (q (q (w 0x36ec71e40a7852e 0xc4418980a7067a 0x13e14b82c3009e 0x325a053c4cf0d25) (w 0x1db4027800f099e 0x40e6cc884e809f 0x31744d7813b062d 0x350c474428382fa)) (q (w 0x2a6c704893a8587 0x216c0818a6e8623 0x2154425884f108a 0x5f404289ae8627) (w 0xd6e8418d20862f 0x13c2a88903009d 0x13c24182ce809f 0xf4c1608e5687a7))))))) (q (q (q (q (q (q (w 0x3adc42742c1809e 0x821e9c07d0342 0x101e35a8bcf17aa 0x213a21bc9851a91) (w 0xa041e941a18342 0x10f447c838287a7 0x182447544538892 0x1cae1068e728907)) (q (w 0x2cca3b6c9970835 0x1db41c1471b8e36 0x18f631e89b28eef 0x352a3d4c0c913b1) (w 0x39e430382e90b8a 0xba65b483d30a96 0xb3a1e9c2c11c15 0x38425c404f809e))) (q (q (w 0x24622e2c39108de 0x212c0bd8e691996 0x181e064887111ee 0x2c32395c72b15c5) (w 0x2fa40e781d306de 0x176c58647bf9c82 0x13be00684ef0162 0xa5c165872b05a1)) (q (w 0x176c2cd90608bb7 0x13be14b84ef05a2 0x389414b81f905a1 0xa5c16582d1041a) (w 0x181c384801c8b37 0x1cc08b8ae3043e 0x6244b6871302f6 0xbbc1a7880b0e62)))) (q (q (q (w 0x7f40f7888505a6 0x39e4425887304c6 0x185403e892111ca 0x13bc17482b30c2e) (w 0x1adc2cd831d0192 0x7f62cd80e315a6 0x7f40ac80e30f7d 0x13c16441fd8b36)) (q (w 0xbbe3058410809f 0x1046687846b0ee9 0xd5a2cdcfc918b9 0x1f8a303c27b05ea) (w 0xf441288450302 0xbe338802e807b 0x3b8a263c4c72111 0x153450b47098a9e))) (q (q (w 0x1dd62a68c108e57 0xe2a3e7c65d0c91 0x39c388438b886a 0x114e22184528e23) (w 0x2f0a303c1b30c0d 0x18242c947db8702 0x1efe0ac87be8b27 0x34123eec61719cd)) (q (w 0x28f483d4815a0fa 0x20b628790da9053 0x14b21f4c37d07d1 0x186402c452d801a) (w 0x42617b810880b3 0x9da27fc55109fd 0x186428c427783c2 0x18662a48de88a33))))) (q (q (q (q (w 0x2a6241ac54915b1 0x16dc33448678692 0x1d661bf87588cd3 0x11d2346c68d166d) (w 0x152c356423f847e 0x16942528b7888eb 0x16ec0f782f1059e 0x1662a780588a97)) (q (w 0x348a2a7c6091ba1 0xe043ac46ad8a9a 0x1a361c8868c8eb3 0x17ba35fc5470d7d) (w 0x135c54245ef8a16 0x21f617a800890db 0x205243fc14320ed 0x34841c88005160a))) (q (q (w 0x2efc20b48879a4a 0x1904257489d92d6 0x22a60d88574913f 0xa0403e80770341) (w 0x2da20d0c2e916d2 0x253a0d0c1a10a92 0x257441b893317ce 0xba60078ffe8503)) (q (w 0xf72455cce51281 0xca432643dd87ea 0x21a632f88688653 0x230e8088fdf101d) (w 0x236e4278b4b10b1 0x18e44ef87790aae 0x214c1df830509e2 0x213c40d850d1096)))) (q (q (q (w 0x308446d44f1909a 0x22b246dc84f1b3a 0x2a842d5884513c6 0xedc42a88431662) (w 0x3c0c2f3831d0aae 0x206c286865d1676 0x1df452987830e76 0x284c10f8ae28aaf)) (q (w 0xefc456c5cf022e 0xac72f90630c72 0x213c40d850d1096 0x23ae52c89df109a) (w 0x19bc42281a11081 0x23c6358831d1d9e 0x418c1df88ad1085 0x23ac2fb885309e2))) (q (q (w 0x155c42c88f10bce 0x1de439d89df14b2 0x143442588db0f06 0x13c6426884f1036) (w 0x284c0d08f711089 0x210a2abc50d10b2 0x1a4c1db849b1d82 0x16b45d382d30ca2)) (q (w 0x1524427850d0c4e 0x2114199854d109a 0xc021dbc81b0342 0x1cec5038b1b1836) (w 0x215224dc7830ef6 0x12ec24d8d9d16b6 0x6844228333076e 0x216c2ab850d1096)))))) (q (q (q (q (q (w 0x1544808840709e2 0x21342a4884f1036 0x1a3a1dbc7fd0a9a 0x367432888551b92) (w 0xccc16c849b0ae6 0x371c16d449b9082 0x36742b08855083a 0x14341db849b108a)) (q (w 0x13c442d85571096 0x206c2a89011080e 0x15344268549109e 0x19446c5449b8ffa) (w 0x1dac090868f0772 0x28e442990630aba 0x1dec4ef8a53140e 0x130c24d87790efa))) (q (q (w 0x212c42886350976 0x13c442d85570a1a 0x206c2a89011080e 0x15344268549109e) (w 0x18ba24dc3b70ffa 0x179c62688451b8e 0xafa180c69b0602 0x169c00181e301a2)) (q (w 0x128416982890eca 0x1a3c348864d08c2 0x116c180865108f6 0x1dac2ae81210246) (w 0x277c5298a070c56 0x1df43bd88530e42 0x189c51c87830ef2 0x155c1db88410936)))) (q (q (q (w 0x404428684f110b6 0x1ff4426884f1036 0x18d4423883b1096 0x15242a685510d6a) (w 0x16dc3ee4003880e 0x9cc77740d185d2 0x154450042738d6a 0x1f41748b4500ee)) (q (w 0x15442a688a301a2 0x37cc5a986050056 0x1ad41c085510a9a 0x203406788b88057) (w 0x37c63a8ff481a3 0x41d215fc8a316a6 0x28847fc8c171486 0x5f40d38a55020e))) (q (q (w 0xbfc088810f007e 0x340578ce103d6 0x1144db82bf1a1a 0xa245e3837f0d6a) (w 0x125c2a488a3111a 0x153401584650c92 0x408c804410796a6 0x1de45178a012162)) (q (w 0x3fe20d3cfe91646 0x3fd217fcfe90a16 0xfc2180cf6f0bba 0x18c5108ff91bee) (w 0xbfc0d383010386 0x418405784b5070a 0x154468682dd001a 0x22345e38381080e))))) (q (q (q (q (w 0x125c32885491146 0x153401584650c92 0x18e0838fb116a6 0x5340a4804d02e9) (w 0x344c6e783028293 0x7d416386b51386 0xc061a1816e8387 0x2fac1928c170f19)) (q (w 0x1f47b385490a76 0x228c0e185511f62 0x70e031810716a6 0x234417382251379) (w 0x14ec7b3850b101a 0xc0a1dbcf3f0206 0xb1c1298d13042e 0xedc03e89c303ea))) (q (q (w 0x41c03181c31e52 0x15242a685510d6a 0x223414488a316a6 0x40b46bb40638056) (w 0x164c1ef81a72022 0x154417f8ff50342 0x153401585491146 0x2bc25a838516a6)) (q (w 0x223403181a11a1a 0x37c2083cbc708ca 0x1146ac8ff5046e 0x684686800d020e) (w 0x2d4c2a486b500c6 0x18e01584651146 0x2f92083c1a11445 0xafc398880f0e22)))) (q (q (q (w 0xc941858a230e46 0x24fc097810711d2 0x213c4a0892911a6 0x228c446828900c6) (w 0x18e5a9854d0a92 0xa5c2a488a31445 0x3a083c88d00c6 0x1ad42f7900904e6)) (q (w 0x70e85885511402 0x356c1f883331441 0x70c18e8251138e 0xa6c14b86b51ff2) (w 0x26dc7f489b10456 0x153401588a306f6 0x2d4c4468063052e 0xce456d41c3820e))) (q (q (w 0xafe0be8fb12022 0xe5c2d480270969 0x7ec10585dc858f 0x168c2db800e876f) (w 0x345c1c281a7076e 0xbfc15f82c71362 0xa5c08381c3008a 0x2234451802b00c6)) (q (w 0xdec2328bc716a6 0x15242a685510d6a 0x345c0f58ff48057 0x1ad45db84a70b52) (w 0x1f12031c2970056 0x70e35a81079b66 0x168a163c6b516b9 0x17f43e285b71f46)))))))) (q (q (q (q (q (q (w 0xb1c0d382ff8d6a 0xe141b5838d0706 0x154435a81c31a2e 0xa5c15f802b0a9a) (w 0x139468e41c380c6 0x1ad416382e90706 0xa5c015854d0aa2 0xe345c084b4858f)) (q (w 0x1ad436783830c8a 0x19bc401437b880e 0x316446043b7902e 0x19bc45b88bf1172) (w 0xcf44e3447b898a 0x24cc2868837092f 0xedc05e807d08f6 0xdec1be8991070a))) (q (q (w 0x3942a685510d6a 0xe0a1bdc29b052e 0xb1c1bd8c8105fe 0x18c14b82bf0056) (w 0xdac0a340638386 0x1524031837706de 0xa6c14b80e50056 0x3b607687c480c7)) (q (w 0x41c022406380c6 0x18e2a486b500c6 0x41e3ee82171be1 0x21ec3e28f3d0456) (w 0x1544031884f1236 0x1f12031c29b0a92 0x18c1cb85a903e2 0x84471140638d6a)))) (q (q (q (w 0x129c2d081478b52 0x1ad403181c38c9e 0x216c65a884480c7 0x233a163c84d1086) (w 0xbfe4258919025e 0x70a1bdc12f1c21 0x39542d441c38d6a 0x1ad423784a7053a)) (q (w 0xb3a23dc1c300c6 0x1f141ef81ef043a 0xa7a10ec1c30d6a 0x177a083c237020e) (w 0x1f140838ed31b9e 0x1ad42d1865d213e 0x874686800d0aa2 0x11ec32481c300c6))) (q (q (w 0x8cc3738106846f 0x197411b87c503d6 0x34324854d0aa2 0x18c23d821d1a1a) (w 0x3b45db40638386 0xac0e1847b00c6 0x5f46c28fb08057 0x18c6c2878a80c7)) (q (w 0x2a240a6406382fa 0x41e1058b8a81db 0x249c7df81db1241 0x23dc48e891b123e) (w 0x536189807717d6 0x14fa0e1cdbf1269 0x2a5a0aac15d02aa 0x2714031421d8d6a))))) (q (q (q (q (w 0x388c108820b041a 0x37c73840638a92 0x3172119c549008a 0x23ca11bc17d02e2) (w 0x9bc6a5416782ce 0x11141d4845088f7 0xdac31786330bfa 0x126e03b8a0088a3)) (q (w 0xefc2f7834d1649 0x3fe450090b10a16 0xd3651090091fd2 0x246a253c5810055) (w 0x33c7f044b58b16 0x139642588b71016 0x13c62a488c30005 0x172a29fc2b916e5))) (q (q (w 0x3fa450090b1077e 0x15761a68a228aaf 0x1e722c5c3250b79 0x206470980cf1136) (w 0x24d446388df12a2 0x155a2d0d055124e 0x1bc435887970bce 0x33c2de8977063a)) (q (w 0x3fa446e88c5025e 0x397c1128e128b53 0x16b6425884d1086 0x330c42a87d310b1) (w 0x1ff472f83250bde 0x216c0818843108a 0x1e4c425884d109e 0x215413687d88bbf)))) (q (q (q (w 0xb1e16385f7908a 0x7a2302ce210055 0x41020f4c2710d6a 0x2604225462f81b6) (w 0x6f626481bc8c8b 0xffc1a0815f1a7d 0x53436786ab0d5e 0x16c0ae808482bf)) (q (w 0x1abc22b84990682 0x57c2ee863308a2 0x169c250839703be 0x1f410d82190a76) (w 0x190c3238299145a 0x41c1688adf059e 0x101c2a685510d6a 0xac25381ef06e2))) (q (q (w 0x152430282330f26 0x202c173892482bb 0xc747f786c910ce 0x53435586af0bce) (w 0x1f43218eaf0a76 0x86c12982c9110a 0x169c2d585b7042e 0x57425184ad192e)) (q (w 0x1ad411981ef0f26 0x101c2a4854d0aa2 0x53601584a70c0a 0x1e720aec2471e79) (w 0x16b41128263056e 0x57472f88551086 0x15243c98cbf0afa 0x15442a6802b029a)))))) (w 0x13944b78bd682bb 0x32fc0ae89211016 0x15340a685490f26 0x5762a88d530aa2))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,1094497315467755550),(4,1376391),(7,1376395),(9,1376403),(11,657604719695413264),(14,91284746309640615218200616),(16,133605495619790),(17,7158178969948368552070),(21,16309305567),(23,1982519),(25,7674750846158937096327),(27,65289410570967669760229511),(30,105563586428961),(34,123160269013145),(36,827043686533867342118183862342),(39,1121499123901980838),(44,8080610766818475344011),(49,136904164302881),(51,1121520017173348512),(60,136351656599606),(62,1425454),(71,62871263855890825760309384),(74,239478555724302879372056982676053456799775627191435274),(76,56162195234510349339464749287590805529),(79,155186539079191546771280519075977541050402),(81,8929237563652204675229),(82,127242468005662085500534803),(83,136905574064312),(84,113262181335098),(85,136351657082959),(91,9003105606938687652022),(94,136353267761199),(95,940939013525403965817992208413),(98,96718677764131256539545629),(99,121506505072786),(104,8043600154838469697559),(107,16711950531),(108,58639654561377445085495434),(117,70426754796810164681179168),(118,71939757254718454420955282),(125,8670992132375961755799),(129,1135030266030170142),(131,100617193595030),(132,9187564047072457400489),(140,11806740428032691372064),(141,309519165923789313519502458912),(142,10551947467966604615705),(147,117570471193471488694116358),(149,117570471175457090184601610),(152,453138950417373309717425946650),(153,1121502421430042769),(154,136351656837136),(163,130857521922246),(164,544759510679549847462451773586),(165,1013426478418354370),(166,133605629624503),(170,601697498894816625139333111942),(171,1843246),(172,1094478076094898315),(174,73451098983152385451556911),(176,130854166061206),(179,1117015865776078881),(180,76473745663681218024734920),(187,1008906376451637281),(188,7084198277837396107289),(201,85772108693537),(203,1139547611231428777),(205,864776900026572833),(208,1581239),(210,702640713217089569),(211,337599989572068154609869039384343918198816),(222,136905506857129),(225,9298212975317508284491),(226,122058004938798),(228,2028404386284037923462673126735878),(229,309519165923793816569373777949),(230,873790146729820294),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(235,299613830707999702000601530415),(237,20771479611373918284407259527203119136),(238,14905419600110310195234),(239,873791246241448070),(240,1597608),(242,111234162421339913628229664),(243,8965959893570219638923),(244,1004398935513636999),(246,13826023471),(249,999919526887243932),(251,12282355862),(253,819750800968704134),(254,1094496767792570446),(255,50180385222982426264936842372453842978),(256,1621361843598065703),(260,36271648728984866989113378),(263,5131915129334377353029298560565280),(270,1004398935513809041),(276,2973983),(281,122607828803737),(282,128654538793098),(283,67707963330606158870315041),(285,86446239720617418101612566),(287,60486364449180741304786930597185806368),(293,11142342363015744405542),(295,9150449852305451974806),(301,120410483581133),(302,117269494144196338226946082),(313,132506117857449),(315,15973343400),(316,1982578),(318,1121528811319795872),(320,7018337719605312672548291732955167),(321,67707963330605608711839777),(322,1053962164874338334),(323,207),(327,11585073225236054728730),(329,11289920813158069854226),(330,9187568539678109270162),(334,102266796662930),(335,136353267761326),(336,16617236399593237087901235419493253126),(341,114859759342597481028821024),(343,517249969341432039186687935647780430217282),(344,128150416794022560659816468),(347,130868618297737561342558240),(349,37782879758955350617096239),(351,9150427333756015353889),(352,136901748514995),(353,8265006121920630620221),(355,41875550185329618827976338893521027102),(358,8302034751047320739985),(365,136905372598448),(366,1116998272919207993),(372,1058468522609983656),(373,123709555343520),(374,824255496415879217),(375,72845971941027068830597314),(383,981897980947316763),(384,623988277804297944960393756820),(387,105563586494497),(391,9298086840439994327101),(392,1080987069696835665),(393,41875550224953372672536320842586652702),(394,9298280542513911234771),(395,8265006132916753858593),(404,9003105598140916899991),(406,16242204894),(407,67132504457827065467285634022837059613),(408,7600900817820719300686),(419,999917878827737235),(421,9335174031209609765058),(422,343045836792542938628446520787315993624673),(429,133054799855755),(442,309519165923766780676683456544),(445,104576031409769848825667615),(451,179225227747334),(453,15101190345),(462,9298023790048297885727),(463,309514329630174497402702397472),(464,7674566196924947456136),(465,13578425000094364835885),(472,1062978718434410635),(475,136351656902680),(476,34458075608697675058839570),(478,12282355761),(480,130855911104678),(481,15571108047),(482,7343049349592778218679346689310730),(483,1121502420624613406),(489,1121499123901980847),(494,1053962173599563979),(495,124259780731049),(496,1053955576194228362),(497,1053962173263995018),(498,1053962173398212746),(500,122059280818311),(501,1121528812863414425),(502,118761148833927),(504,136351656935452),(505,14497210518),(508,1071985919098724522),(515,16309280989),(520,8966117539348588322966),(521,114363102478534),(522,136349643333656),(531,136904432869526),(536,1085484072456282306),(539,10588994101594923728925),(540,1012654900665982928595003195398),(541,1085498367181308111),(544,123314123386405014953541657),(546,1085484072456175761),(547,1089993170245787849),(549,7969714102104837218440),(553,1013426478417846350),(554,1080987069898670224),(556,594283158208390868036558078096),(560,1522279351851835410),(563,8929061901823307538601),(569,1089990970819895442),(570,626472923812699173613550977212),(571,297140067503942320619312709666),(573,927847637990056080),(575,136901480038553),(576,136905372663992),(577,1135044011470176432),(578,2535548817783202240660741470543901),(579,626472924476876547953024975017),(587,76473524082046261934661766),(589,1117005969499742239),(590,133606435135689),(595,16309379295),(596,34730016632954332886450009156426498184),(602,123159128162400),(606,36723858606824665919647665611294736520),(611,123709622419576),(620,819738705199775883),(621,8302034753245873905809),(622,1121515617918664857),(631,1094506113641406611),(632,1094497315467755553),(636,67103500542408130997485714),(639,972891331985752198),(640,626472924366164548418442690754),(641,1116971880478793759),(652,70730351783723065270460554),(662,70730351788226114403623059),(667,1071980969417171119),(668,8855365002462174257199),(669,8265145753304180457519),(670,12802288102178310799385),(671,96718677547955176427749399),(672,34156139337730741036646417),(677,136904365760681),(679,76171514199766513588027566),(682,1292583126337929242),(683,896343550477489550512547004514),(684,1085496717980950733),(685,133606435258566),(686,343045836792542938628667935767093289861218),(690,2535581007247682056356713288040480),(691,16712081603),(692,995415927595483293),(693,8191327261707489140888),(694,9335065933273478963345),(697,37783211921949166198521888),(703,23757471843),(705,16242262243),(706,80273610948675),(708,307042076882487431396084695084),(709,37781330205429360616488985),(710,107212048482320),(712,7674534665130150518817),(713,1135039612953567401),(714,1117005966950203423),(715,1121530462130987175),(717,626465367915641610839782539297),(719,7140032177226632345236223594078240),(720,2810212435535938036321318349044951741848879135),(724,189339731978161142344279531099185294525323403445133337),(726,896342038729865167671090602014),(727,1843375),(728,1621361843598065704),(730,1139547611097399465),(734,2398346975798534291481),(735,129207314809039),(737,34155991687204313848209440),(738,1094496769134747795),(740,8855419053355559501905),(742,11745419403),(747,122608499941545),(748,1004399485336018975),(749,1094477526070411414),(750,1135039612953428137),(751,41875611082085703941830634892862619678),(752,129758144315562),(753,1139547611231772854),(758,1094498968963309715),(759,589297241801150067164601507900),(760,309519165923766794971609792538),(761,8302034738949739716753),(762,13429788193594314162220),(763,1080969473349263390),(764,240188176272882659873069162527),(769,76171219038350535755956428),(770,16309280936),(771,869298093518168209),(774,9298240005718076661856),(777,129205167054897),(780,1013424279059447968),(782,999917876814225491),(783,1058466323049865370),(787,12987070831177367224352),(788,136905507037385),(789,12765628834750780792858),(790,66496823744058005826723980),(791,6789108968389117878408),(792,14898815007),(795,1013431975439179921),(796,4868357728522676066395152535781406),(798,940872213031940002235445379123),(799,10551785325185745502233),(802,61662374857708949526962312),(809,1004403328727646255),(810,136904097472662),(811,1004381887781003295),(812,1121515066686119990),(813,15053083660431359901748),(818,9335169527061636006076),(819,127555094233223),(820,9187573055919972819113),(825,213863065600054),(833,8006449931274043129885),(834,1020099166546597742856454406176),(835,1121529912979316941),(837,12802603372845937917984),(838,73451098956139033823330454),(849,856730678146122925657738149979),(850,139104932995265),(851,106390084321065885076414496),(852,9335065933272002535569),(854,1094495120471523532),(857,76473561182725834091962556),(860,14351864145614343323654),(861,37783101309053563100954672),(862,14499438098204019736582),(863,601709589555168014904558362769),(864,14315123789751604543522),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,279807093454649707523289243680),(869,927847086018904097),(870,3547451),(872,309519165923766780675810918429),(873,139104530112690),(874,1067475172176052429),(875,309519165923712737481087778833),(876,8191340768109532520587),(877,14462490561363849658374),(878,614085362026738720612035936390),(880,68010268694098697191440544),(881,3514649),(882,3547417),(884,122060287451271),(885,8781650099713622016207),(886,3547421),(887,3023135),(891,3514655),(892,3547423),(893,14647165183078376472610),(894,11806208973589243486237),(895,14499591248083033849922),(896,215512333041718),(897,224308426063926),(898,1080966727188471920),(899,1080964526017429616),(900,1085487920612253835),(901,3350823),(902,8855419042361449373723),(903,163425616307353245215308726278),(905,3383599),(906,1441249191900184632),(907,3481903),(908,3547439),(909,37781108803955435071840278),(911,3187043),(913,3383611),(914,8892402621749917139120),(917,120411020255379),(918,3350845),(919,80273610948709),(922,199027308986435),(925,3547457),(926,3187015),(927,1012669107979486760398422941730),(928,3219811),(929,14647165200672710262850),(930,3219787),(931,14942313105852063088706),(932,15052993570294320398402),(933,3318087),(934,96723215973969593341706272),(935,1094478076094898330),(936,70730351788226114403811475),(937,65289410557456870878118033),(938,129204361674891),(940,72543740504141109051113629),(942,3481935),(943,12359881541468409315402),(945,11843246592869267939359),(947,80273610948638),(950,1071978770998075590),(952,3514715),(954,133605428519114),(955,71939277576316096815349954),(959,3023201),(960,1080944184179867760),(962,702641815480746012),(963,1116972981198831736),(969,123158188458017),(970,75263934305752916883120273),(971,3416427),(972,3481963),(977,1053922586415644778),(979,8781650092566124880007),(980,45640528773177699329105946),(981,32644945066126123295170586),(982,1058467972183089291),(984,14899871951),(985,297140974714950986839901093940),(986,9335106467319728660618),(987,136905372745894),(988,8302034751047790600395),(989,1925345),(990,264946977058590268120166260767),(991,8965964399369407094918),(992,11585118278274758623261),(993,1032515439619671655611281924127),(994,1466536),(996,122059751022727),(997,1103514964244193426),(999,1139547611231699154),(1005,9335147007963584798933),(1023,684627416971264024),(1034,999917877820973194),(1038,122059884773511),(1039,123616834470152191827386402),(1044,8634076146574324023435),(1046,37782879876059936313393181),(1048,133603213631623),(1050,1013424825862111377),(1054,73449401725068868234485894),(1055,981896331680506002),(1070,309519165923789306921090285597),(1071,14899863633),(1073,819735405792378934),(1076,9187573042178359443655),(1077,864771402066083904),(1078,1121529912576123015),(1079,8633918497494601515146),(1081,927821796849270862),(1083,896344759624742151614636867626),(1085,1008886590141939808),(1086,106115288473735),(1087,986391134678147211),(1088,34156139261156903793066016),(1090,1094477526137757862),(1091,8338928236996119150766),(1092,133605831188693),(1096,16912810108),(1098,121510599155912),(1102,71939831023677053624467650),(1103,9039999095636601012422),(1104,1094496769738727571),(1105,136905506963669),(1106,8966117539350199099539),(1107,8892402627796627038377),(1108,8302034753247350628509),(1109,9298028296396704841807),(1121,1008892088638775327),(1150,136902486646953),(1153,1818831),(1185,1080977166776803358),(1199,133605361385670),(1202,12322934001327489499206),(1203,9298253519816232632522),(1204,121510599205058),(1206,3383583),(1207,2629919),(1209,121510196502728),(1211,10551947470165694996502),(1212,708176663915671775896394014742),(1213,1121529914053107925),(1214,8264979067335235330075),(1215,8892402627796627103889),(1216,119310703411353),(1217,12986944725439260139551),(1218,2892063),(1219,1080943081916342302),(1220,594245071879327059109264850984),(1221,34155991763778153507848224),(1222,1058466873409683663),(1223,100617260548153),(1224,9150666055327558467782),(1225,119311240405195),(1226,8781650097514263208134),(1229,954878033860771985),(1230,7822351843989569159307),(1231,129205167055014),(1233,1071978770998018129),(1234,11806425149669892284448),(1235,14899036190),(1236,8855301932278463569979),(1239,123158188392481),(1240,8965991420966902775942),(1241,14020088509750865256508),(1242,16643940382),(1244,36574175444396339576037408),(1245,309504657079788838461712367642),(1246,309514328670813196232205615135),(1247,122059885043847),(1248,8302021228151058964634),(1249,127558516924591),(1252,3121505),(1253,1715924790516776992),(1255,3514721),(1256,2892097),(1257,1445708812874547232),(1258,1085473625417785504),(1259,138554573168861),(1260,29319845686869884500394006),(1261,136904365695145),(1262,707150362641645626),(1263,3383643),(1264,2892123),(1266,3416379),(1268,44131105699797611298676765),(1269,1134987379708313724),(1271,13960339658),(1272,1139534415615557826),(1273,15973810371),(1274,101167352062102),(1275,10552217703737335218207),(1276,107214867234971),(1277,122060556427459),(1278,1414228693312036890),(1279,623997044324437722125168877713),(1280,136353267761230),(1281,100617260753046),(1282,1139532216458084546),(1283,3416445),(1284,29319698112943136233275424),(1286,14315123807345938333762),(1287,133606502392010),(1288,16643448862),(1289,16644489246),(1290,103366643826827),(1293,1071980970021150855),(1294,14899765398),(1295,136355683762240),(1296,136352328237120),(1297,136354475720800),(1299,139104933011624),(1300,133606502391978),(1301,1843407),(1303,3383631),(1305,3416411),(1306,1704143),(1307,1139547611231748312),(1310,990912328639307915),(1311,127556637876399),(1312,12282355882),(1313,1134992872366907451),(1314,8966117539901095518355),(1317,122060086124691),(1319,1085498366644265136),(1320,594283158208390865837534789776),(1321,3481969),(1322,1135030266030686301),(1323,1117025764602822863),(1324,3383659),(1325,11585037196439035699226),(1327,130853629116465),(1328,6494024117452704669832),(1329,1008926176184057889),(1330,999917877821104281),(1331,842273746773524627),(1332,1071984268556034183),(1334,65289669010057027776749704),(1341,1445688469694529562),(1342,9150639005139001606187),(1344,6863008486290155315225),(1346,133605361385607),(1347,8781708647057862475915),(1349,129207314800838),(1350,123154966773807),(1351,8966117539901095764115),(1353,109411771653779054783848495),(1354,7121204408759574691976),(1355,1071952929924366481),(1358,122060489121946),(1359,1085491220020134095),(1362,14020088508102268911676),(1363,136905573990505),(1364,123708951306390),(1365,133605361270938),(1366,13577366650333239574576),(1367,1695946),(1368,1013431426891849922),(1369,7084252354570109820987),(1370,122059884912775),(1371,999920627405652118),(1372,999920627405693078),(1373,927825089276403736),(1374,1103501219409232066),(1375,123709622419650),(1376,115462613680263),(1377,1121520016837673154),(1378,57491443542417847953778846112267059206),(1379,1794255),(1380,9298280542513307254996),(1381,1013431426891710658),(1382,8781650092566124912779),(1384,136903694032953),(1385,1974494),(1386,999912930287337647),(1387,136355885326525),(1389,9150454358654328242328),(1390,1085491219483205826),(1391,1094477526070509718),(1392,1013431976446238880),(1393,1094477526070542490),(1394,1013431976714641568),(1395,139104060407869),(1396,8191345281055680061597),(1397,29319845722916825407553568),(1398,8781650092015765119115),(1399,1089990971155439762),(1400,29319698112917294823981078),(1401,1094496769940324502),(1402,15772278923),(1403,136905573990569),(1404,122059885191318),(1405,819734300642893855),(1406,819750799357165599),(1407,995408229403074696),(1409,8043645193034236928064),(1410,14564360399),(1411,130857051955366),(1412,999919527894032538),(1415,27808651491856696322809878),(1416,8302034753246612430993),(1417,1292566082363932698),(1418,1121520017173266582),(1419,70730351792736862400528588),(1420,1071978770997059659),(1421,11806479192865420607517),(1425,871584749913088801011032358944),(1426,13356005721448725102666),(1428,106115489833113),(1429,1013429226861772953),(1433,10551803340134145040406),(1435,14094557334),(1436,12765709902292852490266),(1437,1139547611231781084),(1439,29319845736440270149648410),(1441,15772401871),(1443,13892804755),(1444,12987052816778052313120),(1446,133606435012778),(1448,9187577545775973195927),(1449,139104530219221),(1450,1950141653927059482),(1455,136349642842136),(1456,1562802403186180128),(1457,76171182144862937690120394),(1458,1589788262728417302),(1459,13355929156955920621615),(1461,122060287918215),(1463,34156139369260889183813712),(1465,11806479192865622130720),(1467,7674768860558251925640),(1469,111225344855148633803726895),(1470,1135044011537268920),(1471,136904298954960),(1472,9150666055327558607046),(1473,16175161566),(1474,1067476821644869837),(1476,1089993170245845193),(1479,1925342),(1480,1121527164267331753),(1481,36271648728982117673140258),(1483,8929296112644034846889),(1485,869290946692645017),(1486,8855491110951476633678),(1488,136905574195416),(1490,1855536378965262368),(1491,37783211944481459865616416),(1492,94904624852840169098043423),(1493,37783211944482009621430304),(1494,1058469622188753101),(1496,12765561280205473407007),(1497,614085967522756282893936935095),(1499,9298276039463033012434),(1501,8191340772507713495179),(1502,73752592536779443454320793),(1504,73450582469827917707165878),(1506,136905573720233),(1507,133605831155925),(1508,7708226831593123118503808989888592),(1509,136905372827856),(1510,63169953139549035506647062),(1513,14497235151),(1515,96718234826095207838384153),(1520,4612172457219889520669),(1521,1121529914053034197),(1523,104576695564619044209549341),(1525,113262180384815),(1526,29319845722916825340444701),(1527,9187564040474582171816),(1528,109412398870107956041179215),(1529,34155991763780352463994912),(1530,2312442300053332916468614301057042),(1531,1013431975707648145),(1533,11806353092076122865689),(1534,1071952929722081323),(1537,1053945679448522926),(1539,1094493470600011923),(1540,1059731987518848873676346228762),(1541,37783101309053012942479389),(1543,1139540462862344379),(1546,4612208486017445355549),(1548,1139544862318362829),(1550,309519165923766794971811274812),(1551,75264192578196443430985902),(1553,71939388301819284595196098),(1554,19647258430245742634549270),(1556,1139544860908806301),(1557,76473745582605978566148256),(1559,596759038582105025218346549442),(1560,1139516821147566234),(1564,1445724207648178236),(1565,13577366650333239771216),(1566,123709823844512),(1568,15772426447),(1569,1117024664621359281),(1571,34155991687204313848217632),(1574,1080992561818869790),(1575,1878069771875745884),(1576,9150679567226556186822),(1577,122060287426695),(1578,9335115471767922434203),(1579,1117015867789942880),(1581,2028448958170856153064497570111506),(1582,123158188490785),(1584,116009685147786),(1585,1139532215182966941),(1586,65289853400915678606860424),(1589,1139544310682984601),(1590,57128644878783260614418486),(1592,70427898814747242860322966),(1593,12323893258702270578760),(1594,100616656593046),(1596,14020088509751939129436),(1597,122060286877767),(1598,123708346933398),(1599,8929224050653963911366),(1600,16175087817),(1601,1558361475721682970),(1602,1121502421832769696),(1603,133606837936329),(1604,1071978770998018198),(1606,1121530463204958401),(1607,136903761952962),(1608,122060287697031),(1610,9298280542513307295960),(1611,136903694672041),(1612,1116992773347090489),(1613,9298280542513911275736),(1615,65288746528717261354746001),(1616,684613670324084766),(1617,1121523865061171353),(1619,8597182656225532633238),(1620,1121518367502950553),(1621,11806479192865622065184),(1622,11621863147636018077725),(1623,1058448728716075162),(1625,124826203070194478018682959),(1626,309514329630138468605683433504),(1627,124806986326186),(1629,4827792908710909829262290019557514),(1631,113261911916591),(1634,819750794995089439),(1635,123615100291544634567647238),(1637,122407096840658888262115334),(1638,1013431425616593053),(1640,11806208973589042167833),(1641,12215189558),(1642,927841582420582417),(1643,71031845175181499461410955),(1644,132502896590993),(1645,309514329630138468605683425297),(1646,133606435135701),(1647,8892402629996925550791),(1648,8781704123664878059658),(1649,1085498363825406097),(1652,589330189051624733917589323914),(1653,1589821252104241226),(1655,1135013219238289532),(1656,12282364079),(1657,869287647553724561),(1659,601707171482019217629267410998),(1662,14056981969858187427872),(1663,106115288473654),(1664,123155772473377),(1665,114363102478471),(1667,133605360877718),(1668,19647258443765338347929626),(1669,873796744135131270),(1670,8966135548799832473746),(1671,133605831172274),(1672,8966135553747634798738),(1673,101167352111254),(1674,8781523973630522900614),(1675,8781668101465398689926),(1677,1089990970483851399),(1680,15168299174),(1682,1017927327454445702),(1684,1695894),(1689,8302030243599805333661),(1691,1121530463943221474),(1693,9664323631),(1695,13825605679),(1698,106114214731921),(1699,927843788289327131),(1700,12987070831177165439005),(1701,13825851536),(1704,9298240007917839073450),(1705,113262583087151),(1710,12483625018),(1712,130853696299176),(1713,1376286),(1714,12886278208),(1715,1135043461848514738),(1718,1094505567106941094),(1720,122607359090854),(1721,130854300278953),(1723,123155504037921),(1724,9150566928848098377817),(1725,9335174016363987919017),(1726,12322906976431257542726),(1727,70730351788228314701971594),(1729,133056477839526),(1732,1139547611231781052),(1734,1139547607406141609),(1735,1058448728514551943),(1738,8191327261707488919698),(1739,1013426478418247825),(1740,1135026959375114270),(1741,8191345281055142944907),(1742,12987016787981905813536),(1743,9298140900131283918875),(1747,136905372827824),(1749,579423948580465087757011222722),(1751,12214755358),(1752,16241836062),(1754,76473745668184817652146370),(1755,120410617364630),(1756,102816686727315),(1758,1080981022584717456),(1761,15772401839),(1762,941344690761965702),(1765,11275567132),(1772,1818799),(1773,1121502422637977753),(1774,896308694488260742),(1776,8855364996965891448886),(1777,869294795520090166),(1778,100067236249654),(1779,68010268698602847044386976),(1781,927841588460568607),(1782,12987016787981637378080),(1783,9335115471768258035868),(1784,96768768688297),(1786,1135030261869674529),(1791,1012654900665982928595003260938),(1792,684626313499369496),(1793,9150666055327558205606),(1794,869283245211238416),(1797,101167352135855),(1802,15101288623),(1803,1134992876326101017),(1804,101167352135833),(1805,9298276039463032807607),(1806,1094477526137757865),(1808,1859752),(1809,1376423),(1812,9150566931049000927325),(1813,1121502422705234089),(1815,15101190319),(1817,134156727894235),(1818,1080949682677350433),(1819,130856783569091),(1821,76171182144862937354420394),(1824,1094478076094898346),(1825,1094477526137757831),(1827,102816619552907),(1830,1080943078694838302),(1831,698140964632444958),(1832,1071957328373555345),(1836,83572548034584),(1837,1013416031379914905),(1839,16308322334),(1840,7651278878),(1841,68010268644552503817666713),(1842,136904432885943),(1843,68010268694086599878844561),(1844,133605361016971),(1845,557140121142056533440534798534),(1846,11275534360),(1849,1401000),(1851,14966014030),(1852,13825802318),(1853,981870484633411611),(1855,12215189619),(1856,264946977058585753522872246294),(1858,9187564040474582122543),(1860,119859318161564),(1861,119858982183002),(1862,123157517066336),(1863,15033761888),(1865,79170139185182),(1866,16644980918),(1867,85768014356507),(1871,11275468816),(1873,279806791223248854758038175773),(1875,133606300934345),(1876,133605361328329),(1877,133606300934298),(1878,1008919572671488031),(1879,123159127523375),(1880,11806425149670160719904),(1881,11806208974138932191257),(1882,136903694753961),(1884,119857236893723),(1886,138555110088899),(1892,1957934),(1894,122408351372412926619615298),(1896,837770698042949747),(1898,1288112508703596570),(1899,12987485162342346924063),(1901,106390084321065885076029457),(1902,8781704123664877830279),(1903,1818670),(1906,1121530462734844057),(1907,16175055023),(1908,1013428677307007121),(1909,68010268680575800996765841),(1910,9150666048727602815144),(1912,68010268680585698883141777),(1913,75263934305757314929655965),(1914,8302012229201295851673),(1915,309514329630138465305336471574),(1916,68010268698602297624223938),(1919,1013430877135978650),(1920,68010194893609404044935313),(1921,1139547611231649980),(1922,86742825904327642453377050),(1929,111612712575115),(1930,63145348290970494991996903881989120026),(1933,66497856761726133561598091),(1934,13577348635934797013040),(1935,13577348638134156230704),(1938,9335065932723253690513),(1941,927847080649809937),(1942,11677196305),(1944,1135020364116910111),(1945,927827288299659292),(1946,123159127916640),(1950,11677589535),(1952,1121524412534620214),(1953,85767208951836),(1954,113262583988288),(1955,1080943082922696735),(1956,623994324130717167960246534278),(1957,9298240005716868702286),(1958,1121515067424555062),(1969,83568185696280),(1970,1080977167783157791),(1975,132503165083793),(1977,113260972335135),(1980,7158165463545855164550),(1985,279807093454708262015361998880),(1986,91281500304216125042147366),(1988,104576695564622343550132250),(1989,9298140877039728304144),(1990,940910601039015841510602686524),(1991,92365486563353),(1998,8043708243427744768027),(1999,122059884650519),(2002,129357461045743320324898842),(2003,6863008500583537827867),(2004,7674750846159474008204),(2005,66498483964537087903039633),(2006,623988277804297944960393756812),(2007,66196547657538609962229900),(2009,63171945428472179177283610),(2011,8080601732130087682126),(2012,1117005968963469343),(2013,136903023337550),(2015,1008919579114192929),(2016,136355548913776),(2018,16711606425),(2019,113261979951182),(2020,9335052420824926757018),(2021,3579078226246335963158),(2028,13825802287),(2029,128649974636591),(2032,708167596529302768272017711126),(2036,136354073067610),(2037,16712016099),(2038,136351924568119),(2039,131955220676655),(2040,9335174031211019190460),(2041,8855491099955487432747),(2044,138555109589116),(2046,136351925583930),(2051,83569393803297),(2052,136355549462640),(2053,14631108698),(2055,927847080649941023),(2056,85772108308513),(2058,15827815375332908326944),(2061,14966653006),(2064,9298086840441269624910),(2066,136355683876942),(2068,1121502421430018193),(2073,13614206068893428342816),(2077,708167595791243854139286085654),(2078,9150593986187239162008),(2079,124806851911818),(2081,84122505715849),(2082,14698537099),(2083,122059884773465),(2084,856725237389638869256136818714),(2085,7084207325725359611937),(2086,136349106462736),(2087,120410416005267),(2090,9298212957725321977899),(2092,1058470720894853271),(2093,37783396411922745173434400),(2095,72846562281876172924567746),(2096,133605830647955),(2097,104580717400684026562592794),(2098,864783493941698591),(2099,8892389111500119351435),(2102,1094495118256455827),(2104,130854300278950),(2108,133605830877331),(2110,14899937475),(2111,7453326872378002735243),(2114,133605160034511),(2115,15101272271),(2118,73450877617735296687448270),(2119,8191327261708763971719),(2120,114852565058373786924490781),(2123,75264192533143952200892568),(2126,1661864000654606384),(2127,133603750527158),(2128,1414215499172503602),(2136,136355146809450),(2138,12765561280206010277919),(2139,27808651527885493341773846),(2148,1053965470992777249),(2153,95664692748331),(2161,7707909931336695836263705259753531),(2167,878307482668359705),(2170,1974497),(2174,864770298594459679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x288425d85bb0d2d 0x33c211812f15e2 0x239c47788071192 0x1e4c42288e91162) (w 0x23f4250869682bf 0x16a41a642c98b76 0xb3e5af8a230cde 0xb3c0358a970fbd)) (q (w 0x7ac6b9879302be 0x35cc1648a011426 0x154435a815d00fa 0x15f420385490a9a) (w 0x53401584a70c0a 0x94c138813482bb 0x4d65098a0100d6 0x4d20afca97135d))) (q (q (w 0x1146b981eb0592 0x15242a886b502ba 0x57a09ac14d0c0a 0x5760f585490d6a) (w 0x57e30281eb1ae1 0x44c08881550381 0x169c33384ad0942 0x57c10b821504e2)) (q (w 0x4d41b885490d6a 0x446015860503d6 0x35f20aac6b50ab9 0x28048588fe9145e) (w 0x69c581874d0e62 0xe140aa84971e6a 0x95c10b85a70cce 0x5342be854d0d6a)))) (q (q (q (w 0x129c0ae81eb026a 0x44401583710c0a 0x94c2a885490622 0x44630281eb0d6a) (w 0x44430281eb0439 0x18140f586b520e2 0x44483882c88223 0x44630286b503d6)) (q (w 0xc4c16c833d041d 0x55642080030ffa 0x3c0c18c821f10ed 0x69e285892682bb) (w 0x57418e833d1f1a 0x4740bd882b022e 0x28044b68a59140e 0x2f5c06787310e66))) (q (q (w 0x212c48c88b71016 0x1dc211815482bb 0x101c2a6826302ba 0x15247578d530f26) (w 0x11403e8fef0aa2 0x15242a881350222 0x534253802b0afa 0x30a433084448223)) (q (w 0x9fc00185dd0c66 0x154435a8d3f00ee 0x152402285b7080e 0xdc4088827300fa) (w 0x4d630284a70056 0x293a0aac6431805 0x121c2da81690cd2 0x101c35a80ab037a))))) (q (q (q (q (w 0x18141b8811104e6 0x177a055c02b029a 0x1ad409a80ab00ee 0x1524022854d0aa2) (w 0x1814088827300fa 0x11140de8a008157 0x1a43f4827f0c66 0x9cc03e80ab1096)) (q (w 0x1ad40a681110b6e 0x181401583710aa2 0x44679e8a008157 0x15441398a130342) (w 0xdc430281090342 0x42605586b50056 0x1524022826f02bd 0xa7a09ac6050156))) (q (q (w 0x4420a6c1a11e06 0x53419f8003032e 0x181420385510bae 0xe09a80ab0342) (w 0xd145d390290cad 0x169c1058359063a 0x1a4425d84a10ca2 0x4442dd8eb505ee)) (q (w 0x3abc0d086b50b42 0x15442a6854900fa 0x284c8148e928223 0x1544088884b0c72) (w 0x4d4084857d0a9a 0x18142eb807d0342 0xc05585490056 0x21542f7885a8223)))) (q (q (q (w 0x212c426884f1cbe 0x288c0c583b6829b 0x40a41ae831d029a 0x5f46bb84f104f6) (w 0x4242a886b50222 0x181405581a1026a 0x446001854d0a92 0x16ec17b81550d21)) (q (w 0x20bc19c8a231c56 0x24e449d89410396 0x6842be89291236 0x29545d58f30829b) (w 0x300c031831d0672 0x194432185a700fa 0x1a4425d84a10592 0x1ad42dd8eb505ee))) (q (q (w 0x4240018111029a 0x152401586050156 0x42c2031c5510a9a 0x1a8c2ab90090bd2) (w 0x3fa43bc89df14b2 0x3fa20aaca551646 0x40248588ff91966 0x6b42cf8a010ef2)) (q (w 0xafc0aa833915b6 0x15f42a8814d00c6 0x2ac0d081350212 0x15342a486050056) (w 0x2f22031c1110006 0x1e943e3856102fa 0x2fc43cd8a59139e 0x250c42a885b0206)))))) (q (q (q (q (q (w 0x212c426884f1cbe 0x15f42a6855100c6 0xac00181090156 0xe01585810a92) (w 0x2e2015c58b11d1 0xccc46f406381b6 0x5ba055ca431046 0x69c48c40b98292)) (q (w 0x18842118f4a8213 0x39cc2f241118c4a 0x5261eb86d8826b 0x5362468969185d) (w 0x1fb20aac26300f9 0x66c41788e90332 0x23bc21188e482bb 0x5a621188d882bf))) (q (q (w 0x342c05681d30c9d 0x2dac1ed84b309fa 0x5be001877508d6 0x1a8415582430d81) (w 0x65e1a983510406 0x6663fe82e710b1 0x12ca0cdc2d31c32 0x417a0d3cb6b1c9e)) (q (w 0x358a0dec60b0712 0x4fc4e041c184e2 0x3bcc22487948397 0x294c78e834e841f) (w 0x8763e887cd0e76 0x90e6cb844d0eb1 0x14d42b68ae51579 0x2afc21e824284df)))) (q (q (q (w 0x1712121cbf70c32 0x122461142738006 0xa7e30a839117a6 0x10d44b4897317a5) (w 0x18541c88aaf0832 0xb260018849057f 0x147428d84cd0d59 0x212416480211596)) (q (w 0x18240a68c9a8593 0xbcc65342cf8b66 0x2a944d3431381be 0xc1c08c8733140e) (w 0x133c64a85490626 0x141416482cf10aa 0x206c0d088450666 0x21244f8885b199a))) (q (q (w 0xc15f8020859f 0x2b2c16789b510ae 0x52c4f742bf9092 0x36c2167c48912e6) (w 0x3b9215fc2bf0592 0x27a43c2431385e6 0x2c00880151092 0xd162a4907c8683)) (q (w 0x208a1a6c14b1469 0x39ec468811f1d2e 0x7866a281e0869f 0x23921acc65d15ed) (w 0x247a1aec82b0646 0x6846694407844a 0x22c40c687de889b 0x115e7d388b888a3))))) (q (q (q (q (w 0x13a1acc359144d 0x60c419448783de 0x4274311449790aa 0x11d656184748933) (w 0x2e22253c2630c45 0xa945fa44e5957e 0xd441a9823d012e 0x1bb439d815302a2)) (q (w 0x5465558020812f 0x48411c82490e1d 0x173c556801f0246 0x29645298d7d0c56) (w 0x1de43be8a2f13be 0x1fcc18885e91b3a 0x1fb428b840b0fca 0x1fb43f98ea3077e))) (q (q (w 0x9e40018ad31a02 0x6843ef814f0ce2 0xc03387f6803f 0x13a4205866f0042) (w 0x19e00f81a10fbe 0x1fd2090c00315a5 0x6843ef867100ce 0x47c29e8be680cf)) (q (w 0x19c0db87d90faa 0x7e0d087df003e 0x1fdc33d803d1635 0x1f52033c7e3029e) (w 0x25c0ca815d0626 0x1f8c0a787ef0566 0xad438a8da6812f 0x18ec03380970fbe)))) (q (q (q (w 0x1f1c3e0869f0ca2 0x277c3f9873b0d9a 0x18ac2f885e70ee6 0xefc416812517c2) (w 0x7c3f183330a1e 0x369c1ff82da803f 0x25e33e820080cf 0x48e14c80ad1405)) (q (w 0x1bf20a9c58120c1 0x12ca0aec32314f6 0x65600184650996 0xe3424e8815160d) (w 0x80630785810006 0xa8211ec5931c41 0x183c6b64299874a 0xa9631b8aca8543))) (q (q (w 0x1784118903f084d 0xc463078b6313ae 0x1edc6d3820b17dd 0x109e22888408627) (w 0xe44228c3d915a9 0x12741c144f189fe 0x1854534449d99ba 0x155e09784f28a7b)) (q (w 0x14f22aec6151435 0x1a3468d453d8b66 0x142a8903f18a6 0x14f4563855d03f2) (w 0x2dcc4b789768a7b 0x167e131898a8adb 0x15e22d0c0e31581 0x152401e817d106a))))))) (q (q (q (q (q (q (w 0x16a662e830709a2 0x16de0d0830701be 0x171643581830f09 0x175e2a386370dc1) (w 0x380a2eec5490d51 0x37b210dc5a30436 0x15d22d1c9a513a2 0x32322efc5771dea)) (q (w 0x1b5c42245e19fd6 0x2b5c18c45e590aa 0xc27e8d0d1c66 0xeec557431988d6) (w 0x9e40018b8e8bdf 0x1ada310c6710c0b 0x227c64046338006 0xc30183830752))) (q (q (w 0x28dc1c186290c12 0x19c6478be31742 0x1eda301c5b30ace 0x9e231cce231c42) (w 0x190e33881218242 0x26ea324c3251e09 0x19244bb82bd0572 0x33c5784657864a)) (q (w 0xe4400184188cc3 0xca434946698042 0xc232865f0966 0x170445386968d1b) (w 0x197405b87ce8b83 0x1a460678976816f 0xd544ab826d0ff1 0x76c43546a196e6)))) (q (q (q (w 0x1e0439785850f46 0xe443b646a393d6 0x1abe1c887768d53 0x1b3e0018bd308ca) (w 0x13e2194c3290d29 0x12ba34ac46b0006 0xc647838310d2 0x14de30b85368db3)) (q (w 0x1960bd8065024d 0x90a370c33d1c81 0x9bc3594243835e 0x15242bb8bf71b2e) (w 0x2c44561426f8a6a 0x95c39245358aea 0x1ace0b281148aef 0x146656a80570a31))) (q (q (w 0x398a21cc4390881 0x14842ba46e7836e 0x38a48468d968ddb 0x1c3e4898505087a) (w 0x2c6c169867b0d26 0x171c61d87af0e76 0xccc2f4869d0ca2 0x4244282857502fa)) (q (w 0x19dc347870e8cf7 0x1a74328867b0b56 0xccc2f485c72122 0x66484682808cef) (w 0x10f449281b50ade 0x82140c9131b2e 0x2c6c14085751596 0x277c21e84490d32))))) (q (q (q (q (w 0xafc2ba42819226 0xa042b7c17d0306 0x60c42442818892 0x197c1698d971636) (w 0x2c6a33dc68f0d2e 0x19ec140867f0ade 0x1cec5298c3b0b56 0x19dc3e887c70f9a)) (q (w 0x3262140c5c70892 0xb4c2d586970232 0x1cec52983511876 0x6d484887d10f9a) (w 0x15c42bc850502fa 0x382a140c3330502 0xe44795456f996e 0x68410b8a3f108a))) (q (q (w 0x359430b81f504a6 0x19de0d088970fc6 0x68444b82711ac9 0x68444b8cf10cee) (w 0x19ee843880a8cef 0x19ec6ec8f631001 0x1dc400467b8a92 0x1c3e12187d48cff)) (q (w 0x10ea0dec37f0379 0x396221dc6090a92 0xa2470547118372 0x8428d86ac8e2b) (w 0x2b2a14fc549053e 0x325c73647219d52 0x19b440188170cf6 0x1c3a392c2790ce2)))) (q (q (q (w 0x15244048307031a 0x2d4a387c7fd100e 0xa7a3a6c7db0b02 0x34ec405429f8a62) (w 0xa7c2b88ef91b2e 0x19ec39288090e9a 0x43d42d788010a92 0x11ac4bb880c853f)) (q (w 0x202c1f98bd30192 0x32ac398896d00ee 0x2004131829f1032 0x20143fe88070b5e) (w 0x43d440987250e1e 0x184c03e429f8cf6 0x2a9475883531022 0x1bc44b68a070e62))) (q (q (w 0x1484064830702f6 0x204c33d854915e6 0xa7c3fe880721ea 0xe2c36746138a0a) (w 0x202430980210c2a 0x2f4a1c5c8190cf6 0xbc40142cf859e 0x17c45c788108c27)) (q (w 0x20245c482cf1016 0x43d4409867b0a92 0xe2c40c880d0a0a 0x3946c7807c859f) (w 0x2a9408c80c51022 0x1bc44b68a070e62 0x12bc06480b102f6 0x1fec183838d096e)))))) (q (q (q (q (q (w 0x202416785211596 0x43d4409867b0a92 0x141414f87fd100e 0xc4440840c59032) (w 0x19b45038817154a 0x13d430981190e66 0x1414409838d095e 0x2b2c18382791032)) (q (w 0x19ec2a488090a42 0xb3e14f880721ea 0xeb43368ac9102d 0x1fec666852f18fe) (w 0x9e4167880d023e 0x1ff433d85491012 0x21fc3ff42cf818a 0xc4654288a1052e))) (q (q (w 0x36542b58caf0a59 0x202c03b807d0622 0x11ac5798acb0712 0x1fec08f880d12be) (w 0x45c14f87fd1012 0x19a2188c5490cf6 0x33340108615086a 0xb3c18883898a42)) (q (w 0x1fea062c809018a 0x201c06283330712 0x1fec05188091032 0x202440c80c50666) (w 0x1392062c8070a92 0x20244f885490a62 0x1ed2167c0c50a3e 0x3940028d031882)))) (q (q (q (w 0x10d46038aa903fa 0x147c16780210816 0x152440480c513e2 0xeda062c29f0cf6) (w 0x1802167c67b06b2 0x1b843588b850ba6 0x1b4c6cb81bb067a 0x202416786b7052e)) (q (w 0x15d42b8829f21ea 0xb3e2a480c50cf6 0x1ac45c28b8f0c01 0x20246cb81bb067a) (w 0x19ec2ba857121ea 0xc4614f8549018a 0xcf45a184750cc9 0x43d440481bb1b7a))) (q (q (w 0x31433d85750ae2 0xe0414f82cf0a92 0x140420a41bb8622 0x9e406290f51012) (w 0xc441c0837f059e 0xb3c6e1867e859f 0x1ff40dd843d1016 0x19ec2a480c50ae2)) (q (w 0x202c842814a8377 0x1fea167c67b1012 0x204c40482430502 0x6ec40c880721ea) (w 0x15240628571083a 0x38043dd88110cf6 0x15242b887fd059e 0xf4a140c67b018a))))) (q (q (q (q (w 0x1a41aa807d05a6 0x9b455687af0e76 0x98c723807c859f 0xd1c19987ff1102) (w 0x1f541218d970ff6 0x2e3c40885e9059e 0x19b440188171922 0x5f41408279005e)) (q (w 0x20242b88575083a 0x204c14f87fd100e 0x6ec40c854921ea 0x3c7a062c67b018a) (w 0x87439b869d14a6 0x1c8401041bb86a6 0x8743888574843b 0x31433d85491012))) (q (q (w 0x684401802f1016 0x1c442bc4281818a 0x19ec2a4880b0502 0x15243d84281818a) (w 0x1194017429f8502 0xa0414f814b17a6 0x684401867b1012 0xa8413c402f818a)) (q (w 0x141c2848a0c8503 0xa86803880e853f 0x14a42928c8f0d59 0xc466878278859f) (w 0x39b21c4c49d02dd 0x1f0c13c438ba052 0x1fdc0c7893e875b 0x33c01743b790b2)))) (q (q (q (w 0x11d628f8efe87a7 0x9e2272c64f04f1 0x3c9429a45259fe2 0x14c62a481b91856) (w 0x136a2b5c0211675 0x3ba42eb85490042 0x175e13c85d389a2 0xf40be85471ccd)) (q (w 0x41f42e94601860e 0x5f426885d38a92 0x184e62e8307007a 0xe2a29dc53b0ced) (w 0x40446bb90291f1e 0x41940e0438b8aa6 0x9c413b41c184e2 0x67c2f242778d6a))) (q (q (w 0x211442d87d91086 0x6243ea45e58ffa 0x6343fe464f8fb2 0xc2a0cfc64f033e) (w 0x9e2327c12f064a 0x19c445b46659452 0x19ee65088588cd3 0x9e2235c46b04f1)) (q (w 0x193413c464b8c96 0x16062c082788c9b 0x160a33fc9b104f1 0x191c13c45838c6a) (w 0x190632082788c8f 0x9e2239c63508e5 0x119413c465d8cba 0x11a6234827888cb)))))))) (q (q (q (q (q (q (q (w 0x9e2238c47104f1 0xa5c13c446f88de 0x197e32f8278852f 0x287a14dc29b04f1) (w 0x2aac13c46e18c6a 0x1c465db82788e1f 0x9e2390cb3b04f1 0x1f6c13c472595be)) (q (w 0x1a1e34382788e9b 0x9e23acc63518fd 0x321c13c476592f6 0x156e2ad82788ed7) (w 0x9e23bbcc6b04f1 0x228c13c47819112 0x18a631482788f0b 0x2e223c5ca0f04f1))) (q (q (w 0x257c13c478d8c6a 0xd2e1a582788f2b 0x9e2223c635088d 0x229413c479d9142) (w 0x1ed662882788f47 0x9e23e1cbc704f1 0x344413c47cd948a 0x1f5669b82788fa7)) (q (w 0x9e23edc96704f1 0x386c13c47dd99ee 0x1fbe6b382788fdb 0x9e23faca8504f1) (w 0x390c13c47fb9c66 0x200644282788fff 0x9e2408ce1d04f1 0x3af413c482d9b12)))) (q (q (q (w 0x215e6868278906b 0x9e2433ce6904f1 0x3aa413c487f9d56 0x22266838278910b) (w 0x9e2446cea704f1 0x178c13c48979e06 0x226e5a682788bc7 0x295a44fca8f04f1)) (q (w 0x18d481248a18c6a 0x229683c82789147 0x9e22f6c5ed04f1 0x79c13c46d38da6) (w 0x229e836827883cf 0x9e2456c635172d 0x18d474a48dba0c2 0x86010827891d7))) (q (q (w 0x9e2418c83104f1 0x423413c48f19782 0x1dd63ba8278921b 0x9e20acc15904f1) (w 0x1ab413c483d907a 0x243e84f82788d5b 0xc52196c6350659 0x18d46c143158c6a)) (q (w 0x24c657182789247 0x9e2233c63508cd 0x28dc13c47cf8f9e 0x1afe35f8278927b) (w 0x9e23a7c74f04f1 0x18d45be41fd83fa 0xa5631a8294928f 0x9e22edc5db04f1))))) (q (q (q (q (w 0x18d457747bf8f7e 0x1046208827892a7 0x9e2436c86d04f1 0x18d41ad44ef89de) (w 0x1f2e31a87ca86b7 0x9e2434c86904f1 0x16b413c42c98592 0x256651382788b5b)) (q (w 0x9e20b7c16f04f1 0xc13c415182a2 0x9ce13982788007 0x9e2319c63304f1) (w 0x1a5413c40b7816e 0x80610082788d2b 0x9e20a9c15304f1 0x1b6413c449d893a))) (q (q (w 0xca619482788db3 0x9e2367c6cf04f1 0x1a3413c435986b2 0x256e57982788d1b) (w 0x9e20cac19504f1 0x180c13c41238246 0xc6618c82788c07 0x9e2051c6350145)) (q (w 0xb3c13c421d843a 0xe261c48278859f 0x9e22b5c56b04f1 0x174c13c46138c26) (w 0xa9615284da84f3 0x13fa2e9c9a911b1 0x3400a8007191e 0x183419284988c6b)))) (q (q (q (w 0x35fa4aec93b1282 0xcac78a495f88d6 0x3a092c1250a1e 0x32b43e0496184e2) (w 0x258e22d837a8f83 0xa820dbc1b707a5 0x108c50441a38346 0x259e33888ae8543)) (q (w 0x334a4b5c6711161 0x185c35b84a111fa 0x23f61be903c8943 0x23aa4b7c4d711d5) (w 0x58c0424971899e 0x25d60c5884092e7 0x25ee45d81851081 0x1f7c26dc54909b5))) (q (q (w 0x6140c088031176 0x208445a884102fe 0x25ee4bd88209317 0x20e0418cff0229) (w 0x20c72d82f900f1 0x175c2bc8d97092a 0x5f445a84d10a92 0x5fc40181810fbe)) (q (w 0x2104410897b1316 0x22c40c1884080f3 0x15ea03cc82100f2 0x22c2041cb2b0d66) (w 0x22c20c1c1771bc6 0x20c0c1449582ee 0x22d4043808d00c2 0x22c2041c07902fa)))))) (q (q (q (q (q (w 0x2040be817706be 0x2cac6328d968103 0x5f445a84010102 0x17cc0c1408180f2) (w 0x22d40418081010a 0x1932040c07902fa 0x32fc44940838166 0x22c42f98176811b)) (q (w 0x20403c88b519fe 0x20401c8cd28103 0x334c5cd8de48103 0x204213808102fa) (w 0x5f45cd8cd28103 0x204022849502ef 0x1932040c0810a92 0x152412141838512))) (q (q (w 0x1e424ac8b5084f 0x1f7c0c3884080f3 0x1e6040880300f2 0x200c03c89751175) (w 0xb7404a40798102 0x6bc77540819162 0x22c416e8b72812b 0x379c45445f380f2)) (q (w 0x10d430c46b38362 0x6c43598ccd0a66 0xb7418e8350886b 0x23ac01045339162) (w 0x1a3c13680ea8d67 0x3be424588c10d26 0x1e445a8bd30876 0x33545bf841d0a92)))) (q (q (q (w 0x28c3ef88a91162 0x22d447584950a92 0x82051c9711082 0x13442ba40eb8a42) (w 0x12547178afc84db 0x210424a8deb1082 0x4482589008877 0x5432244958016)) (q (w 0x25d617a800e8c8b 0x25ee43d818f002d 0x166a4c5d011109d 0x1274356447588ea) (w 0x148e45a85230a4e 0xc4446d80af1111 0x3dbc04440af8fa6 0x108c21288c10fbe))) (q (q (w 0x1b5462a8b08884b 0x133c55f87110a3a 0x1f0c188846b0006 0x139c44685a48b37) (w 0x1e542cd87c30f9e 0x1f7406e8027116a 0x12e405784fd0286 0x35223e7c46b0006)) (q (w 0x21043e788c716ca 0x2ba427e8821022e 0xc25c80c900f2 0x166c45d84bb08d6) (w 0x1f3e45a80af0f2a 0x22d45848c8f0d59 0x6fa3e9c46b0006 0x37ac04380891bc6))))) (q (q (q (q (w 0x32425c8ac1004a 0x25b4420807902f6 0x21b425d855f0ef2 0x1f741fe84050fea) (w 0x45c09f81430a8a 0xc03c87110fa6 0x14142a980af08d6 0x2d5455b41bf8f02)) (q (w 0x6fc2af85270f06 0x1fd425d859b1176 0x1e40a187dd1082 0x2bc2358003116a) (w 0xa42d241bf8a0a 0x222443f8003156a 0x219c18c440588d6 0xa6c3e9840510c6))) (q (q (w 0xa6e3c080af0622 0x6fe14d8117037d 0x22ec1fd84251411 0x166c4c98383116e) (w 0xe4c01284bb0f86 0xe143ee87f5071e 0x13f43e783bb0286 0xc4405781bf0eea)) (q (w 0x11ac00188b500f2 0x145c21189d8804b 0x1c845e588c71182 0x210403c855309ce) (w 0x2c9456988c0837f 0x303c29986b08537 0x1e5c398829b118e 0x1e40bd86f112da)))) (q (q (q (w 0x3740df88bb099e 0x22fc1cb84b90192 0xf241e783f5116e 0x15f41be83810daa) (w 0x45c3ba83bb004a 0x2ba441087f509fa 0x6fe23588410006 0x160458b8bcd0f91)) (q (w 0x32414dc4fd022e 0xc25d802500f2 0x2afc45d846b1082 0xc663fa88b5037e) (w 0x2b0458b899f0119 0x11ac55a81bf0632 0xc40e41bf8006 0x37b4460431988d6))) (q (q (w 0x1b5447e88b71796 0x2bc420e829b0f92 0x10ec4b688bb0ef2 0x37442084f902f6) (w 0x12ec0df83190192 0x9403c80070fea 0xc23584fd022e 0x32fc6708892837f)) (q (w 0xf241e784110b32 0x19341d5848f0706 0x2b405984b912b6 0x1540df8863113e) (w 0xc45a877509fa 0x60a0dfc02508d6 0xcac5d5830b0ca2 0x60e4638079115e))))))) (q (q (q (q (q (q (w 0x74c4208f9f13b1 0x45c0c187a30286 0x281444a882102a2 0x9423580030ad2) (w 0x1e0c36684230a0a 0x6fc55888bb1bda 0x1e425d88b7116a 0x2ad43338cc48537)) (q (w 0xc660a181d31082 0x3764458832f1125 0x219c6398c310e96 0xc64387895f0776) (w 0x53c2a285230a5a 0x12340128861117a 0x28bc3c1873b0846 0x2ac445d8ded0ef2))) (q (q (w 0x1e425d88b7116a 0x134c462888d0732 0x6fc14d837d156e 0x22fa0a7c46b0006) (w 0x1c3c1dd8b25093a 0x2084295813f118e 0x2964012857d029e 0x2ac445d8ded0ef2)) (q (w 0x1e425d88b7116a 0x53e14d81bf06fa 0x231c5928581117d 0x71218cc8c10afa) (w 0x148c45f85d1044a 0x2964012857d0632 0x2ac445d8ded0ef2 0x1e425d88b7116a)))) (q (q (q (w 0x53c4578003037e 0x2764420414f9182 0x53c1dd8151022e 0xa6c1be8ab70192) (w 0xc03c88c10846 0x2ac445d850508d6 0x53e45b88b5037e 0x14a429381831041)) (q (w 0x21040bd80c9156e 0x1be42358003022e 0x22ec2af87830d9a 0x12ec03c88b51562) (w 0x231a0c1c1bf0a0a 0x1f7c295897f0be6 0x1e4599806b1042 0x32464789811082))) (q (q (w 0x60c43f88891612 0x25a42358003115e 0x157c3c186f90e76 0x1e445a8ab11176) (w 0x22dc0df85050976 0x2020c1c14f0c12 0x1ac02387df12fe 0x2604064880302f6)) (q (w 0xfdc43f8889191e 0x22cc43088bd09ee 0x1b9437c873b12d2 0x2ac445d855f0f06) (w 0x141425d8079116a 0x182442088b7037e 0x338c4494047829e 0x1ac55a87df197e))))) (q (q (q (q (w 0x11c3d18bbb03a6 0x53c30481831082 0x942358003116e 0x25a400186ea808f) (w 0x185402381bf116a 0x11ac5e94047808e 0x16040124081808e 0x1be45998840829f)) (q (w 0x141403c869f0fa2 0xcac001895b0192 0x281446385691042 0x6fc0238795071a) (w 0x12144204183916a 0x60c328864d0512 0x22cc43088bd115e 0x22ec2b4882108d6))) (q (q (w 0xe3450288c71596 0x22d40df80470f2a 0x1dc12a88928307 0x14b4420886310ce) (w 0x940a7859d0306 0x11c4ad87950fea 0x166404088b70006 0x9601280470f2a)) (q (w 0x11e45a8c8f11d5 0x23402383811609 0x11c4b888fd0942 0x8b42c1404792de) (w 0x20610983df1be2 0x23d201ac0350215 0x36720a7c0ab1566 0x14844fd41838a0a)))) (q (q (q (w 0x6bc37641bf93f2 0x8b6825887a838b 0x15c212ac36f0699 0x29c0cc42898aa2) (w 0x2a9c42c40a785a6 0x17dc053866d188e 0xa2420e843d033e 0x122c2448a9f10aa)) (q (w 0x684422825508ca 0xd6a053c49f01be 0x19b442c825596a2 0xfb43b384650916) (w 0x1582144c49f0162 0x2674177429b99d6 0x1ec2177c551037a 0x216218cc5511336))) (q (q (w 0xecc03e893d1372 0x261c2f287b11482 0x11cc42989310632 0xf6402b80550706) (w 0x154442283cd07ae 0x6840538793109e 0xa24177885501be 0x2c424f83ed0ece)) (q (w 0x29e557836f0956 0x1552144c99b0825 0x1f8481d8319825e 0x5e4017432b8fd6) (w 0x1b3a0bcc9af033e 0x4132197c35b0782 0xb1419581fd052a 0x13fc1eb832f00d2)))))) (q (q (q (q (q (w 0xeec22d836f0816 0x185420c81a102f2 0x127c1f680df155e 0x154406480b1014e) (w 0x5e618c8976814f 0x18541b78f131a29 0x1f4058849f07da 0x13fa053caaf014e)) (q (w 0xc6624f83ed06de 0x1062195c5790f25 0x15441b78615065e 0xb1618c82c5093e) (w 0x122c24f82551141 0x266c21f84650b06 0x29c2a8836f0832 0x3de430a8aaf07b2))) (q (q (w 0xdbc24f83ed058a 0x1540b640a78162 0x12ac053425580a2 0x53c05588c8814f) (w 0x53e4bc88f28157 0x106c20e83bb0535 0x345a014c0290f4e 0x18442a884f10b02)) (q (w 0x127c053836f01ba 0x142c01442c58956 0x12ac01382808053 0x2c405382c501ca) (w 0x158485b88d2858b 0xcbe4bd87668633 0xdbc06e81df1cfd 0xd3616280b1014e)))) (q (q (q (w 0xa41adc671118d 0x116c7458e8d0c22 0x29c1a680e5058a 0x1aaa014c5510162) (w 0x106c0148d210baa 0x122405887cb0c22 0x127c25582c50eb2 0x1e2014cc610aa2)) (q (w 0x29c014834d8ce2 0x12ac2a88a87058a 0xa62558a8b0c22 0x221a162cc611a41) (w 0x12ac2a880a715aa 0xa4235858308c6 0xe4c1eb82c48727 0xb16014846b0b06))) (q (q (w 0x106463083c10d5d 0x15441b786150956 0x26bc18d82c68727 0x191c5088ca3127a) (w 0x15c02a83b30786 0x213c2a88aaf0d5e 0x266c218841d0c2a 0x14072836f08ca)) (q (w 0xb1405884650726 0x127c20c80a71082 0x36bc2a886150956 0x5e446f4399814e) (w 0x173469243ab926a 0x160c0538815004e 0x154424f84ab0052 0x5f412a8c5c8783))))) (q (q (q (q (w 0x160c1e08d2087bf 0x191c18d43c18052 0x1b3c02b83b30786 0xdbc30a84190836) (w 0x154430a8aed0aa2 0x15e25583c1093e 0x13b403e83bb15a9 0x1de437c89df2076)) (q (w 0x1b0218cc3190f06 0x1941038269064e 0x281c61d8aad154a 0x1dec6cf86f914a6) (w 0x27641ac87830efa 0x23444978fe90ac2 0x24ac49689290fd6 0x266c18c88fb10ea))) (q (q (w 0x116c30a8419083a 0xdbc23282ef0aa2 0x239c75a800e80cb 0x266c49a8f8b0dae) (w 0x3fa430a841906b2 0x24b449488d1125e 0xdbc23282ef0aa2 0xe641e0805700ca)) (q (w 0x127c2558029058a 0x5e2103c0c9014e 0xd6446f42698bde 0x9a44698ffd0a16) (w 0x15c032845b040e 0xa416283990782 0x324053849f0956 0xe0a014c55110be)))) (q (q (q (w 0xa241e680511f52 0x376469240579336 0xedc17c86930c82 0x1e402b89af0cde) (w 0x14072802902fa 0x154405380b106de 0xf0423284ab093e 0xa61e084650726)) (q (w 0xdbc231814b1cd5 0x1ee41f140578aa2 0xf8c55740658826 0x154402b8065085e) (w 0x15e01484ab093e 0x15e02b8551171d 0xdbc0a588eb08c9 0x154401480a70f62))) (q (q (w 0xa5407c8c3c80cb 0x52c23184650912 0x127c1b78065146a 0x15c00280e50052) (w 0x23d2014c0b1014e 0x23b447788c910ba 0x3b6a02bc82511d2 0x1962168aad0efe)) (q (w 0x154425284cb1329 0x2c60148bd2814f 0x2c44c083cd155d 0x68400280e50022) (w 0xa74335864c8163 0x68401080b9067e 0x21413d800e81f3 0xcfc2ff420780be))))))))) (q (q (q (q (q (q (q (q (w 0x7ea134c0b90812 0x248c5c0820b0c2e 0xd5c1d88c430b06 0x140d0815b0806) (w 0x7ac3aa415b80a6 0x35447108d3f00fa 0x2e4134833f0c1e 0x15402f80f902b6)) (q (w 0x115409d8053027a 0x134426b81a9040e 0x15600889810996 0x3c07ccb9b1a95) (w 0x9ec047415b8352 0x154254800f02b6 0x40407f898100be 0x44252849f01ee))) (q (q (w 0x68400280e50352 0x8541af40558162 0x39407e81a900bf 0x82047c1a1000a) (w 0x23c00740f788e6 0x23c4ba8114811f 0x68400280e50352 0x181c23d405580aa)) (q (w 0x2c40d48357001e 0x14072805501ea 0x6a407c408f8342 0x68400280e50162) (w 0x3c0b18a95001e 0x6a402a80f3011e 0x1560d0800501ca 0x3c0d482f513a9)))) (q (q (q (w 0x68400280e500aa 0x23e0d88ae080ab 0x2c61af8d731ac1 0x1a3a07ac0031bb1) (w 0x100c32e8901191e 0x149207cc897105a 0x3c207cc0f90b66 0x3f61f780ef0532)) (q (w 0xfca07fc23d0a9d 0xa014cbd30052 0x1dc42341018ce2 0x56e6478028822b) (w 0x23da0b1c0771131 0xd942ab41a980ee 0x124c1c441eb86ce 0x1dac2ac87fb0706))) (q (q (w 0x1ea455c41fb8b02 0x1f9410788fe840f 0x211c309818d0322 0x8f60be88e106c2) (w 0x2262134c11511ed 0x133c0144289822a 0xe443b68c8e852b 0x185448882998052)) (q (w 0x23dc1b0866f0202 0x28bc5d242898512 0x209c4b28423033a 0x141428f852b11fe) (w 0x211a0cec36506c6 0x40435b42c583d6 0xa2614482ef8c2e 0x2ac43ba83c904d1))))) (q (q (q (q (w 0x9a644c8361157e 0x1614565816f1051 0x9a43ca872b071a 0xd8423589bf1c2a) (w 0x5be2a382891166 0x209c11283231a11 0x50c09e86131196 0x22cc0d088e1022e)) (q (w 0x2452134c9050512 0x2b1c47b43198e42 0x211c76b879c8637 0x24540ce88290b0a) (w 0x6844708905164a 0x1de43ad87970846 0x23fc4b289bf145e 0x24241b1836502de))) (q (q (w 0xa24459800306d2 0xf6c44d419d88d6 0x16042f6858510ce 0xa2445989bf033a) (w 0x81a0cec46b0006 0x16fc103c505083a 0x187c08b88470322 0x22cc0d088e1131a)) (q (w 0xc0b788ff0512 0xc9e0ce88f708d6 0x16444c826304d1 0x4f44238c5d040e) (w 0x20a43878117009a 0x9cc2d0858507ae 0x11ac0ce88f7064e 0x68447089090006)))) (q (q (q (w 0x5bc47f82891166 0x2b341038846809b 0x52438781a5022e 0x6f438483d7147a) (w 0x68447083610c16 0x5bc47f82891166 0x1662358003009a 0x1f9403b8cd91131)) (q (w 0x219c423804d00d6 0x7ea02cc05911ee 0x22ca0a4c04d06c2 0xc2358289137e) (w 0x1b541fa8cde833b 0x17b430483e10972 0x6742c2827301c2 0xa2445987750292))) (q (q (w 0x1642358003009a 0x209c2bb8bec8293 0x4e430484bb1196 0xd843ce88a70282) (w 0xa2445981a111c2 0xc026816f11fe 0x14a40a2404d8a0a 0x38c4448725156e)) (q (w 0xa244598585156a 0x52402c846b0006 0xa6a026c149009a 0x2b7202cc36706ca) (w 0x36d41ac41458eca 0x1d7c20741498cba 0x2dfc1ac841d122a 0xda41b28363099e)))))) (q (q (q (q (q (w 0x102c01081211212 0xd6448a416f809a 0x282402c84bb0a16 0x5bc47f84230346) (w 0x23841b2836308fe 0x48448488fb0342 0x241435a81fd052e 0x16602682891166)) (q (w 0x18cc02c86b5171d 0x2c942c0890480b3 0x45c279876f0f32 0xda41b285db0fde) (w 0xa5c090890906ce 0x245402c82891166 0x290202cc04d11f6 0x211c03b88990046))) (q (q (w 0x7f402c80e301c2 0xa2445983610006 0xcf40f381628047 0x3843df8585108e) (w 0x8c14488b301c6 0x23dc2a881fc8047 0x8e01182891166 0xa5c165820d1c45)) (q (w 0xa2445980230e4a 0x1e6c3b882c48047 0xd9402cc2250ba2 0x23ec01188cb06d2) (w 0x336c18c4163809a 0x266c47f87e508b2 0x105c44e841d0296 0x22cc0d088e106c2)))) (q (q (q (w 0x48402688fb0512 0xc47b80231196 0x8f4064817882df 0x119426484b3108e) (w 0x22cc0d0836706ca 0x23ec01188cb0512 0x1e720cec003009a 0xf641e58585191e)) (q (w 0xc1b0861102de 0x23dc14488b30a7a 0x164482416f833a 0x232c1b4836502de) (w 0x16602688fb0046 0x2c942f3882d1229 0xda41b289050e6a 0xc746e181211212))) (q (q (w 0x1dc406487991812 0x7ac09781790ede 0xd9c1b28847047a 0x8c46581a111c2) (w 0x2264001804d11f6 0x16614488b300b2 0xe4452084510a31 0x23dc02682891166)) (q (w 0x58c44c416f8006 0x58c57a890482c7 0x2e020b1c16f11ee 0xa41c88d29207e) (w 0x23dc02c81630c2a 0x16609082891166 0x24244b285af11fd 0x1d7403b88990242))))) (q (q (q (q (w 0x13447d81eb0ede 0xd8c02c80231196 0x2422011c84706ca 0x324694404d95a6) (w 0xd9c1b2817900b3 0x68447088470322 0x48647f82891166 0x48447d83d5155d)) (q (w 0x48642381a91196 0x58e014896913dd 0x388a0b7c1150635 0x254c533819d83de) (w 0x22cc0118029166e 0x5bc08a88f70512 0x2bd42c241218242 0xa2445980e301c2))) (q (q (w 0x38e090811511ee 0x16ac20e859f0099 0x15441e184bb0832 0x211c0c880290722) (w 0x185447f81a111c2 0x38c2c182891166 0x13642381a90046 0x1e942e88bfd0c49)) (q (w 0x108c3ad8a2f0f2e 0xe4448488f712ca 0xd8c33689110f6e 0x7d447f836906ca) (w 0x270c2d585370c2e 0x22cc01185c70b06 0x38e02688990512 0x48639d8a5f06a9)))) (q (q (q (w 0x267c12984671ce5 0x185c07189051482 0x22cc026889903ea 0x2442026c0230512) (w 0x23dc01484cf0cda 0x22640268023022a 0x8e02685491bb2 0x136080853b1161)) (q (w 0x38e01180cb1bfd 0x522080c2770bb1 0x15ac51041158042 0x16ec17889468293) (w 0x68e38288d882df 0x67a0d2cfef00f9 0x6a63c983070486 0x21120decb1302f5))) (q (q (w 0x67c40387e3030e 0x21248778808833f 0x7ae00a849483cf 0x20120fdc987058d) (w 0x1cec1cf83551502 0x413a103c6270f06 0x2c4455f40e181c2 0x250412187f8847b)) (q (w 0x216c70b818b030e 0x2b4c3da4243922e 0x9a434487d484d3 0x314c1cb82010ab6) (w 0x8062c08003000a 0x13a134c4d71025 0x394473942118422 0x1ad403b807d0202))))))) (q (q (q (q (q (q (w 0x9de4cd87ac8203 0x80401383970501 0x2abc30a8ce8804f 0xa2630a86a88403) (w 0x6ac2258219021d 0x3542087c0c109a2 0xa6e118860f0b02 0x3cf2162ca0300f9)) (q (w 0x2b406788c11406 0x316a163c8550166 0x107c3bc855f0a26 0x5ec578896d0842) (w 0x12ec5a38921058e 0x251444180910966 0x153405a80ad022e 0x215409c8833030a))) (q (q (w 0xb1446040918046 0x20cc31f8b471fde 0x3fcc2e842c590aa 0x1dd42be807d0776) (w 0x19b480488a50246 0x2afc4aa8bad129a 0x24449d8acb162a 0x542a684b315f2)) (q (w 0xb143788797016a 0x4e408b81410166 0x23bc2e985bc8123 0xb1e33888c0858b) (w 0x3fcc0ae82b90379 0x215408b867102a6 0x5042e9883311b2 0xc6609c88ef092e)))) (q (q (q (w 0x54c7f9898f02b9 0x215405980ad022e 0x23bc0a0883311b2 0x1f418c88c10272) (w 0x24413484b28633 0x2d40568fc10a9a 0x151c15243198632 0x60449d87f3054b)) (q (w 0x20cc42a8e35030a 0x244134895a8637 0x19c40d080ad2012 0x256a048c1a11182) (w 0xb14409900909ae 0xc6450182c71182 0x2cc05681170122 0x153409c88550282))) (q (q (w 0x11b43838db68123 0x24400680b39182 0x160431a83e08283 0x1534057870f1612) (w 0xacc338900908e2 0x506048800d0282 0x24400686710165 0x9a6382886e8167)) (q (w 0x15344af8b090c69 0x13942c082692012 0x1c059867f08e2 0x504048800d002a) (w 0x20cc18d871a8123 0x36c55b40b390aa 0x9a62708ccc8283 0xb1628589d316e5))))) (q (q (q (q (w 0x177a18cc4d10965 0x34cc2ba426984d2 0x13bc35b431b8af2 0x9a6134831a864f) (w 0xd5e46c870d0b15 0x38a0d5c1ab04d1 0x23ba134c17b00e2 0x225c18e833f0b7a)) (q (w 0x157c313850512ae 0x3f2c4b688330ef2 0xd860c580cf02f6 0x1b0a031c46f00c5) (w 0x8c36243638046 0xd9e011874286cb 0x1d221b4c0230e8d 0x8c37f436f8046))) (q (q (w 0xe4e01186b88713 0xaba1ccc0230d79 0x8c3d942af8046 0xec60118cca873f) (w 0x27a1d9c023198d 0x8c766409f8046 0x75e01181d68783 0x4aa0edc02303b5)) (q (w 0x8c0e4412b8046 0x49e01181268393 0x11021e1c0230b11 0x8c14f43cb8046) (w 0xf360118438853f 0x692011c02301f9 0x3f600186b70c2a 0x21521eac7050349)))) (q (q (q (w 0xf5e49d88ef0322 0x3d1a07ac0f501f9 0x242c4508c8f0866 0xa442a807d01ea) (w 0x1c142a886150832 0x2a1c2c140fd8722 0x15441c8861501fa 0x3f638380f507aa)) (q (w 0x14ea1eac54d12b5 0x3402a43e18342 0xf8e461898a80ab 0x23c21f6c5490869) (w 0x15344af43ef8006 0x158428483ca87e7 0x3f469443fb9306 0x206467788f481fb))) (q (q (w 0x63c0c581910ff2 0x13f2201c94110b6 0x9ec448440588d6 0x23d40188061010a) (w 0x37d40c781910ff2 0x104642d817d1282 0x1044209c4d115c1 0x245c4f583e90706)) (q (w 0x90c40c819502fa 0x33cc00943e98006 0x63c0c887f911ea 0x11bc25984d11282) (w 0x206442d817d07d2 0x20621f4c0030486 0x5f42a482430826 0x23d40d0835a8823)))))) (q (q (q (q (q (w 0x10444a0819107d2 0x1524201441190b6 0x64404a89408807 0x216c67788f5073a) (w 0x100c12188191302 0x12c21cec9170822 0xed41d4844b08e6 0x1b9c2908ccd0a5e)) (q (w 0x20e447a89411152 0x1fe40c0818d031e 0x90c40c8981073a 0x245c1f484110806) (w 0x3b720c0c85b02fa 0x63e01380050c2e 0x7f2121c2f11121 0x2044448439d80ee))) (q (q (w 0x8ac0fa80d887d3 0x36614b89170ade 0x36403e80030739 0x90c46f87ed10b6) (w 0xb2a06cc30507d2 0x90e14b87ff0f7e 0x19da165c3690f21 0x1dc33b43059aa6)) (q (w 0xc24025830a873b 0x6409680228097 0x3c40bd855f0ac6 0x62c37186f7139e) (w 0x19b43a74019819e 0x2fec08b870d063a 0x1b8c4b6873902f6 0x23bc274818b0dbe)))) (q (q (q (w 0x3f449040238342 0x1f4274870d00ee 0x3f642a812f0346 0x81428485071311) (w 0x1de41aa855f0482 0xe944b682ad0e62 0x3f4578817b184a 0x62c01180f101de)) (q (w 0x68447784c510aa 0x3be2c088568047 0x3c646481911085 0x3f642d819111e9) (w 0x8d2096c36d155d 0x51c4f941a38c2e 0x1344072414786d6 0x73a102ca1d20fa))) (q (q (w 0x68a0a3c1d3028e 0x8120a3c1470c1e 0x6fc54e41a38006 0x14ac0f941bf8a8e) (w 0xd541f041cf93f6 0x85c25685a6840b 0x1ad46b181070416 0x27d2083c0031b5e)) (q (w 0x8446bd420b8946 0x26d4178820b0d2e 0xc6b18daf0006 0xaa41d382088417) (w 0x1de41a983551bda 0x41c67842098e62 0x85e17889fe8423 0x358a11ac9cb0d35))))) (q (q (q (q (w 0x1f643368859042e 0xc108807d04c2 0x684422820b1092 0x84417688548423) (w 0x84608381a1108a 0x19e0338c8f1741 0x84600182111b5d 0x19442f38c4f0e65)) (q (w 0xf840338da706aa 0x41c42480031b5e 0x1524427854d1b32 0xb4c108820b10b6) (w 0x36bc39d820480cf 0x19c42a8d9d0f06 0x2164108884b05a6 0x213c1058d990cda))) (q (q (w 0x15442a4854d0006 0xc741608a1480cf 0x13c1a981f9039a 0x1e0c421873b1b72) (w 0x21344248561196a 0x216c33688590422 0x19c427820b1b32 0x15340018daf07c2)) (q (w 0xb6c4a140678a92 0x19b442c8067083a 0x1524001884f020e 0x1d5481f40678aa2) (w 0x160c4ed901a820f 0x8162a880031146 0x15342a889db05d1 0x39940838d128417)))) (q (q (q (w 0x22dc0fa82050416 0x154400186711146 0x249c6c6901a820f 0x194c4518205864a) (w 0xc4678671116e 0x154448d810700fa 0x67445b420b8a92 0xb6c490419d8ce2)) (q (w 0x27f2108c25704c6 0x67439882d10e46 0xfec20e821106a6 0x38c1058c09139e) (w 0x228c438891d0192 0xbfc33888b70ca6 0x39dc022880b119e 0x154448d854d0006))) (q (q (w 0x1f4033806f0a92 0x8147d2419d820e 0x194c0ce817b0dee 0xbfc4518671116e) (w 0x246c083807d119e 0x15342a8800300ce 0xbc480d41078a92 0x6747e3804e833b)) (q (w 0xc45181070aa2 0x154400186690aa2 0x36341788486820f 0x19c0808106833b) (w 0x5be0ce816e8203 0xc080904d1d3e 0x406083806700d6 0x1ebc6be83c30c45)))))))) (q (q (q (q (q (q (w 0x25dc19b419d8ec2 0xd4c1aa82df01d2 0x3a60ce873b0df2 0x4a431286ef02f5) (w 0x76407183650b62 0x1e3c1c380e903aa 0xf2c1c4873d0e5a 0x142c2868509053e)) (q (w 0x1c421184c3097e 0x278456240e980ea 0x294379419d8ac2 0x142c11a40a58176) (w 0x369c20e88c70bce 0x194410985c10b6a 0x3d045d08481212e 0x20473f40bb9182))) (q (q (w 0x1d406583628103 0x22bc668897703ba 0x1f413582670102 0x218416989a506aa) (w 0x334a040c0710ce2 0xfea0eac6970b76 0x4bc4b689cf04d2 0xd4445787310e72)) (q (w 0x17ec358831d18da 0x198c2d3838d0706 0x2e4457b820d0b06 0x19c28282fd0b76) (w 0x2ec21188b510c2 0x40447580470692 0x1ad407380030ce2 0x2020ecc2d3020e)))) (q (q (q (w 0x15843c1873b0df2 0x76446340818846 0x41c03380810a16 0x23ac02383490176) (w 0x39c00186710202 0x11c47581d50d6a 0x20600186710202 0x11c0408f4d0099)) (q (w 0xc338810111d6 0xbc4805404d8a92 0x7d40278ed08103 0x75679e80bb8006) (w 0x19c083854d0102 0x19c402688b91266 0x1362a680030cda 0x4c00780090e5d))) (q (q (w 0x754033408182de 0x2044a44067820e 0x13433888bd0cda 0xbcc05d404d8006) (w 0x39b2040c549008a 0x134040806705e2 0x239c09788c880cf 0x8cc3e28a028177)) (q (w 0x41e2a4804501be 0x13400180670829 0x19c44014067820e 0x1d41cc86da820f) (w 0x19620b7c07112ee 0x41c4758671008e 0x1360338003009a 0xc02681011d19))))) (q (q (q (q (w 0x6841a6404d8a92 0x24fa080c79300cf 0x19c433688bb0102 0x1524001804d0202) (w 0x412c0f480088103 0x59a080c045135e 0x39ca083c4d70cda 0xc5c0eac2510072)) (q (w 0x70462e89af00b6 0x20402686b5135e 0x3a0ecc549008a 0x1340be81d91736) (w 0x5da0ecc549008a 0x5de02281a10ce2 0x5dc4d781c10089 0x1342a480030102))) (q (q (w 0x7a633781668383 0x1ad408081d50c5d 0x26bc62e81d9008a 0x1524001808102ee) (w 0xa022c1c1009a 0xbcc1a641018cda 0x5dc022810102ce 0xe02685490006)) (q (w 0x11640b818b10b1 0x684080c66f00f1 0x1e4c022c38b008a 0x13404080030a92) (w 0x136264868c8007 0x2ba040c02f101d 0x131c1a241778ce2 0xc6ec418b86f2)))) (q (q (q (w 0x21240c387e68383 0x7560228e8e830f 0xd7c00182f718ad 0x7560ea804502fa) (w 0x2c00a86710345 0x68403c81d5084e 0x540728a1c83ab 0x68400184270016)) (q (w 0x1140ea827b1d1e 0x6840bf83f083ab 0x2afc15f8b1083b3 0x8164248003099a) (w 0x8142ba82cd057d 0xf8c0ec82058006 0x754022808102fa 0xc26682cc83b3))) (q (q (w 0xc11e85748417 0x133c7748f32841b 0x5fc0e0807d03b2 0x7541f1817d040a) (w 0x34fa0bfc0450102 0x114040818707da 0x1f40bf8d770326 0x111c07540458382)) (q (w 0x15e41f68081999a 0xc26885750a42 0x3ae00184d120fa 0x15e42ba80290439) (w 0xd04033800309a2 0x3ae0be804501d6 0x1344075867104f1 0x68403c817d008a)))))) (q (q (q (q (q (w 0x37402a81de81d7 0x5fc4b9810a82ff 0x181c01c82f50c5e 0x5f402281e104f6) (w 0x26cc328864a830f 0x277c36687c7051e 0x4bc71090b50ee6 0x5dc03c41939aba)) (q (w 0x1120bbce210342 0x116c27241d59652 0x402c28580670326 0x22447108e8f02ee) (w 0xcfc6b18013053a 0x61c0ea831d0672 0x19e07581a100f2 0x372c6b181851d1d))) (q (q (w 0x3ac03380451a8a 0x34a4053802880cf 0x544bd8848814f 0x220bbc00b0022) (w 0xd606e887d006a 0x11406d8055065d 0x15607580671a02 0xda02fc2f500bd)) (q (w 0x12da01bc4d501ba 0x61600184d5075e 0x5f40c2805f007d 0xfe02a8067008a) (w 0xbe402fc66f076d 0x5f402a803f0216 0x19c02281a100f2 0x1140be803501d6)))) (q (q (q (w 0x24007832e806b 0xbe40bf8c70807f 0x5f401f84d71946 0x11401a80c102ee) (w 0xd607580671a02 0xd40d0805f00f1 0x20a01ac0eb00ce 0x7443f7403f88de)) (q (w 0xe3c536404583a6 0x2c03083830012 0x16442bc89ae80ab 0x17e01a817d0006) (w 0x67c2bd80331999 0xd40be805f0f26 0xc19540338016 0xda02fc03502fa))) (q (q (w 0x2c2bd8ccd02ca 0x4340618054806f 0xdc4d780310226 0x5f4019805f01ba) (w 0x15e462e4033806a 0xd40be80030066 0xde07888d28067 0x31744d7803116ed)) (q (w 0xd40be84d11302 0x67a019c0330016 0x17e1838055884e 0x2c01a80330f26) (w 0x134466685748067 0xc0cf89af007a 0xed4005803502fa 0x109c18340678066))))) (q (q (w 0xd403380310f26 0xd402f40318016 0x3dc84740678016 0x52c2ba8521199a) (w 0x2c00380030186 0x134406e810d0066 0xce018817d00ce 0x43401980c70ae9)) (q (w 0xc03380dd09a2 0x1e018800702fa 0xc41cb81f10059 0x1c004879301ba) (w 0x4e427d4007806a 0x8b2016c00308da 0x1c001802d1b36 0x16c03518ba)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,223),(3,1105953),(4,1376391),(7,1376395),(9,1376403),(11,657604719695413264),(12,71281879755114352782148243267682295833),(14,91284746309640615218200616),(15,356564514194065579107261063184),(16,121510666289266),(17,4868231427504917901842192254836758),(18,120408737988662),(19,15771689074),(20,1769679),(21,4543735157975533664551676160458777),(22,1008927277508542497),(23,15100739608),(26,1581089),(27,1008911882129981473),(30,105563586428961),(31,134150821666930),(34,76171477094560799264915570),(35,119309226369078),(36,827043686533867342118183862342),(37,1414163272303001611),(38,136903493369970),(39,1121499123901980838),(42,8301908637060661706785),(43,41875550224953371713215537228148113440),(44,1695767),(47,1013416581672402977),(49,6567734528705788272754),(50,309519165923789312967666040849),(60,12214255649),(62,1425454),(64,557140121215852515834981793949),(70,113261912899638),(71,8302034751047589175453),(72,131956093378672),(74,8302034751046850683025),(75,1621353596187115559),(76,56162195234510349339464749287590805529),(79,18943669318712983088976300106284654626),(81,1013409982253522998),(82,710602367484690443780088840211),(83,15973605529),(84,113262181335098),(85,1135012671697158205),(87,1017933924792713330),(88,1071962825998852256),(89,4868320581252266096779788510707734),(91,9335174021861546049650),(92,544759510679549847462585991314),(93,8043645209524696244251),(94,136353267761199),(95,940939013525403965817992208413),(98,123707944271896),(104,8043600154838469697559),(107,16711950531),(108,1135009922716500082),(112,120410416275603),(113,15089589791725851959306),(116,10962522408214554411048835632032982299795228188697),(118,71939757254718454420955282),(119,8670915572832033456242),(122,16107061360),(123,8154442781860782784658),(124,76473745623139473381277792),(125,8670992132375961755799),(126,1135012667535925281),(127,76171514199766511373435054),(128,12214804513),(129,1135030266030170142),(131,8265118731704403386401),(132,9298140911124588765262),(135,8301796027828255506579),(136,7464550728467797728579036809797680),(138,76473745654661373446602866),(140,11806740428032691372064),(141,309519165923789313519502458912),(142,10551947467966604615705),(144,130875001411683892525989920),(145,824254949479309426),(146,940939013525403961419945697309),(147,14351832620417824284678),(149,14351814606019314769930),(150,1695939),(152,453138950417373309717425946650),(153,1121502421430042769),(154,1071985919098699944),(160,8191349779707102175379),(162,9187564039926638461042),(163,94018043199622),(164,626468994545467945446198362176),(166,72846562326917117671702722),(167,708176663915698833779585720342),(168,995408780903792754),(169,129203019341938),(170,95665095450673),(171,1843246),(172,846779546564911218),(173,136903090864322),(174,19647221536763092773609498),(175,8855365002463449587776),(176,130854166061206),(177,121509928059074),(179,1117015865776078881),(180,8855274878243026100282),(183,47521746744197034613650580761506676754),(188,27506087995559712257204246),(192,1134989578731487265),(193,12987503185538090393632),(197,15101091960),(199,102266326540402),(202,117108257243250),(203,64475265903537215234865257122017591328),(204,1116976274834137118),(205,9150409317152643817502),(206,1282428977981034861928598644399261375155879942),(207,105563317993505),(208,1581239),(209,8301913135161992593522),(210,131955221184624),(211,8191327261705676865566),(212,8191228172618068140065),(213,8302034746099048358041),(219,8301904116411758010391),(221,309521583996838996413585424416),(222,18136064199188913963876374),(223,123709756563642),(224,175),(225,9298212975317508284491),(226,8302034752697594519697),(228,247605841542286926641138581510),(229,8302021228152870928541),(230,873790146729820294),(231,1139532766213857466),(232,873796743799586950),(233,124804368777350),(235,36573953939340721308172335),(237,2535581007247792759326507889188896),(238,14905419600110310195234),(242,111234162421339913628229664),(243,107215269855265),(244,1117015865775546401),(245,123158390112289),(246,13826023471),(249,999919526887243932),(251,12282355862),(253,5111761497232619485836955430944798),(254,999901933895303246),(255,50180385222982426264936842372453842978),(256,8634076145474006990986),(259,30908242676918713102727459530913218592),(260,560805281397815643465989601895997036052512),(261,123708548587665),(262,8302025731752900952209),(263,75263934305749616066535569),(269,9150666055327558344870),(276,2973983),(278,8265006116423945207841),(283,67707963330606158870315041),(285,86446239720617418101612566),(287,60486364449180741304786930597185806368),(289,846779546632380530),(293,11142342363015744405542),(295,9150449852305451974806),(298,8117481711128026448011),(301,120410483581133),(302,117269494144196338226946082),(308,1012721393246282214481181491225),(310,1013431976714305689),(311,5132043911673191955881274715119761),(313,113811735601266),(315,71032583211605124531232907),(318,1121528811319795872),(320,129205905178738),(321,67707963330605608711839777),(322,1053962164874338334),(323,207),(324,14899863757),(329,11289920813158069854226),(330,16711950543),(331,102816619585650),(332,1121527163998822594),(333,9298240006265349693554),(335,14315123814493904920648),(336,34155733468823776722993184),(338,1013430325701976209),(341,114859759342597481028821024),(343,63140865398124028221031242144504447048),(344,128150416794022560659816468),(347,130868618297737561342558240),(349,37782879758955350617096239),(351,123709890822174),(353,8265006121920630620221),(354,309514329630138468605683499040),(355,131953610088560),(356,123709890117662),(357,1625854446699905096),(358,8302034751047320739985),(359,9187473964634549231730),(366,1116998272919207993),(373,123709555343520),(375,1433655),(383,981897980947316763),(384,623988277804297944960393756820),(386,113262584062016),(387,105563586494497),(391,9298086840439994327101),(392,124259512238194),(393,9187564045975093166254),(394,9298280541962477658227),(395,8265006132916753858593),(396,1013431976043159702),(397,68010268680582950104072349),(403,999901933895573618),(404,616567892599378012461369319538),(406,15235530867),(408,7600900817820719300686),(419,999917878827737235),(421,9335174018015335825522),(422,12214755361),(423,981886983817388059),(427,4868318102953192130084776423186457),(428,139104932790386),(429,138550679928947),(430,7600923335263932358715),(432,338961116605600279790607406148592083353625),(433,1823976541990764550),(434,1841990940500246534),(435,1787984033285242952),(436,1824012830304206920),(439,1837523629186318408),(442,309519165923766780676683456544),(445,104576031409769848825667615),(452,1769969634775760968),(457,1751918947952836614),(462,100610616066079),(463,36272091640008665385730100),(464,7674566196924947456136),(465,13578425000094364835885),(469,5111707018196975146580953457221654),(470,1032479775902164654429017956383),(472,14942272545964605792262),(473,15089702383366206349318),(476,34458075608697675058839570),(478,12282355761),(480,14942425704640249831496),(482,7343049349592778218679346689310730),(483,1121502420624613406),(485,15052993577442018426905),(486,16617317561419300461217300369379508230),(489,1013393482733314071),(490,120411019985010),(491,1080987068757049377),(494,1053962173599563979),(495,67707963380147953391984673),(498,1053962173398212746),(501,1121528812863414425),(503,8338901214297434013810),(504,136351656935452),(505,8634062628074497851506),(508,1071985919098724522),(514,999920078253408370),(515,8634004010904221769771),(531,123708078530705),(539,10588994101594923728925),(541,123707273224246),(546,1085484072456175761),(549,7969714102104837218440),(550,12953387062),(553,1013426478417846350),(555,8043618185727237677083),(560,1522279351851835410),(562,14295916658),(564,120410819158130),(565,14698569842),(567,14161174642),(569,981901281160478835),(570,76472749431397802342301729),(571,297140067503942320619312709666),(575,136901480038553),(577,1135044011470176432),(586,1008913531800797217),(588,34156139261156903793131568),(589,1117005969499742239),(590,1058465223135477874),(595,13577312604387119996975),(596,34730016632954332886450009156426498184),(602,123159128162400),(606,36723858606824665919647665611294736520),(620,819738705199775883),(621,1013430875457790097),(622,1121515617918664857),(631,1076463127560872050),(636,67103500542408130997485714),(640,626472924366164548418442690754),(641,1116971880478793759),(652,70730351783723065270460587),(662,70730351788226114403623059),(664,9335174021312327196817),(666,616562149832817967101484728465),(667,124258102993071),(668,8855365002462174257199),(671,96718677547955176427749399),(672,34156139337730741036646417),(677,136904365760681),(679,76171514199766513588027566),(686,124258706972807),(690,2535581007247682056356713288040480),(691,16712081603),(692,995415927595483293),(693,9335174027361251868786),(694,309512515282083774287235506198),(697,37783211921949166198521888),(703,23757471843),(704,15772442738),(705,15705333875),(710,107212048482320),(713,1135039612953567401),(714,1117005966950203423),(715,1121530462130987175),(719,279805884528870633537433624608),(721,279803768576604373966018437152),(724,105563586478113),(726,896334482500680606894753439774),(727,1843375),(730,1139547611097399465),(731,12282200097),(734,2398346975798534291481),(737,34155991687204313848209440),(738,58034195383254618657267743),(740,8855419053355559501905),(747,8301908619468207169650),(750,1139534413803233425),(752,136905574080705),(753,1139547610694467698),(758,1017933924591100018),(760,309519165923766794971609792538),(762,13429788193594314162220),(764,240188176272882659873069162527),(768,8302021228153206439969),(769,136905372336242),(770,1925234),(774,9298240005718076661856),(777,105563586183201),(780,1013424279059447968),(782,999917876814225491),(784,1925175),(787,12987070831177367224352),(788,136904969887858),(789,12765628834750780792858),(790,66496823744058005826723980),(791,6789108968389117878408),(792,14898815007),(795,1013431975439179921),(796,16712081576),(798,940872213031940002235445379123),(801,1974327),(802,7526992244335807979656),(803,124808731189362),(804,86745039536134485736423450),(807,94905288935630121780789279),(810,136904097472662),(811,309512515282083773737479692314),(813,15053083660431359901748),(814,139104933027954),(815,136905641074802),(816,240186966941122062539573903385),(818,129758144053362),(820,113261912416334),(825,213863065600054),(827,12281446446),(829,1116976276981882910),(831,7158178972145177116786),(833,8006449931274043129885),(834,1020099166546597742856454406176),(835,1121520016971898994),(837,12802603372845937917984),(840,86441553675610017862246425),(842,8117553783015648411762),(848,792357796324364807038459904032),(849,343044507442738779007729504566237886537760),(850,139104932995265),(851,106390084321065885076414496),(854,986407079878688882),(857,1117014218254172342),(861,37783101309053563100954672),(863,579423948580465078960045301874),(864,14315123789751604543522),(867,15089887040847405711394),(868,279807093454649707523289243680),(869,927847086018904097),(870,3547451),(872,309519165923766780675810918429),(873,139102516559986),(874,1067475172176052429),(876,9187424416792713904242),(878,614085362026738720612035936390),(880,136352327688256),(884,122060287451271),(892,3547423),(893,14647165183078376472610),(894,11806208973589243486237),(896,215512333041718),(897,224308426063926),(901,3350823),(902,8855419042361449373723),(904,9298276030116244635762),(905,3383599),(906,101167352111155),(907,3481903),(908,3547439),(911,3187043),(912,1139547610761887858),(913,3383611),(914,842273746773524594),(925,3547457),(927,1012669107979486760398422941730),(928,3219811),(930,3219787),(934,9335133493865563725938),(936,70730351788226114403811475),(937,65289410557456870878118033),(940,8191336272207292186739),(942,3481935),(945,11843246592869267939359),(947,80273610948638),(950,1071978770998075590),(954,120960977551474),(955,1139527814250438770),(962,136904366006386),(963,1116972981198831736),(965,129758144315506),(966,999918978540839027),(969,123158188458017),(970,120411020378226),(972,3481963),(981,32644945066126123295170586),(986,9150666053676546179186),(989,1925345),(990,264946977058590268120166260767),(992,37782326473739374294351901),(996,122059751022727),(998,8191345281052122964082),(1005,9298240006266491060338),(1014,9298276030114566692978),(1018,120411019862130),(1024,842274297670320242),(1039,123616834470152191827386402),(1044,8634076146574324023435),(1046,1139547610761625714),(1048,102816619225202),(1050,138555109695602),(1054,58639839069354975934070898),(1055,981896331680506002),(1070,309519165923789306921090285597),(1075,120407999996018),(1076,9187451443338951581810),(1077,864771402066083904),(1081,927821796849270862),(1083,896344759624742151614636867626),(1088,34156139261156903793066016),(1090,120410550640754),(1092,120406859235442),(1099,1139547609687883890),(1101,129206173646962),(1104,1117024664151515251),(1105,136353267212366),(1108,8302034753247350628509),(1109,9298028296396704841807),(1110,8781668094868395991155),(1141,16644489331),(1153,1818831),(1158,70730351792736862601855090),(1159,107214867447922),(1182,1139547610493419634),(1185,1080977166776803358),(1196,139104932397170),(1198,41875550224953368170963243486224515120),(1200,97318524297355),(1201,104579868404599722252656671),(1202,12322934001327489499206),(1203,102266796138554),(1204,121510599205058),(1205,105565331021888),(1206,3383583),(1208,123709622239347),(1211,10551947470165694996502),(1214,8264979067335235330075),(1216,119310703411353),(1217,12986944725439260139551),(1218,2892063),(1224,9150666055327558467782),(1225,119311240405195),(1229,954878033860771985),(1233,1071978770998018129),(1234,11806425149669892284448),(1239,123158188392481),(1242,16643940382),(1244,36574175444396339576037408),(1246,309514328670813196232205615135),(1247,122059885043847),(1249,127558516924591),(1252,3121505),(1255,3514721),(1260,29319845686869884500394006),(1261,136904365695145),(1262,707150362641645626),(1263,3383643),(1266,3416379),(1269,1134987379708313724),(1275,10552217703737335218207),(1280,136353267761230),(1281,100617260753046),(1282,1139532216458084546),(1283,3416445),(1288,16643448862),(1289,16644489246),(1294,14899765398),(1296,136352328237120),(1297,136354475720800),(1301,1843407),(1303,3383631),(1305,3416411),(1306,1704143),(1312,12282355882),(1317,122060086124691),(1320,594283158208390865837534789776),(1321,3481969),(1322,1135030266030686301),(1324,3383659),(1325,11585037196439035699226),(1328,6494024117452704669832),(1329,1008926176184057889),(1330,999917877821104281),(1342,9150639005139001606187),(1350,123154966773807),(1353,109411771653779054783848495),(1362,14020088508102268911676),(1366,13577366650333239574576),(1367,1695946),(1368,1013431426891849922),(1373,927825089276403736),(1375,123709622419650),(1379,1794255),(1381,1013431426891710658),(1384,136903694032953),(1385,1974494),(1392,1013431976446238880),(1395,139104060407869),(1397,29319845722916825407553568),(1400,29319698112917294823981078),(1404,122059885191318),(1405,819734300642893855),(1407,995408229403074696),(1410,14564360399),(1411,130857051955366),(1412,999919527894032538),(1415,27808651491856696322809878),(1419,70730351792736862400528588),(1420,1071978770997059659),(1425,871584749913088801011032358944),(1426,13356005721448725102666),(1435,14094557334),(1436,12765709902292852490266),(1439,29319845736440270149648410),(1443,13892804755),(1444,12987052816778052313120),(1456,1562802403186180128),(1459,13355929156955920621615),(1463,34156139369260889183813712),(1465,11806479192865622130720),(1469,111225344855148633803726895),(1471,136904298954960),(1472,9150666055327558607046),(1473,16175161566),(1479,1925342),(1481,36271648728982117673140258),(1486,8855491110951476633678),(1488,136905574195416),(1492,94904624852840169098043423),(1496,12765561280205473407007),(1497,614085967522756282893936935095),(1502,73752592536779443454320793),(1506,136905573720233),(1515,96718234826095207838384153),(1520,4612172457219889520669),(1523,104576695564619044209549341),(1525,113262180384815),(1528,109412398870107956041179215),(1529,34155991763780352463994912),(1541,37783101309053012942479389),(1546,4612208486017445355549),(1548,1139544862318362829),(1550,309519165923766794971811274812),(1551,75264192578196443430985902),(1554,19647258430245742634549270),(1564,1445724207648178236),(1565,13577366650333239771216),(1566,123709823844512),(1571,34155991687204313848217632),(1574,1080992561818869790),(1582,123158188490785),(1585,1139532215182966941),(1594,100616656593046),(1596,14020088509751939129436),(1597,122060286877767),(1598,123708346933398),(1601,1558361475721682970),(1602,1121502421832769696),(1604,1071978770998018198),(1607,136903761952962),(1611,136903694672041),(1612,1116992773347090489),(1615,65288746528717261354746001),(1620,1121518367502950553),(1626,309514329630138468605683433504),(1629,4827792908710909829262290019557514),(1631,113261911916591),(1638,1013431425616593053),(1643,71031845175181499461410955),(1644,132502896590993),(1648,8781704123664878059658),(1662,14056981969858187427872),(1668,19647258443765338347929626),(1673,101167352111254),(1680,15168299174),(1684,1695894),(1695,13825605679),(1698,106114214731921),(1699,927843788289327131),(1700,12987070831177165439005),(1701,13825851536),(1705,113262583087151),(1710,12483625018),(1713,1376286),(1721,130854300278953),(1724,9150566928848098377817),(1726,12322906976431257542726),(1738,8191327261707488919698),(1739,1013426478418247825),(1740,1135026959375114270),(1742,12987016787981905813536),(1749,579423948580465087757011222722),(1761,15772401839),(1762,941344690761965702),(1772,1818799),(1773,1121502422637977753),(1774,896308694488260742),(1776,8855364996965891448886),(1781,927841588460568607),(1782,12987016787981637378080),(1783,9335115471768258035868),(1794,869283245211238416),(1802,15101288623),(1808,1859752),(1819,130856783569091),(1821,76171182144862937354420394),(1830,1080943078694838302),(1840,7651278878),(1852,13825802318),(1855,12215189619),(1856,264946977058585753522872246294),(1858,9187564040474582122543),(1860,119859318161564),(1861,119858982183002),(1862,123157517066336),(1878,1008919572671488031),(1879,123159127523375),(1880,11806425149670160719904),(1881,11806208974138932191257),(1882,136903694753961),(1884,119857236893723),(1892,1957934),(1896,837770698042949747),(1898,1288112508703596570),(1903,1818670),(1907,16175055023),(1910,9150666048727602815144),(1912,68010268680585698883141777),(1915,309514329630138465305336471574),(1920,68010194893609404044935313),(1933,66497856761726133561598091),(1942,11677196305),(1944,1135020364116910111),(1950,11677589535),(1953,85767208951836),(1954,113262583988288),(1956,623994324130717167960246534278),(1957,9298240005716868702286),(1970,1080977167783157791),(1977,113260972335135),(1985,279807093454708262015361998880),(1986,91281500304216125042147366),(1988,104576695564622343550132250),(1990,940910601039015841510602686524),(1998,8043708243427744768027),(2005,66498483964537087903039633),(2006,623988277804297944960393756812),(2007,66196547657538609962229900),(2009,63171945428472179177283610),(2011,8080601732130087682126),(2012,1117005968963469343),(2013,136903023337550),(2015,1008919579114192929),(2018,16711606425),(2020,9335052420824926757018),(2021,3579078226246335963158),(2028,13825802287),(2029,128649974636591),(2032,708167596529302768272017711126),(2036,136354073067610),(2038,136351924568119),(2039,131955220676655),(2044,138555109589116),(2046,136351925583930),(2052,136355549462640),(2055,927847080649941023),(2058,15827815375332908326944),(2064,9298086840441269624910),(2073,13614206068893428342816),(2079,124806851911818),(2081,84122505715849),(2082,14698537099),(2083,122059884773465),(2084,856725237389638869256136818714),(2090,9298212957725321977899),(2092,1058470720894853271),(2093,37783396411922745173434400),(2097,104580717400684026562592794),(2099,8892389111500119351435),(2104,130854300278950),(2110,14899937475),(2111,7453326872378002735243),(2128,1414215499172503602),(2136,136355146809450),(2138,12765561280206010277919),(2148,1053965470992777249),(2153,95664692748331),(2161,7707909931336695836263705259753531),(2174,864770298594459679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577394 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59c03c80df0ca9 0x4f40a8866d0ce2 0x12541168569208a 0x31743c980070006) (w 0x1d4a018c02d006a 0x36c06085691302 0xb42948031002a 0xd44d78c5d0f26)) (q (w 0x4e423a8180805b 0xc00680db08da 0xc601a8c5d0f26 0xd32019c0fd1281) (w 0x214109811301be 0x26041c1800f0076 0x4f41e884050186 0x8b4295805b07be))) (q (q (w 0x5f400180310066 0x26bc62e8793000e 0xc6016836d006a 0x12ba033c05b1f59) (w 0x21c1d4806709ea 0x3ebc4c083830076 0x5f4001805b07a2 0xd44d78c5d0f26)) (q (w 0x1912033c69906da 0xc0429485690076 0x5f4033822d0182 0x26bc62e8793000e) (w 0x19e34c836d006a 0x19c09e81390459 0xd462e802d0062 0x13440e2402d800e)))) (q (q (q (w 0x6340c48017018a 0xd4001886b0ece 0x5f41364031800e 0x15401680030a42) (w 0xb401a80310022 0xf400882a48063 0x1d9a02ac035060e 0xd401880550b8a)) (q (w 0x1802018c02d000e 0x67a02ac015006a 0x1484213857509a2 0xb4018801500aa) (w 0xb601a817d0006 0x21c04582150081 0xc6c04085748063 0x1560018abf0083))) (q (q (w 0x1f2033c17d05d5 0x98c15d408199b2 0x22e00884268107 0x31e30985b70699) (w 0x31a06ec0350116 0xd1c36e40eb806a 0xc6cb8abf041e 0x110c003803502fa)) (q (w 0x79c268907c81e3 0x3c601a800301e2 0x1c21380150345 0x19c406e80eb01e2) (w 0x37407580f100f2 0x112c0878dc481bb 0x1344003817d01b6 0x5c0c6886a81e3))))) (q (q (q (q (w 0x5f402040178ece 0x5c00884d1005a 0x67c01e800701e2 0x10601a80dd0006) (w 0x28cc1bd810309d9 0x3766be83bf0eb6 0xff4200862d08e5 0x31d400740fd8702)) (q (w 0x8b43c980df0217 0x31d40098035000e 0xd4020879301be 0x1e4c26b81e8821b) (w 0x19c40774113806a 0x43403c80db0956 0x3be02080350f26 0x3f607e80b508e5))) (q (q (w 0x181418a844f0702 0x4040b380ef0966 0x31743c9817d0006 0x43403c81130752) (w 0x3be0208035005a 0x1d424c826b0391 0x183449d82b50446 0xc2c1868937109e)) (q (w 0x190c1df83251672 0x13ac55288548273 0x8b40218139025e 0x28cc50384b301b6) (w 0x1d6c321845b0d9a 0x43246be80dd0ec2 0xcc192811301de 0xdc3c9841d0006)))) (q (q (q (w 0x1047df802d14c6 0x1e40038385006a 0x135c1ac40ef821a 0x19bc33881670227) (w 0x1e409cc0350f26 0x3be077810d0082 0x1e2086c0030971 0x11bc116866f0216)) (q (w 0x1c0be810d01fa 0x132c26b816718ba 0x3f601a87931302 0xb407e80df0201) (w 0x1e4c26b816701de 0x12ba07ec0350082 0x2992085c00308ca 0x19c4085410d8006))) (q (q (w 0x43432180788217 0x432209ec0350f26 0x14c27983bf0cca 0x113c0b683ff022e) (w 0x2584042803b01e6 0x16c7df879302fa 0x39820a5c9af18ba 0x54642a8103183a)) (q (w 0xe4c111826b0d81 0xa2c14690c912ba 0xc34029889b056a 0x5b412a80750c9e) (w 0x2143b980f30d9a 0x1dc03e89610296 0x4bc43c89371276 0xcc19281510322)))))) (q (q (q (q (q (w 0x5f43ac80f70272 0x3efc0168a63083a 0x10c3c9810d00f2 0x4f44d78c5d00b6) (w 0x12dc01b8007045a 0x7ac07e84af08b6 0x3bc00180350082 0x3f408680790216)) (q (w 0x1043c980ef03d6 0x36c25b4043806a 0xc07780fd0086 0xd402081eb0f26) (w 0x5b405a84b28087 0x1d4c03f838307fa 0x36c0be80030896 0x31d400940538182))) (q (q (w 0x135c06d80431442 0x14c01a80410f26 0x7ac4d78c5d0f26 0x1b82029c0350082) (w 0x1fe01a879309ae 0x41418b89611e89 0x16c3c9817d0172 0x19da077c9af18ba)) (q (w 0x1b341868a21044a 0x1ed486490490ee6 0x116c5d98a2081ef 0x1fc077831d01ee) (w 0xb405d80370006 0x8b40218445108a 0x13544d7800700a6 0x7ac3c984d712d2)))) (q (q (q (w 0x296a03fc0350082 0x28843b086770d9a 0x1e2c18e90c91afa 0x3efc531803701de) (w 0xe1437088450176 0x26044b483ff00fe 0x1e4c20e84d71326 0x8b402181eb005a)) (q (w 0xd4003804100a6 0x12cc06f896a80ff 0xd4016800308e6 0x412430e814881df) (w 0x1d6c2858a330066 0x1e2c8648d7d0f7a 0xe0c1fa83ff01de 0x107400183850752))) (q (q (w 0x3efc53180370f26 0x211401680bb11d2 0x10402981eb0086 0x4322077c07f006a) (w 0xffc18e878b183a 0x3cc1c182550172 0x1f44b080850076 0x4e4019850b00ee)) (q (w 0x23a47df8a6302fa 0x7ac22288ef108a 0x14c116805b0086 0x1e44d78c5d000e) (w 0xd40208793021a 0x116c25b802d0042 0x3bc001807f095e 0xc03f80ef0eb2))))) (q (q (q (q (w 0xfac03c4053805a 0x1e4c26586710dc2 0x197c5104079806a 0x11940ca8bbd01be) (w 0x132c22780790042 0x10c029837f0702 0xd4020879318ba 0x26040144041805a)) (q (w 0x7ac3c989af0866 0x6aa021c0350082 0xf407880170022 0x104021843d033e) (w 0x10600380350006 0x184018404380ce 0x17a018c4cd157e 0x2d47d5405383ce))) (q (q (w 0x30452584b30706 0x5aa033c00301b6 0xc25980b50686 0xd406080db02fa) (w 0xfdc0b18021020e 0x3334631838300c2 0x292c00a802d006a 0x13543a940798006)) (q (w 0x1f4091810080ff 0xefc20485e70f56 0x340a990c907ca 0x19b47df8a63022e) (w 0x2d1c18e803702ce 0x5b40ba84d109ae 0xe0c03c806100ce 0xb401a817d00fe)))) (q (q (q (w 0x292c06d80150082 0x112a016c0c10006 0x13440878c7d1bba 0xd40be802d135e) (w 0x36c2d480db000e 0xc654402d806a 0x21c01c800e806f 0x16c020817d00cf)) (q (w 0x3174003802d045a 0x1e601a8043135e 0x26bc116805b00cd 0xb403c84d118ba) (w 0x104003803502fa 0x67c0188042805b 0xb43c981e7060e 0x1c01a817d0082))) (q (q (w 0xec44283a0805b 0x2c240a08569045a 0xc09f846b080a 0x31743c9800702fa) (w 0xb401a81eb135e 0x16c01081708063 0x5f4001813b04ee 0x304031403b805a)) (q (w 0x1c116867f026e 0x7ac62e8793005a 0x111414d4041806a 0xcf40078039010e) (w 0x7ac3c9817d0076 0x1044d7805b0062 0xee016803518ba 0x18441ec90671c75))))))) (q (q (q (q (q (q (w 0x30c3bb82830042 0x1e4c00182310076 0x3174020802d0062 0xb201dc035135e) (w 0x3174020805b20fe 0xca021c035135e 0xc7419e81030d76 0x3efc010823700ee)) (q (w 0xf5c25480c31336 0x95c13f8213083a 0x3c01c8a61010e 0xc40f5822b00fa) (w 0x26bc02d803b2192 0x1e4c62e80410276 0xce0be802d006a 0x84c4cd80c30951))) (q (q (w 0xe4043808507ba 0xec0198043001e 0xc4020813b00b6 0x31743c9802d02fa) (w 0xc601a81eb135e 0xce01a8793020e 0xcc1a680df193d 0x1e4c0078031135e)) (q (w 0x12f2018c17d006a 0x4c01c862f0426 0x4dc06d80c102da 0x1c0be8031045a) (w 0x26bc62e8793005a 0x1912009c03503d6 0x16c030822d2086 0x1e4c62e89af0026)))) (q (q (q (w 0x4e003803502fa 0x41f40be8a4b1de1 0x1712018c4d10006 0x41f40188767012a) (w 0x134400380350006 0x3c42bc40318026 0x1344018803d002e 0x1c01a817d0006)) (q (w 0x4c01a80530026 0x4c073805e800f 0x5e01a80070022 0x31c009808b000d) (w 0x43f43654031806a 0xc6c01a8031108a 0x3142688031007a 0xd40be8003002e))) (q (q (w 0x5e00380110026 0x2b8407581cb00a9 0xc0d484d10af2 0x4c016803502fa) (w 0x1e00b80070022 0x3222009c0550c31 0xe5465d40178006 0x29a002c0050f92)) (q (w 0x1d41d9402d8c2a 0xce28288288063 0xd60d082ef117d 0x185400189070531) (w 0x1b641bf86ac8073 0xd479e403b991e 0xd64298039123e 0xd4a01ec1a12162))))) (q (q (q (q (w 0x1a8c03e40418642 0x14e0fa90708087 0x24a202ac5ab0b3d 0x22b4776405b92fa) (w 0x1860018ee680bf 0x235a031c0031b85 0x3cf2033c8d31f12 0xc318407980c2)) (q (w 0x2160018ad280ff 0x1c52043c0c90261 0x27942b6864f05a6 0xc9404389770de2) (w 0xc5c74087825e 0x2560018e368117 0x2d600185191481 0x2ae1a780ab1849))) (q (q (w 0x290205ac3910169 0x160a05cc16101f6 0x160a02fc05f00c6 0x17c79e40638172) (w 0x1dc451405f9146 0x17c30b807d0173 0x306475805f810a 0xc0d78b8f04dd)) (q (w 0x3160018a508187 0x22842c190591a51 0x582063c0c1010a 0xd54398896d13ee) (w 0x31e06388ea81cf 0x32403b824f00f9 0x24bc40982e70046 0x2144aa90091276)))) (q (q (q (w 0x1dc0fb807c8047 0x402401180df01d7 0x55a011c0851242 0x248401180ef80ee) (w 0x4843c14023810a 0x3ce0e0807c81e3 0x237446984231372 0x82431240f7919e)) (q (w 0x207c38140fb8846 0x464190831f01f6 0x1bd44b68a530e62 0x3aa07ec2b312ee) (w 0x249449f80fd0192 0x39a07ec9491116 0x202c12982e704ae 0x5840fa861701be))) (q (q (w 0x141c1b440e78c2e 0xb942af810183ba 0x2694214842b0d02 0xc7c073807d1372) (w 0x1cc43bc81190642 0x1c72073c871123a 0x75c04d829306c6 0x1f4131806f1752)) (q (w 0x324302891f03ee 0x25b439189770036 0x1fc438891b01ce 0x6e15980f701fa) (w 0x1e1c07683bb19ad 0xfbc22d846f02f2 0x9e30b8581004e 0x253c1bd8c7b1af9)))))) (q (q (q (q (q (w 0x28cc3ae83f1004e 0x1bc437a850d0976 0x288c4bb89d915e2 0x9e0018ffd025e) (w 0x1de46be839b1bd9 0xdec3b789df0eba 0xd9414f876908c2 0x17e428380710256)) (q (w 0x354069894f077e 0x1dc03e80270c0a 0x252444588c50b2a 0x3ff45008a230846) (w 0x309439f836e804f 0x142434084c10d0a 0x2764578896d0a0e 0xee2069c12f12ee))) (q (q (w 0xdec6f68b49013a 0x1bc44b68a330ef2 0xc7c3ae82b0813b 0x26c049881f12ca) (w 0x311c0b7836f070a 0x1a0426284c1096e 0x19bc25d867d0cf2 0x142428380d30192)) (q (w 0x24e00184230bf2 0xe144ef89630971 0x24c6f682a10ef2 0xefc2fc8509013a) (w 0x34c0648605117e 0x9c33788bd10c2 0x288c5008ffd0846 0x37b200dc0030036)))) (q (q (q (w 0x20346bc82e701e2 0x37c0fb40279266 0x9e0fa8617004e 0x1f2049c0c903ed) (w 0x3fa42e489b9004e 0x6c48c89331252 0x6e01180c7010a 0xc6418140278b5e)) (q (w 0x280c10d8d730c8e 0xc30b81f51a26 0x9e0138f3c8137 0x30c6ec8f2d0fd1) (w 0xc74192835d124e 0x1f204ec00311f2 0xc3406482250136 0x1cc44b6872312ee))) (q (q (w 0xbfc48f809d0232 0x8c0428027119e 0x9e063801b0f76 0x6c01380ef1231) (w 0xb7437e8836804f 0x1cc47fc85dd084e 0x2314489896d0c92 0x6d40ca8f008137)) (q (w 0x25dc40b80c909a2 0x23142ca809b0d22 0x3fe204dc12f1226 0x30942878c990bba) (w 0x276191812f1d02 0xdec5d884790131 0x89c1b289df0ed2 0x32c06684bb0e62))))) (q (q (q (q (w 0x200c2b886fd02ba 0x1d342ee8d9705ba 0x218445a812f077e 0x266001843b1042) (w 0x27404c8c0b118d 0x22d421d87df1042 0xefc035809b0cde 0x3fa450086b31ffa)) (q (w 0x6c3dd80272162 0x6e06380850046 0x107457880c9002d 0xa41c884bb146a) (w 0x5e30a870d1276 0x8e03e89a31371 0xe445c08581016a 0x185446e88d30052))) (q (q (w 0x258467040278006 0x7fc4d2409984a6 0x2d403e8a7d04c6 0x1cc408c8321063e) (w 0xacc37a896d0e2e 0x53a04dc88b1292 0x9c49f809b00b2 0x214063801b002e)) (q (w 0x5cc41740598116 0xc74191883f00a2 0x12446848aaf0402 0x2a3449c899b044a) (w 0xdc413189b912d2 0x28d45c0807d083a 0xa41c88273016a 0x9c097808b00b2)))) (q (q (q (w 0x18540638085002e 0x6c51580030036 0x8e0018022802f 0x2d40118a2b1251) (w 0xa41c88b810b02 0x21400b8933125e 0x5e00d8615018e 0x29c100800d01c9)) (q (w 0xc30a80051a52 0x141c880c4800b 0x28ac01483910c2a 0xe440148b810b02) (w 0x6c30a80c7010a 0xe74510400d802e 0x23a200bc00d11ca 0x28ac69484191f66))) (q (q (w 0x185401483910976 0x5c00680bb0006 0x7d430b8098801b 0x36003800c802f) (w 0x6e20f85150ac1 0x1ada011c7a501f5 0x10401140278006 0x14dc03e40238e62)) (q (w 0x157407087868083 0x22c00690450b06 0x3840e6405191d6 0x1662ae90451a42) (w 0x146060866d00a1 0x2660018dd91f71 0x11ac02c903f166d 0x2b1c0064059a08a)))))))) (q (q (q (q (q (q (q (w 0x5ea04cc0990137 0x219c670409d8c92 0x1f430b81f51482 0x34028808b17d6) (w 0x6f403090d2814f 0x1e448f8d4706ba 0x2d9a05ac0a70116 0x35242bf83e70bea)) (q (w 0x273c38f89810f3e 0x97440586fb0f32 0xb84393872904b2 0xc3468482e505ce) (w 0x4c403e822502ba 0x21c448f882b06ba 0x411c08b8079123a 0x2d406483d51112))) (q (q (w 0x29c04c808b03e6 0x144006846b0c36 0x74c38840798006 0xc48687cd1052) (w 0x141482d8926816b 0x1dc7db84051f92 0x26403c806100fa 0x3423589bf014e)) (q (w 0x12d203cc00300a2 0x3422030c07900c2 0xd74490822504c6 0x1e603b891f1a8e) (w 0x20a40e881d30621 0xc235852b0f9a 0x11ac4df80790183 0x70403e8003039e)))) (q (q (q (w 0x249a061c08b001a 0x281c03b8f8d064a 0x2be406f8b230ef6 0x1e405a85050ad2) (w 0x70403e846b137e 0x3404580c3106a 0xc03080a700a2 0x18475680f280c3)) (q (w 0x64400b84b480c3 0x5e0458061135e 0x34030c66f0049 0x5c03cc09900a2) (w 0x73c41a40178136 0x5c18240998006 0x34028809900b2 0x37ba00bc0171442))) (q (q (w 0x36ac4df86d50182 0xc28f809908d6 0x3402f80170116 0x147455886ac80a3) (w 0x19ac01f40598a36 0x243420280b509f2 0x26423589bf00b2 0x5c04580510006)) (q (w 0x1e4143800d00be 0x49c49586c0801b 0x18f485a4017825e 0x1c8c4ef8a070c9e) (w 0xfe19287310e66 0x2c3a028cc3906a1 0xc2858ef71632 0x14e30b805280bf))))) (q (q (q (q (w 0x1e60018dd91a95 0x270a04cc671008d 0x14c768409b8b06 0x108c73c405383ea) (w 0x1f47b2800d0b76 0x2143388de100a6 0x3a3402984b4814f 0xa7c2af40a7814e)) (q (w 0x25dc06583cd0726 0x1bc039896d139e 0x21c440587310e72 0x10ac4d2891d119e) (w 0x1f47b280738846 0x3401b85c900a6 0xc6e1809a816b 0xb4c04280b5096a))) (q (q (w 0x41f41c183e70d2e 0x29c34786630f1a 0x378204dc003001a 0x26c74680a78ce2) (w 0x884080409b810a 0x2cfa05acd0915d6 0x1b1c1b7845d0a0e 0xb8c16f80b50642)) (q (w 0x21c417f880b00e6 0x10ac131891d119e 0x17247b284230852 0x70403e8eaf0976) (w 0x3404d84d7010a 0x1f464b8f7280e7 0x1e8411f405380a6 0x21c440580e303fe)))) (q (q (q (w 0x9145f5807700de 0x3ac425385870552 0x3d94131859f134a 0x32450e8c8f07ce) (w 0x1c6437c8a531fc2 0x260c3c1877d0e76 0x3abc00184d70976 0xacc02981c100fa)) (q (w 0x1be338845680a7 0x207c22f82910149 0xdbc1e6839304d2 0x6740748509053e) (w 0x130c25f807100ea 0x2962dd8e7e8137 0x29205ac6711179 0x14c4b340a580a6))) (q (q (w 0x2bfc57383508183 0x17ec4c187830e76 0x86440185830136 0x39fc17d89db04e2) (w 0x19d433888b910c2 0x198c1c1869705a6 0x2d483e878d0d1e 0x294060806f0006)) (q (w 0x1e40398053058e 0x14c3348085001a 0x1be006808500e6 0x1bc03e80770cd1) (w 0x21403980531d1a 0x1cc0298099001a 0x3cf2029c00d010a 0x255c46c806f810e)))))) (q (q (q (q (q (w 0xfc08c40738846 0x233c4938109064a 0x1724039803f9242 0x24a4037894080e7) (w 0x189203cc8d31236 0x9ac1aa4099877a 0x2662d58098814b 0x185c04c80631385)) (q (w 0x15843be8a531e7a 0x234446f88d90a16 0x24bc037895680c7 0x24e0498af080df) (w 0x12ec04d80371031 0x21c4a5888f0126 0x24e79e812f0cea 0xf2c0188ed50261))) (q (q (w 0x24ac43a8037101a 0x260c00d8f3d0976 0x1cc439c896d139e 0x24c49a83250232) (w 0x2462018c06300de 0x1e40398031007e 0x12cc4ef8c828063 0x158406480470ef2)) (q (w 0x4bc2858ef70ce2 0x259c1ad8e8b0006 0x14c0188e8d014e 0x233a018c085001a) (w 0x2f144ac403f82d2 0xd8440940538cba 0x18e1ac84bb09ae 0x135c18e85bd1015)))) (q (q (q (w 0x108c0108359112e 0x172401f812f00c6 0x44c40740639bc2 0x22ec07c831d0b7a) (w 0x1e6a037c5e300b6 0x15f42e582d90032 0x2dc2f388050976 0x23542b5811306b2)) (q (w 0x233c1df88af10ca 0x11da039c8d711a2 0x71c11c82a3117a 0xc3418582030572) (w 0x1cec366835306a2 0xc744c18af10f06 0x841ac88970976 0x1ce039812f0cea))) (q (q (w 0x12ec18e87631d65 0x44c1ac8897101a 0x18c03988b90042 0x14e02985e300de) (w 0x18e4ab80870349 0xc9408c83ad0e65 0xfc0318423124e 0x16ac4e1406f8b92)) (q (w 0x2fac2c08bf300fa 0x2fc415588d7103e 0x15fc39d8a59140e 0x1d043c187790ef6) (w 0x142c38087030ac2 0x219446f88cf11b2 0xacc006867511aa 0x252c261829e80e7))))) (q (q (q (q (w 0x3bdc57889d91032 0x3ac09780c901be 0x32d2049c2b30ce6 0x249a043c08702aa) (w 0x1cc03180870126 0x122031c00d0cea 0xe241cd83a71876 0x6c28887010e8a)) (q (w 0x294c4e789830ac2 0x1cc439b8739145e 0x24d449783250232 0x18c468892b1232) (w 0x19d4159807900de 0x34042803100a6 0xae43458b388093 0x255c3248977081a))) (q (q (w 0x3e32031c12f0846 0x25dc30282b919fa 0x249c192812f0c92 0x172401f80630212) (w 0xb5c05240639bc2 0x7741d1819680df 0xaac1d883930f22 0x181403340738252)) (q (w 0x1c4037807500e6 0x1cec4ef8a53140e 0x1e0c3bc877d0ef6 0x2364457850b0ac2) (w 0x235443288df119e 0x17c430288be80cf 0x22dc46083250a16 0x3bda037c12f118e)))) (q (q (q (w 0x27aa038c2c50572 0xe0c23783f9045e 0x1604314878507de 0x103a039c617122e) (w 0x1cc0e183ab18f6 0x1dc3ae807d031e 0x25dc57886f50976 0x1ce0018071025e)) (q (w 0x12dc22d838501b9 0x254440c84d70966 0x1cc0648605019e 0x1c4493800300e2) (w 0x18c33a806700de 0x2724871406780a6 0x1d400b406f8ac2 0xdba00bcb7305aa))) (q (q (w 0x294c03a81e50766 0x5a038c0170e6e 0x27403887830e76 0x99c03785150a22) (w 0x24b42f4888104d6 0x24bc49588750c0a 0x93200bc8d1064a 0x26f4328821f0b2e)) (q (w 0xae415e825700a2 0x76c25b888100fa 0x34449684d70bd2 0x3400b80c90c0a) (w 0xc9449788b91256 0x246449a800311a2 0xc4029806300ce 0x5e024800d010a))))))) (q (q (q (q (q (q (w 0x16c4a086571175 0x12400b88d31252 0x34042803100a6 0xc60e080a8802f) (w 0x12600184d3183d 0x22c2c1854b1cf1 0x18e006807f00a7 0x73c033c34b06b1)) (q (w 0x134c356406f8006 0x2e0a038c37d06fe 0x11a443440738006 0x7e41408b070706) (w 0x12741ac80731e92 0x17b409a83cf07b6 0x1ce30785810a96 0x73c29b87db0085))) (q (q (w 0x541b683790ace 0xdc4005836b0022 0x2f1473c40438006 0x12c1e240758cba) (w 0x1e243ab82a70afe 0x14441e08367073e 0x3e3434e81e50a2a 0x29645038a53139e)) (q (w 0x1ccc39b87390e46 0xc945ce81190e62 0x2144908075124e 0x1cc03f891f123a) (w 0x19d401880630086 0xc600b84e9001a 0x10e32e834b1741 0xc40018dd90969)))) (q (q (q (w 0x41f426b80e48063 0xc0058015143a 0x18e001832c8097 0x3403189db1cfd) (w 0xc433888b71e7a 0x2764282869480c7 0x2c2408b89dd015a 0x163c194865f0d5a)) (q (w 0xf543fa87950192 0xc057846b09d2 0x33c08b8af080e7 0x323c40280759612) (w 0xfc03984bb09ae 0xc012846b121e 0x15cc15a80b2807f 0xca428282cf0ca2))) (q (q (w 0x3240e9858f1052 0x11ac1ea87f50f2a 0x255c19280910b02 0x16f2039c00300de) (w 0x204c03ccb09022e 0xc9403984d7191e 0xc037846b12ae 0x276401981d280e7)) (q (w 0x1ab45848117015a 0x3242c783290cbe 0x160423583d50f2a 0x1d440c40338006) (w 0xcc25d84d7191e 0xc037846b031e 0xce3fa803280eb 0x45c39d853f15e1))))) (q (q (q (q (w 0x323c6f68b090f06 0x1f403a80330976 0x11ac039842300ee 0x1b3485040738006) (w 0x1ab43e882b51612 0x194432f869d00a2 0xf543ca858f0652 0x146001832508d6)) (q (w 0x135c64780791015 0x249c1928b9d00a2 0x1604042803f00e6 0x11ac01280af00de) (w 0x18c0188017121e 0x150a012c003001a 0x15d457080130912 0x41f406481b70966))) (q (q (w 0x23c009403f8006 0x41f401f823b0362 0x68447540138006 0x1ce0dc820c807f) (w 0x2804489806b0fee 0xfc0d080210cde 0x37ac359807280eb 0x1ce0d08075116a)) (q (w 0x6e42ba82cd1595 0x1afc28140758006 0x280405780590b02 0xfc0df81a100c2) (w 0x14c4463405980e6 0x1f02030cdeb017e 0x1ce60a850f0c76 0x1cc46385311bd5)))) (q (q (q (w 0x22d44b884b308b6 0x22bc05188211172 0x182039c0030342 0x1bc44f28a33140e) (w 0x208403980c90476 0x28c45a88b9115e 0x18602c81a10ce2 0x4e26783590025)) (q (w 0x1fac3f8801f1155 0x1eec2a9806b0fae 0x15d40dc88a906b2 0x16403084cf0042) (w 0x494415401f8006 0x7c48c8927123e 0x8445483590f76 0x281c51989e5099e))) (q (q (w 0x16403080130de2 0x2f9c411401f8006 0x234446788d711be 0x22a43788a33003e) (w 0x133c010801306b2 0xc03087bb00b2 0x7e31888b68027 0x4e00181a10026)) (q (w 0xee23586870075 0x1660098059037e 0x1d46f540618ce2 0x1640308971116a) (w 0x1722009c1a10026 0x2e7202cc5630c4e 0x157c15785e70f16 0x25b41dd8a070ef2)))))) (q (q (q (q (q (w 0x2c3c214842b0de2 0x24844bb8ef70a16 0x246448e891b124e 0x190c33a801300fe) (w 0x19742f080b680c3 0x3eec40540738342 0x1cc03080cf00fe 0x1e675a8d5c80c3)) (q (w 0x1f430b82750161 0x1e0c0d686f91fc2 0x12ec7e586271046 0x233c03587e100f2) (w 0x234c03988df11a2 0x135c03c40138026 0x18400980cf100a 0x18603f8a008027))) (q (q (w 0x4e00980798342 0x4c00181a1003d 0x113200fc6710027 0x7c023803f1d6a) (w 0xf52009c1a10026 0x324067880b09ae 0x5ec1148876803f 0xd408b80ff044a)) (q (w 0x1b642be85811612 0x11ac057806f00e2 0x376403e81a1121e 0x1fc00f8003119e) (w 0x4e00980790ce2 0x4c0d081c10119 0x2642009c0031206 0x7e1b8837706d6)))) (q (q (q (w 0x2b2a009c0070025 0xc03a853509be 0xfe21482ae806b 0x216c0d080ff1899) (w 0xf241fe877480df 0xc144407184b6 0x4c508807582b6 0x1961328064810f)) (q (w 0x4c0d080871081 0x23e13e8638811b 0x2842048c0030dd1 0x1ce338801300e6) (w 0x3b7a049c0131421 0xf1c3ec809980da 0x250c42d885d1036 0x4c421884b10aa))) (q (q (w 0xf404680930006 0x4c427862100e6 0x2340478092811b 0x23e80a879a811b) (w 0x2340d080131081 0x250a046c0131092 0x215442e841d146a 0xa404c884a8137)) (q (w 0x196a04cc0030fb2 0x393476f409d86e6 0x1f6404c84bb0a82 0x313404d881b035a) (w 0x4c421885510b6 0xf404680730006 0xf6009884f0c42 0x106a046c0030ae1))))) (q (q (q (q (w 0xc25940998006 0x28e0018b088137 0x18da052c0031b29 0xc58b40a78006) (w 0x2b6001852c8153 0x7f2058c0030ea1 0xc3b640b38006 0x2de00181a6816b)) (q (w 0xc9a05fc003041d 0xc20240c18006 0x4c31c8a108007 0x188401e80730b26) (w 0x1ce123854e807b 0x1f2058c2470161 0x91c18940c39c2a 0x1261238048818b))) (q (q (w 0x1f2037c24700dd 0x1c01e407d990a 0x31e5b0862a807b 0x4c0d0803d1081) (w 0x185404a8086807b 0xf40ab8d3f010f 0x256049803d0a62 0xd43ec806d0185)) (q (w 0x1b403e8d62806b 0x2f8440d80bf0fb2 0x313401a884d050a 0x1b4079403590b6) (w 0x210c42580351c0a 0x188404385530026 0xd6049803d012a 0xd435285930c71)))) (q (q (q (w 0x19d40c580930c42 0x4c420803d0126 0xd66a980138342 0x210a01ec1af017d) (w 0x1f600988c900c6 0x213a043c12d02b5 0x239a049c01303f6 0x17e47488f500be)) (q (w 0x4c464802511a5 0x2fe5828028812b 0x179c4e781830e41 0x30e75886c90e72) (w 0x20b428285e71f05 0x30e061831d112e 0x3fb402680bf119e 0x236400988c90ce2))) (q (q (w 0x2342026c8d301e6 0x1c425d84d7040e 0xacc04a815b0052 0x234c13188cd0ce2) (w 0x13433788dd11be 0x4c46488d901e6 0xa545f5404d9086 0x3cc026866f11ba)) (q (w 0x34508404d800e 0x4c01240958026 0x32626b8028817f 0x354a05ac3910169) (w 0x3cc0138615017e 0x9c30a8eaf0026 0x30c42540cb81e6 0x336422884f10aa))))))))) (q (q (q (q (q (q (q (w 0x4c06580d1850e 0x1c07980950ce2 0x356041894081a7 0x1c440380cf00bd) (w 0x17e76480870192 0x135c08b8661100d 0xb3c01980030976 0x4c47182b3015e)) (q (w 0x2ec28580c68067 0x57c02b803311ce 0x19c4422805f11ca 0x18844768095009a) (w 0x4c47480d311ea 0x26143484033800e 0x12ec40388e70c4e 0x56c01480c900e2))) (q (q (w 0x23a40198d5311c6 0x134069809511ea 0x4c42280130ce2 0x2d40ad4033800e) (w 0x4c42d8057804a 0x17e159804b1d92 0x3b24019801300ad 0x15e04a82b30096)) (q (w 0xe4403880050125 0x34c338862102b6 0x1604a82b30096 0xeec25d808f1649) (w 0x2bc3ba857d00a2 0x212c08d85050206 0x15c7308c4d000a 0x19c4310805f064a)))) (q (q (q (w 0x134019809501a6 0x1c41ab40058566 0x94064815b1026 0x12c002895710aa) (w 0x34c33882b30026 0xaa002c033012a 0x56c407807100b6 0x13433880130192)) (q (w 0x34c4a08901012a 0x28c08b802a804b 0x14426b8c8f101e 0x9400b80af08d6) (w 0x24043068941109e 0x19c41598013000a 0x25431080d3009a 0x245c03a40058066))) (q (q (w 0x92c1658096802f 0x17ac38983a708fa 0x2dec0118ded1b3a 0x1ebc00b89270222) (w 0x252c82a82b70f06 0x34c0268951111e 0x98c31080950cea 0x398200bc0050066)) (q (w 0x5c15d8039017e 0x254026867104c6 0x5e31080050066 0x9648580750129) (w 0x5c01280bf10a9 0x35449c40178066 0x188400280171276 0x1c01980d3009a))))) (q (q (q (q (w 0x3cc26d8d3e800b 0x62c01d82950042 0x1404a86710cea 0x6bc39886a0802f) (w 0xf4c7f080ab12da 0x8461e83590026 0xa54267803505b2 0x19d40c5804d0076)) (q (w 0xbc07980950ce2 0x216a00bc005002e 0x5c42a88530106 0xa542678359006a) (w 0x140268671012a 0x16003862101e6 0x3a142fe8c8f0b69 0x10c08a4017818a))) (q (q (w 0x163218004804b 0xae1be814d1831 0x4c45880631081 0x122017c287000a) (w 0x4c18240338b72 0x7201cc287005e 0x438585c305c6 0x1425f84c30796)) (q (w 0xb4c768400184c6 0x14041f380010b46 0x78c21189b9140a 0x16940008054803b) (w 0x35f454983850bd6 0x3e140f1801d109a 0x1c4c5178a590ffa 0x216c0118fc50066)))) (q (q (q (w 0x26e413181db10b2 0x214c21180f3044a 0x21244258855109e 0xe4018883b10a2) (w 0x4c2c1802f00fa 0x2162000c2870116 0x76c4dc885b019a 0x215442788530846)) (q (w 0x210c42888451096 0x22c00080f30196 0x233a000c2870026 0x342200ec287080e) (w 0x233c7ce801d06ba 0x136a011c2870026 0xbe42480a7057e 0xd2018c28717d5))) (q (q (w 0xc8c7a14039850e 0x206c191809e8087 0x20ec01784270332 0x19b41318e611a7e) (w 0x216442a8843108a 0x340008287000a 0x2a2024c0f30026 0x2dfc6cb844308c6)) (q (w 0x402482871596 0x34241128fda809b 0xc475c804304c6 0x160c019804d0046) (w 0xf401c82630116 0x8e000804901e6 0x1e944d28ad10c49 0x8c69f40318e62)))))) (q (q (q (q (q (w 0x21da011c0f3050e 0x29642d68077003a 0x15fc131841d0062 0x843a0803516fe) (w 0xec38083590f76 0x19d41438005099e 0x8c00080f30092 0x147f780f2800b)) (q (w 0x344244005850e 0x1406b80050026 0x604280070002 0x4fc00040058286) (w 0x4e14b8000801b 0x200ec33b0001 0x1fb400040238e4a 0xce6ed80008063))) (q (q (w 0x201ac8010001 0x20c400040398662 0x10e0ac8000807b 0x2024c83d0001) (w 0x2b4000404d9d12 0x156058800080a3 0x202bc0b30001 0x13bc000404f809e)) (q (w 0x17e060800080b7 0x2031c0d90001 0x354c07940018486 0x1d60998e7880e3) (w 0x381410582bf0419 0x32fa03dc07b109e 0x3cc33880470052 0xbc40f7804e808f)))) (q (q (q (w 0x1fc0298046809f 0x358a029c0f30172 0x26d40238053009e 0x3ca023c28700a6) (w 0x145c368404fa01e 0x3cc00b807280a7 0x213c33d85a2802f 0x11c03f805680fb)) (q (w 0x202c16c88b68107 0x19e0238066810f 0x24641ac84bb0031 0x21c5eb873900ce) (w 0x246c40588b71402 0x3d403f891d10e2 0x126a00cc04701e6 0x11c0798019004a))) (q (q (w 0x136200cc0710f26 0x14644483f300a2 0x14408482af00b1 0x2ab40f281170852) (w 0x281c52989cf02f6 0x1ccc39b873912da 0x14e47a58bd70e62 0x1e4c02380f301ea)) (q (w 0x249c48d891d00e2 0x202c067808b123e 0x388202cc8b70cde 0x180c039808784fe) (w 0x280403487e900b2 0x11c04580f300fe 0x9406640198032 0x2dea012c04701e6))))) (q (q (q (q (w 0x3cc62680f52066 0x1a0c40d4059808e 0x144002800d016e 0x2841dc400588d6) (w 0x189c83184ed0986 0x144268103050a 0x1ce44ef89cf0036 0x180c12b83550e62)) (q (w 0x284c012885b00b2 0x21443c9808b008e 0x210416c884f1096 0x1600c87fd00e2) (w 0x112422184650db1 0x843f48b7f08a6 0x1fc500803b00d2 0x6600280f3008e))) (q (q (w 0x313407a9033094d 0x216c046841d028a 0x133c01d83590042 0xb6407980471426) (w 0x211400388410ffa 0x1604580050032 0x21442a40198106 0x3cc012819b00fa)) (q (w 0x11c00280570026 0x6e00c88450f26 0x1b24169831d0001 0x3cc62680f500b2) (w 0x213c042804700ae 0x64422804700c6 0x1404587930036 0x6600c88448003)))) (q (q (q (w 0x23455f805d0111 0x1f6410c82131b2e 0xb240f7806d006a 0x16c01e87671ac6) (w 0x15c00980270da6 0x6e07980470106 0x10c20e831d1101 0xf4010876716fe)) (q (w 0x17a4131805f0076 0x20c429801b00c6 0x1c023808501ea 0x12440d402581e6) (w 0x6ec18e8333007a 0x18c2f4802510b2 0x98c04188530036 0x1c04280f50032))) (q (q (w 0x22c002804701e6 0x92455640018002 0x1df452c8a530b9e 0x2002c6a70ef2) (w 0x19c0104001850e 0x2f200cc047112e 0x7407980190342 0x34fa00ec0010033)) (q (w 0x6e403a402580f6 0x12ec21b40359a7e 0x34052817b1056 0x14402a846b022e) (w 0x40d0804701e6 0xee00e89270116 0x130c4ec8a07007d 0x4747e5811f0de2))))))) (q (q (q (q (q (w 0x1fa403a81ad1056 0x3cc48c810900ca 0x24740678675008e 0x448d803b124e) (w 0x22c00e891f019e 0x1fc7a58921006a 0x1824079808b003a 0x3cc55d8001004e)) (q (w 0x1b1c04e8c78806b 0xcd412f8a071726 0x46c2b2877b0482 0x12ec28b8ded16de) (w 0x11ac00680a51036 0x40d0805500a2 0x20ec023867501e6 0x7442d885310a2))) (q (q (w 0xee42584230116 0xec42682850009 0x7442d885301e6 0x1642584230116) (w 0x2154002802501e5 0x22c00e80f300de 0x1600080270c12 0x6840028035197d)) (q (w 0x2002c00101e6 0x684509800500f2 0x1c14380050002 0x11bc06d809a8003) (w 0x44a002c0470002 0x13a00ec001008e 0x1372012c0010192 0xb3c00140278056)))) (q (q (q (w 0x249a001c00d008e 0x247c187902106ea 0x11c06480f500fe 0x3600e80f30002) (w 0xae03b80c91235 0x21400080f3001a 0x9604580250006 0x2bec00b80870905)) (q (w 0x40648d52802f 0x22c006403581e6 0x24e41ba893a801b 0x295400689410586) (w 0x9400e803501e6 0xc7478d400d8116 0x21cc03283750fd2 0x42401c8919123e))) (q (q (w 0x2440108f3100ee 0x135c064800501ea 0x7407980470002 0xd4006802b0116) (w 0x190c012800101e6 0x30c14388b6800b 0x3607988c1008e 0x17a47c180c9116d)) (q (w 0x230400688c70a16 0x22fc45c88b10002 0x24f2006c0f30116 0x4023865d004e) (w 0x3430485b3002e 0x1445d80f30116 0x3440794005804a 0x3e0a006c005008e))))) (q (q (q (q (w 0x324001884b1b32 0x216c62680531036 0x3cc0008855001a 0x14429884f108a) (w 0x2802001c0850116 0xc0008077005a 0xe0018a1301e6 0x11fc00040058106)) (q (w 0x26e2006c0470026 0x216404288551286 0x3cc02380570816 0x14422884f001a) (w 0x175a001c0070006 0xc0008047036a 0x1e0648d3e800b 0x184002800101e6))) (q (q (w 0xc00084d10052 0x40178006800b 0xc0028a1301e6 0x42718036800b) (w 0x8c2ce8030800f 0x134406f801b021a 0x1400380470002 0xa1c00c80038006)) (q (w 0x3cc0998fd8800b 0x1e00080030366 0x351400780090089 0x1c0008003008e) (w 0x14079808b00aa 0x132002c0f31a7e 0xc0d980330266 0x68424d40018002)))) (q (q (q (w 0x450980f30006 0x34fc00181a1000a 0xdc4000c28701e6 0x1600580008007) (w 0x2003c36b0001 0x5400040098022 0x361b680008017 0x24002800b028d)) (q (w 0x2e0f680008013 0x104764804b003d 0x2c00380030002 0x7b4040858c8007) (w 0xc47c884900d6 0x600280010012 0x1c00086150131 0x1a))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h79 h86 h90 h95 h107 h114 h115 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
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
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3922,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z974 18),(R u98 Z1944 98),(R (R Z2802 u86 86) u114 114)⟩,⟨⟨Z395,Z4008,Z395,Z395⟩,Z1228,(R u34 Z2132 34),(R u59 Z3081 59)⟩,⟨⟨Z601,Z4086,Z601,Z601⟩,(R Z1444 u90 90),(R Z2327 u125 125),Z3493⟩,⟨Z779,(R u98 Z1739 98),(R u115 Z2525 115),Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3944,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1025,Z2016,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4025,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1286 u90 90),(R u107 Z2201 107),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z625,Z4110,Z625,Z625⟩,Z1502,Z2359,Z3579⟩,⟨Z795,(R u34 Z1810 34),(R (R u115 Z2641 115) u123 123),Z3817⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3964 u79 79),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1087 18),Z2051,Z2946⟩,⟨⟨Z486,Z4046,Z486,Z486⟩,Z1369,Z2240,Z3323⟩,⟨⟨Z663,Z4140,Z663,Z663⟩,(R (R Z1547 u86 86) u90 90),Z2379,Z3633⟩,⟨(R Z827 u79 79),Z1867,Z2691,Z3861⟩⟩,⟨⟨⟨Z288,Z3983,Z288,Z288⟩,Z1190,(R Z2088 u43 43),Z2997⟩,⟨⟨(R u107 Z554 107),Z4065,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1407,Z2267,Z3434⟩,⟨Z713,Z1659,(R (R Z2459 u47 47) u64 64),Z3688⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90) u114 114),Z1901,(R Z2750 u125 125),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z985 18),Z1955,(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨(R Z402 u71 71),Z4012,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1235,(R u98 Z2148 98),Z3111⟩,⟨⟨Z611,Z4095,Z611,Z611⟩,(R (R Z1469 u31 31) u61 61),Z2331,Z3505⟩,⟨Z783,(R u107 Z1777 107),(R u34 (R u18 Z2560 18) 34),Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3948,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1044,Z2025,Z2897⟩,⟨⟨(R u65 Z437 65),Z4031,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1299 18),(R u107 Z2209 107),Z3223⟩,⟨⟨Z631,Z4124,Z631,Z631⟩,Z1509,Z2364,Z3595⟩,⟨Z815,(R u98 Z1826 98),(R (R u115 Z2646 115) u123 123),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3968 u79 79),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u7 Z1132 7),Z2055,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z512,Z4050,Z512,Z512⟩,(R (R Z1389 u95 95) u123 123),(R u107 Z2252 107),Z3335⟩,⟨⟨(R Z667 u79 79),Z4149,(R Z667 u79 79),(R Z667 u79 79)⟩,Z1606,(R u127 (R u107 Z2414 107) 127),Z3641⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,Z2710,Z3874⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3987,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1198,Z2096,(R (R Z3016 u90 90) u114 114)⟩,⟨⟨Z575,Z4070,Z575,Z575⟩,Z1425,Z2276,Z3452⟩,⟨Z717,(R u34 (R u1 Z1669 1) 34),Z2465,Z3706⟩,⟨Z949,(R u34 Z1906 34),Z2755,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3935,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1000 82),Z2005,(R u127 Z2846 127)⟩,⟨⟨Z406,Z4016,Z406,Z406⟩,Z1254,(R u98 Z2158 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z615,Z4099,Z615,Z615⟩,Z1478,Z2341,Z3525⟩,⟨Z787,(R u115 (R u107 Z1789 107) 115),(R u115 Z2624 115),Z3799⟩⟩,⟨⟨⟨Z172,Z3956,Z172,Z172⟩,Z1069,Z2040,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z447 65),Z4035,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1311,(R u107 Z2218 107),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z637,Z4130,Z637,Z637⟩,Z1515,Z2369,Z3614⟩,⟨Z819,(R u98 Z1836 98),(R Z2671 u51 51),Z3847⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3973 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1179 u71 71) u95 95),Z2059,Z2965⟩,⟨⟨Z520,Z4055,Z520,Z520⟩,(R (R Z1393 u95 95) u123 123),(R u107 Z2256 107),Z3359⟩,⟨⟨Z694,Z4161,Z694,Z694⟩,(R (R Z1629 u31 31) u64 64),(R u127 (R u107 Z2425 107) 127),Z3651⟩,⟨(R u82 (R u65 Z864 65) 82),Z1887,(R (R Z2726 u55 55) u61 61),Z3879⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3993,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1214,Z2109,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z590,Z4076,Z590,Z590⟩,Z1429,(R (R Z2300 u47 47) u61 61),Z3462⟩,⟨Z721,(R u98 (R u65 Z1695 65) 98),(R Z2482 u128 128),Z3739⟩,⟨(R u115 Z953 115),(R u34 Z1918 34),Z2762,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3939,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z1010 82),(R Z2009 u71 71),(R u127 Z2852 127)⟩,⟨⟨(R u1 Z415 1),Z4020,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1277,Z2166,Z3177⟩,⟨⟨Z619,Z4104,Z619,Z619⟩,(R (R Z1497 u95 95) u125 125),Z2354,Z3543⟩,⟨Z791,Z1799,(R u115 Z2632 115),Z3806⟩⟩,⟨⟨⟨Z184,Z3960,Z184,Z184⟩,(R u18 Z1077 18),Z2044,(R u59 Z2915 59)⟩,⟨⟨Z455,Z4040,Z455,Z455⟩,(R u59 Z1351 59),(R (R u107 Z2222 107) u123 123),Z3317⟩,⟨⟨Z651,Z4136,Z651,Z651⟩,Z1529,Z2375,Z3618⟩,⟨Z823,Z1850,(R u115 Z2681 115),Z3852⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z3979 u79 79),(R Z244 u71 71),(R Z244 u71 71)⟩,Z1184,Z2063,Z2978⟩,⟨⟨Z541,Z4061,Z541,Z541⟩,Z1400,Z2261,Z3417⟩,⟨⟨Z701,Z4165,Z701,Z701⟩,(R (R Z1654 u95 95) u128 128),Z2450,Z3680⟩,⟨(R u18 Z890 18),Z1894,Z2736,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u7 Z323 7),Z3999,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1218,(R u34 Z2122 34),(R u59 Z3074 59)⟩,⟨⟨Z597,Z4080,Z597,Z597⟩,Z1439,(R Z2323 u125 125),Z3467⟩,⟨(R u7 Z735 7),(R u98 Z1731 98),(R Z2486 u128 128),Z3758⟩,⟨(R u115 Z963 115),(R u98 Z1937 98),Z2782,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3923,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z981 18),(R u98 Z1948 98),(R (R Z2804 u86 86) u114 114)⟩,⟨⟨Z398,Z4009,Z398,Z398⟩,(R Z1229 u86 86),(R u34 Z2135 34),Z3085⟩,⟨⟨Z604,Z4089,Z604,Z604⟩,(R Z1446 u90 90),(R Z2328 u125 125),Z3495⟩,⟨Z780,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2539 u114 114),Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3945,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1032,Z2019,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4026,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),(R u107 Z2203 107),Z3220⟩,⟨⟨Z627,Z4111,Z627,Z627⟩,Z1503,Z2361,Z3589⟩,⟨Z796,(R u34 Z1811 34),(R (R u115 Z2642 115) u123 123),Z3823⟩⟩,⟨⟨⟨Z194,(R Z3965 u79 79),Z194,Z194⟩,(R u18 Z1089 18),Z2052,Z2947⟩,⟨⟨Z498,Z4047,Z498,Z498⟩,Z1370,Z2241,Z3325⟩,⟨⟨Z664,Z4143,Z664,Z664⟩,(R (R Z1548 u86 86) u90 90),Z2380,Z3635⟩,⟨(R Z828 u79 79),Z1868,Z2693,Z3866⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z3984,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1191,(R u107 Z2091 107),Z3003⟩,⟨⟨(R u107 Z558 107),Z4066,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1411,Z2268,Z3437⟩,⟨Z714,(R u34 (R u1 Z1663 1) 34),(R (R Z2460 u47 47) u64 64),Z3697⟩,⟨Z917,Z1903,(R Z2751 u125 125),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3928,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z997 82),Z1958,(R u127 Z2840 127)⟩,⟨⟨(R Z403 u71 71),Z4013,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1236,(R u98 Z2151 98),Z3113⟩,⟨⟨Z612,Z4096,Z612,Z612⟩,(R (R Z1470 u31 31) u61 61),Z2332,Z3506⟩,⟨Z784,(R u115 Z1778 115),(R u34 (R u18 Z2561 18) 34),Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3949,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1063,Z2028,Z2901⟩,⟨⟨(R u65 Z440 65),Z4032,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1303 18),(R u107 Z2211 107),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z632,Z4125,Z632,Z632⟩,Z1510,Z2365,Z3596⟩,⟨Z816,(R u98 Z1827 98),Z2647,Z3830⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3969 u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1151 u31 31) u55 55),Z2056,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z513,Z4051,Z513,Z513⟩,(R (R Z1390 u95 95) u123 123),(R u107 Z2253 107),Z3337⟩,⟨⟨(R Z668 u79 79),Z4151,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1617,(R u127 Z2416 127),Z3642⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,(R (R Z2721 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3988,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1200,(R u107 Z2102 107),(R (R Z3017 u90 90) u114 114)⟩,⟨⟨Z586,Z4071,Z586,Z586⟩,Z1426,Z2283,Z3456⟩,⟨Z718,(R u98 (R u65 Z1689 65) 98),Z2472,Z3733⟩,⟨(R u115 Z950 115),(R u34 Z1910 34),Z2756,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1007 82),(R Z2006 u71 71),(R u127 Z2847 127)⟩,⟨⟨(R u1 Z408 1),Z4017,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1259,(R u98 Z2160 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z616,Z4100,Z616,Z616⟩,Z1479,Z2342,Z3536⟩,⟨Z788,(R u107 Z1790 107),(R u115 Z2626 115),Z3800⟩⟩,⟨⟨⟨Z174,Z3957,Z174,Z174⟩,(R Z1070 u86 86),Z2041,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4036,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,(R (R u107 Z2219 107) u123 123),(R Z3229 u128 128)⟩,⟨⟨Z638,Z4131,Z638,Z638⟩,Z1516,Z2370,Z3615⟩,⟨Z820,(R u98 Z1837 98),(R u115 Z2678 115),Z3848⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3976 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1180 u71 71) u95 95),Z2060,Z2966⟩,⟨⟨Z524,Z4056,Z524,Z524⟩,Z1394,(R u107 Z2257 107),Z3382⟩,⟨⟨Z695,Z4162,Z695,Z695⟩,(R (R Z1630 u31 31) u64 64),Z2435,Z3661⟩,⟨(R u82 (R u65 Z866 65) 82),Z1888,Z2730,Z3881⟩⟩,⟨⟨⟨(R u7 Z317 7),Z3994,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1215,Z2115,(R u59 (R (R Z3042 u43 43) u51 51) 59)⟩,⟨⟨Z593,Z4077,Z593,Z593⟩,Z1430,(R (R Z2302 u47 47) u61 61),Z3463⟩,⟨Z722,(R u34 Z1720 34),Z2483,Z3741⟩,⟨Z960,(R u34 Z1922 34),Z2778,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3940 u79 79),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1011 82),(R Z2010 u71 71),Z2859⟩,⟨⟨(R u1 Z420 1),Z4021,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1280,(R u107 Z2197 107),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z620,Z4105,Z620,Z620⟩,(R (R Z1499 u95 95) u125 125),Z2356,Z3553⟩,⟨Z792,(R u34 Z1801 34),(R u115 Z2633 115),Z3808⟩⟩,⟨⟨⟨Z185,(R Z3961 u79 79),Z185,Z185⟩,(R u18 Z1081 18),Z2045,(R u59 Z2916 59)⟩,⟨⟨Z462,Z4041,Z462,Z462⟩,(R u59 Z1356 59),Z2223,Z3318⟩,⟨⟨Z652,Z4137,Z652,Z652⟩,Z1530,Z2376,Z3619⟩,⟨(R Z824 u79 79),Z1852,(R u115 Z2682 115),Z3854⟩⟩,⟨⟨⟨Z275,(R Z3980 u79 79),Z275,Z275⟩,Z1186,Z2064,Z2989⟩,⟨⟨(R u107 Z542 107),Z4062,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1401,Z2262,Z3424⟩,⟨⟨Z707,Z4166,Z707,Z707⟩,(R (R Z1655 u95 95) u128 128),Z2453,Z3682⟩,⟨(R u18 Z891 18),Z1898,Z2739,Z3899⟩⟩,⟨⟨⟨Z353,Z4000,Z353,Z353⟩,Z1225,(R u34 Z2125 34),(R u59 Z3075 59)⟩,⟨⟨Z598,Z4083,Z598,Z598⟩,Z1440,Z2324,Z3488⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1732 98),(R Z2487 u128 128),Z3759⟩,⟨Z964,(R u98 Z1938 98),Z2787,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3924,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z982 18),(R u98 Z1949 98),(R (R Z2805 u86 86) u114 114)⟩,⟨⟨(R Z400 u71 71),Z4010,(R Z400 u71 71),(R Z400 u71 71)⟩,(R Z1230 u86 86),(R u34 Z2137 34),Z3091⟩,⟨⟨Z606,Z4093,Z606,Z606⟩,Z1447,Z2329,Z3496⟩,⟨Z781,Z1746,(R u34 (R u18 Z2551 18) 34),Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3946,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,Z2020,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z429,Z4029,Z429,Z429⟩,(R u18 Z1296 18),(R u107 Z2205 107),Z3221⟩,⟨⟨Z628,Z4112,Z628,Z628⟩,Z1504,Z2362,Z3591⟩,⟨Z797,(R u34 Z1812 34),(R (R u115 Z2644 115) u123 123),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3966 u79 79),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u18 Z1094 18),Z2053,Z2948⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4048,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,Z1375,Z2242,Z3327⟩,⟨⟨(R Z665 u79 79),Z4145,(R Z665 u79 79),(R Z665 u79 79)⟩,(R (R Z1551 u86 86) u90 90),Z2381,Z3637⟩,⟨(R u18 (R u1 Z833 1) 18),Z1874,(R Z2699 u114 114),Z3868⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3985,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1192,(R u107 Z2093 107),(R (R Z3013 u90 90) u114 114)⟩,⟨⟨(R Z559 u79 79),Z4067,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1412,Z2269,Z3439⟩,⟨Z715,(R u34 (R u1 Z1666 1) 34),(R Z2461 u64 64),Z3703⟩,⟨(R Z941 u51 51),Z1904,(R Z2752 u125 125),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3930,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),(R u7 Z1962 7),(R u127 Z2841 127)⟩,⟨⟨(R Z404 u71 71),Z4014,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1247,(R u98 Z2154 98),Z3117⟩,⟨⟨Z613,Z4097,Z613,Z613⟩,(R (R Z1471 u31 31) u61 61),Z2333,Z3521⟩,⟨Z785,(R u115 (R u107 Z1780 107) 115),(R u115 Z2621 115),Z3793⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3951,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1064,Z2031,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4033,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1305 18),(R u107 Z2214 107),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z633,Z4128,Z633,Z633⟩,Z1513,Z2367,Z3604⟩,⟨Z817,(R u98 Z1828 98),Z2664,Z3831⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3971 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1176 u71 71) u95 95),Z2057,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z517,Z4052,Z517,Z517⟩,(R Z1391 u123 123),(R u107 Z2254 107),Z3339⟩,⟨⟨(R Z670 u79 79),Z4158,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1620,(R u127 (R u107 Z2420 107) 127),Z3644⟩,⟨(R u82 (R u65 Z859 65) 82),Z1882,(R (R Z2722 u55 55) u61 61),Z3877⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3991,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1202,(R u107 Z2103 107),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z587,Z4074,Z587,Z587⟩,Z1427,(R (R Z2297 u47 47) u61 61),Z3458⟩,⟨Z719,(R u98 (R u65 Z1692 65) 98),Z2474,Z3735⟩,⟨Z951,(R u34 Z1911 34),Z2757,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3937,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1008 82),(R Z2007 u71 71),(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨(R u1 Z411 1),Z4018,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1273,(R u98 Z2161 98),(R Z3121 u123 123)⟩,⟨⟨Z617,Z4101,Z617,Z617⟩,(R (R Z1495 u95 95) u125 125),Z2343,Z3538⟩,⟨Z789,(R u115 Z1791 115),(R u115 Z2627 115),Z3801⟩⟩,⟨⟨⟨Z175,Z3958,Z175,Z175⟩,(R Z1072 u86 86),Z2042,Z2912⟩,⟨⟨(R u65 Z450 65),Z4037,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u59 Z1345 59),(R (R u107 Z2220 107) u123 123),(R u127 Z3260 127)⟩,⟨⟨Z639,Z4132,Z639,Z639⟩,Z1519,Z2371,Z3616⟩,⟨Z821,(R u98 Z1838 98),(R u115 Z2679 115),Z3849⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3977 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1181 u71 71) u95 95),Z2061,Z2972⟩,⟨⟨Z529,Z4057,Z529,Z529⟩,Z1395,(R u107 Z2258 107),Z3405⟩,⟨⟨Z698,Z4163,Z698,Z698⟩,(R (R Z1631 u31 31) u64 64),Z2446,Z3663⟩,⟨(R u18 Z886 18),Z1892,Z2732,Z3895⟩⟩,⟨⟨⟨(R u7 Z318 7),Z3997,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1216,Z2117,Z3071⟩,⟨⟨Z594,Z4078,Z594,Z594⟩,Z1437,Z2307,Z3464⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),(R Z2484 u128 128),Z3745⟩,⟨(R u115 Z961 115),(R u98 Z1932 98),Z2779,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3942,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1012 82),Z2011,Z2871⟩,⟨⟨(R u1 Z421 1),Z4022,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1282 u90 90),(R u107 Z2198 107),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z621,Z4106,Z621,Z621⟩,Z1500,Z2357,Z3560⟩,⟨Z793,(R u34 Z1802 34),(R u115 Z2636 115),Z3809⟩⟩,⟨⟨⟨Z186,(R Z3962 u79 79),Z186,Z186⟩,(R u18 Z1082 18),Z2046,Z2922⟩,⟨⟨(R Z483 u2 2),Z4042,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u59 Z1357 59),Z2235,Z3319⟩,⟨⟨Z653,Z4138,Z653,Z653⟩,Z1536,Z2377,Z3620⟩,⟨(R Z825 u79 79),Z1854,(R u115 Z2683 115),Z3857⟩⟩,⟨⟨⟨Z277,Z3981,Z277,Z277⟩,Z1187,Z2070,Z2992⟩,⟨⟨(R u107 Z547 107),Z4063,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1404,Z2265,Z3427⟩,⟨⟨Z709,Z4167,Z709,Z709⟩,(R (R Z1656 u95 95) u128 128),(R (R Z2456 u47 47) u64 64),Z3684⟩,⟨(R u18 (R Z900 u2 2) 18),Z1899,(R Z2747 u125 125),Z3900⟩⟩,⟨⟨⟨(R u7 Z361 7),Z4003,(R u7 Z361 7),(R u7 Z361 7)⟩,Z1226,(R u34 Z2128 34),(R u59 Z3079 59)⟩,⟨⟨Z599,Z4084,Z599,Z599⟩,(R Z1441 u90 90),(R Z2325 u125 125),Z3489⟩,⟨Z777,(R u98 Z1735 98),Z2488,Z3761⟩,⟨Z970,(R u98 Z1942 98),Z2793,(R Z3919 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3925,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z983 18),(R u98 Z1950 98),(R u127 Z2834 127)⟩,⟨⟨(R Z401 u71 71),Z4011,(R Z401 u71 71),(R Z401 u71 71)⟩,(R Z1231 u86 86),(R u98 Z2145 98),(R Z3097 u64 64)⟩,⟨⟨Z610,Z4094,Z610,Z610⟩,Z1455,Z2330,Z3498⟩,⟨Z782,(R (R Z1770 u43 43) u51 51),(R u34 (R u18 Z2557 18) 34),Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3947,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1043,Z2021,Z2888⟩,⟨⟨(R u65 Z434 65),Z4030,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1297 18),(R u107 Z2207 107),Z3222⟩,⟨⟨Z630,Z4113,Z630,Z630⟩,Z1507,Z2363,Z3594⟩,⟨Z814,(R u34 Z1813 34),(R (R u115 Z2645 115) u123 123),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3967 u79 79),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1129,Z2054,Z2958⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4049,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1381,(R u107 Z2250 107),Z3328⟩,⟨⟨(R Z666 u79 79),Z4147,(R Z666 u79 79),(R Z666 u79 79)⟩,(R (R Z1552 u86 86) u90 90),(R u127 Z2411 127),Z3639⟩,⟨(R u18 (R u1 Z836 1) 18),Z1877,Z2700,Z3873⟩⟩,⟨⟨⟨(R u7 Z307 7),Z3986,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1197,(R u107 Z2094 107),(R (R Z3015 u90 90) u114 114)⟩,⟨⟨Z565,Z4069,Z565,Z565⟩,Z1413,Z2275,Z3445⟩,⟨Z716,(R u34 (R u1 Z1668 1) 34),Z2462,Z3704⟩,⟨Z948,Z1905,Z2753,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3931,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z999 82),(R (R Z1979 u47 47) u55 55),(R u127 (R u115 Z2843 115) 127)⟩,⟨⟨Z405,Z4015,Z405,Z405⟩,Z1248,(R u98 Z2157 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z614,Z4098,Z614,Z614⟩,(R (R Z1473 u31 31) u61 61),Z2339,Z3524⟩,⟨Z786,(R u107 Z1781 107),(R u115 Z2623 115),Z3794⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3952,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1065,Z2039,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z446 65),Z4034,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1306 18),(R (R u107 Z2217 107) u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z634,Z4129,Z634,Z634⟩,Z1514,Z2368,Z3613⟩,⟨Z818,(R u98 Z1829 98),Z2665,Z3832⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3972 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1177 u95 95),Z2058,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z518,Z4053,Z518,Z518⟩,(R (R Z1392 u95 95) u123 123),(R u107 Z2255 107),Z3341⟩,⟨⟨Z671,Z4160,Z671,Z671⟩,(R (R Z1628 u31 31) u64 64),(R u127 Z2422 127),Z3649⟩,⟨(R u82 (R u65 Z862 65) 82),Z1886,(R (R Z2724 u55 55) u61 61),Z3878⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3992,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1213,(R u107 Z2106 107),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z588,Z4075,Z588,Z588⟩,Z1428,(R (R Z2299 u47 47) u61 61),Z3460⟩,⟨Z720,(R u98 (R u65 Z1694 65) 98),Z2476,Z3738⟩,⟨(R u115 Z952 115),(R u34 Z1916 34),Z2761,Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3938,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1009 82),(R Z2008 u71 71),(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨(R u1 Z414 1),Z4019,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1274,(R u98 Z2163 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z618,Z4102,Z618,Z618⟩,(R (R Z1496 u95 95) u125 125),Z2345,Z3540⟩,⟨Z790,(R u115 (R u107 Z1792 107) 115),(R u115 Z2630 115),Z3803⟩⟩,⟨⟨⟨Z176,Z3959,Z176,Z176⟩,(R Z1074 u86 86),Z2043,(R u59 Z2914 59)⟩,⟨⟨(R u65 Z452 65),Z4038,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u59 Z1350 59),(R (R u107 Z2221 107) u123 123),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z650,Z4133,Z650,Z650⟩,Z1525,Z2374,Z3617⟩,⟨Z822,(R u98 Z1839 98),(R u115 Z2680 115),Z3850⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3978 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1182,Z2062,Z2977⟩,⟨⟨(R Z536 u43 43),Z4060,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1399,(R u107 Z2259 107),Z3412⟩,⟨⟨Z700,Z4164,Z700,Z700⟩,(R Z1653 u95 95),Z2448,Z3665⟩,⟨(R u18 Z887 18),Z1893,Z2733,Z3896⟩⟩,⟨⟨⟨(R u7 Z320 7),Z3998,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1217,(R u34 Z2119 34),(R u59 Z3073 59)⟩,⟨⟨Z595,Z4079,Z595,Z595⟩,Z1438,Z2311,Z3465⟩,⟨(R u7 Z726 7),(R u98 Z1730 98),(R Z2485 u128 128),Z3756⟩,⟨(R u115 Z962 115),(R u98 Z1936 98),Z2781,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3943,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,Z2013,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4024,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1285 u90 90),(R u107 Z2200 107),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z622,Z4109,Z622,Z622⟩,Z1501,Z2358,Z3568⟩,⟨Z794,(R u34 Z1803 34),(R u115 Z2639 115),Z3813⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3963 u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1083 18),Z2047,(R u59 Z2926 59)⟩,⟨⟨(R Z484 u2 2),Z4045,(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1362 u31 31),Z2236,Z3321⟩,⟨⟨Z654,Z4139,Z654,Z654⟩,Z1542,Z2378,Z3632⟩,⟨(R Z826 u79 79),Z1866,Z2690,Z3860⟩⟩,⟨⟨⟨Z282,Z3982,Z282,Z282⟩,Z1189,Z2083,Z2994⟩,⟨⟨(R u107 Z548 107),Z4064,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1406,Z2266,Z3432⟩,⟨Z711,(R (R Z1657 u95 95) u128 128),(R (R Z2458 u47 47) u64 64),Z3686⟩,⟨(R u82 Z901 82),Z1900,(R Z2748 u125 125),Z3901⟩⟩,⟨⟨⟨Z392,Z4007,Z392,Z392⟩,Z1227,(R u34 Z2131 34),(R u59 Z3080 59)⟩,⟨⟨Z600,Z4085,Z600,Z600⟩,(R Z1442 u90 90),(R Z2326 u125 125),Z3491⟩,⟨Z778,(R u98 Z1736 98),(R Z2512 u51 51),Z3762⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),(R (R Z2801 u86 86) u114 114),Z3921⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
