import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2522864 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 102266795671606) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288702989) (lf 12396716465226405969936) (lf 1693419988130267224)) (node (node (lf 10403094675) (lf 136354475212896) (lf 10403094675) (lf 10403094675)) (lf 6863008549520194945170) (lf 119311441649815) (lf 3162419)) (node (lf 102815008776331) (lf 1414163272303001642) (lf 139103053766813) (lf 3391859)) (node (lf 352291) (lf 1745101) (lf 68726792478765) (lf 10469531676))) (node (node (node (lf 1630343) (lf 119859250413626) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 1728595) (lf 1794235)) (node (node (lf 98966516703378) (lf 133057014022256) (lf 98966516703378) (lf 98966516703378)) (lf 16443154611) (lf 53332287332377) (lf 3440961)) (node (lf 8117414157133615939724) (lf 68723570860085) (lf 1585320401054597152) (lf 3391869)) (node (lf 1876141) (lf 7047028807) (lf 7583965233) (lf 105563719991326))) (node (node (node (lf 1663115) (lf 133053792796736) (lf 1663115) (lf 1663115)) (lf 106114751783085) (lf 133605092909203) (lf 3260675)) (node (lf 100615985488007) (lf 101717107859607) (lf 1794139) (lf 3342675)) (node (lf 18144022437905) (lf 139101174472877) (lf 1908965) (lf 119856431841296)) (node (lf 1384489) (lf 12175328511995280900106) (lf 1666395090623021106) (lf 12483584058))) (node (node (node (lf 1302663) (lf 131955757547606) (lf 1302663) (lf 1302663)) (lf 8855301943827363070096) (lf 16443416787) (lf 3391773)) (node (lf 32437673615379) (lf 66524816023593) (lf 51133398229021) (lf 3490145)) (node (lf 88521357631633) (lf 869298094524989600) (lf 16175145129) (lf 14362001432)) (node (lf 32438747504683) (lf 15906480331) (lf 112434528969722038816768052) (lf 16644333688)))) (node (node (node (node (lf 1204363) (lf 119858981978166) (lf 1204363) (lf 1204363)) (lf 12684992683) (lf 16174948553) (lf 136905641238745)) (node (node (lf 14161207443) (lf 16107044965) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 118761685926038) (lf 3408183)) (node (lf 8043492070650799079562) (lf 103916399648939) (lf 123709890863261) (lf 3309941)) (node (lf 1400995) (lf 1630279) (lf 132507057627309) (lf 10469810204))) (node (node (node (lf 13745036271623) (lf 12483117114) (lf 13745036271623) (lf 13745036271623)) (lf 11879702695) (lf 50033618214931) (lf 1711436585663037532)) (node (node (lf 17044108140551) (lf 138554706460786) (lf 17044108140551) (lf 17044108140551)) (lf 12685058197) (lf 136903762043093) (lf 3178821)) (node (lf 1288047087694594070) (lf 68723839311917) (lf 123709622460577) (lf 3539325)) (node (lf 30239724216359) (lf 7047028745) (lf 132506789224625) (lf 123155906297886))) (node (node (node (lf 112710479126669) (lf 14630469699) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783057) (lf 1089990970819895442) (lf 3449251)) (node (lf 819742003734659206) (lf 828762948696850582) (lf 1558296054712582170) (lf 3490135)) (node (lf 53328528793617) (lf 9298023808194401697964) (lf 15638225063) (lf 131951059927056)) (node (lf 3825606697) (lf 119860459298954) (lf 134706483716307) (lf 14362001443))) (node (node (node (lf 1187857) (lf 123159932829786) (lf 1187857) (lf 1187857)) (lf 63225878470707) (lf 14564368533) (lf 3440927)) (node (lf 50031738740763) (lf 136901614297269) (lf 68725987057693) (lf 3342691)) (node (lf 123705863954577) (lf 106115221553312) (lf 136905372803241) (lf 868376)) (node (lf 58827831861259) (lf 14027432077) (lf 136905641320661) (lf 105564793733166)))) (node (node (node (node (lf 2617319431) (lf 12214681654) (lf 2617319431) (lf 2617319431)) (lf 11879686285) (lf 132506252353741) (lf 136905574121656)) (node (node (lf 7748434236364146507923) (lf 16643981413) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852171315) (lf 1777753) (lf 3359035)) (node (lf 33537319477275) (lf 12550824107) (lf 8265136760400524181660) (lf 3408249)) (node (lf 10773348927599370633250) (lf 14430052551) (lf 1135037413527748780) (lf 133051376877596))) (node (node (node (lf 109962438189190) (lf 138550948364346) (lf 109962438189190) (lf 109962438189190)) (lf 35737416622125) (lf 102158438020455122562727954) (lf 16980484317)) (node (lf 30238650327059) (lf 1499191) (lf 136904298930389) (lf 3293509)) (node (lf 10805829783) (lf 106115557187757) (lf 123709555343520) (lf 86871082516496)) (node (lf 11745435815) (lf 14564335817) (lf 132506990543024) (lf 133051511095326))) (node (node (node (lf 10671497351) (lf 16241279043) (lf 10671497351) (lf 10671497351)) (lf 132504104607917) (lf 7852433491) (lf 3244301)) (node (lf 963870386419851398) (lf 35737953558581) (lf 14698504347) (lf 3440987)) (node (lf 53328528777241) (lf 1441187618913452080) (lf 15571108006) (lf 10469212184)) (node (lf 11879653543) (lf 7315497035) (lf 133605898215603) (lf 15033720928))) (node (node (node (lf 114910844559501) (lf 131956025983066) (lf 114910844559501) (lf 114910844559501)) (lf 102816619602099) (lf 9003002018649834406036) (lf 3195173)) (node (lf 120407194837147) (lf 136902151184565) (lf 123709890978005) (lf 3244397)) (node (lf 123708011454621) (lf 680003) (lf 7315742763) (lf 16912449560)) (node (lf 102816082649227) (lf 14027415751) (lf 136905641074869) (lf 123156980039726)))) (node (node (node (node (lf 4765048839) (lf 138550679928886) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 123709085524113) (lf 2072795)) (node (node (lf 10182981059645553156114) (lf 16107044970) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852236853) (lf 66526963769431) (lf 3244349)) (node (lf 121508719730829) (lf 35738222026805) (lf 1843297) (lf 3539321)) (node (lf 1417385) (lf 14430036103) (lf 201218144944174) (lf 10940039198))) (node (node (node (lf 1155211) (lf 123158187999296) (lf 1155211) (lf 1155211)) (lf 62125695688721) (lf 120410819158163) (lf 1139544861982818492)) (node (lf 47832447049751) (lf 1396146674501730326) (lf 1117015867454570708) (lf 3342663)) (node (lf 18144022470681) (lf 103916399599773) (lf 860261) (lf 102264245534736)) (node (lf 12282355879) (lf 15638012041) (lf 64329148424243) (lf 11678277678))) (node (node (node (lf 11745353867) (lf 123159664394326) (lf 11745353867) (lf 11745353867)) (lf 132503030800529) (lf 6241820693) (lf 3375385)) (node (lf 32437673631771) (lf 66524279136297) (lf 53332555817037) (lf 3318163)) (node (lf 35736342700049) (lf 106115557171377) (lf 1908841) (lf 12214255640)) (node (lf 15637815465) (lf 5436448781) (lf 66528306159701) (lf 16107462768))) (node (node (node (lf 3422724115) (lf 15369764960) (lf 3422724115) (lf 3422724115)) (lf 133602810945683) (lf 1540279456911474710) (lf 3162407)) (node (lf 120407060603019) (lf 1116994424628740264) (lf 139103053766869) (lf 3162479)) (node (lf 8265006124671624773776) (lf 11953940565911115726914) (lf 7181459499) (lf 95667980976156)) (node (lf 4094009387) (lf 1712209) (lf 9298262528114529304756) (lf 131953073193006))))) (node (node (node (node (node (lf 1138823) (lf 105565330604086) (lf 1138823) (lf 1138823)) (lf 7315365933) (lf 15101206733) (lf 1693419988130267192)) (node (node (lf 14161191059) (lf 138553498501216) (lf 14161191059) (lf 14161191059)) (lf 8929061901273753084066) (lf 118211661586583) (lf 3277107)) (node (lf 120407194820747) (lf 1414163272303001626) (lf 139103322218709) (lf 3424627)) (node (lf 417827) (lf 1876173) (lf 110016382146554406048989228) (lf 117658213859356))) (node (node (node (lf 11208417415) (lf 123157785346106) (lf 11208417415) (lf 11208417415)) (lf 3154468903) (lf 50033618231379) (lf 138554707230906)) (node (node (lf 116560313360530) (lf 136355548954736) (lf 116560313360530) (lf 116560313360530)) (lf 12685090997) (lf 53332287234073) (lf 3506497)) (node (lf 8117414155484147122316) (lf 68723570860077) (lf 123709890961617) (lf 3416479)) (node (lf 1876149) (lf 5973352521) (lf 132507057856721) (lf 10603749406))) (node (node (node (lf 42333143965709) (lf 136352327729216) (lf 42333143965709) (lf 42333143965709)) (lf 132503030849709) (lf 1089990970954121427) (lf 3285391)) (node (lf 118208171532423) (lf 100617327796375) (lf 51133398212635) (lf 3359063)) (node (lf 35736342749209) (lf 139101174472861) (lf 1941733) (lf 123154966773776)) (node (lf 3288670247) (lf 14698520779) (lf 16443662563) (lf 12886237248))) (node (node (node (lf 1433735) (lf 133055269191766) (lf 1433735) (lf 1433735)) (lf 1466419) (lf 14295916693) (lf 3522845)) (node (lf 50029859659795) (lf 66524816023577) (lf 68725718605853) (lf 3514795)) (node (lf 106113677910173) (lf 106115490054320) (lf 16712016073) (lf 14630469656)) (node (lf 58827831877675) (lf 13758980237) (lf 112434676543674628493180980) (lf 16912769148)))) (node (node (node (node (lf 1335435) (lf 123157516910646) (lf 1335435) (lf 1335435)) (lf 11611234445) (lf 16175079633) (lf 136905641238713)) (node (node (lf 12013756563) (lf 16108003440) (lf 12013756563) (lf 12013756563)) (lf 3825639475) (lf 972895731106496662) (lf 3424567)) (node (lf 8043618171440365453450) (lf 12685107379) (lf 139103322218653) (lf 3342709)) (node (lf 1466531) (lf 1468213065706651654) (lf 139104127393965) (lf 15369207836))) (node (node (node (lf 22541666230281) (lf 131953878499386) (lf 22541666230281) (lf 22541666230281)) (lf 11745452199) (lf 63227757748243) (lf 1711436585663037500)) (node (node (lf 30238650343447) (lf 138555109113976) (lf 30238650343447) (lf 30238650343447)) (lf 16443220149) (lf 123709622509769) (lf 3195205)) (node (lf 157232310509594) (lf 68723839311901) (lf 123709823844560) (lf 3383707)) (node (lf 30239724199943) (lf 14027399367) (lf 132506990739664) (lf 15369224222))) (node (node (node (lf 918828891648401546) (lf 15033172035) (lf 918828891648401546) (lf 918828891648401546)) (lf 132504104607919) (lf 1089990970954113170) (lf 3514795)) (node (lf 963857191810515078) (lf 101167352037526) (lf 1558295504352788506) (lf 3539287)) (node (lf 53330676293663) (lf 9298010295745849426076) (lf 15637995687) (lf 133050571571216)) (node (lf 7046832169) (lf 1679437) (lf 16309313747) (lf 14362632278))) (node (node (node (lf 10035389090458612408328) (lf 14630559834) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 92484965266054652776169490) (lf 16443482325) (lf 3490079)) (node (lf 87421711769747) (lf 106115288719529) (lf 68725718491165) (lf 3178857)) (node (lf 123708011454623) (lf 869298094524989600) (lf 9150666052578913616040) (lf 16107044888)) (node (lf 90068884478223274941366282) (lf 15906611405) (lf 136905641320629) (lf 11677491246)))) (node (node (node (node (lf 4764803079) (lf 131953610063926) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 123709085556881) (lf 136905573990584)) (node (node (lf 1220629) (lf 16644874360) (lf 1220629) (lf 1220629)) (lf 4094107701) (lf 53332287348821) (lf 3391803)) (node (lf 85837127663781805736280084) (lf 12550758555) (lf 9298167940976811344028) (lf 3424633)) (node (lf 1384611) (lf 1761479) (lf 925803) (lf 136349911810076))) (node (node (node (lf 2885787659) (lf 12885450816) (lf 2885787659) (lf 2885787659)) (lf 35737416622121) (lf 120410953392339) (lf 16980484285)) (node (lf 47830836371475) (lf 31339772796951) (lf 136904298930377) (lf 3342661)) (node (lf 10671579287) (lf 106115557187741) (lf 13060772240729089523746) (lf 10939924496)) (node (lf 100616656707719) (lf 15638077641) (lf 132506722107568) (lf 136350046027806))) (node (node (node (lf 11745353873) (lf 16643981379) (lf 11745353873) (lf 11745353873)) (lf 132503030833297) (lf 5704933397) (lf 3522833)) (node (lf 84628054252200188107210772) (lf 35737953558569) (lf 990912328639266970) (lf 3490139)) (node (lf 35736342732817) (lf 1441187618913452064) (lf 127558517047462) (lf 10603446296)) (node (lf 12416524455) (lf 5167996941) (lf 1099011914909499570) (lf 1876131))) (node (node (node (lf 7674638256168252833928) (lf 133055537627226) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 100617462112403) (lf 1761367) (lf 3227941)) (node (lf 102814874558611) (lf 136902151184553) (lf 123709890977997) (lf 3260781)) (node (lf 123708011454609) (lf 811075) (lf 59930565173323) (lf 86871887822876)) (node (lf 783720904639398026) (lf 1712327) (lf 139104664330421) (lf 11677769774)))) (node (node (node (node (lf 1122439) (lf 105565599039546) (lf 1122439) (lf 1122439)) (lf 8707709976289488486540) (lf 132505178546321) (lf 2072763)) (node (node (lf 99516339626131) (lf 16241279082) (lf 99516339626131) (lf 99516339626131)) (lf 7852171285) (lf 53332287348761) (lf 3350935)) (node (lf 6936696433977169445004) (lf 35738222026797) (lf 1585320401323098192) (lf 3187075)) (node (lf 1482921) (lf 1646665) (lf 1974385) (lf 95668115193886))) (node (node (node (lf 10403029131) (lf 15369502784) (lf 10403029131) (lf 10403029131)) (lf 35737416605713) (lf 133604958691475) (lf 3162371)) (node (lf 100615985488019) (lf 1396146124410372118) (lf 1117012018962530504) (lf 3342667)) (node (lf 18144022470673) (lf 106115557138589) (lf 893029) (lf 105562780467216)) (node (lf 11745419399) (lf 8560262142083443769480) (lf 1666395641519816786) (lf 12214255651))) (node (node (node (lf 1302667) (lf 14362124374) (lf 1302667) (lf 1302667)) (lf 132504104607889) (lf 7852433429) (lf 3424537)) (node (lf 50029859676187) (lf 66524279136281) (lf 68725987057755) (lf 3375457)) (node (lf 53328528744465) (lf 106115557171361) (lf 13282160193960214593576) (lf 12482723864)) (node (lf 15637881001) (lf 7315496973) (lf 66528306159669) (lf 16241279011))) (node (node (node (lf 1812127763) (lf 15033253984) (lf 1812127763) (lf 1812127763)) (lf 102816619585683) (lf 1540279456911376406) (lf 3260711)) (node (lf 120409073885339) (lf 1116998273120764072) (lf 121510733455517) (lf 3285391)) (node (lf 1008911880453079184) (lf 1679561) (lf 7181262891) (lf 100066027552796)) (node (lf 3020251149) (lf 53331750395921) (lf 9298276040562678857908) (lf 133052584837166))))) (node (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 7315234829) (lf 16174948557) (lf 1693419988130136120)) (node (node (lf 10403111059) (lf 868453) (lf 10403111059) (lf 10403111059)) (lf 8929043885775664726162) (lf 118761685926086) (lf 3326259)) (node (lf 120409073868947) (lf 1414163272302936090) (lf 123709890928797) (lf 3506547)) (node (lf 811043) (lf 1876181) (lf 139104396091597) (lf 119857237147676))) (node (node (node (lf 13355901063) (lf 12483076154) (lf 13355901063) (lf 13355901063)) (lf 97318524510375) (lf 63227757764691) (lf 2072701)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 12416622741) (lf 66526963769369) (lf 3522881)) (node (lf 8117414157133615890572) (lf 68723570860061) (lf 123709890961569) (lf 3441021)) (node (lf 1026919682631073954) (lf 7047094345) (lf 132507057856689) (lf 117658348077086))) (node (node (node (lf 9887797121270329483274) (lf 138551351017536) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 106114751783081) (lf 981902380739747986) (lf 3326211)) (node (lf 118209782210711) (lf 101167352135846) (lf 1558296054712647754) (lf 3408215)) (node (lf 53328528793625) (lf 139100905971869) (lf 2007269) (lf 15369109520)) (node (lf 3825541159) (lf 13758980235) (lf 16443662547) (lf 548899))) (node (node (node (lf 1433759) (lf 136353804124246) (lf 1433759) (lf 1433759)) (lf 32439284441139) (lf 14832836821) (lf 3359007)) (node (lf 32437673615371) (lf 66524279021593) (lf 68725987057749) (lf 3539297)) (node (lf 123705863954589) (lf 106115490054304) (lf 16712016041) (lf 15033171992)) (node (lf 32438747488267) (lf 14832771277) (lf 112434676557187076642734132) (lf 100067235512366)))) (node (node (node (node (lf 1335443) (lf 12214640694) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 15101206673) (lf 136904835801273)) (node (node (lf 14161240211) (lf 16241279077) (lf 14161240211) (lf 14161240211)) (lf 4094074931) (lf 118761685827734) (lf 3506487)) (node (lf 8043618172539877081226) (lf 12685107371) (lf 139103053717661) (lf 3252619)) (node (lf 1859747) (lf 14430052551) (lf 1135039063399366828) (lf 10469851164))) (node (node (node (lf 40133852274697) (lf 133053390143546) (lf 40133852274697) (lf 40133852274697)) (lf 96768768688294) (lf 102157552558725185994768402) (lf 1711436585662906428)) (node (lf 47830836387863) (lf 16443154581) (lf 136904298930391) (lf 3227973)) (node (lf 157232310509590) (lf 95509714830349899516968988) (lf 123709823844512) (lf 9663873040)) (node (lf 10846892702916925472774) (lf 14564270279) (lf 132506990739632) (lf 10604068894))) (node (node (node (lf 10671497355) (lf 868419) (lf 10671497355) (lf 10671497355)) (lf 132503030849681) (lf 5973385299) (lf 3547567)) (node (lf 963870386419851410) (lf 100617260679318) (lf 14832853203) (lf 3359067)) (node (lf 18143888220177) (lf 1581121) (lf 15235342503) (lf 136349106503696)) (node (lf 7046897705) (lf 5436448843) (lf 16309313715) (lf 14630469667))) (node (node (node (lf 10805715081) (lf 15369715802) (lf 10805715081) (lf 10805715081)) (lf 92487031301390908245950482) (lf 14832803989) (lf 3522847)) (node (lf 87421711769739) (lf 136902151184567) (lf 105181121517887267174711324) (lf 3211625)) (node (lf 106113677893777) (lf 581699) (lf 7315742819) (lf 16241279000)) (node (lf 102816082665643) (lf 14832738445) (lf 139104933028053) (lf 117659421818926)))) (node (node (node (node (lf 2617434119) (lf 133053121708086) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 132505178579089) (lf 136904768684216)) (node (node (lf 15944596496403) (lf 16912449637) (lf 15944596496403) (lf 15944596496403)) (lf 3825639445) (lf 48934106603545) (lf 3506491)) (node (lf 85837127663781805736280076) (lf 846779546229620890) (lf 9298167940976811278492) (lf 3449251)) (node (lf 1417379) (lf 14430036103) (lf 925743) (lf 138548935098396))) (node (node (node (lf 5033385995) (lf 117660629778496) (lf 5033385995) (lf 5033385995)) (lf 35737416622097) (lf 133605092925651) (lf 139104664527069)) (node (lf 30238650327047) (lf 1396146674501828646) (lf 9150593986187843240136) (lf 3162439)) (node (lf 87971601793174) (lf 139101174472891) (lf 133056209641634) (lf 95667175669776)) (node (lf 12282306727) (lf 15638143177) (lf 1085497268139327664) (lf 138549069316126))) (node (node (node (lf 1302673) (lf 16912449603) (lf 1302673) (lf 1302673)) (lf 106114751733905) (lf 5973385237) (lf 3178773)) (node (lf 84628054252200188107210760) (lf 35737953558553) (lf 1810525) (lf 3539291)) (node (lf 53328528777233) (lf 1441187618913386528) (lf 15570878630) (lf 1335320)) (node (lf 15637749927) (lf 6241787981) (lf 2007157) (lf 868387))) (node (node (node (lf 1204243) (lf 136354072559706) (lf 1204243) (lf 1204243)) (lf 133602945179827) (lf 1540279456911474758) (lf 3260709)) (node (lf 120407060603027) (lf 864792845495992488) (lf 139103322218715) (lf 3309933)) (node (lf 864779649745649808) (lf 598083) (lf 59930564976683) (lf 10469269532)) (node (lf 837764100167843978) (lf 1663175) (lf 9298276040563618513076) (lf 15369355310)))) (node (node (node (node (lf 1237127) (lf 12482797626) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 132506252353681) (lf 1990875)) (node (node (lf 117108525670547) (lf 16643981418) (lf 117108525670547) (lf 117108525670547)) (lf 12416622771) (lf 48934106505241) (lf 3375425)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 1585320401323098144) (lf 3219847)) (node (lf 1876137) (lf 5436416071) (lf 7584161873) (lf 100066161770526))) (node (node (node (lf 1269899) (lf 12885770304) (lf 1269899) (lf 1269899)) (lf 35737416572945) (lf 133605361377491) (lf 3187075)) (node (lf 118208171532435) (lf 101717107957927) (lf 1117015867454570696) (lf 3244369)) (node (lf 35736342749213) (lf 139101174472885) (lf 958565) (lf 9664225296)) (node (lf 12282290311) (lf 1663051) (lf 1666395641519816754) (lf 12215148598))) (node (node (node (lf 1433739) (lf 15369683030) (lf 1433739) (lf 1433739)) (lf 7084346957107568115856) (lf 14564368595) (lf 3490073)) (node (lf 50029725442067) (lf 35737953542169) (lf 53332555816989) (lf 3408225)) (node (lf 53330676293657) (lf 106115557105825) (lf 16712081641) (lf 12885426200)) (node (lf 15637749897) (lf 14027432139) (lf 68727329415253) (lf 16241680498))) (node (node (node (lf 3422773267) (lf 131956428636256) (lf 3422773267) (lf 3422773267)) (lf 133603213631667) (lf 1540278906820018198) (lf 3309863)) (node (lf 102815008776339) (lf 1531963) (lf 139103053766861) (lf 3309935)) (node (lf 1008911880453062800) (lf 1745097) (lf 1941613) (lf 102265050841116)) (node (lf 7315234859) (lf 53331750363153) (lf 2039929) (lf 136351119769646))))) (node (node (node (node (node (lf 1335431) (lf 117659958689846) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 15101206729) (lf 1693419987324829752)) (node (node (lf 12013723795) (lf 1876074) (lf 12013723795) (lf 12013723795)) (lf 8929061900174174208146) (lf 972895731106496662) (lf 3359031)) (node (lf 120409073868939) (lf 1414162721943142426) (lf 139103322218701) (lf 3539315)) (node (lf 1368227) (lf 125358554317000) (lf 139104396091565) (lf 123155772080156))) (node (node (node (lf 13356032135) (lf 15369453626) (lf 13356032135) (lf 13356032135)) (lf 11879702699) (lf 63228026216531) (lf 68727329235005)) (node (node (lf 17044108140563) (lf 136355683172466) (lf 17044108140563) (lf 17044108140563)) (lf 16443187381) (lf 123709622509781) (lf 3547567)) (node (lf 1302559) (lf 68723839311925) (lf 123709890896033) (lf 3506557)) (node (lf 1368103) (lf 5436416009) (lf 132507057660081) (lf 119857371365406))) (node (node (node (lf 95118293049483) (lf 14362001475) (lf 95118293049483) (lf 95118293049483)) (lf 132503030849705) (lf 1089988771796639890) (lf 3350935)) (node (lf 118209782145159) (lf 101167352135830) (lf 1558296054712647706) (lf 3424599)) (node (lf 35736342749201) (lf 139100905906333) (lf 15638225095) (lf 9664544784)) (node (lf 7046766631) (lf 14698504331) (lf 16443662515) (lf 1335363))) (node (node (node (lf 783713206245867654) (lf 138552827412566) (lf 783713206245867654) (lf 783713206245867654)) (lf 32439284424723) (lf 16443449557) (lf 3408159)) (node (lf 50029859659787) (lf 106115288719541) (lf 68725987057741) (lf 3162467)) (node (lf 106113677910161) (lf 106115489988768) (lf 136905372803273) (lf 1875992)) (node (lf 58827831894059) (lf 15906513101) (lf 139104933028083) (lf 102266258800686)))) (node (node (node (node (lf 89070240874630) (lf 15369420854) (lf 89070240874630) (lf 89070240874630)) (lf 12685025453) (lf 16174948497) (lf 136905574121688)) (node (node (lf 14161436819) (lf 16242221170) (lf 14161436819) (lf 14161436819)) (lf 3557187605) (lf 118211594469526) (lf 3522871)) (node (lf 1286173) (lf 12685107355) (lf 139103053652125) (lf 3375481)) (node (lf 434217) (lf 1646791) (lf 1080994217999302828) (lf 131951865233436))) (node (node (node (lf 92368641532038) (lf 136351925076026) (lf 92368641532038) (lf 92368641532038)) (lf 1450033) (lf 102158438002440724053245970) (lf 1711436585126035516)) (node (lf 47832447000599) (lf 9002857885867424759956) (lf 136903762043081) (lf 3260741)) (node (lf 157232243359766) (lf 106115557187765) (lf 123709823778976) (lf 85771570872336)) (node (lf 100617059377319) (lf 15638012103) (lf 1085497268139327664) (lf 131951999451166))) (node (node (node (lf 1187979) (lf 16107044931) (lf 1187979) (lf 1187979)) (lf 106114751766673) (lf 6241820755) (lf 3383707)) (node (lf 963870385950048390) (lf 1515577) (lf 14698569931) (lf 3391835)) (node (lf 35736342732825) (lf 35738222010417) (lf 15571108038) (lf 138548129792016)) (node (lf 7046766601) (lf 6241755211) (lf 16309182643) (lf 14631067738))) (node (node (node (lf 11879587985) (lf 14630600794) (lf 11879587985) (lf 11879587985)) (lf 92487031319405306755432466) (lf 16443416725) (lf 3178789)) (node (lf 102815008792731) (lf 136901614297257) (lf 105181121531399715324264476) (lf 3309929)) (node (lf 123705863938193) (lf 614467) (lf 7315742795) (lf 16643981336)) (node (lf 96218878664843) (lf 15906480269) (lf 139104933028021) (lf 119858445107246)))) (node (node (node (node (lf 4764917767) (lf 136351656640566) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 132506252353737) (lf 2072819)) (node (node (lf 46731190542357) (lf 16913309820) (lf 46731190542357) (lf 46731190542357)) (lf 7852204085) (lf 53332287348809) (lf 3522875)) (node (lf 103914654638229) (lf 1548349) (lf 9298154428528259072156) (lf 3506553)) (node (lf 1482915) (lf 1630343) (lf 876591) (lf 10603487262))) (node (node (node (lf 5033517067) (lf 119859653066816) (lf 5033517067) (lf 5033517067)) (lf 62126769446959) (lf 118211795902611) (lf 139104664527037)) (node (lf 47830836371463) (lf 1396146674501828630) (lf 1008925627905638600) (lf 3211591)) (node (lf 1318945) (lf 103916399665309) (lf 827491) (lf 100065222246416)) (node (lf 100617059360903) (lf 14564270217) (lf 1990771) (lf 11677319203))) (node (node (node (lf 1433745) (lf 119861129461846) (lf 1433745) (lf 1433745)) (lf 132504104607913) (lf 7852499029) (lf 3277077)) (node (lf 1269787) (lf 66524816023607) (lf 53332555817045) (lf 3244381)) (node (lf 53330676293661) (lf 1441187618644951072) (lf 15168225446) (lf 11677319192)) (node (lf 12416589993) (lf 7315529805) (lf 68727597867123) (lf 1335402))) (node (node (node (lf 1812111379) (lf 138553095848026) (lf 1812111379) (lf 1812111379)) (lf 102816485367955) (lf 12617969311018801217558) (lf 3326245)) (node (lf 102814874558603) (lf 9150449853405433594024) (lf 123709890977949) (lf 3342701)) (node (lf 1008894837821505680) (lf 630857) (lf 7181459531) (lf 10940022812)) (node (lf 3288703019) (lf 13960298694) (lf 9150688575524852891828) (lf 11677810734)))) (node (node (node (node (lf 1368199) (lf 117660227125306) (lf 1368199) (lf 1368199)) (lf 3288719403) (lf 8855446076609772716176) (lf 1990843)) (node (node (lf 117110136348821) (lf 16912449642) (lf 117110136348821) (lf 117110136348821)) (lf 12685058227) (lf 66526426882073) (lf 3408193)) (node (lf 8117414157133615939732) (lf 68723839311931) (lf 1585320401323032608) (lf 3375485)) (node (lf 1482925) (lf 5973286983) (lf 7584161841) (lf 102265185058846))) (node (node (node (lf 1400971) (lf 131954281152576) (lf 1400971) (lf 1400971)) (lf 62126769446929) (lf 120410953375891) (lf 3227907)) (node (lf 118209782145171) (lf 101717107957911) (lf 1117015867454554312) (lf 3162451)) (node (lf 53328528793629) (lf 106115557073053) (lf 1876195) (lf 117657408552976)) (node (lf 6715398561535624495238) (lf 58829979607051) (lf 1666395641519685682) (lf 12482723875))) (node (node (node (lf 11745353863) (lf 14362165334) (lf 11745353863) (lf 11745353863)) (lf 8855234388183685070992) (lf 14832804051) (lf 3522841)) (node (lf 50031738724379) (lf 35737953443865) (lf 51133398294557) (lf 3440993)) (node (lf 53330676293649) (lf 106115288670369) (lf 16175145161) (lf 548888)) (node (lf 1400875) (lf 14832738507) (lf 68727597867061) (lf 16643981347))) (node (node (node (lf 5570453523) (lf 133055940280416) (lf 5570453523) (lf 5570453523)) (lf 133602945163411) (lf 119311441748119) (lf 3326251)) (node (lf 120407194820755) (lf 33539064487963) (lf 121510733389981) (lf 3359091)) (node (lf 319523) (lf 1876169) (lf 68727060930667) (lf 105563585773596)) (node (lf 4094042157) (lf 62128917192721) (lf 66528305946681) (lf 138550143057966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e611c823f0fd1 0x8e439a82370e75 0x22b61d883868473 0x1a74457c72b0cc9) (w 0x1a72459c1291163 0x22c41aa48b58e56 0x22e60748128916f 0xd5c352c64d0d49)) (q (w 0xd5c32586a29177 0x1c5438948bd8cd6 0x180c460c6a1117f 0x208a462c3571187) (w 0xec425f48c781d2 0x232e38a86de9193 0x233e29088cd8e26 0x52c29048d18c0a))) (q (q (w 0x235645786da91a7 0x181246bc72b0e1d 0x1cac36d48d985c6 0x1a46395869091b7) (w 0x23763d783ff0e61 0x1d8246bc8d70d0d 0xb3c16348df894a 0x238e0ea856a91c3)) (q (w 0xe1a472c2e30ed1 0x192c38b48e7878a 0x19b6326866c91d3 0x22e2475c49f0ec9) (w 0x23be0a588ed8172 0x1d8a478c31d0f1d 0x56c29048f3815a 0x3a409548f587fe)))) (q (q (q (w 0x52c0a3874291ef 0x23ee2c9882a91f3 0x215a47ec3930e7d 0x1c6c34048ff8726) (w 0x644136866f0d03 0x240e16b82b49203 0x241620283c507ed 0x17ea483c31f06a1)) (q (w 0xf9c2d64909854e 0xec4246490b8b66 0x2ac096490d8756 0x1a4434e490f828a) (w 0x244e334812c9223 0x20dc41c84f51089 0x245e20585aa922b 0xde436b870d0d59))) (q (q (w 0x246e0dc85509233 0x20fc3f488030aba 0x22c4096491d9086 0x1c8c36e491f86aa) (w 0x102c29849218e42 0x24963e5800e9247 0x1c7a493c0650fc9 0x1b8c370464f8c9e)) (q (w 0x147c495c6a31253 0x24be12b8368925b 0x1a2a498c4170a61 0x24d615c89338c92) (w 0x147a332c64f0cc9 0x1c8c34f493791aa 0x24ee1aa89398e42 0x24f607a80f9001d))))) (q (q (q (q (w 0x1b6c366c72b0d99 0x25063258694927f 0x199c349c7230d25 0x25064a086d29287) (w 0x24f63e0893d1041 0x3dc3e7c7cf001d 0x3ee49e80fb01e6 0x3a49ec6cd0e3d)) (q (w 0x1f0c00749458fc6 0x1f463e8800e8f87 0xe1a3e0c7c1001d 0x141c2818947880e) (w 0xfda4a4c52d0a62 0x13cc4a3494b8726 0x141c2818386928f 0x253e0dc822c929b))) (q (q (w 0x1f424a8c92b06a9 0x100c1c3495380b6 0xe1c3e9800e92ab 0x255e39586868fa7) (w 0x18124acc8d70571 0x230430248e991d2 0x25764ab869c92b7 0x192c346495f8572)) (q (w 0x258e33582b912c3 0x19a44b2c7150d8d 0x1b0a4b4c47b12cf 0x25b6387896b8e56) (w 0xaea4b7c9330cd1 0x3a4b8c66b12c2 0x23a436447bd8f7a 0x25ce120836691d3)))) (q (q (q (w 0x20d440382d710c9 0x25de0dc82cc92eb 0x205a27ec4fd070d 0x25e640588070932) (w 0x1c824bdc96b0db5 0x192c33547218e46 0x1b0e45a86c28cd7 0x202c41c82d71101)) (q (w 0x192c370851e916b 0x25f612081a48c97 0x19d413786430d05 0x21743e581a48c87) (w 0x1f2e35483788ceb 0x1f8e44b87e30349 0x19da4bfc5950ab5 0x1acc323c1910c8e))) (q (q (w 0x25f214ac379052a 0x62c1664677848a 0x16142d5497d830e 0x260e12583629303) (w 0x26163b485970ead 0x4d24c3c6930d11 0x25324c4c0bb01fe 0x1c8c367498b882e)) (q (w 0x131c4c7c6c5131b 0x264e2f3860e9323 0x16c24cac55d10c1 0x109c3d349978b0a) (w 0x1c5448949998f62 0x9441b3468b8d16 0xb124cdc3411227 0x19a4cec1870316)))))) (q (q (q (q (q (w 0xe1a4cfc3f70082 0x268629783f707be 0x4b24d1c29f0589 0x1e6c3f689a592d2) (w 0x26a620189a0934f 0x26740dc89a30ced 0x26762c987ac8cef 0x6e42aa49a38f5e)) (q (w 0xc7c18e87949357 0x1e4418e882c935b 0x188430f8998935f 0x20dc21388409333) (w 0x1ffa4d8c6210c3e 0x8b24d9c7790656 0x102c12185b1041a 0x26de45e812c936b))) (q (q (w 0x3a3dcc7b9001d 0x36c434497d92fa 0x10dc24449b98f0e 0xa842e382869377) (w 0x15042a28610937b 0xec41da85b2937f 0x22642cb87f89383 0x16542c987f69387)) (q (w 0x1ff24e1c9c3138b 0x21ea4e3c7ed0932 0x272e3f889c98b2e 0x1e1c44184e310d1) (w 0xdf41c0841e939b 0x27462eb8604939f 0x274e19281e70609 0x27560cc819f05f1)))) (q (q (q (w 0x1c0a4ebc23506ad 0x1cac37f47038e2a 0x27660eb825c8e57 0x18b44edc93906a5) (w 0x277e49c862c93bb 0x278638087230d11 0xd2a327c64f0dfd 0x192439246ff8546)) (q (w 0x1642324c7130c5a 0x1c8438847138a86 0x2796301862913c7 0x279e1a989110605) (w 0x18ea4f4c15d0ec1 0x433789eb8e36 0x156430149ed8322 0x27c62ec860493df))) (q (q (w 0x1eca4f9c4a50c09 0x1c8c38049f58bae 0x27de395870e8e03 0xd524fcc22f0b61) (w 0xb5c41e49fb8d3a 0x27d43da49fd913a 0x27fe16a876093eb 0x18ee31e863b0001)) (q (w 0x181a31ec5d70b7d 0x280e15c8a0191ae 0x1dba502c2e30ec1 0xc12503c2d505ae) (w 0x79c3fe49119222 0xb5c3f44a09905e 0xb6c3a94a0b8fca 0x283e2048386941b))))) (q (q (q (q (w 0x18b2326c64d0d2d 0xb6c4f946978bae 0x2846348871e93e7 0xad2509c2d706ad) (w 0xb6c3b04987930e 0x285e16b87a0942b 0x4d227cc4f909f9 0x119c2fb44fd8112)) (q (w 0xd4c4ae82b69433 0x287613483029437 0x16aa50fc2eb06c5 0x15f42d54a218abe) (w 0x289611785b29447 0x1aa435fc71b0d7d 0x28a60b58134944f 0x14aa4a3c4f1128d))) (q (q (w 0x1943dc4a2b8816 0x15643034a2d80c2 0x1fe411a8748945f 0x28ce10e82371463) (w 0xae2518c2391461 0x98c1634a35834e 0x28e616d8842946f 0x12241c684a7070d)) (q (w 0xe342464a3b891e 0xa9c31c4a3d8956 0x29062798386947f 0x180a521c3250efd) (w 0x11941c3495992b2 0x291e1c683f6948b 0xe1a524c19f04c1 0x123a525c4a70956)))) (q (q (q (w 0x5942974a4d872a 0x29462598386949f 0xbea529c57d13f1 0x117c1c34a558332) (w 0x185415385f894af 0x13c45204a598c1e 0x297624f860494b7 0x101c4aa4a5f8bae)) (q (w 0x298620583f692ab 0xd9a3aac755001d 0x1aa2531c3690546 0x1aa61bc800113d6) (w 0x25c04a802d0052 0xa60a680d301aa 0x99e132826713d9 0xc020c9c193001d))) (q (q (w 0x75c17c49eb9422 0xe1a4f6c36706ca 0x151452c4a65882e 0xf942964a678c1e) (w 0xdec1c084bb0a62 0x29ae175836494d3 0x29b629783b10a59 0x1e0a537c3b30a61)) (q (w 0x33a538c85701be 0x254428e4a738112 0x144c1c0851492a3 0x183c0ed86128a27) (w 0x190e32181908a2b 0x4a453ac8d50a39 0x29e6056812894ef 0x199a53dc273058d))))))) (q (q (q (q (q (q (w 0x250c0954a7d8e46 0xc7c0a38a7f8606 0x5cc209852e9503 0xac17280d49507) (w 0xecc1d58554950b 0x2a264a18304950f 0x1222545c0d914f2 0x1a2c15b4a8d895a)) (q (w 0x2a461958352951f 0x16424adc95b06a5 0x1754300459187d6 0x2a5612b85ac9527) (w 0x148254bc55d0b65 0x1b3a54cc47b12f6 0x132445c86cf94fa 0x15642d94a7d81d2))) (q (q (w 0x181c54ec22f1537 0x2a861718357153f 0x2992528c4b114a1 0x84c2c84a658822) (w 0xe1a551c5b30b56 0x2a964e085ad0b12 0x4ac553c8d50a41 0x2aae06c81289553)) (q (w 0x29e4056849b12d1 0x1cb409d8750955b 0x1cc00d8030955f 0x2ac61c9848e8063) (w 0x267a559c4db0991 0x24fc28e4ab5803e 0x1b8c3824ab7898e 0x1d5a55cc6d30b76)))) (q (q (q (w 0x1a6c35d4abb94f2 0x2af600083c10c8a 0xadc4b0c9610d91 0x25be4b782b6957f) (w 0x2bc3ab4ac18252 0x1b1c465851c9587 0x11e44b3812c8d8f 0x2a9e55381289197)) (q (w 0x25a605c89690251 0x2b160da85610aa1 0xda2563c4a50a39 0x56c3ab4ac984aa) (w 0xd92566c7351597 0x2b43ab4acf8686 0x2b4e252875695a3 0x1d5a359c6b306f1))) (q (q (w 0x2b5e3f48ad582ba 0x1a1a56cc49f0ead 0x24e4317468791b6 0x24e61fc851e91b7) (w 0x2b6e3f282db0ead 0x2b76057815d1531 0x1b2256fc49b0ead 0x1a9454846c98dc6)) (q (w 0x1a9c3474ae18dca 0x8601083f68d1f 0x1fa2571cadf0fd9 0xc941814ae5863e) (w 0x2ba60ed836895cf 0x18ba575c40b0041 0x1b8637086e30e4e 0x1e6a393c25706c5))))) (q (q (q (q (w 0x14aa576c73500aa 0x12442954aef895a 0x1de40b2879a95e3 0x44408f877895e7) (w 0x44609b831701ae 0x14aa57ac0b90251 0x1d5a57bc3eb07ce 0x2b6423a4af985c6)) (q (w 0x1ac436c870895f7 0x11e257ec3790bc6 0x2241634aff92ca 0x15440e986149603) (w 0x6d42a84b038aca 0xde2583c565160b 0xe5c2ab46ad8d5a 0x153c47185569613))) (q (q (w 0x2c2e2ae860e91c7 0x1322586c0e9060d 0x25ec28d4b0f81d2 0x12fc2424b1188f6) (w 0x2c5625f84889627 0x1802358c6b106f1 0x289c1bc4b17919a 0x2c661aa87e8944f)) (q (w 0xada369c6e30da5 0x2b8428e4b1b8172 0x2acc088862c95c3 0x1b7c36887250a3a) (w 0x2be43f4411189b6 0x2c7e4608352963b 0xc5c1b14b218c0e 0x14bc23285309647)))) (q (q (q (w 0x2b0e56187e4964b 0x1212593c3f90a41 0x15742d54b298726 0x2cb617686129657) (w 0x6fa143c18b050d 0x15142fb41bf830e 0x17e62a285f88bef 0xa1229ac18d0a69)) (q (w 0x6240fa42858316 0x7ce0c481f283eb 0xa0a2fac5450be9 0x62c14042838316) (w 0x24262a289088503 0x163a2fdc5450bf5 0x15042b5458f8a86 0x16362a1858c8ad7))) (q (q (w 0x28c24dec18b1379 0x16c5164a31869a 0x28662a28a18945b 0x156a0c0c18103d5) (w 0x14f42f141eb8a72 0xf061b783c08ab7 0x17822f1c53d0bc9 0x60c13745e18a7a)) (q (w 0x9b60c1826c84df 0x160a135c18304d5 0xdc421845838a76 0x10b61b8842c8863) (w 0x6b2217c371085d 0xdb41c5417f82fe 0x6160c28532835b 0x24021c5c53912fd)))))) (q (q (q (q (q (w 0xd6433b45338306 0x19de1b78abc8bcb 0x2b72480c37b1351 0x1914000497f8936) (w 0x18fe31f80008c8b 0x642000c6410001 0x19c40c846418cde 0x64633981908cdf)) (q (w 0xde2338c6ab06f1 0x1bf42cc43798d5e 0x166637c85988ce7 0x196a330c7230cc1) (w 0x1b8c32e465b8e2a 0x194e35386528cbb 0x198a32fc6a70cbd 0x1c6c37346638d4e))) (q (q (w 0x1aae38d86b48d4f 0x166233cc71b0cf1 0x1c7433745998e36 0x19c638e86708cdf) (w 0x64231fc70d0c7d 0x1c3435641918e1a 0x19ee37d867a8d5b 0x2357c6fb0de5)) (q (w 0x1bec1bc40018df6 0x1ac636c86b086f3 0x1a1233fc69b0cfd 0x1a6c32246858d36) (w 0x61e0c3800e8c8b 0x3a0cbc197001d 0x624007418d831a 0x62e0c5800e8313)))) (q (q (q (w 0x3a0cac195001d 0x1e64007469b8f8e 0x1b663ee800e8d6b 0x3a371c7d9001d) (w 0x1f8400746e78eee 0x1be63eb800e8de7 0x692007c733001d 0x2c0d24007800e)) (q (w 0x3600681a48017 0x61629b83730309 0x2a2a0d2c53f0a69 0x51455645358272) (w 0xe0e1c189008a6f 0x2b9a37dc38907ed 0x1c0c546fd81be 0x3a453c470d8016))) (q (q (w 0x4dc0b287570f36 0x1c6e26a852e8e2b 0x16c238ec31d06a5 0x1a941aa472387d6) (w 0x1dde367812a8e67 0x1e66302896d08f1 0x1f1e33488bf0c0d 0x1e6a3ebc0db15e9)) (q (w 0x1041e447d98256 0x1c4a3f0c3f70fbb 0x24062d585b30426 0x191a4d4ca2b1385) (w 0x24f42644a8b8652 0xc9427180df0c5e 0x138c0568a7c955b 0x5ac3bc879b0eae))))) (q (q (q (q (w 0x2c2a55ec13702e2 0x2ec0c64add8bd2 0xcfc1b34ae78182 0x1c7c2b7862e965f) (w 0x174c13183030d22 0x102c53089010a8e 0x13543fb83bd1386 0x1ffc192845f08d6)) (q (w 0x2cc6282877901be 0x4dc55e822f1631 0x1a9420585310b62 0x15f42bf86d50ff2) (w 0x1fb45988aad0992 0x1de4594832501be 0x1fdc26a850508be 0x19943174b198ffe))) (q (q (w 0xc9427180df14f2 0x5ac3bc879b0eae 0x26a2332c13702e2 0xb1456d4b199632) (w 0x2b6e3038549059e 0x199655e856f0cc9 0x1fa418f82e31641 0x240409b85590cca)) (q (w 0x1ff44e1840b0a5e 0x119452887ed0eae 0x1fdc58c8491094e 0x185c3ff87f5070e) (w 0x18743f7861f0fce 0x2c6624f8aa08ccb 0x12ea590c8db06a9 0x5bc2974b318702)))) (q (q (q (w 0x252a599c5090826 0x23043034b35877a 0x8bc2ac8b3786ae 0x14ca59cc5b10b56) (w 0x1c3dc4b3b83c6 0x2cfe0058b3d801a 0x2d062ac81a70aa9 0x35c2654b438712)) (q (w 0x1de406d8a78968b 0x2d1e09b81710eae 0x1b5432685710609 0xc125a4caad0992) (w 0x15bc2bd862f1422 0xc9406f84d51697 0x13545a485090ef2 0x14243bc832501be))) (q (q (w 0x185c3ff87f70cca 0x19925a4c61f0fce 0x2cd425d4b4d8806 0x2d3429586650702) (w 0x8bc3994b4f9692 0x1cce2be85b10daa 0x16c4181835f146d 0x2ac3fc864d0fca)) (q (w 0x15f42bf86d5014a 0xc9455684c914fa 0x1e6c3bc80e909c6 0x28de09b816b02e2) (w 0x138c3bc81650fb1 0x2bca5a8c1370992 0x1b345a880e901be 0xb8c1a9869d115e)))))))) (q (q (q (q (q (q (q (w 0x1d5c51b87e9063e 0x2d342978137169e 0x1ffc3fb87fd1692 0x28de30f87e70c2e) (w 0x2bce13f80bb058d 0x270c5a4c55d1545 0x2d463fa852f169f 0x269a5a9c7f5169d)) (q (w 0x1fb409b879b015a 0x8bc5904b558eae 0x15742d585b30afa 0xc7c27189c31643) (w 0x5ac0b287e90ef2 0x2d4c295849116aa 0xef459a83f70712 0x2d4e5a881370ffe))) (q (q (w 0x1de43fc857f1559 0x1fdc3fa85091692 0x15fc3fc4b558ffe 0xc7c2718aad1642) (w 0xb7416f853296af 0xd4c0f1842905aa 0x1a7418283030996 0x22bc0748693131a)) (q (w 0x59438a879b0cce 0x1fa418f8b570ef2 0x2bbc3f68757157a 0x2d4409b8b5316aa) (w 0x1ffc3f38a37169a 0x16dc3f986170c3e 0x2bfa214c6650fee 0x2c8a332c669093e)))) (q (q (q (w 0x31c3dc4a37859e 0x2aec3cd4abd817e 0x10a430e87ee9577 0x2bbe2588adc8853) (w 0x2b4263898f08f1 0x1e6257fc427093e 0xbcc59f4799815e 0x131a591c7f505e2)) (q (w 0x36c53c8b4d8d9e 0x4dc0b5879b0eae 0x2d4e59487ec96a3 0xe2438f896b15f5) (w 0x6942bf88e30c52 0x175c3fa84270fee 0x1fe421487fb0ffa 0x117c23284d516a6))) (q (q (w 0x140c3ff84f10fde 0x18a22bfc7f5070e 0x1c8426285bb0ae6 0x1c44366872b0ae7) (w 0x18023fcc5d70e1e 0x24042ac87f915b2 0x1fb421387f70816 0x175c27887ef09aa)) (q (w 0x1ffc21487fb0ffa 0x15fc3fa83870a06 0xe1c22f84651652 0x2c2c4e145038fea) (w 0xe1c232846b0a06 0x16e426345038fea 0x18b22bfc62d0dfa 0x9a456047f98b72))))) (q (q (q (q (w 0xcac49d862c95b3 0x54c49dc5d709c6 0x1996056866495f7 0x5ac3cd8427168e) (w 0x2bc23c4b478eae 0x2d5600f818696a7 0x18123ccc2db0f31 0x175c271832b0c92)) (q (w 0x2b40a088ca8c93 0x2b423c4b57893e 0x2d6e4b5879b16b3 0x1bd62c186b10de9) (w 0x19bc5aec6ed03d5 0x2a4427189de8cdf 0x2d7e02087b893bf 0x2d8615b85b90c09))) (q (q (w 0x29e24d4c5031351 0x1a745504b638282 0x2d9633488af117e 0xd4a574c1d915d1) (w 0x2be63f4831f15f2 0x94412b833b1679 0x2cf63fa836906ca 0xda41b2820f04bd)) (q (w 0x2da620589c296cf 0x1ee2281c5030a5e 0x2d6a5b5c10301fe 0x18143bc870f02ca) (w 0xb8c21385d70c92 0xc142bd84ca8c93 0xd4c34e86910d9a 0x1c543bc831d01be)))) (q (q (q (w 0x1fdc3f389c316ca 0xb8c32487ff0c36 0x4dc2138b470fd2 0x199c390862a8c93) (w 0x36429a81290ae2 0x1de43cd8325015a 0x1c5609b817102d6 0x1fa4171831f12b5)) (q (w 0x1f9c3ff85d70e2a 0x1fbc31086190fee 0x140c09b85290c92 0x124425387ed0eae) (w 0x1ff43fa83871352 0xd9a281c4290ff6 0x15fa324c2510662 0x26a22bfc4e301be))) (q (q (w 0x140c3fa83870962 0x36c27184c68a07 0x26a655c84c48e2b 0x180455cc5590b55) (w 0xf7426286d1117e 0x1fd459f43dd877a 0x10ba5a3c20f167f 0x69c2a8442f944e)) (q (w 0x7340f54a278ab2 0x1434287838696b7 0x2d961c084be8a1f 0x1fa458e8ad506a5) (w 0x119c31c83170686 0x1214044844896db 0x1bc42c14b6f891a 0x2dc62af854e8de3)))))) (q (q (q (q (q (w 0x2b4c3fe4b738722 0x18a42ac8a2296eb 0x96c1b34b778c02 0x1cd43bc834316f3) (w 0x5740ad81510fd2 0x6142de4b7b826e 0xebc1d585aa96fb 0x16c41d985ac96ff)) (q (w 0x2e0e12d85b29703 0x1ffc5bdcb7b0ead 0x181c14b855a970b 0x2b43cd455b8c02) (w 0xd940b18b878eae 0x18045ad86049713 0x2e24572826a96b7 0xa3418b82cf0566))) (q (q (w 0x2b960b68366851b 0x1bb633886ed16b5 0x13b635686d709d9 0x98c15982c70fc9) (w 0xace16780a50b7e 0xda236bc3431711 0x29325adc16d04b6 0xeb425f4b8b818e)) (q (w 0x2e3e12d836a971b 0x1472159c2b308f1 0x2e4631689219242 0x2e4e1a9892b0a39) (w 0x154233ec67d02fd 0x16aa5cac557075e 0xe642464b9787f2 0x2d961bd8b649733)))) (q (q (q (w 0xb1a5cdc9370251 0x29942974b9d8116 0x2e861da8900973f 0x14b25d1c0ad08f5) (w 0x2dba5d2cb9f094e 0x24021c8c37d0722 0x2dda5d3c37b0abe 0xb125bbc721117e)) (q (w 0x13ec1c34ba984fa 0x175430844fb89fe 0x1c841a9862d059e 0x147c37286dd0d4a) (w 0x2c862ae8b2107f2 0x147a5d5c2ed06c5 0x1b8627483250dc2 0x15442a78027037d))) (q (q (w 0xb2c14e8286975b 0x3040de8baf859a 0x2ece05e87b89763 0xe1a5dac567070d) (w 0x153a254c4af0952 0x11ac52c44af8ac6 0x22b25dbc55d1616 0x2962456c46507ca)) (q (w 0xc7c1a94a598ac6 0x2eee18f83549773 0x2ef62f782e90c21 0x2fc5dfc27b0599) (w 0x2f0e5918ad69783 0x2f161be83810a05 0x2f1e1a28347167d 0x2f26247854b0595))))) (q (q (q (q (w 0x2cfa5e5c31f12a1 0x3a43cd4bcd85d2 0x2f465e38638979f 0xb1a5e9cb031759) (w 0x94c2da4bd588fe 0x2f6618f8b2097af 0x12dc5edc3b1174d 0x162459f4bdd8bd2)) (q (w 0x2f86055812897bf 0xdec5f1c381096d 0x2f9e494852097cb 0x146c31483f91445) (w 0x2fa626d86db0e3e 0x3225f5c33106c5 0xef437d4bed8006 0x15fe192857e8df7))) (q (q (w 0x1b3423a86fb0989 0x15744e146fb92d6 0x2fc61c9854e97df 0x2bb60a2815b15d9) (w 0x16245e14bf38eae 0xfe430885ab1202 0x2fa428e851b0baa 0x11d44b2896b0dbe)) (q (w 0x2e1a5e1c7ff084e 0x24041f084d316d6 0x2e1e3fa85ab1546 0x134c06b8b6b1575) (w 0x10845c388ad07e2 0x19b44b5847508f6 0x1fd428e86e50db6 0x2fcc1cb83890922)))) (q (q (q (w 0x12441c48bc30fde 0x153c5f887ed0ff6 0x1fc45f789c3034a 0x26064c089c29577) (w 0x2fbc4c084051385 0x260655d87f50952 0x1b6c28e8b7b1385 0x153a5b5c4910df6)) (q (w 0x25ac23a8389034a 0x2dac1fc851b0db6 0x26043f6842717de 0x2aec24887fb0fe2) (w 0x1f6651687d89303 0x2aec4c086190fdd 0x1ae41bb81ac9303 0xd403d86450cee))) (q (q (w 0x11d426284c7002e 0x2ecc3cd403588f2 0x131c5168bce80f7 0x12321bbc421086e) (w 0x2fc21cac395003a 0x16c233bc1a517de 0x1b1c23a46b984a6 0x1d5c3f4849b02ba)) (q (w 0x153c5e9838905da 0x109c0d28bef0c2a 0x1fec3f886770fda 0x126c5a94abb9302) (w 0x2f4c1098bcc96a7 0x2fbc2d585b30c2a 0x1f9a581cb031386 0x2b2c31087e917b2))))))) (q (q (q (q (q (q (w 0x18545e9873505da 0x270c5f78b03081e 0x1fc40d286190ffe 0x260655d87ef1302) (w 0x2aee4a5839516bd 0x29400e812d00f5 0x11d400b81ac80f7 0x2242464b5f88f2)) (q (w 0x2aee59483931576 0x1b7a01ac4270069 0x14745b5c6dd16ee 0x181c2cf835696ef) (w 0x238647086068b3f 0x23c26286d1117e 0xe0455e8b130842 0x7c1e487b9037e))) (q (q (w 0x2cd424883b50082 0x26043fe8abb1296 0xe4c2ab81d50ab2 0x2af63f781a517e2) (w 0x2c74062817706d1 0x2ca455888ad16da 0xddc16787f10fea 0x7c0df861b0fce)) (q (w 0x180430385d70ffe 0x1b7c35286cd117e 0x1fc428d86e50db6 0x7542ac87fb0ffa) (w 0x168c1fc87ef0aae 0x10141c3840f0b52 0xecc4c0839311c6 0x1fd40d28bf1157a)))) (q (q (q (w 0x2af605f8ab086ef 0xe1c3dc81bf0866 0xed41e183c7003e 0x7543fa8abb1296) (w 0x175c30c87fe963b 0x146c36f88bf0c02 0x2b4c1bb8b1d07f2 0xe4c5f885570ab2)) (q (w 0x1fec4c087fd0fe2 0x175c5c24377834a 0x1c0426285770b76 0xe2423a86c5131a) (w 0x19c2569c42707ee 0x18041e485d90796 0x6b42ac80410d6e 0xe241ce80170a9e))) (q (q (w 0x1b444b2847508f2 0x1bec38783bd098a 0x147428d8ad3084e 0x1fac3f986fb0db6) (w 0x1fbc4e184270fee 0x98c47081be802f 0x17040ea8559003e 0x2942bb85570a9e)) (q (w 0x11d423c84c50712 0x25ac366872b117e 0xfe428d86db0dbe 0x1fdc3f78427002e) (w 0x2dac5f9851c802f 0x270c30c87ff0bae 0x1fec0d287ed002e 0x10ac1468b108797))))) (q (q (q (q (w 0x16f43bc83890d02 0xc842a786410b76 0x7342c0856d064a 0x18a431686050ab2) (w 0x1f9c3ff85d70c02 0x1edc3f986210c32 0x1b7c3958721117e 0xfe428d86db0dba)) (q (w 0x1fb44e380170796 0x26043fe87f106ee 0x5e3fd87f7034a 0xada0e6c8cd0a39) (w 0x2e4096428d8b72 0xdde21386fa8643 0x6fa1e5c28b0a65 0xbb41b2442b803e))) (q (q (w 0x17661ef8a448adb 0x122235bcb410c0d 0x16aa3dbc441017e 0x15744a588cd87c2) (w 0x23dc3cd48e1880a 0x12da522c05b1303 0x1fa417686110bd2 0x2b4e2ae87f117b2)) (q (w 0x2c463fa88e10951 0xe241678a350aa9 0x2bc2f4847b0c22 0x25ac3f68757096e) (w 0x1b9436d87e50d1e 0x15743f8851d15a6 0x240251ac61f0fce 0x56c1c08735081e)))) (q (q (q (w 0x28d43f88757096e 0x5c3ff8b1117b6 0x283a51ac9c30aba 0x17245f84a0f880a) (w 0x2b4e2ae8b0b1652 0xe1c20485671201 0x291e2048a469623 0x24042f581d717bd)) (q (w 0x2c2c30a85ab0b66 0x2b745884b358aba 0x1fd451a8b35080a 0x2b4a51ac9c3002e) (w 0x28d457187fd0922 0x270c3fe80170fe2 0x22ee45d86e4946b 0x28d2569c1d70b65))) (q (q (w 0x2d9251ac0170c2e 0x252a571ca350bfa 0x1ec55847dd8fba 0x252c02087dd087a) (w 0x2bb428e86e50cda 0x5c3f88ae30eae 0x1adc15c407b8922 0x1e6c06287e505b6)) (q (w 0xe4c55880a51172 0x187c30e87e70fde 0x19b434788bf15da 0x1b9436f8757086a) (w 0x1014204851b070e 0x1fc43fa807b07f2 0x124451a89c3002e 0xdec1c084b480f7)))))) (q (q (q (q (q (w 0x270c5ed84bc8d6f 0x1ee51a85fd00f6 0x2b8e31785710601 0x10d45074aed863e) (w 0x2cd63fa8b291576 0x2cf25a0c38d0fc1 0x2eec16787e902c6 0x156411787790c0e)) (q (w 0x16ac2d8879b01be 0xef41f088f70992 0x2b0a5b6ca4507ee 0x2942e9854d059a) (w 0x2b0e13f8ac296f7 0xe5c23d87b916f6 0x1f9c5228b6d0712 0x291630e87ef0c3e))) (q (q (w 0x1fa4140833b1711 0x1bf457682cb0ef2 0xb3c1318ac3014a 0xe2430385d308f6) (w 0x1f842ac85470a96 0x22fc2ea8a451202 0x19344b586cd0e42 0x1b7c5b586a50cda)) (q (w 0x147437286db0dba 0x187c3f387ff0fee 0x46a140c61d0fde 0x2cfc516833b0136) (w 0x1584128879b0ef2 0x16c406b80e901be 0xf8c3f484c90b56 0xfdc56a83bd07c2)))) (q (q (q (w 0x2cf43bc4a45826e 0x181c39a82cf02aa 0x16c445f855904b6 0xf8436887e90b56) (w 0xfdc4828a4515aa 0x241609b85fd138e 0x17ec48482ab06c9 0x29165c18acc8bf7)) (q (w 0xd941b4829f168d 0x162412885b09587 0x174c561829d167e 0x17ec52285610a8e) (w 0x241456b8381026e 0x1fbc30f87e70bfa 0x15bc31445fb8c3a 0x1c4445f87210222))) (q (q (w 0x1754235846f0c02 0x16c410b83668223 0x2b0c14e8b3f04a2 0x151c08885d315ae) (w 0x24043f085590ac2 0xa0409b85fb070e 0x17f44e387ed0fea 0x18743f787ff0fee)) (q (w 0x1fbc48287e08503 0x1e6c27e8a2c88d7 0x263426380d701d2 0x11ac1c484750d8a) (w 0x1bec36d851d026e 0x1f9c3f782810842 0x271c3f6861f0c3a 0x233448042818bfa))))) (q (q (q (q (w 0x98c18b8ae288d7 0x44416785d306c6 0x153c2ac85a90c0e 0x1b7439086e50c9a) (w 0xfe428d86df117e 0x18743f7861f0fce 0x271c2ac8ada8223 0xb9c57944fd8bfa)) (q (w 0x2a5412881bf167e 0x58c1b345fb8b5a 0x1b8410b8779119b 0x1ffc2be85a70e26) (w 0x17ec516490587f2 0x13f42aa8905003e 0x10141c381110b9a 0x1e6c36f88bf0fea))) (q (q (w 0x1f9c30e87ef11ee 0x146c372866d0c3e 0x271c3fb828107f2 0x28b2088c7ff0bfa) (w 0x10141c381110876 0x23dc3cd8af90fea 0x1f9c336861d0fde 0x146c37286a50c3e)) (q (w 0x17f44e3828107f2 0x44614083f30ffe 0x44227ec5611529 0xa0420787351596) (w 0x1f841d789008223 0xa06204837b0c3a 0x3a426486cf025d 0x2cd414081108bf7)))) (q (q (q (w 0x270c00b87f100f6 0x5e00b8617146a 0xd203dc3df14ad 0x147436d896b0d9a) (w 0x446341826a806b 0x1c22135c2630b81 0x19b409642818d62 0x1fde24c85208e13)) (q (w 0x134a482c55d17e1 0x28d624789c787ea 0x2c7430083f9119d 0xe4c5f885570ab2) (w 0x69433b87fd0bae 0x5c3ff84db0fde 0x2dd2467c7fb0fe2 0x1fc43f688cf0cee))) (q (q (w 0x233e23989a68cef 0x2fbc2a7838915a2 0x1c62522c1a5024e 0xe844674a578e12) (w 0x1fcc52b86ed0c02 0x2b442cd81270fd6 0x139452287fd0bae 0x1fc400b89c309ce)) (q (w 0x2b7c3fd86770ffe 0x2dd233bc7f10cee 0xe9437648cf920a 0x1b6c38785210c02) (w 0x2f421f8a348ddb 0x9a450d4a35945a 0x3c451a4a1b863e 0x10841f98b86946b))))))))) (q (q (q (q (q (q (q (q (w 0xe242ae847b08ea 0x2f8c4804a45872e 0x1b7c29083f91606 0x153c1c78a4512ca) (w 0x1fb44e181a50aba 0x1de433b879b146a 0x136c3f784d509d2 0x29163f887ff002e)) (q (w 0x153c561c421138d 0x180430285590566 0x12f42fa84708567 0x2ec04e809104e6) (w 0xf0c51681bf070e 0xfdc2b0801f099e 0x3c43fa854f0aae 0x11d2267cba7034a))) (q (q (w 0xfe426783891586 0xacc38b89290a42 0x175c376896b0e56 0x1fac3f98a450ffa) (w 0x3c44e1859b034a 0x19dc3cd8a350fda 0x1fbc26a84e90ef2 0x136c27284e70ff6)) (q (w 0x2b7c3f887ff002e 0x1e6c26a8a350fda 0x1de426d87ef0cee 0x1fc400b87ff09d2) (w 0x133e1cb85548567 0x18741594677837a 0x1fc43ff84db0fde 0x1544c042b3802e)))) (q (q (q (w 0x28d622e84489303 0x1043dc801d1562 0x2ca23dcc94b1576 0x29161c9848d0112) (w 0x2c4a55dc1d10aa9 0xf8c1c081230106 0xe4c4a587dd0f72 0x11842338b288107)) (q (w 0x10142d183870c72 0x2dcc0ea8bc70106 0x6942ab854f120a 0xacc26a87f51386) (w 0x5c3f784dd0ef2 0x20e3f683930fe2 0x23604680851561 0x1484372866d0fb1))) (q (q (w 0x35c04687b907f2 0x20e3f687f10106 0x8c0df82c10c25 0x123423088e303aa) (w 0x155c2a788cf16de 0x1fd41c98b290722 0x1fb404181a50922 0xed447140838fe2)) (q (w 0x2c5c29047b98a9e 0x1f2c3558b5e8fb3 0x2cfc5de81be919f 0x16cc2d581d10426) (w 0x259436f852107f2 0x15441c4839708ea 0x48a561c55d0a9e 0x1bb415686cd168a))))) (q (q (q (q (w 0x2f1c31c85d50bee 0xe042c283bd07c6 0x153c3f083f70ac2 0x6943f787eb0fe6) (w 0x2f1a156c7fd0b36 0xf8e2d586390ac2 0x3ac025809d0245 0x23dc3cd8a2d00b6)) (q (w 0x161c2c28633070e 0x1bb42ea898107c6 0x11d4365896b0cda 0x1f9c1568389071e) (w 0x1fac3f987f50c36 0x166c26e877909aa 0x135c4e18ac30ffa 0x109c0d2801709b2))) (q (q (w 0xacc04187fb0fde 0x158451242ad8fe2 0x6d42d18bd087c7 0x1b5c50585570a9e) (w 0x181c30082cf0baa 0x11d446783890742 0x1b7c4b588bf08f2 0x1fcc1fc85210db6)) (q (w 0xab456187fd0fd6 0x136415984d51386 0x5c26e877909ae 0x1fec04184270fe2) (w 0x20c56f81a50fde 0x5e15986190fe2 0x6fa041c38f095d 0x185c00b42ad83a2)))) (q (q (q (w 0xbbc30840178566 0xf844a542b38aca 0xd4c14c8602895f 0x1fc45f980168533) (w 0x1b5e2138478802f 0x1f82376c42708e9 0x140c27b87f1875a 0x25542988b330a5e)) (q (w 0x5c0b787f5178a 0x233e2eb895a8fe7 0x232a4adcbef0b55 0x282e0568981884e) (w 0xb8c4e184af1671 0x1fb42568a4b0ffa 0x5c5e289551416 0x1fc2257c4910fea))) (q (q (w 0x1fec2148a2d86f6 0x2f144aa87ef095e 0x12be3ab87f5002e 0xfdc0568389134d) (w 0x294425683c30fda 0x269e3cd84910fea 0x233c18f86210fcd 0x12444d387fd05c6)) (q (w 0x1fa40b281370a56 0x2554297875702e2 0x270a561c7f5178a 0x10a41bd83b51202) (w 0x1e6c2578ac30ff6 0x4dc0b881650fd2 0x2f144aa852b0a5e 0x12be3ff87f5002e)))))) (q (q (q (q (q (w 0x14c2561c0bb0269 0x1fd45e289550fe2 0x12bc27b85090a06 0x263c23e4acb802e) (w 0x1124243498f898a 0xe344cf8005003a 0xef41c48a60890f 0x2d5c52c87fc959b)) (q (w 0x16dc24387ed084e 0x1fd400b8bc512aa 0x121e3cd87ef0e6a 0xe361c68395133d) (w 0xef453e861f0fcd 0x5c5e2895507ee 0x1d5c05687fb0fea 0xe343f6838f0f36))) (q (q (w 0x14940b28757090e 0x140c3f78acb026e 0x12bc26a850909ee 0x1fd400b8bc512aa) (w 0x694471438d8fe6 0x2d3c534448786f6 0x14bc28b83830726 0x1fd400b8bc512aa)) (q (w 0xe4c24344af871a 0x4c455844878fea 0x155c210806f156a 0xf840d283dd0b62) (w 0x175c243839307ee 0x25542568a4b0ffa 0x16dc3fa8017178a 0x1de43ff87ef09c6)))) (q (q (q (w 0xf7624884af071a 0x8bc2be85b11385 0x1c7c4d983550c5e 0x2d4437d87e90d3a) (w 0x12441ee87ed084e 0x1fd400b8bc512aa 0x1de43ff87ef09c6 0xf762578137071a)) (q (w 0xe3428b83df1295 0x2f144aa83dd0a56 0xc12243c0170fea 0x8bc49d45259282) (w 0x270c5db85b10ffa 0x1fb42138b510fd2 0x14ac28b8af7090e 0x138c257813707ba))) (q (q (w 0x5c5e289550fde 0x16dc1c687790fea 0xf0c4a543dd8ffe 0x2f144aa8a4b090f) (w 0x140a257c7f5002e 0x1fd45e289551742 0x7440b5825c8df7 0x15444d3858900de)) (q (w 0x15743ab85ab0b66 0x12ec279852f026e 0x270c37d837b034a 0x5c5e28955095e) (w 0x12be1ee85b70fea 0x2f1439ac955174d 0x5c27985030fea 0x140c5d389c28ef3))))) (q (q (q (q (w 0xf74257852b09e6 0x1fd400b8bc512aa 0x145c3f8852a87bb 0xe343fa8bc512aa) (w 0xf743fd842906f6 0x2b4096438d802e 0xdec37d89c2895f 0x5c1ee87fb0852)) (q (w 0xe343bc89c287bb 0x2f144aa83dd0a56 0x256a1c6c0170fea 0x2f144aa8a510b0a) (w 0xf7600b838d0fea 0x5ac3f482e31671 0x1d5c2ab806f156a 0x25542d884910726))) (q (q (w 0x12ec09b87f5178a 0x25342c2852f034a 0x1fd45e289550a06 0xf743fe8017071a) (w 0x2f144aa89c3145a 0x1f821eec7f5002e 0x25342838503871e 0x2f144aa83dd0a56)) (q (w 0xf7600b838d0fea 0xf74214837b0a05 0x5c3fa8bc512aa 0x184a00bc38d0c32) (w 0x12cc4a6438d8bde 0x2a3a1eec5310a5e 0xfac2d544298156 0x2ad42ab4503870e)))) (q (q (q (w 0x1d5e2ae854e8df7 0x28aa3bcc40314a1 0x18242d547e789ea 0x17e623385f88fe7) (w 0x5545c847f58c22 0x7642b547fd89d2 0x117425f4941876a 0x269e06f84c692b7)) (q (w 0x26ce0118089030d 0xa5252cc4db1795 0x72410083d908aa 0x2b82100c1150226) (w 0x13a44a8429589d2 0xb8c40b43d98656 0x136c4968bba88ab 0x25461958818925b))) (q (q (w 0x2eea565c3250c5d 0xb8c5c948db91b6 0x3943224ad1894a 0xa5c31640e181c2) (w 0x2eea14bc32706a6 0xe1a322c31f1222 0x14ac488c5090a0a 0x3400587bc95ab)) (q (w 0x25443bd4ad7901e 0x2b6e284850712a3 0x204256fc5d70b75 0xab2570c8130b26) (w 0x2704156c01f0452 0x155440885931026 0x1552571c3ad076a 0x164c40985b3055a))))))) (q (q (q (q (q (q (w 0xc943fe4af79022 0x85c091877b15f3 0x1c4c40085d70432 0x186431084d11032) (w 0xe1c3f0846508d2 0x155c15685b107c2 0xfdc5718491101e 0x165c3f280570e6e)) (q (w 0x204c57b855d102e 0x69440a88110b26 0x92c1164b039016 0x2440cf8282962f) (w 0x188426880d10e26 0x292c234845d0c32 0x16c41f083870fc2 0x6945818557055a))) (q (q (w 0x164c4098ae3101e 0x1f9403187bd124e 0x20441fb80410b2e 0xe0430e87e089a3) (w 0xb8459d86449607 0x51c2d8822f1672 0x206440080e91502 0x200c14486170c3e)) (q (w 0x16c4121824b15ae 0xe1c1e183e11012 0x205c26885b71606 0x1d457b855d0ac2) (w 0x15c3ce87bd0e6e 0xfdc020892700c6 0x2b8c248880d101e 0x164c40985970fca)))) (q (q (q (w 0x136c5bb44d19022 0x1c56b46458bae 0x2bde05687589503 0x16543f24b03825a) (w 0x2cd647b8800963b 0x1484372866d0c36 0x124420787370292 0x164c409840b1016)) (q (w 0x2cee26883f91022 0x205c59ec5d70c01 0x6942a785590aba 0x20442c98813102a) (w 0x2d1430f8b34968b 0x15ee2bd8306966b 0x22fc59d8b351031 0x1484372866d0dbe))) (q (q (w 0x103c39b814907f2 0x164c409840b1016 0x2cd6248881109a2 0x2cd459dc9270f39) (w 0x69259ac8110b2e 0x2d1e2ae854f0c3a 0x2044493c597124d 0x2d1430c8818969f)) (q (w 0x148436f88bf0c3a 0x1cdc5a7879d0292 0x102c4058491081e 0x204c59a880907f2) (w 0x134626888110b26 0x1d6259ac45d0889 0x165c4084b458a6e 0x2dae02e87e516a3))))) (q (q (q (q (w 0x2db637684271321 0x1d625bac97b11a5 0x292c4038b779746 0x13441c48491101e) (w 0x18bc529835496f7 0x2c0e09b8b0294a7 0x2c0c334896516ed 0x201c1c484910a5e)) (q (w 0x1943ce84d10726 0x204c20585970fca 0x2902581c8110b26 0x2b8c4078b0308ca) (w 0x3fc5a2879c9483 0xfd42684b0381ae 0x2dde1568550968b 0xe1c25a855d1216))) (q (q (w 0x164c4098ae3101e 0x18740d28a410726 0x134a5c1c4d11022 0x2d145c1845d1606) (w 0x1ef41c988070712 0x202c5b584d1072e 0x2d2425a4b039482 0x2c0c23288ad09f2)) (q (w 0x204c571880f1482 0x134440883930b26 0x22bc56d89fa89f3 0x36c09d812b1006) (w 0x1dec39b822f0496 0x12d428480570b62 0xfac032879d1656 0x203c23288ad070e)))) (q (q (q (w 0x204c2cb87e515c6 0x134440883930b26 0x2cc225ac4f91012 0x27ee268839315c6) (w 0x1d64352870f1631 0x204c5bd86cb12d6 0x13441c988070b26 0x165c3f280650f3a)) (q (w 0x7d41164a419022 0x136c40c85870c36 0x2c0e30b881895b7 0x1c843768a53102a) (w 0x147436d86dd12d6 0x8bc2d9854b15b6 0x2dac1c4849106aa 0x164c40985970fca))) (q (q (w 0x13444088393100e 0x2c0a529c4f91012 0x1bb428e881509b6 0x1a74351896b1252) (w 0xd5452989f89607 0x1244520880b1606 0x201c2c988130712 0x202426888110726)) (q (w 0x186c0fa49f989f2 0x152c116820d0e26 0x294e12585b30b62 0x98c40c8aed1001) (w 0x20542e986170c3e 0x19344b587210dda 0x147437286db0dba 0x16cc2a5854715b6)))))) (q (q (q (q (q (w 0x1f945b583890922 0x201c2c988130b2e 0x202426888110726 0x151e22e846709f2) (w 0x1c4c30b81a516ed 0xe1c2a382430b4a 0x294c401880f15c6 0x165c3f285931026)) (q (w 0x151e2688b6b1022 0xabc32282791029 0x90c167881915ae 0x16c459c86390ac2) (w 0x202c18b85470b56 0x1ef42488a4113f2 0x12d427c8809072e 0x2b8c1c3846708d2))) (q (q (w 0x204c5298803101e 0x20442cb87e50b26 0x1d6213cc4d116d6 0x294c40182790286) (w 0x13444fd80650f3a 0x204c2cb87e516d6 0x9e640b88110b26 0x26921cbc3f309a1)) (q (w 0x51c3ac84b5815a 0x200c39b80650f3a 0x15742d9824b049a 0xe4c403839704f2) (w 0x165c2c987e51026 0x13441c484911022 0xe5e0d8855084f3 0x1312268ca6d0975)))) (q (q (q (w 0xdf425e44f9927e 0xa042ad44b98972 0x12f64078a808503 0x2cba2a3c40d0a5d) (w 0x2c74409455b849e 0x3cc08f46458492 0x24fe19d83648fcb 0x269619f833b0979)) (q (w 0x4923f2c09b0fc9 0xc2040c1210102 0x77603981dd0772 0x16c21dcc1b10459) (w 0x85402549f9841e 0x274a10ac11d023e 0x36c09549fb81be 0x294e0aa87729483))) (q (q (w 0xb3c2dd89e10571 0x2a0630786150baa 0x2b5e24289b30919 0x155c2ac81a71405) (w 0x740c54adb8a9e 0x257e4af835695c7 0xb2a576c0870315 0xf942694b038372)) (q (w 0x257e16a895e9633 0x153c2ab81d5037d 0xc740a98354965f 0x21f42078742968b) (w 0xc0a5b5c237046a 0x2f409a4987930e 0x2dee1da855496ef 0x1e0a5c1c3930aad))))) (q (q (q (q (w 0xe4c59745018a02 0x16fe13485be970b 0xad25c3c9bf1125 0x15045f84b8984d2) (w 0x9445f54b918a7e 0x2e8e1c985549727 0xebe1da83af0919 0x11631f86510089)) (q (w 0x2d0231fc01f1611 0x2362328c37b121a 0x30457648d9893e 0x18aa486c2cb058a) (w 0x6942ab49e393c6 0x2f0e2ae85509767 0x255254dc3f91535 0x2dea5e2c5310a0a))) (q (q (w 0xe3c4a64b7b871e 0x86e10d800a978f 0x25606e80950225 0x11e206ec5670b55) (w 0xcac3c34bcb8172 0x1e840a4873a979b 0x2afc5a94bcf9072 0x1ebc06c878e957f)) (q (w 0x13a428e4b539056 0x2f4e05c8a8e97a3 0x223c00580070db1 0x8b410481f497bf) (w 0x2c00387c097c7 0x61c1164be9904e 0x2fbe00580070312 0x2d56116803d16a9)))) (q (q (q (w 0xa125f4c00d17d1 0x2fba5f9c3150c3e 0x2c35a4bef801a 0x1eac00687ab000e) (w 0x278e4f1860297eb 0x1c5fbc00d0f85 0x2fe641d81ed03e2 0x20ec003800b17ed)) (q (w 0x16cc1f3871297ef 0x17c0c44bfb8b5a 0x17e121822d03de 0xbda0f7c1cd0c09) (w 0xaf60e9829d057a 0x8b2325c64b0e2d 0x155a5fec1d703a6 0x117c2224bff8712))) (q (q (w 0x300604582cc888b 0x300e26d84dd0f29 0x1df221ec43d0215 0x29ba602c82309ba) (w 0xd9c125856b1282 0x25060ed82f90546 0x2dda537c0eb16ed 0x175c0f74b7781fa)) (q (w 0x3026062897c980f 0x2ada0dbc1b70599 0x18345f84c0b89b6 0x10dc1c34c0d948a) (w 0x134028897c886f 0x1844be4c0f818a 0xe042248b149823 0x13a443b4b1586f6)))))))) (q (q (q (q (q (q (q (w 0x1442601cc030f0a 0x21c5f9451188ca 0x1b1c36b4bf3862a 0x304e0a687368d8f) (w 0x2ff260ac32f06c9 0xfb40254c17861a 0x306e08d811f1833 0x145e1bd837d0a2d)) (q (w 0x29b24e6cc031399 0xbcc1b445178a2e 0x187c0d2855094db 0x104c20c83869807) (w 0x91c1218bf48827 0x307e0dc8016983b 0x7d2610c1d70b59 0x6645fe8c23807e))) (q (q (w 0x309e19a8362984b 0x2fd21bec37d0e69 0x16ac2d9858703a2 0x74c0e8836a8e6b) (w 0x30a62ae85ac86d7 0x1e840ae88bb0a39 0x124416782f10ea6 0x13542f7860f0c22)) (q (w 0x185431a8c209177 0x2b4a28ac5690a2a 0x30863d588ad0ad2 0x308430886350b55) (w 0x15a43d58515115a 0x18d60ae87528a2b 0x1542610c5970f35 0x18540d28c2b83a6)))) (q (q (q (w 0x1852616c5e70ad2 0x30b45854c2f85de 0x2fd42f78b0a985b 0x8bc45d4c31985a) (w 0x161452887a90b66 0x22b42d587ab115a 0x14545fa48bb8f56 0x14562ae8c311176)) (q (w 0x154245dcad30c21 0x22ec2f381a50e6a 0x1cd62cb87ac8bcf 0x22ee60e879b8f36) (w 0x1eb43088c251841 0x16b42c283870bda 0x179c1d887ab1176 0x1574618861b17ea))) (q (q (w 0x18e415186108bcf 0x9a455f48bb8bde 0x1e741678427015e 0x2ef430887b10f4e) (w 0x17bc3cf86170c32 0x29443d287530f52 0x179c45d85850952 0x186c618855d0a2a)) (q (w 0x103c0bb45158f56 0x2afe20d83868bcf 0xb2c02e806315d9 0x102c2f34c21858a) (w 0x15aa618c5b10bcf 0x18340ed8c33876a 0x30de26d87a6986b 0x30e63b981510ea5))))) (q (q (q (q (w 0x1e6261dc5650aa1 0x30f63a98799893e 0x2faa61fc13706d1 0xd1c31c4c4185da) (w 0xbb41624c438a1e 0x311e213898e988b 0x1852624c3b30ad5 0x12644754c4b85da)) (q (w 0x1dbc24d888091d7 0x237c42c48eb91d6 0x2ec6008ac291bf 0x3fc08181869803) (w 0x23ac46f8864989b 0x313e15082c491bf 0x1da2327c64f0c55 0x21fa628c87b0936))) (q (q (w 0x61a629c76d0936 0xd041b14c558016 0xfc1164c578482 0xb14043828698b3) (w 0xcec5fa4c5b8596 0x9445fa4c5d867e 0xbc45fa4c5f84ae 0x2bc3a94c6185e6)) (q (w 0x316c18582c498c7 0x319e2b48bfa98cb 0x270a634c13917c1 0x19fc35d4c6b80ca) (w 0x1cc40af87a88d77 0x95425e48f991f2 0x129c4aa4c6d849e 0x292c2984c6f8a5e)))) (q (q (q (w 0x2bde57b880698e3 0x2f3a2c8c5430b21 0xcdc3f248f991f2 0x1c36006870c8fcb) (w 0x6da06ec40901b9 0xec451641b7818e 0xe0e1c08382945b 0x2ec2217c371085d)) (q (w 0x55c1ec4bb1800a 0x2f3e0d08c4287b3 0x2a92621c19918cd 0x140684aa58342) (w 0x57456840cd819a 0x209e4138be881a3 0x1d6a526c01d1499 0x175c4744ad18156))) (q (q (w 0x3ac60d48e98dda 0x2fa6004833b0136 0xd8a60dc9d506c5 0x7d2633c2e7067a) (w 0x31ce1168c59041a 0x2fba63ac2e706c5 0x2cb263bc2eb05ce 0x2ec53d4c7994a2)) (q (w 0xbac1738b3e94f7 0x31f645f8a2e98f7 0x31fe2a085430b59 0x155a640c29f058d) (w 0x14843d44c8387e6 0x321e00e82ca990b 0xb32644c0eb1585 0x323605d8c8b84fe)))))) (q (q (q (q (q (w 0x15aa647c9650dd9 0x26aa648c551172a 0x32649c5590712 0x2e745614a7b94f6) (w 0x175c3fe4b9d8176 0x58c56747fd864a 0x32560e88c64959f 0xdda64bc163127d)) (q (w 0x27345b643778e36 0x2db615586108e37 0x3266031805d0d69 0xb1a64dc15b0ea5) (w 0xd9264ec6110542 0xc9434b4c9f98ba 0x2c00686f29943 0x3242651c893000e))) (q (q (w 0x175c4334ca5834a 0x2402654c863194f 0x181a655c5ab07de 0x21408441cd839a) (w 0x32be04280c8995b 0x24f638a893d0c59 0x32c6198832f17dd 0xc52620c2511881)) (q (w 0x32ce004808503e6 0x1d4a50fc257143d 0x14245254cb5893e 0x9601280ca996f) (w 0x225a65cc53f18ed 0x225e449888f0bae 0x1bcc4a285d717bd 0x225c003800b001a)))) (q (q (q (w 0x2c006818c912f 0x1c3265dc53f000e 0x340c34cbd84e2 0x2faa660c00b197f) (w 0x175c4504beb8482 0x138c43a4cc3914a 0x138c4394cc58f26 0x175c40b4cc78f22)) (q (w 0xbcc12283629993 0xcdc13883149997 0x6cc65e82c6999b 0x12b406541b38046) (w 0x334601e86b4999f 0x1b5a669c52b0f51 0x7c6434cd5893e 0xecc1d88614990f))) (q (q (w 0xc5404282c68767 0x746684cd784f6 0x3366171875299a3 0xb1266dc0bf058d) (w 0x6d465e4cdd8372 0x16ca65ec2c70596 0x1fd46254cdf8816 0xee2670c5690feb)) (q (w 0x4145aa4ce3848a 0x18442fc861499cb 0x33a6179856519cf 0xb6c24f80af1405) (w 0x33ae13482b69407 0x32ea327c64f0b79 0x1d52676c2e905de 0x1d52677c0bb0182))))) (q (q (q (q (w 0x1c3b3800b001a 0x1c37c4cf18ece 0x33ce443800d0016 0x33d600680070311) (w 0xb1267bc5970df1 0x3643c24cf984e6 0x33f609588f719f7 0x33ca67fc55d0c21)) (q (w 0x15745d64d018b2e 0x34166808b3e9a07 0x1c9c4c18cff0bde 0x2cfa393c36304a2) (w 0x6246798597162e 0x340058007030e 0xcf41a085fd170e 0x1c0c3344d078e4e))) (q (q (w 0x184431b8a949a13 0x18de68387270ad2 0x33ea393c5971051 0x165c5914cfb81d2) (w 0x33cc0c38189162e 0x161c005800d000e 0x18dc17982f10a86 0x2c8e10e8d02962f)) (q (w 0xbc41798cbb05da 0x31fc5f74d078c6e 0x341c59f824b1a17 0x2cfe31b82f305e2) (w 0x341e0d381df0459 0x2c5c59f82511851 0x1d842148806962f 0x2e40558760967f)))) (q (q (q (w 0x9441538d049a1b 0x2a542d686390496 0x343e0d28bac9a0b 0x343c688c2e71a01) (w 0x165c4374d0f802e 0x3400387d09a27 0x5443964d158016 0xec0254d1782aa)) (q (w 0x343a01dc125023e 0x343a025c1d70496 0x2f8208fc1a51856 0x1bb44034be181d2) (w 0x20242a78bf10712 0x25ac372868f1712 0x207a615c5210db6 0x1a3c15c80af17e2))) (q (q (w 0x1d6c40085210dca 0x30ae09b82cf1856 0xae40578bf110c5 0x1a3c61588150eda) (w 0xb3c0d285210dca 0x2fc446f4c2b826e 0x69c0d28c2b1a1f 0xe2437688589857)) (q (w 0x1b24687854f17e2 0x21a44058b890d1a 0x69c615882310fe 0x69408f8c7718e6) (w 0x1dca08fc543059e 0x1df2615c0df01d2 0x2b440f4c7781b6 0x2bda687c75b0f3e))))))) (q (q (q (q (q (q (w 0x340463d4af79a1a 0x102c08f4c7b85ce 0x12c2d9836707f2 0x186c58b8d050b0e) (w 0x16b2025c6170c32 0x34161ac811f8c66 0x34660a081450e85 0x345268dc00b001d)) (q (w 0x2a5463d4d1590f2 0x18c42d682510496 0x92c5d68d050096 0x12c3188a950b5a) (w 0x12e30b81a51a0a 0x47e025811f06c5 0x1da254ac33d06c9 0x2f7a63dc89d05b6))) (q (q (w 0x18cc48b4bdf801a 0x245e025816b06ca 0x217c0a0849f1415 0x245c1c987ad0ed2) (w 0x226c3a3889d0a9e 0x185c0d28b170b2e 0x47c125801704b6 0x92c30c80171a26)) (q (w 0x47c12589cb023e 0x109c5f8885e922f 0x37c3b484a5156e 0x22743c6815509ba) (w 0x2c5c2cb889b0e8e 0x5c12d8617034a 0x2b3c08f824b122e 0x186c00b87270096)))) (q (q (q (w 0x1864689811f0496 0x12e08f824b002e 0x4ac24c8c8f0cd1 0x3a40a4838910be) (w 0x1d1c3d6854f17e2 0x226a0aac25b0b2e 0x165c44e4acf8b2e 0x6945678155191f)) (q (w 0x5c0258d130e4e 0x185c08f824b122e 0x12e58b861b0c32 0xae20aac40f0b65) (w 0x36463449178172 0x34760b383669a0b 0x4d2484c4671211 0x8dc1aa4d1f803a))) (q (q (w 0x34860a18764846f 0x348e16a814306a5 0x21ec692c59310f9 0xc1411182b89a4f) (w 0x199c33486931266 0x16fe21385be9a53 0x9b42f086850e15 0xe410d45e18522)) (q (w 0x8e441f421b807e 0x9241b342399466 0xcac271893c8d0b 0x28ce1278366927b) (w 0x132252ac19f14a9 0x2bdc56c45258a4a 0x164c4304d2b900e 0xc9c5454d2d90be))))) (q (q (q (q (w 0x139c27286b2864f 0x34be2db8c5a9517 0x5fa584c1bb1611 0x2bdc3d24015802a) (w 0x34ce07989249a63 0xb3269ac1430ec1 0x27a442c4d37814a 0x34ee52a81f49a73)) (q (w 0x1d8269ec4db0a3d 0x7445d64d3f81a2 0x350e1e389b29a83 0x35161168c591a75) (w 0x30ea6a3c0fd1249 0x6443784c3b8362 0x30a41068bfa8de3 0x91c12186749a93))) (q (q (w 0x353620685309a97 0x353e0a380570e7d 0x170436085dd0859 0x15e407480e10b7a) (w 0xc0418180b1016a 0x255c348872b19d6 0x9a418f83530d3a 0x124426a8a2a8163)) (q (w 0x38645788f6816b 0x2fec30a85e91549 0x25d4117899519fe 0x1a741a98355059e) (w 0x164c4308d4f01c2 0x217c41a831f0c4a 0x10b63d2861d10ae 0x1f2442380b110bd)))) (q (q (q (w 0x1e9469a880710c6 0x201c21689ff106a 0x1d82058c81f106a 0x14c39f842d82b2) (w 0x1e0c0a787608bbb 0x27fe0d382ba8d83 0x15d631785750991 0x10ba058c0650161)) (q (w 0x147c1e6844d0746 0x1b6c55984c70a3a 0x199c4578075131a 0x17403188f7124a) (w 0x113626d80e910b6 0x19d2577caef14c9 0x69c1164d4f867e 0x18bc05a86069aa3))) (q (q (w 0x15642ae857d10ca 0x216420585b30b62 0x384387871f089a 0x217c2c988610496) (w 0x5c42268858816b 0xc5c19283670f06 0x217c2c988610496 0x157416d88649aa7)) (q (w 0x216420585b30ec2 0x92c6a980b5089a 0x217c403859310c2 0x1136336812a816b) (w 0x215a6a9c40b152d 0x207c2db861d016a 0x217a05ac7a50162 0x92c6964d558b26)))))) (q (q (q (q (q (w 0x353e19d8d4e9aaf 0xda44328c4302ee 0x2a3c16782db1306 0x18943b08af700ae) (w 0x218440382690f4a 0x27aa6acc85f0b26 0x32a4327862b0af2 0x354c2d888650afa)) (q (w 0x164c4308d590816 0x9a43128d5710be 0x193e40f880710c6 0x21844c182cf167d) (w 0x193c18b885f0b26 0x201c43182690f4a 0x2d605880b5103e 0x16ca327c1450ec1))) (q (q (w 0x102c6a983691282 0x217c2c988610496 0x25063278859026e 0x1e924f5c1410ec1) (w 0x2c605880b51282 0x2c205ac3ff1a79 0x69c48140b180ca 0xc9406c8a7e9283)) (q (w 0x2cfe1248ae494ff 0x34f607484db1735 0x35663c181390ec1 0x356e14f829d1305) (w 0x219a6aec1b118e5 0x14aa6afc0b10c2e 0x25c2174d6192aa 0x44c04a89a707a6)))) (q (q (q (w 0x25e330898d022a 0x19d21e9c4510bc5 0x186442b44518b0e 0x218c69580e90bc7) (w 0x19ac45c85e29ac7 0x357c4318ceb0d1a 0x207c3b08af705aa 0x20d40588867100e)) (q (w 0x22bc0954d5f8f4a 0x34d46af4d658d3a 0x357e03288350f4a 0x12c65cf84b10a59) (w 0x104c03884690249 0xc02038c52d0a5e 0x28726b3cb891a0e 0x1cfa6b4c69d0d22))) (q (q (w 0x34ac4314d6b849a 0x355c6af4d6d8c2e 0xb3c30b8d629aaf 0x219c40f834306c6) (w 0x357c42c864f0162 0xd8c1678d6c9ac7 0x24e42d84d6f867a 0x13742268d5d0dca)) (q (w 0x164c430881f01b2 0x19d430c885f10ae 0x1e0c06c8d6f0682 0x355c42c864f1ac6) (w 0x207c05888671abe 0x11466128450889b 0x17541fc864b0c05 0x161c2ac86390b62))))) (q (q (q (q (w 0x13742c98861023e 0x217c61288570cea 0x11341b182cf0c32 0x358c3c180d91ade) (w 0x2c4433881f0c9e 0x219442c8d571abe 0x15645008b88823f 0x1943d2444d834e)) (q (w 0xbe208fc11f0c97 0x308c1164939984a 0x24cc15c81a71403 0x207c06c8c690cd2) (w 0xb6c1a1878315ee 0x2c443383410ec2 0x201c4328d5f1aae 0x35bc49c4d638f4a))) (q (q (w 0x4dc1b180b110ce 0xd9c0b8878301b2 0x47c6af8d571ac6 0x47e032881f0f4a) (w 0x22e4682850110ad 0x237c28e86e50cda 0x1354403876115ee 0x219c40f864f10b2)) (q (w 0x192c42c811f0162 0x29f469580968a03 0x31a457b81390cce 0x1354403885b0f4a) (w 0x1d8416d80650ec2 0x1e0c4328807062e 0x215c42e894d0736 0x142c40f84f514e2)))) (w 0x47c05888670a02 0x12f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,1324083581899038743),(11,1425454),(16,13960298631),(18,963879732268687506),(20,3122240455364105195389349438561857214248787978),(24,62871522110316105037914252),(26,19109802615014329022975860717146882080),(29,544755279439118145865691332752),(34,1541626551262151097847801211600902),(37,139104396050625),(47,8892118868581690892434),(56,564568668108900894724743995537),(61,1026942225236975816),(64,8117414157133615882380),(65,16711958729),(70,14429675667),(74,703177750965524787600633831443),(75,74961296873853152889528406),(88,7896044233145682206806),(90,106390084321065885076029457),(102,117659959279767),(104,4464548965583463874585),(110,136905372827849),(112,1860036677842763807),(125,707150362641645626),(136,14757656497436332810258),(143,74961518347372028088410198),(170,132506721845393),(191,1324083581899038726),(192,10994736874783114616842),(194,23757406307),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(200,14647165183078376472610),(201,92918531571846),(202,95117554827398),(203,99515601338502),(210,1982691),(214,179225227747334),(217,68915671629080378624761991),(219,968374537145409671),(223,819750800968704134),(230,36573843403009611417452576),(238,8597119583838905966732),(245,1621357445551554600),(247,36574286124867380446691360),(249,95669055742090),(250,102266125508746),(256,212523165492200682788326650029407069528578917757329434),(266,544755278406032920444406988938),(269,71335035919336430667890827),(283,11806425149670160719904),(284,8855301942176215605295),(307,16616688732438838669006218255830958086),(309,1666430276136091730),(310,11289920813158069854226),(311,11289920815357093109778),(316,14564114486),(320,511805285337479959051515661745160391819330),(321,1089973376620331187),(322,1089971177462849682),(323,1089973376486105234),(326,93696068076206599713513494),(330,37782510927659966457446429),(331,114859759342597481028821024),(332,931027628072755612994962366496),(342,12215263399),(345,136905573720233),(350,1116998273120755879),(400,1288077325875019807),(403,123617277192009961460531234),(437,869298093518282912),(443,1022606482201643603789332807767),(444,14794739153262386675778),(446,1135039612551176393),(449,123708817064096),(453,1621353595046060072),(454,1139547609419415733),(456,1089990971088363721),(458,14497276039),(459,127558516859049),(471,128107534688406),(473,136903225057464),(476,96768768688297),(480,1486246156249423882),(485,282280554205729115229634494482),(489,13724936103172250427444),(492,4612122915974116933661),(494,9335174022963675136160),(497,132505111175217),(521,1026944424327389329),(532,2066283061724913590297),(533,100067236446375),(534,963817603619627025),(535,282280555275775397087943393298),(536,12470512453668838203410),(539,8412683687543608770707),(542,601703846640862854327546560650),(546,995415378779332754),(550,576930535424586147048366473271),(552,5132046388459559026952729840181334),(554,9150404751430072582169),(565,1135039612819472587),(579,120410953351373),(596,1121521666105204940),(599,1288077324331507737),(600,9187564041576979857568),(602,3247018808625517027353),(604,136354476007638),(606,819754099772031030),(615,15570616455),(616,74961702841851407526166688),(630,2515266406971510306941989988876316),(636,1589821252104241226),(637,1026942225773822109),(638,132506990420137),(640,74961665921324617764823126),(641,72846340947973834312122568),(647,1139536064882999453),(648,8265136760400859725980),(649,1135030266232520860),(650,9335174030106943537182),(651,9298172442926029996188),(658,27808651491857247890653210),(665,282280554095039643588122443794),(666,26296350451642499535708185),(667,3579060201952221806617),(675,123709823385745),(685,869289846577012881),(693,1117024664621220008),(694,1121502422705299616),(697,69293514628534381390676508779802746962),(698,7708172341677700124820318760296474),(701,11585037204685372932122),(703,940939013525403965817992208413),(705,13429734148749316948012),(710,138554573168812),(711,131957301805228),(712,138554371711148),(716,213862528663598),(719,931027628072796158036596424736),(735,111829918476942290041921591),(748,1026942225639629000),(750,7895994680899424231457),(752,36272091640008663909163026),(753,139102582947926),(754,8412584596255769239727),(755,1085482419967213724),(762,1135043461982863540),(763,1117027414004367540),(764,1135041812513890484),(765,3394610777814538117142),(794,711622071800832030),(795,1139547611097211064),(797,14351864145614343323654),(798,13651153631026661179442),(799,1851527),(800,14315123789751604543522),(801,2312442300355490579888528234397714),(802,8855306450176104865846),(803,15089887040847405711394),(804,1085473625619144864),(805,117659488927774),(806,3547451),(808,119861197480086),(809,3547409),(813,3449113),(814,3514649),(815,3547417),(816,3416349),(817,3547421),(818,10588976081698453446681),(821,3514655),(822,3547423),(823,277330306792363168098576302114),(824,14499591248083033849922),(825,222108865871918),(826,963869287847886934),(827,15570755719),(828,3186983),(829,3285287),(830,1819479540909793286),(831,3350827),(832,3186995),(834,869298093920878737),(835,2892087),(837,170976205856790),(839,3547447),(840,3383611),(841,3416379),(843,14020088512500852293692),(845,80273610948675),(850,3547457),(851,3187043),(852,2028448957264014187361744988487686),(853,3187015),(854,14647165200672710262850),(855,3285357),(856,14942313105852063088706),(857,15052993570294320398402),(858,711649014735487006),(859,1117015867454570701),(860,1085497266528428177),(861,2711851),(863,3187027),(864,963856087936147489),(865,2810177),(867,284755528881373903497283764246),(868,3514711),(870,3383643),(871,2842911),(873,3514715),(875,12618090910408166268950),(876,1089951383434608754),(880,37782916796570231252451357),(881,1080944184179867760),(883,702641815480746012),(886,12618090910408166268998),(888,2271899778577775211286597128749090),(889,1116972981198831736),(890,2271899778577775247328590166507564),(892,80273610948714),(893,8338865178902539780240),(894,11585118278274758623261),(895,9298010295746184970396),(896,3416435),(897,3449203),(900,238046415151126),(902,1026919683100868776),(905,138554371571884),(906,12765709898993713274909),(909,41875225666765077449196669880588877850),(910,11806208973589243494429),(912,3416445),(913,1085489020191482032),(915,12482723887),(917,3383667),(921,104883207119021259148984352),(922,10603585566),(938,80273610948632),(939,136905372745926),(955,190767415156762),(956,1121521666642092241),(972,4464634531228745654297),(973,11678236702),(987,1094493471136735379),(988,9150666049830000468166),(990,819735405792378934),(992,837749804301860922),(993,864771402066083904),(995,1292599620488855608),(997,14315123807345938333762),(999,981864992377716826),(1000,1008886590141939808),(1001,7822338331537795268742),(1003,86441553801710807428620317),(1004,36574286156395326617550880),(1006,119861197537484),(1008,119860727742662),(1009,1135006073687965820),(1010,8117409665079062012051),(1011,1139543211977171160),(1016,981904029738696905),(1017,9187582063123053093072),(1018,623997044361371742119478616244),(1019,12987052816778589241376),(1020,114852565067372739238002739),(1022,309521584070576445756839010321),(1043,837768498281513018),(1099,76171477310752275358351477),(1110,125359158403281),(1111,3383583),(1112,2629919),(1113,1445673074652561430),(1114,9150593972441799458873),(1115,1292568831210160160),(1116,10551947470165694996502),(1117,9335174027362191507637),(1118,1292568830941724704),(1119,3449209),(1120,3088705),(1121,1445722008624889912),(1122,36574286156377732283760672),(1123,8264979067335235330075),(1124,1117015867454554321),(1125,3247018815222586794006),(1126,869298093987979421),(1127,309521584070535900715876286496),(1128,36574286124865180886564896),(1129,12986944725439260139551),(1130,2892063),(1131,3088695),(1132,13872496542762008059929),(1133,309517654212968340240143351840),(1134,8855148803293056737310),(1135,136354475982937),(1136,136905372655821),(1137,9150666049830000328902),(1138,66527567552569),(1139,1026937276897755275),(1140,309521584070549424160954171448),(1141,136354474958935),(1142,86441553801713007995387935),(1143,708131022280062442320593084447),(1144,8855139778499468304443),(1145,981834202628743191),(1146,12987016787981636935697),(1147,1288079525166710815),(1148,1008911880251637793),(1149,131953878458426),(1150,109411071344656),(1151,119860122828886),(1152,1135039612819472588),(1153,11437526296992653131814),(1154,136905372745943),(1155,11806479192865622130736),(1156,1135043461982658745),(1157,132506722082992),(1158,828762947891486858),(1159,1288082823433150489),(1160,1026944424931295389),(1161,1085473625686253728),(1162,8154325639884241059904),(1163,11437373169657520111647),(1164,12876277769596593307714),(1165,127558516924591),(1166,68311392898444385069744174),(1167,2398346971950310744086),(1168,1715924790516842528),(1169,132506252411040),(1170,963850593868234838),(1171,100066229313590),(1172,3514721),(1173,2892097),(1174,309514329630138468605683433504),(1175,1085473625417785504),(1176,1085491219751575712),(1177,3449143),(1178,1896046233139855382),(1179,1292586425543950368),(1181,309521584070549411513952895005),(1182,37783211917454912755327005),(1183,869295895300276381),(1184,11437733493362508881970),(1185,2580767),(1186,1134987379708313724),(1187,1026944424931451089),(1188,1139536065151565984),(1189,14430109898),(1190,1139536065151606984),(1191,100617126535338),(1192,9297978754048064987190),(1193,1008893737504391264),(1194,125359426797777),(1195,3383607),(1196,36574286156372784414244886),(1197,1117015867454546120),(1198,2629943),(1199,19647073926779507122053142),(1200,2810167),(1201,1292563883072208918),(1202,3449175),(1203,2810143),(1204,26599578080272879938953242),(1205,3383639),(1206,3088727),(1207,1292563883072307222),(1208,1292563332980850710),(1209,869298093920985248),(1210,9150548936445525671993),(1211,100617260753046),(1212,9150593984536427307062),(1213,2892119),(1214,824241204979908742),(1215,29319661219450040407744537),(1216,34759975017706602023346198),(1217,1085473625686343855),(1218,1425432),(1219,18136064262251954405949466),(1220,986388934446801043),(1221,9335137994166656278737),(1222,3416411),(1223,27808651550416138681237526),(1224,1544785255830536218),(1225,1139547611231748312),(1226,1121524414682103894),(1227,1139543210836205744),(1228,842259997576028190),(1229,1139543209829310624),(1230,10604126238),(1231,7674737343057508827270),(1232,68917073707744515891708064),(1233,16107421726),(1234,7121294492848293650486),(1235,12765561280206010277917),(1236,35063091961364546388115530),(1237,127556637876399),(1238,1134992872366907451),(1239,8929061886975671803965),(1240,864793938631483456),(1241,116009685147786),(1242,1085491216999882918),(1243,2398328957551801262102),(1244,8265123215508995563547),(1245,972895731307430035),(1246,134702658117778),(1247,16711983288),(1248,132505715417264),(1249,1966254),(1250,1425521),(1251,990912328639242394),(1252,15033172015),(1253,15033811040),(1254,1135030266030686301),(1255,1080987070167130256),(1256,13872514559911175847992),(1257,94905289007684416478355482),(1258,136351858475181),(1259,11806208971939372072977),(1260,7084382987553988771984),(1261,1715907196183052320),(1262,37783211921949166198521888),(1263,309520072027714081350872203293),(1264,3039543),(1265,37783396497499936803749944),(1266,37783396497499936804012088),(1267,19647258443769736931311642),(1268,963823652343128097),(1269,963817601472126993),(1270,9150454358654328406176),(1271,1693481561117065272),(1272,13872496542212319518776),(1273,13872496542762679066649),(1274,9298275992726473170974),(1275,3088755),(1276,1085497266528559277),(1277,94905289007702009469853725),(1278,1116998267818156087),(1279,1396207697397170198),(1280,837766299459616934),(1281,4464580488031405129753),(1282,963836846482661433),(1283,136343804387383),(1284,9150422825756194070571),(1285,34759975017706602023346201),(1286,711635265403674654),(1287,132506453704913),(1288,3121467),(1289,11806461178466844147744),(1290,963836846482595895),(1291,7084261359569871495198),(1292,1117027414004408500),(1293,309519768837001462063827255318),(1294,11585073225236054728730),(1295,1085473625686335657),(1296,132506990543049),(1297,132506722107501),(1298,132506722107441),(1299,15167463463),(1300,1013416029702013078),(1301,132506252443864),(1302,14631510217),(1303,1693481561116835896),(1304,1080959577744744497),(1305,869298093786661009),(1306,1089990971155439762),(1307,106114683740217),(1308,9150449786876590481433),(1309,8412728725739308417174),(1310,123709488177302),(1311,9335115471767989592245),(1312,1288079523354763293),(1313,7084252354570109820987),(1314,14497276051),(1315,132505581207753),(1316,8855301946026721869968),(1317,1026944424662982860),(1318,14430126215),(1319,1013430876397363357),(1320,1121521666642092236),(1321,5829873742162616893457),(1322,136352328261805),(1323,207260089573398),(1324,309514329630174497402702397472),(1325,1026944424931451080),(1326,13872496542762007986201),(1327,113643639274792352479641625),(1328,132506252296390),(1329,106115020226720),(1330,1085492869623087313),(1331,9298280542513307254996),(1332,1117016417008984224),(1333,869298094457823392),(1334,1121502421899878560),(1335,968361891486474387),(1336,8043744272225300602907),(1337,963886330949066886),(1338,1292586425544015904),(1339,29319845722898681519357974),(1340,10551929440923711389721),(1341,68915560944106289157628051),(1342,27808651491856696322809878),(1343,4611951758295341195293),(1344,5050894460773731803735194545209366),(1345,1013430876196315281),(1346,693282995252667918627511648273),(1347,14027399334),(1348,1292566082363932698),(1349,123315045737123898500644930),(1350,1121520016703504534),(1351,2066283061724913590294),(1352,11806479192865420607517),(1353,1693488158186733656),(1354,1139516820946329760),(1355,136905372598448),(1356,29319698144468883111936022),(1357,132502963167313),(1358,132505110650929),(1359,113647919311233919278841905),(1360,7626978365443625745080110658355225),(1361,9298244508218461757648),(1362,8892375597952793968813),(1363,29319698112917294823981078),(1364,3579064711049474465818),(1365,10551803340134145040406),(1366,4612172457219889520669),(1367,702640708921843736),(1368,14430126230),(1369,12765709902292852490266),(1370,7674737343058112921744),(1371,29319845736440270149648410),(1372,132506990542953),(1373,127556637827241),(1374,118211594346643),(1375,8892357580805304320145),(1376,16926990841650492131721238),(1377,824246703410593939),(1378,132506319249577),(1379,12987052816778924392473),(1380,869295894494970001),(1381,14020088505352482938909),(1382,132506251255879),(1383,16241279023),(1384,837701420219359255),(1385,1085495067505270953),(1386,8412728726288929980573),(1387,972895730300936330),(1388,284744042757759830836367278102),(1389,68311614263863674535338006),(1390,1121529914053034197),(1391,13651153631026661310546),(1392,16107618358),(1393,98416425320586),(1394,869298093987963025),(1395,1022417731398590602),(1396,128106058031264),(1397,132506252296327),(1398,98416425255046),(1399,9187573055923261546705),(1400,123709823778905),(1401,1094475876803010707),(1402,10551929453568162258970),(1403,117659958239255),(1404,37783211944479808651763729),(1405,309521584070549411513952870417),(1406,2515308503280075497729613917339700),(1407,299616249518986732073845473305),(1408,950360688727310483),(1409,101167352111254),(1410,127558516924585),(1411,136904365760681),(1412,15168036999),(1413,136905574195416),(1414,11584965138294637936671),(1415,12765561280205473407007),(1416,9298280541963282972876),(1417,74961665925842512922607814),(1418,614091407762758549366939762834),(1419,139104932995265),(1420,8080619775119255486618),(1421,11437373169657520209951),(1422,100067235995702),(1423,1697892797673570336),(1424,616566981956874076480680198176),(1425,9187564040474582122543),(1426,123709354016928),(1427,1585381974309797920),(1428,14497276114),(1429,136905372827856),(1430,1121530462130938039),(1431,1017922379652120710),(1432,1117012018962473160),(1433,123708816728209),(1434,981904030141407378),(1435,36573843362462369216593952),(1436,596758433233301074223644999712),(1437,100059182383134),(1438,13872514559911175979096),(1439,869298093920854161),(1440,981902930227069129),(1441,7047012391),(1442,11806208973588706598929),(1443,136905372688582),(1444,9298280541963283046608),(1445,37782879880561336984756250),(1446,1292583676697788442),(1447,12215115830),(1448,12214255663),(1449,8855274911783164182555),(1450,792729753094414482),(1451,4464503924087350042641),(1452,12617969311018800898073),(1453,1085473625417687185),(1454,1765472633627410472),(1455,12619041168280206852168),(1456,7626953570371634206016490371997718),(1457,10551929440373620023313),(1458,136354476007629),(1459,72542670448848202592682128),(1460,15101206702),(1461,8265082650124920168495),(1462,1121523863249158325),(1463,8929206035155875692742),(1464,132506319397062),(1465,132506319511753),(1466,12654903332112488210463),(1467,968376734960574611),(1468,1085473625686147217),(1469,14564270246),(1470,13652184952592550150194),(1471,132506990485703),(1472,132506990485680),(1473,15168364710),(1474,1017931725500956806),(1475,15369437304),(1476,11437499272096421175334),(1477,118211594346631),(1478,1117015867454554311),(1479,8892199941622528737425),(1480,1876183),(1481,1085473625619234989),(1482,15168250022),(1483,132506990739537),(1484,118761685434503),(1485,29319845686869884500394006),(1486,828762947488833683),(1487,8892357587952868163744),(1488,9298244499970782232777),(1489,15571017894),(1490,8892357587952868188320),(1491,138554640040137),(1492,1094477526137757862),(1493,1121502422705299632),(1494,1044959370579132584),(1495,8929061901822569136274),(1496,1089973376687267975),(1497,16241967270),(1498,9187564044325960188108),(1499,76171514204273961640632536),(1500,11806479192865622130720),(1501,11806479192865622065184),(1502,1139547610493149365),(1503,842273746773524627),(1504,968376736504135827),(1505,136905372745894),(1506,8412728729038245593245),(1507,1139536065151606983),(1508,8597151127729606156438),(1509,12617969311018801094687),(1510,8264843975289668640829),(1511,9335151509361906786461),(1512,12987070831177165439005),(1513,3209985700644520198175),(1514,8006855317920656318642),(1515,8892393620597372199057),(1516,616566981956874076480680189984),(1517,138554640113865),(1518,623997044472101772548600701142),(1519,8929251051358054056050),(1520,86441553675610017862246425),(1521,6973707026161670078602),(1522,123159866687693),(1523,1932097572362125344),(1524,477899565403894972799394144400),(1525,869297544769167533),(1526,819742003734659211),(1527,8412526042313250930856),(1528,15571108055),(1529,56826413423925238221193367),(1530,810742502202261534),(1531,864790096045736000),(1532,58035339234529919429312576),(1533,1135039612819210412),(1534,101716571013289),(1535,15167963207),(1536,824250002012627091),(1537,15570788518),(1538,8264979100320718872634),(1539,309521584070576447957808644128),(1540,7932924197847889428614),(1541,37782510941183411468107802),(1542,1121520566459113619),(1543,968374535870103697),(1544,824246153050734730),(1545,6715263390865646919705),(1546,869297544769216672),(1547,851283146326794409),(1548,995390085313699978),(1549,9150454358654328373421),(1550,8892141388779454971934),(1551,12282290222),(1552,101167352111270),(1553,12483657899),(1554,102266997956777),(1555,1139516821147680944),(1556,136905372827824),(1557,711654509138894875),(1558,1139547611097399465),(1559,1121523865061089449),(1560,8892393589807892381852),(1561,1117024664621359272),(1562,131957033476281),(1563,8043492053604476100638),(1564,711654509541335070),(1565,136904365695145),(1566,47757034509309081146548254),(1567,106115221553185),(1568,9187564022332975931565),(1569,1135044011469701289),(1570,1121502422369714342),(1571,34760011924705551143452694),(1572,1117024664621293736),(1573,1121523865061171383),(1574,986380138286637190),(1575,1103483076057931942),(1576,123152416579671),(1577,1089994262777110615),(1578,68915413320611904489668742),(1579,1139516820946280621),(1580,96768768655499),(1581,8929061902373466046630),(1582,7121294485151041167390),(1583,8892199937224012447774),(1584,9187347845151808798750),(1585,711616573571579927),(1586,8929075413172348158118),(1587,1139516820879220912),(1588,10551785325185745502233),(1589,1966239),(1590,7121262966551994310710),(1591,8412728728488557338784),(1592,8412728725739174199456),(1593,1067455378080784550),(1594,869298094457921712),(1595,6862891406993494630427),(1596,75264635309063060177035447),(1597,136346555850807),(1598,1896143544348508216),(1599,16175112368),(1600,851281496925184150),(1601,15168315558),(1602,106393736979049514258399262),(1603,12349530247),(1604,824246703410618515),(1605,1094475325906272403),(1606,1094475325906346131),(1607,16643981359),(1608,1117024664151195814),(1609,100617058852935),(1610,73146985784707876111392937),(1611,869295895300268189),(1612,96217871826974),(1613,711622069653323793),(1614,9187523484988258820246),(1615,58337459954917691727519774),(1616,114852565094406981989916701),(1617,1116991675178483832),(1618,1117025764602347686),(1619,9298122849998177460310),(1620,9298249001915302977622),(1621,1135039612819472525),(1622,8043492070650799120522),(1623,819742004003135622),(1624,68915893012529460567990440),(1625,56826413405907541311021203),(1626,711635267551420446),(1627,8412728729038313152669),(1628,68613661539609205741576364),(1629,124806650757288),(1630,8412557571909225906326),(1631,68915413320611904489603206),(1632,8412526040113757872262),(1633,9298249016208954138736),(1634,9150566931049000927325),(1635,8929206002164486258781),(1636,9150404784419448447030),(1637,1121502422705234089),(1638,6899906541816393212058),(1639,75263934283211826116313222),(1640,711653963410325534),(1641,8117540284311528013854),(1642,103367622207080622914215958),(1643,6936818046012461760659),(1644,711635265940561950),(1645,968375087236792467),(1646,101167352135855),(1647,132506722246832),(1648,5111783787408689352836095596200105),(1649,106114617524393),(1650,8080516174183870578843),(1651,9298280542513306992820),(1652,9298280542510689714345),(1653,11437499272096421175318),(1654,1121521114201645228),(1655,824246153117777944),(1656,98967590600728),(1657,98967590600810),(1658,8412526040113959207050),(1659,80273610948655),(1660,828762948898177171),(1661,981870484633411611),(1662,10552519480646496944159),(1663,136905574195384),(1664,98967590600751),(1665,9187564040474582171816),(1666,10551803352778528759833),(1667,96768767647783),(1668,3039519),(1669,8892141388229699272872),(1670,117651435413527),(1671,963872585442344983),(1672,7121276478999808507951),(1673,14630469679),(1674,1008905284121591904),(1675,79171347030045),(1676,1008885483583037465),(1677,564555065922452710034360025104),(1678,869298093987979409),(1679,87971601793159),(1680,1008859097451470879),(1681,11806208974138932191257),(1682,131956428595296),(1683,16107962464),(1684,710595718614070529746301829142),(1686,16107880534),(1687,6863017558368784269427),(1688,963870386419318807),(1689,64684431138816591129526358),(1690,963817603619627039),(1691,100617260679191),(1692,1008923970047057953),(1693,9150449853955390660746),(1694,309514329630138465305336471574),(1695,64681995898348245719982140),(1696,8560307163784455504039),(1697,986404330495336599),(1698,74960485203602560628678822),(1699,64684431147823790384267350),(1700,9298280541963551113387),(1701,8892294512816187367510),(1702,123709554950289),(1703,7896075762190894997590),(1704,96768768688167),(1705,136905372737712),(1706,14362222678),(1707,7896044233145816834134),(1708,963856087935885343),(1709,1085473625216540847),(1710,1067455378080784553),(1711,7896071256942939856982),(1712,1026944424864317652),(1714,176473763995674),(1715,52178486817342868605389232924977979442),(1716,11843327642267988451354),(1717,8892294511166784978960),(1718,5131979523069984658205783380713498)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522864,get4 s2522864 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522864 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc0b58d6d0f49 0x29c404b8367142a 0x47c280850b09ea 0x219c403881f1aae) (w 0x25e4328d5f0162 0x34b208fc1a718e5 0x219c6af8097162e 0xd0433a40978162)) (q (w 0xe6e2cb885e8163 0x234c2be83f91655 0x18542ea84910c56 0x1406430899519fe) (w 0x234c2ea84911615 0x16cc2be83f90c56 0x193e43089951852 0x2fec30a84671549))) (q (q (w 0x234e430899519fe 0x25c49cc39b0fd9 0x27041f58386812f 0x96c0aa4a158b62) (w 0x35345998a5094e3 0x6ac0d48266954b 0xd920d4c1e103ca 0x275437f41e585e2)) (q (w 0x2554528853084cf 0x2942695c5050a12 0x355e29785310a12 0x357e06b80a51451) (w 0x283a6b1c6a70309 0xf4c2e04d6d8bda 0x1c2c0c283d38b7a 0x61632086470d4e)))) (q (q (q (w 0x2882058c33d0161 0x16543f645bd950e 0x35be20e852e8d4f 0x119450a4d7182d2) (w 0x35d64a6852c9ae7 0x216442b84db1a7d 0x219430e881f063e 0x5744674d3f90ce)) (q (w 0x219442c876111be 0x219c18f8d3f10c6 0x28164328a05103e 0x19d22bac5750609) (w 0x2ed269fc2e905de 0x16262d885b30b12 0x16262c48415157d 0x2afe12c82530ce9))) (q (q (w 0xc14180807d0795 0x1c84494850080fb 0xd5469f869f0d46 0xc7c42c822f0486) (w 0x25c502881f10ce 0x24a432743cb8b36 0x216434f86a30e42 0xb3c4694501863e)) (q (w 0xc7c1e5850106a6 0x1fb4502881f10ce 0x34b43f6864b0b36 0x14060dc8c208797) (w 0x27a441a839b0795 0x16c21e5c859106a 0x193e2c3824307e6 0x237c0528a570c0d))))) (q (q (q (q (w 0x193c33a829d059a 0x6e448d85570ab2 0xb3c30b81a5184a 0x14043d28865012e) (w 0xf2c0328861012e 0x147c26e85e28c9f 0xc741a986a31252 0x182c1fc8bcf0f06)) (q (w 0x11442d685b11702 0xb3c1748d3f1a96 0x25a228c097103e 0x193c43084510a02) (w 0xf2e1e5883510b2 0x114604b81b91a89 0xf2e3f68d550795 0x16ca2f1c1db1609))) (q (q (w 0xf2a327c55f0836 0x20d442c89e90736 0xa7c15182c48797 0x247c1398d3691a7) (w 0x1e94492822f1a96 0x7d40328063045a 0x164c43089b500ba 0x207c433831f0796)) (q (w 0x217c04b81b9106a 0x207a3f6c39b0fda 0xb3c28040e181c2 0x114428049e986ae) (w 0x38434e89e9045e 0x192c41a8857012e 0x38649c87ed0c32 0x6942c989951235)))) (q (q (q (w 0x38442f87ed0c2e 0x316a070c939012e 0x10b46b54451835e 0x248c5928a151272) (w 0x217409b840b0a5e 0xf2e41a80e10796 0x14162828a651aad 0x1e92325cd350f49)) (q (w 0x21843538d350bba 0x38641a80e10796 0x23da1e5c42d1069 0x112216c4db14ea) (w 0x2a41ed8033040a 0x454182862f014e 0x198c32687211556 0xc9437286dd0cda))) (q (q (w 0x28cc33a404581b2 0x38417382eb1a9e 0x9546a740a7812e 0x384053836506d2) (w 0x19d40588a32814f 0x25c07082e705d6 0xda412a80b08153 0x2a607080a906ca)) (q (w 0x21d2058c4270c79 0x1812102c8ab09b6 0x177638783530c4e 0x18f619b83390979) (w 0x5523f6c6270a39 0xdc423e49958ac2 0x15a42d949e986da 0x285611e8356940b)))))) (q (q (q (q (q (w 0x295e05c896f15e9 0x30a2582c597113d 0xc825dac217041e 0x24cc4ff4d2d94ea) (w 0x34de11a891e9a6b 0x21c269acd350cd1 0x109c38a4d3f8b26 0x29de06d8a769a8b)) (q (w 0x1da26b5c5650aa9 0x136c3634d778b2e 0x281c22a87589af3 0x281c51c875c88ab) (w 0x28e626d81cc940f 0x318e2398af718c5 0x29d267ac00b19e9 0x20f23ebc7d709ba))) (q (q (w 0x137401a4d7b8b2e 0x226c3c6884d0faa 0x35fe1c486ec9afb 0x2f7a53bc4dd14ed) (w 0x61c1624bdf911e 0x30de61b87b49b03 0x360e3c780db10e1 0x9e26c2c66d1481)) (q (w 0xc1a696c4911a5a 0xd52111c2bb0446 0x1a4c34e8305043e 0x316a6c3c667115e) (w 0x361c47b4d89836a 0x18026c5c31f01d2 0x185229ec53d0a72 0x2e44044d8d8aba)))) (q (q (q (w 0x88449a4d8f90ae 0x3dc69949358cd2 0x21bc24c8d7c9a67 0xc9c5454d7d913a) (w 0x1c0068d1a9b23 0x364e07488009a37 0x10026c0c18b1b01 0xe7426c86ad0d7a)) (q (w 0x11e423d851d089e 0x259436d853d13d2 0x2a9c33488af117e 0x100607484991172) (w 0x2e5a227ca091139 0x9644ca46ad8ab2 0x1af60de818c84b3 0x265616b84990c0d))) (q (q (w 0x282619c833717e9 0x1b9a5cbc3370ce9 0x1b9e0058007001a 0x2c003800d0dc5) (w 0x9a421385c09b2b 0x16b410b8bfa9b2f 0x227c26d886e9b33 0x36762f586109b37)) (q (w 0x2c326cfc13f0efd 0x16145954b0d83ce 0x368e10b85ac9b43 0xefe07383bf0995) (w 0x4aa103c20719e9 0x2c5c44e4da581b2 0x1eb26d3c89f1132 0x32ea6d4c82911ee))))) (q (q (q (q (w 0x24dc5204dab84a2 0x524397493789ba 0x27ec43a4dad827e 0x20bc44e88ab0f26) (w 0x66c0cf825e9b5f 0x36b452987309b63 0x36b609f8aaa94a7 0x21ba6d9c13b0f0d)) (q (w 0x24cc1114da99b52 0x88e33386690d26 0x1b8a3ebc13f0fad 0xcc45194db58b2a) (w 0x35f66be885e9467 0xd8a216c1490859 0x114c2f04db784a2 0x1c542bf862d00f2))) (q (q (w 0x263439081130dfa 0x290433386610d26 0x20fa2bfc3250276 0x1d722f0c76b02ba) (w 0x18d26dcc14b028a 0x1c3e746358296 0x1dba6ddc00d0016 0x4fc3a84dbd815a)) (q (w 0x270a61ccc39028a 0x222c6ca4dbf843a 0x21d4074882e9b2b 0x21b64368dba9b83) (w 0xe326ddc4a5105d 0x1d1468d4dc385d2 0x1d440ad872e8e8b 0x36ec3ad4d179a2e)))) (q (q (q (w 0x36ee2ae8c4a9a37 0x37163b8849b10cd 0x35f26e3c0ad0ed1 0x5b45364d7d8b2e) (w 0x2ea43fa4dc984aa 0xbac0cd81d103b2 0x326e0a48c9a9753 0x326c39881450e59)) (q (w 0x24be175892e9b97 0x12dc2be83b31441 0x18542ea84670c52 0x28a1d9c55d19fe) (w 0x28e08d812108da 0x1c32236c33f15c9 0x93c1b04ae5970e 0xe2437d424f82da))) (q (q (w 0x69437dc21d096a 0x1e326e7cb5b1b9b 0xfe439a8dcf0b2e 0x8744e1861d09d2) (w 0x1b9433684ae9b9f 0x1cd46e8c521095f 0x11b46794dcf9b9e 0x373412d846d8f1a)) (q (w 0xfe46df861d0b2e 0x373c17384e91ba2 0x156c5fa4dcf8e6a 0x5143988c9f05ce) (w 0x373c09b8c391936 0x373c257851c9b9f 0x2de44d144af8e6a 0x326c0a28c5d0e62))))))) (q (q (q (q (q (q (w 0x2c1425781371872 0xcfc19d886c895f 0x373e0b68b789937 0x366c44f89210765) (w 0x146410e85971386 0x12bc176814508e6 0x18dc4e143b38936 0xece10e82ed0766)) (q (w 0x2274414842d0801 0x165c2ca889f10de 0x126c0a284af0c6f 0x185c257c3b3015a) (w 0x374e38486e49243 0x375636b89671171 0x20a437d80690801 0xfe40d2886f113a))) (q (q (w 0x166c6e985210b2e 0x1864056849b028a 0x248425789c300d3 0x187c1d9c21d0766) (w 0x12be31083b28803 0x21bc44d8d9b0d8d 0x100425789218b2e 0x186c056849b028a)) (q (w 0x310c31b43b38766 0x51430e8dbf04ae 0x10061d980ad0936 0x5b46e883f91b99) (w 0x95c1b483630696 0x6640cd849b028a 0x270c1d9840105d6 0x100630b83b3843a)))) (q (q (q (w 0xecc2008b1700d1 0x187c034c21d1386 0xecc31089208767 0x1a4056849b028a) (w 0x1e0a034c0690c36 0x94453f8363067e 0xece33a8867103e 0x36ba053c16d014d)) (q (w 0x22bc34986db158e 0x100628c89cd0cce 0x136c07484a5156d 0x21b43f188271946) (w 0xcfc12744af828a 0x173c5ea8b2c849f 0x15242e945c58b8a 0x18242a746378c22))) (q (q (w 0x152c6254921890a 0x18dc2e189210902 0x18de2e282c7188a 0x248616184810aad) (w 0x2f22563c54b091d 0x171c59686111242 0x17162e286370b9a 0x171e1288da306c5)) (q (w 0xe1c246854b1215 0x6845b98251097e 0x248623385d28c6f 0x1fc25084a3085d) (w 0x1b6c58684c70a3a 0x22bc1e68693131a 0x22e453e8d3d0cce 0x2cb607484db028a))))) (q (q (q (q (w 0x93c49480b50e7d 0xecc3c1869510c2 0x9d43868a7f161a 0x2cb405282c704c6) (w 0x216c42e881f10be 0x16dc0a2885710ce 0x283c04f82ae8767 0xd8c2d48bf10b86)) (q (w 0x32ec5f8409f8676 0x209a157c2510b52 0xcfc64d87e31a7a 0xfe404f82af06c6) (w 0x514200812c813f 0x23242e58b28855f 0x27c62489cf17e2 0xe4c55a8b91055e))) (q (q (w 0x51428c821d058a 0x27e034861d0766 0x27c16185cd1705 0x187403483b30b8a) (w 0xf842d8409f814a 0x209e3ee84019296 0x3152464c40f04b6 0x5b41b289cf8676)) (q (w 0x34f444f4b0d849e 0x270a5e4c82910de 0xecc04f821d1192 0x2ac204fc0690c3a) (w 0x312e1638bd58b9e 0x312a6e6c7b90919 0x187403483b3013e 0x207c596885e813f)))) (q (q (q (w 0xece42b886710b6 0x11c55380d70245 0x11a423283f9067e 0x232425f899f055e) (w 0x2ca42488c3516f6 0x15542e5818d1976 0x146410e83931706 0xb0417682e7028a)) (q (w 0xecc05f80c7013e 0x1a42db861d014a 0x12bc0d08a0e808f 0x156a157c421086a) (w 0x1143c1816d82da 0x136c216851d0e7e 0x211c40f867511be 0x146442b88670f92))) (q (q (w 0x2ad41664045828a 0x2f541c988c9055e 0x114023821d1562 0x187404f82e705da) (w 0x13c4be404580d2 0x1160228dbe808f 0x95c04fc56117f5 0x1146df82af8332)) (q (w 0x2fc063818c808b 0x11630f80448767 0xda4618833f139d 0x267c2d485a306c6) (w 0x2fc1c98bf11722 0x694034821d0736 0xfda216c023008a 0x152c10b87130786)))))) (q (q (q (q (q (w 0x96c53885b106c6 0x114311842d081e 0x12be10e82c51386 0x6942adcb830735) (w 0xb0402287c980d2 0x164c44e44af895e 0x3e607c84d290b7 0x12bc02282c30f91)) (q (w 0xbb464e87f4895f 0x273e0478ab08f93 0xf1c4a585a917e1 0x31d41cd81bd12fa) (w 0x2cb60d2829f04e6 0x283a5bdc43f1561 0x2e4455a848d08ba 0x2e0a5eacab10726))) (q (q (w 0x152c2d94c4b834a 0x375e10e8bd49ba3 0x375c558843f008d 0xe6c62581bd0c46) (w 0x11e0348045095e 0x12be1c98b911b99 0x11e10e80471385 0x2ca41c88d431295)) (q (w 0x2fc43dc88e31892 0x238e64883931722 0x114624c19b1b11 0x10b2023c04705d6) (w 0x2e0c4648bd50582 0x694310859710be 0x11c0228069043a 0x350e2a0854e885b)))) (q (q (q (w 0x3192216c42d1b7d 0x95c1b1819b036a 0x66c6704d8985d6 0x7546324ce185d6) (w 0xda4199817702aa 0x66c28c825706c6 0x11c2168dbf05d6 0x11845b74045808a)) (q (w 0x1232023c3931652 0x1654451442d8726 0x36de1a08db69b9b 0x147426a8a930c71) (w 0x19a445788bf0db6 0x15641b185a5025a 0x1c65f4a938096 0xcf46328cbf8016))) (q (q (w 0x2c5c6db8c8f1526 0x2a4e02585411b12 0x29454982c10ab5 0x2f522adc617034a) (w 0x156c1cd8b831192 0x185c0d2821d0c32 0x18e42d2804a8ab7 0x2a4e19e8c750542)) (q (w 0x514034855b0089 0x129458b8c8e80d3 0x123a022c04500d2 0x270a034c489171a) (w 0x2082022c21d008a 0xbb42e2455b980a 0x2e361f087e08b8b 0x11439a4bd58b62))))) (q (q (q (q (w 0x301655a8b82808b 0x1daa6ebc33f19e5 0x1ff43c64dd98b26 0x20a444d889d0e8e) (w 0x35da3fec597160a 0x22e43c24045808a 0x7642a84ddb9556 0x1b9a6efc1b51bbb)) (q (w 0x17145ee46e78f16 0x1a22e2cdbb19fe 0x9d42e7870d070a 0x2b1a13ac0c5058e) (w 0xb1c16585c70b9e 0x375a13ac0c504ea 0x58c64b83650b2e 0x1e2e15780450b8f))) (q (q (w 0x87c01683fd00d5 0xc140fd83db0dea 0x37c08a862f0846 0x1b343908325134e) (w 0x21bc32986630c9a 0x2134442878d0e8e 0x1b743b48829113e 0x165c1cd86e50db6)) (q (w 0x1e2c68b89cd0a3a 0x9d446f861d0b36 0x14642e28045055e 0x119c24084b680d7) (w 0x1d5c5ed87c904eb 0x6946dd855d19fe 0x194e46f87fc8b8b 0x17140228d890b8e)))) (q (q (q (w 0xa1a2e3c51900d6 0x11cc5588b2d087e 0x171c06282c70596 0x1ae03580450c46) (w 0x171e3b5849b10c1 0x270a331cc5110bd 0x1d22035c21d00d6 0x20ac3c78cc315f2)) (q (w 0x1bd66e68595114a 0x59c1b4825b1b7d 0x2432035c04500d6 0x33da3c5cd81037a) (w 0x1f2602281631912 0x1f223fec5cd0c7d 0x1f26022805b00c2 0x172c5438471070d))) (q (q (w 0x17542a8890b0b66 0x36bc30386050ab2 0x1b9436f864d117e 0x31fc4e685130a3a) (w 0x1f2468b82cf0c3a 0x146425c88df06be 0x36fc238c06b05da 0x31405d82c10142)) (q (w 0x1ac3e482e7008a 0x227c370878c8973 0xfe42be85971052 0x181c2ac85b30b5a) (w 0x1b7c32688bf1b5e 0x345c46f851d0dca 0x2482289c519139a 0xb3424780690a9a)))))))) (q (q (q (q (q (q (q (w 0x25f413f84410f6e 0xb3c28c861d0a26 0x1ac1af87c905da 0x11225ccdbf0972) (w 0x2e2a25cc4b900b6 0x1405084710b9e 0xb3403582e70f92 0x11425c80c1037a)) (q (w 0x368c1b340a19b7e 0x156468081bd84a2 0x193445f8daf0c0e 0x237c28e86e50dbe) (w 0x42a238c519139a 0x31409a803d011a 0xb3c022861d08e2 0x345c17582ed05ce))) (q (q (w 0x36fc050806b0f92 0xf4046897c8143 0x43c2cb846c8217 0x181c6d7446d84b6) (w 0x1b9436f864d117e 0x15642d883f90a36 0x1bfc4e681bd042e 0xb3c28c88df08da)) (q (w 0x6f2236c25b16f2 0x3004006848f0a96 0x11b40628c0f0882 0xb9c12d8c7f0c3a) (w 0x59c03582eb05da 0x2866df80450142 0x58c236c5190ca5 0x1ac17680a1008a)))) (q (q (q (w 0x12e62198ab088e3 0x1a431b843f18a9 0x2ec40d28c4b0972 0x31fc2388623018a) (w 0xbac17682e70a32 0x114050806b06be 0x146446f86f488e3 0x144e248842c8973)) (q (w 0x11c425c80c50dea 0xbb4050804502c6 0x16c67b447180d6 0x146e6448bb10973) (w 0x11b22e7c33f1225 0x1ae03582ed0142 0x11b6062810b0269 0x2ec4236851b00d5))) (q (q (w 0x1ae02284710142 0x112050c0bb0329 0x1712035c06b00aa 0x3354436447185da) (w 0x11c409b8d7c8a37 0x146403586210c3e 0x1a22e2c04502c6 0x32f413d83850892)) (q (w 0x1a63108b93058e 0x227444d89d1113d 0x147436f88bf0b2e 0x31403482cf0a26) (w 0x4dc31089cd0b8a 0x11430f847102c6 0x3262034c51900d6 0x87411c438580ca))))) (q (q (q (q (w 0x11260998cd08473 0x382289c2b118c5 0xdfc1be40a7814e 0x17161748c9c86fb) (w 0x2fa231bc0871965 0x66c6744653833e 0x1f2658b8ce08deb 0x1bc2485c2a31901)) (q (w 0x60c0d4453b8a76 0x6a60a38d368307 0x29fa050c0c10141 0x6842c446f1827e) (w 0x1fd617687f48b13 0x1122140c53d0501 0x58c3294449810a 0x243663f8d728ca7))) (q (q (w 0x29da2c4c2530b11 0x55c14a4913827e 0x248609f8936852b 0x21b433a80a50d8d) (w 0x4d468b89cd17be 0x14641878333065e 0x362468849378c42 0x24da4e8c61f0c92)) (q (w 0x27441b2836904b6 0x187c6c4847111be 0x1a43248519008a 0x4044be447180d6) (w 0x3145bb81350c7e 0x6940348471126f 0x1a6022806b0c3e 0x1ae1f583e50b69)))) (q (q (q (w 0x11c606080bb0311 0x1a610e80691385 0xdb442886ed108d 0x21846618a5c93a3) (w 0x325253bc76b1146 0xd941b48b67065e 0x1e2e005878a950f 0x28c1b3821104bd)) (q (w 0xbac07783331912 0x137439740a385ce 0x83467a425f8e82 0x2be62c385b0958f) (w 0x4dc03486191af9 0x3402596c04502c6 0x36dc1b4833d04ae 0x266c6804b7786ca))) (q (q (w 0x36fc5bb82eb05ce 0x2cb60348b2d16ef 0x1e2a5c9cb171385 0x2e4c596478b94f6) (w 0x31d2596c21d00d2 0x2a525c9c33d1b62 0x185c5964a9585ce 0x273c1434b2d80d2)) (q (w 0x2c54288848c939f 0x29ec3c58a930a96 0x3141638db70596 0x185c6c4861902c6) (w 0x123a288c04b0a82 0xb342a5848d12b6 0xebc28882e7139e 0x36fc30d86170096)))))) (q (q (q (q (q (w 0x2cb406280690a32 0x186c4e743af808a 0x2e4c06282ed058e 0xebc30b8167162e) (w 0x1145968069043a 0x186c5d8810a82cf 0x25f2085c0c5026a 0x4d401e8b9d190e)) (q (w 0x185c08543af818a 0x1140348b2d02ce 0x1a62ca887c808b 0x42e4c687010ae5) (w 0x5ac0b3c0451391 0x1da420586fa891b 0x1eb4288c597034a 0x35da2b9cdbf0b2e))) (q (q (w 0xe6e1cd8573093e 0x4dc0b38173191e 0x2b342fd4573891a 0x127c05684e3096a) (w 0x217c3d6886f1052 0x1da43c6889f1132 0x165430e861f113a 0x15cc24681370b2e)) (q (w 0x15ca246c16702e2 0x2aaa246c48d0c2e 0xc9429a4573815a 0x15fe271857e8df7) (w 0x217c28884911b75 0x165c10e89c30f5a 0x5ac2468173026e 0x3642bf451182ce)))) (q (q (q (w 0x1e343a3882910de 0x165c30e889f0f5a 0x5cc0b885fd0562 0x59c0b585110c3e) (w 0x12362888617091a 0x2d9a288c04500d1 0x1343e8457f9892 0x273e1738c148f17)) (q (w 0x14c453dcb250975 0x2b361f9854e9527 0x28c28b856b1526 0x18840d28a8705d6) (w 0x28e2468167043a 0xbac51482c11921 0x15ac0818db48ad7 0x262410e857f1762))) (q (q (w 0x59c05181a50c46 0x138c3be40a3891a 0x154051456b9042 0x131c27186e68147) (w 0x29451480d701de 0x1c3c4b586cd19aa 0x21b433a8a5d084e 0x1f8c67888971946)) (q (w 0x15fe16782e717be 0x1b3466a8d5f098d 0x109c34b871f12d6 0x328c436867509c6) (w 0x1b9c5ef87e319e2 0xd9418b8333065e 0x24bc32486210afe 0x1c3c20583768aff))))) (q (q (q (q (w 0x21b433a849f14ba 0x2f7c67888971946 0xd9c16782e704a2 0x59c051892f06ca) (w 0x61c2a94377891a 0x1841da83ad0016 0x248c2058a9306fe 0x24bc65d834b1912)) (q (w 0x1b9e2468369041e 0x145c436c40b1525 0x15fc1bb86e7192e 0x145e0b3848d0146) (w 0x102c373c9c114f5 0x59c05183591246 0xdde28b8377091a 0x13dc28bc40b0a5d))) (q (q (w 0x2a4c1da8aa294f7 0x2a1e0d185310a5e 0x65c081804109a5 0x40e29684bb08ba) (w 0x105c08184f114c9 0x29ec1a581a3150e 0xd941b48c87041e 0xed454941039312)) (q (w 0x85c20585310b6a 0xb9c680825106ce 0x24bc2bf83770206 0x28e24681670146) (w 0x40e3a081410ec5 0x50439743778f4e 0x15fe5578752882f 0x16d63d781390f1d)))) (q (q (q (w 0x2626198832f1945 0x29ee198832f17bd 0x31743b9814d0735 0x24bc05187530e62) (w 0x105a543cdbf091a 0xe6c20bc57f0272 0x2a1e543839b8146 0x14bc4b584f70a35)) (q (w 0x2b452e840b0e1e 0x225c6518cf10736 0x317c68a8bdf0cea 0x2de416782e704a2) (w 0x28c022836506ce 0xe6e6df848d125e 0x107412d86e70a61 0xeb4003899e8a37))) (q (q (w 0x248c2058a9306fe 0xdfe28d85cf0676 0x146c1bf8a871139 0x11410e839b1392) (w 0x36fc246892f0146 0x61c62240a38b2e 0x2b94003800b001a 0x26fc2fe832f1752)) (q (w 0x1fd21bfc20f05da 0x2c321cdc19b03b2 0xd2c62d8007001a 0x26fc1c18c788a37) (w 0x234c308854b05da 0x14445b3851b0556 0xdfc10789bf043a 0xbb41b4839b0ada))))))) (q (q (q (q (q (q (w 0x33fa1cdc0a3091a 0x146e17685118556 0xe6c28d855d0fe9 0x2ddc24680a30ada) (w 0x123453540a3891a 0x14c43f88a928737 0x94468046e794d2 0x36fc1b2836705ce)) (q (w 0x1da21cdc48d0736 0x33ca3f8c85f093e 0x2684107854b11a6 0x14bc592890d1546) (w 0x221c1be89230816 0x36fc49785971392 0xe6e24680450736 0xe6a246c4f50a5d))) (q (q (w 0x32a051c0a30c2e 0xb2c13d8c870262 0x5c0d78c5b058a 0xe6e17580a30336) (w 0x32423fac85b1145 0xe6c0d288978372 0x208a1cdc0a3002e 0x44240fc81f0932)) (q (w 0x234c63240018002 0x15cc3c741118372 0x5a2b9c76b0f5e 0x320c2d84a6b8a02) (w 0x31fc5f7820d034a 0x6e412582e7045a 0x28c50f80171306 0x44400b439b8736)))) (q (q (q (w 0x4461cd835b0146 0x6946018ae91921 0x28c00b81110372 0x179417383648737) (w 0x91444b853f1976 0x36cc3d445e58482 0x253a50fca530e86 0xd9c1a58a878412)) (q (w 0x225a557c5e514c6 0xda419f82eb1972 0xe6c55785e506ce 0xe6e08880a3002e) (w 0x5c1258a631a15 0x2a1c00b492f925e 0xe6c497825106ce 0xb12088c0a30222))) (q (q (w 0x91444b81b90b9a 0x28c088801706be 0x21842b9882a8737 0x220c24c88668ae7) (w 0x15c1ff8746925f 0x2a1e2c9887b1792 0x21c4557c4db0a39 0x237c54388a510fa)) (q (w 0x1da437d878c950f 0x35542c9889f1052 0x1dac37d878e95d3 0x2ba445288611056) (w 0x22bc36d8a8702e2 0x28409b89a3025a 0x225c2e682cd014a 0x14040ef81f505d6))))) (q (q (q (q (w 0x6e430e822d18b2 0x28c30f80170736 0xcfc4b940a18222 0x1bee62c8be28737) (w 0x17962f281b906ce 0x28c30f80170142 0x322c02f40a18222 0x1ff4166405f88e2)) (q (w 0x208a238c1b9003a 0x32120e6c82f039a 0x1c5c3368929025a 0x34f445547fd8e32) (w 0x181c44088750f66 0x48c26a81cd0ffa 0x237c04e80a5010a 0x26d46188a0f059a))) (q (q (w 0x17c238818904fe 0x8241058367026e 0x7d42ac83f9059e 0x31642d685b10a02) (w 0x6e463f8c73045a 0x187430f80170496 0x17e08880a10146 0x1e1a050c5b50ed5)) (q (w 0x66c22841118272 0xcfc1208362839b 0x12bc0ea88e28417 0x1402228cbf11706) (w 0x270c44b84af85d6 0x36418145b5834a 0x1e42471c3250ffb 0x11b24b9c76d0272)))) (q (q (q (w 0x10f4526446d9762 0x174a21ec03d000a 0x9fc247854d1212 0x25f42208c010f6e) (w 0x31409a803d087a 0xd7c62c83b2887b 0x187c28082cd0bca 0x12bc44b85b50b9a)) (q (w 0xd7e02f89c30372 0x220a257c1390edd 0x24fa2a6c7ff008a 0xe4c53045b585ce) (w 0x59c00b45cd877a 0x30122e9c16b02cf 0x17960d283930816 0x17923dbc4e31941))) (q (q (w 0x174e2e9816702e6 0x32ea3ffc35f00be 0x173426449098676 0x24da49fc667131a) (w 0x3402236c46d034a 0x24de6c48649139e 0xc42d882190dfd 0x96c327841d06d2)) (q (w 0x59c2f2803196f2 0x1ffc2368d89126e 0x26820b3c35f00be 0xe4c2058b91094e) (w 0x345465d8b731246 0x1140b385cf0b6a 0x17c1af87ff1b12 0x13cc1be838682cf)))))) (q (q (q (q (q (w 0x59c00b446d89e2 0x2084520877c82cf 0x2ac421089a689e3 0x27344fd86950da6) (w 0x15343c3887b10d2 0x3140b581631046 0x23da279c017008a 0x27ec2f2c6950cd6)) (q (w 0x1ea43c3887b10d2 0x5c02288230a9a 0x1492327c4f3026e 0xc9461584e30b9a) (w 0x1ed43d687a703ce 0x24fa0f3c79f0ee6 0x15ac3be84f101b6 0x1a0a278c8311042))) (q (q (w 0xa6c13685830d5e 0x18bc31681e107b6 0xc1408a8113012a 0x1da419288e309c6) (w 0x2562cb889f0f1a 0x21dc43789d30f09 0x1a4c3908cfb012a 0x13c467e86670cc2)) (q (w 0xac432781e7012b 0x4dc00b85b70b36 0x5c44e4411389e6 0x44e00b80450226) (w 0x173c4be8cbb0c7d 0xb9c21e80eb007a 0xabc06283af026a 0x232450f88f683c3)))) (q (q (q (w 0x21a44fd86950cd6 0x15343d4878710f6 0x9b600b80451046 0xc40f384170129) (w 0x16dc2cd82b104da 0x18740898017055e 0x173c2da8d008063 0x5c08981e10062)) (q (w 0x59c30f82af0c3a 0x732018c35f00be 0x110455e409585d6 0x312c23881890227) (w 0x92c0dc822d18b2 0xc602f835f0062 0x15fc3b9814d0e61 0x126443e405f882e))) (q (q (w 0x20ba0b3c8a310c2 0x33ec3d341e1903e 0x25444b41e79856 0x270c30b861b034a) (w 0x185c2e940958062 0xc404a80170146 0x34544a68ba484db 0x28c1368a951336)) (q (w 0x185c6c48017008a 0xc4025855f0a82 0xfcc57c4045812a 0x6e46338bef0aae) (w 0x6942a080450496 0x25430b804b1b12 0x9ec66d40458062 0x2d446a88f6812b))))) (q (q (q (q (w 0x2d6056876a8147 0x9b66dc86350f41 0x1d6a14dc15b0e75 0x2b0a173c81b02ba) (w 0x23c5d7435f82c2 0x137436343af859a 0xa6e14d875c87b7 0x167a20bcd9f0f41)) (q (w 0x1b9436f86a5117e 0x16842ce8b36887b 0xbea21ec43d0a42 0x11c66c08193032e) (w 0x105c0ab814b0ee5 0xb861708a1482af 0x18e2068c0d10ed9 0xa1e14382a1053e))) (q (q (w 0x105e12381af0459 0xfda278c08f1601 0x5ec01d44f3941e 0x57c0ae872c8a9b) (w 0x15fe1e184d28ad7 0x28ea2cfc40d02e9 0x16aa21bca3d086e 0x1ee22d0c5410a86)) (q (w 0x6345c145b59a86 0x17361c98a4515ae 0x31222e9c4351651 0x2ac3b9464f8bc6) (w 0x1bfe4ed862a8d5f 0x34c23dcc3c31495 0x29455847ff8a26 0x252c1ef87dc9193)))) (q (q (q (w 0x24fe0a9872c926f 0x25f60a781590e5d 0x324249fc93f0ea1 0x2ce24d3c1870326) (w 0x74462149cf893e 0x340c2ae855113a7 0xda4133836693b7 0x285616d876a84cf)) (q (w 0x24fa51dcd3f10dd 0x281c401493f92fa 0x28f62c9883e92fb 0x37643b44a4d907a) (w 0x2a5663985b0950f 0x1cbe0a3813d0e5d 0x1b3c55ec0e9098d 0x164c4434ac39172))) (q (q (w 0x1d9468c87a895af 0x164c43d4ae99b96 0x2c062cb801695f3 0x1daa0f2c33b03c9) (w 0x5143b14b0d828a 0x4e43d04b158f4e 0x1d42596c77f0eba 0x5743b44b378286)) (q (w 0xb6c56d4b77907a 0x348c05588b29727 0x2ebe2f58b0a9753 0x15ac3b281590e85) (w 0x2f2612b8a6c8ad7 0x1c8a03ec64d00f9 0x373c39b472387ca 0x298c68a4bdd934a))))))))) (q (q (q (q (q (q (q (q (w 0x1cb60a1872c97c7 0x178443e4be9828e 0x300620c85308bc3 0x7761f283ed03b9) (w 0x2cda1f2c1711aad 0x91453643ed827a 0x2dde5bb887a966f 0x20e43c3813d0f51)) (q (w 0x34843d4415782ae 0x4a2136c26d1072 0x15ac14d4c0592c6 0x15ac14d8838981f) (w 0x30060b98c008537 0x30c609b868515d1 0x2532624cc2b0605 0x23c441f4c558956))) (q (q (w 0x316e22a835691e3 0x1dca47dc8fb1051 0x2cb41f68753029e 0x2cb606d8c6887db) (w 0x2d2204fc199013d 0x6245aa4c5d8b42 0x208a62fc0f701e6 0x6c46b542e785ce)) (q (w 0xe640dd855698c7 0x319e0f8818898cb 0x1d6a63ac0ab0ed5 0x5a42984c79828a) (w 0x54c39841698832 0x10740a9c72f0ee6 0x1bf220cc1370a62 0x62237ec7b71422)))) (q (q (q (w 0x6de16681b7017e 0xb34167826313cd 0x2b8a397c1b91606 0x2b43b647b784f6) (w 0x2bdc3ff879c93cf 0x284612580168fff 0x1cea571c1410969 0x37c2924af78282)) (q (w 0x259e4b3847c8a4b 0x320617982f117dd 0x31de09488b918ed 0xbd2642c3950b99) (w 0x274c6014c8b854e 0x24ac29049d38aba 0x10462088da0992b 0x325e47b88b11771))) (q (q (w 0x8dc1a982cf14d5 0x30d41f9852a846f 0x3646b28b449933 0x32764868530968b) (w 0x2e624ddc0bf1375 0x12943b64b99818e 0x8640914ca1914e 0xba46278cfe8433)) (q (w 0xc00480ca989f 0x116403b86a89967 0x11662c389f880ef 0x2a5a354c5ed1615) (w 0x275a4fccb2b0426 0x16543fd4c95992a 0x1543a54cb98492 0x1db2668c76d02b6))))) (q (q (q (q (w 0x334666887b1028a 0x30062968c011221 0x107466dc90d0a5d 0x4641b34ce184b6) (w 0x14bc1db8cb900e6 0x292c67088a11526 0x2ccc09b8c0114a2 0x10344478cd110fe)) (q (w 0x5a039ccd110fe 0x1ec42ca811980ca 0x1db4039874b0282 0xedc28b88a0876f) (w 0x145e09b8cd110fe 0x1b62600c2571219 0x2f7c329806100b6 0x173c28b85231802))) (q (q (w 0x21fc09b83b71142 0x1d2c0a087b119a2 0x14b2039c76d00e6 0x223c03983b7978a) (w 0x1ce668887f026e 0x25cc28bc0550f61 0x1cc3c8814d0e96 0x2ae430340738eda)) (q (w 0x145a4b9c6a1117e 0x1db40ac874b0286 0x1c2039c0731082 0x5a038c50b068a) (w 0x5a4488451780a6 0x24cc48b41698a5a 0x70c1934ab98cd2 0x32e626d84c4978b)))) (q (q (q (w 0x62a668c6d7106d 0x1d72670c06300ba 0x25b452e4ce98282 0x155a66accd50bae) (w 0x102c4fc4cfd8372 0x342e4b3812e9a03 0x1bb2688c26914ad 0x109c2654d198d92)) (q (w 0x145628a87b29a43 0x132a698c247002d 0x1940ba46cf8d9e 0x2f1e5e387e09a6f) (w 0x127624e891909dd 0x200a277c7ff0259 0xc1248cc75d015e 0x25f20fec20303fa))) (q (q (w 0x9a415d420388aa 0x34fe48d801692fb 0x16226a1c9311ae9 0x16262c38bcf0bda) (w 0x357e07486cf11ed 0x1c2c280830fa5 0x2cac65d800d0016 0x15142f78a0f13f2)) (q (w 0x1e58586a9185a 0x2082005c427098d 0x35b2354cddb18ee 0x26e45d445458a8a) (w 0x1f4e41c880b0eca 0x345c4dcc56b1071 0x2ac0a1895e98ef 0x2ea60a18ba89acb)))))) (q (q (q (q (q (w 0x28ba5acc49f16b1 0x1aec0c04a2f85b6 0xdc1e783c18782 0xc0c55e84cb03f2) (w 0x1c1432686d3060e 0xde07485c10e0e 0xd9a0fcc14314f1 0xccc59f46bb82e2)) (q (w 0x35b620785b09ad7 0xc26b9c14d0ec1 0x2a412d836905da 0xc609b80e1012e) (w 0x10746b88c010a61 0x54409c88590f4a 0xccc33a87830ec2 0x96c5198b7914c6))) (q (q (w 0x35c2018c031026e 0x21643d2841d193a 0x20d409b815d0286 0x2a4a054c7610062) (w 0x355c59980711742 0x4dc42e841d0a62 0x20d469c80a9157e 0xc441a86c10062)) (q (w 0x2e7402689248063 0x1e94022805105da 0x4dc04b80a71ab2 0x298c12486a680e3) (w 0xc609b803110c2 0x1e0c09c80550f49 0x9543b083670666 0x1c451980310cea)))) (q (q (q (w 0x1543254031826e 0x347a018c031106a 0x15b4022407181de 0x5043d28071012e) (w 0x1e0c09b8159106a 0xc439f8761029a 0x353c1758c86814f 0x1e940388097014e)) (q (w 0x5340a088350f06 0x1cfc09b876102b2 0x16c49240718062 0x1d840a687831912) (w 0x4dc03880310e7e 0x29c4f587a4814f 0x1e0a053c0310e7e 0x2fcc09a40a99ae6))) (q (q (w 0x5043c187a501de 0xbc43b08207029a 0x25c018873f10ba 0xd9c1b281d7014e) (w 0x29c4f640ef826e 0x33a077c0ef026e 0x34cc3d281350ca6 0x35cc3b087830282)) (q (w 0xc439f813701de 0x1c6053809700e2 0x25c03883330151 0xf2c018873f014e) (w 0x2e5a018c0310e7e 0xa8c5b640718672 0x2a61788d9c814f 0x33e19783310ce9))))) (q (q (q (q (w 0x3be3078c8b0c29 0x9560d88ddd0771 0x1e92142c08f0509 0xc406b80fd0256) (w 0x16cc1f985528797 0x25342af8cde8c1f 0x194e0e5866e8c97 0x351a337c61b012d)) (q (w 0x359418a87a50202 0x2fec41a822f044a 0x67c05382f1053a 0xfcc54b46a7834e) (w 0x21942ae854f1a96 0x1b0435387608d83 0x15442a780270c22 0x1b02013c8650aba))) (q (q (w 0xab45fd4611854e 0x18446c685f9033e 0x19bc4038097004e 0x2184432855d0aa2) (w 0x34cc18a40279aaa 0xad43c1831704c6 0x1a943478a9106a6 0x20d44ba86030e32)) (q (w 0x17f44038031012e 0xc541e58b548bf3 0x8b40d382b504c6 0x180c38c866d0d1e) (w 0x17e40678983059e 0x69c00f8867100e 0x35544308097045a 0x156456685b2819f)))) (q (q (q (w 0x355443083b9019e 0x300c1318940819f 0x180c6998559062a 0x1c44ab88bf00c6) (w 0xd5c3c1869d0d42 0x1cfc41a897515f6 0x8bc12682470496 0xc43108857019e)) (q (w 0x25c6aa8861100e 0x300a038c8670bfa 0x1a8445f86030ab2 0x89441a897506ae) (w 0xc404b822f0496 0x33e2fe8d5510c2 0x20d44ba88c31521 0x2cb21e5c5fd0062))) (q (q (w 0x180c3b087190cda 0x201c1e58983059e 0x7ba1e5cd5510c2 0xb3c42c88df09b6) (w 0xc4531898302e2 0x19b427745f98bfa 0x17e44ba86030e32 0x1943d283cb0f06)) (q (w 0xc4310830d10ae 0x2fec2ac88670bfa 0x3554430809f0cea 0x1c4067809703da) (w 0x19bc43180271952 0x15644624027834a 0x1c62d885ab045e 0x36da013c0271271))))))) (q (q (q (q (q (q (w 0xf2e58b80cf93aa 0x9e04b861f004d 0x25e317856f0991 0x17e619c833717dd) (w 0x2f2c67585ff0b7d 0x259436a868f0172 0x184621386d10e06 0x1aca337c3df07ed)) (q (w 0x2a82249c493092e 0x81a353c69d0e1e 0x81e1b3836503ae 0x1482359ca4b1455) (w 0xff43e546c18936 0x6c01746d187f6 0xeec2aa81d300da 0x158c1c785310c2a))) (q (q (w 0x3dc371401b8966 0x83c6ca402f81e6 0x1b6151822d17fa 0x9ec1ddc0630dc5) (w 0x1b8a259c97700ba 0x12cc05d80c100b2 0x75e0eb8c5880b3 0xe24430849f0969)) (q (w 0x75c5fe8555036e 0x20fc02c87af0286 0xb046ca82eb03b6 0x228c3b584b3057e) (w 0xb0430f8ca480b3 0x16602c819b0966 0x16417482ef1b29 0x75e459835280b3)))) (q (q (q (w 0x4cc017803d1959 0x1884036801d062a 0x7b425982bf0582 0x174371405980b2) (w 0x7402c8cd700db 0xc2c66e41338966 0x1daa099c0590266 0x2bb416242bf8286)) (q (w 0x7c402c822b003a 0x1b8a02cc1330966 0x1992099c0bf018e 0x138c3c642c1884e) (w 0x363c3d342eb913e 0x206a259c6ed08f6 0xc82332c82f05ae 0x1b5640a87b100e6))) (q (q (w 0x1c0e43880e91055 0xd8a3b0cdb91071 0xdfc1b4480785f2 0x238a1bfc2ed0ada) (w 0x9a468288599286 0xee612383b890bb 0x22ce23d896119d5 0x18641e448c3815e)) (q (w 0x231616a876c8793 0x26da471c5931135 0x1b52492c2d50156 0xa74103493980ca) (w 0x50c214420786ca 0x259c190494185aa 0x22b448649758172 0x27ae121870c921b))))) (q (q (q (q (w 0x105e1388417045a 0x21f2519ccd11069 0x16c3db45c78b8e 0x2a8666786129527) (w 0x20e255fcc370f51 0x312c0654afb979a 0x1edc549800304fa 0x32f213ec27b0586)) (q (w 0x9f4138870d05de 0xb0e1258c7e84e3 0x20c43ca8da50f69 0x109c26d8ac28e1b) (w 0x2a4e24c8bd08f6f 0x2bbe0d08aef13f1 0x33fa5b6c16f1549 0x12da5bcc2e90bd6))) (q (q (w 0x2a5c23389c114ca 0x119e63f8cff1b1a 0x126c25bc0af08f5 0x15b419a837e94cb) (w 0x114176850086ff 0x216642c8aaa972f 0x333a5cecb971385 0x26f467f4ba182d6)) (q (w 0xbb462282cb010e 0x33fa4decb9d008a 0x267a5e5c2ed0542 0x283c09880cb0902) (w 0x19a065c2ed137e 0x17c406580090176 0xb1c0118dbb19fe 0x32e176825b1796)))) (q (q (q (w 0xbb406585111755 0x8c5da8cc08197 0x2ed45724481858e 0x26fc2fe8bab0902) (w 0x94465f448185da 0x94617689bf0902 0x944065851b0ad9 0x32e5ce89bd008a)) (q (w 0x32c12b8c430089 0x28b44a640cb973a 0x16844a4848d0a5e 0x2c5c02242518816) (w 0x32e5cb8b9d0196 0x311412bc27d0595 0x187c06542cb85da 0x2f6c5d082748903))) (q (q (w 0x18dc6dd8cff0eae 0x33041978983034a 0x6cc16384810f92 0x2c5c1658c4104e2) (w 0x32c17689bf06fe 0x102c2d040cb973a 0x11606580448367 0xb12065c4990a39)) (q (w 0xb543b4425784ae 0x9d62a18ac684e3 0x1cea165c04f133d 0x54c3bf87a10276) (w 0x6e203801a85db 0x274a1afc0eb06bd 0x50c492437f8c36 0x123663f890c8903)))))) (q (q (q (q (q (w 0x15ca288c5a11545 0x13d4236451b8142 0x15b609e8b4488db 0xb2a2b9c5390ca5) (w 0x5840b442cb8006 0x5a623984b282c3 0x12ce11a88b70255 0x7ba2d0c55d17f5)) (q (w 0x285c3ce45f18932 0x194e49580ca8c6f 0x12123e4c63f1709 0x5c429644858b92) (w 0x22de09d87848b93 0x1d8a2d0cbb50b41 0x147c24d8dc509b6 0x652486c4730a42))) (q (q (w 0x1d92063c0c7017e 0x131a088cc390222 0x8c24547778eee 0x1e82011c3990aae) (w 0x1e9c3cf87b5125a 0x122e31b87b28733 0x228a332c6651001 0x2496409883f05ae)) (q (w 0x2ee2496c16d15d1 0xc7c5d4494985ae 0x1ebc11f8730937b 0x20c21ccc3990f42) (w 0x26b64d6877d0656 0x236a4dfc24713d5 0x1aac37548db863e 0x29841c48d0a8dd7)))) (q (q (q (w 0xaec4b0847c93a7 0x285e131897693d7 0x140a551ccc71151 0x9a281c465115a) (w 0x2812070c0e1008a 0xb8c3d94a05848e 0xe8c1004ac78ea6 0xe8e0208a468403)) (q (w 0x291e599840d18e1 0x30ac2bac3250ae9 0x14ac56a84d50ee6 0x1442572c79f0f56) (w 0x2a42599c5ab0c62 0x2d163d0877307da 0x2bbc2818c2f17e9 0x1eac4d18b790aba))) (q (q (w 0x15742818bb6972f 0x25345cb89a3173b 0xb8c5a24b978f56 0x1ca435287a10ea6) (w 0x1143d0832b0d2e 0x2e863d987b50ee6 0x2e5c3d98cd90f41 0x14943cf4bab808a)) (q (w 0x18bc2b785710c3e 0x2eac5a2869f0e42 0x2e5c5d087b10f5a 0x135402287a10656) (w 0x25343da8a5b0f4e 0x14963d589110ee6 0x1a44366872115c9 0x1a7c30f849115cb))))) (q (q (q (q (w 0x54c1a88b390d3a 0xfac3918057045e 0x5c2058a5b0f4e 0x1dcc19589a30b2e) (w 0x1eac488894d0f6a 0x1a74572869e87d7 0x119420c8a910c3e 0x1ecc24583eb070e)) (q (w 0x1dcc3d3840b1692 0x268c4a687b51222 0x296c29287ad069a 0x152c3f043eb8f56) (w 0x92c3918a950833 0x102c2888597002e 0x1eac4a68a5b0c3e 0x268c1f587a10f5a))) (q (q (w 0x25544a5844287d7 0x1ee52d845f00f6 0x30f237ec2690df9 0x2ca43d28a91884e) (w 0x27d4302849100f6 0x296c3d385250f3a 0x1ec434b8725117e 0xfac5ce87b309aa)) (q (w 0x1eac4a687b51346 0x1ecc506879c80f7 0x2836125879a8d2f 0x15f44f24ae586ce) (w 0x27962d985b10ab2 0x27925a2c4270f31 0x1e845728527141a 0x1a5c03d83170656)))) (q (q (q (w 0x268c5ce87b313ea 0x135429283eb0f62 0x24443b9894d0f6a 0x284c44e407b8f56) (w 0x1c21f5c83d1022 0x30ac3be452585ae 0x149e67d882101b6 0x1a5e3a3813b0f19)) (q (w 0x1a9a506cb4d0251 0x28dc50e4a13893e 0x24cc333869319d6 0xd0c4f64a378cd2) (w 0x364c4044ae5808a 0x21d446c87629693 0x1dea42bc857106e 0x1e3a46cca410642))) (q (q (w 0x1eca09ec7af027a 0x1aac32a4b4d996a 0xa3c0168099035a 0x196c06980d508a6) (w 0x4b45ab866900fe 0x196c06a402d893e 0x4b401686690026 0xb6c24f80ab0852)) (q (w 0xb5c2bc83d28027 0x6443858699065a 0xa4c0f181c50c8e 0x31241838ceb0576) (w 0x19a434987011266 0x1dd43c486a90cce 0x186429387850c4a 0x1e44134878d0ee6)))))))) (q (q (q (q (q (q (q (w 0x1732016c77d0c2e 0x6461ca894b0082 0x1472147c0cd0121 0xd541a9851f0402) (w 0x22bc330869d0db6 0x3052100c31d0cce 0xa3423c429385e2 0x23e2146c96b12ae)) (q (w 0x2a5a196c1370a5e 0x25da1cacc2907ce 0x36aa1e9c27f010a 0x85c68a4453855e) (w 0x295c3d442178546 0xe9c03b46999016 0x1c2e113801680ef 0x5a3bac911149d))) (q (q (w 0x744681478980c6 0x1eba527cbc31852 0x2d5e41f8749028e 0x2e5e5f48ce90e75) (w 0x184621386111579 0x2af602285931079 0x35ea265c0e90995 0x1143e18789008a)) (q (w 0x187c0d2863e9743 0x1d34058874e9757 0x1de429640b18e82 0x50c3d94bb79a56) (w 0x7e43b54bcb8ede 0x19da5e6c7af0e06 0x18c4e146778aba 0x22c445c46778cee)))) (q (q (q (w 0x66c5244bd19772 0x15440ed8c909493 0x25ac35285dc97d3 0x164c3c645dd8d96) (w 0x30061258a9497fb 0x20f2495c92b1771 0x2dca60ac747047e 0x24041c383ab090a)) (q (w 0x12a456e8b0b1326 0xe562ae8c7f072a 0xeae65f8cbb1785 0x2e0a242c2ad1705) (w 0x2ac3b749938856 0x283c45685d296e7 0x2b4c30a45d3926e 0x2f455845698ad2))) (q (q (w 0x18402d818d0882 0xd761ae8cb08c2b 0x1d5a569c16314dd 0x187c0d28c2b87e6) (w 0x16cc5fd8beb13aa 0x27d40854c2f808a 0x18943d689990f62 0xc4c5aa410b8c3e)) (q (w 0x129451c499981e6 0x30de03186f29473 0x30dc51c80630ea9 0x30f60d38b82986f) (w 0x33542eb802712b2 0x1d94440887f0156 0x2912620c1a51016 0x17c40f780270922))))) (q (q (q (q (w 0x136c51c876d0bae 0x31161158b82948b 0x311401388df0d8d 0x1dbc40b88a70156) (w 0x310426d8c37148a 0x28e43a94a45834a 0x7c452287a90f66 0x356c30f8999062a)) (q (w 0x260c16781db05f2 0x156402281770666 0x1943128137185e 0x5de3128c2f0aba) (w 0x298c32481db17dd 0x5da324cc7f06d2 0x1894617864900ae 0x2666501875a82ef))) (q (q (w 0x113e3d98065089d 0x291a522c0650f65 0xd0c35d4a4782de 0x30be2c988a08d77) (w 0x2ac63482db12dd 0x30de1998dce92df 0xe840d686eb03d5 0x299415c8a390356)) (q (w 0x126405782db150a 0x25ac372868f0cbe 0x6ae26d80cb0db6 0x57417184a51929) (w 0xe8666d8922835b 0x218a32fcacf0ff5 0x19432f46eb885a 0x2a1602e865e8ff7)))) (q (q (q (w 0x136c59080d1114d 0x29ec45488731082 0xc5430d8621062e 0x1b6457683b9010a) (w 0x197c2c980631142 0x91c30740d19136 0x5da307c5610362 0x374c06541778496)) (q (w 0x2f0c1128bfa959f 0x218c56788a70aba 0x18844398c4509b6 0x164c450861b1152) (w 0x7b444d81a5014a 0x1cc3fd87b101a2 0x18ba068ca850cbe 0x16c42fc857d1546))) (q (q (w 0x247c333822f0e42 0x210403287b1025a 0x9544508a7b0816 0x188418b88a90b26) (w 0x197c44783150c36 0x34443f80a500e6 0x214576889b034a 0x28aa542ca850db2)) (q (w 0x16c42c887131662 0x102c11582271786 0x164c62288a106fa 0x226c0d280d110fe) (w 0x186c32f8a8503da 0xb6c15c40d1803a 0x164c30788a0950b 0x7b40d2889b17be)))))) (q (q (q (q (q (w 0x90c5ef4aa38cbe 0x226c2c988a10c1e 0x2282567c65f034a 0x31061258b3191c6) (w 0x197c11783551082 0x22a43c88325026e 0x160c33f86f69893 0xcc02185710302)) (q (w 0x60608a862f03f6 0x124416d80ab0051 0x28ac0f488a70eda 0x13a443f889b1aa6) (w 0x22840c084d509d6 0x1f6c02b874b11c6 0x198410e888d10a2 0x3124334865b0e42))) (q (q (w 0x1a4c18288af0d3a 0x369419280d90cce 0x1e4402288150cbe 0xa63d881371152) (w 0x337c16b855d114d 0x8fc03a88a10a66 0x1743a581790db2 0x7dc14581c900ae)) (q (w 0xa4420835506a6 0x77c624822d003e 0x22bc349869d060a 0x3646d28a7f0cce) (w 0x4dc32f888d0f62 0x22a44168791064a 0x10c1e0401f8ff6 0xc1426481fb0066)))) (q (q (q (w 0x1984349898d022a 0xce24f84b68053 0x2f7c1ae8c57003d 0x10e1ad865f111e) (w 0x21fc4f984a50fd9 0xd9c453876d02e2 0x1144c188151902 0xc7c19288410f22)) (q (w 0x22fc36d8305062e 0x199c33488af0d26 0x1ec208ac65f111e 0x5e632f80650256) (w 0x30120c0cc410cbd 0xbe40558c29023e 0x66410582cf0eda 0x5e43d88115033e))) (q (q (w 0x205432f82fd00ca 0x238c4508181008a 0x1a543358178822b 0x1e44192811f860a) (w 0xc7c08f4115822a 0x328208ac1151082 0x21fc2908491000e 0x10620e4c3f90816)) (q (w 0x16cc54a86190b0a 0x22bc36d81c90b62 0x18e20e4c65f02f2 0x1024507850f0be6) (w 0x90c5ef888f0b4e 0x20520f4c65f048e 0xa8466e88a70a4a 0x18e42ea82a70bde))))) (q (q (q (q (w 0x288428741f78cbe 0x92c420888f03ee 0x197c123824317be 0x1a74457817883f7) (w 0x246c40a88c506ae 0x7a40fd85a5034a 0x8bc1258841135e 0x197c08f83170392)) (q (w 0x45608a88a905fa 0x25da08fc51918a5 0x15746a44179853a 0xa2e0dc8bbe83f7) (w 0x1482182c9390cbd 0x1cc1adc3f91ba6 0xf063fd87b1015a 0x33f42a98a2f1029))) (q (q (w 0x12d43348389117e 0x2a5c453822b025a 0x1cc62980ad0782 0x6943fd87b10a32) (w 0x1db444d85931142 0x311443143c18cbe 0xf0632f81a50782 0x229c1b18b170b41)) (q (w 0xb3c16a82db1082 0x243c33489330572 0x10263fd87b10156 0x1db220ccc2b152d) (w 0x6e40d388150812 0x164c450865f045a 0x1baa1e0c3c11136 0x2e0a204c491023e)))) (q (q (q (w 0x2ffc23d44b78452 0x8a4096866912ca 0x218c4f3840900e6 0x197c0d280d1096e) (w 0x10263fd87b10782 0x13540fb85a50aa5 0x11ec28e81e90712 0x26bc4b286db1152)) (q (w 0x19a44578317063e 0x279c114812d123e 0x1fec3d88073023e 0x210456781a5045e) (w 0x226c2c988a10496 0x102441683c10cbe 0x7a667e8484823f 0x69408f84b710c5))) (q (q (w 0x218a08fc65f0782 0xe4c0d2865f03d2 0x76455d41e990c6 0xf062568c3283ef) (w 0x21fc0f4864b1455 0x1026598888f023e 0x10245258529132d 0x223c598864b174a)) (q (w 0x7a4431811f10fe 0x292c29484008813 0x47c43f81e9111e 0x223c5d28a2b10c6) (w 0x1006431811f10fe 0x117c24480d10c45 0x1c8c2468391070e 0x21fc447840108da))))))) (q (q (q (q (q (w 0x10240f48863023e 0x305c17c41e99662 0xd9c531836904ce 0x11417c4267808a) (w 0xcf400f8a628723 0x123449889108803 0x1a7445783048813 0x1db440a81e91a46)) (q (w 0x26d461744b7863e 0x6e41168c5903ea 0x197c08f887f096e 0x72225bc2fd1136) (w 0x22a417e807301d2 0x72647188a1096e 0x22a40e4861910e5 0xa6432141c9896e))) (q (q (w 0x8f411d88bf0d3a 0x26dc3a58669115e 0xb5c02b8305151e 0x1d414588150172) (w 0x18c02e85590db2 0x1cc44687db19be 0x229c0e4882d01a2 0x21fc32f81e91aa6)) (q (w 0x34644d8c2f023e 0x34606887fb0f61 0xd740b884010085 0x197c447836906c6) (w 0x1b52021c11f10fe 0xb3c48b868d0cd6 0x197c0d381b10086 0x20540f487fb0f62)))) (q (q (q (w 0x7260688841008a 0xd9c0fa82af14f5 0x1aec0b8839b185e 0x21fc06888411136) (w 0x72462c822d023e 0x19ec0bf423d8cbe 0x9bc00c802b0d06 0x1fc23d80d50e96)) (q (w 0x298c5ac849f02e6 0xbf4453876d0512 0x223c0fa8c8117be 0x47c43f8073043a) (w 0x259432d8c59045a 0x1ec405c82b7122e 0x1b543348933102a 0x1fec0f480450392))) (q (q (w 0x197c06888410086 0x15444a68c988057 0x36408a8b950aae 0x7b41b3882d003e) (w 0x223c021802b0412 0x34442081a500e6 0x1fec3d8811f10fe 0x197c0e4822d03be)) (q (w 0x7d200fc23d0f22 0x8b40cd81991546 0xae32f81c918b2 0xac02182cf003d) (w 0x60400fc0d11082 0x1db416a89b68057 0xac420822f00e6 0x1ec40f4801f13ce))))) (w 0x438ff6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,139104932995288),(5,12765664863547799822362),(6,1026919682631073939),(7,657604719695413264),(9,2454386985069150361605458140274705),(10,1324083581899038743),(11,1425454),(13,16711950537),(15,16241786994),(16,13960298631),(17,1017932277471658119),(18,963879732268687506),(19,14362787926),(20,567608602161276513951392656056229189337105),(21,16241926258),(22,626453880758888218428386279446),(23,8855279414832968810608),(24,14362001441),(25,12618117929805699014681),(26,19109802615014329022975860717146882080),(27,2332739577330310856679650824142879),(29,544755279439118145865691332752),(33,16241279031),(34,1581239),(35,1103514964244234455),(37,139104396050625),(44,1080966727188471920),(47,86871888756769),(52,131956428505135),(53,1085495068377850032),(54,1080960127635341424),(56,596758433233301089616807788576),(57,16241279009),(59,136128400686889749762659555718424179056646),(61,1013431425616298014),(62,71946777714159531832689697108019986472),(64,8117414157133615882380),(65,16711958729),(70,14429675667),(74,968376736571383955),(75,940939006552453628518105317402),(79,138554639777961),(80,1080950782457413665),(81,309519165554827392302450991121),(83,136904768463029),(84,1121529913448865973),(88,7505115550092362133623752429551632),(90,1080925489058799639),(99,968374536809668746),(101,12987052816778924843040),(102,117659959279767),(103,9335169526508725649581),(110,136905372827849),(112,14362820694),(119,9187523502581048852648),(124,8117553796212875042955),(125,707150362641645626),(129,981863889644036127),(133,8458378879505343916514096951517214),(136,1008893188418838559),(137,133605092679827),(140,1302574),(143,16241279073),(153,8855405529915917942896),(158,8855148809891133005857),(169,711654512695713825),(170,132506721845393),(171,1008911880251736097),(176,8412728726285641293969),(179,9150666047630171045977),(180,846816880043695580120248672326),(182,106114483200145),(187,72846045642423973819949147),(188,833266548525621398),(193,247607957310063223079140941863),(194,503638508511097502809284319162434658304034),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(200,14497276112),(201,92918531571846),(202,95117554827398),(203,99515601338502),(210,1982691),(212,2398346971400487747601),(213,170161290305775542067145802478552782938129),(214,36573585072016539659739153),(217,16175112417),(219,64986515114354248252702858),(222,1085495066498539680),(223,819750800968704134),(230,8929061902373466005673),(235,19647258430245742634549270),(238,8597178146578054250641),(240,9150593984536695742522),(242,1121502422235349149),(243,981871590654828571),(244,16241279062),(245,1621357445551554600),(247,36574286124867380446691360),(249,95669055742090),(250,102266125508746),(251,13289005225),(252,10551929459065653248025),(253,1135044011469701291),(254,1414190210337841178),(256,390660774542806199975480254115423709274138),(257,136352328237113),(258,9298276025712023183453),(259,8412584595705744941216),(261,869295894897729693),(266,544755278406032920444406988938),(267,8744765601171123798112),(268,71636972226331059042861204),(269,71335035919336430667890827),(273,86742604520875811462660118),(283,11806740428032691372064),(284,1080969473349263407),(295,869295894763380881),(296,139104395993248),(298,124256559382697),(299,102816686727334),(300,16174620817),(303,8043483056850581823504),(307,76171477090073694795202716),(309,1666430276136091730),(310,123158188507169),(311,11289920815357093109778),(312,58278478815287),(314,130304208887976),(316,14564114486),(318,102816619585687),(320,62476231120297846563851675032787419202),(321,1089973376620331187),(322,1089987120515678387),(323,76473487377727441545355410),(325,842273747377504403),(326,1022573837773095336522956595222),(327,529901812135089096124200550547),(329,1121502422638174368),(330,4612122915974116999197),(331,114859759342597481028821024),(333,123158188392481),(342,12215263399),(343,138554639917225),(345,136905573720233),(350,1116998273120755879),(351,1080925487582421023),(352,86744892187379471762055193),(353,132506520658095),(357,936857585822449803),(368,11806461178465904492561),(371,1008911882129981473),(373,1134992875118633051),(374,864778000343892001),(400,1288077325875019807),(403,123617277192009961460531234),(406,8117504246718416420897),(429,7711175920355106873366),(430,68915893012529460500824225),(431,824246153520504977),(437,869298093518282912),(443,981871589849776161),(444,14794739153262386675778),(446,138554640179401),(447,136905372426409),(449,123708817064096),(450,11745247262),(453,1621353595046060072),(454,1139547609419415733),(456,1116998822876577960),(458,1121529914053025968),(459,127558516859049),(460,343044507118220237439298888728319677956126),(461,869290946961080477),(464,1085491219214500000),(465,132505581199499),(469,9187564041573959565480),(471,8929174493463661822102),(473,1022435325195247754),(475,1026944424595423389),(476,132502896591017),(477,1080960127635374192),(479,12765628834200420605963),(480,8855486617803384610984),(484,139101912785034),(485,1139543209829384365),(489,1094475326510293139),(492,4612122915974116933661),(493,284755528844466903997535723542),(494,9335174022963675136160),(497,132505111175217),(498,9187505493131415527581),(501,96723216019022085041291296),(502,105563720744993),(516,72846193360510443337285789),(520,1139547611097473229),(521,1026944424327389329),(523,596756014607177867081553363110),(524,136905372745904),(532,2066283061724913590297),(533,100067236446375),(534,14497276054),(535,282280555275775397087943393298),(536,12470512453668838203410),(539,8412728725738905321619),(542,36574175444400737622622240),(546,995415378779332754),(548,10403110942),(550,576930535424586147048366473271),(551,1116994970222682142),(552,1117025764602822871),(553,9298244505467333542065),(554,136351656190009),(556,1139543210836074669),(563,1121528812729204912),(565,1135039612819472587),(566,1085492869623161051),(568,9150449852303505703046),(576,292764215570325529),(578,124259243835569),(579,120410953351373),(581,9150449851754554531870),(582,132505983983792),(585,123314123386405015691821122),(590,168796671290074395025922142542957067337753),(596,1121521666105204940),(599,1116958680500396061),(600,9187564041576979857568),(601,19647258389713345988214801),(602,3247018808625517027353),(604,87420973400111),(606,819754099772031030),(613,12765556771658043711519),(615,15570616455),(616,74961702841851407526166688),(630,2515266406971510306941989988876316),(631,10552501480548282400799),(632,116010826260627),(633,1085492868750590150),(636,1589821252104241226),(637,1026942225773822109),(638,132506990420137),(640,12349530287),(641,8892375604000712237256),(642,75264524628598619060306077),(647,1139536064882999453),(648,1135039612819579088),(649,86867257516055),(650,9335137963375833579550),(651,10671497262),(653,86447051503473952019415152),(659,8043618172539943247899),(665,282280554095039643588122443794),(666,26296350451642499535708185),(667,3579060201952221806617),(669,277331515939561726010775109666),(670,206716307021912),(674,1139547611366039761),(675,123709823385745),(678,37222846517228019213326998165016182928),(685,8265123232005697019962),(692,1121528812863619241),(693,123154966519841),(694,2398342468350616248337),(697,33853797089752859659304994),(698,63145348290970494991996903881921765402),(701,11585037204685372932122),(703,990912328639291546),(708,76473745654651475627057297),(710,138554573168812),(711,131957301805228),(712,138554371711148),(716,213862528663598),(719,8301976191055340748956),(720,1135044011469807792),(730,1117024664151597254),(734,132506990485670),(735,111829918476942290041921591),(738,1121523862846480534),(739,1080987070233444441),(740,1013430876934512797),(742,118761685336198),(743,1085473624679514269),(745,8966203112692196786391),(748,1026942225639629000),(750,849264650346164774728439889952),(752,1080987068757049377),(753,124257230577833),(754,1418683914360455199),(755,1085482419967213724),(760,36574286124867380379582496),(762,1135043461982863540),(763,1117027414004367540),(764,68915745429563624255717533),(765,3394610777814538117142),(775,132506319184041),(776,299616249518986732075724759071),(778,133605898248351),(794,86867928686625),(795,7084369466306188484638),(797,14351864145614343323654),(798,6973711533059362496566),(799,1851527),(800,14315123789751604543522),(801,2312442300355490579888528234397714),(802,8855306450176104865846),(803,15089887040847405711394),(804,72846377683817300659396768),(806,3547451),(807,1089995367121346729),(808,119861197480086),(809,11843354684208932642848),(813,3449113),(814,3514649),(815,16241770610),(817,123159664476249),(818,9150449853955188408377),(821,3514655),(822,3547423),(823,121509995192518),(824,14499591248083033849922),(825,222108865871918),(826,963869287847886934),(827,16711606407),(828,3186983),(830,1819479540909793286),(832,3186995),(834,869298093920878737),(835,2892087),(837,170976205856790),(839,3547447),(840,3383611),(841,3416379),(843,702640713820807199),(844,4543710409148386094868209466605594),(845,80273610948675),(850,3547457),(851,1020135437826175646525613670425),(852,86446239720617418101612566),(853,3187015),(854,132506989699153),(855,5829873719072537124887),(856,14942313105852063088706),(857,8892357587952868188364),(858,711649014735487006),(859,1117015867454570701),(860,1085497266528428177),(862,1022417731935420554),(863,3187027),(864,12986944724889504055321),(865,2810177),(867,284755528881373903497283764246),(868,3514711),(870,3383643),(871,1292583126337929242),(872,117269494288329120636485649),(873,3514715),(875,12618090910408166268950),(876,1089951383434608754),(880,37782916796570231252451357),(881,1080944184179867760),(883,9150598490337226391712),(886,12618090910408166268998),(888,4612122900030191558685),(889,1116972981198831736),(890,1135044011536949417),(892,80273610948714),(893,851282595967000742),(894,37783396492986988307603485),(895,37783211994006760236449824),(896,3416435),(897,8855419042361449373723),(900,238046415151126),(901,11879669806),(902,86447494099215538185011232),(905,138554371571884),(906,12765709898993713274909),(909,41875225666765077449196669880588877850),(910,11806208973589243494429),(912,3416445),(915,12482723887),(917,3383667),(918,648554082684100624),(919,453138950417373309717425946650),(921,104883207119021259148984352),(922,10603585566),(930,810742502202146832),(938,80273610948632),(939,136905372745926),(944,1008911873942495263),(954,8412728721890346262685),(955,3394610782210772688922),(956,1121521666642092241),(964,1105966),(965,8264857497636711743584),(972,4464634531228745654297),(973,11678236702),(987,2535585955985303265378411156332566),(988,8412728727938801524939),(990,819735405792378934),(992,837749804301860922),(993,864771402066083904),(995,1292599620488855608),(996,124259243835566),(997,14315123807345938333762),(999,981864992377716826),(1000,1008886590141939808),(1001,4543799551110257259723393423638559),(1003,29319808829440772280672285),(1004,36574286156395326617550880),(1006,119861197537484),(1008,119860727742662),(1009,1135006073687965820),(1010,8117409665079062012051),(1011,1139543211977171160),(1016,117655865213017),(1017,9187582063123053093072),(1018,16644964472),(1019,12987052816778589241376),(1020,114852565067372739238002739),(1022,11584825526706189361181),(1023,117659959279639),(1027,74960522106096258303525032),(1039,8265105217604838694970),(1043,1085487371393826992),(1067,113648177610738081756774490),(1068,37781108803955435071840278),(1069,16643981425),(1070,37783174879836731571675161),(1078,9150670551779554951328),(1099,9150666048727602815144),(1110,125359158403281),(1111,3383583),(1112,2629919),(1113,284752808613717738307371589654),(1114,9150593972441799458873),(1115,8043483027159472398353),(1116,10551947470165694996502),(1117,9335174027362191507637),(1118,1292568830941724704),(1119,3449209),(1120,3088705),(1121,284752808613717738307371589657),(1123,8264979067335235330075),(1124,14430126103),(1125,3247018815222586794006),(1126,869298093987979421),(1127,309521584070535900715876286496),(1128,36574286124865180886564896),(1129,103916131229862),(1130,2892063),(1131,3088695),(1132,86444911419900391755874335),(1133,37782916774043986778521632),(1134,8855148803293056737310),(1135,136354475982937),(1136,136905372655821),(1138,66527567552569),(1139,1026937276897755275),(1140,309521584070549424160954171448),(1141,136354474958935),(1142,86441553801713007995387935),(1143,708131022280062442320593084447),(1144,8855301932278463569979),(1145,981834202628743191),(1146,12987016787981636935697),(1147,1288079525166710815),(1148,1008911880251637793),(1149,16107651130),(1150,109411071344656),(1151,119860122828886),(1152,1135039612819472588),(1153,11437526296992653131814),(1154,136905372745943),(1155,11806479192865622130736),(1156,8375691108107611865245),(1157,103916131229846),(1158,106394770266938567907999776),(1159,1288082823433150489),(1160,1026944424931295389),(1161,3579078226246335963158),(1162,8154325639884241059904),(1163,11437373169657520111647),(1164,864791189852258327),(1165,127558516924591),(1166,68311392898444385069744174),(1167,2398346971950310744086),(1168,436899197002965021),(1169,132506252411040),(1170,9150666030035837517881),(1171,100066229313590),(1172,3514721),(1173,13023964301730452537376),(1174,8265010634868321919009),(1175,9298167937122211668057),(1177,3449143),(1178,10588683330128273858582),(1179,121510666363088),(1181,309521584070549411513952895005),(1182,37783211917454912755327005),(1183,85771571175457),(1184,292764215704543257),(1185,2580767),(1186,1134987379708313724),(1187,1026944424931451089),(1188,96718677800160054364004384),(1189,14430109898),(1190,1139536065151606984),(1191,100617126535338),(1192,9297978754048064987190),(1193,1008893737504391264),(1194,125359426797777),(1195,3383607),(1196,36574286156372784414244886),(1197,1117015867454546120),(1198,2629943),(1199,19647073926779507122053142),(1200,2810167),(1201,1292563883072208918),(1202,3449175),(1203,1292580927314640918),(1204,26599578080272879938953242),(1205,3383639),(1206,3088727),(1207,36572035410387666330664985),(1208,1292563332980850710),(1209,97025189417681388663668792),(1210,3210102802481504583711),(1211,100617260753046),(1212,9150593984536427307062),(1213,2892119),(1214,11437499272096353927190),(1215,29319661219450040407744537),(1216,34759975017706602023346198),(1217,1085473625686343855),(1218,1425432),(1219,18136064262251954405949466),(1220,9150454359204419666040),(1221,9335137994166656278737),(1222,3416411),(1223,27808651550416138681237526),(1224,1544785255830536218),(1225,1017931725500956840),(1226,113643491624268673533354039),(1228,56219515192568288230432806),(1229,1139543209829310624),(1230,10604126238),(1231,7674737343057508827270),(1232,68917073707744515891708064),(1233,16107421726),(1234,7121294492848293650486),(1235,9150666048725119484038),(1236,35063091961364546388115530),(1237,127556637876399),(1238,1135009371148263485),(1240,864793938631483456),(1241,116009685147786),(1242,1085491216999882918),(1243,2398328957551801262102),(1244,1008911879311720481),(1245,972895731307700371),(1246,37781330205429360616488985),(1247,8892357563211104788655),(1248,132505715417264),(1249,1966254),(1250,1425521),(1251,990912328639242394),(1252,15033172015),(1253,15033811040),(1254,1135030266030686301),(1255,4888645085047202395536500210270233),(1256,12618662935181008764995),(1257,596755108465783079420752510998),(1258,136351858475181),(1259,11806208971939372072977),(1260,7084382987553988771984),(1261,9298280541963148509358),(1262,37783211921949166198521888),(1263,309520072027714081350872203293),(1264,3039543),(1265,37783396497499936803749944),(1266,596749969571990183645884940344),(1268,188022327369750),(1269,26297162157928486757777430),(1270,9150454358654328406176),(1271,1693481561117065272),(1272,13872496542212319518776),(1273,13872496542762679066649),(1274,9298275992726473170974),(1275,3088755),(1276,136905372598445),(1277,94905289007702009469853725),(1278,1116998267818156087),(1279,1396207697397170198),(1280,837766299459616934),(1281,4464580488031405129753),(1282,1121528812326477993),(1283,136352327213111),(1284,6973711525362110013470),(1285,34759975017706602023346201),(1286,27808651527870649867649046),(1287,132506453704913),(1288,132504104607790),(1289,1020135437826175645975857856537),(1290,1080930438539059255),(1291,100617059221555),(1292,1117027414004408500),(1293,309519768837001462063827255318),(1294,11585073225236054728730),(1295,1008893188419747873),(1297,132506722107501),(1298,132506722107441),(1299,15167463463),(1300,1013416029702013078),(1301,132506252443864),(1302,14631510217),(1304,1080959577744744497),(1305,846816881224440323224990384150),(1306,1089990971155439762),(1307,710635919714376543991970873366),(1308,309521583664748077784295014425),(1309,16107913306),(1310,131954281111616),(1311,9335115471767989592245),(1312,1288079523354763293),(1313,7084252354570109820987),(1314,136351186878494),(1315,1026944424528289937),(1316,1080969475833340048),(1317,1026944424662982860),(1318,16107700288),(1319,9187564045975093166254),(1320,1121521666642092236),(1321,711654512695975969),(1322,136352328261805),(1323,26296202859679909463449626),(1324,309514329630174497402702397472),(1325,1026944424931451080),(1326,13872496542762007986201),(1327,113643639274792352479641625),(1328,132506252296390),(1329,106115020226720),(1330,12618009843414642122777),(1331,9298280542513307254996),(1332,1117016417008984224),(1333,12349530158),(1334,1121502421899878560),(1335,968361891486474387),(1336,132506721984657),(1337,963886330949066886),(1338,1292586425544015904),(1339,931007081019916751987666714680),(1340,10551929440923711389721),(1342,27808651491856696322809878),(1343,4611951758295341195293),(1344,5050894460773731803735194545209366),(1345,1013430876196315281),(1346,11437526291493953937430),(1347,1966104),(1348,1292566082363932698),(1349,123315045737123898500644930),(1350,1121520016703504534),(1351,2066283061724913590294),(1352,391225626700386098492039684126),(1353,106390084357094681826557981),(1354,8892267494516890919078),(1355,136905372598448),(1356,29319698144468883111936022),(1357,132502963167313),(1358,132505110650929),(1359,113647919311233919278841905),(1360,616567892340979451651708567686),(1362,9187505493128194007185),(1363,29319698112917294823981078),(1364,3579064711049474465818),(1365,10551803340134145040406),(1366,4612172457219889520669),(1367,12987070831177367224352),(1368,14430126230),(1369,12765709902292852490266),(1370,7674737343058112921744),(1371,29319845736440270149648410),(1372,10588822942266880737311),(1374,12281847872),(1375,9298167939323516395550),(1376,16926990841650492131721238),(1377,27808651527885493341773846),(1378,132506319249577),(1379,1116979573369020446),(1380,869295894494970001),(1381,14020088505352482938909),(1382,15571108049),(1383,133052988006514),(1384,837701420219359255),(1385,968380033428332691),(1386,8412728726288929980573),(1387,1876081),(1388,284744042757759830836367278102),(1389,68311614263863674535338006),(1390,1121529914053034197),(1391,13651153631026661310546),(1392,16107618358),(1393,3247018808625449869329),(1394,9335169500119573987485),(1395,1022417731398590602),(1396,123155906691105),(1397,132506252296327),(1398,98416425255046),(1399,1121529914053107885),(1400,123709823778905),(1401,1094475876803010707),(1402,10551929453568162258970),(1403,7084198277837396107289),(1404,15033311328),(1405,8265006121920630620221),(1406,2515308503280075497729613917339700),(1407,299616249518986732073845473305),(1408,1425515),(1409,101167352111254),(1410,16912449583),(1411,136904365760681),(1412,15168036999),(1413,136905574195416),(1414,1080925489729904671),(1415,12765561280205473407007),(1416,9298280541963282972876),(1417,74961665925842512922607814),(1418,981871586695659553),(1419,139104932995265),(1420,8080619775119255486618),(1421,11437373169657520209951),(1422,100067235995702),(1423,1697892797673570336),(1424,616566981956874076480680198176),(1425,9187564040474582122543),(1426,123709354016928),(1427,1585381974309797920),(1428,14497276114),(1429,136905372827856),(1430,10551947467966604615705),(1431,1017922379652120710),(1433,132506722214096),(1434,981904030141407378),(1435,1121502421832769696),(1436,596758433233301074223644999712),(1437,100059182383134),(1438,13872514559911175979096),(1439,869298093920854161),(1440,981902930227069129),(1441,7047012391),(1442,36574286205931623916429337),(1443,136905372688582),(1444,8043618185727237677083),(1445,37782879880561336984756250),(1446,1116979574979878942),(1447,12215115830),(1448,12214255663),(1449,8855274911783164182555),(1450,792729753094414482),(1451,8855301933380123099169),(1453,1085473625417687185),(1454,1765472633627410472),(1455,12619041168280206852168),(1456,7626953570371634206016490371997718),(1457,10551929440373620023313),(1458,136354476007629),(1459,72542670448848202592682128),(1460,15101206702),(1461,8265082650124920168495),(1462,1121521666641600657),(1463,8929206035155875692742),(1464,132506319397062),(1465,1116958681976791063),(1466,12654903332112488210463),(1467,123158188081185),(1468,1121529914052763829),(1469,120410952876179),(1470,13652184952592550150194),(1471,132506990485703),(1472,132506990485680),(1473,15168364710),(1474,1017931725500956806),(1475,15369437304),(1476,11437499272096421175334),(1477,118211594346631),(1478,1067472972414542022),(1479,8892199941622528737425),(1480,1876183),(1481,68311614263863674467983382),(1482,15168250022),(1483,105562780213279),(1484,118761685704839),(1485,29319845686869884500394006),(1486,76171514204273961640632520),(1487,8892357587952868163744),(1488,100615112966208),(1489,15571017894),(1490,8892357587952868188320),(1491,138554640040137),(1492,2398346975798534291481),(1493,1532039),(1494,1044959370579132584),(1495,1121529914053034165),(1496,1089973376687267975),(1497,16241967270),(1498,136905372442797),(1499,9187505493131482366109),(1500,11806479192865622130720),(1501,11806479192865622065184),(1502,1139547610493149365),(1503,842273746773524627),(1504,968376736504135827),(1505,136905372745894),(1506,1012672734756945604285275889698),(1507,76472970819354333680369868),(1508,1121528811319795872),(1509,1116979577060073505),(1510,708174246064032567529772343361),(1511,9335151509361906786461),(1512,309512515282083774287235506198),(1513,3209985700644520198175),(1514,8892312542609604657328),(1515,8892393620597372199057),(1516,616566981956874076480680189984),(1517,138554640113865),(1518,72844901894741361357668368),(1520,86441553675610017862246425),(1521,67706967134359789363265632),(1522,123159866687693),(1523,1932097572362125344),(1524,1117024664151335078),(1525,869297544769167533),(1526,819742003734659211),(1527,8412526042313250930856),(1528,15571108055),(1529,56826413423925238221193367),(1530,810742502202261534),(1531,864790096045736000),(1532,58035339234529919429312576),(1533,1135039612819210412),(1534,10469908508),(1535,15167963207),(1536,8892267498365852704934),(1537,15570788518),(1538,16926990787607296603275286),(1539,309521584070576447957808644128),(1540,7932924197847889428614),(1541,37782510941183411468107802),(1542,1121520566459113619),(1543,1008911879311728673),(1544,824246153050734730),(1545,6715263390865646919705),(1546,864770300876505137),(1548,995390085313699978),(1549,9150454358654328373421),(1550,8892141388779454971934),(1551,12282290222),(1552,101167352111270),(1553,12483657899),(1554,102266997956777),(1555,1139516821147680944),(1556,136905372827824),(1558,1139547611097399465),(1560,8265010643115799986209),(1562,131957033476281),(1563,1085473625619013777),(1564,86871888371745),(1565,136904365695145),(1566,15168364583),(1567,106115221553185),(1569,1135044011469701289),(1570,124259243778219),(1571,34760011924705551143452694),(1574,986380138286637190),(1575,1121528810648805542),(1576,123152416579671),(1578,9335079445721964552407),(1580,96768768655499),(1581,11807033199941621514272),(1582,1135044011470069968),(1583,6899875013319594303622),(1584,9187347845151808798750),(1585,136902486646953),(1586,124259243778183),(1587,842269349062525062),(1589,1966239),(1590,7121262966551994310710),(1591,8412728728488557338784),(1592,8412728725739174199456),(1593,1067455378080784550),(1594,1080925486911315991),(1595,1008911880117420065),(1596,837722860897443871),(1597,136346555850807),(1598,1896143544348508216),(1600,75264044855604722401665196),(1601,15168315558),(1602,14497276042),(1604,824246703410618515),(1606,1094475325906346131),(1607,16643981359),(1608,1117024664151195814),(1609,100617058852935),(1611,37782289463144991978422303),(1613,8043649714780571410522),(1615,58337459954917691727519774),(1617,1116991675178483832),(1619,9298122849998177460310),(1621,1135039612819472525),(1623,819742004003135622),(1624,68915893012529460567990440),(1625,117658348609675),(1627,8412728729038313152669),(1628,12765709902292852555850),(1631,1026919682631073959),(1633,9298249016208954138736),(1634,9150566931049000927325),(1636,9150404784419448447030),(1637,1121502422705234089),(1638,6899906541816393212058),(1641,8117540284311528013854),(1642,309521584070549423609117614102),(1643,6936818046012461760659),(1646,101167352135855),(1647,132506722246832),(1648,12013920402),(1649,106114617524393),(1650,8080516174183870578843),(1651,9298280542513306992820),(1653,11437499272096421175318),(1654,1121521114201645228),(1655,824246153117777944),(1656,98967590600728),(1657,98967590600810),(1658,1026919682631098536),(1659,80273610948655),(1660,828762948898177171),(1662,124258102993071),(1663,136905574195384),(1664,136905372737709),(1665,9187564040474582171816),(1666,10551803352778528759833),(1667,96768767647783),(1668,3039519),(1669,3210102802479893921814),(1670,117651435413527),(1671,963872585442344983),(1672,284752505349182113926925770778),(1673,14630469679),(1674,1008905284121591904),(1675,85771571437601),(1676,15827824379233628250182),(1677,1116994968679555130),(1678,869298093987979409),(1680,12765664862997775466522),(1681,11806208974138932191257),(1682,131956428595296),(1683,16107962464),(1684,710595718614070529746301829142),(1685,9187505493132287672477),(1686,65590940765836210233147423),(1687,6863017558368784269427),(1688,132503030800430),(1690,1292624905967648790),(1691,864787346528370832),(1693,9150449853955390660746),(1694,309514329630138465305336471574),(1695,127558516924462),(1696,8560307163784455504039),(1697,9335137994166656237728),(1698,104576695600647841765384221),(1702,123709554950289),(1704,96768768688167),(1705,136905372737712),(1709,1085473625216540847),(1710,1067455378080784553),(1711,3357676757270472687647),(1712,1026944424864317652),(1713,26106216547),(1715,52178486817342868605389232924977979442),(1716,11843327642267988451354),(1717,869297544165040273),(1718,132506990280849),(1719,1085491220019675281),(1720,1085491220019667089),(1723,385048),(1724,309519770017737215563647942678),(1725,12885426223),(1727,12618469225971206258775),(1728,828762946549137542),(1729,8855419025868774957083),(1730,1950108668578226205),(1731,86742825904327641916506138),(1733,37782289463144991374442527),(1734,136905372663992),(1735,8043744286519219970071),(1736,20771215915288153484462613428554760226),(1738,1080962878159519856),(1739,111829881506892948957519927),(1740,1135039612819316912),(1741,1135026959979126877),(1746,1288061931168718877),(1747,869262905857409130),(1748,10552519497145815744544),(1750,10551974491763392094230),(1758,1116958684124274711),(1759,1966127),(1760,9150566947541339070491),(1761,1139547609419407541),(1763,58279954997271),(1764,1121502421430018193),(1765,86871083065377),(1767,1085473625686122641),(1768,1085481872761684135),(1769,194065950040086),(1770,284753715345052498618726211606),(1772,16107003928),(1773,86446239585456102966550550),(1775,124257096310953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522864 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33e416789cf0ed9 0x1694453805d0db2 0x6e448d863f189e 0x22842058043102a) (w 0x21fc0398593159e 0x6940f4865f023e 0xac420801f1136 0xae4748836803f)) (q (w 0x1fa4280829d05f5 0x164c48e4043808a 0xac402180738bfa 0x193c02281a5107a) (w 0xac40394043834a 0x1fe02281a5107a 0x2112021c3110085 0x186c310849f0056))) (q (q (w 0xba441a88430eba 0x1140f88bf9036e 0x11469d402b859e 0x33742f1802b007e) (w 0x69467e83890086 0x1143f481b9003e 0x1743f4402b80fe 0x127c5714043808a)) (q (w 0x2ec41a875d0f42 0x2fdc0218197017e 0x324412682430e76 0x8b467e83891086) (w 0x69431f82550372 0x1cc02287e90056 0x1140d2883d0562 0xa744df8a3c8087)))) (q (q (q (w 0x8b40218b0312ee 0x1fa40dc883b0056 0x26aa015c045107a 0xbbc1d589f907e6) (w 0x11ea021cb790aba 0x210c24f86071926 0x259455e883f0086 0x5040968669117e)) (q (w 0x20d405282cf0eba 0x9fc089897719ba 0x18c02e87a10f86 0x1143f4883b00ca) (w 0x15c022873b0056 0xd22021c0450fd2 0x8a400b4073976a 0x1da45c1859700ff))) (q (q (w 0x6942288827034a 0x252c1e184ad0b6e 0x1d9c52584a712aa 0x1d540318b0081a3) (w 0x2ce208ac7690226 0x92c09b875d0406 0x5c3b58827174a 0x7c08a85970b26)) (q (w 0xf0c1ef83e101a2 0x12443b4894b078a 0x2554256876f1496 0x1322068c4a70ece) (w 0x138c55680df0e66 0x306c5fd4115863e 0x47e022824b1b32 0x6420b9c24b1a6d))))) (q (q (q (q (w 0x98c66e417f8816 0x646068817e8303 0x2a1a0dbc5930ed1 0x19346b341918322) (w 0x26120e4c2690d1e 0x13643e541e980a6 0x7a431a41f189ae 0x1d520f4c56b0eca)) (q (w 0x8f6026805114de 0x76c0db81550ed5 0x1d9402a8c3882ab 0x5b40f28cf0836f) (w 0x52444041e59b92 0x2f1a0a4c7b30e9a 0x127c43a429989ea 0x11ec23e84270ec6))) (q (q (w 0x350c62a8ba4860b 0xf1630f801e8693 0x27b21efc0ab0321 0x2a40d24401808a) (w 0x12de022855d13b6 0x33a275c40b0741 0x4a2067cb17008a 0x185c00f44f5946e)) (q (w 0x14a66a085508a4b 0xb63a886af0059 0xc122a9c22f1535 0x3424097430592ca) (w 0x15ae05c80e91b2e 0x160e09b8b8f15d1 0x34322d3c9710641 0x258c09643df87be)))) (q (q (q (w 0xd9c3248d988bc7 0x18d62c98cf28c2f 0x1e4a324c05d0de5 0x274c44044af895e) (w 0x348450683bd09ba 0x164c45183c5084e 0x2bd4333898d113a 0x25dc43288170172)) (q (w 0x1e4c43a84af011a 0x3f407981050f66 0x192e06b80850116 0x1eca324c0630c91) (w 0x1c5232fc065025a 0x22ac43a8cc50ff2 0x69c15d861b0c42 0x7c2fc822d0f26))) (q (q (w 0x1c84499861f045e 0x199c334891f131a 0x205c032865f0f66 0x262442183171126) (w 0x247c117894e8cc3 0x210c33080650f66 0xc52330c3171312 0x18c379864b04f6)) (q (w 0x354233dc66100ba 0x24cc45182bb0486 0x328c32f86690b26 0x227433d881704ee) (w 0x3384330831504c6 0x1922330c661062a 0x300a330c6610c96 0x6c60d8822d03b2)))))) (q (q (q (q (q (w 0x1d340a38b730cc1 0x210c66e881700ae 0x7660d889890616 0x2e44218bcb0cc1) (w 0x2ac4651886517d6 0x205c576808f04ee 0x6c40ec8cd7062a 0x49c3258009000a)) (q (w 0x9ec13b82f883b3 0xbdc107894e8617 0xc544c482a31946 0x192c0d881d90616) (w 0x205a0d8c649148a 0x36f44328bc116e6 0x6c411580650f66 0x76602e80630de6))) (q (q (w 0x83e2c9860f1145 0x21d42138bff08f9 0x25943108b8310ca 0x76400f865f0cd2) (w 0x6c4115861f034a 0x52420487e483b3 0x228c0ec8137095e 0x83c67a87b30b26)) (q (w 0x18c379861f034a 0x19402b822700ba 0x224c0d881ed113a 0x46c60c87e48293) (w 0x67c07983370136 0xa6208dc13700be 0x2ebc1d541d98a0e 0x1c8404b420f93f2)))) (q (q (q (w 0x281400b4097931a 0x1d841cd81108533 0x246217bc127026e 0x327a185c0af03d2) (w 0x37240f2814518c2 0x4dc61c8ae9125a 0x241c3cf41e58a32 0x20fa204c7a10f6a)) (q (w 0xfa401d461f979a 0xa9615282a3024a 0x1d4a1f4c72d0e61 0x51e1f48159028e) (w 0xc0a1f4c4271279 0x3e2181c0e9063e 0x7a07cc3c709f6 0x17ac00f461d8c3a))) (q (q (w 0x17de2db85f68bd7 0x7a0d2c5b70349 0x172c00f45d18ba2 0x170e2e1801e8b97) (w 0x7a21ac435003d 0x16dc221443b8876 0x111e2db84468887 0x7a225c5b70895)) (q (w 0x16dc31144418882 0x17d62db85f48c47 0x7a141c5b70505 0x9fc00f45e98bd2) (w 0x19262db8a1884ff 0x2dba325c5b714cd 0x2b7400f465f8b6e 0x19ee579801e8cc3))))) (q (q (q (q (w 0x330a33fc5b71761 0x16dc37a46838b6e 0x1aee2db8a768d5f 0x11a228c5b708a1) (w 0x16dc4e840478b6e 0x7362db81cc8dab 0xa1a1d7c5b7075d 0x16dc32742878b6e)) (q (w 0x2a6054801e8c9f 0x339a36ccb79003d 0x2bbc00f46eb8b6e 0x1bde2db8a348deb) (w 0x7a089c113003d 0x16dc5ce45d38ba6 0x185630a801e8e2b 0xa121e9c3d3003d))) (q (q (w 0xe5400f42858b6e 0x1c8e646801e872b 0x2eca015c5b70055 0x83c00f45b78b6e) (w 0x83e478882a803f 0x92c2d0c5a11305 0x92c30b472d962e 0x1cc60d284508c2f)) (q (w 0x3762399cc090f79 0x257c62d876919fe 0x37c27185748e97 0x1d564ab8cea8aeb) (w 0x1d86434849910e9 0x7ea091c09b0245 0x15423b6cbc3044a 0x23623c8cc730b4a)))) (q (q (q (w 0x4b43c180a512ee 0x14ac40547b19482 0x294248849912ee 0x109c23e86ed12ea) (w 0x329c27186288f7b 0x25943de878310ce 0x1ec433386690e42 0x2a4c2488cd28f07)) (q (w 0x42c38886dd0c02 0x27d43b987a509c6 0x42e1e287830f6a 0x1c4605289771b1d) (w 0x1c4409683050cd1 0x46c08588ff0f4e 0x27c0a482750246 0x6942ac8c450eda))) (q (q (w 0xc34188806517f6 0x6241898621078a 0x7cc1c48057044e 0xfc279802103ea) (w 0xe0420283e107de 0x15f42a185910e26 0x25ec3764021841a 0xfe26e84990196)) (q (w 0x84085c61b1845 0x42c2c64021841a 0x30c2010c20d0042 0x23dc09b832d0a5e) (w 0x237c1748b028217 0x124429587ff19e2 0x29405689650dda 0x3a40858d0b0cd2))))))) (q (q (q (q (q (q (w 0x9544d18a3b084e 0x270c47d806500ae 0x186c010894b01c2 0x69431886330c32) (w 0xfdc1c4858b0a4a 0x28ea085c3e707c2 0x434090411b8c32 0x25c409740818102)) (q (w 0x19441e0841e821b 0x3844a5842d17e2 0x9a408680a50172 0x15c4d180e915c2) (w 0x8b403281b9034e 0x84c08d89c311f6 0x42c2c783c90332 0x69430c861b0042))) (q (q (w 0x186c500410b8a4a 0x4864568638821b 0x79a106cc211385 0x143c263821380ca) (w 0x1944d1422789aa 0x270c08d8a1d01d2 0x9d630d88fb0a4a 0xc5c31c805d0215)) (q (w 0x23ec13c822704ea 0x46c30c861b1386 0x1b14326898d041a 0x18241c486ed0d96) (w 0x6942a88557172a 0x186c07084270922 0x17f45c385250236 0x42c61a85508217)))) (q (q (q (w 0x7a2085c525034a 0x2fdc68a81e982ba 0x89e028878a841b 0x14940d28b830215) (w 0x9d61608a788217 0x1d62160c5070d6d 0x1fcc31c43059826 0x37244d28d1c8623)) (q (w 0x5140ae879d1006 0xf0623785f6865b 0x4e63ce81390eb1 0x4e43bd80550609) (w 0x203c1db41398ef6 0xc1613c8139026e 0x56c39b80531639 0xc1440581450f3a))) (q (q (w 0x29c440943c98eb2 0xda44d281db0792 0x1cdc636832d13da 0x202c0ae815b1006) (w 0x1d6409c8137060a 0x1e7419d88cc865b 0x4e40ae81451006 0x1cda1e4c32d0eb2)) (q (w 0x50c0ac879d02c2 0x202c13c8a631006 0x4e409b880f0792 0x5821e4c32d0eb2) (w 0x1e7439b880b04f2 0x203c0a1815902ba 0x19120b0c7590272 0x202c0ad873717ba))))) (q (q (q (q (w 0xf240b08803060a 0xcb40cd87590272 0x5c463785c88273 0x14242038c7082c3) (w 0x5860b881611222 0x9c3ff8cd50789 0x66e40487591682 0x1e740cd8c971001)) (q (w 0x101c404853102ca 0x244428484f71032 0x205c09c880f0a16 0x66e101880304f2) (w 0xc16052842d0ffd 0xcb613c8a2b15c1 0x66c20381710a61 0x203c13c832d1222))) (q (q (w 0x9e44078ad50036 0xf920cdcae10816 0x2f5a196c171176e 0x1b5c42b43c98836) (w 0x1a344ab86c90e1e 0xb9c46f830b19d6 0x266c30c82b1004e 0xb9e09b81a11a86)) (q (w 0x2f3c63b84150d71 0x6840cf85f7070e 0xc2e09b899b0b0e 0x161c1f2c2531ad9) (w 0xf961f28c7687cf 0x350c4cd8587179e 0xb9c2ea81370342 0x90c21585bc85cf)))) (q (q (q (w 0x161c0cc82e71702 0x2ccc31c42e78562 0x2f3c1a383b50762 0xec60cf86490b0e) (w 0xb041c383b51665 0xb060d088ad08ca 0x4dc4cd83e718ed 0xb0431c84590816)) (q (w 0x67c17386490762 0x2dda160c61b0b0e 0x31dc0ab80531602 0x1492173c34700a7) (w 0xd0417342c18582 0xb9e09b81a10692 0xb0409b81a10691 0x143c5bf865e8683))) (q (q (w 0xf0409243498a1a 0x31dc1d883490c72 0x6840cf82530422 0x4962c38525026e) (w 0x67c05e821b0329 0x11a05ec1a10332 0x11e0cf86390c92 0x55c01180bd0911)) (q (w 0x11c286848d08be 0x4945c081a50616 0xd044cd85870a4a 0x4dc30c82c105ce) (w 0x4dc4cd8a068047 0x262c1ee40238046 0xf92023c1370962 0x2f62c38023162e)))))) (q (q (q (q (q (w 0x161c2c485670791 0x2c5c05e8c0f024b 0x2f409289b90046 0x8c0238023162e) (w 0x283c18840238342 0x161c31c85ed0342 0x143a023c347000e 0x161c0d0804701ba)) (q (w 0x2dc205ec3b1008f 0x68428740dd96fe 0x3762c381a501ba 0x126429086ad0c01) (w 0x1cac38787051252 0x4945158764824b 0x8c5a2875b0b7e 0x18e42ea80bd0c36))) (q (q (w 0x4962c3834701ba 0x28ac434849911a1 0x20dc16b807107f2 0x33c30c8023024a) (w 0x37431c85d5017a 0x9a067c587068e 0x2f415880cf1652 0x11c0cf85f708c2)) (q (w 0x161c1a380dd0c72 0x19b44768a44819f 0x9c2df87071602 0x21d4417889d1652) (w 0x17542fb8461019e 0x67c15880dd0c72 0x161c30d86190046 0x11e05e8047068e)))) (q (q (q (w 0x149205ec243002d 0x1f5c3cf4047808e 0x1df44108823103e 0xf2a067c2b1004e) (w 0x2e243cf40dd8562 0x1942f34125922e 0x161c58082430b62 0xc746b44211808e)) (q (w 0x20f441480df0e3a 0x84410dc86f0f1a 0x8c30c82b10406 0x149430d80dd008e) (w 0x28741098b008423 0x94e0328b008427 0x84c18e802d805a 0x11c06e861b0436))) (q (q (w 0x84e29286190046 0x1a4434e871d0059 0xac4101821b0426 0x11c06e861b0a4a) (w 0x1e82016c6190046 0x25bc2cb82138232 0x210c3bf875d01be 0x86c134802d106e)) (q (w 0x186c29282b10406 0x1864011804701ba 0x1b7c63e85ac805b 0x346c580851d0486) (w 0x20bc128855b1046 0xac4101821b005a 0x11c01186190b0e 0x844292861b01ba))))) (q (q (q (q (w 0x37e1218b00805b 0x186441e82710435 0x186c06e80470046 0x182409040238a4a) (w 0xb40d08bb5000e 0x37c2c385ad0b62 0x2c7c30140238046 0x11e129887a805b)) (q (w 0x5615b80150569 0x307467c88d3147d 0x33f43c883f30b62 0x6941c2861b0372) (w 0x334a06fc0650a4a 0x16a459c84910932 0x3842a887a10c6e 0x19424282290496))) (q (q (w 0x79c31b89868243 0x18e418b8345067a 0x43450781a70be6 0x186430d81210b62) (w 0x2fd429282690f56 0x1e7401185150c1e 0x168c566412180ca 0x8446e887e08423)) (q (w 0x186c2c28791055a 0x84629281a50c32 0x48409b825115d1 0x15c06f879f0422) (w 0x14940d2861b00ca 0x44461c87a881bf 0x5c2cb88868243 0x9c661880168423)))) (q (q (q (w 0x6fe022836b037d 0x29bc02680510f85 0x109c4c886d6809b 0xb0622e844280a3) (w 0x1e6214fc29f0505 0x27846cb42e78bae 0xfe4486430b9712 0x1f440af87c28623)) (q (w 0x1b0c4eb415f801e 0x2c2c15383aa8683 0x91e12382431b1a 0x2202077cc2d01dd) (w 0xb5c1a94205840a 0xd162eb89ee854f 0x21121a3c6351b29 0x2a1a4c9ad1486))) (q (q (w 0x92c54b436b89c6 0xb0e161888a870f 0x6ce56b81b31115 0x222a1d8c653054d) (w 0x124430043c195ae 0xf2e4bf87668793 0x150429f891b0421 0x19d41c483ca8423)) (q (w 0x2fdc29f8b910a9e 0x21e40d081a3033a 0x15042d583f90366 0x676108880f0a86) (w 0x68616b84990879 0x2c020cec19d0781 0x67444385930586 0x2241c2879a833b)))))))) (q (q (q (q (q (q (q (w 0xf14310844a8347 0x11e44b686068367 0xb0e1c280168423 0x13ca1c2c4f90a3d) (w 0xe8e0ce83a311ce 0x11fc5cc804f0b99 0x31c130822c8783 0x1744d981890326)) (q (w 0x11fc5cc80450112 0x67427983c11386 0x1e3449089ca818f 0x5ec08e8b0110de) (w 0x228a0c9c3f9008a 0x26dc16782e31542 0x64c0c88a61107e 0x114052859507ee))) (q (q (w 0x24843bf4193802e 0x64a1e5c8371072 0xf0423f8b990112 0x118423184330346) (w 0xf402e80c708be 0x47417641938072 0x97c28f42ed826e 0x4741e58b6b046a)) (q (w 0x29841fb817b07f2 0x64c45782390db6 0xe400b82ed025a 0x114052805d007a) (w 0x118c21981a30782 0x26da063c0c708be 0x8b41678193845e 0x19c0a382399b02)))) (q (q (q (w 0x31c4d981890f86 0x2e640228089014a 0x31e0d183c108fe 0x64212fc0e90d9d) (w 0xbb647c814715ee 0x22e21e0cb010e8d 0x8e4033425f84be 0x1044d981890f86)) (q (w 0x11404480a505da 0x31c23f8b990346 0x11fc5cc85cc8083 0x31c0278040818f) (w 0x155c00e818c8083 0x361a063c9b30112 0x20f4414878d063a 0x32cc06341899602))) (q (q (w 0x120c01240418082 0x22aa012c0890082 0x26b440d4041925e 0x2dd423c40c78692) (w 0x8e601280cc8347 0x3212176cc790f3d 0x97c400434988fe 0x2245f643cb9012)) (q (w 0x9611c8349004a 0xd265b4823980ca 0x9423f81310a61 0x7453943498692) (w 0x18721a4c34907bb 0x117c22283e5888e 0xd2406280890a56 0x11741f243e7804a))))) (q (q (q (q (w 0x31404483e7166a 0x3821a4c0250692 0x9406280890366 0x117c098852c8367) (w 0x941a4895508ba 0x8e44e14131833a 0xd2616782c48473 0x26cc57383f50aad)) (q (w 0xd0423b43e5804a 0xfdc02a8389001e 0x5c21080a507ca 0x5740d9849b00ca) (w 0x33bc5d08aed0692 0x22401280c11366 0x1b9435289d68683 0xfe42078521001e))) (q (q (w 0x126c0ae83490682 0x33bc5d08aed002e 0x30404480651366 0x16c11c81b3004a) (w 0x2240608953004a 0x2e12060c131004a 0x3041ee413180ca 0x4c40d285ca82bb)) (q (w 0x57401280c30182 0x200469e8818804b 0x1e7409c880b1012 0x30e0ce8a468183) (w 0x180c30385d70081 0x5760ce894c8263 0x25520d9c19d1341 0x6745254239833a)))) (q (q (q (w 0xd260ce8a508683 0x2c42006c19d0019 0x67425443dd833a 0xf9e0ce8ba487cb) (w 0x13ea1f7c19d173d 0x67456a4407833a 0x106e0ce8778882b 0x104a20fc19d0a1d)) (q (w 0x6744a34413833a 0x110e0ce8a0e8857 0x2fba222c19d0bb1 0x6746584447833a) (w 0x11660ce8d2a8897 0x11b222fc19d19e9 0x6742794461833a 0x10de0ce843688db))) (q (q (w 0x296a23bc19d0f71 0x67465b447f833a 0x12a60ce89108907 0x17e2263c19d1901) (w 0x67463844f3833a 0x13ee0ce8b6c89f3 0x105a284c19d197d 0x6742814417833a)) (q (w 0x14360ce8aa48a07 0x174a287c19d137d 0x67438a453f833a 0xeae0ce83aa8a83) (w 0xd722a1c19d1ac1 0x6743ba435d833a 0x81e0ce82068ab7 0x7a258c19d0961)))))) (q (q (q (q (q (w 0x674282401f833a 0x3e60ce80f88a0b 0x5820ecc19d03b1 0x6741db4161833a) (w 0xcb60ce832c876f 0x91a2b3c19d0d65 0x56c51c419d833a 0x21bc3a3889d113e)) (q (w 0x91e58089cb0ed2 0x111a2c4c0af1509 0x162e5318369184a 0x185a2c6c57510d1) (w 0xcd61258367066a 0xda419a8c250721 0x30a4693824b14c6 0xda419a8c25042e))) (q (q (w 0x85e693824b06ce 0x7ec11681a70bc5 0x202c16787650156 0x4dc03287a9008a) (w 0x168458b824b042e 0x16320fdc24b162e 0x1a4c4c687210c3a 0x29fc6d282690cce)) (q (w 0x220c41183918f0e 0x21ec06e8beb0416 0x1943d480451016 0xe4206ec217026e) (w 0xd7468a88230676 0x202c43d8883055e 0x85c09b80650f52 0xe4606e8983008a)))) (q (q (q (w 0x309c68a8d5d09f9 0x260c06e8391067a 0x186443440dd8496 0x28040d38c0501d2) (w 0x1ea441187650156 0xb3c125813700ca 0x202c011821701ba 0x21a21c8c61b008a)) (q (w 0xe4444181770c42 0x175c30e886889fb 0x2ac602895901d2 0x28042ac81a70eca) (w 0x1943d4880b17f6 0x7ec4408045026e 0xe444418217059e 0x13f441180dd0496))) (q (q (w 0x37402281fb13aa 0x35206ec87b1a4a 0x1de1ea80d300ee 0x15d40f383250051) (w 0x5dc4d1402989c6 0x186c31087b50f4e 0x15c0a941fb8f3e 0xe4610e8b0082a7)) (q (w 0x276c61484b708a5 0xdc41b98ade89fb 0x180c2ac811e8b1b 0x112c4c1870f059e) (w 0x16343f5872b0496 0x215415783910bae 0xe462fe83c50c36 0x21241258d5302ed))))) (q (q (q (q (w 0xf140d286211a06 0x2c5c42a82af0562 0x162a1c8c39110a6 0x126c3af458b8736) (w 0x163e09b83208937 0x92c6d687810b16 0x2e44f486cb0cda 0x163c2754591903a)) (q (w 0x1b2c336859101ba 0x1943d180b913d2 0x94216458f8496 0x2e4c42945919652) (w 0x18741e181a507ca 0x1d7c657884909a6 0xdbc052802504be 0x12441c982b106e2))) (q (q (w 0x21222d0c7a30b22 0x1746af869b16f6 0xdc41b787a30b42 0x211c0328591091a) (w 0x92c031881d0b1e 0x162c09f8780891b 0x123409b84eb042e 0x2c0412580650f46)) (q (w 0xf942c8413f8722 0x1d7a1c8c8e1042f 0x1c042dd86271a46 0x263c36586c50d4a) (w 0xdbc1b680b913d2 0x1e8a246c37106e6 0x20cc246858f80ca 0x186c42a83c5027e)))) (q (q (q (w 0x181a246c6211092 0x214c16b858d13ee 0x2fc448284910ab2 0x215424688470b22) (w 0x69409f88330c36 0x2c6a246cb01078a 0xb5469181f905fe 0x1a94336868f0ebe)) (q (w 0x1e8c05c89e90d96 0x207409f883304a6 0x181c42942ff891a 0x19a41ca8573117e) (w 0x994134822f0476 0x2504240890f0e7a 0x166c1ba87c500ae 0xb542c884911602))) (q (q (w 0x207417f88470ebe 0x212c09f8833091a 0xdd423b8a6086eb 0x50c055825f1092) (w 0x20cc1b8836f0ebe 0xe4c246881d027e 0x163c17f88470b22 0x132a09fc84d1602)) (q (w 0x1b5217fc37106de 0xdbc65c43758922 0xd5c419439586e2 0x15642d9822f0496) (w 0x1c3c290860707f2 0x1b2c4b586a50db6 0xdc41b6849908ea 0x12064b58a1288ef))))))) (q (q (q (q (q (q (w 0x12b42c8448d8066 0x213c2c9884c8997 0x213209fc13f0b1f 0x164c42745a19602) (w 0x11d624d84748b47 0xe161b8836f0709 0x212426d852510a9 0x7a41c2449b8c3a)) (q (w 0x11441985190936 0x1874424813f100a 0xe14205884a870b 0x764295438587f2) (w 0x1e042ad87a28937 0xe542ba82ff1096 0x1a7c34886cd0e42 0xb3c11783510d3a))) (q (q (w 0x16840dc8501152a 0xf145d3881d063e 0x4fc40280451066 0x213430e884910aa) (w 0xd462c78525070a 0x211a1c2c0650b41 0xdb61b8836d08ea 0x16821cac31d0ff9)) (q (w 0x9ac66e4475843a 0x11dc36282cf0e02 0x2e0c429884706da 0x246c2c9884f0aba) (w 0xd441b88373034a 0x20cc1c287a30296 0x1fac0dc884b008a 0x213409f880508ea)))) (q (q (q (w 0xdb623f8a2a84d7 0x1b241c983751455 0x26a4382884f09aa 0x33f42eb858d0b26) (w 0x21340d2884910aa 0xdcc1b786210c36 0xd44429826b06e2 0xdbe2d0813f100a)) (q (w 0x213c2ac83c91455 0x21340d285931236 0x1c3c38f862d09aa 0x175c2c6831f0e56) (w 0xd4413580451066 0xdd609f88050b42 0x1c1436982ff01bd 0x2e540ae86191092))) (q (q (w 0x16840dc8351034a 0xbfe135813f100a 0x18e466e88d305f5 0x16ec2e085d504c6) (w 0x57444b879105fe 0x21540d28b950c9e 0x6e41b7881d06ea 0x1141b8837310a6)) (q (w 0x20142d0826b06a2 0x2f0c2d1426b827e 0x6e41a8884d034a 0x4fe09f88050b42) (w 0x9aa17fc0a5142d 0x6941e2413f827e 0xd4645e812a84d7 0x181c30285db0ae5))))) (q (q (q (q (w 0xdc6209852a86df 0x4a21b9cc751025 0x344c3f743759512 0x1cec0a087a0870b) (w 0xe621e4c1470eba 0x164c44f439991ba 0x135c57e4413914a 0x2fc223ac13f09b2)) (q (w 0x2dea1dac591076a 0x2a0c1a04477817e 0x53e0a7871c8b1b 0x20da2c7c15913ad) (w 0x26da2d0c8391816 0xdcc2d1c12d126a 0xdce1a689251026 0x134a2d6c5251149))) (q (q (w 0x33e469743af875e 0x16f61c985b48b77 0x2ea22e5c977002d 0x22922e9c83f041e) (w 0x1e3c3d7885d0c32 0x3fc2ecc76b1056 0x176e409810501ea 0x1ebc06b8d871b49)) (q (w 0x414107878f1056 0x3d407f883f027a 0x25dc2ed45e3802e 0x2bd2045c08b010a) (w 0x218413480b90446 0x178c0228b7b1026 0x21406b808b002e 0x41441580ff0f5e)))) (q (q (q (w 0x3fc07a80a10c3a 0x22e46a80ca810b 0x3fe58d88d70c09 0x88e3c780a110b1) (w 0x140048aed16f5 0x88e11187ae8bb7 0x88c05c872f1025 0x245768b530142)) (q (w 0xc7c2cb8017000a 0x98c4158899107e 0x101c4e345e38f5e 0x246c67e88970ac6) (w 0x18742f3c1a50c9e 0x165c00b80650bc6 0x130408d88a51132 0x23c04285db10c2))) (q (q (w 0xc8469a8a008bc7 0x2e402b8b571492 0x204c141819f0f5e 0x165c00b80650bc6) (w 0x218444c82630c3a 0xe242db45e38bb6 0x171c15684b50bdb 0x2e411181710ed6)) (q (w 0x218430e80650f5e 0x204c260811b114a 0xd9409b8363008a 0xa7c141829d1602) (w 0x22642ed85e3008a 0x88e131861d1056 0x171a141c3f519f9 0x50446584910a86)))))) (q (q (q (q (q (w 0x10843a488610ed6 0x1943d780b90872 0x15c266843f10c2 0x2240478976853f) (w 0x22414f88128113 0x50c50d40899386 0x20fc3b582d50156 0x31ac3d7882b0c3a)) (q (w 0x34a14fc619114a 0x1aec0a0832d0b8e 0x15c32e870f0e92 0x33ac346895716f6) (w 0x18644e1882b0c3a 0x1dac0558093053e 0x21404482230122 0x29b2049cc6b0f5e))) (q (q (w 0x36541228ccb022e 0xb3c16d88a30416 0x24404d876b0126 0xa7c1118089010a) (w 0x15fc1f240939386 0xed42e68451080e 0x240028093019a 0x18740428089034a)) (q (w 0x31ac2ec8c6b0562 0xb3c0eb40938c3a 0x6e40528087058a 0x1ebc0508b530e5e) (w 0x229418f89c300ca 0x11441f84c10236 0x179c41580931026 0x2244e180931026)))) (q (q (q (w 0x216310861d010a 0x21e6d689430729 0x270a044c2d50b1d 0x25dc4e1405980b2) (w 0x26e2ba88988127 0x2292066c2d5029d 0xc8204dc5250136 0x53e15381179162)) (q (w 0x228c43080130065 0x43c22c84830027 0xd04009420b8282 0x82c29784030836) (w 0x504096866912ca 0x1d241db876b07be 0x31ac3d789c300ae 0xf4c4e14013821e))) (q (q (w 0x100c11c809d042a 0x4c40980090a5e 0xb8c05681d68417 0x22944518861063e) (w 0x82c28584590906 0x20ac022883f0286 0x4c40983c50e06 0x82e0428c6b0f5e)) (q (w 0x142c0eb831f1149 0x228c29780ad05c6 0x30c286840d10c2 0x20ac38183b70416) (w 0x1ebc0a18085078a 0x204c022883f18d6 0x2182009c76b0026 0xc7c0eb80ad0226))))) (q (q (q (q (w 0x1c0c2d68c6b0f5e 0x1ebc04283c51056 0x20fc3b5813718d6 0x82e167801302e2) (w 0x88e41587031379 0x204c29288a5078a 0x1ebc042820b053f 0x5c441f876b18d6)) (q (w 0xc7c2d6420b8026 0xed666e8016858b 0x20ac38182c50966 0x4dc63587af010a) (w 0x5bc3a48171107e 0xf1413f820b0026 0x5c43b5883f053e 0x31ac3d780850026))) (q (q (w 0x189404286230027 0x28c41a8405980b2 0x2a3417d416f8f5e 0x25dc0478273184a) (w 0x11441f82cf02de 0x21463587af0e06 0x19a047c0090266 0x31ac002808f1606)) (q (w 0x229430d80090266 0x125424e408f80b2 0x97c4b283cf08f2 0x187c05686691586) (w 0x1ebc4388889084e 0x5be09f876b1056 0x5bc43080c3011d 0x43c28c8c6b010a)))) (q (q (q (w 0x229430d80450026 0x11441f82bf00b2 0x16fa02ccc6b0f5e 0x100c297408f8e02) (w 0x5be1db83410906 0x229417384591145 0x1dac02c88130a16 0x4c0b78861084e)) (q (w 0x852105c08510e2 0x100c11c80d7013a 0x1b2c336852f16c6 0x82c29684910dae) (w 0x243a4816f10c2 0x1dac009808510e2 0x204c63587af07be 0x282c3d7409d80b2))) (q (q (w 0x300a0b7c49110e2 0x35ac1b281bf186a 0x21400287030666 0x151a0dfcc6b0f5e) (w 0x20fc0df805109aa 0xf7c248816f0286 0x204c04e8c6b0f5e 0x21c4009876b00b2)) (q (w 0x5be04e8d4d010a 0x2740b780c310c1 0x20ac3818ad8813b 0x9ac256845082df) (w 0x20fc16a816f0b22 0x27409b876b02e2 0x4c02c881307be 0x6fe0428c6b0f5e))))))))) (q (q (q (q (q (q (q (q (w 0x82e63583210f5d 0x245c23e81a70bd9 0x82c334893312ca 0x5c441f82d5084e) (w 0x204c1ef809d026e 0x31ac3d7801300b2 0x21843b5808510e2 0x15dc3394013837e)) (q (w 0x15ac30d882a80b3 0x1034033821d00b2 0x12441cf852b0d62 0x229426a84df09c2) (w 0x2c69086d708fa 0x24002842706d6 0x26343c788711112 0x4a433489650cce))) (q (q (w 0x1ebc04280131b06 0x173202cc13f18d6 0x160048005095a 0x21430d8a1502dd) (w 0x228a04ecc6b0f5e 0x218404e8005800a 0x15bc44c409d80b2 0x18a43418004837f)) (q (w 0x229427184c9037e 0x26343c78871013a 0x360c09486670e42 0x31ac3d780850026) (w 0x4c050805910c2 0x31ac3d783df18d6 0x6946068450800b 0x2143114059812a)))) (q (q (q (w 0x166002881300b2 0x109c04ec0b51419 0x2294271805910c2 0x1ebc6c1878f10e2) (w 0x11441f813d010a 0x31ac00980051026 0x4f404e87ae80b3 0x2762138045107e)) (q (w 0x2d663580b50f5d 0x1244295859f0a59 0x4a433489650dae 0x21c404e84d5016a) (w 0x4f404287af1b06 0x144098045107e 0x16f204ecc6b0026 0x27443084ad034a))) (q (q (w 0x4cc2838436816b 0x204c04e88610012 0xdc402cc059000a 0x1440980b51376) (w 0x14b204ec09d10c2 0x31ac05a817500b2 0x1440980450026 0x25c3334059813a)) (q (w 0x26c1e2882a813b 0x199c390898d0d26 0x21c40228813165a 0xf142e9409b8ed6) (w 0xe5205acd831026 0x1a4c16f82dd0a66 0x14d433381d703c6 0x83c430851b015a))))) (q (q (q (q (w 0xac41e281131056 0x26c41f8899016a 0x222403a876b0142 0x1ebc0098d830f1e) (w 0x4e02c808518d6 0x16613f80bf0125 0x22bc36d8aaf0b59 0x21842e381f90127)) (q (w 0x20fc0a5876b00b2 0x1ebc0428871008a 0x166009887d18d6 0x26e43884db0b59) (w 0x1b6c04d85c70a39 0x218443e8af5115e 0x4c43e8085161a 0x31ac3d780591026))) (q (q (w 0x2abc14884748137 0x22fc36d86050a3a 0x295c33488af073a 0x2e457a8969154e) (w 0xa441d28474816b 0x1814303851d155e 0x19a445788bf0db6 0x2fe0948aa71582)) (q (w 0x10bc4c683cd0991 0x4a45068b9b0cce 0x51425084a309b6 0x294292876b114a) (w 0x222403a84910912 0x21f463587af10e2 0x26c22084730026 0x24c0944075810a)))) (q (q (q (w 0x1d43b581450156 0x21443880591026 0x4c43e8c6b0f5e 0x1d609f84ec80b3) (w 0x1ac2049c13f06f1 0x4fc3e5409b827e 0x4f609f86708267 0xd20a5c13f0c75)) (q (w 0x4fc1404035827e 0x75e09f8a8a837f 0x124a0c1c13f0305 0x4fc36841e3827e) (w 0x80609f820083f3 0x3642000c13f0001 0x4fc0f8420b827e 0x1de09f807683e3))) (q (q (w 0x44209fc2fd01c1 0x49c2934111824e 0x8560cf82a4841f 0x12c2140cb17096d) (w 0x114238429f8a0a 0xafe08887d2854b 0x2ac2162c2b10e95 0x20a216ec5910dee)) (q (w 0x2c0216fc05d1602 0x371c07042e780ba 0x11441e831f0352 0x2ac421983a286e3) (w 0x6a405283710726 0x20f418f805b0f5a 0x5c02282e7113e 0x13c1e082df00ba)))))) (q (q (q (q (q (w 0x270a0d4c62100ba 0x6a630c81a900ba 0xb7e05c896715e9 0xb9e4d180b915c1) (w 0x1a14531858b0695 0x252444e434b8492 0x227c408883d1052 0x1e341348a7e86e3)) (q (w 0x227c40888290f5a 0x13c57443799602 0x118c268439580b6 0x134c08e85c9065a) (w 0x13c1e384f70792 0xe5409b805b0072 0xe602d804f00be 0x8e208ec4f700bd))) (q (q (w 0x474269852f0866 0xf1c09b8039072a 0x2e1201cc05b009e 0x1740d48003034a) (w 0x10844ba43958c3a 0x20443d680f9073f 0xe3c1c48b0106f2 0x188430e81a5165e)) (q (w 0x16c02e80030c32 0x6a41ca80270072 0x17445c54003807a 0x3e62108d5e8073) (w 0x6a6296842b0a61 0x232a1bcc2d716c1 0x35a41aa4395814a 0xb54055816e8747)))) (q (q (q (w 0x97c349857a8783 0xf043b5425f8cce 0xc8c0fe862e8783 0xc8e0a2842883fb) (w 0x2ada1e3c66b121d 0x9bc07384d90b72 0x195c340814b0126 0x1e422d80990caa)) (q (w 0x35406983a90022 0x243a03cc291028a 0xae403c8659115e 0x1c5c34689f30c0e) (w 0x12940558323078e 0x19402b8ae880f3 0x96417c40938a32 0xbcc1d54099808a))) (q (q (w 0x173c5ad8a630132 0x4dc3c689c304b6 0x2ddc0498b0102a2 0x1d1c28c80931602) (w 0x2660ad80931602 0x39e58080d38ed2 0x52e28c8ae900ca 0x54619f833b0e89)) (q (w 0x1c3c2c48a270c0d 0x11ec365896b0d1e 0x2bc0d28b930712 0xe4c5c9415b85b6) (w 0x694022815b004e 0x2e0c5bd818684b3 0x319412c80a500ba 0x1140ad8027034a))))) (q (q (q (q (w 0x9be0558ac084b3 0x9ba148c8af0251 0x5e4581426f85b6 0x34bc167835082f3) (w 0x9ba17cc1b9045e 0x341c18343c784d2 0xc1e34686951206 0x206a1e6c9ab002d)) (q (w 0x93a1e7c83701d2 0x2712127c04513aa 0x160c3b583610492 0x4dc5648cf10676) (w 0x30e457481e5049e 0x39a1b0c0990a32 0x33c2073c5191862 0x39c19d835902aa))) (q (q (w 0x794127809906c2 0x39e28c8ae91872 0x55628c81b71a2d 0x39c0aa823d0295) (w 0x1d9204cc1370132 0x29bc11340e78322 0x16c03087d082ab 0x6de04c813714de)) (q (w 0x1e1c0a680550e85 0x6de04c80e7036e 0x23f4205838309f1 0x5843c6814d0e92) (w 0x4dc23985951602 0x11144a541e5843a 0x102c49183e70956 0x2640f280e6844f)))) (q (q (q (w 0x6de08c8055036e 0x74c199839b1401 0x5460a8824506d2 0x6dc02b816100bd) (w 0x2f8a0f2c09901ba 0x5b604c813702da 0x30fc0ed81d31745 0x1a20b6c0c302da)) (q (w 0x2640b6825b0186 0x14b2034c1e5002e 0x7944e240998b1a 0x13e40ee806a82db) (w 0x5b4050825b083a 0x4dc03481210132 0x5845744069836e 0x1a60db806900be))) (q (q (w 0x1dfa035cbfd0f1d 0x26649f873b029a 0x2861f680c30791 0x1a4136806100d2) (w 0x28413640c380c2 0x1a402940a180d2 0x53624885908243 0x556090813702a9)) (q (w 0x1a409b81e90099 0xad2026c1550242 0x13414d4121859e 0x2640c8404d80d2) (w 0x5640c8409980d2 0x30c03487c3001e 0x26402d813714de 0x1b8a026c055009a))))))) (q (q (q (q (q (q (w 0x1340504005800a 0x1a602b8016809b 0x5a04cc24d002d 0x9a45e940a182ee) (w 0x11ec1ce85208187 0x55627381d703c6 0x14640acc5910cc5 0x92c20c416d8922)) (q (w 0x69c4b8890e82ef 0x2bc032822d0f5a 0x114408876910be 0xe2411585b68323) (w 0x8241b182cf1166 0xc0b6819103ea 0x9a43b4885f015e 0x11440886211052))) (q (q (w 0x1a3c4ff85b68323 0x23d454c86e50712 0x644124874707fe 0x20a413481771132) (w 0x2bc0b680d30c42 0x114408876910be 0x2c620c8c61d034a 0x121c1e1843f011a)) (q (w 0xc58482170df2 0x6460c8861d034a 0x18720dbc90f0f59 0x22740b681d784b2) (w 0x11440887690322 0xffc2cc81f882db 0x135c1a18b3f0e8e 0x21bc10e88851b36)))) (q (q (q (w 0x1940db419182da 0x19b43b480451022 0x76e28e81b78dca 0x14820c8c0d30322) (w 0x6460698191036e 0x6443c684dd03b5 0x5b60b6886f01a6 0x14640b6849102b1)) (q (w 0x121c2928d9a82b3 0x1b6c28e852107f2 0x1eb4055812d115e 0x12443e481a50c2a) (w 0x20440698591042e 0x5b60ac8769008a 0x2d1c466866d1b51 0x2a643c686e50712))) (q (q (w 0x20a41fc86e10d82 0x36642be83c5152e 0x13f46d381a508a6 0x2c5c4ed82810aba) (w 0x5c06989c30b2a 0x146433185fd02b2 0x1da40b6885f015e 0x33ca0b6c0451022)) (q (w 0x2b944e185cf055e 0x6460b6815902c6 0xc8c0748269017d 0x6443d680ab00f2) (w 0xb6c06988850faa 0x227425280451022 0x2fe3c6876902da 0xe941ea862700e9))))) (q (q (q (q (w 0x27cc303851d08ae 0x22bc1ba88bf0db6 0x301409481830cd2 0x129416d8aa71582) (w 0x4403b40758156 0x35415c85210a3a 0x22bc32d89330db6 0x4b425282db0cd2)) (q (w 0x5c05f807501ca 0x22140b6889d02b2 0x20443d680ab0faa 0x460698769008a) (w 0x21bc00886211051 0x33ac30e4011817e 0x175c30e407592ae 0x20a403a870f13e6))) (q (q (w 0x2b94052889f0c42 0x440b180f1026a 0x204416d80bf10de 0x1da40b6889d008a) (w 0x1bbc1c540118f1a 0x115c03bc1cf0136 0x27cc30383a707aa 0x1c3c06a85210a3a)) (q (w 0x129416d86590db6 0x5c069888500ea 0x5b444e82db02b2 0x1d602288110ed2) (w 0x6ac2ac8ba310bd 0x373c44f8747048e 0x270c2ca81a70a4a 0x14644ab8ceb0572)))) (q (q (q (w 0xb6c0ac801701a6 0x20443b4816d113a 0x1e34008833b008a 0x1da008c07510de) (w 0x181c1d483d509ae 0x1c3c06a85210a3a 0x21bc00886590db6 0x5c069888500ea)) (q (w 0x11440882db02b2 0x1da40b6889d094a 0x366c60383c48023 0xb6c069861b113e) (w 0x227425280451022 0x1884414876902da 0x1be2008c0111052 0x58c09a80ed00c2))) (q (q (w 0x2ac42f87ad15a6 0x1e3400880a5015e 0x463b480451022 0x10b4558865112b5) (w 0x217c052816d0a32 0x1144088769015e 0x11745ed84be80eb 0x270c2168ab10c32)) (q (w 0x5b40ac851900ea 0x2044057885f014a 0x21ba03ac769008a 0x4426e80778c3a) (w 0x217c1c48032817f 0x69c2ac8ba30aaa 0x25ac45f82b90c0e 0x1b9436d86df0d1e)))))) (q (q (q (q (q (w 0x129416d80bf0a3a 0x1da40b6889d00ea 0x2fe06980451022 0xa3415c8c3d10bd) (w 0x7bc37286db0d1e 0x1d425282db0a3a 0x20443b4816d113a 0x2fc0d280d3008a)) (q (w 0x2fe30c889e80eb 0x1d426e84e910de 0x154c30340118022 0x1a74387852107d6) (w 0x33ac34689571252 0x10f444c85fd0562 0x1d6008883d01a6 0x1a743878a9f07d5))) (q (q (w 0x3562fe801101a6 0x20a45c481c703d5 0x227c04d86ef0c36 0x14842eb83a507aa) (w 0x24a4302860713e2 0x1a843518957117e 0x34c21e88850d3a 0x5a072c011107a)) (q (w 0x69c11080ed98e6 0x2c9c06a40f1845e 0x34c34689571252 0x190433c801481ab) (w 0x9a45c482210386 0x226406a88850faa 0x4441e80d3087a 0x20a200ac2890562)))) (q (q (q (w 0xdc200ac0150c36 0x540accd9b0c42 0xfac41e82a703fe 0x34c2fe82b101ca) (w 0x8c0ac40158022 0x22642fe80e519e6 0x4441e80d3087a 0xfaa00ac0150562)) (q (w 0x34c2fe82b107c6 0x2e2441441598022 0x227c31c861b01e2 0xfe446885d50bae) (w 0x135406a801502b2 0xac41f5843d1132 0x39415383170bfa 0x56008883d01a6))) (q (q (w 0x20dc43b83d910d1 0x7b400b40d58f0a 0x3c606e89ca81cb 0x21d20accc63002d) (w 0x33f458041638dae 0x6461fc8b388307 0x9d20d5c31f119d 0x1e20dbc837079e)) (q (w 0x3a429c83cb0f7e 0xf6c13a82110986 0x20820e1c4270d8e 0x70e0e188090186) (w 0x1e20e3c92b155d 0x2094067879f021e 0x7aa067c8010f7e 0x26c0df86ef0b3a))))) (q (q (q (q (w 0x1474557842309b2 0x259436d839d08f2 0x22bc29b8aa7117e 0x1e7445c80e90cd2) (w 0xb9440688091002 0x6dc3d041bf85b6 0x20040f38274836f 0x1140cd88090f3a)) (q (w 0x297c43b41b7836e 0x73e36587190dae 0x11e20edc5590f8d 0x22fc499896506f2) (w 0x20846bc883083bb 0x79e335812c83cb 0x208416a868b19d5 0x2b450588371012))) (q (q (w 0x1e746ea880083d3 0x5b60b6887a83d7 0x28320f6c8c710d1 0x7740b141f581b6) (w 0x58e4b28a3312ca 0x7fe0b3849910b5 0x2832104c64f112d 0x109c074889103e2)) (q (w 0x1d8424c84970172 0x25f209fc13f12f2 0x21437141f18172 0x122c21e87ae842f) (w 0x3752110c7a10f66 0x23b4418423d8172 0xa42123c8771032 0x8dc397869d014a)))) (q (q (q (w 0x8de3c3887d063a 0x22e26d808b11d9 0x2b6a126c2d70169 0x2ae4190424f8712) (w 0xa0629e889084b3 0x205c455831f1439 0x294397428d9086 0xc0c16781808523)) (q (w 0x22e4333869317a2 0x34bc67c82868303 0x602143c1b919ba 0x606074831f0522) (w 0x9a4148c3df1581 0x200c1e3875c856b 0xc0e03c875a85cb 0x13c024806f0101))) (q (q (w 0x103c3ee8827126e 0x209c0378ab48093 0x13e2058b830726 0xfba040c14d01c1) (w 0x5fc253804f126e 0xb3c303414d8816 0x25ac20f870f050e 0x78401f86ed0efa)) (q (w 0xe243c8855901c2 0x33f448d8b83172a 0x20a44118b010372 0x267a01fc1a5105e) (w 0x361c1fc83170092 0x3a409388f71552 0x5c2c884910726 0x2c0441e88f70312)))))))) (q (q (q (q (q (q (w 0xe4c67e80171396 0xbe2024c0e90c7e 0x342c2d880a502f2 0xac1c4879107e6) (w 0x69410e81b919fa 0x25946bf83f682ff 0x2aa433483bd07f2 0x109c07488f71abe)) (q (w 0x2c0444e84990313 0x384213817f1396 0x69401f80e90092 0x12d459c876e807f) (w 0xe240708287059e 0x33f40158b830f22 0x7640d2821d0372 0x126205849b0922))) (q (q (w 0x38407482750ed1 0x2c040278829113a 0xfc12881a50092 0x2b4456d403f824e) (w 0x16441c984910093 0xd5a027c801105e 0x1a841fc8559144a 0x7840ee81a30422)) (q (w 0x38405c882f1046 0x12440f4875a82ff 0x109c0bf840b0936 0x2004332804f01c2) (w 0x13e0d2803f1036 0x12444408b73154d 0x1d745f3830682ff 0x5fc1e384910eca)))) (q (q (q (w 0x9a41fc840b1326 0x2fc413c88270ac2 0x5fe0d28591090a 0x23bc13480b904bd) (w 0x22044218817113a 0x1a620d1c42701d2 0x25e424c826905ae 0x8f40c4880a83d3)) (q (w 0x7a6074812703d2 0x20e4108c4990479 0x68e0d181e91006 0x126c248823d04f1) (w 0x5fc07081a30816 0x188c01f804f01d2 0x13e0c08016807f 0x20f444f817f9b16))) (q (q (w 0x3a42f2828c8347 0x97e0c38b8283d3 0x25a2143c66f0fc1 0x2274408887b0932) (w 0xc1e01f8524851b 0x2c04031805d0f81 0xc7601f88290226 0x25dc62c827f0315)) (q (w 0x1c241ab80a5045e 0x2aba0c5c1b90d4a 0x2a52191c82303c2 0x343c20581938326) (w 0xb3c0c586e50646 0x49c0dc80630a02 0x20a418e8b011062 0xc7601f83071036))))) (q (q (q (q (w 0x18c67e805d0319 0xef407c8b128687 0x1f744a5837b0702 0x2a9c4e440f98726) (w 0x110c21a8ab1014a 0x124407480f907f2 0xe416440f98b22 0x97403383b314aa)) (q (w 0xb2c35e81f700de 0x102c0a683e7104e 0x3e429f81130726 0xe4c0898343002e) (w 0xe618e803f024e 0x11d409e818f16b9 0x1fdc26b84d907fa 0x220c30286070a3a))) (q (q (w 0x19e44a88ab0082 0x1f8c07cc0a502f1 0x19c20589b50326 0x62c3a786e50e32) (w 0x10c1678c250302 0x15c0dc80630a02 0x19e070859b043a 0xe40338b010345)) (q (w 0xe601f8307063a 0x209424882950605 0xf8459c40678f7e 0x208c205856714c2) (w 0x20c4400866500ce 0x19e248881b105e 0x4f62c88b650fb9 0x2945538bd11105)))) (q (q (q (w 0x110c21a82031562 0x1644248813d07f2 0x8bc1a8414d81d2 0x53420588270406) (w 0x23245cd414d81d2 0x4f426d842107f2 0x164424888390b42 0x2f8209ec84501d2)) (q (w 0x39c101846b03b6 0x4f428c840b14c2 0x19c0a688031086 0x16441c9853f0922) (w 0x19e01c8307007e 0x2c6c4ca81cb0c85 0x1a3c45f832906ae 0xec407185df0d4a))) (q (q (w 0x2d42f886e50dbe 0x208c0f0832309b6 0x20bc3df882501c2 0xf842488b38816b) (w 0xa1c53087e11456 0x12343ad40e38816 0x2d420580e30712 0x20bc41888010cca)) (q (w 0x384183803f1036 0x93440c40b58072 0x10644a80411106 0x10464b8ab31169) (w 0x199c4c68b0f040a 0x3a41fb83bd11ee 0x10602088aa827b 0x205c102809d11d9)))))) (q (q (q (q (w 0x25c36e409d81d2 0x25e440584db155e 0x2e45e8409781d2 0xc7c04e809705ae) (w 0x4f41c4828d0082 0x22c41c409d81d2 0x27440188451086 0x22bc50987708117)) (q (w 0x45204ec8ab048e 0x66c3bd84e31696 0x2f4209ec31f1022 0x27409e80b908aa) (w 0xe243f0409d81d2 0x1d7425d80330702 0x25942ba877f082a 0x19a4349898d0e42))) (q (q (w 0x210c41e88ed0cce 0xdf404e8803108a 0xe407083070116 0x22e01f8067016a) (w 0x22d204bc0971021 0x25c05c8bd11a7a 0x1060748041063e 0x20e405c8499154d)) (q (w 0x102c02088031086 0x2d4074808b07f2 0xc1c01f806701c2 0x60c43740398072) (w 0x64a01fc393034a 0x3416782730e22 0x2a543e782430b76 0x2b1467e83f300ba)))) (q (q (q (w 0xfc0dc8063034a 0x1065098762807f 0xe441b803f0709 0x2304300403f8a4a) (w 0x16ac11785591776 0x1802033c5d70b62 0x1a9445f8bbb153a 0x15f431587290e4a)) (q (w 0x19e2eb831f00ce 0x22e1c981130685 0x1afc059843116bd 0x1394099812d0d56) (w 0x1fdc06583fb07fa 0x21d443588690ec2 0x102c4798192812f 0x22bc04580e1012e))) (q (w 0xd4c36586e50d3a 0x18c3a082cf0316 0xc7c02b81b90a02 0x2c04311882110ee) (w 0xe441b803f10de 0x7f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,143617366974359995321851920390),(1,1794187),(2,72543850833281343355224119),(3,139104932995288),(5,12765664863547799822362),(6,98967590600851),(7,657604719695413264),(8,12952879201),(9,131956496031856),(10,299616250035522591037837475895),(11,1425454),(13,16711950537),(15,9187564034978768814194),(16,1941675),(17,139104395567159),(18,1728663),(19,14362787926),(20,312071160099040055815785258366232608255925964108963857),(21,100613031985198),(22,36574286156377732552261664),(23,8855279414832968810608),(24,14362001441),(25,12618117929805699014681),(26,2332739577028116335812482997436448),(27,2332739577330310856679650824142879),(28,614091105309825607284249853983),(29,544755279439118145865691332752),(31,614091105309825607290423869471),(32,8356949509697555327475760876757024),(33,12281446446),(34,1581239),(35,15033688160),(36,4584314850900349646895689983516703),(37,139104396050625),(38,1761313),(39,453123836667912325604386799647),(40,34760011924706101771321366),(41,123158188490785),(44,1080944732324888602),(47,86871888756769),(51,4888575735319791783350985038454816),(52,1187886),(53,16107405340),(54,1080960127635341424),(56,596758433233301089616807788576),(57,76171514199743421360849076),(58,2454456320291001043248023547076630),(59,7651278938),(60,164713282907300581937537245383196120678425),(61,1013431425616298014),(62,71946777714159531832689697108019986472),(63,11879637038),(64,12482977878),(65,16711958729),(66,131956093378672),(67,29318849468124207614500886),(68,11806208971389616201745),(69,118209782341746),(70,14429675667),(71,126034796857414182844719159),(73,11744845857),(74,968376736571383955),(76,132503030603822),(77,1824012830304206920),(79,138554639777961),(80,72846045642423970464227374),(81,309519165554827392302450991121),(83,136904768463029),(84,1121523863517569138),(88,7505115550092362133623752429551632),(94,132503030833198),(95,14697857130),(96,5111721883151140974732571075592214),(97,34759827313132582266470431),(99,1135012671697158205),(102,11806208973589176360985),(103,2497980224020006716282850654372152990708989977),(104,123709622509592),(105,7114334241),(106,623989487689375270816709279792),(110,123158255755360),(111,1139543211641266206),(112,14362820694),(113,596755109056578810780854976544),(114,102815948431406),(115,14429192216),(118,1067455378080710702),(119,76473745654669070699069622),(120,15033966688),(124,100617462079511),(125,707150362641645626),(127,299616551602849651702133833759),(129,981863889644036127),(133,1139547611030298790),(134,1139507474493440166),(136,123155771564063),(137,118209782112370),(138,4888575735318684794046332956573725),(139,1445703312832987167),(140,1302574),(141,16980508762),(142,8302030249094074728481),(143,9298276038363923882159),(144,1396217593001820198),(145,66497856869814173953056908),(146,767579045237236939775961128998),(152,7626810007714493832351594782195768),(156,12214255649),(159,4326682165845732437578272700086630968409194527),(163,86871082803233),(164,136351992635512),(165,9664471073),(167,36573216069578322816008223),(168,58337644453883626147414032),(169,788216806677946401),(170,67797768039999964398932169738355474454),(171,1008911880251736097),(172,136902486597678),(173,4464630028179209642009),(174,139103322218696),(175,67706930105748257946779681),(176,123709488111773),(177,69955653855569445169670854628402978838),(179,9150666047630171045977),(180,846816880043695580120248672326),(182,136904231624810),(183,39881261899389527615064919489227513878),(185,8892127876880121692304),(187,1121528813534585007),(191,55312968343251016309014559),(194,503638508511097502809284319162434658304034),(195,91819019944070),(196,284755528844466903999347687455),(198,124804368777350),(200,596758430023418982762189094944),(201,40047212574784741462056768243904012310),(202,95117554827398),(203,99515601338502),(205,123707273224246),(206,1121528812863365295),(208,36574175444400187866800160),(209,623979814991158923319480418335),(210,1859699),(212,123709756735648),(213,309521584070535900715809177632),(214,36573585072016539659739153),(216,1116995523670524024),(217,8301989710652933456032),(219,306290355464649167980447840779882201350169),(222,1085495066498539680),(223,19915034025688833434291163847892609296730515775510),(225,19915034025682685633074108308614576469651168108566),(227,309514329630174497402702463008),(228,1072109273214080734491128037431),(230,6863017558368448749683),(231,71783423479384008735369059903935291414),(235,66195809855309860351434777),(236,139103322218704),(238,1042382087327481035551121268758),(240,9150593984536695742522),(241,15052993577442018517068),(242,41875103893066900871162440650368221206),(243,235847391895574),(244,41875712380230541248850094185041362975),(245,30908242691770971038228546022875070486),(246,8265123232001669980187),(247,36574286124867380446691360),(248,93695994163116321102151711),(249,95669055742090),(250,27808651527870649867673622),(252,14315123814493300858897),(253,8265010635967832735774),(254,114859537981668596111482906),(255,74962256262186360202010711),(256,47688082829932397421023843468236267546),(257,136352328237113),(259,869298094189404320),(260,74962256271178172066029683),(261,2535548817784198423395765091368994),(262,8265006135117924859937),(263,981886983817388059),(264,2454456317570696583682623694700575),(265,105557411610654),(266,66498631651092862805975184),(267,1080984316354281584),(268,71636972226331059042861204),(269,4422040718791956252649551070421024),(272,5030631850959625915637973905571870),(273,4868318102953192130084776423186457),(275,132506252402848),(283,326708294340097186202935533009850578755610),(284,15101231313),(286,284753715345052498620269723679),(295,68308773316648189712326678),(296,139104395993248),(297,1302635),(298,124256559382697),(299,102816686727334),(300,3209985700643714891807),(303,1017931723084742790),(307,76171477090073694795202716),(309,1859771),(310,123158188507169),(311,36572035410388216220696601),(312,8265010643114658218017),(314,299616249482075199291347124249),(316,14564114486),(318,102816619585687),(319,100617327632498),(320,206724829847640),(321,124258438537391),(322,950359589014364275),(325,842273747377504403),(327,529901812135089096124200550547),(328,68004143636384615990812698),(329,1121502422638174368),(331,114859759342597481028821024),(332,1121528812326428718),(333,123158188392481),(335,1121528813467205789),(338,1116993322700849286),(339,11806461178467179749408),(342,12215263399),(343,138554639917225),(345,136905573720233),(346,557107776472703076808956043290),(350,1116998273120755879),(351,554663031141388825649828298783),(352,981904030141407347),(353,9798271006),(354,6490975243520691827964165797183510),(366,981902926334279795),(367,26297162157928485549760538),(368,11806461178465904492561),(370,3894673290649669682560235152334874),(371,1080963976730959895),(373,1134992875118633051),(374,837756398619541537),(379,8264929570068720001055),(380,30908263028668677867834318294935134234),(383,100617058410519),(386,118759470907415),(389,284755831075917288663650066470),(392,106394770267000141230301216),(400,1288077325875019807),(403,123617277192009961460531234),(406,136904298733725),(410,1085473625619161248),(416,123709622509772),(418,13873000950870357991480),(419,131953476337832),(420,136904298930380),(421,76169447916699839395790993),(424,2398328957551801262106),(429,7711175920355106873366),(430,7121294495597542572193),(431,824246153520504977),(437,104576695600647841765367834),(438,1085491219953025224),(439,62476170258213150084138149229938180130),(440,792357796619728951528634794016),(441,614090801749844775826272550943),(443,981871589849776161),(446,138554640179401),(447,136905372426409),(451,1121528812326625455),(454,1139547609419415733),(456,16712081623),(458,5571313074861752188959),(459,127558516859049),(460,41875550185329618828039415127968317470),(461,869290946961080477),(463,7784917850759610236959),(464,1085491219214500000),(465,284745856294081232413839851546),(469,1121528810447405224),(471,4462672391598191393412995985096819),(474,101167352135726),(475,123709554950301),(476,132502896591017),(477,1080960127635374192),(479,12765628834200420605963),(480,4868318102952823195203302232162335),(482,1532018),(483,299616248301339463385859964953),(484,105563720646689),(486,127556637876270),(487,8043645209524696244251),(494,1135044011469996236),(495,123698749366295),(498,136903762043084),(500,309520072913274905323253260317),(502,105563720744993),(512,1116998823077904544),(515,121510733349021),(516,792357794553666578273781809182),(520,1139547611097473229),(521,16913399932),(522,1013428677374443677),(523,72844680538322124993282214),(524,136905372745904),(525,136904298930385),(541,117112149532786),(542,36574175444400737622622240),(545,16174973137),(547,810744701695393960),(548,10403110942),(549,7121294495597609738408),(550,576930535424586147048366473271),(551,1116994970222682142),(552,1117024664151580787),(554,136351656190009),(556,1121520017105748125),(559,98967590625448),(560,132506252452059),(563,1121528812729204912),(565,1135039612819472587),(566,132505379881158),(571,120410953146515),(575,123709890977992),(576,849299712404793168039778713625),(578,124259243835569),(581,9150449851754554531870),(589,139103322177744),(596,123709890822301),(599,1116978477548183583),(600,1121528813467697312),(602,3247018808625517027353),(604,87420973400111),(606,819754099772031030),(611,9187347845152077373612),(613,16711950551),(615,15570616455),(629,132506252083360),(631,10552501480548282400799),(632,116010826260627),(633,6973711529761297465501),(634,3914940843157395123115444261830678),(637,136904298438801),(641,1085495068377948360),(644,98967590600871),(647,1085466478256726191),(648,1135039612819579088),(649,86867257516055),(650,9335137963375833579550),(651,10671497262),(658,2072690),(660,1044959370579157166),(669,277331515939561726010775109666),(672,9298280541962813112435),(674,1139547611366039761),(675,123709823385745),(678,37222846517228019213326998165016182928),(685,1013424278790725789),(691,1085491220020125900),(692,1121528812863619241),(694,2398342468350616248337),(697,33853797089752859659304994),(698,940939013525403961419945697309),(708,11437526309087280939033),(709,7121280978751346442397),(712,1769687),(721,19647110851797799735123990),(723,26296165943667166837727254),(730,1117024664151597254),(733,6863017558367844589683),(734,1117024664151597271),(737,16443531378),(738,1121523862846480534),(741,100617260548142),(750,849264650346164774728439889952),(752,1080987068757049377),(756,136905641074802),(757,136905640812658),(760,36574286124867380379582496),(762,1135043461982355571),(765,3394610777814538117142),(775,132506319184041),(776,299616249518986732075724759071),(782,1794162),(785,138553096355955),(798,6973711533059362496566),(799,1851527),(803,15089887040847405711394),(805,9298280537014675341427),(806,3547451),(816,1121528812863660146),(817,123159664476249),(818,9150449853955188408377),(821,3514655),(822,3547423),(827,16711606407),(829,828762947421626482),(830,1819479540909793286),(831,837770146676269171),(835,2892087),(839,3547447),(840,3383611),(841,3416379),(843,702640713820807199),(850,3547457),(851,1020135437826175646525613670425),(852,86446239720617418101612566),(853,3187015),(855,1135044008248418419),(858,711649014735487006),(867,284755528881373903497283764246),(868,3514711),(870,3383643),(875,12618090910408166268950),(876,1121528810648805490),(881,1080944184179867760),(883,9150598490337226391712),(885,9298280537012527595635),(886,12618090910408166268998),(888,4612122900030191558685),(889,1116972981198831736),(890,1121528813467312242),(892,80273610948714),(893,851282595967000742),(894,37783396492986988307603485),(895,37783211994006760236449824),(896,3416435),(897,8855419042361449373723),(900,238046415151126),(901,11879669806),(902,86447494099215538185011232),(904,65894353177197784689008663),(909,41875225666765077449196669880588877850),(912,3416445),(913,824250001945419890),(915,12482723887),(917,3383667),(918,1121528811319918767),(919,453138950417373309717425946650),(920,136355549732979),(921,7932816104309470052406),(922,10603585566),(938,15237528551280588808214),(939,136905372745926),(944,9150593986729276547159),(950,9298280541963148452011),(955,3394610782210772688922),(964,1105966),(968,8892398120896988307622),(987,2535585955985303265378411156332566),(992,837749804301860922),(999,981864992377716826),(1000,1008886590141939808),(1004,36574286156395326617550880),(1006,119861197537484),(1008,119860727742662),(1011,1139543211977171160),(1016,117655865213017),(1018,16644964472),(1019,12987052816778589241376),(1023,117659959279639),(1027,74960522106096258303525032),(1043,1085487371393826992),(1068,37781108803955435071840278),(1069,16643981425),(1078,9150670551779554951328),(1111,3383583),(1113,284752808613717738307371589654),(1114,9150593972441799458873),(1115,8043483027159472398353),(1117,9335174027362191507637),(1119,3449209),(1121,284752808613717738307371589657),(1125,3247018815222586794006),(1127,309521584070535900715876286496),(1133,37782916774043986778521632),(1135,136354475982937),(1138,66527567552569),(1141,136354474958935),(1142,86441553801713007995387935),(1147,1288079525166710815),(1148,1008911880251637793),(1149,16107651130),(1152,1135039612819472588),(1156,8375691108107611865245),(1157,103916131229846),(1158,106394770266938567907999776),(1161,3579078226246335963158),(1162,8154325639884241059904),(1163,11437373169657520111647),(1165,127558516924591),(1167,2398346971950310744086),(1169,132506252411040),(1170,9150666030035837517881),(1171,100066229313590),(1172,3514721),(1177,3449143),(1181,309521584070549411513952895005),(1184,292764215704543257),(1186,1134987379708313724),(1188,96718677800160054364004384),(1189,14430109898),(1192,9297978754048064987190),(1195,3383607),(1197,1117015867454546120),(1198,2629943),(1200,2810167),(1202,3449175),(1204,26599578080272879938953242),(1205,3383639),(1209,97025189417681388663668792),(1210,3210102802481504583711),(1212,9150593984536427307062),(1216,34759975017706602023346198),(1217,1085473625686343855),(1218,1425432),(1222,3416411),(1225,1017931725500956840),(1226,113643491624268673533354039),(1228,56219515192568288230432806),(1230,10604126238),(1233,16107421726),(1235,9150666048725119484038),(1240,864793938631483456),(1243,2398328957551801262102),(1248,132505715417264),(1249,1966254),(1252,15033172015),(1253,15033811040),(1254,1135030266030686301),(1258,136351858475181),(1260,7084382987553988771984),(1261,9298280541963148509358),(1262,37783211921949166198521888),(1263,309520072027714081350872203293),(1265,37783396497499936803749944),(1266,596749969571990183645884940344),(1269,26297162157928486757777430),(1274,9298275992726473170974),(1276,136905372598445),(1277,94905289007702009469853725),(1278,1116998267818156087),(1280,837766299459616934),(1281,4464580488031405129753),(1284,6973711525362110013470),(1285,34759975017706602023346201),(1286,27808651527870649867649046),(1288,132504104607790),(1293,309519768837001462063827255318),(1294,11585073225236054728730),(1295,1008893188419747873),(1297,132506722107501),(1300,1013416029702013078),(1301,132506252443864),(1302,14631510217),(1308,309521583664748077784295014425),(1309,16107913306),(1310,131954281111616),(1318,16107700288),(1319,9187564045975093166254),(1321,711654512695975969),(1322,136352328261805),(1323,26296202859679909463449626),(1324,309514329630174497402702397472),(1326,13872496542762007986201),(1328,132506252296390),(1329,106115020226720),(1330,12618009843414642122777),(1332,1117016417008984224),(1333,12349530158),(1338,1292586425544015904),(1342,27808651491856696322809878),(1344,5050894460773731803735194545209366),(1347,1966104),(1351,2066283061724913590294),(1352,391225626700386098492039684126),(1354,8892267494516890919078),(1355,136905372598448),(1363,29319698112917294823981078),(1365,10551803340134145040406),(1367,12987070831177367224352),(1368,14430126230),(1374,12281847872),(1375,9298167939323516395550),(1378,132506319249577),(1379,1116979573369020446),(1381,14020088505352482938909),(1389,68311614263863674535338006),(1392,16107618358),(1396,123155906691105),(1397,132506252296327),(1398,98416425255046),(1400,123709823778905),(1402,10551929453568162258970),(1404,15033311328),(1405,8265006121920630620221),(1407,299616249518986732073845473305),(1408,1425515),(1410,16912449583),(1411,136904365760681),(1412,15168036999),(1413,136905574195416),(1418,981871586695659553),(1419,139104932995265),(1421,11437373169657520209951),(1424,616566981956874076480680198176),(1425,9187564040474582122543),(1426,123709354016928),(1429,136905372827856),(1431,1017922379652120710),(1435,1121502421832769696),(1436,596758433233301074223644999712),(1437,100059182383134),(1438,13872514559911175979096),(1441,7047012391),(1444,8043618185727237677083),(1446,1116979574979878942),(1447,12215115830),(1448,12214255663),(1450,792729753094414482),(1455,12619041168280206852168),(1459,72542670448848202592682128),(1469,120410952876179),(1470,13652184952592550150194),(1473,15168364710),(1474,1017931725500956806),(1476,11437499272096421175334),(1478,1067472972414542022),(1481,68311614263863674467983382),(1482,15168250022),(1483,105562780213279),(1489,15571017894),(1491,138554640040137),(1493,1532039),(1494,1044959370579132584),(1498,136905372442797),(1500,11806479192865622130720),(1502,1139547610493149365),(1503,842273746773524627),(1505,136905372745894),(1506,1012672734756945604285275889698),(1508,1121528811319795872),(1511,9335151509361906786461),(1512,309512515282083774287235506198),(1513,3209985700644520198175),(1514,8892312542609604657328),(1516,616566981956874076480680189984),(1520,86441553675610017862246425),(1522,123159866687693),(1524,1117024664151335078),(1525,869297544769167533),(1528,15571108055),(1529,56826413423925238221193367),(1530,810742502202261534),(1531,864790096045736000),(1533,1135039612819210412),(1536,8892267498365852704934),(1537,15570788518),(1540,7932924197847889428614),(1542,1121520566459113619),(1544,824246153050734730),(1546,864770300876505137),(1550,8892141388779454971934),(1551,12282290222),(1556,136905372827824),(1558,1139547611097399465),(1560,8265010643115799986209),(1563,1085473625619013777),(1565,136904365695145),(1569,1135044011469701289),(1571,34760011924705551143452694),(1574,986380138286637190),(1576,123152416579671),(1582,1135044011470069968),(1583,6899875013319594303622),(1586,124259243778183),(1587,842269349062525062),(1589,1966239),(1593,1067455378080784550),(1597,136346555850807),(1601,15168315558),(1604,824246703410618515),(1607,16643981359),(1608,1117024664151195814),(1613,8043649714780571410522),(1621,1135039612819472525),(1636,9150404784419448447030),(1638,6899906541816393212058),(1647,132506722246832),(1648,12013920402),(1649,106114617524393),(1650,8080516174183870578843),(1653,11437499272096421175318),(1654,1121521114201645228),(1656,98967590600728),(1657,98967590600810),(1659,80273610948655),(1662,124258102993071),(1663,136905574195384),(1664,136905372737709),(1666,10551803352778528759833),(1672,284752505349182113926925770778),(1674,1008905284121591904),(1676,15827824379233628250182),(1684,710595718614070529746301829142),(1686,65590940765836210233147423),(1687,6863017558368784269427),(1688,132503030800430),(1694,309514329630138465305336471574),(1695,127558516924462),(1698,104576695600647841765384221),(1705,136905372737712),(1709,1085473625216540847),(1713,26106216547),(1719,1085491220019675281),(1720,1085491220019667089),(1723,385048),(1724,309519770017737215563647942678),(1725,12885426223),(1728,828762946549137542),(1730,1950108668578226205),(1734,136905372663992),(1738,1080962878159519856),(1740,1135039612819316912),(1741,1135026959979126877),(1759,1966127),(1760,9150566947541339070491),(1761,1139547609419407541),(1765,86871083065377),(1769,194065950040086),(1770,284753715345052498618726211606),(1773,86446239585456102966550550),(1775,124257096310953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522864 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e0c5f884910899 0xe941b740978b22 0x21a43b089950fee 0x27643a82d70f9a) (w 0xc6c04e840b0081 0x1a7438782a706ae 0x2c6c34689571252 0x166c0d2809701c2)) (q (w 0x9a441b887505ae 0xe4410803f1012 0x8a42d740418a4a 0xfe43ee894b07c2) (w 0x156458085211746 0x38c303886f10d2 0x2762c883930922 0x24a404e814f01c1))) (q (q (w 0x252435086a3117e 0xb5c0208877063e 0x20dc43a803f1012 0x9b201cc0391042) (w 0x103c02681370dce 0xe601c8127172e 0xfe01c83c11025 0x106248859103c1)) (q (w 0x23ea04ec1a50411 0x3a41a840b58072 0x27604e89c28197 0x124424c859101c1) (w 0x27209ec43d0267 0xfe01f809d8072 0x20bc332843d1045 0x19b447b414d8082)))) (q (q (q (w 0x5e613481850e0e 0xc640bc82d306a1 0x3a411f83a30636 0xdc6b1813e82f3) (w 0x22040708427047a 0x1d3201bc81704d2 0x18940bc813f80ae 0x22443ef881703d2)) (q (w 0x5342ca80170b26 0x6220bcc09d007e 0x9e42c880e112f2 0x6060a682d7116a) (w 0x684040c0810879 0xd420c1c7370e86 0x3a40c08183047e 0x5c0bc8057029a))) (q (q (w 0x53604e803f0b2a 0x20240d082d70101 0x53443a887110d2 0xa42040c09d0072) (w 0x205c07482690406 0xb5c570414d905e 0xad413c414d829a 0x8fc2b641798b22)) (q (w 0x34440cd87370ef6 0x3a40a6817901c2 0x5342ca8068829b 0x27401c803f016a) (w 0xfe01c8a3b0102 0x20600b80570791 0x49c3b5809d8b2a 0xfc0a1c1430072))))) (q (q (q (q (w 0xf3c55e82e4807f 0x17fc047414d9036 0x8f44768a570cce 0x2740a6408f81c2) (w 0x49c01f8843107e 0x16f42c8403f8072 0x5fc2928412813b 0x28ec01f803911f6)) (q (w 0x191c0f1414d8072 0x5fe0d08af882f3 0x5c036c06300d9 0xe402c83730303) (w 0x2d4074814d007e 0x164c02b8c14807f 0x11542ca8351002e 0x53405a803f01d2))) (q (q (w 0xe452680391476 0xe601c8a4d0286 0x1a4409682ff0601 0xfe1a9869d115e) (w 0x286a05ac3c70ed5 0x7720a1c8830172 0x21643bf414d8172 0x146426084f7122a)) (q (w 0x4dc6b78b968307 0x62667e8016830b 0x1cbc10080a51555 0x62e18f80d909d2) (w 0xc5c18477030d 0xb5c04b418f8c7e 0x82a0d0c59104f2 0x1c641fe86a505c2)))) (q (q (q (w 0x18043ec88cf0be2 0x20c42dd85d7059e 0x6e430c87390ab2 0x1f0458080571236) (w 0x20bc41188290082 0x18fc00188250f7e 0x941d741cb834a 0x1e4c07a840709a6)) (q (w 0xa0c1c788ab0316 0x2c0467e81b90c32 0x1f7c440889d0de6 0x72c31f80031122) (w 0x960d2818f01c2 0x62e0dc85bb1b01 0xc16782e3130a 0xeba0edc1a50c7e))) (q (q (w 0x1c3405280f5080e 0x4c438c866d0e12 0xa0c1c78559128a 0x33f448d81b90c32) (w 0x49c0c7863f0006 0x2c0405f41e1834a 0x72c0ed81ab03c2 0x6940c780e10932)) (q (w 0x15c401f40bf804a 0xb3c18f85d713c6 0x18640c585591106 0x2fc43d89cb1236) (w 0x63c07081cb004a 0x960d2863f0006 0x22aa01fc2091385 0x29430c82031436)))))) (q (q (q (q (q (w 0x2e0c632818716f6 0xd5205fc8170006 0x16040bc4117822e 0x1b9428f862f07ae) (w 0x8ec09f41798e52 0x5540bc851c827f 0x22bc33689650db6 0x4fc323812d0cd2)) (q (w 0x2e444e87df1122 0xb4416988ab063e 0xc7c40b8117102e 0x18644558a1b1156) (w 0x2c0405f80e10172 0x20bc440889d102e 0x2fe01c8025034a 0x552024c3930091))) (q (q (w 0x38405c8917178a 0x1a3c49483570092 0x1c6438b85dd0d4a 0x175c467860503de) (w 0x200433286191062 0x20943df88230082 0x2fc01c8025034a 0x4fe30c8038822f)) (q (w 0x55601c802508a9 0x12640d580c31031 0x30c0a1880a8187 0x684070813f02aa) (w 0x940d280bf022e 0x164c10b40258072 0x49c1368024817f 0x20f42cb802a804b)))) (q (q (q (w 0x210c10180968057 0xe241cf40c39006 0xf0c27f846d09a6 0x80c07f41178702) (w 0x126430c88450bae 0x200c13480c301c2 0x206c01c81a50056 0x9601288391086)) (q (w 0x96012861d0071 0x10a015c6870571 0x11fa07fc83d0b2e 0x64a0a1c18506fa) (w 0x62c16782fb01f2 0x2b1431f80030372 0x942058039034a 0x227c17181aa81f3))) (q (q (w 0x165c6bb8829113a 0x28ac24880f9002e 0xe409f837d08fe 0x69401f80ff004a) (w 0x18640a1803e81f3 0xe401281a501f2 0xc8201fc0390c3a 0x124070814d0cd2)) (q (w 0x12440d2882f0cca 0xdf423f8a2b04f2 0xfc0128039027e 0x22ac35387708093) (w 0xf7c15b8a1b12ae 0x9e402482690406 0xdf423f8a2b0922 0x4fc01280390816))))) (q (q (q (q (w 0xfc5704049807e 0x12447d40f98092 0x249416b885a81ff 0x50c50d84128287) (w 0x38407c80b901fe 0xfc0d2804908a2 0x12601c861d027e 0x1244101824f1165)) (q (w 0x28f405c81a51456 0x30c07080b90306 0xe401281a504d2 0x200c41e88431036) (w 0xe430e803f0092 0x4dc2a383c8807f 0x49c1f684f70093 0x9601c8025007e))) (q (q (w 0x19a01cc57d0dfd 0x15a400f403f95e2 0x19e0d2891a803f 0x34bc639860b179d) (w 0x158c0dc823705f2 0x30e2b28d151046 0x30a207cc2ef0399 0xc7c16785d50072)) (q (w 0x20646c68b0b033a 0x37400b403984f2 0x4fe0c6825e81ff 0x13ba073c0ab01cd) (w 0x20620a1c127008a 0x156430086191992 0x1b6c29083f90b66 0x50c33488af117e)))) (q (q (q (w 0x20445708b010496 0x14640228979102e 0xf5404d867c8287 0x1474212839d0032) (w 0x232c140847b0a42 0x92c37d89828033 0x165c580801903fe 0x69c28c80e10022)) (q (w 0x259436d81f1038a 0x22bc16788bf1266 0x2e41908bd30cd2 0x26e0a1826901c2) (w 0x2b843f3837d06d9 0x50e022880b04f2 0x18c002840b1801 0xc63d8b010b26))) (q (q (w 0x19a449981f1034e 0x50c134832117a6 0x187404d80f101c2 0xaec2dc86008137) (w 0x2a542d981a70ab2 0x24cc36d87f707f2 0x232c33488af117e 0x200424c80b90642)) (q (w 0x2c0447d824b008a 0x69c4cc41439052 0x102c66f8a950ab2 0x2c0412581431046) (w 0x114400882911f6 0x26c417861d01c2 0xc5bd813e8137 0x20bc59e8830827f))))))) (q (q (q (q (q (q (w 0x1c5c34682bb04d2 0x186409f80a503ce 0x15640ea899318ca 0x6945c18bf1034e) (w 0x26c2c882790922 0x6204dc61d008a 0x259436d81f1038a 0x19a445788bf1266)) (q (w 0x9a405c8321151e 0x16e445f8a5c8033 0xc844658a8f0cd2 0x375209fc2db0172) (w 0x1144bc88090ffe 0x228a0a1c519024e 0xda0a6c8710422 0x165400c87610932))) (q (q (w 0x3840a1814d0b26 0x228a00cc519008a 0x1cc400c4037816a 0x29d200cc8fb0136) (w 0x2d628c86a9139a 0x1d8c25a83891725 0x50e05c8dc101d2 0x1662c9805900d9)) (q (w 0x270c51d801101d2 0x6647d80190136 0x25e440487ff03d5 0x38428c8127008a) (w 0x1d8c16d81c280db 0x13d46e080e90932 0x53605c80450496 0x5340aacb010021)))) (q (q (q (w 0x38404d801900da 0x20840208980829b 0x38403680b9029a 0xd8a036c5190136) (w 0x1b9419e868f0242 0x188c01185210a12 0x75441381a707f2 0x6945f884851706)) (q (w 0x1142c882790922 0x27044ad8ab08243 0x9a4090414d8b22 0x164413c80190136) (w 0x1e2090c04500da 0x294489875b05b6 0x20840aa824b029a 0x48441287bf105e))) (q (q (w 0x1b42c8849104f2 0x6428c809b008a 0x19b4182812880db 0x149440c8aaf0dca) (w 0x9e44bc88091692 0x146404d8127008a 0x2f541fb407980da 0x25a4553838907f2)) (q (w 0x275450041218172 0x50c64d854906c6 0x2d408f812101d2 0x27c05c809b008a) (w 0x1b40aa85250496 0x146403c88eb0032 0x6fc067407981c2 0x200402080b90eb6))))) (q (q (q (q (w 0x38403c882f1042 0x146404d8127008a 0xd6c413404180da 0x554125814d014a) (w 0x6402085910922 0x20aa00cc5190136 0x1144098703006e 0xde00b85950136)) (q (w 0x38426a8aff0eb1 0x20245a485911456 0x11413c88171016 0x3a41378d768083) (w 0x20a444e886f04d2 0xdc0208b01002e 0x1b9a01bc0190136 0x14ea020c40b02e2))) (q (q (w 0x99469483d105b2 0xc945658a7d03fa 0x1f5444f82eb10b2 0x199c390869301d2) (w 0x10405c88ed0f1a 0x21bc44e882901c2 0xf7c1de85fa80db 0x1b40b0894b05d6)) (q (w 0x20a4437840b0a4a 0x270c00b85951396 0x6458080371022 0x1d6201bc0450136) (w 0x202c2c880e1036e 0x1141a68279102e 0x1144134808e80db 0x69447d87f501d2)))) (q (q (q (w 0x1a3c0e740799476 0x1d8c24f82db19d6 0x1e4036408f8172 0x1e6093809b0032) (w 0x3a40b88251011d 0x13d46e0820f03da 0x102c413408f8172 0x39c27a409f90d2)) (q (w 0x23c070809f01d2 0x49c04d801900da 0x1b601b80790496 0x83c13a882701c1) (w 0x13ac20581710eb6 0x1b441788211046 0x6404d80790496 0x64078406d806e))) (q (q (w 0xec48485b480f3 0x148c4b484690712 0x1b9c24882450472 0x29a42c5839b0696) (w 0x2b842928171076e 0xdc04d80e1008a 0x15c3a3403b80da 0x49c03580290aea)) (q (w 0x26343498a3b043a 0x23e33380298e42 0x104c07488ed0076 0x149407080791476) (w 0x11404d8ae1006e 0x23c682403b80da 0x104c0b0806b01a2 0x149401d859101ba)))))) (q (q (q (q (q (w 0x26c00c8ae1006e 0xee47d806d008a 0x16c42a58b8d14c1 0x3742058cdf152a) (w 0x26c01b803b0496 0x5c42c540198032 0x5b403180be806f 0xee00180191386)) (q (w 0xcb403583df10b1 0x23ec570841304d2 0x64022803b0c32 0xe340d3810a8077) (w 0x9044998d950576 0x5bc27a8669059e 0x9a43b580ab17c2 0x188c0748c3b0b26))) (q (q (w 0x6940b688fb15c2 0x11401d89c31476 0x14242ab406d8032 0xb3c1208389071a) (w 0x295c27a82df0922 0x3a405c8427047a 0x2b8431182691876 0xec0228a3b034a)) (q (w 0x1b426580e11386 0x276a01dc8fb0032 0x2c5c02281a502ee 0xee00c803b00db) (w 0x3a402cc05902d9 0x1e4196802880f3 0x187451d88ed0cce 0x104c0228ae111f6)))) (q (q (q (w 0xec00c89c30a4a 0x38426580588053 0x28ec47d80e90052 0xec00c861d1386) (w 0xabc37a8cf28053 0x2a458b8b0102da 0x69c12c40598aba 0xfe43ff8c730182)) (q (w 0x18741678d531852 0x164396824b070e 0x49c022839101c2 0x640148b170076) (w 0xa617688228033 0x6a423f841b0a5d 0xda41248ae88077 0x24c06e4059826e))) (q (q (w 0xea03cc9c30032 0x56c3b4403b8106 0x18c00285930fe2 0x4e402680310fea) (w 0x1e400189c3008a 0x1e40d2803b0032 0x21a2002c019026e 0x258436b403b962a)) (q (w 0x16416788df1636 0xc405c81270076 0x11409c8269009a 0x270c00c81270052) (w 0xd64223403b800a 0xbcc1788c3105ee 0x49c1a6803b00b2 0x4ba01dc9c30032))))) (q (q (q (q (w 0x124436b86cb0cda 0x4e402680310172 0x4dc1db406381d2 0x135430884ae811f) (w 0x4dc031852d011e 0x11409c804d0062 0x1ce40a0875a8127 0x1404981028137)) (q (w 0xec4e180570136 0xcb445b40938032 0x23c02f409f8e82 0x26c049809f00c6) (w 0x270c002803b00ae 0x1600c8045024e 0xee58080d31395 0x4c43c940638032))) (q (q (w 0x6f45da833f0ab2 0x77c67184470046 0x1a4c50e830101b2 0x33ac0e486890e32) (w 0xd9c53182cf062e 0x9a4031824b00b2 0x4e405c8137024e 0x640268031008a)) (q (w 0x640938029000a 0x2e9c23f852e8053 0x4dc049c2510816 0xddc0748050813f) (w 0x14bc248825b09aa 0x49c205892309d6 0x13401880b9026e 0x6404f80450272)))) (q (q (q (w 0x13aa018c029000a 0x4dc04d805184b6 0x6400280290062 0xa6069887a800b) (w 0x92c2c58057143d 0x4dc093807900c6 0x164c3a440318032 0x1ac34b813b00c7)) (q (w 0x5440a08cf080f3 0x26e09b839b0676 0x1b9c20085230429 0x91404d8365065a) (w 0x15c03c8037011e 0x187400c804d026e 0xde00280311386 0x96c2548b010d2d))) (q (q (w 0x944275852f174e 0xdc00c81370816 0x157413340318062 0x92c2c583671b32) (w 0x6409b80310a4a 0x21ea002c037000a 0xbdc67840118022 0x1641a682f305e2)) (q (w 0x260c00b4019824e 0xa7c0b080408063 0x2c04008403782e2 0x29c1b2405780ca) (w 0x15740de83ab05e2 0x11c3d440599792 0x144d14047800a 0x1564025406598d6)))))))) (q (q (q (q (q (q (q (w 0x69404b80e11406 0x92c5008525034e 0x443a982db1602 0x8c00285150f3e) (w 0x12e008825300ca 0x156451c81d70f4d 0x4cc3a9811f05b6 0x19402587b50f66)) (q (w 0x1e600280111602 0x144c48681a70055 0x3841fc82cf18e6 0xe1c3968c290c3a) (w 0x92c03c806d0722 0x19402580111602 0x1da2015c04700ae 0x269a023c89d0066))) (q (q (w 0x6bc00b404b831a 0x1e60dd801680af 0x7ca047c22d002d 0x87412e4097843a) (w 0x27e11580168137 0x5a02ec05d002d 0x8744ec40b5844a 0x30610e8b66817f)) (q (w 0x2cba067c21d1759 0x8745c240d3843a 0x37660e801681b3 0x5a073cb55002d) (w 0x2fac00b40f1888e 0x47e22580168207 0x5a090cce5002d 0x8744ed41279ab6)))) (q (q (q (w 0x4be62f80168253 0x5a098ca95002d 0x319400b41419876 0x54626380168287) (w 0x5a0aac4f3002d 0xe5c00b415b8772 0x5b620b801682c3 0x5a0b7cce1002d)) (q (w 0x95400b41718a1e 0x5e610e8a4e82ef 0x5a0c1c21d1325 0xd7400b41858c1e) (w 0x6a614580168327 0x5a0d7c21d0a51 0x6c400b41498292 0x5ce0b980168363))) (q (q (w 0x5a0dbcc67002d 0x37c00b41b98e22 0x6760ce801681bf 0x5a086c10d002d) (w 0x1e4400b41bb9612 0x6fe3b68016837b 0x5a0e1c335002d 0x54c00b41c583f6)) (q (w 0x72617c801682a7 0x5a0e5cce3002d 0x87401d406780ce 0x3e607c80168077) (w 0x5a0c5c18b002d 0x6400b41cd8776 0x22e04580168033 0x5a01cc039002d))))) (q (q (q (q (w 0x2cdc00b40c38186 0x1ea40348dca802f 0x1c6430241cf800a 0x52e28b814a83af) (w 0x3fc0a581cf0055 0xae015803b0056 0x52e01580451021 0xac00289270f39)) (q (w 0x1622015c14b008a 0x2a41d5414b9686 0x1e92054c55d0dea 0x28ac50183e10682) (w 0x152c03d875314c2 0x4c42ac855f034e 0x102c50885b10b66 0xac00287ad0b2e))) (q (q (w 0x4c600287b300ca 0x227444f86fd0f19 0x165c01b886f1052 0x5ac08c82510126) (w 0x24e01580650262 0x5ac20582270dcd 0xac09880930c3a 0x1b4054409380ca)) (q (w 0x1940498b17055e 0x2d3c3ce402b8056 0x16022802b000a 0xae24c81910fed) (w 0x19609b84590091 0xfb2049c00504d9 0x1edc41b406580ca 0x2a63d080b91072)))) (q (q (q (w 0x286a098c0550535 0x2c6a0c8c2d5015e 0x21620e7c35312ba 0x126411041db8172) (w 0xae20efc7b30f52 0xe643d441e192c2 0x109c4ba41e3800a 0x7a626d8bd883cf)) (q (w 0x1e320f5c00500c9 0x27d2066c769019a 0x1da20f6c005004a 0x1452641ef815e) (w 0x268c4a08a8683e7 0x7cc47d82690232 0x7ee28b829a83ef 0x73600180850399))) (q (q (w 0x7f601485930bc1 0x7f44d180650049 0x36fc0fb4201800a 0xa2102c52503ef) (w 0x140fd40298b26 0x816102841283f7 0xb540558bd11475 0x4643b4861d0f5a)) (q (w 0x23ec0f982050b26 0x73411140ab83ee 0x2ac10281f30ed6 0x7cc08c87ae83e7) (w 0x181a055cdbf0156 0x1fc43b480470296 0x2aa023c2b1004e 0x2ae6df81190402)))))) (q (q (q (q (q (w 0x52e00280250425 0x7ce002883d0b2e 0x1401281190f3d 0xe7418d857283ef) (w 0x148418083570c0e 0x1a4c34e870f02d2 0x255c2bc86c91252 0xc2c144868d0d12)) (q (w 0x6140d38bf5024a 0x2ac011859b021a 0x1eb43cb848b04d2 0x6940d080270266) (w 0xac40fb87b303e6 0x1401286190f4e 0xfe42c287e0821b 0x5a4290802b0712))) (q (q (w 0x1a74351896b1252 0x1864086822f06ae 0x4cc013806911f2 0x1ea424587b30342) (w 0x7cc00280250562 0x4640fb81a50156 0x1ffc3aa86a68057 0x68424d84910ea6)) (q (w 0x69405581f30816 0xac4245802b03ee 0x43600280250f66 0x2ac086813704a1) (w 0xae29281190056 0xac00280250e69 0x6840f78026821b 0x149415881a500ea)))) (q (q (q (w 0x2274099889d13fa 0x142cb89c91052 0x11a03ac02b03e6 0x25ac45f85850ace) (w 0x1a74350897312ae 0x76424d80cd0922 0x20a4128840b02ca 0xac0f982d70b2e)) (q (w 0x323c0558075021a 0xf94233402b8056 0x6bc2c28c2d03a6 0x15742a881791646) (w 0x2e241678cfe80eb 0x15441d581a70bde 0x157401181a50282 0x2bc0f08a64819b))) (q (q (w 0x1d8a086c8230eb6 0x334461868d1a32 0x16141f28027021a 0xb3c30c85031176) (w 0x2c2c67f8491075a 0x69c1c483ab0bde 0x154403a854f02c2 0x157401182b1034a)) (q (w 0x8e29280ab0056 0x1574208834901dd 0x2ac15880050046 0x2641d040238056) (w 0x94c3cf402b883a 0x33600280251052 0x1542077c1190f69 0xc040d3844f068a))))) (q (q (q (q (w 0x255c34888bf1712 0x945dc869d0d42 0xc7c13481a5000a 0x43408c848a821b) (w 0x3bc00280250562 0x7cc00280250046 0x4cc0d5410d819a 0x272444f889d13fa)) (q (w 0x7cc066810d0b2e 0x23e2066c023000a 0x7ec136412580d2 0x3340b0c03b0283) (w 0x8c07740cd800a 0x1e9a077c005004a 0x1ea409981c70c3a 0x94158848b0f66))) (q (q (w 0x7dc07780cd000a 0x1da077c1190296 0x22744fe8133038e 0x272441e8829113e) (w 0x1401180ef0b2e 0x3360028161019a 0xe4c01380330ea5 0x1a74071896b0712)) (q (w 0x1e843da8bb90c3a 0x8c158848b0f66 0x33400280250156 0xce08c81f7021a) (w 0xdf410d847f007d 0x20a4002883d0156 0x38a077c023113e 0x3bc023861d0726)))) (q (q (q (w 0x156c4ab896b117e 0x27f4205869d0d42 0x20f41b887ad113a 0x9415880330b2e) (w 0x8c066837d000a 0x13443640338156 0x3341be8033026e 0x134a019c0ab0046)) (q (w 0x1084480804787e2 0x1dfc07a89eb022e 0x69c0c383890a82 0x153c04186f10006) (w 0x9a40548bc30376 0x20e4422855d034a 0xe4401387a10172 0x1e426740a98562))) (q (q (w 0xfe4696801e819b 0xe4401384db1a7a 0x3bc30e883681df 0x1e8441c80b90152) (w 0x8c002881b108a 0xcc1588391004e 0x10e402340a98156 0x45c1ee8901008f)) (q (w 0x130400180fb0f82 0x153c1588391004e 0x69404185410aba 0x3be05580330046) (w 0x109c62385771501 0x794410849109b6 0x208c3cf80b901de 0x9c01188291062))))))) (q (q (q (q (q (q (w 0x2f0c0d382b10722 0x15740d2854f0712 0x862077c0ab0066 0x11bc6148bfb1b32) (w 0x1244585819d0c96 0x1b2457a847b01ae 0x2e40f8868d0cd6 0x153c1c48bc3034e)) (q (w 0x110a07dc55d034a 0xab454b4047808e 0x1ad407a8046821b 0x1ed40f487a70006) (w 0x9c07780fb0f52 0x153c05480cd0722 0x43404185410aba 0x8c01981a51786))) (q (q (w 0x2c82066c2b10156 0x20c4411877d09d2 0x8c06380330156 0x2e404340ef800a) (w 0x21e44187b50f2a 0x2f6207dc1db0ea1 0x3ec3d4877309d2 0x3bc13480870322)) (q (w 0xe440138023019a 0x2a415880ab0066 0x6340c38bc2810f 0x7c5f28900819b) (w 0x6642a640fb8aba 0xac410a807305ea 0x5ec01980230156 0x376c3d44073800a)))) (q (q (q (w 0x22bc494861d0622 0x3bc1a9869d0d46 0x144c1678073018e 0x17a4232846919fe) (w 0x3ec20284430cc2 0x1a401380a9010e 0x8c15880050722 0x1ce08c80ab0066)) (q (w 0x14034811911f1 0x69403b407380e6 0x20f4414889f03d2 0x165c4e4803b0252) (w 0x8c158800500e6 0x102201dc0ab0066 0x35c16786a512d2 0x11ec0918cff0d96))) (q (q (w 0x144c0c685eb014e 0x5cc08c805d0756 0x9c68080050532 0x4dc1178cab0722) (w 0x1bc295849115d6 0xe2466f8c5d0a5e 0x6942ae846b14c2 0xec205810d1786)) (q (w 0xcc05582b10046 0xb542ea86fe80e7 0x20a43b48cff063e 0x165c05f8b05107a) (w 0x15f409b806f00e6 0x337c5958c5d0a5e 0x8c0028d010816 0xec05580330aba))))) (q (q (q (q (w 0x1ea4563813c8047 0x943d787b30f42 0x8c5704033800a 0xce08c80328077) (w 0x25143e880a3001d 0x17403481810f9e 0x3b45e7806a801f 0x30c0e484dd01e2)) (q (w 0x3e402180e90eee 0x19c60f8d2f0c16 0x109c6e188fb1346 0x2e0c08d810b01c2) (w 0x307c01981a50106 0x2b448f40678076 0x164c18f8c150ed2 0x23ec31181cd0826))) (q (q (w 0x2e0c07080691346 0x307c0218067034a 0x19e08c80050076 0x22bc34e8bb90825) (w 0x172c16780a5025a 0x78c007827f076a 0x10c33b88fb00d2 0xcc03385250c3a)) (q (w 0x492007c1190076 0x5040074033800a 0x944d1400f800a 0x5d42984067800a) (w 0xfcc0c5860d082a 0x62469f806900ba 0xec3c48005034a 0x1ce00780670036)))) (q (q (q (w 0x9fc06582cf0769 0x21dc3a78945047e 0x247a03bc043114a 0x1d0413f823f0372) (w 0x13c18f88710f9e 0x1744d1804300ee 0x187429288fb00d2 0x3c03384cb00e6)) (q (w 0x80408c803b0f12 0x1c01c400f8232 0x9459d403984f2 0x14401800f0072) (w 0x2afa01cc0231002 0x277424884d51456 0xee3da831f0356 0x62c18f82cf0059))) (q (q (w 0x186400187b503da 0x34fc2ac87890086 0x1e7c3d98039034a 0x237a016c005004a) (w 0x6f406f8b3902ba 0x2e545c18043001e 0x1401287b3183e 0x13e01c818907e6)) (q (w 0xb3c02781ed0075 0x1e24021800f0316 0x1e7c3d98039034a 0x4640168005004a) (w 0x6945e1402d80ba 0x307c007802d0077 0xe24071402d8072 0x2d34557847b0f52)))))) (q (q (q (q (q (w 0x1ad413f85cb014a 0x1ecc53582cf0086 0x17429287b50f4e 0x1a74351896b1252) (w 0x10c3cf87b51772 0x3843c48a6b059e 0x94292861d0116 0xe4007802d000a)) (q (w 0xfcc4fc402d8232 0x15745e18ced079a 0xe460f8a6b005a 0x1ec297402d801e) (w 0x4641f980330073 0x307c0d28189172a 0x4e409b8005004a 0xea027c023005a))) (q (q (w 0x4e4007804f183e 0xe201dc023005a 0x4dc019840b06fa 0xec00280250a4a) (w 0x3e08c800f005a 0x3c08c80650065 0x1cd4007c005005a 0x2d7a012c005004a)) (q (w 0x3a016c6ab12d6 0xce01188110b2e 0x35ea01ccdbf001d 0x6aa01dc00f000a) (w 0x165c414889f11ca 0x3c09986190076 0x2ce2027c00f191e 0x169427885a9059e)))) (q (q (q (w 0x2fc424782dd029a 0x1a9a033c393018a 0xfe40fc83fd005a 0xd7c3a38769035a) (w 0x135c3c6805b054a 0x38401a842709ba 0x19fc0d2800f00ce 0xec01c8133004a)) (q (w 0x21bc3ea88850066 0x323c0078597009e 0xb600789c9001e 0x87c03e404f8c3a) (w 0x71c37282310466 0x227c28e831f14b2 0x2214414886f1b36 0x3c0998d7b0046))) (q (q (w 0x3c2928597000a 0x2724647804f005a 0x16c608402d801e 0x3a027c0c50226) (w 0xfc58240678e4e 0x102c007861908c2 0xb401c80670076 0x34417180e2807f)) (q (w 0x120437640738726 0xe242cb886f0ed2 0x38425d83810fc2 0x126c2488a2d00e6) (w 0x102c01d803f0c46 0xee016800f0072 0x1c8c46d854b1445 0x16c3a382a5046a))))) (q (q (q (q (w 0x4541de8a6100aa 0x21bc175878d113e 0x156c3938d7b0b2e 0x102c30e837d00c2) (w 0xcc01d85250072 0xb4012800f000a 0xa92016c00f191e 0x1840298c8900b6)) (q (w 0x188c391403b826e 0x140c23f82a50a96 0x14bc592805b0366 0x102c491825106fa) (w 0x4e4030803b0072 0x14012802d026e 0x151431c40258046 0x14242c389f9176a))) (q (q (w 0x6945e18b07005b 0x2ef430c8a2d0a06 0x48a01dc55d000e 0x27e465583ab014e) (w 0x13a43c680f5008e 0x272441e889f17b2 0x61c2a080670b2e 0x2f0c58380830a9e)) (q (w 0x157433b8003034a 0xcc01c800f0076 0x21ba01fc005004a 0x19e03385970346) (w 0x94002803b007e 0xfe01c800f0066 0x1874002852500cd 0x1cd4007803f0066)))) (q (q (q (w 0x1bc04d403f801e 0x14440d28ddf0962 0x15746808a970076 0xee0078033000a) (w 0xe401f840b004a 0x2b142e182b280cf 0x19c68086d90756 0xe401f80250066)) (q (w 0xfc0f58093007f 0x314558403f804a 0x69460684f080cf 0xb2027c04f00ce) (w 0x2f0c5838bbd0a06 0x186451681a50aba 0xcc01c80070a4a 0x27e404d4007804a))) (q (q (w 0x150402380550832 0x1d5c0418c4d030e 0x188c0018bc3160e 0x19dc0078005034a) (w 0x9401f80390066 0x16c0664003800e 0xe4019803f0cee 0x27ec3bf402d804a)) (q (w 0x206c41e8845106e 0x193407580c706a6 0x11a437280910d4a 0x110c188843b0cc2) (w 0xb3c177850913f2 0x2ec33d872304fe 0x1b641c880e1005a 0x1400380030c3a))))))))) (q (q (q (q (q (q (q (w 0xcc01f8039001e 0xe00789c9004a 0x94001840b0075 0x170c5e140078072) (w 0x2fc04d8cff03a2 0x1c00f85031ae2 0x102c2ae8d01152e 0x14001801b0072)) (q (w 0xe01f8025001e 0x322402d805502bd 0x1e09b806100a6 0x102c1288c5d0961) (w 0x4dc09c80070072 0x14012803f0006 0xac1e440038046 0x1e17e8002800b))) (q (q (w 0x62007c06914a5 0x9dc0014019828a 0x7e19780028037 0xa011c3370005) (w 0x4140014025820e 0xb608080028057 0xa019c30f0005 0xc4c001403981ee)) (q (w 0xfe07e80028077 0xa023c3330005 0x186c001405381e6 0x1be18a800280cf) (w 0xa03bc6210005 0x394001407b861a 0x20e198800280fb 0xa043c27b0005)))) (q (q (q (w 0xce4001408b8612 0x24e4d880028123 0xa051c3c50005 0x2efc00140a997e6) (w 0x2b660180028157 0xa05fc1030005 0x47c00140c3999a 0x32e1358002818f)) (q (w 0xa066c1210005 0x25400140d19412 0x37e0978002812b 0xa070c37f0005) (w 0x18f400140e382aa 0xbe017800281cb 0xa074c2570005 0x5b400140eb84fa))) (q (q (w 0x3be61b800281db 0xa078c1930005 0x1c00040a18142 0x3ce5d580028003) (w 0xa07ac1a90005 0x52400140f78526 0x3ee0d8800281f3 0xa07ec1b70005)) (q (w 0x1c0e240038386 0x3e087800e800f 0x1e003801901fd 0x66177805701d1) (w 0x2fdc25e82d706a1 0x34c4508822f01ba 0x1e00388f880af 0x310c0a880c70061))))) (q (q (q (q (w 0x14c0cb40c79422 0xba407440dd8072 0x6403e809f08be 0x42bb85c08203) (w 0x2dc14b83bf098a 0x1b3439587210166 0x1b6c36e8dd30d4a 0xd52000c4270dca)) (q (w 0x66c3bd88190656 0x148c37340b39006 0x13409b8049076e 0x1205bc3ed0093) (w 0x5c22f4005826e 0x31a00bc07d01ee 0x24413040c7962e 0x2c439f40f781c6))) (q (q (w 0x164c0088a4c8163 0x9c57087f502fe 0x21401481a508a2 0x104c0ff8d788053) (w 0x19c07f82e71476 0x40e0d28451004e 0x1b1c26d80670825 0x29340bf887d02ce)) (q (w 0x2b843fa82e71476 0x69422880270206 0x1ac02382708207 0x40c0fe80ff001e) (w 0x4fc3b4400f8052 0x3e44ce85930fe2 0x694228802715c2 0x2fa2014c00f0026)))) (q (q (q (w 0x1ec1b28367016a 0x1dc05b407b826e 0x3c014807b016b 0x1e2407e400f834a) (w 0x3e051800f0053 0x1ee00f80830a11 0x1a744ab89171345 0x27415382d7004e)) (q (w 0x5dc64881a701f6 0x24401185088107 0x1ec526808302a6 0xc5c0bb8ae11922) (w 0x3e007806f0196 0x164c0428d7910e1 0x20e07f801103fe 0x4c2c98c7b151d))) (q (q (w 0xb9c20980290106 0x11440138ae11346 0x694033800f04c6 0x4dc10340838146) (w 0x20e007808b0106 0x21651d81e715c1 0x175c0b3870903ad 0x2934209817f05ae)) (q (w 0x77c57087f505ce 0x22e0d28451004e 0xc9c38386e916f9 0x1f5444281cf0e12) (w 0x104c2c982d70bae 0x1fd44d182e7149a 0x19c045801315c2 0x9c00d845f0382)))))) (q (q (q (q (q (w 0x1f413184510052 0xa60d28083001e 0x20c01480b50249 0x35e451d40298146) (w 0x1f624c82e70826 0x18fc041c05d0095 0x275405f408b834a 0x72c045801b001a)) (q (w 0x24ea045c00f0052 0x20644048737047e 0x5fc405409d9006 0xb1205bc83910fa) (w 0x1a740588a4d047e 0xaec34489570e02 0x114401389a30172 0x2743bd40b1834a))) (q (q (w 0x2dc00980b10336 0x6c2fa806900fa 0x32440d382bd0106 0x9c033807702ee) (w 0x98c3c480fb08a2 0x6940458029001e 0x22c05a81fc801f 0x2e0a007c0a3001e)) (q (w 0x27c6414013813e 0x694010870b0b62 0x492014c00f0043 0x1f609b8003000a) (w 0x534052820315b5 0x124413c807b0816 0x16445c18485104e 0x6940ad80fb0726)))) (q (q (q (w 0x20e078800280f7 0x2e4117891f17ed 0x24407180d10046 0x7d2045c31701ca) (w 0x1dfc41b809309c6 0x53c04ec077108a 0x33241f440b18172 0x200c40c88090ef6)) (q (w 0x1dca058c0770162 0x1e9c3da89f513be 0x3ea05ac7a10916 0x9c04580b50162) (w 0x1dc18b808300f6 0x3c0ad806700de 0x49c403407b8052 0x3c0ad8a110106))) (q (q (w 0x2bb40a640838052 0x1214413805d0816 0x1ec03b81a50286 0x126446540b7801e) (w 0x200c41c80930172 0x38e16b82588127 0x202c55784db0001 0x2064404800192f2)) (q (w 0x24c07187bb1022 0x80c12c4093804e 0x23c0d380930336 0x24e07d802702e2) (w 0x63dd8001004d 0x24e049801b02dd 0x1e743d389f51521 0x24e07d80270126))))) (q (q (q (q (w 0x27640180b90139 0x254405c82d7151d 0x2d2071c0b1013a 0x1e843da87730656) (w 0x3ec04980e3016b 0x1dc05b802704c6 0x3c033807b0106 0x28c007807d0052)) (q (w 0x109c2718a0c801f 0x9c3ff84131476 0x1ee4c6836a8053 0x2bd433384131476) (w 0x1ac01489a280fb 0x268c03e8ae08053 0x1d82041c06700d6 0x19a40b1898d0016))) (q (q (w 0x2e57a80b90cce 0x206440480011005 0x9c4e6800b1022 0x2e01d800e8003) (w 0x1e2437c85930dc5 0x3c01580250077 0x14c01c803a8127 0x35c22880270106)) (q (w 0xee04981a5001e 0x12e02980390095 0x3340cb819500ad 0x1e2406b802b004a) (w 0x202403d877a804b 0x4ac12c86671032 0x138c20589e48057 0x1ed44fa87730142)))) (q (q (q (w 0xc4167802b0f4e 0xb5c34e80b28063 0x2c404e88af069e 0x3ec095802b0002) (w 0xcc01880b5004e 0x37c0d3808d004e 0x1e2406b808f01ce 0xec07d8067004a)) (q (w 0xd42000c00f0016 0xae013809d0406 0x1ed43b9893b0f41 0x121406e802b0f4e) (w 0x8bc50880bd00ae 0x3ec01280670002 0xec00780d70f12 0x1be2000c1a50016))) (q (q (w 0x18c34b40258b26 0x1ac4d1813b00d2 0x3c00087890096 0xc600288f88057) (w 0x55c04c805301cd 0xac00180050062 0x2c0078001026e 0x2fa453540018146)) (q (w 0xe00080cb183e 0x169403840058042 0x26dc2a889f50b52 0xc405282cf0196) (w 0x8bc04c85cb076a 0x1404780ed01f2 0x19c60f8043008a 0x605180010006))))))) (q (q (q (q (q (q (w 0x268a001c2c1051d 0x27c2ab8389010a 0x69403b8013004e 0x268c06d807c800b) (w 0x2e5708a3b00d6 0x1409b80170101 0x32416e40058002 0x4e023808a801f)) (q (w 0x5dc1a3805d0329 0x65a00bc0050196 0x2ac200bc01700ba 0x24403780a9050a) (w 0x861c98159001a 0x69c57082e70b4d 0xe24042402b811e 0x268c015807f0aae))) (q (q (w 0x5dc009806f04c6 0x40108027034a 0x4e00b8077000a 0x28ec0358d850dc9) (w 0x2bec15f40218a3a 0x2fc4d180211106 0x164460689cd0922 0x69400080670996)) (q (w 0xac00580268057 0x140d28177001a 0x5c03b801300ce 0x268c01082be8017) (w 0x403384cb139a 0xaac30984910006 0x8c00f82a90546 0x2c00d806f062e)))) (q (q (q (w 0x1dc0028001002e 0xe4012802e8007 0x3a002c00300a6 0x1dc0028029011a) (w 0xe00180d700ce 0x1c032832d00bd 0x3cc001800100d2 0x2f420c40038146)) (q (w 0x28c0d280e10756 0xa8414e8cfe800b 0x9c38d80d4800f 0x3741c8810d0816) (w 0x1244003806f01ae 0x2fec063822f033a 0x1e4002819f014e 0x1d5c05681bf0712))) (q (q (w 0x28c2ae81a500ee 0xe00080670006 0x1607a816f0599 0x247a003c003183e) (w 0x3dc06884fb041a 0x3ac03783170122 0x10c0228007014a 0x40400c808f045e)) (q (w 0x460f80e905d2 0x29400240078006 0x1c1f689a3136e 0x8bc1678043008a) (w 0x40748101011e 0xb0a002c003183e 0x13ec0a3400786a2 0x114029800704da))))) (q (q (q (q (w 0x23c11782cf0086 0x3a400280d70202 0x1e0018c1f0002 0x112407a80770211) (w 0xf400383ed06a2 0x10c022800501ae 0x404047822f059e 0xc60f800101d2)) (q (w 0x1405e83aa800b 0x3a41748101011e 0x40018c1f0032 0xe6df80018232) (w 0x2e0c5f881d50305 0x20f44fe85a2800b 0x19c00181290b2e 0x69400280270172))) (q (q (w 0x165c00840078002 0x35dc09f889c8017 0x11fc51584910b2e 0x19c094800b06fa) (w 0x40d28005004e 0x1e32006c003000e 0x263444f886f1a8a 0xdc19086670b2e)) (q (w 0x9c003800d0016 0x400181a5000a 0x2d44000873500ce 0x6d407440078002) (w 0x198c505400d85de 0xba41d587691a02 0x361c8885f001a 0x1bac24883950b89)))) (q (q (q (w 0x109c2ae800d1b1a 0x1dc437839110be 0x19c00085970006 0x1cc4e4400d800e) (w 0x180438b8929155e 0x175c43785590922 0x227c0c78bf10b22 0x19c0d2889d107a)) (q (w 0x165c0068007008a 0x282a003c0030002 0x1dc43787690fe2 0x165c003889d10be) (w 0x439a8001001a 0x4440778ae8800f 0x3e1368006801b 0x14bc1f684f70091))) (q (q (w 0x2e5c207800f00ca 0x3e0018007026e 0x4dc02680590081 0x144297811d00be) (w 0xc007800d0816 0x439a8007026e 0x16c0278c08800f 0x1d4094400d8cee)) (q (w 0x242c037400f8002 0x40d280d88023 0xd403b886e8027 0x27f444e8499002a) (w 0x272440887d5001e 0xc0098027034a 0x30a001c0010b2e 0x295417d817d012e)))))) (q (q (q (q (w 0x1ccc0558095036a 0x31402d813500aa 0x361588001001a 0x19c6cd8c510069) (w 0x1dc3ea885f10de 0x1c001800d1392 0x1c03080010b2e 0xfc01686f88007)) (q (w 0x165c0018061000e 0x1c09880070002 0xc00580008007 0x69400280008007) (w 0x1a843f881dc800b 0x4a40578089113a 0x20f43b487471022 0x9c03385971b7e))) (q (q (w 0x1540d28001000a 0x2b1404d4005800e 0x46df8d531a02 0x1c0018055034a) (w 0xbec04b80108017 0x2ac16381b514aa 0x12e400480870176 0x1c00080050016)) (q (w 0x140308006800b 0x2602a8006800b 0x7402280d90001 0x69400180071452) (w 0xfcc30685308017 0x1abc06980cf0182 0x5ac0338001008a 0x6940368003000e)))) (q (q (w 0x1b9c2058dbe801b 0x240058077001a 0x28a400e816b0002 0xe0028003000e) (w 0xb4000806119ed 0x28c0038003007e 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h59 h61 h71 h76 h95 h97 h103 h111 h115 h117 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522864 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4034,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1088 18),(R Z2034 u39 39),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4139,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1282,Z2205,Z3553⟩,⟨Z658,(R (R Z1469 u31 31) u61 61),Z2365,Z3835⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),Z2762,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4055,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u55 Z1136 55),Z2064,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4162,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,(R u82 Z1323 82),Z2236,Z3616⟩,⟨Z721,Z1507,(R (R Z2460 u47 47) u64 64),Z3874⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),(R u55 Z2869 55),Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4076,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1210,Z2106,Z3323⟩,⟨Z555,Z1375,Z2276,Z3706⟩,⟨Z782,Z1541,(R u98 (R u82 Z2583 82) 98),Z3908⟩,⟨Z970,(R Z1875 u39 39),(R (R Z2938 u59 59) u61 61),Z3986⟩⟩,⟨⟨⟨(R u103 (R u71 Z344 71) 103),Z4120,(R u103 (R u71 Z344 71) 103),(R u103 (R u71 Z344 71) 103)⟩,Z1234,(R u98 Z2151 98),Z3452⟩,⟨Z630,Z1412,Z2338,Z3762⟩,⟨Z805,(R Z1653 u95 95),(R u115 Z2680 115),(R Z3929 u76 76)⟩,⟨Z1025,(R u98 Z1937 98),Z2989,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4040,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1107 82),(R u103 Z2043 103),Z3111⟩,⟨⟨(R u65 Z447 65),Z4145,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,(R (R Z2219 u111 111) u123 123),Z3574⟩,⟨Z666,Z1478,Z2370,Z3848⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,Z2795,Z3953⟩⟩,⟨⟨⟨Z146,(R Z4060 u117 117),Z146,Z146⟩,(R u71 Z1161 71),Z2077,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z517,Z4166,Z517,Z517⟩,(R u82 Z1331 82),Z2252,Z3632⟩,⟨(R (R Z747 u31 31) u47 47),Z1515,Z2479,Z3879⟩,⟨Z922,(R u34 Z1815 34),Z2904,Z3972⟩⟩,⟨⟨⟨Z288,Z4083,Z288,Z288⟩,Z1216,(R Z2115 u97 97),Z3333⟩,⟨(R Z559 u76 76),(R Z1391 u123 123),(R (R Z2300 u47 47) u61 61),Z3722⟩,⟨Z786,Z1548,(R u115 Z2624 115),Z3914⟩,⟨(R u18 Z981 18),(R (R Z1903 u97 97) u117 117),Z2946,Z3995⟩⟩,⟨⟨⟨Z353,Z4124,Z353,Z353⟩,Z1248,(R u98 Z2158 98),Z3463⟩,⟨Z634,Z1424,Z2345,Z3774⟩,⟨Z812,(R (R Z1657 u95 95) u128 128),Z2691,(R (R Z3935 u76 76) u117 117)⟩,⟨Z1043,(R u98 Z1944 98),Z2994,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4045 u117 117),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1114 82),Z2051,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,(R u18 Z1297 18),Z2223,Z3589⟩,⟨Z674,(R u125 Z1491 125),Z2377,Z3859⟩,⟨(R u18 (R Z900 u2 2) 18),(R u115 Z1780 115),(R Z2804 u117 117),Z3958⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4064,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1184,Z2089,(R u125 Z3211 125)⟩,⟨Z524,Z1341,Z2261,Z3639⟩,⟨(R u71 Z755 71),Z1528,(R (R Z2486 u111 111) u128 128),Z3897⟩,⟨(R u115 Z950 115),(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128),Z3978⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4097,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1223,(R u34 Z2125 34),Z3375⟩,⟨(R Z563 u76 76),Z1395,(R u125 Z2322 125),Z3737⟩,⟨Z790,(R (R Z1628 u31 31) u64 64),(R (R (R u115 Z2642 115) u119 119) u123 123),(R Z3918 u76 76)⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),Z2958,Z4000⟩⟩,⟨⟨⟨Z395,Z4129,Z395,Z395⟩,Z1262,Z2166,Z3489⟩,⟨Z648,Z1433,Z2356,Z3813⟩,⟨Z819,(R u34 (R u1 Z1668 1) 34),(R u55 Z2704 55),(R Z3939 u76 76)⟩,⟨Z1063,(R u103 Z1985 103),Z3007,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1121 82),Z2055,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R Z484 u2 2),(R Z4158 u117 117),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1306 18),Z2229,Z3601⟩,⟨Z717,Z1501,Z2435,Z3864⟩,⟨(R u82 Z906 82),(R u115 Z1792 115),(R u55 (R (R Z2829 u39 39) u51 51) 55),Z3962⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4070,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1192,Z2097,(R Z3229 u128 128)⟩,⟨Z531,(R (R Z1366 u31 31) u59 59),(R Z2272 u76 76),Z3651⟩,⟨Z778,Z1534,(R u34 (R u18 Z2557 18) 34),Z3902⟩,⟨(R u115 Z961 115),(R u98 Z1841 98),Z2922,Z3982⟩⟩,⟨⟨⟨(R u71 Z340 71),Z4115,(R u71 Z340 71),(R u71 Z340 71)⟩,Z1227,(R u34 Z2135 34),Z3432⟩,⟨Z621,Z1403,Z2331,Z3756⟩,⟨Z794,Z1643,Z2647,(R Z3923 u76 76)⟩,⟨(R u82 Z1009 82),(R u34 Z1918 34),Z2968,Z4010⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4134,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1271,(R (R Z2193 u47 47) u59 59),Z3498⟩,⟨Z653,(R Z1444 u76 76),Z2361,Z3818⟩,⟨Z827,(R u34 (R Z1729 u2 2) 34),(R u55 Z2713 55),Z3943⟩,⟨(R u18 Z1081 18),Z2011,Z3016,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4035,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1094 18),(R u103 Z2039 103),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4140,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1283,Z2211,Z3559⟩,⟨Z659,(R (R Z1470 u31 31) u61 61),Z2367,Z3837⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),Z2776,Z3950⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4056,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u55 Z1142 55),Z2065,(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4163,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R u82 Z1325 82),Z2241,Z3618⟩,⟨Z722,Z1509,Z2472,Z3875⟩,⟨(R u82 Z914 82),(R u34 Z1810 34),Z2897,Z3967⟩⟩,⟨⟨⟨Z262,Z4077,Z262,Z262⟩,Z1212,(R Z2111 u97 97),Z3324⟩,⟨Z556,Z1381,Z2285,Z3716⟩,⟨Z783,Z1542,(R u98 (R u82 Z2586 82) 98),Z3909⟩,⟨(R u18 Z971 18),(R u103 Z1880 103),(R u125 Z2943 125),Z3988⟩⟩,⟨⟨⟨(R u103 (R u71 Z345 71) 103),Z4121,(R u103 (R u71 Z345 71) 103),(R u103 (R u71 Z345 71) 103)⟩,Z1235,(R u98 Z2152 98),Z3458⟩,⟨Z631,Z1413,Z2339,Z3763⟩,⟨Z806,(R (R Z1654 u95 95) u128 128),(R u115 Z2681 115),(R Z3930 u76 76)⟩,⟨Z1032,(R u98 Z1938 98),Z2990,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4041,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1108 82),(R u103 Z2045 103),Z3112⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1290 18),(R Z2220 u123 123),Z3575⟩,⟨Z669,(R u125 Z1480 125),Z2371,Z3849⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1769 u39 39) u51 51),Z2799,Z3954⟩⟩,⟨⟨⟨Z158,Z4061,Z158,Z158⟩,(R u71 Z1167 71),Z2080,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z518,Z4167,Z518,Z518⟩,(R u82 Z1332 82),Z2254,Z3633⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),Z1516,(R (R Z2482 u111 111) u128 128),Z3881⟩,⟨Z934,(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),Z3974⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4085,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1217,(R Z2116 u97 97),Z3337⟩,⟨(R Z560 u76 76),(R (R Z1392 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3724⟩,⟨Z787,Z1551,(R u115 Z2630 115),Z3915⟩,⟨(R u18 Z983 18),Z1905,(R u125 Z2955 125),Z3996⟩⟩,⟨⟨⟨(R Z378 u7 7),Z4125,(R Z378 u7 7),(R Z378 u7 7)⟩,Z1256,(R u98 Z2160 98),Z3465⟩,⟨Z645,Z1425,Z2349,Z3793⟩,⟨Z813,(R Z1658 u128 128),Z2699,(R Z3936 u76 76)⟩,⟨Z1046,(R u98 Z1948 98),Z2995,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4046,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1115 82),Z2052,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z459,Z4150,Z459,Z459⟩,(R u18 Z1299 18),Z2224,Z3591⟩,⟨Z694,(R u125 Z1493 125),Z2378,Z3860⟩,⟨(R u82 Z901 82),(R u115 (R u103 Z1789 103) 115),(R u63 (R u55 Z2808 55) 63),Z3959⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4065,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1187,Z2091,(R u125 Z3212 125)⟩,⟨Z525,Z1344,Z2266,Z3641⟩,⟨(R u71 Z761 71),Z1529,(R Z2511 u51 51),Z3899⟩,⟨Z951,(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),Z3979⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4099,(R u71 Z334 71),(R u71 Z334 71)⟩,Z1224,(R u34 Z2126 34),Z3399⟩,⟨Z588,Z1399,(R Z2324 u111 111),Z3739⟩,⟨Z791,(R (R Z1629 u31 31) u64 64),(R (R u115 Z2643 115) u119 119),(R Z3919 u76 76)⟩,⟨(R u82 Z998 82),(R u34 Z1912 34),(R Z2962 u123 123),Z4004⟩⟩,⟨⟨⟨Z405,Z4130,Z405,Z405⟩,Z1264,Z2170,Z3491⟩,⟨Z650,Z1438,Z2357,Z3814⟩,⟨Z823,(R u34 (R u1 Z1669 1) 34),Z2706,Z3940⟩,⟨(R Z1072 u117 117),(R u103 (R u71 Z1991 71) 103),Z3010,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4050,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1126,Z2056,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z491,(R Z4159 u117 117),Z491,Z491⟩,(R u18 Z1308 18),Z2230,Z3613⟩,⟨Z718,Z1502,(R (R Z2456 u47 47) u64 64),Z3866⟩,⟨(R u82 Z907 82),Z1799,Z2859,Z3963⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4072,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1196,Z2100,Z3317⟩,⟨Z550,(R (R Z1367 u31 31) u59 59),(R Z2273 u76 76),Z3670⟩,⟨Z779,Z1538,(R u34 (R u18 Z2560 18) 34),Z3903⟩,⟨(R u115 Z962 115),Z1850,(R (R Z2933 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨(R u103 (R u71 Z341 71) 103),Z4116,(R u103 (R u71 Z341 71) 103),(R u103 (R u71 Z341 71) 103)⟩,Z1228,(R u34 Z2137 34),Z3434⟩,⟨Z622,Z1404,Z2332,Z3758⟩,⟨Z795,Z1644,(R Z2670 u51 51),(R Z3924 u76 76)⟩,⟨(R u82 Z1011 82),(R u34 Z1924 34),Z2969,Z4011⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z4136 u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1273,(R (R Z2195 u47 47) u59 59),Z3503⟩,⟨Z654,(R Z1446 u76 76),Z2362,Z3823⟩,⟨(R Z828 u76 76),(R u98 Z1735 98),(R u55 Z2716 55),Z3944⟩,⟨(R u18 Z1082 18),Z2026,Z3017,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1095 18),(R u103 Z2040 103),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),(R Z4143 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1285,(R (R Z2217 u111 111) u123 123),Z3561⟩,⟨Z663,(R (R Z1471 u31 31) u61 61),Z2368,Z3840⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),Z2793,Z3951⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4057,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1156,Z2067,Z3177⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,(R u82 Z1328 82),Z2242,Z3619⟩,⟨Z723,Z1510,Z2474,Z3876⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1811 34),Z2898,Z3970⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4078,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1213,(R Z2112 u97 97),Z3327⟩,⟨Z557,(R (R Z1389 u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3718⟩,⟨Z784,Z1545,(R u98 (R u82 Z2587 82) 98),Z3911⟩,⟨(R u18 Z972 18),(R u103 Z1882 103),(R u125 Z2944 125),Z3989⟩⟩,⟨⟨⟨(R u103 (R u71 Z346 71) 103),Z4122,(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,Z1236,(R u98 Z2154 98),Z3460⟩,⟨Z632,Z1414,Z2341,Z3764⟩,⟨Z807,(R (R Z1655 u95 95) u128 128),(R u115 Z2682 115),(R Z3931 u76 76)⟩,⟨Z1037,(R u98 Z1942 98),Z2991,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1109 82),(R u103 Z2046 103),Z3117⟩,⟨⟨(R u65 Z450 65),Z4147,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1293 18),(R (R Z2221 u111 111) u123 123),Z3578⟩,⟨Z670,(R u125 Z1482 125),Z2374,Z3854⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1777 103),(R Z2801 u117 117),(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z159,Z4062,Z159,Z159⟩,(R (R Z1177 u95 95) u119 119),Z2086,(R (R Z3200 u61 61) u64 64)⟩,⟨Z519,(R u82 Z1334 82),Z2255,Z3635⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),Z1526,(R (R Z2484 u111 111) u128 128),(R Z3895 u76 76)⟩,⟨(R Z940 u51 51),(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4093 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1218,(R u34 Z2119 34),Z3339⟩,⟨(R Z561 u76 76),(R (R Z1393 u95 95) u123 123),(R u125 Z2308 125),Z3733⟩,⟨Z788,Z1606,(R u115 Z2636 115),Z3916⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),(R u125 Z2956 125),Z3997⟩⟩,⟨⟨⟨(R u71 Z384 71),Z4126,(R u71 Z384 71),(R u71 Z384 71)⟩,Z1259,(R u98 Z2161 98),Z3467⟩,⟨Z646,Z1427,Z2354,Z3794⟩,⟨Z817,(R u34 (R u1 Z1663 1) 34),(R u55 Z2701 55),(R Z3937 u76 76)⟩,⟨Z1051,(R u98 Z1949 98),Z3003,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4047,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1119 82),Z2053,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z460,Z4151,Z460,Z460⟩,(R u18 Z1302 18),Z2227,Z3595⟩,⟨Z695,(R Z1494 u95 95),Z2379,Z3861⟩,⟨(R u82 Z902 82),(R u103 Z1790 103),(R u63 (R u55 Z2815 55) 63),Z3960⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4068,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1190,Z2093,Z3220⟩,⟨Z529,(R (R Z1363 u31 31) u59 59),Z2270,Z3642⟩,⟨(R (R Z773 u95 95) u111 111),Z1530,(R (R Z2539 u97 97) u117 117),Z3900⟩,⟨(R u115 Z952 115),(R u98 Z1839 98),(R Z2911 u128 128),Z3980⟩⟩,⟨⟨⟨(R u103 (R u71 Z335 71) 103),Z4101,(R u103 (R u71 Z335 71) 103),(R u103 (R u71 Z335 71) 103)⟩,Z1225,(R u34 Z2132 34),Z3412⟩,⟨Z590,Z1400,Z2329,Z3741⟩,⟨Z792,(R (R Z1630 u31 31) u64 64),(R (R (R u115 Z2645 115) u119 119) u123 123),(R Z3921 u76 76)⟩,⟨(R u82 Z1000 82),(R u34 Z1916 34),Z2965,(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z406,Z4131,Z406,Z406⟩,Z1265,(R (R Z2191 u47 47) u59 59),Z3493⟩,⟨Z651,(R Z1441 u76 76),Z2358,Z3816⟩,⟨(R Z824 u76 76),(R u34 Z1714 34),Z2710,Z3941⟩,⟨(R Z1074 u117 117),(R u103 (R u71 Z1997 71) 103),Z3013,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4051,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1129,Z2057,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z492,(R Z4160 u117 117),Z492,Z492⟩,(R u82 Z1316 82),Z2232,Z3614⟩,⟨Z719,Z1503,(R (R Z2458 u47 47) u64 64),Z3868⟩,⟨(R u82 Z909 82),(R u34 Z1800 34),(R u55 Z2865 55),Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4074 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1199,Z2102,Z3318⟩,⟨Z551,Z1369,(R Z2274 u76 76),Z3691⟩,⟨Z780,Z1539,(R u34 (R u18 Z2561 18) 34),Z3904⟩,⟨(R u115 Z963 115),Z1852,(R (R Z2934 u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨(R u103 (R u71 Z342 71) 103),Z4117,(R u103 (R u71 Z342 71) 103),(R u103 (R u71 Z342 71) 103)⟩,Z1229,(R u98 Z2145 98),Z3437⟩,⟨Z625,Z1406,Z2333,Z3759⟩,⟨Z796,Z1646,(R u115 Z2678 115),(R Z3925 u76 76)⟩,⟨(R u82 Z1012 82),(R u98 Z1932 98),Z2971,Z4012⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4137,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1274,(R (R Z2196 u47 47) u59 59),Z3505⟩,⟨Z656,Z1447,Z2363,Z3824⟩,⟨(R Z829 u76 76),(R u98 Z1736 98),Z2753,Z3945⟩,⟨(R u18 Z1083 18),Z2029,Z3071,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4039,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1103 82),(R u103 Z2042 103),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4144 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1286,(R Z2218 u111 111),Z3572⟩,⟨Z664,(R (R Z1473 u31 31) u61 61),Z2369,Z3841⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2794,Z3952⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4058,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u71 Z1158 71),Z2076,Z3196⟩,⟨⟨Z513,Z4165,Z513,Z513⟩,(R u82 Z1329 82),Z2250,Z3620⟩,⟨Z724,Z1513,Z2476,Z3878⟩,⟨Z917,(R u34 Z1812 34),Z2901,Z3971⟩⟩,⟨⟨⟨Z281,Z4081,Z281,Z281⟩,Z1215,(R Z2114 u97 97),Z3328⟩,⟨Z558,(R (R Z1390 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3719⟩,⟨Z785,Z1546,(R u115 Z2623 115),(R Z3913 u117 117)⟩,⟨(R u18 Z974 18),(R u103 Z1893 103),(R u125 Z2945 125),Z3991⟩⟩,⟨⟨⟨(R u71 Z347 71),Z4123,(R u71 Z347 71),(R u71 Z347 71)⟩,Z1247,(R u98 Z2157 98),Z3462⟩,⟨Z633,Z1421,Z2343,Z3765⟩,⟨Z811,(R (R Z1656 u95 95) u128 128),Z2690,(R Z3933 u76 76)⟩,⟨Z1038,(R u98 Z1943 98),Z2992,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4043,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1113 82),(R u103 Z2047 103),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4148,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1296 18),(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨Z671,(R u125 Z1483 125),Z2375,Z3858⟩,⟨(R u18 Z891 18),(R u115 (R u103 Z1778 103) 115),(R Z2802 u117 117),Z3957⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4063,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1182,Z2088,(R (R Z3201 u61 61) u64 64)⟩,⟨Z522,Z1337,Z2257,Z3637⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z1527,(R (R Z2485 u111 111) u128 128),Z3896⟩,⟨Z948,(R u98 Z1828 98),(R Z2908 u119 119),Z3977⟩⟩,⟨⟨⟨(R u103 (R u71 Z330 71) 103),Z4095,(R u103 (R u71 Z330 71) 103),(R u103 (R u71 Z330 71) 103)⟩,Z1222,(R u34 Z2122 34),Z3341⟩,⟨(R Z562 u76 76),Z1394,(R u125 Z2319 125),Z3735⟩,⟨Z789,Z1617,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3917⟩,⟨(R u18 Z986 18),(R u34 Z1910 34),(R u125 Z2957 125),Z3998⟩⟩,⟨⟨⟨(R u71 Z387 71),(R Z4128 u117 117),(R u71 Z387 71),(R u71 Z387 71)⟩,Z1260,(R u98 Z2163 98),Z3488⟩,⟨Z647,Z1429,Z2355,Z3799⟩,⟨Z818,(R u34 (R u1 Z1666 1) 34),(R u55 Z2703 55),(R Z3938 u76 76)⟩,⟨Z1052,(R u98 Z1950 98),Z3004,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1120 82),Z2054,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z472,Z4152,Z472,Z472⟩,(R u18 Z1303 18),Z2228,Z3596⟩,⟨Z709,Z1500,Z2380,Z3863⟩,⟨(R u82 Z903 82),(R u115 (R u103 Z1791 103) 115),(R u63 (R u55 Z2821 55) 63),Z3961⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4069,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1191,Z2094,Z3221⟩,⟨Z530,(R (R Z1364 u31 31) u59 59),(R Z2271 u76 76),Z3644⟩,⟨Z777,Z1532,(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨Z960,(R u98 Z1840 98),Z2912,Z3981⟩⟩,⟨⟨⟨(R u103 (R u71 Z336 71) 103),Z4114,(R u103 (R u71 Z336 71) 103),(R u103 (R u71 Z336 71) 103)⟩,Z1226,(R u34 Z2134 34),Z3417⟩,⟨Z618,Z1401,Z2330,Z3745⟩,⟨Z793,(R (R Z1631 u31 31) u64 64),(R (R (R u115 Z2646 115) u119 119) u123 123),(R Z3922 u76 76)⟩,⟨(R u82 Z1007 82),(R u34 Z1917 34),Z2966,(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4132,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1267,(R Z2192 u47 47),Z3496⟩,⟨Z652,Z1442,Z2359,Z3817⟩,⟨(R Z825 u76 76),(R u34 Z1719 34),(R u55 Z2712 55),Z3942⟩,⟨(R u18 Z1077 18),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3015,(R Z4029 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4054,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u55 Z1133 55),Z2063,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z504,(R Z4161 u117 117),Z504,Z504⟩,(R u82 Z1319 82),Z2233,Z3615⟩,⟨Z720,Z1504,(R (R Z2459 u47 47) u64 64),Z3873⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),(R u55 Z2866 55),Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4075,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1202,Z2103,Z3321⟩,⟨Z554,Z1370,(R Z2275 u76 76),Z3697⟩,⟨Z781,Z1540,(R u98 (R u82 Z2577 82) 98),Z3907⟩,⟨Z964,Z1872,(R (R Z2935 u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨(R u71 Z343 71),(R Z4119 u117 117),(R u71 Z343 71),(R u71 Z343 71)⟩,Z1231,(R u98 Z2148 98),Z3439⟩,⟨Z628,Z1411,Z2336,Z3760⟩,⟨Z797,Z1649,(R u115 Z2679 115),(R Z3926 u76 76)⟩,⟨Z1023,(R u98 Z1936 98),Z2978,Z4013⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4138,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1277,Z2200,Z3525⟩,⟨Z657,Z1453,Z2364,Z3833⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),Z2755,Z3946⟩,⟨(R u18 Z1087 18),Z2031,Z3087,Z4033⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
