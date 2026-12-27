import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2546917 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 100067235512366) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 15906218155) (lf 114363102478478) (lf 3547567)) (node (node (lf 7674638247921714299016) (lf 14362214486) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171315) (lf 119311441748119) (lf 3178813)) (node (lf 1286173) (lf 846779546229620890) (lf 106994141370980030466244642) (lf 3457387)) (node (lf 1368103) (lf 7047028807) (lf 130307900154029) (lf 10469212184))) (node (node (node (lf 2885804043) (lf 113261912113206) (lf 2885804043) (lf 2885804043)) (lf 11142112670088899674126) (lf 114912791199888) (lf 3408159)) (node (node (lf 46731190542357) (lf 917605) (lf 46731190542357) (lf 46731190542357)) (lf 31339772796951) (lf 121510733439179) (lf 3342663)) (node (lf 18144022454295) (lf 12684992669) (lf 1612345848116297766) (lf 3424627)) (node (lf 15503581351) (lf 50033081294923) (lf 1666395641519685682) (lf 983064))) (node (node (node (lf 1171471) (lf 15369453626) (lf 1171471) (lf 1171471)) (lf 62125695639569) (lf 120410953392339) (lf 3162411)) (node (node (lf 118209782210711) (lf 15704490090) (lf 118209782210711) (lf 118209782210711)) (lf 100617260679318) (lf 6241820701) (lf 3424599)) (node (lf 87421510402190) (lf 581699) (lf 66527500754985) (lf 3375485)) (node (lf 15637749897) (lf 128656686547147) (lf 112434676543674628493180980) (lf 133051376877596))) (node (node (node (lf 113810124972175) (lf 1015875) (lf 113810124972175) (lf 113810124972175)) (lf 63225878470707) (lf 14832804051) (lf 3359031)) (node (lf 32437673615379) (lf 34638710399019) (lf 6376087631) (lf 3514795)) (node (lf 10805813393) (lf 56630687948871) (lf 129207851638955) (lf 9663963152)) (node (lf 129205167055019) (lf 15906611405) (lf 1711436585662906428) (lf 133051511095326)))) (node (node (node (node (lf 1630345) (lf 117659421818926) (lf 1630345) (lf 1630345)) (lf 15906349229) (lf 5436465229) (lf 3211535)) (node (node (lf 1812111379) (lf 14630559834) (lf 1812111379) (lf 1812111379)) (lf 7852171285) (lf 118761685827734) (lf 3277119)) (node (lf 85837127663781805736280076) (lf 68723570860077) (lf 133056612303075) (lf 3244397)) (node (lf 56628540203047) (lf 7047028745) (lf 62129722499121) (lf 12214255640))) (node (node (node (lf 5033517067) (lf 15369420854) (lf 5033517067) (lf 5033517067)) (lf 97318524510351) (lf 50033618231379) (lf 3522847)) (node (node (lf 1237015) (lf 983141) (lf 1237015) (lf 1237015)) (lf 30239992635415) (lf 120960977617050) (lf 3342667)) (node (lf 86441664369572614550798358) (lf 4228309039) (lf 128108608413863) (lf 3309941)) (node (lf 3825541159) (lf 58829979639883) (lf 134156727894194) (lf 95667980976156))) (node (node (node (lf 43432789811215) (lf 133053390143546) (lf 43432789811215) (lf 43432789811215)) (lf 11879702697) (lf 119861130461395) (lf 3457325)) (node (node (lf 10330320810210796666888) (lf 16241328242) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 31339772715033) (lf 105181121517887267174711324) (lf 3359067)) (node (lf 2214846493) (lf 11953940565911115726914) (lf 108807751456828358694338600) (lf 3473789)) (node (lf 58827026571307) (lf 6241755211) (lf 134705476960436) (lf 95668115193886))) (node (node (node (lf 13892968591) (lf 15369617486) (lf 13892968591) (lf 13892968591)) (lf 92487031319405306755432466) (lf 16443449557) (lf 3506487)) (node (lf 50031738740763) (lf 11584834534455804051498) (lf 6375989279) (lf 3309923)) (node (lf 417827) (lf 118211393167559) (lf 1062978719843958954) (lf 9664225296)) (node (lf 1417261) (lf 44535523139655) (lf 3162371) (lf 12214255651)))) (node (node (node (node (lf 1368215) (lf 126455514972206) (lf 1368215) (lf 1368215)) (lf 26941189349415) (lf 62127843434513) (lf 3277077)) (node (node (lf 3422740499) (lf 14630649946) (lf 3422740499) (lf 3422740499)) (lf 16443154611) (lf 14564360392) (lf 3178821)) (node (lf 121506572230797) (lf 11658617006051033448476) (lf 893029) (lf 3408241)) (node (lf 100617059377319) (lf 15638012103) (lf 1657386792527724592) (lf 14362001432))) (node (node (node (lf 42333143965709) (lf 133053121708086) (lf 42333143965709) (lf 42333143965709)) (lf 96768768688270) (lf 63227623530515) (lf 3227941)) (node (node (lf 47830836387863) (lf 128658296356966) (lf 47830836387863) (lf 47830836387863)) (lf 11437260579666835849238) (lf 1810525) (lf 3440975)) (node (lf 88521357615255) (lf 12685090977) (lf 1044962122311188646) (lf 3408249)) (node (lf 7046897705) (lf 99739700883462732043010058) (lf 68727597867123) (lf 113260167282716))) (node (node (node (lf 43433863536651) (lf 14362001475) (lf 43433863536651) (lf 43433863536651)) (lf 11879653521) (lf 1744981) (lf 3457327)) (node (lf 1269787) (lf 66524279021593) (lf 121510666338460) (lf 3490139)) (node (lf 18143888220177) (lf 1745101) (lf 59930565173323) (lf 3408255)) (node (lf 58827026554891) (lf 100344827939109294114947084) (lf 206716307144760) (lf 113260301500446))) (node (node (node (lf 44532435656719) (lf 133054732320846) (lf 44532435656719) (lf 44532435656719)) (lf 133603213631667) (lf 16443416725) (lf 3309881)) (node (lf 102815008792731) (lf 11584834533905444192282) (lf 193520355475488) (lf 3424615)) (node (lf 10773348927599370633250) (lf 14430052551) (lf 62129722712141) (lf 9664503824)) (node (lf 4094042157) (lf 12322848423588720623686) (lf 3260675) (lf 14630469667)))) (node (node (node (node (lf 22541666230281) (lf 11677925422) (lf 22541666230281) (lf 22541666230281)) (lf 26941189316623) (lf 7583965201) (lf 3244315)) (node (node (lf 5570453523) (lf 15435874405) (lf 5570453523) (lf 5570453523)) (lf 16443154581) (lf 12765570287955625001034) (lf 3293509)) (node (lf 8117414157133615939724) (lf 12685107357) (lf 1941733) (lf 3506545)) (node (lf 127005875314855) (lf 14564270217) (lf 64329148424243) (lf 15435874328))) (node (node (node (lf 112710479126669) (lf 113262180548666) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688749) (lf 63228026183699) (lf 3162407)) (node (node (lf 47832446984211) (lf 15436054630) (lf 47832446984211) (lf 47832446984211)) (lf 100617327796375) (lf 6241869853) (lf 3277139)) (node (lf 720663361889681550) (lf 1515697) (lf 66528037642343) (lf 3506553)) (node (lf 12416589993) (lf 129206509478091) (lf 68727597867093) (lf 15369207836))) (node (node (node (lf 10671497359) (lf 15704342595) (lf 10671497359) (lf 10671497359)) (lf 63225610018867) (lf 7852499029) (lf 3326257)) (node (lf 50029859676187) (lf 12416639145) (lf 778327) (lf 3408225)) (node (lf 10625473221738958618640) (lf 1630279) (lf 1630362445917274154) (lf 3539327)) (node (lf 90068884532266470469812234) (lf 13758980237) (lf 68727329235005) (lf 15369224222))) (node (node (node (lf 114910844559501) (lf 14362124374) (lf 114910844559501) (lf 114910844559501)) (lf 1482805) (lf 1540282755446358038) (lf 3440955)) (node (lf 102265185861787) (lf 102816351084699) (lf 1859683) (lf 3342697)) (node (lf 1482925) (lf 15503843527) (lf 68727060930637) (lf 9664593936)) (node (lf 90673421238059478307651596) (lf 114912858300615) (lf 3350935) (lf 917539))))) (node (node (node (node (node (lf 1171593) (lf 102266258800686) (lf 1171593) (lf 1171593)) (lf 12685025453) (lf 114363102445710) (lf 3383707)) (node (node (lf 7674638256168252850316) (lf 133055269191766) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094107701) (lf 118211661586583) (lf 3244349)) (node (lf 33537319477275) (lf 102816283967642) (lf 133606435250403) (lf 3506539)) (node (lf 30239724216359) (lf 4899528713) (lf 130307430383788) (lf 10603446296))) (node (node (node (lf 5033287691) (lf 117659958689846) (lf 5033287691) (lf 5033287691)) (lf 11142112670088899641358) (lf 114912791167120) (lf 3440927)) (node (node (lf 10182981059645553156114) (lf 1876080) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 34638441930791) (lf 121510733439131) (lf 3424585)) (node (lf 18144022454287) (lf 4228341815) (lf 1612345848116068390) (lf 3473779)) (node (lf 15503646887) (lf 58829979623499) (lf 1666395090623021106) (lf 1015832))) (node (node (node (lf 25839664226315) (lf 126456320278586) (lf 25839664226315) (lf 25839664226315)) (lf 11215841098488869093392) (lf 133605092925651) (lf 3244331)) (node (node (lf 14429905047) (lf 16241279088) (lf 14429905047) (lf 14429905047)) (lf 1515577) (lf 8389369933) (lf 3473751)) (node (lf 1318945) (lf 614467) (lf 66528037642313) (lf 3391869)) (node (lf 1400875) (lf 128657491853515) (lf 134706483601589) (lf 10469965852))) (node (node (node (lf 113811198713999) (lf 117661569302606) (lf 113811198713999) (lf 113811198713999)) (lf 63225610002451) (lf 16443416787) (lf 3408183)) (node (lf 50029859659795) (lf 33539064487963) (lf 6376087583) (lf 3539297)) (node (lf 88521290514576) (lf 12027664488512367419458) (lf 129758144512202) (lf 95667175669776)) (node (lf 102266259734699) (lf 14832738445) (lf 1711436585126035516) (lf 10604183582)))) (node (node (node (node (lf 1237135) (lf 119858445107246) (lf 1237135) (lf 1237135)) (lf 15906218125) (lf 5436465225) (lf 3244303)) (node (node (lf 3422724115) (lf 15369715802) (lf 3422724115) (lf 3422724115)) (lf 12416622771) (lf 118211594469526) (lf 3326271)) (node (lf 85837127663781805736230924) (lf 68723570860061) (lf 1876069) (lf 3342701)) (node (lf 10846928735012546469922) (lf 12101532530700077023240) (lf 62129454063665) (lf 12482723864))) (node (node (node (lf 80396297311661228071944203) (lf 126456051843126) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 97318524477583) (lf 63227757764691) (lf 3211553)) (node (node (lf 17044108140563) (lf 1876088) (lf 17044108140563) (lf 17044108140563)) (lf 34638307581975) (lf 120960977551514) (lf 3391821)) (node (lf 86441664369572614550798350) (lf 4228309023) (lf 127008828350631) (lf 3342709)) (node (lf 7046766631) (lf 50033081278475) (lf 134156727763122) (lf 100066027552796))) (node (node (node (lf 43433863553039) (lf 12483231802) (lf 43433863553039) (lf 43433863553039)) (lf 97318524493969) (lf 133055269994707) (lf 3359023)) (node (node (lf 10330428900450345598996) (lf 16241361010) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279136297) (lf 121510733455517) (lf 3391835)) (node (lf 18144022437905) (lf 1679561) (lf 1049465172316979368) (lf 3506557)) (node (lf 58827831877675) (lf 7315497035) (lf 66528306077753) (lf 100066161770526))) (node (node (node (lf 113811198828687) (lf 126457662455886) (lf 113811198828687) (lf 113811198828687)) (lf 102816619602099) (lf 14564368533) (lf 3522871)) (node (lf 85231410240267290920763402) (lf 11584834534455804051482) (lf 6241787937) (lf 3342691)) (node (lf 811043) (lf 127007486189767) (lf 129207784521898) (lf 113259361976336)) (node (lf 3288703019) (lf 44535523139599) (lf 3187075) (lf 12482723875)))) (node (node (node (node (lf 1630359) (lf 128654538260526) (lf 1630359) (lf 1630359)) (lf 34637904994347) (lf 7583965261) (lf 3375385)) (node (node (lf 5570224147) (lf 133055537627226) (lf 5570224147) (lf 5570224147)) (lf 12685090997) (lf 1794139) (lf 3195205)) (node (lf 6936696433977169445004) (lf 11658900734476825231388) (lf 958565) (lf 3441009)) (node (lf 11745435815) (lf 14564335817) (lf 1657386792259289136) (lf 14630469656))) (node (node (node (lf 9887797112474236461066) (lf 12214796342) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 96768768655502) (lf 63228026216531) (lf 3260709)) (node (node (lf 47832447000599) (lf 15435956326) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579116744491030) (lf 6241869909) (lf 3457359)) (node (lf 88521357615247) (lf 1548473) (lf 127558852591782) (lf 3424633)) (node (lf 11879653543) (lf 99740291179273090748661770) (lf 66528306159701) (lf 117658213859356))) (node (node (node (lf 43433863667727) (lf 14630469699) (lf 43433863667727) (lf 43433863667727)) (lf 797232803100295312) (lf 6241820755) (lf 3522863)) (node (lf 17044376608787) (lf 11511025036863824265240) (lf 121510666272924) (lf 3244381)) (node (lf 2214830105) (lf 1876173) (lf 59930565173291) (lf 3441023)) (node (lf 58827831861259) (lf 14027432139) (lf 206716307046456) (lf 117658348077086))) (node (node (node (lf 26939175837705) (lf 13825409102) (lf 26939175837705) (lf 26939175837705)) (lf 102266796671155) (lf 9003002018649834406036) (lf 3326265)) (node (lf 120407194837147) (lf 103916399648939) (lf 1585318752055590944) (lf 3457383)) (node (lf 1417385) (lf 15503794375) (lf 62129722712109) (lf 15369109520)) (node (lf 7315267629) (lf 12322848423588720623630) (lf 3285391) (lf 1876003)))) (node (node (node (node (lf 40133852274697) (lf 11677958190) (lf 40133852274697) (lf 40133852274697)) (lf 34637904994319) (lf 114912858316945) (lf 3277083)) (node (node (lf 1220629) (lf 15436914790) (lf 1220629) (lf 1220629)) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3342661)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 2007269) (lf 3539313)) (node (lf 15503532199) (lf 15638012041) (lf 63228563054643) (lf 15704342552))) (node (node (node (lf 112711552966797) (lf 117660227125306) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688745) (lf 102157552558725185994768402) (lf 3211559)) (node (node (lf 47832447049751) (lf 15704391786) (lf 47832447049751) (lf 47832447049751)) (lf 101167352135846) (lf 68725718605901) (lf 3342675)) (node (lf 87971601793174) (lf 1515681) (lf 62129454243913) (lf 3539321)) (node (lf 15637815465) (lf 129207314784459) (lf 68727597867061) (lf 126454307012636))) (node (node (node (lf 11745239183) (lf 917571) (lf 11745239183) (lf 11745239183)) (lf 63225878454323) (lf 6241820693) (lf 3162419)) (node (lf 50029725442067) (lf 101717040857256) (lf 778319) (lf 3440993)) (node (lf 88521357631633) (lf 47834058006599) (lf 1630361895557480490) (lf 9663873040)) (node (lf 102816082665643) (lf 14832771277) (lf 68726792364093) (lf 126454441230366))) (node (node (node (lf 114910844690577) (lf 15369683030) (lf 114910844690577) (lf 114910844690577)) (lf 3825639475) (lf 1540282755446259734) (lf 3473723)) (node (lf 119857371906203) (lf 103366643826858) (lf 63229100089443) (lf 3359083)) (node (lf 1876141) (lf 15503909063) (lf 68727060930605) (lf 133050571571216)) (node (lf 11879686315) (lf 113813078204559) (lf 3449251) (lf 16241279011))))) (node (node (node (node (node (lf 1237129) (lf 11677491246) (lf 1237129) (lf 1237129)) (lf 15906250925) (lf 113813011087502) (lf 3490059)) (node (node (lf 7674638256168252850312) (lf 14362280022) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852204085) (lf 118761685926086) (lf 3277117)) (node (lf 51131384569883) (lf 1548349) (lf 128658297356515) (lf 3539307)) (node (lf 56628003282983) (lf 7047094345) (lf 62129722695761) (lf 286744))) (node (node (node (lf 2885902347) (lf 119858981978166) (lf 2885902347) (lf 2885902347)) (lf 11142112669538808283150) (lf 114912656949392) (lf 3473695)) (node (node (lf 12080873621) (lf 16241279077) (lf 12080873621) (lf 12080873621)) (lf 34638441930775) (lf 120410684874907) (lf 3162443)) (node (lf 18144022421519) (lf 4228341807) (lf 1612345298024710182) (lf 3506547)) (node (lf 1384489) (lf 50032947060747) (lf 133605898215603) (lf 86871887822876))) (node (node (node (lf 43431850270731) (lf 128655343566906) (lf 43431850270731) (lf 43431850270731)) (lf 11216124826914660876304) (lf 133605361361107) (lf 3309867)) (node (node (lf 117659959279767) (lf 983152) (lf 117659959279767) (lf 117659959279767)) (lf 31339772813337) (lf 6241755165) (lf 3490135)) (node (lf 18144022470681) (lf 680003) (lf 66528037642281) (lf 3416479)) (node (lf 32438747504683) (lf 1679437) (lf 134706416615636) (lf 10469998620))) (node (node (node (lf 11745353871) (lf 119860592590926) (lf 11745353871) (lf 11745353871)) (lf 92484965266054652776169490) (lf 14295916693) (lf 3424567)) (node (lf 32437673615371) (lf 33539064422427) (lf 6376054863) (lf 3162467)) (node (lf 319523) (lf 12027736546106405347394) (lf 129758144512170) (lf 100065222246416)) (node (lf 128654538801323) (lf 15906480269) (lf 778303) (lf 10604216350)))) (node (node (node (node (lf 1368207) (lf 11677769774) (lf 1368207) (lf 1368207)) (lf 8707709976289488486540) (lf 7583965263) (lf 3522833)) (node (node (lf 5570207763) (lf 126458467762266) (lf 5570207763) (lf 5570207763)) (lf 12685058227) (lf 14564376788) (lf 3350935)) (node (lf 121506840682651) (lf 68723570810909) (lf 827491) (lf 3285391)) (node (lf 10847144907794660253730) (lf 14027399367) (lf 1657386792527921232) (lf 548888))) (node (node (node (lf 15944059559947) (lf 128655075131446) (lf 15944059559947) (lf 15944059559947)) (lf 792729753094504590) (lf 63228026200147) (lf 3178789)) (node (node (lf 30238247673875) (lf 1015909) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579666835947558) (lf 990912328639266970) (lf 3457357)) (node (lf 86441664369572614550765582) (lf 4228243487) (lf 127558852821190) (lf 3252619)) (node (lf 3825606697) (lf 58829174300683) (lf 133605831098546) (lf 102265050841116))) (node (node (node (lf 25840603750411) (lf 12483264570) (lf 25840603750411) (lf 25840603750411)) (lf 11879702673) (lf 133055538430163) (lf 3408175)) (node (node (lf 10330428900450345598984) (lf 1015928) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279136281) (lf 121510733389981) (lf 3440987)) (node (lf 2214846489) (lf 1745097) (lf 128108407095464) (lf 3359103)) (node (lf 32438747488267) (lf 6241787981) (lf 206716307144808) (lf 102265185058846))) (node (node (node (lf 1187857) (lf 128656685744206) (lf 1187857) (lf 1187857)) (lf 133602945179827) (lf 16443482325) (lf 3211577)) (node (lf 85232590957988797898440714) (lf 11584834534455803985946) (lf 193520355475536) (lf 3359079)) (node (lf 335907) (lf 13893181639) (lf 1941613) (lf 117657408552976)) (node (lf 4094009387) (lf 44535523106831) (lf 3195139) (lf 13825064995)))) (node (node (node (node (lf 1630375) (lf 11677859886) (lf 1630375) (lf 1630375)) (lf 26941189349391) (lf 7583965257) (lf 3490073)) (node (node (lf 3422773267) (lf 14630715482) (lf 3422773267) (lf 3422773267)) (lf 16443187381) (lf 51133398278171) (lf 3227973)) (node (lf 8117288054694580748428) (lf 12685107381) (lf 1876195) (lf 3457393)) (node (lf 127005338443943) (lf 15638077641) (lf 13577312604388730732592) (lf 827416))) (node (node (node (lf 9887797121271134814221) (lf 12214829110) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 96218677297294) (lf 50033618214931) (lf 3309861)) (node (node (lf 30238650327059) (lf 133056342933606) (lf 30238650327059) (lf 30238650327059)) (lf 101717107957927) (lf 6241869901) (lf 3490127)) (node (lf 88521357582479) (lf 1548465) (lf 127008761233574) (lf 3449251)) (node (lf 12416524455) (lf 99740291233316286277107722) (lf 66528306159669) (lf 119857237147676))) (node (node (node (lf 9961593097067841052682) (lf 1876035) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 1466419) (lf 7852433491) (lf 3178801)) (node (lf 17044376608779) (lf 11511308765289616048152) (lf 121510263619740) (lf 3318163)) (node (lf 2214830097) (lf 1876181) (lf 1630362445917470794) (lf 3473791)) (node (lf 90067113590792198824411146) (lf 14832738507) (lf 68727329366109) (lf 119857371365406))) (node (node (node (lf 44533509529617) (lf 13825441870) (lf 44533509529617) (lf 44533509529617)) (lf 133053122248883) (lf 1761367) (lf 3359035)) (node (lf 120409073885339) (lf 103916399648923) (lf 193520355377184) (lf 3506535)) (node (lf 1482921) (lf 127008023109831) (lf 68726792478797) (lf 126453501706256)) (node (lf 7315365933) (lf 12322848423588720590862) (lf 3293443) (lf 15435874339)))) (node (node (node (node (lf 11342585993) (lf 102266795671606) (lf 11342585993) (lf 11342585993)) (lf 25841409253391) (lf 114912858284177) (lf 3522845)) (node (node (lf 15944596496403) (lf 15704342629) (lf 15944596496403) (lf 15944596496403)) (lf 1499191) (lf 12765570287955624935450) (lf 3162439)) (node (lf 8117414157133615890572) (lf 103916399599773) (lf 1892455) (lf 3359091)) (node (lf 12282355879) (lf 8560262142083443769480) (lf 1666395641519816786) (lf 917528))) (node (node (node (lf 112161729937549) (lf 119859250413626) (lf 112161729937549) (lf 112161729937549)) (lf 62125695688721) (lf 102158438002440724053245970) (lf 3309863)) (node (node (lf 12282224791) (lf 133056611369066) (lf 12282224791) (lf 12282224791)) (lf 101167352135830) (lf 68725718605853) (lf 3359063)) (node (lf 87971601793166) (lf 1450145) (lf 62129454243881) (lf 3187075)) (node (lf 12416524425) (lf 129207314800843) (lf 68727329169461) (lf 128653330300956))) (node (node (node (lf 13892722831) (lf 16241279043) (lf 13892722831) (lf 13892722831)) (lf 63225475784723) (lf 7852433429) (lf 3277107)) (node (lf 50029725442059) (lf 1531963) (lf 778271) (lf 3473761)) (node (lf 10805829789) (lf 56630151028807) (lf 130307900334283) (lf 85771570872336)) (node (lf 129204361732267) (lf 15906513101) (lf 1711436585663037532) (lf 128653464518686))) (node (node (node (lf 6493974569610265067656) (lf 126458199326806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074931) (lf 12617996332616565440534) (lf 3506491)) (node (lf 119859250954395) (lf 103366643826842) (lf 106993846205060452603936802) (lf 3391851)) (node (lf 1876149) (lf 1646665) (lf 68726792233005) (lf 9664659472)) (node (lf 12684992683) (lf 114363102478534) (lf 3482023) (lf 983075))))) (node (node (node (node (node (lf 1368201) (lf 113261375242286) (lf 1368201) (lf 1368201)) (lf 12684992653) (lf 1712209) (lf 3326221)) (node (node (lf 7674638256168252833928) (lf 14362312790) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852236853) (lf 118761685926038) (lf 3309885)) (node (lf 85837127663781805736280084) (lf 68723570860085) (lf 133056343867619) (lf 3178861)) (node (lf 56628540153895) (lf 5436416009) (lf 62129722695729) (lf 11677319192))) (node (node (node (lf 5033385995) (lf 12214640694) (lf 5033385995) (lf 5033385995)) (lf 97318524510375) (lf 1728595) (lf 3490079)) (node (node (lf 14228553877) (lf 16242221170) (lf 14228553877) (lf 14228553877)) (lf 31339772698647) (lf 120960977617098) (lf 3244363)) (node (lf 17044242358287) (lf 4228341791) (lf 128108608643271) (lf 3539315)) (node (lf 3288670247) (lf 58829040082955) (lf 134156727894226) (lf 10469269532))) (node (node (node (lf 25840603766799) (lf 12483166266) (lf 25840603766799) (lf 25840603766799)) (lf 11879702701) (lf 133605361377491) (lf 3326251)) (node (node (lf 31338296188951) (lf 1015920) (lf 31338296188951) (lf 31338296188951)) (lf 66524279136309) (lf 8389369885) (lf 3539287)) (node (lf 18144022470673) (lf 811075) (lf 62129453998121) (lf 3441021)) (node (lf 25841543503883) (lf 5436448843) (lf 134706416615604) (lf 10603487262))) (node (node (node (lf 13892837519) (lf 13825253454) (lf 13892837519) (lf 13892837519)) (lf 92487031301390908245950482) (lf 14832836821) (lf 3473719)) (node (lf 50029859659787) (lf 32439015923739) (lf 6376054815) (lf 3195235)) (node (lf 352291) (lf 12027736550504451858498) (lf 129758144315562) (lf 102264245534736)) (node (lf 128655344107691) (lf 1695823) (lf 25636356158) (lf 11677319203)))) (node (node (node (node (lf 1630351) (lf 15369355310) (lf 1630351) (lf 1630351)) (lf 1433647) (lf 5436465169) (lf 3178773)) (node (node (lf 1812127763) (lf 128657491050586) (lf 1812127763) (lf 1812127763)) (lf 12148170901) (lf 14564376776) (lf 3547567)) (node (lf 103914386186381) (lf 68723570745373) (lf 860261) (lf 3375473)) (node (lf 10847144912192706764834) (lf 14564270279) (lf 1657386792527921200) (lf 13825064984))) (node (node (node (lf 42332338626571) (lf 12214730806) (lf 42332338626571) (lf 42332338626571)) (lf 96768768688294) (lf 50033483997203) (lf 3195173)) (node (node (lf 30238650343447) (lf 1876092) (lf 30238650343447) (lf 30238650343447)) (lf 11437260579666835947542) (lf 120410617757850) (lf 3359055)) (node (lf 86441664369572064459407374) (lf 11732412989545260630046) (lf 127558852821158) (lf 3375481)) (node (lf 7046832169) (lf 58829979607051) (lf 2007157) (lf 10469531676))) (node (node (node (lf 43432789794827) (lf 13825065027) (lf 43432789794827) (lf 43432789794827)) (lf 11879686289) (lf 133055538446547) (lf 3440943)) (node (lf 10330428900450345582600) (lf 66524279119897) (lf 121510666338508) (lf 3473755)) (node (lf 2214846481) (lf 1876169) (lf 1925227) (lf 3383707)) (node (lf 58827831894059) (lf 7315628109) (lf 1693419988130267192) (lf 10603749406))) (node (node (node (lf 26940249612303) (lf 13825343566) (lf 26940249612303) (lf 26940249612303)) (lf 133603213615283) (lf 14832803989) (lf 3277113)) (node (lf 85232590957989897410068490) (lf 11584825526706189451290) (lf 1585318752055590944) (lf 3408231)) (node (lf 434221) (lf 127008023060679) (lf 68727060930667) (lf 119856431841296)) (node (lf 7315234859) (lf 43435743043599) (lf 3227907) (lf 14362001443)))) (node (node (node (node (lf 891803995751956616) (lf 133052584837166) (lf 891803995751956616) (lf 891803995751956616)) (lf 34637904994343) (lf 5436416017) (lf 3522841)) (node (node (lf 5570256915) (lf 14630748250) (lf 5570256915) (lf 5570256915)) (lf 16443220149) (lf 50033349713947) (lf 3260741)) (node (lf 8117414157133615939732) (lf 12685107373) (lf 1908965) (lf 3482023)) (node (lf 12282306727) (lf 15638143177) (lf 1990771) (lf 1875992))) (node (node (node (lf 95118293082253) (lf 12482797626) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 63227757748243) (lf 3326245)) (node (node (lf 47830836371475) (lf 15436021862) (lf 47830836371475) (lf 47830836371475)) (lf 101717107957911) (lf 8389369947) (lf 3162451)) (node (lf 87421577519247) (lf 1548449) (lf 1908841) (lf 3473785)) (node (lf 15637749927) (lf 120410416455883) (lf 68727329415221) (lf 10469810204))) (node (node (node (lf 9961593105863934074890) (lf 15435874371) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 32439284441139) (lf 5704933397) (lf 3211569)) (node (lf 32437673631771) (lf 12416639157) (lf 778331) (lf 3375457)) (node (lf 2214797329) (lf 125358554317000) (lf 1630362445917470762) (lf 3506559)) (node (lf 90068884478223274941366282) (lf 15906480331) (lf 68727329366077) (lf 10604027934))) (node (node (node (lf 82209907429036952849072136) (lf 119861129461846) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 133053390684339) (lf 1540282755446358086) (lf 3391803)) (node (lf 120409073901723) (lf 103916399583387) (lf 193520221159456) (lf 3211625)) (node (lf 1876137) (lf 14430101703) (lf 68726792478765) (lf 128652524994576)) (node (lf 7315234829) (lf 12322848423038629232654) (lf 3326211) (lf 15704342563)))) (node (node (node (node (lf 1812062219) (lf 12214362166) (lf 1812062219) (lf 1812062219)) (lf 11142112670088899674150) (lf 114912791199944) (lf 3359007)) (node (node (lf 29139004497941) (lf 15705350250) (lf 29139004497941) (lf 29139004497941)) (lf 34638441930803) (lf 12765570287405265141786) (lf 3211591)) (node (lf 1302559) (lf 12685058205) (lf 1612345848116297798) (lf 3391859)) (node (lf 127005875364007) (lf 1663051) (lf 1666395641519816754) (lf 16241279000))) (node (node (node (lf 112161730035853) (lf 12483076154) (lf 112161730035853) (lf 112161730035853)) (lf 62125695672337) (lf 102158438020455122562727954) (lf 3326247)) (node (node (lf 14429708439) (lf 15704457322) (lf 14429708439) (lf 14429708439)) (lf 101167352037526) (lf 8389369941) (lf 3408215)) (node (lf 87971601760398) (lf 103366442483872) (lf 66527500755017) (lf 3219847)) (node (lf 15637881001) (lf 119860593524939) (lf 112434528969722038816768052) (lf 10469900316))) (node (node (node (lf 96217938927759) (lf 983107) (lf 96217938927759) (lf 96217938927759)) (lf 32439284424723) (lf 14564368595) (lf 3309875)) (node (lf 50031738724379) (lf 34638710399027) (lf 6376087639) (lf 3490145)) (node (lf 10805829777) (lf 56630687899719) (lf 130307900137643) (lf 86871082516496)) (node (lf 129205167038635) (lf 14027432077) (lf 1711436585663037500) (lf 10604118046))) (node (node (node (lf 7674566190327676371080) (lf 128657222615126) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557187605) (lf 119311441748167) (lf 3522875)) (node (lf 119859250970779) (lf 103366643761306) (lf 106994141352965631956762658) (lf 3441003)) (node (lf 125356406571176) (lf 5436416071) (lf 110016824881924623227781164) (lf 9664692240)) (node (lf 11611234445) (lf 936862535504150670) (lf 3514795) (lf 1015843))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc2467c4470909 0x234e20688d189b6 0x23561a083470a3d 0x235e0b2816b0a41) (w 0x100246cc39306ad 0xe3420048db880e 0x11c11048dd880a 0x23863a786ec91bf)) (q (w 0x193a471c74f0c3d 0x239e37888e58e6a 0xbf2474c41b0801 0x1cd439948eb81a2) (w 0x1ccc39a871291db 0x23c61c9849091df 0x192a479c5030a59 0x1cd436d464b8e9e))) (q (q (w 0x23de27a88f58e66 0x14e42e648f98ba2 0x2234074884291f7 0x23fe47186d691fb) (w 0x1d5c2f34901825a 0x189c482c5ff1207 0x179a484c12d120f 0x1cbc485c6030e9a)) (q (w 0x243e3a7872e921b 0x1d32488c74f0dad 0x244e2f386d70e9e 0x2384397491589ea) (w 0x14e447d851f122f 0x19d63a786749233 0x246e45984190ee9 0x24763ef84190ebd)))) (q (q (q (w 0x149448fc5fd0de5 0x248e48688fa9243 0x129a492c90f0cc1 0x24342e74927877a) (w 0x24ae0db854c9253 0x100a496c447094d 0xf4c46c492f8016 0x1c3a499c4031263)) (q (w 0x24de3a689358e9e 0x24e629c85e70b26 0x24ee20d841d06ad 0x18a249ec5ff0e71) (w 0x78411a46298c02 0x25060c4821e927f 0x1c3a4a1c2710579 0x9c417d49458c96))) (q (q (w 0x224425c87be928f 0x243648685d09293 0x252e32887170c49 0x179a4a6c3590809) (w 0xd64201494f89b2 0x180c3a6894e92a3 0x100a4a7c5d10e5e 0x2a415e4953883a)) (q (w 0x10640ab84f492ab 0x135c26c887692af 0x256e074812a92b3 0x1f52499c9330809) (w 0x8824aec4d709ba 0x684299495f839e 0x196e39e865a92c3 0x258e0b882670c5a))))) (q (q (q (q (w 0x169a4b2c0c10281 0x259e221848708d2 0x14a61c885290a95 0x177a2a5c2950b91) (w 0x163a4b4c5bb060e 0x12224b5c23b0a8a 0x1bb24b6c38d0726 0x25c62c6896f926a)) (q (w 0x25ce2b785390a46 0x14e42e988ef0b1d 0xa2c13949758ade 0x25e619d813e92ef) (w 0x187c30186d709e5 0x24c622f89308c3f 0x1b624bdc19f0a5d 0x4f24bec7430e8a))) (q (q (w 0x180c3a0497f80d6 0x260e37086de9303 0x1ad2359c7170d65 0x17ec33246b58dc2) (w 0x261e19187cc930b 0x1b5c364c74f0d91 0x262e3a286769313 0x1b243a0498d8c42)) (q (w 0x26462fc869a931f 0xff24c9c6370692 0x1d4c2f3499586ea 0x265e2fe86508ea7) (w 0x20224ccc64b0e81 0x139c431499b89b2 0x13943e9499d8fa2 0x222a4cec99d09d2)))) (q (q (q (w 0x24f42e8499f89ae 0x268612a82ea927b 0x189c15885ff0cd1 0x269639a86c09347) (w 0x1af24d3c47b0c46 0x26ae39789a98e9e 0x1d524d6c9850c45 0x179c32889af8e2e)) (q (w 0x194a4d8c2230ca3 0x24f436246538c02 0x11ec4d286b0927b 0x26a436b49b387ea) (w 0x26de3a28742936b 0x5fa2ffc5ff0c4d 0x22bc40d8627848e 0x26ee03582309373))) (q (q (w 0x18cc13485f30cb9 0x26e4124881a8be7 0x26e643d817e8cbb 0x5fa4dec6910691) (w 0x17e431b49bf915e 0x146c2d445f982e2 0x192c36b46378a2a 0x3dc0a0464b8446)) (q (w 0x270e26c883a9383 0x5024e2c1e10acd 0x262c33149c780d6 0x272e4be84f69393) (w 0x1e3a4e6c4fb0f31 0x95417e49cf89b6 0x274e281856493a3 0x1aba4eac4d909e5)))))) (q (q (q (q (q (w 0x276636b89d78e9e 0x1d1436549db87ea 0x100a4efc6bf13bb 0x1acc31249e186d2) (w 0x2396472866493c7 0x200a4d3c9a70259 0x1f324f2c7c9064e 0x27964f2832d064a)) (q (w 0x14ca4f3c7350d61 0x67c11a49e9833e 0x27b6219888c93d7 0x14e429149ef916a) (w 0x27ce3ed87df13e3 0x27cc4b7c96f0b25 0x27ce3ed87df0a72 0x27d626c84dd0fa5))) (q (q (w 0x27de3f084fb0fb9 0x13743ec49f989ba 0x27ce4f987e293f7 0x27f628a851b0b4d) (w 0xcb4111894b0259 0x27fe37087569297 0x280618a826b05f5 0x160a501c5fd0e29)) (q (w 0x1092502c51907ba 0x1742503c34d06a2 0x1d3c37d4a098b62 0x174a506c72f1417) (w 0x100a507c58d11de 0x73c1764a1186f2 0x5e416d4a138616 0x109c2574a1582e6)))) (q (q (q (w 0x1cd43904a17873e 0x286e1e983c29433 0x1c7250ec9350df5 0xf541e04a1f8e9e) (w 0x2232510c4a9095e 0x1c3a511c8250312 0x1d143314a25943e 0xf6c26a46638e3e)) (q (w 0x1c764c0871c944f 0x174a4c0c8f509ed 0x28742ac4a298e5e 0x17ec3a34a1d8b22) (w 0x100a515c7330bc2 0x14e45074a2d880e 0xa4c17e4a0f8ade 0x26dc3984a2f8516))) (q (q (w 0x28ce47282249463 0x18b451ac73d0bd1 0x74451bc1710002 0x1843b341c98392) (w 0x1f8a0e8c8390f9a 0x1d1438f4a398b62 0x28ee49282ac8e3f 0x167c51eca1f0e5d)) (q (w 0x29060e78224947f 0x251cca390fc9 0x4f22f4c5eb0bd2 0x1bec2ab45eb82ba) (w 0x198415746fb8c06 0x290e39782550c06 0x1682522c0130805 0x24942e94a478b62))))) (q (q (q (q (w 0x7ec0f34a498562 0x19dc3a2864c9497 0x293e23084d4949b 0x294642581cf1031) (w 0x2082529c4db10e1 0x136c4394a5589b6 0x296626d887494af 0x219252dc0f70951)) (q (w 0x1e0a52ec4d709b6 0x1a40f14a5f859a 0x9841784a6181ea 0x6241124a638bca) (w 0x1806300867e94cb 0x174233fc3bd0ac5 0x26064c08a67859a 0x1492534c0a90281))) (q (q (w 0x14542834a6b8312 0x19d633a87408a0f 0x1772536c067027d 0x15b42b24a6f898e) (w 0x29ce1de840494e3 0x198e15686630b41 0xef453ac4d910c5 0x174a53bc4db12b2)) (q (w 0x29ee27b8a7991ea 0x29f620c823d0b25 0x1aba53fc5390ba5 0x13743e84935926a) (w 0x25741de8a8189b6 0x6040e182349507 0x2a1e0f08230950b 0x164a544c2cd0f1d)))) (q (q (q (w 0xb343c84a8b8832 0x2a3e26e8782951b 0x1f2a548c0410441 0x9842d14a9389ba) (w 0x29d626d8a74952b 0xe72532c5e514c9 0x1cf4316439d8a6e 0x1f2254bc1710d6e)) (q (w 0x13743ee4a9989ba 0x1c0638b87009537 0x19ee531855b0cf6 0x2a760fe82030461) (w 0x1bf254fc1b30461 0x1cd437f46fd8e8a 0x180417447218e42 0x25164a282209543))) (q (q (w 0x20e2551c06714a9 0x19c52e4aa589b6 0x2aa60c482ac954f 0x273a555c4db10d5) (w 0x1ada4e7ca57059a 0x2ab634886b78e7a 0x29ee20c853914f5 0x1a44352c73d0d49)) (q (w 0x21d2557c3490762 0xef42574ab18b62 0x2ad611b85909567 0x101255bc56f0bc5) (w 0x26a43874ab980ce 0x19c00881409577 0x2afe22384ae957b 0x1bc2560c56f0b21))))))) (q (q (q (q (q (q (w 0xdd42024ac38e6a 0x2b1e00a848a958b 0x119c1ab4ac98022 0xf6c4b684871597) (w 0x2b36035840092db 0x1aba567c0150911 0xf54254490f921e 0x24c6498848895a3)) (q (w 0x87c29085530b1d 0x19ee27d867a8aa7 0x87a569c3770915 0x2b5615888e591ca) (w 0x16c42e88a3d0b41 0x2b5e2308356947b 0x154a4e4c9c9055d 0x17f4387864f0de6))) (q (q (w 0x199433386030bf6 0xb3429c82b10cc2 0x15622a9c1890bca 0x26642f145fb8e02) (w 0x17940e7856f0442 0x180e03584048bfb 0x179453182611391 0x451a86908ccb)) (q (w 0x27400d89998692 0x54406580cd0142 0x95c12f8a369393 0x6244b78520946b) (w 0xa5c2e4496f8a72 0x2b6e13882c095b3 0xbfa526ca4d14c5 0x264c0b84add862e)))) (q (q (q (w 0x201c27288089327 0x179447282b295bf 0x137c40548e58312 0x14542824ae19012) (w 0x2b8e26d886c8a0b 0x134a572c4db100d 0x13d2268c4d106a2 0x1b8438c4ae78832)) (q (w 0x2bae223848695d3 0x12a4576c46d0b4d 0xef41fe4aef888a 0x17ce2f9817095e3) (w 0x12ba579c8ff09e1 0x2c40944ad195a2 0x1d143104af589ce 0x2be62d8890c95ef))) (q (q (w 0x1d4257dc91309e1 0x179c24c8afd93ba 0x2c0626b84b715ff 0x2c0e00c82d10199) (w 0x2c161d083ab1331 0x2c1e1ca838d0a65 0x4b2584c3c1094d 0xbf2585c2af135a)) (q (w 0x15bc2aa4b0d81ee 0x11ec4da84f4961f 0x3a419381289623 0x2bde57b86ca9627) (w 0x2c56074849d1626 0x2c5e21a84291331 0x4a258cc8ff09e9 0x174a58dc32701ae))))) (q (q (q (q (w 0x2c7629c88f791ee 0x2c7e04380030105 0x1272590c3750915 0x2a7c11a4b23896e) (w 0x126c4c484f0953f 0x17dc34686a8964b 0x100a593c0010766 0x2ba436f4b2980c2)) (q (w 0x2cae13885a895d3 0x2cb629d84150b19 0x1840ad80f10279 0x2cc6079813c965f) (w 0x5343c34b3382b6 0x13d44ec83f0966b 0xa5414585aa966f 0x2cee58c81289673))) (q (q (w 0x13d259ec40d0b19 0x140428f4b3f8816 0x27fc3624b418dd2 0x2d0e23d89ff8bce) (w 0x179a5a2c9071625 0x131c57d4b478ea2 0x200c4f28b449693 0x12dc57d4b4b8f92)) (q (w 0x2d2c0588786969b 0x2cd43e44b4b8f92 0x1d0c3a28750969f 0x17745a9c5e716a3) (w 0x1a6e34d834896ab 0x11ec063c0c70f0d 0x1afc2e88b5789e2 0x1d0c3a287310db2)))) (q (q (q (w 0x16bc40d84b70bba 0x1494155847a8d7f 0x1b843a786f50d7a 0x2002155c6df0dae) (w 0x542974b598656 0x15345aec52d16b7 0xd44281858302e6 0x241648286d096bf)) (q (w 0x147c2f389af0de5 0x174a4d7c8150a72 0x205429c851f122e 0x244433049179022) (w 0x2bc0a682af09e2 0xd6448b46618656 0x1d542f34b618916 0x26be4d788108eab))) (q (q (w 0x17724b8c9710a3d 0x206c25b84ed12fa 0x1842124b638b5e 0x1d3448884ec96cb) (w 0x14e420689709223 0x1b1637086c496cf 0x2d0e05d832b1685 0xd845b4cb671029)) (q (w 0x2d442f14b6b8ada 0x13e45b44b518bce 0xd8435f85a716d3 0x1d625b6c56d09c2) (w 0x2dbe2f382f10c02 0x14e447d88ef0b19 0x1f225b8c811102a 0x1a3c3354b738276)))))) (q (q (q (q (q (w 0x179c15787590cd7 0x2cc5bbc2cd16eb 0x169c5b4881896f3 0x2b4c1ac8469100e) (w 0x15b4061848b090e 0x1214009848696d3 0x1f2405f8b6096f7 0x2da440082cd0cc2)) (q (w 0x12dc40c87871022 0x16ac12a85a709f2 0x198626b8b7b08d2 0x201c1ac840707f9) (w 0x15b45b686bf16c6 0x2d8640886bf9032 0x1f2415b806712f1 0x2d8e0a1814d067e))) (q (q (w 0x4fc0a0815d01f9 0x2d2c05e806716d3 0x160c102820916c6 0x20241a8880f0f0e) (w 0x20625a5c80b15c2 0x20445a5880716da 0x2b845b085ab04e2 0x2d2e40586611012)) (q (w 0x2d86200800f07f9 0xaac3e483591571 0x1b843ab85e70656 0x2d8420384ed0dbe) (w 0x201c5b588188557 0x1afc2d384f90556 0x2b845a58801096e 0x204440586611012)))) (q (q (q (w 0xddc00584048557 0xd644b8466195a6 0x101c212805d080a 0x206a35fc53916c2) (w 0x23ec40a42ab8556 0x1d0c3a2873112e3 0x20642d784b70bba 0x169c40887439036)) (q (w 0x15b440582ab0aba 0x1b843a585e28557 0x2d2e2788ae18dbe 0x1afc403836116cd) (w 0x204440c856d102a 0x2dec2d3880909f2 0xd44253846708da 0x10345b846bf8556))) (q (q (w 0x15b42d78819102a 0x15741de85a7100e 0x13b2155c2ab0d7e 0x2d8e2c686bf95d2) (w 0x1f245b5c15f027d 0x100c1ac80131686 0x101c20c876300ba 0x78a5b6c8151002)) (q (w 0x19ac1594b7185f2 0xaac4078b5e96fb 0x8dc04187628557 0x1be020806f0286) (w 0x169c2d682910b91 0x206429c8b6296bf 0x2e0600982be96ff 0x103426b8b7f1021))))) (q (q (q (q (w 0x12dc40a8b61100e 0x206c1ee83d70ada 0x2dfe40782ab06ae 0x2e0e15d80110579) (w 0x279419582711001 0x2dfc253880a970b 0xaac1ab83e107ae 0x140c5af4b7f901e)) (q (w 0x203c1558b7f170f 0x2dfe4c484f28557 0x2d84403840d16c5 0x15b41ee881b096e) (w 0x205440c853909ae 0x2aec23b4b899022 0x10341b08abb8b1a 0x11e406384f49717))) (q (q (w 0x1cdc36186dd0ba6 0x31e2c687150e2e 0x2e2c4038b61080e 0x2e241ab84431012) (w 0x203c40a88190a72 0x204415584270ada 0x45c3d44b8989ae 0x50c18280d10206)) (q (w 0x27940af80828207 0x2db43b1827100ba 0x81410584070832 0x12dc2c18b0116c6) (w 0x14e45c58807101e 0x15b440884d7102a 0x245c14285c096db 0x1ca41ac85011232)))) (q (q (q (w 0x17436a84030dd2 0x104c1a487630d32 0x201420384150832 0x2054408880d0fce) (w 0x2e2c4038b6d018e 0x165c40a88190a72 0x135c213856d0a9e 0x118c2d48451073e)) (q (w 0xd5c22188090aba 0x2044155880f07ae 0x1bc1fa40c79712 0x1c3c35884f50b22) (w 0x1b043a787350dae 0x103426c84770d7a 0x157605d812880df 0x201c1b0842700dd))) (q (q (w 0xf5c1ee83e516c2 0x203c2228357102a 0x31c40584471012 0x1be2b688110556) (w 0x31e40180f70f91 0x1a42358c9370bcd 0x1a461a486e50e7a 0x170434c86d50e51)) (q (w 0x14e428f46c18692 0x1b6c4d28478926f 0x2e2616c82ba96db 0x16042b58b710955) (w 0x11141ab83d707c2 0x1a541a44b718a06 0x14dc1bd852c8d2b 0x2654403840d16c6)))))))) (q (q (q (q (q (q (q (w 0x140c26b84930892 0xf5c1ee881b096e 0xaac2b6880f06ae 0x14b25c5c81500de) (w 0x2e3e2a68b8d86f2 0x2d725c8c5031719 0xde429a4b938a6e 0x140c5c881b7172b)) (q (w 0x11da5c7c503171e 0x1c541ac87170d86 0x15340db858d0a6a 0x201c2068b5d0a6e) (w 0x2e2c2218809171e 0xaac213856d101e 0x135c40a806f0a06 0x14b449585348e2b))) (q (q (w 0x2e2e5c985cc9257 0x140c5b885a90b5e 0x11dc35e874f0e5e 0x202c223880909b2) (w 0x206415584270e2a 0x1bc281892b06b2 0x1d145a3406f901e 0x19de17682ab8cee)) (q (w 0x1c56203839f16c1 0x31a5a7c0bf169d 0xbc2063c3230656 0xee45b042f181d2) (w 0x14ec36a8b4096e3 0x10d40008b170bea 0x1af446984770756 0x1b843a786f50d5e)))) (q (q (q (w 0x136427686df0dae 0x13b235ec40d06c2 0x19825a0c47b136a 0x2e3e40783570772) (w 0xd7434cc6990691 0x13e431a851f0daa 0x16ec0d685a702e2 0x174c2c985af0b72)) (q (w 0x1ce437a871911f6 0x13b42bd86df0dc2 0x2e46206853916c6 0x12dc40583bb094d) (w 0x201c5728b910962 0x20343f38805171e 0x203c1ab83c51022 0x169a5c7c819102a))) (q (q (w 0x264431f4b9789f2 0xa8c0d4818b0692 0x147c29085b906be 0x1bd447d85d30bce) (w 0x1b7c37087390eae 0xee45b0840709da 0x201425b8b91100e 0x14e41e2880d0fce)) (q (w 0x202426f88111032 0x2d7c27c881506ae 0x2e42151cb8f101e 0xf6c5b0880715be) (w 0x202c1dd84a70962 0x1f9c4028b8f0546 0xd5c1e28811101a 0x206c40c8815101e))))) (q (q (q (q (w 0x1b7e47a85cc8547 0x13b237ac14909e1 0x24442f347578baa 0xfcc4ec84f29223) (w 0xd2256fc0491323 0x276c27a4aad955a 0x1b4637086d0971f 0x34417c8b6f1005)) (q (w 0x9542b384af0386 0x2e6e05d82ae9733 0x1af25cec9231029 0x204235ec4b70af2) (w 0x243c47d4b9d973a 0x15e45b1490f91a6 0x1f240738b16973f 0xe7c0308b011646))) (q (q (w 0x104c5b084030ec6 0x1b2c27684070832 0x1d443a787450dae 0x179c1ac835f0e9a) (w 0x1f9c4028815135e 0x12dc4048811101a 0x201435e8b668d97 0xd8440c880d0fce)) (q (w 0x2e143e4474d9012 0x26be19188028ea3 0x20442cb874d1029 0x2e16005813c8e9b) (w 0x2e8e0788ba18276 0x1c5c36b86c316ad 0x147c37686f30e9e 0x204440a8539122e)))) (q (q (q (w 0x2d845b284048d87 0x1bce05e813e8ddb 0x200c191880100ce 0xd44269815d1746) (w 0x9ca269c751100e 0x4f405280bd01e2 0x100c212815f027e 0xa3c361835900ce)) (q (w 0x1b2c3a884d308e6 0x12dc24982a306a2 0x13e42a7874d100e 0x206440485ab0b4e) (w 0xefc2b144d39036 0x201c35e88148d97 0x153c40687e7100a 0x2c8c08185e08d7b))) (q (q (w 0x1b6c366874709e2 0x1ccc4b84103896e 0x1c5427646cd8e6a 0x1b3425b86db0206) (w 0x11b440d87430d7a 0x165c26985af08e2 0x202440888190546 0xaae15582ea8207)) (q (w 0x2052081c48f0205 0x2e7a269c811126e 0x1af629c8b91081a 0xb3440080c115a5) (w 0x2fc24546cd922e 0x2d32366c6cd06b2 0x1b343e48751029a 0x201440a86bd100e)))))) (q (q (q (q (q (w 0x204440c880d0fce 0x16ac27c8787096e 0x1f22366c1030b4e 0x11a45bd471596b2) (w 0x40c15186cd0e67 0x175448c41039036 0x1af61b086bd16ce 0x1d4436183590dd9)) (q (w 0x249c1de84b11732 0x1f9c40286bd100e 0x20441a8806f101a 0x20242d384f90b56) (w 0xa8c40c81031016 0x205235ec81b102a 0xe7c4038361121e 0x16bc23684a7124e))) (q (q (w 0x204440c82a30d7a 0x1af640481031016 0x134c46989e70de1 0x53459d44d3902a) (w 0x2a405f87c90ea2 0x34426983590916 0x129c2548787073e 0x201c5bd840d08ce)) (q (w 0x40c40586bd1032 0x169c27c85ab0546 0xef433044d3902a 0x40c40584d30d87) (w 0xa8c35e87330d7a 0x135c361880a8207 0x40e0818ae51336 0xa8e2f38afd0935)))) (q (q (q (w 0xfc2269c31905f9 0x14dc2e646bd86c2 0x1cbc5c588188d9b 0x201c46986af0e9e) (w 0x24ac1ac8815073e 0x203c4958379101e 0x1bb61ba84848d5f 0x158c2d385af0d5d)) (q (w 0x40e081806f0a06 0x4aa357c1810a41 0x146c2e246f18092 0x14a628b85288b8b) (w 0x152a2e3c51b0b8d 0x146c2e4454b8a36 0x153628b854c8b93 0x25722c1c5190b05))) (q (q (w 0x11b456c4743954e 0x31e19480c68e9b 0x17020ebc16703ad 0xd041b345c18a26) (w 0xed61a183b486cf 0xec21d9c3430765 0x59c0ec43b18686 0x1526287854883b3)) (q (w 0x9a22dfc5130b7d 0x5a4133426982d2 0x9960b4826484cf 0x15fa0c5c1650315) (w 0xd1421f457f8a22 0x10ee1a2843a887f 0x75221ec3450879 0x5940c741d582ce))))) (q (q (q (q (w 0x6360b2818c831f 0xd8a1b2c34106c9 0x5ac27f43638682 0x13f60b584fc89ff) (w 0x2a4a280c16b0a01 0x138c589474f9546 0x243e26b8b228ea3 0x157248bca8d1109)) (q (w 0x5a44b1455d8656 0x258e1a18b269233 0x2c2a0e4c1670391 0x136458849718656) (w 0x2a361a18b0493cf 0x2d32551c4db166d 0xd1458b4aa789ae 0x2bf626c8b4095b3))) (q (q (w 0x2c92582c4dd1675 0x17d40004b0b89ae 0x17de2fb80008beb 0x22f6c5ed0001) (w 0x17c400045ef8bde 0xae302802a8003 0x5c22f8c62d02e1 0x18c40b846058c5e)) (q (w 0x18be31981708c5b 0x7e20b8c63502e1 0x1a2c19741f98c92 0xcbe344832e8c63) (w 0xd22319c6930691 0x1a8c1c543498d2e 0x18d635683d08717 0x179a1e8c6ab07a1)))) (q (q (q (w 0x1d141e845e78eb2 0xe2e39a838a87a3 0x18d20fcc71703f1 0x1b8430a46358e2e) (w 0xae370802a8c2b 0x185a306c68f0c19 0x1a3c30e46178d1e 0x192639e86e48c3b)) (q (w 0x18e2344c73d0d39 0x1cf432046398e7a 0x1a2e39f86e68c83 0x18122f6c73f0bd9) (w 0x1cfc31946058e7e 0x17be39685ee8c67 0x1a52316c72d0c59 0x1c34000468f8e5a))) (q (q (w 0x18be386862e8003 0x17d21a4c70d0691 0x1b5434c45f58daa 0x181e34686068d27) (w 0x191a31fc68d0c7d 0x1a3432c46478d1a 0x19ce34686728cb3 0x18c22fbc68d0bed)) (q (w 0xd1c27f46318d1a 0x13f61a384fc89ff 0x13fa280c3470a01 0x143427e44ff8a1a) (w 0x1406286850089fb 0x14a2284c5150a11 0x146c3a64529836e 0x1576273855c8d1b))))))) (q (q (q (q (q (q (w 0x2c5234ac3251425 0x139c5a1469789c6 0x1a762ea858c8d33 0x9ca351c35907f9) (w 0xdec22446ab8346 0x1af61d486bc8d5b 0x1b5619180c11001 0x792370c3a915fd)) (q (w 0x1b9618182fd03fa 0x197a373c6b10b21 0x26ac23c470d8bea 0x19ac15747178ba2) (w 0x1cd62308aec8e5b 0x118e2d484630b59 0x1cf61fb89e30255 0x1d5239fc12b0f91))) (q (q (w 0x204c40a8b0f0e02 0x1d3605b85f68e8b 0x4c09f4759825a 0x1ac6358858c9357) (w 0xfca509c427172d 0x16bc5954aed8092 0x2c4621385aa95ff 0x4a209cc0a90271)) (q (w 0x15bc5a84907920e 0x1b9a589c813102a 0x109c23c46e78ade 0x155c01483b0962b) (w 0x2c8e21384a8962f 0x2c9e23c8b2581a2 0x1bba59bc37b0915 0x15b42ee4b3b936e)))) (q (q (q (w 0x126c4ef84789683 0x1c5e05987169687 0x177236ac6d513c9 0x26dc24c859d0aa2) (w 0x1b5636a8802969b 0x160a5a8c56d0ac5 0x2d662b58b578402 0x2cc23c4b658ac6)) (q (w 0x15140f8899296cf 0x16442ef89690a86 0x2e2e38787410b1a 0x1c5a4aac25512a9) (w 0x28ac2e84717859a 0x23b453f88109457 0x2e5e1ad8a8c9723 0x4fa5ccc3bd0955))) (q (q (w 0x28345874b9f80b2 0x28362d884fb11f6 0x254623d804112a1 0x264a5d1c4a516c1) (w 0x16325d2c57b0af2 0x3442554ba78ade 0xef45b24ba9873e 0x36425e849a96cb)) (q (w 0x2eb606889d09757 0xd9a5d7c00f0915 0x203c0bf4bb18d3e 0x10f6556843c9767) (w 0x2ab629b81810a5d 0x12425dac40d1221 0x17e43854bb786a2 0x164c0d685ce8e17))))) (q (q (q (q (w 0x15bc2ee4bb98a8a 0x2ef622684849777 0x20525dfc4fd0b3d 0x16e42ee4bc1976a) (w 0x2f1628185629787 0x17342e982850b81 0x2f0425b881a8b83 0x2f261b78532978f)) (q (w 0x2f2e1e683c907e1 0x11dc23d8093087d 0x2f3e07984aa979b 0x1ae4081837d0691) (w 0x203423b8bcd084e 0x4f25e8c817100a 0x7c42ef4bd380b2 0x5c42bd8bd58b22))) (q (q (w 0x1ba427e859f04f6 0x2ee42e685430d26 0x23b450c85b115f2 0x280c5a389b70ea6) (w 0x17542e64bb98eaa 0x23ca5ecc58d17af 0x2ee440b8bd106b2 0x1f9c402880d0a9e)) (q (w 0x2f6e4088753134a 0x2e2c14181f10621 0x2e2e2d88af90bbe 0x7ac0b8896903a9) (w 0x13fc3a28557075a 0x204c2b785911716 0x1f9c402880d17b6 0x2d1c4db86fd1216)))) (q (q (q (w 0x1ba440a87551406 0x1a4c32186830a72 0x14dc2a285430d1e 0x131c26184bf17b2) (w 0x1d4c4768805101a 0x205420687551406 0x2f660a98786875b 0x132634786d30991)) (q (w 0x206440483ad1035 0x1ba427e43ad978e 0x17dc05587868da7 0x1a6c0958129009e) (w 0x2014406840b09d6 0x2f6e25f84c30fce 0x1f245ed8b3509e9 0x111c25480d101e6))) (q (q (w 0x2f6e26387a90962 0x16425eec40d1029 0x1a3c2b786831716 0x205447d85431772) (w 0x205c2d885cd17ba 0x131c26184bf17b6 0x20643f38805101a 0x242c1d68bc71016)) (q (w 0x1d4c47685e70c52 0x240c4c18b47136e 0xeb640d87551406 0x12425c5c0c3166d) (w 0x17e437c4bb9871e 0xeb61d68bc08df3 0x17844bec97d09e1 0x2e1c1a681029783)))))) (q (q (q (q (q (w 0x16c45dd4bc7901e 0x2f665ec87a89777 0x1bc100834b0b05 0x1be2818bc50ad6) (w 0x2f6e29a83910a5d 0x17225b6cb6d09e1 0x131c37a4297852e 0x3d407b87a90f92)) (q (w 0x2f760b0803e8deb 0x140c5e283d50d95 0x2f86054848a97bf 0x9d25f1c37b0911) (w 0xc0c17f8be5851a 0x2ede1a58bb697cf 0x16a230fc61f0251 0x3444d04be984de))) (q (q (w 0x24325f5c4a90b56 0xd8423b4bed8586 0xc5c0ef82fe97df 0x2fce2bc858c97e3) (w 0x2fd612a84270b41 0x16725fbc39f0955 0xf042554bf989fa 0x2ff613882ba97f7)) (q (w 0x1a6a5ffc0f30f51 0x132c1ab4c018986 0xf845ab44cd899a 0x2f8a5abc5630ad6) (w 0x2fc2444c03817e 0x301e48984f2980b 0x20243e48b4f0275 0x56c5e94c098286)))) (q (q (q (w 0x2b842794c0b81e6 0x9da570c4c70616 0x303616082bf0516 0x2362607c0bd0346) (w 0x129a46cc46707b6 0x9d417d4c118896 0x53405889e69827 0x17c432081d4982b)) (q (w 0x1d4c50c859c982f 0x306e29b852c9833 0x2fba5a8c39f16a1 0x27fe4ff8bef8866) (w 0x3076206856f16c5 0x13fa60fc0af0251 0xf6c1ab4c218d22 0x30960d182ba9847))) (q (q (w 0x14025d3c40d174d 0x11242d34c278d22 0x30ae1388b829853 0x17c2616c1270935) (w 0x1a8a617c5010c92 0x1b2423b8499073e 0xd4460846a39352 0x2dca618cb6516ae)) (q (w 0x126c054812101a2 0x50c36286d108f2 0x1f245ff8c0896e7 0x1e1c57d814d02a6) (w 0x101c4884bff88ea 0x30ce1ba852c9813 0x1d8c0308b4f027d 0x50c0a681570f92))))) (q (q (q (q (w 0x30de030813c986b 0x1f243d4876301e6 0x50c0a6815302ae 0xa45574c398f0e) (w 0x30ee22f8926955f 0x2dce4818b7315f5 0x1cfe02080670e7d 0x78a61ec43316e5)) (q (w 0x181432b4c3f8402 0xddc49784889883 0x26f435283b29887 0x311e02e8400988b) (w 0x312620c815509e5 0x1cfa618c3bd1861 0x2ba42c84c4b81a2 0x12aa627c4f3189b))) (q (q (w 0x2c2454c51899a 0x1b5c3648499084e 0xe7c3c38c3509e2 0x201c1ba89950806) (w 0x119c61d4c35875a 0x30d66048c349877 0x16c45ce4c539016 0x206462988171036)) (q (w 0xef4604899498a7 0x31561d6880718a6 0x312e1de8c4b0955 0x281462bc3bd16c1) (w 0x141c2b1856b0402 0x201c62983bd18aa 0x311c3b14c53875a 0xeb440389110832)))) (q (q (q (w 0x249c5d184aa988f 0x311c40a4ba3877a 0x205c61e880b077a 0x30f640483ad100e) (w 0x34423b873f1299 0xef449384ab084e 0x314c6048c3c929b 0xdd400684029813)) (q (w 0x311e2d885e0987b 0x24aa629c3f9094d 0xe544954c55872e 0x1d045dd881a98b3) (w 0x316e40988151216 0x206247ac8f509e1 0x302640b8c0918b6 0x12645a784270915))) (q (q (w 0x1a7a5a7c3fd073e 0x61c29046338c66 0x2ec09641878a82 0x1a8e21986a28a83) (w 0x100261ccc391015 0x109c580805d073e 0x40e5a783690206 0xda65878a130931)) (q (w 0x2b2a5a7cadb1005 0x101c2764c5b87aa 0x30d45ff880a98bb 0x2f1c2138b7297ff) (w 0xebc2fb4bc79012 0x10542d7869b06d2 0x1bf427685dd0826 0x10d436b87410da2))))))))) (q (q (q (q (q (q (q (q (w 0x242c4818b470852 0x2f1c409856f16e6 0x20543f38805101a 0x1ba1b4c8091036) (w 0x2c5c3a2406f877a 0x26f432486a509fe 0x177420984150b72 0x1b5c3a086fd09da)) (q (w 0x204c2b7890b168e 0x2ffc1b4880b00de 0x201c402880d0a3a 0x206c40a8597075a) (w 0x90a037cc091032 0x15bc2c781f1035a 0x40c32c88131626 0x104c20a87630d36))) (q (q (w 0x13b42e984070832 0x1b5c387872f0da2 0x2e7448589030b72 0x201c402880d154e) (w 0x20544088539075a 0xda622386c28207 0x14142d385af1739 0x40c405844706d2)) (q (w 0x206440d83ad100e 0x163a081c06f1812 0x2e940b885e303e2 0x105429086930352) (w 0x13b42e984f90826 0x1cbc3a08ac30b4e 0x16bc2dd86d70e1e 0x242c3a984270852)))) (q (q (q (w 0x20144068b73173a 0x205440885390fce 0xff41ac8bd08cb3 0x1b1427684070826) (w 0x242c48185b90dae 0x202c1de8815173a 0x1a962cb83ad100e 0x174c0f881ad0bf1)) (q (w 0x104c20a869b0b1e 0x16ec2dc870f0e5e 0x2e744858b1316c6 0x196435288130ade) (w 0x204429c81031012 0x2014406881b00de 0x206440a8c090fce 0x40e29b853280df))) (q (q (w 0x265232cc3b911d1 0xa3413946a58786 0x23a60ae87a88d87 0x2b5a589c5af0b55) (w 0x1a4c3944b1787aa 0x2dce57484f48e53 0x30f42038b9d8b1a 0xdd461985350a6e)) (q (w 0x155c5968aae978f 0x1d543a286fd1406 0x201440684fb168e 0x204c40a856f075a) (w 0x26941b2847a955f 0x8c0954bd18ea6 0x2ffe0e980e50ab2 0x26f4344874d17a1))))) (q (q (q (q (w 0x130c25f84150d36 0x10143148c4a8e9b 0x101c27a83770dc6 0x202c2588ba3077a) (w 0xeb4403806f096e 0x15bc5e3881097a3 0x2f444098509155e 0x130c25f83ad100e)) (q (w 0x205440b806f096e 0xde42024bc79036 0x141c503805d17a3 0x2e8c1de8c311822) (w 0x11dc37a8b229813 0x2ffc34483651006 0x13d420a874d137a 0x12c43f38805101a))) (q (q (w 0x12dc40584c3097e 0x1b5c2b783ad00de 0x240c36285ff1216 0x204c5578b470dfa) (w 0x20545e388091812 0x12fc25883ad100e 0x1bc25b880b0986 0x25321b2c81b102e)) (q (w 0x1b8c36b86291352 0x12c45d1840709ea 0x1a261d6880700de 0x1bd648586d715cd) (w 0x4e423c474d902a 0x1d8c362806102b6 0xeb4403874d1206 0x2f1c404880b01e6)))) (q (q (q (w 0x12c407984a9084e 0x1ea41b287c91016 0x206c03784b7098e 0x2a45168b048273) (w 0x1f241bb8ad30016 0x111c25480d101e6 0x201c26387a90962 0x12dc4058139075a)) (q (w 0x1d121b2c06f1036 0x147427f8b61073e 0x105434883ad100e 0x242c36b84f5080e) (w 0x1a24402880d102a 0x20242cb84c3097e 0x12dc405813906ca 0x2d3a348c06f1036))) (q (q (w 0x2ec3ac880101ca 0x19c39f800d0f92 0xd7c201869b0082 0x11e423b80a906b2) (w 0xd7e3f38805101a 0x412a802116dd 0x2f341ab86b908c6 0x4ac1ac836d0126)) (q (w 0x200c3e484030252 0x34407a80f30e7e 0xedc1af84270952 0x1b1427a840716c2) (w 0x242c48186d70bfe 0x1a4440886890a0a 0x12fc3f38805101e 0xd9440485970986)))))) (q (q (q (q (q (w 0x1ea41d688070272 0x206c25b880b098e 0x113209cc06f0962 0x3154296435f88be) (w 0x1a2636f84f486cb 0x2c12348c6c50e49 0x2ba42c946df880e 0x1d1620c8ae70e7f)) (q (w 0x201c40d84b71871 0x1be0378139075a 0x11da09cc43308f1 0x14e42c943ad8866) (w 0x16c421987168e9b 0x253605789708e2f 0x2d2a4b8c66b0561 0x1afc2c94aaf898e))) (q (q (w 0x10646268ae69647 0x2d3e2638bc09697 0x167c218829f04c9 0x1bac32d84fd0b3a) (w 0x9965d285f90be2 0x13b232dc5b11455 0x18409f45898b12 0x155c1d381d4978f)) (q (w 0x12a45fa82fc874f 0x2f409d4bf581ea 0x16ec2dc8ba497ff 0x30461ec803c9813) (w 0xc2c2a2854304c9 0x173447d830f061a 0x17845dd85dd0ba2 0x26dc36b8a1f0b62)))) (q (q (q (w 0x99636d88ed0db2 0x2e94324827b177d 0x130c2a1856f137a 0x173447d85df097e) (w 0x287c2d885e10ba2 0x23b436c89b70dae 0xb442e94bbf8db6 0x150c2c94c358a8a)) (q (w 0x37c24d4c39882a 0x312e281892a987b 0x78411981a10a09 0x14e4299882a989b) (w 0x280c2c9853718ab 0x136441984f50dba 0x159c4164c5f9046 0xfcc1cf856d0ade))) (q (q (w 0x318650186b30b22 0x265c63081c30441 0x8f44174c618eaa 0x319662f882e98c7) (w 0x20ba633c0f10f55 0x4ea634c4e518c2 0x31940a1815518ce 0x319e6318325103a)) (q (w 0x318c6338c691069 0x20844008765081e 0x19402c800d001e 0x11d4020800b00ce) (w 0x31a62d5883098cf 0x5c2635c1570f11 0xe5c62a4c6d8506 0x20cc41784910b26))))) (q (q (q (q (w 0x50c27a86dd1406 0x117c006874f0276 0x208c005848b0912 0x2084207800f18ce) (w 0x1643b28c6300ce 0x3c40aa87aa98ab 0xc944c1881d09ea 0x14e42c98c610e32)) (q (w 0x20bc4198c63081e 0x208402c8765106a 0x3154020874f00ce 0x14cc1cb84908e9f) (w 0x122422f874f1056 0x2c006800f0916 0x2e3a3a7cc671046 0x315626d848b06b2))) (q (q (w 0x2002630c1e10605 0x20923a7c74f00ca 0x8ca633c7ab01e6 0x318c4008c6f8022) (w 0x2cc43d54c71846e 0x2a9c57d8825098e 0x9341194c738e9e 0x31de202882098eb)) (q (w 0x243c25b839f176a 0x27743d580f3104a 0x13646398b4702a6 0x3443a78835105e) (w 0x2fc41180130262 0x100c4104c738f12 0x54c6328407081a 0xc9440e80f10f56)))) (q (q (q (w 0x1d3c63a882f1002 0xe7c1d48c7698f3 0x101420d83c298ef 0x1e2463c8c7298f7) (w 0x1d9405f80110026 0x31e6002808498e7 0x208263ec4b71069 0x10d42148405172e)) (q (w 0x243c57e8479073e 0x2fc0098823106a 0x2a406888270fd2 0x13b436b86c91352) (w 0x8dc63c840718fa 0x178a5cbc74f0262 0x135c5cb4c7d8616 0x31fe50a833e972f))) (q (q (w 0x1f41ef803f040e 0x2e5c4128b31000a 0x4c4639823718f2 0x10121efc7650e9e) (w 0x2e5e5698377094a 0xddc244845f1265 0xf7c5b54c7395a6 0x319a1efc74f0eca)) (q (w 0x2e925b5c4c7096e 0x1e22633c5430a8a 0x9040b885f5013a 0x11741448c670b26) (w 0x41c2f081f7005a 0x1eac1858ae10212 0x207c07b80f3103a 0x20cc06888270fd2))))))) (q (q (q (q (q (q (w 0x1b7450186e30c3a 0x2dac27986d9136e 0xf7c4178419106a 0x9fc2cc8918805b) (w 0xbbc08385e10132 0x5463b41f78616 0x7dc40e81e1105a 0x200411982310386)) (q (w 0x8dc631823f0482 0x180430e874f104e 0x127436c89b70dc6 0x34401688250936) (w 0x106427986d70d92 0x20d45b583df105e 0x20c42168c6683ef 0x20ac2f08bc5061a))) (q (q (w 0x15b42a185391812 0x1fa440f85910b26 0x1514560882d104e 0x280c41981f70b26) (w 0xe7c36c89b70dba 0xb4412849b093a 0x13cc36b86c901a2 0x2dac1ef882f0832)) (q (w 0x4c62f402d906a 0x4fc63880bf0022 0x1d3c01687ab02ba 0xb61ef882f0832) (w 0x136441180bf18e5 0x1d3c414802d14aa 0x31a2016c3df18d6 0x31920fbc5af0b62)))) (q (q (q (w 0x4c119880118c6 0x1d9420c80bf0022 0x5040af833d105e 0x1d3c016813d0286) (w 0xbc2be83d0805b 0x18bc21f84bb074a 0x184435b85e90692 0x2342d880a30c1e)) (q (w 0x17441c1828908ae 0x2c0c06680cb08f2 0x1b6c30b89a911da 0x279c37186d70db2) (w 0x17da017c4d909ea 0x8d2046c0e101ca 0x9fe0d085350ac2 0xa2607180e70be9))) (q (q (w 0xc0a177c0f7095d 0xbfa146c2ff051a 0x12e458543a581ea 0x10fe0a6878887bf) (w 0x169a22bc4f91835 0x8ca22ec46908be 0x2c43c444bb80b6 0x16660f082fe8afb)) (q (w 0x1732308c50308b9 0xb43e5474f8b62 0x2b8601189629233 0x8d2581c0150469) (w 0x269a525c2331496 0x65429749a78162 0x306e47685cc96d7 0x28a262fc06b0805))))) (q (q (q (q (w 0x11456c4c639352 0x13c44c4849898cb 0x31ae13782fa98d3 0x15ac2b283d7077d) (w 0x31de4ec83f298e3 0x1236246834d091d 0x1b6a247c7290b81 0x6c0ab84f50716)) (q (w 0xe2e414817e8037 0x17065e2850316b1 0x1ca609f800f0911 0x8ba509ca13161d) (w 0x2bb43e54b59832a 0x20941de80f71042 0xe7c2f280d1121e 0x1eaa576c6c913ae))) (q (q (w 0x12dc263882501ea 0x179457686d709e6 0x8c4006822e95db 0x8dc11e880118f3) (w 0x45c103803c9903 0x2a9c41a403d822a 0x364271812a822b 0x32161b583569907)) (q (w 0x70c0e782351531 0x2b4c054800b0cca 0xb3425280d11592 0x25745408a8f0fc6) (w 0x2a0c54d84dd13ea 0x131c51689808ccb 0x54c3f187e51472 0x1e941bb8ad30016)))) (q (q (q (w 0x129433287cd01ea 0x27d44ae8a81151e 0x2a4396466589ba 0x16bc5338ad30e76) (w 0x1f842d685a704aa 0x179428e85050cca 0x1f8c16684a51506 0x27d44ae8a81151e)) (q (w 0x290c2d5466589ba 0x142429b84690ba6 0x2c29a85331266 0x2c841ba80a91592) (w 0x2a3c16686650fb6 0x179454184a50fc6 0x257454089f513f6 0x23c45b0446989ba))) (q (q (w 0xddc56984410912 0x19964fa8a8112ba 0x1f92396c1550f49 0x25b46294a439582) (w 0x119c5bd496d8916 0xd5c22084a71533 0x314e4fd89f512ba 0x12a423480c31525)) (q (w 0x314c1fc848511b2 0xd5c2208a8112da 0x10744ae89f513f6 0x1e9220dca810836) (w 0x19d455b496d8616 0x100a629c30b0d2a 0x32261bb8c8780ba 0x12a2645c1810a69)))))) (q (q (q (q (q (w 0x27d2646c35708ce 0x11a45498c8f8186 0x11a64fa84850916 0x1216540837713e9) (w 0x27d2648cac30a41 0x106e540841b1912 0xb343ef8419141d 0x106c3af8c8f1526)) (q (w 0x1f8c2458a9b0fca 0x2ada507c9f5151e 0x283a4e5c4191396 0x283e54089f506ee) (w 0x1632649c2610b3d 0x28e429c859d144a 0x2c3324c958fc6 0x325e26389ca8ccb))) (q (q (w 0x1f7c20c856f1929 0x109c22387e113f2 0x25744fa8a9b141e 0x106e3f2841b0ebe) (w 0x8042428a0515e1 0x111c28385630ad6 0x2a0c4ae8a8113ea 0x27d420d8a830cc2)) (q (w 0x164220dc51d1502 0x14241b244858ada 0x1f6c1ba89fb1506 0x27d42238a810836) (w 0x4424449f992ba 0x1cec1668970941f 0x2a464785cd1526 0x2c843f18a39151e)))) (q (q (q (w 0x14dc0c08a0f13f2 0x1f84284852d0a6a 0x106c3ed83750bca 0x25c65408a8313ea) (w 0x12a4233800b1265 0x111c4678b2108d2 0xdd44ae89fb12e2 0x27d4540841b0fb6)) (q (w 0xdd4332840488d3 0x11a420d87db1502 0x604524441b93ea 0x11a629685350a6e) (w 0x88220dc4dd0835 0x2512332c1c30ca6 0x32324a2cac1039e 0x121c1c7895d95a2))) (q (q (w 0xcf411949718916 0x26144e782ac93eb 0x8c40e18a630cf2 0x8c24fcc261067a) (w 0xd7c24449fb867a 0x12ac2308c2294c7 0x2a0e1c68a81895e 0x443018a771495)) (q (w 0x2a3e20d80bf0026 0x16b42d3829104e5 0x286e50d84029527 0x24c42014a9b8c06) (w 0xddc56986031263 0x32362bb85de9847 0x106c647c0bf027d 0x325620d806514ea))))) (q (q (q (q (w 0x16b264cc4470b59 0x326e22385a70522 0x16b264ec1ed146d 0x326e2238c9b04e6) (w 0x2b2422389f914a5 0x32542f289f50302 0x50407b883901a2 0x19426c8863017e)) (q (w 0x27e626d841b14ba 0x282264fc41910dd 0x27d2504ca57139e 0x325420d8133033a) (w 0x259264ac9f914aa 0x27e452a8c9500ca 0x136426d88630836 0x32560cf82be93f3))) (q (q (w 0x27d2650c0bd0281 0x1ac09e81410022 0x220a651c9f90836 0x5e413985ad0cf6) (w 0x21fc41181c303ce 0xef4252850513f6 0x684301887d073e 0x270c4fa819d002a)) (q (w 0x2a3c09f80d109b2 0x27e40358ca301ee 0x1294301467b8836 0x2a3c33d837715a6) (w 0x27e40358ca301ee 0x2fc611467b8836 0x222c43b89fb80d6 0x136426b89f90cf6)))) (q (q (q (w 0x1d0c09f467b8836 0x1d0e4ac841b017e 0xddc569845f0911 0x2a3e2f28ad493f3) (w 0x284256ac4f90ab5 0xb0452a4c2380ce 0x882651c25504c2 0x158a526c5e5149a)) (q (w 0x21ba61fc56b187e 0x1c8c29b8a0314fa 0x13e428385a30a66 0x70c0e78ae30ad6) (w 0x294c26d867b100e 0x293411e886e994b 0x328c606802d194a 0x109c252844714a6))) (q (q (w 0x34007876b0916 0x3dc09b883900b2 0x1043a1841b01a2 0x19ec40384d910c6) (w 0xe5c299413789b6 0x4dc09d841a949b 0xdd429a41378016 0xedc54083fc994b)) (q (w 0xb6c19f43fd8696 0x106c0338136994f 0x32a61ac8524826f 0x32ae09b813f0835) (w 0x131c4408c531385 0x4f444380d101ee 0x106c20283bd10fe 0x202453a81370e86)))))))) (q (q (q (q (q (q (q (w 0x1eca656c4d90cf6 0x106c0098cad1662 0x4de26c81370e86 0x1d0e2028a830801) (w 0x32ac05f81371955 0xcec15f41378836 0x2b0457484f69507 0x4c44cf8c729957)) (q (w 0x314a4cfc1370836 0x2e5c4cf4cad898e 0x267e09b841b0262 0x17c253dc2cd14f5) (w 0x18cc1b146418c82 0x2fc0a046338682 0x267e20d899f172f 0x87a657c71f0b41))) (q (q (w 0x9841564cb18ca6 0x145c619889a9967 0x24c45904cb58a2a 0x24ca498c375158a) (w 0x28da23fc45f08fe 0x14ca51bc3470a1a 0x136c4344cb786ea 0xe5c1c884889973)) (q (w 0x32ee0c484fc8723 0x62400b837b1555 0x19ec4cf8ae50302 0x159c252848a997b) (w 0x1bf43774cbf86f6 0x2a0e54181368ddf 0x2b945718cad10e9 0x330626d886f0cf6)))) (q (q (q (w 0x111c283867b187e 0x20e454181a31592 0x2b242528a5d09b6 0x1ec407b80d11506) (w 0x29740a080f309b6 0x29fa541c41b133e 0x179452b89cf1476 0x2aac41c8a5304c2)) (q (w 0x25bc52b4a3b933e 0x57c3b5823d0832 0x32f451d8c9b09f2 0x122c1bd80091556) (w 0x21bc33d8ae5026e 0x297407b8a8314aa 0x267c26d841b0282 0x111c2838c3e92df))) (q (q (w 0x34407987b11982 0x136c41c896f094a 0x297420d814101ee 0x129628e867b133e) (w 0x70c0e78cbf15c5 0x265c2c8821f0ada 0x32f415686671406 0x1dac1cc823d0832)) (q (w 0x17944e7815f0922 0x21bc33d8ae5026e 0x111c52982610882 0x3dc26d883912de) (w 0x2f8c5418a5514ba 0x106c0a084a51556 0xe6620d80bf133e 0xc2c0ae84db0f61))))) (q (q (q (q (w 0x295a252c1370836 0x19e450c859f0b62 0x2b940e785e505d2 0x328a252c4a50cf6) (w 0xe6409a84a5001a 0x2aac27d841b026e 0x156c50b85a2894b 0x193437e871f0ccf)) (q (w 0x2f9a33cc4fb14ca 0x10452a86790386 0x106c09b83990266 0x2974529867b15ca) (w 0x25be6238a568cf3 0xbfc0068331057d 0x129455286790266 0x4dc20d813514b2))) (q (q (w 0xcc65298aab0732 0x25bc2eb85d114ad 0xafc25582c30962 0x156c2ab8181073e) (w 0x1d0419881c3044a 0x287c32987010e5e 0x19e42d187270e46 0x2b9409980410bca)) (q (w 0x4d45d784270cf6 0x13ec1cc81370836 0x294c2528aa51556 0x1b92198ca5d14b2) (w 0x1294552833104aa 0xe64099867b14a6 0x153c52c841b026e 0x12965ab84aa8663)))) (q (q (q (w 0x299432788ed1411 0x34160864f94aa 0x10412a83030386 0x2aac33d8ae50266) (w 0x2ebc2238a5914a6 0xe6409b841b026a 0x104327467994ba 0x294c555867b15ca)) (q (w 0x4d45d7844714b2 0x29741cc81370836 0xb0c51e8a568c9f 0x70c006864f057e) (w 0x111c52c8a53084e 0x4dc20d8135175e 0x193e33c8a5d0732 0x287c3a08a710bbd))) (q (q (w 0x294c21385b10b42 0xc1433c8a590a0e 0xcc4571864f05fe 0x297409a8baf088e) (w 0x106c09b83990266 0x82610485828663 0x198a198c33114ad 0x17940c48261139e)) (q (w 0x3032327c67b15ca 0x16c43274663801a 0x2a943318a5514ae 0x109c5558a590662) (w 0x4d45d7844714a6 0x29741cc81370836 0x3400785348663 0x121c1b7895c8c9f)))))) (q (q (q (q (q (w 0xe4424846798916 0x3c00684410a66 0x4cc65c867917c6 0xe6409a833114ba) (w 0x230a09ac1370836 0xcdc17e43318832 0xe6403381348cf3 0x19ec4cd41358836)) (q (w 0x19943714399826a 0x10941ee84f70ace 0x21fc53b840111ba 0x1ecc18584c70bfa) (w 0x50c20d85e502ba 0x136409a8a75026e 0x10641cc823d00da 0x136409a89c3110e))) (q (q (w 0x17f6009853489ef 0x6040c484f910fa 0x194c5058223161e 0x21fc560871b0e1e) (w 0x289a332c39f077a 0x118400983ff02ba 0x179433284af0956 0x5041cc8a75026e)) (q (w 0x221c4ac841b01ee 0x2f409a8823026a 0x106c27b80f70282 0x8f426c813512b2) (w 0x106c03384190732 0x1d0a27bc13514ea 0x21ec53a866594ee 0x4d44ac841b01ee)))) (q (q (q (w 0x1c9e0af876c8cf7 0x4d409b841b09ee 0x2c1c21244f789b2 0x29d450883fd12bb) (w 0x3dc0a080130022 0xff609a89590836 0x154e43f85531109 0x208c2a983fd10f9)) (q (w 0x4dc0af8791017a 0x136433d887b0732 0x13dc02081410152 0x4d44ac841b01ee) (w 0x154e11e872687fb 0x106c27b80411941 0x29d400984048cf7 0x106c27b80410282))) (q (q (w 0x25745084727826a 0x15624aec13514ea 0x17d437e81710ae6 0x97c12b864d0592) (w 0x624472821f151e 0xedc008895d10fa 0x19ec4118727073e 0x256453a85e5039e)) (q (w 0x270c43c88510fde 0x10c3c8855307fa 0x136409b815f0eda 0x5040548399026a) (w 0x10e20d84f70082 0x29d4021866510fd 0x4d426c887b12b2 0x221a021c4f70082))))) (q (q (q (q (w 0x208a326c4d9195a 0x2214263887d14f6 0x221c1bc8015057e 0x21fc53b84050676) (w 0x10c06881310c9a 0x57c3d987910eda 0x10453a814302ba 0x154c1fe89c309ee)) (q (w 0x106c09b839909b2 0x70c5484043826a 0xe6605e82be826f 0x112a1feca310bbd) (w 0x1364440441b88c2 0x87a021c043026a 0xc1c17441358302 0x293227bc32304ae))) (q (q (w 0x18ec0c7455386d6 0xb02332c5ed0c9b 0x41a33dc23505f2 0x167a083c0db013a) (w 0xf5c2b5472789f6 0x14c3af43d78aca 0x11c3b548e58096 0xfd2472c8e50fa2)) (q (w 0x10343b5495986c2 0x25be208859292bb 0x1f2a4cdc40d1739 0x24224cfc32d0652) (w 0x31dc27a49c380a6 0x2ec23c49cf881a 0x285e09e87d29413 0x13c2513caa900dd)))) (q (q (q (w 0x10341f94a31898e 0x159410482fe9477 0x2a842f3420987ae 0x12e45bf849c947b) (w 0x17d43224a4d8bca 0x9343bd41d583aa 0x2956453817e94a7 0x5fa313c2490c4d)) (q (w 0x261c3e54a579082 0x26be19489ae930f 0x296619583271039 0x261a38ac99f0e29) (w 0x76c63c498794b2 0x29763ec817f14b3 0xfca532c7d902fd 0x10441d48ac1126a))) (q (q (w 0x28e451f85ce926b 0x95413887e113ee 0xff42e74a3f8fc6 0x28e42d487e087fb) (w 0xbec18283fd0b5e 0x1f743f2856f147e 0x24d251fc7e30a72 0x118c2a549358bca)) (q (w 0x103c5264a718b52 0x23d42e84a758752 0x103c1d4899091eb 0x140c29a49918bca) (w 0x2a0e281852e94ef 0x8ba149c29305f5 0x14820dcc1b9036a 0x2a7417f4a8f91c2))))))) (q (q (q (q (q (q (w 0xa2c1494a9183b6 0x2a862078c9e8527 0x2a9625b84b90f89 0x1794573895d09e9) (w 0x2aa6206884692bb 0x2aae3c581530f59 0x2b8e40583df0f51 0x2b962f2840f171d)) (q (w 0x14d2583c4191639 0x2e2c1bd82c10b4a 0x2dfe0608c0f0346 0x20545cec157160d) (w 0x20643c387631022 0x1d9c5ce8846993f 0x32863c5884b1086 0xb0c2f28c9f064a))) (q (q (w 0xcec09f806500b2 0x25e25bfc0c116fe 0xc8c1c54ca3801a 0x12e43d64cad94ae) (w 0x2dfc191802c9973 0x2f141d38844997b 0xc440188635073e 0xf1426185830bc6)) (q (w 0x190c324869309fe 0x18b42f881710d0a 0x319c5a5823f0c5e 0x16c42dc85431092) (w 0x299c2e98c350b76 0x1b6c50589b711da 0x210c36b86dd0db2 0x2134583841912ae)))) (q (q (q (w 0x285416185e5108e 0x1e2c3f5883f106e 0x32f440e83291096 0x1bac27f43a796fe) (w 0xfc2660c5f9197f 0x55c1d343f18752 0x323a1d3ccbd0f16 0x1d9c0af8cc380be)) (q (w 0x32f440e89af074e 0x5453143a796fe 0x287c3334b7f9592 0x1c842d146679416) (w 0x12a41cf84270ab6 0x1b5c27984b10956 0x199e2f284fb0cce 0x1c8605f80650281))) (q (q (w 0x16c44c04cbd81ee 0x331e53a87b8998b 0xcec664c065191d 0x3c5318bae9997) (w 0x3dc17f4a6381ee 0x202c1948824999b 0x1ed42638896999f 0x29d43be4cd1954a)) (q (w 0x334e43987c3117e 0x1dea66acab110e1 0x23d266bc77f0b62 0xca464f4cd98bca) (w 0x2b6c2d28bdb005a 0x122422f844d0922 0xb0c2f282fb0916 0x3400780591996))))) (q (q (q (q (w 0x2fc09d80f7027e 0x2b8a66dc3a70676 0xb41948ae397b2 0xbe424582c1084e) (w 0x340078ccb19b6 0x3c407b80d1027e 0xe9c19d80bf0276 0x196e25e865a874f)) (q (w 0x1ea440d8819102e 0xe9e19983a69997 0x20cc41a865b1061 0x196e66583290f56) (w 0x2d0a38bc5e50e2d 0xca440a4b438bca 0xca44044ccb905e 0x16ac40b4cdb9046))) (q (q (w 0x333c66d84270866 0xca40164cdd95c6 0x3c40688cdd19bf 0xa2c14a8a2f01ee) (w 0x2e4436d4cdd874e 0x2f640df84f10a66 0x12f466582db1032 0x1ea416185e51036)) (q (w 0x2e1407880130022 0x3dc5c24b9199ba 0x26ca5c8cb91199e 0x17941b084110096) (w 0x2e4666f8b909367 0x2e4266ec3611041 0x13ec4154b918676 0x338e016871499c3)))) (q (q (q (w 0xe7c5468ab9100d 0x11ec24e838306b2 0x185c4d486c9019a 0x10d421486e30dae) (w 0x17945ec8b4309e2 0x2cc3f3880d0586 0x3441d38cdb0f0e 0xca40638ccf01e2)) (q (w 0x206a1c1c71519c6 0x333c3d48383097a 0xca438a80c701e2 0x2e4409d40c799c6) (w 0x2db2063c0c70e2a 0x4ec38a43838bca 0x1d92214c715170a 0x201a546c7630652))) (q (q (w 0x196a55cc8210652 0x109c1668a2b1626 0x206c40c8ae30f0e 0xbd40168329154a) (w 0x333c07880d1060a 0x196e38a842901ee 0x101c2068c231571 0x302429c85911022)) (q (w 0x23b461c85d3186a 0x13c436e86db1406 0x17940a982cd19b2 0x1f9c402880d0e2a) (w 0x206c40c87870652 0x332c1948aa50f52 0x196c19f8237005a 0x10a407880f7199e)))))) (q (q (q (q (w 0x2d2a063c715018e 0x1e6c0aa84298ade 0x1e743d1875b046e 0x8d463a823303c2) (w 0x179409f87810022 0x2b6232dc0c700ca 0x1e0a515c3ab0742 0x196e32d87890656)) (q (w 0x4f2552c5370a5d 0x1e0c55cc0f100ca 0x196c06387890656 0x2994195838a8cb7) (w 0x2ae655c80c68717 0x31a571c1e118e1 0x103c6554b1380ca 0x4f25a1c4c702a6))) (q (q (w 0x4409f4b139626 0x2e46032893f170b 0x2c42638c0650469 0x2c2c45e8b118b5e) (w 0x230426387171302 0x22ec0a88411117e 0x8cc436824d0eee 0x21fc63882f91536)) (q (w 0x4fc05f80130022 0x1ef4416888f00ca 0x2ae432d80c71722 0x2e4658980f701a2) (w 0x16bc065809b0535 0xb343718cd90c2e 0x54c25c8cd309e2 0xb34017409b8bca)))) (q (q (w 0x1f0c3e2841102ae 0x1edc3d8875d0f7e 0xbe04d87a70f5e 0x1ecc3b6815314e9) (w 0xbe2a7802f10c6 0x224444b8b4310c9 0xbe401787b50ede 0x4c0088a9b18e2)) (q (w 0xce409f80a9017e 0x34455c865b005a 0x2e442a78b1301ee 0xc54126823700ca) (w 0x17c0c70c4e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(13,31435539658194322999943185),(21,129660024460957366941220875),(22,12215115830),(23,68915671620069880029765695),(30,66498447071048940483936400),(33,95),(55,95663820357678),(70,15089733922307694649371),(99,842273197554663487),(129,127006881923177),(131,703177750965524787600633831443),(138,819705164121686048),(154,11142585555746422120490),(155,11142603614676092059695),(156,12618090912057635037206),(184,14905419600110310195234),(195,13208413748962376736809),(197,1324087980348211239),(198,1324114368627277863),(199,1324114369164148775),(220,101716571013289),(228,264949393987766175309473579026),(232,6862832853051513225232),(234,163425616307353245216382533642),(235,10994736874783114616842),(236,10994736881380184383498),(251,63475320946320323218677814),(252,128452353101016640017219596),(260,1058470169796755610),(306,480499473734255572127530993735287724851229),(307,11289920813158069854226),(308,11289920815357093109778),(319,8671010157771131052174),(324,14942272563556993196059),(326,102816485294234),(329,102816753819818),(331,16443408573),(337,3468402267056396288026),(341,3468267142023601340442),(375,986403780672577695),(376,94904034426425421198606367),(407,14757679017633627095070),(408,133048558034961),(420,14794739153262386675778),(431,133055538471123),(433,1468220762757857351),(434,1040456873416532166),(435,1468229559387750471),(436,1094503916765896911),(449,3394592767814343589910),(453,6715425585332479049791),(456,128107534688406),(460,101167352037535),(462,7969930299079226622057),(466,986391685037899933),(467,118209916428351),(470,12618090912057635037254),(472,12175256455500821782538),(473,12175328513094859710474),(474,12175328519691929477130),(488,126034501605920164077453324),(491,129207784546474),(495,409872648215175194),(504,100949253964441708053258310),(510,37783396497499936803749944),(525,133055739773139),(532,37783101309054660464869393),(541,12470404365078758055954),(542,2312442308819152052944432278290450),(543,100059182276639),(555,127006881423459),(558,133605831155925),(561,133605831123122),(564,571996609764109536384279568406),(575,8412692696942356586638),(578,1657454962584191024),(582,1777878),(583,62476231120297846563905718228315865154),(594,1058470171944501402),(605,96768768655505),(612,2515266406971510306941989988876316),(614,1026942225773822109),(616,14832844956),(617,102816283861146),(635,11585118260682304167978),(638,194620672491619),(639,194621209362531),(640,194621209395299),(642,15705358563),(643,16242229475),(644,16242262243),(660,15637995687),(672,708130115438011183268981104654),(676,13282196222757367775272),(677,16443408569),(678,15638003880),(681,1040450824827379878),(686,10551929453568162258970),(702,819702964561371159),(703,13429788193594314162220),(705,15906472108),(708,12987016794579109904433),(716,1058449279075868826),(735,13724918087124272185396),(736,1094503917571113162),(738,16443654356),(739,16443654324),(740,16443408564),(755,28991799358),(756,1751936541212688394),(757,87421711761550),(758,1769950939722170378),(759,1787965338231652362),(760,14315123789751604543522),(761,2312442300355490579888528234397714),(762,1823994135250616330),(763,1842008533760098314),(764,15089887040847405711394),(765,1914089222441615402),(766,127008760971415),(767,3514655),(768,3547451),(769,932356186829086879),(770,14499591230488700059682),(771,3350797),(774,3547409),(776,1094503917571219669),(778,3514649),(779,3547417),(782,3547421),(783,232760535631260920716745457686),(787,125356406612143),(788,3547423),(790,14647165183078376472610),(791,14794739135668052885538),(792,15089720410960399024158),(793,30226318708691662164000839),(794,128452353245149422426865676),(795,16309330098),(796,3186983),(799,3350823),(800,11031603344631304355874),(803,3350827),(804,3187043),(805,13023680565607273906190),(806,1765467132646457383),(807,15503999119),(808,20334755902),(809,3547439),(812,1058459725644046478),(813,842273196614344728),(814,98967925784622),(816,118211594543306),(817,1089973376687194255),(818,252559717282669742849288978442),(819,36390740160449585979688762501423775776),(821,3547447),(825,3350841),(826,3121467),(827,3468267142023601274906),(828,102816283893914),(829,56524034363536096271450254),(831,1062978719844098255),(836,4464634540575400001568),(837,3219811),(838,16443482301),(839,14647165200672710262850),(840,3039575),(841,14942313105852063088706),(842,94905289007684416478355482),(843,27808651491856696322809878),(844,47833453879327),(845,15052993570294320398402),(846,111225787617547597250273360),(849,1022601344229814079939884572759),(850,70730683825120790760251596),(853,1040433780585029799),(854,1040451374918820039),(855,1612380482799722594),(856,4169450606599028211774),(857,3481935),(858,3514703),(859,3187027),(862,826976288808761382545797021775),(863,202866204311632),(864,2515308503280075497729613917339700),(865,103916332564659),(866,3514711),(868,3383643),(869,8707921672962785788108),(870,206723823378548),(872,3514715),(873,222108463186019),(874,7932937716893443678254),(879,7711018263581756178454),(880,32342234076958386819817534),(882,1053945129088696474),(883,37783101309054662612598832),(886,1040450275608510671),(887,2974055),(888,708130115142863265445177409553),(889,100616052662414),(890,508958439100383249),(892,13318999609771288756258),(893,1860046026913366058),(894,3416427),(896,3481963),(901,13466573562360965169186),(902,1382641371768307722),(906,100067236364351),(907,309521584070549423609587621913),(910,3121523),(911,3416435),(912,118209245339802),(915,13651113095330943262770),(916,972895727750733974),(918,711654505246343185),(921,134704604553426),(922,133605831188693),(926,1906742119637174596216205915406350),(927,1589832797848731696),(929,8412701699742960402574),(930,4169432586699873189905),(934,13577348635934461657136),(935,1693422187489157224),(936,10551947470165694996502),(937,28186492990),(938,28454928446),(939,12987070842173691510864),(940,556749474090266561228193417926154848944138),(1127,1094495120471548102),(1128,1504246261309063238),(1129,1504264403250921542),(1130,196819561537603),(1131,196819561537571),(1132,125359158403281),(1133,113813010628689),(1134,113813011112078),(1135,91276186993368266130579473),(1136,3383655),(1137,3383583),(1138,927828394320977935),(1139,2941231),(1140,783714856519188508),(1141,103366643826715),(1142,3449209),(1143,3088753),(1144,14564360401),(1145,1094503917638443206),(1146,4464634535077707448352),(1147,4464580491881373696032),(1148,4464634535076902141984),(1149,1693419988130340967),(1150,8486484160886587252763),(1151,2892063),(1152,106691171848117653227094030),(1153,28723363902),(1154,23287545918),(1155,3468267126628559306774),(1156,3468267126628559273998),(1157,27716730942),(1158,544999332894982200),(1159,1558314196654440474),(1160,51683221176382),(1161,23690199102),(1162,51682415722528),(1163,117653516001335),(1164,12214255646),(1165,126453501706321),(1166,86871082934302),(1167,3481959),(1168,1914086473058533414),(1169,4464634545523806421054),(1170,3088695),(1171,1058466873409683663),(1172,4464634540575399854136),(1173,1040456873416392902),(1174,1094495670428688586),(1175,114363102445719),(1176,8523422700980246069390),(1177,8412692695292820635790),(1178,2535581007247460636867287574519822),(1179,13208413754460270772294),(1180,36574175471425634928410672),(1181,1026937277300465809),(1182,188574365286456),(1183,1058448728514674830),(1184,91277699689437103546294314),(1185,1094477526137757846),(1186,2535581007247054731934273276076046),(1187,1094478076094898346),(1188,119857237327965),(1189,232747236229651964539936358414),(1190,232749654376493142173167067150),(1191,544999332425220152),(1192,103370832354882263361699855),(1193,932355637073027214),(1194,101167351095319),(1195,1585329197549821969),(1196,100949106390486919353589774),(1197,708130115585585138057680773134),(1198,12987435648587183677472),(1199,91277847263391892245962766),(1200,127558852591791),(1201,32039412254177977467813898),(1202,968374535870169230),(1203,1094498968695120022),(1204,14020088512500382261301),(1205,13577348635934796931113),(1206,5829873757557658968094),(1207,13577312602188029493265),(1208,8412701704141543784598),(1209,309521583996834513706021339174),(1210,37783396483988588098682928),(1211,102266998014131),(1212,101715497107598),(1213,1044962122311065775),(1214,209463274078240),(1215,932341340871843994),(1216,36574286102342783025283097),(1217,3514721),(1218,3449143),(1219,102266796490815),(1220,2892123),(1221,3416379),(1222,2580767),(1223,3121499),(1224,264946977058585755721895387150),(1225,2028448957264014187371642338213922),(1226,1040449725382910154),(1227,3481903),(1228,247613398103517356855681761290),(1229,4169450606599028203552),(1230,117661569892447),(1231,100066161844271),(1232,11585361456711785209882),(1233,10588710352276196474902),(1234,3449175),(1235,232759024105051520956086034446),(1236,3383639),(1237,109412145684622),(1238,2547999),(1239,102266258841655),(1240,3468267135425726169102),(1241,279805581928440306662245580817),(1242,2892119),(1243,3416445),(1244,963869287847886934),(1245,932341891634380959),(1246,14315123807345938333762),(1247,98967590600828),(1248,986391133402873998),(1249,28412671625756449282711574),(1250,1062978718233223343),(1251,932341340804694166),(1252,381132867843024945416319464148066944294922),(1253,37783101309053561758547985),(1254,1035891143395270680),(1255,4169387542459007107086),(1256,103366643630131),(1257,1094504467595583658),(1258,1585317652208418848),(1259,3383631),(1260,2892111),(1261,13023824698389683552270),(1262,3416411),(1263,2842967),(1264,968388282987126926),(1265,2744607),(1266,102266259619903),(1267,391857152744226838),(1268,1044962120432017583),(1269,1040432130981970062),(1270,8486484121853924925523),(1271,8929260079443331440723),(1272,13208413754460270542886),(1273,69519064159294926082064414),(1274,96218408820878),(1275,8929278060856559296542),(1276,118211795869846),(1277,1026938926433427615),(1278,16309330130),(1279,34760417766588171531444286),(1280,102816619602090),(1281,3481969),(1282,15906513068),(1283,14295900304),(1284,12617996332616565317663),(1285,3383659),(1286,37783396492999086157127754),(1287,118761685827751),(1288,127007553347726),(1289,896342341883292443312474710090),(1290,12416630957),(1291,7895927124159992872990),(1292,3449203),(1293,8634058125027915120782),(1294,34156139382762341008801834),(1295,3383667),(1296,1053962723422486682),(1297,8486484158686758821927),(1298,3039601),(1299,767575416430541658444316205106),(1300,226507516346424),(1301,247615514129579598823826194466),(1302,113812742193233),(1303,102816753819802),(1304,1585335794619645981),(1305,11474154062865580212238),(1306,2028404386284037923462673126932490),(1307,29922832695026113986052106),(1308,86869271273502),(1309,12322933999678222057486),(1310,3468267142023601340458),(1311,38884503164324103881536376620697714718),(1312,91277847263391892178780174),(1313,111227005084638763425333278),(1314,114363102060686),(1315,13651153631026661179442),(1316,36573843245363831035445270),(1317,1053944579131490446),(1318,27506014208585616442236954),(1319,121510196510876),(1320,837765196256469035),(1321,1089968428347703312),(1322,1089970077414260850),(1323,837768498281513018),(1324,102816149790893),(1325,990912328639144095),(1326,56523923687580202316316702),(1327,711635265403674654),(1328,66196326350660617758793871),(1329,73147945028897312072712335),(1330,810742502202261534),(1331,1693419988129865753),(1332,87421510336535),(1333,13208332681418425950255),(1334,113810192195734),(1335,1711436585663037469),(1336,133605830893746),(1337,1058466322848465038),(1339,1094503917571063974),(1340,194071923327032),(1341,299615645461909780388376682513),(1342,1657386792259018769),(1343,1693419987928932408),(1344,8412701700842472407194),(1345,1094503917638443174),(1346,96216797241383),(1347,1058448728581857422),(1348,927808048926761015),(1349,1657386792259026961),(1350,819750799357239312),(1351,1860043827621675046),(1352,842269349196808334),(1353,1094498968359354550),(1354,13651108582383788974135),(1355,12507342870528068485154),(1356,121510465020114),(1357,70730204160225930347012238),(1358,103915594293390),(1359,96218677321870),(1360,13825089553),(1361,360331405865566240),(1362,127008760971369),(1363,68725584150560),(1364,102260017848378),(1365,102265050841121),(1366,127008760471591),(1367,4612172458868217217053),(1368,927808051544481870),(1369,1058466323049865370),(1370,1657421977235587152),(1371,14020088508102268911676),(1372,6899902026671155552319),(1373,279807093712971690645738094662),(1374,113810661957786),(1375,1094495120404332698),(1376,13577366650333239574576),(1377,3449191),(1378,1040449725315760270),(1379,118211594215574),(1380,14430126247),(1381,1026942225639637192),(1382,936862535503962271),(1383,118761685573782),(1384,120410617782426),(1385,118211594543254),(1386,1630427866859126826),(1387,1026942225236984008),(1388,247615514129579597174357114890),(1389,1094477526070509718),(1390,102815948423322),(1391,232760535631337505000222089233),(1392,32039412254177977467813903),(1393,8670987648019868377263),(1394,2914900850256788987918),(1395,1585329197549879313),(1396,3023201),(1397,1094495120471548054),(1398,319899157859336450803496869196132342038545),(1399,1094498968963555482),(1400,1058466322915647686),(1401,157786227572768),(1402,86441406115155582617075737),(1403,2842911),(1404,4612231017210527072312),(1405,51683221028896),(1406,414378999843176470),(1407,1094498966815826037),(1408,562999986703908926),(1409,109413152407694),(1410,2951758292564691861526),(1411,36574175471425633317552145),(1412,8634067138824709456076),(1413,414381199000338458),(1414,986391685037965471),(1415,13356005721448725102666),(1416,133602609111123),(1417,6899902026671155527743),(1418,1540347077346385942),(1419,1026942225236975816),(1420,157786227474464),(1421,86441664356061815668711446),(1422,36574175471425634928361504),(1423,936845490254913676),(1424,1040449725517127830),(1425,4169432586702826373168),(1426,120960976576539),(1427,103371275130783227919425558),(1428,936862535235395729),(1429,1099011914909311159),(1430,1657386792527913033),(1431,932347937874485393),(1432,986376289995956366),(1433,986375740105826446),(1434,95660598894623),(1435,127008023134358),(1436,133604757151925),(1437,3121511),(1438,1657386792527921231),(1439,1585318751183118368),(1440,1711498158918238300),(1442,28413114347620815381717014),(1443,27918057534),(1444,563001634628829213),(1445,4169450601098382671889),(1446,567652471836953652352421959925243681923154),(1447,4612208487665236181021),(1448,129207783759947),(1449,25569247294),(1450,4612208495364099768382),(1451,129207784677578),(1452,1040428282691272873),(1453,127558852821191),(1454,15571149026),(1455,1094500068944937170),(1456,13960339658),(1457,4169450606599028310096),(1458,1058470171944542412),(1459,12617996332616565317657),(1460,981886984019689614),(1461,1044962122311000233),(1462,3468402264857372786710),(1463,3468267141473241481242),(1464,129206576603341),(1465,202866204213280),(1466,3468267139824309649430),(1467,36573474310481806752948246),(1468,36573474423075646063656985),(1469,14497276114),(1470,15975159621249294188566),(1471,1089990971020861590),(1472,109413756493990),(1473,12349530290),(1474,91819959640206),(1475,8966176092744169717970),(1476,100617260703910),(1477,127008023134391),(1478,127558852821199),(1479,3468348217262992523278),(1480,6899902026671155134527),(1481,15503999081),(1482,127008761307302),(1483,118208171557006),(1484,1058466873409659034),(1485,93694961032856553415655455),(1486,36574175471425633317494801),(1487,87971601760401),(1488,10738720922),(1489,1058466873409667279),(1490,20771479616325677961960456857401491490),(1491,13577366650333239771215),(1492,120960976511003),(1493,104576695506072249255059485),(1494,103366642786331),(1495,118211594076303),(1496,1765467134794203207),(1497,810743601982406702),(1498,508958441114034238),(1499,1777869),(1500,14564360391),(1501,114852565094406983399596124),(1502,8929206035155875692742),(1503,58654720914826119644473983964648112162),(1504,4612208487667383894048),(1505,14020088512500382531669),(1506,1094504467595583690),(1507,932333094467453073),(1508,1044962121573015718),(1509,12322848430735546228806),(1510,846853145309238580850876645446),(1511,990912328102043805),(1512,127007486197902),(1513,87971601793169),(1514,940945655644502052921225642029),(1515,13872514559910773325917),(1516,95667980976161),(1517,127008761258150),(1518,918828892789285005),(1519,73450951463264434129682638),(1520,118211594469399),(1521,127008090284182),(1522,133053592027315),(1523,1089973926376063130),(1524,1099011914909311157),(1525,6369280803736156874078513518837819),(1526,833232459302420542),(1527,103367400792110192407535695),(1528,129205167038618),(1529,13577366650333038248013),(1530,916142128071780891859564265587),(1531,120960977158219),(1532,111838699131638170830815314),(1533,8634067138824441004186),(1534,1094477526137757862),(1535,100616052662426),(1536,123315045737121698873409602),(1537,127008090284191),(1538,118761685827743),(1539,423388947876921376),(1540,20771641895413477735266988153133924386),(1541,120407194837137),(1542,1089973376687325334),(1543,1089998115900416159),(1544,111611974123661),(1545,8929070911221921120426),(1546,391857152744218649),(1547,2028384577127457100133599765872650),(1548,4280162592940142247998),(1549,231455318769768),(1550,37783101309060161110507599),(1551,708130114515642441741661061145),(1552,282281160255261593010564563010),(1553,127007553347743),(1554,127005942538418),(1555,282282369181081207639739269186),(1556,9003105606939157643476),(1557,133603213639863),(1558,856682920336854876226505072655),(1559,282282369181081190045405478946),(1560,8929282601847367581903),(1561,1044962122311327951),(1562,1693419987928424473),(1563,932333094467485841),(1564,1657391190909722672),(1565,1058466323519676623),(1566,104575551798932480008347677),(1567,1058470170803519662),(1568,11252964273515818975266),(1569,118761685909711),(1570,2150183031385254387290908018622474),(1571,14020088512500852293692),(1572,12987016786332637962257),(1573,8966176092744169619654),(1574,8375664079363223412878),(1575,34156139324222143325405216),(1576,8412701696994047139994),(1577,309519165923766777377276010522),(1578,64987511112381206024683534),(1579,129207314809039),(1580,8597223195222067519686),(1581,1026942225639629000),(1582,193528073011292),(1583,936862535235526815),(1584,1058448728716075162),(1585,188574365188152),(1586,16617195862012035674647215643683856399),(1587,20771641885508748347590385332159676450),(1588,3468402267056396386336),(1589,1094478076094881962),(1590,122105197404643204859756578),(1591,96768768532622),(1593,1026938926433222798),(1594,96218408689806),(1595,13023824698389683585038),(1596,11812593834),(1597,70730204169238078947467406),(1598,14020088505352482938909),(1599,846776797316358304),(1600,6715380516892961021969),(1601,86441553689108172293513230),(1602,8523422699330979070151),(1603,114363102445713),(1604,118211460325521),(1605,127008761233447),(1606,14020088509751536091181),(1607,118208238706830),(1608,1896072624640639014),(1609,13651113095330338922551),(1610,1040432681274695830),(1611,37783101309035967693430801),(1612,1094498968963571890),(1613,8966135553749580988598),(1614,2028404386888390116774549011972106),(1615,8486285979412702101550),(1616,8486340022608230563896),(1617,101716034052246),(1618,1040455773166624934),(1619,6936795525814831874208),(1620,1612398074918617126),(1621,37783101309053563100856352),(1622,6863008549519725232191),(1623,1878064824006098994),(1624,15975159617400802197542),(1625,93695994050526330485137446),(1626,125908511481958),(1627,1044962121573064870),(1628,837755298839748666),(1629,13060772240176380764199),(1630,986406528444915871),(1631,224308023312483),(1632,282281160255261575416230772770),(1633,968370137890807953),(1634,309521584070553923360387235865),(1635,4645058068870612903661441959280657),(1636,118209245347999),(1637,100067235987519),(1638,986391685037899935),(1639,981884786002575423),(1640,14631010397),(1642,1089984367642452046),(1643,1089950282781990928),(1644,4464634533976249663520),(1645,963870387493060671),(1646,7600878270131204579382),(1647,100066228953135),(1648,8486321992267675230262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546917,get4 s2546917 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546917 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26e1d484111439 0x21a214dc0b313cd 0xd3c2128cc7159a 0xf0c0a8877306a6) (w 0xd4c3dc87731116 0x2ae432d824d005e 0x153c58980f701a2 0xcfa017c0c71722)) (q (w 0x8cc17b801112f2 0x194589802f18f2 0x145c5ae402f818e 0xbde2b689c482a3) (w 0xd3e417832b0fbd 0x155c2c684f91549 0x1b744158a0b1406 0x255c20c8b070dae))) (q (q (w 0x20cc2b780630eca 0x5344168821106a 0x3362212c5e50656 0x1e943f081531472) (w 0xbdc3ee49798fc6 0x28762b787dc85ef 0x7844e28aed05fd 0x2d2c2b6856f105a)) (q (w 0x20d43b2814d0832 0xcfc11b824d069e 0xbc32d80c70bca 0xc5419c8a758656) (w 0x128c5858824954b 0x12c466c81f7084e 0x260c4ae41f781a2 0x155c034805b0e06)))) (q (q (q (w 0x128e0e184f9189a 0x287c3d58bf51049 0x336439784c7096e 0x16a441885b10ba2) (w 0x20b42b781f70946 0xd3c41a81e1029a 0x20cc55282fd18f2 0x29d4161828b052a)) (q (w 0xbc32d80c7062a 0x2c7441541f78656 0x1094007840d0a66 0x53411981c303c2) (w 0x20cc0da81bf0372 0xcac2f2834f05b6 0xbc32d80c70586 0x78463c442583ee))) (q (q (w 0x2adc53ac82d12bb 0x131c27886d9136e 0xc641a787ab029a 0x1794212833f060a) (w 0xcac017865b018e 0xe2a212c32b106a 0x7dc21282470492 0x2d2a0fbc02f018e)) (q (w 0x30d4604442582ae 0x280c4768c390ba2 0x10944ab86dd0db6 0xd3c3f287e3059a) (w 0x179411b824d0ebe 0x1f1c3e5865b018e 0xbc0fb87d70f9e 0x2ae60d08232954b))))) (q (q (q (q (w 0x2c1c25187db0c9e 0x7843ee85e502ae 0x148437785568947 0x16a43ed89f70a72) (w 0x8cc62681810342 0x15bc251875f00b6 0xa4c0e181e10fba 0xc5419f828b052a)) (q (w 0x12ea377c7e50fc6 0x76c5328b078326 0x2c4c02d82309627 0x297425181b89627) (w 0x130c2f18305067e 0x109411f81710d26 0x16e42dd854318ce 0x23b42e88c350ba6))) (q (q (w 0x255c36c86db136e 0xb343778b130ebe 0x17941a787e30fca 0x1f1c3e5865b018e) (w 0xbc0fb87d70f9e 0xbdc2c8402f954a 0x2c63740c79582 0x5cc0bc8a5c83ef)) (q (w 0x80c63c42f7840a 0x108a101c27105f6 0x13ca210c4210696 0x79c0dc4423881a) (w 0x14e42c741e782e6 0x240c35a83f28947 0x155a32dc4e10752 0x1f52377cb470dfa)))) (q (q (q (w 0xea424e4a5d8752 0x2c4e07a84a8954b 0x1532358c56f0d61 0x2e460df8b43872e) (w 0x1f52637c1cf0aad 0x54c3c14c71896e 0xe3c4794cc78f4a 0x6fc15f4397872e)) (q (w 0xd443568b5e99a7 0xde43ec86ad877e 0x46c4b64ce38a06 0x2dbc4c580d105d2) (w 0x7f40ee89e5168e 0x1f946698a6503fe 0x169c2e1847104e6 0xeec1ab8735088a))) (q (q (w 0x4c5ae899d19c6 0x1f341bd8373002a 0x70c1bc85030fb2 0x2bbc1ab447184aa) (w 0x140c3ec85c38776 0x11c417c83730d5a 0x11c61bc85030fb2 0xdcc1ab83bb0891)) (q (w 0x11c42d6846306f6 0x1532238c5030fb2 0x15942c18b5d02e6 0x140c23883d706e6) (w 0x1ab653882bc88e3 0x2aea4b6c3510b05 0x109c040875f0822 0x1f7c2a68b5f0376)))))) (q (q (q (q (q (w 0x25b41ab83e507ba 0x2d7429b864f0012 0xd643ec87d3133a 0x8042b683790fa2) (w 0x140c238856b178a 0x78a100c37306f6 0x11c62d4826f0342 0x8e411d80ad0be5)) (q (w 0x19ac10f82b1055a 0xb742e7873b0ca6 0x1f240f18715059a 0x1f1c0d181a10f96) (w 0x1f8c0e181810fae 0x14dc2cb87df0f06 0x11c42d7827911e6 0x140c100853502f2))) (q (q (w 0x16a423185c888e3 0x29940ef86ab0e77 0x140c29a81b708e2 0x14d2238c20111e6) (w 0xbdc13946ab8d56 0x1aaa4b6c179033e 0x1902355c5030402 0x840ec82c70596)) (q (w 0x19ac10f8223055a 0x8f42c7871b0ca6 0x1c5432780810ebe 0x1aac16e82710f96) (w 0x16a412a896d0f92 0xd341ca839b0b92 0x1f5c3e387e30a9a 0x6dc0c085370a9e)))) (q (q (q (w 0x15b410088f30a6a 0x8140f481790fbe 0x15941eb85830416 0x1002100c50308e2) (w 0x2f74040447180c6 0x24843aa4641810a 0xe542a646ab89f6 0xb7401689869243)) (q (w 0xea4460496d8646 0x2aee387858c933b 0x148238ec71d0bbd 0x9dc15d4b3b9676) (w 0xc8418f8a6484ef 0x334e10087e097bb 0x8ca671c0b30f05 0x307a672c1bb036e))) (q (q (w 0x6540bf4c1f828a 0x3342673c5150a0a 0x174a674c4b10952 0x10542c28c090596) (w 0x33ae27685e10bc6 0x33b6417840d1041 0x2082677c0d70f55 0x15f44114cf180a6)) (q (w 0x28262738a088afb 0x261a09cc4df0271 0x138435e4cf380ca 0x2eae2718baa8d7b) (w 0x256a378c4e90de1 0x13845f744e389c6 0x1506273854092b7 0x28da4cdc4db1335))))) (q (q (q (q (w 0x27f45af4a3782d6 0x10f61a2843c96bf 0x27fa5f7c3431889 0x55c53d49ff89c2) (w 0x7560b381d494f7 0x2e9260ec4db1839 0x143c6334ba58a22 0x30262888c08988b)) (q (w 0x269a00dc4170035 0x10c64f441789ce 0x139e2738758934f 0x138a3acc4d916cd) (w 0x137c1d644e3864e 0x15061958540875b 0x108a51dc4db1475 0x136c4e7442389b6))) (q (q (w 0x2d9e26d8bb4939f 0x2a6a370c4e10dc1 0x137c3514a9b80d6 0x17bc305805689bf) (w 0x2ed60058bae8d47 0x2074633c0af0f15 0xeb42d8893c993f 0x33d625884a8927b)) (q (w 0x1d0a67bc4fb0a41 0x17945574743877a 0x21d4207877e955f 0x1d7420787b099f3) (w 0x33f61858aae99f7 0x33fe16c82d702fd 0x14541a985190d95 0xb6416b8bb29a03)))) (q (q (q (w 0x21d41b088b89a07 0x341e00582be9a0b 0x15325a7c5e5169d 0x255a684c52f17b6) (w 0x14dc2e987391306 0x1d7c3ef87e30f06 0x3c02d806513d2 0xc9c2f282bf0586)) (q (w 0x8cc005823312da 0x343668382329a17 0x1f8c3c18b9d0fb5 0x16c032875f0fbe) (w 0x343416183270bca 0x342e4b68d0b0466 0xd8429c8c6308f5 0xf6401f4c638bca))) (q (q (w 0x2efc1428c2e9a1f 0x2efe36d88ed11f6 0x344645c85391199 0x342e4b6819d1a15) (w 0x15ec36b8bbf151d 0x131c67e84f10ade 0x2a3e29c85e50616 0x201c3b180610de5)) (q (w 0x50c689c40d0832 0x25b42f284f109da 0x342c40a82dd13ca 0x302c4054d15864a) (w 0x302e26384b70f52 0x1ce44c18d15134e 0x279428e85390ba6 0x342c40c881505ba))))))) (q (q (q (q (q (q (w 0x3cc5ff4d17864a 0x1ea4405815d17ff 0xcfa68cc4c7096e 0x16a43d482b502ba) (w 0x140c182830b0a5e 0x16c460488170bc6 0x14dc2a285430b5e 0x26dc47685d30ba2)) (q (w 0x205468a86d90db6 0x204440c88050fce 0xb744f28d191a2e 0x346e192896d1a16) (w 0x23b42ab8c351981 0x347636b86db1416 0xdc40380610105 0x13b43b18407081a))) (q (q (w 0x340c3c38d1d12ae 0xc141708309067e 0x17945dd8ab712d2 0x206440687e712da) (w 0x57419288150ade 0xb8616e8d0b13ca 0x101c2068c23100d 0x1d2c4c184ed1a3f)) (q (w 0x204440a85e505c2 0x342c16e89e51a32 0x33f2170c32512da 0x15bc17087a917b2) (w 0x345c40a8d1b1026 0x42a170cd0b064a 0x206a039c0cf00e6 0x42e1928d0b05c2)))) (q (q (q (w 0x62a170c1e30ac9 0x2a3c302818b8c76 0x33f416882cf0af6 0x50c0ae87a90f0e) (w 0x201440687e70646 0xb744f2810b1036 0xc9468588151032 0x18140c58520951f)) (q (w 0x20343f38323177e 0x15ec40c8539100a 0x178414286d711c2 0x15bc68a86d9136e) (w 0x2a3c19f8305102a 0x206c1618d191022 0x25b468582dd13ca 0x309a0c5c10b064a))) (q (q (w 0x6a40d685211872 0x311c2f085b90316 0x1b644708a03136e 0x15bc68a86d70dba) (w 0x3464402880d0af2 0x25b416e89e51036 0xc1440a88190a72 0xc944088a8f067e)) (q (w 0x62e08582c31a16 0xf640878207007d 0x184200813d0106 0x103420c88070ec6) (w 0xcfc0c58b63080e 0x17944088539151e 0xb0c68c8819102a 0xb744f2881b0216))))) (q (q (q (q (w 0xfe192896d1a16 0x90c16983590035 0xdf432b866d1896 0x16c46048605102e) (w 0x164c2e681ad050a 0x2d8c2b7857b1026 0x20343f3880f0646 0x1b745018819100a)) (q (w 0x347c27686db11da 0x206c68c8815007e 0x279408585e512da 0x6e685832505ba) (w 0xc1418588e9067d 0x26dc00d85cb0bc2 0xfc68f84ed0db2 0x42c161881b1a32))) (q (q (w 0x342c4f288151032 0x25b419282dd0bca 0x274c0fd81e28037 0x192427e859f102e) (w 0x204c16f82830be2 0xb74560857b0bc2 0x1474192880d0fce 0x6c11b85910ada)) (q (w 0x287c19285cb1036 0x280c36c89b70dae 0x15142f284ed0dba 0x1744604881a807f) (w 0x1f9c2a28543007e 0x1b6c4768325100a 0x13b436e8a030b22 0xfe00d82370bca)))) (q (q (q (w 0x2062041c6f90a91 0x206a01fc325007e 0xd64299410b9816 0x1e1c0ab89e7021f) (w 0xafc05486d51012 0x347c68182530366 0x25b400d82dd13ca 0x19720c5c3250ec6)) (q (w 0x42c0c581791a32 0x6c4b68d1f007e 0x14dc19282dd13ca 0x164a01fc325102a) (w 0x279400d82371a3e 0x1afc01f832505ba 0x206c40a8d191a3e 0xb744f2896d0bca))) (q (q (w 0x1794591403f864a 0x206c68c801b046e 0x14e44b682dd13ca 0x205401f88111032) (w 0xcf440a8d13064a 0x25b419282dd13ca 0x1ac379403f8036 0x93419e875f0ed6)) (q (w 0x62e0ce83988217 0x6c4b683270215 0x42e20c840d007e 0x1e0a103c0691489) (w 0xc8e4f382df82ae 0x27ca103c207007d 0x8dc15f8181033e 0x91c53282d70216)))))) (q (q (q (q (q (w 0xc9c00d803f0492 0x100c1ac832592da 0x81e01f8069040e 0xd641b089e90fb5) (w 0x1f6c1b0832487b3 0x91c53282d7192a 0xc9c00d803f0492 0xc8c3af432592da)) (q (w 0xc9c00d803f049a 0x28e42cf43238152 0x9541368a1f0fc2 0x164c15d84f90e1e) (w 0x1f6c29b819f0a6a 0xc8c1ac836107b2 0xb5c0858237064a 0xfc124824714ca))) (q (q (w 0xc8e4b683270036 0x1e0a192c5390fc5 0x1c644c183d992ae 0x32543ed83250b26) (w 0x1d7c08582370bca 0x91c53282d7049a 0xc9c00d803f0492 0x1f4c061832592da)) (q (w 0x1f444b683270646 0xf62103c327040e 0x934193875f0bca 0x27a2191c03f0036) (w 0x164c29c87db0026 0x8dc19186dd1406 0x24843f1896d0216 0xfc103801b0492)))) (q (q (q (w 0x1c4a085c325064e 0xf5c2c142079836 0x14e446443238aca 0x22ac0bf4325916a) (w 0xafc115813e87b3 0x6c4b68339067a 0x221a32ec10b007e 0x1afe441866d8b62)) (q (w 0x25b408580bd0cb9 0x62c16b86268217 0xea42ad465d9146 0x6c32e896c8dab) (w 0x4fa00dc10b007e 0x6c3ef403f867a 0x23da00dc3270216 0x5fa085c5e5081e))) (q (q (w 0x2802193c317062a 0x29c232ec17903ca 0x66428246f984e2 0x10cc2ce47198e76) (w 0x25b62638cd891d3 0x15bc27d8b3b0bbd 0x27ce28a8cfe93cb 0x22ac45385b1115d)) (q (w 0x5fa591c17f151f 0x9ac0bf4b3b8a2a 0x1dec2088870977f 0x231c2d888c297b3) (w 0x167c512858e9817 0x305a512c4fb0a72 0x1a0c1884c1783da 0xcac3d5462d8c5a))))) (q (q (q (q (w 0x2d2c3af46838f4a 0x5841a781430bca 0x1e22613c987005e 0x309c1958765084a) (w 0x15ec187868302c2 0x261c01785e503e2 0x17944ab4c39869e 0xdf42db808299fb)) (q (w 0x133433385a11776 0x12ac41884270962 0xe7c1208abf095e 0x15bc2ac8ac10b1a) (w 0x70c0f08255105a 0x50c07a82ff05fa 0x20a441387e9005e 0xa1c31640838832))) (q (q (w 0x15bc56085dd0482 0x12144e2437d8036 0x78417f8aed1902 0x12dc242c37d105a) (w 0x50c38a8083104a 0x106441387e9060a 0x280c36b8a1f1416 0x33f436c89b70dba)) (q (w 0xbc0b087650f12 0x261c1a78c390d06 0xe7c2ac882c8b6f 0xbfc25681c303c2) (w 0x12dc2ed882501ea 0x109c24283050962 0x16dc41180b108f2 0x26a45058a03136e)))) (q (q (q (w 0x33f436b86dd0db2 0x209c3b287890832 0x1c542f287cb0fd2 0x30e4182834f0286) (w 0x261c017868302c2 0x16de1cf849c890b 0x34407a80c70faa 0x7844ae82ff046e)) (q (w 0x280c4db837d0fba 0x1b5c36e86d90d92 0x50c38a85e509e6 0x1f5c3e38c39060a) (w 0x1214195875f0832 0x261c017868302c2 0x1a411940c7869e 0xd440c983c106fb))) (q (q (w 0x46c14780a714ca 0x309c11b84ab1822 0xbfc17e81e103b6 0x12dc2ed87d501ea) (w 0x121419580c70962 0xbc38a868302c2 0x2092063c305130e 0x31a08dc7d50656)) (q (w 0x16c44194485898e 0x1f82333c8310bb7 0x199e333832b1472 0x1f4207dc0fb05fd) (w 0x173a576c8210656 0x1a45e84c118a72 0x31c080816297a3 0x90a613c987005e)))))))) (q (q (q (q (q (q (q (w 0x1644620c1af1882 0x29d2640c40d167a 0x1b41268c810ade 0xcac3f48827184e) (w 0xc3461c899f0e2a 0x108c36e8a03018e 0x12144c3802f0286 0x25743ee4a75869e)) (q (w 0x1d7c640824d0ade 0xc3461c899f0e2a 0x108c36e8a03018e 0x12144c3802f0286) (w 0x29d43eb87c7069e 0x29d4036816294eb 0x31c0808987005e 0x64c5f4838a94eb))) (q (q (w 0x8c41198c4d03b6 0x199c38a898700d2 0x199e53a8aed0b5e 0x1d1c4768a670f05) (w 0x12143f186670bba 0x9340b146678f96 0x261c01787150cce 0x313a0b1c0c70202)) (q (w 0x8dc12687650832 0x31042c646678bca 0x15641cf88db0b22 0x8c40e181e1105a) (w 0x280c613806d00c6 0x267c36b86dd1416 0x1fa4063830d1872 0x58c1958667104e)))) (q (q (q (w 0xbc0a1834f090a 0x29d457689870e2a 0xbc0a185e509e2 0x20b20b1c485130e) (w 0x3ea242c7dd0656 0x12140f089c5077a 0x2bb40b1856d0ade 0xc14063810114ea)) (q (w 0x31e1a78715130e 0x31e207dc193045d 0x199e0f08163867a 0xbc38a856f090a) (w 0xba46dc34f130e 0xba4cfc987067a 0x31e438a4337866e 0x54201499f933e))) (q (q (w 0x3bc000861a94eb 0x186e22385a681df 0x17da5f4c44716f5 0x1d92069c0d501a6) (w 0x2bb4203841908e2 0x156421184f3073e 0x1d043a58a0b1306 0xbc0a185e5156e)) (q (w 0x70c46d80c7069e 0x261c4cf81e1090a 0x2fdc2ac40d58e2a 0x2c52613c7411416) (w 0xe7c41184ad0162 0x287c50185590106 0x1b7411f89a91416 0x309c27a8b4b0dae))))) (q (q (q (q (w 0x3d43b287890832 0x1a0c08d831902c2 0x35425884c7096e 0xd3c01781430bca) (w 0x78424281c311b6 0x1f2c38a8987133e 0x35607a84aa8107 0x108c203847115d9)) (q (w 0x50c38a85e509e6 0x11c61a78987005e 0x11c43af841909e5 0x1d045058559073e) (w 0xbc0a185e5156e 0x70c46d80c7069e 0x261c4cf81e1090a 0x11c6041832b0e2a))) (q (q (w 0x17940b08ae70ebd 0x261c1a7802f0286 0x11c2041c0830656 0x20e0418683098e) (w 0x131c08d80d50d05 0x2adc1cf84b1096e 0x1b6450589b70ab2 0x31c1a780830dae)) (q (w 0x78424281c311b6 0x20e38a8987133e 0x108a063c5e51891 0xc745df411b93b6) (w 0x8d2238c30305fe 0xe7c2b3448580b6 0x34407a87d5121e 0x16443ee856d05fe)))) (q (q (q (w 0x1b743648a031582 0x10640ab84f30dae 0x1f7c3e485e5047a 0x236e00d87cd0632) (w 0x267e1278251177d 0x236c3af8161067e 0x1f3404187d90632 0x99427849db8036)) (q (w 0x1f3c2f287e315db 0x1f843ef87d70f8e 0x6c3e6808304e2 0x276c3c187a502a6) (w 0x2d0410649db8f06 0x1cc44cf8037136e 0x2efc46d85d10ebe 0x25e43f18a3917ba))) (q (q (w 0x1f844ed82c305b2 0x6c3e6808304e2 0xaea106c7830fb2 0xc5c0bf82d9032e) (w 0x1f3404182fb062a 0x83610687d90036 0x2eea46dc9470fc1 0x1f824bcc5e512fa)) (q (w 0x155c5dd84f90df2 0x1b5c36c8a0b136e 0x1f8c00d87cd0106 0x101c58f49db8ade) (w 0x7fc3ee89db09da 0xb6453281fb03be 0x1f7c04185e505ae 0x55c3af81430386)))))) (q (q (q (q (q (w 0x2e0a58ac01b0f9a 0x2c5419f8b41933e 0x54c3af87a50632 0x1f34041814302ae) (w 0x2e0a58ac7d90036 0x14d43ed4c27977e 0x28e42cf88fb09f2 0xafc3f082550026)) (q (w 0x309c0cb8bfd0576 0x6c3e6808303be 0x309e3f187df0fb2 0x17743f084f915fd) (w 0x1f742b789790aae 0x287c4db88ed184e 0x1b5c36c86db1416 0x20c2f284f10fc6))) (q (q (w 0x70c3ef801b0f9a 0x2e042994aff962a 0x17343ed85370346 0x2efc15e4b8191f6) (w 0x832613c011032e 0x1f7257fc78315fe 0x29940ef84f113b6 0x2c5457f82d705b2)) (q (w 0x17943ef820d0386 0x1e0c00d87cd0106 0x70c4ed84f0841b 0xc5c46d49db8bca) (w 0x299404187e312f2 0x6e400d87cd0526 0x236e10687dd13b6 0x1f442068c770845)))) (q (q (q (w 0x141c4f5804100d2 0x27142b2839f0406 0xa4c0dc8a6505ee 0x20c2f288db03c2) (w 0x236e106801b0f9a 0x141c64a800b13d5 0x78417b85650406 0x2992101c01b0f9a)) (q (w 0x78404182031402 0x25e6106801b0f9a 0x1f441ac84190235 0x10403485330ebe) (w 0x8d428381bb0496 0x25e40c88bfd045e 0x17940f082030646 0x83400d87cd0106))) (q (q (w 0x306c37f411b91b6 0x15bc4fb85390aae 0x28fc3ed41918fba 0x1f7c16185091a12) (w 0xc5c17d82b5128e 0x6c3e682d714ca 0x10e621c85e88407 0xd407a802b0faa)) (q (w 0x181c2fc830d0f4a 0x148c1bf89bd0d36 0x85c109821b079a 0x163c2c68453047a) (w 0x280c2d085dd12d6 0x1ce44708a1f136e 0x173c39787310e6e 0xe7c3f28a3907fa))))) (q (q (q (q (w 0x141c2b2856b0ada 0x1f1c3e7851d0a72 0x1f8c00d87cd0fae 0x1f2406887e103d2) (w 0x34242b287db05ee 0x1cbc50f859f09f2 0xad41018a390ba2 0xb0c17d82ff04aa)) (q (w 0x251c3f087e30fbe 0x1f3416b8a65062e 0x17e4600402b8036 0x1f942dc85bb041a) (w 0x17442e98c350a86 0xb0c3eb87c70f9e 0x76c0f487df0f06 0xd63f1801b0f9a))) (q (q (w 0xe7c3ea80d50f49 0x156425884b7098e 0x1f343f2856f041a 0x1cbc50587df0036) (w 0x76c0ef87dd006a 0xb5c532802b0386 0x13c2015c01b0f9a 0xe3c56540358bca)) (q (w 0x1e92101c4870916 0xaa109c161098e 0xdec299402b85b2 0x106447c42178a0a) (w 0xac19d802e8437 0x86a015c01b0f9a 0x20c3f2421b8bca 0xff60068d0685ef)))) (q (q (q (w 0xbda1b6c36d07fd 0x8ba46dc02b1706 0x15bc51249798c4e 0x27ae29c87de93b7) (w 0x311a51fc19705ed 0x167c50f8741098e 0x6c3e6820909f2 0x1f8451c87e50fc6)) (q (w 0x1b342974acb8f4a 0x167c4fb87db0fc6 0x1d043a38a1f11da 0x1f74284856f0bbe) (w 0x1f7c5df8a3f1596 0xc6418b87e51472 0x95413882f50fc2 0x6c3e687d911b6))) (q (q (w 0x279217ac30505ee 0x1f8a366c5b10a72 0x1cbc47d49e593d6 0x1f8c4fb859f143e) (w 0xbdc17a89470fc2 0x236c12a801b0f9a 0x8142b249eb8fbe 0x23b447d42058646)) (q (w 0x27de3ef87e30e26 0x163c51fc23d0ebd 0x8342b687c90426 0xac19f856518f2) (w 0x1f944fb820505ea 0x251c28e850713d6 0x6c3e682f705ea 0xafa106c9e50fbe))))))) (q (q (q (q (q (q (w 0xac0d182138bfa 0x83617b820d0fb6 0x279617b802b1701 0x13e42cf8a1f0e5e) (w 0x1f7c17d8255041a 0xbd44a387e10fc6 0x28e400d87cd05ee 0xbdc17a89470fc2)) (q (w 0x12ba106c01b0f9a 0x65c53242f5873e 0x109c67a49eb862a 0x2b2e0d18d0893ef) (w 0x28e43f181910fb6 0x2efc5f885090fca 0xbe43ef81c30fb2 0x236c13887e1041a))) (q (q (w 0x64600d87cd05ee 0xac3ec86271a19 0x236c0c8819704d6 0x2bfe00d87cd05ee) (w 0x1f543978a1f17e9 0x131c25b89e50f4a 0x1f8c0a1811b0962 0xac19f87e51472)) (q (w 0x9c43f082f30fbe 0x6c3e682f711b6 0x5cc1068aff03ca 0x26a409c411b8322) (w 0x30c44f287d50e5e 0x5cc0f287e11472 0x26cc3e882710a0e 0x1f2406187d3041a)))) (q (q (q (w 0x267c3af87df15fe 0x4c29987db0fb2 0xafc054811b0376 0x236c0c881970056) (w 0x1f8c00d87cd05ee 0xafc0cc8bbe8057 0x10343ef411b857a 0x8365a98c468323)) (q (w 0x1782179c31713d5 0x1d0446dc49b1622 0x26ce481890b0da2 0xaea4f2c0430419) (w 0xc5453282d905e6 0x8343f142f3862e 0x9c43f08043098e 0x1e94182802b05e6))) (q (q (w 0x2d62179c7e50632 0xd843e849eb8492 0x2c462dd817095ff 0x1b5c397874119d5) (w 0x1f5c3e387cf1216 0x1f8c3e587df0056 0x1f9418c87a5098e 0xbce02182f3060a)) (q (w 0x2c563f082010fb9 0x29225a9c1e113d5 0xaba524c2cd0166 0x1c742cf4b5984c2) (w 0xa4c0dc8b3a8e3b 0x6fc009811a8373 0x2e060cc852f0a6a 0x2ff600d802f0f15))))) (q (q (q (q (w 0x5fa600c79702fd 0x2cec39d4c1b913e 0x21a40bf4c3985b2 0x21ac0c488209883) (w 0x1bc00d88029893 0x138c06b87b4989b 0x13ec4464c4f8256 0x6c194881c98ef)) (q (w 0x4e44da84ee9903 0x2b5c5bd44ef8166 0x33ae025887095af 0x33d605d80af0f21) (w 0x33f640e81cf1059 0x1d6a683c04315f5 0x32ca0aac15502a6 0x3a43d24cb38036))) (q (q (w 0x2c441d4d0b81be 0x15f2686c78b0f9a 0x2bc3cc457d99ea 0x5fa689c18919eb) (w 0xb343cd4d159136 0xe7c2ac4d17917e 0x32c665885e69a37 0x233a4b8c44712e1)) (q (w 0x1cf21c6c38d0726 0x6c3aa473d89d2 0x87c0108c9c919f 0xb0c19f4c9d8446) (w 0xaae00d82aa9a43 0x30e4691c1df128d 0x4ea692c33305ae 0xcd463c4d278016)))) (q (q (q (w 0xff2694c1e105f6 0x2f45d081410676 0xaf465182c09a57 0x309c15f4ca3817a) (w 0x34b612f82b2984f 0x16bc2fc857b0bbd 0x13e428085a90dd6 0xbac01281d69a5f)) (q (w 0x160a698c01b05d2 0xa140b843e587ca 0x252a699c5130352 0xe4267494b80a6) (w 0xaa69ac1170226 0x15bc6374d37865a 0xbec15a822e9a73 0x6c01788389a77))) (q (q (w 0x34fe13885aa9a7b 0x30aa6a0c1930465 0x336c41d8d438df2 0x242a6a2c20f0036) (w 0x2d844314d478086 0x163459e84071a93 0x351c38788810a72 0x220c27c839f1a8a)) (q (w 0x158c43f4d4b89f6 0xe7c27c856d0aa2 0x218c5b88b648aa3 0x2dc64408407081a) (w 0x30be2d885bb185d 0x35362f085e303e6 0x21da6a7c4bf0d25 0x16e421e4d51877a)))))) (q (q (q (q (q (w 0x248a106c20d0bc2 0x243c04b820d0bae 0x154443b84b71602 0x163c20a841316e2) (w 0x21fc27c88790b26 0x280c44388850a72 0x26dc48186d10eaa 0x8364408043168e)) (q (w 0x248a21ec41317e5 0x21dc5b8858d0baa 0x13e43f78d4d096e 0x6b45a389b710fe) (w 0x23b43aa8a030ba6 0x14e444380430ea6 0x83443c88851102 0x7c461789228aa3))) (q (q (w 0x8342e981ad0aa2 0x1fbc43c875311da 0x10c44288810a72 0x81463c420d910e) (w 0x57c379455183c2 0x218c3b680610de7 0x2dc62c9840d0832 0x2cae2d78b2b0d7d)) (q (w 0x1eca5f9c8fb1109 0x12dc263887717fe 0x2ffc2c485dc97ff 0x2dc411e876d02be) (w 0x1ce44db8a031306 0x2cac5f987310e6e 0x15444048cdb1a6e 0x17944428539110e)))) (q (q (q (w 0x2204106801b1076 0x2212106c4f910fe 0x70c68d45898ba6 0x18c118840117e7) (w 0x148c1ac8c86985f 0x20246a585590422 0x1db42c78237185e 0x280c48f870110c6)) (q (w 0x1d54203840d0832 0x221c2b780430d62 0x22044428539041a 0x221c4ba8884990f) (w 0x245c41149759102 0x6c41d82c31856 0x218c617876c9a37 0x2cf420384191a97))) (q (q (w 0x1cdc5058a030b1a 0x25d411b85890e5e 0x15bc40485391a36 0x321c4438d451102) (w 0x221410684fb1106 0x840ec420d89f2 0x25d64878d508e6f 0x321e26184bf0d35)) (q (w 0x346e0f481c30645 0x88a698cd3105d2 0x353a39bc21f0e6e 0x3c1194d458986) (w 0x21f427c819f0a6a 0x1ba427f4d4d841a 0x11642d88c209a9f 0x177c2c78385079a))))) (q (q (q (q (w 0x35462b78ac1156e 0x354e2d885bb1981 0x2e025cac1a11729 0x35560cf8d0902e6) (w 0x30820c7c18f043d 0x2fcc17f4c21882a 0x353a5f9c0f50956 0x2ab410f4d579a8a)) (q (w 0x34241248d4c955b 0x83443e84f9033e 0x1db40a787d29a9b 0x34226acc06300d6) (w 0x1f4a6adc52f19ca 0x35142764d5d8afa 0x34bc18485f89abf 0x32cc12a82571106))) (q (q (w 0x15142978181055a 0x13f42e986eb0a6e 0x19ac43e84f90fde 0x351c39787410bce) (w 0x21e41068881110a 0x30ba6b0c043110e 0x218c3b68c2f849a 0x101c2068d638832)) (q (w 0x208c6b0856f1582 0x1c3c46787011a9a 0x221c02188811a8e 0x354c2b68b549a9b) (w 0x63c0e181c50aca 0x150c2a28d450c7e 0x174c6b086e90dd6 0x13e43f7887f09fa)))) (q (q (q (w 0x351c39788cf132e 0x214443c820d110a 0x202444380431102 0x2ab42c74d619a9a) (w 0x20246b0856f039e 0x13e446789971a9a 0x2204021820d10fa 0x2ab66a3870f110e)) (q (w 0x35142e584150b29 0xc242bd85e30bbe 0xb2c16385f88b2b 0x67c2fe8c949a9b) (w 0x25a44b585f89ac3 0x87c0e185650ada 0x358440482130302 0x353441188cf132e))) (q (q (w 0x13f437486eb0b2a 0x1fbc43c885110fe 0x10c106887d09f2 0x1c3c4428881110e) (w 0x2ab41618d470e82 0x5c46a28b548b2b 0x105418485450b96 0x2b046a889690b1e)) (q (w 0x1d0455685950ade 0x21e44288d470e1e 0x221c021820d0fde 0x174a2cac8851102) (w 0x13e46a3872f1726 0x2ab6442820d10fa 0x103429b8b8d10c5 0x242c3878ac10b1e))))))))) (q (q (q (q (q (q (q (q (w 0x83443e84f90ade 0x2e3644088870086 0x208c2c7857b1a99 0x21e429782130a6e) (w 0x83443e84f90fde 0xb0c4428881110e 0x87c68d87369aa3 0x1c3c6a881810ca2)) (q (w 0x1bac40486471a8e 0x21fc27e8aad0aa2 0x13e42ca883b171a 0x357a2cac043041a) (w 0x1afa39bc5430b16 0x177c12a82611a5e 0x35340f8857b1a62 0x179c4118601058e))) (q (q (w 0x83c2a88d611076 0x21f427c87ef10f2 0x221444088870086 0x6b41618d470e82) (w 0x191c43f8595155a 0x191e10684fd0dd6 0x8e42fc82cf0f21 0x1bac3238809171b)) (q (w 0x8343f7887909fa 0x2ab40d688851102 0x101c6b146478b2a 0x22042b786b1174e) (w 0x10c44387550e02 0x35140f88c6c9a37 0x150c2e58b550bbe 0x354c2e64c6d835a)))) (q (q (q (w 0x31b468d88090472 0x21e442886470ade 0x221c021820d0fde 0x1cbc38788851102) (w 0x2ab40d68d470e82 0xb5c08d45958b2a 0x77c5c080bd1372 0x21f427c887b0aca)) (q (w 0x336c00d883b041a 0x191e2ca88091a6e 0x336c2c488ef16e1 0x16262ca88091a6e) (w 0x17743a388ed0ba1 0x16242a18d4511df 0x221459586470ada 0x21e4428855119b6))) (q (q (w 0x165400d883b09f2 0x83427e86e910fe 0x57c5ff88ee8b13 0x221c2c4823d0eda) (w 0x2cac323856d1a6e 0x154466d8809110a 0x165400d883b10fe 0x81c5b8458989f2)) (q (w 0x20244428b2b1a6e 0x20ec43f855119b6 0x81e27c85950036 0x81c29b81a30a5d) (w 0x154466d820d10fa 0x165400d883b10fe 0x8ec5c6420789f2 0x20244428589040e))))) (q (q (q (q (w 0x21fc27e85510dd6 0x83427c87ef10f2 0x81e2ca801b1076 0x57c3c884250ed9) (w 0x20ec2f28083005e 0x2cbc3d945898036 0x13c4206815310c6 0x1d2c50189830b22)) (q (w 0x57c5ff85dd0e92 0x34dc3c884250eda 0x16246aa8b2b1012 0x83443e84f910f6) (w 0x165400d883b0bca 0x221c103856f110a 0x90411f8d528b13 0x245c0af876d0436))) (q (q (w 0x208c041802f0286 0x6c41d87ef10f2 0x162c2e64647910a 0x1d1c4c188ed09da) (w 0x57c5ff85dd0e96 0x202469b823d0eda 0x16243238d551656 0x13e443d82070ade)) (q (w 0x20ec2f2820d10fa 0x221444385950036 0x3c67242079102 0x25ec0cf85351a12) (w 0x162607a8b98841b 0x63a323c5d70b1d 0x4b231cc5f10c72 0x1eca3a5c7d30afa)))) (q (q (q (w 0x12dc26388770b12 0x18c3b645898962 0x23be20384190806 0x25ee44186bf1925) (w 0x1002556c0f50f65 0x25d209bc567026e 0xe7c2b082ff01a2 0x88c020840292eb)) (q (w 0x2842595c1810a56 0x17c09e4b2f80ba 0x2e3625c8c0696e3 0x12ea37dc6fb0e5d) (w 0xc1419f44bb8342 0x2ffe38085569733 0x1bbe2b781c30ddd 0x10341ac88ef10c5))) (q (q (w 0x280c48f8593126e 0x10c3aa8539040e 0x12dc27948ef910a 0x280c5c985929927) (w 0x1db420c80430eaa 0x34be477887d0976 0x106410286e710fd 0x934684876d044e)) (q (w 0x23bc43e8d2f0492 0xaea697c8870086 0x208c12a819f17da 0x2d1c38f897b0b3e) (w 0x220c35f895d1076 0x221402182070a06 0x1c046a54bed9a5e 0x1d54203840d0832)))))) (q (q (q (q (q (w 0x2fb443f856f0dce 0x13b25f6c8870086 0x164c2c88c45097e 0x240c50189831a5f) (w 0x10c3f788510eaa 0x1db420c8885110e 0x91c4dc8279049a 0x21f25f6cbed0492)) (q (w 0x356a477cbed11de 0x34c60d08bed8c9e 0xaec11781dd19fd 0x167c4118255033e) (w 0x1afc5a3871f12f6 0x20ec69885031106 0x10c103887b12ba 0x352e4778237110a))) (q (q (w 0x301c6a8c5f7190d 0x1fbc43c88511ab2 0x17dc35083669aab 0x355443183f506cf) (w 0x208c15682b10122 0x8c40c0819f0082 0x150c01481c3045e 0x2c3c2ab858b18da)) (q (w 0x1acc38089b71a36 0x1d545a3866b1406 0x352c43f856f0bce 0x81c3f7887910a2) (w 0x8dc44288870086 0x1db2636c51d11de 0x10c6ac806315ce 0x60411989031306)))) (q (q (q (w 0x10c3aa891f0a42 0x21f410388850a72 0x346e477823718da 0x2cf41ae8c091245) (w 0x69c68d886306bb 0x280c48f89370a42 0x81c3f788510eaa 0x14e447788870086)) (q (w 0x23be4428c6d10fa 0x163c20a8c090b99 0x342429b81a50b26 0x22143f788510a5e) (w 0x14b4004808098db 0x101c20c85370eda 0x15b410585910b1e 0x70c02085650646))) (q (q (w 0x31b40c0821f0446 0x280c2f38653110e 0x20243a988ed0eaa 0x174268dc04311de) (w 0x4da6a5c2bb0586 0xc14203856d12ea 0x16242f084ed0bba 0x27742f38653110e)) (q (w 0x1afc4818983136e 0x2d1c38f897b1076 0x221447788090086 0x10346974137840e) (w 0x214412c813710c6 0x1d5450188870fde 0x220c2cf89031306 0x1afc0218b470e3e))))) (q (q (q (q (w 0x13b209bc207110a 0x29cc2038877096e 0x240c4c188871656 0x60411180410a56) (w 0x95409b88231a96 0x2d1c38f88830b3e 0x23b428186bf040e 0x179c32988850ea6)) (q (w 0x25d647788090086 0x14c3b686f30fa5 0x1044ba88630096 0x208c6a581810446) (w 0x1afc2cf8255026e 0x81c68d85031106 0x1c7c2f38653110a 0x20243a988ed168e))) (q (q (w 0x1902379c04311de 0x158c1dc83fb07f2 0x1840a1874a87f3 0x21c0f18b810082) (w 0x157c50283e50802 0x23bc021887b07f2 0xc8c29781c10a6a 0x234a043cd0902e6)) (q (w 0x21c4318b3d16a2 0x14bc29a853706b2 0x50c0918a16810f 0x243c0208c0701a2) (w 0x70c43b8225096e 0x158c2b2839f077a 0x27742f38653110e 0x23bc4048043168e)))) (q (q (q (w 0x20ec4b485f887f3 0x150c2768589190e 0x21441fc856d0b1a 0x221444387ef10f2) (w 0x2d1c4db87551406 0xfe602189031306 0xfe41fdc407165d 0x8f43b682390476)) (q (w 0x2121fcc8ef1012 0x24ac0af8c590736 0x14c1ac87d30a5a 0x21ec51d88d30082) (w 0x15b45c9858c8abf 0x10342af839f0ac6 0x21c0c083f910c6 0x1acc50185e70c52))) (q (q (w 0x8f43b680430eaa 0x21e47788090de6 0x10ea1fcc5870b99 0x12dc25f827d152e) (w 0x2641fc8b550bbe 0x220c35f8c190b3e 0x8ec11c80870a06 0x1c7c4db88ed0de6)) (q (w 0x1fbc43c8b470ea6 0x22144438043040e 0x28ea043c8ef1012 0x353434d4099873e) (w 0x10543ab8b2c87f3 0xd7449185b90c66 0x10f449b8521030a 0x240c501891f1306))))))) (q (q (q (q (q (q (w 0x1fbc43c88510eaa 0x20244438043040e 0x21f4442853911de 0x1eca043c087030b) (w 0xc1418c8ab7098e 0x101c2068d4886bb 0x131c55688768abf 0x157c2768589896e)) (q (w 0xe7c0e1835d05fe 0x34e458785571076 0x240c38089b71306 0x81c2b78755168e) (w 0x23bc40488870086 0x218c597876c8abf 0x1906203840d0832 0x81463681c30269))) (q (q (w 0x21fc0438237110e 0x280c2f386530abe 0x20243a988ed0eaa 0x1f4a09ac04311de) (w 0x6041118053017a 0x208c12a8d4b057a 0x220c09b88630b3e 0x302409a850312ea)) (q (w 0x164c2c885450a86 0x81c3f788510c82 0xce411b8885110e 0x194c2af887f010e) (w 0x1c7c3aa8a030bce 0x20243a988ed168e 0x21e0c2804311de 0x10543498d451785)))) (q (q (q (w 0x1d04387858d087a 0x25a40b841358e6e 0x282c4c18741026a 0x8e42b78d390e06) (w 0x4de0348a4a826b 0x6161fe819d0465 0x34a2043c0871101 0x91c59d455f84e2)) (q (w 0x157c283895d16a6 0x15440b1802f1402 0x2f44a1455f83c2 0x2d3a320c2711a4a) (w 0x5745d046f382a6 0x1ecc3a5c0f10e6f 0x190435f86f30eaf 0x202466d8d370f22))) (q (q (w 0x21c00d883b0abe 0x325c3d94641910a 0x50c0af815d0eda 0x6c41d8083005e) (w 0xc5c673822e8de7 0x28044a3873b066a 0x162417e433584e2 0x282c3a0835d0bc6)) (q (w 0x9c419a81c30aae 0x15bc00d883b040e 0x2204320887f0de6 0x6046a54335810e) (w 0x1d1c12a86cd11da 0x8342ef871d10fa 0xcd444185090d7e 0x21fc379856f040e))))) (q (q (q (q (w 0x21c44088850c82 0xd760a98aae866b 0x202469b87910eae 0x190443f856f066a) (w 0x21c00d883b1102 0x2e742d88d1c866b 0x255c10d830f061a 0x1ecc3c881c30ade)) (q (w 0x21fc44088850eda 0x57c0ae891702c6 0x20c017855f0286 0x1fbc43c882319b6) (w 0x21c00d883b0bca 0xaea0b1c887066a 0x76c67f821b833a 0x6c41d887b05f6))) (q (q (w 0x221c19a8305010e 0x70c5ff458982c6 0x189c2cf8c790e46 0x9c413588830d7e) (w 0x21fc2b7858904aa 0x21ec2af8881110a 0x21c00d883b040e 0x58a2c4c163110e)) (q (w 0x16244048d371946 0x57c19f4641810e 0x17443b682c3133e 0x287c4c1872f12ae) (w 0x220c35f859f0e4a 0x2214320825504e2 0x202469b87911102 0xcd418281630b12)))) (q (q (q (w 0x6c2f2883b110e 0x58e43d8207010e 0x233a103c0e50bd1 0x112219ac56f17fe) (w 0x236a231c5ad08c6 0x324a2c4c9b713ba 0x260c27845e58832 0x35c26382eb0cfa)) (q (w 0x190626e801b0616 0x164233ec4b91879 0x6c5c646bf8832 0xb2c0c182ac8d9b) (w 0x89409382b28de7 0x81e07082068e3b 0x1c7418481830be2 0x194c5b782e909ee))) (q (q (w 0x6c2f386010cd6 0x1c8e05a85e889ef 0x7140e681831469 0x1d1e364890e8e4b) (w 0x1d5e00d81cf1479 0x1f23b6c23b1811 0x192427e407d800a 0x9543ab47918be2)) (q (w 0x13f42da859e8fdf 0x17d22dac6e902e2 0x3a42c44823809a 0x6c07489a1096e) (w 0x21ee0e782e88b13 0xcd243ec1f71929 0x1c2c2bf487f89f6 0x2d1c37e855a8e17)))))) (q (q (q (q (q (w 0x14c27148db89f6 0x245e00d890a91df 0x4b40c080a9057d 0x16c43e24943844a) (w 0x1c3413449758f82 0x233425b889484d3 0x25ee48084f48e1b 0x3b62f7861901d9)) (q (w 0x60410c823300dd 0x9a210cc2370082 0x2ae204ac169012a 0x1064463426980d2) (w 0x178625b85e09343 0x279a242c1e10909 0x8d2500c35b0816 0x33ec27a4a0580d2))) (q (q (w 0x131c67c84f4942f 0x1de250bc4f1142e 0x28f6550876b081a 0x20c17b832b1069) (w 0x2a5e2198baa85ef 0x2a862638265018d 0x2192556c0491211 0x13d425b8b2b881e)) (q (w 0x33c43e54b3d89e2 0x43e0c0810e969f 0x2d4623a857d19c5 0x2c45c0c0530259) (w 0x26c60c489b0971b 0x20425c9c9fd114d 0x202c403881712b6 0x103439f842292b7)))) (q (q (q (w 0x1dfc25b876e8e7f 0x2f0e63887e49757 0x30f63df80d91121 0x130626284c10d35) (w 0x9da262c2550555 0x143c2e642778332 0x2ec4124c598a26 0xf1c24e4c6d90ee)) (q (w 0x12d45a38c0713ba 0x324e074881c98e3 0x892528ca51117d 0x28cc15948e791ce) (w 0x325e13082aa9467 0x3ae2f7861901d5 0x6046584619812e 0x338e20584ec99b7))) (q (q (w 0xbf2673c3610a49 0x1d3c4394cf184de 0xc6c532474f90e2 0x15bc4374cff863a) (w 0x10cc2d14d1b90da 0x216c4c94d2584c2 0x223a4c9c7f91142 0x1b2a694c8c1096e)) (q (w 0x243c1894d2f8a06 0x12b625884ac9a93 0xbc26a5c42b1331 0x62467b42f1839e) (w 0x14c0a48c4e9aab 0x20f443287d50f6a 0x5240a7875c9ab3 0x28fe51f87de9ab7))))) (q (q (q (q (w 0x1f926afcc831ab1 0x94a6b0c84d09c6 0x1d7a6b1c17502f2 0x1f32396cd5b0e5a) (w 0x5fa6adc83900a6 0x52458d4d658a32 0x357e6af87ac9637 0x13ec6374d67989e)) (q (w 0x35ae55388249ad3 0x5343ad824f1801 0x5243c04d6d829e 0x331e6638d6f829a) (w 0x2c626b8c8a302fd 0x22ca58ccb8d081a 0x34dc6b34d7386c2 0x1d9c477876e9acf))) (q (q (w 0x15140b286649aeb 0x199611e85930446 0x35de42388ef1121 0x212a332cb1d0cc9) (w 0x5fa6bcc89501d2 0x55c3ae4d7b9116 0x357a0aac1550f02 0x1f0a6afc7cd1ab6)) (q (w 0x131c43a4d7d898e 0x12dc67c4d7f8f62 0x1efa6c0c4f509e2 0x23326c1c8c7098e) (w 0x4ac3ea4d7d9afa 0x2c426c2c0d101ea 0x1fac41b884b0512 0xa26289812b09c6)))) (q (q (q (w 0x1d6a16fc14f05bd 0x2c4616f875f029a 0x361e4628cab117d 0x3626432804b0edd) (w 0x1dbc6c4823d0445 0x346c43a4d8b9122 0x363e15a8d089b1b 0x36463c781530f61)) (q (w 0x1e4c6c9c4b70f45 0x24446cacbab02ae 0x2be452a4911947a 0x1e740a987be9b2f) (w 0x36466c88b671b33 0x12744328d8907e5 0x224413288929b13 0x22543da88970fe2))) (q (q (w 0x2e74435485390a6 0x1e3c439876b10de 0x21d468d85e29b37 0x46423780a69b3b) (w 0x2bcc3a841198226 0x3846a8446f896e 0x24244838415009a 0x213c3f6886710de)) (q (w 0x1b5c69b890a95e7 0x584127833e9b3f 0x241c4d28b26849f 0x2542593c0b10ea6) (w 0x25463a98909134a 0x2c9a6d0c3bd187d 0x31142c84b278962 0x16142e64da38b26)))))))) (q (q (q (q (q (q (w 0x36963a988ed16aa 0x53443a8b19118d 0x245420389509633 0x20e4237886492a3) (w 0x239451e897a88df 0x8f42144da79a6e 0x2eac69488910853 0x2c9c57d4da9896e)) (q (w 0x11642474b27829a 0x248c20a83cd11da 0x245457d87530a72 0x36ae2818d42891f) (w 0x2c9a6d6c3171a45 0x270c4324b279a6e 0x2c40a68b19154e 0x53469b8b2712a2))) (q (q (w 0x140c10949518162 0x16945ab42138332 0x326258cc4ab095e 0x34245c389670572) (w 0xae622389fd0a06 0x30c4b3cac7057d 0x2c9e22e8b5e958f 0x366a6d7c7330a95)) (q (w 0xdc4728a3d18aa 0x1244266846b023a 0x25c424580f906e2 0x16ac59d82b715d6) (w 0x27f41618daf0b4e 0x11b4584446b888e 0x2b1a575c54b06a2 0x254469b8087088e)))) (q (q (q (w 0x36c6206891498ab 0x11aa6d9c8631102 0xb5c19d83330572 0x169c5c585048573) (w 0x36cc22382b915d6 0x25440a68d3718aa 0x11ae4a881628573 0x11ac22382d9158d)) (q (w 0x8f44a242b98572 0x2fa2235c0470832 0x2e2c2828b5f08ba 0xae40b1844706d2) (w 0x108c44042b992a2 0x12dc47788e30dae 0x21dc443883b10c6 0x357c3a88d5886d3))) (q (q (w 0x1a5a3a8c6e30c52 0x35ec4df8a57096e 0x33443a884f08d2f 0x8f46bb47519a6e) (w 0x194c31482231aea 0x28f46cd84f50dc6 0x356243bcd3711ca 0x18a43648d67185a)) (q (w 0x1d4427886e30dae 0x15a2443cd3719a2 0x7fc01d820b077e 0x28f45c78d9a8077) (w 0xea434b41ff91ca 0x15a66bd8c411836 0x36045d58b3d112d 0x3a4585469789e2))))) (q (q (q (q (w 0x35ec4df8a57096e 0x358444b48ef829a 0x2b1e2818aca928b 0x34dc47289010d2d) (w 0x11be23788749203 0xcfc190831f0ad1 0x584237894b046e 0xaec05481811202)) (q (w 0x1694565446f857a 0x109c4438ac708de 0x2c7a237c14d0572 0x240429980371242) (w 0x68c16080a90906 0x15a42d28d8e8ad3 0xb5c19d833911de 0xda4213888708de))) (q (q (w 0x11be0a689510572 0x2404127c321049d 0x11bc5c545698ea2 0x5344a882b906d2) (w 0x211c144892288df 0x3a40d688431096 0x25146c5822310ee 0x194c31481810256)) (q (w 0x1a5c05486e3057e 0x93c0f4856911ca 0x53469b888711de 0x5fc05485688513) (w 0xa2421389fd12ce 0xae41b48b8304da 0xa26237814d12a2 0x60407f8d3510ed)))) (q (q (q (w 0x29c16180c30582 0xec089456985ae 0x19946c3403b81fe 0x36a411e8341004e) (w 0x35dc6ba83f507e6 0x275c501812b128a 0x1b7405586530c52 0x24046cd86e30dae)) (q (w 0x34dc4728a3d0d2e 0x3fc69a4113829a 0x15a42d2803b0226 0x110c44388ef014e) (w 0xae41b4829d084e 0xb0c237814d12a2 0xa24199833b05ae 0xd4420f80848077))) (q (q (w 0x241b8849103fe 0x2ebc245848706b2 0xec6d785ab056e 0xa24161833b0672) (w 0x254415c836908de 0x65c15f403b829a 0xec16c80c30227 0xae44a8814d06d2)) (q (w 0x2eac6d489a08077 0x225a0cbc4f509e2 0x58a0ffc84d01d2 0x1222144c9510186) (w 0x23c4201436986ca 0xddc1fe89f9141e 0x25440b18289057e 0x244c0cb43718076)))))) (q (q (q (w 0x107e15c814d1a6e 0x5fc477842713f9 0x15a60068c7288df 0xb0616086ad0a2a) (w 0x1b2462784991079 0x13c437186d70c52 0xee4267803d19a2 0x29c0208c3f073e)) (q (w 0x27e463984270b4a 0x11bc0bd8ad301fe 0xb5c20f814d0582 0x254404380c30676) (w 0x34dc15c803b06e2 0x174639403d841e 0x30c01e846f02f6 0x34dc1b882d7010e))) (w 0xee01d82b912a2 0x44a01ec0c3010d 0xee01d82d90512 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(13,516155),(21,10603716638),(22,12215115830),(23,102816552321087),(26,193520221020192),(29,601695080895526845256619515929),(30,100615448084542),(31,97317450596494),(33,95),(55,95663820357678),(57,386607293668168819817382511580898167783441),(62,6493974572909001293964),(65,100066162352191),(67,14362001470),(70,15089733922307694649371),(74,34456821090472030252523530),(76,1504313883555913742),(77,279807093823638639888784769041),(99,12987016785231180177425),(105,15089733908563597959195),(106,990912328102273181),(117,163425615864568328805763137546),(118,222849156487367541195838472202),(119,222849156487367542295350099978),(125,96768768688297),(129,127006881923177),(131,703177750965524787600633831443),(133,36573843321928873058500625),(135,127558851551271),(138,819705164121686048),(140,6936786507619185672332),(141,69823878640316744065187990),(154,11419330890557600452357784426855841124963393536034),(155,1053956124741853350),(156,1540294300586926102),(168,15504023778),(170,10470162465),(177,1753174),(184,14905419600110310195234),(194,101167352119471),(195,13208413748962376736809),(197,101167352111263),(198,1324114368627277863),(199,6126015639875800311292665824362536),(200,86866855059486),(203,106394106184177753356886048),(220,8375664084311025746090),(228,264949393987766175309473579026),(232,6862832853051513225232),(234,19949416053143706691321866),(235,10994736874783114616842),(236,10994736881380184383498),(243,1053944579802652841),(251,11812593815),(252,128452353101016640017219596),(255,981886981669904411),(256,1094503917570736158),(257,8412710711340798935190),(258,129207784317098),(259,14351864159359312584731),(260,1058470169796755610),(262,127008761110703),(265,8966176092741216690345),(267,1053969871388991654),(268,423372453121941519),(269,101167352135855),(295,101166680875153),(306,480499473734255572127530993735287724851229),(307,11289920813158069854226),(308,127007485984943),(315,73148535320217816925634729),(319,8671010157771131052174),(324,55314186098591800894939161),(326,102816485294234),(329,102816753819818),(331,16443408573),(333,3210093795282249842713),(337,3468402267056396288026),(341,423371354281492506),(367,10603470865),(368,8707921672960638042284),(375,986403780672577695),(376,777458686794480180998057615391),(377,103916399476766),(378,120410617364555),(379,12215107647),(401,129207784276138),(402,1089997561312190569),(403,125357010673832),(407,14757679017633627095070),(408,133048558034961),(410,37783101309056862575353898),(411,103916399673407),(420,14794739153262386675778),(423,100066162245695),(430,4612172441825786961945),(431,133055538471123),(433,1468220762757857351),(434,1040456873416532166),(435,252565762575990229080561827850),(436,8523422707028097286294),(438,936862535504175246),(446,113811266068646),(449,3394592767814343589910),(453,6715425585332479049791),(454,1094495120404390089),(456,128107534688406),(459,1094503917571219657),(460,101167352037535),(462,7969930299079226622057),(466,986391685037899933),(467,118209916428351),(470,1540294300586926150),(472,12175256455500821782538),(473,12175328513094859710474),(474,12175328519691929477130),(488,126034501605920164077453324),(491,129207784546474),(492,98967590600824),(495,409872648215175194),(498,15906209933),(504,100949253964441708053258310),(508,20106601885204116591857456178595725346),(509,127007485730897),(510,12349530255),(523,26296719400029275050680334),(525,133055739773139),(528,14027440272),(529,1585329197416046624),(530,4169450601098382614545),(532,37783101309054660397760529),(540,117572279118532840689778698),(541,12470404365078758055954),(542,1657393389933232205),(543,100059182276639),(555,127006881423459),(558,133605831155925),(561,1094498968896454834),(564,571996609764109536384279568406),(565,309519165923631669388454912017),(568,68915671624569631903293594),(575,8412692696942356586638),(578,1058448728514674833),(582,1777878),(583,20605488388512722794080813831317602336),(593,13577348635934797389872),(594,1058470171944501402),(598,986403780672307293),(605,127005405601937),(608,15052993575241854238749),(610,806196014372839450),(612,2515266406971510306941989988876316),(614,1026942225773822109),(616,14832844956),(617,102816283861146),(623,124829265653053476420935767),(625,10551947470165694996494),(627,67962582269071984779177599206112215050),(631,2332709864955979300660652827475993),(635,170157800717126471842226497721177003540511),(638,194620672491619),(639,194621209362531),(640,194621209395299),(642,15705358563),(643,16242229475),(644,16242262243),(660,15637995687),(672,10551929453568162258958),(676,13282196222757367775272),(677,16443408569),(678,15638003880),(680,129207784399023),(681,1040450824827379878),(686,10551929453568162258970),(687,129205167054911),(692,1026938926433362070),(702,117659958239255),(703,13429788193594314162220),(705,15906472108),(708,8458542304514273436594186966491167),(714,117654388654142),(716,1058449279075868826),(730,549957784193497929607120731413282958934050),(731,12766061181414587195418),(735,13724918087124272185396),(736,1094503917571113162),(737,601709891897330404602477609114),(738,16443654356),(739,16443654324),(740,16443408564),(749,819723859510845494),(752,1711436585662898236),(754,106390084321064235808587793),(755,28991799358),(756,1751936541212688394),(757,87421711761550),(758,1769950939722170378),(759,1787965338231652362),(760,14315123789751604543522),(761,2312442300355490579888528234397714),(762,1823994135250616330),(763,1842008533760098314),(764,15089887040847405711394),(765,1914089222441615402),(766,127008760971415),(767,3514655),(768,3547451),(769,932356186829086879),(770,14499591230488700059682),(771,3350797),(774,3547409),(776,1094503917571219669),(778,3514649),(779,3547417),(780,205517995937372218446829543434),(781,1099011914909573335),(782,3547421),(783,232760535631260920716745457686),(787,125356406612143),(788,3547423),(790,247606446115881701997610811420),(791,14794739135668052885538),(792,15089720410960399024158),(793,30226318708691662164000839),(794,128452353245149422426865676),(795,16309330098),(796,3367551376800435427685103380448792050972033058),(799,3350823),(800,4611951758295341195293),(803,111225787617547597250011184),(804,3187043),(805,13023680565607273906190),(806,1765467132646457383),(807,15503999119),(808,20334755902),(809,3547439),(812,1058459725644046478),(813,3948013103325701980174),(814,1053945129424298158),(816,118211594543306),(817,1089973376687194255),(819,129205167055009),(821,3547447),(822,963836848563445846),(825,3350841),(826,3121467),(827,3468267142023601274906),(828,102816283893914),(829,56524034363536096271450254),(830,12765570287405265018909),(831,1062978719844098255),(833,819742004069523484),(836,4464634540575400001568),(837,3219811),(838,16443482301),(839,14647165200672710262850),(840,3039575),(841,14942313105852063088706),(842,94905289007684416478355482),(843,12987489725869653213216),(844,47833453879327),(845,15052993570294320398402),(846,111225787617547597250273360),(849,193138595101796551330933891082),(850,70730683825120790760251596),(853,34760565381074805980643366),(855,1612380482799722594),(856,37783101309060161110409278),(857,3481935),(858,3514703),(859,3187027),(862,100949254004974105169363023),(863,1657386792527462417),(864,2515308503280075497729613917339700),(865,103916332564659),(866,3514711),(868,3383643),(869,8707921672962785788108),(870,3468397757407911215133),(872,3514715),(873,222108463186019),(874,13355924648408021327914),(879,7711018263581756178454),(880,3948017612972844769342),(882,1053945129088696474),(883,37783101309054662612598832),(886,1040450275608510671),(887,51686190983509412948983870),(888,86441110967250403264249873),(889,93696215411453015573782569),(890,508958439100383249),(892,1094498966815842487),(893,1697916440328028202),(894,3416427),(896,3481963),(901,2515296122368525333366585419956258),(902,14630715485),(906,100067236364351),(907,309521584070549423609587621913),(908,73450877442072918235619495),(910,51513710277886982325783510540131491867),(911,3416435),(912,118209245339802),(913,117570471175457090184601610),(914,2028404386284037923464322595741730),(915,13651113095330943262770),(916,972895727750733974),(918,86871888756769),(921,134704604553426),(922,133605831188693),(923,10671595674),(925,133605830852786),(926,195616893917576365164294520846),(927,4169432585602442068000),(929,8670996655768945770638),(930,4169432586699873189905),(931,1860055371688263706),(933,12550660253),(934,13577348635934461657136),(935,13873041527797493596238),(937,28186492990),(938,28454928446),(939,3948026603128125538351),(940,1540278906819895321),(950,20771641895413477735140884063891873826),(968,262474119626695491017844785186),(1015,6604416315229221642287),(1041,122406174417886809864421391),(1065,874058815791048191804841869375),(1085,94904624722236330264117295),(1086,1040432681274704047),(1087,309519770608105091763198713898),(1127,28454928443),(1128,1504246261309063238),(1129,1504264403250921542),(1130,196819561537603),(1131,196819561537571),(1132,125359158403281),(1133,34760565381074806249078826),(1134,113813011112078),(1135,91276186993368266130579473),(1136,3383655),(1137,3383583),(1138,927828394320977935),(1139,13245041493941697167374),(1140,13651113095330339184727),(1141,103366643826715),(1142,3449209),(1144,14564360401),(1145,1094503917638443206),(1146,4464634535077707448352),(1147,4464580491881373696032),(1148,4464634535076902141984),(1149,1693419988130340967),(1150,8486484160886587252763),(1151,2892063),(1153,28723363902),(1154,23287545918),(1155,3468267126628559306774),(1156,3468267126628559273998),(1157,27716730942),(1158,544999332894982200),(1159,1558314196654440474),(1160,8043708236831748767777),(1161,23690199102),(1162,51682415722528),(1163,27716730939),(1164,12214255646),(1165,126453501706321),(1166,86871082934302),(1167,3481959),(1168,15638077608),(1169,4464634545523806421054),(1170,3088695),(1171,1058466873409683663),(1172,4464634540575399854136),(1173,1040456873416392902),(1174,1094495670428688586),(1175,114363102445719),(1176,8523422700980246069390),(1177,8412692695292820635790),(1178,2535581007247460636867287574519822),(1179,13208413754460270772294),(1180,36574175471425634928410672),(1181,1026937277300465809),(1182,37783396492986990186774584),(1183,1058448728514674830),(1184,91277699689437103546294314),(1185,411108622873759456144543012968088306180110),(1186,86446239720618523787264014),(1187,1094478076094898346),(1188,119857237327965),(1190,232749654376493142173167067150),(1191,544999332425220152),(1192,5829594513489101316121),(1193,932355637073027214),(1194,101167351095319),(1195,1585329197549821969),(1196,100949106390486919353589774),(1197,846824135369770964982606520366),(1198,129205167063215),(1199,91277847263391892245962766),(1200,127558852591791),(1201,32039412254177977467813898),(1202,968374535870169230),(1204,14020088512500382261301),(1205,13577348635934796931113),(1206,37783396497475194570670109),(1207,13577312602188029493265),(1208,8966144560948835467414),(1209,309521583996834513706021339174),(1210,1089956879851757596),(1211,102266998014131),(1212,1026919682832416934),(1213,28412708519236350297423886),(1214,209463274078240),(1215,932341340871843994),(1216,36574286102342783025283097),(1217,3514721),(1218,3449143),(1219,102266796490815),(1220,2892123),(1221,3416379),(1222,2580767),(1223,3121499),(1224,264946977058585755721895387150),(1225,33853022344527157685223464),(1226,1040449725382910154),(1227,3481903),(1228,247613398103517356855681761290),(1229,508966138500735008),(1230,1053910488633172043),(1231,8412557571359201697937),(1233,10588710352276196474902),(1234,3449175),(1235,1035923581470965806),(1236,3383639),(1237,109412145684622),(1238,2547999),(1239,102266258841655),(1240,31133308122215975332732942),(1241,4929066278123741773621262914387994),(1242,2892119),(1243,3416445),(1244,963869287847886934),(1245,932341891634380959),(1246,14315123807345938333762),(1247,98967590600828),(1248,986391133402873998),(1249,28412671625756449282711574),(1250,1062978718233223343),(1251,932341340804694166),(1252,381132867843024945416319464148066944294922),(1253,37783101309053561758547985),(1254,1035891143395270680),(1255,508950193568481294),(1256,103366643630131),(1257,1094504467595583658),(1258,1585317652208418848),(1259,3383631),(1260,2892111),(1261,2535600817009057893946719939739696),(1262,3416411),(1263,2842967),(1264,968388282987126926),(1265,2744607),(1266,4612231017210392854588),(1267,391857152744226838),(1268,1044962120432017583),(1269,127005338452137),(1270,8486484121853924925523),(1271,8929260079443331440723),(1272,13208413754460270542886),(1273,124806986391724),(1274,96218408820878),(1275,120406858768467),(1277,1026938926433427615),(1279,4243215057748434214974),(1280,391856603189739542),(1281,3481969),(1282,113811198918822),(1283,14295900304),(1284,1540278906819895327),(1285,3383659),(1286,37783396492999086157127754),(1287,118761685827751),(1288,127007553347726),(1289,896342341883292443312474710090),(1290,12416630957),(1291,12987435655186334072864),(1292,3449203),(1293,8634058125027915120782),(1294,8633787863964255625246),(1295,3383667),(1296,1053962723422486682),(1297,8486484158686758821927),(1298,2454458798891753094050231674617904),(1299,767575416430541658444316205106),(1300,226507516346424),(1301,247615514129579598823826194466),(1302,113812742193233),(1303,102816753819802),(1304,1585335794619645981),(1305,153521189446292954884379688974),(1306,2028404386284037923462673126932490),(1307,3652689537967054798858),(1308,86869271273502),(1309,1504264403250921486),(1310,13825605713),(1311,711647909250457630),(1312,91277847263391892178780174),(1313,111227005084638763425333278),(1314,114363102060686),(1315,13651153631026661179442),(1316,36573843357957120254591001),(1317,1053944579131490446),(1318,27506014208585616442236954),(1319,121510196510876),(1320,1053944579064004651),(1321,1089968428347703312),(1322,1089970077414260850),(1323,837768498281513018),(1324,102816149790893),(1325,990912328639144095),(1326,8043492043707663343646),(1327,711635265403674654),(1328,66196326350660617758793871),(1329,73147945028897312072712335),(1330,810742502202261534),(1331,1693419988129865753),(1332,87421510336535),(1333,13208332681418425950255),(1334,113810192195734),(1335,1711436585663037469),(1336,133605830893746),(1337,1058466322848465038),(1338,114363102191758),(1339,1094503917571063974),(1340,194071923327032),(1341,36574175471424533738758161),(1342,1657386792259018769),(1343,1693419987928932408),(1344,8412701700842472407194),(1345,1094503917638443174),(1346,96216797241383),(1347,1058448728581857422),(1348,927808048926761015),(1349,1657386792259026961),(1350,819750799357239312),(1351,16242221173),(1352,842269349196808334),(1353,1094498968359354550),(1354,13651108582383788974135),(1355,104576695600647841765384221),(1356,121510465020114),(1357,8634058125027579388063),(1358,103915594293390),(1359,96218677321870),(1360,20771641890461717245930946389485002769),(1361,360331405865566240),(1362,104576031423286146071388186),(1363,68725584150560),(1364,102260017848378),(1365,102265050841121),(1366,28412671625748202878320657),(1367,4612172441825786986525),(1368,927808051544481870),(1369,1058466323049865370),(1370,1657421977235587152),(1371,14020088508102268911676),(1372,127005405601934),(1373,1855545176132223056),(1374,113810661957786),(1375,1094495120404332698),(1376,13577366650333239574576),(1377,3449191),(1378,1040449725315760270),(1380,14430126247),(1381,127008761110696),(1382,936862535503962271),(1383,118761685573782),(1384,120410617782426),(1385,118211594543254),(1386,1630427866859126826),(1387,8412710711890890293448),(1388,247615514129579597174357114890),(1389,1094477526070509718),(1390,102815948423322),(1391,232760535631337505000222089233),(1392,32039412254177977467813903),(1393,8670987648019868377263),(1394,2914900850256788987918),(1395,1585329197549879313),(1396,3023201),(1398,1393961290683698279872097985435832641156022301),(1399,1094498968963555482),(1400,1058466322915647686),(1401,2297146912252430067945674486731750333120503830),(1402,86441406115155582617075737),(1403,2842911),(1404,4612231017210527072312),(1405,51683221028896),(1406,414378999843176470),(1407,7600770183740147687454),(1408,562999986703908926),(1409,109413152407694),(1410,2951758292564691861526),(1411,96768768680081),(1412,8634067138824709456076),(1413,414381199000338458),(1414,986391685037965471),(1415,13356005721448725102666),(1416,10604380193),(1417,990912328639144093),(1418,1040418382992457758),(1419,1026942225236975816),(1420,8966176086145354850458),(1421,10551960980964509982742),(1422,36574175471425634928361504),(1424,1040449725517127830),(1425,1089970077414260853),(1426,120960976576539),(1427,133605831155922),(1428,936862535235395729),(1429,981897974504890385),(1430,1657386792527913033),(1431,127007553347729),(1432,986376289995956366),(1433,986375740105826446),(1434,95660598894623),(1435,127008023134358),(1436,133604757151925),(1437,124806650757288),(1439,1585318751183118368),(1440,8412557571909225947281),(1441,15638143144),(1442,28413114347620815381717014),(1443,27918057534),(1444,563001634628829213),(1445,4169450601098382671889),(1446,567652471836953652352421959925243681923154),(1447,7600878300365559554063),(1448,819741999438946327),(1449,1058472918575866025),(1450,4612208495364099768382),(1451,129207784677578),(1452,93695994050526330485137430),(1453,127558852821191),(1454,15571149026),(1455,133605831114962),(1456,13960339658),(1457,4169450606599028310096),(1458,1058470171944542412),(1459,62128581632062),(1460,981886984019689614),(1461,1044962122311000233),(1462,3468402264857372786710),(1463,3468267141473241481242),(1464,788217906391629969),(1465,202866204213280),(1466,3468267139824309649430),(1467,36573474310481806752948246),(1468,36573474423075646063656985),(1469,14497276114),(1470,15975159621249294188566),(1471,1089990971020861590),(1472,708130115142863273691581767702),(1473,12349530290),(1474,91819959640206),(1475,8966176092744169717970),(1476,100617260703910),(1478,5801001905668814834171443130130457),(1480,15638143161),(1481,15369650290),(1482,127008761307311),(1483,118208171557006),(1484,101166882226237),(1485,93694961032856553415655455),(1486,36574175471425633317494801),(1487,87971601760401),(1488,10738720922),(1489,1058466873409667279),(1490,2535581007851665260734022372622370),(1491,13577366650333239771215),(1492,120960976511003),(1493,119856431865872),(1494,103366642786331),(1496,1765467134794203207),(1497,810743601982406702),(1498,14430126223),(1499,1777869),(1500,14564360391),(1501,114852565094406983399596124),(1502,8929206035155875692742),(1503,8412557571359201657000),(1504,4612208487667383894048),(1505,119857371389982),(1506,1094504467595583690),(1507,932333094467453073),(1508,1044962121573015718),(1509,12322848430735546228806),(1510,846853145309238580850876645446),(1511,990912328102043805),(1512,127007486197935),(1513,87971601793169),(1514,940945655644502052921225642029),(1515,13872514559910773325917),(1516,8929151952371149840465),(1517,127008761258150),(1518,851272699154243614),(1519,73450951463264434129682638),(1520,118211594469399),(1521,127008090284182),(1522,133053592027315),(1523,1089973926376063130),(1524,133605361385687),(1525,6369280803736156874078513518837819),(1526,127008761045158),(1527,262473514573395310948597170186),(1528,129205167038618),(1529,896335087443214807461178212459),(1530,916142128071780891859564265587),(1531,120960977158219),(1532,111838699131638170830815314),(1533,8634067138824441004186),(1534,100066296061976),(1535,1914089222441812010),(1536,98967590600728),(1537,127008090284191),(1538,118761685827743),(1539,423388947876921376),(1540,2535600817311215543840439949131810),(1541,133049028092016),(1542,1089973376687325334),(1543,1089998115900416159),(1544,13872496542763753201720),(1545,8929070911221921120426),(1546,391857152744218649),(1547,2028392006581302911773276692037642),(1548,4280162592940142247998),(1549,1053941280395296874),(1550,4612194984016132931663),(1551,708130114515642441191771029529),(1552,2312474500096467119162447748497474),(1553,127007553347743),(1554,127005942538418),(1555,8412557571909225906326),(1556,9003105606939157643476),(1557,133603213639863),(1559,109415461452999943349174379),(1560,8929282601847367581903),(1561,1044962122311327951),(1562,1693419987928424473),(1563,932333094467485841),(1564,8965950886371300622508),(1565,1058466323519676623),(1566,981870488190181403),(1567,1058470170803519662),(1568,927840490828922958),(1569,118761685909711),(1570,2535600816102142132265419658395682),(1571,14020088512500852293692),(1572,8486430115490425069607),(1573,8966176092744169619654),(1574,102266259095598),(1576,8412701696994047139994),(1577,309519165923766777377276010522),(1579,129207314809039),(1580,25233924197),(1581,1026942225639629000),(1582,193528073011292),(1583,936862535235526815),(1584,1058448728716075162),(1585,299615645461887275586459992086),(1586,16617195862012035674647215643683856399),(1587,837701420219359255),(1588,3468402267056396386336),(1589,1094478076094881962),(1590,8043744286519219970071),(1591,13355929156955920621615),(1592,3468397755758845100058),(1593,1026938926433222798),(1594,96218408689806),(1595,8486484121854260568154),(1596,11812593834),(1597,70730204169238078947467406),(1598,14020088505352482938909),(1599,846776797316358304),(1600,102266795712559),(1601,86441553689108172293513230),(1602,8523422699330979070151),(1603,15053106169082238533698),(1604,118211460325521),(1605,127008761233447),(1606,14020088509751536091181),(1607,118208238706830),(1608,1896072624640639014),(1609,6863008500583537827867),(1610,1040432681274695830),(1611,4243174508307478405146),(1612,1094498968963571890),(1613,8966135553749580988598),(1614,3367548648892281095422663763606074239930875922),(1615,837769590141607959),(1616,8486340022608230563896),(1617,12282380447),(1618,1040455773166624934),(1619,6936795525814831874208),(1620,1612398074918617126),(1621,37783101309053563100856352),(1622,6863008549519725232191),(1623,1878064824006098994),(1624,3468267135425726201894),(1625,11437499272096421175334),(1626,125908511481958),(1627,1044962121573064870),(1628,837755298839748666),(1629,13060772240176380764199),(1630,986406528444915871),(1631,224308023312483),(1632,282281160255261575416230772770),(1633,968370137890807953),(1634,309521584070553923360387235865),(1635,10604478497),(1636,118209245347999),(1637,100067235987519),(1638,986391685037899935),(1639,981884786002575423),(1640,14631010397),(1641,1058472916629209118),(1642,1089984367642452046),(1643,1089950282781990928),(1644,4464634533976249663520),(1645,6161635893072045137962),(1646,7600878270131204579382),(1647,100066228953135),(1648,8486321992267675230262),(1649,1585318752055582793),(1650,128104850071694),(1651,13208332681419566997542),(1652,115459191160925),(1653,8929151935873978343439),(1654,113261912137782),(1655,6715317436811363737627),(1656,1094478076094881946),(1657,837769597994262591),(1658,1035883993079472151),(1659,13208386729564038815782),(1660,113259362353233),(1661,927827294809628700),(1662,8633913996085943459883),(1663,6973711525362110013470),(1664,129207985979598),(1665,833266548055834670),(1666,1035941172315086919),(1667,6174523424),(1668,127008760987814),(1669,711654509138894875),(1670,963872585442344983),(1671,111611974221965),(1672,126452159619177),(1673,8485749997727039873047),(1674,1035926881885814886),(1675,128649974456375),(1676,6752292044732422135854),(1677,1053955570891857998),(1678,32245729223885093587722448002847536974933002567705),(1679,8523179475807733686318),(1680,103365905481785),(1681,8966176069101918019757),(1682,111829881506892948957519927),(1683,87971601793167),(1684,128657491050589),(1685,12282224794),(1686,93694038682141518159069203),(1687,73450951463264433928257740),(1688,15503999151),(1689,14905496164052754554914),(1691,10603716655),(1692,109412398870107956040917039),(1693,56826413437437686773571754),(1694,927841589534507071),(1695,1099011913835569335),(1696,96768768680078),(1697,133605830910135),(1698,14942425704639981224002),(1699,3383358),(1700,7018496128474099116123375454617626),(1701,19109680895795185690677187267669409802),(1702,123617129618052973334986786),(1703,222109000056931),(1704,309515236398254127623461552138),(1705,2535600817310809674953263623241762),(1706,108203104088588605979025455),(1707,309519467970790291087813050434),(1709,7600896314764337471503),(1710,963870386419318807),(1713,99517682008208),(1714,130304208896168),(1716,109412029912708484048576559),(1717,8043600139993183862816),(1718,810745250980306975),(1719,10469253151),(1720,98967590600816),(1721,1035889492785487943),(1724,981886981401468955),(1726,10469965917),(1727,113260167405646),(1729,10469900381),(1730,47523694051143133790194472301361365006),(1731,70726772673956772296654880),(1732,471006295509478222088051828111751963336730),(1734,128656685768782),(1735,8523413677286706536616),(1736,927827291319812129),(1737,6241869848),(1738,119856431865889),(1739,4908788834487855891948499601178680),(1740,10469900321),(1741,8486430094600778137656),(1742,14020579451587936239676),(1743,194074406273071),(1744,8670987648569691291822),(1745,61147023406922231373257586619848196130),(1746,309521584107541994799045943358),(1747,510079054068537108544834756630),(1749,1094503917570973879),(1750,1094503914618151085),(1752,508958440241479712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546917 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44e0ba87191711 0x30ac15cc2d71871 0x2b6a160c2711b5a 0x14141b8c0c30346) (w 0xb0432e80870e76 0x34dc107803b04e2 0x35c629403b92a2 0x365c1ec43b9898e)) (q (w 0x2be4461441f937e 0x10346bf446f918e 0x273a332c4f109ea 0x2be443a46ad80a6) (w 0x32d41b4471990e2 0x270c437436986ea 0x20e457988748ea3 0x100a43bc751081a))) (q (q (w 0x21dc27a48879242 0x21de69b8d9f09e2 0x2312477c0111a11 0x22dc45f8a5110fe) (w 0x21fe42588cd1192 0x12fc2f4840b1379 0x216c3fc88a110de 0x21d2480c3cd118e)) (q (w 0x219c3f6884f1aa2 0x2406480840d082a 0x117c4788af10899 0x894012812a889b) (w 0xda628e836891e3 0x252e4628db110e5 0x179c2ff865311e1 0x2be2478c04d1206)))) (q (q (q (w 0x213442489678586 0x4ac0c080e5057e 0x17fc480804d11e2 0x240c48a8afb0156) (w 0x53469b894b10ee 0x30343318a7490ef 0x21dc48a84070cc7 0xa2469b803b029a)) (q (w 0x9de0ba82768513 0x1dfc3b3856f1ad1 0x21de3bb87790ef6 0x25ea4a5c1e30645) (w 0x22044318053081a 0x2f8c5c8853090c7 0xad617e82b506f6 0xafa298c71910e5))) (q (q (w 0x145c29647198346 0x35c46d88c4092f7 0x11be23788c49343 0x3445f885090569) (w 0x13d437186290256 0x14c4029846f081a 0xb0c16b8333083e 0x34dc04380c30e32)) (q (w 0x5344a8803b0512 0x12242268508856b 0x21c1ba83691642 0x254469b82b5007a) (w 0x30c431403d8076 0x25440a68d370152 0x2ac4e18d7e856b 0x23c451e8901049e))))) (q (q (q (q (w 0x6044d0891515f6 0x5345c182bf04d6 0x14c46d8846e883f 0x34dc15a841f0586) (w 0xad601d8289029a 0x246c3bc8cd711f5 0x248c44d441f8efa 0x35c41ec8bbf1646)) (q (w 0x15a415f444d84d6 0x2e0c226817b0186 0x1cbc644841e889b 0x245448584070832) (w 0x21c22682c308de 0x53469b803d056a 0xf6144803b12a2 0xad618c8161067d))) (q (q (w 0xad43a889130cc9 0x113669b8da704a2 0x5dc0b980c30235 0x2a4613453185b2) (w 0xb640bb8173089a 0x11360a68289007a 0x120c12882b519d1 0x1040238403083e)) (q (w 0x2424203872f01a2 0x245457d890b120e 0x113461382d90152 0x5dc16c80870a62) (w 0x53469b803d02e6 0xee144803b12a2 0x28a201ec3750911 0x2ee424540879216)))) (q (q (q (w 0x14e40434289890e 0x14c61ba8932889b 0x1f7a2b4ccb91079 0xec3e88d371b62) (w 0xcd42a18d568ccb 0x73c20686b116ce 0x34dc28e82010fba 0x1f7c3f287d70f9e)) (q (w 0x2aea3a8c5970fc6 0x248c5b3890b0baa 0x1f6a431c40d0a72 0x1f7c3f188630ea2) (w 0xec69b87e50f9a 0x23c66c78a708ea3 0x2f746228ab5067d 0x1c3c39782770b9a))) (q (q (w 0x242c16182cf097e 0x1f8451c8af916ce 0x1f8c43187db0ea2 0x50c66387df081a) (w 0x1f1c3e78d370cca 0x199601d87d10fca 0x2adc2ee83091aa5 0x280c4db8d3912d6)) (q (w 0x1b5c36e86d91416 0xcd23a8c56f09e2 0x130c25f89151842 0x8043ee81cf0ea2) (w 0x1f1c3e78d370b2e 0x1f7c3f187e50fae 0xc240b847518a3a 0x1d046a28ba50bbe)))))) (q (q (q (q (q (w 0xb441678415097e 0x2be448a8afb1216 0x1f5c3e387cf1472 0x5c2480c7e30fca) (w 0x128c6a289138472 0x175420a870f05a2 0x2bec48580870b76 0x1f6c29c8923122a)) (q (w 0x34dc48087e10ea2 0x1f943eb87c70f9e 0x63a3a8c7df0fc6 0x1bac31f85f90472) (w 0x1d0427f896b12d2 0x242c19a86530e1e 0x1f742b781cf0bce 0x34dc14e85970402))) (q (q (w 0x1f8c3f287d70f8e 0x13b2100c51d0fbe 0x240648189831b4a 0x12fc2758ba50b21) (w 0x150c19f82371202 0x1cbc13b85cd17ba 0xb0c16882cf0e1e 0x1f8451c8af91216)) (q (w 0x1f1c3e78d370402 0x331c3ef87e30fca 0xec3e687510286 0x2e0c1368a648403) (w 0x100c5e18c5c84ef 0x13e449b835914e6 0x1f7c32c858305c2 0x1f743f781129267)))) (q (q (q (w 0x94419f83051266 0x1f84127805d04ee 0x28e44c18ac30586 0x248c4818753010e) (w 0x1d7c10087db0a72 0x1d440a18cc705be 0x83c33287e30fbe 0x80601d87cd1a6e)) (q (w 0x18f411c81ed031d 0x35145d281710bbe 0x194c3a08415097e 0x245457d82d1059e) (w 0x28e457c85e71216 0x34dc14e87df0fc6 0x1f843eb87c70f9e 0xec3f282011856))) (q (q (w 0x267c612418f8a3a 0xb7c18c875f067e 0x1f640c78143198e 0x248a0c7c2010076) (w 0x1f6c3ef87e31472 0x34dc61587e1031e 0x1f720c7c03b0402 0x36ac4a384f90dde)) (q (w 0x1f7c57c87e10df2 0x299418b82c31a6e 0x1f8c10082d905ae 0x9de01d87e5031e) (w 0xb4669185050df1 0xc5c13b8af90fc2 0xb5c16c8a650fc6 0x34dc3f2818f0586))))) (q (q (q (q (w 0x331a01dc2010076 0x192a0c7cc01063e 0x8060238ae7047a 0x190213bc5031295) (w 0x93c39d878104aa 0x8043ad827702f2 0x83c2818d090302 0x1e743d1878b1a6e)) (q (w 0x30041368b828403 0x1d6c3c0824f0c97 0x8043cd846b0772 0x1e743d1878b1a6e) (w 0xc143ab42018076 0x1d6c1288161067e 0x1e04109879b08d6 0x66415d82550c82))) (q (q (w 0x1e8c3ce8d370402 0x336a100c03b0f16 0x1e6c11b82bb039e 0x300413b833f04da) (w 0x1e2c69b820f031e 0x331c12781430076 0x9dc3ab879a831f 0xaec19f8255060a)) (q (w 0x93c0c7819904a2 0x50c0a78cc70eb6 0xec107878b0402 0x96c2b785b4831f) (w 0x5be169816f12d2 0x150c2a28d450ce2 0x1cbc3a0871f0b9a 0x2be44858b471202)))) (q (q (q (w 0x1e743cf87a10b62 0x1e143c6878b0f46 0x359417042018f2a 0x84e18f83211676) (w 0x34dc14e818f0401 0x250a0c7c51d0076 0xcfa12dc14f008e 0x14e453e4277846e)) (q (w 0x1c3c190c79d05c3 0x1e843ad87991216 0x8121dcc03b1a6e 0x84c19f825303f6) (w 0x94e0c783b88427 0x18bc1a4857b1659 0x16e42dd82d30cde 0x10f439788fb010e))) (q (q (w 0x694485870f0a72 0x1e5414e824f0c96 0x1e843cc878d0f0a 0x255458d43498f3a) (w 0xee66b787810c82 0x1e743cf85b11245 0x240c2ff83b90692 0x1e2c3d187a10f32)) (q (w 0x94c0c7803b1a6e 0x1de42b784a2831f 0x1c9a129c77f0eee 0xd2646188bb1816) (w 0x63e01d818f0f05 0x25ac4b481350c71 0x282c329870f0e82 0x73c2b78d390e0a))))))) (q (q (q (q (q (q (w 0x23c427c85030f36 0x1e5469b829d0a3a 0x7a43d0878d0f0a 0x1e8c16c82d71802) (w 0xec0c7879d0f16 0x4d42268798826b 0x1e841618d370f3a 0x1e7a09ac03b031e)) (q (w 0x34dc09a83b995f2 0x63c3d187a10586 0x8f43a241358076 0x11ae01d87a0831f) (w 0x11c22dac56f16a9 0x179412d8d850386 0xaea12dcd37008e 0x93c4cf811b0022))) (q (q (w 0x96c3ad82b508e3 0x10dc076425b8f2e 0x30c02685950866 0x2424483859f0b42) (w 0x46c15d80a904aa 0xb7412d81730332 0x4043c687970f0a 0x240c2ff890b0dae)) (q (w 0x2d1c38f85e70ca6 0x34dc09a8c2b0f3e 0x1e7c2d8803b0f3a 0x46e01d81351856) (w 0x1e020cccd3715f5 0x34dc08d825b9692 0x46e01d87a308d6 0xb843ad8b410569)))) (q (q (q (w 0x4d469b890b0e1e 0xec3ce87990f2e 0x34dc08d825b0b2b 0x46e01d87a308d6) (w 0x131c3c980f50f01 0x9c40cc82fd096e 0xb6460083170f46 0x4d401d811b05ae)) (q (w 0x1e8c2358d370772 0x46e01d811b0586 0xb443cf85b11251 0x2b6c005807c8333) (w 0x35b460080370346 0x9c46d5865d0226 0x35bc0a7875b0286 0xc64238833e806f))) (q (q (w 0xdc3cf896700fb 0x53c3ad87a30f2e 0x300201bcd6f0286 0xb0c16b82d90332) (w 0xdc3cc85390b2a 0x46c6b783190f3a 0xec69b820f0f46 0x1dd201bc46b026a)) (q (w 0x10646c1411b84a6 0x1cbc57d8915083e 0x246c56041359216 0x1df435f88c48333) (w 0xec01b878284b7 0x33e42638cfa806f 0xee605e86628077 0x55457d803b1229))))) (q (q (q (q (w 0x10962b7842488d7 0x11c63ae84190f7d 0x28f22cacab71121 0x245231cc4070806) (w 0x11c2320ca3d1222 0x231a325c9151692 0x198e325877f0dea 0x8f4212466582aa)) (q (w 0x1e2c3b38845108e 0x6c337c84d084b 0x1dfc0c788c68d7f 0x84c0b9894a8ddf) (w 0xff409f421382ba 0x57437cc0bd0deb 0x34443774705806e 0x55432586ef918e))) (q (q (w 0x199638286648ea3 0x1c162818b5b11e5 0x63c29b85391086 0x211c425842502ae) (w 0x6c3c5884d0ece 0x303c01b44258cca 0x28f23f7c4250ccb 0xdc27a84070772)) (q (w 0x55c19082008773 0x80443b87748403 0xa74109887f0772 0x1c045018507006e) (w 0x1fbc48586d70eaa 0x4d2100c425041e 0x10943f7820102aa 0x14e46078842826b)))) (q (q (q (w 0x211c4258157031e 0x4d400d878b0ece 0x1be209ac037084a 0x33445b3420182be) (w 0xc860d183988427 0x4d21ccc0bd173d 0xe6209ac0370402 0x364457d420182be)) (q (w 0x109635f86408773 0x328235fc50311e1 0x109435f86410036 0x29b409d80f30586) (w 0xb6401b815d017a 0x6c3314425826a 0x2c743dd466f8cde 0x4d23f7c7bf0f86))) (q (q (w 0x1afc33748778676 0x4d4212815505b2 0x1afe2238bb48cdf 0x19bc650801b0ea1) (w 0x80409a82c3084a 0x16c44b64425806e 0x2134424884b0f5a 0x1094332466f8036)) (q (w 0x4ec0798640884b 0x6c3a880bd14da 0xdc43b84251942 0x19ba09ac1350586) (w 0x4d2212c01b1556 0x1dea09ac0370402 0x2c8c66c420199d6 0x82c1f2464187b2)))))) (q (q (q (q (q (w 0xf960b28d328417 0xbaa332c29d16a1 0x6c17642eb8036 0xba600d82e885db) (w 0x18c2197c01b065d 0x6c4af46318036 0x1d4644d86268cdf 0xfc243bc4e512b1)) (q (w 0x135c33e43f189c2 0x21fe1958c1e8cfb 0x1792478c4db167d 0x59c60b45e589ae) (w 0x24460a9896c9203 0x354a085c1570215 0x5a4392492982d6 0x13962728b8c8e4b))) (q (q (w 0x1c2a499c3291361 0x6c5b7470b8a22 0x137626e861e9287 0x28d2277c4d909dd) (w 0x13a44e1461f82d2 0x19de00d867689d3 0x285a4a5c3291465 0x6c5f544d989b2)) (q (w 0x1c76196871c92a3 0x1622429c88910a5 0x140c2d344d789ae 0x25560ae8b308b13) (w 0x1bca4acc01b16b1 0x136c67146f38652 0x257e1958b9a89b7 0x21ea270c4e11549)))) (q (q (q (w 0x144c494487b8036 0x139619684e49253 0x13a2178c01b05e1 0x1d3c43a44e9865a) (w 0x259e20783f28e9f 0x25b609d8a63027d 0x9c415e81310cf1 0xd2445946798676)) (q (w 0x10646c34349918a 0x106420f499f8efa 0x164c29c88b0883f 0x267e4cf841f1582) (w 0x112c230835117f5 0x34ac01b444b9442 0x230c21488bc9343 0x2c2c21988cb0ef6))) (q (q (w 0x58c33184f110a6 0x19e4068815f0286 0x4d44d080f719a2 0x214a214c03702ba) (w 0x192c2b586c90b6e 0x13c437785070dae 0x10a415e82f90642 0x34409880f719a2)) (q (w 0x57c0ae81431342 0x4c601b81350cf2 0x14b41ac83f51b19 0xc862c985910a6e) (w 0x1de445d899110dd 0x992190ca3d0642 0x1dec3b8877d0ec2 0x107c4cf823d0fde))))) (q (q (q (q (w 0x1b6c47686dd1406 0xcec098441f8dde 0x21741d688508263 0x2eec3bb44298682) (w 0x8f43bf877b0efa 0x231460585d08b6f 0xdc09886f88c97 0x1bbe07b8ba08cf3)) (q (w 0x58c21982010641 0x34458580bd14da 0x280c4eb85091742 0x1b644db85b70dba) (w 0x1b5c4d48429083e 0x192c3318cd110a6 0x5540cb86db11da 0xadc17e41978586))) (q (q (w 0x80607883190276 0x4c43778679032e 0xdc1cc8037026a 0xe741ab41978262) (w 0x159c2b685810b1a 0x19041cf817b03be 0x192c001800f1b12 0x4fc51e842108d6)) (q (w 0x1b2450188ed08e6 0x29405e8a6d13ae 0x1b5c36e86db089e 0x13445d084f101a2) (w 0xb0c100815519a2 0xb5c2e3848d05b2 0xdc09886ef0cf2 0x4c41cc8135032e)))) (q (q (q (w 0x9c465140a5806e 0x29609a8037014a 0x2dfa098c3fd12c9 0xafc09880c101ee) (w 0x4d401b833b0182 0x30409a896d014a 0xb42098c037014a 0xaf415c83170346)) (q (w 0x304098827115b6 0xde01b8135014a 0x1e2a052c5390e89 0x2242098c76702ae) (w 0x22343b7889505c2 0x30606086f4826b 0x65e4ee871f1699 0x1f6a100c0f509a5))) (q (q (w 0x101c26f42b795fe 0x21c57c8d108643 0x11c0a38c828733 0x1f943bf88970f8a) (w 0x5143df41479a6e 0xc541ec41458fbe 0xc5452a439d862e 0xc641d2441f862e)) (q (w 0x4e41b0888c8843 0x1434660442988f6 0x15bc69c896b12d2 0x26a409c880a889f) (w 0x228c4ed889a88d7 0x2efc54788af114e 0x11ce5df889f04aa 0x1d9a246c19f1a11)))))))) (q (q (q (q (q (q (q (w 0x6c4238843014a 0x15bc27d86fa814b 0x21c1cc832489bf 0xd846188838864b) (w 0x26a409c847b107a 0x34342d888fb0e5e 0x213442488471086 0xe66283884b1076)) (q (w 0x160618b81e10645 0x313418a83171765 0xc96192846e862f 0x11be12985391515) (w 0x95447086af0575 0x5143ce45b78e1e 0xa41418900828b 0x155c2ef85cf0352))) (q (q (w 0x26dc47685210aaa 0x1c4438988e11416 0x13ec2d8858f0e1e 0x205c40985390ade) (w 0x203440c881b1022 0x197439d4641902a 0x1dd2325c2710a0a 0x3452331c8b3047a)) (q (w 0x35c459185cf0a72 0x28942db84a28cf3 0x16c427d85390ade 0x212442388451086) (w 0xd8a2dbc01b109a 0x23429083810d42 0x211c27d86ab155a 0x216c45d88b30ef2)))) (q (q (q (w 0x241c3a98ac31186 0x1abe20c8baa8d43 0x173c2c9876d0b19 0x1bd629c88d511ae) (w 0x32941b481b711dd 0x92443e41b79866 0xdc40d436985b2 0x5a4302864c8df3)) (q (w 0x14342888c6e8c9b 0x7c413e81a70c9a 0x19bc17882ed044a 0x262c37e8997039e) (w 0xbc607486210c4a 0x1f8c3ed802b1245 0x70c17446218fbe 0x9340524625860a))) (q (q (w 0x262427040a5846e 0x193606f84b90846 0x1a2237dc1811495 0x99401a47118286) (w 0x1d8c0b087a9098e 0x14e42d887110832 0x20144088815102e 0x2064037880d0fce)) (q (w 0x1c460a186f9006e 0x347c3d4826513a9 0x20340a1815d1a32 0x1c4e40a88050fce) (w 0x14ca3b6c4c715d9 0x305429b83590346 0x1d8c3c384190d12 0x1f243b687a902c2))))) (q (q (q (q (w 0x205440b85b10e26 0x1bc40687e7100a 0x1be40b180371032 0x1c620d1c7110286) (w 0x68c19d87138186 0x68e19d8c2b0e22 0x13b44ad83211015 0x26a440b8d190dde)) (q (w 0x1c460a78ae68643 0x240238cc1490ed9 0x155c014827d034e 0x28342ef859f0a42) (w 0x1904409856f09f6 0x282c4708539101a 0x1cc44db872f143e 0x205c2d8881111f6))) (q (q (w 0x202a0d3c8151032 0x12c425b88071746 0x1a242788407081a 0x1f240d38641966a) (w 0x1cbc39c89830642 0xb74408853911f6 0x16c440a81630346 0x1be401b8819102e)) (q (w 0x287c0cb8bf88643 0x1bac36b86d90866 0x1bbc31884ed1016 0xa7408f8d191a3e) (w 0x205c40a81630df2 0x9da0cbc51d00de 0x106447c8b4b0586 0xb645654277829e)))) (q (q (q (w 0x15bc13b876300fa 0x16c440785091026 0x205c38c87a90632 0x20343f38805102a) (w 0x3112318c81900de 0x2c416784790856 0x1a2436b89a90f0e 0x1064388827711f2)) (q (w 0x205440287e7029e 0x3d423542778b62 0x1e1c5f8872f0162 0x1f41618d030ba2) (w 0xc6431882770ec6 0x65c3e487190f52 0x205440b85b10642 0x203440787e7100a))) (q (q (w 0x58c01b881900de 0x30203ec1a30df2 0x260c32040b1874e 0xb742e681a70e72) (w 0x204429c88170b62 0x2c43e48819102a 0x68c37c803700de 0x2fd4405419780fa)) (q (w 0x336450f84b1096e 0x17443c3872f029a 0x1ea418c87130586 0x20143f3880d0e32) (w 0x1be440b85b1102a 0x206403780b10f92 0x68c03e8197006e 0x2c6160864a80fb)))))) (q (q (q (q (q (w 0x3514349841309d9 0x16e42dd854302e2 0x1e1c61a85d10ba6 0x1c0c16188ed1306) (w 0x7ec2ab833f0dfe 0x251c27c81e90386 0xc5c39d8bb30ade 0x36ac089865d1026)) (q (w 0x1f9c40288150162 0x1be401b8819101a 0x1f603e82710346 0x3132058c359126d) (w 0x188203ec07d006e 0x612089c7e11472 0x22aa0cbc33d0676 0x92415d8bbf08e6))) (q (q (w 0x7dc0ce8237048e 0x784102833e8347 0x141c0cb81a30b02 0x67415f419780fa) (w 0x19e20cbc07d032e 0x306c68a89bf09be 0x76c52a83d91ae2 0xccc4ae8d3b0386)) (q (w 0xb0c16b833905b2 0xae20cbc07d032e 0x9c4615833305a2 0x9ac3134197832e) (w 0x68e0cf82bb10fa 0xccc4f981db1a75 0x83428a81a30672 0x212a0cbc07d032e)))) (q (q (q (w 0x46a0d1c01b0b6e 0x15bc12d411b8e22 0x44a0d3c8cd117e 0xd240d3811b0316) (w 0x1d544c1871f1406 0x8dc0d18903168e 0x62e0cb807d049a 0x7a60a682df0eb5)) (q (w 0xe6431c801b122a 0x8a405e81130026 0x1f4126818b040a 0x62e12a8507032e) (w 0x280c1a4811b034d 0x2d1c3aa89830e3e 0xc8c08981a31206 0xafc1158227027e))) (q (q (w 0x934123833d046e 0x62c283819700fa 0x18e448a418b84aa 0x11ec3bc8359029e) (w 0x240c4c186c50236 0x231208dc7551406 0x2f408941a7834e 0x1d5450181a70236)) (q (w 0x8ac11383230346 0x62c15e82bb0152 0x934123823702c6 0x46e283819700fa) (w 0x11bc45c81991161 0xd240d3c1a70317 0x2d1c3aa871f1406 0x30c15f422b8346))))) (q (q (q (q (w 0x9541158205044e 0x1a8212dc507046e 0x1d540b48a03034e 0x89c19181a30456) (w 0x2a408981e90302 0x30412d82bd0576 0x65c283811b08ea 0x934123833d046e)) (q (w 0x280c54540c180fa 0x5fc29c88cf0ee6 0x295c3a883d91ae2 0x934123823704da) (w 0x65c060821b0492 0x30603e818500fa 0x302a089c14d0f41 0x280c3448cd712de))) (q (q (w 0x1df208dc4f50dba 0x1d3c08d88c50e8a 0x248420086db11da 0x9fc31c84f50a6e) (w 0xff40098b1113d2 0x8dc1b48197181e 0x189c1368509049a 0xaec43e8c950a2a)) (q (w 0x30403e819f041a 0x46e20688768183 0x19400d8b111229 0x16c6508069147a) (w 0x1f419c819d0466 0x61606082c3032e 0x28f44f4853711ed 0x194034800f1622)))) (q (q (q (w 0x67c11982c300b6 0x30403e81850672 0x212c19a88be8347 0x7740d188cd118a) (w 0x8bc27c89f30386 0x1f40c2819f091a 0x30416c8339032e 0x12dc4be85e080fb)) (q (w 0x61620683f08183 0x12ac21384b116d9 0x2dcc2c94197895e 0x69e10282308347) (w 0x1dba0f4c37f0a45 0x1cd4267420d9656 0x89e21b8d4a8437 0x8ae1de8a8115e1))) (q (q (w 0xd9209bc19d026d 0x109c523425b92f6 0x9c63328d5c84d7 0x2d5a13bc92512b1) (w 0xae639a8b5f162e 0x2c2215dc0bf173d 0x32a15ec351088a 0x2fc39442bf813e)) (q (w 0xb4603381408583 0xf742b142d7817e 0x21d4270889685b3 0x165444742df9182) (w 0x3c0058488862f 0xcce05787a28643 0xce602180e90935 0x1e3a19dc0490efd))))))) (q (q (q (q (q (q (w 0x55c3cd4365829a 0x5343c943698eee 0x5343d143998faa 0x10ae021890487fb) (w 0x156427082e5156d 0x242c38086d10e82 0x15bc00d88cf1206 0x11a2235c3a90086)) (q (w 0x13144d94469859a 0x2a4a239c0430036 0x2d1c21386fd15aa 0xd2c1a684ce891b) (w 0x6c2468b00869b 0x892246c04305ba 0x131602181890ca2 0x2f7c28183e10435))) (q (q (w 0x137e00d8aa68437 0x11ce18580df08e5 0xcfa160c15d0581 0x53c3b5824d12ee) (w 0x137e16e84df0286 0x137c136819f12f1 0x31bc19a8c4d0386 0x169c2d584f90a0a)) (q (w 0xb043e88339084e 0x36745aa83050b5e 0x21a468d886f10da 0x26dc37e89dd05ba) (w 0x67e021801b168e 0xb9c3ce80a916ed 0x20bc213848d090e 0x11ac37084e1118a)))) (q (q (q (w 0x6c5a389dd0752 0x1034276426d8086 0x260c03e826d1176 0x67c021801b1206) (w 0x22420cfc4b109a2 0x12c40cf886516ce 0x34439b419f8036 0x27745bd84270936)) (q (w 0x9b6021801b168e 0x1f7c3ed88630fa1 0x2dec213833904da 0x2d1c4ee84d10962) (w 0x10c00d819f0436 0x44e08987e284db 0x9b44398b671189 0x218a136c01b0962))) (q (q (w 0x86c44688650036 0x9b444a8891033e 0xd6422b419f8086 0x280c1f88555174e) (w 0x1d043a489d71416 0xea455b856f081a 0x2adc4c784e084db 0x115e4c584d68583)) (q (w 0x1e8a235ca1d0fbd 0x4f2246c77f02ae 0x277424d80d10642 0x6c258815d168e) (w 0xff421144d78086 0x1f9419c86c90dae 0x13445bd842709ae 0x21d446388970962))))) (q (q (q (q (w 0x10c603419f833e 0x119c1a6849087fb 0x1034448419f833e 0xea458744d790ca) (w 0x54628a815089bf 0x4a2278c04309e1 0x1f422c0c0431346 0x299c3c941918322)) (q (w 0x169e0e78ad48b2b 0x1b8437e85af1425 0x16de1d48b470b6a 0x16da310cacf15b5) (w 0xb343c545b78086 0x9bc0ed817e8c63 0x192e2078ade8c83 0x1862328c0af09d1))) (q (q (w 0xfcc24c84e1003e 0x13cc36b89d70d92 0x186602183a9081e 0xbf2325c0430c95) (w 0x13b2320c2ff0c82 0x10c20687031306 0x199623384908cbb 0x155a33cc37b12c1)) (q (w 0x1a2643a886d1a36 0xdec350c1a10a69 0x313464085b68dc3 0x20e4422884d108e) (w 0x13e437045b78086 0x211c1d4865d161e 0x12c441c8845109a 0xbf42d28bb48df3)))) (q (q (q (w 0x33940df833f021a 0x1b84299854d0492 0x1be418c837b0342 0x313401b85b68df3) (w 0x50c68345b78086 0x341c03f8b108dff 0x2f8c19083db000a 0x1994258834d15ae)) (q (w 0x4361a6810d0222 0x24aa088c66516f5 0xc6408682fd0b4a 0x67c2db83710e2a) (w 0xd341bd81110962 0x44423084cf06a6 0xd3437c85b70e96 0x436258819f09a2))) (q (q (w 0x155c12481c318f1 0x1b8410b84f90a9a 0x333c5b342178342 0x197410b880b006e) (w 0x223c448856f069a 0x12c40868865112e 0x53c325410d8086 0x1b3c5018ba6842f)) (q (w 0x210c1d485390932 0x211442688471096 0xc8602184b11072 0x4621b8c0f10e41) (w 0x34417e826f0dfe 0xbdc5a389dd0936 0x10c18c85051a86 0xc8426783e30e96)))))) (q (q (q (q (q (w 0x109c268819f0962 0x434282873516be 0x223429c8c1c8233 0x225c4478891112a) (w 0x434258811910ca 0x1d9c53d878a821b 0x466423815d1986 0x207408c808316cd)) (q (w 0x210c03e8847109a 0x43426884b10436 0x10c0cf884b1072 0x46611c83f88107) (w 0xdc6408b67108d 0x12c441c8083189a 0x2712041c043033e 0x2a62190c3e107aa))) (q (q (w 0xc8426783e388c2 0x4421fcc083021a 0xbf4068849b084e 0x16de02183190962) (w 0x16dc15c85a50221 0x1d2c38a8b4713ba 0x20c086834d0086 0x133a088c3f909a2)) (q (w 0x18821fcc35306aa 0xd341f180c30922 0x11842368d3e8187 0xfe4061811088db) (w 0x5343c540838106 0x14c47385208187 0x159c40581c30312 0x133c1f083d50642)))) (q (q (q (w 0x22341f1853909f2 0x224415c87d505ee 0x22543a5834d0436 0x2194445810d09a2) (w 0x20c412819f107a 0xc8401b880a8223 0x20f4088846d099e 0x10c0cf810d0106)) (q (w 0x20e0218d9a806f 0x1f72086c0430545 0x3354439411194ba 0xbac33a8c46833f) (w 0xa8e02188f48437 0x4b2094c0430251 0x10c23b412d8086 0xc8602184f48573))) (q (q (w 0x4ba095c0430255 0x10c4ab412f8086 0xf86021849c87ab 0x12621f1c0430935) (w 0x10c27943f98086 0x11de02184ec88db 0x11f223dc04308f5 0x10c23c447d8086)) (q (w 0x1246021849e88f3 0xfd21f9c04307e5 0x10c1fb43f58086 0x1266021890887ef) (w 0x2be224dc04315cd 0x10c58e449d8086 0x133e0218b74893f 0x2d8a268c04316f1))))) (q (q (q (q (w 0x10c48644ed8086 0x13d602185e689e7 0x2d1a2dbc0430ea5 0x10c48145e78086) (w 0x192e02187548c43 0x2f32332c0431285 0x10c48346758086 0x1be60218bca8d9f)) (q (w 0x1ba37fc043122d 0x10c5a5406f8086 0x1c4e02189148e07 0x1ac238cc043144d) (w 0x10c35546b18086 0x1ca60218c188d57 0x2e72398c04311f1 0x10c49147378086))) (q (q (w 0x1d26021887e8e8b 0x31323a7c04316a9 0x10c15547538086 0x1d5602188ce8557) (w 0x1d5a19ac0430669 0x10c37347578086 0x13de02184f68dcf 0x236a366c0430d99)) (q (w 0x10c658476d8086 0x1f2602189328ee7 0x31c210cc0430431 0x10c33b47ef8086) (w 0x20ee021894c8cef 0x123a43ec043192d 0x10c0c7448f8086 0xc960218324831f)))) (q (q (q (w 0x16d2226c0430899 0x10c43145b58086 0x10a6021842890c7 0x28c243fc04312cd) (w 0x10c34b48af8086 0x21e02180868d2f 0xee245ec0431691 0x10c03e43b98086)) (q (w 0x68e02181a280fb 0x2f02060c0430181 0x10c6d848cf8086 0x236e021893891ab) (w 0x2e02470c0431689 0x10c0cb48e78086 0x1c460218710832f 0x292477c04318d1))) (q (q (w 0x1b1423d40438086 0x15f413887ca814b 0x23d61cf83f884e3 0x224a47bc0490259) (w 0x131c25b87c11666 0x11b41e7859091f3 0xf3e20986d70e1e 0x240e20484b508d9)) (q (w 0x241647186d70641 0x2662473c8e7081a 0x2662483c453012e 0x4a222dc45b0112) (w 0x22605580cb0112 0x1884484c98308ed 0x1dec47c88ca9217 0x1b5a47cc79f02ae))))))))) (q (q (q (q (q (q (q (q (w 0x101423b839f0e8e 0x113445a8b2f080e 0x23245b38871059a 0x224c3cf88c31196) (w 0x6c598883101a2 0x23e409e80f11092 0x50c02c80bd0026 0x2f63cf81570ef6)) (q (w 0x2f43e081530f3d 0x1f840a6879e817b 0xd6423d40bd817a 0x1f845cf877a8e8f) (w 0x2f43cf814d02ae 0x1e408e40bd8286 0x23e631484f480f3 0xf742b3490d825e))) (q (q (w 0x24564db85e687bb 0x199248bc1e1153d 0x27641fa4923839e 0x2bc21fac40d0642) (w 0x237a1c9c393071e 0x237e08f8d37047a 0x12aa492c0af0f3d 0x26a423c493381ee)) (q (w 0x101249cc72f084e 0x276443f49439436 0x4324a3c40f08da 0x10cc248494d8866) (w 0x256e57b849092af 0x100a149c2931825 0x278c37849658012 0x256c271496787e6)))) (q (q (q (w 0x11c095495b81d2 0x25e621983e292db 0x16da4bdc98d05d9 0x351c387497d9432) (w 0x11ce25e84729313 0x177a4c5c6c50c41 0x32bc2f3498d922a 0x59c0b5855a931f)) (q (w 0x267e029812e9323 0x2ada4d0c0d90e91 0x17ec3254915922a 0x268e25b84f08bf7) (w 0xbfa10bc3a9042d 0x91c63c49b18632 0x1c0432549b383b6 0x26362b7898c9387))) (q (q (w 0x100420183b71909 0x106423643b79276 0x273e2068320938b 0x28124eac4b907c1) (w 0x1ad431049db8342 0x17ee1d485fa93bb 0xbea069c0d30255 0x29e445749e383ca)) (q (w 0x6c017881c93d3 0xec61e383b093e7 0x1af24b3c04912cd 0x26d409c46bd93ba) (w 0x131c1fe49f98642 0x275606f89d493fb 0xd84506c0a50c41 0x285e2d8874e9427))))) (q (q (q (q (w 0x1004201838f18b5 0xc3418785f0871f 0x28f41d489668803 0x259e3bc88bb10de) (w 0x1f524e1c9c30ab5 0xeb61d6847b18da 0x286e44880e9108d 0x13d219bc07d066d)) (q (w 0x16c42cf4a1d96fa 0x19961308664944b 0x1d6e3ad82cd0ef9 0xd0c1a3855510b1) (w 0x28a6195802a944f 0xc82518c0531475 0xef446e49d993b2 0x28ce206849e91bb))) (q (q (w 0x1e251ac8ff0251 0x28ec43a407980f6 0x12ac52784ae80f7 0x294664885b6949f) (w 0x1f6c52ac14d0f31 0x1f7c5d387e494bb 0x11e2531c7dd0fa2 0x16dc4d28d0713ee)) (q (w 0xf4e1e983dc94e3 0x15921eecbc307f9 0x23e42714a7583c2 0x238600d88e094f3) (w 0x280c50c818b0691 0x16320c5c64b0b6e 0x243253ec37f0702 0x1e2a486c11f1452)))) (q (q (q (w 0x58c53681430536 0xd6400d83770026 0x3dc1ed8a4e8537 0x101c301829b1266) (w 0xa6e0358955159a 0xf6e301806b1355 0x58a540c0b308f5 0x1b5c4d48a8106ee)) (q (w 0x5742b4878b08da 0xd6400d83db0286 0xa6c56684070c06 0x544fa429b8056) (w 0xbc301806b07b7 0xa6e14d802b053a 0xa74017833d03ed 0xa741ed802e8ad3))) (q (q (w 0xf6c333894287b7 0xbc2b4814101ee 0x29b21edc06b053a 0x2af400880fd02ba) (w 0x9fc02140fd877a 0x440098a4b0262 0x1ac19e884b027e 0x211a021c24d0036)) (q (w 0x1b5c50585590ade 0x1eb442684c708da 0x317c0a1815d080e 0x2114008801514da) (w 0x8cc1cf801b01fa 0x1ac02182310386 0x10e015829b07b6 0x3f643a8d7f1955)))))) (q (q (q (q (q (w 0x4ce09981a1127d 0x26cc62083150b32 0x9fe00d883916a6 0x8fc63c81c31a39) (w 0x15bc55085bb046e 0x213c433887501fa 0x1cdc19087b10fda 0x1e3c166873110de)) (q (w 0xa7469e814310e6 0xb34041827f10da 0x1dac0ae8a3d10e6 0xa7469e878f02be) (w 0x24ca021c02b0086 0x12c425c8ccf077a 0x205c29b87048107 0xb3413289e9134e))) (q (q (w 0x20c4e2881b1032 0x203440287e7102a 0x57c3b181430f0e 0x200c017815d0f52) (w 0x20e194829d0036 0x24a44808029161d 0x272c2a2830f1a3a 0xca400d856f14f6)) (q (w 0x24442dd85b113d2 0xd436b8a0b059a 0x20343f38ccb098e 0x57c3b181430f0e) (w 0x200c017815d0f52 0x20c409829d0036 0x201c40c83291036 0xd601580430652)))) (q (q (q (w 0x10e01a807d1001 0xd4015807d0059 0x20e03e82f6806b 0xbda01ac035023e) (w 0x57c5e340fd823e 0x16b449c85d084ff 0x1e6a14dc5a90b5e 0x10c03743db82a6)) (q (w 0x15a619489408087 0xd22cccae50069 0x251c01a410b8216 0x26e04d80348c07) (w 0xd2382c9350069 0xcac2c0473798c6 0x1dae1a289068b03 0xeb2069c32b01a5))) (q (q (w 0xd1411343ad88ea 0xbc600d82f0844f 0x1312401c01b1a0d 0xcb447344c58652) (w 0x8260f08208865b 0x1862136c4b704d9 0x15740b14217842e 0x201e0348d408c33)) (q (w 0x221a473c68d0b55 0x258413481bb00d2 0xdec12d426986f2 0x24ec64448879806) (w 0xdd42988a0e920f 0x3232298cca50c9e 0x166c36a49118612 0x16bc279459b8922))))) (q (q (q (q (w 0x24d62198a469267 0x341a19dc33b0fc9 0x1b2a01dc7130076 0x2bc3c745838b06) (w 0x1f5455387e48d97 0x1e4c05788249273 0x251e16684f29283 0x1f4443280e91071)) (q (w 0x272e0ee8c78934f 0xf7247cc8f90255 0x267444b43dd85ee 0x1ee43a88c700f6) (w 0x1f8a4ceca670f1d 0x1e724f4c7db1822 0x12e44014a7b94ce 0x2a2e46a88c49007))) (q (q (w 0x21d254cc9050255 0x14c4374aa1896e 0xb345194aa58fbe 0x45a55ac895155b) (w 0x2a844324abb81fe 0x2af61b082b89543 0x164c2c7840d1b19 0x12ac20d84ae958f)) (q (w 0x9c1f489628837 0xf8c5238091078e 0x1b2450f847907f2 0xf1e25b84331352) (w 0x21ba565c0b30f31 0x2ec3ed4acd9ae6 0x2cc57e4acf9056 0x11e4565882a95ab)))) (q (q (q (w 0x33745674acb957a 0x2b5e23c82b91412 0x20bc41584a31065 0xae456b82b695b7) (w 0xc842058c8695af 0xc646634adf89e2 0x1f4c1388a1295cb 0x1f7c22687e295cf)) (q (w 0xac0a1833f0586 0x93425d87db15ca 0x2b9e0158ae695cb 0x19da575c3a907e5) (w 0x324c4124aed839e 0x1f0c3a287ba95e7 0x2eb44c74af78f7e 0x1eaa57cc433129a))) (q (q (w 0x21ca57dc2cd00fa 0x2afc01b4a8b9516 0x33ec25c820c806f 0x33ea106cd070e26) (w 0x1e0225cc15d02be 0x8540ea4afb95f6 0x2b0406e80db03d6 0x282c50184e10ab2)) (q (w 0x108c36b86dd0d92 0x1da43bc8a3d0ade 0x2bf61d484c707ce 0x131c1f38a3d07f9) (w 0x2bf44eb8aea95ff 0x28f4211864d0dae 0x50c26383e70ef2 0x4040aa8afe8c9b))))))) (q (q (q (q (q (q (w 0x193603e864d005e 0xc2c06f82c10ef1 0x37e25e864d0ece 0x1460e680510989) (w 0x1482160c0b91a59 0x2f6a25ec1b10352 0x140c1b78397141e 0x211427d884286df)) (q (w 0x1936670882c872f 0x8d4507c0151285 0x73c2b44afd80d6 0x30ec1c9835695ff) (w 0xe1e1c3845a962f 0x76222dc6b507ed 0x262c23e41d98c8a 0x2c6e18a8cf088fb))) (q (q (w 0x242a58ec31518d5 0x349c5984b1f896e 0x3a42484b2381e6 0x23a443c4b2b8866) (w 0x144c2868889114a 0x1df449a877e90f3 0x28e44f448e98ede 0x27a60058a44926b)) (q (w 0x1ec2522c4030f61 0x101c20684711912 0x2cbc3d84b338f7e 0x1efc203840d08e2) (w 0x12c42558cd0966b 0x2cfe25f8b66967b 0x136c2a18bd714f9 0x29f657d87c289b7)))) (q (q (q (w 0x17f2593cb2716f5 0x29243c04b418022 0x170c58c4a498f66 0xc8c3da827305f2) (w 0x5d40b98b1f0e76 0x1ee400a83731a12 0x1eac1948b350f8a 0xdce69887a900fa)) (q (w 0x14d41c881811491 0x1ac43de83731256 0x1efc3e187b90a6e 0xca459a8b410f8a) (w 0x1f43d58d310f52 0x2a043c0437396ba 0x1ec22e1c07d0f56 0x2c9c63984470426))) (q (q (w 0x1ee44c585c302c6 0x3c00983590f7e 0x4fc4fa87a88427 0x3c10980830652) (w 0x1f43d580150026 0xbc03289f48427 0x20c19487ad0f52 0x170e03e87ab0036)) (q (w 0x2ccc57d8cc7093d 0x291224fc7bf0f86 0x1ec2522c407081a 0x2c7c3da8a731426) (w 0x1f1452286b10f7a 0x127a524c7c30a72 0x2a45248163017e 0x1a7224fc7bf002e))))) (q (q (q (q (w 0x192c4858af71406 0x1f0c3df87bb0a72 0x11c402e87b09493 0x170c24f8a49081a) (w 0xdcc3dd87c50f7e 0x157c3de449f8426 0x1eb41b087a912e6 0x292400d80350652)) (q (w 0x1f43d587bf0f86 0x158a4b9c7bb0f8a 0x1b5c2b686c911ea 0x307423b84ed0f7a) (w 0x111c3d887b519a2 0x58c5938c73084e 0x340088a4512e6 0x14e4109849f0302))) (q (q (w 0x1f0c3dc83730f76 0x2922109c7c50f7e 0x1c52285350b86 0x1f1410980090006) (w 0x7042a640038f7e 0x1743ae40078736 0x2b043d48405047a 0xe7c59a826906f2)) (q (w 0x192c3878701161e 0x13e42a785051a8e 0x164c11b837c8013 0x29120e0cd470e1e) (w 0x1ea40e0847100c6 0x14841ac81810312 0x13e42db8ac3126e 0x1f0c29c807d0f56)))) (q (q (q (w 0x243de85030f76 0x1eea004c0030f62 0xc3e1850310c6 0x16ec4a741c18012) (w 0x24b46a685f90f66 0x2c3c2ab839f03d6 0x1c042588cd1190e 0x192c5b381af0a86)) (q (w 0x1ef42b786e70d62 0x1eac004840d0382 0x1ebc3d387b700fa 0x1f1400184f90f86) (w 0x170c0d087ba8007 0xca40a187a91466 0x29f403e87ab005e 0x1f0c00d80350f5a))) (q (q (w 0x263a001c7bf0006 0x1f40174009884e 0x70600d87ad0286 0x1940ce867b0281) (w 0x25d425c87308283 0x2bec03e802f0d06 0x6c3d687c30006 0x7060e0803507ce)) (q (w 0x321c6228bd51a99 0xb1c2068b67167e 0x17342a187410e1e 0x285a109cd470e5e) (w 0x351c36b84770b0a 0x1f1457d849c86e7 0x1f0c00187c10382 0x7064ef83e28007)))))) (q (q (q (q (q (w 0x19bc2b488231a9d 0x131427f439b839e 0x17c40b886491046 0x34e41cd82390476) (w 0x1b0c473439b839e 0x13b60088c72893f 0x5c22b1c0651495 0x14ec29e869b0b7a)) (q (w 0x7760ee8a568a77 0x164e01789af13e5 0x20a2decc810ea5 0x20622e1c07d19be) (w 0x1f44008815155a 0x50c01a85c30f0e 0x2e5a324c07d0b26 0x138457580d10082))) (q (q (w 0x1b5c36489d71026 0x57c546840f08da 0x124c0ae8cd1006a 0x58c04185930286) (w 0x221a33dc5c300fa 0x206413288170a06 0x1924408867b102a 0x2a34207846d02c6)) (q (w 0x124c668803502be 0x1f9c402880d0286 0x164c0ae85c30f52 0x204a132c08300fa) (w 0x18d42b685751a5e 0x37456c83c50062 0x205c4088a2b149a 0x1d64277836106b6)))) (q (q (q (w 0x1e1c3d482651502 0x170c400880d0fce 0x11b436b86dd1352 0x57c6688a8d081e) (w 0x124c2c9814302ba 0x1f401a83e70106 0x29d40ee89d284cb 0x177453b856d032a)) (q (w 0x2a042d7829106b2 0x26a44db85890b5a 0xe0c36b86d9084e 0x6c0a980b309e2) (w 0x6c3c541dd8a06 0xd41f38ae28aeb 0x7742ba45898a06 0x6c2498589103a))) (q (q (w 0x77625b826500fa 0x15d60a980b30705 0x207442484330f16 0x170e25b807d0036) (w 0x3404193813305fd 0x170c01781e116a6 0xf9c041849303ba 0x4ce132807d006a)) (q (w 0x1d443018041150d 0x28044f78b1d1456 0x1dd43cc80b30aea 0xbc0f0814302be) (w 0x4cc41588431132 0x20c01a801b0926 0x4ce25b826500fa 0x1e2a0eec55f04c9))))) (q (q (q (q (w 0x1f440e81431302 0x2ff41668424864f 0xc9c00d884b103a 0x212c42385b1081a) (w 0x2124080807d006a 0x1b82212c4b70036 0x77442184250a06 0x99400d813302c6)) (q (w 0x4cc0ee87ea8267 0x13bc3e041338036 0x1eec3d587810b12 0xbc0a1815d0972) (w 0xd41f380830926 0x1a44523442580fa 0x10cc152829f0272 0x1ce41e38908853f))) (q (q (w 0xa7c2e8893d0e5e 0x58c25b884b0b62 0x6c03e881d0fd6 0x34c214fc01b1092) (w 0x1094421829f0a06 0x9942a7801b02c6 0x323a14fc133096e 0x7743d6815d19e6)) (q (w 0x20c00d8133053e 0x2da2099c26500fa 0x1f467981dd817e 0xa7e13280830926) (w 0x103c00d8ad50f15 0xd8400d881d096e 0xd4099829f02c6 0x7dc09f429f80fa)))) (q (q (q (w 0xa7c3b3824d02be 0x1f4041801b19e6 0x2c74283429f84ca 0x7845438627034e) (w 0xa7c6808065034f 0x20c24981330a3a 0x4ce132803507ce 0xa7e01a84b71839)) (q (w 0xa9600d8133108a 0x7b419f8929064d 0x2c3c2ac826d060a 0x12dc32e840d1086) (w 0xea415285390a8a 0x21142b7884b006a 0x8d2136c01b0266 0x1040e1833d170a))) (q (q (w 0x9343b387050136 0x20c2b7826d046e 0x6c099884504ca 0x137a04dc01b108e) (w 0xa6c27c84b70cba 0xa2c38b8849108a 0xd442381e705b6 0x20743c580b30586)) (q (w 0x212c04183a702c6 0x1f413281330036 0x2844cc409b8136 0x3340678045015a) (w 0x143c00c854700ee 0x6bc186890080ef 0x178c010809701d6 0x264451385590b22)))))))) (q (q (q (q (q (q (w 0x26dc57584e107f2 0x275c3648a0b1406 0x6c36b86dd0db2 0x4cc132820f023e) (w 0x28f4249815d19a2 0x26c01783e702be 0xea4287808300fa 0x108c050c56f006a)) (q (w 0x11b4050829e81d7 0x33440a181330f36 0x57c51e849302ba 0x26c017803507ce) (w 0xd2050c08300fa 0x574668814301d6 0x20c03e809b005e 0x3742f440eb8926))) (q (q (w 0x25e52688ef012e 0x1a6c2a184390b7d 0x9b6395850f08aa 0x9b41ef80db0bd1) (w 0x17e404b83a10756 0xc3c18681af0be2 0x50c55787030bba 0x143c01a83e7147a)) (q (w 0x1b644db88590fee 0x57c3bb87bd018e 0x574668813301d6 0x20c03e809b005e) (w 0xe242a440978926 0x304067853b0b76 0x17c420082c5013e 0x17a42fa85f70dee)))) (q (q (q (w 0x2e92060c50f0bda 0xc34064842f0712 0x41c04e80ad07c6 0x20b4050814301b6) (w 0x187430b88590fee 0x31c36b86c90dc6 0x3ac0af87770f7a 0xbc0ae8cd10266)) (q (w 0x124c041807d0136 0x374526409d812e 0x302064c0350756 0x21643fb882d013a) (w 0x25c2bc857b0c2e 0x124c66880c70dc6 0x1ef406480a10eee 0x28f4099815d01d6))) (q (q (w 0x20c01a83e702be 0x1f404d802f0286 0x2741648076813b 0x185c04b85790b0e) (w 0x1ddc06386e30c1a 0x20b43fb88590f7a 0x33440a1813301d6 0x57c51e849302ba)) (q (w 0x26c017803507ce 0x1de050808300fa 0x17c4200809f00e5 0x1ce4e480ad0bd2) (w 0x187403982cd117d 0x15ec2bc82410c2e 0x266c064873f0dc6 0x22743de8777018e))))) (q (q (q (q (w 0xa7c41687f710b2 0xf9c51e80a100ee 0x57c0a18133006a 0x26c017815d19a2) (w 0x1ce249808300fa 0x17c453482c5057d 0x2284200835d0aee 0x10406880db0bd2)) (q (w 0x32445d8aeb09c2 0x5746688133006a 0x185c03984930106 0x1b5c36489d70dc6) (w 0x26c01781431346 0x37c3bb407780fa 0xbc0af8133006a 0x25e041807d0136))) (q (q (w 0x103c0398077105d 0x1de03e8035012e 0x59c0b586d50fed 0xd041f88858813b) (w 0x282c04e8077013f 0x103c23686d713ae 0x50c0998035012e 0x26c017815d19a2)) (q (w 0x1de249808300fa 0x1ebc3ae82170f79 0xb24066409d8f4e 0x36c000832f14d2) (w 0x2bac270804101a2 0x22ec0b6811f006a 0x2740648019041e 0x1b8c30b801b02be)))) (q (q (q (w 0x11b436b86c913ae 0x5746688035081e 0xbc0a184930106 0x1b5c4eb809f00fa) (w 0x25c03b840f08da 0x99401a801b013a 0x33440af81430266 0x1f404d802f02ba)) (q (w 0x1e7403984930106 0x1de389801980e6 0x25e0b3816b0aad 0x341c3898415190d) (w 0x2764c48da28137 0x1943f089251219 0x20c40d082350082 0x107c17f80d100fa))) (q (q (w 0x154428381e116a6 0x27c65e844a813f 0x1f44188329102e 0x232c04180731126) (w 0x6c424803507ce 0x224c00c88ca80e7 0x1f44188a2901ee 0x230c00d884900e6)) (q (w 0x10644fe88ca80e7 0x1d2c0af87c10ef6 0x2f446180730dde 0x18844c185e4813f) (w 0x230c039877b1196 0x1840af813c8143 0x2f404f88930142 0x2b60af8bd2813f)))))) (q (q (q (q (q (w 0x232c0ae89fd0f81 0x2f646b1833f0286 0x230c039809f015a 0x2840a1833e813f) (w 0x13443cf40a19ac6 0x57c15d88831192 0x27c07b88930142 0x1cc5f282750516)) (q (w 0x27e12a807d1062 0x2322050c15f0275 0x1cc26740c1859a 0x20c43cf80c1015e) (w 0x27c3f0825500fa 0x1cc0578498813f 0x3063cf807d1062 0x22c0b881c70bd1))) (q (q (w 0x32c34989bd0442 0x104c2c582810a8a 0x194c30b8459082a 0x1c4c2678947010e) (w 0x232416684f51a0e 0x1cc452885d0ff6 0x205c3cf807d1062 0x31e0398d068117)) (q (w 0x832045c08b1185 0x4ec07b80f114da 0x1c4a064c0730576 0x3240af877b0832) (w 0x22c05480b31106 0x20c403980c10fc2 0x2f4461879f00fa 0x30626388ca8117)))) (q (q (q (w 0x3043e080f10bd5 0x22c02080bd018e 0xc6447586ce8183 0x13d431489a10f82) (w 0x20c4057809f00e6 0x3043f080bd00fa 0x1b3a063c8930f3e 0x1b92064c07301a2)) (q (w 0x229c06380c90e86 0x20c40578041013e 0x14c05e887100fa 0x205c04580c10fc2) (w 0x43c158408b8f3e 0x27e05982cd1502 0xca060c40d1185 0x88433b81f9003e))) (q (q (w 0x181c2c585f9038a 0x1c4c04d808712d6 0x16ec2ea85d907aa 0x299c16684c70986) (w 0x260c476879f1a0e 0x18842db8a03132e 0x230c46488cb0eaa 0x20c40458849017a)) (q (w 0x229442e87fb00fa 0x1a6a019c81700e6 0x341c38984b30816 0x22e31089831206) (w 0x31e29b87470a65 0x28ea064c01314e5 0x36e25880cf97ee 0x38c36780930921))))) (q (q (q (q (w 0x11ea049c6210da2 0x2c49f40dd86c2 0xb3415840df8022 0x41e20689fc81d7) (w 0x43e019833114a5 0x2f605e80730e25 0x30605e80c110e1 0xdd4441809f0f3d)) (q (w 0x14a446189f1116a 0x8cc201818106b2 0x26944c2803300c6 0x101c03985b71586) (w 0x232403e8831021e 0x1dea019c0c1017a 0xce05e80330662 0x1ce0dd81b30a65))) (q (q (w 0x168a04fc14b11ed 0x17a4347825d0862 0x15fc38587070e12 0x8c0f981af0b0e) (w 0x33dc11287730702 0x192c48f84f50ca6 0x270c1e585e70e3e 0x643c940bd89f6)) (q (w 0x111c4a840c18f46 0x2632099c033021f 0x27741f8414b8b62 0x21f424a898e82db) (w 0x6ce2d8826113ca 0x6ee25984b51379 0x1e720e3c1cf09ed 0xb9c26241f39476)))) (q (w 0x2a402982b3121a 0xd64539848b0f1e 0x140c3cc81890a4a 0x1e2435f8c9b09f2) (w 0x13d433584470f16 0x7e603e864b123e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979736741134346),(1,1277980),(3,1908873),(4,950323300767612978),(12,8389353535),(13,516155),(21,10603716638),(22,12215115830),(23,102816552321087),(25,1982578),(26,639039),(27,8966113033551817031834),(29,927827294809473056),(30,1040450275608486038),(31,97317450596494),(33,95662746484766),(40,3800385095994014294027),(55,11677450286),(57,127006882013353),(59,68725584298016),(60,66498631664601462463430801),(61,12323479003411378044942),(62,183),(65,1294399),(67,66527433310264),(68,708186329566259025597912260627),(69,123314123359377918960058400),(70,15089733922307694649371),(73,3357640721874572009491),(74,34456821090472030252523530),(75,199018853261347),(76,1504313883555913742),(77,123315045795672341111881760),(78,20771641885501191638727455731442122786),(79,86441110967249853105750033),(80,87421510402193),(82,235851083202582),(86,10671571089),(88,13208765039629923311714),(94,11327920130544305618217787722030965290764719144994),(96,14630248472),(97,102258473967647),(99,12618613369197768138774),(100,1058466322848080014),(103,100953423491586956664102926),(105,8296213649545309759541139105619982),(106,990912328102273181),(109,100953386305342292135370766),(110,1540287703248658454),(111,129205167054999),(117,93696215411453014768295958),(118,222849156487367541195838472202),(119,222849156487367542295350099978),(125,96768768688297),(126,12214329375),(129,127006881923177),(131,4612194968620151078941),(133,4464580474837332598801),(134,414381199000584218),(135,777500098112323837168122822715),(136,8634058098081557733406),(137,10604183585),(138,819705164121686048),(140,1349348908758004822155200623788803111046733858),(141,12322934004626561294350),(148,10551816850933027127318),(149,10551816850933027127310),(150,10551816850933027094542),(151,10551816850382935736334),(152,102264245534753),(153,777500097263769103972054827067),(154,13577839586020957044783),(155,1053956124741918895),(156,1540294300586926102),(160,842273747377578134),(162,86871888494625),(163,86446239594516636052193327),(165,37783396492999086156791868),(168,1892581),(170,10470162465),(177,1753174),(182,3948013103325702045758),(183,20289922478887239231637468218397757716482849823606105885130776),(184,14905419600110310195234),(194,12322934006825852985414),(195,13208413748962376736809),(197,599233709660722367635246170160),(198,1324114368627277863),(199,508963935651889169),(200,113260301525022),(203,8080583716077746520086),(204,911193387461893028814661664816),(207,133054732345422),(209,508963937866612768),(211,8671005667914660831374),(217,309521584070549409865490980919),(219,127008761372879),(220,8375664084311025746090),(221,14315123812294747291714),(224,1544785255830536218),(227,20771357899574858552920570202153041951),(228,264949393987766175309473579026),(232,6862832853051513225232),(234,19949416053143706691321866),(235,10994736874783114616842),(236,14905446625006609326090),(238,981902928750305422),(243,1053944579802652841),(244,13208337187767570735142),(249,1504245711217295374),(251,11812593815),(252,4929207431702441603304645778989080),(255,981886981669904411),(256,120409074057373),(257,8412710711340798935190),(258,129207784317098),(259,14351864159359312584731),(260,1058470169796796570),(261,1941645),(262,8043708243432173977632),(265,170161290386944797282797612118718766571554),(268,34088149114895),(269,309521584070553912365539541018),(275,284756435391235138336973930506),(277,71032804604059206840533146),(295,101166680875153),(297,111229809129357253850562576),(301,127008761389254),(307,11289920813158069854226),(308,15503843503),(309,13651540942794041221170),(312,117659959279639),(315,13909362977973501091862),(319,113810125013137),(324,118211728785558),(326,102816485294234),(329,8929070911222122463402),(331,16443408573),(337,544999332760715296),(341,32989308665882),(346,842274297200484497),(347,8486430102296889712670),(348,188022327492678),(349,118208238706833),(350,8966171583096624423118),(352,93694961032858202682998803),(360,113810125045910),(363,118211392823450),(364,1058470171273437386),(367,104580717454789896468922394),(368,13577348635934461386769),(372,1414163272303001642),(373,1414163272303001626),(374,1414163272302936090),(375,986403780672577695),(376,5821316506247402456388216608251918),(377,103916399476766),(378,120410617364555),(379,12215107647),(395,114856586921469712085499964),(400,23622975520),(401,129207784276138),(402,1089997561781534776),(406,4169319970869591924758),(409,68173412163607),(410,4612194984015730008106),(411,12685107263),(412,12765561280206010277919),(413,711647914283884559),(420,13651680614313188261938),(422,14832845001),(423,100066162245695),(431,133055538471123),(433,1468220762757857351),(434,113254932422687),(435,252565762575990229080561827850),(436,128652524994593),(438,936862535504175246),(439,1094503917571203273),(440,968376735967207581),(441,37783396492999086022819902),(446,113811266068646),(449,3394592767814343589910),(451,16617236411973846406574652797659201545),(453,6715425585332479049791),(454,1094495120404390089),(455,8412710712440176369806),(456,128107534688406),(457,1058466323519627465),(459,8634112156672665083962),(460,119857371365409),(461,2219279537822230558385116416974771931246406522015295201298),(462,103916399558776),(466,986391685037899933),(470,103371201177208933120139334),(472,12175256457150223441930),(473,12175328513094859710474),(474,12175328519691929477130),(475,69823878784447326914224270),(476,113260167397438),(487,1855545174051389472),(488,126034501605920164077453324),(489,129206643695786),(491,129207784546474),(492,98967590600824),(493,128649974259741),(494,8043600158136333500446),(496,1558296054712582170),(497,1558296054712647706),(498,1819518574713471015),(505,1504246261309063182),(506,508950193300045838),(507,1504245711217672206),(509,127007485730897),(510,50582904094752),(523,26296719400029275050680334),(525,1089991520709853338),(528,120409073991837),(529,1585329197416046624),(532,103371644061172647355605014),(533,2842686),(541,12470404365078758055954),(542,1657393389933232205),(543,100059182276639),(549,8929278094399113904282),(550,544997684231520312),(551,34714767716475112885402438281566097306805923577890),(555,126039482375444899532595231),(557,1932087675817869326),(558,133605831155925),(561,1094498968896454834),(564,571996609764109536384212213782),(565,1053929182612791326),(566,193520221159456),(567,111229809129357254522101808),(568,85771571306524),(569,1094443435035156509),(571,23623073872),(572,188022327492630),(573,188022327394326),(574,391858252256100374),(575,8412692696942356586638),(578,1058448728514674833),(582,9664692257),(583,2515318406800869481699316215562272),(584,1558295504352788506),(588,279240771163570190),(589,193521630052369),(590,563016481592819768),(591,8966113030801896980662),(593,13577348635934797389872),(594,1058470171944501402),(598,986403780672307293),(605,127005405601937),(606,1612345298024603689),(608,15052993575241854238749),(610,463901001343385614),(612,2515266406971510306941989988876316),(614,1026942225773822109),(615,279253966913945622),(617,102816283861146),(619,119860592590929),(620,12987435655186334015520),(621,7627097241232026476389969622016071),(622,27808245609429035710103574),(625,10551947470165694996494),(626,86441406191725022686732313),(627,67962582269071984779177599206112215050),(628,355810211233259542),(630,1026938926433362062),(632,23623073824),(633,66528238616632),(634,3539006),(635,20771215838525594552040946039781605407),(638,194620672491619),(639,194621209362531),(640,194621209395299),(642,15705358563),(643,16242229475),(644,16242262243),(664,8523422707028097401039),(672,10551929453568162258958),(677,16443408569),(678,15638003880),(680,129207784399023),(681,1040450824827379878),(686,10551929453568162258970),(689,1053944579131490463),(692,11142297321521979711530),(698,27808503953935104232103961),(702,117659958239255),(704,16926990787607296603275286),(705,8670987648019868516524),(713,100067236380735),(714,13872933394676588429367),(716,315286610679832590),(717,60154584807748857885839356254906302490),(723,13356465085309967097903),(730,4612208498113751253054),(731,3440702),(734,102266796621887),(736,1094503917571113162),(738,16443654356),(739,16443654324),(740,16443408564),(749,819723859510845494),(752,1711436585662898236),(754,12987070839973459787793),(755,3407934),(756,1751936541212688394),(758,1769950939722170378),(759,1787965338231652362),(760,14315123789751604543522),(761,2312442300355490579888528234397714),(762,1823994135250616330),(763,1842008533760098314),(764,15089887040847405711394),(765,3984978655114472964138),(766,127008760971415),(767,3514655),(768,3547451),(770,14499591230488700059682),(776,1094503917571219669),(778,3514649),(780,10552501410720838311962),(781,1099011914909573335),(782,3547421),(783,247607957310063223078939590666),(784,3506238),(786,1414234198319259698),(787,125356406612143),(788,3547423),(790,247606446115881701997610811420),(791,14794739135668052885538),(792,837736055037173815),(793,30226318708691662164000839),(795,16309330098),(796,108861315989585),(799,3350823),(800,73450656103665879947215002),(803,111225787617547597250011184),(805,3473470),(806,8634112154473641828406),(807,15503999119),(808,2914833287466285522969),(809,3547439),(812,1058459725644046478),(813,3948013103325701980174),(816,118211594543306),(817,1035907085977919535),(818,517946396431958042),(819,129205167055009),(821,3547447),(822,963836848563445846),(823,11142315338119512449038),(825,3350841),(826,103375628089504463476916294),(827,32989308600346),(828,127558852731055),(830,1558295504352665629),(831,1062978719844098255),(836,13356496664934795034666),(837,3219811),(838,16443482301),(841,14942313105852063088706),(842,94905289007684416478355482),(843,1585386929427447840),(844,47833453879327),(845,15052993570294320398402),(846,111225787617547597250273360),(848,127008761233583),(849,193138595101796551330933891082),(850,70730683825120790760251596),(853,4243233078742872473638),(854,4169319985714005540895),(855,981863891188031569),(856,4612194984016132833342),(857,3481935),(858,3514703),(859,3187027),(862,32342566113845914806902846),(863,133605361377423),(864,2515308503280075497729613917339700),(866,3514711),(868,3383643),(869,927784407883046935),(870,409871550515511325),(871,279240771163602966),(872,3514715),(873,222108463186019),(874,13355924648408021327914),(879,7711018263581756178454),(882,1053945129088696474),(883,4612194984014522073136),(886,1040450275608510671),(887,120409073909919),(888,86441110967250403264249873),(889,11437526291494759424041),(890,511845831598309714870363812961930837426223),(892,1504253408134668358),(893,1053944579131293735),(894,3416427),(895,3383355),(896,3481963),(902,14630715485),(904,193521630044177),(905,5369217056),(906,100067236364351),(908,93698170950976262201860146),(910,6288294709540321106910483858055195),(912,118209245339802),(913,117570471175457090184601610),(914,247607957310063223079140941863),(915,13651113095330943262770),(916,522480785270915134),(918,86871888756769),(920,544999331955408928),(921,134704604553426),(922,133605831188693),(923,36574175471421785496813590),(925,133605830852786),(926,195616893917576365164294520846),(929,8670996655768945770638),(930,544999334170386494),(932,10551785325185745502233),(933,12550660253),(934,13577348635934461657136),(935,563013732344234046),(938,3473467),(939,481918149437308975),(940,1540278906819895321),(941,79168662855696),(949,247616118444883924500303011850),(950,4243233078743140909098),(953,279249568330498086),(968,262474119626695491017844785186),(996,463901001410535438),(1015,409869901449396250),(1025,50031738748957),(1027,113811266068649),(1041,122406174417886809864421391),(1053,16926990841650492131713038),(1065,106696632786993186939289663),(1073,4612231016111619563582),(1083,12322888959833724805134),(1084,1666464917665529957),(1085,11585037196439035723823),(1086,517946946456313882),(1087,1504245711217238030),(1111,193522435358749),(1118,68723637747741),(1127,563013731270230048),(1128,1504246261309063238),(1129,1504264403250921542),(1130,62127709077536),(1131,196819561537571),(1132,125359158403281),(1133,4464621029225822404656),(1134,1058466322848489614),(1135,11142342353119804121105),(1136,409860003831472150),(1137,3383583),(1138,927828394320977935),(1140,111833681743350910123655184),(1142,3449209),(1144,193519348686880),(1145,1094503917638443206),(1148,279240771163602958),(1149,1693419988130340967),(1150,8486484160886587252763),(1151,2892063),(1154,19260899360),(1155,1026938926769234065),(1157,6174670910),(1158,247715023680618510),(1159,1558314196654440474),(1160,14020088509751536082989),(1161,1000289707586574404256400736290),(1162,4612194984015327379516),(1163,1058448728514699406),(1164,12214255646),(1165,126453501706321),(1166,86871082934302),(1167,3481959),(1168,15638077608),(1169,481917599077490714),(1171,1058466873409683663),(1172,37783396502000237560561704),(1173,1040456873416392902),(1174,1094495670428688586),(1175,114363102445719),(1176,8523422700980246069390),(1177,134698295083064),(1178,113647513257681019443019806),(1179,13208413754460270772294),(1180,981871584346374174),(1181,1026937277300465809),(1183,1058448728514674830),(1184,981884780364947479),(1185,1053962173465280654),(1186,86446239720618523787264014),(1187,544999330747441177),(1188,119857237327965),(1189,16624574905800796888285198),(1190,4243165518152533000218),(1193,932355637073027214),(1194,120407194837134),(1195,12765664862997775466522),(1196,11437499272096421175318),(1197,27506087995559712257204238),(1198,129205167063215),(1199,11437373169657520209951),(1200,127558852591791),(1201,32039412254177977467813898),(1202,114363101986953),(1203,4746593922076138442537729568006170),(1204,14020088512500382261301),(1206,86440483710397902728937489),(1207,13577312602188029493265),(1208,8966144560948835467414),(1211,102266998014131),(1212,12765664863547799822362),(1213,1292566082363932698),(1214,3039294),(1215,932341340871843994),(1217,3514721),(1218,3449143),(1219,102266796490815),(1221,2809918),(1223,522480784197009458),(1224,199018785882147),(1225,33853022344527157685223464),(1226,1040449725382910154),(1227,3481903),(1229,508966138500735008),(1230,13872879351481059885111),(1231,86441110967258649601458198),(1233,193522435842080),(1234,3449175),(1235,8043708259925788049435),(1236,3383639),(1237,109412145684622),(1238,2547999),(1240,102815746990234),(1241,12550791341),(1242,2892119),(1243,3416445),(1244,963869287847886934),(1245,932341891634380959),(1246,14315123807345938333762),(1247,98967590600828),(1248,986391133402873998),(1249,481939041164967978),(1250,1585329197415661585),(1251,932341340804694166),(1253,129204428857517),(1254,1035891143395270680),(1255,193521630437408),(1256,103366643630131),(1258,1558295503815794717),(1259,3383631),(1260,22482124832),(1261,127007485976746),(1262,2744382),(1264,968388282987126926),(1265,8633923006042299809964),(1266,4612231017210392854588),(1267,391857152744226838),(1268,13960339607),(1269,127005338452137),(1270,8486484121853924925523),(1272,13208413754460270542886),(1273,100066296062006),(1274,96218408820878),(1275,120406858768467),(1276,4243161012353412366358),(1277,1026938926433427615),(1278,562993938047434781),(1279,4243215057748434214974),(1280,391856603189739542),(1281,3481969),(1282,113811198918822),(1283,14295900304),(1284,1540278906819895327),(1285,3383659),(1286,47833453936662),(1287,1053962173465026702),(1288,127007553347726),(1289,463918595677077526),(1290,12416630957),(1291,4612231017211466842174),(1292,3449203),(1293,981886980864598043),(1294,279253416822489110),(1295,3383667),(1296,1053962723422486682),(1297,8486484158686758821927),(1298,13651153631026661310514),(1299,199027308986435),(1300,10603716663),(1302,113812742193233),(1303,102816753819802),(1304,12322933991431549083679),(1306,13023680556810107043862),(1307,3652689537967054798858),(1308,86869271273502),(1309,1504264403250921486),(1310,13825605713),(1311,711647909250457630),(1312,91277847263391892178780174),(1313,111227005084638763425333278),(1315,13651153631026661179442),(1317,1053944579131490446),(1319,986400482137440410),(1320,468430992672538662),(1322,126450682568735),(1324,102816149790893),(1325,990912328639144095),(1326,126454441230369),(1327,711635265403674654),(1328,66196326350660617758793871),(1329,13577857593823336398878),(1330,810742502202261534),(1331,1693419988129865753),(1333,13208332681418425950255),(1334,113810192195734),(1335,1711436585663037469),(1336,8080367506460315484182),(1337,1058466322848465038),(1338,1062978719843836079),(1340,3357586677029776121870),(1341,1693419988130332727),(1343,1693419987928932408),(1344,1540278906014588953),(1345,1094503917638443174),(1346,96216797241383),(1348,927808048926761015),(1349,113257751232544),(1350,819750799357239312),(1351,16242221173),(1352,842269349196808334),(1353,1094498968359354550),(1354,13651108582383788974135),(1355,104576695600647841765384221),(1356,2951758292564691861518),(1357,8634058125027579388063),(1358,103915594293390),(1359,96218677321870),(1360,119860592615502),(1361,360331405865566240),(1362,927828392173494287),(1363,68725584150560),(1364,102260017848378),(1365,102265050841121),(1366,36574175471417386913234969),(1368,927808051544481870),(1369,1058466323049865370),(1370,539776013083264559715235135513),(1371,14020088508102268911676),(1372,127005405601934),(1373,544759510679549847462653173908),(1374,1540287703248683087),(1375,1094495120404332698),(1376,13577366650333239574576),(1377,3449191),(1378,1040449725315760270),(1379,13577857593820316500016),(1380,14430126247),(1381,12618608874393025790031),(1382,1035941171509780551),(1383,8486322015906839584791),(1384,120410617782426),(1385,118211594543254),(1386,3394592766715301912601),(1387,103371644007166290231484498),(1388,247615514129579597174357114890),(1389,13577839566227331530800),(1390,102815948423322),(1391,123323420671525001649209376),(1392,32039412254177977467813903),(1393,8670987648019868377263),(1394,6899870500373311791134),(1395,7896026205548200976414),(1396,3023201),(1397,12322906976431257542670),(1398,481918149437284378),(1399,1094498968963555482),(1400,1058466322915647686),(1401,8043618185727237677083),(1402,86441406115155582617075737),(1404,465521976333532556917394300990),(1406,8634058125026035843231),(1407,91277847448039477437923375),(1408,562999986703908926),(1409,109413152407694),(1410,2951758292564691861526),(1411,96768768680081),(1412,8634067138824709456076),(1413,414381199000338458),(1414,986391685037965471),(1415,13356005721448725102666),(1416,10604380193),(1417,990912328639144093),(1418,1040418382992457758),(1419,8670996655769617293516),(1420,8966176086145354850458),(1421,133603213615258),(1422,133603213615274),(1423,68725584298046),(1424,1040449725517127830),(1425,120407261962397),(1426,120960976576539),(1427,133605831139538),(1428,936862535235395729),(1429,104576326557677776622018591),(1430,1657386792527913033),(1431,127007553347729),(1432,986376289995956366),(1435,127008023134358),(1436,133604757151925),(1437,124806650757288),(1438,111061144649821),(1439,563012081533182014),(1440,15503999127),(1441,15638143144),(1447,7600878300365559554063),(1454,15571149026),(1455,133605831114962),(1456,13960339658),(1458,1058470171944542412),(1459,62128581632062),(1461,1044962122311000233),(1464,788217906391629969),(1469,14497276114),(1474,91819959640206),(1475,8966176092744169717970),(1481,15369650290),(1482,127008761307311),(1484,101166882226237),(1488,10738720922),(1491,13577366650333239771215),(1492,120960976511003),(1493,119856431865872),(1496,1765467134794203207),(1499,1777869),(1501,114852565094406983399596124),(1502,8929206035155875692742),(1505,119857371389982),(1506,1094504467595583690),(1508,1044962121573015718),(1511,990912328102043805),(1512,127007486197935),(1517,127008761258150),(1520,118211594469399),(1521,127008090284182),(1523,1089973926376063130),(1524,133605361385687),(1526,127008761045158),(1527,262473514573395310948597170186),(1529,896335087443214807461178212459),(1534,100066296061976),(1535,1914089222441812010),(1536,98967590600728),(1538,118761685827743),(1540,2535600817311215543840439949131810),(1541,133049028092016),(1544,13872496542763753201720),(1553,127007553347743),(1556,9003105606939157643476),(1559,109415461452999943349174379),(1560,8929282601847367581903),(1562,1693419987928424473),(1563,932333094467485841),(1566,981870488190181403),(1567,1058470170803519662),(1569,118761685909711),(1570,2535600816102142132265419658395682),(1572,8486430115490425069607),(1573,8966176092744169619654),(1576,8412701696994047139994),(1579,129207314809039),(1580,25233924197),(1581,1026942225639629000),(1584,1058448728716075162),(1586,16617195862012035674647215643683856399),(1587,837701420219359255),(1590,8043744286519219970071),(1593,1026938926433222798),(1594,96218408689806),(1595,8486484121854260568154),(1596,11812593834),(1597,70730204169238078947467406),(1598,14020088505352482938909),(1599,846776797316358304),(1603,15053106169082238533698),(1604,118211460325521),(1605,127008761233447),(1607,118208238706830),(1612,1094498968963571890),(1613,8966135553749580988598),(1614,3367548648892281095422663763606074239930875922),(1615,837769590141607959),(1619,6936795525814831874208),(1620,1612398074918617126),(1622,6863008549519725232191),(1625,11437499272096421175334),(1626,125908511481958),(1627,1044962121573064870),(1629,13060772240176380764199),(1631,224308023312483),(1633,968370137890807953),(1634,309521584070553923360387235865),(1635,10604478497),(1636,118209245347999),(1637,100067235987519),(1638,986391685037899935),(1640,14631010397),(1641,1058472916629209118),(1643,1089950282781990928),(1647,100066228953135),(1650,128104850071694),(1651,13208332681419566997542),(1654,113261912137782),(1655,6715317436811363737627),(1658,1035883993079472151),(1659,13208386729564038815782),(1660,113259362353233),(1662,8633913996085943459883),(1663,6973711525362110013470),(1666,1035941172315086919),(1667,6174523424),(1668,127008760987814),(1669,711654509138894875),(1671,111611974221965),(1672,126452159619177),(1673,8485749997727039873047),(1674,1035926881885814886),(1675,128649974456375),(1677,1053955570891857998),(1680,103365905481785),(1682,111829881506892948957519927),(1684,128657491050589),(1688,15503999151),(1692,109412398870107956040917039),(1698,14942425704639981224002),(1699,3383358),(1700,7018496128474099116123375454617626),(1702,123617129618052973334986786),(1706,108203104088588605979025455),(1709,7600896314764337471503),(1717,8043600139993183862816),(1718,810745250980306975),(1719,10469253151),(1724,981886981401468955),(1726,10469965917),(1727,113260167405646),(1729,10469900381),(1734,128656685768782),(1737,6241869848),(1738,119856431865889),(1740,10469900321),(1744,8670987648569691291822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546917 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98412b825f0735 0x192c0e386530e02 0x3264019421789ea 0x1994592898e8483) (w 0x28c43c7425d84c2 0x13e461f8da1073e 0x16dc35a8a190b3e 0x329a132c7870c42)) (q (w 0x9b603e81431ada 0x1acc2b380530131 0x32243aa879b0f1e 0x82c3c381e3042e) (w 0x47403c878b049a 0xa5414c8201067e 0x1e343c281790522 0x1f45fe87890f2a))) (q (q (w 0x1cca04cc79d0f46 0x171c2e4820b888e 0x50c15d87830132 0xa5c10585c68133) (w 0x1e6a04cc099063e 0x9343c385b503f2 0x1714148833f0402 0x1a343ce85c90a96)) (q (w 0x16bc04c84b10996 0x1e0c3d1807d17fa 0x1e3a04cc1430576 0x2ff41c68b671912) (w 0x1e3a105c4b100fa 0x2dea148c39316ce 0x1e2c13080098012 0x1e5c26682910066)))) (q (q (q (w 0x2214bc7890962 0xa5c07a82fd04aa 0x16c42da879b0522 0x1e8c5fe820b0066) (w 0x12c403e87a10f3a 0x992004c797099a 0x1a1418882dd04c2 0x1d3c3cd81f50c5e)) (q (w 0x1e543c285b513ca 0x16c403e87890202 0x13ac25f809c83eb 0xcfc11b824d03ea) (w 0x1e1424e82c30596 0x1e743d18bfd0f1a 0xcc03e87890286 0x1e1c0fc8b08813b))) (q (q (w 0x1e41268c890072 0x25dc147833f023a 0x27422385ab1626 0x1f45fe87a10012) (w 0x50c04c82bb0f06 0x2c4c4bb400984f2 0x236435f808480f3 0x111c2d58b7b00f2)) (q (w 0x127401940798f2e 0xcfc16181bd00f2 0x243d0826d04a2 0x1e0c3d1807d17fa) (w 0x2604c81430576 0xc14223849f021d 0x168406889f680f3 0x16c4130887d13ca))))) (q (q (q (q (w 0x180450c80790066 0x1e2c3d084f50b6e 0x26400483050632 0x1e8c03e8bfd0f12) (w 0x2c8c58840098286 0x552004c1430012 0x2466380798576 0xa0c2f840098286)) (q (w 0x187c39182ab055a 0x131411d81eb039a 0x2c843cc8d130f92 0x1e343c2890d0152) (w 0x26627a866b0f2a 0x10141ac89f10f41 0x10456287990312 0x1b441f0839f0132))) (q (q (w 0x4343108ac3084e 0x1f45fe87890b6e 0x243c980e90286 0x1f45fe8b670f1e) (w 0xaec3ce87830286 0x115c01940998286 0x43e074887d013b 0x13cc12185390c8d)) (q (w 0x181454186570f32 0x6940df81b503ce 0x351c38787950f0a 0x300208ec2c30f0e) (w 0x1274019811d1672 0xc1c19f82c3142a 0x109c08783050612 0x1e743d184b7021a)))) (q (q (q (w 0xb740368787049a 0x179c15d878301d2 0x1e243d080090f26 0x43e0a1807d17fa) (w 0x1e4c0878d930131 0x12441040998012 0x124439410f8eca 0xac389411d8efa)) (q (w 0x1f8c0a7877c837b 0x1e74059882e83cf 0x2044194882a83eb 0x82e2d6803283f3) (w 0x32644e184fb0065 0xbe445f85051286 0xd445b81c303c2 0x1a4202839f07ce))) (q (q (w 0x13b4502424386ee 0x90e03488ab0486 0x22ac53989fb01fd 0x233207fc37700d2) (w 0x1c042aa859f0bae 0x21f42db864b1432 0x20cc019826109f6 0x14144a181371936)) (q (w 0xf9c01a88b7117e 0x1a4202839f01a2 0x90c07f884b06ee 0xbec12a8a1c81ff) (w 0x20cc1ce83e7006a 0x4de502818100fa 0x2a72121c069153d 0xa3417f83d900d2)))))) (q (q (q (q (q (w 0x9343be42658486 0x4dc05987a084db 0x3fc0ce88851066 0x994034823513b6) (w 0x196c44a40ff8486 0x3ec1ce4137917e 0xbfc14688ab0c4e 0x676564823481f7)) (q (w 0x1e8431480af013d 0xcac462896f0e36 0x3fc43989610a6e 0x20cc3be895d046e) (w 0x27e3f1807d03c2 0x189a121c5070aa1 0x2574455824304de 0x19402d800f013e))) (q (q (w 0x31e418a8626813f 0x78404f82fb1156 0x28a403e8832813f 0x2ea4378424380ca) (w 0x12c435985ff10fe 0x103c1fe864b0c42 0x21cc3f182430082 0x19402d81e70efa)) (q (w 0x4dc20688c484cb 0x99443982430082 0x23e204fc069013e 0x5944a5413780a6) (w 0x1ca2121c16702d2 0xc6c59d42658b62 0x98410e8a1c8523 0xca14bc3290cca)))) (q (q (q (w 0x9bc0194299888e 0xa6e2d4803284df 0xca14fc5ab0065 0x165c28442a58a06) (w 0xafe2d280328557 0xca13ac59704e9 0x111401942c58886 0xbee55f80328593)) (q (w 0xca186c5970a0d 0x2d7c019431b95de 0xcae5c38032864f 0xca197c5971779) (w 0x1cd4019433191e6 0xe265e2803286bb 0xca1c6cc290065 0x117401943939896))) (q (q (w 0xe7630880328737 0xca1d0c5971861 0x170401943a79936 0xf1e2cb8be68757) (w 0xca1e5c59719ad 0x2fa401943d58e76 0xf7e30d803287b3 0x302a1f8c597151d)) (q (w 0x2a4c01943f98b2e 0x107e4b880328803 0x214a212c4630065 0x165c192442f8b2e) (w 0x10c658c8032864b 0xca1a4c5970691 0x24b401942bd857a 0x110e32080328873))))) (q (q (q (q (w 0x67a222c4730065 0x165c225419f8b2e 0xa4e2cb8292888f 0xd7a225ca830065) (w 0x18dc019435f8b2e 0x62e2cb818a88af 0xca20dc5970835 0xdbc0194037806e)) (q (w 0x117658d803286df 0x21e2231cb1d0065 0x2c9c01944738b2e 0xce35f8032892b) (w 0x22420eec06503b9 0x20943c9888d156a 0x13c436b86c907c6 0x50605f814087c7))) (q (q (w 0x166a24fc3771535 0xd7c56443a98752 0xd7e00a80f7180a 0x334458583e310c9) (w 0xbe41af820b084e 0x5040a180d118f2 0x4fc0d0850506e2 0x2fc39080f7093e)) (q (w 0x2fc09f833d00ca 0x2fc09f89f500ca 0x2fc09f866700ca 0x6441a414180ca) (w 0x64460435f904a 0x10ac2484371911e 0x10ae14c8a2087c7 0x124632584fb17fd)))) (q (q (q (w 0x127e01a886b10da 0x1c042fd8c770aad 0x6440544b98c96 0x210a268c81b00de) (w 0x164226fc8450d56 0x9c2270c7df123a 0x14e467b44ed80fa 0x140e0208a2c89df)) (q (w 0x21144218d551039 0x14262588d068a0f 0x14a642388d51071 0xa7a29dc2611245) (w 0x54c45e45479266 0xb601682f68a93 0x20d22a5c8d5105d 0x1e243d5802d0a92))) (q (q (w 0x159e4c581388abf 0x45c053828f05f9 0xc6422f855f01ea 0x534284855f1626) (w 0x1732053c9f30f12 0x53408a437386e6 0x27cc05388250f12 0x10fc68340a78f96)) (q (w 0x15ec417443f93e6 0x1a6c2fc83090bbe 0x5341678713070a 0x1d0440f87e9104e) (w 0x351c39785cd0362 0x1a4c339816e859f 0x20bc3a285430d36 0x12fc2e681b1059e))))))) (q (q (q (q (q (q (w 0x20d42ed849d0986 0x207c3f48827087e 0x351c3a0872f1066 0x1f2c4f985b71432) (w 0x2462053c0a7103a 0x2414272416f829a 0xb3e12a829e8363 0x13a20b7c16f0f11)) (q (w 0xf4138443f84e2 0xa942a844e58152 0x24414085f28a13 0xab22bcc2ad0562) (w 0x29e43e5457f831a 0x24322c3c81d104a 0x1c43374297852e 0x162e05985668b13))) (q (q (w 0x70621981c10271 0x88a2cbc1490f69 0x1c8c2f881830476 0x7c4110459b824a) (w 0xc4e17282830626 0x169627e83e50b3d 0xc4c1748757038a 0x6242fa86e90d0e)) (q (w 0xacc072812301c2 0x194c1308297099e 0x286427a86010cd6 0x32ec2cf43138b6e) (w 0x1ba414182871966 0x7140e685f50b36 0x484491887d0cca 0x19ac50c8313016a)))) (q (q (q (w 0x98427a85b70ca6 0xa1e206882e8243 0x20d40418a35115d 0x296c3d580d10f96) (w 0x2a40b78b130952 0xc4e1d382990916 0xc9e1ae8299064d 0xa1e41082871545)) (q (w 0xc4c1cf835906ee 0xc4e0b783270872 0x2842193cbb707b1 0xa9458480fd0dbe) (w 0x20ba07ec4a901a2 0x2084400835d865a 0x3f428283bd01be 0x10e4189816f0152))) (q (q (w 0xa6452d87cb0066 0x2d3c39e40fd864e 0x2c2449f80831002 0x122c56983591042) (w 0x296c3e5832701fa 0x34421c839f02de 0xa6456480330952 0x2b4c1ac828681fb)) (q (w 0xe7c14c816f0916 0x1b3c3e542878872 0x3f440e801b017e 0x34414380a902de) (w 0xb3a07ec2990952 0x233c17582878b5e 0x20d40b7881d0616 0x20042428504859f))))) (q (q (q (q (w 0xfd45a7837b021e 0x1f2c410816f06b2 0x20c56484dd17c2 0x34416780f70f96) (w 0x133462d87ab006e 0x103425883130532 0x3f44e786e30c02 0xde0b788211052)) (q (w 0xd2c233810109a9 0x26c201bc0fd006e 0xe7c587882d0ac2 0x1eac07a883505f6) (w 0x282c18984f9006e 0x5bc41089cf0dae 0x6c0b78d06806f 0xdc07e84b1103a))) (q (q (w 0xcc1c74037905e 0xdc07e882911b2 0x3f62be803787b2 0x43e412835f0229) (w 0x106441742cf82de 0x157c05381610eca 0x2c8a053c16f0e26 0x157c053831382ba)) (q (w 0x9d2016c02d059e 0x29e17e8117051e 0x2082147c32906bd 0x1e8a167c16f0a96) (w 0x1272193c793163e 0x159c44b8895059a 0xa844c7434b8166 0x10cc2b385b1093a)))) (q (q (q (w 0x1e243c987a30f42 0xe3e219875886ef 0x4fc15581a10bf9 0x2ae419e813f01be) (w 0xa4c19f433d80ca 0x10cc4c7429380fa 0x135603e83c6890b 0xcf426880f703ca)) (q (w 0x175c4e8859e89bb 0x4241e884fd060a 0x17dc07780310dd6 0x287c1f98045044e) (w 0xe7c21b861d13ae 0x15d437186d70db2 0x131c457840f032e 0x1ea43b180b31402))) (q (q (w 0x1d2c0a1815f0f0e 0x153c03e88010b26 0x206c24980f709ba 0x134440287e7101a) (w 0xcf403780431012 0xc628e811f05ba 0x279c29b835912c1 0x1d9c098840f0216)) (q (w 0x1e2c16680b3006a 0x10e00d881d1096 0x58c021824d0975 0x1162b784908087) (w 0x3be28c85150cfd 0x4260be827308ad 0x14b443483590309 0x145c28a889b196a)))))) (q (q (q (q (q (w 0x1a6c6a686f48217 0x1a4c3438310830b 0x2cb41d180d903e2 0x2c040868a650946) (w 0xe3421381410216 0x2eec2dd85b91726 0x222c25b85b5122a 0x142c1aa851b0a2a)) (q (w 0x1c3c45582dd10aa 0x192c3598d470e82 0x5ec0bb89bf0ade 0x1bbc3ec410b82fa) (w 0x26e42788a090286 0x2eec5c983df084e 0x1f4414851b0a2a 0x5f40bd8177137e))) (q (q (w 0x351c3a086d71156 0x2fca139c5b7134a 0x12c426387b90632 0x15bc2f386fd04e6) (w 0x5f40bd8177137e 0x10f408c82ac84e7 0x6242518b2d04aa 0x34542dc84570a72)) (q (w 0x1bc5ae85b51776 0x9cc445810b096e 0x145c28585150ade 0x1f441488550fe6) (w 0x5f40bd8177137e 0x351c3a0870f1156 0x11da085c4f50cd6 0x160c25b8403080e)))) (q (q (q (w 0x26fc1a985151116 0x1040be817b02ee 0x2cfc26d81848233 0x4640778869081a) (w 0x8e421e89f106b2 0x13142b485390312 0x1bc0a881c31a2a 0x42c44f8a750aca)) (q (w 0x1c3c39786531586 0x351c27a85b70dae 0x1fcc28c850b0a2a 0x26fc03e882910aa) (w 0x22ac0be817b02ee 0xf0452740ef9146 0x222c0ae8a7501ee 0x6401783e7101e))) (q (q (w 0x145401a838b0652 0x1f4414851906a6 0x5f40bd8177137e 0x150c64340ef81de) (w 0x2eec48885cd1a9a 0x142c45583f1093a 0x26fc41488550fe6 0x5dc0be817b195a)) (q (w 0x210437f87410e5e 0x1f407781091146 0x228c3a28cb48217 0x4241f888ab195a) (w 0x5ec0bb807d01de 0x12144dc411982fa 0x14545b2888b0232 0x5f40bd8cad06a6))))) (q (q (q (q (w 0x2104414826102ee 0x4241f8810b113e 0x1272085c07d01de 0x21543f9850b0426) (w 0x5ec65689bf1052 0xfc4455817702fa 0x21a403e80ef0212 0x11e2077c8a30216)) (q (w 0x1f406241099316 0x3141628906818b 0x53c3b7410b81de 0xf9c01a87128233) (w 0x42c0bbcb1102a3 0x3142408c43080e 0xcbc5038c428217 0x31424084830216))) (q (q (w 0x3224203815082f7 0x1f320a8c0c502f6 0x3a443e40c38186 0x5ec58087e482f7) (w 0xc1455d417b873e 0x331c0a182dd02f6 0x3441f1417b8732 0x5ec0618319022e)) (q (w 0xf9c01a8cc70732 0x10141cf814308ca 0x1f40b784610016 0x1204241832f02a2) (w 0x42e21380c50216 0x120c085800b14e5 0x101c0bb410b818a 0x314241800b0806)))) (q (q (q (w 0x45c49d892e822f 0x3bc06284410906 0x2f0c2da87e4822f 0x120c005894282a3) (w 0x2e08580c5022e 0x1d843bb82170efd 0x3163b387690ee2 0x42e3b383390edd)) (q (w 0x179208bc0411285 0x4220bbcac115d2 0x109c05483e7006a 0x2e00580bf02c6) (w 0x5da084c261148d 0x35ac41a41778832 0xa3c1bb834b02de 0x5f6077835682f7))) (q (q (w 0xcaa0c2c0ef1255 0x3bc46c421381de 0xb1607784cc84e7 0x31ca188c0ef0725) (w 0x3bc498432b81de 0x5fe077817e865f 0x11fa19cc0ef0c4d 0x3bc101435381de)) (q (w 0xd56077841e8407 0x8aa1abc0ef18a1 0x3bc221422b81de 0xe2e077893a86ef) (w 0xeda1c6c0ef0a61 0x3bc3a1439381de 0x69e07781a6876f 0x3aa077c0ef162d)))))))) (q (q (q (q (q (q (q (w 0x13e414d40eb8166 0xe1c066429b8aae 0x1f6a066c3cd0196 0x14dc29c84f916d6) (w 0x1f7c2358a630aae 0x351c38787dd0fca 0x70c01585e70dfa 0x257452c8a6518f2)) (q (w 0x7c40a58376870f 0x1e940b88cff01ea 0x15142638bc31a8a 0x1ac43738b670a86) (w 0x1f3c3eb802b0f8e 0x9e40ba87dd0fca 0x6443ef87d1070e 0x1bb4005803c8057))) (q (q (w 0xd141a38a94807b 0xe1e5ed817c82eb 0x15d215cc98b0571 0x21843c687af098e) (w 0x28a40a0815d10a2 0xd0453543d1868a 0xd1c13243df868e 0x96c42f82a5068a)) (q (w 0x215c42c803d06ea 0x2b0c38083df161e 0xd1c1a185b70c96 0x96e430885b0652) (w 0xca41a283410571 0x96e402825b10a2 0xd0c1a089dd11a5 0x96c427885b0652)))) (q (q (q (w 0x25f40ba425b900a 0x9961528da082eb 0xa9401e839b0719 0xd16034832a8573) (w 0x16dc561893710bd 0x215c1cdc3470682 0xf7e1f3803510b6 0xe6a0bac01b02e9)) (q (w 0x20dc42d88570036 0x161449f8a268737 0xfdc46881810082 0x1acc380851f0a4a) (w 0xd042db864b1586 0x215c12d83470686 0xe6c1ef884f10b6 0xa741e8802e87bf))) (q (q (w 0xe6c1ef829d84b6 0x6c14e88368737 0x276a1e8c621053b 0x2c3c43043df83c2) (w 0xf8e42c864b0e02 0x216c1a3834307be 0xf7e12d839b053a 0x5d61ef8175106d)) (q (w 0x5d41efc8d3109d 0x1ad442d83430682 0x2e5412d417587a2 0xf7c1cd8175054a) (w 0x1ad442d83430682 0xd1c1a183e307a2 0x207a0bac29d10b6 0x26520bac17500fa))))) (q (q (q (q (w 0x84a12dc03d04e6 0x39c09542138892 0x2ac2fb4273809e 0xa441bb40ab82ea) (w 0xe0401383668523 0xcb41fa8a99011e 0x5d420680530d5a 0xef416c8c56853b)) (q (w 0x2fc05042d996ca 0xd0e4ec83f28683 0x80a1a3c0f90955 0xa340bf42038942) (w 0xd9e0f089171522 0xf2a17dc3bd05f5 0x251c1a5866d0576 0xe6c03e816e8737))) (q (q (w 0xdca1cdc14302ae 0xe6c3d1879d0b62 0x58a1b9cd470e5e 0x1f40b7858b0576) (w 0x22543d081570efa 0xa221b9c14306e6 0x211a1cdc48708ce 0x1e2c4258843155a)) (q (w 0xf2e00d8035103a 0x1b021e8c97b0251 0xf7e0ba84b50966 0xd641ba869902c5) (w 0xfc60a687e487c7 0xdbe1bd836f0621 0xfd60b180a9065d 0x270c2aa81ef03a9)))) (q (q (q (w 0x179c37e84fb092e 0x7be0ba80e301ce 0xf021a7c07d069d 0x26cc56880310a12) (w 0x2b3421380f705de 0x1dc54087591122 0x22044638a3d0f3a 0xca40a0814302be)) (q (w 0x211c4178ccb005e 0xd41f3834f0036 0xa3e14784d08063 0xbbe3c383290f11) (w 0x20621a7c3291065 0x1ea440d84c7198a 0x50c1778cdf1002 0xd41f38a3d02ba))) (q (q (w 0x1f438a859302be 0xf040a080828783 0xf2e0a183ca883f 0x1cc40a18cc30261) (w 0x212c20685b1059a 0x20744c3884d0f16 0x6c1e0841f108e 0x16f220fc07d006a)) (q (w 0x211c39b88430086 0x1e2c059884b059a 0x1f440e841f02c6 0xf9c22340438036) (w 0x20c02180f7006a 0x1941b34441883e 0x10c04180f70882 0x10bc19043678782)))))) (q (q (q (q (q (w 0x30466880b313f2 0x57451e836706be 0x10c017814302be 0xf9c20f808302c6) (w 0x3192021c07d006a 0x1ec44b877f0ae2 0x2e9c4cd87ff115a 0x334456a407b87ce)) (q (w 0x2c32041c35f0182 0x3dc5108337057e 0x14cc1ac8083057f 0xf9c51e815d0a5e) (w 0x5040b1815f006a 0x1f401780430a12 0x149c5f643678342 0xf0415f86a08783))) (q (q (w 0xf9c28481a106ce 0xc215fc043006a 0x275c4d48a0300f6 0x1b5c36e835b0706) (w 0xdc419080830166 0xafc1af80c119a2 0x10c28483670a6e 0xf9c51e815d0286)) (q (w 0x58c017815f006a 0x2882018c07d0282 0x15d4446842701ee 0x1eec3cc8019098e) (w 0xf9c1b08d051056 0x58c017815d006a 0x66018807d0282 0xd419089b51595)))) (q (q (q (w 0x20c07b8a21084e 0x28f40ae81430032 0xbc0af803507ce 0xc403e814102c6) (w 0x6403281a68033 0x6603e82f70062 0x2002018c34f1031 0xc429c8aad031e)) (q (w 0xbbc665814303f2 0x1c540af8035151a 0x1ee00c807d005e 0xcc44168ac11069) (w 0x68c2cc853706b2 0x10c194804b047a 0x280c03d8a8d1996 0x28f40a183210dba))) (q (q (w 0x1c540af803507ce 0x20e03e802f0032 0x204c19880150895 0x70c18789290aae) (w 0x131c6048ccd0bc6 0x150c147881b066e 0x299c16685d30a6e 0x20c40087a90fce)) (q (w 0x282c4db88ed186a 0xc8436b86d90db6 0x28f403d851d0062 0x332c177815f02ba) (w 0xbc0a180190e2a 0x10c03e803507ce 0xa94698401982ea 0x6402185bd005f))))) (q (q (q (q (w 0x6842b1403180fa 0x644c385bd0062 0x1cdc0b1403180fa 0x1e2c05480bf059a) (w 0x210c40e8847027e 0x19400d884b0062 0x1f400c85bd130e 0x1f400c80310796)) (q (w 0x5ac67387f48033 0x64528401b82ca 0xd600c87128063 0x13d2021c0190c41) (w 0x1c8c0dd407b8032 0x341c2ff840b04e6 0x640ba86210e26 0x17b42058bb08107))) (q (q (w 0x188435a83f307ee 0x4a2060c01902ea 0x63e00c82af135a 0xa8a0d1c3911791) (w 0x12c446282cd029a 0x8f60a687de83f3 0x6450683ed0e25 0xacc2fa83e4851f)) (q (w 0x640ba80bb12be 0xafe2138a088547 0xbbe46283f90ba1 0x643ce8549118d) (w 0x22ea187c7bf05ef 0xc14174432989f6 0x8bc312833e866f 0xfe406385cc869f)))) (q (q (q (w 0x13c2063c881118a 0x3aa1afc9491b32 0x13ca1b3c0190312 0x2a9448643718032) (w 0xe141ef43838fbe 0x174c27889a30502 0x238c47686d70ba2 0x4a4582818f0c46)) (q (w 0x6411142818032 0x88600c82208447 0x89210fc019043d 0x6409442258032) (w 0x4b600c812c8253 0x4ba095c0190255 0x64157412f8032 0xac600c82b0855f))) (q (q (w 0xaca156c0190559 0x6424c42b38032 0x7260ba81c88723 0x341a1e0c01915e9) (w 0x6424e43cb8032 0xfb600c8aa687bf 0x2c121fbc019099d 0x646a3441f8032)) (q (w 0x110600c8b66885f 0x179a221c0190b6d 0x6432544498032 0x11860ba85ee88af) (w 0x17d2000c1750001 0x5d42fb446582ea 0x640ba84e688cf 0x12060ba84c888ff))))))) (q (q (q (q (q (q (w 0x26f2241c1750d25 0x5d434d448582ea 0x125e0ba85e8890f 0x1b3a24cc1750bd9) (w 0x644ff449d8032 0x1be00c806e8943 0x3022259c1751889 0x5d404644b582ea)) (q (w 0x12ee00c8718811b 0x105a0eac17503a9 0x641fe44178032 0x132600c874487fb) (w 0x3272266c1751a89 0x2792267c01902ea 0x5d464344d18032 0x137600c86e689b7))) (q (q (w 0x208a273c17509ed 0x5d439144f382ea 0x13de0ba861e89eb 0x1db2103c175040d) (w 0x5d439245098032 0x145600c87728a17 0x3b2260c1750981 0x6410c40ed82ea)) (q (w 0x145e00c87ee8433 0x123a04ac1750129 0xc92247c1750032 0x6422643258032) (w 0x146600c85b4889b 0x21a28dc01910c5 0x6445e40878032 0xee600c83b88a3f)))) (q (q (q (w 0x236a292c01911a9 0x6423445278032 0x43600c810c88d3 0x242a298c0191299) (w 0x64044454b8032 0x155600c89668113 0x285a069c17501a5 0x64509455f8032)) (q (w 0x159600c89c28ac7 0x27f22b8c0190bf5 0x6435e45758032 0x162e00c8a708b0b) (w 0x1a8a2c9c0191419 0x6401d459982ea 0x62e00c818a8077 0x2a2a106c0190419))) (q (q (w 0x644a345a98032 0xb0600c82c08b57 0x2b7a2d6c0191271 0x6457c45b582ea) (w 0x16f600c896c8b6f 0x22a2dfc019167d 0x2c7a045c1750032 0x6404d45c18032)) (q (w 0x64049409b82ea 0x41e00c81068127 0x85e0ba8019042d 0x2f20d9c0190365) (w 0x4da05ec1750032 0x5d40dd41378032 0x97600c825c8377 0x52a0b6c01902d9))))) (q (q (q (q (w 0x5d40e3414b8032 0x11600c8044838f 0x161a0a8c01902a1 0x642a445878032) (w 0xc9e00c83268a93 0x14a223ec01908f9 0x644cf45298032 0x171600c89148b87)) (q (w 0x12e2248c0190921 0x642a344b98032 0x171e00c8a408a8f 0x15e226fc01909bd) (w 0x642cd45798032 0x642bf459b82ea 0xb3e00c82ce8aff 0x4821a5c0190695))) (q (q (w 0x312090c1750032 0x6407540c58032 0x3360ba80cc81d7 0xa720bac01904e5) (w 0x641b942738032 0xdce00c83d0853b 0x159a08ac0190229 0x640f743d18032)) (q (w 0x7be45788c68033 0x1e743a488e30dae 0x1efc0a2807d105e 0xa020a2c11f01a2) (w 0x22840a688c5059a 0xa063ce807d105e 0x3d4448879d015e 0x34403e882f028a)))) (q (q (q (w 0x260c3a5835e828b 0x5143ef80f70086 0x134c12a83f6828b 0xb340578281187a) (w 0x20bc3ce8891118a 0x284106428180fa 0x1d2c05f82d71b32 0xa060a282810fbe)) (q (w 0xa7c3358255055d 0x7e427885af0dc6 0x1f7c462823d059a 0x2a405f84b10f3a) (w 0xa0414c83550952 0x51603e882f028a 0x7e61b8828707ed 0x6c20eec14103b9))) (q (q (w 0x52440141b1829a 0xa061728220847b 0x1d92143c40709b9 0x1d7a16bc82f138a) (w 0x290a062c779018a 0x1f7c3ee8a3f123a 0x2ec1c8435f829e 0x137648e83fc86e3)) (q (w 0x159e3d285750fc9 0x19da2e4c2710939 0x1eac40e88350616 0x12a2185c06f19fa) (w 0x125c24245d18532 0x7a629f81e88bab 0x1daa025c04b0685 0x10a1a1c37f079a)))))) (q (q (q (q (q (w 0x94175437f8d8a 0x224076453f85d2 0x3322ebc01f0113 0x4a4278832101ce) (w 0x53430a85ff1306 0x2a2443940cd815e 0x12dc220879c81cf 0x17c22eec7930f46)) (q (w 0x1944aa45e5892e 0x179e1268b1102aa 0x16e032805b1621 0xc7c19f82c30899) (w 0x68409f8a5d198e 0x1e7402d823303ee 0x1f7a02dc7a10286 0x249a0fbc779029e))) (q (q (w 0x10022f4c427058a 0x2f424845eb854a 0x105e1b08416817b 0x10a092c1250271) (w 0x2a0222dc36108b6 0x1ea2f6c79d159a 0x2bc0c745ef8cd6 0x13d40dd45f3859a)) (q (w 0x17fc4c1817511e2 0x6ee25b87ff115a 0x119a27ac0d10219 0x22c055849d01c6) (w 0x17fc0ba87e9104e 0xf241fe408b8086 0x10c35a840907e6 0x5d625b855e8157)))) (q (q (q (w 0x5bc16683df07e1 0xe7415e43f180fa 0x12ec144839b14ba 0x7e412a8b7b0152) (w 0x19ac0b78299053e 0xac3e6428980f6 0x334c0998289046e 0x12c42ec8bc30b22)) (q (w 0x16bc2dd84b314ba 0x11042df870f0c02 0x1ec2d580870a36 0xb343e387d1085e) (w 0x6443ef816f0226 0x44c1f8814d0fca 0x1d6c043402b80fa 0x33441dc41338efa))) (q (q (w 0x11dc15d8a3c8513 0xe6e15d8baa857b 0xac0ab8143057a 0x1e20abc42f0dae) (w 0xac0ab81431646 0x1e62d885aa8057 0x55e0a180bf14d9 0x1f6c15ec44d0fbd)) (q (w 0x534588805d065e 0xac0ab8113059a 0x1ba1cec07d02de 0x60465b43f198ea) (w 0x19ac29b8a5d0562 0x2a403d8087057a 0x44c166814d073a 0x1f40b7802b02ae))))) (q (q (q (q (w 0x55e0a18c8e8057 0x194c18381cd0b35 0xa5c03d887d0cca 0xc1e03e816f0242) (w 0x484183830910f9 0x3a4183c07d02de 0x1f450a824e873b 0x1e8c04e8448849f)) (q (w 0xad419f878b060a 0x43204ec79304a2 0x18cc09188fb08aa 0x7a4275840d0826) (w 0x14e429385230f92 0x2b0c217872f0312 0xa1c35241e98886 0xf43cd8bb70f46))) (q (q (w 0x1e6a143c79d0572 0x2bac1cf856d0712 0x14c2068a3b0b22 0x7a43cc82870f1e) (w 0x10bc021870f0d6a 0x8dc3c9879508ea 0x1e7419f824d00de 0x1e8404e8c01063e)) (q (w 0x243c1807d02de 0x331c588824f0286 0xa2c14f409d8056 0x2643c54287852a) (w 0x15e204cc02b1622 0x6240f48c110472 0x6fc0da8cb70f32 0x1e143ca8475034a)))) (q (q (q (w 0x69616180090f26 0xa1c517842709e9 0xb740a281a505b6 0x1ec397866b0132) (w 0x1e843c1806f085e 0x12dc04e807d02de 0xac00487930f46 0x6d402d82da8133)) (q (w 0x26412680630466 0x274588802b00fa 0x2662ee878e80b7 0x16e015800900b6) (w 0x3a413084b70435 0xc1418c878b0f46 0xb0c1ef87a2813b 0xac3d0805b034b))) (q (q (w 0x50c6008251067e 0x16c04e8b11049e 0x1e4c66387830f42 0x1f40b7802b0012) (w 0xb2c2bd862c836b 0x12dc1ef84d102ea 0x4043c287950f46 0x1f40b78cc70f3a)) (q (w 0x9343ce806f073a 0x1e143ca8143067e 0x1e0c04e81011622 0x27603e816f198e) (w 0x2720dfc26900dd 0x1e8402d8279034a 0xac0da80090f26 0x55c033809880b7))))))))) (q (q (q (q (q (q (q (q (w 0x26015800900b6 0x167c24b85130be1 0x59c13081c5039a 0x13da02dca370057) (w 0xbac33b81c5039a 0x17c204ec07b0c02 0xc1c2738207038a 0x1f40b7812104c2)) (q (w 0xa5c6ad890c8243 0x696263855e82af 0x6d637987910b3d 0x7363bf814f0fc9) (w 0x42e0a78bab0215 0x5c2062c35f0189 0x2bb43ee41e9899a 0x8b4037421b8f9a))) (q (q (w 0xa1e031806e845b 0xaea145c0d10cc9 0xd4c245415b82b6 0x7c42f142958912) (w 0x16342c7817109d6 0x16e421e84b50906 0x105434e854a853f 0xb2c16385cd053e)) (q (w 0x21c4db870f0e5e 0x1ef214fc449085e 0xde463d42b987b6 0x1403f42db965e) (w 0x101c436806104fe 0x34a445d84770882 0x5343ee81431646 0x163cd80431306)))) (q (q (q (w 0x110420383ff10d9 0x260c69488bb08ee 0x10c3628a8106b2 0x240b1807d105a) (w 0xe40a18b230786 0x5343ee800500b2 0x1615c83690f36 0xe6035800b027d)) (q (w 0x22ec002852510d9 0x10437d82b280ff 0xae603d83910cd6 0x113443682691161) (w 0xb3400288bb0a4a 0x1f4416879b117e 0x141f688c085d7 0xf342ec8480860f))) (q (q (w 0x174c2788459070a 0xdcc47686d714ce 0x4a4285862311c6 0xb3420f818f0b02) (w 0x16ac45f418f815e 0xc7e3cd807d105a 0x28c065842f0c25 0x143fb82070c1e)) (q (w 0x20b405788bf059a 0x16e4070879b00fa 0x63c460831f0b76 0x22fc175806f060e) (w 0x1f441687dd113a 0x222051c0050f36 0x19a400f86150bfe 0x9542f982af1076))))) (q (q (q (q (w 0x2bc05188450402 0xb3400287f70fba 0x1e6c45f807d105a 0xc4c183888f0f7a) (w 0x2263de8307111e 0x224002851f1181 0x28e071849c8113 0x32e01280270ac9)) (q (w 0x87a071c2610565 0x1ba0c7c1ad0352 0x76c037421f9366 0xabe548806e83b7) (w 0x1ba147c28f0721 0xc741bb42eb9a62 0x1fb41a142918522 0xa3c1e5803510ce))) (q (q (w 0x11e424e8391003e 0x1b1423d80430d8a 0x12843ea43078086 0xc4e3e987db0fa2) (w 0x121218ec4b10795 0x12fc20586750d6e 0xd44d286b30df2 0xc7e22184570796)) (q (w 0xd0e18382b70b25 0xd4e1e8842910c9 0x116a123c2471395 0x89c027812b004e) (w 0x1acc37c840b157a 0xf2c01a8629134a 0xd8403d844308ae 0x634232863c86bf)))) (q (q (q (w 0x13c072890c86d3 0xb2c0c6863b0932 0x19ac13089590566 0x2ec071418d80f6) (w 0x20f41f6884c81c7 0x1fa41af882086e7 0xd7e05d88270176 0xe1643585251165)) (q (w 0xd21a1c35f0685 0x594112435f882a 0x123c419438982ce 0xa7a1cec82b104e) (w 0x10342c243c38a72 0x225446288b7117e 0x6442b343db90e6 0xffe05d80fc87e7))) (q (q (w 0x11f412a84270415 0x104e23386ea8417 0x8c4037441f8a02 0x10f662c88a88853) (w 0xf8222cc217111d 0x20721f0c3fd07d6 0x20d222dc83f0106 0x12741f084b70376)) (q (w 0xf8602185ff0256 0x58a23cc9a303fd 0x197a23dc0bb06de 0x9f4048826709e6) (w 0x99e17884e28123 0xf8c02089530309 0x130c2364185921a 0x1194322427d8812)))))) (q (q (q (q (q (w 0x104c27e42f183ae 0x12c425484270b46 0xb242f544138a9e 0x103e207803488db) (w 0x173c65981ab0afd 0x71c2da863f1a9a 0x6ae13085b11222 0x1742240cc8b01c5)) (q (w 0xf2c24e84b101a2 0xa6459080a9090b 0x122e1aa81628913 0x24442bb85af0535) (w 0x3442c5429b8396 0x101c4f444b3893a 0x12ee05d84b2896b 0x119a268c08d0939))) (q (q (w 0xaca271c4d1016a 0x12ec0b144e785ce 0x2332285c48909eb 0x146e45f88c51a72) (w 0x2b8224fc4b9093d 0x14c459580b70792 0x13e027812a816f 0x10c36880e907c1)) (q (w 0x72c2bb855687c3 0xb8c13584a88973 0x16c42af85df0962 0x2ec245426b81a2) (w 0x27840be42e38152 0x33d4415448b8716 0x149e1a2806e8a47 0x22ca2b6c3ff02c5)))) (q (q (q (w 0x315a2bcc0dd139e 0x1606190857f880e 0x65a2c2cc670939 0x22420cbc12901a2) (w 0x2aa441c45558aaa 0x1fdc19a87fe8b1b 0xda22cdc16702d6 0x135a0d4c1a902ca)) (q (w 0xcc21b4c3211346 0x16d444b45af8a6e 0x1fc421784d10dae 0x238443288e11112) (w 0x127436b84788b73 0x11e62dc883d085e 0x16d4271808d009d 0xf843f88889112e))) (q (q (w 0x10c2ff842f0dae 0xfb443a404f80fa 0x20e2027c04f10ca 0x13c3f5883d08b6) (w 0x1e22027c07d08f2 0x13c41288210116 0x1dc40d5404f80fa 0x9340eb811d0676)) (q (w 0x10423082310c86 0x59c0e181ed0042 0x47c332887d0256 0x1d0439786d7016a) (w 0x261402185ff0dfe 0x23320d5c06f0886 0x136c24385a10b66 0x102c3c2808d0ed6))))) (q (q (q (q (w 0x2ac01a83cb087a 0x14740d580e5024e 0x1cbc2078261015e 0x6ae2218a190dfe) (w 0x60c0f885250489 0xed43ab85c70cde 0x39435486550182 0x4dc055808d040e)) (q (w 0x194c0d580530712 0x1474130807b081e 0x1e2c05a80bb0926 0x9b2060c04f015e) (w 0x6040b28233031a 0x124070806f0566 0x127427489850082 0x147413084430722))) (q (q (w 0x60431882b0831b 0x1bc3b3824d0466 0x13a44c280410092 0x63442584430722) (w 0x63636580c18182 0x9840c680e707ed 0x2cda060c0c11072 0x30402780a90532)) (q (w 0x58a0c6c0bb02c6 0x3040c684b3090a 0x6a415940c1809e 0x636130895901c2) (w 0x2a403e802d17c5 0x1f40d4c11f04e2 0x16d441a41ab8182 0x10bc36b81ab09a2)))) (q (q (q (w 0x1fa440e88271042 0x3f40d5c07d0182 0xa3c03e804f0182 0x6ac01b81631042) (w 0x13e03e804f0182 0x13e42ce85b11289 0x28640958d79071a 0x47c02184430bfe)) (q (w 0xf4590845f084e 0x2ec0b1832f0082 0x2982060c04f0152 0x96c1a383d302e6) (w 0x2bc4077854d0456 0xaac65b8553077a 0xcbc060864f001a 0x2ec0b1803d06ea))) (q (q (w 0x306027811f0152 0x3be1c885030069 0x23fc0cb41ab87c6 0x75e0d5804e832f) (w 0x47c27240c18182 0x30403e804f005a 0x164c1ac80ee840f 0xb401e8163040e)) (q (w 0x306027807d0182 0x1ba077c11f09d9 0x256c133839f17a2 0x20944168041084e) (w 0xdc1b7832f1642 0x13c28e80a901de 0x3be03e881d0182 0x58c24e84b315e5))))))) (q (q (q (q (q (q (w 0xdc4708824840f 0x207406080ef040e 0x142c02740ef80fa 0x75a115c0c101de) (w 0x75e07781630176 0x21e0c08103010d 0xd1432785a700dd 0xcbc0448995073e)) (q (w 0x1bf4054847b080e 0x30422481ab006a 0x13e02781d701de 0x13e027822b06e5) (w 0x26442b28467197d 0x30622486fd039e 0x3be1de81970b01 0x167c44b85b11129))) (q (q (w 0x65e1ac84688207 0x16c4166827714cd 0x75e44a8793112e 0xf8c29a422b9282) (w 0x60403e804f02de 0x110c4c282ab01c6 0x13c0b7800902c6 0x13c08f80c300fa)) (q (w 0x96e1e8883c848b 0xa14559802b0515 0x167c0c18427086e 0x261450c80e30b46) (w 0x2ec130844307ee 0x9b602e8a7284cf 0x5bc0a7876707c6 0x5bc004816304ce)))) (q (q (q (w 0x13c03e8da109f2 0x1202122c24500de 0x240b18443130a 0x99e03e804f02de) (w 0x224414281490241 0x99c27c8d250b3e 0x38c4ac81650306 0x11cc4c280bb04c2)) (q (w 0x240b184431432 0x96c03e804f02de 0x1f40b780bb07c6 0x914027800902c6) (w 0x934588412180de 0x4861348120848b 0x96e15583bd17a1 0xaa081cd250205))) (q (q (w 0x2864110866f09fa 0xae03d86530886 0x8dc1088337067d 0x13f4142859e8423) (w 0x1bac108866f0056 0x90c0718183011a 0x286432986010586 0xfdc09180e1130a)) (q (w 0x9840ab844300f6 0x2ec0a1851d023e 0x240b1807d02de 0x1daa015c121009e) (w 0x11041ad8a090792 0x9c02186c50d32 0x47c01580c2804f 0x13e4512402b809e))))) (q (q (q (q (w 0x93468481e7039a 0x38c0c0834f0492 0x261450c86010586 0x984221807b07ee) (w 0x5bc05d8143023e 0x30c004816300fa 0xac037804f023e 0x119437585a48057)) (q (w 0xba4070808d038a 0x98443e887b0a7e 0x1ec30084431432 0x48c140412182ca) (w 0x50c1088121052e 0xb0c03d86010ca6 0x38c13080bb07ee 0x240b18443130a))) (q (q (w 0xe4a090c07d02de 0x55e25482c900ba 0x10bc38780c500dd 0x2c3c3d140c5823e) (w 0xb1420e8b2e8307 0x55e01580d102ae 0xb3468b81830f39 0x146c22486fd03f2)) (q (w 0x129c200839f09f2 0x1041c982c90996 0x1bc1328157121a 0x112437e802b0176) (w 0x13c0b7800902c6 0x13a0abc26900fa 0x99406241839ade 0x5bc0c1815704d2)))) (q (q (q (w 0x316015807d009e 0x7fc121888908b1 0x2ec09180e91436 0x10120abc00902c6) (w 0x97c060839f07c6 0x134020851d1246 0x5ba0c1c0bb121a 0x4620f3c07d02ae)) (q (w 0xf141d5411981d2 0x243c21a839f12c6 0x58c08f81cd0216 0x60a085c54f0012) (w 0x240b1800502ae 0xf8c2d7415782de 0x35e41218889053e 0x48c0748a1b03fe))) (q (q (w 0x240b1816f0176 0xa940c2418382ae 0x1d8408541858176 0x1340c280470ede) (w 0x1b440ab8183121a 0x5bc05d806f0086 0x13c004816300fa 0x11e06283e70056)) (q (w 0xacc1ac852b0415 0x93411981811286 0x42e221898500c6 0x170402083e30c71) (w 0x4640e6876f121a 0x2ec08f814f0216 0x240b1807d02de 0x3140158047009e)))))) (q (q (q (q (q (w 0x3141528b94818b 0x12ba023c02b008e 0x304062c39f057e 0x1406880e501c2) (w 0x240b180430d8a 0x219c10b88748183 0x3041c185c30b36 0x17fc00280bb023e)) (q (w 0x30600481630086 0x302085c5c306c9 0x1bc023802b0a3a 0x30603e804f02de) (w 0x17fc06081e70215 0x1f40b780bb0086 0x11c027800902c6 0xb9c11240c180de))) (q (q (w 0x5f45ed81810566 0x34409184a50776 0x194c22189850176 0x42c004816300f6) (w 0x17fc152806f0176 0x5bc00481630086 0x304023804f08da 0x30fa0abc07d0056)) (q (w 0x286c4d38a3b073e 0x1ad4085811f0246 0x5bc05d80430bfe 0x13c004816300fa) (w 0x304152806f008e 0x1002060c1570056 0x240b1816f057e 0xb0c0c0834e8217)))) (q (q (q (w 0x110c4c283f70566 0x156a0abc07b0c02 0x10c36282e7018a 0x31606884490dfa) (w 0x28f40e68ac103ed 0x3120bec237049a 0x1b14002810b09f2 0x5bc00481630086)) (q (w 0x60e1618b98818b 0x6040e182b105da 0x243402082330462 0x110c4c280bb0286) (w 0x240b1807b0c02 0x55a0c2c07d02de 0x6140a180bb018a 0x58c217870f02fa))) (q (q (w 0xac03e816f0012 0x304002811f008e 0x9c51d40c5809e 0x286c4d38889004f) (w 0x61409180e9018a 0x1ad40be815702d2 0x1421780430e1e 0x5bc05d8143023e)) (q (w 0x13c004816300fa 0x30401780c1008e 0x13c08f80c30056 0x33f419a88348057) (w 0xbe326882d105e 0x62444c81c71171 0x98429d871d02ca 0x110c4c281cf005e))))) (q (q (q (q (w 0x1f4015807b0ca6 0x624071402f8112 0x240b1816f0242 0x1741b6404780fa) (w 0x1722027c357083a 0x47c03e804f01a2 0x304677830a8183 0x20d42b78559073e)) (q (w 0x1bf401783a7059e 0x20bc46f87650892 0x194c0378089039e 0x1f4015850500f6) (w 0x226410b88b88183 0x48605d858a818b 0x5f611d823909ed 0xe9c0b184bb0181))) (q (q (w 0x1f4282806f005e 0x31445940c18056 0x73c2628243038f 0x8dc69082b0839b) (w 0x71c0f3caff0312 0x248c5768169060a 0x110c4c281cd0246 0x5bc0a1807b0ca6)) (q (w 0x71e0b780bb00fa 0x1f41d381630182 0xbc044802b0a0a 0x24457640c180de) (w 0x47c2c388e11246 0x1f457988250fd2 0x304037802f0112 0x1fc44448216805f)))) (q (q (q (w 0x2460748a1b03fe 0x5f4287850d0a41 0x5a42218ac3018a 0x2242062c1cf0a2a) (w 0x3140e6c8c707da 0x248c09582a9009a 0x10c2ff8091093a 0x1bc044802b005e)) (q (w 0x71c0b1402f8182 0x1f4037802f0012 0x12b2017c0890056 0xe7c2d18ab7084e) (w 0x11458782e705ca 0x246068882b0c9a 0x81c093847f0135 0x39404883a702c6))) (q (q (w 0x20bc3f488270112 0x10c2ff842f0e82 0x112437e84431432 0x1f441a802b0a0a) (w 0xb3c58184048123 0x11458781c3073e 0x20ac01780890c9a 0x112437e807d105e)) (q (w 0xb4a060c0410056 0x25a404d81ad0ce6 0xf044198adb089a 0x4ac06083a702c6) (w 0x22441a856f0122 0x1c3c41788271056 0x10c2ff842f0e82 0x43c015807d0a0a)))))))) (q (q (q (q (q (q (w 0xac3cc409180fa 0x167c22a843a8183 0x30427d80c58b46 0x2ec057808d0d76) (w 0x38407484431432 0x1242060c59b04c2 0x167c1f285730396 0xacc232818d09f6)) (q (w 0x83c2cd80c112b2 0x3942218a19130a 0x9841a4826101c2 0x30601584431432) (w 0x3041d3812102c5 0xbc044850500fa 0x306068802b0122 0x108c17283b10ab1))) (q (q (w 0x1aa426d831707fa 0x1bf421787410dae 0x2342b788890892 0x7fc3f8856f165a) (w 0x39406088fd1436 0x10bc387808901d2 0x273406240c18056 0x59c0e980010d72)) (q (w 0x124c1d382610cca 0x58c2218a1900fa 0x22341f688b88243 0x108c4e28056831b) (w 0x1184233860b09b6 0x8c010855880af 0xfb4596888900ae 0x10bc38786d70ade)))) (q (q (q (w 0x17fc09584490dfa 0x166c3d180578086 0x2bc05a820f0112 0x4840c681cd093a) (w 0x157424e80b5015e 0xbc04485050182 0xac04880430bfe 0x3060158a550123)) (q (w 0x12bc0e5839f0a11 0x167c0b284270546 0x98427d80e30b46 0x1f40b7800902c6) (w 0x48607080e501a2 0x10c362807d0215 0x110c4c28a190242 0xac04880890a0a))) (q (q (w 0x24408f83990182 0x2a1407140c181d2 0x10422189850cca 0x1df2071c0bb121a) (w 0x61411b824d04a6 0x53c52a842f0e1e 0xac01780910182 0x21ac2098422805f)) (q (w 0xc3413084a5077a 0x1fd407080e501a2 0x286421786d71166 0x273c43540918886) (w 0x10bc36b84f505f6 0x244015807d1056 0x1f441588b301a2 0x246017802b11fa))))) (q (q (q (q (w 0x80c51d819f04b9 0x10c35a80a9024e 0x1d3408e40c1873e 0x60410c8c75147a) (w 0x3041c882b30082 0x110c4c286ff0e1e 0x58a060c1c304c2 0x24408f80c10686)) (q (w 0xef4123832300fa 0xc3406884a50776 0x16d2048c02f0056 0x2284463886f09c6) (w 0x12941de80910ff2 0xc3407280d1005e 0x24601586ff0dae 0x3a4048807d0455))) (q (q (w 0x12941de82ce8123 0x1f4186809115e6 0x246068802f0056 0x30627a831d0ba1) (w 0x22243f8808d0135 0x30450d81ff01d2 0xb3a048c09101a2 0x1b5c0488af30b02)) (q (w 0x246017807d085e 0x59c01081ed05e1 0x8643e8665016a 0x1f441985db11f5) (w 0x20ac37f872f106a 0x17fc0958021105e 0x244015849d0086 0x1f4017854f041e)))) (q (q (q (w 0x10e42b0819c8043 0xe9c14c83cb0962 0x17fc09580410ada 0x1f40108043093a) (w 0x233204dc02f0122 0x25041f688ad091e 0x26c0e6818d093a 0x244015807d0042)) (q (w 0x1aa41da81f28043 0x1b2c1c480ab011a 0x10c35a8127015e 0x236072807b0ca6) (w 0x2462748c490565 0x244249854f0119 0x984017830d1b42 0x840378443130a))) (q (q (w 0x1e3a046c07d0056 0x2bc046809b826e 0xbc03e8da10122 0x84221898500de) (w 0x236130802b061a 0x3a451189410565 0x110c4c2806f00fa 0x3522055c2610056)) (q (w 0x22541e7823d0766 0x1bcc02d40c1918a 0x1a0435382830182 0x85424b84611966) (w 0x1340b381c5043a 0x4ac43e8665016a 0x2340558137093a 0x1bc017854f04c2)))))) (q (q (q (q (q (w 0x10c36885ff085e 0x842218a19130a 0xb9c0be856880b7 0x21ac433886f011b) (w 0x13a402083b70122 0x34407282e30722 0x1ec3298443130a 0x12c4493878e8123)) (q (w 0x2bc0b182990796 0x24409b849d0aba 0x2502048c0430bfe 0xaca055c0e900fa) (w 0x288c44480ab011a 0x3a407288fd1436 0x194c221898500fa 0x107a046c02b00f6))) (q (q (w 0x62465440ab82d6 0x2ac04d8523052a 0x2bc020804d02c6 0x4ac2ae80a9016a) (w 0x16c048808d093a 0x1bc017854f00fa 0x110c56180430bfe 0x108a02dc02b0042)) (q (w 0x36844108b4f01b6 0x1bc08f80d115e6 0x2fbc0498466811b 0x122c228835f090e) (w 0x209428b80b702c6 0x10402686591b42 0x127409588210eca 0x1b4404681370b7a)))) (q (q (q (w 0x10c36b85ff0d6a 0x1bc2a7830d0dfe 0x20bc3f488270056 0x12c416b408d80fa) (w 0x13e1de804f0956 0x13c41083ff09d1 0xdc0b1842f0dae 0x34406b8af30f56)) (q (w 0x24603e80fc809f 0x234048807d021d 0x127402d802f0042 0x1f402d808d009e) (w 0x86010806f005e 0x5bc0a185e702ad 0x240b180bb00fa 0x13e03e816f04c2))) (q (q (w 0x13c03785ef008d 0x22cc013886a809f 0x1e3a013c8990fea 0x1ad400481630236) (w 0x158c437405b8086 0x58c05d802700b6 0x10c35a814d02de 0x9e091807d0012)) (q (w 0x3440138069076d 0x21cc1b080a4804f 0x5bc00481630176 0x341202dc04300fa) (w 0x5bc0b18539053e 0x1fb4437807d0012 0x16c06e8699087a 0x1b14217872f14aa))))) (q (w 0x240b180bb0086 0x11f202dc07d02de 0x29cc1ac80f90bd2 0x16c046c3b711ba) (w 0x47c013890d0082 0x5bc00481630176 0xbc015802100fa 0x4f))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220454363217930),(1,1277980),(2,15704342561),(3,1908873),(4,1761313),(5,14161666199),(12,2332742054721546706461536693772315),(13,1612415116274950179),(16,102258541068319),(19,986390584720056351),(21,15503671327),(22,119309226369078),(23,128655343181855),(24,57181517660198),(25,120410952818802),(26,655392),(27,986406528108871734),(28,950373332574011551),(29,113260167823392),(30,127008090284239),(31,97317450596494),(33,428),(34,4612203994514123972650),(35,11437499272095817015327),(37,2951834876849175134225),(39,986351544272429087),(40,3800385095994014294027),(43,296746995434669714963159717622150693339154),(55,1425454),(57,127006882013353),(59,68725584298016),(60,563016481592762393),(61,432),(62,183),(63,15705161834),(65,247615513834305568113009352727),(67,1040440373694365735),(68,1917034),(69,55009482455701102111481881),(70,581898014790542433067297595414),(74,4206118886174890352650),(75,199018853261347),(76,14631419928),(78,30225359365397192252915738),(79,102816082419832),(80,87421510402193),(81,409845160357314579),(83,544750443698991235197847158899),(85,513468638280433674),(86,10671571089),(88,13208765039629923311714),(94,20605366676720917908702815054700265506),(97,102265185058849),(98,916177787546131378791088799762),(99,931034281223542641159832469526),(100,1058466322848080014),(101,58830448975883),(102,1062182780209906294825939099673),(103,100953423491586956664102926),(105,1012721392360838498943123038222),(106,990912328102273181),(110,1540287703248658454),(111,129205167054999),(113,52894747751122586455760922),(115,113254932619319),(117,11437526309087280939033),(118,27202970916779489044348938),(119,71032472508556702566834198),(125,842269348995481720),(127,932347938948333688),(129,916141519771542938264768274482),(131,563012081130143773),(132,111830250545370408382062647),(134,50583642456090),(135,119858981683232),(136,8634058098081557733406),(137,10604183585),(138,100061665476640),(139,1053962173465280527),(140,8043428966921513721883),(146,103367400738063144695619599),(148,1288047087694594070),(149,1288047087694594062),(150,1288047087694561294),(151,1288046537603203086),(152,102264245534753),(153,79171816972304),(154,13577839586020957044783),(155,355810211233259546),(156,1540294300586926102),(160,118210050777247),(162,118210050277488),(163,86446239594516636052193327),(165,4612231017211802509372),(168,8043492048657747632158),(170,10470162465),(171,53199193144077861693833238),(173,118208171581585),(177,1753174),(182,481935193277063238),(183,12214255649),(184,14905419600110310195234),(186,563016481593196635),(187,37783101309053011197427729),(189,981884782043127855),(191,12081004712),(193,96767761162297),(195,13208413748962376736809),(197,70730646598314587626815536),(198,126458467762208),(199,1360118426701742121),(200,113260301525022),(203,69823804556040742822420502),(204,911193387461893028814661664816),(207,113257550340174),(209,1040449724912812182),(210,563016481593196573),(211,1058472368820052110),(212,8523215480411537006615),(213,8523328037415396040726),(216,3210093800229515288601),(217,37783396492986988374745143),(218,276895188119542529707702894009510433681369394770706466),(219,127008761372879),(220,8375664084311025746090),(221,1062180664589825552016178667543),(222,86866787565598),(223,15503843374),(224,4243165518152532705302),(228,32342455257719094366240786),(230,14630649888),(232,6862832853051513225232),(234,2140029502325308669962),(235,8043298379576495235094),(236,14905446625006609326090),(237,102815948431406),(238,119861197267103),(243,51513710589879608631645259159558283286),(244,309515236398254119927551426594),(247,193521562943517),(250,100063075033111),(252,7748177509188844838934),(256,120409074057373),(258,129207784317098),(260,1058470169796796570),(262,981897978934591520),(265,8671010166018542305394),(269,70729023347852956301246490),(271,12550774830),(272,1360113478899417102),(273,1360113478899384334),(274,1360112928808026126),(275,284756435391235138336973930506),(278,792727004046802990),(288,1017933926738837618),(290,97318524403745),(295,11611119761),(301,8523418199579642159219),(309,7708231791210006797421539622346779),(310,1058466322848465041),(311,102816485367922),(312,117659959279639),(313,2292172283451670283727701576777759),(314,100067639189619),(318,1585335793613381664),(319,113810125013137),(323,113809185431598),(324,14631420060),(326,102816485294234),(328,68613440133636077340803186),(329,6936818041613542752371),(332,120410953375858),(333,940943844211168035737010921517),(334,981872137659449377),(335,309521583996821001256193769505),(338,129208120270962),(341,15705333875),(342,1396146674501828646),(343,842268248410013742),(344,1396146674501730326),(345,1396146124410372118),(346,842274297200484497),(347,8486430102296889712670),(348,579412159892778200177200848918),(349,118208238706833),(350,711635268490690590),(352,11437373171306787553299),(354,121510733349021),(356,120410819158130),(359,13825916982),(360,113810125045910),(364,129207784661199),(365,8634116677870652891278),(367,104580717454789896468922394),(368,13577348635934461386769),(372,1414163272303001642),(373,15503999022),(375,206715904458808),(377,103916399476766),(378,120410617364555),(379,917533),(387,927789354141868054),(390,15436898419),(391,1278064),(392,1058472919448469618),(393,69521278372140895469199390),(397,1017933926604423282),(398,1810464),(399,309519467896958272198691831840),(400,23622975520),(402,126451958308920),(403,14630387736),(404,1053905542240329827),(405,118211392749710),(406,4169319970869591924758),(408,1058473471284658290),(409,68173412163607),(410,4612194984015730008106),(412,12081045679),(414,1040434330005135475),(416,118208171557009),(419,8117553791813754798236),(420,13651644583309428523058),(421,981847946524287001),(422,14832845001),(425,103371644061222677013782550),(426,986406526230118514),(430,55009039621249494107283478),(431,7583899680),(433,1468220762757857351),(435,93696215596118192817561625),(436,1585386929427292192),(439,129208120172658),(440,391843406298734606),(441,119859250151456),(443,6936818041063652671602),(446,113811266068646),(447,343),(449,62265509385714092705267734),(450,126457662455840),(451,1040455772965273766),(452,166029410197518),(453,116562259992721),(455,12618090910408098897945),(456,17594266599438),(459,8634112156672665083962),(460,119857371365409),(461,8043748778028850454544),(462,69519949801193041362862112),(464,8670987648570161225843),(466,986391685037899933),(467,8338914727845095194738),(468,7343088965789655503642497999257626),(470,103371201177208933120139334),(475,1058466322848104590),(476,13825704028),(481,309521583996816497656566399009),(483,842273197286178931),(485,753696),(490,124256894992498),(491,129207784546474),(492,120411020517490),(493,8634112174270958207063),(494,8043600158136333500446),(495,68727597850680),(502,8389353504),(504,91269197053998),(505,927828395126161438),(506,1040445322906222615),(507,30790016974870),(508,66528306159728),(509,127007485730897),(510,6174670880),(512,1017928976990388338),(523,31133049944347491539558414),(525,986405979695562867),(528,120409073991837),(529,1585329197416046624),(530,1017933376915914866),(532,96768432914478),(533,8634062633025789968498),(535,413),(536,8670956114024571551858),(542,3080293),(543,64684246675837666111782943),(544,7584055375),(545,420),(546,563012631691485213),(547,8634062632476034154611),(548,416),(549,1058473471284396146),(550,66528037625912),(551,34714767716475112885402438281566097306805923577890),(555,424),(558,102816485163122),(561,102816485294194),(562,222653386473482),(563,224852409729034),(564,69823804902845401920643094),(565,1053929182612791326),(567,111229809129357254522101808),(568,85771571306524),(569,1666451723256750181),(571,23623073872),(577,1824012830304206920),(580,69823546725036846611693599),(582,9664692257),(583,37481165033591828967620640),(584,517973337956999210),(586,124259244064882),(588,216056316706826),(589,193521630052369),(590,17594266632214),(591,579425459663894030720105799722),(592,517970588104056911),(593,13577348635934797389872),(601,986336149297684502),(602,13892771921),(604,13356005718149585920045),(605,986336150841196575),(606,1612345298024603689),(608,1837523629790265373),(610,463901001343385614),(612,66528239034471),(614,1824026575273435208),(615,50180385232885341968731617219062284306),(617,102816283861146),(618,102815746965619),(619,119860592590929),(620,12987435655186334015520),(622,711647912136015902),(623,70730646787462470421659686),(624,13577515286163439878174),(626,8523368653384993456151),(627,93693927983656080322551830),(628,355810211233259542),(631,108203325485551235583762470),(632,23623073824),(633,14942074387581001416719),(635,30225322453892447099748362),(638,194620672491619),(639,194621209362531),(640,194621209395299),(642,15705358563),(643,7261682063565781206096727329161263),(650,26391433527334),(651,50032946708506),(652,563013732679901276),(653,13356496617655794884655),(655,8388870173),(658,7583948832),(659,118211392749614),(660,113262180384800),(664,517964540790104090),(669,4243233054552609906714),(672,10551929453568162258958),(675,945853786403782712),(676,8388845593),(677,753744),(678,15638003880),(680,129207784399023),(682,579421832443434104232287133722),(686,10551929453568162258970),(687,563016481593196636),(689,56630687948822),(690,58830449360938),(691,711654508400476190),(696,486447589735653418),(698,68724845707293),(700,106398090734909533060333590),(702,117659958239255),(703,129207314800721),(704,1585396276149215264),(705,8670987648019868516524),(706,6862450034437058191386),(708,747748125482682656079890096145),(709,986372986628210710),(710,113262180573242),(714,13872933394676588429367),(715,981870486713802783),(716,23575750736072334194630666),(724,13825409056),(725,66528238559257),(726,119857370890270),(730,15054128499942016802848),(731,56826413126651923451830359),(736,8389353552),(737,10551893420373029634070),(738,563012083009683516),(739,11142315338119445266446),(740,7896026205543435853850),(744,990912328974418034),(746,30226244885683268952932362),(747,3189387694595822031315563509762020482002133007),(749,819723859510845494),(752,1711436585662898236),(754,30225064149929771279728650),(757,8671010161618616500338),(758,12618608887588843085879),(759,311),(767,3514655),(768,3547451),(780,10552501410720838311962),(788,3547423),(806,8634112154473641828406),(807,15503999119),(808,2914833287466285522969),(809,3547439),(816,118211594543306),(817,1035907085977919535),(818,517946396431958042),(821,3547447),(827,32989308600346),(828,127558852731055),(830,1558295504352665629),(836,13356496664934795034666),(837,3219811),(842,94905289007684416478355482),(843,1585386929427447840),(844,47833453879327),(855,981863891188031569),(858,3514703),(866,3514711),(868,3383643),(869,927784407883046935),(870,409871550515511325),(872,3514715),(873,222108463186019),(874,13355924648408021327914),(882,1053945129088696474),(894,3416427),(895,3383355),(896,3481963),(902,14630715485),(904,193521630044177),(915,13651113095330943262770),(918,86871888756769),(933,12550660253),(938,3473467),(939,481918149437308975),(940,1540278906819895321),(996,463901001410535438),(1027,113811266068649),(1083,12322888959833724805134),(1111,193522435358749),(1131,196819561537571),(1138,927828394320977935),(1140,111833681743350910123655184),(1142,3449209),(1144,193519348686880),(1158,247715023680618510),(1159,1558314196654440474),(1160,14020088509751536082989),(1161,1000289707586574404256400736290),(1164,12214255646),(1165,126453501706321),(1166,86871082934302),(1167,3481959),(1168,15638077608),(1169,481917599077490714),(1171,1058466873409683663),(1178,113647513257681019443019806),(1179,13208413754460270772294),(1184,981884780364947479),(1185,1053962173465280654),(1194,120407194837134),(1195,12765664862997775466522),(1200,127558852591791),(1202,114363101986953),(1204,14020088512500382261301),(1212,12765664863547799822362),(1215,932341340871843994),(1217,3514721),(1218,3449143),(1225,33853022344527157685223464),(1227,3481903),(1229,508966138500735008),(1230,13872879351481059885111),(1233,193522435842080),(1234,3449175),(1236,3383639),(1237,109412145684622),(1240,102815746990234),(1245,932341891634380959),(1248,986391133402873998),(1250,1585329197415661585),(1251,932341340804694166),(1255,193521630437408),(1258,1558295503815794717),(1265,8633923006042299809964),(1268,13960339607),(1269,127005338452137),(1270,8486484121853924925523),(1272,13208413754460270542886),(1281,3481969),(1282,113811198918822),(1284,1540278906819895327),(1287,1053962173465026702),(1288,127007553347726),(1292,3449203),(1296,1053962723422486682),(1298,13651153631026661310514),(1302,113812742193233),(1303,102816753819802),(1308,86869271273502),(1309,1504264403250921486),(1310,13825605713),(1315,13651153631026661179442),(1317,1053944579131490446),(1322,126450682568735),(1325,990912328639144095),(1326,126454441230369),(1327,711635265403674654),(1329,13577857593823336398878),(1333,13208332681418425950255),(1334,113810192195734),(1335,1711436585663037469),(1341,1693419988130332727),(1343,1693419987928932408),(1344,1540278906014588953),(1355,104576695600647841765384221),(1357,8634058125027579388063),(1359,96218677321870),(1360,119860592615502),(1362,927828392173494287),(1365,102265050841121),(1366,36574175471417386913234969),(1368,927808051544481870),(1374,1540287703248683087),(1377,3449191),(1379,13577857593820316500016),(1381,12618608874393025790031),(1383,8486322015906839584791),(1387,103371644007166290231484498),(1388,247615514129579597174357114890),(1390,102815948423322),(1393,8670987648019868377263),(1394,6899870500373311791134),(1395,7896026205548200976414),(1398,481918149437284378),(1406,8634058125026035843231),(1411,96768768680081),(1416,10604380193),(1418,1040418382992457758),(1424,1040449725517127830),(1425,120407261962397),(1428,936862535235395729),(1430,1657386792527913033),(1432,986376289995956366),(1437,124806650757288),(1438,111061144649821),(1440,15503999127),(1441,15638143144),(1447,7600878300365559554063),(1456,13960339658),(1464,788217906391629969),(1474,91819959640206),(1488,10738720922),(1493,119856431865872),(1501,114852565094406983399596124),(1505,119857371389982),(1511,990912328102043805),(1517,127008761258150),(1527,262473514573395310948597170186),(1553,127007553347743),(1559,109415461452999943349174379),(1563,932333094467485841),(1567,1058470170803519662),(1572,8486430115490425069607),(1584,1058448728716075162),(1587,837701420219359255),(1590,8043744286519219970071),(1594,96218408689806),(1596,11812593834),(1598,14020088505352482938909),(1599,846776797316358304),(1607,118208238706830),(1615,837769590141607959),(1635,10604478497),(1636,118209245347999),(1640,14631010397),(1641,1058472916629209118),(1650,128104850071694),(1654,113261912137782),(1659,13208386729564038815782),(1660,113259362353233),(1666,1035941172315086919),(1669,711654509138894875),(1671,111611974221965),(1672,126452159619177),(1677,1053955570891857998),(1692,109412398870107956040917039),(1702,123617129618052973334986786),(1706,108203104088588605979025455),(1719,10469253151),(1726,10469965917),(1727,113260167405646),(1729,10469900381),(1734,128656685768782),(1738,119856431865889),(1740,10469900321),(1744,8670987648569691291822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546917 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131202dc02b14a9 0x48c02d818909ce 0x1bc0b781630176 0x240138443130a) (w 0xb5202dc07d0042 0x19c429084bd0a72 0xb0412b84f30156 0x1fb462482b30562)) (q (w 0x47c03e838310d6 0x170c2218ac3130a 0x243402680430bfe 0x2434020808d0176) (w 0x13c013806f00b6 0xbc2a7811f029a 0x240b180bb0056 0x9e03e802102de))) (q (q (w 0x38c0ab824d0231 0x50c130804700de 0x9c0b781630176 0x840048443130a) (w 0x3a41cc404780fa 0x9e0108027023e 0x60433b81830561 0x261411882330386)) (q (w 0x47c122804f8886 0x2ec48680410286 0x1f40b7800902c6 0x13dc0f884ce80b7) (w 0xc425e850f013a 0xb040b482570156 0x29540c482b30562 0x243402d806f009a)))) (q (q (q (w 0x2b0c3298047004e 0x153c221807b130a 0x58c05d802b005e 0x8403e816f0012) (w 0x33dc1c083628043 0x9e422884309be 0xaa42d180190189 0x1a7c29483e7004e)) (q (w 0x2d400084990d72 0x207442187eb0176 0x32c2218a191586 0x14a2000c845072e) (w 0xe0426040198042 0x3b426f8cf7138a 0x98c0c0859908ce 0x20fc24982b91496))) (q (q (w 0x2b0c21786d70fd6 0xe5c065820f0886 0x210c42283910082 0x1c442cc402787ce) (w 0x9c41e80a3005f 0x41c8801907ce 0x20743f583970196 0x1f421786d7108a)) (q (w 0x83c01088470056 0x8403e8c9e8003 0xe9c25981628033 0xdcc015850500fa) (w 0x161401080010032 0x6010807d103a 0x722013c0450179 0x2614159826304b2))))) (q (q (q (q (w 0x14f40138c670886 0x1fac41f850709be 0x6242218ac3108a 0xac421807d103a) (w 0x11e13d8094804f 0xe4415982b1009a 0x6240138019093a 0x2074421800100de)) (q (w 0xac03e8443130a 0x432000c021108e 0x12dc59683a315b2 0x10bc387856f121e) (w 0x2013c0430da2 0x6010811f0186 0x62415980470561 0xf0c4264047803e))) (q (q (w 0x7ac23281d880b7 0x49c26287c9004a 0x1fac0174025816a 0xbe10786d70042) (w 0xac43c582cd1095 0x10bc0178846811b 0x20f405183e7003e 0x12740688001076e)) (q (w 0x6401083910082 0x1bc0c4808c8003 0x261440e88430002 0x1f401080190886) (w 0x30c01085290056 0x4b2000c021023e 0x18a43358129008e 0x21cc0738a7e8033)))) (q (q (q (w 0x182200fc86f10d6 0x4f2010c0550932 0xae00087cd03a2 0x212017c5810b59) (w 0x8dc1c5805d12ca 0x1f6c28284a30636 0xfec01a40478fc6 0x1d04387826b008e)) (q (w 0x3442218a19085e 0x268c3ea40478fc6 0x1f94017846b008e 0x3440158c370fbe) (w 0x10c4c183e70002 0x2a043c1402b80da 0x29ac3ed837502c6 0x1b140378da109f2))) (q (q (w 0x42218ac30086 0x54119402f86b2 0x9b40178063049a 0x9fc03080c8802b) (w 0x42d64015802a 0x9340274015802a 0x2ca42038320805f 0x9fc02189830026)) (q (w 0xe9c1384015802a 0x1f43ed850503ce 0x1f3403d866b0ca6 0x13e420040478002) (w 0xe2c33283350592 0x9341188c2f0386 0x112437e807d00c6 0x43f287df0f9a)))))) (q (q (q (q (q (w 0x113c28e8046809f 0x86c29d83050612 0x1f94235804f00de 0x1f1c3e687e30fbe) (w 0x10bc3a0870f0002 0x22401584490dfa 0x147c4264047802a 0x23341668546809f)) (q (w 0x248c34a82550f46 0x13c017806f0a76 0x2a400589550006 0x1804023827f00c2) (w 0x54044802b00f6 0x100416d8504808f 0xdcc017806f0a76 0x9fc03080a90016))) (q (q (w 0x5404480470b5a 0x56000807d0056 0x109c49384b109b9 0x70c2b584f90b46) (w 0x110c50c82610cca 0x292a015c3bd0f9a 0xc82023c06b170a 0x29b40338013145a)) (q (w 0x1652027c0431306 0x15644a88970b62 0x322031c91d0379 0x18a042ca6d00ce) (w 0x560008015009e 0x13e3bf849b118d 0x403e80151231 0x1f4429287de802b)))) (q (q (q (w 0xea046c00100c7 0x360a048cb230576 0x2c8c049cd7f0a4a 0x10c4c1808d09e2) (w 0x6441ee4095802a 0x276000809b80fa 0x31fa051c05f18e9 0xf5c0f181fb03fa)) (q (w 0x1f40ee8c3f077e 0x5404a809d061a 0x135c2508384813b 0x260c2788aa1006a) (w 0x25404e81630086 0x1b4c2cf4095802a 0x28643f28a39099a 0x984221835f07fa))) (q (q (w 0x1f5c3e687df0322 0xd204ec51d0002 0x2ae05180a5947a 0x4fc079805909b1) (w 0x273c6bf40598276 0xacc0c080c71646 0x58c27880590152 0x260c335872f0122)) (q (w 0x10c03d842f0d8a 0x153c04e852904c2 0x231a048c015012a 0x13c455083690a4a) (w 0x25437f86d6812b 0x24600a809106e6 0x13f43758d4d07bd 0x16c40d9859f0612))))) (q (q (q (q (w 0x110c50c82610a3a 0x2de1308102813b 0x1ba405ec4cd0795 0x23c451c859f09fa) (w 0x1f942218a190fae 0x1c9a060c0431306 0x149443588731562 0x2c8c6bf40c38692)) (q (w 0x24444c940c589e2 0xfe4478827d097e 0x231446382cb058e 0x254062852505de) (w 0x4294806309e2 0x1cbc02189830112 0x24400a842f0e82 0x1f4455687828123))) (q (q (w 0x1f7c2a78b150fb6 0x24400a87e30002 0x4402c40c58002 0x5466481630156) (w 0x25406280431306 0x16600a80431306 0x140437480bd091d 0x16403781890a42)) (q (w 0x21bc439835f0a72 0x24400a886b10ce 0x1662218ac30a9e 0x1b142bc852503e9) (w 0x58a055c0431306 0x2ae03e80ab1992 0x175205ec033191d 0x102405c845300a2)))) (q (q (q (w 0xe1421e8abd0b1a 0xd427885790036 0x2b0c217872f0d8a 0x10c4c188f10886) (w 0x108c170839a8037 0x28f40ad87be80a3 0x22444638077088a 0x1dc45c40b9908e)) (q (w 0x2e42068051111a 0x1bc00d8163017a 0x31404880150156 0x10bc38780431306) (w 0x6e00a85a900b2 0x146363866b06cd 0x1665a0864f027d 0x24400d80ab854a))) (q (q (w 0x31f43d8401b818a 0x346c59188751afe 0x24600a883910ea 0xd42068b231b05) (w 0x1d04031809109e2 0x4021842f1306 0x25200dc01b002a 0x6c048c0431306)) (q (w 0x13fc2b24015802a 0x13341f483610dd2 0x23c401a84f1063e 0x209200dc0431306) (w 0x448c407780ee 0x5603e8015012b 0xaa04ac07d0129 0x12ac1a380d102c2))))))) (q (q (q (q (q (q (w 0x5418e83bd0002 0xa42168bee8057 0x19f43328517082a 0x1e9468586cd13aa) (w 0xa602186d10fae 0x2e60b0849b0ebd 0x5402189830052 0x1f7c3e6854f07ce)) (q (w 0xa601580010faa 0x10c4c1851f009d 0xae0ae815f0006 0x31f2014c0150052) (w 0x2e43d2404f898e 0x1d043f2846b009e 0x1f7c021842f1306 0x5405cc0010f9a))) (q (q (w 0x15bc02740bd8052 0x1eb420c8574809f 0x316423884d0ece 0xbdc20c804f0efd) (w 0x1d04062803508e2 0xa404480c5885e 0x5405e815d02be 0xea046c08d0053)) (q (w 0x54046815f02ba 0xb3415e40298052 0x334c3f187830fb6 0x4ca046c0010052) (w 0x246c20c877d0a72 0x57c0ae830f006a 0x334a046c015011a 0xa400a808d0056)))) (q (q (q (w 0x57406240298002 0x22400a80b902be 0x1e43f140158052 0x15fc66840298f06) (w 0x10c4c184f1006a 0x1e8c1c788968057 0x109c17a856480f3 0x2362218a190b46)) (q (w 0x2e63ac8acb0f1d 0x1e7205ec9f10bd9 0x22e2062c3670a72 0x210c45b89ed0212) (w 0x326126806e818f 0x341444b841102d9 0x35e463877f10ea 0x1ba06dc1e100dd))) (q (q (w 0x684037406980d2 0x38e0c9806e81c3 0x1ba072c96100dd 0x8bc037406580ca) (w 0x3b6119806e81d3 0x1ba07cc20f03c9 0x92403740fd846a 0x17e02f806e8207)) (q (w 0x1ba035c06b00dd 0x65403741098452 0x436125806e8217 0x1ba08cca9f00dd) (w 0xce4037411b9536 0x47e571806e823b 0x1ba090c9c700dd 0x30bc037412399ca))))) (q (q (q (q (w 0x4b60dc806e8253 0x1ba099cc7900dd 0x83c372413b86ee 0x55e33c806e829b) (w 0x1ba0adcb7100dd 0x824037415d98c2 0x59e4dd806e82cb 0x278a0b4c97f00dd)) (q (w 0x201c037416b841e 0x5f6572806e82db 0x1ba0c1ca0500dd 0x2bf40374185960e) (w 0x6562a8806e8327 0x1ba0cec1a700dd 0x37c03741a186fa 0x3ee07d806e81bf))) (q (q (w 0x1ba04fc09f00dd 0x50403740ff81fe 0x69e19e806e8283 0x1ba0d6c29100dd) (w 0xe403741b393d6 0x6e612d806e8073 0x1ba051c0a300dd 0xbc0374047808e)) (q (w 0x1be0048162805f 0x1f5c3e383c30fc9 0x43f187db0fbe 0x1c411141bd802a) (w 0x1994200407180ea 0x101409881c30ac2 0x4400980a301fa 0x5a401c813f01a2)))) (q (q (q (w 0x540a1807d00d6 0x16c4234011837a 0x29b201cc7eb1096 0xe413082b30152) (w 0x19ac004814308e6 0x542218a1900f6 0x20fc01c405b8312 0x11dc062870c8073)) (q (w 0x27a427c84070062 0x1f413f800b0802 0x1ec335842f0dae 0x21402d818900de) (w 0x6f400880150286 0x1de43b083c28063 0x11dc038877f0efa 0x6240188d95087a))) (q (q (w 0x194c217872f0dae 0x50c0de808500f6 0x9fa008c0150022 0x101c48d8b290026) (w 0x4444688b90b82 0x6f400a8143010a 0x4fc05485628023 0x1bc0a188770082)) (q (w 0x28c02f8b848063 0x1ad4018801e80b7 0x28f421780430e5e 0x131c59187ba8063) (w 0x22cc45c886b0882 0x1fb41e1887480e3 0x28e433886f10e6 0x22e4435840d0b81)))))) (q (q (q (q (q (w 0x1e820e3c8b3111a 0x2b0c1b08a81017a 0x1bc22180a3134a 0x50c02d80a38312) (w 0xc400881bd002a 0xc600881bd002a 0x6f400a814300e2 0xc40e340718022)) (q (w 0x1e2a008c01100e2 0x210c41c83611502 0x4fc054802e8063 0xbe0ad805f01a2) (w 0xc40178b2302a9 0x11c03780430d8a 0x540a181bd0022 0x22341e188908063))) (q (q (w 0x35c51e85c10fe2 0x1cbc1ed843d00b6 0x50c0238031085e 0x2240de801500de) (w 0x198c0cc40318022 0xe601c884280b7 0x2a4576830503cd 0x10409e813f01a2)) (q (w 0x1ec3358653098a 0x31c2004071839e 0x18413f800b1662 0x12c45e740bd80fa) (w 0x15bc2b88441111a 0x21ac05e805a818f 0x1564001839f018e 0x22e4459856f009e)))) (q (q (q (w 0x1bf401c81cf00e2 0x112438787411432 0x1414018842f0886 0x50c0de80110112) (w 0xba2008c01500de 0xb1c0da81c50612 0xf7c33586011432 0xc6130807b0886)) (q (w 0xc2414d82550ead 0x16e03a85888073 0x2e82038c06105b5 0x365423b40758286) (w 0xc40dc40bd947a 0x22458a85b10742 0x1f5c3e3851d0012 0x7a42a540318fca))) (q (q (w 0x1d7c48e84e1047e 0x31e3ef87d70f8e 0x171c16080230041 0x13e42ac852f0302) (w 0x265c2b78d39039e 0x1ec33587550e02 0x25a4063806d037e 0x14dc2a185450e82)) (q (w 0x1d5414f842f1406 0x1f1c1f380310ade 0x1f8c3f287df0fae 0x984512402180de) (w 0xc628e8b1509fa 0x12e44888a3909fd 0xc42b7896902e2 0x1d0450c84cd0dd2))))) (q (q (q (q (w 0x110c38085430a8a 0x11043aa829f085e 0x1f5c3e3851d0fa2 0xc63f187e50fbe) (w 0x1f1c3e6809d1629 0x113c094409d8fae 0x1c04203891d0e82 0x10bc51c83091406)) (q (w 0x15bc2e287550b82 0x1f545e1809d02a2 0x1f8c3f280310042 0x43e687c70fbe) (w 0x86008851d002a 0x4c40308b311555 0xc601080150286 0x2cc40798041019d))) (q (q (w 0x110425884c70006 0x10c35a80311072 0x211c00a80210286 0x172c0fc4031909a) (w 0x17ac0448519053e 0x344054800b0382 0x20e40988c3704fe 0xc441e84b70882)) (q (w 0x20fc4258847109a 0x1bc0a1807d0fd6 0xc60108011002a 0x540a18b230041) (w 0x1e8c0278d9880c3 0x1d04030800302a6 0x50c0428089085e 0x13e0188021002a)))) (q (q (q (w 0xee2030c1431645 0xc0a987a3098e 0x13c010801500c2 0x2cc0cb8a80809f) (w 0x233403c87a3054a 0x1bc22189a50022 0x75a030c04f002a 0x11dc05482a5096e)) (q (w 0x308c2038a6d00b2 0xc401080110286 0x54027842f0dae 0x1232030c08900c2) (w 0x153c010801100e2 0x1e600a804f00c2 0x1d843bc844f0ef9 0x11dc14e805b0072))) (q (q (w 0x50c02380711b2a 0xc401080110a3a 0x1c3c36b80610a9e 0x1ec329842f0e82) (w 0x5402784490dfa 0x1a2c315403980f2 0xd2c05b815909fa 0x403680ab00de)) (q (w 0x110c50c851d0286 0x11e1a583268003 0x8400880010179 0x1b5c04480390062) (w 0x4040278015085e 0x16e0e182248003 0xe402780010511 0x11c275829c8003)))))))) (q (q (q (q (q (q (q (w 0x54037804f0042 0x146c16681f8808f 0x1d64213805909f2 0x269401780990166) (w 0x153c22486fd0886 0x11c05e814300de 0x1b5c01880210022 0x13c01c8001085e)) (q (w 0x21a000c095002a 0x14342cf401186b2 0xef420d40158a26 0x60429b844a8043) (w 0xc619488b2805f 0xb3407580111501 0x10c362807b0cd6 0x19c05f832a8023))) (q (q (w 0x11e139899a8073 0xd4a027c0771069 0x21d202cc0430d8a 0x2030c7b10a3e) (w 0xc340ca406785ba 0x38c074406d8002 0x87c2318b3b0206 0x1b4000819501b6)) (q (w 0xfbc06984c080db 0xe7c06a40718846 0x15bc2af85590962 0x23427d88b71172) (w 0x3d410082550692 0x110c50c84570e02 0x1a420240778002 0x159449b839f06b2)))) (q (q (q (w 0x70c22b891f09f6 0x22e42b781a480f3 0x114466407980f2 0x70c03c8085916e) (w 0x22403b800303de 0x1e60e1842f0dae 0xc043c14902f9 0x1e400280770e5a)) (q (w 0x1c203cc0010386 0x144441a87e50ffe 0x1143448565126e 0x10bc36b84fb0922) (w 0x1c0448f807b0c52 0x21aa038c35f08ae 0x1c4046c8b9020e 0x15941f580d280e3))) (q (q (w 0x231c01885b50aea 0x1fe4450886f0fbe 0x10bc36b8071105e 0x2312038c07b0c52) (w 0x21c3964085810a 0xc0428071010f 0x1e40e1808900ee 0x8dc23740778002)) (q (w 0x60407e80e9050e 0xe94001407989de 0x16c40a58a6f060a 0x3fc03c88b90ade) (w 0xfe453d40958002 0x1c3c07f8095105e 0x247c21787410e5e 0x204ac00108ae))))) (q (q (q (q (w 0x32c0ea409d8842 0x1040958391011e 0x60411b81eb045a 0x14e42778a63158e) (w 0x18a4217870f09f6 0x19c22b891f00f6 0x2046c071011a 0x2340f74087810e)) (q (w 0x108a046c42f0dae 0x23443988c51afa 0x25404e8003010e 0x1dc21786d70112) (w 0x474214407780da 0x2561378000811f 0x2055c3150001 0x36c00040b383be))) (q (q (w 0x2f607a8000816f 0x2063c0f70001 0x3c400040cb85f2 0x34e18c8000819f) (w 0x206bc2ff0001 0xbf400040db8602 0x3a6181800081c7 0x2075c1db0001)) (q (w 0x2b7400040f189aa 0x3d608f800081e7 0x207bc2af0001 0xbcc00040ff945e) (w 0x47e0968000820f 0x2094c2b50001 0x1d2c000412d8276 0x4ee0a680008263)))) (q (q (q (w 0x206ac0d50001 0x296c000414b82ba 0x54e0b28000829b 0x20acc9b10001) (w 0x5ac000415b89a6 0x59610f800082bb 0x20b5c3c70001 0x117400041718b6e)) (q (w 0x65e231800082fb 0x20cac1950001 0x8040004199833a 0x37e06f8000833b) (w 0x207dc0fb0001 0x27c00041a5851a 0x6e61498000813f 0x2053c0a70001))) (q (q (w 0x69c00041418282 0x6b60d68000834f 0x20dec9c10001 0x19c2eb4001828a) (w 0x960338024828b 0x5fa00cc0670031 0x19e0d280f70232 0x5f4096811d02d9)) (q (w 0x5b207bc0bd01a6 0x3ac0be817f0206 0x20d445787aa8233 0x1f9445787a4823b) (w 0x9040b1811d0aba 0x3dc08c80d10196 0x10bc03d86d70c52 0x46603b806d0a0a)))))) (q (q (q (q (q (w 0x47612080cb0855 0x1f72086c10d0309 0x1f5c3e887e50036 0xb3c0e184930976) (w 0x464282811d02c6 0x125200dc06d00ee 0x1a403341198532 0x1a40cb808e80cf)) (q (w 0x182047c01b00ee 0x421580bd0a4a 0x186047807700da 0x35c08380bb060d) (w 0x2f42ae83f2823b 0xb3c314811d01a2 0x23c030816300f6 0x21c001401b8036))) (q (q (w 0x6c03b80f700c3 0x28842138ad680ef 0x23c05e8002811f 0x404043408f80de) (w 0x21c1bf808e810f 0x1f400d807700da 0x1de56b81628037 0x193441a85db0b39)) (q (w 0x1a450781a0811f 0x40666883ca81ef 0x4a4357411d81a6 0xc9401a83cb0586) (w 0x70c0448101010a 0x286407182550692 0xd618681950886 0xd411b80c90315)))) (q (q (q (w 0x21408e80e304aa 0x6540e1801b0112 0x2eec3bf4035861a 0x5dc45c411d9756) (w 0x476237811d111a 0x223445c856f02e9 0x20ac0228834825b 0x424069833e82db)) (q (w 0xeb416183591286 0x21c0428003064a 0xd40a1806f000a 0x70c00d80430d8a) (w 0x30a01ac30d032a 0x1a5a061c4431432 0x954071410982c2 0x1c400180d30186))) (q (q (w 0x1c6042830d032a 0x10cc1898c6d00b1 0x1de004806f00ee 0x10c362808900e2) (w 0x70c01a830d032a 0x1e409640358036 0x95418280da80e3 0xfe41a488c70bc2)) (q (w 0x65404480711122 0x1d0438780fb061a 0x286422b891f085e 0x56400140718886) (w 0x3ec1868195011a 0x10c362808900ee 0xd4038830d032a 0x40c07b40358036))))) (q (q (q (q (w 0x3ac00d817d02fe 0xd60338035016e 0x242027cced009d 0x7a033c0350036) (w 0x2452e827101ba 0x19c00fc16f00de 0x10bc021872f0d8a 0x5646634035806a)) (q (w 0x13ec058894280cf 0x18a4095818d0082 0x1c622b891f00f6 0x7340388a3902a1) (w 0x2dc0e18089010a 0x1c601a80d10036 0x149c0b180bb0739 0x186203bc49d0152))) (q (q (w 0x2b3a03cc82f0002 0x31b41d7850d004e 0x25c2ac855702c6 0x1dc054856f0a4e) (w 0x115c38081c3093a 0xd4068801b0b5a 0x9e05b808900e2 0x9c03bc0790fbd)) (q (w 0x34403d862900e2 0xd6408b4027806a 0x2dc05d8699025e 0x1f941e187de80e3) (w 0x10f403887c70fb6 0x10bc397807b0c52 0x5bc068811300de 0x9e01a801b004e)))) (q (q (q (w 0x1c60c18069141d 0x1c2034c0690331 0x9e01380690036 0xaa41d484ef1121) (w 0x12746c680c3031a 0x26c042804f093e 0x1b4401a80d10112 0x115c380891f0086)) (q (w 0x2dc0e180270036 0x32408e855480d3 0x34c08481b9046e 0x1c3c36b808d0006) (w 0x108a038c42f0e82 0x1c446288730e1a 0x1b5c06880890136 0xc3407a8069085e))) (q (q (w 0x1a600d8035004e 0x26c09580410331 0x34400d807b0c52 0xb7a038c027006a) (w 0x15c44b88750376 0x10c368853911ae 0x127405a8457123e 0x1ff402b88cc80f3)) (q (w 0x1fc24e80b500f2 0x1dc04d804f031a 0x1a4038807b0c52 0x9c01a80d10036) (w 0x10bc397801e8037 0x9c00d80430d8a 0x7e18680f48037 0x54a00dc07d0035))))))) (q (q (q (q (q (q (w 0x31c2c54027818e 0x31c0b181210152 0x23a01ac01b0282 0x109c4d28a190172) (w 0x58c01a8a210886 0xc340a08027018e 0x5a422340358036 0x31c01380350286)) (q (w 0x9e00d8141061a 0x2dc00f820502cd 0x4c01f401f861a 0x7c035811b01ee) (w 0x9c048801b004e 0x1ac4d5811a806b 0x5bc1a58098807f 0x7c0a1803f02c6))) (q (q (w 0x6c01380350282 0x2a403281bc803f 0x31c0a081630b16 0x19409e40278036) (w 0x31c01380358286 0x32c21240278036 0x50400981210a0a 0x9c03681930236)) (q (w 0x9c048801b003e 0x7e00d80350027 0xa2201ac0df007d 0x17c09f8035019e) (w 0x9c00f80cf02aa 0x1f400d80130286 0x225c022888e8027 0x15c200dc891111a)))) (q (q (q (w 0x1f943e887d508d6 0x5b4417401f8fba 0x4340bf4027905a 0x70c06b403581d6) (w 0x15e0ce8060807f 0x10c36283ad02c5 0x186175801280bf 0x1ae0a580698556)) (q (w 0x260c1cf8b3d09e1 0x13e404380430aca 0x56c1ea80030112 0x70c035814b02fa) (w 0x2dc034406b81d2 0x6fc01a80a480db 0x1ac009806d012a 0x6b40868b10806b))) (q (q (w 0x21c00180610556 0x5ac01ac0b7006a 0x1c601a80f280c3 0x25403881b302fd) (w 0x4c01a806100d6 0x15e0658056806b 0x2d0a030c1bf0025 0xf6401981570246)) (q (w 0x4ac02080168067 0x10c24e85ff0152 0xce0198012802f 0xdec0038017003d) (w 0x2dc0e180e102ae 0x4c01a80d10066 0x360a003c06d00c2 0x13e434484f1139e))))) (q (q (q (q (w 0x4c0e180bd05d6 0x115c38080431306 0x5e05b803500c2 0x1c00b85c9003d) (w 0x2dc01a81c301a2 0x1b543b7400780c2 0x1a24024800507e2 0x70c21280e109f2)) (q (w 0x115c38080090026 0x1bc05d890d0082 0x7c06880b70196 0x15c0b781c300c2) (w 0x2dc0368007006a 0x1e039854c800b 0x37c07081a301ca 0x28e42d58782802f))) (q (q (w 0x3c00b85c90f96 0x4cc07080fd013e 0x1401a80d10026 0x5940558b3a801f) (w 0x3e0078068802f 0x5c19f80c91621 0x6cc0b28195023e 0x3c00281430026)) (q (w 0x5940bf400f80d2 0x5e00981b3032e 0x1603e8005001e 0x42c081806501d9) (w 0x1400980eb02fe 0x3c0b58016801f 0x3c0d3817c801f 0xa22007c0050026)))) (q (q (q (w 0x3c06380cf037e 0x1603e80050026 0x7402e82510101 0x4d406c890e801f) (w 0xe7c687800f028e 0x5241fe840716c2 0x17fc001810719a2 0x10bc38780430da2)) (q (w 0xb640ad80e302fe 0x9d4002830d0166 0x3e00282750276 0x41c0a480930795) (w 0x38c0ad800f0006 0x3552007c16b04ea 0x20d445c88c11a22 0xe44012812a8027))) (q (q (w 0x63c2798912802f 0x115c4cb84c50a2a 0xe2400b401d8312 0x115c4cb80430bfe) (w 0x96416382ac802f 0x9615383de803f 0x72416581af0b9d 0x9400f8223044a)) (q (w 0x15dc01185e4803f 0x72426284910aca 0x21bc3f6801c8047 0x2d405d81630656) (w 0x14c15682b30152 0x261400b81890082 0xf34241401d8886 0x157c374854308a6)))))) (q (q (q (q (q (w 0x15ec27e85910b1e 0x291c0da859f0472 0x2614217870f0b62 0xce2218a19002a) (w 0x1fd445988b9116e 0x5413c801d006b 0x1f9200ac4431432 0x95400a801d8052)) (q (w 0x2ac0d280e30386 0x562a78005001e 0x20d441985db0991 0x54024c82b105e) (w 0x1160228088802b 0x2bc04484ef0f41 0x70c06d82550566 0x115c48f8013008a))) (q (q (w 0x6240558443130a 0x61c13180228027 0x231c01888bb0692 0x4c3fc88a1118a) (w 0x286422b891f04f2 0x5d400d40138886 0x1c042ac839f0956 0x2eec258856f08ae)) (q (w 0x1d0445988b91162 0x70c0d2401b885e 0x4e00988b70036 0x1f740c484ef0fc5) (w 0x247c00987db0fbe 0xfc013401388ae 0x1400a80130156 0x62428a4013801e)))) (q (q (q (w 0x115c4cb8220802b 0x8dc00a80348037 0x3fc071833f04aa 0x70c2a782790156) (w 0x5bc0a1800f034a 0x692009c0050026 0x4c007817901f2 0x104195400f800a)) (q (w 0x67c26488728027 0x58c3cc8013154a 0x2a409b855d015e 0x10c2ff812b093a) (w 0x124002800f01a2 0x1f8c52f89348027 0x1cbc00987cb0fbe 0x15741fa4013885e))) (q (q (w 0x5603d8629093a 0xca011c37102c5 0x9e1ef82c70542 0x260c01389cf10e9) (w 0x16c07840278086 0x16a401388c7004a 0x18a41c4812b01a2 0x147403d83910ca6)) (q (w 0x9600980050a9e 0x672013c25502b5 0x644060856704aa 0x94018c7d10136) (w 0x96009854f0a3a 0x14c217872f1339 0x140298873033e 0x14740184025804a))))) (q (q (q (q (w 0x9601280130a9e 0x22ec46283f9003d 0x19ac19985251142 0x1ec329842f0e5e) (w 0x1e3c0028391016a 0x29a00fc391015e 0x34408287b102c2 0xc14258800511ca)) (q (w 0xc4365849c8063 0x10bc3a0819f0bbe 0x21d44398d8d0abe 0x14012801f00a6) (w 0xc60888a3a803f 0x28ec2b3839f01a9 0x10c35a80310322 0x146425887d10fbe))) (q (q (w 0x943ee87df1472 0x29a012c01f0fca 0x12c40698161017a 0x644211809b0ace) (w 0x10c4c187df0fa2 0x1400f802511ca 0x168c013802a803f 0x2c840db842709f2)) (q (w 0x4ac054816301a2 0x10c2ff83910a82 0x8a012c4431432 0x8e01282ab036e) (w 0x10400a81270355 0x56009801f0046 0x7200fc139112d 0x6a42744015802a)))) (q (q (q (w 0x1f2c00980051042 0x1394259401d802a 0xb401e81630f96 0x54009801d021e) (w 0x158420d401380fa 0xacc162818117b6 0x2740698255014e 0x240a180bd033a)) (q (w 0x5bc05d8d6f02de 0x4c037807b0cd6 0x165c54b8002802b 0xb0c094401d80de) (w 0x6c1fb88e9046e 0x19c0ad81c304aa 0x2ec02985c301a2 0x110c50c80430bfe))) (q (q (w 0x5c200dc14f00de 0x6c0cf88651542 0x7c00e80d300de 0x1b44362816f0176) (w 0x5400dc06f0086 0x111a00ac0050026 0x540048d6f017a 0x14009801b0026)) (q (w 0x3c05e8d6e802b 0x16400980150037 0x4c037816f0176 0x4a00ac07d002a) (w 0x24010401d9ade 0x2842010c0bd0026 0x14b40b9800d1242 0x8415580f917b6))))))))) (q (q (q (q (q (q (w 0x34c05382c506d6 0x1400e80bd013a 0x5403e80130286 0x36009807d0036) (w 0x334400180d90a61 0x14ca00dc06f0b2e 0xb0c0c0833f000e 0x9541a683f70566)) (q (w 0x5bc0a1815b014e 0x1ec33580d300fa 0x150c2618226800f 0x225414f8a0908ee) (w 0xe7c4ab87f11122 0x1345088405080e 0x1c068890d0082 0x7c4c186d1000a))) (q (q (w 0x5bc05d80430d8a 0x110c50c847300fa 0x17c1ac800900de 0x2400d807d002a) (w 0x2252003c013001a 0x1fc444688910786 0x10c362801f024a 0x242218a1908e6)) (q (w 0x1f40b780bb121a 0x1f400780d100de 0x1e009800d000e 0x1f9403e802902dd) (w 0x3e2003c013000e 0x4ec0b5827502f2 0x1dfc67c804a801b 0x5ec0b1400f90ea)))) (q (q (q (w 0x4c41a0803a8027 0x15d40074015800e 0xc009841b073e 0x54098807d147a) (w 0xe0038005015a 0x832007c15f0575 0x3c00180c7019e 0xc0638013000e)) (q (w 0xe03e8007000a 0xa007c0070072 0x3400381310056 0x2092001c07d000a) (w 0x1b24476897900aa 0x58c27886d70db6 0x31c0678cd100fa 0x1c007800301a2))) (q (q (w 0x50c5d080068007 0x1f4009400d8006 0xc0068009018e 0x1742001c005000e) (w 0x174a003c4b1017a 0x19ac39782b1005e 0xd6454086c71352 0xd52006c2a508d2)) (q (w 0x1982007c0c7017e 0xfb43d140138532 0xd9a00ac941015e 0x31c03a401b8bde) (w 0x21cc19688c4803b 0x1e3c196879c803f 0xc166800c8043 0x341ae8820801b))))) (q (q (q (q (w 0x58c138801f0042 0xc0028cd306de 0x64435400d80fa 0x14001807b09d2) (w 0x1e640298016803f 0xdc02740178f1e 0x8e057801e8043 0x34002854f002e)) (q (w 0x1f6c55687e2802f 0x3400b87830fa2 0xc01080030002 0x105c415401780fa) (w 0x865a788210f12 0x1f6c3f180511501 0x141838783056e 0x9401087ca804b))) (q (q (w 0x1400b816304e2 0x11a006c00d00fa 0x5e002878508ea 0x1420681b1008d) (w 0x15bc00b40218fd2 0x147400086510f46 0x10fc00280890006 0x5e006807d000a)) (q (w 0x147c30985ff0289 0x10c0668391093a 0x39c43a80af085e 0x5c43387ed0f1e) (w 0x20bc2b78020802f 0x20843c48835105a 0x1474006807d002e 0x20c4a0401780c6)))) (q (q (q (w 0x2bc1c481190f2a 0x115c00f89970afa 0x14c03e85050006 0x22c412401f800a) (w 0x1e24274857d006e 0x140068003003e 0x208200fc07d002e 0x5c00f878f0046)) (q (w 0x4642d6401f80fa 0x7c3e887db15ce 0xc00680170a0a 0xe54201400d80fa) (w 0xde432783310622 0x6aa00bc003054a 0x15f200fc00d015e 0x268c0d587930912))) (q (q (w 0x10bc36b801f0f46 0x7e001800d00fa 0xf2c3e980070f49 0x1f942d680110a92) (w 0xc00f87830fc6 0x58c138858a800f 0x20943d58037017a 0x20d43c481150a92)) (q (w 0x1f400180070023 0xc1de8012800f 0x58c077800c8027 0x6200fc07d04e2) (w 0x1ec00ac18d002a 0x3400180050026 0x632006c07d000e 0xc002807b0032)))))) (q (q (q (q (w 0x7c03e8271000e 0x9c4259400d801a 0x1414001811902c6 0x5403e8007001a) (w 0x1c001800500f6 0x1134000400d80fa 0x1f8c00d82cd0fa6 0x1400687830fb6)) (q (w 0xc00880070006 0x2a4050400180fa 0x4c40078100800f 0x162a006c0010006) (w 0x58c098803b000e 0xb42003c001018e 0x53406380070016 0x341e584b119a2))) (q (q (w 0xe1a000c0010262 0x5fc18d83bb0336 0x67405e80950862 0x84a003c003054a) (w 0xa94003858306a2 0x1e00080090006 0x1400380a314b9 0x2c44127807d02de)) (q (w 0xfda003c001198e 0x5fc12881290586 0x2e0ae8255012a 0x5bc0018005000e) (w 0x34c03e800904e2 0x46638b11049e 0x1e74062829e800f 0x26143ca87850f46)))) (q (q (w 0x5c52e84430036 0x1f40b7806f000a 0x2c00380010226 0x2c4466380d3049e) (w 0x9c40b78003000a 0xe03e80010012 0x16001801d0001 0xa2423b84b504fd)) (w 0x334421786d702aa 0x1400181310002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h44 h48 h55 h59 h61 h67 h69 h76 h95 h96 h97 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546917 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4017,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),Z3339⟩,⟨⟨Z402,(R Z4120 u120 120),Z402,Z402⟩,(R u18 Z1297 18),Z2200,Z3598⟩,⟨Z671,(R Z1498 u125 125),Z2513,Z3806⟩,⟨Z917,(R u34 Z1802 34),Z2789,(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4038,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1153 u55 55),(R (R Z2061 u112 112) u120 120),Z3462⟩,⟨⟨Z472,(R Z4145 u120 120),Z472,Z472⟩,Z1344,Z2307,Z3651⟩,⟨Z725,(R u96 Z1540 96),(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨(R u67 Z962 67),Z1854,(R (R Z2935 u59 59) u61 61),(R (R Z3938 u76 76) u124 124)⟩⟩,⟨⟨⟨Z300,Z4058,Z300,Z300⟩,Z1201,Z2091,Z3517⟩,⟨⟨Z557,(R Z4161 u126 126),Z557,Z557⟩,(R (R Z1393 u95 95) u123 123),(R u48 Z2342 48),Z3719⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),Z2656,Z3873⟩,⟨(R u82 Z1012 82),(R (R Z1901 u69 69) u97 97),Z2990,Z3958⟩⟩,⟨⟨⟨Z335,(R Z4101 u126 126),Z335,Z335⟩,Z1248,(R u98 Z2148 98),Z3572⟩,⟨Z630,Z1449,(R u63 Z2396 63),Z3763⟩,⟨(R u96 Z817 96),Z1763,Z2745,Z3898⟩,⟨Z1064,(R u98 Z1948 98),(R (R Z3200 u61 61) u64 64),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4023,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u82 Z1120 82),(R u48 Z2013 48),Z3384⟩,⟨⟨(R u1 Z411 1),Z4125,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1308 18),(R (R Z2221 u111 111) u123 123),Z3610⟩,⟨Z695,Z1509,(R (R Z2539 u81 81) u97 97),Z3813⟩,⟨Z935,(R u34 Z1815 34),Z2875,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4043,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1158,Z2065,Z3467⟩,⟨⟨Z512,(R Z4149 u124 124),Z512,Z512⟩,Z1355,(R (R Z2325 u111 111) u125 125),Z3670⟩,⟨Z747,(R u63 Z1571 63),Z2630,Z3848⟩,⟨(R u18 Z972 18),Z1866,(R (R Z2960 u123 123) u125 125),Z3943⟩⟩,⟨⟨⟨Z309,Z4062,Z309,Z309⟩,(R u96 Z1213 96),(R (R Z2112 u73 73) u97 97),Z3531⟩,⟨⟨(R Z587 u44 44),(R Z4165 u124 124),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1402,Z2354,Z3733⟩,⟨(R u48 Z781 48),(R u34 (R Z1729 u2 2) 34),Z2671,Z3877⟩,⟨Z1027,(R u34 Z1910 34),(R (R Z3017 u124 124) u126 126),Z3963⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4107,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1260,(R u98 Z2157 98),Z3578⟩,⟨Z634,(R Z1469 u61 61),(R u63 Z2402 63),Z3773⟩,⟨(R u18 (R u1 Z838 1) 18),Z1777,(R Z2751 u125 125),Z3904⟩,⟨Z1076,Z1959,Z3317,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4028,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1130,Z2021,Z3417⟩,⟨⟨(R u1 Z420 1),(R Z4129 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1323 82),(R (R (R Z2275 u76 76) u112 112) u124 124),Z3632⟩,⟨Z706,(R Z1521 u32 32),(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨Z948,(R u98 Z1828 98),(R (R Z2883 u55 55) u64 64),(R Z3929 u76 76)⟩⟩,⟨⟨⟨Z262,Z4047,Z262,Z262⟩,(R (R Z1179 u95 95) u119 119),Z2074,Z3491⟩,⟨⟨Z519,Z4153,Z519,Z519⟩,(R Z1366 u59 59),Z2329,Z3683⟩,⟨Z751,(R u96 Z1644 96),(R Z2644 u123 123),Z3859⟩,⟨(R u18 Z985 18),Z1874,Z2966,Z3949⟩⟩,⟨⟨⟨Z316,Z4081,Z316,Z316⟩,(R u96 Z1225 96),Z2117,Z3540⟩,⟨Z618,Z1414,(R (R Z2378 u112 112) u126 126),Z3739⟩,⟨Z788,(R u98 Z1739 98),Z2706,Z3882⟩,⟨Z1039,Z1929,(R (R (R Z3094 u44 44) u59 59) u64 64),Z3969⟩⟩,⟨⟨⟨Z362,Z4111,Z362,Z362⟩,Z1274,(R u98 Z2163 98),Z3586⟩,⟨Z647,(R Z1473 u61 61),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3787⟩,⟨(R u18 (R Z900 u2 2) 18),(R u67 Z1781 67),Z2756,Z3910⟩,⟨(R u18 Z1087 18),(R Z1979 u55 55),Z3323,Z3997⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4032 u124 124),Z158,Z158⟩,Z1135,(R u48 Z2031 48),Z3445⟩,⟨⟨(R u1 Z426 1),Z4141,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1334 82),(R Z2297 u61 61),Z3639⟩,⟨Z721,(R u96 Z1529 96),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨Z952,(R u98 Z1840 98),Z2922,(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z288,Z4053,Z288,Z288⟩,Z1186,Z2083,Z3498⟩,⟨⟨Z528,(R Z4157 u126 126),Z528,Z528⟩,Z1381,(R u48 Z2333 48),Z3703⟩,⟨(R Z772 u111 111),(R u128 (R u96 Z1650 96) 128),Z2652,Z3863⟩,⟨(R u82 Z1007 82),Z1881,Z2977,Z3954⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4093,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1239,(R u34 Z2134 34),Z3551⟩,⟨Z622,(R u96 Z1425 96),(R u63 (R u48 Z2388 48) 63),Z3759⟩,⟨(R Z798 u32 32),Z1746,(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨Z1048,(R u98 Z1938 98),Z3196,Z3974⟩⟩,⟨⟨⟨Z395,Z4116,Z395,Z395⟩,Z1288,(R (R Z2193 u44 44) u59 59),Z3593⟩,⟨(R (R Z665 u69 69) u73 73),Z1490,Z2488,Z3800⟩,⟨(R u82 Z910 82),(R u67 Z1791 67),Z2767,(R Z3914 u120 120)⟩,⟨Z1100,Z1985,Z3328,(R Z4009 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4018,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),Z3341⟩,⟨⟨Z403,Z4121,Z403,Z403⟩,(R u18 Z1299 18),Z2211,Z3601⟩,⟨Z674,(R (R Z1499 u95 95) u125 125),Z2525,Z3808⟩,⟨Z922,(R u34 Z1803 34),(R (R Z2805 u120 120) u126 126),(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4039,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1154 u55 55),(R (R Z2062 u112 112) u120 120),Z3463⟩,⟨⟨(R Z484 u2 2),(R Z4146 u120 120),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1346,Z2309,Z3654⟩,⟨Z726,(R u63 Z1566 63),(R (R Z2619 u55 55) u59 59),Z3839⟩,⟨(R u67 Z963 67),Z1860,(R (R Z2938 u59 59) u61 61),(R (R Z3939 u76 76) u126 126)⟩⟩,⟨⟨⟨Z303,Z4059,Z303,Z303⟩,(R Z1203 u32 32),Z2093,Z3521⟩,⟨⟨(R u67 Z558 67),(R Z4162 u120 120),(R u67 Z558 67),(R u67 Z558 67)⟩,Z1394,(R u48 Z2343 48),Z3721⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),Z2664,Z3874⟩,⟨Z1023,(R (R Z1903 u69 69) u97 97),Z3001,(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z336,Z4103,Z336,Z336⟩,Z1251,(R u98 Z2151 98),Z3574⟩,⟨Z631,Z1453,(R u63 Z2398 63),Z3764⟩,⟨(R (R Z825 u76 76) u112 112),(R Z1768 u3 3),(R (R Z2747 u119 119) u125 125),Z3900⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z1949 98),(R (R Z3201 u61 61) u64 64),(R Z3979 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4024,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u82 Z1121 82),(R u48 Z2016 48),Z3385⟩,⟨⟨(R u1 Z414 1),Z4126,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),Z3612⟩,⟨Z697,Z1510,Z2541,Z3817⟩,⟨(R Z938 u3 3),(R Z1824 u44 44),Z2878,(R Z3924 u76 76)⟩⟩,⟨⟨⟨Z218,Z4044,Z218,Z218⟩,Z1161,Z2067,Z3470⟩,⟨⟨Z513,(R Z4150 u124 124),Z513,Z513⟩,Z1358,(R (R Z2326 u111 111) u125 125),Z3672⟩,⟨Z748,(R u63 Z1572 63),Z2636,Z3849⟩,⟨(R u18 Z974 18),Z1867,(R (R Z2961 u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨Z310,(R Z4063 u124 124),Z310,Z310⟩,Z1214,(R (R Z2114 u73 73) u97 97),Z3536⟩,⟨⟨(R Z588 u44 44),(R Z4166 u126 126),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1403,Z2362,Z3735⟩,⟨Z782,(R u98 Z1735 98),(R Z2697 u124 124),Z3878⟩,⟨Z1032,(R u34 Z1911 34),Z3086,Z3964⟩⟩,⟨⟨⟨Z346,Z4108,Z346,Z346⟩,Z1262,(R u98 Z2158 98),Z3579⟩,⟨Z639,(R Z1470 u61 61),(R u48 Z2450 48),Z3774⟩,⟨(R u18 (R u1 Z840 1) 18),Z1778,(R (R Z2752 u119 119) u125 125),Z3906⟩,⟨(R u18 Z1077 18),Z1962,Z3318,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4029,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1131,(R u48 Z2025 48),Z3432⟩,⟨⟨(R u1 Z421 1),Z4130,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1325 82),Z2276,Z3633⟩,⟨Z718,(R Z1526 u32 32),(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨(R u67 Z949 67),(R u98 Z1836 98),(R (R Z2884 u55 55) u64 64),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z4048 u124 124),(R Z269 u2 2),(R Z269 u2 2)⟩,(R (R Z1180 u95 95) u119 119),Z2076,Z3493⟩,⟨⟨Z522,(R Z4154 u120 120),Z522,Z522⟩,(R Z1367 u59 59),(R u48 Z2330 48),Z3684⟩,⟨Z752,(R u128 (R u96 Z1645 96) 128),(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨(R u82 Z997 82),Z1875,Z2968,Z3950⟩⟩,⟨⟨⟨Z320,Z4083,Z320,Z320⟩,(R Z1231 u120 120),(R u34 Z2122 34),Z3543⟩,⟨Z619,(R Z1415 u32 32),(R (R Z2379 u112 112) u126 126),Z3745⟩,⟨(R u48 Z790 48),(R u98 Z1740 98),Z2707,Z3883⟩,⟨Z1043,(R u98 Z1932 98),(R (R (R Z3096 u44 44) u59 59) u64 64),Z3970⟩⟩,⟨⟨⟨Z365,(R Z4112 u124 124),Z365,Z365⟩,(R (R Z1282 u73 73) u81 81),Z2166,Z3587⟩,⟨Z648,Z1478,(R (R u48 Z2459 48) u64 64),Z3789⟩,⟨(R u82 Z906 82),(R u67 Z1782 67),Z2757,Z3911⟩,⟨(R u18 Z1089 18),(R Z1982 u55 55),Z3324,Z4002⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4033 u126 126),Z159,Z159⟩,Z1137,Z2041,Z3446⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,Z1337,(R Z2299 u61 61),Z3641⟩,⟨Z722,Z1532,(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨(R u67 Z953 67),(R u98 Z1841 98),Z2932,(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z293,Z4054,Z293,Z293⟩,Z1189,Z2086,Z3500⟩,⟨⟨Z531,(R Z4158 u120 120),Z531,Z531⟩,(R (R Z1389 u95 95) u123 123),Z2337,Z3706⟩,⟨(R (R Z773 u95 95) u111 111),(R u128 (R u96 Z1651 96) 128),Z2653,Z3864⟩,⟨(R u82 Z1009 82),Z1886,Z2978,Z3955⟩⟩,⟨⟨⟨(R u67 Z332 67),(R Z4095 u120 120),(R u67 Z332 67),(R u67 Z332 67)⟩,Z1242,(R u34 Z2135 34),Z3553⟩,⟨Z625,(R (R Z1444 u76 76) u124 124),(R u63 (R u48 Z2390 48) 63),Z3760⟩,⟨Z805,Z1751,(R (R Z2726 u55 55) u61 61),(R Z3895 u76 76)⟩,⟨Z1051,(R u98 Z1942 98),Z3197,Z3975⟩⟩,⟨⟨⟨Z399,Z4117,Z399,Z399⟩,(R u18 Z1290 18),(R (R Z2195 u44 44) u59 59),Z3594⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z1495 u95 95) u125 125),Z2499,Z3801⟩,⟨(R u82 Z912 82),(R u67 Z1792 67),Z2768,Z3915⟩,⟨(R u82 Z1103 82),Z1997,Z3333,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4020,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u82 Z1115 82),(R (R Z2010 u111 111) u119 119),Z3368⟩,⟨⟨Z404,(R Z4122 u124 124),Z404,Z404⟩,(R u18 Z1303 18),(R (R Z2217 u111 111) u123 123),Z3602⟩,⟨Z681,Z1500,(R (R Z2537 u81 81) u97 97),Z3809⟩,⟨Z924,(R u34 Z1811 34),Z2871,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4040,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1155 u55 55),(R (R Z2063 u112 112) u120 120),Z3464⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u76 76),Z4147,(R (R (R Z506 u66 66) u73 73) u76 76),(R (R (R Z506 u66 66) u73 73) u76 76)⟩,Z1347,Z2320,Z3661⟩,⟨Z729,(R u63 Z1568 63),(R (R Z2620 u55 55) u59 59),Z3840⟩,⟨Z970,Z1861,Z2958,Z3940⟩⟩,⟨⟨⟨Z304,Z4060,Z304,Z304⟩,(R Z1208 u32 32),Z2096,Z3524⟩,⟨⟨(R (R Z561 u73 73) u76 76),(R (R Z4163 u120 120) u124 124),(R (R Z561 u73 73) u76 76),(R (R Z561 u73 73) u76 76)⟩,Z1397,(R u48 Z2344 48),Z3722⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),Z2665,Z3875⟩,⟨Z1025,Z1905,(R (R Z3012 u124 124) u126 126),(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4104,(R u67 Z343 67),(R u67 Z343 67)⟩,Z1256,(R u98 Z2152 98),Z3575⟩,⟨Z632,Z1455,(R u63 Z2399 63),Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1769 u3 3),(R (R Z2748 u119 119) u125 125),Z3901⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z1950 98),(R u63 Z3246 63),(R Z3980 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4026,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1126,(R u48 Z2019 48),Z3399⟩,⟨⟨(R u1 Z415 1),Z4127,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1319 82),(R (R (R Z2272 u76 76) u112 112) u124 124),Z3613⟩,⟨Z701,Z1519,(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨(R Z940 u3 3),(R u98 Z1826 98),(R (R Z2880 u55 55) u64 64),(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z249,Z4045,Z249,Z249⟩,(R Z1176 u95 95),Z2070,Z3488⟩,⟨⟨Z515,(R Z4151 u126 126),Z515,Z515⟩,(R Z1363 u59 59),(R Z2327 u125 125),Z3675⟩,⟨Z749,(R u63 Z1573 63),(R (R Z2641 u119 119) u123 123),Z3854⟩,⟨(R u18 Z981 18),Z1868,(R (R Z2964 u123 123) u125 125),Z3945⟩⟩,⟨⟨⟨Z314,(R Z4064 u126 126),Z314,Z314⟩,(R u96 Z1216 96),(R (R Z2115 u73 73) u97 97),Z3538⟩,⟨⟨(R Z590 u44 44),(R (R Z4167 u124 124) u126 126),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1404,Z2364,Z3737⟩,⟨(R u48 Z784 48),(R u98 Z1736 98),(R (R Z2699 u120 120) u124 124),Z3880⟩,⟨Z1037,(R u34 Z1916 34),(R (R (R Z3092 u44 44) u59 59) u64 64),Z3965⟩⟩,⟨⟨⟨Z353,Z4109,Z353,Z353⟩,Z1265,(R u98 Z2160 98),Z3582⟩,⟨Z643,(R Z1471 u61 61),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3784⟩,⟨(R u18 Z885 18),(R u67 Z1779 67),Z2753,Z3907⟩,⟨(R u18 Z1081 18),Z1965,Z3319,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z4030 u120 120),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1132,(R u48 Z2028 48),Z3437⟩,⟨⟨(R u1 Z423 1),(R Z4131 u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1329 82),Z2283,Z3635⟩,⟨Z719,(R u96 Z1527 96),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨Z950,(R u98 Z1837 98),(R Z2885 u64 64),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R Z273 u2 2),(R Z4049 u126 126),(R Z273 u2 2),(R Z273 u2 2)⟩,(R (R Z1181 u95 95) u119 119),Z2077,Z3495⟩,⟨⟨Z524,Z4155,Z524,Z524⟩,Z1369,(R u48 Z2331 48),Z3686⟩,⟨Z755,(R u128 (R u96 Z1647 96) 128),(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨(R u82 Z998 82),Z1877,Z2969,Z3951⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4088,(R Z322 u3 3),(R Z322 u3 3)⟩,Z1235,(R u34 Z2125 34),Z3545⟩,⟨Z620,(R Z1420 u32 32),(R (R Z2381 u112 112) u126 126),Z3756⟩,⟨(R u48 Z792 48),(R u98 Z1742 98),(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨Z1044,(R u98 Z1936 98),Z3194,Z3971⟩⟩,⟨⟨⟨Z373,(R Z4113 u126 126),Z373,Z373⟩,(R (R Z1285 u73 73) u81 81),Z2170,Z3589⟩,⟨Z654,Z1479,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3791⟩,⟨(R u82 Z907 82),Z1789,Z2761,Z3912⟩,⟨(R u18 Z1094 18),(R Z1983 u55 55),Z3325,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4034,(R u67 Z173 67),(R u67 Z173 67)⟩,Z1141,Z2044,Z3458⟩,⟨⟨Z460,Z4143,Z460,Z460⟩,Z1341,(R Z2300 u61 61),Z3642⟩,⟨Z723,Z1534,Z2594,Z3833⟩,⟨(R u67 Z960 67),Z1850,(R (R Z2933 u59 59) u61 61),(R (R Z3936 u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4055,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1192,Z2088,Z3505⟩,⟨⟨(R u67 Z555 67),Z4159,(R u67 Z555 67),(R u67 Z555 67)⟩,(R (R Z1390 u95 95) u123 123),Z2339,Z3716⟩,⟨(R (R Z774 u95 95) u111 111),(R u128 (R u96 Z1652 96) 128),Z2654,Z3866⟩,⟨(R u82 Z1010 82),Z1892,Z2984,Z3956⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4097,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1245,(R u34 Z2137 34),Z3559⟩,⟨Z627,Z1447,(R u63 (R u48 Z2392 48) 63),Z3761⟩,⟨(R u96 Z806 96),Z1752,Z2732,Z3896⟩,⟨Z1053,(R u98 Z1943 98),(R (R Z3198 u61 61) u64 64),Z3976⟩⟩,⟨⟨⟨Z400,Z4118,Z400,Z400⟩,(R u18 Z1293 18),(R Z2196 u59 59),Z3595⟩,⟨(R (R Z669 u69 69) u73 73),(R (R Z1496 u95 95) u125 125),Z2511,Z3803⟩,⟨(R u82 Z914 82),Z1799,Z2773,(R Z3916 u124 124)⟩,⟨(R u82 Z1107 82),(R (R Z2005 u111 111) u119 119),Z3335,(R Z4013 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4022,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u82 Z1119 82),Z2011,Z3380⟩,⟨⟨Z405,(R Z4123 u126 126),Z405,Z405⟩,(R u18 Z1306 18),(R (R Z2219 u111 111) u123 123),Z3603⟩,⟨Z694,Z1507,(R (R Z2538 u81 81) u97 97),Z3810⟩,⟨Z926,(R u34 Z1812 34),Z2872,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4042,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1156,Z2064,Z3465⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z4148,(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,Z1349,(R (R Z2323 u111 111) u125 125),Z3665⟩,⟨Z735,(R u63 Z1569 63),Z2623,Z3841⟩,⟨(R u18 Z971 18),Z1862,(R (R Z2959 u123 123) u125 125),Z3941⟩⟩,⟨⟨⟨Z308,(R Z4061 u120 120),Z308,Z308⟩,(R u96 Z1210 96),Z2102,Z3525⟩,⟨⟨Z571,(R (R Z4164 u120 120) u126 126),Z571,Z571⟩,Z1398,(R u48 Z2345 48),Z3724⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),Z2666,Z3876⟩,⟨Z1026,(R u34 Z1906 34),(R (R Z3013 u124 124) u126 126),Z3961⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4106,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1259,(R u98 Z2154 98),Z3577⟩,⟨Z633,Z1464,(R u63 Z2401 63),Z3767⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1770 u3 3),(R (R Z2750 u119 119) u125 125),Z3902⟩,⟨(R (R Z1074 u69 69) u81 81),Z1958,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4027,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1129,(R u48 Z2020 48),Z3412⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1322 82),(R (R (R Z2274 u76 76) u112 112) u124 124),Z3620⟩,⟨Z705,Z1520,(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨(R Z941 u3 3),(R u98 Z1827 98),(R (R Z2881 u55 55) u64 64),(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z251,(R Z4046 u120 120),Z251,Z251⟩,(R (R Z1177 u95 95) u119 119),Z2071,Z3489⟩,⟨⟨Z518,(R Z4152 u126 126),Z518,Z518⟩,(R Z1364 u59 59),(R (R Z2328 u111 111) u125 125),Z3680⟩,⟨Z750,(R Z1574 u32 32),(R (R Z2642 u119 119) u123 123),Z3858⟩,⟨(R u18 Z983 18),Z1872,Z2965,Z3947⟩⟩,⟨⟨⟨Z315,Z4079,Z315,Z315⟩,(R u96 Z1222 96),(R (R Z2116 u73 73) u97 97),Z3539⟩,⟨(R Z591 u44 44),Z1410,(R (R Z2376 u112 112) u126 126),Z3738⟩,⟨(R u48 Z786 48),(R u98 Z1737 98),Z2700,Z3881⟩,⟨Z1038,(R u34 Z1922 34),(R (R Z3093 u59 59) u64 64),Z3967⟩⟩,⟨⟨⟨Z361,(R Z4110 u120 120),Z361,Z361⟩,Z1268,(R u98 Z2161 98),Z3585⟩,⟨Z644,(R Z1472 u61 61),(R u48 (R Z2457 u44 44) 48),Z3786⟩,⟨(R u18 Z894 18),Z1780,Z2755,Z3908⟩,⟨(R u18 Z1083 18),Z1971,Z3321,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4031,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1134,(R u48 Z2029 48),Z3439⟩,⟨⟨(R u1 Z424 1),(R Z4132 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1332 82),Z2294,Z3637⟩,⟨Z720,(R u96 Z1528 96),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨(R u67 Z951 67),(R u98 Z1839 98),Z2912,(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z287,Z4051,Z287,Z287⟩,Z1182,Z2080,Z3496⟩,⟨⟨Z525,(R Z4156 u124 124),Z525,Z525⟩,Z1370,(R u48 Z2332 48),Z3697⟩,⟨Z761,(R u128 (R u96 Z1648 96) 128),Z2647,Z3862⟩,⟨(R u82 Z1000 82),Z1880,Z2972,Z3953⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4091,(R Z323 u3 3),(R Z323 u3 3)⟩,Z1236,(R u34 Z2126 34),Z3546⟩,⟨Z621,(R u96 Z1421 96),(R u63 (R u48 Z2385 48) 63),Z3758⟩,⟨(R u48 Z795 48),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨Z1046,(R u98 Z1937 98),Z3195,Z3973⟩⟩,⟨⟨⟨Z378,Z4114,Z378,Z378⟩,(R (R Z1286 u73 73) u81 81),(R (R Z2191 u44 44) u59 59),Z3591⟩,⟨Z660,Z1481,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3794⟩,⟨(R u82 Z909 82),(R u67 Z1790 67),Z2762,Z3913⟩,⟨(R u18 Z1095 18),(R Z1984 u55 55),Z3327,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4036,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1151 u55 55),(R (R Z2058 u112 112) u120 120),Z3460⟩,⟨⟨Z471,Z4144,Z471,Z471⟩,Z1342,(R Z2302 u61 61),Z3644⟩,⟨Z724,(R u96 Z1538 96),(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨Z961,Z1852,(R (R Z2934 u59 59) u61 61),(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4057,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1198,Z2089,Z3506⟩,⟨⟨(R u67 Z556 67),(R Z4160 u124 124),(R u67 Z556 67),(R u67 Z556 67)⟩,(R (R Z1392 u95 95) u123 123),(R u48 Z2341 48),Z3718⟩,⟨(R (R Z775 u95 95) u111 111),(R u96 (R Z1653 u95 95) 96),Z2655,Z3868⟩,⟨(R u82 Z1011 82),(R (R Z1900 u69 69) u97 97),Z2989,(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z334,(R Z4099 u124 124),Z334,Z334⟩,Z1247,(R u98 Z2145 98),Z3560⟩,⟨Z628,Z1448,(R u63 Z2394 63),Z3762⟩,⟨(R u96 Z811 96),Z1754,Z2736,Z3897⟩,⟨Z1058,(R u98 Z1944 98),(R (R Z3199 u61 61) u64 64),(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z401,Z4119,Z401,Z401⟩,(R u18 Z1296 18),Z2198,Z3596⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z1497 u95 95) u125 125),Z2512,Z3805⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1800 34),Z2779,(R Z3917 u126 126)⟩,⟨(R u82 Z1108 82),(R Z2006 u111 111),Z3337,(R Z4015 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
