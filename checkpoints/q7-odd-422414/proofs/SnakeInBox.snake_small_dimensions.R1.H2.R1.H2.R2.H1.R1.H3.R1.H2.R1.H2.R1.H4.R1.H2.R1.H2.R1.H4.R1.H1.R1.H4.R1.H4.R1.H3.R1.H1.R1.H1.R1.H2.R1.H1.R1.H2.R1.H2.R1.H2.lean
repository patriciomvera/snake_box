import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1581121) (lf 10469687324) (lf 1138823)) (node (lf 954862087250813074) (lf 132505178595529) (lf 1597560) (lf 954862087250813074)) (node (lf 1876149) (lf 123709823844560) (lf 1876149) (lf 1876149)) (node (lf 12550840499) (lf 4722929499901061201980) (lf 12550840499) (lf 12550840499))) (node (node (lf 13355901063) (lf 1679561) (lf 16107462768) (lf 13355901063)) (node (lf 972878684850651272) (lf 14832836821) (lf 933974) (lf 972878684850651272)) (node (lf 15637749897) (lf 4501501008774590709802) (lf 15637749897) (lf 15637749897)) (node (lf 1515687) (lf 576527829895462974) (lf 1515687) (lf 1515687))) (node (node (lf 918828891648401546) (lf 15638143177) (lf 138550143057966) (lf 918828891648401546)) (node (lf 121508719730837) (lf 119311240331416) (lf 868454) (lf 121508719730837)) (node (lf 15906250925) (lf 7449731119) (lf 15906250925) (lf 15906250925)) (node (lf 4501284810151336165402) (lf 105562780467216) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 97316511015049) (lf 4058707078566841499718) (lf 123158187999296) (lf 97316511015049)) (node (lf 53330676293661) (lf 16980353181) (lf 53330676293661) (lf 53330676293661)) (node (lf 62126769446959) (lf 139104664330421) (lf 62126769446959) (lf 62126769446959)) (node (lf 106115557187741) (lf 13087473688) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 1204363) (lf 4722659250934043246624) (lf 10469916700) (lf 1204363)) (node (lf 10268893331) (lf 132506252353737) (lf 15369617486) (lf 10268893331)) (node (lf 96218610196615) (lf 63229100089443) (lf 96218610196615) (lf 96218610196615)) (node (lf 12416622771) (lf 139104597410012) (lf 12416622771) (lf 12416622771))) (node (node (lf 92919001325703) (lf 1876173) (lf 102266258800686) (lf 92919001325703)) (node (lf 12550643867) (lf 14832803989) (lf 15033221216) (lf 12550643867)) (node (lf 102816082665643) (lf 139104396091565) (lf 102816082665643) (lf 102816082665643)) (node (lf 1466519) (lf 8658067521) (lf 1466519) (lf 1466519))) (node (node (lf 9731956871) (lf 13893214411) (lf 12482953274) (lf 9731956871)) (node (lf 990895282651873428) (lf 120960373571738) (lf 16912449638) (lf 990895282651873428)) (node (lf 4058562945784431853582) (lf 4722875450107926020144) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 102816351084699) (lf 123154966773776) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 936845489248239752) (lf 936862535504150670) (lf 131954281152576) (lf 936845489248239752)) (node (lf 53330676293649) (lf 123709890863261) (lf 53330676293649) (lf 53330676293649)) (node (lf 132503030849709) (lf 576527280542384216) (lf 132503030849709) (lf 132503030849709)) (node (lf 139100906021021) (lf 15369175064) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 1597587) (lf 12953551024) (lf 12886237248) (lf 1597587)) (node (lf 1237139) (lf 8855446076609772716176) (lf 13825359950) (lf 1237139)) (node (lf 11879653543) (lf 495453140528414790) (lf 11879653543) (lf 11879653543)) (node (lf 12685090997) (lf 1056891) (lf 12685090997) (lf 12685090997))) (node (node (lf 11476770955) (lf 56630687948871) (lf 11677646894) (lf 11476770955)) (node (lf 1269907) (lf 423386749323493398) (lf 15033368672) (lf 1269907)) (node (lf 837765199746654370) (lf 7584211047) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 66524816023577) (lf 8657969249) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 13892706443) (lf 14027432139) (lf 12483117114) (lf 13892706443)) (node (lf 1261710) (lf 1810525) (lf 16912449642) (lf 1261710)) (node (lf 96218744414351) (lf 132506990739632) (lf 96218744414351) (lf 96218744414351)) (node (lf 102816283967642) (lf 9664610320) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 14161191059) (lf 1712209) (lf 13826023502) (lf 14161191059)) (node (lf 1384611) (lf 6510338127) (lf 1384611) (lf 1384611)) (node (lf 132504104607919) (lf 8389615723) (lf 132504104607919) (lf 132504104607919)) (node (lf 139101174472877) (lf 10201481240) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 10134610055) (lf 1728707) (lf 15033720928) (lf 10134610055)) (node (lf 972861642219094152) (lf 14564368595) (lf 1876054) (lf 972861642219094152)) (node (lf 11879653513) (lf 132506789159081) (lf 11879653513) (lf 11879653513)) (node (lf 16443220149) (lf 1007679) (lf 16443220149) (lf 16443220149))) (node (node (lf 11476885643) (lf 14564270279) (lf 11677810734) (lf 11476885643)) (node (lf 12550627475) (lf 66526426882073) (lf 16108003440) (lf 12550627475)) (node (lf 12684992683) (lf 7449960527) (lf 12684992683) (lf 12684992683)) (node (lf 12416524441) (lf 85771570872336) (lf 12416524441) (lf 12416524441))) (node (node (lf 113811198697607) (lf 15906513101) (lf 138550948364346) (lf 113811198697607)) (node (lf 35736342732825) (lf 16980386013) (lf 983154) (lf 35736342732825)) (node (lf 96768768655502) (lf 549502933931933778) (lf 96768768655502) (lf 96768768655502)) (node (lf 68723570860061) (lf 10939990040) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 12013756563) (lf 62128917192721) (lf 1597542) (lf 12013756563)) (node (lf 1482921) (lf 4722803383716721393696) (lf 1482921) (lf 1482921)) (node (lf 132504104607913) (lf 8255266875) (lf 132504104607913) (lf 132504104607913)) (node (lf 9298023808193998979228) (lf 102265050841116) (lf 9298023808193998979228) (lf 9298023808193998979228))))) (node (node (node (node (lf 1204359) (lf 35738356260921) (lf 123155772080156) (lf 1204359)) (node (lf 954862087519248530) (lf 132506252353743) (lf 16913031292) (lf 954862087519248530)) (node (lf 1026919682631073954) (lf 15101296856) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 12148170899) (lf 4722929499900524331068) (lf 12148170899) (lf 12148170899))) (node (node (lf 13356032135) (lf 1745097) (lf 1335410) (lf 13356032135)) (node (lf 1269787) (lf 16443449557) (lf 983126) (lf 1269787)) (node (lf 8560118009301034123400) (lf 1941613) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1515671) (lf 8658067577) (lf 1515671) (lf 1515671))) (node (node (lf 918828892453707914) (lf 14564270217) (lf 105565599039546) (lf 918828892453707914)) (node (lf 121508719730829) (lf 14832787659) (lf 16107044966) (lf 121508719730829)) (node (lf 12684992653) (lf 1974385) (lf 12684992653) (lf 12684992653)) (node (lf 103916399648939) (lf 13087408144) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 114908697059465) (lf 4058707078566841466894) (lf 15369502784) (lf 114908697059465)) (node (lf 35736342700049) (lf 139103322218709) (lf 35736342700049) (lf 35736342700049)) (node (lf 62125695688721) (lf 138554908639412) (lf 62125695688721) (lf 62125695688721)) (node (lf 139101174472891) (lf 113259898847256) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 1335435) (lf 106115557171377) (lf 10469965852) (lf 1335435)) (node (lf 10268893319) (lf 123709085524113) (lf 13825261646) (lf 10268893319)) (node (lf 11342766215) (lf 1908965) (lf 11342766215) (lf 11342766215)) (node (lf 12685058227) (lf 139104597409980) (lf 12685058227) (lf 12685058227))) (node (node (lf 900812294115631238) (lf 1876181) (lf 105564793733166) (lf 900812294115631238)) (node (lf 1286299) (lf 16443416725) (lf 15033253984) (lf 1286299)) (node (lf 96218878664843) (lf 1080994217999302828) (lf 96218878664843) (lf 96218878664843)) (node (lf 1368215) (lf 8658034801) (lf 1368215) (lf 1368215))) (node (node (lf 11745239183) (lf 13758980235) (lf 123157785346106) (lf 11745239183)) (node (lf 990895282651873420) (lf 14765670554) (lf 16107044970) (lf 990895282651873420)) (node (lf 4058562945234340462606) (lf 4722875450107657584688) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 103366643826858) (lf 15369109520) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 10134659219) (lf 114363102478478) (lf 12885835840) (lf 10134659219)) (node (lf 1368227) (lf 139103322218653) (lf 1368227) (lf 1368227)) (node (lf 106114751783081) (lf 576527280542253112) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115557138589) (lf 10201382936) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 873787397950750854) (lf 12953518256) (lf 1597603) (lf 873787397950750854)) (node (lf 1237127) (lf 1728595) (lf 13825409102) (lf 1237127)) (node (lf 12416524455) (lf 495452590436827174) (lf 12416524455) (lf 12416524455)) (node (lf 12416622741) (lf 1056863) (lf 12416622741) (lf 12416622741))) (node (node (lf 10403045515) (lf 113812943986823) (lf 123156980039726) (lf 10403045515)) (node (lf 12550627467) (lf 1777753) (lf 138553498501216) (lf 12550627467)) (node (lf 783720904639398026) (lf 7584211023) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12953526453) (lf 8657969217) (lf 12953526453) (lf 12953526453))) (node (node (lf 113811198697611) (lf 14832738507) (lf 131953878499386) (lf 113811198697611)) (node (lf 1228942) (lf 68725987057693) (lf 16107061360) (lf 1228942)) (node (lf 792729753094504590) (lf 132506990543024) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1548349) (lf 9664659472) (lf 1548349) (lf 1548349))) (node (node (lf 10403111059) (lf 62128917192783) (lf 1597526) (lf 10403111059)) (node (lf 1417379) (lf 6376054863) (lf 1417379) (lf 1417379)) (node (lf 106114751766673) (lf 8389615675) (lf 106114751766673) (lf 106114751766673)) (node (lf 139101174472861) (lf 10201530392) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 11208351879) (lf 1646787) (lf 1876131) (lf 11208351879)) (node (lf 972878684850667668) (lf 14832804051) (lf 835670) (lf 972878684850667668)) (node (lf 15637815465) (lf 128108407095464) (lf 15637815465) (lf 15637815465)) (node (lf 12416606359) (lf 909407) (lf 12416606359) (lf 12416606359))) (node (node (lf 13624369291) (lf 14564335817) (lf 131953073193006) (lf 13624369291)) (node (lf 12550627467) (lf 66526963769369) (lf 1876082) (lf 12550627467)) (node (lf 15906218155) (lf 7449960495) (lf 15906218155) (lf 15906218155)) (node (lf 106115288703129) (lf 10939924496) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 13892968591) (lf 14027432077) (lf 13087801408) (lf 13892968591)) (node (lf 53328528777241) (lf 15101304989) (lf 16912449650) (lf 53328528777241)) (node (lf 96218677297294) (lf 549502933931933746) (lf 96218677297294) (lf 96218677297294)) (node (lf 68723839311901) (lf 95667712540696) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 14161240211) (lf 123709085573325) (lf 1597546) (lf 14161240211)) (node (lf 1876137) (lf 4722803383716721328160) (lf 1876137) (lf 1876137)) (node (lf 132504104607889) (lf 2072701) (lf 132504104607889) (lf 132504104607889)) (node (lf 4362592315) (lf 105563585773596) (lf 4362592315) (lf 4362592315))))) (node (node (node (node (lf 1335431) (lf 4722659250934311747616) (lf 15369207836) (lf 1335431)) (node (lf 1237015) (lf 132506252353741) (lf 13825130574) (lf 1237015)) (node (lf 1368103) (lf 15101296848) (lf 1368103) (lf 1368103)) (node (lf 12550824083) (lf 139104664395965) (lf 12550824083) (lf 12550824083))) (node (node (lf 7305658333200028598407) (lf 1876169) (lf 1335416) (lf 7305658333200028598407)) (node (lf 10537361555) (lf 14564368533) (lf 16912449622) (lf 10537361555)) (node (lf 1400875) (lf 68727060930667) (lf 1400875) (lf 1400875)) (node (lf 12013854871) (lf 8658067569) (lf 12013854871) (lf 12013854871))) (node (node (lf 1171471) (lf 15638012041) (lf 13087752250) (lf 1171471)) (node (lf 846763051944411276) (lf 14832722075) (lf 933990) (lf 846763051944411276)) (node (lf 15906349229) (lf 4722875450107926216784) (lf 15906349229) (lf 15906349229)) (node (lf 103916399648923) (lf 113259361976336) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 792713258540826760) (lf 114912858300559) (lf 12885737536) (lf 792713258540826760)) (node (lf 53328528744465) (lf 123709890928797) (lf 53328528744465) (lf 53328528744465)) (node (lf 62126769446929) (lf 134705476960436) (lf 62126769446929) (lf 62126769446929)) (node (lf 139100906021045) (lf 10201251864) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 1597579) (lf 106115490054320) (lf 11678277678) (lf 1597579)) (node (lf 1253527) (lf 132506252353681) (lf 13825294414) (lf 1253527)) (node (lf 11745419399) (lf 1941733) (lf 11745419399) (lf 11745419399)) (node (lf 12148170901) (lf 139104597278908) (lf 12148170901) (lf 12148170901))) (node (node (lf 900812294652502150) (lf 1026937276964864194) (lf 13087653934) (lf 900812294652502150)) (node (lf 12550643867) (lf 52232641470535) (lf 131956428636256) (lf 12550643867)) (node (lf 102815948431499) (lf 1135037413527748780) (lf 102815948431499) (lf 102815948431499)) (node (lf 101167016493206) (lf 8658034785) (lf 101167016493206) (lf 101167016493206))) (node (node (lf 13892722831) (lf 13893197963) (lf 15369453626) (lf 13892722831)) (node (lf 10403111055) (lf 14765605018) (lf 933994) (lf 10403111055)) (node (lf 97318524510351) (lf 132507057660081) (lf 97318524510351) (lf 97318524510351)) (node (lf 103366643826842) (lf 9664544784) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 10403094675) (lf 114363102445710) (lf 12885884992) (lf 10403094675)) (node (lf 1400995) (lf 9298167940976408625308) (lf 1400995) (lf 1400995)) (node (lf 132503030849705) (lf 576527279736946744) (lf 132503030849705) (lf 132503030849705)) (node (lf 139101174472885) (lf 10201415704) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 9597689991) (lf 1630403) (lf 13825761358) (lf 9597689991)) (node (lf 119307280507029) (lf 14295916691) (lf 138552290541646) (lf 119307280507029)) (node (lf 15637749927) (lf 1908841) (lf 15637749927) (lf 15637749927)) (node (lf 16443187381) (lf 1056831) (lf 16443187381) (lf 16443187381))) (node (node (lf 11476787339) (lf 109964519030918) (lf 15369355310) (lf 11476787339)) (node (lf 1269899) (lf 66526963769431) (lf 1876070) (lf 1269899)) (node (lf 837764100167843978) (lf 7584210991) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12953526441) (lf 8657838145) (lf 12953526441) (lf 12953526441))) (node (node (lf 11745222791) (lf 15906480331) (lf 12483182650) (lf 11745222791)) (node (lf 10335993998) (lf 15101305045) (lf 16107110512) (lf 10335993998)) (node (lf 96768768688294) (lf 132506722107568) (lf 96768768688294) (lf 96768768688294)) (node (lf 35738222026781) (lf 138548129792016) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 12013723795) (lf 53331750412305) (lf 15033983072) (lf 12013723795)) (node (lf 1482915) (lf 1843297) (lf 1482915) (lf 1482915)) (node (lf 132504104607917) (lf 8255332459) (lf 132504104607917) (lf 132504104607917)) (node (lf 7084401006900703232156) (lf 10940022812) (lf 7084401006900703232156) (lf 7084401006900703232156)))) (node (node (node (lf 13355835527) (lf 1679555) (lf 1335398) (lf 13355835527)) (node (lf 7969822186296669536392) (lf 16443416787) (lf 868438) (lf 7969822186296669536392)) (node (lf 12416524425) (lf 4501501009324950700106) (lf 12416524425) (lf 12416524425)) (node (lf 1515699) (lf 909375) (lf 1515699) (lf 1515699))) (node (node (lf 13624500363) (lf 15638077641) (lf 11677876270) (lf 13624500363)) (node (lf 103914386186389) (lf 123709622493337) (lf 1876088) (lf 103914386186389)) (node (lf 12685025453) (lf 7449927759) (lf 12685025453) (lf 12685025453)) (node (lf 106115288604825) (lf 95667175669776) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 7600842263877932630150) (lf 15906611405) (lf 113262583201856) (lf 7600842263877932630150)) (node (lf 35736342732817) (lf 16980353237) (lf 16912449656) (lf 35736342732817)) (node (lf 1450033) (lf 549502383035138098) (lf 1450033) (lf 1450033)) (node (lf 106115557187765) (lf 102264782405656) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 14161436819) (lf 132505178595533) (lf 16107724912) (lf 14161436819)) (node (lf 1482925) (lf 4722803383716452892704) (lf 1482925) (lf 1482925)) (node (lf 8855234388183685070992) (lf 4722929499901061333084) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 4362592303) (lf 13087506460) (lf 4362592303) (lf 4362592303))))) (node (node (node (node (lf 1597575) (lf 4722659250934311682080) (lf 10469851164) (lf 1597575)) (node (lf 10268893331) (lf 123709085556881) (lf 123159127523406) (lf 10268893331)) (node (lf 11745435815) (lf 15101264080) (lf 11745435815) (lf 11745435815)) (node (lf 837768498751226002) (lf 139104127525053) (lf 837768498751226002) (lf 837768498751226002))) (node (node (lf 92918464454791) (lf 1745101) (lf 16912769148) (lf 92918464454791)) (node (lf 10537361547) (lf 16443482325) (lf 15369764960) (lf 10537361547)) (node (lf 58827831894059) (lf 139104396091597) (lf 58827831894059) (lf 58827831894059)) (node (lf 1466535) (lf 8658067553) (lf 1466535) (lf 1466535))) (node (node (lf 9731956875) (lf 1663051) (lf 113262180548666) (lf 9731956875)) (node (lf 990878240020267148) (lf 14765670602) (lf 983142) (lf 990878240020267148)) (node (lf 1433647) (lf 4722875450107926216752) (lf 1433647) (lf 1433647)) (node (lf 103916399583387) (lf 9664380944) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 936845489248256140) (lf 114363102478534) (lf 12885770304) (lf 936845489248256140)) (node (lf 53330676293657) (lf 139103322218701) (lf 53330676293657) (lf 53330676293657)) (node (lf 106114751783085) (lf 1135041811574325428) (lf 106114751783085) (lf 106114751783085)) (node (lf 139100906021037) (lf 123155503644696) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 1335443) (lf 12953551032) (lf 12483584058) (lf 1335443)) (node (lf 10268893319) (lf 8855378520966094717072) (lf 131955220676686) (lf 10268893319)) (node (lf 783718705347707014) (lf 2007269) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 16443154611) (lf 139104060407996) (lf 16443154611) (lf 16443154611))) (node (node (lf 9597722763) (lf 1630279) (lf 113261375242286) (lf 9597722763)) (node (lf 12550627475) (lf 423386749323591750) (lf 15033319520) (lf 12550627475)) (node (lf 102816082649227) (lf 7584211051) (lf 102816082649227) (lf 102816082649227)) (node (lf 1515577) (lf 8658034753) (lf 1515577) (lf 1515577))) (node (node (lf 11745222795) (lf 927853687049044106) (lf 12483084346) (lf 11745222795)) (node (lf 1261718) (lf 14094516378) (lf 983146) (lf 1261718)) (node (lf 97318524477583) (lf 132506990739664) (lf 97318524477583) (lf 97318524477583)) (node (lf 103366643761306) (lf 131951059927056) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 12013707411) (lf 113813011087502) (lf 138551351017536) (lf 12013707411)) (node (lf 1466531) (lf 6510338135) (lf 1466531) (lf 1466531)) (node (lf 106114751783057) (lf 8389615731) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115557073053) (lf 131951596797976) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 11208302727) (lf 1663171) (lf 1335382) (lf 11208302727)) (node (lf 828746454143238280) (lf 116562394103954) (lf 15033172054) (lf 828746454143238280)) (node (lf 12416589993) (lf 66528037642343) (lf 12416589993) (lf 12416589993)) (node (lf 12685058197) (lf 1007711) (lf 12685058197) (lf 12685058197))) (node (node (lf 13624270987) (lf 14027399367) (lf 11677777966) (lf 13624270987)) (node (lf 1532059) (lf 53332287348761) (lf 1876074) (lf 1532059)) (node (lf 11879686315) (lf 7449960551) (lf 11879686315) (lf 11879686315)) (node (lf 12953526425) (lf 83572547584016) (lf 12953526425) (lf 12953526425))) (node (node (lf 13892706439) (lf 14832771277) (lf 12483231802) (lf 13892706439)) (node (lf 18143888220177) (lf 15101305037) (lf 138554572243056) (lf 18143888220177)) (node (lf 96768768688270) (lf 1085497268139327664) (lf 96768768688270) (lf 96768768688270)) (node (lf 68723839311931) (lf 85772107743256) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 14161207443) (lf 62127843434513) (lf 1876163) (lf 14161207443)) (node (lf 1417385) (lf 4722803383716721393744) (lf 1417385) (lf 1417385)) (node (lf 106114751733905) (lf 8255332411) (lf 106114751733905) (lf 106114751733905)) (node (lf 9298010295745849426076) (lf 95667980976156) (lf 9298010295745849426076) (lf 9298010295745849426076)))) (node (node (node (lf 11208417415) (lf 1745091) (lf 1335402) (lf 11208417415)) (node (lf 972878684850667656) (lf 14295916693) (lf 16107044950) (lf 972878684850667656)) (node (lf 15637881001) (lf 4501501009324950503466) (lf 15637881001) (lf 15637881001)) (node (lf 12416508055) (lf 778303) (lf 12416508055) (lf 12416508055))) (node (node (lf 86321394720907) (lf 14027399305) (lf 11677925422) (lf 86321394720907)) (node (lf 121506572230805) (lf 123709622395033) (lf 16913309820) (lf 121506572230805)) (node (lf 11879686285) (lf 7449927727) (lf 11879686285) (lf 11879686285)) (node (lf 1531963) (lf 102264245534736) (lf 1531963) (lf 1531963))) (node (node (lf 97316511015053) (lf 1695823) (lf 12885606464) (lf 97316511015053)) (node (lf 53328528777233) (lf 16980353229) (lf 53328528777233) (lf 53328528777233)) (node (lf 35737416622097) (lf 68727597867123) (lf 35737416622097) (lf 35737416622097)) (node (lf 106115557187757) (lf 105563317338136) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 7748434236364146507923) (lf 123709085573321) (lf 1597554) (lf 7748434236364146507923)) (node (lf 1876141) (lf 123709890961617) (lf 1876141) (lf 1876141)) (node (lf 1466419) (lf 4722929499901061333052) (lf 1466419) (lf 1466419)) (node (lf 4228341807) (lf 113260167282716) (lf 4228341807) (lf 4228341807))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10da26fc23b0459 0x10ea270c4c3066a 0x13862708331067e 0xe82271c31706d1) (w 0x94426f44e58662 0x8260b0820884a3 0x139e069807301a1 0xbf2274c08b01a5)) (q (w 0x10aa275c27901ca 0xcdc26144ed83fe 0x49c0a444c3865e 0x7f40fd842889df) (w 0xe8c18b836c89e3 0x13d615f830689e7 0x33a27bc283060d 0x16c06844f9811a))) (q (q (w 0x11cc20b801289f7 0x13fe0fd820689fb 0xc1a280c1790425 0x120c00945038512) (w 0x10440094505884e 0x11d4009450788b6 0x103c00945098832 0x4f40fb440f888a)) (q (w 0xb8c13f822c888b 0x142e181830705ce 0x8b4173827b0609 0x143628582bf057a) (w 0xb8e17382e30459 0x7c41c781410421 0x1446126845c8a1f 0x144e16f82490599)))) (q (q (q (w 0x14562848051090d 0x105c24280510025 0x145628a82ef08e6 0x145e17882f3092d) (w 0x16c21945158a2a 0xbbc22f4519890e 0x16c218451b88c2 0x146628c82ef090a)) (q (w 0x117428ec27b0459 0x106c009451f88c6 0x2c405a80128837 0xbcc23984170a43) (w 0x85c10c82c68a47 0xc3418783888a4b 0xd9412c83888a4f 0x23404b4529845a))) (q (q (w 0x4ac0ab452b836e 0x7c40b382108257 0x14be16f822c8a5b 0x8b2298c05b01a9) (w 0x144068453385aa 0x11040b381028a6b 0xe0229bc4bf084e 0x5ac220453986de)) (q (w 0x105c08145378a6e 0xc3c1c5453b8932 0x109c081453d861a 0x1dc1654427897e) (w 0x150602780d08a7f 0x2bc2a1c087019d 0x151e01c81ca8a8b 0x11222a4c0b701a9))))) (q (q (q (q (w 0x141a2a5c44b05de 0x13c217454d80a2 0x13c06a454f80a2 0x153422e45518166) (w 0x2cc05780128a9b 0x155605880ce8aa7 0x155e1d483a308d9 0x15661d583b308d9)) (q (w 0x8b417182850609 0x116c231846f08d2 0xe9c1d184b08ab7 0xeac1d884b08abb) (w 0x11841d6846c8abf 0xed41d784b08ac3 0x5d410845618ac2 0x304041456383e2))) (q (q (w 0x8d2060c1970552 0x1ac0604565842a 0x28404f83030183 0x1b405e80828acf) (w 0x33c15281970ad3 0x83c046852b0ace 0x9341634567836e 0xfdc0ed84408ad7)) (q (w 0x103421680128adb 0x148c058854c881b 0xaa405f80828adf 0x105400940bf80da) (w 0x63404142a988e2 0x43e075810e831b 0xd4c1a8823d0635 0xcdc19884ca882b)))) (q (q (q (w 0x41c0b5815888e3 0x12b41d684d48ae3 0x6040e5455f8abe 0x9041aa457383ba) (w 0xad421f45758476 0xd7c1b545778862 0x34a2bdc4af0af3 0x121c02d857d8346)) (q (w 0x7022bfc2ef05e6 0x100c0ec8581824e 0x28c05b80ab0896 0x344201c39f072e) (w 0x15fc21984ab0966 0xae42bd457f85de 0x6bc1c9808707ce 0xdaa2bdc2ef0962))) (q (q (w 0x15ec06745838572 0x15fc02b85150162 0xbcc17784870966 0x15ee05b81cc8a2b) (w 0xc8c19283510959 0x161628a84968aff 0xd541a882590659 0xd122c3c0fb023e)) (q (w 0x7321a2c325062e 0x76c29c4589830a 0xa4c1ac41db85a6 0x76e1c981da8b17) (w 0xbb22c6c32506f9 0x87c29282cf0156 0x87610b8219043a 0x13f405881a3019d)))))) (q (q (q (q (q (w 0x121402880570a2a 0xbb62c282f10a2a 0xd1228ac30d0659 0x15f21a2c39b0726) (w 0x6440e642ed85da 0x2dc06841898312 0x1616093814a8afb 0x7340e881390265)) (q (w 0x14402b85530b1f 0x1214224805b0aa7 0xbbc178841708e6 0x164408285848b23) (w 0xc241ad817f035a 0x128424d809106be 0x14402b84fd0946 0x127425284850a32))) (q (q (w 0xe6c1cb82f105de 0x161602282ed073e 0xab40d681050625 0xe5c1ad835902fe) (w 0x142404882ad8736 0xc24243805100ae 0x12a428b849706be 0x12cc25584b1095e)) (q (w 0x154a189c2ed0b0a 0x90c0154359830a 0x154e05884fc86b7 0x2c42c2c091019d) (w 0x9ac11b85648b27 0x165e126859584de 0x24400945998002 0x2ac068459b8126)))) (q (q (q (w 0x167e18980d08b3b 0x128c2d0c35f0701 0x2dc2a581d90942 0x129420082d30b3e) (w 0x16741cb8393092e 0x15fc1c1459f8626 0x4d40ee8103022a 0x55c10681390b32)) (q (w 0x10641cb839302b2 0x145c24384ab094e 0x168e19283828aff 0xe4c2bf8171095a) (w 0x83a2bfc4ab072e 0x14fc06a45a583a6 0x4f409a453f8162 0x7c107821302b6))) (q (q (w 0x142406880b701a6 0x16642bf82d10a7e 0xbbc20c8517090e 0xbbc25982ed0b4a) (w 0x7022bfc3130b3e 0x3522d2c39f072e 0x1422201c0930806 0x166c20180d50162)) (q (w 0xbbc24384190b32 0x12ac2bf84330a2e 0xc4c2cf82ef0966 0x4dc09a4403843a) (w 0x15fe00f80d2826f 0xab42ccc5990b35 0x12bc254835f0612 0x12ac24b84870962))))) (q (q (q (q (w 0xc4c17684190966 0x76a10ec21d0a2e 0xbbc25084a306be 0x56c09b815883b7) (w 0x2ac0ed8400826f 0x100c28d82ef094a 0x76e18980d1043a 0x4dc07580ed02b5)) (q (w 0x8761848320826f 0xb2a156c1f70419 0xb4c1c042ed816e 0x100e140822c8627) (w 0xdf22cfc05701a5 0xbbc242437d85a6 0x9e41a54487890e 0xb7429745a7862e))) (q (q (w 0x121e28b84868a5f 0x8427e82ef0a11 0xb3c03b80ce8b53 0xa8c1b245ab8162) (w 0x16be0c7838c8b5b 0xe222d8c0b90595 0x55a2d9c38f0332 0x55a2dac13b0282)) (q (w 0xe3c2dbc139027a 0x4440ab45b98b6a 0x16f601c815a8b77 0x49c18f45bf826e) (w 0x16fc2c084308b83 0x152c1c6802303a6 0x2d405b829d09fa 0x14fc16682970146)))) (q (q (q (w 0x127424c852f058e 0x8540ed839f072e 0x121c137826b046e 0x16062c084328b87) (w 0xe3401181d30b7e 0x2dc14e80130a96 0xb3414b80a3016a 0x12ac29782c70a7e)) (q (w 0x170c1778419094e 0x9bc1358215046e 0x121c0ed839f072e 0xe6c1cb821c8b87) (w 0x49c25485c3048e 0x152c25585bf0866 0x8c25780d5016e 0x106429f80130b52))) (q (q (w 0x170c10b8487049a 0x16a62e08432843b 0xcac1a685c182ae 0xe241918145026a) (w 0x76c1cd8397071a 0x170c1268249048e 0x9b425584a70832 0x17162a58487043a)) (q (w 0x8322e3c29d052d 0x4d42e045c9836a 0xe5c1918329069a 0x93412381db0736) (w 0x12ac20c84870b86 0x166401245c18a96 0x5e41a881150242 0x1052012c10303ea))))))) (q (q (q (q (q (q (w 0xe3c01280f7027a 0xb2c05584a70b82 0x15f42e283610b8e 0x14fc009821d04da) (w 0x170c10b824d0832 0x9617781db090e 0xe7c1cb85b90b01 0x4560e984ab03b6)) (q (w 0x7d4013817700c9 0x92408a80430206 0x106429f8013094e 0x170c10b8487049a) (w 0x16d42d440278a96 0x9c1c783230656 0x88c1b080250522 0x129c123839b072e))) (q (q (w 0x2ac051854b0956 0x15f42e285c70596 0x121c124821d04da 0x85c29f82ef03b6) (w 0x3f41b240258b86 0x121c2e182490656 0x6641b24027894e 0x8b41408027071e)) (q (w 0x9b42be85c5004a 0x92410b81db043a 0xbbc25384870b86 0x9416280d0804b) (w 0xa0413640258b86 0x10e1a6832a804f 0x85c24384170b31 0xe3a032c0250b86)))) (q (q (q (w 0x70418f81d30646 0x4561cf839b072e 0x9b408180430b65 0x16e40ab80230212) (w 0x49409384310b7e 0x45420b8499093a 0x28c05882c50026 0x15f42a5806501aa)) (q (w 0x934012849d082e 0x170c10b82470492 0xb2a011c1db090e 0x16ac00940258b16) (w 0x121c028841700ae 0xc82032c02308e6 0x33a08ac39b072e 0x1464093859100ea))) (q (q (w 0x2c424e84970a2e 0x14420b80570026 0x4862398023090e 0x126c24e83090941) (w 0x1941238121022a 0x74c1034065893a 0x496153838e8243 0x70610b8219059d)) (q (w 0xa4c16782470229 0x49c25783090162 0x4c0a383590a96 0x1064243805100ae) (w 0x146417784ab08ea 0x45603282f30046 0x12bc184839706b9 0x45403282ef0956))))) (q (q (q (q (w 0x10541948102822b 0x12b428d81b50366 0x5740b1815f035a 0xe6c0a58149020a) (w 0x129c02281db073e 0x49c2cd804d0792 0x4c0a383590a96 0x1064243805100ae)) (q (w 0x146417784ab08ea 0x5fc03282f30046 0x19417784a9022a 0x19614183008047) (w 0x41602b805b0819 0xdb208ac05709d1 0x2c42074149862a 0x744076858e8297))) (q (q (w 0x76e121806882ff 0xdb210ec1e30719 0x2d428342438572 0xa4616382cd00f6) (w 0x147a18fc3250691 0xc8622e845b04fe 0x8b21a4c2d70459 0x16c135434d8542)) (q (w 0x117402b854c86b3 0xd4c08d831a86bb 0xa0c1a9411b869e 0xc1416280ce8793) (w 0xb1601180d304ca 0x117a20bc2530595 0xb1422e841985e6 0xc8414a835c858b)))) (q (q (q (w 0x11d622e826704de 0xbcc22e859f0521 0x99a243c2c508be 0xbcc22e82d50642) (w 0xb14243845f0a36 0x13a616a83488957 0x9ac00e856f019d 0x12ac162841908ba)) (q (w 0x121c12b8532858b 0x118c22d82c5046e 0x14d211bc51b0956 0xc5c1a342c5816a) (w 0x1044126859a868f 0xbcc22e823708b6 0xe4c1c1441988be 0x8423a4383872e))) (q (q (w 0xbcc20c8291058e 0xa4611b851b08be 0xd741348239060d 0xb5c116823700ee) (w 0xb54190846308b6 0xbcc22e851b0522 0x9a21aec41908be 0x8629080cd0042)) (q (w 0xc84010835d059d 0x104422d829105aa 0xbcc22e851b046e 0x1472010c41908be) (w 0x16c137423784fe 0xf841ec801284d3 0x84c0c8821084df 0xe140cc836684ff)))))) (q (q (q (q (q (w 0x3c607880128523 0x342190c2890459 0x95c181435d808e 0x89c1608367860e) (w 0xc5c1a543858442 0x104603980d287b3 0x106624c82f30911 0x116e15482f309f9)) (q (w 0x11d6109813d041d 0x121e182823b0605 0xa8c1c444ab85b2 0x1234179849c8a2f) (w 0xf1c17983c48a33 0x10bc17984308a37 0x147e04982a88a3b 0x13fa290c27905f9))) (q (q (w 0xdd421c41d583aa 0x152e16c838c8a6b 0x93a20bc417059d 0x153616582c70076) (w 0xcb22b7c3af0409 0xecc1d0432d84ba 0xafc15e822c8afb 0xc8614283208b03)) (q (w 0x162e0c781990395 0x163e18b82bb06d9 0x1a403380150059 0x16462dd815a805b) (w 0x166601d803304d5 0x9b22cdc1b106d9 0x214158426d809a 0x16ae15d82f88b53)))) (q (q (q (w 0xbe22d9c27505f9 0x44408745b585a2 0x17060f9820e8b77 0xbe22e1c2310561) (w 0xdcc1d045c585a6 0x172e271843a8b8f 0x10da188c3170621 0x8c413045cb8b96)) (q (w 0x173601b80d084c3 0x76135801d04cd 0x7411a45cf8506 0x8c4157401d84ce) (w 0x174605b8428846b 0xda22e9c0d90409 0xb3a1b4c3170756 0x2dc27845d58176))) (q (q (w 0xc1415083068baf 0x176e0d8856e8bb3 0x61a037c06f0319 0xc3c1b2418781de) (w 0x4c60768130831b 0x4ca09ac0ed0269 0x86414b413381da 0xd8e1878362852f)) (q (w 0x93a195c30d0655 0x85c128424f842e 0xc6e185831a84a3 0x16b2028c0510209) (w 0xa9c1484105861e 0x10e18680428523 0x14821b2c3b109d5 0xebc27144eb8762))))) (q (q (q (q (w 0xbbe17782b089c7 0xbf2290c3b505f1 0xeb42c745ad85e2 0x14a629385288b1f) (w 0x4a075c0eb0025 0x3b400940f581ea 0x3be077801281db 0x4a079c0f30025)) (q (w 0x108c009441d883a 0x108621080128847 0x4a1fac3f50025 0x107c0094425884a) (w 0x4e1dd8012883f 0x40a002c0050205 0x3c081400b8016 0x40e2098102801f))) (q (q (w 0xa421ddc4770835 0x11dc0814291861e 0x10e12c80428207 0x108a209c4790839) (w 0x11f4210441b88fe 0xfd61fe83f4883b 0x107a1fec4810849 0xf0c009441f88f6)) (q (w 0xf0e19b83a08027 0x50407b831b06a9 0x1407744218a2a 0xe409944238016) (w 0x2403d817e884b 0x13fe0eb84fe88f3 0x92e05b824b0599 0xe822eec2490039)))) (q (q (q (w 0xce41d045df89c2 0xd540a085148bc3 0x5141954515869e 0xbc06345e3871a) (w 0x8422f2c0a701a2 0x65c04045e783de 0x33c06380cb00d6 0x3c002840c8bd3)) (q (w 0xa0c18245eb8016 0x10b421a85328bdb 0x24c048840c8a67 0x17c614e838c8bdf) (w 0x3aa2e5c35f0b95 0x14cc18145f38036 0x17de216854c8beb 0xcaa2fcc04901a5))) (q (q (w 0x172c22083890a1e 0x10ac15182b3087a 0x17d414c82cb0bae 0x14cc2168435045a) (w 0x17d61af83688b97 0xaba2e5c5cb087d 0x98421742af8526 0xe7418282710506)) (q (w 0x10c41638247086e 0x8b42e583030532 0x986299842d086a 0x172e21c83750bbd) (w 0xdd41d045df887a 0x177e13085de8bf7 0x10f421c83750bc1 0x177c2998065085e)))))))) (q (q (q (q (q (q (q (w 0xddc1d045df84c2 0x172c2f685f68bc3 0x8b413085df0532 0x10f4299842d086a) (w 0x172e192837e84c3 0x1442efc09301a5 0xb2c2b580b1081a 0x98418182990a3a)) (q (w 0x14cc2168435045a 0x83c09e817c84c3 0x77c10845338426 0x178c1c445f782ea) (w 0x17f60cc818c8bc7 0x31a2ffc1b7041d 0x5f204ac0cf012a 0x83c109813d0232))) (q (q (w 0xe3a300c567036e 0x17aa2fec3890bfa 0xa8428b45eb886a 0x5ec10845178bfa) (w 0xd4c11e83508c07 0xe2414e85fc847b 0x16361af858c8c0b 0xbf20c7c18f0319)) (q (w 0x79c099460784e6 0x7141c6460983a2 0xb3403d82968c17 0x183e19083048c1b) (w 0x11e2308c2410a29 0x184e14b847980fa 0x83c04f80c10141 0x30612782cc8143)))) (q (q (q (w 0x153414b800900f6 0x185e0d7836c8c2b 0xbea30cc17b0425 0x95c26f461b84e6) (w 0x183416342578542 0x183616c830289bf 0x1876111822704c1 0xe2a30fc0ad01a1)) (q (w 0x77c10646218652 0x99c11c801c8c47 0x89c12484de803b 0x9e406f82fa8c4b) (w 0x9ae01a826a85f7 0x17aa29cc35f0a71 0x72a313c1f103da 0xcdc21b462983c6))) (q (q (w 0x10f429a84390742 0x94e129834c8a6b 0x100a1a6c255069d 0x954210427d84fa) (w 0xd361a685148807 0xaa08dc4030235 0xc9c2fe440380c2 0x89c1954421844e)) (q (w 0x18ae16d83048bfb 0x83a316c2d90609 0xa642a6462f8c4e 0x18ce193822d0c63) (w 0x18d629a83ad087d 0xa5a31bc3a3087d 0x18cc28b463980fa 0x18ce16c8435085a))))) (q (q (q (q (w 0x10cc31b862d0881 0x10ea31dc5350c6a 0x8ec21f86330756 0x10cc31b84410c76) (w 0x17b2319c5350c6a 0x110421d863585b2 0xeb41d183ab0866 0x18ce29a8633087e)) (q (w 0x18cc1d1860d0881 0x14d421f83ad0866 0x18ce16c80648a6b 0x11c31bc0b501a1) (w 0x13ac06f83f68c77 0x18fe04680d28c7b 0x17aa320c3950af1 0x190e0c881ef036a))) (q (q (w 0xf6a322c3950a71 0xfdc02680db0c7e 0xef40bb85eb03d6 0xbdc1398279085e) (w 0x84c09e839505f2 0xb2231fc535041e 0x179401b8081053e 0x16140468019081a)) (q (w 0x7ac2ce80ab019e 0x20616882d307ee 0x34c08c80610a65 0x15dc31f4647813e) (w 0x110421d820f0102 0x6cc2f5463f8866 0x9e41de81730c93 0xe54108811705ee)))) (q (q (q (w 0x50c033464b8a6a 0x10bc0de804d0bd6 0x9c413983bd07b6 0xbe417b80df01b6) (w 0x82c0c8864307ee 0xbde29a83950c96 0x32c09f805f02f9 0x84408b80ab0b3a)) (q (w 0xb44169808107ee 0xf6a040c43b05ee 0x20421f82bb036e 0x20621984410c7e) (w 0xb32065c5b50595 0x4bc0e7413f8b6a 0x18fe15d84ea85ef 0x168a18fc32f063d))) (q (q (w 0xb9411645a386e2 0x2dc16742e985d2 0x19360af84fe8c97 0x193e058808701a9) (w 0xb1a1a4c2a10691 0x552163c2cd00f6 0x13c1274651826a 0xb3a329c0d500b6)) (q (w 0x83a32ac417049e 0x179a32bc1eb0376 0x7ac10745e782e6 0x196e1da83a08cb3) (w 0x197609e8141071d 0x31c06481430081 0x32614e818c8083 0x3ba32fc52f0595)))))) (q (q (q (q (q (w 0x105203ac0750032 0x7e2330c0f702d2 0x4da331c13d0316 0x3ac0ad4665821a) (w 0x85c134466781da 0x3740ea4669842a 0xefa0afc15f03ab 0x5d4311466b82c6)) (q (w 0x2c403b80d48cdb 0x24c04884fc8cdf 0x182630481cc8ce3 0x175414b829b0599) (w 0x9a339c24d0bab 0x17c432f40278466 0x8ce0e0822305ba 0x61a140c2810ac9))) (q (q (w 0xe942e345658316 0x17c611882628b8f 0x106a33ac2730789 0x19de25d800b000a) (w 0x19e60b581670009 0x19ee0b581670845 0x103a33ec1390269 0x19fe226800b000a)) (q (w 0x22c340c05501a5 0x150e05885428d07 0x1407680eb02a9 0x17ca342c1030016) (w 0x17ce0ab81550066 0x73a33fc00f0cfd 0x3c3424687816e 0xe2c153818c8d0b)))) (q (q (q (w 0x3c2834689871e 0x118e23180050016 0x141a345c0b90be5 0xb4c322468d80aa) (w 0x1a32347c1d90c8b 0x10ac2df868d809e 0x33c05b844303fe 0x1a460db8543011a)) (q (w 0x34c2cf805b021d 0x7fc086842a8d27 0x2dc05a84430a0e 0x193e046864f01aa) (w 0x1a3234ac2b508bd 0x193c00d810f0a86 0x193e3488113036e 0x1a4605780b30a0d))) (q (q (w 0x552276c4ed0885 0x93a34bc1170226 0x105e167841700b6 0x1982092c1250319) (w 0x15406a46618652 0x4a42db81ce8d33 0x49609283628b6f 0xd8e13a8279091d)) (q (w 0x2d405880b7081d 0x113c2d383be8d37 0xe741ca845708a6 0x1a0c34d45a783f6) (w 0x175c27c864f03f6 0xbf22ebc4f90c9e 0xe7c1ca84eb0cea 0xfdc06d83da8c9f))))) (q (q (q (q (w 0x13b627884ec8ceb 0x16ca34dc32106a9 0x10ea2d9c39f072a 0xf6c21b84330b1e) (w 0x163c229469d887e 0x13c2de80d48d3f 0xd9615d83648d43 0x103a351c5bf01a1)) (q (w 0x13c00946a5816a 0x33a353c0550096 0x7f42f546a98166 0xb4c2d546ab88c6) (w 0xf541af83d08b57 0x1abe1ca836a8d5b 0x73a320c2bb0c81 0x1ac605980d1006a))) (q (q (w 0x1ac406880750399 0xe741ca834a80eb 0x1ad60ee820e8d67 0xe341c5825d0655) (w 0x72a0cac1950d6f 0x3bc0e846b983ca 0xe7c1ca85aa8d77 0xa1c145822c8b57)) (q (w 0x6400f8158850f 0xe3e297838e8d7b 0x1a5c0ac80350269 0x44e08b811301ee) (w 0x1afe19f8161068d 0xb2a360c1e30419 0xeb426e46c3815a 0x10ca2aec55d0966)))) (q (q (q (w 0x175c04d45778aee 0x115c15c83dc8d8b 0x10fc15c84308d8f 0x17c424946c987b6) (w 0x11402d8271098e 0xae425880d3060e 0x98a365c2b3056e 0xf8c183823104e2)) (q (w 0x11402d83eb07ce 0x1b2c1f980d3056a 0x1b2e0ff86c90566 0x33c02a804f0aa5) (w 0x13c351455381a6 0x154c0d586710d9b 0x6ac36683fc8aa7 0xae436580910126))) (q (q (w 0x1b242a9839f073a 0x9ba367c1bf03fe 0x24404981ab0d9a 0x6fc2a986cf0d96) (w 0x7fc364839f073a 0xad415c83e68aa7 0xfcc15b84b087cf 0xaec1f243e787ce)) (q (w 0x6d410943f3892e 0x1172366c16b0d97 0x89c14746cf8be2 0x9a422e46d18446) (w 0x2c405a80ea8da7 0xf9c1f984a28dab 0xf401b815a87cf 0xfc415b84ae87e7))))))) (q (q (q (q (q (q (w 0x1b5e01a8154856f 0x4f40cb81190bd5 0x1b1404f820f0426 0x175c15984ed011a) (w 0x1b6e34a846c8db3 0x88c04146dd88c2 0x65c015806d017a 0x234362809f019e)) (q (w 0x84c0b5816f0d06 0xacc36c86dd041e 0x175c0ff81fb037e 0x8fc01540838aa6) (w 0x84c050816b02de 0x33c036868c813f 0x2f604680d30d8a 0x2f4183809f0605))) (q (q (w 0xc1a04fc5d70d06 0xd9c2b3822d047e 0x13b421684350c3a 0x6fc1598083013e) (w 0x154c0ff81fb072a 0x27e36b81588107 0x2f611085810a05 0x742111c0af09f9)) (q (w 0x2440c280d502a2 0xbbe11882ee82a3 0xd9e190828702f9 0x13ba281c33b0741) (w 0x50402144ef8676 0xcb6186832c8087 0x13fa129c21704a5 0xe9418f44ff8752)))) (q (q (q (w 0x108e0078422863f 0x168a29cc3a30a71 0x22c2fc4553874a 0x198607f86608b47) (w 0x186a040c0230101 0xeac35f43b18762 0x1afe292854c8c37 0x8ca2bcc3a30af1)) (q (w 0xe8c1d042338456 0x88611085dc8d8b 0x8222eec5250c29 0x40c211420983fa) (w 0xbc617883b08847 0x1b121d8c3a90c99 0xecc104461586de 0x1936226867e8413))) (q (q (w 0x19fe227833708a1 0x4da188c3310621 0x1a142f5401f803e 0xd541a9830b028a) (w 0x84413f81b50d8b 0x1b5e13881ff0426 0xe540d7836d087d 0x91e123831c86db)) (q (w 0x15c4083804f0ca1 0x6cc0f6820c863b 0x4d218ec31d0d0a 0x55c01e85718276) (w 0x15c2328c05b06b2 0x8322b8c155013e 0x1a1236cc6850366 0x141a36ec1b50366))))) (q (q (q (q (w 0x19a36fc00d0022 0x55c09d81350062 0x41c18d40318096 0xc1a033c1bf09da) (w 0x9d423080670482 0x15c422e80310782 0x9c41aa83530ca2 0x1b5c0fd81bf09da)) (q (w 0x11402d86ce8063 0xe7c1ce807b01aa 0x119404881bf09da 0x352033c1fb08be) (w 0xc403380b1082e 0x24400481bf09da 0x8c42d480d480cf 0x117c2328083073e))) (q (q (w 0x56408685070072 0x13b4033868d02ae 0x9a203dc1fb037e 0x117209ac3590502) (w 0x141c01e813500f6 0x1a340ac8157021a 0x7ec0df84ed00ce 0x1ee1cf82b080cf)) (q (w 0xbf209dc1b50c91 0xe5410985d70cea 0x19c0188083073e 0x842018c43303fe) (w 0xd42134c2130c86 0x19a13ac30b061a 0x8f418d428184fe 0xc6e0a2823d86a2)))) (q (q (q (w 0x84413a82810d0a 0xa0603386cb00ce 0x1b141c2828904c1 0x84413f85d7036a) (w 0x19c0ff83950426 0xa0413480310502 0x1052018c06703fe 0x15940d64067820e)) (q (w 0xc4a134c0030032 0x117a140c399072a 0x2942c243138be2 0x105636f86d486a3) (w 0x16a220bc2730b59 0x1b7c0774461873e 0x5640ab810d0072 0x10522b2c0790d1a))) (q (q (w 0x7ec0df84ed021a 0x15c630b81ac882b 0xe542328317082a 0x11a42b2846d0106) (w 0x7ec0df84ed0062 0x141c01c85f2882b 0x105404980910dbe 0x10560fd81bf09da)) (q (w 0x1ec11782310da5 0x141c0ab803d08ca 0x24c048845f0d1a 0x6fc2768083010a) (w 0x105406a822f83f6 0xe7418984648acb 0x14c422e8277073e 0xf040fd81bf09da)))))) (q (q (q (q (q (w 0x8bc2b280450096 0x6fc23484ed082a 0x3b2117c03103f6 0x1541dd43138122) (w 0x8c415444158dba 0x21404886710562 0x8bc33e820c8563 0x159604f81bf02aa)) (q (w 0x10522d4c5b307a5 0x84406781390162 0x55404f85650346 0x170a20ac22f02b2) (w 0xc5c26e4565873e 0x84c11745ad8992 0xff42c7826e8b67 0x34c019841d0826))) (q (q (w 0xb0418345c3819e 0xe1410d821f051e 0xcc025850901d6 0x1a4c2e180cf01a6) (w 0x4340d785d70aaa 0x16cc0cf8031020e 0x2c429840eb882a 0xc4040822e833f)) (q (w 0xa3e07581ff06f6 0x121c16885530871 0x175c0e9838504c2 0xe5414782130422) (w 0x3ac018843b045e 0x7c409d403183fe 0xc422082130422 0xc60ff80eb045e)))) (q (q (q (w 0x189c075c13b041d 0xdb2117c17702e6 0x183a130c1ff0106 0xe0421a82d10a4a) (w 0x74c21e843f06be 0x1874317820f0882 0x4ec0bc8399072a 0x7ec215803102ea)) (q (w 0x1a3c21f428f83fe 0xfdc3178441087a 0x4ec0bc85eb0cb2 0x7ec215803102ea) (w 0x4ee0ff828f0866 0x982147c057004d 0x1aca130c43f062e 0x1a721b6c03102ba))) (q (q (w 0xe060ff81af0bae 0xef41c085c10c79 0xe7c2198081045e 0x7ec21580310106) (w 0x8be0ff813b0876 0x7b418284870a51 0x1721c0c42d05b2 0x17a40288269005e)) (q (w 0x2ac2ce85670b0a 0x5dc08c811105b6 0xbe09e85eb03ee 0xc1421e82d10a71) (w 0x10fc01780f906ce 0x74c09e83810882 0x9842168435041e 0x4ec21d822f0c3a))))) (q (q (q (q (w 0x10ac0df8031072a 0xbe0ff843703f6 0x4ee04880930ccd 0x7fe02d866901a6) (w 0x34c27380930025 0x34c273851e845f 0x6ac2de426183fe 0xbc02780d301a2)) (q (w 0x8bc13b826086cf 0x9dc2c98012845f 0x1e40d981ac84c3 0x2441c0c585001e) (w 0x98424482a9077b 0x7fc1178055029e 0x5ac0b3816f06ce 0x141a0ffc031005e))) (q (q (w 0x34a117c68d0cca 0x67c22e42618096 0x24413083c104ee 0x6fc1b381ff045e) (w 0x1a8a0cfc02f03f6 0x133a0ffc0d30356 0x16b418f84c1062e 0x5741ce83950696)) (q (w 0x6b2117c19f0062 0x15402d814f0562 0xc4041839f009e 0x7b411742b1805e) (w 0xf64236422f841e 0xe741ca822f08ca 0x67c018815d03f6 0xd2e0078666845f)))) (q (q (q (w 0x5ac08186790016 0xac4209436782ce 0x2c211800f06ce 0x5ac0b3822f0cf2) (w 0x12f2117c031005e 0xe5411784b507b2 0x67c018815d073a 0xac603c81ac845f)) (q (w 0x1a340a780910b0a 0x7ec0df822f03fe 0xdb20ffc02f0062 0x3c209422f833e) (w 0x5ac0b386790016 0x104c1ec83fc86db 0xc40ae839d072a 0xbc0d186a1033e))) (q (q (w 0x68c34081ff0342 0xdb20cfc1ff005e 0x68625a84650366 0x7fc0d08317045d) (w 0x68e0fd8031005e 0x11b40b381b3001d 0x45c0cf81a3097a 0xbc01881fb03fe)) (q (w 0x2c00783fc833f 0x6cc0d1c4bd000a 0x12920ffc11702ce 0x1ea117c4a106be) (w 0x119422f82310106 0x21406a407b83f6 0x4d422e807b80f6 0x7ec0cf8469005e))))))))) (q (q (q (q (q (q (q (q (w 0x4ec03d8510826b 0x1b7c017813501aa 0x2c4333407b83f6 0x1ec0fd86df005e) (w 0x1fa03dc07b016a 0x64c11880b1055e 0x60c22e81ad08be 0x1a3402d814f0122)) (q (w 0x1194041839f00f6 0x11a40b6816908c6 0x7ec018802f033e 0x4340df813680f7) (w 0x1ec01780550002 0x1fe2a0802e80f7 0x1540a783bd0839 0x5ac0b3807f01a2))) (q (q (w 0xbc03d81710972 0x107203fc19f0062 0x1540a780cd0702 0x5c425c816b02ce) (w 0x1fc058841c8107 0xc4017819f02e2 0x6fc041866500f6 0x67c018802f00f6)) (q (w 0xbe03f80b500fe 0x732018c2bb0d5d 0x77407e8573084a 0x1fe0bc85c880f7) (w 0xfdc21986450881 0xca409286208107 0x4d615c8564824b 0x12f425d835f097d)))) (q (q (q (w 0x14141af8676826f 0x14005800f07fa 0x6042114137826e 0x60e0b38622829f) (w 0x64e1e882770921 0x67e26b835f09a5 0x7600e821504cd 0x6fe1cf839505f5)) (q (w 0x6b20fdc0bb03a1 0x3f40ca42af8216 0x1a242fe818c832b 0x4340ad42fb8d6e) (w 0xe7e03981d08703 0xef617d81410d11 0x2821ecc2b906d1 0xfde10983030232))) (q (q (w 0xc941d2835f06fd 0x10960f281cc882b 0x10ce05a85cd059d 0x10e6048809304dd) (w 0xfa4005800f04dd 0x107a1f4c3e9000a 0x12dc007800b000a 0x3c00280ec89cf)) (q (w 0x2c00282a88a23 0x130228fc489001e 0x10a22a9c33f0676 0x13ba214c535005e) (w 0xbe425744ef805e 0x1596011839106ea 0x1afa128c25109bd 0x9d434245738532))))) (q (q (q (q (w 0xddc1ba84508b5b 0x16f61d683a08b67 0x2c00780050a11 0x37c06d83b68b87) (w 0x173600580128b93 0x104a2e1c4a70b85 0x12d4005800f000a 0x17c60f6820e8bd3)) (q (w 0x171a2f9c00f0ced 0x18c01545c7805e 0xebc26a4063847e 0x5cc108423f8766) (w 0x8c419e82628bfb 0x42608481588c2f 0x1d60548075019d 0x34230fc04b0c3d))) (q (q (w 0x8bc1bf46218096 0xdfe19785c6845f 0xe82313c0a706b9 0xb94143462f805e) (w 0x13f231ec3070606 0x150c27e40398072 0xe2321c055009e 0xe603981570d7a)) (q (w 0x14ea322c3370939 0x84410981ef037a 0x9ec11046498cae 0x5ac0b3853a8443) (w 0x342324c6490cae 0x148e34185230c86 0xd6a321c5810605 0x65c04d8097002e)))) (q (q (q (w 0x191424d40178322 0x96612c85808137 0x3421adc3770c5d 0xa1a01cc0d30072) (w 0x19161818305057a 0x8b21e1c3c30939 0x9761a9857504ba 0x127a1a9c2d50641)) (q (w 0xf2619183250792 0x33a281c02f0a05 0xa3418245758156 0xc0c12c85168ca3) (w 0xd5212cc2d9060a 0x19c0aa46658506 0x26c2f084a080cf 0x8c04dc449005e))) (q (q (w 0x125e22f8497076a 0x126a2f0c02f09c9 0xea41b9802f0786 0xf0e22f8449094a) (w 0x160403282d10705 0x11cc24c82210792 0x88429184848443 0x8140ae81b107ca)) (q (w 0xea424b802f09fe 0x117c22484a503ae 0x81624e83c30946 0x81424f8325045d) (w 0x75c1d48373093a 0x128c22f8449094a 0x97418342058862 0xf1c14683050bb2)))))) (q (q (q (q (q (w 0x13fc1d8849f02ba 0xdcc2398499082a 0x814250849d03ae 0x117c24b84a50946) (w 0xebc04d42058892 0xc0a04dc45f0946 0x81424b82d90a2e 0x194123801c8443)) (q (w 0xa6418140658506 0xc24032854d0bba 0xe6c2398327093a 0xb641108323072e) (w 0x26c24d84a1092e 0x12c01c4065840a 0xd1c0ae8165078e 0x117c24d8065093e))) (q (q (w 0x128c04d839b0726 0x126a01cc2210646 0x88419184a30c36 0x10c422f8065093e) (w 0xa1c27a40398072 0x36406e83e5078e 0xb5416b8401045a 0x196239849905b6)) (q (w 0xf1c06e80ab0801 0x11cc24c864509f2 0x179433885748137 0xb0406c82a50802) (w 0x26c01c420587ca 0xc0c102845f092e 0xe422f8497090e 0xe422f849700ca)))) (q (q (q (w 0x3e400b81ac8073 0x11c426040178316 0x198c0e740658986 0x81619d85fa8137) (w 0x1332029c0530b21 0x56a110c37106de 0x1642c8422f80b2 0x97603283a0848f)) (q (w 0xd8c1e28273079d 0x6fe16981be8647 0xc9e1ef81fd07b5 0x40e081800b0a21) (w 0x12421b1c5530741 0x17ca1c1c48d06ea 0xdd425b439b8976 0x13641ba84ce8763))) (q (q (w 0x10340fe85068787 0x1be155806e878b 0x1092155c3750b79 0x17321e3c00b029e) (w 0xfd21e4c005001e 0xf3e0058005001e 0x2c002800f0839 0x100627683a087cb)) (q (w 0x16cc22a83790999 0xbec0bc8422881b 0x127220ac1e30a7a 0x1342238c4a106ea) (w 0xde4246448586ea 0xde42674497888e 0x140c326449988ae 0x58c1ea449b89ce))))) (q (q (q (q (w 0x3e407e817c82c7 0xf56335845282fb 0xdce1bb837309b5 0xdcc22c836f08a9) (w 0xdce19a841c86df 0x11a2106c1750419 0xf921bbc3ef01ce 0xaec22b43e58972)) (q (w 0x53c08186288577 0xf2c1e4449d8a7a 0xf5c07283b88793 0x36c1e743b98b92) (w 0x7c42fe43cb87d2 0xaee15d83dc894b 0xe6a261c1b50a01 0x36c20244ff8c2a))) (q (q (w 0x139a1e5c3cb07d2 0x121426d45018a06 0x12161d082218442 0x1b0c0e682330c71) (w 0x68a056c0ad05c2 0x134a119c42709fe 0x135227fc4d70c2a 0x115c26e84cf06fe)) (q (w 0x1ee0c0807a86ff 0x83227fc4ff09a9 0x7b42d7420d83e2 0x115c34f844e8a07) (w 0x140e28181868a23 0x148e32b81ef07c9 0xab22a6c36f0741 0xab607c80f702ee)))) (q (q (q (w 0x40a1e7c405079d 0x19b40a7862900f6 0x115a2bac1e30a7a 0xf7422c83f90b56) (w 0x18bc32645ab805e 0x84c0f781790b5f 0x16f61b78659041e 0x16ac2e4c5530a99)) (q (w 0x16ae2a985bd0772 0xefc22b836508a5 0x15321b2c02f07ba 0x16ac1b2814709c2) (w 0x16ae04985f886cb 0xff41f385f50825 0x189c20d841d0a0a 0x16ac17a861906a2))) (q (q (w 0xb4c29c45bd86ca 0x106c28283f507fa 0x103c28283f503b2 0x6b4048863b05a7) (w 0x43c0b981f70316 0x16f4156820f0426 0x5ce0a383650b56 0x61c0d6801b0b75)) (q (w 0x34c1a886570426 0x5c222418b811a 0x2340c5820f0426 0x43c15882d2802f) (w 0x5c2d1818b055a 0x23406780d30066 0xf7200bc14702e6 0xbc30a410f8a22))))))) (q (q (q (q (q (q (w 0xff4207850502e7 0x190422b418b8836 0xbc1ee845908aa 0xac61b9818a855b) (w 0x6bc0db82ad0b91 0x540314017802e 0xb4e046843880c7 0x185a1b2c4b506d9)) (q (w 0x6440ca436d85e6 0x6e00d8268832b 0xfda05ec21b0179 0xe9c1be4269837a) (w 0xd1e1d5834686e7 0x542092c0fd0249 0xeb41b54151815e 0x2b60f480ac86d7))) (q (q (w 0xd1a05ec2250179 0xdc2ea42258662 0xf3c1928372868f 0x139c1f28427026e) (w 0x24c18943738442 0xa6c11380c08627 0x160a060c655052e 0xfbc26a849f033e)) (q (w 0x14142c6841a8537 0xdf61fe841f083a 0x641a383130d75 0x70406880cf0b0a) (w 0x5e00b83a7816e 0x50409984150395 0x8440f1807b0d12 0x5c0a381e30d62)))) (q (q (q (w 0x144c19586048283 0xb4416582fd0646 0xabc078432385f2 0x2c41688525030e) (w 0xabe07c82f9016a 0xb44049852501e1 0xbe405a80b1055e 0x84c0a081770646)) (q (w 0x16bc00b820f03e2 0x51c2708141081a 0x5c10781f103da 0xf9c0468646855f) (w 0x140a191c2130566 0x33c0d6806d017e 0x4641dc852b011a 0x84c2e081770222))) (q (q (w 0xabc2d7820f03da 0x83c0f681f10646 0x504206801705ea 0x4a157c14709c2) (w 0x3c005800504f2 0xb44287852707ca 0x16ba13cc2f905fa 0x103413c83b9894a)) (q (w 0xbd41f3814709c2 0xefc07283dc84f3 0xee4270840d0c5e 0x6d40d981b704f2) (w 0x51c20684e1055e 0xd6a13cc141002e 0x5e424d42af866a 0x83c106821303da))))) (q (q (q (q (w 0x6cc2b1849a841b 0x9e4206820d036a 0xc8a00bc141002e 0x1b2a0a0c3e7036e) (w 0x6cc2f8420d82ee 0x896192822484f3 0x12b4258814106d1 0x12c425784b306be)) (q (w 0x50600b81470952 0x170c191c1b30d69 0xd6a192c4c30bee 0xc9422584a9067e) (w 0x50400b84af002e 0xc1c2ec82c08283 0x87c2f280f0864b 0xc0c24382c1054a))) (q (q (w 0x61c0d6809305b6 0x5f408881f706a2 0x83c1098533027a 0x51c1d381410c02) (w 0x5ce0b983d48223 0x11420bec62f08b1 0x5f42e3844f044a 0x58a0bec14709c2)) (q (w 0xdbc1bf817d02e6 0x18040a384e10536 0x6bc1d381470282 0x18bc22a41118222) (w 0xdbc0a384e10222 0x1841094111874e 0x2340db856701a6 0x18ec2c982b080c3)))) (q (q (q (w 0x44608883a70b56 0xaa0b1c36f0b5d 0x159c069801500c2 0xae261808d017a) (w 0x6e049801b01a5 0xb0415285e500b9 0xc1418184870506 0x3d202ec59d05b6)) (q (w 0xc9414b821b0866 0xdc16440618bb2 0x3d40b9c0b501a2 0xc0c1608299043e) (w 0x120429c847e82fb 0xb4416a83210906 0x404030828902fa 0x4f40bd805d03ee))) (q (q (w 0x83c109801b03a6 0x6e2c9802b028e 0x1760b1833b09cd 0x1740ba831b0421) (w 0x130c1d3801b0366 0x58a00dc1410222 0x7740d1405d836a 0x7741cd406183be)) (q (w 0x944182411183be 0xabc22541418692 0x5f600b84af095a 0xc1418180430a2d) (w 0x78c109817d05b2 0xe320bec01b041e 0xb640c3c303020a 0x9e41de821083ef)))))) (q (q (q (q (q (w 0xd6c326421b8036 0x78c0f8821f8736 0x5f40da84e10436 0x5f600d8279028e) (w 0x158c00b81f70b85 0x140200bc2790986 0x5c0f1864d081a 0x9e40be85630986)) (q (w 0x76c01640178036 0xb64287401b860e 0x5f616c8526805b 0xfa20edc18501dd) (w 0x112a018c1370062 0xbc22983bf09d6 0x13542f084c68437 0xd7c1ec425188ae))) (q (q (w 0x1104218843707b6 0xa6e21e843b087e 0x11642298225089d 0x17d2157c62f08a2) (w 0x1154229844f0d8e 0xe84017844908b2 0xe82158c0650442 0xf3c09b84270502)) (q (w 0x74c0ee81df0b86 0xfe2140c0650442 0x114c22583bf037e 0xa041d0802f08b2) (w 0xf920dfc0650442 0x139c09b84270b96 0x8840e981dd03be 0x7740ef85ea8503)))) (q (q (q (w 0xab422542c98852 0xcdc26242ad805e 0xcdc264431b899a 0x20c29a432589a2) (w 0xc42e14083887a 0x6cc0ff80650466 0x59c0b5820f035e 0x8ca19fc16b0502)) (q (w 0x170c0d180650062 0x84c0ef81af036a 0xc619f827f0422 0x5ac0ee83730b85) (w 0x6dc109820f0306 0xf92018c0810062 0x6841f3853709e6 0x6cc08b81ff02ce))) (q (q (w 0x83c10885ff035e 0x204100803103c2 0xcc41f24031802e 0x8040d981a102c6) (w 0x83a0b1c16702d6 0x5bc0b58163037e 0x60e1b7825c82df 0x84c0d781b7055a)) (q (w 0xda41b2416f82de 0x7ac1f281a3026e 0x5bc1f38163041e 0xda20b1c16702d6) (w 0x68c09b8365056a 0x192432b85230b86 0x5ac0b381630bfe 0x12d4342413782de))))) (q (q (q (q (w 0x6d402e83e50662 0x9fc108821303de 0x204018816f026e 0x5c14d4031802e) (w 0x14ec15c84f280bb 0x68429b83e907ca 0x83c0d781b303fe 0xa040b3816b0402)) (q (w 0x17600b805d02d6 0xb2413482bf0281 0x5c21684350c3a 0xc60db820f0062) (w 0x5741b2822509cd 0x4f40ee816b07ca 0x14dc018816b00c2 0x1740db820f03ba))) (q (q (w 0x6d41404031802e 0xc601882110426 0x5741b78065055d 0x178422b405d8062) (w 0x1741284061898e 0x94202ec03106de 0x6dc018836f0562 0x3aa018c05d0426)) (q (w 0x9fc2d6405d8592 0x176261805d02e2 0x10a40a2813900cd 0x3fc0ba85f70422) (w 0xc600b803100ba 0xf74225863f077d 0x19e19c848a80bb 0x6bc0db824307b5)))) (q (q (q (w 0x1ec17d83bd0c46 0x10fc21d831703c6 0xc400b8431086e 0x84419183bc80f7) (w 0x12740d985748103 0x1ec0f1807f024a 0x78c040407b8062 0x198436c40818062)) (q (w 0x1ec040807f02e2 0x1ee01881e30a7a 0x5e03d80170851 0x14ec0d182b50b85) (w 0x14b4366821e80ff 0x5c032807b04f2 0x9d418e40818062 0x20400b81710cc2))) (q (q (w 0x40a00bc03100f6 0x17422940318252 0x41c04f405d88ae 0x2cc313809a80f7) (w 0x9bc0d882088103 0x9ba04dc507083a 0x16c2075c5070362 0x13ac1e041258b6a)) (q (w 0x1a7209bc1fd08d2 0xbd409b842b0362 0x17141fd4137864e 0x15b4041414188de) (w 0x4dc313814103fa 0x11c1e0408385ea 0x20c07280e701a2 0x20e1e283270166)))))))) (q (q (q (q (q (q (q (w 0x50623785f508d5 0xf9c04184e10909 0xf02041c01705ea 0x2e40bf416381ca) (w 0x1dc092416f8012 0x20c0c2816e824b 0x5be05785848107 0x5d612680b50599)) (q (w 0x506232814108d1 0x20c27084ed0a99 0x9343274083802e 0x4a0d0c0b70baa) (w 0xf9c0d0801389d6 0x6c41b541a185ea 0x684234819f07de 0x68617a83e7002e))) (q (q (w 0x7440d2808102a5 0x4ec02580d5025e 0x12c05b81c101aa 0x20604180170342) (w 0x61404881510359 0x1ab4275819e82a3 0x6bc06a804b06d6 0x2040a88091015e)) (q (w 0x20604182f507ce 0x54e34680e90d4d 0x1a440cfc0e704dd 0x5bc0a980d10166) (w 0x20403284848343 0x20604180170342 0xfe431383510315 0xe7422c805d0b8a)))) (q (q (q (w 0x20417a83e7005e 0x176040836f04ba 0x20e22180e707b9 0x39c1d0833107d5) (w 0xddc041802f0282 0x5c040836f00ba 0xf1202ec2f507ce 0x20604686a90a8a)) (q (w 0x104c282835f09c5 0x5442a885070836 0x50604085d7011a 0x62e0a885510839) (w 0x2040a085d7011a 0x34a0a0c01700ba 0x15da0a9c08d02a6 0x69617a86db03fa))) (q (q (w 0x6d623481fd0875 0x2340a8855109f9 0x50415a81a5036f 0x50602e80170bae) (w 0xe820d2c1210399 0x50603282210282 0x10020dfc54502a5 0x5041b7801709c2)) (q (w 0xefc0b285a683bb 0x114c0b2c08d04c2 0x7740c1802f0886 0x17600b805d0282) (w 0xf120a0c2d10a41 0x1172023c3c1008e 0x244177809b058a 0x60e22f8465010a))))) (q (q (q (q (w 0x354026860708b9 0x5c21581370306 0x3442c28046826f 0x1a44193813701ca) (w 0x5c34884f9002e 0xc9a023c0170d2a 0x10dc18b80170b36 0x5c040804703fa)) (q (w 0xbd402381fd0aee 0x73c0f383c6808f 0x4de05985408103 0x104a0c1c6690ccd) (w 0x3ae13780eb0b1e 0x3aa0eec0af019d 0x4a075c13702de 0x2340a8855104c2))) (q (q (w 0x6da009c0eb0bae 0xbd415a83e70bae 0x6860df81a081d7 0x7ea009c0eb0026) (w 0x4c02340eb825e 0x6c40874013802e 0x86a023c02f07ba 0xbd4023808d04c2)) (q (w 0xbc009844309da 0x59415d4047802e 0x2941fc410f805e 0x20c07084f902a6) (w 0x13b4221810f008e 0x4e01780170026 0x11e04881370839 0x11c2a881dd0839)))) (q (q (q (w 0x11a422981fd0876 0x4e00b802f0026 0x119a023c4e508c9 0x11e235804706ea) (w 0x20e0c280b90c11 0x4b41e3410f8012 0x5c02340818102 0x19cc1f140478026)) (q (w 0x8240d880090c0e 0x4b602380130a6a 0x4b404d81850349 0x14d40238161002e) (w 0x2e404d412d8026 0x14d400b812d0176 0x26e17a83e70026 0xf5c1f081e900e9))) (q (q (w 0x17404d80e101ce 0x105c1c14075808e 0x13842ea824d0afa 0x26e00480470026) (w 0x73c0e6818501d9 0x704090c121025b 0x14d402381610136 0x35204dc0b70026)) (q (w 0x6960048165868e 0x6920dbc3b10975 0x4820d2c075011a 0x5840d284fd0022) (w 0xad40098535008e 0x2ec11141218136 0x26e04d82b50242 0xfd203ac4f900e9)))))) (q (q (q (q (q (w 0x1d405980af0152 0x11e023809b01c2 0x14d426982050995 0x132a023c0470026) (w 0x2e420e407586ea 0xe2054c0bb0137 0x93409f4121856a 0xf7a09fc273092e)) (q (w 0x58627c835d02c6 0x11c270840d0741 0x13e413740478026 0x23406d83de82c7) (w 0xcc05380d307f6 0x29c04683d6834b 0xcc41558466837f 0x27a0eec46508d6))) (q (q (w 0x73c0e9820702ba 0x6dc0408107025e 0x5c0ee80650742 0x48409f82fc813f) (w 0x5c04f80650742 0x2d4023801300ba 0x19400983a0813f 0x3bc07681d0827f)) (q (w 0xde420f41cf8382 0x77e0e781dd881e 0x7ae233837508d5 0xad40c281250ae1) (w 0x11c40db8103020e 0x4b40e8842503ce 0x1034081c011030a 0xdd42624125862e)))) (q (q (q (w 0x77c09281ef8982 0x27c023805d027e 0x1194032865a80bb 0x4e00b801309ca) (w 0x1032092c0b703b9 0x17400981250172 0xb84165405d813e 0x141c0738162813f)) (q (w 0x38407383d6824b 0x240a981a5014e 0x16142a081dc82c7 0x141c0a9819e83bb) (w 0x6840ee81630162 0x11c00b805d0026 0x4fc03a84d28027 0x7f427240138026))) (q (q (w 0x5c23684d5087e 0x124a023c013098e 0x23412683e705de 0x154425185d5010a) (w 0x4c263800905ea 0x12c2d4405d808e 0x14c406a83e70926 0xbd40a880910bae)) (q (w 0xcc402e83fd0742 0x11c00984d5098e 0x14c2023c01304a2 0xf0c023405d8122) (w 0x18405d80478026 0xff2030c01309aa 0x11c0098061015e 0xff2030c01304a2))))) (q (q (q (q (w 0x4c03ac0af0166 0x4c0308499008e 0xd4431383fc808f 0x384074840b07a6) (w 0x5c009846d008e 0x119419b84668027 0x18601e826a808f 0x4fe2098337083d)) (q (w 0xe82044c0890359 0x5b403d4153864a 0x58e10186ae80f7 0x4b401e80090ba9) (w 0x4b20cfc1c10d0e 0xd8c214412d85ee 0x68600b83a709da 0x110c01780470741))) (q (q (w 0xd7c0b185a0808f 0x58c168802482c7 0x1164228835f0612 0x96017844f08aa) (w 0x145412282410139 0xa54038822d04fa 0x93420f807180ee 0x12dc1f6848d0492)) (q (w 0x4fa0b1c337067a 0x122c124824d00e2 0x12d426083eb0672 0x6c416582cd02c6) (w 0xbe42b782d1035e 0x7041d0867f03ae 0x11c0128153004a 0x48400b8013074e)))) (q (q (q (w 0x32a012c3a7002e 0xfcc2074047856a 0x108432980770356 0xbc02385b5059a) (w 0x6840128039056a 0xe841d380170026 0x93402e813e804b 0xcdc19e848d008f)) (q (w 0x11c245405d859a 0xb3402e84c10672 0xad42da80250342 0x9600b83a70072) (w 0x92023c0670981 0x6140e7405d8442 0xdd41f840678c12 0xad4238407187da))) (q (q (w 0xb2c0f5814100ef 0x11c2065c025002e 0x1dc1c18293046a 0x32c033824d03de) (w 0x1de012805d059a 0x17403384790ba9 0x103406580770586 0x1ec0404067804a)) (q (w 0xc540b6835480ef 0x40c14a800f04fa 0x108403b81cf049e 0x7940a082cb059a) (w 0x7ac238812d056a 0x70400b840d036e 0x19c02e8661004a 0xbc0a540258026))))))) (q (q (q (q (q (q (w 0x19e05b802480bb 0x11c19b833d0919 0x2d402e83a0808f 0x176033840d004a) (w 0xee01d80330b29 0x11c01d80b1027d 0xeda012c05d004a 0x2341ae80e901ce)) (q (w 0x1614067812502c2 0x38407381be8077 0x17601981a501a6 0xfd2033c06d0131) (w 0x17428380ab01c2 0x9400b85930076 0xee1c9815e804b 0x1540ac815d03a9))) (q (q (w 0xffc01d851d021a 0x8401c82f3088e 0x862d5851b0726 0x83c24a81b303ed) (w 0x169401181d303b2 0xe622383ff024e 0x57410881d30b49 0xbcc224812709de)) (q (w 0x15428e85190072 0x2ac01080d3008a 0x24c06780930146 0x86049859f074e) (w 0x5640ad81170061 0xe602d81828063 0xee1b3812b0015 0x17600480bb0ba9)))) (q (q (q (w 0xb3c16682d5052d 0xacc2fa406d8046 0x85410b826680ef 0x32e18483108147) (w 0x3f40a281050a95 0x137a073c2d90a2e 0xcac074c22704aa 0x8c16c851701ce)) (q (w 0x39e01182d90606 0xff420980770835 0x842c98505083a 0x104a03bc17501ce) (w 0x10741fe841f068a 0x99429f41038a0a 0xc041388103058e 0x84011817500ee))) (q (q (w 0xe4c1be407781ce 0x9340364103872e 0x842c98103016a 0x1de03b82d101ce) (w 0x842c9863708b5 0xdc03640e780ee 0x164c22d80b501ce 0xd32036c0770042)) (q (w 0x8a03bc11b0616 0xd3205ac06d0c6a 0x13dc00e80770482 0x8c14180b5003b) (w 0xc341a7407780da 0xc1401140b58616 0x116c14b843281cf 0x8407382d50b26))))) (q (q (q (q (w 0x116a073c0770046 0x742081c00d0022 0x48606a811b8352 0xa642c9817308b5) (w 0xc0c01182d50042 0x40c073832105aa 0x8c03680210832 0x1664166402180ee)) (q (w 0x13a41824023849a 0x1de059841c80db 0x190a073c05701a9 0x40e144828509d2) (w 0x135a092c0210741 0x1352093c3ab0746 0x171a095c3a3074a 0x8417c413f8042))) (q (q (w 0x51614583068283 0x11a2093c12709b9 0x123a0a5c559047e 0x68a0a9c4930756) (w 0x11ba0afc5c3075a 0x5862ab84dd075e 0x422093c12b024d 0x4bc076410982da)) (q (w 0x58e01082fc8257 0x14d20b9c02104c5 0x842fd41758042 0x686010857c8307) (w 0x5a0d2c02109fd 0x8401240178042 0x4e0108012804b 0x13a200cc0190701)))) (q (q (q (w 0x86182847f0976 0x3dc08b832d06ad 0x18ec024841a822f 0x6ae17884ae8093) (w 0x58a0d9c2db0811 0x2341f8416384e2 0x70619a8124837f 0x6fa0e7c3410249)) (q (w 0x6fe31383d101ca 0x21e04580870835 0x3941e880490b39 0x2440df808707e2) (w 0xf4431d80868117 0x102406d80df07e2 0x5dc1cd408b8116 0x6f40dd839a81b7))) (q (q (w 0x5de04580ce81cb 0x37c1e880b10091 0x5dc06980ab0812 0x294024408b8116) (w 0x84a052c0d3019e 0x36e2f3865901b6 0x17e02f820b0189 0xa3432880c300d1)) (q (w 0x134c09f845480d3 0x136c08e806903c2 0x84413f81f30736 0x1244035834100be) (w 0x12c0268049087a 0x12606d85e7019a 0x1672026c3ab0249 0x22c25780a50092)))))) (q (q (q (q (w 0x22c31584ae8093 0x1a6361836e80bf 0xa942f280ab0081 0x22c25783850582) (w 0x8ec25d847f04ae 0x84a020c04900be 0x12ba024c179022e 0x104181808b05b6)) (q (w 0x1362020c08b095e 0x1ae00b805f8756 0x47c024838706ad 0x50c00d40498426) (w 0x180c13f80490736 0x134c0bd828d0ca2 0x102406b83d100d6 0x22c25783f10082))) (q (q (w 0x12bc05e80208037 0x12ec081801b0116 0x6c04584af08fe 0x134c02684d88043) (w 0x6c2eb80210083 0x124419981248093 0x6c26c83ab0bae 0x19a026c02109a6)) (q (w 0x45413d841b0b02 0x11fc25d8063009a 0x34c06780330036 0x4441b7808b095e) (w 0x1242026c1f101ee 0xcd4199817506b2 0x13d418282530092 0x22c25784bb060e)))) (q (q (w 0x6c2eb802109a6 0x4440f8836f009a 0x2fc04c404981ee 0xc7c266404d8606) (w 0x95c0c384d309b6 0x12ec1388063009a 0x33c07b80fd08fe 0x12bc069801b02ba)) (w 0x26c0210116 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,131950388969569),(11,1581184),(12,96218677174407),(13,106113073561633),(14,1135039612349710543),(15,6862977008377401524359),(16,132504104091681),(17,120960239394955),(18,73675869986913),(19,1085481323139809415),(21,132506252222617),(22,139103321989293),(23,516155),(24,68915671633582329186009230),(28,932341339932147846),(29,68915892971990466314748043),(32,1080930988429525054),(33,15906513073),(35,1687663),(36,58337644498926768776691745),(38,517517274028858364732172550177),(40,113809252540462),(41,932341341543014539),(46,13557522571),(47,8657977457),(48,114363102224523),(49,114910240563337),(50,1966191),(52,1135028066470568059),(54,1026944424058880194),(55,134702188167317),(56,10201554968),(58,102814740168824),(59,8855279413732853203056),(61,132502896582795),(63,1008905284121591897),(64,9335079424827686338699),(65,1139513521740079242),(67,84122774093938),(68,828760199112368275),(69,7651205153),(74,8117544759873340907660),(77,8855279413732316332144),(79,139102315061402),(80,8154433764214355206280),(81,13960339651),(84,1080966725309087856),(86,16980074653),(90,16175112400),(96,113260033622154),(100,16443400372),(101,4464630041924447559750),(114,869296444452053106),(115,113809789468807),(116,15906603213),(117,102816284008587),(118,873792345753075846),(119,873796743799586950),(120,873791246241448070),(121,873793445264703622),(122,873797843311214726),(130,16443449524),(132,1085463728806281351),(135,139100771696787),(137,102266997956777),(141,102815746965655),(144,102815746965646),(146,70376932360254),(147,16913399937),(149,7158178969948368552070),(150,7158183480145334190214),(152,102266259734699),(153,95669055742090),(154,36573806464478319221088278),(155,12550791307),(157,873794545111908490),(160,576514084792107040),(162,123709555286161),(164,1049409090042396728),(165,16107700353),(167,1026923531391565992),(168,102816686661779),(169,131955220815950),(175,1008905284121591937),(176,16913006721),(177,941322697374892064),(178,842257802781147275),(183,1532051),(185,495439944778039310),(186,11677450286),(190,16980418785),(191,842270998531358858),(193,576523981604872254),(196,102816753819802),(197,72542449087919866625704048),(198,16443408564),(199,16443408563),(201,927820695726858321),(202,139104328556725),(207,103366643630214),(208,549501284328677438),(209,98967590600824),(210,1135039055009792062),(213,8264654817507980992544),(217,123709890117660),(218,1080969475363045439),(219,1876091),(224,576527830096527407),(231,576527827814826031),(237,873801144060690566),(245,12885909568),(262,12953395345),(270,1139544860908855483),(272,2064507),(279,932341341542989959),(283,8412728724089973891266),(286,132506990280872),(291,932341341543014535),(293,120960037904523),(295,113263389532298),(300,1139536065151385753),(304,11745280145),(308,1013428676367556761),(310,114363102445713),(316,16980123829),(318,8892357580805304344770),(319,12953493680),(323,8412728724089973784721),(327,132505044328583),(328,16443482301),(340,927821796849270862),(347,1008889887065841751),(354,1695883),(355,14765605011),(361,10134568984),(369,9335079445721964413122),(372,8412728729037172129949),(374,14765670587),(381,1139542659738009772),(393,106664104747146),(397,933999),(399,563012083009585200),(419,842257802512687243),(421,4624869764775942602002249773301894),(425,8892357587952935248066),(438,463918595744325646),(449,13825433678),(450,15101173912),(455,9335115476166841483452),(461,98967590600818),(463,842270998262898835),(477,125903880405126),(484,810742502202146832),(485,54408008319310178454085665),(487,810742502202245148),(498,1080962878159519856),(510,80273610948728),(513,7379494858986439647366),(518,1523835),(519,837749804301860922),(520,10403078286),(521,80273610948710),(525,80273610948722),(526,1080944184179867760),(527,80273610948714),(528,139104395952333),(529,1026919683100868776),(530,1139513522210095258),(531,1135006073687965820),(560,680091928083611711),(561,864790096045736000),(568,1007702),(570,12953518253),(572,116011027513491),(579,15101296841),(590,76471679380617293550944424),(594,139101174341777),(597,16980385993),(609,16174817449),(627,98967590600810),(628,1026944424931295426),(632,102266258858047),(634,123709018415257),(636,1261721),(637,13892968602),(638,80273610948694),(643,864771402066083904),(644,1008886590141939808),(645,9335079445721628926146),(646,9335079445721024839833),(655,927840490828922958),(658,1802435),(659,16980418780),(660,76472675612895760893886644),(662,139101174358189),(663,1139536064882999490),(664,113811198787734),(670,16980418748),(672,11745312907),(673,1253523),(674,12550611091),(675,846779546229497995),(676,12550586510),(679,78624410157102),(680,102816082477195),(681,909359),(682,1228947),(685,68009899673635630839889984),(686,16913268865),(687,16107962497),(688,15033958529),(689,139104395731117),(690,8264695346606092517408),(692,954867036932235413),(693,120960373612683),(697,990911229328998604),(700,563016481593032760),(701,12617998514),(703,11208343687),(704,8412728726838417309849),(706,1261715),(707,9298244482376448442537),(708,103366643630227),(709,134702725243050),(712,96218677321870),(715,113808984072326),(721,10268844167),(728,120960373448851),(729,12483256435),(731,842269349196808334),(732,1139531663749259406),(735,837765749099683982),(737,1008905284121591904),(743,1085491219147604103),(744,95667913965614),(745,38688024583653881836445721),(747,12416393279),(749,4464404833902377828377),(750,120960507822284),(751,1163399),(753,1139544862251253964),(756,98967590600806),(758,132506252443855),(759,95667646185518),(773,9335151500564941398171),(774,16980386008),(775,8892357587952868163778),(776,9298244499970782232777),(777,116562394046638),(783,102816082534545),(784,11745312913),(786,14765646029),(790,16980386000),(792,8117544790663156564162),(793,1139543211977146575),(794,139104395993295),(797,1187979),(798,8412728726287990104209),(802,8412728728487013326993),(805,14094516411),(808,132506252443793),(810,115462546604170),(814,139102986313901),(815,9335079437474217869466),(818,1085495068646301872),(819,7158124910807975280774),(820,13893132463),(823,14161174670),(829,564559297937638673671957897362),(832,11745280135),(835,12617998506),(837,7158178970498392998043),(840,864793943195304000),(843,101716571013289),(844,96217603424391),(845,72846340947976033335263408),(850,837754752641056826),(852,12550586507),(853,7084360467906450227263),(860,1139513522210095274),(863,120960373604556),(864,1139516821147680944),(868,95667712892974),(872,1080981022584717456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x84402684f500d9 0x12bc23f84bb0092 0xea024c01b0116 0xcd419981750a9e) (w 0x88201dc0f701fa 0x12bc23f84bb04b2 0xec092801b0116 0x13641d58049010e)) (q (w 0x134c00d84bb0bae 0x6a010c4750042 0x18c050403b811a 0x126181830704d2) (w 0x65c04b80150805 0x15a404b40158736 0xaf400a80f90232 0x34c0678049057e))) (q (q (w 0x394109820f0076 0x6c04584af0042 0x12bc06e81b2802b 0xf4400a846b0116) (w 0x106a010c63b0037 0x168c01080870aaa 0x12ec322401b8036 0x6c04584af08fe)) (q (w 0x102412d80948043 0x160401083d101ba 0x6c181847f0976 0x54235808b095e) (w 0x6c04584af060a 0xf4406e84090156 0x6e00a846b0042 0x7f422a861f0879)))) (q (q (q (w 0x10240928021805e 0xfc407183d101b2 0x5423583a90036 0xd0413684908077) (w 0xa1c0a282390076 0x11fc25d82e505d2 0x38c1e8808b095e 0x6c1f880d90812)) (q (w 0xea024c01508d6 0x12432884d3066a 0x38c1e8808b095e 0x54235801b07e2) (w 0x134c1d981c08077 0xec26d82eb0ca2 0xf4404584af0042 0xfc406c840901c6))) (q (q (w 0xee00a846b0036 0x1884039801f0835 0x5d402582610c3e 0x36420480210076) (w 0x6c1f880e307a2 0x6ca00fc01508d6 0x11ac00d83f101b2 0x8604584af002a)) (q (w 0xee01f80a7018d 0x7c03480ab013d 0xa1c15282990076 0x102431e8021060a) (w 0xfc407180d907a2 0x12bc00a846b0036 0x5623f84bb0116 0x11aa00dc1fd0341))))) (q (q (q (q (w 0xbc0fe8455043a 0x494176840c803f 0x7c14c84d9075e 0xa8415184cd0676) (w 0x8616c81aa803f 0x1ae201dc3ad09b1 0xfe25d839b029e 0x5ca024c185073d)) (q (w 0x69c117404d84ee 0x7e2031c18501de 0x6740e8406785b6 0x16dc2c8800a80d3) (w 0xdc02e406b825e 0x2441a3850680db 0xbc22180930d22 0x110c049869101a2))) (q (q (w 0x15c0604073805e 0x6141a380ee80af 0x2dc0cf813903a2 0x15e02b80d4810f) (w 0x110c05b8073019d 0x141a54073805e 0xed42e140058016 0x40407d80ff08c6)) (q (w 0x1584319814a8017 0xa0c005408b82c2 0x8ec182400b816a 0x22e045816105b2) (w 0x2360d183af08c5 0x1582045c08b0ac1 0x22c005852f0bda 0x2e0a5821702c2)))) (q (q (q (w 0x3cc07880f50119 0x173c0518023058e 0x52c2b0828305b2 0x141a005c1610016) (w 0x172011c3fd075e 0x8a01ec133007a 0x1e003800d0022 0xa1417f800b0d7d)) (q (w 0x12f4307400b8ac2 0xdec2ad83af000e 0xbfc1a1828902c2 0xa6400540078ac2) (w 0xb9c2104007800e 0x158400383048017 0x52c2b0816105b2 0x1c3068160800f))) (q (q (w 0xf409840078ac2 0x8e0038124801b 0x18c201ec33b0249 0x184202ec22d09d2) (w 0x804011408b8512 0xf940c8818a811b 0x2a204ac10d020e 0x21c06a4097821a)) (q (w 0x43423e8095012e 0x43423e812c810f 0x1e403b4095810e 0x4a40e5810d012a) (w 0x151c04d4079810e 0x41c25c8079029e 0x1e60868095010e 0x21e0ad8033068d)))))) (q (q (q (q (q (w 0x55434b813d07c9 0x33a04ac0790322 0x56a04ac095038e 0x6140e1841d00aa) (w 0x154403c8095035a 0x107204bc687012b 0x15440c281c90d32 0x15e40ca84d68133)) (q (w 0x2a415c80550062 0x175c1f781cd09aa 0x25c04c81ad035e 0x1e426984b9093e) (w 0x6743604031812a 0x61433d8017024e 0x26623e84b90302 0x134c26580650305))) (q (q (w 0x26604c80070062 0x2540d2819505f5 0x6b404b812900ca 0xc603c80310132) (w 0x56c00c80330839 0x43403b40198062 0xc402481d10032 0x640d480308033)) (q (w 0x11f409783128033 0x3ba00cc0190062 0x1642018c24f048e 0x8f2018c031006e) (w 0x502019c0f70652 0xe8c26c4037856a 0x1960b484228093 0x3bc10b82190c95)))) (q (q (q (w 0x1ca03bc093030a 0x6c21e407983fa 0x34200dc4d308d6 0x1dc0c280b3068e) (w 0x16c20884fa80ef 0x25e01785d0812b 0x33c048805101a1 0x5a028c42f012e)) (q (w 0x14404bc079072a 0x4ec049859680a3 0x34a04cc05b0cd2 0x266028809900b6) (w 0x2640178549088d 0x1540b782a88137 0xbc04c84470136 0x153c2a4409b80a2))) (q (q (w 0x111c02881470136 0x111a04dc02f0132 0x244154802f026e 0x264028809b0126) (w 0x68a04cc12500a3 0x9e425283e50756 0x18b204dc127041a 0x178c093409f846e)) (q (w 0x27c11382a30542 0x49c2af84810a16 0x178a050c3ab01f6 0xe14082809f0542) (w 0x11f428680f90a16 0x3ec093855f0142 0xf9204fc01702a6 0x49c2af8279005a))))) (q (q (q (q (w 0xeac01681a28143 0x49c2af82790142 0x136a016c09f002e 0xa0c00e40498092) (w 0x7601680170aba 0x57a04fc55d002d 0x286261856304f2 0x18d4016801d002e)) (q (w 0x147a00ec02d003a 0xb4261856304f2 0xe8c249402d803a 0x740168495002e) (w 0xb614180b4803b 0x28e06c84f907d9 0x9a052c2df0c49 0x73405c841b00b2))) (q (q (w 0x6340c7822d0332 0xa742ee402788fe 0x15ea053c4210d7e 0x10341538291031e) (w 0x162a053c221014e 0x63413e802700c2 0x424002402788fe 0x15ac20d80590b72)) (q (w 0x9c1b0829d0b62 0x9a002c47f0842 0x29c00282a705be 0x162068221036e) (w 0x562013c1c70d15 0x1ec083824f00b6 0x5b40138421059a 0x141c681e70736)))) (q (q (q (w 0x9e206847f0442 0x9c0f280050719 0x1282002c40d0442 0xb642578015006e) (w 0xe4426c800505a2 0x2dc06040058442 0x9e0018001081a 0xa7c037860b0cbd)) (q (w 0x8b4297801f013a 0x23c0d681230632 0x7e23f81b90052 0x12ba014c3910291) (w 0xa4332835502c6 0x29400f80710362 0x2b4006803f004e 0xe4400b803303d6))) (q (q (w 0x140ba8221036e 0xfa013c40d0732 0x9c019810b001a 0x9e20680050442) (w 0xfc005810b003d 0xae400684af07e2 0xcc0f580ad056a 0xe4401380170942)) (q (w 0x140ba8221036e 0x2e26c840d0732 0x106a00fc27106d9 0x2dc23c811b02ca) (w 0x12bc00682d905da 0x5400580250066 0x884206839109b2 0x46c067400b800a))))))) (q (q (q (q (q (q (w 0x103405b865d001a 0x2e002800b0442 0x184c000828f0ca9 0x103405b8391004a) (w 0x6dc297800509b2 0xb6425782dd08fe 0x106a002c2210016 0x24c02b400b8176)) (q (w 0x103405b80030002 0xe041841a8003 0x1400083910025 0x92c06485e28027) (w 0x4c25782d90596 0x2ec04080f9000a 0x40a38003036e 0x2a001c221081a))) (q (q (w 0xb44010400b8172 0xb32009c01509a6 0xe0c009824b0062 0x4bc04081d100a6) (w 0x11fc0db82210012 0x5d4000800b000a 0xe20683990006 0x1f421282950319)) (q (w 0x2c001841b0596 0x2620682210002 0x242f180e90711 0xada002c0050442) (w 0x5426685650a8a 0x88416c82d10836 0x4001800508e2 0x176c0384003881a)))) (q (q (q (w 0x74c1cc808f000b 0x103411081e303d6 0x260018375099e 0x240d681c500ad) (w 0x43c23d80f10216 0xc1ba81e709ce 0x26206822103ca 0x78c0f580b70145)) (q (w 0xdd411081e9080e 0x482005c40d0006 0x2c00480bb068e 0x103408781e7001a) (w 0x174c03840098442 0xe4400481af0372 0x78c0f581d30732 0x101c0f281e709ce))) (q (q (w 0xdd4206822103d2 0x61404440098006 0x70c03180c0801b 0x3c404781ad038a) (w 0x4e08381b9001a 0x34009812f010d 0x24083847b0372 0xc1ba81e709ce)) (q (w 0x14206822103ca 0x7ac0e983990016 0x133c206822103c6 0x352002c00306ea) (w 0x2e02a80098126 0x142bd400d816e 0x2ec0cf4013881a 0x4c0c28001083e))))) (q (q (q (q (w 0x140018375081a 0xe04d80068003 0x1a002c3330099 0xeb401240138142) (w 0x8629e838e802b 0x67a012c13500a1 0x2cc0354027816e 0x4c2af4029809e)) (q (w 0xc1a009c09f002e 0x5c09380130116 0x12fc018c22d06a6 0xe8c24182d705aa) (w 0x4c00b82d9024e 0x12f424080308067 0x49c16b82d50066 0xc6009801705b2))) (q (q (w 0xc0c00e825f00b9 0x183c11384870067 0x12f40188017024e 0xca01bc0130902) (w 0x12fc241802b070a 0xc424380370746 0xae0098017024e 0x149c30782850ae5)) (q (w 0x14a2019c62d0a4a 0x121c01980030da2 0x97c316830304f2 0xac2928017003a) (w 0x1272001c0310026 0x5b4032401383c6 0x7617081f4802f 0x32a015c0010249)))) (q (q (q (w 0x15420940318462 0x154406780d3015e 0xbc2278079086e 0xfe04980e6806f) (w 0x3442a08055081d 0x14e02a85de809b 0x492026c5850099 0xdb425040578092)) (q (w 0x12c2488193098a 0x9a02cc04500b6 0x16406a40098012 0x11fc00d80eb0626) (w 0x7441a1839d0732 0x6e001802f08aa 0x9e02a804f0835 0x61401380770a91))) (q (q (w 0xbc22a8079087a 0x115200dc0030036 0x6c02cc02f016e 0x5342c3839a8037) (w 0x54433781390312 0x3ac32a80c103a2 0x134c028825f0af6 0xc03c843d0036)) (q (w 0xd5202ec02f08aa 0x1140d6811f003e 0xe6c06a816d020e 0x74401481e70626) (w 0x131402e8425039a 0x1284028847f0976 0xbc22a801b09a6 0x2dc0018079087a)))))) (q (q (q (q (q (w 0x55a00fc02f08aa 0x9c00b80090386 0x115425d81850302 0x134c02c801f005e) (w 0x25c21e40098036 0xec09240098012 0x40048124802f 0x5e00b84ae8037)) (q (w 0x7e004803b0055 0x73a013c0090079 0x401d843d0012 0xae02480268053) (w 0xb6418180330081 0x41a080570012 0x10f412f8029095e 0x17c01340298012))) (q (q (w 0x5a013c4cd0002 0x400484cd0676 0x5c31a802a802f 0x1334000802709a6) (w 0x5e21e80290922 0x23200fc31b003d 0x7b401040278012 0x134c1cd831f09b6)) (q (w 0x11ac0b8816b02ce 0x11fc0ae8043004e 0x9c42668001002e 0x78c089839a8043) (w 0x84c13f82110a5a 0x40048057002e 0x400480230042 0x12ec1718056802f)))) (q (q (q (w 0x7c257800908fe 0x12bc00b83050002 0x12ac0244009803e 0x7c25780090036) (w 0xc00340098636 0x1d200bc125000f 0x16141fe401b80aa 0x6e02a804f0036)) (q (w 0x26200fc06d0181 0x1c0a04021800e 0x13c0b78508800f 0x97c010402380aa) (w 0xf2406f83ce8043 0xa605886a4804f 0x12da015c32f096d 0x109c00b803386e2))) (q (q (w 0x40407f80fb0077 0xcc213402b8056 0xce08080ff01f6 0x122400b8339096d) (w 0xcc01584b9005a 0x1774033812c8057 0x2dc00186ab001a 0xbc028844d04be)) (q (w 0x3fc07d81010056 0x5f423b822b0452 0x18ec2d183ba8057 0x4041e580270a86) (w 0x7cc25380ff01f6 0xac186830f0716 0x1e03f8006804f 0x129c07f80fb0202))))) (q (q (q (q (w 0x149c16880270056 0xe2c07f8101003a 0x76293830d061e 0x38429382d1000d) (w 0xc3c1c581e9080a 0x118c01584a7061a 0x40407d801d0026 0xcdc25b400781fe)) (q (w 0x40407d80ff0bd2 0x3ec003803a8027 0x1e009810101fe 0x1aac25e800d0029) (w 0x1c017844d0006 0x3ec080802b094e 0x4010400781fe 0x3e003800e801b))) (q (q (w 0x114a003c0070d35 0xbc00181b50032 0x13402980288027 0xc03984f1005e) (w 0x6200ec6a90033 0x118421840218a92 0x8c400e800300f2 0x14400180790862)) (q (w 0x6405984f90d92 0x760018079086e 0x97c05b801f0a91 0x17bc013c01900a2) (w 0x5bc0018079003a 0x544013401d8032 0x1952013c01d0032 0x4bc06040298432)))) (q (q (q (w 0x544028825f0236 0x2dc0138019003a 0x2dc00c401d8032 0x742005c00b004f) (w 0x84048819b0256 0x2c23980270032 0xc00e80790862 0x13c2c284fc8043)) (q (w 0x10c400580270042 0x3b2010c00300f2 0x9c028825f0052 0x1600280508053) (w 0x1e00c80070045 0x4c00280310799 0x8c432a8295000e 0x114010805104be))) (q (q (w 0x6c00a80110096 0x624007811f0016 0xdc00e80270032 0xc0a680290122) (w 0x6409781290016 0x941fe40038012 0x21404882d30826 0x2c097800301aa)) (q (w 0xe01080270032 0x7a002c02701a1 0x97c09981390b12 0x640018005006a) (w 0x9c0348051004e 0x5c001c01d0032 0xe0018174800b 0xe2003c5b30009)))))))) (q (q (q (w 0x16c04a85bf0afe 0x16c001400b89f6 0x463338002801f 0xa009c6690005) (w 0x4ec00140158a62 0x660a3817e802f 0xa00dc6810005 0x52001c2c50016)) (q (w 0xb1400b80110162 0x32005c013001e 0x6a001c0030aa6 0x11c003400d8126) (w 0x2dc001c0090006 0x2600c8002800f 0xa007c64b0005 0x11c002400383b6))) (q (w 0x3400580018002 0xb140018008800b 0x401f8001000a 0xe10c8001800e) (w 0xc00782170001 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h79 h80 h91 h95 h109 h111 h117 h123 h125 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u82 := Z884
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z1606,(R Z3950 u107 107),(R u65 Z24 65)⟩,⟨(R Z509 u66 66),Z2043,(R Z4100 u124 124),(R Z509 u66 66)⟩,⟨(R u82 Z914 82),(R (R Z2482 u111 111) u128 128),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u91 Z1262 91),(R Z3200 u190 190),(R u91 Z1262 91),(R u91 Z1262 91)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1735 98),Z4010,(R u65 Z129 65)⟩,⟨(R Z617 u80 80),(R u98 Z2154 98),(R (R Z4121 u107 107) u121 121),(R Z617 u80 80)⟩,⟨(R u82 Z1012 82),(R Z2726 u181 181),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u123 (R u91 Z1376 91) 123),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u123 (R u91 Z1376 91) 123),(R u123 (R u91 Z1376 91) 123)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1839 98),Z4033,(R Z296 u66 66)⟩,⟨Z716,(R (R Z2273 u107 107) u124 124),(R (R Z4153 u115 115) u117 117),Z716⟩,⟨(R u82 Z1115 82),(R u63 Z2826 63),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1471 u157 157),Z3903,(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨Z385,(R Z1979 u167 167),Z4070,Z385⟩,⟨Z793,(R u109 Z2365 109),Z793,Z793⟩,⟨Z1191,Z3010,Z1191,Z1191⟩,⟨Z1529,Z3927,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1631 u160 160),(R Z3958 u121 121),(R u65 Z28 65)⟩,⟨(R u91 Z541 91),Z2054,Z4107,(R u91 Z541 91)⟩,⟨Z949,Z2499,Z949,Z949⟩,⟨(R u82 Z1316 82),(R (R Z3224 u125 125) u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z175,(R u98 Z1740 98),Z4018,Z175⟩,⟨(R u79 Z647 79),(R u98 Z2161 98),(R Z4135 u115 115),(R u79 Z647 79)⟩,⟨Z1051,Z2794,Z1051,Z1051⟩,⟨(R u123 (R u91 Z1383 91) 123),(R u63 Z3268 63),(R u123 (R u91 Z1383 91) 123),(R u123 (R u91 Z1383 91) 123)⟩⟩,⟨⟨(R u79 Z331 79),(R u109 Z1880 109),(R Z4054 u107 107),(R u79 Z331 79)⟩,⟨(R Z720 u80 80),(R (R u109 Z2324 109) u111 111),(R Z4157 u115 115),(R Z720 u80 80)⟩,⟨(R Z1153 u151 151),(R Z2883 u184 184),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨Z1490,Z3909,Z1490,Z1490⟩⟩,⟨⟨(R Z405 u80 80),(R Z2006 u111 111),Z4075,(R Z405 u80 80)⟩,⟨Z797,Z2370,Z797,Z797⟩,⟨Z1212,(R (R Z3092 u59 59) u188 188),Z1212,Z1212⟩,⟨Z1536,Z3933,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1656 u80 80) u95 95) u128 128),Z3988,(R u65 Z32 65)⟩,⟨(R u91 (R u79 Z550 79) 91),Z2063,(R Z4111 u121 121),(R u91 (R u79 Z550 79) 91)⟩,⟨(R u82 Z997 82),(R (R Z2615 u59 59) u179 179),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),(R u63 Z3232 63),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1763,(R Z4023 u107 107),(R u65 Z226 65)⟩,⟨(R u109 (R u79 Z657 79) 109),(R (R Z2195 u59 59) u171 171),(R Z4139 u124 124),(R u109 (R u79 Z657 79) 109)⟩,⟨(R Z1071 u117 117),(R u63 Z2811 63),(R Z1071 u117 117),(R Z1071 u117 117)⟩,⟨Z1413,(R u63 Z3272 63),Z1413,Z1413⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1932 98),(R Z4060 u117 117),(R u79 Z341 79)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2329,(R Z4161 u117 117),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1167,(R (R Z2907 u119 119) u128 128),Z1167,Z1167⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3915 u121 121),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z441 65),Z2011,Z4080,(R u65 Z441 65)⟩,⟨(R u82 Z901 82),(R u63 Z2390 63),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1217,(R u63 Z3126 63),Z1217,Z1217⟩,⟨Z1541,(R Z3937 u121 121),Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 (R u65 Z1694 65) 98),Z4000,(R u65 Z125 65)⟩,⟨(R Z613 u80 80),(R u98 Z2145 98),(R Z4117 u107 107),(R Z613 u80 80)⟩,⟨(R u82 Z1008 82),Z2692,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u82 Z1332 82),(R u63 Z3240 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1827 98),(R Z4029 u117 117),(R u65 Z237 65)⟩,⟨(R u109 Z663 109),Z2233,Z4146,(R u109 Z663 109)⟩,⟨(R u82 Z1107 82),(R u63 Z2820 63),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u91 Z1428 91),Z3896,(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩,⟨⟨Z345,(R u98 Z1943 98),Z4064,Z345⟩,⟨Z789,(R u109 Z2358 109),(R (R Z4165 u121 121) u124 124),Z789⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2933 u59 59) u185 185),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1510,Z3921,Z1510,Z1510⟩⟩,⟨⟨(R u65 Z449 65),Z2031,(R Z4092 u115 115),(R u65 Z449 65)⟩,⟨(R u82 Z907 82),(R Z2458 u176 176),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1226,(R u63 Z3139 63),Z1226,Z1226⟩,⟨Z1552,Z3945,Z1552,Z1552⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1607,Z3952,(R u65 Z25 65)⟩,⟨(R Z510 u66 66),Z2045,Z4102,(R Z510 u66 66)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z2484 u80 80) u111 111) u128 128),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u91 Z1264 91),(R Z3201 u190 190),(R u91 Z1264 91),(R u91 Z1264 91)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1736 98),(R Z4012 u121 121),(R u65 Z130 65)⟩,⟨Z618,(R u98 Z2157 98),(R (R Z4122 u107 107) u124 124),Z618⟩,⟨Z1021,Z2753,Z1021,Z1021⟩,⟨(R u123 (R u91 Z1377 91) 123),(R u63 Z3265 63),(R u123 (R u91 Z1377 91) 123),(R u123 (R u91 Z1377 91) 123)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1840 98),Z4050,(R Z298 u66 66)⟩,⟨Z717,(R u109 Z2307 109),(R Z4154 u115 115),Z717⟩,⟨(R u82 Z1119 82),Z2859,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1478,Z3905,Z1478,Z1478⟩⟩,⟨⟨Z386,(R Z1983 u167 167),Z4072,Z386⟩,⟨Z794,Z2367,Z794,Z794⟩,⟨Z1192,(R (R Z3013 u121 121) u124 124),Z1192,Z1192⟩,⟨Z1530,Z3928,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1643,(R Z3959 u124 124),(R u65 Z29 65)⟩,⟨(R u79 Z543 79),Z2055,(R Z4108 u115 115),(R u79 Z543 79)⟩,⟨(R u91 Z951 91),(R u98 (R u82 Z2583 82) 98),(R u91 Z951 91),(R u91 Z951 91)⟩,⟨(R u82 Z1319 82),(R (R Z3225 u125 125) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1742 98),Z4019,(R Z190 u66 66)⟩,⟨(R u109 (R u79 Z648 79) 109),(R u98 Z2163 98),(R Z4136 u117 117),(R u109 (R u79 Z648 79) 109)⟩,⟨Z1052,(R Z2802 u117 117),Z1052,Z1052⟩,⟨(R u123 (R u91 Z1387 91) 123),(R u63 Z3269 63),(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩⟩,⟨⟨(R u79 Z334 79),(R u109 Z1887 109),Z4056,(R u79 Z334 79)⟩,⟨(R Z721 u80 80),(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z4158 u117 117),(R Z721 u80 80)⟩,⟨(R Z1155 u151 151),(R Z2884 u184 184),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3911,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2008 u111 111) u119 119),(R Z4076 u121 121),(R u65 Z434 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2371,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1213,(R (R Z3094 u59 59) u188 188),Z1213,Z1213⟩,⟨Z1538,(R Z3934 u115 115),Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R Z1657 u80 80) u95 95) u128 128),Z3992,(R (R u65 Z34 65) u66 66)⟩,⟨(R u91 (R u79 Z555 79) 91),Z2064,(R Z4112 u124 124),(R u91 (R u79 Z555 79) 91)⟩,⟨(R u82 Z998 82),(R (R Z2620 u59 59) u179 179),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1328 82),(R u63 Z3235 63),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1779,Z4025,(R u65 Z231 65)⟩,⟨(R u79 Z658 79),Z2223,Z4140,(R u79 Z658 79)⟩,⟨(R Z1072 u117 117),(R u63 Z2814 63),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u91 Z1421 91),(R u63 Z3273 63),(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨Z342,(R u98 Z1936 98),Z4061,Z342⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2345,(R Z4162 u121 121),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1176 u95 95),(R (R Z2909 u119 119) u128 128),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1500,(R Z3916 u124 124),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z443 65),Z2019,(R Z4082 u107 107),(R u65 Z443 65)⟩,⟨(R u82 Z902 82),(R u63 Z2399 63),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1222,(R u63 Z3128 63),Z1222,Z1222⟩,⟨Z1542,(R Z3938 u124 124),Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1730 98),Z4004,(R u65 Z126 65)⟩,⟨(R Z614 u80 80),(R u98 Z2148 98),(R (R Z4118 u107 107) u115 115),(R Z614 u80 80)⟩,⟨(R u82 Z1009 82),(R (R Z2697 u115 115) u124 124),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u91 Z1370 91),(R u63 Z3244 63),(R u91 Z1370 91),(R u91 Z1370 91)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1836 98),Z4030,(R u65 Z238 65)⟩,⟨(R u109 Z664 109),Z2242,(R Z4148 u121 121),(R u109 Z664 109)⟩,⟨(R u82 Z1109 82),(R u63 Z2821 63),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1432,Z3899,Z1432,Z1432⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1944 98),Z4066,(R u79 Z346 79)⟩,⟨Z790,(R u109 Z2359 109),(R Z4166 u121 121),Z790⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2934 u59 59) u185 185),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1516,Z3922,Z1516,Z1516⟩⟩,⟨⟨(R u65 Z450 65),Z2039,(R Z4094 u117 117),(R u65 Z450 65)⟩,⟨(R u82 Z909 82),(R Z2459 u176 176),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1228,Z3177,Z1228,Z1228⟩,⟨(R u63 Z1557 63),Z3946,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1629 u160 160),Z3954,(R u65 Z26 65)⟩,⟨Z512,Z2051,(R Z4103 u107 107),Z512⟩,⟨Z917,(R (R (R Z2485 u80 80) u111 111) u128 128),Z917,Z917⟩,⟨(R u91 Z1273 91),Z3222,(R u91 Z1273 91),(R u91 Z1273 91)⟩⟩,⟨⟨Z139,(R u98 Z1737 98),(R Z4014 u124 124),Z139⟩,⟨(R u79 Z645 79),(R u98 Z2158 98),(R Z4123 u107 107),(R u79 Z645 79)⟩,⟨Z1023,Z2755,Z1023,Z1023⟩,⟨(R u91 Z1381 91),(R u63 Z3266 63),(R u91 Z1381 91),(R u91 Z1381 91)⟩⟩,⟨⟨Z300,(R u98 Z1841 98),Z4052,Z300⟩,⟨(R Z718 u80 80),(R u109 Z2311 109),(R (R Z4155 u115 115) u121 121),(R Z718 u80 80)⟩,⟨(R u82 Z1120 82),(R Z2880 u184 184),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1479,Z3906,Z1479,Z1479⟩⟩,⟨⟨(R Z400 u80 80),Z1988,(R Z4073 u115 115),(R Z400 u80 80)⟩,⟨Z795,Z2368,Z795,Z795⟩,⟨Z1202,(R (R Z3015 u121 121) u124 124),Z1202,Z1202⟩,⟨Z1533,(R Z3929 u107 107),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1654 u95 95) u128 128),Z3982,(R u65 Z30 65)⟩,⟨(R u91 (R u79 Z544 79) 91),Z2057,(R Z4109 u117 117),(R u91 (R u79 Z544 79) 91)⟩,⟨(R u91 Z960 91),(R u98 (R u82 Z2586 82) 98),(R u91 Z960 91),(R u91 Z960 91)⟩,⟨(R u82 Z1322 82),(R (R Z3226 u125 125) u128 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 (R Z1745 u66 66) 98),Z4021,(R Z191 u66 66)⟩,⟨(R u109 Z654 109),Z2181,Z4137,(R u109 Z654 109)⟩,⟨Z1057,(R Z2804 u117 117),Z1057,Z1057⟩,⟨(R (R u91 Z1388 91) u95 95),(R u63 Z3270 63),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩⟩,⟨⟨(R u79 Z335 79),(R u109 Z1893 109),Z4058,(R u79 Z335 79)⟩,⟨(R u79 Z761 79),(R (R (R u109 Z2326 109) u111 111) u125 125),(R (R Z4159 u117 117) u121 121),(R u79 Z761 79)⟩,⟨Z1158,Z2901,Z1158,Z1158⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3913 u117 117),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2009 u111 111) u119 119),(R Z4077 u124 124),(R u65 Z437 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2381,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1215,(R (R Z3096 u59 59) u188 188),Z1215,Z1215⟩,⟨Z1539,(R Z3935 u117 117),Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 (R u65 Z1689 65) 98),Z3994,(R u65 Z115 65)⟩,⟨Z595,(R u109 Z2097 109),Z4113,Z595⟩,⟨(R u82 Z1000 82),Z2647,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),(R u63 Z3236 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1796 u107 107) u115 115),Z4027,(R u65 Z232 65)⟩,⟨(R u109 (R u79 Z659 79) 109),Z2229,(R Z4142 u115 115),(R u109 (R u79 Z659 79) 109)⟩,⟨(R Z1074 u117 117),(R u63 Z2815 63),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u91 Z1425 91),(R u63 Z3274 63),(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1937 98),(R Z4062 u121 121),(R u79 Z343 79)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u109 Z2356 109),(R Z4163 u124 124),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2910 u119 119) u128 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1503,Z3917,Z1503,Z1503⟩⟩,⟨⟨(R u65 Z446 65),Z2020,Z4086,(R u65 Z446 65)⟩,⟨(R u82 Z903 82),Z2435,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1223,(R u63 Z3135 63),Z1223,Z1223⟩,⟨Z1547,Z3942,Z1547,Z1547⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1731 98),(R Z4006 u115 115),(R u65 Z127 65)⟩,⟨Z615,(R u98 Z2151 98),(R (R Z4119 u107 107) u117 117),Z615⟩,⟨(R u82 Z1010 82),(R Z2721 u181 181),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u123 (R u91 Z1371 91) 123),(R u63 Z3245 63),(R u123 (R u91 Z1371 91) 123),(R u123 (R u91 Z1371 91) 123)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1837 98),(R Z4031 u121 121),(R u65 Z239 65)⟩,⟨Z703,Z2262,(R Z4150 u124 124),Z703⟩,⟨(R u82 Z1113 82),(R u63 Z2823 63),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1437,Z3900,Z1437,Z1437⟩⟩,⟨⟨Z349,(R u98 Z1948 98),Z4067,Z349⟩,⟨Z791,(R u109 Z2361 109),(R Z4167 u124 124),Z791⟩,⟨Z1182,(R (R Z2938 u59 59) u185 185),Z1182,Z1182⟩,⟨Z1527,Z3924,Z1527,Z1527⟩⟩,⟨⟨(R u65 Z452 65),Z2040,Z4096,(R u65 Z452 65)⟩,⟨(R u82 Z910 82),(R Z2460 u176 176),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1231,(R Z3198 u190 190),Z1231,Z1231⟩,⟨(R u63 Z1562 63),Z3948,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z1630 u160 160),(R Z3956 u117 117),(R u65 Z27 65)⟩,⟨(R u79 Z539 79),Z2052,Z4105,(R u79 Z539 79)⟩,⟨(R u91 Z948 91),(R (R (R Z2486 u80 80) u111 111) u128 128),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1286 u121 121),Z3223,(R Z1286 u121 121),(R Z1286 u121 121)⟩⟩,⟨⟨Z173,(R u98 Z1739 98),Z4016,Z173⟩,⟨(R u79 Z646 79),(R u98 Z2160 98),Z4134,(R u79 Z646 79)⟩,⟨Z1038,Z2793,Z1038,Z1038⟩,⟨(R u123 (R u91 Z1382 91) 123),(R u63 Z3267 63),(R u123 (R u91 Z1382 91) 123),(R u123 (R u91 Z1382 91) 123)⟩⟩,⟨⟨(R u79 Z328 79),Z1852,Z4053,(R u79 Z328 79)⟩,⟨(R Z719 u80 80),(R (R (R u109 Z2323 109) u111 111) u125 125),(R (R Z4156 u115 115) u124 124),(R Z719 u80 80)⟩,⟨Z1129,(R Z2881 u184 184),Z1129,Z1129⟩,⟨Z1481,(R Z3907 u107 107),Z1481,Z1481⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z2005 u111 111) u119 119),(R Z4074 u117 117),(R Z403 u80 80)⟩,⟨Z796,Z2369,Z796,Z796⟩,⟨Z1210,(R Z3017 u124 124),Z1210,Z1210⟩,⟨Z1535,Z3931,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1655 u80 80) u95 95) u128 128),Z3986,(R u65 Z31 65)⟩,⟨(R u91 Z546 91),Z2060,Z4110,(R u91 Z546 91)⟩,⟨(R Z966 u115 115),(R u98 (R u82 Z2587 82) 98),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u82 Z1323 82),(R (R Z3227 u125 125) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1746,Z4022,(R u65 Z221 65)⟩,⟨(R u79 Z656 79),(R (R Z2191 u59 59) u171 171),(R Z4138 u121 121),(R u79 Z656 79)⟩,⟨Z1063,(R u63 Z2808 63),Z1063,Z1063⟩,⟨Z1394,(R u63 Z3271 63),Z1394,Z1394⟩⟩,⟨⟨(R u79 Z340 79),(R Z1901 u117 117),(R Z4059 u115 115),(R u79 Z340 79)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z4160 u117 117) u124 124),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1161,(R (R Z2906 u119 119) u128 128),Z1161,Z1161⟩,⟨(R (R Z1497 u95 95) u125 125),Z3914,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2010 u111 111) u119 119),Z4078,(R u65 Z440 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u63 Z2388 63),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1216,(R u63 Z3125 63),Z1216,Z1216⟩,⟨Z1540,Z3936,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 (R u65 Z1692 65) 98),(R Z3996 u107 107),(R u65 Z117 65)⟩,⟨(R Z612 u80 80),(R (R Z2114 u107 107) u121 121),(R Z4115 u107 107),(R Z612 u80 80)⟩,⟨(R u82 Z1007 82),Z2652,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1331 82),(R u63 Z3239 63),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1826 98),(R Z4028 u115 115),(R u65 Z233 65)⟩,⟨(R u109 (R u79 Z660 79) 109),Z2230,(R Z4144 u117 117),(R u109 (R u79 Z660 79) 109)⟩,⟨(R u82 Z1103 82),(R u63 Z2817 63),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u91 Z1426 91),Z3895,(R u91 Z1426 91),(R u91 Z1426 91)⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1942 98),(R Z4063 u124 124),(R u79 Z344 79)⟩,⟨Z788,(R u109 Z2357 109),Z4164,Z788⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2911 u128 128),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1504,Z3918,Z1504,Z1504⟩⟩,⟨⟨(R u65 Z447 65),Z2021,Z4090,(R u65 Z447 65)⟩,⟨(R u82 Z906 82),(R Z2456 u176 176),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1225,(R u63 Z3137 63),Z1225,Z1225⟩,⟨Z1551,Z3943,Z1551,Z1551⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1732 98),(R Z4008 u117 117),(R u65 Z128 65)⟩,⟨(R Z616 u80 80),(R u98 Z2152 98),(R Z4120 u107 107),(R Z616 u80 80)⟩,⟨(R u82 Z1011 82),(R Z2724 u181 181),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u91 Z1375 91),(R u63 Z3246 63),(R u91 Z1375 91),(R u91 Z1375 91)⟩⟩,⟨⟨Z275,(R u98 Z1838 98),(R Z4032 u124 124),Z275⟩,⟨Z704,Z2267,Z4152,Z704⟩,⟨(R u82 Z1114 82),(R u63 Z2824 63),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1447,Z3902,Z1447,Z1447⟩⟩,⟨⟨Z382,Z1958,(R Z4068 u107 107),Z382⟩,⟨Z792,(R u109 Z2363 109),Z792,Z792⟩,⟨Z1190,Z2966,Z1190,Z1190⟩,⟨Z1528,Z3925,Z1528,Z1528⟩⟩,⟨⟨Z455,Z2042,(R Z4098 u121 121),Z455⟩,⟨(R u82 Z912 82),Z2472,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1235,(R Z3199 u190 190),Z1235,Z1235⟩,⟨(R u63 Z1568 63),Z3949,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
