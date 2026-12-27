import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s2574725 : Store4 := (node (node (node (node (node (lf 90119) (lf 35737416622121) (lf 127558517047462) (lf 12885770304)) (node (lf 87420906365067) (lf 102816351084699) (lf 139104664527069) (lf 87420906365067)) (node (lf 101715094446217) (lf 14564270217) (lf 3227973) (lf 101715094446217)) (node (lf 2214846493) (lf 14497235094) (lf 136349106503696) (lf 2214846493))) (node (node (lf 4764917767) (lf 133053390676114) (lf 7852679251) (lf 827470)) (node (lf 3422740499) (lf 12685107357) (lf 3514795) (lf 3422740499)) (node (lf 87421711769747) (lf 14832738507) (lf 3490139) (lf 87421711769747)) (node (lf 106113677910169) (lf 1558296054712647706) (lf 102265050841116) (lf 106113677910169))) (node (node (lf 1006739467) (lf 101717107957927) (lf 112434528969722038816768052) (lf 16643981424)) (node (lf 117108525703317) (lf 106115490054304) (lf 3522847) (lf 117108525703317)) (node (lf 6862900449933387776138) (lf 63228026200147) (lf 3285391) (lf 6862900449933387776138)) (node (lf 1368103) (lf 6241820701) (lf 10604068894) (lf 1368103))) (node (node (lf 112709673787531) (lf 66524816023577) (lf 8120901689) (lf 112709673787531)) (node (lf 12282175639) (lf 1679561) (lf 3309875) (lf 12282175639)) (node (lf 8117414157133615939724) (lf 5973385237) (lf 3391869) (lf 8117414157133615939724)) (node (lf 1450155) (lf 1859683) (lf 119858981978166) (lf 1450155)))) (node (node (node (lf 1138823) (lf 62126769446953) (lf 16644907208) (lf 639043)) (node (lf 86871083442310) (lf 846779546229620890) (lf 139104597278908) (lf 86871083442310)) (node (lf 7969822190145161576596) (lf 58829979639883) (lf 3162443) (lf 7969822190145161576596)) (node (lf 4362346527) (lf 5973385241) (lf 102264782405656) (lf 4362346527))) (node (node (lf 13355786375) (lf 4094107701) (lf 134706483716307) (lf 16643981390)) (node (lf 10403094675) (lf 16980123837) (lf 3277079) (lf 10403094675)) (node (lf 102814874558611) (lf 14832738445) (lf 3408225) (lf 102814874558611)) (node (lf 106113677893777) (lf 120960977617098) (lf 119857237147676) (lf 106113677893777))) (node (node (lf 9597722763) (lf 101167352135846) (lf 139104933028053) (lf 9597722763)) (node (lf 1237015) (lf 581699) (lf 3309861) (lf 1237015)) (node (lf 8043618171440365453450) (lf 16309199059) (lf 3506545) (lf 8043618171440365453450)) (node (lf 3288670247) (lf 121510733455517) (lf 639011) (lf 3288670247))) (node (node (lf 13758505101) (lf 136902151184537) (lf 136905641107641) (lf 13758505101)) (node (lf 100615985488007) (lf 1630279) (lf 3473723) (lf 100615985488007)) (node (lf 1288047087694594070) (lf 16443416787) (lf 3383707) (lf 1288047087694594070)) (node (lf 1450125) (lf 860261) (lf 105565599039546) (lf 1450125)))) (node (node (node (lf 1597579) (lf 1466419) (lf 1630361895557480490) (lf 1597546)) (node (lf 792713258540826760) (lf 35738222026781) (lf 3187075) (lf 792713258540826760)) (node (lf 32437673631771) (lf 119860459299010) (lf 3490127) (lf 32437673631771)) (node (lf 4362346525) (lf 16711885013) (lf 119856968712216) (lf 4362346525))) (node (node (lf 11208417415) (lf 7852236853) (lf 134156727894226) (lf 138553095848026)) (node (lf 12013723795) (lf 35738222010417) (lf 3391773) (lf 12013723795)) (node (lf 120409073885339) (lf 647241) (lf 3309923) (lf 120409073885339)) (node (lf 864779649611399312) (lf 120410617757850) (lf 136349911810076) (lf 864779649611399312))) (node (node (lf 13624270987) (lf 1515577) (lf 138555110105300) (lf 13624270987)) (node (lf 10256632912558071889926) (lf 1630403) (lf 3309863) (lf 10256632912558071889926)) (node (lf 85837127663781805736280076) (lf 14698569875) (lf 3162487) (lf 85837127663781805736280076)) (node (lf 3288670217) (lf 139103053717661) (lf 16643981347) (lf 3288670217))) (node (node (lf 43433863553039) (lf 1531963) (lf 136905573990584) (lf 43433863553039)) (node (lf 6715326495144419672198) (lf 1630343) (lf 3375425) (lf 6715326495144419672198)) (node (lf 720663361889681550) (lf 14564368533) (lf 9664053264) (lf 720663361889681550)) (node (lf 1941645) (lf 15638225095) (lf 12483117114) (lf 1941645)))) (node (node (node (lf 1006706695) (lf 133602945163411) (lf 16980484301) (lf 16643981379)) (node (lf 1204243) (lf 68723839311901) (lf 3293443) (lf 1204243)) (node (lf 50029859659795) (lf 630859) (lf 3211609) (lf 50029859659795)) (node (lf 88521357631641) (lf 16711884953) (lf 136349643374616) (lf 88521357631641))) (node (node (lf 110511187435657) (lf 3825655831) (lf 133605831098546) (lf 917610)) (node (lf 14161436819) (lf 1441187618644951072) (lf 3408159) (lf 14161436819)) (node (lf 120407194820747) (lf 925773) (lf 3359083) (lf 120407194820747)) (node (lf 811043) (lf 8389369947) (lf 105563719991326) (lf 811043))) (node (node (lf 7453250302387237781643) (lf 35737953542169) (lf 205616728391734) (lf 7453250302387237781643)) (node (lf 100615985504407) (lf 11953940565911115726914) (lf 3457327) (lf 100615985504407)) (node (lf 121508719763613) (lf 1744981) (lf 3449251) (lf 121508719763613)) (node (lf 58827831861259) (lf 1135028616763703452) (lf 102266795671606) (lf 58827831861259))) (node (node (lf 43432789794823) (lf 1414163272302936090) (lf 1711436585663037532) (lf 43432789794823)) (node (lf 84122774184073) (lf 14564270279) (lf 3522881) (lf 84122774184073)) (node (lf 87421510402190) (lf 14564352151) (lf 9664315408) (lf 87421510402190)) (node (lf 1360113478899417102) (lf 1859783) (lf 138550948364346) (lf 1360113478899417102))))) (node (node (node (node (lf 155655) (lf 35737416622097) (lf 1908841) (lf 12885819456)) (node (lf 87420906365063) (lf 103366643826858) (lf 139104664395965) (lf 87420906365063)) (node (lf 119307280490633) (lf 15638012041) (lf 3293509) (lf 119307280490633)) (node (lf 35736342749209) (lf 14497136790) (lf 138548129792016) (lf 35736342749209))) (node (node (lf 9597689991) (lf 3825639475) (lf 64329148424243) (lf 868430)) (node (lf 5570224147) (lf 16980091067) (lf 3547567) (lf 5570224147)) (node (lf 87421711769739) (lf 15906480331) (lf 3539291) (lf 87421711769739)) (node (lf 106113677910161) (lf 1558296054712582170) (lf 105563585773596) (lf 106113677910161))) (node (node (lf 2885787659) (lf 101717107957911) (lf 139104933028083) (lf 16912449648)) (node (lf 116558434312338) (lf 106115489988768) (lf 3178789) (lf 116558434312338)) (node (lf 8043492070650799079562) (lf 63228026183699) (lf 3408241) (lf 8043492070650799079562)) (node (lf 10846928731713944436742) (lf 8389369933) (lf 10604118046) (lf 10846928731713944436742))) (node (node (lf 10537246859) (lf 106115288719513) (lf 13872496542763149099064) (lf 10537246859)) (node (lf 100615985488019) (lf 1745097) (lf 3326259) (lf 100615985488019)) (node (lf 8117414155484147122316) (lf 7852433429) (lf 3416479) (lf 8117414155484147122316)) (node (lf 1548459) (lf 13060808269526108487714) (lf 12214681654) (lf 1548459)))) (node (node (node (lf 1204359) (lf 62126769446929) (lf 1630362445917470794) (lf 1597518)) (node (lf 86871016292486) (lf 102816283967642) (lf 139104060407996) (lf 86871016292486)) (node (lf 7969822186296669536392) (lf 50033081278475) (lf 3244363) (lf 7969822186296669536392)) (node (lf 35736342732825) (lf 5973286937) (lf 105563317338136) (lf 35736342732825))) (node (node (lf 10134610055) (lf 3825639445) (lf 134706483716275) (lf 16912449614)) (node (lf 12013707411) (lf 139101174472861) (lf 3424537) (lf 12013707411)) (node (lf 120407060603027) (lf 1062970472097464460) (lf 3490145) (lf 120407060603027)) (node (lf 106113677861009) (lf 990912328639266970) (lf 10469851164) (lf 106113677861009))) (node (node (lf 10403029131) (lf 101167352135830) (lf 138555110105330) (lf 10403029131)) (node (lf 17044108140563) (lf 614467) (lf 3326245) (lf 17044108140563)) (node (lf 8043618172539877081226) (lf 14295916691) (lf 3539313) (lf 8043618172539877081226)) (node (lf 3825541159) (lf 139103053766861) (lf 868387) (lf 3825541159))) (node (node (lf 13758603405) (lf 105565532897432) (lf 136904835801273) (lf 13758603405)) (node (lf 10671546503) (lf 1468213065706651654) (lf 3506491) (lf 10671546503)) (node (lf 1288047087694594062) (lf 14295916693) (lf 83572547584016) (lf 1288047087694594062)) (node (lf 1941681) (lf 893029) (lf 13087752250) (lf 1941681)))) (node (node (node (lf 1597587) (lf 92487031301390908245950482) (lf 1941613) (lf 917571)) (node (lf 792721505079378060) (lf 68723839311931) (lf 3195139) (lf 792721505079378060)) (node (lf 50029859676187) (lf 112163810721930) (lf 3539279) (lf 50029859676187)) (node (lf 2214797329) (lf 14564368537) (lf 10201415704) (lf 2214797329))) (node (node (lf 13355901063) (lf 1499191) (lf 134156727894194) (lf 868453)) (node (lf 14161207443) (lf 1441187618913452080) (lf 3490077) (lf 14161207443)) (node (lf 102815008776339) (lf 925775) (lf 3178857) (lf 102815008776339)) (node (lf 319523) (lf 1810525) (lf 138548935098396) (lf 319523))) (node (node (lf 11476885643) (lf 35737953558581) (lf 991347) (lf 11476885643)) (node (lf 87421443301523) (lf 1663171) (lf 3326251) (lf 87421443301523)) (node (lf 121506840682651) (lf 16309182611) (lf 3252619) (lf 121506840682651)) (node (lf 7046897705) (lf 139103053652125) (lf 12885426222) (lf 7046897705))) (node (node (lf 25840603750411) (lf 33539064422427) (lf 1121530463204868280) (lf 25840603750411)) (node (lf 1253401) (lf 598087) (lf 3408193) (lf 1253401)) (node (lf 87971601793174) (lf 16443482325) (lf 102264245534736) (lf 87971601793174)) (node (lf 1062952877965000844) (lf 1908935) (lf 12483166266) (lf 1062952877965000844)))) (node (node (node (lf 1543626759) (lf 133603213598867) (lf 1657386792527921200) (lf 16644595832)) (node (lf 1543675923) (lf 12953559227) (lf 3326211) (lf 1543675923)) (node (lf 50029859659787) (lf 893005) (lf 3359067) (lf 50029859659787)) (node (lf 88521357631633) (lf 1117012018828214424) (lf 138548666662936) (lf 88521357631633))) (node (node (lf 109960827576454) (lf 3691405351) (lf 2007157) (lf 16643981418)) (node (lf 7748434236364146507923) (lf 106115557105825) (lf 3440927) (lf 7748434236364146507923)) (node (lf 120409073901723) (lf 925769) (lf 3391851) (lf 120409073901723)) (node (lf 434211) (lf 6241869853) (lf 13087522846) (lf 434211))) (node (node (lf 1207006482650996746) (lf 66524816023605) (lf 2039929) (lf 1207006482650996746)) (node (lf 10671562903) (lf 1646787) (lf 3506479) (lf 10671562903)) (node (lf 6936696433977169445004) (lf 5973385299) (lf 3187075) (lf 6936696433977169445004)) (node (lf 10994520702000933650442) (lf 1135028616763637916) (lf 105565330604086) (lf 10994520702000933650442))) (node (node (lf 43433863536647) (lf 1414162721943142426) (lf 1711436585663037500) (lf 43433863536647)) (node (lf 101715631349911) (lf 15638012103) (lf 3547567) (lf 101715631349911)) (node (lf 1318945) (lf 14564253847) (lf 9664544784) (lf 1318945)) (node (lf 1360113478899384334) (lf 1859751) (lf 13087801408) (lf 1360113478899384334))))) (node (node (node (node (lf 548871) (lf 62126769446959) (lf 13282196222757233557544) (lf 136352327729216)) (node (lf 79174434898054) (lf 103366643826842) (lf 139104597410012) (lf 79174434898054)) (node (lf 119309428007049) (lf 1663051) (lf 3342661) (lf 119309428007049)) (node (lf 2214846489) (lf 14094483606) (lf 85772107743256) (lf 2214846489))) (node (node (lf 10134560903) (lf 4094074931) (lf 7718330419) (lf 917582)) (node (lf 3422773267) (lf 139100906021021) (lf 3244301) (lf 3422773267)) (node (lf 102815008792731) (lf 13758980237) (lf 3318163) (lf 102815008792731)) (node (lf 88521223381137) (lf 1558295504352788506) (lf 13087506460) (lf 88521223381137))) (node (node (lf 1812062219) (lf 101717107859607) (lf 136905641320661) (lf 138554706460786)) (node (lf 116558702747794) (lf 106115221553312) (lf 3195173) (lf 116558702747794)) (node (lf 8043618172539944263826) (lf 12470512450370236071954) (lf 3457393) (lf 8043618172539944263826)) (node (lf 12282290311) (lf 8389369885) (lf 136350046027806) (lf 12282290311))) (node (node (lf 10537279629) (lf 136902151184567) (lf 136905641238745) (lf 10537279629)) (node (lf 10671546515) (lf 1745101) (lf 3359035) (lf 10671546515)) (node (lf 8117414157133615890572) (lf 14564368595) (lf 3506557) (lf 8117414157133615890572)) (node (lf 1941675) (lf 16242204866) (lf 12214730806) (lf 1941675)))) (node (node (node (lf 1597575) (lf 12953460881) (lf 1630362445917470762) (lf 1597541)) (node (lf 1187857) (lf 1548349) (lf 1139544861982818492) (lf 1187857)) (node (lf 7969822190145161576584) (lf 99739700883462732043010058) (lf 3359055) (lf 7969822190145161576584)) (node (lf 2214830105) (lf 8120901657) (lf 13087473688) (lf 2214830105))) (node (node (lf 11208351879) (lf 7852204085) (lf 134706483585203) (lf 14630649946)) (node (lf 14161191059) (lf 16980091037) (lf 3522841) (lf 14161191059)) (node (lf 102814874558603) (lf 1504245711217672206) (lf 3514795) (lf 102814874558603)) (node (lf 725166411895472272) (lf 120960977617050) (lf 10469900316) (lf 725166411895472272))) (node (node (lf 10403045515) (lf 101167352037526) (lf 136355885498580) (lf 10403045515)) (node (lf 17044108140551) (lf 680003) (lf 3162407) (lf 17044108140551)) (node (lf 51131384569877) (lf 133605361361107) (lf 3309941) (lf 51131384569877)) (node (lf 7046766631) (lf 121510733389981) (lf 917539) (lf 7046766631))) (node (node (lf 1171471) (lf 136351858475160) (lf 136905574121688) (lf 1171471)) (node (lf 12282224791) (lf 1646791) (lf 3522875) (lf 12282224791)) (node (lf 1288047087694561294) (lf 14832836821) (lf 85771570872336) (lf 1288047087694561294)) (node (lf 1548429) (lf 958565) (lf 12482887738) (lf 1548429)))) (node (node (node (lf 106662426919046) (lf 102816619585683) (lf 68727060930667) (lf 1597552)) (node (lf 792721505079378056) (lf 68723570860061) (lf 3227907) (lf 792721505079378056)) (node (lf 50029725442067) (lf 119860392116362) (lf 3162451) (lf 50029725442067)) (node (lf 4362346521) (lf 16711885001) (lf 10201464856) (lf 4362346521))) (node (node (lf 13356032135) (lf 3825655859) (lf 134156727763122) (lf 917605)) (node (lf 12013756563) (lf 1441187618913452064) (lf 3522845) (lf 12013756563)) (node (lf 120407194820755) (lf 647185) (lf 3211625) (lf 120407194820755)) (node (lf 352291) (lf 6241869909) (lf 100066161770526) (lf 352291))) (node (node (lf 13624369291) (lf 35737953558553) (lf 991287) (lf 13624369291)) (node (lf 100615582834835) (lf 1728707) (lf 3359023) (lf 100615582834835)) (node (lf 121508719730843) (lf 133605361344659) (lf 3277175) (lf 121508719730843)) (node (lf 1400875) (lf 1135028616763703500) (lf 639022) (lf 1400875))) (node (node (lf 43432789794827) (lf 1414163272303001642) (lf 136904768684216) (lf 43432789794827)) (node (lf 84628054252200188107210772) (lf 729161) (lf 3473729) (lf 84628054252200188107210772)) (node (lf 87971601793166) (lf 14832803989) (lf 105562780467216) (lf 87971601793166)) (node (lf 26941189349391) (lf 1908903) (lf 133053390143546) (lf 26941189349391)))) (node (node (node (lf 2617368583) (lf 102266796662930) (lf 1990771) (lf 16913031292)) (node (lf 1812111379) (lf 106115557187741) (lf 3350935) (lf 1812111379)) (node (lf 50031738740763) (lf 630797) (lf 3391835) (lf 50031738740763)) (node (lf 106113677910173) (lf 1794139) (lf 86871887822876) (lf 106113677910173))) (node (node (lf 109961364447366) (lf 3691405335) (lf 68727329415253) (lf 16912449642)) (node (lf 15944596496403) (lf 106115288670369) (lf 3473695) (lf 15944596496403)) (node (lf 120409073868947) (lf 925713) (lf 3457387) (lf 120409073868947)) (node (lf 434217) (lf 68725718605853) (lf 10603839518) (lf 434217))) (node (node (lf 86321394720907) (lf 35737953443865) (lf 8121131097) (lf 86321394720907)) (node (lf 100615582834823) (lf 1679555) (lf 3522863) (lf 100615582834823)) (node (lf 8117288054694580748428) (lf 7852433491) (lf 3219847) (lf 8117288054694580748428)) (node (lf 10994736881380117200906) (lf 1135028616360984732) (lf 13087719478) (lf 10994736881380117200906))) (node (node (lf 43433863667727) (lf 103916399648939) (lf 1711436585662906428) (lf 43433863667727)) (node (lf 101715094462601) (lf 13490512009) (lf 3178821) (lf 101715094462601)) (node (lf 18144022470681) (lf 14161600663) (lf 9664593936) (lf 18144022470681)) (node (lf 1360112928808026126) (lf 15235342503) (lf 12885540928) (lf 1360112928808026126))))) (node (node (node (node (lf 9518817198302440800262) (lf 62125695688721) (lf 16712016073) (lf 138551351017536)) (node (lf 86871083442314) (lf 103366643761306) (lf 139104597409980) (lf 86871083442314)) (node (lf 7969714099905612644488) (lf 50033081294923) (lf 3211591) (lf 7969714099905612644488)) (node (lf 2214846481) (lf 1777753) (lf 86871619387416) (lf 2214846481))) (node (node (lf 11208302727) (lf 7852171315) (lf 7718199347) (lf 16241279054)) (node (lf 5570453523) (lf 12953559197) (lf 3162383) (lf 5570453523)) (node (lf 120407194837147) (lf 15906611405) (lf 3375457) (lf 120407194837147)) (node (lf 106113677893785) (lf 121510733439131) (lf 10469621788) (lf 106113677893785))) (node (node (lf 2885902347) (lf 100617327796375) (lf 139104664576213) (lf 138555109113976)) (node (lf 116558702772373) (lf 1597507) (lf 3260709) (lf 116558702772373)) (node (lf 8043618172539944263818) (lf 14698586323) (lf 3482023) (lf 8043618172539944263818)) (node (lf 12215181446) (lf 139103053766869) (lf 138549069316126) (lf 12215181446))) (node (node (lf 112710479126669) (lf 136901614297241) (lf 136905641238713) (lf 112710479126669)) (node (lf 12282159251) (lf 116561924391106) (lf 3391803) (lf 12282159251)) (node (lf 1302559) (lf 14832804051) (lf 3539325) (lf 1302559)) (node (lf 1548465) (lf 827491) (lf 138550679928886) (lf 1548465)))) (node (node (node (lf 1204363) (lf 12886352016) (lf 1630362445917274154) (lf 868419)) (node (lf 720655664502898824) (lf 35738222026805) (lf 3162371) (lf 720655664502898824)) (node (lf 1269787) (lf 120410282221707) (lf 3457359) (lf 1269787)) (node (lf 2214830097) (lf 12691900403601361141784) (lf 10201186328) (lf 2214830097))) (node (node (lf 13355835527) (lf 4094074901) (lf 133605898215603) (lf 136354072559706)) (node (lf 10403111059) (lf 1581121) (lf 3293467) (lf 10403111059)) (node (lf 120407060603019) (lf 647245) (lf 3539297) (lf 120407060603019)) (node (lf 864779649745649816) (lf 120960977551514) (lf 133051376877596) (lf 864779649745649816))) (node (node (lf 11476787339) (lf 100617260679318) (lf 138554908754132) (lf 11476787339)) (node (lf 30238650343447) (lf 811075) (lf 3211559) (lf 30238650343447)) (node (lf 85837127663781805736280084) (lf 16309248211) (lf 3342709) (lf 85837127663781805736280084)) (node (lf 3825606697) (lf 139103053766813) (lf 16241279011) (lf 3825606697))) (node (node (lf 25840603766799) (lf 136352328261784) (lf 136905574121656) (lf 25840603766799)) (node (lf 12282159239) (lf 13490512007) (lf 3350935) (lf 12282159239)) (node (lf 88521357615255) (lf 16443449557) (lf 86871082516496) (lf 88521357615255)) (node (lf 1941693) (lf 1908963) (lf 119859250413626) (lf 1941693)))) (node (node (node (lf 1105927) (lf 133603213631667) (lf 68726792478797) (lf 16241279043)) (node (lf 792721505079361672) (lf 68723839311925) (lf 3260675) (lf 792721505079361672)) (node (lf 50031738724379) (lf 1679437) (lf 3342675) (lf 50031738724379)) (node (lf 4362346513) (lf 14564270233) (lf 133051108442136) (lf 4362346513))) (node (node (lf 84122371432583) (lf 3825655847) (lf 1099011914909499570) (lf 16241279077)) (node (lf 14161240211) (lf 1441187618913386528) (lf 3359007) (lf 14161240211)) (node (lf 102815008776331) (lf 7583948817) (lf 3342697) (lf 102815008776331)) (node (lf 417827) (lf 6241869901) (lf 102265185058846) (lf 417827))) (node (node (lf 13624500363) (lf 66524816023607) (lf 942135) (lf 13624500363)) (node (lf 10268893331) (lf 1859779) (lf 3408175) (lf 10268893331)) (node (lf 103914654638229) (lf 8929206032956583854226) (lf 3424633) (lf 103914654638229)) (node (lf 58827831894059) (lf 995415378645057692) (lf 917550) (lf 58827831894059))) (node (node (lf 25840603750407) (lf 1414163272303001626) (lf 2072701) (lf 25840603750407)) (node (lf 84628054252200188107210760) (lf 860233) (lf 3506497) (lf 84628054252200188107210760)) (node (lf 87971601760398) (lf 16443416725) (lf 13087408144) (lf 87971601760398)) (node (lf 1360113478899417126) (lf 15637995687) (lf 136351925076026) (lf 1360113478899417126)))) (node (node (node (lf 2617434119) (lf 133053122240658) (lf 7852679267) (lf 14630469710)) (node (lf 1812127763) (lf 139101174472891) (lf 3482023) (lf 1812127763)) (node (lf 85232590957988797898440714) (lf 7315496973) (lf 3473755) (lf 85232590957988797898440714)) (node (lf 88521357598865) (lf 1558296054712647754) (lf 100066027552796) (lf 88521357598865))) (node (node (lf 1138699) (lf 3691307031) (lf 68727329415221) (lf 16241279088)) (node (lf 86321931657363) (lf 106115490054320) (lf 3490079) (lf 86321931657363)) (node (lf 120409073868939) (lf 1728595) (lf 3539307) (lf 120409073868939)) (node (lf 1315106070263562274) (lf 8389369941) (lf 119857371365406) (lf 1315106070263562274))) (node (node (lf 9731940491) (lf 66524816023593) (lf 8121131065) (lf 9731940491)) (node (lf 10268893319) (lf 1745091) (lf 3162419) (lf 10268893319)) (node (lf 8117414157133615939732) (lf 7852466261) (lf 3375485) (lf 8117414157133615939732)) (node (lf 12550758539) (lf 193520221224992) (lf 12214452278) (lf 12550758539))) (node (node (lf 81605370723237347941498886) (lf 103916399648923) (lf 1711436585126035516) (lf 81605370723237347941498886)) (node (lf 119307817394325) (lf 15638143177) (lf 3195205) (lf 119307817394325)) (node (lf 35736342749213) (lf 14497235142) (lf 133050571571216) (lf 35736342749213)) (node (lf 1450033) (lf 1630375) (lf 119859653066816) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x174a324c34f06fd 0x15d2325c2070416 0x15c63258571040a 0x1904325c3330c51) (w 0x12de2b484b68c9b 0x19460b4864f89e2 0x1652329c56909e1 0x5a232ac641071a)) (q (w 0x128c27c4657823a 0xae425084f689f3 0x15642ab4659897e 0x196e1cb82e68aaf) (w 0x149a32ec56909a9 0x15a4272465f896e 0x140c29284c889cb 0x194c26a4661837e))) (q (q (w 0x198e128824a89ab 0x1302332c33d0af5 0xcf42c044c18946 0x199e10282b88b03) (w 0x19a631683bb0b59 0x19ae26c85470979 0x5aa336c2910b59 0x19c60c4866f823a)) (q (w 0x52339c1d703f1 0x156c26f46758436 0x137e0df82130986 0xaca33bc0ed02f1) (w 0x9c01e46798526 0x19f61ff83828cf7 0x5b233fc66b02d5 0x121a340c185019e)))) (q (q (q (w 0x13c2341c1e303ca 0xe6423a468589ca 0x1a2622184348d0f 0x193e15b864f02d9) (w 0x1a2e2b085630a51 0x14aa346c0db02ed 0x1a3e27b852b8a5a 0x1442287c5470a1d)) (q (w 0x158c27945118a5a 0x15a428d46918ac2 0x13aa349c5270a37 0x158c27346958942) (w 0x148234cc4b90d2f 0x146c2af46958d2a 0x187630e80148d37 0xb122fdc5fb0029))) (q (q (w 0x1a7e160869d83ce 0xaa424581eb0585 0x196e1c9865a8d43 0x7ec26cc49f09b1) (w 0x3c0a244f589ea 0x4c0a04145828e 0xb541d441478022 0x84413b46a385a6)) (q (w 0x18a422a85de8d4b 0x17762ee80148d4f 0xb9a26ec4a309b9 0x158c2b046a98796) (w 0x128625084be8ac3 0xb6225fc39908e1 0x11542e246ab89fa 0x127426546ad8b6a))))) (q (q (q (q (w 0x8ac330449d837e 0x34c0b9422b85b2 0x110c23844cb8266 0xafc0f082828cc3) (w 0x13c14546af8536 0x1ace34782b68d63 0x1ad616882d50709 0x1ade2ed84550c09)) (q (w 0xada35cc4430865 0x4d40b946bb89ea 0x14362b4850c8d7b 0x11b235fc5630a39) (w 0x143c25e46c18886 0xa4c14885b28d87 0x1b1e32c816c8d8b 0x52364c6b50029))) (q (q (w 0x19ac0b646cb8c16 0xd2c1c046cd83f6 0x127c2a2434b8726 0x15162b48538893f) (w 0x15a614a81d704f1 0x5ca367c4f50571 0x1b4606d81998332 0xad229cc6530a71)) (q (w 0x156c24746538d22 0x6fc00384c30da7 0x1b5e14682848dab 0xada36cc1d703f9) (w 0x1a26ac1f909aa 0x150a247c491091e 0x158c26b44918ac2 0x1662273c4e709af)))) (q (q (q (w 0xad212bc25504ae 0x1a1413c46db8d0a 0x128e25184ec8d0b 0x15e2276c4e50abd) (w 0xcf431246dd867a 0x1b8619e85948dbf 0xea4354c3c70d51 0x1b7636e86248dc7)) (q (w 0x14f2372c36f0899 0x103c13c84e90a8e 0x1b9e2b1853a89d3 0x122a26bc4d70a75) (w 0xb541d8453b86e6 0x156c28a46e985a6 0x156c284451589fa 0x142616c830d09fa))) (q (q (w 0x15f2375c29f0911 0x814101c5d70406 0x80e2b882028ddb 0xec2377c41508fd) (w 0xd41c246f1869e 0xdb417346f38062 0xdbc18082e68deb 0x1be6227846c8def)) (q (w 0x13f22c6c58d0029 0x13f616c80070da6 0x5d2136c26d0581 0xa9c0b246d38102) (w 0x1bf610b828a8df7 0xf7a37fc29b050d 0xb941ed46b38d66 0x85c12743d987b2)))))) (q (q (q (q (q (w 0x1c061a7838087b7 0xeb4381c3730861 0xbe41c04705869a 0xca40484707870a) (w 0x5a432f83de8e13 0xea408783b30e17 0xec419083ac8e1b 0x1c4610b84388e1f)) (q (w 0x13f2389c5630971 0x9e2183c3070616 0x15418947158d32 0xad238bc3ad0752) (w 0x10b422647198532 0x1c7620a840a8e37 0x1c7e01482fd0079 0x1472390c1a70581))) (q (q (w 0xe8c32b851d8e26 0x44c1d14713823a 0x151c28f47238612 0xc24208839f0a7a) (w 0x151e08881688a7b 0x25c04980230079 0x1c961dc83a28047 0x1c9e1d0869307bd)) (q (w 0x10ca394c19f02ed 0x49c0ba472b842e 0x175e19985d68e5b 0xb62397c38d07bd) (w 0x1a4423f45058a0a 0x1cce32f81688e63 0x1cd629784f90e31 0x1cde1bf80330701)))) (q (q (q (w 0x1212280c50105b1 0x47413d47398886 0x175e2eb85d48e77 0xe6a39ec11d0745) (w 0x1cfe1bf838501c2 0x10c2281c50305b1 0x145416c474188a2 0x148629685208a2b)) (q (w 0xf7a3a1c13f0761 0xa7414247358e6a 0x5cc02681768e8b 0x1d2612a82b88e8f) (w 0x3123a5c26508e1 0xb541ab40c58156 0xc4e169831286af 0xc52188c2d30621))) (q (q (w 0xabc101431585a6 0xb2616482ea8407 0x772175c2cb0619 0xfa420241dd836a) (w 0x10161f68440861b 0xd12109c1b70425 0x6d40ed4345859a 0x70e0d981c283b7)) (q (w 0xd2a0dcc1b907c5 0x6dc26f434b81ae 0xb2e165830687c7 0x1a183c499000d) (w 0x124c00344418936 0x125624a80068927 0x6fa003c497000d 0x13140df44978986))))) (q (q (q (q (w 0x126e26381be8933 0xb620dfc4c9037d 0x155422c42d989fe 0x11662a884588987) (w 0x12aa258c5630961 0x14b425944ab8ab2 0x12b627d84ac8967 0x129a25ac4fb0969)) (q (w 0x156c26644a78ab6 0x11662ad8458898b 0x1262249c55d0925 0x157416c44998aba) (w 0x12562a9849485b3 0x1a263c5530a01 0x150424d40078a82 0x12be29284ae8937))) (q (q (w 0x140a183c525060d 0x13bc26944c98a4a 0x134e27784e2899b 0x6e2220c4ef0881) (w 0x1c6a0dcc3e7059e 0xb5c00a42cf86d2 0xb1e163801489bf 0x52271c60d0029)) (q (w 0x185400a44ef8b76 0x13fe2d2801489f7 0x52280c61b0029 0x15dc00a45038c22) (w 0x2e417880148a4b 0x1506121821c8a5b 0xa122a8c2910569 0x2dc2a9c28b03c6)))) (q (q (q (w 0x9ce139840e8aab 0x10e22acc3670e05 0x5aa2adc43306d2 0xdfa2aec32d0d86) (w 0x14741d2456387f2 0x15de0f78488874b 0x45c23f869b0745 0xb0a2d2c295077a)) (q (w 0xf8421c460d854e 0x1246248847a8c23 0x122a381c33f0869 0xcfc308471b8832) (w 0x84433146118422 0x1d3e14f848a8e9b 0xe123a8c3530709 0xd0c165475385e2))) (q (q (w 0xd0e28e83a08597 0x12223aac50f0659 0x3241c14757854a 0x1d6e04181768eb3) (w 0x12123aec56108f5 0xeba242c4490aee 0xe022bbc305021e 0x10ec238475f867e)) (q (w 0x44c1de83a08ec3 0x1d9601783848ec7 0xd123b3c1910d65 0xc241cf45158a2a) (w 0x1e603c84fc8ed3 0xb9a3b5c0db0701 0x11e23b6c3d107a6 0x2cc1ab476f882a))))))) (q (q (q (q (q (q (w 0xe0a3b8c38306fe 0xd24218477381b6 0x1dd23bbc36f0eeb 0xc940474775888e) (w 0x1de60778752864b 0xdfa29bc49d0a6d 0x1a2c1ef477b85da 0x1a3e34783de8d17)) (q (w 0x314085477d856a 0x1dfe0e283da8217 0x1d9a3c0c29f050d 0xbc41c147678522) (w 0x1e1605a824a8f07 0x1dc22aac0b90aa9 0x9223c3c2e305da 0xd0c0b44789842e))) (q (q (w 0x1e2e24e854e8687 0x1e361e683c905cd 0xe0a3c7c0eb0f05 0x99415f42ef85de) (w 0x1e4e110824e8f23 0xe0a3cac0e9038a 0xb9a3cbc2ed072a 0x1e0a3ccc3950722)) (q (w 0x9a4162479b81de 0x1d603a80788f3b 0x11d203cc3730df1 0xa4c15a46f984d2) (w 0xe0c1fb824c8f3f 0x1e8e09583ac8f43 0x71a3d2c293056d 0xe0c2008031048a)))) (q (q (q (w 0x9161768475038f 0xa0c14380b5043d 0x1ea610a824e8f4f 0x1aca165c3410595) (w 0x194c23e47ab8526 0x1eb6203846c8ca7 0xea23d7c0cf02d1 0x1ce2191c3270646)) (q (w 0xc8c3cc47b18796 0x85c1424323869e 0x1e6419187b08f67 0x1ec614d82be8647) (w 0xb9a3dac00901e1 0x1e341d74485890a 0x1ee617183d68f6f 0xb023ddc1a90581))) (q (q (w 0x153420247bd84ca 0xc8437a454d8992 0x1e2e3c584048f7f 0x8c6118835f0a99) (w 0x1f061a980e70701 0x8c623f823108f1 0x102a3e1c3530701 0xd543d142eb85d6)) (q (w 0xd961b283568f47 0x1dca0ecc1d90da9 0x38c0b947738cb6 0x1a5634a82788f8b) (w 0x113a3e3c1eb090d 0x1f2e23787c986de 0xe82204c2ff0811 0x2cc00a47cd822e))))) (q (q (q (q (w 0x3ac0bc47cf8062 0x1eae1dc87aa8fa3 0x8aa3e9c3330bbd 0x53c0e7831d06c2) (w 0xf1439a422b82a2 0x1cd63e985e486c3 0x1f4e1c682610ef9 0xa5c15a822d08f9)) (q (w 0x1f561008496845b 0x46e08c811b060d 0xad23ebc3bb0ecd 0x6fa3ecc28f04b2) (w 0x1a4c1cf47db8402 0x4cc2ee47dd87be 0x83430647df826e 0x1f8610d82848c1b))) (q (q (w 0x5923f1c71f011d 0x8a054c1610152 0xe0a3f2c0970606 0xa0a3f3c177005e) (w 0x57a3f4c287016a 0x15a23f5c15d03da 0x44c0b547ed822e 0x1fc60c7859c8fdf)) (q (w 0xa542b484ed0ddd 0x1f8e0d787e289db 0x11b23f9c6a90759 0x1f3c1c1407980f2) (w 0xac00a47cf86fe 0x13740fc47f58162 0xb9c1b683ac8fef 0x1fee34282b68ff3)))) (q (q (q (w 0x523fec3650705 0x87421c47ff8162 0x1af607286bc9003 0x2002401c34f0871) (w 0x1c3c3fc4805869e 0x201e27382748ff3 0x5ca26bc4d7081d 0x3942c6480981ca)) (q (w 0x203609c81749017 0xf5a407c2ed05cd 0x20462448487064e 0x100c21d84910835) (w 0x1d22248c47508e2 0xbec1c14749840a 0x129402d481385fe 0x120c227405b892a))) (q (q (w 0xe0417687f88907 0xe0a24ac6b5070a 0xa8c14244a585da 0x20563e382be8ff3) (w 0x2f608a80bd029d 0x17f208ac4430e55 0xcd42be48178666 0x1c403e856e9033)) (q (w 0x16f4037857880e3 0xccc301407180e2 0x207640b86029037 0x207e2dc81870ae9) (w 0x169a410c3330b79 0x208e2f685bd0222 0x17cc2e181110b59 0x209e1e283de904b)))))) (q (q (q (q (q (w 0x17f2410c8210b85 0x106c1998829840a 0x17f403e85b89057 0x1b2c19984fa905b) (w 0x20c619985c2905f 0xd5a419c3330bd9 0x11421d3c3a706ce 0x17ea2adc4330ab6)) (q (w 0x113241ac133026e 0x794245453b8a76 0x93a41bc68306e6 0x14ec2254839816a) (w 0x14ee19a86de8897 0x1b7e1dc83bb0b65 0x52241dc33d0ae5 0xccc316483d869e))) (q (q (w 0x1642420c61f107f 0x2022421c62f071a 0x4cc40448458242 0x211e199857c9013) (w 0xec4189c70f0625 0xba43aa851e9093 0x3b4364451f873e 0x20404186c88eab)) (q (w 0x4ec143484b81da 0x213e0428178909b 0x1b7c2d483c50c61 0x15fe19e857e8c63) (w 0xa1a2c0c5810c81 0x13e09b8175009e 0x1b7e0ba87f50509 0x1b7a3fac443090d)))) (q (q (q (w 0x10ec381404f809e 0x1c0e42385788dbf 0x1cdc078453b8a76 0xe408348478702) (w 0x214e14f82be90a3 0x15ba42ac0550281 0xc241d14857866a 0x216e09883ac90b3)) (q (w 0x84a204c46b0811 0x134427081c3037a 0x9e400e80a5060e 0x13940fb81f904ea) (w 0x75c15984f10cba 0x7e40228278814b 0x13c40dec65d09ca 0x2960eb82b3014a))) (q (q (w 0x10320dec1d70379 0xd4c21c42b383ae 0x134620382e688d7 0x1ec242ec0550295) (w 0xab4246485f84ca 0x994124448d8eda 0x218e132847490c3 0x20e607188390f89)) (q (w 0x10b4432c0b90441 0x21a6199859490cf 0x924435c0b10441 0x4cc364486d849a) (w 0x21be0768677026e 0x15aa0bec17d0f5d 0x140e146e18dc2 0x14cc29a84c505b2))))) (q (q (q (q (w 0x161f481cd061a 0x736134829d0581 0x43401a82fd0075 0x65c2b742fd8706) (w 0xb5c1f245338312 0x120e1b9848287cb 0x207a1d3c0b7074d 0xb4c3df45338a66)) (q (w 0x7360d381cc8a6b 0x1c5a296c2d50a59 0xb3428a47178d46 0x14560058794859b) (w 0x2221f6c3ed0a99 0x1f4a043c0870012 0x6042d94089832a 0x1d9601587648a9b))) (q (q (w 0xf143cac52b07bd 0x169618485a48f5f 0x1f123dfc02b0499 0x1e143e247d38242) (w 0x3640b9478581c6 0xc3629b830c903f 0xe0229bc3090821 0x1a6c23e487186d2)) (q (w 0xc0c01e469b8ec6 0x21d6057828490e7 0x156a43bc0e10495 0xda42274879842e) (w 0x21f61a7843090f7 0x110243fc34f0e6d 0xa841434881819a 0x221610b82829107)))) (q (q (q (w 0x85c3c480310495 0x112e22584868063 0xb3e16783a70911 0xe1435a82f90de9) (w 0xb43df43a78702 0x1efe10b844e8deb 0x92a443c1eb0895 0x1b7c23e488981ce)) (q (w 0x1f2c43146df8742 0x11bc3e484748f97 0x14c02b86f08f93 0x223613584709117) (w 0x16a2405c0eb1015 0x223e0b5866f0222 0x135e0eb84d70ce5 0x13a2448c44308dd))) (q (q (w 0xa7c24344e983ae 0x45c08e859c9127 0x16c422985ae912b 0x22661a78494912f) (w 0xbee17d82ff0c91 0x14d42ac83f10c91 0x1ba437882fb05ce 0xbee1a783ad0e1e)) (q (w 0xb0a17fc07d0659 0xdbc22845358346 0x227601581729137 0xad244fc205056d) (w 0x1b32450c2550306 0x14743b146cd80fa 0x1014269854e8ec7 0x180a202c2270426)))))))) (q (q (q (q (q (q (q (w 0x19e2269c6ed0ae2 0xb7c3a0454f8e62 0x22122b8c2d705aa 0x228e14d873183be) (w 0x1a6e14c83bd0d35 0xe02452c2170869 0x83416148a78162 0x1a5634a83a29153)) (q (w 0x1154147825b0149 0x7ac04940a588a6 0xefc264425b83e2 0x22b614b849c9157) (w 0x1412027c04f02e5 0x22aa457c3c3077e 0x201c0fb48ab8786 0x71406e824c900f))) (q (q (w 0x22c620e886c81bb 0x70a382c70505cd 0x760fb81f9003a 0xf0c1df83330a11) (w 0x1584377833b0772 0x72284c2b709e6 0x13ca00ec497098a 0x48c369475d8eba)) (q (w 0x22ce22e847c8da7 0x194c2b284610f29 0x11743be456588fa 0x104222ec56508be) (w 0x13942a282790aee 0x4940ce804e88bf 0x1afc36f4565853a 0xbd427e45778ac2)))) (q (q (q (w 0x1041b1809b0036 0x5a41ef847d063a 0x157c0a8814f02d6 0x139425984a10a56) (w 0x4441e2827709d6 0x14743914041852a 0x53e25b816a8137 0xc7625b84f11141)) (q (w 0x9da1b1c3bb0f99 0x110c24444a18222 0x7dc11d82748967 0x1b7e20982b289fb) (w 0x13f632e84e509f9 0x19e411a8237100d 0x13f614984fd09e2 0x87233cc3b908f9))) (q (q (w 0xf94200477d8172 0x19ae33581f88f2b 0x1a941dc811d0aed 0xc2439e46a5823a) (w 0xb6428c838e8e7b 0x6f4284840e871f 0x13c42a281d7082a 0x6f61498205056e)) (q (w 0x582207c1d704e9 0x1f43374509834a 0x1f361de85768a33 0x75c33984e704f1) (w 0xc7c021805a89cf 0x9e423f80cb019a 0x128c2b0854702a2 0x14bc29484c1096a))))) (q (q (q (q (w 0x220a021c111052a 0xc6c23f405b825a 0x54612987db0992 0x169a129c3330c7d) (w 0xccc31c431b8532 0xc0e181803a863f 0x1c2a399c10f0e65 0x1dc08d470b8226)) (q (w 0x22d61b987be900f 0x190c45bc3330c55 0x22ee434858e9173 0x165a45ec07d02d9) (w 0xeec385459788a6 0x22fe19986408e17 0x7ea460c16b10ad 0x230e278865d047e))) (q (q (w 0x23162d682990c85 0x231e2d681130c59 0x1f40b583bb0135 0x170c463862d0c72) (w 0x26c3f748c98b5a 0x232619988c88137 0x52465c4550b61 0x233e09688cd8252)) (q (w 0x53a468c4c10fdd 0x169a0a7c4f1021e 0x1a92469c61f022e 0x9e246ac6970526) (w 0x13dc27582b703ea 0x232e465859e83eb 0xa1a46bc21110ed 0x199c46248d983be)))) (q (q (q (w 0x4f436548db856a 0x40404b48dd827e 0x24005814a8203 0x23860f7832a91bf) (w 0x2a619580a910b9 0x21761e480c102b9 0x8de11b82390d99 0xae4363c8c30d8d)) (q (w 0x114c31346cd846e 0x238e22a85e09187 0x7f2472c3b908b9 0x22ba0d9c1b50366) (w 0xc240ee41b58662 0x22be203876c83bb 0x15b2054c0a902c1 0x17ca473c191032e))) (q (q (w 0x71426f48e98666 0xe8c16583a091d7 0x188c20a86248597 0x23a647485ec91db) (w 0x10ca477c1910b4d 0x23c6218877d8efa 0x11ba313c3330c4d 0x6042d1442b8856)) (q (w 0x1cee0eb873a91e7 0x1c2a47ac3bb0b45 0xeec39148f78302 0x23e609685fa8e47) (w 0x148a47dc11102d5 0x2346391818111a2 0x16a403e8181111d 0x17be2f7861f0b7e)))))) (q (q (q (q (q (w 0x15b2471c8e30c5d 0x18ba47ec181030e 0x18ec32385b10fda 0x4442b4462f8bee) (w 0x17dc32385b10b8a 0x1fbe3f785ee8fdb 0x9a416081e70f39 0x15362a685c691ff)) (q (w 0x24062f981d70c71 0x42e070810b10ed 0x1fc647e87f10add 0x23f62f6807d0b6d) (w 0x151a481c1ab0d3d 0x1fbc2d049058302 0xf7a3f7c88f0b43 0x22a23fbc7f70a5e))) (q (q (w 0x324482488f8536 0x1a9634b86a4920b 0x241e2ca81950c05 0x24260c481850b15) (w 0x242e0c481950b0d 0x16442c485190b0d 0x1154320490d8b1e 0x1612488c5e5121f)) (q (w 0x1672489c1850302 0x24564898587031a 0x245e2c7838d0c51 0x195632a89198666) (w 0x22a248dc1a90a75 0x17da454c53b0352 0x245c4868519071a 0x83429a48439086)))) (q (q (q (w 0x16dc47e85a08a6b 0x24361e285b08b43 0x245e2d383c50c55 0x247632183c50b59) (w 0x18a2486c90d0c8d 0x19541ef48c39186 0x61c0c98586923f 0x15bc0c2856a9243)) (q (w 0xa9c454456f9242 0x2486476862a9153 0x14ea491c41b0666 0x6342d649258346) (w 0x23b423f49278b2a 0x147442c49298c56 0x30a496c16b1257 0xdd60ad816106ea))) (q (q (w 0x1a7a497c20d0a75 0xaac3dd49318352 0x24ce01583da8f77 0xecc0b4865f123d) (w 0x10e249ac3a9021e 0x24e6430893787f6 0x1922215c3ef0855 0xe1249dc86307e6)) (q (w 0x24f612683ff87fe 0x91c49fc37b0801 0x10ac43e893b08ca 0x92243ec34f1272) (w 0x24d41d84937926e 0x6a41b683dc926b 0xfe4382493b8a76 0x1c5c49d864905da))))) (q (q (q (q (w 0x1a7c49a830f00aa 0x21f42b889370ffe 0xd3c3bc893d0192 0x5a403e88228e0b) (w 0x614382487d82da 0xdbc324470581e6 0x156c21a83f908a2 0x1ddc1cd493b869e)) (q (w 0xe141c082ed07f2 0xd3c49d87778486 0x1c16079870504ca 0x13042d086570bdd) (w 0x7a40b1493b8a5e 0xafa4a0c2a7057e 0x250e106809103da 0xf544a0c9410359))) (q (q (w 0xe6c170869f1286 0x93401a80270706 0x9e46f80ef0dea 0x237e318893b123d) (w 0x237a49dc91b02c9 0x237e064869f1236 0x21841bc83f510c5 0x9324a2c2650496)) (q (w 0x1d2c237837907ea 0x251e132894510ce 0x218c4a4c3f306fd 0x252c232893e9297) (w 0x24dc123842b0862 0x10ae1328947127a 0x14bc03684c10fdd 0xe1c18083df0122)))) (q (q (q (w 0x149c397862e8fdf 0x18c425c84b70d2e 0x17bc08e87268c5f 0x18c431788430b42) (w 0x156a2f7c18501e6 0xc8402c462f87f6 0x21c0f083d502a6 0x18c0d482bf1276)) (q (w 0x9c00a869f054e 0xd4c2b880f30186 0x10ac19f85ef0692 0x83438440278e0a) (w 0x13040b6853b00da 0x247c170852f007a 0x18c49d83b307aa 0x93c06480ef002a))) (q (q (w 0x15c42ad83fb054e 0x204c20047098186 0x18c173852d0e5f 0x6a4011452d80d6) (w 0xf54170853b041a 0x90c153852d1276 0x30c384842f0482 0xd4c2b880f3004e)) (q (w 0x10ac19f85ef0692 0x24f2013c705030a 0x61421580f311be 0xdfa296c0270e0a) (w 0x10d41fc845106de 0x3cc29687770ab6 0x10da013c0270856 0x219c237442b86de))))))) (q (q (q (q (q (q (w 0xe241c582cc88a3 0x1cec1d083df014e 0xc6434b86bf0a4e 0x195c38984b9096e) (w 0x29e08e83b9030a 0xe0a237c1a90c19 0xc0601e871f0602 0x14b610b89451271)) (q (w 0x2bc2f7c0ef09bd 0x156c14d88a3050a 0x21e2296c2170a5a 0x92c1ed826507f6) (w 0x17ba296c52d042e 0x14b401345ef81ce 0x9941fa87ca804f 0x13b2382c8610c1b))) (q (q (w 0x1c12276c3c50222 0xc3c3864705804e 0x21ac38247098e1e 0x1fb431d4705804e) (w 0x114c12989168e1b 0x1a5c293870d123e 0x11bc43e84b9096e 0x9c29d818501e6)) (q (w 0x932129c7050192 0x250a306c2650c1a 0x2e404583850e3e 0x2e61258221001e) (w 0x245a382c4530c7d 0x2432386c3df0666 0x1c4e1ef870d0e0a 0x191c48680430b61)))) (q (q (q (w 0x6142fb86190ba2 0x16bc1e280428ba3 0x185c2fa85cf0c8a 0x10e0c285d108a6) (w 0x247c389838d1219 0x1834046846f0086 0x9c079818504a6 0x83442f40438a76)) (q (w 0x8343d8408d8a76 0xa14399871284a7 0x94c121829b08de 0x61404680c90a76) (w 0x14ea2e8c0270086 0x102420045f784a6 0x77c36482f10f06 0xa1414382150482))) (q (q (w 0x230c03e816b021e 0x11bc389852f0982 0x17442fb829b0a76 0x9c021808d07ca) (w 0x1c143204043830a 0x17de46183330ba3 0x252a306c4530c81 0x994238844f06d2)) (q (w 0x24643204619870e 0xe3401380f30c32 0xde421840278086 0x19841fa83ef049a) (w 0x1ffa021c4431122 0x24dc49a83ad00aa 0x3bc06486a3069e 0x187c38585a680ab))))) (q (q (q (q (w 0x15430cc6690666 0x12dc29383df0766 0x32429d87bb10fa 0xd3c49e40558086) (w 0x219c15488148c8b 0x1541258647927a 0x14437b809080ab 0xdfc21a820d00be)) (q (w 0xfe42f789350e12 0x324401834f05ae 0x17b436f86228def 0xecc33483330916) (w 0x12dc373852707be 0xf84237887d0972 0x47430f46df8a76 0x5b40b4807d11fa))) (q (q (w 0x118c20181c68e0b 0x10e421d837906fa 0x155c12886df0912 0x149c1ef83b30976) (w 0xaa40648705096e 0x994121853b0dee 0x1dd41cd41c780aa 0xe041c282f907f2)) (q (w 0x187c1dd85a686fb 0x14ec23787ef1192 0x1a8424582bd03e2 0x22a41eb41f18552) (w 0x19f41cd82e103e2 0xdf41a4834f049e 0xbb439741f184ca 0x1224243832705ce)))) (q (q (q (w 0x90421788670552 0x1ad41be834903e2 0x154132864d038e 0x156013818501e6) (w 0xe041c282f90735 0x10e0218654838f 0x10c0f8c2650ca9 0x10e013805501e6)) (q (w 0x15643183f510d9 0x1e643f987090281 0x1a8c02a839506f2 0x18642fb80e70192) (w 0x12dc29383df0766 0x32429d87bb10fa 0x90613285f68283 0x10c01381850282))) (q (q (w 0x24f41fa84508283 0xbe60a0824d0496 0x2e405a89410d3d 0x71c1b8836d0442) (w 0x9340e2824b0702 0x3cc12582f910ca 0x10c12081410086 0x19541c380548173)) (q (w 0xbb43ac405581e6 0x3cc0f880548283 0x242021c0430172 0x21c422640558096) (w 0x15540e340b98dca 0xf6c30581c5002a 0x5a40b580c900fa 0xecc1ef852f0982)))))) (q (q (q (q (q (w 0x79441b874f0fea 0x85c1428053021e 0x14020f8c29f110a 0xe1c1c687c10f36) (w 0x3cc0f281f10fea 0x85c1428053030a 0x9c021829f110a 0x2e41d3848883e3)) (q (w 0xa0c3c08243059e 0x112c429841903ca 0x10c14f808d110e 0x13aa013c1f1004e) (w 0x9c41040438f5e 0x13b44988584804f 0x164c2ca833d0ad6 0x9c046c5890b36))) (q (q (w 0xa5403784e68173 0x18e441285ad0afa 0x15b20f8c6430be6 0x90619e857309da) (w 0x904141c33d0b05 0x7fc0d581f10cca 0xb3e39087910f7a 0x20942d680430ad1)) (q (w 0x190c2f98639054e 0x92c26089048087 0x1041ef82110a5e 0x18cc15385ab078a) (w 0x17c431e860f0b96 0x1bc10384e685f3 0x17e42d985830222 0x1e740d5806f8482)))) (q (q (q (w 0x10c17c82a703ce 0x81e05c82cf051a 0x81c0bd869d0f79 0xb3e01388ba840f) (w 0x90426e86730bf1 0x1c3403886650a5e 0xafc0d581ff03e2 0x1682120c7210582)) (q (w 0x128c43b8211081e 0x18c41ef852f0982 0x90417c828d054e 0x32432242c1859e) (w 0x1c3429784c110fa 0x9041608043054e 0x5ec34f4241859e 0x84402042418482))) (q (q (w 0xb0615387208423 0x18dc2fa82110b5d 0x114c43b86170b9e 0xdf610682c48423) (w 0x7fc0f882110505 0x1bc02141f18b02 0x7c415f828d05f2 0x240c013808d0582)) (q (w 0x904013808d040e 0x10c0c088968087 0x9c04682070582 0x15fc2e840438482) (w 0xbf2037c58108a6 0xdac06241f181c2 0x38443b83810212 0x426106879c818b))))) (q (q (q (q (w 0x42a103c53b0356 0x7c417681a70076 0xe0412683830692 0xe1c37080e10f36) (w 0x6ac49880c48077 0x9c01d80b9018b 0xe0201dc043070e 0x1b84070887710ca)) (q (w 0x31404640b9870e 0x10c1c3803b0172 0xb042c3403b804e 0x103a021c03b004e) (w 0x1bbc2b384a311ae 0x16741e282950b86 0x9c2c385c10086 0xee01d85b70b8e))) (q (q (w 0x10e07087a10d0d 0x11bc370408d8732 0x2e6013803b04c6 0x14ac2af88b307bd) (w 0xf142b484eb09ca 0x16140888593052a 0x166c2cc80b91226 0x98c13285870b12)) (q (w 0x188a01dc0270076 0x191c43b40b98666 0xec167826301c2 0x98c12985808077) (w 0x31616782070076 0x3142cb852d0075 0x18bc3c4410b804e 0x94c0374111842e)))) (q (q (q (w 0x42c22d82630222 0x7e2037c03b018a 0x24bc42940c58cfe 0x22ea01dc06f0076) (w 0x9e013803b04c6 0xdf201dc0811019 0x9c037c53b0346 0x212c07681768217)) (q (w 0x7c637a86c88223 0xe140e383fd0855 0x84609c8898840f 0x212120c42f0801) (w 0xd3c3b24253809a 0x1f0410388388507 0x3b4088821906a6 0x68c085826504c6))) (q (q (w 0x5ca103c0270a76 0x94c0bb42638246 0x17da129c0ed02e6 0x42e0858265040e) (w 0x1b4a103c0db1015 0x2c443a42658336 0xb061f4830c857f 0x292167c6e90f6d)) (q (w 0x60402040a58376 0x6ee0ce872c8083 0xd8217cc2930a9d 0xbc3fe42fd8322) (w 0x784161430d8eca 0x1343c281f086c3 0x7c6076817302ee 0xf7a1b5c2150029))))))))) (q (q (q (q (q (q (q (q (w 0xb7c39f438d8772 0x1d1c0a443a785a2 0xd3c1d443e982e6 0x10ae14a84a08803) (w 0x1d92225c10b0bad 0x1136026800b107a 0xe141fe889b086d 0xd4c41c87c10432)) (q (w 0x5dc026844d0d92 0x93a226c0ed02e6 0x71417884090482 0x5dc36487650f06) (w 0x7c43e981730246 0x1dec17341f181da 0x7c60f8844c8483 0x70a204c3870ebd))) (q (q (w 0x12641f184cf0006 0xfac1594003836e 0x8940e4800307ce 0x19cc39d827903fa) (w 0x1a5c37384d903ae 0xe08e84b9097a 0x21620dbc69310b1 0xc28c41c9822e)) (q (w 0x854444400380fa 0xb6c16a83a6844b 0x10d41b781c6874f 0xd4c3e0821901ce) (w 0x242448585b886df 0x24402e81ae87cf 0x64c2ba43eb812a 0x11460cd87c4889b)))) (q (q (q (w 0x19e2231c05d0a11 0xa1a243c3b90d16 0x23e224cc1df0546 0x16e40c085a30252) (w 0xdac14244a1906a 0x4cc09284fe86d7 0x14bc27c866689cf 0x1406226858a89db)) (q (w 0xe02284c8f30b71 0x4d43aa452d870e 0xd6407981c68a9f 0x145c254834501a2) (w 0x6c0518441000e 0xcfc26086570cde 0x4741ef87270a5e 0x1fc2538496800f))) (q (q (w 0x82c104828f0036 0xad432b866f0666 0x148c27c84c10572 0x10d203fc11d0742) (w 0x39c3d440a38692 0x8261d3801481a3 0x1672105c8f50bfd 0xd1628481910312)) (q (w 0xd662fe81890b79 0x13ba1d3c3cf0759 0x128409484a78312 0x129c2fd44a9868a) (w 0x13be01c808e894f 0x58a284c2910111 0xa4c22e437786ee 0x4e42a745178772))))) (q (q (q (q (w 0x2d405b84388a9f 0x65c0ca856a8aaf 0x4dc0c884e68ad3 0x4b425444a18942) (w 0x64427f44a9868a 0x168c0c7857489cf 0x1d3413b456b91ce 0x15ce27b84eb056a)) (q (w 0x28a186c00b0619 0x86423540a3888e 0x4f410a87f8888f 0x15d618783a888d7) (w 0x15fe16a82d106fd 0x161e187813f075d 0x13d6333820509e9 0xf9426f85ef0ea1))) (q (q (w 0x15d62ba87168b13 0x21bc10b81370d61 0x94e08882528b2f 0x1c5a2ccc0eb0eb5) (w 0x1f0a1a6c2e5069a 0x15fc407459b81ca 0x14e420545a18c92 0x4cc09b84fa8817)) (q (w 0x16be07587e68a73 0x20022d9c61505cd 0x172e16b82d50026 0x30a2e7c10f04ed) (w 0xc8418840ad815a 0x174636d82788623 0xbe017802b0705 0x17f430384150b49)))) (q (q (q (w 0x180c2d185ff0c02 0x17be22a863a8b4b 0x14742f8c11d0741 0x75c27e451d8cae) (w 0x17be2f785e289fb 0x18022fac1890d6d 0x6242ff45f78312 0x65c377857c8bf3)) (q (w 0x99429d460f8526 0x8e405083e28c2f 0x195c13b81cf0446 0x130425187a5056a) (w 0xa4c494856709f2 0x188430f85fd023a 0x17e42df42238b7a 0x17de2fb85c087c7))) (q (q (w 0x1a522fcc1d70bad 0xa561848117052a 0x1e2a30cc7ab1035 0x73c2e6863506ba) (w 0x8b43cf86ef0cf2 0x1054139462f8526 0x186431786030dde 0x13e442c8309073e)) (q (w 0x149c2a2851b0a5e 0x9ce1ef85290ac2 0x88a30cc333120d 0xb0a111c62b06b2) (w 0x1584494828d125e 0xecc48d83df0a52 0x15e2317c3d9070e 0x16f4317818708de)))))) (q (q (q (q (q (w 0x1cf42e1462f87b2 0x11542ee46338c5a 0x228406786508c6f 0xb8417183d48c7b) (w 0x1044308839e8c8b 0x139418481d7081e 0x18a2308c5450a36 0x7d4337464788ba)) (q (w 0x17c429185210982 0xa4c49441f5823a 0x7c42ef46518bfa 0x18a4323845502f6) (w 0xa4c138841d0446 0x195619989108c8f 0x5ec0cd85170b01 0x7c632a827103e2))) (q (q (w 0x20c40c4845d117d 0xf64149864703e2 0x7c6420881d0766 0x195222ec44b0d4d) (w 0x7c422ec45d0896 0x1606149881c8a2f 0x191e37786110abd 0x81417c82510921)) (q (w 0xbe647686250bfa 0x8741c183f10865 0x183c483811101b6 0x11b4128879f02f6) (w 0x157c23e843b08e2 0x166c31c861109e2 0x124619982710bae 0x124430186470c01)))) (q (q (q (w 0xbe62c085d705f2 0xe7c248c3310599 0x1e2a307c4f10a36 0x1e7c3d2822d039e) (w 0xc24139835f0c1e 0xd7e23f847d082e 0xe7c1ad832f0921 0x9cc1af855f0a36)) (q (w 0x28413b435f8612 0x12e432b835f0946 0x47446a81890a46 0x173431a85c30c66) (w 0xc7c1998603083a 0xecc2c082f90446 0x88e28b845b083a 0x16217cc0b10a81))) (q (q (w 0x1a9425c4059810e 0xd7e19487e4810f 0x105e23683f10861 0x29a23fc859063d) (w 0x22a41ec40a7819e 0x1d2c47842238446 0x150620b837e8923 0x88e45c82231081)) (q (w 0x163c32881950d15 0x186413945818bfa 0xe642c0883f063e 0x10741d981f108b6) (w 0x17020f8c223070e 0x1f4c08842738ed2 0x19dc0a981768223 0x1954353458181da))))) (q (q (q (q (w 0x14ec10680228c1f 0x1792323c329033a 0x18e42e18635014e 0x10742eb83330b2a) (w 0x29c01385d6814f 0x19141ec86470c5e 0x21041cc836d07aa 0x9e0f882230a2e)) (q (w 0x15ba053c1850b85 0x18cc31c41f188de 0x145e184871c8447 0x1742013c0271171) (w 0xa440c5826103ae 0x234c2d3858f0c46 0x16f22e8c5fd0c52 0xd8a28ec61f0a3a))) (q (q (w 0x9e419f84eb0a42 0x174414881d70ed6 0x17f446985a70c46 0x7242f744eb8c3e) (w 0x72628d88e31196 0x174635b81911195 0x247a275c4eb0bad 0x43c1d0851b0a4e)) (q (w 0xcfc0d880810cee 0x3b41c082530412 0x6c63c7859b0caa 0x17be08b82910d29) (w 0x94c317c19f0a75 0x13ac3c781b10caa 0x6c6275883f0b36 0x17443c7859b04a5)))) (q (q (q (w 0x6c61d981b102f6 0xbb41c180ed0d4d 0xbb43b642538eda 0x94c32a80ed0706) (w 0x1fa0d8c0270362 0xcfc00381f508c2 0x3843658381007e 0x11542c7879b0f82)) (q (w 0x189414880890d4e 0x18a42d385bd06b2 0x188430485c90bfa 0x14242c94007883a) (w 0x146c42c85ab0c76 0xad203fc91f0a4e 0x16b4320829108c2 0x1c9c29184f90666))) (q (q (w 0x3841c0833f0742 0x225432a881b00fe 0xecc4208345000e 0x5043b640078362) (w 0x9ca03fc3b30a3a 0x12942d941418be2 0x149c48f833301c2 0x1fc32a81410a36)) (q (w 0xf4c1e88241067e 0x1ab203fc3b3004e 0xbb41c180e10bea 0x9c03f83e70eda) (w 0x1e42080070362 0x1fe05f80d7020d 0xbba083c2e10f71 0xfcc1c1414181de))))))) (q (q (q (q (q (q (w 0x36c13541b181da 0x87435c83f10706 0x110c23686610362 0x16400a41b18b36) (w 0x6bc135879b06be 0x25c29d40598652 0xfc41c180fd01f6 0x164133821d0d72)) (q (w 0x204419481e70d06 0x15041a9836707ae 0x110c23686610622 0x9c00381b1028a) (w 0x110c23688af04e2 0x1402003c027000e 0x117400340598ad2 0x146c199822281f7))) (q (q (w 0xd9c1bf40fd8a4e 0xc9c20383f105ce 0x11b424882a90fea 0x9c400380fb0886) (w 0x1f5c2d34007804e 0x6c647785fc81f7 0x1a9c1ef81c90a4d 0x14ac2b941c98ba2)) (q (w 0x6c414881f587be 0x88e2fe88d30b4e 0x19dc2b684471095 0xcd4087811707c2) (w 0xc2442c81d70822 0x18e410287d68483 0x902129c6010b56 0xf7c293851b0a8a)))) (q (q (q (w 0x9ce33686028483 0x207c08783330d2a 0x75c184824102f6 0x22540db83de8483) (w 0x175c1298241068a 0xecc0e480e10446 0xdb4083839b070e 0x8142eb4107800e)) (q (w 0x17fc2d4862d0ece 0x1c1c383b3020e 0xf7c27685d6820f 0x18942c7819504c2) (w 0x14ea0dbc5fd0c52 0x88e2c081c99096 0x88c48580fd07bd 0xdbc0db881b0766))) (q (q (w 0x196c1c383b30c1e 0x9c08383d3000e 0x234c13c40fd88ba 0x14bc29384a30c22) (w 0x18640d8410783ae 0x94a0dbc3df0363 0xe1c0db85d7020e 0xdb4408828d0732)) (q (w 0x9c00380fd0886 0xdb440882a90766 0x1c07e80270886 0xe54013876d1082) (w 0xf52003c00701fa 0x1cfa013c2dd05be 0x172c21880270886 0xb6c16a82d105be))))) (q (q (q (q (w 0x1e138800705ae 0x5f207ec31b0c55 0x1a4444f41078226 0x6de45388468227) (w 0x15ea111c0df0f05 0x90619a816b1256 0x147a129c6750aa5 0xb461c08383067e)) (q (w 0xf6a16dc32f0599 0x233216fc1c501de 0xbbe44287b300a6 0x1b42188c2df0542) (w 0x4a426f431b824a 0x23a4188860e86bf 0xc7a188c00707b2 0x23b4206436f8612))) (q (q (w 0xc7a1cdc62b0c46 0x90442b43d18a7a 0x65434787488483 0x17f431285df0b1e) (w 0x18e43a4859287af 0x151429b86010bc6 0xf7c297852709f2 0xa1c1ba81d502f6)) (q (w 0xe1c1f084df025a 0x104409487e08823 0xd7e096835e8823 0xf5a196c36f0659) (w 0xecc17785d70822 0x1e641948399070e 0x14cc038824086df 0xecc0878153011e)))) (q (q (q (w 0x170428b85c28483 0x13042a288bd0b8e 0x5ec1ef852f0a4e 0x175c1eb824106ea) (w 0xe1406480eb004a 0x2c17882df0eca 0xe643cc832906de 0xf844748563070e)) (q (w 0xecc00383d90622 0xdbe1af82848483 0xe2c27985610461 0x163c1eb83590e92) (w 0x17f447686250bbe 0x104631086090c56 0x14cc03884c11181 0x54c1d0808f0a46))) (q (q (w 0xa14248c3b3021e 0xbc06f80250822 0x116c1d9878f0f06 0xf9c1ef44a58bae) (w 0x4941d0851b0a4e 0x7541e844eb821e 0xe641eb84eb0512 0xb7c2eb84a5070e)) (q (w 0xf5418b832906de 0x90419f8367085e 0xc441f088e9083a 0x9061d9800707b2) (w 0x6540b98265040d 0x13e429d889f06b2 0x18942ea89290ace 0xa8412042898bfa)))))) (q (q (q (q (q (w 0x9061ec800711d2 0x13c1b7c19b0a75 0x4a4365404f824a 0x77c36543d1825a) (w 0x1bba217c7e1050e 0xf4421741138226 0x107402784110446 0xbba208c5d508b6)) (q (w 0x1046208842f85be 0xa340aa81590511 0x22320aac3b30822 0x77c33a4159885a) (w 0x23a44678285050e 0x12440ac82848513 0xbc19f80df004a 0xa243c787370f06))) (q (q (w 0x23a40aa83290bae 0xa84474842f062e 0x233c129402591d2 0x56606788bc82ab) (w 0xa162f285c30b2a 0xf7c29784c10666 0x3c1ba817b0513 0x175c1eb8155119e)) (q (w 0x13c1cc82ef070e 0xf7c349847e809f 0xf5c087812507ce 0x1b43fb4155870e) (w 0xa1c269817903aa 0xa240bd819b01d6 0xf5c0aa837502f6 0x13c00582df0bae)))) (q (q (q (w 0xe641c383290766 0xf5447480250542 0x1c18882410ab2 0x223a012c84107b2) (w 0x2302027c6dd0352 0x130410680710ade 0xa1a0aac47f0a46 0xb0c0aa810f03c2)) (q (w 0xa741d9804f1236 0x23a42b285d7039a 0x1c01283111082 0xdcc446402587b2) (w 0x5563cc87ac809f 0x1802120c00711d1 0x1ca204dc5a30136 0x6442d6428981b6))) (q (q (w 0xf560c485c48623 0x17fa208c4c10a7d 0xdb4027409b8136 0xdb61518810809f) (w 0x183c2218241009e 0xd9c1b6404f804a 0x90402783990a82 0x13e012860f0886)) (q (w 0x1e6440883670a81 0x13c14f8893064e 0x9430784430482 0xf4c2218154809f) (w 0x94307804f0eda 0x5561518730809f 0x90401282df0412 0xfe42c44209809e))))) (q (q (q (q (w 0x824005800f088e 0x55426f4209809e 0x22941a9811505be 0x13c10482410886) (w 0x1c4431b4025804a 0xb5400680110026 0x10c4221861b05ae 0xb5c16a85eb004e)) (q (w 0x135a003c007004a 0x51c37440258612 0xae015830c804f 0x8dc10286c70ccd) (w 0x18fa027c07d040a 0x1740ae41158c4e 0xe241c58504828f 0x82644f85d682ab))) (q (q (w 0x2460488065035d 0x110211bc3b30ddd 0x4c444142418196 0xdb6335816c861b) (w 0x1b521e9c1cb03ed 0x27c023801f0396 0x5b40b581fb03f2 0x72e11484c109ba)) (q (w 0x1102217c1c303f9 0x7e404f801f008e 0x197445e816b03f6 0x25200fc07d096e) (w 0x74c16040918122 0x761e9801c812b 0xada0e9c1c10d9d 0x72e27c82b90396)))) (q (q (q (w 0x32c07a809d02d1 0x5740818096813b 0x48c0ae41f980ce 0x1f42ae42c180ba) (w 0x6860d0817287a7 0xeec223c2050d65 0x12460f6809688ff 0xa2e10a80af0515)) (q (w 0x2ce09e80b31091 0xe7a11bc28d046d 0x3942fd44a58d7e 0x79c24844d781d6) (w 0xc14087855c8923 0x13ae35183a90fe6 0xe9608e83a50cdd 0x18f2276c1370931))) (q (q (w 0x5fc2d345018306 0x142614682a1056a 0x1b3228bc0bf02b9 0x1fd43d3451d80fa) (w 0x1b5228fc1e103d6 0x3d40e88019045e 0x5b407b82b9013a 0xea442a83ac8033)) (q (w 0x3de0bf8550813b 0x746094812d09f5 0x13ea00cc0190569 0x7da117c0e701de) (w 0x1d8c08341f7840a 0x10ae34c842a8753 0x56a2a0c1a510a1 0x85441745518252)))))))) (q (q (q (q (q (q (q (w 0x23c0a981ae8ab3 0x7ac0f482870916 0x54e151809103c2 0x54e0a9820d10a5) (w 0x5ec2b7837d07cd 0x1566077855883d3 0xdde45a83770f7d 0xd5a14cc2990225)) (q (w 0x3840f4436986d2 0x12620f4c24301da 0x11943ca455d825a 0xb941e588110ac7) (w 0xf2c2b184888797 0xdee008879906f6 0x1124008841909a1 0x15741bd847508e2))) (q (q (w 0x90c10b82470ab2 0x24b431643cb8916 0x134619985c30c72 0x1346268807d1061) (w 0x83c070887302a5 0x12c0f9810b0486 0x11d40048287009a 0x91c1bd84710902)) (q (w 0x90c2eb855d0796 0x54e10b855901da 0x15640a982810931 0x83e1bc874282a7) (w 0x156409681e11105 0x91c0ef81f2848f 0xca4193820f07b2 0x22d423887990642)))) (q (q (q (w 0x54c12185590022 0x3fc1b880c283e7 0xddc0b1816108e2 0x127c4154247842a) (w 0x5a4476810b097a 0x13442de86250c56 0xa1c087813f0c62 0x1f240ef84030192)) (q (w 0x4b403182468217 0x156410b81f30216 0x7a42eb824301da 0x20a4312406382a6) (w 0x16c10783d88217 0x11c43cc83210932 0x21ea0a9c0110906 0xeb43cc84710932))) (q (q (w 0x11c20f4c0110b0e 0x11d44a4836506d2 0x9fc13e815303d2 0x85c10a855900c6) (w 0x23dc31641f38486 0x26c2fe420f8b5a 0x20841078447105a 0xe1c14680c9068a)) (q (w 0x54c0f4863103e6 0x175c031827f04fa 0x90c10b855901da 0x18c13f827d0dfe) (w 0x169c47b861e8137 0x16fa107c20f0666 0x170c2dc859d08fe 0x26c14f8345041e))))) (q (q (q (q (w 0xa3406481f3070e 0x9fc13e815303d2 0x156407685d700c6 0x9fc44182170486) (w 0xbfa031c06304fa 0x24a04dc8bd0d86 0x197c413405f80be 0x7a61e985d682a7)) (q (w 0x25620d82f70129 0x151a0f9c4430f8d 0x18c4377420f8856 0x17c421186788487) (w 0x1afc2b08277048f 0x19bc08e84b90d2e 0x18c126427d8772 0xd401983da80c7))) (q (q (w 0xb601689328067 0x93614581e3057d 0x1c420f1c1e30df9 0xafc00a84df05aa) (w 0x78e0f187b284ff 0x93c0f183fb0aad 0x93a126c217049a 0x16f2140c21707f6)) (q (w 0x17f431585a70d36 0x4dc09f82a30c3e 0x1dfc00a8731025a 0xb540f1824d0896) (w 0x10cc21d8711067e 0xc2140c2170502 0x187c28488dd04a2 0x12e425b87cd09e2)))) (q (q (q (w 0x18ac2de817f02d2 0x43c14685fd0b4e 0xa8c10b82a10aa6 0xa0407680c90896) (w 0x1cc4077827e8063 0x922018c2810062 0x67c0b9406380c6 0x1e640a0419f81b6)) (q (w 0xacc31c414185ce 0xa061d383448493 0x1142145c4430861 0x66c16042b38242) (w 0x9fe398827e857f 0x165a160c57f0f9d 0xef414a42f78012 0x2ce00780b2852b))) (q (q (w 0x7e2190c1e70a3d 0xac40a841f9834a 0xac603e85d682a3 0x137a0ccc1270331) (w 0x22641c2813505e2 0xdd2108c34f0422 0xbe421a40498092 0xc9e222841685f3)) (q (w 0xca639c81ef0965 0x21e14980870ce1 0x52c0a2804b02c9 0x187c08e85ec828b) (w 0x86c21c43758b7a 0x1340a5437786a6 0x5ec0b0834486f7 0xef61ea8604874f)))))) (q (q (q (q (q (w 0x1fa1e5c3330d4d 0xee4315407f8cb6 0x170c03e862487a7 0x5160a2815e87ab) (w 0xf7a0afc3d30c3d 0x8b424b41b5836a 0xf4e15b82b5039e 0x14da115c2f50455)) (q (w 0x2fc2a842f583aa 0x38413387a087b3 0x169c14885fc87f7 0x106e0eb8622882f) (w 0x108e2c882550bfd 0x572215c0510655 0x5fc2d640ab8156 0xbd4143417f8b86))) (q (q (w 0x37613380dc85eb 0xadc15a822b07bd 0x12dc25884f10a4e 0x1a223c2910972) (w 0xd8414344518de2 0xa4434280f686c3 0xd241c983808523 0x16140c8858a88ff)) (q (w 0x120e22986048903 0x1cb224bc00f0185 0x201224fc127113a 0x226410881350276) (w 0x48c040817089a3 0x147e22a864c8a13 0x11c20d0c0db0341 0xd24222838105f2)))) (q (q (q (w 0x110c3be828a8a6f 0x1be234806e8517 0x3941bc821d086a 0x115c08a82710a3e) (w 0x87421945478466 0x8760ce81730242 0x5241a980b5086d 0x24940b98177009a)) (q (w 0x151c2688271043a 0x1bc1198457022a 0x1ac37d406f8a3e 0x24941f4406b833a) (w 0xe141a980c300d6 0x8443cc800707f2 0x4542a386b500de 0xe441cc827108ae))) (q (q (w 0x45c2c2406b8a3e 0x8d4211825504ee 0x14bc27c84a3056a 0x18c42d283df0d8a) (w 0xccc2a2824880df 0x30e1ef83d70a4e 0xccc10280fb0c3d 0x175c06186690416)) (q (w 0x1c03787390826 0x8cc28f8399070e 0x115c08a83e100d6 0x39409c84de8187) (w 0xd3c268870f01d6 0x39430b84de81f7 0x1e6407d80c301d6 0x454119851f05ae))))) (q (q (q (q (w 0x66c284420b88ae 0x3ec061853b0423 0x8cc28f82d70f32 0x82e1058457022a) (w 0x19c041825b0655 0x30c26f853b0336 0x3ec1058315000e 0x45428f82d70f32)) (q (w 0x58210ec23308ae 0x14ec0cd806711c2 0x4841058315000e 0xb5c3cc80fb0186) (w 0x454119821d0a3e 0x6f42fd40c388ae 0x13ec27182c70a06 0x2ac21c420b8c3a))) (q (q (w 0x82c03383530242 0x172c13285990f32 0x454003806f0336 0xe641c3827108ae) (w 0x30c03582330a3e 0x39424a406b8bae 0x1be1a78805026a 0x30c037828b00d5)) (q (w 0x115c08a82710a3e 0x11ca035c53b0466 0x68c02f406f85f2 0xc9c1bf405f8102) (w 0x5d2055c79905ce 0x49c36840c38346 0x9061208154843b 0x174a124c44b1039)))) (q (q (q (w 0x1240ba425b8896 0xebc11b82868093 0x1c74206830503aa 0xedc3554237882a) (w 0x21142c6428b876a 0xafa163c2650b32 0x5ec16342bf892e 0x15a415784811216)) (q (w 0xf243cc85a0855f 0x200c08a42c7879a 0xbe6352811485af 0x112c161832104d9) (w 0x10e408a426d853e 0x7ce0f981148643 0x1ce2193c6890229 0xd4442443b7800e))) (q (q (w 0x24a21e4c13d001e 0xabc2c543d781fa 0x1036184863887d3 0x18b42f283a90b59) (w 0xea62e186430b2a 0x47608e829304ed 0x45213dc23b04f5 0x1074110434f869e)) (q (w 0x108e21881148443 0x452218c4350229 0x10741f244338cea 0x10a6214811487cb) (w 0xd5a10fc41d043d 0x110c08a4357883a 0xd261a48114886b 0x4521aac3550229))))))) (q (q (q (q (q (q (w 0x10b408a435386a6 0x85e10b8114885b 0x45221bc4450229 0x86408a421b8436) (w 0x10e637881148433 0x452221c7410229 0x10743b843db87b6 0x120620e8786888b)) (q (w 0x145224bc6490229 0xc8c08a44e3883a 0x140e3e081148647 0x452284c7a30229) (w 0x10743c94515900a 0x113e20e844e8a8f 0x45203cc41d00f1 0x156c08a45518fc2))) (q (q (w 0x156e35c81148ab3 0x4522aec87f0229 0x221408a45638e56 0x15ee3c481148adb) (w 0x4522b8c5710229 0xbec08a45819116 0x161644c811485f7 0x452259c4b30229)) (q (w 0x107446145778aee 0x28e05181148b0f 0x452015c41d0055 0x155c08a42f785ee) (w 0x1e00381148aaf 0x45216fc2df0229 0x100408a434d869a 0xbbe17781148803)))) (q (q (q (w 0x4522c4c5a10229 0x166c08a458b8b96 0x94e12981148b1b 0x4522c8c41d0f29) (w 0x1b0408a45938dfa 0xc601881148b2f 0x4520f1c1e30229 0x10741b2427f84fe)) (q (w 0x936126811486cb 0xda2016c02d0229 0xcc08a4369883a 0xca619481148067) (w 0x45220ec4510229 0x21c08a437786ee 0x11462688114810f 0x452055c0ab0229))) (q (q (w 0x14dc08a406f80de 0x14de380811489a3 0x45223fc47f0229 0xa0c08a40fb81f6) (w 0xb1e16381148507 0x17ca08ac3b70229 0x99c04643b784e6 0x11360ca844c811b)) (q (w 0x31a2cdc34f1091 0x2ec07f837102ae 0x86c2a883530702 0x177205dc0e51012) (w 0x106424640c78eaa 0x55e0ca82ae81ff 0x23a10dc71b0f31 0x41404b41038206))))) (q (q (q (q (w 0xa741b04105858a 0x129a1b8c1a9058b 0x1cd22a8c00d0022 0x4c03f459d88ae) (w 0x1686225859c80ff 0x211413285990bf5 0xf9c1f4844d0b47 0x44439a444d82f6)) (q (w 0xf9c226856908ae 0x16840d8817b0b42 0x155c0588584889b 0x1d4a16bc51505ae) (w 0x139c2fd4515869e 0x14940cb85fa89cf 0x155e1338686832f 0x51a14ec29d0585))) (q (q (w 0x80c15b4147834a 0x80e1ab8006834b 0x80a1abc799108d 0xad2101c2e5079a) (w 0x13c40a88505115a 0x18220a8c2010abe 0x12122afc6130666 0xf7438b43c7878e)) (q (w 0x157c065888087bb 0x168600383288ad3 0x52011c1e70045 0x4a41af832105aa) (w 0x4a616f8217025a 0x125216ac65902d5 0x5622d2c35101ce 0xb9a0acc183063a)))) (q (q (q (w 0x4ec3e8431d868e 0x16ae04181788b53 0x4422d9c13b01d6 0x1c540b441118336) (w 0x16fe00985508b73 0x3c00582b3109d 0x5a22e0c0e30242 0x17162af816d100e)) (q (w 0x14022e5c3990b29 0xa7c1528603118e 0x12cc48845d1851a 0x174a2eac0070ba7) (w 0x165416f85e50ba2 0x1c07585c301be 0x175c0c282848ba3 0x189416f85c30b2a))) (q (q (w 0xe341ad839e8ba7 0x61419783b905b2 0xbfc17982c90a0e 0x1afc28785270bae) (w 0x174c25c84bd096e 0x189418485d10c86 0x37c07585950b86 0x18e400b862d0c6a)) (q (w 0x159405340178abe 0xe6448389270b2a 0x18541dc89110fba 0x19a43ee40a7870e) (w 0xe643758757120e 0xb261c3862d086a 0xb7c05386431222 0x5c1c2833f0f06)))))) (q (q (q (q (q (w 0x18e4316830905e2 0x190a00bc625000e 0xa3429385d5071a 0x170c1428159096e) (w 0x18942f285950c5a 0x15f2053c9070c06 0xbf419a85ad04ca 0xad41f0840a82b3)) (q (w 0xcfc14684130846 0xb242598115086a 0x14e412981590c86 0x180c48380a704aa) (w 0xe642ca83870c2a 0xc2400385d70bca 0x29e312862d0c72 0xcd42be80810185))) (q (q (w 0x30e30a853904a6 0x16b429d81d106e1 0x30c2e183d511a2 0x5c3168639014e) (w 0x2444053c6250bae 0x10e1338042822b 0x56609e813f09f5 0x1f6413c81cf03b1)) (q (w 0x13e425180f7056e 0xc140f440f78abe 0x14bc1ef891d0dc6 0x112c30183b701ee) (w 0x4c06780cd0bca 0x43c31a85cd0132 0x60409e85f3016e 0x4d42e1812b0b5a)))) (q (q (q (w 0xf0403a84ea81ef 0x149c1ef83b3123a 0x5a425b8331065e 0xba41c3862501ee) (w 0x18e41c283810e0e 0x43c31a85cd0132 0x16b40c080b7015e 0x157c09a85c30256)) (q (w 0xa4411c85b880eb 0x17cc2e1810f1202 0x5fc09e83b70b5a 0x3de09581350c06) (w 0x43c48086630521 0x17cc2e180b5015e 0x4d4301813d0b5a 0x175c07b85e50256))) (q (q (w 0x16b40c085c281ef 0x1d42e58536826b 0x115c22580af1222 0x1d607b844b0bca) (w 0x17941a8822f0929 0x10e207bc075001e 0x3dc22b83550626 0x163203ac075001e)) (q (w 0x4d410740f780d6 0x170a09ec5c30b5a 0xe642c6417f8312 0x17940c0c51f08ae) (w 0x76431787c483b3 0x64429681f483d3 0x180c2d685f30cd2 0x14e4090844b076e))))) (q (q (q (q (w 0x1d40f4810f016e 0x34e0ec80d30016 0xf7a07bc45701ed 0x74a0ecc669124e) (w 0x5ec42241d384a2 0x7d61b7884483d3 0xd8a107c55b04dd 0x16b431681d90812)) (q (w 0x62c2b985210a56 0x112c0718603076e 0x45c13880d30b2a 0x1d431681f50b5a) (w 0x179449380f6822f 0x3de06981f5022e 0x17cc09984570175 0xa341b540bb81ee))) (q (q (w 0x4cc00780130016 0x77208bc0f70be6 0x55416884cd0616 0x7f40ec832f070e) (w 0x13c427b865d0a56 0x19a43128117056a 0x70436784d30566 0x894068824904a2)) (q (w 0x1b405d85e50896 0x20240bc85d702f6 0x1d4316863501ca 0x17cc09980d30b2a) (w 0x17ca05dc55f01ee 0x2c146829305de 0x34e22586030026 0x5ac07bc3d50bad)))) (q (q (q (w 0x94415a84f1096e 0x180c0c482190496 0x35405d85c30896 0x1894001863881ab) (w 0x62411980750c5a 0x2ec2e1844b0c06 0x190c06988c4822f 0x175a069c44b0c06)) (q (w 0x2c17785f3022e 0x45e06a828d0026 0x35408b824d076d 0x101413b40d58896) (w 0x1c9c297835d0946 0x34c1dc838d090e 0x9342f983270c86 0x1d4316809908b6))) (q (q (w 0x180c0c482190466 0xd4c05d85c30896 0x239208bc503070e 0x71c051864301a6) (w 0xd4c07381170c82 0x62410c80750c5a 0x2ec2e1844b0c06 0x34e48880a381aa)) (q (w 0xe8a06ac0d70701 0x12e416686bf0632 0xe2c1dc81690686 0x165432181850712) (w 0x32405880d7064e 0x18d404c83870702 0xd4c05d85c30c5a 0x180a04cc0d300ea)))))))))) (q (q (q (q (q (w 0x12cc14682ab0a02 0xf7c1c683b30c86 0x23dc25b85ad0a4e 0x2c60c280cf02d2) (w 0x2c42ca839901a9 0x17941a980d30132 0x170c03a862d0146 0x157c18340998176)) (q (w 0x2c62af84408147 0x1322069c55f098d 0x157c28241178abe 0x62e2af848e830b) (w 0x8c20e3c55f0925 0x157c1f641d98abe 0x46e2af811a83bb 0x2920fac55f1155))) (q (q (w 0x157c0de40a58abe 0x1062af8040837b 0x5520e5c55f0395 0x157c00f41558abe) (w 0x662af8018803f 0x8aa0fec55f071d 0x157c0da42198abe 0x8ae2af8446836b)) (q (w 0x902118c55f0515 0x157c0a842418abe 0x12cc1ce800682a3 0x67a126c6430546) (w 0x9542e185950a72 0x1f6c22c82390b8a 0xf4c11681a5056a 0x175c2e68635056e)))) (q (q (q (w 0x67c14d8602833f 0xe7400b845b051a 0x11b4214837e834b 0x112c1fc83ef014e) (w 0x18942a282f4814f 0x180c0cf88c506be 0x5c31c81a5014e 0xee423b839d08b6)) (q (w 0x43c46c419f87c2 0x10ec33c828d0e4a 0x10343ee833f0846 0xddc00b84fb0c4a) (w 0x13e41dc839d033e 0x149c28d852f0982 0x9341c685290ac2 0x180c084857c833f))) (q (q (w 0x5ec4938311031e 0xcd431241098b5a 0x63e47f81ab0afa 0xf5432183b905a1) (w 0xc2406184b301e2 0x189400383770c72 0x9a405380170bae 0x112c1ce829b0f62)) (q (w 0x5ec14e8108814f 0x29e0538387033e 0x73410681250add 0x4260bd8109058a) (w 0xea20d2c01703a1 0x14e2116c847067e 0x1fa40d2822d0b5e 0x78414d826d050e))))) (q (w 0x6961c3844b11fe 0x63c0d6816f0701 0xaec0f08287041a 0xaf423886af085a) (w 0x67c1c3839d034a 0xb7c0a70212 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2312459641490674747247342876098591),(2,36271648783038509220282407),(3,14832844914),(11,981887532164595824),(12,29233222134314316329594321042099601097795785900042),(14,6125535305539846956169048141152290),(15,1022662088029581465168818470943),(17,7379548897784525627532),(18,267427390608980068933149515790),(19,986395533261389980),(21,119856365101171),(22,842273745229897842),(23,14496686215),(24,102816619053134),(25,896319142465953906),(29,986376289995858059),(32,37782621477511771707400221),(33,136903694672025),(36,465513817670859333782790619275),(39,34155069282441135797829663),(42,6493952051612128206984),(44,105563317993505),(45,102815746990219),(47,869291495777247371),(49,1121499123901980838),(53,977368534273679392),(55,616567892599378012461369319538),(56,86871082655759),(58,14698045552),(60,9298280537015010918515),(63,7526992244335807979656),(67,37783138130469271665631246),(68,544986136809275417),(70,16711606425),(72,58034933307068459888263304),(74,911160140858078901958682738722),(76,80821755969562),(77,23879015370789649801011222),(78,66499000698567076326113426),(81,1823976541990764550),(82,36573953939340721308172335),(83,75262753556493013005238363),(84,39216688545571643131650155491791970444),(85,9187424416792713904242),(86,116562393759893),(88,1841990940500246534),(89,120409073836179),(92,925802),(93,10671513712),(94,703177750965524787600633831443),(97,58337570594835440734175311),(98,14508844018487257410519054),(99,716152614362857526),(104,102816619479187),(105,1787984033285242952),(106,118761349914771),(110,136901479833735),(123,10604118031),(125,8375808210494687535218),(126,1134992873239355453),(127,9335151492319476727965),(128,55919313131750608111542412),(129,65590129361329886120231052),(130,65591346950027590231007372),(131,10551947467966604615705),(132,9187347846251655594017),(133,105558351159343),(136,100615985537169),(137,309519165923766780676683456544),(138,8043757800073055846512),(139,1824012830304206920),(141,14942272545964605792262),(142,94905288935630121780789279),(148,842273746169585778),(154,86871888494625),(158,47758325821940379813298198),(160,9187433423991565901959),(162,4462669911486872350414054800654482),(163,66496713050082214595928203),(167,1445740694684819470),(168,37635061093973892901928737698499335963816751284256),(169,1292601818437910557),(170,1837523629521862681),(171,10201079841),(172,986391133134307440),(175,138553095594062),(183,75262753556482017888960603),(190,10551785325185745502233),(191,86868935319585),(192,87421443268663),(194,1837523629186318408),(197,1751918947952836614),(203,7084207329024163233825),(204,986375740105891990),(207,75262531866766169776783392),(208,106113543651481),(210,5050859791503965037277249266384985),(216,105563586494497),(217,166029410197518),(218,123323420671525002253295648),(219,7969939295831846011032),(220,23757471843),(221,986394431937814670),(222,309519165923802809473635311648),(223,1819509228529057826),(225,1324087979945549830),(227,1769933346462318598),(228,100615985447055),(229,8782530966035846037480816169443342),(230,1121502422637977753),(232,842259452384034928),(233,55918980662457585532928014),(236,63140865398124028221031242144504447048),(237,1342104577880973322),(238,36272091640008665385730100),(241,102816619380850),(244,87421711704097),(248,869281600038436897),(249,1139547607540310130),(250,1824026575273435208),(251,11142342363015744405542),(252,544759209075239204665674637457),(254,36271464338120168576712728),(257,995411529884213394),(259,87421308977176),(260,1441214007528095776),(261,623979813626244000692549574688),(263,76472896883739457244823666),(264,716158662482206859),(265,11289920813158069854226),(267,102816619585650),(268,386577386038335460941741772061737450971162),(269,9335174018565091639484),(270,120407194837145),(271,100067571810419),(272,102266595065971),(273,14496768135),(274,102816686727315),(277,5821299172063578681324966064136218),(279,100615448510576),(280,1747451637243011144),(283,7708211984171665776226566818062434),(288,2028461336663004930983957629059078),(289,940910600227007776967636115516),(290,1121523865732448457),(291,63145347823026137274167280543772074015),(292,1499200),(297,7158178958401281769586),(299,1116976274834137143),(301,12281446446),(305,720663362091008139),(306,87421711687819),(313,864776897878794299),(317,11584821020907001929754),(318,309519769796236659144075239438),(319,6936818045460558168178),(320,76472638710391065552306209),(321,120406120915058),(324,87421443252366),(330,37782879876059936313393181),(332,309519165923766780675810918429),(343,83567246057496),(344,5301854223),(351,66498742214450520075149451),(352,118760544723082),(354,869297543158407322),(355,9187473964634549231730),(357,57491443542417847953778846112267059206),(359,986399382491603098),(360,65287528696793287098974222),(362,19647110820264355939172366),(363,1017933924792713330),(365,34458075586179677123313682),(373,7343049349592778218679346689310730),(379,842273746303672434),(380,126035128894303908177338399),(381,128107802738802),(384,83572951163014),(385,128102769434758),(390,120409073991837),(392,85769423691809),(394,14631395466),(397,102815008792729),(398,986404330562715842),(399,868431),(400,124258908258418),(401,9335174018015335825522),(402,7564079388915934544008),(403,1139547609016713330),(404,139104932823154),(406,1504252308622983182),(418,105563720744993),(420,14295916658),(421,14295441555),(422,120960977641586),(423,14698569842),(425,14161174642),(427,616557615696794525398805446802),(428,105563720106017),(432,869298094726185114),(434,981904029939548275),(436,1103501769634365555),(438,14508844018487257410486286),(442,981886983951990811),(445,8043618172539877081231),(446,106115221422225),(454,1585335794418778144),(461,1630441610150527018),(466,27506087995559712257204238),(467,66498004475292510776819745),(478,1116998271308333089),(483,76473745555579432731214018),(484,14698373267),(485,16644489329),(488,842259452384034894),(490,86868935172111),(491,14020660488893438214209),(492,56826413324833400894414988),(493,842273746773524594),(494,9298145418030335230108),(497,981890282486972449),(498,1859699),(499,105563720712225),(500,105563317084184),(501,475422173651504823404653011080),(509,1121524414816903321),(511,14094229654),(512,120960977551474),(518,61578758709323),(519,11585037196439035723823),(520,2973983),(523,864776895597092923),(525,42884913291307),(526,121509592121458),(533,8707854107418469433483),(534,134704335839346),(535,747804641768571413518958575622),(536,134154512908402),(537,7158178972145177116786),(539,136905641074802),(545,9298276030116244635762),(546,981903480251269235),(549,1581239),(550,10201489441),(551,138554908508275),(552,986388384623804530),(558,2031809),(559,1022604971449958754996294475818),(561,66497856761726133561598091),(565,1139531114798833811),(567,12953297041),(575,117108257243250),(576,119861264588915),(577,136352327688256),(578,9335174018564219273410),(582,9335151509361906958493),(584,103914587431048),(587,120411020378226),(588,139100771532939),(589,1805998429646946338),(590,1842027226665910306),(591,986376289995956359),(592,7084391984856363483169),(593,3547451),(594,1878051628255952970),(595,7084261373319203307553),(596,7084391984306607669281),(597,3449113),(598,3547417),(599,3318043),(600,3416349),(601,1139547609687883890),(602,3547421),(603,3383583),(607,136905573728409),(608,3547423),(609,219910379552822),(610,3186983),(613,842261101920067731),(614,3350827),(616,1121515068766765170),(617,105562780344367),(618,19647258394225192691040270),(619,864778549764112448),(620,3481903),(622,3547439),(623,124804368777350),(625,837770146676269171),(626,3383611),(627,7084252366119948566561),(628,32644945066126123295170586),(630,139100771573899),(631,7416311777693990502540),(634,34154552733070276633559054),(636,3547457),(637,80273610948720),(638,37782879758955350617096239),(639,702641815480746012),(640,2398346975798534291481),(644,990912325082046578),(646,3383631),(648,3514703),(650,120406590677106),(651,66496823744058005826723980),(652,86441553765684210439553055),(653,3383643),(654,23878683261842879380979743),(655,2031671),(656,3514715),(658,657604719695413264),(661,3514721),(665,105563720646689),(666,106115489849489),(667,120411019985010),(668,842260551895662704),(669,144),(670,32342381650910976496230442),(672,65289410557456870878118033),(674,3383659),(675,6863013045421294633075),(678,1134993977985957921),(679,986388934379659398),(680,878307491057909793),(681,12550815898),(682,14161502355),(683,136904768413849),(684,1135043460707270770),(686,120411019862130),(688,3416445),(689,1099002566443196530),(690,873804443132616861),(692,15089589791725851959306),(693,105563586428961),(694,846779546565165170),(696,138555109695602),(697,1059731987518848873676346228762),(698,120960977617035),(699,1032495794575179479632694444058),(701,842274297670320242),(703,1769667),(704,120407999996018),(706,120406859235442),(707,16643940430),(708,986407079878688882),(709,107214867447922),(710,118757927313522),(712,127556637737075),(713,842273747041992818),(715,1139547610493419634),(716,87971601719431),(717,120406859137138),(718,1491059),(720,139104932806770),(721,7084270387666558787648),(722,120408805425299),(724,986391133402808455),(725,716157013214765191),(729,986391133402833031),(735,107215269904417),(736,100615985537171),(738,1002817873374779577945752330262),(743,1414215499172503602),(747,46),(759,27808651491859996669722653),(763,105563720335393),(764,7181131819),(765,864771402066083904),(774,16643940464),(775,2031798),(791,10805829785),(792,138553096110173),(805,16643981425),(807,19647258394216945615552526),(809,37783211921949166198521888),(811,10551947470165694996502),(813,119310703411353),(814,3383599),(819,11806425149669892284448),(820,119857237327965),(823,10551947470165694996494),(827,100615985512590),(828,1711436585662898236),(829,109962371203209),(830,14496882838),(832,1288059732078305294),(838,87971601784974),(843,3416379),(849,14765744323),(851,16644489294),(852,1139532216458084546),(854,136351656951838),(855,106115422945458),(857,3394597262067920928800),(858,1597590),(859,136352328237120),(861,19647258394225192422604814),(862,120407261962387),(863,3416411),(868,82473171107974),(869,80273610948686),(875,102816283836477),(876,11142315338119445266446),(886,79169199677487),(889,14094229639),(892,1121523865061171353),(897,1179664),(899,14094508182),(903,120410617782426),(908,11806479192865420607517),(909,139102986543292),(913,12765628834200219279389),(915,3394610785512663023642),(922,1490998),(923,14497235079),(925,94904624852840169098043423),(929,986403780672577675),(930,869297544366366874),(932,96718234826095207838384153),(937,14094090375),(938,824246152782233734),(942,1445724207648178236),(944,136903694680181),(946,14094033031),(949,118761349963929),(950,1139532215182966941),(951,14020088509751939129436),(953,918843188655153305),(956,14094360711),(966,995415927595483293),(967,14496817287),(971,16711753878),(972,136903761952962),(973,14497013895),(975,11806479192865622130720),(980,842273746773524627),(986,6715326495144419672203),(1002,117269494144196338226946082),(1003,3357703773920434716701),(1005,122105197422654854925770786),(1007,6899902026121131114550),(1009,492758169904796624016941105292),(1010,8596975459854200217740),(1012,103366643761299),(1013,990879889489084564),(1016,86871888756769),(1017,9335038905077571535002),(1021,19647258443765338347929626),(1028,102815075917971),(1031,116561924382914),(1035,12885827648),(1036,9664593999),(1038,1572928),(1040,1294366),(1041,837756402579128347),(1042,837756402579406875),(1043,1585335794216992797),(1047,9799024774),(1048,10603847710),(1049,12483174458),(1052,824250002012627091),(1053,102264245985338),(1056,1785946),(1058,87971601817747),(1059,7969939295830436675730),(1061,824246152782291087),(1062,986391685037899935),(1069,990912328639144093),(1070,66196547657538609962229900),(1076,10201194520),(1081,128103306305670),(1095,106115422748817),(1108,1581213),(1110,123617277192009961460531234),(1112,837770698042949747),(1115,16912449649),(1116,2064508),(1117,1245208),(1118,10551893420373096783894),(1122,1134992875521056829),(1123,981870488190181403),(1128,3948013102772724670478),(1129,981870485908709403),(1132,103366643630219),(1133,96723363430780763346690080),(1134,986391133134307406),(1140,1523770),(1141,1022417731935420554),(1142,8389501006),(1147,409875946682949654),(1149,10551803340134145040398),(1152,102262097961003),(1155,105563317731361),(1159,16643915831),(1160,16644489328),(1162,86871888822305),(1163,138548934844494),(1166,138548935000157),(1167,1585403418477559840),(1168,16912326734),(1169,1657463208921595952),(1170,12953329823),(1172,1711506403040542780),(1174,264946977058585738679398121486),(1176,106115221397649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574725,get4 s2574725 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574725 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x5bc0e6819d108d 0x78435787e9085a 0x69415e82bb08e2 0x29c084819f070e) (w 0x194a053c39d0896 0x190c21d83b90dae 0x6dc12a83270862 0x29c48386030bca)) (q (w 0x42639b81d10b2a 0xc42eb840d0135 0xe0417480c90212 0x170c053890706fe) (w 0xc2425284b88213 0x3b42e18639117a 0x1b220b7c5d70192 0x93c1c18053006a))) (q (q (w 0xd4c19f816f03c6 0x86201ac031042e 0x148c38c82b7096a 0x15dc1d085ad09e6) (w 0x164c146810f0252 0x190c1dc80350ada 0x18d410b80070652 0x241c1c386030b9a)) (q (w 0xd619f839d014e 0x14f415c815103b5 0x148c28d81b909f2 0x45c1cf84cd0a62) (w 0x18e418b830902aa 0x18d41c182ed05ce 0xe241c386150b9a 0x14e1dc82550716)))) (q (q (q (w 0x15f427c826511b5 0xc241cf83350a46 0x14c07885d70c72 0xd4c19f84fb007e) (w 0xee42f282550692 0xd400383290c86 0x180c4838595073a 0xe7400b8271014e)) (q (w 0x53c0f140358c4a 0x10b41bf4053856a 0x4a623a847107e6 0x23dc316830f0e85) (w 0x18541c3865b06f2 0x1d14463414f8192 0x10cc05780750132 0x1aba057c61509f6))) (q (q (w 0x53c48882690252 0x3c07888a90b5a 0x2be2e180af0896 0x2be05780c30c49) (w 0x2442061c1590b09 0x29e316844b014e 0x1454057c0af0186 0x190c191890e8253)) (q (w 0x5a425b8527104e 0x4d41c381290192 0x18542d681430aba 0x2c004844b0bca) (w 0x4a60b3810f015e 0x2bc0948131002d 0x170c09d80168253 0x2442094c0af0252))))) (q (q (q (q (w 0x1c3c06f80eb06ae 0x4a4053834f0b0a 0x185422580af0016 0x1a040228168814f) (w 0x13e426084ad0032 0x16541ef82570a5e 0x37c1d983570bca 0xeb438780c901de)) (q (w 0x18542e686350b0a 0x15741c38075069e 0xf7a00cc18902ce 0x12ac29380f5029a) (w 0x14040be84bb096e 0x1160c48255019e 0x2be10b80ef049d 0x1142ca80df0ea5))) (q (q (w 0x6408781310b5a 0x15741c380a70c06 0xd3c37980af0bca 0x642d485c28033) (w 0x9ac23940198506 0x19043cc858906e6 0x21342ca828d0112 0x29c301861501b6)) (q (w 0xecc06182fb0e1e 0x16042c9834f075a 0x640ac807509f6 0xba404d85d6808b) (w 0x5fc078865b06fe 0x164c31280450b86 0x1c3c0648581060a 0x56406184fb0762)))) (q (q (q (w 0x29c30186150032 0x170a00cc075069e 0xc4448381890636 0xa2407b40458c06) (w 0xee4168806d0a76 0x67c19480350c86 0xc2400380a7008a 0x18b41c086250c72)) (q (w 0x19f412740898032 0x2260448911042e 0x170a04dc019002d 0x18e41ea8669125a) (w 0x175c08781d10a72 0x189404d891103c6 0x18b40448387033e 0x22605380450032))) (q (q (w 0xe7a04dc0190229 0xcc40fe835b081a 0x22f425c86bf065e 0x18d407980db0b86) (w 0x262057c3b90192 0x170c0788109118e 0xca432180af006a 0x67c312845b000e)) (q (w 0x26c4888017008a 0x18b405380890bae 0x2f416d40358032 0x13cc28d84b1073e) (w 0x16b446d88c509e2 0xc2419a857d04ca 0xd405d84fb0c72 0x165412a83890716)))))) (q (q (q (q (q (w 0x1141dc819f015e 0x116c1948643002e 0x18d42f285d71222 0x22431680a70c06) (w 0x5e00c80070c4a 0x964130849b0985 0x60c3278053039e 0x16542e183d5051a)) (q (w 0x384076827f0bae 0x32400b823301de 0x18d405386030112 0x128425440178b9a) (w 0xd600780488033 0xeb2022c1c50a8d 0xdc1924049869e 0x624237860680a7))) (q (q (w 0x171c0c385830a9a 0x9d402382768113 0x26609282c4808f 0x26e2f481890b6d) (w 0x29e2e381890c0d 0x9a057c4530779 0x1892013c6a3079e 0x32c05140bd840a)) (q (w 0x37e19688408187 0xec416b805109bd 0x49c0dd849f0aca 0x3be35e834f0896) (w 0x2452078c39109a1 0xc0424840f383e2 0x83402f84ff01ca 0x6340bd85990a6a)))) (q (q (q (w 0x3cc0c9870308de 0x115439a40f39176 0x1cd4134851e81eb 0xdf207bc0f30896) (w 0x1fc207bc0f702f6 0x1a07bc0f71152 0xa4181410988a6 0xb3a014c10d0706)) (q (w 0x4142c6410d861e 0x14d410681ed002a 0x166435a81a1009a 0x13629d80db0d1a) (w 0x115c07980f702f6 0x14ea079c44b0e6a 0xd941c240838106 0x20c0bb40f78706))) (q (q (w 0x196a041c0eb02f6 0x10041f3853300a6 0x20c00680f302f6 0xf9a029c2830aba) (w 0x1574029878d072e 0x20c00680f3068a 0x4161cc80ae80a7 0x3cc04183e700a6)) (q (w 0x4560f3816080a7 0xbc0474125812e 0xdc0298065005f 0x5ec1f383450a66) (w 0xba029c08301e6 0x3cc299817b006e 0x20c07983e70106 0xbc0328532805f))))) (q (q (q (q (w 0x3cc1a2808301e6 0x52c092402f8106 0x23c0058009005a 0x14cc1a2806702f6) (w 0x1d94015820301ea 0xe641de80530016 0x19c0bd8037011e 0x14cc1a2800d0cb6)) (q (w 0xf9c041802f01e6 0xeaa004c08301e6 0x12fa015c3510256 0x79c22983bd0202) (w 0x51c42e8161089e 0xac253805d025e 0xf9c004817b0802 0x11dc0798533068a))) (q (q (w 0x1cd407087968057 0x10742298457077a 0x1544253878d025e 0x3cc1a283e70012) (w 0x196c2a0402d8056 0x4c06b80bf0f1a 0xf9c01583cd005a 0xae0798533068a)) (q (w 0xd4409582810111 0xeba016c0f3068a 0x129c09780a7079e 0xd14004802b005a) (w 0x13bc173402b81e6 0xbe02e8114805b 0x144187885d0059 0xd141f3817b00ba)))) (q (q (q (w 0xb616980f30a66 0xf343c6803900fd 0xb425380bf0fd6 0xd141f3800902f6) (w 0xb616980f30a66 0xb4097812b094d 0x2407983450056 0xfa410381988057)) (q (w 0x2407985fb032a 0xb6015817b0d7a 0x8740bd803b00b1 0xb601580f3005a) (w 0x36c0b8808109cd 0x3cc01681b10ad6 0xac0bd86bd0012 0x4e409384e6805b))) (q (q (w 0x5ec01586bd005a 0x16c2015c00901e6 0xe6422984830322 0xac0a480b70ed6) (w 0xc82016c0f30362 0x1cd201bc83907fa 0xb41c280370302 0x2d40d880db02f6)) (q (w 0xac0798149016e 0x6c406d817b02e6 0x2040bb402d81e6 0x6c42b580db005a) (w 0x11fa016c0f302f6 0x168c0ca82af08ae 0x44439a80f302f6 0x55c26b4037805a))))))) (q (q (q (q (q (q (w 0x168a01dc0f301b6 0xec01b405382ae 0x1a01bc02d04ca 0x36c01d82bf089a) (w 0x3cc0bd80528077 0x48428b4053805a 0x1fc16e801480ff 0x24108817b00ce)) (q (w 0x1fc22b800680ff 0xec088873500a6 0x14e016802b006e 0x55c35a880f0ee5) (w 0x2407981e90bf6 0xac01b803b0422 0x65a01bc053005a 0x98c079800903d2))) (q (q (w 0x3cc02c80db02f6 0xba016c02d006e 0x17404b808f06f6 0x79c0458092805f) (w 0x5ec1c080b702b6 0x2fc06b800f0012 0x19c0038105005a 0xb401580f305ce)) (q (w 0x150201bc34b0026 0x13a42eb403b872e 0xc54184832b0826 0xf8c087800f0bee) (w 0x594146809b06b2 0xb9c01b806702ba 0xac079817b0076 0xd2c06b8013005a)))) (q (q (q (w 0xb40798533017e 0xde01680f3068a 0x2bc03c83fb0b39 0xac00384810eda) (w 0x3cc01683450afe 0x14e0f380928077 0x5ec0ae814506f6 0xdc253805d0056)) (q (w 0xb429983450012 0xba033c03b01e6 0x129c015817b01f2 0xec2998009006e) (w 0xb4079834500ce 0x7bc2158092805f 0xe0c17682e703ce 0x1742bf817b005e))) (q (q (w 0x14cc0048037094e 0xd1403380c10076 0x2a2017c02d01e6 0x24c01c82e703d6) (w 0xbc1d3837b011e 0x17401d80670182 0x15fc1a28533094e 0xac00480f302f6)) (q (w 0x40a017c037005a 0x5ec1d3816506f6 0xac0848533068a 0x129c02e8399077a) (w 0x14cc1a28009006e 0xe6079802d005e 0x17dc20981ff0049 0x114c003832b03f2))))) (q (q (q (q (w 0x1441bd83590bae 0xac1f1809b00da 0x16fc1c9839705ce 0x129c02e8399077a) (w 0x14cc1a28009006e 0x14c079802d005e 0x14cc253805d0072 0x3cc0bd8037068a)) (q (w 0xb41f3802d0012 0x4b446c402581e6 0x19415083d9094e 0xf9c012800902f6) (w 0xae0798533068a 0x6c406d801902e5 0xac00480f302f6 0x6542d14009804a))) (q (q (w 0x2418d83e900b2 0x5ec07980250056 0x994422882e8013 0x177a00cc19b0b32) (w 0x188a012c5ed00d6 0x3ec2c4402b863e 0xd2016c45700d6 0xbe0ce82a70246)) (q (w 0x126201ac4070d51 0xd42cb4037827e 0x67404c40358652 0xee10585d68073) (w 0x14e15481f30585 0x183202cc07509f5 0x175a02ec5870666 0x17431c80678006)))) (q (q (q (w 0x190422a862d0be6 0xed408b40798c4a 0x118412f83df037e 0x175c33383390676) (w 0x13c42938209051e 0x138203fc5c90c42 0x29405082130146 0x175c10280730e76)) (q (w 0x19bc32b801b0c46 0x172403f84b709ca 0x8cc419864b0666 0x17403c88410796) (w 0x96c00186008037 0x1adc2f485ff0466 0x2400d805d0bfa 0x12740aa81b48007))) (q (q (w 0x1aea00dc32f04b2 0x97412c81c30fb6 0xcbc12081b480f3 0x1e43cf84f70a56) (w 0x15a40e380a3099e 0x1fea03cc293019a 0x43418e407f821e 0x1e7a041c12f075a)) (q (w 0x22627885270036 0x14242ba84df0885 0xecc115408b869a 0x16b4412809d11f6) (w 0xccc2e6863500ea 0x1fea047c16700fa 0x105c31281d7040a 0x59c04786231046)))))) (q (q (q (q (q (w 0x14242ba8014811f 0x1de4047834f079e 0x175c0b38027069e 0xa4c31540938006) (w 0x13042b088bd1252 0x38448f852f0a52 0xecc3c687070192 0xd3c3bc808f0116)) (q (w 0xc04985710bae 0x183c00488e900ba 0xeec2f74003903a 0x1584123811c80bb) (w 0x13c427984e50a36 0x1d7415a408b8526 0x25e06680c28127 0x1aea04cc22b02d5))) (q (q (w 0x6cc0e5409b8526 0x109c39d409d89ba 0xc2425c83a50d2e 0x17cc31c83d50a32) (w 0x22c2050c1670c4a 0x1124233844507ee 0x105c04881eb091a 0x75c06287fb00da)) (q (w 0x8142f683750c46 0x175c20381670666 0x1cd4021879b10e6 0xc2bf853b08ae) (w 0x24642085d70142 0x29642083330141 0x1e643eb80ff0b4d 0x29430585ed017a)))) (q (q (q (w 0x11941c384071082 0x24604880030bae 0xf7a050c0a11081 0x32c120818b0462) (w 0x1dc25b852b0cae 0xb5427884f700e6 0x17b42e483750b1e 0xcec10286670c42)) (q (w 0x284052c1670666 0xc02188410bae 0xb9c18b847504a2 0x11b422484810afe) (w 0x10e2ce80030122 0x6141a083b50e4d 0x29412e8259093a 0x18842e483750b1e))) (q (q (w 0x59c19983390676 0x175c1c388410142 0x10e00180430732 0x17cc14982b104f9) (w 0x822048c3330c86 0x18ac0af82930116 0x210404886250bda 0xf5404340438086)) (q (w 0x21e0b386430bae 0xa4c10482f909e5 0x23a404383330c56 0xc02185a11082) (w 0x7fc0d787e48087 0x8bc1b6808300c2 0x24041fa85470192 0x23429d833300ea))))) (q (q (q (q (w 0x1aa424285d700fa 0xc0b38027080e 0x2642d640618086 0x8a045c825010f) (w 0x106424582ad035e 0x912011c48500d2 0x8c29d4069872a 0xf9403080690d52)) (q (w 0x10c0b38027011a 0x1e3404540238006 0x18d42e681670766 0x209448e808680c3) (w 0x21e31a85cd02ce 0x1d402c822f0089 0x1e60658078808b 0x18404380830089))) (q (q (w 0x175c03e8003080e 0xccc02188e90046 0x22f425b808880c3 0xfc26a80790402) (w 0x190c02285950526 0x8cc2e686351202 0x175c2ab833300fa 0x44009803a808b)) (q (w 0x114030800d00f3 0x23a402180030046 0x117c212840e8047 0xa3410484f109ca) (w 0x189435484850e36 0x11631181d70c16 0x114030c40700d1 0x175a022c3e50bae)))) (q (q (q (w 0x188c022862b037a 0xc01186250c42 0xd2011c8e90086 0x1a601380458646) (w 0xd3c163808f0bad 0xe542c440878006 0x162044c2e105c6 0x1de404385750666)) (q (w 0x1de40348079069e 0x8c0018167069e 0xea03cc04311d2 0x340088013004e) (w 0xf3c20b86b2804f 0x175c10283290766 0xbaa01dc035070e 0x142c11381b9008e))) (q (q (w 0x7d406981dd0a62 0x11ec19d83c3077e 0x13942a285611252 0x23b410484f109e6) (w 0x189401d862b0526 0x9c03c86230c42 0x116c0b388e90046 0x8e021839d0006)) (q (w 0x8d409e40278b3a 0xecc163843b0ca6 0x137c1f8857500de 0x14dc2ae84970192) (w 0x190c1498075069e 0x43c280403b80d2 0x1e642ca80478e1e 0x190c149803b0732)))))))) (q (q (q (q (q (q (q (w 0xccc0b38069069e 0x1c3c25185ce8077 0x24c2c48567046a 0x1bc21d843708f6) (w 0xd3c29b849707e2 0x11c2c740758526 0x23b403a83990f32 0x23a401d862b0526)) (q (w 0xd3c39a82d700d2 0x8c021858b02ce 0x2102001c003004e 0xac36c823b0e76) (w 0x12e425e869709b2 0x9e2eb88bd00fa 0x76201dc38d1081 0x158429383df11da))) (q (q (w 0xce419d84b9096e 0x18ac31286570772 0x116c013861f0c42 0x136c28880de804f) (w 0xba42eb807d0db2 0x10e01580c90706 0x10c023c39910d1 0x69c49880288087)) (q (w 0xe6413485a70df2 0x1724315858f0082 0x8fc11e80430c42 0xca401380c9019e) (w 0x9e22e88e9000e 0x177c2f080670055 0x115c013844b0bb2 0xa62258734804f)))) (q (q (q (w 0x11c29b4027804e 0x117401380c9019e 0x9ec36c404188ae 0x43c19988e91202) (w 0x224055870f0056 0x12f434b84d9069e 0x1f4020816d0972 0x9c2eb844b0b16)) (q (w 0x14da020c45708ba 0x324067858f0732 0x5a4208839a8087 0x1c3c015810f03ae) (w 0x1a404480ab07c2 0x162c0b3834f05ae 0x10c2f685d70896 0x9c22e84570082))) (q (q (w 0x9e004844b0e6a 0x2082020c33903b1 0x14c28f4043804e 0x3ec1ee404788ae) (w 0x3c407782d7069e 0x115c28f80430896 0x83402f4053808e 0x1e3c365833d0af2)) (q (w 0x112c31280250b1a 0xcdc3c78524804b 0x11bc017883b00d6 0x11bc0268819108a) (w 0x16b42fc8294805f 0xccc2f986430c5a 0x14c0218025005e 0xa4023802b08ae))))) (q (q (q (q (w 0x17ac035857e804b 0x9601380250b76 0x2401289250085 0x2074012c44b0e6a) (w 0xbe17183c6804f 0xa021c4150129 0x9440e8047804a 0xca401a8006809b)) (q (w 0x23a4026882100d6 0x147c22b82330b16 0x13645b80358012 0x81402684fd0171) (w 0x1362eb802711d2 0xb41f8843700dd 0xb5c1a78451092e 0x642d682950c5a))) (q (q (w 0x189402385c300d6 0x18e448084fd0dda 0x115c119804d0c86 0x9c28f803511d2) (w 0xba016c0090bae 0x8a4021402f85ca 0x8e0118820806b 0x942ed80030b69)) (q (w 0x8c0134003805a 0x1cd2001c0250006 0x1440634023805a 0x1aa43f983af06a2) (w 0x153c0e486768087 0x1694011800309c6 0x8c00184e30a9e 0x13620d85ec808f)))) (q (q (q (w 0x13c432e81f70666 0x88412582510cce 0x14607685470382 0x234c02684170ff5) (w 0xccc029c0250bda 0x14610280510b82 0x14202fc1110a75 0x8c2eb8027008e)) (q (w 0x11e30680278006 0x10c269809b0c85 0x153c33b806d1096 0x943018615005a) (w 0x19da021c0bb0be6 0x7fc376884b00aa 0xb2a028c0bb0c06 0x1f5c03d85210716))) (q (q (w 0x19a408786bb0ae6 0x44433b82730b5a 0x19ec028853b1096 0x3dc1fb85570b2a) (w 0x1e5c27d80430c5a 0x3b42a381c109c6 0x180c31a85cd0bae 0xc05d85f3004a)) (q (w 0x8c02380270c4a 0x10e0128816804f 0xd3c2c287790a9d 0x105c03f8584808f) (w 0x13429d811100a6 0x3b410280250bda 0xc2eb80430046 0x11a011c333004e)))))) (q (q (q (q (q (w 0x17c2d6404381da 0x18e4480830900ba 0xb42f280430c5a 0x18942f980250c06) (w 0x175c0018023004e 0x8e13880038012 0xa012c1310005 0x4dc00140278276)) (q (w 0x10e0998002805b 0xa023c2870005 0x8c08f404d854a 0x14610b80028047) (w 0xa029c29f0005 0x85400140558536 0x17e0ef800280bb 0xa033c2a30005))) (q (q (w 0x132c00140698542 0x1be1ed800280d7 0xa03ac5550005 0x216c00140798fbe) (w 0x1fe3d4800280f7 0xa043c8090005 0x15ec001408b8ac6 0x24646e8002811f)) (q (w 0xa049c88f0005 0x89400140958932 0x26e1e880028133 0xa050c5390005) (w 0x154c00140398072 0x29e1298002814b 0xa054c0d10005 0xc3400140af8166)))) (q (q (q (w 0x2d627680028167 0xa05bc3c90005 0xc4001405b80b6 0x18e03180028063) (w 0xa05cc1e30005 0xcc00140bd88d6 0x2fe1b080028067 0xa060c2f70005)) (q (w 0x16cc00140c3846e 0x5e00b8002818b 0x11a001c0370005 0x90c015403780aa) (w 0x1fc0e980988057 0x1c6c0a0405581ce 0xda41b38488818f 0x1c6a066c37f088a))) (q (q (w 0x1aa4365814100ce 0x11d2068c003005e 0x33416a83f304a2 0x1b2c04a8067021e) (w 0x1342d340d38f36 0xf7c1d983bb0e36 0x187c06983870f32 0x27402a852f01a2)) (q (w 0x175c1f28061040a 0x2f4068404d8c42 0x26c3f180cc80ab 0x1b2c04a804b00ce) (w 0x1c6a025c44b0f36 0x1b2c01e83eb03ce 0xd941ef87790766 0x112c02583870f32))))) (q (q (q (q (w 0xf940308055011a 0xffc054403d8b3a 0x1712025c0e700ea 0x9740df80a30196) (w 0x130410486670452 0x12c01e852f09f2 0x1cc03b80550c3e 0x163c026806d00e2)) (q (w 0x18419986210b92 0x16741f28249011a 0xccc2c3403d8bae 0x16201ec03d009b) (w 0xc01786a9018e 0x1db410d400380ce 0x1c8c17485ad019a 0x1894289852301be))) (q (q (w 0x11a017c62d0c72 0x1db4087848b03ca 0x234426085ad02d6 0x184001862d005e) (w 0x19c31c86250096 0x175c1ea859d07ca 0xe01e860d007a 0x81435d803509e9)) (q (w 0x10f41df8478805f 0xcec0178339000a 0x2742a585671246 0x7141788590800b) (w 0xebc02b805a805f 0x107c23c83b3122e 0x2dc36580910186 0xe8201ec6230c56)))) (q (q (q (w 0x1dbc05884210232 0x187c01d815f02aa 0x155c2c7802f007a 0x159c49184030672) (w 0x148c297853f0a96 0x2484002807700e6 0x42c31182330c42 0x1724315844b0bfa)) (q (w 0x1d843b7400588b6 0x2cc01d815f070e 0x150c0ea852b0ac2 0x94401a801d0a92) (w 0x824333829701fa 0x8cc00284f909ba 0x18ac2e4862108b6 0x175c225810b0bfa))) (q (q (w 0xc2ce83330c46 0xfdc0314005809a 0x16541c182670aae 0x18d40da8155070e) (w 0x58c06e80ac803b 0x1a4032834700b2 0xecc48e807b0106 0x7424e843f08fa)) (q (w 0x5ac064810f0f2e 0xad427884b702da 0x80426985cd0c6a 0x159c2eb844b0c06) (w 0xbe321852f065e 0x55400e80e10b29 0x761978635036a 0xbc21f86790c59))))))) (q (q (q (q (q (q (w 0x159c00e88ad093a 0x190c2e686350a5e 0x175c22586030402 0x754000842e805f) (w 0x8cc1ce80b30046 0x37c010811a8003 0x149c28680010c5a 0x1f5400e84af098a)) (q (w 0xa5c456809f0fb6 0xad446d816d02d6 0x13e426e84c10e32 0x18942e68635005e) (w 0x112c30182010c86 0xfdc1c140018bae 0x861cc855701c2 0x14bc260809702d9))) (q (q (w 0x165412c801b0fb6 0x71427d803f0042 0x412880630132 0x173431a85d70402) (w 0x112c30186430c4a 0x18c01085948003 0xae4456825104ba 0x7400f84f1056e)) (q (w 0x175c000809d0a5e 0x190c31285cd0c6a 0xf54306844b0c06 0x175c2ce8003000a) (w 0x52000c0091042 0xe00080bd018a 0x1d54002c2f101ed 0x3b4001804b0037)))) (q (q (q (w 0x14ec2ce8001016a 0x761e282988007 0x167c2f385e50bc6 0x175c00c84570bb6) (w 0x292001c0030002 0xc29d401f843e 0x1d54040853a8007 0x13d412440218cee)) (q (w 0x92c0e0806d04a2 0x2ec071807f0cee 0x14ea010c02100ba 0x175c01080e90b56) (w 0x6a010c0030002 0x9c021800101da 0x40018021005a 0x6e22b80788007))) (q (q (w 0x12001c0090005 0x1607580270086 0x5d4010c081105d 0xc000853b0346) (w 0x5e40d180848047 0x8c00780e5010e 0x7a007c0030002 0x3c00580030896)) (q (w 0xc225801a8017 0x1662001c0010016 0x14005400f8346 0x282000c0030002) (w 0xb43658525066e 0x43c05c40038086 0x175c03e800102d6 0x5a002c0010062))))) (q (q (q (q (w 0x13c39a400b8666 0x6e00080170bae 0x168400fc0010089 0x400d86a70047) (w 0x1ed2017c81d07ce 0xd62c2859b015e 0xd40af81d90075 0x5a419d810f0672)) (q (w 0x13dc25b85610a56 0x24843a484f109e6 0xf9c00085d7002e 0x33c3158621103a) (w 0x6c2ef84550b1e 0x6e017881d07ce 0x16f4005c0010015 0x704047401b8036))) (q (q (w 0x81433381fb04a2 0x13c400b80010bae 0x1425e84d9096e 0x401885d700fa) (w 0x6c40e83e7000b 0x400d80311062 0x8e00080228037 0x14ec00c891707ad)) (q (w 0x177c3a484f30ac2 0x6c011800b0b1e 0x207400080170012 0x400b83cb0bae) (w 0x10c475820e8033 0x3b4052806f0496 0x64028801b0182 0x11a4160402f8002)))) (q (q (q (w 0x23ac019808b0ab2 0x1bc1258043002a 0x14406080ed014a 0x6400d802f0002) (w 0x12cc00f80068033 0x112c1e5401b8002 0x402980170036 0xe1c0a9402f8032)) (q (w 0x9442381690b4e 0xd405b834f021e 0x18ac00c844b0002 0x15840204033805e) (w 0x41c47b84b90716 0x15e404981a90b4e 0x430f815f067a 0x18ac31080cf08b6))) (q (q (w 0xbc06780190066 0xbc00589210c4a 0x112c41087351176 0x2c353402f8032) (w 0x2e01780190896 0x2241a7870f0155 0x14c00d402f8002 0x9e013802e8037)) (q (w 0x1e3c053805f006d 0xac45c402f8002 0x158449280bf051a 0xbc1c383df0a52) (w 0xe40138631002e 0x14ea00dc01b0002 0xb4021882f001e 0x147c00c800b0036)))))) (q (q (q (q (w 0x2c01480188017 0xd4c06a400b8012 0x122007c0010016 0x660128001058e) (w 0x3f448b81130c55 0x400b83330c46 0x207400c801f0bae 0x169c00e86228033)) (q (w 0x5c10288b70a3a 0x207401185d70002 0x15e414684628037 0x188c365833d0226) (w 0x22dc28e815f0136 0x5c1118007040a 0x40058399001e 0x207400d80230bae))) (q (q (w 0x1e41087350032 0x13c353400f8d6e 0x175c003800f1222 0x1e00386ad0e6a) (w 0x1600380051039 0x1400088310061 0xa002c009000e 0x88c34681730042)) (q (w 0x2c03580db0732 0x14005862f000a 0x71400a40038c1e 0x1bc05c802d0086) (w 0x4002800301b2 0x6ac04940018016 0x629d800b0002 0x440004003801a)))) (w 0x20bc0098000800b 0x3000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h48 h59 h86 h95 h107 h112 h115 h119 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have good : Claims4 f s2574725 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1187,(R (R u115 Z2644 115) u123 123),(R Z4074 u117 117)⟩,⟨Z328,Z1490,Z3220,Z328⟩,⟨Z605,(R u98 Z1840 98),Z3635,Z605⟩,⟨(R u48 Z781 48),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3916,(R u48 Z781 48)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1286 u81 81) u90 90),(R u59 Z2915 59),(R Z4106 u103 103)⟩,⟨(R u1 Z420 1),(R u86 Z1534 86),Z3337,(R u1 Z420 1)⟩,⟨Z645,(R u98 Z1936 98),Z3739,Z645⟩,⟨Z809,(R (R Z2299 u47 47) u61 61),Z3945,Z809⟩⟩,⟨⟨(R u1 Z195 1),Z1369,Z2989,(R Z4163 u120 120)⟩,⟨Z498,(R (R Z1655 u95 95) u128 128),Z3467,Z498⟩,⟨Z665,Z2070,Z3823,Z665⟩,⟨Z917,(R u48 Z2342 48),(R Z3976 u117 117),Z917⟩⟩,⟨⟨Z277,Z1413,(R u59 Z3081 59),Z277⟩,⟨(R u107 Z548 107),(R u98 Z1735 98),Z3560,(R u107 Z548 107)⟩,⟨Z721,(R u34 Z2132 34),Z3874,Z721⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2488,Z4040,(R u86 (R u82 Z1103 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1200,(R (R (R Z2699 u84 84) u114 114) u120 120),(R Z4079 u103 103)⟩,⟨(R (R Z351 u87 87) u103 103),(R Z1498 u125 125),(R (R Z3226 u125 125) u128 128),(R (R Z351 u87 87) u103 103)⟩,⟨Z614,Z1866,Z3661,Z614⟩,⟨(R u48 Z787 48),(R u48 Z2236 48),Z3924,(R u48 Z787 48)⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1299 18),Z2946,(R Z4112 u103 103)⟩,⟨(R u65 Z437 65),(R u86 Z1541 86),Z3427,(R u65 Z437 65)⟩,⟨Z650,(R u98 Z1949 98),Z3759,Z650⟩,⟨Z817,(R (R Z2323 u111 111) u125 125),Z3951,Z817⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1389 u95 95) u123 123),Z3003,(R u65 Z221 65)⟩,⟨Z512,(R u34 (R u1 Z1663 1) 34),Z3495,Z512⟩,⟨Z669,(R u107 Z2093 107),Z3831,Z669⟩,⟨(R u18 Z971 18),Z2362,(R Z3993 u103 103),(R u18 Z971 18)⟩⟩,⟨⟨(R u86 Z289 86),Z1439,Z3113,(R u86 Z289 86)⟩,⟨Z555,Z1746,Z3594,Z555⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z2151 98),Z3881,(R (R Z747 u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u34 (R u18 Z2557 18) 34),Z4050,(R u86 (R u82 Z1114 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1235,(R (R Z2726 u55 55) u61 61),(R Z4094 u117 117)⟩,⟨(R Z402 u104 104),Z1503,Z3318,(R Z402 u104 104)⟩,⟨Z621,(R (R Z1899 u103 103) u117 117),Z3686,Z621⟩,⟨(R u48 Z793 48),(R u107 Z2252 107),Z3930,(R u48 Z793 48)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1306 18),(R (R Z2959 u123 123) u125 125),Z4132⟩,⟨(R u65 Z446 65),Z1617,Z3452,(R u65 Z446 65)⟩,⟨Z654,(R u48 (R u40 Z2016 40) 48),Z3773,Z654⟩,⟨(R Z829 u112 112),(R (R Z2328 u111 111) u125 125),Z3959,(R Z829 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),Z1394,(R (R Z3017 u90 90) u114 114),(R u65 Z233 65)⟩,⟨(R Z536 u43 43),(R u98 (R u65 Z1689 65) 98),Z3505,(R Z536 u43 43)⟩,⟨Z695,(R u107 Z2103 107),Z3850,Z695⟩,⟨(R u18 Z982 18),Z2374,Z4013,(R u18 Z982 18)⟩⟩,⟨⟨Z310,Z1447,(R (R Z3120 u123 123) u128 128),Z310⟩,⟨Z559,(R u115 (R u107 Z1792 107) 115),Z3614,Z559⟩,⟨(R Z772 u111 111),(R u98 Z2158 98),(R Z3900 u87 87),(R Z772 u111 111)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u115 Z2623 115),(R Z4060 u117 117),(R u86 (R u82 Z1121 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1277,(R u86 Z2799 86),Z4099⟩,⟨Z406,Z1516,Z3325,Z406⟩,⟨Z631,(R u40 (R u34 Z1906 34) 40),Z3726,Z631⟩,⟨Z804,(R u107 Z2259 107),Z3938,Z804⟩⟩,⟨⟨Z185,(R u59 Z1351 59),(R (R Z2964 u123 123) u125 125),(R (R Z4158 u117 117) u120 120)⟩,⟨(R u65 Z452 65),(R (R Z1631 u31 31) u64 64),Z3462,(R u65 Z452 65)⟩,⟨Z659,(R u48 (R u40 Z2025 40) 48),Z3801,Z659⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2332 48),Z3966,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z244,Z1406,(R u59 (R (R Z3042 u43 43) u51 51) 59),Z244⟩,⟨Z544,(R u34 (R Z1729 u2 2) 34),Z3540,Z544⟩,⟨Z713,Z2117,Z3861,Z713⟩,⟨Z1043,(R Z2378 u112 112),Z4034,Z1043⟩⟩,⟨⟨Z318,(R (R Z1471 u31 31) u61 61),(R (R Z3198 u61 61) u64 64),Z318⟩,⟨Z593,(R u98 Z1827 98),Z3619,Z593⟩,⟨(R (R Z776 u95 95) u111 111),(R u107 Z2200 107),(R Z3906 u103 103),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u119 (R u115 Z2632 115) 119),Z4064,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1190,Z2647,(R Z4075 u120 120)⟩,⟨Z331,(R (R Z1495 u95 95) u125 125),Z3222,Z331⟩,⟨Z606,(R u98 Z1841 98),Z3639,Z606⟩,⟨Z783,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3917,Z783⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1290 18),Z2922,(R (R Z4109 u103 103) u117 117)⟩,⟨(R u1 Z421 1),(R u86 Z1535 86),Z3339,(R u1 Z421 1)⟩,⟨Z646,(R u98 Z1937 98),Z3741,Z646⟩,⟨Z811,(R (R Z2300 u47 47) u61 61),Z3946,Z811⟩⟩,⟨⟨(R u1 Z200 1),Z1370,Z2992,(R Z4164 u120 120)⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1656 u95 95) u128 128),Z3488,(R (R Z509 u66 66) u90 90)⟩,⟨Z666,Z2083,Z3827,Z666⟩,⟨(R Z941 u51 51),(R u48 Z2343 48),(R Z3977 u120 120),(R Z941 u51 51)⟩⟩,⟨⟨(R u86 Z281 86),Z1426,(R Z3097 u64 64),(R u86 Z281 86)⟩,⟨Z550,(R u98 Z1736 98),Z3561,Z550⟩,⟨Z722,(R u34 Z2137 34),Z3875,Z722⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z2512 u51 51),(R Z4045 u117 117),(R u86 (R u82 Z1107 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1202,(R (R Z2721 u55 55) u61 61),(R Z4080 u103 103)⟩,⟨(R (R Z352 u87 87) u103 103),(R (R Z1499 u95 95) u125 125),(R (R Z3227 u125 125) u128 128),(R (R Z352 u87 87) u103 103)⟩,⟨Z615,Z1867,Z3665,Z615⟩,⟨Z789,(R u48 Z2241 48),Z3925,Z789⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1302 18),Z2947,(R Z4113 u103 103)⟩,⟨(R u65 Z440 65),Z1542,Z3434,(R u65 Z440 65)⟩,⟨Z651,(R Z1955 u104 104),Z3762,Z651⟩,⟨Z820,(R Z2324 u111 111),(R Z3956 u117 117),Z820⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1390 u95 95) u123 123),(R (R Z3013 u90 90) u114 114),(R u65 Z225 65)⟩,⟨Z513,(R u34 (R u1 Z1666 1) 34),Z3496,Z513⟩,⟨Z670,(R u107 Z2094 107),Z3832,Z670⟩,⟨(R u18 Z972 18),Z2363,(R Z4007 u117 117),(R u18 Z972 18)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z1441 u84 84) u90 90),Z3117,(R u86 Z293 86)⟩,⟨(R u107 Z556 107),(R (R Z1770 u43 43) u51 51),Z3595,(R u107 Z556 107)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z2152 98),Z3895,(R (R Z748 u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u34 (R u18 Z2560 18) 34),Z4052,(R u86 (R u82 Z1115 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1259,Z2753,(R Z4095 u120 120)⟩,⟨(R Z403 u104 104),Z1504,Z3319,(R Z403 u104 104)⟩,⟨Z622,(R (R Z1901 u103 103) u117 117),Z3688,Z622⟩,⟨(R u48 Z795 48),(R u107 Z2253 107),(R Z3935 u117 117),(R u48 Z795 48)⟩⟩,⟨⟨(R u65 Z129 65),Z1341,(R (R Z2960 u123 123) u125 125),(R Z4143 u117 117)⟩,⟨(R u65 Z447 65),(R (R Z1628 u31 31) u64 64),Z3456,(R u65 Z447 65)⟩,⟨Z656,(R u48 (R u40 Z2019 40) 48),Z3793,Z656⟩,⟨(R u18 (R u1 Z833 1) 18),Z2329,Z3960,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1395,(R u63 (R u59 Z3019 59) 63),(R u65 Z237 65)⟩,⟨Z539,(R u98 (R u65 Z1692 65) 98),Z3525,Z539⟩,⟨Z701,(R u107 Z2106 107),Z3854,Z701⟩,⟨(R u18 Z985 18),Z2375,(R Z4019 u87 87),(R u18 Z985 18)⟩⟩,⟨⟨Z314,Z1455,(R Z3121 u123 123),Z314⟩,⟨Z565,(R u40 (R u34 Z1800 34) 40),Z3615,Z565⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2160 98),Z3902,(R (R Z773 u95 95) u111 111)⟩,⟨(R u86 Z1126 86),(R u119 (R u115 Z2626 115) 119),(R Z4061 u120 120),(R u86 Z1126 86)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1280,(R (R Z2881 u55 55) u64 64),Z4100⟩,⟨(R u1 Z408 1),(R u86 Z1528 86),Z3327,(R u1 Z408 1)⟩,⟨Z633,(R u40 (R u34 Z1917 34) 40),Z3733,Z633⟩,⟨Z805,(R Z2275 u112 112),Z3939,Z805⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u59 Z1356 59),Z2965,(R Z4160 u117 117)⟩,⟨Z455,Z1646,Z3463,Z455⟩,⟨Z660,(R u48 (R u40 Z2028 40) 48),Z3803,Z660⟩,⟨(R u18 Z887 18),(R u48 Z2333 48),Z3968,(R u18 Z887 18)⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),Z1407,Z3071,(R (R Z270 u2 2) u22 22)⟩,⟨(R u107 Z545 107),(R u98 Z1730 98),Z3542,(R u107 Z545 107)⟩,⟨Z718,(R u34 Z2119 34),Z3866,Z718⟩,⟨(R Z1044 u22 22),(R Z2379 u112 112),Z4035,(R Z1044 u22 22)⟩⟩,⟨⟨Z319,(R (R Z1473 u31 31) u61 61),(R (R Z3199 u61 61) u64 64),Z319⟩,⟨Z597,(R u98 Z1828 98),Z3620,Z597⟩,⟨Z777,(R u107 Z2205 107),(R Z3913 u117 117),Z777⟩,⟨(R (R Z1154 u31 31) u55 55),(R u119 (R u115 Z2633 115) 119),Z4066,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1191,(R Z2671 u51 51),Z4077⟩,⟨(R (R Z349 u87 87) u103 103),(R (R Z1496 u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R (R Z349 u87 87) u103 103)⟩,⟨Z611,Z1852,Z3641,Z611⟩,⟨(R u48 Z784 48),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3918,(R u48 Z784 48)⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1293 18),(R u59 Z2927 59),(R (R Z4110 u103 103) u120 120)⟩,⟨(R u1 Z423 1),Z1536,Z3375,(R u1 Z423 1)⟩,⟨Z647,(R u98 Z1938 98),Z3756,Z647⟩,⟨Z814,(R (R Z2302 u47 47) u61 61),Z3948,Z814⟩⟩,⟨⟨(R u1 Z205 1),Z1375,Z2994,Z4166⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1657 u95 95) u128 128),Z3489,(R (R Z510 u66 66) u90 90)⟩,⟨Z667,(R Z2088 u43 43),Z3829,Z667⟩,⟨(R u115 Z963 115),(R u48 Z2345 48),Z3979,(R u115 Z963 115)⟩⟩,⟨⟨(R u86 Z287 86),Z1427,Z3111,(R u86 Z287 86)⟩,⟨(R u107 Z551 107),(R u98 Z1739 98),Z3589,(R u107 Z551 107)⟩,⟨Z723,(R u98 Z2145 98),Z3878,Z723⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R (R Z2539 u81 81) u114 114) u117 117),(R Z4046 u120 120),(R u86 (R u82 Z1109 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u86 Z1222 86),(R (R Z2722 u55 55) u61 61),Z4089⟩,⟨Z353,Z1500,(R Z3229 u128 128),Z353⟩,⟨Z616,Z1874,Z3680,Z616⟩,⟨(R u48 Z790 48),(R u48 Z2242 48),Z3927,(R u48 Z790 48)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1303 18),Z2948,(R Z4129 u120 120)⟩,⟨(R u65 Z441 65),(R u86 Z1546 86),Z3439,(R u65 Z441 65)⟩,⟨Z652,(R (R Z1984 u47 47) u55 55),Z3763,Z652⟩,⟨(R Z825 u112 112),(R (R Z2325 u111 111) u125 125),(R Z3957 u120 120),(R Z825 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1392 u95 95) u123 123),(R (R Z3015 u90 90) u114 114),(R u65 Z231 65)⟩,⟨Z517,(R u34 (R u1 Z1668 1) 34),Z3498,Z517⟩,⟨Z690,Z2096,Z3848,Z690⟩,⟨(R u18 Z974 18),Z2364,(R Z4009 u120 120),(R u18 Z974 18)⟩⟩,⟨⟨Z300,(R (R Z1444 u84 84) u90 90),(R (R Z3118 u123 123) u128 128),Z300⟩,⟨(R u107 Z557 107),(R u115 (R u107 Z1780 107) 115),Z3596,(R u107 Z557 107)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z2154 98),Z3896,(R (R Z749 u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u34 (R u18 Z2561 18) 34),(R Z4053 u103 103),(R u86 (R u82 Z1119 82) 86)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1273,Z2755,(R Z4096 u120 120)⟩,⟨(R Z404 u104 104),Z1510,Z3321,(R Z404 u104 104)⟩,⟨Z625,(R (R Z1904 u103 103) u117 117),Z3697,Z625⟩,⟨(R u48 Z796 48),(R u107 Z2257 107),(R Z3936 u120 120),(R u48 Z796 48)⟩⟩,⟨⟨(R u65 Z130 65),(R u59 Z1345 59),(R (R Z2961 u123 123) u125 125),(R Z4145 u120 120)⟩,⟨(R u65 Z449 65),(R (R Z1629 u31 31) u64 64),Z3458,(R u65 Z449 65)⟩,⟨Z657,(R u48 (R u40 Z2020 40) 48),Z3794,Z657⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 Z2330 48),Z3964,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1400,(R u63 (R u59 Z3025 59) 63),(R u65 Z238 65)⟩,⟨Z541,(R u98 (R u65 Z1694 65) 98),Z3536,Z541⟩,⟨Z707,Z2109,Z3855,Z707⟩,⟨Z1023,(R Z2376 u112 112),(R (R Z4022 u87 87) u103 103),Z1023⟩⟩,⟨⟨Z315,(R (R Z1469 u31 31) u61 61),(R (R Z3122 u123 123) u128 128),Z315⟩,⟨Z588,(R u40 (R u34 Z1810 34) 40),Z3617,Z588⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z2161 98),Z3903,(R (R Z774 u95 95) u111 111)⟩,⟨Z1132,(R u119 (R u115 Z2627 115) 119),Z4062,Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1282 u81 81) u90 90),Z2912,Z4102⟩,⟨(R u1 Z411 1),Z1529,Z3328,(R u1 Z411 1)⟩,⟨Z634,(R u40 (R u34 Z1918 34) 40),Z3735,Z634⟩,⟨Z806,Z2276,Z3940,Z806⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u59 Z1357 59),Z2971,(R Z4161 u117 117)⟩,⟨Z460,Z1649,Z3464,Z460⟩,⟨Z663,(R u48 (R u40 Z2031 40) 48),Z3806,Z663⟩,⟨(R u18 Z891 18),Z2339,(R Z3969 u103 103),(R u18 Z891 18)⟩⟩,⟨⟨Z275,Z1411,(R u59 Z3074 59),Z275⟩,⟨Z546,(R u98 Z1731 98),Z3543,Z546⟩,⟨Z719,(R u34 Z2125 34),Z3868,Z719⟩,⟨(R Z1048 u22 22),(R Z2381 u112 112),Z4037,(R Z1048 u22 22)⟩⟩,⟨⟨Z320,Z1478,(R (R Z3200 u61 61) u64 64),Z320⟩,⟨Z599,(R u98 Z1829 98),Z3632,Z599⟩,⟨Z778,(R u107 Z2211 107),(R Z3914 u120 120),Z778⟩,⟨(R (R Z1155 u31 31) u55 55),(R u115 Z2636 115),(R Z4067 u103 103),(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1192,(R u115 Z2681 115),Z4078⟩,⟨(R (R Z350 u87 87) u103 103),(R (R Z1497 u95 95) u125 125),(R (R Z3225 u125 125) u128 128),(R (R Z350 u87 87) u103 103)⟩,⟨Z613,Z1854,Z3644,Z613⟩,⟨(R u48 Z786 48),Z2223,Z3919,(R u48 Z786 48)⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1297 18),(R u59 Z2928 59),(R Z4111 u103 103)⟩,⟨(R u1 Z426 1),(R u86 Z1540 86),Z3382,(R u1 Z426 1)⟩,⟨Z648,(R u98 Z1948 98),Z3758,Z648⟩,⟨Z815,Z2309,(R Z3949 u103 103),Z815⟩⟩,⟨⟨(R u1 Z211 1),Z1381,Z2997,Z4167⟩,⟨(R (R Z511 u66 66) u90 90),Z1659,Z3493,(R (R Z511 u66 66) u90 90)⟩,⟨Z668,(R u107 Z2091 107),Z3830,Z668⟩,⟨(R (R (R Z964 u81 81) u84 84) u87 87),Z2361,Z3980,(R (R (R Z964 u81 81) u84 84) u87 87)⟩⟩,⟨⟨Z288,Z1430,Z3112,Z288⟩,⟨(R u107 Z554 107),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3591,(R u107 Z554 107)⟩,⟨Z724,(R u98 Z2148 98),Z3879,Z724⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u34 (R u18 Z2551 18) 34),Z4049,(R u86 (R u82 Z1113 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z2724 u55 55) u61 61),(R Z4093 u117 117)⟩,⟨(R Z401 u104 104),Z1501,Z3317,(R Z401 u104 104)⟩,⟨Z618,Z1887,Z3684,Z618⟩,⟨(R u48 Z792 48),(R Z2247 u43 43),(R Z3928 u103 103),(R u48 Z792 48)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1305 18),Z2958,Z4131⟩,⟨(R u65 Z443 65),Z1606,Z3447,(R u65 Z443 65)⟩,⟨Z653,(R u48 (R u40 Z2013 40) 48),Z3764,Z653⟩,⟨(R Z826 u112 112),(R (R Z2326 u111 111) u125 125),Z3958,(R Z826 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1393 u95 95) u123 123),(R (R Z3016 u90 90) u114 114),(R u65 Z232 65)⟩,⟨Z518,(R u34 (R u1 Z1669 1) 34),Z3500,Z518⟩,⟨Z694,(R u107 Z2102 107),Z3849,Z694⟩,⟨(R u18 Z981 18),Z2365,Z4011,(R u18 Z981 18)⟩⟩,⟨⟨Z308,(R (R Z1446 u84 84) u90 90),(R (R Z3119 u123 123) u128 128),Z308⟩,⟨(R u107 Z558 107),(R u107 Z1781 107),Z3613,(R u107 Z558 107)⟩,⟨Z751,(R u98 Z2157 98),Z3897,Z751⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u119 (R u115 Z2621 115) 119),Z4055,(R u86 (R u82 Z1120 82) 86)⟩⟩⟩,⟨⟨⟨Z88,Z1274,Z2761,Z4097⟩,⟨(R Z405 u104 104),Z1513,Z3323,(R Z405 u104 104)⟩,⟨Z628,Z1905,Z3706,Z628⟩,⟨(R u48 Z797 48),(R u107 Z2258 107),Z3937,(R u48 Z797 48)⟩⟩,⟨⟨Z172,(R u59 Z1350 59),(R Z2962 u123 123),Z4147⟩,⟨(R u65 Z450 65),(R (R Z1630 u31 31) u64 64),Z3460,(R u65 Z450 65)⟩,⟨Z658,(R u40 Z2021 40),Z3800,Z658⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2331 48),Z3965,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1401,(R u63 (R u59 Z3031 59) 63),(R u65 Z239 65)⟩,⟨(R u107 Z542 107),(R u98 (R u65 Z1695 65) 98),Z3538,(R u107 Z542 107)⟩,⟨Z709,Z2115,Z3860,Z709⟩,⟨Z1038,(R Z2377 u112 112),(R (R Z4030 u87 87) u120 120),Z1038⟩⟩,⟨⟨Z317,(R (R Z1470 u31 31) u61 61),Z3177,Z317⟩,⟨Z590,(R u40 (R u34 Z1811 34) 40),Z3618,Z590⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z2163 98),Z3905,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u115 Z2630 115),Z4063,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1285 u81 81) u90 90),(R u59 Z2914 59),(R Z4104 u103 103)⟩,⟨(R u1 Z417 1),Z1530,Z3335,(R u1 Z417 1)⟩,⟨Z643,(R u34 Z1924 34),Z3738,Z643⟩,⟨Z808,(R (R Z2297 u47 47) u61 61),Z3944,Z808⟩⟩,⟨⟨Z194,(R u59 Z1361 59),Z2972,(R Z4162 u120 120)⟩,⟨Z486,(R (R Z1654 u95 95) u128 128),Z3465,Z486⟩,⟨Z664,Z2064,Z3809,Z664⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u48 Z2341 48),Z3971,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩⟩,⟨⟨(R u86 Z276 86),Z1412,(R u59 Z3075 59),(R u86 Z276 86)⟩,⟨(R u107 Z547 107),(R u98 Z1732 98),Z3553,(R u107 Z547 107)⟩,⟨Z720,(R u34 Z2131 34),Z3873,Z720⟩,⟨(R u86 Z1057 86),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R Z4038 u103 103),(R u86 Z1057 86)⟩⟩,⟨⟨Z323,Z1479,(R (R Z3201 u61 61) u64 64),Z323⟩,⟨Z604,(R u98 Z1839 98),Z3633,Z604⟩,⟨Z780,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3915,Z780⟩,⟨Z1182,(R u119 (R u115 Z2639 115) 119),Z4069,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
