import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16643981347) (lf 155655) (lf 155655)) (lf 837764100167843978) (lf 132505178579089) (lf 16712007896)) (node (node (lf 113810124955787) (lf 15435874405) (lf 113810124955787) (lf 113810124955787)) (lf 7852171315) (lf 66526426882133) (lf 3211577)) (node (lf 1269787) (lf 499745) (lf 106390194929471083827036192) (lf 3309929)) (node (lf 2214797329) (lf 99740291179273090748661770) (lf 1941613) (lf 548888))) (node (node (node (lf 9597689991) (lf 117660227125306) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 63228026183699) (lf 3195139)) (node (lf 3422740499) (lf 450613) (lf 136903762043081) (lf 3227973)) (node (lf 87421711769739) (lf 1630279) (lf 860261) (lf 3506545)) (node (lf 1400995) (lf 5436448781) (lf 13577380161132188991568) (lf 10469531676))) (node (node (node (lf 2885902347) (lf 16241279043) (lf 2885902347) (lf 2885902347)) (lf 7583703057) (lf 1089990970819895442) (lf 3244315)) (node (lf 117108525670547) (lf 32439015923739) (lf 15101288661) (lf 3244369)) (node (lf 10478020867438799962124) (lf 118211393151111) (lf 1908841) (lf 3219847)) (node (lf 6912663591) (lf 12322848423588720590862) (lf 1666395641519816754) (lf 113260301500446))) (node (node (node (lf 2080514063) (lf 131955757547606) (lf 2080514063) (lf 2080514063)) (lf 63225878470707) (lf 47834326425623) (lf 3326245)) (node (lf 84023517546404981246148614) (lf 4094124061) (lf 1008926177527169180) (lf 3318163)) (node (lf 18144022470681) (lf 15638012103) (lf 136904835670185) (lf 113259361976336)) (node (lf 15637749927) (lf 62127843434513) (lf 136905641320661) (lf 13825761358)))) (node (node (node (node (lf 1335431) (lf 113261912113206) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 132506252353681) (lf 1941693)) (node (node (lf 1187857) (lf 16643981413) (lf 1187857) (lf 1187857)) (lf 7852236853) (lf 66526426882121) (lf 3473723)) (node (lf 32437539397651) (lf 581699) (lf 15101206689) (lf 3441003)) (node (lf 88521357631633) (lf 113813212455051) (lf 13429734148748914294828) (lf 15033171992))) (node (node (node (lf 10134610055) (lf 126456320278586) (lf 10134610055) (lf 10134610055)) (lf 3288686607) (lf 133605092925651) (lf 3326211)) (node (lf 5570453523) (lf 8120623145) (lf 1117015867454554312) (lf 3211591)) (node (lf 120407194820755) (lf 56630151012359) (lf 57731273482279) (lf 3424627)) (node (lf 10773348927599370633250) (lf 13758980237) (lf 132507057856721) (lf 123155772080156))) (node (node (node (lf 10403045515) (lf 123159127523406) (lf 10403045515) (lf 10403045515)) (lf 132503030833297) (lf 7852466261) (lf 3522845)) (node (lf 17044108140563) (lf 1414163272302936090) (lf 1794261) (lf 3408215)) (node (lf 10551960966121102983190) (lf 1035941177416278150) (lf 66527500755017) (lf 3408255)) (node (lf 127005875298439) (lf 114363102478534) (lf 134706483716275) (lf 10604027934))) (node (node (node (lf 43432789794827) (lf 14630559834) (lf 43432789794827) (lf 43432789794827)) (lf 92487031301390908245950482) (lf 12617996332616565440534) (lf 3244331)) (node (lf 118208171532423) (lf 11658617006051033448476) (lf 6510338079) (lf 3490145)) (node (lf 18144022437905) (lf 14027399305) (lf 1925227) (lf 9664503824)) (node (lf 1044931881915957384) (lf 101553901350691461164236816) (lf 16712114389) (lf 14631067738)))) (node (node (node (node (lf 89070240874630) (lf 12214640694) (lf 89070240874630) (lf 89070240874630)) (lf 3288702989) (lf 1728595) (lf 8658034801)) (node (node (lf 7674566190327676371080) (lf 136354877866086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691405351) (lf 66526963769417) (lf 3350935)) (node (lf 50029859659795) (lf 630857) (lf 106993846205060452603936802) (lf 3178861)) (node (lf 88521290514576) (lf 129206509461643) (lf 15906726093) (lf 16107044888))) (node (node (node (lf 13355901063) (lf 136351925076026) (lf 13355901063) (lf 13355901063)) (lf 166029477363726) (lf 133604958691475) (lf 3514795)) (node (lf 12013756563) (lf 335897) (lf 1558297154224275482) (lf 3162443)) (node (lf 120409073868939) (lf 98531217821732469624815622) (lf 1612345848116068390) (lf 3277173)) (node (lf 1417385) (lf 1941709) (lf 132506990739632) (lf 131951865233436))) (node (node (node (lf 13624369291) (lf 131955220676686) (lf 13624369291) (lf 13624369291)) (lf 131953275011216) (lf 16443416787) (lf 3473695)) (node (lf 47832447000599) (lf 103916399648939) (lf 1794205) (lf 3539287)) (node (lf 10805829787) (lf 5973286983) (lf 136905372803303) (lf 3539327)) (node (lf 3288670247) (lf 113813011087502) (lf 134156727763122) (lf 133051511095326))) (node (node (node (lf 5301723143) (lf 133055537627226) (lf 5301723143) (lf 5301723143)) (lf 133602945163411) (lf 118211661586583) (lf 3457327)) (node (lf 963857191810515078) (lf 12685058205) (lf 6376054863) (lf 3309923)) (node (lf 53328528793617) (lf 8560262142083443769480) (lf 1630361895557480490) (lf 133050571571216)) (node (lf 58827831877675) (lf 123709085573321) (lf 8121131097) (lf 15435874339)))) (node (node (node (node (lf 4764852231) (lf 133053121708086) (lf 4764852231) (lf 4764852231)) (lf 12684992683) (lf 63227623530515) (lf 1056881)) (node (node (lf 7674638256168252833928) (lf 133057014022256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388647) (lf 123709622509781) (lf 3522881)) (node (lf 50031738707987) (lf 1679561) (lf 128658297348258) (lf 3285391)) (node (lf 352291) (lf 1679437) (lf 132507057627309) (lf 10469269532))) (node (node (node (lf 1138699) (lf 15033172035) (lf 1138699) (lf 1138699)) (lf 401453) (lf 133605361344659) (lf 3211535)) (node (lf 29139004497941) (lf 1531963) (lf 14698569883) (lf 3359055)) (node (lf 8043618172539944263818) (lf 127008023060679) (lf 127558852821190) (lf 3375481)) (node (lf 1368103) (lf 44535523139599) (lf 1085497268139327664) (lf 10940039198))) (node (node (node (lf 112709673787531) (lf 123159664394326) (lf 112709673787531) (lf 112709673787531)) (lf 63225610018867) (lf 1745045) (lf 3195173)) (node (lf 30238650327047) (lf 846779546229620890) (lf 15101173917) (lf 3440987)) (node (lf 10671579279) (lf 7047159881) (lf 136904835915945) (lf 9663963152)) (node (lf 7046832169) (lf 53331750412361) (lf 66528306159669) (lf 12482723875))) (node (node (node (lf 113809185431691) (lf 128657893703776) (lf 113809185431691) (lf 113809185431691)) (lf 8929061900174174208146) (lf 118761685827734) (lf 3277107)) (node (lf 1677910037) (lf 1532063) (lf 53332287299617) (lf 3424615)) (node (lf 53328528777241) (lf 58829979639883) (lf 129758144512170) (lf 286744)) (node (lf 58827831861259) (lf 123709085573265) (lf 136905574121688) (lf 16107044899))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16644333688) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1053944578930204834) (lf 132506252353737) (lf 136905574121688)) (node (node (lf 113810124955783) (lf 15704342629) (lf 113810124955783) (lf 113810124955783)) (lf 499765) (lf 53332287348809) (lf 3309881)) (node (lf 17044376608787) (lf 4094042145) (lf 12987084341976047943712) (lf 3342697)) (node (lf 53328528744465) (lf 99740291233316286277107722) (lf 62129722712141) (lf 13825064984))) (node (node (node (lf 10134560903) (lf 119859250413626) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 102157552558725185994768402) (lf 3227907)) (node (lf 5570224147) (lf 450601) (lf 136904298930389) (lf 3293509)) (node (lf 120407194837147) (lf 56630151028807) (lf 893029) (lf 3539313)) (node (lf 1466531) (lf 14027432139) (lf 13577380161132188991536) (lf 113260167282716))) (node (node (node (lf 5033385995) (lf 16643981379) (lf 5033385995) (lf 5033385995)) (lf 7583703085) (lf 1744981) (lf 3375389)) (node (lf 116560313360530) (lf 11584825526706189451290) (lf 15101288653) (lf 3277139)) (node (lf 6936696433977169445004) (lf 127007486173319) (lf 66528037642343) (lf 3416479)) (node (lf 6912532487) (lf 12322848423038629232654) (lf 1666395641519685682) (lf 117658348077086))) (node (node (node (lf 43432789811215) (lf 133055269191766) (lf 43432789811215) (lf 43432789811215)) (lf 63225610002451) (lf 12617996333166656897094) (lf 3162407)) (node (lf 118208171532435) (lf 33539064504349) (lf 6510338139) (lf 3375457)) (node (lf 18144022470673) (lf 13490512009) (lf 1080992019110232232) (lf 117657408552976)) (node (lf 11879653513) (lf 62128917192781) (lf 136905641320629) (lf 14362001443)))) (node (node (node (node (lf 1204363) (lf 117659958689846) (lf 1204363) (lf 1204363)) (lf 4094009387) (lf 8855446076609906966728) (lf 16376496316)) (node (node (lf 82209907429036952849072136) (lf 128658296356966) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685058227) (lf 66526426882073) (lf 3506491)) (node (lf 32437539397643) (lf 614467) (lf 123709555343520) (lf 3457387)) (node (lf 123705863954589) (lf 129207314784459) (lf 16175177963) (lf 827416))) (node (node (node (lf 11208351879) (lf 128655343566906) (lf 11208351879) (lf 11208351879)) (lf 3288653839) (lf 118211795902611) (lf 3350935)) (node (lf 10403111059) (lf 8120623129) (lf 1794139) (lf 3293511)) (node (lf 120407194820747) (lf 56630687883271) (lf 57731273252903) (lf 3473779)) (node (lf 1384611) (lf 1712333) (lf 132507057856689) (lf 10469810204))) (node (node (node (lf 11476787339) (lf 13825253454) (lf 11476787339) (lf 11476787339)) (lf 132503030800529) (lf 5973385237) (lf 3359007)) (node (lf 17044108140551) (lf 1414162721943142426) (lf 14698586269) (lf 3424599)) (node (lf 10551960966121102983182) (lf 1035945575462789254) (lf 66527500754985) (lf 3441023)) (node (lf 819747502366670982) (lf 936862535504150670) (lf 133605898215603) (lf 126454441230366))) (node (node (node (lf 5301723147) (lf 126458467762266) (lf 5301723147) (lf 5301723147)) (lf 133602945179827) (lf 119311441748167) (lf 3309867)) (node (lf 118209782210711) (lf 12685107381) (lf 6376087639) (lf 3514795)) (node (lf 2214846489) (lf 15638143177) (lf 1630362445917470794) (lf 126453501706256)) (node (lf 1400875) (lf 123709085573325) (lf 16712114357) (lf 15033172003)))) (node (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 50033618231379) (lf 8658034785)) (node (node (lf 7674638247921714299016) (lf 131957099724906) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691405335) (lf 53332287234073) (lf 3375425)) (node (lf 32437673615371) (lf 827469) (lf 106994141352965631956762658) (lf 3244397)) (node (lf 123156108132508) (lf 129207314768011) (lf 15906726061) (lf 16241279000))) (node (node (node (lf 13356032135) (lf 13825065027) (lf 13356032135) (lf 13356032135)) (lf 166029477330958) (lf 133605361377491) (lf 3547567)) (node (lf 14161240211) (lf 991273) (lf 1558297154224209946) (lf 3244363)) (node (lf 6862900449933387776138) (lf 118211393167559) (lf 1612345298024710182) (lf 3309941)) (node (lf 1482921) (lf 1679501) (lf 1085497268139327664) (lf 133051376877596))) (node (node (node (lf 13624500363) (lf 133054732320846) (lf 13624500363) (lf 13624500363)) (lf 131953274978448) (lf 1777877) (lf 3490079)) (node (lf 30238650327059) (lf 12550824107) (lf 1843413) (lf 3211609)) (node (lf 88521357582479) (lf 7047028807) (lf 132506789404873) (lf 9663873040)) (node (lf 335911) (lf 1712209) (lf 133605831098546) (lf 136350046027806))) (node (node (node (lf 5301854223) (lf 136354072559706) (lf 5301854223) (lf 5301854223)) (lf 133603213598867) (lf 118761685926086) (lf 3506479)) (node (lf 963870386419851410) (lf 12684992669) (lf 6376054815) (lf 3342691)) (node (lf 6509830175) (lf 1663051) (lf 130307900334283) (lf 136349106503696)) (node (lf 3959775243) (lf 132505178595529) (lf 8121032793) (lf 15436374118)))) (node (node (node (node (lf 2617434119) (lf 136351656640566) (lf 2617434119) (lf 2617434119)) (lf 11611234445) (lf 63228026216531) (lf 1056865)) (node (node (lf 1204243) (lf 136355548954736) (lf 1204243) (lf 1204243)) (lf 12282388631) (lf 136903762043093) (lf 3547567)) (node (lf 50031738707979) (lf 1745097) (lf 133056343859362) (lf 3375473)) (node (lf 417827) (lf 5436448843) (lf 1080994218401956012) (lf 10940022812))) (node (node (node (lf 1812062219) (lf 15435874371) (lf 1812062219) (lf 1812062219)) (lf 401449) (lf 1089990970954121427) (lf 3490065)) (node (lf 46731190542357) (lf 33539064487979) (lf 14698504347) (lf 3457359)) (node (lf 8043618171440365453450) (lf 118210990497927) (lf 127558852821158) (lf 3424633)) (node (lf 3691323431) (lf 44535523106831) (lf 1990771) (lf 100066161770526))) (node (node (node (lf 95118293082253) (lf 14362124374) (lf 95118293082253) (lf 95118293082253)) (lf 63225878454323) (lf 1761367) (lf 3227941)) (node (lf 47830836371463) (lf 1548349) (lf 1843357) (lf 3473755)) (node (lf 10671546511) (lf 99135754527527676485877768) (lf 136905372803273) (lf 10939924496)) (node (lf 860201) (lf 62127843434569) (lf 13724904574675183108148) (lf 12483584058))) (node (node (node (lf 87420906365063) (lf 131956428636256) (lf 87420906365063) (lf 87420906365063)) (lf 1482805) (lf 118211594469526) (lf 3309875)) (node (lf 5972893719) (lf 1499295) (lf 12987084341976450662480) (lf 3457383)) (node (lf 2214830097) (lf 50033081278475) (lf 129758144315562) (lf 1335320)) (node (lf 90068884532266470469812234) (lf 132505178595473) (lf 16712106216) (lf 16107462768))))) (node (node (node (node (node (lf 1138823) (lf 102266795671606) (lf 1138823) (lf 1138823)) (lf 1053936882281627786) (lf 123709085524113) (lf 2007277)) (node (node (lf 711647915559436422) (lf 16107044965) (lf 711647915559436422) (lf 711647915559436422)) (lf 434197) (lf 66526963769431) (lf 3359035)) (node (lf 32437673631771) (lf 401441) (lf 15101272273) (lf 3359083)) (node (lf 6509830169) (lf 120410416455883) (lf 62129722712109) (lf 14362001432))) (node (node (node (lf 11208302727) (lf 123157785346106) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 102158438020455122562727954) (lf 3260675)) (node (lf 3422773267) (lf 450585) (lf 136904298930377) (lf 3342661)) (node (lf 120407060603027) (lf 56630687948871) (lf 958565) (lf 3359091)) (node (lf 1859747) (lf 1679563) (lf 13577380161132188794928) (lf 117658213859356))) (node (node (node (lf 11476770955) (lf 117661569302606) (lf 11476770955) (lf 11476770955)) (lf 7583703081) (lf 5973385299) (lf 3391773)) (node (lf 116560313417877) (lf 1414163272303001642) (lf 1843419) (lf 3342675)) (node (lf 1302559) (lf 127008023044231) (lf 62129454243913) (lf 3359103)) (node (lf 88859811120682653817520134) (lf 114912858300615) (lf 1666395090623021106) (lf 119857371365406))) (node (node (node (lf 5301739535) (lf 136353804124246) (lf 5301739535) (lf 5301739535)) (lf 63225878437907) (lf 12617996333166656897046) (lf 3211559)) (node (lf 118209782145171) (lf 33539064438813) (lf 6510338135) (lf 3440993)) (node (lf 2214846493) (lf 14564335817) (lf 1117020816129196200) (lf 119856431841296)) (node (lf 15637815465) (lf 62128917192777) (lf 16443662549) (lf 14362632278)))) (node (node (node (node (lf 1335435) (lf 119858981978166) (lf 1335435) (lf 1335435)) (lf 7315234859) (lf 8265082710607389065360) (lf 1056863)) (node (node (lf 97317584773263) (lf 131956831289446) (lf 97317584773263) (lf 97317584773263)) (lf 16443154611) (lf 66526963769429) (lf 3522875)) (node (lf 50031738724379) (lf 680003) (lf 1859683) (lf 3506539)) (node (lf 123705863954577) (lf 129207314800843) (lf 132507057873101) (lf 15435874328))) (node (node (node (lf 13355835527) (lf 131953878499386) (lf 13355835527) (lf 13355835527)) (lf 2886000655) (lf 133605361361107) (lf 3449251)) (node (lf 12013723795) (lf 434201) (lf 50033349713947) (lf 3342663)) (node (lf 120409073901723) (lf 98530627489893313900199942) (lf 1612345848116297798) (lf 3506547)) (node (lf 1417379) (lf 15906513101) (lf 132506789224625) (lf 126454307012636))) (node (node (node (lf 13624270987) (lf 126457662455886) (lf 13624270987) (lf 13624270987)) (lf 97318323159184) (lf 14564368595) (lf 3408159)) (node (lf 30238650343447) (lf 12685107379) (lf 1794253) (lf 3473751)) (node (lf 10551960966121102950414) (lf 1646665) (lf 108807751456828358694338600) (lf 3473791)) (node (lf 1035920284480454790) (lf 114363102478478) (lf 134156727894226) (lf 128653464518686))) (node (node (node (lf 2080497671) (lf 128657491050586) (lf 2080497671) (lf 2080497671)) (lf 102816485367955) (lf 119311441748119) (lf 3359023)) (node (lf 118209782145159) (lf 12685107373) (lf 6376087631) (lf 3539297)) (node (lf 53328528793625) (lf 14564270217) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 3959791659) (lf 132505178595533) (lf 1117027414004367540) (lf 15033720928)))) (node (node (node (node (lf 1543626759) (lf 128655075131446) (lf 1543626759) (lf 1543626759)) (lf 7315365933) (lf 63227757764691) (lf 1056889)) (node (node (lf 7674638256168252850316) (lf 133056611369066) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691307031) (lf 66526963769369) (lf 3473729)) (node (lf 50029859659787) (lf 827477) (lf 106994141370980030466244642) (lf 3309933)) (node (lf 1335331) (lf 981897982156300426) (lf 16175177933) (lf 16643981336))) (node (node (node (lf 92918464454791) (lf 14362001475) (lf 92918464454791) (lf 92918464454791)) (lf 166029074677774) (lf 120410953375891) (lf 3383707)) (node (lf 14161436819) (lf 991257) (lf 12765570287405265141786) (lf 3293515)) (node (lf 8043492070650799079562) (lf 127007486189767) (lf 128108608643271) (lf 3342709)) (node (lf 1482925) (lf 1695823) (lf 132506990543024) (lf 136349911810076))) (node (node (node (lf 7453250302387237781643) (lf 136353267253326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1466419) (lf 16443449557) (lf 3522847)) (node (lf 47830836371475) (lf 12550824091) (lf 15101239453) (lf 3359067)) (node (lf 10805829783) (lf 5973352521) (lf 132506789404841) (lf 85771570872336)) (node (lf 7046766631) (lf 53331750412365) (lf 2007157) (lf 12214255651))) (node (node (node (lf 81605370651179753903570950) (lf 15033213024) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 6863008549520194945170) (lf 972895731106496662) (lf 3522863)) (node (lf 963870385950048390) (lf 851282596235411612) (lf 6375989279) (lf 3359079)) (node (lf 18143888220177) (lf 50033081294923) (lf 130307900137643) (lf 10469212184)) (node (lf 7181131819) (lf 114912858284177) (lf 13872528070710125199448) (lf 15704342563)))) (node (node (node (node (lf 4764917767) (lf 12482797626) (lf 4764917767) (lf 4764917767)) (lf 15906218155) (lf 50033618214931) (lf 3162371)) (node (node (lf 5570207763) (lf 136355683172466) (lf 5570207763) (lf 5570207763)) (lf 12282290327) (lf 123709622509769) (lf 3178821)) (node (lf 85232590831888008332066826) (lf 1745101) (lf 133056612294818) (lf 3457393)) (node (lf 811043) (lf 7315497035) (lf 1974385) (lf 100066027552796))) (node (node (node (lf 2885804043) (lf 15704342595) (lf 2885804043) (lf 2885804043)) (lf 401425) (lf 981902380739747986) (lf 3277077)) (node (lf 10182981059645284720658) (lf 33539064487963) (lf 120410684874907) (lf 3490127)) (node (lf 1286173) (lf 127007083520135) (lf 127558852591782) (lf 3449251)) (node (lf 6912548903) (lf 12322848423588720623686) (lf 63228563054643) (lf 102265185058846))) (node (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 63225475784723) (lf 48934106587159) (lf 3260709)) (node (lf 47832447049751) (lf 4094124085) (lf 1745053) (lf 3490139)) (node (lf 720663361889681550) (lf 14027399367) (lf 136905372803241) (lf 100065222246416)) (node (lf 7046766601) (lf 62128917192783) (lf 13724918087123332661300) (lf 1335363))) (node (node (node (lf 113809185431687) (lf 133055940280416) (lf 113809185431687) (lf 113809185431687)) (lf 434227) (lf 1777753) (lf 3424567)) (node (lf 1677893641) (lf 12483739806) (lf 12987084341976450662432) (lf 3506535)) (node (lf 53328528777233) (lf 58829979607051) (lf 1062978719843958954) (lf 12214255640)) (node (lf 129205167038635) (lf 132506252353741) (lf 16712106200) (lf 16241279011))))) (node (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 132505178546321) (lf 2007229)) (node (node (lf 927820697673220230) (lf 16241279077) (lf 927820697673220230) (lf 927820697673220230)) (lf 958517) (lf 53332287348761) (lf 3391803)) (node (lf 50029859676187) (lf 1441222253529661472) (lf 15101272225) (lf 3391851)) (node (lf 6509830161) (lf 129206509478091) (lf 13429720636300764741676) (lf 14630469656))) (node (node (node (lf 13355786375) (lf 12483076154) (lf 13355786375) (lf 13355786375)) (lf 3288686631) (lf 120410953392339) (lf 3293443)) (node (lf 5570256915) (lf 991287) (lf 1008925627905638600) (lf 3162439)) (node (lf 120407060603019) (lf 47834057990151) (lf 1892455) (lf 3391859)) (node (lf 368681) (lf 15906480331) (lf 13577380161131920359472) (lf 119857237147676))) (node (node (node (lf 13624254603) (lf 119860592590926) (lf 13624254603) (lf 13624254603)) (lf 7583703057) (lf 7852433491) (lf 3490077)) (node (lf 1237015) (lf 1414163272303001626) (lf 15101288605) (lf 3359063)) (node (lf 17044242358287) (lf 963883583378350214) (lf 62129454243881) (lf 3383707)) (node (lf 127005875314855) (lf 113813078204559) (lf 134706483716307) (lf 123155906297886))) (node (node (node (lf 2080497675) (lf 123159932829786) (lf 2080497675) (lf 2080497675)) (lf 92484965266054652776169490) (lf 12617996333166656798742) (lf 3162411)) (node (lf 100615985488007) (lf 4094074909) (lf 6510338127) (lf 3473761)) (node (lf 53328528793629) (lf 15638077641) (lf 1117024664621220008) (lf 123154966773776)) (node (lf 15637749897) (lf 62128917192721) (lf 16443662517) (lf 14630469667)))) (node (node (node (node (lf 1335443) (lf 123157516910646) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 8855446076609772716176) (lf 25636634718)) (node (node (lf 6493974569610265067656) (lf 133056342933606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1499191) (lf 53332287332377) (lf 3277117)) (node (lf 32437673615379) (lf 811075) (lf 63229100089443) (lf 3539307)) (node (lf 123705863938193) (lf 120410416439435) (lf 132507057873069) (lf 15704342552))) (node (node (node (lf 11208417415) (lf 133053390143546) (lf 11208417415) (lf 11208417415)) (lf 166029477363750) (lf 120410819158163) (lf 3482023)) (node (lf 14161207443) (lf 991285) (lf 1558297154224275530) (lf 3375433)) (node (lf 120409073868947) (lf 98531217785703672605851654) (lf 1612345848116297766) (lf 3228021)) (node (lf 1482915) (lf 14027432077) (lf 132506990739664) (lf 128653330300956))) (node (node (node (lf 11476885643) (lf 128656685744206) (lf 11476885643) (lf 11476885643)) (lf 131953275011240) (lf 1745107) (lf 3440927)) (node (lf 47830836387863) (lf 12685107371) (lf 14698520733) (lf 3490135)) (node (lf 10551960965571011592206) (lf 5436416071) (lf 108807751488355205353373736) (lf 3506559)) (node (lf 1384489) (lf 114363102445710) (lf 134156727894194) (lf 131951999451166))) (node (node (node (lf 43432789794823) (lf 131956025983066) (lf 43432789794823) (lf 43432789794823)) (lf 133603213615283) (lf 119311441649815) (lf 3408175)) (node (lf 819742003734659206) (lf 12685107357) (lf 6376087583) (lf 3162467)) (node (lf 2214846481) (lf 15638012041) (lf 1630362445917274154) (lf 131951059927056)) (node (lf 7181017131) (lf 114912858316945) (lf 2039929) (lf 1335397)))) (node (node (node (node (lf 2617368583) (lf 131953610063926) (lf 2617368583) (lf 2617368583)) (lf 11879686315) (lf 63228026200147) (lf 8657969249)) (node (node (lf 7674638256168252850312) (lf 136355146301546) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396146124410372118) (lf 103972048106303450790821912) (lf 3506497)) (node (lf 50031738740763) (lf 11953940565911115726914) (lf 133606435250403) (lf 3342701)) (node (lf 319523) (lf 1053962173263995018) (lf 16175177901) (lf 86871887822876))) (node (node (node (lf 109962438189190) (lf 14630469699) (lf 109962438189190) (lf 109962438189190)) (lf 1450033) (lf 133605092909203) (lf 3162383)) (node (lf 7748434236364146507923) (lf 11511308763640348606488) (lf 14698569931) (lf 3342667)) (node (lf 8043618172539944263826) (lf 113812943986823) (lf 127008828350631) (lf 3252619)) (node (lf 98967590600866) (lf 44535523139655) (lf 132506722107568) (lf 10603487262))) (node (node (node (lf 86321394720907) (lf 119861129461846) (lf 86321394720907) (lf 86321394720907)) (lf 32439284441139) (lf 2007253) (lf 3178789)) (node (lf 47832446984211) (lf 12550758555) (lf 1843405) (lf 3391835)) (node (lf 10805829775) (lf 7047094345) (lf 136904835915977) (lf 86871082516496)) (node (lf 401449) (lf 62127843434573) (lf 66528306159701) (lf 12215148598))) (node (node (node (lf 87420906365067) (lf 126458870415456) (lf 87420906365067) (lf 87420906365067)) (lf 8929043885775664726162) (lf 118761685926038) (lf 3162419)) (node (lf 963870386419851398) (lf 1532087) (lf 1843297) (lf 3408231)) (node (lf 2214830105) (lf 58829174317131) (lf 129758144512202) (lf 10603446296)) (node (lf 7181000715) (lf 132506252353743) (lf 136905641238745) (lf 15704809578)))) (node (node (node (node (lf 4765048839) (lf 113262180548666) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 63227757748243) (lf 3187075)) (node (lf 1812127763) (lf 100617260679318) (lf 136904298930391) (lf 3195205)) (node (lf 87421711769747) (lf 14228750536) (lf 827491) (lf 3482023)) (node (lf 1368227) (lf 7315529805) (lf 62129722695729) (lf 102265050841116))) (node (node (node (lf 5033287691) (lf 16107044931) (lf 5033287691) (lf 5033287691)) (lf 925745) (lf 1089988771796639890) (lf 3211543)) (node (lf 99516339626131) (lf 33539064422427) (lf 120410617757850) (lf 3539279)) (node (lf 10478020867438799962132) (lf 127008023109831) (lf 127008761233574) (lf 3187075)) (node (lf 3691307015) (lf 12322848423588720623630) (lf 1666395641519816786) (lf 10603749406))) (node (node (node (lf 1171471) (lf 128657222615126) (lf 1171471) (lf 1171471)) (lf 32439284424723) (lf 48934106488855) (lf 3309861)) (node (lf 47832446984199) (lf 4094124077) (lf 1679517) (lf 3539291)) (node (lf 1318945) (lf 14564270279) (lf 132506789159081) (lf 102264245534736)) (node (lf 11879653543) (lf 53331750412305) (lf 16712114419) (lf 13825064995))) (node (node (node (lf 113810124972175) (lf 136354475212896) (lf 113810124972175) (lf 113810124972175)) (lf 4094074931) (lf 53332287348821) (lf 3522871)) (node (lf 5972893717) (lf 499761) (lf 12987084341976450596896) (lf 3178857)) (node (lf 6509830173) (lf 99739700883462732043010058) (lf 129207784521898) (lf 12482723864)) (node (lf 129204227498123) (lf 123709085556881) (lf 136905574121688) (lf 16241680498))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d9a44fc43308e5 0x148c2c348a18482 0xc24187852c9147 0x65c0ce852e914b) (w 0x22a61b2831e914f 0xf32455c3d30799 0x169a456c3d106ba 0x1d1c32548af847e)) (q (w 0x21fa458c6930c97 0x1a4a459c8770a86 0x12543c848b58e8e 0x52245bc89b10f6) (w 0x138c0b988b9822e 0x22ee43987d31062 0xf3245ec04b0109 0x18cc34c48bf87de))) (q (q (w 0x230608b88248d33 0x19b2461c5170a71 0x1cf437248c58e8e 0x13a4280473b8e76) (w 0x150c2fa48c782e6 0x232e32586e29193 0x18d631a87450c1d 0x183c37187470e89)) (q (w 0x1a12467c501119b 0xf9c3ab46858e8e 0x18bc37d48d18f9e 0x19b2469c5330df7) (w 0x12543c2466d916a 0x235e0f0856691ab 0x22a246cc029079d 0x23761e788db8746)))) (q (q (q (w 0xc7a46fc7470e35 0xc7a470c3ef07ea 0x18cc32a48e38712 0x239e0f5857891cb) (w 0x161c32d87370e25 0x1bac31d45878352 0x23a60e0822e8c77 0x1c6a475c2b50f19)) (q (w 0x122c3c448ed918a 0x1d3e3a7860e91df 0x195430786330ea1 0x19c438f86508cab) (w 0x23ce17087b091e3 0xf3a47ac0cf0f0d 0x60c28048f78642 0x45c0a5418387ce))) (q (q (w 0xf4247dc17311f3 0x150c45748dd91ba 0x138c27487c491fb 0x219c27787c691ff) (w 0x7d411848ff91fe 0x1d9a481c7bd1203 0x169a482c17302de 0x1c6c28085f38be6)) (q (w 0x9cc00849078dc6 0xfe41e749098346 0x195c39f86769217 0x11e233bc1a904d2) (w 0x1bd2486c35d06ca 0x23c40a546f591be 0x86410e860a91bf 0x24463428692921f))))) (q (q (q (q (w 0x236a489c58b0b5d 0x177c2e84915889a 0x24661fb850a922f 0x4248dc55b0bf1) (w 0x1bac374491d8fca 0x1aea490c697123f 0x100c28546bb8e3e 0x249630d87c69247)) (q (w 0x1af2493c61b0f11 0x18b433e46bd8dd6 0x19f646584fe8c5b 0x1b52494c4eb0f89) (w 0x24ae37186d58e8e 0x1a1a496c6310d15 0x24b436e46878e86 0x24be30d8824925b))) (q (q (w 0x42498c61b10cd 0x1fb400847e98fd2 0x1f6e3ed80109267 0x6a431e87190cb9) (w 0x18ac35240bd817a 0xc7a31ec661062e 0x135c269893587e2 0xf2249cc50b126f)) (q (w 0x130c49a493b867e 0x1d2e3a5860e927b 0x24fe26b84d3063d 0x19c2490c921060d) (w 0x1a5411989418c5e 0x139c27888589287 0x4e40058136928b 0x4e61f5831e826f)))) (q (q (q (w 0x251e3e084f31089 0x251c27a84f10f85 0x1b2e39e86ca928f 0x252e23389498c9e) (w 0x1c8a363c7470d8d 0x424a6c5a70c66 0x1c7c3a647d78fae 0x8cc338c60f0ce2)) (q (w 0x25463198674929f 0x194a4a9c4cd063d 0xa9c43f46538c62 0x19624abc80f12ab) (w 0x1a060d486810e82 0x18c631886e909fd 0xc5a3f2c7e5036d 0x18ac33049598d3a))) (q (q (w 0xa14352862b8352 0x177c2fe4661862e 0x13cc27287c692b7 0x8cc46286e292bb) (w 0x25862ca85ae92bf 0x15e24b1c5df0b9d 0x250c18349658a2e 0x1ae63a386b89287)) (q (w 0x100c49f49678dc6 0x25ae3a186d692d3 0x18543e9496d8d92 0x25c62ad893e92df) (w 0x185443249738c02 0x25de2ef85f892eb 0x21fa4bcc6bb0ca1 0x16d24bdc6110c2e)))))) (q (q (q (q (q (w 0x185443f497d8b2a 0x134042497f8c36 0xc7a4c0c3cf0792 0x5324c1c3c9074a) (w 0xfac4c149859296 0x24a649487c29307 0x24a427984ef10ad 0xc1c45a87449253)) (q (w 0xb843d647458c1e 0xb8441748b59052 0x150c29849878f66 0x1bd637a85a69313) (w 0x1a064448681056d 0x1f0a3f0c7e10021 0x25764ae885909d2 0x262e43b84e90f95))) (q (q (w 0x1f444c6c50f0f99 0x26462878878931f 0x263e4c784e910fa 0x1fb63f684e90f71) (w 0x264e3d4810710cd 0x265611988f10299 0x7324cbc42b08ed 0x7842db41cd833e)) (q (w 0xd9c2b2499983be 0x1eb24cdc5b50b62 0x267641487cb020a 0x226a4cfc6550299) (w 0x25ee4bd887b0c26 0x26861b2836b0b6d 0xf441b283a3081d 0x18bc38e49a3879e)))) (q (q (q (w 0x864112857a8c5f 0x1c163a38704934b 0x1ca24d3c343079d 0xe8c1cb49a98e7a) (w 0x1c924d5c3cf07a2 0x70443547258e8e 0x6143c24747901a 0x26be39f861c935b)) (q (w 0x26c60d480030cae 0x1c9a4d9c1ef03ee 0x8dc2da47278e86 0x26de0fa8234936b) (w 0x225a4dcc2b50f11 0xa943c249bb854e 0x8c43368306937b 0x187c30e80028cdb))) (q (q (w 0x187e1ae834a8c3b 0xf324dfc031079d 0x19ba30fc3d10c3e 0xad43c249c18e86) (w 0xa9415387949387 0x244648882c8938b 0x20224e3c1f51061 0x1dda4e4c80f09ce)) (q (w 0xfcc18f49cb8556 0x18ce319868c939b 0x146a346c1c10a65 0x1442bf451b834a) (w 0xe341e849cf809e 0x12c026857e93a3 0x2124272884493a7 0x275e12085a693ab))))) (q (q (q (q (w 0x276e30689d987ce 0x1f024eec58b0af1 0x1f1a4efc4e709d2 0x277e4ef884909ea) (w 0x1e224f0c8ff071a 0x1eea4f1c77709d2 0x1e224f2c80f09d2 0x13244a949e7854a)) (q (w 0x25164a289d493d3 0x1f323f6c7ed0021 0x1c2a4eac87909d2 0x98416349eb8e3e) (w 0x27be3a1870693db 0x15c24f8c3f3079d 0x1cf438449f38a1e 0x1ca62df856b0e52))) (q (q (w 0x16ba4fac6330589 0x18bc4ed49f78aa6 0x23b6476823093f3 0x15aa383c9c10e0d) (w 0x1cfc35849c18b02 0x24f6260893c8d63 0x1dba4fdc38d097d 0x17e24fec23f047a)) (q (w 0xcd41e749ff8a82 0xccc24c831e9403 0xd22501c47b08ee 0x281623d847706be) (w 0x281e24e833308f1 0x1be2504c433097d 0xcfc1e846f98e7a 0x282e02483cc8e7b)))) (q (q (q (w 0xc7a506c4c3063d 0x243423b8a0f88a6 0xccc1e44a118756 0x28561af84769427) (w 0x159248ac91508f1 0x15962d785b503ca 0x285e24c849d063d 0xc7a50cc34108f5)) (q (w 0xd7c18f4a1b894a 0x287e227831e943b 0xf32260c4c11419 0x6c41284a2182ae) (w 0x287c508425184a6 0x17e2129c3330756 0x15043004a238baa 0x289e0f28600944b))) (q (q (w 0x4e2514c9eb0add 0x23b42d24a2b87e2 0x28b61fb83c891db 0x4233ac94d0ce9) (w 0x26bc34e477b8ef6 0x26c234ec3170006 0x14ba4a6c25704be 0x18342a181c10dea)) (q (w 0x26be22784768deb 0xc7a0d5c1ab0021 0x13b44044a2f8806 0x13b43c34a31901a) (w 0x18f40d44a338f06 0x215c08687a4946b 0x1e142758786946f 0x28ee05780f49473))))))) (q (q (q (q (q (q (w 0x1c82490c92109f9 0x10cc23b47218dd6 0x28fe22b85cc947b 0xe341e44a41885a) (w 0x158425085f89487 0x285650a847a948b 0x12fa523c0610eb9 0x33c0a44a49874a)) (q (w 0x14dc28d4a4b89e6 0x29363a1864c8a6f 0x185443d849f1135 0x233427e4a4f8c36) (w 0x294e4b5874894a3 0x1a7252ac60f095e 0x14f252bc37506f6 0x173252cc36706ba))) (q (q (w 0xb042e24a5b8a2e 0xd8c01b4a5d8ae2 0x15442db4a5f804e 0x1b5e52686d694c3) (w 0x293620e84130d39 0x1c7c3a6c74d0c1d 0x286e2518a1a94c7 0x12ca517c3fd145d)) (q (w 0x1d3a532c379020e 0x1b6a533c6dd0dd6 0x15c4257870b0e3e 0x140238fc3790e17) (w 0x4140a448cb9196 0x33c243894a94d3 0x58c3ba494b9496 0x8401b4a6b8ea6)))) (q (q (q (w 0x11ea010c099012a 0xac4c04a6d867e 0x1445054a6f879e 0x12c449584fc9417) (w 0x16fc375872c9257 0x1a4435b4a718dba 0x1ade00183810c52 0xe1c539c5910aed)) (q (w 0x29de03f83ce94eb 0x18f2374c7210dd1 0x52231ec1a90892 0x155429d47219196) (w 0x195445c48cb838e 0x1d263a4860e94f3 0x11da352c6a5062d 0x19540a44a7b8536))) (q (q (w 0x29f62d485f88cab 0x1b3a38eca630e39 0x18cc3a846cf8dd6 0x29fe30782cb14c7) (w 0x11da33fc69b0cfd 0x2942540c4730062 0xb41e44a83830a 0x233427d4a85879a)) (q (w 0x2a2601483d0950f 0x11ca545c3f71509 0xd2a546ca810692 0x1692547c3c9150a) (w 0x127c2fe4a9187ba 0x2a562c8831e9527 0xc7a54bc0dd0291 0x150c2964a998762))))) (q (q (q (q (w 0x1b9436584649537 0x2a762ac86008dcb 0x2a7e2ac81c70a75 0x2a862f1826b0b9d) (w 0x2a1a350c6a1062d 0xcc1a34a8787ba 0x14fa551c5390a76 0x235c29f4aa58686)) (q (w 0x15442fc48d78a72 0x7ac1b9857a954f 0x2aae08b82ca9553 0x12ca556c387151d) (w 0x1a8c18b4aaf822e 0x1cee39d85f48d47 0x14b429981d50a9d 0xefc4b384fe83ab))) (q (q (w 0x1bac36e4ab180c6 0x2ace09884be8dbb 0xe52531ca630c1d 0x15042964ab5800a) (w 0x298e53182c6956f 0x15e42bb80530729 0x183c52984b09573 0x2aee229850a94a7)) (q (w 0x11ca55ec3250779 0x15442d74abf867e 0x18e031814a9583 0x9e228cc1a50a31) (w 0x67c0e542798346 0x14760d2851c8397 0x80213bc1a304ed 0x68410142018342)))) (q (q (q (w 0x8160d082048407 0x293a13ac1a304e9 0x18444644a4f8c32 0x176e29285da9193) (w 0xcc2463c61b118d 0xc2c1c143318612 0xe0618583808707 0x7ea1bfc30b06fd)) (q (w 0x14842a641fb8332 0x153e290854e8a9b 0x9a22eec5250bb9 0x66c13342698336) (w 0x1626291858884cf 0x108a212c30d0849 0x65c0e24423861a 0xcbe184832e838b))) (q (q (w 0x144a196c3090659 0x6742884513833a 0x14560ce85148a23 0x60a45cc4ef1171) (w 0x13a447d41838c2e 0x19de0cd867691f7 0x1ada340c8010d01 0x6644d946b78616)) (q (w 0x295e1858a569367 0x252a490c61b1241 0xc34526494b89d2 0x1c862748720949b) (w 0x260a495c4e31255 0x185448349838632 0x189e3138002920f 0xa314c6290005)))))) (q (q (q (q (q (w 0x188c00146218c42 0xe31280028c47 0x6a2312c6570351 0x196c0d446578cb2) (w 0x196e32e81a88cb3 0xc5a0d4c65f0351 0x1abc1ad43178d3e 0x183e3a8860e86b7)) (q (w 0x191a322c7430c89 0x1a6c32446478dd6 0x197639f86ee8c93 0x18da32fc73f0d4d) (w 0x1cfc33146378e7e 0x199e39f86668cc7 0x195a310c7410c41 0x1d0418b46578e82))) (q (q (w 0x1a6e39b872e862f 0x1962311c7370c45 0x1cdc35046598e6e 0xe38c80028d3f) (w 0x1aaa32dc7190cb5 0x1b8435a46a18dc2 0x189e37086268d4f 0x18a2351c6e10d45)) (q (w 0x67c00846298d22 0x6be0d78010833f 0x420d2c1a50021 0x6840084195832a) (w 0x68e0d180108343 0x420d6c1ad0021 0x1fbc00846918fba 0x1abe3dc80108d57)))) (q (q (q (w 0x4235ac7f30021 0x1fec00846e18ffe 0x1bbe3cd80108dd7 0x4238cc8030021) (w 0x1d6c008472f8fee 0x2600481b68023 0x6da006c00d036d 0xc3c289400f801e)) (q (w 0x14461878510836f 0x6da289c30f0a29 0x147c28841b78a3e 0x144e28f85128a23) (w 0x23f228ac4f3152d 0x5b44a547378c22 0x1d0619083c88e7f 0x287a3a1c1c904e9))) (q (q (w 0xde455e4751874a 0x3400481a28eb7 0x1ee61d283cc8f37 0x1f7621e80b50b9d) (w 0x28d23f7c5950ac9 0x2a3a2a4c5490a96 0x113c51f47f3870a 0x173c22885d28fef)) (q (w 0xf0c4bc814a8ff7 0x91e12385a48fff 0xf24401c04d072d 0x8fc2d248fd879e) (w 0x28fe06a86289297 0x2a9a54bc14d01b6 0x2bc21e4abd8bc2 0x2b1628685d29587))))) (q (q (q (q (w 0x1b12563c04b0409 0x10442e846c58c52 0xacc33b4ac984aa 0x9542088ac49597) (w 0x2b360838a4a958b 0x295a567c55112c1 0x1b7437e4ad18842 0xde4192852d095e)) (q (w 0x141a583ce95a7 0x2a3c1cb8ad5809a 0x2b6612a85c295af 0x67a56dc2db0e89) (w 0x18a43814add8056 0x2b862c58ab895bf 0x118c2b589eb0d99 0x106c1bc83250a1e))) (q (q (w 0x23de02f88f695c7 0x1ab631486ad065d 0x14b2572c41108ed 0x26a436c4ae7864a) (w 0x29c653884ae95d3 0x16ba575c02d08f5 0x8342c44aed8a82 0x5fc4904aef8ad6)) (q (w 0x2bce1bc8a5495e3 0x2bd626e84df063d 0x1c5a57bc31d0951 0x61427e4af98c56) (w 0x110257dc70d123e 0x2bf623c8473015e 0xce457fc5530a71 0x2c0e28685c09603)))) (q (q (q (w 0x2c1618d833915f9 0x14e2583c15508ed 0xd742d74b098672 0xd9c2d84b0b86c2) (w 0x145c2bb4b0d8b6a 0x176e14385da961f 0x2c462f284290b99 0x14f22edc5db0be9)) (q (w 0x179c2e74b138672 0xf4c2b24b1584d6 0x2c661498266962f 0x17042df80a90845) (w 0x2c6e37885108847 0x2c762c6838b0aed 0x12a21d4c3a90121 0x11ec22a8b1f86be))) (q (q (w 0x1c0a590c0e50ba2 0xce42394b238c56 0x285414e853c964b 0x2822593c3390aa6) (w 0xdcc1df4127824e 0x14fc1b0853a9653 0x1b9637284fc9657 0x2bc2576caed0a59)) (q (w 0x18142e64af185c2 0x2cbe1d28ab8965b 0x11e2598c517161e 0xc6457b4b33868a) (w 0x2cd6585847295ef 0x244a59bc67d0291 0x2cd459cc36506d6 0x18142d74b358b16)))))))) (q (q (q (q (q (q (q (w 0x179c13785ce9677 0x2ae42e3860a967b 0xe54005843c967f 0x2d0e19284629683) (w 0x2d1618d835d15f9 0x170a5a3c0c715c9 0x2ce44914b498822 0x2ae42a9851a9697)) (q (w 0x275a5a6c58b1226 0x132c18f49d787c2 0x3a45994b4f899e 0x2d4e074847896a3) (w 0xf74466c8cd09fd 0x2d5e19d847896ab 0x72a5acc2650b85 0x2d6e29d85390066))) (q (q (w 0x16ba5aec47d0bf9 0x11a25afc58d0802 0x15da5b0c41f01aa 0x156c18f4b638b1a) (w 0x128424d831e96cb 0x2da62ab853896cf 0x2cca584c5571611 0xd7c5514b6b81da)) (q (w 0x33c3904b6d8a72 0x114c1d588a88e43 0x2dbe2a886009153 0x17ea5b8c255053d) (w 0xe2c5394b738bd6 0x1d2c4d485be94e7 0x130e2618a1a96eb 0x15da5bbc55d0c01)))) (q (q (q (w 0x2de62c58b2f965e 0x15f25bdc2170499 0xd8449f4b7d86e6 0x2e06517891296ff) (w 0x2d0a568c41715a1 0x178c2fe4b438836 0x2e1621c85d29707 0x182a2dcc2490b71)) (q (w 0x3340a44b878b02 0x2e2e22684a69713 0x2d9a5c6c3ab063d 0x165c3054b8f899a) (w 0x1f763ee85cc9723 0x1d025c9c00501dd 0x7942b1474186e6 0x2e5e19f8538972b))) (q (q (w 0x2e661e4835f151d 0x265a5cdc387063d 0x874100499781c6 0xc84287852c973b) (w 0xd0446c8478973f 0x2e862f485fc91b3 0x17a418f4ba3863e 0x2e9e2ab89e8974b)) (q (w 0x2bf25d4c33313d1 0xf325d5c31b0666 0xe442bf8bad8096 0x2d8e1c38b62975f) (w 0x18aa5d8c31b09c1 0x19da5d9c243048a 0xdcc1e64bb584fa 0x2ee61d28a0e976f))))) (q (q (q (q (w 0x11da5ddc3910799 0x17325dec43701ca 0xe1c45f4bbf8bc2 0x24ec1d385ae917f) (w 0xf225e0c3ed0aa2 0xfb44e64bc3870e 0x2f161f98a12939b 0x2ab25e3c43708ed)) (q (w 0x2ce45074aad8632 0x24ec40183ce9793 0x19e41334803867e 0x2f3635187329797) (w 0x2e5a5e7c6e90a01 0x7245524bd18aa2 0x7241a1853c954b 0x2f56226844097a7))) (q (q (w 0xcfc23c80af157d 0x2f660ef853c97af 0x2f6e29c836b11ad 0x2da239dc73b0a01) (w 0xb841644b69866a 0x2f7e14f82fc97bb 0xc7a5f0c1df0395 0x15642fd4be3875a)) (q (w 0x2f9e37485a697cb 0x11925f4c337079d 0x47c0ae4beb8836 0x2fbe20d846297db) (w 0x2fc6199843708e5 0x2fce257896d08d1 0x11ca496c92d0591 0x24fa5fac4330666)))) (q (q (q (w 0x2ce447e4bf7894a 0x17e25fcc31906be 0x2ff62d78bfb8c0a 0x17e25ffc5eb0bf9) (w 0x2fdc2854c019152 0x301631982c89807 0x286a4b0c961063d 0x4342584c0787d6)) (q (w 0x302e28b88d69813 0x303601780af033d 0x7ea607c34108f1 0x2f2608c6250cce) (w 0x3fc2258285013a 0x4fc25881d70422 0x192436a83070282 0xb8437686e30d32))) (q (q (w 0xe842258660813b 0x50409f81d70422 0x11ec1e384be817b 0xad440d40ff886a) (w 0x8460bc877c8283 0xf421d0c5170afd 0x112e50c8341097a 0x12f623c844d11b9)) (q (w 0x2032330ca190682 0x44c3144c1386f2 0x8ec3124c15821e 0x4543134c178472) (w 0x135418f4c198222 0x10044be4c1b89b2 0x8e411d81a8983b 0x3c00687d6983f)))))) (q (q (q (q (q (w 0x2f860158be09843 0x1732610c0091841 0x1df2611c455089a 0x145c6114c25819e) (w 0x30a6226843c984f 0x1ada615c3ad0af5 0x16ec29b46b7807e 0x28362298a0c8a6f)) (q (w 0x2b0a4c2c0cf1309 0x25b42314ac3889a 0xe9c1ca496d896a 0x2f342ed4c2d8af2) (w 0x2f3630d874e8bb7 0x24404a81e314bd 0x79c1b7802094bf 0xdac18f40218132))) (q (q (w 0x1f5c4848b848133 0x30c610f85b4985f 0x1f5a07ac00b01e9 0x52a619c0ab1416) (w 0xc7a61ac10709de 0x30e62668c37866a 0x290c2bb890d17c5 0x30ee17b89e497c7)) (q (w 0x5f43cb4c3d8382 0x11e44548a84987f 0x31064ef895d0682 0x11ca621c9e911fd) (w 0xfd46214c459152 0x284c6214c4793be 0x310e62389df12ba 0xf3a576c6fb15d9)))) (q (q (q (w 0x1f4a624c34100fa 0x25742398b670556 0x23fc4ef8c43070a 0x39407687ec9897) (w 0x312c4f24c4d92ba 0xe3c23d89e3189a 0x277c19988ff1886 0x2d9c3e94c4b92ba)) (q (w 0x313e2a0854306e2 0x312c21a8c490fd9 0x23fc1c78c4712ba 0x23fc4f48c4313be) (w 0x311e37c852e9887 0xe3c625c8a90791 0x314e1f983c898a3 0x2eba620c0291881))) (q (q (w 0xccc3f6831f075a 0x277c2bb895d0682 0x311452143ad93c2 0x12c3f64c559752) (w 0xeb45f183d10052 0x10cc213851b0afe 0x25744f08c55086a 0x240a1d6c8ff13be)) (q (w 0x1f4c4a886f51876 0x18142d285f90e46 0xeb44ea860d0b02 0x310c3ab82410a4e) (w 0xc1c16d860a8deb 0x2f8e30687230d32 0x2f8c39b8c010fa5 0xa3413b473787a6))))) (q (q (q (q (w 0x1cdc30382d905ee 0xa040ee863c8e6f 0x140c4ed85830b0a 0x15b42df85c50116) (w 0x1c9c31d891f0e36 0x19bc33988c513de 0x1cdc3de890303ea 0x1f3c0be82410dea)) (q (w 0xd341f983670f2e 0x133418f84d11152 0x31043f6804b0092 0xf241e883d300be) (w 0x1efc3db89df0c1a 0x310c3ab87c70f92 0x109c21a841113aa 0x23fc219898f0fa2))) (q (q (w 0x22e29383ad12ba 0xa040eec6590d65 0x6f42c1858506fe 0x15b42b885bf0b8a) (w 0x25443828725045e 0x169231dc7230e36 0x2ea4045463d8b02 0x12dc47f895d13be)) (q (w 0xa44c0408b91fe 0xccc1f98a15079e 0x310c4ef895d13d2 0x1b9a337c08b11fe) (w 0xdb42818c4f13f2 0x11cc0be847d1152 0x133426883330f2e 0x19bc3e783e713d2)))) (q (q (q (w 0x23fc4ef895d0c1a 0x22c62187570f8e 0xdac537853c8117 0x310c55f89e91152) (w 0x277c04587cb067e 0x2f6a281c8ff12ba 0x14745b3831f1602 0x1f2c19f89e1070a)) (q (w 0x109c21989df0116 0x24ea337c8ff12ba 0x277c4ae866f1152 0x19be281808b0f96) (w 0x23142bd871b0c79 0x904119851d0c7b 0xd9c0dc87cf172e 0xc7c0258a59178a))) (q (q (w 0xf4c02f84cd0fda 0x183449d83d11882 0x1f2c19f8c430eae 0x10cc21a89df0116) (w 0x23fc4ae8503084e 0xc7c6068b2a8deb 0x27841c2838f0a3a 0x109c33784790dea)) (q (w 0xcfc47f85030866 0x25744ef808b0f96 0x11cc60684788117 0x18f631e82328a07) (w 0x19be5b382ab10fd 0x277c4ae8c4b08e5 0x313433789e48deb 0xe144f1847b18a2))))))) (q (q (q (q (q (q (w 0x11cc47f89df0dea 0x2ea404584e912ba 0x19be47f895d13be 0x8ca37ac9510461) (w 0x2d9c30046758cea 0x277c50989e88e6f 0x257447f866f096e 0x14740dc863c918b)) (q (w 0xd9c1e9853914b2 0x8cc61e88248c7b 0x1c8c31d895103ea 0x1fac43a84ab076a) (w 0x1fb401c887d0822 0xeb44c789d5086a 0xa445e863d1316 0x22843b38061121a))) (q (q (w 0xccc1f9887b07ea 0x109c1d5831f13be 0x19bc21984b7118a 0x22c274895d11fe) (w 0x180445943ad8c1a 0x22f431e83ad0b4e 0x12dc219860d0052 0xd9c19988a907a6)) (q (w 0xfcc43d88a1121a 0xc7c1fa876700c2 0x257433784270756 0x13a44ef88c511fe) (w 0xccc25b83d10116 0x19bc21383ab063e 0x277c46288ff12ba 0xeb648883068117)))) (q (q (q (w 0x2e32306cbd508f1 0x9d231dc4bf089e 0x174c2e6863d851a 0x1fb648a83ce8cdf) (w 0x174a462c4351409 0xa342e948ff8866 0x26c2481c4330b9a 0x9d42e949118416)) (q (w 0x1e0a48ac4331206 0x2924507495d854a 0x14fc0f081ca9317 0xa943c3498f8a72) (w 0x22c17d880d13ab 0x12f625e847a93b7 0xc1a4efc1850f0d 0x203a4f0c2e102f6))) (q (q (w 0x279617d89e393ce 0x276c27189f98116 0x2ea60bb878893b7 0xd0450c844d08f1) (w 0x30ee1fd876697c7 0x30f611f823d10f6 0x1ea2620c33513d1 0x28544c54c4389a2)) (q (w 0x313621a8c4b88ee 0x15da627c339131d 0x15ba5cec57f173a 0xdac29e4c518e0e) (w 0x315e26887a298ab 0x139c4ae4c5985c2 0x22c17d8c5b9392 0x1dea62fc9f918bb))))) (q (q (q (q (w 0x14fa630c78501c6 0x56c0454c63867e 0x20c040877a98cb 0x1e12633c08b18be) (w 0x276c633812901fe 0x22c62f89f909ca 0x26f44054c6798ca 0x4a417d80ff18d3)) (q (w 0x317c4fc84e513b6 0x1f5a07fcc650116 0x20417d8c65854a 0x319c07f808b0106) (w 0xa943bd40ff98be 0x25744e44c5f8fae 0x27e42738c5f0896 0x276c0ae812b05f6))) (q (q (w 0x31a2225c08b01fe 0x22c17d89f909ca 0x13944de444b8896 0xd7431d49bd93f2) (w 0x4ac4e4c3d1079a 0x26f44054c67871e 0x2514633891d01ce 0x27e427289db0116)) (q (w 0x3192073c44b01fe 0x3ac2728c6118ce 0x3fc62d80e918ce 0x39c07589db13f2) (w 0xc7a073c44b0116 0x38c634444b8672 0x39c09482fb02ba 0x13944ed808b01fe)))) (q (q (q (w 0xcfc4c740e793f2 0x24761c6857e81ff 0x25160e181bd1361 0x26f630583b109c1) (w 0x276e13c828d0bf5 0x22a62dc2410ebd 0x22a0a8c0e702a2 0xf42633c0e702aa)) (q (w 0xe3c129c3cd04a6 0x312c21a86610ef6 0x199c3124c6b8f0e 0x10d41c787d68ccf) (w 0xbec625866104a6 0x203c271880d02aa 0x22c0a882fb01ce 0x31b639385c284a7))) (q (q (w 0x1e1a637c951045d 0x31aa638c78909c6 0x31c2635c4ab054a 0x319c1298c6b054a) (w 0x1fb4536415182a2 0x26c2129c33f0e7a 0x11e23f6c30f0a3e 0x3172633c36b06c2)) (q (w 0x27a20a8c9f902a2 0x4a462649f998ce 0xac016853e98bb 0x11dc19c898a98d7) (w 0xce423c498b88f6 0x31ce39385c498e3 0x39c045815702a1 0x3d600280f481cf)))))) (q (q (q (q (q (w 0x10fa0a8c2fb101d 0x70443b443f889e 0x31de17d8c6898eb 0x27c2073c0e70116) (w 0x13944f149f1866e 0x22e04582fb01ce 0x8ba073c5510a75 0xa9451c4c798372)) (q (w 0x31f649f808a98f7 0x24fa63fc33518a9 0xbec4064c818aae 0x31ee275892918f6) (w 0x320e49c8c071805 0x1fda642c335127d 0x1f72643c31f0a2e 0x21b2644c5df09a6))) (q (q (w 0xd841a54c8b8a1e 0x28ac6038ba0991b 0xd2e1af834a980f 0x16ba647c50f0b81) (w 0x2642fd4c918ab6 0x324e2ef80998bfa 0xa2c2be82d104e9 0xb462c8860b074a)) (q (w 0xb442fe8c231925 0x177c2e785cd016a 0x15e41d3857e85a3 0x19403987568afb) (w 0x1f0403087609927 0xf842d34c959926 0x3266039899e992f 0x119263acc75101d)))) (q (q (q (w 0x4143d14c9b81ba 0x1ec264ec81f0f82 0x327e41687cf020a 0xefa650c58f0af1) (w 0xd9c2ff4ca387ba 0x27d43074ca586ca 0x3400486e093eb 0x3400487da994f)) (q (w 0x113c2204ca9801e 0x343574cab8972 0x17b2656c00f0012 0x32be30585ed88ae) (w 0x14fa658cb2b068d 0x113c21e4cb38a2e 0x32de2c98578996b 0x32e61ef83e710a1))) (q (q (w 0x32ee3da84950ee9 0x32f643984950f0d 0xefa65fca2f0b6d 0x162c2d84cc18d72) (w 0x33161bc83bc9987 0x182a663c4371409 0x143c4094cc98bbe 0xdec1ba8a4c9997)) (q (w 0x182c1d8859a86f7 0x11dc54080ee8b37 0xde42bd87cc999b 0x19411883bf03d6) (w 0xffc202831e999f 0x2e3622b8b8c99a3 0x168a669c3dd09fd 0x335e11f8cd58a86))))) (q (q (q (q (w 0x2c622e4c5c90a35 0x182a58cc27d0142 0x15442d84b8d971a 0x30c62cb8c3099b3) (w 0x254435c8b29199d 0x186c27f86ed0dc6 0xf4c11b8c95030e 0x1f0420187c70116)) (q (w 0x2c34203875707e6 0x186c4664b298b2e 0x1f14268879702fa 0x1f1c04583d31652) (w 0x5f620387570806 0x24fc0be83ab0819 0x13244e6440d82fa 0x13fc04e8a509653))) (q (q (w 0x2ca43e2809d821a 0xfdc04587c70c36 0x1edc3ab817b081a 0xbcc3cb83d30f92) (w 0x5f45c682ed0f7a 0x1edc04e440d8b2e 0x27630d817f0f92 0xc7c04e84c90f89)) (q (w 0x1024200808b0f8e 0xbcc3de8797081a 0xf4c0be8b8d05da 0xbac305409d8b2e) (w 0x114c2fe417d8bd6 0x13dc25584e1081b 0x24fc3e34ccf827a 0x2bd43e28797199e)))) (q (q (q (w 0x17ac2db855b13d2 0x3002667c17d0762 0x186c5414cdb8b52 0x337627b808b1507) (w 0x336c66785ab16e5 0x2ff2667c5eb02fa 0x2cec2fd4cdb8aba 0x337e2ae8b771152)) (q (w 0x32b2670c1850eed 0x333e6678cdf99be 0x32b2671c58b0c15 0x2bc2672cb7717fe) (w 0x1e5c18f8595136a 0x1f1c57a88a908a6 0x1ef42ad893f0116 0x26d6672847d199e))) (q (q (w 0x26d64da8b7319bd 0xc7a667c3790965 0x1c1a44cdf880e 0x30a2672c44115fa) (w 0x7d42b64ce796ce 0x1e5c0bc877699d3 0xdac1af88c299d7 0xe1c2c88b0e99db)) (q (w 0x802643c335190e 0x262c5984cef80a6 0x6c45ad8361068e 0x9c405880ad19de) (w 0x321c28b8007016a 0x15d4598498b8aea 0x290418f4cf1990e 0xcf4678838b19e7))))))))) (q (q (q (q (q (q (q (q (w 0x14c28b898b0d5e 0x1c21e498b85a6 0x10dc3574cf1868e 0xe2c6784cf5868a) (w 0x10e4357438b863e 0xe2c18c833d1572 0x262c2e987fb19ea 0x321c28b857500a6)) (q (w 0x10e41c986ae8717 0xce419e8b2d1682 0x15f42bc8c870636 0x33cc2bac5170716) (w 0x262e28b838b0afa 0xe540028b11068d 0x15f42ba831f1316 0xe2e64385170716))) (q (q (w 0x2c3c54a85171621 0xf5c2ed45758716 0x18bc39c85a107b6 0x122c23186cd0d8e) (w 0x173430884110eee 0x110c2c585e50f9e 0x1f0c5518541152a 0x1efc3e284ed0aea)) (q (w 0xc8428b85bb0f92 0x16043e98c870f82 0x2a522bac38b161e 0x145c1c58b0f1482) (w 0x8dc04945758aea 0x176e11a822f192a 0xf041f085b70f9d 0x1b1e04987571926)))) (q (q (q (w 0x77c6568b1516b5 0x176c33986bd0d8e 0x1f0419089d3008a 0x15fc0f58b0f043a) (w 0xd8c1b0835d0716 0x6e419c8c87128e 0x11628b85751656 0x1eea2edc4391659)) (q (w 0x32b40e386739396 0x15fc587821d0bce 0x1abc2ed87dd0a2e 0xce419e8b2b008a) (w 0xe2c58785750636 0xb42022c5170fa6 0x259219ec5cf04d6 0x2a7c6568593121e))) (q (q (w 0x177c16885cf04d6 0x116022838b8a2e 0x15d62c68553063d 0x7fc4c78b151959) (w 0x145c29f81e1000a 0x8020ffc0451186 0x176e2f385cf04de 0x14fc0f0821d195a)) (q (w 0x7fc02288c30a2e 0x145c0da85da8d8f 0x1d0c35745db83fe 0x1c138898e8e87) (w 0x29523a1c53f0e86 0x2c3c1b987cf0c22 0x24a43e984110d8e 0x1f142e785df086e))))) (q (q (q (q (w 0x7fc3a185d30872 0x7842ed8cad03fa 0x11446185170a7e 0x262e04e85b4928f) (w 0x251c35781c90ce5 0x173c2ef87d31316 0x32b410b81fd0e86 0x7840ff86c70bb6)) (q (w 0x11446185170a7e 0x173c135867283ff 0x164c3e98cad0bce 0x230c29f81e10716) (w 0x145c0ff8579008a 0x7fe14e8478808b 0x1d32135c38d0799 0x2fca14ec50f11a6))) (q (q (w 0xd9c2b3438b8836 0x1b1e24288ee8bb7 0x1b1c3ca848710fd 0x1d0e46a88588d8f) (w 0x2192469c4110ba5 0x24a3a1c6c70e86 0xd8454648d586de 0x1b7460448ef88e6)) (q (w 0x102464a49478822 0xa6c31e498b87ee 0x10a423b85cd015a 0x1f4231ec7fb1846) (w 0x3443bb4045808a 0xc641cb88ac94ab 0x2cb60b08b88952b 0x11cc5a0c3610c01)))) (q (q (q (w 0xbdc17d87bc9713 0x1d5c0c387c697e7 0xf744044905920a 0x7ac2bd4c87902e) (w 0x33c650b850a9927 0x202a679c0731011 0x19c314480b984a 0x12745064c258d4a)) (q (w 0x31ee22d8c7a941b 0x32aa561c46d1585 0x13bc5574cab8166 0x1e6e007879a955f) (w 0x326a67ac3f31921 0x13ac5f54c9b89e6 0x29962768a6497d7 0x18a3adc4ed0eb5))) (q (q (w 0xd945a2406389ea 0x23e627788f8968b 0x2c125a1c4ed1685 0x13cc5b04cf78942) (w 0x2b360b08acc96c3 0x2f325fcc36517f1 0x6743f64bcd89d2 0x334e30b8cd28fdb)) (q (w 0x2e2266bc61119ad 0xc744c14b898942 0x1c7e276871e9307 0x2a1a3f9c3190fe5) (w 0x13ac4b64a878c2e 0x25160cb894492db 0x26122a4c5210a91 0x184c39d498589e6)))))) (q (q (q (q (q (w 0x13ce2798a968e77 0x3da54bc4f115a5 0x2fba079c0f3000e 0x12845d540f789d6) (w 0x2fbe2738ca295a7 0x2bc2651c4e719a5 0x139c5434cd389c6 0x2a1e2768af289cf)) (q (w 0xe2a579c3191699 0x13c4571438b89d6 0x2b8e170874489d7 0xc941ef80650781) (w 0x12ec1cb44e589ca 0xa4575405180a2 0x14003813295d7 0x33e610a8a34969b))) (q (q (w 0x272267dc50f0a5d 0xc942984cfd871a 0x34061d1839499ff 0x25b21a4c34908f1) (w 0x25b61e6832106e6 0x340e29d8b2b0acd 0x33be2bc8cef0aed 0x2122682cb230a99)) (q (w 0x1c62683c76707c2 0x3426004800d001e 0x187a658ccb10a7d 0x12fa685c0050722) (w 0x2162686c51d0b96 0x343e43e886717d6 0xda688c3790ae1 0x106c2df436f86de)))) (q (q (q (w 0x345624587769a27 0x3c268bc5ed1721 0x3c0d24d198062 0x67a68dc009001a) (w 0x196c3474d1d801e 0x347e1b984b28d1f 0x2a02690c4330b99 0x32c3144a818866)) (q (w 0x2ace1c98ab29a47 0x11dc23d835f141d 0x349e2f4840c9a4b 0x34a61b383650c01) (w 0x12fa695c2410ead 0x1af41e14d2d86e6 0x13140454d2f8e9e 0xf3c0a984789a63))) (q (q (w 0x24fc199849d1272 0x1e1c51c84ef0eee 0x22c49b808b1a62 0x54c2628a3282a7) (w 0x3a463041538116 0x3c3bd4a3388b6 0x1cba51cc009001a 0x34ce007800d0012)) (q (w 0x34d600780090341 0x3c00680090fc1 0x34de08287a68fc3 0x240269cc14b11f2) (w 0x2d6a628c1f518a2 0x177c2fd4d3b8aa2 0x34fe287886a9a7b 0x3506424837910cd))))) (q (q (q (q (w 0x1e1269bc1171a6d 0x20526a1c0dd019a 0x23326a2c80503ea 0x244994d478c26) (w 0x233a6a4c00d001e 0x45c3cb4d4b8c26 0x13bc3e04d4d821a 0x33c4104d4f89da)) (q (w 0x202a6a8c77f0f7a 0x23c447c480b9a86 0x2435a48f18462 0x329a6a9c00d001e) (w 0x7044ca4ca7801e 0x20a43de80cd00c2 0x23c26aac77f0ebe 0x31bc3074d5780c2))) (q (q (w 0x206c0e0889098df 0x356e1fd85b69ab3 0x227a6aec4331895 0x227a6afc36106d6) (w 0x1ffa6b0c35d06ca 0x1cc1e147ff89ea 0xf44884d63864a 0x2cb26b2c233045e)) (q (w 0x228c2d14b2d820a 0x32de0fe8cb69acf 0x1e226b4c23f060d 0xfec2d94d6b82d6) (w 0x35b612f82968b67 0x14940e982870351 0x35c62f5897e9adf 0x222a6b9c0731091)))) (q (q (q (w 0x8cc48088150382 0x186430a889a9aeb 0x1e340b587ca9aef 0x35ee05684769af3) (w 0x12ca6bec3250781 0x22c56d4d7f925a 0x1840a54d818c36 0x7d46ab4d83822e)) (q (w 0x361603087c29aaf 0x8bc119803d03f5 0x8c400b81c49b0f 0x202c3e14d89845e) (w 0x36360b587849b17 0x3622135c05f04d5 0x1a5a331c6250cc6 0x17c1e746318c62))) (q (q (w 0x363e03e89a69b13 0x15b25dbc05f176d 0x77c5ad4d9193d6 0x30361c78c0c9b27) (w 0xf326cac38d1509 0x18726cbc079071e 0x15442fd4d998226 0x3016602860e9b37)) (q (w 0x16346cec3870af5 0x174c3fd843c9b3f 0x368e06c861c9b43 0x2bd26d2c5551985) (w 0x29926d3c597161a 0x2c344f44da98dae 0x111e22385dc9b57 0x24a22eec5d51691))))))) (q (q (q (q (q (q (w 0x18925a4c08b098a 0x1cc33642e585ca 0x36be0f9861c9b5b 0x14bc29983530a9d) (w 0x36ce2ab86009b63 0x36d62da89a11531 0x36626dbcabb0a16 0x36e63128d99821e)) (q (w 0x27d26d1c0d31b45 0x286c28549f583ea 0x135426c8a2b1b77 0x142c26c8a1a9b7b) (w 0x37062ca831e9b7f 0x111e2e084470b89 0x18ac32e87350a22 0x145c1684dc38c4a))) (q (q (w 0x1e1457d8ce89b8b 0x143428b847d10be 0x13442ab87dd0bf2 0x33242c084dd15ea) (w 0x216430d808b0bbe 0x29644fb4afb90ba 0x14442ec85c09b8f 0x189a378c6f10352)) (q (w 0x8ba6e4c06d00ce 0x2d413a4dcb83da 0x168c1ab854c84eb 0x153610782150b4a) (w 0x10246e6c58b0b69 0x8fc11e88610ec6 0x136c3d24dcf846e 0x114c6da4dd185c2)))) (q (q (q (w 0x374e1fb85b69b6b 0x1f0a6eac3791afd 0x145c6584c7798ee 0x274c02789c89963) (w 0xe345ce8dd78afe 0xc5c36984969bb3 0x85c111857a862f 0x16dc2cc8b64892f)) (q (w 0x100466f45998b6a 0xb122ccc5990da7 0x9243f24b6583ea 0x19b403287630496) (w 0x2945da4cdf846e 0x2525dac2c9058a 0x8dc3a24ddb80b6 0x270e4e188649bbb))) (q (q (w 0x9c44d089e90879 0x173c4ad85cd1846 0xacc2c34ddf8bbe 0x34f41b58b949bc3) (w 0xdac57a4b9592b6 0x21626f1c95b1a7a 0x2bd417a4d819b02 0x379e28b8b149bcb)) (q (w 0x1b541648aa90965 0xb8418386930d0a 0x2bd442b8a370f4a 0x101c4fb4a3793d2) (w 0x2be657c85889bd3 0x15c46f5c39d0b11 0x7a26f6c9ef19d2 0x14f452c8347006a))))) (q (q (q (q (w 0x15540e385b71ab6 0xd1e11f8744806b 0x256a6f7c3730795 0x332416d892108fa) (w 0x85c6d34df18b16 0x14c17082010f4a 0x146c4ee85770e8a 0x162c30d88211be2)) (q (w 0x10045e48ba29b4f 0x8f46e68b0d0ec6 0x10062c58da7046e 0x8bc1ce81bd15f1) (w 0x27bc4a08ce90ae2 0x218c28787490e9a 0xb8416e87a51bc6 0x1f8c42d874505be))) (q (q (w 0x369e41081f50b3a 0x16226efcddf18d1 0x15c4315839d0e2e 0x27d44f7825b19d2) (w 0x377c431850f0e92 0x7d42ce87e310b6 0x8e411d82371042 0x37b43a44ddf9b4e)) (q (w 0x378c38b88630a1e 0xb8416e87a50c56 0x369c11d82391bbe 0x100442f851903ea) (w 0x20843f1885b10ba 0x15ea200c59d0c36 0x337c0f5860111b6 0x236e4e6884505b6)))) (q (q (q (w 0x17a446d8d291719 0x162c4898cc31802 0x10042a88b730c36 0x165c01a87e491b7) (w 0x8dc11e8cd90ec6 0x31a42a88b730e8a 0x165c5858af4806b 0x147454f85390fca)) (q (w 0xb6c17087a515f6 0x15445b988db006a 0x22c41084010a4e 0x100663488590c36) (w 0x360246dc2fb0f85 0x270c2008861047e 0x360630d874499bf 0x1504300847d14a1))) (q (q (w 0x1c6c67785810b46 0x1e946f1851b0c6a 0x22c4108d8105c2 0x18026d3c8590c36) (w 0x8c43b1805f11aa 0x25041e983e708fa 0x29440f582170436 0x28dc2bc874d119a)) (q (w 0x369c2c98cc90a36 0x216430d808b1042 0x86e2008861047e 0x1f9427e847d1539) (w 0x129a46ac60b0bd6 0x1f942f481c718fe 0x15045b985fb0c02 0x211446a85810b46)))))) (q (q (q (q (q (w 0x18c4317891f07ba 0x216404586950d2e 0x129c1af853c8c63 0x18043f285e9038e) (w 0x2bd20e3cb730bf6 0x1e940e386958aae 0x2084318830705c2 0x71e42c861b18d2)) (q (w 0x8fc490847d0c01 0x347c2bd46318aae 0x1b5411781eb057e 0x1bb437181b912a2) (w 0x11f41af84fd0a7a 0x1e9426888570c02 0x28dc2ab863105c2 0x337c10d81c70b26))) (q (q (w 0x216430d808b1042 0x270c2008861047e 0x8fc30d8ada838f 0x99439a84468437) (w 0xfc4a2862b0c63 0x15c4480822f03a6 0x1d344f787271282 0x20d4431850f0e92)) (q (w 0x1f8e0fa87e310b6 0x177c3fb84d10fb9 0xb8416e87a50fc6 0x217428c874505be) (w 0x217c430823f0bde 0x1f9611f8d808fc7 0x129a2cdc5eb0b35 0x17ec30085e906be)))) (q (q (q (w 0x2bec28e86950a72 0x149c3f282e10f4a 0x21840e3821b0fc6 0x22c41089c30802) (w 0x2bd20e3c8590c36 0x27bc2b8421b9bd2 0x71a200c50f0e92 0x36620e3c859135a)) (q (w 0x8d40a5899f0036 0x25043a7865300e6 0x1c0c6d847a58e9a 0x1f9617d89288fc7) (w 0x36fa46ac07311f1 0x307a4d6c3f9031e 0x9c45c24a379b92 0xf341b98aae95b7))) (q (q (w 0x184422876307f2 0x1f0c47c805f00e6 0x192c634882105f6 0x13140e388570daa) (w 0x37441834afb838e 0x31fe5fb8972970b 0x373c5c2861910c2 0x21725c2c1c71042)) (q (w 0x8fc4308ddf006a 0x374401ac85f060e 0x2e1441081c70a3a 0x337e4e18afb0d26) (w 0x8fc28c8d9b10c1 0x177c6e88307006a 0x2e140e3882119be 0xd64e18afb0d26))))) (q (q (q (q (w 0xf3c42e8541173d 0x262c4228ac10b5e 0x194c47c805f00e6 0xb24344868b0df6) (w 0x1a260fa8145022e 0x21762ca8a1b12e5 0x24fc28c840313ed 0x1a2446d498b9912)) (q (w 0x218c42b885f1042 0x2184634885d1316 0x37440e38b850c32 0x1a4c0e38821006a) (w 0x71c26289c315f6 0xd43f28c68806b 0x15ba01ac1c7098a 0x363463b41c7976e))) (q (q (w 0x36fa01ac0350d13 0x8c242bc4d5145e 0xa9c3ce485d80ca 0x236e2aa8d5a90bf) (w 0x262e610855d102d 0x248237ac6f50c1d 0x1a3c17449c388fa 0x1a3e192868c85d3)) (q (w 0x180257dc2a10c49 0x2e7e18f8b858ac2 0x896112821f19b1 0x32e43b083dd0edd) (w 0x1af422f83c0976f 0x31de3a788cf133e 0x129a644c06d1831 0x17f42fd845306d6)))) (q (q (q (w 0x157412585b69973 0x33cc3dd4cdf87f6 0x27140a0877c99e7 0x116c4058a548283) (w 0x7f60fe8ca094ab 0x33c650c0730299 0x34d60068d349a3f 0x36726c0c5df0fb9)) (q (w 0x11742584d8d8b22 0x1c742d34d9d8dba 0x253e0e0894e8e3b 0x11141cd806d1849) (w 0x12c42598c350842 0x29444b5835511ca 0x41c3a488cd0c1e 0x924125879a984b))) (q (q (w 0x1d3c6ce86549b4f 0xc9414e4d9d94a2 0x1943364dcf8382 0xa9c3ae4dd1847a) (w 0xc1c11e8ddf8ee6 0x2a4611f8a909bdb 0x1ba654886e91945 0x37c63d8810710dd)) (q (w 0x30d26f9c61d0e21 0xb9c3154da99b52 0x216630d885885cf 0x18726fac8e51869) (w 0xee425984af014e 0x36726fbc07100d6 0x9545314d9d822e 0x211c08687a29bf3)))))))) (q (q (q (q (q (q (q (w 0x37f63298bcc9bf7 0x37f40a582bf0de9 0x149429085f48deb 0x37f60ef85b08beb) (w 0x1f4a6ffc2bf0461 0x194c61a4e018ce6 0x376e1248dda9c07 0x12ca197c351065d)) (q (w 0x1d24466896b0736 0x1400381349c0b 0x377616d8ddc826b 0x20126edc3fb1bb5) (w 0x8f46ab4e07822e 0x382e4e388969c13 0x1bd60b9861b0de9 0x382706c5550b6d))) (q (q (w 0xbcc66440e18c7e 0xafc3d2463f8b26 0x1bd43298c170296 0x1cc0b9861b179a) (w 0x92c46d46f585ba 0xd1e30c83468f4b 0x298a1f4c6c107d1 0x188431c46c184c2)) (q (w 0x328c40b463980ea 0x5fc0c3875491b7 0x384628685329c1f 0x2b462598ad10961) (w 0x14ca67fc1c119fd 0x217c3da4e13864a 0x2024153885490bf 0x2400786ee9c2b)))) (q (q (q (w 0xbc465446ef801a 0xf644674e1785e6 0x3c3754e198906 0x1e8a70dc00d0012) (w 0x106c2e24e1d82fe 0x5fc5714e1f84c2 0x20dc51a4e218c36 0x189a51ac8690fce)) (q (w 0x2932711c1190236 0x2e7a712c3d507b2 0x7d45554b9f9742 0x4541be84b49557) (w 0x38a610b8d349c4f 0x70467d4e2b83ca 0x59c6fa86de9c5b 0x360c3b64df594ca))) (q (q (w 0x30d2717c82b0f9a 0x5c43aa4e318cfa 0x34ac3e74e3382ce 0x20b40fa88929a57) (w 0x38cc61f87569c6b 0x207c03987bc987f 0x316e62d882c9c67 0x23b271bc16714d1)) (q (w 0x1ea2476c1eb0b02 0x38bc436416382c6 0x38e60c287909c5f 0x2942670c17319c1) (w 0x33c3ca4e3b890e 0x5b40b387749c7b 0xc944464ceb99d6 0x1e0c24a88549c7f))))) (q (q (q (q (w 0x1dfc24a88309c83 0x1e0c64e8a4a9c87 0x39041ee88b69c8b 0x390627b84fd09fe) (w 0x391e3c881790f61 0x30e0a184590185 0x258a22cc38d1739 0x308c3ee4e498f36)) (q (w 0x308c2b084a69c97 0x33ba2b0cd3d12b6 0x252445c4e4d8b16 0x274c6854e4f97d6) (w 0x394e1ee88ce9ca3 0x32ee7218e371975 0x1d7a71bcbdb08f1 0x5240308765022e))) (q (q (w 0x3b40d24e55829a 0xcfc71b4e5781ca 0x2c14606893a9c6f 0x2f6c46b85db157e) (w 0x235e681833f172e 0x303637183df1981 0xcfc55f845115f9 0x340e19f84789983)) (q (w 0x347600680091a39 0x1cc7198117108d 0x173272cc14d0292 0x396e2ef895b1586) (w 0x2c7e23b8b1f08f5 0x1e0a72ec33f11b9 0x41c4114e5f87ba 0x49438c4e618f3e)))) (q (q (q (w 0x27662a189d89cc7 0x1c72019c0330399 0x27d444b471d8a86 0x372433d4e659062) (w 0x29a445c87a69ccf 0x237e46f82309cd3 0x39ae3c8848710c1 0x39b63bf84871041)) (q (w 0xda737c12b1ab9 0xda6047809506d2 0xdba028c3a500a1 0x65c6b7436f83ce) (w 0x29561478a549adf 0x35f2177c2ef1c2d 0x13b46624d7d89e2 0x275e30c89d6998b))) (q (q (w 0x358a70bc4ef1c4d 0x184466a4d6389e2 0x276630889d899ab 0x345a682c5211a09) (w 0x13c468f4d17836a 0x2be62918af89a3f 0x1532274c4e9166d 0x66c4a641a7834e)) (q (w 0x253627a8c988a9b 0x38c2278c4f11b9d 0x13b46974b3789c6 0x34be2768df69933) (w 0x333a271c4e31849 0x13bc6c14c2589da 0x2a4630c8a90999f 0x1ba22ccc2490b31)))))) (q (q (q (q (q (w 0x59c59b46e98c32 0x13b62768ad0966f 0x1832271c16709c5 0x34d2306caeb005a) (w 0x122c3a9421d843a 0x9043b6448b8ee6 0x1d52568c1f51c6a 0x29ac3bb416982d2)) (q (w 0x1f3c0b087b094d7 0x29ac0b081689b07 0x1eb4086886a82c3 0x2084242882482d3) (w 0x2f2e0018bca9043 0x30fc3b381630f8d 0x30fe05780f082c7 0x30226c1cd830f21))) (q (q (w 0x1a1436a82c71592 0x38dc0f088d69593 0xb1a46bcb9718c6 0x285c4d74dcf820a) (w 0xc7a4d7c3ff19a2 0x11f45724b25964a 0x1d7c0308c3495cb 0x71261ac8230f3e)) (q (w 0x195c33b86650002 0x148c67440018336 0x9fc0e880010a3e 0x2aac1648235041e) (w 0x27bc4a081f51202 0x45c32686510d0e 0x1e5c0ba875683a3 0x33520b0c16114d6)))) (q (q (q (w 0x39143e0420f970e 0x2184242887a8caf 0x20844184a6b9136 0x353469b87c49043) (w 0x30d661a87bc970f 0x37de03981d111a9 0x2c82713c0cf0f21 0x2c8621b8bbd04e2)) (q (w 0x1dfa718c23f045d 0xbec6704e37830a 0x254e19989529c8b 0x1b9625f84110dc9) (w 0x2eea5e7cbcf0b4d 0x148c67c4e7180f2 0x229445382b3055e 0x241c37c8cd707c6))) (q (q (w 0x18d43a583470e36 0x12342488543047e 0x123672288eb14a2 0x11f424284770069) (w 0x13dc45b8a508923 0xbec3e748eb891a 0x123624688eb02e6 0x23ae0638cbb0eed)) (q (w 0x1ddc72188b91979 0x19543bb4cbb818e 0x10a42e84cf9818e 0x39d60b987c09ce7) (w 0x39de0bf81850ee9 0x359273cc1730d5d 0x1e5406482b1128a 0x1f4c45d88f900da))))) (q (q (q (q (w 0x8fc44488431002 0xb7416f80391136 0x194c17d88731062 0xd1c30789510e9e) (w 0x38843da84d11136 0x2244418889b047e 0x359a73dc48d05ee 0x6a41178547138e)) (q (w 0x19c6e489450e2a 0x1f4c08b88f91c0a 0x2224421880105f6 0x194c31a871b0136) (w 0xb7c30789510e9e 0x8fc418834705ba 0x271c2688872938f 0x20c411f8e210f6a))) (q (q (w 0x226c17b8e7b0e32 0x1ed24e3c48d1122 0x38ec3ca4d6789a2 0x294457284b09cf7) (w 0x31c572c74f0dba 0xb741344e7d8caa 0x39ee73d88649cff 0x271c0b982fb0fa5)) (q (w 0x11341a449c7891a 0x17121a4c4410636 0x2eb2740c19b033a 0xad43c34bad80a6) (w 0x3a1608b87769d07 0x281265dc0eb1975 0xad43bf43498692 0x3a263f7831e9d0f)))) (q (q (q (w 0x32ec17d8e8515c9 0x29442428495006a 0xbdc3a786531d0e 0x277410c8d1695cb) (w 0x3a2e28d8e859c9a 0x3a360d281a113b9 0xf2418c83a70ac9 0xfb474443a791fa)) (q (w 0x32f45284e8f863a 0x3932572cae51d23 0x36aa749c9dd0432 0x26640e64dab8c12) (w 0x124426888ea839b 0x2b6414f4e95892a 0x27e42db45f18be2 0xc1c2f8898693f3))) (q (q (w 0xf4c0e689f9046e 0x104426888cd11d6 0x125401a82fb1d2a 0x194c4d48a51090a) (w 0x18d43a7874b0d26 0x73657282f7138e 0x10cc23b80eb1d29 0x194c23e8485006a)) (q (w 0x73417b874f14a2 0x27341e441cd95ca 0x124465d80348be3 0x174a248c485092a) (w 0x1d4a475c0b10166 0x1f024fcc187030a 0x73256cc7cd184a 0xfec73841cd9c8a))))))) (q (q (q (q (q (q (w 0x32ee1fd83ce95cb 0x8f41188e851c15 0x382c1b989f29c8b 0x3a141fd83cd112e) (w 0x235402f877310aa 0xbdc41888fb199e 0x1d3c3a4865313de 0x1f4c0b989c710e6)) (q (w 0x227428d889105f6 0xfec6cb49f3839a 0x39160308e449b2f 0xa1c12d84150b85) (w 0x13cc340839b0d4a 0x33c6b18c771c32 0x1af444488431002 0x3284039874b1352))) (q (q (w 0x2512143c74f0ca6 0x382c732823504b6 0x183c4a888891086 0x43c11c8e851062) (w 0x1cc37a814b0e8a 0x39143b98d9710aa 0x194c4a882f71062 0x20044e3874f0c1e)) (q (w 0x1f4c0b988891086 0x224438c803905f6 0x27cc0e6889d0a36 0x12d412a88d2882b) (w 0x146444b83731556 0x21541fd8ae5079a 0x333c46a805f0ee6 0xbdc418811711f6)))) (q (q (q (w 0x183c32986dd0c66 0x1f4c0b989c70e9e 0x1c64439841505f6 0x37fc3a245c3839a) (w 0x1dcc02f823d0296 0x194c1c78d971392 0x1a0630789510e9e 0xc941c98e110afd)) (q (w 0x21940f58e0b044e 0x75c11c8d5d176a 0x1bd46508745018e 0x1be4319868110aa) (w 0x1d3c3a5860f0ca6 0x5cc44488431002 0x170c17b88310b76 0x22444e3828f082a))) (q (q (w 0x73438c82fb0fa6 0xf347478396882b 0x21547428a9507f6 0x23ec46a877300be) (w 0x254417b88311c8a 0x21cc3a7860f0ca6 0xbec3e98173138e 0x73428d84150016)) (q (w 0x16ce11b85b28b87 0xf2402f8c8d0462 0x33a41b985810c3e 0x225c705850f0802) (w 0xfec418889d1122 0x187c0728c4c8c3f 0x254428d800b08b2 0x187e3a489ef0c1e))))) (q (q (q (q (w 0x8e414388c50069 0x1d14063811303ae 0x1cc37a894d0296 0x39143b9861f10aa) (w 0x194c4a882f71062 0x271c147874f0c1e 0x5cc44488431002 0x224420a82fb0fa6)) (q (w 0x170c0e6889d0a36 0x2c840b98e7a850f 0x1f4c20a828709ee 0x3572143c1cd05f6) (w 0xe1450d441581ca 0x187e17d8b488b87 0x1a061c6863b1485 0x353c3e284f5108d))) (q (q (w 0x146a37ac2fb09eb 0xe344e88b9d0686 0x5ac3c148c5800a 0x23ee0fa889491a7) (w 0x16d42bd84970401 0x281c4c1831e93e7 0x13d41a08be30116 0x187e30f80ed1a62)) (q (w 0x1c5f184411431 0x1836003860c95cb 0x24fa30fc2fb0c3d 0x172c14f4b218632) (w 0x13bc3f445cb98c6 0x28ac1e444ef8d5e 0x31362f28e7297c7 0xf2463bc04d079d)))) (q (q (q (w 0x3134515893f0666 0x13bc27a808b0536 0x1f94075861f01ca 0x11c45f1429b9a62) (w 0x11c463b808b0852 0x306c0c8461f9456 0x22c214861e97c7 0x22c5038c7c8c3f)) (q (w 0xa6e69887e50536 0x280a3f2ca07127d 0xfae1f58a2b0852 0xa6e698829b0de9) (w 0x24fc37ac49d1755 0x2d2469884f51407 0xa6e17d808b0536 0x13be239861f09dd))) (q (q (w 0x318a30fc3911d19 0xcfc5eb8503034a 0x2f5e0ff853c9693 0x10a455f4ccf86ce) (w 0x295652a8d8a9a9f 0xdc44cc80250395 0x200a012c5530a7a 0x22a1b8c93b074a)) (q (w 0x34c427a89291406 0x362e199893e9407 0x2fc450388d909dd 0x22c63e849d0666) (w 0x34c427a89291406 0x34c427a808b126e 0x13d60bd875289df 0x24a63aa81810ee9)))))) (q (q (q (q (q (w 0x1d52501c29b0281 0x2f1a63ec1770302 0x13d43ba4bc781c6 0x13bc583850a89eb) (w 0x141cb4b078116 0x31ec14d8c689c23 0x37ee6fd82c89c33 0x391617081f51ba2)) (q (w 0x227a732c15518cd 0x141c2fe444b8896 0x39ce50185df0116 0x54c14d82a51461) (w 0x28c604584c502a7 0x288273dc55116d9 0x28c45698b070ea2 0x141c7398a0309de))) (q (q (w 0x31ec14d8c690116 0x386214dc08b098a 0x22c14d850b093e 0x130c28544ef9406) (w 0x13bc501808b0536 0xa6c49b808a8537 0x115c549408b82a6 0xa6e1ae847282a7)) (q (w 0x2742045cd310115 0x31f427a44c38686 0x1dfc0bb879e89df 0x141e0fa878e89eb) (w 0x11e2501ca671849 0x1f32510c02d0052 0x28c63e287c1150e 0x2c1e04581170961)))) (q (q (q (w 0x31c20888b90dae 0x31f673a884898f7 0x19da698c17310f1 0x5cc3e24e198142) (w 0x34c669887cc9ce7 0x1dd273ac16d0f21 0x6143c74e9582d6 0x3a660458a509d2f)) (q (w 0x1e0a74dca671811 0x1b5c5574e9d856a 0x7d46e84e9f91f2 0x2b142574dd18eca) (w 0xde40fa8b650ae2 0x22c38286d50d0a 0x1c1674b88788dab 0xf7c0328c0d09fd))) (q (q (w 0x178c5534ac58116 0x1e240c08766981b 0x1b5c61249f993f2 0x8dc0fa8dac9d2f) (w 0x70433882349b5b 0x39cc43346718116 0x15742c78cac9d43 0x35aa656c5b70b6a)) (q (w 0x19f40314ea382e6 0x25f233ec08b07be 0x24b4583497d8756 0x280c43c4ea5822e) (w 0x22c73e4a039092 0x22c5014e7d822e 0x3a9e1d587ee9407 0x3aa61d2849712f9))))) (q (q (q (q (w 0x5bc755c16b0ea5 0x3abe71c887a9d5b 0x142a518cb071461 0x299c5834eb1880a) (w 0x3a560b28e949d67 0x21ba75acce114a1 0x1f1a75bc84707ba 0x215275cc86711aa)) (q (w 0xce449f4e9d9d3a 0x3aee285815508f2 0x22c5438c090f5d 0x11dc075866e9d7b) (w 0x25ac75e4bc7978e 0x1d9275ec08b0e92 0x1a1c3d3886d1c8a 0x1044722c7491d7a))) (q (q (w 0x63475d8519178e 0xae474e850b02be 0x134c517808b09b6 0x10440458e449d77) (w 0x150c4eb4b25964a 0x21cc435886f0eca 0x22c31a8ebd0e36 0x2c9428c8bc70822)) (q (w 0xae40af818d1d3a 0x1e9c4f0876493af 0x22c3078ebd0d32 0x11cc2088e9d13fa) (w 0x275c2858cd106ba 0x24fc26984d71d76 0x7fc01249d789b6 0x962a983390a7a)))) (q (q (q (w 0x1f3423b80c71cd1 0x353475e8c250822 0x1d3c329874912d6 0x3a0c4394b258116) (w 0x391674e8b25178f 0x39140af8eb102c1 0x275e26d893f13ae 0x3752722c61510a9)) (q (w 0x225c705810d05c2 0x22c15c86150f6a 0x39a630a88729bab 0x31ee6338c7b11dd) (w 0x275c7228dd51cd1 0x22c31a49d789b6 0x375617d81408c6b 0x3a0e0458e9110cd))) (q (q (w 0x3a0a541ca830f05 0x39024efc86713be 0x29943e34e838116 0x33ac4b588790f52) (w 0x25fc0458b250e92 0x37e46264b259d3a 0x1d946d68c1d09c2 0x5fc1708d370cfa)) (q (w 0x1e9c433886d0f8a 0x22c4bf8b25108e 0x1f1a33ecdd513ae 0x307667587a902ca) (w 0x211c4338b5510dd 0x25fc33e8c1d164a 0x19f60458dd513ae 0x21e46a08aaf0f8d)))))))))) (q (q (q (q (q (q (w 0x960128af4964b 0x2d5633780ad0ba5 0x124445d4ceb88ee 0x104423b8ceb018e) (w 0xf4c01285191462 0x194c59288cd14a2 0xae43a4874f12d6 0x19f46ea89d712fe)) (q (w 0x338459240258116 0x945338dd513ae 0x9604589d712fe 0x219c739808b1d21) (w 0x37544eb897f004a 0x247c7208b24804b 0x22c3a4874f12d6 0x19f66b587c68923))) (q (q (w 0x25fc2488a3199c2 0x12460128dd513ae 0x21bc73983dd1a8d 0x1244423887310ce) (w 0x22c4eb8dd5004a 0xc7c17d8c4e804b 0x145c5a883b11622 0x39945c044919662)) (q (w 0xa9c56549d79696 0x1f4c15a8cf894cf 0x104423b80c714f2 0x35343a4896b0962) (w 0x31ea565cdd50116 0x134c5c0893f0aa6 0x2b2c4bf8d7712de 0x2c32565c0251baa)))) (q (q (q (w 0x26e443f4b258b16 0x2b2e56589b989b6 0x145c1d88b1109c1 0xa145334c4f9662) (w 0x19140508209027e 0x19545318c050e8a 0xa1604582e10e92 0x181452d84111d65)) (q (w 0x21ba533c08b1662 0x134c49f89d7068e 0x22c26d87a705c2 0x1f1469b828493af) (w 0x39a426d87a713ae 0x2b2c434887310ce 0x1ec2142c0250b76 0x3a746048ca31d12))) (q (q (w 0x1d243a7896b123e 0x104422784e10756 0x22c27b897f151a 0x2b2e18c8bb093af) (w 0x313c56589d7178d 0x275e14284f7004a 0x2cd45928ddd167d 0x247c720808b0b16)) (q (w 0x137c27b897f0e9e 0xa140128af50116 0xabc312428593ae 0x2cfe0768b5693af) (w 0x2a34753844f09c1 0x2d2c5654b57927e 0x2d2e2c58b3116ae 0x24fc1b3835d1185))))) (q (q (q (q (w 0x1ea25abcc4f0a16 0x104449f808b1d36 0x30244944bb1951a 0xc6c668874f0dba) (w 0x142c1ae84730822 0x2ec4565808b02be 0xa140af802516ae 0x124453387c69253)) (q (w 0x1f1c07589568923 0x2c2c2088479160e 0x2622533c58b166a 0x253c0e0871d0776) (w 0x1be417d880f047e 0x21ec33e808b0e96 0x21dc3a786dd14ce 0x212443f8af50922))) (q (q (w 0xa14012892909b6 0x136c5a544918116 0x1d9233ec97f1aee 0x142c3d38cd102f6) (w 0x124443384d309b6 0x94142815f0cfa 0x124602b8a5e804b 0xa140128dd519c1)) (q (w 0xbc4c7402592b6 0x145c19c8b2b08f2 0x19f624e893e850b 0x19f42298acb0951) (w 0x24a64dc84a9804a 0x34924dcccdd0f05 0x15c4208850d16aa 0x7d44dc8379150e)))) (q (q (q (w 0x11f452882b90e0a 0xbec045874913de 0x137c23e8eb512fe 0x24a404584db12fe) (w 0x2f244ef84a9004a 0x12a426d84df12fe 0x139c72344a9804a 0x26e60458a511c3a)) (q (w 0x1ebc449823f19a5 0x38e42738a8293bf 0x94045847d14a2 0x12a649484a91aee) (w 0x350408681f51afd 0x22c24f88790f52 0xbd410f8db489cf 0x2b0428c89630516))) (q (q (w 0xeac2ef89bd0572 0x127c22984e10762 0x37ea494c0250952 0x1bb437186330daa) (w 0xf7471c46d583ea 0x13f427d8e1d14a3 0x277a533c08b0c36 0x11f44948a670daa)) (q (w 0x114c4de82db09ce 0x94254849f0bbe 0x1b560868ac889cf 0x8dc27083ab1b69) (w 0x11f43d381791242 0x114c4de82db10ce 0x12a43c3849f0bbe 0x21ba494c08b004a)))))) (q (q (q (w 0x11f44908929047e 0x114c4de892985b6 0x1e1c3d381790bbe 0x12a424f84e710ce) (w 0x128457a808b004a 0x1a2a273c0250952 0xa2c16485d1128e 0x15ec4d28d4903d6)) (q (w 0xb6c2ef89130aba 0xd6a345c08b021a 0x1a941ed83230a8a 0x293c1838bb301fa) (w 0x2e405d868b10f6 0x2b243498643027e 0x1ea443b810d02ee 0x20e43f588490f12))) (q (q (w 0x177c24f847d10ea 0x248205cc08b05b6 0x1dc027815d02be 0x3a944da824d0402) (w 0xa2c2e884111586 0x269411b8d1b03d6 0x37342ae85770af6 0x177c23e82b91226)) (w 0x27c08b05b6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(16,8597119583838905966732),(18,8966099523303294746683),(25,126457193234599),(26,14362820694),(34,1058472916629209118),(39,22747329099575216839822939903032510028612312457275),(40,15705137307),(49,10551893412126692425745),(69,95),(76,136905573957836),(78,1085482420772519966),(92,12505476419173623937678274546069497801578154988610296557961275),(94,3166841945927421368051857362866618201696083994),(97,56826155070416369027793036),(112,118477903405421912725274630),(115,1121528813870399654),(121,117659959279767),(122,117659959222411),(123,12618090910408166268998),(127,8523413693780991590534),(147,8966104026352293486731),(154,981871590655615111),(155,981886983952629915),(156,1013426478418354376),(160,2031798),(168,123155973406774),(169,136904298914005),(176,86871888756769),(177,1008893188419747873),(180,8486484144393913065499),(190,136905036882101),(193,106389641527148872540037137),(202,80273610948643),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,911232676960712175905661231149),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(219,194621209362531),(226,10847144912192706764806),(227,109415461452963107158966287),(229,100066833784966),(230,614087779472288341232139903070),(232,5821333838919515698717910599196686),(234,7302553858654636807934968194465862),(238,12212194965348715659298),(253,10994736881380184383498),(254,1085496717980688557),(255,972895730301067431),(256,102266125508746),(257,128655344107691),(258,128654404575370),(263,111230178262397112317435952),(264,819708462119526429),(269,1085497268071800977),(270,130304208887976),(274,1121528813870096557),(291,13577380161132188794897),(296,16107577488),(297,1040449725315334286),(307,11289668611578937106450),(308,11289920813158069854226),(309,1058466322915647503),(314,950361788171845811),(315,1089971177462849682),(316,1089973376486105234),(322,73450914551753641461096630),(323,614087779472378416523691958366),(333,972895731106586825),(334,38689869460746878073749542),(360,1121529913650462902),(370,960671695881713977011655163933),(371,123616354679154344234074141),(372,247606446115881701997610811420),(375,103915124400186),(395,2434136767347830231678982132613144),(406,12027664488512367419398),(407,12027736552154121953286),(408,12027736550504451858438),(414,9187577560622870315189),(419,62128715694112),(420,599232500292500697545736077446),(421,1035947225669755014),(436,53198934889708114599313542),(439,15637487750),(440,8634116677871190278351),(445,2028466291749516073564784185065478),(447,12175256455500821782538),(448,12175328513094859710474),(449,12175328519691929477130),(453,4243161012353010024470),(464,1094503917571096746),(467,614091105900292572028834799814),(468,62871706699349633019265160),(470,38687840102695747849551898),(500,119687788644910898784829456),(501,8966131047950527881366),(512,38689869460746878073782314),(518,16712106197),(522,8966104026351018393747),(529,916177787583101432530488442964),(530,12470512453668838203410),(543,133055269986450),(547,112443752355270242096021554),(549,73450766923757856256327884),(556,8670987648569691291786),(581,1116971878398484496),(582,614090803521051997115515674718),(584,62871485144764315260272779),(587,129206173704365),(596,9150679555130586153019),(606,968387732626915470),(608,15101288648),(609,8671010166567827783815),(625,2596433185703174020308356240236573),(626,12322888965331752706065),(627,8966171581996844302395),(628,38689205256323997699883030),(629,284758853980834210783664201807),(630,7017998479299016757760075512365062),(631,10470162465),(632,38689869460746877604061239),(633,8296213655892576140887563882840074),(634,102265050841121),(641,972895730300936330),(643,128646820225048),(648,194620672491619),(649,194621209395299),(650,10551929453568162258970),(652,15705358563),(653,16242229475),(654,16242262243),(667,124807925784691),(676,2454431560583041301546289728946210),(678,2028404386284037923462673126735878),(679,13282196226605859799080),(688,9187573047676655812777),(690,9150670557827942711496),(698,8892398125847945208020),(702,129207784546474),(707,269902968788123804504984715298),(708,1639371844329504812),(716,1121528812594897041),(717,9187559541273404022956),(729,8892393620597304860721),(732,8892393620597372199057),(737,9187491979034602627275),(740,134705611301043),(741,601708682491827883464031781014),(749,1117024664621293736),(750,1666466566462398514),(758,136355885498548),(760,1085484072322023622),(761,111225898316026437010325552),(762,1693423836756484184),(774,8929206034601757237383),(775,28992077918),(782,14351864145614343323654),(783,8892389103253513715846),(784,14499438098204019736582),(785,14647012050793696149510),(786,14315123789751604543522),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(790,3449143),(791,3481969),(792,1010270902122921203043815292947),(793,3547451),(794,3383424),(795,3186959),(796,1582191367446992315706533235212294),(797,986403230916870298),(798,1094498968695120058),(799,1121529913650028701),(802,3416349),(803,3514653),(804,3547421),(805,3383583),(809,3514655),(810,4722789838828884672534),(811,708163969013848120573620240416),(812,14647165183078376472610),(813,14794739135668052885538),(814,3187043),(815,3187015),(816,968387729405624455),(817,50180425894264476946820392258879422498),(819,11031603344631304355874),(822,4722636725238385344526),(823,8966135548799832473746),(824,576517380843585550),(825,100066162319390),(826,38689795660247136882442254),(827,282280554095039643588122443794),(830,15101272279),(831,3547447),(832,8670956116774760267930),(834,3383611),(835,3416379),(836,14362001441),(838,1612345298024710199),(839,13208332681419566997559),(840,80273610948675),(842,136904835915933),(844,3547457),(845,3252597),(846,2028448957264014187361744988487686),(847,14647165200672710262850),(848,3318087),(849,14942313105852063088706),(850,15052993570294320398402),(851,3318091),(853,80273610948709),(854,2068998919981883390543564107759622),(855,711649014735487006),(856,3187019),(858,1035908187906162790),(859,262466865186225991416331493382),(860,3383631),(861,3481935),(862,3514703),(864,38689869402176441069002778),(866,12507189738243388162054),(867,136354474958935),(869,3449175),(871,3514711),(873,132505379938449),(874,1022612225890261607665954676765),(875,2842911),(878,3514715),(880,1089951383434608754),(882,36391713812676230963383885471431262230),(884,508966138030972960),(885,1080944184179867760),(887,810742502202245148),(888,549957784193497929607120731413282958934050),(890,8929237561452778873033),(892,3449191),(893,3481959),(898,128657893703713),(899,2973999),(901,32342381659918175750930474),(908,1116972981198831736),(910,38690090848697360352673840),(911,3948044634570608992298),(912,2596388616234613303334810356498457),(914,3383667),(915,3416435),(916,35063092006408789468790858),(919,1053922586415644778),(923,136904768676044),(925,299616552193190518950048956448),(926,1040449725315760270),(927,3579060201952221806617),(928,114363101438023),(929,136354475982937),(930,576512433376854048),(931,1035947773277192231),(932,27918336094),(933,28186771550),(934,28455207006),(935,28723642462),(936,14161633480),(941,100949254004974105169363023),(957,80273610948632),(973,98968060395688),(978,1085494517682217105),(988,114363102503054),(1003,819735405792378934),(1005,837749804301860922),(1006,9003105606939157643476),(1008,927840490828922958),(1009,1010267275345448851108805279782),(1010,123709488226454),(1012,981864992377716826),(1014,29922832695026112912244742),(1015,9150670554527931408584),(1017,8486488679886492393677),(1019,16309305557),(1021,133605831123122),(1023,23879015370781403396653070),(1025,70730683825120790760251596),(1029,117659958239255),(1040,9150593984536695742522),(1067,1121528813467205789),(1068,123159664664662),(1070,1360130521396756497),(1071,136351656935452),(1103,1094495120471548102),(1104,1008885488952279089),(1105,1639370194860736556),(1106,196819561537603),(1107,196819561537571),(1108,1777873),(1109,113813010628689),(1110,113813011112078),(1111,1657395039200673872),(1112,2629919),(1113,9150621011627119288416),(1114,1035930179346415677),(1115,1117024664016519257),(1116,10551947470165694996502),(1117,708176663915671796788658708502),(1118,770202407363797126),(1119,1058459725644046478),(1120,8264979067335235330075),(1121,1094503917638443206),(1122,73148683042801838890008711),(1123,1585320401054597151),(1124,13872496542763753201752),(1125,1085494518957400233),(1126,576514084926259232),(1127,4722803383716452892704),(1128,8855148803293056737310),(1129,113254932422687),(1130,10551947481162623221791),(1131,74962330121229603585056975),(1132,972895730972352647),(1133,106394327382951211756339232),(1134,977397681265098894),(1135,28411527837543640338743310),(1136,116562259992721),(1137,954876934080757899),(1138,3547423),(1139,129758144512043),(1140,1360143716006101034),(1141,133605830647955),(1142,71635164175162867347488782),(1143,8597218685024632193230),(1144,27505239328229385457360910),(1145,1080949679992578107),(1146,981834202628743191),(1147,114363101405199),(1148,10551947470165694996494),(1149,1089999760335003691),(1150,8634058125577939419334),(1151,1094498968963571890),(1152,1360145915297792014),(1153,1094498968963571893),(1154,123155906691105),(1155,1020099166546597750554042433568),(1156,1094477525801844870),(1157,1013423728900579470),(1158,118211527385238),(1159,16375980203),(1160,16616688737389691836617105506075492358),(1161,132506923630800),(1162,73450582456316567458594962),(1163,136905506832562),(1164,1085491219751624864),(1165,1121530463808848073),(1166,1058470171944542378),(1167,3514721),(1168,3579091737047164387360),(1169,1085491219751575712),(1170,123155906568222),(1171,15033442328),(1172,2709837303905096383855781680815887925253726240),(1173,38689205305894383349137434),(1174,1562782060006162458),(1175,123157785616442),(1176,123159933100122),(1177,1008886590141939808),(1178,1013426478418354380),(1179,15101206735),(1180,123709555335328),(1181,1040449725382910154),(1182,123709756678351),(1183,1843400),(1184,3481903),(1185,4722636725238116909070),(1186,255045873673483131460744527882),(1188,2810143),(1189,1657395039200706640),(1190,576504185160458262),(1191,4722830405312002261006),(1192,3547439),(1193,986406530122899655),(1194,136354475016247),(1195,136354475720800),(1196,14315123807345938333762),(1197,16712098008),(1198,13825065015),(1199,194067023839246),(1200,1085495067773894856),(1201,136905506963634),(1202,1094504467595583658),(1203,2892111),(1204,16175079633),(1205,3416411),(1206,4219253764885110406635521900691482),(1207,136350046101534),(1208,136905372803297),(1209,136905372737752),(1210,136353804197974),(1211,136905507012824),(1212,2744607),(1213,136355549806721),(1214,16174915760),(1215,16644833409),(1216,7674777888648294695046),(1217,123708951339206),(1218,26599578080260235488075790),(1219,1089973374874959933),(1220,13208413754460270542886),(1221,75264229273503114548084790),(1222,8633787858466026315806),(1223,1040455772025569414),(1224,8634085096041432768608),(1225,8265123215508995563547),(1226,28411527819529241829228558),(1227,972895731307503763),(1228,132505111175335),(1229,9150670557827942449320),(1230,8486340030308973068315),(1231,4722789838828884639758),(1232,132505715417264),(1233,72543814295617704243101838),(1234,129206173802669),(1235,1040445877024571527),(1236,3449203),(1237,8634058125027579117706),(1238,1121520016166199441),(1239,1013428127685329041),(1240,2028404384168011861222355525255174),(1241,264949393987766173110248816646),(1242,1121528809910419486),(1243,1360145915297710094),(1244,8855364982674320793688),(1245,136355146186807),(1246,9003020034147788226716),(1247,936862532081139847),(1248,1630433364417462346),(1249,8006323828834873770016),(1250,2031671),(1251,614090803521052000414520320094),(1252,986402131404865678),(1253,86869539217438),(1254,132505379938511),(1255,129207784136843),(1256,1058466322848465038),(1257,129207784038539),(1258,14630469687),(1259,14315218391732058390562),(1260,13577348635934461796369),(1261,9187568547373012902034),(1262,132506923581610),(1264,11806492700365230940177),(1265,15033876576),(1266,15033688160),(1267,15033172023),(1268,1794248),(1269,3481963),(1270,11585073225236054728730),(1271,3416427),(1272,1085481323139809415),(1273,72846488553444473883279498),(1274,4722848419710847377458),(1275,1085497268072218825),(1276,15033565217),(1277,1058466323049865370),(1278,16107307057),(1279,136905573990505),(1280,1040445877025054862),(1281,70730425516612727025131546),(1282,8486470663288824971398),(1283,1013428127551529110),(1284,1094495120404332698),(1285,114363102093451),(1286,123709756743895),(1287,14564294856),(1288,118211594559638),(1289,968388282987135177),(1290,118211594494102),(1291,123709622509772),(1292,968389382498336903),(1293,136904298930380),(1294,119311240364231),(1295,14161641672),(1296,118761685377159),(1297,136904768684149),(1298,16711876713),(1299,136903694622889),(1300,1914089222441615402),(1301,123709286916303),(1302,1085491219147604166),(1303,132506252378321),(1304,15033679905),(1305,968361341193633816),(1306,539769061058762446553242501160),(1307,247607957051781775102520213519),(1308,98967590600728),(1309,963886330949066886),(1310,1094495120471548054),(1311,1012661248707141040212998701062),(1312,133605831172309),(1313,1058466322915647686),(1314,1121530462063894697),(1315,819734300642762767),(1316,120410617782426),(1317,10551929440923711389721),(1318,2028466291749516060052333485178886),(1320,1080917242319331361),(1321,576512435457507354),(1322,963870386419064855),(1323,2028466290842674116885172300431366),(1324,127007620407462),(1325,1099011915513651410),(1326,7505387856700126030729720984199195),(1327,7674741838959682371724),(1328,1121528813870252208),(1329,4722789854223926706202),(1330,12765628834200219279389),(1331,12987588805062260695128),(1332,86441664356061815668711446),(1333,9150666047630171045977),(1334,1040449725517127830),(1335,7674777888648898789520),(1336,35063091961365645899743306),(1337,129207784661197),(1338,129207784562893),(1339,936862535235395729),(1340,38689094625413994817773590),(1341,972895731106373811),(1342,9187577559523492823249),(1343,4722789853673566847002),(1344,1094495120471548039),(1346,114363102478471),(1347,576519582283087951),(1348,932356186828890247),(1349,1085491219147604103),(1350,8486475169637500305608),(1351,8486466158589753508040),(1352,1657386792527863887),(1353,136905574064343),(1354,8634058125027780444298),(1355,264950604278852041168223092815),(1356,15906537672),(1357,13208413754460270772294),(1358,136904701575337),(1359,1121523315976364201),(1360,1121529913046130869),(1361,8560329705974331457736),(1362,1040455772629557383),(1363,1121530463808970968),(1364,129758143275051),(1365,11585037213481465954335),(1366,8671005660219488985293),(1367,1558295503815794719),(1368,2596388618047743773859212368797713),(1369,1058466323049701515),(1370,981897982156300423),(1371,1612416766616289350),(1372,8707921672962785788108),(1373,123709354016928),(1374,9187573055923462799573),(1375,1040450275608510671),(1376,1121528814205984976),(1378,4722803375469175767057),(1379,128654404575375),(1381,123159933690012),(1382,10551947485558790660121),(1383,1121528813870252237),(1384,72544183090852946040463403),(1385,9187568539678377894089),(1386,69521130771167260804972683),(1387,579425459663930110651060027592),(1388,104580717400720310446309402),(1389,1094498968963309715),(1390,91819019985034),(1391,13318846477486608433158),(1392,8892389113699881304268),(1393,4722789853673432547357),(1394,8929206034605582499975),(1395,13208337187768711700559),(1396,3039579),(1397,118211594018951),(1398,128457260727661745998151750),(1399,901329760518984575619112189995),(1400,3579091737047097278493),(1401,73148904475794366233428169),(1402,1638557),(1403,136354476007629),(1404,33853944681719847509622818),(1405,14315123791400871985186),(1406,8929206035155875692742),(1407,1085494518957547718),(1408,1085494518957662409),(1409,1666456664482406450),(1410,8929264583050610270409),(1411,1558295504352665631),(1412,1121523315976626377),(1413,132506990485703),(1414,132506990485680),(1415,1094504467595583690),(1416,133605831139541),(1417,1044962121573015718),(1418,133605830877365),(1419,9150670557827942645841),(1420,168229171781655),(1421,222108463186019),(1422,1085496717980950733),(1423,9150593985088197378198),(1424,1843405),(1425,13318999609771288756258),(1426,132506923376816),(1427,8892371093253520957623),(1428,132505849700559),(1429,127008761258150),(1430,86441664356074460052430873),(1431,1062978719844090062),(1432,8966180598543021719758),(1433,1040450275608019079),(1435,38689205305889981880049678),(1436,132506923507913),(1437,134706349539536),(1438,133605830910133),(1439,972895730502393991),(1440,136903694819527),(1441,103367400792108542938767439),(1442,1089990971021205705),(1443,118761684885527),(1444,8523368657784717525126),(1446,837756402579759239),(1447,14698479773),(1448,1040450275608092807),(1449,972895730300870791),(1452,13651113095329265180691),(1453,1044962122311057576),(1454,16712106073),(1455,1085496718383489169),(1456,12618090908207934595091),(1457,1085496717980852429),(1458,1414189110893436978),(1459,136903762043084),(1460,1121523315976560841),(1461,1040450275608289415),(1462,8560329705974532849870),(1463,136905372786904),(1464,100616455241779),(1465,16712007861),(1466,4722888963654916227154),(1467,136905372663977),(1468,1085496717980942542),(1469,97318256050320),(1470,1062978719843696715),(1471,15638208711),(1472,1085496718383653076),(1473,136905506881717),(1474,136903694819497),(1475,981871590654828571),(1476,136903627784393),(1477,1008925627905630408),(1478,129756399468732),(1479,136903896277207),(1480,134156593365165),(1481,819742003734659211),(1482,1121529913986039985),(1483,1044962122311327951),(1484,8486479672687237652682),(1485,1058462474557808840),(1486,1058470170803519626),(1487,136903694844073),(1488,16711876821),(1489,136903694844104),(1490,136905641001160),(1491,136904835915995),(1492,123151745032221),(1493,8929206035155875651785),(1494,114363102224523),(1495,1058470171206344843),(1498,6368958896100940945218756199923752),(1499,1080977169931051089),(1500,14564286664),(1501,1058460275534053515),(1502,1094493471136735379),(1503,1121529913046376658),(1504,9187564043225576104141),(1505,1058460275534569670),(1506,1085485721589465289),(1507,16644784218),(1508,132506923507916),(1509,1338782651207984607975840436797446),(1510,28723388447),(1511,2596428235151942711924782415609888),(1512,9187564043226314367183),(1513,1044962121035997319),(1514,1089990971155439762),(1515,8560329700476840362167),(1516,1044962120431968425),(1517,9150666051479267909830),(1518,1414162721406165018),(1519,837767398367150230),(1520,100067437764751),(1521,1013419878126960784),(1522,136905574113449),(1523,13023977838920633810992),(1524,936862535436583047),(1525,12618090910408166268950),(1526,5903674262249538740366),(1527,12322934001327489499150),(1528,8966090515553747280019),(1529,12281397278),(1530,8966104026902922125513),(1531,16711950553),(1532,1085487371528036553),(1533,136905104359640),(1534,1121528813937426640),(1535,16711876789),(1536,136905574121681),(1537,136904298856608),(1538,4722789854223926640666),(1539,136904298864847),(1540,12765570287405265018909),(1541,74962367014719950362837190),(1542,9187573055923462799541),(1543,972895730904776839),(1544,2150183023526277184971203076702218),(1545,8043600130098720235574),(1546,123615100291544634567647238),(1547,1747451634491203618),(1548,122407096840658888262115334),(1549,15101132957),(1550,123155906789409),(1551,1819509228529131554),(1552,819754099772031030),(1553,133605831155925),(1554,1558304301049831450),(1555,1094503917571219669),(1556,981904030141407378),(1557,1058460825156141226),(1558,71032730812578762820239498),(1559,601707171482019217629267410998),(1560,132505111339181),(1561,62871780391747587306209334),(1562,708167595791306964464969400352),(1563,1040448076048335047),(1564,1040451924674601159),(1565,8892339564757392293904),(1566,1008921229388415025),(1567,963886329338454150),(1568,127008291545287),(1569,123159999938588),(1570,118211594559686),(1571,1896072624640639014),(1572,968388282986668167),(1573,986406529988247702),(1574,133605092925618),(1575,601709892008001861296529719452),(1576,3984978645767281836046),(1577,1085481323207401670),(1578,1040450824424702118),(1579,120410348306460),(1580,986401573326790715),(1581,1080966174814453809),(1582,986406526565662867),(1583,100065357152390),(1584,5866744734858665967640),(1585,1040455773166624934),(1586,819735405792378905),(1587,128107534688406),(1588,14362787926),(1589,127008760782983),(1590,1878064824006098994),(1591,576512432571498534),(1592,1040450275608436886),(1593,1878064273109434418),(1594,1035951071812124711),(1595,936862535571259531),(1596,166037463367722),(1598,1008919576832491553),(1599,16712081633),(1600,136904835916001),(1601,136904298848416),(1602,127008694198471),(1603,8855364996965891448886),(1604,122407096840658888262115343),(1605,8634058074443668545626),(1606,1049465171377447046),(1607,13651113095330943262770),(1608,1121528814205796553),(1609,129758144315435),(1610,113260302041103),(1611,111225898279992691517685777),(1612,4722776353871411855374),(1613,12617969311018801094687),(1614,7600896314770914394139),(1615,8855274911783164182555),(1616,10551960991959693385750),(1617,1585329197751590944),(1618,136905573933257),(1619,1089970077414260850),(1620,837768498281513018),(1621,16242073755),(1622,616566986015657720641381187614),(1623,1117025764334076084),(1624,73450914551752541345202310),(1625,1094503917571063974),(1626,119861130453138),(1627,129207784399021),(1628,136905574056150),(1629,1085481322938507406),(1630,1117012560865607769),(1631,1085495068646342832),(1632,74055635715979087561023695),(1633,132506923630768),(1634,12322906976431257542726),(1635,73450730012249808406995078),(1636,136905507045564),(1637,8486321992267675230262),(1638,7969961829223346978962),(1639,69823436044573509705842871),(1640,123709286916241),(1642,13577348635934797389872),(1643,1657391190910009447),(1644,1121528814205984944),(1645,1121528812863619241),(1646,6510280729),(1647,1121528812259319953),(1648,10603995169),(1649,134156593750204),(1650,4908912642396202648349303235002568),(1651,9187460452737296728210),(1652,1630362445917470779),(1654,1094503917571219657),(1655,1062978719843827884),(1656,1013428127618662560),(1657,927841589400092687),(1658,1121528814205788361),(1659,9187568546825404866761),(1661,13208386729564038815782),(1662,1058466322848104590),(1663,13208337187767973437495),(1664,981899631557959818),(1665,1040450275608486038),(1666,297137347494716228791800496162),(1667,8265069165717538734161),(1668,1116991675178483832),(1669,8671005660219421343883),(1670,8634098664021563957402),(1671,846824135148410040490903928854),(1672,13355924648408021327914),(1673,13651113095330339184727),(1674,711635267551420446),(1675,1117025764669620397),(1676,963879732268687506),(1677,124806650757288),(1678,98967590600871),(1679,10551929466762301792281),(1680,1099011914909573335),(1681,1012654900665982928595003260938),(1682,118211594518678),(1683,2040021),(1684,16711819465),(1685,1080950781651591198),(1686,120410617364555),(1687,963221926005094775715224895503),(1688,1053965468711075873),(1689,1053941280395296874),(1690,98967590625448),(1691,981870484633411611),(1692,708167594684214036332414230542),(1693,9187564043226314096808),(1694,16712098024),(1695,8486484121854260568154),(1696,8265123242997524987979),(1697,117651435413527),(1698,1053944579600334891),(1699,544988887534665760),(1700,1008905284121591904),(1701,4464548966684519170080),(1702,711654509138894875),(1703,8966158070098450620623),(1704,963872585442344983),(1705,1035926881885814886),(1706,4665414770292381319411465523167264),(1707,32342123247851514003447825),(1708,1117019163639873575),(1709,1085495067438088337),(1710,1094495120403939478),(1711,1094502817254269129),(1712,1094495120404390089),(1713,12322888959833657655327),(1714,411077715929231053555777610326019267510278),(1715,136354139668508),(1716,1441222257086529568),(1718,11437247068317056942099),(1719,222109200908327),(1720,134705208270977),(1721,1008919572671356943),(1722,91282533493058972573630478),(1723,16644964481),(1724,126454441230369),(1725,972895731106341011),(1726,12322888959833724805134),(1727,28413114401664562478006298),(1728,9187573047676253159636),(1729,1080950782457413665),(1730,963857187447382031),(1731,91284894117785883143143462),(1732,114363102445583),(1733,123709488226503),(1734,129206509478058),(1735,1040445877024596103),(1736,1914089222441812010),(1737,8560329705972183736487),(1738,1058466322915647623),(1739,1085487920612253835),(1740,117570471193471488694116358),(1741,136905574195431),(1742,316941969976580766387864338463),(1743,1085496716705767594),(1744,8966135553199758000274),(1745,117570471175457090184601610),(1746,1085496718316142761),(1747,1085466478256726161),(1748,32342123337914710390710286),(1749,132505849536688),(1751,117570471193476436697694214),(1752,891425031574052344718489354278),(1753,136904701575369),(1754,132505715474608),(1755,1085491219214500000),(1756,16616688732437931716369072554770653190),(1757,1121520016233693344),(1758,1121520016166224029),(1759,1121520016233332893),(1760,132507057684680),(1761,503637843795665278203456558679590902759458),(1762,1121529913650503862),(1763,1085497268072161446),(1764,14942159955973921456143),(1765,1360119526280503334),(1766,132506923434160),(1767,11584825526706189361181),(1768,4421921859016952578206980362428448),(1769,1085495068646301872),(1770,2031775),(1771,8670987648569691422859),(1772,1058470171944542394),(1773,72845418363038630533013646),(1775,136351656837136),(1776,299614436646806670544692674594),(1777,16712097949),(1778,900823841806647468),(1779,1094503917570941109),(1780,1085497268072161425),(1781,1639371844329496620),(1782,96723215973965199523151904),(1783,936862535235256395),(1784,8855419025868774957083),(1785,13466420430076284846086),(1786,32342344752912628957028366),(1787,2312459644815663563120083932020767),(1790,1085497268139008167),(1791,11142108172536653242382),(1792,136351656951838),(1793,15827716260403152658446),(1794,38689205319406831163146266),(1795,6863008500583537827867),(1796,3948013091777675517969),(1797,1117021362931564587),(1798,1085494517749383337),(1799,85771571437601),(1800,1053962173263995015),(1801,13208332681419566997542),(1802,136353267761230),(1803,12765628834200420605963),(1804,282280554095039643588122443799),(1805,1080962878159519856),(1807,111829881506892948957519927),(1808,436900844861259805),(1809,122407096840672632358789126),(1810,16617317566374386972368890591663177734),(1811,1080925489058799639),(1812,98967926169768),(1813,128105185681579),(1814,13208386729564038815799),(1815,5801348568476083368658189708673056),(1816,166033839439910),(1817,927843788423381007),(1818,1080992565912535083),(1819,102261091418145),(1821,4722803383716385390617),(1822,1116958684124274711),(1823,8855473044873370263623),(1825,1116994968679555130),(1826,136353267327054),(1828,9187573047673702678696),(1829,9003105606939157668054),(1830,1085496717980680364),(1831,284753715345052498618726211606),(1832,8671005666816961405067),(1833,38689795628729638756933664),(1834,708167595791243879977809338390),(1835,1022435325195247754),(1836,5801308950768048777618012655312918),(1837,1121529913046417559),(1838,8523373161384681005198),(1839,927803652155514904),(1840,8043618171433854951451),(1841,74961481197161656525832312),(1843,11326598117526849339407),(1844,136354072633434),(1845,1080981565830078553),(1846,963872581348958266),(1847,8966104026349407748235),(1848,1058460275534078091),(1850,1080925489729904671),(1851,10469777441),(1852,5829828728713110102049),(1853,75264524642109967430238414),(1854,64984485607668383379357727),(1855,92487031332919954129707026),(1856,203417369329699),(1857,106394622792125096169054240),(1858,9150675064176684843194),(1859,12483239994),(1860,9150670554528199868616),(1861,9150675064176684875962),(1862,1085496712611577990),(1863,9150670554527864299720),(1865,1085496717980704954),(1866,10469253151),(1867,1292591923034972186),(1868,70375254458400),(1870,16644685902),(1871,3357640720225304567822),(1872,1008926173902356513),(1873,15032655903),(1876,132506923409581),(1877,79167052046352),(1878,9663946783),(1879,131956428636193),(1883,8855419053355559501905),(1884,708169410360627974136431861792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248205dc08b0da9 0x1dd43d8823f030a 0x13c53386e30176 0xb6c2ef847d0172) (w 0x5e4494404f8116 0x13c43387870f4e 0xe641d583b1074a 0x177c22989bd09c2)) (q (w 0x12a424f84e7189e 0x128457a808b004a 0x1d12012c0250952 0x5dc3cb40b98116) (w 0x2ac205dce950eee 0x35ec66640fd87be 0x3f604580fc82f3 0xd6e0458e970295))) (q (q (w 0x3f2254ce371049 0x3343c840fd82e2 0x113c2298a8c89cf 0x18e0b780628c87) (w 0x1a2e44681c1102d 0x201436ac2a71061 0x1ef47198df48e8b 0xa943bf4929903e)) (q (w 0x277e0128805128f 0xa12527c2a71009 0x2d9c4ad428599da 0x36a444b4a6789be) (w 0x2a0e03986150f6a 0x636202818d0a15 0xc7a558c2f913bd 0x313c58884d7050a)))) (q (q (q (w 0xa9c44d42858a2e 0x39dc5d487a89587 0x21fc0b987d29593 0x294e0458a52966b) (w 0x24825a5c49f12b5 0x156469e4b559c1e 0x30841528a3896af 0x258a5d4c2ed05d6)) (q (w 0x2ea45ab8519059a 0x177c4ef8d27137a 0x39225abc1411696 0x2d2c0a04ba99a36) (w 0x27f45aa89e29763 0x16ba5aac08b08fa 0x845aa4bb38aba 0x64c5d98b951a7a))) (q (q (w 0xecc68d85fd1562 0x182417582ed0756 0x190c4de84e105b6 0x177c4ef8bb11596) (w 0x5045ab82d1050a 0x20c2010c1411bc6 0xbec49442859d0e 0x24a601282848767)) (q (w 0x24a649482f70041 0x1e7c41183b30041 0x2d2c4158025104a 0x24a453380251252) (w 0x38cc0f5866c8767 0x25f417d857b046e 0x8fc4e1466d874a 0x1824336882d0bfa))))) (q (q (q (q (w 0x190c4de84e105b6 0x24bc5658c4f02fe 0x177c3cf8b4b104a 0x24a401083b3004a) (w 0x2e0c654466d8116 0x18fc57a8b67148a 0xecc33685df09be 0x8417b8929004a)) (q (w 0x142c20481608043 0x190c672416182be 0x5221d9c021151a 0x22c0a641498116) (w 0x118e0458462829b 0x13f2280c08b0a01 0x22c0a544fd8116 0x53e045814e8297))) (q (q (w 0x12ca0c1c08b0305 0x22c25844b38116 0x12be04584ae8963 0x13ea27fc08b09fd) (w 0x22c23344fb8116 0x11a6045846888cf 0x12d2232c08b08c9 0x22c48344b58116)) (q (w 0xefe04583be8cdb 0xef21e0c08b0781 0x22c1e143bd8116 0x241e045899e8787) (w 0x2482494c08b1329 0x22c53449218116 0x183e045860e932b 0x1d223a5c08b0e95)))) (q (q (q (w 0x22c3a747498116 0x1d36045874c8e9f 0x29fa4cfc08b14e1 0x22c32a49c38116) (w 0x1c2e045870a8cab 0x3022467c08b119d 0x22c14e49df8116 0x299e0458b74853b)) (q (w 0x2b8a39dc08b0e75 0x22c5784a698116 0x233604588cc94e3 0x355253fc08b1a71) (w 0x22c5314ab18116 0x2b8e0458d7e94c7 0x352a578c08b1659 0x22c6a34b2d8116))) (q (q (w 0x27d604589f49697 0x31ba200c08b0801 0x22c6ce4b558116 0x253e045894e96af) (w 0x30125bac08b1c09 0x22c7104b958116 0x30160458e3a9763 0x1b021a3c08b068d)) (q (w 0x22c71746c18116 0x237e04588de9813 0x3962627c08b1ca9 0x22c5e74c6f8116) (w 0x73604581cc979f 0x12324e3c08b138d 0x22c729448d8116 0x1c76045871c98f7)))))) (q (q (q (q (q (w 0x328253cc08b14f1 0x22c3724ca18116 0x22e04582868dcb 0x119a143ce030e9d) (w 0x29543dd4cd38d9e 0x170c5cc4a559016 0x20122e1c49f07ee 0x156c3004ab19562)) (q (w 0x163c24b85b499d7 0xff42d48ab899f3 0x1d8e6c287628b53 0xfbc03c8b671691) (w 0x183269cc73d1276 0x2d1c25a460d8052 0x123c24986a4968f 0x2784458814a9a8f))) (q (q (w 0x1e41e748b1820a 0x24c02d819293c3 0x355637184fe9a97 0x3b46074d6b87c6) (w 0x35ee03983c0981f 0x158a6bfc3d509fd 0x4140a5456398ce 0x367606486289b0b)) (q (w 0x36a6002800b01e1 0x14026d6c1850f25 0x8ba6eec64b0dc6 0x74c4884df583a6) (w 0x8c404f80410036 0x25440a6814b0466 0x29b2488c28311ca 0x352c04b4df9886a)))) (q (q (q (w 0x37ee2ad85b69a97 0x13fa701c5e9154d 0x88c530496792ce 0x7d44514e059582) (w 0x34160ed8d049c3b 0x1962710cdf50cc5 0x24441834e2f8562 0xa840d449118d32)) (q (w 0x6fc0f681f30c4e 0x254411982310376 0x1d3c48f84fa9c6f 0x183a71cc613090a) (w 0x136c43e4e3b91ca 0x1e4c0bb87b31b5a 0x39060c68c1a9b5b 0xda723c8e50299))) (q (q (w 0x7d44e14e4986da 0xd941af8a429ca7 0x301272cca0f1cab 0x1c942e24c058c2e) (w 0x39964b584b48e4b 0x2ba62e28ae90969 0x12ba392c7250dc5 0x256a364c6c912d6)) (q (w 0x294a72dce5b171e 0x106c25a4e738836 0x3a464da87d29cef 0x12d274ac50f112d) (w 0x143c54b4e978dae 0x2b365668790952f 0xe526f9cdf30b11 0x23940a54e9b874a))))) (q (q (q (q (w 0x186c6a44ea58d7e 0x21e46ab87c69d4f 0xbdc497861b0ece 0x13344988441199a) (w 0x2143dc4ccd920a 0x8dc666800b1aaf 0x186c4f24ccd91b2 0x3a9c10b89dd199a)) (q (w 0x157428d8d71063e 0x2dbc2fe89cd0ab6 0x27964b9895b0c02 0x2f14199861f11f9) (w 0x135c49f86f517e2 0x25fc1fb88d9098a 0x370237ac9e50c3f 0x1bd42db85b50ab6))) (q (q (w 0x1baa37ac61f139a 0xf3c1e4804d0c32 0x11cc23c80af11b2 0x186c30c887a93cb) (w 0x333451589e4999b 0x1bd46668d8b13cb 0x35dc0a98ccc8deb 0x54c5d0861e82a7)) (q (w 0x30c45c841538dea 0x16bc2fb855d049a 0x2d9c4e685950b6a 0x54c24f8ccd0936) (w 0x182c1768ea68c3f 0x19f44bf46f582fa 0x20c20a9c1530c3e 0xb6474f861f8c2a)))) (q (q (q (w 0x2774618860b0b92 0x2145bd824d026a 0x17c026815712de 0xf3c1d3855f06e6) (w 0x27dc58685af145a 0xfdc49f84db1616 0x1314734891902be 0x227209ac97f1aee)) (q (w 0x3e43ca455f8c2a 0x1924365813f08d2 0x4344ef86df0db2 0x136c30a87b505c2) (w 0xc84734891902be 0xfdc26b84c511fa 0xae401a8d7712fe 0x18543ee889c81f3))) (q (q (w 0xae401a80f90836 0xcd428c8e6909a6 0x24fc26b84c511fa 0x3e66bb897f07ee) (w 0x1846ac80dd1251 0xbe417b896f1036 0x18540a988650ee6 0x57c0a980f90c3e)) (q (w 0x8dc19a86051232 0x162c47e83611ba6 0x24fc26b84c5026a 0x4d66bb897f07ee) (w 0x4fe10b8bad0409 0x81626984d7126a 0x27342e4c5e90bf1 0x4d409f82510b5a))))))) (q (q (q (q (q (q (w 0x192649b8ccc827f 0xb84086892d13bd 0x186c43e87a90836 0x86437a8cc9125e) (w 0x17a40f581b10b2e 0x24662ae86f490cb 0x21941018a7d0b62 0x54c42c83f315ea)) (q (w 0xfdc4e685e91262 0x80e09a8649027e 0x2a3a2d8c61b10ed 0x2eb42ca855b072e) (w 0x192653085b50b6e 0x4d2432c6191131 0x106c437492d8bf2 0x2b7a49ac61910c2))) (q (q (w 0x14cc0ea84690036 0x1cb41be86fb0d9e 0x143c2df870b0e56 0x22144378893111a) (w 0x186443087f9107e 0x219449685d5126a 0x6841a6809b12ee 0xc845428a8f191a)) (q (w 0x17bc5d688fd072e 0x192466684d703d6 0x54c09a813f0406 0x1cae64288fc8e17) (w 0x192466684d70e16 0x4d40a9813f0406 0xf3c0ab8190827f 0x142c09a893f1682)))) (q (q (q (w 0x1e42101cccd09b6 0x24dc1014649854a 0x2b045564203999a 0x1c2e67a89cd063e) (w 0x162c0a981351742 0x21e209fc13f0406 0x349c18f42038c36 0x1cb609a83f307da)) (q (w 0x16dc2ca855b15ad 0x24b66e685b514c2 0x28b667a855b17f5 0x203a53ec61b10f9) (w 0x16ac3004ad78c36 0x27741d283968b57 0x2b04547851b15aa 0x24b44ad85ab19ea))) (q (q (w 0x4fc09a81530e5a 0x18045bf88fc8b57 0x16ac66684d7026a 0x24fc6d9851a8e5b) (w 0x4fc39685930af2 0x4d44ad85ab199a 0x1cb630c8e1a827f 0x4fc3968b85127d)) (q (w 0x2ffc2d58ccd026a 0x16ac6668937026a 0x16ae51689e8827f 0x4fc2d584c51999) (w 0x12946664135826a 0x185444b413f9aee 0x25fc30285fa8b57 0xd942d784c50e5b))))) (q (q (q (q (w 0x2fe409a836b027e 0x1e52516c135027e 0x28b449f4ad58c2a 0x16545074adf92fe) (w 0x28b456f8a8f1582 0x119256fc153026a 0x22a456f49499292 0x4e46664adf826a)) (q (w 0x26140ab87ce8273 0xf241e6832100be 0x1864430879102be 0x333425181391806) (w 0x11f40a98adf1aee 0x2ee209cca2d026a 0x4d609a8139145a 0x20b209cc6150f69))) (q (q (w 0x18643d841538c32 0x261630c886e82af 0x1e42516c6190f9d 0x18644304adf8c32) (w 0x283e4fb8a0e9683 0x4d41fd83f91999 0xe5c10089dc96f7 0x3a9c6b885fc96ff)) (q (w 0x337c5bd85b50492 0x2e164bf8135199a 0x25fc5c286050bf9 0x24bc13682d8970b) (w 0x1f456381af18a2 0x27841b984bb00be 0xd7c5fc85f111ba 0x162c304831f0406)))) (q (q (q (w 0x3a9c11b85810b2a 0x25fc66f84530b32 0x4d45bd8b851b6a 0x1fc5ef426d999a) (w 0xf241e6846f0066 0x182c5dc828b1732 0x9b467a8ac102fa 0x114c2cc8ea71ae2)) (q (w 0x25fc6668cdf170a 0xf3a019cb7b026a 0x9b62da8b0b011a 0xccc30280f90c3d) (w 0x9b42c584d711fa 0x4d449f8bf91246 0x31fc5bd8033098a 0xe2c4ba40f98066))) (q (q (w 0x29542fc8e690abe 0x3e416c82f704de 0x2a541b98051001a 0x814125808d079a) (w 0xc8419983611ba6 0x162c304860511fa 0x248c0c6826d0b2e 0x131409a893f17f2)) (q (w 0x1465bd803309ae 0x12c449a895b10c9 0x2d04525864d12d6 0x3e656f89851aee) (w 0xc7c09f833313c9 0x14401984d309ae 0x57c516810701f2 0x261409f8c03031a)))))) (q (q (q (q (q (w 0x1446bb831f02ae 0x131426984d709b6 0xce5bd81350066 0x2d9c1a58e111731) (w 0x186c424405191fa 0x2bb436640f98066 0xc942758b430b02 0x7d468841358a1e)) (q (w 0x3e429686f713de 0x108425a42058a1e 0x1c4438a861d1c46 0x6640fc81f10b12) (w 0x1bdc36e89ef1a22 0x2ba2136c3790dfa 0x1622137c42104ca 0x7c46f9438b8e22))) (q (q (w 0x1b74612446f83f2 0x9bc2378d110e1a 0x105c38f460986f2 0x46430e846f12b2) (w 0x9b445386090236 0x81418483230652 0x3e4666859d0a46 0x186c43a42058a1e)) (q (w 0x46e08d8c2484db 0x12ba137c11904dd 0x9bc31486a5082e 0x14b400f83230236) (w 0x1b7445288a70a5e 0x15ac384870d0df2 0x16542d78541040a 0x4d442c8b670732)))) (q (q (q (w 0x25fc666847d0a1e 0x7e07c837904da 0x177c61180250fb9 0xcc498801f14fa) (w 0x1cb4648401f92fe 0x146400f89e906d6 0x16c4666897f0406 0x2c0278c28803f)) (q (w 0xa2c100851b0ba2 0xbd42bd85771262 0xe944f48ea90c16 0x244c1cc85f709be) (w 0x7c59c8bc90b16 0x33344bf80330572 0x2ecc2fb86f4803f 0x33344bf858b1226))) (q (q (w 0x16bc2fb8918804b 0x392a027cccd12fe 0x24c42758a7d0bbe 0x216407c897f08fa) (w 0x239405d8ca08237 0x295423386d109a2 0x3e417b82f9124a 0x2164192811b10b2)) (q (w 0x13c2c0859516ce 0x24bc01282030a32 0x25fc23e85b1003e 0x147200fc0f9199a) (w 0x2d9c5b680259a7a 0x154456089130b2a 0x33344bf8033003e 0x286c2d5401f9152))))) (q (q (q (q (w 0x31fc2af404f803e 0x185450d88908237 0x141400f4135803e 0x285c1b58b6c840b) (w 0x106c364426d863e 0x39a41bc8b4304df 0x285c09a8975098a 0xcc722801f08fa)) (q (w 0x147413641358b56 0xcc26b8bc9026a 0x286c00f811b08a6 0x46e00f84d7003e) (w 0x187a09ac6151121 0x1cc0fa896f05f2 0x1c3c4a88233045e 0x143411b81b90ad6))) (q (q (w 0x9b44d0853d0b02 0xdac2298205141e 0x1314734837906be 0x24fc59c84d7009e) (w 0xcc00f8c7f1c8a 0x146459d87dc809f 0x19f459c836b009e 0x114c08d893f098a)) (q (w 0x54a027c01f040a 0x135c18f411b85f2 0x13c09f8d770946 0x1864446401f803e) (w 0x4fe17d8816809f 0x21420a9c16b1a3d 0x24fa102c0330c32 0xa9456f418d831a)))) (q (q (q (w 0x8be17d8619102e 0x752136c2a5102d 0x1734380804f0a1a 0x1a8c19385df14b6) (w 0x104c1bd837510ca 0x12cc4498411126a 0x25ac37c8a650962 0x37c4566864d0c9e)) (q (w 0x17bc5a0822f145a 0x221441f87f91aee 0x261430c893f069a 0x333426d8157098a) (w 0x1a7c1f483c0845f 0x12cc276837500de 0x1944044896b0d76 0x31c0a481910c9a))) (q (q (w 0x186c20884171a4a 0x135c442883f0ff2 0xc844328985069a 0x57c00f84d315fa) (w 0xcc0108b451806 0x37c46bb822f127e 0x136c30c84c5145a 0x2ae44494089999a)) (q (w 0x1b644d485bf0a1e 0x28b46f880890962 0x219426d898509ae 0x1754582851b009e) (w 0x2bf41b085f90c0a 0x134c26280330042 0x8bc30c8ccd127e 0x2df2044c01f1aee)))))))) (q (q (q (q (q (q (q (w 0x19411883c303d6 0x16fc287889313fa 0x1b644a886bb1352 0xbd63b786df0db6) (w 0x261417a89df0235 0x13c43284db02ae 0x17541908b050a36 0x2bf41b085f90c0a)) (q (w 0x134c26280330042 0x6346bb822f127e 0x7c66686190112 0x10440aa8d24809f) (w 0x2d146018089009e 0x131426b822f0042 0xcc6bb8ccd127e 0x226491893e809f))) (q (q (w 0xa9456b411b82aa 0x3ac08d81578f12 0x13c00f803508ee 0x186c0ab411b8c36) (w 0x104417c811a82af 0x23bc2fc411b8836 0x25ca17acaa7045f 0x3ac0ab8323803e)) (q (w 0x29f20abc01f08ee 0xfa600f8c7f12b6 0x46e027811b1baa 0x128e4bf84c51cd1) (w 0x13ae027811b0646 0x13c2ad801f0c01 0x13ac498850593d2 0x25fa08dc11b0946)))) (q (q (q (w 0x2c2c5c644a38a0a 0x2bf430384eb8b5e 0x25dc227843b0bf2 0x128c027897f003e) (w 0x256c672843a8abf 0x157c2ad8551089e 0x25fc027801f0066 0x156c50f455f8946)) (q (w 0x1ca22dfc97f009e 0x29f41bc850f1446 0x18264bf801f12ee 0x14e418f83390875) (w 0x147430485b11c06 0x162c10185bf12ee 0x7c2af85810b2a 0x24c44bf811b009e))) (q (q (w 0x7c5b7443b8946 0x2b822afc04f12fe 0x16fe0198577074a 0x21642ea89ff152d) (w 0xde42878157133e 0x46c00f85bf0406 0x157c28d85b11262 0x25fc21d83e90b76)) (q (w 0x21620abc04f0946 0x1be4296832505ea 0x15ac2a085d50e12 0xde428786090e52) (w 0x55c2c0858b0406 0x10ec1f4855f0b62 0xcc4bf84a31262 0x46e08d804f003e))))) (q (q (q (q (w 0x7c027897117f5 0x28bc2d741578236 0x13c08d81570b92 0x28bc5604157803e) (w 0x46c4b8815687d3 0x24fa08dcdd5009e 0x1424579415793ee 0x2a0a21dc4c5127e)) (q (w 0x1424734802115e6 0xcc26284db127e 0x2240af811b12de 0x128e00f804f12fe) (w 0x2b522afcea5077d 0x17260af814d019e 0x15042868ae70269 0x10ec5c08ae11662))) (q (q (w 0x135c26980330b16 0x13142e4864f0df2 0x25fc04484a312ea 0x46c4b7801f009e) (w 0x16ac5328138826b 0x1724326896b026a 0x25bc26284db1cd2 0x13c4bf80890236)) (q (w 0x1cc2518975003e 0x31fc09ac11b12de 0x165c6484139809e 0x4e403989248877) (w 0x1b4c6fd41398236 0x141409a44a393d2 0x24940b589268a0b 0x13c5bb81348b57)))) (q (q (q (w 0x136c0b045c9803e 0x16ac08d804f003e 0x186c4c941618236 0x106c57e88588b57) (w 0x4d400f85fc8c13 0x3aa41ad82028c2b 0x13c57a831f0b56 0x46c49281610272)) (q (w 0x3a9c2f485051262 0x172409a86150bd6 0xdcc304899e8237 0x16fc58584970a1a) (w 0x1414498801f1986 0x3a9c30285e90baa 0x177c53e85c90bd6 0x4d408d855b0c2a))) (q (q (w 0x13ac57e4139809e 0x143c4cf841b10b2 0x175400f8b6f0b62 0x29f430386050bd2) (w 0x177c027811b0ab6 0x80c1bc81350c2a 0x7e28289310272 0x46e08b8e9711f1)) (q (w 0x7a09cce0307d1 0x7e027813518fe 0xcc722832301f1 0x15aa00fc01f040a) (w 0x1be44f7852d0e82 0x329c287874b0e92 0x1e6c6998d5312c6 0x16042cb858b1a36)))))) (q (q (q (q (q (w 0x2ff42ae8541003e 0x32a402f89008067 0xc844c582f7079e 0x1be4297852d0382) (w 0x7c307874b12a2 0x258c653850f0a82 0x27743978d1b0f36 0x340048d351aa6)) (q (w 0x15742ce8d1b001e 0xcc2da823717fa 0xf341c48ba2801f 0x2404604404f8102) (w 0xb643298941186a 0x15402f874f0e9a 0x282c07cc389099a 0xc7c57a893f120a))) (q (q (w 0x7c13b85fd0bd2 0x27741108249046e 0x16d410b8cc90a36 0xcc0078c31009e) (w 0x3e209acbfd0ab6 0x241450582f704f2 0x17a418f8af5127e 0x52a07cccc9003e)) (q (w 0x3e42fe416180c2 0x8841248237026a 0x85c664851b13ba 0x30c40d6804f0b6a) (w 0x2ff42ad8033001e 0xc7c17d8d56809f 0x2c2ad860b0bd2 0x20a44a7880481f3)))) (q (q (q (w 0x1ee418f41359aea 0x4d402f860b0bd2 0x156c00f874d1282 0x92402780f9046e) (w 0x332428d89dd17fa 0x16d400782171862 0x355c18f40f98066 0x3e430585e905f2)) (q (w 0x2ff42ad804f0016 0x3c61885b50492 0xe94542404f8066 0x182c2f4831f01f3) (w 0x30c40278bfd0ab6 0x2dbc5ff8033001e 0xce31a86e2801f 0x3e0078ba11399))) (q (q (w 0x2ae2027c58b1719 0x3372101c5770746 0x20cc49f88491a8e 0xab43ef82b10c56) (w 0x2ffc3f082071096 0x17a418f839916ee 0x3c2fe86010ab6 0x14e2102c00f0f06)) (q (w 0x1d3213ccaa306ba 0x33c3c143238c5e 0x1d3431785f286b7 0xfa60b58a4a86bb) (w 0xf0a275c6cf08d1 0x53e35e814f08c2 0x15c2282cc6d0e91 0x16d22aec199033a))))) (q (q (q (q (w 0x28a43a645ab87f6 0x16fe29a85f88b63 0x93e0d981b5049d 0x30da2e4c9eb0e99) (w 0x23841e683cf070a 0x18261f384fe8be7 0x140230ac1070ca9 0x6d42cd461f87ba)) (q (w 0x134c2a98cbe8b37 0xa446d8464f927e 0x1b3635e874e8d93 0x162c65788a91539) (w 0x146c2aa89130366 0xdbc04946d18a3a 0x16c61bc85b08dbf 0x12d237ac8a91b69))) (q (q (w 0xe941e446f786f2 0x1c260a687ba8dfb 0x12fc52c843915b9 0x115c470470d8c76) (w 0x4a405880850ba2 0x1c3425c898f034a 0x1742058c3c907a2 0xc7c5a6845705aa)) (q (w 0x20c0158a59169e 0xf4438684b90162 0x250a015c3c90756 0xb6416d890513fa) (w 0xb564a0874c8163 0x8cc11a8ad118b5 0x17fc4bd80b105aa 0xfcc1b38a590372)))) (q (q (q (w 0x18ec25f8d0d0b8e 0x263c454893d0742 0x12c04080790092 0x17c1e4802b000a) (w 0xfc34e402b87a2 0x277c55780a3088a 0x52c00a86dd16ea 0x41432a874f0ca6)) (q (w 0x2c64668e9906aa 0xf400a81f11361 0x194c32a814b0592 0x12e63a486870e9e) (w 0x17fe23f84830d49 0xf6e1ed83d70d49 0xb8434ec01f0171 0x1d3a0bdc17b0e1b))) (q (q (w 0x2ee2387c32519a6 0x1c561e683cf06be 0x1ca628981c30a65 0x36ca396c50f1119) (w 0x3b43754741894a 0x7c3a447b981ca 0x3de13780f690b3 0x1e7a137c5c90ae1)) (q (w 0x17263cb87a7155e 0x219643781171059 0x24660d885971335 0x812491c2611385) (w 0x15ac41e49259792 0x2d1a493c30b061e 0x356a497c8b9022e 0x7c5aa46df8dbe))))))) (q (q (q (q (q (q (w 0x70436f82371263 0x114c49746df9032 0x183c4b588e5125f 0xbec3e8801f10b2) (w 0x11c438831f0dbe 0xdcc6d68d970712 0x20bc1998341079a 0x1b7e1e7833f111e)) (q (w 0x19c14182df0fd9 0x8c405c81c3037a 0x16d42a082370a62 0x9bc2b785810b5e) (w 0x25043a586f903ea 0x24bc18f49358e9a 0x225422c8b6310e2 0x25ac4f788e5126a))) (q (q (w 0x1f4400f88590c1e 0xf341b98dad05f6 0x20bc28d83330642 0x1b8404d833f111e) (w 0x2272370c3cf0682 0x9241538ca716e6 0x14c42a085b70496 0x70400f874b0df2)) (q (w 0x223c19086e11032 0x1b7a370c3cf067e 0x146c3708baf11f6 0x1b7e41783cf067e) (w 0x22641a38af5130d 0xf3c6d683330dbe 0x1b862c6870a8dbf 0x2064385c2a50f25)))) (q (q (q (w 0x2d5c431488f85f6 0x223c3e88dad1cfa 0x136c268887d10e2 0x2e400f882f130e) (w 0x21c244ec01f1b5a 0x1f44080811719fa 0x8fc44e48fb911e 0x9a473388f8913b)) (q (w 0x270c47280d505ba 0x7d43078a79172a 0x1592497c117003e 0x2c2c4928e850a6a) (w 0x22542c588bf1226 0x1b7c1e78863125e 0xfec1da87fd1082 0x227444c82fd051e))) (q (q (w 0x36b444787d1105e 0x24be71d88f88dbf 0x1f446d686df00be 0x1b7e00f882f111e) (w 0x290c28d85351225 0x24d66cb83fb08b2 0x366460b82dd1769 0x52c11c823b0036)) (q (w 0x7d44808907046a 0x183c31988e512a2 0x2d3c3d94943803e 0x16ac585823714d2) (w 0xf3c1b9856f0b02 0x27bc4a1805f079a 0x24d444a81f50e92 0xbf414786df10e2))))) (q (q (q (q (w 0x1ff4443884107f6 0x20bc44787d11b5a 0x15be44e8899003e 0x18436fc28f1285) (w 0x36e40a5493585fa 0x36415082a305be 0x183c48380b911ca 0xb743124943803e)) (q (w 0x25be0a38da3058e 0x25bc32a8d9915f5 0x7c30786330a9a 0x210449a889492df) (w 0x1f446d687fd110e 0x15bc3b8882f111e 0x223c03087d0926b 0x25ce71d814a92e3))) (q (q (w 0x1f446d688fb12e2 0x1dc449a801f111e 0x3a2a47dc82f0ade 0x2bd41f98cf513ee) (w 0x8f445887b30b16 0x20bc44787d11b5a 0x24d447d805f003e 0x227444c856f0ee2)) (q (w 0x1ecc5928b4e8adf 0x52c11b8871020a 0x183c472891111aa 0x1ff4443884100e6) (w 0x7c44787d11b5a 0xbf23b8c8531132 0x25ba36fc0730dbe 0xb7c151806900de)))) (q (q (q (w 0x18d434983071286 0x1b7c44a47b3803e 0x22742b788530ee2 0x36b43fe88871082) (w 0x15be417888f0fa2 0x375a36fc33518a5 0x31c0a44771871a 0xe8c1d447fd91ca)) (q (w 0x20be0668a788753 0x22b2205c4d50815 0x2c9402744d5871a 0x8dc6d248419b9a) (w 0x17a450e860090a7 0x238450045fb8bf6 0x223e03983c290e3 0x1d2a44ac0611251))) (q (q (w 0x3244128489d988e 0x325c3ab42238446 0x264443b48fb8f9e 0x250e22685fc926b) (w 0x1eba4b8c3a31855 0x7c3a74975991e 0x25fe735887a92f7 0x397a4c2ccd312f5)) (q (w 0x11442204987830a 0x264611f885088a3 0x11465ea84510bf9 0x25e66508979111d) (w 0x264e5db8d0710f5 0x266e43c83790abd 0x74608b81d10295 0x34124d8c3e10781)))))) (q (q (q (q (q (w 0x178c6cd435786ae 0x268451784a693bf 0x366c5b78a6108aa 0xf441d183ce88ab) (w 0x228449487c68747 0x122c3b148a190f6 0x2fe449f448b80c2 0x1f023b1c939098a)) (q (w 0xc6c4f4492991a6 0x279624284fc9343 0x1e3a4ffc07d13e1 0x10cc0784a0182d6) (w 0x8fc71a4a0f8872 0x287e2688c1c943b 0x35a2514c5df0b99 0x185c30446198c32))) (q (q (w 0x187e30b861e8c13 0x35aa0e6c6130399 0x5146374a2d8c2e 0x299630b8bce94b7) (w 0x22c2321c31b0c85 0xc6c43848b182ca 0x122e0a2848a90e3 0x102a308c6110e39)) (q (w 0x185c246440b8636 0x172e2e58a6c891b 0x3872237c19908dd 0x7c4dc471d841a) (w 0x29a600f83069373 0x31ea0e6c5ef0399 0xfdc2d446178c2e 0x29f60b68c048b53)))) (q (q (q (w 0x1232205c31d0815 0x184c271448d8bde 0x2a0e2ac851889c7 0x2a5617682eb1a35) (w 0x14ba1d8c3b11991 0x23846244a978a42 0x1472e85029547 0x3fc6318c6b067e)) (q (w 0x21f449a889c954f 0x13431d487d90ee 0x3744423463b8092 0x52a44ec01f10da) (w 0x16ba36bc4b10dae 0x163410185b51c56 0x37f429d42038afa 0x45c40f45558aaa))) (q (q (w 0x1bda55cc7c1108e 0x20bc41246f7822e 0x1f1c433880f0f12 0x29fc730814a958f) (w 0x10dc13985d294ff 0x5c41ef88cc959b 0x2b56561881695a3 0x21224e5c9cb0fa5)) (q (w 0x266e3e388671336 0x52a019c0331d05 0x35cc3e34ad79bba 0x1f3c039885095bb) (w 0x2b9e192846295bf 0x12fa574c23d0ec9 0x8742bf443f887e 0xc8407b421d8aee))))) (q (q (q (q (w 0x3de1e683cf06e6 0x2582576ce3f10a1 0x13ea4b0c4531152 0x1f1a528c4fd14a2) (w 0xe4c0934afb85f6 0x2cee1ee882c824f 0xcf2538c23714e1 0x1f4a19ec21d0bc6)) (q (w 0x1dda2f1c777056a 0xd5405e4b4181d6 0x273463b8bc4817b 0x2a0401a43558666) (w 0x306a5a1c47d090a 0x102a202cdbf080a 0x13646788cd10812 0x13641fc8cf08817))) (q (q (w 0x26ec40a440b8816 0x41c6a6879e968b 0x1e8a5a3cd371046 0x194c0a74b4d85c2) (w 0x2db60fa8b94829f 0x24425bdce071019 0x7c4fe876f02de 0x2df63fc8885107e)) (q (w 0x39925c0c1530f21 0xde442c897b029e 0xf84123414f80e6 0x8840488250848f) (w 0xf8668a87d28443 0x24ec1e7804d1691 0x2f427e4b4991b2 0x1a4c371830709fe)))) (q (q (q (w 0xb84326864b0c8a 0x19160bb8794860f 0x331a326ca090041 0xad43ba4b85800e) (w 0x305c6e58624975f 0x19c25d9c2a10546 0x35b25dbc1f300d6 0xe7c2b54bcf81ae)) (q (w 0x74c297439b8736 0xc743704bdf83b6 0xc7c4e68dfa8dc3 0x27342f0840c97f7) (w 0x2ff671d8d84881b 0xce467685031655 0x2c7410145038a2e 0x1dd40bf87888407))) (q (q (w 0x20ac2878828980b 0x30966658814983b 0x23a2614c485119d 0x7c3074c2b83ea) (w 0x30de35e83c2986b 0x7ea623c01f0d99 0x10cc575466b8cd6 0x2ff600f8bfc98a3)) (q (w 0x34ea629c65312f5 0x77e0738cd903be 0x32e24e0c3731381 0x31b62ef895b1436) (w 0x23b62bb88ed0afd 0x31be6138ced063d 0x2b8a63bc04f1225 0x45c25a4ae386f2))))))))) (q (q (q (q (q (q (q (q (w 0x169a647c41b18f7 0x7741bf43238646 0x776291839d042a 0x28fa64bc0611221) (w 0x8f464b4a3f80ce 0x218c1f48792992f 0x344c42d47938fa2 0x149428f8869110e)) (q (w 0x1dbc03087ce8fa3 0x7ac11b8b5490b7 0x221e1c38b9c90c7 0x3e2653cc970c1d) (w 0x33c5f940f98756 0x32fe1e7832108ce 0x60c1e9875f00fa 0x1dfc4128e6d119e))) (q (q (w 0x1b3c01a801f105a 0x60e17b897b123e 0x331e43283e90f21 0x36645254ccb8f9e) (w 0xd1c16f862515f6 0x1e2443d82ad0562 0x4c41c88750fd6 0x195451f891095f7)) (q (w 0x1de43c087770d4a 0x25fc2438a2d0f16 0x18d4307847f0906 0x1ddc60a85fe947f) (w 0x28b43c587790f02 0x18d44bf8487147e 0x4c00f82ff1d32 0x28fe17d82f7006a)))) (q (q (q (w 0x8e41568db91495 0x22143fc87cf0476 0xd1c05c8791107e 0x2bec17d8a3f182b) (w 0x194c01a80130306 0x60e17b801f12f6 0x32fa51fc55117a5 0x233c5e683d30d9e)) (q (w 0x1ef40a6805f003e 0x1dfc4128e6d1aa2 0x1e4257dc2f7006a 0x1c863e7887b0e42) (w 0x155c07c84c9063d 0x172c57240f997a6 0x2a940e480051cae 0x103c03e83d08b97))) (q (q (w 0x129c18e839711fa 0x2f4c2ab8343000a 0x103e51f80f90b96 0x32cc20789831435) (w 0x1c82207c3430392 0x1c863e7897f10ca 0x28c2207c40f12b5 0x13743d8498385f6)) (q (w 0x1f3c3b7885b1162 0x15044fe8323105a 0x2f4c00f83f91456 0xf4c51f82f705f6) (w 0x1c8639080349163 0x1c86390823f0645 0x7c1e988b11462 0xbdc17d8bd30a82))))) (q (q (q (q (w 0x22c651f80f90b96 0x52422380c716e1 0x34da3c9c5ef0f26 0x38ba3c9c79315ea) (w 0x1a6c3c987770f6e 0xb7c1cf88a30e26 0x1c9c57d85a30fa2 0x1d2414186530e36)) (q (w 0x8fc1a3897b0c6a 0x14742b4850d0aae 0xbec5188721154a 0x172c17b81c9081e) (w 0x28fc5e9854101f2 0x33c4a4469b803e 0x1f3c3c88ccb0836 0x1a6c4bf889910de))) (q (q (w 0xbdc01a840f05f6 0x3e651f80f90b96 0x363c18f8be31575 0xbec45880f91786) (w 0x2a942ab840f0a3a 0x101207cc34317a6 0x2d1c6278343831e 0x7c4bd86550ca6)) (q (w 0x3c2528bb8881f 0x136c2e445cb9516 0x301c1708a8506e6 0x194c36e85cb182a) (w 0xd400f801312f6 0x354420787bc8b97 0x36f405d440f8b96 0x103e20785cb82be)))) (q (q (q (w 0x103a34dc49f181d 0xbdc262869b05f6 0xa7c2b089da881f 0x88c5378029049a) (w 0xcdc2ad89f113fe 0xbdc003831f17f6 0xe3428c87f3081e 0x88e4d080f9150a)) (q (w 0x88a34dc029137d 0x2494028422385f6 0x3c5fc84a7063a 0x103c07c8223076a) (w 0x2a14250875080a3 0x3e660780ed1432 0x11f4102405180a2 0x2bd43d44223876a))) (q (q (w 0x20943b38c3d02f6 0x88c46783f307f6 0x1441e982f71306 0x3e2028c40f003e) (w 0x144207818307a6 0x303c23e801f119e 0x3e6028840f0306 0x1f4111c0ed0cc1)) (q (w 0xd0402889a28e43 0x1e4e390840f181e 0x1e4c0418ca70f8d 0x20e400f87210ece) (w 0x103c07c87eb10ea 0x260c028840f0306 0x27341d34051881e 0x60e11f8a6481f3)))))) (q (q (q (q (q (w 0x15ea207c0ed1431 0x27ea390c391175a 0x333a3c9c0af0156 0x24ec024868106ca) (w 0xd961c6873d067e 0xd7611f835d1659 0x1a06090807702b9 0x20c444b8e0b15c5)) (q (w 0x347468d80e68fe7 0x22666c9853a81cf 0x2ee2458c3a3063d 0xf245a4837119da) (w 0x353a4c1c021067e 0x844c189cd1152 0x26fe2f085fc9307 0x367c1c38cf90401))) (q (q (w 0xa6c54649db87da 0x1b8c35c83bc8537 0x10dc0718a6c9433 0x39740418081034a) (w 0x1a060c48680947f 0x10a4458c33f1161 0x16fc2394a65957e 0x29be36e84ae8b7f)) (q (w 0x102a542cbe709fd 0xab46dc440b831e 0x9044af86089517 0x241c4f581c68c13) (w 0x7c74c41c78e9a 0x2a3617f8bb492bf 0x1c2c40c82f70add 0x35fc6a38e988adf)))) (q (q (q (w 0x18d2385c74f123e 0x28c25a4819803e 0x1d3c36e81110caa 0xdcc4b383be9577) (w 0x192c6aa4967897e 0x259e4b381010296 0x142a571c39f0b0d 0x117c1e04afb8e2a)) (q (w 0x2332596c61707ba 0x36746a3417f82fe 0x2eb60f28bd896e3 0x17123f7c3190fdd) (w 0x187434f825d0832 0x162457c87110e26 0x6410981d90b3e 0x8d45aa8353007e))) (q (q (w 0x1bec307895119f6 0xe743a487270e9a 0x1d4a12ec50f04de 0xd543bd4419847a) (w 0xc6c1aa458997e2 0x167e2bb878e86ab 0x331234fc33f1691 0x23642c446cd8d9a)) (q (w 0x131426985090042 0x142633e8089127e 0x5543bb801f0c29 0x1e1c04480c702be) (w 0x19f426284db0eea 0xa042eb85488113 0x17143ca839b041a 0x17e4662852d0ad6))))) (q (q (q (q (w 0x1aec37d89eb1352 0x1c7c36d86d90baa 0x11dc20884af133e 0x1e3c28783790112) (w 0xc841b0878315e6 0x1e043bc8afd1756 0x24fc517878d0ade 0x142433e84c50f0e)) (q (w 0x2c1449f408989a6 0x142426280890cfa 0x1dd40bd87528113 0x19f411f84db031a) (w 0xbe43bf80890f22 0x5ee640897682ab 0x1dd2106cd610981 0xbfc107439b89b6))) (q (q (w 0xd1c3c8420f85b6 0xb841cd40898112 0x136c05d40898112 0x1dfc0aa80890737) (w 0x5436e84ec8113 0x1e0c143874f0caa 0x1e2c3bc856f1756 0xd3433e839b003e)) (q (w 0x13143c38107127e 0x136c3ba81550eee 0x3bc5108be8850f 0xfc45f88a0705ee) (w 0x24fc26282870042 0x22604481550cfa 0x21620aac20d0041 0x32cc2b7420d92d6)))) (q (q (q (w 0x13e41bd83bc850f 0x1c3c234834d8906 0x1d3c36786bd064a 0x1e444c388ae8a13) (w 0x150415387950aa2 0x1c6c3c685498a7a 0x15222c4c6350a12 0x117425845498c36)) (q (w 0x2e541818b548963 0x1c419383c08c2b 0x13e423f84af14ae 0x27c258447f8906) (w 0xc94573847f08d2 0x35f4038850888d3 0x1b7423484f908ba 0x11a63a786bd0d9e))) (q (q (w 0xf0c1bc872906f5 0xf544ac865d1a5e 0x247c37d84fb07b2 0x106c4bd874d0dba) (w 0x25ec35e83250826 0x186c3c587810ef2 0x13b42b7437b8f12 0x13ec28683d90cde)) (q (w 0x11ec0e083210a66 0xbe40ae877d0202 0x1c074807b05f6 0x10440af878b0ef2) (w 0x2ecc054861c8827 0x31c0e08bb7052e 0xbec50284a90efa 0x1e2c3c0877905f2))))))) (q (q (q (q (q (q (w 0x254429383b50822 0x186c670860f0cfe 0xdec3c284130f12 0x1bec4bd891f0dba) (w 0x186c4fc8ce10e9a 0x373452840a98f12 0xde41e982370f1e 0xca41e183c10466)) (q (w 0x254405480710386 0x25ec30786bd123e 0x1242054c7890c36 0x11cc14d8a3302b6) (w 0x11f4234878508ee 0x1e2c3bc85270152 0x1e246708c050c36 0xed4208815f13f2))) (q (q (w 0x6ec16f854c8153 0x7ac30a8b951386 0xdcc256807100aa 0x25ec35e83bd0782) (w 0xc8452f83d30072 0x12a430d878b0f02 0x57c17d877d05f2 0x1e2467080770242)) (q (w 0x15660289f900ae 0x24404a8bad1c91 0x15c02a84731152 0x1e34208800500ee) (w 0x57c4fc8c050152 0x298a02ac78919c2 0x38dc1e18303095a 0x9844bd860f0d7a)))) (q (q (q (w 0x1e3c28b8b9c8607 0x1af41e1837306f2 0xc0c2b7837b92f6 0x26c08f815d00be) (w 0x11ec19083450ef6 0x12a43be80551466 0x1e043bc82f905f6 0x3384602861b0f16)) (q (w 0x1e34208815f0f12 0x3d434040558152 0xd3471284fa81eb 0x1de41bd807100d6) (w 0x1b8c20d856f0f16 0x186c3a786bd0c6a 0x2ecc6d78b548607 0xc9c2a481b9060a))) (q (q (w 0xbe425483030642 0xed43c587810ef2 0x2544054878d083a 0x1df431a871b0c1e) (w 0x15407a861b0f0a 0x27e43c48ce1180a 0x12bc1db84fa80ab 0x1b3c36e847f08c6)) (q (w 0x18d43a786e30d7a 0x2a1c3c740a98c36 0x8dc11f87911082 0x1e043bc860f1c6e) (w 0x15ba181c61b0f16 0x17c18143278762 0x26c0548c6102ba 0x57c3c587790ef6))))) (q (q (q (q (w 0x16243c2430399c2 0x31c5198031005e 0xc0c009807b02ba 0x1df430d878b0ef2) (w 0x33840af83b505f6 0x11045c489c48607 0x3d40108af509ba 0xbec3be83030016)) (q (w 0xc0e1da84ab19c2 0xc0c080861b14a5 0x181c52289c48607 0xbc451c877d15ea) (w 0x464531434d85e6 0xd343c280a904be 0x1df430d878b0ef2 0xc0c16d8ce105f6))) (q (q (w 0xbec02a82f90952 0x27e43c48ce1180a 0x2a602e8a5e80ab 0x1e3212fc3ef0746) (w 0xc0e190833f0d1a 0x14341818c4514ed 0xbec3be84290c7a 0xccc53b434d85f2)) (q (w 0x1dea1bdc8e1063e 0x297c02b8a3317da 0xec603f8a771892 0x1e3428d850f0b3d) (w 0x15bc19f8303078a 0x23a4473878e8607 0xede5cb878d1856 0x146c1c88a3304a5)))) (q (q (q (w 0xc0c1e883b70a3a 0xc8c4a585410b02 0xf4c1fd8791047e 0x1df41bd834d0762) (w 0x18d438d860f12a2 0x97c17d874d0df6 0x21c457a430380fe 0x253c0f98638869b)) (q (w 0xfec3c8823f1c62 0x14cc190832b14ee 0xd343c681c1179e 0x1fc3c087790a1a) (w 0x183c33f89510f06 0x15ba1a6c74d0df6 0x1e5407b82d185a2 0x252c66a83d309f2))) (q (q (w 0x7ac3c785790b02 0x186c11f8e311856 0x1df40e08ce100fe 0x376c5bf83cc81ef) (w 0xdee12f84ab07f6 0x252c06384f908cd 0x33bc08f858102ba 0x297c1cb877b00b6)) (q (w 0x29dc1e68d8f0642 0x338403f825f0c36 0x15dc283405b82be 0x14e40dc83c51c62) (w 0x252c2a085810a76 0x1e3402d83d30646 0xdec3c8823f01ee 0xc0c3c280f5069a)))))) (q (q (q (q (q (w 0x61c0b982f90952 0x183c4a8807f0efa 0x1d3c36786350e36 0x301417d80550f06) (w 0x186c0af89f919c2 0x1e1a02ac4ab0f12 0x156602805509a2 0x205a02dc8ff0add)) (q (w 0x140207ac79101a2 0x131439540f78c26 0x1e240688d0e8607 0x37403088a081a3) (w 0xd364078c750ece 0x29541bdc0cd0111 0x17c1e78c948763 0xf162e9856e876f))) (q (q (w 0xfbe2da8b0d1719 0x2b62209c41b095d 0xf1220ec7c51a9a 0x119e208850d0b7a) (w 0x2ac2234c9a91b85 0x2cc42b7447f98b6 0x12be48b856e8923 0x350a258cb67173d)) (q (w 0x2d9c5ff437b86f6 0x13ee5c2856e89f3 0x2e2181c4d70605 0x7c41688f31b06) (w 0x381460680e68173 0x7c03989728a03 0xc8e00f83228a0f 0x1dda284ceab0ead)))) (q (q (q (w 0x606284818102de 0x15ba284c9650add 0x179c2b744338866 0x15262e7856e8a77) (w 0x15ba2c4c5cd0add 0x145c2b7459f8ba2 0x1736484856e8a2f 0x15ba28ec5bb0a39)) (q (w 0x16ec13b45c78b8e 0x11062dd844084ef 0x15ba27ec01f09f9 0x17942b745cf8bbe) (w 0x10a6214856e8ba3 0x15ba216c42d0add 0x10e42b744318862 0x10de21b856e8873))) (q (q (w 0x16822d2c01f0b49 0x7c2d145a1803e 0x13fe00f84fe8b47 0x15ba2e9c5e10add) (w 0x9c42b7427384e6 0x169e00f85a684e3 0x15ba2efc01f120d 0x16ec28d45e19412)) (q (w 0x1796520856e8a37 0x2bf22f3c01f1255 0x2af42b7460f8b76 0x1856588856e8c27) (w 0x1d2a30dc8c30add 0x7c3a64635803e 0x18f600f89c28c73 0x15ba36dc7f70add))))) (q (q (q (q (w 0x7c32a471f8ff6 0x1ca6587856e8cab 0x15ba395c5bb1609 0x1f742b74749913e) (w 0x1d365de856e8e97 0x33da3a7cb830add 0x302c2b747858b76 0x1fde611856e8fbb)) (q (w 0x2b4a3fdcbf50add 0x309c2b7489f8b76 0x230e48a856e915f 0x233a473c9030add) (w 0x30bc2b748cf803e 0x17b62dd85ec91ff 0xa72481c5bb1955 0x7c533429d803e))) (q (q (w 0x24264b1856e920f 0x15ba48aca810add 0x7c46649179a42 0x13a600f84e8919b) (w 0x15ba495c5bb1a2d 0x16ec65749639992 0x25ce69e856e92cb 0x298a337c66f0add)) (q (w 0x35842b74987803e 0x270e6ae856e933f 0x3262504cb3d0add 0x357c2b74a21803e) (w 0x27d600f89f4945f 0x15ba4adc95b0add 0x379c2b74a399bc6 0x291658a856e9483)))) (q (q (q (w 0x15ba528caa10add 0x37142b74a579b42 0x69e00f81a694c7 0x10021d0c3a10add) (w 0x7c5ab4401803e 0x17d600f85f494cf 0x25324a7c01f129d 0x7c5ba494d803e)) (q (w 0x2a0600f8b9494ef 0x2cda278c01f09e1 0x7c3604a87803e 0x235e2dd88d68d83) (w 0x15ba550c5bb1981 0x39bc2b745618ac2 0x271e00f89c69563 0x15ba55ecadb0add))) (q (q (w 0x16ec7424ad3989a 0x29e600f8a7895b3 0x1832372c01f0dc9 0x16ec572460d8b76) (w 0xfae1f5856e95b7 0x23121a4c5bb0691 0x7c04548c58b76 0x105620a856e8117)) (q (w 0x2b12475c8eb0add 0x842b74ac5803e 0x19c600f86708043 0x15ba31fc63f0add) (w 0x7c07e444b8896 0x294e00f8a5281fb 0x35fa33ac01f0ce9 0x7c4884ae5803e)))))))) (q (q (q (q (q (q (q (w 0x2bce00f8e729223 0x15ba09ac01f0269 0x28a42b74afd9b02 0x25de4bb856e9453) (w 0xb52582ce5b0add 0x7c49142d5803e 0x12e600f84b89247 0x37b2417c01f105d)) (q (w 0x7c3874b0f803e 0x9be00f826e8e1f 0x16c2015c02b0add 0x7c05845b1803e) (w 0x1b462dd86d08163 0x15ba4f2c01f13c9 0x16ec22849df93be 0x23ee00f88fa88a3))) (q (q (w 0x21f2588c5bb17a9 0x141243ec01f0b76 0x283c2b74505803e 0x2c565df856e941f) (w 0x2b5a21fc5bb087d 0x7c0194ad7803e 0x2cc65d4856e8067 0x91a326c64d0add)) (q (w 0x7c7294247803e 0x24be00f892e966f 0x15ba59ecb430add 0x7c5634127824e) (w 0x1036206856e958f 0xc1a566cacd0add 0xcf42b74307803e 0x2d0e00f8bb6867b)))) (q (q (q (w 0x329a4c1c9830add 0x140c2b74b49803e 0x2d56636856e8a07 0x15ba5abc01f16d9) (w 0x28fc2b74b6d98de 0x280e00f8a02947f 0x2b42542c01f1509 0x7c1ae4ad1803e)) (q (w 0x1f462dd87d086bb 0x218a385c01f0e15 0x29942b74863803e 0x26fe4df856e94cb) (w 0x23b251eca3d0add 0x7c64b48ed803e 0x252e00f894a96eb 0x15ba0e3c01f038d))) (q (q (w 0x7c4b34b7f98a2 0x2aee00f8aba92cf 0x5fa1d6c01f0759 0x7c614417f803e) (w 0x2e16658856e9707 0x1b3212ec01f04b9 0x5ec2b7401f803e 0x5560aa856e82f7)) (q (w 0x15ba068c5bb01a1 0x8fc11945018a02 0xb0c1048a688adf 0xa84149862505be) (w 0xb0e31986990546 0x36422ddc8f31059 0x213c366c6390a1e 0x34fc2b648f3909a))))) (q (q (q (q (w 0x2e3631c89eb0b62 0x2e56433848510e5 0x2e7e40f85b11045 0x16c640a85b11011) (w 0x2ea6415829d1051 0x1f3c3e388d10b49 0x1f344c68ce89757 0xa242824bad8f96)) (q (w 0x30d4319825b16ca 0x2ede2a18cfa8513 0xd5e2d283570b45 0x20ac4148e2d1009) (w 0x2efe4af8824977b 0x1e425e9c731088d 0x98459b426d84da 0x2f66108895e97ab))) (q (q (w 0x257a5f1c10d15e5 0x19f44078be788fa 0x1e7433e880f0422 0x2fc630b88168423) (w 0x2f663ce847d17b1 0x29545f182f91009 0x11f44bd86cf17d6 0x1e74108880d18d2)) (q (w 0x8465ec880f098a 0x2fac5ecc6cb0c69 0x84626d821097c7 0x203c26d81770f39) (w 0x16225f5c77d030a 0x17c2ef4bf58822 0x3016080865497f7 0x301e0638d0314a9)))) (q (q (q (w 0x302e63483210c1d 0x2d6c2a9893f12ad 0xb9a2aac5cf0aaa 0x1ed42ff8a690546) (w 0x121442188891002 0x27e440c895f0d26 0xc7c57a839909ee 0x31a411b824913ee)) (q (w 0x17444c183ef139a 0x15542e78607040e 0x155610f8daa85cf 0x30562cb8c0d92c6) (w 0x28be517899f0b5d 0x1cec70a83df1bbd 0x16bc2a08957090a 0x308e466887e8e77))) (q (q (w 0x3562613c48512bd 0x37444a81b91b8e 0x1c3441882f90fa6 0x27e415387b50ee6) (w 0x165c14782370492 0x31a458684c509a2 0x28bc4f48597051e 0x165c606859713d2)) (q (w 0x30362aa8b90945f 0x30a646683d31921 0x19611b8065129d 0x10ec369876707de) (w 0x13241028c2910ee 0x131460689e90c0e 0x13f44f346078b2e 0x1b8c262860708fa)))))) (q (q (q (q (q (w 0x101c2dc46079032 0x101c4fc8606880f 0x13142cb89e90ab6 0x2b0445486008b73) (w 0x165c4f4855b0b72 0x181e26288248b73 0x28bc2dc85551255 0x16e632287b48aab)) (q (w 0x2592322c2f31255 0x300a4f3c1b505da 0x101a4b4c15f12d2 0x165c57a855b8ab6) (w 0x6160c28054945f 0x27145648a2f13f1 0x34ea4b4c9c512d2 0x10ec57a4c0d8362))) (q (q (w 0x7c3ad8c0a8877 0x1aec433887910ee 0x146c5bc8639119a 0x1374179859712c6) (w 0x340200fc205076a 0x371c24b81cb000a 0x33646068af50a3a 0xed421d83d3003e)) (q (w 0x15540d8828f040a 0xbcc2cb896312d2 0x1b2c068401f89b6 0x2d9c634863512be) (w 0x136c26f801f08fa 0x15542cb828f12c6 0x2bfa00fc2f312d2 0x30ac44840d19616)))) (q (q (q (w 0x7c32241cb9062 0x137e030894e8877 0x842a08cff18d1 0x9242d5840710aa) (w 0x30ac1744407851e 0x1dcc11e82a30542 0x254437c8407161e 0x2bd461a86350d32)) (q (w 0x222440088971122 0x1554103828f054e 0x10ec00f813d12d2 0xf4c61144078b2e) (w 0x165c26d8af513ee 0x7c4b48407054e 0x191637d8638880f 0x27342d785410a5e))) (q (q (w 0x1dcc6ac8ac510aa 0x1434153889110fe 0x38a41b989dd0a12 0x101c42084970492) (w 0x25a40d881b5051e 0x10ec26d84dd003e 0x111a00fc59705e6 0x18ac39887030d92)) (q (w 0x101e15082a30cb6 0x81c2ce88270fb2 0x10ee31a89a90df2 0x66c2038291152d) (w 0xbb430585d50b82 0x165c103859d0876 0x10ee31a89a90df2 0x3aa457083b51249))))) (q (q (q (q (w 0x17dc67a8960892f 0x13762cb8205109e 0xfbc2cc80650ed9 0x182c2f484dd0b2e) (w 0x10ec2878c1d05da 0x146c24b85ef0b2e 0x279c3a240658aaa 0xa943c643ef8b2e)) (q (w 0xa3c1f780650877 0x1eb417086c080cb 0x322c203416982d2 0x6640f5886913ba) (w 0x27b416282a7021a 0x146c103859d05c2 0x1be461a863304c2 0x1940b486351352))) (q (q (w 0x1eba1f7c555003e 0x125c4ba44dd8a1e 0x165c305892b0baa 0xa9c26e8406892f) (w 0x1eac24b821913ba 0x26a40b483ef0f32 0x19413086350df2 0x7c103859d0a36)) (q (w 0x2c0c60640658aaa 0x165c305892b0baa 0x134c466895682d3 0xf4c28e8971063e) (w 0x27741538e0a87df 0x30c41628b0d07de 0xb6c112821f0432 0xa3c15c826102d2)))) (q (q (q (w 0x18cc03289690b2e 0x5a631a89a9186a 0x147463b84031595 0x30342a88ac1044a) (w 0x43443942198b2e 0x279c0b48744844b 0x165c14780650432 0x1ed2032c01f0aaa)) (q (w 0x23320b4c2a7044a 0x8662cb85b507a6 0x16d41e989691199 0xfbe4aa8597044b) (w 0x100e2cb8c3112c5 0x173c20188a90bf9 0xfbe03283ef0807 0x385444e873b0fe5))) (q (q (w 0x14d42f844978572 0x9244b4849705ce 0x31a42d783a51d52 0x258c1d585651306) (w 0x115c27080651596 0xfbc10f85550c16 0x5a4147801f0b2e 0x7c2aa806512c6)) (q (w 0x5a62cb83ef043e 0x13844be82370d39 0x1b54176860b08ae 0x7c4b485550b2e) (w 0x864412401f82d2 0x7c4b182ed043e 0x1944b4859702d2 0x2e4410f8224803f))))))) (q (q (q (q (q (w 0x255400f85d50b2e 0x246200fc0650806 0x7e00f8c7f0c9e 0x7c11b89690d39) (w 0x1944b189c4803f 0x7e2cb801f05b6 0x1960b281070a0d 0x2014406892f0f75)) (q (w 0x5a61af8c54820f 0x11ca10cc2fb17d5 0x87e0488a5f06da 0x89602a82a50431) (w 0x502173c4db1462 0xa3c564815f1b76 0x2b2405d8cd10432 0x2b2426984d709de))) (q (q (w 0x25240a642e785ce 0x23ac05689c286bf 0x5021b6c8c300b6 0x100e52483ef96ce) (w 0x369c04944578866 0xf741ef88170eba 0x24c50c84fe8127 0x1314407409397d6)) (q (w 0x134023809307bf 0x1f5c19083631012 0x115c48a87490ff6 0x292418f8373133e) (w 0x239c21985e50bc2 0x24e1b6805b04e6 0x133437687fd1a49 0x11f4506880f09fa)))) (q (q (q (w 0x4b447f87bb122a 0xdb42198beb0262 0xca049c0930202 0x1284506880f17d6) (w 0x29c437a403393d2 0x11f4091879d025b 0x3492139ca0d101e 0x5240638363899a)) (q (w 0x10cc08082730f76 0x203c27e86ed11ca 0x201423e8beb141a 0xce01984330806) (w 0x52a139c3a507dd 0x9cc326810119e6 0x239401982f90f76 0x283440784fd0dda))) (q (q (w 0x1c22019c47d17d6 0x270c0d280c701c6 0x239404984bb071e 0x283440784fd0dda) (w 0x17c019847d17d6 0x4a43dd427396fe 0x404505814b034a 0x17c5bf82730bc2)) (q (w 0x239445480930e2a 0x283440784fd0dda 0xce019847d17d6 0x4ac1e984e90f75) (w 0x1e4c08087d71866 0x130428c880f13f6 0x10cc5f587fb157e 0x28f406389150126))))) (q (q (q (w 0x236c40742738066 0x192c37184c51226 0x20143dd879d132a 0x1f5c559812b024e) (w 0x31c48a8beb0156 0xa6c4778809147a 0xcc13980930a2e 0x18a46a340ab8866)) (q (w 0x13f41ea806f00d2 0x1aec37183bd0786 0x1e72093c6510c96 0x49c650412b89a2) (w 0x2fac40387d51022 0x1d2440480c70642 0x1df404d837304e6 0x24c0d280e30f76))) (w 0x28f405585e10726 0x2ae1ef8033122a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,136905372664015),(8,657604719695413264),(15,16174653495),(16,119861197521010),(18,136904903033059),(21,69823546689005306452033650),(25,8080651303613637738550),(26,14362820694),(34,1058472916629209118),(39,1085496716839944380),(40,136903090692231),(42,15032655896),(45,1017933926738837618),(49,1288072926217846801),(50,50033080918045),(68,15101255704),(69,9150620989089882620001),(73,8338914727844826202166),(76,136905573957836),(78,1085482420772519966),(84,62871706681335235315114126),(85,8670956121171598131254),(88,2028481148238286038349670804348957),(92,8855274911783164182576),(93,10604478497),(94,386577385977468426903657604591883330494490),(97,56826155070416369027793036),(104,1085497268072366281),(112,118477903405421912725274630),(115,9187564043223227007144),(121,117659959279767),(122,1080963973643952151),(123,12987052816778656350240),(124,614091105900292572029103235270),(126,436892599530545169),(127,8523413693780991590534),(131,65893320177534707198853134),(141,27506087995559712257204238),(149,120408737497116),(150,8892307977979363287069),(154,91282533493061179851276302),(155,981886983952629915),(156,9187564045975429062872),(159,131952066560054),(160,2031798),(164,1288047087694594070),(165,1288047087694594062),(166,1288047087694561294),(167,3948013107173992423450),(168,123155973406774),(169,1288077327485624345),(170,1013428127685787762),(171,1085497268072358096),(176,1288047087694594065),(177,1008893188419747873),(180,127008157278374),(188,7969961829223347151006),(189,1121523315909525618),(190,136905036882101),(191,6510215197),(192,10604380193),(193,4169432588351825379360),(194,15033180193),(198,123709554942097),(202,80273610948643),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,111234457600773039487164461),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(219,194621209362531),(226,10847144912192706764806),(227,515045622238861879591110434838),(229,747790745615525802462866235440),(230,1035928528602734689),(232,2312459644815663473045341129138190),(234,7302553858654636807934968194465862),(238,2211005499581924213504224828604426),(239,9187564045975429071030),(253,10994736881380184383498),(254,1085496717980688557),(255,972895730301067431),(256,102266125508746),(257,8892389113699075989684),(258,136905372663886),(262,347),(263,13577902583087346016317),(264,1013429225384730678),(268,10670751777),(269,1085497268071800977),(270,1058470170803470504),(271,532377693172994132397232603276),(272,72543223819644666194804872),(273,968387731620216967),(274,15033688097),(279,75264635318065312367788238),(291,1657386792527716369),(295,16107610289),(296,16107577488),(297,1040449725315334286),(302,19109863487005265641663498873737625634),(303,7637875372410832822414),(307,11289668611578937106450),(308,11289920813158069854226),(309,1058466322915647503),(310,16107618416),(311,58830449360938),(312,100617327632498),(314,950361788171845811),(315,819754100241612915),(316,8560329705974331482318),(322,16644522042),(323,1058472919313989746),(324,517972786523103285),(334,517972787932479526),(353,8783244030076981202545581972733975),(360,1121525514999611506),(362,303),(370,960671695881713977011655163933),(371,33),(372,247606446115881701997610811420),(375,103915124400186),(378,75264635367604908268863694),(385,1053969321498902735),(387,5821299173574772849331399951622170),(395,2434136767347830231678982132613144),(401,62129386946608),(403,136902956515442),(406,12027664488512367419398),(407,12027736552154121953286),(408,12027736550504451858438),(414,9187537018878160076914),(417,136904298438801),(419,7583793184),(420,569518312461471699435135221875),(421,1035947225669755014),(422,39881505382408465625774246879419432991),(426,1085485721589457035),(427,7464223873909382567507512227364898),(429,927789357228875799),(430,544997683829014560),(431,26599578134303431016497166),(433,120410953367702),(434,71032915284528047613993099),(436,53198934889708114599313542),(439,15637487750),(440,8634116677871190278351),(445,123698749366295),(447,12175256455500821782538),(448,12175328513094859710474),(449,12175328519691929477130),(453,1747458235386396716),(461,15100788769),(464,1058472919582457970),(465,113813212414094),(467,614091105900292572028834799814),(468,7564079388915934544008),(470,2213875027614258954266),(472,8301854575166589493271),(473,8486484177386846404808),(475,936857584748593167),(478,1504246261309063238),(479,1504246261309063182),(480,1504246261309030414),(482,124258908258418),(493,123314603015258981840576578),(496,1116979574979878942),(500,1288077324264357913),(501,8302003222002040750194),(512,517972787932512298),(514,1121520013012082833),(515,503677388429974213412066381604505008832546),(517,123709487816849),(518,1121528812393848946),(519,968389382498607239),(521,1558308699096408138),(522,8080642278820318175346),(524,9664077848),(526,856725237389638850569405161502),(529,916177787583101432530488442964),(530,12470512453668838203410),(532,118211795902578),(534,120410819158130),(536,117112149532786),(537,120410953375858),(539,118211661160562),(540,120410684416114),(541,15435874359),(543,8080637785666051260531),(544,981901281160478835),(547,112443752355270242096021554),(549,69823546729544850863652978),(552,1121516168143847539),(554,1121528813870301360),(556,8670987648569691291786),(561,1540279456911474758),(562,1540279456911474710),(563,97863179329587),(564,573055446647536724749984978595671617896482),(567,2271899778879121177442568313651206),(575,594280738954618910552342609952),(581,9150548910051005030415),(582,8855473083908315029601),(584,8707921675711564857458),(593,9187564036628304756881),(596,123157785034785),(599,136903291977842),(600,136903627735209),(601,190221619118106),(602,1558295504352788506),(604,1193225992035504769351963476334033625973735442),(606,968387732626915470),(608,15101288648),(609,8671010166567827783815),(618,1058466322848489614),(623,463901001410404369),(625,2454456318477612327340725481234461),(626,12322888965331752706065),(627,1080925486911315991),(628,3579028655864109285398),(629,1932092074401251350),(630,7017998479299016757760075512365062),(631,10470162465),(632,4243233078744013463607),(633,8296213655892576140887563882840074),(634,102265050841121),(636,136903627735221),(637,8486470661086043594866),(638,193520556769312),(639,193520556703776),(640,75264524642104469267742834),(641,8671010164368401842290),(642,63779392602162),(643,43432857034778),(644,1062978720179241074),(648,194620672491619),(649,194621209395299),(650,10551929453568162258970),(651,129208120270962),(652,15705358563),(653,15436898419),(654,15705333875),(667,124807925784691),(669,16443154546),(676,134155586650226),(678,2028404386284037923462673126735878),(679,13282196226605859799080),(685,9187564045973415370897),(686,199018785882147),(687,24181431311140196295327758),(688,9187496485382807429234),(689,8855486620552029077654),(690,9150670557827942711496),(695,166033839407118),(698,8892398125847945208020),(702,129207784546474),(707,269902968788123804504984715298),(708,134155586912370),(716,1121528812594897041),(717,1121528264315601077),(719,134154512908402),(720,1657386792527921232),(721,1657386792527921200),(722,1657386792527724592),(723,1657386792259289136),(724,72846451650959024357851345),(725,1085497266461343889),(728,70729761325728686972256298),(729,8892393620597304860721),(732,136349911810081),(733,1080966175620202557),(735,75264635322574959376261330),(737,75264524637605818181296335),(739,134705409843314),(740,104580127014837963555684380),(741,1121520016166207521),(742,842271545871089778),(743,16712114290),(744,16443416690),(745,136905641074802),(749,1117024664621293736),(750,1666466566462398514),(751,17594266599438),(752,986406529451376754),(753,16644292638),(755,3579078226249758539802),(758,136355884990579),(760,1085484072322023622),(761,8523382166934332252302),(762,206716307021912),(765,136904768585927),(767,123314123386405015691821122),(771,120409006276666),(772,4169401030715082153998),(774,981902925864427635),(775,8043753311868605218931),(776,544997684231667760),(777,9187564043225643262066),(778,124259244089458),(779,508960090113040416),(780,175929444237344),(781,1058473471284658290),(782,14351864145614343323654),(783,12987016787981637378080),(784,14499438098204019736582),(785,14647012050793696149510),(786,14315123789751604543522),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(790,3449143),(791,3481969),(792,1010270902122921203043815292947),(793,3547451),(794,420),(795,3186959),(796,424),(797,986403230782185611),(798,32438948806682),(799,1121525511442636914),(801,126458267345102),(802,359),(803,3514653),(804,16107044919),(805,3383583),(809,3514655),(810,17594266632214),(811,708163969013848120573620240416),(812,14647165183078376472610),(813,14794739135668052885538),(814,3187043),(815,3187015),(816,968387729405624455),(817,50180425894264476946820392258879422498),(819,11031603344631304355874),(821,14905446625006609326090),(822,124523824041332732282142752),(823,8338874179505261527154),(824,56628540162062),(825,100066162319390),(826,4169432579003291844622),(827,282280554095039643588122443794),(830,15101272279),(831,3547447),(832,716158662482206859),(834,3383611),(835,3416379),(836,14362001441),(837,1080990366620844071),(838,1612345298024710199),(839,13208332681419566997559),(840,80273610948675),(842,136904835915933),(844,3547457),(845,114363102060679),(846,4026925088),(847,1040450275608494287),(848,3318087),(849,14942313105852063088706),(850,15052993570294320398402),(851,3318091),(853,80273610948709),(854,2068998919981883390543564107759622),(855,711649014735487006),(856,3187019),(858,1035908187906162790),(859,262466865186225991416331493382),(860,3383631),(861,3481935),(862,3514703),(864,517946946456313882),(866,12507189738243388162054),(867,136354474958935),(869,3449175),(870,517973337956999210),(871,3514711),(872,1085492317383893107),(873,132505379938449),(874,136351924568119),(875,3357676734178849406990),(877,15168348274),(878,3514715),(879,1085494517682487497),(880,9187564045424532250829),(882,542278793642921171429886263318),(884,508966138030972960),(885,1080944184179867760),(887,810742502202245148),(888,549957784193497929607120731413282958934050),(890,16175014064),(891,104576031409769848825667615),(892,3449191),(893,3481959),(894,114363102503110),(898,128657893703713),(899,2973999),(901,123314123386399516724035609),(902,32438814507037),(903,463919145969901590),(906,119310971953294),(908,1116972981198831736),(910,1639370192847331371),(911,124259109585010),(912,1062978718636040331),(914,1589833896957722674),(915,3416435),(916,1062978720179503218),(917,8523377665534265466995),(918,8855473046524315656291),(919,1053922586415644778),(923,136904768676044),(926,1040449725315760270),(927,3579060201952221806617),(928,136904701649097),(929,136354475982937),(930,136351925583930),(931,1035947773277192231),(932,986407080079966322),(933,9003029041347177382002),(934,972895729294139506),(935,136903694655602),(936,14161633480),(945,132506252337312),(952,1058470171944542347),(957,80273610948632),(962,9187519000082476769395),(973,98968060395688),(978,1085494517682217105),(985,2028436574840827119644608366379039),(988,8855405529915917942896),(1000,1666451723256750181),(1005,837749804301860922),(1006,74962256311735308865028210),(1008,927840490828922958),(1009,1010267275345448851108805279782),(1010,123709488226454),(1012,981864992377716826),(1014,29922832695026112912244742),(1015,1117025214175772877),(1019,124259378307186),(1021,8080646800015688802418),(1023,23879015370781403396653070),(1025,70730683825120790760251596),(1029,117659958239255),(1036,413),(1040,9150593984536695742522),(1047,3357573164031870754841),(1056,132506923270320),(1065,1085496718316085297),(1067,1121528813467205789),(1068,416),(1069,1080950781652107279),(1070,1360130521396756497),(1071,136351656935452),(1073,11879669798),(1074,8855419042361449373723),(1080,1040445326866129038),(1086,70730646958599258543751206),(1091,8670987641972487307402),(1095,1504245711217672223),(1098,1771058585456223633425),(1100,1044962122311057585),(1103,9187460451637516640371),(1104,4868332949771883721548032964214798),(1105,1639370194860736556),(1106,196819561537603),(1107,196819561537571),(1108,1777873),(1109,113813010628689),(1110,113813011112078),(1111,1058472920589443186),(1112,8523364152535823220878),(1113,9150621011627119288416),(1114,1035930179346415677),(1115,1117024664016519257),(1116,10551947470165694996502),(1117,708176663915671796788658708502),(1118,770202407363797126),(1119,1058459725644046478),(1120,8264979067335235330075),(1122,71032472508611135775236211),(1123,1585320401054597151),(1124,13872496542763753201752),(1125,1085494518957400233),(1126,6510215200),(1127,53332220182560),(1128,8855148803293056737310),(1129,113254932422687),(1130,10551947481162623221791),(1131,74962256293718162583183475),(1132,972895730972352647),(1134,977397681265098894),(1135,1771076599854733148174),(1136,116562259992721),(1137,954876934080757899),(1138,3547423),(1140,1360143716006101034),(1142,71032730740470033236230158),(1143,8597218685024632193230),(1144,27505239328229385457360910),(1145,70730646877534465519370282),(1146,981834202628743191),(1147,114363101405199),(1148,10551947470165694996494),(1149,911196410293036462894704099358),(1150,8634058125577939419334),(1152,1360145915297792014),(1153,14161240179),(1154,123155906691105),(1155,63779392733266),(1156,136904365719666),(1157,1013423728900579470),(1158,118211527385238),(1159,16375980203),(1160,1072086299601816092997629239310),(1161,132506923630800),(1163,1099002568590942322),(1165,1121530463808848073),(1166,1058470171944542378),(1167,3514721),(1168,436897546393485344),(1169,517946396431958042),(1170,1121528814138654798),(1171,199027308986435),(1172,113260301500449),(1173,1117025211356913779),(1174,75264524583556574600618160),(1175,409860003831472142),(1176,3221569574),(1177,1008886590141939808),(1178,8634112177563386011744),(1179,15101206735),(1180,123709555335328),(1181,1040449725382910154),(1182,123709756678351),(1183,1843400),(1184,3481903),(1185,136905573966035),(1186,255045873673483131460744527882),(1187,12482723895),(1189,202317723697232),(1190,43432857034774),(1191,56628540211214),(1192,3547439),(1193,986406530122899655),(1195,136354475720800),(1196,14315123807345938333762),(1197,16711876722),(1198,13825065015),(1199,6510280736),(1200,132506722181320),(1201,136905036890226),(1202,1117022462577901683),(1203,542281209391555010140188172302),(1205,3416411),(1206,4219253764885110406635521900691482),(1207,1115127104275570395223909618900013957127421958),(1208,129206643695786),(1209,16712007794),(1211,136904768684146),(1212,2914918868503589281814),(1213,428),(1215,1080987070233444441),(1216,7674777888648294695046),(1217,1085494518420791410),(1218,48384350666774),(1219,32989308665882),(1220,13208413754460270542886),(1221,75264229273503114548084790),(1222,8633787858466026315806),(1223,1040455772025569414),(1224,131955220398129),(1225,1080987069696835665),(1227,972895731307503763),(1228,132505111175335),(1229,38884462676264129894350790795062362126),(1230,8486340030308973068315),(1232,1794261),(1233,72543814295617704243101838),(1234,129206173802669),(1235,1040445877024571527),(1236,3449203),(1237,8634058125027579117706),(1238,1121520016166199441),(1239,1013428127685329041),(1240,12322933991431280402446),(1241,264949393987766173110248816646),(1242,1121528809910419486),(1243,1360145915297710094),(1244,1080977170736357464),(1245,136355146186807),(1246,9003020034147788226716),(1247,136903694917746),(1248,1630433370859987042),(1249,986406526230118514),(1250,2031671),(1251,9150666050926625734753),(1252,986402131404865678),(1253,136350045495326),(1254,132505379938511),(1255,129207784136843),(1256,1058466322848465038),(1257,129207784038539),(1258,14630469687),(1259,14315218391732058390562),(1260,13577348635934461796369),(1261,8892389103253648261258),(1262,132506923581610),(1263,1121528813870030962),(1264,936862535235281035),(1265,15033876576),(1266,1585333595798167584),(1268,1794248),(1269,3481963),(1271,3416427),(1272,1085481323139809415),(1273,72846488553444473883279498),(1274,58827899101234),(1276,15033565217),(1277,1058466323049865370),(1278,16107307057),(1279,1085481323139833991),(1280,128649974259743),(1281,8634085146068742004762),(1282,8486470663288824971398),(1283,1013428127551529110),(1284,124257364779122),(1285,114363102093451),(1286,123709756743895),(1287,8080624250677711913074),(1288,118211594559638),(1289,968388282987135177),(1290,118211594494102),(1291,123709622509772),(1293,136904298930380),(1294,1080992565912018987),(1295,123160000446497),(1296,409871001766641678),(1297,136904768684149),(1298,16711876713),(1299,136903694622889),(1300,136904365981810),(1301,123709286916303),(1302,1855545175393804320),(1303,1121528809977520273),(1304,15033679905),(1305,968361341193633816),(1306,539769061058762446553242501160),(1307,247607957051781775102520213519),(1308,16711393394),(1309,963886330949066886),(1310,986407080079573106),(1311,571996912696964135681015406706),(1312,1058472918307479666),(1313,1058466322915647686),(1314,124257096343666),(1315,819734300642762767),(1316,120410617782426),(1317,10551929440923711389721),(1318,2028466291749516060052333485178886),(1319,102266796187706),(1320,1121520564311597170),(1321,6107578394),(1322,117659959279639),(1323,8338910223695174844530),(1324,127007620407462),(1325,86446239810705903323439126),(1326,7505387856700126030729720984199195),(1328,1121528813870252208),(1329,1121525515335155826),(1330,69823436044572410126647410),(1331,3579078225698459222047),(1332,175925887369248),(1333,9150666047630171045977),(1334,1040449725517127830),(1335,235851351736394),(1337,129207784661197),(1338,129207784562893),(1339,436899196801646618),(1340,409860003831472150),(1341,972895731106373811),(1342,508960090045538329),(1343,86446239720617418101612558),(1344,32989308600346),(1345,1121524965713928361),(1346,4169432588351288246304),(1347,3579078221848289452046),(1348,932356186828890247),(1349,16616688732435513717128867459444711430),(1350,6368958896100904029209861864898600),(1351,8486466158589753508040),(1352,1657386792527863887),(1353,136905574064343),(1354,124807254859944),(1356,15906537672),(1357,13208413754460270772294),(1358,136904701575337),(1359,1121523315976364201),(1360,74055229829061571216269427),(1361,968390482009923719),(1362,1040455772629557383),(1363,8523413693781327339702),(1364,129758143275051),(1365,11585037213481465954335),(1366,8671005660219488985293),(1367,1558295503815794719),(1368,8080642265625910141042),(1370,981897982156300423),(1371,1612416766616289350),(1372,8043708259925788049435),(1373,409868250168680467),(1374,1017933924591100018),(1375,1040450275608510671),(1376,1121528814205984976),(1377,136355548889143),(1379,67707889516604968001077280),(1380,15033663521),(1382,1017931725836279922),(1383,1121528813870252237),(1384,53331615801361),(1385,118211795632242),(1386,136355549462640),(1387,29319698112917294823981070),(1388,9150670557277918281843),(1389,8043748803866770071667),(1390,1008919576832638991),(1391,1080977170870697999),(1393,269902968788146322503121567778),(1394,1585320400450592800),(1395,12618036865563303231567),(1396,119856431841329),(1397,118211594018951),(1398,8855473096552094556231),(1399,901329760518984575619112189995),(1400,10551803352778528759833),(1401,63228026216474),(1402,1638557),(1403,136354476007629),(1404,33853944681719847509622818),(1405,1013424279260496014),(1406,9187496482084272898162),(1408,1085494518957662409),(1410,1121520566458835058),(1411,1558295504352665631),(1412,1121523315976626377),(1413,132506990485703),(1415,11807033199946923212832),(1416,981904029939548275),(1417,1044962121573015718),(1418,1121520566325100658),(1419,9150670557827942645841),(1420,168229171781655),(1421,222108463186019),(1422,1085496717980950733),(1423,9150593985088197378198),(1424,1843405),(1425,13318999609771288756258),(1426,132506923376816),(1427,8892371093253520957623),(1428,132505849700559),(1429,127008761258150),(1430,826978101976098343806891646990),(1431,1062978719844090062),(1432,1121495274805854322),(1433,1040450275608019079),(1434,1117015863494377505),(1435,58827831918618),(1436,132506923507913),(1437,8855274878243026100282),(1438,66195551420748845068066905),(1439,972895730502393991),(1440,968374535332282392),(1441,463914196288331787),(1442,136355146809450),(1443,8043618172539943247899),(1444,3689646071011162185745),(1445,66526963695648),(1446,927827290380279867),(1447,14698479773),(1448,1040450275608092807),(1449,972895730300870791),(1450,136903560626290),(1451,58827899101210),(1452,13651113095329265180691),(1453,1044962122311057576),(1454,16712106073),(1455,1085496718383489169),(1456,12618090908207934595091),(1457,1085496717980852429),(1458,1414189110893436978),(1459,136903762043084),(1460,1121523315976560841),(1461,1040450275608289415),(1462,1058472920589369458),(1463,136905372786904),(1464,136129065463146919049809389030130734678022),(1465,16712007861),(1466,130869909619354619324129297),(1467,136905372663977),(1468,1085496717980942542),(1469,8043618185727237677083),(1470,15975961310915394265102),(1471,986406525491798130),(1472,10552618535650922717215),(1473,544988887064903712),(1474,71032915262005098922950770),(1475,981871590654828571),(1476,136903627784393),(1477,1008925627905630408),(1478,69521277926230652866912298),(1479,136903896277207),(1481,819742003734659211),(1482,9150593986729276547159),(1483,1044962122311327951),(1484,8486479672687237652682),(1485,1058462474557808840),(1486,1058470170803519626),(1487,65894058065284569856688170),(1488,16711876821),(1489,136903694844104),(1490,136905641001160),(1491,136904835915995),(1492,70730646787462470421659686),(1493,911196412728069753011326812190),(1494,896339319089276680710371368990),(1495,10469974044),(1496,53330273763357),(1497,117276946786431952537042978),(1498,6368958896100940945218756199923752),(1499,108203325485551235583762470),(1500,14564286664),(1501,1058460275534053515),(1502,886435798775119776134854410298),(1503,1008908577018429472),(1504,9187564043225576104141),(1505,1058460275534569670),(1506,1085485721589465289),(1507,16644784218),(1508,132506923507916),(1509,1338782651207984607975840436797446),(1510,28723388447),(1511,11437373171306787553299),(1512,9187564043226314367183),(1513,120906233092572646318964786),(1514,517972784979566618),(1515,8560329700476840362167),(1516,343),(1517,9150666051479267909830),(1518,1414162721406165018),(1519,196819494387753),(1520,100067437764751),(1521,517963990832963606),(1522,136905574113449),(1523,14563418144),(1524,936862535436583047),(1525,12214255649),(1526,5903674262249538740366),(1527,12322934001327489499150),(1528,72542264228618128427761696),(1529,12281397278),(1530,134155586125907),(1531,16711950553),(1532,1085487371528036553),(1533,78617229123606),(1534,265729972281516046),(1535,16711876789),(1536,136905574121681),(1537,136904298856608),(1538,85214298890262),(1539,8523368653384993456151),(1540,708172432675303145588157923360),(1543,972895730905047175),(1544,2150183023526277184971203076702218),(1545,8043600130098720235574),(1546,1121528813064659058),(1547,1747451634491203618),(1548,122407096840658888262115334),(1549,15101132957),(1550,8634112156672665083962),(1551,1819509228529131554),(1552,819754099772031030),(1554,8634112154473641828406),(1555,66526963752992),(1557,11142315362309506523184),(1558,71032730812578762820239498),(1562,432),(1563,1932087675817869326),(1564,1040451924674601159),(1565,8892339564757392293904),(1567,963886329338454150),(1568,127008291545287),(1569,123159999938588),(1571,335),(1572,968388282986668167),(1573,986406529988247702),(1575,86446239720610821031845910),(1577,287),(1579,120410348306460),(1580,986401573326790715),(1582,986406526565662867),(1583,100065357152390),(1585,1040455773166624934),(1586,819735405792378905),(1587,128107534688406),(1588,14362787926),(1589,127008760782983),(1592,1040450275608436886),(1593,1878064273109434418),(1595,1085496718383448252),(1596,166037463367722),(1597,12765556771658043711519),(1598,1008919576832491553),(1599,16712081633),(1601,136904298848416),(1602,127008694198471),(1603,8855364996965891448886),(1604,122407096840658888262115343),(1606,1049465171377447046),(1607,104576326557677776622018591),(1609,129758144315435),(1610,113260302041103),(1613,12617969311018801094687),(1614,7600896314770914394139),(1615,8855274911783164182555),(1617,1585329197751590944),(1618,136905573933257),(1620,837768498281513018),(1622,616566986015657720641381187614),(1626,119861130453138),(1627,129207784399021),(1628,136905574056150),(1629,1085481322938507406),(1630,1117012560865607769),(1633,132506923630768),(1635,86447051521488347441324063),(1640,123709286916241),(1642,13577348635934797389872),(1643,1657391190910009447),(1644,1121528814205984944),(1645,1121528812863619241),(1647,1121528812259319953),(1649,134156593750204),(1651,9187460452737296728210),(1652,1630362445917470779),(1653,136905372664009),(1655,1062978719843827884),(1656,1013428127618662560),(1657,927841589400092687),(1660,1085496716772851885),(1661,13208386729564038815782),(1662,1058466322848104590),(1663,13208337187767973437495),(1664,981899631557959818),(1665,1040450275608486038),(1666,36271648864101102147436578),(1668,1116991675178483832),(1669,8671005660219421343883),(1672,13355924648408021327914),(1676,963879732268687506),(1677,124806650757288),(1679,10551929466762301792281),(1681,1012654900665982928595003260938),(1682,118211594518678),(1683,2040021),(1684,16711819465),(1685,1080950781651591198),(1686,120410617364555),(1688,1053965468711075873),(1689,1053941280395296874),(1692,75264155635160452833616006),(1693,9187564043226314096808),(1696,8265123242997524987979),(1698,1053944579600334891),(1699,123314123386405014953541657),(1700,1008905284121591904),(1701,554660008236503447424340181128),(1704,963872585442344983),(1705,1035926881885814886),(1708,1117019163639873575),(1709,1085495067438088337),(1713,12322888959833657655327),(1714,411077715929231053555777610326019267510278),(1715,136354139668508),(1719,222109200908327),(1721,1008919572671356943),(1724,126454441230369),(1725,1504246261309030431),(1729,1080950782457413665),(1730,10551803340134145040398),(1731,91284894117785883143143462),(1732,114363102445583),(1734,129206509478058),(1735,1040445877024596103),(1738,1058466322915647623),(1739,1085487920612253835),(1740,117570471193471488694116358),(1745,117570471175457090184601610),(1747,1085466478256726161),(1748,117658348609675),(1752,891425031574052344718489354278),(1753,136904701575369),(1755,1085491219214500000),(1758,1121520016166224029),(1761,503637843795665278203456558679590902759458),(1763,1085497268072161446),(1764,14942159955973921456143),(1766,132506923434160),(1767,11584825526706189361181),(1770,2031775),(1772,1058470171944542394),(1776,299614436646806670544692674594),(1778,900823841806647468),(1780,1085497268072161425),(1781,1639371844329496620),(1783,936862535235256395),(1784,8855419025868774957083),(1786,166029477363753),(1787,2312459644815663563120083932020767),(1788,8523382168583599734931),(1791,11142108172536653242382),(1792,136351656951838),(1793,1121528813870317781),(1794,1121528813870252205),(1796,3948013091777675517969),(1797,1117021362931564587),(1798,1085494517749383337),(1799,85771571437601),(1801,13208332681419566997542),(1802,136353267761230),(1803,12765628834200420605963),(1804,282280554095039643588122443799),(1805,1080962878159519856),(1807,111829881506892948957519927),(1808,6125540270295956658547411164413986),(1809,122407096840672632358789126),(1811,1080925489058799639),(1812,98967926169768),(1814,13208386729564038815799),(1816,166033839439910),(1817,927843788423381007),(1818,1080992565912535083),(1819,8782530966338483356790588807725070),(1820,66526963753040),(1822,1116958684124274711),(1824,1013428674085757073),(1825,1116994968679555130),(1827,1950076232918024206),(1830,1085496717980680364),(1831,284753715345052498618726211606),(1832,8671005666816961405067),(1834,1058466323519627465),(1835,1022435325195247754),(1836,1058466323519627468),(1838,8523373161384681005198),(1841,74961481197161656525832312),(1845,1080981565830078553),(1848,1058460275534078091),(1850,1080925489729904671),(1851,12765664862997775466522),(1852,5829828728713110102049),(1853,75264524642109967430238414),(1855,92487031332919954129707026),(1856,203417369329699),(1859,12483239994),(1860,9150670554528199868616),(1862,1085496712611577990),(1863,9150670554527864299720),(1864,1085462078800461854),(1865,1085496717980704954),(1866,9150638968851158327395),(1867,1292583126337929242),(1869,119860593516682),(1870,16644685902),(1872,1008926173902356513),(1873,15032655903),(1878,9663946783),(1879,131956428636193),(1883,8855419053355559501905),(1884,708169410360627974136431861792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1464093c33913d1 0x2ac01987490126 0x1324068831e8067 0x24e28b8b1d0b16) (w 0x27a42e78b391235 0x34637a85fc8157 0x203c23e8beb12bd 0xa0c17442118422)) (q (w 0x18640c1821503b6 0x1bb434c83dd1522 0x9ce30f86e70c5e 0x203a14dc10115ad) (w 0xba65f5880917e2 0x2b6a19cc2df1b85 0x90426f436d81da 0x1e473c89328727))) (q (q (w 0x234446643c3920a 0x61c02684270be2 0x150454243df8eae 0x17c43e788d112ee) (w 0x11c41ef84510852 0x8f4357804d08da 0x7343e98757030e 0xa40788029015e)) (q (w 0xa461f43df815e 0xd9455085fc87df 0x1abc5a082b50fa6 0xf7c01483ef08da) (w 0x150433a4365815e 0x2f445cb81b90f9e 0xd9428e440398c6 0x2d0415a87d30806)))) (q (q (q (w 0x1abc026893b07a6 0x8f41ef802907de 0x256c02f80af0eae 0x11b45a082b50fa6) (w 0x1441f0404d87de 0x2f6423243658d5e 0x31c6d4836507bf 0xd963e180af0822)) (q (w 0x1f1452984db170d 0x104417b8a0f0f7a 0xf861b2846d181e 0xf84307838f0791) (w 0x303c35784711456 0x113c057836508da 0xfbe47089e087c3 0x100e1aa88e30be1))) (q (q (w 0x1f4a22bc95b138d 0x1a7c1b3897706ba 0x11041f788d108ae 0x1f1c1c4838f063e) (w 0x100c3e783e11462 0x11b460786af089e 0xe261b28471015e 0xf843e3804d07a1)) (q (w 0x1361b284710712 0xf8603c88e10795 0x1abc2278389009a 0xd942368c0f08e2) (w 0xf4c2d2404d815e 0x28ac5188bfa86cb 0x113c02683c9018e 0x45c74b438987a2))))) (q (q (q (q (w 0x1d943af8c4f07df 0xdcc008838f05ee 0x115e03085de8807 0xe240c084110806) (w 0x2bc026846d181e 0xfbc45c4403818e 0xf3c22788e087df 0x177a24bc40300f2)) (q (w 0x109c47084bb9b12 0xbdc3ed83ef0fd2 0x100c24b877b02d6 0x11b4607838906e6) (w 0x1340578411018e 0x122c1fc87428713 0x177c31a86cb08ca 0x14417b869b006a))) (q (q (w 0x2bc20880c701e2 0x28c2026c389009a 0x13602680f18736 0x34621c4c4eb12f5) (w 0x136057804d08e2 0x1d743b58e2d0ed9 0x90612088948807 0x3ba079c04d01e5)) (q (w 0x10a402680af1546 0x5c4120448b81e6 0x1f143b2886f0e8e 0x241423f8ac714f2) (w 0x32dc00442419c02 0x904504825103d2 0x2a54305447f85a2 0x171c2b9825103d2)))) (q (q (q (w 0x31c4bb847f0482 0xbc14380230916 0xc7c1b389cd07a2 0x10a423880290746) (w 0x2bc02680ef11b2 0x183a0f4c0f308da 0x11b423881e9089e 0x1b7425a41e981e6)) (q (w 0x5346958baa8483 0x1bb437388e50c5e 0x13440b188a109fe 0x15ec52c85810372) (w 0x1dc4025863b0a36 0xf4c4e8805f071a 0x6942bf404b9486 0x17c4470804b0342))) (q (q (w 0x27441c68a430052 0x31c0f48433084e 0x12e0798471015e 0x1abc4998e790299) (w 0x2bc063805f0052 0x11c44bd865307a2 0x28943e9416381e6 0x1f2c4ec832303d3)) (q (w 0x1f1c3e788d11a56 0x288c3b942518eae 0x143c5db8541120e 0x1be41c9876d0806) (w 0x5321b3c1c10c6a 0x1dbc43d885b02e2 0x21dc0b884568727 0x291c2ef41718ed6)))))) (q (q (q (q (q (w 0xe4c0b8836717d6 0x25ec38d865304a2 0x141f080ff1032 0x104406385f102c6) (w 0x109c238846d009a 0x12c07984330a3a 0xa44d54163896e 0x58c23880af0d5e)) (q (w 0x1345c9804b01e6 0x2bc5c94171815e 0x2a240774251809a 0x183c18e80af072e) (w 0x3cc0b1846d08e2 0x2bc5c9804d0096 0x17c4d54367809a 0x11c406389050bbe))) (q (q (w 0x9440b8804b02c6 0x31c25d439381e6 0xe4c470817108e2 0x5c607983670852) (w 0xe5c1d4802301dd 0x11c402680af0796 0x2384025825102c6 0x3cc1b384290726)) (q (w 0xf0a011c17102be 0x5c405780230052 0xa402680ee8047 0xfc43a84029815e) (w 0x11c401483cf07a2 0xbec011c02301e6 0x2bc25b8cb48053 0x2bc6328a328097)))) (q (q (q (w 0x13601180e90052 0x50405784511609 0x502077c0290a32 0x14742e38a65194a) (w 0xa4077869f01fe 0x134040846d01d2 0x1341c783910046 0x11c451d404b8096)) (q (w 0x19c2018c0290062 0x56c1e8404d83ea 0x8e011804b0062 0x80a018c4410041) (w 0xb8c172404b96c6 0x42c08489f50c3a 0x6ec0df8bd504c2 0x29c362842481df))) (q (q (w 0xc943878389088a 0x177c32a803b00de 0x4262668b5481e7 0x201a085c46b0695) (w 0xa943c0415b85ee 0x5c6623888e82c7 0xc2c101c1f504dd 0xb8e40e8251861e)) (q (w 0x340a172c4870f01 0x2d9c1b3cabf0046 0x2db21e1cbc10727 0x31ea1e5c51716c6) (w 0x5c21f0c30d0616 0x20cc0b8c30b0612 0xc34184838887e3 0x284406384e88807))))) (q (q (q (q (w 0x2cc42ac8972884b 0x3042176c2ed05d6 0x145c6ec44418416 0x27a472a87fa888b) (w 0x83610683e088a3 0x207222bc4d10f41 0x118a128c25105ee 0x11c6186830917b2)) (q (w 0x1efa0adc16302b5 0x2ec422b447f85f6 0x20742628839047e 0x111441e445782b6) (w 0xb94231448b85c6 0x115e22b883e85cb 0x282c3df83d30849 0x1784707810105f6))) (q (q (w 0xd546cb838f169e 0x131441c8163100e 0x1ffa212c43308ae 0xc2c184810100e6) (w 0x131441c87bf02e6 0x270c0638978892f 0xc243df8173092e 0x20cc26288390616)) (q (w 0x3ac5584425884a 0x3ae0b18807084a 0x11f440e812d0f41 0x1d3420a812f024a) (w 0x131441c8163100e 0x133c099412d88ae 0x3b44e182f71a4a 0x10cc0b188070d22)))) (q (q (q (w 0x201c17d812d01d6 0xbec40340eb82c6 0x121423840ed82c6 0x131441c80eb106a) (w 0x2ddc3a78d1a825b 0x122c5cc8dd919f2 0x20f4419840d071a 0x1efc07582e302e2)) (q (w 0x201c17b845701da 0x3ae096884302c6 0x29044ee8e291b99 0x1efa096c5171196) (w 0x58c40382fb041a 0x3ac41b815b103a 0xc3c639885881d7 0x20d2099c0eb061a))) (q (q (w 0x56e186830905ca 0x20da106c2e11b9d 0xf8441e88331bb2 0xbdc40e82e302e2) (w 0x3ac28d885912d6 0x58c40380ed0f7e 0x1b2c129815a85c7 0x46c06386d900be)) (q (w 0xc3418583ef07c2 0x20e407687bf02e6 0x14dc14f411b85c6 0x201c075805f13a2) (w 0x17c441f415b82c6 0x2d3c30c84cb066a 0x36140a587a1057a 0x194c12a869902b6))))))) (q (q (q (q (q (q (w 0x5cc5e68133186a 0xb8c41c80ed0f7e 0x4ce08d8837071a 0x31c0148c0513f5) (w 0x3b43df81730266 0x20dc41c8163100e 0x46c41b8dd90236 0x3b43df83f1103a)) (q (w 0xa60b1880705ee 0x58c40382511079 0x5c423f40298052 0x2372076c163100e) (w 0x46e19f83670932 0x1b3c23180fb0f01 0xc34184840312f6 0x210c15a878081f7))) (q (q (w 0x3ec41a8367093e 0x4ce01480ed1066 0x16bc2c08913124d 0x17e20adc02907ee) (w 0x20fc54d8843093e 0x1be4452854102b6 0x241c31a89ef0baa 0xc34187830910b2)) (q (w 0x4cc41d80eb0052 0xa407688328053 0xa407d88348053 0x28ac2e985da8053) (w 0x15f42c78395134e 0xb4c3cd821d0a12 0x16241e2866f051a 0x1c002861b03c2)))) (q (q (q (w 0xa1c0e4851718d6 0x3b628b86da81d7 0xff42ba88630b69 0x140c18f87dd0afa) (w 0x6e407580ed087a 0x1400385170c36 0x72428b82d1050e 0x145c4c740eb850e)) (q (w 0x10c458a40ed81d6 0x28ac2d485db01f7 0x7840cf8395079e 0x145c14c83c48267) (w 0xa6438f415b850e 0x58e07682870a2e 0x56c0b181ff0879 0xa1c28b857d16da))) (q (q (w 0x8720adc00b01da 0x145c0ad8053148a 0x3b4143861b03c2 0x2d1c36b8bc680a7) (w 0xbec0af84db008a 0xf1402f84111272 0x2e7413883950266 0x159c18c82f7033e)) (q (w 0x186c0f0851717b6 0x14c14380ed01d6 0xa643a883c4808b 0x78428b8557067a) (w 0x1142d4812c80a7 0x186c143851700a6 0x843a5404581da 0x145c64286db0c0a))))) (q (q (q (q (w 0xcd45cd4053808a 0x134c394849101d7 0x52a022c04500a6 0x348a029c069022a) (w 0x2d72076c0290192 0x4562828be30baa 0x2112099c6d30b69 0x27a20adc78307d2)) (q (w 0x58e11981b91b8e 0x257a0b8c3fb1891 0x2a0c4b941c9892a 0x3946fc41e18ac2) (w 0x94600380ff03ff 0x84c11f823b15f1 0x28f45398b6c8533 0x2db463842d38a2e))) (q (q (w 0xe1c01042e3863e 0xb8c16985910e52 0xc2169c5170c2a 0x22bc72e847b0866) (w 0x1c599834518d6 0x10a423b40318a2e 0x1a4c30c8ad485c7 0x204448842e59032)) (q (w 0x1cc1198197052a 0x18e44a08c35129a 0x1ac30e43098052 0x1f3a035c02900e2) (w 0x31c129407185f2 0x6245f6430b98d2 0x1c2c158862a861b 0x5ac038430f8052)))) (q (q (q (w 0x32240a440718f22 0x1ab219ec029029a 0x120c01d81110032 0x2f8c2ef86550712) (w 0x1fc21f0c0290836 0xfbe0cb819d1c26 0x2c4a07bc48501ed 0xd1414343f198ce)) (q (w 0x9b2017c031005e 0x8a46c2403185ee 0x25ec05c8a810ca6 0x16ec3d8882d0f9e) (w 0x4bc08080b99b06 0x1952094c1250252 0x1ee4625428781ba 0x29a40eb8bb487fb))) (q (q (w 0x21ea201c6990c66 0x1f3c6c1816d098e 0x2b42578ac2881b 0x109621c81291386) (w 0x205c2128e6b12bd 0x3aba212c4c510f6 0x10962128431898a 0x257a206c40d0f21)) (q (w 0x131443d843d94d6 0x9c40948415095e 0x103220ac439084a 0x1036212841505f6) (w 0xeee4c283bb119d 0x21ea20ac0dd0bbd 0x10961e98a2b09fe 0x109443d81870edd)))))) (q (q (q (q (q (w 0xcd45218a2b07ea 0x1ec2212c42f13d2 0x25044db80ef09a2 0x17c21288930c72) (w 0x22143fc84b71392 0xa4206882d0252 0x1474003898e81df 0x12fc1e3840d13f6)) (q (w 0xbdc41644578252 0x115c29f81b9136e 0x224c25f805f078e 0x27ec31c89410a3a) (w 0x31e21e3c40d0252 0xc7c2f98b2b13fa 0x38d431c89410992 0x103428e8a49078e))) (q (q (w 0x115e09489fb05ee 0x22342878e3504dd 0x103409489fb1126 0x12fc1b982f708ae) (w 0x38e443d44578252 0xf3c44d83d31456 0x27a418d833516d2 0x3bc1288861078e)) (q (w 0x103428e88190dc6 0x1094286872481df 0x3bc4fd84590822 0x20b413081290016) (w 0x2df461a40ef881a 0x94617c87cf10b6 0x3742ef88f70711 0xbe43e780710822)))) (q (q (q (w 0x10d4430842f11c2 0x1c612882f7102e 0x1a2c22c8e351261 0x205c4fe80ef0a36) (w 0x1034038800b05f6 0x240218dc85b04a3 0x21216ac89305aa 0x27f416a8cfd04a2)) (q (w 0x20b4094800b000e 0x24c2128c31b00e2 0x18e44a089b7146e 0x6e414f42d58052) (w 0x26c17d87cf05aa 0x2d405788850ff2 0x104444982891c6a 0x2be2068071105a))) (q (q (w 0x984077872d0b89 0x216439380af102e 0x1c441684111126 0x30e428d40af881a) (w 0x238405784591486 0x2c217807104a2 0x2be22b8071881a 0x9844fa84d10b75)) (q (w 0x224c20680af102e 0x20b4094807113f6 0x4a462540718062 0x218468f8790815f) (w 0x1f3c4a680c7015e 0x1c4428897b0ca6 0x1f3a057c43105f2 0x2bc21a88611702))))) (q (q (q (q (w 0x1c4428897b0ca6 0x5ac4a640af85f2 0x224a05ac791019e 0x2d442840ef8a1e) (w 0x1c63e7807110c2 0xff205ac3d51199 0x1c421a81290016 0x226c5c48b4e8253)) (q (w 0x1e4457887b10556 0x205c4bd86530f9e 0x10d4057882d0252 0xc1471b407180e2) (w 0xa40af815d00be 0x9b417d8070815f 0x4a617d826c80e3 0x2d22128c2ad061d))) (q (q (w 0x37c432a42ab8052 0x1c409487cf09b6 0xdec09484db1b06 0x1f3a187c1290f9e) (w 0x37c432a81291c4e 0x136c6c180710f9e 0x135c678431b8252 0xc6c33e886086f7)) (q (w 0x37c4529886e878f 0x1c409487cf09b6 0x2c3dc84770822 0xc3c40b831b10c2) (w 0x2bbc688430f878e 0x9c4257431b86f2 0x2b4c58f43c7886e 0x9c421b80e5078e)))) (q (q (q (w 0x1b8c27e43c7861e 0x25fc1f483d58c96 0x5cc3c883c710c2 0xc3c43d81290f9e) (w 0x1b8c4bf84fc878f 0x218443d85150c96 0x205c187887b1cea 0xfa609487cf078e)) (q (w 0x139c0a4c3d50291 0x4a43e7830f10f6 0x1f3c73a83c7102e 0x22dc187887b0252) (w 0x2b425743d5861e 0xfa421b847d08ee 0x3340a440ad87aa 0x205c056879102da))) (q (q (w 0x21ec09487cf078e 0xa44d940ad861e 0x5b601486228293 0x189a001c0290005) (w 0xa431443d58052 0xff601484f287d3 0x2562206c0290d45 0xa435244258052)) (q (w 0x10c6014861c885f 0x306221ac0290c41 0xa44a244578052 0x118e0148d6488b3) (w 0x368a238c0291b91 0xa42a6447f8052 0x122e0148d988907 0x388a248c02909c5)))))))) (q (q (q (q (q (q (q (w 0xa448844958052 0x12660148d46892f 0x38da237c02908dd 0xa425c44b58052) (w 0x12e6014896e896f 0xc5a25dc0290f65 0xa42ff43178052 0xf6e01483da8997)) (q (w 0x2f2058c0290161 0xa418340bd8052 0x133e0148b74860f 0x2f2a26ec0291515) (w 0xa412e44df8052 0x13860148b7084bb 0x2d1a014c02901e5 0x5141d840f3828a))) (q (q (w 0x12362ce848c8763 0x2cda058c1670161 0x1e64155416784ca 0xaaa271c7550f56) (w 0x2ff43af88270fb2 0x8f438644e389c6 0x138c3ab87bd0f2e 0x37fc53444e38176)) (q (w 0x1a644a8814b09cf 0x13a64bd8c350ca6 0x138a275c38f1391 0x13ac03c82f700be) (w 0x2a02271c2fb09a2 0x22b44f444f3820a 0xe3c27180490a07 0x140e1c7850289c7)))) (q (q (q (w 0x6021a6c34d0f8d 0x14de275808100f2 0x129452a835f1c01 0x12962088c6908fa) (w 0x17c25281910a15 0x1304263853700f2 0x13ac04084e3127a 0x24f4509838f097e)) (q (w 0x18ea0c8c38f0982 0xe3c01183c9121a 0x12fc213895309d6 0xf9c4664427871e) (w 0x1f1a252c75d102e 0x295436386e506be 0x30e4646834b12ee 0x31a40c8853700be))) (q (q (w 0x13ac04084e3000a 0x1044213800b087e 0xd7e1c784bf089e 0x1d5c3e581c10c11) (w 0x1052260c7bb0f9e 0xd3426084a500be 0x17c1af85f10056 0x14dc275808100f2)) (q (w 0x10fc2718c690322 0x12fc22784270016 0x124281402b871e 0x98c14b402b8056) (w 0x1e611e885c8093 0x276a0c8c64519f5 0xd361f6858d0e42 0x168a1afc3bb0bbd))))) (q (q (q (q (w 0x2064498871b0a52 0x54e0a9877e871f 0x1ef21ddc16b0efd 0x2e20a9c81f02a6) (w 0x17545fa40b9993e 0x11621f6c8c915ce 0x27d45ab80a5055e 0xb1402082c6884f)) (q (w 0x261c1498654894b 0x130637684fc897f 0x1ef2271c4310c49 0xc0416244eb82e6) (w 0x140e1308c350c66 0x25ea12ec25d0d99 0xe22294c325186e 0x2bdc72c4537895a))) (q (q (w 0x11f40f4454d86ce 0x206430b83230cda 0xa0c1ac8d0483d3 0x1a4c3718a690c3e) (w 0x1a7432380bc8aab 0x15865e6895f119a 0x159e40f882f0f05 0x13b22bac24b1c19)) (q (w 0x1092276c14b00de 0xefc19883750cbe 0x13fc37186b90782 0x123c472814d0196) (w 0x13fa198c3dd0926 0xf7419883758dda 0x99e15682668663 0xdd21dfc0c907a9)))) (q (q (q (w 0x1cc11f8425892e 0x10c1f4448f87ba 0x38621a80e08927 0x1b7432983d909d9) (w 0x3344a643d992f6 0x13fe24d89be89db 0x1e7a2c6c0890f11 0x120a2c7c75f02ea)) (q (w 0xb1c54081ed03e6 0x1eba0f9cc350c66 0x6a20bac76d02ea 0x10d435442c788e2) (w 0x21c5bf80208907 0x11e4588847a810f 0x25c1d7808e8b4b 0x57c481815c812f))) (q (q (w 0x27e424f8140875f 0x11ec5a883af00f6 0xebe17d80e9068a 0x5642d4c6610041) (w 0xebc1a2847b0866 0xc9c5b3415981d2 0x1ec04180868b5f 0x57c1d7815902ba)) (q (w 0x2d4a041c0e9000a 0x1ec4fc802d141a 0x306c4fc402d8c1a 0x12a45ea8704810f) (w 0x4ec506850a82b3 0x1c002840b135e 0x5d45ea858e8277 0x21c19d85a482eb)))))) (q (q (q (q (q (w 0x22409d81750246 0xbec5f5800702b2 0xb40ae810105f2 0x306a043c15f01d2) (w 0x1c09185a50676 0x5744fc84ef01d2 0x5660af80e9005a 0x169468080a90729)) (q (w 0x56409d8ac90246 0xbe43308087173a 0x57c28d802d02ba 0x20c0748007000a) (w 0x2b240918020805b 0xbe40ae86610276 0xb4074815f00f6 0x3a41f581548107))) (q (q (w 0xdec04189f9005a 0xb60af808313f2 0x602041c4eb1049 0x21e51880bb0816) (w 0x38c62e402d805a 0x15615280548153 0xda09dc8e10799 0xde048809503c6)) (q (w 0x13ba04aca15063d 0xdea0aac22509b6 0x3904377415982be 0x6bc0d681ab02ee) (w 0x2246688997005a 0x8940ac83ff142e 0x285c0c6408982aa 0x566112815507fe)))) (q (q (q (w 0x127450b8059006d 0x57c03b802d0a16 0x8940aa808902b2 0x1e7c0b287bc805b) (w 0x22618086c080b3 0x3617982f10019 0x11ca016c02d010d 0x8e50383330046)) (q (w 0x317a043c27705b1 0x15045af415585f6 0x14342bd852f072a 0x7c726858b0402) (w 0x185c3c841598382 0x180423e89e30f06 0x79404b4165805a 0x5942b181e70962))) (q (q (w 0x169401040978282 0x1be40e085310642 0x30ac3c741758c6a 0x5d429081f305fe) (w 0x404009809702b2 0x254415182a50a4e 0x198431a86f9186a 0x57409182f905f6)) (q (w 0x55403d818901d2 0x566128877c812f 0x20443ea8a8103da 0x5620bac02d1012) (w 0x1f54408817505be 0xb404b880f1012 0x574080866105f6 0x55403d818901d2))))) (q (q (q (q (w 0x57409185a8812f 0x566074807b0312 0x57409183450b4a 0x5d603d818901d2) (w 0x5d44458bd50041 0x6240ae81010246 0x5de074807b0cc2 0x146c0f58c2d1739)) (q (w 0xb4a0c0c0211246 0x5dc0c083450b4a 0x5740808123012e 0x3a403d86610312) (w 0x204a0bbc2f902aa 0x25c17d817702ea 0xde4120409782aa 0xbc208882b12f6))) (q (q (w 0x3a41a285a508f6 0xea41ca402f9046 0xc840138ba9173a 0x7040ac85a50a36) (w 0x201440f802f1052 0x5740808123012e 0x55403d80e90cc2 0x9e17c82fb0312)) (q (w 0x4cc2db8c671531 0x8fc094402f8da6 0x2e7409a8237005e 0x10ac61a89511d36) (w 0xbec27d8a050a36 0x1fc02f80a9000e 0x2bd203dc0e3061a 0x8cc0dc809787e2)))) (q (q (q (w 0x4a461a8951047e 0x2a6071830d00be 0x2a40178be1012d 0x38c18682fb0856) (w 0x25e17c802700f6 0x1746d3828b0285 0x39a017c095005e 0x1b4c53085990496)) (q (w 0x17605f80c1163e 0x17405b8453005d 0x38c23b811f0312 0x278c30b8782805f) (w 0xbc09482e9054a 0x1ec04b847708fa 0x1fc17c82fb005a 0x9e01380e3061a))) (q (q (w 0x1802017c21f006d 0x16b4300405d86de 0x1ee02e808f0122 0x62423688a9005d) (w 0x1a0402b8077000a 0x62403d8dd4805f 0xbc02b8077000a 0xb6c172407b804e)) (q (w 0x48402b802d0186 0x1fe17d81890016 0x2460d9824f06d1 0x1740478a270019) (w 0x1ec04880c300fe 0x1dc0908057005e 0x62401380050016 0x9e56e899a801b))))))) (q (q (q (q (q (q (w 0x24c4273803b08b1 0x30d44a888190d26 0x8fc24b8c34805f 0x7b414882c480af) (w 0x12d403586251766 0xc1415182a10602 0x44432a405d92a2 0x5c00c829c80d7)) (q (w 0x66188837e802f 0x10e020804304dd 0x25da03bc1d71be9 0x143455b407b974e) (w 0x1f9c014886a80ff 0xa5c12a84668053 0x3882047c1c10d1e 0xb7c534409185be))) (q (q (w 0x25e28b8b78812b 0x2a6387895f1091 0x52a05fc8c110cd 0x194c53b8e770d6e) (w 0x29aa060c97b0dba 0x1c437540c39946 0x30e061895e81c7 0xfa2074c82112bd)) (q (w 0x29dc26580d501b6 0x385a08fc95f07c2 0x4864bd811f0dba 0x1f4a091c40d1add) (w 0x12144108b9514ce 0x10c437f4133806a 0x6640cb8234826b 0x5561378b448287)))) (q (q (q (w 0x1bca0acc2390805 0x8ca0aec51307d2 0x22220bac235143a 0xee425941778bea) (w 0x6cc1264181919a 0x2104671821b0bda 0x34220c4c58b1256 0xbc41798a6910a6)) (q (w 0x52a0d5c18905b6 0x6064bd86530302 0x9ec0a4801d1441 0x20ac6548b9f06f2) (w 0x373470685810b2e 0x6b641383b50b6a 0x2d2c11b823b07a6 0x4444138831092e))) (q (q (w 0x141c52d88f9017e 0x50c4bd8653076a 0x6ce61a895100e6 0x1a24041841b160d) (w 0x21644b581b3005a 0xa9c0e241d7828a 0x8ec00d84350cca 0xe0c00e888e8037)) (q (w 0xb0437886a707aa 0x6c4db81c5846a 0x44c087823b0472 0x2d42838a5b09ce) (w 0x219c750882310e6 0x1cc0a181d710d2 0x194c35e869912a2 0x21644bd8c350e4e))))) (q (q (q (q (w 0x75e1da8527028a 0x20320d9cea30365 0x8e454641e3854e 0x1cc0fa84970476) (w 0x30d434381e3051e 0xed404b886d10b2 0x21cc41188690fce 0x75c0d981451d42)) (q (w 0x8dc20481ac8367 0x125c11d81110ebe 0x1cc283894d0556 0x6cc61a87d9104e) (w 0x6b608b85068223 0x6cc0a2839b0222 0x10240c78db68223 0x1e1a0ebc765046e))) (q (q (w 0x75c53f41e582d6 0x1f9c03982ab092e 0x25ec3298c3510d2 0x4460d9811103ca) (w 0x212c2488af50f45 0x21220d9c8550fbe 0x32546f481b3127e 0x162c0a2881f125e)) (q (w 0x1d7c3d282ee8367 0x12443cf82ab0312 0x209441387d91062 0x94c57980348313) (w 0x29e449780c700be 0x6260c481d7822e 0x6cc0c483f702ad 0x6a20abc1110b16)))) (q (q (q (w 0x96c16f84710566 0x18cc5558b5704ca 0x21544278c35125e 0x212c3ef881f1572) (w 0xdc20c4c111028a 0xaac3af80e907f6 0x62441387d9104a 0x30ec1e641b382ae)) (q (w 0x39dc7408373023e 0x94c01a87d10836 0x31c02f806700c2 0x29e4497896b0e4e) (w 0x6cc08b852710b2 0x6ce0ab81890222 0x6240d983f70605 0x25b41e7415782ae))) (q (q (w 0x10a453d8ad28313 0x7960ab80208367 0x79e13484710cf5 0x2cdc5ab80d504fe) (w 0x79401a8a79125e 0x2ae440f87df051e 0x55c04b884f028a 0x25e0888e150222)) (q (w 0x145c1f98e93009d 0x1bf447e404f825a 0x1ea41708b56825b 0x2bd408b8a6710f2) (w 0xc0c096833503cb 0x13c1428983006a 0xd20f9c157012e 0x7cc1fb83f303ca)))))) (q (q (q (q (q (w 0x25c02782851306 0x2840f3404f82ae 0xbf204bca7904fe 0x13e0278157828a) (w 0xf3c0dc805f136d 0x13c5e341e58a7e 0x57c3b18a30809f 0x13c0a2811111a6)) (q (w 0x4461ee835c809f 0x20c40f9c825105a 0xe0455d4201903e 0x384358821b83ea) (w 0x254408f86251c42 0xad415782b305be 0x30d453b806700da 0x8fc02b834714f2))) (q (q (w 0x214442587df10aa 0x45c1478527035a 0x8961578090843f 0x87c120c5071091) (w 0x32f430b421f822e 0x211c43788670497 0x87e0278201043e 0x2332127c04f04d9)) (q (w 0x3854127825187ba 0x87e10f8957043e 0x141c4a6814700ad 0x1f6440f882d049f) (w 0x9de0278269904e 0x2d3464a840b02b5 0x24bc32986990c32 0x45c0a2897b186a)))) (q (q (q (w 0x13c13b81ad10a2 0x3ca160c21f04ef 0xb66423850709b6 0xd210fc21f0582) (w 0x17c0338253023e 0xd9c41042c1818e 0x17c56b42e988fa 0x21fc3b989a307ce)) (q (w 0x125c26042ef88fa 0xb0453c42f1847e 0x45c1da8527125e 0xa140eb821e8583) (w 0x3ae22180ea83af 0xf3c1e68a3510da 0x28b41e983e503ea 0xd7402f82b31c42))) (q (q (w 0xb7c16e8057047e 0x206434c89510c32 0xa3c10f8527186a 0x21cc43487e7050a) (w 0x75c433804f10de 0x51426d80b8843f 0xc3626d87b485e7 0x136c3d3431185c2)) (q (w 0x30d434c861905c2 0x87c0eb833b90de 0x21ca10fc04f050a 0x75e10f81d703c6) (w 0x5ac3bf811715e5 0x1e1c0eb802d0d12 0x21420ebc1d702d6 0x13c0f1c8650a0e))))) (q (q (q (q (w 0xf742aa85a6843f 0x21540d68830868b 0x6b4128882486d3 0x1a9c10d847086e3) (w 0xacc16f81a90cc6 0xd1c11f8067055e 0x24bc61a8a7712a2 0x1f7c40f8ab91092)) (q (w 0x5141b483711096 0x211a10dc28f0a4e 0x86e10d88670496 0x87c10d825112ad) (w 0x86e10f821b1c2a 0x86e10d82d904ee 0xd5c0f585810a11 0x186416f82dd1c42))) (q (q (w 0x192c31789410d26 0x8fc14785270ca2 0x1a1470582c8843f 0xc44125c6190d26) (w 0x1cfc3c84251822e 0x1cf41e880350642 0x2a94375839113a6 0x2b643d80ad0a2e)) (q (w 0x2cdc5ab809703a1 0x1fe443280ad1126 0x25e1478527105a 0x2b641282e912bd) (w 0x10c453b87110e39 0x200443f83571c42 0xb7c141823f1112 0x1c6c61a8951068e)))) (q (q (q (w 0x66416541d19032 0x5dc0c48677149a 0x3dc24283d307ca 0x1b8c61a863314ee) (w 0x138a0c4c8190e72 0x6260c487eb10ea 0xd406a81d10566 0x1b403380c705a6)) (q (w 0x29e414182df00be 0x2b408b8347125e 0x20e8c28f0a4e 0x24c403b82df05ba) (w 0x382c30c8aab047e 0x30d434c89510c66 0xa3c2938889112e 0xd406a81888003))) (q (q (w 0xb7c02f80c704a6 0x19c53c82af0566 0xd1c11f84e900da 0x74405681170002) (w 0xa3c0eb804f012e 0x1fd416340018436 0x168a04bc677166e 0x25c0c4c5210a46)) (q (w 0x1c6c08d803501aa 0xabc15982df00be 0x8fc274881914f2 0xa1408b8251068e) (w 0x13c000804505e6 0x610d828f03ae 0xf3c1e680eb1469 0x17c1e983e307ca))))))))) (q (q (q (q (q (q (q (q (w 0xd7415782b305be 0x21cc1a3823f09d2 0x7d471040eb90de 0xb7c16e823f0237) (w 0x30d434c89510c32 0x3ac128c86d03a3 0x1f9c10d828f0a4e 0x4437882310d2)) (q (w 0xcec43340eb809e 0x13c000882301d6 0x3ae53389568003 0xeec000c0010281) (w 0xe842be8ab48437 0x8c40dc81eb170a 0x1cc61a89510466 0x145c63e887b047e))) (q (q (w 0x5cc0168145008a 0x28040a7892884ef 0x13c10d811704ee 0x75c0a2802d0d12) (w 0x40b587870002 0x86e0a2839a829f 0x75c0a280451461 0xc045ab41d78002)) (q (w 0x51404180bf1a62 0x20e0eb800102e6 0xcd401b8047072d 0x17c485825f079a) (w 0x30d44a8878f1202 0x3ab41fc8d8f047e 0x75c04187910efe 0x51405d815f009e)))) (q (q (q (w 0x60a7800102d6 0x207c4128ad10ebd 0x43c00d81c4806f 0x177c4bd86bd0226) (w 0x8ec61a89510286 0x1da405a85070472 0x8f43b387610ee6 0x1c9c01b8c9509d2)) (q (w 0x12ac293814510b2 0x27a200dc0010ad2 0x400d858b1bd2 0xd1201bc2010037) (w 0xb7c40c80478e36 0x13e44d88010a4e 0x186434b891f1945 0x8fc44d804f0107))) (q (q (w 0x134464f404f9136 0x141c00d8001028a 0xdc00d804f0222 0x28c2eb8b58806f) (w 0x122c218842f0caa 0xb7c39386250c56 0xf8c1f2806d00ce 0xd1c42c82af0566)) (q (w 0x3a72027c35d00ae 0x1fac1274037806e 0x203a0a7c87b10ea 0x53c424416b854e) (w 0x6e00d803702e7 0xde00d80930001 0x125c1b986bf17dd 0x38cc049c23f11da))))) (q (q (q (q (w 0xf743ec8827028a 0x145c4128037105a 0x122c4eb41c58036 0x1ce44a881770286) (w 0x30d406d823b0472 0xd7c28384e91032 0x24a0bbc48500e6 0x2224400889b07ba)) (q (w 0x1854225409380e6 0x75c0bb803483af 0x428b8a7316da 0x71400d85170126) (w 0x1bc25c401b806e 0x177c121824500d2 0x254023406f8976 0xdc0a740478d26))) (q (q (w 0x27ca00dce9d0036 0xac1c6858b1652 0x24e00d8001006f 0x25602f83d30535) (w 0x1ed44e488c51cc5 0x8fc02b8bb100be 0x2004444802b071a 0x443f889b1062)) (q (w 0x22aa0a7c0930036 0x20b402b835d00be 0x23120e2c8270fb2 0x38c21f8d95012a) (w 0x1c6015838d00e2 0xd7427483d304d5 0x12140e28071047e 0x53c1c6854d006a)))) (q (q (q (w 0x1c6000801b0126 0x23143d481251265 0xd1c02f82e11392 0x1fac43a887b00ae) (w 0xe340498071104a 0x1c6000801b0056 0x1112049cc270069 0x6e000801b00e2)) (q (w 0x6c038c4c50001 0x25ec329815a8037 0x8fc3c840958a0e 0xcd41fa83c8824b) (w 0x514518801a829f 0x71426380ba838b 0x6e00d8001028a 0x257c4f48b011041))) (q (q (w 0x2d320e2c51d104a 0x8dc274869d00e6 0x2c042a982790b6e 0x40e2851d13d2) (w 0x328c3d441c58036 0x5142838105193e 0x32745a6856083af 0x212c3ef88490f46)) (q (w 0x51440c86e303ae 0x20920e2c1c50402 0x7120ebc83113ca 0x51450f800109a2) (w 0x98410641c58002 0x8f6418881b0f6a 0x20c408282e10495 0x7ce0f9881e8497)))))) (q (q (q (q (q (w 0x212c3ef804f10a1 0x9ae56e805684bf 0x7961fd8c4103c9 0x200444484cf0ee6) (w 0x30d44a888971062 0x9de00d80010a3a 0xac63181ff033d 0x309c13b419f954a)) (q (w 0x14740e2819f006a 0x1d9a0ffc0010036 0x1fac4a884cf03ca 0x2b40ff887910ea) (w 0x71461a80010a3a 0xa9c10840ad8036 0x2b44ab809306ce 0x242056c1c504ee))) (q (q (w 0x222440088311c16 0x75c01a41e58506 0x71446b88190dc6 0x75e00d851d015a) (w 0x21e43f588750235 0x7940eb82df184e 0x38c11f83470506 0xac293828f154a)) (q (w 0x30d44a880350002 0x14740e280ad11ae 0x134411e41d78036 0x255a0f2cc350c66) (w 0xd40eb81e5184e 0x147400080ad11ae 0x51451881c50036 0x10cc59389e8815b)))) (q (q (q (w 0x75e0828d66838b 0x2cd442a88310a0e 0x29b20ffc001028a 0xac219819f1cae) (w 0x17c38389b6833f 0xdcc1e781b90ae2 0x154c36f83f30a7a 0x16cc274423d866a)) (q (w 0xf2402f85810a6a 0x27bc1fd83cd19d2 0x9bc42c877306e6 0x22242868e0b0556) (w 0x6c44b88311002 0x2af4552871884ef 0x92c6b3429b8056 0x7fc14d82771136))) (q (q (w 0x51459a80ad0002 0xb8425f41ff8036 0x46b3824b820a 0x206c4188145166a) (w 0x71407441ff83fe 0x9de41280ad0002 0x5142198e3312cd 0x8fc24b429b903e)) (q (w 0xd407b86ed00e6 0x9dc41683dd0536 0x209c3ec881f104a 0x9de0ff8001015a) (w 0x71605681c50001 0x327414dcb4d16ad 0x6c0a28177109e 0x9dc0e2803509a2))))) (q (q (q (q (w 0x310a0e2c00103fe 0xb6628382d3820a 0x9dc00081c51092 0x327c1838d84838b) (w 0xf743fc88850f62 0xba60a2807312ce 0x21440fa823f0759 0xba44278c9d169a)) (q (w 0xba621984d1028a 0x7d411f8225068d 0x1f7c427885112a2 0xd40bb8c351096) (w 0x6c000852705d2 0x9dc0ff80ad051e 0x5141354177838a 0x5ca112c8750fd6))) (q (q (w 0x51451881c502ee 0x716153803282ef 0x7fc0bb826b8126 0x310a13bc001015a) (w 0x9dc412880f0496 0x5de75181770002 0x67e000819f0125 0x1ea40fa810517b9)) (q (w 0x461a863309a2 0x67c412801b10f2 0x5de05681ff02ee 0x67e0cb8e310ff1) (w 0x5de0a28a3102ed 0x7fc00080ad04d5 0x7fc0bb816b02ee 0x226a000c0711d46)))) (q (q (q (w 0x22244008855049e 0x50c2458c1680e3 0x219a056c14b09ce 0x141c14d41779406) (w 0x219c6a08e7683ff 0x1fd405887ae84d7 0x1c42058c86d10f2 0xc6c55d80130862)) (q (w 0x2b941bc8053039a 0x20944158805183a 0x208c3ec881f1062 0x25ec32988190dc6) (w 0x21b446a884e84ef 0xd2214dc97b0ca6 0xeca059c08b0166 0xba623b80b3167e))) (q (q (w 0xba443386f71091 0x25ec36e84770822 0x2ce0598a0485d3 0x15942c08b8d11e5) (w 0x1c5888a1503ea 0x11f446783d30166 0x1c05f8176800f 0xa6c52d80c705d2)) (q (w 0x146c5bc897b0ca6 0x2ce099895e800f 0x2fc1354177828a 0x25ec36e829b02ee) (w 0x428d8b79006a 0x602003c001000e 0x2034407880916f6 0x1b744f78277000e))))))) (q (q (q (q (q (q (w 0x146c5bc897b10b2 0x13ca003c59d0002 0x146c56c417785c2 0x724070426b8002) (w 0x25342838043013e 0x734074801308b6 0x20944158805183a 0x3a63ec881f1062)) (q (w 0x8e44db82ff084d 0x13a43d787b50f56 0x1cc4ce81050226 0x254400081450a0e) (w 0x32740ff41c9986a 0x7240ffc145109e 0x1344000826b01d2 0x45c0c04007800e))) (q (q (w 0x132074c97b0dba 0x3a4435886d00e6 0xa3c36a8e151d72 0x40a2897b0ca6) (w 0x92c147885e809b 0x9ac02686d509a2 0x27042b24007800e 0xfec0b889ff151e)) (q (w 0x209c0e682ab0ebe 0x13641588310fb2 0x293a074cbc513d1 0x307442c89ef009a) (w 0x1c0008831104a 0x2aec237404d84d6 0x24bc00a826f0ad6 0x116c18b417194f2)))) (q (q (q (w 0x14b409984e106b2 0x273419088cf0886 0xdf41e683d107a6 0x1be44f7817106e6) (w 0x216453b805f002a 0x24bc53c850f0c6a 0x21cc4488897022e 0x40a288891002)) (q (w 0x2e0c01a41338b3a 0xf341e883d30682 0x144f88e8f072e 0x23e457484e88303) (w 0x194c0c0805f00fa 0x409981cd12f6 0x1f6026826b000e 0xf341fd8e090ecd))) (q (q (w 0x1b7402f8aaf06e6 0x219c43c897b125e 0xf341e98b4a8303 0x29dc4f7817106e6) (w 0x3094083805f10b2 0x1f44068b7b102a 0x40a281810266 0x13413580070b3a)) (q (w 0x18cc1308aaa80fb 0xa9c0994171986a 0x13403e826b000e 0x2fc5ea88788267) (w 0x134135807d0266 0x225c705826e80fb 0xc8400c81d48267 0x5b41e886ff0d66))))) (q (q (q (q (w 0x35402f803f0862 0x75c32a814b01b6 0x16741b980e9006a 0x200444484ab076a) (w 0x18d437c897b0ca6 0x224444b850f0266 0xad43c740198002 0x4c15a80e08267)) (q (w 0x29720c0c45b039a 0x84461284750822 0x17c0a680c70302 0x26844e68953079e) (w 0x25ec3298113021e 0x5362ae86351352 0x3820c0c2230399 0x8340e4c2b504ca))) (q (q (w 0x309413781f90256 0x52c00a805f0302 0x194c22d814d0caa 0x157461a863312f6) (w 0x5364f280348257 0x4cc40c86e30256 0xdcc074814c8257 0xa9c40c86e30256)) (q (w 0x64000885913de 0x1c135804d00fa 0x3a41b982028033 0xd4525878881d3) (w 0x25ec329887901d2 0x1f400c893505a6 0x4003826b009a 0x20b42468744800f)))) (q (q (q (w 0x1c0008831104a 0x2ae408888648033 0x141c12f404d828a 0x1c038804d809a) (w 0x1f475c884880fb 0x1f64bd8653028a 0x271a074c0d50181 0x10c416141118446)) (q (w 0x206c49180d3007a 0x17c07480350222 0x22ec08b892f002a 0x514444880110e6) (w 0xed44bd8653186a 0x7341b6814c8223 0x3782095c8190dc6 0xb9466b82dd05be))) (q (q (w 0x20345bd881714ee 0x1c6c40988110faa 0x4ac15380011032 0xa7a088c0010222) (w 0x6e410785ed051a 0x12f41908989068e 0x18d437c88190e36 0x2bcc01a816b00be)) (q (w 0x21ec4978a79018e 0x219c05f887f10ee 0x1c000807d0222 0x1c200cc0190ad2) (w 0x3a1c03ec51b1bb2 0x44600080070032 0x44c08782ad01c1 0x253456f8507015a)))))) (q (q (q (q (q (w 0x51414781cd0026 0x25ec32988190d26 0x1fe44288c3512a2 0x504056c45b110a) (w 0x206437188510186 0x1f7c02740c38002 0x13e1ae83dd1096 0x1c00c807d0186)) (q (w 0x27a203ec0010222 0x376403e40c389aa 0x1f600080190a36 0x44603e800702e5) (w 0x15fc0f581771885 0x1f44128111071a 0x6600c80010a36 0x1c038804d03e5))) (q (q (w 0x271c1b680b2809b 0x1340008007028a 0x225c0b8881a809b 0x3ac0e4407d90e6) (w 0x29e400b8aab00ce 0x204c3ea880d020e 0x30d43198145102a 0x64026874500fa)) (q (w 0x1d1403e82a70002 0x1162026c019009a 0x19c2c282dd04ca 0x2edc66b83471556) (w 0x21fc43b887b125e 0x219c43c882510ea 0x1be440c871b009a 0x6461a86330c6a)))) (q (q (q (w 0x10f2026c001000e 0x13c0388201015a 0x1c000820100e2 0x774137404f8282) (w 0xabc1598067045a 0x15c66b8bb7068e 0x20ac4168829183a 0x1c6c41387d91062)) (q (w 0x431a86f91032 0xb745ef81dc80fb 0xd1c137856d00ce 0x226c70580570a1e) (w 0x22244008891112e 0x2e2056c6350df2 0x1fc408d40b389a2 0x18f2075c88b1102))) (q (q (w 0x122c218871d04ca 0x148c31586250e2e 0x3ac2a18cd7114e 0x13a451682b300ce) (w 0xd1c11f82dd05be 0x4c03e80ad0166 0x206438d828f138e 0x30d44a886350df2)) (q (w 0x40a2885913de 0x204a009c3b50956 0x19c0ee407d854e 0x2b60de826f05ba) (w 0x3514172805719ae 0x20544088c25176e 0x229c40c83b50e36 0x18d437c807d0a86))))) (q (q (q (q (w 0x79456a82a70002 0x6402780130e8a 0x4e02684ab000e 0x335c0fa80ad068d) (w 0x8941da88190e36 0x21ec1698bb70296 0x20943f5887f10ee 0x12ac009893510f2)) (q (w 0x18d432986f9009a 0x4003801912f6 0x4e22c82d4800f 0x27d4089810f04b6) (w 0x20044448e0b16ae 0x5dc1864019912e 0x13628d89dd03d6 0xaec2b68deb04dd))) (q (q (w 0x18ac38b8735088e 0x18d44d482dd05be 0x7c4109856c809f 0x13c34e801900fb) (w 0x1674400888917be 0x1be444888970a1e 0x27bc418804d0c6a 0x66000800710b2)) (q (w 0x1361a383111061 0x9bc00a803f07a9 0xaf415d86550296 0x6a439a844704ca) (w 0x194c16e82df0c56 0x2b631a89a912f6 0x1c00c804d1135 0x1d4c0c787628033)))) (q (q (q (w 0x1cc03087750f06 0x1c15a82ff09d2 0x136142801905c2 0x4141068265096d) (w 0x2ebc3c7878b0ef2 0xad41578c350c66 0xa1402684db0566 0x1361358019000e)) (q (w 0x33542d3821515c5 0x150c15782b305fe 0x16ec3cc87ab0167 0x44626d8bae820f) (w 0x46e34e82b50249 0xa1408d82e10221 0x1e0268019000e 0x12da00cc5830b41))) (q (q (w 0x19544c380a104b6 0x446721895e809b 0x3cc08884db1049 0x46e60781cc8223) (w 0x4ae08b8cbd12bd 0x1c6c2b480b3068d 0x136c05f41339032 0x3ce07981110256)) (q (w 0x1b8c0e68b3d09f9 0x1c52781119032 0x4ae30380011062 0x5320b5cb3d12bd) (w 0x20643718111038a 0x5342628c42829b 0x75c08280070002 0x46a079c0f30256)))))))) (q (q (q (q (q (q (w 0x209208dc95f08fa 0x31c010811b0fca 0x5146a888310caa 0x3cc00387450caa) (w 0x141c42a411b8002 0x3a344e68a0a829b 0x1d3460781b30116 0x3a22045c34d1792)) (q (w 0x18544e680f90666 0x8c49f40f98a32 0xd340458bc910fe 0x1952011c14d01f2) (w 0x8c045c0351c7a 0x226c55182ee8047 0x103c60784290682 0x3120a6c4f7138e))) (q (q (w 0x2b4c05b859f0a76 0x1c64138843701ca 0x102c6248e71026e 0x514155877307f2) (w 0x53443f88011112 0x1ed205bc02300e2 0xdec3b982e1031e 0x382c49b8e09075a)) (q (w 0x21fc11f80b7112e 0x226c4398071029a 0x12e2011c08b0046 0x12ec03482450486) (w 0x206c417879480d3 0x1c00088730046 0x4a011c11b01e6 0x19c16e82df0142)))) (q (q (q (w 0x52c0fa8b57166e 0x2134427884b0fbe 0x25ec32a85070ca6 0x22e010809480e3) (w 0x6cc7468355063d 0xd345e4874d181e 0x27c458b409581f2 0xeda05bc1cd01ee)) (q (w 0x134c4898e8906c2 0x1592062c76707ee 0xfec48983cf06c2 0x17c2c580b7018a) (w 0x295c6d385b6816f 0xe5c002800b191a 0xfec1d387ef079a 0x2dc28c8a450ea6))) (q (q (w 0x33c0a5816100be 0x25ec32a86e30ca6 0x22c04a80351032 0x8452a4005828a) (w 0x1c0028655028a 0xb8c18f408b8002 0x12f41a683331792 0x17c0458a5501f2)) (q (w 0x195432980c70296 0x40a2800512f6 0x1f7c0594005800e 0x141c30c884d1096) (w 0x1c6c349814515be 0x15a4629814b1032 0x1400080710117 0x1c6079811b0046))))) (q (q (q (q (w 0x194c0a5805f0301 0x8c038809312f6 0x2eea049c0f30002 0xf1c43d86eb07d6) (w 0x21d409940958446 0x25449f88770fd6 0x25602f84bd0666 0x281c18f84d90171)) (q (w 0xacc70c40b790f6 0xd1c59b82dd05be 0x1f94147887910ea 0x25428c8615016e) (w 0x136c0834095818e 0x1e241a3878d05c2 0x206438d8569198e 0x52c04a8035019e))) (q (q (w 0x19540a2897b0ca6 0x25c2918cd6816f 0xb7416f82b301d6 0x331c04bc347047e) (w 0x25401a80d5016e 0x194c4a8814b0126 0x25ec61a86550e36 0x40a2828f1032)) (q (w 0x46c0118005000e 0x160a0807101e6 0x8e5bc807f1225 0x1c62e88be91d11) (w 0xd8a03fc12b0009 0x31c0ad80938866 0x25ec32a85070ca6 0x103c0d1805a812b)))) (q (q (q (w 0x2de55e802b0866 0x2cdc5ab867b1cfd 0x200444b80c588e2 0x194c0a5811101cb) (w 0xd432a80d512f6 0xa3c01b8519016e 0x162403881a281ef 0x13144994071878a)) (q (w 0x1c42168e89066e 0x3dc3a983fb079e 0x33c0a5816100be 0xd44bd86550ca6) (w 0xdc28c8abd016e 0x24a01bc0950056 0x1e5204ac655018e 0x22e32a80cf0116))) (q (q (w 0x12041ed8019085d 0xe41f683e90912 0x21dc45987eb10f2 0x24cc43a884910f6) (w 0x2af44e384c50a32 0x13146b940198a32 0x22c3ca801902d6 0x1b3c40c87390e36)) (q (w 0x25ec329814b002a 0x25401a80d5019e 0x30a00cc655006e 0xa3c072403980be) (w 0x1fe406288928117 0x6401c808b012e 0x52c04a803501aa 0x195438d865312a2)))))) (q (q (q (w 0xdc40c897b186a 0x1c000807f051e 0x2952000c00501e6 0x1c00281450126) (w 0x3cc0008655018e 0x1614380348003 0x35e2003cea30001 0x86c0034019828a)) (q (w 0x34a463b40018002 0x330c11b869d05b6 0x42a880079226 0x30042f486d2806f) (w 0x380c18f40399226 0xeac567407f96ce 0x1fe0008b0900fe 0x932045ce7b16dd))) (q (q (w 0x24e7028a611332 0xdc28e807f0115 0x2dcc07340378002 0x1fe2a88e050aea) (w 0x1b4c13c849b1c05 0x258203fc55100fe 0x15444bb809302d2 0x24e2a885cf1802)) (w 0x4accdb0a01 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,1805962143481282566),(2,7896044163317096505370),(3,1121528814138884128),(4,98967590600839),(6,1008924524702572689),(7,136905372664015),(8,657604719695413264),(9,145657968880994446161649843402404968677386),(11,517972787932028935),(12,126450682568735),(13,1117021915707818015),(15,16174653495),(16,119861197521010),(17,886437914579915671960839577670),(18,136904903033059),(19,4746638510286148668743993016975386),(20,4665493985154719288114523450630166),(21,14698537099),(22,1761313),(23,17115838832783799473094385795219021842),(24,16107659376),(25,986406528108871734),(26,14362820694),(27,72846303955387247126380575),(28,1121528814138884241),(33,58830448975883),(34,1058472921126355058),(35,68457675951880885720917219554778955808),(36,11437499269896189689875),(37,1085496717980836020),(38,19109822904841900322993826641530314778),(39,492748808054210104164257477494990757494818),(40,136903090692231),(41,10551947481160811274251),(42,15032836129),(43,4169414539314941124622),(44,837756402578964513),(45,1017933926738837618),(46,8783060814951904854053788800262162),(49,1288072926217846801),(50,50033080918045),(52,18777373877034661764033056755624828934),(53,409845160357314579),(55,2292159897098957734867316498489366),(56,337600155644457797560260334780218801733746),(59,20267221033),(60,166031557738513),(61,1121523315506872434),(62,13355924648405873598509),(63,9187564043226314293393),(65,508960089508904992),(67,465521978768795551508016021619),(68,517946396431884314),(69,9187564043226314358990),(71,886458763679773548575596142614),(72,50180425894266592825286160888082284578),(73,1121528813869727858),(74,9187564043225643221106),(76,136905573957836),(78,1085482420772519966),(84,67707446420896748088328214),(85,1121528814138777714),(86,163354645944955315847611964280853858877471),(87,71947690556316422744263195372386787346),(88,579423646274939423846635626527),(89,911160443089524823708710445090),(90,53331616178208),(92,1080966175754780784),(93,10604478497),(94,47189622311702688609602414458645487642),(95,8265123232001669980187),(96,1282437144757820672137991676139454007936696326),(104,136905574195376),(112,212942008510136900825406062598),(113,1080984316354281584),(115,9187564043223227007144),(116,1282437144757820672137991676139454007936737286),(117,6125867125758188055375005291511852),(118,15089589791725851959306),(119,8855491060922825105507),(120,1294369),(122,1080963973643952151),(124,614091105900292572029304561778),(125,1121520566324584562),(126,436892599530545169),(127,8523413693780991590534),(132,136903896252530),(133,1035947225468428422),(138,75259875432023019672190998),(143,1282431700738532139905783645206867781380947978),(144,10505736247035809134236324376068172590185231671322),(145,35364769950886800243654695),(146,16106528792),(147,127008291610823),(148,16107430000),(150,1053962173532463302),(154,1625818158386462726),(156,9187564045975429062872),(157,954876934013198478),(159,131952066560054),(160,2031798),(161,20267163662),(164,32342455257716895141478406),(165,1288047087694594062),(167,1040445326933696657),(168,123155973406774),(169,10552465453950287142970),(170,9150639002934877700138),(171,12483739679),(172,8782565638935489725668479438503968),(174,34458297014635613919461382),(176,1288047087694594065),(177,91282791774524551043874830),(178,616566683673594429379335077912),(179,517972784979329043),(182,1787947744971800582),(185,8855446074953256140831),(186,11142914413086481104910),(188,7969961829223347151006),(189,1121523315909525618),(190,136905036882101),(191,6510215197),(193,4169432588351825379360),(194,15033180193),(196,202317723639856),(198,123709554942097),(200,517972787999858726),(202,80273610948643),(207,166042362265635),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,111234457600773039487164461),(212,14905419600110310195234),(213,6490985164274471726193355281817632),(214,409871000759697439),(215,99515601338502),(219,194621209362531),(226,986406528108929138),(227,515045622238861879591110434838),(229,747790745615525802462866235440),(232,279806791407756816896328220704),(238,2211005499581924213504224828604426),(239,9187564045975429071030),(240,9187532514179826393202),(241,72543592885137673183035423),(243,282266651374322586111426314255),(244,391223208147612961846082142238),(253,10994736881380184383498),(254,1085496717980688557),(255,579418204928159521902023671839),(258,136905372663886),(264,119309226369078),(268,10670751777),(270,1058470170803470504),(271,390683207983303278729615870825912221319200),(272,72543223819644666194804872),(279,75264635318065312367788238),(286,596756922039493366207522234410),(288,8265069139323823317018),(291,1657386792527716369),(295,4169414564054086975519),(296,38884340721807665523239063332728356896),(297,1040449725315334286),(302,284758551601791832739608313890),(307,11289668611578869784594),(308,8855364999162297057311),(310,16107618416),(311,58830449360938),(312,100617327632498),(313,2292159902540193942389008269312028),(314,950361788171845811),(324,517972786523103285),(332,490934144315301922),(334,517972787932479526),(341,450378656582459409),(352,314455304582151017653340428168087105437727),(355,247603725516224686324409581583),(360,1121525514999611506),(361,8265127686120791072795),(364,67707926004712517463703583),(370,1117024661197520928),(371,33),(374,1121523313493368946),(376,279804675603050993617276755982),(378,75264635367604908268863694),(385,1053969321498902735),(388,819698566112215071),(389,8523328107241766830103),(391,131956496031856),(397,901329760518984575620118863948),(401,62129386946608),(403,136902956515442),(406,12027664488512367419398),(407,12027736552154121953286),(408,1260130955540001516764852685194593897046810638),(412,4125801216374089959042716460785138797541392418),(414,122414291183437625738649622),(417,136904298438801),(419,7583793184),(421,1035947225669755014),(422,1085496716705767610),(427,7464223873909382567507512227364898),(429,927789357228875799),(430,544997683829014560),(434,1657439569421631536),(435,127008090284239),(439,15637487750),(442,237501021814816),(447,12175256455500821782538),(452,47834259308566),(453,1747458235386396716),(455,4169450606049607680042),(457,1121523315238363340),(461,15100788769),(465,113813212414094),(472,1013409975407730711),(478,1504246261309063238),(479,122404993754203550075928582),(480,1504246261309030414),(481,1121528813870309583),(485,8892389116448593272946),(490,1823976541990764550),(492,19109680920556404512522970366168260634),(495,48384350765078),(496,19109721485375612037220243545558081558),(500,1841990940500246534),(503,1612415116274950179),(510,1012721393541430119660534218762),(512,517972787932512298),(514,1121520013012082833),(515,503677388429974213412066381604505008832546),(521,1558308699096408138),(522,391843406298734606),(524,9664077848),(526,856725237389638850569405161502),(529,916177787583101432530488442964),(530,247617327259896953006798921742),(535,1837523629186318408),(536,1751918947952836614),(537,120410953375858),(538,1769933346462318598),(539,118211661160562),(540,120410684416114),(541,15435874359),(544,2150183024433192946639856491315210),(546,8671010166567828144242),(547,112443752355270242096021554),(552,1058466323385409650),(554,1121528813870301360),(555,14942272545964605792262),(556,31133529438102815655477258),(561,50180385232885341968700090921890496518),(562,1540279456911474710),(564,573055446647536724749984978595671617896482),(568,1823976542863245327),(575,14351814606019314769930),(577,1472695771055865862),(583,34155844189820612941971487),(585,15089774440959975768070),(586,14942272559708702466054),(587,130869909538289826031460366),(588,15052993577442018426905),(593,9187564036628304756881),(594,1414163272303001611),(596,123157785034785),(599,136903291977842),(609,8671010166567827783815),(613,15052993577442018517068),(615,15975330746489054158865),(618,1058466322848489614),(622,2028387050589462625693412484128774),(623,143617366974359995321851920390),(626,12322888965331752706065),(628,265738768441663502),(630,355814609279770649),(632,4243233078744013463607),(634,102265050841121),(636,136903627735221),(638,193520556769312),(639,136903627808882),(641,517946396431958049),(642,63779392602162),(643,43432857034778),(648,194620672491619),(650,10551929453568162258970),(651,129208120270962),(652,15705358563),(653,15436898419),(654,15705333875),(660,463918595677175822),(667,3357699275819103510550),(676,134155586650226),(679,13282196226605859799080),(685,9187564045973415370897),(687,24181431311140196295327758),(691,62266542308819273186017311),(695,166033839407118),(698,1085494517749325969),(707,269902968788123804504984715298),(710,14429192216),(717,1121528264315601077),(721,1657386792527921200),(725,1085497266461343889),(727,1121515618656813170),(728,70729761325728686972256298),(732,136349911810081),(735,75264635322574959376261330),(737,75264524637605818181296335),(740,104580127014837963555684380),(741,1121520016166207521),(742,842271545871089778),(743,16712114290),(750,1666466566462398514),(751,17594266599438),(753,16644292638),(755,3579078226249758539802),(765,136904768585927),(774,981902925864427635),(775,8043753311868605218931),(776,544997684231667760),(777,9187564043225643262066),(778,124259244089458),(780,175929444237344),(786,14315123789751604543522),(789,15089887040847405711394),(790,3449143),(791,3481969),(792,1010270902122921203043815292947),(793,3547451),(794,420),(795,3186959),(796,424),(798,32438948806682),(799,1121525511442636914),(801,126458267345102),(803,3514653),(804,16107044919),(809,3514655),(810,17594266632214),(811,708163969013848120573620240416),(812,14647165183078376472610),(813,14794739135668052885538),(814,3187043),(816,968387729405624455),(819,11031603344631304355874),(821,14905446625006609326090),(824,56628540162062),(825,100066162319390),(831,3547447),(835,3416379),(836,14362001441),(837,1080990366620844071),(838,1612345298024710199),(839,13208332681419566997559),(842,136904835915933),(844,3547457),(846,4026925088),(848,3318087),(853,80273610948709),(855,711649014735487006),(858,1035908187906162790),(861,3481935),(862,3514703),(870,517973337956999210),(871,3514711),(872,1085492317383893107),(873,132505379938449),(874,136351924568119),(878,3514715),(880,9187564045424532250829),(884,508966138030972960),(885,1080944184179867760),(888,549957784193497929607120731413282958934050),(890,16175014064),(892,3449191),(893,3481959),(898,128657893703713),(902,32438814507037),(906,119310971953294),(910,1639370192847331371),(915,3416435),(917,8523377665534265466995),(919,1053922586415644778),(923,136904768676044),(928,136904701649097),(931,1035947773277192231),(933,9003029041347177382002),(945,132506252337312),(962,9187519000082476769395),(1000,1666451723256750181),(1005,837749804301860922),(1008,927840490828922958),(1009,1010267275345448851108805279782),(1012,981864992377716826),(1014,29922832695026112912244742),(1015,1117025214175772877),(1019,124259378307186),(1025,70730683825120790760251596),(1029,117659958239255),(1036,413),(1056,132506923270320),(1067,1121528813467205789),(1068,416),(1074,8855419042361449373723),(1080,1040445326866129038),(1086,70730646958599258543751206),(1091,8670987641972487307402),(1095,1504245711217672223),(1100,1044962122311057585),(1103,9187460451637516640371),(1105,1639370194860736556),(1108,1777873),(1112,8523364152535823220878),(1114,1035930179346415677),(1118,770202407363797126),(1119,1058459725644046478),(1123,1585320401054597151),(1126,6510215200),(1127,53332220182560),(1129,113254932422687),(1130,10551947481162623221791),(1131,74962256293718162583183475),(1135,1771076599854733148174),(1136,116562259992721),(1138,3547423),(1140,1360143716006101034),(1143,8597218685024632193230),(1144,27505239328229385457360910),(1146,981834202628743191),(1148,10551947470165694996494),(1149,911196410293036462894704099358),(1152,1360145915297792014),(1154,123155906691105),(1155,63779392733266),(1156,136904365719666),(1159,16375980203),(1161,132506923630800),(1163,1099002568590942322),(1166,1058470171944542378),(1167,3514721),(1168,436897546393485344),(1170,1121528814138654798),(1174,75264524583556574600618160),(1175,409860003831472142),(1176,3221569574),(1179,15101206735),(1183,1843400),(1184,3481903),(1185,136905573966035),(1187,12482723895),(1189,202317723697232),(1190,43432857034774),(1191,56628540211214),(1192,3547439),(1197,16711876722),(1198,13825065015),(1199,6510280736),(1200,132506722181320),(1201,136905036890226),(1202,1117022462577901683),(1205,3416411),(1208,129206643695786),(1209,16712007794),(1213,428),(1215,1080987070233444441),(1216,7674777888648294695046),(1219,32989308665882),(1221,75264229273503114548084790),(1222,8633787858466026315806),(1224,131955220398129),(1225,1080987069696835665),(1234,129206173802669),(1236,3449203),(1238,1121520016166199441),(1240,12322933991431280402446),(1242,1121528809910419486),(1244,1080977170736357464),(1245,136355146186807),(1246,9003020034147788226716),(1250,2031671),(1253,136350045495326),(1254,132505379938511),(1255,129207784136843),(1258,14630469687),(1262,132506923581610),(1263,1121528813870030962),(1265,15033876576),(1268,1794248),(1269,3481963),(1271,3416427),(1274,58827899101234),(1278,16107307057),(1285,114363102093451),(1293,136904298930380),(1298,16711876713),(1300,136904365981810),(1302,1855545175393804320),(1303,1121528809977520273),(1304,15033679905),(1308,16711393394),(1311,571996912696964135681015406706),(1313,1058466322915647686),(1315,819734300642762767),(1320,1121520564311597170),(1322,117659959279639),(1323,8338910223695174844530),(1325,86446239810705903323439126),(1329,1121525515335155826),(1331,3579078225698459222047),(1332,175925887369248),(1334,1040449725517127830),(1335,235851351736394),(1338,129207784562893),(1340,409860003831472150),(1342,508960090045538329),(1343,86446239720617418101612558),(1344,32989308600346),(1346,4169432588351288246304),(1347,3579078221848289452046),(1353,136905574064343),(1357,13208413754460270772294),(1358,136904701575337),(1359,1121523315976364201),(1363,8523413693781327339702),(1364,129758143275051),(1366,8671005660219488985293),(1372,8043708259925788049435),(1373,409868250168680467),(1374,1017933924591100018),(1376,1121528814205984976),(1377,136355548889143),(1382,1017931725836279922),(1386,136355549462640),(1387,29319698112917294823981070),(1390,1008919576832638991),(1391,1080977170870697999),(1394,1585320400450592800),(1397,118211594018951),(1398,8855473096552094556231),(1402,1638557),(1403,136354476007629),(1404,33853944681719847509622818),(1405,1013424279260496014),(1406,9187496482084272898162),(1412,1121523315976626377),(1413,132506990485703),(1415,11807033199946923212832),(1420,168229171781655),(1421,222108463186019),(1424,1843405),(1425,13318999609771288756258),(1426,132506923376816),(1428,132505849700559),(1430,826978101976098343806891646990),(1431,1062978719844090062),(1432,1121495274805854322),(1435,58827831918618),(1437,8855274878243026100282),(1441,463914196288331787),(1442,136355146809450),(1446,927827290380279867),(1450,136903560626290),(1451,58827899101210),(1453,1044962122311057576),(1456,12618090908207934595091),(1458,1414189110893436978),(1459,136903762043084),(1460,1121523315976560841),(1461,1040450275608289415),(1463,136905372786904),(1467,136905372663977),(1468,1085496717980942542),(1470,15975961310915394265102),(1475,981871590654828571),(1477,1008925627905630408),(1479,136903896277207),(1484,8486479672687237652682),(1486,1058470170803519626),(1488,16711876821),(1489,136903694844104),(1490,136905641001160),(1491,136904835915995),(1492,70730646787462470421659686),(1494,896339319089276680710371368990),(1496,53330273763357),(1499,108203325485551235583762470),(1500,14564286664),(1502,886435798775119776134854410298),(1503,1008908577018429472),(1505,1058460275534569670),(1508,132506923507916),(1511,11437373171306787553299),(1513,120906233092572646318964786),(1514,517972784979566618),(1515,8560329700476840362167),(1519,196819494387753),(1522,136905574113449),(1523,14563418144),(1525,12214255649),(1529,12281397278),(1531,16711950553),(1532,1085487371528036553),(1535,16711876789),(1536,136905574121681),(1537,136904298856608),(1539,8523368653384993456151),(1540,708172432675303145588157923360),(1545,8043600130098720235574),(1546,1121528813064659058),(1550,8634112156672665083962),(1551,1819509228529131554),(1552,819754099772031030),(1554,8634112154473641828406),(1557,11142315362309506523184),(1562,432),(1579,120410348306460),(1580,986401573326790715),(1588,14362787926),(1589,127008760782983),(1599,16712081633),(1601,136904298848416),(1603,8855364996965891448886),(1607,104576326557677776622018591),(1609,129758144315435),(1610,113260302041103),(1613,12617969311018801094687),(1622,616566986015657720641381187614),(1627,129207784399021),(1628,136905574056150),(1629,1085481322938507406),(1633,132506923630768),(1644,1121528814205984944),(1647,1121528812259319953),(1649,134156593750204),(1651,9187460452737296728210),(1652,1630362445917470779),(1653,136905372664009),(1655,1062978719843827884),(1657,927841589400092687),(1662,1058466322848104590),(1663,13208337187767973437495),(1669,8671005660219421343883),(1672,13355924648408021327914),(1679,10551929466762301792281),(1683,2040021),(1684,16711819465),(1686,120410617364555),(1689,1053941280395296874),(1692,75264155635160452833616006),(1693,9187564043226314096808),(1698,1053944579600334891),(1700,1008905284121591904),(1701,554660008236503447424340181128),(1705,1035926881885814886),(1708,1117019163639873575),(1709,1085495067438088337),(1713,12322888959833657655327),(1725,1504246261309030431),(1730,10551803340134145040398),(1731,91284894117785883143143462),(1734,129206509478058),(1752,891425031574052344718489354278),(1753,136904701575369),(1758,1121520016166224029),(1761,503637843795665278203456558679590902759458),(1772,1058470171944542394),(1778,900823841806647468),(1783,936862535235256395),(1784,8855419025868774957083),(1787,2312459644815663563120083932020767),(1792,136351656951838),(1794,1121528813870252205),(1796,3948013091777675517969),(1797,1117021362931564587),(1802,136353267761230),(1805,1080962878159519856),(1807,111829881506892948957519927),(1808,6125540270295956658547411164413986),(1812,98967926169768),(1814,13208386729564038815799),(1816,166033839439910),(1817,927843788423381007),(1818,1080992565912535083),(1827,1950076232918024206),(1830,1085496717980680364),(1831,284753715345052498618726211606),(1832,8671005666816961405067),(1838,8523373161384681005198),(1851,12765664862997775466522),(1856,203417369329699),(1864,1085462078800461854),(1865,1085496717980704954),(1866,9150638968851158327395),(1878,9663946783),(1879,131956428636193),(1883,8855419053355559501905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2537134 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24e00080370125 0x38142ba89df01cd 0x25e0498001006e 0x25c36984530c25) (w 0xde00080370126 0x27f464a832316f9 0x264c0a28541186a 0x24e0008601006e)) (q (w 0x25e4a88143092d 0x212405f80630ecd 0x11f44bd88cf0ca6 0x18e01b89930126) (w 0x21443fc888507b1 0x159a049ceb710ca 0x24e75b809307ba 0xab4315849905e1))) (q (q (w 0x2bd40c940b78562 0x2dc02f8d4b0442 0x1f7c3f08783040e 0x5141ee83e31096) (w 0xdc2ac855707a6 0x18c01b81e30002 0x321c5ff8b6b06de 0x18e00080370126)) (q (w 0x24e32c87130e39 0x1c8c15882ad0b46 0x2b7411f88df092e 0x2ffc6a4858d040e) (w 0x20942ac8541028a 0x21ec05f88750fd6 0x24bc00a8068816f 0x2da034c80f00de)))) (q (q (q (w 0x18c424887b07ae 0x9a2031c0370002 0x1be01a8eb714ce 0x209442488d510cd) (w 0x1be4bd865300de 0xd5a031c03700c6 0x7b415882ad0126 0x8fc32888df0c5e)) (q (w 0x21ec2c688f907ae 0x21d44248867017e 0x24e56e88250fd6 0x18c23e895f02e5) (w 0x18e0008601006e 0x18ac21784170bcd 0xac4156892105be 0x207c3ef8ab90f06))) (q (q (w 0xf8c1f2823f1096 0x3adc0f1814507ba 0x17bc0a2809308fa 0x403180370a4e) (w 0x9ca031c03700de 0x1f64416877f0662 0x183a037c073104e 0x1aec1e083211742)) (q (w 0x2a1c03788d50ca2 0x1be039845b0a4e 0x1f9c434848f10dd 0x8fc542406f80de) (w 0x1be512806f10a2 0x164c1b98c9311e1 0x3524013855f047e 0x212443380bf10f6))))) (q (q (q (q (w 0x2ffc0378add104a 0x2b5a037c145153a 0x24e0a2886515be 0x3b471087170e39) (w 0x1cc03387df0f06 0xa0c10a80971c66 0x60c30c894b0a42 0x2d9c1cc8093047e)) (q (w 0x2544472862f14b6 0x231c37686e70d32 0x2aa2049c47d028a 0x157c11f88f10b22) (w 0x21ec56e8b67004e 0x20944248867017e 0x149c0a2806f0126 0x4840604027851e))) (q (q (w 0x35ec74088471572 0x514467845f08ba 0x18d44d487d10d7a 0x194c52d80d501b6) (w 0x9c0b9803512f6 0x18c46640278a4e 0x2124034886680df 0x1bc41287eb10ea)) (q (w 0xdc031802704da 0x2cec40f40278002 0x84533803480c7 0x1be75b806300d3) (w 0x23546fb821f10f1 0x21d4424886710f6 0xa3c29388250fd6 0x8fc04b83748127)))) (q (q (q (w 0x514413882d1c66 0x1a6034886e816f 0x1f9c4238819008d 0x8fc010803514ce) (w 0x24c03780b700d2 0x12034c5270bde 0x3adc03181170042 0x1a44f188cd190e)) (q (w 0x160008037004e 0x1c442188329111d 0x27bc57280530636 0x2aec37186530d7a) (w 0x20644bd837910b2 0x20a440f8c1d1056 0x13c02640278fb2 0x143c37c89ef17be))) (q (q (w 0x1f7c427863510b2 0x42f7884d1096 0x9c08b8507006f 0x9e28d859d16f2) (w 0xde437c80231055 0x2334294863507a6 0x20a440f8e33064a 0x8401a8a67028a)) (q (w 0x2be2011c005004e 0x2d94674825b016a 0x1a7403e8c350c66 0x21b42878bdf009e) (w 0x208c2ce85ef16f2 0x146c42388690fce 0x27bc43586350df2 0x8c002800110b2)))))) (q (q (q (q (q (w 0xd447a8028804f 0x1162014c8470042 0xa2026c113021e 0x160028023004e) (w 0xb1a011c1ad04d1 0xab406482b105be 0x24bc34987830c32 0x21443ef881914f2)) (q (w 0x1413480231096 0x211c127886e8047 0x1401187e710d2 0x1405f8240800b) (w 0x8dc1e98424800b 0x1f644138cc31226 0x51471980010aa2 0x147458489e88047))) (q (q (w 0x428e808b004f 0x2f9407340238046 0xa64ef85cf182a 0x123a011c0010046) (w 0x20b440f87d9104e 0x2f5a011c0050046 0x35ec463832108fa 0x58a029c6bf0dda)) (q (w 0x8dc1e9805312a2 0x1cc2c58cc31226 0x22a013c551004e 0x14e2a880070a3a) (w 0x9e0008005004e 0x14c031cb8f0409 0x9e0008005004e 0x40028b8f0c01)))) (q (q (q (w 0x14e0008005174e 0x253468f8b2d0f21 0x25ec35e865300e6 0x14e0298027006a) (w 0x20643498c590c31 0x14013805310a2 0x155c4b940238046 0x14011800113d2)) (q (w 0x9e32184a28047 0x358c06d84930995 0x8dc013803512be 0x125c05a809f0ebe) (w 0x38cc283894d0556 0x30d43ec8827028a 0x4414897b0d7a 0x393410b8840804f))) (q (q (w 0x33aa029ce9313ba 0x1a600089e90942 0x13444af87ab0995 0x41408983ef07fa) (w 0x141c05a86530df2 0x1a401a897b0c6a 0x8c002802700e6 0x1e4406584dc804f)) (q (w 0x8fc11d8239110a 0x141c4a6814309d2 0x9a461a895100e6 0x18c0004027804e) (w 0x1a61ad85de80c7 0x11f401b81470151 0x146c000820500a6 0x1a42ce881f109a))))) (q (q (q (q (w 0xde0028063006a 0x13740d483bf0ca9 0x19c15882dd05be 0x15c1a3878300da) (w 0x214440f87df1096 0xde0118027006e 0x10cc2e78b8f05e9 0x173c5c7822e80c7)) (q (w 0x1f6000806f8866 0x294451781e11661 0x207c055851903fe 0x212c15587610002) (w 0x1401b807d0fbe 0x2d32011c023004e 0x403ec3471472 0x9c0118851103e))) (q (q (w 0xb644124023806e 0x1601180051092 0x154401c851d00fd 0x9e00281568047) (w 0x14bc152854102c9 0x1be40cb819d0fe2 0x10143af40378c6a 0xd9c24d88b08073)) (q (w 0x1bb402f8e4680ff 0x11f422984fd1cba 0x10cc53680c706ce 0x24e2ea85048117) (w 0x52a054c19d02b9 0x194c050827f03ce 0x25ec59b8b570caa 0x34c241832c816b)))) (q (q (q (w 0x52205bc0dd01b2 0x98c12c825d0656 0x2ef414b8ba90a8e 0x20a43ec88270382) (w 0x1be4316882b100a 0xf5433540c38c6a 0x19c44a780410412 0x10606980d9028e)) (q (w 0x31670f84951635 0x27a42c58b0b1485 0x12b416540cb9652 0x30d4319825b0512) (w 0x116424a816681b7 0x16141be80db0352 0x204461286cd0ae2 0x6f442c89ef0faa))) (q (q (w 0xe22072c8130386 0x2f3c05480df011e 0x704192868f1686 0x1be461a867f0ad2) (w 0x227c03f408f8c6a 0x242413a8a2880ff 0x1044696826e8153 0x39e31a89a90b8a)) (q (w 0x1a22076caed0d19 0x20468540f3805a 0x3de20d81148103 0x4162868e1f0a2d) (w 0x11f4243836718d1 0x1765e7805c820f 0x18042fe85dd11dd 0x1be03780208223))))))) (q (q (q (q (q (q (w 0x118a089c3ab1559 0xa5c5e7819901be 0xbf208ac1c111d2 0x2d9c5d14117851e) (w 0x1102090c89f0237 0x20a44a788e9007a 0x1fc46e1412b8fb2 0x4ac13082df022a)) (q (w 0x8fc1a382a30506 0x26a461a867f12a2 0x1f4409481158c6a 0x376453a812118d2) (w 0x17bc2b4828f0a36 0x4ce4e286351352 0xd1c16d8a391379 0x13fc09481378b9e))) (q (q (w 0x44c5aa412988a2 0x271408b81330252 0x149428f85c08227 0x1c4c01b86588253) (w 0x148c10a839f1146 0x5942a083230b46 0x8fc40c871b051e 0x33fc42540378506)) (q (w 0x31a408a85211102 0xa941a382a3006e 0x18d437c85ef051e 0x16444b140378c92) (w 0x5361a38b5505b6 0x31a40a680ed1119 0xdc168850d00de 0x1be42b4828f0226)))) (q (q (q (w 0xde02a89c50c6a 0x176345805d10a1 0x286c3af818d0735 0x15dc2c08591048e) (w 0x207c19283bd06e6 0x320c0798829105a 0x1be0af8c0307a6 0xd1c15182a10255)) (q (w 0x2544413882d047e 0x127c08840ed986a 0x17bc147811518d2 0x192431a89a90252) (w 0x45c09980ed04c2 0x3b64e280370ad2 0x206438d806f006d 0x146c4e2897b0d7a))) (q (q (w 0x54218406f81da 0x7044a78bcf052e 0x6640f68dc30c4a 0xa8c15084a5058a) (w 0x4a4079823f0602 0x1fe402e411184c2 0x9840948c830222 0x3b40af80f300de)) (q (w 0xdc2f78569051e 0x26a461a86330cfe 0x256a02ec9c50c6a 0x174037cb211436) (w 0x2ba01bc9c5006e 0x17607980c701ae 0x1ef402c816f0071 0x62c6de403982be))))) (q (q (q (q (w 0x21dc047884880b3 0xed453a8924811f 0x3b61a68924815f 0x44e1da8037138a) (w 0x25ea076c3b501d9 0x456411841b14de 0x4ae01b851b00a5 0xb6c34e823701a1)) (q (w 0xdc2c585cf12c6 0x207a068c12b138a 0xb42099c8290d1e 0x18d437c81330a1a) (w 0x344079828f138a 0x23a099c1130256 0x3440798133030a 0x2712047c1130256))) (q (q (w 0xde047803718fe 0xa8c15082df08d1 0x226c047c3470c6a 0x15a415388011112) (w 0x1b5413080370a4e 0xf5420f85c481a3 0xa5c32e81bf0a22 0x7b402e81a90c4a)) (q (w 0x261c16284a50202 0xa8433f86331352 0x30d431a83010546 0x20c4400888904c2) (w 0x272c06880f3054e 0xdc00d85270ad2 0xa8411c8dc280bb 0x6ac3da8bb10546)))) (q (q (q (w 0x206434985270ad2 0x98431a89a90252 0x1b54153887f1002 0x2c3a068c05d006e) (w 0x1ed45e482e1031a 0xa9c3e981ab09ae 0x34436a88190d26 0x17401b801b051e)) (q (w 0x37c0df829681a3 0x16e415486f08227 0xf54320811d027a 0x6640f6811302da) (w 0xb6c4c382c5094a 0x170420f85d519c6 0x26a409485c5020a 0x30d431a867f0c66))) (q (q (w 0x98407985270ad2 0xdc00d80530a1a 0x6e36a80d100ba 0x28b416f858706ad) (w 0x200440c82e50e36 0xa8444d823f1112 0xa9c418887f0546 0x145c02985270ad2)) (q (w 0x17614780370036 0x174022c4c50089 0x21fa02ec01b006e 0x11402e82a7030a) (w 0x180200dc01b006e 0x29d41c94045974e 0x17a422785be80bb 0x3465b3872b063e)))))) (q (q (q (q (q (w 0x6c01b8be70089 0x2cbc2c8811a808b 0x168a02ec78500ba 0x3d407b411d847e) (w 0x2d6c2a0811d10de 0x3d640c871b051e 0x156407bc5fb0a71 0x3d413089468257)) (q (w 0x33bc2c8812b0b02 0xa3c63480370036 0x155c5d2890e81eb 0x8745ad8579074a) (w 0x3d40da81b10b26 0x6c01b828f00ba 0x2f9c5ff405d808a 0x2d9c395811a81eb))) (q (q (w 0x17546f2860a8237 0x16444a382610b82 0x26a407a811b0632 0x143401b801b0c6a) (w 0x182c5dc89a48237 0x170420885d50b7e 0x251c18c82610b8a 0x46c4d4859301a2)) (q (w 0x143400d80370c6a 0x251c08289d481a3 0x17401b80d118d2 0x18d44d4828f008a) (w 0x21ec130808e808b 0x11441287eb10ea 0xdc2f785270ad2 0x233c4f140458036)))) (q (q (q (w 0x244c1e98b6f08fa 0x6c14780450aa2 0x36ca022c055006e 0x15626b893f1436) (w 0x11601b801b008a 0xd1c15182a10671 0xe402c84f480bb 0x3ec443831e8073)) (q (w 0x298c00d400b8016 0x6e022828f006e 0x1b5201bc0ef1119 0x98c5e940398072) (w 0x5c022c1490cb6 0xa840ba8e310416 0x7042a185470c32 0x30745de882b105a))) (q (q (w 0xa3c3ec88271052 0x30d44a888190d26 0x6c31a89a90df2 0xa9400d878e80b3) (w 0x27d417f8c2a811f 0x13443a340d184c2 0x38c40d481bf092a 0x34444688b50546)) (q (w 0x27d40cf82dd05be 0x4a404781f517aa 0x2544147805904c2 0x16631a89a9186a) (w 0x5242e28281120d 0x37c06b8e3108c2 0x30c0e0868d0a8e 0x30745de882b105a))))) (q (q (q (q (w 0x254414788271052 0x18d44d486f9186a 0xa9c088408f8036 0x30d4319867f1126) (w 0x23c00d86351352 0x140a061c05901e6 0x23c06180d783ea 0x104a02cc05901e6)) (q (w 0x207c411808f86f2 0x20ac2548039098a 0xe64bd86dd01e6 0x224a061c199033d) (w 0x26a4130812900ba 0x30d44a880c30c6a 0x29c049860a80bb 0x6fc01d85810862))) (q (q (w 0x38c4480862506ae 0x206438d823f0546 0x30c31a89a90252 0x2f540fa8c3512a2) (w 0x27d416f82dd05b6 0x41c3c8403b84c2 0x23c437409392be 0x1dbc0068c6909a2)) (q (w 0x1ec4049885100f2 0x27d4170803b10f6 0x27142f7805d03ea 0x30d44a88527051e) (w 0x36130897b0dba 0x1ec201dc2a70075 0xee170803b09b6 0x1e614782e5168a)))) (q (q (q (w 0x17bc02e803b13e9 0x164293800d00f2 0x251c13081170036 0xe600d8039001b) (w 0xee00d80d70e09 0x26a443680c50111 0x131406b80f30c6a 0x19fc13081130076)) (q (w 0xe4079801b186a 0x254402c85270186 0x166a006c00d186a 0xe648480a90516) (w 0xee006801b051e 0x16619f83a30725 0xb6c4b185810dd1 0x28fc553405d8106))) (q (q (w 0x1e61c98367063a 0xa9c4dd823f0395 0x2b0c00d8c3512a2 0x10c24a81dc8107) (w 0xa440db8b3702aa 0xd5c0d486f3037e 0xb7c31580471c62 0x222443f8e0b0542)) (q (w 0xa9c1a38b450546 0x1c6c4a880c3047e 0x6c1478819186a 0x20c2938947001a) (w 0x21ca023c28f15aa 0xfc26880751a22 0x1bcc31b81b70ae2 0xb7416f862b0c4a)))))))) (q (q (q (q (q (q (q (w 0x2d9201fc8011112 0x6ec0df803f0522 0x8fc71881871202 0x7d415385b910fe) (w 0x21644a8863313de 0x149c0008947186a 0x11c382800d0106 0xfe0238eaf0036)) (q (w 0x2d541a382db064d 0x1a741508298808f 0x16041ce896305b6 0x224c71a8ce90ae2) (w 0x25444f780c3008e 0xbf403c8c3510b2 0x1434006828f128e 0x6c01f803b0a32))) (q (q (w 0x17451c87a880eb 0x1e61a3807d05c2 0x1ec268847d1371 0x38d44288d1110de) (w 0x27bc03c889310f6 0x344a3807510b2 0xfc01d85190a1a 0xa4449840758036)) (q (w 0x2d940cd82570532 0x16041ce896305b6 0x9bc31989ef19d2 0x1c140fa8c3510b2) (w 0xfc01d850d00ea 0xfe4a3800d0036 0x1d6257841107bd 0xec28c8bf702f5)))) (q (q (q (w 0x6c4e2803f001a 0xee5f3800e801b 0xfe007847d177d 0xa2c19384f916a9) (w 0x153a03cc9090152 0x8e4474407b9646 0x3074203407d83de 0x1f642f7800d0b3a)) (q (w 0x18d44d486f9104e 0x271461a895100fa 0x20e00d882b1052 0x2262e78be70bf9) (w 0x1152041c9c50106 0x22642ca8a9d16ce 0x23e2a881df1a76 0x23a010c0630041))) (q (q (w 0x20c012c551004a 0x3400d828f104a 0x3443c74063938a 0x1e341528c3512a2) (w 0x18c00d8083854a 0x6c147851900f2 0x6c1478025138a 0x23a012c9c5001a)) (q (w 0x271400d828f0a3a 0x20c4a34063801a 0x31fc00640838036 0x2bf2012c025138a) (w 0x28a42fe844d0212 0x146404180938b9e 0x9401689c50036 0x15444b980630037))))) (q (q (q (q (w 0x3600689c50036 0x6e28e8b6913d1 0x2492012c89f127d 0x36143ba40638dc2) (w 0x3161fb8afa8107 0xbec000c0010bc5 0x2f427e40d18282 0xb845d8810d02fe)) (q (w 0x2f64bd891f0c8e 0x24206bc00d0431 0x30d41a3895105ba 0x74443d4091847e) (w 0x3443a87eb10f2 0xd453e877e81bf 0x1d7c02f88bf0242 0x1ef441282ab00ae))) (q (q (w 0x3443ec8827105a 0x472077c51b1bb2 0x189438885471146 0xb7c03680670862) (w 0x15c04d8a2d05ba 0x21ac43787e9068e 0x30c40c871b191e 0xba07dcc3512a2)) (q (w 0x26c16e82df057e 0x1abc11f83471cee 0x4163e787cb0f8a 0x41464780fb10cd) (w 0x25ac39383730fa2 0xd47288859173a 0xbf40288a750242 0x146c6ec856901a2)))) (q (q (q (w 0x13fc09b40ef81de 0x3ee068814d08a2 0x21ea082c5731731 0x34407780fb0112) (w 0x13540a780848113 0x216015838d13d2 0xe1c6c68d391179 0x1fe042839300fe)) (q (w 0xf84036814701d1 0x1ef4412882300ae 0xed43ec8827105a 0x1ddc647878681d3) (w 0x370c2bd82b106e6 0xd5c0f582bb0b02 0x25443e880c30122 0xb7c4b587270e36))) (q (q (w 0x216440c8c3505ba 0x17bc0068347047e 0xd404285270ad2 0x34417e805100fe) (w 0x1e440678e4e81df 0x3bc3e7886f12fe 0x21403f803501d2 0x15a406882fd00a2)) (q (w 0x295a074c0890a4e 0xe1c1c883930346 0x2da4528800b043a 0x3a428b8445153e) (w 0x34417e80510112 0x22617083468017 0x136c08a80b90b92 0x21645ce896b06e6)))))) (q (q (q (q (q (w 0x2c01280351ca2 0x3a628d8dd901a2 0x3a4068806f0015 0x2e00580d100aa) (w 0x34400585cb1462 0x137c39984468017 0x3a6036806708e2 0xd1c02b87270506)) (q (w 0x30743ed809b10b2 0x17bc00687d9104e 0x34402880e30016 0x17ea077c02b05fa) (w 0xf3c1c2831f06c2 0x4a083c8e10276 0x443b481f50136 0x30c07581070eda))) (q (q (w 0xb7c02f806100ce 0xd1c274895105ba 0x38c11f800d186a 0x132417e802b00a2) (w 0x4607780d10016 0x1ef417084d10f2d 0x14407183470022 0x4601582fd01a2)) (q (w 0x1ac21080a10b89 0x15c393828301d2 0x30744118859068e 0x1f64413882d0f7a) (w 0x2c06885ef001a 0x3041a7832c8027 0x21f4298832310da 0x24c42a381f5057e)))) (q (q (q (w 0x18d437c84590352 0x1b423884350d52 0x206438d818900ce 0x1954064878e8183) (w 0x326132810f166e 0xa0c16f80c101d5 0x3411f834709d2 0x30661a8951076a)) (q (w 0x219403b80ad0591 0x221471a8893006e 0x254406180c90182 0x17bc42c8c350d0e) (w 0x44009800b01a2 0x18ac31884588183 0xb7c0de872706fa 0x24c442c826f0506))) (q (q (w 0x1f3411f81f50d3a 0x1f3c3e5898d0f8a 0x4c06087b70f92 0x4400580d10bde) (w 0xb7416f804c8183 0xd1c0fa80b51262 0x1ad40ca86ab047e 0x2af4071872f0fb6)) (q (w 0x344028800d0056 0x250c09b404d8a32 0x34441685cf1452 0x1fdc5d040c98a32) (w 0x38d4432863c81df 0x242412a80ef026e 0x34402680c90a32 0x136060800b05fa))))) (q (q (q (q (w 0x9c40d1802b026d 0x1343e7890901de 0xbf402885190182 0xf82026c00b01a2) (w 0x27a4411811f028e 0x17c0338059006a 0x209c416882500ae 0x25440618527076a)) (q (w 0x34428e8b69186a 0x6e00d80d08183 0x8fc0c482c104a1 0x206438d8527001a) (w 0x2214160886e8193 0x30406f801b0192 0x30d44a880c30a4e 0x17c02c80468037))) (q (q (w 0x209c4168057008f 0x34461a89510186 0x8fc02384e88183 0xac071404781a2) (w 0x11c44980b510ca 0x2544061801b0182 0x344028800d186a 0x6e17e800b009a)) (q (w 0x11e1388439095d 0x11c0d281a30a91 0x11e2e780510056 0x25cc29a88a90259) (w 0x2d60238a2912b6 0x1f243e781d10f99 0x149c00d87bd0f6e 0x6e005800d009a)))) (q (q (q (w 0x34460489ad0f5d 0x2b2026c01b0016 0x25440fa850f00ee 0x3ac0268077986a) (w 0xb7416f87d10186 0x1c9c329895105c2 0x21644bd8c35068e 0x3400880250026)) (q (w 0x6c00580d10bde 0x6c0688055047e 0x1dbc4d680b88027 0x1bac015886f1c12) (w 0x144416830f1126 0x6c00580d105fa 0x2a4c3a540138026 0x1362e784d30a32))) (q (q (w 0x15602389370606 0x2c17e80d10026 0x149c00840138036 0x1f243db800d0122) (w 0x2c3e681f50f9e 0x1712008c0130f7a 0x106c393845904ca 0x24c42c2837d01b6)) (q (w 0x1b34200803510b2 0x3443e58025131a 0x1f3c11f87c90036 0x1ef400587cd03ea) (w 0x4600980110f8a 0x1f243db85270121 0x7d43e7800d0022 0x4c3de800b0f9a))))))) (q (q (q (q (q (q (w 0xbf4068801b00aa 0x172c518800b8016 0x2bc005c00b01a2 0x2a008c0d10a36) (w 0x21e2009c0d1007e 0x2a00dc47d12be 0x2a0201dc0d10076 0x1fac43b82d300ee)) (q (w 0x6c0fa803b10ea 0x2c00780110bde 0x2c200dc01301a2 0x2fe4009888315ea) (w 0x344005800f0036 0x1dc5ab40118022 0x21d43f58877017e 0x3442f780110076))) (q (q (w 0x3da008c01b0026 0x154406584cd0a3a 0x6e1da80628027 0x3c0098bf912c1) (w 0x34400880138aa2 0x3b400540118016 0x2734096403f81a2 0x146451487f70216)) (q (w 0x1440078047007e 0xfe00580d105fa 0xf2c5b740478022 0x2d45fc8b8a80ab) (w 0xbf401483c3001e 0x344005804700aa 0xec3e340118022 0x170c10240118022)))) (q (q (q (w 0x2602014c013076a 0x286c1a583a3011a 0x3c3b18025125a 0x2c008802907ee) (w 0x4c06882fd00a2 0xfc009c00b01a2 0x1d044b08094804b 0x34400980250aa2)) (q (w 0x2e005801107ee 0x34400585cb1462 0x345f988048017 0xba008c00b028a) (w 0xdcc73b82bf0232 0x48401a8081173a 0x29d436e82dd05be 0x203411f897b0d3a))) (q (q (w 0x3440888171026 0x3764005801101a2 0x4e00582fb0a36 0x1e7407284d11019) (w 0x205411f870d1262 0x9600688171a8a 0x4c01282fb0015 0x3ec09f40118022)) (q (w 0x4e008800b001a 0x1464008803901a1 0x4600582fb0026 0x2ec43ce86950c01) (w 0x8fc40280d10422 0x203c531800d102e 0xbec00880d1001a 0x351404840138016))))) (q (q (q (q (w 0x20143ea8811102e 0x4c0088527001a 0x342008c00b05f6 0x15444b0401381da) (w 0x1e42868519047a 0x3441da82050422 0x3440a8d45100a 0xbec00880138026)) (q (w 0x2243ce40118016 0x96402881709b6 0x44005800d05f6 0x86400582fb0026) (w 0x1eea005c00d0016 0x46005800d004e 0x1f041ee823f03d1 0x2c00287cf0f8e))) (q (q (w 0x289419140058022 0xd7440d8211047e 0x3440b800b190e 0x340a8800505f6) (w 0xd7440d4011800a 0xbec005800d190e 0x1744044013800a 0x4c008800b001a)) (q (w 0x3409f800505f6 0x340028151000a 0x140068024800b 0x4e26280048023) (w 0x9600582690f79 0x2c4fe8c9509d1 0x2d341a34029804a 0xd0c5c380b90a0e)))) (q (q (q (w 0x2c01280050052 0x26c2009c0130002 0x1d5c47d856f0a56 0xb843cb8343192a) (w 0x1f043e7823f068e 0x1aec01280130f96 0x431c862f1282 0x4417d800b000a)) (q (w 0x32541a187748027 0x2c15881d30466 0xa611f86391282 0x16040148dc312c5) (w 0xb7c0fa82bb06ae 0x24416d82dd05c2 0x9406183470312 0x149c002800d047e))) (q (q (w 0x250431785ef0026 0x34431a89a90c72 0x2df2009c01105f6 0x1f3c56f80b90686) (w 0x4c17d800b186a 0x16002801101a2 0x4668f80730105 0x12009ca310009)) (q (w 0x2fac17d80130736 0x1f1a002c00d000a 0x2c013401392be 0x127c1028004804b) (w 0x1cc26d8a7e804f 0x944bd8653004e 0x9e01284c50002 0x195c03483431929)))))) (q (q (q (q (q (w 0x44bd86530016 0x13a41a184188053 0x194c03980111a3e 0x194c0a9802912f6) (w 0x94005800112f6 0x2be2008c027006a 0x13c1bb89f504fa 0x2eb40fa8bdf0ae2)) (q (w 0x14c10387cd131a 0x17bc002859d136a 0x1f043e487b70f7a 0x1bec42c89ef0f96) (w 0x8428d800b0c72 0x1400080110016 0x32b44f4841c804b 0x27451782490ab6))) (q (q (w 0x2c4da81b50b2e 0x1d5c3de8001000a 0xd43e587c109ca 0x18e435d885912d6) (w 0x960058011004a 0x440128c7f0f8d 0x3812012c001000a 0x9400289b5013a)) (q (w 0x28c2008c0110002 0x440af80bb10ae 0xa62000c0050002 0xa6434e4011855e) (w 0x33a40278571073a 0x14c61288151a8a 0x27ac3be82b1055a 0x17bc2ce851b0c72)))) (q (q (q (w 0x20443ea880501ae 0x3400280d10002 0x84400280d116de 0x9600082fb001a) (w 0x1f5440280bd1019 0x342013c00d1022 0xa600280250156 0x3d431f898b000d)) (q (w 0x140068beb0b3a 0x2a2003c0d1004a 0x143448489630516 0x3442d8826f0b02) (w 0x202440a8379004a 0x1c6a2800d0016 0x3440784d1101a 0x30d40ac8bb0800f))) (q (q (w 0x940148d4505c2 0x203c5f58811100a 0x2e00680070f3a 0x2c4078beb004d) (w 0x31fc00680070f3a 0x417d800501a2 0x2002c2b90003 0x1734000400785d6)) (q (w 0x3609880008017 0x7ea012c12f0001 0xbdc0004027800a 0xbe17c80008053) (w 0x201ac2d70001 0xb3c0004039859a 0xfe0028b188077 0x361a023c17d0001))))) (q (q (q (q (w 0x32dc000404f800a 0x14e0fe800080a3 0x202acacd0001 0xc4000406385da) (w 0x604380008063 0x102034c00504cd 0x140744041800a 0x28c61285c4800b)) (q (w 0x224203bc0d30142 0x5432a40799d2a 0x564bd86530296 0x36012800d035d) (w 0x1062ef80410295 0x20611f88e90f19 0x20e000809b08c5 0x204043c1eb045a))) (q (q (w 0xa0c16d82a50546 0x30d424b806d068e 0x62431c89410186 0x20640c871b047e) (w 0xe3c2958b610009 0x8fc40c871b023a 0x22631c89411c62 0x6a422c80d50679)) (q (w 0x25047188089042a 0x19c1a382830c72 0x8fc0c48c35092e 0x73c04388190e36) (w 0x4844068c2118d2 0x202453a8cfd00a2 0x17c03680811026 0x17bc28d8309092e)))) (q (q (q (w 0x1b3c3298c350282 0x30c42c872712f6 0xa0c16d86391282 0x1c6c11f8189068e) (w 0x199c02740879032 0x23a4151804f8416 0x21c3e587bb0382 0x18e44a080c30ad2)) (q (w 0x8fc0c483470506 0x39a043c8190e36 0x195440681eb014a 0x26c03b806b0002) (w 0x2046128815000a 0x30d40a085ef092e 0x250406188590e4e 0xd1c14182db0c72))) (q (q (w 0x206438d823f0312 0x5c0414001810e 0x23a44a782a303d6 0x1f2c3dd87cd0382) (w 0xa0c0c480870002 0xd1c11f80c305b6 0x206431c871b1282 0x1615287768003)) (q (w 0xa8460f84630d39 0x73c06e833d00d6 0x21bc0908e1b18d2 0x1b453a8cfd00a2) (w 0x2504020805f15be 0x146c4bd86390ca6 0x1f3c44287f90282 0x4345888d102e))))))))) (q (q (q (q (q (q (q (w 0x1f4203406b8ad2 0x18e439389410df6 0x1ac01b889310b2 0x1fe44428817111a) (w 0x3c40a085ef0002 0x162c01d89648003 0x1ae000851b13ba 0x1f7a040c2a71ab1)) (q (w 0x14841b9825d07a2 0xa740c8826f0642 0x17c03989bb0a1e 0x14840a440838ce2) (w 0x1dc06c823b0322 0x194c2ef894f0082 0x18d415089a912f6 0x1e420340878332))) (q (q (w 0x1a74153820b1112 0x20c0cc80870452 0x26a431c86fb0b3a 0xa9c44840798c6a) (w 0x1a72040c08100f2 0xe744b282db0022 0x46366826f0b02 0x20e1168227012d)) (q (w 0x176433c80690b81 0xc940a4800301c2 0x177c4048077003a 0x26a411b82291ab6) (w 0x1f54267875d0c6a 0x1504299881503ee 0x2044041852f0a96 0x18e437d8c25186a)))) (q (q (q (w 0x17c65d40699026 0x1a418484971012 0x4404185330642 0x206c40a84cf0eba) (w 0x1f544088813184a 0x18e437d8c350102 0x40358e010023 0xc2411b8b2480d3)) (q (w 0x2de44da892513d2 0x1ae05780530096 0x1db46998cdf109d 0x1f7c2d587588103) (w 0x1b34290825d0b02 0x8dc0408e2d053a 0x19c4474807300c2 0x148420340898382))) (q (q (w 0x2042878e2d00fa 0x664043807300c2 0x17bc2ce81c10112 0x26a431c86fb1282) (w 0x13b43c640618c6a 0x133c3b58cdf109a 0x1843f888811aa6 0xe2a030cc35003e)) (q (w 0x9bc0e1839d0862 0x18e44a082350d9a 0x36c4194813480fb 0x8e403e8227053a) (w 0xc2404f80430476 0x814283894d00e6 0x204c1088c25102a 0x17bc2ce80610faa))))) (q (q (q (q (w 0x3a42030c6390df6 0x1ac03087bb003e 0x428d80690bde 0x194c0a1804080c3) (w 0x10631c894112f6 0x7640fb83e90fc5 0x253c338807701b2 0x14bc31a89a90bbe)) (q (w 0x1a631c86fb0382 0x1ae29781db1b61 0x1cdc634407d8382 0x1bec29883890a82) (w 0x143c03440818c72 0x18e44a081430082 0x7640f7807a8083 0x253a034c94f0ce2))) (q (q (w 0x32ec469407b860a 0x16f404083211d5a 0x1cc238870100fa 0x17bc025807b00be) (w 0xa5c0cd82630282 0x18e431a86fb0c5a 0x2fac06e859d0382 0x428d806101e6)) (q (w 0x1aa025c0610032 0x16744dd850f054e 0xf3c004834a80d7 0xfec66f801f040a) (w 0x1c0475688d300d6 0x1ec02f807308e2 0x70414b819b04c6 0x3cc5f580dd005a)))) (q (q (q (w 0x18d431686390df6 0x184000804b0032 0x26d44e58bea8013 0x241200cc51b00a6) (w 0x17c06283cf07f6 0xc8433982a100d2 0x13c414e83530f82 0x1bec00c87cd1c5a)) (q (w 0x1f243e581c10c72 0x3cc5f580090f6e 0x42ce806102be 0x30c44484628003) (w 0x17ac69380988013 0x40a080470b22 0xa8c0278e308033 0x168a016c23f068e))) (q (q (w 0x17ac2c086030a82 0x1f54059881b008e 0xd4c05b404b9022 0x1c2cd8140809f) (w 0xf4c6f7826e800f 0x2a6c308822d0642 0x17c31c86fb176e 0x400c800680c3)) (q (w 0x1ae0e08930800f 0x1ee31c89410461 0x812024c0d30091 0x82c53440818e2a) (w 0x1c0c03e850f004e 0x1b40b683e90cd2 0x17bc0e0859d0092 0x6d44da803d0332)))))) (q (q (q (q (q (w 0xf603c8e00804f 0x1a4c035894f004e 0x18b431c86fb1032 0x812013c1c10c6a) (w 0x26d402080730dea 0x8dc2ce81b50bde 0x10ec0e08027007a 0x9e00c80070002)) (q (w 0x7dc0f7807708b1 0x250403d82330bbe 0xf631a89a90c72 0xc842b880830539) (w 0xfec1e683cf06e6 0xf402f8cf3148e 0x18e44f58c3504f6 0x30943dd88131022))) (q (q (w 0x74299403d902a 0x1dc02183d508b2 0x25ec32985df0296 0x18d44d486390df6) (w 0x8a412e8532803b 0x8e460f801d0456 0x1eec6128815007a 0x9c3ea88111026)) (q (w 0x1c00c86390df6 0x6173800104f6 0x1e28d803513b9 0xa8c150829508c5) (w 0x223430c823f0033 0x68200ec7f11102 0x484012891d0cc2 0x9628d89cf14ea)))) (q (q (q (w 0xa9c11f82a30011 0x9456a82e50542 0x1a4c00a801d0382 0x31c31c89411032) (w 0x195406e8c6901a6 0x25ec329814b00be 0x1e0c0008101000e 0x4042838655019a)) (q (w 0xa9c74840098002 0xa8401687cf00a6 0x1edc2b486391282 0x243e581c10f92) (w 0x1a0c15b40098a36 0x31a406a80cf07aa 0x206c6108025039e 0xd1c14180b30096))) (q (q (w 0x14402f8067047e 0x194c38d80c70296 0x206432a80151012 0x40428d850712f6) (w 0x1eec40887d50ad2 0x1c40b88130422 0x2da003c0090002 0x26716829d0a8a)) (q (w 0xdc346804f0a5d 0x70431c86fb0ff2 0x38b4027829c802b 0xa7200ec84f0fbe) (w 0x20403c402584ba 0x9e0e0876d07f6 0xf3c05b83fb0eb1 0x38b414e832106a6))))) (q (q (q (q (w 0x70431c86fb004e 0x760e0801c804f 0xb2004c1c10011 0x30c00488830542) (w 0x70400e8027002a 0x33402f80670f1a 0x19540b085070296 0x30d447289510202)) (q (w 0x112004c6350df2 0x26a400b82a703b6 0x7bc31a86f91c5a 0x560e082a1004a) (w 0x8cc11f82a700d1 0x30d44a882a1002a 0x18d437c8e2d06a6 0x1f344c681c1053a))) (q (q (w 0x243e587b70f92 0x111a004c0070002 0x8fc01f828300c2 0x5631a89a9068e) (w 0xe5c4f483370019 0x282c3f783cf079a 0x205c00783fb0022 0x204c1088c25002a)) (q (w 0x20240b0875d102a 0x1ccc33d805f0a0e 0x26a432a807708e2 0x4080814b0c6a) (w 0x1f540038c3511ca 0xd1a000c0090f76 0x212c42889910032 0x31c0698c6904a6)))) (q (q (q (w 0x1b402f86550a2a 0x254406188e500e6 0x6242314007986a 0x1c6c1a382a3047e) (w 0x2661a89511032 0x22006c05911ad 0x1b4024829704fa 0x30d44a880c30cfe)) (q (w 0xdfc19085368013 0x15b41b9839d07a2 0x4642c89ef04de 0x206438d8365038d) (w 0x4415087ec802b 0x19c02f816d0d66 0x8b40a3807300da 0xd4409140118376))) (q (q (w 0x2d8423285050892 0x160c00880a5014e 0x8b40c480150b0a 0x206438d80090456) (w 0x2544061897b0d9e 0x21ea004c147186a 0x466f883e109b6 0x2b545b489e910de)) (q (w 0x149c0068c690012 0x30c039805f0a3a 0x1c0a38c3512a2 0x69c0d440098002) (w 0x315c423400d8e02 0x34238833d0206 0xa9c1a382a30542 0x1c6c039884b10a2))))))) (q (q (q (q (q (q (w 0x254406188e51032 0x3200ac147186a 0x27a4150886d08ae 0xa9c1a382a316d2) (w 0x244498883168a 0x149c0618007002a 0x1c6c036851d0002 0x1e61a89511032)) (q (w 0x2628e808f1389 0x239432a85150615 0x240034015986a 0x31ac07f40078002) (w 0xa844428c1e8013 0x8cc0fb83d5047e 0x177c06c80d3046a 0xa5461a89510286))) (q (q (w 0x220c02b40178bbe 0x25440a180171126 0xa541194017986a 0x1b0c18d84228033) (w 0xc4c18a884b0e22 0x11fc00187ed0a4a 0x8d415081f70292 0x6411c823b052a)) (q (w 0x18d44d480170b3a 0x364069885913de 0x37461a89510286 0x2412940038bbe) (w 0x374634878f0006 0x14742ef80c7019a 0xe0028001000e 0xc840938c13111d)))) (q (q (q (w 0x31c108880b08f2 0x301c40440078bbe 0x25ec2ef86bd000e 0x20543dd82110002) (w 0xe9409d40078006 0x2da42fe85e9063e 0x17c6798a470282 0xc10887bb000e)) (q (w 0x212001c0010a3a 0x253470a40078986 0x20044448dc28013 0xa9c15082931352) (w 0xc2431a82390476 0x242938e150ad2 0x2600180050002 0x34a418f803b12e1))) (q (q (w 0x300412685e90da2 0x336456085510046 0x7c2c58009011e 0x62004c0010006) (w 0x177c4a880cd024a 0x260048005186a 0x257200bc41518d1 0x26002800900e6)) (q (w 0xe4c03f84cd0c19 0xcbc64d401980b2 0x1a84238841f16c2 0x1c6c0618189001a) (w 0xa8c15086cf12a2 0xd1c4bd8c351032 0x52006c06d047e 0x3741da85270022))))) (q (q (q (q (w 0x1c006886f0ff2 0x31a400d801700be 0xc29385ef0032 0x241da80050002) (w 0x1f5402b4005938a 0xdcc07e40079022 0x38a43ae880f0af6 0x8c09c8b77008e)) (q (w 0x1c40b858b19b2 0x844001880919e6 0x1e00080050f76 0x291c45f88711745) (w 0x3c40b805700be 0x1f543dd8211000e 0x400180051022 0x28c4000c0290282))) (q (q (w 0x601780010736 0xe3c182a51011 0xcc3ce80651019 0x1744f1400589b6) (w 0x50400080210062 0x173c65c40078006 0x29544a680028013 0x1e5188007001b)) (q (w 0x463bb82a50f75 0xec44a64007800e 0x1c0018001000a 0x44003839b001a) (w 0x1ba001c02f0052 0x2f0c67340058002 0x10dc4ad88a908d6 0x5e2003c00108a2)))) (q (q (q (w 0x1c25780390b5e 0xa40a080010052 0xdac4b940078006 0x36000844d094e) (w 0xe44b188a90209 0xb444ad800d095e 0xc000802914c6 0x1e0148141000e)) (q (w 0xa400380050281 0xe4c0318326800b 0xa40a040078002 0xc9a003c003000e) (w 0x13409b400d8072 0x185401885cf122e 0x400280070a32 0x21fa003c0290282))) (q (q (w 0xf0c014808b038a 0xd9c23e80130002 0xf0c0028af71006 0xc00383671152) (w 0x141b388a90606 0x11ac09640118006 0x27340078a29171e 0x2a007c0010c2a)) (q (w 0x10cc02d807115d6 0x273400780f90056 0x4428c861500aa 0x140018001000e) (w 0x1e00080088007 0x286c23e800d00e9 0x2954634800702f6 0x50400080290006)))))) (q (w 0x146404940078052 0xc0008007000a 0xbc07880290282 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h28 h32 h55 h59 h61 h76 h95 h96 h97 h110 h114 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4013,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1070 u87 87),Z2053,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z341,Z4141,Z341,Z341⟩,(R u18 Z1297 18),Z2226,Z3582⟩,⟨Z618,(R u32 (R u28 Z1618 28) 32),Z2460,Z3799⟩,⟨(R u32 Z794 32),Z1875,Z2753,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4054,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1114 82),Z2083,Z3319⟩,⟨(R u1 Z420 1),(R u32 (R u28 Z1395 28) 32),Z2257,Z3635⟩,⟨Z646,Z1746,(R u34 (R u18 Z2557 18) 34),Z3831⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1918 34),(R Z2880 u55 55),Z3947⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4097,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u23 Z1192 23),(R Z2115 u97 97),Z3445⟩,⟨Z492,Z1464,(R u110 Z2356 110),Z3691⟩,⟨(R Z695 u46 46),Z1790,Z2647,Z3868⟩,⟨(R u23 Z935 23),(R Z1983 u55 55),(R (R Z2934 u59 59) u61 61),Z3969⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4120,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1248,Z2185,Z3496⟩,⟨Z536,(R u32 Z1503 32),(R u110 Z2377 110),Z3756⟩,⟨Z778,(R u98 Z1828 98),Z2693,Z3906⟩,⟨(R u82 Z1000 82),Z2021,Z2994,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4038,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1077 18),Z2057,(R u126 (R u110 Z3223 110) 126)⟩,⟨⟨Z353,Z4149,Z353,Z353⟩,(R u18 Z1306 18),Z2231,Z3594⟩,⟨Z624,(R u34 (R u1 Z1663 1) 34),(R u110 Z2476 110),Z3805⟩,⟨Z805,Z1882,(R Z2779 u62 62),(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4059,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u23 Z1132 23),Z2093,Z3327⟩,⟨(R u1 Z426 1),(R u28 Z1403 28),(R Z2275 u76 76),Z3644⟩,⟨Z657,Z1765,Z2598,Z3837⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1938 98),Z2897,Z3952⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4105,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1224,(R u34 Z2131 34),Z3458⟩,⟨Z513,(R (R Z1471 u31 31) u61 61),(R u126 (R u110 Z2361 110) 126),Z3718⟩,⟨(R Z747 u31 31),(R Z1795 u97 97),Z2655,Z3882⟩,⟨Z963,(R (R Z2005 u111 111) u119 119),Z2947,Z3973⟩⟩,⟨⟨⟨Z315,Z4125,Z315,Z315⟩,Z1259,(R Z2196 u59 59),Z3521⟩,⟨Z556,(R Z1525 u62 62),(R u63 Z2392 63),Z3762⟩,⟨Z782,(R u98 Z1838 98),Z2700,Z3910⟩,⟨(R Z1021 u92 92),Z2037,(R u126 Z3003 126),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4042,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1088 18),Z2064,(R u63 Z3269 63)⟩,⟨⟨Z401,Z4156,Z401,Z401⟩,(R u28 Z1343 28),Z2240,Z3613⟩,⟨Z631,(R u34 Z1719 34),Z2511,Z3810⟩,⟨(R (R Z824 u76 76) u96 96),Z1894,(R u126 Z2787 126),(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2100,Z3337⟩,⟨(R u65 Z449 65),(R u32 (R u28 Z1411 28) 32),(R (R Z2299 u46 46) u61 61),Z3661⟩,⟨Z664,Z1770,(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨(R u82 Z906 82),(R u110 (R u98 Z1948 98) 110),(R (R Z2907 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4110,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1232 u87 87) u96 96),(R u98 Z2151 98),Z3464⟩,⟨Z522,Z1478,(R u126 (R u110 Z2365 110) 126),Z3724⟩,⟨(R u95 Z753 95),(R u34 Z1801 34),Z2678,Z3886⟩,⟨(R u18 Z971 18),(R (R Z2010 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z3978⟩⟩,⟨⟨⟨(R u23 Z319 23),Z4130,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1277,Z2211,Z3540⟩,⟨(R Z560 u76 76),(R u126 Z1545 126),(R u63 Z2399 63),Z3773⟩,⟨Z786,Z1850,(R (R Z2726 u55 55) u61 61),Z3915⟩,⟨Z1032,Z2042,(R u28 Z3087 28),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4047,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1107 82),Z2074,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z405,Z4162,Z405,Z405⟩,(R u95 Z1378 95),Z2250,Z3619⟩,⟨Z637,(R u98 Z1735 98),(R (R Z2537 u97 97) u114 114),Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,Z2795,Z3941⟩⟩,⟨⟨⟨Z194,Z4085,Z194,Z194⟩,(R u32 (R u23 Z1184 23) 32),Z2109,Z3384⟩,⟨Z471,Z1447,(R u110 Z2309 110),Z3680⟩,⟨Z668,Z1780,(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨Z917,Z1962,(R Z2911 u128 128),Z3962⟩⟩,⟨⟨⟨Z277,Z4115,Z277,Z277⟩,Z1239,(R u110 (R u98 Z2161 98) 110),Z3489⟩,⟨Z529,(R Z1498 u125 125),(R u110 Z2370 110),Z3737⟩,⟨(R u95 Z764 95),(R u34 Z1813 34),Z2682,Z3898⟩,⟨(R u18 Z983 18),Z2016,Z2969,Z3985⟩⟩,⟨⟨⟨Z330,Z4136,Z330,Z330⟩,Z1286,(R (R Z2221 u111 111) u123 123),Z3559⟩,⟨(R u28 Z568 28),(R u127 (R u95 Z1595 95) 127),Z2453,Z3787⟩,⟨Z790,Z1866,(R (R Z2748 u119 119) u125 125),(R Z3920 u76 76)⟩,⟨Z1043,Z2046,(R (R Z3118 u123 123) u128 128),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4014,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1071 u87 87),Z2054,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z344,Z4143,Z344,Z344⟩,(R u28 (R u18 Z1299 18) 28),Z2228,Z3586⟩,⟨Z619,(R u32 Z1620 32),(R Z2461 u46 46),Z3800⟩,⟨Z795,Z1877,Z2756,(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4055,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1115 82),Z2086,Z3321⟩,⟨(R u1 Z421 1),(R u32 (R u28 Z1399 28) 32),Z2261,Z3639⟩,⟨Z648,Z1752,(R u34 (R u18 Z2560 18) 34),Z3832⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),(R Z2881 u55 55),Z3949⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4099,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1197 32),Z2117,Z3451⟩,⟨(R (R Z509 u66 66) u76 76),(R Z1468 u31 31),(R u110 Z2357 110),Z3703⟩,⟨Z718,Z1791,Z2652,Z3875⟩,⟨(R u23 Z936 23),(R Z1984 u55 55),(R (R Z2935 u59 59) u61 61),Z3970⟩⟩,⟨⟨⟨Z309,Z4121,Z309,Z309⟩,Z1251,(R Z2191 u59 59),Z3498⟩,⟨Z551,Z1506,(R u63 Z2385 63),Z3758⟩,⟨Z779,(R u98 Z1829 98),(R Z2696 u114 114),Z3907⟩,⟨(R u82 Z1008 82),Z2025,Z2995,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4039,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1081 18),Z2058,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z378,Z4153,Z378,Z378⟩,(R u82 Z1319 82),Z2233,Z3595⟩,⟨Z626,(R u34 (R u1 Z1666 1) 34),(R (R Z2486 u111 111) u128 128),Z3806⟩,⟨Z807,Z1886,(R u126 Z2781 126),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u23 Z1135 23),Z2094,Z3328⟩,⟨(R u65 Z443 65),(R u28 Z1404 28),Z2276,Z3649⟩,⟨Z659,Z1766,Z2604,Z3839⟩,⟨(R u82 Z901 82),(R u110 (R u98 Z1942 98) 110),Z2898,Z3953⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4106,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1227,(R u34 Z2132 34),Z3460⟩,⟨Z517,(R (R Z1473 u31 31) u61 61),(R u110 Z2362 110),Z3719⟩,⟨(R Z748 u31 31),(R Z1796 u97 97),Z2656,Z3883⟩,⟨(R Z964 u87 87),(R Z2006 u111 111),Z2958,Z3975⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4127,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1265,Z2198,Z3524⟩,⟨Z557,(R u126 Z1533 126),(R u63 Z2394 63),Z3763⟩,⟨(R u32 Z783 32),(R u98 Z1839 98),(R (R Z2721 u55 55) u61 61),Z3912⟩,⟨Z1023,Z2039,(R u126 Z3004 126),Z3999⟩⟩⟩,⟨⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R u18 Z1089 18),Z2065,(R u63 Z3270 63)⟩,⟨⟨Z402,Z4158,Z402,Z402⟩,(R u28 Z1344 28),Z2241,Z3614⟩,⟨Z632,(R u34 Z1724 34),Z2512,Z3813⟩,⟨(R (R Z826 u76 76) u96 96),Z1898,(R u126 Z2788 126),(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4079,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2102,Z3339⟩,⟨(R u65 Z450 65),(R u32 (R u28 Z1412 28) 32),(R (R Z2300 u46 46) u61 61),Z3665⟩,⟨Z665,Z1777,(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨(R u82 Z907 82),(R u110 (R u98 Z1949 98) 110),(R Z2908 u119 119),Z3958⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4111,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1233 u87 87) u96 96),(R u110 (R u98 Z2154 98) 110),Z3465⟩,⟨Z524,(R u95 Z1484 95),(R u126 (R u110 Z2367 110) 126),Z3726⟩,⟨Z755,(R u34 Z1802 34),Z2679,(R Z3895 u76 76)⟩,⟨(R u28 (R u18 Z972 18) 28),Z2011,(R (R Z2964 u123 123) u125 125),Z3979⟩⟩,⟨⟨⟨(R u23 Z320 23),Z4131,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1280,(R (R Z2217 u111 111) u123 123),Z3542⟩,⟨(R Z561 u76 76),(R u126 Z1546 126),(R u63 Z2401 63),Z3774⟩,⟨(R u32 Z787 32),Z1852,Z2732,Z3916⟩,⟨(R u23 Z1037 23),Z2043,(R u28 Z3091 28),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1108 82),Z2076,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z406,Z4163,Z406,Z406⟩,(R u95 Z1379 95),Z2252,Z3620⟩,⟨Z638,(R u98 Z1736 98),(R (R Z2538 u97 97) u114 114),Z3826⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),(R Z2802 u114 114),Z3942⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4091,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 (R u23 Z1187 23) 32),(R Z2111 u97 97),Z3397⟩,⟨Z472,Z1452,(R u110 Z2311 110),Z3684⟩,⟨Z669,Z1781,(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨(R u23 Z922 23),Z1965,Z2912,Z3964⟩⟩,⟨⟨⟨Z287,Z4116,Z287,Z287⟩,Z1242,Z2170,Z3491⟩,⟨Z530,Z1500,(R u126 (R u110 Z2371 110) 126),Z3738⟩,⟨(R u95 Z767 95),Z1824,Z2690,Z3899⟩,⟨(R u28 (R u18 Z985 18) 28),Z2017,(R Z2990 u62 62),Z3986⟩⟩,⟨⟨⟨Z331,Z4137,Z331,Z331⟩,Z1288,(R (R Z2222 u111 111) u123 123),Z3560⟩,⟨(R u28 Z575 28),(R u127 (R u95 Z1598 95) 127),(R Z2456 u46 46),Z3789⟩,⟨(R u32 Z791 32),Z1867,(R (R Z2750 u119 119) u125 125),(R Z3921 u76 76)⟩,⟨Z1048,Z2047,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4034,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1072 u87 87),Z2055,(R u126 (R u110 Z3220 110) 126)⟩,⟨⟨(R Z347 u87 87),Z4145,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u28 (R u18 Z1302 18) 28),Z2229,Z3589⟩,⟨Z621,(R u32 (R u28 Z1623 28) 32),(R u110 Z2472 110),Z3801⟩,⟨(R u32 Z796 32),Z1880,Z2757,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1120 82),Z2089,Z3323⟩,⟨(R u1 Z423 1),(R u32 (R u28 Z1400 28) 32),Z2266,Z3641⟩,⟨Z651,Z1763,(R u34 (R u18 Z2561 18) 34),Z3833⟩,⟨(R u82 (R u65 Z866 65) 82),(R u110 (R u98 Z1936 98) 110),(R Z2883 u55 55),Z3950⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4103,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 Z1200 32),(R u34 Z2119 34),Z3452⟩,⟨(R (R Z511 u66 66) u76 76),(R (R Z1469 u31 31) u61 61),(R u126 (R u110 Z2358 110) 126),Z3706⟩,⟨Z724,Z1792,Z2653,Z3880⟩,⟨Z941,Z1985,(R (R Z2938 u59 59) u61 61),Z3971⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4122,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1254,(R Z2193 u59 59),Z3500⟩,⟨Z554,Z1508,(R u63 Z2388 63),Z3760⟩,⟨(R u32 Z780 32),(R u98 Z1836 98),(R Z2697 u114 114),Z3908⟩,⟨(R u82 Z1009 82),Z2028,(R u126 Z2997 126),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4040,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1083 18),Z2059,(R u63 Z3235 63)⟩,⟨⟨Z387,Z4154,Z387,Z387⟩,(R u82 Z1323 82),Z2235,Z3596⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),Z2488,Z3808⟩,⟨Z812,Z1892,Z2782,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u23 Z1141 23),Z2096,Z3333⟩,⟨(R u65 Z446 65),(R u32 (R u28 Z1406 28) 32),Z2294,Z3651⟩,⟨Z660,Z1768,(R (R Z2615 u55 55) u59 59),Z3840⟩,⟨(R u82 Z902 82),(R u98 Z1943 98),Z2904,Z3955⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4108,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1229 u87 87) u96 96),(R u98 Z2145 98),Z3462⟩,⟨Z518,(R u95 Z1474 95),(R u126 (R u110 Z2363 110) 126),Z3721⟩,⟨(R Z749 u31 31),Z1799,Z2671,Z3884⟩,⟨(R Z966 u87 87),(R (R Z2008 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z3976⟩⟩,⟨⟨⟨(R u23 Z317 23),Z4128,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1267,Z2200,Z3536⟩,⟨Z558,(R u126 Z1535 126),(R u63 Z2396 63),Z3764⟩,⟨Z784,(R u98 Z1840 98),(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨(R u23 Z1025 23),Z2040,(R Z3015 u114 114),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4045,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1094 18),Z2067,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z403,Z4159,Z403,Z403⟩,(R u28 Z1349 28),Z2242,Z3617⟩,⟨Z633,(R u34 Z1726 34),Z2513,Z3816⟩,⟨Z830,(R Z1900 u97 97),(R u126 Z2793 126),(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z173,Z4081,Z173,Z173⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2103,Z3341⟩,⟨(R u65 Z452 65),(R u32 (R u28 Z1413 28) 32),(R Z2302 u61 61),Z3668⟩,⟨Z666,Z1778,Z2623,Z3849⟩,⟨(R u82 Z910 82),Z1958,(R (R Z2909 u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨Z244,Z4112,Z244,Z244⟩,Z1235,(R u98 Z2157 98),Z3467⟩,⟨Z525,(R u95 Z1485 95),(R u110 Z2368 110),Z3733⟩,⟨(R u95 Z756 95),(R u34 Z1810 34),Z2680,Z3896⟩,⟨(R u18 Z974 18),Z2013,Z2965,Z3983⟩⟩,⟨⟨⟨Z322,Z4133,Z322,Z322⟩,Z1282,(R Z2218 u111 111),Z3543⟩,⟨(R Z562 u76 76),(R Z1547 u96 96),(R u63 Z2402 63),Z3784⟩,⟨Z788,Z1854,Z2736,(R Z3918 u76 76)⟩,⟨(R u23 Z1038 23),Z2044,(R Z3092 u59 59),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4051,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1109 82),Z2077,Z3317⟩,⟨⟨(R u1 Z415 1),Z4165,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u95 Z1384 95),Z2254,Z3632⟩,⟨Z640,(R u98 Z1739 98),(R (R Z2539 u97 97) u114 114),Z3829⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),Z2859,Z3944⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4093,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 (R u23 Z1190 23) 32),(R Z2112 u97 97),Z3417⟩,⟨(R Z483 u2 2),Z1453,Z2320,Z3686⟩,⟨Z671,Z1782,(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨(R u23 Z924 23),(R Z1979 u55 55),Z2932,Z3965⟩⟩,⟨⟨⟨Z288,Z4118,Z288,Z288⟩,Z1245,Z2174,Z3493⟩,⟨Z531,(R u32 Z1501 32),(R u126 (R u110 Z2374 110) 126),Z3739⟩,⟨(R Z772 u111 111),(R u98 Z1826 98),Z2691,Z3901⟩,⟨(R u18 Z986 18),Z2019,(R Z2991 u62 62),Z3991⟩⟩,⟨⟨⟨Z333,Z4138,Z333,Z333⟩,(R u28 (R u18 Z1290 18) 28),Z2223,Z3575⟩,⟨(R u28 Z579 28),(R (R u95 (R Z1600 u87 87) 95) u96 96),(R Z2458 u46 46),Z3791⟩,⟨Z792,Z1872,(R Z2751 u125 125),(R Z3923 u76 76)⟩,⟨Z1058,Z2051,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,Z2056,(R u126 (R u110 Z3222 110) 126)⟩,⟨⟨(R Z349 u87 87),Z4147,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u28 (R u18 Z1303 18) 28),Z2230,Z3591⟩,⟨Z622,(R u32 (R Z1630 u31 31) 32),(R u110 Z2474 110),Z3803⟩,⟨(R u32 Z797 32),Z1881,(R Z2778 u62 62),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4057,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 Z1130 23),Z2091,Z3325⟩,⟨(R u1 Z424 1),(R u32 (R u28 Z1401 28) 32),(R Z2271 u76 76),Z3642⟩,⟨Z653,Z1764,Z2594,Z3835⟩,⟨(R u18 Z890 18),(R u98 Z1937 98),(R Z2884 u55 55),Z3951⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4104,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1202 32),(R u34 Z2125 34),Z3456⟩,⟨Z512,(R (R Z1470 u31 31) u61 61),(R u110 Z2359 110),Z3716⟩,⟨Z735,(R Z1794 u97 97),Z2654,Z3881⟩,⟨Z952,Z1997,Z2946,Z3972⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4124,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1256,(R Z2195 u59 59),Z3517⟩,⟨Z555,(R u32 Z1512 32),(R u63 Z2390 63),Z3761⟩,⟨Z781,(R u98 Z1837 98),(R Z2699 u114 114),Z3909⟩,⟨(R u82 Z1012 82),Z2031,(R u126 Z2998 126),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1087 18),Z2063,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z400,Z4155,Z400,Z400⟩,Z1341,Z2236,Z3602⟩,⟨Z630,(R u34 (R u1 Z1669 1) 34),Z2499,Z3809⟩,⟨Z818,Z1893,Z2783,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2097,Z3335⟩,⟨(R u65 Z447 65),(R u32 (R u28 Z1407 28) 32),(R (R Z2297 u46 46) u61 61),Z3652⟩,⟨Z663,Z1769,(R (R Z2616 u55 55) u59 59),Z3845⟩,⟨(R u82 Z903 82),(R u98 Z1944 98),(R (R Z2906 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4109,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1230 u87 87) u96 96),(R u110 (R u98 Z2148 98) 110),Z3463⟩,⟨Z519,(R u95 Z1475 95),(R u110 Z2364 110),Z3722⟩,⟨(R Z750 u31 31),(R u34 Z1800 34),Z2673,Z3885⟩,⟨Z970,(R (R Z2009 u111 111) u119 119),(R (R Z2960 u123 123) u125 125),Z3977⟩⟩,⟨⟨⟨Z318,Z4129,Z318,Z318⟩,Z1268,Z2205,Z3538⟩,⟨(R Z559 u76 76),(R u126 Z1536 126),(R u63 Z2398 63),Z3765⟩,⟨(R u32 Z785 32),(R u98 Z1841 98),(R (R Z2724 u55 55) u61 61),Z3914⟩,⟨(R u23 Z1027 23),Z2041,Z3071,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4046,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1103 82),Z2070,(R u63 Z3272 63)⟩,⟨⟨Z404,Z4160,Z404,Z404⟩,(R (R Z1367 u31 31) u59 59),Z2247,Z3618⟩,⟨Z634,(R u34 (R Z1729 u2 2) 34),Z2525,Z3817⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1903 u97 97),(R u126 Z2794 126),Z3940⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4083,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1182,Z2106,Z3382⟩,⟨Z455,(R u28 Z1418 28),(R u110 Z2307 110),Z3670⟩,⟨Z667,Z1779,Z2636,Z3854⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1959,(R (R Z2910 u119 119) u128 128),Z3961⟩⟩,⟨⟨⟨Z275,Z4114,Z275,Z275⟩,Z1236,(R u110 (R u98 Z2160 98) 110),Z3488⟩,⟨Z528,(R u95 Z1487 95),(R u126 (R u110 Z2369 110) 126),Z3735⟩,⟨(R u95 Z758 95),(R u34 Z1811 34),Z2681,Z3897⟩,⟨(R u28 (R u18 Z981 18) 28),Z2014,Z2968,Z3984⟩⟩,⟨⟨⟨Z328,Z4135,Z328,Z328⟩,Z1285,(R (R Z2219 u111 111) u123 123),Z3553⟩,⟨(R Z563 u76 76),(R u127 (R u95 Z1592 95) 127),Z2435,Z3786⟩,⟨(R u32 Z789 32),Z1855,(R (R Z2747 u119 119) u125 125),(R Z3919 u76 76)⟩,⟨(R u23 Z1039 23),Z2045,Z3111,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4053,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1113 82),Z2080,Z3318⟩,⟨(R u1 Z417 1),(R (R Z1391 u92 92) u123 123),Z2255,Z3633⟩,⟨Z645,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1917 34),Z2872,Z3945⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4095,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 (R u23 Z1191 23) 32),(R Z2114 u97 97),Z3424⟩,⟨Z491,Z1455,(R (R Z2328 u111 111) u125 125),Z3688⟩,⟨(R Z694 u46 46),Z1789,(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨(R u23 Z934 23),(R Z1982 u55 55),(R (R Z2933 u59 59) u61 61),Z3967⟩⟩,⟨⟨⟨Z300,Z4119,Z300,Z300⟩,Z1247,Z2179,Z3495⟩,⟨Z532,(R u32 Z1502 32),(R u126 (R u110 Z2375 110) 126),Z3741⟩,⟨Z777,(R u98 Z1827 98),Z2692,Z3902⟩,⟨(R u82 Z997 82),Z2020,(R u126 Z2992 126),Z3993⟩⟩,⟨⟨⟨Z335,Z4139,Z335,Z335⟩,(R u18 Z1293 18),Z2224,Z3579⟩,⟨(R u28 Z581 28),(R u32 (R u28 Z1617 28) 32),(R Z2459 u46 46),Z3793⟩,⟨(R u32 Z793 32),Z1874,(R (R Z2752 u119 119) u125 125),(R Z3924 u76 76)⟩,⟨Z1059,Z2052,(R (R Z3121 u92 92) u123 123),Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
