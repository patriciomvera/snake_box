import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2577220 : Store4 := (node (node (node (node (node (lf 155659) (lf 101167352135846) (lf 7986896951) (lf 133056342933606)) (node (lf 1204243) (lf 576496490592567352) (lf 3293529) (lf 1204243)) (node (lf 1253521) (lf 16309182611) (lf 95668115193886) (lf 1253521)) (node (lf 3288703019) (lf 132506789159081) (lf 12482797626) (lf 3288703019))) (node (node (lf 11208351879) (lf 101717107974297) (lf 8255332459) (lf 11208351879)) (node (lf 47832447000599) (lf 15302459586) (lf 102264245534736) (lf 47832447000599)) (node (lf 1876137) (lf 66526426882121) (lf 12214255651) (lf 1876137)) (node (lf 11879702699) (lf 68727060930637) (lf 1876032) (lf 11879702699))) (node (node (lf 13624369291) (lf 103916399648939) (lf 778303) (lf 13624369291)) (node (lf 118209782210711) (lf 7047094345) (lf 95667712540696) (lf 118209782210711)) (node (lf 127005875298439) (lf 8929278099347788546210) (lf 16644333688) (lf 127005875298439)) (node (lf 97318524493969) (lf 576522881959002192) (lf 16107044931) (lf 97318524493969))) (node (node (lf 96216999387271) (lf 68723839311925) (lf 3309861) (lf 96216999387271)) (node (lf 10671579275) (lf 423382350740144142) (lf 1335324) (lf 10671579275)) (node (lf 8560118009301034123400) (lf 15638257863) (lf 11677958190) (lf 8560118009301034123400)) (node (lf 4094107701) (lf 134156727894226) (lf 126458199326806) (lf 4094107701)))) (node (node (node (lf 1597575) (lf 1515577) (lf 2039929) (lf 133056611369066)) (node (lf 5570453523) (lf 581699) (lf 3211625) (lf 5570453523)) (node (lf 417827) (lf 1761367) (lf 10603749406) (lf 417827)) (node (lf 11611234445) (lf 59930565173323) (lf 12483076154) (lf 11611234445))) (node (node (lf 13356032135) (lf 136901614297241) (lf 4722929499901061333052) (lf 13356032135)) (node (lf 118207768879251) (lf 127007486189767) (lf 117657408552976) (lf 118207768879251)) (node (lf 1026919682631073954) (lf 1728667) (lf 1335360) (lf 1026919682631073954)) (node (lf 11745452175) (lf 1974503) (lf 16241279040) (lf 11745452175))) (node (node (lf 95117487743115) (lf 846779546229620890) (lf 8658067521) (lf 95117487743115)) (node (lf 7896026202252887867526) (lf 15638012041) (lf 10201096216) (lf 7896026202252887867526)) (node (lf 8486322024707295297670) (lf 1876195) (lf 102266258800686) (lf 8486322024707295297670)) (node (lf 63225878470707) (lf 132506990739632) (lf 16644595832) (lf 63225878470707))) (node (node (lf 113811198713999) (lf 12685050028) (lf 3244331) (lf 113811198713999)) (node (lf 837756402512576650) (lf 13893197967) (lf 524316) (lf 837756402512576650)) (node (lf 90068884532266470469812234) (lf 15504007335) (lf 13087719478) (lf 90068884532266470469812234)) (node (lf 12685090997) (lf 2007157) (lf 136353804124246) (lf 12685090997)))) (node (node (node (lf 1335443) (lf 35737953558553) (lf 16712106216) (lf 136355548954736)) (node (lf 12013756563) (lf 1630403) (lf 3252619) (lf 12013756563)) (node (lf 1466531) (lf 4353854987594686316566) (lf 15369224222) (lf 1466531)) (node (lf 15906349229) (lf 549497984988561450) (lf 131953878499386) (lf 15906349229))) (node (node (lf 110510650499207) (lf 1116994424494424216) (lf 1056887) (lf 110510650499207)) (node (lf 100615582834823) (lf 127008023109831) (lf 128652524994576) (lf 100615582834823)) (node (lf 56628003266567) (lf 6376054815) (lf 14362632278) (lf 56628003266567)) (node (lf 35737416622097) (lf 1925327) (lf 13826023502) (lf 35737416622097))) (node (node (lf 25840603766799) (lf 102816283967642) (lf 3285391) (lf 25840603766799)) (node (lf 10268893321) (lf 15772278987) (lf 15369175064) (lf 10268893321)) (node (lf 7046897705) (lf 1892455) (lf 113261375242286) (lf 7046897705)) (node (lf 133603213615283) (lf 67627683438643) (lf 15369617486) (lf 133603213615283))) (node (node (lf 96217938911367) (lf 4362592287) (lf 3227973) (lf 96217938911367)) (node (lf 10671579287) (lf 62127843434569) (lf 1875996) (lf 10671579287)) (node (lf 129205167038635) (lf 1908841) (lf 15369420854) (lf 129205167038635)) (node (lf 65424767508519) (lf 134706416615604) (lf 15705350250) (lf 65424767508519)))) (node (node (node (lf 2617368583) (lf 35737953542169) (lf 16712007864) (lf 16644014200)) (node (lf 12080816274) (lf 696393) (lf 9663905808) (lf 12080816274)) (node (lf 1417379) (lf 14430027926) (lf 133051511095326) (lf 1417379)) (node (lf 279249568330498086) (lf 1062978719843958954) (lf 1597504) (lf 279249568330498086))) (node (node (lf 10403045515) (lf 4501284810151336230954) (lf 1007711) (lf 10403045515)) (node (lf 118208171532435) (lf 8486466154191170060422) (lf 9664692240) (lf 118208171532435)) (node (lf 100616656707719) (lf 106994141370980030466244642) (lf 15704809578) (lf 100616656707719)) (node (lf 62126769446953) (lf 1695919) (lf 15435874371) (lf 62126769446953))) (node (node (lf 87420906365067) (lf 35738222026781) (lf 3178789) (lf 87420906365067)) (node (lf 32437673631771) (lf 5436448843) (lf 133051108442136) (lf 32437673631771)) (node (lf 15637749927) (lf 531481937547378726) (lf 128654538260526) (lf 15637749927)) (node (lf 133603213598867) (lf 4501537042520552914994) (lf 133054732320846) (lf 133603213598867))) (node (node (lf 6420178585566483398790) (lf 4228309039) (lf 3244369) (lf 6420178585566483398790)) (node (lf 87421510402190) (lf 12470512450370236071954) (lf 16241279004) (lf 87421510402190)) (node (lf 129205167022219) (lf 136905372803303) (lf 133053121708086) (lf 129205167022219)) (node (lf 101717107957927) (lf 8121147479) (lf 1015909) (lf 101717107957927))))) (node (node (node (node (lf 1138823) (lf 101167352135830) (lf 7986798679) (lf 136354877866086)) (node (lf 5570207763) (lf 576496490592567344) (lf 3318163) (lf 5570207763)) (node (lf 10604445840) (lf 1089988771729391762) (lf 100066161770526) (lf 10604445840)) (node (lf 4094042157) (lf 136904835670185) (lf 13087752250) (lf 4094042157))) (node (node (lf 13355835527) (lf 136901614297269) (lf 8255332411) (lf 13355835527)) (node (lf 47832447049751) (lf 1630279) (lf 9664200720) (lf 47832447049751)) (node (lf 1482925) (lf 66526426882073) (lf 12215148598) (lf 1482925)) (node (lf 11879702671) (lf 130307833233580) (lf 15435874368) (lf 11879702671))) (node (node (lf 13624500363) (lf 103916399648923) (lf 576527830432333886) (lf 13624500363)) (node (lf 118209782145159) (lf 7047159881) (lf 100065759117336) (lf 118209782145159)) (node (lf 6715398561535624495238) (lf 827491) (lf 1015843) (lf 6715398561535624495238)) (node (lf 132503030849705) (lf 576522881959002160) (lf 16107724912) (lf 132503030849705))) (node (node (lf 113809185431687) (lf 35738221912093) (lf 3326245) (lf 113809185431687)) (node (lf 12550660251) (lf 423382350740111374) (lf 11677319196) (lf 12550660251)) (node (lf 1400875) (lf 15638257831) (lf 102266795671606) (lf 1400875)) (node (lf 12416622771) (lf 134156727894194) (lf 128657222615126) (lf 12416622771)))) (node (node (node (lf 1204363) (lf 35737953558581) (lf 4722911483303528562744) (lf 136355146301546)) (node (lf 10403111059) (lf 614467) (lf 3342697) (lf 10403111059)) (node (lf 811043) (lf 4353854988144777773126) (lf 13087522846) (lf 811043)) (node (lf 15906218155) (lf 67627280850987) (lf 15369453626) (lf 15906218155))) (node (node (lf 7305658333200028598407) (lf 136901614280857) (lf 576529479968391228) (lf 7305658333200028598407)) (node (lf 87421443301511) (lf 113812943986823) (lf 9664503824) (lf 87421443301511)) (node (lf 1368103) (lf 14161633435) (lf 1597603) (lf 1368103)) (node (lf 11745419407) (lf 1974479) (lf 16643981376) (lf 11745419407))) (node (node (lf 11543879818) (lf 103366643826858) (lf 8658034801) (lf 11543879818)) (node (lf 7896026205551422750854) (lf 127556839325832) (lf 13087473688) (lf 7896026205551422750854)) (node (lf 3288670247) (lf 1908965) (lf 11677466670) (lf 3288670247)) (node (lf 92487031319405306755432466) (lf 1990771) (lf 1015875) (lf 92487031319405306755432466))) (node (node (lf 96217938911371) (lf 4362592315) (lf 3277107) (lf 96217938911371)) (node (lf 270231922305826828) (lf 13893165199) (lf 1597468) (lf 270231922305826828)) (node (lf 102816082665643) (lf 127008828350631) (lf 113261912113206) (lf 102816082665643)) (node (lf 16443187381) (lf 68727597867123) (lf 14362312790) (lf 16443187381)))) (node (node (node (lf 1597587) (lf 66524816023607) (lf 136905574121656) (lf 16107143280)) (node (lf 14161240211) (lf 1663171) (lf 3187075) (lf 14161240211)) (node (lf 1859747) (lf 118211661586583) (lf 126454441230366) (lf 1859747)) (node (lf 8707709976289488486540) (lf 15772442827) (lf 133053390143546) (lf 8707709976289488486540))) (node (node (lf 756688309946753158) (lf 1531963) (lf 1056863) (lf 756688309946753158)) (node (lf 118207768879239) (lf 118211393151111) (lf 131951059927056) (lf 118207768879239)) (node (lf 88859811084653856798556166) (lf 6375989279) (lf 1876131) (lf 88859811084653856798556166)) (node (lf 62126769446959) (lf 1925295) (lf 14362001475) (lf 62126769446959))) (node (node (lf 43432789811215) (lf 1548349) (lf 3350935) (lf 43432789811215)) (node (lf 12416393367) (lf 13893197963) (lf 126454038577176) (lf 12416393367)) (node (lf 11879653543) (lf 65427989127207) (lf 117659421818926) (lf 11879653543)) (node (lf 102816619585683) (lf 63228563054643) (lf 126457662455886) (lf 102816619585683))) (node (node (lf 113810124955783) (lf 4228341815) (lf 3293509) (lf 113810124955783)) (node (lf 10671579279) (lf 62127843434513) (lf 15435874332) (lf 10671579279)) (node (lf 129204227498123) (lf 66528037642343) (lf 126456051843126) (lf 129204227498123)) (node (lf 4353710855362368126998) (lf 136355885383860) (lf 16108003440) (lf 4353710855362368126998)))) (node (node (node (lf 9597689991) (lf 35737953443865) (lf 8389615731) (lf 9597689991)) (node (lf 1237015) (lf 11953940565911115726914) (lf 86871082516496) (lf 1237015)) (node (lf 1482915) (lf 118211594469526) (lf 136350046027806) (lf 1482915)) (node (lf 279249568330498062) (lf 1941613) (lf 13825065024) (lf 279249568330498062))) (node (node (lf 11476787339) (lf 4501284810151336230938) (lf 1007679) (lf 11476787339)) (node (lf 118209782145171) (lf 8486466157489704943750) (lf 10200776728) (lf 118209782145171)) (node (lf 127005875314855) (lf 133606435250403) (lf 16107462768) (lf 127005875314855)) (node (lf 62126769446929) (lf 1080992568866095278) (lf 15436636262) (lf 62126769446929))) (node (node (lf 96216999387275) (lf 68723839311931) (lf 3195173) (lf 96216999387275)) (node (lf 102815008776339) (lf 7315529805) (lf 136349643374616) (lf 102815008776339)) (node (lf 12416589993) (lf 531481937547149350) (lf 131953073193006) (lf 12416589993)) (node (lf 6863008549520194945170) (lf 4501537041969656250418) (lf 136353267253326) (lf 6863008549520194945170))) (node (node (lf 7600842263877932630150) (lf 4228309023) (lf 3162451) (lf 7600842263877932630150)) (node (lf 10671562897) (lf 16309215443) (lf 16643981340) (lf 10671562897)) (node (lf 8633913991695816810658) (lf 136904835915977) (lf 136351656640566) (lf 8633913991695816810658)) (node (lf 101717107957911) (lf 8121147447) (lf 1876092) (lf 101717107957911))))) (node (node (node (node (lf 1204359) (lf 101167352037526) (lf 7986798647) (lf 15436054630)) (node (lf 5570224147) (lf 576496490592534576) (lf 3309923) (lf 5570224147)) (node (lf 319523) (lf 5973385299) (lf 102265185058846) (lf 319523)) (node (lf 11879686315) (lf 8855486620552901755048) (lf 113262180548666) (lf 11879686315))) (node (node (lf 11208417415) (lf 101717107875993) (lf 8255266875) (lf 11208417415)) (node (lf 87421443301523) (lf 56630687948871) (lf 9664225296) (lf 87421443301523)) (node (lf 1876141) (lf 12691900403601361141784) (lf 12483584058) (lf 1876141)) (node (lf 96218744414351) (lf 131957302001836) (lf 15704342592) (lf 96218744414351))) (node (node (lf 7453250302387237781643) (lf 103916399583387) (lf 8658067577) (lf 7453250302387237781643)) (node (lf 6715326495144419672198) (lf 15638012103) (lf 102264782405656) (lf 6715326495144419672198)) (node (lf 8486285992611741450374) (lf 860261) (lf 1335420) (lf 8486285992611741450374)) (node (lf 1080961229026328744) (lf 576522881958805552) (lf 16241942642) (lf 1080961229026328744))) (node (node (lf 96217938927759) (lf 68723839311917) (lf 3162407) (lf 96217938927759)) (node (lf 12550627475) (lf 423381800648753166) (lf 12214255644) (lf 12550627475)) (node (lf 58827831877675) (lf 128108608413863) (lf 12214337590) (lf 58827831877675)) (node (lf 12685058227) (lf 134156727763122) (lf 131955757547606) (lf 12685058227)))) (node (node (node (lf 1335435) (lf 31339772813337) (lf 4722911483302723125304) (lf 15704490090)) (node (lf 12013723795) (lf 680003) (lf 3285391) (lf 12013723795)) (node (lf 1368227) (lf 4353854988144777773078) (lf 113260301500446) (lf 1368227)) (node (lf 12685025453) (lf 549498535348551754) (lf 126456320278586) (lf 12685025453))) (node (node (lf 9740205152083120300038) (lf 136901614182553) (lf 576529479968325692) (lf 9740205152083120300038)) (node (lf 100615985504407) (lf 127008023060679) (lf 15369109520) (lf 100615985504407)) (node (lf 56628003282983) (lf 14094516378) (lf 13825761358) (lf 56628003282983)) (node (lf 792729753094504590) (lf 1974447) (lf 1015872) (lf 792729753094504590))) (node (node (lf 11543904397) (lf 103366643826842) (lf 8658034753) (lf 11543904397)) (node (lf 1253401) (lf 1663051) (lf 113259898847256) (lf 1253401)) (node (lf 3825541159) (lf 1941733) (lf 11677491246) (lf 3825541159)) (node (lf 102816619602099) (lf 64329148555315) (lf 1597564) (lf 102816619602099))) (node (node (lf 113810124955787) (lf 4362592311) (lf 3211577) (lf 113810124955787)) (node (lf 32987295203348) (lf 113813011087502) (lf 13825064988) (lf 32987295203348)) (node (lf 96218878664843) (lf 15503777959) (lf 117659958689846) (lf 96218878664843)) (node (lf 16443220149) (lf 112434676543674628493180980) (lf 15435874405) (lf 16443220149)))) (node (node (node (lf 873787397950750854) (lf 31339772715033) (lf 16712106168) (lf 136355683172466)) (node (lf 14161436819) (lf 1728707) (lf 3219847) (lf 14161436819)) (node (lf 10773348927599370633250) (lf 14430126278) (lf 128653464518686) (lf 10773348927599370633250)) (node (lf 1433647) (lf 15772442795) (lf 136351925076026) (lf 1433647))) (node (node (lf 1138699) (lf 67624059232307) (lf 1056831) (lf 1138699)) (node (lf 118209782161559) (lf 127008023044231) (lf 133050571571216) (lf 118209782161559)) (node (lf 88859811120682653817520134) (lf 1859683) (lf 15435874339) (lf 88859811120682653817520134)) (node (lf 62125695688721) (lf 1892559) (lf 14362894422) (lf 62125695688721))) (node (node (lf 43433863553039) (lf 35738222026805) (lf 3293449) (lf 43433863553039)) (node (lf 828746454143238280) (lf 15772246155) (lf 128653061865496) (lf 828746454143238280)) (node (lf 12416524455) (lf 57731273252903) (lf 15369355310) (lf 12416524455)) (node (lf 133603213631667) (lf 4501537042520553046098) (lf 128656685744206) (lf 133603213631667))) (node (node (lf 113811198697607) (lf 4228341807) (lf 3342661) (lf 113811198697607)) (node (lf 10671546511) (lf 12396716465226405969936) (lf 15704342556) (lf 10671546511)) (node (lf 102816082649227) (lf 108807456308923179341512744) (lf 128655075131446) (lf 102816082649227)) (node (lf 4353710855362368028694) (lf 8121147507) (lf 16242221170) (lf 4353710855362368028694)))) (node (node (node (lf 10134560903) (lf 66524816023577) (lf 8389615723) (lf 10134560903)) (node (lf 30238650343447) (lf 1646787) (lf 95667175669776) (lf 30238650343447)) (node (lf 1417385) (lf 66526426882133) (lf 10604216350) (lf 1417385)) (node (lf 279249568330465294) (lf 68727060930667) (lf 14362001472) (lf 279249568330465294))) (node (node (lf 13624270987) (lf 4501284810151336165402) (lf 974943) (lf 13624270987)) (node (lf 100615985488007) (lf 1646665) (lf 86871619387416) (lf 100615985488007)) (node (lf 100617059360903) (lf 8634112179769926238370) (lf 16241680498) (lf 100617059360903)) (node (lf 97318524526737) (lf 1974385) (lf 15704342595) (lf 97318524526737))) (node (node (lf 113809185431691) (lf 68723570860061) (lf 3227941) (lf 113809185431691)) (node (lf 10671579283) (lf 1695823) (lf 10201563160) (lf 10671579283)) (node (lf 15637815465) (lf 531481387455791142) (lf 133052584837166) (lf 15637815465)) (node (lf 8929043885775664726162) (lf 134706483716275) (lf 13825441870) (lf 8929043885775664726162))) (node (node (lf 1187857) (lf 4228243487) (lf 3277139) (lf 1187857)) (node (lf 1302681) (lf 14430134419) (lf 1015836) (lf 1302681)) (node (lf 8633859947400709554314) (lf 136905372803273) (lf 12214829110) (lf 8633859947400709554314)) (node (lf 101717107859607) (lf 7986896999) (lf 128658296356966) (lf 101717107859607))))) (node (node (node (node (lf 1335431) (lf 100617260679318) (lf 7986667575) (lf 131957099724906)) (node (lf 5570256915) (lf 576496490458316848) (lf 3342691) (lf 5570256915)) (node (lf 352291) (lf 7852466261) (lf 10603724830) (lf 352291)) (node (lf 12684992683) (lf 1925227) (lf 117660227125306) (lf 12684992683))) (node (node (lf 13355901063) (lf 136901614297257) (lf 576529479968391276) (lf 13355901063)) (node (lf 100615582834835) (lf 118211393167559) (lf 113259361976336) (lf 100615582834835)) (node (lf 1876149) (lf 1728715) (lf 524323) (lf 1876149)) (node (lf 11745452199) (lf 1974507) (lf 16107044928) (lf 11745452199))) (node (node (lf 9887797121270329483274) (lf 102816351084699) (lf 8658067569) (lf 9887797121270329483274)) (node (lf 7895918115861830975622) (lf 13490512009) (lf 10201071640) (lf 7895918115861830975622)) (node (lf 8486322021408760414342) (lf 958565) (lf 100067235512366) (lf 8486322021408760414342)) (node (lf 1466419) (lf 576522881690370096) (lf 16643981379) (lf 1466419))) (node (node (lf 113810124972175) (lf 68723839311901) (lf 3211559) (lf 113810124972175)) (node (lf 12550627467) (lf 13893198023) (lf 12482723868) (lf 12550627467)) (node (lf 58827831894059) (lf 15504007367) (lf 12214362166) (lf 58827831894059)) (node (lf 16443154611) (lf 133605831098546) (lf 133055269191766) (lf 16443154611)))) (node (node (node (lf 1597579) (lf 35737953558569) (lf 136905641238713) (lf 133057014022256)) (node (lf 14161207443) (lf 811075) (lf 3277173) (lf 14161207443)) (node (lf 1400995) (lf 4353854988144777674774) (lf 117658348077086) (lf 1400995)) (node (lf 12684992653) (lf 549498535348551722) (lf 128655343566906) (lf 12684992653))) (node (node (lf 92918464454791) (lf 833265998702641304) (lf 1056891) (lf 92918464454791)) (node (lf 118208171548823) (lf 118210990497927) (lf 126453501706256) (lf 118208171548823)) (node (lf 56628540203047) (lf 6376054863) (lf 14362001443) (lf 56628540203047)) (node (lf 1450033) (lf 1925351) (lf 13825065027) (lf 1450033))) (node (node (lf 1171471) (lf 103366643761306) (lf 8657969217) (lf 1171471)) (node (lf 252215324504653832) (lf 12175328511995280900106) (lf 117657945423896) (lf 252215324504653832)) (node (lf 7046832169) (lf 2007269) (lf 13087653934) (lf 7046832169)) (node (lf 100617462112403) (lf 65428660183091) (lf 117661569302606) (lf 100617462112403))) (node (node (lf 113811198697611) (lf 4362592303) (lf 3178821) (lf 113811198697611)) (node (lf 1302559) (lf 62127843434573) (lf 14362001436) (lf 1302559)) (node (lf 102815948431499) (lf 1044962122311188646) (lf 12214640694) (lf 102815948431499)) (node (lf 1499191) (lf 136905641320629) (lf 15436914790) (lf 1499191)))) (node (node (node (lf 1105927) (lf 66524279136281) (lf 136905574121656) (lf 16241361010)) (node (lf 46731190542357) (lf 1859779) (lf 83572547584016) (lf 46731190542357)) (node (lf 1384611) (lf 14430126230) (lf 131951999451166) (lf 1384611)) (node (lf 26941189349415) (lf 129207851638955) (lf 12483264570) (lf 26941189349415))) (node (node (lf 11476770955) (lf 67624059232299) (lf 1007735) (lf 11476770955)) (node (lf 100615985488019) (lf 8486430125394151096454) (lf 136349106503696) (lf 100615985488019)) (node (lf 100617059377319) (lf 63229100089443) (lf 15436374118) (lf 100617059377319)) (node (lf 62126769446957) (lf 1892527) (lf 1876163) (lf 62126769446957))) (node (node (lf 43433863667727) (lf 35738222026797) (lf 3293453) (lf 43433863667727)) (node (lf 1269787) (lf 1053955576127045770) (lf 131951596797976) (lf 1269787)) (node (lf 11342766217) (lf 531481937547378758) (lf 126455514972206) (lf 11342766217)) (node (lf 133602945163411) (lf 4501537042520553046066) (lf 131955220676686) (lf 133602945163411))) (node (node (lf 113811198828687) (lf 4228341791) (lf 3162443) (lf 113811198828687)) (node (lf 87421577519247) (lf 1728595) (lf 16107044892) (lf 87421577519247)) (node (lf 129205167055019) (lf 108807751456828358694338600) (lf 131953610063926) (lf 129205167055019)) (node (lf 4353710854812276670486) (lf 8121147495) (lf 16644874360) (lf 4353710854812276670486)))) (node (node (node (lf 10134610055) (lf 94300641405253634983526424) (lf 8389615675) (lf 10134610055)) (node (lf 47830836387863) (lf 1876169) (lf 100065222246416) (lf 47830836387863)) (node (lf 1482921) (lf 48934106603545) (lf 11678277678) (lf 1482921)) (node (lf 279249018239107086) (lf 62129722712141) (lf 827456) (lf 279249018239107086))) (node (node (lf 11476885643) (lf 4501275802401721630746) (lf 974911) (lf 11476885643)) (node (lf 118208171532423) (lf 7047028807) (lf 10939990040) (lf 118208171532423)) (node (lf 127005875364007) (lf 8929260084949279064226) (lf 16643981347) (lf 127005875364007)) (node (lf 132503030849709) (lf 62129722695761) (lf 15705071722) (lf 132503030849709))) (node (node (lf 87420906365063) (lf 35738221977629) (lf 3260709) (lf 87420906365063)) (node (lf 102815008776331) (lf 423382350740144198) (lf 10603446300) (lf 102815008776331)) (node (lf 15637881001) (lf 15638257891) (lf 136351119769646) (lf 15637881001)) (node (lf 8929061900174174208146) (lf 134706483585203) (lf 15369683030) (lf 8929061900174174208146))) (node (node (lf 792713258540826760) (lf 4722659250934311747632) (lf 3293523) (lf 792713258540826760)) (node (lf 1302673) (lf 133605092909203) (lf 10940039198) (lf 1302673)) (node (lf 1417261) (lf 136905372803241) (lf 12482773050) (lf 1417261)) (node (lf 100617327796375) (lf 7986896983) (lf 131956831289446) (lf 100617327796375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x152a30dc2fb0629 0x128a30ec1b50376 0x187630e849d0366 0x187e082810b06b1) (w 0xa12310c3f706ad 0x4bc1ae46238362 0x1e601d80788c4b 0x151a313c1bb0509)) (q (w 0xa12314c26f04da 0x554101462b843a 0x18be10482028c5b 0x662318c2a70541) (w 0x7541254633825e 0x18de0d982848c6b 0x152a31cc25909ed 0x9ec283463b84ea))) (q (q (w 0x9b42b1463d8aca 0xfe42f0463f84d6 0x100c2f4464187ee 0x154a320c6410c06) (w 0x15ea321c55f07f2 0x15b2322c3f9080e 0x191632285e907f6 0x191e1fb83fb0ae5)) (q (w 0x191c2bd84050c05 0x19260b3819a8c8f 0x192e137826b0a91 0x193608881d90029) (w 0x9fa327c0c101f1 0x7ac1f9465184b6 0xa415681448ca7 0xfdc1b9835a8cab)))) (q (q (q (w 0x19661b683188caf 0xa0a238c49108e1 0x14c400a465b84e2 0x1ac00a465d8b6a) (w 0x197e2a385690a46 0x52330c26b0505 0x52331c5450b9a 0x52332c5990a52)) (q (w 0x152a292c5830a4a 0x17aa333c59b0772 0x173a334c51d0662 0x3a2335c50d0662) (w 0x1672336c00f0026 0x143a337c5070662 0x19ae3358333065e 0x52299c5330029))) (q (q (w 0x14c4338c0dd01c2 0x1862339c32f0b6a 0x7da33ac5eb07f2 0x9dc28346778392) (w 0x101c2b2467984d6 0x101c287467b8b3a 0x148c00a467d8a06 0x101c2be45238ad2)) (q (w 0x1a060ac81288cff 0x454236849508b5 0x1a0e114820288db 0x11aa342c41b0855) (w 0x114622f81cb08a2 0x14c62ef85310251 0x4a2237c46f0535 0x16522a2c5fb0a8a))))) (q (q (q (q (w 0x146a343c58707f2 0x118a344c50f07f2 0x140a229c11508a6 0xfbc340446384da) (w 0x43420a8419069e 0x1a2e1a783e28d03 0xfc125468d8692 0x1a4607180f88d1f)) (q (w 0x1992349c2fd062d 0x1ac2a8469580da 0x444103469780da 0x1ac07c4699821a) (w 0x166a34ec0df0d37 0xa5418d46958d2a 0x9e42a5469f8522 0x37c06d80148d43))) (q (q (w 0x1a9603b80f88d47 0x1a9e2d583f50b51 0x1aa62ce83ff0b51 0x1aae22484450b55) (w 0x1ab628083310aa5 0x140215cc2910571 0x13f2357c5510666 0x110a358c25b04b2)) (q (w 0x96427946b38836 0x99c2b046b58b1a 0x99c30646b789c6 0x9bc28046b989ea) (w 0x9f42a545018a0e 0x176a280c50104e2 0xa1235dc51b0666 0x11b410f46bd84e2)))) (q (q (q (w 0x147c2a78014843f 0x19cc06e869488db 0x1a7c34c80148a3f 0x1a66187859c8ce7) (w 0x14b62d8852d0029 0x1afe28c83370a29 0x1b061a4834f07c1 0x512361c27d0339)) (q (w 0xff42f34145821a 0x36427946c58806 0x104a363c58d0a26 0x80a364c34b069e) (w 0x99c14046cb83a6 0x1b3e0b3823c8d9b 0x10cc31146d184ba 0x7a413446d38882))) (q (q (w 0x1b5e0e9824c8dab 0xf5a36cc39d084d 0xf5a36dc4390392 0x2e400a46dd838e) (w 0x97411e46df817e 0x78c0f4824c8dc3 0x19de09786768dc7 0x5f2372c167033d)) (q (w 0x1b9e1268251030e 0x1a8e03680730d46 0xf5a374c3eb0a35 0x74c35146eb8872) (w 0x1bb612984288d47 0x1bbe30582130b49 0x66a374c6e90a39 0x52378c4410362)))))) (q (q (q (q (q (w 0x10b2379c0bd016e 0x85c0fa46f5873a 0x1be612982808def 0x1bee108821309b5) (w 0x1bf62ca81670abd 0x10aa37fc12f03e9 0xd2419f470184ba 0xe6c214433f8226)) (q (w 0x1c1612c82808e07 0x672383c6710659 0x2740f94709825e 0xf6e17b83da8e17) (w 0x29605580a50029 0x942386c2530505 0xa54196470f81c6 0x124c23d47118526))) (q (q (w 0x11de249847688f7 0x1c4e039807708d9 0x944373c10f0dcd 0x110421986268e2b) (w 0x19bc03b854a8e2f 0x156c0d884b28e33 0x1c760ca81b30e37 0x1bd238dc61d0e35)) (q (w 0x10e421985ad04ba 0x1c8607086648e3f 0x167419783b10b35 0x254047862c8e47) (w 0xed41968149028a 0xbb403b851f0d2a 0xcbc2cd866f0a52 0x59c0cc451f8b3a)))) (q (q (q (w 0x147c03982ec8e4b 0x1674197859b0cde 0xcbc2cd82eb0a3f 0xfcc1f147278b3a) (w 0x7f408f83030832 0x5240a2808f03fe 0xcb439383b901f2 0xa84154833d058a)) (q (w 0x166c33780290ce2 0x1c8c28f859d065e 0xaa62d085290b32 0x16aa28fc61d0e49) (w 0x147c2d34217842e 0x15fc1d583b90cce 0x110407c80e301fe 0xcbc2cd866f0256))) (q (q (w 0x9439185a50b3a 0xee41da81488a3f 0x19c400a80f9016e 0x19bc29485990a3e) (w 0xcbc2cd82a905a6 0xcbc2cd82e90b3a 0x52154c2a90b3a 0x1664169851f8d26)) (q (w 0xb4c33247238a52 0x1c8e15487230176 0x19c407c803d0a3d 0x166c19985070182) (w 0x1c8c15485290b32 0x1c9615383188e47 0xaa4393c0290631 0x1c8e3918729804a))))) (q (q (q (q (w 0xe62395c0250e4d 0x195401d811d074a 0x199419f81ab074e 0xbec15083190cb2) (w 0x3e42d0832d05fa 0x19562cc85290ce2 0xf12396c2fb0659 0x1b942a5472f873a)) (q (w 0x3e4027812b0882 0x19c406086550b4a 0x14a439483330a0e 0x195615487230b32) (w 0x514372c11d04d1 0x9441278659039a 0xec03586550afe 0x3e418b82fd0cca))) (q (q (w 0xccc28380c10ce2 0x1ca415485290b32 0x18b631681448cab 0x5640ab82cb0541) (w 0xbb403783b5028a 0x166417e86650c62 0xbb20abc59b0b42 0x1cc619680390c62)) (q (w 0x54399c0bb062d 0x19542cd81570e62 0x16842cc87230e52 0x13a232ac2a90a52) (w 0xdcc205472384ba 0x1cc61dc81488e53 0x1c1c01280290635 0x14a439847078a0e)))) (q (q (q (w 0xbb2398c3b50caa 0x1cc439ac0210052 0x166c19987068e63 0xaa429485990e62) (w 0x1cc6392859a8e0f 0x1a562cd80730d29 0xaa42cd873502ad 0x47402641578e0e)) (q (w 0x69c1db8045028e 0x1cd6338806b01fe 0x105c26386f70b55 0xc641f880fd0136) (w 0xab408f815502b2 0xa8439a81490286 0x1664220843d0cca 0x159409585290b42))) (q (q (w 0xbf419985070caa 0xaa4383815705f6 0x3e20abc2a90e56 0x10442d5470781ba) (w 0x16aa395c3e907d6 0x5542d384190cae 0x5240a382c5075a 0xdb417385a3056e)) (q (w 0x195409585290b32 0x52601482a302ae 0x55c0a483270629 0x10e437041498552) (w 0xc5c2ce41578882 0x166c197832b0553 0xee416b42e785a2 0xdb617380410b32))))))) (q (q (q (q (q (q (w 0x9741b686cf0a95 0x110421c84e90b5a 0x15fc17385a501ae 0xdb6159831a85cf) (w 0x166c19980e30a0d 0x19bc1b686648cab 0x10419580e301ca 0x141a020c2e70caa)) (q (w 0xb9e020833301f2 0x16842cc86310631 0x1bda173c2e70b36 0x19ba1b6c441087a) (w 0x10602082e701f2 0x47411842e785d2 0xcbc18c859c85d3 0x147a318c2e70b36))) (q (q (w 0x14a42cc86310046 0xcbc2ce8041007a 0x1592020c2e70b36 0x187404a82070e12) (w 0x3742d185a7065a 0x1a5403383b50756 0xbb41dc804f0e32 0x1674337832f0b36)) (q (w 0x1040a484410632 0x10640f583f085cf 0xccc398451f8822 0x52318c5070cde) (w 0x93c01180950076 0x38c19680f9049a 0x1664129825d0afe 0xcbc34a46558a52)))) (q (q (q (w 0xbec18080f90b3a 0xcbc2cd46578652 0xc5c338859d0556 0x1042948599065a) (w 0x1cac21542ab85ce 0x195415586570b52 0x13a415082c50c62 0x166421c84330b5a)) (q (w 0x10617380410b42 0xd620abc16702ad 0xb2c2b28371025e 0x17408180d1016a) (w 0x1a542d28337002a 0x199c1d885a3003e 0xbec1da82ed0b52 0xa9c18a808f064e))) (q (q (w 0x104294843d05ba 0xaae2cc85a10542 0x1bac2bf81c704a1 0x1692173c43d0db6) (w 0x3d40204631866e 0x10e40e483d88cab 0xea42d343d9887a 0x169419b839d0b46)) (q (w 0x109c129824f02f2 0x15fc21c84330856 0x8240f9465787b2 0xfac1e685ab082a) (w 0x110421e865707d2 0x8e21e6c0410136 0x15fc0b181c904ba 0x78c026824d008a))))) (q (q (q (q (w 0xe0c117812303d2 0xfac39585ab082a 0x13a4220843907d2 0x3fc1e683d50aca) (w 0xccc283843d0872 0xbec32a85a90aca 0xa842d682f7064e 0x1b7c07080c10b42)) (q (w 0x141c05785290b32 0x104155859b0666 0xb5431882e6879b 0x16a4395832d0086) (w 0x8ba173c0e10b5a 0x93c20c8269023a 0xf840f381db07e6 0x10c16a833d07ce))) (q (q (w 0xab42d182e70e5a 0x3841e68315058a 0x1b7c05c80af0aca 0x166c19985070182) (w 0x16842cc82a10556 0x8ba057c0410a52 0xfa420842ab82b6 0x10cc1e1842706e2)) (q (w 0xdcc1e142e78872 0xdb6097836c879b 0x104420a815f0709 0x195616a832c8c63) (w 0x18741b682e70b55 0x168c2d380ff073a 0x199c1da83b90756 0x131c16885a50136)))) (q (q (q (w 0xb4c3798565014a 0x14a4020832f0b36 0x16742d6866f0b32 0x10cc21640a5815e) (w 0x1c7c27442d18872 0x8040b786d486db 0x15fc0ea8251049a 0x169407e80c906da)) (q (w 0xeac1d880150b4e 0xc0c34a82ed004e 0x524294808f0652 0x166c33785990082) (w 0x294057859d065e 0x3dc01382ec8293 0x52419640f78ce2 0x104294859901ee))) (q (q (w 0x1674197859b0cde 0x16fa020c0a5015e 0xee41d8854f02ae 0x38c2c184eb0b9a) (w 0x1922052c32d01ae 0x18b410340af8882 0x132c25f801481ef 0xedc1d9833c8293)) (q (w 0xdb60f683f282af 0x147a08bc1170029 0x81a25fc411069e 0xdcc1e3452983aa) (w 0x177c19785d08caf 0x14b4197865c8bbf 0x19c60ea82508cdf 0x195a367c2f30789)))))) (q (q (q (q (q (w 0xcbc2d8465785e6 0xcbc2f146d58b6a 0xcbc25346db8baa 0xcbc2a946df8952) (w 0xcbc2eb46e18aa2 0x10cc14246eb8bca 0x6c437046f38882 0x10438d83ab0dbe)) (q (w 0x129c0d885508def 0x29238cc71b0756 0x1302052c293052a 0x9a238fc5470422) (w 0xd2419e472b83da 0x1cb404780c8867b 0xbec18b4731865a 0x1cde12c86608e6b))) (q (q (w 0x1ce621d842f0501 0x1cee208815f0829 0x45239ec051093d 0x7541f3445188a2) (w 0x1d061fa84428e7f 0x1b323a1c0d90479 0x113414046cd8892 0x1d1e071824c8e8b)) (q (w 0x9423a4c44f0885 0xe741c64397872e 0x11c423c474b883a 0x7b412544718536) (w 0x7541f1447983ce 0x1d3e0bc86708e9b 0xc3a3a8c37106ad 0x11d414d4753854a)))) (q (q (q (w 0x1d5620f844288eb 0x156c310c3730c41 0x9ec38547578aae 0x1d6603680f88e17) (w 0x1d5a3adc33506ad 0x9c18b4757866a 0xbc03f475d862a 0x1d7e35b8744805f)) (q (w 0x1d863ae82b70629 0x1d8e01480270409 0x152a3b2c4030885 0x940a247678c96) (w 0xc3a3b4c2010406 0x153c150476b813e 0x404260476d8aaa 0x1dc604782028edf))) (q (q (w 0xe123b9c6cd0a95 0x11cc14d477582b2 0xf9c0f383f28537 0x874140447387c2) (w 0x1d963b285528eef 0xcb23bcc05305c5 0x1d44208477b81ce 0x1dfe15283568efb)) (q (w 0x18a21d0c3a10781 0xc523c0c64b03aa 0x84414242b18562 0xcfe14b833e8f07) (w 0x77a19ec1130679 0x4340a141df8222 0xfc61a783f08287 0xaea1a0c1130681))))) (q (q (q (q (w 0x4440ee42bb8522 0x5ee087817a83bb 0xc0a0bec10f02f9 0x4340a34303852a) (w 0xade14882b6828f 0x194a0edc11103b5 0xd3c1f94653869e 0xb5e14982d687e7)) (q (w 0xe921c2c34b0709 0x1b438943a5869a 0x55e08981568e27 0xfb21bac34506e9) (w 0xa2c1674347868e 0x41e0838168859f 0x72a0b4c34506ed 0xa3417c41098212))) (q (q (w 0x4d608281348397 0xce2099c1050265 0x9ac32842f98216 0xdde20f86d08673) (w 0x1d0a1f6c27b03e5 0xccc3bc427784ee 0x1b4622486b28ca3 0x1a62351c0110d45)) (q (w 0x116408a46998082 0x116e22d811488b3 0x45222ec45d0229 0x118408a445f88be) (w 0x11862498464822b 0x117222dc49508b5 0x123422f445d8922 0x1156241845488bf)))) (q (q (q (w 0x11fa22bc48308ad 0x120c24044658906 0xa6e241829a88ff 0x52086c10d0029) (w 0x44c00a411b8236 0x43e08780148227 0x52088c1110029 0x13fc00a41198232)) (q (w 0x120e29b80148903 0x52246c53d0029 0x138400a44918a76 0x12562a080148927) (w 0x4a200ac5390029 0x340944007800e 0x460088128801b 0xbe2094c52b0251))) (q (q (w 0x14ca17cc343051e 0xa5c19e44e18b6e 0xd061a4834089ff 0xdb20abc34902ad) (w 0xa5c089436d869e 0x4a62db81288227 0x120a240c50b0901 0x171424644838b76)) (q (w 0x12462e18490891b 0x1252249c4eb0925 0x16fc00a44958b92 0xce62248338802b) (w 0x1a8a1bbc27506ed 0xc7414d452b80ee 0x121417c429b8642 0x14de01182b68a67)))))))) (q (q (q (q (q (q (q (w 0x44229cc021040d 0x1b3229dc00d000e 0xfc0be453d843a 0x1404780f68a83) (w 0x2c04987148d47 0x1de612d86608e87 0x1e162b084490a95 0xa0a1f6c0a307d9)) (q (w 0x110a3c3c61d0d6e 0x2dc08946438c86 0xec0be4789817a 0x1e3613382828f17) (w 0x1c236478f8c3a 0x80a3c8c00d0022 0x18ba3c9c1d7016e 0x54c100462f838e))) (q (q (w 0x754373867082a7 0x1e5619b83d48dcf 0x1e5e191809f0619 0x11b23ccc2670855) (w 0xdd23cdc0bd016e 0xa121bac45b0912 0xfd4359479d8412 0xe7421446b38aba)) (q (w 0x1e861f585608f3f 0x10523d1c2090d99 0x25435147a587d2 0x1e462aa87908d47) (w 0x72a3d3c0b50631 0x216185830f010a 0x1b62245c4530915 0xe9c2ac47a987d6)))) (q (q (q (w 0x1eb610482808f57 0x77215ac2b50631 0x1ec612787af83ca 0xabc15047b384a2) (w 0x1eae20e87aa8f6b 0x152a3a1c0950e85 0x1adc3bb47878f0e 0x1dbe2a587870ede)) (q (w 0x190e2b087ab0c85 0x157a1d0c2ef0741 0x190e321855b0ede 0xc5415182ad0ead) (w 0x157c2aa82fb08e6 0x157c35985608eaf 0xcf41d387568d67 0xbec2398315055a))) (q (q (w 0x153c32186b30eda 0x754100433d8aaa 0x1ace38d82848c87 0x147a3abc3fd0885) (w 0xabc18c476f858a 0x8140f181de8eef 0x30c15a47ab840e 0x1ede1be851e856b)) (q (w 0x50a3dcc37b0a3d 0xdbc012815503fa 0x50e15684190632 0x15721b7c3af067d) (w 0x1db43dc85570eae 0x15822aac555067a 0x15562ae85550836 0xfc23abc1d3040d))))) (q (q (q (q (w 0x89c20c47b983da 0xe1408f83f08f77 0x7540b8824a8f7b 0x1f0618083e68f7f) (w 0x1d923e1c1d50499 0xdec2ab82c50c36 0x1d9619e85550eda 0x1dca3e2c77309c5)) (q (w 0x1dce19e84150412 0x1c7a3e3c1d50ed1 0x152c3c386cd0202 0x103c3e384e30ac2) (w 0xdec1c185610ee6 0xcf42aa876d09c6 0x15843b2841f0a92 0x106410487c48aab))) (q (q (w 0x158419e85550e3f 0x156c1be871e8aab 0x158419e876d0aaa 0x155619b8356867b) (w 0x1c7e031805d08d9 0x1d961bf83790289 0x1a123b6c1ed0499 0x6e4229468587d6)) (q (w 0x51410241b7836e 0x1dce073874e8373 0xc5a399c2ff0e65 0x764128478785fe) (w 0x1f2632084428f8b 0xbfe15382ff0629 0x1f2e17d82a70629 0x104a19ec7850679)))) (q (q (q (w 0x1e94215478583da 0x94047810c8f4b 0xace15983188f9b 0x66a3e7c175049d) (w 0x8742bd47d182c6 0x1f560bb82508fa7 0x9423ebc21d0671 0x6ec14147d982f2)) (q (w 0x1f7620f85628fb7 0xa0a37ac41d0de9 0x38c19647df8366 0x93c0f282508fc3) (w 0x4400685228fc7 0x1de23f2c0070ae2 0x15c43f247e78362 0x1fa60ec824c8fcb))) (q (q (w 0x15a4291864d0f81 0x7441f783e28fd7 0x93c048824a8fdb 0x1fc612e86f48fdf) (w 0x1ef628f87bd0c61 0xe423f9c1bb078d 0x65c1c747f582ce 0x10f421983c306b2)) (q (w 0x59c37841978872 0x1c1e05c87068de3 0x10cc3fbc2110501 0x79413447f98882) (w 0x1fe23fec18d0ff7 0x7fc12847f984b2 0x200604681108fff 0xf9c1f081e703b5)))))) (q (q (q (q (q (w 0x201619b835c9007 0xf9a403c2fb07cd 0x202617d83e103ce 0xbec40481db07cd) (w 0x202e0ba87b283b7 0xa02406c1bb0ef1 0x203e22084330df6 0x204622084330f05)) (q (w 0x204e21e844103e9 0x80a40ac2ad0541 0x51408f815503be 0x99c37a48178f56) (w 0x206e0d986609033 0x207620c83710785 0x1e0a40fc6c90bed 0x4bc1ad48218366))) (q (q (w 0x209616283189047 0x8ba413c0550339 0x20a620a873b03d2 0xe92415c1670471) (w 0x843d543a58322 0x6cc0cd482d902e 0x156c3788606905f 0x1972378c5910966)) (q (w 0x1dea418c0bd016e 0x2c06448338606 0x10cc33048358006 0x80405e8800906f) (w 0x71c11c4839840a 0x20ee0d882828473 0x10f43ca483d84b2 0x110436647958872)))) (q (q (q (w 0x10cc315483f8422 0xcdc1eb462b8882 0x210621c843d07af 0x1fce22782f30fe5) (w 0x126a328c2f30ca1 0x129a421c05500ae 0x210e421850d00a2 0xb8a422c6af0679)) (q (w 0xbcc1e34847854a 0x18a435085649093 0x28c203830c8c53 0x143406c84ec861b) (w 0x36427b46a18b0a 0x184a425c5910a2e 0xbec1f0484d889e 0x21461d2824e909f))) (q (q (w 0x214e2cd80570a0d 0x162c00680070a49 0x6b41db814690ab 0x21560088854828f) (w 0x93a42bc0e3049d 0x9c4231485981be 0x3424044638c7a 0x14440088511000e)) (q (w 0x216e07282508c7b 0x75428c86e90815 0x217628d843f086a 0x217e21f84350815) (w 0xfa437483e30a31 0x146c1b9885d10be 0x55c289851710bb 0x141428583b7075a))))) (q (q (q (q (w 0x8a428086790412 0x44332486188c6 0x5ac0ba800710c7 0x10d439448658b42) (w 0x344314867887e 0xf8a431c5a1000e 0xecc2d246538ca6 0xfac3a685a890d3)) (q (w 0x168c2d3886707d2 0x16b41db83ad02ae 0x9c42cc857f0b56 0x1404231822910c2) (w 0x1992430c2090cf2 0x3f4430486780e2 0x219e035886690c3 0x19921aec2a506b9))) (q (q (w 0x15fa435c0db01be 0x7e4387463b8c76 0x168c152859c90db 0x21c6071857e90df) (w 0xb5a439c1e90495 0x1d0a43ac32d00ee 0x3e23a1c25102e2 0x6a4128487780e2)) (q (w 0x21ce0f1887290f3 0x21ee0ad81550359 0x21f606080dd0ce5 0x18ea43fc15707c5) (w 0x38443e463b8c96 0x1ac349867290fb 0x18ec43e80c10c9e 0x4f439a87aa9103)))) (q (q (q (w 0x30444080050c76 0x15fc13985649103 0x92231fc8810c7e 0x21ec11781e303d2) (w 0x220e16b832c8493 0x221624f826d0945 0x1c1a443c0bf10ed 0x221c08782fd10ea)) (q (w 0x5dc0ba80e30e22 0x169413685748e0f 0x222e06086729113 0x18fa446c13d040d) (w 0x9b432f488f8e0e 0x197e0ca807110ce 0x37c035864f0491 0x21ec439822e8493))) (q (q (w 0x218431f888f0cbe 0x224e07188869123 0x92444880c10ce6 0x926430863f111e) (w 0xc5a079c0f3049d 0x942448c2490172 0x36c4488895812a 0x92631f888f0492)) (q (w 0x1e46431826f0f21 0x924314886d0c7d 0x223e372823090db 0x223c18c8361097d) (w 0x218410381e30a52 0xb1429b48918c52 0x14a418c84bf05d6 0x78c448888f0c52))))))) (q (q (q (q (q (q (w 0x78e3148861040e 0x30402c805f0ce5 0x90c0f180f880b3 0x18a431f80c1040e) (w 0x18fc43680f30492 0x78e071864e81e7 0x924314863f01e6 0xec011867281e7)) (q (w 0x14de060831685d7 0x74c3a186e30f21 0x36c3ab81550c52 0x92431485370182) (w 0xbac18c45378c7e 0x18a407980c101f2 0x18fc07185370492 0x92601180f881e7))) (q (q (w 0x922175c1dd0499 0x1b8c1754249817e 0x12e41f584b485d7 0xe9c1d484fe8a6f) (w 0x15b413c85528c7f 0x21b604788828e87 0x1f96431826d0fc9 0x10a621d84350851)) (q (w 0x223e18b875d0189 0x6b2448c3af0a29 0x6fc31e489780c2 0xfc420a41bf8386) (w 0x17403184808387 0x2266335844280c7 0x226e282841f0a39 0x9ce139826b0ac9)))) (q (q (q (w 0x1c405e813d0055 0x10d438085ac8057 0x9ac1f484e90876 0x6bc424489d882a) (w 0x5b42d381ad0cce 0x2dc05e8665075a 0x89c11188630946 0xac390489f86e2)) (q (w 0xeb41c282c50592 0x227c10380f90122 0x15542d2402b844e 0x16a42cd82a50766) (w 0x1dc07a820703ae 0x10d42d1802b10ce 0x3fc2ce8275087e 0xdc444e826b0cf2))) (q (q (w 0x1e7c2d3402b876e 0x10d41d983ad0b4a 0x16b412e826b0876 0x13a4015841107d2) (w 0x384086402b84d6 0x6ac07c855581ba 0x227401581fd027a 0x9cc2ce83230b56)) (q (w 0x9ac26385990cf2 0x9cc11986791102 0x1c86095835a8057 0x19723cfc1e70401) (w 0xb143b046738ce6 0x2340ef4881862a 0x18ea0efc2050402 0x19e407e82330056))))) (q (q (q (q (w 0x22761d785128057 0x193c06f80db0ce5 0x6ec1e2489f8182 0xc5416284189143) (w 0x229605b86ca9147 0x2002453c2a51009 0x22a6126824f02ea 0x22ae2b6826d0b39)) (q (w 0xd02456c0570ad5 0xa5c0ab4341852e 0x1f3614a87cc82af 0x1dd21d1c34d0745) (w 0x1a438f47758696 0x1c7e060883080d3 0x1de2031c06700c5 0x111c39740678892))) (q (q (w 0x14ee008853a8e5f 0x1bd2342c4450d09 0xcc418646f5888e 0x197e32f8628861b) (w 0x1eda3bcc0c31119 0x4c29547b7853e 0x11ce36084728a57 0x2032418c4210f51)) (q (w 0x9b4410480d889e 0x20be137882e9043 0x1e5a3a0c4450e81 0x112421547978662) (w 0x22be137819a911b 0x1d52458c26d0f05 0xcc43b548b384d6 0x22d619787528ed7)))) (q (q (q (w 0x207245bc26f0c6d 0x4a429d481d888e 0x197e32f84628a77 0x20c21d0c4470741) (w 0x11243f348318896 0x202e005880a8fcf 0x1d0245cc44f1041 0x112445947418836)) (q (w 0x22d620188b49167 0x215245bc44f116d 0xfcc1f148558b16 0x22f609e87aa9177) (w 0x3a6001800501d1 0x165c45fc2671119 0x9c43d184189183 0x230c29e85949187))) (q (q (w 0x131428282710b2e 0x40407f857f09ce 0xee42b548c3858a 0x3c0098664918b) (w 0x23261d6863a918f 0x80a43ac87501f1 0xa9430248cb83ca 0x7c10248cd8bba)) (q (w 0x234604983e6919f 0x4f407c88c70aa9 0x24443a45558356 0x219e433806b012a) (w 0x16b4391843b047d 0x3e40d680d702c6 0x9cc10381c710ce 0x8cc31d83b30cf2)))))) (q (q (q (q (q (w 0x19e4139855504d6 0x8fe13582330c76 0x26c06087530b39 0x199c1db85a3047e) (w 0x110421f86790c76 0x9ac01582750466 0x1c4248402b84e6 0x110421f8752847f)) (q (w 0x155600f80c684e7 0x18ee30283730c31 0x5a23a9c2330ecd 0xda41f1448b8916) (w 0x1d4e13a875290cf 0x21d641c813d0219 0x9d425182f30ccd 0x16aa13ac0ff04d6))) (q (q (w 0x9d433c48c78832 0x17f41b9860a84eb 0x3400884948cf3 0x16b2469c5f7000e) (w 0x6bc1d985a50e5e 0x9ac3a9802b04ea 0x197438f869e8057 0xfac2f542758012)) (q (w 0x3cc10148d58bce 0xac13585a691af 0x92a015c753075a 0x22c126426b83f2) (w 0x15062a0824c8ea7 0x194a46cc0b50405 0x94c21448db83aa 0x9ce19182728853)))) (q (q (q (w 0x17ea46ec2f30e5d 0x237e2fb85f507d6 0x9ae01c826b0359 0x1c00680110225) (w 0x58c12548e18692 0x23960e6853a91c7 0x1762473c0110219 0x183a474c4b505e6)) (q (w 0xf5a475c61307d6 0x13fa476c43f0876 0x1afc3bf48ef876e 0x1dfe21f850f0a26) (w 0x1bd2478c2fb0eb9 0x39c12848f384ce 0x23de16a877a91eb 0x80a1b7c36f0731))) (q (q (w 0x23e60ea8643004a 0x9409c88e50405 0x2394111820091f7 0x212247ec5110c7a) (w 0x6f424d81af086a 0x6fe0df850091ff 0x1432480c8490935 0x1dfa47fc3b911fe)) (q (w 0x1dfe1b881fb104a 0x7c04580390901 0x1dfc481c20704a2 0xecc0ab84150e9a) (w 0x14341c288ff035a 0x14040b583b9076e 0x145c015850506e2 0x240c282477f823a))))) (q (q (q (q (w 0x1cbc28e48ff8056 0x143417985150a2e 0x145c0d783b30772 0x6f424d8123037e) (w 0x10ec35f838e837f 0xf8a1c7c515073a 0x89c47e490383d6 0xe3a47ec02b0a0a)) (q (w 0x69c47288fd0ca6 0x1414288816302d6 0x145c0ab83b30056 0x14041db8513075a) (w 0x194e3768634871f 0x194a376c8ff0359 0xac282843b086a 0x145c1d98515073a))) (q (q (w 0xe742144653875a 0x10a436e824a8853 0x10ec32985190d7e 0x145c0158505087e) (w 0x144c1d98515075a 0x2372214c501076e 0x18424d86dd8376 0x6fc0d6826b0902)) (q (w 0x92c12787ef03f2 0x145c283802b0a0a 0x14341d98515075a 0x10420dfc5010772) (w 0x1202135c1f90efe 0x1bb409e80e701ca 0x6fc0c6826b04a2 0x217431e842907d2)))) (q (q (q (w 0x145c289838f10e6 0x14141d68157076e 0x147428082090056 0xac42e8504837f) (w 0xedc28981570412 0x14041d68517044e 0x12020dfc463037e 0x233a135c009001e)) (q (w 0x7341f8438f8042 0x194c1f8442983aa 0x141420a83e908f2 0x147423181bf0056) (w 0x194e07384808c7b 0x94231ec63d0a01 0x6fc10186ed8116 0xac282846303a6))) (q (q (w 0xe6e1cd83c28eff 0x80410180250ca5 0x9443bf81bf08c6 0x12f2329c02b0a0a) (w 0x23b428a477f816a 0x71c1db83b30a26 0x194c0ea85190dd2 0x18f4015850508c6)) (q (w 0x194e0da88488c7b 0x126a31ec63d0a01 0xecc28046e9836a 0x9404584808fdf) (w 0xfc12382010406 0x118c0df802b0a0a 0x69c28040258c7a 0x118c0df820110bb))))))))) (q (q (q (q (q (q (q (q (w 0xa943a848738c7a 0x7435f850f02c2 0x2394289850d0186 0x6841db83b91152) (w 0x814280816b02ee 0x74c120826b10ba 0x1444012887303aa 0x6fc0158505087e)) (q (w 0x80a012c63d08c6 0x4fc10041618176 0x81409d88e4837f 0x1db43a6426b8406) (w 0xfc021872c8c7b 0x1d4613387da8d7f 0x135c26380ff0f1d 0x110421983ab0772))) (q (q (w 0xcc425e84dd0976 0xb9c26d476d899e 0x17424b81b51062 0xe74176801f0292) (w 0x135c260808f064e 0xeac1dc8725062a 0x186c1d884d909aa 0xa8426e876d054e)) (q (w 0x1d42173c4cb09a2 0x22fa3a8c4410866 0x1db626d84c707d6 0x1db23c7c8bf098d) (w 0x1d44263476d8872 0x125c3b687b709ae 0x12ec17d84d901fe 0x132c26884dd0542)))) (q (q (q (w 0xcbc19984bd099e 0x1e3a3b6c2e7099a 0x203a3c7c41107d2 0x130c3c784c704ce) (w 0xc5418b82c50182 0x12ec15084dd0eda 0xcbc19984cf097a 0x134421c82e7099a)) (q (w 0x2f40a442e78996 0x1c00a44cb816e 0x1db62f88011001a 0x1e3e0088007021d) (w 0x4400680070a59 0xac11e480f8ba2 0x1d9e3b3833c90e7 0x8f2324c02b0c91))) (q (q (w 0x10842c7423d884a 0x101430048cf8846 0x28c04e84ce91db 0x72420081f291fb) (w 0x141404f85868393 0x27c2b648ff898a 0x120a47ec8fd0986 0x17bc0068011000e)) (q (w 0x241e09786c2920b 0xa84484c2c50c35 0xb92486c7111217 0x28c0fa490f8666) (w 0x8ee015823a9223 0x312489c1b304fd 0x2c001822b0446 0x245e05b8874922b))))) (q (q (q (q (w 0x1af248cc0570d85 0x9c4012491b8362 0x247e13e8024923b 0x1042490c0d90475) (w 0x169a491c34f0696 0x11ca38ec71d0c3a 0xf92492c297052a 0x23418b492783aa)) (q (w 0x55c1ca817c9253 0xba609182e89257 0x4d2496c0510a1d 0x11840cc819b0032) (w 0xac3aa401988b2 0x11660158280826b 0x133a230c25b0892 0x36427747558fee))) (q (q (w 0xac1dc8898925f 0x161c2ce8449083e 0x10141db85e09133 0x1c0a44cc56d1132) (w 0xed42e7470387d2 0x1d5407e88989263 0x96c224856d0056 0x1d562f585870b3a)) (q (w 0x179244cc1b300cd 0x101444c85e10752 0x17ac2ce856d1166 0x22ce3aa85870aa6) (w 0x19c0d983ab0bc9 0x154c2c388b30cd6 0x22ce2ce85eb0eaa 0x6c4499c0ff0951)))) (q (q (q (w 0x84407e84ce926b 0x167445989350672 0x17ac3aa85530ada 0x23f428743398b0e) (w 0x104c38183c88eab 0x1c0e44c85528827 0x22ce20a81e70385 0x1f22053c0a70cb9)) (q (w 0xc1c1a349358056 0x802183c40b081a 0x10620f2c1e503d2 0x75c3e043478f5a) (w 0x77e09b81de8817 0x107c01583a90f91 0x24d2206c5870892 0x1f062c38449083e))) (q (q (w 0x11241db881b0aa5 0x17943e0858704b6 0x1bda206c59d081a 0xeac335806701fe) (w 0x1f062f5859d075a 0x24ca3e4c3b90e05 0x1f2433580670376 0x1f042f285870b3a)) (q (w 0x10362f58587081a 0x104c1bf82390ed1 0x19c0d782810412 0xe9c2a985e302ce) (w 0xce401583ad0752 0x103412d8449083e 0x19e2c3859d0bd6 0x1bd211cc3b30e05)))))) (q (q (q (q (q (w 0x161c11c85e304b6 0x19c2f2859d0bd6 0x8e602a88ae80cf 0x9a219cc16b11c9) (w 0x934128837f830e 0x104e073810c881b 0x1c0e144828d0621 0x18223e0c1b10cb5)) (q (w 0x18923e4c41d0836 0xea4302481b854a 0x101c1f649338c26 0x24d61c1841887db) (w 0x15f249bc0e70cc5 0x100c2b94939883a 0x84424b493b880e 0x22b4281493d893e))) (q (q (w 0x1bec3e984c2915b 0x1bec10b84c68fa7 0x23f405084bc842f 0xde420c46fb8612) (w 0x131c13784c086f3 0x4a4006878e8983 0x1f463e8824a8f1f 0x8e22a0c5410495)) (q (w 0x43410042398362 0x166c02a84a2927f 0x11b413786649283 0x13dc13386129287) (w 0x251e1048418928b 0x252614086371289 0x252e07380e50a59 0x16420c9c2530325)))) (q (q (q (w 0x24fa4a6c613083e 0x1bf4305493f8222 0x253e0f889188dfb 0x24624a8c271050a) (w 0xfd42ec4919825e 0x255612c849892a7 0x2232214c4290829 0x101444e495787d2)) (q (w 0x184c20e8606913b 0x206e203881a92b3 0x256e2ea839d0bad 0x15b233fc67f0bd5) (w 0x257649d85e1080a 0x1b142f083ff0c01 0x257e13782828d8b 0x258628d83f70a25))) (q (q (w 0x3400380110921 0x258e0c2878e8023 0x259620083fd0ae5 0x23b64b288ed0af1) (w 0x17524b3c4210c19 0x9da4b4c585084a 0x1094305496b82ce 0x1094282496d8b2a)) (q (w 0x1ba428b496f8a2a 0x25c60f683e28dd3 0x165a4b9c41f0b1d 0x15d24bac425083a) (w 0x181a4bbc563084a 0x14724bcc59102ce 0x14124bdc515083a 0x17f24bec58500ae))))) (q (q (q (q (w 0x108c28c497f87fa 0x227644e85029303 0x215642a841f0a89 0x108e211841f0c2d) (w 0x108c2cb841b0b25 0x24be49785868847 0x260e14982d5022d 0x14c2008c5f30021)) (q (w 0x100c302498587f2 0xfe430849878bd6 0x256c21649898bca 0x2354215498b8bba) (w 0x25ca46ac5eb0bd2 0x10942c8497392ea 0xa943b5498d8c0e 0x263e00f85288ed7))) (q (q (w 0x1f263e489670c2d 0x259e4ba89730c19 0x165218dc36b0635 0x18024c8c58d07ee) (w 0x18524c9c3f507ee 0xfd425b499587fa 0x180a25ac4b5132f 0x1842301c993132a)) (q (w 0x176a4c9c60f07ea 0xff42ff495392a6 0x18124ccc60f132b 0x1c473499b87fa) (w 0x512094c00d0252 0x23ac1eb48e78052 0x180a475c60f0c0e 0x106c2a2499d8752)))) (q (q (q (w 0x268620d85ea933f 0x268e2fe84030bc5 0x269614982d3127d 0x269e2ff84030bc9) (w 0x26a6279840309dd 0x20e24d5c1950775 0x235a4d6c93f0282 0x65438e48d78182)) (q (w 0x132e05684ca8e3b 0x1bea486c34b1219 0x3c13a46fb83de 0x227e184889e84eb) (w 0x211a11ec02b0479 0x2343a94847865e 0x244620389108ea7 0x1fda31ec1cd0c79))) (q (q (w 0x113c31b49af84da 0xf3622583cc9363 0x20aa311c26f0c45 0x7a4465482b884a) (w 0x122e1a2848a9197 0x9fa384c2790e11 0xccc221427f84de 0x23ae1fb88ea9367)) (q (w 0x244213ac01304e9 0xac0e4491184f6 0x20ae015882a8393 0x23aa4d9c27d1365) (w 0xf441948eb92b2 0x2f405b810e936b 0x184447585fe936f 0x26e6181888291d7))))))) (q (q (q (q (q (q (w 0x124433187a90919 0x1e3a3d4c495002a 0x261446949bb8316 0x26160da864891a7) (w 0x26d24dec18502f9 0xa942c249bf8016 0x107425849c18b1a 0x6d446e49c38972)) (q (w 0x135421284c4938b 0x27261528650938f 0xf324e5c29507c1 0x195c2e743cd873a) (w 0x273617988468caf 0x273e2cb86f50b1d 0x16ca4e8c86703c9 0x74c08847038e06))) (q (q (w 0x16441e6858c93a7 0x184a1e6c58f0b2e 0x275e30789d58836 0x227a4ecc41b0c31) (w 0x81443a813d00d6 0x30446b80f303a6 0x1dea43ac30904ea 0x47c0ef43db87b6)) (q (w 0x227e151865083bf 0x1da24edc2fb08e5 0x2604282415382a6 0x27760e981609303) (w 0x22da349c0bb0d25 0x12440a489df843a 0x69c23c41498cca 0x21fc46d88bb0c86)))) (q (q (q (w 0x11e649281d502ae 0x1d3c27f863d1175 0x18b429449e183aa 0x37c4f049e383aa) (w 0xb5416983ba93c3 0x5e4428836e93cb 0x156a428c0e713ca 0x24fa2adc5a704de)) (q (w 0x2496492811311b6 0x279610380950f55 0x18b60e9862d0ead 0x7544f3c17511e9) (w 0x9340e9810e93d3 0x2d405349eb849e 0x27b60728490814f 0x2ec3ab49ef81ce))) (q (q (w 0x5dc0e9825093e3 0x27d6338860293e7 0x1a924fbc06b0c9d 0x37c24a49f9816e) (w 0x6c432449fb81b6 0x141c34a864e8c93 0x75c35183e693fb 0x2806005883293ff)) (q (w 0x215c4f58a038086 0x1f3c4f547118e22 0x2c16a88328f9f 0x1dc604a87709067) (w 0x2702502c86f0b35 0x23424e0c8cd083e 0x107c2ee48d18122 0x226c4be8057140f))))) (q (q (q (q (w 0xb1e16382b89137 0x1c4442b803b0c9d 0xa04317823a9413 0x20de35888368c5f) (w 0x1e3622084330f19 0x1c6441b84e70b2e 0xee416e80ff0082 0x20f425340e981d2)) (q (w 0xcbc07f84ed0b0a 0x1104219804100ce 0x129e07486e10cd6 0x6ec19788370b09) (w 0x1bac020883d80ce 0x3fc25386df075a 0x1e32074c0e90cd6 0x137c28b84a78366))) (q (q (w 0x13bc25385e48f1b 0x1e36020878d0662 0xee435683ab0cd2 0x3a40718a0b8cd6) (w 0x30c194831681d3 0x188c36f40e981d2 0x1cc02082090dc2 0x3fc07c838f00e2)) (q (w 0x3a60748433017a 0x283628a83310bc5 0x24bc2c3837709dd 0x3a450545878662) (w 0x19a43c686ac81d3 0xc6449187b48f1b 0x24be00480e90186 0x1b82507c0fd0999)))) (q (q (q (w 0x18ac26a4a118c46 0x236c47c4a138c16 0x285e47880e8942b 0x3a4159c0c30565) (w 0x144419985d09433 0x243da83189437 0x144c19985d28f6b 0x145c19985d6943b)) (q (w 0x286450d87b4943f 0x1eaa510c0e90186 0x1409e807103c6 0x288450c83bb0186) (w 0x1ed20f1ca1701d2 0xeac50d80e90186 0x1c9c3d541e383c6 0x3a450b80c3000a))) (q (q (w 0x92612483188e4f 0x30c0f1872701c6 0x78e07482b501d2 0x174415ac3730fe5) (w 0x17dc2f785f3095a 0x3fc0208a19125e 0x1c6c37944ad9442 0x30c25687b48e4f)) (q (w 0xebc0f183a701d2 0x1c6c3ce40e983c6 0x141439b84de83c7 0x104033871d0662) (w 0x31c32184330202 0x106445d433181d2 0x5140ff811f02b2 0x27fc06380d30662)))))) (q (q (q (q (q (w 0x13fc1dc86ad01d2 0x198c36c80148663 0x12b621c84330922 0x1b6621c88c109cd) (w 0x10cc10480ff0d65 0x1ace19880410882 0x47c08e868107e5 0xf8c35982010ed2)) (q (w 0x1f9c2ca468189fe 0x18ac2af84b70c32 0x1c6c1ef82e7082a 0x38416980ff065a) (w 0x1a040ea811103f6 0x2b405b80a501d2 0x2961dc83310082 0x145c28287f109bd))) (q (q (w 0x1ab44f186690b0e 0x28341dc80e90866 0x6cc41b4331814a 0x161e23685250922) (w 0x161a334c0e10eb1 0x19a402080e913c6 0x102c05283310772 0xcbc29640a589fe)) (q (w 0x1612198c0e90e3e 0x19c19784ed0e6e 0x20f436f45878866 0x19ac02080ff0d03) (w 0x942356c0a50dd6 0xeec35686b382ea 0x13fc205833101c2 0x1ab23cec0a50cd6)))) (q (q (q (w 0xeea356c79d03aa 0x38434d479d814a 0x19ac356879d0cde 0x3a427f840b014a) (w 0x2232356c3b1014b 0x1d3c340479d8d62 0x2dc19880e101fe 0x3da198c66b0082)) (q (w 0x1a0607481d70766 0x1a6c3a7861d0b0d 0x1a0433780e101fe 0x19ac37580410662) (w 0x29607480a50d5a 0x19b4198c8a30541 0x7ec4d2872d08e6 0x102c36080e90182))) (q (q (w 0xc5c17d873f07ce 0xccc296458785f6 0xcc44ed461d8902 0x3040fd861d001e) (w 0x102c1f38587062e 0xcc617d86c101d2 0x161e28e83330bb9 0x10e4020879d0db1)) (q (w 0x23dc1f283e90cdb 0x186c15082a70b0e 0x30407487330226 0xcc414b84ff062e) (w 0x1a0605282fb0d82 0x7ec20b86210d75 0xa8c19a868107ba 0xa9c50f8a1d1212))))) (q (q (q (q (w 0xc5c060861b0542 0xbec3608331052e 0xec427f40a5814a 0x1c5c4aa84a087bb) (w 0xee43c644178502 0xc0c19646818cd6 0x198c1f584ac8d5b 0x129c03444ad81d2)) (q (w 0xc9c08182ed0082 0xb143928315016a 0x125428f87bd0926 0x138430e8663095a) (w 0x294074848d0922 0x12b634086930d02 0x3a434983b10c39 0x12e2256c4ad0d02))) (q (q (w 0x13862cb8561130a 0x40a3c6c0330595 0xa8415382ed00ba 0x2d4256800f0f3b) (w 0x20c42fb47bd8d02 0x17cc2fa85f10bf6 0x1e722fac0a50f7a 0xb4c00785f51246)) (q (w 0x17d634080b5095a 0x10e421988df084d 0x17c449185fb073a 0x1c9415085f18be6) (w 0x3c34080a50bea 0xccc2ec45f5895a 0x145419985d48f3b 0x14663ce85188f7b)))) (q (q (q (w 0xcdc50f81970d5d 0x28743de80a50a32 0x10e42198426832f 0x1240b680448f3b) (w 0x40c48a805b001a 0x65c3ce83e9082a 0xe0c1948327016a 0x147c1b88881104a)) (q (w 0x12b400782a1073a 0x146441886bb1436 0x287c2c387bd014a 0x19b2024c5f50d02) (w 0x1aec1f583b310a2 0xec42c380a50a32 0xf0a0b6c4ad0092 0x71403f41978866))) (q (q (w 0x5ce01b803b02e6 0x6cc0b9839b06dd 0xe0c16480410206 0x2d40b6851f06e2) (w 0xecc3578851102e 0xec450d8a1f0542 0x3a4219804905aa 0x2c0078681014a)) (q (w 0xa4418a4049895a 0x18ac266416d852a 0x7160b388ae82e7 0x24fc10380ad0461) (w 0x46c08b810d0222 0x10e421987a88523 0xf340e2875e8737 0x16520e2c441043a)))))))) (q (q (q (q (q (q (q (w 0x284c0e2855f015e 0x104173871b0a56 0x3e407e80ff009e 0x12405b80dd13f2) (w 0xb4c35640af8762 0x2bc1cd81c581c2 0x2941d8804901d2 0x19a43498672815f)) (q (w 0x2bc1cdc3090182 0x176a057c04901d2 0x17a20b9c32f02e6 0x6ec0b985e10cae) (w 0x3f407f80410dbe 0x2bc37580490866 0x47417481b8815f 0x205c07b8a090ff6))) (q (q (w 0xbf407e829113ee 0x30443e8275062e 0x29407480af0612 0x23cc02040af8092) (w 0x124424983b1002a 0x29407481c50cc6 0x78c0e141738092 0x3dc07f81cf0082)) (q (w 0x5cc05b80dd13f2 0x29407484410866 0x3a41cd80af0092 0x99c16841738092) (w 0x6e62ee84ed12b6 0xcbc27787510bd5 0x1ab402082d50372 0x3fc36f80e10dd6)))) (q (q (q (w 0x1d5c4f241b98cde 0x1ec1d981ab1106 0x2dc06e80f901fe 0x29407481b90016) (w 0xada0dcc1730092 0x30449183190ede 0x3a405781730372 0x257a024c049014a)) (q (w 0x10cc20b40a584a6 0xeac02440af8882 0x133429e84ec82e7 0x19c19785dd0bb6) (w 0x19ac22080fd0082 0x176c3eb85848373 0x70e033832f0bba 0x3a4205866f13c2))) (q (q (w 0x18fc02080fd05ce 0xeb433580ff0dee 0x1c420e2c1730092 0x7140dc80e30e1a) (w 0x10407484410866 0x1241d680ff0dee 0xca0dcc1730cd6 0xce1be82cb0f76)) (q (w 0x71600780130cdd 0x3fc15080330371 0x177c15d804901fa 0x3a40b981c50cd6) (w 0x161435083768067 0x1c0428241b989da 0x10cc0dc833309be 0x1ef41d686af0872))))) (q (q (q (q (w 0x14642c383eb074e 0xcc024863f0662 0x71c42041b982e6 0xbdc3ca41e384a2) (w 0x78c021832d0523 0x1aec1f581b901ce 0x14642c382a10f6e 0xe9c31f87bd0662)) (q (w 0x3c50e8a1b0092 0x5cc01986930c3a 0xb1415b41b981d2 0xc640c883c903c7) (w 0x215c07b87fb0ffa 0x19cc01d806b105a 0x21f434982fb0c9e 0x30418b83090092))) (q (q (w 0x5cc01980e90372 0x19ac024c3b50067 0x6e60e1804082e7 0x5bc134872b13a1) (w 0x7543738671049a 0x70e07183af076e 0x10cc46a832f1315 0x70c38882530872)) (q (w 0x1040d981b901c6 0x3a41db83af0dc2 0x3f417386eb0066 0x9fa0dcc1730092) (w 0xcbc36c84ed04b2 0xfa410486f70dc2 0xedc0e1804100ce 0x147c208841901fe)))) (q (q (q (w 0x10cc15081b906f6 0x7142ef81730066 0xcc1d480e90092 0x186c418851881d3) (w 0xcc0b682a1055a 0x1ef450f8a1b01d2 0x18720b9c0490b0e 0x14120dcc00f0026)) (q (w 0x5ca0e2c5850666 0x12435d8033075e 0x49c09082308093 0xab432c82a1040a) (w 0x30413a80fd0632 0x3a418480330092 0xdec30d851e8093 0x248c0b682a1055a))) (q (q (w 0x12607480330092 0xce02483a90065 0xcc28183330ad5 0x3a600481b88093) (w 0x5ce02482130081 0x28020dcc729143d 0x1bec3aa42b785a6 0xfa41ce879c85a3)) (q (w 0x1aec3db8415143e 0xcc6104858702e6 0x1ef41d48831143d 0x4bc35743338b0e) (w 0xc5c04d8813075a 0x287c1488a1d0092 0x28742c383eb1062 0x712148c3330f7a)))))) (q (q (q (q (q (w 0x34c41482eb0392 0x26c3ce83e9082a 0x20941ce82fd0652 0x147c50f837b1102) (w 0xcc14886bb0f6e 0xcc42c380490a32 0x3a450d82a10f7a 0x1abc33b81c48393)) (q (w 0x287404d83b3049a 0xfc41bd882503ce 0x105420c83290f72 0x11040b986bb1146) (w 0xa840248519087a 0x8240e48a1b01d2 0x28741d381b882e7 0x72421e8433075e))) (q (q (w 0x14642c383eb02e6 0xecc37f86ae8373 0xdec4128a1d0136 0x11040dc86bb0a3e) (w 0x3a41508049087a 0x5ce0b981c91436 0x15f42bc88310ae9 0xec402082130aee)) (q (w 0x6e60b980330756 0x15f427284a70a8d 0x257a0e2c0330aee 0x186427d855f04ce) (w 0xf642c741c98866 0x65e0cb839d0c12 0x1bc40cb84e10c19 0x10541f487b9049e)))) (q (q (q (w 0x1c641b881c50392 0x34403c80410596 0x13c00f80c50202 0xc9c19483b905da) (w 0xec418a82f705fa 0x5b415082a70e4a 0xb7401983ab103e 0x1e610481b902e6)) (q (w 0x40402087190509 0xee4176801f018a 0x1c9418a82fd064e 0xec42f882a1054e) (w 0x110421983ab02da 0x5cc03c82dd0066 0x228c069888e80f3 0xcc4038473011a))) (q (q (w 0xbec36082a1062e 0x1e4074863f018b 0x4bc0ab884481a3 0x1aec45182091026) (w 0xcd40688a1f0c42 0xc5c04d8441018a 0xab450e82a30092 0x1b0407482a10c36)) (q (w 0xa82024c07905f6 0x5b417d86c10f96 0xbb2024c0790092 0x1245054079864e) (w 0x127c40685628093 0x1262062c5770afa 0x2232068c4f70e2e 0x13c4427826711be))))) (q (q (q (q (w 0xa841a4834f0bf6 0x3a60b680410872 0xa820b9c32f0bb9 0x3a607485df0daa) (w 0x65e088811b1175 0x110407e87d30d99 0x13ec0dcc0490066 0x2e43c341c98c32)) (q (w 0x65a148c04903cf 0x22fc24c41978226 0xbae21c85370972 0x5220cbc291032d) (w 0xee42e4854f0756 0x3a4004800f0026 0x17ec41f84f081d3 0xb9c07482a10ae2))) (q (q (w 0x124019804101fa 0x52641a80f881d3 0xa7c02480bf0f69 0x16420cbc29d032e) (w 0x1e842ae429f8ff2 0x5cc2f543278da6 0xcc638b86ea82e7 0xcce277832f09d9)) (q (w 0x38427f83930e61 0x65c18b8473055a 0xcc17d88f10c36 0x1b4c35b41978092) (w 0xbac21c8327111a 0x1041d6804901fe 0xab40dc80d0855b 0x10407f80330fa6)))) (q (q (q (w 0x1b4c2b041b98092 0x184a156c041075a 0x10cc0dc82ad0c4e 0xcc3e982eb0882) (w 0x3f40cb804101fe 0x1040e480e90092 0x10cc1d68a1081d3 0x1f4c19841978082)) (q (w 0x1b7c0cb80330082 0x3f43e980ff01d2 0x3a601980490082 0x10cc01987d30509) (w 0xb7407f87190882 0x3f402080e90772 0x99c3fb40e98092 0x186c0b68814832f))) (q (q (w 0x1bac40c86da8373 0xebc0dc833302e6 0x72602084330752 0x13fc35f88571005) (w 0x4744c1811704d2 0x104439883ef045e 0xc5c44088a301e2 0x23c4148816d0ec2)) (q (w 0x12407e803305f6 0x10420e4c9230392 0xa46020843912ae 0xa441be87db0dd5) (w 0x1b7c0b982a104ce 0x248c0e486d50666 0x10407f84410866 0xcbc2b541c98092))))))) (q (q (q (q (q (q (w 0x3a2148c0330ada 0x1bcc02041c98392 0x15dc1ce881c855b 0xab410482110aea) (w 0x15f2156c0410066 0xeac38c82ad1022 0x3fc07e803305ce 0x1241d882dd0082)) (q (w 0x7260e480e90772 0x49c090822f0d91 0x314057829e855b 0x10407f80d10066) (w 0x1ee441440af8092 0x31410880ae81a3 0x2fc07883bb1152 0xa843db837b104a))) (q (q (w 0xb9c02080ff02da 0x3f406882ad0a3e 0xa42057c0330092 0x3161998173032e) (w 0x1042208433015e 0x2be02480fd05ce 0x139424f87510aed 0xecc39382110afa)) (q (w 0x3fc0b682a10f6e 0x3f415682e70082 0x31405780330092 0xb9c02084410866) (w 0x724074804901fa 0x1c643c181c48067 0x110421983ab0772 0xcc16e804101fe)))) (q (q (q (w 0xce02480fd05ce 0x10606d80df0921 0x3e2024c25304fd 0x31605f80af80e6) (w 0x110a068c0e10ca9 0x85c2b240e98066 0x112c222861282e7 0x8c00f8318832f)) (q (w 0x11142238610838b 0x9fe05f88008393 0x3a2148c1670471 0x8243d2429f880a) (w 0x16ac1fb85a2855b 0xbae0da870885cf 0xc9e2e984050ad5 0xcbe22384490b4d))) (q (q (w 0xcc62ff84050aed 0x1862199c405093d 0xfdc2ff4197832e 0xf3602a87088737) (w 0x1ad412c83f709f5 0xe6e1cd861087b3 0x11621ecc23307b1 0x30c3bb441784b2)) (q (w 0x10e631c85a68867 0x1aac30c844d0b59 0x110646e84a2887b 0x9bc3ef44438e3a) (w 0x65e0e481968897 0x7261ce8447084d 0x109e0e8816b0a75 0x932226c929111d))))) (q (q (q (q (w 0x1c52213c24f084e 0x1c242b244598c9a 0x16b2249c8530b46 0x43a197c32f109a) (w 0x12b612884a782ea 0x13862ff812f0aed 0x209a277c1bb0d79 0x18d228cc4a30e3a)) (q (w 0x185201fc7c3007e 0x15ea1fdc3fb0802 0xfee1fd857907ea 0xc3a185c0330615) (w 0xcc188430f8066 0xb8601982e08623 0xb7a171c03305c5 0xcc17242df8066))) (q (q (w 0x14ae01986d085cb 0x21229bc0330e81 0xcc19e40858066 0x14f60198766867b) (w 0x1d2209ac0330269 0xcc38145878066 0x177e3db82a08067 0x185a2f4c8470c01)) (q (w 0x272a2f8c5a90892 0xb4428145f5852e 0x11242ce42d191fa 0x11242b246098bd6) (w 0x112426e461d8afa 0x11242d14627898e 0x11242d0462b8c0a 0x11242cc46398bf6)))) (q (q (q (w 0x28418746558b9a 0x177402a84b88caf 0x166a335c9410892 0x141a336c5dd0892) (w 0x189a337c51d0892 0x28c04f861d0452 0xaae15583c88cef 0x13a42bf825d1055)) (q (w 0x11c2340c5ad0b4a 0xc7c16c82f50bf2 0xb94171807d0892 0x40c340830f0066) (w 0xfb430e82290c4e 0xc5c3048677054a 0x82421881c707be 0xce337866d00ae))) (q (q (w 0x19dc17ac2a50621 0xf9c40382f70c12 0x18ac336833d0066 0xe9c1d5863f075a) (w 0xef421a84310752 0xc5c2f540338cde 0x18740e383df07da 0x64418fc6350496)) (q (w 0x11c62a286391376 0xf240c68185063d 0xf2218fc54508e2 0x4740ad84718746) (w 0x18741f682a882b7 0x92c31a81c707be 0x6160c681850553 0xf244dd81910551)))))) (q (q (q (q (q (w 0xc7c2248863030a 0x10441f786390066 0xce33784190412 0x201c17b82f50c11) (w 0x34c11781fb07ce 0x106421880330136 0x1e32019c41107de 0x30405e81858576)) (q (w 0x183432484b88553 0xb2a15dc5ad0b2e 0x15fa18fc0230036 0x112427485a506ee) (w 0x3e406b80e30576 0x1cd40c242bb863e 0x8bc154866b0576 0x56c01980ff01fa))) (q (q (w 0xeb4336862b067a 0xeac1d3863f0752 0xdf4208841907de 0x195431c82a1057a) (w 0x1632019c5f1086a 0x13ca0c2c4f304ba 0x9762c6851304ee 0x22da13bc92d0951)) (q (w 0x112a154c1b3129e 0xedc19e42bb84a6 0x1fca1bbc44b063f 0x1052224c41906e2) (w 0x13e22f8c2230f3e 0x10541f486170f32 0x18262d484370862 0x10fc30b86cd09f1)))) (q (q (q (w 0x18262d486090412 0x16a430b826709f1 0x18241db86028c3b 0x189c41d855c8c4f) (w 0x16a425a843f0c3a 0x12d608084310c12 0xc7a30ec6091339 0x874301843f116e)) (q (w 0x136430486150b52 0x12d630e860f096a 0xce20b0c1cf02c1 0x8143d581ad044e) (w 0x14061813d0ef2 0xce61d6860e839f 0x31a304c8250709 0x66230ec0030016))) (q (q (w 0x1a8c18b414d829a 0x5460a8848a8333 0x3a200cc14d0031 0x37c3ec414d888e) (w 0x122e1d9833c888f 0x243a2c3c26f0b0d 0x18ae166862780ae 0x169a324c2670895)) (q (w 0x1c74424466b939a 0x1d3c419466d8b4e 0x2dc05e886b0cca 0x14e407b466f8182) (w 0xeb433585a28a73 0x22d43334677876e 0x131c04f85a3123e 0x128a340c50710c2))))) (q (q (q (q (w 0x169c0de86a19392 0x21941d68667035a 0x16ac111822710c6 0xac2bf86810646) (w 0x118c280891f0a0e 0x1a062d18861098e 0x21ba351c1d30dd9 0xc8c18746ab876e)) (q (w 0x1ade1dc85008d5f 0x1aee0e982471371 0x802360c0e510d9 0x190c0ba86b70d76) (w 0x15fc2318501026e 0xc8c46346c98056 0x6b4263815d0d32 0x4dc21f801f0162))) (q (q (w 0x1adc2cd86ab0b3a 0x57604d850108c6 0x1a6625180530ced 0x19944da81ad0382) (w 0x190c28386a302ba 0xac2bf859d026e 0x118c36486b70b36 0x140409b82050a02)) (q (w 0xbcc171415d88c6 0x14041d9815c8d57 0x39c026804482bb 0x14c17982e1059a) (w 0x141c0d181c10946 0x169c1dc859b023a 0xac2bf8175075a 0x10ec1ed404d8a02)))) (q (q (q (w 0xedc2d18337087e 0x5d402681ad007a 0x277433287ef0b4a 0x190c2d48201038e) (w 0x814061802b0afe 0x118c0ae8501026e 0xeb437a85a6809b 0x39c3e785ad04a6)) (q (w 0x15fc00184630b32 0x140443485010056 0x5760ea88f480a7 0x22c39f89f309fd) (w 0x190c332813f0f9a 0x30c33241a391f2 0xb86015857f13ba 0x199219bc20508c5))) (q (q (w 0x14c19b813d0d96 0x118c280802b0afe 0x3944f986c0866f 0x6b40de869887b7) (w 0x141c2d088e50d76 0x4f400f83b30b3a 0x118c16e83db0cca 0x804015857f0a02)) (q (w 0xb841ed8665027a 0xb7402983370346 0x118c280802b0afe 0x13648f8667009a) (w 0x80c09e81d30219 0x217442d4053840a 0x1664103813d021a 0x118c280802b0afe)))))))))) (w 0x347 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026919682631073927),(6,1026919682631073931),(8,1080962878159519856),(10,1053922586415644778),(12,138851822311340741454767479436266256547874),(18,10603716638),(21,516155),(23,6494015102006911402119),(25,136905371951218),(31,1094478076094898315),(32,8855279415932480438384),(36,6973445756352400326703),(38,101165673480255),(41,58639802162356030840946826),(44,7932924197847889485967),(49,932325396946477086),(51,14362820694),(52,932325396946477102),(60,116012369887374),(66,102158585702496302587871302),(82,851250702679670831),(83,6752197464743073595478),(87,932332544376094855),(98,968387730009702535),(104,129206710427787),(116,70376932425790),(121,118209916428351),(123,8486326530506415587462),(131,10994736881380184383498),(132,11289920815357093109778),(134,873790146729820294),(135,873792345753075846),(136,873796743799586950),(137,124804368777350),(138,14905419600110310195234),(139,873791246241448070),(140,873793445264703622),(141,873797843311214726),(148,1026919682631073959),(153,10847144907794660253702),(154,70377133752379),(161,75264192600716640523985070),(162,1035923583082487942),(163,55012618834602977764950150),(164,64684246680382504472526987),(166,563017031550378046),(168,297137347494716231541116469282),(169,8486331036855090684078),(171,1859759),(173,1085496168627511465),(174,1094477526070542475),(176,968375087236817043),(180,13282196222757367775272),(182,1761475),(185,1116992773347082297),(189,1053944579064430763),(190,1053937981860438154),(194,1035930177266040893),(201,8707655931444491026493),(203,16644964481),(204,8486470648443270512787),(209,6567752541454358544447),(219,123616834470152191827386402),(220,133606166790359),(223,1040432681274720431),(225,1094501715594895519),(226,14429577351),(228,563017031416160363),(229,1522279351851835410),(231,5050919223204984701856975389048967),(237,8966135551548611543186),(238,1089971177462849682),(239,8929061902373466005673),(241,1049465170840576134),(242,103916131229862),(243,133605092483219),(267,136349642858551),(271,2434136757675242939008448914014232),(284,355820107844632593),(285,549472143847866394),(286,481918149437243418),(287,72542006253456163523870832),(292,968361341395058823),(302,69520097528272415678234666),(309,69823878640316744065187990),(313,36573806464478319221088278),(314,107214665932886),(315,7895918111459421577231),(319,7932973748439779303562),(328,3947959051882494025745),(333,122408203798455938494070850),(335,576527829425438775),(340,35969712453515984687718431),(341,72846488539921029275222168),(342,9187055078187324637241),(344,127008023134415),(345,118211393020039),(346,4464621029225755320337),(347,1089988771460898955),(348,1035945575462789254),(349,851250705901035567),(355,1035945575395172486),(359,1486246156249423882),(360,963870386419859479),(363,128656686538890),(367,43985767317574),(369,43985767284750),(370,43435675926542),(371,136354877857856),(372,136351858401432),(373,4169428061659701846030),(378,4353895519991332724758),(380,194621209395299),(383,1094492920844198035),(385,133055269986450),(387,7545373322689643506665528953864244),(389,531473140380483654),(390,396364601467789343),(391,531473140380385302),(392,531472590289027094),(397,8523418197380820164758),(399,15502655534),(403,1035941176207663182),(407,1966209),(408,1080990366620901488),(409,819734305005428752),(412,133052651946096),(414,11677450286),(415,16242229475),(416,16242262243),(419,9187523454194013421628),(430,4353895526038982221862),(438,16645005501),(439,1090000867967975594),(442,2271889873848535090615370251567138),(443,8522972284932885823548),(444,136905372786872),(447,12685050027),(450,1080992019110232232),(455,101167351849095),(459,8670992143371883397274),(461,1117024664419229808),(464,563012082808250445),(465,15906717868),(466,16108069053),(486,3800385093794521276433),(491,36876591452328371157786674),(492,9150620953899537244219),(493,62266579616691919080546442),(494,15436898511),(502,391843957598208031),(504,16443654324),(505,16645005492),(509,136355683680375),(517,133605830877331),(518,102816418250906),(521,7158178965549248299142),(523,576496490391207965),(529,16241868923),(531,73450656103665879947215002),(532,1121499123901980851),(537,118210990366855),(540,131948912025659),(542,2031745),(544,43525941701110664744402992),(545,594254744798683642616324030511),(547,1058448728715944075),(548,9187307273166501978129),(549,576522879072960559),(550,7933045807684426907800),(552,2312442300355490579888528234397714),(553,15089887040847405711394),(554,3318025),(555,3318029),(556,601709588411321238805166506118),(557,14499591230488700059682),(558,14647165183078376472610),(559,14794739135668052885538),(560,68723839295544),(561,12215107647),(562,3318099),(566,783706608773414958),(567,14315123807345938333762),(568,1085496168627437740),(569,136355751149778),(570,15052993570294320398402),(571,3187019),(572,1117026310801514671),(573,3187027),(575,3318105),(576,711649014735487006),(577,1035908187906162790),(581,15771090990),(582,1089951383434608754),(584,1080944184179867760),(585,69520835506141543776256047),(586,1116972981198831736),(595,7158178969948368552070),(598,58639802135330033620893830),(602,16241320050),(607,16712089832),(608,95667712679960),(613,824246153117777944),(624,8855473083357954695207),(631,4722875425365424332817),(639,15705358563),(640,11678236735),(652,72540862194990537928728614),(655,136905439903972),(657,819735405792378934),(658,837749804301860922),(660,1094477526070509718),(661,563014832325402686),(662,927821796849270862),(664,963869287847886934),(665,222109000089699),(667,68727597850686),(668,8486326530506415587471),(669,1026919683100868776),(670,12483674158),(672,8633923006042299809964),(674,98967590600828),(682,7895918115861830975631),(685,131953073193023),(707,549504033309073455),(751,1121529364297318594),(756,73148498102417163108868110),(760,136901480063142),(762,16376553667),(769,136355684073591),(772,8855486620552029077654),(781,16309215430),(782,963857191877664907),(783,64878166204451),(784,544997684231815238),(785,576496490189807633),(786,4353895526037841174575),(787,355825057190502431),(788,12215238719),(789,914274159763513375),(790,69520134534379144305860742),(791,3712052378170168827655000110358554),(792,9187577558973267345608),(793,3800308532600855978026),(794,1094478076094898346),(795,4722875425365827190831),(796,1876097),(797,1117019159747502185),(798,8966135536155247419546),(799,1974499),(800,136354878636151),(801,1094477526137757862),(802,136353804632183),(803,136354878374007),(804,4722929494949835956253),(805,102266258858047),(806,8965991420966902775942),(807,968374535870169230),(808,508950193300037649),(809,4722875446807444709393),(810,1597569),(811,4353827965996116664345),(812,127008022782102),(813,576496490458251295),(814,963850593868234838),(815,100065357193279),(816,576496490458341424),(817,80273610948732),(818,80273610948672),(819,5235015726),(820,113810125013131),(821,72539349598013537235640334),(822,594254744909323559267765444625),(823,8670811988389793030208),(824,1094477526070542490),(825,6752183951195412414550),(826,136353804157047),(827,6456752282400928702478),(828,9150639029324163661929),(829,117659958960192),(830,963870386419589150),(831,117659959001207),(832,569508337015462782336787546175),(833,1121496924475826326),(834,68727597850684),(835,1117010367815278650),(836,1117010365936230430),(837,133606032556210),(838,16309330098),(839,846779546229497995),(840,102815008735374),(841,14429905043),(842,716152614697943104),(843,716150965162065966),(845,788217356300238987),(846,842269348257251467),(847,14430003350),(848,43525498934205904325181471),(849,842273747041968275),(850,932341340804694166),(851,136355683164224),(852,133055269232704),(853,508950193299922958),(854,1089988771125084306),(855,4464643538427194843158),(856,4362575931),(857,842270998598467723),(858,1035930175722233917),(860,128649974521917),(862,576496490189815839),(863,133605092581515),(864,8634004070833780318346),(865,216198623187427342),(866,133056343752823),(867,1035930179480633371),(870,562985691710423069),(871,4722875449006467973137),(875,846779546565034131),(878,4612194984014454988817),(881,102816753819802),(882,12685050025),(883,73450877460088965743984778),(884,8855148803289835233310),(887,1117021357562339383),(890,68727060914236),(892,851250702679785528),(894,9150639005139001606187),(898,4722659250934244638749),(899,968376735967305887),(900,463901001410535438),(901,4353683833214512390169),(903,102816283967647),(904,599227663482291481173118107782),(905,932332543839166510),(906,8633918497494601515146),(909,1080959577744744497),(910,131951059410991),(911,824246153117778006),(912,752166015937077318),(913,68723772203067),(914,118211393167510),(917,16443220140),(918,133605092835482),(919,563012083009585200),(921,133605092679827),(922,16309215382),(923,576496490391142429),(924,67624327675960),(925,16712106153),(926,6715263390866586460175),(927,1094498968359362743),(929,963870387493060671),(930,544971293200973880),(931,103366643826847),(933,563012083009732682),(934,1099011914909311159),(935,8966176068551893532811),(937,103366643605651),(939,842273746773524627),(940,932332544376094859),(941,1022381993579307078),(942,14430126215),(944,8486470663288825381058),(945,109413756493959),(946,9187564044322335940742),(948,8486331036855090659496),(949,35667112104275346087731225),(950,1053941280395296874),(952,116010826260627),(953,1094503914618151051),(954,1080992019110232231),(956,968374537145409671),(957,115462278439051),(958,9187577491894534160454),(959,7932924197298468274200),(960,1094473127419191359),(962,1121523863249158325),(963,133605092409491),(964,1022417731398590602),(965,1053937981860438159),(967,1026919682631098536),(968,810743601982406719),(969,1094475876803010707),(971,4464643538428000198681),(973,6752292044734167334958),(977,833234654902861853),(979,118210789040281),(981,8929061901822569136274),(982,833236304170303548),(983,1089975025887764626),(984,73146911988722182323912850),(985,8929066404872709161106),(987,136905439977673),(991,8966176069101918019757),(992,4722659249833927499793),(993,1094478076094898330),(994,1094477525197996179),(995,73450729886136926427529384),(996,16242262139),(997,133605092876489),(998,116009685147786),(999,58639839069354977142194310),(1000,56826413405845960337514510),(1001,1116992773347090489),(1002,1058448728716075162),(1005,4722875425365827223569),(1006,837769594638655542),(1008,115462278439071),(1009,102816485294234),(1010,819754099772031039),(1012,1094478076094660755),(1013,73450582312183234219262006),(1014,1121529913046163637),(1017,508963937799643153),(1018,4501487493026295537711),(1019,4722659250934311739417),(1021,12685041836),(1022,12685041841),(1023,6899906535768877908119),(1024,873796744135131270),(1025,8966135548799832473746),(1026,4353949574183386660902),(1027,133605831139506),(1028,133605831139509),(1029,8929066404873044705419),(1030,563012080190840849),(1031,927840490828922958),(1037,3800470679781707800623),(1040,4722875425365357355033),(1041,4353900032386247614511),(1042,128107534688406),(1044,1121530460318908568),(1046,599232499111764944048062873743),(1047,508942495175229454),(1049,1090000316802752651),(1050,963870386017198219),(1052,7158165463547197513866),(1053,4722659250934311673873),(1057,927828394320977935),(1059,463918595744325646),(1061,1080966175754420251),(1063,134156727894231),(1065,927828388952268815),(1066,837768498281513083),(1067,103366643761311),(1068,846779545692659851),(1071,544999333566079032),(1072,12416393279),(1073,98967590600768),(1075,1099011915244781735),(1077,842260551895662656),(1080,87421576806458),(1081,549472143847800858),(1082,7932942225442484772927),(1083,788217356300238983),(1084,842270998598467727),(1085,833262149740863630),(1086,968374535870177414),(1087,1099011912761753775),(1088,8597218684474540802242),(1089,1053957775351300234),(1090,100065222320144),(1091,968370137823658119),(1092,128655075131455),(1093,7932924197847889428614),(1094,563017031415767100),(1095,7933045807683017572498),(1096,127004197077022),(1097,968376735967207559),(1098,950362337122140307),(1099,6494042137350181625991),(1100,563012080190840879),(1101,7600896314768699547663),(1102,1058445978594369566),(1103,896278453555552273),(1104,4722875449006535221265),(1105,1121514518809747640),(1106,842274297670262931),(1107,35667554911710304667295782),(1108,58639839069350577686372486),(1109,117659958689855),(1110,7600878300365559554063),(1112,576496490122706969),(1113,136905439510707),(1115,62126769504303),(1116,508942495712141337),(1117,1117026313418735794),(1118,73146875099735434166681735),(1119,563017031415767069),(1121,905332938991870010),(1122,100067302817846),(1124,16174759999),(1125,103916131229846),(1126,1035941172315086919),(1127,128655343706227),(1128,133605830647955),(1129,9150548929847785488503),(1131,968374537145278527),(1132,968375087236792473),(1133,9150679559526753444023),(1136,124806650757288),(1137,103366643826731),(1138,8412557571359201657000),(1139,1035937327380496551),(1140,8929151952371149840465),(1141,74962330121231253120090162),(1142,133056343490679),(1143,15705333935),(1144,16309215367),(1145,563012083009462301),(1147,129206710657163),(1148,1094477526137757831),(1149,68915671629080378624761991),(1150,963870386016215063),(1151,7896044219949998620695),(1152,391232578466561740325857394718),(1153,1094498966681591986),(1154,1035926881885814886),(1155,3800277003555106447374),(1156,133606300901577),(1157,1094502817858248898),(1158,133606300901530),(1159,355825057190371342),(1160,391843957598109727),(1161,38689795484596856615796783),(1163,58639691477383589836021898),(1164,3800385093794521276447),(1165,4722659247634904244241),(1166,10603733055),(1167,10603716655),(1168,4501275802401721540637),(1169,2040037),(1170,74962366776000577105117318),(1171,1099011913835569335),(1173,124806113878154),(1176,127007955009614),(1177,8322416742),(1178,136902688047273),(1179,842258352268427388),(1180,100063813394486),(1181,126456051982423),(1182,6715299469142836846608),(1183,7158165463545855164550),(1184,927820692370874383),(1185,783706608773414975),(1186,131948912058429),(1187,16712007737),(1188,8855013651871177310255),(1189,927844337978490958),(1190,131953878589552),(1192,316948618515069213453802922015),(1193,1117025762320244814),(1196,131957099815024),(1198,126458199982199),(1199,576496490458251311),(1200,1117019162029252638),(1201,1026919682966642856),(1202,126456051982451),(1203,15704998011),(1204,1053955574985613390),(1205,36876185371726380062203933),(1206,1117021362931589240),(1207,1053944577990287390),(1208,1094498966950027442),(1209,128655343722619),(1210,12483256427),(1211,1053944579600900150),(1212,8855491099955487432747),(1213,128653464657950),(1214,7600896314764337471503),(1215,1053968764628787306),(1216,1089973375009251358),(1219,126458199507063),(1220,1117024663345487984),(1222,1080992565912625264),(1223,8965959893569615552647),(1224,1117019163908300858),(1225,1117025764601946224),(1226,1080990362393010288),(1227,1116971880411979792),(1228,1090003066655006832),(1229,126452159668339),(1231,810742502201974899),(1232,117655999504470),(1233,1053968771004162154),(1235,1080990368768385136),(1236,126458199466012),(1237,1080992568866095151),(1238,69822624248208381566926986),(1239,576496490458308633),(1240,508942496181977135),(1241,4722915986900672438303),(1242,8929188004809816531083),(1243,7158160953350030549130),(1244,73148646126795141430788234),(1246,1053939631262097546),(1247,1089988770118361227),(1248,8486430117692468551751),(1249,128652525133840),(1250,4612194984014454841361),(1251,1053944577587634200),(1254,4169428079254035374094),(1255,1053944574969872442),(1257,7158178974346951868550),(1258,131949650665584),(1259,133057014095984),(1260,136347697217651),(1262,968376736571383955),(1263,544997681681260569),(1265,73450729886136376067539078),(1266,8929174493463661822102),(1267,102816284008587),(1268,1094477526070583435),(1269,58639839069354975732777094),(1270,8855279413732316332144),(1271,1080966725309087856),(1272,968376736504135827),(1274,74961887160654662267519095),(1275,7932924206644854997131),(1277,9150427321111833264248),(1278,64986515006251908035248158),(1280,1089988771125354635),(1281,1089988770118590603),(1282,1035945575864393792),(1283,113257952690235),(1284,599219805427552470343078731910),(1287,113260368609304),(1290,9150679559526753427591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577220,get4 s2577220 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577220 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166c25186770a01 0x1a04027807500c2 0x44402681f90a02 0x15fc23181d30b32) (w 0x14040d183b70056 0x217c1f585ac80eb 0x169c10485ab06e6 0x1341db85a3075a)) (q (w 0x68c0ea85a90a02 0xb86015857f08c6 0x6f4251889f0631 0x89c0e785a7000e) (w 0x141c17083ad0cce 0x74c2cc8111123e 0x1340d181d5039a 0xac2bf850108c6))) (q (q (w 0x71403a859d0b42 0x74c08880750b3a 0xac2bf85990346 0x9a43e7407588c6) (w 0x15fc2cc86e30347 0xe400184630056 0x218417480750a02 0x182428f41cf809a)) (q (w 0x2c1d683b7136a 0x5d433881cf044e 0x1684231804d0a02 0xac2bf80750072) (w 0x7e43fe81ac8073 0x166407382510f9e 0x5d401c800308c6 0x15fc026850100ea)))) (q (q (q (w 0x155434040398056 0xe40fe88610612 0x14041db804d08c6 0x30c4f3866480eb) (w 0x7f4015857f13e2 0x134231803903f6 0xf6c03a41cf8a02 0xee40e7859d0c3a)) (q (w 0x118c02688610072 0xe6015857f0a02 0x9440bb83b90d81 0x18a404680db0016) (w 0xe4015857f016e 0x1d61dc8628809b 0x10fc1db8a050621 0xbdc04d86290612))) (q (q (w 0xe403a80f11106 0x1d407e883480eb 0x18a41d980390612 0x3c613487c280eb) (w 0x13433283091369 0xe405e886b0ce2 0x73e015857f00ea 0x9440e68269049d)) (q (w 0x15fc03a80bd10d6 0x7f608e80390056 0x3fc2d384430b35 0x16b433785a50752) (w 0x7fc3fe81ad0a96 0x21ac0e7824f04a2 0x1d405e802b0afe 0x250417242e18072))))) (q (q (q (q (w 0x166c1708a0501fe 0x1ff40d6854b0612 0x63c02282cd03fe 0x9442d081fd11ca) (w 0x15fc43581cf049e 0x1d405e86650056 0x19c415b804d0072 0x2f4332886b0612)) (q (w 0xac2bf8075009a 0x18f407840458072 0xf2c50041cf89fe 0x199402280430612) (w 0x15fc03a80bd009a 0x73a0fec0390056 0x5bc0fe85a90386 0x19bc4358665008a))) (q (q (w 0x15fc0268075017a 0x1e42022c0390056 0x4fc09d88cb030e 0x13629486710f86) (w 0xb7403ac3af1371 0x4ec3ab8695136a 0x168413586e310c6 0x38c07c804d0612)) (q (w 0xac2bf80450072 0x1403980748387 0x44203ac0e30006 0x61c12881d3136a) (w 0x70c03a81fd8e22 0x3e41848599009a 0x114015857f01c6 0x38c0fe404d8072)))) (q (q (q (w 0x128c1d3866a80eb 0x1cc02f86951372 0x166403a8003000a 0x11407c804f0612) (w 0xe4015857f01c6 0x9a20e1c04d0b46 0x38c0e18251039a 0x7f601c802b0afe)) (q (w 0x7f4170c241040d 0x38c02280f90042 0x7f601c802b0afe 0xb2c1b883810cd9) (w 0x7f412688e50542 0x6c34a84a30a96 0x1402f80710046 0x3e421a85990b42))) (q (q (w 0xac2bf80e3008a 0x9a200dc1c30072 0x70c00d87111196 0x15fc07180450612) (w 0x14e200dc0390056 0x7542948671034a 0x38c07c804d0036 0xe4022802b0afe)) (q (w 0x6c43c86288037 0xac2bf80e301f2 0x220a011c039008a 0x197c01180950766) (w 0x18a435280f900d6 0xe407180450036 0x218a00dc02b0afe 0x80c0c381e902aa)))))) (q (q (q (q (q (w 0x75429486710f86 0x21c2011c02b0afe 0x239a022c0390056 0xc6432c87fb023a) (w 0xb741c7807b1412 0x27f432782050046 0x21d406088d713ba 0x11407f80f301de)) (q (w 0x15fc01c801b0b3a 0x10641b640238056 0x243417d815707c2 0x13638388571016) (w 0x3e418b80950cbd 0x3cc2cc804d04fe 0x8c314870704a2 0xe400d859d008a))) (q (q (w 0x199200dc02b0afe 0x51a011c0bf0172 0xe63fd87fd023a 0x10f401983cb0bbd) (w 0xce19786390caa 0x7a439d81870f1d 0x8ac3c74045882a 0x280c0be404d845a)) (q (w 0x131c050856480bf 0x5ce3e98172828f 0x5ea0e1c16d0b69 0x1084074405f80be) (w 0x7f620180e882f7 0x3a2115c91d0035 0x103c3b4422d8066 0xb2e109891084ff)))) (q (q (q (w 0xcbe019822b01d1 0xcde2f184070ae9 0x17aa1c0c1e90f09 0x10c44a843db873a) (w 0xfae2b6895d1262 0x5260be878b0291 0xcdc25483db0d9d 0xea41d780ff0bca)) (q (w 0x257421883b50b9e 0x10fc18f83eb0a1e 0x167219bc59d12ba 0xcf41d485e50366) (w 0xedc4ae8337087e 0x1074074433792ba 0x17ac20e858687b7 0x154c2ce83af0bc6))) (q (q (w 0x3a21f5c3b7066e 0x22c42674435866e 0x6cc019827701fa 0x40426742778b3a) (w 0xcc2ce82771042 0x1c2213bc5530ada 0x154c2b6859d0366 0x2540ee427784ee)) (q (w 0x9dc1f585e0812b 0xcc21a42778766 0x10742f543eb9156 0x9dc2f143eb87d6) (w 0x53c1ba427787d6 0xdd61098744829f 0xfae126832907cd 0xeb42f1874307b5))))) (q (q (q (q (w 0x17ac0198337074e 0x150213bc2770bca 0x48c1d3863f12e2 0x18842d141d183a2) (w 0x10d607e822a866f 0xbbe17882ef08e9 0x10f624282f906ad 0x118e4128735097d)) (q (w 0x1406077891d0e09 0x80a28fc0e70921 0x17cc472801103d2 0x1e8c1014539826e) (w 0x4f412180410456 0x152e27b85a70c26 0x275c2aac99901d1 0x21d403a80f88adb))) (q (q (w 0x152c338856d0456 0x170c29c81870066 0x1f3a03ac13f027a 0x14e603a813d0b86) (w 0x7e407488b3032d 0x18d44eb813f1332 0x5ac125816b00ea 0x1a3c4f6419780ea)) (q (w 0x4dc2f9819711ca 0x8ac09e853900ea 0x1d609e85390082 0x169c0cbc0330501) (w 0x181a29cc2530412 0xedc1d9899902f6 0xcc03a85290c1e 0x152c34e822a8a97)))) (q (q (q (w 0x8fe3ab823e8a97 0x440c68187035a 0x15b60f4854b00ea 0x152c03a823f10f5) (w 0x1d4115856d05c2 0x215c2a585c300a6 0x91c43b8490847f 0x8fc103854b03a6)) (q (w 0x155211fc0750456 0x183c3038421076e 0x1d4019823f0a52 0x89400840758766) (w 0x104359423f8442 0x1d405b80bd0922 0xbdc3cb85e48083 0x108430783e7100e))) (q (q (w 0xedc0ab839b065e 0x145c1d986070c22 0x135c03a81fb0082 0x89c008423f847e) (w 0x14e2008c23f0446 0x5ac020824b0456 0x4603a81fb0022 0x4f428f40418402)) (q (w 0x1d435182510082 0x10844c9832e8083 0x8fe30783b30c0e 0x6b4170c18d04d1) (w 0x8fc41c806b065f 0x7fc0e680110b86 0x8fe02081d500ea 0x71c1db83b311d5))))))) (q (q (q (q (q (q (w 0x8fe11f824b0c6a 0x4fc3e684ff0e7d 0x147e0ba81770c86 0x200412380c31371) (w 0xee40d3820103a6 0x8fc0bb81750a3e 0x69e00880750b86 0x23e428f86a30921)) (q (w 0x183a11fc01100ea 0x5ee303823f02f6 0x14e605d80c30921 0xecc019822b02f5) (w 0x1d429c85e507fe 0x170c48b823f0c1e 0xf5a0bdc01100ea 0x26641d986070842))) (q (q (w 0x8040e3860f0bfe 0x1054008864307d2 0x4600881a7076e 0x7fc0bd81750081) (w 0x15fa008c01100ea 0x23b2020c5950426 0x5e43d8407585f6 0x6441d1417b888e)) (q (w 0x8fe0d883cc834f 0x16f21d1c3230cad 0xf36145828f071a 0x72a175c05105d5) (w 0x72e1878311060a 0x19821ebc0a30621 0x10bc02b819b046e 0x152e13d80248843)))) (q (q (q (w 0x108601581b30841 0x29a2aac5e90bcd 0x84438540a78162 0xaec21d87d08adb) (w 0x216215dc1b3085e 0x7ec21445df82f2 0x17a648085168853 0x136231cc1b30e5d)) (q (w 0x12d232ac4dd0836 0x5f232bc0e907fe 0x1f0232cc07f0312 0x181427984af04ce) (w 0x6a32fc0330b46 0xcc074866b84de 0x16a42c3855c8cdb 0x2514141466f8c1e))) (q (q (w 0x16b233bc3c30b4e 0x12ba340c6130366 0xcc2d185130f82 0x14ec11388b28d1f) (w 0x3a234ac1cd03aa 0x107c302469992ce 0xb040a846a58b1a 0x554371878e82a3)) (q (w 0x1ace11484188583 0x6a35bc3a90aed 0x38c2a446bb84da 0xada360c0250056) (w 0xac2a482b78796 0x1b262a3879b0182 0x1d3c0c383b5039d 0x1b242ae86710f86))))) (q (q (q (q (w 0x151c01585490f36 0x74c465840c839f 0x3e4039871313d6 0xac2a481cf0eb2) (w 0x154436085470a9e 0x73e33586bb004a 0x15260e786bb1189 0x14b22a8c3b9039d)) (q (w 0x1a4403881ab0eae 0x73c012802b0b0a 0x1a420d5c5510a92 0x65401281ab0d2e) (w 0xac2a88585039e 0x1f3c0f282e08357 0x5d406f85b1035a 0x14b434b802b0b0a))) (q (q (w 0x15240d580bd016e 0x154401281cf032a 0x14b406f81750ffe 0x16140d580bd016e) (w 0x940e785490aa2 0x3bc11540258056 0x6ae0748025804a 0x8120e7c3650ee9)) (q (w 0x103c45d42e18852 0x62c4b183658792 0x4743b483e30c6a 0x6341b2418b83aa) (w 0x4743b4818b0322 0x22ea0c5c1d507c6 0x5642384365844e 0x203c1b2864302a6)))) (q (q (q (w 0xea40e883a70316 0x17440ea863f075a 0x9c29441538756 0x844c740298052) (w 0x1a8c0c3875282b3 0xd96470868a8317 0x75433881870582 0x1cfa207c1e902aa)) (q (w 0x1d4c0878113052a 0x24ac39f44718c6a 0x2c351808f0316 0x81c20787c28a93) (w 0x278a207c1d50406 0x103c468815706d2 0x7540028549040e 0x18d40d980488a93))) (q (q (w 0xec41ca85d70b36 0x55c1b4833d09fe 0x8240a98033004a 0x1260ea82070406) (w 0xcac1cc82ed0775 0x1cfc20782450322 0x1c0a081590052 0x5541f181eb069e)) (q (w 0xe560ea82070406 0xcae39f832b05d9 0xeec2a8c1590052 0x50400383950f7e) (w 0xd3c1038155081e 0x75410183e303d6 0x103c2a481530826 0x12439f8295040e)))))) (q (q (q (q (q (w 0xee44a5400783aa 0x81c2078007027a 0x82447c400783aa 0x942cd86f91296) (w 0x48c0ea840d0066 0x7ae27f85508093 0xa540f580e70231 0xec41da84ff0e7e)) (q (w 0x75420685490092 0x219c0a240498246 0x7b40f285f510fe 0x38c0784395823e) (w 0x1240ea80bd072a 0x6cc32d43bb800e 0x120429683b9067a 0xcc01286650922))) (q (q (w 0x54c12980e70a92 0xe5402480f10776 0x244c2cd40f183aa 0x82401980250bae) (w 0x13fc19586e68777 0xcf41dd83b1076a 0x5640148003004a 0x1d142ed402991f2)) (q (w 0xee4333880f044e 0x8240f48029032a 0x94c02480f111f2 0xfaa014c153004a) (w 0x12601481d502ae 0x474113892b1175 0x18d401f81d5023e 0x8c4495890281e3)))) (q (q (q (w 0xec4407432b85d2 0xed40f543bb8a82 0x175c31b859a83d7 0x88c1dd87bf03d6) (w 0x12419e80f10656 0x11c447c80b10412 0xa43e1803f0c6a 0x940ea8153000e)) (q (w 0xcc0d540078066 0x1261c1827e8053 0xcf2078c4370ed5 0x15c15d41ab8772) (w 0x9fe170820083d7 0xb8603880bd01f1 0x89c13f43bb81c6 0x88419541398272))) (q (q (w 0x18d401f811f0446 0x147c10143eb8f92 0x1f2431a854107d6 0x23e41ca43eb8246) (w 0xe563e483eb03d2 0x10bc09d87ad0c85 0x61c3b682530876 0xf8a1f5c5a50f92)) (q (w 0x1f241f584ff0e56 0x16921cac187072a 0x5447c82090e72 0x19c412980e701ca) (w 0x16921cac7c9072a 0x1b3427a43eb8502 0x82421d85a50c1a 0x23e423882028827))))) (q (q (q (q (w 0x1f241ca803f0826 0x104e01f8470872b 0x4fc351818b02f9 0x1f3439f84ff0226) (w 0xd3c3c7413f8f92 0x4ec1b483e30c7a 0x104c0c382450c86 0x62e3e488f90406)) (q (w 0x62c27f863d06fd 0x80c47c8413048a 0x80c09f815d0f92 0x4fe3e488f90c86) (w 0x10bc0aec2810b59 0x8241ca841d0876 0x1f2431a8253027e 0x151411384788317))) (q (q (w 0x12e2122c00302fa 0x5ac19e891b00fe 0xa140d782450312 0x82421d842f0b5a) (w 0x9164bd87c902b2 0x91408f82230655 0x62c09f8395083a 0x7405887c90006)) (q (w 0xd943c7418b817a 0xc0417d80c6848b 0x104c129815c8657 0x1f2421d842f0316) (w 0x4fc1048395083a 0x13fc194873e827f 0x39c072810d0282 0x14a41ca841d0b9a)))) (q (q (q (w 0x4fe3e4813f081e 0x5762bf84250b49 0x201c17d831b09fd 0x128421284b08317) (w 0x4fe09f89668637 0xd9600a841d0cc5 0x112a0e8c3ad03a1 0x9e4319437f889e)) (q (w 0xe56002862c84f3 0xf5a225c44f0c91 0x5b43b043d7880e 0x11e60b6888088e3) (w 0x92240c0e30455 0x9f40cd427384e6 0x9f613e819e8337 0x13ba296c27b03e9))) (q (q (w 0x57c0ad44ef889e 0x57e015822c82b7 0x1220a7c345029d 0x37c504404986f6) (w 0xdde2278376868b 0x25220bdc00b02f5 0x6c28c444f84de 0x5b60b682a08a33)) (q (w 0xa0a2a0c02b0c5d 0x9c613885518066 0x662022c9230089 0x6cc18f41998176) (w 0x16c621d837912b2 0xeac4ac81b30355 0xbdc18882a50baa 0x16c427f85fd07ce)))))))) (q (q (q (q (q (q (q (w 0x182c47882770146 0xa0c14082090426 0x183427a857504ce 0x10dc21d842f0b4a) (w 0x3941b2813f0f92 0x15820d5c96701ce 0x23341d586810772 0x13fc1f382f70622)) (q (w 0x15f405187c9086e 0x13d609f81ab083a 0xedc19e83a90d01 0x6ac20e843b09ea) (w 0x15c1da85dc89eb 0x19dc1c5819b0b63 0xe2e20e843b085e 0xa6415f82c30109))) (q (q (w 0xedc2b0408582d2 0xd441bc80850716 0x10243e483cb086e 0x122422f847d0412) (w 0xa0c131825f08b6 0x83c2a185f909fa 0x16b4217843b050a 0x238c13c4085883a)) (q (w 0xc4446683b9067a 0x13fc30283e705ee 0x259c3e484370876 0x21409f857d0146) (w 0x9dc27a828304a6 0x16b421d842f11e2 0x4fc0d5841d0afa 0x259c07380e506ca)))) (q (q (q (w 0x6cc09940858f92 0xc441908355029e 0x4241838089061a 0x116c235848f08ce) (w 0x24441f6814b08be 0x97c47882770146 0x84c14282810306 0x150c2fc80850c32)) (q (w 0x10742d684fd0afa 0x10dc21d842f0356 0x8cc3e483cb027e 0x39c0728365002e) (w 0x24e42ba401792ce 0x2261db8714810b 0x16c415d410992ce 0xcf41d489590b5a))) (q (q (w 0x94421d810902ea 0x942084c967002e 0x4ce4b380170342 0x4cc19e895f0b59) (w 0x94c21d842f035e 0x4ce4b38017049a 0x12e417682c700fd 0x9f402b80510bba)) (q (w 0x4bc00180370086 0x10ec19e87150f16 0x58c12681870612 0x424302896704a2) (w 0x4cc09f8085002e 0xc441dc88cc806f 0x13fc1f382f7006e 0x1f2405184370212))))) (q (q (q (q (w 0x93201bc13f010a 0x5c4b3842f014a 0x4bc1d485fc8087 0xeac2ea805704fa) (w 0x5c4b3825102c6 0xdc20e813f010a 0x169402181b312b2 0xc7c00bc037083a)) (q (w 0xbd42ea40438876 0xf9c17b84370772 0x10c27f85fd0f92 0x21401b841d0146) (w 0x10ec00b833d027e 0x13fc34681b8802f 0x4fc00b8277100e 0x1afc38a40178f92))) (q (q (w 0x38c12887c90e0e 0xde4b3801712f6 0x10e26e87f70b59 0xd94052c0ab10ed) (w 0x2ae4b380e302ea 0x1d1c0c3872b0089 0x5c4bd80e304a2 0x10741f5404592ce)) (q (w 0x10ec21782170086 0x1f241b683e48087 0x5c4bd89670e8e 0x2ac0214109808a) (w 0x38c12880850e2a 0x5c4bd874704a6 0xc04022813f12ce 0x522021c7c90212)))) (q (q (q (w 0x4fc021817501fa 0x38c1288747030e 0xdc4b3801712f6 0x182c20e8618802f) (w 0x16f42128580806f 0x136c08084b68087 0xec0e28118808b 0x190407440ab8f16)) (q (w 0x4ce16281ce8213 0x106209fc0551399 0x100c287414986c6 0xe9c4b3414b8a26) (w 0x12bc14885d2829f 0x30c05d811882d3 0x131410e85948307 0x73e19984ae8357))) (q (q (w 0x83e097809d0a59 0x158a040c0811005 0x10142c640418082 0x99c2cb42178ac6) (w 0x1f22126c6b109ce 0x1f742be425f8766 0x9e620f85ac84c7 0xa0e26e841f0989)) (q (w 0xc440e582f70101 0x1d6c21183cb086e 0xf2c21e843708ca 0x28421b89750846) (w 0x20e2040c06704c6 0x3b427440d181a2 0xb4067821903c2 0x20c068810300fa)))))) (q (q (q (q (q (w 0x115423281cb010e 0x4c4242848708a6 0xd0c17c812b025a 0xf2c30f835706b6) (w 0xa744ba89670846 0xc4417b8283057a 0x27043528371086e 0xdec48480670762)) (q (w 0xe0c1f7885502fe 0x108c4b383b3067a 0x1c84102402d8876 0xa0c040802d0136) (w 0x27043528371086e 0x242403389670762 0xb6211841506f6 0xc4418783050649))) (q (q (w 0x26423f80d50136 0xcd417c840b090a 0xf2c204843706ae 0xb241b882bd12ea) (w 0x19c1d889c10d4a 0x3341f7837b1212 0x108c4b38415005a 0xecc411833c805b)) (q (w 0xb413184370876 0x1a941d880671382 0x108c1b8837b1212 0x281c2c2402d92ce) (w 0xb601684188103 0x20e2e6841f0b05 0x21e20f85fb0542 0xecc2d6844f0679)))) (q (q (q (w 0x53c4b3843b085e 0x21c0168209083e 0x10ec366857e810f 0xb410484e70b2e) (w 0x21c2c580830542 0x2344788110805b 0x35c396873505aa 0xf9427f81c70476)) (q (w 0xbec21583e907c2 0x21e218841f0b76 0x26625e821d0a35 0x18d2067c0c10efd) (w 0x278a068c03f02fa 0x23cc26f40d591f2 0x4c63e480e881db 0x5fe3e483f501d1))) (q (q (w 0x10441f488bf0a0d 0x24240dc84df12c2 0x142c28882a10a3a 0x3b428e4263886e) (w 0x98c0a588910a0e 0x191407440ed8a2e 0xa0e0e3801684c7 0xa4627682590b35)) (q (w 0x169a14cc2f31141 0x62431a42bb8886 0x1e1c3204189831e 0xf2c3db42bf8c06) (w 0xb6416d838c8587 0xb1e19d88d0858b 0x942164c1710581 0x30420783450ff6))))) (q (q (q (q (w 0x16aa16dc64f0042 0xbd600d82270a6e 0x1a142d584630541 0x168442b82530b5a) (w 0x30420785a90b32 0x71401e866485f3 0x5c4127819106de 0x812183c5a111ca)) (q (w 0xc1c2d680c105ea 0x1d5c103840f0b52 0xdba17ac64f0182 0xf416d85df0322) (w 0x304207864f0076 0xb2412842db85ea 0xb6c33289dd03a6 0x193c2d082f50042))) (q (q (w 0x1c540e980aa8593 0xb2417c803b0e0e 0x15fa055c5990c9e 0x19343ea427984f2) (w 0x13cc22586048593 0xeac37a85fe85b7 0xbd630283b10bfa 0xb6c2ff837d068d)) (q (w 0xa8430284f304ce 0xcc13785ef0b76 0xb6e1da85a284df 0xc1e2ce82f98806) (w 0xb7401283b10261 0x3a2186c3070066 0xb7401283b102ba 0xc3416e80070066)))) (q (q (q (w 0xb740144307860e 0x1c01981308053 0xc361d882dd004a 0x13ca18fc9bd0cb1) (w 0xc32192c60504ce 0xb7400383b50d8a 0xcce104827e861b 0x18121a1c6410cd9)) (q (w 0xa21a3c58d1132 0x22f21aac30d005a 0xee438d435b800a 0xd56159835486c7) (w 0x100c4d487370b19 0x3fc1d5836306aa 0x19c18383b50066 0x9721aac2b3061a))) (q (q (w 0xee419e81670d6a 0x9420189a30b1a 0x3a4016806705ba 0xed41d8830706aa) (w 0xb416e80250066 0x64a12ec2b3061a 0x64e1428281035e 0x1f2400b81d512cd)) (q (w 0x932183c3b10503 0x93a186c253007e 0xbec401884f06da 0x18140c2808686ab) (w 0x100425a840704ee 0x21e20281ef0466 0x198c24888990cc9 0x1f2425a822c830b))))))) (q (q (q (q (q (q (w 0xedc43a855486c7 0x23a41b1826d0af2 0x13c03b80650bb2 0x15e44db80f90b52) (w 0x19bc13687d513ce 0x10ec25a85c50b52 0xac2c98251077a 0x1ac24640658456)) (q (w 0x9cc26c407180e2 0x2b421486010c2a 0x1c434883b70136 0x15e443a81d30bce) (w 0x16a4335826d0aba 0x8ac032802b0b26 0xac240859280cb 0x1572032c33900ca))) (q (q (w 0x4c2032c0650cd6 0x1960198065096a 0xcc3114071874e 0x185c22584f880ef) (w 0x15742d480710c1e 0xce601989ae80e3 0x19603883b300c9 0x1992038c86b0155)) (q (w 0x192055c0c30176 0x9b4263417f82fe 0xfdc26080e886c7 0x111426a841d09a6) (w 0xe9c1d684db09ba 0x8bc1d3815a86f3 0x1b3426340cf819e 0x33c077822b0976)))) (q (q (q (w 0x10641f782090e6a 0x5b41be87b70822 0xea41bc84dd09a2 0x8ac43a84c0819f) (w 0xac1b184c50986 0x5b6396806482b7 0x8be12d82ad08c1 0x1bd41bf848b09a9)) (q (w 0x131c0ad80cf09ae 0x99c25d40cf89ba 0x33e26384dd019e 0x33a0adc80700c9) (w 0x241a04ec2d1013a 0x1443098605036a 0xab61f38064836b 0xd8e17b833507a6))) (q (q (w 0xde614a829d08e1 0x1921bec8bb00c9 0xcc131438b87c6 0xe3609f85dc84c7) (w 0x1de424a80bb057d 0x191c301864103aa 0x8c205dc0e7076e 0x27d43234231816a)) (q (w 0x186205dc0bb076e 0x2ec13d803307b6 0xecc30586710af6 0x12dc3ed85aa84f7) (w 0xcc308883501f6 0x94c33887c506aa 0x1a740ab83ad049e 0x15ec35d827b0a36))))) (q (q (q (q (w 0xecc01b40fb8ce2 0x15ec2a580bb045a 0x5cc39c427b8ce2 0x16ac13680e9014a) (w 0x193413d80330af6 0x944127825301f6 0x29605d85c90ce2 0x2ec07dc3b30261)) (q (w 0x1ebc17080330456 0x4c61278005014a 0x97c01980bb01d1 0x74c2bd86bb014a) (w 0xcba074c131092a 0x8ac035869d03fe 0x3a43f1824f1016 0x29405d80fb014a))) (q (q (w 0x26e2052c2510066 0x107426e40bb937e 0x10742ea40e989aa 0x10742fe40fb8bba) (w 0x3ec15288cd0263 0x7f601981fc84bf 0x26ca136c033078d 0xcdc2d3427b8066)) (q (w 0x1644310858c857f 0x4260198108865f 0x19217dc2fb00c9 0xf94032433787c2) (w 0xcee19d806486ab 0xd021dec64d00c9 0xcc14243418796 0xa1e0198286850b)))) (q (q (q (w 0xc0a0eec3cb03b9 0xc0403243038796 0xf1e1ef80648603 0xf021e2c0330789) (w 0xcc21643c18066 0xf0e01983c287a7 0x1921edc0330855 0x76403241d583aa)) (q (w 0x75e0eb806483b3 0x1aa21efc0330cc1 0xf2c35343e18796 0xf9601986bc87c7) (w 0x12fa19fc3cb067d 0x1cfc03243e78796 0xfbe239806487d7 0x192215c78100c9))) (q (q (w 0x14a4032442d8e9e 0x10c63c98064885f 0x19221ec61b00c9 0xbfc03244438f8e) (w 0x11163e5806485ff 0x1920edc1db00c9 0xf2c3d544559012 0x117e3f6806488b7)) (q (w 0x1cda230c3cb1015 0xf2c41644638066 0x119e3f5806488cb 0x192235c7e900c9) (w 0x23c4032447391b6 0x11fe427806488fb 0x192242c8f900c9 0x18d403244878e9a)))))) (q (q (q (q (q (w 0x123632180648913 0x1921f8c3cb07e1 0x200c032448f924e 0x12d635f8064892b) (w 0x19225bc63d00c9 0x243403244bd8f7e 0x130e39a8064897f 0x22ca1b7c3cb06dd)) (q (w 0xcc09a44c58796 0x134601987c0826b 0x257a26ac0331235 0xf2c36244d98066) (w 0x139e1e5860289b7 0x194a276c3cb12a5 0x219c03244f58066 0x108e1e5842289f3))) (q (q (w 0x26fa0efc3cb03bd 0x102c03244fd8796 0x143e01985408817 0x2602288c3cb13c9) (w 0x285403245298796 0x150649280648a6f 0x1922a1c9e900c9 0xf2c1a2454b8e66)) (q (w 0x15564688064868b 0x1921fdc3cb07f5 0x109c032403f807e 0x6e60dc8064884f) (w 0x1920f3c1e700c9 0xf2c419445988b2 0x15e633880648abb 0x26e202fc3cb00bd)))) (q (q (q (w 0xcc280457b8796 0x147e28f80648a03 0x19220bc033082d 0x74403245838f86) (w 0x5ee1e5817a83a3 0x164e1e580330cad 0x192003c00700c9 0x914032415382a6)) (q (w 0x103e2078064848b 0x17a2209c41300c9 0xf2c3d945a18066 0x62e0c580648b53) (w 0x19522d8c3cb0f91 0xcc34c45c58796 0x15262a480648b93 0x20ea195c32b00c9))) (q (q (w 0xcc22745d18066 0x5660ac8064889f 0x1922eac3cb0d59 0x34403240ed81da) (w 0xa66019829881a3 0x19206ac0d500c9 0xc3403241898312 0xb1e1638064861b)) (q (w 0xd6a14fc033053d 0xb24032435b8796 0x17663b980648593 0x2520c9c0330325) (w 0xcc0bf40958796 0xcc117417f8796 0x19648580648067 0x164205dc3cb0175))))) (q (q (q (q (w 0x1aec116422f8872 0x11ac253824e8797 0x11ae200822c8873 0x8b22efc3e907b5) (w 0xbec44145e792ca 0x6a444a83168bd3 0x79c1db84828353 0x224c1e584050802)) (q (w 0x17be44585228797 0x38c05c81a901f1 0x6a644983cb0bde 0xee41d985b10bd1) (w 0xe20d4c0e30352 0x9444fb806b1126 0x38c0d48175049e 0x7040de800c8353))) (q (q (w 0x1a7c34d810c801b 0x5441e141c1910e 0xff41164151878a 0xf161d985b08787) (w 0x5ca1e5c2670ac9 0xe9c2d845ef81fa 0x56c04684c28beb 0x15920edc1db011b)) (q (w 0x15f404283cb111a 0x13fc23f83e909ca 0x11f40dc852311ee 0x76c0ad81d905f6) (w 0xe9c2bb41d98ae2 0xbec15883dc8797 0x1aac24f42b183b2 0x38444788ad0202)))) (q (q (q (w 0xe4c0b6808b0a46 0xd9c2bb854709fe 0xac42b5863f02ae 0x11f421e84c30546) (w 0x1da0ecc2fb03b2 0x1fec3874077843a 0xebc1db805f10ae 0x93439185ac80bf)) (q (w 0x38c1dd81a28563 0x1e44015858b0b6e 0x49409381210fca 0xd9e11681a38456) (w 0xf221c9c25b0bf5 0x17cc1a6834b035e 0xfd41b3434b8366 0x8b21a6c9230bee))) (q (q (w 0x267c1a6436787ea 0x49c1a4834f08fe 0x218a1a6c1250242 0x49409081a306ea) (w 0x99c27843c9824e 0x248c2fb85450792 0x484093812510c6 0x68c29588628793)) (q (w 0x4842a2853107fe 0xd3c2438127024a 0xd341e485710692 0xe4c0d185508693) (w 0x49c09288630b16 0x24121a7c1210692 0xd2c19e83b703fa 0x14c41a48855069e))))))))) (q (q (q (q (q (q (q (q (w 0x49c0908863069a 0xd6a090c1a3024a 0x107411641258186 0x57e183815e824f) (w 0x68e16e82b7000d 0x9411683ab01d9 0x144c1e1830705ba 0xc1c16e8025076a)) (q (w 0xd2602e82ec856f 0xeac29c88990cc5 0x8b41fe80070a4a 0x1a433283b50906) (w 0xb7401282ed00ba 0x1a61598307011e 0xcae15980b50655 0x16341d8816712fd))) (q (q (w 0x168c1f2833307fa 0x4ac1fe83b509ce 0x94361819b045a 0x1c74195830705ba) (w 0x941d583b9067a 0x13c15b806905ba 0x26c429c406985da 0x19941dc83ab067a)) (q (w 0xacc04782dd004a 0x66e03482d30412 0x105420c83c70091 0x24fc16980688093) (w 0x23c14a82b30336 0x31c12e810880d3 0xc1c04782dd004a 0xc1c014419b80d2)))) (q (q (q (w 0x29c24184030567 0xed4047819b0162 0x168c35a868e814f 0x941dc833d076a) (w 0x94116840305ba 0xc1c169834905ba 0x29c03481a300ce 0x424114804880d3)) (q (w 0x941dc83b50572 0xc42024c30705ba 0x68c033804907fe 0x31c15182f70136) (w 0x1a4189808f004e 0x29e38d85508093 0x197408b88d30621 0x24fa084c11b0232))) (q (q (w 0xbdc14a81090452 0x9c06380490546 0x26c04780690626 0x9e01380788093) (w 0x12404780cb003e 0x1a64bd822c803f 0x21420e81b50971 0x17f417586068197)) (q (w 0x15fa084c5750962 0x1fa0cdc2b1049a 0xed42f3407f831e 0x16c402482dd004a) (w 0x7e00f83b105f6 0xed44b285b10051 0x1260e4851c8053 0x18c19e86e90e11))))) (q (q (q (q (w 0xb74012804f00de 0x1be043821680c7 0x32604780fd0191 0x7c18980f500f1) (w 0x324039802680f3 0xbd2013c01f00f2 0xb74012822d0806 0xed40cd806700e7)) (q (w 0x23c16e8303000e 0x7c01380c1060e 0x9e03a895c803f 0x18c203ac1210541) (w 0x48429d40798242 0x32609088e4811f 0x9aa07ac12111f5 0x4843c7418f8242))) (q (q (w 0x6d609084268347 0x1320dcc1210371 0x48434a404d8242 0x4a609081288393) (w 0x192126c1210581 0x48400640658242 0x88c07a827e801b 0x1fd429e40f58246)) (q (w 0xe1c021828f0516 0x189c28440438b02 0xa2c14486268243 0xeb4312854c84d7) (w 0x16e4202828f0512 0xa2431242a18752 0x3fc25242b1851e 0x14241728055056f)))) (q (q (q (w 0xed42d782b984d6 0xa2c14482b10b72 0xa2415c42b18a9a 0xed415cc5af0516) (w 0xac420285b90583 0xb961dc82b18a9a 0xb7c1df83b30799 0xa3c145828906ae)) (q (w 0x16e417285af0562 0xac2150c2a10b82 0x10742e542e58766 0xedc15082e50b7a) (w 0xedc2dc42a18562 0xac4150840505cb 0x172c3a585c08543 0x16f4147828b0752))) (q (q (w 0x1d2c2e542b1875e 0x17042de828f0516 0xbd61d983ad05d7 0xa2416f82f3056d) (w 0xec42d781210516 0xbd4144854d0516 0x4841d385c08243 0x14240b1870e8243)) (q (w 0x75400b826b0722 0xa3c145804302a6 0xbd42a682a10ace 0x48417581210b7a) (w 0x48606084c28087 0x10ba0a9c0e3081d 0x964490426b86d2 0xade1d785b08517)))))) (q (q (q (q (q (w 0x19b2160c2c10a99 0xb042dc804307fa 0xc1c15c42c18a9a 0x153415085670582) (w 0xb061b380428573 0x10d426483230615 0x8ac2c088750b66 0xa3414482c10056)) (q (w 0xfd415c82a10ace 0xb92150c0430b8e 0xb0615c804307fa 0x10c146828f07a9) (w 0xa341f4877c851b 0xa3c14482b10b72 0xae41e282c10542 0x4e40d140438086))) (q (q (w 0x6f444b413981ea 0xa260088590837b 0xa3607381790b51 0x2cc2e288b90b59) (w 0x275420d857d0cc6 0x1474151862a8167 0xbf405c8315065a 0xcf41d885dd0166)) (q (w 0x106c21d85b10766 0xc6415780748167 0x198c147c41b0b9a 0x106c059831705fa) (w 0xdc44a3863a8167 0x7dc1e883590a5a 0x198c28e828f0136 0x4bc05980e501c6)))) (q (q (q (w 0x10ec4ea83b3067a 0x181421185b1086e 0x17d420d857d056e 0x2cc005828c8167) (w 0xe62059c4230b62 0xb541d3824f074a 0x10cc03a428d82f2 0x17342d8828d0cc6)) (q (w 0x108c15b833f0836 0xa12147c0b30d26 0x1d8c10485f50d02 0x30c1e28319067a) (w 0x16b414780e70cc6 0x108c21d80b30d26 0xa242ad40b38836 0x1cbc2cb42898056))) (q (q (w 0xa2401282f30376 0x1aec2b183b30b1e 0x1284015801b0c96 0xac464822b01fe) (w 0xa3e0f684f88057 0x15e409d816f048a 0x37c2c181d5091a 0xac14a8771135a)) (q (w 0x9163b883030456 0x15742ac88f309c5 0x6c0e989ad0ac2 0x19ac2a7802b0456) (w 0x1e6c0b7870e8543 0x8ac02f82a10406 0xa861db802b0cd6 0x7b43ff816f0251))))) (q (q (q (q (w 0x4ec236841301be 0x10c42428203037e 0xa8424781d5091a 0xac335822b048a) (w 0x6fe1d482888253 0x23cc0df41298252 0x644271836f0ab2 0x193c2b0803d068a)) (q (w 0x26b40b780e30282 0x9d40c782050856 0x30446b81a913ba 0x19ac11581290612) (w 0x1fea094c02b0036 0x11b40a28345023a 0x354071864f0042 0x235c0d489dd040a))) (q (q (w 0xac335822b0182 0x13f434840218252 0x63e010802b0456 0x7fc22388050ab1) (w 0xac115843f031e 0x155c0108553054a 0x4ac01281290cd6 0xac348822a831f)) (q (w 0x1e6c4a1838f037f 0x63e335822b031e 0x26c05686af0981 0x63c13f82050abe) (w 0xa94015822b087e 0x19ac2ab80210aa6 0x121a0c7c0250252 0x37c21684ff0e56)))) (q (q (q (w 0x110c2368413023a 0x19ac115848501aa 0x1a4206ac1290056 0x9416e80e30176) (w 0x35208ec02b0456 0x2dc1ca40d5831e 0x4a4015822b01aa 0xecc240888281ab)) (q (w 0xb7434e8053052a 0x8ac01580d5004a 0x5445383ea80a7 0x10fc3e6871f0906) (w 0x8ac05e88a5004a 0x3543ea84ff0256 0x4a402981ff0056 0x540ba870e802b))) (q (q (w 0x7fc06a822b0056 0x8ac01580e300a6 0x132c1398482802b 0x4a406f89fb0e3e) (w 0x14c05e809b114a 0x54015827f0456 0x7b614a8882831f 0x9416e88010766)) (q (w 0x8ac02980bd01aa 0x7fe0c780150402 0xdcc13987f3092d 0xa1a102c01b004a) (w 0x6c10284d3043a 0x12a20d7c253035e 0x22a40d785e1056a 0xeb4052800d0512))))))) (q (q (q (q (q (q (w 0x3c0ba806b035a 0x8040e6818f03fe 0x6c012801504fe 0x35401081290056) (w 0x14c05680bd0136 0x38c015400d8456 0xb8411540158456 0x1d5c32e4021802a)) (q (w 0x2dc0fd84ac80a7 0x16d400a802b037e 0x3cc33585530042 0x14a056c22b001a) (w 0x84056806b0e3e 0x3cc015866b0aa6 0x942029c22b001a 0x2b403589d3002a))) (q (q (w 0x154c010802b0b6a 0x8ac00680f30cd6 0x1ac0d2805280d7 0x3cc3358553015a) (w 0x43a029c22b001a 0x5401282dd03da 0x2b6355802480d7 0x8ac03580b70ead)) (q (w 0xac0bb81750042 0x1b8c0fd840c8043 0x54115802b01f2 0x3fc24e406b801a) (w 0x2b6335822b015a 0x2b605683a70511 0x14c3358557054a 0x1b5c05d40d5804a)))) (q (q (q (w 0x3cc16e817d030e 0xec3cd840f001a 0x84335822b00d6 0x35401280150056) (w 0x356010806b009e 0x17c3ab81710175 0x34079802505ba 0x1ac01d879b081e)) (q (w 0xac010866b0456 0x2b2010c0d5002a 0xa941158691009e 0x94029866b0aae) (w 0x54010825103f6 0x2ea01dc00d0056 0x3cc015802505ba 0x3e400a822b001a))) (q (q (w 0x5401585790456 0xec01580210eae 0x14e128802a8077 0xec07c83af0175) (w 0xb7402981d303f6 0x15e411580f3004a 0xac00680150042 0x7ec1d9811c8077)) (q (w 0x34079870f03a6 0xac01085790456 0x932010c03b002a 0x7e40298747030e) (w 0x8ac00680150042 0x3fc115400d8056 0x15dc14c801a802b 0x3431486bb075a))))) (q (q (q (q (w 0xe742be401b804a 0x15dc00a88850036 0x1aec1d983ad1112 0x7f4006c00d0c52) (w 0x6e006822c802b 0xd7429a4021805a 0x49a012c1050216 0xc04156402b801a)) (q (w 0x14e00681f28077 0x8f202fc093062d 0x35c163860712f2 0xcf4072822f0b22) (w 0x17c2f2406b801a 0xadc00d808b07fe 0x824280405f80d6 0x24404585a70406))) (q (q (w 0x13dc07285910a2e 0x2534116406b81ba 0x34035833101ca 0x1ac1db805e80d7) (w 0xedc4bc833c80bf 0xcec309825b10e6 0x169c2c884370816 0x14e418b406b801a)) (q (w 0xffc045c5e505fa 0x1ae005857700d6 0x5b419d83b505ad 0x101c20085e503b6) (w 0x17c005806b03de 0xcc44ca854a80d7 0x22c2bb4091934e 0x1aa045c40107fe)))) (q (q (q (w 0x1ae07780911096 0x1c52045c00b0115 0xed42f440118022 0x442bb84070bca) (w 0xef418082ad0676 0x2c00980050116 0x1792008c09100be 0x220a049c40703ce)) (q (w 0x15dc205833b076a 0x17c00583010126 0x4403585170122 0x189c24540118116) (w 0x220c151800d0a2e 0x1d417f83150bae 0x2c00984c30172 0xc0402f832d059a))) (q (q (w 0x46008822c80d7 0x98a045c00d005a 0x1ac0f7894d001a 0xd5412d85de80d7) (w 0x184c18081d70b4e 0x15dc045806a8123 0x16444a6809080d7 0xe5c156406b80d6)) (q (w 0x1ac0098005077a 0x2c02f8301065a 0xab404484fe8117 0x4c00283bd0116) (w 0x2c02f830100d6 0x1ae006859280bf 0x17c4ea800d0021 0x17e4ca801a8023)))))) (q (q (q (q (q (w 0xdd2044c9790471 0x2a418b408b801a 0x24e006819c8123 0xa12054c00d033d) (w 0x342a840ad801a 0x35600681f48177 0x7da06ec00d032d 0x3436640f3801a)) (q (w 0x42e021829a820b 0x11d208ec04308dd 0x3419e41278086 0x6600680188253) (w 0xbba0c7c00d06ed 0x340a640438086 0x65e00685c8829b 0xa7a0cec00d0ba1))) (q (q (w 0x340c9419f801a 0x5fe006817e8327 0x29a034c00d00d1 0x3423540a7801a) (w 0x6be198801a801b 0x104c0dfc25301b9 0x4424840c38186 0x279c01c8438839b)) (q (w 0x12d401e81290af2 0xa8c24885d70c4e 0x1d418a847d088a 0x442e1832d059a) (w 0x11f44f741d785f6 0x25640d741d783ae 0x2fc24888f70372 0xbec0eb85170182)))) (q (q (q (w 0x4a2008c4c30022 0x7bc03741d78772 0x79e1fc83a280df 0x3ca0f6c37900e9) (w 0x3bc04e41f3880e 0x7d64d3801a813b 0x141c2bf896b09d1 0x52c00d41f78b4a)) (q (w 0x19c17c82b28297 0xb7400382d302da 0xc1c1da807283fb 0xb74003816d00ce) (w 0x1ce16981fd061a 0x71c11d89cf0b21 0xec427f83ab055a 0xca40cd80d7060e))) (q (q (w 0xed403982dd000e 0xed41a3899480e7 0x1cc183801b07fa 0x5b61dc81290756) (w 0x15fc0af83fd05b5 0x6a0afc07302da 0x136c00d416d87c6 0x6c37a899a83fb)) (q (w 0x25fc00d41ff80be 0x139c00d41ff83fe 0x93c0b781c9040b 0x3dc18381ff04a6) (w 0x3de1da801f0006 0x3da0b7c72500e9 0xed419f828d0756 0x57c07382d30ef6))))) (q (q (q (q (w 0x9da039c3b900e6 0x112c26f406b80d6 0x21207bc5070a3a 0x6c4bd815f87ae) (w 0x7c334816f04ee 0xed4196802705ee 0x1cc16982ed0546 0x6a013c00f0762)) (q (w 0x16c400d41c9810a 0x6a115c96503ff 0x32c00d422d92ca 0x32e4ae81290212) (w 0x32c28180630a25 0x1cc00583ab0762 0x1b41da805d0772 0x7c0b74027804e))) (q (q (w 0xb4c0078027065a 0x176467801a804f 0x2c02e83290929 0x13fc01380e700e6) (w 0x76c4ae405d8762 0x13fc02e806392ca 0x1cc01380e70762 0xff400d4027876a)) (q (w 0x1b633a801a80bb 0x24a039c2270a89 0x165a065c26d06a6 0x2d4036410984d6) (w 0x75400b82e90212 0x1b62cb847309fe 0x19d40aa80c3085d 0x3440f4801b0a8a)))) (q (q (q (w 0x75400b806d11de 0x165c23982090b5a 0x18641fb801a80db 0x11cc19d80c38c0a) (w 0x7ac1d3861281a3 0x75406883070bba 0x3462cb806d0b5a 0x344084c3b30251)) (q (w 0x22dc30940d180da 0x198c09e83a70252 0x1e24217840f01b6 0x1b4068851d088e) (w 0x16b42cb81d508e6 0x82406e406d8412 0x24da06dc5ad01a3 0x36c24282030d46))) (q (q (w 0x7540918187081a 0xa3c2a240db84a6 0x4ee0ea848d0276 0x1ce03681e900e5) (w 0x4ec0a2811f04d1 0x36c039848d090a 0x104c10140738466 0x24ca06dc1d5090a)) (q (w 0x6c2f58403116e 0x4a42d685cd0306 0x75400b8209007e 0x88c1138545097a) (w 0x1cc06d823300da 0x2a402b8006807f 0x58c01f842f0256 0xfe09480730912)))))))) (q (q (q (q (q (q (q (w 0x147c35189e70cc5 0xfc0ea84850406 0x5ac0df824a80e7 0x1b411182270a8a) (w 0x75411980730412 0x103201fc03f0b5a 0x2dc05e866301be 0x1b4111815303aa)) (q (w 0x1b601f851d0466 0x4a411c80ff0971 0x37c128816302ea 0x1b421884850cc6) (w 0x75401f851d000e 0x190400d403f8b5a 0x169c350850680db 0xfe400d40738b46))) (q (q (w 0x2de10480ac8153 0x4a206fc09b01e5 0x28c079413b875a 0x54e20d801a828b) (w 0x1972041c0830035 0xa5414e840308e2 0x257400d41558906 0x61e1fd801a8307)) (q (w 0x4a20dfc0170035 0x2cc00d41db876e 0x44c088815a83d3 0x44c088837c8407) (w 0x44e4c8801a8223 0x4a211ec06f0035 0x191c00d41ad835a 0x7e00f8314848b)))) (q (q (q (w 0x8a420c813308b5 0x442099c0b50f4e 0x28402941118236 0x46e07d801a8143) (w 0xd8a0b5c16b0251 0x4bc40d80f3038e 0x63e12d818e849b 0x2b2131c4db0041)) (q (w 0x6445b426b8376 0x22e0cd808a8033 0x19a136c1350b59 0x15c41742738152) (w 0x18441db81290dfa 0x6c1fa84ed0752 0x16c40b683af0b62 0x63c33a4275875e))) (q (q (w 0xea40dc86871312 0x63e1d7819704ea 0x16ac0ae81b904e5 0xed41d78275031e) (w 0xf02139c205031f 0x9ca13ac2c5073e 0x63c08942738846 0x30e0c780c28227)) (q (w 0x12e2142c4210211 0x9ac25042398472 0xa1e1ec837e84d7 0x10dc06e823500a5) (w 0x53c1428612846b 0xc1c2cb89670102 0x130c03340818186 0x84c11a809b0146))))) (q (q (q (q (w 0x2042cb86190afa 0x4a2040c2730186 0x42c299406180c2 0x1624187832f0742) (w 0xeb44a6858d06e6 0x66c0d580dc8187 0x9cc17d8317016a 0xb3c00081ca8217)) (q (w 0xb6408e847708f6 0x4a208ec90f108e 0xc7408e889b0186 0x1624077830f0642) (w 0x27042c2841d0b1a 0x67425040c3860e 0xecc09481010336 0x19c06188ff12e6))) (q (q (w 0x16544c881130216 0x3bc1398081031e 0x6c1fb86c68187 0x3bc0c780d909f6) (w 0x36604080c3083e 0x8ec0e385df06a9 0x96c085c2fb083e 0x30c20f80d900da)) (q (w 0x30e0408273031e 0x30c020819b01b9 0x10432381348083 0x1060c780810186) (w 0x19a040c2e70035 0x9b42bf4015802a 0x106020818f05ce 0x88c0b040c38042)))) (q (q (q (w 0x44e016805c81b3 0x25f40d980cb0035 0x8b2077c59101de 0x89c0ef4135805a) (w 0x58623c8410829f 0x6a021c1b70085 0x67619f818f80c6 0x63a0dbc37b00e9)) (q (w 0xec4421418f89fe 0xa9c00f816e8397 0x13fc031401f80ea 0x38416a85d480c7) (w 0xbf404840e18016 0x6c1d489648123 0x18e1d4806282df 0x4a209bc1370251))) (q (q (w 0x4f4094417782ee 0x1ee0ca807a827b 0x4a20bec19502f9 0x694094417582ea) (w 0x16e02d8128834b 0x4a20d0c1a10251 0x654221415782ae 0x88e230812883bf)) (q (w 0x4a211ac19508c9 0x6543b2425b8ef2 0x9ce0ca876884db 0x4a2142c69d0251) (w 0x65438a41b5836a 0xa360ca84588513 0x4a20ccc1950331 0x279c09440398072)))))) (q (q (q (q (q (w 0xa661dd8128851f 0xc7a14dc2c90251 0x294094429d832a 0xa7e2a18128814b) (w 0x4a2150c4a70251 0x65405341c18382 0xa8e21c8128814f 0x4a20d4c1a90251)) (q (w 0xf1409441bd837a 0x50e0ca8142854f 0x4a20a7c14f0251 0x4ac0f94125824a) (w 0x65620b84fa8253 0x137a0f9c19f0a25 0x1642157c0dd04b2 0x22c13c426b84d6))) (q (q (w 0x17bc0ca408b847a 0x146c2d5859503de 0x1bc010808b0082 0x19b20cac3af0117) (w 0x2034257423d805a 0x654467800c84f3 0xe7413281508563 0x85e0ed821682a3)) (q (w 0x85c0cbc195032d 0x1bc2c3421783de 0x1be2bf819512ce 0x101c15cc1b904ed) (w 0x85c4b3806f0b0e 0x15fc0ca82b103de 0x19ec00d406f8b22 0x101c15c8086832b)))) (q (q (q (w 0x1bc15881ef032e 0x1bc1d4808a80df 0x191c4bb866c80df 0x21e1d881d700de) (w 0x20604383070101 0x2642043c2b3010d 0x204043839b050e 0x2061da83ab03ae)) (q (w 0x159444c806f0af9 0x21e03785770ac6 0x168a045c3ab03ae 0x65e040802d00ba) (w 0x161a0f7c0210101 0xb42c8858d07fa 0x6210bc1d70102 0x17b41ef825504ae))) (q (q (w 0xff40d981670a6a 0x1bc0f7899512fe 0x65c10b81d70762 0x102c0c285248033) (w 0x22c12e81d7004e 0x641d884ff0102 0x2060f081508033 0xdfa00cc3b50031)) (q (w 0xeac00c408b8336 0x50e1bd81428033 0x304349887d0381 0x30409283170a22) (w 0x35e06b850e82a3 0x59e084898d0035 0x139c0c2c2a70035 0x9ac07e81aa832f))))) (q (q (q (q (w 0x163415a84a08357 0x70600c85950b0a 0x3aa089c113032d 0xaf40938047012e) (w 0xdc41c283cf04ea 0x114c20c823b08ae 0x82410c821b022a 0x13cc43980dd02ca)) (q (w 0xb403e86c70d6a 0x17b429a858d0b46 0x82422440478042 0xd402384af09de) (w 0x168c2e984830bfa 0x33c08481130a26 0x4940a786930266 0x640cb802d033a))) (q (q (w 0x17c0cb802d03fa 0x15f201ac197005a 0x5442b285630066 0xd40cb802d00de) (w 0x82019c19704c6 0x140c0ec804112ba 0x258400d403580de 0x106203ec041008f)) (q (w 0xbec0ad847903f6 0x5404bc1570986 0x64019803500fa 0x104084896e802b) (w 0x144a00ac015005a 0x4f410040358186 0x143c10481c7018e 0x26a435a85010516)))) (q (q (q (w 0x16342d181010d8e 0x104016806f0ae6 0x118c27940c38a26 0xd406184af0376) (w 0x10404b81570816 0x15cc28985a30b1a 0xcc00c806f002a 0xd604b81f4802b)) (q (w 0x15dc28b8041005a 0xcc00c806f002a 0x1bc09081d8802b 0xb7c1c486208187) (w 0xbcc08485a50782 0x28141b980ff0946 0x642cd85a30b56 0x3fc0d580eb8186))) (q (q (w 0x1fca089c0150066 0x109418d89690cf2 0x3ac08980190036 0x30c320810901fe) (w 0x19040b380150066 0x30e00a80330186 0x9e2075c02d031d 0x261c2d1858d01fe)) (q (w 0x6404b80670806 0x42407580350042 0xcc00c80c3005a 0xce0438015802a) (w 0x141c28b85290b0d 0xd600a804109ce 0x9bc2d140878042 0xd4043809787fa))))))) (q (q (q (w 0x4042d04035802a 0xdcc0d982af0132 0x1414283850d0a2e 0x64020851b0a26) (w 0x2582043c021002a 0x66c1ed40998082 0xbec0b085ad07d2 0x642d1840300ce)) (q (w 0x3ba04cc099086e 0x16142c684a105e6 0x5400c85910a0a 0x7b4461843c8187) (w 0x1634061840300ce 0xd40438099086e 0x42c30940c38032 0xd411789a71096))) (q (q (w 0x26404580c3010e 0xd600a8035010e 0xdcc07f84f50945 0x169c2cd85a30b56) (w 0x3fc01a40878032 0x30e0e085908117 0xa4406e821d141d 0x3fc06180190bb6)) (q (w 0x3ae00a8035010e 0x96424c8055105d 0x5400d837f046e 0x3fc04380c301d6) (w 0x29a02ac015006a 0x21c07f8055045e 0x1560108035002a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,102816619053134),(6,8188223543),(8,1080982120619196528),(10,131956831895598),(11,15704932475),(12,1695930),(13,999542),(15,14430101698),(16,16711630966),(17,968361341193633856),(18,1035892791320371235),(19,1695883),(20,128656753475699),(21,8389574763),(22,16711630971),(23,6494015102006911402119),(25,131956831895734),(26,131956831895710),(27,136355146326136),(28,57128460397871860099891246),(29,124256760520818),(31,102816619135090),(32,16644522015),(33,2292159898610926774228281016590370),(34,136347495104528),(35,1117019162029277214),(36,5829720630226016100382),(38,1121498023584948377),(41,531455546046693398),(42,131956831895670),(44,7932924197847889485967),(45,79724190720046),(46,8188223591),(47,1080990362594336880),(48,79724190687278),(49,1085496165540479095),(50,128107534631026),(51,14362820694),(52,128653464616990),(53,117659958984819),(54,136354878636154),(55,1523767),(56,7932942225441410826304),(57,72544035390799568676970560),(58,1638594),(59,544971292194054161),(60,1121530463741853896),(61,7600707155339020124207),(62,1117019163908620410),(63,6973661988514115469448),(64,20771621603098540122172050996118028322),(65,13087752310),(66,128655075270710),(68,594281947880123229771590393873),(69,131956831895697),(70,124259243548786),(71,98968060395688),(72,14429659283),(73,26391433494542),(74,950359589014364275),(75,1121522759039344687),(76,8486340030306490138688),(78,819738698756382743),(80,4353823445353052389401),(82,9150427327159079993390),(83,1080943079768686639),(84,8188272727),(85,968374535333167168),(86,4362534960),(87,932332544376094855),(89,14429413491),(91,12415672368),(93,4362567728),(98,968387730009702535),(100,842273747646120104),(101,35969712561610621612056590),(103,14429650968),(104,12415672380),(106,531455546046595094),(107,55314075413639153381244987),(108,1121514516997644435),(109,846779546632380530),(110,4362567736),(111,680108418610380838),(112,1058463570847686771),(116,128653062004760),(118,1080950779974402078),(120,37178269378793632556113945),(121,531454995955236886),(122,1121499123834855559),(123,86869002280990),(125,128656685883470),(130,68723839270941),(131,10994736881380184383498),(132,1925166),(134,873790146729820294),(135,873792345753075846),(136,9150458839161258426482),(139,873791246241448070),(140,873793445264703622),(141,128656685842510),(142,10779845862088564680651269799918418624613686886414),(144,118209782210674),(148,752148970218078230),(152,1053968765031506022),(154,1121522763536187507),(155,100616656707630),(156,9187320822454533054599),(157,1974318),(158,100616522227758),(159,4169428079254035619857),(161,9187519004480523280431),(162,4353823444802960932895),(163,819738700904136727),(164,136904701313191),(165,1035945572643586078),(166,68727664984177),(169,8389574771),(170,69520835564681746829066359),(171,1859630),(172,842273745229897842),(173,124259243802738),(174,128655343706176),(175,70728875616289225422979103),(180,569514683064129314324029595695),(181,102815948431406),(182,136347630067776),(183,132503365959795),(185,136351656902713),(186,102815813951534),(187,129205167022126),(189,71031291804385585078034547),(190,1053936882281431087),(191,15704465523),(193,126458199982202),(194,7919788078),(195,136351656657011),(196,842273747243212914),(197,8634044598283698094194),(201,8707642418994327593016),(202,117659958984768),(204,1035946124077326383),(205,1523773),(207,8188125239),(208,11879669806),(209,98967590625448),(210,94019452526638),(211,15906717885),(212,118210050646062),(214,792727004046802990),(215,1080990366620926064),(218,6936818037214422122542),(219,136904835915970),(220,15503908978),(222,6383339152709354840110),(223,15704932470),(225,1597526),(226,14429577351),(228,128655075229750),(229,1058432783514722319),(230,131950657454192),(231,1035927979517992976),(232,132503701987442),(234,102816619585650),(235,1695790),(236,118209714733110),(237,1892398),(238,819754100241612915),(239,69520134538887692943245359),(241,1049465170840576134),(242,103916131229862),(243,544983388365709337),(244,14429372531),(245,463043376430113066136061206559),(249,1035914783901540382),(251,70729023347887042302804015),(254,126458199490675),(255,15704440947),(257,7932973730296428019826),(258,136354877882483),(263,35667111960142563678347289),(271,2434136757675242939008448914014232),(273,6899902023371278147630),(277,128658296979571),(278,126456052007027),(279,131953878499389),(280,74961333749325252397432983),(282,569508639874070957905968783407),(284,5313220783017216565290),(286,136901680873519),(287,3800385099292549177361),(290,136354878374010),(292,968361341395058823),(294,292184982321312132606376402966),(301,968374537145081902),(302,136903090692231),(303,8634112167668318134343),(310,9187564044321865908271),(311,1121522757898084399),(312,35738154827807),(313,8486331036855090610223),(315,14362787926),(317,549504031027224607),(318,211692274780987406),(319,1121499123901980838),(320,15704973435),(321,15704481843),(322,842260551560159278),(324,8633918497493259206703),(326,579414578187585191953046585391),(327,102816283713582),(332,842273746303639598),(333,581890458266155952502844833838),(334,70728469887029035943395375),(335,842273744961290286),(336,7158178967747667476526),(337,58639839069339031471800366),(340,35969712453515984687718431),(341,72846488539921029275222168),(342,124258908258418),(345,13893034102),(347,15503155315),(349,72540862402179761428758575),(351,8855473049821910712384),(353,136905372541043),(357,4464503914743111925791),(360,963870386419859479),(369,43985767284750),(381,14430134386),(387,13893034107),(391,531473140380385302),(392,531472590289027094),(397,1053944577050763280),(402,126450682830909),(403,1035941176207663182),(411,134155586912370),(412,35738154885145),(416,15705333875),(417,1117019165787373615),(419,8486340005566337261615),(434,1053922586415644795),(438,16645005501),(439,1062978718233084019),(444,126458267287747),(447,62126769537071),(448,136904768463029),(453,134155586650226),(454,62264255011647071046721553),(466,16108069053),(478,7158178972145177116786),(483,134704335839346),(485,129204830994486),(489,68727664902204),(496,117655731068992),(498,35737886392351),(499,16712007795),(501,1017928977057505394),(502,391843957598208031),(503,136354610167922),(504,16443146355),(505,16645005492),(518,102816418250906),(519,842273745968218226),(521,6936818045460558168178),(532,1121499123834839191),(535,842273746773524594),(537,118210990366855),(544,43525941701110664744402992),(547,1058448728715944075),(549,563012080190742557),(550,7933045807684426907800),(551,131945757868079),(552,2312442300355490579888528234397714),(554,124259243827314),(558,14647165183078376472610),(559,1121520564580032626),(563,68311208710241123220471862),(568,1035946125889749192),(569,9150602976892477169778),(574,14429511794),(575,134155586953330),(577,1035908187906162790),(578,842274297670066290),(580,846779546565165170),(582,842274297670320242),(584,1080944184179867760),(585,69520835506141543776256047),(602,118208976740466),(603,8338770595064497520754),(606,8670816494190054449266),(607,128107534303346),(609,14429634674),(610,136901547155571),(616,292766964282286097),(618,292764765259030545),(620,35738154827823),(621,126458199466099),(624,8855473083357954695207),(627,136354877857907),(639,15705358563),(652,8855085717161930776614),(662,4353683833213707083798),(667,9150602976892342558834),(672,74960300722629581623836786),(676,102816619323506),(682,124255217016946),(694,4353724365611158724633),(700,842273747041992818),(701,70730056581745549841088627),(705,846779546565034098),(707,549504033309073455),(724,6899902032168378056819),(728,15704481907),(738,83571139043352),(746,963881381267652723),(748,1058448729051324530),(756,8634044613675988369522),(760,136901480063142),(762,16174243955),(772,8855486620552029077654),(782,963857191877664907),(796,4612194984014522097711),(799,1974499),(800,136354878636151),(803,136354878374007),(807,968374535870169230),(808,508950193300037649),(815,1035907085977903135),(818,80273610948672),(822,8188248111),(825,6752183951195412414550),(829,117659958960192),(830,963870386419589150),(831,117659959001207),(832,131949717233711),(833,1121496924475826326),(836,1117010365936230430),(840,102815008735374),(841,14429905043),(853,508950193299922958),(857,136904768413849),(858,1035930175722233917),(859,127005807738934),(860,128649974521917),(865,216198623187427342),(878,4612194984014454988817),(882,12685050025),(887,1117021357562339383),(903,102816283967647),(910,131951059410991),(925,16712106153),(926,6715263390866586460175),(931,103366643826847),(942,14430126215),(979,118210789040281),(1001,1116992773347090489),(1008,115462278439071),(1009,102816485294234),(1022,12685041841),(1024,873796744135131270),(1044,1121530460318908568),(1050,963870386017198219),(1057,927828394320977935),(1059,463918595744325646),(1061,1080966175754420251),(1065,927828388952268815),(1067,103366643761311),(1081,549472143847800858),(1089,1053957775351300234),(1095,7933045807683017572498),(1102,1058445978594369566),(1105,1121514518809747640),(1115,62126769504303),(1116,508942495712141337),(1126,1035941172315086919),(1127,128655343706227),(1132,968375087236792473),(1136,124806650757288),(1145,563012083009462301),(1147,129206710657163),(1150,963870386016215063),(1164,3800385093794521276447),(1178,136902688047273),(1181,126456051982423),(1182,6715299469142836846608),(1184,927820692370874383),(1196,131957099815024),(1198,126458199982199),(1202,126456051982451),(1203,15704998011),(1206,1117021362931589240),(1207,1053944577990287390),(1211,1053944579600900150),(1212,8855491099955487432747),(1213,128653464657950),(1220,1117024663345487984),(1227,1116971880411979792),(1232,117655999504470),(1233,1053968771004162154),(1237,1080992568866095151),(1243,7158160953350030549130),(1249,128652525133840),(1250,4612194984014454841361),(1251,1053944577587634200),(1257,7158178974346951868550),(1258,131949650665584),(1260,136347697217651),(1263,544997681681260569),(1282,1035945575864393792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577220 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x128c4a082f30195 0x642d3859b0b46 0x48403340878e3a 0x21a061c3fd0806) (w 0x154061808b068e 0x17fc00a8033006a 0xd401980550186 0x19b4019c1db002b)) (q (w 0x1561d78014806b 0x1d201ac03512ce 0x22e1a080878286 0x10dc0cd837f03ed) (w 0x5401983af006a 0x212c11788728197 0x25e401a8591086e 0x3fc01980cb00aa))) (q (q (w 0x16944e285ac806b 0xdfc00c859b0946 0x540ed819b075e 0xebc0444055806a) (w 0x642eb85a7002a 0xcc02a80350966 0x1f41d3896e802b 0x52019c041002a)) (q (w 0xce01980358752 0xca020c13b0029 0x34404c40558042 0x25c032819b0832) (w 0x156020803300aa 0xca032c23d0065 0x19420185a304de 0xd402a80670082)))) (q (q (q (w 0x1561d380148067 0x139c02a88cf0cd9 0x15600a83a90082 0x8402a4065826a) (w 0x8d406b864e80fb 0x6642d1858d0d6a 0x1f426d83fd0182 0x19402a8041005a)) (q (w 0x25da01ac0350066 0x191c00a801b074e 0x1dc4b6405580de 0x6c18d89c702ba) (w 0x3fc07e813b074e 0x130a032c0150066 0x190401980c1006a 0x541d4805500ca))) (q (q (w 0xe9c031801a80ab 0x18e00a8055005a 0x19c201802100a9 0x541d485a30242) (w 0x860198063006a 0xb42c680c30035 0x15401980630752 0x5a44d14065802a)) (q (w 0x194010801b0186 0xb407f83a90242 0xcc0318041074e 0xd400c801500aa) (w 0x640aa80828043 0x8400780130012 0x8cc00ac0150752 0x864b281848033))))) (q (q (q (q (w 0x94411180951105 0x52016c0150fc6 0x5e400a403382e2 0x1060bb8014806b) (w 0x5202ac3bd0029 0x39400a406381ce 0x19e071801480cb 0x52037c2470029)) (q (w 0x92c00a40778486 0x20e127801480fb 0x41a044c2510029 0x75400a40958032) (w 0x2660b58014812f 0x52061c1750029 0x90400a40cb83a6 0x35e1f5801481a3))) (q (q (w 0x52071c42f0029 0x117c00a40e583be 0x3ae233801481cf 0x52077c8570029) (w 0x32400a410788e6 0x42e47b80148193 0x52089c4890029 0x12dc00a4115891a)) (q (w 0x49e25e8014824b 0x52099c5370029 0xa1400a41358a82 0x53e0da80148287) (w 0x520a8c40d0029 0xa3400a41558512 0x5862bc801482bb 0x520b2c4470029)))) (q (q (q (w 0x74400a41678b06 0x5ae0bd801482d3 0x520b8c7e10029 0xa3c00a4007800e) (w 0x5de14c801482eb 0x520bcc27f0029 0x103c00a417b8852 0x63e2098014830b)) (q (w 0x11420cbc5a90029 0x1d1c00a40198032 0x6760f580148337 0x520d5c5490029) (w 0x62400a415982b2 0x6d614d80148313 0x520ddc5d90029 0x29400a407180e2))) (q (q (w 0x70614f8014814b 0x520e8c70f0029 0xa8400a41d3890a 0x77e151801483ab) (w 0x520d4c1a90029 0x274c00a40f581ea 0x4e609c801483c3 0x520f5c6910029)) (q (w 0x4400a403f807e 0x5606d80148023 0xee0ea80550075 0x36e20e82130b59) (w 0x7b622a83f308fd 0x5e20f7c2810409 0x6a09bc227026e 0x6b20fac1090502)))))) (q (q (q (q (q (w 0x4640c6813d02b2 0x2ea08cc17504d2 0x17c40d140bb84ce 0x4f609b8099034a) (w 0x4e604c813903a9 0x7aa0bac1a90305 0x4f6061813d136e 0x7440bd814303c1)) (q (w 0x7fa09ec177027a 0xb2020c6470082 0xb60eb80410212 0xfbc27f810b0369) (w 0xea020c2fb0eba 0x97c0af403b8186 0x191c17b801b12f6 0x75c020827702bf))) (q (q (w 0xdb419b802d0212 0xb408484ff03be 0xc0af888282ef 0x10413b810902ee) (w 0x6a016c02d03ae 0x2ec2be404181d2 0xe2a05dc56509ca 0x912068c0d106da)) (q (w 0x9120afc1090b62 0x6fa0bbc06f002e 0x4240bb407780ee 0x10742d64177805a) (w 0x36e06d86ee8307 0x6c01b808507da 0x191c03b807d038e 0x13fc0f6817704ee)))) (q (q (q (w 0xb6016815f0212 0x144c281897b033d 0x11c2016c109005a 0xb4203bc2fb1146) (w 0x113203ec09b0986 0x130c0ad807701a6 0x12c017409b85f6 0x30c01d81a10346)) (q (w 0x1fa017c1570132 0xe413487fd0062 0xbe0a8802f0106 0xbc02d806100a9) (w 0x24d40d1402f82a2 0x6b2018c099009a 0x20c3fe81c70252 0xc1410580428073))) (q (q (w 0xfb417182710956 0x1aac1878311004a 0x28c01c804f00e6 0x3ec4ac808504be) (w 0x20c12981c70036 0xbc081803100d2 0x42409d807502a2 0x26c4ae827701ce)) (q (w 0xb401081d702ae 0x23c0de89c2804b 0x106407983830256 0x28c02986510412) (w 0x3ec4ac808504be 0x71c03a80e70036 0x11f44ae827700de 0x42419482ad00aa))))) (q (q (q (q (w 0x18c0ab813b03ae 0xb60168021004a 0x14544bd80490a2d 0xca419b83e9005a) (w 0x840ab81090276 0x960ba8021804a 0x21412f81e701d1 0x9dc07e8025006e)) (q (w 0x8408481d70352 0xbe07e8020805b 0xf1c39d8829029d 0x20d40a140319106) (w 0xc400b40398352 0xbc01c80250b62 0x75c084802d0042 0x1312010c02100ce))) (q (q (w 0x4240f7402583f2 0x3440b3402d8042 0x42427f8021005a 0x5840bf80a4805f) (w 0xbe0848021005e 0x68c0d580d903f9 0x42414080990272 0xf9a018c021026e)) (q (w 0x940d640398c12 0xe42ea857b007a 0x32c0bd80c9031a 0x58409b80830112) (w 0x75c010802f0062 0x8c2012c13b0212 0xbe100820703ca 0xb409985550269)))) (q (q (q (w 0x30c08484ff0042 0x45c0174039804a 0x704036825b021a 0xb404b81130aaa) (w 0xe4012828109fe 0xc4016c1090042 0xc60fa8020805f 0x96c03280630905)) (q (w 0x8401884db07fa 0x155408c4031804a 0x13fc018811301ce 0x8401680250212) (w 0x6f40814031805e 0x94017806303c2 0x32426281f90452 0x840168097026e))) (q (q (w 0x4f401640258062 0x860ed8021004a 0x169c2cd84410b59 0x51c07940258b4a) (w 0xe3425c402d8aca 0x1aaa017c9d50c0a 0x275425c85dd119a 0xe64b2866c8063)) (q (w 0x147430289190bb9 0x106c1d8857d0d02 0xe6010822b0072 0xe601c85f50459) (w 0xc4201dc1530a39 0x161c010403d849a 0xb5401a836e8087 0xe415b800c8093))))))) (q (q (q (q (q (q (w 0x13942258564801b 0xea42be85770042 0x20a006c00d0072 0x18c01a8049074a) (w 0x10cc1f88078806b 0x174241403981ea 0x66405980350072 0x139c0f440398042)) (q (w 0xe61d7800d0072 0x1a040ce80b70989 0x106c4ea85dd0b5a 0xe426d801b0042) (w 0x4042e24049875e 0x15c35589df0972 0x26842ee85ad119a 0x8420d89d513b2))) (q (q (w 0xe426d80490036 0xff401d4039875e 0xe61d780390a26 0x22da01dc3e10035) (w 0x1260d984d90102 0x82025c17f0c21 0x16c41a0803b010e 0x22c010403b8072)) (q (w 0x17ac2978048809b 0x6c1ff804d0bc6 0xd4420485b10076 0x844d580210072) (w 0x16c40b6803b8072 0x12430c404d8072 0x6c1fa860b0a7e 0x841a8804d0b62)))) (q (q (q (w 0xec102803b0072 0x179201dc0390b62 0x8400d83ff010e 0x17c02585b10682) (w 0xe601c85b10076 0xb0c03a403b8752 0xe9c01c40498072 0x12401d84e703fe)) (q (w 0xee00682b30073 0xe2024c3b50071 0x840cc8483004e 0xe4006825d07fa) (w 0xee01d804909b6 0x8401381e102a9 0xc1c02482048097 0x3601d800d0072))) (q (q (w 0xe626e81010971 0x65a01dc22902f1 0x200407c4049821e 0x5f2026c02100f6) (w 0x5540cb81dd0246 0x12405c80f880a7 0x340b5802100f6 0x135c22584ba8093)) (q (w 0x156227821109ba 0xf202dc3a903f9 0x3fc024405d854a 0xd43394049801a) (w 0x1240608693074e 0x1ea01ac00d0612 0x3fc006404981fe 0x16b411c85dc80bf))))) (q (q (q (q (w 0x134044816302a6 0x8413b83ff00be 0x136006803501c2 0x26dc024c04901f1) (w 0x38402681e10112 0xec40068021006a 0x8404389aa806b 0xd42d8816f0682)) (q (w 0x13601a85b1030e 0x15638e80550175 0xd42d8804d00d5 0x2c05c8048809b) (w 0xf9c1b081e28017 0x1362024c0c10632 0x186427d81b104ce 0x12400d83f5132e))) (q (q (w 0x193c038800b00b2 0x1b74254400b8b62 0x173c2f285e30bd6 0x1c74012801b07fe) (w 0x962d8805b0b62 0x13400580ff0042 0x2e010800d006a 0x12c00580350051)) (q (w 0x922005c0350016 0xa6005800d017e 0xffc00d841b005d 0x3fc01083a704ee) (w 0xec400683af0052 0x14001802100a6 0xc44d040058016 0xe9c26d801b0836)))) (q (q (q (w 0x9407c804f075e 0x3e405780ff038a 0x340058005017a 0x4fc2d340058042) (w 0x2e2cd85a30946 0x1600680670009 0x141c2b2820f0b45 0x8240e9400d898e)) (q (w 0x1334108856a804b 0x168c202800c8053 0x174269400d8aca 0x252017c0210422) (w 0x3cc23480190002 0x124c13e818108ba 0x2741068405025e 0x214c2d1800d042a))) (q (q (w 0x149c2cf8565098e 0x601080050a0e 0x362be810509c9 0x3429683a709c1) (w 0x76447e400d916e 0x14010800d013a 0x22dc1d381ae801b 0x400684370042)) (q (w 0x352006c387075e 0x2274289812f00fa 0x84002800d0a06 0x33c267400d875e) (w 0xf2a00cc211005e 0x8400c80bb0366 0x257200cc00500fa 0xa4104801900ee)))))) (q (q (q (q (q (w 0x400687d3000a 0x1b92000c387075e 0x39400a800d823e 0x130a00ac021000a) (w 0x6600281bb0156 0x3c417883050239 0x281404f88470622 0xe1c0a680190b3a)) (q (w 0x131c2cf8007007e 0x141d385a70b46 0xebc01088530a0e 0x642ce402f8002) (w 0xebc2d1802f0806 0x82422740198002 0xebc00c8021002a 0x15b2000c001074e))) (q (q (w 0x21400b80e9038e 0x3ec336401984f6 0x16b200cc0210032 0xbe2d2802b8056) (w 0x46c2b6828304f5 0x4002802f03b2 0x168a018c0cf0042 0x142b284050372)) (q (w 0x441d48324806b 0x8415484050672 0x4600281d9000a 0xd400881b9064d) (w 0x4600280cf0062 0x400c8001005d 0x19fc22586b68033 0x24ec33d840709ca)))) (q (q (q (w 0x8400882770032 0x10140dc85128023 0x140c00280690cfa 0x168a008c0010022) (w 0x4ac08a40198752 0x6cc45b80930412 0x56a017c0050042 0xd604b80318c7e)) (q (w 0x1401081b91355 0x1404b80310093 0xd2018c0010022 0x15c0174035800a) (w 0xbe00280070042 0x31c33280630309 0x13612983d28097 0x74026829d0225))) (q (q (w 0xc0ac814101c6 0xa0400382bb0096 0xfc1ce81ab0062 0x1400880211356) (w 0xe00085a50b4e 0x9ec00184030031 0xa0400280070042 0xc42ce80010022)) (q (w 0x18740aa40038a0e 0x1404b8021030a 0x113c01281cc8033 0x76002802100c6) (w 0x7431f832901ad 0x40188019005e 0xe00280110006 0x6601080f70a2d))))) (q (q (q (q (w 0xa0400c83a90295 0xc400180010022 0x130c08580228003 0x37a001c00505f6) (w 0x460ad84c3038e 0xc13b80ff0015 0x401083a7075e 0x101409780108007)) (q (w 0x1241d4863f0b46 0xaa005c0050042 0xc2d2800b0cf6 0x26dc0c240038aca) (w 0x1404b806703a2 0x2a42ce400b82ca 0x2a00cc2810242 0x492005c005012e))) (q (q (w 0x66c0a8838106be 0x844d5809700ce 0x54200ec00b000a 0x74011c16900ce) (w 0x6200ec005012e 0xc00e85ab0016 0x17a2001c001000a 0x2e03380ef096a)) (q (w 0xc01080ff00a9 0x7600083a70033 0xaaa00cc0190001 0x1dc00584bf034e) (w 0x2e0b483a900ce 0x9600d80a101d1 0x84449e823f09a5 0x9dc4ae80250052)))) (q (q (q (w 0x5a40a881c70016 0x7400180190752 0x407f80670042 0x18e42be400b800a) (w 0x127c2ba857705e6 0xa6010856b01fe 0xa41d4895d0391 0xc002800b03b2)) (q (w 0x92005c001003a 0x6c00b8085038e 0x191c27f81ed04ee 0x2c0b980190752) (w 0x29a005c01d000a 0x25c0cd80ff04a6 0xc0008021000a 0x8c00040038016))) (q (q (w 0xc002800b012e 0x2001c3b10003 0x67c2d1400b876a 0xb7400380198aca) (w 0x19b200ec0050002 0x8410888b712b2 0x8e2038041080e 0x223a012c1b70831)) (q (w 0xb7400382fb011a 0x60c00e4029800a 0x2142c3401d8b4a 0x257400e80230aee) (w 0xc27f802904ee 0x416e80070042 0x41d5800b000a 0x9dc0e3802c803b)))))))) (q (q (q (q (q (q (w 0x19c013801102aa 0x1c2b2801d0042 0x4bc002800105ba 0x1c2b285a3080a) (w 0xc27f802105ba 0x4600280010016 0x21407488b912b1 0x574062895d0036)) (q (w 0xb740038067004e 0x4400283ab0042 0x400e800b0006 0xe09886048003) (w 0xbec048810b0405 0x2e002800108fa 0x166c2d18a050079 0x82008c0a30042))) (q (q (w 0x7c41f2401d8cda 0x99410f40238d86 0x9c41f2812d04c2 0x406680210d86) (w 0x63c0068272804f 0x8434182290162 0xebc00280970002 0x15941d88010801b)) (q (w 0xebc005895d04ee 0x40432f80208017 0x72c36140118002 0x408080210e3a) (w 0x84008812f074e 0x6c40134011875e 0x15f42b9849f0e7a 0x2c00885210ade)))) (q (q (q (w 0x4041d784090042 0x40428c400b8002 0x15942d1812f0002 0xebc2cd83a70042) (w 0x42c08840118762 0x1423e82fb0122 0x6c402240278002 0x197c09782cb0d86)) (q (w 0x406681011086 0x134424f40298042 0x15f427282670202 0xec400080210052) (w 0xebc008802704ee 0x99c26f400b8016 0x8424d81b109b2 0x141c000851d0202))) (q (q (w 0x2d4261400b8016 0x64c2d582bf140a 0x62401981270322 0x88408388e1066a) (w 0x400a8209044a 0x1400382dd074e 0x2e005800d075e 0x9da006c4070039)) (q (w 0x36c01b4011828a 0x2d40c580e2802b 0x7600280970002 0x9e2d583f90b39) (w 0x92014c1830b49 0xea438e80ad0412 0x9600080210202 0x135401c841d0d71))))) (q (q (q (q (w 0x84012801501ba 0xa40428001019a 0x7c04d40158016 0x10dc008800509fe) (w 0xc0978017038e 0x840058085002a 0x7b416582768023 0xc0978011006e)) (q (w 0x214014801509fe 0x25ec00580050042 0x99c26840038016 0x3424f84e50afa) (w 0x6e40808277032a 0x400280030042 0x460808000801b 0x5600680030031))) (q (q (w 0x1440d880230175 0x4400a801b039e 0x36010800d0006 0xea428b80ed0b0d) (w 0x140c0f98021000a 0xe001800d0a0e 0x2c413681491355 0x1a0c114803b0d66)) (q (w 0xb7404b80010042 0x2622003c005000e 0x19b40038027005e 0x84001800b0502) (w 0x36001800b003a 0xd41a140118752 0x1c0108281001a 0x36008800b0006)))) (q (q (q (w 0x1e9c071836b020d 0x25c00080b511b2 0x10a002c007000a 0xea428b80050d12) (w 0x2c00180070502 0x34023800d0a0e 0x2c0018281000e 0xc07e80008007)) (q (w 0x2001c2970003 0xa5400040058012 0x260078000800f 0x2005c0130001) (w 0x23cc2cc400d8526 0x12442e683af0b7e 0x24002800b09d6 0x35c2b4400f8002))) (q (q (w 0x1c1fe84050023 0x16d2009c0010006 0xab41bc81c7028a 0x16ec00985cd0836) (w 0xc0038001001e 0x106c06b80eb025e 0x142c00785bb0b9a 0x1c00480050006)) (q (w 0x16ec009801b0002 0xd9200ac001001e 0x2c00280090212 0x16ec00980150036) (w 0x340b88001001e 0xe9c1b2400d800e 0x240058005001a 0x101c1ff8010801f)))))) (q (q (w 0xe00180070002 0x3400983a90b75 0xec4007801b0002 0x60e18000800f) (w 0x24002800706c9 0x4001801b0016 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h80 h95 h96 h109 h110 h111 h112 h123 h125 h128 h143
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u106 := (R u112 (R u110 (R u109 Z2356 109) 110) 112)
  have u102 := (R u112 (R u110 (R u109 Z2357 109) 110) 112)
  have u126 := (R u112 (R u110 (R u109 Z2358 109) 110) 112)
  have u78 := (R u112 (R u110 (R u109 Z2359 109) 110) 112)
  have u48 := (R u112 Z2435 112)
  have u108 := (R u112 (R u110 (R u80 Z2474 80) 110) 112)
  have u104 := (R u112 (R u110 (R u80 Z2476 80) 110) 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577220 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1389 u95 95) u123 123),(R u63 Z3031 63),Z4155⟩,⟨Z406,(R (R Z1629 u16 16) u160 160),Z3730,Z406⟩,⟨(R u112 (R u80 Z821 80) 112),(R u109 Z2109 109),Z3963,(R u112 (R u80 Z821 80) 112)⟩,⟨(R u18 Z1077 18),Z2692,Z4051,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1423,(R u63 Z3135 63),(R u65 Z126 65)⟩,⟨Z522,(R (R (R u98 (R Z1745 u66 66) 98) u102 102) u106 106),Z3902,Z522⟩,⟨(R u82 Z909 82),Z2231,Z3983,(R u82 Z909 82)⟩,⟨(R u119 Z1159 119),Z2767,(R Z4072 u96 96),(R u119 Z1159 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1478,(R u63 Z3246 63),(R u65 Z238 65)⟩,⟨Z557,(R u34 Z1811 34),Z3922,Z557⟩,⟨Z963,Z2539,Z4014,Z963⟩,⟨Z1214,(R (R Z2880 u55 55) u184 184),Z4095,Z1214⟩⟩,⟨⟨Z332,Z1513,Z3495,Z332⟩,⟨(R u109 Z659 109),(R (R Z1982 u55 55) u167 167),(R Z3942 u78 78),(R u109 Z659 109)⟩,⟨Z1021,(R u119 Z2626 119),(R Z4033 u126 126),Z1021⟩,⟨(R u18 Z1299 18),(R (R Z2959 u123 123) u125 125),Z4118,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1394,Z3071,Z4159⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1663 1) 34),Z3794,(R u1 Z426 1)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2170,Z3967,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1108 82),Z2706,Z4057,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1430,(R Z3199 u190 190),(R u65 Z130 65)⟩,⟨Z542,Z1778,Z3907,Z542⟩,⟨(R u82 (R Z916 u66 66) 82),(R u110 (R u109 Z2309 109) 110),(R Z3988 u96 96),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u119 Z1171 119),(R u127 (R u119 Z2837 119) 127),(R Z4076 u96 96),(R u119 Z1171 119)⟩⟩,⟨⟨Z276,(R Z1494 u95 95),(R u63 Z3268 63),Z276⟩,⟨Z562,(R u98 Z1841 98),Z3926,Z562⟩,⟨Z969,(R u98 (R u82 Z2577 82) 98),Z4018,Z969⟩,⟨Z1248,(R (R Z2911 u104 104) u128 128),Z4100,Z1248⟩⟩,⟨⟨Z336,(R (R (R Z1552 u78 78) u96 96) u126 126),Z3521,Z336⟩,⟨(R Z665 u78 78),(R u119 Z2000 119),(R (R Z3946 u78 78) u96 96),(R Z665 u78 78)⟩,⟨Z1048,(R u119 Z2633 119),Z4037,Z1048⟩,⟨(R u82 Z1325 82),Z2965,Z4122,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1400,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4163⟩,⟨(R u65 Z449 65),(R u98 (R u65 Z1689 65) 98),Z3854,(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2196 u171 171),Z3974,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1120 82),(R (R Z2726 u55 55) u181 181),Z4061,(R u82 Z1120 82)⟩⟩,⟨⟨Z174,(R Z1446 u96 96),(R u63 Z3233 63),Z174⟩,⟨Z546,Z1789,Z3913,Z546⟩,⟨Z936,(R u63 Z2401 63),Z3996,Z936⟩,⟨Z1190,(R u127 (R u119 Z2846 119) 127),Z4080,Z1190⟩⟩,⟨⟨Z308,(R (R Z1499 u95 95) u125 125),Z3324,Z308⟩,⟨(R u80 Z596 80),(R u109 Z1892 109),Z3933,(R u80 Z596 80)⟩,⟨(R u18 Z985 18),Z2594,Z4022,(R u18 Z985 18)⟩,⟨Z1268,Z2930,Z4107,Z1268⟩⟩,⟨⟨Z343,(R u63 Z1563 63),Z3635,Z343⟩,⟨(R u80 Z751 80),Z2017,(R Z3954 u78 78),(R u80 Z751 80)⟩,⟨Z1058,Z2647,Z4043,Z1058⟩,⟨Z1350,(R (R Z3016 u106 106) u126 126),Z4144,Z1350⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1406,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4167 u126 126)⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),(R u34 Z1720 34),(R Z3896 u78 78),(R (R (R Z510 u66 66) u78 78) u106 106)⟩,⟨(R u82 Z902 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3978,(R u82 Z902 82)⟩,⟨(R (R Z1151 u55 55) u151 151),(R Z2751 u125 125),(R Z4066 u96 96),(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1469 u157 157),(R u63 Z3239 63),(R u65 Z231 65)⟩,⟨Z551,Z1796,(R Z3917 u126 126),Z551⟩,⟨Z951,Z2513,Z4008,Z951⟩,⟨Z1200,(R u127 (R u119 Z2852 119) 127),Z4091,Z1200⟩⟩,⟨⟨Z328,Z1503,Z3488,Z328⟩,⟨Z621,(R u34 Z1906 34),Z3937,Z621⟩,⟨(R u82 Z1000 82),(R (R Z2616 u55 55) u179 179),Z4029,(R u82 Z1000 82)⟩,⟨Z1280,(R Z2935 u185 185),Z4111,Z1280⟩⟩,⟨⟨Z347,(R u63 Z1571 63),Z3691,Z347⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2089 u45 45),(R Z3958 u78 78),(R (R Z776 u95 95) u111 111)⟩,⟨Z1069,Z2678,Z4047,Z1069⟩,⟨Z1369,(R u63 Z3024 63),(R Z4151 u126 126),Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1390 u95 95) u123 123),(R u63 Z3035 63),Z4156⟩,⟨(R u1 Z415 1),(R (R Z1630 u16 16) u160 160),Z3756,(R u1 Z415 1)⟩,⟨(R (R u80 (R Z824 u78 78) 80) u96 96),(R Z2114 u106 106),Z3964,(R (R u80 (R Z824 u78 78) 80) u96 96)⟩,⟨(R u18 Z1087 18),Z2693,Z4052,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1424,(R u63 Z3137 63),(R u65 Z127 65)⟩,⟨Z531,Z1746,(R Z3903 u96 96),Z531⟩,⟨(R u82 Z910 82),Z2233,Z3984,(R u82 Z910 82)⟩,⟨(R u119 Z1165 119),(R (R Z2804 u102 102) u126 126),(R Z4073 u96 96),(R u119 Z1165 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1479,(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u65 Z239 65)⟩,⟨Z558,(R u34 Z1813 34),Z3923,Z558⟩,⟨Z964,(R u34 (R u18 Z2551 18) 34),(R Z4015 u126 126),Z964⟩,⟨Z1215,(R (R Z2881 u55 55) u184 184),Z4096,Z1215⟩⟩,⟨⟨Z333,Z1514,Z3496,Z333⟩,⟨(R u109 Z660 109),(R (R Z1983 u55 55) u167 167),(R Z3943 u78 78),(R u109 Z660 109)⟩,⟨Z1023,(R u119 Z2627 119),Z4034,Z1023⟩,⟨(R u82 Z1316 82),(R (R Z2960 u123 123) u125 125),Z4119,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1395,(R Z3093 u188 188),Z4160⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1666 1) 34),Z3800,(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2191 u171 171),Z3968,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1109 82),Z2709,Z4058,(R u82 Z1109 82)⟩⟩,⟨⟨Z139,Z1436,(R (R Z3200 u46 46) u190 190),Z139⟩,⟨Z543,Z1779,Z3910,Z543⟩,⟨Z917,(R u109 Z2320 109),Z3992,Z917⟩,⟨(R u119 Z1174 119),(R u127 (R u119 Z2840 119) 127),(R Z4077 u96 96),(R u119 Z1174 119)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),(R (R Z1495 u95 95) u125 125),(R u63 Z3269 63),(R (R (R Z298 u66 66) u78 78) u102 102)⟩,⟨Z564,(R (R Z1850 u104 104) u108 108),Z3927,Z564⟩,⟨(R u18 Z971 18),(R u98 (R u82 Z2583 82) 98),(R Z4019 u96 96),(R u18 Z971 18)⟩,⟨Z1260,Z2912,(R Z4101 u126 126),Z1260⟩⟩,⟨⟨Z340,(R u63 Z1557 63),Z3559,Z340⟩,⟨(R (R Z692 u16 16) u142 142),(R u119 Z2003 119),(R Z3948 u78 78),(R (R Z692 u16 16) u142 142)⟩,⟨Z1051,Z2636,Z4038,Z1051⟩,⟨(R u82 Z1329 82),Z2966,(R Z4123 u126 126),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1401,(R (R Z3119 u123 123) u128 128),(R Z4164 u126 126)⟩,⟨(R u65 Z450 65),(R u98 (R u65 Z1692 65) 98),Z3866,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2211,Z3975,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1126,(R u119 Z2738 119),Z4062,Z1126⟩⟩,⟨⟨(R Z188 u66 66),Z1447,(R u63 Z3235 63),(R Z188 u66 66)⟩,⟨Z547,Z1790,Z3914,Z547⟩,⟨Z940,(R u63 Z2402 63),Z4004,Z940⟩,⟨Z1191,(R u127 (R u119 Z2847 119) 127),Z4081,Z1191⟩⟩,⟨⟨Z309,Z1500,Z3328,Z309⟩,⟨(R u80 Z597 80),(R u109 Z1893 109),Z3934,(R u80 Z597 80)⟩,⟨(R u82 Z997 82),Z2603,Z4023,(R u82 Z997 82)⟩,⟨Z1273,Z2932,Z4108,Z1273⟩⟩,⟨⟨Z344,(R u63 Z1566 63),Z3639,Z344⟩,⟨(R u80 Z752 80),Z2021,(R Z3955 u78 78),(R u80 Z752 80)⟩,⟨Z1059,Z2652,Z4044,Z1059⟩,⟨(R Z1364 u155 155),(R (R Z3017 u106 106) u126 126),Z4146,(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1411,(R u63 Z3125 63),(R u65 Z115 65)⟩,⟨Z512,(R u34 (R Z1729 u2 2) 34),Z3897,Z512⟩,⟨(R u82 Z903 82),(R (R Z2222 u111 111) u123 123),Z3979,(R u82 Z903 82)⟩,⟨(R (R Z1153 u55 55) u151 151),Z2753,(R Z4067 u96 96),(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1470 u157 157),(R u63 Z3240 63),(R u65 Z232 65)⟩,⟨Z554,Z1798,(R Z3918 u78 78),Z554⟩,⟨Z952,Z2525,Z4010,Z952⟩,⟨Z1202,(R u119 Z2855 119),Z4092,Z1202⟩⟩,⟨⟨Z329,Z1504,Z3489,Z329⟩,⟨Z656,(R u34 Z1917 34),Z3938,Z656⟩,⟨(R u82 Z1007 82),(R (R Z2619 u55 55) u179 179),Z4030,(R u82 Z1007 82)⟩,⟨Z1282,(R Z2938 u185 185),Z4112,Z1282⟩⟩,⟨⟨Z349,(R u63 Z1572 63),Z3697,Z349⟩,⟨(R u80 Z808 80),(R u109 Z2102 109),(R Z3959 u78 78),(R u80 Z808 80)⟩,⟨Z1071,Z2681,Z4048,Z1071⟩,⟨Z1370,(R u63 Z3025 63),(R Z4152 u126 126),Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1392 u95 95) u123 123),(R u63 Z3036 63),(R Z4157 u126 126)⟩,⟨(R u1 Z421 1),(R (R Z1631 u16 16) u160 160),Z3773,(R u1 Z421 1)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2119 34),Z3965,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1103 82),Z2696,Z4053,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1428,(R u63 Z3139 63),(R u65 Z128 65)⟩,⟨Z539,Z1763,Z3904,Z539⟩,⟨(R u82 Z912 82),(R Z2249 u48 48),Z3986,(R u82 Z912 82)⟩,⟨Z1167,(R (R Z2805 u102 102) u126 126),(R Z4074 u96 96),Z1167⟩⟩,⟨⟨Z244,Z1481,(R u63 Z3265 63),Z244⟩,⟨Z559,(R u98 Z1828 98),Z3924,Z559⟩,⟨Z966,(R u34 (R u18 Z2557 18) 34),(R Z4016 u126 126),Z966⟩,⟨(R Z1230 u96 96),(R (R Z2883 u55 55) u184 184),Z4098,(R Z1230 u96 96)⟩⟩,⟨⟨Z334,Z1515,Z3498,Z334⟩,⟨(R u109 Z663 109),(R (R Z1984 u55 55) u167 167),(R Z3944 u78 78),(R u109 Z663 109)⟩,⟨Z1032,Z2630,(R Z4035 u96 96),Z1032⟩,⟨(R u82 Z1319 82),(R (R Z2961 u123 123) u125 125),Z4120,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1397,(R Z3096 u188 188),(R Z4161 u126 126)⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1668 1) 34),Z3823,(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2193 u171 171),Z3969,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1113 82),(R (R Z2721 u55 55) u181 181),Z4059,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z164 u2 2),Z1440,(R (R Z3201 u46 46) u190 190),(R Z164 u2 2)⟩,⟨Z544,Z1780,Z3911,Z544⟩,⟨Z924,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3994,Z924⟩,⟨(R Z1176 u95 95),(R u127 (R u119 Z2841 119) 127),(R (R Z4078 u96 96) u126 126),(R Z1176 u95 95)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u78 78) u102 102),(R (R Z1496 u95 95) u125 125),(R u63 Z3271 63),(R (R (R Z299 u66 66) u78 78) u102 102)⟩,⟨Z565,Z1852,Z3928,Z565⟩,⟨(R u18 Z972 18),(R u98 (R u82 Z2586 82) 98),Z4020,(R u18 Z972 18)⟩,⟨Z1262,Z2921,(R Z4102 u126 126),Z1262⟩⟩,⟨⟨Z341,(R u63 Z1560 63),Z3582,Z341⟩,⟨(R (R (R Z694 u16 16) u46 46) u142 142),(R (R Z2006 u104 104) u111 111),(R Z3949 u78 78),(R (R (R Z694 u16 16) u46 46) u142 142)⟩,⟨Z1052,(R u119 Z2639 119),Z4039,Z1052⟩,⟨(R u82 Z1332 82),Z2990,Z4141,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1402,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4165⟩,⟨(R u65 Z452 65),(R u98 (R u65 Z1694 65) 98),Z3868,(R u65 Z452 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3976,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1129,(R u119 Z2739 119),Z4063,Z1129⟩⟩,⟨⟨Z194,Z1454,(R u63 Z3236 63),Z194⟩,⟨Z548,Z1792,Z3915,Z548⟩,⟨Z941,Z2488,Z4005,Z941⟩,⟨Z1192,(R u127 (R u119 Z2849 119) 127),Z4082,Z1192⟩⟩,⟨⟨Z310,Z1501,Z3357,Z310⟩,⟨(R Z615 u108 108),(R u109 Z1898 109),Z3935,(R Z615 u108 108)⟩,⟨(R u82 Z998 82),Z2604,Z4027,(R u82 Z998 82)⟩,⟨Z1274,(R Z2933 u185 185),Z4109,Z1274⟩⟩,⟨⟨Z345,(R u63 Z1568 63),Z3641,Z345⟩,⟨(R u80 Z755 80),(R Z2037 u48 48),(R Z3956 u78 78),(R u80 Z755 80)⟩,⟨Z1063,Z2670,Z4045,Z1063⟩,⟨(R Z1366 u155 155),(R u63 Z3019 63),Z4148,(R Z1366 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1413,(R u63 Z3126 63),(R u65 Z116 65)⟩,⟨Z518,(R u98 Z1730 98),Z3900,Z518⟩,⟨(R u82 Z906 82),Z2226,(R Z3980 u126 126),(R u82 Z906 82)⟩,⟨(R (R Z1154 u55 55) u151 151),Z2755,(R Z4068 u96 96),(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1471 u157 157),(R u63 Z3242 63),(R u65 Z233 65)⟩,⟨Z555,Z1799,Z3919,Z555⟩,⟨Z960,Z2537,Z4012,Z960⟩,⟨Z1211,Z2859,Z4093,Z1211⟩⟩,⟨⟨Z330,Z1510,Z3491,Z330⟩,⟨(R u109 Z657 109),Z1958,(R Z3939 u126 126),(R u109 Z657 109)⟩,⟨(R u82 Z1009 82),(R (R Z2620 u55 55) u179 179),Z4031,(R u82 Z1009 82)⟩,⟨Z1285,Z2947,(R Z4113 u126 126),Z1285⟩⟩,⟨⟨Z353,(R u63 Z1573 63),Z3703,Z353⟩,⟨(R u112 (R u80 Z810 80) 112),(R u109 Z2103 109),(R (R Z3960 u78 78) u126 126),(R u112 (R u80 Z810 80) 112)⟩,⟨Z1072,Z2690,(R Z4049 u126 126),Z1072⟩,⟨Z1375,(R u63 Z3029 63),Z4153,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1393 u95 95) u123 123),(R u63 Z3037 63),Z4158⟩,⟨(R u1 Z424 1),(R (R Z1632 u16 16) u160 160),Z3774,(R u1 Z424 1)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2131 34),(R Z3966 u96 96),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1107 82),Z2700,Z4054,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1429,(R (R Z3198 u46 46) u190 190),(R u65 Z129 65)⟩,⟨Z541,Z1777,Z3906,Z541⟩,⟨(R u82 Z914 82),(R u110 (R u109 Z2307 109) 110),(R Z3987 u96 96),(R u82 Z914 82)⟩,⟨(R u119 Z1168 119),(R u127 (R u119 Z2834 119) 127),(R Z4075 u96 96),(R u119 Z1168 119)⟩⟩,⟨⟨(R Z270 u2 2),Z1490,(R u63 Z3266 63),(R Z270 u2 2)⟩,⟨Z560,(R u98 Z1829 98),(R Z3925 u96 96),Z560⟩,⟨Z967,(R u34 (R u18 Z2561 18) 34),Z4017,Z967⟩,⟨Z1235,(R (R Z2884 u55 55) u184 184),Z4099,Z1235⟩⟩,⟨⟨Z335,Z1516,Z3500,Z335⟩,⟨(R u109 Z664 109),(R u119 Z1996 119),(R Z3945 u78 78),(R u109 Z664 109)⟩,⟨Z1038,(R u119 Z2632 119),Z4036,Z1038⟩,⟨(R u82 Z1323 82),(R (R Z2964 u123 123) u125 125),Z4121,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1399,Z3112,Z4162⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1669 1) 34),Z3847,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2195 u171 171),Z3970,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1119 82),(R (R Z2722 u55 55) u181 181),Z4060,(R u82 Z1119 82)⟩⟩,⟨⟨Z173,(R Z1441 u96 96),(R u63 Z3232 63),Z173⟩,⟨Z545,Z1781,Z3912,Z545⟩,⟨Z935,(R u63 Z2399 63),Z3995,Z935⟩,⟨Z1182,(R u127 (R u119 Z2843 119) 127),Z4079,Z1182⟩⟩,⟨⟨Z300,(R (R Z1497 u95 95) u125 125),(R u63 Z3273 63),Z300⟩,⟨(R (R Z586 u16 16) u140 140),(R Z1877 u45 45),Z3929,(R (R Z586 u16 16) u140 140)⟩,⟨(R u18 Z983 18),(R u98 (R u82 Z2587 82) 98),Z4021,(R u18 Z983 18)⟩,⟨Z1264,Z2927,Z4103,Z1264⟩⟩,⟨⟨Z342,(R u63 Z1562 63),Z3632,Z342⟩,⟨Z724,Z2014,(R Z3950 u78 78),Z724⟩,⟨Z1057,(R Z2644 u123 123),Z4042,Z1057⟩,⟨Z1341,Z2995,Z4142,Z1341⟩⟩⟩,⟨⟨⟨Z88,Z1404,(R (R Z3121 u108 108) u123 123),(R Z4166 u126 126)⟩,⟨Z472,(R u98 (R u65 Z1695 65) 98),Z3895,Z472⟩,⟨(R u82 Z901 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3977,(R u82 Z901 82)⟩,⟨Z1130,Z2745,(R Z4064 u126 126),Z1130⟩⟩,⟨⟨(R u65 Z226 65),Z1456,(R u63 Z3237 63),(R u65 Z226 65)⟩,⟨Z550,Z1795,Z3916,Z550⟩,⟨Z948,Z2499,Z4006,Z948⟩,⟨Z1197,(R u127 (R u119 Z2850 119) 127),Z4090,Z1197⟩⟩,⟨⟨Z320,Z1502,Z3378,Z320⟩,⟨Z618,(R Z1901 u102 102),Z3936,Z618⟩,⟨(R u82 Z999 82),(R (R Z2615 u55 55) u179 179),Z4028,(R u82 Z999 82)⟩,⟨Z1277,(R Z2934 u185 185),Z4110,Z1277⟩⟩,⟨⟨Z346,(R u63 Z1569 63),Z3661,Z346⟩,⟨Z761,Z2064,(R Z3957 u78 78),Z761⟩,⟨Z1064,Z2671,Z4046,Z1064⟩,⟨(R Z1367 u155 155),(R u63 Z3023 63),Z4150,(R Z1367 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1418,(R u63 Z3128 63),(R u65 Z125 65)⟩,⟨Z519,(R u98 Z1737 98),Z3901,Z519⟩,⟨(R u82 Z907 82),Z2227,Z3982,(R u82 Z907 82)⟩,⟨(R (R Z1155 u55 55) u151 151),Z2756,(R Z4071 u96 96),(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1472 u157 157),(R u63 Z3243 63),(R u65 Z237 65)⟩,⟨Z556,(R u34 Z1802 34),Z3921,Z556⟩,⟨Z961,Z2538,Z4013,Z961⟩,⟨Z1212,Z2871,Z4094,Z1212⟩⟩,⟨⟨Z331,Z1512,Z3493,Z331⟩,⟨Z658,(R (R Z1979 u55 55) u167 167),(R Z3940 u78 78),Z658⟩,⟨(R u82 Z1011 82),(R u119 Z2621 119),Z4032,(R u82 Z1011 82)⟩,⟨Z1286,Z2948,Z4117,Z1286⟩⟩,⟨⟨(R Z402 u104 104),(R Z1628 u160 160),Z3704,(R Z402 u104 104)⟩,⟨(R u112 (R u80 Z812 80) 112),Z2106,Z3962,(R u112 (R u80 Z812 80) 112)⟩,⟨Z1076,Z2691,(R Z4050 u96 96),Z1076⟩,⟨Z1381,(R u63 Z3030 63),Z4154,Z1381⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
