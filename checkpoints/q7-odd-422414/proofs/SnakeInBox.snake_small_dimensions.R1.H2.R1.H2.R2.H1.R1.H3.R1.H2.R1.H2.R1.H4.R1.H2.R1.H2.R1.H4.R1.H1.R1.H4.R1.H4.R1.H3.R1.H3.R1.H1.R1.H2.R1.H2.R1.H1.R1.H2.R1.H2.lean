import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2082628 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16174686383) (lf 53332555702301) (lf 9663922192)) (node (lf 3154370575) (lf 16711688377) (lf 129207851638955) (lf 16107044894)) (node (lf 1269787) (lf 1859779) (lf 138554908754132) (lf 136352327729216)) (node (lf 12282290311) (lf 132505178579089) (lf 8658034753) (lf 12282290311))) (node (node (lf 4765048839) (lf 92487031319405306755432466) (lf 1859683) (lf 138548129792016)) (node (lf 7674566190327676371080) (lf 103916399648923) (lf 7584211051) (lf 100067235512366)) (node (lf 837755303000948874) (lf 5436416009) (lf 4722911483303528562776) (lf 16912449603)) (node (lf 1908873) (lf 6241820755) (lf 3195173) (lf 1908873))) (node (node (lf 1138699) (lf 31339772698647) (lf 4353927054535982596166) (lf 133051108442136)) (node (lf 14161240211) (lf 35738221977629) (lf 132506990739664) (lf 12214362166)) (node (lf 6936696433977169445004) (lf 1053954476615417994) (lf 8255332459) (lf 16912449632)) (node (lf 3288703019) (lf 531473140380483654) (lf 3277117) (lf 3288703019))) (node (node (lf 7453250302387237781643) (lf 35737953558581) (lf 136905372803303) (lf 131951865233436)) (node (lf 100615582834835) (lf 70373106745400) (lf 134156727894226) (lf 12483076154)) (node (lf 105563922071696) (lf 5436432399) (lf 139104597409980) (lf 136355548954736)) (node (lf 96768768688294) (lf 136903761928345) (lf 3162467) (lf 96768768688294)))) (node (node (node (lf 1204363) (lf 12953460881) (lf 14832803997) (lf 102264245534736)) (node (lf 79174434898054) (lf 33539064487963) (lf 129207784521898) (lf 11677319203)) (node (lf 32437539397651) (lf 1745091) (lf 8121147479) (lf 786499)) (node (lf 127005875364007) (lf 131955422757008) (lf 3162371) (lf 127005875364007))) (node (node (lf 10134610055) (lf 133603213598867) (lf 133606435250403) (lf 95667712540696)) (node (lf 7674638256168252833928) (lf 103366643826842) (lf 7449960551) (lf 13087653934)) (node (lf 51131384569883) (lf 15638012103) (lf 136905641238745) (lf 15435874390)) (node (lf 58827831877675) (lf 14564368595) (lf 3326245) (lf 58827831877675))) (node (node (lf 5033287691) (lf 531455546046693398) (lf 128108608643239) (lf 10469269532)) (node (lf 116558702747794) (lf 95509714816837451367415836) (lf 1085497268139327664) (lf 12214640694)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 2072701) (lf 16643981413)) (node (lf 26941189349415) (lf 1777753) (lf 3227973) (lf 26941189349415))) (node (node (lf 112159850864778) (lf 66524279136281) (lf 16712016103) (lf 286750)) (node (lf 1253401) (lf 106115490054320) (lf 2007157) (lf 133053390143546)) (node (lf 811043) (lf 7449665551) (lf 1056887) (lf 138555109113976)) (node (lf 1450033) (lf 1810635) (lf 3211625) (lf 1450033)))) (node (node (node (lf 1105927) (lf 1080969475564880016) (lf 139103053717661) (lf 9664380944)) (node (lf 216182128902242312) (lf 67624059232283) (lf 139104396091627) (lf 1597475)) (node (lf 10404224881745549475850) (lf 116561924391106) (lf 7986896951) (lf 15704342595)) (node (lf 1515687) (lf 63227757748243) (lf 3293443) (lf 1515687))) (node (node (lf 13355901063) (lf 133053390676114) (lf 827491) (lf 10201096216)) (node (lf 5570224147) (lf 35738222026805) (lf 7449927727) (lf 126455514972206)) (node (lf 103914654638235) (lf 14027399305) (lf 136905574121688) (lf 16643981398)) (node (lf 102816082649227) (lf 16443449557) (lf 3309863) (lf 102816082649227))) (node (node (lf 9597722763) (lf 101717107957911) (lf 1044962122311188646) (lf 105563585773596)) (node (lf 30238650343447) (lf 139101174472861) (lf 64329148424243) (lf 133053121708086)) (node (lf 2080587790) (lf 15906480331) (lf 4722929499901061333052) (lf 133056342933606)) (node (lf 495422350444281894) (lf 66526963769431) (lf 3162443) (lf 495422350444281894))) (node (node (lf 1140973575) (lf 11511308765289750364184) (lf 16175145161) (lf 12885426206)) (node (lf 119307817394325) (lf 1597507) (lf 112434528969722038816768052) (lf 13087801408)) (node (lf 30239724199943) (lf 60478106157070) (lf 974959) (lf 30239724199943)) (node (lf 35737416622097) (lf 1728715) (lf 3309941) (lf 35737416622097)))) (node (node (node (lf 1543626759) (lf 32439284424723) (lf 576514084792107088) (lf 128652524994576)) (node (lf 114908697059469) (lf 549472143847866394) (lf 138554573168874) (lf 16107044899)) (node (lf 10537361547) (lf 127007083520135) (lf 2039929) (lf 16241279043)) (node (lf 1450121) (lf 16309182611) (lf 3293449) (lf 1450121))) (node (node (lf 10268778631) (lf 7852236853) (lf 1892455) (lf 10201374744)) (node (lf 10403111059) (lf 33539064504349) (lf 62129856716849) (lf 136351119769646)) (node (lf 121508719763613) (lf 12175328511995280900106) (lf 1121530463204868280) (lf 15704342624)) (node (lf 102266259726474) (lf 16443416725) (lf 3326251) (lf 102266259726474))) (node (node (lf 11476787339) (lf 101167352135830) (lf 66528037642343) (lf 10469769244)) (node (lf 47830836371475) (lf 138551351550108) (lf 134706483716307) (lf 12482797626)) (node (lf 106113677893777) (lf 14027432077) (lf 139104664527037) (lf 133056611369066)) (node (lf 97318524510375) (lf 66526963769429) (lf 3277139) (lf 97318524510375))) (node (node (lf 25840603750411) (lf 12416639129) (lf 4501501008774590709802) (lf 786462)) (node (lf 7969822190145161576596) (lf 811075) (lf 136905641320661) (lf 126456722931776)) (node (lf 10847144912192639614982) (lf 7584096337) (lf 8658067553) (lf 10847144912192639614982)) (node (lf 62126769446957) (lf 1810525) (lf 3219847) (lf 62126769446957))))) (node (node (node (node (lf 1138823) (lf 106114751783057) (lf 68725987057693) (lf 9663963152)) (node (lf 96216999387275) (lf 136902151184537) (lf 129758144512202) (lf 16241279006)) (node (lf 17044376608787) (lf 11953940565911115726914) (lf 138555110105300) (lf 138551351017536)) (node (lf 15503646887) (lf 132505178546321) (lf 8657969249) (lf 15503646887))) (node (node (lf 9597689991) (lf 102816619585683) (lf 63229100089443) (lf 85772107743256)) (node (lf 7674638247921714299016) (lf 103916399583387) (lf 7584211047) (lf 102266258800686)) (node (lf 1286173) (lf 3837319128084159971336) (lf 4722911483303528562744) (lf 16913031292)) (node (lf 1044936280432230536) (lf 7852433491) (lf 3227941) (lf 1044936280432230536))) (node (node (lf 1812045835) (lf 65424767508503) (lf 4353927054535982596134) (lf 136349643374616)) (node (lf 14161436819) (lf 68723839311925) (lf 132506990739632) (lf 13087719478)) (node (lf 8117288054694580748428) (lf 1679437) (lf 8255332411) (lf 15704342629)) (node (lf 4094009387) (lf 531473140380483606) (lf 3350935) (lf 4094009387))) (node (node (lf 86321394720907) (lf 66524279136309) (lf 132506789404873) (lf 133051376877596)) (node (lf 100615582834823) (lf 70373106745392) (lf 134156727894194) (lf 126456320278586)) (node (lf 319523) (lf 7449747527) (lf 139104597278908) (lf 138554572243056)) (node (lf 96768768688270) (lf 136354006204616) (lf 3260771) (lf 96768768688270)))) (node (node (node (lf 1597579) (lf 16174817457) (lf 16980353229) (lf 105562780467216)) (node (lf 95667176464522) (lf 67624059232307) (lf 1941613) (lf 12214255651)) (node (lf 32437539397643) (lf 1679561) (lf 8121147447) (lf 1597536)) (node (lf 127005338427527) (lf 131955422724240) (lf 3187075) (lf 127005338427527))) (node (node (lf 11208351879) (lf 102266796662930) (lf 128658297348290) (lf 100065759117336)) (node (lf 1204243) (lf 103366643761306) (lf 909419) (lf 11677646894)) (node (lf 51131384569869) (lf 13490512009) (lf 136905641238713) (lf 15704342614)) (node (lf 58827831894059) (lf 14832804051) (lf 3162407) (lf 58827831894059))) (node (node (lf 2885902347) (lf 531455546046595094) (lf 128108608413863) (lf 95667980976156)) (node (lf 1237015) (lf 106115557187741) (lf 1990771) (lf 126456051843126)) (node (lf 17044242358287) (lf 7315529805) (lf 68727732084797) (lf 16912449637)) (node (lf 26941189316623) (lf 53332287348821) (lf 3260741) (lf 26941189316623))) (node (node (lf 112160656171146) (lf 35737953542169) (lf 15638257865) (lf 11677319198)) (node (lf 119307280507029) (lf 106115490054304) (lf 68727597867123) (lf 136351925076026)) (node (lf 827437) (lf 60478508843078) (lf 1056879) (lf 827437)) (node (lf 35737416622125) (lf 1810587) (lf 3342697) (lf 35737416622125)))) (node (node (node (lf 1006706695) (lf 1466419) (lf 139103053652125) (lf 9664462864)) (node (lf 360297316978098184) (lf 67623924949035) (lf 132507057873101) (lf 704547)) (node (lf 102814874558611) (lf 1630279) (lf 7986798679) (lf 15705071722)) (node (lf 1368201) (lf 12470512450370236071954) (lf 3326211) (lf 1368201))) (node (node (lf 13356032135) (lf 3825639475) (lf 860261) (lf 13087473688)) (node (lf 3422773267) (lf 35738222026797) (lf 909359) (lf 128654538260526)) (node (lf 121506840682651) (lf 15638143177) (lf 136905574121656) (lf 16912449622)) (node (lf 129205167055019) (lf 14564368533) (lf 3326247) (lf 129205167055019))) (node (node (lf 11476770955) (lf 101717107859607) (lf 127558852591782) (lf 10469531676)) (node (lf 47830836387863) (lf 105565801365660) (lf 4501537042520553046066) (lf 136351656640566)) (node (lf 2080555022) (lf 13758980237) (lf 4722929499901061201980) (lf 136354877866086)) (node (lf 495422350444281870) (lf 53332287348761) (lf 3244363) (lf 495422350444281870))) (node (node (lf 25840603766799) (lf 12953526455) (lf 16712016073) (lf 548894)) (node (lf 119309428072601) (lf 581699) (lf 112434676543674628493180980) (lf 12885606464)) (node (lf 56628540203047) (lf 1712209) (lf 70376932425838) (lf 56628540203047)) (node (lf 62126769446959) (lf 1728667) (lf 3342709) (lf 62126769446959)))) (node (node (node (lf 2617368583) (lf 63225878470707) (lf 70375254491224) (lf 131951059927056)) (node (lf 114909770817679) (lf 549472143847800858) (lf 131957302051020) (lf 16241279011)) (node (lf 12550643867) (lf 109964519030918) (lf 66528440393785) (lf 16241942642)) (node (lf 1908913) (lf 1089987672217763986) (lf 3244315) (lf 1908913))) (node (node (lf 10268844169) (lf 1499191) (lf 57731273252903) (lf 126454038577176)) (node (lf 12013723795) (lf 68723570860085) (lf 70926084186161) (lf 138550143057966)) (node (lf 103914386137229) (lf 15772262603) (lf 8389615731) (lf 16107044960)) (node (lf 128655344124075) (lf 48934106587159) (lf 3277107) (lf 128655344124075))) (node (node (lf 13624270987) (lf 101167352037526) (lf 66527500755017) (lf 10469810204)) (node (lf 30238650327047) (lf 1581121) (lf 134706483716275) (lf 13087752250)) (node (lf 106113677861009) (lf 15906611405) (lf 139104664395965) (lf 136355146301546)) (node (lf 97318524510351) (lf 66526963769417) (lf 3342675) (lf 97318524510351))) (node (node (lf 2080497675) (lf 16711622839) (lf 130307900334283) (lf 827422)) (node (lf 7969822186296669536392) (lf 1630403) (lf 139104664576213) (lf 128655746220096)) (node (lf 12282355879) (lf 6510223377) (lf 8658067521) (lf 12282355879)) (node (lf 62126769446929) (lf 68725987057749) (lf 3342715) (lf 62126769446929))))) (node (node (node (node (lf 1204359) (lf 132504104607919) (lf 12839492372788570325020) (lf 95667175669776)) (node (lf 96216999387271) (lf 16711622809) (lf 129758144512170) (lf 16643981342)) (node (lf 17044376608779) (lf 1646787) (lf 8121147507) (lf 704579)) (node (lf 15503515783) (lf 131955422757064) (lf 8657969217) (lf 15503515783))) (node (node (lf 11208302727) (lf 133603213631667) (lf 106993846205060452603936802) (lf 10200793112)) (node (lf 7674638256168252850316) (lf 102816351084699) (lf 925807) (lf 105564793733166)) (node (lf 33537051025421) (lf 14027399367) (lf 4722911483303528431672) (lf 786518)) (node (lf 1400875) (lf 6241853525) (lf 3260709) (lf 1400875))) (node (node (lf 1812062219) (lf 65424633258023) (lf 4353927054535982366758) (lf 138548666662936)) (node (lf 86321931657363) (lf 35738221912093) (lf 132506990543024) (lf 12214517814)) (node (lf 8117414157133615939732) (lf 6241755211) (lf 8255266875) (lf 16107044965)) (node (lf 4094042157) (lf 531473140380385302) (lf 3178821) (lf 4094042157))) (node (node (lf 112710479093899) (lf 35737953558553) (lf 16175145191) (lf 136349911810076)) (node (lf 83573018345606) (lf 70373106712624) (lf 134156727763122) (lf 128655343566906)) (node (lf 352291) (lf 5436399631) (lf 139104060407996) (lf 136355683172466)) (node (lf 96768768655502) (lf 119311240331416) (lf 3309923) (lf 96768768655502)))) (node (node (node (lf 1597587) (lf 16174686353) (lf 14832738461) (lf 9664225296)) (node (lf 95667176464518) (lf 33539064422427) (lf 68727060930667) (lf 12482723875)) (node (lf 32437673615379) (lf 1745097) (lf 7986896999) (lf 1597541)) (node (lf 127005875298439) (lf 1728595) (lf 3195139) (lf 127005875298439))) (node (node (lf 13355835527) (lf 133053390700723) (lf 133056343859394) (lf 102264782405656)) (node (lf 1812127763) (lf 102816283967642) (lf 7449960495) (lf 11677728814)) (node (lf 414364153013288980) (lf 14564335817) (lf 136905641107641) (lf 16107044950)) (node (lf 90068884478223274941366282) (lf 16443416787) (lf 3211559) (lf 90068884478223274941366282))) (node (node (lf 5033385995) (lf 531454995955236886) (lf 127558852821190) (lf 100066027552796)) (node (lf 17044108140563) (lf 139101174472891) (lf 67627817787475) (lf 128655075131446)) (node (lf 17044175241230) (lf 6241755149) (lf 68727731888189) (lf 128658296356966)) (node (lf 61026184060943) (lf 66526426882133) (lf 3293509) (lf 61026184060943))) (node (node (lf 1171471) (lf 66524816023605) (lf 136905372803273) (lf 12214255646)) (node (lf 88520954929289) (lf 106115489988768) (lf 68727597867093) (lf 138550948364346)) (node (lf 1315106070263595042) (lf 60478508843022) (lf 1007735) (lf 1315106070263595042)) (node (lf 26941189365777) (lf 14832787659) (lf 3342701) (lf 26941189365777)))) (node (node (node (lf 1543577607) (lf 32439284441139) (lf 1135028616360984732) (lf 9664503824)) (node (lf 360314359609671692) (lf 67623924883483) (lf 139104127639757) (lf 786467)) (node (lf 10537361555) (lf 5839069255) (lf 7986798647) (lf 16107044931)) (node (lf 1908903) (lf 16309199059) (lf 3350935) (lf 1908903))) (node (node (lf 1188989885655097350) (lf 4094107701) (lf 893029) (lf 10201251864)) (node (lf 5570256915) (lf 35738222026781) (lf 1974385) (lf 131953073193006)) (node (lf 103914386186389) (lf 14564270217) (lf 136905573990584) (lf 827488)) (node (lf 129204361715851) (lf 16443482325) (lf 3244331) (lf 129204361715851))) (node (node (lf 13624254603) (lf 100617327796375) (lf 127008761233574) (lf 13087506460)) (node (lf 47832447000599) (lf 138551351550138) (lf 4501537042520552914994) (lf 138550679928886)) (node (lf 88521223381137) (lf 14832771277) (lf 4722929499900524331068) (lf 138553901154406)) (node (lf 495422350444249102) (lf 66526426882121) (lf 3342667) (lf 495422350444249102))) (node (node (lf 2080514063) (lf 106115288719513) (lf 1925227) (lf 1597470)) (node (lf 6789122479188201341064) (lf 614467) (lf 112434676557187076642734132) (lf 12885688384)) (node (lf 10846928735012479320070) (lf 6510223437) (lf 8658067577) (lf 10846928735012479320070)) (node (lf 62125695688721) (lf 1663131) (lf 3252619) (lf 62125695688721)))) (node (node (node (lf 4764852231) (lf 63225610002451) (lf 70375254491216) (lf 133050571571216)) (node (lf 114909770817677) (lf 549471593488007194) (lf 138554371817676) (lf 16643981347)) (node (lf 12550627475) (lf 1646665) (lf 66528440164409) (lf 16643981379)) (node (lf 1515657) (lf 1744981) (lf 3326235) (lf 1515657))) (node (node (lf 13490069641) (lf 31339772796967) (lf 61029808365607) (lf 128653061865496)) (node (lf 14161207443) (lf 68723570860077) (lf 132507057856721) (lf 102266795671606)) (node (lf 121508719730837) (lf 13758980235) (lf 8389615723) (lf 16241279072)) (node (lf 128654538793098) (lf 48934106488855) (lf 3309875) (lf 128654538793098))) (node (node (lf 11476885643) (lf 100617260679318) (lf 13282160193960349040712) (lf 126454307012636)) (node (lf 47830836371463) (lf 35738222010417) (lf 134706483585203) (lf 12482953274)) (node (lf 88521156264080) (lf 15906480269) (lf 139104127525053) (lf 138554169589866)) (node (lf 96218744414351) (lf 66526963769369) (lf 3244381) (lf 96218744414351))) (node (node (lf 25840603750407) (lf 136901614297241) (lf 130307900334251) (lf 15435874334)) (node (lf 7969822190145161576584) (lf 1663171) (lf 139104933028053) (lf 131954281152576)) (node (lf 11745419399) (lf 7583965201) (lf 8658034801) (lf 11745419399)) (node (lf 12953460911) (lf 53332555767837) (lf 83572547584016) (lf 12953460911))))) (node (node (node (node (lf 1597575) (lf 132503030849681) (lf 16980353237) (lf 100065222246416)) (node (lf 783705509597364358) (lf 1531963) (lf 129758144315562) (lf 16912449566)) (node (lf 32437673631771) (lf 1679555) (lf 8121147495) (lf 1597526)) (node (lf 100617059360903) (lf 114912656949392) (lf 8657838145) (lf 100617059360903))) (node (node (lf 13355786375) (lf 133602945163411) (lf 106994141370980030466244642) (lf 10200834072)) (node (lf 7674638256168252850312) (lf 103366643826858) (lf 7584210991) (lf 11677491246)) (node (lf 51129237069837) (lf 14564270279) (lf 4722911483302723125304) (lf 827478)) (node (lf 32438747504683) (lf 7852433429) (lf 3309861) (lf 32438747504683))) (node (node (lf 2885804043) (lf 531455546046693414) (lf 4353927053985891008550) (lf 10469228572)) (node (lf 117108525703317) (lf 68723839311901) (lf 132506722107568) (lf 12214599734)) (node (lf 8117414157133615939724) (lf 7315497035) (lf 13946297033705831350330) (lf 16241279077)) (node (lf 1433647) (lf 531472590289027094) (lf 3195205) (lf 1433647))) (node (node (lf 112710479126669) (lf 66524816023607) (lf 136904835915977) (lf 138548935098396)) (node (lf 100065692762246) (lf 106115557171361) (lf 133605831098546) (lf 131953878499386)) (node (lf 417827) (lf 7449747471) (lf 1056891) (lf 138554706460786)) (node (lf 96218677297294) (lf 1810643) (lf 3342691) (lf 96218677297294)))) (node (node (node (lf 106662426919046) (lf 132504104607889) (lf 16980353181) (lf 13087408144)) (node (lf 95667109314694) (lf 67624059232299) (lf 110016824881924623227781164) (lf 12885426211)) (node (lf 32437673615371) (lf 1745101) (lf 7986896983) (lf 15436636262)) (node (lf 1450151) (lf 63227757764691) (lf 3227907) (lf 1450151))) (node (node (lf 11208417415) (lf 133053122240658) (lf 133056612294850) (lf 105563317338136)) (node (lf 3422740499) (lf 1548349) (lf 909415) (lf 11677769774)) (node (lf 88521223397525) (lf 15638077641) (lf 136904835801273) (lf 16241279062)) (node (lf 90068884532266470469812234) (lf 14832836821) (lf 3260711) (lf 90068884532266470469812234))) (node (node (lf 5033517067) (lf 101717107957927) (lf 127558852821158) (lf 102265050841116)) (node (lf 17044108140551) (lf 139100906021021) (lf 67627817787443) (lf 131953610063926)) (node (lf 2080587798) (lf 14027432139) (lf 4722929499901061333084) (lf 131956831289446)) (node (lf 216198623455920142) (lf 53332287348809) (lf 3342661) (lf 216198623455920142))) (node (node (lf 1140973579) (lf 66524816023577) (lf 16712081641) (lf 12482723870)) (node (lf 119307817394327) (lf 106115221553312) (lf 68727597867061) (lf 12885450816)) (node (lf 1368103) (lf 60478508810254) (lf 1007727) (lf 1368103)) (node (lf 62125695688749) (lf 14832787611) (lf 3285391) (lf 62125695688749)))) (node (node (node (lf 2617319431) (lf 63225878454323) (lf 53332555800657) (lf 126453501706256)) (node (lf 79724190736521) (lf 549472143847866410) (lf 139104396091597) (lf 15704342563)) (node (lf 102814874558603) (lf 6912925767) (lf 7986667575) (lf 16107724912)) (node (lf 1515697) (lf 14295916691) (lf 3211529) (lf 1515697))) (node (node (lf 84122371432583) (lf 7852204085) (lf 958565) (lf 10201333784)) (node (lf 12013707411) (lf 68723839311931) (lf 62129856913457) (lf 133052584837166)) (node (lf 103914386186381) (lf 1663051) (lf 136904768684216) (lf 15435874400)) (node (lf 129205167022219) (lf 14832803989) (lf 3309867) (lf 129205167022219))) (node (node (lf 10403045515) (lf 101167352135846) (lf 1908841) (lf 10469687324)) (node (lf 30238650327059) (lf 138551150198940) (lf 4501537041969656250418) (lf 105565599039546)) (node (lf 106113677893785) (lf 15906513101) (lf 139104664527069) (lf 131957099724906)) (node (lf 495421800352890894) (lf 66526426882073) (lf 3162451) (lf 495421800352890894))) (node (node (lf 3154255887) (lf 136902151184567) (lf 4501501009324950700074) (lf 704542)) (node (lf 7969714099905612644488) (lf 680003) (lf 139104933028083) (lf 12885729344)) (node (lf 10847144907794593103878) (lf 6510223433) (lf 8658067569) (lf 10847144907794593103878)) (node (lf 35737416605713) (lf 120960373571738) (lf 3187075) (lf 35737416605713)))) (node (node (node (lf 2617434119) (lf 63225878437907) (lf 70375254458448) (lf 136349106503696)) (node (lf 6493974569610265067656) (lf 103916399648939) (lf 138554573168844) (lf 16912449571)) (node (lf 12550627467) (lf 5973352521) (lf 70926621122617) (lf 16644595832)) (node (lf 1908921) (lf 5973385299) (lf 3178789) (lf 1908921))) (node (node (lf 13490135177) (lf 31339772796951) (lf 61029808136231) (lf 131951596797976)) (node (lf 12013756563) (lf 68723570860061) (lf 132507057660081) (lf 105565330604086)) (node (lf 121508719730829) (lf 15772246155) (lf 8389615675) (lf 16643981408)) (node (lf 128655344099466) (lf 65426915254295) (lf 3211577) (lf 128655344099466))) (node (node (lf 13624500363) (lf 1515577) (lf 13282196226605860028488) (lf 128653330300956)) (node (lf 47832447049751) (lf 576496490458316848) (lf 133605898215603) (lf 12483035194)) (node (lf 105563922071704) (lf 8707854109071898132620) (lf 139104597410012) (lf 133057014022256)) (node (lf 792729753094504590) (lf 136903762026649) (lf 3318163) (lf 792729753094504590))) (node (node (lf 2080497671) (lf 12953526425) (lf 130307900137643) (lf 15704342558)) (node (lf 7969822190145161560200) (lf 1728707) (lf 136355885498580) (lf 133053792796736)) (node (lf 15503581351) (lf 62128917192721) (lf 8658034785) (lf 15503581351)) (node (lf 11879702673) (lf 68725987057741) (lf 85771570872336) (lf 11879702673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dae30981f50d59 0x1db60fa81fb0d49 0x1db430281f30c15 0xde4252836a8edb) (w 0x1dc619683108edf 0x1ac23b9c5070881 0x1ad23bac74f094e 0x1dd63ba84a30962)) (q (w 0x111a3bbc1f105c9 0x116439f477982e6 0x164043477b8e6e 0x1dfe08082a88efb) (w 0x9623c0c4290899 0x91a3c1c25d0322 0xc04241478584ce 0xd3c3b8478785fa))) (q (q (w 0x1e2e18983c08f13 0x7423c6c1b303cd 0x61c12d478f82e6 0xdcc20f479181c6) (w 0x1e5626c84828f27 0xaaa3cbc1a503a1 0x7cc17247998202 0x1e761e885248f37)) (q (w 0x1e7e33581b30cdd 0x14823d0c25f0a49 0x142439447a388ae 0x12a43a747a58a0e) (w 0x144c39847a78942 0x1aaa3d2c7a50ea6 0x1b4a3d4c6b90a12 0x1b123d5c5090a2e)))) (q (q (q (w 0x1eb63d587310a16 0x1ebe283850b0d95 0x1ebc36985150ea5 0x1ec60d581d28f5f) (w 0x1bac3d9c3d1083d 0x3a3dac6dd0dbe 0x16c24347b78452 0xabc3bf47b983c6)) (q (w 0x1eee06881528eff 0x113a3dec4910981 0x13dc27247bf8312 0x1f0e24884828f83) (w 0x1f1638182cb0dd9 0x1f1416882cf0dad 0x1f1e23685308f8b 0xbba3e4c707001d))) (q (q (w 0x46400747cb8416 0xb3c3a047cd822a 0x161c36f47cf8dbe 0x15ec3a047d18dae) (w 0x1f56391800e8fa7 0x3a3ebc6f1001d 0x1b6c00747d98e16 0xc0c2ca85ce8fb7)) (q (w 0x6240f047dd8b52 0x1ccc28487688fbf 0x1f8e05c80e68fc3 0x1f9637985170d7d) (w 0x1f9e33685170ced 0x1cc23f4c6c3001d 0x1fae37986c504ce 0x9723f6c5170da9))))) (q (q (q (q (w 0x102c18847ef8312 0x1b141e886d28fe3 0x99c39f47f38d8e 0x1cfa3fac6c70dea) (w 0x1aaa3fbc7250a12 0x14ec2a947f983fa 0x1ff60fe86ba8ff7 0x1baa3ffc5c50605)) (q (w 0x1a12400c6dd0a12 0x1a12401c6770a12 0x1a02402c66d0a16 0x16542d44807894a) (w 0x15c0f3459582da 0x202627b85348b53 0x14da405c11f0555 0xb34154480d832a))) (q (q (w 0xaa402e82a6901f 0x1ab40d887d89023 0x20560d981e09027 0x1bfa40bc1b3090d) (w 0xba240cc6f30a1e 0x13dc271481b840a 0x207e2148484903b 0x20863aa84610ec5)) (q (w 0x208e35d82050ec5 0x1ca2412c4f70a61 0x1cfa413c72d08c2 0x1a12414c5790aea) (w 0x1cfa415c6790afe 0x1312416c57d0b06 0x15fc380482f892e 0x160439f48318dea)))) (q (q (q (w 0x114a418c8310b0e 0x1b4a419c17f08ca 0x1ad241ac6c70afe 0x32241bc6b108c2) (w 0x1a0209ec3b7027a 0x128433f483982a6 0x624229483b8d02 0x20fe0c481e6907b)) (q (w 0x19fa420c4af0cf9 0x89433748438956 0x1a1c29d853f0d06 0xadc15a8666908b) (w 0x212629d8572908f 0x212e32582c70d75 0x1152426c4b30d49 0x201a427c2fb0602))) (q (q (w 0xaaa428c84108c2 0x3a2d4c1b10b52 0xf1437948538d52 0x215e257872890ab) (w 0x216634184230cfd 0x1d4a42dc4230e71 0x78a42ec7370afe 0x654263485f8362)) (q (w 0x12a4251875690c3 0x21960fe81e490c7 0x1434397486782f6 0x41c32e48698a26) (w 0x1d82435c6e30cfa 0x20b6416873b0afe 0x21b6070822304b1 0x21be1968333098d)))))) (q (q (q (q (q (w 0x21c635583d10d71 0x1492439c357093d 0xb1c170487589d6 0x21e61eb852490ef) (w 0x57243dc21b0531 0x16404f487d8236 0x123423b487f80a6 0x130c1ab849c9103)) (q (w 0x22160cf8883898e 0x134a443c3dd0a49 0xaa436e48898436 0x22360d581d69117) (w 0x1622447c1bd0559 0x42cf88918bee 0x115c291489382da 0x225e2758684912b))) (q (q (w 0x1a1a223c16f088d 0xb1c1714897912e 0x162c2c480009133 0x162e109824c8b13) (w 0x1542443c269110d 0x86c14b489b89d2 0x227e134824a913b 0xb8a450c7eb05c1)) (q (w 0x84c12448a383d2 0x229e15782e0914b 0xb92454c16f0495 0x99c32148ab83d2) (w 0x108c23c48ad84ca 0x1bac0d586b8915f 0x1a8413386a49163 0x22d613485249167)))) (q (q (q (w 0x154245bc17303ad 0x16c24448b98916 0x5cc0ea48bb80b2 0x22fe13382e4917b) (w 0xb82460c4910909 0x86c12348c3856a 0x231e248855e918b 0x1c7a464c2670ce1)) (q (w 0x1fc2465c6f104ce 0xec427f47f1880e 0x233e0688248919b 0x158a468c21b0491) (w 0xeb41cd48d389d2 0x235e13982e891ab 0x79225fc4bf0935 0xabc17148d983fe))) (q (q (w 0x17142fb85d691b7 0x17462fb85d08baf 0x158a46ec8a70551 0x13f42b148df859a) (w 0x1ad40f8861a91c3 0x23961eb852691c7 0x239e0e381f311c5 0x148a471c76d11c5)) (q (w 0x6ac0e848e989d2 0x23b6134870091d7 0x1312477c4590a45 0xc42478c4c10336) (w 0x140429848f3864e 0x115c0b9844291eb 0x14c40cf853491ef 0x23ee0cd853691f3))))) (q (q (q (q (w 0x149247ec633001d 0x22442e248ff89d2 0x224a2e2c3030002 0x140a10ac2150432) (w 0x65c17542198ab6 0x89412e489185da 0x18440fa81d49203 0x241611282ac9207)) (q (w 0x13223eec7dd02d9 0x13a42a9490783d2 0x242e15785649213 0x157a486c3b10abd) (w 0x5cc394490f89ee 0x244e2ad82d89223 0x1c0a01ec03d0621 0xc6a48ac5790b0e))) (q (q (w 0xdfc20f4917864e 0x246e1da84e09233 0xb8248ec2b505c5 0xf4c20d491f8ace) (w 0x22cc12449218ace 0x181a491c6a10d72 0x53a492c6a100e6 0x142c44349278202)) (q (w 0x2fc1508120910f 0x24a6069814e8243 0x15ca495c22509cd 0x15e42b9492d8a0a) (w 0xcbc1928452925f 0x24ce08389289263 0x13fa49ac57b10ed 0x1604170493789ba)))) (q (q (q (w 0x24ee2c285729273 0xdb249ec20b0985 0x131a49fc4a506f2 0x55c175494188c2) (w 0x251603a81509287 0x149a4a3c107029d 0x15ca4a4c45907ba 0x141c2b9494b8966)) (q (w 0x253e24a8482929b 0x12224a8c22509c5 0x25562148953867e 0x255427381b70455) (w 0xf124aac0090852 0x1d40a9495781aa 0x256e24886ba92b3 0x257635085150789))) (q (q (w 0x25741ef80d50c51 0x23e41e486ab062e 0x257635886a109f2 0x15d44adc95b0d69) (w 0x37c1e2495f8afa 0x19ac18b887112c3 0x14544ae86ab0d5a 0x255635089550d62)) (q (w 0x256e2c1857912b5 0x53a4aec9290c51 0x6dc482496381be 0x259e232844e92cb) (w 0x13ec24f89698306 0x25ae187842909c2 0xbba4b6c377083d 0x115c220496f8412))))))) (q (q (q (q (q (q (w 0x23e41d783f692e3 0x107a4bac4f912e7 0xfe420d497786f6 0x21c44bdc3f712f3) (w 0x25d64ba897d8d5a 0xf7c31489290cd5 0x25fe08084f911f2 0x170c2ed83930781)) (q (w 0x37406c80010b26 0x53c28986890d4e 0xc5c08080410cd6 0x132c35688710d56) (w 0x25fc4b586b1073a 0x25564aa86ab12ea 0x25544adc95b0d59 0x25ae157855092ab))) (q (q (w 0xf124aac33f12a9 0x2fc4b94975862e 0x255400784f909ca 0x100c20d49738d52) (w 0x21c43e6864b12ff 0x13ec35d86ad0d52 0x3c4be80bf09ca 0x256c4b986a912aa)) (q (w 0x25f6257857292e7 0x1a8428589818d62 0x257c29f800f044e 0x1edc35184f90d72) (w 0x138427d86bb09ce 0x25544b986a908f6 0x257e0ca845492ab 0x255418d8983889a)))) (q (q (q (w 0x2556354897308f6 0x19ac4b9c1011251 0xebc31486ab07ee 0x261627c88f907be) (w 0x6044c3c27904b5 0x262e314898981c6 0xc0a4c6c2cb1285 0x263e1ba85cf8b9e)) (q (w 0x1aec4c8c53f0ae5 0x262a4c9c50709f6 0x19ac4bd81011252 0x250a4bdc6ab0d42) (w 0x2584335498b85a2 0x1ae4283887112f6 0x261435686ab062e 0x1a8a4bdc6b112aa))) (q (q (w 0x13e435c892b1326 0x2584350498589c2 0x21c425789851327 0x1aac356866b062e) (w 0x138427c86b90a0e 0x25ee358897b08f6 0x61624f818512cd 0x6124c2c033089d)) (q (w 0x10a44cac4e109f6 0x256c4bd4997861e 0xb824aac955132e 0x54a4adc6a3056e) (w 0xdcc20e497b80da 0x266625e8530932f 0x12bc4cdc4590881 0x267e0db87b6933b))))) (q (q (q (q (w 0x268611580090371 0xbba4d1c5130ae5 0x1d41b749a584fe 0xdcc20c49a78c0a) (w 0x26ae18b899c9353 0x22d24d6c9910d45 0xa940dc48b587ae 0x26c610582e8935f)) (q (w 0x14da4d9c5830d59 0xf2420c49b58792 0x26e606983c4936f 0x111c12b49bb8c52) (w 0x26ba4dec51304f6 0x26be273848900ba 0x258435082251359 0x15dc26d88f90792))) (q (q (w 0x144c33587750d6a 0x14da4dfc6b10d56 0x18a414289c192e2 0x25844e1c3c907a6) (w 0x1ae44df89bd0d42 0xc5c4d78421133a 0x1aac356866b0a26 0x1ad41ad835107ee)) (q (w 0x1dd435884950d76 0x1aa44aa83110926 0x26be1bc8418933b 0xcc0c1899f1341) (w 0x140c234844d089e 0x10a427084e70912 0xc441a88495133a 0xa5a4aac6a912aa)))) (q (q (q (w 0xc5c1e0499d856e 0x14dc2138970933f 0x17342ef82850bca 0xf4c1e586290606) (w 0xe5418845e5879e 0x1ac428986aa9343 0xf242f28870937f 0x1a9c1a183170782)) (q (w 0x11d426586af0d12 0x1dd43588955071a 0x1aa44d086ab137e 0xcdc1b545e592aa) (w 0x27160cb825a937f 0x26822f2c5e50d59 0x255435485e50926 0x1154018825c8bcb))) (q (q (w 0x113c0c88536938f 0x272e21489c988d2 0x9dc112895b0d49 0x60c227495b84be) (w 0x1a844e7c469139b 0x179421486ab0a2e 0x17262e4830293a3 0xf0418984690899)) (q (w 0x25542f28429071a 0x274c1e489ca93a7 0x27462f289d10d56 0x113422780330635) (w 0x1ea443883c093a7 0xc4c4aa838d0d56 0x179421489d11306 0x118429845e58d5a)))))) (q (q (q (q (q (w 0x2746068814e92ab 0xf924eac7f1121d 0xf124ebc53304fa 0x1ac428987751386) (w 0x270e358831701be 0x1a844d682251379 0x19ac21083171386 0xc4419d86ad0906)) (q (w 0x1aac28987750d52 0x1ac42f286b51366 0xf244d786ac935b 0x13dc48788f907f2) (w 0x17944d989ad0d76 0x173418149ad8d6a 0x26ce28184e08b9b 0x14823b9c3170ee5))) (q (q (w 0x26f622c85070afa 0xcec24184210ee5 0x26b435c84590d56 0x1ac42f286b50eea) (w 0x13123b9c6a90622 0x117c22049ad8702 0x270e4b884c088bf 0x270c1b98381134d)) (q (w 0x19ac2898317095e 0xcec24184210d56 0x270e1e4841a934f 0x1dca2ebc5d70605) (w 0x17943548311134e 0x25c429847738d62 0x269e18b876e92e3 0x144c1e483df1375)))) (q (q (q (w 0x144c257831712e2 0x138421086ab0cd6 0x1dce3b986b109f2 0x26aa4ddc4070abd) (w 0x15fc35649ab8a0e 0x108419b848293b3 0x26ae18b89ab0ede 0x26ac35a879311e1)) (q (w 0x1aac35688710d62 0x1dcc2f286b913b2 0x26ae1fc841c8ee7 0x6e24ecc2cb0551) (w 0xcec18849db853e 0x274c43887a293bb 0x13e435c86a90f52 0x10a427084e90d5a))) (q (q (w 0x120c35489dd0ee6 0x1e8e3b985e50852 0x15e435c84f70d75 0x13843d186ad0afe) (w 0x15ca3b9c7730852 0x144c4cf47a38aee 0x278608082ac93bf 0xb924f1c26f1271)) (q (w 0xbc12b49e584ca 0xc0421649e784b2 0x27a605b80c8885b 0xe6a18dc2fb0635) (w 0xbf41a0439b85fe 0x1e2617e87888683 0x2352471c2db11c5 0xbec48b48d585fe))))) (q (q (q (q (w 0x8661da8218922f 0x11720d6c1650359 0x10dc27944338866 0x13ce2c3841e88bb) (w 0x6ba19cc2f50671 0x10dc27a41af82ca 0x13c621b84f089eb 0x5d2110c1670441)) (q (w 0x10d4247417582c6 0xe4e17b8392886b 0x5da0bcc16302f1 0x5a4212417782c6) (w 0x109e0b48426884b 0x2462247c57f110d 0x161c20d48878b06 0x27ae2c184189233))) (q (q (w 0x21224b0c51712c1 0x15fc4a449ed8af6 0x27be1e989569293 0x24f8c5170ae5) (w 0x164c00045918b22 0x16362c680008b27 0x5b2000c58f0001 0x16840b6458f8b3e)) (q (w 0x16862d1816c8b3f 0x5b22d1c5a502d9 0x171c181416d8b4e 0xc0e2e583028b4b) (w 0x17822a3c5fb0a8d 0x17dc2d545a78bee 0x16362fc858c8b57 0x16922cfc5f90b3d)))) (q (q (q (w 0x17d400045a58bf2 0x16862fa85a08003 0x178a2e3c5f50b91 0x17bc2d745c98bde) (w 0x168e2f785a28b5f 0x1662181c5ef0605 0x177c2c845998bbe 0x172e2ef85cc8b23)) (q (w 0x16ca2cec5c30b39 0x170c2dc45b38b86 0x164e2e185928b73 0x109a212c2f90849) (w 0x10c4212442785f2 0x109e2188426884b 0x24da2e1c3010855 0xc0400745cd875a))) (q (q (w 0x1786348800e8bbf 0x3a2f1c2f1001d 0xd5c25f45ef8e1a 0x17d633a800e897f) (w 0x3a2fbc70f001d 0x1c5c00745f98e36 0x195632a800e8bf7 0x3a386c71f001d)) (q (w 0x183c00749378e26 0x1e16285878493e7 0x27ba4a4c5071291 0x1aa44d049ef8a2e) (w 0xcec24149f58ee6 0x27e6254857293ef 0xb8a4fdc05d0379 0x16442de49fd856e)))))))) (q (q (q (q (q (q (q (w 0x27fe06f83c28b7b 0x15ca500c0d50785 0xeac48d4a038a7a 0x138c1d684e69237) (w 0x281e06f8248940b 0x15ca504c4ab0ae5 0x14242b94a0b8f52 0x127624e84c0941b)) (q (w 0x164a507c26f05c1 0x28460a980dd01b2 0x96a509c4f912a9 0xe343c54a15831a) (w 0x285e45584c48f17 0x15ca50cc5930bb5 0x112412b4a1b8a16 0x118445184c68893))) (q (q (w 0x95c0c68852943b 0xdb250fc225023e 0xb342b24a21866e 0x289606f81529447) (w 0x15142b94a2780ea 0x28ae15789389453 0x53a516c0c70289 0xb3c2b14a2f8196)) (q (w 0x28ce25285729463 0x21d251ac02b001d 0x267c35848758a0a 0x28e61c683c0946f) (w 0x15ca51dc38d0785 0x14ec4964a3d8a82 0x290612f82e4947f 0x1542521c5430ae5)))) (q (q (q (w 0x28cc35a4a45891a 0x292627e88f8948f 0x15ca525c0d302a5 0x293e3558a4d8a1e) (w 0x13f4528c49b0abd 0x295627e855e94a7 0x274a52bc10112c5 0x13fc2af4a5988c2)) (q (w 0x1044209831094b7 0x261e0c189868823 0x296c486c3af1219 0x153e275854e94bb) (w 0x130252fc4630899 0x130a530c329064a 0x131a531c4c5065e 0x10a44d94a65841e))) (q (q (w 0x29a6214848294cf 0x107c1718373120d 0x4c1208174920f 0xc8c1b784450a4e) (w 0x16bc181837708b6 0x4e25786a70d5e 0x4c2ec892d0725 0xd241a2836a8027)) (q (w 0x130c10683868647 0x296c186830f0982 0x157c274852108ae 0x642c9445b8d72) (w 0x661b7836b0092 0xe8405883230025 0x12bc18b83c1078a 0x21c43d486ab0d72))))) (q (q (q (q (w 0xf1405883928027 0x642ed45af8782 0xf041e280b10726 0x179423187808163) (w 0x29b61a8834094d7 0xc442328a610f01 0x157c53484fb0676 0x26ca537c6a90922)) (q (w 0x29ac18683131472 0x21c43d486ab0bca 0x12ac3598a6f0852 0x175e2eb85ae94e3) (w 0xc0a539c36306ee 0xe342ec8773063a 0x1a9c35783c10b5e 0xc6442943038d6e))) (q (q (w 0x26cc3c08399063b 0xcec4fa830d08c6 0x29c440f8a6900be 0x1acc1fc842914de) (w 0x124422d45d98956 0x1ea41fc845b8d76 0x10cc2904a7190e2 0x1abc219c5a50bd2)) (q (w 0x13ac1ff84b50d4e 0x17a623d83f68b4b 0x16941bb8871083d 0x1ae435b88710f52) (w 0x12ac35985d914e2 0x169600986b11416 0x1aec2488a6f14b5 0x1acc2d2839d07f6)))) (q (q (q (w 0x4c3588a0b0956 0x1774202401387f2 0x4c52344058b8e 0x13ac21940138f52) (w 0x176624989f68b4b 0xdbc1b580490671 0x16941c783c086d7 0x12bc1b1837706ea)) (q (w 0x1acc22d85a58832 0x1ae435386af0956 0x1ae449684cb0d6a 0x4c3d48a330d56) (w 0x118c4d487bc88b7 0x1ac435986bb0fe2 0x1aa425784ab0b4a 0x1aac35c86a70d5e))) (q (q (w 0x4c3d48a330d6a 0x116e35c892d08b6 0xdd41bb84af0865 0xe7451c8a668867) (w 0x29ca1b1c3630866 0x1abc1ba836309da 0x1aec35586b90d4e 0x1ad425586b314de)) (q (w 0x116c35b87a91466 0x27d21b1c4af0d62 0x118c53484338676 0x1062276c78114d6) (w 0x2982009c01306c6 0x1e2c53387730922 0x10a427680131236 0x12bc25586b10d66)))))) (q (q (q (q (q (w 0x1ea451986b50d56 0x1ea42b9845b0d6e 0x299c18687728027 0x4e438801286c7) (w 0x250a22dc07b0b25 0xcfc1fb45a584fe 0xde420f45dd823e 0x246e24888f08f53)) (q (w 0x107c1b983790d6a 0x1acc29d86bb10e2 0x26a600986b70a82 0x12242f281b70639) (w 0x27d24fbc42914d2 0x27dc19d833f063a 0xd8c29f83990d46 0xc762768a6f0d76))) (q (q (w 0x29a42f2830b093d 0x282e18c845493ef 0x282a533c4f30d49 0x1ea435a4a0b831a) (w 0x26a44388013063a 0x29a453589f6863b 0x1aac1b183ed0f16 0xca4227436390e2)) (q (w 0xfa4534432988aa 0xfb621484e10aae 0x27ae35a837913d5 0xd8c1f6878b09da) (w 0x4c2b6831d07f2 0xc764d488710d56 0x287a1b1c3f5111d 0xd8c1fb811d0f42)))) (q (q (q (w 0xfb611284e509d2 0x159410982cd1245 0xd8e1a0835106c6 0xd8c276c92707ed) (w 0x15b41f686a101be 0x1514351853d0d76 0x26a418e866b0d66 0x1ae400986ab10e2)) (q (w 0x1a94459891e86c7 0xaac11282af059a 0x47c1fb805f055a 0x1a8c29e86bb06c6) (w 0x26a418e86b30a8a 0xaaa1b1c6b90026 0x9e407243ed859a 0xc0c1890104ae))) (q (q (w 0x1e2e11282ad037a 0x1e862b184dd0551 0x19ac3c589ff0d41 0xd8c1c6839907e6) (w 0x26a443886ab0ada 0xc7435985450d46 0x17c1a0431d8026 0x13942ad82a886c7)) (q (w 0xfe4438841a8f17 0x11c43de431d863a 0x107c1b983790d6a 0x1aec35987731167) (w 0x248e351853f0a8a 0x1dcc18688b30a05 0x89449584e50856 0x26a418e89230d52))))) (q (q (q (q (w 0x19ac4c9801310e2 0xc5c43880130ada 0x22ce355831d0d62 0x231a491c11b0551) (w 0x22ca3cac4910f2a 0xc7435883171472 0x21c435580130ada 0xc7611782ac8027)) (q (w 0x22ce19683330f79 0xaaa4c9c3370edd 0x27fe0db89a9822e 0x1ac24fdc9fb0551) (w 0x127c2414a1f8f02 0xc2c231849c94d7 0x29be0658152893b 0x1ef2538c22504ad))) (q (q (w 0xd8c1564a7388c6 0x4e00986ac94eb 0xb8253bc4030839 0x10241884a7984be) (w 0x83c1774a7b881a 0x29fe1ad849e94fb 0x265c50e4a818906 0x2a0e1bc841c943b)) (q (w 0xd141b585d10ffd 0x12bc4d383cf062e 0x25f21d2c3a506f2 0x1ef22e8c6b10a1a) (w 0xdcc1bc86b508da 0x25f613b82e88fff 0x107a542c23104b9 0xf2429a4a878792)))) (q (q (q (w 0x13a4170841b04be 0x2a2e08081509513 0xf1a546c1970985 0x2572547c39101b2) (w 0xfdc142895d8202 0xeb44e98a8d08f6 0x255447a8537061a 0xeb635586a908c2)) (q (w 0x2a361fd83cb0831 0x4c33583ad148d 0xeb635b86ab0a1e 0x2a46226832713a5) (w 0x11ec549c7930981 0xc4254ac3c90d5a 0x2a661f08a9787be 0xea41ef895d07ed))) (q (q (w 0x9f4280853292bb 0x34c06f86290d42 0x28ee51d84ec9537 0x1aac287895d1536) (w 0x2a5423083c90d6e 0x4c35484611522 0x1aac28783ad148e 0xbba1d6c66b0d6e)) (q (w 0xeb42e84a958506 0x270c47a43ad8d6e 0x1a9450e884b0812 0xdec2638605041e) (w 0x4c23083f906e6 0x25541da88f49097 0xd543b84a9b88c2 0x26dc54d4771875e))))))) (q (q (q (q (q (q (w 0x212e00983f91096 0x23d6186846d11e9 0x1aaa425c84b1301 0x1adc42589818a1e) (w 0x1ad41bc89aa9097 0xeb61d686ad1096 0x212e26181970a6d 0x4c523849108c2)) (q (w 0x1ea24c0c6b71302 0x118454949b78792 0x1ad2523c3c90922 0x4c4c08a47136e) (w 0x2a4e14185369303 0x1ab435b89810ba1 0x293c35b43ad875a 0xeb61d686b30956))) (q (q (w 0x17461de80d90031 0x1aaa4a7c33b129d 0x1a84229831313de 0xa1413d81910c52) (w 0x260600984690a6e 0x9ec31489ef0d41 0x253c1884a4f850a 0x1aa4524853708e6)) (q (w 0x1aac18b8a4f0d66 0x1ab44c086b1085a 0x8ba4c0c6bb0026 0x2a6e15382ab017e) (w 0x15044c04a9d8ab2 0x26061d686b70a76 0x14cc0a785590f31 0x114c314819101a6)))) (q (q (q (w 0x2574188832707c2 0x1aa424a847b08fa 0xb34533479988d2 0x2a441bc87990aca) (w 0x1aa452384690d6a 0x1e6635580130792 0x18a41f0894f152d 0x1ac421683171372)) (q (w 0x4c35486ab0f32 0x1ffc20c47998792 0xf243cc83f90fe2 0x1aec35186b31302) (w 0x15b429d85430a82 0x1aa4356866b075a 0x9721d6c6b70026 0x9ec29b47998446))) (q (q (w 0x212a4aec4690fff 0x20da425c49108de 0x246241bc4af094a 0xc448b49818792) (w 0x1aa42148a90948f 0x119c21989f694cf 0x27de1cc84e68867 0x1a843588429139d)) (q (w 0x4c35585170a26 0x17944ea4a97875a 0xadc50e4a9f8d52 0x2a8e196849c9543) (w 0x95a4f5c46113d5 0x27aa552c4db0306 0x38c50a49eb8792 0x144c23486b0942b))))) (q (q (q (q (w 0x1392553c0130d56 0x4c1d6853312b6 0x2aa61a083f692b7 0x256c2968aa51521) (w 0x1ac428b86a10d52 0x4c1d686ab0a26 0x26dc356495b954e 0x256e4ad86ba936f)) (q (w 0x256c1d484d913ad 0x1ad42308a911546 0x144c35086b1136e 0xeb435486ab0a2e) (w 0x14ca4adca970026 0x1ac44dbc46904f6 0x1aac28b85130d42 0xeb4009895b09ee))) (q (q (w 0x275e11282a892b7 0x144c350895d0d61 0x256c00986ab0a2e 0x1acc29e8a0892b7) (w 0xcec5348a36952f 0x1dcc2f289f5071a 0xc5c51c84e093eb 0x1aca215c6b10856)) (q (w 0xccc41b89f51406 0xeb41e4895b0026 0x26e433548378d56 0xf243b983e10c52) (w 0xc5c1e4895b1472 0x4c41b8a670d62 0x2c23b9c6ab075a 0x1dcc54b4837951a)))) (q (q (q (w 0x293a3b9c95b0d76 0x14cc53386b1062e 0x1ab43558a9f0666 0xeb43b9801309ee) (w 0x28de10684c693eb 0xde41bd86b50c0a 0x1ab44f5841906e6 0x1a924f5c0130792)) (q (w 0x14cc12f828105c2 0xfe42b182af08d2 0xeb43b984f713d6 0x27d4355842b0026) (w 0x1aa41e4877309ee 0x10ae4ad8013075a 0x287a354c95b0ae5 0x1aca3b9c313062e))) (q (q (w 0x12bc25586b11396 0xeb400986a913d7 0xf3c2e346a98856 0x1dcc1b583030ba6) (w 0x132c35386af08ea 0x27d420b830293eb 0x20da181c4cb0ee6 0x2a0c3588317074a)) (q (w 0x11bc35a843306f2 0x1a2435386af0d56 0x14f435989eb0996 0x2a0c35643a58d76) (w 0x10ce0cb84c6882f 0x10641e982850c51 0x1ad429b843306e6 0x1aa41d286ab082e)))))) (q (q (q (q (q (w 0xeb4356895b0856 0x27ac18144178026 0x105c35583ff07f6 0xe9435d853d0d66) (w 0x1ab44ad842b0d52 0x23e2181c3ad0026 0xeb421583a589ee 0x243a009c0130606)) (q (w 0xe543f88311092e 0x109c2d3858e8607 0x105e2498310875b 0x2a62215c4e90a65) (w 0x13f41884433892e 0x1a261e98a008c53 0xc42354ca530621 0x27e2357c7f114aa))) (q (q (w 0x41450846b18a82 0x24341f146b382a2 0x153a3b9c4911166 0x13ac3fd454f8a76) (w 0x20de0fc85948ff7 0x13c24adc2cd054d 0x25924f5c5cb0be2 0x13e427049f5823e)) (q (w 0x287e1ca84e09403 0x1244459890d0621 0xc2c18783e2921b 0x293e232893c9473) (w 0xf12529c2290559 0x125c52d4a558626 0xa1429b4a5b861e 0x126a54bc46914cf)))) (q (q (q (w 0x1e942b94a9f861e 0x2a963db82a89547 0xba2553c21304ad 0x82c14085330ab2) (w 0x157c3b885309557 0xc441ad84c0955b 0x2ac610d824c955f 0x1302559c2810a6d)) (q (w 0x2ad624b855f0a52 0x2aae2378aab1279 0x1a9435c86b50d76 0x161c2bf85830af2) (w 0x29da009c0130d5a 0xec428046b986fe 0x1a255cc533156f 0xdfc20e435386a6))) (q (q (w 0x2aee214898286ff 0x3a55ec7f50a45 0xaaa55fc02f017a 0x12ac3664ac1836e) (w 0x2b160d882aa9587 0x15ca563c1a503a5 0x100c48c4ac98f56 0x2b3613786d29597)) (q (w 0x1222567c1b30559 0x6940f14ad18852 0x2b561e9841e95a7 0x78a56bc53f0d79) (w 0x2040a84ad99146 0x2b760f982e295b7 0x2b7e086810f0b25 0xb0c17082370aa5))))) (q (q (q (q (w 0x2b8e0f5858e95c3 0x5b2417c381105d 0x14345214ae583d6 0x2ba608d82aa95cf) (w 0x2bae10389770c0d 0x2bb61fb81011289 0x2bbe1d883a909c1 0x1a82578c08503c9)) (q (w 0x12bc36584b31066 0x78a579c4a50d9e 0x6cc1554af5840e 0x2be60f889fc95ef) (w 0x79a57dc42915dd 0x81c0f24afd837e 0xf2457584c695ff 0x1a8425286cf0ad6))) (q (q (w 0x15ac20f4b018966 0x2c0658083730792 0x245a581c17f089d 0x112c0f28b05805a) (w 0x15ac1e48b0115d6 0x1b3c25786cb15e6 0x1b1c25986a1094a 0x2bae10489a48897)) (q (w 0x512579c2290551 0xc42580c2cf0226 0x10a457d8a910666 0x1fa43db89f6960f) (w 0x5fc0f04b098d86 0xaac05f82a69617 0x2c3e2bc841a961b 0x14ec36f82250e79)))) (q (q (q (w 0x6ac23b4b118a7e 0x2c560b781d49627 0x115258bc4570885 0xd3c1c34b199152) (w 0x2c7613282e09637 0x139a58fc0bb001d 0x70c4494b218456 0x2c960d8831c9647)) (q (w 0x96a593c1fb13f9 0xadc4454b298312 0x5bc126488b855e 0x1b7c0d587389657) (w 0x2cbe0dc8488965b 0xb92598c33308a5 0x7d43044b338fd6 0xbe42188892966b))) (q (q (w 0x10c60b9844485f3 0x1402449c4230885 0x6ac14b455b8ab6 0xac0168454966f) (w 0x2cee0b781d69673 0x157a59ec1f303a5 0x21bc1884b3f8a52 0x2d0e48e86569683)) (q (w 0xa5c553c16f154d 0xb1c49c4b4583a2 0x2d26230844e968f 0x105a44fc0d5113d) (w 0x108c269441790de 0x254627b89509697 0x158a5a6c46d0981 0xfc4244829f07ce))))))))) (q (q (q (q (q (q (q (q (w 0x138c27080c30456 0xd442444b4f89ee 0x15dc4c84b51890a 0x1bcc4ef86f896a7) (w 0x22dc3a749df967a 0x28c03689df0d9e 0xc5c1bd836e916f 0x186c3a78b5580ee)) (q (w 0x18025abc72d0e76 0x277c5acc0770102 0xd742f288b716ae 0xc441e4838d0906) (w 0x68427082ff15de 0xcec3ba83330336 0x6940d9829f05d2 0xbfc57783110a5e))) (q (q (w 0x30c199822b0336 0x1ea22f2c4e309c2 0x2040a948b78b06 0x50c17782d893bf) (w 0x37c28b83c296af 0xc442f28b5096b7 0x138417f8aef0666 0xc2c14283e48bcb)) (q (w 0x1a2628b868896bb 0x2d3c5ae83f114d5 0x13842f2853315de 0x1a0408386608bcb) (w 0x258433c4b5d8dce 0x1b3c45b86c696bf 0xbfc2348a9096c3 0xd5c1c24b6389c2)))) (q (q (q (w 0xcb427083f10906 0x14ca2f2cb630bca 0x11cc4378b63832e 0x2bbc2f285d90622) (w 0x19e22f2c4e105fe 0x19dc340867d134e 0x17962f288f8934f 0x12125b2c9350c8d)) (q (w 0x26725b3cb51093e 0x204338499d8a7e 0x264e4c9848896d3 0x28d22dbc5910b6d) (w 0x28d60f181e100ae 0x13fa5b5c2ab161a 0x2db62b28561076a 0x2dbe0c380e304b9))) (q (q (w 0x2dc62718a050a05 0x10725b9c11d1469 0xca418d4b7586f6 0x2de6214845496ef) (w 0x2dee37c83170de5 0x7825bec429089d 0x11525bfc1970322 0xdec3d94b818626)) (q (w 0x65c0c881de9707 0x2e1e1be836e970b 0x130a5c4c37b14ed 0x8bc1544b8b8922) (w 0x2e3e27b8560971b 0x27c053835900d5 0x2e4e1ad849a9723 0x2dfa5cac1b30911))))) (q (q (q (q (w 0xa041774b978366 0x2e6e21084769733 0x2e7657980c109c9 0x2e7e2b08b930ac5) (w 0x2e8659c818b03c9 0xaaa5d1c17d15e1 0x2140ef4ba585b2 0xe125d3c1ff02fa)) (q (w 0xe161ab832f097a 0x2ea6014802f03c9 0x2eae12d8257163e 0x15925d6c5870cf1) (w 0x6542994baf8fe2 0x14041d8880c9763 0xc2c1c54bb39762 0xc5c4f743898712))) (q (q (w 0x1894336867d0cee 0x19e4142827b1066 0xc9430081f10cd6 0x14ac2618357070e) (w 0x1e721c5c1e90712 0x1e7628c86771006 0x1e725dac30f070d 0x1e7633c858709d2)) (q (w 0x19e45dbc58705c9 0xe2e3ce86850716 0x200c28b827d0cd9 0x1640df479d8cee) (w 0x6445bf8bb983ca 0x136c2164bbb832e 0x2ba61678ae8977b 0x107a5dfc2cd05d1)))) (q (q (q (w 0x63c2634bc18ace 0x2f162bf87b29787 0x5725e3c4610985 0x161c2b94bc9881e) (w 0x2f3648c86709797 0x19c42648bad132d 0x14dc2ab8281032e 0x19e41fc846f11f2)) (q (w 0xfe41408bcc8993 0x13025e6c3c90cf2 0x1dc45e685330aae 0x132623786750992) (w 0x18925e6c281177d 0x161c1704bcf93de 0xabc5e9c67117a3 0x14cc2b1825f0502))) (q (q (w 0x113c33e4bd588de 0x92c1e2843f02de 0x189413280d50ae6 0x10bc54c85410cee) (w 0x19d424884970cfe 0x19b42c386830792 0xb8c0f484c2887f 0x161c21f8565055e)) (q (w 0x15941578906887f 0x19d45a049078b0e 0x2f5e42c84d29683 0x113c12b867d0426) (w 0x10bc2a08b41031e 0x19d424884970cfe 0xf24483868308de 0x13f421f852d09d2)))))) (q (q (q (q (q (w 0x11bc2648bd509ee 0x241e2878676887f 0x19c45a0c20b177d 0x14b43418907087e) (w 0x19e42648bd509ee 0xc441c1838a887f 0x19c426184c7092e 0x13f412f8281032e)) (q (w 0x11bc21f88f90a6e 0x86c5eb438b8cea 0x9ec227866d0cfa 0x212c29b842f0322) (w 0x150c274846f0cea 0xe2c33784f70d06 0x14dc13d866c887f 0x13dc341843f0a22))) (q (q (w 0x279221fc8f908de 0xa045e949078b0e 0xabc33c853304be 0x216458949e58ac6) (w 0x80433e866b0952 0x131c5e1844f0916 0x279427b842f0982 0x19d43de867f0a8a)) (q (w 0x13cc33c48598cde 0x82c33883730792 0xa0429949e590b2 0x13f427986711787) (w 0x130c24b83110cf2 0xdcc1e4867513ca 0x10fc1c58859065a 0xc421c5c4c908de)))) (q (q (q (w 0xc9c3c0443f8706 0x11a422744c98666 0x113c0cd81e490b3 0x6e40bf8b7693cb) (w 0x2f4e002805f0852 0x274c115819f04b5 0x17d418c80330062 0x17c214867517a6)) (q (w 0x19e407d8bce8067 0x2c1c1ca84e10772 0x10a433a833b0622 0x274c0cf86770626) (w 0x19b418c80270062 0x19d401982250f6e 0x17d2019c05f0852 0x28144ee83190732))) (q (q (w 0x19d402f803309ce 0xcfc2fa40338852 0x19e25e7c399140b 0x26cc24886811326) (w 0xc4c1868319179e 0x264e2148033090a 0x17d25e7c0050635 0x138427d8bcf030a)) (q (w 0xc44242833f072a 0x19d40198b511326 0x7940dc40338852 0xc3c1ca8994830b) (w 0xf341ea85c69327 0xdf41b583c10ba6 0x66c1c680a30c02 0x125434088071366))))) (q (q (q (q (w 0xd0c2ec835d06ae 0x2ce401389930622 0x19dc40189d30636 0x11d433d86730cea) (w 0xcc53486850626 0x7a405140278852 0x12cc0eb81d116b2 0x22ec0da80530cd6)) (q (w 0xc940198489034a 0x9c194816f0656 0x155c1fb432b8852 0x138427389b3017e) (w 0xc6419585f50732 0xcc5348027061a 0xc9c4e440278852 0x274a019c0270852))) (q (q (w 0x10a433a803308d2 0x118c1884027804e 0x9c55d40338926 0x19bc29f8686804f) (w 0xf4429b86848657 0x15fc3b4436b8792 0x1bd21e6c8290e82 0x95a1eac9150fa6)) (q (w 0x21c435647d384ee 0x1bac1eb862c9053 0x245613b853690e3 0x264e1e883d70c6d) (w 0x264c32183d30e7d 0x1c941ee8634932b 0x7f413982ee9577 0x13740618230979f)))) (q (q (q (w 0x2f5618b844497a7 0x26564ca8abb0e61 0x18f25ebc3d30ced 0x1cf25ecc73907a6) (w 0x7825edc64107a6 0x2ec1184bdd80b2 0x1ee25efc25b04ae 0x2f740f247b9836a)) (q (w 0x2f861ae806897bb 0x19f45f1c0270d05 0x14cc1d8841697cb 0x79220bc5371106) (w 0x220a5f3c19b032a 0xf4c4ba4be988de 0xf2429b899497d7 0x2fbe0bf85c297db))) (q (q (w 0xaa415581b1163d 0x16e40b581ae97e3 0xce42e985d50b8e 0x2a3420c804f07fe) (w 0xc542b981d30a7e 0x160c1b6836f05ea 0xb2c175416b86f2 0xb2c11544198506)) (q (w 0x19322dcc0b713d2 0x41c0a845c7820e 0xa62546c64d0ba7 0x2fd615f8bf3820e) (w 0xf923d8c4ad0f61 0x10ba5fbc30b061e 0xbfc55f442f8602 0x156e1da855a957f))))))) (q (q (q (q (q (q (w 0x2baa02ac05506a5 0x264c55d435382b6 0x10660ab84189327 0x27f24ddc4fb1375) (w 0x15d43fd49fd8af6 0x5a60b482f88ff7 0x2c4a17cc5831505 0x15d443a4abb8a8a)) (q (w 0x27ae21b89ea90eb 0xc0a589c3d31371 0x1614593430385fe 0x22d628b88b4964f) (w 0x154a496c5751259 0x15fc5074bf98af6 0x2b862bd8ae0941f 0x107a5fdc4a10f45))) (q (q (w 0x20b43da4bfd8afe 0x2ffe2c08a168f6b 0x5aa58cc50b1631 0xc046416b894e) (w 0x143c547408b8116 0x2a3e1148b9c811b 0x2be255dc4ad1575 0x245924af98af6)) (q (w 0x24b629d892c964b 0x2fea5cec57914ed 0x14343584bfb8a7a 0x30062c2879a8d63) (w 0x2872550c5871541 0x160c2b94a1d8b0e 0x30162878a3c9807 0x2a12603c2cd0a05)))) (q (q (q (w 0xb1c5fc4c09830e 0x303612f89349817 0x1e0421489850635 0x303e1ab8386930b) (w 0x1882010c02102e9 0xdec2ff417586f6 0x304e5dc81e09823 0x1b460ac16f03c9)) (q (w 0x306618b8754982f 0x28d260dc02904b5 0x11645ea4a3580ba 0x307645b867897ab) (w 0x120c60fc05f0371 0x29a2611c4851843 0x2f7a534c81f183e 0xdf43094c1f831e))) (q (q (w 0x2dde5bb8454984b 0x309e39784eb0e65 0x158a47fc8ff0ac5 0x14942748c29881e) (w 0x30b60bd8baa9857 0x158a617c17b17b9 0xd740354c318fe2 0xe5e1cb83f69867)) (q (w 0x11bc61acab91229 0x30e605c82a8986f 0x235a61dc4911445 0x11f426148d78416) (w 0x30fe2018678987b 0x1872620c3d10cf1 0x5ec0f0437d86fa 0x7660ec82e89887))))) (q (q (q (q (w 0xba22d1c5a30b81 0x311614085c183fa 0x29aa623c1b316d5 0x29ae18082fd060e) (w 0x312608281030b25 0x164a625c40305f1 0x60c2164c4d819e 0x314608f82ac989f)) (q (w 0x314e43687910be9 0x79a62ac2011885 0x8941534c57810a 0x29c4017825898b3) (w 0x265420d4c5b844a 0x1804443867898bb 0x2db454f84fe98bf 0x2c2fa4a9f973e))) (q (q (w 0x38c07d4c61800e 0x3196104815c98c7 0x306a633c4730621 0xcb429b4c1b8056) (w 0x66c0f0432f865e 0x8942804c698a6e 0x31ae0c381e68a03 0x191a636c19b03bd)) (q (w 0x2e41564c6f92fe 0x31ce111825918e3 0x1e3263ac223054d 0x7d43004c779176) (w 0x10ae21584d298f3 0x95a43ac3d710e9 0x62412b4c7b82f6 0x31fe0c1825a98fb)))) (q (q (q (w 0x392640c18316ed 0x245412d8c8381de 0x25f4175819b031e 0x321e259866a990b) (w 0x222644c1fd1615 0xc5c0584c8b9176 0x100c2bc89968163 0xb2c32382cd0d0e)) (q (w 0xf4420d49978cf2 0x1a142bc8677191b 0x100c4cb84c708de 0xb2c32382cd0d0e) (w 0x19e24cbc6790416 0x191c16686871896 0x265e4cb86810596 0x14f434180270cfd))) (q (q (w 0x2adc29b4c8f8a76 0xa042348c918a66 0x32260d98c889927 0x96a64ac53b09a5) (w 0x326613c8c9782f6 0x326e105817d03c1 0x130c2638497070d 0x12c4256874c993b)) (q (w 0x32862118aba993f 0x24f2651c07303a9 0x26c423785330ab2 0x329e27b8532994b) (w 0xc4243dc54310f5 0x14444674ca98702 0x32ae39786350d8a 0x32b62a185410dc9)))))) (q (q (q (q (q (w 0x18d2657c5150ea1 0x922658c0df01a2 0x1072659c21b0a22 0x14444624cb58afe) (w 0xac0df81e2996f 0x34c36e4cb98006 0x1b1265dc62d0cde 0x32c6658862b01a6)) (q (w 0x1d4a65ec57f0ae5 0x1a8a65fc6d302e6 0x2041b846a39296 0x92a660c4b1062e) (w 0x41c4e84cc381be 0x3316213844293a3 0x60412d4cc78bce 0xa6402581ac9993))) (q (q (w 0xd7424f41ad852e 0x33362348ab29997 0x333e259808103a9 0x277a668c0df0e49) (w 0x334433c4cd381be 0x1ccc614865699a3 0x144428b872e99ab 0x239c3b686fc99af)) (q (w 0x239e2468aba8edb 0x28605281990141 0xc0417f83091365 0xc5c257836e814b) (w 0x3366658814e9367 0x15a4158826d05bd 0x33760be81e499b7 0x195a66fc0730ced)))) (q (q (q (w 0xacc1d64ce1926a 0xac417043ad8a86 0x20dc2f94ce384da 0xf6411c845d19cb) (w 0x117617085270a46 0x339e39788691091 0x33a61ff83fb0b9d 0xfec11b8ce509e1)) (q (w 0x25b2278c41d0aa2 0x69c0e8496d87b6 0x33ae2658bde99cb 0x1efa676c4a10ae5) (w 0x31c1cd47bf8336 0x33c608f87c899df 0x7440e9801b02f1 0x231400f817699e7))) (q (q (w 0x98c2ca48c591a2 0x33d6040867684c7 0x154267bc53d19d9 0x44c3e44cf9984e) (w 0x33f6194831099f7 0x33ce2c785ab19e5 0x14fc3978c271111 0x6dc40548898e66)) (q (w 0x3406214872899ff 0x1cba681c51519ae 0x1cc43d285050852 0x266c01084429a0b) (w 0x6b62da81ac8043 0x16ac010c4590041 0x78a2d5c26d0b1e 0x116422e45b5836a))))) (q (q (q (q (w 0x11760f981f90b56 0x2d4a0d6c5a10359 0x20c42f45a18942 0x217e59c8b768b57) (w 0x195a4cdc59319d1 0x146c1704b538806 0x146c2b685528a37 0x341e42b85728a37)) (q (w 0x27f2684c10f0b11 0x11842994d0b83d2 0x343e44e872e9a1b 0x344639887eb1271) (w 0x2162689c6f3056e 0x3456214885982fe 0x345e15b857b05c1 0x341e2bd853f1a0d))) (q (q (w 0x344c68a87290a2a 0x343c39586f30d8a 0x1bcc15b853f0d8a 0x2c7431a4d19834a) (w 0x41c32b4d1b8d8a 0x1cb441388829a3b 0x347e39682010872 0x11d42a48d130b42)) (q (w 0x2202690c4750b86 0x6942a48d1f0ae2 0x170c69087ad08ea 0x11d429f84e30842) (w 0x1ca2690c6dd1a32 0x27e62bd853f13f2 0x344c4fc8ced1a3d 0x1bcc2bd853f0a92)))) (q (q (q (w 0x220439649f988ea 0x1b744fc8d189103 0x1ca45228d1e93f3 0x13a44fc87ad0a2a) (w 0x14fc2a486c51a42 0x11d437982b70af6 0x69468786dd1a32 0x1bcc15b853f0d8a)) (q (w 0xcec24349f98dba 0x2642522ca990926 0x226c2f24d0f8af6 0x341c40f84290916) (w 0xadc2bd853f1a26 0x22e2683c72b0de6 0x340c2f2848509d2 0x14fc3628d070f5a))) (q (q (w 0x1cac37982b70af6 0x109456f85e69173 0x234414c8889003e 0x152434987050f0a) (w 0x86c66b82b70a7e 0x1bcc39887eb0e5e 0x16c446248898d8a 0x7c06b804b0b22)) (q (w 0x91c46882970532 0x14fc34987050436 0x335c39788c5856e 0x14da683c8570872) (w 0x29163838461148a 0x2914689c4a50e59 0x341c12f82650c6a 0x1bcc42b84391112)))))))) (q (q (q (q (q (q (q (w 0x339a444c6c50e56 0x291637987290af6 0x335c33b88c50de5 0x6b2462c6c50e5e) (w 0x1c9c4ce89fd0382 0x98415b853f0d26 0x22245228439118a 0x1cbc10d86770de6)) (q (w 0x6b60e388b90d8a 0x1b1439485151a1d 0x131a444c4ab0de6 0x13b245cc4610402) (w 0x2a4426c88b90f12 0x343429b83f909f2 0x13b63838461143a 0x14d445cc3c9116d))) (q (q (w 0x13b4396848d1136 0x14fc3928d0f0486 0x1fac12f82b70af6 0x1b1425588891a2e) (w 0x13b60d686770de6 0x1b1466b8d0f0de5 0x27e40d684ed0956 0x2e2432b41ad8dba)) (q (w 0x6940f481e289db 0x2b4a444c99d13fa 0xa6e0a8829b00da 0x18d244dc06d03c9) (w 0x55c4d248c58f76 0x5640c882ee93f3 0x1b403a81e50c22 0x2b4e5dc8b0a948b)))) (q (q (q (w 0x27e431a8a450f75 0x1b14083865703fa 0x18425c4c1ad0dba 0x341e1018bb9928a) (w 0xd2c18f83a713d5 0x155420e812d0aa6 0xa6a096c4030836 0x19dc29f8b891a0e)) (q (w 0x54214dc6dd035a 0x6b45c481fd148a 0xa6c36e82bf0cae 0x81468941ad8cee) (w 0x27e45f986568537 0x291432b431f8a7e 0x18d465889470f76 0xa6c362821b063e))) (q (q (w 0x32aa18fc72f0dba 0x86c17489f904be 0xd2e36e86c50e5e 0xabc15f86570536) (w 0x27e214dc6dd063e 0x24bc39242bf83fa 0x335c33b853f0536 0x1c9214dc6dd0d8a)) (q (w 0x2654292431f8d72 0xc7e2bb831e874f 0x162235cc16f0f09 0x163c0a9892f81b6) (w 0x984086810f00da 0xb8414c88890382 0x15ec29f89fd133a 0x284c18841c1856e))))) (q (q (q (q (w 0x25041c083831532 0x1c9c38281c09113 0x19dc10986c50d26 0x70637986dd035a) (w 0x2fd2096cae10259 0x3454395499d8a7e 0x215c13484ab0e62 0x32c431a86c50492)) (q (w 0x15c44ce8657057e 0x1d43dd49eb8cee 0x284e3d6857293f3 0x80c0ac82ef0502) (w 0x29144fc8610948b 0x15e429f86c513d6 0x267432b82bf0c6a 0x70436e81ad0426))) (q (q (w 0x1c940e0829b0cee 0x706237872c835b 0x97c3f581fb194e 0xa6e37982e105c6) (w 0x1cb24f5c4651715 0x13dc29a8b8f0866 0xb8c12f87eb03f6 0x10ce379870705c2)) (q (w 0x1244522c4ab0e55 0x2e262c388da95c3 0xd6c54c4bf583d2 0x13dc29a8b8f0ac6) (w 0x32ae172825f0fd6 0x1ccc38381e917ea 0x2fd63798587035a 0x6b439982af0535)))) (q (q (q (w 0x10ca14dc6f30b0e 0x2512219c6f30b0e 0x304c0b787850512 0x159427b84910e62) (w 0x1ccc36286dd0ac6 0x1ccc219840f035a 0x2fd414d86f3035a 0x1c940aa86110cee)) (q (w 0x1cb40fd8caa8513 0x18442c3829b0512 0x1bcc38381550e4a 0x1c92144c1ad0e66) (w 0x2ea4044429b97ea 0xc441f1838101fa 0x2f9c0d084fb17ba 0x157c487819f032a))) (q (q (w 0x1c1c26284c314c6 0x304c5f784e28867 0x1ccc21985590922 0x15745314433835a) (w 0x1ccc38384330822 0x243c4504433835a 0x1bcc2c281ad0e66 0x65424a8c1297eb)) (q (w 0xa1447c8ca71532 0x1c1c5fa85591142 0x16140d68733055e 0xa2414d84330e5a) (w 0x6b4399840f0de6 0x3fc06280e68867 0x21bc01f8cb901fa 0x12441888c131776)))))) (q (q (q (q (q (w 0x158c2b284fb092e 0x103c38381ad0e66 0xca201fc1ad0e66 0x23bc394817f0852) (w 0x2fd638384950622 0x64c0a387e301f9 0x304c1ae8a391972 0x13ec5fa849b1776)) (q (w 0x13a427b87310f5a 0x1ccc2b1872d0aca 0x158c27b87eb035a 0x1cb42c281ad0e66) (w 0x10cc01f840f0de6 0x6b439982890536 0xa262c382e2807f 0x13dc450429b8e4a))) (q (q (w 0x28e653187f08867 0x1c942c384330ac5 0xf9c2724bf58de6 0x1bcc32b82b517ea) (w 0xad439285870866 0xb4a219c6f30cae 0x1b7401f8433007e 0x229a01fc1ad0e66)) (q (w 0x10ce37987250b0e 0x13a427b848f0e61 0x123e39286350d8a 0x6b439984331852) (w 0x1b14379863504ca 0x2fd614885728867 0x782219c03f0865 0x195a614c1a502de)))) (q (q (q (w 0xfc31a843313a2 0xfe33b86c50dba 0x1cb45c584a90e55 0x5fc0ca87290946) (w 0x32ae24a85c28867 0x12842518d010e55 0x7a414d86f29973 0x341e1d184f49a03)) (q (w 0x1ca4687c19b089d 0x10f6210816f087a 0x43c14e804702a1 0x93406b80db02d2) (w 0x150c66b84d3087a 0x221a023c72f0436 0x10f630881698792 0x1b142b184e9008d))) (q (q (w 0xac415982af0e66 0x1c942c385730de6 0x1b14397854319ae 0x335c2b940478de6) (w 0x347e39785431a33 0x11e68080470ced 0xa5c0d2843303c1 0x1cbc10d85430e66)) (q (w 0x12a439444338d8a 0x6b421986dc9a03 0xb9425b85228867 0x15ac37987310fd6) (w 0x348654c8a96896f 0x1cac3948495096e 0x2b8439684a10946 0x335c0d687330e0e))))) (q (q (q (q (w 0x158c2b284e90d8a 0x10cc15781ad0e66 0x2b862c38724896f 0x1b7436286f31a3e) (w 0x11bc54c85369a3f 0x349614284971a47 0x1b7402384b71a3d 0x3492023c03f035a)) (q (w 0x150c14c44b78e0e 0x2fce15a8bf29a4f 0x34a62b588a30de5 0x15ac695c8a10de5) (w 0x1cb465c84e09a5b 0x243c11584b70186 0x1ccc2198d2d09ee 0x10ce0238d29035a))) (q (q (w 0x2a6427084691955 0xa1447c80c3194e 0x34ac27b890f0456 0x10cc39987071a3e) (w 0x1bcc57081ad008e 0x5240aa8be08867 0x2405f80b7028a 0x159426d8bd31642)) (q (w 0xad432b822d0ac6 0x1b740238433055e 0x11e37981ad0e66 0x84c10d803f0e5d) (w 0x92201fc6c50dba 0x32c41328d1b0ad2 0x10ce31a86c50cee 0x12de3978cd711a1)))) (q (q (q (w 0xabc399848f0ac5 0xfc02386f30866 0x32c413284b7035a 0x1b1436e80470c6a) (w 0x1c92023c6770de6 0x13dc29a83c90836 0x349c397443387f2 0xb8412f87eb0866)) (q (w 0x195c57081070de6 0x10ce33b86f3081e 0x10cc15a840f0cad 0x1b7401f80470de6) (w 0x1caa01fc1ad0e66 0x13dc2b140478a8a 0x67c5c58bba8867 0x97c46983a6891f))) (q (q (w 0x1ccc16882bf05d2 0x1cc42bf87ad035a 0x23ba1d3c03f0e4a 0x28e225bc4e90afa) (w 0xfe462e48d38e0e 0x23be39887250afe 0x2ee251cc5430e5d 0x9fc1778ae182b6)) (q (w 0x18d25dcc6dd020e 0x195c5dc89d193a2 0xfc0fe86c5074e 0x18421d3c6770dba) (w 0xbbc0ad8bb986fe 0x1574469827f0e5a 0x9fc17448d387f2 0xe9c0fe88ef11a6))))))) (q (q (q (q (q (q (w 0x15fc0d68733007e 0x2e621d3c7310e4a 0xb4432b810715c2 0x7f436289d10dba) (w 0x1ccc1688657074e 0x19dc36e803f035a 0x41c1a5865691a7 0xba4219828319b2)) (q (w 0x1b740fe867711a6 0xfc0d68733074e 0xfe41018bb88697 0x1c94555872d0b06) (w 0x103c4a3865691df 0x234c17482831962 0xfc1d386dd11de 0x6b4399834b0cee))) (q (q (w 0x6b62588572807f 0x91414b434b8a2a 0x234e6858732874f 0x15ee15b857b14f1) (w 0x1cb44138417178d 0x2aea413c7290e0e 0x12cc35548ef8842 0x2b860f9872c93a3)) (q (w 0xc425dcc4670a6d 0x2f4e262886f06b6 0x2742120c24102a5 0x14fc5094be1807e) (w 0x1b7439987250af2 0x264436e4c5d97c2 0x75a655c7330af2 0x204399853f074e)))) (q (q (q (w 0x32ac36e803f0d56 0x43468443a78d8a 0x9142c7829d19b3 0x1c9c38281d702e2) (w 0x1b1429f86ab0d26 0xe9c04082bb057a 0x1ccc01f86ab1956 0x15e44c842458dba)) (q (w 0xaee36e87330e4a 0x2d4418884c91391 0x340c39485e509f2 0x6ac39582bb0a2a) (w 0x1b743838245034a 0x1c9401f86ab0d8a 0x91466b8990848b 0x1c942bc8be118ba))) (q (q (w 0x19dc36e87330d8a 0x35e06b892e848b 0x1bca15dc4211929 0x84c59b42bd9a22) (w 0x2d3c40e872b074f 0x115c2218421125f 0x12c40b984f70a66 0xd2a62ec6c50a2a)) (q (w 0xd2e36287250b0e 0x275264ac08103ad 0x1cb42488b8b08da 0x32ae38381e903e6) (w 0xf8454c849513a9 0x99440486351a07 0x1cbc65582df04be 0xd2c2a285430e56))))) (q (q (q (q (w 0x1b1436e8707057a 0x161c122803f0d56 0x1c921a5c7250de6 0x72416f4bd197a2) (w 0xc4427d8a1e8393 0x1cb250fc16f0652 0x122c0f481f3178e 0x1cac0d5847703a2)) (q (w 0x11de49784210852 0x1ca2497c4970621 0x125440f447788ee 0x2cdc0d28a990e56) (w 0x8f414b88090c6a 0x1c1c5e8825f04ca 0x1ca45f084770d8a 0x1b7401f86ab048a))) (q (q (w 0x134c68384d6847b 0x16542d385f3084a 0x91a212c2610b1e 0xa5c0d384250392) (w 0x1cbc66b821b166e 0x1b743498727047a 0x152401f86ab0d8a 0x14643928587048a)) (q (w 0x8f62148b4e8393 0x15142a1872b0e5e 0xd2c39482bd0392 0x72637982450dba) (w 0x161c1a5cbe10ae5 0x109639286f30f5a 0xca223bc1730f09 0x11dc39484290d72)))) (q (q (q (w 0x159427d84950622 0x1cac397840f0ac6 0x10942a285430516 0x1aac36287070e62) (w 0x195c1578245007e 0x1bcc36e81c9056a 0x11de4838634884b 0x252a2d3c40f0865)) (q (w 0x1c942c385a719ae 0x1ae615a8657055e 0x150c66a84f70e5d 0xabc15a84250d72) (w 0x1b1436e86f30392 0x9142a4803f0d56 0x10960a586768393 0x1cc42bf87ad0695))) (q (q (w 0x26ec654434b8e4a 0x1ae624884c514c6 0x7bc0f6872d0c22 0x19da0f6c1e90e0e) (w 0x82c5c541ef80f2 0x115c22c872d0f0b 0x85403e8676903f 0x75c0e881ef03da)) (q (w 0x5cc34987270e0a 0x150c395872f0526 0x1aac122856f0a8a 0x1f636286dd007e) (w 0x1b140b987ad048d 0xd2c03e803f0d56 0x7be1318cc680fb 0x1a4c39381d103da)))))) (q (q (q (q (q (w 0x7460b9872f0e56 0x1f40e881a703dd 0x1a4c3938173103e 0x91401f86ab0d8a) (w 0x15bc3d687310392 0xd2c2a185450e56 0x204355407d8dba 0xcdc49f872c834f)) (q (w 0x75c0d28ad11182 0x1cac214856f0e4a 0x7462a1872f0a8a 0x19dc0d382450d56) (w 0xd2c36e807d0e52 0x10a44a78a1f007e 0x1cac397807d0e52 0x1c1c1a585450a86))) (q (q (w 0x317203ec2450dba 0xcdc49f41ed8502 0x109439581a50912 0x21ec59b8297049a) (w 0x7b4397842d0436 0x1b1421c851502e6 0x2f0a0f6caab0e5a 0x13dc39481ef88d2)) (q (w 0x91439281c903da 0x1f436e803f0d56 0x1aac25386c51a32 0x2aac3968583007e) (w 0x1c940e4824500fa 0xa0458b8ca683db 0x8f4210872902e6 0x150c395872f169e)))) (q (q (q (w 0x129c0f6856d0a8a 0x1b7403e8aab0e5a 0x91401f86ab0d8a 0x714672407d8392) (w 0x11d440f8cc4838b 0x32f439841ed8996 0xa4e061822a842b 0x8545558c030e59)) (q (w 0x1aac36285150962 0x7243928245007e 0xc4427d8562842b 0x2e4c21944258fe2) (w 0xabc11e881f971e 0x7241228aab00fa 0x85610a87290696 0xfc35584b31805))) (q (q (w 0x9141a58aab0e5a 0x335a1a5c7250392 0x856362834b042a 0x91c13185e703d9) (w 0x1a4c3938173038a 0x716397872b0d8a 0x7440b783290849 0x10a44a78677034e)) (q (w 0x1aac38381c50e52 0xabc0e48245007e 0x1f4145856d0ade 0x150c39785450e56) (w 0x1fc201fc6dd042a 0x10cc4048ca70666 0x1cbc01f87310502 0x1f415782150a86))))) (q (q (q (q (w 0x91436e87070392 0x1f624884c4807f 0x71621484fb19f9 0x2f4a0e4ccb10ced) (w 0xe6411541d1875e 0xabc43d41ed89c2 0x1ccc68b86dc842b 0x98e5e58724848b)) (q (w 0x2dda145c53f1795 0x1cac071834b8852 0x215c25581891652 0x146c2b94425807e) (w 0x17c02d883e927f 0x2ddc08c84df07ee 0x2ca463e80e3163e 0x195c14587a50312))) (q (q (w 0x109449f83f90806 0xadc29f85870e0e 0x9bc31a825f0dba 0x1096392803f0e62) (w 0x24fe0a980cb18fd 0x2744040828b0f4a 0x1c9433b84250d56 0x91412f86dd0e66)) (q (w 0x14141454425807e 0x84c15d8b76943f 0x6245948c7d01c6 0x1cbc282803f10ae) (w 0x1c9450f89d10e62 0x309c39787310dba 0x97c1378635084a 0xaee3998731048a)))) (q (q (q (w 0x1ee413d880d1755 0x11bc26344258e0e 0x274623785368f73 0x97c3dc8373150e) (w 0x161c4fe81e9048a 0xaec36e87250e66 0x13c42458424943f 0x1a4c393841f0792)) (q (w 0xfc26585190a7e 0xaec4fe81e9048a 0x1b743998587056e 0x1c9450f872d06f2) (w 0x1cac24684f0884b 0x287c3968379084a 0x1a4c393824513fa 0x1ccc15b853f0b0e))) (q (q (w 0x132c15d85190dba 0x234c36e42458e4a 0x161c15b8adc884b 0x234e543853489e3) (w 0x1cb221fc381087d 0x161c53c4ad195ba 0x1c9436e8733056e 0xc4427c88d29727)) (q (w 0xb8c0f886110702 0x1ee41b98b93065e 0xaec12286ab0e0e 0x1c942c38733056e) (w 0x1aac56884250dba 0xadc3928587048a 0x1842122c6dd0e66 0x7a40e98077041a)))))))))) (q (q (w 0x1ccc15b829a91a7 0x2f745d5429b8dba 0x1ca45d5c18915a3 0x1b7438384a515ce) (w 0x2ea43e44bd1807e 0xa6c0f48bd097c3 0x1cbc39285871726 0x287c39686ab048a)) (q (w 0x109621286f28537 0x2e4c41384b115cd 0x1b743928587084a 0xa6c122872f0576) (w 0x1c942c38add0de6 0xa6c36e8733056e 0x2458de6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(9,1425454),(12,1012668200547274807223397834770),(16,5963328040630579304911826915344430),(19,133606435250206),(25,72846525446946367144100034),(30,954875284208885897),(31,12483739734),(35,128651115544635),(42,13624279181),(62,1139543212648169648),(69,11678122127),(70,517961790601289747),(80,936836693155233932),(82,138555110088899),(88,19608425404900267145417037630157635618),(107,117570471175457090184601610),(144,851278746333962378),(150,1427417854162581457442071721677682670523621402),(158,121508719665298),(180,119304595709969),(181,20771581038279030403012455791702958094),(182,1819509228529090594),(186,1134986279256858705),(187,1324114368627269638),(188,1324114369164140550),(194,6862981522973755818122),(211,95663283232783),(214,576527830432407599),(215,10994736881380184383498),(224,136904834941014),(226,626471715551029907878466568358),(228,100065759379479),(232,8892326058356624605360),(236,7121289990348647784615),(246,9003105606937009897651),(247,136905574113473),(266,851243555451494426),(268,136355885326525),(272,11289920815357093109778),(286,9335174031210683621558),(288,256735417947381774),(290,138551351525462),(305,549504033107918913),(324,53330676514864),(325,4612217503663067242555),(329,116010960470195),(350,1116998272918667324),(351,106114617417881),(380,7584096348),(385,9335174031211086110920),(397,13423403142),(398,8929066404872709161106),(399,563012081599881233),(401,60479381282886),(404,127008761258150),(405,138550948356126),(407,136903225057464),(412,1486246156249423882),(416,128656552321162),(421,1094503917570801798),(425,12953264273),(433,128656552321195),(437,8560117965864955469854),(446,1089950282312196177),(447,576522881220706321),(450,15906709713),(452,16107839632),(453,139104932995102),(457,1522279351851835410),(459,990909029567119507),(461,133055135768722),(466,139104933011672),(467,6604483876370457780271),(470,2494998854764282201223629224968226),(486,16913465473),(490,16913006721),(502,1139516821147566234),(514,307039356319737415769300418588),(520,1139532215182966941),(523,623997044324500793411344203952),(524,1121502422637977753),(531,194621209395299),(533,616564264050608348550455377970),(534,16242229475),(535,16242262243),(536,35667370430758767548620847),(537,1139547611231649980),(538,13429788193594314162220),(542,977360291560693846),(543,1085484072456175761),(547,6161744005855072501830),(548,8597223194669492920498),(549,119309226336310),(557,123615100178952993743429638),(558,784730515793207991313148111832838500725734259397807710242),(559,59817693991661355734168767835734081606),(571,5608247094854921150512),(583,9335137971074227372207),(590,9298244509318174605513),(603,9039449596551362306104),(607,130307833077937),(612,1094503917571219657),(630,5755960680475670528017),(632,4612194978515957276719),(633,53332220182593),(634,13724936103172250435636),(640,9298262511619103187123),(653,38690238458687543006732348),(675,15053101678128404447290),(679,4722929499351238410332),(685,134706416558269),(701,101713214709819),(708,14351864145614343323654),(709,806209208176656406),(710,14499438098204019736582),(711,1747451634491162658),(712,14942159955973048975366),(713,15089733908562725388294),(714,1842027226665943074),(716,3318025),(718,3350811),(719,1769969632628015138),(720,563014832191529019),(721,1427696060947857442),(722,106115489833113),(723,1139547611231387805),(724,846779546028261515),(725,842269899086766219),(727,102158585702496302587871302),(729,3350823),(730,1058442681200525451),(731,11031450212346624032774),(732,7822288785896996495509),(734,11326598117525976858630),(736,106115490054319),(737,15705358563),(738,2028448957264014187361744988487686),(739,6715317436811363737627),(740,3285347),(741,14942313105852063088706),(742,136355885244595),(743,15052993570294320398402),(744,8295777901603985567273484537815063),(745,32437673631758),(747,19608425380136932850978873927885439042),(748,132506923581645),(750,1058466872805515403),(751,124804368777350),(752,80273610948643),(753,80273610948675),(754,9187577560622870315190),(756,8744815161660094955674),(759,80273610948709),(762,80273610948638),(763,1035908187906162790),(764,1089951383434608754),(765,1080944184179867760),(788,9335174032308114620610),(810,702641815480746012),(836,436896998114123801),(849,6862972492132048093242),(852,626472924366164548418442690754),(855,9335174027360312295618),(856,70376462573671),(857,123615875086320927760424974),(860,76473524293741833975365777),(902,1116972981198831736),(949,783705507583754289),(950,8855301942176215605295),(951,62128917135430),(952,121510599205058),(953,1139547061341741273),(954,131956831797359),(955,576496490189807633),(956,35667370426252419142180911),(957,1117019159009239136),(958,783720353071489158),(959,102816283074587),(960,1094503917638443206),(961,12282380438),(962,1139543212648366273),(963,15839617219),(964,119311240405195),(965,76473524203656097062863002),(966,1058448728514674830),(967,4058747597217511890986),(968,828762948495417479),(969,114907555831896),(970,76473524293741835720483018),(971,770176012641493030),(972,842273746773524627),(973,576522879072927791),(974,101715094200350),(975,1058439924568932382),(976,76473524199153047258488986),(977,563017031550378094),(978,16644882551),(979,131956831281259),(980,70376328274008),(981,136351656632407),(982,16644489335),(983,136354878374007),(984,481917598943272974),(985,576527279267176528),(986,1117024661466120250),(987,8965991420966902775942),(988,136905372598448),(989,30238650343438),(990,1139543212648366288),(991,1040455771018895535),(992,1139547611231568050),(993,1139543212648317130),(994,851266649557827642),(995,1121530463808848073),(996,80273610948694),(997,132504104665248),(998,106663165255814),(999,851266649558089786),(1000,105565599572026),(1001,1121502422369714342),(1002,1134987379708313724),(1003,864771402066083904),(1004,80273610948704),(1005,837749804301860922),(1006,247613398103517356856889933858),(1007,1040432131049119914),(1008,138555109113975),(1009,100065961238662),(1010,105565331054656),(1011,12214788126),(1012,819735405792378934),(1013,1116998272918667321),(1014,1135007169977966679),(1015,1040432131183337622),(1016,139103053611202),(1017,136351656386614),(1018,1116998272918749241),(1019,16643973216),(1020,106114751053870),(1021,563016481593065532),(1022,1135013220848730158),(1023,136904768684215),(1024,136351925067834),(1025,16643973150),(1026,136351656632350),(1027,16107036702),(1028,1139547611231617208),(1029,103366643761291),(1030,136903694680231),(1031,1139516821147631770),(1032,103366643826827),(1033,6899852479376994861102),(1034,1058448728581857446),(1035,1062978718233223343),(1036,133053792837696),(1037,1085473625686343855),(1038,1139547611231699122),(1039,9335174031211019190460),(1040,9298280537558256320614),(1041,9298028305192797995054),(1042,1139547611231748312),(1043,76171513943029441339637846),(1044,136351119515694),(1045,16644055070),(1046,16644964481),(1047,1139543210634641553),(1048,16644571265),(1049,132506654916783),(1050,136351656714294),(1051,123616834470152191827386402),(1052,131948911706126),(1053,131957099716638),(1054,1044962120432017583),(1055,1040432130981970062),(1056,15435948062),(1057,15704383518),(1058,1135007723424800798),(1059,1134992872366907451),(1060,576529479699947630),(1061,1139547611097555160),(1062,105564794118208),(1063,15503745190),(1064,136904834932766),(1065,783706608773414958),(1066,7084081197443707306006),(1067,15435948118),(1068,136904701657263),(1069,1053905541636317280),(1070,136354877939814),(1071,127008760971407),(1072,132505111232679),(1073,131957099716711),(1074,106114617491598),(1075,106115154436238),(1076,16241320039),(1077,1035930179346415643),(1078,842274297670213779),(1079,132505715417264),(1080,9150422813659485626426),(1081,138554573168849),(1082,4612231017210057261081),(1083,576529476142694429),(1084,38690090871222504845148185),(1085,517946946456313882),(1086,842261651407437968),(1087,6494024117452704669832),(1088,594249002290346497887880003626),(1089,1135039612953886896),(1090,1135039612953501872),(1091,62128917250065),(1092,616567590700032047328494035089),(1093,6567734513308464062525),(1094,4058765613814977445902),(1095,8633918497494601515146),(1096,12953551008),(1097,35667554925223303713710118),(1098,8596759265629327753272),(1099,1135043453391888414),(1100,576529476142628893),(1101,96768768655375),(1102,4501523500931586908202),(1103,4464643538426188316697),(1104,74960485185556819997106236),(1105,97315369525308),(1106,806209208243904534),(1107,103912439291960),(1108,752166012715458582),(1109,97315369525304),(1110,1116976274834137143),(1111,36876480744837932821069866),(1112,9150422825756194070571),(1113,1139543212648243401),(1114,4722911482202070376473),(1115,7584096344),(1116,14563549281),(1117,129207784038539),(1118,4058747597217511890958),(1119,576527277119430704),(1120,1139543212648317098),(1121,576496490391207965),(1122,684594426051551246),(1123,1139544862318485724),(1124,864757652734271518),(1125,1116999922856960055),(1126,136355885498585),(1127,4353683833214512390169),(1128,4353949547791953354774),(1129,8892127841140959731754),(1130,134706416476306),(1131,132504104698039),(1132,96218408689806),(1133,103912439291952),(1134,6899884008972030058552),(1135,1139544860908855483),(1136,1139547609688088764),(1137,1080959577744744497),(1138,38690090871215907775381529),(1139,4612194984015730008111),(1140,9039481123398356893752),(1141,4058765613815044628518),(1142,9150449786876590481433),(1143,1022376496222134319),(1144,16175169744),(1145,977397681063780546),(1146,9298280542513911234761),(1147,70424282919606135317520431),(1148,16712106200),(1149,136903694680241),(1150,684627416971264024),(1151,626464157735033522699033575480),(1152,1094477526070509718),(1153,43525498965730549813264398),(1154,1094477526070542490),(1155,436884901674221593),(1156,9039481125597648486460),(1157,139104060407869),(1158,9335137998014409965762),(1159,1139547611231781084),(1160,1035875196986581031),(1161,1103503417627091100),(1162,1121523865061171383),(1163,14564253830),(1164,53332488683585),(1165,139104396075216),(1166,576496490391142429),(1167,67624327675960),(1168,553996086655246361),(1169,103366643826845),(1170,6715398548333900587023),(1171,10402127894),(1172,47830836396057),(1173,1094498968359362743),(1174,68727597850734),(1175,9335137999113586016450),(1176,127007620407462),(1177,391845605254864921),(1178,68723839270941),(1179,1053922586415644778),(1180,66524816048184),(1181,549504033309442113),(1182,132506990739649),(1183,1040432681273516046),(1184,1121528813870252208),(1185,869298094524833945),(1186,2080587793),(1187,32437673631766),(1188,4464621029226963206169),(1189,70376932425775),(1190,576527830633791591),(1191,139103993348301),(1192,9335174031210079281335),(1193,129207784259723),(1194,1121530463808970968),(1195,4353827965996116664345),(1196,2080555025),(1197,1139516821147631786),(1198,136904701575351),(1199,128108608635078),(1200,396364600662482975),(1201,47832447049754),(1202,8966176068551893532811),(1203,132506655146150),(1204,132506655146167),(1205,6973445789342178902124),(1206,70376865144905),(1207,106115221422225),(1208,616567892008640794358029500486),(1209,85217989877785),(1210,531481386784841750),(1211,70375254458385),(1212,121504625598552),(1213,9596821526),(1214,1121502422705299632),(1215,576529478290440221),(1216,119303521927233),(1217,15503999174),(1218,1094503917638443208),(1219,127005875183766),(1220,12282175623),(1221,1139516820946133145),(1222,869297544769020057),(1223,123314123386402266510065730),(1224,576529479699906619),(1225,10201538649),(1226,16644243545),(1227,106115557187614),(1228,9187577559523492823249),(1229,20771215915288153484462596383238602758),(1230,562982392370028573),(1231,531481386784841810),(1232,1094490721619607746),(1233,576527829895536727),(1234,106114684551321),(1235,131956830978078),(1236,846779545692643467),(1237,121504625598544),(1238,1085497266327126161),(1239,576522881220706392),(1240,132504104698040),(1241,56630687957006),(1242,136904768421977),(1243,136905574113463),(1244,4353827965996116467737),(1245,139104530301141),(1246,544999334170386520),(1247,111607812849734),(1248,616559428347311871236395253830),(1249,119305602343004),(1250,100617193570454),(1251,8523413676186859257991),(1252,136904701657304),(1253,1121529913650503896),(1254,127558852821175),(1255,136904701657271),(1256,136905372663992),(1257,1044962122311205058),(1258,9335174031210750476482),(1259,1094478076094898330),(1260,869297544366366874),(1261,851278747542053002),(1262,1058462474289348802),(1263,3154370582),(1264,102816283967515),(1265,66524816048153),(1266,1040455770481934478),(1267,101167352135815),(1268,116560246309013),(1269,1139543212648358064),(1270,563014832325771329),(1271,436896997308817433),(1272,576527829895405623),(1273,657604719695413264),(1274,1094503914618151051),(1275,133605830836371),(1276,30238650343441),(1277,8633923006042299809963),(1278,68723839295536),(1279,1058449279075721355),(1280,1121529913046376658),(1281,576529479699906667),(1282,1058457522661277726),(1283,4353823445353052389407),(1284,70376932425835),(1285,1040455772226904199),(1286,576527830633791575),(1287,544988885588344857),(1288,123615875086320927760302090),(1289,1116992771736944750),(1290,1040432681274515591),(1291,8892393607397863071800),(1292,12507189738243388162054),(1293,576527830633791543),(1294,75264524642039040540418108),(1296,111607812849678),(1297,1139540462862344379),(1298,47832447049742),(1299,47832447049745),(1300,576525630872313915),(1301,103911969529912),(1302,66498779238544706291056793),(1303,10133692442),(1304,1139544860908806301),(1305,70376932425841),(1306,7158129430351393734795),(1307,132506722107537),(1308,133049162055739),(1309,66498373094883523647758358),(1310,576525631207882859),(1311,576529479901274222),(1312,101713416036400),(1313,576525631207882811),(1314,15704383574),(1315,14564253847),(1316,139104932790485),(1317,47830836387854),(1318,576527830231138391),(1319,132506990731457),(1320,9335151511563212128460),(1321,1094477525197996179),(1322,896281202939060246),(1323,85217990074399),(1324,9187564043226314244290),(1325,9335169527061703000269),(1326,9335169527061367455961),(1327,1085494518957547718),(1328,132506990485703),(1329,132506990485680),(1330,1085495067505336465),(1331,136904768684185),(1332,8966180598543021457582),(1333,138554573152451),(1334,130307833028746),(1335,10133692430),(1336,1094477526137757862),(1337,9335137998015349522633),(1338,8633995072433034772634),(1339,576529478290374685),(1340,101713416036412),(1341,121509458231453),(1342,1085473625417711761),(1343,138554573168861),(1344,9298240006267967611082),(1345,70376328274012),(1346,8929061901822569136274),(1347,119305602342992),(1348,75260355164468024661516348),(1349,10402127886),(1350,6715317436811363737614),(1351,1099011912359174291),(1352,1044962122311344322),(1353,1121523865061171353),(1354,1121502421899804825),(1355,136904701575321),(1356,1121515617918664857),(1357,1089974476467519658),(1358,76473598085222827482857642),(1359,9335169527061636006076),(1360,616566985867709923647262564411),(1361,1117019160016011374),(1362,73449401725068866288173190),(1363,101167351095335),(1364,8634067133876504051850),(1365,139104932995265),(1366,76473745668182069678317762),(1367,72846340916443688849703106),(1368,4353949547791886106646),(1369,136904768684225),(1370,76473745654662473696542925),(1371,138554908754137),(1372,9298280542513307263160),(1373,486447590205251631),(1374,5030513005691547555113410560327776),(1375,116009685147786),(1376,1058449279075696779),(1377,128655075172406),(1378,846779546028163211),(1379,770176012641493006),(1380,9150404786069051392087),(1381,563003285641371677),(1382,9150404751430072582169),(1383,1058448728716075162),(1384,7158165463547868733606),(1385,8634116660276386717862),(1386,576514084456497177),(1387,837769594638655542),(1388,6457126115808912089148),(1389,3154370586),(1390,576522879072960559),(1391,123615100291544634567647238),(1392,1080911193931391023),(1393,117269494144196338226946082),(1394,122105197422654854925770786),(1395,576523981604839483),(1396,139100771664029),(1397,106113610752145),(1398,990907380298670097),(1399,133605831155925),(1400,792729752825897095),(1401,1094478076094660755),(1402,1085463728873414798),(1403,1058449279075868826),(1404,562985691509022737),(1405,1094503917571219669),(1406,8633913992245169733770),(1407,1085463728604979342),(1408,76472675500278829288685715),(1409,127558852821167),(1410,14564253839),(1411,8966176092743431454914),(1412,73450582312183234219262006),(1413,127005405601962),(1414,103366643761299),(1415,68725987049560),(1416,824257146489102432),(1417,4353868498392762802201),(1418,752161614132011022),(1419,8596714223584733315110),(1420,69823804902845401987997718),(1421,114912589840528),(1422,576496490458308633),(1423,873796744135131270),(1424,8966135548799832473746),(1425,2028404386888390116771249403281414),(1426,8929066404873044705419),(1427,563012080190840849),(1428,1040432681274695830),(1429,752166012648308758),(1430,1053944573828915243),(1431,8670987639222433071242),(1432,1040450824424702118),(1433,74960485185556819997106224),(1434,6862837375892594237487),(1435,4501487472134567903279),(1436,127008760782983),(1437,752161614064861198),(1438,4169459592354651783182),(1439,9335174027362258616537),(1440,1139543209829425336),(1441,5755960659033046081584),(1442,3732416490002581859377729702846506),(1443,563016478237327389),(1444,1121528813870399654),(1445,36876591452328371157786674),(1446,1121528814205796553),(1447,9335174031210683580598),(1448,129207784546474),(1449,702630267856855126),(1450,4058747620309873319953),(1451,5111711970866040685487522242003084),(1452,9664061455),(1453,396364601467789343),(1454,1080966175620202523),(1455,432393948578234423),(1456,131953609867318),(1457,136905574121649),(1458,702630265709068318),(1459,1135039063265132714),(1460,105557411618831),(1461,7158183480145401471146),(1462,1139547061408858300),(1463,824256600088977543),(1464,1135043461848514738),(1465,7158178970498392998043),(1466,70375254491153),(1467,127008760971398),(1468,1094503917571063974),(1469,126456722677824),(1470,1094503917638443174),(1471,12416573610),(1472,127008760971335),(1473,576527279267176465),(1474,101716571013262),(1475,508967235730153486),(1476,103910358917168),(1477,1139543212648366256),(1478,8929070911221920907410),(1479,1139547611231781052),(1480,53198639723788536736989320),(1482,1058470170803527855),(1483,129205167136943),(1484,136902151110816),(1485,8375371309099063795754),(1486,68725986951197),(1487,1139544862251368636),(1488,1040455770549117063),(1489,96768768483463),(1490,9298023807093816131738),(1491,96218677125255),(1492,96768768532615),(1493,8523269561548874842287),(1494,8657575966),(1495,1139540461520175292),(1496,136905573728423),(1497,1135044011536875687),(1498,117112015749264),(1499,53330676482096),(1500,1121523315305423032),(1501,128655344214191),(1502,134705611301043),(1503,1139516821147680944),(1504,67626475389008),(1505,136905574121665),(1506,66526963753040),(1507,1121528814205984944),(1508,1139532212565377168),(1509,549504033108009025),(1510,1139547607875936432),(1511,106115154436256),(1513,72845935070059668730036400),(1514,36574359983911165934362662),(1515,53332286881817),(1516,1053925882802675799),(1517,1089954680358510679),(1518,96768768655499),(1519,1089973376754573478),(1520,6494042126903478927446),(1521,129208119345182),(1522,129200267509790),(1523,15637799054),(1524,1135044011470176432),(1525,4353895525489225965590),(1526,127555698098265),(1527,128658095595687),(1528,58639839069350577686372486),(1529,4501298320399858393117),(1530,4722897968102908583963),(1531,14564303000),(1532,4612235521359776063548),(1533,68727396507755),(1534,66526963761232),(1535,8892393607397393309752),(1536,62126769504303),(1538,576523981604872279),(1539,9150688559029829476539),(1540,73146875099735434166681735),(1541,4612235521359776063517),(1542,101713214709789),(1543,130306155282576),(1544,702640713217220636),(1545,1053944579198673062),(1546,96768768458791),(1547,96768767614991),(1548,1135033558256771143),(1549,101167351849095),(1550,7584022558),(1551,1089973376754573489),(1552,8707921672960638042283),(1553,1062978719843827886),(1554,79172421288017),(1555,1135040155125456982),(1556,96768767647783),(1557,626454485184778473095643725880),(1558,7158165463547868733578),(1559,100617126535307),(1560,1139544859566686396),(1561,130302598029450),(1562,76171514204269011489194167),(1563,76171514204273959291519159),(1564,846779546229465235),(1565,9335137998014611202235),(1566,8892389116999019921579),(1567,68725718106141),(1568,66526426882078),(1569,100617126535338),(1570,136902151209135),(1571,8670843516337842946223),(1572,123615100178952994481725446),(1573,68727060832285),(1574,1012654900665982928595003260938),(1575,133056142172327),(1576,102816283967627),(1577,56524071293057988377526302),(1578,132503433502890),(1579,788223404419457159),(1580,1094478076094898346),(1581,1094477526137757831),(1583,79172421222430),(1584,13087424542),(1585,65288783485251954930679943),(1586,869292045667369112),(1587,1121524414548639938),(1588,9187451427393683931302),(1589,824254950485901447),(1590,1049434931854622862),(1591,5755960680475670544414),(1592,842270998262898835),(1593,842274297670353043),(1594,846779546565165203),(1595,8670987630975357599883),(1596,648580472037040158),(1597,101167352135855),(1598,1040432681274720431),(1599,127005942538390),(1600,127008761110662),(1601,977369639960068230),(1602,75262753561001015309910150),(1603,11677851678),(1604,1058472918978617519),(1605,1058470166910853254),(1606,576527279267217495),(1607,127001982623774),(1608,1135044011537268920),(1609,1135044011537260737),(1610,495421800352890911),(1611,101167352111254),(1612,100617059246230),(1613,1085473624813813895),(1614,9335137996364001443984),(1615,128658296397871),(1616,4243237584543737667631),(1617,4058499894839288782865),(1618,1139547611097211064),(1619,1139547611231748280),(1622,128655343706227),(1623,1089997561647743031),(1624,100065758928919),(1625,517946396499173398),(1626,66526963794000),(1627,517946396499173414),(1628,1094499511604994134),(1629,102264782405655),(1631,9150620988537844391975),(1632,463918595341410335),(1633,4353823445353052291103),(1636,101167351906439),(1637,138554573168781),(1638,136904701575361),(1639,26391433494559),(1640,6442901527),(1641,47832447180831),(1643,16241319991),(1644,117570471193471488694116358),(1645,4464648029931456340016),(1646,96768768458887),(1647,47282154250255),(1648,702630267118428216),(1649,576527277119463477),(1651,8928800661154585960534),(1652,123315045737123898500644930),(1653,837770698042949747),(1654,576527830432489579),(1655,8929174477518729814162),(1656,842258352268427350),(1657,18278953995426495997129024461552828450),(1658,5771747343),(1659,576529479699931243),(1660,5111766421789473534080001719844924),(1661,6899789433930282745942),(1663,129205234262155),(1664,126451287154774),(1665,76473745663677919288377497),(1666,1117021915438833750),(1670,1121530463808970936),(1671,127008761061542),(1672,9150449851749722759228),(1673,16107036758),(1674,1121529913650503855),(1678,702608824829468699),(1680,1121523314500059289),(1681,9187564028380759654553),(1682,9335174030111305908377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082628,get4 s2082628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x290a14dc201091d 0x2b4215dc72f0a0a 0x123e100842582f6 0x1cb401f829b0e0e) (w 0x2e4e5318bae943f 0xfa50fca1f0489 0x28bc12c4bd184f6 0x317643485729807)) (q (w 0xc0a654c2010e59 0x13dc40484e110de 0x32f60bd8bde9957 0x1ea2662c5050e5d) (w 0x1c942c38279132a 0x3843e44cc7807e 0x2a8e2c38aa299ab 0x339625086dd0a8a))) (q (q (w 0x1aac50f8cc70de5 0xeb42d68020998f 0xb8c13682b30b3e 0x1a4c3938bcb05ca) (w 0x161c01f823b0dba 0x338c41b402188ea 0x150c22e84270bce 0x1ca43d280211546)) (q (w 0x8ec36e86930e4e 0x11d4398803f0b0e 0x1cbc2a182628043 0x2eac3df84291a0a) (w 0x1b7438384a50042 0x152401f86ab0e4a 0xeb667287248043 0x221a22eca290e55)))) (q (q (q (w 0x7fc30882e50a3a 0x1c1c5d581e908ba 0x128439885870dba 0x1cac1d6803f0e56) (w 0x1c943798cc70042 0x863558a1f048a 0x2f2a1d6c8ab03c1 0x66c653445d894a)) (q (w 0x21a42a1845c8a3b 0x1ca436e851d0e5e 0x10cc199841088bb 0x7922d6c809194e) (w 0x22ec61645e782f6 0x2b423dfc5e70e0e 0x10b441bc4f71762 0xfc383845d0f7e))) (q (q (w 0x34545ef445d97a2 0x1c945e8845d0312 0x2b9c397445d807e 0x128436e851d0f7f) (w 0x32f401f4ae78e52 0xfc3838ae7106e 0x20240ff843c906f 0x20dc0c48bab17be)) (q (w 0x8422e872b17a2 0xfc38386ab143e 0x91437987250b0e 0x10f60cf89cc8043) (w 0x11762168c211181 0x1bcc41bcb890e49 0x15941fc8cb4939b 0x66c3de8373139a))))) (q (q (q (q (w 0x7a412284910e4a 0x18440f889cc943f 0x231c27d83110702 0x298c5d782d30822) (w 0x1cc43838a1f00fa 0x8412284910de6 0x124401081c708ba 0x10445a1445d848a)) (q (w 0x124453449cd8e0e 0x29a62c3894a943f 0x1cbc28285430e4a 0x71c36e845d143e) (w 0x1bcc12280210e62 0x20de0f9883688bb 0xb8c1478cf503a5 0x1e940f98bcb0b0e))) (q (q (w 0x1c9439686dd094e 0x287e22e80210de6 0x15942b184950389 0xabc15a86570822) (w 0x1c1c0c1832905c6 0x10a40f985870dba 0x287c15d872d007e 0x1b7422e872d094e)) (q (w 0x91437987250b0e 0x1c920e2c7310042 0x12b436e85451546 0x151413142bb8e56) (w 0x10d2131c4ad0dba 0xca655d8479068e 0x336c14482b319e5 0x8ec349872704c6)))) (q (q (q (w 0x6ac25687310e4a 0x98e01f84390dba 0x130c227848b11dd 0x131a22ec4650306) (w 0x1b72477c4630706 0x98c0f4803f08ba 0x33ca131c2bb0e56 0xacc0f981ab095a)) (q (w 0x161c21c8add0562 0x1b7401f823b0e5a 0xaec13187270d26 0x1c9437981c50e56) (w 0x236c5c741c58042 0x1b743df84910b0e 0x1aba131c7290b0e 0x298c30882b38702))) (q (q (w 0x98c0f481f100fa 0x1ca425887070922 0x1c1c13d85ac84c7 0xad432b8c5d0577) (w 0x12c401f82e3055e 0x32aa50fc6dd0a8a 0x17b421a4aa394f2 0x2aec23c8595068e)) (q (w 0x1cbc2118b37042e 0x152434987271546 0x6ac2a284b1096a 0x287c0f581e90dba) (w 0x1cbc2118328868f 0x195c2ca82bb0bda 0xd1c15782b50562 0x15140d58a1f03d6)))))) (q (q (q (q (q (w 0x12c4131872b0b86 0x1b7434987270e52 0x12d42a48587007e 0x14dc3c4848684c7) (w 0xaee469827b034a 0xaea194c9ab0ac9 0x1ef45c58aad09fa 0x118425987070922)) (q (w 0x117215dc03f04c6 0xfc36e82e303d2 0x10bc4e743478e56 0x10d615a86570b4e) (w 0x98c15d8347055e 0xfc39285870dba 0x98c41b872c84c7 0x91401086f3038a))) (q (q (w 0x195c2d687be8577 0x1c1c13d8289056a 0xfc39285870dba 0x1cb40f984a70e52) (w 0xc9c229434784c6 0x119c0c1895d08bb 0x1b7401f8565139a 0x60c22e83e48b5b)) (q (w 0x14cc29b84fd1532 0x23822f6c27b0e0e 0x17b423383110822 0xad432b85ad092a) (w 0xfc36e870705c6 0xa22208c7250b0e 0x270c29b45ad83e6 0xaec20883468bdb)))) (q (q (q (w 0x714131872d03e6 0xaee01086f3048a 0x1efa1a3c1f31711 0xb8c15a86570b4e) (w 0x1cb40f984a70e52 0x104421a85ac8823 0xfc131872d068e 0xaec36e87250b0e)) (q (w 0x9143798021038a 0x71651683108043 0x9f423383e10a6d 0x98e11389f6848b) (w 0x130a15dc07703a5 0x13ac3334347882e 0x218c3a644118cc6 0x99c17044178f4e))) (q (q (w 0x169e38186d5086b 0x1d922d6c4ab0eb1 0x8823d3c5090a1e 0x9407d45bd8b7a) (w 0x162e0b7858a8f7f 0x22fa41bc3d512ed 0x1cc512486383e2 0x1fcc513868491a7)) (q (w 0x23861ea897707a2 0x54c4e6c0cb1931 0x6940b781ce93ef 0x40406582ab04b6) (w 0xb8c0a88153055e 0x2b4250fc1f1039f 0x287a516c007030e 0x2a8e0098a1f80e6))))) (q (q (q (q (w 0x236c4d4c1b11351 0x2b9e03981ce9577 0x2d0e342837b17f9 0x1a14551871f0849) (w 0x2aec3864aa387a2 0x2f460f4886d0f22 0x7a45e88ae70025 0xf4438086851546)) (q (w 0xf540b088e1106e 0x289460b8cc291c3 0x84c51582a89547 0x37c4b182490202) (w 0x182c30382670c02 0x30bc4f94ae78a12 0x29bc12d4bd1945a 0x186c2638195182f))) (q (q (w 0x2d6420f837306f2 0x2f463008bd10c0a 0x21b43c88abb13e5 0x63c60b4abb83d2) (w 0x2f4455d860516b2 0x21b4305860102c2 0x187c1e88ae71577 0x330a470c3d511c2)) (q (w 0x305e12f81e502de 0x20a2610c25f1155 0x1b46108073182e 0xf443f98685144a) (w 0x305e3d583d5106e 0xf5460b8b830e01 0x2b9c30f4c1791c2 0x238413c8ae7982e)))) (q (q (q (w 0x305e04187e891c3 0x99c616cacb0c99 0x2d1c3264cab87a2 0x197c67b8660968f) (w 0x81c0b78acb0f1a 0x28945518cc300da 0x25fc32383d1168e 0xf443d583d51956)) (q (w 0x32ae16c82a8968f 0x40415482af0b4d 0x37c1248213029e 0x2d1c36a868704ce) (w 0x1da22d3c7ab07aa 0x25ec0f24b479596 0x7fc655858b198f 0x31244c7841c8b17))) (q (q (w 0x1c74512896300fe 0x1b4c201869d0e92 0x2d1c1e583cf0ed2 0x5542d386650d0a) (w 0x25fa3a4c3d511c2 0x1c0c380865107a2 0x2d1e1e88c2c931f 0x30b6000859b0221)) (q (w 0x5c403c8cdb8166 0x54c0a786530c92 0x37c4bf8cc30492 0x1e61e88b4704ce) (w 0x1a1a0b8c3d118de 0xa1c0b886d519a6 0x1b4c6698684968f 0x1d240098b4718df))))))) (q (q (q (q (q (q (w 0x5541ea87ab131e 0x5ec0f3474991c2 0x1954672c1b10106 0x33ce3c8886d1596) (w 0xf446798ce50fa9 0x2b62672c79110da 0x1c3416381b10106 0x1e4467287690cca)) (q (w 0x96256cc86d07aa 0x21243314ce594de 0x2042598ce5044a 0x2b64323801307aa) (w 0x2b042fc4cf38a12 0x19fa560c98905b2 0x2b2c6794cfd836e 0x12b46024cf387a2))) (q (q (w 0x341e0db8ba49a0b 0x173a684c3d50835 0x2044b68d0b8d66 0xf5468483fd0802) (w 0x1c841e88ad90026 0x1a1c333869f0e96 0x2046724cf399e6 0x4c68bc2251a13)) (q (w 0x1d4c25889ec9a33 0x27b6071825b031a 0x1c346838d050eb5 0xf5468c876513da) (w 0x1a1456c801310da 0x27b60aa8cf30ed2 0x4c4f68d170f4d 0x554679868515b2)))) (q (q (q (w 0x4041128c0293db 0x404517868495b3 0x3466358875a9a2f 0xfd43a9842d0912) (w 0x47c3b2870d031a 0x345c12c825b054a 0x33cc34289ed15b2 0x263c436815507aa)) (q (w 0x5543a4c3d50e92 0x308455149ed91c2 0xa1c0b8864d0c96 0xf444bf86470a12) (w 0x1044292417184be 0x10464bf8cab044a 0x107c03d83771335 0x54406e80d90836))) (q (q (w 0x5c42088101029e 0x194c32d86490c8e 0x142412f83d512fe 0x5c61ea898f07a2) (w 0x92408082131955 0x142412f80df029e 0x164c03d81508823 0x104413c86d48c97)) (q (w 0x19920b8c1710d0e 0x5c43808769126a 0x5544f6841184be 0x229446e48e191c2) (w 0x295c3fb867901be 0x19e41ea86c70fea 0x327c0ea499b8dea 0x60c0db81f100e6))))) (q (q (q (q (w 0x95c3ec881302de 0xab413c898910da 0x12cc4fb801293db 0xd24fbc57300ea) (w 0x10c04880950642 0x54c06e80d90b22 0x27da048c59902a2 0x19e44f68b110fee)) (q (w 0x2dda190c6f50c26 0x4c39b87910312 0x134c21084b3095e 0x266c08d83208b33) (w 0x27de470874107aa 0x582551c7f51269 0x2a8c32c49f793ee 0x204a551c7410dea))) (q (q (w 0xab412c80e31a12 0x16642b94ad990da 0x2c4439e859989d6 0x2b64610c213044a) (w 0x1964606874107aa 0x300a64fc7410dea 0x30343a08c210202 0x196433c8aa3193e)) (q (w 0x1cfc3a089f702aa 0xf5447087f70dea 0x27de5f3801291c3 0x7360e68aa380da) (w 0x1b3a4c0c9810a69 0x24244c04c0388de 0x14dc2528c029213 0x16742ed49818896)))) (q (q (q (w 0x167605a83930222 0x14dc0e6c1cd05c5 0x1142ce8b5b0792 0xfec4c08a2512c6) (w 0x154a484c5731212 0xdec30345539512 0x181c0fd8c029513 0xbcc17b83c69843)) (q (w 0x59c0b1824c9a2f 0xe44088859b0002 0x345c1e28045003a 0x37c512896316b6) (w 0x2892000c5731302 0x14dc2b98981039a 0x648480010792 0x4a088cc2105c5))) (q (q (w 0x1b40b781cb03ca 0x2cc2de41cb83d2 0x72c17140b382ce 0x59e13080b3049a) (w 0x73600e8045050e 0x330c124816319b5 0x345c1e3801d039a 0xa1c022859d01be)) (q (w 0x14dc0888a2512c6 0x14ec20d83c90796 0x7360f881d282c7 0x1b340d98013124a) (w 0x27da2cdc1a50c0e 0x2d6c1e4853716b2 0x258c03680450b3a 0xa1c0b183fb144a)))))) (q (q (q (q (q (w 0x14f42cd81638a76 0xaa415780010ade 0x16760918287055a 0x58a2dec1f105c5) (w 0xbf454c41638246 0x136c2448b670bb2 0x166c08885330a6e 0x16740b186d10d9a)) (q (w 0x44629d853d0ade 0x18620b1c39b07ed 0x2d6400981b300ea 0x2426544841c8b37) (w 0x28943664925944a 0x24962cd89249303 0x444157854d0556 0xa1c00041118a7a))) (q (q (w 0x23840aa81110246 0x6cc3ba400187aa 0x14dc54b846f082e 0x52402a83f693ef) (w 0x14dc55b80f109ba 0x2d640098be70a66 0x23840aa8a2500da 0x23840aa859d055e)) (q (w 0x27da078c00107aa 0x27de2b9859d8896 0x415782ab01e2 0x23840aa83d50222) (w 0x9c55b40018236 0x214442085330a6e 0x23841ea85731086 0x26fc1fb40f18002)))) (q (q (q (w 0xdec1e4853509ba 0x1e7c5ac81cc8223 0x107c08882ad034a 0x19f408d837b062e) (w 0x14ec647867f0d06 0x1804078856f0a7a 0x23841ea82870002 0x6470828502aa)) (q (w 0x3c620f83bf02a5 0x145c3038a8900ea 0x73628b866d0223 0x60aa83d50002) (w 0x2d9a164c5a30591 0x14d429b84db08de 0x214651386208b47 0x436a868702aa))) (q (q (w 0x32c64b80128003 0x4040a8814f00e6 0x1d4450a85f8937f 0x26fa610c5130a1e) (w 0x1efc12d49bf84fa 0x27cc55d80e30792 0x9f443683d5137e 0x4be0aa8117025e)) (q (w 0x14cc077819504b5 0x26fe13e87bf8a6a 0x336e15580530291 0x11bc0f088e305c5) (w 0xabc14f81950336 0x14dc4c4800f19b6 0x140455b8309018e 0x21b40aa8225137e))))) (q (q (q (q (w 0x3bc4064d1b84fa 0x346c68fc25904ae 0x238413e83d5025e 0x1dd42b9412f8002) (w 0x11a40cd846f03c2 0x17d466d829f032a 0x143c06385371312 0x26fc3418501156e)) (q (w 0x9f44368225108a 0xf54097811b1a3e 0x6470800104fa 0x14d407d84f913d1) (w 0x100c06f864c825f 0xf2420d8775829e 0x336c517812e99b7 0x2fc1178101006e))) (q (q (w 0x346e4b187e899b7 0x336e05f810119b6 0x349e28b850f0da1 0x5841ea811f19b5) (w 0x1d6266dc8e10002 0xa9a694c53d0a76 0xb1c2a94d2b85b2 0x1dd44b1864d1a5b)) (q (w 0x1b3c60183468eeb 0x74c697c1e903e6 0x1b340d980130102 0x14f42b781a512c6) (w 0x34ce18b87789a63 0x139c1808d310ee9 0x34d623783469a63 0x1dd429d89630da1)))) (q (q (q (w 0xf5469583f31a62 0x44708cdb0202 0x336e01d80fa8eeb 0x12cc3ae81b30d75) (w 0x258c36a46bb8956 0x1dd608087751a63 0x258c69bc9350c99 0x1dd412f8d310202)) (q (w 0x4b23bac0010202 0x9c420412d858e 0x124c3404d319086 0x14d41e48a99135e) (w 0xa94244848709b6 0x1e7a69cc67f0cea 0x139c2108d2b0ef2 0x19fc33e83171a72))) (q (q (w 0x34c4096853d191e 0x40428c82870996 0x1a1c3238c3f0ce6 0x14ec2a9412d8a2e) (w 0xfd41f9812d0d06 0x191c1638c3f07aa 0x19b4606812d8d0e 0x23843ba86870c8e)) (q (w 0x6c432a47758002 0x30364e185348ef3 0x6c432a81ff19b9 0x1b404080131a73) (w 0x154c15782ab144a 0x277c0094d3b9a5a 0x34fe0d98ba49a7b 0x350651280810026)))))))) (q (q (q (q (q (q (q (w 0x6f26a1c53d0cbe 0x2f9c239805f13ba 0xfdc17e82d90556 0x14d429b84f909ba) (w 0x28944e1806d1956 0x1ec03f8c2c93bb 0x8bc05581531a8b 0x194c06f82871956)) (q (w 0x34b669689630c92 0x14f429d8d410eb1 0xaaa4eec9dd1a5a 0x20400982d91a72) (w 0x32ac1148a2500da 0x5bc22a865c9a73 0x93418983170842 0x2d410e808d09ae))) (q (q (w 0x198c0a781531a8a 0x37c28b82871a72 0x315a046c6490ca6 0x350c046421d8366) (w 0x1dd41ea89dd0806 0x236470800102c2 0x193416384030aa5 0x4c0d98ba68aa7)) (q (w 0x137c2f249dd8102 0x2a6419d83f709ba 0x27740a980cb025e 0x8a43f48007006e) (w 0x14f43668cab1a0e 0xf542a9853b0da2 0x5843ba88e1011a 0x145c503408d8002)))) (q (q (q (w 0x34dc62bc2130bcb 0x4046825f1956 0x2874420408d8eea 0x191c1638573100e) (w 0x14da69bc3d50a2e 0x35061888d3988e6 0xfdc19d8d439532 0x1a0226ec4f909ba)) (q (w 0x14cc1e4846f135e 0x19d465584dd0a6a 0x14ec341853d0cfe 0x447083d51a6e) (w 0x2d9226ec08d0eea 0x23400084dd04be 0x2d96201864689bb 0x2345b284dd0cd9))) (q (q (w 0x1aec5d2408d8002 0x145c26ec3d50ae6 0x35260ff8ba29a8f 0x1d9c1148ba30fa9) (w 0x6c40ff875d0a82 0x334c0094d4b8366 0xb641558d4b1a9b 0xf3c1e24d4b9956)) (q (w 0x352c0b04315862a 0x1dd404686d51a8e 0x23604686870002 0x2eca3bac94b0025) (w 0x32c12c825b044a 0x353e080827d029e 0x316c2598c210ae5 0x47c62985f50026))))) (q (q (q (q (w 0x9f443683d51a9e 0x21b43c8877898a7 0x353e1128caa8ef3 0x35463a88a1d0ebd) (w 0xee4007803718c5 0x21b429a85010612 0x143c3ba4c6384fa 0xb1c15586630ef2)) (q (w 0x197a3bcc3d5055e 0x354e32a84ab1a0e 0x20c0d88bb303cd 0x3bc59485f69aab) (w 0x1e446aa8c63095e 0x9f443684b30026 0x143c17c8d509aaf 0x35466ab85730a26))) (q (q (w 0x12cc6a987910025 0x355432a4d5390da 0x355e13e886d0f22 0x35660b7804b03ad) (w 0x37406c825b185a 0x2040a981510196 0x19246a98d570026 0x35442018b650ca6)) (q (w 0xf54143877902c2 0x314c6558d4f04fa 0x8944c485f88ef3 0x17d2629c27d10da) (w 0x354606580e3029e 0x40408f8c5304b2 0x1de429d827d10da 0x353c560875898a7)))) (q (q (q (w 0x1de429e853b18a6 0x318a3bcc27d10da 0x26243ea4ac19386 0x9f4436811f18a7) (w 0x27443b14d538ef2 0x107420d83790792 0x1d9c28784dc9aaf 0x2343bc8d531a9e)) (q (w 0x314a26ec8e10002 0x13742a0875d1a0e 0x1de46a98d4f0ece 0x4046827d10da) (w 0x289c35f400191c2 0x2360aa86710c16 0x2da40a944dd82c2 0x1712629c6710026))) (q (q (w 0x1fc6a9c3750796 0x107420d81050206 0x1bdc18a814f02a6 0x194420186ef0d1e) (w 0x40e33880df0e06 0x40a6adc46f0df9 0xf5435f87e5011a 0x9f468f408d8002)) (q (w 0x1bec5fd8d5a9a3f 0x14dc4c487d70bba 0x1c0c4df8ab711aa 0x89440c827d10da) (w 0x404688e11a3e 0x3641bb8d528003 0x314c20e841b01ba 0x89456080411aaa)))))) (q (q (q (q (q (w 0x9f4377868f0dee 0x55432884030ce2 0x32c493408d8e06 0x234560c2591956) (w 0x2360aa867104fa 0x184a629c8d30d59 0x1b1c33c8d1f944e 0x118410088829aa7)) (q (w 0x1284254873b0e6e 0x46a94d5b8e72 0x131c04d8af49abb 0x1ce423082070366) (w 0x129425587370e76 0x4c28b8573095e 0x2e9c3db4af599a6 0x1cf43858ba5023e))) (q (q (w 0x14f439c81b30a76 0x6cc6958d5f8e82 0x14f439c8cd30026 0x35740aa867915ea) (w 0x1d0447083d50d8e 0x38c3ec4d5d8002 0x21b44f68259022e 0x2adc47d8ad093db)) (q (w 0x287c00989bf02f6 0xf5433c89ed044a 0x9f4000870b0dea 0x184c0b08d5d11c2) (w 0x143c4a549bf8002 0x1f624f6c2250e7a 0x27b400987911aaa 0x27b613e886d044a)))) (q (q (q (w 0x19e413e83d51582 0x316c3ec4ac182aa 0x2c4456c873d023e 0x26fc33c8ac10a76) (w 0x9f443680010e82 0x252a000cd5d11c2 0x782470c0130222 0x214436a49bf853e)) (q (w 0x18042bc8b7490a3 0x106a56cc68716ca 0xf4430f4d558fe6 0x1eca6aecb750836) (w 0x1eca6b0c6651822 0x3584201876902ea 0x270c5494d619aba 0x2424512806d17ce))) (q (q (w 0x289c2ff490982b6 0x100c4284d638c9a 0x55c47089091ac6 0x82c69a48e182b6) (w 0x358e0f483469213 0x322a6b2c8d30c41 0xd1c64d81e30602 0x208c5f4846f0366)) (q (w 0x1b543b18d650026 0x56c47085790b06 0x2dd430048238506 0x19fc676868091c3) (w 0x55c4118ad89acb 0xf346b0482382b6 0x56c0ab882315b3 0xdec1bc861a9047))))) (q (q (q (q (w 0x19345448a769acf 0x2a4a53bcb59144a 0x106c6b383c908de 0xf242d14d69883a) (w 0x197c331841f0366 0x4c6b484031822 0x159c29e853b14ee 0x27822d1c8510506)) (q (w 0x166e51289630b36 0x19324f0c5671ad1 0x214429e84030b36 0x56c0ab85a313c2) (w 0x2d94470459b9046 0x56c0ab859b0d0e 0x35822cdc8230ace 0x55c411859b0ace))) (q (q (w 0x56c6b4459b82b6 0x17440a945a38af2 0x33a42378661094a 0x194c1e483cf1526) (w 0x107c20186490cb6 0x100c2ff8c1100ea 0x56c0ab85790b46 0x4c3fe87de8b47)) (q (w 0x12bc25986bb0eaa 0x54c1de836e8ba3 0x30dc3b146bb883e 0x1d42e886bb0b06) (w 0x8942d1862102ea 0x2a4a2d1c27502b6 0x96412b80ef032a 0x42cd82750b46)))) (q (q (q (w 0x1cc43380128b47 0x168c56c45d180da 0x168e000815b02ae 0x15e4105837f0d01) (w 0x2d9430082e90d0e 0x55c2d18687132e 0x42cd827502b6 0x31140fe89be86ff)) (q (w 0x347c36345a382f6 0x208e29e87388ffb 0x40ad837f1aa5 0x1d04588894a90a3) (w 0x1ab4112873d0a1e 0x242439d45a38b46 0x1d0438585a30aee 0xf342cc873e8b47))) (q (q (w 0x2c4410982750b46 0x89439e850f0e82 0x9d42e88ce48b33 0x184c33c88510b32) (w 0x6000815b06fe 0x7c40e98a250b39 0x17b21bfc1a500e6 0x168e036859d97ce)) (q (w 0x114a2e8ca2513ed 0x4442e845ed88d2 0xfe41bf80130b46 0x44429e89248223) (w 0x2d64009411187f2 0x181c512806d0b3a 0x1882088c11107f2 0xfe426e811116ea))))))) (q (q (q (q (q (q (w 0x4e409982ab07aa 0x922088c00102c2 0x1da406f837f84ce 0x13763d587030daa) (w 0x34ea088c11115cd 0x145c0818d2d0452 0x154c35f410382aa 0x24da081c1550206)) (q (w 0x7fc0d881b319ba 0x54c03682d90556 0x167606f853d0452 0x14f42ce8d3f0eb1) (w 0x16761f58d4d0a76 0x7a40f98bd30d9d 0x4bc0e983af0ee2 0x6940d980cb0026))) (q (q (w 0xdc4ee8ba502a6 0x8a468387e9000e 0x167435f86d10d9a 0x40c2b7853d0a76) (w 0x5541f583d507f2 0x351a081c0010222 0xfac08186d51a96 0x40e000811102aa)) (q (w 0x16760d98a090eb5 0x4440aa83eb0b15 0x37c00081030f56 0x4a2c5c0df1a7a) (w 0x263c14380790b4e 0x1b4a03cc7ab07aa 0x40c26e80790b16 0x40e109811102aa)))) (q (q (q (w 0x103453d8a991a71 0x932088c67502c2 0xf2456544dd8a2e 0x1374065812f0b17) (w 0x17d43cf803702e6 0x19f41148ba51a0e 0x14ec647867f0d06 0x4b43238d370a7a)) (q (w 0xfe4143811102aa 0x19c434382130002 0x1a1201bc1030cda 0x40c01b8111991a) (w 0xde1ea800107f2 0x40e09c81330551 0xf5429a83c912f1 0x40c1f582a91226))) (q (q (w 0x4a096c001006e 0x37c29d89df0b3a 0xf5403c86d30eca 0x2d1c00940798f56) (w 0x1eac03c87690b4e 0x5841ea812d131e 0xaa448984e5055a 0xdc08183e707d6)) (q (w 0x225c5fc40798002 0x19c4336853b1a6e 0x139403c86830d0e 0xfac15482af1226) (w 0xfe401b810307ce 0x14f436a40378002 0x4b6142803680f3 0x40e08183eb1955))))) (q (q (q (q (w 0xf541fc8a071aa9 0x84c3d5825f0002 0x442096c037025a 0x40c09683f9050a) (w 0xde1ea8001006e 0x3032096c3b50a01 0x4b41ea83f904fa 0x20da097c001006e)) (q (w 0x26a44f9870d07a2 0x287c30f44dd8f22 0x20dc55d459d87a2 0x168e0aa803707aa) (w 0x168c1e8859d0e01 0x55426e801307aa 0x9e400080370272 0x137601b8223025e))) (q (q (w 0xdc1ea87790119 0xf541fc8d5702c2 0x426e803704fa 0x13743a48160806f) (w 0xdc26e8411006e 0x44201bc0010206 0xdc1ea83f9025e 0xde00081030002)) (q (w 0x4b456c82750f7d 0x166c000815702b6 0x203456c408d806e 0x23412c825701de) (w 0x55c0ad859b04ea 0x356c4f84037806e 0x314c0d987390a7a 0x55409982ab0c26)))) (q (q (q (w 0x19e41ea87410272 0x1ab2046c001006e 0x58457a8d5f19a6 0x23401b867907aa) (w 0x4c0c38812811b 0x4cc50f825b0556 0x58430980ef0272 0x4b413e8ac10a6a)) (q (w 0x23436382231622 0x1bd41ea86790e82 0x266a046c001006e 0x4cc1904111806e) (w 0xfac64f412d82aa 0x1fdc39f8111025a 0xf5433c8741011a 0x40818001006e))) (q (q (w 0x40e2cc8d52811b 0x1b1a088c5770e75 0x19e403a812d944a 0x40c15482e719ca) (w 0x56c30983eb00ea 0x401b8679011a 0x145c28986ca8003 0x236132891e806f)) (q (w 0x14cc1d7833307c9 0x29ac188412f8a6a 0x1b3a099c46f08e6 0x1b45254139916e) (w 0xc86660874e85cf 0x10464568acd0c55 0x137645688ed0c5d 0x166665880d50c49)))))) (q (q (q (q (q (w 0x75a1ddc3bb09a9 0x1340258cc102f2 0x5442e78c2d0b66 0x107c1fd83ff06ee) (w 0x20406e80d90836 0x277a026c9df0966 0x166e343817981a6 0x7922cec1ff0bcd)) (q (w 0x1a22d1c17b138a 0x3140de8149092a 0x10cc2b2822f0012 0x27a405d80fa80d3) (w 0x23e440484fd045e 0x3ea2d3c03b050a 0x1b3a2d9c03b050a 0x1e4c26345d183e6))) (q (q (w 0x1ab625888bc8bcf 0xaaa3a4c25f0eed 0x218c3004779958e 0x1d240e748138d0a) (w 0x12443ad474983e2 0x124430c48378ec2 0xf4444348518c36 0x22b6133879a912f)) (q (w 0xaa245ec27904b1 0x103c167811b00d2 0x2022034c16115d2 0x2d6c36748b99172) (w 0x170c270838d1172 0x3cc299846908de 0x55427b85a70792 0x240de8b0c81e7)))) (q (q (q (w 0x30c1fb48e1845e 0x126c117835111db 0x157647082a10aba 0x244e2fc86b10bed) (w 0x2c00687131306 0x169c54c800705f6 0x3cc217855d092e 0xdba079c00102aa)) (q (w 0x2041bc85f7062e 0x2c00689830bf6 0x2a64180800705f6 0x3cc24884950b4e) (w 0x400984b302aa 0x13841808a9881e7 0x243c1f3840b0b4e 0xde45e0492589ee))) (q (q (w 0xc844cdc573131f 0x349c009842f1306 0xcdc3c484c10676 0x1fc42af83f70a52) (w 0xf841ef89171532 0x47406185a70792 0x24941178005001a 0x1a4259815501e6)) (q (w 0xa9a079c0010026 0x334c367432193f6 0x29e42378532924b 0xabc2ac8add124a) (w 0x28a4dfc0130642 0x1f8c01483850336 0xa1401d85b30a6e 0x2a640038d1a8b67))))) (q (q (q (q (w 0x158c27e80c90b66 0x4041f5811d1866 0x16ce24a82a91022 0x16cc1578add1249) (w 0x1a40aa89bf0922 0x16ce07980010026 0x1f8e2b283eb0551 0x2776237820d0985)) (q (w 0x24961578add124a 0x1a407985b30fc6 0x1afa079c0010026 0x3cc2d9cb69144a) (w 0x334c36340f38026 0x3ce00980f313c3 0xf244fbc7a90d01 0xf2c20087dc9413))) (q (q (w 0xbe413082c5079e 0xde43cd82e3083e 0x19a41c5868103e6 0x1a023eec67b0ce6) (w 0x29de1c58a1f95ba 0x1f743234abb855e 0x19e4338866d0fbb 0x4034815501e6)) (q (w 0x125454c40f38026 0x2b366b3841e9583 0x1f215dc1f10575 0x34944ee4ae786e6) (w 0x160c37886fd15eb 0x2bd439d4b0d8b0e 0x2c3438586f50b0a 0x40798069168f)))) (q (q (q (w 0x2f4e1fc8d5c81e7 0x2fe630f82670c0d 0xfdc02f847f0379 0x158c15485650b9a) (w 0x2ba420782cf0236 0x30de1bc86ce981b 0x263c34089630d9d 0x1b3a564c3d11592)) (q (w 0x314e15784351336 0x1a02564c1011591 0x1e6e133879b140e 0x19b436780811679) (w 0xaa40d282130f36 0xf445648c530556 0x281e3d58c6f0f37 0x23fa564cc6f0025))) (q (q (w 0xfda47fc3d107d6 0x25e42e6c5630b9a 0x25e615581bd00be 0xf443d5826711fe) (w 0x2a2c33648ff8642 0x23fc336808112f2 0x23fe1e880130642 0x106c1ba83fd1a15)) (q (w 0xbfc4d04979883e 0x11c423285c309c2 0x2cf61b984f29343 0x204629c96d12f1) (w 0x1a2c360866d0c9a 0x23fc15784350d92 0x281c2488ac907a2 0x281e60680130966))))))))) (q (q (q (q (q (q (q (q (w 0xbe417183f91215 0x12cc3cd876103e6 0x2cf4262479b8f56 0x1e6c63783d1041a) (w 0x19c23cdc013140e 0x16ce009879b0b66 0x16cc3cdc9e10cf1 0x3cc4188c0d02c2)) (q (w 0x29b2079c0130002 0xfdc2d9c05f08fe 0x158c219856511aa 0x2ba420782cf0236) (w 0x19fc51e86829217 0x29b60408a8a940f 0x204564c1f3039d 0x102c46a83f695d3))) (q (q (w 0x6dc02f849b173e 0x8944c48ae90bf6 0x21b453682ab0552 0x11cc31448d584fa) (w 0x18a654c85370a6a 0x1a0445c8a07092a 0x281e13e88d50cea 0x235434088b90d05)) (q (w 0x235613e8a070a1e 0x25a400589130e25 0x894217898915ea 0x21b446a84910642) (w 0x244e00984b304fa 0x9f448985590f7d 0x244e13e8d428f7f 0x15044ef83bb0835)))) (q (q (q (w 0x120c61085f9126e 0xc04003800b18c2 0xed427482131226 0x1f8c1fc83e90816) (w 0x21b42b28561171e 0xcfc24343bb84fa 0x1acc2f5845e8fc7 0x1d3c1bb83170846)) (q (w 0x1d5c21789cf0d76 0x1c543a286990a32 0x1f8c287845f8ebe 0xa7c3af89890bf6) (w 0x19840408ce5044a 0x17ae13e886d0d02 0xeec1578add13ba 0x9f4436890b0f7e))) (q (q (w 0x1aea3dfc0130966 0x3322489c6fd06f2 0x244a4e7c27d01c6 0x19c45b486f115ea) (w 0x1efe00984b30f7e 0x9f457a8ac90e75 0x1bd404089138e16 0x242c0b087bf0cf2)) (q (w 0x4c079827d10da 0x242c0b08b470002 0x3cc13e886d0002 0x281e69284c28f7f) (w 0x60427f8309001d 0x354412c825b044a 0x4041f5811f0ac6 0x2ba42fd44ff90da))))) (q (q (q (q (w 0x2d1e54f81b70bea 0x30863f883830145 0x1734106805300b2 0x12440de800b00be) (w 0x2db401d8989168e 0x13fc15582a9044a 0x17d227fc86d0026 0x9644f380cb13be)) (q (w 0x19f2655c11f0542 0xf440c18cc192ea 0x32c68486851006 0x33261128a7104b2) (w 0x17e42fb86b1126d 0x1d4c35888369a17 0x25e433048378eca 0x25e634c87450e2a))) (q (q (w 0x20dc1e8896d0bce 0x19fa2f3c08115d2 0x20de341867d0d62 0x34643a945e78bce) (w 0x2b244bc4d198eca 0x130c68c83d112da 0x179e41b80810bce 0xcfe17e833f001d)) (q (w 0x65421685e70912 0x96c4c4818f0306 0x25d22f3c29f10da 0x1a1433e897987a2) (w 0x1e9c2178c8113be 0x12444cd86809593 0x1a142fa83d10fc6 0x32c0718ac913be)))) (q (q (q (w 0x21b4000829f0bce 0x60c41b499b8f4e 0xab468485f5036e 0x33244cd825713ce) (w 0x4c27f8cab0966 0x20de4368001181a 0x1c0432883d118a5 0x1a3c377867116d2)) (q (w 0x20c400988370dee 0x43df8c0d02c2 0x834610483781e6 0x14c02c8a9f0b9a) (w 0x89415581b700be 0x26243ec8811023e 0x14e436870b0076 0x10b435889530e71))) (q (q (w 0x16639e8c7f0e6e 0x1ce439d84910fc5 0x266e171854103e6 0x164564c0cb13bd) (w 0x34243ec8225053e 0x20dc33c80531312 0x20c4079801310da 0x43df8c0d02c2)) (q (w 0x1d7c51e875680a7 0x3cc13c805280b3 0xaac0db8a9e80a7 0x1efe26d848881e7) (w 0x75241bc3b913d1 0x9060f887770482 0x314e3088c218966 0x14c37986c50cee)))))) (q (q (q (q (q (w 0x32ae0098b5907aa 0x702664c53b0e5d 0x3466201853705f2 0x1ccc68c83c912fd) (w 0x34661ea8657050a 0x14c65581550e4a 0x346e2e58ae49957 0x19dc3088b591841)) (q (w 0x30861ea86f30d8a 0x1bcc39987eb19c1 0x32ac610815519c3 0x1a4610c01300a6) (w 0x1a4606816080d3 0x161c37940699842 0x347e3858d249957 0x542692c70715e9))) (q (q (w 0xb8c54181298252 0x1cb4541c1f30102 0x1bcc33b86571a4a 0x1c9458681551a5b) (w 0x34de0828150961b 0x84c124858f01ae 0x35e00980810642 0x124406b82c105c1)) (q (w 0x1a4c3628a830e5a 0xb940f587270e0a 0x1cb41068b930026 0x35e00987071506) (w 0x2a0e20083fd0b9d 0x19dc32b88a701ad 0x1c9437987ad0fd6 0x55458680d79062)))) (q (q (q (w 0x14c0098c2100d2 0x1dc3a4867680d3 0x1a402986f30c22 0x32ac3924b0d8026) (w 0x2c360298b0d1843 0x339c6a78c5b19e1 0x2b7444c81e9104e 0x9f44368733058e)) (q (w 0x12cc0aa86570de6 0x2ba43964cab8026 0x19dc6558d2515d3 0x14c00986f31842) (w 0x3086586806904fa 0x342258acb1504b5 0x1cbc112893504be 0x1ccc16384030ff6))) (q (q (w 0x73a655c0130e62 0x33c604082e504be 0xf641ed83750b95 0xb04572841b196a) (w 0x4c34987270e0a 0xdd41368d1a9a4b 0x32d417083d907b6 0x1a4c39387050836)) (q (w 0x2b2412d43d98026 0xf621edc4c7032a 0x55432b8cf11a4a 0x4a21ecc0130cee) (w 0x3ea094c2e30102 0xec13c88cd1592 0x12441908225106e 0x1c9e00985650ac6))))) (q (q (q (q (w 0x27404d8a2100c1 0x339414f83db06e6 0x262443687c9023e 0x7cc396872704f2) (w 0xf641fc812903d2 0x195c33b80811956 0x1cc42598b0d02aa 0x4c03487250de6)) (q (w 0x14e610883100a6 0x29e2034c1a51675 0x218412d409d855e 0x1af2094c279041a) (w 0xe2c34043d9944a 0x2872430c4a70e4f 0x193c37386e3058e 0x2d6451248cd8dda))) (q (q (w 0x181c57c86d4943b 0x845ac83d9143a 0x1a1c28b899087b3 0x27c2510c4b30cda) (w 0x28843374af98966 0x288601083d507b2 0x1aea147c28f03a5 0x12cc5ac8a1d1512)) (q (w 0x2a2450e86c69513 0x28742c3812c943b 0x10ca096c02116b2 0x15cc2a186831576) (w 0x584336840f0a2e 0x2884096866f10c2 0x288602980130042 0x2882218c3170861)))) (q (q (q (w 0x14c009812d175a 0x1af4669866e825b 0x334c4c886869443 0x154a55dc4b30a2e) (w 0x288455d86d50a7e 0x2aee0f987268aa7 0x2c3632382b514ed 0x2042e94b3b99a6)) (q (w 0x19b4610c64d175b 0x4c2a98a211676 0x1e6e009879b02aa 0x19e432c8cd1128d) (w 0x1e6c3e885870d8e 0x14c010812d02aa 0x844188a1c825b 0x1e6c409866c8f37))) (q (q (w 0x4b441880530026 0x19bc15a84348f37 0x204e32386850cda 0x846698c210d79) (w 0x1e6c0aa88131843 0x14c009812d1062 0x182c4698670825b 0x4b435f80210026)) (q (w 0x41c4b1479b80a6 0x55432886711027 0x4b435f86d70f36 0x2c52096c0530042) (w 0xbe23cdc1530196 0x1b9a2a6cadd0a9a 0x4c29b854d08de 0x12cc35d80208a9b))))))) (q (q (q (q (q (q (w 0x4c304807706f6 0x234e029866f00a6 0x15320d7c5b7035d 0x12cc13e85730b16) (w 0x6545ef454d8026 0xf242c5c5371012 0xddc54145b784fa 0x346e35984f30836)) (q (w 0x153437685b78b6e 0x193c37086d90d1a 0x4c337808102aa 0xb1c56e88cc8a9b) (w 0x16dc32786ed0806 0x19bc040854d0a26 0x1b8446981550c9e 0x84009868d0db2))) (q (q (w 0x27422a6c12d00a6 0x5d435d48cd84fa 0x234e5ac82e3056e 0x9144a08c0f178d) (w 0x18844c885130c2e 0x234c0f488e303e2 0x234e42382e2848b 0x54408389910ccd)) (q (w 0x34965ae8150981f 0x21ac1df8b3d1281 0x144c692815102a6 0x7cc04081e9181e) (w 0x9140aa88d391a6 0x1e6a122c0130966 0x11bc64e4b3d96b2 0x7a447188cd07c2)))) (q (q (q (w 0x4c259827d167a 0x84096854d048a 0x2043cd4c0f80a6 0x223432f4d3984fa) (w 0x96c03e810702de 0x1aec065837302a2 0x9f40098d2502a6 0x34e40f481f30102)) (q (w 0x91460781551a4b 0x14c01080130966 0x2022122c54d025a 0x2934341416982d2) (w 0x27f43434a4d82d2 0x303c0f88600981f 0x144c550867c981f 0x2b7429f85730d02))) (q (q (w 0x211c32386870806 0x211e2598c0f02aa 0x12cc3008a4d0e4d 0x1534122827d108e) (w 0x14c0098021025a 0x5a446386808e4f 0x1a0c33f840f09ee 0x150c2a281610c02)) (q (w 0x91413e88470e4e 0x4c010812d0a9a 0x554586416980a6 0x1534122884702d2) (w 0x5a602980210026 0x554122c5d30cb1 0x1c9e0f886130a9b 0x153430981f10f35))))) (q (q (q (q (w 0x9f400984b30102 0x14c0b486df025a 0x1e6a0b4c1690cf2 0xdec279454d84be) (w 0x346a526c609108f 0x193a550c3d10102 0x20452681551a36 0x1a3436c86e107a2)) (q (w 0x4a526c0210dd6 0xdec35d4b0d8966 0x54269cc61f181f 0x34ee2848bf597ea) (w 0x34e61718b591a72 0x15942b9854510a1 0x33645714851855e 0xb8406e826d02a2))) (q (q (w 0xdcc5fe4d4393be 0x350a6a5c07d1a8f 0xa2c310840f10a2 0x180c30a861f0a12) (w 0x34e40f981f10c1a 0x2934010816116b2 0x2c34029801302d2 0x54414681d28c1b)) (q (w 0x542428c2e30102 0x2045fa4d398522 0x2fd615a86650a12 0x350a6a7c5d30cc9) (w 0x41c329865b0c92 0x2fd40408d4f02a2 0x2c34306815510a2 0x14c0108013149a)))) (q (q (q (w 0xa3c2b9460d82d2 0x1c9c17180810966 0x18343fb86df0102 0xa3e0b480530026) (w 0xa3c3428b830c01 0x1836029802102d2 0x18340aa891d0c8d 0x1836029828f0cde)) (q (w 0x151434186b90cfd 0xa2c34385730a86 0x180433a88030d02 0x18340f481f303e2) (w 0x14c00984b30cde 0xa3c33c828f02d2 0x2f7c0c784c282d3 0x103c68f890f08de))) (q (q (w 0xa3e418827d07aa 0x9f412c80ef13a1 0xa3c5f986588c1b 0x84c02987d10ace) (w 0x161c2c2873b0c1a 0x19e409681691062 0x182a0b4c1690b0e 0x2022147c6f5181e)) (q (w 0x174c32846539a06 0xa3c3e8c1550e4f 0x84009884d16d2 0x19c402981690dae) (w 0x313c5ef428f82d2 0x12444878c23109b 0x327424b8b3e949b 0x7a446683e11532)))))) (q (q (q (q (q (w 0x103c52686fb0f62 0xf5436b86f102c2 0x1bd42c186fd04fa 0x2da4096828f1062) (w 0x1f44029801302d2 0x14c36b801316d2 0x298c58d405382d2 0x4b6248848700fa)) (q (w 0x14e0b480530ce1 0x1b120b4c4610a6d 0x7c414442418482 0x96c03482aa851f) (w 0x1a60a880cb0202 0x1f4618082fb0899 0x163a466c0671531 0xd640994a4d858a))) (q (q (w 0x66c27c80a7013e 0x282099c5370a6a 0x2a644ea835d06ae 0x33ea59fc80907c2) (w 0x33cc3ad4117822e 0xecc4f44b838e56 0x4a4f4c0fd01ea 0x1842544c5871512)) (q (w 0x20425985870482 0x1de2120c0131512 0x1c6978a8991b6 0x343f44bf38b0e) (w 0x7a4697887f17eb 0x2fd2607c2ab0ef2 0xabc1448d2f0016 0xec5128bf3181e)))) (q (q (q (w 0x2fce08d80810966 0x7a40f98d350e59 0x161c5f98a890e0e 0x46c00980810966) (w 0x3145804a89850a 0x2a26544840f1216 0x1b0436a87f30099 0x161c66986c90d16)) (q (w 0x30340918013050e 0x21bc1f14b019512 0x32c07a80fd018e 0x7a40f982490e5a) (w 0x161c15482e50426 0x1b143f5803b114e 0x46c00985871602 0x14c1208a890f5a))) (q (q (w 0xe0453d81c49513 0x7cc39684c70706 0x1c1c08d858705ca 0x2c040cf8197114e) (w 0x14c1208a8904be 0x17e20e2c0130b0e 0x161c0e748499092 0x27fc5f44a898102)) (q (w 0x7a40f888e313e6 0x9f443689891512 0x11bc6b14b018026 0x186c144800b17e7) (w 0xa3c56e89cf13e6 0x21b42c38b01055e 0x18424e7c01304fa 0x242c4e74b018e92))))) (q (q (q (q (w 0x2ae24e7c27d10da 0x21fc2fd8c6308de 0xaac54481e903e6 0x9f4684822510da) (w 0x12245f44bf58076 0x3c2ef85fb05fa 0x2d5c67783f6989f 0x2a402d832f14f6)) (q (w 0x313c0058063013e 0xa7c56e828903d2 0x21b44858587055e 0x46c4c48d09044a) (w 0x26245fa803b04fa 0x9f4436890b139e 0x2f424e7c11b0026 0x7a40f8861f07a2))) (q (q (w 0x9e443681cf0b0e 0x2c0400980810b0e 0x273c00980810b0e 0x1aea0e7c053038a) (w 0x132580c0a906e6 0x178c2f085ef07a2 0x2a240f4887f0e1a 0x178e11d82870b0e)) (q (w 0x1f5443f81e90f35 0x48c04082ab0bc6 0x18c58041238966 0x178c2c388488bc7) (w 0x1e9c04084b30b0e 0x31c5ab45e383d2 0xe041c18a7b0622 0x1d8c00580630152)))) (q (q (q (w 0x7a40f985e30faa 0x89409182af0512 0x9e44c4886d1a12 0x303408d80130076) (w 0x89451f872e80c7 0x9e425985871a12 0x73c03187310e66 0x14c0e289cf181a)) (q (w 0x29b400940638026 0x1de40038d2e8247 0x12cc01d8a25181e 0x152416c85490102) (w 0x169c1e48d1a838b 0x1b0432686d5039f 0x161c51286c90d16 0x1b522d3c2a90102))) (q (q (w 0x161c0e745e3944a 0x1b0434586c90102 0x2e2c4df41cf8c9a 0x1b3c60189dd041a) (w 0x178c51281cf15ba 0x48c0e285a7055e 0x4c040858700a6 0x716142824100c6)) (q (w 0x9040e28d2d1a31 0x71603180130b0e 0x1b0432687f31a35 0x161c6a686c90d16) (w 0x71403180130102 0x338406b8c52839f 0x161c0e281cf0d8a 0x35e03180130102)))))))) (q (q (q (q (q (q (w 0x279c12d802513d1 0xb1c147402581c6 0x238a0e2c65513e6 0x341c54481e917d2) (w 0x73e00980811516 0x4c0e781c50fa9 0x11bc0058a06838b 0x7a40f888e313e6)) (q (w 0x9f443680131512 0x9f4012886d038a 0x716029806301ae 0xbf4183841507ed) (w 0x1ffa0e7c2ff0612 0xec43f819b1572 0x73c0078ba504fa 0x2a2c684822510da))) (q (q (w 0x90613e8081004a 0x12440de800b15e9 0x161c15583bb11aa 0x2772147c0130966) (w 0x23c2fd809f1866 0x14d4560845e860f 0x17ac3af85590a1e 0xc1c0058af50cc2)) (q (w 0xa2456e803b03d2 0x894120828f055e 0x940e28a8b1a12 0x161c029827d10da) (w 0x18c00980810966 0x161c6b041c581ae 0xa3e29e894a8483 0x9046798b830ed2)))) (q (q (q (w 0x89400787a71a0e 0x14c43680251a12 0x48c0e780130b0e 0x73e03180d7038a) (w 0x5c433288770ed1 0x7142c381cf04be 0x2f4c2e6417180c6 0x2d1c24881bd00be)) (q (w 0x21b42c382ab16da 0x4c6848225004a 0x90656485e6839f 0x34241128587039e) (w 0x90427f41cf8026 0x161c6848225039e 0x48c0b882790026 0x35c0318053038a))) (q (q (w 0x339c0f4882682e3 0x1ccc163828915ba 0x1d220e2c4b30b0e 0x2ba20e7c0810b0e) (w 0x7140e7861115ea 0x161c13e8d09044a 0x33c20e2c6570e0e 0x28f439541cf8b0e)) (q (w 0x90628285870922 0x157c52e883701fd 0xec1c187f10482 0x3424112872f07b6) (w 0x1cb40f484b30e0e 0x73c0f8861103e6 0x32ac13c81c50e62 0x35c0b88657038a))))) (q (q (q (q (w 0x18e009805300c6 0x35e3b1853f0dcd 0x5c628b8c3701e1 0x2a64188846d0a6d) (w 0xb8c51285d0838b 0x73e0a382af0b0e 0x5c43b189910dcd 0x260c68541718b0e)) (q (w 0x3417e8b2f1642 0x1c17f82fb0016 0xb540a342418602 0x5140638c66860f) (w 0x19c54c82d50a6e 0xbe40b843bb860e 0xfe42068409038a 0xa1404084b30776))) (q (q (w 0x4c02983d90246 0x161c03180210482 0x7162c38a1c82e3 0x2043148067039d) (w 0x24940a341cf881e 0x18a40e78067092e 0x48c142840f0b0e 0x14c1208171038a)) (q (w 0x18c01085870026 0x51e13e8d228247 0xc4406383b50289 0xb5429b853508e6) (w 0x2a1a0b8c27d1532 0x262400741c586e6 0xed613e8628839f 0x8c41ddc195194d)))) (q (q (q (w 0x50c075825904b6 0x162c4c4800f00ca 0x3d2075c41304fa 0x314070825b0326) (w 0x1db43cd40eb81d6 0x144c4c84147828e 0x17ec0f489408463 0x13c414485f706e6)) (q (w 0x264415b851301e2 0x2c00687db0faa 0x2042598587000e 0x12cc0a343d98026) (w 0x9f41ec80130102 0x514062800e828f 0x23c43b68289055e 0xc1c032835d06b2))) (q (q (w 0x1f340098147081a 0xc1a032c3d91312 0x1940b88067081a 0x1961ec89890f9a) (w 0x26243e6827d01d5 0x2a2c1fb40eb876a 0x103c07582ff05fa 0x14c091808100ca)) (q (w 0x19603180210026 0x842c385530025 0x288459d8a8c8247 0x161c00981230102) (w 0x48e03280630042 0x2b741448bf30dcd 0x161c376864f058e 0x234c13e83d90026)))))) (q (q (q (q (w 0x51e2c380130966 0x1b8432780810b6d 0x4c2c3868d0db2 0x48c0a384b31a4a) (w 0x842c3801300ca 0x334c35e406580c6 0x334c14586d48247 0x8400981230966)) (q (w 0x1eb45e541478f5a 0x124446d856482e3 0x15144c786cd0d9e 0x5c63f9858702e2) (w 0x151436886b90d99 0x1b3c3038bcb0a86 0x5c40f481f303e2 0x103c2598cd30482))) (q (q (w 0x842c380130246 0x4c61081470f5a 0x51e458875a8247 0x8ec2c38acb0099) (w 0x15345db404d87a2 0x8e429241718102 0x161c55082dd0592 0xf4437086d90d1a)) (q (w 0x35642c8423983d6 0x37406c824184b6 0x2b940a881530196 0xb84040825f04da) (w 0x1340b8823904db 0x1b6437088010dd6 0xa22026c5870d1a 0x2042c385731a72)))) (w 0x1718026 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135009921240342615),(9,1425454),(12,1012668200547274807223397834770),(16,12886425686),(18,6789226065828324253831),(19,133606435250206),(25,72846525446946367144100034),(27,126456051982423),(30,954875284208885897),(31,12483739734),(35,128651115544635),(38,41209840850637974688265655178068615199),(41,105564794527897),(42,13624279181),(44,73148867577753135123136622),(49,58035339207496222070284319),(50,75262716604445424905363487),(52,3813556050678546477950614861176846),(60,1135007169910759478),(62,1139543212648169648),(69,11678122127),(70,553978492321456153),(72,8214591310994809242078358089637902),(78,103916265013313),(80,936836693155233932),(82,138555110088899),(88,19608425404900267145417037630157635618),(89,282270278373146871828672757766),(107,1135039059975954544),(117,626472922668847900511131902105),(120,38690016989654674443591694),(121,626472622208523625060424171659),(129,623980117370516576429813792855),(136,131950053400672),(139,842259452384034902),(144,851278746333962378),(145,614076294787898664766507851807),(148,8892267492866079768721),(150,9335137998011658223760),(151,1121530462466408600),(153,41875732788926050716824848474014072968),(156,1080963972637327414),(158,121508719665298),(163,9150639005139001606187),(177,8929215040155234287762),(179,95791751149925690718725642141360225866706697804922886),(180,1121528813870317752),(181,20771581038279030403012455791702958094),(182,1819509228529090594),(184,430838801041711548343593074719),(186,1134986279256858705),(187,1324114368627269638),(188,47831910178841),(194,6862981522973755818122),(211,95663283232783),(214,576527830432407599),(215,2150098843603310626698781677142022),(224,136904834941014),(226,119311038414945),(228,100065759379479),(229,3288653839),(230,6715263431553349066839),(231,873798943292670090),(232,8892326058356624605360),(236,7121289990348647784615),(246,9003105606937009897651),(247,136905574113473),(266,851243555451494426),(268,136355885326525),(270,8670811983992216232071),(272,11289920815357093109778),(280,4722929493303118979131),(286,9335174031210683621558),(288,4516151380933638034257347990114923597803929606),(290,702614322387607566),(305,133605830877331),(310,16717352389379852589968344351364743052945812373535),(324,53330676514864),(325,4612217503663067242555),(327,576529479699882031),(329,116010960470195),(333,1139543209359646895),(345,626472924403067037717534097553),(349,495431696293117969),(350,1116998272918667324),(351,106114617417881),(356,307039355139028688265558638620),(371,78620920111129),(380,7584096348),(385,9335174031211086110920),(394,531478088182734870),(397,13423403142),(398,8929066404872709161106),(399,563012081599881233),(400,1053945679448522926),(401,60479381282886),(404,9335115454171776294992),(405,138550948356126),(407,136903225057464),(412,1486246156249423882),(415,129206240559238),(416,128656552321162),(419,76171514199765411928932528),(421,1094503917570801798),(425,12953264273),(433,128656552321195),(437,8560117965864955469854),(446,1089950282312196177),(447,4464643526331560509462),(450,15906709713),(452,16107839632),(453,139104932995102),(457,1522279351851835410),(459,990909029567119507),(461,133055135768722),(466,139104933011672),(467,6604483876370457780271),(470,6457126129003051622456),(474,9335174009767455023257),(477,1139547611231355047),(486,16913465473),(490,16913006721),(502,1139516821147566234),(514,307039356319737415769300418588),(520,1116992773347090489),(523,131957100691567),(524,1121502422637977753),(530,873799495061995695),(531,194621209395299),(533,616564264050608348550455377970),(534,16242229475),(535,16242262243),(536,35667370430758768689471535),(537,1139547611231649980),(538,576527277119471671),(542,127008761127095),(543,1085484072456175761),(547,6161744005855072501830),(548,8597223194669492920498),(549,119309226336310),(557,123615100178952993743429638),(558,1044962121707233446),(571,5608247094854921150512),(583,1085474175173714095),(590,9298244509318174605513),(603,9039449596551362306104),(607,130307833077937),(612,1094503917571219657),(622,1116998270905163831),(630,5755960680475670528017),(633,53332220182593),(634,13724936103172250435636),(640,9298262511619103187123),(653,38690238458687543006732348),(654,1139547611231355057),(675,15053101678128404447290),(679,4722929499351238410332),(685,134706416558269),(686,5132048865247180728825523918495918),(701,101713214709819),(708,14351864145614343323654),(709,9335174016363987927223),(710,14499438098204019736582),(711,1747451634491162658),(712,14942159955973048975366),(713,15089733908562725388294),(714,1842027226665943074),(716,819738700904062999),(717,1134975281657143321),(718,100617059180686),(719,1769969632628015138),(720,563014832191529019),(721,100617059221646),(722,106115489833113),(724,846779546028261515),(725,842269899086766219),(726,133056611369071),(727,102158585702496302587871302),(729,15906463915),(730,1058442681200525451),(732,7822288785896996495509),(734,576496490458243089),(736,106115490054319),(737,15705358563),(738,2028448957264014187361744988487686),(739,6715317436811363737627),(740,3285347),(741,14942313105852063088706),(743,15052993570294320398402),(745,32437673631758),(747,19608425380136932850978873927885439042),(748,132506923581645),(750,1058466872805515403),(751,124804368777350),(752,80273610948643),(754,391843957598208031),(756,8744815161660094955674),(758,136904701427878),(762,80273610948638),(763,1035908187906162790),(764,1089951383434608754),(765,1080944184179867760),(774,9187564016834813632665),(805,123615100178952994280325126),(809,76473745663677917744791705),(836,436896998114123801),(849,6862972492132048093242),(852,626472924366164548418442690754),(854,463901001410535438),(855,9335174027360312295618),(856,70376462573671),(857,123615875086320927760424974),(860,76473524293741833975365777),(861,38689684948261347671662606),(902,1116972981198831736),(915,7084252321034669383694),(949,783705507583754289),(950,8855301942176215605295),(951,62128917135430),(952,121510599205058),(953,1139547061341741273),(954,95666102550646),(955,576496490189807633),(956,56826413297785957559689230),(957,1117019159009239136),(958,783720353071489158),(959,102816283074587),(960,1094503917638443206),(961,12282380438),(962,1139543212648366273),(963,15839617219),(964,119311240405195),(965,76473524203656097062863002),(966,1058448728514674830),(967,4058747597217511890986),(968,828762948495417479),(969,114907555831896),(970,76473524293741835720483018),(971,770176012641493030),(972,842273746773524627),(973,55617339706026270176567310),(974,101715094200350),(975,1058439924568932382),(976,76473524199153047258488986),(977,563017031550378094),(978,16644882551),(979,136355683164247),(980,70376328274008),(981,136351656632407),(982,16644489335),(983,136354878374007),(984,481917598943272974),(985,576527279267176528),(986,1117024661466120250),(987,8965991420966902775942),(988,136905372598448),(989,30238650343438),(990,1139543212648366288),(991,9039999100033305043114),(992,1139547611231568050),(993,1139543212648317130),(994,851266649557827642),(995,1121530463808848073),(996,80273610948694),(997,132504104665248),(998,106663165255814),(999,851266649558089786),(1000,15571148995),(1001,1121502422369714342),(1002,1134987379708313724),(1003,864771402066083904),(1004,80273610948704),(1005,837749804301860922),(1006,42041886072965255208844974254106992670),(1007,1040432131049119914),(1008,138555109113975),(1009,129758144053387),(1010,105565331054656),(1011,12214788126),(1012,819735405792378934),(1013,1116998272918667321),(1014,1135007169977966679),(1015,1040432131183337622),(1016,139103053611202),(1017,136351656386614),(1018,1116998272918749241),(1019,16643973216),(1020,106114751053870),(1021,563016481593065532),(1022,819734303461793823),(1023,136904768684215),(1024,136351925067834),(1025,16643973150),(1026,136351656632350),(1027,16107036702),(1028,1139547611231617208),(1029,103366643761291),(1030,136903694680231),(1031,1139516821147631770),(1032,103366643826827),(1033,391845606865494045),(1034,1058448728581857446),(1035,1062978718233223343),(1036,133053792837696),(1037,1085473625686343855),(1038,1139547611231699122),(1039,9335174031211019190460),(1040,9298280537558256320614),(1041,128651250065504),(1042,1139547611231748312),(1044,136351119515694),(1045,16644055070),(1046,16644964481),(1047,1139543210634641553),(1048,16644571265),(1049,132506654916783),(1050,136351656714294),(1052,131948911706126),(1053,131957099716638),(1054,1044962120432017583),(1055,1040432130981970062),(1056,15435948062),(1057,15704383518),(1058,1135007723424800798),(1059,53332220059665),(1061,1139547611097555160),(1062,1089995916877168823),(1063,15503745190),(1064,38689684804130764285665311),(1065,783706608773414958),(1066,7084081197443707306006),(1067,15435948118),(1068,136904701657263),(1069,1053905541636317280),(1070,136354877939814),(1071,127008760971407),(1072,1139547602371862558),(1073,4722911454162376318993),(1074,106114617491598),(1075,106115154436238),(1076,16241320039),(1077,1035930179346415643),(1078,842274297670213779),(1079,132505715417264),(1080,9150422813659485626426),(1081,138554573168849),(1082,4612231017210057261081),(1084,38690090871222504845148185),(1085,517946946456313882),(1086,842261651407437968),(1087,6494024117452704669832),(1088,594249002290346497887880003626),(1089,1135039612953886896),(1090,1135039612953501872),(1091,62128917250065),(1092,616567590700032047328494035089),(1093,6567734513308464062525),(1094,4058765613814977445902),(1095,8633918497494601515146),(1096,12953551008),(1097,35667554925223303713710118),(1098,8596759265629327753272),(1099,544997683829071889),(1100,576529476142628893),(1101,96768768655375),(1102,4501523500931586908202),(1103,4464643538426188316697),(1104,74960485185556819997106236),(1105,97315369525308),(1106,806209208243904534),(1107,103912439291960),(1108,752166012715458582),(1109,97315369525304),(1110,4722911480551326539823),(1111,36876480744837932821069866),(1112,9150422825756194070571),(1113,1139543212648243401),(1114,4722911482202070376473),(1115,7584096344),(1116,9335174031207260102753),(1117,129207784038539),(1118,100617260572822),(1119,576527277119430704),(1120,1139543212648317098),(1121,576496490391207965),(1122,684594426051551246),(1123,1139544862318485724),(1124,864757652734271518),(1125,1116999922856960055),(1126,75263639031723305712361613),(1127,4353683833214512390169),(1128,4353949547791953354774),(1131,132504104698039),(1132,96218408689806),(1133,103912439291952),(1134,6899884008972030058552),(1135,1139544860908855483),(1136,73148646009691107638010030),(1138,38690090871215907775381529),(1139,4612194984015730008111),(1140,9039481123398356893752),(1141,4058765613815044628518),(1142,990902980709662867),(1143,1085494517279621265),(1144,16175169744),(1145,977397681063780546),(1146,9298280542513911234761),(1147,70424282919606135317520431),(1148,16712106200),(1149,136903694680241),(1150,684627416971264024),(1151,2821381866605841831118887063144802010926866497),(1152,1094477526070509718),(1153,43525498965730549813264398),(1154,1094477526070542490),(1155,436884901674221593),(1156,9298280541961001115832),(1157,1139547607473037458),(1158,9335137998014409965762),(1159,1139547611231781084),(1160,1035875196986581031),(1161,2821383219925993543397234972499350750553694222),(1162,1121523865061171383),(1163,14564253830),(1164,53332488683585),(1165,139104396075216),(1166,576496490391142429),(1167,67624327675960),(1168,553996086655246361),(1169,103366643826845),(1171,10402127894),(1172,47830836396057),(1173,1094498968359362743),(1174,68727597850734),(1175,9335137999113586016450),(1176,127007620407462),(1177,391845605254864921),(1178,68723839270941),(1179,1053922586415644778),(1180,66524816048184),(1181,549504033309442113),(1182,132506990739649),(1183,1040432681273516046),(1184,1121528813870252208),(1185,869298094524833945),(1186,2080587793),(1187,32437673631766),(1188,4464621029226963206169),(1189,70376932425775),(1190,576527830633791591),(1191,139103993348301),(1192,9335174031210079281335),(1193,129207784259723),(1194,1121530463808970968),(1195,4353827965996116664345),(1196,2080555025),(1197,1139516821147631786),(1198,136904701575351),(1199,128108608635078),(1200,396364600662482975),(1201,47832447049754),(1202,8966176068551893532811),(1203,132506655146150),(1204,132506655146167),(1205,6973445789342178902124),(1206,70376865144905),(1207,106115221422225),(1208,616567892008640794358029500486),(1209,85217989877785),(1210,531481386784841750),(1211,70375254458385),(1212,4464643547225100312598),(1213,9596821526),(1214,1121502422705299632),(1215,576529478290440221),(1216,8633895939908206583822),(1218,1094503917638443208),(1219,127005875183766),(1220,12282175623),(1221,1139516820946133145),(1222,869297544769020057),(1225,10201538649),(1226,16644243545),(1227,106115557187614),(1228,9187577559523492823249),(1229,42040283720516606350535362740249657391),(1230,562982392370028573),(1231,531481386784841810),(1232,9003105615186568749260),(1233,576527829895536727),(1234,106114684551321),(1235,131956830978078),(1236,846779546028187787),(1237,121504625598544),(1238,1085497266327126161),(1239,576522881220706392),(1240,132504104698040),(1241,56630687957006),(1242,136904768421977),(1243,136905574113463),(1244,4353827965996116467737),(1245,139104530301141),(1246,544999334170386520),(1248,616559428347311871236395253830),(1249,119305602343004),(1250,100617193570454),(1251,8523413676186859257991),(1252,136904701657304),(1253,1121529913650503896),(1254,100617059246103),(1256,136905372663992),(1257,1044962122311205058),(1258,9335174031210750476482),(1259,1094478076094898330),(1260,869297544366366874),(1261,851278747542053002),(1263,3154370582),(1264,819707914578419743),(1265,66524816048153),(1266,1040455770481934478),(1267,101167352135815),(1269,1139543212648358064),(1270,343046001870938512719942338278256244686935),(1271,436896997308817433),(1272,576527829895405623),(1273,657604719695413264),(1274,1094503914618151051),(1275,1080934285823377438),(1276,30238650343441),(1277,8633923006042299809963),(1278,68723839295536),(1279,1058449279075721355),(1280,1121529913046376658),(1281,576529479699906667),(1282,1058457522661277726),(1284,1080983216171261982),(1285,1040455772226904199),(1286,576527830633791575),(1287,544988885588344857),(1288,123615875086320927760302090),(1289,1116992771736944750),(1290,1040432681274515591),(1291,8892393607397863071800),(1292,12507189738243388162054),(1293,576527830633791543),(1295,8855013651871043018782),(1297,1139540462862344379),(1298,47832447049742),(1299,47832447049745),(1300,576525630872313915),(1301,103911969529912),(1302,828762948562706567),(1303,10133692442),(1304,1139544860908806301),(1305,70376932425841),(1306,7158129430351393734795),(1307,132506722107537),(1308,133049162055739),(1309,66498373094883523647758358),(1310,576525631207882859),(1312,101713416036400),(1313,576525631207882811),(1314,15704383574),(1315,14564253847),(1316,139104932790485),(1317,47830836387854),(1318,117269494144201286230491165),(1319,132506990731457),(1320,9335151511563212128460),(1321,1094477525197996179),(1322,896281202939060246),(1323,85217990074399),(1324,9187564043226314244290),(1325,9335169527061703000269),(1327,1085494518957547718),(1328,132506990485703),(1329,132506990485680),(1330,1085495067505336465),(1331,136904768684185),(1332,549504032235331631),(1333,138554573152451),(1335,10133692430),(1336,1094477526137757862),(1337,9335137998015349522633),(1338,8633995072433034772634),(1339,76473745145670493115113502),(1340,101713416036412),(1341,121509458231453),(1342,1085473625417711761),(1343,138554573168861),(1344,9298240006267967611082),(1345,123314123386407213708361757),(1346,8929061901822569136274),(1347,119305602342992),(1351,1099011912359174291),(1352,1044962122311344322),(1353,1121523865061171353),(1354,1121502421899804825),(1355,136904701575321),(1356,1121515617918664857),(1357,1089974476467519658),(1358,76473598085222827482857642),(1359,9335169527061636006076),(1361,15636742159),(1362,73449401725068866288173190),(1363,101167351095335),(1364,8634067133876504051850),(1365,139104932995265),(1366,76473745668182069678317762),(1367,72846340916443688849703106),(1368,4353949547791886106646),(1369,136904768684225),(1370,76473745654662473696542925),(1371,138554908754137),(1372,9298280542513307263160),(1373,9335173933341664993310),(1374,5030513005691547555113410560327776),(1375,116009685147786),(1377,128655075172406),(1378,846779546028163211),(1379,770176012641493006),(1380,10133823519),(1381,563003285641371677),(1382,1080943083996848216),(1383,1058448728716075162),(1384,7158165463547868733606),(1385,8634116660276386717862),(1386,576514084456497177),(1387,837769594638655542),(1388,9298275991628773335127),(1389,3154370586),(1390,576522879072960559),(1391,123615100291544634567647238),(1392,1080911193931391023),(1393,117269494144196338226946082),(1394,122105197422654854925770786),(1395,1139543212647907409),(1397,106113610752145),(1398,990907380298670097),(1399,133605831155925),(1400,792729752825897095),(1401,1094478076094660755),(1403,1058449279075868826),(1404,576527828351639599),(1405,1094503917571219669),(1406,8633913992245169733770),(1407,1085463728604979342),(1409,127558852821167),(1410,14564253839),(1411,8966176092743431454914),(1412,73450582312183234219262006),(1413,127005405601962),(1414,1425519),(1415,68725987049560),(1416,824257146489102432),(1417,4353868498392762802201),(1418,55617339886204340199088142),(1419,8596714223584733315110),(1420,69823804902845401987997718),(1421,114912589840528),(1422,576496490458308633),(1423,873796744135131270),(1424,8966135548799832473746),(1425,2028404386888390116771249403281414),(1426,8929066404873044705419),(1427,563012080190840849),(1428,1040432681274695830),(1429,752166012648308758),(1430,1053944573828915243),(1431,8670987639222433071242),(1432,1040450824424702118),(1433,74960485185556819997106224),(1434,6862837375892594237487),(1435,4501487472134567903279),(1436,127008760782983),(1438,55617339859182742434865183),(1439,5132066197312838443675178643890318),(1440,1139543209829425336),(1441,1116946039807655953),(1442,3732416490002581859377729702846506),(1444,1121528813870399654),(1445,36876591452328371157786674),(1446,1121528814205796553),(1447,9335174031210683580598),(1448,129207784546474),(1449,702630267856855126),(1450,4058747620309873319953),(1452,9664061455),(1453,396364601467789343),(1454,1080966175620202523),(1455,432393948578234423),(1456,131953609867318),(1457,136905574121649),(1458,702630267856855070),(1459,1135039063265132714),(1460,105557411618831),(1461,7158183480145401471146),(1462,1139547061408858300),(1463,824256600088977543),(1464,1135043461848514738),(1465,7158178970498392998043),(1466,70375254491153),(1467,127008760971398),(1468,1094503917571063974),(1469,126456722677824),(1470,1094503917638443174),(1471,12416573610),(1472,127008760971335),(1474,101716571013262),(1475,508967235730153486),(1476,103910358917168),(1477,1139543212648366256),(1478,8929070911221920907410),(1479,1139547611231781052),(1480,53198639723788536736989320),(1481,9335137998562622144688),(1482,1058470170803527855),(1483,129205167136943),(1484,136902151110816),(1485,8375371309099063795754),(1486,68725986951197),(1487,1139544862251368636),(1488,1040455770549117063),(1489,96768768483463),(1491,96218677125255),(1492,96768768532615),(1493,8523269561548874842287),(1494,32438747389981),(1495,1139540461520175292),(1496,136905573728423),(1497,1135044011536875687),(1498,117112015749264),(1499,53330676482096),(1500,1121523315305423032),(1501,128655344214191),(1502,134705611301043),(1503,1139516821147680944),(1504,67626475389008),(1505,136905574121665),(1506,66526963753040),(1507,1121528814205984944),(1508,1139532212565377168),(1509,549504033108009025),(1510,1139547607875936432),(1511,106115154436256),(1514,36574359983911165934362662),(1515,53332286881817),(1516,1053925882802675799),(1517,1089954680358510679),(1518,96768768655499),(1519,1089973376754573478),(1520,6494042126903478927446),(1521,129208119345182),(1522,129200267509790),(1523,15637799054),(1524,1135044011470176432),(1525,4353895525489225965590),(1526,127555698098265),(1527,128658095595687),(1528,58639839069350577686372486),(1531,14564303000),(1532,9150404794861318774800),(1533,68727396507755),(1534,66526963761232),(1535,8892393607397393309752),(1536,62126769504303),(1538,576523981604872279),(1539,9150688559029829476539),(1540,73146875099735434166681735),(1541,4612235521359776063517),(1542,1139547057717362845),(1544,702640713217220636),(1545,1053944579198673062),(1546,96768768458791),(1547,55012581810496695578968118),(1548,1135033558256771143),(1549,101167351849095),(1550,7584022558),(1551,1089973376754573489),(1553,1062978719843827886),(1554,79172421288017),(1555,1135040155125456982),(1556,96768767647783),(1557,626454485184778473095643725880),(1558,163425615864559321056148537350),(1559,100617126535307),(1560,1139544859566686396),(1561,130302598029450),(1562,76171514204269011489194167),(1564,846779546229465235),(1565,9335137998014611202235),(1566,8892389116999019921579),(1567,68725718106141),(1568,66526426882078),(1569,100617126535338),(1570,136902151209135),(1571,8670843516337842946223),(1572,123615100178952994481725446),(1573,68727060832285),(1574,1012654900665982928595003260938),(1576,102816283967627),(1578,132503433502890),(1579,806192165813674015),(1580,1094478076094898346),(1581,1094477526137757831),(1582,1089941486756020327),(1583,79172421222430),(1584,13087424542),(1586,869292045667369112),(1588,9187451427393683931302),(1589,824254950485901447),(1590,1049434931854622862),(1591,1116992771199787055),(1592,842270998262898835),(1593,842274297670353043),(1594,846779546565165203),(1595,8670987630975357599883),(1596,648580472037040158),(1597,101167352135855),(1598,1040432681274720431),(1599,127005942538390),(1600,127008761110662),(1601,977369639960068230),(1602,75262753561001015309910150),(1603,11677851678),(1604,1058472918978617519),(1605,1058470166910853254),(1606,576527279267217495),(1607,127001982623774),(1608,1135044011537268920),(1609,1135044011537260737),(1610,495421800352890911),(1611,101167352111254),(1612,100617059246230),(1613,1085473624813813895),(1615,343036531121468538243061365381929871605791),(1616,4243237584543737667631),(1617,4058499894839288782865),(1618,1139547611097211064),(1619,1139547611231748280),(1620,97318524026966),(1622,128655343706227),(1623,1089997561647743031),(1624,100065758928919),(1625,517946396499173398),(1626,66526963794000),(1627,517946396499173414),(1628,1094499511604994134),(1629,102264782405655),(1630,1089973376754573487),(1631,9150620988537844391975),(1632,8486033747046773800982),(1633,4353823445353052291103),(1634,133049028108374),(1635,792729752824963094),(1636,133049296576598),(1637,138554573168781),(1638,136904701575361),(1639,26391433494559),(1640,6442901527),(1641,47832447180831),(1642,6752197464743073595478),(1643,16241319991),(1644,117570471193471488694116358),(1645,7969822186296669536401),(1646,96768768458887),(1647,47282154250255),(1649,576527277119463477),(1650,828762948695744526),(1652,123315045737123898500644930),(1653,837770698042949747),(1654,576527830432489579),(1658,5771747343),(1659,576529479699931243),(1660,5111766421789473534080001719844924),(1662,842267147891458078),(1663,129205234262155),(1664,126451287154774),(1666,576523981403381807),(1668,828762948695875615),(1670,1121530463808970936),(1671,127008761061542),(1672,9150449851749722759228),(1673,16107036758),(1674,1121529913650503855),(1675,64877025058838),(1678,702608824829468699),(1679,9335174030111305572448),(1680,1121523314500059289),(1683,133053121749079),(1684,133056611459195),(1685,9298023807094353117340),(1688,16308363294),(1689,35667370426252420283031599),(1690,9298280541961001042096),(1691,17044376502283),(1693,316949224121776235829457575950),(1694,11677196310),(1695,76170997470230226033410202),(1696,9187451442788793073848),(1698,163425615864572832405390508047),(1699,114907086069848),(1700,11745239175),(1701,76473450479711500880322648),(1702,95663350538271),(1712,76171476923422913241817175),(1714,8855491068070321897502),(1715,131951059804241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d844ef80cb0251 0xdcc1bd83790c3e 0x2042c3817101e2 0xdcc09441718026) (w 0x161c4ef86bb0196 0x187c0f987610102 0x106a094c01303e2 0x1194263423999d2)) (q (w 0x1340948170860f 0x214400941298026 0x161c69d41718b0e 0x14245e543598102) (w 0x1d2c390826c86bb 0x9b21ecc5870d3e 0x1ae434d426d8b0e 0x1a4430186970d32))) (q (q (w 0x1c44573841e87b7 0x352c3a144098e2a 0xf6c204826d0e8a 0x150c2a2853f07b2) (w 0x7cc0f8835906ba 0x4a41e8817103d2 0x1940918b0d009a 0x161c00980630042)) (q (w 0x12cc520879a809b 0xa540a840638102 0x277a032c56f03a6 0x1a40a9412399a2) (w 0x1b1c13e80810966 0x13415780130246 0x4a034c04d0e7e 0x134392812393c2)))) (q (q (q (w 0x342448989ec8253 0x9f439285bd0c26 0x58a0b8c0130102 0xc3c205833d13aa) (w 0x1f641da811f0616 0x242c39d80251a3e 0x21b40b883d50b0a 0x1c2c029812904fa)) (q (w 0x1a6034804d0e7e 0xaa2094c5811159 0x279c007417194ae 0x16043ba426d9022) (w 0x13439280690a12 0x1d044858c0c80d3 0x334c3638b110446 0x46c39280130552))) (q (q (w 0xd6613c8ce4852b 0xa543e789e11622 0x20403482870e4a 0x48a14ac013009a) (w 0x2440b64123809a 0x3a4489861303e2 0xb0438486950e6a 0x19641638741058a)) (q (w 0x3ce08f80f28123 0x9413687d9044a 0x7cc172825f10da 0x1ce20b6c70b0e76) (w 0x1cf45b685410922 0x38c45e42c5844a 0xaa4408811d0fb2 0x1d04048816d058a))))) (q (q (q (q (w 0x24632c8567058e 0xaac2a081b70e71 0x1f64112811f0e7a 0x1c2c436802504da) (w 0x14c091809114f2 0x4c0408567009a 0xcf424a84868123 0x1cf42a083b50e72)) (q (w 0xa7c58882250e82 0x21b401287d91a12 0x48e385801304fa 0x327c15082a31a55) (w 0x266c39e416d8ada 0x1f64684829f044a 0x5b413c898910da 0xabc4f081230e7e))) (q (q (w 0x4c02982950122 0x1a42b3804d0e4a 0x12cc1ea857280d3 0x3364671858e8123) (w 0x277c0f580dd02a2 0x1cd4418873f00c6 0x18e04087090d2a 0x24403180eb0489)) (q (w 0x1b7c4f080810e16 0x4c026872500d2 0x2224309406380a6 0x7a40f981f10e76) (w 0x3ac3a040918e16 0xb8c15a82b70cb2 0x143c39b873d0122 0x18c2b487f70a26)))) (q (q (q (w 0x1a436f89e10e16 0x14c009804d0e4a 0x246230834680c7 0x2a9c0eb412384fa) (w 0x184a0b6c1ab166e 0x7cc0f8873b0d72 0x192122c70b03d2 0x14fc3a082450102)) (q (w 0x151439c85430e7a 0x9162148c8080cb 0x1a436f806500c5 0x113a026c04d0026) (w 0x2262031c19f0322 0x2a444e440658b0e 0x19b42c38af880d3 0x1e5c15542958cee))) (q (q (w 0x12cc03286470236 0xa141a342a18d0e 0x19f40b982a0858b 0x19b43438295191e) (w 0xa56026866b0cde 0xa862c3811b0fb9 0xd763428267176d 0x3d21ecc5410d05)) (q (w 0x2cfc11780b70176 0xa8415482850076 0x19dc33a8b5906ba 0x134029806d0cd6) (w 0xd741508778816f 0x2dc33684b30cee 0x2de026866b0cda 0xa86003800d0bf1)))))) (q (q (q (q (q (w 0x23e21aec3d10e51 0x13dc5c784951532 0xa5405b866e87b7 0x14f45e540b7809a) (w 0xa56343867f095a 0x143c13682250d05 0x9f443686770cea 0x9b44228a688813)) (q (w 0x102413e886d0cea 0x89449686828813 0x19fc256811b0552 0x1a141e88acb0c8e) (w 0x103634386770812 0x46c1548223039d 0x2b2c323840d13fe 0x19d4343868507a2))) (q (q (w 0x1cc20e7c4090cee 0xc82204c7a7198a 0x34143414413844a 0x19dc2c3867f0826) (w 0x9467f85f48827 0x117e13e886d1216 0x22f407180e10be9 0x13c662c8225036e)) (q (w 0x13c45b6849113ed 0x104c22f868507a2 0x19ac0e785870cee 0x2dc3378053009a) (w 0x280c34340b7809a 0x19b433b85170b0e 0x1a120e7c67f095a 0x161c0e78abb11fe)))) (q (q (q (w 0x13464344138cee 0x111422b82c488bf 0x9c33e8173062e 0x2742162c5170cea) (w 0x124c4d64445850a 0x153654c844489ff 0x154e02684ff0cea 0xe0c188839d0161)) (q (w 0x149c22b84c706e6 0x15bc29d8c8f0cfa 0x1a1413383d114d2 0x161c34385530b4f) (w 0x145c33986690cea 0x104c27f866d0cee 0x7cc34081f10c02 0x154e0f4804d0cd6))) (q (q (w 0x1f42488383175d 0x1a0430084130aa6 0x7cc0f4866f0cea 0x13433580b703e2) (w 0x1d8c29e87568827 0x99c1e885268aa7 0x145c69945b78b0e 0x143c29d8a688b7b)) (q (w 0x1a1c20684f10d06 0x13433586770cde 0x21fc405440d8826 0x88c4c4803b0bea) (w 0x12445b645cd8642 0x180455d85cd09e2 0x7cc0f4866f0d02 0x19ac209840d03e2))))) (q (q (q (q (w 0x2de05b8053009a 0x2f2a206c58719ed 0x4ca209c517094e 0xa1401d809f119a) (w 0x19f44d9806d16b2 0x14ec64786470d06 0x19d41bc841300ca 0x1a1c28b840d0cfe)) (q (w 0x24b422c8be480cb 0x161c13383d10a4e 0x21cc241409f8a2e 0x1b41fb80a109b2) (w 0x5ac53d833b00ce 0xf8454c8ab70236 0x14cc29b82d906d6 0x19410881970336))) (q (q (w 0x103433f809f0d0a 0x19d43358681094e 0x26ca032c5170d0e 0x18045ac809f86f6) (w 0x14ec16286828143 0xa5434381339796 0x2820b5c6770a2e 0x2f2c647867d041a)) (q (w 0x1a1c335845f02d6 0x19dc33680650a2e 0xb7a032c053009a 0x161c032868504ce) (w 0x196026866d055e 0x145c343845f0265 0x1a040e786770cda 0x7a4026866b03e6)))) (q (q (q (w 0x180427f85a700ca 0x7cc0f881cf0d02 0x1a1c28b806503d2 0x19d433486730cda) (w 0x19ac2c386770cde 0x50a032c0b7009a 0x1fb439941338ee2 0x1ca428a86c48287)) (q (w 0x10d43424037806e 0x30ca0b5c5870cda 0x131405480a700a2 0x2aec157816a839f) (w 0x2dc026866b1712 0x161c50f406580ca 0x13433580b7055e 0x63c280825682d7))) (q (q (w 0x11141a3853307be 0x19d40b5827d08de 0xab20b5c04d00ca 0x1a1c422853d19fa) (w 0x46c2fa84b30ae6 0x191c13c898910da 0xf4434385871596 0x19ac0b586770d0a)) (q (w 0x29da0b5c065009a 0x1e4c0e742118b0e 0x7c434086010076 0xf4414481e903e6) (w 0x161c33b82110d0a 0x19ac0b582cf055e 0x19bc05b8053009a 0x60c53840b7809a))))))) (q (q (q (q (q (q (w 0x144c287867d0d06 0x1d420b5c6770f3a 0x73e43487290a1e 0x2dc032804d02d5) (w 0x1a1a032c04d0cde 0x1a0a05bc4b30516 0x15cc33f854307b6 0x19d42c388611452)) (q (w 0x99c2c38c2a82d7 0xa1c010866d07a2 0x230c32342118d0a 0x5ac34282670422) (w 0x19ac2c3866d016e 0x19aa0b5c065009a 0x2de032804d016e 0x1a02108c67501d5))) (q (q (w 0x1a0c56e8b8f0922 0x2f2c51485430cfe 0x161c1088647056a 0xe841e04211850e) (w 0xf441bc89af0162 0xfe448c40b1862e 0x2c434084910aca 0xf4433986690b0e)) (q (w 0x19fc34180270cfa 0x1a145e585450a86 0x13433584b30422 0x194143802100a6) (w 0x16f20b5c0b702d6 0x9c5a7867d0842 0x15142a1867f0d06 0x84259866d1796)))) (q (q (q (w 0x19ac05b8065050e 0x194c3414211809a 0x2f2c2a285430cfe 0x12cc33a821104fa) (w 0x1343358065016e 0x2e2c0f482de8423 0x149c22b84590d02 0x19fc34180270cfa)) (q (w 0x99c5e585450a86 0x1a141e885870cda 0xfdc0708a048513 0x2ef426c87cd04b2) (w 0x308c46382791312 0x12440138675081e 0x161c058868105a6 0x19f43398669050e))) (q (q (w 0x150c33f8683004e 0x1a141448bcb0a8a 0x13433584b30422 0xabc03282870042) (w 0x138a05bc0b702d6 0x200a0b5c4e10526 0xbf459742119576 0x1a02144c3010016)) (q (w 0x1f9c401867d0246 0x7a40f982110cea 0x84289804d0cd6 0x48e05b8065050e) (w 0x13dc68688b90d01 0x2d12108c8030f3a 0x6ac1088687056e 0x19f434180270cfe))))) (q (q (q (q (w 0x143c09187e70f3a 0x13433580210a26 0x15b42b88065050e 0x12cc4754027816e) (w 0x2de230806880cb 0x19e2091c46f194d 0x932013c04d004e 0x1bca026c1730a2a)) (q (w 0x2da433886bf144a 0x1a2108c0270d4a 0x5bc5c0428b88d2 0x12c42868a3c8527) (w 0x1a9214ac0270d4a 0x6b437c42b596d2 0x254438142c58d4a 0xb142a2853d0dae))) (q (q (w 0xa5437f86f30a26 0x170c37d86f90422 0xe3c2e24295804e 0x1a942588a3c85bf) (w 0x12c44a6438f8a0e 0x1b5c112835887b7 0xad433883db0a8a 0x1c04108838f0dfe)) (q (w 0x1be435286fb052a 0x6b43524295804e 0x6dc4a942b58a1a 0x9e44c4886d0fae) (w 0x1be415a85430dae 0xa54108842d0dfe 0x27d43eb42b5804e 0x14fc36b8c5b10da)))) (q (q (q (w 0x15cc32983598e06 0x9f425886f10a26 0x84401386a50de6 0xf6e0658854871f) (w 0x22cc3de833101f9 0x148418886fd08ae 0x138427484fb137a 0x253c1ed83c1071a)) (q (w 0x1be418b85070de2 0x25d437c43db87a2 0x32c223825a881b 0x12c41ed8421081a) (w 0xf4437c83170a0e 0x14c162827906b2 0xe3c38085070dea 0x84437c8295056a))) (q (q (w 0x9c37980270d4a 0xa1c0758726852b 0x47c0b140eb8de2 0x1f5c187840b067a) (w 0x21b44858025076a 0x19c45b480eb0dae 0xf5435286f100a6 0xa54108883104fa)) (q (w 0xc0c2704025804e 0x9440484f707c2 0x844418827d07aa 0x1bd414a85830dfa) (w 0xed2012c5c3004e 0x9f4329842d129e 0x9c1ea86f1004a 0x9610882951062)))))) (q (q (q (q (q (w 0x19c4012893f0421 0x9601386a516d2 0x92013c5430dad 0x1b2a012c21104f2) (w 0x1b42029c5110a1a 0x1cda029c053195e 0x3ae39c873d0d62 0x2a6a0b1c0530ee9)) (q (w 0x1d62108c1d3034a 0xa5665686e90a8a 0x359c190855d0651 0xa5416682eb02b6) (w 0xad60128aab02c6 0x19f2162c0531295 0x2a7a181c6770142 0x1caa194c2cd0416))) (q (q (w 0x2efa1acc72f0a82 0xad416282950652 0x3ae0758013004a 0x1a0415ac0df0499) (w 0x5cc373821b007e 0x1cb2162c5830d9e 0x56c5ac8d671366 0x1d3c16282cd05d6)) (q (w 0x160c0298aab0ebe 0xfc15a8684858b 0x15fc41a86eb0436 0xe3e5ac81d48653) (w 0xed65df81e9041e 0x20b465f87650652 0x12cc012857f058a 0xb1607580530026)))) (q (q (q (w 0x5cc03284bb1941 0x196555873b0d8e 0xe3a194ccd10499 0x2efc17581e902b6) (w 0x5cc03286df059a 0x86c19440658d8e 0x1b7a194c6c702e6 0x1944168329076a)) (q (w 0x1b1c39e873702e6 0x9407582c50e72 0x9fc02980130966 0x334c33f4065804a) (w 0x2ae454940eb8e56 0x5cc44980ea858b 0xc5c36243298966 0xca436684230882))) (q (q (w 0x334c33e43298966 0x14c19486cb0e52 0xe3e2a0875c8653 0x10c439743b58a76) (w 0x115c19486d10ea2 0x14c00984b3058a 0x1941da81628653 0xed618b896082c7)) (q (w 0x1d44397868307a2 0xca40b186d10eca 0x1a0a194c065004a 0x5cc125872f01be) (w 0x97c0b186d10ea2 0x58e02980130652 0x58c39c8a3d0e79 0x58e02980130966))))) (q (q (q (q (w 0x5cc2118b170589 0x1d543b3875d0653 0x14c25985790daa 0x1cda1edc3cd0506) (w 0x1ce4363873d0652 0x58c1e6828307b6 0x12cc012805300ca 0x9fc17540538026)) (q (w 0x14443624065859a 0x3ac36641639a4e 0xca616585a481d7 0xf6e30884ed0e65) (w 0x12cc07581631479 0x334c34140eb8026 0x3ac36880130e5e 0x1d5c555875a81d7))) (q (q (w 0x2d7414e41638eba 0x1b9c0d5821b1316 0x104e1418aab0d9e 0x10c6126816f12cd) (w 0x20b410d803f01be 0x104c41586d30dd6 0x58c2b485670026 0x3ac2c1857f0af2)) (q (w 0x104e012842f00a6 0x1c8c1e680b70ec5 0x1d92223c5790b06 0x111c209875f1556) (w 0x10bc01285830afe 0xa72209c0eb00a6 0x262c32c8679020e 0x86c0d585670506)))) (q (q (q (w 0x20b4668843088bf 0x1cf410d856908be 0x15dc05b873a8863 0x10c405bc741079a) (w 0x1c2c39c86c70dbe 0x10bc00980250826 0x20e2209c0eb00a6 0x1b3c340872d01be)) (q (w 0x2efa218cb591556 0x31bc398445f84fe 0x111c032815b0862 0x3ac00985830afe) (w 0x9421780530826 0xa2e385828a8863 0x20b4223c27f1681 0x1c2c05b842f0516))) (q (q (w 0x14c07584130862 0x5aa029c025085e 0x2eb432f40b789ee 0x15ca075c6e50cfe) (w 0x19ba145c4b30f5e 0x1514209c6bd144a 0x2d5430c443181d6 0x2d5430444838e9a)) (q (w 0x120e24185450dc6 0x14c2e180b70515 0x9fc4c5428b8026 0x19fc409865e8977) (w 0x25e2276c6e50d9a 0x1bac33784f181be 0x13b42a286bd0dc6 0xa2c01f84bb0f5e)))))))) (q (q (q (q (q (q (q (w 0x9402985c3016e 0x22c464a882a8517 0x15fc41a81730eb6 0x170c05b828b10ba) (w 0x2de02980130966 0x1f2a145c7ad1295 0x11a465344ed84fe 0x9414584ff8506)) (q (w 0xa2e05b80530026 0x66c280c18f089d 0x145613f82ef0a23 0x148637585450eb5) (w 0xf4429082831011 0x1514337455d8792 0x2d6421845a58cfe 0x12ec0098aeb0863))) (q (q (w 0x169c0ad84308b4f 0x9414584bb007e 0x13fc416428b8026 0x174c41544bb89da) (w 0x4c5ac86eb0cca 0x12ec0ab815b09fe 0x9405b828b0afe 0x1dc4d940b780a6)) (q (w 0xa2e3a686190e56 0x333c65f817306b9 0x4c181841f0fe6 0x2efc28e81e91ace) (w 0x2dc032815b088e 0x1442181c02500a6 0xc0c1908b9f09b6 0x2dc22382cd177e)))) (q (q (q (w 0x1a02181c02500a6 0x9fc181435d98f2 0x207c4164303804a 0x2dc1668303088e) (w 0x2a5205bc053004a 0x1f2c01243038416 0x12ee012827f088f 0x304227fc53f0dc9)) (q (w 0x169e20f817512fe 0xa0c0ab82d71361 0x16f601284bb016e 0x56c2de8d61007d) (w 0x2dc01284bb02ae 0x171608389448b7b 0x56c33386210d0e 0xf34376830302ae))) (q (q (w 0x2dc01285bd0af2 0x151429e87c48607 0x8246b3828b0eea 0xa2e00982db006e) (w 0x182430c88e70c41 0x12cc2b9855312ee 0x10841e481cd0026 0xa2c5758515152e)) (q (w 0xa0c1758a95007e 0xa2e01280b70606 0x14562a2853d0dd9 0xa0c175828b05ad) (w 0x1d8a145c0b7004a 0x3fa2dec5830af2 0xee628183b90762 0x140e07f8a4701e9))))) (q (q (q (q (w 0x1841888319001d 0x16e427283f106be 0x31409a813d0276 0x170c2298503018e) (w 0x22c1dc82eb02d6 0x6640cd818f0712 0x2940dd84990412 0x9413f8025134a)) (q (w 0x1af42a286cc818f 0x4c21887748277 0xfc3d680c715d6 0x16f41458053004a) (w 0x1d5a063c0b70606 0x252a09ec6e70356 0xfc0e685bd0862 0x31c0ab815b0b7a))) (q (q (w 0x2dc00980250606 0x6ee1e683da818f 0x56c0ab828b97d2 0x9425d820b0002) (w 0x2a4a181c0c7016e 0x66c6b383b9950e 0x10c64d285bd0412 0xca41048d6107b5)) (q (w 0xc0c21889a50b7a 0x10c601280b7018e 0x1a1a24cc5bd0ae5 0xf6a25dc67f0a7a) (w 0x55c0ad83db8002 0x31c18185bd0862 0x1ec205bc025016e 0x174a063c61300ee)))) (q (q (q (w 0x1964181c67916b2 0x252a218c15702b6 0x329c39f882d0a16 0x26942a2827f0336) (w 0x140e39c86df0862 0x16842e6c5170e49 0x13b439d85030e82 0x4c01286df0862)) (q (w 0x2dc363873900a6 0x14f42e687a280a7 0x1cec01280650e82 0x4c259802509da) (w 0x14c05b86c70e72 0x1b1c668815280a7 0x56c5ac80b70cf2 0x14e009802500a6))) (q (q (w 0x1f2a032c0010e49 0x171432f40b784ea 0x10c6372867f0c32 0x13b64a587b11001) (w 0x182436e855d110d 0x10c427685450dce 0x2f7c6538b59105a 0x2dc575819b031e)) (q (w 0x9d44c582ef03d2 0x140e0b686a2816f 0x261c23280ed0345 0x1e9428140ed8306) (w 0x171430f45038026 0x15fc41586eb0cca 0x2aac21884b30a06 0xabc4c5815b16b2)))))) (q (q (q (q (q (w 0x4c05b82e901da 0x1686029802504ea 0x16842a284830db9 0x56c21884b301da) (w 0x9d44c58013016e 0x94105802500a6 0x120e543858a8863 0x9d4009816d0f69)) (q (w 0x157420f416d804a 0x5b414a85450dba 0x120c15780eb0966 0x56c5ac84311ace) (w 0x9d44c58013016e 0x1a020b6c053004a 0x120e2c18b5d02a2 0x56c2188b5902da))) (q (q (w 0x14c13a898b016e 0x307a0b6c013004a 0x1ed22aecb9f09ee 0x262c07580130f62) (w 0x5b4174855d03d2 0x56c5ac84311ace 0x14c0128275016e 0x56c53e40b78026)) (q (w 0x10c605b8be882db 0x4c25980ed0a05 0x3ac2188515055e 0x2d641748157016e) (w 0x14c13a816d05de 0x1832076c013004a 0xf340b186ed074e 0x3b42b3857f0af2)))) (q (q (q (w 0x4c17782e9055e 0x14c13a84b5016e 0x3b6012820b004a 0x19fa1d3c3530049) (w 0x1ec4337443182a6 0x14541dc84ec8a07 0x96c0658b590862 0xbbc0f4819b031e)) (q (w 0x16f413a801302ae 0x2cd437343b99ace 0x29bc12d816f111a 0x140a218cb5906ba) (w 0x12cc5ac84310f36 0x14c13a83b901d6 0x2dc07683a7004a 0x414540b78026))) (q (q (w 0x9d40b6898d05de 0x14c13a8b410416 0x3212075c0b7004a 0x9d443682cd01c6) (w 0x89454f8b1501db 0x21b4259871304da 0x56c5ac8bbf03d2 0xa2e13a82cd05d6)) (q (w 0x9b40768225153d 0x3b613a82cd10da 0x15042c180f10ae5 0x318449582a10bf6) (w 0xc0417f800b0e0e 0x21b425980e301da 0xbac0ad8b591ace 0x2c541458275059a))))) (q (q (q (q (w 0xbac0f4815b16b2 0x4c25982cd177e 0x2dc012805304ea 0x312c32b40f181d6) (w 0xbba136c72d0e66 0x26341a985bd07b6 0x2b64136428b84ea 0x66c0c78a71058a)) (q (w 0xa2c13a898d06a6 0x14c05b80eb01e2 0x171433c40b7804a 0x1ec2075c1570cb2) (w 0x1dc07582ef03d2 0x3c613a816d0c26 0x9d4032c06505dd 0x3c436f8b410416))) (q (q (w 0x1ce401282750026 0x3ae075861281e3 0xa2e13a82ef02b6 0x56c17582af1689) (w 0x7a40d5854504ea 0x12cc39c86df0516 0x1b7c14581e9018e 0x4c0298739004a)) (q (w 0x2efc03240c7816e 0x40c12b4065804a 0xd4c17582cd031e 0x96a081c02504ea) (w 0x4076828b831e 0x31c03287250206 0x9d405b870b01e2 0x92029c02500a6)))) (q (q (q (w 0x1aec01f406595d6 0x1a0a05bc64716b2 0xdac20f40c78a86 0x2dc5ac803f0ba6) (w 0x66c4c58d670966 0x289401f40b785de 0x2d6405b86bd0cde 0x111c0328b590906)) (q (w 0x196012898b0026 0x1b7c32c8aeb0605 0x94009898b00ca 0x1b54512868680cb) (w 0x73429f8498816f 0x2bac5ac80b70826 0x9400984b3007e 0x2de03284470b7a))) (q (q (w 0x15dc25989f1007d 0x1b7c29f86c70e76 0x111c03280b70e82 0x13641fb40658026) (w 0x6e44638a5b00ba 0x298c24087f1070e 0x2aac144812d00fa 0x82c05bc4911846)) (q (w 0x3c60ab82d681db 0x3c4174820b0049 0x14c032815b01da 0x174c34340ed804a) (w 0x2f92078c6ed0cce 0x28633780a10a86 0x56c01f81cd0ae5 0x171c35e4103804a))))))) (q (q (q (q (q (q (w 0x55c0508a2502a2 0xfc009815b16b2 0x28601280530206 0x186c3408b5d1289) (w 0x3b40ab80a10b06 0x12cc012806502b6 0x3ac36f40a18026 0x1940ad80a101d7)) (q (w 0x14fc3b34065804a 0x14ec37440a18a86 0x184a050c0a10dda 0x1b7c33c86590b8a) (w 0x9413f806481db 0xb2c0ab82ec80cb 0x4b638389088207 0x13c05680db035d))) (q (q (w 0x4b41a981ba809f 0x117c17780010206 0x117c17780010e4a 0x194012820b04fe) (w 0x3f41d985b881b7 0x40406582ad01ea 0x7a4563815102a6 0x12cc177819905de)) (q (w 0x26342de83db04fe 0xb341a98b5904fe 0x1ff439240fd932e 0x36c009899701fa) (w 0x3f6012835300ca 0x1a1430088970ced 0x1efc2b141038d02 0x2a6c15383eb07ea)))) (q (q (q (w 0x2d642598ac707da 0x66617481e90026 0x195c399831f0c21 0x26340cc80010e5a) (w 0x9fc1a980fd05d6 0x94029806501b6 0x279c070800e80cb 0x41c2ff40db84b2)) (q (w 0x3f65ae81f50c12 0x19f20cccd1d0db9 0x12cc33b88451346 0x15dc11841af8b7a) (w 0x1cec39287410e6e 0x54c0d741b98dbe 0x2f7c06582450372 0x63c259825b04ae))) (q (q (w 0x55c16882ef0416 0xd4c5ac898904ea 0x40e0a98102835f 0x96c06580ef0b16) (w 0xd740ea41b996b2 0x5420ddc4b316b2 0x7540dd8b5901fa 0xb5c5ac81b902de)) (q (w 0xbbc05b80eb0966 0x6bc16b835304ea 0x9402980650026 0x19f40588684816f) (w 0x19a433986810cee 0x2d640a987a50966 0x329c058c82d01da 0x2f7c06584cb048a))))) (q (q (q (q (w 0x82c0cd818f04b6 0x14c0d782d7016e 0x4c1a9898904ea 0x2c205bc02500ca) (w 0x3bc26582451526 0x63c12d8bdf0196 0x250c174820b0336 0x14c00980b705d6)) (q (w 0x1941a9898904ea 0x1fec39740b1804a 0x100c08f873112ca 0x1ccc39287c9025a) (w 0x82c17780010cae 0x9d44c6886d1312 0x18205bc2cd055e 0x47c0db87e31996))) (q (q (w 0xb3405b8a6b001e 0x262413a886d067e 0x2de5ac810280c3 0x181435a8829110d) (w 0x3cc3ec40b7816e 0x9b439240b7816e 0x3bc54980b70002 0x63c538825b0196)) (q (w 0xbac174820b0336 0x2c4436898d00c2 0x9d44c483530116 0x6012805300ca) (w 0x60c2348ca717bd 0x14e2488a4e804b 0x5e43118bad0c59 0x2b6a030c1c70002)))) (q (q (q (w 0x2f7a030c0610332 0x1f42ac81951342 0x82c16684c5098e 0x186166806080cb) (w 0x22e1758c6505d1 0x1860e3800100c2 0x182058c3170e9d 0xf6433f406184e6)) (q (w 0x22e000808a816f 0x5744178d4700c9 0x22c4fb820b05de 0x189434283dd04e6) (w 0x1960e3800100c2 0x1946528a090b15 0x184139808b132e 0x7a459e4061838e))) (q (q (w 0x9cc17582e902b2 0x196259806105a2 0x1a040cd8bed110d 0x180417480010416) (w 0x9cc16882eb02b2 0x18603281c700c2 0x19c431781790de5 0x71c000806100cb)) (q (w 0x22e2cd864480c3 0x3ae20d8b530e65 0x100c5b281790c45 0x106c0e380010116) (w 0x100c330408b81d6 0xf4c39940eb8ec6 0x312c31f40ef8c8a 0xf4c13640f38c46)))))) (q (q (q (q (q (w 0x1ee2079c0ef01e6 0x5645cc40fd8416 0xdcc07e41038412 0x4b6081841f159a) (w 0x32c0a98bd70c49 0xf2448a819504b6 0x9cc0e38001025a 0x29ba096c10316b2)) (q (w 0x6540ac825b16b2 0x9cc10584c705de 0x4b44ca841f06e6 0xbba0ccc1c70002) (w 0x2b320d7c20902b2 0x265413981af0332 0x6660e38001025a 0x6bc0cc8b430c01))) (q (q (w 0x4096899504e6 0x29c461a412d838e 0x666139818f0336 0xde41b980fd01d5) (w 0x3ae096841b083e 0x3ac5f6846f01e5 0x4b413981c70002 0x2654096808a81d7)) (q (w 0x22e07581c70002 0x1d82075c3d30c75 0x192079c72d0a12 0x18404581c70002) (w 0x19628a84fe80c3 0x2024577847307c9 0x1514373408b994e 0x124461140fd8eae)))) (q (q (q (w 0x6e60148900825b 0x6ee694838f0ecd 0x19628a80650eb9 0x73637185450e99) (w 0x8c628285070ea1 0x9b630e85050c3d 0x1d7213ac37b0c39 0x1d82144c6ed0356)) (q (w 0x1d3a150c75f0a0a 0x1b72162c75f0a1a 0x63c1744047808e 0xa2c5df430384ae) (w 0xd7623288828517 0x28e436e438f8416 0xece0c18d0e874f 0x1cca1dcc15b12dd))) (q (q (w 0xb6c03043d98a76 0x18fc1e9872c87b7 0x104e5ec872a87bb 0x10c63a785130e59) (w 0x111e31683d30db9 0x1db222fc4030ff5 0x8ec2cc4483838e 0x13b605d8c388933)) (q (w 0x21e227fc5171985 0x142c2db45038a12 0x1436285889e8a0b 0xaea28ac27b0b15) (w 0x9ec01242bb8966 0x15762bf8524804b 0x30d2256c4ad1119 0x15a428d458b84ee))))) (q (q (q (q (w 0x166655589088a37 0x1382254c4a9115d 0x15fc4b6459b8852 0x16de2c088628b43) (w 0x12a22dcc581117d 0xc345da44a98a82 0x171e27e83e48b8b 0x1b8a2e6c3170cf9)) (q (w 0x150c30445d1862e 0x150c31645e38c3a 0x292c31b45e78c82 0x151431645eb8e4a) (w 0xbfc27045ef8c7a 0x183643886dc8c0b 0x1c12314c19b0b15 0xf5c31e46539a2e))) (q (q (w 0x5ec40a46558e56 0x1a46111800e8cd7 0x1a6636e83d10dbd 0x1a8e25284af0e9d) (w 0x18fc34089330cc1 0x6244278baa8d6b 0x1aee680872a8d73 0x292a36cc4af0e6d)) (q (w 0x1ad437346dd80ea 0xf4439946b58e5a 0x12bc3aa47278e82 0x31e063866e8e6b) (w 0x1cf23a2c5430dc5 0x1cea3a4c6df0a86 0x1d663b0872d07a2 0x1d943b6c5430dd5)))) (q (q (q (w 0xf4451c86988eeb 0x1baa3bac7490eea 0x151432a47798d32 0x1b7a306c60d0a42) (w 0x151439c4655916e 0x3a3cdc6df0f2f 0x2e45f8479d8362 0x2eaa3d8c0e5001a)) (q (w 0x20c2da47b583fa 0x1efe13789488b6b 0x336a3e2c1b118a1 0x1a4415447cb84f2) (w 0x3140aa80f48f9b 0x1f760da89528f9f 0x1fb60d982230559 0x12e620f84b905c9))) (q (q (w 0x24ac05e817b0f31 0x1bec2a086fe8ff7 0x12e625c85728ffb 0x3a3e7c03b0f9d) (w 0x1fb40d9848905fa 0x20061008c2e8fdb 0x1d32401cac50f99 0x3324399480b8956)) (q (w 0x18f42a086409027 0x1d442a0874c904f 0x306429f85d09053 0x202e257880a8ba3) (w 0x1f6e49b85450fb5 0x30605f80c109cd 0x79216fc39105bd 0x12640e44391832e))))))))) (q (q (q (q (q (q (q (q (w 0x181c59386bc8393 0x2c9c3b044998daa 0x2c82417c61f0dd6 0x20de18082ff001a) (w 0x1d5a26ec4dd0d7d 0x17fa422c4ab094a 0x2c9c338484980ea 0x1882428c6810c02)) (q (w 0x12ac37d485580ea 0x218e25786f890c3 0x1ffa438c213119d 0xd54260487388de) (w 0x21de255873886ab 0x1a0243cc49114c5 0x161c37e487f86f2 0x15f434048898b06))) (q (q (w 0x15fc39c488d8d0a 0xa1c00981ab028e 0x7be0f785c29127 0x225e5d189a91549) (w 0x17b244cc18b15e1 0x2043dd489f82fe 0x7a41578b6a915b 0x4443a048af85c2)) (q (w 0xbe437341118b7a 0x22be45782e48b7b 0x2daa458c9450c0d 0x22e616681b303fa) (w 0x316228ec1970a39 0x1d6a45fc9d700ba 0x2dfc12d48cd8956 0xa40f348d382f6)))) (q (q (q (w 0x23561118255001e 0x1d9a471c02918d5 0x160c2bc875f1556 0x23ae1c8801291cf) (w 0x2aca47fc1e30025 0xa0455c890988de 0x1812485caab08de 0x125c18886058602)) (q (w 0x19b2489c90f09ee 0xf0c0e4ccb10392 0x24fe0e48152924b 0x18aa1b8c31706e1) (w 0x25d24a6c6250bca 0x6540f049518ad2 0x259666f861092a7 0x1d441be80751365))) (q (q (w 0x1a0c30e872f0ebe 0x259e189836e86fb 0x107a4b6c1fb05c5 0x2eac00949838ad2) (w 0x19024c3c25f03d2 0x261c170498f85ce 0x25624c3c2e315ba 0x5bc12d89918196)) (q (w 0x10ba4cdc08103aa 0x2ca40cb843d0cd6 0x2ddc0da842e887b 0x2ca412b80e3163e) (w 0x2040098189107e 0x73c66b86d10e36 0xefc341815300da 0x335c3688bdb04fa))))) (q (q (q (q (w 0x1ed40e747a78f4e 0x15a41ed80130e36 0x1b4437f82770e7a 0x73a3dac40919ae) (w 0x29bc34149a19756 0x26b61bc84f29353 0x1c6c66b89a10da1 0x26b41e488fa9343)) (q (w 0x23ee39e87b51342 0x81c30e80751351 0x1a0c4d088fb0ebe 0x23ec59481ce91f7) (w 0x1b4413d8cd70da2 0x65c65e48fb99ae 0x23ee47d84089343 0x26a6001800901c9))) (q (q (w 0x1a0c47d8ac90d6d 0x26c615586e8935f 0x2b4025801f1645 0x54c0a881d503a6) (w 0x260c39e404b846a 0x30b402081bc83a7 0xaac0d281d7003e 0xb04374876700fa)) (q (w 0x1a6c38c82b10586 0x2040e983730ae2 0x2b408087b503d2 0xabc47d86b713be) (w 0x41411c82c88083 0x2b42b48cd90b22 0x26c211cc59513be 0x7c0eb81a5051a)))) (q (q (q (w 0x1045728ae30472 0x1c643a382e1055e 0x2042b885690d36 0x7ac39e81d306ee) (w 0x1adc4ef81010f6a 0x33a428d401f91f6 0x1314477892e8083 0x1c6c11880410ece)) (q (w 0x1ed439e87190e8e 0x9c406782408083 0x172c2df839d0082 0x1d1c57285950b3e) (w 0x1b442b8869b0e32 0x7ac0f489af19ae 0x97c05688fb0d6e 0x1902020c7b505ba))) (q (q (w 0x7c020826b0002 0x9d41b987b513be 0xddc47d86b70102 0x54439e81d306ea) (w 0x7e47d86b70102 0x106172804b05c5 0x15a434d87190e8e 0x1adc04087b50ae2)) (q (w 0x7e341801f11f6 0x7c025c7a70e5d 0x33e2018c0a803f 0x1d7c39e837903a5) (w 0x10200fc04b003e 0x7c2b940418102 0x74e0048a348097 0x1d92118ca0f0ec9)))))) (q (q (q (q (q (w 0x96a11cc57f11ce 0x6cc0bd825711aa 0x16a446d86fe8483 0x2dfc12081e903fa) (w 0x159c38d866b02f6 0x7fc1be426b8366 0x2dfc62a8c8115a2 0x1c6c46988e302f6)) (q (w 0xdf2138c26b085e 0x10bc10081ff0766 0xc5c4dc428d84d6 0x26243a8864117b6) (w 0x1c6c111800f1742 0xac634181b1003e 0x17e40708a4b0c81 0x79412e806d0052))) (q (q (w 0xac40bd86830e5e 0x10bc0d8872f051a 0x263a12ec26b04e2 0x5ec65e81e504f2) (w 0x268412e86830e5e 0x88c638425d84ba 0x9c61128c5084d7 0x96c12c81870d21)) (q (w 0xac608e800e851b 0x962164c3d3116d 0x62422a42dd84f6 0x18603086f486fb) (w 0xf1a0c6c18d138d 0x1302149c24d0526 0xcbc1f2445588de 0x13f4197c0010a6e)))) (q (q (q (w 0x130c5568201032e 0xf54418851b88de 0x167e37a88890de2 0x11522dfc00107c9) (w 0x20c437a88890b3e 0x1cec22a88308b3f 0x11562cf85870b0a 0x130c1008197065d)) (q (w 0xe0c159432f88de 0x1cec385851a8567 0x167c22a85870b0a 0x23aa22ac3d51062) (w 0x1cda28dc06d0102 0x167e189831708a6 0xf12335c51b1495 0x6441e485690b3e))) (q (q (w 0x14cc13d86c701aa 0x2a6431b8725097a 0x161439d84971332 0x115438583d50dea) (w 0x27e436344bd9062 0x21cc22286370cf2 0x10fc188861310de 0x20c425f84bd09fa)) (q (w 0x1cec24884970e16 0xf5422a86f50b0a 0x11bc5b184c6897b 0x167e385854c897f) (w 0x184c03b8a4b0e49 0x131c100820d0026 0x18dc25e867908de 0x161439d84970b3e))))) (q (q (q (q (w 0x20c41ea84550dea 0xc4c2268b7a80ef 0x12442b4842f078a 0x222422a83d508de) (w 0x19c406983d31062 0x12f603b85870de6 0x12f465381910cd5 0x22241ea846f0ce2)) (q (w 0x1dc2c386f31062 0x125c378854d0c5e 0x115403b88890b0e 0x10b203bc83107aa) (w 0x11843e843d59772 0x104620884dc88ab 0x1c4a25ec0c901ed 0x1f444e944dd8f0e))) (q (q (w 0x212c217459f88c2 0x19ae23788251392 0x2eba34dc0770ae5 0x2a6a3a3c4910f0e) (w 0x9ec21247a788fa 0x1ed60d988ae884b 0x11364e983250899 0x1a8a418c85f13c9)) (q (w 0x24a2444c8450852 0x17023bfc2e10efe 0x1b7431145c184e6 0x239e1008d128dbb) (w 0x23ae12d8a470a6d 0x6cc1028b7f05dd 0x1ddc3da801291f7 0x5423bbc2db00ee)))) (q (q (q (w 0x2c2a497c67712ca 0x263e0d989838402 0x2fc40a0809701ed 0x28bc53c80f4812f) (w 0x4d403b86f30072 0x40433b82af0596 0x54a01cc131022e 0x46c01f40f58a36)) (q (w 0x31454380fe822f 0xdcc0c881b10f92 0x29c0f281e319ba 0x1dc01d872502aa) (w 0x40ff803f0652 0x26604c81328283 0x309a099ca2b0289 0x4fc2078525112e))) (q (q (w 0x1cc43d687eb0266 0x26405480671532 0xec0aa87070792 0xfc19486f300ee) (w 0x1f2406281ff022e 0x3fa033c083010a 0x3140338097013a 0x50404280830f92)) (q (w 0xec0aa87070002 0xfc19486f300ee 0xedc0644067822e 0xc3419684bc812f) (w 0x1cac28b86cc8133 0x14cc26d844e813b 0x18d208bc197031e 0x45c1a3413380ce))))))) (q (q (q (q (q (q (w 0x97c1578ca70552 0x249a08bc2e505c6 0x15a417281170486 0x71425f411788c2) (w 0x45a09fc4f7104a 0xfc3d686770e0e 0x45e3628cd7006e 0xb94279825f1369)) (q (w 0x45c396837908d2 0xdc3d685690e4a 0x506016831a822f 0x227c6668b0510c9) (w 0x25ac19041c582fe 0x11d43838a9109b6 0x1664396848d09d2 0x7142b685690e0e))) (q (q (w 0x50c01b8ccd007e 0x14cc3628cd7194e 0x277a121c7ad0502 0x90c37943b78392) (w 0xdc23481170487 0x2a44666444f8f5a 0x113c395842908d2 0xdc38381170de6)) (q (w 0x45e3628cd70f5a 0x335c383842900d1 0xdc3d684690d8a 0x11a43838068889f) (w 0x1bcc5f48ae080d3 0x11a40f48ccd104a 0x1cb40f98242891b 0x11a40f485bf10de)))) (q (q (q (w 0x4c227848d013a 0x1eb43628cd7022e 0x4fc1ae4243806e 0x2f0c37981f30e5a) (w 0x15a412184f90e4a 0x45c0f486c519ae 0x4c01b87ad08d2 0x2fa44404243889e)) (q (w 0xb448b88250286 0x27421081a503ca 0x21645858bef113e 0x15c423482431a2a) (w 0x335c3d680370ada 0x27608b81e90d8a 0x45e19381410721 0x33dc3998825194e))) (q (q (w 0x1cac234817f113e 0x2d9a0e2c1c500ee 0x10a411e82438366 0x12d401f809d038a) (w 0x1a62148068838b 0xb34399853d0f45 0x1dc56e86f2889f 0x129c034872b089e)) (q (w 0x27415781c50d56 0x207c39941c5807e 0x1a449d872b0a7a 0x2164009444f896a) (w 0x1bcc22784a71972 0x1caa0e2c1c5013a 0x329c034873317f6 0x27423481c50502))))) (q (q (q (q (w 0x71604e857280d3 0x128403487310afa 0x113e399872b0a7a 0x1b413f893f0ced) (w 0x5fc0fe8865177e 0x84c190448d807e 0x1b1431a8269119e 0xfc1668731013a)) (q (w 0x157225ec6770002 0x123425e47a389d2 0x24ba246c44f00d2 0x226430844bd8202) (w 0xb9408e81fb0f92 0x5fc41884db0552 0x22ac398857d0362 0x12d46008013173e))) (q (q (w 0x22ba440c7310afa 0x300435548978e0e 0x15f444088971157 0x259c22948818e62) (w 0x2c2c0f3819b00da 0x72c125489782fe 0xfc4538880925f 0x1bcc22787310afa)) (q (w 0x113e034848d0fd6 0x10a40318511177d 0x1236000863480c7 0x10a45b88213119e) (w 0xfcc273406380c6 0x18c09486f287e7 0x1cc404e86c50cee 0x1aac01f844f00d2)))) (q (q (q (w 0x4a6134848c80c7 0x1a439886c500c6 0x5fc6878b0a80c7 0x10a403180698366) (w 0x22ba031c03f089e 0x22e403b86f30fd6 0x1c1c0d98b67169e 0x2cca227c4b5007e)) (q (w 0x1c92246c6f300ee 0x123429b83c9110e 0x7f40cb819b0c22 0x712288c1e903fe) (w 0x1ca425185770a7a 0x113c395873300c6 0x2e7c25b87308aef 0x2efc1668bcd04be))) (q (q (w 0x12de25a809d007e 0x229c25a88e9173d 0x27439887eb08b2 0x15dc25b86f300ee) (w 0x18c394844f0a22 0x2dfc1dd81e0896f 0x13dc40e8b9f053e 0x1bcc0fd848c8afb)) (q (w 0x15dc2be84b6891b 0xfc25a844f0a22 0x2c7401c8634889f 0x2b3c15382af05b2) (w 0x1234653853309b6 0x7f40cd80770de6 0x1b140ff861116fe 0x18c22785c30366)))))) (q (q (q (q (q (w 0x2dcc5674039807e 0x110a246c7070366 0x136c24644a38946 0x128c22c87311762) (w 0x7840b784210e52 0x64404e85c30366 0x170c0d9803903c2 0xe6031803f089e)) (q (w 0x1ab2227ccf50d55 0x1aac36286f303e6 0x56c462867688b3 0x113c362845912de) (w 0x1b140b9844f1206 0x195a227c6ab094e 0x54c0e4898d063e 0x2594308803f0cee))) (q (q (w 0xb34108431f8d56 0x25940fa831f0e66 0x18c35584a70c22 0x18e2278729007e) (w 0x18c4b7815b076d 0x4ca031c6770d56 0x8ba099c65704ca 0x423b41f58186)) (q (w 0x1bcc0f986c50e4a 0x22aa031c6ab00c6 0x54a108c06304be 0x18c13f81c9034e) (w 0x18e33b82110de6 0x1cba0d3c3b70ced 0x205a108c0630072 0x1aba18fc4950676)))) (q (q (q (w 0x14d21eac48507aa 0xc7c54c83d5153a 0x12942b983590366 0x1dc031809d0e0e) (w 0x18d43f5825f0996 0xfc37986c504ca 0x1cac1ac8cec87ab 0xf544098a32889f)) (q (w 0x8442658077013a 0x544036878c87ab 0x113c38387b488b3 0x1bcc10884cb07aa) (w 0xfc031809d00ee 0x150425081c487ab 0x160c392444f8e56 0x18a108c211089e))) (q (q (w 0x322421640398072 0x2a6c0d982cd16ce 0xf5410881b30072 0xe601f8063096a) (w 0x2302031cc45153d 0xd642b942118366 0x113e255821107ab 0x113a23bc57f0e49)) (q (w 0x1cb4108872b013a 0x113e23b803f0072 0x79422883250281 0x1216232817f060e) (w 0x274246c6bb0ae5 0x1cb455580770947 0x113c39888590072 0x1cb401f821106b2))))) (q (q (q (q (w 0x2a444aa444f8072 0x12de39884610e0e 0x1c1c29688f514b1 0x2adc0b445118e62) (w 0x113c25b85110aef 0x12de01c872d0e62 0x7a41028b330de5 0xe439685750a32)) (q (w 0x144601f81b31616 0x7a410285b90de5 0xd7401c872d0d8a 0xe439684b70a22) (w 0x220a1aec44f0e66 0x1ccc2ba81b3112a 0x26c64544b7840a 0x2dfc263888305de))) (q (q (w 0x8144a981e31936 0x195c22f87248a23 0x97c17482af0596 0x2741028511096e) (w 0x1ccc01c872d007e 0xfc0d984a288bf 0x220a251c7330aea 0x1c1c25189530f6a)) (q (w 0x15d401c872d007e 0x14643f586f30e66 0x12dc0f485b8896f 0x1cbc362845f0de6) (w 0x117e1ae844f1026 0xdcc19b885706d9 0x2fa4263806d0912 0x1cb425bc95303c6)))) (q (q (q (w 0x6cc24645118072 0x1dc654848d8a22 0x204c01c803f013a 0x117c398835d089e) (w 0x8140d98be88a23 0x144410284b70afb 0x1cb401f845f0e62 0x117e1ae844f0072)) (q (w 0x122404d832d1635 0x2e6414084c70a72 0x15f44a981e317d2 0xe4396803f040a) (w 0x274246803e896f 0x13ac39884b700ee 0x117c10084e90e66 0x1cb4227881306ba))) (q (q (w 0x10b21aec72f0072 0x10bc01c872d131e 0x19aa1aec03f06ba 0x12442b28b6d0ee2) (w 0x10bc21684650f7a 0x1bcc03b870711b6 0xe439689eb03d2 0x2db2227c42f085a)) (q (w 0x12442278aab059a 0xe4396842f007e 0x2a6c23e8a4e889f 0x10bc21680390e5a) (w 0x15d42a8445f807e 0x324c2458731184e 0x1cb422f82af149e 0x204c399842d0072)))))))) (q (q (q (q (q (q (w 0x33e4399445f889e 0x46c1fb448d9026 0xa1443783e50752 0x13a46868955032e) (w 0x1cc42aa855107f2 0x122c23d82d9091a 0x204c399842d085e 0x3432246c2af00ee)) (q (w 0x2f1c0cb84b78aee 0x99c49c45118e62 0xabc24685110a73 0x30b2246c6f3085a) (w 0x16dc30840438086 0x15744c980670a23 0xd74355809d0e4a 0x117c37986c504ce))) (q (q (w 0x33c32b844f184e 0x1bcc40987330e4a 0x33e2278c2708be 0x10bc38387770c21) (w 0x154601f845f0de6 0x154410687a7178d 0x117c246842f085a 0x1b1401c872d089e)) (q (w 0x97c0678731007e 0x1cb40678731096e 0x33e227842d0072 0xb8c17282c70265) (w 0x2744a541338d8a 0x3442163c35d0d56 0xabc15d86110566 0xfc61d85650de6)))) (q (q (q (w 0x1cb424886ab0e0e 0x1842159c1a50072 0x101c21f872516ea 0x204c46082b307f2) (w 0x1cb438382c706b2 0x33e067835d0072 0xe4396891b1025 0x12cc067809d0ae6)) (q (w 0x2741ea835d0d56 0x33e1ae86ab0966 0x1cc2159c5790e49 0xacc3998aab08ee) (w 0x33c03b80390e5a 0x1c944ca8bfc819f 0x131c1b982bb8e62 0xba40cf827f1556))) (q (q (w 0x1cb401f82cd0416 0xfbc27242c78072 0x3dc15d435d91be 0x25c0b0886f06f6) (w 0x184420787f10e4a 0x2ea466e80850046 0x8045b581b10f92 0x8e3838563151e)) (q (w 0x26619881610131 0x26207bc7a107ed 0x3dc08d811d17c2 0x10fc2ae8341132a) (w 0xc4423884c70e4a 0x13a439884970aae 0x2dac0d981b109f6 0x8045c987070402))))) (q (q (q (q (w 0x27438387eb0046 0x1cb4163803f019e 0x1dc425f40238072 0x13dc219809991f2) (w 0xe439687070046 0x4fc3924023819e 0x33c450807708de 0xabc16386f300ee)) (q (w 0x8e01180390e5a 0x1c1c50b843f0a21 0x7a421f84c681ef 0x11c42db82e50c22) (w 0x3dc24b813f8622 0x13dc27d87310fd6 0xe439686c50e0e 0xb1c3798077019e))) (q (q (w 0x4fa07bc0230d56 0x15842b1835b0e0e 0xc1c488413f8d56 0x16e41b981e9048e) (w 0x1c942728213083a 0x158c1fc813f0756 0x264398413f8d56 0x99c09f41618e0e)) (q (w 0x1bcc453856302c2 0x1cb406782c700ee 0x4fe362809d0072 0x4fc12f81230fd5) (w 0x33c01c872d01ee 0x2282011c023058e 0x8c39982b308de 0x3de37980390e5a)))) (q (q (q (w 0x88421385c90b75 0x91c1258443015e 0x71c09440af82e6 0xe4396846f0e62) (w 0x13bc05741238d8a 0x1b1409184b10a46 0x33c265809d050e 0x115c01187330566)) (q (w 0x1ca401f846f0e62 0xa3c01c872d08ca 0x8c39982b3013a 0x1cac35d8a028247) (w 0x1fe423289530366 0x8c39982b3013a 0x48c00980390e5a 0xabc07b4123807e))) (q (q (w 0xa3c35540f78246 0x1ccc15981c48247 0x128c5b541298046 0x3dc01f80230e0e) (w 0xe439684650e62 0x1ccc15981ac827f 0x4fc355809d0046 0xe439684650e52)) (q (w 0xaf416180ae827f 0x14f43958c470d56 0x1bcc3f5813f0ade 0x11940cf872905d2) (w 0x27414386c50e0e 0x8c39980cf0996 0x115c01f80390e5a 0x66c01c81c101ee)))))) (q (q (q (q (w 0x3de258878e815f 0x48c09fc0391951 0x27401187330566 0x10a428041238e56) (w 0x48c05780cf0e52 0x8344b286ac8247 0x7a409f86ab0246 0x48e01c872d0d8a)) (q (w 0xacc356813312c9 0x4ce36280230e66 0x54c0eb804f06d9 0x19dc094853d02a2) (w 0x7ac67a84c706e6 0xa1c38286930266 0x1ccc01c872d007e 0x12c409180af0046))) (q (q (w 0x722027c6c502e6 0x93412f812982da 0x1cb404e86c5048e 0xb2c17441338072) (w 0x100c123865704be 0xacc0b98373083a 0x13c3798725098e 0x8c399809d0426)) (q (w 0x2bc01f80390e5a 0x69a027c6c50246 0x25940ea406780ce 0x12c4033861103e2) (w 0x2c3a033c6c502e6 0x97c3f585370792 0x19c32b8403126a 0x2bc01187330de6)))) (q (q (q (w 0x4fe4ef867680cf 0x4a43964161847e 0x9fc0d341298072 0x4cc0b0824b0252) (w 0x2763628173013a 0x100c32b84bd13b1 0x2742638373083a 0x8c39982b300ce)) (q (w 0x2bc01f80390e5a 0x13e02787250246 0x1c1c44184290899 0x48c0278729098e) (w 0x1cb40678023015e 0x44c16c404f8072 0x1edc3e488fb055a 0x131c2da817d0136))) (q (w 0x6cc0f181e1188e 0x33c01180af1106 0xe439681230e0e 0x19e01f804f0d56) (w 0x2760f181d30111 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(9,1425454),(12,1012668200547274807223397834770),(15,16241320050),(16,12886425686),(17,16980033622),(18,1139547610426065079),(19,864793391291850816),(25,72846525446946367144100034),(27,15436529783),(28,12214739030),(30,954875284208885897),(31,12483739734),(32,2596420806301637351269552212951071),(33,163425615864559321056148561926),(35,128655343706198),(37,1089941486756053102),(38,463901001544753174),(39,12214517807),(41,1139543212648358081),(42,13624279181),(44,73148867577753135123136622),(48,864791742359535663),(49,76473487395749537106067631),(50,138554170097787),(51,12215001174),(52,1058472921193210031),(59,1572993),(60,1135007169910759478),(62,1139543212648169648),(69,9335174031210079256728),(70,553978492321456153),(72,76171514199764862173118640),(75,121506505072786),(76,1121530463808889026),(78,58639396293446864416669830),(79,463924093771718670),(80,138554706968699),(82,138555110088899),(87,15637856342),(88,1080990361923018823),(89,282270278373146871828672757766),(91,133056611442718),(96,133605830647955),(99,133053390217246),(103,16241836118),(107,1135039059975954544),(109,7158165463548002771082),(117,8486186877131357364311),(118,102265051545696),(119,1134990677303369817),(120,1135009371148746766),(121,136355548946544),(122,101715965894678),(123,463901001410535466),(126,1080992565912625264),(129,136902150955153),(136,16913399937),(139,977390532962934950),(144,851278746333962378),(145,12215263318),(150,9335137998015013798062),(151,1121530462466408600),(156,1080963972637327414),(157,1053944579600900150),(158,8855491099955487432747),(159,5771747350),(160,13423403151),(161,138550679928951),(163,9150639005139001606187),(177,8633945489401927565418),(179,95791751149925690718725642141360225866706697804922886),(180,1121528813870317752),(181,1099011914909302966),(182,1085473625417654417),(184,6936818042707483484191),(186,1134986279256858705),(187,1324114368627269638),(188,47831910178841),(194,6862981522973755818122),(198,1040455771018903687),(204,9298280515572252205233),(215,106115221397649),(220,8965959893569615552647),(221,138554707361915),(228,12215058455),(229,3288653839),(230,1053968769125146726),(231,16242229367),(232,8892326058356624605360),(236,7121289990348647784615),(246,9003105606937009897651),(247,1121530463339176129),(250,133055068422323),(264,9335137998015013806255),(266,851243555451494426),(268,136355885326525),(270,8670811983992216232071),(280,74962329553702372451516441),(284,1089977221353717857),(286,9335174031210683621558),(288,71031550081334360990408842),(289,9298240006267967332527),(290,1094503917570941062),(302,1089971726882660466),(305,133605830877331),(309,842273747041968275),(310,1117025758159495184),(312,1094477526070542475),(314,1089950282312065105),(324,9298212957725321977899),(325,9334921798841802350742),(326,58639802162356030840946826),(329,571996606812477373198469840918),(330,133056611958907),(333,1139543209359646895),(336,1117025764601946224),(344,873801142450077830),(345,8658067542),(346,4353823444802960932895),(351,106114617417881),(354,1090003066655006832),(356,62128917241881),(366,136901480038550),(367,19109680895795185690677187267669344262),(371,78620920111129),(380,7584096348),(385,869298094525046962),(394,531478088182734870),(397,13423403142),(398,8929066404872709161106),(399,1139539912099848367),(400,1053945679448522926),(401,60479381282886),(404,106115422724249),(405,138550948356126),(407,1121528814205829329),(412,1486246156249423882),(415,129206240559238),(416,128656552321162),(419,76171514199765411928932528),(421,1094503917570801798),(425,12953264273),(426,1085497268139434189),(428,133056611442774),(430,76473561196214090435281051),(433,128656552321195),(437,8560117965864955469854),(440,495452589698662414),(446,1040455772025577647),(447,4464643526331560509462),(450,15906709713),(452,16107839632),(453,139104932995102),(455,1135039612953878721),(456,101716570980494),(457,1522279351851835410),(459,990909029567119507),(461,133055135768722),(466,139104933011672),(467,133053390217302),(470,6457126129003051622456),(473,127008761110705),(474,463919145969704991),(475,100065759059999),(476,106115221364881),(477,1139547611231355047),(486,16913465473),(492,138546720432214),(493,869295341987176495),(494,1080947480969617497),(502,1139516821147566234),(505,133605830836379),(514,307039356319737415769300418588),(516,16644980855),(518,69520318709038622393761814),(520,1116998272919207993),(521,128653061865561),(523,131957100691567),(524,1121502422637977753),(530,1121502972125511855),(533,616564264050608348550455377970),(534,16242229475),(535,16242262243),(536,131956831346800),(537,1139547611231649980),(538,576527277119471671),(542,8929264566005965119638),(543,1085484072456175761),(546,136905372663961),(547,837753100084912186),(548,8597223194669492920498),(549,119309226336310),(550,1044962122311278786),(554,136905372786883),(556,8670811983992215298074),(557,123615100178952993743429638),(558,1044962121707233446),(577,1080969473349263407),(578,1085494518957342895),(583,1085474175173714095),(588,76169189644251362562154550),(590,9298244509318174605513),(596,517972787932512298),(598,481917598876090382),(604,316949526648496158049571446840),(605,138554169581598),(607,136905574195408),(612,1094503917571219657),(622,15839289450),(630,103366643605651),(632,36574359938868021761073183),(633,53332220182593),(634,13724936103172250435636),(639,391843957598109727),(640,127558852821169),(641,4722911482202070384665),(642,4464580493531110973495),(646,544983387358937113),(650,1139547609419432119),(653,101715965894671),(654,139104933011633),(656,1117021362931589240),(668,66524816048183),(675,15053101678128404447290),(678,1121528812058198169),(679,4722929499351238410332),(681,1135039063197180016),(685,134706416558269),(686,4464643554371925901368),(701,101713214709819),(708,14351864145614343323654),(709,9298280542513307066551),(710,14499438098204019736582),(711,1747451634491162658),(712,14942159955973048975366),(713,15089733908562725388294),(714,1842027226665943074),(716,1121528811387101368),(717,1099011915513651410),(718,100617059180686),(719,1121528813870399688),(720,8120967241),(721,100617059221646),(722,128655343706142),(723,9297861653864911741016),(724,846779546028261515),(725,842269899086766219),(726,133056611369071),(727,102158585702496302587871302),(729,15906463915),(730,1058442681200550027),(734,1080966171660615738),(735,119311240331438),(736,106115490046127),(737,15705358563),(738,14295900304),(739,9335174032308987035800),(741,14942313105852063088706),(742,126449676247070),(743,15052993570294320398402),(744,9298194943326745714759),(745,32437673631758),(747,19608425380136932850978873927885439042),(748,132506923581645),(750,1058466872805515403),(751,124804368777350),(752,80273610948643),(753,1089973374069727248),(754,391843957598208031),(755,1089973374606598168),(756,8744815161660094955674),(757,83569326415886),(758,136904701427878),(759,1053944577587634200),(762,80273610948638),(763,1035908187906162790),(764,1089951383434608754),(765,1080944184179867760),(770,16376553667),(774,9150639005137525235801),(788,9298280542510689738929),(805,123615100178952994280325126),(809,7919394838),(810,102262165405754),(836,436896998114123801),(840,7158178974346951868550),(844,102262702284858),(845,105561304514670),(849,16108011631),(852,626472924366164548418442690754),(856,70376462573671),(857,123615875086320927760424974),(858,1080966175620530288),(860,1040432681274704047),(876,15435948128),(878,5756068745971576832017),(902,1116972981198831736),(915,138546787590233),(922,138553901154415),(930,1035930177131929702),(931,1139543212648104124),(932,133053390217312),(940,136355548889177),(949,783705507583754289),(950,1116994970424639603),(951,62128917135430),(952,121510599205058),(953,1139547061341741273),(954,1117025760978100313),(956,136351924822074),(957,1117019159009239136),(958,783720353071489158),(959,463043376614463405585659584537),(960,1094503917638443206),(961,12282380438),(962,1139543212648366273),(963,15839617219),(964,119311240405195),(965,76473524203656097062863002),(966,1058448728514674830),(968,828762948495417479),(969,114907555831896),(970,76473524293741835720483018),(971,128651115626555),(972,842273746773524627),(973,128655343706208),(974,7158178969948368552070),(975,1058439924568932382),(977,9039449596550288441400),(978,16644882551),(980,70376328274008),(981,136351656632407),(982,16644489335),(983,136354878374007),(984,6936818041062578905222),(985,576527279267176528),(986,71031550081329409496195128),(987,8965991420966902775942),(988,136905372598448),(989,30238650343438),(991,4464621029226963279897),(992,1139547611231568050),(993,1139543212648317130),(994,102816284008587),(995,1121530463808848073),(996,80273610948694),(997,7969817682697042165905),(998,58639839069354975732777094),(999,6789108968389319221393),(1000,15571148995),(1001,1121502422369714342),(1002,1134987379708313724),(1003,864771402066083904),(1004,80273610948704),(1005,8633913976300372017275),(1006,129207784300683),(1007,1040432131049119914),(1008,138555109113975),(1009,129758144053387),(1010,105565331054656),(1011,12214788126),(1012,819735405792378934),(1014,581900129672843494267743715462),(1015,1040432131183337622),(1016,139103053611202),(1017,136351656386614),(1018,1116998272918749241),(1019,16643973216),(1021,8966135536155247370387),(1022,1089999765570019392),(1023,136904768684215),(1024,132503433502859),(1025,58639839069354977142194310),(1026,136351656632350),(1027,16107036702),(1028,1139547611231617208),(1029,15705358447),(1030,136903694680231),(1031,1139516821147631770),(1032,103366643826827),(1034,1058448728581857446),(1036,133053792837696),(1037,1085473625686343855),(1038,1139547611231699122),(1039,9335174031211019190460),(1040,9298280537558256320614),(1041,128651250065504),(1042,1139547611231748312),(1043,1089999762885664792),(1044,1089999768120156262),(1045,16644055070),(1046,16644964481),(1047,74962256091011093334261825),(1048,127008761045158),(1049,132506654916783),(1050,136351656714294),(1051,133603750527158),(1052,131948911706126),(1053,131957099716638),(1054,1044962120432017583),(1055,1040432130981970062),(1056,15435948062),(1057,15704383518),(1058,16108044399),(1059,53332220059665),(1060,702640708787601423),(1061,1139547611097555160),(1062,1089995916877168823),(1063,15503745190),(1064,8855301925682266202142),(1065,783706608773414958),(1066,1134986279256317967),(1067,15435948118),(1068,136904701657263),(1069,1053905541636317280),(1070,136354877939814),(1071,127008760971407),(1072,128655746261056),(1073,126456723005504),(1074,106114617491598),(1075,106115154436238),(1076,16241320039),(1077,1035930179346415643),(1078,842274297670213779),(1079,132505715417264),(1080,6604465833934066016281),(1081,136905372663991),(1082,4612231017210057261081),(1083,15704383584),(1084,1139543212648112304),(1085,517946946456313882),(1086,842261651407437968),(1087,131947905556510),(1089,1135039612953886896),(1090,1135039612953501872),(1091,62128917250065),(1092,133606770761839),(1093,6567734513308464062525),(1094,136355549028382),(1095,8633918497494601515146),(1096,12953551008),(1097,9150638998538911440939),(1099,1040427732599423056),(1100,1040428282691068039),(1101,96768768655375),(1102,4501523500931586908202),(1103,136904701427887),(1105,97315369525308),(1106,806209208243904534),(1107,103912439291960),(1108,752166012715458582),(1109,783688463341330488),(1110,30239724134425),(1112,819734300642762778),(1113,1139543212648243401),(1114,4722911482202070376473),(1115,7584096344),(1117,129207784038539),(1118,100617260572822),(1119,1094478076094898315),(1120,1139543212648317098),(1121,576496490391207965),(1123,1139544862318485724),(1124,864757652734271518),(1125,1116999922856960055),(1126,136355146301551),(1127,4353683833214512390169),(1128,4353949547791953354774),(1129,100617059385494),(1130,480377259277109102104450097290),(1131,132504104698039),(1132,96218408689806),(1133,103912439291952),(1134,6899884008972030058552),(1136,73148646009691107638010030),(1137,824254950485975175),(1138,38690090871215907775381529),(1139,97318524018774),(1141,9187523493234663153830),(1142,990902980709662867),(1143,1085494517279621265),(1144,16175169744),(1145,977397681063780546),(1147,70424282919606135317520431),(1148,16712106200),(1150,684627416971264024),(1151,96768432914478),(1152,1094477526070509718),(1154,1094477526070542490),(1155,436884901674221593),(1156,136905372664001),(1157,136905439977665),(1158,9335137998014409965762),(1159,1139547611231781084),(1161,76473745663681218024734920),(1162,1121523865061171383),(1163,14564253830),(1164,53332488683585),(1165,139104396075216),(1166,576496490391142429),(1167,67624327675960),(1168,553996086655246361),(1169,103366643826845),(1170,6715299454850729435218),(1171,10402127894),(1172,47830836396057),(1173,1094498968359362743),(1174,68727597850734),(1175,4353683833214445207567),(1176,127007620407462),(1177,391845605254864921),(1179,1053922586415644778),(1182,132506990739649),(1183,100065758928910),(1184,1121528813870252208),(1185,869298094524833945),(1186,2080587793),(1187,32437673631766),(1188,4464621029226963206169),(1190,6715299437806151417880),(1191,139103993348301),(1192,581020982685917206),(1195,4353827965996116664345),(1196,2080555025),(1197,1139516821147631786),(1198,136904701575351),(1199,128108608635078),(1200,396364600662482975),(1201,47832447049754),(1204,132506655146167),(1206,576522879072960529),(1208,616567892008640794358029500486),(1209,85217989877785),(1210,531481386784841750),(1211,70375254458385),(1212,4464643547225100312598),(1213,9596821526),(1214,1121502422705299632),(1215,576529478290440221),(1216,8633895939908206583822),(1217,132506654728362),(1218,1094503917638443208),(1219,69822624243674542282121276),(1220,12282175623),(1221,1139516820946133145),(1222,869297544769020057),(1224,10133692433),(1226,16644243545),(1227,106115557187614),(1229,55617339706026270176567313),(1230,562982392370028573),(1231,531481386784841810),(1233,576527829895536727),(1234,106114684551321),(1235,131956830978078),(1236,10201784459),(1237,121504625598544),(1238,62128917250113),(1241,56630687957006),(1243,136905574113463),(1245,139104530301141),(1248,616559428347311871236395253830),(1249,119305602343004),(1250,100617193570454),(1252,136904701657304),(1253,1121529913650503896),(1254,100617059246103),(1258,9335174031210750476482),(1259,1094478076094898330),(1260,869297544366366874),(1261,851278747542053002),(1263,3154370582),(1265,66524816048153),(1266,1040455770481934478),(1267,101167352135815),(1269,1139543212648358064),(1271,436896997308817433),(1273,657604719695413264),(1274,1094503914618151051),(1277,8633923006042299809963),(1278,68723839295536),(1280,1121529913046376658),(1285,1040455772226904199),(1286,576527830633791575),(1287,544988885588344857),(1288,123615875086320927760302090),(1289,1116992771736944750),(1290,1040432681274515591),(1292,12507189738243388162054),(1293,576527830633791543),(1297,1139540462862344379),(1298,47832447049742),(1299,47832447049745),(1301,103911969529912),(1302,828762948562706567),(1304,1139544860908806301),(1307,132506722107537),(1309,66498373094883523647758358),(1310,576525631207882859),(1313,576525631207882811),(1314,15704383574),(1315,14564253847),(1316,139104932790485),(1317,47830836387854),(1318,117269494144201286230491165),(1320,9335151511563212128460),(1321,1094477525197996179),(1322,896281202939060246),(1323,85217990074399),(1327,1085494518957547718),(1328,132506990485703),(1330,1085495067505336465),(1331,136904768684185),(1335,10133692430),(1336,1094477526137757862),(1337,9335137998015349522633),(1338,8633995072433034772634),(1341,121509458231453),(1343,138554573168861),(1344,9298240006267967611082),(1345,123314123386407213708361757),(1346,8929061901822569136274),(1352,1044962122311344322),(1353,1121523865061171353),(1354,1121502421899804825),(1355,136904701575321),(1356,1121515617918664857),(1357,1089974476467519658),(1359,9335169527061636006076),(1361,15636742159),(1364,8634067133876504051850),(1365,139104932995265),(1367,72846340916443688849703106),(1368,4353949547791886106646),(1370,76473745654662473696542925),(1374,5030513005691547555113410560327776),(1375,116009685147786),(1377,128655075172406),(1380,10133823519),(1381,563003285641371677),(1383,1058448728716075162),(1384,7158165463547868733606),(1385,8634116660276386717862),(1386,576514084456497177),(1387,837769594638655542),(1388,9298275991628773335127),(1391,123615100291544634567647238),(1398,990907380298670097),(1401,1094478076094660755),(1403,1058449279075868826),(1405,1094503917571219669),(1406,8633913992245169733770),(1407,1085463728604979342),(1409,127558852821167),(1411,8966176092743431454914),(1412,73450582312183234219262006),(1413,127005405601962),(1414,1425519),(1417,4353868498392762802201),(1419,8596714223584733315110),(1420,69823804902845401987997718),(1421,114912589840528),(1422,576496490458308633),(1423,873796744135131270),(1424,8966135548799832473746),(1426,8929066404873044705419),(1427,563012080190840849),(1428,1040432681274695830),(1429,752166012648308758),(1430,1053944573828915243),(1432,1040450824424702118),(1436,127008760782983),(1444,1121528813870399654),(1445,36876591452328371157786674),(1446,1121528814205796553),(1447,9335174031210683580598),(1448,129207784546474),(1452,9664061455),(1453,396364601467789343),(1455,432393948578234423),(1456,131953609867318),(1458,702630267856855070),(1460,105557411618831),(1461,7158183480145401471146),(1462,1139547061408858300),(1463,824256600088977543),(1465,7158178970498392998043),(1466,70375254491153),(1467,127008760971398),(1468,1094503917571063974),(1469,126456722677824),(1470,1094503917638443174),(1471,12416573610),(1474,101716571013262),(1475,508967235730153486),(1477,1139543212648366256),(1478,8929070911221920907410),(1479,1139547611231781052),(1480,53198639723788536736989320),(1482,1058470170803527855),(1483,129205167136943),(1485,8375371309099063795754),(1486,68725986951197),(1487,1139544862251368636),(1488,1040455770549117063),(1489,96768768483463),(1491,96218677125255),(1492,96768768532615),(1496,136905573728423),(1497,1135044011536875687),(1501,128655344214191),(1503,1139516821147680944),(1504,67626475389008),(1505,136905574121665),(1506,66526963753040),(1507,1121528814205984944),(1508,1139532212565377168),(1510,1139547607875936432),(1511,106115154436256),(1514,36574359983911165934362662),(1517,1089954680358510679),(1518,96768768655499),(1519,1089973376754573478),(1521,129208119345182),(1523,15637799054),(1524,1135044011470176432),(1525,4353895525489225965590),(1526,127555698098265),(1527,128658095595687),(1528,58639839069350577686372486),(1531,14564303000),(1532,9150404794861318774800),(1534,66526963761232),(1535,8892393607397393309752),(1538,576523981604872279),(1539,9150688559029829476539),(1540,73146875099735434166681735),(1542,1139547057717362845),(1544,702640713217220636),(1545,1053944579198673062),(1546,96768768458791),(1547,55012581810496695578968118),(1548,1135033558256771143),(1549,101167351849095),(1550,7584022558),(1553,1062978719843827886),(1554,79172421288017),(1556,96768767647783),(1559,100617126535307),(1560,1139544859566686396),(1561,130302598029450),(1566,8892389116999019921579),(1567,68725718106141),(1568,66526426882078),(1569,100617126535338),(1570,136902151209135),(1571,8670843516337842946223),(1572,123615100178952994481725446),(1574,1012654900665982928595003260938),(1578,132503433502890),(1579,806192165813674015),(1580,1094478076094898346),(1581,1094477526137757831),(1582,1089941486756020327),(1583,79172421222430),(1588,9187451427393683931302),(1590,1049434931854622862),(1593,842274297670353043),(1594,846779546565165203),(1595,8670987630975357599883),(1597,101167352135855),(1598,1040432681274720431),(1599,127005942538390),(1600,127008761110662),(1601,977369639960068230),(1604,1058472918978617519),(1606,576527279267217495),(1608,1135044011537268920),(1609,1135044011537260737),(1610,495421800352890911),(1611,101167352111254),(1612,100617059246230),(1613,1085473624813813895),(1617,4058499894839288782865),(1619,1139547611231748280),(1624,100065758928919),(1625,517946396499173398),(1626,66526963794000),(1627,517946396499173414),(1629,102264782405655),(1630,1089973376754573487),(1632,8486033747046773800982),(1635,792729752824963094),(1638,136904701575361),(1640,6442901527),(1641,47832447180831),(1642,6752197464743073595478),(1652,123315045737123898500644930),(1653,837770698042949747),(1670,1121530463808970936),(1674,1121529913650503855),(1680,1121523314500059289),(1684,133056611459195),(1688,16308363294),(1690,9298280541961001042096),(1691,17044376502283),(1694,11677196310),(1695,76170997470230226033410202),(1696,9187451442788793073848),(1698,163425615864572832405390508047),(1700,11745239175),(1702,95663350538271),(1714,8855491068070321897502),(1715,131951059804241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082628 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137c39289ab07ed 0x2b3c3db88bb00b6 0xdcc39982b3013a 0x78c0158067098e) (w 0x2bc44181b303c2 0x1cb438380cf0046 0x13c35581230072 0x24c40a04023807e)) (q (w 0xe65f7883303ca 0xfe1e583cf0b9d 0x1b52027c57912fd 0xb6c34d40679556) (w 0x2be0ec8c74813b 0x2b42067c11f1005 0x5ec0fe811384e6 0xeb2094c7170247))) (q (q (w 0x325c0bd825f00ee 0x28f2099c1290dfa 0x4cc0d98757108a 0xa8409480770ebe) (w 0x325c13d817b1202 0x32c4bd83908253 0x4ce09482530d02 0x1bf20a0c17b04ae)) (q (w 0x7a40fe807705c6 0xabc0a0825503c2 0x15c46a41418252 0xa9c155825503ce) (w 0x50609487170282 0x4cc63e84170ae5 0x50403b829f0366 0x2afc2e1892a82c3)))) (q (q (q (w 0x6c40d98a710312 0xa844338160834f 0x4cc0d3875f0a82 0x5040d987570252) (w 0x7740ed8ad082c3 0x504099871702c2 0x17ec07087b082c3 0x6b609481b10052)) (q (w 0x7f41d984170d35 0x150421782a103ca 0x4a409981a70ebe 0x5840d681b30eae) (w 0x2bc34d41ad8282 0x6240c384170bf6 0xa840d88161035a 0x4cc0d3875f0a82))) (q (q (w 0x5040d987570252 0x25d41e489c0815f 0x17ea0a0c3170846 0x4a462d81a704d6) (w 0x211402c81618266 0x9ac47185fa80b3 0x1620d6c1290366 0x1cb428781ad00ee)) (q (w 0x31ea02cc1610ebe 0x4cc0948717163e 0x311414f81de82c3 0xbc014825703fa) (w 0x2bc099812902c2 0x15045a5405980b2 0xb142168c770eae 0x84c3af80590e9e))))) (q (q (q (q (w 0x4cc53884e904ae 0x2574523889e82c3 0x77c0368838835b 0x6b40b085330336) (w 0x1640d881290196 0x1660bd8133015e 0xbba057c0771ac9 0x44a094c2770332)) (q (w 0x30bc4f9800d02f6 0x7f413988671836 0x2f7451689f28227 0x1dc46d85a88267) (w 0x88c09981e90c16 0x28f20b0c17b04ae 0x20f430c8417039e 0x27cc00380310482))) (q (q (w 0x4cc100819b02c2 0x29c412d82230c3a 0x4ce0bd807704ae 0x202c30e826d1479) (w 0x1dc5d48901087a 0x229c3d841618c32 0x6cc0b089f30f32 0x2dfc13d81970362)) (q (w 0x1dc305825f04f2 0x44e0bd81130266 0x28a099c3d712ad 0xf6188803d065a) (w 0xdb20b0c1070cc5 0x22dc3734199894a 0x71622b85048383 0x1062b785670081)))) (q (q (q (w 0x6cc0f1818f0f19 0x7560718cd483a7 0xf0a0ecc5670839 0x133c45a41db899a) (w 0x1dc40e841dd8ace 0x7ae2c2896c83a3 0x32c0f8c153132d 0x9440cd82e900da)) (q (w 0x15c1f64221922a 0x2f34104877d010e 0x18a40f882e880af 0x94403680cb00ae) (w 0x2f3a02bc2250052 0x88c11080571906 0x317433e40578052 0x31dc0dd807702a6))) (q (q (w 0x32c112842d0d46 0x315402b806d04aa 0x17d202bc1ad0362 0x88c03680cb02a6) (w 0x7c600080e4810f 0x66c21542218446 0x79449b85410846 0x17dc4348221172a)) (q (w 0x9541288213109e 0xbf411285f90bbe 0x21e0438223001e 0x106c11fc9590cf1) (w 0x126c2b283f900ee 0xf241d883e50616 0x44c29b85331922 0xa7c2ce819b0402)))))) (q (q (q (q (q (w 0x1e34516886511c6 0x306c12a80cb044a 0x44e128808701c6 0x19e2120c179104d) (w 0x160c33c42478bd6 0x50433f426d8d02 0x73c34186770cfa 0x18945f586788283)) (q (w 0x73c07180cb13be 0x277c33e428f844a 0xa84147813e8543 0x21c08980130196) (w 0x4fe42d87368227 0x44a147c9df0cf1 0x21c01882550bda 0x191429d8640810f))) (q (q (w 0xa86287801e8227 0x3152159c593007d 0x2a6407242bb8362 0xb0e18785be857b) (w 0xaec110c0030441 0xf7439d42bb810e 0x4bc18786a8858b 0x33a163c5290b7e)) (q (w 0x4c043800b0006 0x324402b8c6c819f 0x6c412a8251044a 0x6c40f34057810e) (w 0xd7a16cc255010e 0x156416c805b00a2 0x14cc1c482bd0ab6 0x8940cd81ff0a6e)))) (q (q (q (w 0xaec00580030446 0x15c067808704a2 0x25ec0ef40518026 0x1a8c63b814100a2) (w 0x32c11281ad085a 0x6c412882bb04aa 0x21a028c013010e 0x14602881c70442)) (q (w 0x1a0202bc58307b5 0x309439d405b983a 0x9ec12d40879ace 0x93c5d940cf80a2) (w 0x572067c225019e 0x8240288141981a 0x417582e90516 0x6b616685c104e6))) (q (q (w 0x19e412d807314dd 0xf6c104818f0c26 0x88617481ad079a 0x88611085c10025) (w 0xa3c127c0d30e49 0x7f462142518cf2 0xf6c128863684ab 0xa7c12a80010026)) (q (w 0x9cc0d683cd0442 0xf20d6c1ad019e 0xc14185806b12f6 0x265c1f289a902ba) (w 0x14cc18184f90596 0x6540c78c910ffe 0x412c80cb0252 0x9dc0d687d302f6))))) (q (q (q (q (w 0x1f6402b88528253 0x2aac40884ed0bf6 0x279c0bd8129059a 0x6b413b87d304b2) (w 0x1c342bf83da80af 0x204427687d910a6 0x6b44f3825900ae 0x4c4ef899680af)) (q (w 0x32c12b817b00ae 0x15e13981ad04b2 0x6fa094c3e709c1 0x2f740f08ad10f0e) (w 0x6b60fe817b04e6 0x1814568422180ae 0x7f40bd8273197a 0x15c2e082518ab2))) (q (q (w 0x29456842218442 0x7f40bd8273197a 0xa2e525863e84ab 0xa3e1b984c510fd) (w 0x1d5211fc0cb047d 0x95215dc6e30a7e 0x392110c0570442 0x28b412d800d02ae)) (q (w 0x6b4091825105ae 0x9dc2e081fd02f6 0x48e02b8bcf0442 0xc2c18785bf0ffd) (w 0x166412b849f032a 0x4072800d0176 0x127a0abc2770246 0x13e41f2830b10de)))) (q (q (q (w 0x6543ff85330b16 0x48c000815704b6 0x1cc256415784ee 0x1ce436f86130cf2) (w 0x136c0888c2307b6 0x654299893d0b16 0x4c16e825b02de 0x6b613b80570246)) (q (w 0x4441ed823f0c25 0x39400685990443 0x40098157035a 0x48c02b82d70206) (w 0x96a0abc27705d2 0x6042cc81ad8442 0xb5c0818157000e 0x48c02b801305d2))) (q (q (w 0x82c0d6410384ee 0x4c081818f0412 0x2f7a081c2770246 0x243a0abc18f0a3a) (w 0xb1c09084df0bd2 0x22c097860508e6 0x2f7c27b8ca71352 0x48c00087d304b6)) (q (w 0x55c17482d10a2a 0x40c13b80571556 0x1ac047803c8243 0xb4417789a902ba) (w 0xc2c182827705d2 0x402b851507ca 0x4fc269403d8246 0x1ae02b82950e7a))))))) (q (q (q (q (q (q (w 0x160c373813d052d 0xb74109806b07b6 0x48c00981cf007a 0xba415780251556) (w 0x308c02b829504ee 0x13a427e8559109a 0x4840c08bb10776 0x48c081815705d2)) (q (w 0xf6a01ec27700ae 0x53c035c6791056 0x93c0918013007a 0x196408380010c6e) (w 0x1b7c0358273035e 0x4c01e882d07b6 0x184a047c0570246 0x9cc047876b1336))) (q (q (w 0x20b41ed873b094e 0x48c009803d00d6 0x2040008246811f 0x48c009803d00d6) (w 0x190c49487308207 0xb4433281070002 0x1ac1e6808f11ae 0x40c1ed857f0dd6)) (q (w 0xf402b81230026 0x224c2bf86de807b 0x15e4343406b828e 0x40e33c8aab011f) (w 0x187a090c9330bfd 0x96a091c6130afe 0xac0dc413f80a2 0xb840a78670828f)))) (q (q (q (w 0x177c17f892a82af 0x6be27681ad801e 0x2da0dcc2250f05 0x88600980010482) (w 0xc5c2a689ef104d 0x131c261882906ae 0x1b44100885908de 0x10bc12e83590e7a)) (q (w 0x37c4ba423f8e36 0x1b441e882419052 0x9741ac8485016e 0x8fc3b2842f0ada) (w 0xd6211fc73d0402 0x8fe11f82218442 0x6ec11f82cd00c5 0x1b4406f8d3d052a))) (q (q (w 0x2dc1ac829500ae 0x93413080b280af 0x1ec03f81cb09fe 0x258c06f856d144a) (w 0xd6438c8295050e 0x1b4405b80570ffa 0x3052031c22104ba 0x1874059824d03fe)) (q (w 0x984036807b00fe 0xb94512896312b2 0xa54143856d0ace 0x37c02b87fd0e32) (w 0x2dc110825d0da2 0x30c202bc06306b2 0x3232031c30d09fa 0x159c2b1873907f2))))) (q (q (q (q (w 0x72e02b85410376 0x1e7211fc207098d 0x81c3c88b6b10da 0xde41bd87570c32) (w 0x97c38983d1083e 0x10400982e3055e 0x18f43a186970e22 0x1d6c13386cd04de)) (q (w 0x15c2a0856705ca 0x15c2a08739052a 0x3740928042849f 0x1d44ac8095015a) (w 0x6c41464043928a 0x40406586cd0556 0x1c4c0a88153144a 0x49614a80570a82))) (q (q (w 0x2ac6a285891499 0x404154859d045e 0x1c4434b8743050e 0xa5415780570a82) (w 0x94603f807b00da 0x53c36680cb192d 0x1864092825112c6 0x97c15782350086)) (q (w 0x10417282e30026 0x1d0c14a82870ace 0x15c2a087110d2e 0x18641018bcc8083) (w 0x150404080750026 0x10e14a81bb00ae 0x1bec021803d1301 0x10602b85410082)))) (q (q (q (w 0x163c13082c1123d 0x8bc0558d450b12 0x1fc4b181010552 0x1ff40fc8a2500f6) (w 0x1d0c14a8287179a 0x7a43ab87110d2e 0x150436681bb0082 0x14412b404380ae)) (q (w 0x9f414a817b0f96 0x46c3c8880280a3 0xf141e480510192 0x1ae44368829062e) (w 0x1c4c031856d04fa 0xa5402b85410376 0x20a444c880280a3 0x2c4c0a783170202))) (q (q (w 0x1ce42b68051104e 0x7cc00982950e26 0x25f43fe81fb0c32 0x1043ab81e90086) (w 0x325a028c0570a82 0x32c069863d04fa 0x1ff40f9801300a2 0x15043ab804312fa)) (q (w 0x10602081e900ae 0x882021c13f04ad 0xa5413d804302f6 0x146c525882680a3) (w 0x93c0f48ad104f2 0x8840bd8359016e 0xb343fe871300a2 0xa540dd80570a82)))))) (q (q (q (q (q (w 0x1ff4157808c80a3 0x1b340dd8295059a 0x2ae02b854100a2 0x1ff415785390eb5) (w 0x1b3414a81bb059a 0x32602b854100a2 0xd6442c8241016d 0x144366842f0ada)) (q (w 0x402b85410192 0x15c2a080ab0c7a 0x4962b384348193 0x1443668a2506b1) (w 0x1d6a09fc0570a82 0x2f9c53341f3886a 0x3241e480ab0c7a 0x15c2a0813f00da))) (q (q (w 0x1ff4157856703e6 0x150402886cd059a 0x2dc14a81bb00ae 0x1504055863d0002) (w 0x9ec021405180ae 0xde402040ab8302 0x146455581630193 0x14469481bb16da)) (q (w 0x150439c80b706b2 0xa94476413f80ae 0x249c1544181845e 0x102c1a88a9b0302) (w 0x14414a81bb0936 0x15c2a086cd01be 0xa520f9c359016e 0x2dc1ac805102e2)))) (q (q (q (w 0x604004834083f3 0x72a0c0ca9b045e 0x58c0fc81810aae 0x4fc0f984b5092e) (w 0x14414a8d290376 0xd6402b85410d9a 0x37c2b6837e827f 0x4fc3fe83590d9a)) (q (w 0x4fe05b80570a82 0x155c09f80990eb5 0x1c4c14a82130302 0x125c02880570a82) (w 0xa540b881bb03e6 0x1504366835900a2 0x2d3204cc0b700ae 0x3243ab413f865e))) (q (q (w 0x1fc42038b6d027e 0x6ec04c80c98aca 0x2dc1ac80510e26 0x26602b85410e72) (w 0x14438980c90375 0x15c2a0873906b2 0x10454f40c9816e 0x1440dd875706f2)) (q (w 0x15c2a0873906b2 0x32640004041816e 0xf1431e80cb027f 0x2dc39c856d1626) (w 0x15044b48829062e 0x104217809900ae 0xd643ad83d106b2 0x2de02b85410e72))))) (q (q (q (q (w 0xc44021818f10dd 0x2dc031827b10e6 0xa540dd8041092e 0x14402b85410e26) (w 0x962020c0c90132 0x24a433f4051834e 0x1040f881b880af 0xa8c44780090006)) (q (w 0x247c13986fa80c7 0x47449b8c5b04be 0x18c48282af023e 0x47c49b40638082) (w 0x10462d825904d6 0x51c5c240998546 0x26408f811d126e 0x26603180410546))) (q (q (w 0x97c13982e10df5 0x2640dc8905034e 0x1042b382af00c6 0x18f402b872a80c7) (w 0x40462c805104f2 0x146020806313ae 0x38c39589730c79 0x22fc4eb81af0cfe)) (q (w 0x15bc64a40578082 0x15c480816f034a 0x18c028801318b2 0x6ba028c67f0082) (w 0x6f41354057917e 0x24ac2e185df0312 0x7c2031c041157e 0x29c403181b10012)))) (q (q (q (w 0x9c40208c5b04b2 0x316c538825900c6 0xb843eb40638082 0x159c08f87d5059a) (w 0xb340ab4099855e 0x191205bc2af04be 0x2dc25d87331252 0x18c028853d0ace)) (q (w 0x9ac080809901c6 0x14f40208c59120a 0x32c031825f00a2 0x94c1c881bc8133) (w 0x1040a3800300c6 0xc2c55440b78132 0x1e2c0cf883d0636 0x6b43fd80bd0b86))) (q (q (w 0x15c15180630362 0x32604c8041016e 0xa8c06489a9111d 0x10405b80570132) (w 0x1c0a04cc06304f2 0xabc04c827305c2 0x1042b380b700ae 0x18c12f80510a7a)) (q (w 0x15e1e8855c80a3 0x10402881911201 0x151437d405180c6 0x1e5c3bc40638dae) (w 0x26628c802107a2 0x34c05bc56d0785 0x13dc29285208193 0x3241c684e509d2)))))))) (q (q (q (q (q (q (q (w 0x194020856d0ace 0x840abc0510b4a 0x5c612f80510bde 0xf40b8827b0c19) (w 0x11242e1417180a2 0x1040c0cca7103a 0x5c60b8805100ca 0x11c306826f02ad)) (q (w 0xf403185210bde 0x6020abc05102e2 0x144032804104fa 0x31f4000417182ae) (w 0x6be2e181570303 0x6ee30485450c31 0x6be0ab8279035d 0x32c18b87ef0399))) (q (q (w 0xf404c83c30782 0x14840ab856d0002 0x11c273838d02e2 0x1460288041035e) (w 0x55e32785450cbd 0x1f520b8c2cf1245 0x1da0d7c9370a7a 0xf403b41cb8472)) (q (w 0x7e627b84e083e7 0x2e1a030c1f300c1 0x1f4454841f3894a 0x8d614085988443) (w 0xf1211cc7d10899 0x144c4ba42418a1e 0x9462c28986849f 0xb7a129c2010909)))) (q (q (q (w 0x161c25c425585ee 0x9ae2c0857284af 0x9c616d807705c5 0x153a139c1b303c5) (w 0x258c01142778aea 0x1b3414ac051051b 0x1b52151c10100a2 0x144151853d052a)) (q (w 0x1e436642958202 0xfdc187836280f3 0xaa41568219180e 0xaa451587688547) (w 0x1394151870304ce 0x14403c80650082 0x1c9c5ad42a38ed2 0xa543b482a3071a))) (q (q (w 0x2da151c05100f2 0x14403c82bd81be 0xc441a1803e858f 0x2a4c33384731892) (w 0x1d2c34f872113b2 0xb3e07783c90e46 0x132c16781670e05 0x11439080df050e)) (q (w 0xaa41578963144a 0x15b42b382c70e82 0xe541c6853d0546 0x14403c82950082) (w 0xb3c3a0416780ca 0x59c17083c30e06 0xa8c06f856d0ace 0xe541c689630a7a))))) (q (q (q (q (w 0xa5415482af0082 0x59e032805100f2 0x792163c1ff1a79 0x2fbc44f81af005a) (w 0xb3e03281b110b2 0x1c0c31081eb0aa5 0xb3c0fe81ff0402 0x59c02084e70b86)) (q (w 0xc0028011111e 0xaa415782a30eba 0x460328295055a 0xe640d781b11a79) (w 0x59e06f80650082 0xb3e0288d4d00f1 0x2a5c2a980ef116d 0xc6c48b8931093a))) (q (q (w 0x170c167817f113e 0x1d04008816709ce 0x1e414a8065055a 0x4602082a300a2) (w 0x59e0288cd300f1 0xa8e0288a2700f1 0xb3e0bf81ff198d 0x4c028807901be)) (q (w 0x14f4151861902ce 0x35240d742d78022 0x6c402084e70732 0xb5c2e18065055a) (w 0x4429e82a30c32 0x8c0b38013052a 0x208c3a0401180a2 0x1d6c29e876882cf)))) (q (q (q (w 0x4600884ba8363 0x2da14ac4690b85 0x13dc0f740b787a2 0x4402082a3903a) (w 0x139413487a285af 0x4ec020856d0a42 0xb661c683d300a2 0x82c0dd888701f9)) (q (w 0x143216dc2ef0412 0xb645ad42df82e6 0x14642d280510276 0xb6413f85ee85b3) (w 0xa0429083d10f36 0xf4416d42eb8f36 0x1e6c17582d70a42 0xb6c166889085b7))) (q (q (w 0xd7415442db8022 0x7f40de42eb859a 0x114c01682b08607 0xc840c8819f10ca) (w 0xc042e18303177e 0x256c16682a900ba 0xb3415483f30022 0x6ea02ec0410022)) (q (w 0xb620ddc15b144e 0x17416b852107a2 0xb5c0dd85ee85af 0x1694028813b05b6) (w 0x17602e879b00ba 0x1e6a064c3d70191 0x169406f838d016e 0x26205bc0510276)))))) (q (q (q (q (q (w 0x1394274852500ba 0x15b42b38267016e 0x4ec02e80630082 0xf2447c409980a2) (w 0x13dc272838d057a 0x4ec2d280990a42 0x26600880510082 0x2de00883a50081)) (q (w 0x289430f806d11b1 0x1f14386817d144e 0x334c36941bb8732 0x1a1436981bb0026) (w 0x14402083c9016e 0x2d6c36940b78132 0x2dc1c680510d0a 0x329c14289248377))) (q (q (w 0x6ec40e85c308d2 0x1042b6838d016e 0x226a05bc01100a2 0x54c19e81bd17de) (w 0x1d840f5861f058e 0xfdc156834f11e2 0x264157855914ae 0x1b4c06f805d0e02)) (q (w 0x1f04272868500a2 0x6ee0208011016e 0x251430f81ff1131 0x6f4080811d0bbe) (w 0x6ec40882a70552 0x1a1404c83110fe2 0x1f0427284fb0e3e 0x2dc27385c30022)))) (q (q (q (w 0x29d41fb41bb8082 0x1e2a15eca57054f 0x26415e82c787d6 0x1f0434280510da6) (w 0xc2c02080b70022 0x15c33c40b78376 0x2dc1e888b68377 0x119410084c2857b)) (q (w 0xaf436782d7892e 0xc442e182670002 0x1743fa84110602 0x4427284fb09ce) (w 0x2dc28c80510082 0x1bf41bc8bfc857b 0x37c69e83d105ae 0xc442e182bd0d7e))) (q (q (w 0x139c02e87f50602 0x10400884e509f6 0xaf605b851900a2 0xaf416bc8c90cd9) (w 0xaf605b805d00a2 0xf444ac82cf0c25 0x334c009852501be 0x1b1a167c56d0ace)) (q (w 0x15b416787f30aba 0x15b415e81bb0a32 0x139c2e184e900a2 0xaf602080b709ca) (w 0x6ee05b856d0375 0x149428c89630fe5 0x1442b685670376 0x40405b84e509d2))))) (q (q (q (q (w 0x10404c830b054e 0x11ac22941bb857a 0x6ec20880010316 0x47c08e85df0632) (w 0x14415e830b054e 0x2dc28c809900ba 0xb1c02084e70b86 0x6ee04c80110082)) (q (w 0x15b41e183d10de9 0x40446e42a781be 0x174153856712c6 0x1b3a153c0b70132) (w 0x436388b71066 0xf0418983170d96 0xe342b683c31962 0x1443f980510376))) (q (q (w 0xe3415380b70a32 0x83447742a78376 0x10fc5ff84970622 0x25dc30042bd85fe) (w 0x173402d8679057a 0xe342b685670782 0xa9c6208671072a 0x6ec05b805d0022)) (q (w 0x99c3f940118082 0x211c363405b8a32 0x99c28c8bf900b6 0x1f146a4800e80b7) (w 0x26402d83990002 0x17428c84110082 0x2dc00881bb05fe 0xf445ad405b80a2)))) (q (q (q (w 0xb5c02d86bf0dea 0x1440dd838d0022 0x2ca008c0b700ba 0x179416080450036) (w 0xb84512896309fe 0x16e0f4889a8037 0x4602880110045 0x22a028c8550d0d)) (q (w 0x14fc36f405d8b86 0x115404840998e82 0x2de01e866c8123 0x2220ddc18f1389) (w 0x19e2153c0050012 0x8cc059408f811e 0xaf645686448467 0x1cec39f877b1579))) (q (q (w 0x1a12160c7af105a 0x99c3b042c785ae 0x18ba167c6cf0dfa 0xe1a16bc6bf119e) (w 0x131c24b843f064a 0x19c216cc2fb0986 0x22dc3b042d785ae 0xa3a181c73f05b7)) (q (w 0x204340428f8916 0x170c5f78ad2860f 0xc662578752861b 0xc9636580df0cf9) (w 0xcb635e85430da1 0xc2c187889f0b7d 0x102c1978ab48663 0x1c6c4868491061e))))))) (q (q (q (q (q (q (w 0x1d22197c0410142 0x159c197875f0f52 0x24340e0432f8792 0x1b6c1e480a10082) (w 0xcf63a4832f0a86 0x35241cd8aed0bc5 0x10b4198831b000a 0xcec205894f0b7e)) (q (w 0x19bc19e830b061e 0x284020832f0a86 0xc0168184861f 0x6440cb84530636) (w 0x253c21684690a6e 0xc2c19d8495090e 0x61618780a10082 0xcbe36d85430e35))) (q (q (w 0x179c173c2e703c9 0x14dc1428191032e 0x23e427e831108e6 0xcbc0c2830f0142) (w 0x179a0c2c3a7018e 0x31c009800102f2 0x2e420c2c185074e 0x2484023430f82be)) (q (w 0x24341f0879b0bde 0xc141fc8185104a 0x1b52023c46d0616 0xe0c51b430595ae) (w 0x2a64549432f88da 0xebc3b88aae8663 0x10541ad83548677 0xcec2988a7b09f2)))) (q (q (q (w 0x8a19dc46f030a 0x1fc2010c021007a 0x23da19ec4f70c0a 0x103c16943418842) (w 0x170c0f643438502 0x18b20f6c1850022 0xaea1a7c6450a7e 0x15bc21084290882)) (q (w 0x1b6a15dc0650ada 0xd3a1a8c7230a7e 0x159c5ba43559242 0x1b9c1bc81d886b3) (w 0x2641ac8609065e 0x159c4e141d987f2 0x2a02197c09907f2 0xcec22b82bb8576))) (q (q (w 0xfa403281850a6e 0xcbe19786db03b2 0xcbc14283550041 0x2a02197c09907f2) (w 0x17444c2842908c2 0x1941f481d9065e 0x16f20ecc1850042 0xfe419e86df008e)) (q (w 0x91a023c18503b2 0x4c16b8b591232 0x30cc23e80a916fe 0x14740af8009171e) (w 0xa0413d822b0686 0x2a6419a812f04be 0x15b41d283c90ee2 0x13dc094860507f2))))) (q (q (q (q (w 0x84c19e840b081e 0x2a60c283e70f82 0x53c54c80d30bdd 0x55c2338107104a) (w 0xcf405485c30b4a 0x1814094840f0816 0x11c0c2802109ee 0x15b4589834e8153)) (q (w 0x174404c832b0253 0x159c077841a825f 0x264023853f07f2 0x11b419d40478152) (w 0x115c15d80a906a2 0x272c2e882850a6e 0x2a41f480650042 0x35a0abc047030a))) (q (q (w 0xf841e4833b0f52 0xd4404c804702ae 0xc12023c5670152 0x8406580df1932) (w 0xf241e280010656 0x2640108b13069e 0x842e8832b0ada 0x6142df8d150153)) (q (w 0x55e03283df07c2 0x55c1f28afb025d 0x2a2097c18500ca 0x4bc0c280650992) (w 0x4a401040a98042 0x1742094c0990656 0x84094812f9396 0x4a60c280650152)))) (q (q (q (w 0x194054812f0041 0x1b41b7412f830a 0x14dc06b8be706f2 0x2a42b78285088a) (w 0x2640948001025e 0x8ac05f83f68153 0x28c24182e28253 0x7c41c281370052)) (q (w 0x18412d82d307ee 0x4c094803d044e 0x11ec23e87c103c2 0x6841f2808b0752) (w 0xccc297819b032a 0x124421982af0ace 0x23e448784951532 0x2a427b8605008e))) (q (q (w 0x4a43e040a3830a 0x243c13d8b4f08f6 0x2a402380a3194e 0xe344924129830a) (w 0x28c653827b0252 0x243c2b684951532 0x23e41e480210c0a 0x61405484f7008e)) (q (w 0x2345e180628147 0x13dc0f6813b08d2 0x2a40238433055e 0x172094c0a3030a) (w 0x17bc094827b136e 0x28c0c280a909ee 0x4a645b80fc80bb 0x1741f083df1226)))))) (q (q (q (q (q (w 0x23e41e480a30f36 0x11c0c280a909ee 0xf0418b8324808f 0x1042b9405d8786) (w 0x182451386bc8147 0x4be10980108153 0x4de036808111fd 0x2c0c1008039098d)) (q (w 0x12cc405801308ca 0x53c06f88b08073 0x57e0bf883082af 0x2a8a01cc0391089) (w 0x10a0c2c15313be 0x22ac39641a18306 0x1024021802083b3 0x32c2d141ed8542))) (q (q (w 0x174c0368107029e 0x820f8c6650dd6 0x41c0f886d312c6 0x4a0f8c6650dd6) (w 0x1bac2e981f10102 0xbf424441f18cca 0x1ed4123c1b30602 0x2f1c1ab894084b7)) (q (w 0x89c05c87ee8543 0x1dc4d186f88577 0x27c30542d78de6 0x292c3178001010a) (w 0x1be4379867100da 0x1bd4015802d16f2 0xc163db8ace8057 0x6e2197ca11007d)))) (q (q (q (w 0x28940a986bf0196 0x174c19ac6d70667 0xcd603683348677 0x22dc37e87931235) (w 0x11c381870107a2 0x1dc19a82870a7e 0x218c16b86f50ce2 0x37c59542d78872)) (q (w 0x1afc3f28b770426 0x1f5c1cc826309ce 0xb5c37c84291176 0xae37986710056) (w 0x1eda16bc51d1799 0x9cc00880411746 0x17cc27a43358b56 0xd0e1e883c0867b))) (q (q (w 0xd5630d80730d01 0x58a1abc0051811 0x58e03b857f0af2 0x27921acc31313dd) (w 0xd5a1adcb390316 0x145c011435781c6 0x3ae075873686bb 0x21c21afc1fd04e5)) (q (w 0x37c397436384d2 0xe0e5ed841a86ff 0x56616881591121 0x1adc39781790d05) (w 0xe4a1c2c0010c82 0x72c02543878742 0x2bdc374404b8e7a 0xe6e58f8ace8713))))) (q (q (q (q (w 0xbe01780290f19 0x304a1d3c8790e8d 0x9f412c43a9832a 0x9741bf86d08757) (w 0x3264368437f870a 0x1cbc06980df0c82 0xeb61c2814f0196 0x11c14881250ec9)) (q (w 0x97419a86d10dd2 0x25ec02583850e36 0xeb40aa89a50dfe 0x4941bf8572824b) (w 0x187439e81cb003e 0x64406f80f4824b 0x3d639782790da2 0x9321d7c97b0669))) (q (q (w 0x68c130816f0166 0x54c0c2801b00fe 0x17e443686d101be 0x7c38c8d490076) (w 0xe142d581050396 0x1ba41a986ff0e5e 0x3d439e83ad020e 0x6e30e81250cc6)) (q (w 0x6c025837f12b1 0x25640ff861c8037 0x2ce2b9838506fe 0x7c39e81cb0036) (w 0x72c00f80b28037 0xa441c440b38e7a 0xabc08083850082 0x4160b086e881eb)))) (q (q (q (w 0x23413a81590dfd 0x1ba40838bc10cc6 0x1b443978bdb15ee 0x4041c2804104ba) (w 0x15cc320873d075a 0x1eec0368864811b 0xf417486d10322 0x7c0464125870a)) (q (w 0x23600d873d0396 0x24ba0acc01f04d5 0x3443dd890704ca 0x5643b284250da2) (w 0x23407a81250dfe 0xeb41c2801f0e36 0x2cc00d86410e7a 0x109458e86d0811b))) (q (q (w 0x1cf40e583850e36 0x8c4059801b0c82 0x6c320873d01a3 0x41207ac08d055e) (w 0x3d437f82cd05a2 0x12a046c3ad011a 0x1cba025c08d0142 0xb2c33184030706)) (q (w 0x1d9c39e81cb0096 0x1904092801b011a 0x282025c0b30036 0x7c2b9804115ee) (w 0xeb408081cb070a 0x34200fc08d0e7a 0x12c37f801f055e 0x6e39e801b0c82))))))))) (q (q (q (q (q (q (q (q (w 0x2c2a00fc4a50ebd 0x1b42025c3850366 0x78409b8189144a 0x12bc3a88385011b) (w 0x24f416a40b38036 0x94c4f5846508fa 0x16b41c2804b0166 0x1d44252875f0e5e)) (q (w 0x30f2025c01b095e 0x2ce129898308ca 0x2f1c1b987b30ec9 0x29ec1cb40d1898a) (w 0x131a019c4630066 0x2e842fc80330472 0x1c6c0da85b308fa 0x198c068808d070a))) (q (q (w 0x12c62386e9020e 0x1294257875f0ea2 0x1c6c2d6873d0e5e 0x40400d856b070a) (w 0x1b4413c8b288067 0x32c06980df0c82 0x1cbc4ac804b870a 0xcc1c282070c3a)) (q (w 0x1d4200fc01b003e 0x6c00f8033895e 0x6e019801a803f 0x6c00f804b029d) (w 0x804059401b8e5e 0x6e00d8682803f 0xce0cd818f08a5 0x782025cb7f18f9)))) (q (q (q (w 0x2360d98189032e 0x20c059c9590c15 0x2ca460d80cb001e 0x1bc41118671011a) (w 0x12c01e81890f1a 0x323437a408d8366 0x120438083f707f2 0x31f403b8b7704f6)) (q (w 0x2e405e81890de6 0x1fbc02581b50fae 0x2394380404b807a 0x1bcc40c845704f6) (w 0x38c5bc84530c5e 0x31f412f804b0062 0x62401e80770fde 0x81c4c8860a8063))) (q (q (w 0x1294521404b807a 0x2ea402586fd017b 0x62403b8a850fae 0x2064046801b0dae) (w 0x6ec173404b807a 0xc601881890176 0xc454289a90095 0xf4379808d0312)) (q (w 0xc601e867101d2 0x80437e80bd0035 0x1a9404686d700ee 0x12e01e8819007a) (w 0x18bc02582790d71 0xc601e86a50062 0x2df40cd819f0d71 0xf435280310312))))) (q (q (q (q (w 0x1dc43085728063 0x206401e80310082 0x80435c404b807a 0x2f618981f2811b) (w 0x2f743eb8147037d 0xa9c018819703c2 0xf435281890096 0x3445378b2881a3)) (q (w 0x34601e86a50ce2 0x1bf40cd80bd1079 0x62406881e50c16 0x794100803d0d4a) (w 0xf4352818901a2 0xf403a8670817b 0x2f601e80bd0c16 0x2f401e81ff0d49))) (q (q (w 0x9ec506870081a3 0x218411380110de6 0x1ae45ee88990fae 0xc402580bd01a2) (w 0xf403b86a50312 0x10a42ec8b068063 0x32dc61482968097 0x2de400d40bd8436)) (q (w 0x190c555863e81a3 0x15e4322857f0b06 0xdbc0a885cc81eb 0xdcc16c88331016) (w 0xbac27d819f098e 0x1b4174803d0046 0x311c5b582a50202 0x1b40a64105859a)))) (q (q (q (w 0x49601e81c90202 0x49441d888d0ae5 0xba4140803d0f5a 0x4145b582a50022) (w 0x2532082c2cd188e 0x97c01182131496 0x49601e82cd05d2 0x84c09282490cd9)) (q (w 0x97c0368105101e 0xb3417482810f5a 0x6440f2803d0392 0x181a082c2cd05d2) (w 0x1d430f412580ea 0xba413f810482b3 0x53433a4105859a 0x3540c881e500da))) (q (q (w 0xb34174827f0c66 0xf408286c30046 0x233c33a414d8202 0x18cc0a6880f0426) (w 0xb34174825f04fe 0xf401186c30a2e 0x2e32082c1fd020a 0x26c0ae82a70236)) (q (w 0x67c0c884c703ca 0x2a6c13f81b3153e 0x7f417482ed179a 0x41608282cd007a) (w 0x53636785830d8d 0x2f2207ac0f50c6d 0xb344488bcd0412 0x224443e82a882bb)))))) (q (q (q (q (q (w 0x5865e68209059a 0x240de847f07ed 0x58411781f5054a 0xb5c0ae8a231536) (w 0x57608282cd007a 0x19b434282df0cf9 0x41400983b70c4a 0x58601e802302ba)) (q (w 0x1a840e489df0cd9 0xc820d1c105007a 0x11420dec25f114a 0x2a6c5b6847d14aa) (w 0x6440cf81bd16fa 0xf4166820905d2 0x41401189950392 0x58401e815d0f5a))) (q (q (w 0x4140a041618346 0xb34448815d02c2 0x2cb20a0c1050002 0x1ac555813d0b06) (w 0x160c0b1406b8026 0x15e4144413d8e72 0x71c03b806b0dbe 0x442035c13d0356)) (q (w 0x1ac0aec0770282 0x1cdc2bc875482c3 0x1dc49383ec82c7 0x68e2bc8612833f) (w 0xf3403b820b17d1 0x6940b0806b033e 0x67e0d1862080d7 0x1b1c41a857900cd)))) (q (q (q (w 0x8a033c077007a 0x19c03581a381be 0x19e03b803d02c2 0x19c0b081031056) (w 0x3d403b406780ee 0x1b1c2bc86d480d7 0x20aa07ac077007a 0x1dc01e883501be)) (q (w 0x58610580768207 0xf447041ab8222 0x207c116881f00ee 0x71c03b803d105a) (w 0x20aa0b0c1ab02c2 0x2aac41a80230bca 0xba412f8213007a 0x7e20d5c16100ee))) (q (q (w 0x57411580c31736 0x15ac2b38b8f0916 0x1dc416803d027a 0x5740a0822c82bb) (w 0x1dc033803d0356 0x3d42b488ce82bb 0xf34141806b011e 0x84c03b82e904be)) (q (w 0x23a0aec15d02c2 0x15fc37541618102 0x19c14b41ab8dbe 0x159c109815d055e) (w 0x1dc1668aab0356 0x68c02641bd82ba 0x1dc01e838f02c6 0x6f404780f50426))))) (q (q (q (q (w 0x13dc0f781f8809b 0xb34115822d0186 0x1dc01e882d0222 0x1360ae804d0187) (w 0x3da0aec89d0035 0xe3c03b41a383d2 0x5cc0b081d6837b 0x15ac07a81bd02c6)) (q (w 0x139c00d416180ce 0x72e0a08076837b 0x20aa0ebc4cb16d9 0x40c0a941ef8102) (w 0xf40f7882b0046 0x40e03b81611556 0x1b7a0b0c9fb12b5 0x19620f7c6e70b06))) (q (q (w 0xd520f9c6610b06 0x9b403986130b06 0x7d6104807680e7 0x82639b85830e9d) (w 0x1aa118c10704d9 0x250c13680730f76 0x40c03b852b03ea 0x7bc11881f3173e)) (q (w 0x1dc0e3804d02c2 0x824280829d0206 0x159c0f7821b01ee 0x10bc00d81e900ce) (w 0x1340b08103103e 0x10ca039c077038e 0x6a07bc7c107ce 0x8c06a80f711a2)))) (q (q (q (w 0xa0c03581cb03de 0x15a403982e904be 0x40c0268077007a 0x40c03b803d029a) (w 0x40c01e814c80e7 0xa8c0ae40f780ee 0x134033856703de 0x1cc16682af0206)) (q (w 0x40c41680f700ee 0xa62026c1030222 0x6a033c2b9042e 0x23cc22940738f82) (w 0x5cc0b1845502d2 0x1dc55580f502de 0x15ac651808e81ef 0x1c8a047c0771556))) (q (q (w 0x1da081c70b0af2 0x11bc29b815d8502 0x67c07b808e82c3 0x14a41a381e9041e) (w 0x40c0b0852d0762 0x24f2047c0771556 0x134047849308de 0x574299408f80ee)) (q (w 0x25440b140f7811e 0x2aac047815d1a1a 0xf401183c900ee 0x71c161416180ee) (w 0x1aa07bc0f708da 0x3dc54c802301aa 0x40c07a803d02c2 0x57429a80771556))))))) (q (q (q (q (q (q (w 0xd04104406b811e 0x15a411e8b4f194e 0xf40a6804d0ad6 0x1ac0ae80770222) (w 0x15a415a826c811f 0x23c00d821b0046 0x534088814103de 0x23e03b803d00d6)) (q (w 0x1ac0a6820902e6 0x117206ac077007a 0x171c29940f588ce 0x5bc666846901ea) (w 0x57406a8001011e 0x71c03b806b0222 0xf34029807680d7 0x14e035882d009a))) (q (q (w 0xf441a81a3074d 0x694029885d00ee 0x1ac1e6882d1182 0xb34096408f809a) (w 0x1340e38077011e 0x23e03583cd105a 0x15ac2b48b171279 0x20b402683cd0922)) (q (w 0x1ac41a885d02e6 0x23c2108077007a 0x72c14d404d80a6 0x134009882d1036) (w 0x4c03b8c4500ee 0x2f9c5c54053809a 0x1ae0268013105a 0xf441a8a271055)))) (q (q (q (w 0x8c04d812300ee 0x20b403e829b05de 0x4c166803d00d6 0x1ae03b8053009a) (w 0x9b403b803d0519 0x7cc118803d029a 0x14c16681ef05a2 0x1ac047c0771556)) (q (w 0x1dc026801303fa 0x1340fe801280d7 0x165419e409b80ee 0xe8c21b851f046e) (w 0x135c26981650352 0x15242b48567052e 0x2f42118053055e 0x4f415785670436))) (q (q (w 0xb34609817f10ba 0x4c04d806b00ee 0x6a05ec053009a 0x156405e80d582d6) (w 0xea42618c1317de 0x134009809b105a 0x14c01e82cd00d6 0x85400d404d80ee)) (q (w 0x13455580c30546 0x8c403b806b00a6 0xb440268aab03e6 0x532026c07700a6) (w 0x1dc01e88351556 0x23c0d5404d809a 0x1dc02982cd009a 0x442029c3cd009b))))) (q (q (q (q (w 0x57469a406b809a 0x1ac029804d0206 0x14e509804d8136 0x1c32035c04d0ae5) (w 0x20fc20482bb028e 0x1de3d6811f0f4a 0x1dc3d689050811 0x1b453781ba80ef)) (q (w 0x7ac3b0408f8d0a 0x7f4100861f0e02 0xabc0f381e10106 0x37c398409b8556) (w 0x1b4c3428959017b 0x24140c785ab0c3e 0x7a40f0409b8136 0x1b405e81528187))) (q (q (w 0x2414369817d03be 0xaac34282af1146 0x2e7205ec701009a 0x326c5d3873f010e) (w 0xb2c16686650ed2 0x26c3db82ab017a 0xb8a04dc71f055a 0xf40c387010186)) (q (w 0x1404d82af045e 0x15ca05ec2ab009a 0x30e026831900ee 0x1cc406f81ff075d) (w 0x1040e986850112 0x1b4c04d871f0186 0x2f605e870d0446 0x1dc05e87dd0145)))) (q (q (q (w 0x13404d842d0632 0x2ca41174077855a 0xab404482a7005e 0x66c5be8b7f03a6) (w 0x1dc58581ff02fe 0x23c592402f8366 0x5fc0cd8b7d005e 0x6cc03b81d31616)) (q (w 0x1b40a88684805f 0x10203bc02f0202 0x2400280110f6e 0x190c11188bc811f) (w 0x32c06f80d30da6 0x1b4342873102a6 0x28e602801a8137 0x2f604280830e19))) (q (q (w 0x1dc46680a30eb5 0x1b4a03bc04d0e62 0x256406580df0372 0x2f430f873100ee) (w 0x6a03bc6850136 0x364325409b94a6 0x53c1ba803f01ba 0x19c4026841d0836)) (q (w 0x28e37b86ef0d1e 0xfc199807f1891 0x1b5c20e841b06ea 0x1a3c33880a3020e) (w 0x28e02686f70dde 0x52c62483151505 0x2dec2d740bd80fe 0x164c01885db007e)))))) (q (q (q (q (q (w 0x53c4b180d90d7e 0x2da403d807f017a 0x1bdc377868f0ce2 0xcec20083fd0de6) (w 0x28c37986710996 0x1be2051c6f30ca2 0x1f9428980610062 0x28c37a40bd8de6)) (q (w 0x2f9c29b40a3817a 0x3d656780128187 0x3de1d284690441 0x40e31e853d0c89) (w 0x15b4270838d0525 0x8c25d80df0426 0x11c11280f700f2 0x14a411040f78022))) (q (q (w 0x114a07bc0f71392 0x40e4819114aa 0x44629983c90046 0x4440bf8117113d) (w 0x11c112856d0a66 0x11a400880f709b6 0x4407b84db11f2 0xe941e4805c81ef)) (q (w 0x89401181f9071a 0x40c663800080bb 0x6542a988b707a6 0x37c0b3819b08de) (w 0x14f43a641118976 0xf1208bc3171832 0x44429b41238ada 0xf241e98103050a)))) (q (q (q (w 0x1e406f81670246 0x15b402e81170976 0x89401180f70b86 0x2a5202ec011008e) (w 0xda41e240798406 0x15c406983d302a6 0x44613c848e81ef 0x3dc31d870f0d46)) (q (w 0x4c25788570db2 0x13452141178966 0x4b604086748247 0x6a09ec04d1435) (w 0x138400d414789c6 0x576272801a829b 0x6a0b0c4290035 0x132c21741638f6e))) (q (q (w 0x5ae26d801a82cb 0x6a0b9c4df0035 0x134172418f89b2 0x67e026841e8337) (w 0x6a0d1c04d0835 0x13ec00d41a989ee 0x72e02685248357 0x148a0efc04d0a4d)) (q (w 0xe5400d41ef809a 0x7d61cc801a83e7 0x6a101c04d0839 0x132c1164209844a) (w 0x88e27c801a842b 0x6a112c2290035 0x1341704227844e 0x8b6265842c8453))))) (q (q (q (q (w 0x6a117c7810035 0x1e5400d42319376 0x8e6026891c846f 0x1ac212ecb090035) (w 0x2bcc00d4261809a 0x296052801a84cb 0x324a136c04d0a05 0x329c00d42758996)) (q (w 0xa46590801a8513 0x6a149c9d50035 0x8f400d42979012 0xa8e68a801a847b) (w 0x1022152cd310035 0x132c0e742ab8996 0x916122801a839f 0x282156c59b0035))) (q (q (w 0x22c00d40a18996 0xad62658cbc8117 0x6a15cc4cb0e91 0x132c063426384c6) (w 0xaee2658774818f 0x6a060c0c10035 0x132c48542c3906e 0x7e60fc801a8597)) (q (w 0x230a166c6050035 0x69c00d42d5809a 0xb5e5be801a834f 0x1dfa16cc04d15a9) (w 0x1343da42df809a 0xb8e0268c8c85c3 0x6a0d6c1ad0035 0x132c18e41b98372)))) (q (q (q (w 0x106265804085cb 0x169a089c4cb0225 0x280400d42e7809a 0x7b626581ec85d3) (w 0xcb212dc04d04b5 0xac00d42eb8996 0xbb626583568057 0x6a177c3a50035)) (q (w 0x27d400d4305860a 0x1360268976862b 0x6a18cc34b0035 0x28c00d404b8096) (w 0x17602e801a8147 0x182a00dc8890035 0x144c035431d97f2 0x2aac10280908643))) (q (q (w 0x91c17283048123 0x12ac37243058366 0xcce32a86e6865b 0x7ba19dc04700d5) (w 0x289401141ef89d2 0xd065308a5e867b 0xb621a3c45703bd 0xc9c598434b86e6)) (q (w 0xce41a282f8864f 0xdbc00c80490baa 0x11d4360868b0ede 0x5a2024c379094a) (w 0x1b5219ccb490322 0xe741fd831114e6 0x67c1a483730bae 0x1b0436482e30b42)))))))) (q (q (q (q (q (q (w 0x5842ec80230d86 0x8c41a083108693 0xd060b085d90922 0x1b4c3d687f30691) (w 0x1b0c0b0804b0672 0x16841ba85d68097 0x1b2436987f3178a 0x25c219cc0230d82)) (q (w 0xf7c17482230842 0x7241ce81f30672 0x4941b741f3895e 0x115c26083730702) (w 0x176424984210882 0xe844cf42e9895e 0x1b4c3f9833905c6 0x15ec35f42e38046))) (q (q (w 0x1b0c54c83310a6e 0xba418882e308da 0x72436186d503e6 0x1b3c02586cb006e) (w 0x1af401180d90092 0x6a445987c683e7 0xb8c174c4910526 0x12c365803703e6)) (q (w 0x36436180490d9e 0x8ba024c6c70046 0xc5c36580d1032a 0x12601180490626) (w 0xa82025c373033d 0x7ce09c80d1840e 0x2d82117c2071281 0x22dc31f42e38fe6)))) (q (q (q (w 0x208411f87628663 0x94a11fc37302ea 0xc4219cc01f02ca 0xa861f184550542) (w 0xcce36f84470665 0x67a018c0610061 0x59442f4349810e 0xd560f081e50366)) (q (w 0x21bc4a085c50541 0xd5e45b872c8543 0x34f21b4c37b05b1 0x4bc124436f840e) (w 0xdfe3938768825f 0x421c0c9fd0dbd 0x1764020422b8456 0x1b1c1ae806a8707))) (q (q (w 0x1b419e4385807a 0x19e4363888317ce 0xa3219ec03d040a 0xb4436f8659020e) (w 0xcf401e86c7177e 0xa3640d82050cf2 0x81444281051776 0x1284035428d851a)) (q (w 0xa340b387390e76 0xb4601e835c82cf 0x1b1c168810502cd 0x12841c24105807a) (w 0x1e6c39c828d0e76 0x28641c94105820a 0x93c1e3839f016a 0x53c022807f062e))))) (q (q (q (q (w 0x265c62240b582a6 0x37c32941678cde 0x10440e48248851b 0xa3628b828c85a3) (w 0x14e40f482af074d 0x1c1219ec2670336 0xd0a146c673051a 0x7ba17bc2f705e6)) (q (w 0x1dbc38441ef88ae 0x1a60b080688687 0x1c5417a82f30685 0xbc4100842485e7) (w 0x18c2146c28d0d82 0xa34353800102f2 0xa36382867305e6 0x1c24382850905ed))) (q (q (w 0xbc4146871c85e3 0x66c02d8152851b 0x91c15887ec80b7 0x820c3c1870fba) (w 0x61c023876d17aa 0x8b42b6856f02de 0xaec4d6419b8872 0x150c01e86d70572)) (q (w 0xdc439242b1808e 0xcdc036819906f2 0x66c1588b950f1a 0x66621c822d0ade) (w 0x33614680cd1899 0x131209bc1ff026d 0x164373419b887e 0xac60c4845880b3)))) (q (q (q (w 0x150c020819900b1 0x7c02041998e8a 0x13fc022823285e3 0xa344b18a25049a) (w 0x8ce23482d6808b 0x8860b082211391 0x17403542f388de 0xbde351833a85eb)) (q (w 0x1b7a061c06d0185 0x184c3a0873b164e 0x23ac22943438dea 0x60e234827b0306) (w 0x21bc11a830907c9 0xa22105c20b1212 0x31a2045c08b052a 0x8d65cb81b3101a))) (q (q (w 0x51a14ac08f00c9 0x440b082d703de 0x924125821302de 0x6dc46041478a16) (w 0x7be2578320836f 0x1aa125c80b00d5 0xdc17a42d78036 0xa140618a2485eb)) (q (w 0xbd411a833a8187 0x8d601b83c90002 0x1a12075c0eb0e51 0x9e415a42f5978a) (w 0x7c434242b58002 0x7c45e280ec83e3 0x273430341f18042 0x18040838963029e)))))) (q (q (q (q (w 0x7c4608837b0c12 0x7c607680010042 0x144201884916c9 0x32c1d581248613) (w 0x251c2e9821312c6 0x1824300899d020e 0xc86608837b02ea 0x544087832f033d)) (q (w 0xffc32d864f0c92 0xc24078840316ca 0x3b401083210406 0xd2078c28d03e2) (w 0x374049858d0b2e 0x25641a680ad021e 0x17fc2028075128a 0x191c32d864f0c92))) (q (q (w 0x80c078854901d2 0x3b40cf83cb079e 0xaca01ac28d0042 0x36403d86030c2a) (w 0x251c2e9894501ba 0x1aca056c28d020e 0x1824346803f00ea 0x2b614680ad0dc2)) (q (w 0x165401e81f70ce1 0x19a410d82170cda 0x145433640e98cf6 0x5400b80e9049a) (w 0x49c2c980950126 0xbbc28781090216 0xa34334866f0042 0xa640e1829c802b)))) (q (q (q (w 0x19ec33480e90b2a 0x19c443d80b6802f 0x5c04a82390256 0xbbc023801500ce) (w 0x13d426a40158cde 0x954084821f00ce 0x5403780710b26 0x180401f85cb0be2)) (q (w 0x2b433786690cf6 0xbbc28780350802 0x80c1e483cf0796 0x14640768021033e) (w 0x3c42a481f1008e 0x1fc455a4015851a 0x111430783e11532 0x541b98d6706f6))) (q (q (w 0x560f880ed01e2 0x32ea00bc6dd0c8d 0xd603a89590ba6 0x19e33c83690c49) (w 0x540108017006a 0x18240908600802f 0x8400a80170bfa 0x21fc1c58686802f)) (q (w 0x21ac1178012806b 0x32ec4948179049e 0xd2037c0210cde 0x1ad40378933009e) (w 0xde41b980170042 0x6b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425561),(8,15704932475),(9,1425454),(10,102265051619472),(11,12483526800),(12,1012668200547274807223397834770),(13,131956629979247),(15,132506923622575),(16,1523798),(17,1491030),(18,1139547610426065079),(19,864793391291850816),(21,1058451475145834560),(23,9150643509288452178040),(24,127006479409216),(25,15503769777),(26,5050780552157595309091621364277273),(27,15436529783),(28,1917039),(30,1581239),(31,123314123386405015691821122),(32,15704481907),(33,1121499123901980838),(34,2393606609856130823378059816779782),(35,16711630971),(36,71031254910872691935535127),(37,14026547288),(38,6510280721),(39,68725987016733),(40,138548129792015),(41,136351656657006),(42,13624279181),(43,4464643554371925893176),(44,1080964527627829306),(45,6457108059074372821014),(46,136904902140018),(48,105565397712943),(49,1053947878404218944),(50,138554170097787),(51,83568722427921),(52,1058472918575865970),(53,8188248174),(57,1139547609016713330),(59,1116995523670302840),(60,9187347839653445312657),(62,1139543212648169648),(67,16107307089),(69,9335174026259458097266),(70,1085494516138827951),(71,1053948977983152251),(72,9187564043224099520687),(75,121506505072786),(76,138550948356192),(77,842266599142613106),(78,67078129041473),(79,463924093771718670),(80,138550948356211),(81,105563586183232),(82,138555109695602),(84,6863008529722810777631),(85,136901748514951),(87,8855491103254693986334),(88,1080990361923018823),(89,864770297587556374),(90,292188307457629890445586980886),(94,12885876800),(96,124255217016946),(97,75263602052664561920040991),(99,102262836715550),(100,4538444025521720516633),(102,15089589791725851959306),(103,1135044007845879987),(104,9187564043224904753297),(106,1099002566376079474),(107,1135039059975954544),(109,7158165463548002771082),(117,126454038577241),(119,1134990677303369817),(121,136355548946544),(122,1058448728715903022),(123,499952890790797337),(126,1080992565912625264),(129,1135035759159369752),(130,128655813894240),(136,1085474175106539673),(137,1134990677236408344),(139,126456119025695),(145,64878904459323),(146,819734300642762767),(148,8855491099956226039896),(150,13086613519),(151,8633630234125181313046),(153,4464643538427195088921),(155,788223403009237007),(156,1080963972637327414),(157,1053944579600900150),(158,67078330368055),(159,12282175638),(160,16980123835),(161,138550679928951),(163,69820004526785198222139414),(166,134155586912370),(171,819734302857355290),(172,1116971880478400527),(174,134154512908402),(175,15503999151),(176,129208120270962),(177,7158178972145177116786),(178,15705333875),(179,1121502421831860254),(180,1121528813870317752),(181,134705409581170),(182,1085473625417654417),(184,139100771729565),(185,124808731189362),(186,1134986279256858705),(187,1324114368627269638),(188,47831910178841),(192,1040432681274720409),(193,16711999671),(194,15636619286),(195,8670987630975894544551),(198,1040455771018903687),(199,134705409843314),(204,72544035516921804626026611),(205,8892393609601316421777),(207,6510280784),(208,1121523313359126711),(209,6510313560),(211,56524071293057989585592434),(212,139104933027954),(213,139104664330354),(214,6899906522572792053874),(215,9298212935736029659259),(216,1135043461243691128),(219,9335137998015013806219),(220,102816619348082),(221,12282372246),(222,124258908258418),(224,1080966171660582970),(226,8596727727235715833911),(228,12215058455),(229,545000433883217976),(230,1053968769125146726),(231,15436013683),(232,1085489020795371696),(233,129205167054990),(234,824242854582894678),(235,1139547061005811827),(236,1080959573852430392),(237,37178822911735626803634198),(238,37178933583177474428526617),(239,545000433077911608),(245,62126769537041),(246,828762947891159155),(247,8188125271),(249,5050891981571579439552100339220534),(250,14161174642),(252,1139547610090717298),(257,6510313552),(260,102816619585650),(261,136905372475544),(264,9335137998015013806255),(266,102266796662899),(268,136355885326525),(270,8670811983992216232071),(272,1121525515402666098),(273,136905641074802),(274,102816350888050),(275,100617327632498),(276,4362567736),(277,1053944579601088635),(278,15436898419),(280,139104060350578),(281,1121525515335024754),(282,75264118593023824991469657),(283,76473450479735696176791666),(284,35738087718941),(286,9335174026812368273522),(287,623997041889021602946918129745),(288,517962341498273814),(289,9298240006267967332527),(290,1058472918307094642),(291,129205704024239),(293,128658296488054),(295,56630755123222),(296,8523269560994420498492),(297,132506655146159),(299,36876591438807675395645496),(301,1058448728513847352),(302,68311208710241123220471862),(304,7718396007),(305,124257096065138),(306,846779544618819698),(309,549505682912428097),(310,544999332425170969),(312,4362567728),(313,1058448728581857422),(314,1135044010798751859),(315,563016481593196636),(324,1139547610493157490),(325,8855121764102434971662),(326,67),(327,792693464311144478),(328,8338874179505261527154),(329,9335174027360043810930),(330,1135035761978138747),(331,1139547609419415666),(333,1139543209359646895),(336,9187564043225710067856),(337,1121525515335098482),(338,7651319838),(339,9866182799),(341,16643973235),(342,1099007517198532722),(344,71032915140395265203363866),(346,102266863558771),(348,102262836715616),(349,1116994970424598617),(350,9297843628466386624543),(351,106114617417881),(352,74962256289195869042802784),(353,107214867447922),(354,131951596798041),(355,1116998272918429726),(356,62128917241881),(357,136905372475507),(358,16376160370),(359,9150666030035837517881),(360,74960485185570016284041266),(362,35738087784477),(363,1080988713326919794),(364,53332153073689),(365,1117024657037074520),(366,136901480038550),(367,56523849499723059985375257),(368,8670843515787280916536),(369,136355549462582),(370,6899902032168378056819),(371,1134992877668802648),(372,9335174030111171690610),(373,837769594504372278),(374,6863013050369298194547),(375,139104932790386),(376,1085494515534356595),(377,1121528814138876018),(378,1116946039740956702),(379,1121528264047149174),(380,7584096348),(385,136355548954712),(386,581888342461598770553766887558),(387,131948911910927),(390,1053967119858139311),(391,475422173577717847109814796424),(394,1058448729051324530),(396,1058472917166243954),(397,13423403142),(398,9150449851753615007760),(399,1139539912099848367),(401,60479381282886),(402,1035927976699158551),(403,127008157278374),(404,106115422724249),(405,138550948356126),(406,128655343607866),(408,1080947479962910744),(409,131953878827066),(410,58639802126322833762140283),(412,132506654728307),(413,136901680873582),(414,9335137998007966375991),(415,129206240559238),(416,9335137998015349407858),(417,9298239982625782628448),(419,1049405241550372920),(420,131951059804248),(421,114905475375129),(423,1135009370880303128),(424,138551552852091),(425,12953264273),(426,8523238031952899784819),(427,131947905613910),(428,896269657999597593),(429,127008761045127),(431,1058452027854938254),(433,6604479378817808588825),(437,8560117965864955469854),(439,1085464826706386966),(446,1040455772025577647),(447,138555109113945),(448,837738256610631728),(449,1085491768768553075),(451,1522279352455815186),(456,101716570980494),(461,581890458266250536892253683846),(467,1139543212648005808),(474,463919145969704991),(476,106115221364881),(492,138546720432214),(518,69520318709038622393761814),(520,1116998272919207993),(521,128653061865561),(524,1121502422637977753),(530,1121502972125511855),(536,131956831346800),(543,1085484072456175761),(546,136905372663961),(549,119309226336310),(557,123615100178952993743429638),(583,1085474175173714095),(588,76169189644251362562154550),(596,517972787932512298),(607,136905574195408),(622,15839289450),(632,36574359938868021761073183),(633,53332220182593),(646,544983387358937113),(650,1139547609419432119),(656,1117021362931589240),(675,15053101678128404447290),(678,1121528812058198169),(686,4464643554371925901368),(701,101713214709819),(712,14942159955973048975366),(713,15089733908562725388294),(718,100617059180686),(719,1121528813870399688),(722,128655343706142),(725,842269899086766219),(729,15906463915),(730,1058442681200550027),(737,15705358563),(742,126449676247070),(743,15052993570294320398402),(744,9298194943326745714759),(745,32437673631758),(748,132506923581645),(750,1058466872805515403),(751,124804368777350),(752,80273610948643),(754,391843957598208031),(758,136904701427878),(759,1053944577587634200),(762,80273610948638),(763,1035908187906162790),(765,1080944184179867760),(836,436896998114123801),(840,7158178974346951868550),(844,102262702284858),(849,16108011631),(860,1040432681274704047),(876,15435948128),(902,1116972981198831736),(922,138553901154415),(940,136355548889177),(950,1116994970424639603),(953,1139547061341741273),(961,12282380438),(962,1139543212648366273),(964,119311240405195),(966,1058448728514674830),(968,828762948495417479),(973,128655343706208),(975,1058439924568932382),(978,16644882551),(981,136351656632407),(988,136905372598448),(991,4464621029226963279897),(993,1139543212648317130),(994,102816284008587),(996,80273610948694),(998,58639839069354975732777094),(999,6789108968389319221393),(1000,15571148995),(1002,1134987379708313724),(1004,80273610948704),(1005,8633913976300372017275),(1006,129207784300683),(1007,1040432131049119914),(1008,138555109113975),(1009,129758144053387),(1011,12214788126),(1012,819735405792378934),(1015,1040432131183337622),(1016,139103053611202),(1017,136351656386614),(1018,1116998272918749241),(1019,16643973216),(1023,136904768684215),(1024,132503433502859),(1026,136351656632350),(1027,16107036702),(1029,15705358447),(1034,1058448728581857446),(1047,74962256091011093334261825),(1048,127008761045158),(1055,1040432130981970062),(1056,15435948062),(1057,15704383518),(1058,16108044399),(1061,1139547611097555160),(1064,8855301925682266202142),(1067,15435948118),(1068,136904701657263),(1072,128655746261056),(1073,126456723005504),(1078,842274297670213779),(1082,4612231017210057261081),(1083,15704383584),(1084,1139543212648112304),(1087,131947905556510),(1090,1135039612953501872),(1093,6567734513308464062525),(1099,1040427732599423056),(1103,136904701427887),(1108,752166012715458582),(1115,7584096344),(1120,1139543212648317098),(1123,1139544862318485724),(1125,1116999922856960055),(1126,136355146301551),(1128,4353949547791953354774),(1129,100617059385494),(1137,824254950485975175),(1139,97318524018774),(1150,684627416971264024),(1158,9335137998014409965762),(1163,14564253830),(1165,139104396075216),(1172,47830836396057),(1174,68727597850734),(1179,1053922586415644778),(1183,100065758928910),(1184,1121528813870252208),(1188,4464621029226963206169),(1191,139103993348301),(1196,2080555025),(1199,128108608635078),(1200,396364600662482975),(1201,47832447049754),(1204,132506655146167),(1212,4464643547225100312598),(1213,9596821526),(1220,12282175623),(1221,1139516820946133145),(1222,869297544769020057),(1226,16644243545),(1227,106115557187614),(1235,131956830978078),(1238,62128917250113),(1241,56630687957006),(1254,100617059246103),(1261,851278747542053002),(1263,3154370582),(1265,66524816048153),(1269,1139543212648358064),(1271,436896997308817433),(1278,68723839295536),(1285,1040455772226904199),(1287,544988885588344857),(1290,1040432681274515591),(1298,47832447049742),(1299,47832447049745),(1304,1139544860908806301),(1309,66498373094883523647758358),(1314,15704383574),(1316,139104932790485),(1317,47830836387854),(1320,9335151511563212128460),(1330,1085495067505336465),(1335,10133692430),(1343,138554573168861),(1345,123314123386407213708361757),(1355,136904701575321),(1356,1121515617918664857),(1365,139104932995265),(1368,4353949547791886106646),(1377,128655075172406),(1380,10133823519),(1381,563003285641371677),(1383,1058448728716075162),(1388,9298275991628773335127),(1391,123615100291544634567647238),(1403,1058449279075868826),(1406,8633913992245169733770),(1407,1085463728604979342),(1414,1425519),(1417,4353868498392762802201),(1420,69823804902845401987997718),(1421,114912589840528),(1423,873796744135131270),(1428,1040432681274695830),(1429,752166012648308758),(1445,36876591452328371157786674),(1448,129207784546474),(1455,432393948578234423),(1456,131953609867318),(1463,824256600088977543),(1465,7158178970498392998043),(1467,127008760971398),(1469,126456722677824),(1471,12416573610),(1477,1139543212648366256),(1482,1058470170803527855),(1483,129205167136943),(1486,68725986951197),(1501,128655344214191),(1506,66526963753040),(1518,96768768655499),(1521,129208119345182),(1523,15637799054),(1526,127555698098265),(1528,58639839069350577686372486),(1531,14564303000),(1532,9150404794861318774800),(1534,66526963761232),(1535,8892393607397393309752),(1545,1053944579198673062),(1547,55012581810496695578968118),(1567,68725718106141),(1571,8670843516337842946223),(1578,132503433502890),(1579,806192165813674015),(1583,79172421222430),(1593,842274297670353043),(1598,1040432681274720431),(1599,127005942538390),(1600,127008761110662),(1604,1058472918978617519),(1612,100617059246230),(1625,517946396499173398),(1626,66526963794000),(1629,102264782405655),(1632,8486033747046773800982),(1640,6442901527),(1652,123315045737123898500644930),(1653,837770698042949747),(1680,1121523314500059289),(1691,17044376502283),(1694,11677196310),(1695,76170997470230226033410202),(1696,9187451442788793073848),(1700,11745239175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082628 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93c32e836f1281 0xd4323866101a6 0xde41b980170042 0x83c11c862e806b) (w 0x116c2e9406f83d2 0x68c06e80d91506 0x1bc4a0863b049e 0x18b431186250c7e)) (q (w 0xddc01a86390c4e 0x5c010837306f2 0x1e201ac19f051a 0x654021406f82b6) (w 0x1f22038c27b0ffe 0x74a03cc25d04c6 0x256512809380da 0x1cb2056c7ef0025))) (q (q (w 0x97c16a40b792c6 0x2e401e86fd04b2 0x198408e86e7017e 0x40405b40b9822a) (w 0x2de05c86cf0d02 0x3ca05cc5170e59 0x1b3a05fc4310306 0xa2a05cc0bf0172)) (q (w 0x4c00080bf860e 0x1cc0358295159e 0x6c340872d0172 0x240b180b7037a) (w 0x1ce0fa800d000a 0x12043ab808f08f1 0x1cc10c83f7066e 0x574210801b034a)))) (q (q (q (w 0x58c0de809b04ca 0x2dc004800d000a 0xb5c0de401b83ea 0x1a8a039c1f50172) (w 0x1ac58688450546 0x2cac5bb40dd8172 0x1d64127874f05ae 0x89c36780df01ba)) (q (w 0x2e400280730426 0x5a039c6810e5a 0x18fc4c580dd86a6 0x1d8412f82cf04d2) (w 0x89c36785e50d9e 0x11c340872d0426 0x35e00d807301ae 0x18fa074c4f10ec1))) (q (q (w 0x3412f826f01b6 0x15c01e86fd0012 0x5843a780e90d9e 0x2e427480d7037a) (w 0x1a0439d872d03ea 0x1cc023876101fa 0x3a436740d78036 0x57415682270e9e)) (q (w 0x1cc02380fd01ae 0x1cb439d86810036 0x1d8a00dc0b903ea 0x26340a08661009e) (w 0x9a431f82150e76 0x8ec00d825f059e 0x84c2f287590ec2 0x1a02027c72d0d02))))) (q (q (q (q (w 0x1d3a039c72d0bca 0x1cb406f824f08d2 0x14cc1e4804f0d02 0x13c039825f0a6a) (w 0xd940cf40738426 0x54c16280d78482 0x1cec396863f01a6 0x1b3c074c13f01b7)) (q (w 0x2c7c00d868100e6 0x1ce0028009001a 0x3b634083071449 0x3c642284b301e9) (w 0x24fa079c2150035 0x1f340008681060e 0x4c002800d0012 0x2d2c3a740f5816e))) (q (q (w 0x1040b2804f10b2 0x13a407a8af70eae 0x6c05c821300e6 0x3400487cd0d9e) (w 0x2dc1548005016e 0x2dc078806a809f 0x2fc34040738172 0x2b3c00980010e5a)) (q (w 0x2dc0068073011e 0x1d409b861a80e7 0x1a040768013144a 0x1a4414f86cf0e5a) (w 0x34002804f00e6 0x3a400d404f8012 0x240068b1f0d02 0x2602780f3000a)))) (q (q (q (w 0x1ce35184b30159 0x80a03ac0db0d01 0x5dc1ba83170646 0x16442c985b1007e) (w 0x54c087807f01ae 0x23e14689df029e 0x37c0a98367033d 0x1cec3968681015b)) (q (w 0xf2454b8758816f 0x6c3518075016e 0x1b3c0708072816f 0x6c03a8009016e) (w 0x1b9c00d80b90246 0xa342e74009809e 0x6614680188037 0x33a2039c28d15bd))) (q (q (w 0xa3401f40b7851a 0x2d614680b4807f 0x18205cc2870041 0xf40184061807a) (w 0x2fe28481328063 0x25e202bc50900ad 0x201405740db8a0e 0x3a6287806a815f)) (q (w 0x1afa076c9fd0c41 0x2ac2078c6cf0932 0x19403540f381be 0x3d62d2806a80cb) (w 0xcea07ec0d3049d 0x41e14380210a26 0x4260a983650789 0x34f2085c0d30fc2)))))) (q (q (q (q (q (w 0xde4085824f047e 0x8432280d301de 0x1c0c14380ef09e6 0x1cd4083410f807a) (w 0x67c3a041078eaa 0x3c06787c48243 0x413e879110da 0x1bb40c18106819f)) (q (w 0x1c0a067c723019e 0x50c023806f013a 0x68c06b8386820f 0x41c32280ef0d12) (w 0x14408680730bb6 0x1a7c0a9814f00fe 0x1a1c36a80df0e82 0x482028c6ed0e66))) (q (q (w 0x3dc32284450792 0x1442528763047e 0x10e43a086870e66 0x434047824c80a3) (w 0x1cd405a814f0436 0x1a7c3a580510eaa 0x1b5406f81430e82 0x34f437687330d0e)) (q (w 0x1ccc34386d501be 0x40bc864480a3 0x1ccc343808f8026 0x10e411f82d8820f) (w 0x93c3aa410d916e 0x1914077810d0243 0x436343873301be 0x90a093c04100b9)))) (q (q (q (w 0x9843ae412b888a 0xf2411a822d0256 0x1b543aa8735076a 0x41c54b810c8257) (w 0x67a099c7410daa 0x4cc1e488b7047e 0x41c086812b0872 0x1a1c39986d500a2)) (q (w 0x97c02d40518e82 0xf438181890086 0x41e39980d30242 0x41c086c1790025) (w 0x1914077810f0dda 0x1a1c3998051019e 0x23c39940518e82 0x191408582d8811f))) (q (q (w 0xdfc45b40cf8e66 0x36a083c74100a2 0x23c0678769139a 0x1a1c3a0805106fe) (w 0x2f72085c7330eaa 0x25643ea8621040e 0x326406580e101c6 0x41c3b1810b0312)) (q (w 0x1d04343808f019e 0x131a047c05106fe 0xdcc0ba8207038a 0x23c36a87410e66) (w 0x1d040cf80510ed2 0x5b2067c05106fe 0x1d040cf817504fe 0xdcc1a384c681c7))))) (q (q (q (q (w 0x38c3228269033e 0x1d040678703040a 0x1441bf87e10ed2 0xaf2067c08f0daa) (w 0x1d8a071c0130002 0x1a1c07180cf116e 0x1b54028837f0e82 0x12cc0354051811e)) (q (w 0x1fbc065805a811f 0x134412440cf8312 0x54a071c2670396 0x1e9403540d781ae) (w 0x42e257806a820f 0x1f22047c08f0025 0x257c3e8410f92c6 0x48600785df05f6))) (q (q (w 0x447e8a4b0f91 0x4c007812d0bea 0x4b628987c88257 0x15040d6810f0fd1) (w 0x4ac0078247126e 0x17dc096810a821f 0x17d4087810b8242 0x2d41b084a8821f)) (q (w 0x232c02b41338406 0x4cc3e4414389d2 0x4040a583f707f2 0xbfc2f087d9021e) (w 0x24dc0d285f505fa 0x17dc095812d048e 0x80a087c00f0242 0xf443e4412d86ea)))) (q (q (q (w 0x1c7c3ec85fb116e 0x1f6c1a880470f86 0xbf42ef810f0216 0x1f0c0df410f801e) (w 0x1f244d983790e2e 0x4842fb82fd0bbe 0xd4400787d9021e 0x50a087c00f0216)) (q (w 0x1f640a687c90282 0x6b40fc87e90e3e 0x24dc0858541035e 0xbfc2ef810f048e) (w 0x1f8a085c12b001e 0xa3c65a410f836a 0x1b4537412184ee 0xd14101412b91a6))) (q (q (w 0x682099c37506da 0x187a012c02504f6 0x1c428a4143840e 0x546195806a829b) (w 0x1bd436385170139 0x3641de801882b7 0x2fb40c883908033 0x54c0c2801300da)) (q (w 0x2e5c6a040d993be 0x72406c415d863e 0xf240a6862502db 0x3be31b80ef132a) (w 0x143c2a4811300d5 0x3aa0a6c0ef0c6a 0x12bc16280130672 0x5360a684a50966))))))) (q (q (q (q (q (q (w 0x5a61e4857b02d1 0x3ac0b482510589 0x265431a86330a26 0x3bc01e862f056e) (w 0x18b44ca804700d6 0x2dc096801a82d3 0x53c0a9807f00e6 0x18e431681690392)) (q (w 0x18dc1e783cb0c4e 0x6e31280ef0c6a 0x6c4ca83c900e1 0x104a00dc62502da) (w 0x12ac16280eb05e6 0x53400d84a5095e 0x1c4010401b932a 0x265400d83d30046))) (q (q (w 0x34c06c40738792 0x6c03987250cf2 0x1ce155806a8037 0x277c03fc0950025) (w 0x190c284806a816f 0x1eac03540d98c6a 0x18440d9813681d7 0x277c4ac81530026)) (q (w 0x762077c6770042 0x31fc0dd8b9713d6 0x9bc07780cb0042 0x1cc401e86f30e66) (w 0x5364ed8782825b 0x230410883e90aca 0x1cb43e18491036e 0x4b4394822d1292)))) (q (q (q (w 0x9ac02080ef0196 0x1bcc137892d0e66 0xaac39880210e4a 0x35c342412d807a) (w 0x404017414f8e7e 0x1bac0bc89290026 0x150c02081698d0a 0x5d60ed826c82db)) (q (w 0xc40b6817784de 0x5a20b6c2ab0036 0x6c155854302ee 0x2dec58941778082) (w 0x5b40bb86f50ce2 0x1a020b6c03d0556 0x6c0dd89eb135a 0x75a0bbc03d0ce2))) (q (q (w 0x6dc10888c1029a 0x8b445b86810922 0x34c65d867902ee 0x150c028816d0196) (w 0x4b403980410a76 0x35c363412d8036 0x35e0a7813d0cda 0x150c02081690045)) (q (w 0x77413485e4827b 0x5d20a6c2eb018e 0x4f40a681410822 0x72406b853b00a2) (w 0xaac00d812d0046 0x4c0d98c5481af 0x95c3968a450966 0x8439286f304de))))) (q (q (q (q (w 0xf42b782ab0e62 0x12441b98bfe825b 0x62402d413d85b2 0x53e07b8684829b) (w 0x594405831306f9 0x12cc24883c50026 0x53c1a5826f17fe 0x21d402841698556)) (q (w 0x5a60a7826f02d2 0x210425983390025 0x95c03a816901a6 0x53c2b782ab04de) (w 0x5a606b801b025a 0x5b601e803110c5 0x9bc259814d0025 0x19e439f86d901a6))) (q (q (w 0x6c096816d02d2 0xce4365412d81ae 0x2d8425984af0026 0x4b4011814f04d2) (w 0x8a0a6c01b01ae 0x35c096814f81ee 0x265c1028c4682d3 0x32cc33782e10ce2)) (q (w 0x201c42184b30026 0x5340b4866d0cea 0x53609681c901ae 0x4c46880950dbd) (w 0x1b1c43b82690966 0x7240a686790e7e 0x35c155812d0046 0x4b6001824481af)))) (q (q (q (w 0xb7a0a6c3130065 0x4a0b4c26f0412 0x98c38689df06b6 0x5b63428161025a) (w 0x1d4a0bac3171625 0x5b43d28177816a 0x1cc434280d30d3a 0x304c1bd814282db)) (q (w 0x93c3a9818905b2 0x34f4398801b01a6 0x1cc434280d302da 0x50e06b801b0606) (w 0x20c20b6c16112d1 0x6560c4818582c2 0x1dc0c4839118f9 0x93c3a9810d0412))) (q (q (w 0x1cc434280d30286 0x1e20a1c0d70036 0x82411d8161031a 0x34da03cc021062a) (w 0x151c07780cd00f6 0x15240b8865704d6 0x19dc34980b90042 0x222c4f1407b88ea)) (q (w 0x14456586570236 0x6c03c87a500f6 0x1bcc06b80210412 0x1e0a03dc143007a) (w 0x4c04081530196 0x19dc01e86f3019e 0x1bcc13780210412 0x20606b8143007a)))))) (q (q (q (q (q (w 0x4404087a504d5 0x84379820900f6 0x1ee0a1803d01ae 0xe3415684e90395) (w 0x20613785090192 0x6c0188be300d6 0x103c46340cd8a12 0x10fc2ae801709d2)) (q (w 0x124426e823117fe 0x2c41e240cf88ea 0x3be16480d30a12 0x142413780cf019a) (w 0x6c06b814300f6 0x1a043df867c8237 0x6c13780cf0236 0x50c03d80cd0a12))) (q (q (w 0x34c20640cf81ae 0xf400d80cf0ce2 0x50c03d80cd0a12 0x152c02b40cf81ae) (w 0x1424035826f141e 0x19c407e86f880af 0x33c028805701fb 0xf406b801b019a)) (q (w 0x1a02066c07b0286 0x2f8c33e8949027a 0x9bc02b816900a2 0xac0e98012819f) (w 0x35c06680cf00c2 0xae03d8143007a 0x4341048bbb0119 0x44104801b0252)))) (q (q (q (w 0x18406d81cc80c3 0x4410485a501a6 0x3f2030c50904d6 0x1ec01580610062) (w 0xf406b801b0286 0x291403c88568057 0x35c01582a501ee 0x1f6450583108057)) (q (w 0xab4131894f0356 0x1863858161025a 0x1cda03cc3c50e49 0x1e43cd831700c2) (w 0x1ac04c80c9071a 0x6c33c80d302d2 0x1cfc3fb872501ae 0x18601e802b0dea))) (q (q (w 0x1b64252816d0e75 0x35c015806110ee 0xd640b08b188057 0x1e6084819e80c3) (w 0x8c3d5801b0cda 0x1d8203dc02b0392 0xdcc1bc80511236 0x1bac04e82d90a7e)) (q (w 0x1ac04080ee811b 0x6c02b8051067a 0x15c5f18cc080af 0x1eac06b801b011a) (w 0x1ec01581c90046 0x1441a082da80af 0x1d4a040c06b0a7e 0x1bac342808102ea))))) (q (q (q (q (w 0x18613480608103 0x27ba046cb7b13dd 0x115c3c288b70162 0x9a4030808d03be) (w 0x236134814680c3 0x18404685d113dd 0x6c02b808100d6 0xb0c0e480230f56)) (q (w 0x15e03d802b01ae 0x1aa030c52100d5 0x315c0084081825e 0x184134806b0b4a) (w 0x8c3d5807b00ae 0x7fc19a40578056 0x1fc0bc802280c3 0x1ec02b802b0046))) (q (q (w 0x2f8c2e689ee80ff 0xac01180d700fe 0x1044124407f80f6 0x6c400881410426) (w 0x23601187ab00d6 0x23403583630021 0xac0e480230f56 0x15e03f807b00ae)) (q (w 0x15c34282690101 0x8c3d5807b00fe 0xa9202bc02b0392 0xac06b8057029e) (w 0x2fc21d873680af 0x9a40a381df0a1a 0x4a03dc73f00d6 0x12cc0b0873b04a6)))) (q (q (q (w 0x1ec43b86d9094a 0x6c0e480570d8e 0xac01187ab01ae 0x15e0a3806a8057) (w 0x1b2a03dc01f0e75 0xa94035407f849e 0x142400d80788103 0xac31b86350c86)) (q (w 0x38c1e1408d8c4a 0x236015808c813b 0x18fc5fe83731235 0x190c31b801b116e) (w 0x2ca404740b18056 0x45c03540bf84be 0x13ac0e580bf0193 0x190c284801b0226))) (q (q (w 0x23a05fc02b0c6a 0x14240648509032a 0x23c0dc834e811f 0x7240588051017e) (w 0x18d4312808d0196 0x9aa046c02b0c86 0x18d432185090956 0xac04680410c7a)) (q (w 0x9aa047c02b0c5e 0x18bc31a86430a12 0xac046863d0956 0x824168862a8163) (w 0x2c42f780110426 0x23431a86430a12 0x17ba047c02b011e 0x23406c81030282)))))))) (q (q (q (q (q (q (q (w 0x18f4255808f0056 0x34f2015c02b011a 0x73c01580430312 0x9ec28780210046) (w 0x23628780230056 0x32c011827b18fd 0xac0e7850f011a 0x8c012802a811b)) (q (w 0x253c4868070804b 0x1c4130872a80e3 0x1c1c01080230056 0x941ab822d0e52) (w 0x1aa012c7250036 0x96046802507b2 0x1c6046833b0055 0x54c0bc80930025))) (q (q (w 0xac093808f81a6 0x234012807100d6 0x31cc0d38d3c804b 0x9ec055825901ca) (w 0x8c01082090056 0x1c406581b880e3 0x1c601280230042 0x1cdc17488b70861)) (q (w 0x6c0c1827b0116 0x23601581a9059a 0x7a40ff81eb01d9 0x4c24784250862) (w 0x1b8c38782b702f2 0x144c015818304f6 0x144c0468051017a 0x34f2046c02500e2)))) (q (q (q (w 0xac13d804302f6 0x23603880d3011a 0x103c528834b097d 0x8f40d4801b006a) (w 0xc3c15040358056 0x1fc4001849b1462 0xc9c48b802d0526 0x6440ce819708a6)) (q (w 0x1b1c01a808b08d2 0xbbc5fb823d0352 0x234361802b006e 0xb601280710a2e) (w 0xf94193817f1a79 0x11a429985370446 0x221409c40358056 0xd40c881970466))) (q (q (w 0xdc069802b0036 0x23401685170d8e 0x1cda016c071004a 0x60c045c24f00f2) (w 0x34c016802b0036 0x1e40ad408d80e2 0x112049c0d3008e 0x7422986c702de)) (q (w 0x11a41e2831300f2 0xac00d81530116 0x23400d8093050e 0xac03880d3005a) (w 0x11a4110401d804a 0xb6454805a804b 0x1d2022c17b0085 0x2c3400e8339094a))))) (q (q (q (q (w 0x3dc36c405b803a 0x7402d807190ae 0xac012803880b7 0x74038805b003a) (w 0x21fc10687b8803b 0x1340cf860106e6 0x19e4015801b004b 0x60c015401d803a)) (q (w 0x9340b785ec80b7 0xccc5b083130436 0x6c55581410482 0xf4011850f0056) (w 0xf40e4802b04ea 0xa0401a4071803a 0xf40e487e70056 0x29943004035803a))) (q (q (w 0x1e443f806708c2 0x6c01a819f06e6 0xf40e480230056 0x4a01ac071003a) (w 0x25844ef8313113e 0x6c01a86c70cf2 0xf40e480230056 0x17341204035803a)) (q (w 0x724011801b0116 0x8a033c03d006e 0x17400e803d011e 0x19c035802b008e) (w 0x7401a803d006e 0x724011801b1982 0x7401a803d006e 0xac10586a280bb)))) (q (q (q (w 0x7601a805d003a 0x6c02d81c900f1 0x7431286350a1e 0x3a201ac01d0c6e) (w 0x2434425405d895e 0xac09386330706 0x174198801d0226 0x6c01a863b045a)) (q (w 0xd600e86370c6a 0x18ac0e4851700f1 0x189431a801b00b6 0x18d202dc01d0c6e) (w 0x4a033c01d03de 0x82402282dd1592 0xac13d8067008e 0x18ec01a801d0c4a))) (q (q (w 0x18aa009c01d00b6 0x18ec18b801312c2 0x18d400d862500b6 0xabc1284013803a) (w 0x1d640808a1517e2 0xbc41588b9711a6 0x91c01186770de6 0x1cc15d80410366)) (q (w 0x20fa00dc0130002 0x4c00081b30256 0x62c007401d8082 0xbc3c6811d023e) (w 0x1fca015c24700ee 0x4c000801d012a 0xf4433c82bb0082 0x10415d801b0056)))))) (q (q (q (q (q (w 0x6e009800100e6 0x8c010801d0ced 0x16445b82b88057 0x4c00082f1003a) (w 0x274013401d8a86 0x492013c2eb0eda 0x6cc0a980b7026e 0x1041558027006b)) (q (w 0x1b3c1bc8896804f 0x37c17581b30672 0x1b7a013c041004e 0x9c37a87f504b6) (w 0x6c0098001003a 0x1cc01585430082 0x9e0a683c4803b 0x4c64c87df0196))) (q (q (w 0x150c0e3879f0556 0xb1c12d40458082 0x7433880c7008a 0x6c03980410056) (w 0x1aa00dc0130002 0x413e818903da 0x8a00ec01b0026 0x180200ec01d01d2)) (q (w 0x21fc1bd8941040e 0xc7c690402b86e6 0x11c29d824700a2 0x400d801d024e) (w 0xad4009401b8026 0x12941008758803b 0x9a022c0130002 0xd5447380450ae2)))) (q (q (q (w 0x7400980010312 0x760098001139a 0x9e00982870569 0x2d8200ec01d0035) (w 0x4c00087f30672 0x2b40114045803a 0x129419c876080b3 0x8c009800107a2)) (q (w 0x6c02c801b003a 0x8a02cc01d008a 0x32cc36f4035806a 0x1643fa8877006a) (w 0x74011804501be 0x7600d80130002 0x9f40c4804319d5 0x7c37340438026))) (q (q (w 0x1b3a022c32d094a 0x4a00fcac3003e 0x167c4224059952e 0xf84225809502ca) (w 0x114011801300b2 0xf2402c40438086 0x114056801e808b 0x9c02180b9094a)) (q (w 0x6c00980010086 0x129403d401d803a 0x4c000801d10ee 0xce4403401d8036) (w 0x6c0098001003a 0x4c0ea8c988037 0x4c13c8cea803b 0x1b7c04a86c6803f))))) (q (q (q (q (w 0x7600e8022804f 0x1e3200fc17b003d 0x61c64c88e30112 0x1f74009801f0366) (w 0x74c15382e4803f 0x10e0d98b9507ea 0x7400f822d0152 0x326202dc22d0fba)) (q (w 0x19e009800f01c2 0x3417e810b0911 0x4c1768067001b 0x17419240678fba) (w 0xf44045407182a6 0x55c038814b02b2 0x150c0338073839e 0x1f7400e805b050e))) (q (q (w 0x4c000801b045a 0x7e00f804280b7 0x48c00980010dbe 0x16c36c81cf045a) (w 0x12c03e405b8036 0x1bac34c805d0142 0x8b43ee801d0dc6 0x1f3a025c0130002)) (q (w 0x34fc18280bb0322 0x2dcc0428187159e 0x91c1088273102a 0x81c3ee80130366) (w 0x12e02586de80cf 0xbb400681110025 0x1b2a03ac7dd0026 0x2bfc0b780f300ba)))) (q (q (q (w 0x4c000807100da 0x7400d8543039e 0x19c03a804b0fba 0x6c116805b040e) (w 0x1aa00ec0130002 0x66402e404b8db2 0xe6a038c0210dc6 0x61c64c83f5043a)) (q (w 0x1f740098247172a 0x8b4009800100e2 0x1bac34c81c080e3 0xf4445b804e80eb) (w 0x2e541fa802f05ca 0x4c00080750366 0x740388023045a 0x8c013801b00b6))) (q (q (w 0x6c009800100e2 0x1a8c091801d00b6 0x7600d81cf003a 0x9e3658a270c2d) (w 0xbe3038125013d 0x32027c54d0025 0x17640274007800e 0x43ee8007003a)) (q (w 0x3600d822d0026 0x13e0048d490bf5 0x3435181cf0675 0x57202dc01b003a) (w 0x90c5a88a991492 0x1c006805b0366 0x4c00087dd003a 0x1aa006c01b045a))))))) (q (q (q (q (q (q (w 0x6c0e78841018e 0x19c00f401d801a 0x8b40098001003a 0xcdc4d3401f8036) (w 0x3400f801d172a 0x6c11680130002 0x1040e7824a801b 0x1d3a006c01b001a)) (q (w 0x4a00dc05d116e 0x25841e4801d8186 0x1064ac861e803f 0x3402dc0dd0025) (w 0x19e15f801280bb 0x340338c8900b9 0x1740b2815e80bb 0x4a02ec0130002))) (q (q (w 0xafc02d407186a6 0x1d60098001001a 0x10c08282cb00e5 0x8b401e802300e2) (w 0x14429d80130002 0x3402e80750282 0x74194864c8087 0xee40438073173a)) (q (w 0x41400d83c904fe 0x14429d80430486 0x4c00080750282 0x8b4006803d0046) (w 0x484342401b80ba 0x191c0b381fd187e 0x5040288679057e 0x4c0008075050e)))) (q (q (q (w 0x1962006c01b001a 0x42a00dc7f505aa 0x26244008c5501c2 0xb2021c0131932) (w 0x99c016405d81be 0x804186825280e7 0x8c4103819a80eb 0x352418c8c1280f7)) (q (w 0x4006817f03fe 0x4c00a807d8026 0x2365e2882e802b 0x8ac1718a25015d) (w 0x23e0368021054e 0xe02049c40f0abd 0x126c0498051011a 0x7a4019831b0616))) (q (q (w 0x1ae418c808702d6 0x26240218c810302 0x84006803104f2 0x1f4009800102fe) (w 0x5fc00681848063 0x2942046c0130002 0xc6c1fb830b031e 0x79c001811900be)) (q (w 0x34207808f15fa 0x20c400a807d0062 0x234609803300ea 0x194009800102fe) (w 0xc43d5808d0072 0x2d7a001c0150042 0xc4c1e480f10692 0x227c54b80750512))))) (q (q (q (q (w 0x8cc0c1828508d2 0x340bf807d0006 0xe01080130002 0x7fc2da810b03c1) (w 0x10200ac0130002 0x317a018ca3b07a2 0xc4342868107a2 0x19e405a87368063)) (q (w 0x5c20780310d2a 0x32c070833f002a 0x32644c4804302f6 0x840098001001a) (w 0xc2019c0030f4a 0x54087834314fe 0x32c070800f067e 0x32644c4804302f6))) (q (q (w 0x40068033014a 0xc3d280210026 0x4c409a80f8802b 0x8dc04483f70052) (w 0xe9c0878b1b17ce 0x124448d88791716 0x43b982010536 0x3400b840f0026)) (q (w 0xce06f80488053 0x9c411481fb0639 0x3140a482af0166 0xfd419f80550012) (w 0x3400980330062 0x5400187a50042 0x25ec0f34009802e 0x5f41f882910902)))) (q (q (q (w 0xcc0048031000a 0x84009800105ea 0x103c00a80030f4a 0xa4043800d002e) (w 0x184c0198958800b 0x8400680050cf2 0x124403d4005802a 0x260098001001a)) (q (w 0x16cc23e80c107ed 0x54a014c00d03ea 0x1b400680210066 0xc443f82f48063) (w 0xfe42b2802903c6 0x24027802105f2 0xb0c0ff85b5001e 0x4c00080051a92))) (q (q (w 0xa600a82d3001a 0x28c014801b0dbd 0x3fa00dc015001a 0x79405381910f12) (w 0x34118815300da 0x55401d800103fe 0x11ec06a40298026 0xa2018c00d0ab2)) (q (w 0x841bc82f50066 0xfdc0188009009e 0x3140aa814503ea 0x7fc2da800f022a) (w 0x146a4800d0586 0x5420780130002 0x24c27482c10036 0x3140a283f70062)))))) (q (q (q (q (q (w 0x6c2078155022a 0x35242da800f03ea 0x4002800903fe 0x5416180030026) (w 0x1fcc03f4005801a 0x1a740bb40098042 0x400680730037 0xa63d280210026)) (q (w 0x2dec38083d112c1 0x3401980090052 0x2600a80030042 0x3400482a502a1) (w 0x2600280030f4a 0x1400480990095 0xa4a002c0030f4a 0xb341f08a99092a))) (q (q (w 0x3400981a9052e 0x180c28980b48013 0x5600689590c2e 0x1092014c0030042) (w 0xc6009800103fe 0x1e180800b000d 0x19ba005c13f0025 0x6d462a802910a2)) (q (w 0x2c06580e1001e 0x1e4400480510062 0x14009800104fa 0xf240454007800e) (w 0x1c0198003006e 0x4a004c00d0042 0xdc00482f7088a 0x2040018005000e)))) (q (q (q (w 0x1c01b8047001a 0x92c002c003000a 0x6a003c0030f4a 0x34004c08b07a2) (w 0x44e687a50042 0x41a005c0030026 0x14405800b0f36 0x1440580f50006)) (q (w 0x172005c0030f4a 0x148409d800f84ce 0x4c000800700c6 0xc3d280050042) (w 0x169413540078016 0x202c00386710d0a 0x1e00187a5000a 0x132005c0830b39))) (q (q (w 0x2c00a8617077e 0x98c01085130bee 0x3400180050b86 0x4003827d0f22) (w 0x11c405806b0026 0x560038003000a 0x26cc1b5806d17cd 0x2c300837b033e)) (q (w 0x8400a867d0bea 0xc00285c304c6 0x1c13e8791001a 0x2d2005c0130002) (w 0x19e439b8513139a 0x4006800b0d2a 0x2e00180210026 0x202c005803700d5))))) (q (q (q (q (w 0x1c0238003000a 0x1b1c66880b48007 0x1634a86790e6e 0x6e2003c00d0359) (w 0x1f145b7800701c2 0x4c000800d0412 0x2e0018053000f 0x233200ac08d10c1)) (q (w 0x2c00a8ac3001e 0x8c3d580130002 0x2e001808d000e 0xb2007c9590c0d) (w 0x3c4ac860b17f2 0x8c3d580130002 0x305a00ac003000e 0x6e3618061010a))) (q (q (w 0x8638f807700c1 0x184042808302c5 0x232c58c4029801a 0x84014830105f6) (w 0x4c00080150036 0x2c0088225000e 0x56001800d011a 0x6c303837b1789)) (q (w 0x89400a80df0da6 0x4006800b0022 0x23400380230026 0xa94075400b8006) (w 0xbd200ac023001a 0x44014860106f6 0x2c33a80150023 0x1c01180130002)))) (q (q (q (w 0x15a005c003011a 0x21dc36387f519a2 0x1eac046800b0e7e 0xc0038023001a) (w 0x400680688017 0x145c00740218026 0x4c00e80008053 0x1e2016c0070046)) (q (w 0xa4007802d0792 0x2c00180070046 0xf240f98a98801f 0x428b86c300b2) (w 0xa600380230026 0x1c011804500f1 0x2c001800f0052 0x67c00c803e801f))) (q (q (w 0x181c092837b0266 0x6606f868b0d92 0xf2454c80d116c1 0x1b0c561801900b2) (w 0x4c000800f01be 0xc01080070046 0xf2454b400f8016 0x4007802b033e)) (q (w 0x227a007c00b0026 0x19e4363801f0626 0x4c000800b001e 0x2e00180070046) (w 0x1ac00d811d0135 0x4c000800d0366 0x1b2c01784af006e 0x972007c0070046))))))))) (q (q (q (q (w 0x170c0ff8d490b56 0x34365802f001e 0x1c01180130002 0x2007c00b0006) (w 0x8c0078013012a 0x2200cc003000e 0x8c006800f01be 0xc003800b006e)) (q (w 0x4c12d80008013 0x19c416380150022 0x4c00080090cea 0x2600180070046) (w 0x33440358035025d 0x19e436387f50db2 0xdc00980010012 0x2600180070016))) (q (q (w 0x6440582350115 0x34009800f01be 0x1c00580370046 0x92007c0090006) (w 0x4c00782a5046a 0xc003800b001a 0x2c01b80050012 0xc0038023001a)) (q (w 0xa002c05b0007 0x50456c800780e2 0x4c0008067000a 0x26001803d0046) (w 0x4004808d0209 0x1932004c0030026 0xb9c5ce83c9005a 0x1a40b38051020a)))) (q (q (q (w 0x5c04382870282 0x24141806f0122 0x4c000800d00ce 0x2004c003007a) (w 0x140018013057e 0x29fc0e880fa800b 0x43c0b985dd012e 0x2b3c04480e70fba)) (q (w 0x20545b9817d0326 0x2dfc19481fd054e 0xf400681b306be 0x4c00080030282) (w 0x2b62005c005000e 0x29400581050652 0x401e8023001a 0x140a080070026))) (q (q (w 0x91c005400d8006 0x2e00280130002 0xf2400e802f004d 0x59c005810505ce) (w 0x504003800d0832 0x40048005050e 0xc01e80230026 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h16 h31 h39 h84 h86 h90 h95 h109 h111 h125 h128 h184
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2082628 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u84 Z1215 84),Z2344,(R Z3897 u79 79)⟩,⟨(R u39 Z320 39),(R u84 Z1438 84),Z2745,(R Z3977 u79 79)⟩,⟨Z618,(R u98 (R u65 Z1695 65) 98),(R (R Z3016 u90 90) u114 114),Z4077⟩,⟨(R u84 Z951 84),Z2053,(R u63 Z3271 63),(R u84 Z951 84)⟩⟩,⟨⟨(R u1 Z104 1),Z1260,Z2488,Z3917⟩,⟨Z401,Z1479,(R u63 Z2808 63),Z4017⟩,⟨(R Z665 u79 79),(R u34 Z1812 34),(R Z3092 u188 188),Z4101⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u34 Z2122 34),Z3489,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨Z194,Z1349,(R Z2615 u179 179),Z3937⟩,⟨(R u65 Z450 65),Z1512,(R (R Z2906 u119 119) u128 128),Z4036⟩,⟨Z718,(R Z1901 u103 103),(R u63 Z3135 63),(R Z4140 u112 112)⟩,⟨(R u18 Z1077 18),(R (R Z2191 u47 47) u171 171),Z3602,(R u18 Z1077 18)⟩⟩,⟨⟨Z244,Z1395,Z2678,Z3957⟩,⟨Z541,(R (R (R Z1629 u16 16) u31 31) u160 160),(R (R Z2959 u123 123) u125 125),Z4057⟩,⟨(R (R Z827 u79 79) u112 112),(R u39 Z1962 39),(R (R Z3225 u125 125) u128 128),Z4163⟩,⟨(R (R Z1177 u95 95) u119 119),Z2269,Z3765,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u84 Z1225 84),(R u109 Z2362 109),Z3902⟩,⟨(R (R Z348 u79 79) u103 103),Z1453,(R (R Z2752 u119 119) u125 125),Z3981⟩,⟨Z624,(R u98 Z1732 98),(R u63 Z3024 63),(R Z4085 u112 112)⟩,⟨Z961,(R (R Z2061 u103 103) u112 112),Z3317,Z961⟩⟩,⟨⟨(R u65 Z125 65),Z1280,Z2525,Z3922⟩,⟨Z405,(R (R Z1496 u95 95) u125 125),(R u63 Z2817 63),Z4021⟩,⟨Z681,(R u98 Z1828 98),Z3111,(R Z4118 u107 107)⟩,⟨Z1032,(R u98 Z2145 98),Z3496,Z1032⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1364 u31 31) u155 155),Z2624,Z3941⟩,⟨(R (R Z510 u66 66) u90 90),Z1525,(R Z2911 u128 128),Z4042⟩,⟨Z722,(R u34 Z1916 34),Z3177,Z4149⟩,⟨Z1130,Z2223,Z3635,Z1130⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1404,(R u84 Z2682 84),(R Z3961 u79 79)⟩,⟨Z565,(R (R Z1654 u95 95) u128 128),Z2965,Z4062⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1977 39),(R u63 Z3233 63),Z4167⟩,⟨Z1182,(R u111 (R u109 Z2304 109) 111),Z3794,Z1182⟩⟩⟩,⟨⟨⟨Z88,(R Z1232 u86 86),Z2374,(R Z3907 u107 107)⟩,⟨(R (R Z374 u16 16) u136 136),Z1457,Z2781,Z3990⟩,⟨(R Z643 u45 45),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z3031 63),Z4093⟩,⟨(R u84 (R u82 Z998 82) 84),Z2080,Z3325,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1286 u81 81) u90 90),(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨(R u1 Z421 1),Z1501,(R u63 Z2824 63),Z4028⟩,⟨Z700,(R u98 Z1838 98),(R (R Z3118 u123 123) u128 128),(R Z4122 u107 107)⟩,⟨Z1063,(R u98 Z2157 98),Z3505,Z1063⟩⟩,⟨⟨(R u65 Z221 65),Z1370,(R Z2643 u119 119),Z3946⟩,⟨Z518,Z1542,Z2922,Z4047⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R u98 Z1937 98),(R Z3199 u190 190),Z4155⟩,⟨(R (R Z1151 u31 31) u151 151),Z2229,Z3661,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u39 Z307 39),(R Z1418 u20 20),(R u84 Z2692 84),(R Z3966 u79 79)⟩,⟨Z604,Z1659,Z2989,Z4066⟩,⟨Z934,(R (R (R u39 Z1984 39) u47 47) u167 167),(R u63 Z3241 63),Z934⟩,⟨Z1190,(R u111 (R u109 Z2313 109) 111),Z3848,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1247,(R (R Z2456 u47 47) u176 176),Z3913⟩,⟨Z383,(R (R Z1470 u31 31) u157 157),(R (R Z2801 u86 86) u114 114),Z4009⟩,⟨(R u109 Z653 109),Z1782,Z3071,Z4097⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u109 Z2109 109),Z3357,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u84 Z175 84),(R u18 Z1306 18),Z2594,Z3932⟩,⟨(R u65 Z443 65),Z1506,Z2869,Z4032⟩,⟨Z713,(R Z1877 u45 45),(R Z3123 u128 128),(R Z4136 u112 112)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2163 98),Z3525,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1390 u95 95) u123 123),Z2652,(R Z3952 u112 112)⟩,⟨Z525,(R (R Z1552 u86 86) u90 90),Z2946,Z4051⟩,⟨Z817,(R u98 Z1944 98),Z3221,Z4159⟩,⟨Z1156,Z2235,Z3703,Z1156⟩⟩,⟨⟨Z314,(R u84 Z1428 84),(R Z2726 u181 181),(R (R Z3972 u79 79) u112 112)⟩,⟨Z614,(R u34 (R u1 Z1669 1) 34),Z2994,Z4073⟩,⟨(R Z941 u20 20),(R u39 Z2019 39),(R u63 Z3267 63),(R Z941 u20 20)⟩,⟨Z1197,Z2329,Z3868,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1216,Z2345,Z3898⟩,⟨Z329,Z1439,(R (R Z2747 u119 119) u125 125),(R Z3978 u79 79)⟩,⟨Z619,(R u34 (R Z1729 u2 2) 34),(R (R Z3017 u90 90) u114 114),Z4078⟩,⟨(R u84 Z952 84),Z2056,(R u63 Z3272 63),(R u84 Z952 84)⟩⟩,⟨⟨(R u65 Z115 65),Z1273,Z2499,Z3918⟩,⟨Z402,Z1481,(R u63 Z2811 63),Z4018⟩,⟨Z671,(R Z1824 u164 164),(R Z3093 u188 188),Z4102⟩,⟨(R u84 Z1021 84),(R u34 Z2125 34),Z3491,(R u84 Z1021 84)⟩⟩,⟨⟨(R u1 Z199 1),Z1351,(R Z2616 u179 179),Z3938⟩,⟨(R u65 Z452 65),Z1513,(R (R Z2907 u119 119) u128 128),Z4037⟩,⟨Z719,Z1905,(R u63 Z3137 63),Z4143⟩,⟨(R u18 Z1081 18),(R (R Z2193 u47 47) u171 171),Z3613,(R u18 Z1081 18)⟩⟩,⟨⟨Z275,Z1398,Z2679,Z3958⟩,⟨Z546,(R (R (R Z1630 u16 16) u31 31) u160 160),(R (R Z2960 u123 123) u125 125),Z4059⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1964 39),(R (R Z3226 u125 125) u128 128),Z4164⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2270 u107 107) u112 112),Z3771,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u84 Z1226 84),(R u109 Z2363 109),Z3903⟩,⟨(R (R Z350 u79 79) u103 103),Z1454,Z2753,Z3983⟩,⟨Z626,(R u98 Z1735 98),(R u63 Z3025 63),(R Z4086 u112 112)⟩,⟨Z962,(R (R Z2062 u103 103) u112 112),Z3318,Z962⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1282 u81 81) u90 90),(R (R Z2537 u81 81) u114 114),Z3923⟩,⟨Z406,(R (R Z1497 u95 95) u125 125),(R u63 (R u39 Z2820 39) 63),(R Z4023 u107 107)⟩,⟨Z691,(R u98 Z1829 98),Z3112,(R Z4119 u107 107)⟩,⟨Z1038,(R u98 Z2148 98),Z3498,Z1038⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1366 u31 31) u155 155),Z2630,Z3943⟩,⟨Z512,Z1529,Z2912,Z4044⟩,⟨Z735,(R u34 Z1917 34),Z3184,Z4151⟩,⟨Z1135,Z2224,Z3637,Z1135⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1406,(R u84 Z2683 84),(R Z3963 u79 79)⟩,⟨Z595,(R (R Z1655 u95 95) u128 128),Z2966,Z4063⟩,⟨(R u18 Z896 18),(R (R (R u39 Z1979 39) u47 47) u167 167),(R u63 Z3234 63),(R u18 Z896 18)⟩,⟨Z1184,(R u111 (R u109 Z2306 109) 111),Z3800,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1235,Z2375,(R Z3909 u112 112)⟩,⟨(R (R Z375 u16 16) u136 136),Z1465,Z2782,(R Z3995 u107 107)⟩,⟨Z650,Z1746,(R u63 Z3035 63),Z4094⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z2089 u45 45),Z3327,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1290 18),(R u34 (R u18 Z2557 18) 34),Z3927⟩,⟨(R u1 Z423 1),Z1502,(R u63 (R u39 Z2826 39) 63),Z4029⟩,⟨Z701,(R u98 Z1839 98),(R (R Z3119 u123 123) u128 128),(R Z4123 u107 107)⟩,⟨Z1064,(R u98 Z2158 98),Z3506,Z1064⟩⟩,⟨⟨(R u65 Z226 65),Z1375,(R (R Z2645 u119 119) u123 123),Z3947⟩,⟨Z519,(R (R Z1547 u86 86) u90 90),(R Z2934 u185 185),Z4048⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R u98 Z1938 98),(R Z3200 u190 190),Z4156⟩,⟨(R (R Z1153 u31 31) u151 151),Z2230,Z3665,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z308,(R u84 Z1425 84),(R u84 Z2693 84),(R Z3967 u79 79)⟩,⟨Z610,(R u34 (R u1 Z1663 1) 34),Z2990,(R Z4068 u107 107)⟩,⟨Z935,Z2011,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z935⟩,⟨Z1191,(R u111 (R u109 Z2315 109) 111),Z3849,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1248,(R (R (R Z2458 u16 16) u47 47) u176 176),Z3914⟩,⟨Z388,(R (R Z1471 u31 31) u157 157),(R (R Z2802 u86 86) u114 114),Z4011⟩,⟨(R u109 Z654 109),(R (R Z1794 u103 103) u107 107),Z3075,Z4098⟩,⟨(R u84 (R u82 Z1009 82) 84),(R Z2114 u107 107),Z3445,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1341,Z2604,Z3934⟩,⟨(R u65 Z446 65),Z1507,Z2874,Z4033⟩,⟨Z714,(R u109 Z1886 109),(R u63 Z3125 63),(R Z4137 u112 112)⟩,⟨(R (R Z1071 u81 81) u86 86),Z2174,Z3559,(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1392 u95 95) u123 123),Z2655,Z3953⟩,⟨Z529,Z1606,Z2947,Z4052⟩,⟨Z820,(R u98 Z1948 98),Z3222,Z4160⟩,⟨Z1158,Z2240,Z3706,Z1158⟩⟩,⟨⟨(R u39 Z315 39),(R u84 Z1429 84),Z2732,(R Z3973 u79 79)⟩,⟨Z615,(R u98 (R u65 Z1689 65) 98),Z2997,Z4074⟩,⟨(R u84 Z948 84),(R u39 Z2020 39),(R u63 Z3268 63),(R u84 Z948 84)⟩,⟨Z1202,Z2341,Z3872,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1217,(R Z2354 u45 45),Z3900⟩,⟨Z332,(R u84 Z1440 84),(R (R Z2748 u119 119) u125 125),(R Z3979 u79 79)⟩,⟨Z620,(R u98 Z1730 98),(R u63 Z3019 63),(R Z4081 u107 107)⟩,⟨(R u84 Z953 84),(R (R Z2058 u103 103) u112 112),(R u63 Z3273 63),(R u84 Z953 84)⟩⟩,⟨⟨(R u65 Z117 65),Z1274,Z2511,(R Z3919 u79 79)⟩,⟨Z403,Z1490,(R u63 (R u39 Z2814 39) 63),Z4019⟩,⟨Z679,(R u98 Z1826 98),(R Z3094 u188 188),(R (R Z4115 u107 107) u112 112)⟩,⟨Z1023,(R u34 Z2128 34),Z3493,Z1023⟩⟩,⟨⟨(R u1 Z205 1),Z1356,(R Z2619 u179 179),Z3939⟩,⟨Z486,Z1514,(R (R Z2909 u119 119) u128 128),(R Z4039 u107 107)⟩,⟨Z720,(R u34 Z1910 34),(R u63 Z3139 63),Z4145⟩,⟨(R u18 Z1087 18),(R (R Z2195 u47 47) u171 171),Z3632,(R u18 Z1087 18)⟩⟩,⟨⟨Z282,Z1400,(R u84 Z2680 84),Z3959⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R Z1631 u16 16) u31 31) u160 160),(R (R Z2961 u123 123) u125 125),Z4060⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1965 39),(R (R Z3227 u125 125) u128 128),Z4165⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2271 u107 107) u112 112),Z3773,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1227 84),(R u109 Z2364 109),Z3904⟩,⟨(R (R Z351 u79 79) u103 103),Z1455,Z2755,Z3985⟩,⟨Z630,(R u98 Z1736 98),(R u63 Z3029 63),Z4089⟩,⟨Z963,Z2064,Z3319,Z963⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1283 u81 81) u90 90),(R (R Z2538 u81 81) u114 114),Z3924⟩,⟨(R u1 Z417 1),(R (R Z1499 u95 95) u125 125),(R u63 Z2821 63),(R Z4025 u112 112)⟩,⟨(R (R Z694 u16 16) u142 142),(R u98 Z1836 98),Z3113,(R Z4120 u107 107)⟩,⟨Z1046,(R u98 Z2151 98),Z3500,Z1046⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1367 u31 31) u155 155),(R (R Z2641 u119 119) u123 123),Z3944⟩,⟨Z513,Z1530,Z2918,Z4045⟩,⟨(R (R (R Z746 u16 16) u47 47) u143 143),(R u34 Z1923 34),Z3187,Z4153⟩,⟨Z1139,Z2226,Z3639,Z1139⟩⟩,⟨⟨Z300,Z1407,Z2690,(R Z3964 u79 79)⟩,⟨Z596,(R (R Z1656 u95 95) u128 128),Z2977,Z4064⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R (R u39 Z1982 39) u47 47) u167 167),(R u63 Z3237 63),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1185,(R u109 Z2307 109),Z3817,Z1185⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1236,(R Z2381 u112 112),Z3910⟩,⟨(R (R Z377 u16 16) u136 136),Z1467,Z2787,(R Z3999 u112 112)⟩,⟨(R u109 Z651 109),(R u39 Z1751 39),(R u63 Z3036 63),Z4095⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u109 Z2096 109),Z3328,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R u18 Z1299 18),(R u34 (R u18 Z2560 18) 34),(R Z3929 u107 107)⟩,⟨(R u1 Z424 1),Z1503,Z2859,Z4030⟩,⟨Z703,(R u98 Z1840 98),(R (R Z3120 u123 123) u128 128),(R Z4133 u112 112)⟩,⟨Z1065,(R u98 Z2160 98),Z3521,Z1065⟩⟩,⟨⟨(R u65 Z227 65),Z1381,(R (R Z2646 u119 119) u123 123),Z3948⟩,⟨Z522,(R (R Z1548 u86 86) u90 90),(R Z2935 u185 185),Z4049⟩,⟨Z814,(R u98 Z1942 98),(R Z3201 u190 190),Z4157⟩,⟨(R (R Z1154 u31 31) u151 151),Z2231,Z3670,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u39 Z309 39),Z1426,Z2700,(R Z3968 u79 79)⟩,⟨Z612,(R u34 (R u1 Z1666 1) 34),Z2991,(R Z4070 u112 112)⟩,⟨(R Z938 u20 20),(R u39 Z2013 39),(R u63 Z3265 63),(R Z938 u20 20)⟩,⟨Z1192,(R u111 (R u109 Z2317 109) 111),Z3854,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1251,(R (R (R Z2459 u16 16) u47 47) u176 176),Z3915⟩,⟨Z394,(R (R Z1473 u31 31) u157 157),(R (R Z2804 u86 86) u114 114),Z4013⟩,⟨(R u109 Z663 109),Z1799,Z3081,Z4099⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2117,Z3449,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u84 Z186 84),Z1343,Z2607,Z3935⟩,⟨(R u65 Z447 65),Z1509,Z2897,Z4034⟩,⟨Z716,(R u109 Z1887 109),(R u63 Z3126 63),(R Z4138 u112 112)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2179,Z3560,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1393 u95 95) u123 123),(R Z2670 u20 20),Z3955⟩,⟨Z530,Z1617,Z2948,(R Z4054 u107 107)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1950 98),Z3223,Z4161⟩,⟨Z1167,Z2242,Z3745,Z1167⟩⟩,⟨⟨Z317,Z1430,Z2733,(R Z3975 u79 79)⟩,⟨Z616,(R u98 (R u65 Z1692 65) 98),Z3003,Z4075⟩,⟨(R u84 Z949 84),(R u39 Z2021 39),(R u63 Z3269 63),(R u84 Z949 84)⟩,⟨(R u84 Z1213 84),Z2342,Z3895,(R u84 Z1213 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1218,(R u109 Z2361 109),Z3901⟩,⟨(R Z347 u79 79),Z1447,(R (R Z2750 u119 119) u125 125),(R Z3980 u79 79)⟩,⟨Z621,(R u98 Z1731 98),(R u63 Z3023 63),(R Z4082 u107 107)⟩,⟨Z960,(R (R Z2059 u103 103) u112 112),(R u63 Z3274 63),Z960⟩⟩,⟨⟨(R u65 Z118 65),Z1277,Z2513,Z3920⟩,⟨Z404,(R (R Z1495 u95 95) u125 125),(R u63 Z2815 63),Z4020⟩,⟨Z680,(R u98 Z1827 98),(R Z3096 u188 188),(R Z4116 u107 107)⟩,⟨Z1025,(R u34 Z2137 34),Z3495,Z1025⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1363 u31 31) u155 155),(R Z2620 u179 179),(R Z3940 u79 79)⟩,⟨Z498,Z1516,(R (R Z2910 u119 119) u128 128),(R Z4041 u112 112)⟩,⟨Z721,(R u34 Z1911 34),(R Z3149 u45 45),Z4147⟩,⟨Z1129,(R (R Z2196 u47 47) u171 171),Z3633,Z1129⟩⟩,⟨⟨Z288,Z1401,Z2681,Z3960⟩,⟨(R (R Z564 u79 79) u107 107),Z1644,(R (R Z2964 u123 123) u125 125),Z4061⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1968 39),(R u63 Z3232 63),Z4166⟩,⟨(R (R Z1181 u95 95) u119 119),(R u111 (R u109 Z2303 109) 111),Z3774,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1228,(R u109 Z2365 109),Z3905⟩,⟨(R (R Z352 u79 79) u103 103),Z1456,Z2779,Z3987⟩,⟨Z632,(R u98 Z1739 98),(R u63 Z3030 63),Z4092⟩,⟨(R u84 (R u82 Z997 82) 84),Z2067,Z3321,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1285 u81 81) u90 90),(R (R Z2539 u81 81) u114 114),Z3925⟩,⟨(R u1 Z420 1),Z1500,(R u63 (R u39 Z2823 39) 63),Z4026⟩,⟨Z698,(R u98 Z1837 98),Z3117,(R Z4121 u107 107)⟩,⟨Z1048,(R u98 Z2154 98),Z3503,Z1048⟩⟩,⟨⟨(R u1 Z213 1),Z1369,(R (R Z2642 u119 119) u123 123),Z3945⟩,⟨Z517,Z1536,Z2919,Z4046⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R u98 Z1932 98),(R Z3198 u190 190),Z4154⟩,⟨(R (R Z1150 u31 31) u151 151),Z2228,Z3641,(R (R Z1150 u31 31) u151 151)⟩⟩,⟨⟨(R u39 Z304 39),Z1413,(R u84 Z2691 84),(R Z3965 u79 79)⟩,⟨Z598,(R (R Z1657 u95 95) u128 128),Z2978,Z4065⟩,⟨Z917,(R (R (R u39 Z1983 39) u47 47) u167 167),(R u63 Z3238 63),Z917⟩,⟨Z1186,(R u109 Z2309 109),Z3823,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1242,Z2446,Z3912⟩,⟨Z380,(R (R Z1469 u31 31) u157 157),Z2793,Z4007⟩,⟨Z652,(R u39 Z1763 39),(R u63 Z3037 63),Z4096⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u109 Z2097 109),Z3352,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨Z172,(R u18 Z1303 18),(R u34 (R u18 Z2561 18) 34),(R Z3931 u112 112)⟩,⟨(R u65 Z440 65),Z1504,Z2866,Z4031⟩,⟨Z705,Z1852,(R (R Z3122 u123 123) u128 128),(R Z4135 u112 112)⟩,⟨Z1069,(R u98 Z2161 98),Z3524,Z1069⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1389 u95 95) u123 123),Z2647,(R Z3950 u107 107)⟩,⟨Z524,(R (R Z1551 u86 86) u90 90),(R Z2938 u185 185),Z4050⟩,⟨Z815,(R u98 Z1943 98),Z3220,Z4158⟩,⟨(R (R Z1155 u31 31) u151 151),Z2233,Z3697,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u39 Z310 39),Z1427,(R Z2722 u181 181),(R (R Z3970 u79 79) u107 107)⟩,⟨Z613,(R u34 (R u1 Z1668 1) 34),Z2992,Z4071⟩,⟨(R Z940 u20 20),(R u39 Z2016 39),(R u63 Z3266 63),(R Z940 u20 20)⟩,⟨Z1196,(R (R u109 Z2327 109) u125 125),Z3866,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1254,(R (R (R Z2460 u16 16) u47 47) u176 176),Z3916⟩,⟨Z400,Z1478,(R (R Z2805 u86 86) u114 114),Z4015⟩,⟨(R u109 Z664 109),(R u34 Z1810 34),Z3084,Z4100⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u34 Z2119 34),Z3488,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u84 Z187 84),Z1344,Z2613,Z3936⟩,⟨(R u65 Z449 65),Z1510,Z2901,Z4035⟩,⟨Z717,(R u109 Z1898 109),(R u63 Z3128 63),(R Z4139 u112 112)⟩,⟨(R (R Z1074 u81 81) u86 86),Z2180,Z3582,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z239 65),Z1394,(R Z2673 u20 20),Z3956⟩,⟨Z531,(R (R Z1628 u31 31) u160 160),Z2958,(R Z4056 u112 112)⟩,⟨(R (R Z826 u79 79) u112 112),Z1955,(R (R Z3224 u125 125) u128 128),Z4162⟩,⟨(R Z1176 u95 95),Z2265,Z3756,(R Z1176 u95 95)⟩⟩,⟨⟨(R u39 Z318 39),(R u84 Z1437 84),Z2736,(R Z3976 u79 79)⟩,⟨Z617,(R u98 (R u65 Z1694 65) 98),(R (R Z3015 u90 90) u114 114),Z4076⟩,⟨(R u84 Z950 84),Z2031,(R u63 Z3270 63),(R u84 Z950 84)⟩,⟨(R u84 Z1214 84),Z2343,Z3896,(R u84 Z1214 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
