import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2075367 : Store4 := (node (node (node (node (node (lf 548871) (lf 101167352135830) (lf 136905372803303) (lf 9664413712)) (node (lf 792721505079378056) (lf 1679561) (lf 134156727894194) (lf 704547)) (node (lf 1318945) (lf 62128917192783) (lf 3178789) (lf 131953878499386)) (node (lf 26941189349415) (lf 119311240331416) (lf 3514795) (lf 1876058))) (node (node (lf 2617368583) (lf 1531963) (lf 129758144512202) (lf 105563317338136)) (node (lf 14161436819) (lf 1646665) (lf 2039929) (lf 16643981347)) (node (lf 319523) (lf 63228026216531) (lf 3162419) (lf 136352327729216)) (node (lf 96218677297294) (lf 53332555800657) (lf 3457387) (lf 15436914790))) (node (node (lf 1188989885655097350) (lf 4228341815) (lf 132507057627309) (lf 1335452)) (node (lf 12282159251) (lf 1663051) (lf 16980541660) (lf 128654538260526)) (node (lf 56628540137479) (lf 14564368533) (lf 3178821) (lf 15705071722)) (node (lf 864788446912544912) (lf 8929260084949279064226) (lf 3506547) (lf 131957099724906))) (node (node (lf 9731956875) (lf 1597507) (lf 132507057660081) (lf 16241623154)) (node (lf 7969822190145161576596) (lf 15906480331) (lf 3326211) (lf 128655075131446)) (node (lf 129204361732267) (lf 48934106603545) (lf 3408215) (lf 16107044942)) (node (lf 1089973376620322978) (lf 13208337187768711561254) (lf 3408255) (lf 1089973376620322978)))) (node (node (node (lf 1335431) (lf 35737953558553) (lf 1080992019110461640) (lf 126453501706256)) (node (lf 7674638256168252850312) (lf 1876173) (lf 2007157) (lf 786467)) (node (lf 53330676293649) (lf 53331750395921) (lf 3309861) (lf 12885450816)) (node (lf 11142112670088899674150) (lf 6241869907) (lf 3342691) (lf 16241279066))) (node (node (lf 4765048839) (lf 3959840811) (lf 1941613) (lf 10201251864)) (node (lf 116558702747794) (lf 7047159881) (lf 13872528070710125199416) (lf 100067235512366)) (node (lf 1368227) (lf 1744981) (lf 3473719) (lf 704579)) (node (lf 62125695688721) (lf 12987084341976316444752) (lf 3260781) (lf 16108003440))) (node (node (lf 109960827576454) (lf 35738356162593) (lf 9298240007367613317292) (lf 12886179904)) (node (lf 48930482233367) (lf 129206375243915) (lf 25636634686) (lf 16912859182)) (node (lf 100617059360903) (lf 48934106587207) (lf 3293509) (lf 16241942642)) (node (lf 1080969475564863632) (lf 860261) (lf 3309941) (lf 133057014022256))) (node (node (lf 11745239183) (lf 811075) (lf 132506722107568) (lf 11678277678)) (node (lf 6107389971) (lf 44535523139655) (lf 3514795) (lf 16912924726)) (node (lf 102816082649227) (lf 66526426882121) (lf 3178841) (lf 737366)) (node (lf 1499191) (lf 127558852821190) (lf 3539327) (lf 1499191)))) (node (node (node (lf 1597579) (lf 106115288719513) (lf 59930565173291) (lf 136349106503696)) (node (lf 3422740499) (lf 47834058006599) (lf 139104933028083) (lf 15435874339)) (node (lf 12953329821) (lf 132505178579089) (lf 3326247) (lf 12885639232)) (node (lf 97318524510375) (lf 1810525) (lf 3457383) (lf 1876064))) (node (node (lf 10134610055) (lf 1532074) (lf 139104396091627) (lf 15369175064)) (node (lf 47832447000599) (lf 14564270279) (lf 136905641238713) (lf 13087653934)) (node (lf 19596607522) (lf 7852466261) (lf 3277117) (lf 786499)) (node (lf 132503030849709) (lf 12987084341976047943712) (lf 3441009) (lf 16644874360))) (node (node (lf 13624500363) (lf 35737953509409) (lf 62129722499121) (lf 1278038)) (node (lf 84628054252200188107210760) (lf 5436448843) (lf 8657969249) (lf 13087719478)) (node (lf 819750800901554310) (lf 1540279456911474758) (lf 3375433) (lf 2064579)) (node (lf 63225610002451) (lf 1908965) (lf 3424633) (lf 16913416306))) (node (node (lf 18143082831881) (lf 1859779) (lf 64329148424243) (lf 12483584058)) (node (lf 14765260957) (lf 1504246261309063182) (lf 3293449) (lf 12482887738)) (node (lf 6862972516324592599178) (lf 53332287332377) (lf 3473755) (lf 15435874390)) (node (lf 11437260579666835947542) (lf 1908841) (lf 95667175669776) (lf 11437260579666835947542)))) (node (node (node (lf 1105927) (lf 105565532897432) (lf 1630362445917274154) (lf 10939990040)) (node (lf 12013707411) (lf 98531217785703672605851654) (lf 1135043461982863588) (lf 16107044899)) (node (lf 88521223381137) (lf 1728595) (lf 3440943) (lf 126456722931776)) (node (lf 792729753094504590) (lf 139103053717661) (lf 3309929) (lf 16241279072))) (node (node (lf 13355901063) (lf 2588736) (lf 139104127639725) (lf 133051108442136)) (node (lf 100615582834835) (lf 14027399305) (lf 136904768684216) (lf 11677728814)) (node (lf 1368103) (lf 16443416787) (lf 3473729) (lf 1876163)) (node (lf 106114751766673) (lf 106994141352965631956762658) (lf 3539313) (lf 131956831289446))) (node (node (lf 1171471) (lf 12953518240) (lf 13577380161132188794928) (lf 1876124)) (node (lf 101715094446217) (lf 7315529805) (lf 3187075) (lf 12214599734)) (node (lf 58827831894059) (lf 1540278906820018198) (lf 3457359) (lf 827470)) (node (lf 133603213631667) (lf 57731273482311) (lf 3219847) (lf 133603213631667))) (node (node (lf 88520417992841) (lf 11953940565911115726914) (lf 1666395090623021106) (lf 1335363)) (node (lf 1319063) (lf 53331750412365) (lf 3375385) (lf 12483076154)) (node (lf 15906218155) (lf 103972048137830297449857048) (lf 3375457) (lf 16643981398)) (node (lf 101717107957911) (lf 66528037642313) (lf 9664225296) (lf 101717107957911))))) (node (node (node (node (lf 1161964990027153414) (lf 101167352037526) (lf 132506789404873) (lf 9664462864)) (node (lf 936836693155233928) (lf 1745097) (lf 134156727763122) (lf 1335382)) (node (lf 35736342700049) (lf 53331750412305) (lf 3195173) (lf 133053390143546)) (node (lf 26941189349391) (lf 136354006204568) (lf 3539297) (lf 15435874394))) (node (node (lf 4764852231) (lf 3959840811) (lf 129758144512170) (lf 10201096216)) (node (lf 86321931657363) (lf 5436416071) (lf 66528306077785) (lf 16644333688)) (node (lf 352291) (lf 50033618214931) (lf 3359031) (lf 16913006656)) (node (lf 1450033) (lf 53332555800609) (lf 3506539) (lf 15704342629))) (node (node (lf 84122371432583) (lf 4228341807) (lf 139104127393965) (lf 11678220334)) (node (lf 12282159239) (lf 50033081294923) (lf 16980476124) (lf 131953073193006)) (node (lf 10846928735012479320070) (lf 16443482325) (lf 3195205) (lf 16107044931)) (node (lf 1080969475564880044) (lf 8929278099347788546210) (lf 3539315) (lf 133056611369066))) (node (node (lf 96216999387275) (lf 581699) (lf 132506990739664) (lf 16644276344)) (node (lf 7969822186296669536392) (lf 14832771277) (lf 3350935) (lf 131953610063926)) (node (lf 102815948431499) (lf 53332287348809) (lf 3424599) (lf 16241279054)) (node (lf 1089971177395601554) (lf 1612345848116068390) (lf 3441023) (lf 1089971177395601554)))) (node (node (node (lf 1597575) (lf 66524816023607) (lf 1117020816129425608) (lf 128652524994576)) (node (lf 936845490254913672) (lf 1876181) (lf 66528306159701) (lf 1335392)) (node (lf 1297089471455625232) (lf 62128917192777) (lf 3326245) (lf 13087801408)) (node (lf 11142112670088899674126) (lf 6241869899) (lf 3359079) (lf 16643981402))) (node (node (lf 79187223900077411688054791) (lf 12550815914) (lf 62129722712141) (lf 10201284632)) (node (lf 1237015) (lf 5973286921) (lf 13872528070710125068344) (lf 102266258800686)) (node (lf 1400995) (lf 6241820755) (lf 3506487) (lf 1597526)) (node (lf 62126769446929) (lf 12986944727638820388896) (lf 3342701) (lf 16241279077))) (node (node (lf 109961364447366) (lf 4362543153) (lf 1974385) (lf 1278019)) (node (lf 48932092846103) (lf 128656552321218) (lf 8658034801) (lf 102266795671606)) (node (lf 127005875364007) (lf 48934106587159) (lf 3342661) (lf 16643981379)) (node (lf 1466419) (lf 893029) (lf 3342709) (lf 136355548954736))) (node (node (lf 11745222795) (lf 1630403) (lf 1085497268139327664) (lf 12214255651)) (node (lf 18925174802) (lf 44535523139599) (lf 3547567) (lf 105565599039546)) (node (lf 129205167055019) (lf 48934106505241) (lf 3359067) (lf 786518)) (node (lf 31339772796967) (lf 127558852821158) (lf 83572547584016) (lf 31339772796967)))) (node (node (node (lf 1335443) (lf 136902151184567) (lf 59930564976683) (lf 16912613392)) (node (lf 417811) (lf 56630687899719) (lf 136905641320661) (lf 15436374118)) (node (lf 10805780625) (lf 132505178546321) (lf 3309867) (lf 12885688384)) (node (lf 97318524510351) (lf 53332555817045) (lf 3506535) (lf 15435874400))) (node (node (lf 11208351879) (lf 12550815914) (lf 132507057873101) (lf 126454038577176)) (node (lf 47832446984211) (lf 15638012103) (lf 136905574121688) (lf 11677581358)) (node (lf 1417379) (lf 7852499029) (lf 3350935) (lf 1597536)) (node (lf 106114751783057) (lf 1859683) (lf 3457393) (lf 2064485))) (node (node (lf 111062084075659) (lf 96718788228421268019740704) (lf 62129454063665) (lf 1278042)) (node (lf 84122774184073) (lf 6241755211) (lf 8657969217) (lf 12214452278)) (node (lf 1035923583015338118) (lf 12617969311018801217558) (lf 3359055) (lf 704590)) (node (lf 63225878437907) (lf 1941733) (lf 3449251) (lf 16913465464))) (node (node (lf 44532435656719) (lf 598083) (lf 1666395641519816786) (lf 12885426211)) (node (lf 14765236372) (lf 1504246261309030414) (lf 3244301) (lf 12482953274)) (node (lf 8633859947400709554314) (lf 66526963769417) (lf 3490139) (lf 15704342614)) (node (lf 11437260579666835849238) (lf 66528037642343) (lf 100065222246416) (lf 11437260579666835849238)))) (node (node (node (lf 2617319431) (lf 136352328261814) (lf 1630361895557480490) (lf 95667712540696)) (node (lf 14161191059) (lf 98531217821732469624815622) (lf 1117027414004498644) (lf 16107462768)) (node (lf 106113677893785) (lf 50033618231379) (lf 3457327) (lf 128655746220096)) (node (lf 96768768688294) (lf 139103053652125) (lf 3342697) (lf 16643981408))) (node (node (lf 13356032135) (lf 4362592315) (lf 130307900154029) (lf 136349643374616)) (node (lf 10268893319) (lf 15638143177) (lf 139104664527069) (lf 11677769774)) (node (lf 30239724199943) (lf 14295916693) (lf 3506497) (lf 15435874371)) (node (lf 132504104607917) (lf 106994141370980030466244642) (lf 3359091) (lf 133056342933606))) (node (node (lf 25839664226311) (lf 12953452704) (lf 13577380161131920359472) (lf 15436316774)) (node (lf 101715631349897) (lf 7315628109) (lf 3252619) (lf 12214640694)) (node (lf 1342104577880973346) (lf 1777753) (lf 3490127) (lf 1876046)) (node (lf 133602945163411) (lf 57731273252903) (lf 3416479) (lf 133602945163411))) (node (node (lf 114908697059465) (lf 1646787) (lf 134706483716275) (lf 1597603)) (node (lf 1319055) (lf 62127843434573) (lf 3277083) (lf 15369453626)) (node (lf 15906250925) (lf 136903762026649) (lf 3440993) (lf 2064470)) (node (lf 101717107859607) (lf 13282160193960349040712) (lf 13087408144) (lf 101717107859607))))) (node (node (node (node (lf 1138823) (lf 100617260679318) (lf 136904835915977) (lf 9664503824)) (node (lf 936845489248256136) (lf 1876169) (lf 1099011914909499570) (lf 737315)) (node (lf 53328528744465) (lf 62127843434513) (lf 3227941) (lf 136351925076026)) (node (lf 26941189316623) (lf 136354006106264) (lf 3162467) (lf 15704342618))) (node (node (lf 2617434119) (lf 483379) (lf 129758144315562) (lf 13087473688)) (node (lf 117108525703317) (lf 7047028807) (lf 66527500640313) (lf 2064419)) (node (lf 417827) (lf 63227757748243) (lf 3408183) (lf 639043)) (node (lf 35737416622097) (lf 53332555735073) (lf 3539307) (lf 15705350250))) (node (node (lf 110511187435657) (lf 4228309039) (lf 8855504637150434525356) (lf 12215091254)) (node (lf 819738705199775878) (lf 58829174317131) (lf 139104597410012) (lf 133052584837166)) (node (lf 10847144907794593103878) (lf 14832803989) (lf 3227973) (lf 16107724912)) (node (lf 1080961229026328720) (lf 1876069) (lf 3178869) (lf 136355146301546))) (node (node (lf 9731956871) (lf 614467) (lf 132506990739632) (lf 2064540)) (node (lf 7969822190145161576584) (lf 15906513101) (lf 3449251) (lf 133053121708086)) (node (lf 129205167038635) (lf 66526963769431) (lf 3473751) (lf 16643981390)) (node (lf 1089973376418857106) (lf 1612345298024710182) (lf 3473791) (lf 1089973376418857106)))) (node (node (node (lf 1204363) (lf 66524279136281) (lf 1117024664621449416) (lf 131951059927056)) (node (lf 1204243) (lf 1026937276964864194) (lf 1675403390463279188) (lf 1335397)) (node (lf 10805813401) (lf 53331750363153) (lf 3162407) (lf 12885540928)) (node (lf 11142112670088899641358) (lf 6107586635) (lf 3408231) (lf 2064474))) (node (node (lf 9597689991) (lf 12550815914) (lf 1639370194860933196) (lf 10201333784)) (node (lf 47830433718291) (lf 99135754527527676485877768) (lf 13872528070709319761976) (lf 105564793733166)) (node (lf 1466531) (lf 7852433491) (lf 3522871) (lf 737347)) (node (lf 106114751783085) (lf 12987084341976316444704) (lf 3285391) (lf 16242221170))) (node (node (lf 11476787339) (lf 4362543137) (lf 70926084186217) (lf 1597596)) (node (lf 48932092911641) (lf 112163810721930) (lf 8658034785) (lf 105565330604086)) (node (lf 127005338427527) (lf 48934106488855) (lf 3162439) (lf 16644595832)) (node (lf 32439284424723) (lf 958565) (lf 3252619) (lf 16913399920))) (node (node (lf 11745222791) (lf 1663171) (lf 1990771) (lf 12215148598)) (node (lf 10738704532) (lf 44535523106831) (lf 3383707) (lf 12482797626)) (node (lf 129204361715851) (lf 66526426882073) (lf 3391835) (lf 827478)) (node (lf 31339772698647) (lf 127558852591782) (lf 10470162448) (lf 31339772698647)))) (node (node (node (lf 1597587) (lf 136901614297241) (lf 1630362445917470794) (lf 10470227992)) (node (lf 679955) (lf 56630687948871) (lf 139104664576213) (lf 15704342563)) (node (lf 12953329817) (lf 131955422757064) (lf 3359023) (lf 12885729344)) (node (lf 97318524477583) (lf 53332555817037) (lf 3539303) (lf 15704342624))) (node (node (lf 13355835527) (lf 12550815914) (lf 132507057873069) (lf 128653061865496)) (node (lf 47832446984199) (lf 14564335817) (lf 136905574121656) (lf 11677646894)) (node (lf 1876141) (lf 14564368595) (lf 3375425) (lf 827459)) (node (lf 132504104607919) (lf 63229100089443) (lf 3482023) (lf 2064613))) (node (node (lf 2195472) (lf 106115288670369) (lf 13577380161132188991568) (lf 1278048)) (node (lf 101715094462613) (lf 7315497035) (lf 8657838145) (lf 12214517814)) (node (lf 1035927981061849222) (lf 1540279456911474710) (lf 3408207) (lf 737358)) (node (lf 11289920815357025861650) (lf 2007269) (lf 3506553) (lf 11289920815357025861650))) (node (node (lf 44533509398543) (lf 630851) (lf 1666395641519816754) (lf 12886237248)) (node (lf 120957017759892) (lf 1504245711217672206) (lf 3293453) (lf 12482986042)) (node (lf 8633913990596238000266) (lf 53332287234073) (lf 3244381) (lf 16107044950)) (node (lf 11437260579116744491030) (lf 62129454243913) (lf 102264245534736) (lf 11437260579116744491030)))) (node (node (node (lf 4764803079) (lf 136351858475160) (lf 130307900334283) (lf 100065759117336)) (node (lf 12013723795) (lf 126457260597442) (lf 1135041812513980628) (lf 16241279011)) (node (lf 106113677893777) (lf 63227757764691) (lf 3506479) (lf 131954281152576)) (node (lf 96768768688270) (lf 138553297895628) (lf 3391851) (lf 2064480))) (node (node (lf 7305658333200028598407) (lf 4362592311) (lf 139104396091597) (lf 16912678936)) (node (lf 12282175639) (lf 14564270217) (lf 139104597410012) (lf 15369355310)) (node (lf 56628540203047) (lf 14832836821) (lf 3522881) (lf 15436636262)) (node (lf 132503030833297) (lf 133606435250403) (lf 3391859) (lf 136354877866086))) (node (node (lf 43433863553039) (lf 106115221553312) (lf 132507057856721) (lf 15704752234)) (node (lf 6789122479188201341064) (lf 14027432139) (lf 3260675) (lf 15369420854)) (node (lf 102816082665643) (lf 53332287348821) (lf 3539279) (lf 15435874382)) (node (lf 133603213598867) (lf 1612345848116297798) (lf 3359103) (lf 133603213598867))) (node (node (lf 97317584773257) (lf 1679555) (lf 134706483585203) (lf 639011)) (node (lf 1237135) (lf 53331750412361) (lf 3326235) (lf 126456320278586)) (node (lf 129754184655018) (lf 136903761928345) (lf 3473761) (lf 786522)) (node (lf 100617327796375) (lf 13282196222757368004680) (lf 9664315408) (lf 100617327796375))))) (node (node (node (node (lf 1204359) (lf 1515577) (lf 136905372803273) (lf 15369109520)) (node (lf 936845490254913678) (lf 1745101) (lf 133605831098546) (lf 1335386)) (node (lf 53330676293657) (lf 62128917192781) (lf 3260709) (lf 16912957498)) (node (lf 25841409253391) (lf 51133398278219) (lf 3309923) (lf 16107044954))) (node (node (lf 4764917767) (lf 483371) (lf 129207784521898) (lf 10201186328)) (node (lf 116558434312338) (lf 7047094345) (lf 13872528070710125199448) (lf 2064547)) (node (lf 811043) (lf 116562394103954) (lf 3424567) (lf 1597518)) (node (lf 62126769446959) (lf 53332287299617) (lf 3244397) (lf 16107044965))) (node (node (lf 900803498022609030) (lf 1581121) (lf 9298226494919463764140) (lf 12483526714)) (node (lf 1253401) (lf 58829979639883) (lf 1056831) (lf 136351119769646)) (node (lf 10847144912192639614982) (lf 16443416725) (lf 3260741) (lf 16241279043)) (node (lf 1080969475564880016) (lf 827491) (lf 3277173) (lf 16913350762))) (node (node (lf 96216999387271) (lf 680003) (lf 132506990543024) (lf 11677319203)) (node (lf 7969822190145161560200) (lf 15906611405) (lf 3482023) (lf 136351656640566)) (node (lf 129204227498123) (lf 53332287348761) (lf 3490135) (lf 2064462)) (node (lf 8929061901273685835922) (lf 128108608643239) (lf 3506559) (lf 8929061901273685835922)))) (node (node (node (lf 1335435) (lf 66524816023577) (lf 1925227) (lf 133050571571216)) (node (lf 188435) (lf 1630279) (lf 1675405039932047444) (lf 1876131)) (node (lf 10805813393) (lf 62128917192721) (lf 3211559) (lf 12885606464)) (node (lf 11142112669538808283150) (lf 1558296054712647754) (lf 3424615) (lf 827488))) (node (node (lf 11208302727) (lf 1532082) (lf 1639371844329701452) (lf 10201374744)) (node (lf 47830433718279) (lf 14027399367) (lf 136905641238745) (lf 11677491246)) (node (lf 1859747) (lf 6241853525) (lf 3244349) (lf 1597530)) (node (lf 97318524526737) (lf 12987084341976316379168) (lf 3375473) (lf 16643981413))) (node (node (lf 13624270987) (lf 4362477601) (lf 62129722695761) (lf 1278030)) (node (lf 48932092846089) (lf 1679437) (lf 8658034753) (lf 12214362166)) (node (lf 127005875298439) (lf 47834326425623) (lf 3211591) (lf 2064451)) (node (lf 63225878470707) (lf 1876195) (lf 3375481) (lf 136355683172466))) (node (node (lf 783705509597364358) (lf 1728707) (lf 64329148555347) (lf 12482723875)) (node (lf 120957017759892) (lf 1504246261309063238) (lf 3424519) (lf 13087752250)) (node (lf 129205167022219) (lf 66526963769429) (lf 3440987) (lf 1876054)) (node (lf 11437260579666835947558) (lf 127008761233574) (lf 10939924496) (lf 11437260579666835947558)))) (node (node (node (lf 873787397950750854) (lf 136902151184537) (lf 1630362445917470762) (lf 10200834072)) (node (lf 10134659219) (lf 47834057990151) (lf 139104933028053) (lf 15704809578)) (node (lf 12953329809) (lf 114912656949392) (lf 3408175) (lf 15369502784)) (node (lf 96218744414351) (lf 1567303803656110156) (lf 3211625) (lf 16107044960))) (node (node (lf 11208417415) (lf 2588730) (lf 139104127639757) (lf 131951596797976)) (node (lf 10268893331) (lf 15638077641) (lf 136905573990584) (lf 11677679662)) (node (lf 15302230178) (lf 14832804051) (lf 3440961) (lf 1597541)) (node (lf 132503030849681) (lf 106993846205060452603936802) (lf 3506545) (lf 128658296356966))) (node (node (lf 2195532) (lf 12953518256) (lf 13577380161132188991536) (lf 1278053)) (node (lf 101715094462601) (lf 6241787981) (lf 3162371) (lf 12214550582)) (node (lf 1400875) (lf 1540279456911376406) (lf 3440975) (lf 786510)) (node (lf 102816619585683) (lf 1892455) (lf 3187075) (lf 102816619585683))) (node (node (lf 82209907429036952849072136) (lf 696387) (lf 1666395641519685682) (lf 548899)) (node (lf 10805764239) (lf 1712209) (lf 3490065) (lf 12483035194)) (node (lf 11879686315) (lf 66526963769369) (lf 3318163) (lf 16241279062)) (node (lf 101717107957927) (lf 66527500755017) (lf 105562780467216) (lf 101717107957927)))) (node (node (node (lf 1543626759) (lf 136352328261784) (lf 130307900334251) (lf 102264782405656)) (node (lf 14161207443) (lf 109964519030918) (lf 1135043461982748884) (lf 16241680498)) (node (lf 106113677861009) (lf 63228026200147) (lf 3522863) (lf 133053792796736)) (node (lf 96768768655502) (lf 121510263619740) (lf 3441003) (lf 15435874405))) (node (node (lf 1122313) (lf 4362592303) (lf 139104396091565) (lf 1277987)) (node (lf 100615582834823) (lf 15638012041) (lf 16980541676) (lf 126455514972206)) (node (lf 56628003266567) (lf 16443449557) (lf 3547567) (lf 15704342595)) (node (lf 132504104607889) (lf 8634112179769926238370) (lf 3424627) (lf 16913317990))) (node (node (lf 43433863536647) (lf 106115221553312) (lf 132507057856689) (lf 16107405424)) (node (lf 7969714099905612644488) (lf 14832738507) (lf 3293443) (lf 126456051843126)) (node (lf 96218878664843) (lf 66526426882133) (lf 3359063) (lf 15704342606)) (node (lf 837769598262853778) (lf 1612345848116297766) (lf 3383707) (lf 837769598262853778))) (node (node (lf 114909770817673) (lf 1745091) (lf 134156727894226) (lf 1335374)) (node (lf 10738647182) (lf 62127843434569) (lf 3293473) (lf 128655343566906)) (node (lf 1433647) (lf 136354006204616) (lf 3490145) (lf 827482)) (node (lf 101167352135846) (lf 13282196226605860028488) (lf 9664380944) (lf 101167352135846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5630181a90d71 0x1f5e0d481ab0d59 0x1f5c2f881a70bed 0x1f6618082ee8faf) (w 0x1f6e3e5879b0eca 0x162a3eec2b50519 0x174c28c47df8bbe 0x1e6a3f1c58f0fc3)) (q (w 0x14d23f2c79307e6 0x13ac29e47e78bbe 0x17423f4c2530a7b 0x174c2d847eb8ba6) (w 0x1fb622d85b18ba2 0x14523f7c3bd07d1 0x8f435445158bbe 0x174c2bd47f1847e))) (q (q (w 0xec42e8c5d10fe7 0x129a3fbc4ab0feb 0x177426447f987e6 0x177c2bc44ed89da) (w 0x1ff62ef85dc8ff7 0xec43ffc4c90af2 0x15242bb85089003 0xe4c401c2790262)) (q (w 0x201e2738590900b 0x1ff42e7480987ca 0x202e3fc84c90ffb 0x1082406c16b0459) (w 0x16ba407c26d04e2 0x204e2ee88118bbe 0x4c240ac4c908b6 0xfe440145098a12)))) (q (q (q (w 0x206605180f4902f 0x141440dc5cd0b4d 0x151240ec131085a 0x10b613c842d1036) (w 0x8da27bc58109ed 0x4c428284db0a5e 0x136e09e8188846f 0x62c297c1570461)) (q (w 0x1fb63f687f89037 0x207e05f81490405 0x8b2410c47b0459 0x69c129482383b2) (w 0x209e0ee822e904b 0x17a2414c5e70991 0x812415c4c909d6 0xec2416c3e50272))) (q (q (w 0x1ab2417c30f020a 0x8f436548318486 0x5640c548338476 0x8fc11d86aa906b) (w 0x20e60868650906f 0xec41b283770c52 0x129422d483b8202 0x15e42d782530762)) (q (w 0x77400b483d8a6a 0x175c290483f825a 0x210610581ee8a43 0x162a421c02f0095) (w 0x13c21248459022 0x5840d88435033a 0x21260bc84be908f 0xfaa425c43108c5))))) (q (q (q (q (w 0x1c64200884d8296 0x1c8438e86ad0d9a 0x21462488482909f 0x214e3958683002d) (w 0x14ec42ac5810afd 0x156242cc3af10af 0x16042ad485b8b6a 0x149a42ec51d0ab7)) (q (w 0x177c2b544e589ca 0x1cbc34380168ad7 0x1a9c3a880168d0f 0x1c2c33a801690bf) (w 0x1a2c39980168ceb 0x1bbc33880168d17 0x218e2f184c890c3 0x96a415c82b0a59))) (q (q (w 0x219e261886582f6 0x146a434c14b0335 0xf5425f486b89ce 0x5a437c3d310db) (w 0x177c291468f8d1e 0x21c6274852a8a47 0x21ce1e983d50979 0x157a43ac5d30ac5)) (q (w 0x19b400b48778bbe 0x16d42f2466d8da2 0x63428dc4c90a36 0x13ae275851e90f3) (w 0x96a28fc8750aad 0x82c3bc487b835a 0x81243ec70f0daa 0xd94373487f8296)))) (q (q (q (w 0x15e2440c6d90daa 0x1f9c2af488390ee 0x1c4c105879a8fcf 0x15fc1d748858db2) (w 0x6b435544e989d2 0x1bec3658137048a 0x1a0c09b46718ce2 0x9e2443c76f0d07)) (q (w 0x4b411648898a82 0x21bc09b488b8256 0x1a9c09b488b9116 0x223644586a78f6a) (w 0x138e09884e30a15 0xd5a285c15d0461 0x124425b488f8abe 0x12dc1ea81369123))) (q (q (w 0x12a43d748938252 0x91435648958792 0x22660da8256912f 0x108a44dc4910901) (w 0x177c2a9489d877a 0xbcc450c579113f 0x15b62ed856c9147 0x22963df84010f99)) (q (w 0x1dc2453c4910965 0x1e6a454c7750802 0x119a455c4cb09a2 0x133439048ad887a) (w 0x133c3cd48af8e26 0x1b9a457c8af09aa 0x1592458c6d9099a 0xd5c1f188b3900e)))))) (q (q (q (q (q (w 0x149e3f08526916b 0x155a3f0c1bb04b5 0x52c1f648b78ba6 0x22ee0a581a09173) (w 0x22f63dd83210f05 0x22fe135827107dd 0x8c2460c3f307c5 0x1ac400b48c382d2)) (q (w 0x19fc00b48c58cd2 0xed43ca467f8e4e 0x1e4c26687bc918f 0xf3c1ea847e9193) (w 0x54e09481529197 0x119c23282b70815 0x179e2c085e6919b 0x22ac3cb84cd0f95))) (q (q (w 0xf441ea84b4919f 0x234e0eb820091a3 0xaec23448d58172 0x139c2d948d7856a) (w 0x1ad41b286c691b3 0x16c62d884ac91b7 0x16fa46ec1a504a5 0x177c2dd48df8ba6)) (q (w 0x238621484648b77 0x238e0ab81cb0459 0x111a472c5cf0959 0x149c0f7444787a6) (w 0x72c11748e7831e 0x23ae2eb84d691d3 0x23b609880030a02 0x12aa477c48b0955)))) (q (q (q (w 0x176c2de48f186ee 0x16f42ed858c91e7 0x23de23c83e511eb 0x37407082bd0091) (w 0x136426b8002857b 0x13660bb817489af 0x18ea47cc5db0a2d 0x1b1a47dc2090416)) (q (w 0x1ab247ec70502b2 0x23c247fc6a90416 0x4f41f248f1841a 0x4bc1e783c09203) (w 0x240e27385288783 0x72c0e782350ded 0x119c15b8316920b 0x13c213490788ca))) (q (q (w 0x10c42114909809a 0x243624484be9217 0x14e2408c8110aa5 0x122425e44e789ce) (w 0x24461a1839e921f 0x1302273c4e70b65 0x16c422d45b38912 0x244e21884bc8b63)) (q (w 0x195248ac0590315 0x23e42de4917821a 0x23e61c885b28b7b 0x164248cc5b50b41) (w 0x56420c49039206 0x247621484bc9237 0x167248fc429097d 0x176e292859d8bb6))))) (q (q (q (q (w 0x130a490c1110ca1 0x174c2cf49238852 0x100c231459f8b7e 0x249621484628b7f) (w 0x12aa493c3430985 0x125c26049298912 0x1b0c0d2860c9257 0x24be0bf81a7125b)) (q (w 0x7ca496c7d71259 0x55c11a49318272 0x24d610687209267 0xa3249bc5d30b1d) (w 0x102c2314939867a 0x24ee11886ea8817 0x12ca49ec4250e35 0xdb4255493f893a))) (q (q (w 0x250e11881de9283 0x7ca291c5230b5d 0x12e2481c3e31206 0x1024259494587e2) (w 0x252624484a8928f 0x10624a5c16d0341 0x54c102494d9232 0x189430c8016929f)) (q (w 0xc47585408c33 0x734476454184f2 0x23ae10e8258839b 0x254625983d5127d) (w 0x9624a9c3f10969 0xcfc25e49558426 0xefe1e783be92af 0xa7a4acc4d50e45)))) (q (q (q (w 0xc3c1d8495b8562 0x16de2c085b692bb 0x11fa4afc1d9045d 0x5bc11849618686) (w 0x259626086c892c7 0x12aa4b3c1d9090d 0xeb23fec4c90ffa 0x15b42f049698ffe)) (q (w 0x15024b5c4c9071e 0xabc1f6496d8586 0xc8436a496f856e 0x100423449718dae) (w 0xd5c44183b092e7 0x25de08d825892eb 0x1506191831b0a81 0x68c4bcc3f108d1))) (q (q (w 0x25ee1078253095a 0xe3c2d085b50ae1 0x4da2d0c2c70836 0x25f60a6801702be) (w 0xfcc1bb87f50959 0x11cc2c085c08feb 0x16dc2bf497f8ae6 0x260621c849e8b6f)) (q (w 0x250c0fb81370972 0xc9c1f5847f090e 0xa7c4ad82830566 0x10324c1c3bd0846) (w 0x124c09b8985886a 0x4dc25b8984930f 0x11fc240833503ee 0xc9a4c2c28d130e))))))) (q (q (q (q (q (q (w 0x260409b49898d62 0xa0c202898908fe 0xfa41f78151130a 0xef435886bd0cd2) (w 0x261624a86c89303 0x108c16489831301 0x1ac435e8669084e 0x77a164c00d077a)) (q (w 0xef4164848702de 0x4da4c0c00d0cd2 0xc043618983886a 0x262e35e86691313) (w 0x121c4c6c41f00a5 0x177c27c80d0931f 0xd5c07f855f0202 0x11c10680b100c2))) (q (q (w 0x1aa4006861b018a 0x3fa023c6b5007e 0x13e603080d18226 0xec4450c8a105dd) (w 0x128446d898b1323 0x264e35f86b5052a 0x1fc40f888710acd 0x1ab447f81cb06ae)) (q (w 0x13e412c898f0156 0x21c635a86a900c2 0x11c4c981010092 0x1ae435a88db052a) (w 0x128435989810d7e 0x21964328136808f 0x11c02580db0436 0x11e25086bd0cd2)))) (q (q (q (w 0x122402c898d08fd 0x173c2ab88f105ea 0x157c2b185df0ba6 0xa541b680b106ae) (w 0x1afc30d86b50d72 0xc52478c6a91302 0x1186040808308c2 0x40408488650d59)) (q (w 0x17c4181899110cb 0x1ae435e866909f2 0xc0c23085f091ff 0x158c2e9855705de) (w 0x2ac07c80fd06ae 0x1ae414a88db11fe 0xa1c02388f10d6a 0x128435989810d7e))) (q (q (w 0x1b0c21886c8808f 0x12b447fc3f311e3 0xd5c2af85df0b9e 0x1ad414a836d0162) (w 0x260435f861b041a 0x35c438498d8d52 0x2634024811309f2 0x1afc35986b5052a)) (q (w 0x128435c88db1302 0x21c6030846081af 0x1c4179498f8226 0x15e42ab82ad0762) (w 0x163c2ef85d30aa2 0x161c1dd83dd0b16 0x25b426f83f70aee 0xa5405980b50006))))) (q (q (q (q (w 0x21944ba40718606 0x263c2f8830300e2 0xa5435c88db01ae 0x1284023898d0d6a) (w 0x1aec33486670d5e 0xa1c207846d0d7a 0x1acc35f86a90652 0x251a023c6b71302)) (q (w 0x19a44a140719306 0x124c23f8483083e 0xab626588f081af 0x15462b187f30759) (w 0x35c36382ad008d 0x13444784047801a 0xab6180845481af 0x1fce2c988ff07b9))) (q (q (w 0x4da432c16f1045 0x1af433482c902ce 0xb2617e83b082cf 0x1b0a478c3770759) (w 0x15e421883b10602 0x13242ee85df0d92 0xbf4057854091ff 0xec41ab8351072a)) (q (w 0x16d42bc8565075a 0xf742c585910bbe 0x1ab410984b507e2 0x199c35788ff106e) (w 0x17c22c8c2950d76 0x1644080810510e2 0x1ae430d804b0d6e 0xecc038835b06f6)))) (q (q (q (w 0x1af4334849308fe 0x219435a86bf050e 0x164602381670d66 0x21c6030811701fd) (w 0xeec4b683f707b9 0xc26f85770b0e 0x250e14a80af015a 0x186c02c811501fd)) (q (w 0x164c2a9894305e6 0x15fc2bc85810bbe 0x17c418183b11322 0x199c35780ab10e2) (w 0x25d24a1c2950d76 0x20dc35689431316 0x1acc14a840f11fe 0xca446d86b70d6a))) (q (q (w 0x250e23686b90d8e 0x18417983030be1 0xd5c05580ff00b2 0x174c2da85630ab2) (w 0x80a4a3c5e30bca 0x41430d821102a6 0x11824c0c8710be2 0x186c08285f10096)) (q (w 0x1ab44c080bd01fa 0xa544a384c9106e 0x40435f86b50d66 0xf72230c28711b6) (w 0x1ae24a3c5870776 0x21942c8894308c2 0x11e02381670d7e 0x11c06bc0d70d71)))))) (q (q (q (q (q (w 0x10744c2847e808f 0x159a023c04702cf 0xd5c20ec4c90bce 0x2c43598461852a) (w 0xd6c1bd82410c36 0x20fc03886bf0d56 0x11fc24186b5077a 0x1ac402386bd0926)) (q (w 0x107c11a45918cd2 0x25b22f3c83f090e 0x16417982f505fa 0xd5c05580b501fe) (w 0x174c2da85630ab2 0x90426485e30bca 0x236c47f81010d6e 0xca435d86670d5e))) (q (q (w 0x1ae435982410d6a 0x179c35586b3052a 0x19a43588017011a 0x13222acc6b50d7e) (w 0x11c2ac45638bc2 0x5e40b845598b22 0x16462438427107e 0x1aa40ed89850905)) (q (w 0x16441de80d70ab2 0x19a43588047002e 0x177c447404782ce 0x1c419e896482cf) (w 0x1c635e86690926 0x25922acc21104b1 0x152c13c45918722 0x3fa2dac2f90a97)))) (q (q (q (w 0x26241d445e180ca 0x19a43f985810afe 0x26142c882950d7a 0x1ad44c2847f0766) (w 0x1ae436388db0d66 0xfaa038c6bf00e2 0x261c1f485918076 0x1c22f1c3bd08fe)) (q (w 0x19a402385e301ae 0x1fec1d440478d7a 0x16042b340718bba 0x159e0b7883e81af) (w 0x17a4296c53f0a59 0x25a229fc4c903e2 0xc0422c45dd820e 0x80401b81528bc7))) (q (q (w 0x10dc36445e783fe 0x1ac4023828d0cd3 0x204c26440478d7a 0xce419b89648fe7) (w 0x1ac435e8669051a 0x15dc2e44047808e 0x19a613c848d0a92 0x9e2409c3f307b9)) (q (w 0x15e41d445458a8a 0xfac01d829e90cb 0x1004259488f87d2 0x250e25f86c891ff) (w 0x12f24b2c491097d 0xe6c32149818922 0xfd42bb89469307 0x7c001854109be))))) (q (q (q (q (w 0xbcc1a883570646 0x177c2c985530abe 0xea42bf85790b02 0xea22a9c301052a) (w 0x9e22afc3571106 0xecc23f45498a92 0x177e24f847e8aff 0x130a410c821097d)) (q (w 0x1ac414686c91306 0x119a4a3c0470d7a 0xffc1ee49838622 0x1c603884c8930f) (w 0x15ca451c8a30761 0x11c4a145738b02 0x1afc40586c28b03 0x16044c289469313))) (q (q (w 0x108402882cc8b03 0x22dc2c749478846 0x162e3fd858a8b1f 0x1fee1d982c10841) (w 0xea245bc3f108c9 0xa5417749858722 0x263614a87d89317 0x223c46d83f1094d)) (q (w 0x118a4c7c6c70d62 0x82412949938802 0x265e0d1825a932b 0x2666100803703fd) (w 0x2a21e0c2710781 0x4bc1df499b8132 0x79609681e4877f 0xc9a0a8c12902a1)))) (q (q (q (w 0xf5424d432784de 0x12761ea849c8937 0xa721e1c12f0785 0x9ac14f429d84d6) (w 0x78e09681e2853f 0x5d20b8c12b02e1 0x4ac0b941758256 0xb3613682cc82e7)) (q (w 0x79a0aac12902a9 0xf5424c41e7825a 0x78609681e08933 0x127a0efc12d03bd) (w 0xf4c222449f87aa 0xb2e13682ca888b 0x10324cec3d10811 0xf4c224440d87a2))) (q (q (w 0x24b6123892c8893 0x256a26cc12b09b1 0x132c3fc495b84d6 0xfee1e483fa8ff3) (w 0xa6a246c3cd0919 0xf241fe429b84c6 0xffe1e483fe87fb 0x752247c3cd091d)) (q (w 0x4840a141d5824a 0x10be1e5842e8287 0x51a0adc12302b5 0x4840a241478242) (w 0xa661318298828b 0xeda1dcc1270771 0x49c1dd43b7824e 0x252e035894a8777)))))))) (q (q (q (q (q (q (q (w 0x2102417c4d1105d 0x8443384841847a 0x2576268895c8ce3 0x23b24bec12b12f9) (w 0x9944b6499f8246 0x1506133854092db 0x20f23fac4cd0fe9 0x2409b483d899e)) (q (w 0x137e26f80028013 0xa270c4e10005 0x13bc015400389ba 0x137628081308057) (w 0x4c2277c5030261 0x141c09845018a0a 0x140e2a182788263 0x132213cc54704f1))) (q (q (w 0x179426445058bd2 0xae2e9802a8993 0x1532283c5d70b09 0x175c28645438bae) (w 0x13be2ec84ee8a1b 0x1402281c5d90a05 0x17342a245018b9a 0x151e2d685a88a8b)) (q (w 0x4c2001c5ad0005 0x16b413c41318b5a 0x13c62bb84f084f3 0x13fa27ac57709e9) (w 0x15dc26f44ff8aee 0x15262bb854889bf 0x144227ec53309f9 0x14cc27045118a66)))) (q (q (q (w 0x4a6094801689c3 0x5a097c12f002d 0x4b400b412b8256 0x4ce0998016825b) (w 0x5a299c679002d 0x1a4c00b454d8d1a 0x161634f80168aef 0x5a2d4c69b002d)) (q (w 0x1a8c00b45ad8c82 0x174e34b80168b9b 0x4da00bc5ef002d 0x4c09b400f801e) (w 0x4de33d81368027 0xeda1dcc2690771 0x9a41dd43b784d2 0xee61e383b88777))) (q (q (w 0xeea1dbc3c7076d 0x1ce434743bb878e 0x176613883be8baf 0x4ba1e1c3cf0785) (w 0x984299412f84e2 0x153639b854c8a67 0x15da09bc739026d 0x1d242c245778e7a)) (q (w 0x16a63a285a88b0b 0x17322d6c64d0b59 0x1d042e945cd8e9a 0x5e2fd80168ba7) (w 0xf722f2c4cd1075 0xd7c2a445e99166 0xb1c4c545ef86d2 0x15562b685548c83))))) (q (q (q (q (w 0x90435682130d51 0x19e605084808c9b 0x19ee00780090259 0x19e623f8679064d) (w 0x130a346c2e708cd 0xfdc401468f887a 0x1a5e25882568d27 0x116234dc4ed0a69)) (q (w 0x1254260469f8fe6 0x1cde28f82f48d47 0x121a39cc33712c1 0x56a3f9c4810672) (w 0x222428984d701d2 0xa5c14882db0a92 0xbbc20a841b071e 0x20a442d89190ae6))) (q (q (w 0x199c35786bb0992 0x124c47f483b858e 0x30c060812e92c3 0x268618c857e9317) (w 0x94a4d1c4e10b11 0x2446249a58d36 0x15024d3c00f0026 0x124426049a98522)) (q (w 0x76c06082009357 0x11cc46f8556935b 0x269e35e89a6935f 0x193635588370c99) (w 0x26c606180c11189 0x54a4d9c0b106a9 0xa444b649b58066 0x16624dcc297136f)))) (q (q (q (w 0x16cc25549bb8a92 0xfea4dec8770b9e 0x270627789bf8b2e 0x12da4e1c43508c9) (w 0x139c22d49c58912 0x25fc1c744e784a6 0x271e1c884c092ff 0x1ac435e828d092a)) (q (w 0x1b0c18086c500e2 0x1f6414b85409393 0x199c35d82c71076 0x20ee414855b0602) (w 0x20ec36083bd131d 0xe4c2a485870772 0x215425383a907f2 0x1ad443188290fd6))) (q (q (w 0x1b1436386af0d76 0x272e1eb86b30602 0x26224e6c5810d81 0xb3c36186c71396) (w 0x262635986b71392 0x20a442a89c70751 0x10824e4c6c30602 0x12244e449cb85be)) (q (w 0x130a4c4c6b31312 0x274621e89cf8722 0xea44e9c2f708c5 0x20a442a843d13a2) (w 0xefc1eb83fa93a3 0xc64281847f0b2e 0xea41c782a705f2 0xa341948495138e)))))) (q (q (q (q (q (w 0x215425383f113a2 0x158c41487eb0ada 0x1ac436082c710c6 0x1acc35786bb0d7a) (w 0x160422586c50d6e 0x10524e8c6c50d8e 0xecc2d389d5885e 0xbf417c847f0a8a)) (q (w 0xe3c1d483190636 0x15b42ce885511f2 0x1aec16385631052 0x122422586c90d5e) (w 0x1ad44e889cd13af 0x1b1436486b70d66 0x2746351828c939b 0x130a4ecc43d097d))) (q (q (w 0x26224edc42105be 0x13824c4c6c9139a 0x27762a589cd811e 0xa4414b83950726) (w 0x21541a883550752 0xc04431882910ea 0x199c35786bb0d86 0x277e35a83210d66)) (q (w 0xa4414b839513b9 0x15b41a88355071e 0xb1c431856310ea 0x10c414686c10652) (w 0x1aec35e86b1087a 0xc844e786670d5e 0x25aa194c6b90d66 0xba41d449dd858e)))) (q (q (q (w 0x15b442a8351071e 0x218c2b1882910ea 0xc844ef832905d3 0xca635986b90d6a) (w 0x1c2011c0230535 0xfec253429b8602 0x218c3f583b508de 0x15142cb85a713aa)) (q (w 0xb1c4ee831f0a06 0x1b2218fc5630b3a 0xed420a43298652 0x10a421886c1058e) (w 0x165e19082e887f7 0x1adc35c83291311 0xe641cd828c8653 0xca24c4c4c30b4f))) (q (q (w 0x16aa194c6b911b6 0xb1c4c845ab89c6 0xfc448684a693ab 0x1fac1d482f708c6) (w 0x1b24414886310aa 0x255e19e895693bf 0x158c2ce857f0829 0xcf4260457f858e)) (q (w 0x274621e89d093c3 0xbc4177854f0045 0x278e1b983a10a06 0xea417e82f9063d) (w 0x279646d829a863f 0x2794402c3951009 0x1abc35d83290542 0x10c44ef43298cce))))) (q (q (q (q (w 0xfc449249df8d92 0x277c18f86c093cf 0x1aec414885511b6 0xca436186c70d5e) (w 0x277e0868642863f 0xfec36082c713c5 0xe5435786bb0862 0xfee1b286c90726)) (q (w 0x16741fd89cf0d91 0x1b1c41485630ab6 0xca619486c3063e 0x152c33386af1399) (w 0xd541a882970522 0x20a406b86b50642 0xe4c1ca86af0d76 0x118a18fc329063e))) (q (q (w 0x1192194c2b3055e 0xbba1fdc467056e 0x177a011c2f10046 0x9426b49cd877a) (w 0x161c1dd835707ca 0xea417c85491112 0x20a443a893710aa 0xba418d832310c6)) (q (w 0x27a635f89e3852a 0x11c14182a1139a 0x1aec35e840f0862 0xc7c36286670d5e) (w 0xba418c89e50d86 0xbd2023c8db0d6a 0x273614b8357003e 0xea417e82f90a82)))) (q (q (q (w 0x20a443a855b10aa 0x11c36082c710c6 0x1ad417486670d76 0xef435f404791b6) (w 0xa04150894713c6 0x1aec358840f0b02 0x278e36286670d5e 0xbe444489cd09ad)) (q (w 0x156c42a83a905fa 0xb1c431882910ea 0xc6c02389e30d82 0x1aec35a82e90646) (w 0x236c18f86670d5e 0xba63f786c0808f 0x3c24f1c3bd0841 0x123425349e58722))) (q (q (w 0xd441c387d893d7 0xee441d82e893db 0x15242c386c50d7e 0xfc414a86af0d76) (w 0xa4413c85c713d6 0x1fac2ad89ed051e 0x1aec431882910ea 0xba61c983950d5e)) (q (w 0x152415089d7131d 0x10541d983b90b0e 0x10a421886c1058e 0xe4c1ca86af0d76) (w 0x1b0c35f86c50d92 0x11c46d86b505d2 0x218c3f586c7063e 0xe4426185630b3a))))))) (q (q (q (q (q (q (w 0xd42174c0470d92 0xa5443188750712 0x236c02386b505d2 0xba60888258808f) (w 0xb4e16b82d305dd 0xc7e179801f09c1 0xe5e2a28575072d 0x10b2270c31908fd)) (q (w 0xb6e1f9845505b6 0x166a023c0470d6d 0x10c425f442d89c6 0xfbc15983ea8a8b) (w 0x278c16f89468567 0x14340a14575877a 0xad415d884a9077 0x275e14a8350931f))) (q (q (w 0x23124f7c31906a1 0x59411849f180ca 0x27d61d9847293e7 0xf024fbc29712d9) (w 0x10c442589470806 0x11e02386b8928f 0x2a24fcc1d903fd 0x25e07280e7012e)) (q (w 0x172a4fdc5b30ff9 0x13a441449fd89c6 0x27fe10b825889d3 0x95a500c9bb07f9) (w 0xec0a84a038426 0x81201dc3eb07d2 0x30c0a78a0583ca 0x28261ad84b6940f)))) (q (q (q (w 0x81c1294a0b840e 0x283e203828c941b 0x28461f482b1111d 0xa32506c53d1419) (w 0x9721bdc37d06f6 0xb8c3ee425d842e 0x101c49f47dd867a 0x10e4261493f8506)) (q (w 0x285610b84b89427 0x152a50bc4430985 0x107c1184a198656 0x218c46f84729437) (w 0x287e0eb8204943b 0xa5c180831f06b1 0x24c47f896d0d86 0xedc23984790912))) (q (q (w 0x152c190866707ae 0x1aec16185490b0e 0x284c4d34a218d5e 0xd745104a238722) (w 0x288c2cb838f06c6 0x156c06b857311be 0x11c190882910c6 0x1ae420786c50d6e)) (q (w 0x1b22510c6b50d92 0xfc44254a259446 0xbdc18083e30d86 0x152c4b6831f004a) (w 0xd8c1ae808f0586 0xa542cb838f06b2 0x199c35786bb0642 0x20a42b980d70ab6))))) (q (q (q (q (w 0x1b1435b8863126e 0x288435f8a250d6a 0x273a510c6b90d92 0x289e20a8a258852) (w 0x2802514c43f134d 0xc043ec8455054a 0x1aec2148a290d86 0x273c1eb84a10d5e)) (q (w 0x289a500c393072a 0x167450086bf076a 0x20a42b185af0ab6 0x1b0416386c509da) (w 0x1b2435c86b71442 0xc8435a4a01808e 0x288436086c513ba 0x3c2500ca010d6e))) (q (q (w 0xe4448e4a218202 0x16bc180829b08aa 0x12bc20084ed0d86 0x1b24500835b07e2) (w 0x288c2cb491d808e 0xd6c36286b70d6a 0x28422cbc6c91402 0x280435885970786)) (q (w 0x2ac07f4597923a 0x25b2511c059123b 0x165c35c4a278166 0x28ae19089d68b2f) (w 0x1afc41480d70d6a 0x1b1435b835b0b2e 0x107451545979402 0x1fbc1588580883b)))) (q (q (q (w 0x28b617b84669403 0x12fa517c2bb0b01 0x6f42354a318872 0xec251ac4411467) (w 0x247c22a4a3790ae 0x28e610a84b6923f 0x160450082a113d1 0x199c35786bb081e)) (q (w 0xd6c35c859708da 0xa544f7847e8543 0x27b22c0c6bf077e 0x20a4150855b01ae) (w 0x1afc14a835b0d72 0x1ad42cb8a2f1402 0xe4448986c28d77 0x124451782a10d76))) (q (q (w 0x1ad42cb86c9008e 0x10044e442a18d6e 0x11c248835b0d72 0x15fa35dc5970d92) (w 0xc6417b86c3124a 0x1ae44ee83a90536 0x1b24023849106b6 0x1b0427685790b2e)) (q (w 0x12444e386bb0542 0x16042cb86c9008e 0x1ac441480d70d6a 0x1b24023849106b6) (w 0xa8635b82a10b2e 0xc0427685af123d 0x124425983f10d72 0x11c36485970542)))))) (q (q (q (q (q (w 0x160621f84be8aff 0x1b041df84e113b9 0x15fc36184010d62 0x165c15084910966) (w 0x151435b80470d92 0x1b24248857f0d86 0x12444e380470b2e 0x11e02385970d92)) (q (w 0x137a150c3b30cf1 0x2cc29f43bf811e 0x15fe0bc817089c3 0x54a19cc3390519) (w 0x123c23945978802 0x247e24b828c8d77 0x3b235dc3b70d75 0x6f423349258232))) (q (q (w 0xd9c4d949c9886a 0x12e410a803a9367 0x24ae495828c93d3 0x11624f6c14111d9) (w 0x9c14c49ef8b6e 0xeb2013c35506a2 0x140c2a742998ba2 0x153e141839e8a07)) (q (w 0x9622e8c3071005 0x85c4bb4a01822a 0x24e616f8938945f 0x260251dc49308fd) (w 0x24c26b4a3d866e 0x263c4ab828c947f 0x1fa42c149578862 0x263e088825a8fd3)))) (q (q (q (w 0x27a2520c0bd0401 0x15242e44a438802 0x291e2188964948b 0x1702524c3650761) (w 0x122423b4a4b81ae 0xbdc40049c7938e 0x293e1438444949b 0xec4256845304a5)) (q (w 0x13b442a87eb0a6a 0x8c2229c82910c6 0x16dc22d4a5182f2 0x294e187895d0b6f) (w 0x3ba52ac32106a9 0xc841a84a57814a 0x296e41f822e94b3 0x131252ec0b103e5))) (q (q (w 0x12be21e8463095e 0x1aca0eac52103a9 0x10f448f4047808e 0x1ac420384c30982) (w 0x6ec4d345218d7a 0x1ab4514846714bf 0x1b2426886c309aa 0x12fc1a1828c94c3)) (q (w 0xadc22e852105c6 0x119222ec6bd0d62 0x298422e8a2914be 0x133436384d50d5a) (w 0x1ae436484d10d86 0x12f43ee84b288bb 0x1af62ad85a28a43 0x12fa023c45d008d))))) (q (q (q (q (w 0x27bc4ae445d82f6 0xfcc3f649ef861e 0x28a61b386b48fdb 0x27e01b809f0251) (w 0x1b9a530c29711d9 0x5bc11a4a63841e 0x22b618888ac94cb 0x19b2533c16b0461)) (q (w 0x2436e8013001e 0xcfc19a847e94d3 0x29b6033819e94d7 0xc9a537c1b10339) (w 0x13640d04a71866a 0x6dc0cf44d9833e 0x29d643b88e494e7 0x1cde14a87371455))) (q (q (w 0xb324fec9fd0919 0x29de213842305c2 0xe0e1c182830709 0x29a21c2ca4513d5) (w 0x6e412d4a458dba 0x1fac494848094d3 0x29e62e4848c9253 0x11ca53dc429082d)) (q (w 0x116247ac3e511ea 0x6c44664a7d9246 0x2a06260879c94ff 0x4b2541c2dd062d) (w 0x77c2434a85813a 0x2a26088864e950f 0x682545c14b0405 0x1192546c12b0252)))) (q (q (q (w 0x5441f74a8f82f2 0x2a4e083862a9523 0x1e5254ac1590311 0x28c0704a9782b2) (w 0x2a5e54b86f69533 0x108254dc3b30835 0xfb22bfc4270afe 0x4f42bb4a9d8576)) (q (w 0x2a8609f88ec953f 0x1ec2551c1cf08ed 0x23cc23b4aa591a2 0x2aa62758188954f) (w 0x196a555c1cf03dd 0x69c4ca4aad8222 0x2abe0dd8256932b 0x8c2558c05d0319))) (q (q (w 0xd41f74ab3809a 0x30442940358066 0x340624ab58186 0x248c20c40c5800a) (w 0x24560ab8914956f 0x2a1255cc17b0889 0x2aee10181ff0186 0xfaa55ec5d90901)) (q (w 0xbdc4bc4abf8802 0x2dc05d868692f3 0x2b0e1da84749583 0x19e2562c40708c5) (w 0x2b265358ac78922 0x12cc1e88a310cf5 0x11fc13780a11592 0x109a564c4910902))))))))) (q (q (q (q (q (q (q (q (w 0x19e2170c42305c2 0xa541794acb94d6 0x2b3e18085fc959b 0x1b32568c30508b5) (w 0x108a44bc7f1112e 0x27cc33d4ad3886a 0x9bc24080a103be 0x11fc56584b307a2)) (q (w 0x2b5618082f09597 0x115c18081a70e19 0x13441564ad788aa 0x56c26f8512855b) (w 0x183c0d9871e82b7 0x3c00485848a27 0x6b40044ad98f5a 0x3c004886095b7))) (q (q (w 0x15541784add8df6 0x4ac094819a8aab 0x2b7e09b800f0012 0x1702570c11504b5) (w 0x4c56e4ae390aa 0x29140d686a895cb 0x2b9e10882410486 0xf3c1ea828b0cf1)) (q (w 0x4dc117867b03c6 0x19c40d6888c95d3 0x8c2575cae115ce 0x2bbe4d38aed82ee) (w 0x2bbc1228aed1489 0x2b84573867115d6 0x58c11846718422 0x2b7e0098ade95cf)))) (q (q (q (w 0x12fc575c3430935 0x19d2578c4c315df 0x5a40048af38026 0x2bd6118871702ba) (w 0x1c5c004800f15e5 0x52405f820495e7 0x66c0fb822a95ef 0x12043f9849e95f3)) (q (w 0x2bf6036867495f7 0x119423482e5088d 0x2bf60358afc888f 0x57c57fc06d0255) (w 0x2c060d8819b033e 0x2bf40d08177033d 0x1c3418185e49607 0x3fc08985f70e26))) (q (q (w 0x1c3c1b28712960b 0xa5419088f4960f 0x2c26086864891eb 0x1c3a14cc2990955) (w 0x20c43754b0b86ca 0x8140ed83c29063 0x1b343568afd07de 0x2c3638582410486)) (q (w 0x1c3a587c2b3053d 0x24ea588c719052a 0x1b34579824102c2 0x2c4e33882151277) (w 0x68458ac16115e5 0x19c458a4b178ce2 0x2c6e14a870c9633 0x2c4c10d4b1d8e1e))))) (q (q (q (q (w 0x2c7e33880bd1627 0x2c12589c6711625 0xecc1ef859310aa 0x5ec38e842307e6) (w 0x2bcc39087190362 0x2c7c58982150296 0x2c5c09c8b19033a 0xb7c4874b058ce2)) (q (w 0x1fac58382cd0956 0x131c18282f10aae 0x29fa487c2c10e1a 0x243c38e81b110d2) (w 0x1c8458c8439084a 0x1c5c103821515e6 0x17dc03580590e46 0x24ec3388b0500d2))) (q (q (w 0x2bbc509490f8ce2 0x27cc579493b8872 0x243c35682430dd6 0x257c24d490f8ce2) (w 0x85426184bf0686 0xfba577c6710e46 0x29445774b05851e 0x2c32577c67115e6)) (q (w 0xb1c39b8719161e 0xf0c583870f0e22 0x1c6c38581db0e3e 0x16400382150e42) (w 0x2c0c00684d90e1a 0x1ab448780bd15e6 0x19c457786eb0486 0x155a581c0bd040a)))) (q (q (q (w 0x1cdc17a871f1252 0x16407f4737898e 0x2c2416387371253 0x2c74387870d0e22) (w 0x52c38c85d9160e 0x90c3568b0303ee 0x1c6c1038aef0dd6 0x85439080bd121e)) (q (w 0x2bd444b47378ce2 0x1cdc36682410dd6 0xcdc19346718ce2 0x243e26084830e6f) (w 0x1362493c9270935 0x26e2577c1a102c2 0x1fac17982f111de 0xec42bc857b113e))) (q (q (w 0x1a42fa81090606 0x1bd41b28aef00b2 0x4c37986f70de2 0x19bc38288370e06) (w 0x75c0ed86fb0df2 0x19c411d8207098e 0x814046800d042a 0x19c411788369607)) (q (w 0x29fa589cb0303ee 0x10e42114b17887e 0x191a58fc1611633 0x8ec590c0ff021a) (w 0x4244514b238ce2 0x1bdc1b282950606 0x2c9611d84c70de6 0x2c8c02c80690bea)))))) (q (q (q (q (q (w 0x8bc38286fd0de2 0x2c0c0fb8b130296 0x2c0e10a86710476 0x2bba589c06b1641) (w 0x2c4c430814900da 0x7dc0d04b1395ba 0xfac14e4b21846a 0xf41e7828507a2)) (q (w 0x5a454681490012 0x36c28581371642 0x22e42bb403d81fe 0x12b4147829507e2) (w 0x15ec44f87eb05e6 0x4241b283b10af2 0x131c429868b0606 0x1a433f85cd002e))) (q (q (w 0xf402c806d00d6 0x19c411d82071626 0x228a01ecb03042a 0x131c35a88db052a) (w 0x20dc57388c481b7 0x53c338823f134e 0x12b414783f107da 0x15ec44f87eb05e6)) (q (w 0x36c1d886bf0af2 0x1acc02c8207098e 0x85436386b506ca 0x27c206dc671047e) (w 0x42406d429d89f2 0x1ae414e85f10606 0x2c0c338823f0d66 0x277c07f40db807a)))) (q (q (q (w 0x19c411f803d01b6 0x1fc42858a44807b 0x19c411d823d0d96 0x142c007403d807a) (w 0x1b2c36e866d01b7 0x2f405d80b70fe2 0x19c411e823b007a 0xa764938498807b)) (q (w 0x1266181830f0ec1 0x131c4ae8acf0761 0x1fc641b88308ce3 0x20c626383031145) (w 0xe00184fb01d5 0x191a27dc80707c5 0x90436648db8222 0x2912419c8330dd6))) (q (q (w 0x1bea493cadd0482 0x277e0098a450482 0xbc24f8c1110c89 0x10c42324acf913e) (w 0x66c036815495bb 0xb1c1774b03833a 0x2c8e16382f09627 0x1b4034806b002d)) (q (w 0x1c8c11e86e8964f 0x2bcc11f89a69653 0x2b8e57184769657 0x84c5228245134d) (w 0x2cbe0f1822e965b 0x2cb4598caed04b5 0x1adc12286d6965b 0x1ae412286d89667))))) (q (q (q (q (w 0x2cde0888664966b 0x225a2a8c55114a9 0x2cb601e821d165a 0x2cb65968259112d) (w 0x150259cc05d0be5 0x2ec07f4b3b8586 0x111259fc06d167b 0x2dc07f444585ce)) (q (w 0x142c04e8ae89683 0x2ba659680ff045e 0x29125a1c1930461 0x142c5a2caf3047a) (w 0x2d0c12d4b47965a 0x2ba65968b4715d2 0x109a596c16b14ed 0xf444474b4382d6))) (q (q (w 0x8f43884b47850a 0x11142604b498dae 0x4144f74445897e 0x5340cf49ef86ee) (w 0xdc0cf4b4b806a 0x2d3e5428b4d8062 0xe7a5a8c20303fe 0xd0c2d38b5385c6)) (q (w 0x5e4261884916ab 0x2d660b08ad296af 0x2d6e0ed80130782 0x12d425b82bb0811) (w 0xaac00d80408813 0x6c27885088037 0xa1c18b401b80ee 0x5e40bd819a96bb)))) (q (q (q (w 0x2d8618083ae96bf 0x69c5b1c3f308ad 0x2d9e23d83c096cb 0x147e1a8851f05dd) (w 0xbcc155801d0081 0x7618180770762 0x10625f8b550985 0xa32155c40108c9)) (q (w 0x56420b4b558626 0x2dae42e818c96d3 0x2db63ce84cd0fa5 0x13124acc9590f39) (w 0x8244d24b6f8b4e 0x13225b8c10709aa 0x382404c3b51012 0xd9c36a4b73807a))) (q (q (w 0x90430e82410db2 0x18641b685cc96eb 0xd941b6862c96ef 0x18ec1b3879a96f3) (w 0xddc3144b7b96f2 0x2dec3bc8b7d8ed6 0x2e065ba895516ff 0x188438783670e25)) (q (w 0x2e0611d8b811707 0x2e1623e80a103c9 0xed419089af0c81 0x2e0e11d8b82935f) (w 0x1d4a5c3c21316fd 0x2125c4c62706ce 0xd9c31a4b8b857e 0xd9c30a4b8d8f2a))))))) (q (q (q (q (q (q (w 0xd9c3cc4b8f8caa 0x2e3c3284b918c72 0x2e4e0d68256971f 0x2dfc07c82031126) (w 0x2e045ba835b170e 0x1340cd48939706 0x7fc04e81e4809b 0x1640cc4b758406)) (q (w 0x186c51486b88333 0x1fc2449c2431126 0x1c825c0c03d1402 0x12415f84b9160e) (w 0x2f41ad82030292 0x12dc5858720960f 0x2c1c071899b068e 0x8041ad8113021a))) (q (q (w 0x13e433a4b0b817a 0x2dcc0728099160e 0x80c10081491616 0xd6c4198713017a) (w 0x8845c08a01007a 0x224e449803d0476 0x11e2026c04d033d 0x2c1e1908a551496)) (q (w 0x2400780130ba5 0x30446947a58f4a 0x95c0c8823091a7 0x2dce14a89749617) (w 0x2e061ad84b916fd 0x2b7a5a3cb4715bd 0xf0c5a34b83879e 0x7dc41f816b02aa)))) (q (q (q (w 0x142c1178231026e 0x3fc4618b0b04aa 0x4a44698b449617 0x230c2858b0b026e) (w 0xf441c084b2968f 0x2e1e14283d50516 0x87c590819115be 0x2d1c285803d168a)) (q (w 0x5a45424b0b9616 0x29f2590c22f0462 0x2d162d78a7d8722 0x2d1e18084ed0536) (w 0x29125cac1bb1489 0x2ec3364b978372 0xa1c1c04b99816e 0xf0e13883c29737))) (q (q (w 0x291204fc26f013d 0x2de45be4b9d8422 0x24e6136893896f3 0x28d25bec0bd1731) (w 0x4c33d4a358622 0x2c5e09a8b168cf7 0x249a5ccc16114dd 0xa1449f492793be)) (q (w 0x277e2688b60927f 0x177a5b0c4cb16c9 0x1c50345df9196 0x56e091815a9197) (w 0x10224cac23d1329 0x4d45b7440991a2 0x202e265880a940f 0x251a14dc4d10535))))) (q (q (q (q (w 0x134456b494784f6 0x2a860908aa095af 0x27ba349c3c90d25 0x8f45b849ef899a) (w 0x177626a85dc96cb 0x25ea4dec4cf1379 0x144166497b899e 0x19ea5b7c4210846)) (q (w 0x4d453f467b826e 0x2656269899494ff 0x297a4a3c281128d 0x132c16d4b71836a) (w 0x2d1e2688b4685b7 0xbca2a9c4d10aa5 0x2e7e14a830300ba 0x2b925d0c21d04ad))) (q (q (w 0x5245024ae58df6 0x2e960d9825a9747 0x1aa441981ad124d 0x96c12082210486) (w 0xbca354c2211066 0x10c43714ba7852e 0xef42c8829e9753 0xed41ef45918fde)) (q (w 0x20cc4f886a88fdf 0xeb2120c2410442 0x44432146a990aa 0x90c5d6c25b1757) (w 0x2ec621f8ade975f 0x2ece3b383030c25 0x2ed62f683030c9d 0x1e725dbc17902e9)))) (q (q (q (w 0xf445d78bb11766 0xbdc08b846908ce 0x1345db4baf84b6 0x5433a4bb18336) (w 0x44c4214bb78022 0x1a40428087057e 0x1c3438983030bee 0x8ec23384691762)) (q (w 0x8845d787f105ee 0x2ee614a83e2810b 0xbdc23384310e45 0x21611d8baf010a) (w 0x6740a4816d0ce9 0x66a5d7cafd033e 0x8843f8823b162a 0xf942c483ba962b))) (q (q (w 0x21dc3ef831f1456 0xea42af8579113e 0x12c4466455f898e 0x1c8c218891315ba) (w 0x1c34388855f0722 0x2144498b1d0e26 0x103c38b87090ce6 0x9040a587190272)) (q (w 0x8ec38782210fe2 0x244e16e82cc8abf 0x52c2af8b5b0401 0x1fc411d8717162a) (w 0x904060808d0442 0x1c342ad86408abf 0x1c6c1f883df0b26 0xed423287110e32)))))) (q (q (q (q (q (w 0x1c640cf81390e36 0x11942588480962b 0x26b40ed803d043e 0x2d6c58a871e96b7) (w 0x52c0ba85d902f2 0x21411d819f033a 0x90400682210fe2 0x2ec42324b158abe)) (q (w 0xf7409c83f116b7 0x157c38d83b507ca 0x1641798557126e 0x2c543868295010a) (w 0x2eee11d82210fe2 0x2eec38f81db090d 0x155c43a83510632 0x1c642ec829505e6))) (q (q (w 0x157c04282411126 0x8ec58a870d00b2 0x76c1e182b29777 0x52c5868205053e) (w 0x1fc411d8b151776 0x90406080070442 0xa7e11d870f0abe 0x40438989d50e21)) (q (w 0x8ec44984c701fe 0x216c32087108abf 0x157c05583570aca 0x1c6c0428893052a) (w 0x1c3c0a58719175e 0xa7c57e8241033e 0x1c3411d82210fe2 0x2e6c18b40858476)))) (q (q (q (w 0x2140fd8256853f 0x11a22afc241033e 0xa1414483d1062e 0x57c2af887115be) (w 0x2dba2afc085033a 0xf3c438c28907a6 0x23320bac17515be 0x67409a81791406)) (q (w 0x157c0ba819f0296 0x2141208221033a 0x90c5d580fe82eb 0x21407c825a8abf) (w 0x5d604281750abe 0x157e0f2800702a5 0x27561e883d308c9 0x2c363b382950f7d))) (q (q (w 0x5d404280fb04b5 0x5d60a588cc810b 0x2c561a883870751 0x10222a9c2d50aa5) (w 0x57c5794b9b8296 0x67c0ce81490cea 0x1c8a5d5c9ad15fa 0x90450184910476)) (q (w 0x3040ed82049777 0x67c5dfcafd177b 0xc641d984849783 0x21d449b835107ca) (w 0xa5418282f30aae 0x164034870d0bee 0x8843f8823b1126 0x6740b08abc9787))))) (q (q (q (q (w 0x2bcc0fb8bbb1786 0x21438e8bab0e1e 0x2f040a587190272 0x90450182210fe2) (w 0x57c0994abd8476 0x2eae5db81db15e6 0x155c43a8a2b0e21 0x2ede387829505e6)) (q (w 0x224c102814b0e32 0x90457e80c100b2 0x1c3403485f7060a 0x2eee11d82210fe2) (w 0x66c57988490e45 0x2f0611d82210fe2 0x9045e081f71735 0x1c7c5dd82210fe2))) (q (q (w 0x21411d871d157a 0x8ec4498bb69777 0x26be4d7871a976f 0x52c5dbcbb70e31) (w 0x1a42fb830500b2 0x1c7438f82410e1a 0x2f0611d82210fe2 0x5841e183eb176d)) (q (w 0x66c5ba84b115e6 0x1a42fb830500b2 0x2af438f82410e1a 0x8843f880850e3a) (w 0x2145e08bbb0476 0x5840094bb7957a 0x147c163871b175e 0x1c3438883010642)))) (q (q (q (w 0x1c6458e87130e1e 0x2edc0cf819d0296 0x1c5c38e87f10e3e 0x90411d88930442) (w 0x9045018abd010a 0x19c424c860c957b 0x80a5d7c4c70762 0x2c6c45a4b9b9736)) (q (w 0x4e40a5871907e6 0x3043878afd033e 0x1fc412088930156 0x8ec38e87210442) (w 0xf8a45acabd010a 0xfcc14a83b10b16 0x52c38987190602 0x67c38781010272))) (q (q (w 0x90444984c701fe 0x2af4042871d0e42 0x8843f888b50e1a 0x163c179458b8476) (w 0x1c641f9829507c6 0x90411d81390296 0x87a2c7c2210fe2 0x163c5a888b5807a)) (q (w 0x2af439082410e1e 0x2bf400a806b00b2 0x162c03485f7060a 0x1c7411087f10e1a) (w 0x10322c5c0850476 0x2bfa206c3eb0566 0x2b7c0b083c303b6 0x214102840d079e)))))))) (q (q (q (q (q (q (q (w 0x66c12088bf157a 0x4aa2c7c19f009a 0x163c0188aff8182 0x22fc0cf819b009a) (w 0x3dc12f458f8482 0xa543b540f78406 0x180c3ab830505e6 0x224c12d81010ce2)) (q (w 0x227c42a858b00b2 0xfcc25685cf0baa 0x17561038893098e 0x162c2ea8aad04b5) (w 0x15e4417879a8bab 0xc1414a82f3113e 0x1d943de87790c22 0x2af444985d50c76))) (q (q (w 0x20c22eac03d00b2 0xa5412d87970202 0x18343b087750f72 0x21444980690baa) (w 0x67c02c858f0b16 0x67c2c5824101ee 0x96c088865e81ef 0xd5a2c7c0850b16)) (q (w 0x131c14a83f314ea 0x19c612d858a8bab 0x20be18084c716e5 0x1d5a418c06b01fd) (w 0x45c53ac603060a 0x17b2556c6710b16 0x45c0888aad061e 0x21432f86710b16)))) (q (q (q (w 0x216338858b0222 0x1942556c7390cf1 0x15e43ef88c1052a 0x196c32786550762) (w 0x444042858f0cc6 0x162c55e8893098e 0x90407b814b0272 0x162a042c6710202)) (q (w 0x2161218085175a 0x108c210805102e1 0x1440bb817081ef 0x190a2c5c89d13c6) (w 0x1ab4103858f85d2 0x250a338c2430476 0x90c33884ab0912 0x1164214857b0fd6))) (q (q (w 0x224c1d4857d11b2 0x19c626380850346 0x163a216c42d07f9 0x1ab411086c70c9a) (w 0x163e33882430476 0xc3c2f881b9134d 0x190c08880f08c9b 0x214326858f0722)) (q (w 0x1ae4121823b0d5a 0x297c361458f8486 0x21411d86ad0b1e 0x52409442438486) (w 0x8ec386458f9576 0x2140d985fc8c87 0xc3c18086430486 0x1c4a338ca750c9b))))) (q (q (q (q (w 0x21411d86710366 0x1122326c64d0486 0x1f3a170c42305c2 0x2a32224c7bb07e6) (w 0x2b6c00786718026 0x1fb24a1c1ad026e 0x2140d18893098e 0x4c2bb47ed8c9a)) (q (w 0x278e0d68adb001e 0x68c44984c70b61 0x1c622d8c64d010a 0x17324f1c7a113c6) (w 0x1ec4004800f0026 0x2af60d6821314bf 0x1c343888489135d 0x1c7c1e084bf0846))) (q (q (w 0x5ec387864d12ca 0x5dc57e88bb13c6 0x904042824315e6 0x26be11d87230476) (w 0x192256dcb0f07dd 0x81404c80fb01da 0x8ec579822115de 0x90c4d780c1001a)) (q (w 0xb1c49e49af8482 0x1c4c08289910582 0x131c58e870d0e22 0x278c326823b1126) (w 0x5ec2fb89af0296 0x18845798177035e 0x8ec01e8abd0e42 0x24f612180850482)))) (q (q (q (w 0x2ac39184911735 0xc8443a871f06ae 0xa54320851f0aae 0x90c120823b1126) (w 0x26be163864d0896 0x263452c855308b1 0x15f444f887711b2 0x224c26383a90af2)) (q (w 0x19cc32680850346 0xa5411d87150e12 0x1c8c5098af28aa7 0x26bc38d85530722) (w 0x190c389823b0e1e 0xf0a2a9c23b0e22 0x9040a58adb1756 0x252c45d823b0486))) (q (q (w 0x7fc55d80c300d6 0x1c640a588bf1516 0x90c120823b0aa6 0x154e49e823b0e42) (w 0x4c2c7800b0b99 0xba42d646438f62 0x2344009858f0016 0x6b449e82410c86)) (q (w 0x190e04282430aa6 0x1ec63be8a550ed5 0x44433149af8f32 0x24f42a982590aa6) (w 0x2af4468800e957b 0x24f42a981ad0c86 0x196a2a9c243010a 0x15f446c845b07e6)))))) (q (q (q (q (q (w 0x2140d184c70bca 0x19ea2bec5530c9a 0x52c10283eb079e 0x16c41f883f313c6) (w 0x154c120823b040e 0x17960428243035a 0x1e4407f81110af9 0x80c10081950cf6)) (q (w 0x6b412085e51516 0x23022bec0850486 0x116c2d787df163a 0x80c38c813907e6) (w 0x90411d84c71516 0x193412180850346 0x15f445a85530afa 0x87a2bec5530942))) (q (q (w 0x15f405e85530942 0xf0c20645e58482 0x17940ff844b1756 0x2bf42a984a10342) (w 0x30406186751296 0x8ec12182410afa 0xa540b385ae8bcb 0x1c641f9870d08b6)) (q (w 0x68c44984c70bca 0x154c055864d010a 0x59e11d857d0e1e 0x11bc1d984850e3d) (w 0x1f7c1aa83df0632 0x122422d85af10ee 0x7f438c87ed07e6 0x1c3c0b381390296)))) (q (q (q (w 0x68c11d8893098e 0x154c3268243010a 0x59e120857d0156 0x59c237c0f904b1) (w 0x7ee2be824103f6 0x81c0b3846f0af9 0x212237c5530b62 0xfcc121823b13c6)) (q (w 0x4ba237c55308de 0x11bc20683cf001e 0x30c0b381ad03f6 0x154c250857d0182) (w 0x90c04282410896 0x7ee0d88af282cf 0x21412181670e3a 0xb1c20d423b8476))) (q (q (w 0x50c277850e8483 0x1216174865e88df 0x6d43d481ad001d 0x59c04282430476) (w 0x6d43d489428a1f 0x59c04282430476 0x15f600985a88aa7 0x6b4287855300da)) (q (w 0x90c11d81b50f52 0x66a042c167010a 0xafc025416782c2 0x90e0dd8a028477) (w 0x143e233849516a5 0x11ca2a9c43f0985 0xa742c045b18642 0x5e411645e5887e))))) (q (q (q (q (w 0x3c009812e8c87 0x4a2326c3cf0012 0x19ec11747df8026 0x224e0db819c8fdb) (w 0x802460c2c10849 0x278e01b893d8cf6 0x23c2115c1d70455 0x293c24d48f1898e)) (q (w 0x80a527c44515e2 0x12e2018c0330062 0x11da019c2b7056a 0x5ec57842b59496) (w 0x5ec2114a4b949e 0xa423742e185c2 0x7c2014c3df1026 0x2ba430f446f839e))) (q (q (w 0x30c30c4a4f810a 0x4c30c4abd8182 0x18c40048631001e 0x4c004812a961f) (w 0x3c004867e9637 0x1b4a5a9c75b0026 0x12d25b9c75d027a 0x1aaa22fc4bf08be)) (q (w 0x95a355c047010a 0x167c23a445f88be 0x2e522cfc3b516d2 0x73c2cf4b9583fe) (w 0x2eae200803a8b3f 0x16f623a85bd0311 0x2eac2bb83b5027a 0x68c5ca81e9039e)))) (q (q (q (w 0x56409b81290c9a 0x218404281bb134e 0x4ac48587a50466 0x4c007800915b2) (w 0x1244326867b026e 0x226422f848907aa 0x12d222fc2570376 0x26ec1ff48618922)) (q (w 0x1d5c163877c9133 0x21412286ca972b 0x117c25884c0975b 0x2da42ed81ee976f) (w 0x169c2d645db827a 0x2409b8407176e 0x10fc1e9800f0026 0x269c5b8819a976f))) (q (q (w 0x3c004812b0252 0xf4c21f8013026e 0x9141da85da96e3 0x8cc57245db839e) (w 0x5fc01d85770bb6 0x16140958bb716e2 0x4c00487a51136 0x193409b800f0cf6)) (q (w 0x10a4218843f148a 0x117c109820707a6 0xb5419689ba96e3 0x11e423a82a507fe) (w 0x176c1ef83e50836 0x246440383b502b2 0x7bc29288f30a52 0x176e122813d039e))))))) (q (q (q (q (q (q (w 0x2b942ed890b0f49 0x15dc44d8ad90466 0x4b4095854d0a66 0x291410384a10896) (w 0x117c09b864d0426 0x8cc43680088467 0x21b4007423396e2 0x4a119cb710466)) (q (w 0x2eac5b8823310da 0x117c326821302fe 0x6d44ea8ade8467 0x132119c233134e) (w 0x1602299c13302aa 0x6ec22f84650962 0x240a119cb710466 0x1334274454d827a))) (q (q (w 0x4c00485ac90db 0x2434545ad801e 0x2002481c00f0026 0x21455549a7899a) (w 0x2aae00780169377 0x15da481c7911205 0x1e8400780130012 0x2dc609e89ba8f43)) (q (w 0xbc256cc01315b1 0x195242ec18b10ba 0x2aa42824bb785d2 0x1b9c09e87bc9777) (w 0x2f0e08b825a9783 0x26ba5e2c9770ca9 0xc845514bc781ae 0x28262448a089547)))) (q (q (q (w 0x1ee15c807b0091 0x2f261ea83d10965 0xbc414a82c70f6d 0x1f5c38e4bcb85e6) (w 0x340ef47d7925e 0x70e0e18086925f 0x66a5e6c20b1349 0x6b457c4bcf83ee)) (q (w 0x9fc2ef4af982ba 0x1bc22efc27104de 0x224a5e8c08515d2 0x52c5af4bd380d2) (w 0x2f5e0bd808697ab 0x1dbc32885a70ef5 0x174422d4bd98e56 0xc1c16d83ae8ba3))) (q (q (w 0x138c1b783730a96 0x236442a87eb095a 0x2f6e264882910c6 0x12b4254836f13f9) (w 0x2f760d7888693fb 0x80a164c3730591 0x2dd25efc14f017e 0x52c2064be188da)) (q (w 0x62c010814697c7 0x5a411641478312 0x1374286814697cb 0x51c19987f897cf) (w 0x13ac1b7850d12d2 0x138c282854b09ba 0xfcc014414782b2 0x1fe6183881c8053))))) (q (q (q (q (w 0x9426e850d0289 0x141429f852d1376 0x5b40ce481d839e 0x27f62e789fc97d3) (w 0x2b6a5f5c919082d 0xf45204bed806a 0x2fbe20084b49483 0x23825f8c1b1110d)) (q (w 0x6ac56848e187e2 0x121c3f9832697e7 0x2fde08d825a97eb 0x2fdc5fcc1ad110d) (w 0xdec4b0828c97ef 0x2fee4b983110626 0x169a42cc85904a5 0x2ff621f84c307f6))) (q (q (w 0x215422c8a25075d 0x2ffe29c853b11b2 0x11a2600c0a301d9 0x152a601c2bf0572) (w 0x10e44434c0586de 0xcb6196848e980f 0x672604c395075d 0x10fc4434c0b80b2)) (q (w 0x3ce04c80f2981b 0x3cc54341e783ce 0x79c260847b170a 0x79e26a876a81e7) (w 0x30225c2c1090ed5 0x138c2a58c0985f2 0x1ff442a837306de 0x26ac3bc887d1052)))) (q (q (q (w 0x214340876d0e52 0x1da4379870f03ce 0x1d4c26084890ed6 0x92c40e4c0f8ef6) (w 0xe1c177845907b2 0x1dd44ef8301055a 0x2364606847508ee 0x1324479855b10aa)) (q (w 0x1ddc0e785631052 0x1dac2448429181e 0x1da43a984c10986 0x1b5404286810eda) (w 0x1bcc0f3877b02fe 0x41c3b543d98e1e 0x2f742ff481d8c52 0x2fd2608cb85181f))) (q (q (w 0x26ea5c1c1791706 0x4e45c187771056 0x2d04261819f033a 0x1dec36a808501e6) (w 0x1a4608881d0de6 0x4045c2824d0bfe 0x194438781e707b2 0x2e14181885881e7)) (q (w 0x1dac0d18c0f09aa 0x2104114841883cf 0x218c26484e51232 0x2ec43b98139058e) (w 0x2141fd84290862 0x11404043d98de6 0x2e142ff881d80d2 0xc045bf886d021a)))))) (q (q (q (q (q (w 0x79c1ec87750536 0x214395876f0b4e 0x1dac26a86f30722 0x1b5443e86510ef2) (w 0x1d4c079870f0ef6 0x10a434f41e78ed2 0x17fc5c284e887b3 0x2fc43ba830117ba)) (q (w 0x1a7e04284d50722 0xfec42cc4bb0965 0x13a25c1c40711ae 0x303e18084d5010a) (w 0x41c2ff881d0c51 0x1dd46078101170a 0x1cac3b785a71706 0x79c34f86510722))) (q (q (w 0x1c3c07987530ed6 0x2fe4079c77b0de6 0x3cc490825a83cf 0x10e44b240f383ce) (w 0xf9415283fe83cf 0xdcc1d442a587be 0x63451181f487ff 0x207621482aa8d3f)) (q (w 0x119c490c3fb0081 0x11e25fcc58b170b 0xedc196c475065a 0x137427185070b96) (w 0x30461de8ac8981f 0x88c0c7801f0399 0x1db4394884103e6 0x73200fc0850d02)))) (q (q (q (w 0x304e340876d0e52 0x142460983bf0a7d 0x13ac296801f0276 0x21f426a80850a0a) (w 0x1ad43b5870f0ef2 0x1a0437986d501e6 0x210200fc7290eda 0xefe09e8b610a46)) (q (w 0x69c1bd8b650c51 0x10c41f887750966 0x19e41d985d907be 0x25944d583990736) (w 0x1dac395876f0922 0x622291c13d07ae 0x26ec125887d844e 0x14b449b85230eee))) (q (q (w 0x4f4282886309d6 0x19443b584d5010a 0x41c35485a28a47 0xdec3b9862916d2) (w 0x12cc1d983bd06b6 0x169c1cd84050cf2 0x26ac21483910732 0x1cac3b7849112ca)) (q (w 0x1aa63b8876b09aa 0x7bc1258a95181d 0x1da254ac1cf010a 0x4ec28484df01d2) (w 0x23cc275852d152a 0x1aa43bb85630a0a 0x1a043b687290a46 0x19443b584d5010a))))) (q (q (q (w 0x1bcc387801f0942 0x1dec07986b50daa 0x3ce4b785be803f 0x24aa291c20705d1) (w 0x2a5614182870e72 0x8e2609c0a103bd 0x1db460ac1310a62 0x7c60bc2470d02)) (q (w 0x30662188466803f 0x109260dc3bd15b5 0x283a60ec17702f6 0x110623384690882) (w 0x1104507c31116a9 0x307e0de888696ab 0x2132610c1af010d 0x1345a74c2387e2))) (q (q (w 0x2d3e0a58a8b03fe 0x309605e806901fd 0x25ea613c5e5110d 0x1de43148b7f149a) (w 0x135427685cf0a6a 0x25245034a4d8ed6 0x303423283fb07e2 0x94c32881a3110e)) (w 0x81c27685350b9e 0x135437980850e56 0x4a4c7790ed6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,297269463525507078),(4,15302230151),(7,15302230155),(9,15302230163),(11,657604719695413264),(13,370243832365260899336396033602587111596046),(14,3925385817382702776461946627167761744936443918),(15,12483739734),(17,827042477460455760500823244872),(19,846849518089030855946956030024),(20,7261402253752759957605942332604450),(21,127242025229758921382625287),(24,101167351849095),(25,136903225057464),(26,127008760782983),(29,1044962122311057582),(30,12416393279),(32,9335115476167445512386),(35,11677450286),(38,96768768655499),(56,4722803382616941264958),(61,114908562792582),(66,516155),(75,65289816507427531120648328),(79,116009685147786),(98,100065759912075),(104,84122707042446),(107,3514711),(109,125356876357771),(121,1085497268072161446),(123,8707921672960638042284),(148,873790146729820294),(149,873792345753075846),(150,873796743799586950),(151,124804368777350),(152,26911473698),(153,873793445264703622),(155,1597612),(161,1324087980348203014),(162,1324114368627269638),(163,154683856882182812116396264125963154074436456242199318429281042464),(168,100067236438150),(169,126455515504774),(170,126456052375686),(173,2435231451799701569542),(179,1058442681200779430),(184,837765199746654346),(185,1053937981860438154),(186,614091105974070521880817033383),(204,792729753094504463),(225,594274090083935937877033230478),(230,30225580726326077035921414),(234,1751962931102638098),(239,102266796662930),(240,133053390700723),(241,133053122240658),(242,133053390676114),(243,1139547611231772845),(253,1085473075192258624),(277,102816619511955),(281,139104932995265),(283,6711361570),(285,128103306305670),(288,13355924648408021327914),(289,1121528811319910573),(302,1121502421899804825),(316,14794739153262386675778),(332,316949224343182217754622492704),(333,4169401060405654708286),(334,136355885498604),(335,977396031527518352),(336,134156727779427),(338,108816532174566936611143718),(341,1121528814205984944),(342,13577312604388730871887),(345,127008761258150),(346,1544798451580682290),(350,55616491349509745386061958),(356,106390195037559123547332640),(357,15705145547),(358,13691871370),(361,1504253408134668358),(365,500915750973232424705161973518060919259202),(368,9298240006267967250602),(372,12953518237),(399,8296332496021207130562548075782162),(403,14228807826),(404,132506990485703),(406,13726043988680449474610),(412,9039931532844889342146),(445,9187505488733100589209),(449,16644776088),(450,511805949951477851509452113648690531991618),(459,30226576990133590396829762),(475,194620672491619),(476,194621209362531),(477,194621209395299),(479,299615645646426766220475121711),(480,16242229475),(481,16242262243),(492,8744333213818407075888),(509,132506990485680),(510,1621361843598311496),(511,106390195037559124419805257),(516,1121530463741853880),(517,74962293209726508034818248),(518,1117024664487215270),(526,316947410474810426097557692478),(534,4427691511732970782754),(535,200118633341004),(544,616566985757421333402327842989),(546,1139544862251368620),(547,9298244509318241452204),(548,9150675058121249792105),(553,2596448044912654345107853088849952),(558,139104596926637),(559,1139547611097211064),(560,38689426653311919024750614),(567,93695994050526330485137430),(578,131954348851312),(582,204517015437396),(583,204517216788564),(588,131947905556497),(589,136355885498580),(590,138554908754132),(591,138555110105300),(599,76473745654662473696542925),(612,28455206974),(619,1751936541212688390),(620,8633913992245169733770),(621,91277699689437103546294314),(622,26039058466),(623,1823994135250616326),(624,38688836240390925966524435),(625,27448344610),(626,3449143),(627,2596428235151315392007591835336736),(628,4722803382616404246560),(629,3547439),(630,27717009470),(631,26374602786),(632,3318025),(634,3318029),(635,3514641),(636,84122707042443),(637,1914087023149891622),(638,3350811),(639,3318049),(640,26643038242),(641,12064621030353373036610),(642,28992077886),(643,3187043),(644,27112800290),(645,12550791341),(646,3186983),(647,626471715551056932226150563996),(648,3350823),(649,8929021365024385925136),(650,3383599),(653,20335034430),(655,26599578134329822517215302),(656,626472924513747514806054297794),(657,12953296953),(659,2548015),(662,3547447),(663,1531947),(665,569511057688933808552142848134),(670,3547457),(671,4722645736836559159318),(672,247615514129579597174357114886),(673,3187015),(674,139104597450987),(675,3285357),(676,14942313105852063088706),(677,15052993570294320398402),(678,257522660594037598166517669910),(679,121509726724252),(680,2596433184796295188168745448374294),(681,139104395952301),(682,1562793056464879630),(684,106115154313369),(685,3514703),(687,8929260061856313491623),(689,27918336062),(691,73450914385104509913620614),(693,3383643),(694,3416411),(697,3514715),(698,8966180598543021744322),(699,1035908187906162790),(702,8855464070662887358576),(703,8670987639222433071242),(704,139104597450925),(706,1089951383434608754),(709,73450951463264431780536494),(711,7158165463547801387146),(712,1094503917638443208),(715,9187564044322335940742),(718,3416427),(719,287236849716500806075570118703),(720,32342381650910976496230442),(723,9335079443521531822237),(724,1080944184179867760),(725,24495554594),(726,15302230172),(728,13651113095330339184727),(729,16980344949),(730,1010189298781407367250928271426),(731,13023977838920633810992),(733,3383667),(734,2353044269853599608671035514503206),(735,1085497268072218825),(742,1116972981198831736),(744,500916914047723783839588537113730273902626),(745,1053922586415644778),(746,2454451367623817491130021256298518),(747,125903880405126),(748,15705358563),(749,163354646046384696539016463816118745096239),(750,3579082729848245305369),(751,138555110088899),(752,87970997739655),(753,111225898279994891749154864),(754,1139547061408899245),(755,1035929081647349934),(756,1544791853705740358),(759,122408203798455938494070850),(780,684627416971264024),(800,100949254004974105169363023),(801,130304678707373),(806,1859756),(820,35365286531782856464203842),(822,819735405792378934),(824,68915929842958964584693894),(826,864771402066083904),(828,134156727894228),(829,15302287532),(831,80273610948686),(833,15302230102),(835,80273610948698),(837,80273610948704),(838,1085489020191482032),(839,139104395952333),(841,36573880323514957749043234),(843,1121531013027602608),(845,21542993982),(847,6288294741275066629685464460025894),(849,139104530170069),(851,2064556),(852,5132066197311473015277866856177711),(853,12483674158),(861,7545972555181855351556413193879634),(862,2974031),(923,14832787602),(924,133605831188693),(976,15436447846),(978,15704883306),(984,1540294300922478614),(1002,783705507583754289),(1003,8855301942176215605295),(1004,12322934001327489499206),(1005,12323542065895017365574),(1006,1026942225639678146),(1007,8412589090508473712774),(1008,132504104575136),(1009,2941231),(1010,1117019159009239136),(1011,2810177),(1012,106692426240241958711066656),(1013,3449209),(1014,15302353068),(1015,13208386729564038815782),(1016,105565599940671),(1017,133605831123122),(1018,299615645461932312132019552281),(1019,316949224343182215555062366240),(1020,34156176271757885460586530),(1021,129758143471691),(1022,4722911482202137542712),(1023,23690477630),(1024,4722803380417380991008),(1025,3689727158896883679266),(1026,30226724577600826977566754),(1027,3481959),(1028,38689869460746876463071270),(1029,4464634545523806371902),(1030,129205167079599),(1031,15839617219),(1032,3023183),(1033,13208413754460270772294),(1034,4722875446807511941168),(1035,299615645535732801426105581602),(1036,990879889489076371),(1037,11142675627738969530382),(1038,1121528813869989997),(1039,828762948495417479),(1040,9335147005764091469994),(1041,133603213631658),(1042,792320314938127972791786790944),(1043,16308986003),(1044,28723642430),(1045,20871905342),(1046,108205613165563492789141574),(1047,2292167330180429690711001501270038),(1048,96218006077579),(1049,105565600006207),(1050,91277847263391892245962766),(1051,102266258858047),(1052,10805780566),(1053,1751929944948400134),(1054,8356652372349728709480075435048992),(1055,8965991420966902775942),(1056,11437526296992653131814),(1057,109962371203209),(1058,3023207),(1059,1085496714558021771),(1060,139104596893867),(1061,1139543212648366288),(1062,1044962122311065775),(1063,559606930624056423382736355374),(1064,1139547611231568050),(1065,80273610948694),(1066,3514721),(1067,2892097),(1068,9335174027911947329752),(1069,3481935),(1070,198094285300995605387404460046),(1071,138548264124550),(1072,1139547611231748280),(1073,28186771518),(1074,15200693630821462638672),(1075,1139531664957218976),(1076,1040432131049119914),(1077,3481903),(1078,4464548965584470523936),(1079,2072805),(1080,15772459234),(1081,16980418780),(1082,3449175),(1083,3383639),(1084,4722645732437975678990),(1085,106114617548960),(1086,11142112676136280776742),(1087,1040432131183337622),(1088,136351656386614),(1089,2892119),(1090,1116998272918749241),(1091,1409110),(1092,14315123807345938333762),(1093,16980074668),(1094,1532076),(1095,1044962122311205058),(1096,1139547611231617208),(1097,1085463728873414798),(1098,13873068506513700331576),(1099,105565331505215),(1100,297139463225707137219013705794),(1101,1139547611231699122),(1102,1094504467595583658),(1103,3383631),(1104,1589814654229102662),(1105,316941969755170293510140329998),(1106,1135044010932306022),(1107,1139547611231748312),(1108,1121524407836917846),(1109,16644055153),(1110,1139543210634641553),(1111,16644571265),(1112,136351656714294),(1113,2941271),(1114,136352328261695),(1115,132506990280809),(1116,1044962120432017583),(1117,1040432130981970062),(1118,1089997560506671187),(1119,15503745190),(1120,129758144053323),(1121,12550791307),(1122,783706608773414958),(1123,1053905541636317280),(1124,136354877939814),(1125,1089998115900416135),(1126,9150670557827942875312),(1127,16644964481),(1128,16711983288),(1129,102816686727315),(1130,842274297670213779),(1131,132505715417264),(1132,3481969),(1133,106115355648058),(1134,792320313167227027617648738321),(1135,3449203),(1136,132502963200105),(1137,12549775403),(1138,15200693644016407478328),(1139,153521491862228812826698629134),(1140,1531955),(1141,1116998822675087512),(1142,450396248902615046),(1143,113643749955256794804297784),(1144,106389936675052950703570969),(1145,3416435),(1146,287236849531992826346637746214),(1147,34760417784597621097512998),(1148,16979501149),(1149,1116976274834137143),(1150,9150422825756194070571),(1151,1121530463808970968),(1152,13208332681418425950255),(1153,1409120),(1154,765675165014482995),(1155,1085497266260017296),(1156,129207784038539),(1157,1139543212648317098),(1158,16980476021),(1159,1139544862452236434),(1160,134705007132828),(1161,14027415690),(1162,11142603614676092059695),(1163,10805780576),(1164,3481963),(1165,13355929156954310008879),(1166,10738581527),(1167,76473745672681269380055234),(1168,76473450484243693716390064),(1169,16980344941),(1170,86321931649169),(1171,102266796605503),(1172,10738647055),(1173,76473745596115677668245698),(1174,1080959577744744497),(1175,102266796662923),(1176,11437733460926311882774),(1177,12550815787),(1178,9150449786876590481433),(1179,3449191),(1180,1026942225639629000),(1181,1139547061408850093),(1182,1026921882392559766),(1183,9298280542513911234761),(1184,113643749955257344492765209),(1185,1026926829792256142),(1186,136903694680169),(1187,9335142504913780211913),(1188,626472622171386940877080895520),(1189,129204361674891),(1190,1914089222441615402),(1191,8486326530506415587462),(1192,9298280542513307254996),(1193,136905573728361),(1194,136902151168160),(1195,76473450479740094625972418),(1196,16913006721),(1197,14564253830),(1198,12987016787981636993041),(1199,16308986039),(1200,9187573055923462799573),(1201,15772115083),(1202,139104933011692),(1203,1094498968359362743),(1204,4722803382616941117472),(1205,4722780864068645896254),(1206,2028466290842674116885172300431366),(1207,127007620407462),(1208,100063276326966),(1209,1121528813870252208),(1210,316941969755201819257287737366),(1211,106115221397657),(1212,132502963167313),(1213,62480206769714182103696266515259326489),(1214,69823878671836992849109138),(1215,35063091961364546388115530),(1216,1139547611231781084),(1217,1085497266327126161),(1218,12987503193784427675728),(1219,7302553858654636807934968194465862),(1220,9335115476166841483421),(1221,124806851911818),(1222,100949475365906288218857546),(1223,12953452701),(1224,316941969755170293510409076768),(1225,1121528814205984976),(1226,96718234826095207838384153),(1227,12953321521),(1228,101167352135815),(1229,116560246309013),(1230,131957033582792),(1231,450396249506594822),(1232,134156726853715),(1233,1598814153882091526),(1234,4722659250934043246624),(1235,4464548963385447268384),(1236,2028466291749516073565333873770502),(1237,139104933011676),(1238,133603012305043),(1239,1540364119910842390),(1240,824254399454986286),(1241,12618009843415447429145),(1242,126455515504783),(1243,16617195862012337906097615151594356742),(1244,2028466291749552967052931537059858),(1245,11437499272096421175334),(1246,103674724075314193145274424),(1247,1765472633627656264),(1248,4132543606553617956898),(1249,1085496718383251629),(1250,136903694680181),(1251,13651730088478953324594),(1252,1085496716772614289),(1253,1062978719844114637),(1254,103375480398456633684475911),(1255,16980475997),(1256,626471111014342129820102099138),(1257,132506990739537),(1258,16175112368),(1259,12618036865563303231567),(1260,139104597450957),(1261,1139540463869247693),(1262,38689574245281106435366974),(1263,12987016787981905813536),(1264,139104597254357),(1265,8412544060559849742471),(1266,10738704477),(1267,132505110683753),(1268,75264192600716640590872729),(1269,931043344366741608341088960596),(1270,31133529501159257752748050),(1271,36574175493945280184918033),(1272,106115087212598),(1273,15772115117),(1274,1666456664482406482),(1275,16617195862012337906097615703833329682),(1276,1094477526137757862),(1277,76472675234545006165868600),(1278,8356669705928757641437323356209186),(1279,136902150979737),(1280,12953518233),(1281,136902151168176),(1282,8929061901822569136274),(1283,76473561164692741804105885),(1284,136901546647641),(1285,136905572950073),(1286,130873045845087371288510496),(1287,8892357580805304238225),(1288,1044962122311344322),(1289,139103993299117),(1290,1121523865061171353),(1291,139102986543277),(1292,123314123368387317909225538),(1293,130307900334267),(1294,4722888963654916128830),(1295,842273746773524627),(1296,14765236257),(1297,10737606671),(1298,16979435613),(1299,136128068501605072126751667837006543773702),(1300,783679667449479193),(1301,103367400792108542938767439),(1302,132506990280785),(1303,136902150955161),(1304,139104597401773),(1305,8892393620597372199057),(1306,1085495067303846033),(1307,11843386209406055743520),(1308,1121530462130856089),(1309,1121529913046376658),(1310,9335174031210750582995),(1311,1751936542353670150),(1312,100617260572735),(1313,75264524642109967362801817),(1314,12215222326),(1315,1139547611231822059),(1316,106390195037559124084260896),(1317,9335169527061636006065),(1318,74962292831344963558555680),(1319,819743103312715800),(1320,15906332845),(1321,316946806048821128525536034833),(1322,12618090910408166268950),(1323,990909026748571801),(1324,12618090910408166268998),(1325,1094481374629412998),(1326,93694961032856553415557145),(1327,16644407416),(1328,30226355579657962484154386),(1329,9150404751430072582169),(1330,129205167079563),(1331,15772115119),(1332,106114483224721),(1333,133605831155925),(1334,792729752825897095),(1335,1085463729074946190),(1336,14564352146),(1337,1085463728604979342),(1338,79172421288017),(1339,129207784259722),(1340,222109201481812),(1341,1630433364417462314),(1342,111230510033570062058258480),(1343,9150670557827942441133),(1344,16376365152),(1345,114912589840528),(1346,873796744135131270),(1347,8966135548799832473746),(1348,12953329742),(1349,1040432681274695830),(1350,7158124910807975280774),(1351,1085495065357689003),(1352,8523413684433464967302),(1353,684600475714592801),(1354,76473745663674071601815746),(1355,1053944573828915243),(1356,65288783381671362860073107),(1357,1630427866859126826),(1358,1040450824424702118),(1359,69518621698681120282239015),(1360,3800479675433942835218),(1361,111829918476942290041921591),(1362,15369437304),(1363,1878064824006098994),(1364,15975159617400802197542),(1365,8412489997021476864016),(1366,134156727894237),(1367,132504104665261),(1368,91276814245717717129936913),(1369,12550529163),(1370,100615448510550),(1371,13356582241024900415530),(1372,1080994218401956017),(1373,873799495061913738),(1374,824242304827080728),(1375,1121528813870399654),(1376,84122774093914),(1377,13651113095330943262770),(1378,1121528814205796553),(1379,1139547611231699156),(1380,1139547611231772898),(1381,9187577560622870315190),(1382,12322888959833724805134),(1383,1860030631871332366),(1384,111225898279992691517685777),(1385,1085496717980573866),(1386,12322934001327489499150),(1387,111228259463236327041671215),(1388,133056209191026),(1389,127008760971398),(1390,1139543212648366256),(1391,125356138160300),(1392,12953452697),(1393,1589834447854387250),(1394,12483657786),(1395,12550774923),(1396,102816552321087),(1397,136355885498589),(1398,12550807725),(1399,6862977020473640075402),(1400,139104865894636),(1401,12886310976),(1402,105565667057728),(1403,824256600088977543),(1404,7121285487299313131693),(1405,1135043461848514738),(1406,864787345521631296),(1407,7158160953349493571718),(1408,8892204438074592379026),(1409,1035927981665935530),(1410,127008760971335),(1411,34760233285634986286137366),(1412,105563922047040),(1413,56523739179593322934091839),(1414,138553900851271),(1415,11543969816),(1416,1035933472713662528),(1417,12322906976431257542726),(1418,58492968715562717144939291760409534534),(1419,9335169526511208620205),(1420,1139539913509019818),(1421,1026927379212492938),(1422,105560029061184),(1423,1139539913509036205),(1424,873801143792361606),(1425,12322906976431257542670),(1426,460550268420589904088094875662),(1427,96217066496016),(1428,138551351492671),(1429,105564794617919),(1430,1058470169796796554),(1431,133053457809554),(1432,106115422855328),(1433,100067235807295),(1434,100067235856447),(1435,16913014945),(1436,6715263404610951700495),(1437,2028466291749516073564784185065478),(1438,87971199041671),(1439,96218006102151),(1440,87971199082638),(1441,1058470170803527855),(1442,124528694049330982980026416),(1443,76468727491683501327499312),(1444,105565330817087),(1445,1040455770549117063),(1446,96768768532615),(1447,8523269561548874842287),(1448,58639691477384140665700490),(1449,1409102),(1450,616566985757421325704538464401),(1451,76472970747285193159450795),(1452,1085496717980590253),(1453,72846414752945283790135462),(1454,117112015749264),(1455,130303873360038),(1456,111225640025577860217970735),(1457,111225898316026438285582384),(1458,436884901674221593),(1459,134705611301043),(1460,13355929156955920621615),(1461,12359597778953730048014),(1462,16913465473),(1463,129758144512204),(1464,93695994235173915207327791),(1465,1035927975088218151),(1466,1089973376754573478),(1467,74959009283906837427200087),(1468,10201538649),(1469,136349643120727),(1470,84122774093878),(1471,16644243545),(1472,127555698098265),(1473,9335174030110232223920),(1474,9335137998564903895216),(1475,16711983256),(1476,83569393999950),(1477,8597119597583875055758),(1478,1053925882802675799),(1479,10470228057),(1480,1089954680358510679),(1481,106115221545133),(1482,7181434955),(1483,869294795520090166),(1484,1085496714558021774),(1485,75264635363083714307678358),(1486,869296444452053046),(1487,100949106403997718168330257),(1488,1116998822675218584),(1489,73146875099735434166681735),(1490,106114617442449),(1491,12322816898391328538631),(1492,9335119983613550919734),(1493,9187564043226314096814),(1494,102266795712559),(1495,106394327211814426520313888),(1496,8744810635517526139046),(1497,138548129570897),(1498,85771571437649),(1499,12953518176),(1500,13208337187767973437478),(1501,4722645732437975711782),(1502,133602945056915),(1503,73449327915567977048694848),(1504,9150620988537844391975),(1505,12953452689),(1506,106115221364832),(1507,1932177287492075542),(1508,16711983320),(1509,827014676888993628745944915982),(1510,38690090632502035633012768),(1511,6826119564422446178474),(1512,100066296184895),(1513,132502896590993),(1514,1067480117562171565),(1515,8744693534779314937998),(1516,14832697430),(1517,11693362447556978677163521848038025800662917595168),(1518,97318524297302),(1519,1040432681274515591),(1520,837770698042949747),(1521,9150666051479267631279),(1522,102816284008587),(1523,6125540270296251815459789973307426),(1524,1058442681200525451),(1525,1914089222441812010),(1526,127008760971407),(1527,1121530463808970936),(1528,132503030849622),(1529,111225898279992691517825041),(1530,133605830836370),(1531,869290945887281238),(1532,42041764588990086066416644600871993518),(1533,5050921703014662684847307614265489),(1534,76473450448196202784989341),(1535,794833974502180204739759046688),(1536,87971467567251),(1537,132504641470601),(1538,1010195645752699359689353789506),(1539,139104127639638),(1540,106390194929469433955590176),(1541,96768768688143),(1542,139104396091478),(1543,916111901088998416896095567906),(1544,1139547611231772903),(1545,116010960470195),(1546,6711410722),(1547,1581142),(1548,1139543212648169648),(1549,1094503917570801798),(1550,129206173704365),(1551,132503030603862),(1552,7674633759716457717902),(1553,1040455771018879081),(1554,824254949814902929),(1555,1139547061408899158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2075367,get4 s2075367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2075367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fc45a78b17110d 0xed423c4c298e56 0x2524614801e9857 0x25263ba877b0e1e) (w 0xfec2588a070ca1 0x221c5f88c0d08ca 0x169c3284c0d8e56 0x30b64908c189853)) (q (w 0x1cac3b7843117e2 0x2fc65f88774985f 0x11fc53581db064d 0x30c624884811122) (w 0x221c1ef843f116d 0xed44318139126e 0x214618877716ea 0x2d3c3b885d90de6))) (q (q (w 0x2fc43b9872b003e 0x1dd460684d5185e 0x1dec387876b1292 0x25260d189a4916f) (w 0x13543798085040e 0x13544fe4bf18ed6 0x16bc1b982da93fb 0x21b427689a70726)) (q (w 0x1de43b687290ee2 0x6ac276883c85b7 0x52c0cf80690bfe 0x1d4c3b4830105b6) (w 0x1dac26a86f3010a 0x1de45f8840f003e 0xdce1f98bda85b7 0x214a436c0851291)))) (q (q (q (w 0x11ec1028af70172 0x10341e1821f097e 0x7c0a5804d1762 0x24dc1da80288173) (w 0xfcc276886313fa 0x214340876d0ee2 0x1de426a801f03d2 0x2fc405c40298de6)) (q (w 0x81c16d87730052 0x112c3bd876b0e1e 0x2d8a05cc6b5116e 0x13b42d7883d0ff2) (w 0x1db416dc4d5010a 0x1fe620786f30d02 0x92c26a808506e5 0x103c340876d0e52))) (q (q (w 0x1dc43fc87710ef2 0x1d4a1b9c7790de6 0x13b441e87f98602 0x68c3b584d5010a) (w 0x1bcc3958373169e 0x1de400f86b50ed6 0xdbc244880a86e7 0xc2c21485d1097e)) (q (w 0x16bc1f9883d16c6 0xa412584d509da 0x1a043b687290ee2 0x1bcc3bc876b010a) (w 0x12fc1cd8ab88053 0xf0c23d86510982 0x1cac5a781ff17c6 0xa400f814b0896))))) (q (q (q (q (w 0x1c3c05c83730ee6 0xa635a88b70ef6 0x1d4c129830117fd 0x52c0cd81a30173) (w 0x58421181e70782 0x21410388870872 0xdce00f84d50de6 0x16bc3fc8a7d09d1)) (q (w 0x1354379808509da 0xaec4ce45d18346 0x169a3fcc89110c2 0x224443089ab0576) (w 0x6740b0888693fb 0x65c603842294fb 0x29f4395890916a2 0x29f43fc83c094fb))) (q (q (w 0xdcc00f844b0ba2 0x29f60f388868ba3 0x2dd255cc5a7073d 0xdcc2e8814b14fa) (w 0x2f3a1b9c01f0ed6 0x1746248889b1092 0x130c53ec39109d1 0x88c20b842908a2)) (q (w 0x94c27185cb065a 0x158c29a859d11e6 0x17443bb83b509da 0x252425086810eda) (w 0x1354103801f110e 0x1dc42ec86f3010a 0x308c22d44518ee6 0x14e418783c311b2)))) (q (q (q (w 0x5ec12985ff12ca 0x1bcc04281a317ba 0x131229cc01f09aa 0x213415984b117b2) (w 0x14e45d889650786 0x81c44384510296 0xc1c50c4451803e 0xd6c271880112d2)) (q (w 0xfc41fa8a1d0972 0x4e420483df0912 0x1a043b6872916ea 0x24dc3bb801f0896) (w 0x1bcc042877110c6 0x1dc43fc8777076a 0x17fa204c44b0ed6 0x2f741ad83f114a6))) (q (q (w 0x2dd40d1889110c2 0x1144204814b169e 0x22dc01483730ee6 0x135400f872b0d6a) (w 0xa63bd870f0ed6 0x233410384d510d9 0x309a1b9c4310ede 0xdcc61684310b16)) (q (w 0x1bcc395876f0862 0x1a6c412437382fe 0x81c1b987750813 0x1dac26a86f3010a) (w 0x114602e82f086e7 0x242c2c0847b0bcd 0x1dec0bf888702ee 0x1dbc616801f0052)))))) (q (q (q (q (q (w 0x10c438783730e56 0x5c21b9c0290ef6 0x242c21080510bca 0xa40bf83730782) (w 0x30a21b9c77b0862 0x16fa29cc72b0ede 0x1dbc5fc458b8626 0x1022e8c4310e56)) (q (w 0x1744613486d92de 0x1dec014837302fe 0x1db416d877086e7 0x1de43b586f30d02) (w 0xdcc3ba81a7081e 0x301216dc0290e1e 0xeb427183070616 0x14541c88855107a))) (q (q (w 0x55c0c484c30a3a 0x10e4206889d0272 0x1db439483bd110e 0x135437980850d02) (w 0x17463ba81a70ef2 0xdbc50e832b0759 0x16242a583b70916 0x20f427183070616)) (q (w 0x17443bb84ed0af2 0x1dd40d382db07ae 0x1db4394840f06e6 0x135437980850d02) (w 0xa43bd870f0ed6 0x1743a942db8ef2 0x12b4198848c8657 0xcac2ff43318952)))) (q (q (q (w 0x23340d181bd106a 0x1414275876f087e 0x10ba195c6f3010a 0x106c16a836f8b56) (w 0xcac443437396d2 0x51a195c76b09aa 0x51e41e83070616 0x173c1958775034e)) (q (w 0x1a043b6872909da 0x135400f81e9010a 0x1dcc37987790ed6 0x14142758be68657) (w 0x7a404286810eda 0x5643b584d5003e 0x11a22c4c3d70de6 0x130a2d5c4030626))) (q (q (w 0x1dbc32885a713a2 0x3c22e8c5ab0e56 0xd1c24d483d8232 0x221c21f8a0701ea) (w 0x293432885a70232 0x6942ff85ab0ba2 0x1cac3b785890346 0xcac3798773010a)) (q (w 0x13b42e781468233 0x1dd40d384d5010a 0x1de416d87730232 0x1bcc340876d0e52) (w 0x1dac387801f03d2 0x2ff208cc0290ef6 0x1440b8865102ee 0x291c1e0890b0842))))) (q (q (q (q (w 0x5fc218872b0ede 0x12442c08886828f 0x158c2ce837285b7 0x1db416d8777076a) (w 0x56422580850d02 0x1dc40a387730de6 0x81c3f4414789aa 0x1041c88033075e)) (q (w 0x2b7417b81a30986 0x1cac3b784311096 0x100426a86f3010a 0xca444742db828e) (w 0xf0c1f48887087e 0x100416d86510d52 0x1bcc395814707ae 0x2e2c25c41478ed6))) (q (q (w 0x62c2ff820700b2 0xbdc187835b04a6 0x14d40ab817710d6 0x108c26484e912d2) (w 0xf041c8853909da 0x221c21c89650986 0x1dac26a86f3010a 0xb6e0a38775034e)) (q (w 0x1bcc04282070171 0x21f205cc1a709aa 0xfb42c1813909d6 0x12e41ad82b1075a) (w 0xe4429c84050172 0xb6c44384390986 0x1dac26a86f3010a 0x4640a38775034e)))) (q (q (q (w 0x2e6014870f0ef6 0x138c0e985cb0659 0x23cc43581891542 0x1ddc1da85630992) (w 0x214340876d0e52 0x2a5433c41d382b2 0x1dc42ec81d30922 0x69c250872b0ede)) (q (w 0x17fa0e9c7730eea 0xe044ae85a7107a 0x12e424b835b0562 0x14d41298207096a) (w 0x62428e851510aa 0x1dbc1f583e90272 0x135437980850e56 0x51c3ba81a70ed6))) (q (q (w 0xb6c202898885b7 0x146a16dc72b0ede 0x28345ba432989aa 0xfac1f884570b72) (w 0x10a419481890272 0x194435483c305b6 0x1dcc0ac81d307ae 0x51c3ba81a70172)) (q (w 0x1bcc04280290232 0x1c3c3b584d5003e 0x307c1fd40298ef6 0x1dbc21884c30b4e) (w 0xfcc40a40b98e56 0x1bcc04287710233 0x15d457541478ef2 0x1cac0e9c4bf0986))))))) (q (q (q (q (q (q (w 0x1dd4180808507b2 0x51c37987530172 0x2e43ba81a70602 0x7c61286b509aa) (w 0x24a441a41478ea6 0x21ac12782db810a 0x40426a80850992 0x7c0838629017a)) (q (w 0xca635a86f30ed6 0xb6a195c58b1311 0xca43b942db89d6 0x4242ff8c25028e) (w 0x40432881070c52 0x2a620a3c76b003e 0x2145a381e506b6 0x7c10a89fd0de6))) (q (q (w 0xca63ba876f0e56 0x854202837d0971 0x1dd40d3832886e7 0x106a05cc7530172) (w 0xf662b183298b3a 0xb6c2dc4515876a 0x22a42148ad7034e 0x169c44784c307e2)) (q (w 0xb1c28a877106e6 0x2e43b983c302b2 0x8544fe82010eee 0x309435a8769028e) (w 0x18a42ff80bd0ea6 0x40408381090ca2 0x214395876f0052 0x1dac26a801f0de6)))) (q (q (q (w 0xa92014c77b0e1e 0x116a05cc4e30b36 0x51e2d7835b128a 0x14e618084ed168e) (w 0x246a2c4c08509d9 0x29a4443458b858e 0x1ba22e8c0290b73 0x1912354c7231082)) (q (w 0xc8423b476f8416 0x20f614783ec8fd3 0x812435c10d0cc9 0x4c004800f0252) (w 0x1f1243ec67b026e 0x11da45bc2951012 0x99c1ac491b8696 0x67c023494584c6))) (q (q (w 0x68c02c8139030a 0x10ee21d842493a3 0x25d2480c2951201 0x25d6148836305fa) (w 0x237c1aa8a0908ed 0x20a4431820701ae 0x46c3324a098a7e 0x198c5da8a48941b)) (q (w 0x291e15f80489433 0x12642fe83010c19 0x292657682568933 0x1882526c11b0ca9) (w 0xaec1c04a9586ce 0x12d625b84b5067a 0x2a660ae81af0339 0x298e47d8a630c39))))) (q (q (q (q (w 0x23ee47d89350c41 0x180249ac16515a5 0x8fc30d4aa18606 0x3c58d4ad38c42) (w 0x1a3c1464ad7826e 0x1354324468f8b4e 0x2bde09e887895d7 0x215425588f90759)) (q (w 0x14de29b853b0fd6 0x2c6e3e584310f89 0x78c00681730461 0xa544044b4f94a2) (w 0x2b625c5c13d16a3 0x2b5c21147ad8f5a 0xf4c33d4ad98c9a 0x13a25e7ca511763))) (q (q (w 0xe7c17184670932 0x8c41c8834302ee 0x160a5ecc4c3097e 0x21bc33d4aa99552) (w 0x2f665e78bd917b7 0x8ba5eec32113b9 0x434435810117b2 0x2f743cc4bd98226)) (q (w 0x130c4b287950722 0x12fa5eec9f314a2 0x6325f3c4911762 0x14f4275825303da) (w 0x1e641908a090a0a 0x1b643be81cb17ce 0x2f74117805d034a 0x1c4c3be87570c06)))) (q (q (q (w 0x21ac080811317b2 0x24842204a09808e 0x8c42c08177092e 0xcc020492194a2) (w 0x1ccc490890297b3 0x1c4c26987970f22 0x2824435810d15d6 0x2bae0d28bcc9413)) (q (w 0x2f9e45787ff1431 0x1e6c36c8aeb0c05 0x4340898be70e26 0x282445780470202) (w 0x1ff447c89689413 0x178e0d385e291f3 0x24007812903fd 0x1f5c55483ae95d7))) (q (q (w 0xe7c13e89210932 0x212426184970722 0x8c40ab867b14a2 0x4e410a88d1008e) (w 0x1c3402e85f68faf 0x69402e88789553 0x1f5c38987570c06 0x19ea3ebc139008e)) (q (w 0x1c2c38e88799242 0x85446884d509a2 0x134c43c879697cf 0x1f5c5f387330e26) (w 0x3e408982010406 0x40410a88d1021a 0x19ea3ebca0910d6 0x2944578487994a2)))))) (q (q (q (q (q (w 0x21bc117867b03b2 0xa2c1cf887297cf 0x2f9c43542898512 0x174a145c7d71412) (w 0x1f5e2c2857716a2 0x22de3e788b70f79 0x1acc36086410d7d 0x190438c4a098d6e)) (q (w 0x8fc38687110e36 0x2ebc2bc889f1412 0x8fc35c4a098932 0xd6c5044b518e26) (w 0x4b4017814f01c6 0xe7c054827d1242 0x130c25f81630686 0x235452889f30462))) (q (q (w 0xf410082030512 0x19d20a7cb51112e 0x2caa462c8c5047e 0x28ac35f414f829e) (w 0x282635b86b30d8a 0x3e4089814f17cd 0x21ac1458897021a 0x16dc4ef414f8202)) (q (w 0xd1c4cd428b8602 0x119c17183168b6f 0x53c41c486b87f6 0x20e621f8902829f) (w 0xd0c2338311073d 0x6f42c0843f0aa6 0x63c2938840975f 0x2fc61c883ae8a4f)))) (q (q (q (w 0xbac1c7809509ad 0x81c25c409580be 0x174278801c85d7 0x195c31f864f0a12) (w 0x20a427b855b10aa 0x43435585ed034a 0x63200ec101018e 0x200427b84eb0036)) (q (w 0x6e0d288290a0a 0x245c0a787f10039 0x4f45b58acc803b 0x7426a8916829f) (w 0x13c61ae85b4803b 0x7658481130039 0x2dd437e81391771 0x12e444883f10802))) (q (q (w 0xf2425345b5842a 0xfec5414917879a 0x2a0e21884251832 0x94c09c82070405) (w 0x100425c4b09831a 0x8b43218ad696d7 0xfa2321c86f10f2 0x2eea43cc27104d6)) (q (w 0x6f456c4bf98a5e 0x2b625ffc4311832 0x21bc56cc64313e6 0x301e0218080980b) (w 0x30363b68681046d 0x266a611c13d0eb9 0x266e07280dd0682 0x30961178963107d))))) (q (q (q (q (w 0x2aae00480131555 0x2664101802f1335 0x2eac2bb4999817e 0x24009864d001e) (w 0x309e0de89c29337 0xdec14684070971 0x19b454f87d69853 0x9b42bf8a871522)) (q (w 0x9bc1358011002a 0x19b602382710016 0x179a54fc0a50519 0x85446883730cf6) (w 0x30c61a180ee985f 0xafc2f381fd01c9 0x12dc24b828d06e6 0x854468837b0972))) (q (q (w 0x285e1cd8a169867 0xdec25b8c2f123d 0x2baa48fc21511a2 0x27f45ba4aeb8cf6) (w 0x8544688a171866 0x30ce12588f8985f 0x14de26a853704a5 0x206a61ac8fd0f89)) (q (w 0x111240dc50509d6 0xfc44e94c3794a2 0x2ebe5fe8bae93a7 0x1e7261cc27116dd) (w 0x30ee2148489097e 0x240a61ec3b31609 0x30fe3998791175e 0x1092620ca170519)))) (q (q (q (w 0x10c46164c43859a 0xc455988c4985b 0x225c05e88d501fe 0x2ace02386ab007a) (w 0x3fa4cfc0b3133d 0x290a622c9631582 0x2d44cf4a439422 0x55c11681cb03ea)) (q (w 0x8fc282852d1776 0x2fe609e8bf8933f 0x1a7c097813915b5 0x8bc07f81cb0176) (w 0x229234fcb4112c6 0xfbc1f5828f0fb2 0x4f420d87bf0766 0xb1c4cf8139030e))) (q (q (w 0x20a42ad874f0f66 0x135411f84c91232 0x2fe434f87be830f 0x13ac29681870f8e) (w 0x13543bd87670a0a 0x3fa0c3c059047e 0x1ba234fc96316fa 0x745598707030e)) (q (w 0x2ac29f41878f1a 0x82c11780ff0396 0x8fc26a87d30dd2 0x2acc0c3870700b2) (w 0x2ec6124187803a 0xd42b34bf981fe 0x146c0c54567877a 0x8fc26a881a8a37)))))))) (q (q (q (q (q (q (q (w 0x61c00e8ab31037 0x178c3c341878e0e 0x243c2148bb1087e 0x243e26a849112ca) (w 0x10043c3830108b5 0x243c1e183eb07e2 0x16bc09c813d0f06 0x8fc26a84ed133e)) (q (w 0x3114396877f0ed2 0xea2487c0591682 0x267e1c8835705da 0x14ac07880d710aa) (w 0x3fc0e580ab03e2 0xd941058653045e 0x13543b4890f0f16 0x1d5400e8ab3047e))) (q (q (w 0x2acc36b881b00b2 0x4242f6481b803a 0x2ec65e7822e921f 0x2d3c1174bcf92ca) (w 0x22f44ee83910986 0x2d045974b4f8f6e 0x1414275818b00b2 0x55c11f84d5165f)) (q (w 0x745598bcf0462 0xb1c54d8ada984b 0x82c3b287c50f7a 0x14fc48c8139027a) (w 0x2ec11f84c91776 0x135402c80ff0156 0x72c0ab851b02ae 0x8fc26a822f0462)))) (q (q (q (w 0x10c41df85a88a37 0x2a4421085770852 0x9ac136874d0396 0x2fe411782710016) (w 0x146c118816f1682 0x74559881b184a 0x159c6118526877f 0x55c11f87270eca)) (q (w 0x1ef254dc1cb00b2 0x1942b38611173e 0x5bc3bc85cd0e9a 0x130420f8aac8acf) (w 0xd943b845cd897e 0x122423d84ab17da 0x149c09c813d0b9a 0x156c54d85670416))) (q (q (w 0x146428e81cb0fd6 0x1640c5822f104e 0x146c1188157077e 0x2acc40d823f09aa) (w 0x2cba1dfcc25003a 0x13541df823102ae 0xefe00e8ab3047e 0x3fc26180ab133d)) (q (w 0x62c20c80590852 0x13ac48c823102ae 0x141426480d710aa 0x146636982c71052) (w 0x13ac0c580590d3d 0x1b84118850502ae 0x1b5461288810a32 0x8fc26a881b077e))))) (q (q (q (q (w 0x27721dfc01d1566 0x10a41c884151342 0xb1c24889651356 0xe4407886468a33) (w 0x1464381832113ba 0x1bd437f84c91232 0x2b2421c864c8a37 0x178c380451d92ca)) (q (w 0x149e26a84290862 0xe4423987fb071d 0x149c25f84c30912 0x218c2b985af11be) (w 0x1c0c190882909da 0x8fc26a851b0a3a 0xc8c00145678dea 0x2734260839113ba))) (q (q (w 0xb1c2ad80d70912 0x19bc37f88290ffa 0x173637886f50dda 0x16bc2448527097d) (w 0x8fc26a84ed0ffa 0x1fee48684aa8d3f 0x82c1b2869f0b99 0x1b2c37885670e0a)) (q (w 0x13540c383bf0052 0x61e00e8ab3047e 0x24f45ef8ae70265 0x175c099887c877f) (w 0x8c448a80fe8b9b 0x8fc26a850509d6 0x206e00e8ab3017a 0x2772413c1870e0e)))) (q (q (q (w 0xa4417c83a50a82 0x16458482f505e2 0x14f427589cd01fe 0x14141b2855b01ae) (w 0x209c28d87051052 0x8fc26a86ff058e 0x2f437c866f0052 0x61c40d86f10dea)) (q (w 0x24e2413c01d1566 0x16d4261842506fa 0x201c38081570a4e 0x132429c8bbb0b5e) (w 0x1bec11f84d509da 0x8541018139042a 0x4e4494818c8a4f 0x81c27585398406))) (q (q (w 0x8fc26a869f0a0a 0xd9438286f1017a 0x1bc405e85270e0a 0x206c01488270e0e) (w 0x61e00e8ab3030e 0x149e1c883a313f5 0x14b442088e31775 0xffa2dac23f0a0a)) (q (w 0x23c00143ff85fa 0xca619485168d3f 0x149c25689790751 0x13b447c88550b9e) (w 0x10cc4c1481b9052 0x209e0d387cc8867 0x2eaa471c13d1771 0x1902486cbfb04e2)))))) (q (q (q (q (q (w 0x1efa48ac8e312f2 0x184c3e38915121a 0x201c2ad89d50f1a 0x135441487670992) (w 0x243611f81a3034a 0x111e2328a51088d 0x111c1f888e30f7d 0x201c48683c31756)) (q (w 0x68c26a87670992 0x209c3bd86e9047e 0x24641c88ab6921b 0xb1c19084c913ba) (w 0x1dd43b087870f92 0x2ebc5a949838f82 0x267e43787270bfa 0x1e245c58bab0f05))) (q (q (w 0x1e924d0c3c30f0a 0x21bc3a0860b175e 0x106440e8b4e9537 0x156c4d082c7122a) (w 0x132448c88071052 0x2eac28a8770903b 0x14563b48777058e 0x25c420c8a2513b9)) (q (w 0x207436b86e5058e 0x2a6c28a84c91232 0xf0c0ab8983133e 0x13544868bcf0462) (w 0x6940d381a3047e 0x1c1a20cc01d1566 0x106401486f10ace 0x106600e8ab3030e)))) (q (q (q (w 0x135410583650959 0x159e1f887d30a2b 0x13b42e781a3088e 0x1dec11f882709aa) (w 0x30dc25f44478dd2 0x82c1b284ab0912 0x173c37187cb0eea 0x206a40ec4d509da)) (q (w 0x1354105890d86ca 0x18445d78a5e9307 0x8fc43789830e9a 0x25a41648804933f) (w 0x1b9c40d825184a2 0x1b3c36b86d31102 0x21540d186db0cd6 0x268611f84d51052))) (q (q (w 0x106c17a8c3d0ee1 0x4e40c08185027a 0xb1c11781cb1082 0x1da43a987730ef2) (w 0x246440e89a1133e 0x1414264855b0a5a 0x68c11f84d51052 0x2acc22381a5034e)) (q (w 0x260c3834181803a 0xa436587010e0a 0x68c11f84190302 0x745598187034e) (w 0x61614a83e48303 0xfc423284350d4d 0x266a20cc1a311c6 0x68c20c89d513e6))))) (q (q (q (q (w 0x132440388270ece 0x1dec374823f09aa 0x1fcc21a867a8833 0x1ef2223c3bd16de) (w 0x2c523f9c8e30a2a 0x1f4c58682ef06ca 0x1fcc1f8846905ee 0x215406b855b0346)) (q (w 0x201c27685cf1052 0x1fce26a823f0992 0x184421984470519 0x27541f884030a2a) (w 0x223c2d58612888f 0x68c2ef83bd088e 0x111e26a84ed0b9e 0xe5440ec2911005))) (q (q (w 0xd9447783a914b2 0x1d3c3e987d10416 0x11a417b86a50f66 0x68c3f984470ace) (w 0x20a442a80d7034a 0x8fc26a84ed0b9e 0x1e343b386e90ef6 0x2acc0c38419104e)) (q (w 0x178220cc181003a 0xb8c61c44478176 0xadc2b3c4c30082 0x178656e8c190862) (w 0x10660c08c050831 0x1bbc3808c2d0e0d 0x68c0c084190df6 0x745598187034e)))) (q (q (q (w 0xe4407886648303 0x1f1c3e8832113ba 0x1dec26a878d0ece 0x60411f870712be) (w 0x63a20cc01d1566 0x27cc43e418f80b2 0x1fce0d189d5017a 0x30a425b834701c1)) (q (w 0x1c1a420c21506f6 0x61c41384190fe6 0x10660c0801d1566 0x13e40eb80650b51) (w 0x1c04496822f01fe 0x247a3f9c0bd034e 0x1cbc3008baf115a 0x271c4ee482793aa))) (q (q (w 0x247e30785fd0642 0x1c9c2cb83e90fad 0x2104005826b0022 0x4e4413891f115a) (w 0x235410082030396 0xf0c4ea82151536 0x267e5d7887c904f 0x68c4ea872f0c02)) (q (w 0x182c474891e938f 0x13e42f28172923f 0x209c4e3891f0462 0x237c05e81a50346) (w 0x209e11f84d510c6 0x2f4395899f0bfd 0x68c4af882713aa 0x21541284827834a))))))) (q (q (q (q (q (q (w 0x1c1441483651036 0x1be437886f50a36 0x209c014866f0dda 0x10643f981a3047e) (w 0x135455981870302 0x1fcc4ea85e1003a 0x7455981810832 0x29da0c0c1870346)) (q (w 0x61e56b800f0c9a 0x1e2a128c76f0cc5 0x1d9220cc6d70416 0x1f5a28dc6d30416) (w 0x4c1eb813d1136 0x193433d800f0012 0x1dbe522899b030e 0xc0427681470535))) (q (q (w 0x2f5c0228988828f 0xc6c01347d78106 0x137427185430a96 0xc2c18387f387e6) (w 0x21542e783a90a2a 0x20a4276852701ae 0xd9429b84d50eaa 0xd244ee45378416)) (q (w 0xb0460e48279626 0xe741678802923f 0x2a8c3e8849301e2 0xd8c1ae84b30912) (w 0x1ecc352829b06b6 0xfc43b3878d0e9e 0x1d9c180845b13ca 0x13b443185af11be)))) (q (q (q (w 0x884014823f09aa 0x1ba400e8ab30302 0x2ecc02e801a873b 0x1a9411f84d50c26) (w 0x294076401b8f66 0x266e0de898996aa 0x42400d499f91a2 0x267c353401b8c26)) (q (w 0x266c353499f8ea2 0x1d9c3a887cd0036 0x7455980c70f6a 0xbf4400439d873a) (w 0x242be499b86c6 0x27544c4457d801e 0x1f3400d86a71313 0x135406387670cda))) (q (q (w 0x6041108029047e 0x2acc1ce81a70346 0x20121cec665003a 0x26fa1fcc29b07f2) (w 0x1aa4277c4ef027a 0x8943d986a50dd2 0x14b4414885507fe 0x1ecc3a783f90a0a)) (q (w 0x16ac54f46a98d4a 0x3d60de8a3501ea 0x20160e7832108f1 0x1a4c3df80f50d4d) (w 0x1aa41c883950726 0x14541f883f90f9a 0x1e3400d87d306ca 0x1a943da87b30e9e))))) (q (q (q (q (w 0x13b42e780c70dd2 0xa41ce87670cda 0x8fc26a81810442 0x6e332801d1566) (w 0x171c1ae848f1545 0x27f409889690ec6 0x237c2508207049a 0x1d6433e84d510c6)) (q (w 0x1d8a07ac75b0e4e 0x25941cec4891546 0x11641f884290966 0x123e1ad83a708b6) (w 0x19fc09d808d11d9 0x1640308065031a 0x1aa63ac867d0e4a 0xbdc35487d70385))) (q (q (w 0x4242fe848f0752 0x20a442a80f5104a 0x16bc28284eb0a7a 0x135443188df09da) (w 0x1d6c3938755047e 0x122455141c38ec2 0x26ac1ce84c0891f 0x2d4c0de85fc873b)) (q (w 0x70c1298b830212 0xe44282853d01ea 0x237c3aa839d0b4e 0x1c9c11f84d510c6) (w 0x3d6369864f0eb6 0x1e240e7891b08dd 0x10a425f89650912 0x51c2f18b47040e)))) (q (q (q (w 0x13b42d785050a5a 0x8fc26a886311be 0x13a44cd84f08387 0x135412684e312d2) (w 0x1aa60de898889e3 0x94c08486010ede 0x14f40e1878709e2 0x1354110866d0a0a)) (q (w 0x1cb4342877f047e 0x10fc3b741c38f02 0x10a42f187870faf 0x1e040e183910986) (w 0x8fc26a84ed0b5e 0x1e9c3a184f08387 0x135410381470d32 0x2eec11181ee9237))) (q (q (w 0x10b24c4c5050a5a 0x2d1c22d83cb06c6 0x8fc26a83010bc6 0x14042798054937f) (w 0x4f44df87a700ab 0x94c08489890242 0x141429e84a11236 0x8fc26a84ed0b5e)) (q (w 0x125c50b8c2889e7 0x25a41ad84b70ede 0x1354103824d11a2 0x10e43b74501847e) (w 0x1e7c5b4832b0f46 0xf141e383cb0c0a 0x424090813d00aa 0x13cc28082531312)))))) (q (q (q (q (q (w 0x132448c85050a7a 0x8fc26a82210cda 0xf1621887c28657 0x2a8c2c585e30f92) (w 0x130426184890852 0x70c19583911356 0x132448c84ed0b5e 0x8fc26a886311be)) (q (w 0x94c08480548387 0x1354282853d09e2 0x123c330432b847e 0xcaa247c9ab0982) (w 0x18fc325848f0722 0x237c0e186530cae 0x70e11f84d510c6 0x81c28081470dc5))) (q (q (w 0x27d20a3c23f09aa 0x12243728b6f12e2 0x12fc4b286e1142e 0x2d1c2148827148a) (w 0x20a42ad83010bc6 0x218c46f84ed0b5e 0x2912195c23f09aa 0x17cc19586e30d52)) (q (w 0x14f40a382530212 0x51e11f84d50a0a 0x162c2f18ba90dc1 0x51a195c4d50852) (w 0x191419584c30722 0x3d433681c30dae 0x13b42d781810442 0x2acc11f84c91232)))) (q (q (q (w 0x193a07ac4d5003a 0x1d841ce8b830b4e 0x1d54393875b0da6 0x51e26a886311be) (w 0x1a643d387431005 0x70c3eb84668387 0xd7417b82f91792 0x25a4274899b06b6)) (q (w 0x68c11f84d5049e 0x125c5aa439d834e 0x18043c3876f0b02 0x14643e0448f8f02) (w 0x51a279c7c90a3a 0x8fc0d181a7073a 0x162c1e284f2873b 0x130c24484291546))) (q (q (w 0xe741c889ab0982 0x218c46f84c91232 0x51c110866d091e 0x8fc0d181a7034a) (w 0x2e14371439d89aa 0x123c1ce832b0dba 0x69c0d281470cda 0x16bc48c80f50346)) (q (w 0x8fc26a84ed0992 0x604110801d1566 0x6c0c082210052 0x262429b84ee81eb) (w 0x23e429383a9054e 0x1454414885506ca 0x135411f84ed0b9e 0x69c4c18760828f))))) (q (q (q (q (w 0x1d9428d81470346 0x1c9433e87590da6 0x24043de4147847e 0x1f3c5b785750766) (w 0x209c1cd8aa30f8a 0x1e2c33184890722 0x10a41b284bf0986 0x156c18085e3168e)) (q (w 0x201c27685af1052 0x135443188df0992 0xffc4e0439d847e 0x2f344c48527027a) (w 0x1a143c584190a2a 0x173c41488550efe 0xf1626a823f09da 0x1d2c3d786a109e1))) (q (q (w 0xf3444a43ff8416 0x2624084812100aa 0x141429e83ff04a6 0x8fc26a84ed0b9e) (w 0x82c1b284aa80ab 0x1224214858b1636 0xffe26a84c10986 0xf141ff839100a9)) (q (w 0x246427685cf073a 0x8fc0a384d50992 0x129c4e983a880ab 0x130c37184890722) (w 0x1b9c1958b47097e 0x215402a86d71102 0x13b42e785af1052 0x135411f84c91232)))) (q (q (q (w 0x260c3c34055828e 0x1a84401432b8f16 0xd7417c874b0f5e 0x25a4274899b06ca) (w 0xe7611f84d5049e 0x173c19583ff0722 0x8fc264891909da 0xcae0d381a309aa)) (q (w 0x69c19589a10dc5 0x13540a3866d00aa 0x6c07a8221047e 0x884014801d1566) (w 0x2f429c401b8302 0x1414275821500ab 0x267c30940f5847e 0x69c0d286650f9a))) (q (q (w 0x2acc26a821501ea 0x116a07ac01b003a 0x1520a3c30107f2 0x184a02ac50509d6) (w 0x1a9c08483f1184e 0x1541038253095a 0x1f4c1b281470f9a 0x1d3c3c687670f8e)) (q (w 0x16bc29e86a50f66 0x141416d84ed0b9e 0x15605e823f09aa 0x266c1ca83930a95) (w 0x1e343b384e3073a 0x93c35287b30e9e 0x3d402a823f09aa 0x884014801d1566))))))))) (q (q (q (q (q (q (q (q (w 0x12b202ac01b0302 0x93418583070fe6 0x35c1b289690752 0x13b42e7882910aa) (w 0x205c25340f589aa 0xe541c984c10912 0x173c1b280f50722 0x3d626a823f09da)) (q (w 0x51e4c983730081 0x8fc113818f01fd 0x13ac10a82030272 0x63e05e823f0a0a) (w 0x306426182f714f9 0x13540c743078862 0x12ac1268968831f 0x130c24483910617))) (q (q (w 0x1d8421884bf0657 0x1d943af836501ea 0x1d54392867d0eb2 0x135411f84ed0b9e) (w 0x1e1c1b28b4681eb 0x26d410243738f16 0xa7423d857501fe 0x12fc261839b16de)) (q (w 0x10a43a686630f8a 0x13545a385e306ca 0x2eea1e2c0bd047e 0x2f41018139044e) (w 0x61c2448a3087f3 0xd941fc82070ffa 0xb6c3e587a90f82 0xcaa1fcc0bd0a0a)))) (q (q (q (w 0xd943d28581087e 0x8fc27685cf0f8a 0x11d43e7432b89aa 0xecc24481cb08f6) (w 0x4240de861087ff 0x8041038253030e 0x169c5b783fb07fe 0x13543a686630736)) (q (w 0xffe1ea8431017a 0xe441ff83650615 0x10c425f84c30912 0x3d41e283f90656) (w 0x141429e80bd05b6 0x237c27685cf0b5e 0x3d611f84d510c6 0x1d841b2824b1035))) (q (q (w 0x68c26a823f0eca 0x93c619430b834e 0x8fc3e5836509aa 0x162c3e2432b834e) (w 0x130c214890d0f16 0x92c1ce83070722 0x8fc2648919049e 0xc2c19581a309aa)) (q (w 0x6c02a818f01ea 0x884014801d1566 0x304c240401b8302 0xd0c55c405588fe) (w 0x3d625f84c307f6 0x9c4008826d0afd 0x69c61f87968303 0x1ae40c7c1a50c06))))) (q (q (q (q (w 0x1ce425e424b8346 0x162c20d84290766 0x1df43ab8b9502b2 0x6c1254307892a) (w 0x10c42c587948497 0xdec259430b8852 0x1e5422b843707e2 0x10a4185858b0f2e)) (q (w 0x1e445518489097e 0x152195c6b90e66 0xe7624889010766 0x56418382a10835) (w 0x1e4c6088795172a 0xcac3cc8491073a 0x16bc403891911be 0x1dac27684c910c6))) (q (q (w 0x1df411086b90eae 0xca40c442a18db2 0xc1e5ca8159076a 0x10c4194c9db16dd) (w 0x4f418387950657 0x1e6435c87930782 0xfe62008a42878b 0x81c4dd813910d9)) (q (w 0x212c2e1852d17b2 0xecc1e188050862 0x1e641e2840107f2 0x1df43b587330f22) (w 0xbdc4e4800e878b 0xb0416f82ef059a 0x26043ca8603084a 0xc2c0ab815900ba)))) (q (q (q (w 0x156c2ce8189031a 0x16542c9858d09d6 0x1e4414a813d073a 0x1b6411087570efa) (w 0x10f42908992873b 0x1e4c20088ff06f6 0x1e5c1e28491073a 0x1ccc3c882a109a6)) (q (w 0xa8636c876b0d72 0x62c11184e109bd 0x142427f810b00ba 0x2f3427589890276) (w 0x22bc3cd88850a0a 0x1e3c06386d90542 0x1dac5a887310d12 0x92c00d86b90eae))) (q (q (w 0x1ccc61789028217 0xedc24584728543 0xbfc17d85070a92 0x2d8422c850909ba) (w 0x2bc4214830b0f2e 0x1a243c787990642 0xbee3cd86b90e62 0xa541d98b671059)) (q (w 0x15d41cd879316de 0x1d5c39984bf0986 0xbfc21c890285ff 0x1e5432a82a105f6) (w 0x16bc403891911be 0x13b4264886305b6 0x1ae43ab876b0a0a 0xa8605e877d0442)))))) (q (q (q (q (q (w 0xf0c18383f90f25 0x1e6435c87330f2a 0xb6c1e089da85b7 0x169c4cc42db887a) (w 0xb6c43089810b2e 0x4e4140843d028e 0x8543cb82031082 0x2f415088af09a6)) (q (w 0x1e4400e824b0216 0x1e7400d8b510e66 0x68c0c7410b8036 0x1df45ee8902828f) (w 0x2b620c7c76b0eae 0x63c3ce424b8f22 0x11e40ab8904831f 0x163427588f30312))) (q (q (w 0xc841da89010b2a 0x20e451e42a1827a 0x1e64248847f0cf2 0x1dac3c985d90542) (w 0x12fa150c7950efa 0xfe41e184911072 0x1d5c35c87330542 0x134c0a387970496)) (q (w 0x1ae45a8818f12b2 0x6c36c810b0dee 0xe442d984a8828f 0xc8444789dd07e2) (w 0x1dac39987990786 0x240a0c7c7950eae 0xbc2125c7390aa6 0x10540c18429145a)))) (q (q (q (w 0x63c12583b30836 0x1ccc3c888ad051a 0x13b42e788290ab6 0x1d5c3ca84c91232) (w 0x1e4c3ce81a30b56 0x13242ad8807122a 0x1df43ca8b951052 0x1e5c0d1876b0eae)) (q (w 0x63e0d28603034e 0x1ccc3c8843101e9 0x180c0c7879d0866 0x68c0d381a50f2e) (w 0x10a441040f58f36 0xf0c20d841502ae 0x2fb459e418f8766 0x1e545ca818f15b6))) (q (q (w 0x4e409e87930f3a 0x1e6c26489190b6a 0x1b64457888501ea 0xa0416e840a831f) (w 0x622125cb6f0842 0x92a150c4eb0a5e 0xecc3f287970862 0xa842ca890111c6)) (q (w 0x1e443c9813d0f3a 0x92e07a876b0eae 0xfaa0e9c73303a5 0x1e5c22b83f11436) (w 0x4e40e984290862 0x1e6c27685af0b6a 0x1ae436c824b01ea 0x22140c7879d0dee))))) (q (q (q (q (w 0x2d4400e8147115e 0x6c08586f70d72 0xa541da88f681eb 0x51c1df8792828f) (w 0x1d5c39987910f2a 0x80c09c81cb11aa 0x8040ec87990642 0x1df437b80bd042a)) (q (w 0x294443e418f8ed6 0x17340b7804f084a 0x23540c780ff0062 0x1bdc3998791042a) (w 0x2f9c3ce4031817a 0x42c07a80310dee 0x2a4200dc01b003a 0x2b541478059167a))) (q (q (w 0x137a00ec2c70fb2 0x1c5460a403181d2 0xbe42a040f58ce6 0x6e00d80f48217) (w 0xeec19180b51345 0x201c1a883571202 0x107441484c901ae 0x119c0de85f681eb)) (q (w 0x200a0c7c2f70606 0x28444f441d38546 0xa8609c8b048497 0xf0216dc0bd01fd) (w 0x10fc0c742fb92ca 0x2b5a0c7c3010e3a 0x22dc3b242ff82ee 0x280400d43079782)))) (q (q (q (w 0xe7609e87ee8617 0x245c51586911829 0x21d41b284ed0b9e 0x2dc43ae43bf90c6) (w 0x13941df86f10da6 0x68c48a43bf90c6 0x56409e87c91776 0x1eec3b187c30892)) (q (w 0x12b41df87030dca 0x173c00f830706ca 0x216c431893709da 0x2e2c3c143078992) (w 0x1b5c00f87890f0a 0x2bc2183c3070eaa 0x13945b843bf8c86 0x1b643cc87930dee))) (q (q (w 0x1c12183c30710c6 0x1ebc3e287cf0bb6 0x179448143c58e96 0x23241e284cd07f3) (w 0xc1c45888ab119e 0xc2c1038217077e 0xefe023801b048e 0x139409e88e903dd)) (q (w 0x85c123830710c6 0x6c023830b040e 0xefc3df83bf0dd2 0x2db45178664860f) (w 0xc1e00d83bf060e 0x12fc12d817b0f49 0x45400f8aa30912 0x218c46f86e10dfe))))))) (q (q (q (q (q (q (w 0x29424d43bf8f0a 0xba410b84c101de 0x248c2c543c5822a 0x27741c883c50c8e) (w 0x11c00d801f0642 0x26ea1ffc5630b3a 0x81c15984198272 0x193c1e282e90b4e)) (q (w 0xffc378875b0e4e 0x6c1df83070786 0x19121ffc86309ca 0x25c44ee8391078a) (w 0x6c1df83ff0da6 0x2ac5f680fe877f 0x81c4dd846f0272 0xf0c08a8a010dea))) (q (q (w 0xc1c1e2c86309ca 0xefc36b83bf0036 0x10bc2a38530877f 0x1c1c00e858b0472) (w 0x167402389dd072a 0xc84264885b0ac6 0x91c08a877b0ece 0xc1c1e187c70036)) (q (w 0xf1400d4239877e 0x8e436b83070472 0x22342f28a4a8473 0x45412d8259042e) (w 0xbfa1dfc2390036 0x96c01d823107a2 0x6c33283ff8236 0xc1c1e18239077e)))) (q (q (q (w 0xd944e680308473 0x743e482330f9e 0x1d1c00d8115003e 0xf0c16387030d3a) (w 0x132442d886310ea 0xb1c20d83b90b0e 0x1f0c023870302b2 0x1f441eb85630b3a)) (q (w 0x8e43b183070f12 0x741ff8660803b 0xc1c1e1801b0472 0x85c578879c803b) (w 0x162c214865512ee 0xc1c00d86f7078a 0x1e542b1859d0eae 0x743cc86d9008e))) (q (q (w 0x8e41ff86548473 0xc1c1e1801b003a 0x1f0411987c4803b 0x179452f42398f8e) (w 0x133412c8217119e 0x92a1dfc01b022a 0xf5c3a88b6d114a 0x197a125c3bf09a2)) (q (w 0x92a1dfc6630466 0x92e00e83070786 0x233a183c2171789 0x92c3ce830707f2) (w 0x267200ec01d0036 0x8cc448886106fa 0xd9407a424b842e 0x1a543e28785052a))))) (q (q (q (q (w 0x1b843af87b70e7e 0x19ec0098bf481eb 0x96c1ea81bb060f 0x1ff21bec11500aa) (w 0x23f45dd43c586ca 0x96c0d183c51782 0x11c10380550912 0x3d412c85d90496)) (q (w 0x92c0238115003e 0x297a07ac01b003a 0x46c1fcc25b0376 0x3d426688cf0cc6) (w 0x3d600e801b0496 0x92e12d81bb0c99 0xf121bec11506fa 0xdf400e43ff8912))) (q (q (w 0x4544ff437d8036 0x1c140ac87c4885f 0x122409c83c51776 0x81c4cb8055081a) (w 0x11c21781151402 0x1d9441383728867 0x12641d483650f8a 0x219c0dc81a30722)) (q (w 0x216c219864d04b6 0x10bc27684c90af2 0x6c08a801f06fa 0xfe207ac0f5003a) (w 0x27fc46743738466 0x46c1df437386e6 0x3d426884cd06e6 0x2bb444640f58036)))) (q (q (q (w 0x21ac2a9437384b6 0x4541b9437d887e 0x19ea07ac01b01ea 0x2bec02a83bf87aa) (w 0x1bc5a043f98c9a 0x6a037c007001a 0x13443e6443393fe 0xc9c19b8a56886f)) (q (w 0x30c219bc1df0906 0x1bc19b849f068e 0x199412d83f90372 0x3d4219801d0036) (w 0x1bc441a875e87f3 0x1c040ac87c08867 0xf6c1f687b6887b 0x116422d841307e2))) (q (q (w 0xbc4179828f087a 0x634219818b0272 0x13242d784eb10b6 0xfe20c5c4ed0a0a) (w 0xc1a1edc01b022a 0x3d435343078c9a 0xf6c00d825b15da 0x3d600d80f5141a)) (q (w 0xf6e12d81bb1205 0x259402e88cf0315 0x6e40bd860314ea 0x1d5c12d81a31206) (w 0xf6c3ce8797149a 0x74023801b149a 0xdcc00d401d81ea 0x6c07a8a4d003a)))))) (q (q (q (q (q (w 0x4dc0098aea803b 0x62e08a855881eb 0x130a00ec01b003a 0x2eb435543db97e2) (w 0x454209cae907f3 0x7401e8a008867 0x92c194401d8036 0xfec5ab424b8862)) (q (w 0xf3c3268a831832 0x92c194811f04aa 0x3da08fc1810862 0x3de326818707a6) (w 0xc2c08f8a0d04b5 0x1a9a0c0c01b003a 0x47c0c0824b8376 0x47e00d801d0616))) (q (q (w 0x6a0c0c3650cc5 0x26343de432995c2 0xf141de87650f96 0x132442d8489053a) (w 0x112602e8612878b 0x20143b1448f85e2 0x123e24786d30eaa 0x123c37884510be9)) (q (w 0x237c1e284bf066e 0xecc264886310b6 0x35407f43378932 0x1e7206ac04f01da) (w 0x3541668a17066e 0x10cc023820700de 0x7c12a811f119e 0x307416081b9042e)))) (q (q (q (w 0x3dc0bd81770846 0x74194801b0616 0x12fc16f891080df 0x3074037866510ce) (w 0x95400e80f702f6 0x1be00d830b0652 0x3560c3864d10e1 0x193453b887115ad)) (q (w 0x1bc4f9888c823f 0x6e00d818b003a 0x297a00ec3b516d1 0x1302037c44507fe) (w 0x41c38e4187896a 0x24343418b8c6e 0x15f2185c013001e 0x47453443298f52))) (q (q (w 0xc2e3c0830a866f 0xcdc21f81bb120d 0x12641ed43c5942e 0x10ce1e283ff82f6) (w 0x15e02b84f50a11 0x6ec2f2850f0985 0x2f0a228c43f0b02 0x10cc12d448f8372)) (q (w 0xec2219c48f0222 0x11465bf84510932 0x84c22f83ff1405 0xffe247843308a2) (w 0x3d452f820711f1 0xe4419488730466 0xd9c1d883ad0602 0x1ffc1ff8b0f110e))))) (q (q (q (q (w 0x1d92219c17f0036 0x81c109817b0ff6 0x193c08882e904b6 0x2e241ff857b0fd6) (w 0x5fc00d843316a6 0x1fdc411870487ff 0x5dc25f8489053a 0xf1412d849902f6)) (q (w 0x10ce24780850222 0x2f9c228c0850c8d 0x81c1098b7f0866 0x191a219c17f0036) (w 0x21421982e91492 0x10cc4458ae48867 0x17fa1ffc3ff010a 0x219a219c629020a))) (q (q (w 0x117e0e28499130a 0x41424ac6071555 0x1ffc22f83c5161e 0x5fc00d821316fe) (w 0x1ba22fc10104b6 0x6e40df85d101ee 0x84c103817f08be 0x2f9c1ff810104b6)) (q (w 0x4142f6406f8426 0x123c2d640f78c2a 0x1bc07bc28901ee 0x9641ff817f0036) (w 0x17d2037c3ff0202 0x2b9430f8337020a 0x96407b821317ce 0xffc080806f010a)))) (q (q (q (w 0x2002037c17f0036 0xd9c3868af3031e 0x1c3c0bf801b0c42 0x125c05340f780de) (w 0x3c41c88070837f 0xd9c3868af3031e 0x3dc32481010e1e 0x1bc0bf801b0c42)) (q (w 0x1c7c24487e881ef 0x8c40e581d91092 0xec42bc85bb045e 0x1c443868b2b031e) (w 0x1c3c00d862106ce 0x6fc076418f8fe2 0x8c459581d71092 0x4043248be7045e))) (q (q (w 0x3dc3f8801b031e 0x1a9a037c17f00de 0xec41818613066e 0xddc3e940f78ffe) (w 0x2ecc1d8418f8c7a 0x18f41b3877a837f 0x63e0c781be87ff 0x1d9a0dfc11112a9)) (q (w 0x5fc00d8b7f01ee 0x18ca07bc665037e 0x5643e341bf86ce 0x184c082863c88bf) (w 0x6c353848f0937 0x16b207bc0f702fe 0x21438344a78cb2 0x2cc207bc0f7097b)))))))) (q (q (q (q (q (q (w 0x3dc35386650222 0x3c41a280a681ef 0x3dc39140a781da 0x2a9433d406f80de) (w 0x4740dc825e81ef 0x97e33d889a823b 0x1c1a1a2c3011001 0x264077445f88be)) (q (w 0x15e41818ace89bb 0x4dc00487de89bf 0x13b447244e1801e 0x111622e844489df) (w 0x189a22ec3f309dd 0x5ec0e244f18602 0x179c2af8b74838b 0x18dc1b3877489e7))) (q (q (w 0x13fe5c6877289eb 0x140630f83670de5 0x143e32f829b0c9d 0x12a28cc24700dd) (w 0x12e04080870572 0xae6308805d0ec9 0x2af203dc02d00f5 0x21441a451d817a)) (q (w 0x14c62698bf28a4f 0x179229bc10d1681 0x134c41245398466 0x15662658b628a8f) (w 0x23322afc23f11b9 0xf24216457593aa 0x15ee09a8920885b 0xdba2bec24515ed)))) (q (q (q (w 0x9142a6436f8796 0x15362688a528797 0x7322c5c23d1799 0x4d422041cd824a) (w 0x163609a8b548883 0xe122cbc13517f9 0x2142374385922e 0x151e11f854688df)) (q (w 0xa2a164c4cd0591 0x133c2c5428b89a2 0x16360de858c8b17 0xbc20a7c245029d) (w 0xa0c5ae45ad8606 0x16ee0618afe8b6b 0x98c3a38a590e51 0x17360bc8ad68b87))) (q (q (w 0x17462fa81050c3d 0x96a0b9c17702e5 0x9bc23f45e3838a 0x181e14a87828c0b) (w 0x1ca2321c35714aa 0x4a456d4653928a 0x4dc004800f0026 0x19661b2877a8caf)) (q (w 0x19b637983650ded 0x1e72342cc030091 0xed43e346598cb2 0xf4c33d84808d53) (w 0x1bce51884bf0c9a 0x221c52f83651205 0x1dd41b287968e2b 0x19b438247398f96))))) (q (q (q (q (w 0x1dbe0ae8ad68cdb 0x19923c0c06317d1 0x4142fb40ed81da 0x2bf40848b268f47) (w 0x1bac083861e8faf 0x1c7411f86c28fbf 0x1fc61808b128fd3 0x2c820a9c153143d)) (q (w 0x58c3f647f38022 0x75c09547f78462 0x18823fdc231045e 0x1cac3fd47ff8f46) (w 0x8ae0b5822a902f 0x157a40dc2950ec5 0x11e234dc23f0d36 0x29ea410c125024e))) (q (q (w 0xc84615482582ae 0x109c136812c904f 0x8ae115816b046a 0x29541ab881b0f75) (w 0x74e0e98a589037 0x1fea416c20f1281 0x2c4438648359186 0x1bac00e871e9083)) (q (w 0x17aa00ec71b0e32 0x902435c109020e 0x1c6c386886d876a 0x1922438c71f0e22) (w 0x1dbc0d04873921e 0xf441e984628edf 0x17cc29886e2911b 0x5454348958da6)))) (q (q (q (w 0x2dba452c27104de 0x23ec36648ab8862 0xb2e16f82ca9163 0x1d5c38681090bf9) (w 0x18040848710916f 0x2336084860a9193 0x18d246aca930e21 0x1e5246ec71b020e)) (q (w 0x137c1d748cd919a 0x180a26fc30300ba 0x21ae435862d0206 0x1a32472c1bd0615) (w 0x1a3616f8c1d05c6 0x23a63aa83010f0d 0x23de08d887b0c99 0x23e61e783d10075))) (q (q (w 0x12fa46ec8dd0f29 0x6dc2d548fb97aa 0x153e140854e91fb 0x240626884d50e39) (w 0x1ffe43587ff0e25 0x1d922d0c1590b41 0x297a482c757099a 0x1e52486c903099a)) (q (w 0x1aac0ac8c35099a 0x21bc2d3490f8442 0x182409e85f29223 0x246e0ae867a922b) (w 0x296a490c22f0462 0x53453648c39186 0xb1c18087c09247 0x4aa4a0c2f505e6)))))) (q (q (q (w 0x10dc3ce494582d2 0x97e326825e886f 0x15561638555071d 0x13443e482330fa1) (w 0x1816138860492ab 0x25de1638bcb0ee5 0x5f2216c42d08b5 0xdd42a5498182ba)) (q (w 0x444330498386e2 0x2b6c0b083c2930b 0x26260d789230336 0xce24cbc99d0971) (w 0xce625c84b7080e 0x25ca4ccc49711fd 0x157a4cdc99302f6 0x10d4155499d946e))) (q (q (w 0x14f42758b08933f 0x268e46b80de9343 0x1c6266836500e1 0x26d605d80b70b09) (w 0x26fe0428ae90e05 0x228a4e3c06b14dd 0xcfc4f048a38602 0x13344aa87ce93a7)) (w 0x12ab 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,297269463525507078),(4,15302230151),(7,15302230155),(9,15302230163),(11,657604719695413264),(13,1425561),(14,7342831510231565632045059540516911),(15,12483739734),(17,827042477460455760500823244872),(19,846849518089030855946956030024),(20,12886425686),(21,127242025229758921382625287),(24,14942272563558670942214),(25,136903225057464),(26,127008760782983),(29,1044962122311057582),(30,12416393279),(32,9335115476167445512386),(35,11677450286),(37,6493974573458757107846),(38,96768768655499),(42,1099011914909302966),(43,6711509026),(55,824229107063062575),(56,4464548965584940433470),(61,14026924169),(66,516155),(74,64640729236572871077548868048787881999),(75,65289816507427531120648328),(79,116009685147786),(83,87971467559058),(92,886401340035455313957731221538),(98,100065759912075),(104,84122707042446),(106,1925292),(107,3514711),(109,125356876357771),(118,16912744596),(121,1085497268072161446),(122,125356675096748),(123,101167083651192),(133,16617317566374386972368890594213511174),(140,38690090848697359413002288),(142,869295894763380881),(143,15771992202),(148,873790146729820294),(149,873792345753075846),(150,873796743799586950),(151,124804368777350),(152,26911473698),(153,873793445264703622),(155,1597612),(161,1324087980348203014),(162,1324114368627269638),(163,284758551601733291994249576486),(167,255041945181199821217651351566),(168,100067236438150),(169,69520134534379144305860742),(170,126456052375686),(173,2435231451799701569542),(179,1058442681200779430),(184,837765199746654346),(185,1053939631262097546),(186,614091105974070521880817033383),(192,1116978476005138519),(194,13208332681419566997542),(195,1139547611298463896),(197,8855301930079440609313),(199,871585959133813122043715788832),(204,792729753094504463),(223,8486186877131357364311),(225,1080925488857841736),(226,1080994214576504976),(230,3689646084756601200646),(233,465525387628749518235464580135478538813474),(234,1751962931102638098),(239,102266796662930),(240,133053390700723),(241,133053122240658),(242,133053390676114),(243,1139547611231772845),(253,1085473075192258624),(277,71032730672954528108724358),(281,139104932995265),(283,6711361570),(284,1053948423730757738),(285,128103306305670),(288,13355924648408021327914),(289,1121528811319910573),(293,138554639917233),(296,1116992773615525945),(302,1121502421899804825),(303,1139547611231715500),(316,14794739153262386675778),(324,16980418716),(325,34155991763780352463994912),(332,316949224343182217754622492704),(333,4169401060405654708286),(334,136355885498604),(335,977396031527518352),(336,127008760193063),(338,108816532174566936611143718),(341,1121528814205984944),(342,13577312604388730871887),(345,127008761258150),(346,1544798451580682290),(348,1116971880478531599),(350,55616491349509745386061958),(356,12987052816778052313120),(357,15705284811),(358,13691871370),(361,1504253408134668358),(365,100616052613262),(368,9298240006267967250602),(372,12953518237),(373,136904768684089),(381,1139547610761969891),(383,15302271147),(387,16309321900),(389,1409114),(399,8296332496021207130562548075782162),(403,14228807826),(404,16107536496),(405,139104396075234),(406,13726043988680449474610),(408,113652751997893262736949304),(411,106114483200145),(412,616566985757439349450776002744),(418,38689795628726339617931296),(439,61579966644258),(441,12953542816),(445,9187505488733100589209),(446,1139543208688459920),(449,16644776088),(450,62476312249936261170533370821792563266),(459,30226576990133590396829762),(462,108203104088588605979025455),(475,194620672491619),(476,194621209362531),(477,194621209395299),(479,16443138220),(480,16242229475),(481,16242262243),(482,1139543209829310621),(485,31435871654542306642878486),(492,4722848421910810181674),(493,106394807241508551721091104),(508,102266796621887),(509,132506990485680),(510,1621361843598311496),(511,138548666441817),(516,38689795484596856347287584),(517,74962293209726508034818248),(518,1117024664487215270),(521,100067236380735),(524,11437733490063571353655),(526,316947410474810426097557692478),(534,7464243683065815785373643538038818),(535,16711688345),(537,684626314707779617),(539,16913399937),(541,1058458625931321514),(542,8855491099955487432747),(544,75264524556531677361733805),(546,1139544862251368625),(547,87971199066247),(548,1134986276236550159),(552,12483526719),(553,2596448044912654345107853088849952),(558,38690090848697359949873208),(559,1135035761440448555),(560,38689426653311919024750614),(567,11437499272096421175318),(578,131954348851312),(582,204517015437396),(583,12953428113),(586,11543904272),(588,131951059804241),(589,1134990678645547041),(590,138554908754132),(591,138555110105300),(595,1409180),(599,76473745654662473696542925),(602,1121530462466408600),(606,16912957503),(612,28455206974),(619,1751936541212688390),(620,8633913992245169733770),(621,91277699689437103546294314),(622,990890335050899603),(623,316941969902739739749866799121),(624,15302230183),(625,27448344610),(626,3449143),(627,2596428235151315392007591835336736),(628,4722803382616404246560),(629,3547439),(630,27717009470),(631,4722911475605067776056),(632,684609272277508120),(633,8929260061856649109678),(634,1080947480969617497),(635,3514641),(636,84122707042443),(637,1914087023149891622),(638,3350811),(639,128653061865561),(640,837753100084912186),(641,12064621030353373036610),(642,28992077886),(643,3187043),(644,27112800290),(645,12550791341),(646,3186983),(647,8855139770254943256638),(648,3350823),(649,8929021365024385925136),(650,113643491624268673533354039),(652,869295341987176495),(653,1116992768381034553),(654,100615448510488),(655,26599578134329822517215302),(656,626472924513747514806054297794),(657,12953296953),(659,11142315338119512449038),(662,3547447),(663,1531947),(664,13577312602188029632529),(665,569511057688933808552142848134),(667,86321931640974),(668,1139543762806513837),(670,3547457),(671,4722645736836559159318),(672,247615514129579597174357114886),(673,3187015),(674,139104597450987),(675,11806425149669892284448),(676,14942313105852063088706),(677,15052993570294320398402),(678,34155991763778151360233489),(679,14832705692),(680,2596433184796295188168745448374294),(681,139104395952301),(682,32342160285473544417697806),(684,13577348635934797389872),(685,3514703),(687,96718788228417968880746513),(689,27918336062),(691,9335115480017011351752),(693,3383643),(694,3416411),(697,3514715),(698,1117025214578606256),(699,1035908187906162790),(701,9335174030108420169901),(702,4722830383871055749134),(703,8670987639222433071242),(704,139104597450925),(706,1089951383434608754),(708,27717009467),(709,544971292731113504),(710,9187564032778806075537),(711,7158165463547801387146),(712,1094503917638443208),(715,9335137975471669878941),(718,3416427),(719,287236849716500806075570118703),(720,264948790484262719457119920175),(723,9335079443521531822237),(724,1080944184179867760),(725,1085494517279621265),(726,12322861933837510909966),(728,13651113095330339184727),(729,16980344949),(730,14295900304),(731,134702188167317),(732,106113610686550),(733,873798944500670602),(734,2353044269853599608671035514503206),(735,1085497268072218825),(737,1540364119575298115),(742,15906668715),(744,6862873421734660751393),(745,1053922586415644778),(746,2454451367623817491130021256298518),(747,125903880405126),(748,15705358563),(749,163354646046384696539016463816118745096239),(750,3579082729848245305369),(751,138555110088899),(752,1139543212648333488),(753,8855504614606821916816),(754,1139547061408899245),(755,1035929081647349934),(756,1544791853705740358),(759,122408203798455938494070850),(770,16376553667),(771,1035877398157582407),(780,684627416971264024),(800,100949254004974105169363023),(801,103371643597287042329468950),(806,1859756),(809,22951780374),(811,127008895680684),(812,16912425049),(820,35365286531782856464203842),(822,136351924822074),(824,68915929842958964584693894),(826,864771402066083904),(828,134156727894228),(829,15302287532),(831,80273610948686),(833,15302230102),(834,1085464276884332678),(835,80273610948698),(837,80273610948704),(838,1085496717645291693),(839,76473450448206100000424093),(841,36573880323514957749043234),(843,1121531013027602608),(845,4722659247634904252433),(847,297269463525548038),(849,139104530170069),(851,2064556),(852,1135035756676178019),(853,12483674158),(861,7545972555181855351556413193879634),(862,2974031),(889,139104597467371),(906,16644407385),(923,14832787602),(924,136355548889177),(951,1026923531123081358),(960,1058442681200550027),(976,15436447846),(977,7084198295981418356761),(978,15704883306),(982,16241754226),(984,1540294300922478614),(1002,783705507583754289),(1003,7084337934513203847201),(1004,12322934001327489499206),(1005,12323542065895017365574),(1006,1026942225639678146),(1007,7084387477404552478753),(1008,132504104575136),(1009,2941231),(1010,1117019159009239136),(1011,2810177),(1012,1080969475363045439),(1013,3449209),(1014,15302353068),(1015,13208386729564038815782),(1016,100949475383920686996774982),(1017,842269347720290438),(1018,299615645461932312132019552281),(1019,15302353035),(1020,9335174031211019157688),(1021,873801144329126022),(1022,4722911482202137542712),(1023,105563317993505),(1024,4722803380417380991008),(1025,3689727158896883679266),(1026,111829881506892948957519927),(1027,3481959),(1028,38689869460746876463071270),(1029,4464634545523806371902),(1030,129205167079599),(1031,15839617219),(1032,3023183),(1033,13208413754460270772294),(1034,4722875446807511941168),(1035,842273744894345302),(1036,990879889489076371),(1037,103372086837060417840930838),(1038,247614305093061503704348770338),(1039,828762948495417479),(1040,203417369329699),(1041,133603213631658),(1042,1630433368712503394),(1043,111829881547431942942285874),(1044,28723642430),(1045,20871905342),(1046,113643749955257344492838937),(1047,2292167330180429690711001501270038),(1048,96218006077579),(1049,105565600006207),(1050,873801144329429126),(1051,102266258858047),(1052,139104396091488),(1053,1751929944948400134),(1054,127558852329543),(1055,8965991420966902775942),(1056,126456722677824),(1057,109962371203209),(1058,3023207),(1059,1085496714558021771),(1060,139104596893867),(1061,1139543212648366288),(1062,1044962122311065775),(1063,559606930624056423382736355374),(1064,1139547611231568050),(1065,80273610948694),(1066,3514721),(1067,2892097),(1068,9335174027911947329752),(1069,3481935),(1070,198094285300995605387404460046),(1071,138548264124550),(1072,1139547611231748280),(1073,28186771518),(1074,15200693630821462638672),(1075,1139531664957218976),(1076,1040432131049119914),(1077,83572547919905),(1078,109412029908202684592807978),(1079,2072805),(1080,109416715953203488567590954),(1081,864776900026572833),(1082,3449175),(1083,3383639),(1084,15571148995),(1085,106114617548960),(1086,125356607897750),(1087,1040432131183337622),(1088,136351656386614),(1089,2892119),(1090,1116998272918749241),(1091,1409110),(1092,14315123807345938333762),(1093,16980074668),(1094,16175112400),(1095,1044962122311205058),(1096,1139547611231617208),(1097,1085463728873414798),(1098,111230030661435568656228406),(1099,105565331505215),(1100,297139463225707137219013705794),(1101,1139547611231699122),(1102,1094504467595583658),(1103,3383631),(1104,1589814654229102662),(1105,316946805790526174150630047758),(1106,133603750527158),(1107,1139547611231748312),(1108,1121524407836917846),(1109,1139543212648317132),(1110,1139543210634641553),(1111,16644571265),(1112,9150449851754151936057),(1113,2941271),(1114,136352328261695),(1115,105562780581921),(1116,1044962120432017583),(1117,1040432130981970062),(1118,1089997560506671187),(1119,15503745190),(1120,129758144053323),(1121,1094481374629716102),(1122,7084333430913241235519),(1123,1053905541636317280),(1124,864770299802632225),(1125,1089998115900416135),(1126,1053921484755968033),(1127,16644964481),(1128,16711983288),(1129,102816686727315),(1130,864774697849143329),(1131,132505715417264),(1132,3481969),(1133,106115355648058),(1134,1053947876122378273),(1135,3449203),(1136,132502963200105),(1137,108202698242195238399959087),(1138,132503030603866),(1139,153521491862228812826698629134),(1140,131947905630289),(1141,1116998822675087512),(1142,450396248902615046),(1143,113643749955256794804297784),(1144,106389936675052950703570969),(1145,3416435),(1146,287236849531992826346637746214),(1147,1022423230030520473),(1148,127008962429102),(1149,9335151506611986882733),(1150,1085494517279613073),(1151,1121530463808970968),(1152,131954281291873),(1153,1409120),(1154,16644055118),(1155,1085497266260017296),(1156,129207784038539),(1157,1139543212648317098),(1158,16644407425),(1159,9150638998538911440939),(1160,1139532215182966941),(1161,14027415690),(1162,8486322008206566809616),(1163,1693423836756484184),(1164,3481963),(1165,1026923531391590571),(1166,10738581527),(1167,129204495949899),(1168,15302353071),(1169,1040428282691068039),(1170,86321931649169),(1171,102266796605503),(1172,10738647055),(1173,76473745596115677668245698),(1174,1080959577744744497),(1175,102266796662923),(1176,11437733460926311882774),(1177,12550815787),(1178,1085496717980688557),(1179,3449191),(1180,1026942225639629000),(1181,1139547061408850093),(1182,1026921882392559766),(1183,9298280542513911234761),(1184,827016490425324027076103684110),(1185,1026926829792256142),(1186,7158178969948368552070),(1187,9335142504913780211913),(1188,6530723898583773806624),(1189,129204361674891),(1190,1914089222441615402),(1191,8486326530506415587462),(1192,9298280542513307254996),(1193,136905573728361),(1194,1089977221353717857),(1195,76473450479740094625972418),(1196,16913006721),(1197,14564253830),(1198,12987016787981636993041),(1199,16308986039),(1200,9187573055923462799573),(1201,15772115083),(1202,139104933011692),(1203,1094498968359362743),(1204,4722803382616941117472),(1205,4722780864068645896254),(1206,2028466290842674116885172300431366),(1207,127007620407462),(1208,100063276326966),(1209,1121528813870252208),(1210,38689205287875036433350678),(1211,827014676888993624897587077134),(1212,132502963167313),(1213,62480206769714182103696266515259326489),(1214,69823878671836992849109138),(1215,35063091961364546388115530),(1216,1062952328209227949),(1217,123314123386405014953541657),(1218,133053860290674),(1219,7302553858654636807934968194465862),(1220,8929264559408224190609),(1221,124806851911818),(1222,100949475365906288218857546),(1223,12953452701),(1224,316941969755170293510409076768),(1225,1121528814205984976),(1226,96718234826095207838384153),(1227,9187559539076259971256),(1228,9335174030110903435477),(1229,1121528813870252205),(1230,2596388616234354981376979225542673),(1231,9187564045425672847533),(1232,71948177324236739686803869238558982158),(1233,596747853951963501626255376520),(1234,4722659250934043246624),(1235,4464548963385447268384),(1236,2028466291749516073565333873770502),(1237,139104933011676),(1238,133603012305043),(1239,1540364119910842390),(1240,824254399454986286),(1241,12618009843415447429145),(1242,1089955232597753970),(1243,16617195862012337906097615151594356742),(1244,2028466291749552967052931537059858),(1245,11437499272096421175334),(1246,103674724075314193145274424),(1247,1089971176120139839),(1248,4132543606553617956898),(1249,1085496718383251629),(1250,136903694680181),(1251,1085463729074946187),(1252,1085496716772614289),(1253,1062978719844114637),(1254,103375480398456633684475911),(1255,16980475997),(1256,34088149114895),(1257,16980320469),(1258,16175112368),(1259,12618036865563303231567),(1260,139104597450957),(1262,38689574245281106435366974),(1263,12987016787981905813536),(1265,8412544060559849742471),(1266,10738704477),(1267,132505110683753),(1269,931043344366741608341088960596),(1270,31133529501159257752748050),(1271,36574175493945280184918033),(1272,106115087212598),(1273,15772115117),(1275,16617195862012337906097615703833329682),(1276,1094477526137757862),(1277,76472675234545006165868600),(1279,136902150979737),(1281,136902151168176),(1282,8929061901822569136274),(1283,76473561164692741804105885),(1284,103372086837106047573483566),(1285,136905572950073),(1287,8892357580805304238225),(1288,1044962122311344322),(1289,139103993299117),(1290,1121523865061171353),(1291,139101979648157),(1292,871584746813756560256791142432),(1294,4722888963654916128830),(1295,842273746773524627),(1296,14765236257),(1297,10737606671),(1298,16979435613),(1299,136128068501605072126751667837006543773702),(1300,783679667449479193),(1301,103367400792108542938767439),(1303,136902150955161),(1304,139104597401773),(1305,8892393620597372199057),(1308,1121530462130856089),(1309,1121529913046376658),(1311,1751936542353670150),(1312,100617260572735),(1315,128102769434758),(1316,106115422945453),(1319,819743103312715800),(1320,15906332845),(1322,12618090910408166268950),(1324,12618090910408166268998),(1326,93694961032856553415557145),(1327,16644407416),(1328,30226355579657962484154386),(1329,1116992773347090489),(1330,129205167079563),(1331,15772115119),(1333,133605831155925),(1335,1085463729074946190),(1336,14564352146),(1337,1085463728604979342),(1338,79172421288017),(1339,129207784259722),(1340,222109201481812),(1343,9150670557827942441133),(1344,16376365152),(1346,873796744135131270),(1347,8966135548799832473746),(1348,12953329742),(1349,1040432681274695830),(1350,7158124910807975280774),(1351,1085495065357689003),(1352,8523413684433464967302),(1354,7084234324780115484736),(1355,1053944573828915243),(1356,842269349196734606),(1358,1040450824424702118),(1360,648571678695759951),(1361,111829918476942290041921591),(1362,15369437304),(1363,1878064824006098994),(1364,864770297587687439),(1366,134156727894237),(1367,132504104665261),(1368,91276814245717717129936913),(1370,100615448510550),(1373,873799495061913738),(1375,1121528813870399654),(1376,84122774093914),(1377,13651113095330943262770),(1378,1121528814205796553),(1379,1139547611231699156),(1381,9187577560622870315190),(1382,12322888959833724805134),(1384,111225898279992691517685777),(1385,864786796167815192),(1386,12322934001327489499150),(1387,15302230187),(1389,127008760971398),(1390,1139543212648366256),(1391,125356138160300),(1393,1589834447854387250),(1394,12483657786),(1396,102816552321087),(1399,6862977020473640075402),(1400,139104865894636),(1401,12886310976),(1402,105565667057728),(1404,7121285487299313131693),(1405,1135043461848514738),(1406,864787345521631296),(1408,8892204438074592379026),(1409,1035927981665935530),(1411,34760233285634986286137366),(1413,56523739179593322934091839),(1414,138553900851271),(1415,11543969816),(1417,12322906976431257542726),(1419,9335169526511208620205),(1420,1139539913509019818),(1422,105560029061184),(1423,1139539913509036205),(1424,873801143792361606),(1425,12322906976431257542670),(1426,460550268420589904088094875662),(1427,96217066496016),(1428,138551351492671),(1429,105564794617919),(1430,1058470169796796554),(1433,100067235807295),(1434,100067235856447),(1435,16913014945),(1436,6715263404610951700495),(1437,2028466291749516073564784185065478),(1438,87971199041671),(1439,96218006102151),(1440,87971199082638),(1441,1058470170803527855),(1442,124528694049330982980026416),(1443,76468727491683501327499312),(1444,105565330817087),(1445,1040455770549117063),(1446,96768768532615),(1448,105564793995327),(1449,1409102),(1452,1085496717980590253),(1453,72846414752945283790135462),(1455,130303873360038),(1458,436884901674221593),(1460,13355929156955920621615),(1461,1121528813870317752),(1462,16913465473),(1463,129758144512204),(1465,1035927975088218151),(1466,1089973376754573478),(1467,74959009283906837427200087),(1468,10201538649),(1469,136349643120727),(1470,84122774093878),(1471,16644243545),(1472,127555698098265),(1475,16711983256),(1476,83569393999950),(1478,1053925882802675799),(1479,10470228057),(1480,1089954680358510679),(1481,106115221545133),(1482,7181434955),(1483,869294795520090166),(1484,1085496714558021774),(1485,75264635363083714307678358),(1486,869296444452053046),(1488,1116998822675218584),(1489,73146875099735434166681735),(1490,106114617442449),(1491,12322816898391328538631),(1493,9187564043226314096814),(1496,1941691),(1497,138548129570897),(1498,85771571437649),(1499,12953518176),(1502,133602945056915),(1503,73449327915567977048694848),(1505,12953452689),(1507,1932177287492075542),(1512,100066296184895),(1513,132502896590993),(1514,1067480117562171565),(1517,16980009132),(1520,837770698042949747),(1521,9150666051479267631279),(1522,102816284008587),(1523,139104865444023),(1525,1914089222441812010),(1526,127008760971407),(1527,1121530463808970936),(1530,133605830836370),(1531,869290945887281238),(1535,9335137998015148195985),(1536,87971467567251),(1539,6493974574008512921735),(1540,106390194929469433955590176),(1541,96768768688143),(1542,704570),(1543,916111901088998416896095567906),(1544,1139547611231772903),(1547,1581142),(1548,1139543212648169648),(1549,1094503917570801798),(1550,129206173704365),(1551,132503030603862),(1552,7674633759716457717902),(1560,1103499017432834196),(1562,9150639005139001606187),(1565,7852630112),(1568,76472970760795992041562269),(1569,1062978718367301770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2075367 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4a4edc25b0e3d 0x295438849e1952a 0x5240eb812893d3 0x1c724fac2030402) (w 0xfba4fec5f7036e 0x5345854a018296 0x1c4c03786ac941b 0x1bac57a8897098e)) (q (w 0x1bc3894a1b810a 0x7d4150835880df 0x13ca150c4e510ea 0x118c2588af30362) (w 0x149a279c4671326 0x2bcc0d880471552 0x283c02083fb0346 0x1c2c38b84c709e6))) (q (q (w 0x12fc24b87131202 0x28b637588af12b2 0x2bcc10c81b10035 0x1c5c02083fb0066) (w 0xdbc00e4a358e16 0xb3c34681b1008e 0x264c562828d15e6 0x1c5c2638a3508ce)) (q (w 0x240426886730e16 0x12fc24b84c30e26 0x1c6200ec8af12b2 0x1c6c1f4815910e2) (w 0xadc15786eb0786 0xfec57981b1008e 0x12fc00e84f30082 0x1c2c38b8959115e)))) (q (q (q (w 0x21c626387131202 0xb044bf83210e1d 0x242c60e83b30e22 0xfec579817710e2) (w 0x1c5c00e84f30082 0x1c4c480871f0e16 0xe4445784bf0912 0xbc200ec9590986)) (q (w 0x307402382c11552 0x28b4579871b0362 0x13ac2ad83fb0e1a 0x168c17b8a0f0082) (w 0x131c00e84f30b4a 0x1c4c480870b0e2e 0x256425f849712ca 0x15ec579401d915e))) (q (q (w 0x1c4c480801d0e16 0x167a00ec8af12b2 0x11c38d86eb06de 0x5dc0d8868d0462) (w 0x1c641468af3059e 0x28d42338993158a 0x122424b801d0d9a 0x259425f84c30e3e)) (q (w 0x1c5c4ac88af098e 0x240426886730e16 0x12fc4ac401d8e26 0xa3450b865489e7) (w 0x2b1427984971206 0x1ccc3c88959115e 0x7426a84d30f2e 0xb041d9897e89e7))))) (q (q (q (q (w 0x15543ca84251216 0x6c4190804700ba 0x1244481879902ee 0x1d5c29086030912) (w 0x131c1fd82b70626 0x10417b87330f22 0x1ccc3c88959115e 0x1dac27984d30f2e)) (q (w 0x273c00e84d50efa 0xfb43c9401d92b2 0x1e5a15bc28f052a 0x7438984d31072) (w 0x10fc57944f392b2 0x74279890109aa 0x16dc070401d92b2 0x14860db808689e7))) (q (q (w 0x19c22aac2df0599 0x2e642bdc00f0012 0x6c45478a6e8b3f 0x4f40e785bc8b47) (w 0x100443c45bd898e 0x188405886cc8ce3 0x20e653188b08f23 0x1d0242ec05d10b9)) (q (w 0x21e4447480f901e 0x5a457c40110e3 0x11a200bc011002a 0x216423548b1880e) (w 0x14ec42a83da90b3 0x22dc0d886b30abe 0xaac17b85fd0eae 0x2d4c21f899b0b1a)))) (q (q (q (w 0x21e44cc801d0e1a 0xf6e5b582070802 0x159a29dc32106b1 0x225c02345678862) (w 0x40e081869a9203 0x8fc3138b890bb9 0x130c359801b0722 0x119c3ab8b530362)) (q (w 0x101c503864e92b3 0x2d4c21f87270966 0x1acc08185fc92ff 0x26663938b590b1a) (w 0x2da420d82d506dd 0x2142b1859d02b2 0x6c42cb864e85ab 0x1d7c1da82d50d66))) (q (q (w 0x19f4393844b1332 0x72c25885e685ab 0x6f4507847510b2 0x40c43185fd11be) (w 0x1d6c4cc875f076a 0x1acc11f843f0986 0x1d8c16a86f10a16 0x122424b84910782)) (q (w 0x1c9c5a9875d12fe 0x10fc34684c28207 0x10fc020895885ab 0x101c3ad872716a6) (w 0x1c3408182070972 0x2dd2081c01d07b6 0x218c49b83df0272 0x1d8c1da86f1010a)))))) (q (q (q (q (q (w 0x11d446f886286df 0x179c35981cb047e 0x1d7c1da836f0a16 0xfc4203828d05aa) (w 0x40c31382150972 0x2d4c3ae875b0e4e 0x12443b184970912 0x741ed870d12fe)) (q (w 0x14fc1a787528207 0x12dc1f8820707ba 0x122443189370966 0x1d740e7847508f2) (w 0x1b4c11e886311be 0x741ed81030e1a 0x1d4c1908754869f 0x8f400e8489143a))) (q (q (w 0x1d8c38681030da6 0x8c441284be86df 0x1d8c1a786f106de 0x1b4c11e85630b3a) (w 0x40e00e81030e1a 0xd3e248858116a5 0xd3c3b183b50205 0x130a081c3db0eba)) (q (w 0xcac3af434f8aaa 0x1d7c21882fb0206 0x139a081c3db0206 0xabc1f442fb834e) (w 0x58456b42af911e 0xf6e28d870c86df 0x67a273c1ab08b1 0x35c1ac451b9286)))) (q (q (q (w 0x1a364bb82f08bcf 0xc84412caa70ac5 0x1a043b6805690b3 0x4042dc40578586) (w 0x1a064a684c88b73 0x1a407f80bb1641 0x1dac08386290036 0x1cac2dc80290e1e)) (q (w 0x2fdc00d45b98202 0x424219870f0ca2 0x10ce2dc85ff0ed6 0x7e00f82211819) (w 0x12e22dcc01b0701 0xdec44846518432 0x253618083b0911f 0xa924acca0d033d))) (q (q (w 0x156c41442a583d6 0x1a06163868092ef 0x1b2a44ac8950d99 0x11e24bfc08515d2) (w 0xd8c2a54999844a 0x25dc3204a2d86ba 0x14d42e7897a946b 0x25ee17f825a8a6b)) (q (w 0xd9c1d8888314a9 0x28f60aa81a0946f 0xf92521c54106a1 0x29da09fc3bb027e) (w 0x1d1441a4a45877a 0x292a526c1491497 0x1b43b74a4b800a 0x29343d48a1f0b52))))) (q (q (q (q (w 0xd445d4a4b9496 0x1d140b485ba949b 0x15d2525c2311496 0x69c0c44575887e) (w 0x294e57c8b928313 0x187c38180b1146d 0x1cfa52bc6f50dee 0x296e1328269082a)) (q (w 0x116a16ec2dd0105 0x4444bd4a69834e 0x4142894a6d8462 0x25ec1184513820e) (w 0x29f646a877c94f7 0x59421c834f0849 0x38c03c80e0869f 0x1fd618087f480f3))) (q (q (w 0x2dba541c10101fd 0xc462188c190622 0x11d2547c1b10cf5 0xad41aa4a9391be) (w 0x12dc19083670912 0x16142dc86870d16 0x7640fc80ab0396 0x75c096827f04f6)) (q (w 0x67a13fcab50a3a 0x9fc15ac1a105fe 0x7f40eb85d701fa 0x1d74413875284ff) (w 0x14763aa87630ebe 0x9fa2dcc8c70f25 0xd9c2f5427f8186 0x14ee14a853a8baf)))) (q (q (q (w 0x1e12463c9e90e1d 0x19724f4c7891586 0x8fc50d4a959586 0x2b4c5a88a291537) (w 0x7e446887f69453 0x2a6c414427f84fe 0x13d43cb4a9f803a 0x11dc19089e8954f)) (q (w 0x13c608384f088ef 0x14624f4c0051641 0x29d43cb4aa989a2 0x14643ce44998932) (w 0x2ace3648aab96da 0x2ade524821317cd 0x294c52482131565 0x294e5ed8a49956e))) (q (q (w 0x29265298a490d4d 0x8ba529c4cd0a31 0x2e4c07a4a499492 0x122426682989567) (w 0xc1a14ccab3040e 0xa6455bc10110f6 0xa74559821116fe 0x21bc25f84c30722)) (q (w 0x12544f78b0e8533 0x6d40d982110652 0xf4c56f80f50346 0x67214ec2990852) (w 0x21ec0d6817901f6 0x198a14cc299053a 0x297c14c81ad131e 0x1aac35382998532))))))) (q (q (q (q (q (q (w 0x2cdc43d429d9492 0x1aac14e82998532 0xc045c4429d9492 0x6b45014495954e) (w 0x6740bc817493df 0x280c14c41758a36 0x2de422e4299835a 0x1e6c37b8793010a)) (q (w 0x52c07d851a88bb 0x81c108825b08ba 0x4d446787971726 0x27bc5248299035a) (w 0x6b409a81748423 0x5d407d87e082eb 0x240c0bac9ef0422 0x84c55280f48423))) (q (q (w 0x5fc14e82998942 0x2eda0bac21102ea 0x90c14c42118426 0x1aac55484848487) (w 0x90c1098a4902ea 0x2aac35542118422 0x2f0c1be8a4902ea 0x294c52f42138376)) (q (w 0x5d435582131206 0xada109c2111492 0x634121c3f10272 0x29d402e8ad105e6) (w 0x6363ab87d50c06 0x23640c6848f1205 0x20a426484eb0ab6 0x1dac3cb80850a0a)))) (q (q (q (w 0x84c46785190dee 0x84452481750d56 0x243c26686f682eb 0x8cc3b3418d986a) (w 0xc141794211920a 0x1401a8aee8427 0x1d1214cc14b15b6 0x235c1c0429d8ce2)) (q (w 0xcfe5f78b6b067e 0xdf61b380b106ad 0x286c0f48a8917a1 0x14643ab445d847a) (w 0x25fa242ca9b098e 0x1acc54d848513e2 0x142c5a9445d88ba 0x214378845d090b))) (q (q (w 0x1466248844488bb 0x259a359c27f0405 0x2416095812f04de 0x7fa487c3650759) (w 0xf4c2e646b38d66 0x17365d2801a87a7 0x724aac9550039 0x124423f49ef82ea)) (q (w 0x40e119810293e3 0x271a108c2110039 0x91426d49c782be 0x1be4f7806e89b7) (w 0x54a4a6c4d11299 0x8fc0c44153800e 0x102e446840a8313 0x1024f7c8791421))))) (q (q (q (q (w 0x23d422e404190de 0x17562ea845c91eb 0xaba417c82f08b9 0x4dc2bd42af90f2) (w 0xce61378338826f 0x11722bdc3c91381 0x132c08c49c1964a 0x114e26a84528233)) (q (w 0x29f217dc4d305f5 0x8fc4d044cb818e 0x133e26789fa89a7 0xd12451c4d11145) (w 0x6bc025434589a2 0xbee11f82fa9343 0xf7a4dec9bd06a9 0x181c3b449fb8792))) (q (q (w 0xe3a303c68d05e6 0x21ec253468d93ca 0x284602e860c9407 0x292632a83450cbd) (w 0x294e30187d51561 0x2a263e382c70f19 0x209447984771179 0x22f61ff83b088ef)) (q (w 0x3523efc7df0ded 0x24bc57d4aa596b2 0x5845338b1f148a 0xef455280d517c6) (w 0x119c4898424925f 0x10d40b088470362 0x2aa64b18b2c908f 0xb8648482e10339)))) (q (q (q (w 0x2aae30f820f0e09 0x1ff208dc11b10f5 0x5845814ab1841a 0x29da55cc0d51567) (w 0x57c0d042e185c2 0x87c07a4abd89b2 0x18843fa871c81eb 0x1c4c38687190e42)) (q (w 0x2b0e1a287ca8feb 0x2b261788ad514e9 0xbd2567c1590481 0x67a35ec2410d7a) (w 0x1f32016c02f005a 0x109a56cc63d0a6a 0x2852570c42107a6 0x305c0144a1586f6))) (q (q (w 0x1b7c05886328053 0x1952573c9d706aa 0x41c391487390e6 0x1c32576c63d15d7) (w 0x17d257ac71d0602 0xafc0714af7821e 0x253444189d6857f 0x1564422881295f3)) (q (w 0x2bfe0ab8240908b 0xd62033c067180d 0x32e1908a590196 0x17cc304814f0bf9) (w 0x1740d4814e960b 0x132442d82f4829f 0xa541da88128353 0x13e02785549613)))))) (q (q (q (q (q (w 0x23aa588c36d0a69 0x82438848eb82ea 0x13740f24b158c56 0x1d5442c876289bb) (w 0x20b431548598ea6 0x743b487110f16 0x198c405865a905b 0xc142734b1b8cbe)) (q (w 0x19140ba864889cf 0x1e6a590c20d041e 0x1842561c7651586 0x2002592c79b0212) (w 0x45c5da4b2d976a 0x11b449f4b2f8222 0xb4416c8414927f 0xaac172897285a3))) (q (q (w 0x1a8e1cc86a285cb 0x185432a81070c91 0x1bfc1da86fc9663 0x2d561b28800969f) (w 0x5c25abc15909b5 0x156c17a41718326 0x10c44e588aa96b3 0x187451786449397)) (q (w 0x223c25a4a2f82ea 0x159c425488f8922 0xc0c08288008acf 0xcd619a80de96bb) (w 0x1dfc3d585b10ed9 0xd421e6c3cd078e 0x11dc2b145b186ca 0x20a44008bc688ef)))) (q (q (q (w 0x2d8e43787b496c3 0x35c1aa487d90fa 0x2dc60038ba296cf 0x2dd612981a302f9) (w 0x8e219ac33b0669 0x109211cc01d099a 0x215c4a6433b886a 0x2fc5b848578a8e)) (q (w 0x13843268abe817f 0x6fe0df8792957f 0x2b6c14c8ad71499 0x2dc642683d10296) (w 0x2b6c5a582ff1499 0x2d2e0a5884d07a2 0x3ec07c8a0d0341 0xe456d4b8382d6))) (q (q (w 0x2d2e1e18b4a970b 0x2e2e097806d09b1 0xa5b8c3bd16e1 0x28a42a880ad015e) (w 0x1abc263808516a2 0x2a6c35a861b0cce 0x6840fe8b0a8007 0x5a40358005046a)) (q (w 0x1dbc5c3821e8ccf 0x524036858f007a 0xf8a5c9c0070016 0xbdc4f34b9992a6) (w 0x65441e82f293cf 0x2044568483d80b2 0x2b46058801e9023 0x48c09382410d29))))) (q (q (q (q (w 0x1a563a488348247 0x1a543a4c0051725 0x1a5638f823d0dca 0x1756107836d0ba9) (w 0x21438181750d29 0x8f44c2871e8d2b 0x1a5634a86e5137e 0x91454d81750dc9)) (q (w 0x1e6234ac6950d8a 0x42c17846c592aa 0x42e59d88290ab6 0xbb42a083950751) (w 0x26cc14882970216 0x6c31c8b9106fa 0x5d437287ab0d3a 0x1a54414885501ae))) (q (q (w 0x1b143cc87630eee 0x1a74271410b8f12 0xe4c17e854a8d3b 0x30244c189691002) (w 0x1a74362c82910aa 0x7434a87470f56 0x18e408387630f12 0x2672085c10b0e3e)) (q (w 0x1a76083820f06ee 0x20a406784f700ed 0x6940838b5d0d36 0x1e6203bc05d0606) (w 0x145437240cf8216 0x129444c410b8f9e 0x6c06744a58552 0x13a42768b44819f)))) (q (q (q (w 0x6ac18789550d2a 0x1b9610a820089ef 0xbca381c38705dd 0xe442674835869a) (w 0xd1418088349133 0x33c0d787ac906b 0x46c27b871e9307 0x1e6406787d10cc2)) (q (w 0x266c20082ae89ef 0x261451a87ba930b 0x1a5442383c30f86 0x1ddc3c48763019e) (w 0x1c7a4cec79912aa 0x33c080810910f6 0x2e441a249bf8f32 0x1ddc3b1869509ee))) (q (q (w 0x1f3a27bc9bf0f32 0x13dc3e4899d16aa 0x25543bb8695137e 0x1eb43cc87630606) (w 0x1eb605e8a8a89ef 0x404083851313b5 0x1d8c0678695068a 0x1ddc5c886390f32)) (q (w 0x183c0db8bc28a27 0x1f0a3e7c0cf09ee 0x119c60c84290d02 0x1a5440082f70fa2) (w 0x2e444aa87890ec6 0x2f4c0ab81b70eee 0x41c27b860f019e 0x144c3e487cf0e3e)))))))) (q (q (q (q (q (q (q (w 0x3fa289c6390f32 0x44c0348781136a 0xaac08546398a26 0xfc451a87bb0296) (w 0x1fac233846505ee 0x1f0c34088630852 0x1ddc3c487630d2a 0x29cc0db879912aa)) (q (w 0x33c5e9815700d2 0x1f3c38f84f70c1e 0xf0418887d08217 0x42c3c08585029a) (w 0x6dc53986610a6e 0x183c28980cf00d2 0x18e4067410b89ee 0x183a188c4f70c1e))) (q (q (w 0xc4618884f71306 0x15241ae83930535 0x55c12083b90b0e 0x116c21581a3033a) (w 0xa441f483f1055a 0x28d458987bb051e 0x246418883c30f86 0x13b426485af10b6)) (q (w 0x1a408587c90602 0x1e644aa84f70c1e 0x1d1c3b187890eee 0x33e06786950f56) (w 0x25ca085c38b15a9 0xdb426742ad85ee 0xfc441e4311841e 0x5d457e88ba8717)))) (q (q (q (w 0x16ea215c87f0182 0x5d4385842b02da 0xe2c22d442b90fe 0x162426485af10b6) (w 0x17dc38681a3060a 0x2bcc38e88bb035e 0x286c00e8a8f05fe 0x299c21586eb0e2e)) (q (w 0x66a182c1750d5a 0x52c38b830506de 0x2b6a182c1750d5a 0xd40ba86ad0296) (w 0x2b6a01ac3050786 0x52c01a84d9000a 0x5d435683050786 0x5d435687171236))) (q (q (w 0xd45c2887e806b 0x52c18283c31402 0x103201ac1750d5a 0xf0c0a5819b03f6) (w 0x5d43568035060a 0x17dc408821283f7 0x19d403182138e1a 0x7ec250884f0182)) (q (w 0xfc41eb801d03d2 0x2934500828f109a 0x22ec02c83050786 0x52c01a819b0346) (w 0x1c72031c1750d5a 0x2bcc54781af0426 0x1640d1806310fe 0xa3c01a88bb0336))))) (q (q (q (q (w 0xf0c4268a0107e2 0x1ab40a58717003a 0x2efa01ac175060a 0x1ab40a5803502ea) (w 0x5dc579403582ea 0x52c01a88bb033e 0x1ba01ac1750d5a 0xd9c4a6406382ea)) (q (w 0x84e4bb8b1283f7 0x29cc18988430101 0x21ac08081b700d2 0x224017823a860b) (w 0x6dc539830508d2 0xbe43580690202 0x26341fa8b3b06b1 0xfc41f68633052a))) (q (q (w 0x16bc2ad80d708b6 0x18bc30b84ed1052 0xd6c3288b7a8477 0x4044d08b0e860b) (w 0x2a0a1b7c86b00d2 0x8ea1c5c86b00d2 0xdc01c8a4f0346 0xe2c05580c3169a)) (q (w 0x18dc278836f0032 0x235408084d5005e 0x18b43138629048e 0xe9c59d82ee805f) (w 0xa54230835906c6 0x8ee41480d70ab6 0x29a21b7c96d071d 0x18ec200863709e2)))) (q (q (q (w 0x18cc1f683f10a2a 0x13b411d85af0b9e 0x30c01b80390c3a 0x135431786170156) (w 0x18b4313862911aa 0x91c0178ad30c36 0x21ac03280ff0032 0x18407f40198202)) (q (w 0x208c41f80c5006f 0x2bfc31a4039846a 0x189c3128c1b0072 0x24640a88adb0766) (w 0x91c569895f0992 0x1a7a01cc62d09aa 0xe2e52c8a55052e 0x3ac1db809308f1))) (q (q (w 0x28b444484fd0a0e 0xe8c4ee838f0586 0xc8426a836306ba 0x15cc46f838b01d7) (w 0x33c414886301ae 0x188c30b82210072 0x40443584d50c5e 0x2b4c313862911aa)) (q (w 0x91c3168019005e 0x17c5d340398c66 0xd741d1838f12da 0x29621c5c363074e) (w 0x35c2b9838b14c2 0x33c19088290ab6 0x135431786230c2e 0xede07486270c52)))))) (q (q (q (q (q (w 0x10ae1c983951111 0xef44b582c115c1 0x186c31385a10c6a 0xbe443244f195a6) (w 0x10ac278854109da 0xc426b85870772 0x188c30b8291052e 0x2b4c31386290c5e)) (q (w 0x13c623680e90c66 0x6a227bc8a10751 0xbf417c854100be 0x185c1c6838909ee) (w 0x91c46a84d50c5e 0xd4a0d4c6270c52 0x216c43a82f51446 0xd4e1c785710ade))) (q (q (w 0x2fd407f81fd0189 0xef42bf800d00c2 0xb0416386351836 0x27941a940c58c4e) (w 0x18a426a84f10352 0x2b4c1db80c50c4e 0x91c46a86330c36 0xd244b541a98202)) (q (w 0xe9c1d1897705de 0x1f7c1db80c50352 0x185426a86330072 0x18a446a810110d6) (w 0xbc569861b0c4e 0x66123862d0032 0x275c1c5808f06b1 0x17c11d4039852a)))) (q (q (q (w 0xe41d3834b159a 0x20a42ad80d70ae6 0x31638183a880bf 0xbd4163813f1675) (w 0xe944448507012a 0x17c06282fd05f2 0x201c01c83210636 0x15e42ad80d70ae6)) (q (w 0xa5427688290992 0xbc30d8ad30032 0x185c46a86290c4e 0x91c26a862f0c46) (w 0xbe41d440198c5a 0x8cc31b402f872a 0xe626684d10c76 0x9b45a1405f8c7a))) (q (q (w 0x142c445409584e2 0x1b8c26886d8827f 0xe41b383aa8353 0x215447984750b72) (w 0x6a40f8852b0a4a 0x17c316403982ea 0x6a401c80b100bf 0x2b8a01cc175098e)) (q (w 0x2cd459983af0642 0x126401d803908ee 0x33c11781cb091e 0x12241e18539003e) (w 0xe44437897b0202 0x81c57882170962 0x5e4261817704ae 0x5d411881651092))))) (q (q (q (q (w 0x2e5442e4039827e 0x180c3cb87570faa 0x9b602384990f2a 0x21240bb84911741) (w 0x29ea1a9c23102ea 0xe41a9886f022a 0x13443be40399116 0x53c3ab43538f0e)) (q (w 0x1e4c36c86030f2e 0x1b8a0a7c4990d72 0xec21c4c6370162 0x25bc18b438b899a) (w 0x18b405889ae862f 0x10f42688a96871b 0x636355818d0466 0x8e63ca84d10471))) (q (q (w 0x5fc00e818d08bd 0x740ba86e8831b 0x55c118818c8747 0x17e02f801c831b) (w 0xe7626d87e30739 0x92c00e43a592a6 0x92c119890c8497 0x10dc125c01d0376)) (q (w 0x78c0068172874f 0x146400e81750462 0x5d4467851903c2 0xe9c125817f003a) (w 0x92e020846682e7 0x740ba81150439 0x7412b825b0466 0x2b440f843a782e6)))) (q (q (q (w 0xecc20b85a50a5a 0x8c40ef80a113e2 0x131c4b2842907a6 0x6a411c82070396) (w 0x233c10b805f02ea 0xe40f040a1803a 0x6340ba83a70142 0x2860b9801d04ae)) (q (w 0x45c309805d0ecd 0x28400e817304b6 0x7c626388e683c3 0x1efc4cd82e5062d) (w 0x7840f88139027a 0x2db41d186a7022e 0x96c12b8207086e 0x5cc0e5818d003a))) (q (q (w 0x263c33240a18142 0x5ce00e86a70376 0x33a0f0c0051521 0x10fc48641f1890e) (w 0x1ccc266874c862f 0x4543f0890c874f 0x1021d5c01d0466 0xe9c1dbc46707f6)) (q (w 0x121e2368af0874f 0x872266c1bb1219 0x5d44868aaf0756 0x5ce00e81730466) (w 0x1bda1d5c4d10ca9 0x197a26ac70109a2 0x13c608883ab8756 0x240a27bc519019d))))))) (q (q (q (q (q (q (w 0xe92194c32909a2 0x176c2de82070912 0x106c20b8265089a 0xe7428b83c90b3a) (w 0xe7625084db076a 0xe963c984d10f71 0x111400e84b105d1 0xe9401d81730756)) (q (w 0x6340ba84d5073a 0x14641e180cf0346 0x5fc050822f02e6 0x13c400e40a1803a) (w 0x5cc00e80a104b6 0x63643c873c8143 0x6a2050c0a10471 0x28400e817502e6))) (q (q (w 0x10da050c173119e 0x286050817382e6 0x33a11cc31916cd 0x6ec4e1439d90a2) (w 0x8cc35343a5803a 0x1a5c1d24417803a 0x28420b801d0376 0x7455784168837)) (q (w 0x14b452e801e889b 0x131c1d983df0b2a 0x8421efc01d02ea 0x26ec294880711c6) (w 0x106c0ba8acb019e 0x17c1ef89350e0e 0xfc43df813d042e 0x10d40dd82ab074a)))) (q (q (q (w 0x8cc20b80a10746 0x7c2268207003a 0x109202fc01d02ea 0xeac160898f02ee) (w 0x2a8c2e08573071e 0x33c1c883530642 0x10e424484910986 0x7c05081a91462)) (q (w 0x10dc01c84d502ea 0x17c194805f003a 0x21bc26685e080bf 0x2db400e80a1119e) (w 0x6d41d3405f80be 0x131c02f8047119e 0x2864678317003a 0x11c4c781ad0651))) (q (q (w 0xeac00e84c700be 0x5cc00e80a10466 0x1b4c5cb8b38803b 0x266c55f405f82ea) (w 0x5ce0b082e08143 0x6a62488aad1355 0x142c447801b0431 0x193426084bf0886)) (q (w 0x84601c83cf04e2 0x3de250821701ed 0x6c5c3810114f5 0x2c400c879085c3) (w 0xca600c8620862f 0xb8600d82e115d9 0x4142fb8a99060d 0xd4e19487d7020e))))) (q (q (q (q (w 0xe8e28d887b09c1 0x2c9c03681050c31 0x2e1c1a983a301b6 0x142c07b40db8202) (w 0xd4e0808b3c81ef 0x1f5c1a987511185 0xb840ee80db01ee 0xcdc24d40db845e)) (q (w 0x199400d8b87060e 0x2ada07bc01b15da 0x77657680f7170e 0x2f44d687d701fd) (w 0x3dc0808175042a 0x42430942e183ba 0x6b4468830686a7 0xd4c391825d042e))) (q (q (w 0xd4e0ee80f70202 0x7ca0d9c1b304b9 0x4e443184e5049a 0x20cc0cf8723003a) (w 0x36c08081dd0366 0x3dc1a9806905c2 0xd4c0d786a681b7 0x36c37441b381ee)) (q (w 0x1a448e82e10366 0x36e08080f706a6 0xf0a07bc1af026d 0x6ce45782ab086a) (w 0x8ba0eec01d1029 0x257c00f425d877e 0x26e417842e18052 0x59e0d8816685e3)))) (q (q (q (w 0x2140e7891d0a7d 0x6c4754353803a 0x17c1a980cf0a32 0x263c103811102fe) (w 0x17d21a9c05905d2 0xe4378805d022e 0x17d42478ae48747 0xe8c53d86f100ba)) (q (w 0x1745b943a390de 0x28443b043a5922a 0x8841d18612874f 0xd4c2f643ab8372) (w 0x1741d585f50c26 0x193a1d5c1b90376 0xd4e378876706a6 0xd4c11083a30ecd))) (q (q (w 0x33a110c1bb0756 0x46415c4353913a 0xe9c0d1861312ca 0x182402f82450376) (w 0x5ec1108177113a 0x6ec24c81b900ba 0x32423741198372 0x285427485eb019a)) (q (w 0x10945a3839105be 0xfc430984c31276 0x139424c8603102a 0x33c11885f510c6) (w 0x68c02e85fb0232 0xe9c0bb817b026a 0x6e402f82450376 0x303a066c01d0442)))))) (q (q (q (q (q (w 0x4f43b3893b0942 0x73c43181f511be 0x91406782310de2 0x7433e8759081e) (w 0x8b40e686f08233 0x22741d281f50396 0x1c9412281750232 0x16e2fe805b0eb2)) (q (w 0x7402f82451055 0x2b4400d86268233 0x1d4c0588626839b 0x73402d422d8036) (w 0x5ec0ba817f0232 0x334110805f02ee 0x11b40f2405b8372 0x33624080ce80bf))) (q (q (w 0x33a08cc47f019d 0xef406741778906 0x796236849c839b 0x33a110c46d0785) (w 0x7412942b988f6 0x78e23681e284a7 0xeb21d1c01d0761 0x124406743a5803a)) (q (w 0xeae00e84aa874f 0x12a21d6c01d0959 0x11f406743b1803a 0xf0e00e8458877b) (w 0x115a1efc01d08a9 0x741d74417803a 0xea600e83a8875f 0x33a0ecc1d9019d)))) (q (q (q (w 0x76c067441b8926 0x10d600e845a83b7 0x23ba1e0c46d0781 0x11b44a84437803a) (w 0x113600e89688887 0x264222ac967019d 0x7429f4457803a 0x116e4b080ce88b3)) (q (w 0x1ff223dc01d09d9 0x74282447d803a 0x120600e886288ff 0x20a2241c01d0ac5) (w 0x742644491803a 0x126e00e89dc8927 0x27aa24ec9ad019d 0x259406744a9803a))) (q (q (w 0x12b623688ca8957 0x251a263c679019d 0x7420e44c988da 0x133600e8588883b) (w 0x2812268ca6b019d 0x2b2c06744d588da 0x13b600e880089b7 0x20221c2c01d0709)) (q (w 0x7450e44f1803a 0x141644d80ce89fb 0x33a289cafb019d 0x7427445158b22) (w 0x145e23685e489d3 0x33a28cc823019d 0x177c067451b93f2 0x14a643080ce8a4b))))) (q (q (q (q (w 0x33a295ca87019d 0x2244067453f9356 0x15be5fa80ce8ac7 0xcc22b8cc11019d) (w 0x7448b4331803a 0x157e00e855e8b0b 0x15f22c4c46d1411 0x742a8457d803a)) (q (w 0x164600e89748aa3 0x33a2cac01d1431 0xc1c067405580aa 0x14e62368538860f) (w 0x170a0c7c01d031d 0x1fe406745a188da 0x13be00e84ee8b77 0x206a2dec01d0d35))) (q (q (w 0x1bcc06745c388da 0x137e00e84de8bb7 0x33a2efc95f019d 0x229406741e783ce) (w 0x17b600e8c088bcb 0x2692216c01d0859 0x7426945fb803a 0x183e56380ce89a7)) (q (w 0x33a30cc9f1019d 0x229c06746058c0a 0x18e623689888c37 0x295a330ca45019d) (w 0x28da33ac01d08da 0x742304679803a 0xf6600e83d888c3 0x28d2340c01d0d01)))) (q (q (q (w 0x744874695803a 0x1a6e00e88bc8d2f 0x147234fcaad019d 0x2414067451d88da) (w 0x1bce00e88248d5b 0x2cb2381ca3b019d 0x97c067471f803a 0x1d1e49780ce84bf)) (q (w 0x2ac2273c01d09cd 0x11b442c4759803a 0x11b426e4763803a 0x1dde00e894889bb) (w 0x33a351c6a3019d 0x2dc40674781911e 0x1e662368b4a8f13 0x102234ec01d0d39))) (q (q (w 0x7403b4409803a 0x11b400e847680ef 0xf3623683cc88ef 0x2fa362c01d0d89) (w 0x745ba40bf88da 0x1eee00e8b5c8f57 0x1f0e00e846d16c1 0x2d523e4cbbd019d)) (q (w 0x306c06747cf803a 0x84e00e82128fa3 0x31211dc01d0475 0x7401740c5803a) (w 0xbe236838c803b 0x33a0d4c1a9019d 0x36c06742118422 0x6ce23681b281b7))))))))) (q (q (q (q (q (q (q (q (w 0xfaa067c2e1019d 0xb8633d864d07a2 0x2d7c1a98a6709a9 0x3b21a9c14b02c2) (w 0x6841a9809901f6 0x265a076c14b02c2 0x5841df435388ce 0x7dc1e98352871b)) (q (w 0x224c4cb43538296 0x1fc03c814b06a6 0x38c003804900fa 0x2740fb809901c2) (w 0x26415f40798036 0x85425c805f00f2 0x1e608387a280bf 0x285c21c81611885))) (q (q (w 0x1f60ba8873023e 0x124a03fc7e50a61 0x1d5c3b5829509f6 0x47e0d585fa81c7) (w 0x286a15fc4e50901 0x82422c423d847a 0xfbe49883ee86a7 0x28f2236c30309d1)) (q (w 0x13ee002806b02da 0x6723d1c46d0e19 0x88456d47e392fa 0x22ec0a5816d82da) (w 0x126a3fcc06b000a 0x55c3698681144a 0x1b2a3fec01f0642 0x1ff409fc085027e)))) (q (q (q (w 0xed45f547fd8dc2 0xd943c548018926 0x1a0436948098efa 0x35c51548118dc2) (w 0x13f4239845d0b82 0x11ce19086fd169e 0x622e0c3910899 0x2bcc4818815820e)) (q (w 0x208e18084569037 0x1bfc38086f7058e 0x1bc2412c08508ba 0x20a638086f7068a) (w 0x1b8437187f10da5 0x20ae1a286e28fe3 0x295441ec8750901 0x213626b842a907f))) (q (q (w 0x16cc23e484f8546 0x17cc5cb825a8b67 0x40408381050d9a 0x1b52428c61d0db2) (w 0x1f84371830f00e2 0xba410b8b9d0dce 0x4044bf81090d9a 0x191436c88510722)) (q (w 0x1b7407b808080e3 0x169c022801b00d2 0x1c42f986dd0da2 0x288408088510c8a) (w 0x1b5637480718c8a 0x5da36ec97d0a65 0x6dc45841778396 0xfc4200889490a3))))) (q (q (q (q (w 0x22142fd871290b3 0xec20185a710e6 0x6f40dd81b1047a 0xe9c1ea83b70346) (w 0x604226485d8e66 0x218e2d3886190e6 0x17945488a8f1301 0x9ae33d800b04d6)) (q (w 0x8f401d840310c5 0x7c0de81bb0362 0xe4442e826b076e 0xe9c1ea867b0986) (w 0x13a43cd43d583e2 0x17dc10387aa90bb 0x11ac0de82ff0972 0x4d427482f70606))) (q (q (w 0x1eae23f853d080e 0x10fc23582eb0eed 0x1742be42eb880e 0x7a40d181b11202) (w 0xc4e1898a32880f 0x9c4135822f0bc9 0x4d40de8575076e 0x1d64390426b887e)) (q (w 0x6c1948b7f10d6 0x21cc50b89070362 0x8f425f848904d6 0x40421f81e90fc2) (w 0x15d6592872084d7 0x15f621f8733076d 0x5f2135c51704d5 0x24640de872715fe)))) (q (q (q (w 0x4241da8493002e 0x203c399870b0e7a 0x112c005872f053a 0x5e21f84ab0466) (w 0x2b1400d82190065 0x5c2cb828d0362 0x125c1198135142e 0x22b200bc43f097e)) (q (w 0x5c439839f037a 0x7a426184bf092e 0x9ac119823d087e 0x12040e78a92802f) (w 0x203c39e86ef076a 0x8f421f844b053a 0x6c45d5426b8466 0x1eac38945978556))) (q (q (w 0x40c119843f05d6 0xed449983d885d7 0x1cf413581e3058e 0x169c00a872f101e) (w 0x266c25f848905d6 0x8f400b813503d2 0xe4421f84ab0466 0x7a135c1030aa6)) (q (w 0x1df43ca87930c82 0x272c24984e910b6 0xe4421f84ab0782 0x1448942eb8206) (w 0x8840798c1d02a2 0xaac2cb85a70362 0x9ac17b82eb0ce2 0x12ac00b813503d2)))))) (q (q (q (q (q (w 0x154c119823d087e 0x546226873281e7 0x12042268875005d 0xd6c0a8837b003e) (w 0x154c1c8839b01e6 0x7a411984ab047a 0x3ce00b843f026a 0x1a5c00f41518a2e)) (q (w 0xe4423d85790e26 0x8f400b843f0986 0xebc2be426b83d2 0x1ddc1f8846b05ee) (w 0x15e4135820b0762 0x5c240847b0fd6 0x12fc24484c30722 0x7a135c23d087e))) (q (q (w 0xc4c3b283f111c6 0x2d5c11b42eb83d2 0x24dc1758611034a 0x1a3c23f848109d6) (w 0x1d3439087c50f7a 0x240413587af0d42 0x3cc09a81e9162e 0x8f421f81510d46)) (q (w 0x16fc17b885c846f 0x1a8c09a874d0d1e 0x9ae21f84c30722 0x68c2c584e90e25) (w 0x8f42df83fb05ee 0x9c413783d485d7 0x10fc0a884bf03d2 0x9bc175868e84df)))) (q (q (q (w 0x5c09a823704d6 0x130c1c886a301e6 0x54611e843f02a2 0x162c38987a30bed) (w 0x137c3b24237847a 0x240411b879b0c22 0x68c0de81b10582 0x7a40a885e1183a)) (q (w 0xe440798017026a 0x3ce1e2843f0986 0x92a0a8c27d073d 0x12fc1a181510a9e) (w 0x3cc0dd843f0986 0x17ec430871282a3 0x1f3c3314237847a 0x166c152832c8497))) (q (q (w 0x4c609884e30b8e 0x19bc0988777076d 0x10fc22586ef0df2 0x120446f8937002e) (w 0x2e2135c151047a 0x57458140b9827a 0x4f44fd80b884df 0x112c3bb826f1202)) (q (w 0x8f4240893703d2 0x4c40f589fa8173 0x122423a81250172 0x10fc225826b097e) (w 0x120446f8937002e 0x22aa05cc151047a 0x101c305413185aa 0x54421f83b70b1a))))) (q (q (q (q (w 0x12fc24b875f0e82 0x128421f80b9076a 0x3cc32483c10262 0x3cc28b865b02a2) (w 0x12240988a948173 0x237c32d843f097e 0xf0405c81cf0902 0x2e60a8823d01e6)) (q (w 0x8842b3854f0985 0x10fc09a85970802 0x3cc0f480b90a2e 0x2214430801e8173) (w 0xe440a8823d03d2 0xe7c1718467037a 0x3cc26184bf0686 0x4c605c843f0956))) (q (q (w 0x6f40988237003d 0xe7c17184670346 0x12fc25583910686 0x3cc0a880b90986) (w 0x5e0f4843f002e 0x2a72079c4050c35 0x201430f41318562 0x24240b841358c56)) (q (w 0xecc22284271462 0xe3c09a80ff0582 0x15cc46f80ab0912 0x124424084590de6) (w 0x293c12d862b0642 0x4d630f81cf02ea 0x1f845874151840e 0xba4038815102e3)))) (q (q (q (w 0x18c41948a6d02ea 0x73c37a41518202 0x1bda0f5c459107e 0x2142098ba50ba2) (w 0x1bda11bc1750202 0x148c0f5846f06ce 0x2c411b847f0a5a 0x5440ba803900e2)) (q (w 0x1ec211bc3910866 0x1d5a135c8c7020e 0xd641c780e913ee 0x1e3c34480d70ae6) (w 0xd843be83210922 0x544042836706d6 0x9aa137c3910866 0x544042826f107a))) (q (q (w 0x9ae11b83910866 0x62c38d8a0f0991 0x2354386829b0936 0xa34137c7170e16) (w 0x235438587170642 0x2662138c10700f2 0x15fc1d9848111be 0x2142aa80ff00d2)) (q (w 0x1d5c24d88dd006e 0x1df4389832110d6 0x9ac05580c904e2 0x54408087df010a) (w 0xe441cc839b0866 0xc5c1a94037846e 0x1a43fd841300e2 0x72c080806500c2))))))) (q (q (q (q (q (q (w 0x1e52030c86b045e 0x2a145a889630936 0x9ae04e8733128a 0x27413580c303c5) (w 0x1ccc3ab806101fe 0x8c41178101102a 0xdc11b84cb0642 0xde219839102a2)) (q (w 0xa341b3826f00f1 0x286c38587170e26 0x8dc2658321006e 0xe641c8843302a2) (w 0x18659880378736 0x116203cc0b103d5 0x1c40808259040e 0x191c04281cf02ea))) (q (q (w 0x1c421980390162 0x1854030803702ea 0x216c2494037806e 0x2a404d81f080c3) (w 0x5da038c3470b6e 0xbdc276409b8912 0x2a61908026813b 0x1b2c01c813f112d)) (q (w 0x7a09fc0850dd2 0x1b3c33586db03a6 0x21d41ca839309da 0x1b6409f844d0902) (w 0x4fe36b86d506b6 0x184c0a8c0690a41 0x2a320bbc391095e 0x2ac29b804309f2)))) (q (q (q (w 0x183441f80690106 0xe0408681770f0e 0xd6c140828704fa 0x20fc1bd83888107) (w 0xd6c3c387a90e8a 0x17ac0db897282ef 0x2220e9c9b315ce 0x43c0db8a731086)) (q (w 0xc84300806910a2 0x10742bb408983a6 0x4400a872f053a 0x2234044837b0016) (w 0x7c1ad808302ee 0x4609f848110ea 0x2ac07f8819164d 0x23a2041c10d107e))) (q (q (w 0x20c30080690a42 0xc0c0088383021a 0xe4417b801f068a 0x1bc2008c35b089a) (w 0x20e0e581cf045e 0x296405980b5109d 0x1d5433e8725107e 0x21d446f83cd0022)) (q (w 0x4fc1ad844d0902 0x2e942fa4011803e 0x8f4181811115d2 0x4fc008808508ba) (w 0x19d401e82e88023 0x21411e811115d2 0x4fc1ad801109da 0x4243754011803e))))) (q (q (q (q (w 0x2264648aa30bea 0x8bc077809903c5 0x1b43eb868a81df 0x3ac375417780d6) (w 0x3ae37b86ed0dea 0xf9c457827d0629 0x21c02286dd02aa 0x2040ce819f00ce)) (q (w 0x1a429b813701ee 0x382040c01b0972 0x10405b81e500e2 0xc54143827d12fa) (w 0x234400d8b6b07ce 0x1b92020c4b70972 0x25a038c0bd09e6 0x21a04bc34701a6))) (q (q (w 0x67c1e981550082 0x1c446880f7033a 0x25c07380450176 0x12dc00d806901a2) (w 0xf4443840418226 0x13a432a4045850a 0xf4c0ce807187f2 0x95426084bf0722)) (q (w 0xe40808175030e 0x5f40b08070812f 0x12ec438864d0442 0x882038c3910a9e) (w 0x67401d864d0872 0x12c403884c307a6 0xe4080817504aa 0x250c0e2403b812e)))) (q (q (q (w 0x34e261807184ae 0x13a40ee843d04d9 0xfc41fc86ab084a 0x12e40d1894305fe) (w 0xe7c1c0825705be 0x1c406983910a9e 0x126404b84970076 0x45c08081750466)) (q (w 0x44414480fb022a 0xbc36c403b8072 0x7c240871f10ea 0x44408b810102ea) (w 0xec228811516fe 0xbe59b81110072 0x2afc49f81bb0365 0x13a424a844c8077))) (q (q (w 0x25e57484bc80e3 0x34e00d811b0d4d 0x18f41ff80b1107d 0x7c48186e90f1a) (w 0x5d4069809702ea 0x39e017866510f6 0x1b54369882b0db1 0x2c441f878c8223)) (q (w 0x2dfc31e86e9022f 0x123c300417d803e 0x1d543be830b0f76 0x6ee0ba801f107e) (w 0x7741ac824314a5 0xc8419b8a750faa 0x1df43ab89030f2e 0x6ec1ad83670076)))))) (q (q (q (q (q (w 0x21d447c86e90162 0x5f423f84eb0902 0x199407386c901a6 0x5d40178097003e) (w 0xee33280d30c7a 0x28bc43383910269 0xba41038217161e 0x8cc01c8175003e)) (q (w 0xdc038862c812f 0x21ec433801b0722 0xbc1198097094e 0x280c00d40718076) (w 0x138420640978c2a 0x6c08d88f7036a 0x25c4c7886f11d6 0x1c601d802f00e2))) (q (q (w 0x11ba03cc0790221 0x34e36c86f70162 0xd9c03c82330439 0xbc12c820701a6) (w 0x1c4063803b0072 0x5d400f848109ca 0x21401c8ae480e3 0x5d4038841310f6)) (q (w 0x2d1a017c03b005e 0x1bac37c85fb01d6 0x15b424088df0dee 0x1b740ce403b8906) (w 0x1a449186390a6e 0xec0d181ab0bea 0x2b9405c87010c8e 0x1bac37d802907ae)))) (q (q (q (w 0x6c37886ef005e 0xd14380403b8d96 0x884006816700fa 0xa6433684d50c72) (w 0x2b9410a80bd0296 0x1bdc37882070076 0x187c383803d0036 0xee29b8a8c801b)) (q (w 0x2b6c17080ed0441 0x12b405e814b10fe 0x237c24040718036 0x3a405a836e80f3) (w 0x11641b1835d0ada 0xc84042829b0906 0x26dc1c7407d839e 0x3a405a848b14b2))) (q (q (w 0x116437988750ada 0xc8404284810906 0x1c437440d3839e 0xecc5f682b480e3) (w 0x237c0f788050272 0x73c3da848109ca 0x214014820700e2 0x1f8a038c78d0036)) (q (w 0x1a429b8639035e 0x1c431e40e78036 0x8841574071801a 0x3ae20085e112e6) (w 0x18dc1a284e31459 0x15e40d185ed01d6 0x185c317847b0bf6 0x18b4318862b0c46))))) (q (q (q (q (w 0xa410383290c42 0x88c4084135810a 0x10a421c86f31546 0x237c26084c30912) (w 0x59e19080850902 0x1b54127867300f9 0x1f6042830109d2 0x1f43ca83b315c1)) (q (w 0xe3c11282c108f2 0xc840b383910936 0x120c2b6848111be 0x274441a407d810a) (w 0x1c444dd846f049e 0x139403e86d70efa 0x214248855b0902 0x4e41d982b280fb))) (q (q (w 0x59c4dd88050b4e 0xa743c386e30cbe 0x139446f83cd00fa 0x21bc04280290902) (w 0x39c084860c80fb 0x1e5c38e865f0bf6 0x1b520b3c02f053a 0x1b62044c9df0112)) (q (w 0xe44044877d1546 0x10a425984c30912 0x12640ee83c307e2 0x21bc01780e706f6) (w 0x16bc2bc848111be 0x285c014808508f6 0x1b4420c88be8113 0x2fb40b082208377)))) (q (q (q (w 0x19120cdc19f0336 0x2240cd81391376 0x1f427281670376 0x2140178adf0902) (w 0x277a03ec86f0036 0x15e44dd86d90daa 0x120423d816709ca 0x882044c86f010a)) (q (w 0x6841f5804f183a 0x12c41c880890272 0x6c0bd84bf0986 0x85403e82ff0346) (w 0x722044c86f040e 0x1f4044813700d2 0x6c103802f10de 0x2754075407d842a))) (q (q (w 0x2afc32680448113 0x6c03e80890362 0x1c4006802f026a 0xb845ea848680fb) (w 0x86c05e814b10fe 0x2b7a075c01b005e 0x133a09ac14b0336 0x18b45bf863b0b82)) (q (w 0x1f407583290c42 0x340428207005e 0x214226407d80e2 0x39c09b40eb86ca) (w 0x3ac45b864f00d2 0x1d5c393875b0722 0x13720b3c01b005e 0x193c05e887f021a)))))))) (q (q (q (q (q (q (w 0xa43b281670436 0x17f20b3c01b005e 0x21407388b7023e 0xbc38687270eb6) (w 0x1b4c32780b90ec2 0x189c0b38b53042a 0x81c006807100fa 0x189c242801a801b)) (q (w 0x11456b4071801a 0x6c118815d0c9a 0x594489833a80fb 0x266c4c2822112c6) (w 0x13a45ea89ce81cf 0xc0420480470c7a 0x2b4c5338798823f 0x87c0738637023e))) (q (q (w 0x18843168219161e 0x34038807d0652 0x2b4a006c02f040e 0x285c49540718a16) (w 0x2e041c88615080a 0xd14274863d16fe 0x18dc18086250c62 0x145c31e407d8c5a)) (q (w 0x34038807d01ce 0x1c6313802f0652 0x1c603886310fd9 0x6c03ec06901a1) (w 0x44c0408040823f 0x6ac0ee404191a2 0x2d2438887870c02 0x11742e084c08103)))) (q (q (q (w 0x114c3b080b904ba 0x1b4c3b283650ece 0x11743ab870d07b6 0x2c020b3c01f005e) (w 0x1c0058009029a 0x6ee533801a8337 0x88402289210035 0x7d20ddc0710376)) (q (w 0xfc404041c5857e 0x1e2c1ad84b916d6 0xc0c46487cf09da 0x24740fa41d38c02) (w 0x1a40e78a730272 0x1e2a0f1c48109ca 0xd143e7835b0082 0x11ba0f2c77d0eaa))) (q (q (w 0x79406880ab049a 0x13940f1878711d2 0x20cc08980690902 0xbc388877d0052) (w 0x1eb436b81bb0dea 0x74c063800d0036 0x1eb441987550efa 0xa4017800d0036)) (q (w 0x2a8a068c0c70376 0x191c3228663138a 0x1c7c46f835b06ca 0x1eb441986550902) (w 0x344017800d0036 0x40406381bb0052 0x2dac32f41d3821a 0x16bc1ad8363085a))))) (q (q (q (q (w 0x11ec38f858b0496 0x18fc3228bb507ae 0x68c01488330c92 0x7242a2879483cb) (w 0x12fc214817b0d02 0x87624486f283d7 0xc84113875703d6 0x1b64419879d039e)) (q (w 0x34437b800d0f5a 0x6c06381bb0052 0x2ac0e241eb805e 0x6540978ada838b) (w 0x71210fc06d00d6 0x7160d080ff0272 0x3400d87ad03c9 0x21cc0f580c70376))) (q (q (w 0x4c402441e5805e 0x87c05180e101ba 0x6c03680fd032a 0x73c0f281c50263) (w 0x3400d87ad1066 0x74c06381bb005e 0x2954441838a832b 0x71636a86e71102)) (q (w 0x12e423d85af10b1 0x4c407f80ab038a 0x6ec014802f1066 0xc0c09f81d301a2) (w 0x6c3d685f30da6 0x19140f580c7001a 0x3400d87ad032a 0x11b43784195818e)))) (q (q (q (w 0x71637585f50212 0x1c1c261817b09c1 0x4c40d081c50722 0x7ac0ca86fb0c8e) (w 0x3400d87ad1066 0x74c06381bb005e 0x22fc0b68a8c8263 0x6c0c980fe82db)) (q (w 0x2dc05d816c832b 0x4c40c88193032a 0x3a098c1d30036 0xa84240419182be) (w 0x6445be812f039e 0xbc00687ad1066 0x6ec01480d10642 0x2ec05b80ab018e))) (q (q (w 0xf3c02240d18036 0x25f2068c0d1008b 0x2ec0b680d10dde 0x6c02280b701fa) (w 0x291a068c0c70376 0x74c09880e5005a 0x6c3d680410972 0x1952016c0c7001a)) (q (w 0x20c409580a30302 0x3840728a47031a 0x3400d83d703a6 0xb406381bb0052) (w 0x10c072416d81a2 0x5340cf81310226 0x31c006801b00da 0x21cc38f86548323)))))) (q (q (q (q (q (w 0x63409580a30327 0x3840728831148e 0x20cc1eb81d302da 0xbc006801b0f5a) (w 0x3440c880c70376 0x386068801b00fa 0x65c06e8a4707d9 0x43429b80a300d2)) (q (w 0x20cc0c940dd8036 0x1eb4070835b00fa 0xbc06381bb001a 0x4ba095c01b01a2) (w 0x2fb4095883101ba 0x1f40e980ff032e 0x6c07080d112b6 0x2cfa068c0c7001a))) (q (q (w 0x5340cf81310226 0x34600d80d100da 0x376036814d0341 0x1140ce80f70261) (w 0x392070c01b01a2 0x1a2c13d80490022 0x2b7c051813302ee 0x3ec07e82bd00d6)) (q (w 0x193a008c01b00d2 0xa32024c8331492 0x4ae1bf867105ca 0xd6c1a0804911ae) (w 0xd94024412f808a 0x39434286630caa 0x44439812f005a 0x3ec07e8131057a)))) (q (q (q (w 0x34406e80e100d2 0x340dd87ad0052 0x11401780c70036 0xb65c780488023) (w 0x12637b85011051 0x7c5bf84010609 0x16d4044844281a3 0x1d5a044c40112e6)) (q (w 0x81c5c040dd9712 0x6ac29885fb07e2 0xd2070c47b0b5e 0x175c301403580de) (w 0x38409a8a2881cb 0x22455380dd01ca 0xd43ff804516fe 0x4c60228134825f))) (q (q (w 0x1dd42ae80571591 0x1de413f808909a6 0x1740d2869d045e 0x1d4c18181310d6a) (w 0x1dac31480290bfe 0xd400887ff0ed2 0x83c2de4135805e 0x3d20b6c6030f36)) (q (w 0x12641c8818f0aa6 0x11ec276844d0af2 0x18b207aca9b0ffe 0xd43ff80f502da) (w 0x2ac02e84d281eb 0x13b43e187570c06 0x5fc24c892d08fe 0x5b404480f482db))))) (q (q (q (q (w 0xd43ff80451536 0xf4c4e74089825e 0x1adc35580030462 0x22409880470d92) (w 0xbc00887ff026a 0x3ec07c89588113 0x13b207ac83315d2 0x1ffc32884010932)) (q (w 0xbc04480f50022 0x13d40708620825f 0x34406e80e506ce 0x13b209ac01f0ffe) (w 0x26f20bbc5eb0606 0x184c2a8818d8722 0x17cc2fb83210162 0x5dc3dd86010c22))) (q (q (w 0x1d9a0bbc839003e 0xc8405880eb031a 0x1b4c0b387650de2 0x5dc3aa870d0c4e) (w 0x1ffc09a812f1072 0x22407a801f0022 0x20fc3be40eb805e 0x18b400f86d90162)) (q (w 0x3440708aa6825f 0x1c4c3ab8603025e 0x443ff80f501d6 0x16f2068c089005e) (w 0x18b436c86030412 0x17da075c7ff0e26 0x25cc2f586110622 0x126418183910c26)))) (q (q (q (w 0x1ffc276844d05ee 0x29543f3855e82cf 0x1b4c2fe822d0412 0x59c3aa870d0c4e) (w 0x240444b80eb026a 0x1ffc044801f01a2 0x1262044c02f0022 0x13b2068c2f712e6)) (q (w 0x8f409780eb847a 0xd6c01787ff027e 0x44044838301a2 0x25cc2da812a826b) (w 0x5b4023412b91ae 0x8844f984e082cf 0xa3c1f889ef07da 0x17c43618a590a9a))) (q (w 0x59c54d88370d6e 0x1140958131125a 0x15e443b8135006a 0xd6c01787ff0746) (w 0x44044838301a2 0x2cf 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,475421568967067424878857019424),(4,15302230151),(6,127006009090072),(7,15302230155),(8,15503401075),(9,15302230163),(11,139104395567159),(12,83567246057496),(13,1425561),(14,12986944727089064566861),(15,1491030),(17,827042477460455760500823244872),(19,846849518089030855946956030024),(20,1523798),(21,127242025229758921382625287),(22,72542633564371651669458976),(23,15503728755),(24,14942272563558670942214),(25,136903225057464),(26,127006479409216),(27,1139532211961094177),(28,16980123835),(29,58639359318884576983597190),(30,12416393279),(32,9187451427394153554065),(34,1892581),(35,11677450286),(36,8855274908478320623648),(37,6493974573458757107846),(38,96768768655499),(39,14832722063),(42,1099002566376079474),(43,50033551073355),(45,869292046471782415),(47,5050854837628040146489009100734579),(48,2744382),(49,12281446447),(51,6494042131851751071879),(55,105565397712943),(56,1040434328461271064),(59,29319366003986467389644817),(60,3039294),(61,14026924169),(62,96217536315537),(63,911198830800867222780734087185),(64,72542633546336358948880464),(65,63227153539123),(66,516155),(68,1040450272990724211),(74,129205704024239),(75,106113610776600),(77,115456573587507),(78,941305654340468768),(79,116009685147786),(80,1121528813870416080),(83,87971467559058),(84,6937391256114866212516770131591240),(92,1139543208486658103),(95,6863013050369298194547),(98,7140235153751439452691640003190854),(101,103367400738063147178860569),(102,134155586650226),(103,933974),(104,1121523312620601425),(105,1349351631017102486082775200851253393971666978),(106,1925292),(107,3514711),(109,1135044002946228257),(110,10201276494),(112,376367927381035982072670584849),(113,468430992538320934),(114,684626314170916880),(115,9187564043223696777331),(117,7083986621852203540512),(118,623992812714954037216830398614),(119,8117409665628817825907),(121,9335174024612338540658),(122,8523260553249638703167),(123,1026918033564770446),(129,1139547611097399374),(133,100949475338882491699814414),(136,1080963972033134646),(139,76166569783223191328972825),(140,134155586912370),(141,869290946961055897),(142,869295894763380881),(143,10268885137),(145,1630431714076123171),(148,873790146729820294),(149,75264524642111066941554832),(150,873796743799586950),(151,6715299453201998872638),(152,1040432131049119859),(153,873793445264703622),(154,1040431581293052019),(155,125356071026830),(159,119309226369078),(161,1324087980348203014),(162,1324114368627269638),(163,284758551601733291994249576486),(167,72544035498902456233623639),(168,1085481871150940305),(169,8486344547653704138899),(170,126456052375686),(173,2435231451799701569542),(179,8523188474760785567831),(182,4868231434456352004544062372044832),(184,1085473623807033368),(185,9298240006267967234221),(186,1581239),(190,9298276005922961514558),(192,1116978476005138519),(194,13208332681419566997542),(195,1139547611298463896),(196,11142342363015744405542),(197,8855301930079440609313),(204,792729753094504463),(205,1085494519091552391),(212,139104932872306),(217,75264524642095671027277939),(221,127006143307800),(223,1035911484024758359),(225,1080925488857841736),(230,129208120270962),(234,1751962931102638098),(236,102816619585650),(237,100617327632498),(238,508963937866727472),(239,102266796662930),(240,8523413684433464967307),(241,596739995343772621286876340279),(243,1139547610694393970),(248,124258908258418),(253,106389641527145023645417497),(264,76473745668177118855872626),(265,3948013103325702045758),(270,1103445136127803442),(271,1040428832446890127),(272,15705333875),(277,71032730672954528108724358),(278,95662746558487),(281,139104932995265),(284,1932160244524965910),(285,140212952488993021333735047606758491209734),(286,12885418039),(288,13355924648408021327914),(293,74959156637155004191850528),(296,1116992773615525945),(297,11806208975238511067168),(303,1139547610224623730),(316,14794739153262386675778),(325,34155991763780352463994912),(332,8523413677836462317741),(333,4169401060405654708286),(335,977396031527518352),(336,8539466439743022005193428015923222),(341,1121528814205984944),(342,1121528813869989969),(347,8560036900521772703815),(348,134705409581170),(350,55616491349509745386061958),(351,2547774),(356,12987052816778052313120),(357,15705284811),(358,13691871370),(360,1630361895557537869),(361,1504253408134668358),(365,100616052613262),(366,7564079388915934544008),(370,1121528813870227632),(372,12953518237),(376,454633859402235799525011484646539853447182),(381,34155991687204313848209440),(383,15302271147),(386,8560154041395446489175),(387,15302230130),(389,1409114),(392,76472675203001115533099033),(395,58035154640940006470066199),(399,8296332496021207130562548075782162),(403,14228807826),(404,105563317084184),(405,139104396075234),(408,13873626949019069382712),(410,7859263322892843270280),(411,106114483200145),(412,75264524628593670587252920),(415,9187564043223495475352),(418,4169401058206027333664),(423,1139539910891774090),(441,12953542816),(445,9187505488733100589209),(446,12618009843414642122777),(449,16644776088),(450,7626485626920758319577906935300162),(452,8855256894083166822423),(454,1103511113335955627),(459,30226576990133590396829762),(462,1139547609016713330),(465,1585320401054597152),(466,1585320401323098144),(467,139104933027954),(468,1585320401323098192),(469,1693419988130136120),(470,1693419987324829752),(471,1585320401323032608),(472,1693419988130267192),(476,194621209362531),(477,194621209395299),(478,134704335839346),(479,16443138220),(480,15436898419),(485,31435871654542306642878486),(486,24831221861),(489,1941675),(492,481939041164967978),(495,1657386792527921232),(503,767592648161838583403851997206),(508,102266796621887),(509,132506990485680),(510,1621361843598311496),(511,138548666441817),(516,4169256928722756689952),(517,9150670557827942711496),(518,1117024664487215270),(523,1657386792527921200),(525,136905641074802),(526,34760417753075723381891134),(533,117269494288334069109948482),(535,16711688345),(537,704545),(538,1657386792259289136),(539,13872496542212319518776),(541,1058458625931321514),(544,75264524556531677361733805),(546,1139544862251368625),(547,87971199066247),(548,1134986276236550159),(550,436899747295903776),(552,12483526719),(553,299615645240530842604924239904),(554,1017928977057505394),(555,29319698112943136233275424),(556,279253966913945622),(557,9187564043225643262066),(558,639039),(559,1135035761440448555),(560,3800425643785434152982),(569,4746653355891892928799458470846522),(571,70730646472210497646608434),(573,3383358),(574,544999332492329016),(575,3539006),(576,3440702),(577,3407934),(582,204517015437396),(583,12953428113),(584,3506238),(585,3473470),(586,1080947479962918993),(588,16107307089),(589,3948017612972844769342),(590,101167351881842),(591,138555110105300),(594,277330306792439746886575341625),(596,113652751966364216383438932),(597,139104932954226),(598,1040433780785995891),(602,1121530462466408600),(606,16912957503),(611,134155586928754),(614,3383355),(615,76472675203001665288912952),(616,124259378307186),(617,1072111387911702669827462397966),(619,1751936541212688390),(620,8633913992245169733770),(621,9187577556224219463794),(624,15302230183),(625,27448344610),(626,3449143),(627,13577312604387052888081),(628,436899746759032864),(629,3547439),(630,436897547735777312),(631,544992735422562360),(632,4243233078742872473638),(634,1080947480969617497),(635,9335174029561348628594),(636,84122707042443),(637,1058472368484507787),(638,522480785270915134),(639,128653061865561),(640,837753100084912186),(641,12064621030353373036610),(642,1139547610090455154),(643,3187043),(644,27112800290),(645,12550791341),(646,3186983),(647,8855139770254943256638),(648,3350823),(649,1135043460707270770),(650,1058473471284674674),(651,1139547061341233267),(652,102816619511922),(653,842274297670320242),(654,13651644583309428244530),(655,26599578134329822517215302),(658,138555109695602),(659,11142315338119512449038),(660,1139547610493157490),(661,8338874179505261527154),(662,3547447),(663,1531947),(664,13577312602188029632529),(665,569511057688933808552142848134),(666,8356949506672030896337829201444889),(667,86321931640974),(668,1139543209829310579),(669,103367400792108542871592982),(670,3547457),(671,139104932823154),(672,247615514129579597174357114886),(673,3187015),(675,11806425149669892284448),(676,14942313105852063088706),(677,15052993570294320398402),(681,139104395952301),(684,13577348635934797389872),(685,3514703),(689,1139547609419415666),(693,3383643),(694,3416411),(695,124256760512626),(696,1139547610694869106),(697,3514715),(698,1116998270368808993),(699,1035908187906162790),(701,504460889471647778),(704,139104597450925),(706,206716307021912),(708,103371643863014263818477614),(709,544971292731113504),(710,9187564032778806075537),(711,7158165463547801387146),(712,3579060206902842753046),(714,106394622413788640529014816),(718,3416427),(719,8892389114797782065294),(720,1540294300586934339),(721,1085495065290580110),(724,1080944184179867760),(725,1085494517279621265),(726,12322861933837510909966),(728,12618117935304398225478),(729,9335043359741414195256),(730,14295900304),(732,1053968764360220768),(733,9335174029561080250482),(734,292764765259038737),(736,995348849868914720),(737,103371643597288691664085014),(742,106113610752145),(745,1053922586415644778),(746,299615645461887267889878343702),(748,15705358563),(749,139104597401714),(750,3579082729848245305369),(751,12550856818),(753,8855504614606821916816),(754,107214867447922),(755,1932092074401251350),(756,1544791853705740358),(758,12986944727088460570656),(759,122408203798455938494070850),(765,292768064398032928),(770,16376160370),(771,12323479009999991726094),(775,1139547610090733682),(780,1139547610090717298),(781,1139547610493419634),(796,8523183987107499745395),(801,103371643597287042329468950),(806,1859756),(808,9187523502581048852632),(809,22951780374),(811,127008895680684),(812,16912425049),(816,1058472917434712178),(819,842273747377414207),(820,35365286531782856464203842),(822,136351924822074),(824,136905372786883),(828,284755528844462396549617623062),(829,15302287532),(831,80273610948686),(832,3984978655114472964138),(833,15302230102),(835,80273610948698),(837,80273610948704),(838,12765867561265159356490),(841,36573880323514957749043234),(842,32342566113845914806902846),(845,12987642818567015628832),(847,134155587002482),(849,139102516387954),(851,2064556),(852,1135035756676178019),(853,12483674158),(854,56524034345510701504708722),(857,1121499123901980838),(861,7545972555181855351556413193879634),(862,264948790447315183715521740814),(866,8275470735617547397922289581555737),(874,12214255649),(878,37886933117996584294901853285038309510),(882,1121496924475826326),(889,522480784197009458),(897,1121520566325100658),(906,16644407385),(911,5756032722675941490720),(923,14832787602),(924,136355548889177),(931,1117021915707727986),(932,7084391998051845201983),(940,4464634531777159290905),(945,522480783928574002),(951,1026923531123081358),(960,626472923923384135057493393522),(964,8671010148424275583090),(968,7084369463005371957271),(972,1053969318680060019),(976,15436447846),(978,15704883306),(982,1040432681274695833),(989,3579064710501731868689),(993,4243147497705031598102),(996,100616455217266),(999,4464548962835691454496),(1000,1058472917166243954),(1004,12322934001327489499206),(1005,12323542065895017365574),(1006,1026942225639678146),(1007,864793393237540897),(1008,132504104575136),(1010,1117019159009239136),(1012,1080969475363045439),(1013,3449209),(1015,13208386729564038815782),(1016,827016490425706836343770366006),(1017,842269347720290438),(1018,614090803521092542702476001312),(1019,15302353035),(1020,1040432130981716083),(1022,626468388754252941686706233398),(1023,105563317993505),(1024,4243237584543737692202),(1025,3689727158896883679266),(1026,111829881506892948957519927),(1027,3481959),(1028,136345482371159),(1029,4464634545523806371902),(1030,129205167079599),(1033,13208413754460270772294),(1034,83569393803297),(1035,842273744894345302),(1037,105564660236321),(1038,247614305093061503704348770338),(1039,828762948495417479),(1040,203417369329699),(1041,34155733468823776722993184),(1042,594281947880028659127553613856),(1043,111829881547431942942285874),(1046,13873068541700488462426),(1047,279805582297415733728296304662),(1049,105565600006207),(1051,102266258858047),(1052,1116998272919207993),(1053,1751929944948400134),(1054,2809918),(1055,4243161012903638188054),(1056,126456722677824),(1058,36574175493948582075613232),(1059,132506923163821),(1060,139104596893867),(1061,1139543212648366288),(1062,2028481148843671343925058345254918),(1065,80273610948694),(1066,3514721),(1067,279803768576604373966018437152),(1069,3481935),(1071,138548264124550),(1075,1139531664957218976),(1076,1040432131049119914),(1078,109412029908202684592807978),(1080,127558852821192),(1081,105563586428961),(1082,3449175),(1083,3383639),(1085,106114617548960),(1086,12282331286),(1087,1040432131183337622),(1090,1116998272918749241),(1091,1409110),(1092,14315123807345938333762),(1097,1085463728873414798),(1099,105565331505215),(1100,76469022621574281231319096),(1103,3383631),(1105,34155733468823776454246414),(1108,1121524407836917846),(1113,2941271),(1114,136352328261695),(1115,105562780581921),(1116,1044962120432017583),(1117,1040432130981970062),(1119,15503745190),(1120,129758144053323),(1122,7084333430913241235519),(1124,864770299802632225),(1126,1053921484755968033),(1129,102816686727315),(1130,864774697849143329),(1132,3481969),(1133,106115355648058),(1134,1053947876122378273),(1135,3449203),(1136,132502963200105),(1137,108202698242195238399959087),(1138,132503030603866),(1140,131947905630289),(1141,136352395165848),(1142,450396248902615046),(1144,106389936675052950703570969),(1145,3416435),(1146,287236849531992826346637615142),(1149,9335151506611986882733),(1150,1085494517279613073),(1151,1121530463808970968),(1152,105565331505198),(1153,1409120),(1157,1139543212648317098),(1160,1139532215182966941),(1161,14027415690),(1164,3481963),(1166,10738581527),(1167,129204495949899),(1168,15302353071),(1169,1040428282691068039),(1170,86321931649169),(1171,102266796605503),(1172,10738647055),(1179,3449191),(1180,1026942225639629000),(1182,1026921882392559766),(1184,827016490425324027076103684110),(1186,7158178969948368552070),(1189,129204361674891),(1190,12987016787981637378080),(1191,8486326530506415587462),(1195,76473450479740094625972418),(1198,12987016787981636993041),(1201,15772115083),(1206,2028466290842674116885172300431366),(1208,100063276326966),(1212,132502963167313),(1213,125357278978208),(1214,69823878671836992849109138),(1215,100066296062006),(1218,1121528813870399661),(1219,7302553858654636807934968194465862),(1221,124806851911818),(1222,100949475365906288218857546),(1225,1121528814205984976),(1226,96718234826095207838384153),(1229,1121528813870252205),(1231,9187564045425672847533),(1233,596747853951963501626255376520),(1235,4464548963385447268384),(1236,2028466291749516073565333873770502),(1240,824254399454986286),(1241,12618009843415447429145),(1243,16617195862012337906097615151594356742),(1245,11437499272096421175334),(1248,56219515188052594310389774),(1251,132502896615563),(1252,1085496716772614289),(1254,103375480398456633684475911),(1255,16980475997),(1256,34088149114895),(1257,16980320469),(1259,12618036865563303231567),(1260,139104597450957),(1264,864774697312247872),(1265,8412544060559849742471),(1266,10738704477),(1267,132498466873425),(1268,873801143792361611),(1270,31133529501159257752748050),(1274,58639802162356030840946826),(1278,7084346957653296545808),(1279,136902150979737),(1283,76473561164692741804105885),(1285,136905572950073),(1286,69822365953250156289835071),(1287,8892357580805304238225),(1289,139103993299117),(1291,139101979648157),(1293,12885426239),(1295,842273746773524627),(1299,136128068501605072126751667837006543773702),(1300,864786796168028223),(1301,103367400792108542938767439),(1308,1121530462130856089),(1311,1751936542353670150),(1312,100617260572735),(1313,56826525286097205461726660409856114694),(1317,1080966727188471920),(1320,15906332845),(1322,12618090910408166268950),(1324,12618090910408166268998),(1325,199027308986435),(1327,16644407416),(1329,1116992773347090489),(1330,129205167079563),(1331,15772115119),(1335,1085463729074946190),(1336,14564352146),(1337,1085463728604979342),(1339,129207784259722),(1340,222109201481812),(1342,105563317551137),(1343,9150670557827942441133),(1344,16376365152),(1346,873796744135131270),(1348,138554169221195),(1349,1040432681274695830),(1350,7158124910807975280774),(1351,1085492866535792815),(1356,842269349196734606),(1357,12885418031),(1359,28724166703),(1360,648571678695759951),(1361,111829918476942290041921591),(1362,132506923581615),(1363,131951596798041),(1364,129207784399023),(1365,9150422813657874776121),(1369,8671005642625155195053),(1370,100615448510550),(1372,1058472368484516015),(1373,873799495061913738),(1374,8633913992245639692430),(1375,1121528813870416044),(1376,84122774093914),(1377,9150665990447110275104),(1382,12322888959833724805134),(1383,109411734719758510718410799),(1385,864786796167815192),(1387,15302230187),(1388,68460353465172287663972965957287526432),(1389,127008760971398),(1390,1139543212648366256),(1391,125356138160300),(1394,12483657786),(1395,846820506821127387566534443087),(1396,102816552321087),(1397,1135012665723461657),(1399,6862977020473640075402),(1402,1080969470195408960),(1403,837758051913515024),(1404,279805582297415733729571758112),(1407,13356212883732445225039),(1408,8892204438074592379026),(1409,1035927981665935530),(1410,4665404862538723675837768451358734),(1411,34760233285634986286137366),(1412,886401642377635721902182555727),(1413,56523739179593322934091839),(1414,138553900851271),(1415,11543969816),(1416,8356949506672030891834229574074393),(1418,864774697379110967),(1419,9335169526511208620205),(1420,1139539913509019818),(1421,74962256289176073404088382),(1422,105560029061184),(1423,1139539913509036205),(1424,85770027606041),(1425,12322906976431257542670),(1427,96217066496016),(1428,138551351492671),(1429,105564794617919),(1431,106113677402193),(1432,105563586494497),(1435,16913014945),(1437,2028466291749516073564784185065478),(1438,87971199041671),(1440,87971199082638),(1444,105565330817087),(1447,8634112156672665083962),(1448,105564793995327),(1449,1409102),(1452,1932087675817869326),(1453,72846414752945283790135462),(1455,130303873360038),(1457,229),(1458,436884901674221593),(1459,1932092624492707862),(1460,13355929156955920621615),(1461,1121528813870317752),(1463,129758144512204),(1467,74959009283906837427200087),(1468,10201538649),(1471,16644243545),(1472,127555698098265),(1473,8671010148973494411327),(1477,70730536107031019956355210),(1478,1053925882802675799),(1482,7181434955),(1484,108208048433037489553850406),(1485,75264635363083714307678358),(1496,1941691),(1497,138548129570897),(1513,132502896590993),(1514,1067480117562171565),(1520,837770698042949747),(1522,102816284008587),(1523,139104865444023),(1527,1121530463808970936),(1535,9335137998015148195985),(1536,87971467567251),(1541,96768768688143),(1550,129206173704365),(1551,132503030603862),(1552,7674633759716457717902),(1560,1103499017432834196),(1565,7852630112),(1568,76472970760795992041562269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2075367 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4c02e80570b59 0x59c35a87690bfe 0x1ffc1d18579113e 0xe0c09880d106b6) (w 0xbc09a80890022 0x1ae45a8816c80af 0xd4095813100ae 0x2241ad8383026a)) (q (w 0xbc00887ff008a 0x20fc05584d280af 0x180c097805d08fe 0x1ffc3be87130eae) (w 0xf3428180a880bb 0xc3418483930b42 0x113406b88df0606 0x22654f848109da))) (q (q (w 0x17f452c82ed09a5 0x20fc04480d70156 0xf5c54f847f09da 0x1dc30040a9806a) (w 0xd405487550c56 0x18aa054c05d0ffe 0x34636b871116ca 0x35c2f589b30be5)) (q (w 0x3441908a9f0112 0x1ffc1eb805d0152 0x17fc03b875280bb 0x44387876b0c52) (w 0x1bc3284077805e 0x2dac20082070b7a 0x1741ad8b7f01ca 0x1ffc0bf81c700ee)))) (q (q (q (w 0x15c0d1802f0022 0x1be0d88abe80bb 0x1ffc07280e113c1 0xa428581c880ef) (w 0x3740378aa700ee 0x44022802f16fe 0x1be02e804700ae 0x1dac3a983450ee9)) (q (w 0xbc03780110ffe 0x21d415b80ca80ef 0x12041f885fb0296 0x1df4389862d025e) (w 0x2263ff834503ba 0x14f4545820704a5 0x160c05583890153 0x18dc38e83a30cf2))) (q (q (w 0x1b4a065c7970f0e 0x3ac2c180ab0152 0x1c3431383a30cf2 0x32c04487550eae) (w 0x443ff849900ee 0x11c02b81a3005e 0x2d4a03bc06f00ba 0x17402380770362)) (q (w 0x2afc41c408980ae 0xc0c33c40a98bf6 0x1c4431085f70f22 0x1ffc022812f0152) (w 0x22fc3fc8aba8153 0x81c2fd40cb8296 0x22405480350196 0x68c01780110ffe))))) (q (q (q (q (w 0x11c03b81b100de 0x6c4341805700ba 0x11402e804700ee 0x262c56d405d80ae) (w 0x13c261406f8186 0x22ec5ea8c1d01da 0x1bc43f82ff0cf6 0x1143cc814b1296)) (q (w 0x39c5f3406f80ae 0x71c41b86c90382 0x286c54d805700de 0x68202bc02f00ba) (w 0x3e45c18a0d0ffa 0x2ca45a4897f01f6 0x2a6c02b89011066 0x15e017805d047a))) (q (q (w 0x11401780f701e9 0x3da02ec05700d2 0x1be02b8069008a 0x122016cb310059) (w 0x43c07f40498fbe 0x2a6456b407780d2 0x1a40ce802d0113 0x191c15f89ba805b)) (q (w 0xf4c15540a99072 0x2a432240cb833a 0x1dc034819f0272 0x4402b805d00de) (w 0xb40658089005e 0xbc037819d00ee 0x15c0348011008a 0x176491804a805b)))) (q (q (q (w 0x1de30e83670221 0xb407c806f00b9 0xb602b801100d2 0xd1202ec0770db1) (w 0x8b41c4879d06b6 0xa840c384b7062e 0x201455183b30912 0x237c1038b150642)) (q (w 0x7c02e81cf0902 0x4401688970092 0x10241c4406f805e 0x1bc22c83170f22) (w 0x1744808049039e 0x7c017802d112e 0x26cc38940498022 0x2c54104806f8642))) (q (q (w 0x1be037871080ef 0x404598839101dd 0x2a9c4b68995071e 0x20fc06e836b06c2) (w 0x14f454f85730642 0x11640e8812508fe 0x139405881f30276 0x22600f805d0902)) (q (w 0x1df446a81fb0f0d 0x1dc03780890eaa 0xf3402e804900e2 0x120406b885511be) (w 0x240400f8011153e 0x126017802d112e 0xd9c0d182ad0f85 0x7c3be88d501a2)))))) (q (q (q (q (q (w 0x7c182883e80bb 0x225c00f80b100ba 0x73c10e405d8802 0x18ac30f8bef0642) (w 0x4402e800d0376 0xbc0168897003e 0x4fc328405d8092 0x44024840100ba)) (q (w 0x17041884049805e 0x1b5436c86e700bb 0x11c44d9406f8d9a 0x35c3f5877d105a) (w 0x2a7c240883f08b2 0x7c03780b116fe 0x20e45bf88971202 0x18ec44c80d280df))) (q (q (w 0x185c317861d0c3e 0x6ec31086270c56 0x5f441c8b7f003e 0xbc01688970092) (w 0x1240be806f0022 0x44017802d112e 0x1d94083805c805b 0x145c52f40498eae)) (q (w 0x10dc4db405d8622 0x11341c786890f36 0x2b402e8391006e 0xc8441f8a59015e) (w 0x172037c4810fd6 0x1bc3be85dd0722 0x1be1888ac280bb 0x1bc08385b30f35)))) (q (q (q (w 0x1134204879680df 0x1740378391006e 0x12454f857301ae 0x741c9881c80bb) (w 0x1a843a58a590bba 0x174107878b0f36 0x215446f83cd0092 0x2dfc54f848101ae)) (q (w 0x102404e8ad880bb 0x83c3ce810708f6 0x1765bf805d0fa6 0x11ec27682f70a69) (w 0x1d4c3bc83450eea 0x2dfc02e876b0866 0xbdc60f846880bb 0xd1427687751152))) (q (q (w 0x28424a406f8866 0xb1c35d407185ee 0x1c42748023070e 0x22242e385070a86) (w 0x1bc1ba837104f2 0x156c42a88df0bda 0x1141eb8a9f0902 0x1dac3b687290942)) (q (w 0x221a011c7530866 0x1be01487f7069e 0xd402e80230ed1 0xbc0088057005a) (w 0x12240c387cc8047 0x72c01386f3068a 0x2ac44482010a86 0x16841ca83930546))))) (q (q (q (q (w 0x11342768a5914aa 0xc841eb8367020e 0x1e5c2978188804f 0x9c47484ec80ef) (w 0xf3403b8367020e 0x11fc06b88df09d6 0x1acc09c8a9f0902 0xb401a805d01ce)) (q (w 0x1de011802f0022 0x13b417b899b11d1 0x2263be8367020e 0x2a0204ec1bd067d) (w 0x88c3798489096a 0x9c3cb86f70312 0x35c46f84eb079a 0x27454f848108fe))) (q (q (w 0xc8403b8be10272 0x4402b805d0112 0x8c017802d006a 0x10e401b84c2804f) (w 0x267c3cb84090f3a 0x1e5c09c818880ef 0x1e544c28adb02b2 0x12b437b80770442)) (q (w 0xbc01680350022 0x29a03bc47f09d6 0x404598822f03ae 0x1dc07387970812) (w 0xbc01680350022 0x43c4b6868c80ef 0x197c17e80af015a 0x13b441f85730726)))) (q (q (q (w 0x1a643d38a9f089a 0x10241b383210ec2 0x16ac0d940a7820e 0x8c0448077014e) (w 0xd4008805700ba 0x9c103802f005a 0x2e54212879480ef 0x404598868d0582)) (q (w 0x29c54f85fb0ae6 0x68c0de82ff02f6 0xc84013820700ee 0xd402e80450112) (w 0xbc0088057005a 0x193432b40238046 0x8e0118027808a 0x52c0348639026d))) (q (q (w 0x15e0168057008a 0x18dc05585531279 0x253441f83910c7a 0x3104587405d874a) (w 0x12dc34d8405092e 0xd6c5bf80711702 0x133430a857900ba 0x18ac31286290c3e)) (q (w 0x6ec194862d0c4e 0xbc0238023001a 0x15c0168011008a 0x29444e78002801b) (w 0x2a6c35b86c9106e 0x15c5698b51020e 0xb401a8011001a 0x114a001c027005e))))))) (q (q (q (q (q (q (w 0x1242006c20b06ca 0x19643e940118bce 0x752013c4c10047 0x7d4049842b0452) (w 0xf642b9852d071e 0x18f2016c49108fe 0x46c56f40458a7e 0x2d8c146405796c6)) (q (w 0x1de5b1897c80bb 0x3a009cb630025 0x2d8c004400f96c6 0x2265b189568013) (w 0xdea053cb630fb9 0x2d8c49c40a996c6 0x3465b18ade8197 0x2ffa069cb6313c5))) (q (q (w 0x2d8c56b40e196c6 0x3ae5b1830681cf 0x2482076cb630edd 0x2d8c2cf40ef96c6) (w 0x3e65b18a0e81eb 0xce2092cb63026d 0x2d8c17f412b96c6 0x4c65b184e0825f)) (q (w 0x2a3a09acb6304bd 0x2d8c3c0413796c6 0x4fe5b1897a8277 0x28207bcb6301ed) (w 0x2d8c36e40a196c6 0x5b65b1819a82cf 0x1ba038cb6300e1 0xc641ce406f96c6)))) (q (q (q (w 0x116406b81cb06aa 0x1ffa0bbc0b10922 0x94c02c8101010e 0x69c29e84eb0a4e) (w 0x10fc5b487970b4a 0x1934389804702f6 0x5dc36c81751172 0x17431683b30562)) (q (w 0x29c054876b0c1e 0x12cc103835b067a 0x1e541d387330a52 0x12ac1738429010a) (w 0x244432a40878a7e 0x1bdc3998087080a 0x176402a40878a7e 0x5f617882f282ef))) (q (q (w 0xf620c4c0390e9d 0x9a413286ab02b2 0x1c920acc6ed010a 0x55c0ce805905ea) (w 0x98c24883d90ab6 0x6d4042826904ca 0x5660c486ed02b2 0x156c0ab8c0b05e9)) (q (w 0x994131849107b2 0x264c3a5418d84d2 0xbdc03984290b16 0x167417a82ef14b6) (w 0x98c24884830ab6 0x8f4384840f04ca 0x68c0db85f902b2 0x63e0ac823d031a))))) (q (q (q (q (w 0x6c3988b650c45 0xf642ad82f50306 0x9a41328263153e 0x7a4480823d0e12) (w 0x5663928159031e 0x1d3a02bc1b500ad 0x56439f81cd0656 0x212c3a741598006)) (q (w 0xf7417b818387e2 0x159442d880705de 0x63e134826504c6 0xf7207ac26101e9) (w 0xbd42ab89370306 0x9a413280f500b2 0x2b743a740f584c6 0x94c08487308307))) (q (q (w 0x6d40db87090bf2 0xf741f881830346 0x15742ab853d126e 0x1c9407a82f705de) (w 0x1cec134826504c6 0x201c24940f582b2 0x9a40c8c3e50307 0x3d4357813d04c6)) (q (w 0x194a07ac1590e76 0x120449b83e503da 0x56439d826904c6 0x56439d8725031e) (w 0x4f40c840f581ea 0x1bb453386ae827b 0x3d607a8085048a 0x62437680850319)))) (q (q (q (w 0x63607a873f036a 0xf7417789e70829 0x124c49b885b1232 0x9a413282630902) (w 0x56439d818d047a 0x3d639280f50e7e 0x3d435782450279 0x9a413181590e76)) (q (w 0x4f63ec873081eb 0x56613382630b61 0x4f20c6c61b0e9d 0x1d0c13282630ab6) (w 0x8f207ac72501ea 0x124404286ed0312 0x72c03c8478827b 0x3d607a813c80f3))) (q (q (w 0x4f607a85df0d9d 0x3aa0c4c4010319 0x6361c8874f0aa6 0x15e41d483650e51) (w 0x9940c6838f0ad6 0x1cc20c6c72d04ce 0x214240887502b2 0x4f4376874b0e52)) (q (w 0x6320c4c189031f 0x14fc3a5873105ee 0x1d3c0c48261014e 0x6364cd8134814f) (w 0x29c231843f01d5 0x274c1bf41918e9e 0x29c0c681910806 0x1712053c1890e9e)))))) (q (q (q (q (q (w 0x173c1f084a91076 0x5642b28877100e 0x4134826306ca 0x17a20c4c0f504ee) (w 0x188a0c6c26904c6 0x1b3c1ad83671472 0x634521419181ea 0x6243a583a70322)) (q (w 0x1cd413a826307e2 0x1cb413980010cee 0x131a0c4c0a70e76 0xe9c04485d909a2) (w 0x9840c4818f0c36 0x1cc40bf8729014e 0x2c5c075408993b2 0x29c04483a70313))) (q (q (w 0xe9c0c840898e9e 0x35c52181590e96 0x1abc3a78731153e 0x9d413187290112) (w 0x9cc00086770e6a 0x1cb407a86cf02ea 0x20541b384568003 0x99413187310602)) (q (w 0x3d436781750e12 0x631180010e86 0x1ca4000810d05b5 0x3d436787250c96) (w 0xbd404280608003 0x98c392800100b2 0x609e86ed04ca 0x99c131883d06a1)))) (q (q (q (w 0x1e437240898e52 0xd9c3a58623017a 0x99c134808906ca 0x439480f50d9e) (w 0x2f433389f48003 0x9841b38623007a 0x8fc35780850dda 0x3d436781750e12)) (q (w 0x6dc0ae80d080f3 0xc0c3a185f917a6 0x1abc03c851f0602 0x4042823f0dda) (w 0x99413187290e4a 0x1cc40ba870904ce 0x1b92000c0f50d9e 0x1f443d04079877e))) (q (q (w 0x282a004c7a50012 0x1bcc22c883f0912 0x29e52587008113 0x177207ac57b0759) (w 0x45c31e413d96fe 0xca409e872282b3 0x10cc0ac86d502ea 0xe445bf844d006e)) (q (w 0x5661bb844c827b 0x1e720c6caeb0f39 0xe9c0c3418f81b6 0xe541c986688323) (w 0x138c36241938002 0xc20e87b8832b 0x6520cdc7610f0e 0x1e9c0cac001047e))))) (q (q (q (q (w 0x91c0c586370d32 0x5d405387e88317 0xe459b40a7810a 0x236c0d2c17515d2) (w 0x21ec49341b3810a 0x5d40d283f90366 0x1bdc3ef882e834b 0x23020d9c1a5010a)) (q (w 0x115c0dac1610872 0x1f7c1808501104a 0x20dc22586f50dee 0xa414a803d1436) (w 0x6ee22e81a5010a 0x11942588a0708a1 0x1c040d8843f07f6 0x1bbc50d88370376))) (q (q (w 0x2af20ddc085034a 0x1e243e48b8b00d6 0x20dc14c814b0006 0x8f404286cb1436) (w 0x32c21d41c1834a 0x212409d85d90576 0x14fc34f85290ac6 0x29040c340cb874e)) (q (w 0x51c47a81cb0912 0x4e458f86ff169e 0x32c5f083c10642 0x286c41b845d0dea) (w 0x8f436580290dde 0x2140e086fd034a 0x2b940e086fd0376 0x6dc025413b810a)))) (q (q (q (w 0x30c05e81b30e02 0x17d403480ff0156 0x1c1450d88371382 0xa425e813b0cda) (w 0x69411e80850d96 0x23c40c983aa830f 0x21dc2c885790b9e 0xd5c30f8aab0fbe)) (q (w 0x1be450d80ab017a 0x19b437b87050dea 0x1bf414a84bd0276 0x8f404286cb0052) (w 0x22d20c9c45d034a 0x64c07f41b3834a 0x21437e818700b2 0x2af407e8202830f))) (q (q (w 0x8f404286cb0366 0x2b940d28a1b106e 0x20dc0c3814b0f12 0x8f404286cb1436) (w 0x61e25e813b034a 0x11cc1ee848b0d25 0x201c14a866f169e 0x117419089d70aca)) (q (w 0x64e00080850dfa 0xfcc21a824915f1 0x23640d28a1b0602 0x6ee22e89d70aca) (w 0x6ec380832b0325 0x275c43b8579003a 0xc19083c10dfa 0x1c1437b866d030e)))))))) (q (q (q (q (q (q (q (w 0xa437a84bd0276 0x191a09dc08508ba 0x1bdc1d1830315ee 0x117451588770af2) (w 0x21437e813b0202 0x19b20c3c0850dea 0x17c1014193810a 0x290410a80bd00bf)) (q (w 0xd6c0c986f70a02 0x8f43658029030e 0x6620c3c085034a 0xa2c14a88a30346) (w 0xe440148501014e 0xfc401e8b011092 0x158c09a83a70a7e 0x286c41b845d0c36))) (q (q (w 0x21436587c90dde 0x4d625e81a5047a 0x286c41b8b0115c9 0x21436587c90dde) (w 0x6820c9c1a5047a 0x228c57280591092 0x12f41d38193014e 0x20dc22e8029052a)) (q (w 0x69411e86cb1436 0x61c37b813506b6 0x4ec08080850dfa 0x271c2dd84bc826b) (w 0x1bbc24e858f15ca 0x8f404286cb030e 0x64e0d28a1b106e 0x14140ccc1e70bb1)))) (q (q (q (w 0x64c0fb84bd15ca 0x8f43658187026a 0x208a09ac085034a 0x29c412819d123e) (w 0x163c5728b1702be 0x12f414a81b3093a 0x3ec014866d0dea 0x1bbc50d883708ba)) (q (w 0x61c37e813b0202 0x1bdc0d2823d0d96 0x2b9209ac085026a 0x21609a80850382) (w 0xc2ef41358bbe 0x258c042413b810a 0x1adc19081470d82 0x117454d86bf0d6a))) (q (q (w 0x4ec4a781cb034a 0x28a41ab4187800a 0xed41f2859301ae 0x2f40fe8a650d82) (w 0xa5404281870156 0x69454d86bf0d6a 0x61e09c845d0276 0x51c36081651631)) (q (w 0x72c36486b70642 0x26c4462820101a6 0x21422e8139030e 0x69454d86bf0d6a) (w 0x242a069c13b0782 0x209c35b416f82de 0x23cc364816f0d82 0xdb405383570ac2))))) (q (q (q (q (w 0x2f40e58ad30baa 0x2aec0ff86c70156 0xf0406986b30406 0xa5435880851436) (w 0x69454d86bf0d6a 0x902069c45d0276 0x5be2b286b71232 0x54a069c0d30269)) (q (w 0x4ec04280d30182 0x51c190872e81a7 0x4e40e581d90ba6 0x2c395873d012a) (w 0x199c4fa82030402 0x34c469813b08ba 0x22cc29d400b810a 0xa541da872f07ca))) (q (q (w 0x15dc2c785d308aa 0x234c22e809f156a 0x176409c80c30156 0x7f404280d3101a) (w 0x2145f2813b0016 0x25600581fd01a6 0x1d041da8b070e5d 0x2ad42bb822b16ee)) (q (w 0x2ac06988d3150a 0x1acc00580bd0186 0x4ec042851b0782 0x1fcc04a81ff0396) (w 0x2c06180d3010a 0x2140d287488017 0x2c2c50f8852812b 0x1ad404a80850cce)))) (q (q (q (w 0x8d204fc1a51536 0x27c06081f9128a 0x1ad404a872b010a 0x27e0d2800b1536) (w 0x27c0358095102d 0x6940428a9b0d6a 0x2543e486ac813f 0x1af2061c08502d2)) (q (w 0xa5434380d3858e 0x11742e98577076a 0x117209ac157013e 0x30450f40d381a6) (w 0x25402c8003026a 0x30c042816b02d2 0x5ba04ac08501da 0x11742ef8589076a))) (q (q (w 0x2a6c35f809f010a 0x58c00740c1834a 0xcac360400f810a 0xf0457c80c1014e) (w 0xc845a88a290d7e 0x1b2435b80030202 0x3c4d885df01fe 0x6940428a9b08ba)) (q (w 0x55c04f800b007a 0x594595400f812a 0x1ada01ec1a5010a 0x55c36083b501a6) (w 0x2a6c00785df00b2 0xa540428095034a 0x1afc01e845d013e 0x4ec04a81a51536)))))) (q (q (q (q (q (w 0x212007c0850462 0x2c00781f7045e 0x21407788968017 0x10aa005c1a50016) (w 0x1a443de8089147e 0xa5c1a686df0f3e 0x126c1d082130d2a 0x4190836306ca)) (q (w 0x584073400f8016 0x1edc01ec4fb14ee 0xbba042c0030782 0x25b2044c38f0742) (w 0x216c1e680891042 0x2cc05a856d11e6 0xa5400884830926 0xc841ae8363010a))) (q (q (w 0x2c00f8003001e 0x21401e86e0810b 0x7c00183c1001e 0x945138142807b) (w 0x161c1dd83e50242 0xa542a585490a22 0x21600082c3058e 0x2141e483c707b9)) (q (w 0x15b449b885b0112 0x120c24084930022 0x2c14a835d06c6 0x21601e801f02fe) (w 0x68424c805902f9 0x2ae409781b1035e 0xf2409c81210c9a 0xf5c1d983dd07ca)))) (q (q (q (w 0x29da04ac01f052a 0x25426d81f1071a 0x110204ac3d709f6 0x2b344a0809f85ee) (w 0x1c0aa84d900b2 0x57c09785e50a56 0xefc381829502ba 0xf5c2ec811903e2)) (q (w 0x126410987c6814f 0x29c5818137035e 0x18640f88119077e 0xa541eb80950bb2) (w 0x124c42d8481126e 0x7d204ac00b003e 0x13940f881cb13da 0x29e00580010902))) (q (q (w 0x17b425289d10bf5 0x25b411d87d905ea 0xecc1ee83e50282 0x1c843d786a1014e) (w 0x216c2bc80950dce 0x1204249847b126e 0x21418c83230696 0xd741b18365052a)) (q (w 0x4005803d003e 0xee40a2802c810b 0xa5c1a685070a1a 0xd8c24d80890856) (w 0x15b43e282c70f5e 0xd94249885b0906 0x2bfa016c00b0002 0x18442c38bd30772))))) (q (q (q (q (w 0x1f6c17c83030a92 0x216c01683490426 0xb1c24184930b3a 0x1ef43d787470f8a) (w 0xd8c1b2817f0dce 0x21401e801f06ba 0x7ca016c00b0002 0x1042a082070042)) (q (w 0xbe4050849909ea 0x1f6417782f505ee 0xd241a5836306b6 0x2c00f848109ca) (w 0xc0405087c08043 0x1014488404185ee 0x197404ac61b0a7e 0x1d0402084e901b6))) (q (q (w 0x29e00582c7070e 0x2843d380210fe1 0x29c3ec82ef05ee 0xd6c241859d0246) (w 0x216c005801f0692 0x182010c00b0926 0x3a438340618016 0x10ac075850b09ae)) (q (w 0xe4414b853f0f66 0xd8c163849b0112 0x2c00084830ada 0xe4429f87c68143) (w 0xebc04a80da814f 0x1d04020865d014e 0x16742bc81230142 0x84030848308f6)))) (q (q (q (w 0xb4005801f06b6 0x6c42204021807a 0x84c3ec82f70f72 0x28418c83490e06) (w 0x176403082c701d6 0x8439e86910f6e 0xf40168085003e 0x5cc07540218016)) (q (w 0x1062b881cd154a 0x2ae40bd84ab0f7d 0xb4010804101d6 0x1e72010c03d010a) (w 0x2ae40bd802d8956 0x119a01ec04101d6 0x1860d88a6f07a6 0x154042c3a70f39))) (q (q (w 0x3ac03084991532 0xbd402c82f70bb2 0xb1c3c982950d2a 0x7c249885b0f2a) (w 0x1a430140618016 0xf9c3cb85310342 0x21425988ff07e2 0x1e541d9824102ae)) (q (w 0x2140d4879c810b 0x124c2ce88d900c2 0x2c389803d0906 0x84c03e8498807b) (w 0x4e40f980ab069a 0x1860058b7f081a 0xec40e584890199 0x21c409c83f103de))))))) (q (q (q (q (q (q (w 0x1fac03488fd14e6 0x94a042c00b09ca 0x84c17a807300ea 0x14f4249885b058e) (w 0xfba039c00b08fe 0x180c039828f069a 0x1e543cd8061010a 0x186005848109ca)) (q (w 0x1164049822902b5 0x2c0008297069a 0x1ce4227833080eb 0x180c2f78bd30b92) (w 0x1d4109807305a2 0x5fc20a824102ae 0x1e54163879b0f1e 0x12043f584830b3a))) (q (q (w 0x1ce203ac00b0002 0x6745e981a30ab2 0x200a042c1570822 0x180c042868105b2) (w 0x1a5417a807300b2 0xecc0308793052a 0xb1c46c885b00ea 0x1e3c34487950926)) (q (w 0x2c3cd835f06d2 0xb3c2f740618002 0xecc1dd8b6f0b0e 0x1952039c001081e) (w 0xb74021868b0a6e 0x10842118b6f00a2 0x204a028c0690226 0x2c3c9879b0306)))) (q (q (q (w 0x4e4539873880eb 0x120449b83e51026 0x1440e68793052a 0x1e6c00f878f00e6) (w 0x146005806916fe 0xa540d188450e71 0x107c3c9819d17a6 0x1a43cd83b3039a)) (q (w 0x1cdc01340738852 0x14dc2b7852b077a 0x299c013cb7f0caa 0x184034805100e6) (w 0xaa028c01f0db2 0x37c0a080b5007e 0x195417a80a312da 0x1204249829510b6))) (q (q (w 0x65c04687d10f26 0x3f407d8a770d16 0x1a2402c806d00d6 0x299c013800b0f1e) (w 0xd7c1b48b7f06b6 0x7c36c80610f36 0xfc40978464804f 0x24dc40983dd0e72)) (q (w 0xae005879b0902 0xa0403a840b0e71 0x109201fc913059a 0x1e4c14a803f0056) (w 0x1ce40d588448057 0xac21480230862 0x73427d8793052a 0x14430180270766))))) (q (q (q (q (w 0xf43cd888500c2 0x8436c871306b6 0x135c2b44027803e 0x23b2015c00106f2) (w 0x2d4059878f0d12 0xc843c982950022 0x9c00180010016 0x8600f80210db2)) (q (w 0xa541e583f10ca1 0x2c438982090f26 0x9e00f86d90c5a 0xf6005847b0b5d) (w 0xf420b84290059 0xfc42008797034e 0x1c4c01380030ca2 0x6c5bf890106b6))) (q (q (w 0xc040ee40278042 0x238a016c00b034e 0x13d420081bf0306 0x18745bf83f1005a) (w 0x1944005801f06ce 0x2dfc01383670c42 0xd6c01089010036 0x2aa43af4021803e)) (q (w 0x13f40e783b50de2 0xc1e0875d0ec6 0x2c00f86d30642 0x9c30d8766804f) (w 0xb600d84b30912 0x79c48884050bb1 0x1d9c29f869f0c9e 0xf65a987270962)))) (q (q (q (w 0xb401e85630ecd 0x1114581403d8eca 0xf0405c8849163e 0x12c45a987670006) (w 0x1d9406e801b0da6 0xfe00f875706ca 0xfc25b8489004d 0xd943b2802d007a)) (q (w 0x8406e87570036 0x2af2010c01f06b6 0x164278813901da 0x2c7c47486070f0a) (w 0x1e0c1e0830b0172 0x216c3c6800b0eaa 0xc3c182950926 0x1df436b8755003e))) (q (q (w 0x1e32013c00b0036 0x104559817b0956 0xf9c0348abc805b 0x23a42ec82110102) (w 0xe9c00b83f10d3e 0xb43c6861b0a7e 0x9c185877d0dae 0xd9c3c5862b0036)) (q (w 0x7c010877d06ca 0x614348402186b6 0x3c2013c121024e 0x1ac08680530596) (w 0x1dc2016c01b02be 0x2c23f403d837e 0x14600584ec807f 0x126c3cf86911099)))))) (q (q (q (q (q (w 0xb1c2ad89cd0642 0x35c3c18a590522 0x2c3b887b70922 0xd3404440538002) (w 0x156c190808f00a6 0x1e4c16384910ae6 0x2c3db87830ee2 0x4344948b2280a7)) (q (w 0x3c01e83a1017a 0x1e4c32d80530c86 0x124424d855b01ae 0x1d743c187710642) (w 0x2a32007c00b0f6e 0x13ec0868537167a 0x26cc319801b0cb6 0x1cf4248800f01ae))) (q (q (w 0x1e0c3b883210dbe 0x1efa029c0590016 0x1f22030c3c10656 0x2a9c0cd406b8296) (w 0x94a036c00b0eea 0x2c0f940738016 0x206005844c80eb 0x11ea042c00b08b1)) (q (w 0x2c23e40898016 0x23e005829a811b 0x120a049c00b0901 0x2c24840958016) (w 0x29e00584928143 0xe5a059c00b0935 0x42a440b58002 0x30600088888173)))) (q (q (q (w 0x135a061c0010a95 0x418f40cd8002 0x376005841c81a7 0xe12023c00b008d) (w 0x2c27840df8002 0x3c600584fc81db 0x202a07ec00b09d1 0x2c4d341218016)) (q (w 0x49e00589d08247 0x13ba018c0010061 0x2c28741358016 0x4ee0058344826f) (w 0x133a0a0c00b08a5 0x2c2fd41438016 0x51e0058460828b 0x1a520a9c00b07b1))) (q (q (w 0x2c38f41558016 0x5760058ac282b7 0x1d620afc00b1635 0x2c23b41638016) (w 0x5a600587ba82cb 0x10aa0b5c00b0621 0x2c10940018002 0x5ee00587ce82df)) (q (w 0x92a0bec00b1621 0x2c006417f8016 0x38e00580e2801b 0x2002008c00b0021) (w 0x2c0f141838016 0x1260058048830b 0x45a088c00b0221 0x2c09e41178016))))) (q (q (q (q (w 0x5660058158827b 0x66a0c3c00b107d 0x26c042400b8016 0x5d401a409b811a) (w 0x1060018040806b 0x23a060c0cd0181 0x138c061419393ca 0x52458086a6832f)) (q (w 0xbd20cdc0070ea2 0x1c0c586858d0892 0x1dec3b38751130a 0x55c28c845e834b) (w 0x216c0d283b302a6 0x1d9c54486a7014e 0x54e0cd80470f8e 0xf8c06481270289))) (q (q (w 0xfc44eb82f50022 0x1efc58682070c7a 0x116c0958a390966 0x201c43a82870836) (w 0xc641938a7110b6 0x54c54480a70126 0x1d9c00381750e46 0x201c05340118ef6)) (q (w 0x2d9a064c7ef014f 0x58c04280a108e2 0x202042c20d0162 0x35c05041278722) (w 0x8409d87668257 0x524577812482a7 0x3340004125800a 0x33603485fc8003)))) (q (q (q (w 0x14aa03ec0b700f9 0x268c02e4163839a 0x5600a80b70146 0x17614a8b590141) (w 0x50a0b9cb1f02e5 0xbe405a41438722 0x56409182c9086e 0x31c3c58b7f041e)) (q (w 0x1dfc04485cf0af2 0x48e07b819e816b 0x5664a088e905e5 0x1e4a0cdc50b10f9) (w 0x69638c86090212 0x4be0cf812f0341 0x68627c89e90035 0x174c5a080690035))) (q (q (w 0x6863a084470342 0x2dc2e9802d0f49 0xcd419341a7823e 0x17643db80dd0a56) (w 0x8426c8785029a 0x10c3af801b024a 0x1400380bb00ca 0x40421981a1034e)) (q (w 0x237438d88cd0cba 0x1408e87a4800b 0x1d7c0c987c0800f 0x29406c808b01f2) (w 0x1e941b281b9124a 0x1d0400382170f8a 0x1e00284330202 0x22021c2e90009))))))))) (q (q (q (q (q (q (q (q (w 0x4e43db802f066e 0x14b4370820700ea 0x51c0218175007e 0x10cc05884ff0ebe) (w 0x18d400281750dc2 0x178c2624007800e 0xea41c887c710f6 0x1f8424487c1061e)) (q (w 0x1f143d283650756 0x173c0218207042e 0x284044863510aa 0x404003860b020a) (w 0x1e32e80050866 0x1e92004c1150b99 0x1f1c0ba86e1002e 0x1c028830f0f82))) (q (q (w 0x1f12004c0090c16 0x4543b9836513fe 0x25e409a40098012 0x2e453c401780a2) (w 0xfe0de80ea805f 0x10e22584950c59 0xdc032c0fd0c59 0x2dfc1d380430722)) (q (w 0x4044338328806f 0xed41fe83de80eb 0x10a404480f10b5e 0x284c2cc8b8d0986) (w 0xc8403283950172 0xd743178b790c56 0x10c314862d06c6 0x1d42448b7f074e)))) (q (q (q (w 0xde31683ff006e 0x14e4194839100c9 0x16340728303074e 0x40c3148625092e) (w 0x130c316835b16fe 0xffc01b8aa7087e 0x14ea01bcb0f0c5a 0x25b414a83e3004a)) (q (w 0x3a40018627007a 0xd8c1ae86170c5e 0x12fa021c6290c5a 0xe3c02185011762) (w 0x24c06b8573126e 0xfc431683ff0142 0xd6c5bf80370966 0xe44314862b0642))) (q (q (w 0x18b41ff80370982 0x2a9c17d80468087 0xfc447f807111f6 0x1a7c32682070966) (w 0x18b41ff84c10086 0xd6c5bf8037096e 0x1960ba86210652 0xf414a80a707b9)) (q (w 0xfc4314862700ca 0x10c34f83b30966 0x18b41ff80370982 0x1252032cb7f06b6) (w 0xe4407e80210466 0x18b41ff80370982 0x13da032c06516fe 0xca4119825b0bb6))))) (q (q (q (q (w 0xf4c28c40718202 0x1d634f84bf0422 0xdc021807100c9 0xde5bf862d07fe) (w 0xf427f852f10d9 0x16743a9800300de 0x1da401483ff012a 0x302021c03706ce)) (q (w 0x2bc4b6838f05a6 0xf414a853b015a 0x1e3c34487570006 0xc8401b836106d6) (w 0x15cc06b855b0efa 0xf6021876b0142 0x10e29f83a700e9 0xdc1b383ff0052))) (q (q (w 0x176201bc03d16fe 0xe9c34f81e7010e 0x2dfc01e89030a7e 0x19601b879d006e) (w 0x2dfc03280430f39 0x3d201bc037007a 0x1e4c3de820f0282 0x296406e82911082)) (q (w 0x1df405a8710807b 0x173c05080d7007a 0x24dc00180270112 0x2b9a021c0290126) (w 0x2c4021817512e2 0x35c01b80030c86 0x1d9a021c0290142 0x5d438680498092)))) (q (q (q (w 0x1960218029006e 0x1943b280850da5 0x10e01480370086 0x41c3ab80dd0f25) (w 0x29f40018a591082 0x29543c54065806e 0x5d436a80b1010a 0xdc014804300ca)) (q (w 0x1dea021c0a101ae 0x1c3c040820f0286 0x1d52037c7790ed6 0xdc038ca550c86) (w 0x35c013803c810b 0x24dc04485cf0142 0x296442080490126 0x1bc00180a101ae))) (q (q (w 0x1e3201ec03702ea 0x1e2c388813d02d6 0x5d4037803d0efa 0x37436f403d806e) (w 0x212024c6d30dae 0x7c00180490162 0x28406b8037007a 0xe408b86d4807b)) (q (w 0xf4219806502ea 0xdc05080d70086 0x10e0a18080807b 0x297a037c2f702f9) (w 0x2043e983910aa6 0x2c5c073408582ba 0x2c9c38e85f71126 0x1c34023813b02d2)))))) (q (q (q (q (q (w 0x83c24e8063006a 0x22e0428175040e 0x4ec0b489fd002d 0xd438680470fea) (w 0x5d4045804300c6 0x22e01b803d010a 0xccc17e80170385 0x14404681a305ae)) (q (w 0x83c0a281410102 0x21404587230ece 0x1ba00bc175006e 0xc2037c17b0112) (w 0x123418d8355015e 0xc42ef86f68063 0x35c27185090b96 0xdc3be80a1011a))) (q (q (w 0x1dac3c78689007a 0x5c389879b041e 0x24740a3401782ea 0x1c342198101006e) (w 0x11c03480350e32 0xc60ba87ff00c6 0x73428a8283098d 0x21601f846880c7)) (q (w 0x2bc59d82ef05ee 0x51c1fb89d70f2e 0x1a243c987e5052a 0x35c2ad879b0f1e) (w 0x2b3a045c3f10142 0x22e41f480470766 0xecc1688540814b 0x5bc18c82a70232)))) (q (q (q (w 0x2734052828f06a2 0x22c0318795172a 0x35c2ce83f10912 0x25409a808d0ab6) (w 0x1e6c3c786890142 0x10cc01b86f70eae 0x1e6c1078a7d0ffe 0x5c0ba8031020e)) (q (w 0x5e01e85df007a 0x10c03781410f99 0x14459788ea80c7 0x22e01b872100df) (w 0x81c41c82e91641 0xa9c199802e814b 0x16140528135011a 0x14404482d70b9e))) (q (q (w 0x5c01e80370102 0xa8c0cb402f8116 0x1a84373839306fa 0x298c031878b0f5e) (w 0x28401782d701ae 0x7c01b808100a2 0x8e404d402f802e 0x83405880638142)) (q (w 0xdc017879b0db2 0xbe00b801f007a 0x26cc18c801302c5 0x2840a380d70f7a) (w 0x1c841b983370eca 0xf401b86110cc6 0x7c36a80b10202 0xbc0838105002e))))) (q (q (q (q (w 0x22e10680628027 0x2c401e80370026 0xbc00b801f0daa 0x744e689a88027) (w 0x2154163837d1366 0x2843b2855b01ae 0xdc3c587af0d42 0x1c00b801f0daa)) (q (w 0xdc045802f0026 0xbc36a80b1007a 0x18a003c017003e 0x7c058803d006e) (w 0x1b54003879b041a 0x18ca003c017005e 0x18a401b80dd0006 0x1c009c62b0c4e))) (q (q (w 0x37c1f88084802f 0xbf42e783930bd6 0x18dc17b82f90606 0x4ec02880890102) (w 0x5c31d80370c56 0x1c31080190c5a 0x18b200bc0070c4e 0x1c00b803700de)) (q (w 0x1c08088ea800f 0x151c0234007802e 0x660e68086802f 0x2745b58033053d) (w 0x1a017c0071336 0x154c44340338322 0x4ec3bd839100da 0xdc3a9876b0102)))) (q (q (q (w 0x2c0708b0c807b 0x14409d860905ee 0x3743c9800f02d2 0x18e05080d714b2) (w 0x10fc4e486a9130d 0x2e4233830b0b32 0x23a417e831d11ca 0x275c30082d305ee)) (q (w 0x204028813b052a 0x18c3be878302d2 0x156c00384a1006e 0x24c49b80a101ae) (w 0xf404a88f3079a 0x2bc149800080c7 0x61c52c8081015a 0x19f43aa87570eba))) (q (q (w 0x23cc1e6803d00c6 0xdc050809501ae 0x151c0c540018006 0x68c2c08869008e) (w 0x81c2c1853d00e6 0x21241c884b5074a 0x1c01b83a70a7e 0x6a403a8018807b)) (q (w 0x1e7400383a70a7e 0x21a400b87608033 0x14f403981a30b02 0x12d41d282070b06) (w 0xe9c29f88490722 0x5e3ab8007006e 0x266c3e640638ece 0xf4028813b05ee))))))) (q (q (q (q (q (q (w 0x18c01b8035000e 0x18e0758019006a 0xcc3ce81530f99 0x3ac0318219005e) (w 0x215c02340638002 0x68c2c088690f0e 0x81c2c1853d00e6 0x21241c884b5074a)) (q (w 0x1c01b83a70a7e 0x1b63aa878d0efa 0x864017813b0f0d 0x1d54388877d00da) (w 0x401b80eb00c6 0xd401e801680c7 0x14fc0cc869e802f 0x65201ec007074e))) (q (q (w 0x11c3b386a50f66 0x12a036c0eb108e 0x174087803f00b2 0x4454486651766) (w 0x33c02887bf0ece 0x46003803700da 0x443b3813b0f99 0xf4391878d006e)) (q (w 0x4600080eb00c6 0x4401fc03d0f39 0x46031800101d6 0x1d9c025c0b1028d) (w 0x17600f87bf0dd2 0x18c0088037007a 0x62000c00101d6 0x460008035020e)))) (q (q (q (w 0x4410c80330319 0x192008c0010006 0x6600084330256 0xc440d8107007d) (w 0x600080190022 0xc63c981470ead 0x410c803300b9 0x600880370032)) (q (w 0x144075848f0931 0x1c00180370466 0x3ac19b86128023 0xdc332876702d2) (w 0x4600080110006 0x1e7401c8571010d 0x400380030022 0x2c443a80708023))) (q (q (w 0x17200cc0490126 0x6404083910a7e 0x40ba801f0022 0x1d5a019c007006e) (w 0xcc36c87930096 0x40ba801f006e 0x6b455940118022 0xdc00180188067)) (q (w 0x660008175003e 0x198201ac7e101d5 0xe60e6804103c2 0x63c01fc4f704b5) (w 0xd5c147813f0072 0x2c401b809310ea 0xd40ba801f0daa 0x400881010032))))) (q (q (q (q (w 0x40401a4039800e 0xd600080190022 0x2c12019c1750065 0x6e424c814f020a) (w 0x11c0ba81a300b6 0x44080803304b6 0xe40008175003e 0xce01a801901d6)) (q (w 0xcc01f80db0061 0x2c40808037006a 0x5d400f80110daa 0x6400380390002) (w 0x18f2008c0130003 0x3ac0178219002e 0x431583290c5a 0x4ec31340138022))) (q (q (w 0x18b401b80130c6e 0x2c3a009c0010652 0x4009863d007a 0xe4402240138022) (w 0x18f4093853e802f 0x443168007006e 0x4400b40198002 0x18da003c0070002)) (q (w 0x189c003808f02e2 0x18b401b80190202 0x2a92000c0010026 0x400d80030782) (w 0xf040b980d4800f 0x1c000801b0006 0x4606e8b52800f 0xd6c38a80791471)))) (q (q (q (w 0x405e80290022 0x30042ca40118616 0x217c5378bd301f6 0x271c58b8a7f02f2) (w 0x2e62009c0010036 0x14740b282950912 0x1b945f081cb0272 0x2f40088013042a)) (q (w 0x6c05f8029001e 0x23cc04485790002 0x1c0498937012a 0x2d7c23240138006) (w 0xfc409c89030362 0x16e414a83dd01da 0x4c3ab87950f26 0x1c0018093126e))) (q (q (w 0x4e000801b0052 0x142c00080bd10f9 0x4e00980010036 0x147200bc0dd1541) (w 0x23cc00b80198106 0x54200bc051012a 0xbdc00b802f8226 0x3c010804900a2)) (q (w 0x1c00180010036 0x1df200bc013003e 0x1d5c018c02101ba 0x5c3c98013003e) (w 0xb1c4c640138006 0x1ce440487650f8a 0x17c372401786ca 0x41ad8017042a)))))) (q (q (q (q (q (w 0xa400780a10ab6 0x3340898c208067 0x4ec4ae82f70932 0x44019800b00a2) (w 0x2242bc801b0052 0x66c0078001017a 0x4c000801b017a 0x2f82008c0070006)) (q (w 0x3b43cd8139042a 0x1dac00082951612 0xce04989370eae 0x1e6c09c82150d65) (w 0x1d5c14a8b0901da 0x1e543c987970066 0x24dc00080110ed6 0x1c00180130126))) (q (q (w 0x2c09d80188023 0x25447980210092 0x7c00380030026 0xc400f40138022) (w 0x4400980030f26 0x2d6a008c0130eae 0x209c4644013836e 0xfc410280130396)) (q (w 0x6c07683dd0272 0xed400080bd0866 0x440028003001e 0x14dc0948a728027) (w 0x1c9c45b80cd09f2 0x2c7414a81090c9e 0x2f400884330026 0x6c05f8003001e)))) (q (q (q (w 0x24a40ac40138002 0x14dc33f4019852a 0x193c45b84f900d2 0x6c05f80130032) (w 0x2f400884330202 0x1c001800f0002 0x400d80bd0336 0x24c2ad88f3126e)) (q (w 0xaa009c0a1012a 0x24419784a30552 0x3b41ee80f1004a 0x14ec06e80b3104e) (w 0x1d5c3be82950642 0x24c06b88f3126e 0x406380a1012a 0x1e4c34480110866))) (q (q (w 0x1e00385b90f2a 0x2322009c0130006 0x1bd200cc8b701ba 0x640c286f101ba) (w 0x1b54219810100c2 0xf0455480210022 0x4c000801b0006 0x14c085808e804b)) (q (w 0x2842ad875d0f06 0x170c055811e8057 0x28406b80110866 0x400980210006) (w 0xc4560811e8063 0x94005802b0032 0x400d802109f6 0x4400984330006))))) (q (q (q (q (w 0x60c47080c8804b 0x6dc53981570272 0x30a015c06917a6 0xc7416280d307ea) (w 0x263418083dd064a 0x9c14a89d70c86 0x24dc05080d70ab6 0x1d52013c3b50126)) (q (w 0xac00580270062 0x8400783cd0032 0x400d809511e6 0x1400984330006) (w 0xc0038011004a 0x31c08a8096800f 0x22005c0070002 0x240c18580d502aa))) (q (q (w 0x173424c8b530f42 0x2c08d810d00ae 0x1c0ba801f0006 0x3ca001c0010036) (w 0x14fc50b89110152 0x5da003c0030002 0x2600183a703ce 0x1ac45f8b0101d5)) (q (w 0xba005c0030296 0x6c0bf815b05ee 0x2c01080290002 0x3e32a80010036) (w 0x1da008c84701a9 0x1a44498a7300fa 0x2c2f2800f10e6 0x3e00180010036)))) (q (q (q (w 0x14dc05180690579 0x5b44e38133016e 0x3c08680eb0436 0x6c001800b0bca) (w 0x343e6400b8002 0x36088872302ba 0x2e2c026821f025d 0x1d1c0a5806b081a)) (q (w 0xc3a3400f8006 0x198c12883aa8027 0x199432484c10912 0x173c01081370722) (w 0x6c005800f0112 0x10a00cc6550002 0x1440068af50416 0x84014811102ba))) (q (q (w 0x400d800b001e 0x248c0168132801b 0x1a407b80eb0a6e 0x7e000801b0006) (w 0x534098802d0251 0x14dc06f83f107da 0xa3c14880590726 0x5bc59183a9003a)) (q (w 0x1446488b70aea 0x173c2bc8021001a 0xa4050855b0112 0x4c00c801f0932) (w 0x400d800f0bca 0x232002c00b0006 0x1e6c3cb84e71876 0x180c38988850eae)))))))) (q (q (q (q (w 0x16bc00c801f000a 0x179401080130112 0x6c001800b001e 0x52409640058002) (w 0x14942898b5f03b6 0x3ac4e38b1714fe 0x62400d400b8006 0x199400180050002)) (q (w 0x6c0018188801b 0x264618400f8002 0x154289849f03be 0x3c00885d90016) (w 0x6c001800d021a 0xa2005c0050002 0x12240af400d8302 0x3409b83910982))) (q (q (w 0x199432a80050016 0x26340da8016801b 0xd9439c87650f7a 0x1401480010036) (w 0x13c07f400f8016 0x58421c8a13084a 0x552008c001021a 0x1f2c3de87c50602)) (q (w 0x16a2009c7650f16 0x207c24e85770242 0x1224009808d040e 0x442ec802d098e) (w 0x2f407586a3001e 0xa4000801b0006 0x2c050855b001a 0xa54062400f800a)))) (q (q (q (w 0x69445b88c913ae 0x2242bc849900a2 0x4605080d70ab6 0x14dc06880670a65) (w 0x84008806901ee 0xc00785e50027 0x2c00280290036 0x3e000800d021a)) (q (w 0x19c01d40178046 0x4403480f709f2 0xa400d80bd002e 0x34086800b000a) (w 0x3c00185250002 0xc00785250026 0x2c00280290036 0x36000800d021a))) (q (w 0x1fc30180690245 0x22407185af0272 0x1e4c3cd879707e6 0x2c00687130eae) (w 0x16000801b000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,152),(1,115),(2,16644571322),(3,9335174024610861916317),(4,9335174024060569305261),(8,72544035543921956678729815),(10,4888585662718420348330140771704968),(13,1425561),(15,1053969319418110097),(16,12886392921),(20,1523798),(22,1053937431097843851),(32,136904970133679),(40,53332220182560),(42,1099002566376079474),(51,6494042131851751071879),(61,14026924169),(79,75264524556523979572355153),(101,76473745605108581929427058),(109,1135044002946228257),(117,1409138),(119,1532079),(123,97318524297358),(153,873793445264703622),(155,1080949678986199128),(179,3935238126481917143352067048489094),(182,132506654728327),(185,1080993118353219757),(348,134705409581170),(370,1121528813870227632),(467,139104933027954),(525,136905641074802),(535,16711688345),(588,16107307089),(590,101167351881842),(667,86321931640974),(671,139104932823154),(721,1085495065290580110),(730,14295900304),(748,15705358563),(754,107214867447922),(770,16376160370),(824,136905372786883),(882,1121496924475826326),(982,1040432681274695833),(1039,828762948495417479),(1059,132506923163821),(1060,139104596893867),(1071,138548264124550),(1085,106114617548960),(1149,9335151506611986882733),(1229,1121528813870252205),(1251,132502896615563),(1409,1035927981665935530),(1485,75264635363083714307678358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2075367 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x6c001887b01d5 0x160008005022a 0x10fc2da80150cc9 0x1ec17280fb00d2) (w 0x6c42d184650266 0x271c338816d1336 0x3ac000801b0802 0x4da005c003000a)) (q (w 0xe4400388fb0042 0x6c1d3853f0c0a 0xc00280eb0002 0x8543d6400d8016) (w 0x4e0068664801f 0x4c00f849900a1 0xc2f2800d01b6 0x6c00780410042))) (q (q (w 0x2e00580050002 0xc2f280070ca9 0x400d8005001e 0xc075800b0f3a) (w 0x6c40d78010800f 0x32c10a8b030042 0xe9c30280eb1092 0x1401480010036)) (q (w 0x1994005c0070006 0x207c24e885e801b 0x3e0008003042a 0x154028841b013d) (w 0x36c00785e50042 0x271c42381b10bb2 0x2c00380010036 0x4e001800501d6)))) (q (q (q (w 0xae40b9802d001d 0x85405e86e51736 0x3ac00580010036 0x340098003000a) (w 0x14dc0b3819c8017 0x1a407b8067033e 0x2c2f280210022 0x3ac009800d021a)) (q (w 0xc01480010036 0x32c075400b800e 0x360018001042a 0xc006800901d5) (w 0x1c00587330f3a 0x4002842f000a 0x4077801a8007 0x6))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h55 h59 h61 h62 h79 h84 h90 h95 h111 h123 h125 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2075367 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1390 u95 95) u123 123),Z2678,(R Z3908 u109 109)⟩,⟨(R Z400 u70 70),(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),(R Z3995 u107 107)⟩,⟨Z777,Z2019,Z3488,Z4061⟩,⟨Z1130,(R (R Z2271 u107 107) u112 112),Z3763,(R Z4126 u109 109)⟩⟩,⟨⟨(R u1 Z100 1),Z1447,(R (R Z2747 u119 119) u125 125),Z3925⟩,⟨(R u65 Z452 65),Z1799,Z3071,Z4013⟩,⟨(R u18 (R u1 Z833 1) 18),Z2076,Z3553,Z4077⟩,⟨(R (R Z1181 u95 95) u119 119),Z2446,Z3806,Z4142⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R u63 Z1566 63),Z2795,(R Z3942 u14 14)⟩,⟨(R u79 Z550 79),Z1852,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4029⟩,⟨Z937,(R u98 Z2158 98),Z3632,Z4094⟩,⟨(R Z1229 u84 84),Z2538,Z3840,Z4158⟩⟩,⟨⟨(R u79 Z328 79),Z1659,Z2901,(R Z3958 u14 14)⟩,⟨Z614,(R u98 Z1937 98),Z3327,Z4045⟩,⟨Z1053,Z2227,Z3718,(R Z4110 u103 103)⟩,⟨(R Z1283 u90 90),(R Z2618 u59 59),Z3882,(R Z1283 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1400,(R Z2696 u84 84),Z3912⟩,⟨Z404,(R u98 Z1740 98),Z2965,(R Z3999 u112 112)⟩,⟨Z797,Z2026,Z3495,Z4065⟩,⟨(R Z1151 u55 55),(R u13 Z2283 13),Z3774,(R Z4130 u109 109)⟩⟩,⟨⟨(R u1 Z104 1),(R u13 Z1464 13),Z2753,(R Z3929 u107 107)⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 Z1813 34),(R Z3093 u59 59),Z4017⟩,⟨(R u82 (R u65 Z859 65) 82),Z2117,Z3577,(R Z4081 u107 107)⟩,⟨Z1192,(R Z2456 u47 47),Z3814,Z4146⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1614,Z2805,(R Z3946 u14 14)⟩,⟨Z572,Z1888,(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R Z4033 u62 62)⟩,⟨Z960,Z2172,Z3639,Z4098⟩,⟨(R Z1234 u84 84),(R u34 (R u18 Z2557 18) 34),Z3848,Z4162⟩⟩,⟨⟨(R u79 Z334 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2910 u119 119) u128 128),Z3982⟩,⟨(R u13 Z637 13),Z1959,Z3337,(R Z4049 u62 62)⟩,⟨Z1063,Z2231,Z3725,(R (R Z4114 u107 107) u109 109)⟩,⟨Z1341,(R (R Z2641 u119 119) u123 123),Z3886,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1426,Z2707,Z3916⟩,⟨(R u1 Z420 1),Z1751,Z2992,Z4005⟩,⟨(R u79 Z806 79),Z2053,Z3506,(R Z4069 u109 109)⟩,⟨Z1156,Z2329,Z3789,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z2781,Z3933⟩,⟨Z522,(R u98 Z1827 98),Z3112,Z4021⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R u34 Z2131 34),Z3602,(R Z4085 u112 112)⟩,⟨Z1212,(R Z2460 u47 47),Z3828,Z4150⟩⟩,⟨⟨(R u65 Z239 65),Z1623,Z2875,(R (R Z3950 u14 14) u107 107)⟩,⟨Z590,(R u34 Z1906 34),(R u63 Z3272 63),Z4037⟩,⟨(R Z964 u84 84),(R (R Z2191 u47 47) u59 59),Z3652,(R Z4102 u62 62)⟩,⟨Z1251,(R u98 (R u82 Z2583 82) 98),Z3860,(R Z4166 u62 62)⟩⟩,⟨⟨Z358,(R u98 (R u65 Z1695 65) 98),Z2922,Z3986⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R (R Z1982 u47 47) u55 55),Z3357,(R Z4053 u103 103)⟩,⟨Z1070,Z2236,Z3738,(R Z4118 u107 107)⟩,⟨(R Z1364 u59 59),Z2647,Z3900,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1441 u84 84) u90 90),(R (R Z2724 u55 55) u61 61),Z3921⟩,⟨(R u65 Z440 65),Z1769,(R Z3013 u90 90),Z4009⟩,⟨Z814,Z2064,Z3539,Z4073⟩,⟨(R Z1176 u95 95),Z2374,Z3799,(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),Z2788,Z3937⟩,⟨Z541,(R u98 Z1838 98),(R (R Z3122 u123 123) u128 128),(R Z4025 u112 112)⟩,⟨Z917,(R u98 Z2151 98),Z3617,Z4090⟩,⟨Z1222,Z2512,Z3832,Z4154⟩⟩,⟨⟨Z300,(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2883 u55 55),(R Z3954 u14 14)⟩,⟨Z605,(R u34 Z1917 34),Z3318,(R Z4041 u112 112)⟩,⟨Z1038,(R (R Z2196 u47 47) u59 59),Z3684,(R Z4106 u103 103)⟩,⟨Z1274,Z2597,Z3868,Z1274⟩⟩,⟨⟨Z384,(R u34 (R Z1729 u2 2) 34),(R (R Z2938 u59 59) u61 61),Z3991⟩,⟨(R u111 (R u79 Z757 79) 111),Z2013,Z3432,Z4057⟩,⟨(R u82 Z1109 82),Z2249,Z3758,(R Z4122 u107 107)⟩,⟨Z1370,Z2664,Z3904,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z1392 u95 95) u123 123),Z2679,(R Z3909 u112 112)⟩,⟨(R Z401 u70 70),(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),(R Z3996 u107 107)⟩,⟨Z794,Z2020,Z3489,Z4062⟩,⟨Z1132,(R (R Z2272 u107 107) u112 112),Z3764,(R Z4127 u109 109)⟩⟩,⟨⟨(R u1 Z101 1),(R u30 Z1452 30),(R (R Z2748 u119 119) u125 125),Z3926⟩,⟨Z486,(R u34 Z1800 34),Z3085,Z4014⟩,⟨(R u18 (R u1 Z836 1) 18),Z2077,Z3572,(R Z4078 u62 62)⟩,⟨Z1182,Z2448,Z3808,Z4143⟩⟩,⟨⟨Z172,(R u63 Z1568 63),Z2799,(R Z3943 u14 14)⟩,⟨(R u79 Z555 79),Z1854,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4030⟩,⟨(R Z938 u20 20),(R u98 Z2160 98),Z3633,Z4095⟩,⟨(R Z1230 u84 84),Z2539,Z3841,Z4159⟩⟩,⟨⟨Z329,(R u34 (R u1 Z1663 1) 34),(R (R Z2906 u119 119) u128 128),(R Z3959 u14 14)⟩,⟨Z615,(R u98 Z1942 98),Z3328,Z4046⟩,⟨Z1057,Z2228,Z3719,(R Z4111 u103 103)⟩,⟨(R Z1285 u90 90),(R (R Z2619 u55 55) u59 59),Z3883,(R Z1285 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1401,(R Z2697 u84 84),Z3913⟩,⟨(R Z405 u70 70),(R u98 Z1742 98),Z2968,(R Z4000 u112 112)⟩,⟨(R (R Z799 u14 14) u15 15),Z2028,Z3496,Z4066⟩,⟨(R Z1153 u55 55),(R u13 Z2285 13),Z3784,(R Z4131 u109 109)⟩⟩,⟨⟨Z113,(R (R (R Z1494 u77 77) u94 94) u95 95),Z2756,(R Z3930 u109 109)⟩,⟨Z512,(R u34 Z1814 34),(R Z3094 u59 59),Z4018⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2122 34),Z3578,(R Z4082 u107 107)⟩,⟨Z1202,(R Z2457 u47 47),Z3817,Z4147⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u30 Z1617 30),Z2859,(R Z3947 u14 14)⟩,⟨Z575,(R (R Z1899 u103 103) u109 109),(R u63 Z3269 63),Z4034⟩,⟨Z961,Z2174,Z3641,Z4099⟩,⟨Z1235,(R u34 (R u18 Z2560 18) 34),Z3849,Z4163⟩⟩,⟨⟨(R u79 Z340 79),(R u98 (R u65 Z1689 65) 98),(R Z2911 u128 128),Z3983⟩,⟨(R (R (R u13 (R Z639 u5 5) 13) u14 14) u15 15),Z1962,Z3339,Z4050⟩,⟨Z1064,Z2232,Z3733,(R (R Z4115 u107 107) u112 112)⟩,⟨Z1343,(R (R Z2642 u119 119) u123 123),Z3895,Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1427,Z2710,(R Z3917 u62 62)⟩,⟨(R u13 (R u1 Z423 1) 13),Z1754,Z2994,Z4006⟩,⟨(R u79 Z808 79),Z2056,Z3524,(R Z4070 u112 112)⟩,⟨Z1158,Z2330,Z3791,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1498 u77 77) u94 94) u125 125),Z2782,Z3934⟩,⟨Z528,(R u98 Z1828 98),(R (R Z3118 u123 123) u128 128),(R Z4022 u103 103)⟩,⟨(R u82 Z902 82),(R u34 Z2134 34),Z3613,(R Z4086 u112 112)⟩,⟨Z1216,Z2488,Z3829,(R Z4151 u62 62)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z1631,Z2878,(R (R Z3951 u14 14) u109 109)⟩,⟨Z593,(R u34 Z1910 34),(R u63 Z3273 63),(R Z4038 u103 103)⟩,⟨(R Z966 u84 84),(R Z2192 u47 47),Z3680,(R (R Z4103 u103 103) u107 107)⟩,⟨Z1254,(R u98 (R u82 Z2586 82) 98),Z3861,(R Z4167 u62 62)⟩⟩,⟨⟨Z362,(R u34 Z1714 34),(R (R Z2933 u59 59) u61 61),Z3987⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R (R Z1983 u47 47) u55 55),Z3375,(R Z4054 u107 107)⟩,⟨Z1072,Z2240,Z3739,(R Z4119 u107 107)⟩,⟨(R Z1366 u59 59),Z2652,Z3901,(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1442 u84 84) u90 90),(R (R Z2726 u55 55) u61 61),Z3922⟩,⟨(R u65 Z441 65),Z1770,(R Z3015 u90 90),Z4010⟩,⟨Z815,Z2065,Z3540,Z4074⟩,⟨(R (R Z1177 u95 95) u119 119),Z2375,Z3800,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R u63 Z1557 63),Z2789,Z3938⟩,⟨(R u79 Z543 79),(R u98 Z1839 98),Z3220,Z4026⟩,⟨Z934,(R u98 Z2152 98),Z3618,Z4091⟩,⟨Z1223,Z2513,Z3833,Z4155⟩⟩,⟨⟨Z306,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2884 u55 55),(R Z3955 u14 14)⟩,⟨Z608,(R u34 Z1922 34),Z3322,Z4042⟩,⟨(R (R Z1044 u5 5) u22 22),Z2223,Z3686,(R Z4107 u103 103)⟩,⟨Z1277,Z2604,Z3875,Z1277⟩⟩,⟨⟨Z386,(R u98 Z1730 98),Z2947,Z3992⟩,⟨(R u111 (R u79 Z759 79) 111),Z2014,Z3446,Z4058⟩,⟨(R u82 Z1115 82),Z2265,Z3760,(R (R Z4123 u62 62) u107 107)⟩,⟨Z1375,(R Z2670 u20 20),Z3905,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1393 u95 95) u123 123),Z2681,Z3910⟩,⟨(R Z402 u70 70),(R u98 Z1737 98),(R Z2962 u123 123),(R Z3997 u109 109)⟩,⟨Z795,Z2021,Z3491,Z4063⟩,⟨Z1135,(R (R Z2274 u107 107) u112 112),Z3765,(R Z4128 u109 109)⟩⟩,⟨⟨(R u1 Z102 1),(R u30 (R u13 Z1453 13) 30),(R (R Z2750 u119 119) u125 125),Z3927⟩,⟨Z498,(R u34 Z1802 34),Z3091,(R Z4015 u62 62)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2080,Z3574,(R Z4079 u103 103)⟩,⟨Z1190,Z2450,Z3809,Z4144⟩⟩,⟨⟨Z185,(R u63 Z1571 63),Z2802,(R Z3944 u14 14)⟩,⟨(R Z562 u107 107),Z1855,(R (R Z3229 u94 94) u128 128),Z4031⟩,⟨(R Z940 u20 20),(R u98 Z2161 98),Z3635,Z4096⟩,⟨(R Z1231 u84 84),Z2541,Z3842,Z4160⟩⟩,⟨⟨(R u79 Z331 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2907 u119 119) u128 128),(R (R Z3960 u14 14) u62 62)⟩,⟨Z616,(R u98 Z1943 98),Z3333,Z4047⟩,⟨Z1058,Z2229,Z3721,(R Z4112 u103 103)⟩,⟨(R Z1286 u90 90),(R (R Z2620 u55 55) u59 59),Z3884,(R Z1286 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1404,(R Z2699 u84 84),Z3914⟩,⟨Z406,(R u98 (R Z1745 u66 66) 98),(R (R Z2990 u26 26) u62 62),Z4003⟩,⟨(R u79 Z804 79),Z2029,Z3498,(R Z4067 u103 103)⟩,⟨(R Z1154 u55 55),(R u13 Z2294 13),Z3786,(R (R Z4132 u62 62) u109 109)⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2778 u22 22) u62 62),(R Z3931 u112 112)⟩,⟨Z516,Z1824,(R Z3096 u59 59),Z4019⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2125 34),Z3579,(R Z4083 u109 109)⟩,⟨Z1210,(R Z2458 u47 47),Z3823,Z4148⟩⟩,⟨⟨(R u65 Z232 65),(R u30 Z1618 30),Z2870,(R Z3948 u14 14)⟩,⟨Z584,(R (R Z1900 u103 103) u109 109),(R u63 Z3270 63),Z4035⟩,⟨Z962,Z2179,Z3642,Z4100⟩,⟨Z1247,(R u34 (R u18 Z2561 18) 34),Z3854,(R Z4164 u62 62)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 (R u65 Z1692 65) 98),Z2912,Z3984⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z1965,Z3341,Z4051⟩,⟨Z1065,Z2233,Z3735,(R Z4116 u107 107)⟩,⟨Z1349,(R (R Z2645 u119 119) u123 123),(R Z3896 u14 14),Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1430,(R (R Z2721 u55 55) u61 61),(R Z3918 u14 14)⟩,⟨(R u13 (R u1 Z424 1) 13),Z1763,Z2997,Z4007⟩,⟨(R u79 Z809 79),(R (R Z2058 u103 103) u112 112),Z3536,Z4071⟩,⟨Z1161,Z2331,Z3792,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1499 u77 77) u95 95) u125 125),Z2783,Z3935⟩,⟨Z532,(R u98 Z1836 98),(R (R Z3119 u123 123) u128 128),(R Z4023 u107 107)⟩,⟨(R u82 Z912 82),(R u98 Z2145 98),Z3614,Z4087⟩,⟨Z1217,Z2499,Z3830,(R Z4152 u62 62)⟩⟩,⟨⟨(R (R (R u6 (R (R Z268 u2 2) u5 5) 6) u14 14) u22 22),Z1649,(R Z2880 u55 55),(R (R Z3952 u14 14) u112 112)⟩,⟨Z594,(R u34 Z1911 34),(R u63 Z3274 63),(R Z4039 u107 107)⟩,⟨(R Z967 u84 84),(R (R Z2193 u47 47) u59 59),Z3682,(R (R Z4104 u103 103) u109 109)⟩,⟨(R Z1260 u26 26),(R u98 (R u82 Z2587 82) 98),Z3863,(R Z1260 u26 26)⟩⟩,⟨⟨Z363,(R u34 Z1715 34),(R (R Z2934 u59 59) u61 61),Z3988⟩,⟨(R (R Z723 u70 70) u94 94),(R (R Z1984 u47 47) u55 55),Z3378,(R Z4055 u109 109)⟩,⟨Z1074,Z2241,Z3745,(R Z4120 u107 107)⟩,⟨(R Z1367 u59 59),Z2653,Z3902,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1444 u84 84) u90 90),Z2732,Z3923⟩,⟨(R u65 Z446 65),(R (R Z1793 u103 103) u107 107),(R Z3016 u90 90),Z4011⟩,⟨Z817,Z2067,Z3542,Z4075⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2376 u109 109) u112 112),Z3803,(R (R Z4140 u62 62) u112 112)⟩⟩,⟨⟨Z139,(R u63 Z1560 63),Z2793,(R Z3939 u62 62)⟩,⟨(R u79 Z544 79),(R u98 Z1840 98),(R (R Z3224 u125 125) u128 128),Z4027⟩,⟨Z935,(R u98 Z2154 98),Z3619,Z4092⟩,⟨Z1224,Z2525,Z3835,Z4156⟩⟩,⟨⟨Z310,(R (R Z1657 u95 95) u128 128),Z2897,(R Z3956 u14 14)⟩,⟨Z612,(R u98 Z1932 98),Z3323,Z4043⟩,⟨Z1051,Z2224,Z3688,(R Z4108 u103 103)⟩,⟨Z1280,(R (R Z2615 u55 55) u59 59),Z3880,Z1280⟩⟩,⟨⟨Z396,(R u98 Z1731 98),Z2948,(R Z3993 u103 103)⟩,⟨(R u111 (R u79 Z768 79) 111),Z2016,Z3449,Z4059⟩,⟨(R (R Z1126 u70 70) u94 94),Z2269,Z3761,(R (R Z4124 u109 109) u112 112)⟩,⟨Z1381,(R Z2671 u20 20),(R Z3906 u103 103),Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1394,Z2690,Z3911⟩,⟨(R Z403 u70 70),(R u98 Z1739 98),(R (R Z2964 u123 123) u125 125),(R Z3998 u109 109)⟩,⟨Z796,Z2025,Z3493,(R Z4064 u62 62)⟩,⟨Z1141,Z2281,Z3773,(R Z4129 u109 109)⟩⟩,⟨⟨(R u1 Z103 1),(R u30 (R u13 Z1455 13) 30),(R (R Z2752 u119 119) u125 125),(R Z3928 u103 103)⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 Z1811 34),(R Z3092 u59 59),(R Z4016 u62 62)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2112 u107 107) u109 109),Z3575,(R Z4080 u103 103)⟩,⟨Z1191,Z2453,Z3813,Z4145⟩⟩,⟨⟨(R Z189 u66 66),Z1606,Z2804,(R Z3945 u14 14)⟩,⟨Z565,Z1866,(R u63 Z3236 63),Z4032⟩,⟨(R Z941 u20 20),(R u98 Z2163 98),Z3637,Z4097⟩,⟨(R Z1233 u84 84),(R u34 (R u18 Z2551 18) 34),Z3847,(R Z4161 u62 62)⟩⟩,⟨⟨Z332,(R u34 (R u1 Z1668 1) 34),(R (R Z2909 u119 119) u128 128),Z3981⟩,⟨Z617,(R u98 Z1948 98),Z3335,Z4048⟩,⟨Z1059,Z2230,Z3722,(R (R Z4113 u62 62) u103 103)⟩,⟨Z1287,Z2624,Z3885,Z1287⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1413,Z2700,Z3915⟩,⟨(R u13 (R u1 Z417 1) 13),Z1746,(R (R Z2991 u26 26) u62 62),Z4004⟩,⟨(R u79 Z805 79),Z2031,Z3500,(R Z4068 u107 107)⟩,⟨(R Z1155 u55 55),(R (R Z2297 u47 47) u61 61),Z3787,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R (R Z2779 u22 22) u62 62),Z3932⟩,⟨Z521,(R u98 Z1826 98),Z3111,Z4020⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2128 34),Z3601,(R Z4084 u109 109)⟩,⟨Z1211,(R Z2459 u47 47),Z3826,Z4149⟩⟩,⟨⟨(R u65 Z233 65),(R u30 Z1620 30),Z2871,(R (R Z3949 u14 14) u103 103)⟩,⟨Z585,Z1905,(R u63 Z3271 63),Z4036⟩,⟨Z963,Z2185,Z3644,(R Z4101 u62 62)⟩,⟨Z1248,(R u98 (R u82 Z2577 82) 98),Z3858,Z4165⟩⟩,⟨⟨(R Z349 u103 103),(R u98 (R u65 Z1694 65) 98),Z2920,Z3985⟩,⟨(R (R Z720 u77 77) u94 94),(R (R Z1979 u47 47) u55 55),Z3343,Z4052⟩,⟨Z1069,Z2235,Z3737,(R Z4117 u107 107)⟩,⟨(R Z1363 u59 59),(R (R Z2646 u119 119) u123 123),Z3899,(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1439,(R (R Z2722 u55 55) u61 61),Z3920⟩,⟨(R u65 Z434 65),Z1764,Z3003,Z4008⟩,⟨(R u79 Z811 79),(R (R Z2059 u103 103) u112 112),Z3538,Z4072⟩,⟨Z1167,(R (R Z2354 u14 14) u62 62),Z3794,(R Z4137 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z2787,Z3936⟩,⟨(R u79 Z539 79),(R u98 Z1837 98),(R (R Z3120 u123 123) u128 128),(R Z4024 u109 109)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R u98 Z2148 98),Z3616,Z4089⟩,⟨Z1218,Z2511,Z3831,Z4153⟩⟩,⟨⟨(R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22),(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2881 u55 55),(R Z3953 u14 14)⟩,⟨Z599,(R u34 Z1916 34),Z3317,(R Z4040 u109 109)⟩,⟨Z1023,(R (R Z2195 u47 47) u59 59),Z3683,(R (R Z4105 u103 103) u112 112)⟩,⟨Z1273,Z2594,Z3866,Z1273⟩⟩,⟨⟨Z378,(R u34 Z1716 34),(R (R Z2935 u59 59) u61 61),Z3989⟩,⟨(R u79 Z755 79),Z2011,Z3397,(R Z4056 u112 112)⟩,⟨(R u82 Z1103 82),Z2242,Z3756,(R Z4121 u107 107)⟩,⟨Z1369,Z2655,Z3903,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1446 u84 84) u90 90),Z2733,Z3924⟩,⟨(R u65 Z447 65),(R (R Z1794 u103 103) u107 107),(R Z3017 u90 90),Z4012⟩,⟨Z820,Z2070,Z3543,Z4076⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2377 u109 109) u112 112),Z3805,Z4141⟩⟩,⟨⟨Z141,(R u63 Z1562 63),Z2794,(R Z3941 u14 14)⟩,⟨Z546,(R u98 Z1841 98),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4028⟩,⟨Z936,(R u98 Z2157 98),Z3620,Z4093⟩,⟨Z1228,Z2537,Z3837,(R Z4157 u62 62)⟩⟩,⟨⟨Z319,(R (R Z1658 u94 94) u128 128),Z2898,(R Z3957 u14 14)⟩,⟨Z613,(R u98 Z1936 98),Z3325,Z4044⟩,⟨Z1052,Z2226,Z3716,(R Z4109 u103 103)⟩,⟨(R Z1282 u90 90),(R (R Z2616 u55 55) u59 59),Z3881,(R Z1282 u90 90)⟩⟩,⟨⟨Z397,(R u98 Z1732 98),(R (R Z2959 u123 123) u125 125),(R Z3994 u103 103)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u95 95),Z2017,Z3473,Z4060⟩,⟨Z1129,(R (R Z2270 u107 107) u112 112),Z3762,(R Z4125 u109 109)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2673 u20 20),(R Z3907 u107 107),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
