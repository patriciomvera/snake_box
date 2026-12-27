import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131954281152576) (lf 155655) (lf 155655)) (lf 96768768655502) (lf 7852499029) (lf 3260675)) (node (lf 113811198713999) (lf 66524279136281) (lf 68725718556701) (lf 3539279)) (node (lf 84628054252200188107194376) (lf 11953940565911115726914) (lf 62129454243881) (lf 3416479)) (node (lf 1482921) (lf 15906480331) (lf 1666395641519685682) (lf 827422))) (node (node (node (lf 10134610055) (lf 138552290541646) (lf 10134610055) (lf 10134610055)) (lf 106114751766673) (lf 1540278906820018198) (lf 3244315)) (node (lf 97317584773263) (lf 12684976283) (lf 139103053652125) (lf 3408225)) (node (lf 51129237069845) (lf 127008023109831) (lf 1925227) (lf 128652524994576)) (node (lf 127005338427527) (lf 936862535504150670) (lf 139104664576213) (lf 14630469667))) (node (node (node (lf 5033287691) (lf 136354072559706) (lf 5033287691) (lf 5033287691)) (lf 8929043885775664726162) (lf 123709622509781) (lf 3309863)) (node (lf 14161436819) (lf 16980091061) (lf 123709823778976) (lf 3391851)) (node (lf 1318945) (lf 13490512009) (lf 68726792478765) (lf 15435874328)) (node (lf 8560118009301034123400) (lf 123709085573321) (lf 1892567) (lf 123156980039726))) (node (node (node (lf 918828892453707914) (lf 131956831289446) (lf 918828892453707914) (lf 918828892453707914)) (lf 3825655859) (lf 121510733439131) (lf 3547567)) (node (lf 47830836371475) (lf 1581121) (lf 2007269) (lf 3473779)) (node (lf 123708011454621) (lf 129207314784459) (lf 1657386792527921232) (lf 126454307012636)) (node (lf 11879686315) (lf 50033618214931) (lf 68727329235005) (lf 15369420854)))) (node (node (node (node (lf 1335431) (lf 14630469699) (lf 1335431) (lf 1335431)) (lf 62125695672337) (lf 16443416787) (lf 3449251)) (node (lf 1187857) (lf 66524816023577) (lf 139103322218715) (lf 3424599)) (node (lf 50029725442067) (lf 1876173) (lf 66528037642281) (lf 3539325)) (node (lf 1876149) (lf 15906611405) (lf 16443662515) (lf 16107044894))) (node (node (node (lf 13355901063) (lf 128657222615126) (lf 13355901063) (lf 13355901063)) (lf 132504104607889) (lf 14430134471) (lf 3359007)) (node (lf 1204243) (lf 12617924762) (lf 1843297) (lf 3514795)) (node (lf 51131384569869) (lf 1646665) (lf 1630362445917274154) (lf 138548129792016)) (node (lf 3288670247) (lf 1712209) (lf 139104664330421) (lf 16107044899))) (node (node (node (lf 10403045515) (lf 128657893703776) (lf 10403045515) (lf 10403045515)) (lf 7852236853) (lf 136903762043081) (lf 3391789)) (node (lf 29139004497941) (lf 106115557138589) (lf 106993846205060452603936802) (lf 3539307)) (node (lf 53328528793625) (lf 14564270217) (lf 132507057873101) (lf 16643981336)) (node (lf 11611234443) (lf 132506252353741) (lf 2039929) (lf 128654538260526))) (node (node (node (lf 17043571204103) (lf 131957099724906) (lf 17043571204103) (lf 17043571204103)) (lf 101717107957927) (lf 120960977617050) (lf 3293509)) (node (lf 100065692762246) (lf 106115557171361) (lf 1612345848116297766) (lf 3252619)) (node (lf 319523) (lf 981897982156300426) (lf 132507057856721) (lf 136349911810076)) (node (lf 15906250925) (lf 133605361361107) (lf 1711436585662906428) (lf 133053121708086)))) (node (node (node (node (lf 89070240874630) (lf 119860592590926) (lf 89070240874630) (lf 89070240874630)) (lf 106114751783085) (lf 14564368533) (lf 3408135)) (node (lf 26939175837705) (lf 106115288719529) (lf 139103053766861) (lf 3359067)) (node (lf 10537361555) (lf 47834058006599) (lf 132506789404873) (lf 100065222246416)) (node (lf 88858040197222780681601030) (lf 1695823) (lf 2007157) (lf 11677319203))) (node (node (node (lf 13745036271623) (lf 138552827412566) (lf 13745036271623) (lf 13745036271623)) (lf 63225610002451) (lf 66526963769431) (lf 3178789)) (node (lf 5570453523) (lf 68723570810909) (lf 1585320401054597152) (lf 3408231)) (node (lf 121506840682651) (lf 5973352521) (lf 129758144512202) (lf 11677319192)) (node (lf 11879653543) (lf 62127843434513) (lf 9298276040562678857908) (lf 16912449571))) (node (node (node (lf 13624369291) (lf 138553498501216) (lf 13624369291) (lf 13624369291)) (lf 12148170901) (lf 1117015867454554312) (lf 3162419)) (node (lf 1237015) (lf 139101174472861) (lf 1089999767986790562) (lf 3441009)) (node (lf 35736342732825) (lf 58829979623499) (lf 139104396091565) (lf 95667980976156)) (node (lf 129204361715851) (lf 132506252353681) (lf 1693419988130267192) (lf 138550143057966))) (node (node (node (lf 43433863553039) (lf 133057014022256) (lf 43433863553039) (lf 43433863553039)) (lf 12416639127) (lf 1810525) (lf 3162443)) (node (lf 31337759301641) (lf 106115490054320) (lf 15638257831) (lf 3449251)) (node (lf 1368227) (lf 5436448843) (lf 132506990739664) (lf 11677319198)) (node (lf 3154468903) (lf 133605361344659) (lf 139104127525053) (lf 113262583201856)))) (node (node (node (node (lf 4765048839) (lf 128656685744206) (lf 4765048839) (lf 4765048839)) (lf 132503030849705) (lf 1761367) (lf 3522833)) (node (lf 82208726765350394861289480) (lf 1116994424628740264) (lf 123709890928797) (lf 3490139)) (node (lf 14698111115) (lf 56630151012359) (lf 9150666052579048063144) (lf 119856431841296)) (node (lf 100616656707719) (lf 1504246261309030414) (lf 68727329415221) (lf 12885426211))) (node (node (node (lf 109962438246537) (lf 126458467762266) (lf 109962438246537) (lf 109962438246537)) (lf 16308936883) (lf 66526426865689) (lf 3309861)) (node (lf 12013723795) (lf 12953559213) (lf 123709890896033) (lf 3211625)) (node (lf 2080595991) (lf 99135754527527676485877768) (lf 1941613) (lf 14362001432)) (node (lf 11879653513) (lf 62127843385361) (lf 2039991) (lf 11677491246))) (node (node (node (lf 42333143965709) (lf 16242221170) (lf 42333143965709) (lf 42333143965709)) (lf 16443187381) (lf 1558296054712647754) (lf 3277117)) (node (lf 30238650343447) (lf 532511) (lf 958565) (lf 3539313)) (node (lf 53328528744465) (lf 99739700883462732043010058) (lf 8855504637150434525356) (lf 117658213859356)) (node (lf 3288703019) (lf 50033618231379) (lf 16712016057) (lf 117659958689846))) (node (node (node (lf 81605370723245044522893318) (lf 138554706460786) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 828762948696850582) (lf 53332555816989) (lf 3408207)) (node (lf 84626873552489231146975240) (lf 581699) (lf 1044962122311188646) (lf 3187075)) (node (lf 10773348927599370633250) (lf 6241787981) (lf 1990771) (lf 13825064990)) (node (lf 96218744414351) (lf 1744981) (lf 139104060407996) (lf 12885729344))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133053792796736) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218677297294) (lf 7852433429) (lf 3293443)) (node (lf 113811198697611) (lf 66524816023605) (lf 68725718491165) (lf 3342675)) (node (lf 1269787) (lf 1679561) (lf 66527500755017) (lf 3441021)) (node (lf 1876137) (lf 13758980237) (lf 1666395090623021106) (lf 1875998))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (lf 132504104607917) (lf 14564384979) (lf 3277083)) (node (lf 114909770817679) (lf 12013887643) (lf 8265136760400524181660) (lf 3440993)) (node (lf 51131384569883) (lf 118211393151111) (lf 59930565173323) (lf 131951059927056)) (node (lf 8486285992611741450374) (lf 114363102478478) (lf 139104664576181) (lf 15033720928))) (node (node (node (lf 5033385995) (lf 138553095848026) (lf 5033385995) (lf 5033385995)) (lf 1482805) (lf 136903762043093) (lf 3162411)) (node (lf 7748434236364146507923) (lf 12684992669) (lf 123709555343520) (lf 3441003)) (node (lf 18144022470681) (lf 14564335817) (lf 68727060930637) (lf 15704342552)) (node (lf 1400875) (lf 132505178595529) (lf 1892535) (lf 11677769774))) (node (node (node (lf 1171471) (lf 133056342933606) (lf 1171471) (lf 1171471)) (lf 31339772796951) (lf 121510733373595) (lf 3178821)) (node (lf 47830836371463) (lf 4362543153) (lf 1892455) (lf 3506547)) (node (lf 123708011454609) (lf 129207314800843) (lf 1657386792527921200) (lf 128653330300956)) (node (lf 12684992683) (lf 63227757748243) (lf 68726792364093) (lf 126456051843126)))) (node (node (node (node (lf 1204363) (lf 16107044931) (lf 1204363) (lf 1204363)) (lf 62125695639569) (lf 14295916693) (lf 3482023)) (node (lf 26939175854093) (lf 66524279021593) (lf 123709890977949) (lf 3473751)) (node (lf 50029725442059) (lf 1876181) (lf 62129453998121) (lf 3383707)) (node (lf 1026919682631073954) (lf 14832738445) (lf 16309313715) (lf 16241279006))) (node (node (node (lf 13356032135) (lf 131955757547606) (lf 13356032135) (lf 13356032135)) (lf 8855234388183685070992) (lf 972895731106496662) (lf 3440927)) (node (lf 3422724115) (lf 12617859226) (lf 1585320401323098192) (lf 3539297)) (node (lf 85837127663781805736280084) (lf 5973286983) (lf 1630361895557480490) (lf 10469212184)) (node (lf 3825606697) (lf 44535523123217) (lf 9298276040563618513108) (lf 16107462768))) (node (node (node (lf 11476787339) (lf 131956428636256) (lf 11476787339) (lf 11476787339)) (lf 7852171285) (lf 136904298930389) (lf 3522861)) (node (lf 46731190542357) (lf 139101174472885) (lf 133606435250403) (lf 3285391)) (node (lf 35736342749201) (lf 15638012041) (lf 132507057873069) (lf 16912449560)) (node (lf 15772000427) (lf 132505178579089) (lf 66528306077785) (lf 131953073193006))) (node (node (node (lf 43431850270727) (lf 133056611369066) (lf 43431850270727) (lf 43431850270727)) (lf 12416639155) (lf 120960977551514) (lf 3342661)) (node (lf 117657878806662) (lf 106115557105825) (lf 1612345848116068390) (lf 3375481)) (node (lf 352291) (lf 1053955576194228362) (lf 132507057856689) (lf 138548935098396)) (node (lf 15906349229) (lf 120410819158163) (lf 1711436585126035516) (lf 136351656640566)))) (node (node (node (node (lf 1105927) (lf 123159127523406) (lf 1105927) (lf 1105927)) (lf 132503030849709) (lf 16443482325) (lf 3424519)) (node (lf 44531361882121) (lf 136902151184567) (lf 121510733389981) (lf 3391835)) (node (lf 10537361547) (lf 56630151028807) (lf 132506789404841) (lf 105562780467216)) (node (lf 100617059377319) (lf 43435743043599) (lf 68727597867123) (lf 11678277678))) (node (node (node (lf 22541666230281) (lf 123159932829786) (lf 22541666230281) (lf 22541666230281)) (lf 11289650596080848748562) (lf 53332287348761) (lf 3195173)) (node (lf 10403094675) (lf 68723570745373) (lf 12986944727638820388896) (lf 3424615)) (node (lf 6936696433977169445004) (lf 7047094345) (lf 129758144512170) (lf 12214255640)) (node (lf 12416524455) (lf 62128917192781) (lf 2040051) (lf 16912769148))) (node (node (node (lf 13624500363) (lf 15436914790) (lf 13624500363) (lf 13624500363)) (lf 16443154611) (lf 1794139) (lf 3277107)) (node (lf 17044108140563) (lf 9298023808193998979228) (lf 827491) (lf 3457393)) (node (lf 53328528777241) (lf 58829979639883) (lf 132507057627309) (lf 100066027552796)) (node (lf 15771984011) (lf 8855378520966094717072) (lf 1693419988130136120) (lf 105565330604086))) (node (node (node (lf 43432789794827) (lf 136355548954736) (lf 43432789794827) (lf 43432789794827)) (lf 12282388647) (lf 53332555817045) (lf 3342667)) (node (lf 48929945346057) (lf 106115490054304) (lf 128108608413863) (lf 3473785)) (node (lf 1400995) (lf 6241755211) (lf 132506990739632) (lf 12214255646)) (node (lf 11142049619144025096206) (lf 981902380739747986) (lf 139104597410012) (lf 117660629778496)))) (node (node (node (node (lf 79187223900077411688054791) (lf 131955220676686) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 106114751783057) (lf 1540279456911474758) (lf 3375385)) (node (lf 82209907356971112272592904) (lf 1116998273120764072) (lf 139103322218701) (lf 3539291)) (node (lf 981870491076804746) (lf 56630687883271) (lf 8855486620552901755048) (lf 123154966773776)) (node (lf 127005875314855) (lf 1504245711217672206) (lf 68727597867093) (lf 12886237248))) (node (node (node (lf 1138699) (lf 128657491050586) (lf 1138699) (lf 1138699)) (lf 12282388627) (lf 53332287234073) (lf 3326245)) (node (lf 14161207443) (lf 12953559197) (lf 123709622460577) (lf 3309929)) (node (lf 2080595983) (lf 14027399367) (lf 68727060930667) (lf 14630469656)) (node (lf 15637815465) (lf 62128917192721) (lf 1990887) (lf 113261375242286))) (node (node (node (lf 95118293082253) (lf 16644874360) (lf 95118293082253) (lf 95118293082253)) (lf 16443220149) (lf 1558296054712647706) (lf 3309885)) (node (lf 47830836387863) (lf 450607) (lf 1876195) (lf 3359091)) (node (lf 53330676293657) (lf 99740291179273090748661770) (lf 9298226494919463764140) (lf 119857237147676)) (node (lf 3020251149) (lf 63227757764691) (lf 1121530463204868280) (lf 119858981978166))) (node (node (node (lf 96216999387275) (lf 138555109113976) (lf 96216999387275) (lf 96216999387275)) (lf 1515577) (lf 68725718605853) (lf 3440975)) (node (lf 84628054144109948558278664) (lf 614467) (lf 1908841) (lf 3219847)) (node (lf 1384611) (lf 100344827939109294114947084) (lf 64329148555347) (lf 14362001438)) (node (lf 792729753094504590) (lf 5973385299) (lf 3162371) (lf 15369502784))))) (node (node (node (node (node (lf 1138823) (lf 136352327729216) (lf 1138823) (lf 1138823)) (lf 1450033) (lf 14564368595) (lf 3326211)) (node (lf 113811198697607) (lf 66524279119897) (lf 123709890978005) (lf 3359063)) (node (lf 17044376608779) (lf 1745097) (lf 66527500754985) (lf 3473789)) (node (lf 1482925) (lf 14832771277) (lf 16443662563) (lf 15435874334))) (node (node (node (lf 13355835527) (lf 15369683030) (lf 13355835527) (lf 13355835527)) (lf 106114751733905) (lf 14564384967) (lf 3490077)) (node (lf 114910844690577) (lf 103366039781530) (lf 9298154428528259072156) (lf 3473761)) (node (lf 51131384602653) (lf 127007486173319) (lf 1630362445917470794) (lf 133050571571216)) (node (lf 8486322021408760414342) (lf 114363102445710) (lf 139104933028021) (lf 15436374118))) (node (node (node (lf 5033517067) (lf 15369764960) (lf 5033517067) (lf 5033517067)) (lf 7852171315) (lf 123709622509769) (lf 3309867)) (node (lf 1220629) (lf 16980091053) (lf 1859683) (lf 3457387)) (node (lf 53328528793629) (lf 15638077641) (lf 68727060930605) (lf 16107044888)) (node (lf 10994466657705893576714) (lf 132506252353743) (lf 1761463) (lf 15369355310))) (node (node (node (lf 17043571204107) (lf 136354877866086) (lf 17043571204107) (lf 17043571204107)) (lf 3825655847) (lf 120410684874907) (lf 3195205)) (node (lf 47832447049751) (lf 11806208974138999439392) (lf 57731273482311) (lf 3539315)) (node (lf 105563922071696) (lf 129206509461643) (lf 1657386792527724592) (lf 131951865233436)) (node (lf 15906218155) (lf 102158438020455122562727954) (lf 1711436585663037532) (lf 128655075131446)))) (node (node (node (node (lf 1335435) (lf 16912449603) (lf 1335435) (lf 1335435)) (lf 62126769446929) (lf 14832836821) (lf 3547567)) (node (lf 44531361898509) (lf 106115288719541) (lf 139103053766869) (lf 3490135)) (node (lf 50029859659787) (lf 125358554317000) (lf 108807751456828358694338600) (lf 9663922192)) (node (lf 1368103) (lf 15906480269) (lf 16309182643) (lf 16643981342))) (node (node (node (lf 7305658333200028598407) (lf 133055269191766) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8855301943827363070096) (lf 1777753) (lf 3473695)) (node (lf 1812127763) (lf 11946770586) (lf 1585320401323098144) (lf 3342691)) (node (lf 85837127663781805736280076) (lf 7047028807) (lf 130307900334251) (lf 245784)) (node (lf 7046832169) (lf 62128917192783) (lf 9298276040563618513076) (lf 16241680498))) (node (node (node (lf 13624270987) (lf 133055940280416) (lf 13624270987) (lf 13624270987)) (lf 12416622771) (lf 136904298930377) (lf 3522863)) (node (lf 116558702747794) (lf 106115557073053) (lf 1053968771944571042) (lf 3375473)) (node (lf 53330676293663) (lf 1663051) (lf 139104127639725) (lf 10469228572)) (node (lf 11745452171) (lf 132506252353737) (lf 66528306077753) (lf 133052584837166))) (node (node (node (lf 25840603766799) (lf 136355146301546) (lf 25840603766799) (lf 25840603766799)) (lf 101717107859607) (lf 990912328639266970) (lf 3211591)) (node (lf 117659959222418) (lf 106115288670369) (lf 1612345298024710182) (lf 3408249)) (node (lf 417827) (lf 1053962173263995018) (lf 132507057660081) (lf 286750)) (node (lf 8707709976289488486540) (lf 133605361377491) (lf 139104664527069) (lf 138550679928886)))) (node (node (node (node (lf 1543626759) (lf 15369617486) (lf 1543626759) (lf 1543626759)) (lf 106114751783081) (lf 16443416725) (lf 3211535)) (node (lf 44533509398541) (lf 136902151184565) (lf 139103053766813) (lf 3440987)) (node (lf 14698127515) (lf 56630687899719) (lf 136905372803241) (lf 113259361976336)) (node (lf 96218610196615) (lf 1504246261309063238) (lf 66528306159701) (lf 12214255651))) (node (node (node (lf 40133852274697) (lf 14630559834) (lf 40133852274697) (lf 40133852274697)) (lf 12282405043) (lf 66526426882073) (lf 3227941)) (node (lf 12013707411) (lf 11658630518499183001628) (lf 123709890961617) (lf 3457383)) (node (lf 8117414157133615939732) (lf 7047159881) (lf 129758144315562) (lf 12885426200)) (node (lf 15637749927) (lf 62127843418129) (lf 2040039) (lf 100067235512366))) (node (node (node (lf 15944059559947) (lf 15705350250) (lf 15944059559947) (lf 15944059559947)) (lf 12685090997) (lf 51133398278219) (lf 3309875)) (node (lf 47830433718291) (lf 532535) (lf 860261) (lf 3482023)) (node (lf 53328528777233) (lf 58829174300683) (lf 9298240007368016167116) (lf 105563585773596)) (node (lf 8633859947400709554314) (lf 8855446076609772716176) (lf 1693419987324829752) (lf 12214362166))) (node (node (node (lf 43432789794823) (lf 138554572243056) (lf 43432789794823) (lf 43432789794823)) (lf 12282388631) (lf 53332555817037) (lf 3457357)) (node (lf 48929945329673) (lf 106115489988768) (lf 15504007335) (lf 3506553)) (node (lf 1466531) (lf 7315497035) (lf 132506990543024) (lf 12885426206)) (node (lf 97318524510375) (lf 1089988771796639890) (lf 139104597409980) (lf 119859653066816)))) (node (node (node (node (lf 9597689991) (lf 133054732320846) (lf 9597689991) (lf 9597689991)) (lf 132504104607919) (lf 1540279456911474710) (lf 3490073)) (node (lf 82209907429036952849072140) (lf 12685041835) (lf 139103322218653) (lf 3318163)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 9150634525732254580904) (lf 15369109520)) (node (lf 100617059360903) (lf 114912858300559) (lf 68727597867061) (lf 13825064995))) (node (node (node (lf 5033271307) (lf 131956025983066) (lf 5033271307) (lf 5033271307)) (lf 16308953267) (lf 66526963769369) (lf 3162407)) (node (lf 12013756563) (lf 16980123837) (lf 123709823844560) (lf 3342697)) (node (lf 2080563215) (lf 14564270279) (lf 62129722712109) (lf 15033171992)) (node (lf 12416524425) (lf 123709085573325) (lf 1990871) (lf 117659421818926))) (node (node (node (lf 774704907479523466) (lf 16913309820) (lf 774704907479523466) (lf 774704907479523466)) (lf 9002857885867424759956) (lf 1558296054712582170) (lf 3350935)) (node (lf 47830433718279) (lf 450591) (lf 1908965) (lf 3391859)) (node (lf 53330676293649) (lf 99740291233316286277107722) (lf 9298240007367613317292) (lf 123155772080156)) (node (lf 4094042157) (lf 63227623530515) (lf 2072701) (lf 123157516910646))) (node (node (lf 96216999387271) (lf 31339772813337) (lf 68725987057741) (lf 3457359)) (node (lf 84628054252200188107210772) (lf 680003) (lf 66528037642343) (lf 3375485)) (node (lf 1417379) (lf 14027432139) (lf 1666395641519816786) (lf 14630469662)) (node (lf 96768768688294) (lf 5704933397) (lf 3187075) (lf 126456722931776))))) (node (node (node (node (node (lf 1204359) (lf 138551351017536) (lf 1204359) (lf 1204359)) (lf 62125695688721) (lf 14832804051) (lf 3350935)) (node (lf 927820697673220230) (lf 66524816023593) (lf 123709890977997) (lf 3408215)) (node (lf 50029859676187) (lf 1745101) (lf 66528037642313) (lf 3506557)) (node (lf 1876141) (lf 15906513101) (lf 16443662547) (lf 15704342558))) (node (node (node (lf 11208417415) (lf 126458199326806) (lf 11208417415) (lf 11208417415)) (lf 132504104607913) (lf 14564384919) (lf 3522845)) (node (lf 7674638247921714299016) (lf 12617924778) (lf 9298167940976408625308) (lf 3490145)) (node (lf 51131384569877) (lf 1035945575462789254) (lf 1630362445917470762) (lf 136349106503696)) (node (lf 1384489) (lf 113813011087502) (lf 136905641074869) (lf 15704809578))) (node (node (node (lf 13624254603) (lf 126458870415456) (lf 13624254603) (lf 13624254603)) (lf 4094107701) (lf 136904298930391) (lf 3326251)) (node (lf 15944596496403) (lf 16980091037) (lf 63229100089443) (lf 3506539)) (node (lf 18144022437905) (lf 15638143177) (lf 139104396091627) (lf 16241279000)) (node (lf 11745468587) (lf 132505178595473) (lf 1117025763931635894) (lf 126455514972206))) (node (node (node (lf 43431850270731) (lf 138553901154406) (lf 43431850270731) (lf 43431850270731)) (lf 3691405351) (lf 120960977617098) (lf 3260741)) (node (lf 118209782145171) (lf 106115557171377) (lf 1612345848116297798) (lf 3309941)) (node (lf 123156108116112) (lf 129207314768011) (lf 1657386792259289136) (lf 133051376877596)) (node (lf 12685025453) (lf 118211795902611) (lf 1711436585663037500) (lf 131953610063926)))) (node (node (node (node (lf 1335443) (lf 117661569302606) (lf 1335443) (lf 1335443)) (lf 91880723694654925561987088) (lf 16443449557) (lf 3383707)) (node (lf 26939175854089) (lf 136901614297269) (lf 121510733455517) (lf 3539287)) (node (lf 10404368998033136959498) (lf 1630279) (lf 136905372803303) (lf 95667175669776)) (node (lf 30239321546759) (lf 8707854109071898132620) (lf 1099011914909499570) (lf 16912449566))) (node (node (node (lf 1122313) (lf 136353804124246) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 48934106603545) (lf 3522847)) (node (lf 5570224147) (lf 1548349) (lf 1585320401323032608) (lf 3359079)) (node (lf 85837127663781805736230924) (lf 4899528713) (lf 130307900137643) (lf 1335320)) (node (lf 7046897705) (lf 53331750412305) (lf 9150688575524852891828) (lf 16644333688))) (node (node (node (lf 11476885643) (lf 136354475212896) (lf 11476885643) (lf 11476885643)) (lf 12685058227) (lf 1117012018962530504) (lf 3211569)) (node (lf 116560313360530) (lf 139101174472877) (lf 1089997568963535010) (lf 3408241)) (node (lf 18143888220177) (lf 58829174317131) (lf 139104396091597) (lf 10940022812)) (node (lf 15772016811) (lf 132505178546321) (lf 1693419988130267224) (lf 136351119769646))) (node (node (node (lf 43432789811215) (lf 138554169589866) (lf 43432789811215) (lf 43432789811215)) (lf 12416639143) (lf 120410617757850) (lf 3375433)) (node (lf 117659959222406) (lf 869298094524989600) (lf 15638257863) (lf 3424633)) (node (lf 811043) (lf 1679437) (lf 132506789224625) (lf 1335326)) (node (lf 1433647) (lf 120410953375891) (lf 139104664395965) (lf 12885450816)))) (node (node (node (node (lf 4764852231) (lf 126457662455886) (lf 4764852231) (lf 4764852231)) (lf 97318524493969) (lf 9003002018649834406036) (lf 3490065)) (node (lf 44533509398537) (lf 136902151184553) (lf 139103322218709) (lf 3473755)) (node (lf 14698111123) (lf 56630687948871) (lf 132506789159081) (lf 117657408552976)) (node (lf 127005338443943) (lf 1504246261309063182) (lf 66528306159669) (lf 12215148598))) (node (node (node (lf 109962438189190) (lf 15369715802) (lf 109962438189190) (lf 109962438189190)) (lf 12148170899) (lf 53332287332377) (lf 3260709)) (node (lf 10403111059) (lf 12953559221) (lf 123709890961569) (lf 3506535)) (node (lf 8117414155484147122316) (lf 7047028745) (lf 129207784521898) (lf 13825064984)) (node (lf 12416589993) (lf 62128917192777) (lf 2040023) (lf 105564793733166))) (node (node (node (lf 24740957921293) (lf 16108003440) (lf 24740957921293) (lf 24740957921293)) (lf 12416622741) (lf 50033349713947) (lf 3244349)) (node (lf 17044108140551) (lf 532527) (lf 893029) (lf 3506545)) (node (lf 35736342700049) (lf 58829979607051) (lf 9298240007368016167084) (lf 113260167282716)) (node (lf 1417261) (lf 1728595) (lf 16712114393) (lf 113261912113206))) (node (node (node (lf 43433863667727) (lf 136355683172466) (lf 43433863667727) (lf 43433863667727)) (lf 12282290327) (lf 68725987057755) (lf 3359055)) (node (lf 48932092846101) (lf 106115221553312) (lf 127008828350631) (lf 3539321)) (node (lf 1859747) (lf 5167996941) (lf 132506722107568) (lf 548894)) (node (lf 97318524510351) (lf 1089990970819895442) (lf 139104597278908) (lf 123158187999296)))) (node (node (node (node (lf 11208302727) (lf 136353267253326) (lf 11208302727) (lf 11208302727)) (lf 132503030849681) (lf 1540279456911376406) (lf 3522841)) (node (lf 82209907429036952849055752) (lf 12685041819) (lf 139103053717661) (lf 3375457)) (node (lf 15944730714125) (lf 113812943986823) (lf 9150666052578913616040) (lf 126453501706256)) (node (lf 127005875364007) (lf 114363102478534) (lf 112434528969722038816768052) (lf 14362632278))) (node (node (node (lf 1812062219) (lf 133055537627226) (lf 1812062219) (lf 1812062219)) (lf 16308920467) (lf 66526426767385) (lf 3211559)) (node (lf 14161240211) (lf 12685058205) (lf 123709823844512) (lf 3359083)) (node (lf 10551681742394114621454) (lf 15638012103) (lf 68726792478797) (lf 1875992)) (node (lf 15637881001) (lf 132505178595533) (lf 1990839) (lf 119858445107246))) (node (node (node (lf 918828891648401546) (lf 128658296356966) (lf 918828891648401546) (lf 918828891648401546)) (lf 1499191) (lf 1558295504352788506) (lf 3375425)) (node (lf 47832447000599) (lf 385055) (lf 1941733) (lf 3424627)) (node (lf 106113677893777) (lf 120410416455883) (lf 1974385) (lf 15369207836)) (node (lf 90673421238059478307651596) (lf 63228026216531) (lf 68727329366077) (lf 12214640694))) (node (node (lf 113809185431687) (lf 31339772715033) (lf 68725987057693) (lf 3490127)) (node (lf 84628054252200188107210760) (lf 811075) (lf 62129454243913) (lf 3391869)) (node (lf 1417385) (lf 14832738507) (lf 1666395641519816754) (lf 15033171998)) (node (lf 96768768688270) (lf 6241853525) (lf 3195139) (lf 128655746220096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8a43ec3430619 0x1aba43fc3a70676 0x1c2c31448818e16 0x211c27e884e9107) (w 0x212c21e8744910b 0xb643c6488790e6 0x222e37886ee9113 0x223637786f10da1)) (q (w 0x1a8a441c8830dd5 0x2246377888f8de2 0x22562e988938962 0x173a44bc20d0acd) (w 0x1c2c375489989fa 0x227644086ea9137 0x1ce235ac60b0d69 0xd8c233489f887a))) (q (q (w 0x228e1be887c9143 0x18ba452c70b0d99 0x1aa430b462f8c1a 0x229e0e782028c2f) (w 0xa9a39ec4350e79 0xc3c1d248a9847a 0x22b60e787709157 0x22be1dd81590961)) (q (w 0x1f4e3e982dd0ee9 0x52e0a6814b0e35 0x1c6e0ba823f0021 0x1472328c6f90ca1) (w 0x1aba279c33f09e6 0x22342b146af914a 0x14ec27e88b18baa 0x7fc02685349167)))) (q (q (q (w 0x1fdc2448806916b 0x151c2b848b78fea 0x130420288a29173 0x228e2358469097e) (w 0x22ee16382bb100d 0x22f637f87010d41 0x1a9a45fc60f0df9 0x1b5433e48c18d52)) (q (w 0x230e11382f68cfb 0x19fa462c3cd0985 0x22fc314467f8d52 0x1a463858690917f) (w 0x22fc09f48c78d3e 0x232634886fc917f 0x42465c7b30021 0x1e8c008479b8f36))) (q (q (w 0xc04303866a8f47 0xf0418648cd8c76 0x125c18648cf890e 0x7a417a48d18936) (w 0x7f2469c2cf0bf2 0xef418648d5833e 0x23663fd87f111af 0x18ac46dc6f10d11)) (q (w 0x1a1246fc41f11bb 0x238e37588e18e16 0x18a2472c5d3083e 0x1e5c0084629914a) (w 0x1836306864c91cf 0x107c326c8db0cf5 0x124418648e98732 0x1f6421887ea91d7))))) (q (q (q (q (w 0x238434f48ed8fba 0x1bfe38086fe91df 0x1ed415b82150315 0x1e5e0f387e10f2e) (w 0x1ecc3e882110315 0x237c09f48f190ba 0x23c410a87d091bf 0x20943cf818a91e3)) (q (w 0x209633183008f3f 0x23ce26f84e10be9 0x1ece42e87b30315 0x1ed447ac2dd0ee1) (w 0xb7c16d877291ef 0x18ea47dc8f711f3 0x107a303c1790c0e 0xb543b9463b8d0a))) (q (q (w 0xbc40f082a68d0b 0xaf415448fd8572 0x24060e781fc91ff 0x107a481c1cf0a69) (w 0x874178490591b6 0x242645e84b2920f 0x19da265c4cb0a65 0x243634f890b8e16)) (q (w 0xf34468490f8732 0x1a4e38086929223 0x245622d89138d0e 0x1e0c3c789110f11) (w 0x18b633e862c9223 0x1de248bc6f10cf5 0x80a48cc77b11d2 0xf7c41c491b833e)))) (q (q (q (w 0xb5c3b8491d90c6 0xb7c3db491f8eea 0x13aa48fc91f05b2 0x1e143c484eb89fa) (w 0x248435785669243 0x24863c2878909fa 0x1fc23c9c7930021 0x1e1a491c7f311d2)) (q (w 0x1e32492c78b098e 0x7340ff49219242 0x5c40d149278106 0x24a60da85768347) (w 0x15d42b983450a39 0x24b610a82009257 0x8d4153492f8326 0x15da499c2b71263))) (q (q (w 0xf5249ac343068e 0x182c36943d586fa 0x1342369c5670c17 0x1f3a49bc0510a6a) (w 0x20ca49cc7bd0862 0x1d763ae885108f6 0x24ee26f83870ab9 0x1bac49ec70b0d7d)) (q (w 0x250619283a4927f 0x250e0bf81850531 0x25161a683d708dd 0xdb24a3c6f10dbd) (w 0x229435f494986fa 0x15cc1c2855a9297 0x1c2c36d494d8aee 0x253e4a585268db7)))))) (q (q (q (q (q (w 0x11a4237837f06d5 0x254e49e86fc92a3 0x17524aac6db0d99 0x252c29449578dd6) (w 0x1c0a4adc56512b3 0x182637785e90c12 0x156a377c4df0ab5 0x257628e892b0606)) (q (w 0x257e12682550551 0x17ea4b0c6ff0dd9 0xc31889638df2 0x16542e9496582f2) (w 0x259e21e85d28b2b 0x1b724b4c5930f19 0x1b6c375496b8e02 0x1ac24b7c57f12db))) (q (q (w 0x20ba36ec6dd0e02 0x209a4b8c8650b82 0x25c64b885b50b6e 0x20b24b4c9690f1d) (w 0x20ba4b9c5b30b6e 0x25ce4b988770b7a 0x25d63ec85bf1059 0x25d42e285bd0fd1)) (q (w 0x17f42fd800292eb 0x17f619d83268bf7 0x75415c81e105e1 0x183c35f852692ef) (w 0x1afe37f86ce8c1f 0xe924bcc21d0aed 0x17f41d1497b8052 0x254c29545fd874e)))) (q (q (q (w 0x25fe1e1830c92fb 0x14c24c0c5930bd1 0xa044b3498386c6 0x5dc26d84ce92cf) (w 0x261e1b183a6930b 0x2626025804d0a6d 0x12ce25988910ba9 0x802452c8a50ced)) (q (w 0x6e401c498b8056 0x2636212802d0692 0x1f624c7c5470be5 0x133a4c8c5b90b6e) (w 0x133a4c9c5b50b66 0x23aa4cac5bf0b86 0x10f439648eb891a 0x266620785ae932f))) (q (q (w 0x1b124cdc11708d1 0x79c0ff46c58daa 0x6c40ff499d83c6 0x1b0638086c0933f) (w 0xbc24d0c40907e9 0xf0c1d249a38522 0x269e2b68558934b 0x25c64b884c712e5)) (q (w 0x1b7e36f86f10d85 0x12ca4b9c4130bf1 0x139a259c3bb09fa 0x1be433849a989f6) (w 0x26ae2c988208ce3 0x12f2467c485119d 0xaf42fb49ad878a 0x26c61028564935f))))) (q (q (q (q (w 0xd061a0833f0381 0x11ba4d9c53b0bd5 0x14ec2b249b587da 0x26e637886b2936f) (w 0x2362190c321074d 0x119a46cc7f10782 0x226c33b49bb890e 0x226e1bf84688cef)) (q (w 0x15c42ba81bb0a39 0x1104222830c937b 0x26fe226830c888b 0xa6a4e0c4450855) (w 0x10d42e949c382fe 0x271e27d81c0938b 0x14a24e4c1d10405 0x235a4e5c7050d8a))) (q (q (w 0xf141cf48d78782 0x1cbe3978010939b 0x273e17b825505e9 0xc0400189630cc5) (w 0x31c01a80310cc7 0x53c07e80ff0196 0x17bc12d85b092c7 0x5ee0bd80108bdf)) (q (w 0x12fa4e8c3cd0619 0x113c4e9c4c3070a 0xaaa4eac303060e 0x23340bc49d78572) (w 0x13041a184be919b 0x276e20785f293b3 0x13321a0c341064d 0xeec25844cd89b6)))) (q (q (q (w 0x277e35486d693bb 0x17da4f0c363073d 0x17dc3e849e38912 0x226e44d846e93cb) (w 0x279e019828b01fd 0x133e2de85c1099d 0x11a4233805106d5 0x156e1c4855a93d3)) (q (w 0x15ca4f5c3df0fb1 0x14ec29249ed844e 0x107c47784b093df 0xf841ec866291df) (w 0xf8622589be87b3 0x11724dfc3c913a1 0xa9a4e8c353020e 0x17524f8c25304b6))) (q (q (w 0x13f4449c43d1126 0x27d623b845c93e7 0xe8a4cfc99f0405 0x12b24fbc0510092) (w 0x1a9a4fcc45b118e 0x52439849df93be 0x1a2444784ac93f7 0x223e1d685608d13)) (q (w 0x1d424fec43d0959 0x11dc23c87d1058e 0x18ee385863a93ff 0x1c2e23b89ff13c9) (w 0x1dc411e82dd0f69 0x1c2e238870a93cb 0xc024ffc43d0e61 0xaec3a8466b8cd6))))))) (q (q (q (q (q (q (w 0xea425e4a0188fe 0x139c44e85d49407 0x16fc47b489d89fa 0x1a36354868c940b) (w 0x13f444c888d0ac1 0x1dc2503c7c70f96 0x28263a88145828a 0x282e1d18025073d)) (q (w 0x17aa506c9df0955 0x1a9e35386a90e0e 0x283e1cf8a0b064d 0x1dc2508c4470979) (w 0x231c2574a1381b6 0xe241c384bc918f 0x285e0b1891e942b 0x17dc50cc2bd123d))) (q (q (w 0x13f42734a1b8fa2 0x1a8c46d841c943b 0x28862b682f6943f 0x288e2b086bf0bc9) (w 0xc024ddc3611375 0x22442e746698cd2 0xe5c48684ae944b 0x243e48784b0921b)) (q (w 0x11ba34cc6a90d31 0x14c1b44a278232 0x1aca514c5330a62 0x103426146b3922e) (w 0x121445049178982 0x28b615d82a89457 0x247a517c3170729 0x28c647a87b50526)))) (q (q (q (w 0x28ce2ea88e30835 0xf441cc806f0e1d 0x5dc2664a358752 0x16ae27085aa899b) (w 0x13422d7c4e10b5d 0x5d412044d182ee 0x7560b981d48483 0x13ca0d2c1710349)) (q (w 0x13842d644f389ba 0x16c627085b08b5b 0x14622acc4df0ab1 0x137428d451989ba) (w 0x147e26e851e8a37 0x15522aec4df0ab9 0x137c2ab455589be 0x147626e851c8aaf))) (q (q (w 0x264a4ccc4e11331 0x5dc4ca499382ee 0x17be20985ee932b 0x247a267c177099d) (w 0xb6c47a4a3785c2 0xd7617d835c85b7 0xd621adc2fb06b5 0x1354286435985f6)) (q (w 0x167e26c859e8a1b 0x6420b6c16d0465 0xbf41f2416982d2 0x7160b581c48323) (w 0x1322119c2f90639 0x137c4d3431d82de 0x13260b9897687cb 0x263247ac177126d))))) (q (q (q (q (w 0xbf41ec4937884e 0x180e301800287b3 0xa302c6050005 0x180400145ff8bfe) (w 0x1806309801a8007 0x5e200dc6110035 0x18cc0bc46118c62 0x18c631a81788c27)) (q (w 0x5e2319c63702f1 0x19240ef41798c72 0x77e32581de8c6b 0xc0231bc6650601) (w 0x19bc19c43018cce 0xdee33a837a8673 0x180231ac7010c69 0x1b541bd46018de2))) (q (q (w 0x1876354861c86f7 0x1862312c6a90c49 0x198430f46198cc2 0x189e33086268c3f) (w 0x18f20efc66103bd 0x1be432146398df2 0x17fe37d85fe8c7b 0x18da309c6fb0c25)) (q (w 0x1ba431846378df6 0xe36580028c63 0xc02319c6cb0c65 0x1a7430143018d96) (w 0x190e34e86688c07 0x1812323c65d0c8d 0x5c400846058cba 0x5de0bb801082e3)))) (q (q (q (w 0x420b9c1730021 0x5f4008417582ea 0x19263b7801082fb 0x42325c7a50021) (w 0x1eac008465d8f5a 0x19963a780108cc3 0x42333c7af0021 0x240c540118f4e)) (q (w 0x36006818a8013 0xc72007c00f0315 0x13420c5c4d305fe 0x6d4279431d89b6) (w 0x13ce27085ee89a3 0x23d21f2c38707c9 0xc3c1cf45ef809e 0x19be1a98a2e8cd3))) (q (q (w 0x1a4c33c46758f76 0xea41e286748d3b 0x5fc28e85768ceb 0x26f4354c6ef03d2) (w 0x1b5614987b48d97 0x1ba6006800902e9 0x2332198c3311199 0x752282c5030a0a)) (q (w 0x180c32a46f1809e 0x1be6471841c8cab 0xaf44f146fb8ba6 0x1d3e509841c8e03) (w 0xe6a3b7c9af0fa1 0x1341b6464d8c9a 0x1bba3d2c3a5073e 0x1e9e2b8857703d2)))))) (q (q (q (q (q (w 0x23323d5c8c908b9 0x27423d6c5090a0e 0x1bc1cb47af88f6 0x25de15d82a691eb) (w 0x26362b286bf0bcd 0x3400780090f25 0x284e15e85f8934f 0x11a2517c3d70839)) (q (w 0x158251cc10307ae 0x1bfc2f446bf8d7e 0x28f64a3867a9477 0x1ae03583190731) (w 0xe5a18cc5c511ed 0x1ef251ec57f147a 0x1bfc35843198632 0x290629c85e4947f))) (q (q (w 0x1072464c8c908b5 0x36c489c45b1226 0xc64521c3df086a 0x11c43b88731020e) (w 0x12143df84990ea2 0x1f141868a050f9a 0x37c37d44998f9e 0x29162dc88f68df7)) (q (w 0x1b52523c29311ed 0xa5c4d346d585ba 0x1262524c7c5052a 0x148c2f24499948a) (w 0x148e37f84590afa 0xe92525c67d0735 0xdb40268005064e 0x293e0b0891e949b)))) (q (q (q (w 0x269a528c1071485 0xbd42fb8259036e 0x247c50c88d305e6 0x237409f48d38f8a) (w 0x17da529c41d11bb 0x14244664a558812 0x29660f2855c94af 0xbc252dc5310a6e)) (q (w 0x175450c820504f6 0x182c37587d10ace 0x290c34588e108f6 0x1dc406d8107083a) (w 0x293c3a88731086a 0x1ef427e891f07be 0x23dc2e185c50f8e 0x126425e84bf0752))) (q (q (w 0x1f2c50287cd0f9e 0x164c29d8a0694bb 0x2986011817094bf 0x1d3a37dc2810df5) (w 0x1f1c44c86eb11c2 0x164c37d87b50b86 0x234c3e8474f8f96 0x12641ef874f11a7)) (q (w 0x1ef4398842d0f9e 0x1f141868a5d0882 0x1dba3a7ca050f9a 0x1dc40838a4308f6) (w 0x182630485d28edf 0x293c3a8876f123d 0x103c3de87310e9e 0x1f141868a5d0882))))) (q (q (q (q (w 0x28143e687cf0932 0x1aee32186ba8e9f 0x28a23b7c499097d 0x174c3e4827b1442) (w 0x238433e86eb0cea 0x1f1c18b841b0d16 0x1bec3da85c3132a 0xf143dd84530f8a)) (q (w 0x19d42c988d28ceb 0x1cc42168499122e 0xc3422087bd07be 0x247c50287cd0f8a) (w 0x245e2e187c68ceb 0x19d43b74a218f6a 0x294233ac74f0f9e 0x1d443b8876f88f6))) (q (q (w 0x2946398891f02c2 0x36c037810714a5 0x58c3a887710e1e 0x10d448f814102c2) (w 0xf7c4d687bb0e62 0x297606d841c94a7 0xc6251aca350ee1 0x28143e6849914a6)) (q (w 0x1494362868a8633 0xd4c18b84c70836 0x294450d4a5387be 0x103c50287cd0932) (w 0xc3418c84410f7a 0x1f3c3a786750f8a 0x19d652f87ca8633 0x17e42c88539140d)))) (q (q (q (w 0x19d43e88a1913c6 0xea445087c90b86 0x1f2429c89828e9f 0x170c4ca8675140e) (w 0xea447b87c50b26 0x278a4c1c731086a 0x10244c187d11432 0x17143de84350e9e)) (q (w 0x1cc450b84bd07a6 0x28143e684bf11ee 0x1d3e24c87c5061a 0xc5c44c86770729) (w 0x119c1a687bb122e 0x19d233bc2db0f6a 0x19dc45087c90b86 0xb6c3da87cb0b26))) (q (q (w 0x1f3426088d30752 0x11043de842d140a 0x1f14186874f080a 0xec433b46758932) (w 0x24fc4f746778f76 0x234e2c984c71132 0x19dc45087c9122e 0x1f2c3e787cd0b26)) (q (w 0xb6c3da8467069a 0xb6c38087d085b7 0x1edc33a8a170e1e 0x101420787bd146e) (w 0x28143a7842d0882 0x1f3c24c87c5061a 0x241216dc3190f7e 0xe543b8867b01b6)))))))) (q (q (q (q (q (q (q (w 0x28d233ac467069a 0xf5c20d868b0cfa 0x1ef421a83170cea 0x1eec1d487310b8a) (w 0x170c3e389ad097a 0xc5c33a467791ee 0x13041d483c50f76 0x19d647b85c30f8e)) (q (w 0x1c0618b806f11bd 0x4fc20f80631155 0x1b24361862f11b6 0x1f2429c84c70a4a) (w 0x1c043dd88a1137a 0x12ec387877101b6 0x40c33a8141142e 0x119c2348731069a))) (q (q (w 0x10b422084050f7a 0x23dc2e187c70cee 0x12643e2830d05b6 0x1efc50287cd0f9e) (w 0xea426042db8632 0x15142a188cc8633 0xbcc0f3822a880b 0x1504466449985ee)) (q (w 0x88c15c82f48ceb 0xb6e52282da8cef 0x139a3a7c36314b5 0x11ec22d47b7862e) (w 0x96c2fc48df820e 0x241612d85ae91ef 0x17e234ac9470d29 0x269a2f9c5f3120a)))) (q (q (q (w 0x128418649058f8a 0xc1c2284917893e 0x260e20689da927f 0x14ec2f249a78be6) (w 0x27fe4ff87ce93b7 0x281e2ba83450ae5 0xe5250dc2290aed 0x181251ac37906e6)) (q (w 0xe641ca8041002a 0x107c05781910d06 0x57c17a40158836 0x98c2e187b4815f) (w 0x1041ae41918b02 0x1142131c399072a 0x64420e435d8606 0x114630386bc8323))) (q (q (w 0x1a0e2f488bd0959 0xaaa35ec59313b5 0x287c25649db857a 0x28de08a82a8943f) (w 0xab4155824f0481 0x24fe181893e94a3 0xd0e1a183471171 0x74c45cc1130555)) (q (w 0x11ac05f83f494bf 0x121c1b089bb14c7 0x26fc26049bb860e 0x299e18b841a94cb) (w 0x29a615c81cb0555 0x11065328441097d 0x17ca532c3cd0979 0xdac23545f38a9e))))) (q (q (q (q (w 0xfd400580bf14d7 0x18b41cb4a6d93d2 0x124c247830c8c5b 0x14dc1c48a58891f) (w 0x19c441244938a62 0x1aee35d850c8ce3 0x20961cb88a50ac9 0x119a52cc6a7095d)) (q (w 0x3842104a6f87ae 0x110c1864a7187c6 0xe1443e44438892 0x298c2334449881a) (w 0x296623f8a5890fb 0x19060b486030c81 0x298e2a682c50bf1 0x29ce2d282c10bed))) (q (q (w 0x90253ac061014d 0x29de15382ab017a 0x1cc03a86050ce5 0xc5c538839904c6) (w 0x184431e81c480e7 0xc1418382da80eb 0xdf41bf8a1084c7 0x299e1ef8a668c7b)) (q (w 0x119a538c9df095d 0x1b1a53cc3890702 0xe141864a7b9182 0x29fe2a885f494fb) (w 0x19a2540c2b905e1 0x1a4420d8459069a 0xc1c43e4a8391c2 0x283a249c74f0926)))) (q (q (q (w 0x21f23a7c39f067a 0x184c3274a8586be 0x2a1e2a685f48c9f 0x2a2620984091141) (w 0x1592249c3630925 0x2a362578a8b93be 0x19b2547c8910959 0x25842e746378c6e)) (q (w 0x2a0e1ef8a828cdb 0x2a464b388991441 0x167a549c15f05e5 0xe7a2cfc6430dce) (w 0x45c23746e7867e 0x172c2b04a9587e2 0xefe1df897e952f 0xc324bfc2271209))) (q (q (w 0xd0e2a383431306 0x1aa64de83810d51 0xab24c1c51313d9 0x127c2fb4a99847e) (w 0x2a6e329816c893f 0xd7c27384fb0f4d 0x1e9e1d283a3061e 0x12c254ec325074d)) (q (w 0xedc2838a25944a 0x2a8634686e2953f 0x15622f9c3070be5 0x277c2b34aa3860e) (w 0x10724efc3bb13ba 0xf7c20d4aa587be 0x2aa627e8566954f 0x2aae2c983df0df5)))))) (q (q (q (q (q (w 0x21f2542c4871509 0x2ab61f08447090e 0xc0c1a1833d0f49 0xd0e33f86c6867b) (w 0x29724bfc22312fd 0x3041fa4a5d91b6 0x2ac60f485f4955f 0x12b2559c2b71209)) (q (w 0x159a353c47f0d4e 0x27943e64a0d941a 0x281650287cc956b 0x1a8437f85e90b26) (w 0xaec3a8847f095a 0x277255bc141055e 0x1d42545c3bb1516 0x11fc3414ab982aa))) (q (q (w 0x11fc0aa86829577 0x2af615988cc82ab 0xecc1db85090b36 0x15942b185e50bd6) (w 0x1a94350860b0dfe 0x241423f8243095a 0x8940af82210ea2 0x1ee43e18a8b0e1e)) (q (w 0xece0a082050f22 0x1cc44ee88911521 0x2a460a0815f0e1e 0x17043de83db0321) (w 0xac428487c7080a 0x17a42e788990ba6 0x238436d86ff1116 0x12b434f86a10d46)))) (q (q (q (w 0x2a7c548875108fe 0x1e443dc87c30b26 0xecc50281918282 0x10b43e082f105e6) (w 0x5142564a058f9e 0x2aca548c8c1028b 0x1d440aa870f044a 0x79c15785930576)) (q (w 0x1c3c1dd8a0c82ab 0x24143a8822508fe 0x1f1c27e82b70576 0x8140aa87cd0b76) (w 0x2adc21682f703ce 0x1f3c21687c1140a 0xf74130816c82ab 0x19440c5857d0afe))) (q (q (w 0x101430386110d5a 0x101414587308317 0x5543e54261876e 0x2414110870e82ab) (w 0x1ed4398828d115e 0xf763b881b705ba 0x2304328c2f5085a 0x10b42c985d30dea)) (q (w 0x16ec3e346ad84f6 0x222c2ea8a0589fa 0x9ec21686510d46 0x1bd2328c6ad0f9a) (w 0x9ec21685d51522 0x28362c986088d5b 0x1f34502847f0d59 0xaec3a8847f141a))))) (q (q (q (q (w 0x9ec2168651055e 0xb744f98a208ca3 0x57c38787710776 0x1944398814104f6) (w 0x1f1c2dd87cc8d5b 0x17542e984fd0b26 0x12b4502c6a31116 0x1ab43a8847f1443)) (q (w 0x9ec21686510282 0xad423e85ea8ca3 0x181c20286590cd6 0x16742cd81d70c66) (w 0x174c48285090a0e 0x222c14682910baa 0x1a8435187b50dfe 0x1c3c3b889dd05ba))) (q (q (w 0x1ee43e1811d02be 0x50413d82e10f22 0x196604481668c67 0x29143e7865102a9) (w 0x5563e087d10f96 0xd1e1a381bb0a3d 0x19462ce859b0809 0x62a1c1c38300bd)) (q (w 0xacc15885090a0e 0x17942e985cf1132 0x1b6c2c985e90d7a 0x222c35086ff0d3e) (w 0x9842ea418b8d46 0x1ee43e185670ac6 0x14242ea81ab0f22 0x164c0c885e484c3)))) (q (q (q (w 0x142414585d48d5b 0x176c0dd8ab29523 0x2a7e17982f703ce 0xede1db85070acd) (w 0x166c1db82610ca1 0x164454f87cf0b3a 0x1bfc44585e90bd6 0x1a9435086a30c16)) (q (w 0x8143c887b90f86 0x98617982af05ee 0x89448282c91411 0x12b425583bb0e1e) (w 0xbcc17b81e704c2 0x164454f89fe84c3 0xabc35086ff0bd2 0x2ae2504c2f31402))) (q (q (w 0x1c3c1dd84af0576 0x2a7c12d8905044a 0x27fc17982f703ce 0xbcc50082611412) (w 0x16fc3e6425b8f96 0x16e43e786ad04c3 0x1bfc3b882dd0f6a 0x1f2c0a084ad0d42)) (q (w 0x1f443e0815504b6 0x1ab452289fe8d5b 0x6441d946ad8f82 0x1f342dc87cf087a) (w 0x4543da82a913ca 0x1cc43b882f105ba 0x11fc3df87510576 0x1f2c12d86ad08ee))))))) (q (q (q (q (q (q (w 0x5560aa87c10fa2 0x174c38786511515 0x222c1108a91076e 0x1a8c48287310c16) (w 0x1ed4256828d0d4a 0x1ee43e182dd13f6 0x6dc102827b0f22 0xbd452387cf0ee2)) (q (w 0x96e15c8a488323 0x96c3e78a050289 0x9ec0c882bb0ea2 0x1f3c50283dc828b) (w 0x51450082f51462 0x27fa0a2c27b0f96 0x1f2a0a2c145148e 0x50413d87d11442))) (q (q (w 0x5540a28a470f9e 0x1f3a0c8c7d10f82 0x18cc12dc7710daa 0x1f2c0c8847f0ea2) (w 0x1f443e08155028a 0x51421e825a828b 0x5163e081550e62 0x73c10081a10999)) (q (w 0x6460e682aa82ab 0x96e3f584350e65 0xe620f9c18d03e5 0x10f43f543b39216) (w 0x141c2848404876f 0x18ce1a987da87bb 0x239a356c08103fd 0x1b563f0800f001a)))) (q (q (q (w 0xaaa4f2c5930af9 0x11e44fc49fb822a 0x1b5600486d493ff 0x802500c4f103f9) (w 0x36c3994a0580fa 0x28860e782aa9413 0x802518c9850a6d 0x84c0ff4a458ade)) (q (w 0x29162788a44948f 0x2452524c24f0bed 0x119a48acaa707be 0x171a54fc46b017e) (w 0x175255bc4cd0b1e 0x23844ab46f98df2 0x2ae62fb87ec92af 0x193618b864d14cd))) (q (q (w 0x2ae255fc239054d 0xda255cc47108f6 0xda629b85330702 0x2384485866f0029) (w 0x19be3f086d4802b 0x1faa36ac23f0551 0x10f42198ac19322 0x2b1604082009587)) (q (w 0xcfc50785b70a39 0x6d40d244ef89de 0x15842e585e4958f 0x7f2564c6cd0dfa) (w 0xadc3374acb832e 0x2f41534acd8572 0x23d43b94acf8556 0x27d43ed83630fae))))) (q (q (q (q (w 0x1a44485834d0206 0x1f6c08a875291eb 0x1a7c257847708fe 0x8c0fe48f591ea) (w 0x81410387b503fe 0x2141cb87d695a3 0xec43884ad380c6 0x10242d74ad58fce)) (q (w 0x6f401c4ad78b0e 0xc8c03f83a4837b 0xc8e475846880ff 0x24261dd89091365) (w 0x15f256cc5390a4d 0x159256dc4ed0dba 0x252c2b34add8a72 0x11a256fc4fd0a56))) (q (q (w 0x84c4954ae1881a 0x25b42be4ae382fe 0x2b84186496d9132 0x93c169489b9136) (w 0x2e40ba4ae183ce 0x11ac2038a7c95cb 0xcee19d8a7d88de 0x5e24a4c9490749)) (q (w 0x5c41014ae78412 0xadc1204ae982e6 0xe8a575c2ab055a 0x14aa19dc3a70676) (w 0x18dc1194aed8d8a 0x134c4b2423385f2 0x88c54042ff85fe 0x18de36086b089a7)))) (q (q (q (w 0x160a577c4ed0a56 0x15724a2c52b128a 0x13ec2b14af183d6 0x2bd61d4856495e7) (w 0x289c1fa840708d5 0x48609089b2944f 0x179a57bc1e90ab1 0xc7c4d2496192c2)) (q (w 0x123452a8322934b 0x131c2934323860a 0x295629d85e6891b 0x259602a805712c9) (w 0x2be608480c70255 0x14da57dc4c70afd 0x1c3257ec5330702 0x1c5203bc07100ee))) (q (q (w 0x1b603b877900da 0x159a03bc3170731 0x152c2994aff8762 0x2c0e1d683969603) (w 0x2bf42998af10555 0x11e4463845c95e3 0x2ad616f8ab4918f 0x180e0e286030c89)) (q (w 0x19163f685bf10f1 0x216400680090cb9 0x85410880088cbb 0x85410886e8960b) (w 0xec42ba87e6960f 0x1a741cb4b098752 0x5c40fe469d88ba 0x2c2e006800902e6)))))) (q (q (q (q (q (w 0x29824fcc43113f1 0x29860ff81fd0092 0x231a34ec3530d39 0x17e43f64b0d86a6) (w 0x2982587c47108f6 0x3c5854b11959e 0x2c4658882aa9617 0x1e0c5858b13838e)) (q (w 0x1f4c16c8684962b 0x118420383f68d0b 0x24006864887ef 0x1f4e3c1800f0f06) (w 0x2c5e2fa84130b5d 0x1eac4d94b198bf2 0x25bc2e847ab86a6 0x1e2c492896912df))) (q (q (w 0x2c6e3c6822f047a 0x1e6a58ec9610ba1 0x7340048b1f801e 0x2c7a590c7fb038e) (w 0x2c7e3fd8009001a 0xa92591c21314c1 0x2c72592c1fd04d2 0x1bba593c53b09fa)) (q (w 0x2ca62b98577070e 0x2b6a595c4770f55 0x174a56dc31707be 0x3042374b2d951e) (w 0xebc1a9890c965f 0x14cc0f582a6921b 0x2cc60e5899504d6 0x14d4262834d1479)))) (q (q (q (w 0xc5c3f94a3d8a66 0x9541534b338ffa 0x6dc0d981fc966b 0x153458b8a62966f) (w 0x22042744a63858a 0x27e61ef89f8962f 0xfca59cc2c514ed 0x25cc2d743f3880e)) (q (w 0x2cee2a88ae292e7 0x2cf60e3899d0555 0x7ea59ac24d1669 0x16b259fc1b70366) (w 0xeec40d497392e6 0x11e43b54b41875e 0x29c42b34b4388ee 0x61c2a5892a94e3))) (q (q (w 0x2d1e4df8576968b 0x27ca487c3af121d 0x2d2e0ac8b498776 0x2b9a5a6c60f0d3d) (w 0x141c4db8ae78c86 0x253422045079522 0xd4c1cb4441843a 0x231e1d688c6929b)) (q (w 0x251253dca7b0a55 0x160a4a2c93d0db6 0xd341eb852b0dbe 0x12bc238846b08d2) (w 0x1b7e26389450d3e 0x2b621a1c343072d 0x292c34b4945927a 0xa5414b80089497))))) (q (q (q (q (w 0x6f61a481bc9523 0xd264af82410551 0x2d0c3ad847f1085 0x26ae4d5881c95b3) (w 0x2d0e39485930e49 0x274e25f89d30949 0x23a2555c4351555 0x1c618b83b100e2)) (q (w 0x1f8a344c6891549 0x242c19c48e9898e 0xeac01a85030732 0xeae15b82f28673) (w 0x73c281c3890ab1 0x2cd45a7c5f70bea 0xbda5a9c25916a3 0x1cb23cbc2f30f2e))) (q (q (w 0xab25aac73305ba 0xb743244b5782ea 0xb743374b5991ce 0xe2c02f4b5b8fa6) (w 0xda2099c133026a 0x73c29b4135839e 0xd4c1d8895a86d3 0xc7427c85c68717)) (q (w 0xc0c18284a492b7 0x2d7e29c890296bb 0x1f723aecad90eb9 0x1e2256cc77f05ba) (w 0x2cb25b0c7e705ba 0x1e2c21e815312d2 0x1a125b1c78d0e9a 0x237c3ed4b6585ea)))) (q (q (q (w 0xfc616e83d707e2 0xbdc26681cf166d 0x1c6c1f8858f0b76 0x26042f487e90b22) (w 0x1a7c35086910dfe 0x1c47d843d095a 0xadc5ad82af0016 0x11fc5aa81430572)) (q (w 0xb743a982bd0fda 0xfc63428b650576 0x16c25b3c29705ed 0x3bc55b80c3082a) (w 0x105600385bd0b76 0x1f8c2208b2716c1 0x1fac3f68685156e 0x10d447244418fca))) (q (q (w 0x13e43ec830f01b6 0x1fa42c984410b82 0x60c20a85ad063a 0xb743f587ed16b6) (w 0x108c1f389d2863b 0x48407e43e787de 0x18bc30f86ff027e 0x15cc347868716c2)) (q (w 0x36c21a86ef083a 0xf5c1f387d913aa 0xa8414e8063063a 0x240459b82010fca) (w 0xaf43f682af11f6 0x2d5415d87530286 0xbdc0df81b304f6 0x2d9c3f583f10fba))))))))) (q (q (q (q (q (q (q (q (w 0xae415b8b5b05ba 0x1dea090c68516ca 0x222c2e085d3086a 0x2c9c2f387850e06) (w 0x1e1c5948b610a76 0x1e2c4b48b37039e 0x1dcc3c682810f1e 0x16ec3c2431d837e)) (q (w 0x10d437c43e7964e 0x16f41eb877b01be 0x13343c2858f09fa 0x2d841f385910b76) (w 0x2cdc0e787871652 0x1dcc3c682810f1e 0x48418e871b037e 0xaf415b8b5b16ce))) (q (q (w 0x2d9415786850572 0x2c00388fb16aa 0x1332090c68505ee 0x163c0e783ef8b76) (w 0xfc636a80bf159e 0x4ce00581110265 0xd3420acb5f0f0d 0x11ec22e86bd0bca)) (q (w 0x1a4408181170efa 0x257c37686ff0dd6 0x1dec2e087848883 0x174c2e8843509fa) (w 0x25a4099874d0882 0x95c3c683f10f16 0x86c13d829504b2 0x1e3c11b82b70422)))) (q (q (q (w 0x8745b08b5505e6 0x84410a8b5b056e 0x110647d86850242 0x13e62fa85030bed) (w 0xbcc0e7850384b2 0x1f8a37cc2b7159e 0x1bf42e0893d091a 0x2c3c52185e50fb2)) (q (w 0x1f942ab87db0a76 0x70c0e78103022e 0x1fb42c98acf0552 0x4cc3f4875305ba) (w 0x96412b87eb07e2 0xadc5b08b55052a 0x1be422082dd046e 0x84410e821516b6))) (q (q (w 0x23ec34281210436 0x1be422082dd0f2e 0x84410e821516b6 0x1a1447d81ef0242) (w 0x23ec0f787968243 0x2a2a099c2dd0d0a 0x25043eb4441887a 0x1fa2246c3a90762)) (q (w 0x222c2e985930b76 0x1f8c24685650da2 0x288a246c53b1166 0x11c43f1859309fa) (w 0x12fc2e089750752 0x10b421a87d90986 0x14ec22087dd091a 0x7340fb81730fca))))) (q (q (q (q (w 0x4845aa8b35039e 0x81414a87eb04f6 0x8745b0821b0e22 0x1fb2220c8fb0d0a) (w 0x1c440a3844116a2 0x2d5447d821b043a 0x4cc12c818505ba 0xadc17a8685056e)) (q (w 0x15cc3f341338d0a 0x17ac2ea853907ba 0x1a8435186ff1116 0x2cb4256859b0b3a) (w 0x1e543ea843d08fe 0x73c59443dd8fbe 0xd3c283444183fa 0x222c569848d8ac2))) (q (q (w 0x1c14381890b0c16 0x1f7c3ca87d50dfa 0x2143eb83b10a76 0x16742cd807d0e22) (w 0x11ec45187da8df3 0x1822472c7e108e2 0x1f8a37cc9b30df2 0x158427289d38b82)) (q (w 0x182c3ec83990a4e 0x1c1421a890b127a 0x23944d986f91592 0x1f5c388853b0762) (w 0x18c042807d0fca 0x73c0e682a102e6 0x2d5459b82010386 0x1d4c157827b0242)))) (q (q (q (w 0x2d845b387eb0576 0x2b340d981bf0882 0x177434282f50572 0x1fac1ee87dd11f6) (w 0x1d4c5b381bf0286 0xbd415782bb159a 0xb743428b5504f6 0x1a1447d81ef0f2e)) (q (w 0xaf417a43dd85ba 0xb7434283dd0fda 0x84410a8b5a87bb 0x1a1447d813307ba) (w 0xadc5a982f28267 0xec4505877887bb 0x15941a686f98752 0x1c1449e860b0a52))) (q (q (w 0x11841f947978dfa 0xfbc1f9c58f0b7a 0x1e1c23886bd0f16 0x10f40ac8a8a88c3) (w 0xb419283d291cb 0x22cc07689d50f0a 0x276421681bd126e 0x257c23084bf0982)) (q (w 0x1dfc12c824d04f6 0x2d5414a878d11ca 0x5cc3cb81f503ee 0x14ec0e181cd0242) (w 0xbcc3c383dd0f1e 0x84410a8b5b056e 0x86c386821d16c2 0x4cc10288fb0d0a)))))) (q (q (q (q (q (w 0xadc179824d054e 0x23ec108821516b6 0x22b415341bd8d0a 0x7bc179824d037a) (w 0x8545ad82b70266 0x6f634288fb0422 0x5cc3e981951409 0x5c2192c1c7039a)) (q (w 0x7fc0fe807d00f6 0x22b45654325864a 0x2d2448487850f0e 0x53c0f7843d08fe) (w 0x222c2468396829f 0x1c14381890b0c16 0x7be1d8853b0dfa 0x11c423d88a30ef9))) (q (q (w 0x2a5c0f744618f06 0x166c2ce87790762 0x8041f38063010a 0x14ec3c087770eda) (w 0x11844d987050c16 0x7340b982a10f0e 0x1e3c13d82af039e 0x53c3bf81fd0f1a)) (q (w 0x6cc3c7827b055e 0xc94386414f8f1a 0xc742208b61029e 0x1d345b381b3037e) (w 0xaec15e82b70fa6 0xbd417b82af0572 0x1a140908133037a 0x7ea090c8fb16aa)))) (q (q (q (w 0x53e10b819500fa 0x6f64db84150ac9 0x9e01080270401 0xc7610c82130fa5) (w 0xe1446888eb0945 0x2c521f3c413122e 0x7a4209c17f030a 0x1e0c4ca441583d6)) (q (w 0x91c1bc833088c3 0x17942b081dd0356 0x10120d5c5630bce 0x91e1458285087e) (w 0x158a198c3ad095d 0xb1c4fd448d89fa 0x228e15e82f08f2f 0x22b62a388f7131d))) (q (q (w 0x17e21c2c3850945 0x1dea1f3c5f507ce 0x88c48f44a387be 0x23de2a88a070426) (w 0x1e0c47b82c507cd 0xb042fa48f78aa2 0xbc434249098b4a 0xb042bb85b90bb2)) (q (w 0x24de14a86848bb3 0x15a422485db0b72 0x294c3bc44498f06 0x12543be833d131f) (w 0x1dd41798a1b02ce 0x10b4206830d05aa 0x1e2c3c289370bb6 0x16cc2da87730ef6))))) (q (q (q (q (w 0x16943c185b90b6e 0x87c0ea433d8952 0x231459a8165009e 0x12742ed829512be) (w 0xcf43bf88d1089a 0x1e1c22485d90ad6 0x24241c485390a8e 0x1e0c2d28a730582)) (q (w 0x112618e88fa867b 0x1a122b5c15b0e59 0xa5c45145d98b72 0x16e422485d9118b) (w 0x59a19ec33d0fa6 0xfc40ea4449878e 0xa9c154804f0236 0x25e40ea45d98472))) (q (q (w 0x151c15382a9009e 0x241c47d48d18bea 0x1df2126c235049a 0x14a4475877906a6) (w 0x59c49e83cf078e 0xbd425581310d3e 0x24442b6877f0957 0xaa446881c30752)) (q (w 0x17743c1824d054e 0x1cb43bd84350abe 0x14e42fb84710f1a 0xb042fa85470f0e) (w 0x24943c2456d867a 0x24f429385c30b7e 0x10d40ad84ad0d3e 0x1e120adc78708e2)))) (q (q (q (w 0xc3c2e187a5131e 0x1df42ec878b122a 0x1dfc4f18911093a 0xaa40e1810302b6) (w 0x1dd43428235054e 0x151c2a787870ada 0x17dc2fa84710a72 0x17743bd84350582)) (q (w 0x1cb419e878d0abe 0x87c0b284c282b7 0x125c24e8b4711a2 0x17743c184451222) (w 0x7542a785f70abe 0x151c15382a9009e 0x171434241658bea 0x8741d484aa8987))) (q (q (w 0x1dfc21e84c311a2 0x70c02781d502ca 0x1e343c182a70552 0x17dc238872d067a) (w 0x17d42a387870a72 0x11220adc15b0582 0x1bfc3434165878a 0x12ae08a8468867b)) (q (w 0x147a261c4350df5 0x23dc2ba456d8606 0x23462dc878c8df7 0x9fc14588f78ee6) (w 0x158c36c861f0202 0xac430380330416 0x10b43b681270566 0x19ac3968141097a))))))) (q (q (q (q (q (q (w 0x5843a684810772 0x1c343c083790eee 0x11c41d484c102c6 0x9f414288f6922b) (w 0x25c30380c90202 0x182c2b182090416 0x179c38487050c3e 0x12041dc866b122a)) (q (w 0x58c3a6872d0e1a 0x1304216814102c2 0x1db41d48379097a 0x25e23887810eee) (w 0x9ec33580350201 0x81410582f10c0e 0x233601988cc86f3 0x27c08081af012d))) (q (q (w 0x178c2f086190c3e 0xcc0948127024a 0x6be1b183a2812f 0x14043c685b50f09) (w 0x25c36c85630a12 0x159204bc5e30f12 0xd404f86170dae 0x25c303866b0772)) (q (w 0x4a415982b10e5a 0x1db424181250902 0x10b43c487810eee 0x8440ff40978bc6) (w 0x1b5e49c87c0824b 0x17143e784350f79 0x1ed447bc7310b72 0x147e1a2851e922b)))) (q (q (q (w 0x213a39ec4310e79 0x24de39e87490866 0x7fa44fc89f1045 0x15be1a2851b0ade) (w 0xf4a49cc53b1319 0x29b21e9c305060e 0x25e625c887d06fa 0x263e49b889f105d)) (q (w 0xbc24fdca3f09d1 0x29c2502c211059e 0x81410d870d0776 0x286e48382f10f12) (w 0x1f4a025c04b03f9 0x235c1d14a3f8326 0x1e34218877a9487 0x1f4a538c5b90b8a))) (q (q (w 0x22d2164c2cd0592 0x12c10041d183a2 0x89c11187d28097 0xf141e8806c859b) (w 0xa5c14a87d287a3 0x2a5e06f872c916b 0xf7c5528aa10b05 0x6ec0da82009543)) (q (w 0xc0c1b6887e8377 0x2d2628a8b289593 0x2c925a8c2dd0f0d 0xa441468b0b038e) (w 0xc5c4774b2585e2 0x13340cb8b0a91df 0x7345724b5389b6 0x1d725afc2a90556))))) (q (q (q (q (w 0x1aea5b2c47108d2 0xc4626a82f90622 0x52c386815d0efd 0x5762c8825c8297) (w 0x264a35dca090fb1 0x136c4ca499389b6 0x133e26d84ce932b 0xfda1f2c1e907c9)) (q (w 0x11c1c143f7817e 0xe0e26f855a808f 0x1ba22adc73d113d 0x61c59d46e9801e) (w 0x17be26d85ee8e7b 0x2cc20b7c16f05fd 0x61453142ff830e 0x167e26c859e913f))) (q (q (w 0xc8a301c16b0c05 0x6141ee430b8616 0xf760bf8b448647 0xc42504c17f1691) (w 0x135c2024311862e 0x135e26b8650880b 0xce2282c4d50a09 0x112c55643398626)) (q (w 0x3b400380ee8ca3 0x3be11f83f081db 0x93211fc18715c5 0x10fc19c424d849e) (w 0xce60f28558849f 0x9140b680430ca9 0x116c22c80ad01ba 0xf7c55285830afa)))) (q (q (q (w 0x65449640ad898e 0x2cf40e686e916b2 0x37634288fb0556 0x7d4337825905e1) (w 0x65c5668acf038e 0x11a427986d4832f 0x2b221f8c5b3022e 0x239c1f888fb039e)) (q (w 0xaa4153804f0b0e 0x23b451243f18b12 0x13f41d483c10fba 0x269418f87e7074a) (w 0x1fac3f187d707e2 0x16cc2de81210282 0x261218fc5910b76 0x2a021e0c4f50b16))) (q (q (w 0x118c1b643f19286 0xf7c4ff44f380a2 0x1956238846889eb 0x19be10d821d15a9) (w 0x173a496c8c10959 0xa3417849ff92c2 0x2c2a556cb0b14c7 0x1bba56ac291051a)) (q (w 0x11dc4fc4ae38606 0x2cee27d8b289663 0x2cf6148828d1209 0x137626e84df0ae5) (w 0x8fa5a2c0a30ae9 0x23560f581e311aa 0x2d260cf81931255 0x26ca571cae30a39)))))) (q (q (q (q (q (w 0x107a5b3c6a10dfe 0x255e18b84fd12ae 0x1c325b4c3ad11dd 0xeb41d8877f02c6) (w 0xc66238831896d7 0x2db643384fd10f5 0x15842b183b515cd 0x1bac44c859b09ae)) (q (w 0x27a573c4fd0d9a 0x18fc0b44b6f92ca 0x1146228850c8c7f 0x20125b8c965025d) (w 0x20c3244b738b72 0x2144bd4b75810a 0x2dde2e1878492f7 0x12e42fb4b79862e))) (q (q (w 0x14cc57e855c96f7 0x218c27e887695fb 0x340078ae896fb 0x2ba61088215160a) (w 0x2c14006800f0c95 0x1ff414682150422 0x3c3334b7f90a6 0x2e0642d8009001a)) (q (w 0x6dc108828d0526 0x2e1629d8a8a9707 0x21344198aa51045 0x2e261a9845e970f) (w 0x20c25c5c63b0d99 0x14aa5c6c82d0b26 0x14c25c7c93d06a6 0x2c525c8c54708c6)))) (q (q (q (w 0x87414682e90522 0x7f414e82789727 0x2a0415b8b0b0326 0x87426e8b93120e) (w 0x283c212839e972b 0x15d436586a9142a 0x13740b18087078a 0x59a365c007043a)) (q (w 0x144c36582bb0102 0x2c2c22085150a2e 0x241c26e82b71502 0x80402581fd039e) (w 0x1a9a5cbc21d1146 0x1cb42ba843d0a72 0x2b645cb80870146 0x2e540a080070d96))) (q (q (w 0xaec3a6878f055e 0x7f40e7804b0402 0x14543c685130a2e 0x2a0458588a30882) (w 0x87426e8907056e 0x166c2ce8674972f 0x17a42f58313069e 0x242c37f8399072e)) (q (w 0xebc257869f0d42 0x28ec33c431388fe 0xd4c30383970b3a 0xfe43be866b08f6) (w 0x12e44df836b08d6 0x15042ba83a90792 0x1ddc26e85390a7e 0x1de43c387810eda))))) (q (q (q (q (w 0xc5c21a8a3287f3 0x163c2de83d70ef6 0x2c742c889690f16 0x1cb4140824f07f2) (w 0x1c343bc831315b2 0x1e145cb832516ea 0x144c3c384cd0f1a 0xa7403184fb0a2a)) (q (w 0x12c22082a1039e 0x1db43bb81fd0402 0x2e543b981410f02 0x1d34451878f055e) (w 0x2a0458581a70576 0x87426e8907056e 0x1241e082ac8627 0x21c29fc98907f3))) (q (q (w 0x73c0ff80a3078a 0x296456c459b843a 0x2ca429c83a90b36 0x6d40ca85730aee) (w 0x2c2c3c7874d0626 0x228c15782b70576 0x87426e89071502 0x2c42189cb950282)) (q (w 0x1d745b1459b839e 0x257c0778111022e 0x2ca40df8b1504b2 0x9ec56781c7116a) (w 0x19d610e859b0e5a 0x19d432481cd1621 0x10f45964675843a 0x2b6417486749467)))) (q (q (q (w 0x71c59182aa8ceb 0x4543be4a3b800e 0x12b423f84770e9a 0x17544af86f51182) (w 0x13ec0df843d162a 0x28ec45a8b290f1a 0x9ec0a0878f0cea 0x874174859b0e5a)) (q (w 0x2a3c2ea467595b2 0x56c2fb84fb08e2 0x1cb421e827b04b2 0x17dc2c8889494b3) (w 0x59c2bb81310752 0x296414c8325037e 0x10f413d81410546 0x2a3e3968ad90f1a))) (q (q (w 0x11c424a890d0ef9 0xea444a85910bee 0x18c04285770ef2 0x3740df870d02ce) (w 0x257c1548299064a 0x22d43c6843d151e 0x13740038a3b1622 0x1e1c396827b0282)) (q (w 0x2b6410e82e90b36 0x245c09b43258cea 0x21c02f81670786 0x15dc100854f0146) (w 0x6fc0d980b50ae6 0xaa40e6829916b2 0x17e26e82ab12be 0x2a3c051811102cd)))))))) (q (q (q (q (q (q (q (w 0x6cc59b85770402 0x93452c490d837e 0x1e3402f890d162a 0xba40a0821d116a) (w 0xc96192867515b2 0x19d419285510df5 0x29bc08d4325843a 0x21c3bd80070986)) (q (w 0x1e2c52285c112d2 0xf1425c836b0b76 0x13742ba892b0792 0x1e340b18161043a) (w 0x21f42118a148ceb 0x14a41a9877d08ce 0x25a42e886eb127a 0xc1c29c878d0f16))) (q (q (w 0x13bc4e646fb8702 0x14742dd86fb0ef2 0xe0c2b483030702 0x70c0e686750dde) (w 0x6fc5858b3512be 0x1dcc26e8b2909f6 0x166c3c3872d04f6 0xba41928413116a)) (q (w 0x13be189821d172a 0x144419f842b0b8d 0x125c2ec83f7061a 0x257c2fb89e3096e) (w 0x13740df8b0b04b2 0xfde0b082e9043a 0xd4c03183430a51 0x2cdc3be82010386)))) (q (q (q (w 0x2b5c14c89e90366 0xf142fb877904b2 0xfdc2bb83a91222 0x1e1c2af85390a9e) (w 0xc9420988b50b36 0xc4c10e8b9505d2 0x15d21a1c4ef0bba 0x17741a18a131222)) (q (w 0x2e54189832509de 0x2b52189c21d0abe 0x137409082f70cee 0x2dc08d4343843a) (w 0x2c2c59a895f039a 0x24442448577037e 0x104e2ee84dd0abe 0x8040258021010d))) (q (q (w 0x26b412c82990366 0x87421384130bee 0x1472209c8b501da 0x109e2e0842714ca) (w 0x170421383831255 0x22d42098b29037e 0x58c18980ed09ba 0x58410e82e90b36)) (q (w 0xc961a18b93064a 0x28ec15580b701d1 0xba45c98325038e 0x2d8a192c3430626) (w 0xa0456c847f0b7a 0x144c28b878d0d96 0x73c5948a090376 0x2c05b80b9055a))))) (q (q (q (q (w 0xadc3e988a30f1e 0xaec3a6821d1502 0x1cb43b98325120e 0x3b61a1831301da) (w 0xd0c189802701d1 0x2aea076c0ed043a 0x263c3bf878b12d2 0x145c07386cb0b7e)) (q (w 0x73c32485150a26 0x64c0fe804b0882 0x1d3401380ed125e 0xadc15d878f0fa6) (w 0x241c54088a3055e 0xd0c0a08313064a 0x23845c340ed843a 0xc4e2f586a70dfa))) (q (q (w 0x21bc4108a531085 0xc9632288671062 0x1d9c3b18a530eb5 0xc4c3b087570eb2) (w 0x25442ba8539064a 0x263c5b280810146 0x145c2df86cb02ce 0x73c2208a090a26)) (q (w 0x3c156892f0326 0xae415e82b70576 0x87426e8b25055e 0x50400580ed05ba) (w 0x2e405b80d101ce 0x73c36540e78176 0x145c28a81bb0a26 0x241c4518acd055a)))) (q (q (q (w 0xaa2189c00b043a 0x15dc189832585d2 0xd0e07682dd043a 0x104e09f83530c59) (w 0x1f6c0e781070fca 0x21c4cd806f03fe 0xea41e284b90fae 0xb740b187110686)) (q (w 0x87401380d101da 0x2ec05c80b70016 0x2c321a1c0e70282 0x11bc3ed4427820e) (w 0x73c3f2836b084e 0x28c1e381ff0fae 0x2dc00581670796 0x1f743a981410176))) (q (q (w 0xd0c10e83a905ba 0x3b416e80e70ea6 0x14541db86a68797 0x228c1578acd0fda) (w 0xc941dbc21d120e 0x15dc2ba85390e66 0x1d4c1a187dd0796 0x2dc10e80ed05ba)) (q (w 0x28b407381410172 0x235205cc0b9016e 0xbd40998ad50526 0x39e10e84dd05ee) (w 0x2b5413681c703f9 0x241a099c21d09ba 0xda136c1330572 0x12c0bd40378696)))))) (q (q (q (q (q (w 0x9b415b8b0b0326 0x9c26e8133120e 0x3b407380b9043a 0x87401380b901d2) (w 0x1f6a05cc0ed01ce 0x1bf434889d108d6 0x15a41c185eb0d52 0xb743f687e50a72)) (q (w 0x1f6c083869c81d3 0x2c241e4836b14fa 0x1f9426e80e90aea 0x1aa2074c2dd0fae) (w 0x1f6c235836b06fa 0x144c074847108f6 0x28243a981670a2e 0xaec15081c10fda))) (q (q (w 0x137415782e9057a 0x7f40e7817f01ce 0x1c4410e820100c6 0x256a074c0ed05ba) (w 0x17dc56b85a11382 0xe1c26e8b470972 0x18ca099c5730aee 0x242c2fb8ad3092a)) (q (w 0x12c444a869f0b22 0x4cc3ee8167087a 0x1fac2bb84410752 0x241c13d8a91037e) (w 0x943f287d701d2 0x73c042801d00fa 0x5fc0ca81fd0402 0x50410e84dd0302)))) (q (q (q (w 0xb7439980b901ce 0x59a074c00501da 0x257c25c81338262 0x9642bb84410bee) (w 0x9b61d7889282f7 0x24ac4f18a150ddd 0x1f644af85c10236 0x1426e842d04b6)) (q (w 0xc9614c8259000e 0x36c3ec85c112b9 0xd543ed896313c6 0x1f5426e834f06a6) (w 0xd0e3f287df0f2a 0x14a456985391611 0x187c485893d0686 0xc942ea86f70dd6))) (q (q (w 0x9b456c81610ea6 0x1f94388817b09f6 0x8040e181cf00fa 0x1ccc073814103fa) (w 0xa6412c87eb04f6 0x87426e8a3b1522 0xb740748acd120e 0xfdc377417b81da)) (q (w 0x1374495851d0606 0x2dec5944325843a 0x241c10e83250aee 0x109c47587da8687) (w 0x2ca41d483cf0bee 0xb743f284dd0aee 0x15a41818a748697 0x1d4c0b3834b0a3a))))) (q (q (q (q (w 0x1f7426e892b0282 0x13945a6435585ba 0x10f41d7890f0962 0x57c388806f04da) (w 0x1f941a187dd06aa 0x7fc29c81c3039e 0x8c00f87e31256 0x39c0a0817b0342)) (q (w 0x9ec00287330172 0x2a4414c82590fd6 0x241c10e84dd1476 0x3b416e80e9159a) (w 0x2ca424f83be803f 0x14720bdc4dd0aee 0x5ec2244355934a 0x73c1a183550aee))) (q (q (w 0x21410081ff0342 0xa6412c801f0fae 0x2b344838a3b1522 0xb7410e84dd01d2) (w 0x7e05c80ed01ce 0x29a030c38d00c1 0x13441d240a78102 0xf5c06140e98402)) (q (w 0x4fc20e81030187 0x1bdc375862f11c2 0x1f6412d80db0baa 0xc9407480630b82) (w 0xdc03080a702ce 0x5942bb857509f6 0x1ccc05c80e70282 0x1fac13d8257049a)))) (q (q (q (w 0x87426e800f052a 0x71c00f81cd16b2 0x3b416e8acd120e 0x18608882a8806f) (w 0x2b34007824d006e 0x3b416e821d09ba 0x7c0e68b59038e 0xa5c02f8b28806f)) (q (w 0x5840888907037e 0x3b4073821d0576 0x7c0e68b59038e 0xa741898ad8814f) (w 0x14e448383b70542 0x5942bb8575037e 0x87401b80a70ea6 0xb7439980e70282))) (q (q (w 0x7c0e68b5901da 0x6ec27881a4806f 0x8740b180870402 0x3a6076801f01ce) (w 0x1a443ed8ab913a1 0x17544af86eb022e 0x96414a87eb087a 0x9ec17481bf001e)) (q (w 0x6ea0bdc4fb05ba 0xedc5668539168a 0x1f740b3817b120e 0x50410e84dd01d2) (w 0x7c5ac873301ce 0x3b416e87530fae 0x45c1f5846c81d3 0xf3c3ed85ed061a))))))) (q (q (q (q (q (w 0x1f740b384270696 0x1d4c3f2814109ba 0x15dc1c383a905ba 0x6920bdcb290ae6) (w 0x17dc10081b3032e 0x5ec0b184b9010e 0xe1c45182bd06d6 0x3a42b985771652)) (q (w 0x71c3f280e7043a 0x1f5c00f81cd16b2 0x5ee07682dd006e 0x1fac02f8b3b04d9) (w 0x1f74007827b052a 0x44405389070e22 0x5ec15d815f02c2 0x71c5ac80370fae))) (q (q (w 0x50410e84dd039a 0x3b416e873301ce 0x1241554037803e 0x17c5678b5880bf) (w 0x8740ff801f0576 0x15dc5008ac6814f 0x2ca20bdc21d02ca 0x276c56682b9036a)) (q (w 0x3b416e804900be 0x87401b81ff03fa 0x2b1c28783f080bf 0x21c051857701d2) (w 0x7fc053817b00be 0x8743f2803703fa 0x7c07680e705ba 0x2b3c0da8acc806f)))) (q (q (q (w 0x1ec0518b590aee 0x7c07680e705ba 0xdc0e781ff03fa 0x14fc0fe405f843a) (w 0xdc0e7821d03fe 0x5944948acc8147 0x28c5ac8087159e 0x7f40ff80a700be)) (q (w 0x87400f8037039e 0x7e07680e705ba 0xa9a01bc049010d 0x7f4483805f84d2) (w 0x2c2a051c21d003e 0x28c053c2b9056e 0x87426e81fd0326 0x64c13c40a3803e))) (q (q (w 0x2b54483829d014e 0x87426e80a3038e 0x2412051c01f0172 0x23ea053c2cd05be) (w 0x192205cc0a30b72 0x1bc415440e785be 0x3a615b81851266 0x27e2073c0e70f25)) (q (w 0x1d443e087bd020e 0xb7c3e687cf0f7e 0x2dc0d1827881db 0x1224509417b800e) (w 0x9e20dac547032f 0x1a04068860d03e6 0x10d418b83971232 0x1de41a681f38752))))) (q (q (q (q (w 0x1e14396878d0ef6 0xb7c0368467097a 0x98c242840f1456 0x95e47d85ab1342) (w 0x1de41a6806d03e5 0x1e14396878d0ef6 0xb7c23388a1097a 0x98c24284110816)) (q (w 0x6d412b825d019a 0xbcc05c811502ce 0x16fc1788229040a 0x24cc0e180e90b8a) (w 0x170c15b82a902f6 0x23ec0c0828d049a 0x2cc43bd406d8146 0x1e3c3c6877d0efe))) (q (q (w 0x2cc43e841b58f16 0x1f3c3df87c10f7a 0x22b40da82df0f9a 0x1b408d8a4f0262) (w 0x3a4081804f02f6 0x16fc2e289330552 0x93417981410b86 0x23ec0c082b7051a)) (q (w 0xbc2036c0b90146 0x164c596827b12fe 0x1f043e8870b087a 0x1f3439887cf0f7e) (w 0x9ec59641f38b5a 0xbc44b4843d08ee 0x1cb43c6877d0efe 0xb7c166878b0f1e)))) (q (q (q (w 0x1b405c80a303e6 0x7cc2a38b1883e7 0x284a114c06d0172 0x89c4d1424d8a8e) (w 0xaec2df822884af 0x9b60a080a311f6 0x28c166c5bf11f5 0x88c11380a68627)) (q (w 0x39a053c06d0146 0x88e004800d001e 0x23ec2e285bf01d9 0x25a44cb8aba81db) (w 0x1d343bf85bf0f16 0x23ec076878f0f1a 0x29c17882af0eba 0x28c05c814104da))) (q (w 0xba418981f281db 0xe12076c14101da 0x93411485750b42 0x3b450c85470bea) (w 0x50405180a704da 0x1db 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(10,4605259070036403376382635194481843891018940450),(13,125730867955240634914242567),(15,132504104648879),(19,96768768532615),(27,927826745054322822),(35,111611974123661),(37,96768768655499),(47,846778447053537447),(48,103366039675027),(53,12322888955985366491143),(54,16174817461),(56,279805581965369832402776670225),(57,31243321878943707634555287773012210295862385197087),(58,247603725590029681966163705866),(59,12322888959833724805134),(63,968388282986668167),(75,326708461183243142313704913591571707043857),(81,16174817455),(83,16174817457),(86,276898478962457506218146157910980581873304172648218649),(87,869298093987963025),(92,16712081601),(97,6567734527056520831059),(110,564557484143080882105041961102),(115,95667310641286),(116,8633945521841614766254),(118,8892389112600369569953),(119,1099011912359075987),(144,1491104),(146,869290946961162382),(153,1008927823371657360),(154,8670987648019868278922),(162,9298240000218438680622),(165,123154966519841),(167,788223404620783751),(170,8375614539217297850503),(173,626471413245774489637916868638),(174,6936804533563976482933),(178,1085482423054246044),(180,10846928735012546469894),(182,1378131176279400466),(183,29922832695026112912244742),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,124804368777350),(188,14905419600110310195234),(189,569508035411287266775788642451),(190,95117554827398),(197,480499473734255572127530993747382554083357),(200,103365838323851),(203,1139540463198101697),(209,1035923583082487942),(210,1035927981128999046),(213,34714767393885933500583382057903757640672481845282),(215,1058466322915647630),(218,5111781311527983705383512897208346),(221,128104850071694),(222,911184926124853858978618540062),(226,1342097980676988938),(232,1062978716488294539),(234,1053937981860438154),(239,130870204740245898366631948),(247,2335616751438270068001026381498245090850223945584962838542),(249,623994928704257913318484181024),(273,1026919682765324456),(281,247614002861602096447494873094),(287,9150670557827942441133),(288,1089971177462849682),(291,170161290326087664951897333753144326504473),(294,1139543212648267969),(295,36573806428446221117038606),(299,1085473625686335657),(301,1116992769119412278),(304,100616991817774),(305,123709353738286),(356,869298643206905886),(358,1990830),(365,1013422079767593006),(383,129205032902829),(384,14794739153262386675778),(389,1139531116543705242),(392,297137346941367964621597106216),(396,123705796304977),(398,1085466478122491934),(399,606664068909815817849207898166),(400,1040449725315760270),(401,9335133471322622255264),(408,12987016787981905813536),(412,1080994218401956011),(413,8412701699742960402574),(414,3121495),(416,569517102945257209550647640198),(419,1117024664621359281),(420,8929070910122409279634),(428,12175256455500821782538),(429,12175328513094859710474),(430,1117015867454554317),(436,129207784521903),(444,115195012010085072491191623896979401146784728610737968104708669457),(445,128452353245149422426865676),(453,279807093823638639888784769041),(469,106115221594272),(473,1860030631871299598),(479,1085492868750647503),(480,15235178663),(488,1085491219280551951),(489,1080981022584717456),(490,8855446076609705607312),(492,2028466291749516060052333485178886),(494,9150670557278186635437),(496,1121521666642092236),(498,130307833077937),(499,9335115476167445512380),(503,16309371107),(505,73753441132047226266411154),(508,1022410585109815435),(514,2535581007851665260734022372622370),(521,2170443156859309796560849382588430),(522,130303873359902),(545,1121521666105204940),(546,1026944424662982860),(552,2434149150677748454006948261855266),(560,15235211294),(582,13577348635934797389872),(583,1026942225773822109),(585,623994928667413969166757707983),(588,72542670448848202592682128),(593,963833548283469854),(597,120960977617053),(601,2454451367624149555046293497446417),(609,4464634531228745654297),(612,8633945522390900760714),(613,1094504467595583658),(614,15705358563),(615,1859799),(617,132504104665261),(619,2535600817311215543840439949131810),(622,16175112368),(629,13208413754460270542886),(633,1053963822531436699),(634,284755528844466903997535723546),(636,9335151511563211866284),(641,76473413581726355199271084),(642,2454431560583041301546289728946210),(643,154695908942040670056164735454049429049322831961492369447328096273),(646,13282196222757367775272),(652,1117024664621465768),(653,1080992019110232232),(654,1117020816129196200),(655,1117024664621293736),(657,69293514628534381390676508779802746962),(682,1135039063399416012),(683,1135039063399415980),(684,1080994218401956012),(685,123159664599129),(686,1135039063399170220),(693,53330676293662),(694,1117024664621260968),(695,70428415436174596618125454),(714,13872496542212319518776),(717,129205234172079),(719,297140974714950986839901093940),(725,1135043461982863572),(727,1117027414004367540),(728,1135043461982617780),(748,604188190048865277454214070428),(759,1090000867430719627),(761,9335169527061703000269),(765,14351864145614343323654),(766,8486466158039661658246),(767,14499438098204019736582),(768,127242025229758921382625287),(769,19948973322278186973741062),(770,15089733908562725388294),(771,15089887040847405711394),(772,37783396497491139636985912),(773,3481969),(775,1860046026913366058),(776,14315123789751604543522),(777,14499591230488700059682),(779,3514641),(780,3547409),(782,3514649),(783,3547417),(786,3514653),(787,3547421),(788,3023135),(791,3547423),(792,14647165183078376472610),(794,126034501461787381667807244),(795,2974055),(796,3186983),(797,1860035030454681622),(798,1121520016703463627),(799,14462490573459618586630),(800,1338772745269375909803418336706566),(801,14942313105852063088706),(803,3350827),(804,80273610948638),(805,1035908187906162790),(806,284757342233196325944452268046),(807,11252964273515818975266),(808,75264561522086766345658570),(810,120410617364573),(812,123156108115985),(814,8929034874177625145458),(816,1080944184179867760),(817,2028448957264014187361744988487686),(818,702641815480746012),(819,1116972981198831736),(820,114363102478407),(821,15052993570294320398402),(822,1715937986267119704),(823,58337386208482034704834614),(824,12212194982943049449538),(827,132504104575136),(830,3481935),(831,3514703),(833,37783211944482009621430304),(834,1573046),(836,284755528881373903497283764246),(838,3514711),(840,3383643),(841,3416411),(842,3039579),(844,3514715),(854,932341891634380945),(855,3023207),(857,2941263),(858,3481959),(861,963870379439546391),(862,114852565094406983399596124),(863,1715933587683737680),(864,3416427),(866,3481963),(873,1914091971019407408),(874,133603280502931),(875,9150593984535890436142),(877,3383667),(878,3039591),(879,36390740160449585979765333040937910304),(883,1049453076279804105),(884,1026919683100868776),(892,7453092653856196902929),(895,3416445),(896,2089306092920087586909012038434833),(909,133602676392070),(919,80273610948632),(926,9335169526511208620205),(935,8486479672687237652682),(942,1135030266030686301),(951,309521584070549423607439925273),(971,139102919147677),(973,864771402066083904),(975,963869287847886934),(977,1008886590141939808),(978,8634058125577939419334),(979,59488064575352934710003715779228131426),(981,309519165923766794971609792538),(982,20106865608529699711243525526577840162),(983,104576695564619044209549341),(985,1135006073687965820),(987,13208337187768711700559),(1001,98967590600734),(1042,34156139261164601313984526),(1086,8929215044004330766538),(1087,113813011112078),(1088,3383655),(1089,3088671),(1090,9150621011627119288416),(1091,1117024664016519257),(1092,16643981377),(1093,3449209),(1094,3088753),(1095,13577312604388730871887),(1096,3088737),(1098,36574286124865180886564896),(1099,13577312602188096741393),(1100,13872496542763753201752),(1101,8412701705241055789210),(1102,36574175471427834488602680),(1103,1139547061408850093),(1105,139101174431920),(1106,3023183),(1107,129204361674894),(1108,133603280740522),(1109,114363101986887),(1110,1139543212648267957),(1111,12987016787981636935697),(1112,36574175493949131160223792),(1113,309521583996834513706558095408),(1114,1121502422503882782),(1115,8154325639884241059904),(1116,103365502804107),(1117,103914385932352),(1118,3121505),(1119,14056563116398929428494),(1120,3514721),(1121,1085473625417785504),(1122,1139547607875846313),(1123,279803768687284843354467311642),(1124,1715922041670615066),(1125,1134987379708313724),(1126,136126905203972540194394063128540955680777),(1127,8412728729038447321295),(1128,12281905182),(1129,309521584070648513799190675530),(1131,1026944424327389391),(1132,8301989711202151415872),(1133,3449175),(1134,12654610566797003505678),(1135,12765709898993713274909),(1136,3383639),(1137,3088727),(1138,36574175493945280184918033),(1139,819735405792378934),(1140,8486321992267675230262),(1141,1139536064883155144),(1142,9150593984536427307062),(1143,255044967790932805512935505942),(1144,9298028306845622304814),(1145,16980418748),(1146,39050190155988469843156792206879358993),(1147,100616991612974),(1148,1490991),(1149,1491118),(1150,106115221569709),(1151,139101174382746),(1152,129204428857510),(1153,129758144315567),(1154,810743601982406702),(1156,139104932954293),(1157,3383631),(1161,27808651554922487624187926),(1162,95663484747822),(1164,529900599740840194487313678350),(1165,1040432130981970062),(1166,8929260079443331440723),(1167,1573038),(1168,614090803520588094463159877662),(1169,4340945744509329376183600873127950),(1170,1089999759597133854),(1171,113811266068619),(1173,74962293209726508034556072),(1174,1932097572630626336),(1175,869295345141883022),(1176,103366375415978),(1177,106115154485418),(1178,132505715417264),(1179,136354474958935),(1180,37783212016547849459695664),(1181,1135039063399211180),(1182,3383659),(1183,136354476007629),(1184,1040445877024571527),(1185,136351858475181),(1186,1860116945413357610),(1187,3449203),(1188,70730204160228680669446282),(1189,3023211),(1190,12322906976431257542670),(1191,1661887643309064234),(1192,8634062630277010899082),(1193,3121515),(1194,3039601),(1195,299615645461891783585207615510),(1196,1661887643308867626),(1197,614091408131756480685688668326),(1199,12416622746),(1200,1697925786780926012),(1201,3122240455364105195389349438561857214248787978),(1202,16616688715103144019930474951534026758),(1203,13872496542762679066649),(1204,1135043453391888414),(1205,3416435),(1206,299616552599090951114170499154),(1207,36574286205938771480215602),(1208,65977879126102),(1209,9150688575525389566132),(1210,7651115062),(1211,106114818850973),(1212,4908922548032247791677945979453601),(1213,936862533691826311),(1214,1715930288477519914),(1216,14020088512500852293692),(1217,1085497268072095913),(1218,16242229475),(1219,1058466322848465038),(1220,129207784038539),(1221,896313094615187591),(1222,37783212016548399215509552),(1223,136354475982937),(1224,16710811702),(1225,2040035),(1226,1859767),(1228,1117027414004408500),(1229,120960977617043),(1230,103915594293390),(1231,96218677321870),(1232,1103514963975757970),(1234,1085481323139809415),(1235,9335169527061367455961),(1236,1612416766616289350),(1237,9298248997517256466510),(1239,139104597278913),(1240,1657421977235587152),(1241,14020088508102268911676),(1242,1094495120404332698),(1243,13577366650333239574576),(1244,3449191),(1245,8929282601297611768013),(1246,74962293209726508034818248),(1247,1085492869623087313),(1249,1116998273120764077),(1250,13872496542762007986201),(1251,6789194545579405934697),(1252,1058442130840731787),(1253,1715930838837313578),(1254,1085491219147604166),(1255,106115020226720),(1256,104576031414278396255133725),(1257,118209714634806),(1258,1117016417008984224),(1259,106114483306650),(1260,123709823721632),(1261,139101174317210),(1262,12987016787981636993041),(1263,34155991763778151360233489),(1264,1058466322915647686),(1265,1139544861244612796),(1266,13651153631026661310546),(1267,693282995252667918627511648273),(1268,8634067138824709456076),(1269,7896026181907895705654),(1270,1085497268139204777),(1271,13356005721448725102666),(1272,16443154602),(1273,299615645461932312132019552281),(1274,12765709902292852490266),(1275,114363102093451),(1276,299616249703458678613349761050),(1277,1715928639545819174),(1278,12987052816778924392473),(1279,37783396497499936803979324),(1281,123709823844433),(1282,1139516820946280621),(1283,132506990485680),(1285,114363102478471),(1286,37783396492987540009615416),(1287,8486466158589753508040),(1288,1121520017039089872),(1289,139104060408001),(1290,130307229155533),(1291,123706736386193),(1292,16980091054),(1293,3914970574576588225931615683215390),(1294,13208413754460270772294),(1295,29319845722928921511723030),(1296,129205234163866),(1297,37783212016548400826384464),(1298,36574286156395326617550880),(1299,73148092724470731120984203),(1300,8707921672962785788108),(1303,1540347076943732758),(1304,1090000317876617386),(1305,36574286124867378299011097),(1306,1504253408134668358),(1307,120409141166237),(1308,120960976576539),(1310,4787230549663885844985537347600398),(1311,6752319075129434103838),(1312,1711498158918238300),(1313,8412728724089839632526),(1315,1085463729074946190),(1316,1139544860908757171),(1317,1562792506373488654),(1318,4746653365566915466453483746058440),(1319,123706736386205),(1320,1089971176791556242),(1321,284758853980834210783664201807),(1322,14020088509751939129404),(1323,164715443065075300034506988143020549177378),(1325,9298240006267967471818),(1326,15532554874664910053401),(1327,129205234016395),(1328,792729753094414482),(1329,869298094457921712),(1331,103367400792108542938767439),(1332,129205569691802),(1333,70730278001249820706291850),(1334,599233709292125307270466224332),(1336,100611824230430),(1337,139104932823221),(1339,1089974476131958954),(1340,130306826453197),(1341,1589829498911146026),(1342,8412701700842472407194),(1343,1139544862318100653),(1344,106115221553325),(1345,1022601344229814078840305811543),(1346,73148314107924214735036621),(1347,1139544861915447469),(1348,1103511116020621519),(1349,34156139337730741036646417),(1350,34156139337732942207516704),(1352,9187505475537685807239),(1353,869298094524833937),(1354,133605361270931),(1355,47832447041559),(1356,133602072543379),(1357,1801469541252227090),(1358,1040445326933213319),(1359,120960977551507),(1360,34760233285634986286137366),(1361,1080994218402029740),(1362,12618090910408166268950),(1363,12618090910408166268998),(1364,13577348635934461657136),(1365,37783396492986990186651673),(1366,564558995521729838427049132200),(1367,1089988771796639923),(1368,1139544858761240749),(1369,7121294488450515664942),(1370,98417968562207),(1371,614092012594657280801826586802),(1373,37783211944479808718897181),(1374,170157800514327138535910292746713447022621),(1375,133603280724138),(1376,100063611895862),(1377,819708464468508697),(1378,932341891634348177),(1380,8634058125027780444298),(1381,1040428282691272873),(1382,869298644146520118),(1383,12617859219),(1384,55012397293498764422946833),(1386,68915892994512863035252908),(1388,15033876576),(1389,287236849531992826346637746214),(1390,1657454962584191024),(1391,2454451368833296762607008112574506),(1392,9298023808193931911324),(1393,623996741945458426917663637672),(1394,98416425255046),(1395,37635061122561101332201712460818194206604780650513),(1396,8412584591307564245134),(1397,8929093426470473384082),(1398,1914088672081821738),(1399,32342566145363964701524006),(1400,9298240006267967193242),(1401,1657452763561164848),(1402,1657439569421631536),(1403,1080994218401956017),(1404,703177750965524787600633831443),(1405,13651113095330943262770),(1406,9298240006267967209642),(1407,13577312602188029493265),(1408,1085496717980573866),(1409,12322934001327489499150),(1410,8412584591307564245127),(1411,68915892971992665942253714),(1413,8412526042313250930856),(1415,71333560152741101678542877),(1416,103365905604778),(1417,103365905604781),(1418,6936786516416486768670),(1419,1860043827621675046),(1420,9335169527061367193780),(1421,5111781309108619257439356522528798),(1422,37783396497499936803749944),(1423,864790096045736000),(1424,7084360468456138932288),(1427,309521584107542001946609549368),(1428,9298244509318241452204),(1429,309519165923789312969746645018),(1430,36574286124867380446691360),(1431,986399381082292371),(1433,8486466149785069477952),(1434,12416622762),(1435,101716571013289),(1436,9335142472474495918250),(1438,7121276478999942758446),(1439,833262149740863630),(1440,1080977166776803345),(1441,9298248963432396005392),(1443,8892375604000980631728),(1444,614091105974070521880817033383),(1445,36574175471427282584936465),(1447,76473561182700541968744619),(1448,15704342583),(1449,70730536080009972552138919),(1450,1490968),(1451,765696608847347846),(1452,100065357152390),(1453,100067639132328),(1454,1135028616763613340),(1455,846772947549085830),(1456,16107618416),(1457,5111781311525474403186864887676953),(1458,9298167934925336166493),(1459,13023964328121953124412),(1460,279805582297415733729370046486),(1461,7121168354119737008158),(1462,9298276032309361516649),(1463,203543699298603833271004418297796624095009789439967238),(1464,212523165492169373320940722182550256189169956884193286),(1465,105565398171712),(1466,932341339932188702),(1467,12281757726),(1468,824206565866790942),(1470,9150675058121249792105),(1471,69520060747404500412448832),(1472,1116991675178483832),(1473,7121276479000144109688),(1474,309519165923789311318398599185),(1476,12765628834200420999194),(1477,1661876646850379798),(1478,9298249001915302977622),(1479,15237492543926395592746),(1480,76473450479738995382902939)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b3c26585ef0235 0xf742a58a691602 0xba414882230396 0x28c03680b911f6) (w 0x3b40b080a709ba 0xf244c28a28844f 0x8a62ba8983078a 0x11ec4c0833d14cd)) (q (w 0x1e143968779086a 0x1e343be874d0f16 0x171416f877b0f1e 0x23ec1e283cd05b6) (w 0x260421a866c84db 0x1cb43bd847b12d2 0x1e343be874d0f16 0x145c16d82df0f1e))) (q (q (w 0x170c136431389f6 0x8a42a483130aee 0xabc45181610172 0x89c540822305e2) (w 0x171403680a709ba 0x16fc05188fb01da 0x88a076c0a311f6 0x3b417b86770522)) (q (w 0x1b405188fb09ba 0xb7c3e940ed814e 0xa44113cb3d0447 0x28c47d82f70cee) (w 0x23ea114c0a700da 0x89e03680a3044e 0x129416d89350979 0x26fc2ba85510aa6)))) (q (q (q (w 0xb7c0c3816104c6 0x1bd423b892c84db 0x13ec2a885d50fa2 0xa9a189c5770aea) (w 0x15443e88593156a 0x175427d857303ca 0x12c444a86a31116 0x1f0421e83130752)) (q (w 0xba413d814104da 0xb7c39887bf0f9e 0x8a405380b90146 0x170c495426d844e) (w 0xc960c388fb0627 0x13ec3bc81650aed 0x222c22e85d106a6 0x179437e87030d22))) (q (q (w 0x40c11e878b12d2 0x1e3c23d89d7054e 0xc9429c81e50aa2 0x29c47d81610e9a) (w 0x89c11482e904f6 0x1e3407687870146 0x596136877d0172 0x164453f85bf03e5)) (q (w 0x50405188fb165a 0x15442fc41f38452 0x7cc23884770f1e 0x1e343bf843d0efa) (w 0x9b40b2872d0172 0x8a413d82e9044e 0x7ce111890482cb 0x1b405181651502))))) (q (q (q (q (w 0x17143de4165814e 0x1a4446f83df0447 0xb7c2c985e90dfa 0x1f443a8826108f6) (w 0x98616f87cf0f7e 0x2494136c3df0af9 0x170c2e287850ef6 0x25a42f486fd0db6)) (q (w 0x1d3423d85bf0f16 0xaec130877d0f1e 0xa4417888a3055e 0x28c47d80ed02ca) (w 0x173a076c0a70172 0x13ec3968165886a 0x1714594877b04c3 0x1e3447d87031116))) (q (q (w 0x27a2192c78b12d2 0xf5c2ba83c50792 0x13ec0b2433d8afa 0x1bac2e28b290ef6) (w 0x1dfc396833d0db6 0x17a429c847108fe 0x25a449283250bce 0x1e3c3a6878b0f0a)) (q (w 0x3b405c88fb0f1a 0xaec1578a811146 0x59605180a705e2 0x113c50a84870679) (w 0x1bac13182db0db6 0x245455d85cf0f82 0x171459484fb0a2e 0x1f343e38593098e)))) (q (q (q (w 0x1f3c3e487d10ea2 0x23ec12f816505be 0x228c07681410172 0xbc415d82af1502) (w 0x170c0518229014e 0x2aea0b2c0a311f6 0xe641e8877f0ab6 0x8a40a08779062e)) (q (w 0x1dec05c878d0752 0xa8453e432585be 0xc941b183c30a6e 0xabc07688fb0b8a) (w 0x28c15d82df0e9a 0x1f1a192c4e3130a 0x4b219ec78505be 0xe641ca813b06ee))) (q (q (w 0x1ce0398317146a 0xf1448a8abb0f81 0x1f343de80730f76 0x1dc43c887b90ea2) (w 0x189c48588e1064a 0x97c2f387090dfa 0xaec15784530282 0x3b42e285210452)) (q (w 0x1ce1d480a311f6 0xd0e3c782df0fa1 0x9821a5c4350e59 0x14e433d89ed1116) (w 0xd0c1788073064a 0x17143bd878d0306 0x1e2c4b488fb02ca 0x28c45180b905be)))))) (q (q (q (q (q (w 0x14e44ff4073814e 0x1cc2bb857509f6 0x25a41a585c3067a 0xb7c3c6878b0ef6) (w 0xd0c17882af0172 0x23ec2e280a71146 0x145c5a340738146 0x60c4dd826305b6)) (q (w 0x1f0436b8aba84c3 0x1d443e6859304c2 0x5942e280730f9e 0x3b40a080b911f6) (w 0x8a417882bb055e 0x28c05388a30686 0x7cc05188fb0b7e 0x29c03680a31502))) (q (q (w 0x15444b98a7e80e7 0x79413582a482cb 0x11fc3a68575022a 0x25a444a8b2d0752) (w 0x16fc3c581650686 0x504053806d087a 0x8a4174827b01da 0x28c47d8291044e)) (q (w 0x1cc39680b90f1a 0x9ac0f282a680db 0x14120f9c3c50aea 0x179c1a784390562) (w 0x1bac37e85250ba6 0x15fc37086db0d8a 0x2c6c3c5892512d2 0x794153822f047a)))) (q (q (q (w 0x1db43bb81d70a72 0xd0c49587870f1a 0x1d34396818704f6 0xcf405c83dd02c2) (w 0x89c0f987790b86 0x29c03982e90522 0x1b43bf80a311f6 0x17e2130c22905be)) (q (w 0x1dfc13085510912 0xba407682df00da 0x1cc14882270452 0xc4a036c0a311f6) (w 0xa441138187014e 0x2e405188fb00e6 0x10f423f8b2c830f 0x34c022860284c3))) (q (q (w 0x1b1409f85270a4a 0x15fc37286e10c5e 0xcf43dd84c700de 0x58c38785c303e6) (w 0x164c00982610f82 0x8bc55a80e70ea2 0xd0c08181150232 0x275c1538acf0f92)) (q (w 0x14e40f2854b0aa2 0x1ee43e78731030e 0x89c0eb806d0ee2 0x1cc13d82e90522) (w 0x29c114814101da 0x1b605188fb0172 0x174a039c26b054d 0x28e381888b122a))))) (q (q (q (q (w 0x174c2e8843f14ad 0x2740798378814f 0xec4037813f0136 0x158c19b88cc8173) (w 0x12f421683790202 0x182c05c87bb11ae 0x1bcc31786190c3e 0x4a409180a70dee)) (q (w 0x120424182b1024e 0x28c2f285e708e2 0x1f2c17f87c90a76 0x1f143b8834300da) (w 0x98c3dc87c30f22 0x2cf415c81d704be 0x1c3c0b0875111f6 0x78403940a382c6))) (q (q (w 0x23ec59e82b905ea 0x23dc47d40a38146 0x12fc2e2844e81a7 0x34c506847113b2) (w 0xbcc15785bf0f9a 0x1724131834311f6 0x194082813e81cf 0x17143de80db12c6)) (q (w 0x1e4415786090906 0x187c31787b90f86 0x179a076c5d30dee 0x32420285e5024e) (w 0x3fc07e83db065e 0x3ce06d841f083a 0x69c2df87cd0446 0x1f2c07682f10456)))) (q (q (q (w 0x187c38787b90f22 0x1bfc37588e10dee 0x1eb2076c5d30dda 0x158c24084830562) (w 0x23ea080c5e50bce 0x279c07941878b8a 0x2ad40c387bd01b6 0x238437f80ed11fa)) (q (w 0x1bdc37586ed0c3e 0x1b43e588fb0ba6 0x1c3c3dc87910ee2 0x5840b18751122a) (w 0x23ec12f834301ce 0x88459e40a38146 0x1d4415d82f305ea 0x5040a381430e1e))) (q (q (w 0x1dc447d87310146 0x39e314813e8147 0x14ec26389fb0bcd 0x1bac23d8a8281db) (w 0x124c44c87bf01e7 0x235c2e289150f7a 0x97c13187c50f96 0x2b9a0a1c7cd0f9e)) (q (w 0x10d406d83170c76 0x1bc12785c50f7a 0x1e443e581430f76 0x69c3e787b90f86) (w 0x10d421c8232830f 0x641b883b10772 0x139c29285611132 0x220449e860b1116))))))) (q (q (q (q (q (q (w 0x179c37e87050e06 0x1f2429d84c701da 0xcf44c284fd030e 0x1dc41a187cb11f6) (w 0x1f3415787cf0f86 0x1cc414282cd0b86 0x58c3a889050e1e 0x2a0417b82bb056e)) (q (w 0x1f3c051827b05e2 0x61e03688fb0b72 0xe620f9c5c311f5 0x39c4db4223914a) (w 0x159a073c3b100de 0x1bfc30585e90632 0x34c44c86ed0de6 0x13f410282af05d6))) (q (q (w 0x1f3c0c381f3067a 0x1f2c47d83430b72 0xee420240d380da 0x179a113c5630ace) (w 0x2264123843f157a 0x1b3c36886ff1116 0x13f42408483044e 0x10e41234227850a)) (q (w 0x1bfc44585e51132 0x1f22114c6cf0da2 0x2bfc29d87bb0286 0x1d4411382290ac6) (w 0x1cc406982f302c2 0x1ee43e18791034e 0x1f2c19e84fd040a 0x9ec0c381f3130a)))) (q (q (q (w 0x23ec2dc87cf0146 0x1f22069c34300da 0x8a42b1853b0a66 0x1d44398828b044e) (w 0x12640f081e902c2 0x1e444c280d30456 0x13f410287b90f86 0x9ec0c381f3067a)) (q (w 0xd0c2dc87cf0146 0x22403687cb11f6 0x15f422a86bc81a7 0x88455982f28287) (w 0x34c3878163044a 0x28c13d81870b7e 0x28e47d85b90f9e 0x34e4828b3d0755))) (q (q (w 0x16fc3e785930f99 0x23ec1a180a30b72 0xba45898ad48147 0x7dc574418785da) (w 0x2b520f9c2f5054e 0x164c42e422789b6 0x1972114c85b10b2 0x3c33388cb0b26)) (q (w 0x8ce1148009001a 0x7f202fc05f03f5 0x91e10881c704de 0xa4c14885bf0466) (w 0x28a127c0a3051a 0x2e0c56a4247848e 0x27ba145c29310b6 0x24f436d86ff0286))))) (q (q (q (q (w 0x131c2e886eb0dda 0x20dc429885509fa 0x50e42b885910ba 0x2b540c382e703e5) (w 0x73c2994187851a 0x9ac0c384df0286 0x93c13d806d0516 0x28c2df8985048e)) (q (w 0x3400781768287 0x61a0bbc4db0012 0xa4412380a30dd2 0x70c1534187851a) (w 0x2c9c26382af0a4e 0x205424988550a76 0x24f421a80db12ae 0x171413586eb0f3e))) (q (q (w 0x50c42984fd0ba2 0x5dc3e9824f04f6 0x91c145828d0522 0x216439f806d10ae) (w 0x61c42e80a30b7e 0x8d437440a38b86 0x5de1088a808287 0x61e43a859310e1)) (q (w 0x7ce3b4847b1081 0x26cc09686270e11 0xbc2123c2b300ae 0x93e15b893303ea) (w 0x1e32145cb510fc9 0x1cb43c7878b1556 0x158a166c2dd0efa 0x131c27e857f12aa)))) (q (q (q (w 0x18c432b82b485cf 0x1bf42f3810105ff 0x182c2b185090db6 0xb743a943138dc2) (w 0x16dc3bd43198e9a 0x2394545878d0866 0x2d840a0872d0e1a 0x58456c815f00da)) (q (w 0x2a2a192c1210d0a 0xb7438887331586 0xcbe0b08ad9064a 0x1514159831902be) (w 0x2d84090814103ba 0x9020eec68500da 0x3041f682b50486 0x454255865b0552))) (q (q (w 0x11f43ec87db0c86 0x10ec21b847108ee 0x50445784af0866 0x1f7c3ea82af0242) (w 0x166422842b38776 0x1b7c2c086bd0652 0x1fa41eb8471091e 0x82c4da846f08d6)) (q (w 0x14a44db8561069a 0x73c11787e50a76 0x45415582a90386 0x1f7c3ca81210282) (w 0xbfa15ac3bb0fc2 0x26dc2f2820b0492 0x2b7448142498a76 0xaac5ac88f515a2)))))) (q (q (q (q (q (w 0x1f940e78a5f159e 0x1f6c23b82ff8492 0xabc0a088fb056a 0x24f41dd87df0f2a) (w 0x1a94305869f0db6 0x1ccc15986a10dfe 0x58456c815f0e22 0x2d840ee83190242)) (q (w 0xcde34282e100da 0x73c1a685290fc9 0x454155846d0386 0x11c423b85e30fb6) (w 0x10741eb82ff055e 0xcdc3ec843301b6 0x238449e860b0dfe 0xacc34f86a50d42))) (q (q (w 0x1f7c38887330776 0xb8447d87730f2a 0xabc0368b610282 0x58456c815f03ba) (w 0xace09086850632 0x6f43be834d08b9 0xaac1028103022a 0x9243c381cf0b36)) (q (w 0x1a84348860b0dfe 0x23ec257869f0d4a 0x774157814105c2 0x1c341dd87810eda) (w 0x2b640af82b305ba 0x2d84090831902c2 0x8020dec68500da 0xc1c0ca836b16ea)))) (q (q (q (w 0x2d406787d302e6 0x11ac023813704a2 0x73c0e38325040a 0x45415582a9039a) (w 0x11c423b85e30efa 0x2b6415982dd037a 0x1a1418c815f02c2 0x11e157812111f6)) (q (w 0x2d63be82dd0fb5 0x33e16e858d0fd1 0xbc414b84c30f19 0xfb45838b5b0ef6) (w 0x1cb43b9878b0472 0x251c2c080cf0f06 0xf5c06085290d86 0x70c0e3822f069a))) (q (q (w 0xaac154846b08d2 0x176a067c68511f6 0x25c3c6813789f6 0x182c10283130ac6) (w 0x2cd412986e105e2 0x16343c582410b02 0x2d84170822f0546 0xa2c067811700da)) (q (w 0xac423885e10bc6 0x11ec05a82af03ba 0x1c343c0876d0eee 0x11c23f8ad902c6) (w 0x6f61eb86850242 0x104019823102dd 0x27c29385290b02 0x186449e86db013a))))) (q (q (q (q (w 0x1be42b286d90d9a 0x1b45b08141040a 0x58c386872d0026 0x70c3b986850242) (w 0x5e421f86428067 0x182c080820b06f2 0x1bb4379861f0dfe 0x2a443c680a70dee)) (q (w 0x1b45b0814104f6 0x120c15881dd055e 0x178c2f081270902 0x1e043b687770f06) (w 0x2b640b1870d0e5a 0x1a14090804708fe 0xfa4066825c8083 0x2c14019878b0b0e))) (q (q (w 0xa9c0e3804105e2 0x23ec1eb8465037a 0x45c5ac8685023a 0x2b6414580cf0232) (w 0x4a42f085e308fe 0xabc0ee82b108e2 0x1e0c023847b016a 0x159404b8a028067)) (q (w 0x24f417886cd040a 0x70c0e385290082 0xabc0368b6111f6 0x58c38685e308e2) (w 0x484023847f15b2 0x235c1b540418d0a 0x94425e841706fa 0x814583809704a6)))) (q (q (q (w 0xa9c588878308e2 0xcc233834d0082 0x58c03688fb0e1a 0x46408b8b590d0a) (w 0x2b64090828b019e 0x11c42f085e308fe 0x11c23d80b5055e 0x158c32881368067)) (q (w 0x1b84189860b0fd6 0x1f5423383d70b02 0x1fa43f087df0f2a 0x2144a087e28083) (w 0x27bc3eb83a9098e 0x182c36280b90aca 0x1b8431786190c3e 0x1f7c3ca87d50dca))) (q (q (w 0x15b44ad409785ba 0x16d4042802506d6 0x1f8c0d082030b82 0xd3404b857f098e) (w 0x8e412987e90082 0x8141768215160e 0xb84153822f1622 0x45c08c828b0282)) (q (w 0x48439981630e22 0x12f2020c2dd0fc2 0xea43f5835f07c2 0x2e42b281010fae) (w 0x186430f86cd0dfa 0x14a4364893d0c5e 0x1f7c3ca87d5069a 0x97204bc2dd0fc2)))))))) (q (q (q (q (q (q (q (w 0x21f204ec40b0812 0x9742c385ab0b6e 0x25c233809d019a 0x177410282ed160a) (w 0x58c388811d0282 0x70c16e87e10e66 0x2144c583a6812f 0x14a43eb834d013f)) (q (w 0x186430f893d0172 0x29c37b86eb0c5e 0xbc413d8a910fd6 0x70c0e382a3012e) (w 0x1c4439987e10082 0xb743ea87950fbe 0x46408b8b590066 0x2d840a088fb019e))) (q (q (w 0xac40ee82af00da 0x49c240848308e2 0x178c2f081230252 0x11ec05a868502c6) (w 0x11fc56c81210516 0x133c4dd4033808e 0x73c48185370aba 0x25e1d88a3c8083)) (q (w 0x2e6386878b0ef2 0x1c443f480970fad 0x18c04bc0b905ba 0x157429983c10406) (w 0x8e4020836306c2 0x8bc108821516b6 0xa9c56782ab14c2 0x58c05a8033039e)))) (q (q (q (w 0x11fc23d85e115b2 0x2d8409088fb0bba 0x11c157868500da 0x1b404b8b608067) (w 0x164c3f540418d0a 0x25a43c540978fd2 0x33e04b82dd0173 0xf0410180630082)) (q (w 0x2d6c29982391326 0x298410882150aba 0x23ec2ee836306c2 0x1a14090816300da) (w 0x15ec4f74101845e 0x1b34470893d083a 0x1dec2b2842d01be 0xdf431e83b1097a))) (q (q (w 0x14ec1a6836b0ef2 0x176a091c5dd12d2 0xf842da84bd0ade 0x48c5ba812786be) (w 0x1c343b9878b12d2 0x2d8447d85dd0e5a 0xa2c342816300da 0x21409341238242)) (q (w 0xec40378824824f 0x1c4404b81270fae 0x58c47d812305ba 0xa2c29d8b59069a) (w 0x1a140368b610242 0x48e33787d6812f 0x48c16e8b6b0ef1 0x1b45b0812111f6))))) (q (q (q (q (w 0x11142e341238d0a 0x2141af81271282 0x15941d484bd0246 0x25c2f287050c16) (w 0x2cd412982f1040a 0x23ec0c081890472 0x4645ac84630066 0xaac080828b0a76)) (q (w 0x2d8415782a7159e 0x2d6a093c68500da 0x1a140428125133e 0x2c1c588412591f6) (w 0x49c092836b0612 0xaac08c8b590202 0xabc47d82a7159e 0x177406741018d0a))) (q (q (w 0x2a4422785bd019f 0x71c58282f1024b 0x12f418383090606 0xdac243868506fa) (w 0x23ec0e68173039e 0x1a14092825c824f 0x28441fa41258b22 0xa8c11c8469019e)) (q (w 0x5cc0668127024a 0x71c023811d055e 0x14a449e86fd0bca 0xa2c29d81c3069a) (w 0xc0c019806d16c2 0xdf425e83070612 0x73c1b584870d0a 0x49647d8101039a)))) (q (q (q (w 0x45c4cd80c10551 0xabc1b58487024a 0x23ec08081cf039a 0xa5c10a82f0824b) (w 0x8dc0678b5b024f 0x164447d868501de 0x81457985da8253 0xd240c482f107c2)) (q (w 0x1b45b080cf0482 0x37209bc5910d0a 0x4dc11c8b5b0306 0xa8c0948173010a) (w 0xa2c29d81c7039a 0x1a140368b61039e 0xfbc2c740dd91f6 0x5be1a2851a826f))) (q (q (w 0xa541f085db097a 0x16d40938b5b0312 0x11942318137019e 0x4941af80dd0552) (w 0x1b3437e85e50b22 0xa2c29d8529127a 0x4040e181cf038e 0xabc0368b6111f6)) (q (w 0x3761a686850066 0x9740e680b30235 0x1dea059c2a70552 0x42c199876d07b2) (w 0x11642b28563020e 0x24f434c86cd08ba 0xdbc31e85290d8e 0x5cc1b6828b0026)))))) (q (q (q (q (q (w 0x23ec0e181cd039e 0xd34342806d16c2 0x14408d4101816a 0x4040c1c2ab024b) (w 0xbc410280b30252 0x11c08e8b5b052a 0x164426c80dd0066 0x23ec15781270bbe)) (q (w 0x2b3c09241018d0a 0x33a092c1c713ae 0x47406e81250202 0x1a1447d82af008e) (w 0x60e56781828253 0x40409485bd089d 0x12f436287050bca 0xdf41bf853b0a52))) (q (q (w 0xdb41458303060e 0x60c0e181cd039e 0x2d8447d80dd024a 0x11c08e82af00da) (w 0x3761a686850066 0x1e2c3bd80df1549 0xe8a080c72d0ee6 0x249c041820515ea)) (q (w 0x1f5c16e8778824b 0x6f612d87d88253 0x8c616e82cd0ef5 0xed402c835106f5) (w 0xa042e98439014e 0x1cb438687730f1a 0x2d843bb876d0f02 0x484342816300da)))) (q (q (q (w 0xec416e8710814f 0x1b45b0812116d6 0x36c09f42378d0a 0x1c4439987d900de) (w 0x240c145424985ba 0x14da128c5390a76 0xace0e7825b9326 0x21f405a89d10201)) (q (w 0x48421684b70896 0x1e1449287b68203 0x131c3db42cd8ef6 0xb743f489910fc6) (w 0x4042ed84fb059a 0x17942c885b30b6a 0x238434888810dfe 0x8142b286cd0d9e))) (q (q (w 0x944019804705e2 0xacc145806d16c2 0x8dc47d82af01ba 0x406342812102c6) (w 0xa9c56785b30481 0x40414a8b5b038e 0x1a1447d82af024e 0x29da080c1290b6e)) (q (w 0x90647d8b5b038e 0xace28d83450dcd 0x290a17fc4bb0e9d 0x176c4f885a703ee) (w 0xa5417882b305fe 0x16dc2da82410312 0x23ec09381010b66 0x1a14157806d0242))))) (q (q (q (q (w 0x274066410181ba 0x1644077858f04ba 0x1b3c11c86ff0bca 0x240c2b28b5b099a) (w 0xbc449d8205042a 0x47415785dd02ee 0x3741288033008e 0x23ec342806d16c2)) (q (w 0x36c4ba409d8752 0x29c16e813f0e66 0x1c14381862f1116 0x2d408185e50e12) (w 0x2a5436a80630b22 0x27c5ac85fd01de 0x249c49d89030516 0x15e404e82ed1286))) (q (q (w 0xabc0a085dd0b8e 0xcc02382b103ba 0x2d8406e82510242 0x40447d868500da) (w 0x33616e87e2813b 0x2d429380a7098e 0x2d645678a9f0386 0x4942b28205013e)) (q (w 0x2df449e860b1116 0xa2c37e87050e06 0x33c52d85e51446 0xef404e85bd099e) (w 0x4842ee83a90972 0x11c15881dd055e 0x2d8406e82510066 0x40447d868500da)))) (q (q (q (w 0x3360668784813b 0x171c1938a9516b9 0x25c427e85d084bb 0x1c0c49e888b0a4e) (w 0x16f406785e50dfa 0x1a140368b610832 0x1d3c12e84bc8567 0xbc413d80cd0566)) (q (w 0x70c0e781f70516 0xe7c0418b59159e 0x177404e8a0b0746 0xcc023811d055e) (w 0x1b45b080dd04a2 0x27608088fb0d0a 0x29c46f89eb0fd1 0x7742ee80b50462))) (q (q (w 0x1a4438280470562 0x1794381888b0dfa 0x3741288101019e 0x23ec342806d16c2) (w 0x2cbc15440a78066 0x21454e4231822e 0x73c053828a84bb 0x9745ac8acf0462)) (q (w 0x1794382860b024a 0x2742dd85c1019e 0x3741288033055e 0x23ec342806d16c2) (w 0x17043bd409d8202 0x13f42e98785086a 0x6f2053c72d0f1a 0x13f42e987e30b82))))))) (q (q (q (q (q (q (w 0x9ec05382dd0fd6 0x222c2b2820505e2 0x288c38287030c16 0x94401982af0bca) (w 0x23ec0368b6101ba 0x27409482370202 0x29e342812102c6 0xa0406f843512ad)) (q (w 0x1cb43b9878d0ef6 0x8c6342806d16c2 0x36c18b8b8b0ac1 0x1fac4ba81bd09fa) (w 0x33411882dd0e66 0x33c2bc85bd0b76 0x2740948237014e 0x374128812102c6))) (q (q (w 0x23ec342806d16c2 0xb743c6409d8202 0x37627e80a78fd6 0x484023811d02cd) (w 0x193c1074101813a 0x223c2b2820f835a 0x166c3f24251875a 0x22410d82510a76)) (q (w 0xb743ca87df0202 0xabc17088f911f6 0x182c02382b103ba 0x4840a083310d4a) (w 0x1a140368b610066 0x1e1a12ec09d15b2 0x94410d853b0b36 0xb8447c88fb0e1a)))) (q (q (q (w 0x11c15881dd055e 0x50419886a50c16 0x1b45b080330242 0x1db404e8ad90d0a) (w 0x48432c825d0f02 0x94604e8047023a 0xaa42c78465013d 0x6545ad82390bb2)) (q (w 0x7fc1008155038e 0x249c0778b7516b2 0x1ab204fc8fb0b36 0xbc445a8167038e) (w 0x3be47d81210d0a 0x3bc2c8809f019d 0x47404e82510252 0x1cb204fc2af008e))) (q (q (w 0x1794381888b12ce 0xabc077878d013e 0x2b640198047023a 0x1dcc1288129013a) (w 0x27c10d8166813f 0x474342812111f6 0x2a3204fc09d008e 0x86c38880ef8776)) (q (w 0x83c2b04155840a 0xea41d1420f8aca 0x1f94294834d041e 0x2040ff81c3039e) (w 0x24f430581010112 0xb8447c869f0d4a 0x1e5402382b103ba 0x27c16e81550fbe))))) (q (q (q (q (w 0x2d84019809d15b2 0x1a14090814100da 0x226128812911f6 0x1fc09385c10349) (w 0x10cc21e87d90fd6 0x1c4404082010e66 0x12b425783a90776 0x27c16e81550112)) (q (w 0x1b45b081210282 0x2b6401982af0d0a 0x23ec1288129013a 0x240c1b181828067) (w 0x14e429d828b039e 0x47412881290066 0x2d8447d82af008e 0x2612019c68500da))) (q (q (w 0x8e410180478342 0x2c445ac8b07010a 0x23ec34282a7159e 0x13f42cf407f89b6) (w 0x92c20182f9065a 0x4ac27684e90bd2 0x1a4431386b50dfa 0x40c22e869b0d2e)) (q (w 0x26145ac85791532 0x65423d818d019a 0x2d6c18c81fd1596 0xae415b82bb05d6) (w 0xd941b180b500fe 0x150c01981210282 0x14cc2628903069a 0x14ec1458539039e)))) (q (q (q (w 0x23ec342806d16c2 0x2b6446380b48113 0x2a640b18103022e 0x6544c2808716b2) (w 0x7fc0fe81d11596 0xaec1758b5b0632 0x4840a082b9056e 0x14cc342806d16c2)) (q (w 0x23ec481834d039e 0x16d4067409d8252 0x68410180630082 0x2c1c5ac8239130a) (w 0x2c4411780510436 0x2741538acf0556 0x240c29984db0112 0x14e429d828b039e))) (q (q (w 0x1a140368b6111f6 0x14402381708083 0xe5c031820315fa 0x1b34485825b069a) (w 0x26342b28239019e 0x84410a812316b6 0x1b45b085dd040a 0x23ec02080330d0a)) (q (w 0xaac56782a70252 0x8dc0b18ad8808f 0x4841cb8b030113 0x276342806d16c2) (w 0x2d8409083ad0111 0x21a044c68500da 0x8c090816307f2 0xae457e81ff03fa)))))) (q (q (q (q (q (w 0x1a1403688fb1622 0x22f419840238bba 0x8c56c847f0bd6 0x50458882bb0632) (w 0x1040198b610242 0x4a4342806d11f6 0x8c17580468047 0xe82011c1210d0a)) (q (w 0x2614101893b09ee 0x8e41b280830bde 0x2d6c15382ab00fe 0x84410a82eb15fa) (w 0x1a1403688fb0242 0x135427f8670808f 0xf417d835b07fa 0x117422d84e906ee))) (q (q (w 0x1a44440812d0256 0x17ac38486fd0c4e 0x40c08b80b508f6 0x2b2c06689851532) (w 0x2d6c18c8b59098a 0xaec042818d15fa 0x7fc0fe82b9056e 0xe4402389271622)) (q (w 0x23ec2ee85210046 0x1b45b081210282 0x8e02080330d0a 0x1e941d480dd1445) (w 0x16c41828307064e 0x163c23d85bd0b22 0x45c05f80b50b66 0x2d842ee871b1532)))) (q (q (q (w 0x2145ac804100da 0x7f45a9892703fe 0x33415d83190046 0xae415b8b5b1596) (w 0x1fa2023c8fb0d0a 0xa2c49284c705ba 0x27e323866a810f 0x13a40e284d509fe)) (q (w 0xbec1fe852703b6 0x117422d8377007a 0x220449e812d0256 0x1c2437e86270d22) (w 0x45c05a847b1366 0x4840a088f90206 0xcc342806d16c2 0x27c0e2403d8082))) (q (q (w 0x4ac22d81db07fa 0x27e02282fb025a 0x41c22b85830f15 0x135427f8351013e) (w 0x1a4444086db09d2 0x26cc38486fd0c4e 0xd3423780b508f6 0x2d84090814111f2)) (q (w 0x27e019868500da 0x11c423d899b0169 0x149c04f89ee81bb 0x3744d986fd127a) (w 0xf4156822f0182 0x1b45b08047010e 0x8c14580410066 0x2145ac81fd031a))))) (q (q (q (q (w 0xaec18c892703fe 0xadc5ad8acb019a 0x2b3c47d86850572 0x249c0ff808516b2) (w 0x504197403d91f6 0x814020806d16c2 0x1a1409088fb0436 0x27e23f8154808f)) (q (w 0x31c06580130cc5 0x4b40958b5900aa 0x2b3c155810313ee 0x158c1d48333076a) (w 0x1c14313860b0aca 0xa2c01989b30e12 0x1f5417582050046 0x86c38887df0f2a))) (q (q (w 0xf402383190e66 0x5040368b610082 0xb74090868511f6 0xea404b898c81bb) (w 0x25e01583a5074e 0x4645ac80850406 0xa9c15589f10472 0x11c423d80b5159e)) (q (w 0xb7404f8ad901ba 0xcc0368b610282 0xbb410280230082 0x2d6c0c4812105d6) (w 0x23ec34282150422 0x27e01e80470632 0x464101809716b1 0xaac4f88b750472)))) (q (q (q (w 0x2b6405a8acf054e 0x2d84238847f08f6 0x8c020803300da 0x48417582ed040a) (w 0x8541088b5b0312 0x11c18c88fb0d0a 0x2d6204bc09f007a 0x27dc10183a50056)) (q (w 0x23ec56782ab16ea 0x1c1430585650752 0xbac04f80971366 0x2d84090803d040a) (w 0x104019868500da 0x180a01ec0230516 0x14a42b2801703b2 0x24f4305809d072a))) (q (q (w 0x1c1408581091216 0x11ec4d987ab0dfa 0x1a140368b6111f2 0xd4c04480410066) (w 0x8c145803d0252 0x45459580b4802f 0x5841558ad90206 0x1b45b081210576)) (q (w 0x8c14580330d0a 0x259204bc03d0252 0x2d6406380c90026 0x40c08c812d0256) (w 0x4840a08acf0556 0x31c0648964813f 0x27206ec12d0256 0x188a01fc03f0086))))))))) (q (q (q (q (q (q (q (w 0x2baa04ec10f0006 0xfc04e80a90b66 0x1ac3c680dd0206 0x2d6c56580cd09fa) (w 0x1cb404f82b9056e 0x6b456c81630e1a 0x15942b08331040a 0x189c485860b1182)) (q (w 0x1c2437e87050e0e 0x4840a088fb1366 0xcc342806d16c2 0x224011828b0082) (w 0x1e043b6803d0252 0x25c18c8017016a 0x1634575403f8eee 0x1a1415684690182))) (q (q (w 0xfc2388017016a 0x1ae3bb80970632 0x8c1668a11019d 0xfc23f8ad908e2) (w 0x1b3444080970632 0x158436786ff0bce 0x2d8401e81290112 0x104019868500da)) (q (w 0x1dec18b80148183 0x1b3406085790b7a 0x1a140368b610ac2 0x4a4044828b0082) (w 0xfc240876d007a 0x138c3bb80970632 0x23c07d40158046 0x182c3028565018e)))) (q (q (q (w 0x1a3c34580670c3e 0x37c188841f1232 0x1e343358a110ef6 0x5427e84ff0a02) (w 0x1040368b610282 0x1db401e81290112 0x120c23887730f02 0x1cb40b1870d0902)) (q (w 0xc6401f847f15b2 0x4843428777012e 0x941a3895a802b 0x298410185b50b82) (w 0x543c285bb0342 0x1b447d84bd085a 0x1a1423f8ad90046 0x2d64009803f08e2))) (q (q (w 0x2d403581170232 0x1ddc04b8319002e 0x9428f895a802b 0x298410185b5042a) (w 0x25e2012c5bb0342 0x9406682310b66 0x2d64094802311f6 0x2d403581170232)) (q (w 0x58c00a83d3002e 0xc6401f847f15b2 0xf40908777012e 0x2c7200ac68500da) (w 0x33c3c684fd0502 0xcc342806d16c2 0x334012c7730082 0xfe2de85c10b6e))))) (q (q (q (q (w 0x108200ac72d002a 0x18bc46d82491472 0x1bc1cc86810cf6 0x1ccc3ec80db0e22) (w 0x187c07e406785ba 0x7bc38482850192 0x33c3f581bd0bce 0xc5c3f185bb0b6a)) (q (w 0x5043ec80db00ce 0x104019806d16c2 0x1e5404480230516 0x1ccc00b80b50fbe) (w 0x4840b1871100de 0x11c401e81290d0a 0x1f5404b83190902 0x1afa033c01505ba))) (q (q (w 0x33c3f585e709fa 0x170406685bd0b6e 0xcc0368b6100ce 0xf409480890082) (w 0x19e00a82dd0d0a 0x33418b84fd1581 0x82c04f8acd1596 0xe642b28561040a)) (q (w 0x1c14313890b0c16 0x19c4d987090dfa 0x58c388873300de 0x1b45b0812111f6) (w 0xa2c02080330d0a 0xf409480890046 0x5c05a87df0f2a 0xb743ea80970632)))) (q (q (q (w 0x2d9c1984015802a 0xc6400a8ad908fe 0xa2c01e8129012e 0x2d8409081410046) (w 0x56019868500da 0x1c4400bc0810745 0xd3409483a90776 0x23042948331095e)) (q (w 0x26cc37e8707127a 0x1b45b081210282 0x70c02080330d0a 0x23ec00a81cf0516) (w 0x14a41a6846a8047 0x28ba01ec6fd127a 0xd343ec846d01b6 0x1b6c3058529056a))) (q (q (w 0x1a9410488e1127a 0x2b0c2588a8b0d3e 0x1c4439983bb007a 0x2d415d815f022a) (w 0x11c423f84770632 0x2d8409081410046 0x70c020868500da 0x23ec00a81cf0516)) (q (w 0x172c28340238ee6 0xbc454887eb0b3a 0x1f542b28561040a 0xf63f087df0f2a) (w 0x119421283e1156d 0x250450583a506be 0x2d408b8b59010a 0x734238847b097a)))))) (q (q (q (q (q (w 0x58418c87e1039e 0x4a400a82a30752 0x2b640b187110762 0x1b45b081210046) (w 0x1812033c8fb0d0a 0x32c09f866b01ae 0x4ac0468055018e 0x1c243178627025a)) (q (w 0x1ae1da83b91366 0x16f4042831f089d 0x103c08b85ab16b2 0x19c25e80b50bae) (w 0xa84035847108f6 0xcc0a085dd0206 0x540e7828b039a 0x1e543ea877311f6))) (q (q (w 0x1ccc0b083190fbe 0x1c441d881290752 0x1b45b0812102c6 0x19e0118ad90d0a) (w 0x14a43ec8a5d0d85 0x11a41a683d70846 0x12f405a842d08d6 0x70c020847108f6)) (q (w 0x23ec00a81cf0516 0x1ccc0b083190ee6 0x2b6434281210752 0x1f62047c0670046) (w 0xc3c21483d70842 0x14a41a6839f08de 0x4e4470893d016a 0x26cc03586fd020e)))) (q (q (q (w 0xec40948067011e 0x1b45b081410752 0xa2c0e180410066 0x1dcc47d8015039e) (w 0xc643ef87950faa 0x1ccc0b1871102c2 0x484342802315b2 0x6f42da87e280cf)) (q (w 0x1f64210841d09ca 0x4b4045813e80d7 0x41c23780b4811f 0x36c03583d7011e) (w 0xc643b981410fb2 0x1ccc0b1871102c2 0x25d2035c1210d0a 0x10642e080cd098e))) (q (q (w 0x15841a6828b00d6 0x182c29385290aca 0x18bc31388e1127a 0x26cc38486fd0e0a) (w 0x104019806d16c2 0x540e7828b0386 0x1a140118ad911f6 0x16dc067406b80ce)) (q (w 0x1bf42f3846907da 0xd34294893d0066 0x11ec05a847108d6 0x2b640b0831900d6) (w 0xa2c0e181210046 0x10447d8015039e 0x16643f440978d0a 0x6f433585b30c0e))))) (q (q (q (q (w 0x36c210841d0656 0x82c10480970fb2 0x1b3437e85650bce 0x14a4361893d11b6) (w 0x11ac234834d07ae 0x120c23d8481016a 0x1b45b0806b08e2 0xa2c0e180410066)) (q (w 0x1dcc47d8015039e 0xc643ef87950faa 0x1ccc0b1871102c2 0x484342802315b2) (w 0x252c4db406b80ce 0xbc404382050a4e 0x2d842da8a91019a 0x71c0e1804100da))) (q (q (w 0x1f8447d81cf0516 0x1ac15080670d0a 0x18c09f4097802a 0x1c2410282010c5e) (w 0x171c2f3898d0342 0x50447d8097019e 0x104019806d16c2 0x1064035810300ce)) (q (w 0x484342873301b6 0x164409b40978ee6 0x1bfc20e85e707ae 0x158436686cf11c2) (w 0x3343f581bd09fa 0x2d8404b85bb0b66 0x73c020803300da 0x36c20c82a300ce)))) (q (q (q (w 0x2d643b986850e66 0x540e6806b022e 0x23c2b2409791f6 0x1c1431786270c16) (w 0x2c3c047c9b30e12 0x50406d8097016a 0xa2c020803316c2 0x23ec0e781c70aae)) (q (w 0xc643b985dd00da 0x1ccc0b1871102c2 0x484342802315b2 0x1ac150810300ce) (w 0xf42f34097802a 0x24f444586cd0dfa 0x2d6404385270d86 0x120405a81170b7a))) (q (q (w 0x1b45b0848308f6 0x7340e180410066 0x58418c828b038e 0x48439981630e22) (w 0x170406682a100ce 0x8c56c80970fb2 0x540e7806b0d0a 0x82c2b2403d91f6)) (q (w 0x35c313860b01ba 0x26cc04787090e0a 0x19c0358103007a 0x58c18c87110e66) (w 0x1f7c0118ad902c2 0x5043b987d50f2a 0x1a140368b610242 0x73c14580410066))))))) (q (q (q (q (q (q (w 0x11aa011c8fb002a 0xfc3bd403d822a 0x8c16e872d01be 0x19ac21c8970807f) (w 0x1a140368b610772 0x19e3c087770516 0x10744b1828112e1 0x23ec00a81cf0516)) (q (w 0xfc3c0876d0eee 0xb74386868d0c3a 0x3dc5b8406b8046 0x77a043c27d04fe) (w 0x23e30889650412 0x4bc04980910ac9 0x246312861d01f2 0x3d404c820b011d))) (q (q (w 0x21c048811f0192 0x4840a0845700d6 0x189430b803f0f02 0x149c382860b0e12) (w 0x1e41a885fb0e1a 0x1bf449e852906a6 0x1b45b080331366 0xa2c02081c30d0a)) (q (w 0x185447d8015039e 0x23e43b687770bfe 0x158a035c02305ba 0x32c105866b0a16) (w 0xd44035812b01ba 0x18943c081210282 0x24f429487050c16 0x2d8401989b30dfa)))) (q (q (q (w 0x1040e1868500da 0x23ec00a81cf0516 0x1ddc3b686050e1a 0x26da035c02305ba) (w 0x16410583590112 0x1ac04e812d01ba 0x4840a086050ce6 0x18943c0876d0eee)) (q (w 0x24f429487050c16 0x2d8401989b30dfa 0x1040e1868500da 0x23ec00a81cf0516) (w 0x1ae01182dd0e1a 0x22c28684e50731 0xca404485650ac2 0x1ae4339830d06b2))) (q (q (w 0x184c3038485090e 0x9f4140827f08d6 0x2d4081805700b2 0x2be4095812f0122) (w 0x1e0c0a0806b018e 0x189401f87810eda 0x149c382860b0cfe 0x1bf449e8529069a)) (q (w 0x1b45b080331366 0xa2c02081c30d0a 0x1c3447d8015039e 0x4740b3802305ba) (w 0x154096406b8242 0x9944b140438086 0x190c19683350036 0x25404581790ac2))))) (q (q (q (q (w 0x1c1430586ff0416 0x6a03cc0590062 0xe7c303830f031e 0xee404681290cd6) (w 0x1e44db83a916d6 0x91c02c80cb0192 0x1db43bb812d0256 0x1bfc30e803f0f02)) (q (w 0xc41a687050c16 0x24f4294804300d6 0x1b45b089b30dfa 0xa2c02081c30d0a) (w 0x189447d8015039e 0x1c3409081410066 0x19aa00dc02305ba 0x2d841dc8067085e))) (q (q (w 0x1e043bb868500da 0x1144272860080cf 0x15942b0808b066a 0x99413f860700ce) (w 0x24407d827d0502 0x2d8408f805700b2 0x1e043b6868500da 0x4840a0861d05ba)) (q (w 0xc843bd40578062 0xcb4031841f0f0a 0x158404d833509fe 0xd4409486430772) (w 0x5e4310810f06a6 0x50410582090c62 0x1a140368b610242 0x185c3c0876d0eee)))) (q (q (q (w 0x4a202cc34d0d1a 0xea45b580630746 0x32402c89b70132 0x6c02b812f0196) (w 0x10c03580010062 0xb7409081410e1a 0x189430b803f0046 0x149c382860b0e06)) (q (w 0x1bf449e8529069a 0x1b45b080331366 0xa2c02081c30d0a 0x647d8015039e) (w 0xcc41d480170251 0x23ec0b18ad9095e 0x1b45b081210282 0xeec25740178d0a))) (q (q (w 0x418c816115b2 0x14a41a680170e1a 0x5044d986fd127a 0x1a140368b610242) (w 0xa2c0e180410066 0xb7447d8015039e 0x22d417840018046 0x2b644ee843d0f1a)) (q (w 0x57c0b080470e1a 0x2d8409081410576 0x540e3868500da 0x5e01182dd11f6) (w 0x16442da816f0bb5 0xbc40938205131a 0x6ec2ed401b8752 0xdac46b839d0812)))))) (q (q (q (q (w 0x2d6c234846b06fa 0x22d400d82b70542 0x104019806d16c2 0x540e381cf039a) (w 0x8c16e878311f6 0x9200dc685097a 0x1dec2e080cd0b7a 0x10b400d878d086a)) (q (w 0x33a012c02305ba 0x1bb43c285d30b76 0x5e410486351166 0x15406480350c86) (w 0x279c4b180fd01fe 0x4840a085c90502 0xcc342806d16c2 0x73c14581c30082))) (q (q (w 0x1db43bb88fb002a 0xfc01182dd0f02 0x1b344d882f08087 0x226c49e80890542) (w 0xd7c1eb85290252 0x1dec1c7841d069a 0x12ec22383e1089a 0x10c3c688b50036)) (q (w 0x58c386805d004a 0x11ec2408ad9016a 0x4238847f0906 0x2d84090861d0d1a) (w 0xa2c0e681c30082 0x540e781c70aae 0x1774342806d11f6 0xfc01182dd0f06)))) (w 0xc0170632 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1932237766403268633),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(10,12215206013),(11,1585367134929657881),(13,75263934296756164465442941),(15,132504104648879),(17,12214837302),(18,68010194907103705621536793),(19,96768768532615),(25,12214837309),(27,927826745054322822),(30,120960977551517),(32,12214837357),(33,46526671560541503230044117891830456337),(37,96768768655499),(47,56826339641450344322777230),(48,103366039675027),(54,1974465),(56,279805581965369832402776670225),(57,103366509650090),(58,247603725590029681966163705866),(59,12322888959833724805134),(63,8375754157953310343306),(68,12214476879),(81,9298172429181061095470),(83,16644489336),(86,276898478962457506218146157910980581873304172648218649),(87,869298093987963025),(89,604180632565239105004770812060),(90,14631223386),(92,1135043461780512798),(97,6567734527056520831059),(102,15436529766),(103,1117025760709681269),(105,58337423088457739813519406),(115,20771479611367569615920222419256786961),(116,8633945521841614766254),(118,2535588437306359771240771785031718),(119,34156139337732940059901969),(121,7646983466199545837061949782417437),(144,1491104),(145,113261912924241),(146,111228813266415741152665708),(147,1121502422705234089),(148,13825917006),(153,1008927823371657360),(154,8670987648019868278922),(161,1026921332368310440),(162,9298240000218438680622),(165,123154966519841),(167,788223404620783751),(173,626471413245774489637916868638),(174,6936804533563976482933),(178,76473708765689468830515373),(180,10846928735012546469894),(182,1378131176279400466),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,106115221545133),(189,569508035411287266775788642451),(190,95117554827398),(193,981896331814846620),(195,9298249016208954138736),(197,480499473734255572127530993747382554083357),(200,103365838323851),(203,1139540463198101697),(209,1035923583082487942),(213,34714767393885933500583382057903757640672481845282),(215,1058466322915647630),(218,5111781311527983705383512897208346),(221,128104850071694),(232,1062978716488294539),(234,1053937981860438154),(249,9150566931049000927325),(273,1661872248266997774),(275,68613661539609205741576364),(276,1135043461781430389),(280,9150548930942665875486),(281,76171477310752275358351477),(287,9150670557827942441133),(288,1089974476131958952),(294,1139543212648267969),(295,7121271975400785174695),(299,1085473625686335657),(304,309521584107469916310260129817),(305,123709353738286),(310,13651113095330339184727),(325,15704965226),(356,869298643206905886),(358,886438216774531133957932179486),(365,1013422079767593006),(371,2454458798891753094050231674617904),(384,14794739153262386675778),(389,1139531116543705242),(396,12215091228),(398,1085466478122491934),(401,9335133471322622255264),(412,1080994218401956011),(413,8412701699742960402574),(416,569517102945257209550647640198),(421,66526426882078),(430,1117015867454554317),(436,129207784521903),(453,279807093823638639888784769041),(469,106115221594272),(473,1860030631871299598),(479,1085492868750647503),(480,15235178663),(489,1080981022584717456),(490,8855446076609705607312),(498,130307833077937),(499,9335115476167445512380),(505,73753441132047226266411154),(521,2170443156859309796560849382588430),(522,130303873359902),(545,1121521666105204940),(546,1026944424662982860),(560,15235211294),(582,13577348635934797389872),(585,623994928667413969166757707983),(593,963833548283469854),(597,120960977617053),(601,2454451367624149555046293497446417),(609,4464634531228745654297),(612,8633945522390900760714),(614,15705358563),(617,132504104665261),(619,2535600817311215543840439949131810),(622,16175112368),(629,13208413754460270542886),(633,1053963822531436699),(634,284755528844466903997535723546),(636,9335151511563211866284),(641,76473413581726355199271084),(642,2454431560583041301546289728946210),(652,1117024664621465768),(654,1117020816129196200),(657,69293514628534381390676508779802746962),(682,1135039063399416012),(683,1135039063399415980),(684,1080994218401956012),(693,53330676293662),(714,13872496542212319518776),(717,129205234172079),(727,1117027414004367540),(761,9335169527061703000269),(766,8486466158039661658246),(770,15089733908562725388294),(772,37783396497491139636985912),(773,3481969),(775,1860046026913366058),(776,14315123789751604543522),(777,14499591230488700059682),(780,3547409),(783,3547417),(791,3547423),(795,2974055),(796,3186983),(799,14462490573459618586630),(800,1338772745269375909803418336706566),(804,80273610948638),(805,1035908187906162790),(806,284757342233196325944452268046),(808,75264561522086766345658570),(810,120410617364573),(816,1080944184179867760),(817,2028448957264014187361744988487686),(818,702641815480746012),(820,114363102478407),(821,15052993570294320398402),(822,1715937986267119704),(827,132504104575136),(830,3481935),(831,3514703),(833,37783211944482009621430304),(834,1573046),(836,284755528881373903497283764246),(838,3514711),(840,3383643),(841,3416411),(842,3039579),(844,3514715),(855,3023207),(857,2941263),(858,3481959),(861,963870379439546391),(862,114852565094406983399596124),(864,3416427),(866,3481963),(873,1914091971019407408),(874,133603280502931),(875,9150593984535890436142),(877,3383667),(878,3039591),(884,1026919683100868776),(892,7453092653856196902929),(895,3416445),(896,2089306092920087586909012038434833),(919,80273610948632),(926,9335169526511208620205),(942,1135030266030686301),(951,309521584070549423607439925273),(971,139102919147677),(973,864771402066083904),(975,963869287847886934),(977,1008886590141939808),(979,59488064575352934710003715779228131426),(983,104576695564619044209549341),(985,1135006073687965820),(1001,98967590600734),(1087,113813011112078),(1088,3383655),(1089,3088671),(1090,9150621011627119288416),(1091,1117024664016519257),(1092,16643981377),(1093,3449209),(1094,3088753),(1096,3088737),(1098,36574286124865180886564896),(1099,13577312602188096741393),(1100,13872496542763753201752),(1102,36574175471427834488602680),(1103,1139547061408850093),(1105,139101174431920),(1106,3023183),(1107,129204361674894),(1108,133603280740522),(1109,114363101986887),(1110,1139543212648267957),(1112,36574175493949131160223792),(1113,309521583996834513706558095408),(1115,8154325639884241059904),(1116,103365502804107),(1117,103914385932352),(1119,14056563116398929428494),(1120,3514721),(1121,1085473625417785504),(1122,1139547607875846313),(1124,1715922041670615066),(1127,8412728729038447321295),(1128,12281905182),(1129,309521584070648513799190675530),(1131,1026944424327389391),(1132,8301989711202151415872),(1133,3449175),(1134,12654610566797003505678),(1136,3383639),(1137,3088727),(1138,36574175493945280184918033),(1139,819735405792378934),(1140,8486321992267675230262),(1141,1139536064883155144),(1142,9150593984536427307062),(1143,255044967790932805512935505942),(1144,9298028306845622304814),(1145,16980418748),(1149,1491118),(1150,106115221569709),(1151,139101174382746),(1152,129204428857510),(1153,129758144315567),(1154,810743601982406702),(1156,139104932954293),(1157,3383631),(1161,27808651554922487624187926),(1162,95663484747822),(1165,1040432130981970062),(1166,8929260079443331440723),(1167,1573038),(1168,614090803520588094463159877662),(1169,4340945744509329376183600873127950),(1170,1089999759597133854),(1173,74962293209726508034556072),(1175,869295345141883022),(1176,103366375415978),(1177,106115154485418),(1179,136354474958935),(1180,37783212016547849459695664),(1181,1135039063399211180),(1182,3383659),(1183,136354476007629),(1185,136351858475181),(1186,1860116945413357610),(1187,3449203),(1188,70730204160228680669446282),(1190,12322906976431257542670),(1191,1661887643309064234),(1192,8634062630277010899082),(1193,3121515),(1195,299615645461891783585207615510),(1196,1661887643308867626),(1199,12416622746),(1200,1697925786780926012),(1204,1135043453391888414),(1205,3416435),(1206,299616552599090951114170499154),(1207,36574286205938771480215602),(1209,9150688575525389566132),(1210,7651115062),(1211,106114818850973),(1213,936862533691826311),(1214,1715930288477519914),(1216,14020088512500852293692),(1218,16242229475),(1219,1058466322848465038),(1220,129207784038539),(1222,37783212016548399215509552),(1223,136354475982937),(1226,1859767),(1228,1117027414004408500),(1229,120960977617043),(1230,103915594293390),(1231,96218677321870),(1232,1103514963975757970),(1234,1085481323139809415),(1235,9335169527061367455961),(1236,1612416766616289350),(1237,9298248997517256466510),(1239,139104597278913),(1241,14020088508102268911676),(1243,13577366650333239574576),(1244,3449191),(1246,74962293209726508034818248),(1249,1116998273120764077),(1250,13872496542762007986201),(1251,6789194545579405934697),(1252,1058442130840731787),(1253,1715930838837313578),(1254,1085491219147604166),(1255,106115020226720),(1256,104576031414278396255133725),(1257,118209714634806),(1258,1117016417008984224),(1260,123709823721632),(1261,139101174317210),(1262,12987016787981636993041),(1263,34155991763778151360233489),(1264,1058466322915647686),(1265,1139544861244612796),(1266,13651153631026661310546),(1271,13356005721448725102666),(1272,16443154602),(1273,299615645461932312132019552281),(1274,12765709902292852490266),(1276,299616249703458678613349761050),(1278,12987052816778924392473),(1282,1139516820946280621),(1283,132506990485680),(1285,114363102478471),(1287,8486466158589753508040),(1289,139104060408001),(1290,130307229155533),(1291,123706736386193),(1292,16980091054),(1293,3914970574576588225931615683215390),(1294,13208413754460270772294),(1295,29319845722928921511723030),(1296,129205234163866),(1298,36574286156395326617550880),(1299,73148092724470731120984203),(1304,1090000317876617386),(1305,36574286124867378299011097),(1307,120409141166237),(1311,6752319075129434103838),(1312,1711498158918238300),(1315,1085463729074946190),(1316,1139544860908757171),(1317,1562792506373488654),(1318,4746653365566915466453483746058440),(1319,123706736386205),(1320,1089971176791556242),(1321,284758853980834210783664201807),(1322,14020088509751939129404),(1328,792729753094414482),(1329,869298094457921712),(1332,129205569691802),(1333,70730278001249820706291850),(1334,599233709292125307270466224332),(1336,100611824230430),(1337,139104932823221),(1339,1089974476131958954),(1340,130306826453197),(1341,1589829498911146026),(1344,106115221553325),(1346,73148314107924214735036621),(1347,1139544861915447469),(1348,1103511116020621519),(1349,34156139337730741036646417),(1353,869298094524833937),(1355,47832447041559),(1357,1801469541252227090),(1360,34760233285634986286137366),(1361,1080994218402029740),(1362,12618090910408166268950),(1363,12618090910408166268998),(1364,13577348635934461657136),(1366,564558995521729838427049132200),(1367,1089988771796639923),(1368,1139544858761240749),(1373,37783211944479808718897181),(1375,133603280724138),(1378,932341891634348177),(1380,8634058125027780444298),(1383,12617859219),(1388,15033876576),(1389,287236849531992826346637746214),(1391,2454451368833296762607008112574506),(1392,9298023808193931911324),(1393,623996741945458426917663637672),(1394,98416425255046),(1396,8412584591307564245134),(1398,1914088672081821738),(1399,32342566145363964701524006),(1400,9298240006267967193242),(1403,1080994218401956017),(1405,13651113095330943262770),(1406,9298240006267967209642),(1407,13577312602188029493265),(1408,1085496717980573866),(1411,68915892971992665942253714),(1413,8412526042313250930856),(1416,103365905604778),(1418,6936786516416486768670),(1419,1860043827621675046),(1420,9335169527061367193780),(1423,864790096045736000),(1424,7084360468456138932288),(1428,9298244509318241452204),(1430,36574286124867380446691360),(1433,8486466149785069477952),(1434,12416622762),(1435,101716571013289),(1436,9335142472474495918250),(1438,7121276478999942758446),(1439,833262149740863630),(1440,1080977166776803345),(1441,9298248963432396005392),(1444,614091105974070521880817033383),(1445,36574175471427282584936465),(1447,76473561182700541968744619),(1450,1490968),(1451,765696608847347846),(1453,100067639132328),(1455,846772947549085830),(1456,16107618416),(1457,5111781311525474403186864887676953),(1458,9298167934925336166493),(1460,279805582297415733729370046486),(1461,7121168354119737008158),(1462,9298276032309361516649),(1463,203543699298603833271004418297796624095009789439967238),(1465,105565398171712),(1466,932341339932188702),(1467,12281757726),(1468,824206565866790942),(1470,9150675058121249792105),(1471,69520060747404500412448832),(1472,1116991675178483832),(1473,7121276479000144109688),(1474,309519165923789311318398599185),(1476,12765628834200420999194),(1478,9298249001915302977622),(1479,15237492543926395592746),(1480,76473450479738995382902939)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0c00d85b30ca1 0x33200dc02305ba 0xa042ea85bb09fa 0x9400d878d019e) (w 0x11fc23d8ad9016a 0x26cc2f3834d08e2 0x1bd436387070a52 0x2d8400b83190002)) (q (w 0x104019868500da 0x540e7828b0386 0x601182dd11f6 0x9400d80430f19) (w 0xc64386847b016a 0xb74090816102c6 0xd34355861f0046 0x1a7c49e852906e6))) (q (q (w 0x179c20084710386 0x1a8437f89b30082 0x540e7828b0002 0x1b45b0803311f6) (w 0xf418c40178d0a 0x2b6423b847f016a 0x26cc1a68471002e 0x1a8449e86ff0a52)) (q (w 0x1b45b080010d3e 0x70c02080330d0a 0x23ec00a81cf0516 0x601182dd0e5a) (w 0x562df85b90171 0x42ee8a711576 0xaac1618142802f 0x8d4152401b855a)))) (q (q (q (w 0xd3429a4023857e 0x40c08a877d13ea 0x15943c385390556 0x1a94348860b136e) (w 0xeec0ac84af0d3e 0x1b43c48771040e 0x50a012c91f0576 0xbbc019c221044a)) (q (w 0xaec012870d02be 0xf6000891f0f06 0xbc400bc2af002d 0x54c00087830066) (w 0xfe396877f0e9a 0xfc0b3801705e5 0x1dfc01e874d02a6 0x7b201ec91f0e5a))) (q (q (w 0xcc02d86ff1482 0x10f42e9870d0dda 0x25a41648143004a 0xa4c1488b630f1a) (w 0x8f43c5803d04f6 0x1dfc3c180010bba 0x247a012c91f0e5a 0x5c153403d92ee)) (q (w 0x9401e874d02a6 0xa9200bc72d0efe 0xab2012c2bb0222 0x78417a403d816e) (w 0x414682910fa6 0x54c3a682bb0282 0x54c3a682bb05e6 0x226201fc91f0282))))) (q (q (q (q (w 0x1e143c684ad1122 0x170c2dc8a71002a 0x5c01f80010bba 0x1dfc48f806d0f12) (w 0x67432440178e5a 0x10542308532807f 0x23f43e94041839e 0xc7448f404381d2)) (q (w 0x124324404780da 0x15e01080b700ab 0xe242fb85b90b5d 0x5fc0c08559060e) (w 0x170c51840598b7e 0x229c0318397069a 0x1b344858059039e 0x16fc10283b10aca))) (q (q (w 0x8643c486850326 0x2dd202dc539123e 0x1640e788a7159e 0x1a140c9805b0ef2) (w 0x2bf202cc91f0432 0x1642ab81cf132a 0x247c10c868502fe 0x15f41fd81aa80b3)) (q (w 0x1b3437e85cf0ba2 0x1b0c49e888b128e 0x1ddc49284fd0a4e 0x1e1c29d87810eda) (w 0x543c6805b8f16 0x1e2202ec78f0b72 0x175429c84fd0ae6 0x238436286eb0a4e)))) (q (q (q (w 0x1e22033c78d0d16 0x17544b484fd02b6 0x9643c6827b0ba6 0x15cc02e878880d7) (w 0x24f429385390bea 0x9ac3c3806b0dd6 0x170c3c289250f16 0x16e43c684350b7e)) (q (w 0x9642e2877b0e5a 0x2514375407984aa 0x13ec28c85d51256 0x9ec3c3878300f2) (w 0x16fc2e18785124a 0x1cb42dc878d086a 0x1e63e985c50ef6 0xe9444082cd0ef1))) (q (q (w 0x17541a2833f0dd6 0x21e3c684fb0a3a 0x194c27383150601 0x2c41ed816d0a0a) (w 0x25a42a0857d0afe 0x14e41ba85f50f1e 0x24f436d852b0a4e 0x21c03586eb1102)) (q (w 0x96412a807903ee 0x1db43bb87d30486 0x70c3ba82d50f02 0x9ac13d8787038e) (w 0x170c3c289250f16 0x10d42df891f039e 0x1dec39685b90f1a 0x225a035c6850b8a)))))) (q (q (q (q (q (w 0x2b141cf870d0752 0xc3c37987790c16 0x13f444e85d5059a 0xd3429c85730f12) (w 0x220449e852b0a4e 0x1e1448089250f0e 0x1dfc0a584b080f3 0x2de43bc8ac5139a)) (q (w 0xea42e2877b061e 0x45c5ba40878aee 0xf5c3be877908de 0x21c20d8aa70732) (w 0x17143bd85bf0f16 0x15dc1d4820100c6 0x21c1ce836a810f 0x14e429386c70cfe))) (q (q (w 0x1e242b985770a9e 0x174c2ea801509fa 0x19c03c869f0dd6 0x12c1008787124a) (w 0x6dc3ba891f1202 0x9bc13d8291037e 0x10d42df85c30f0a 0x1e3439685c50ef6)) (q (w 0x25cc2fa805c80cf 0x1f4c0f181cb03ca 0x1ac036828d0f12 0x170c2df878500ce) (w 0x61428140678386 0x283c118812880d7 0x16bc2dd85bd019a 0xe1c1c083890bee)))) (q (q (q (w 0x7c2ac8303060e 0x43c7868511f6 0xdb4334841e80f3 0x45c47084b90936) (w 0x2cb45ba86eb15b2 0x37c21a81290baa 0xaa43bd823109fa 0x16ec2c485bd019a)) (q (w 0x284c2c8897308e2 0x80402580790bea 0x5fc46281b30f1a 0x1e3c2cd806b162a) (w 0x2d840a082ed05d2 0x4840008773003e 0x1cb413d868511f6 0xa4459b891e80f3))) (q (q (w 0x1f4c15c829a810f 0x19c1538b35010e 0x19e03c85b904d6 0x1cb421a85c50ef5) (w 0x1d3423f877e80f3 0x2a92043c15f142e 0xb143e9408b886a 0x2c6455185ae811b)) (q (w 0xeec44a408f89f2 0x99c58b4091887a 0x24942e8896f0dd6 0x16445b0877309fa) (w 0xaf427c85a30f16 0x8545028b5b003e 0x19c000878f1146 0x1562049c68511f6))))) (q (q (q (q (w 0x2d42448a1314f2 0x1dec26183d707be 0x2b6404987850b82 0x2d843b982810122) (w 0x86c38681210282 0x168c3c585910f1a 0x2d6c00f82bd09f2 0x1e3c4518215140a)) (q (w 0x73c34280670002 0x60a049c72d11f6 0x49403f409588c6 0x1b8430585650246) (w 0x1a1447d801f16c2 0x1704251407f840a 0x160c4c289e3016a 0x8bc2fa853900fe))) (q (q (w 0x4c404a8537098a 0x13e415585f70242 0x8e43c5801f13e2 0x28145ad82bd054e) (w 0x43c788a3042a 0x25e34288fb00ce 0x2b6454585cb1435 0x131403f857f012e)) (q (w 0x4c43c580950a6e 0x8bc11c853908e2 0xa9c2fa85f709f2 0x1e3404989f10556) (w 0x4840a0801f16c2 0x28145ad8205057a 0x228c10d870d042a 0x1a1403380010f1e)))) (q (q (q (w 0x3bc56c407f91f6 0x14e423881cf012e 0x16944848a7309f2 0x8545ad870d00fe) (w 0x228c50282050436 0x2d840a0878f057a 0x23ec0908001003e 0x267200fc0670d0a)) (q (w 0x80a03fc2ad0092 0xc740fe4093833a 0x8e0898022812f 0x7a03fc07f054d) (w 0x23244c040998b72 0xb04046409b88f6 0x1e2c1ef809b0f1e 0x1df42df877b0326))) (q (q (w 0x45c2e282790e9a 0xabc08180b70222 0x1e340338acf055a 0x23600f823b0132) (w 0xa9a04eca19159d 0xf7c04d409f8476 0x16fc3bd878b0137 0x40c08b85c50efa)) (q (w 0x1e3c04f82af055a 0x247c012874d013a 0x1e3400f823b011a 0xfc48f40258132) (w 0xfe00f82bb0226 0x10c03682b915f9 0x19240ce8199123e 0x1e3c04d877d0232))))))) (q (q (q (q (q (q (w 0xabc04c878d00ce 0x16fc3c589950206 0x1d3400f85c50ef6 0xfe01282ad007e) (w 0x286416082c5147d 0xda01fc01f007e 0x1f4c10b8b750042 0xb041628a610406)) (q (w 0x15201bc0251432 0x7c407640438042 0x2bf427e805d0f0e 0x1dc403682b90f12) (w 0x540218203123e 0xfc13c80370f1e 0x26542df87850f16 0x1e3400f80670b86))) (q (q (w 0xab415780250132 0x7ec03d870c806f 0x229a01fc205041a 0xec411140559312) (w 0x1de43868aff062e 0x2dd4102821709fa 0x7f43c2877b00c6 0x1e242e185c50406)) (q (w 0xb140a18193012e 0x9404c878d0f06 0x23601b801f046a 0x1e0c1698b0703f9) (w 0x27600f8235004a 0x14e429d85350f0d 0x1ec38683b1131a 0x2dd43bc803f009a)))) (q (q (q (w 0x24e43c3403f804a 0x1c34578820d0762 0xfc324814f132a 0x5fc04e82bb0eea) (w 0x25a43c7829f055e 0x26411e878b011a 0xdc11a80970f12 0x945ba8779003e)) (q (w 0x50c0f381fc807f 0x7c01b8783007e 0x27629d82e6807f 0x229c3c282050f0e) (w 0x1e2401f891b03f6 0x8d4117878d012e 0x1e2c04689690f1e 0x26400f8037047a))) (q (q (w 0x13f411f8788807f 0x15fc37086b509d2 0x1e1402081eb124a 0x6340c9819f0286) (w 0x1e0c0468969007e 0x1e2c11780990f1a 0xfe00f8037047a 0x247c036898515f9)) (q (w 0x7a046c01f0b86 0x24943c280978b86 0x179c37e86db0afe 0x1e2404687870a76) (w 0x1b415c878f12d2 0x1e2c01f891f1432 0x7c01b822f047a 0x3b201bc2af0132))))) (q (q (q (q (w 0x66c3c2803f89fa 0xae415b87890fa6 0x634157801f00da 0x164c01f408d8b26) (w 0xdc18e8b10807f 0x7a04fc06d123e 0x27c058c0371262 0x1e3427e8789013f)) (q (w 0xdc15340b98132 0x1af41ff81aa8183 0x7a458c40c98a76 0x1e3c45180cb811e) (w 0x1bac37e88990192 0x25bc37086db0c16 0x1ddc3c389250afe 0x1e3403387810eda))) (q (q (w 0xdc454878b0132 0x30411780b1003e 0x32605c809f0f12 0x1b4444580791131) (w 0x81458c85390ac6 0x2643c680671146 0x2c400f80371152 0x1dd405c809f0f12)) (q (w 0x2bf40f485328163 0x261403382f1019f 0x7c01b88a909c6 0x2c43ba80c9013e) (w 0x32603382f08163 0x298410b80590e19 0x1e0c02081430a66 0xdc1558025003e)))) (q (q (q (w 0x184c31f4041923e 0x13a450e853d0032 0xa0c14386b505ce 0x15fc4b786e105c6) (w 0xb5c0208787124a 0x30411780b105c2 0x261405c809f0f12 0x97c3c0876d09c6)) (q (w 0x22a43c580990f1a 0x7c5bb801f006e 0x2544ca85368033 0xaac2c885f70262) (w 0x22a43c5801912d2 0xbcc04c801f006e 0x8d403388a30196 0x1e2c00c8969054e))) (q (q (w 0x7c01b80991152 0x32c53040598abe 0x247c04b89850082 0xaac012855f00b2) (w 0x644b482a7046a 0xdc04c88a90f16 0x298448f4019803e 0x643c4806d008e)) (q (w 0xdc15382ab046a 0x26da00cc01f004a 0x11bc3be4025914a 0x23c02e4037869a) (w 0x73c0e381c30f12 0x170c3c285b90032 0x740e04041803e 0x192402080470402)))))) (q (q (q (q (q (w 0x8d411d814304e6 0x71c00f80670f06 0x9e200ec019039a 0x64c100805780ae) (w 0x7c03387d3008e 0x15a02cc019038e 0x6400f806703f2 0xd341d3877880af)) (q (w 0x24f420f852b062e 0x25e00c81c311c2 0x3f42e980c502b9 0x55c04b861b0dd6) (w 0x1cb43868289086a 0x8040688029043e 0x7c033819d04f2 0x247c0e787870eea))) (q (q (w 0xefc3bc409f8032 0x2ca42bb8adb0b52 0x2cc0c681f50b22 0x44408b82790efa) (w 0x16404f8649016e 0x71c00f80670f06 0x15c00c81cf039a 0x1df202cc91f0552)) (q (w 0x1ac408b896b04da 0x6340ce84e90c92 0x2c600c81cd003e 0x10d42e980970dd5) (w 0x1924014872d0512 0x2c413c80d1016e 0x17427e84f90b22 0xaa402b80590f12)))) (q (q (q (w 0x1dd40e18067003a 0x1e2c3c381cd038e 0x17143bd85b90f1a 0x7c2e18785124a) (w 0x7600c891f039e 0x9e405985910161 0x192405b8111022e 0x6ec28c87d3013e)) (q (w 0x7c03382a900ae 0x6448f81cd038e 0x15e27d878d0f0a 0x149c1d485391379) (w 0x1ac433f86c10732 0x1de416683170d6e 0x6ec28b808500c6 0x8ec0a180410c92))) (q (q (w 0x7427d8057046a 0x17143c2877b124a 0x7c3c185c30b72 0x1e1c0e681c70386) (w 0x1e2c00c891f039e 0x25a4163874c803b 0x1bac17285d302a2 0xa2421a80970cbe)) (q (w 0x1e34102872d124a 0x9c01080290f0a 0x1dec2e185b901a2 0x19c0ce85c504f2) (w 0x73c3c38775003e 0xa74157878b123e 0x25a02bc019003a 0xb9444e865f061e))))) (q (q (q (q (w 0x1d3402381510f12 0x73c3c382c70582 0x8141578019123e 0x1e3421a87750512) (w 0x1df2023c01f0b72 0x266c02cc8e10116 0x18242e984710dd6 0x11c00ac78f002a)) (q (w 0x8043968289086a 0x1dd406882770176 0x192400e82af0f16 0x73c49281cd00ae) (w 0x16e43c68019123e 0x2b8c5944047803e 0x1743c48b49013f 0x64c0fa87d30582))) (q (q (w 0x73c0e381c30f06 0x7c2dc84e30032 0x1e3421a80148163 0x14aa00ac01f0b72) (w 0x238449e808b006e 0x271a01bc0190386 0x1bac07f85d5005e 0x1f4c0a880370c36)) (q (w 0x5416382c10e9a 0x1cb40fb8289086a 0x9e406880bb008e 0x19c2dc878d0162) (w 0x1e1c0e38775003e 0xa8414e82af0f16 0x73402b8649003a 0x6448f81cf124a)))) (q (q (q (w 0x7c2e2877b16ee 0x7a00ac01f0b7e 0x2dac490401d8b7e 0xac4c38779062e) (w 0x5ec0d1877b0236 0xaa42e185c50f0a 0x75411580a102be 0x8140f081f50362)) (q (w 0x7c03382f105e6 0x5403687890032 0x1df2015c099031a 0xc5c23d87790926) (w 0x220437f84eb1302 0xd2c44c86eb0dda 0x1e144c285c50ef6 0x1f4c046819b0f0e))) (q (q (w 0xadc3a6878f12d2 0xabc0f182bb057a 0x63404c878d0056 0x1b43c48019003e) (w 0xae00e878b002a 0x26043be83d70ca9 0x238437f808b083a 0x1e444c86eb0dda)) (q (w 0xaf43c789690e5a 0x1e2400c82af0542 0x34400e878b00da 0x170c3c2801504f2) (w 0x17143bd85b90f1a 0xbe00f80670056 0x46c58c81610369 0x1de41d389870a5e)))))))) (q (q (q (q (q (q (q (w 0x1dc40ea870d00e2 0x640c08215044a 0x34400e806d0f12 0xbc42e1878511fa) (w 0xbcc0a080430206 0x1cb421a8029002a 0xbc15480b70c92 0x1e342e2877b04f2)) (q (w 0x7c033802b0b72 0x285c0438016806f 0x1e3c02e81cf0456 0x1b43c480190386) (w 0x7c2e18785002a 0x1de45b588ee802f 0x285c052877f074a 0x5403687890456))) (q (q (w 0x1bac44c40478282 0x13e449280970b22 0x5c02381cf0f0e 0xa43968435006e) (w 0xbcc05b80430c92 0x1dec01782a905e2 0x34447e87850f1a 0x9e42e185b90b8a)) (q (w 0x7c033801d0056 0x5403687890032 0x71c53484c8802f 0x5403387830286) (w 0x7c00b80190546 0x540368040803b 0x6414e8235047a 0x52015c01f002e)))) (q (q (q (w 0x6400b829d0192 0x22c4718898805f 0xd8c58c877d12d2 0x8f43c582350a5e) (w 0x1cb400e817f03aa 0x1e243b880710ef2 0xbc019870d00da 0xd2c2e187850f06)) (q (w 0x5400c8017053a 0x16e43c685c50ef6 0x1b3201bc02b003e 0x235c2b0830b00b2) (w 0x282c37c85391276 0x1c43bc80370a62 0x192411e878b0546 0x5fc0ea87710476))) (q (q (w 0x1dfc3968995003a 0x170c3c284fd13be 0x1e342e2877b0696 0xcc38681410b72) (w 0xbc102801f0f06 0xa74179806d0f12 0x19c00a8019002e 0x3c45b740378056)) (q (w 0x222c2e785d50b2e 0x159c36c86d10c32 0x1df407988988083 0x2c641b1878f12d2) (w 0x1be41d8852f0ef2 0xdc06a80410752 0x1dfc527874d0e5a 0x5041a584fd13be))))) (q (q (q (q (w 0xbcc3c2878d0ef6 0x1c342e185b90b8a 0x75401782050066 0x740bf81a70056) (w 0xa743c586490026 0x5c11e82350476 0x1e043b687770f06 0x1e2400c801f00ce)) (q (w 0x2dda00bc01500da 0x16fc3c5896900b6 0x7c15482bd0f1e 0x5403687890386) (w 0x6400b81d3009e 0x1743c2401d8b92 0x1e240e185c3011e 0x7240e9801500da))) (q (q (w 0x7c11a823d002e 0x172400e8019053a 0x15da00ac01f11a2 0xb041544017878a) (w 0x764be89808033 0x1cfc006800f0e5d 0x42015c73f0012 0x2154007800d0012)) (q (w 0xbe0e38ace8023 0xde007800902e5 0x10640983531065 0x17d2021c2bd054d) (w 0x13745854047857a 0x16634a858280af 0x16e07280d90e71 0x3400780090f45)))) (q (q (q (w 0x16e02d86ba80bb 0x19e3f2894d0fad 0x192a02ec84500b9 0x214c006800f0012) (w 0x1e616582f280e3 0x52043c2d90029 0xd4c42f408d85be 0x25e1cc8397062e)) (q (w 0x80204cc1851385 0x2cd414d40b1832a 0x2e60e787968167 0x1fa060c05b0ef5) (w 0x183c375407f839a 0x2ce59b80b28193 0x35629389530bcd 0x2a1206bc3a90da5))) (q (q (w 0x86c05740d9860e 0x37650388ea815f 0xfca06fc6390c21 0x1daa05fc58f017e) (w 0x22e2072c7670b26 0x78c16940ed839a 0x1082077c2a9055a 0x267a078c2f905fa)) (q (w 0x21410140f38106 0x1c541d6872281eb 0xb743f640f79682 0x2a5a00fc001003e) (w 0x80207cc41900b6 0xda07dc2170326 0x11dc41e4037801a 0x11dc38c410190ea)))))) (q (q (q (q (q (w 0x41c41e41098e52 0x1c08d410b8eca 0x50c00c410f800a 0x94c374411d801a) (w 0x18611d8060823f 0x34004800f0cc9 0x2400786608247 0x11cc3354009801a)) (q (w 0x11dc41d400f88ea 0xb1458f412590de 0x4ae08c82ac8253 0x436086835708bd) (w 0x4b60c081850455 0x4be0a681490e69 0x2209bc14d0ad5 0x10f440f400990ae))) (q (q (w 0xdc02141498e6e 0x53647981430297 0x12bc0a483ad110d 0x230a0a4c4a9095a) (w 0x13d440e414f8522 0x54640787571022 0x1e8441e818b107d 0x2024420875b1086)) (q (w 0x20bc5c685e882ab 0x22ac20f41579062 0x5761688a9282b7 0x8ac05080a5035d) (w 0xdc1468a6305e6 0x16e44ca889f0a6e 0x28615e88f306c6 0x2aba052c3a913c1)))) (q (q (q (w 0x125425582a90616 0x8d4074416d822a 0x8cc44c885281d3 0x8d40048b810286) (w 0x5e655884f882df 0x15344b982cf150d 0x61c57d4183859e 0x29520c4c87110d2)) (q (w 0x219c431885f0b26 0x15ec43c418b90c2 0x48e3af8122831f 0x33e54081cb019d) (w 0x3a44568b910235 0xaa401b817b009e 0x23cc26981430086 0xe9407b404f857a))) (q (q (w 0x8cc51940f78752 0x20420cac02b1702 0x207439b879d015a 0x3c448e83171032) (w 0x13ca056ca1f083e 0x97c07c40f186fe 0x1ae12a806a81f3 0x24aa0c1c1850305)) (q (w 0x234051419989ba 0x5960c281648147 0x5ea03ac16b00e9 0x54c13040bd817a) (w 0x2460ac809082a7 0xaaa0acc2c702d9 0x20d40aa4095812a 0x5ae0d787a682ab))))) (q (q (q (q (w 0x1ba20b6c28d049d 0x24cc29982a709be 0x205c4d5889882f7 0xc1c535419b9036) (w 0x6864a883f5080e 0x1c9a0d1c1e5006d 0x1c9438b871913f2 0x20ac27a8764834b)) (q (w 0x52a0d5c871107a 0xf541d3414b8dd2 0x4b453141ad874a 0xa3403c412d8596) (w 0x20cc020864c80f3 0x25ac29140419026 0x2a241e941af8d26 0x278c4cc85af097a))) (q (q (w 0x2bdc50941b18912 0xeaa06cc48901b2 0x182c24641b5851a 0xae415b8b808377) (w 0x68c0a18042837b 0x23cc58c80cb0a9a 0x7161d880768383 0x72e41484350e85)) (q (w 0x756246888d1131 0x1f1c2c9853b122a 0x1f343e587cf0f92 0x604102821511e2) (w 0x1bfc056815683b3 0x1a8447086910db6 0x211a056c1490d3e 0x208c42688490082)))) (q (q (q (w 0x25445b280ad0083 0x263c07580810176 0x344031814102ce 0xaec1508279004e) (w 0x24bc02581fd053a 0xbc415781450326 0x97c04685c303b2 0x258444c40ad8522)) (q (w 0x1f1c48a85930a76 0x1f2c3e787c90fa2 0x41c46e41498f9a 0x164c4218aa502af) (w 0x41c45f85ea83b7 0x21e441f853b08f6 0x210a072c0e503b6 0x131c55285270a76))) (q (q (w 0x76c52a887883b7 0x1bb4470893d0dfe 0x13f407285cf0dd6 0x1d9404d883c81cb) (w 0x42e43888750216 0x20e40edc1070135 0x77643388630ec2 0x21bc3b181db1075)) (q (w 0x76c39d41df90d6 0x10d439587470e96 0x42c0ee81df01ca 0x14ec26380d481cb) (w 0x20b44158829104e 0x5206acb8d1062 0xc6c32040e581ca 0x4fc20f84e9020a))))))) (q (q (q (q (q (q (w 0x1b0c31788db1372 0x20343b5852b0d92 0x13f446984c70f62 0x62c29d89ca820b) (w 0x72082c10510ce 0x4144308875098e 0x164c3368980803b 0x217c434886f09fa)) (q (w 0x25f44d9401d803a 0x1d143a0874b098e 0x35400e84350396 0x14ec4e589b2803b) (w 0x41643c887110d6 0xd34082801d0029 0x3944cd846f08e2 0x7ca00ec0a901aa))) (q (q (w 0x1bf44d9847108d2 0x14ec2638527127a 0x21ec439886d10ca 0x3ac05d801d10ee) (w 0xa8413c80d1004e 0x7f403181c3053a 0x5840a48193125e 0x76417882af015a)) (q (w 0x504046825f0b86 0x1eea00ec291034e 0x159c3df830f014a 0x182c045841f15fe) (w 0x226437586f311c2 0x1dc421a84fd01b6 0x164c2e187310f8e 0x1f2c3e787bd0e1e)))) (q (q (q (w 0x85447882250f9a 0x740c0808d040a 0x2b60c98900814b 0x76c3df40d5828a) (w 0x3963e687d10ea2 0xc5c03783b10765 0x124c2e787bb0dd6 0x3942c984fd086a)) (q (w 0x1c3c3e387310ee2 0x1f2c3e787d10f7a 0x5840b180ad0f9a 0x74046898501aa) (w 0xa4405282f1055e 0x65402e401d8b86 0x2b240d640a584f6 0x1bc01480d58336))) (q (q (w 0x2dc0d2813f01d6 0x9e406882a90206 0x263c0fa81cd03ee 0x222c0b782a7002a) (w 0x12b435586a30c5e 0x27442940e5931e 0x8a442e885910ae 0x35204ec22f0286)) (q (w 0x18bc445813f00de 0x3dc25886ab0d46 0x40c05b80eb0052 0x7dc13c80d10552) (w 0x27415381f5039a 0x81407281250212 0x75206ac015131e 0x2124423853b0b26))))) (q (q (q (q (w 0x354428884d1096 0x1c9a06ac205131e 0x21ec439886d170a 0x86c4c780d5109e) (w 0x504102821105da 0x2e34485809681ab 0x6ac1d6869f02aa 0x1040a884ad165a)) (q (w 0x5f411d82a50206 0x18c040807b00fa 0x9ec0a081c700be 0x1a22020c98f0eba) (w 0x1e343a4884101b6 0x10443b884f105e 0x5043ae8167014a 0x164c4314041931e))) (q (q (w 0x2d0c0c384b310ce 0x2440154097965a 0x2df2048c2330012 0x222c2ea8b6d0b26) (w 0x27741dd86a3112a 0x25e04b81090202 0x164c1ef84c712d9 0x212c42488471066)) (q (w 0x25c4288823109a 0x36c23b8a1e812f 0x1e343a4884107be 0x21dc427882f10f6) (w 0x263c020815f012e 0x35453182f104f6 0x2340a2801d0282 0x50c04e88548083)))) (q (q (q (w 0x59c08a82a9012f 0x7410d8211040a 0x2340a282f10082 0x14ec49b8a8a813b) (w 0x21ec439886d0e4e 0x86c04e884f105e 0x5140a082f1040a 0x1c7401b409d811a)) (q (w 0x45415581c70122 0x48a048c27b02ce 0x8cc3d9802b02a6 0x1ec03e817c814b) (w 0x2940e3802f00be 0x2440af828d04f6 0xa9a03dc2ed051a 0x131c4b7822f038e))) (q (q (w 0x21244238593110a 0x174428884d1096 0x1ee146827b00f6 0x4540be807d02cd) (w 0xbc02f82ab0232 0xbb403d8b81038e 0x74020809d051a 0xbe2e1808d028a)) (q (w 0x844020c1cf02f5 0x1ee4c2805f85e2 0x7403d82ed0b35 0x170c017808d028a) (w 0x1bcc10281ba805f 0x14ec21a889905e2 0x1f1c39885930146 0x1f3c3e487d10f7a)))))) (q (q (q (q (q (w 0x9e203dc7cd0f96 0x7d40e6811b016e 0x63a048c2a70552 0x14a429588990a76) (w 0x238449e888b083a 0x13f42b386cd0da2 0x14ec4ac89b6813b 0xea41a6809d10ce)) (q (w 0xa4068897b074e 0x14a41c9819a813b 0x24f4445813f083e 0x1b34368862f11c2) (w 0x1ca206ac48d0db2 0x35429d88210e02 0x1c7c073881681ab 0x34404e80d510ce))) (q (q (w 0x14ec26380c8813b 0x20c441688271132 0x2a6a04ec09d171a 0x1941f180038006) (w 0x251c09f841d0312 0x1b24361862f11b6 0x206c1d3834d0a56 0x1c8c26382430e02)) (q (w 0x1ea4405882b0012 0x34404e886110e2 0x25ea04ec0290026 0x226440c86f301ae) (w 0x217c2c9870109fa 0x21a443788290e42 0x276068809d10d6 0x131c29d894f0919)))) (q (q (q (w 0x1d043a3874b0193 0x20b4064882681ab 0x32606a84351062 0x32441584350e89) (w 0x9e4075809d0396 0x7d40fb8103022e 0x24415382a90386 0xbc40bb8205012e)) (q (w 0x1ec12f80a3002a 0x58400e8141011a 0x207a04bc02f02c6 0x26dc03783a9074a) (w 0xa431786cd027e 0x149c07586c9127a 0x7dc13c8103022e 0xa9c0b682a90386))) (q (q (w 0x8145c081430122 0x14ec42d82f102ee 0x20bc3c6874901b6 0x219439384c70146) (w 0x21dc43d887310da 0x504046807b012e 0xbc0b18161003a 0x17c067822a80f7)) (q (w 0x166a02fc0a305e2 0x1ea04bc0410422 0x58c00e898500be 0x2bf2017c5c3005e) (w 0x1c202fc2b9039e 0x179c381888b1132 0x24015853b086a 0x443cf82330f66))))) (q (q (q (q (w 0x1c615782b70572 0x17c482407b837a 0x261403d82b70572 0x23400e802f0b86) (w 0x27c0cc401d80da 0x2e0c052805c805f 0x854179827b051a 0x17c03d409d8422)) (q (w 0x261410a809d00f7 0x1740528b80813b 0xbdc15c827b0522 0x51404e89cf05ea) (w 0x24459801080bb 0x2dfc4c788f1012e 0x6dc5c182050422 0xbcc17a827b051a))) (q (q (w 0x170c4c2805d0576 0x2340a2801d05c2 0xbcc157898080bb 0x11c437680a30dfe) (w 0x164c21a89d91132 0x1ef43e3873105b6 0x1f343e587cf0fa2 0x7402e89d5011a)) (q (w 0x1e7c21a88b280bb 0x44478802b0012 0x9ec1468b8316fe 0x81417082f3012e) (w 0x85403d8211042a 0x74046898500ba 0x17c03840098b86 0x2cf41138b810b86)))) (q (q (q (w 0xbd417b82b90522 0x740468009139e 0x8744e780568013 0x2433b814f01a6) (w 0x262df808d003a 0xc3c4db86af09d9 0x461d183a70752 0x2200ec1070825)) (q (w 0x11403a40098b8a 0x2394423402b8352 0x57c0b087410e3e 0x14940158526808b) (w 0x1bac440893d09d2 0x25bc2ea88b10b2e 0x10c398822f086a 0x2a0429c81a304f6))) (q (q (w 0x32c263817f03ae 0x3a43e4808f1632 0x1f343e182bd11e6 0xae3e787cb09fa) (w 0x1ef436b8b690f81 0x46c05087ba80af 0x36c0e980bd00ae 0x54398817b0552)) (q (w 0x1c3c0ae82250066 0x261415e87c113be 0x1f1c27e87bd0282 0x60c59e87cf0f96) (w 0x41c4894033840a 0x17dc3df847107be 0x4b42d780db0362 0x98c3a880150e62))))))))) (q (q (q (q (q (q (q (w 0x2454019816102c6 0xac0c18b3d05e2 0x2343de87c70f9a 0x2415e88f304be) (w 0xa440e0402b8b8a 0xac17a81b505e6 0xae2df8009057a 0xa341268131009d)) (q (w 0x50c03c801901d2 0x23cc4c28165029a 0xac2df82bd04ae 0x294c41e402b8012) (w 0xce41588691036 0x2104393838b103d 0x21c2027c1d510da 0x2182019c04f0066))) (q (q (w 0x25ec0198865008a 0x4c42fc853907ca 0x3ac4c7816702b2 0x5e42c8821b040a) (w 0x24cc0e180b7057a 0x64176816d04f2 0x85410881430196 0x2415e88f30056)) (q (w 0x29b453c85f88067 0x58404880d90912 0x9e405b89a10066 0x50c00c816d0b52) (w 0x84410a80cb02f2 0xac15e88f305da 0x68c03940338012 0x228c53182911632)))) (q (q (q (w 0x2415e88f30066 0x10410a80ac8067 0x32a020c2bd0306 0x171401982f5036a) (w 0xac4c28041057a 0x1cf455640338012 0xca020c257043a 0x23cc01580410b7e)) (q (w 0x22a004c009057a 0x170c004402b82ae 0x3ac05b8b5e8013 0xda020c0270067) (w 0x64c0254045838e 0x13e004891e8097 0x15e09781370ee9 0x56a02ec2c30549))) (q (q (w 0x1bac38988e10102 0x289444c83a90776 0x2da427e85930fe2 0x2004403880301b6) (w 0xb643f987350ffa 0x12a44c78009002a 0x16fc0048057009e 0x10f439a405f8b8a)) (q (w 0xaac162811c80e3 0x1d623c868880e7 0x11c41a68a7b13f9 0x1d43fa846908de) (w 0x70c0e787ff098e 0x2ec16382ad0eaa 0x9d40758033016e 0x1fcc02b873501a2))))) (q (q (q (q (w 0x14403940338b8a 0x1fc404180f30bfa 0x73400a80db16d2 0x1d63f987fd0ff6) (w 0x1c4c1d680810fe1 0x6dc5a589f30402 0x1e60c9827904f6 0x6615680191641)) (q (w 0x4443fa84f50ea9 0x1e400c8103022e 0xcc03a879b0476 0x1cd402b85c50fe6) (w 0x1e6a019c0090ffa 0x18616380ed00c2 0x2440180710065 0x17c02780870b7e))) (q (q (w 0xcc04388008067 0x72408e40338012 0x8ec0b9405f80e6 0xab2039c2ab0552) (w 0x1fc203ac1cf0476 0x1e63ff87f51712 0x201202bc00900ad 0xce01980091112)) (q (w 0x1d54218810709e9 0x1ee16c88030fe6 0x3a048c5bf0012 0x2a9c2568605062a) (w 0x10c455280e301c2 0x1e643fe88030fe6 0x230434687ef0ff2 0x201c37189e4801f)))) (q (q (q (w 0x18400783df098e 0x1ff440187f30ffe 0xec004891f05b2 0x8640ff400f8b7e) (w 0x8c26f800d123e 0x74c29989891602 0xcc0048091001e 0x3e2df8985002a)) (q (w 0x3c01dc2d90fe9 0x3e2e280150012 0xee00a80090075 0x164c25681af0d41) (w 0x1ffc403807107be 0x201c23b88030fe6 0x52048c009010e 0x24043806100f6))) (q (q (w 0x1862e2804f0122 0x24603a81cf16ad 0x16fc027800f00c2 0x864025400f8076) (w 0x8640c981fc8077 0x14c0058a268097 0x1860c8807280a7 0x12c37081c315d9)) (q (w 0xf5c58f834d0afa 0x12ac16182bf08d6 0x2aec341875508e2 0x131c48f8061055e) (w 0x1ff401988030ffe 0xd9c51340978012 0x247c04ec0750122 0x164c00780970b8a)))))) (q (q (q (q (q (w 0x201c03880091006 0xaaa038c0870012 0x372029c07300a6 0x145c2bb40738be2) (w 0xfac1b5830d077e 0x1cc234846b0be6 0x2c7c10c803b0f36 0x171404e80870ff6)) (q (w 0x13c39e80610582 0xcc007800900e2 0xce1298a48801f 0x3a01dcb330fe1) (w 0x1ec3fa400f8b7e 0x1e6a027c087002a 0x464038c64905b2 0x17140274073822e))) (q (q (w 0x240388113009f 0x240274071801e 0x1cc00780710222 0x15c2df800f0012) (w 0x80c0db8044801f 0x464513404f8402 0xe1c4d3400b8016 0x30202bc447088a)) (q (w 0xd4c4f7407181f2 0x240a039c6970d8a 0x198a03dc38906fe 0x84049409786a2) (w 0x283c1c08a4c8127 0x1dca04ec3c50aea 0x2c2a02dc05b00e2 0x29da038c297052a)))) (q (q (q (w 0x27e45182bd052a 0x27c14a88f30089 0x11645182bd118a 0x1e204fc4711365) (w 0xe4409c813d1496 0xe6c09d80788143 0x1a2c343867d0d26 0x2861c880a10842)) (q (w 0x114c29083530eea 0x22cc40340a3862e 0x1ffc2e1806b0ffa 0xa3c402880104f6) (w 0x171440287f3086a 0x13c102821f051e 0x229c34287fb0402 0x8041168735123e))) (q (q (w 0x2ac04b40a5923e 0x4342ca80350062 0x1bac07f80fd0a56 0x238430f86c50d26) (w 0x2a84347868b0d0e 0x51c06d83df154a 0x31c1ba86628063 0x149c2ca8065006a)) (q (w 0x4fc07f80fd0a56 0x18bc30f86c50dd6 0x51c347868b11c2 0xc3c138802c806b) (w 0x269401c8035083e 0x1d543cd87f10026 0x40c08a81170e02 0x51c01887f512be))))) (q (q (q (q (w 0x70c0e6821f0e26 0x131c05282030402 0xa3c40285bf1006 0x1e643fc8181030a) (w 0x9ec3ff86850fde 0x36c48f88a70ffa 0x1fec02787750e6a 0xa3c0274013923e)) (q (w 0x1fec0098435100a 0x4e39a8685123e 0x2cca01ac23b0079 0xec438940398b86) (w 0x2b402582171002 0xe641a987ff039e 0xf6342891f0736 0x1e44ca80550269))) (q (q (w 0x1a4c46d84210272 0x1dd401e86790cf6 0x16fc40183df08a6 0xe44342891f0326) (w 0x1ffc1a980a0807b 0xe401e8063114e 0x1fcc1ef84530eea 0x247c0c985bf1006)) (q (w 0x91406f403d8d0a 0x160c2be81690a7a 0x1b144b584ed0a4e 0x108434586870d6a) (w 0x25241d3404f898e 0x1ff4027830f00ab 0x8642e180691002 0x1ffc0e181cd0e26)))) (q (q (q (w 0x229c4cf80fb0402 0x1e643fc8063027a 0x69c3ba82dd011a 0x200c342891f0326) (w 0x149c26b857c809f 0x1d54362896b1176 0x51c015868b0d0e 0x10440287350116)) (q (w 0x1e6c11d82790b72 0x73402a808503ee 0x1dd43f787990386 0xf43f8804f034e) (w 0x1fcc229880307be 0x1a1448f81930b7e 0xd413c402b8ffe 0x3d4079879b0476))) (q (q (w 0x106342891f0326 0x200404e8517002d 0x2014007802b0fee 0x131c18a85b901a2) (w 0x170c11d87fd04f2 0x2140fb87130f36 0x200c3ff80550102 0x1fcc34281930b7e)) (q (w 0x1fc402081cd08a6 0xae187891f007a 0x25ac27385cd0af9 0x1a1c21a80310d6a) (w 0x201421087350d16 0x9e426385b901a2 0x1e6c2e1823b0ffa 0x1fe404080850e26))))))) (q (q (q (q (q (q (w 0xf7c3ba87ef0f32 0x70c34285bf1006 0x247c0e787ff039a 0x160c36e8a1c809f) (w 0x9e42dc822f100a 0x1ff44008029098e 0x1542e18219064e 0xac02782011592)) (q (w 0x1040e681cf0ffe 0x114c1ef803d0fe2 0x247c0c985bf1006 0x2872015c7f30d0a) (w 0xd34400852b0c6e 0x214058833b0432 0x8ec1518175100a 0x170c13c85b90ffa))) (q (q (w 0x70c34281930ff6 0x200201ec91f039a 0x86421a88b711a6 0x1ff41a08805001e) (w 0x11a42e185b9069a 0x45c05d873508de 0x16fc40180290f36 0x1fcc342891f0326)) (q (w 0x1ff2027c02b0fea 0x13c2e1803d098e 0x1a142df8803061e 0x247c0e6802b0fea) (w 0xd3456f8800807b 0xe9c10282190752 0x247c042802712f6 0x122424580ee809f)))) (q (q (q (w 0x45c05d87f708d2 0x9d4027879b001e 0x247c0e681c30302 0x1a142dc88050ffa) (w 0x2c40dc802c809f 0x9e411d8175010a 0x170c3fe84c7009e 0xac3fa8803007a)) (q (w 0x1a140c985bf0ffe 0x682016c91f039a 0x248a01ec23b0546 0x200421a806f0762) (w 0x3ec10c87350e26 0x247c3ba8021004e 0x3443f887f30d0a 0x45c05d8950809f))) (q (q (w 0x194027879a80cb 0xf413c85b9100a 0x73401687f10072 0x1a1448f81930b7e) (w 0x712015c02b0fea 0x18c50e87130d66 0x80c40284c7042e 0x170c2dc87fd03fa)) (q (w 0x10440087f10072 0x200c3ff802b0096 0x1a1448f81930b7e 0x2654299402b8fe6) (w 0x242c36685650a72 0xe438983b10732 0x81410b88010fe2 0x2b4025804100c6))))) (q (q (q (q (w 0x64c01581cf114e 0x1a142e28685123e 0xb616081288057 0x8c089805d163d) (w 0xb601682a68047 0x1fd201cc5c30ff9 0xabc08181190136 0x201c15382ad100a)) (q (w 0xb43f985b90eaa 0x1eba01ec5c50046 0x17143f9404180e6 0x1a5422f404b87be) (w 0x131c1a9804b0b06 0x1443fa85370ffe 0x26143fe81030232 0x200c01e822f0b86))) (q (q (w 0x1a14015891f039a 0x12c02c87ae809f 0x170c3fe84c70eea 0x1714005404b8d0a) (w 0x291c400400b8d0a 0x2c1a6804d13de 0x131c40386e10d8a 0x50c0f581d10ffe)) (q (w 0xf4002806115c2 0x1fec02f81cd0036 0x247c2e187fd0056 0x2dca005c8030d0a) (w 0x1fd4005857f0b26 0x7443ff84c70096 0x201c3aa8ae103d6 0x13c02f801b00c2)))) (q (q (q (w 0x8bc2e187fd000a 0x734401803d0286 0xac3fd8685123e 0x28a002c6850b7e) (w 0x1fcc3ff800b87be 0x6e4c285c5026a 0x1a1448f819f0ffa 0x200c22980050722)) (q (w 0x1ffc00580388097 0x1a1448f8021114e 0x2443ff40399006 0x2dc2e187fd0016) (w 0x17143f980390f36 0x247c2df88030096 0x12a005c0050d0a 0x2c34282790b7e))) (q (q (w 0x8f400d88028017 0x114c2e187fd0016 0x141c88685123e 0x1ffc01288068017) (w 0x14cc58c83b1038a 0x84c0f487131002 0x18c03e820503ce 0x1fcc590820303fa)) (q (w 0x8d411d814302ea 0x1fec13c85c50b72 0x26143fe80050056 0x6e342891f0b86) (w 0x2014017803f1001 0x71c0fa82af0ffe 0x18403a85b9100e 0x8ec08b8019055a)))))) (q (q (q (q (q (w 0x6c0c6819d0f36 0x1fd4002802b1006 0x247c2e187fd0016 0x6e34285bf0d0a) (w 0x9608b807500c9 0x1c4c1d4806f00ed 0x13ec29c821f0ae2 0x287427385271002)) (q (w 0x1a2c33e86b50d8a 0x70c2638435083e 0x9c3fe803b100a 0x1ffc2e185b90126) (w 0x67401088a70e6a 0x200c3f980250f36 0x6c06885bf0b8a 0xe44002800b0fea))) (q (q (w 0x16342891f0eea 0x51c1e284b10fed 0x2e1d48713045a 0x2c1e38aa91001) (w 0x24f421a88c10d9a 0x16e429588050d8e 0x8141a687fd098e 0xe9c2e183a90e6a)) (q (w 0x25ec01381c3038e 0x67407a80850052 0x143f8802b0eea 0x1ffc2e287f31006) (w 0x2e48f86850b7e 0x1fd44dc83c502d5 0x234c3b786c31002 0x10d43fb87550a56)))) (q (q (q (w 0x3c15f84c7069a 0x1843fe85fd100a 0x1dd40fb85c30b72 0x1fcc00287f10d0a) (w 0x247c59081c3100e 0x1724017401b8056 0x170c0e3802b16e6 0x27a010c685123e)) (q (w 0x96029899b055e 0x10842c1831b0005 0x943fa83df021a 0x236c4a386990dfa) (w 0x149c36186c7127a 0x131c01088010a76 0x90c00d85c30ffa 0x1fbc3cc81c31642))) (q (q (w 0x200c3ba82dd0d0a 0x1e6c05487ff0fe6 0x247c0158019100e 0x2dc05d8735006a) (w 0x344005879b15ca 0xe34285c50b7e 0x73c01a80930f35 0xe342891f0006)) (q (w 0x73404182770405 0x1fc4342891f0006 0x9cc01e4003800a 0x1a1401585bf1006) (w 0x7343f880830406 0x3d2005c005123e 0x6611d817504e6 0xabc3fa809b0ea9))))) (q (q (q (q (w 0x201c08181170222 0xab4153819d02e2 0xac00c8279005a 0x17143f980050fe2) (w 0x16fc40185b9100a 0x1a1448f80030016 0x23641f5899a8033 0xc3c02a83a5119e)) (q (w 0x17f43fb834d15de 0x6740fc8171001e 0x50c2638279031a 0x70c0e781c70ffe) (w 0x16fc40288030032 0x1ff400585c50b72 0x143f880030b86 0x1a1448f87fb0056))) (q (q (w 0x107406280c28007 0x1bac30f88e101fa 0x200427e85d50dee 0x257c58f81bf002e) (w 0xc40a387f5022e 0x1e643fc80810e26 0x36c04c827b0fde 0x16e440284350eea)) (q (w 0x4c0fb81c30e6a 0xc13785c50fe6 0x247c0e787ff098e 0x16fc40185c30ffa) (w 0x26a42bb40058d0a 0x200434583a90d6a 0xec4ab841f1246 0x131c002800b8fe2)))) (q (q (q (w 0x247c0e781f70ffe 0x16fc40187fd04f6 0x201421a877501b6 0x4c03187350b72) (w 0x9bc2e185c50fe6 0x1fda002c0030d0a 0x170c0038005001e 0x1a142dc80b3100a)) (q (w 0x2a002c91f0006 0x131c002879b010a 0x2cc0e781f70ffe 0x36c009843500c6) (w 0x1ff43f988051006 0x17142dc85bf04de 0x1a1448f87750b86 0x9ac001873504f6))) (q (q (w 0xab2002c0030d0a 0x140e6804904d6 0x2e3428003123e 0x131c02080110fe1) (w 0x22a4152880300a2 0x1dd4523899d1002 0x8140c6891b0ffa 0x201c011875503fe)) (q (w 0x1a141018269005a 0x734001800b167e 0x32007c91f000a 0x1fec3fa800f166a) (w 0x734001800b167e 0x9a4095891f000a 0x73400186850406 0x36005891f000a)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491069),(1,12886409280),(2,105563183726656),(4,16644579511),(5,105563183767616),(6,105563183472704),(10,30),(14,2170443156859309796560849583915022),(15,2064566),(25,139102986346675),(27,1026919682631098536),(33,139101174382762),(34,76473745659151227567866031),(35,139104597409985),(43,626470808303217832652583919825),(45,14362787863),(51,827014676003959742973000204302),(53,1139542662825058485),(54,1974465),(56,75264044855604722401665196),(61,129207449002159),(63,97868280340619),(67,65),(68,12214476879),(71,626472622208523650349258932396),(74,995407130696958108),(83,16644489336),(87,869298093920854161),(90,14631223386),(92,1139539913039274141),(95,9003105606939358675099),(102,15436529766),(120,128657693171867),(122,932341341542989959),(135,119857237680263),(143,1103507265045233832),(144,1491104),(147,1121502422705234089),(153,1008927823371657360),(165,9335079428127026675880),(186,98416089710726),(187,106115221545133),(203,1139540463198101697),(209,1067478468093370536),(234,36574286196933771584536624),(288,1089974476131958952),(325,15704965226),(396,12215091228),(401,9335133471322622255264),(412,1080994218401956011),(430,1117015867454554317),(436,129207784521903),(480,15235178663),(498,130307833077937),(499,9335115476167445512380),(545,1121521666105204940),(614,15705358563),(636,9335151511563211866284),(682,1135039063399416012),(684,1080994218401956012),(717,129205234172079),(834,1573046),(840,3383643),(874,133603280502931),(1087,113813011112078),(1089,3088671),(1093,3449209),(1105,139101174431920),(1107,129204361674894),(1139,819735405792378934),(1140,8486321992267675230262),(1142,9150593984536427307062),(1145,16980418748),(1149,1491118),(1151,139101174382746),(1157,3383631),(1167,1573038),(1183,136354476007629),(1185,136351858475181),(1199,12416622746),(1210,7651115062),(1218,16242229475),(1228,1117027414004408500),(1235,9335169527061367455961),(1239,139104597278913),(1250,13872496542762007986201),(1252,1058442130840731787),(1256,104576031414278396255133725),(1257,118209714634806),(1261,139101174317210),(1272,16443154602),(1282,1139516820946280621),(1289,139104060408001),(1290,130307229155533),(1296,129205234163866),(1307,120409141166237),(1320,1089971176791556242),(1337,139104932823221),(1339,1089974476131958954),(1349,34156139337730741036646417),(1375,133603280724138),(1383,12617859219),(1388,15033876576),(1396,8412584591307564245134),(1411,68915892971992665942253714),(1416,103365905604778),(1423,864790096045736000),(1434,12416622762),(1436,9335142472474495918250),(1439,833262149740863630),(1447,76473561182700541968744619),(1450,1490968),(1456,16107618416),(1479,15237492543926395592746)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872411 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x2cd4134807f163d 0x2cfc00687ff114e 0x247c00281cd0016 0xc13880030d0a) (w 0x113c50a40038d0a 0x2e59a8a76800b 0x2c42001c0870005 0x360e382b90422)) (q (w 0x3e3ec82dd0ef5 0x23a008c3ad0961 0x16e4004401380d6 0x11c29680428013) (w 0x16ec2c2858b099a 0x6616e8014802f 0x6e2fb89f114ed 0xda010c06d0005))) (q (q (w 0x239a011c1b312be 0x4c404a40258106 0xaf402189db0066 0x1ac0d98298804f) (w 0x7d40e782f100e2 0x14dc27c4029857a 0x2c1c12983c1004e 0xa40218acf1622)) (q (w 0x7c00682bd00da 0x2b3c01240298006 0xf9a012c0f50406 0xae43f83a307ca) (w 0x3c450983810671 0x2ba412982a90056 0x340e784f90402 0x220c09f402b857a)))) (q (q (q (w 0x25d402d8103138a 0x23c2bc85bd0daa 0x1c403587330fd6 0x7dc47382f104f6) (w 0x16440158063010a 0x940e681cf09f2 0xaf43f0806d0052 0x7c00681210282)) (q (w 0xb7416f87b50006 0x2400a82dd0fae 0x61459c40258006 0xae19c85590053) (w 0x28da016c4df0345 0x845b0402f858e 0xce04480248063 0x15a015c02b0aa9))) (q (q (w 0x5c05f4035896a 0x5e15e82a9135e 0xde15e88f30295 0x7a01cc0090005) (w 0xee0018009135e 0x23ea01ec039003d 0x28542ac403f8012 0x1c0878a508083)) (q (w 0x10e1c88024800f 0x2afa023c8e90fc9 0x177401e404b856e 0x2400c87e8809b) (w 0x9c191404f8006 0x240e7836914ee 0x1460e789f0804f 0x12029c2bd004d))))) (q (q (q (q (w 0x29a002c5590606 0x4fc315888b138a 0x18c17a814104f6 0x8427c85910206) (w 0x34038800f0b36 0x16c15e82f111e6 0x245aa80150012 0x162427c400f8b7a)) (q (w 0x3c47f8021057a 0x3e15e800d0b36 0xa8c01b85a3002d 0xaf447980230366) (w 0x5c0078200802f 0xaf4178800d1622 0x1c4403787d6801b 0x12c2d18b4e801f))) (q (q (w 0x87410a8211006e 0x2722006c2bd001a 0xa9c51080490782 0x1c4200bc2bd039e) (w 0x12240b340239516 0x14c00b8175000e 0x73c09882a7159e 0x244d784f91442)) (q (w 0xc8c10d800d057a 0x1e10e8215006e 0xc400c802315b1 0x5c00c88ec802f) (w 0x240998a130a72 0xc8c0a0821b040a 0xaf412982a90b4a 0x85401b8007043a)))) (q (q (q (w 0x2d4007801c802f 0xa2c00a80330632 0x16c0cb80250032 0x2400b8161000a) (w 0x87419181410436 0x1c2d285a900a2 0x160218215006e 0x2c0e780210025)) (q (w 0x141788009008a 0xa2002c2bd001a 0x240068005038e 0x138408f4005807e) (w 0xc00487ea800f 0x16dc002400d8032 0x762de804e802f 0x2662011c5791309))) (q (q (w 0x15e44d340298af2 0x10e2bc8240806f 0x29da022c579011d 0x15e401a40498af2) (w 0x2e2bc800a806b 0xaa00dc5790035 0x15e4013402b8af2 0x4e2bc8012804f)) (q (w 0x129a025c04d0fd9 0x48425b840d06ba 0x166c4a18012809b 0x59c10d82bd1146) (w 0x12dc01088fb0006 0x1f92026c04d0242 0x23ec00a807b13a2 0x12443ed8471004a)))))) (q (q (q (q (w 0x1a7c34887e10886 0x11c425b87dd095a 0x560908141085a 0x54002c0050005) (w 0x49c02140158ea6 0x23ec021c003057a 0x56025801514e6 0x274a002c005003d)) (q (w 0x964451820503aa 0x284c2c880290a72 0x7c01880030076 0x543f58005009a) (w 0xb40244015885a 0xaf45098a73024e 0x13040b08002803f 0x1f84002849d006a))) (q (q (w 0x600a80010fda 0x332014c1410241 0x4c400d402d8012 0x3c0338a21039e) (w 0x1dcc47d8003015e 0xb1c01283910242 0xeb4008869f1216 0xa421680210fce)) (q (w 0x9400087dd002a 0xaa007c7db0096 0x23ec24a80370172 0x843f08443007a) (w 0x3e002800f002a 0xc250801f127d 0x3c0008015007a 0x24002400191f6)))) (q (q (q (w 0xe4018400f8006 0x1c01781668023 0x228c27c821b042a 0x8c0138121140a) (w 0x17040048021057a 0x1e254803f007a 0x13e400982590085 0x84004800b038e)) (q (w 0x65a005c03d057a 0x281400387dd0082 0x170401180270016 0xf400c82bd0002) (w 0x601f80210012 0x1b32003c0170079 0x27c42b381c3171e 0x228c02284f9040a))) (q (q (w 0x2c145804702ee 0x8c016802709fa 0xf415e8021004a 0x2d401980190022) (w 0xfc00680010012 0x600785c1000e 0x4004801d0009 0x6)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h31 h55 h59 h61 h76 h79 h93 h95 h97 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4075,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),Z3323⟩,⟨Z336,Z1404,Z2348,Z3688⟩,⟨Z591,(R u34 (R Z1729 u2 2) 34),Z2654,Z3875⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4113,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1222,(R (R Z2196 u47 47) u59 59),Z3445⟩,⟨Z387,(R u93 Z1481 93),Z2375,Z3759⟩,⟨Z678,Z1789,Z2700,Z3913⟩,⟨Z962,(R Z2006 u111 111),Z2997,Z3997⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4131,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1285,Z2250,Z3505⟩,⟨(R u65 Z452 65),(R u93 Z1533 93),(R (R Z2485 u111 111) u128 128),Z3803⟩,⟨Z777,(R u98 Z1829 98),Z2762,(R Z3934 u76 76)⟩,⟨Z1021,Z2042,(R u127 (R u123 Z3061 123) 127),Z4025⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4154,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u31 Z1342 31),Z2309,Z3620⟩,⟨Z525,Z1606,(R u98 (R u82 Z2587 82) 98),Z3839⟩,⟨Z819,Z1886,(R (R Z2880 u55 55) u64 64),Z3955⟩,⟨(R u82 Z1103 82),Z2077,Z3196,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1198,(R u98 Z2151 98),Z3333⟩,⟨Z353,Z1413,Z2358,Z3719⟩,⟨Z625,(R u98 Z1740 98),Z2665,Z3879⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),(R u123 Z2942 123),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4119,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1228,(R u123 Z2210 123),Z3460⟩,⟨Z406,(R (R (R u93 Z1496 93) u95 95) u125 125),Z2435,Z3763⟩,⟨Z691,Z1799,(R (R Z2724 u55 55) u61 61),Z3917⟩,⟨(R u18 Z971 18),Z2011,Z3010,Z4009⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4136,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1306 18),Z2257,Z3528⟩,⟨Z471,Z1538,Z2511,Z3809⟩,⟨Z784,(R u98 Z1840 98),Z2782,(R Z3938 u76 76)⟩,⟨(R u93 Z1057 93),Z2051,Z3071,Z4029⟩⟩,⟨⟨⟨Z305,Z4158,Z305,Z305⟩,Z1369,(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨(R (R Z559 u76 76) u79 79),Z1644,(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1900 u97 97),Z2897,Z3959⟩,⟨(R u82 Z1115 82),Z2096,(R (R Z3200 u61 61) u64 64),Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4104,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1210,(R u98 Z2158 98),Z3342⟩,⟨Z365,Z1425,Z2363,Z3733⟩,⟨(R u93 Z650 93),Z1751,Z2679,Z3901⟩,⟨Z938,Z1958,Z2965,Z3981⟩⟩,⟨⟨⟨Z146,Z4123,Z146,Z146⟩,Z1251,Z2229,Z3488⟩,⟨(R u1 Z426 1),Z1519,(R (R Z2460 u47 47) u64 64),Z3786⟩,⟨Z701,(R u34 Z1810 34),(R (R Z2747 u119 119) u125 125),(R Z3922 u76 76)⟩,⟨(R u82 Z997 82),Z2021,Z3017,Z4015⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4140,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1322 82),(R Z2275 u76 76),Z3553⟩,⟨Z512,Z1542,(R Z2539 u97 97),Z3828⟩,⟨Z789,Z1860,Z2794,Z3943⟩,⟨Z1065,Z2057,(R (R Z3093 u59 59) u64 64),Z4033⟩⟩,⟨⟨⟨Z310,Z4162,Z310,Z310⟩,(R u123 Z1377 123),Z2329,Z3661⟩,⟨Z573,(R (R Z1654 u95 95) u128 128),(R u123 Z2629 123),Z3861⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128),(R Z3963 u79 79)⟩,⟨(R u31 Z1140 31),Z2109,Z3223,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4109,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1215,Z2170,Z3399⟩,⟨Z374,(R Z1444 u76 76),Z2368,Z3739⟩,⟨(R u93 Z664 93),Z1765,Z2695,Z3908⟩,⟨Z951,(R (R Z1983 u47 47) u55 55),Z2972,Z3987⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4127,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R u93 Z1268 93),Z2239,Z3495⟩,⟨(R u65 Z446 65),(R u93 Z1528 93),Z2476,Z3794⟩,⟨(R u31 Z736 31),Z1824,Z2753,(R Z3929 u76 76)⟩,⟨(R u82 Z1008 82),Z2030,(R u127 (R u123 Z3051 123) 127),Z4020⟩⟩,⟨⟨⟨Z262,Z4148,Z262,Z262⟩,(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3602⟩,⟨Z518,(R u63 (R u31 Z1563 31) 63),(R u34 (R u18 Z2561 18) 34),Z3832⟩,⟨Z795,Z1874,Z2802,Z3950⟩,⟨(R u18 Z1077 18),Z2065,(R u123 Z3106 123),Z4039⟩⟩,⟨⟨⟨Z326,Z4166,Z326,Z326⟩,(R Z1388 u95 95),Z2333,Z3682⟩,⟨Z586,(R u34 (R u1 Z1663 1) 34),(R Z2643 u119 119),Z3866⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1916 34),Z2912,(R Z3969 u79 79)⟩,⟨Z1167,Z2117,(R (R Z3227 u125 125) u128 128),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4076,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2137 34),Z3325⟩,⟨Z342,Z1407,Z2349,Z3706⟩,⟨Z618,(R u98 Z1735 98),Z2655,Z3876⟩,⟨(R u82 Z909 82),(R u98 Z1938 98),(R (R Z2938 u59 59) u61 61),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4115,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1223,(R u123 Z2199 123),Z3446⟩,⟨Z388,(R u93 Z1490 93),Z2377,Z3760⟩,⟨Z681,Z1790,Z2706,Z3914⟩,⟨Z966,(R (R Z2008 u111 111) u119 119),Z2998,Z4000⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4132,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1288,Z2252,Z3517⟩,⟨Z455,(R u93 Z1534 93),(R (R Z2486 u111 111) u128 128),Z3805⟩,⟨Z778,(R u98 Z1836 98),Z2767,(R Z3935 u76 76)⟩,⟨Z1023,Z2043,(R u127 (R u123 Z3062 123) 127),Z4026⟩⟩,⟨⟨⟨Z300,Z4155,Z300,Z300⟩,Z1344,Z2311,Z3632⟩,⟨Z530,(R u31 Z1611 31),Z2594,Z3840⟩,⟨Z823,Z1892,(R (R Z2881 u55 55) u64 64),Z3956⟩,⟨(R u82 Z1107 82),Z2080,Z3197,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4095,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1201,(R u98 Z2152 98),Z3335⟩,⟨Z356,Z1414,Z2359,Z3721⟩,⟨Z627,(R u98 Z1742 98),Z2666,Z3881⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1949 98),(R u123 Z2953 123),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1231,(R Z2218 u111 111),Z3463⟩,⟨(R u1 Z414 1),(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3764⟩,⟨Z694,(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),(R Z3918 u76 76)⟩,⟨(R u18 Z981 18),Z2018,Z3012,Z4010⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4137,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1308 18),Z2261,Z3534⟩,⟨Z472,Z1539,Z2525,Z3823⟩,⟨Z785,(R u98 Z1841 98),Z2783,(R Z3939 u76 76)⟩,⟨(R u93 Z1058 93),Z2053,Z3085,Z4030⟩⟩,⟨⟨⟨Z307,Z4159,Z307,Z307⟩,(R u123 Z1371 123),(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨(R (R Z560 u76 76) u79 79),Z1646,(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1901 u97 97),Z2898,Z3960⟩,⟨(R u82 Z1120 82),Z2097,(R (R Z3201 u61 61) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨Z88,Z4105,Z88,Z88⟩,Z1212,(R u98 Z2160 98),Z3343⟩,⟨Z366,Z1427,Z2364,Z3735⟩,⟨(R u93 Z652 93),Z1752,Z2680,Z3903⟩,⟨Z948,Z1971,Z2966,Z3982⟩⟩,⟨⟨⟨Z158,Z4124,Z158,Z158⟩,(R Z1256 u29 29),Z2230,Z3489⟩,⟨(R u65 Z437 65),Z1520,(R Z2461 u64 64),Z3787⟩,⟨Z718,(R u34 Z1811 34),(R (R Z2748 u119 119) u125 125),(R Z3923 u76 76)⟩,⟨(R u82 Z998 82),Z2025,(R u127 (R u123 Z3045 123) 127),Z4016⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4142,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1323 82),Z2276,Z3559⟩,⟨Z513,Z1552,(R u34 (R u18 Z2551 18) 34),Z3829⟩,⟨Z790,Z1866,Z2795,Z3944⟩,⟨(R u93 Z1069 93),Z2060,(R (R Z3094 u59 59) u64 64),Z4035⟩⟩,⟨⟨⟨Z315,Z4163,Z315,Z315⟩,(R u123 Z1382 123),Z2330,Z3670⟩,⟨Z574,(R (R Z1655 u95 95) u128 128),Z2630,Z3862⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),(R (R Z2907 u119 119) u128 128),(R Z3964 u79 79)⟩,⟨(R Z1152 u55 55),(R Z2112 u97 97),(R (R Z3224 u125 125) u128 128),Z4068⟩⟩⟩,⟨⟨⟨⟨Z113,Z4110,Z113,Z113⟩,Z1216,(R (R Z2191 u47 47) u59 59),Z3432⟩,⟨Z375,(R Z1446 u76 76),Z2369,Z3741⟩,⟨(R Z666 u79 79),Z1766,Z2696,Z3909⟩,⟨Z952,(R (R Z1984 u47 47) u55 55),Z2977,Z3988⟩⟩,⟨⟨⟨Z194,Z4128,Z194,Z194⟩,(R u93 Z1273 93),Z2241,Z3496⟩,⟨(R u65 Z447 65),(R u93 Z1529 93),Z2479,Z3799⟩,⟨(R u31 Z738 31),(R u98 Z1826 98),Z2755,(R Z3930 u76 76)⟩,⟨(R u82 Z1009 82),Z2031,(R u127 (R u123 Z3055 123) 127),Z4022⟩⟩,⟨⟨⟨Z287,Z4150,Z287,Z287⟩,(R u82 Z1332 82),(R (R Z2299 u47 47) u61 61),Z3603⟩,⟨Z519,(R u63 (R u31 Z1571 31) 63),(R u98 (R u82 Z2577 82) 98),Z3833⟩,⟨Z796,Z1875,Z2804,Z3951⟩,⟨(R u18 Z1082 18),Z2067,(R Z3123 u128 128),Z4040⟩⟩,⟨⟨⟨Z329,Z4167,Z329,Z329⟩,Z1394,Z2339,Z3683⟩,⟨Z587,(R u34 (R u1 Z1666 1) 34),Z2647,Z3868⟩,⟨(R u82 Z901 82),Z1929,Z2920,(R Z3970 u79 79)⟩,⟨(R Z1176 u95 95),(R u34 Z2119 34),Z3317,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4077,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1182,(R u98 Z2145 98),Z3327⟩,⟨Z345,Z1410,Z2356,Z3716⟩,⟨Z620,(R u98 Z1736 98),Z2656,Z3877⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),(R u123 Z2940 123),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4117,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1225,(R u123 Z2204 123),Z3456⟩,⟨Z399,(R (R u93 Z1494 93) u95 95),Z2380,Z3761⟩,⟨Z687,Z1791,(R (R Z2721 u55 55) u61 61),Z3915⟩,⟨Z967,(R (R Z2009 u111 111) u119 119),Z3004,Z4006⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4134,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1297 18),Z2254,Z3524⟩,⟨Z459,(R u93 Z1535 93),Z2488,Z3806⟩,⟨Z781,(R u98 Z1837 98),Z2768,(R Z3936 u76 76)⟩,⟨(R Z1044 u29 29),Z2045,(R u127 (R u123 Z3063 123) 127),Z4027⟩⟩,⟨⟨⟨Z302,Z4156,Z302,Z302⟩,(R u31 Z1346 31),Z2320,Z3633⟩,⟨Z531,(R Z1632 u64 64),Z2597,Z3841⟩,⟨(R (R Z824 u76 76) u79 79),Z1894,(R (R Z2883 u55 55) u64 64),Z3957⟩,⟨(R u82 Z1109 82),Z2089,(R (R Z3198 u61 61) u64 64),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4101,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1202,(R u98 Z2154 98),Z3339⟩,⟨Z357,Z1421,Z2361,Z3722⟩,⟨Z633,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2671,(R Z3897 u79 79)⟩,⟨Z917,(R u98 Z1950 98),(R u123 Z2954 123),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z139,Z4121,Z139,Z139⟩,Z1234,Z2223,Z3464⟩,⟨(R u1 Z417 1),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3774⟩,⟨Z695,(R u34 Z1802 34),Z2733,(R (R Z3919 u76 76) u79 79)⟩,⟨(R u18 Z983 18),Z2019,Z3013,Z4012⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4138,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1316 82),Z2266,Z3543⟩,⟨(R (R Z507 u66 66) u76 76),Z1540,(R Z2537 u97 97),Z3826⟩,⟨Z787,Z1852,Z2788,(R Z3940 u79 79)⟩,⟨(R u93 Z1063 93),Z2054,Z3086,Z4031⟩⟩,⟨⟨⟨Z308,Z4160,Z308,Z308⟩,Z1375,(R Z2327 u125 125),Z3644⟩,⟨(R (R Z561 u76 76) u79 79),Z1649,(R (R Z2620 u55 55) u59 59),Z3859⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1903 u97 97),Z2901,(R Z3961 u79 79)⟩,⟨Z1126,Z2102,Z3220,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4107,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1213,(R u98 Z2163 98),Z3384⟩,⟨Z369,Z1433,Z2365,Z3737⟩,⟨(R u93 Z654 93),Z1754,Z2691,Z3906⟩,⟨Z949,(R (R Z1979 u47 47) u55 55),Z2968,Z3983⟩⟩,⟨⟨⟨Z159,Z4125,Z159,Z159⟩,(R u93 Z1262 93),Z2233,Z3491⟩,⟨(R u65 Z440 65),(R Z1521 u29 29),Z2472,Z3789⟩,⟨Z720,(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125),(R Z3925 u76 76)⟩,⟨(R u82 Z1000 82),Z2027,(R u127 (R u123 Z3049 123) 127),Z4017⟩⟩,⟨⟨⟨Z249,Z4144,Z249,Z249⟩,(R u82 Z1325 82),Z2281,Z3560⟩,⟨Z516,(R u63 (R u31 Z1560 31) 63),(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨Z792,Z1868,Z2800,Z3946⟩,⟨Z1072,Z2063,(R (R Z3096 u59 59) u64 64),Z4036⟩⟩,⟨⟨⟨Z318,Z4164,Z318,Z318⟩,(R u123 Z1383 123),Z2331,Z3675⟩,⟨Z580,(R (R Z1656 u95 95) u128 128),(R u123 Z2635 123),Z3863⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1911 34),(R (R Z2909 u119 119) u128 128),(R Z3966 u79 79)⟩,⟨Z1156,(R Z2114 u97 97),(R (R Z3225 u125 125) u128 128),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4111,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1217,(R (R Z2193 u47 47) u59 59),Z3437⟩,⟨Z377,(R u93 Z1478 93),Z2371,Z3756⟩,⟨Z671,Z1768,Z2697,Z3911⟩,⟨Z960,Z1988,Z2978,Z3993⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4129,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u93 Z1274 93),Z2242,Z3498⟩,⟨(R u65 Z449 65),(R u93 Z1530 93),(R (R Z2482 u111 111) u128 128),Z3800⟩,⟨(R u31 Z741 31),(R u98 Z1827 98),Z2757,(R Z3931 u76 76)⟩,⟨(R u82 Z1010 82),Z2039,(R u127 (R u123 Z3056 123) 127),Z4023⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4152,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1337,(R (R Z2300 u47 47) u61 61),Z3613⟩,⟨Z521,(R u63 (R u31 Z1572 31) 63),(R u98 (R u82 Z2583 82) 98),Z3835⟩,⟨Z797,Z1877,Z2805,Z3952⟩,⟨(R u18 Z1087 18),Z2074,Z3177,Z4041⟩⟩,⟨⟨Z332,Z1397,Z2343,Z3684⟩,⟨Z588,(R u34 (R u1 Z1668 1) 34),Z2652,Z3873⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),(R (R Z2933 u59 59) u61 61),(R Z3971 u79 79)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2126 34),Z3318,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,(R u98 Z2148 98),Z3328⟩,⟨(R Z348 u79 79),Z1412,Z2357,Z3718⟩,⟨Z622,(R u98 Z1739 98),Z2664,Z3878⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),(R u123 Z2941 123),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4118,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1226,(R u123 Z2206 123),Z3458⟩,⟨Z402,(R (R (R u93 Z1495 93) u95 95) u125 125),Z2381,Z3762⟩,⟨Z690,(R Z1796 u97 97),(R (R Z2722 u55 55) u61 61),Z3916⟩,⟨Z970,(R (R Z2010 u111 111) u119 119),Z3007,Z4008⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4135,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1299 18),Z2255,Z3525⟩,⟨Z460,(R u93 Z1536 93),Z2499,Z3808⟩,⟨Z782,(R u98 Z1839 98),Z2781,(R Z3937 u76 76)⟩,⟨(R u93 Z1051 93),Z2047,(R u123 Z3068 123),Z4028⟩⟩,⟨⟨⟨Z304,Z4157,Z304,Z304⟩,(R u31 Z1352 31),(R (R Z2323 u111 111) u125 125),Z3637⟩,⟨Z554,Z1643,(R (R Z2615 u55 55) u59 59),Z3848⟩,⟨(R (R Z825 u76 76) u79 79),Z1898,(R (R Z2884 u55 55) u64 64),Z3958⟩,⟨(R u82 Z1113 82),Z2094,(R (R Z3199 u61 61) u64 64),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4103,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1203,(R u98 Z2157 98),Z3341⟩,⟨Z359,Z1424,Z2362,Z3724⟩,⟨(R Z644 u29 29),Z1746,Z2678,Z3900⟩,⟨Z925,Z1955,(R Z2963 u125 125),(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z141,Z4122,Z141,Z141⟩,Z1235,Z2227,Z3467⟩,⟨(R u1 Z421 1),Z1500,(R (R Z2459 u47 47) u64 64),Z3784⟩,⟨Z697,(R u34 Z1803 34),Z2736,(R Z3921 u76 76)⟩,⟨(R u18 Z985 18),Z2020,Z3015,Z4014⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4139,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1319 82),(R Z2273 u76 76),Z3546⟩,⟨(R (R Z509 u66 66) u76 76),Z1541,(R Z2538 u97 97),Z3827⟩,⟨Z788,Z1855,Z2793,Z3942⟩,⟨(R u93 Z1064 93),Z2056,(R (R Z3092 u59 59) u64 64),Z4032⟩⟩,⟨⟨⟨Z309,Z4161,Z309,Z309⟩,(R u123 Z1376 123),(R (R Z2328 u111 111) u125 125),Z3652⟩,⟨(R (R Z563 u76 76) u79 79),(R Z1653 u95 95),(R u123 Z2628 123),Z3860⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z2904,(R Z3962 u79 79)⟩,⟨Z1129,Z2103,Z3222,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4108,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1214,Z2166,Z3397⟩,⟨Z372,Z1438,Z2367,Z3738⟩,⟨(R u93 Z663 93),Z1763,Z2692,Z3907⟩,⟨Z950,(R (R Z1982 u47 47) u55 55),Z2969,Z3984⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4126,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u93 Z1267 93),Z2236,Z3493⟩,⟨(R u65 Z443 65),(R u93 Z1527 93),Z2474,Z3791⟩,⟨Z722,(R u34 Z1815 34),(R (R Z2752 u119 119) u125 125),(R Z3928 u76 76)⟩,⟨(R u82 Z1007 82),Z2028,(R u127 (R u123 Z3050 123) 127),Z4019⟩⟩,⟨⟨⟨Z261,Z4146,Z261,Z261⟩,(R u82 Z1328 82),Z2294,Z3601⟩,⟨Z517,(R u63 (R u31 Z1562 31) 63),(R u34 (R u18 Z2560 18) 34),Z3831⟩,⟨Z794,Z1872,Z2801,Z3949⟩,⟨Z1076,Z2064,(R u123 Z3100 123),Z4038⟩⟩,⟨⟨⟨Z320,Z4165,Z320,Z320⟩,(R u123 Z1387 123),Z2332,Z3680⟩,⟨Z581,(R (R Z1657 u95 95) u128 128),Z2636,Z3864⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1912 34),(R (R Z2910 u119 119) u128 128),(R Z3967 u79 79)⟩,⟨Z1158,(R Z2115 u97 97),(R (R Z3226 u125 125) u128 128),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4112,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1218,(R (R Z2195 u47 47) u59 59),Z3439⟩,⟨Z379,(R u93 Z1479 93),Z2374,Z3758⟩,⟨Z676,Z1779,Z2699,Z3912⟩,⟨Z961,(R (R Z2005 u111 111) u119 119),Z2989,Z3996⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4130,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u93 Z1280 93),Z2243,Z3500⟩,⟨(R u65 Z450 65),(R u93 Z1532 93),(R (R Z2484 u111 111) u128 128),Z3801⟩,⟨(R Z746 u47 47),(R u98 Z1828 98),Z2761,(R Z3933 u76 76)⟩,⟨(R u82 Z1011 82),Z2040,(R u127 (R u123 Z3057 123) 127),Z4024⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4153,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1341,(R (R Z2302 u47 47) u61 61),Z3614⟩,⟨Z522,(R u63 (R u31 Z1573 31) 63),(R u98 (R u82 Z2586 82) 98),Z3837⟩,⟨Z817,Z1880,Z2859,Z3954⟩,⟨Z1100,Z2076,Z3195,Z4042⟩⟩,⟨⟨Z333,Z1402,Z2345,Z3686⟩,⟨Z590,(R u34 (R u1 Z1669 1) 34),Z2653,Z3874⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R (R Z2934 u59 59) u61 61),(R Z3972 u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2128 34),Z3319,Z4074⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
