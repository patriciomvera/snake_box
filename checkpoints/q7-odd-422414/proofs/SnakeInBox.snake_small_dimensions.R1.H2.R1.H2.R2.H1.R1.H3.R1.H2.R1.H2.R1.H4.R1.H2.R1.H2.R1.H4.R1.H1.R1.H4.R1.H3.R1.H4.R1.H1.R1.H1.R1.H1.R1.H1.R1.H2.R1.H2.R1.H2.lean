import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2456483 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 131955757547606) (lf 141838208024582) (lf 141838208024582)) (lf 12685058197) (lf 119311441649815) (lf 13872528070709319761976)) (node (lf 954862087519248530) (lf 846779546229620890) (lf 139103053766861) (lf 3326247)) (node (lf 14966546575) (lf 127008023060679) (lf 66528037642281) (lf 3457383)) (node (lf 12684992683) (lf 8781650092566125297862) (lf 1958123) (lf 102264782405656))) (node (node (node (lf 13356032135) (lf 133056611369066) (lf 13356032135) (lf 13356032135)) (lf 101167352135846) (lf 5973385241) (lf 14020102025498824769596)) (node (lf 14429642899) (lf 68723570810909) (lf 6376054863) (lf 3522875)) (node (lf 1324114368224616454) (lf 15638012103) (lf 59930565173323) (lf 3457393)) (node (lf 16040386703) (lf 131955422773448) (lf 1085498367919390896) (lf 119857237147676))) (node (node (lf 11476787339) (lf 94298575369917379513745432) (lf 1794139) (lf 8658067577)) (node (lf 50029725442059) (lf 139100905906333) (lf 194620672491619) (lf 3244363)) (node (lf 7046832169) (lf 120410282221707) (lf 1071985919098699946) (lf 3449251)) (node (lf 132504104607917) (lf 133605361344659) (lf 1099011914909499570) (lf 136351656640566))) (node (node (lf 3422740499) (lf 7084382990303170461848) (lf 990912328639266970) (lf 3326211)) (node (lf 14698373275) (lf 12953526449) (lf 131407277777095) (lf 3440987)) (node (lf 1342130966025822218) (lf 14027432139) (lf 139104127639725) (lf 1245208)) (node (lf 837769598330101906) (lf 16443449557) (lf 139104664576213) (lf 128655746220096)))) (node (node (node (node (lf 9799024774) (lf 126458467762266) (lf 9799024774) (lf 9799024774)) (lf 1499191) (lf 8191327264458147414166) (lf 136905574121688)) (node (lf 47832447000599) (lf 102816283967642) (lf 1135028616763703500) (lf 3211569)) (node (lf 1581209) (lf 127008023044231) (lf 136905372803303) (lf 3342697)) (node (lf 15906250925) (lf 8781650092566125265038) (lf 1974385) (lf 119856968712216))) (node (node (node (lf 109962438189190) (lf 136355548954736) (lf 109962438189190) (lf 109962438189190)) (lf 1515577) (lf 103972048106303450790821912) (lf 139104664395965)) (node (lf 14429905047) (lf 106115557187741) (lf 14967038159) (lf 3440961)) (node (lf 100616656707719) (lf 14027399305) (lf 1630362445917470762) (lf 3391859)) (node (lf 130853696225422) (lf 63227623530515) (lf 64329148555347) (lf 133051376877596))) (node (node (lf 13624500363) (lf 106115288719529) (lf 12765570287955624935450) (lf 8658034801)) (node (lf 10404224881745549475850) (lf 4362592315) (lf 16242229475) (lf 3457359)) (node (lf 11342766217) (lf 129207314768011) (lf 62129722712109) (lf 3219847)) (node (lf 63225878454323) (lf 1089990970819895442) (lf 66528306159701) (lf 117660227125306))) (node (node (lf 12013707411) (lf 1531963) (lf 6241869901) (lf 3514795)) (node (lf 1286173) (lf 1745097) (lf 1071984270166999238) (lf 3375457)) (node (lf 129205167038635) (lf 15906513101) (lf 132507057627309) (lf 1572928)) (node (lf 4094074931) (lf 1761367) (lf 136905641074869) (lf 138551351017536)))) (node (node (node (node (lf 2617434119) (lf 136354072559706) (lf 2617434119) (lf 2617434119)) (lf 11437260579666835947542) (lf 999917328870719638) (lf 136904768684216)) (node (lf 100615582834835) (lf 35738222026781) (lf 1135028616360984732) (lf 3309875)) (node (lf 1417385) (lf 1035945575462789254) (lf 136904835915945) (lf 3506539)) (node (lf 11879669927) (lf 5436465225) (lf 13577380161132188991536) (lf 133051108442136))) (node (node (node (lf 2885804043) (lf 138555109113976) (lf 2885804043) (lf 2885804043)) (lf 35737953558569) (lf 119311441666201) (lf 139104597278908)) (node (lf 12416393367) (lf 103916399599773) (lf 12987084340327049003088) (lf 3178821)) (node (lf 15503515783) (lf 1663051) (lf 131407546245323) (lf 3539315)) (node (lf 62126769446953) (lf 12470512451469814947858) (lf 1666395090623021106) (lf 105565330604086))) (node (node (lf 1171471) (lf 136901614297257) (lf 121510733439179) (lf 8657969217)) (node (lf 14698127515) (lf 35738222010417) (lf 56631493189671) (lf 3408215)) (node (lf 12416524425) (lf 1053962173398212746) (lf 68727060930605) (lf 3473789)) (node (lf 100617462112403) (lf 6241853525) (lf 68727597867093) (lf 131953878499386))) (node (node (lf 14161207443) (lf 11584834534455804051498) (lf 68725718605901) (lf 3244315)) (node (lf 8117414155484147122316) (lf 47834058006599) (lf 1071983720075411622) (lf 3490145)) (node (lf 129205167022219) (lf 1695823) (lf 1135037413930401964) (lf 1884262)) (node (lf 7852236853) (lf 12617996333166656897094) (lf 1135043461982617780) (lf 128656685744206)))) (node (node (node (node (lf 11208351879) (lf 133056342933606) (lf 11208351879) (lf 11208351879)) (lf 101717107957911) (lf 8120901719) (lf 68727329366077)) (node (lf 100615582834823) (lf 35738221977629) (lf 778327) (lf 3277113)) (node (lf 1368103) (lf 5973352521) (lf 1080992019110232232) (lf 3342701)) (node (lf 16040468647) (lf 132505178595533) (lf 132507057856689) (lf 102265050841116))) (node (node (lf 5033517067) (lf 35737953542169) (lf 977398781112287384) (lf 778303)) (node (lf 119309428007049) (lf 139101174472885) (lf 1585337443887546448) (lf 3293509)) (node (lf 3288670247) (lf 58829174300683) (lf 1071986469458690250) (lf 3252619)) (node (lf 16174686381) (lf 133604958691475) (lf 133605898215603) (lf 126456051843126))) (node (node (lf 1171591) (lf 136901614280857) (lf 122610245066907) (lf 3195139)) (node (lf 12550627475) (lf 11806492703664705568816) (lf 1612345298024710182) (lf 3539287)) (node (lf 1400875) (lf 7315497035) (lf 139104396091627) (lf 3441023)) (node (lf 102816619585683) (lf 14832804051) (lf 13724936103172250435636) (lf 113262583201856))) (node (node (lf 7748434236364146507923) (lf 103916399648939) (lf 8389369933) (lf 3260709)) (node (lf 1237135) (lf 47834057990151) (lf 62129454243881) (lf 3342691)) (node (lf 4094042157) (lf 12322848423588720590862) (lf 16175194319) (lf 2031736)) (node (lf 16443154611) (lf 122610110882003) (lf 66527500640313) (lf 138552290541646))))) (node (node (node (node (node (lf 1138823) (lf 133055269191766) (lf 1138823) (lf 1138823)) (lf 16443220149) (lf 122609976631447) (lf 136905641238713)) (node (lf 1237015) (lf 103366643826858) (lf 139103053766813) (lf 3162411)) (node (lf 122056126677134) (lf 118210990497927) (lf 13282160193960348811304) (lf 3506535)) (node (lf 15906218155) (lf 8191291231262545068174) (lf 16040911055) (lf 105563317338136))) (node (node (node (lf 7305658333200028598407) (lf 136355146301546) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 101167352135830) (lf 8120901705) (lf 14020102025498287898684)) (node (lf 118209782145171) (lf 68723570745373) (lf 14967070935) (lf 3350935)) (node (lf 12282306727) (lf 13490512009) (lf 59930564976683) (lf 3482023)) (node (lf 96768433111182) (lf 131955422757064) (lf 1085498367650955440) (lf 126454307012636))) (node (node (lf 13624270987) (lf 106115288719541) (lf 51133398278219) (lf 8658067569)) (node (lf 50031738724379) (lf 7084401006900703232156) (lf 194621209395299) (lf 3359055)) (node (lf 7046897705) (lf 129207314800843) (lf 1941613) (lf 3473785)) (node (lf 132504104607913) (lf 1089990970954121427) (lf 133605831098546) (lf 138550679928886))) (node (node (lf 5570224147) (lf 9150449853405433594024) (lf 999919527894007962) (lf 3350935)) (node (lf 120409073868947) (lf 106115490054320) (lf 128108608413863) (lf 3473755)) (node (lf 12550774955) (lf 14832738507) (lf 130307900154029) (lf 1277980)) (node (lf 1089971177462849682) (lf 16443482325) (lf 139104664576181) (lf 131954281152576)))) (node (node (node (node (lf 1105927) (lf 128657491050586) (lf 1105927) (lf 1105927)) (lf 34638441930803) (lf 999917878962176150) (lf 136905574121656)) (node (lf 47832446984211) (lf 1548349) (lf 995415378645057692) (lf 3309873)) (node (lf 12953297049) (lf 1035945575865450695) (lf 132506789404873) (lf 3359083)) (node (lf 12684992653) (lf 8781650092016033906830) (lf 62129722499121) (lf 126454038577176))) (node (node (node (lf 109962438312073) (lf 138554572243056) (lf 109962438312073) (lf 109962438312073)) (lf 35737953558581) (lf 136903762043093) (lf 139104127525053)) (node (lf 118209782145159) (lf 139101174472891) (lf 1827031) (lf 3506497)) (node (lf 127005875314855) (lf 15638143177) (lf 1630362445917274154) (lf 3424627)) (node (lf 130853293572238) (lf 63228026216531) (lf 1666395641519816786) (lf 136349911810076))) (node (node (lf 7453250302387237781643) (lf 106115288719513) (lf 12765570287405265141786) (lf 1056889)) (node (lf 10537361555) (lf 4362592311) (lf 16242262243) (lf 3490127)) (node (lf 15637749927) (lf 981897982156300426) (lf 68726792478797) (lf 3375485)) (node (lf 63225878470707) (lf 5973385299) (lf 66528306159669) (lf 119859250413626))) (node (node (lf 14161191059) (lf 33539064487979) (lf 8389369947) (lf 3547567)) (node (lf 10537361549) (lf 1745101) (lf 1071984270166999206) (lf 3408225)) (node (lf 12550758539) (lf 15906611405) (lf 139104127393965) (lf 1687630)) (node (lf 7852171315) (lf 48934106587207) (lf 1135043461982863540) (lf 117661569302606)))) (node (node (node (node (lf 4765048839) (lf 138553095848026) (lf 4765048839) (lf 4765048839)) (lf 11437233557518980268054) (lf 1777753) (lf 1121530463204868280)) (node (lf 10268893319) (lf 68723839311931) (lf 1826911) (lf 3408183)) (node (lf 1482921) (lf 1646665) (lf 136905372803273) (lf 3539307)) (node (lf 11879669903) (lf 7583965263) (lf 13577380161132188794928) (lf 136349643374616))) (node (node (lf 5033287691) (lf 35737953558553) (lf 136903762043033) (lf 139104060407996)) (node (lf 14563877015) (lf 139100906021037) (lf 1585318752055656528) (lf 3195205)) (node (lf 127005875298439) (lf 50033081294923) (lf 131407546245291) (lf 3277173)) (node (lf 1369129474381414440) (lf 12470512453668838203410) (lf 134706483716307) (lf 113261912113206))) (node (node (lf 148435076464646) (lf 136901614297241) (lf 121510733439131) (lf 1056833)) (node (lf 102814874558611) (lf 96718788228421268288241712) (lf 1612345848116297798) (lf 3424599)) (node (lf 15637881001) (lf 1679437) (lf 13429734148749316948012) (lf 3359103)) (node (lf 133602945179827) (lf 7852466261) (lf 68727597867061) (lf 133053390143546))) (node (node (lf 12013756563) (lf 11584834534455804051482) (lf 68725718605853) (lf 3178789)) (node (lf 1269911) (lf 56630151028807) (lf 1908841) (lf 3514795)) (node (lf 1053944578930204810) (lf 44535523106831) (lf 1135039063399170220) (lf 1917034)) (node (lf 12416622771) (lf 12617996333166656897046) (lf 2039929) (lf 131955220676686)))) (node (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 101717107859607) (lf 5973401625) (lf 68727329235005)) (node (lf 118207768879239) (lf 68723839311925) (lf 778319) (lf 3359035)) (node (lf 56628540153895) (lf 7047159881) (lf 1117020816129196200) (lf 3285391)) (node (lf 11476983951) (lf 132505178595529) (lf 132507057660081) (lf 105563585773596))) (node (node (lf 10403029131) (lf 66524816023605) (lf 1117012018962530456) (lf 210015311609918)) (node (lf 7969822186296669536392) (lf 106115557073053) (lf 1585337443753328720) (lf 3342661)) (node (lf 3825541159) (lf 12175328513094859710474) (lf 1071986469458690218) (lf 3375481)) (node (lf 12953460905) (lf 133605361377491) (lf 134156727894226) (lf 128655075131446))) (node (node (lf 1695887) (lf 106115288604825) (lf 999920078253867210) (lf 3227907)) (node (lf 14698111123) (lf 11806492703664571351088) (lf 131407277777123) (lf 3211609)) (node (lf 58827831877675) (lf 6241787981) (lf 132507057873101) (lf 3473791)) (node (lf 133603213631667) (lf 16443416787) (lf 139104933028083) (lf 117660629778496))) (node (node (lf 99516071190675) (lf 103916399648923) (lf 6241755165) (lf 3309861)) (node (lf 1826967) (lf 56630687883271) (lf 66527500755017) (lf 3359079)) (node (lf 7315267629) (lf 12322848423038629232654) (lf 1974511) (lf 2064508)) (node (lf 12685090997) (lf 119311441748167) (lf 13872528070710125199448) (lf 119861129461846))))) (node (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 16443154581) (lf 118211661586583) (lf 136905641107641)) (node (lf 47830433718291) (lf 103366643826842) (lf 139103053717661) (lf 3244331)) (node (lf 1286297) (lf 127008023109831) (lf 13282196222757367775272) (lf 3211625)) (node (lf 12685025453) (lf 8781587041621250719886) (lf 1958119) (lf 113259898847256))) (node (node (node (lf 92919001325703) (lf 138554169589866) (lf 92919001325703) (lf 92919001325703)) (lf 101167352037526) (lf 5973286937) (lf 139104664527069)) (node (lf 12282159239) (lf 106115557187765) (lf 14967070927) (lf 3375425)) (node (lf 11342766215) (lf 14564335817) (lf 58830516477995) (lf 3506545)) (node (lf 130853696258214) (lf 1728595) (lf 1085497268139327664) (lf 128653330300956))) (node (node (lf 11476885643) (lf 101717107974297) (lf 12765570287955625001034) (lf 1056893)) (node (lf 50031738707987) (lf 9298010295745849426076) (lf 133606435250403) (lf 3408207)) (node (lf 11879653543) (lf 120410416439435) (lf 68727060930667) (lf 3506553)) (node (lf 1080969475564863656) (lf 981902380739747986) (lf 2007157) (lf 105565599039546))) (node (node (lf 5570453523) (lf 9150418326558640242840) (lf 1810525) (lf 3449251)) (node (lf 120409073868939) (lf 178126521466952) (lf 131407143526599) (lf 3490139)) (node (lf 11611234443) (lf 15906480331) (lf 139104396091597) (lf 1490998)) (node (lf 1089973376486105234) (lf 14832803989) (lf 139104933028053) (lf 133053792796736)))) (node (node (node (node (lf 1543626759) (lf 131956025983066) (lf 1543626759) (lf 1543626759)) (lf 31339772796967) (lf 972895731106496662) (lf 136905573990584)) (node (lf 47832446984199) (lf 35738222026805) (lf 1135028616763703452) (lf 3162419)) (node (lf 12886179992) (lf 963883583378350214) (lf 132506789404841) (lf 3391851)) (node (lf 15906349229) (lf 1712209) (lf 62129454063665) (lf 128653061865496))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 31339772813337) (lf 119311441764505) (lf 139104597410012)) (node (lf 7896026202252887867526) (lf 103916399665309) (lf 1827023) (lf 3522881)) (node (lf 12282290311) (lf 14564270217) (lf 1630361895557480490) (lf 3473779)) (node (lf 1450033) (lf 50033618214931) (lf 1666395641519816754) (lf 138548935098396))) (node (node (lf 94568470126730) (lf 136902151184567) (lf 122610379350227) (lf 8658034753)) (node (lf 10537361547) (lf 4228341815) (lf 1892455) (lf 3162451)) (node (lf 12416589993) (lf 1053955576194228362) (lf 68726792478765) (lf 3391869)) (node (lf 11289668611578937106450) (lf 6241820755) (lf 68727329415253) (lf 126456320278586))) (node (node (lf 10403111059) (lf 33539064422427) (lf 6241869853) (lf 3383707)) (node (lf 14832345243) (lf 14228750536) (lf 8781695141208057757862) (lf 3440993)) (node (lf 15772115115) (lf 14832738445) (lf 1135039063399415980) (lf 1753174)) (node (lf 4094107701) (lf 48934106587159) (lf 1117027414004367540) (lf 119860592590926)))) (node (node (node (node (lf 13355786375) (lf 128658296356966) (lf 13355786375) (lf 13355786375)) (lf 11437260579116744491030) (lf 5973401685) (lf 2072701)) (node (lf 12282175639) (lf 68723570860085) (lf 6376087631) (lf 3424567)) (node (lf 1482925) (lf 5973286983) (lf 136905372803241) (lf 3244397)) (node (lf 16040468651) (lf 7583965261) (lf 13577380161131920359472) (lf 138548666662936))) (node (node (lf 2885902347) (lf 66524816023607) (lf 136903762026649) (lf 1139544861982818492)) (node (lf 10268876937) (lf 139100906021021) (lf 1585337443887579224) (lf 3227973)) (node (lf 1035927981128999046) (lf 58829979639883) (lf 130307900334251) (lf 3309941)) (node (lf 1369155862660481064) (lf 133605092925651) (lf 134706483716275) (lf 117659958689846))) (node (node (lf 1171595) (lf 106115288703129) (lf 121510733373595) (lf 3162371)) (node (lf 102814874558603) (lf 11806492703664705601592) (lf 1612345848116297766) (lf 3473751)) (node (lf 15637749897) (lf 5436448843) (lf 13429788191944845393964) (lf 3383707)) (node (lf 102816485367955) (lf 7852499029) (lf 13724918087124272185396) (lf 136351925076026))) (node (node (lf 14161240211) (lf 11584834534455803985946) (lf 8389369941) (lf 3195173)) (node (lf 1269903) (lf 56630687899719) (lf 66528037642343) (lf 3539297)) (node (lf 1417261) (lf 12322848423588720623686) (lf 16175194347) (lf 1966192)) (node (lf 12685058227) (lf 12617996333166656798742) (lf 66528306077785) (lf 133054732320846)))) (node (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 100617327796375) (lf 66526426882073) (lf 14020102025498824900700)) (node (lf 118209782161559) (lf 68723839311917) (lf 6376087639) (lf 3391803)) (node (lf 56628540137479) (lf 14027399367) (lf 1117024664621220008) (lf 3375473)) (node (lf 16040419495) (lf 114912791199944) (lf 1085498367919587536) (lf 113260167282716))) (node (node (lf 11476770955) (lf 66524816023593) (lf 1117012018962432152) (lf 1958111)) (node (lf 1269787) (lf 139101174472877) (lf 1859683) (lf 3211591)) (node (lf 7046766631) (lf 12175328519691929477130) (lf 1071986469458493610) (lf 3408249)) (node (lf 16174686377) (lf 120410953375891) (lf 134156727894194) (lf 131953610063926))) (node (node (lf 1204243) (lf 136902151184553) (lf 999920078253867162) (lf 3260675)) (node (lf 12550627467) (lf 12953559225) (lf 128108608643271) (lf 3359067)) (node (lf 58827831861259) (lf 7315529805) (lf 132507057873069) (lf 3506559)) (node (lf 133602945163411) (lf 14295916693) (lf 136905641320661) (lf 119859653066816))) (node (node (lf 954848893111279762) (lf 103916399583387) (lf 8389369885) (lf 3326245)) (node (lf 1826959) (lf 12027664488512367419398) (lf 66527500754985) (lf 3408231)) (node (lf 7315365933) (lf 122609573945543) (lf 16040943847) (lf 85772107743256)) (node (lf 12416622741) (lf 119311441748119) (lf 13872528070710125199416) (lf 126458199326806))))) (node (node (node (node (node (lf 1204363) (lf 138552827412566) (lf 1204363) (lf 1204363)) (lf 9002857885867424759956) (lf 999917878962176198) (lf 136904835801273)) (node (lf 47830433718279) (lf 103366643761306) (lf 139103053652125) (lf 3309867)) (node (lf 1581213) (lf 118211393151111) (lf 13282196226605859799080) (lf 3309929)) (node (lf 11879686285) (lf 8781650092566125297806) (lf 1958095) (lf 117657945423896))) (node (node (node (lf 110512261243017) (lf 133057014022256) (lf 110512261243017) (lf 110512261243017)) (lf 100617260679318) (lf 8120901657) (lf 139104664527037)) (node (lf 14429642887) (lf 106115557187757) (lf 1827035) (lf 3408193)) (node (lf 15503532199) (lf 15638077641) (lf 1630362445917470794) (lf 3359091)) (node (lf 130853696258190) (lf 50033618231379) (lf 1990771) (lf 131951865233436))) (node (node (lf 13624369291) (lf 136901614297269) (lf 12765570287955625000986) (lf 8658067521)) (node (lf 50031738707979) (lf 9298023808193998979228) (lf 15705358563) (lf 3440975)) (node (lf 12416524455) (lf 129206509461643) (lf 62129722712141) (lf 3187075)) (node (lf 1466419) (lf 1089988771796639890) (lf 68727597867123) (lf 113262180548666))) (node (node (lf 10403094675) (lf 9150449853405299277976) (lf 6241869909) (lf 3482023)) (node (lf 8043618171440365453450) (lf 1679561) (lf 131407143297191) (lf 3318163)) (node (lf 15772000427) (lf 14832771277) (lf 139104396091565) (lf 1523770)) (node (lf 3825639475) (lf 16443416725) (lf 139104933028021) (lf 136352327729216)))) (node (node (node (node (lf 4764852231) (lf 133055537627226) (lf 4764852231) (lf 4764852231)) (lf 11437260579666835947558) (lf 999917878962077846) (lf 1121530463204868280)) (node (lf 10268893331) (lf 35738222026797) (lf 1135028616763637916) (lf 3277107)) (node (lf 160532187676712) (lf 1035941177416278150) (lf 136904835915977) (lf 3457387)) (node (lf 8707709976289488486540) (lf 5436465229) (lf 13577380161132188991568) (lf 131951596797976))) (node (node (node (lf 1812062219) (lf 138554706460786) (lf 1812062219) (lf 1812062219)) (lf 66524279136309) (lf 136903762043081) (lf 139104597409980)) (node (lf 1253401) (lf 139100906021045) (lf 6241853521) (lf 3547567)) (node (lf 15503646887) (lf 15638012041) (lf 131407546245347) (lf 3506547)) (node (lf 62126769446957) (lf 12470404365078758055954) (lf 1666395641519685682) (lf 102266795671606))) (node (node (lf 112161730035853) (lf 101717107875993) (lf 122610379350219) (lf 1056881)) (node (lf 12550643867) (lf 1581121) (lf 57731273482279) (lf 3359063)) (node (lf 15637815465) (lf 1053962173263995018) (lf 68727060930637) (lf 3416479)) (node (lf 102816619602099) (lf 7852433491) (lf 68727329415221) (lf 128655343566906))) (node (node (lf 12013723795) (lf 32439015923739) (lf 51133398294557) (lf 3211535)) (node (lf 14832607389) (lf 1630279) (lf 1071984270166769830) (lf 3473761)) (node (lf 15771984011) (lf 8707854109071898132620) (lf 1080994218401956012) (lf 1785946)) (node (lf 7852204085) (lf 48934106488855) (lf 1135041812513849524) (lf 126457662455886)))) (node (node (node (node (lf 10134610055) (lf 131956831289446) (lf 10134610055) (lf 10134610055)) (lf 101717107957927) (lf 5973401673) (lf 68727329366109)) (node (lf 14429659287) (lf 68723570860061) (lf 778331) (lf 3522871)) (node (lf 12081004712) (lf 7047028807) (lf 136904835670185) (lf 3309933)) (node (lf 11879637135) (lf 7583965257) (lf 132507192074449) (lf 100066027552796))) (node (node (lf 5033385995) (lf 66524279136281) (lf 136903761928345) (lf 1056831)) (node (lf 14564139161) (lf 106115557138589) (lf 1585337443887579216) (lf 3260741)) (node (lf 1384489) (lf 50033081278475) (lf 131407411962027) (lf 3342709)) (node (lf 12953460909) (lf 133605361361107) (lf 134706483585203) (lf 119858981978166))) (node (node (lf 13892706443) (lf 136902151184565) (lf 122610245066955) (lf 3187075)) (node (lf 120409073885339) (lf 11806492703664705601584) (lf 1612345848116068390) (lf 3490135)) (node (lf 8560118009301034123400) (lf 6241755211) (lf 13429788193594314162220) (lf 3408255)) (node (lf 133603213615283) (lf 14564368595) (lf 13724936101522781667380) (lf 138550948364346))) (node (node (lf 14161436819) (lf 11584834533905444192282) (lf 6241820701) (lf 3227941)) (node (lf 1826971) (lf 56630687948871) (lf 62129454243913) (lf 3309923)) (node (lf 3288703019) (lf 12322848423588720623630) (lf 16175194343) (lf 1982578)) (node (lf 12148170901) (lf 12617996332616565440534) (lf 66528305946681) (lf 136353267253326)))) (node (node (node (node (lf 13355901063) (lf 131957099724906) (lf 13355901063) (lf 13355901063)) (lf 828762948696850582) (lf 8120901717) (lf 14020102025498824900668)) (node (lf 12282159251) (lf 68723839311901) (lf 6376087631) (lf 3506491)) (node (lf 1324087979945549830) (lf 14564270279) (lf 1925227) (lf 3441009)) (node (lf 16040419471) (lf 131955422773452) (lf 1085498367919587504) (lf 117658213859356))) (node (node (lf 10403045515) (lf 66524816023577) (lf 1117012018828214424) (lf 1949918)) (node (lf 50029725442067) (lf 139100905971869) (lf 63229100089443) (lf 3162443)) (node (lf 3825606697) (lf 129207314784459) (lf 1062978719843958954) (lf 3424633)) (node (lf 16174817457) (lf 133605092909203) (lf 134156727763122) (lf 133053121708086))) (node (node (lf 1812127763) (lf 136901614182553) (lf 999920078253801626) (lf 3293443)) (node (lf 14698111115) (lf 12953559217) (lf 128108608643239) (lf 3391835)) (node (lf 1342104577746755594) (lf 7315628109) (lf 139104127639757) (lf 3539327)) (node (lf 133603213598867) (lf 14832836821) (lf 136905641320629) (lf 126456722931776))) (node (node (lf 954862087250813074) (lf 102816351084699) (lf 139103053766869) (lf 3162407)) (node (lf 14966546583) (lf 12027736550504451858438) (lf 66528037642313) (lf 3424615)) (node (lf 11879686315) (lf 122609439694991) (lf 16040943823) (lf 100065759117336)) (node (lf 16443187381) (lf 122610110881991) (lf 13872528070710125068344) (lf 128657222615126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fdc24a839306e9 0xdd224ac8291022 0x20d61c988338936 0xe1a41bc32505d9) (w 0x101a41cc38b063a 0x1d5437d483b85de 0x20fe213878a907b 0x1d54352484189ea)) (q (w 0x20a4213878e9087 0x1ab633586ac908b 0x206a423c4270ec1 0x1d0439f483f907e) (w 0x1de2425c6a91093 0x1d0438f484d908e 0x1314274484f8e7e 0x10c621882ec90a3))) (q (q (w 0x1cfc429c7410dd9 0x17fc42ac4b90e7f 0x216627a85fa90af 0x216e33687530c75) (w 0x1d54374485d8e76 0x1ba43aa875290bf 0x218e25c88618c76 0x1c0234dc7550d35)) (q (w 0x219626c87018cce 0x88a433c85d10b1 0xc9c28e48698452 0x21b60a5851c90d7) (w 0x20da437c0170711 0x1c72438c38906c2 0x21d63a988738eaa 0x1d1243bc36f05d9)))) (q (q (q (w 0x1ce438a48798cd2 0x155617285550d6a 0x89235ac16d0355 0x1e9a38ac099025a) (w 0x17fa43dc80d08da 0x1d7431d485d90ba 0x21fe14887a690fb 0x69c0d581450269)) (q (w 0x26e04d840e9103 0x220e16482cb0f5d 0x221624b84990ff5 0x1e7a438c8710715) (w 0x1fec3c3846d020a 0x12e425b8419084e 0x22260ef8008910f 0x40a346c7470d19))) (q (q (w 0xa4c169488b8152 0x223e0ff85f0911b 0x224618e8325081d 0x135c2c788730df5) (w 0x1bee320854509ea 0x13d4300884f0b21 0x14f2427c6410a8a 0x139c20748738086)) (q (w 0x7cc0f044e78c7e 0x6040c1862e9127 0x225e34d86a4912b 0x13aa44cc5590b39) (w 0x10cc308489b825e 0x227e2ed85be913b 0x1baa12ac255022d 0x1d2a450c74d0e9e))))) (q (q (q (q (w 0xb2416b48a38cda 0x229e37986f0914b 0x1c8c36448a98d56 0x1b2e37986ca8d93) (w 0x1a52455c2b9022d 0x1d3c35346958cca 0x1d5436e48ad8e9a 0x1a72457c6e90dbb)) (q (w 0x194c3ee469d8e9e 0x22ce36e874a9163 0x19f417286630d75 0x22de1828380916b) (w 0x18ea45cc3bd0011 0x96c12a47598eb2 0x96e216843084ab 0x101a216c12f0349))) (q (q (w 0x161c3ec44318776 0x22f606f80089177 0x21e42ff48bf81b6 0x23063a086d290f3) (w 0x1b5a367c7550d9d 0x2304363487990f2 0x231609782269187 0x1f02463c48105d9)) (q (w 0x1ba2464c7b50832 0x1d3c3a648cb8d9e 0x233e0a58116919b 0x19a633486f1096d) (w 0x45a468c1bb022d 0x16c0d348d3836e 0x235e35882e491ab 0x198e08786630cf9)))) (q (q (q (w 0x85c004803f0355 0x58c143828300e6 0x23662ed860c8cfb 0x233a469c1bb11a5) (w 0x233e30686110bbe 0xa2246dc2ab0509 0x22a416b48dd8082 0x2386070810291bf)) (q (w 0x22471c16b0011 0x239e06e88e581b2 0x40a474c16d0349 0x23b606e88eb80aa) (w 0x40a477c16d0a79 0xb8a478c05b095a 0x176c2de48f3837e 0x1b0e3aa86c291eb))) (q (q (w 0x1d3c36f48f78dd2 0x111c47cc6d10dbf 0x23f637f84d691f7 0x23f247fc5db0c11) (w 0x192c3f346658cca 0x8a430648fd8ca6 0x4bc2c284ee9203 0x241609781aa9207)) (q (w 0x241e40c83ab1011 0x242614982910f59 0x18ec16b88430ea5 0x1f92485c29f1087) (w 0x2092486c7dd0756 0x135a487c7a5053e 0x7dc040491189ea 0x24560b581a69227)))))) (q (q (q (q (q (w 0x16842cf83270a35 0x48c0dd81a8922f 0x1d76379875c9233 0x246e327864b1051) (w 0x247615281cf0505 0x24448fc1d90445 0xc9419585a29243 0xc941b083a29247)) (q (w 0x1c82492c3890716 0x63429e46678cce 0xbac1d147218302 0x1d54385492785d2) (w 0x44408a82648e17 0xa1c03981e29253 0x1d04395492b8506 0x24b61b0834e8e57))) (q (q (w 0x15c23aac7550e4d 0x24be2d1859f06d2 0x146c2d1493182a6 0x245c2b882e706d2) (w 0x44408a82629267 0x118c1b1834c926b 0x24e602d893788ba 0xb5249dc1d90509)) (q (w 0x1c72456c621115a 0x1d3c349493d8eaa 0x228c39346938e52 0x12ee39f84ba9147) (w 0x2249fc73b0c01 0x250e05389418142 0x22f603680a71179 0x25160f981fb0509)))) (q (q (q (w 0x45a39ec8cd0e79 0x53408b494782fe 0x25260d481ab02c6 0x19cc4a5c7470ca9) (w 0x17fa4a6c10f0002 0x109c2ff494f8b92 0x1ca63a7872892a3 0x254e2d687550e75)) (q (w 0x87a4aac11909b1 0x19540004957838e 0xc7418846558cae 0x256604f80088caf) (w 0x6040b9495b814a 0xe2c32b838692bb 0x5ca4afc3450caf 0x25860d581a902fe))) (q (q (w 0x1e4a4b1c3d90921 0xb8a4b2c233046a 0x44408981c3058a 0x25a6070845c92cf) (w 0xbb24b5c1f503c5 0x1b4004496d8736 0x19ae33586a092df 0x2542350c5c70c41)) (q (w 0x12ee21384bb046e 0x254602280470a81 0x25c602080430a81 0x18c24b9c5590a75) (w 0x18b24bac5c50516 0x16400449778ab2 0x11fe23f88c692f3 0xa1a463c49b0ed5))))) (q (q (q (q (w 0x1714318497b88a6 0x25fe391870e92fb 0x260631982030c59 0x260e0c08185034d) (w 0x9ca4c2c145034d 0x1d3c38649878396 0x262612482e28e1b 0x15ba4c5c1f903c5)) (q (w 0x150c319459b8b36 0x263e3358270931b 0x18ca285c50b0b39 0x1d1c366499187c6) (w 0x1afa4c9c6b10d9b 0xaf408b46bf8e8e 0x168c2798600932b 0x26661558630932f))) (q (q (w 0x16f24cdc5450c45 0x8dc3f3499d8be2 0x268618f830e933f 0x118a4d1c4110816) (w 0x15142c949a58776 0x1bfe3a086fe934f 0x1e6a3a0c583116d 0x8420848b7852e)) (q (w 0xf7c17649a9803a 0x16c2c383869357 0x26be08a81c4935b 0x16742d0814f0a35) (w 0x26ce18384109363 0x99a4dac1c7044d 0x1c9c2d549b78222 0x15f4264466d8cda)))) (q (q (q (w 0xf6417647278a7e 0x18440ff85ee9373 0x10742ff49bb8c12 0x26fe0c081a2937b) (w 0x27063ef84bf0fc1 0x270e27985c50c11 0x14624e2c1f304c1 0x271e304860d02a6)) (q (w 0x14aa4e4c16f0355 0x6342b749cb92fe 0xe2a4e6c62d0c62 0x1ac24e7c58700b6) (w 0x1ac617280011296 0x252e2c28581098d 0x274631482030be1 0x89a4e9c94b0b79))) (q (q (w 0x13cc30549d583b6 0x27660ed828893af 0x43a4edc2a7050d 0xf8431648b5916a) (w 0x1fec061879e93bb 0x191432987e893bf 0x278e18f830c93c3 0x123a46fc8df0969)) (q (w 0x1c92246c48d05d6 0x51c08b448f8de6 0x26e12d809a93cb 0x11744f3c3e30b75) (w 0x6400449e9876e 0x10bc30449eb807e 0x54c30649ed8a2e 0x2ac00449ef8c12))))))) (q (q (q (q (q (q (w 0xd8c22e49f18146 0x76c2e149f388c6 0x27de12188d293eb 0x21724fcc1d10445) (w 0x218425a49fb8b8e 0x27fe36f875693fb 0x11ac500c63b088a 0x1ac2501c4970c8a)) (q (w 0x18b2502c333066e 0x11c1a64a07831a 0x45a504c45d08b6 0x3841424a0b831a) (w 0x1edc1d587b4941b 0x167a507c4a70956 0x15142934a118386 0x285628485a29427))) (q (q (w 0x285e1fa88cb0971 0xe9e1d683a70d61 0x111438787230dc5 0xa0a358c3350a5a) (w 0x1802387c1f90406 0x1c8e27a842710aa 0x6aa42ac46b0891 0x28662c38985930a)) (q (w 0x286e22388af0969 0x1bc250ec55f0a71 0x76c2de448f891e 0x13dc1cb858e8de3) (w 0x12e447b8374943f 0x288e12e81169443 0x1b4e36988530969 0x12e2429c3930b1d)))) (q (q (q (w 0x109c25a4a258722 0x18ec3ae86d6944f 0x28a63ab863a8ebb 0x27f2515c47d13f9) (w 0x1d3c3ab4a2d88d6 0x18743a6c63b0e9a 0x1aee35d82e48e9f 0x187a3abc249022d)) (q (w 0x60c2a04a2f8e96 0x217c2584a318ae6 0x1bcc36b47538ea6 0x217e335875e8daf) (w 0x1a5a13bc63b04ee 0x8443af86978d5e 0x28ce11b86af8c76 0x28d6203801f0815))) (q (q (w 0x12c251bc29704e5 0x101a51cc58f091e 0xe1251dca35061e 0x28f631e84a90622) (w 0x271a51fc8af096d 0x21d431d4a4187b6 0x290e128811690eb 0x892522c4f509a5)) (q (w 0x23041f94a47829a 0x9241104a498dda 0x293603882229497 0x13aa527c1f3022d) (w 0x74c2de4a518256 0x841864a538bbe 0x13c252ac4e909d6 0x782436c4e910da))))) (q (q (q (q (w 0x14243044a5784f2 0x296e2ed862c94b3 0x146252ec6050445 0x52c28c4a5f829e) (w 0x271c2e2862094c3 0x177c0e985be94c7 0xcf6019833c94cb 0x299e1fa88cb0961)) (q (w 0x16ea35cc6b905c9 0x7e42f84a69897a 0x15522f8c5bb0b86 0x1cfc2fd455582f6) (w 0x29b639a85d494d7 0x134c26c813d0a0d 0x1d4e3a9863a827b 0x1b924c9c99305c9))) (q (q (w 0x39423146e58de6 0x1bce42f863a81cb 0x14ec29c80490695 0x1bce379827290bf) (w 0x27fe31d89ff088d 0x167a537c15305c5 0xbdc1ba4a7189e6 0x29d617b883494e7)) (q (w 0x2253bc51d14a9 0xc142034a7980de 0x29f6284859c94f7 0xde253fc11909a9) (w 0x11c1a54a8185de 0x2a16126860c9507 0x2692489c0691225 0x12b44d649a58946)))) (q (q (q (w 0x1d062548740935b 0x27424e7c4ad139d 0x192442c49d187c6 0x26ce25489b290b3) (w 0x21524e4c0551391 0xb244464855892e 0x22164428886911b 0x285a25dc64b0975)) (q (w 0x194c46f48878932 0x285e24d8a2091bf 0x299a510c4971459 0x193c51c4a2d8932) (w 0x286e24b8a1a9473 0x1c8a485c6471215 0x197c00047238c96 0x198633080008cbf))) (q (q (w 0x232cc6590001 0x1974000465b8cb6 0x1976339810e8003 0x43a339c675021d) (w 0x19e408746758cee 0x43e33d810e8cef 0xb9233cc6b305c9 0x1d7c31d42e58d6e)) (q (w 0x18ee3ad863a8cf7 0x1a0a33fc7470cfd 0x1d2432c46838e8e 0x19ce3a486728cb3) (w 0x196a33cc7490cf1 0x1ce433a465b8e72 0x638d80008ceb 0xb9233bc71b0ced)))))) (q (q (q (q (q (w 0x1b9c32f42e58e36 0x1ace37386b88cbf 0x1982340c6a30d01 0xda42cd46618d46) (w 0x1a8e2c089c88b37 0x221235bc6471119 0x191451046b98c96 0x1c6e01080088dcf)) (q (w 0x1b1239cc33514e5 0x30c51b46c58dbe 0x1d2610c88928e8f 0x164430f82d10bf9) (w 0x216c33388cd0e76 0x45a3adc63b1452 0xa4416a475f830a 0x22361b585a0910b))) (q (q (w 0x22d24e4c3191169 0x1a9227dc4fb09fa 0x21d42c94a2190b6 0x299e0e18116946f) (w 0x299a348c65f0d21 0x230c1bd4a738382 0x2a1e2b289b09187 0x170a4f3c3d913cd)) (q (w 0x112a544c5bd07b6 0x15dc31f4a8b91f2 0x2a3e021834e951b 0x16742d181890ae1) (w 0x2a4e06782849523 0x2214ec29d0cc5 0x22cc2244a9581ba 0xa5c23980c30c46)))) (q (q (q (w 0x2a6636f8a28952f 0xf12534c3a514d1 0x1dc1e24a9b80e2 0x2a7e51082d8953b) (w 0x45a550c3a50b7d 0x5240144aa38a22 0x2a9e04f8222954b 0x2aae1268aa983ba)) (q (w 0x18ca434c1c710d1 0x151451b4aad8556 0x10441848008946f 0xe9422e4aaf81b6) (w 0x2ace1df84109563 0x111255ac3090821 0x233437e46c58d8a 0x2ae63a58620956f))) (q (q (w 0xb52511c2571445 0x60c2b94abb9442 0x28c65188538957b 0x281255fc08907e5) (w 0x2b0e17c8ac185e2 0x1c1a562c5c50b55 0x156442f4ac78d66 0xb544ba85fe9593)) (q (w 0x1b6436786ad0e76 0x154c35987168db3 0x1c14281455382fa 0xa4455d45038ce6) (w 0x19cc34481b48e2f 0xade15b8116836b 0x2aee2a8854f1169 0x163a43ac8750b1d))))) (q (q (q (q (w 0x15fc31f4acb8a8a 0x2b3e2f289cc959b 0x28c2568c5e50c59 0xbdc2694a318686) (w 0x2b56101863295a7 0x14e256bc2ef0821 0x264c1d84ad986c6 0x280619a8a008763)) (q (w 0x1d4a17fc00f05fd 0x25c20547538726 0x121c1764adb8956 0xcd450b4add890a) (w 0x27761ef89dc942f 0x14042ca813f0bf9 0x2b862a2861c95bf 0x2b8e17783a5080d))) (q (q (w 0xf22572c835088a 0x2b9e207840700e2 0x2ba6190831d0b39 0x2bae2d083270b3d) (w 0xdd2576c097081d 0x214217fc37705fe 0x341bd48518afa 0x14e2577c2f907ea)) (q (w 0x7bc2eb4af1898a 0xed42dd4af38c02 0x2bcc2fd4af58bc2 0x2bde2f185bc95e7) (w 0x2be61ad835706e9 0xdd4019800d0cc1 0x18c1d9400d86f2 0x45a019c3f107ea)))) (q (q (q (w 0x51408b43b383a6 0x2bee03880088cc3 0x16b42d58065075d 0x156c19f853880cb) (w 0xde419e8374875f 0x22662ba8898867b 0x155255ac0ab1569 0x13d42c7859506be)) (q (w 0xd7c1ab852695fb 0x2bfe331870886bf 0x12d2580c301080d 0x12d2581c6211142) (w 0x2b82454c2d51152 0xd2422f4ae18b8e 0x2c1e0fc8116960b 0x13aa584c9130175))) (q (q (w 0xa1a585c4f10642 0x292425a4b0d8556 0x2bc41b1885e9493 0xc242074af1898a) (w 0xa244b582868613 0x2ba6574840692d7 0x2c3e192832b1131 0x2ba62ba855915d2)) (q (w 0xb622d9c5b30c5d 0x3541434b118d4a 0x16ce2d9885e81ab 0x2c4e22f8075078d) (w 0x1ade0d8823d0d6d 0x28861498a211149 0x15ca58ac2f707e1 0x2c5e2a0853902d2)))))))) (q (q (q (q (q (q (q (w 0x163a58cc169050d 0xc745734b1b8a9e 0xc045734b1d85d2 0xd3422f4b1f85d2) (w 0x27960fd89e49643 0x45a591c1db0441 0x25d416a4b258566 0x29c004497590ba)) (q (w 0x2c961578b24964f 0x2af2594c4790d75 0x2af629c854106d6 0x5dc33a868502c1) (w 0xc26053830882c3 0xcf619e86bf11ad 0xe4c334c66910f9 0x1afe12682e28d0b))) (q (q (w 0x18b2595c8a10c45 0x7cc0f24b2d8aca 0x4cc597c227044a 0x8a416c4b31814a) (w 0x2cd62be863e9667 0x40c20780511501 0x2cde28982ec9503 0x2ce6217842b05d9)) (q (w 0x2cee274831f14a9 0x10d621b843505d9 0x20da21bc5750c7d 0x26ea41bc3df06ce) (w 0x116a59ec2e90a26 0x97c08b4b139626 0x2d0614982d4967f 0x182a4abc22912ad)))) (q (q (q (w 0x28725a1c5e7048e 0xacc3194a1d867e 0xabc3184b458ac2 0x26ea5a4c5e7168f) (w 0x188a5a5c2e9064e 0x1a0c0af4b4d8b16 0x1cac2d546838cba 0x2d4625f8b4f8eb2)) (q (w 0x2b6a5a9c4f309d1 0x24ec0044b55874a 0x2d5e0ec82269277 0x199c30e89c30b1d) (w 0x270e37588cd0dde 0x17ba5acc2470c19 0xb043194b5b8406 0x18425afc56116bb))) (q (q (w 0x45a5b0c51104a2 0x44c2f74b638bce 0x7640044b658a32 0x2da60e7811696cf) (w 0x22bc2244b6b8256 0x22c5024b6d896a 0x2c561d58b1496df 0x29742de475d8eba)) (q (w 0x2d662ef8b5894bb 0x28e25b8c9ef022d 0x2b9251cc3930a8a 0x116a572c6c30dba) (w 0x296a5b9c36b06ca 0xaec15b4b758902 0x128c5b98b38856f 0x94c30642bb8776))))) (q (q (q (q (w 0x2de60ed828496ef 0x16fa565c3931595 0x2dd25bdc5df03ae 0x122a15dcb390576) (w 0x176c52d862f056a 0x2df62b3862e96eb 0x2a762dd8a9d0b79 0x2c4a5bfc2a705c5)) (q (w 0x28c65188abd05d6 0xbb25c0c0770011 0xc142744b838ab6 0x17a43064b858b06) (w 0xc1c437840e970f 0xba42f289c690df 0x16c40f585d89713 0x15843174b8b8b56))) (q (q (w 0x2afe20d8abe971b 0xbb2567cacf05d9 0x183a568c47f15a2 0x28c25c7c5c50452) (w 0x123c2c943438686 0x19b625e866c9463 0xbf239fc73f0969 0x135433c80130d7a)) (q (w 0xbf61d284108027 0x122a455c2bd1155 0x6c43314b9185d2 0x46c26a4b93835e) (w 0x1acc53644fd89fa 0x2e561b189aa94db 0x29b60f883d314d9 0x2e5e1df80a30815)))) (q (q (q (w 0xed45ccc5dd0b75 0x188c536861c9737 0x25b61cc896c94db 0xbb25cec3bf0815) (w 0x2c3e2ac8b0f13ba 0xe225cfc14d0b45 0x2a3e1828741151e 0x26e25d0c1df0511)) (q (w 0x1a3c0e649b986c6 0x2e8e35987348d1f 0x163c5d2c48f0971 0x5760ae852c974f) (w 0x29ea5d4c3d70791 0xc14254840f00e2 0x13a4195886c9757 0x29ae53584b8975b))) (q (q (w 0x2ebe288825f0c21 0x15ba5d8c23b0cc5 0x163416c4bb385d6 0x212435284b90c02) (w 0x21f43ac885b114e 0x123e24785948b1b 0x2bb25dac3ab07e5 0xeac1f8425b84b6)) (q (w 0x2ede444828495db 0x23e622288f907ed 0x18325dcc1c70441 0x179c3184bbb8bce) (w 0x18b441b8608977b 0xcd43628738977f 0x2f062b38a228d8b 0x18ba5e1c25d0c21)))))) (q (q (q (q (q (w 0x6b41714bc58312 0x1a240d94bc78516 0x2cac25a46738ce6 0xa9408b468988fa) (w 0x2f261f085ee9657 0x732581c47d1605 0x16ac2d683a90416 0x197437c868d0982)) (q (w 0x2aea105cabb0cc6 0x82a1d4c5d30ba2 0xa8414b850109fe 0x17fc2fd88590546) (w 0x171c3108ae10c3a 0x233437487550c6e 0x82e37688490dd6 0x2bea150c0c3088d))) (q (q (w 0x7d433042a3803a 0x1f0c15a87968983 0xa1a27fc46b08da 0x2d54223450182d6) (w 0x1a3611f87c08cc3 0x188a57dc16d0511 0xf5c4384b55852e 0xc1e4d98307081e)) (q (w 0x22a2438c057070d 0x22d2454c427047e 0xa6c16a49b3883e 0x8e416a4bcb8476) (w 0x3842314bcd851a 0x2f460fa8288979f 0x11b450d4bd3850e 0x2d4e25e8b5297ab)))) (q (q (q (w 0x2f5e1f083d70b75 0x2f5a5ecc16d050d 0x6e40d34bdb898a 0x2f7e1eb83c497bb) (w 0x286650c81350355 0x23ea5f0c1f50c61 0x45a47dcaed0756 0x1d422d4be3824e)) (q (w 0x5cc0d24be588be 0x2fa609384ea97cf 0xe225f5c8490bf5 0xf5c54d4bed80b6) (w 0x12d445784449537 0xbdc4618b1497df 0xeac5458b149187 0x2fc60eb82829517))) (q (q (w 0x150429d83650695 0x10ec174843c97e7 0x10f65d18af28877 0x4d2579c1df0509) (w 0xcac1764bf58296 0x75c2ef85bc97ef 0x29a65348a1297f3 0x2caa5fdc1270349)) (q (w 0x1cc1414bfd854e 0x6142d04bff850e 0x300e1b589b09803 0x2e4602c1510055) (w 0x301e0e585ac8173 0x2d964dd8b65138d 0x102a33ac6750d81 0xa8c20746c192de))))) (q (q (q (q (w 0x6e448b496f880e 0x36c0814c098222 0x7d41634c0b8142 0xa22607c185181b) (w 0x124c31f4c11843a 0x16ec0fc81e08927 0x24b41c44c138b86 0x60c08b492d939e)) (q (w 0xb8405b810c982b 0x30661dd85c2982f 0xeec2dd81f90b85 0x306c0f085c29837) (w 0x5ac4b54c1b8776 0x307e0978224983b 0x124e46385870925 0x161c02d80a7060d))) (q (q (w 0x231e0c1859e860f 0x2862610c1bf0219 0xe241c383050092 0x12f42964c238b0e) (w 0xa2415281e2984b 0x90c0f24c27850e 0x13ba614c227044a 0xc142784c2b8656)) (q (w 0x18bc1b5848a985b 0x16f413d8c2f8c62 0x30ce0e585ae9863 0x213a1d1c3670745) (w 0x16ba427c427047e 0x72c1074c358e52 0x30e60fc862e986f 0x30ee1958321081d)))) (q (q (q (w 0x1364296870d0df9 0x7ec16e82608dfb 0x2d6a61ec60d13de 0x6c4d04c3f8c52) (w 0x15ca4d0c4110816 0x6c2784c41831a 0x171c2fe4c438032 0x311e1eb82ec988b)) (q (w 0x40a484c9090ecd 0x117a624c0db00e2 0x39607283c707b2 0x312e00180070159) (w 0x29e2626c95b0205 0x313e1128221014a 0xe2239ec73d0c3d 0x15e41cd8a910642))) (q (q (w 0xe6e1cd83109523 0x2e0a2b5c56b0c65 0x4644da4b839246 0x314625f880a936b) (w 0x187a629c3210621 0x12fc2d64c558a8a 0x31662ed86f098af 0x2fde4498bf70c15)) (q (w 0xd8c0fa8a570a7d 0x295e2af862d0c5e 0x18bc22882790a7d 0x18ac4bd44518c5a) (w 0x150431e845e92f7 0x14c422b863e98b7 0x18c413d8c5a8a63 0x1134318497b92f6))))))) (q (q (q (q (q (q (w 0x25ec29982790c7e 0x182c44984510a62 0xbb459c832b153a 0x16f42dd807714ae) (w 0x18ba228cbd70bb6 0x7cc08b85610566 0x114430689ef1126 0x176c2de85bb00ee)) (q (w 0x14ec1b2854088a3 0xfe42538a9c8a67 0x295e17b837892f7 0x78262dc3930ed5) (w 0xcac28c811302da 0x31762de85bb00ee 0x2e9e3278393174d 0x14ca62fc6e70fb9))) (q (q (w 0x2f5c19582ed0b02 0x5a429f4c5d98ba 0x10e412f81170ac6 0x14fe0f982e7067e) (w 0x115c630c5810c7d 0x318c2c08b1698c7 0x2f5c22883bb0a7e 0x1dc62e860b1126)) (q (w 0x318229fc5bd0b76 0x16ec29f8a9d07f2 0x25ec59a453f97ae 0x14fe29f8bd70b76) (w 0x248c4bdc14d0c15 0x5a408b82ed0a2e 0x115c5fb854117f2 0x15d41fc8a9d075e)))) (q (q (q (w 0x1dc5eb853f086e 0x14ea22bc5bd0b76 0xd2a29fc5750aba 0x15041438047095a) (w 0xbb41db853b031a 0x7cc08b81690a66 0x1dc306889313de 0x18fc2dd84570b7a)) (q (w 0x16ec2988a9c876f 0xa1c2548a828a63 0xba429883bb0c7e 0x150429d818d076e) (w 0x45c44981690a66 0x115c4f7860d03e6 0xede2de85bb00ee 0x98222bc6430b1d))) (q (q (w 0xe4c1bb4531812e 0x214e32788529507 0xeda58bc0e1050d 0x310414343b78b02) (w 0x1b1a5fbc5330a76 0x199617b8a750cca 0x263e149898f0cf5 0x18dc2368a3f0891)) (q (w 0x197c3434a3f8c72 0x384144415f82be 0x1f2c16687b68cbf 0x68c2c281348d0f) (w 0x229c3974c41834e 0x69c4f581a498bb 0x318e1d58a1a93d7 0x25e2632c2a7022d))))) (q (q (q (q (w 0x31a64c18c6780aa 0xa1a635c163022d 0x3741434c6d91c6 0xa1c5ff89ea98df) (w 0x19f2639c16318e3 0xf641e4467d830a 0x31ac1434c7588a6 0x254e4a985fc98ef)) (q (w 0x1cf631b873d0bf9 0x31e62bd81b913d5 0x89a63dc1090ed1 0x1cf263ec12d0132) (w 0x223a39ec54509ea 0x692447c5bd1512 0x5944bc4c7f8af6 0x6e463f857b0352))) (q (q (w 0x320e20c87da9903 0x2dc56d4c858956 0x1cfe39f85fe990f 0x13c411381dd0995) (w 0xb343d8858518ce 0x322e585830c9913 0x32363ef82f70fb5 0x12b43ed82f70fb1)) (q (w 0x7ec1414c8f8956 0x5340a381a49923 0x24aa64ac1171927 0xf641e24c978566) (w 0x26464c885ec9933 0x31ec64dc2c90ecd 0x6ac0b38960993b 0x32860ec8c9c993f)))) (q (q (q (w 0x89a651cc6b0511 0x171c39e4ca19942 0x1de43ba87710ee6 0x3022652c77b0eee) (w 0x329e2b38c098af6 0x59c654c5610a75 0x328c64e4cab8b02 0x93c1228ca1042e)) (q (w 0x58c4c18286993b 0x18f4651c1171943 0x319c12782450206 0x327463d82c90ece) (w 0x32b61658764993b 0x2c464e8caf98f6 0x32460f98c90993b 0x32c60a681470345))) (q (q (w 0x32922f5c9910bd5 0x26463b1877b053e 0x3296235846d0f59 0x27542f5862f1321) (w 0x6240828767012a 0x68c2c08585030a 0x140968c790356 0x327463d82c90452)) (q (w 0x26466578253048a 0x1d9a659c0dd0ecd 0x32cc0048cb581b2 0x32de1648cb49967) (w 0x264465b8a951935 0x32724c8cc9d18f6 0x2463d82c9196a 0x26464c8805900aa)))))) (q (q (q (q (q (w 0x326e1278245022d 0x93c1228991022d 0x9141278c6b195e 0x31ec1648767195e) (w 0x321c1dd80e69323 0x1463e81e5020a 0x12ac31f4c7b848a 0x2a4113819d193b)) (q (w 0x32d61218116995f 0x32be0048073195d 0x1d420580cb182d 0x161c0d380a90956) (w 0x1cc113812f061e 0x1d4208840b063e 0x12ac0548caf0012 0x18dc62d84b8982f))) (q (q (w 0x4bc4d04c5b8c72 0x1cc1138c1700b6 0x2a4255800900ea 0x2f5631b8bd4982f) (w 0x305c06689910219 0x249c63c8116995f 0x69a65bc045000e 0x103c273830f0b0e)) (q (w 0xf5c21f44e79122 0x2e9a273c89109ce 0x1e9c3ce889189ea 0x202265cc7ab0f46) (w 0x20443f6880d1122 0x31e431c8cb917aa 0x150c448c0bd025e 0xfec1c18117031e)))) (q (q (q (w 0xec06680070826 0x51c27383a501be 0x2a401f8045008e 0x1fda63cc9910956) (w 0x135c25b84f50726 0x1b8c36e87010dd2 0x32e631c8637088e 0x32ee3d584270ef9)) (q (w 0x1e2265cc46d1971 0x32e465ec811084e 0x20fc4228cbf9976 0x45c0c785431122) (w 0x4bc0d389ad0af6 0x139c63c840f05de 0x1c05e8991074a 0xec0668047008a))) (q (q (w 0x9340a3811901be 0x32bc16e82e10486 0x12ac0548c17007e 0x4bc4d689a28077) (w 0x10fc65b80a90956 0xec2058411063e 0x51c657824d0486 0x2a460b80471322)) (q (w 0xb84086403b8956 0x33401d84e78346 0x264460b803f008a 0x1dd40618cb88077) (w 0x41c12685a30ec6 0x30ec3b4876f0ee2 0x6840cb830f163a 0xbbc1138119025e))))) (q (q (q (q (w 0x2e5c1d283bd00ee 0x2402d840b081e 0x12ac054888b00aa 0x30c5ea403f8592) (w 0x22461d283bd0ede 0x268c58ec5850c7d 0x1da408387631122 0x222c02a800900b6)) (q (w 0x104c16484ab0152 0xee01d8767007e 0x99c09681f3044d 0x16040b9403f9322) (w 0x51c02c81a30352 0x22460018111029a 0x10441f08303087d 0x252c1dd85bb0816))) (q (q (w 0x16408181a901ce 0xb8400280030956 0xfc6148991020e 0xec00280a91122) (w 0x2e201fc03b025a 0x2e62078023085e 0xd440c183a110ed 0x252c2c38b9b02e6)) (q (w 0x68c0d4857b0b02 0x2e6c1a8887697ab 0x62464f85811296 0xc0c5ea81c50742) (w 0x2e407680d101d6 0x1640818003021a 0x18142dd40b98956 0xc1c05c40eb8816)))) (q (q (q (w 0x4b459781171902 0x224401f824d048e 0x2644054803b000a 0xb343d8403b8956) (w 0x1d9201fc8830f8a 0xec3b380b9859a 0x21de2368798859b 0x167a448c5851345)) (q (w 0x51c09a4bd58ab2 0x305e0d381a500b2 0x268a1bac33506e9 0x7ec1404c29877e) (w 0x3104170826103e6 0x3cc004816b1962 0xb344c880a70152 0xe4c51f4c7998ce))) (q (q (w 0x32b66568768995f 0x15ec19a8caf0ee9 0x12ac183863f0ed6 0x2f40b683078ee6) (w 0x3843b780cf0ec6 0x69c2c08306995f 0xb843b78763195e 0x37405e8009195a)) (q (w 0x31e408180cf01c2 0xc1e1668c670956 0x4b4113827f09cd 0x37406783070012) (w 0x26446338c790206 0x45a183c2cd0956 0x66c14444e78562 0x18fa63cc1d9044e))))))))) (q (q (q (q (q (q (q (q (w 0xb741438caf833e 0x31e43b282cb0ed2 0xc1c06c80a10206 0x40a166c2cd0956) (w 0x31e6053830780b2 0x24e46054cb78956 0x38465b8009077a 0x24e60b6816b0956)) (q (w 0x302e3f082cb0f75 0x89a65cc5c70975 0x12fc37e4cc1825a 0x33162c08bf29987) (w 0x45a663c945022d 0xcd43b94cc984ae 0x32d61248cb49997 0x32943d0847d1025))) (q (q (w 0x33362e38820994b 0x333e3bd85c70eed 0x334631c86370e7d 0x334e2ba8577098d) (w 0x18ba66ac14d128d 0x1b4c5da4cd78bb6 0x336625f87b88da7 0x292631c86371491)) (q (w 0x5b466dc36b0add 0xa0a66ec6310c5e 0x13041444cdf855e 0x33160b68cc48983) (w 0x33863ef82cb0f71 0x150235ac5810d69 0x17145504ce382da 0x1edc16587dc9543)))) (q (q (q (w 0x1fa416587c299cb 0x33a6165876899cf 0x18c2675c16d1925 0x6a266dc62f19b6) (w 0x6a2676cc430262 0x18f4677c017003a 0x33c6112822114f2 0x6f4679c1b9022d)) (q (w 0xd9c23f848a99eb 0x31ca67bc3e315ba 0x33e60c681890b02 0x132429fc1670a7d) (w 0x33ee0ee81d1022e 0x183467ec32b14c1 0x29843084cff8c16 0x33fc2f783e105d2))) (q (q (w 0x7b41ad89c89a03 0x18742c78179027e 0x272632185910c3e 0xe7e1cf82e70741) (w 0xe721d0c5db0791 0x6240d24d0385d6 0x12da682c63d0306 0x1040b94d078726)) (q (w 0x4446498d098352 0x1642685c14d028e 0xaac1714d0d89ea 0x156456a89769a1f) (w 0x142e2bb850a95ab 0x33de3178cf70c65 0x344628485770b3d 0x16842d285770a35))))) (q (q (q (q (w 0x179c157862e9a27 0x345e2ac862e9a2b 0x21d268cc3350891 0x18c243ac6430a8a) (w 0x2ce45ef4d1b857e 0xcac18f88509a3b 0x347e28884ea90a3 0x18fa690c4650c65)) (q (w 0x18f41c24d238b06 0x9345bf43838706 0x19143258830870b 0x194c1198a9e9a4b) (w 0x12fc432863a9a4f 0x23e61d588f890cb 0x1842694c57b0c7d 0x4b40114d2b849a))) (q (q (w 0x1e4a696c059014a 0x1e1a697c4190836 0x1dc0f24d31884e 0x1da2699c1f90b6e) (w 0x34c44024d358592 0x34e61268d379a5e 0x32fa69dc0f70c7d 0x89417783a50232)) (q (w 0x34c401d840f0816 0x34bc41f88450ef2 0xcd4412403b8826 0x23342248621197f) (w 0x341c37486eb0dba 0x1faa698c6390c6e 0x1dd269ec7850836 0xaf46528d3d1a62)))) (q (q (q (w 0x102c17181170516 0x34cc091819903f2 0x2a1411282230b8a 0x41c079803b049a) (w 0x161c31e80bd0826 0xee2c2857b0b02 0x34ea698c1f90441 0x34d405c82690076)) (q (w 0x102c69982228077 0x20443fd824d150a 0x3cc07b84270836 0x9a4209803b0f12) (w 0x201201dcd350172 0x4b411282cd049a 0x3cc06d80df0012 0x1e1a69dc4270836))) (q (q (w 0x894166824d1a5e 0x36c06f8009025a 0x2412697cd3b01e6 0x1c742c749058b0a) (w 0x2e4697803a9a77 0x228c30f403b9a6a 0x101c1908a3a9147 0x1cb438084d49a5f)) (q (w 0x102c02a88b88e5b 0x129c054888b196e 0x2ade55b84d49173 0x1e4269fc41b0f19) (w 0x19943c74d418836 0x1db420d8d3d0f16 0x45c0c5804b0662 0xb8c04f82030012)))))) (q (q (q (q (q (w 0x6840cc819d0206 0x4b431f85870af6 0x129c08c8123025e 0x34dc69584f3150a) (w 0x104c05c803b1172 0x1774248418b9a6a 0x79422e89f30bb6 0x88404f81f91a66)) (q (w 0x129c083818b044a 0xec45c8d37150a 0x104c05c8d3504d2 0x104c45c8d37049a) (w 0x62e01d8d350172 0x2e02332c2cd1a71 0x32dc205822300aa 0x22e605484ab1116))) (q (q (w 0x40c11281a10c7d 0xb7c4df82c49703 0x34e646982e2937f 0x7e40f285db137e) (w 0x131c2e14d43843a 0xb8c4c185811a8b 0x233c2ee81b7078a 0x23cc4c181169a8f)) (q (w 0x23e26a4cd010af6 0x34f43c4878b05ee 0x32946a086390836 0xe2402583310eda) (w 0xb9c5a58009009e 0xb8c53081990322 0x352408a820311e6 0x34ac62981230106)))) (q (q (q (w 0x8840978d47014a 0x3e413481071a86 0x34dc5428b81013e 0x2e4332803b1172) (w 0x62e2098d350316 0x18fc0cc899505c5 0x884091818b0bce 0x2e0404f80f91a86)) (q (w 0x34dc542810704d2 0x34d401d86651172 0xb8a0c5c4130172 0x45c47cc1b7057a) (w 0xb8a5a5c1f914c3 0x352446781b71306 0x88c09781f91696 0x3f407d8919044a))) (q (q (w 0x34dc542818b0c7a 0x2e420986651172 0x69201dc03b1a6a 0x19d419d40418082) (w 0x88403781e48317 0x48c08b433b844a 0x106412d87da8ccb 0xc8c30887e7190a)) (q (w 0x4b401482e7065e 0x25420982250246 0x183464187e68ceb 0x244c1ee83e715b6) (w 0x104c08286750176 0x264401f80950446 0xec16482690212 0xf7602b8c228077))))) (q (q (q (q (w 0x2e0a020c0410351 0x1844497860b07c2 0x53c0a581a88ceb 0x244e473888a9173) (w 0x20e2548c2e71521 0x24ba5a5c2e7069e 0xc843084b818a2a 0x27c48f4b83880e)) (q (w 0x245602a8914923f 0x364611c1d50509 0x321606e85009907 0x35061718191050d) (w 0xa946418c850011 0x352e17b88869a8f 0x170c1fa82f7120d 0x1db404483f3074a))) (q (q (w 0x12d437486cf0ed6 0x34da6a6c6390c6e 0x1d926a7c4130c22 0x2fd46a787611a9a) (w 0x2f8c2634d4d97c6 0x5b413c8d4d1aa3 0xa9c15581a7194a 0x12b4083810905be)) (q (w 0x350431e84a70956 0x351c06c891f0206 0x18f448a4d418012 0x374642810305be) (w 0x85c5f181349a8f 0x3dc6508285128a 0x40a6a6c1470c7a 0x350416e8d4d11ca)))) (q (q (q (w 0xcd46614d419a8e 0x1ecc3df82f71987 0x330c3ec47bf8f6a 0x1efc1658c8f0fca) (w 0x33840ac816d1816 0x45c0a28127034e 0x18f408c888903aa 0x339400484ad0956)) (q (w 0x12bc2224cc3894e 0x1b5c372873907e2 0x351e19a86390d96 0x1fa43f3846514b5) (w 0xe4c2a284f50d8a 0x135c2a1859f0fc6 0x351c38887030a56 0x12fc3f285c3074a))) (q (q (w 0x33845fa8c8f0dfa 0x1f6c31e81190c72 0x12b43ec83350956 0x1f9a37ec4a719ca) (w 0x1b74306874b0d42 0xe941e1844507ae 0x16f403c8ca50fca 0x80c10082ad0fd2)) (q (w 0xcd437e8be3055e 0x12ac31c86370fb2 0xa2c2538ce5095a 0x302c0c88159050a) (w 0x1bf648f828902da 0x183437488c90969 0xf0c22283d70dba 0x8042de8079074a))))))) (q (q (q (q (q (q (w 0x80631c86370406 0xe341c985a30f79 0x1efc2e183a50d8a 0x45c5f1814b19c2) (w 0x1ed43d983350402 0x18e437e82cb09fe 0x12b4255863d0232 0x56414284a719ca)) (q (w 0xa240b68c0b0322 0xb2c3d94201923e 0xe9435887d909ff 0x80c15685bf194a) (w 0x12f42658d51055e 0x5640b68c0b0402 0x339466182850512 0x350431c8009123e))) (q (q (w 0x3dc65084ad094e 0x130448a42018c7a 0x3284100816b190a 0x331a100c63d01ee) (w 0x80465084c1828e 0x80647381030c7a 0x13fe45d858709fd 0xa14143816b14f1)) (q (w 0x144c2f482ec8d63 0x1b1617584388bd3 0x6242cd46fd85ce 0x1c461fe8a9a8b37) (w 0x31d23dac3e3187d 0x128c21847bf80ea 0xebe2ba83ae8863 0x29f2477c58111dd)))) (q (q (q (w 0x12ac4454a7d8aee 0x29ee2548a7a9117 0x31224d3c643134d 0x19043504a9b894e) (w 0x266e321899a8d43 0x2fea5dac49d1769 0x15d45ea4be38b0a 0x2fee2c18c2c97ab)) (q (w 0x1ce2616c0ab1981 0x127c58a4739893e 0x21be254886e962b 0x2f325e5c6411795) (w 0x126c5d34bcd8592 0x224631e8890974f 0xb5261fc64f1a0d 0x10bc5c14c498ca6))) (q (q (w 0x2a3e2548a8e9707 0x2b2a598c0051661 0x127c3ae4acb8c9e 0x28662c38a188ebb) (w 0x96a1eec00307b9 0x4445c0425b8956 0x219e32488669703 0x2bba4fdc64113f5)) (q (w 0x193c3a94aef8942 0x2b7e3248ade8ea7 0x28e2456c6471159 0x127c5454a398936) (w 0x22a632588a89517 0x24b21a1c57f0685 0xb245104c75895a 0x263e164898e9443))))) (q (q (q (q (w 0x349a535c64b14d5 0x194c4fe4c858596 0x1d6e320875a9983 0x2a0236cc64d0db1) (w 0x190c4e14a818956 0x287e3278a1e9387 0x2bb255fc499157d 0x126c5414aed893a)) (q (w 0x22462c388909507 0x2b8261fc49b187d 0x160c5474ae18c92 0xf7625483dc951f) (w 0x244a60ec0071839 0x126c3a949138956 0x280624f8a008ea7 0x23ea578c57d15e1))) (q (q (w 0x128446148fb893a 0xd0e25283429187 0x2882252c05b18e9 0x191c4c74a218c8e) (w 0x31d60018c7a931f 0x210a57ec64915f9 0x60c2b74c7b8522 0x73401b86909987)) (q (w 0x111402f808703d6 0x2ed42d885ab088e 0xde31c84bf0756 0xd3a0e6c92916fd) (w 0x26721a7c04708aa 0x4b459746919512 0x2bb42e38878933b 0x25764ae81a290f3)))) (q (q (q (w 0x45a663c46508b9 0x30c6314ce19172 0x1352631c03b0c6e 0x24a41714d07897e) (w 0x842718bf49a4f 0x18e431b868889c7 0x48c02a8be68d13 0xae41714be79232)) (q (w 0x2f9c08b8d418486 0x5ca5f3c5670ab2 0x10e45424d478306 0xbac022851b1116) (w 0x60c2b8817305ce 0x5bc55380088ae3 0xb8c10181f50ae2 0x4b40c181170486))) (q (q (w 0x6a40d388b9025e 0x18fa2b8c0b904d2 0x2f9c2b88aa781fa 0x4242bd85a30b42) (w 0x15c61c680b904d2 0x2f9e0d280411a8d 0x45c6a3c24305c5 0x2a5e19a8a969a9b)) (q (w 0x135a2b8c5711a69 0x27c4fc4d5185ee 0x4b40b780089aa7 0x355663381a9034e) (w 0x129c64788790fb9 0x14d4275863f0fbe 0x2f542cf87e70fd2 0x45c3f2815304a2)))))) (q (q (q (q (q (w 0xb340f981dd0fb6 0x313c11381670452 0xb2401d8637034a 0x2e404f80070af6) (w 0x136437c84c290f3 0x1b3c41e800d162a 0x12c451686e90d86 0x245a006c6390c6e)) (q (w 0x15644bb8bd50c06 0x34232846b0fd2 0x129c64787d90fba 0x15ec2b8803b095a) (w 0x1f7c09181190a3e 0xb343ed80b9025e 0x362bd863f0592 0x88a37cc3610695))) (q (q (w 0x4bc091800d19f6 0x2e404f805d10f2 0x17619a88c2801b 0x1ce243cc183122d) (w 0x129438187d90d96 0x1f842798c5309aa 0x167c3ee87df07d2 0x1f840038005097e)) (q (w 0x1f7c2bd81a90232 0x167c30185bc9187 0x2aa40ee899104ce 0x129c45f810292ef) (w 0x60c4bb87e51186 0x48c0b984c7022a 0xb240d481a7025e 0x14134857b0ae2)))) (q (q (q (w 0x3405c809f000e 0x13cc5f3859e9187 0x12fc26c84d30232 0x1bfc00687e10af6) (w 0x15c402883790d8e 0x230c02d87d905ee 0x25de31c82c904d2 0x25dc3f281dd0b85)) (q (w 0x1b1c46083f1074a 0x1f7c26382f706f2 0x15c405c803b0c72 0x16c3ec8051001a) (w 0x2c2a363c2c91186 0x89c18681dd0996 0x16c363812f1912 0x15ec16483e91186))) (q (q (w 0x3405c809f000a 0x40c02d89a2801b 0x313c03b8073025e 0x1f6c16684ab0446) (w 0x14003809f001a 0x1f72006c0b90592 0x18dc08184a7142e 0x18fa363c2c90076)) (q (w 0x1ce43ee88c3894e 0x20c1fa86d50d92 0xec31c82f70d8e 0x1f7c6aa87e10ae2) (w 0x11444587db025e 0x69c0d4812d0012 0x3463380b90af6 0xe6c4e745718592))))) (q (q (q (q (w 0x15c43ec439b935a 0x114024888b0736 0x69c097812d0012 0x15ec0068c670352) (w 0xe72006c0b90592 0x3ec31f439b8d8a 0x7d411145718af6 0x1b1665a811705c6)) (q (w 0x24640d381650ae2 0x15c6006857b0172 0x60c4c186bf122d 0x6a40978919034e) (w 0x3ec36246c78af6 0x24642b886c7189a 0x15c600680b90af6 0x32d4362cd53022d))) (q (q (w 0x3436389190012 0x11405c81a9025a 0x362b8857b034e 0x15c63fc82f71039) (w 0x892006caa70019 0x15ec00646c781f2 0x1b5600b8224801b 0x25de112822114f2)) (q (w 0x2c0a4e7c1a90082 0xb1250bc6390c6e 0x1da4555810718d2 0xb2413485db0406) (w 0x91c5214aa78172 0x2aae0978cfe9487 0x2a9c69a824d139e 0x34d2553c0b9001a)))) (q (q (q (w 0x2a9e05c8aa70d7e 0x2c0e04f81dd044d 0x2c562528b4b0621 0x34025f3c0490cad) (w 0x4bc0918203132a 0x93435f89cf1556 0x2e40068aa71a6a 0x9340d086c6939f)) (q (w 0x11b463141a18172 0x48c4ca8d488d8f 0x934134833b0b0a 0x1dd2553c2030172) (w 0x285c4034c4d98b6 0x1ba436783f30f3e 0x170c1d28639189a 0xec04180a9043a))) (q (q (w 0x18843bd4c538172 0x1bac4668637194a 0x314c08188bf189a 0x26fc2c3894b025a) (w 0x17141018aa70bb6 0x2e431e803b04d2 0x68608381a10516 0x2a419d8bd70871)) (q (w 0x2aac28c82250226 0x182c19585851296 0x4240d088bf950a 0x1afc05c824d04d2) (w 0x6864e780b9001a 0x1da24dfcaab0449 0x14720d0c2c90342 0x25e228ec4eb1616)))))))) (q (q (q (q (q (q (q (w 0x32d40b384cb03ba 0x89411382490a3a 0x2e469a81a1001a 0x16140d48041034a) (w 0x273c00b8958939f 0x2e42c281a90082 0x273e01d8c5a92b3 0x273a553c95b044d)) (q (w 0x13d43008745114e 0x1dc4114803b0c6e 0x16c3ba81a10ef2 0x25dc0d48959001a) (w 0x25de02081a90172 0x316a4e7c00d0ee9 0x13d43008745114e 0x68401d87790c6e))) (q (q (w 0x273c2c389590ee2 0x25723a2c9770452 0x1d1411282e301f2 0x160469a80b904d2) (w 0x18dc6a5474592ee 0x1db4629c393189b 0x20c3b8803b0ed6 0x68c02281031116)) (q (w 0x2e44e7874500aa 0x25dc2c3863d12b2 0x207427a88308e8b 0x1d14097877092b3) (w 0x11b43b749778172 0x23c425a80db18c7 0x24381809f114e 0x69c177804909ae)))) (q (q (q (w 0x16c2c38bed135a 0x1dac3b184f5095a 0x18dc3b883930ef2 0x4640d0803b0c72) (w 0x2e43a2812f025a 0x1dd41c68d35020e 0x13d43b8400d801a 0x4fc0f7867281b7)) (q (w 0x16542c7860102f6 0x1bbc37686671092 0x18e431b84b914d6 0x1de427a82c90076) (w 0x273c00681a112ee 0x6864f38a9c801b 0x22282caff0a09 0x19ce627858f825a))) (q (q (w 0x1dbc061846d16d9 0x19cc08383450ec6 0xec31c86370d8a 0x1dac0dd81b70172) (w 0x26b41708331001a 0x341c98d350ed6 0x1b143394703871a 0x1d16101860a8d8b)) (q (w 0x25de30581f90445 0x8824d6c1d30441 0x273e0e985df1556 0x15ca38fcbeb0e3d) (w 0x20b22b9c53b0a66 0x1652535c81909ea 0x6b401d86370e3e 0x13c238fc703001a))))) (q (q (q (q (w 0x27dc3b44aff9916 0xb2600680b90592 0x6641108d43117d 0x1c2c482691186) (w 0x41c05c8103012a 0x34d4253805501be 0x257a45fc2c9001a 0x206c62687f70b0e)) (q (w 0x199c2ca84f31206 0x221c25c82ef0dde 0x40c04188bf100a 0xc02a80df1116) (w 0x2e401d86390c6e 0x129c381800d035a 0x257e0798224917f 0xb2405c88bf0d89))) (q (q (w 0x3469a81bb036e 0xb2436280b8917f 0x3469a81bb036e 0x182c1f084388d8b) (w 0x27de05480951a56 0x27dc2798ba50b29 0x6b401d86390c6e 0x34d4164800d0e06)) (q (w 0xe9c3f649f78172 0x15c417b82fb0a9e 0x18e41f983f5120e 0x277c51f87fa85f7) (w 0x249419882fb0f3e 0x8840c881990096 0x2d0c18f81f91206 0x164c2798d2b0c16)))) (q (q (q (w 0x1bbc36786670b2a 0x18e431b84b90dd2 0x22fc38181ad0076 0x2a40418055005a) (w 0xc4c05c8589139e 0x41c4fb82e7009e 0xb240dd86c5022e 0x3cc69a800d036e)) (q (w 0x2aaa016c77901f6 0x8941118779160e 0x34d40db81bb005a 0x162400680b90592) (w 0x1e8c3638808805b 0x165427a8a6b0ffa 0x18dc35c86ef0cce 0x17cc381800d035a))) (q (q (w 0x18fc25384ab005a 0x894111819903a6 0x2e41218107183e 0x6ec0db8117001a) (w 0xcd4225404b801a 0x12e0258d34809f 0x16a4164c5c10eed 0x87408c84d5097a)) (q (w 0xfcc1d2883d0172 0x12c041871d0d9e 0x1c7c2e2803b0c72 0x2e40978771005a) (w 0x2e4097802d01b6 0xbec06d859485f7 0xb438181ad0c6e 0x1db405c800d025e)))))) (q (q (q (q (q (w 0xbee05c804b0152 0xe9e40185c7100d 0x229c31c86370971 0xec31b85950e4a) (w 0xee381800d035a 0xec27a85850ee1 0x36c01d46c5805a 0x26b4265403b805a)) (q (w 0x2408b86a30486 0xbec362803b0a3a 0x29469a81b70376 0xb42f9804b013e) (w 0xb600680b90b12 0x88a01dc3350a59 0x6fc3ba404b859a 0x36016800d1a6a))) (q (q (w 0x22016c279043d 0x48c10f40b981a6 0x1b16006876685f7 0x88a363c1c31311) (w 0x14d42cf4703813a 0x200e0ed888e8e3f 0x18fa447c5670c65 0x17ac5be48bf8946)) (q (w 0x60c14149258ace 0x109c23e8cd09313 0x12fc55b861e935b 0xa0a4e7c6370a8a) (w 0x45a4efc1a3042e 0x6dc5bf49f7923a 0x2ade1ed85ee9557 0x2db641585c7104d)))) (q (q (q (w 0x2dfe3d584731021 0x24745d2c19105c5 0x24f42c8491d854a 0x18dc25f84f50b5a) (w 0x2fae2e387c0927b 0x974634c1bb05c5 0x322e27a85fc9913 0x323e0b6858118e1)) (q (w 0x14f265ac3bb0b75 0x76c14147278e4e 0x33ee00f822499a3 0x740948b690445) (w 0x34ae5c986ba803b 0x34d60378cef0011 0x254a6a1c5eb0c5d 0x198c59449538c6e))) (q (q (w 0x18e431b8a269653 0x104418f89aa8c73 0x114c1e249ab8816 0x350c5d985ec9a93) (w 0x35560ff8bb399b6 0x184236ac0190da9 0x17ba6abc327064a 0x88a6acc1db039e)) (q (w 0x1b60ec828100da 0x273a2a0c5810a81 0x350a4e7c5c709ea 0x14ea6adcbb30312) (w 0x88a6aec5730312 0x4bc1104d5f8146 0x331e1d28cc69ac3 0x2dae1118b6b0449))))) (q (q (q (q (w 0x358e320874d0d41 0x1d2c2238aa10c41 0x2a8643e885b0dca 0x1a8625a88a10d41) (w 0x2ae26b2c1bb17c5 0x12a431f4ab990b6 0x182c5e486109acf 0x35ae12e85111ad3)) (q (w 0x182a6b2c16d1ac9 0x2a460f4d6d84ba 0x35c60e582109adf 0x3252451c8a30b59) (w 0x35b46644c959922 0xf6c51a4cc98c16 0xa122f7cbc90bde 0x2eac0044bc9855e))) (q (q (w 0x35b6130860c9757 0x892503ca070c61 0x2ffa6b9c24f0246 0x27941114d7582c6) (w 0x70c1714d77844e 0x7460e882209af3 0xb8c31785990c15 0xb8c0e08d7916c6)) (q (w 0x28426bcc8ab16c7 0x145430586270af6 0x182a508cd7916c6 0x1743e44b638bb6) (w 0x1f3c3e987cd0f96 0x35e621a861280bb 0x2842563cac70a0d 0xaac1414bc19782)))) (q (q (q (w 0x25ce2ba89729af7 0x18ba6beca231421 0x5640d24d7f8556 0x232c2594d818232) (w 0x12ce044841b176a 0x28442cf860316f9 0x2f046be82bd0382 0x192c3344a118af6)) (q (w 0x35f632588629783 0x69a61bc00d186d 0x360e001801902e6 0x3616213864b0961) (w 0xeec4f989ab08b9 0xcac2184d878946 0xc9421843218642 0x190c31d4325863a))) (q (q (w 0x343794431801a 0x36260eb8af68de7 0x3342654c1691951 0x9341104d8b82d2) (w 0x2f0e2888bc29b1b 0x2052619c3ab1865 0xde41bb82f7066a 0x2a7e11a8a9e9b1f)) (q (w 0x45c5b4891d0441 0x36461718aab0376 0x364e14182170349 0x16fa59fc259167d) (w 0x4544db4d9583b6 0x365e0978d04936f 0x1aca6ccc1250351 0x8fc6244d9b88ea))))))) (q (q (q (q (q (q (w 0xa6e14d829c9b3b 0x1cda14ec3951635 0x11e427d4b1b9726 0x2d365a686689b3f) (w 0x368623c84750d75 0x17560f78b1b0ba9 0x366a512c4231449 0x2641124d9b88f2)) (q (w 0x36962d3833a9b47 0x22282c1430a09 0x440904ced99da 0x13ac45c851c8243) (w 0xe601c86829b4f 0x69a341c1671485 0x36ae4b88da982de 0x36b60ee8a4d0b85))) (q (q (w 0xa8a6d7cc4315fd 0x66c10042a3868a 0x36ce284860a9b63 0x160426281271a3d) (w 0x34440c1892e9a3f 0x36de27d84d49b6b 0x36e62e18a890789 0x148e31185230891)) (q (w 0x18326cdcd9b021d 0xa26ddc5df04ae 0x7cc4794dbd865e 0xca42d14dbf83ea) (w 0xe546954329865e 0x370e00c8bf49b83 0xa826e2c00d10b5 0xf3c2ec4dc788da)))) (q (q (q (w 0x197633f865c9b93 0x19fe12f85150c25 0x261a6e5c4350c21 0x176c3184987801a) (w 0x1a9434d89869b9b 0x20e41d183868d37 0x15ec5ea8d0a8747 0x19246454dcf82a6)) (q (w 0x3423686689ba3 0x136418b85069ba7 0xdac176431789aa 0x12c2283c5a11246) (w 0x37242d849238846 0x13142284dc98b5a 0x375e03b81e09bab 0x16826ecc5e10c61))) (q (q (w 0x141a6edc5590aea 0x1b6c214450787be 0x62429e44298cf2 0x15a459b46db82fe) (w 0x34d22b4c5a10b46 0x4bc60f82210082 0x33fc0fc8d00966f 0x37760fd862e9a6b)) (q (w 0x37726e7c1bd1b9d 0x1046784ddd83fe 0x377e25f85b099e3 0x37862d08aeb19ed) (w 0x297a6f1c0910011 0x297e46c8b630656 0x2d8c6e6832b15b9 0xcac3064de591b2))))) (q (q (q (q (w 0x2d0e5a185e70a32 0x2bda528c15314a1 0xf4c2eb4de783a6 0x155a1e9c5fd0c02) (w 0x1c34296435986b2 0x8822abc4bf1452 0x293a2ebc1f503f6 0x48c19d4a4f82fe)) (q (w 0x19d633a859e9bd3 0x1e5a62fcc5f0fd1 0x6141634deb846a 0x20c423588109bdb) (w 0x3560b580d49bdf 0xb1a6f8c6e70edd 0x37ce14282890302 0x6b402881190351))) (q (q (w 0x37de235876e9beb 0x2ea2b1c5630a79 0xa7c3ce4df98826 0x37f628a86749bf7) (w 0x1dba6ffc4a70f41 0x145c3084e01894e 0x6146884e0385da 0x19143bd4e05831a)) (q (w 0x382620c87789c0f 0x11f43bd4e0b896a 0x382e7058e0d8ec6 0x1dd20e1c1c31bf9) (w 0x13ba707c76b0726 0x75c3bb4e118a22 0x38560d688429c27 0x182c1ef832b0871)))) (q (q (q (w 0x11ac3694e178c1a 0x2ae62358ab89c33 0x1a364b2868d0efd 0x25964b2899f0f05) (w 0x18324cfc41b0ec1 0x2a7270dc5e704b2 0x176c5b84e1d8bb6 0x387e329876896e3)) (q (w 0x2b7417685650c65 0x388e254876c9c43 0x2622712c2350ef1 0x326c11149898566) (w 0x2c661598b189c4f 0x223a714ce0f0cd1 0xf9c040488f8566 0x123c61f406780ce))) (q (q (w 0xcd442a40818726 0x123e6fb877a87cf 0x1aea42ac4ab0ed9 0x389a23bc47b08ee) (w 0x123c25a4df796d2 0x38ae0e386f29c4f 0x1e72716c2910ec5 0xcea717c7ed0186)) (q (w 0x2ec416a4e318256 0x71c381447788ee 0x14243084bb18452 0x18841ae85529c67) (w 0xd5422445538c3a 0x11a451486690dbe 0x38561458e149c6b 0x184271bc28b031d)))))) (q (q (q (q (q (w 0x121c2b54e398a2a 0xc187456b8582 0x35666ac860c9c77 0x18f40a9814709d5) (w 0x38fe0e586f29c7b 0x390625684a70fd9 0x32232cc6590cdd 0x1e92064c65b0ce2)) (q (w 0x18f46d7465b866a 0x19c631e8bf28cdf 0x6825f9c4a70f6d 0x68631786310a6a) (w 0x248a61ccc391a85 0x97c71c49238722 0x9642ef860c9b5f 0x390e0eb82849c73))) (q (q (w 0x376c2ac832719ed 0x15143f9432797aa 0x37ac3d54bd58fe2 0x1ecc11a87f69bb7) (w 0x3916256876a9bd7 0x391e0e583ab0b61 0x265a63dc65318f5 0x6344974997871a)) (q (w 0x11ac4054e498b3e 0x2d8c3bb4e4b904a 0x16f403b88929c9b 0x375c2de4e4f8b76) (w 0x381408b4e518b76 0x39562ef860a9ca7 0x18ca230c3a508c1 0x11b43cd444f889e)))) (q (q (q (w 0x15962b28a7c9caf 0x2eca72cc14f128d 0x2492533c2ab14ce 0x31941424e5b857a) (w 0x207c645882298cb 0x322c3ea4e5d902a 0x336a645c7cd0fa2 0x16f272fc1150572)) (q (w 0x1d8a730c1f50406 0x892731c77b1456 0x2c243814e65812a 0x193c3ba4b09813a) (w 0x4542f18cda9ccf 0x39ae0e082e29cd3 0x205a736ce170c61 0x109c3fb4e6f85ee))) (q (q (w 0x109c3ea4e718f0a 0x213642684b49ce7 0x1d8a73ac2471775 0x11047134c6398c6) (w 0x1e5421388309c4f 0x39ce73987809cef 0x1fe273cc47d0f55 0x1e9a73dc79d08fa)) (q (w 0x39da73ec82b08fa 0x201a73fc84d08d6 0x20c2740c7950836 0x39fc7134e799cf2) (w 0x37c66f8877a9c4f 0x12dc73883931089 0x21864308e7f896a 0x88a741c41b0f15))))) (q (q (q (q (w 0x33c1434e8581f6 0x175e2eb833a9d0f 0x204c406820b101d 0x188a105c8110f42) (w 0x18825eac7f917aa 0xe9e4038805074e 0x23645eb85170871 0xf5421e4e8996c6)) (q (w 0x219c1cb835b1092 0x35f44fe875909ea 0x10f608a8e5a86b7 0x20ac4068e19104d) (w 0x104401089a29c33 0xe4c4314e5b844a 0x3a36247884c9d17 0x209a747cbad081d))) (q (q (w 0x3a3a748c82b13f6 0xa8c3a04e8f860a 0x21b44358a7b163e 0x14741828b85175a) (w 0x21ae0898e308547 0x20a217ec2ef05f9 0x333c42c486d9d22 0x1cec3bc87710eea)) (q (w 0x39aa5d6c85b163f 0x216c49f4e31857a 0x2f165e28cda927f 0x176c46c87110b75) (w 0x26564ca86329cd7 0x10fa5c6c2bd1719 0x3a462058411063e 0x24fa749c5db19fd)))) (q (q (q (w 0x17ac5c64e9589ea 0x1f2a74bc2bd0ac2 0x185c69d4e9990ee 0x13d4433875310b6) (w 0x143449746178726 0x7c20089e29a77 0x27e604889f88803 0x1db274dc4190ed9)) (q (w 0x340419d4e9d9c12 0xed40a48b089d3f 0x52604e840b044a 0x19dc1728551143d) (w 0x17442e982410d32 0xa7439d8859127e 0x90642d871d09ea 0x1dcc3ba85451a19))) (q (q (w 0x2db462b46998ef6 0x3332584c827103e 0x171c62a4ccd8a8a 0x205c40e8819102a) (w 0x3a8634c877098ab 0x2eb2751c5450e9d 0x2c4a752c5f31d36 0xcfe175833f157a)) (q (w 0x2af673b847d1975 0x3a9e3c7841b1001 0x1ffa754c99b1019 0x106c3e44d3f9a7e) (w 0x106c3cf4eab8f02 0x1a6462a4ead8efa 0x1db234cc667119a 0x313a757c7610836)))))))))) (q (q (q (q (q (q (w 0x219a758c0090266 0x37c6c34eb38b8e 0x1cec4cb8e789d6b 0x265e42d89fd10c6) (w 0x1f543cc85c71359 0x343c087d70fa6 0x1e1401b87ec935b 0x241c17b87f10fea)) (q (w 0xd3a75bca4907ea 0x814033434f86c6 0x12e054804a80cf 0x9d2102c00d04e5) (w 0x341384273801a 0x9d6006874684e3 0x226a3a3c4ad17d9 0x128452b489b8b0a))) (q (q (w 0xdd624f83748943 0x10f252bc4971b8d 0x45474b443d9422 0x12962c384a497db) (w 0x35aa4bbc24712ed 0x190c14e4d6b8226 0x32564a58c94853b 0x2cda512c49b1449)) (q (w 0x19246864b378b0a 0x33c631e8cf09a1b 0x2492491c64b1245 0x6046bb4925822a) (w 0x9de00682769aef 0x363a42bc64b10ad 0x1264259449d893a 0x2a7e1658a9e8967)))) (q (q (q (w 0x1b4a55cc6451571 0x12a474746d3892e 0x32ce0068cb29b1f 0x382a0e1ca110385) (w 0x12b458a44998932 0xa8e25482a2962b 0x1d1a01bc00d006d 0x346b844a98b0e)) (q (w 0x28963258a248e8f 0x346224dc49b1245 0x193c040449f893e 0x2476121891c8103) (w 0x28da491c64d153d 0x125c55c4a378c86 0xcfe1d7833e892f 0x340a54fc5871629))) (q (q (w 0xd9c2d24ab985d2 0x38644004b1586d6 0x20a458488169a07 0xf641758b209613) (w 0x1dca590c937078e 0x1afa2c8c5910a8a 0x333c42b4b2b9656 0x346663189fc999f)) (q (w 0x1b3c36e8755006d 0x1f2c74c86390dd2 0x1f343e987d50f02 0x34dc00687cf0f92) (w 0x18e600689fc806f 0x343a6b8c52f098d 0x30540c18a670492 0x299e1558d43161a))))) (q (q (q (q (w 0x34326e3c00d1531 0x11cc3cc4e0b8cce 0x371c1504e198f96 0x20445bf87d50756) (w 0x25625bfc7ab1062 0x20226e3c93f13f6 0x3a3e1fa8bb505ee 0x202206dc0db127d)) (q (w 0x68a74bc7a30186 0x884112827901f2 0xb8c08981230676 0x228a75cc2490376) (w 0x151425f81191772 0xe9a451c9cf0b8e 0x1b743aa88cd1d6e 0x39fc37486eb0d9e))) (q (q (w 0xb1608382c4874f 0x23a6091858111d1 0x40a4e7c21d0501 0x64c4ad821f04fe) (w 0xa1a5dcc19102d6 0x3cc4e7495f92be 0x319c4af812d0402 0xdc1708bb900da)) (q (w 0x2eb408481070412 0xa024afc1091a6e 0x15407a805916ce 0x2eb24e7c16313be) (w 0xb8c08b89cf006e 0x3ae4104895f1a8e 0xde0848d37020e 0x2c5c0c8816b189d)))) (q (q (q (w 0xdc752800d0ece 0x45a4afc77905c6 0x3a944d689cf939e 0x35c63b4bb98452) (w 0x2ee45d6800d0ece 0x92c17082431a6e 0x2ee60b18b1681af 0x2ee43ea8dc5163d)) (q (w 0x92c69b80d7022e 0x3ae401b895f0486 0x4bc2c2851c806f 0x3ae4265803701af) (w 0x257e0b689f6806f 0xda4fbc4190f91 0x4347403798c2 0x24fc6e38a6a8003))) (q (q (w 0x10642a286888d1f 0x1f243eb87d10f32 0x17f258fc00d0f9e 0x2c7c7524bb99392) (w 0x1de41458bfd056e 0x10642e38a1698ef 0x1f243eb87d30f32 0x285e145800d17fa)) (q (w 0x1604153816d0ae5 0xadc50b8ea49b8f 0x30fc1a187f6942f 0x20144168e7916fe) (w 0x3442d86e91052 0x371c50b82b70faa 0x3ae458e84c918ee 0x3d41404037806e)))))) (q (q (q (q (q (w 0x60c63f81a7042e 0x15ec1218917022e 0xdc36388f3037e 0xd0e12588f2856f) (w 0x34dc08389ad132d 0x23cc0df857b0452 0x2a3401b8343056e 0x3e401642b7806e)) (q (w 0x2ff40918919034a 0xdc16f82dd0af6 0x1a243cc402d856e 0x150c731800d0fae) (w 0x15ec16f828b122e 0xb7401689671a6e 0x2a340838037056e 0xca4014402d806e))) (q (q (w 0xb6084802c806f 0x21b215bc5810a75 0x247459143298d1e 0x76c4a588030d22) (w 0x66431f43438c7e 0x234c0e982210333 0x36a29dc2e1005a 0x367c4fe40db9a6e)) (q (w 0x45c2e985d102ea 0x217406d882b102e 0x343bc8d37127e 0x8a412582490ece) (w 0x14ec1a182e31a8e 0xd0c36240db805a 0x41c731453b805a 0x1f5229dc53b1a6e)))) (q (q (q (w 0x201a2e8c00d163e 0x3a6c73146898832 0x39e44cd468f8216 0x1a3c41888291046) (w 0x42c2e8885b0e96 0x318406d828b0a76 0xb658e802d0686 0x18fa06dc4f50b21)) (q (w 0xd6c40e43438b0e 0x18fc2c38e0e8a77 0x34a4016459190c6 0x174653f8220805b) (w 0x1a3e38e81c7107a 0x19cc09680551225 0x12c16681d9044a 0x73c332404b8152))) (q (q (w 0x19965558223044a 0x92417082dd139d 0xb405486650486 0x24f43478d0c8ccb) (w 0x171c25f84f50a8a 0x1f4c3e887cf0f9a 0x1dc2347c00d0fae 0x36e42d871d01b6)) (q (w 0x28a43948b090ef6 0x20744ac8d0690db 0x36e06d882f104a 0x21b60d681c710d9) (w 0x88408c80db0ee9 0x1a3c3ac86ff10da 0x36e3bc8665035a 0x1f443e788a30f99))))) (w 0x135a347c00d0fa6 0x46410e807715ae 0x21b60fa833b03ca 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,516155),(9,59485062437019035034756677438475403335),(14,6899911046515666509959),(22,623996741391966010720442646622),(25,6937420966373282454330931436748870),(27,8892402597007616712838),(28,2767272848425075695656),(29,13355924648408021327914),(31,105565600006207),(32,130853696225419),(37,118210050842687),(39,104576031423285595711594522),(46,40213893525859272070707472436092682254),(50,916177787583101432530488442964),(51,134700644655253),(54,6936818046012461760659),(64,508963938672173104),(77,8191322754810400415879),(92,842259452384067718),(100,2139948428184489377798),(106,103366643654795),(107,9150666051479267631272),(109,23021416409799551524972933428147414879597828767838),(114,4908892835657731691631724427624587),(117,616567590146589204267715207318),(135,222104838832168),(144,1324114368224616471),(158,891425031574052344718489616454),(164,4929175244354725809765855907774617),(174,13355924648406880313355),(175,2140020494574620327942),(176,3910943957747969097738),(197,262466865186226001313681178634),(204,14899617959),(208,626471413319574997075018350763),(218,504431748856512552),(225,75264524673617020665036969),(230,74960522101592658407694488),(232,828762948898177171),(256,6899834467178045816895),(258,1414163272303001626),(261,480520577804869152488502464714038332555327),(288,1427417853996285953866143969645700698966655000),(298,106115288629401),(301,118211191816345),(312,1414163272303001642),(313,1414163272302936090),(314,11585118278274758623261),(315,4722789853673566847002),(333,1842040971433844776),(334,1657393389933232205),(336,104575551798932480008347677),(337,41210976806739634230923910271968018583),(347,129758144512170),(349,9335174031209609765079),(354,9298028311794029068460),(356,1099002567986659442),(358,14429921343),(370,220457719136328),(381,828762948696875158),(382,999917324843245639),(383,6775131975356348764950071230414920),(387,122056126677127),(388,1040453574210543751),(395,891425031574052344718489354278),(400,1094502817254269129),(402,1094495120404390089),(403,1139543212648005808),(404,343045836833112708383660386748562493915192),(413,8929061902373466046630),(414,55497418992198156086805039802011418694),(415,5111766455038992325608414159487181),(417,1818831),(423,128657693171867),(428,13429788193594314154028),(429,2596455474971368998528150510698558),(431,1630361895557636173),(442,12322906976431257542726),(449,936862535504150670),(450,9187347846252058771629),(461,8006850813222993854616),(463,16107839694),(464,76473745672675772358877330),(465,72544330826977463433248910),(467,6957796175476649155420729162715466863817656560736616514776177842894323734),(468,37783396502006285545832488),(471,1085496717980950733),(472,34457559077345613054541842),(473,1094475326778867880),(475,9187577560622870315190),(489,7627107077052457967525339045756980),(494,968388282986971275),(499,12765709907790410670106),(512,119310837670039),(532,36271058496239748084465688),(534,1071983717189550250),(536,1909594969065898043),(538,136903761952921),(539,16175161566),(541,136354006220952),(542,1139543762806513837),(551,9335115473419337556156),(552,9335174031210683580598),(555,13577366650333306880080),(560,990912328102002771),(571,435582699761135632539308269503449024233501),(575,139103053766856),(582,138553297944732),(583,16913219677),(585,95),(586,827018908498869183998549639238),(587,563013731203137596),(588,12987642871347533578327),(589,1585333595462557769),(590,827014676888993628745944915982),(591,12765628834750780792858),(592,12322888959833724805134),(594,1053962173465280650),(596,13960339654),(601,34760011924705551545983001),(605,4464634533977390506009),(608,842274846687944858),(625,128106460790951),(627,851283145991192733),(637,36573880323514957748928556),(638,13208413748962376736809),(639,1076465876272267327),(640,103366643630219),(641,33853797224871843798024232),(642,36271648864101102483046444),(643,8892402621749917253808),(645,1085497268072218825),(654,74962256325246109491724454),(657,517286689427102108695301729244003095109658),(664,64986847187276621310918807),(665,1071985919098724522),(669,41875347138383821102758372469165981758),(671,132506923581613),(672,129207784521898),(681,63140926257732844179407098236942032968),(682,37480722275689318188646449),(683,316947410622438425180424880170),(689,8781708637711677890730),(690,9335174030110903369933),(692,75264524673627467636146349),(693,139101979648157),(696,9298194954321929101383),(697,76171182144862937689718954),(710,316949224232488240312916361272),(711,100616522317962),(712,8855437024872914157630),(717,130307833077937),(729,42041764581562445830645806811278049468),(744,108205650081585031575036002),(746,297140974715081595626671513649),(747,8929075414271926919334),(756,9187582063122851659957),(757,9150688575525389566132),(759,76171366630310925731004551),(760,9298276039463033012434),(779,2596457950851410630759608411086910),(796,576512435524665403),(797,233105055793214),(810,213856219643910),(811,589328980125787104889837568134),(812,148985033605126),(813,8633778838071021232156),(814,162181455118376),(815,120409074057386),(816,856719797112531394326944243738),(817,224853617901608),(818,623996741391871431829732982878),(819,3481969),(820,576512435524599870),(821,3547451),(822,1860111448459337810),(823,69823805015486530030190735),(824,71032730835103358228185226),(825,101167351873674),(826,623997044324505297010300420268),(827,220455571390504),(828,216059672625224),(829,237503102304318),(830,71937986182620551524491398),(831,9187577559522083152025),(832,3350823),(833,1121525512248156331),(834,4722875441310759247934),(835,981886985562701887),(836,1135024762164027481),(838,1116992773347090489),(839,2698716878979033792537687871196046282809925692),(840,9298276039463032750258),(841,3039543),(842,3449143),(843,3547447),(844,578549314886642132271030303467319285219376),(845,11843327642267988451354),(846,3416379),(848,316950433453550339013965709372),(849,15771943051),(854,3547457),(855,38689094494807957900247062),(856,846779544618852486),(857,222656742391880),(858,129205166981262),(859,96718677800186443045756969),(860,1585386929964130384),(861,224306009833544),(863,1121502422705299632),(864,67103352950441140731068550),(865,3383631),(866,1523775),(867,1085473625686335657),(868,3481935),(869,3514703),(870,3187027),(871,3383639),(873,38689869393186286190911510),(874,101167351849095),(875,3514711),(876,849303339624973870246088130616),(877,1071985917487882413),(878,3383643),(879,3416411),(882,3514715),(883,68725584363582),(888,1099011914909311159),(889,4722789854223926706202),(892,981899631557959818),(893,309521583996834513706021339174),(894,119311374590104),(895,3449191),(896,3481959),(897,968375087236792473),(901,3383659),(902,3416427),(903,134702725243050),(904,119861331779735),(906,101167351931015),(907,38689094508322055585726493),(909,109412615340170),(911,72846562340433964538658987),(912,1071985917487980717),(913,36574175471425634928361497),(915,1090000867967975594),(916,3416435),(917,3449203),(918,1670892643272114214),(924,100949254004974105169363023),(926,2535600817008984079946625629782072),(927,38690090862203211298308152),(928,1040449725382910154),(930,1121523863249158325),(931,11437499272096421175318),(932,837771247530205330),(934,209465555796030),(935,38690238436163497690366014),(937,508957341333971006),(938,3383667),(939,869296445190471852),(940,230906032537662),(941,2535600817008984084450777093382206),(942,316947410474810426097557692478),(943,103915929870504),(986,134706416558269),(991,133055739748507),(1025,76171477315281164759933111),(1049,1504246261309063238),(1050,1504264403250921542),(1051,14832836817),(1052,8781650092016033931406),(1053,999917878962176071),(1054,3383655),(1055,1117019161626460249),(1056,8486186887577791701081),(1057,4722789856972907184176),(1058,1117024659184681049),(1059,10201538649),(1060,3449209),(1061,3088705),(1062,12987624804170586636380),(1063,309521583996834513705014525977),(1064,1094503917571219657),(1065,1657386792527921231),(1066,1826902),(1067,4464634535077439209528),(1068,13872496542763753201752),(1069,227057741840446),(1070,38690090862203211029659704),(1071,71939794188743398680805580),(1072,614090802635468669987196731454),(1073,576512435256164414),(1074,316947410622438425180156444710),(1075,36574286196931022201487422),(1076,100615380738099),(1077,8929264565456276480169),(1078,487324563080883676740879319989959189659751),(1079,8781623074816718921863),(1080,8781650092566125297803),(1081,8781713157801831948427),(1082,37783101309060161110409278),(1083,837755298839748666),(1084,614091106047866501526417924264),(1085,1080983767806247005),(1086,235304079048766),(1087,8855139778499468304443),(1088,8781686107067009581190),(1089,102266795728959),(1090,96718788228421268221132829),(1091,4722762847470978908182),(1092,1094477525801844870),(1093,118209782169742),(1094,8892402621749313249456),(1095,1139543211641364653),(1096,1076478522535624838),(1097,837771247731761298),(1098,139104596893867),(1099,2629947),(1100,1139543212648366288),(1101,127558852821175),(1102,1121523864993988761),(1103,1139547611231568050),(1104,3121505),(1106,11806492703664571375664),(1107,3514721),(1108,36573474445595293937795097),(1109,139101174472872),(1110,37783211921949166332772408),(1111,2892123),(1112,119859653386330),(1113,3121499),(1114,3099395317540793450536),(1115,7084252354570109820987),(1116,130857521455246),(1117,131404525060160),(1118,120410952917143),(1119,15973703895),(1120,3449175),(1121,1949915),(1122,127005875388566),(1123,8892402627794479456427),(1124,1117010367546597430),(1125,2892119),(1126,3416445),(1127,9187573042176412975271),(1128,106114953126060),(1129,12953485489),(1130,130855776682154),(1131,213310893555784),(1132,1139547611231617208),(1133,1139516821147631770),(1134,842270997189091467),(1135,28413151358205853660839984),(1136,999919526350078094),(1137,102815814008966),(1138,102814740201606),(1139,12550627462),(1140,1058448729051627689),(1141,122056126677131),(1142,122058341269643),(1143,129758144315579),(1144,13892796566),(1145,132504104698040),(1146,1139547611231699122),(1147,2892111),(1148,139101174431917),(1149,34760011924706101771681818),(1150,16644571265),(1151,1139547611231748312),(1152,136905573990457),(1153,127558852591799),(1154,127005875323022),(1155,8929260079443331440723),(1156,1135009371148263485),(1157,4612109392530649776157),(1158,8929206021953145167936),(1159,9298212941231439749181),(1160,13208413754460270542886),(1161,968376736503939206),(1162,130854434504843),(1165,16644964481),(1166,869297544702107815),(1167,102816686727315),(1168,842274297670213779),(1169,544987236320862256),(1170,9335169527061702738093),(1171,16107872465),(1172,1116994424628682904),(1173,8929070911221921120426),(1174,589330189051624733917253320842),(1175,76171219038350535755694252),(1176,623994626362167563072124059817),(1177,5111781311226268831380319266767016),(1178,1116998273120780461),(1179,70730351788228314701971594),(1180,120410953179307),(1181,6936818045460759527558),(1183,38690090808160015501213752),(1184,118207634555014),(1185,14429642890),(1186,102816753819802),(1187,98967926169768),(1188,8781492453932971376782),(1189,1958115),(1190,1918659564040838266886),(1191,113643749955256794804297784),(1192,1071985919098314891),(1193,299616552599050415966396022834),(1194,1612380482732572742),(1195,824250001340702771),(1196,9298276032309361516649),(1197,12282159242),(1198,70729134154481967786213514),(1199,8670839012188191293608),(1200,8781704123664273883274),(1201,1135028616293875868),(1202,1116998270905163831),(1203,76171218835662161023672476),(1204,999920078253867195),(1205,8929066404872709161106),(1206,132505379938511),(1207,8191327264457341853834),(1208,1071985919098216587),(1209,1139543212648317098),(1210,53174251825758666165099982740552925240),(1211,1121523862846480534),(1212,9799065738),(1213,1121530463204548777),(1214,139102986403957),(1215,3481963),(1216,139104060407989),(1217,130854568697998),(1218,130853293596814),(1219,11585073225236054728730),(1220,1139541010403442861),(1221,1103514961828012178),(1222,139102986403949),(1223,4612109392530448465962),(1224,12416393279),(1225,186372858675272),(1226,9335115471768325095592),(1228,1139544860908855483),(1229,14020088508102268911676),(1230,8929061901821495361671),(1231,10201276503),(1232,69521425950599287017750671),(1233,69521425950599287017750662),(1234,1094495120404332698),(1235,13577366650333239574576),(1236,999917328870465671),(1237,8191349782456284315798),(1239,1080969475833340072),(1240,74962293218737005958660296),(1241,36573289906100810423828520),(1242,100615380688935),(1243,1116998273120706712),(1244,121510196502728),(1245,9298280542513307254996),(1246,113643749955257344492765209),(1247,9187577558970179969174),(1248,8634112159971199967296),(1249,874060931337305936670510252112),(1250,7084382990303103352984),(1251,9187577558973267247304),(1252,63145794036037720617211347521329856569),(1253,1914089222441615402),(1254,9335151511563212128460),(1256,136355885326525),(1257,134156728000690),(1258,1094477526070509718),(1259,136905573728361),(1260,1094477526070542490),(1261,869297544030929050),(1262,139104060383445),(1263,56826413437437686773530766),(1264,16913006721),(1265,977398780709625990),(1266,103916265373863),(1267,133605831188693),(1268,8966135555399117086874),(1269,1071953479747199122),(1270,1121530462063894697),(1271,136905573990569),(1272,118209782145162),(1273,999919527894032538),(1274,1094498968359362743),(1275,963872582959571002),(1276,828762948898070675),(1277,37783396492988639521259576),(1278,576512435524665406),(1279,38689094629935189986885658),(1280,38689574245281106435366974),(1281,562999986703908926),(1282,27506161805062804009533446),(1283,139104597278893),(1284,70730351792736862400528588),(1285,130304812941480),(1286,120409141239986),(1287,1004402780179947574),(1288,139104932995265),(1289,13356005721448725102666),(1290,9187564047074940551344),(1292,8486434619096227233926),(1293,4722780864069048614938),(1294,9335124487216131956941),(1295,1657386792527913033),(1296,563001634830377008),(1297,136902151184556),(1298,193522167308361),(1299,12987084355170590228505),(1300,228707009282110),(1301,4722929484506019119133),(1302,38689020824942297481789462),(1303,15200693646216236204092),(1304,13023977838920902246448),(1305,316949223531367832180928749590),(1306,999917878962176135),(1307,37783101309054662612598832),(1308,37783101309060160976257103),(1309,69521425955105635693084872),(1310,569519823360496332880223518854),(1311,3357667750071486357530),(1312,75264487744112722557165768),(1313,136901614297260),(1314,13208413754460270772294),(1315,824256049930616982),(1316,3394597274164025352214),(1317,869295345343209638),(1318,950360688727310483),(1319,833264349233897640),(1320,8781690634856899731625),(1321,1121529913046130869),(1322,71939646596776410226475208),(1323,1558295504352665629),(1324,1121530463808970968),(1325,1139547611231781084),(1326,75264598406563314047271062),(1327,76473745663680668939780273),(1328,1139516820946321576),(1329,63143380714055553290371001503145754684),(1330,1121529911972389045),(1331,5132063721132004198084110382956698),(1332,896342341883292443312474710090),(1333,9150675058121249792105),(1334,63140926257734053179022696360545189960),(1335,1049444828667314345),(1336,1085498367919128681),(1337,132504104632497),(1338,12322934004626561294410),(1339,5030631864864080928434536962392232),(1340,98416425255046),(1341,1040450275608510671),(1342,1121528814205984976),(1344,827009236169686802115452338255),(1345,1504264403250921486),(1346,1121530462130938039),(1347,626472622171621152804904214728),(1348,133605831123122),(1349,284757342233196325944452268058),(1350,16175128798),(1351,70730683825120790760251596),(1352,76171219020329538498928782),(1353,103366643826845),(1354,102814740267142),(1355,2596457946922180315549132560752669),(1356,190773858123838),(1357,120410684416142),(1358,9003105606939157643476),(1359,579425459663930110096941596806),(1360,40378910957826702094111176657683841050),(1361,1121524415823511724),(1362,109962371080326),(1363,100617260679306),(1364,133603012305043),(1365,106115422945453),(1366,1139540462862344379),(1367,571995401613476592586383868042),(1368,999920078253408339),(1369,8966117537150907105427),(1370,8523395679382683443335),(1371,1135041812513841332),(1372,14295900366),(1373,37783101318056363772248104),(1374,9298275991629310173273),(1375,1540278906819895321),(1376,225331384385924658206408327174),(1377,27506272508047443628711954),(1378,1666466560019808338),(1379,36271907132035531643879464),(1380,626470506440742849764356899020),(1381,13577366650333239771215),(1382,15772401871),(1383,76473745650166570851860680),(1384,9335174027361318961352),(1385,13208337187768711700559),(1386,1139543212648267957),(1388,8781713157805590683853),(1389,118761685926041),(1390,139103053611165),(1391,113652604392412726822567977),(1392,114852565094406983399596124),(1393,999917878961135687),(1394,68625898512183373512969270458294329418),(1395,73148203422957272563351750),(1396,76473450479736795956920521),(1397,1085498367919333552),(1398,12618090910408166268998),(1399,103375480398456633684475911),(1400,73450951463264434129682638),(1401,1094478076094660755),(1402,1139544311555875029),(1403,1139544311555596466),(1404,12322848430735546228806),(1405,129205167079578),(1406,61147003124512628533347499552801423432),(1407,71939609680763667063554182),(1408,8523395679932775022793),(1409,133602945056915),(1410,8670969634721742667915),(1411,134702188298408),(1412,7505115550093248009750285254524978),(1413,1071983720075436198),(1414,1139516821147566234),(1415,1139543212648243404),(1416,15200693613227263066160),(1417,73148203431966121018425546),(1418,1085495068377850032),(1419,120409141239978),(1420,1139539910891774106),(1421,1679904787778666545),(1422,1892574),(1424,4908922547125553426963671872061578),(1425,1094477526137757862),(1426,139100906021032),(1427,118207634620554),(1428,37782363335696826293911592),(1429,75262753556496865457176744),(1430,1139544862318362829),(1431,8929061901822569136274),(1432,1089998115900416135),(1433,11806749443478283337776),(1434,15772475614),(1435,127005942538416),(1436,136903762043084),(1437,71939646596776410427867342),(1438,9298280542513911234761),(1439,136901614207129),(1440,96718788498638895332155448),(1441,626472924366146514227314466984),(1442,1139539913106481325),(1443,1139544860908806325),(1444,1139547609687875765),(1445,589330189051624733917454647434),(1446,7707632599820793068957096401666097),(1447,38689906390261073732845630),(1448,316947713149059253364725530686),(1449,1071983718195601507),(1450,114852675792881974466011165),(1451,842273746773524627),(1452,1121529912375042229),(1453,1135041812513849533),(1454,1139540462862180509),(1455,1139539913106366621),(1456,1121523315305275561),(1457,1139547611231748280),(1458,623997044361407791259610415304),(1459,842273747645841542),(1460,842273747646120104),(1461,8523238036351483216022),(1462,9298249016208954138736),(1463,1845914700889494800027449255190534),(1464,9335174031209408135340),(1465,1067475172176052429),(1466,626472924476854018960980017339),(1467,1121530462130856089),(1468,1094478076094898330),(1469,1121529911972421813),(1470,1139544862318100653),(1472,76171514199768713148104873),(1473,9187478466036227449016),(1474,1044962122311327951),(1475,1121515068766748853),(1476,9335174029561080512725),(1477,921139219441970303187357958226),(1478,1139544861915488429),(1479,1121523865060548665),(1480,995415378108162204),(1481,1842034374364004401),(1482,121510599155912),(1483,8966117537701804040339),(1484,1121529913046376658),(1485,1121529913046393045),(1486,8966117537701803770003),(1487,8892402627796627038377),(1488,1094477525197996179),(1489,205064556347464),(1490,869298094524948647),(1491,508966138500808783),(1492,1089990971155439762),(1493,8523368657784717525126),(1494,5111781311528574055189792292536382),(1495,1121523315305160857),(1496,968374535466721331),(1497,626472622208523650349258932396),(1498,12618090910408166268950),(1499,8965964399367460831366),(1500,4237653433547751752397817062144158583019479124),(1501,1139547609419415733),(1502,1139547609687883957),(1503,9335174031760506552529),(1504,544987238133006398),(1505,1121523315305357481),(1506,9335151511563211866289),(1507,106115220611121),(1508,1139513522210095258),(1509,11806479223652350410805),(1510,11806492703664504217625),(1511,999919527894007995),(1512,851283146058317978),(1513,102816485294234),(1514,7707939643711617773674649356976188),(1515,133605831155925),(1516,129205234262170),(1517,1094503917571219669),(1518,1085498363691221134),(1519,981904030141407378),(1520,1139544860908757171),(1521,127005405561001),(1522,999920078253801619),(1523,4827783005190447963240506927964294),(1524,1071984270166999209),(1525,9150404784419448447030),(1526,9335169527061300125869),(1527,38689094629935190389702730),(1528,1094478076094881962),(1529,122607761047606),(1530,1049465169229701254),(1531,623994324130717185555184304282),(1532,1121529913046163637),(1533,1040455773166624934),(1534,106115557187752),(1535,103366643761299),(1536,8892402629995650326701),(1537,614091106047866526267778638024),(1538,109963579162761),(1539,13651113095330338922551),(1540,1117025214578606253),(1541,1053947878135644223),(1542,9298023808193931870364),(1543,9298023808193931911324),(1544,6899906535768877908119),(1545,8966135548799832473746),(1546,130304208887976),(1547,8781686108717082607786),(1548,1094498968963571890),(1549,73450582456316567458594962),(1550,1089973926375932043),(1551,127005942538390),(1552,132503030694040),(1553,846779546430816403),(1554,1630427866859126826),(1555,73147133372170714242826386),(1556,601708380518645410685210747014),(1557,8781690629910171271334),(1558,118209782366343),(1559,9335151499467107565724),(1560,5132053817913626334644123978662043),(1561,111829918476942290041921591),(1562,1878064824006098994),(1563,11437499272096421175334),(1564,9335169527061367193779),(1565,1049460773398061206),(1566,9187577545776375971992),(1567,193521630543951),(1568,6715407569834457809030),(1569,1071983720074961031),(1570,113643749973274493660758072),(1571,119311173255368),(1572,1441187619047702584),(1573,963870386017198219),(1574,31133086873890827478229014),(1575,101167352037514),(1576,8634058074443668545626),(1577,34155954829757059619610646),(1578,63143441566239147381290725659529494588),(1579,13651113095330943262770),(1580,9335174031210079281335),(1581,1585380326116098111),(1582,3039585),(1583,9298140903427403153470),(1584,1925342),(1585,14631010397),(1586,7121285484550198460570),(1587,1196175),(1588,106115490054313),(1589,102816418193576),(1590,846779544618811526),(1591,103366643761291),(1592,1071960077957988522),(1593,1071960077957988525),(1594,64986625826348284874268807),(1596,122060220350599),(1597,3468280653921995063325),(1598,100617260572807),(1599,132502963699878),(1600,132502762340498),(1601,103366643851411),(1602,423374102792110105),(1603,118211594363033),(1604,136902151209129),(1605,7626800101776549144912080545464376),(1606,8486466149785069477952),(1607,129205234262192),(1608,102816753819818),(1609,130854300237993),(1610,1022419932166848682),(1611,76473487157030168680571050),(1612,995415378779332754),(1613,101717107900569),(1614,1949911),(1615,8781487943735334518922),(1616,1071959527262470286),(1617,8781492451183386902670),(1618,138553096110173),(1619,1139547061341700269),(1620,9335124487216131694765),(1621,139103993348269),(1622,12886392895),(1623,14899568783),(1624,101716235460750),(1625,10402971711),(1626,1099011914909573335),(1627,14429667463),(1628,37783396492987539472703513),(1629,1116978479696125980),(1630,1117012564556595289),(1631,9298212923638247186507),(1632,423388948413816894),(1633,1080994218401956011),(1634,8670987648019868377226),(1635,999919524135018579),(1636,1121530463204679852),(1637,128648968003659),(1638,73148645725928042867335277),(1639,76171255404840551294042168),(1640,1094478076094898346),(1641,16175194339),(1642,101716906614955),(1643,1139547611231781052),(1644,8486321992267675230262),(1645,9335151511563211866284),(1646,76473561182700542774050987),(1647,1139513522210095274),(1648,1071984816499818638),(1649,1071985919098699963),(1650,981890284097585215),(1651,1135012671428460607),(1652,12885418039),(1653,1071985916481314985),(1654,8781690634856295448714),(1655,130853696102535),(1656,1004403884255740070),(1657,132503232192680),(1658,16174710961),(1659,1139540462124204220),(1660,130307900006573),(1661,896317493198766215),(1662,1080992019110371495),(1663,9187577558973266985127),(1664,623997044361407791257462669479),(1665,41875590804626046910647032754194808854),(1666,130307094585510),(1667,13208386729564038815782),(1668,71939720181063231223455910),(1669,1071985366658392233),(1670,13577348635934797389872),(1671,1139516821147680944),(1672,1121528814205984944),(1673,74962293209714411527602344),(1674,1139547610761617589),(1675,1139544862318485692),(1676,8043483048054287433790),(1677,1139544860908757149),(1678,9187460452737296728210),(1679,1121529913650503849),(1680,139104060145757),(1681,15503966415),(1682,16913465473),(1683,74960522106096258035064984),(1684,1974494),(1685,34155253799430815851380785),(1686,108863933186183),(1687,70428415494743934782554318),(1688,1103483076057931942),(1689,134704335896755),(1690,623997044361407791257462661287),(1691,136353804386393),(1692,106115490054324),(1693,623994626362167588360891498665),(1694,963883580156223566),(1695,1053959970750283865),(1696,1139516820879220912),(1697,9335169527061367193780),(1698,1094503367748239538),(1699,869298094457921712),(1700,8154424767462272884882),(1701,38689426653311919091998742),(1702,7121289989798959087784),(1703,1044952773643403353),(1704,13208337187767973437478),(1705,101167352160403),(1706,5132063722038993922395282962063532),(1707,136903225057464),(1708,623997043402050974995499638963),(1709,626472622208523650349258932401),(1710,76171182144862937689759914),(1711,968375087236792467),(1712,127005942538418),(1713,37783396492988639789695036),(1714,1058472918978617513),(1715,15973671119),(1716,9298280542513306992820),(1717,9298280542513239957673),(1718,616567892008974100318041473176),(1719,127008022921399),(1720,131407546204387),(1721,100616656593046),(1722,103366643785875),(1723,851280946833744022),(1724,9187577554573475643545),(1725,1139516821147631786),(1726,544987237864570942),(1727,1139544861982597307),(1728,130853695217703),(1729,71939720181063231223423111),(1730,12987052815129657344025),(1731,1094495120403939478),(1732,1139544311555645621),(1733,8966176069101918019757),(1734,1121502422369714342),(1735,614090803816416128959361179798),(1736,869298094726381751),(1737,71938023085116998112641194),(1738,1099011913835569335),(1739,1067480120246591661),(1740,1071953479679983751),(1741,4612104892778641981480),(1742,11806461178467314008089),(1744,224308761436232),(1745,828762947891437703),(1746,6863017558368784269427),(1747,74962256325246109491708046),(1748,1071985915742765195),(1749,1071985919098486923),(1750,1094498966614499475),(1751,1121528812863299737),(1752,6899852490922941005887),(1753,1121530463808970936),(1754,5111783787106347402141972267663531),(1755,7261402250730260869058943500255270),(1756,8966135553199758000274),(1757,1121529912375124149),(1758,128104380047494),(1759,132504104640691),(1760,34155253821948813988233265),(1761,1049465169229701263),(1762,227057741840443),(1764,921139219441970303187357696050),(1765,1121523864255791257),(1766,1139547611231649980),(1767,1139543209359646889),(1768,13872496542763753201720),(1769,4722789871267766296605),(1770,9335174031210683621558),(1771,950361788171845811),(1772,1139544311153205436),(1773,9150404801458388541468),(1774,139104060121269),(1775,13651108587333000773682),(1776,9335137999664952344752),(1777,824242854582894726),(1778,9335174031207529119901),(1779,1139544311555612853),(1780,8929061902373466046633),(1781,9150512902143969075257),(1782,9298023808193999020188),(1783,1135043460169924701),(1784,138553095553086),(1785,76169411027718040785748122),(1786,130845172359183),(1787,6899906536868456636566),(1788,6789090952341407989849),(1789,7600761188634916823101),(1790,623997044324505270621484449961),(1791,122606016217116),(1792,1826906),(1793,9187451442788792991913),(1794,1121528813870096557),(1795,2064513),(1796,16643727447),(1797,15680277460337686274096),(1798,16912711773),(1799,16107814993),(1800,9187550532425552830630),(1801,102816485367922),(1802,6973666467371308032062),(1803,9187577548526832779416),(1804,8043618171438351753274),(1805,1139547609419391129),(1806,76473745663672971553325268),(1807,1572993),(1808,9335137985368885264541),(1809,14966972502),(1810,136343804387383),(1811,106394770402076796050456667),(1812,8855364967278876262462),(1813,6604510890821396422682),(1814,85766269542459),(1815,8043708243427744768027),(1816,1139543209829400749),(1817,1121528813870317752),(1818,4722789871267564994586),(1819,8707655931444491026493),(1820,1121529912375025817),(1821,1035941177416278155),(1822,1040455773703315625),(1823,38689869402176441069002778),(1824,14966014030),(1825,1094478076094881946),(1826,1826894),(1827,111829881506892948957519927),(1828,76171219038350535755800752),(1829,1135035763588415581),(1830,1139547610493157490),(1831,9003105606937009922230),(1832,9003105606937009897652),(1833,9187564043223831052456),(1834,1121529913448792245),(1835,864776896603971648),(1836,128105185681579),(1837,569519521387309359251695526038),(1838,7626800101776696917023053826572344),(1839,9335151511563211907253),(1840,133605830926517),(1842,101167352037529),(1843,1966209),(1844,9335147007963584495797),(1845,76473745663672971553079447),(1846,76473745668169972097417368),(1847,8855473044873370263623),(1848,1117005967486820430),(1849,1116994972370542650),(1850,1139547609419407541),(1851,1135043455740772441),(1853,1135020366264770638),(1854,1135039057962598493),(1855,871584749913088801013112750172),(1856,1135024764043100249),(1857,1035911484024758359),(1858,122607896027314),(1859,103366643761309),(1860,626472924476808980763803721880),(1861,4722875441310490812478),(1862,106394770402113081545064542),(1863,6937153602757642903437406078885910),(1864,74961592138866218084008086),(1865,76473745663680668939780263),(1866,316949224232528776009641082936),(1867,8486484144393913065499),(1868,981886983817895994),(1870,16644751449),(1871,5111783787408652625982233968566452),(1872,911200040096166728109579509808),(1873,316950433269073898224575283262),(1875,1080981568514555993),(1876,940906973449409311594649436220),(1877,963872585039945786),(1878,963856092365529116),(1879,14362542169),(1880,1040432681274458250),(1881,309521584070648511599563440190),(1882,1094495120403906699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456483,get4 s2456483 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456483 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d443680a90445 0xa2c34787590dfe 0xf3408c8db69147 0x71c0e48b4f0442) (w 0x187c2a5854d097e 0x207c58487d11ac6 0x3154451882716da 0x1d643a587290dfe)) (q (w 0xa2c347885b1452 0x1bfc43685d0879b 0x1f5c25f800d0eb2 0x20ac412881d12b2) (w 0x13dc45a454b905e 0x175c08c84d509f2 0x173c2e6835f02b6 0x25fc30f86230a52))) (q (q (w 0x151425f874b0e02 0x1f544118dc50862 0xf3441688291036 0x1994171828b0a96) (w 0xe206dc0db005a 0x149c2948d0d0272 0x20f4385866709aa 0x254c39d874303d2)) (q (w 0x12fc39e81751916 0x45c2e384f50a8a 0x1f4c3e887cf0f9a 0x1e4201cc00d0fae) (w 0x17f419485c7084e 0x103a0f4c85b0e76 0x12fc52282ef0152 0x13d40f4882f104a)))) (q (q (q (w 0x1d6437f824b005a 0x92401c83290826 0x36c11486650486 0xe4194883f108a) (w 0x92c12182290cca 0xe63bc80db0492 0x266a06dc6650d89 0x171465a828b091e)) (q (w 0x6b4171828b0c3e 0x1dcc01685451a1a 0x216c38e874b0ef6 0x1dc401c84c701b6) (w 0x19943b3402d8eea 0x344238e948073 0xb412582290072 0x31843bc87750ee2))) (q (q (w 0xe61da8a3a805b 0xa8a06dc1131bd1 0x2e145fd8d8f0296 0x92443541e98b06) (w 0xf361dd845a8547 0xbb2016cb1d0059 0x6ec59b445b9602 0x12fc3b944d58492)) (q (w 0xb6694802c8a97 0x277a2e8c24901b5 0x350c5338c1501ea 0xaac6878d470492) (w 0x2474079821e8baf 0x6ec6ad8b691792 0xaac2eb82e1036e 0x6ec47445d7805a))))) (q (q (q (q (w 0xb42eb8bed12be 0x6fc6538d4c8baf 0x292c08b46658d8e 0x131c57b819d02c6) (w 0x318431f81db19a2 0xb415586650bae 0x34dc36285908baf 0x692332c5d70212)) (q (w 0x175c362468f9a12 0x20a420c88008d8f 0x1d0e4fb87d48e7b 0x1642416c46d1021) (w 0x1cb42d845918d8e 0x8940e383a50232 0x27412587030816 0x1f3c3c084bf09ea))) (q (q (w 0x2442363c7d30f9a 0x894396c2ef0232 0x20f604e824b081e 0x1bfc21384130ec2) (w 0x1b1c3b8800d0eb2 0x31842c88413084e 0x1362363c5d70cca 0xe9417785b1136a)) (q (w 0x1de2423c40b081e 0x52453046c78d8e 0x1e040a4c24b0216 0x1a2c56f81b290db) (w 0x152431686b30b8a 0x11942ca85430a8e 0x39c473f839310a6 0x1bfc333883d0f1a)))) (q (q (q (w 0x1d6431d88a71092 0x108c436800d10fa 0x31841678427083e 0xb431f85870826) (w 0x52441f41b389ea 0x6cc3bc41498826 0x30fc457849e8367 0x5222a3c0c308da)) (q (w 0x175c3638de70366 0xb43328c61098e 0x379c41341498b22 0x4640918865022e) (w 0x103c47c822505de 0x2114006809d0496 0x131c40b881f0fa2 0x175c2c881490826))) (q (q (w 0x34a4016866518c2 0x7646af402d963a 0x6ce3338ea08293 0x1f4a2a4c4bf108d) (w 0x1f5c3e887cd1d66 0x1e4427a8c448b23 0x20fc73b88450e76 0x175e194885b084e)) (q (w 0x28c2df83e11d21 0x19961df8b9703ba 0x1f92345cd371759 0x1f7c3f187e91d66) (w 0x1e2c75987908d8f 0x1b1c11f878f0f2a 0x213c3c4483d8652 0x11ac72588090fba)))))) (q (q (q (q (q (w 0x161c0d683a70ef6 0xa2c630863f0346 0x8241448287043a 0x20c1348d37005a) (w 0x37408180831a06 0x34dc004816b00aa 0x1bac0d68698874f 0x87462d81a30dde)) (q (w 0x40c1a283490516 0x1540728b170512 0x34dc00480e102d6 0xd147074699874e) (w 0x2411f80e510ae 0x1a643f18b6d0f1e 0x34dc01683a701c2 0x23c47078cce81cb))) (q (q (w 0x247c04f80d90452 0x3963458d3701ca 0x1e2c3c885c710b1 0xd1639d878f0f2a) (w 0xd12072c0e50d89 0x34dc2eb885b047e 0xb469b80e50d8e 0x2c8c0ce870e81cb)) (q (w 0x252c4e988030d22 0x3941a2c63f03b6 0xd0e1a187c681cb 0x1e0411f87230726) (w 0x343e287d10f9a 0xa4c6ce43a7805a 0x1f1c3fc87850d17 0x3a2c31f85871176)))) (q (q (q (w 0xe9c42d86a50d33 0x1e4669b802d01ca 0x20ac3e8868b0f1d 0x1a943c8868b8fc6) (w 0xb407283a710b6 0x15144e440e58096 0x107c73b88450f1a 0x1d2c2fc85f7084e)) (q (w 0x216c2eb883d0e3a 0xd1401680e518c2 0x1e2411f8e9481cb 0x1a2a2ebc8090fba) (w 0xb442d86a50d32 0x2e4a34cc0e5074e 0xa7435d8a211796 0x10c442d86670d4a))) (q (q (w 0x39dc42288410f06 0x109c20f84231ce6 0xb407283a70d32 0x154100822481cb) (w 0x24840048991012a 0x23b400443a79322 0x1a664c88095123e 0x2eb41d3c3a701c9)) (q (w 0x1ee03d80ba8f23 0x13d42e385451771 0x1f7c3f487e50fc2 0x20646958d0c9007) (w 0x17d42e38ccd053a 0x1d6a41ec423083e 0x1ffc27a875b8a8a 0x1d6c41048418ffa))))) (q (q (q (q (w 0x3684570475b94d6 0x8a416c8e5d1726 0x1d6c2d781c70e06 0x210404e840b074a) (w 0x10642098bcb107a 0x1cec38e86a50846 0x28a4394885b0e96 0x209404e85488eb7)) (q (w 0x1d6c40e882f0d12 0x104c0168c611006 0x1d2c39d871d083e 0x1bfc514872910b6) (w 0xe945a845498eb2 0x318404e840b103e 0x205c5b688270e7a 0xe9c3c884130a92))) (q (q (w 0x255a1a2c34501ca 0x171c2d785fd0232 0x1fa43f284f51222 0x162c30f43a78fbe) (w 0x20641498a210b8e 0xa3c4214549903a 0x1acc35d810f1726 0xe5c2a4886707aa)) (q (w 0x1d2c11e823b072a 0x216c1948d7d13fa 0xd1436286c70b22 0x5ec421410f805a) (w 0x11d42fd861f09f6 0x1cec3a5823b08f2 0x205c42d83291ac6 0x20ac149882716da)))) (q (q (q (w 0x1644087802d0d8e 0x1f4a087c3450d8a 0x17dc2e382d50526 0x322c5d885ae8653) (w 0x2ca431045498fa6 0x288435b8293035e 0x107c5e583290a92 0x104c20583a50846)) (q (w 0x1a9420c876d013a 0x1ca442d874b0e76 0x1dc59743299452 0xca440e4549844e) (w 0x1ca437f83a71222 0x216c51487590e76 0x46420782ef074a 0x274209840b0a92))) (q (q (w 0x1b1401684190eda 0xca61a2810f01ca 0x209c4328c61103d 0x152408c8329102e) (w 0x274205840f05de 0x43c20984190eda 0x43e1a280e50d8a 0x10c42a2813f1c15)) (q (w 0x1f143f082411d2a 0xd0a120c7df0fd2 0x22d2194c7cd0c2e 0xe5c0d881af1796) (w 0x2884352847908ea 0xca442d89fd1afa 0x82463082410a76 0x43c36285a7015e))))))) (q (q (q (q (q (q (w 0x1dd401680e5068a 0x161c70786fa8483 0x8943e7863f0232 0x1f5c3e887cd18c2) (w 0x103c177800d1322 0xe344384329813a 0x21d419888bb0fb2 0x13d42358a031402)) (q (w 0x1f7c3f487dd0fc2 0x8945c98b328687 0x244414e81190d76 0x266a14ecbcb09ea) (w 0x202440a829308d6 0x1d2c37f829d0f9a 0x216c3ac86a50e3a 0x103c1778423083e))) (q (q (w 0x10643b6809d0826 0x1fe41c98374853b 0x21f4365863f0b0e 0xd0c14e88251026) (w 0xe945cb8c610012 0x102c1dd840f05de 0x10643b68329013a 0xd1408782410826)) (q (w 0x134a14ec02d01ca 0x1bfc2fa86230a42 0x216c3ac84970e96 0x11ac630881f1406) (w 0x205c3e8880d0526 0xca414e87e31056 0x103c1d283bb05de 0x10643b6809d0816)))) (q (q (q (w 0xd1408782410826 0x1b4a072c02d01ca 0xad4086410f88da 0x23b406e86b10483) (w 0x3641208284853b 0x1a6414e800903b2 0x90636280e5005a 0x104c20c840b0ed9)) (q (w 0xd6c25487ee853b 0xe341fa8bb505de 0x21f46be8e8b0dae 0x175c55883f28653) (w 0x27f419486d708ca 0x34dc3b6861510fa 0x40c4458083012a 0x904072802d00aa))) (q (q (w 0xd0e2368c3e8653 0x198c421817d1a19 0x8ec1ea86bb1726 0x1c7474a8867047a) (w 0x2c6c1e9417d90b6 0x17f416a82d903e2 0x2cbc11285a70452 0x8ee27a89110232)) (q (w 0x1e6c3ee8a9914ad 0x1bfc11d423d8f8a 0x216c3ac86a50e76 0xe94177823d0ee2) (w 0x1db4054829d081e 0x37c68c84130832 0x1c01680dd019a 0xe541cb817c8477))))) (q (q (q (q (w 0xe2a0becd7d13fa 0x185411d423d8b0e 0x8ee194824101ca 0xbea194c3b50b7d) (w 0xacc16a81170452 0x24ec6f18bc90516 0xbee004878703b2 0xb5411481490011)) (q (w 0x109c17d893b0516 0x1a943b4817d0832 0x11da0a4c02d10b6 0x27f435281af072e) (w 0xbee42d88431afa 0x20fc3fe824f0e05 0x1e8c09b82fb0832 0xa2c15a82b3022e))) (q (q (w 0x240ec893b1792 0x52601681490fbe 0xa74207872d0a91 0x1db400480a3172e) (w 0x1da40be84130832 0x5f63b887590dfe 0x904072802d0292 0x76414440e58476)) (q (w 0x395c3ee414982da 0x39411d88e483b3 0xb4120823b02fa 0x1f7402787d881cb) (w 0x3943ba404f8fc2 0x79c69540e58ef2 0x38d437983970796 0x374c52b82d513fa)))) (q (q (q (w 0xa442368c7b0186 0x21f4372885b0d4a 0x11ac5a6417d801a 0x216c3a58a210526) (w 0x15444541e7801a 0x9061d58dde8477 0x1e5217dc1050f19 0xbec3d24345820a)) (q (w 0xe2e54382ec85f7 0xe2a1cac00d0dcd 0x26f21ccc2eb0732 0x48c0d243a7847e) (w 0xf4e2bd81bd0797 0x11de42d86a512e9 0x892280c5011275 0x1dc526452192aa))) (q (q (w 0x16460fc8be08a77 0xc8e18f83230175 0x3922ebcc8d0fb1 0x1d42e145f59a52) (w 0x30ec44c407380e6 0x122230bc5750716 0x21a4102461f93ce 0x1a26355869f05aa)) (q (w 0x18c22c1c5831185 0xb8a34cca070586 0x5ac144469f84f6 0x1bce5c182ec8d8f) (w 0x170a194c5e10651 0x2aca2f0c1dd077e 0x1bee265800913e2 0x244c0ed80dd11b9)))))) (q (q (q (q (q (w 0x1cb61da8a7a8e07 0x11723adca5110d5 0x8d43b446c18d82 0x1d041b18a8e8f23) (w 0x200e49c82888fcb 0x22b240cc0a11739 0x2c12413c29f0b8e 0xa7c4cd482f81be)) (q (w 0x210608e894c907b 0x18344f789c50b79 0x213e2848b3a908f 0x17061ec83e30b81) (w 0xa2242cc16b1431 0x124c42d486980ee 0x21b64b287b090d7 0x20943fc849f1025))) (q (q (w 0x2266754880a90e3 0x233436f8871088e 0x5c20748718926 0x190c54b40178036) (w 0x1f843ec87e90a8a 0x124c3f1879b0fba 0x190432188289147 0x22be0068a00915b)) (q (w 0x222c2078017061d 0x22bc3b740178152 0x278425b48af8ee6 0x2f0245dc493020e) (w 0x345a048dd9c1e 0x244e2498a209223 0x266a48bc4931531 0x1d2c295849f04da)))) (q (q (q (w 0x21f442d897f0dca 0x1514321800d0862 0xa4c44c426d8926 0x29c53c44318fba) (w 0x347158aa09233 0x3094609491d8926 0x248651483a50e1a 0x24ee17382e90911)) (q (w 0x22ba49eca010ee5 0x32742bb8a3b074a 0x1dac4f0893b08ca 0x177c52c48af8956) (w 0x344908a0292a7 0x3272490c49304d2 0x1e0a457c8af0aea 0x124c6c28a81012e))) (q (q (w 0x123408388ae92ab 0x13141b5861e915f 0xd9c446461f95e2 0x255e1b186db111b) (w 0x25663ec829317a9 0x1dcc136c33504d9 0x28a446689590eea 0x22bc456800d12b3)) (q (w 0x10c24afc49308ca 0x34232895f0e9a 0x10c624988af115a 0x9bc3c780831465) (w 0xe944908adb0816 0x280424f88290f7a 0x28a436f833504da 0x12ac40c800d115a))))) (q (q (q (q (w 0x4243c6426d8926 0x207c41183931b0a 0x229c255802d04da 0x124c00688ad10fa) (w 0x10c445784650ed6 0x414345426d8ede 0xea2137c269001a 0xe94222818b0936)) (q (w 0x174c06384ab1476 0x62e249854f0aa2 0x1adc3ec839312a9 0x188405e826f0316) (w 0x19ec356891d0c46 0x1b2c51488cd0dbe 0x124c006887d114e 0x2aec30c8ade8317))) (q (q (w 0x1d4c24d8853083e 0x1f8c3ef84f50726 0x62c14982950fb2 0x216c453871d0e76) (w 0x22b4249800d10fa 0x1f9c24981e68317 0x24ec30f818b1052 0x22bc4568465091a)) (q (w 0x7820c5c26d0a3e 0x41c0c541e7877e 0x25620c5c76f091a 0x124c457800d08ca) (w 0x2334531426d8c3e 0x9be249800d1452 0x1f643f183931175 0x229c232826f0526)))) (q (q (q (w 0x24ec246800d10fa 0x124c457818b04da 0x2b2c1778b528317 0x1c2c33383750a4e) (w 0xe4c3a587510d86 0x9b619a899b0a8a 0x5a137c06f0e91 0x127a14ac4ab01da)) (q (w 0x1f8a1d4c99b1166 0x22bc0c586430c8e 0xc2625583088317 0x62c218c1070919) (w 0x182426e85ba8317 0x16f412b81e68aa3 0x174e542860d0b76 0x1dba2a8c551080d))) (q (q (w 0x124c572418b8316 0x62e0c5877a8c33 0x222a1cac4130729 0xe540c5468b81da) (w 0xe5466087dc872b 0x62c209800d08ca 0x322408b418b8926 0x62e218818a872b)) (q (w 0x10c63f683931019 0x284a35bc7531019 0x62c3bd474d866a 0x280415087a48317) (w 0x304a3a8c493001a 0x222e40c840b0152 0x3451486df0ea1 0x8fc38b47518926)))))))) (q (q (q (q (q (q (q (w 0x1f643fb879d0f0a 0x26a38bc493001a 0x38ec207409b8606 0x5e00b80a901ce) (w 0x229c4118a270f19 0x39e249887d1402 0x22b62498cbd13f9 0x24f2457ce711981)) (q (w 0x5f43f948b388ca 0x23f43f687d90f3a 0x3443048bb8926 0x1d4248ec8fd0926) (w 0x23f448e8adb074a 0xe4c5e047519176 0x343a88811101a 0x1e723a8c4931176))) (q (q (w 0x1d4245dc7ed14ae 0x22ba3a8cd2908ca 0x1f6456e830104b6 0x22be249848708ca) (w 0x28044538c3f103d 0x23f4249846510fa 0x121c242845b074a 0x22b222dc00d115e)) (q (w 0x116c56e830104b6 0x34a447e800d08ca 0x96e0c58751090e 0x23f400688b30ed5) (w 0x96c263888b074a 0x170a12dc76f04d2 0xc062058c1300de 0x1c5a12dc4ab04b5)))) (q (q (q (w 0x116e2498e2f0cc2 0x19862ac857515d5 0x13141b58af50915 0x15d41c5471795e2) (w 0x116c1508c3f0f4e 0x28a443e86df114e 0xe941ec848b06ce 0x23f400684651476)) (q (w 0xb9c5c8445b8926 0x185c61f880c8ea3 0x1e243558097114e 0xa4411a88a905aa) (w 0x20443ee87a10f6e 0x206400b845b0fda 0x23f4134800d08ca 0x28ec1ec848b06ce))) (q (q (w 0x62c12d87170ea2 0x38542d9445b8926 0x15642ba8ae90cc2 0x11943348e0f0926) (w 0x16ce249848711fa 0x1f8c3c180970c2d 0x1f643f38393084e 0x27f433485b3071a)) (q (w 0x2cd424288fd08ca 0x96c0068add0926 0x96e255818b08b6 0x107c42985550b29) (w 0x126c1c9875309ea 0x22ec3d587a70f46 0x1ba438e86e50542 0x124c006885b10fa))))) (q (q (q (q (w 0x18fc270840e88b7 0x7ec298449b8152 0xca426e8c2f081e 0x236424d889311ea) (w 0x20642ed89ef0c12 0x5c44985bc8653 0x176c40c8329098e 0x96c134875111b2)) (q (w 0xefc3a443298316 0x30ec2638d2f0b7a 0x9a41948add0a1e 0x96c2ed860911b2) (w 0x1c8416143298316 0x271c4dc81fb0aea 0x176c1348751185e 0x126e1ec88d9166a))) (q (q (w 0x138632786530fc5 0x124c0068e0f0cd2 0x34bc24d8add0a26 0x18242328329166a) (w 0x96e0c5825b0bb6 0xca6201826f113d 0x78212dc4ab04b5 0x2bd461782b9002e)) (q (w 0x131c2dd83bf0b7a 0x62c12d8269151a 0x139444540178ea2 0x246c7144403880e) (w 0x5c2328493001a 0x208c324881e802f 0x274c0f385ba8937 0x79e58e863f098e)))) (q (q (q (w 0x5c298c10704b5 0x344c53785a4802f 0x18943a88cf714e6 0x62c00b85e313a2) (w 0x100c51d401784b6 0x3454c88ba8807 0x39c45645558926 0x100c1d285550212)) (q (w 0x9a400684651236 0x1d4412d863f002e 0x246c22d40178a62 0xf6424583530ede) (w 0x1d4438b8a3b074a 0x147c30a8465086e 0x96c083818b002e 0xca420640178956))) (q (q (w 0x137417683d9080e 0x335c263836b0a1e 0x95c08b88ab171a 0x236430489ef0ba6) (w 0x9a412d80170bb6 0x104c31c40178316 0x124c00b846511fa 0x96e20989fc81cf)) (q (w 0x1f8a194c49313f9 0x6fc283440390fe 0xd9c0738d290c7a 0x101e00b83df0916) (w 0x101c48d84930c71 0x41c00b841308ca 0x138425a40e781ce 0x196c45d44078926)))))) (q (q (q (q (q (w 0x16ec1d282a1088a 0x1ba436e8b1d098e 0x176c2098d29080e 0x11940c5801701ce) (w 0x12d2150c4ab0926 0x39ac4df44078926 0x2c74126840d898e 0x176c5088e5f03ce)) (q (w 0x131c2888cc883cf 0x79c1fc85bb022e 0xa845088e5f057a 0x176c1ef8c2f04d2) (w 0x79e00b80e70316 0x122c1b3857b0a0d 0x119420988df035a 0xf7c617828b001a))) (q (q (w 0x5c073818b0bb6 0x1032150c4930fba 0x8cc3db82a1166e 0x1bd43568c490452) (w 0x22c446f84b5035a 0x104c00684650fba 0x176c1ef8c2f0516 0x79c21987890316)) (q (w 0xa86249801701ce 0x1fb41508a110d6d 0x104c006846503ce 0x2b740c580e7002e) (w 0x5c073842f0316 0x5c2558c60802f 0x39e2498842802f 0x1fe20c5c7030011)))) (q (q (q (w 0x171453441e79bf6 0x28a47518a010e1a 0x5c3b342a1866a 0xa8624982a0881b) (w 0x31aa22dc4ab1519 0x44469d44b583ae 0x3545db44dd8aee 0xa1c25a828489c3)) (q (w 0x4cc05589d4896b 0x12241b38c028267 0x131c4f3857b1276 0x33d4446450788b6) (w 0x15ec2068bf90912 0x141c22d84c713ce 0xe9412d8a3a88b7 0x76c0548a5c84b7))) (q (q (w 0x2e42704295852a 0x12ac58e40b981aa 0x13861c9881e81ab 0x141e2c281271c21) (w 0xdec1bc833509c1 0x4ac11044e18926 0x992095c1db1486 0x199c565410b8216)) (q (w 0xcd427a84450dc6 0x1f5c3e887d50f9a 0x124c23287c70f9e 0x15560678c788a63) (w 0x3bc05c45b38956 0xe9429885b30ba7 0x5c246845b0be2 0x14c606a84c713ce))))) (q (q (q (q (w 0x13d451c81051979 0x202c40688111012 0x119429887ed1026 0x14c606a845b091a) (w 0xa8632188830541 0xa842f08c670d15 0x1f1c3e784650f8a 0x131c08387d70fa2)) (q (w 0xa842aa85d28543 0x123422d80d5002e 0x13dc53642a18956 0x28a43a98875119a) (w 0xe4c2a2864319ca 0x12241a982950926 0x279c2d384651276 0x5c3e587ed0be6))) (q (q (w 0x203408388131012 0x131c29882a11016 0x5e246845b01aa 0xb540d6828b18e1) (w 0xdac1b188ee852b 0x116e2558a3a8543 0x13de1ec83df1475 0x14c61ec83e31b29)) (q (w 0x13dc24482a10819 0x5e00b893b0c3e 0xf8c5bd89ef1ad9 0x12ac00b448987b2) (w 0x15562ba8956802f 0x1fda2e9c4930eb1 0xbf230bc49311ba 0x96c50042fd812e)))) (q (q (q (w 0xe2a12dc7730926 0x122c1b387510af6 0x35400b84c715ea 0x23f4255825a8717) (w 0xa6421189b284b7 0x1ab442482d50c02 0x1bd437681af0362 0x13d411a8c3f0102)) (q (w 0x20443ee8809101a 0x1d4447e825b0f42 0x131c57a848b06a6 0x3541c58617002e) (w 0x1a143de40d588ca 0x11941c5861701aa 0x10fa06ac49311fa 0x18641ba844505fa))) (q (q (w 0x30fc37486c30dba 0x124c19a84ab0726 0x1ef416587e284b7 0x34a427b84ff04b6) (w 0x33942558b1d0c7e 0x11943a880d51816 0x96e38b801681ab 0xb6206acc6101a9)) (q (w 0x12ac06a4295852a 0xa66249886081ab 0x35415a85b30171 0xa6206ac40d002e) (w 0x34a408482999236 0x73217ec0d508ca 0x7361558cdb178a 0x14bc6bd85b51afd))))))) (q (q (q (q (q (q (w 0x124c4ff43538a6e 0x383c25d87648717 0x12ee21b87790ec2 0x343a17ec4ab05f9) (w 0x16dc1668d7b032a 0x2bd43a8843f1476 0x2c74694894b039a 0x354206863f05fa)) (q (w 0x362446844f7802e 0x26444a58d0f11f2 0x30bc2e284ba89ff 0x13fc27b835315ea) (w 0x35415584650c7e 0x12ac20682fd002e 0x297a06ac0d5020e 0x10cc08642fd829a))) (q (q (w 0x176c6948b1d138e 0xd4e00b80d50ea2 0x131a244c3df0911 0xfe41ff85bb0a0e) (w 0xabc159811713de 0xffe2ed8489185e 0x58c66b818918e1 0x386c4f781170566)) (q (w 0xd4c31e83ff0866 0x5c06a85db081a 0x27bc1fc889e87ff 0xd8c29e811704f2) (w 0x122c31582af0566 0xfe631e85db185e 0x271c08b82b316f9 0xf641ef8b7b13de)))) (q (q (q (w 0x96c1a9875107f2 0x3542ed840d07fe 0x12ac2a8425b802e 0x1d4461789c707b2) (w 0xaac6bf836b1672 0x176c206825b1422 0x30ea12dc01701aa 0x18f463843538162)) (q (w 0x330c263884706a6 0x143c2898de5178a 0x176c15a8b390c12 0x14d4648811686a7) (w 0x27b41a984510ac2 0x2b742ed84871bca 0x3b45864353856a 0x27b41a98257182a))) (q (q (w 0xad45ba8add1bca 0x176c12d8487090a 0x35600b840d01aa 0x1165bc804519a1) (w 0x35420681330315 0x274402280088317 0x62c26386f1185a 0x62e06a840d03b6)) (q (w 0x178437d84e51345 0x1c33283bf0122 0x35431f818b000a 0xacc6c540918956) (w 0x14c4150848a8317 0x24606a840d0122 0x24415a80cf16f1 0x24600b80d5081a))))) (q (q (q (q (w 0xabc159812b022d 0xefc0998009008a 0x88a095c5db1b2a 0x62c52188d90e22) (w 0x76c6ca812b098e 0x24420685db18b2 0x1cfa00bc01701aa 0x124c1f840918926)) (q (w 0x4ae24984b881ab 0x111a099c4930891 0x124c222418b8926 0xa8624984b684b7) (w 0xfd21a9c4930961 0x124c1fb43f18926 0xfce24983f287eb 0xdda1fbc4930895))) (q (q (w 0x124c1bc43778926 0xdee249837a86f3 0x27ea1fcc4931215 0x124c39143ff8926) (w 0x111624986ae881b 0x19ea223c49310b9 0x124c51444498926 0x121e249887c8897)) (q (w 0xbfa244c4930c75 0x124c13b42ff8926 0xce249803284ef 0x2a02258c49315f1) (w 0x124c19e44b78926 0x12e62498862867b 0x21d225dc493131d 0x124c43244e58926)))) (q (q (q (w 0x13fe2498b4e89ef 0x3302297c49310ad 0x124c64245318926 0x154624986688a6f) (w 0x1d3a2f0c49310cd 0x124c49146178926 0x187e2498bc08c33 0x28da291c4930a45)) (q (w 0x124c6e946398926 0x155e24985568c77 0x389a324c4931099 0x124c73f465b8926) (w 0x19962498e3e8cc3 0x3a3a1adc49306b5 0x124c74646698926 0x1a16249893e8cf7))) (q (q (w 0xb2345c4931455 0x124c350402d8926 0x17d624985f48d43 0x392027c493009d) (w 0x124c74540e58926 0x1636249858c8d5f 0x11da0bec49302f9 0x124c5f744778926)) (q (w 0x1ade12b8b868927 0x45a378c02119f5 0x7ec5b846fb92a6 0x6600c81348e07) (w 0x1c5e63f8dc3034d 0x127619a849d0ffd 0x1c8e40484a10ff5 0x343c15582571255)))))) (q (q (q (q (q (w 0x58c5118d0e8e7f 0x109435d473f8e7e 0x7fc13047498842 0x8a40d68b368e9f) (w 0x18323acc2d705aa 0x13c240cc2471a62 0x11a415048438996 0x30ec28c4847871e)) (q (w 0x214e2bd8bdc909b 0x300242bc5771429 0x62442b485b8ace 0x154429485d94fa) (w 0x218e466844a90c3 0xe4c09588f706f1 0x45c5b48cde90cb 0x1b6c0c2844e90cf))) (q (q (w 0x24da227c63d0ac2 0x2d9a071c0e300e2 0x21d61128223025a 0x45a43ecc0f0345) (w 0x21fe0b58ca1130a 0x220e36886df04b5 0x13c2445c2510445 0x4c41004893825e)) (q (w 0x22ae09682009153 0x2de4111818113c9 0x22b60ed89d513b2 0xd3a457c5c71379) (w 0xe0e1c483830afe 0x15fe15b855d17ed 0x303460781111881 0x39ac15d88d89163)))) (q (q (q (w 0x22ce1d5838a8577 0x167a45dc2450445 0x234631e8515037a 0x18f428a897b0b45) (w 0x237e730877691bb 0xfda477c4351b5d 0x7ec31848f78756 0x242e17b881a91fb)) (q (w 0x214a1b1c3630695 0x18c2463c1b9118e 0x15c5f3491d987a 0x62a490c1730006) (w 0x32444954923817a 0x1a36346886c9277 0xd2a436cd2f0c11 0x319c4b0434b800e))) (q (q (w 0x24fe2b38b5c927b 0x18fa4a9c86b1621 0x255e2bc8955895a 0x1a924acc3ab07e9) (w 0x217a4afc2d510d6 0x31ca29cc53906c2 0x18ca42fc57b0372 0x159c4b985550302)) (q (w 0x25964ab876a8aab 0x9444bac12319e1 0x295418e84e892f7 0x265e3338488931f) (w 0x2d1458c804706c5 0x13aa023c63d0db6 0x18f428e866f1172 0x26b636b83f48a3b))))) (q (q (q (q (w 0x112a24ec49d06ed 0x26d61d589b3986a 0x26e610181f50b7d 0x12224dec24918d1) (w 0x11ac20349c59396 0x14342bb85a29393 0x1d160fd87449397 0x58c15381b718e1)) (q (w 0x278612b8e54939f 0x1842186c01b0619 0x217a3a7c6090e9e 0x25fc244485f9c0a) (w 0x190c4358a2e93cb 0x11641e246438a8a 0xa142e18a8900ea 0x69222cc1d71cc2))) (q (q (w 0x236200cc1a70032 0x1dc0f149ed886a 0x5b42c0829493e3 0x27ee1c9812a93ef) (w 0x2eca099c46d0265 0x58c66d81f9072a 0x4542f38cda93fb 0x26be08989ae93ff)) (q (w 0xc32281c1410a05 0x272c0d484ed063a 0xc362bd850d024e 0xc5a18ec8a90351) (w 0x1b2c2434317841a 0xdac2cc8d7889db 0xdae5a485e71a2a 0x35224e2c3351389)))) (q (q (q (w 0x272e14285c300e6 0xf6422980750789 0x285606c89ea88a7 0x188a486c90d009d) (w 0x105c35d486390c6 0x13b439c4a17882a 0xef41dd81e28e73 0x4ac4658bb483c7)) (q (w 0x11f42a84a218836 0x30c0994a278c8a 0x218e14988628267 0x25e2036cba500d9) (w 0x310c4824a2996ae 0x7140204a2b8b0a 0x2bb41d58882945f 0x14b64f2852c9107))) (q (q (w 0x27963ea82350f89 0x9da519c9d108b9 0x8dc3bc4a378396 0x6f45f14a398ec2) (w 0x58c1538d92948b 0xa9e31e8aab036e 0x2882525c09f16ad 0x1f2c3c087d30112)) (q (w 0x29661958518949b 0xd1e1a3816f0a81 0xf1c038806b0175 0x9c21a825f113a) (w 0x9e28b82e905ce 0x16040d381450d69 0xad474343c782da 0x150615a8a928a2f))))))))) (q (q (q (q (q (q (q (q (w 0xa820b8c17118dd 0xe4c206489d9462 0x28c654187f8881b 0x118e22f896308c5) (w 0x1464174832b1ab1 0x14660e781db1ad2 0x73c1e98cf318fd 0x258e2c08ce287a7)) (q (w 0x1faa52ec3930c71 0x1fd43f887ef0482 0x331c1f94a638fda 0x299e2e988c10652) (w 0x234c0d1827905c5 0x256617b895894d3 0x2d9a535c9970b29 0x5ac1e94a6d814a))) (q (q (w 0x29be62b880a87a7 0x315c3d2480f901e 0x25a6253896894e7 0xf4e536821d07a5) (w 0x8640e780f914d1 0x145c08640f9843a 0x61408b814f1ad2 0x5ac02a81a30a02)) (q (w 0x8640e781db01f2 0x37404a8003043a 0xeac40740f994da 0x19a43f645178b5e) (w 0x29a62368550901f 0x146253dc3db0791 0x15448281a3029e 0x8640e781db1ad2)))) (q (q (q (w 0x29b40b583d3043a 0x2ea453d860c87a7 0x45c0dd83ca8a33 0x364413c81cf0c7a) (w 0x5b415b43cb854e 0x73c3ab83ca856f 0xf2e74282a7854e 0x92412180f718c9)) (q (w 0x1b14153c3cb054e 0x383c20c8e228797 0x3774479861f0652 0x187e31984650c96) (w 0x18f445f8d67002d 0x24632580908eaf 0x34dc53082290b8a 0x17ac530824b0eae))) (q (q (w 0x18cc23283cb0c3e 0x2a722f5c9bd0c5e 0x11364f385bb089a 0x6ec091824919e1) (w 0xaf415c8249822e 0x22722f5c5eb0c3f 0x1b4c406489d9c1e 0x90c07d8224917f)) (q (w 0x29f66a9800894db 0x383c2c983cb132d 0xb9c1b48365147a 0x4bc09681ad0c96) (w 0x23cc6a08a6d032e 0x150c4de81170486 0x22720cbc5eb0c3e 0x16442648465068e))))) (q (q (q (q (w 0x65c2b78e8503a6 0x29f409781ad0c96 0x3504536812d11e6 0x150c4de81170486) (w 0x23cc3ba85eb0c3e 0x187c4de81170486 0x60c07e81a6832f 0x17ac0cb863d036e)) (q (w 0x74c45d41978ef2 0xb8c07e8982868f 0x121a1b4c1b70c7a 0xda21e5c1971a4a) (w 0x349433d4593849a 0xda412584a70bd7 0x164c0cb83cb114e 0x1222125c2a70d8a))) (q (q (w 0x6442b986c50366 0x65c3bc891b035a 0x74c4df8d470992 0x307c6df81f903ea) (w 0xa9c31e82250446 0x1f220cbc2430496 0x343e887c718a6 0x3ec0cb41b38972)) (q (w 0x65c1258248832f 0x51417e833a832f 0xc6218c9e8487 0x926097858515fe) (w 0xfc2125c58712a9 0xb8a19dc41b0112 0x69c5fe81631446 0xf2e248896886d3)))) (q (q (q (w 0x3cc2c9c8a90d69 0x22ac35a461f81ea 0x1f26125876a8cf7 0x20e41c3859b19ed) (w 0x2ab41b28cc2870f 0x7e41428387069e 0x5b466d81a911a6 0xd3e1558587139e)) (q (w 0x36321b2c5e71cbd 0x74c6dd89e119fa 0x166e07c8224870f 0x104241cc24d1b1a) (w 0x28e18283bf0146 0x325a401c0e11005 0x15ec2d1489d822a 0x255620c84069157))) (q (q (w 0x22aa2cdc59b0441 0x29408148ab8a2a 0x166a4c1c0e100b2 0xf32094c12904a2) (w 0x176c2dd43cd8946 0x23562c388d4932f 0x27e2226c7570899 0x191c4884757848a)) (q (w 0x21860b288609223 0x2f3a4dec6451391 0x193c4fd49c9894e 0x27e62c28be893c3) (w 0x22ba04dc2e70135 0x1c07148af8c82 0x11e2278046800f 0xada071c00d1109)))))) (q (q (q (q (q (w 0x31343e4444f99f2 0x70e12e81c2910b 0x1c5a19fca1d067d 0x161c49647178af6) (w 0x218e0068862925b 0x1a82345c6450d15 0x15e41cc46418c82 0x194632887588733)) (q (w 0xc32350c0dd10fd 0x17044e5430d837a 0x1636329858c8b83 0xca22bfc5810afd) (w 0x3434447599c3e 0x21fe0b689fc8d13 0x214a23bc64d08ed 0x59c2bd855d10e6))) (q (q (w 0xb3c70f82d68c9b 0x5b42c081a6859f 0x70e08881c285af 0x2192439c5751591) (w 0x191c43148658c9e 0x218e1238b428c8f 0x1aba24dc49b1cb9 0x15435046af8c9e)) (q (w 0x15fe0b6857e8d43 0x9b21b5c25906d5 0x194c0be426d88d6 0x194e284867482fb) (w 0x352a183c093060d 0x19d63f888151a7e 0x68a4e5c511098d 0xfca4fdc059024a)))) (q (q (q (w 0x114c2df46d98db2 0x27f615582851332 0x361a048c4190121 0xeec2518eb5155e) (w 0x28762c38d668947 0x1de432581970059 0x28f666583f6805b 0x90a24ec49d0e45)) (q (w 0x90e089802d049a 0x9342888b630545 0x90e12182a3805a 0x2cc19582bb0871) (w 0x23645b18bd7044a 0xa8c2e88123098e 0x93447c8c61022e 0x161442140b3805a))) (q (q (w 0x2eec43181d30802 0x36343e483710226 0xa8e016824d044a 0xe1601683851655) (w 0x934121886314c1 0x65c0594723805a 0xb41268d411a1e 0x318415181168167)) (q (w 0x93447c812f032e 0x2cc3918243005a 0x166c15381988487 0xb412680b30486) (w 0x6660cb8c608167 0x7e440c8a590c15 0x2cc1268e9f0ba2 0x20e46c68197163a))))) (q (q (q (q (w 0x257435f4243805a 0x93436a819911a6 0x2c7412183871072 0x1bc004802d032e) (w 0xb41268d8d044a 0xb41268dac8333 0x131c0cc812d0012 0x18e2121c197163a)) (q (w 0x19d43ff42a38d8a 0xe1c151877a870f 0x1d5c3ba83711c1e 0x6b4004806d1abe) (w 0x80c11182e30106 0x399c1218d011a6a 0x93467f87c90166 0x4b40168197163a))) (q (q (w 0x1b60cb8c610332 0xdc470786c50aa1 0x2cc6528e670f92 0x34cc67f4199820e) (w 0x2a411182251346 0xb412687c906e2 0x6ca101c06d0006 0x3ab20d9c7cd1d56)) (q (w 0x90e25c8e81144e 0x42404181b3001a 0x2cc7338e0f11d6 0x1b406f87c906e2) (w 0x41c0cc84a70406 0xa0416f83848333 0x23b40b583d30246 0xb4126859b0166)))) (q (q (q (w 0x66403680dd054e 0x13c435184ca8167 0x234c1d988190802 0x2cdc2c284d5036e) (w 0x1f241b88d8d044a 0x2cc036802d049a 0x194a016c0b3025e 0x65c694406d9c0a)) (q (w 0x15dc036402d805a 0x2ce706832880db 0x26cc3948517120d 0x66613785be832f) (w 0x1e220d9c41b0dcd 0xa8420d8e8108d6 0xf1a101c3e90256 0x164408b424d92e2))) (q (q (w 0x9361268cc484df 0x14fc08b850d13f1 0x168437c853c8547 0x15740b3864d0372) (w 0xe166ae81a6854f 0x39642ce438792e2 0x14cc2ad85390b42 0x1e0411f87d48767)) (q (w 0x2e615a80b887a7 0x10064fc814f17c5 0x135615989890c65 0x18f408b81670031) (w 0x4a609481168a2f 0xe1e31e83870ce1 0x14ce1df81df0b85 0x231a0a2c145148d))))))) (q (q (q (q (q (q (w 0x32fc40945398c7a 0x1fe44158a310ab7 0x37345058a5a8ba3 0x19364f287ae8c73) (w 0x20a21d9c3b310e5 0x45a329c7f70d5e 0x63452d44d589aa 0x534591418d9b9a)) (q (w 0x1b9a33ac12311d2 0x1afe3f687f91ce2 0x103236ac46b0ff1 0x346a206c811046e) (w 0x1b543f647238bc6 0x206617b80d48dab 0x13242d881c71189 0x1c6a41cc5a7097a))) (q (q (w 0x1fca38dc6b501b2 0x2243c548439cde 0x231e40c83f30f72 0x23a63f183930fb1) (w 0x1c862b0872119ad 0x22aa47cc3930fa1 0x294c1db48ab837a 0xd2436049078bbe)) (q (w 0x12ac1e683bb146a 0xcbe19780ba8693 0x16fa1abc3570679 0x45c2f18591188e) (w 0x4ac1c88da0879b 0xd40b046c1880e 0x25d20b0c20504e2 0x67c143495d837a)))) (q (q (q (w 0xefc0518d4492e3 0x36ca051c4ab03ba 0xc49643bf8b8a 0x262625f877092eb) (w 0xdda4f2ccd70eed 0x151422b49f9866a 0x39a40d0828288af 0xd8a0d0c2af03ae)) (q (w 0x176c4f741d78086 0x387c4fb87829417 0x387c48b890c9463 0x1e2411987dc921b) (w 0x1fb44da87f4948f 0xe9c3c447f58fd6 0x387c3fd87dd1022 0x1eac2f087a2874f))) (q (q (w 0x10c5d545e18f4e 0x10e43787410712 0x23f2009c01309a5 0x12ac614474183fe) (w 0x318c194486f800a 0x26d66b98df691fb 0x215a18ac3150d75 0xe342138779037e)) (q (w 0x29663b085510652 0x30405f817702bd 0x127c29589a7001e 0x1b74385866706ea) (w 0x30fc37486ef0d86 0xdc43ba8e0f0a8a 0xec20afc33508fa 0x1c1405f813d097e))))) (q (q (q (q (w 0x1b943808679093e 0xdcc210841b084e 0x121c244838f0722 0x1dc42a883291406) (w 0x9a40af858914b2 0x1d8419a847d0c8a 0xdce2d38b3c82ef 0x1db41bd84ab1075)) (q (w 0x121c209841b0d96 0xe943b381770652 0x11f4322825b0266 0x191448b8761066a) (w 0x57c36189f88267 0x383c61f85470dd2 0x57e23e83710eea 0x14a099c1090265))) (q (q (w 0xddc1ba800f0cb2 0x30405f86e90d86 0x3e19a8a3f0542 0x69c3bb8af318cd) (w 0x2f40ac85a90516 0x149c295861d0c46 0x1c2c466825b093e 0xcd437486eb0dba)) (q (w 0x1db416688f280a7 0x101c455841b17fa 0x16842a180530cb6 0x4243b0800f071a) (w 0x343b3857b037e 0x11f432286150266 0xd74293400f82be 0x1c0c46c405386aa)))) (q (q (q (w 0x12146ec40bf9b9a 0x4ce727860c8183 0x57e3e784bf0f99 0x12e20bbccd90f75) (w 0x844ba43558832 0x12b402d81ab1432 0xec64448afa86bb 0x21ca05fc18d017d)) (q (w 0x10862ba855915b2 0x2fc2242c2a51c85 0x27b470b4527854a 0x5546de452b8bb6) (w 0x15661298da282ab 0x15d65ed885105d9 0x254a2d4c02d0ed1 0x1840004623835a))) (q (q (w 0x112a030c1eb0003 0x91410f4197832e 0xfca0f5c94716d2 0x144ce421f8dae) (w 0xb540d68e368cb3 0x1c445642d585b2 0x76c4fa8db900ea 0xc02b885880eb)) (q (w 0x58c0dc8c7e80af 0x162c323465b825a 0x24222c5c9130aa2 0x1c9a022c28b008a) (w 0x4c46d3455d8aba 0x26432c46479886 0x1c0e22785728133 0x1ac4350816b17a1)))))) (q (q (q (q (q (w 0x1f944288b948d63 0xc1425583810086 0x20dc3964043802e 0x15dc00b804312da) (w 0x14545cf86108087 0xba42158038860b 0x1b0c41940398956 0x22f44f943818dd2)) (q (w 0x1c1625583bb0946 0x224a0ccc1990c1d 0xefc3e8460f8b0a 0x20f4310822907a6) (w 0x1c2c356874b05b6 0x1e6470c803b0e26 0x24140ac816b0f9e 0x10402a8045035a))) (q (q (w 0x110405280950012 0x12f43e48637001a 0x4bc2658b030b0a 0x9b43e840458c2a) (w 0x1f3c48481171902 0x23144ea8d0b03a6 0x132c5818045183e 0x1da430a87c9001a)) (q (w 0x3252022c12f0b0a 0x5b402c81a50cfa 0x1a8c3e98c4f0d6a 0x16140978045098a) (w 0x35ba022ccad001a 0x293c462426d859a 0x6c00f8a510352 0x9b457f86f11456)))) (q (q (q (w 0x6e2c2812f0c1e 0x1f241b88cad008a 0x1f241b8801a808b 0x1f5434181a48037) (w 0x1cec16d88af035a 0x20e439887550d5a 0x24243b687810756 0x26441148637001a)) (q (w 0x169c26586a312b6 0x28a435a43bf8c2a 0x1a8c627895b077e 0x132c2be812f04da) (w 0x1142d387690036 0x3ec45481aa808b 0x16140b68c6101fa 0x1160228cac84db))) (q (q (w 0x7c0b5894115fd 0xefe2c284f10356 0x1ad200dc4cb0035 0x5260a486a312f2) (w 0x275405286b112b5 0x4bc06781490036 0x3220a4c6c50b0a 0x286c0428087066e)) (q (w 0x21e1d586d30926 0x11665681490089 0xa240d5821d0401 0x5ac02a80030c7a) (w 0xa2407c85f48193 0xc0b580c911d6 0x21a0a4c0cf0c6e 0x343bb87610836))))) (q (q (q (q (w 0x1db423587c90c6e 0x22b4082804b01d2 0x5244ad86c5019e 0x19ca043c0450d8a) (w 0x1409680591292 0x36c414440e98c7a 0x21e0438cac8293 0x239a19bc9d709ad)) (q (w 0x21f21e9c227025a 0x3742808289043a 0x256c052805502d6 0xa1226bc0870c2a) (w 0x23945b382891aee 0xeac438460f89ae 0xb6c3ff88210d4e 0x8943ba82290752))) (q (q (w 0x68c0d581ad0af6 0x110405e83d304fe 0x12c3e483710c6e 0x27543b4829f08e6) (w 0x183c02c867b025a 0x89a16dc61509ae 0xb6c08180e9039e 0x135c307812d00b2)) (q (w 0x37406488ea839f 0x2644756888285b7 0x1e9419a8875194a 0x22b426487a9198a) (w 0xbdc16d83710882 0x1e8c30a804b0f3e 0x173c00043a98f92 0xfd42d585b10062)))) (q (q (q (w 0x2304395837b0076 0x1b8c37086c912fe 0xeac19a84bf07ee 0x275433d87a90f4a) (w 0x239c005812d00b2 0x1e7c17b83a9017a 0x135c16d81cf0f46 0xb2c3e4800d0096)) (q (w 0x32b404380450ed2 0x22452440018d8a 0x187c14340458836 0x1b140b68d6517fa) (w 0x184a043c7710002 0x149c264415582aa 0xb5c0df88d3070a 0xec20e7c16d0b02))) (q (q (w 0x16466284c901ea 0x133436281cf00aa 0xdc430a8441010e 0x40a043c0010f92) (w 0xb2e041808910aa 0x21c3e4800f0ee5 0x408387630002 0x3e08489288003)) (q (w 0x430a86450485 0x19142358550810f 0x15ec43c871685af 0x5b42c08702870b) (w 0x119c1c886ba8753 0x211c3a483290972 0x2b1a1fac487114e 0x50e0a1831b0bf2)))))))) (q (q (q (q (q (q (q (w 0x372a26bcc210351 0x1c3c30545f984b2 0x289a307c16d1922 0x5b438746138726) (w 0x4440a5868e8c3f 0x188612982228297 0xde231bc4431065 0x1916357839307de)) (q (w 0xc34522850d0e3d 0x14244c7467b8c7a 0x6f433d467d90ba 0x1a0e0f988c48cf7) (w 0x24b2353c095183d 0x2d2a11ec23d0092 0xc4618886570092 0xa6c32181ef12bd))) (q (q (w 0x14246da46579726 0x6a427183888de3 0x11da1c4c57b0b46 0x2a1a20ec23f083a) (w 0x30c3cd44e385ce 0x1e5400087888e07 0x8be11784fa8e17 0x24ba0a5c14b0b45)) (q (w 0x15ec0df8e491a4e 0xf642df44fb805a 0x13b41ba471387c6 0x1c7e25f874c89db) (w 0x166a393c2b51319 0x32d400b472d825e 0x96a398ca1d1296 0x11a446b4749940a)))) (q (q (q (w 0xe041a9474d88ce 0xd4e31b83528703 0x1dda228c4510eed 0x355466d46379832) (w 0x16444488da8f53 0x178c4fe47d381ea 0x13040a3827f022e 0x13043e981a88983)) (q (w 0x273c6388c9d02d6 0x25c2260c2ab05c6 0xb9c18547d381ea 0x2455680230ade) (w 0xaac13f80730b82 0x242c44345c18206 0x1dac2e080830a5e 0x5ac48d8d371c1e))) (q (q (w 0x51c0a887d30346 0x336c08b85c50bb6 0xb8c114876d04aa 0x161c31e82ab191e) (w 0x16144a58d890af6 0x3734229899682a3 0x5440b189db001e 0xaac171802d1296)) (q (w 0x178c66e400f8982 0x6ec0db81170a4e 0x3e155800f037e 0x30bc493871b0705) (w 0x11541b180f501ee 0x3b42c0895112c6 0x5464cc82ab17b2 0x1ad20dbc2ab02e1))))) (q (q (q (q (w 0x6dc004813101ea 0x5b45ff81510992 0x3c1558cdb17b2 0xbbc44340f5837e) (w 0x1d9400480230112 0x34dc3a8802b8056 0x38407980d90ec2 0xb43b680ed0212)) (q (w 0x1d8469b802a81db 0x1db408480f301b2 0x15bc173891b005a 0x383c48d80ed155a) (w 0x6440c9816b0bce 0xaac0fc82850e1e 0x45c07a861f037e 0x12b41a7402b8376))) (q (q (w 0x1c3c0c981910056 0x6fc0dd811701ea 0x3b607b89448057 0x51c079c0fd0351) (w 0x15ec69480ed022e 0x1cfc49d816d0f52 0xaac016802b05c6 0x58c44e402b801e)) (q (w 0x3e016800f0056 0x12ca015c257040d 0x3d63de880d10f6 0x5463c780890f79) (w 0x6464538c63080d 0x6de0a8887b117d 0x193c3bc8a110ee9 0x9567038e1f0c96)))) (q (q (q (w 0x38c21a7c5c30eed 0xb408a81110216 0x178c72f410b9422 0x87e1d2821e8707) (w 0x204a229c89f0eed 0x375452f44558966 0x130659c8bba8967 0x78e65a81e31465)) (q (w 0x14be41880011021 0x2f4c2c083c71945 0x129c49b456f82da 0x24dc03b865e8b83) (w 0x2e843bb45c3894e 0x192e43787768c3f 0xe1a327c85d0df5 0x62463946fb82ce))) (q (q (w 0x18f408b8b250c5e 0x1ea645187c48e7f 0x29aa216c63d0859 0x153c30b47d384aa) (w 0xdda238c25508e2 0x8ac0b0454f9586 0x25720b0c13f0396 0x20c2224617849e)) (q (w 0x131448347e584aa 0x3c2af84c09043 0xd9612b83651a2a 0x7921ddc3bb0eed) (w 0x74c3bb41e58b4e 0x13062ef877683a7 0x1dda2efc5e30eed 0x16ec3bb45bd8b7a)))))) (q (q (q (q (q (w 0x16fe2df87768b77 0x17b2262c4c50eed 0x22243bb45e38b4e 0x132e2d384ca8bdb) (w 0x1dda2dac5b50eed 0x95416c45b98b72 0xb4e12a82d285b3 0x4aa1e4c5a70791)) (q (w 0x954203412b84aa 0x176e2ed8776880f 0x18022ffc2550bfd 0x9542fd460184aa) (w 0x17f612a85fc8bf7 0x1dda1dac3b50eed 0x169c1e143b98772 0xf061e087768787))) (q (q (w 0x18722dbc5b70eed 0x954150461d84aa 0x76e0ed87768543 0x1dda2eec5dd0eed) (w 0x7743bb41df83be 0x165612a859483bb 0x1dda41dc2551149 0x26943bb483d919e)) (q (w 0x13262d384c890a3 0x26ea42cc255129d 0x954194486f8b4e 0x21c64f487768653) (w 0x11122f8c5f10eed 0x296c3bb444584aa 0x21f64ea877690f3 0x1dda441c2551459)))) (q (q (q (w 0x95450d488794ca 0x224e2d38ae69113 0x111a435c25510d5 0x954224444784aa) (w 0x174e12a85d28893 0x121a225c2550895 0x954244448784aa 0x227e12a8a008913)) (q (w 0x9da451caa90eed 0x279c3bb427784aa 0x22b65cd8776914b 0x2c4a457c5a71661) (w 0x2a743bb48bd8b4e 0x233e5ac8776917f 0x1dda3aec2550eb9 0x9545e6490797ae))) (q (q (w 0x245e60d87769217 0x12e21dbc3b70eed 0x169c5b244b984aa 0x24b65fc87769237) (w 0x307249bc5a7184d 0x30c43bb49498b4e 0x25762d38b5a929f 0x1dda3dac5a70f69)) (q (w 0x169c3df40eb81d6 0x13de12a84f68f7f 0x13fa4b8caf30eed 0x23d43bb44ff84aa) (w 0x25d64e9877691eb 0x1dda348c6910eed 0x9542a8498d996a 0x24962d389248aa3))))) (q (q (q (q (w 0x17ba4ccccd10eed 0x169c6a145ef8b4e 0x26962d38d6a933b 0x1dda4ddcb7b0eed) (w 0x169c02e49d39826 0xc96192877680bb 0x1dda4eacd870eed 0xc843bb49d79b12)) (q (w 0x148e12a85228643 0x1dda073c25501cd 0x294c3bb48d991b2 0x279e6dc877693b7) (w 0x18ea4f4cdd50eed 0x9542ab463b84aa 0x27b668f87768aaf 0x1b4a2a9c2550aa5))) (q (q (w 0x95424c46d384aa 0x192612a86488933 0x24aa330c2550cc1 0x169c105492b8b4e) (w 0x27d672887768417 0x19924fec5a71871 0x39a43bb466584aa 0xd6e12a835a9403)) (q (w 0x7a250cc5a71d3d 0x169c21e41e98b4e 0x286e7448776887b 0x1a12514ce930eed) (w 0x9545aa468584aa 0xcfe2d3833e9457 0x39206dc5a701b5 0x95434440e584aa)))) (q (q (q (w 0x43e12a810e8d13 0x124a2a4c5a70a91 0x9542fa449384aa 0x1d6e2d3875a8beb) (w 0x1dda039c0730eed 0xc043bb4017802e 0xa5612a82948603 0xe2a25ac4b50eed)) (q (w 0xbf43bb438b84aa 0x211e12a884685fb 0x1dda459c2551165 0x169c59049d993b2) (w 0x24ee2d3893a945b 0x1dda4a9c25512a5 0x265c3bb4a339c3a 0x23fe47f8776932f))) (q (q (w 0x262a15dc2bb0eed 0x169c55b498b8b4e 0x116622c8776947f 0x293251bc255146d) (w 0x38a522c2550b4e 0x95451040e384aa 0x14b612a852c9443 0x1dda4e2c2551389)) (q (w 0x9544fb49b99372 0x21fe2d3887e93ef 0x1ce2013c5a7004d 0x9544aa473984aa) (w 0x292612a8a6692ab 0x1dda101c2550405 0x169c28c444d889a 0x29362d38a628a33))))))) (q (q (q (q (q (q (w 0x25aa121c2550485 0x169c5d4496b8b4e 0x128e2518776949f 0x26ca059c2550165) (w 0x169c53d49b384aa 0x22762d3889c94a3 0x1dda529cb990eed 0x6843bb418d831a)) (q (w 0x23f612a88fc8343 0x1dda486c5a71219 0x1c843bb40b98172 0xd261a487768e43) (w 0x1dda391c7230eed 0x9544af46398c72 0x9542d387f492bf 0x282e50587768feb))) (q (q (w 0x1dda360c2550d81 0x14cc3bb40a38146 0xf361e687768a67 0x1dda33ac6750eed) (w 0x95431140438086 0x30606087768c47 0x1dda295c52b0eed 0x149c3bb4485890a)) (q (w 0x15d62ba87768a4f 0x162a00dc5a70035 0x9540cb458b84aa 0x9541fa41978b4e) (w 0x19662d3865887eb 0x2620ccc1990eed 0x2fc3bb40998b4e 0xec61d88776817f)))) (q (q (q (w 0xb522aec5a70ab9 0x169c4f842d584aa 0x4ce09987768b4f 0x1dda01cc0390eed) (w 0x1d43bb47058e0a 0x27c6581877680eb 0x195a52cc25514d1 0x9541aa465784aa)) (q (w 0x1c4e389877686ab 0x1dda276c25509d9 0x9541c047318e62 0xd4e12a83528703) (w 0x6da0c8c2550321 0xe0c3bb41b784aa 0xe0e259877684ab 0x1dda0f1c1e30eed))) (q (q (w 0x38e43bb44b38c9e 0xd1e1a387768c9f 0x6aa3bbc8210eed 0x4bc31e816701fa) (w 0x100e20187d09043 0x2ea52dc167160d 0x1bc0348005154a 0x1a41974a5f842e)) (q (w 0x39d430881e514be 0x12ac207406984a6 0x6fc03688f283cb 0x1a542e9406d9422) (w 0x297e5558116865f 0x229c52f82cd090d 0x149e2938e0f0256 0x16dc08b82b30505))))) (q (q (q (q (w 0x6744a589d7129e 0x339419443b5876a 0x149c1da8ca51112 0x161c2bd80bd0b66) (w 0x104c0ce8125025a 0x144d48a4f074a 0x844b78c7901c2 0x339a092c0030956)) (q (w 0x1dba0cecce50002 0x243c0f383b586ea 0x1b2c372804f12be 0x2ec11481e7890e) (w 0x271c177801500ce 0x674219809b081e 0x149e70780bd021a 0xdbc08b8b391c05))) (q (q (w 0x1342b688ad125a 0x252c0028aab0a32 0xc2c383510af6 0xb342a8404d8b02) (w 0x32942468527009a 0x16042c280a70b66 0xe7c2558c7901c2 0xe942c3857b1c1e)) (q (w 0x45c0b181a2809b 0xaac1b28c8911a6 0x2e241d089c686a3 0xd4408684330136) (w 0x31e407085b3000a 0x16142bd84ab00b2 0x1564086409b824a 0x26c0264365805a)))) (q (q (q (w 0x1362d9812506ca 0x257417181950e1d 0x10ac25586050bde 0x1642bd812506a2) (w 0xb84426860a8137 0x6562c2857b0376 0x9fc13e802b0729 0x26c0ca81a302c6)) (q (w 0x10cc215807d014e 0x31e402c8125000a 0x1a7a015c5b30956 0x24b41a780eb11a6) (w 0x28d4219810d0056 0x29c2d98c79009a 0x8a015c94b0956 0x3a4421f83fb065a))) (q (q (w 0x82c000855a8047 0x15443e485eb0702 0x7342088ca505de 0x8c1f083d7120e) (w 0x8e0168e0f0826 0x1e24404840d1019 0x1ba436e818b0f6e 0x177c469404d8cc2)) (q (w 0x32940e68d0f14a2 0x143e482cd009a 0xb4011840b074a 0x49401581090b0a) (w 0x252c2bd85810b0e 0x16405385b3017a 0x1362558c7901c2 0x1dac24d83751979)))))) (q (q (q (w 0x234c687822911fa 0x7342e28a510bbe 0x154439d86cb194a 0xbbc026886b090e) (w 0x424011840f0816 0x29c2d98005005a 0x16042c2894b00b2 0x4942558c7901c2)) (q (w 0xac2c3857b1c1e 0x8a41da849a8047 0x104c20780150176 0x383c2e2806711fa) (w 0x121c365886b0e76 0xbac1e48974802b 0x15ec31889cd04f6 0x37443fb404d8b02))) (q (w 0xbbc00a87ef1bd6 0x23f443d8413081e 0xe94027804d0b8a 0x161c2bd80bd000a) (w 0x121c372886b0e76 0x329423285810b0a 0x2b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389353535),(3,70730351788226114403623059),(6,516155),(7,139102583791803),(9,7261360160768925175141195976376392),(10,12455235074884279888204518707354543766280705780937704101093438),(11,995415378846400626),(12,8781686107067412463784),(13,1053969318679568447),(14,6899911046515666509959),(17,1076478521395077255),(19,9187428918740993122419),(21,1121527713284710535),(22,1581239),(25,846853145309220565352855535686),(27,8892402597007616712838),(28,9187514494833447780466),(29,13355924648408021327914),(31,105565600006207),(32,130853696225419),(33,8892371096552592826482),(34,3394592767814343778329),(35,76473229064755917941514413),(37,118210050842687),(38,5132053816704479154100060533514386),(41,1630361895557537869),(43,1035941726299537547),(46,38884584370724170689115804658775310350),(48,35363220289262872636243974),(50,916177787583101432530488442964),(51,134700644655253),(52,42041886221535592520729387290466631795),(54,1121528813870129336),(57,124255217016946),(58,8338910223695779127410),(61,65288783476244755810246792),(64,508963938672173104),(67,7895909108660830953552),(72,544999332760969272),(76,837770146273615987),(81,8634044614227690414194),(89,138548934803518),(92,1139513520599122034),(95,1139547609688113266),(96,1139527816330846322),(100,8228090130620428148799),(106,1540279456911474758),(107,9150666051479267631272),(109,837770698042974323),(113,1441187618846343197),(114,9150666050929243381894),(115,35738289143856),(116,8228090130622172971143),(117,616562452064250361556197621874),(118,122608097370293),(121,130856850423974),(122,4868318101745410022139356793929753),(124,1121499123834839191),(133,1139543209829310621),(135,4243161012903637917718),(144,1324114368224616471),(146,1076478520992260231),(148,9187320822455069933703),(149,23623041104),(153,75264635300050911911919730),(158,891425031574052344718489616454),(161,4132543599405718667321),(162,100617193595030),(164,56523849860059964751527999),(165,72846562335917168020291753),(168,8855256894083166822423),(170,9187577545776040059014),(174,13355924648406880313355),(175,8634112156672665083962),(176,6368961373794592717348336134709297),(184,129205234262155),(187,8634112154473641828406),(190,508956790034489373),(198,1139547609687761010),(200,235859875168344),(203,579425459663488706752232800306),(204,616567892599378012461369319538),(206,1135026965751185471),(208,626471413208817969238260490354),(217,562999987039354905),(218,504431748856512552),(219,4868318101745410188774193951866967),(225,1121528814339891369),(231,9298217485518836818062),(232,828762948898177171),(233,100617462112370),(235,995415378242396303),(236,981890282352779328),(237,102816619585650),(238,100617327632498),(239,102816350888050),(241,337597663179689094363691467098743180050546),(242,118761685827734),(243,2810212435535938051168738219899675855905292314),(244,74962256293718162583183475),(245,3793263735438554786575352534868118),(256,6899834467178045816895),(257,12987642854854590390352),(258,1414163272303001626),(271,1932160244524965910),(279,299613227610234533879558365228),(285,118209782169739),(286,70730351783723065270427790),(288,111829881547431942942285874),(289,9298122869241979469886),(292,69823804974949733995307181),(293,207),(294,71939757254718455763394729),(298,9335133493863415980146),(301,1558296054712647754),(310,129208119943231),(311,1139531664017686696),(312,1414163272303001642),(313,1414163272302936090),(314,11585118278274758623261),(315,32438948806682),(330,96722847061616012892291128),(332,9150666037730405482558),(333,1842040971433844776),(334,999914576064487513),(336,23623073872),(337,1085496718316552372),(339,8892402629446565740717),(347,129758144512187),(349,76473745587105728291856498),(354,9298028311794029068460),(356,1099002567986659442),(357,693632411631820823),(358,14429921343),(359,1441187619047702576),(361,11806208975238779568176),(362,792352958149339777467081539640),(363,68725584298046),(364,1441187619047669808),(365,842273745699692607),(370,220457719136328),(381,128649974218776),(382,76473745650164368942637170),(383,827042477460455760500823244872),(384,559616001109942325397215953010),(386,9187564047073933918377),(387,122056126701703),(388,127008090284167),(390,8892371099301103386793),(392,323987697893114046118095276796853003337862),(394,1837517581872365639),(395,59822521210098784730594229708680224808),(398,71939609505102387116884031),(400,1049459124130619506),(401,7416487435122425118868),(402,986406529921523826),(403,1139543212648005808),(404,6174736446),(407,2547774),(411,108208048433037489553850406),(413,1540278906014588953),(414,6774587278111916776881606179225670),(415,589330491430671611160876916851),(417,1585329197348937757),(418,138549002207256),(419,824258247879999602),(420,8670960626972531286130),(421,981897982156300435),(423,124258908258418),(425,871610736320549318882520326214),(426,66526292607038),(427,55497418989722276008234279252146061382),(428,13429788193594314154028),(429,37481165033591828967522366),(430,71939720379244706920841386),(431,1630361895557636173),(433,995415378242396298),(436,75264413790487296104267918),(437,76473745654644329338511513),(441,9298280541962477576307),(442,12322906976431257542726),(443,1504246261309063182),(444,1504246261309030414),(445,1504245711217672206),(449,626472924366169032225384177778),(450,614091105863399064088058634408),(451,623994324019996187069093888170),(452,72845971923012668978757774),(453,414381199000584218),(460,76473708761179823164465352),(461,8006850813222993854616),(465,72544330826977463433248910),(467,931005870987166365753912754266),(468,1135039063265132731),(471,1085496717980950733),(472,8670811972445465002098),(473,626470506440742849764356898996),(475,9187577556224219463794),(476,117112149532786),(477,120410953375858),(479,69823804938910490273439886),(480,120410684416114),(481,981902380739747955),(483,129205167005838),(485,76170407264504506205298844),(486,626464158805286995980201558130),(489,842273747578871958),(494,968388282986971275),(499,12765709907790410670106),(504,1540279456911376406),(505,1540279456911474710),(506,1837518681048334361),(507,1558295504352788506),(508,562985691710357533),(511,4612231017210124419128),(512,127008761004201),(513,8855301948774091194429),(515,23623073880),(526,76472675203001115533099033),(528,76473450479738995382894798),(532,36271058496239748084465688),(534,1040454121751445674),(536,1080983771161509969),(538,136903761952921),(539,16175161566),(541,136354006220952),(542,1139543209829310579),(546,279253966913945622),(547,544999332492329016),(548,3539006),(549,3407934),(550,1099002568859426930),(551,129207784399021),(552,9335174026812032729202),(553,1139547609016713330),(554,5111706999458292946204020798054425),(555,13577366650333239771216),(556,8338932741693915963506),(557,8486475169637500305608),(560,990912328102002771),(561,76170517976490847184847002),(568,4612208498112677388350),(571,76472675203001665288912952),(575,139103053766856),(578,869297544567668850),(579,3506238),(580,3473470),(583,16913219677),(585,414381199403401290),(586,827018908498869183998549639238),(587,563013731203137596),(588,1585405623943790679),(590,827014676889565655717609332750),(591,12765628834750780792858),(592,12322888959833724805134),(593,1040451924875460722),(594,1053962173465280650),(596,13960339654),(600,1504253408134668358),(601,75264524642104469267742834),(602,846779545558401138),(603,100953275899619970961244239),(604,5906235454),(605,562985691509047338),(608,136905640812658),(610,129208120270962),(612,15436898419),(613,15705333875),(618,9335043396031472877736),(619,8892402591509253390478),(622,9298244509318174343337),(624,100954161428869262558674958),(625,76473708761184222754504909),(626,4612194984016132833342),(627,851283145991192733),(630,3948013103325702045758),(635,4243233078742872473638),(637,76171477306278366571667608),(638,13208413748962376736809),(639,522480785270915134),(640,846779546565034118),(641,33853797224871843798065196),(642,36271648864101102483046444),(643,136904701427881),(645,1085497268072218825),(651,71032878409036154950516904),(654,614090803558139192279956045990),(656,108205650081569638345097286),(657,7708172341677700124820318760296474),(661,76473745564587181741637746),(662,481939041164967978),(663,1135043460169924671),(664,50583440990270),(665,1017931725836279922),(667,35737819283481),(668,1085495068511805582),(669,116010826260627),(671,132506923581613),(672,139100771729565),(675,4169446095851568455709),(676,7785363769252576936051),(677,128650578813027),(679,6774550139004043850762386988482574),(680,6174670910),(681,7707625169460437423097580949741640),(682,9335137998015013953709),(683,4243233078743140909098),(686,8892389100502721577075),(689,8781708637711677890730),(690,9335174030110903369933),(692,75264524673627467636146349),(693,139101979648157),(695,129205166882958),(696,9298194954321929101383),(697,76171182144862937689718954),(698,1058472920589369458),(703,9298217483319410794650),(705,15503941839),(709,4612194975767178231867),(710,4464621020978478563384),(711,100616522317962),(712,139102986346675),(713,8671010148971816534079),(714,1657386792259289136),(717,1121499123901980838),(723,950359589014364275),(724,1499200),(729,118210050629767),(730,134705409581170),(732,124808731189362),(733,134155586912370),(734,134155586650226),(735,134154512908402),(736,8634062630277010899082),(737,579422134675082694567583178890),(744,827020117424760862824603811854),(745,3440702),(746,297140974715081595626671513649),(747,8486466157489234174016),(749,139104933027954),(750,136905641074802),(751,139104664068210),(752,614090803520930393326292025372),(753,1117027411990839411),(756,9187582063122851659957),(757,1585405623944298648),(758,842271545871089778),(760,9298276030116244635762),(762,1117019166324744326),(764,1121523864255766681),(765,1693419988130267224),(766,1693419988130267192),(767,1693419988130136120),(768,1693419987324829752),(775,1121525515402305717),(777,563012081130389533),(779,1085490118025093273),(780,66524816007216),(782,1711436585663037532),(783,842266599142613106),(784,1121496924475826326),(785,97311141642296),(795,1017933926738837618),(796,9335174018562608398450),(797,50033148256285),(800,4612231017210393067580),(801,4612208498113751007292),(802,100949475293838796898099214),(803,9150666055327894225031),(804,193530690732124),(805,8486470661086043594866),(806,9150449853955188408377),(807,1121515066619011186),(808,96722588789153246367694908),(809,9150666037728257966142),(810,213856219643910),(811,1012672735236750103585969545256),(812,837770146072289395),(813,1085470326815826055),(814,162181455118376),(815,120409074057386),(816,12987624852554333225052),(817,224853617901608),(818,517946946456313882),(819,3481969),(820,846820508149126327687409426454),(821,3547451),(822,1860111448459337810),(823,69823805015486530030190735),(824,71032730835103358228185226),(825,101167351873674),(826,1058448729051570290),(827,220455571390504),(828,216059672625224),(829,72846451641950175097372841),(830,616566986126441793166385987757),(831,9187577559522083152025),(832,3350823),(833,1040433231030558870),(834,544992735422562360),(835,981886985562701887),(836,129361814882671981649944602),(837,68725382823965),(838,1116998272919207993),(839,8781704123664945217702),(840,9298276030114096889970),(841,3039543),(842,3449143),(843,3547447),(844,76473561092630749182853276),(845,11843327642267988451354),(846,3416379),(848,130854434537611),(849,15771943051),(851,127005942538393),(854,3547457),(855,62128313196606),(856,8781492436888594768006),(857,222656742391880),(858,129205166981262),(859,1121515068766822581),(860,1585386929964130384),(861,224306009833544),(863,76171477202680176609706046),(864,1837662170402979919),(865,3383631),(866,1523775),(867,102816283836555),(868,3481935),(869,3514703),(870,3187027),(871,3383639),(873,4243165518152600313878),(874,1135026966689980494),(875,3514711),(876,42041297796418856933272514777275891734),(877,1071985917487882413),(878,3383643),(879,3416411),(882,3514715),(883,68725584363582),(888,623997044324505298112966164651),(889,75263823593769875378110648),(892,981899631557959818),(893,623994324019996187069093888173),(894,119311374590104),(895,3449191),(896,3481959),(897,7084252335878412132379),(898,1040451924875911282),(901,1135026963065856024),(902,3416427),(904,119861331779735),(905,121510330515570),(906,101167351931015),(907,8892380108697233653930),(909,8670866033784076222602),(911,896306371617738378730550288463),(912,76473745641159920144719986),(913,1139531664151781490),(915,1139531664554434669),(916,3416435),(917,3449203),(918,1121523313359126711),(920,1099009715550740594),(924,32342566113845914806902846),(926,1117024663345430617),(927,9335151502214208848040),(928,139102986379445),(929,1117010367815032890),(930,136904768463029),(931,11437499272096421175318),(932,7017941531336868295232132298719238),(934,213311497658440),(935,75264192533143952200892568),(936,121510666248348),(937,508957341333971006),(938,3383667),(939,100617461899411),(940,105559291002942),(941,71939609680748272357286003),(942,34760417753075723381891134),(943,103915929870504),(955,1121525515335147634),(968,105561236906039),(980,5111761502069282085085691826634816),(986,134705007009907),(991,121510196109427),(996,78),(1001,508963937866727472),(1010,680077632351952946),(1018,539806542260356221669128781874),(1025,120410953179314),(1031,6937153602761000305435512970862614),(1036,12618036865563303231567),(1040,1058472920991850669),(1043,309521584070553915114519986205),(1046,1117012562409136157),(1047,1058467972988493963),(1049,1504246261309063238),(1050,1504264403250921542),(1051,14832836817),(1052,13651613032275862511698),(1053,1441187618913476656),(1054,9187451427393482580082),(1055,1117019161626460249),(1056,255032272741467601822619418634),(1057,8855473096552094556231),(1058,1117024659184681049),(1059,193520154042445),(1060,3449209),(1061,3088705),(1062,72544146395566073649102998),(1063,616566986126441793166587379918),(1064,986406529451376754),(1065,132502762373262),(1066,1826902),(1067,1121528813870252208),(1068,13872496542212319518776),(1069,9335137999663073304749),(1070,1121528813870252205),(1071,1121528813870080173),(1072,16174653579),(1073,76473745650164369345388712),(1074,508955141706661902),(1075,9334894775044209459368),(1076,950362337122140307),(1077,3383358),(1078,616567892525618061064776859854),(1079,9298280537014675341427),(1080,8338928240844812271730),(1081,76473450479738995181469900),(1082,842274297670189194),(1083,837755298839748666),(1084,1139547610761887858),(1085,1080983767806247005),(1086,842273746773524594),(1087,626470202548869288847622889587),(1088,8781686107067009581190),(1089,3394597274163891191830),(1090,3800425643785501270038),(1091,1121511768218574962),(1092,414381199403401242),(1093,1121496924475957398),(1094,1085498366912733360),(1095,1139543211641364653),(1096,1076478522535624838),(1097,67103426741923787801411699),(1098,139104596893867),(1099,2629947),(1100,940906974040123966614305194044),(1101,127558852821175),(1102,9334894774494520754291),(1103,3948017612972844769342),(1104,3121505),(1105,101167351881842),(1106,124259646742642),(1107,3514721),(1108,8523238027003419541567),(1109,136905372598441),(1111,1040433780785995891),(1112,5111642646223766930732129627259014),(1113,4243165518152533000218),(1114,3099395317540793450536),(1115,7084252354570109820987),(1116,130857521455246),(1117,824258249557745814),(1118,67103500542410331765948531),(1119,9003029041347177382002),(1120,3449175),(1121,1949915),(1122,127005875388566),(1123,846820506821127387566534443087),(1124,1117010367546597430),(1125,2892119),(1126,3416445),(1127,1121515066753458290),(1128,1121528814205919401),(1129,12953485489),(1130,13892976810),(1131,213310893555784),(1132,1139547609419415666),(1133,1139516821147631770),(1134,9187577559522553233577),(1135,124257498996850),(1136,999919526350078094),(1137,102815814008966),(1138,102814740201606),(1139,12550627462),(1140,1080977173152145472),(1141,122056126677131),(1142,122058341269643),(1143,1121528812057993369),(1144,13892796566),(1145,132504104698040),(1146,1139547610090455154),(1147,12765664862997775466522),(1148,1080966170586767418),(1149,34760011924706101771681818),(1150,119857237131326),(1151,1139547610493419634),(1152,136905573990457),(1153,127558852591799),(1154,127005875323022),(1155,124259378307186),(1156,1135009371148263485),(1157,1441187618846318617),(1158,4746623651378383082843009983168538),(1160,1441220604597854264),(1161,68723839295536),(1162,130854434504843),(1163,68312389450507019835555954),(1164,118209513709706),(1165,623997044287575771271648575603),(1166,76473745668173272511332504),(1167,102816686727315),(1168,4827792911128909064962135377150123),(1169,1558330689396105298),(1170,9335169526508390031475),(1171,16107872465),(1172,1116994424628682904),(1173,6936818044912748806259),(1175,76171219038350535755694252),(1176,623994626362167563072124059817),(1177,5111781311226268831380319266767016),(1178,1116998273120780461),(1179,58337570698438026057629811),(1180,120410953179307),(1181,6936818046562150465651),(1182,8781704123664273916042),(1183,1139543211641249949),(1184,118207634555014),(1185,14429642890),(1186,102816753819802),(1187,98967926169768),(1188,842273196212314227),(1189,1958115),(1190,1918659564040838266886),(1192,1071985919098314891),(1193,35738289111088),(1194,193522167414871),(1195,1974479),(1196,103367400792108542871592982),(1197,12282159242),(1199,35738289143864),(1200,8781704123664273883274),(1201,129207784521915),(1202,1974350),(1203,76171218835662161023672476),(1204,120960977617083),(1205,6899902032168378056819),(1206,132505379938511),(1208,846779544618819698),(1209,1139543212648317098),(1211,1121523862846480534),(1212,9799065738),(1213,1121518915044114601),(1214,139102986403957),(1215,3481963),(1216,139104060407989),(1217,999919526350348423),(1218,130853293596814),(1219,11585073225236054728730),(1220,126451555590243),(1221,1103481976277581939),(1222,1099002568590942322),(1223,71939646596776410226499790),(1224,12416393279),(1225,186372858675272),(1226,9335115471768325095592),(1227,1139547610090717298),(1228,846779546565165170),(1229,14020088508102268911676),(1230,9335169523759611019379),(1231,10201276503),(1232,69521425950599287017750671),(1233,69521425950599287017750662),(1234,9298280536463375671411),(1235,13577366650333239574576),(1237,8191349782456284315798),(1238,1932092074401251350),(1239,131954281717937),(1240,74962293218737005958660296),(1241,522480784197009458),(1242,842273747176202390),(1243,1116998273120706712),(1244,115461405974642),(1245,1121511768487010418),(1246,193522435842136),(1247,9187577558970179969174),(1248,8634112159971199967296),(1249,874060931337305936670510252112),(1250,3984978655114472964138),(1251,9187577558973267247304),(1252,120410617757883),(1253,1121524965713928361),(1254,9335151511563212128460),(1255,130854837248173),(1256,136355885326525),(1257,8338874179505261527154),(1258,986406526230118514),(1259,1139534963089514610),(1260,842273747041992818),(1261,1121520564311597170),(1262,139104060383445),(1263,56826413437437686773530766),(1264,193521630511183),(1265,977398780709625990),(1266,1139547610761625714),(1267,8338910223695174844530),(1268,9335174026812368273522),(1269,1071953479747199122),(1270,1121525515335049330),(1271,136905573990569),(1272,100616455217266),(1273,999919527894032538),(1274,9003029023752843591794),(1275,11806974655895244881976),(1276,12322906976431257542670),(1277,96768433135751),(1278,9335169523759611011187),(1279,9335174029561348718773),(1280,9335133493863080435826),(1281,562999986703908926),(1282,27506161805062804009533446),(1283,139104597278893),(1284,70730351792736862400528588),(1285,1139547609419292786),(1286,120409141239986),(1287,1004402780179947574),(1288,139104932995265),(1289,13356005721448725102666),(1290,1071959527463927963),(1291,224306345467980),(1292,5111783786803820583133962007117939),(1293,626472923849565622568469332082),(1294,1761487),(1295,1657386792527913033),(1296,4243161012353412309014),(1297,136902151184556),(1298,193522167308361),(1299,68724845953053),(1300,76473745650164369412382834),(1301,14020088505352482938909),(1302,4746633558828518346236402448023667),(1303,72544330691842533959712907),(1304,792352656618937716401284513816),(1305,76473745587107379573063794),(1306,999917878962176135),(1307,517946396431958042),(1308,136349642858551),(1309,69521425955105635693084872),(1310,12766200791353097052186),(1311,1135041810433212531),(1312,75264487744112722557165768),(1313,136901614297260),(1314,539798077787366040311618289719),(1315,8043645190834743615543),(1316,67103463356118930945458198),(1317,102816619479187),(1318,7505070978810781986970028349177906),(1320,1103501769634365555),(1321,1121520566325100658),(1322,71939646596776410226475208),(1323,1558295504352665629),(1324,50033148280861),(1325,1103511113335922856),(1326,4612194984014454964272),(1335,916146359274931756155043266610),(1336,1085498367919128681),(1337,916146356987535491015058538524),(1338,12322934004626561294410),(1339,5030631864864080928434536962392232),(1340,98416425255046),(1349,284757342233196325944452268058),(1350,16175128798),(1352,76171219020329538498928782),(1353,103366643826845),(1354,102814740267142),(1357,120410684416142),(1359,579425459663930110096941596806),(1361,1121524415823511724),(1363,100617260679306),(1370,8523395679382683443335),(1372,14295900366),(1374,9298275991629310173273),(1375,1540278906819895321),(1376,225331384385924658206408327174),(1378,1666466560019808338),(1381,13577366650333239771215),(1382,15772401871),(1383,76473745650166570851860680),(1384,9335174027361318961352),(1385,13208337187768711700559),(1386,1139543212648267957),(1390,139103053611165),(1393,999917878961135687),(1397,1085498367919333552),(1398,12618090910408166268998),(1399,103375480398456633684475911),(1405,129205167079578),(1406,61147003124512628533347499552801423432),(1407,71939609680763667063554182),(1411,134702188298408),(1413,1071983720075436198),(1414,1139516821147566234),(1415,1139543212648243404),(1418,1085495068377850032),(1419,120409141239978),(1422,1892574),(1426,139100906021032),(1427,118207634620554),(1430,1139544862318362829),(1434,15772475614),(1435,127005942538416),(1437,71939646596776410427867342),(1439,136901614207129),(1442,1139539913106481325),(1443,1139544860908806325),(1444,1139547609687875765),(1455,1139539913106366621),(1456,1121523315305275561),(1459,842273747645841542),(1461,8523238036351483216022),(1463,1845914700889494800027449255190534),(1465,1067475172176052429),(1467,1121530462130856089),(1470,1139544862318100653),(1472,76171514199768713148104873),(1476,9335174029561080512725),(1477,921139219441970303187357958226),(1479,1121523865060548665),(1481,1842034374364004401),(1482,121510599155912),(1489,205064556347464),(1491,508966138500808783),(1495,1121523315305160857),(1498,12618090910408166268950),(1501,1139547609419415733),(1502,1139547609687883957),(1503,9335174031760506552529),(1505,1121523315305357481),(1507,106115220611121),(1508,1139513522210095258),(1513,102816485294234),(1516,129205234262170),(1519,981904030141407378),(1521,127005405561001),(1522,999920078253801619),(1525,9150404784419448447030),(1529,122607761047606),(1530,1049465169229701254),(1534,106115557187752),(1535,103366643761299),(1538,109963579162761),(1539,13651113095330338922551),(1540,1117025214578606253),(1544,6899906535768877908119),(1546,130304208887976),(1547,8781686108717082607786),(1551,127005942538390),(1553,846779546430816403),(1557,8781690629910171271334),(1558,118209782366343),(1559,9335151499467107565724),(1561,111829918476942290041921591),(1563,11437499272096421175334),(1567,193521630543951),(1572,1441187619047702584),(1573,963870386017198219),(1575,101167352037514),(1576,8634058074443668545626),(1582,3039585),(1583,9298140903427403153470),(1584,1925342),(1585,14631010397),(1587,1196175),(1589,102816418193576),(1590,846779544618811526),(1594,64986625826348284874268807),(1596,122060220350599),(1598,100617260572807),(1600,132502762340498),(1601,103366643851411),(1603,118211594363033),(1604,136902151209129),(1607,129205234262192),(1609,130854300237993),(1612,995415378779332754),(1613,101717107900569),(1614,1949911),(1616,1071959527262470286),(1618,138553096110173),(1619,1139547061341700269),(1620,9335124487216131694765),(1621,139103993348269),(1622,12886392895),(1623,14899568783),(1624,101716235460750),(1625,10402971711),(1627,14429667463),(1628,37783396492987539472703513),(1629,1116978479696125980),(1630,1117012564556595289),(1634,8670987648019868377226),(1641,16175194339),(1642,101716906614955),(1645,9335151511563211866284),(1648,1071984816499818638),(1650,981890284097585215),(1652,12885418039),(1653,1071985916481314985),(1654,8781690634856295448714),(1655,130853696102535),(1657,132503232192680),(1658,16174710961),(1659,1139540462124204220),(1666,130307094585510),(1667,13208386729564038815782),(1669,1071985366658392233),(1672,1121528814205984944),(1673,74962293209714411527602344),(1675,1139544862318485692),(1678,9187460452737296728210),(1680,139104060145757),(1681,15503966415),(1684,1974494),(1686,108863933186183),(1691,136353804386393),(1692,106115490054324),(1694,963883580156223566),(1695,1053959970750283865),(1703,1044952773643403353),(1704,13208337187767973437478),(1707,136903225057464),(1712,127005942538418),(1714,1058472918978617513),(1719,127008022921399),(1720,131407546204387),(1721,100616656593046),(1722,103366643785875),(1728,130853695217703),(1729,71939720181063231223423111),(1739,1067480120246591661),(1740,1071953479679983751),(1741,4612104892778641981480),(1744,224308761436232),(1746,6863017558368784269427),(1748,1071985915742765195),(1749,1071985919098486923),(1753,1121530463808970936),(1760,34155253821948813988233265),(1764,921139219441970303187357696050),(1767,1139543209359646889),(1771,950361788171845811),(1773,9150404801458388541468),(1774,139104060121269),(1776,9335137999664952344752),(1782,9298023808193999020188),(1783,1135043460169924701),(1784,138553095553086),(1785,76169411027718040785748122),(1786,130845172359183),(1788,6789090952341407989849),(1790,623997044324505270621484449961),(1791,122606016217116),(1792,1826906),(1794,1121528813870096557),(1796,16643727447),(1799,16107814993),(1801,102816485367922),(1803,9187577548526832779416),(1808,9335137985368885264541),(1810,136343804387383),(1814,85766269542459),(1816,1139543209829400749),(1817,1121528813870317752),(1822,1040455773703315625),(1824,14966014030),(1826,1826894),(1827,111829881506892948957519927),(1829,1135035763588415581),(1830,1139547610493157490),(1833,9187564043223831052456),(1837,569519521387309359251695526038),(1842,101167352037529),(1846,76473745668169972097417368),(1848,1117005967486820430),(1849,1116994972370542650),(1850,1139547609419407541),(1851,1135043455740772441),(1853,1135020366264770638),(1854,1135039057962598493),(1856,1135024764043100249),(1857,1035911484024758359),(1867,8486484144393913065499),(1868,981886983817895994),(1870,16644751449),(1875,1080981568514555993),(1877,963872585039945786),(1878,963856092365529116),(1879,14362542169),(1880,1040432681274458250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456483 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28d4027c4130971 0x161c2bd8e0f002a 0x161c2bd8e0f0aa2 0xbbc0f34015995a) (w 0x29441d2840f009a 0x321c11480b70f7e 0x54112804b10fa 0x383c0158023021a)) (q (w 0x29c05e85b3000a 0x3842c085870af6 0x327409284ab18f2 0x359426483b0802b) (w 0x16044e781170d42 0x8e0b688e717a6 0x2c3401184370751 0x54255816d11ce))) (q (q (w 0x12e2558d288057 0x17b2026c1111261 0xaac46d816b10fe 0x1f60258015161a) (w 0x1f0a04dc97118d9 0x84a05bc7b70002 0x1a5c05b870b046e 0x46414c85eb0dea)) (q (w 0x23b465281a30106 0x17b40f1877900aa 0x131c34881c704f2 0x26c16f8a1d163a) (w 0xb400a84ab090a 0x41c03e804b0056 0x15c4a041258212 0x170a0c5c01511e2)))) (q (q (q (w 0xb449c89371292 0x32e42e841958056 0x250a0e6c0510ef2 0x1b0c0e681031292) (w 0x2dc38585eb0dd2 0x383c0ca8ca50532 0xac01684ab0316 0x424083807d0096)) (q (w 0x8dc297418b824a 0x46414081c70426 0x5ac48a83bf05be 0x73408182cb1286) (w 0x1bd437486970d86 0x12ac05b870b0bd6 0x383c2c2802d0212 0x62c0f48195194a))) (q (q (w 0x494025802b0996 0x32942a8807d020e 0x62c0f48e0f032a 0xac08381250996) (w 0x1542092c07d0096 0x2f1c4d3418b994a 0x1dec000880d1132 0x1bbc33382cd039b)) (q (w 0x62c15086eb119a 0x41c0ca8ca50056 0x78e025807d1c1e 0x79e40580011049) (w 0xac0ca818b03c6 0x12c03e8e0f020e 0x23340e681e6832b 0xa8437786eb0cce))))) (q (q (q (q (w 0x1f47078107194a 0x736166802b0096 0xeec48c83410de5 0x73440189d510a2) (w 0x12ac58e8039059a 0xf2a0e6c195024a 0x21441dd80090682 0x21ac3a541e3802a)) (q (w 0x14cc0f1818a83d3 0x7340838039098e 0x383c2558195163a 0x1f4015804b024a) (w 0x5454a402b943a 0xae015803981b2 0x209a025c0150011 0x8cc4af407d846a))) (q (q (w 0x6563738794824b 0x18fc0cf88691121 0x12c05084ab0206 0x1cc2025c0150072) (w 0x3bc35888b10c52 0xac00a83bb12d2 0x252425588ed00aa 0x5ac14382890476)) (q (w 0x1da200ac0390096 0x7360ce81ad01ce 0x174c34a82150ec9 0x6740e681a30232) (w 0x23b404180550056 0xa2c14481c7002a 0x12c11d816b050e 0x257a00ac4ab0072)))) (q (q (q (w 0xaec3468769195a 0x18fc4a581171962 0x2f4c4a480970056 0x12ac47680550516) (w 0xa1c00a82b30476 0x5601c804b02d6 0x11cc14b852304e5 0x5bc44040398186)) (q (w 0x12e2c0800300aa 0x30da0d1c0cd11d5 0x12b469141cd865e 0x5bc2658aff03c7) (w 0x15ec0018905025e 0x1064408416f80aa 0x7360e687648417 0x84e3dd89c50f65))) (q (q (w 0x10644aa88cb15d9 0x13dc3e6427388da 0x44c431427b8f9e 0x119c1cb8dc08503) (w 0x14c429b84b91216 0xca214cc4490d5a 0x3a6419442ab88ca 0x1df414c87968577)) (q (w 0x1f1a14cc46d10f6 0x22ca165c7d10d5e 0x58c44e42df8186 0x23042e942e3822e) (w 0x71c2df42eb976a 0xcbe26283a8865b 0x16721a0ce090651 0x2421a8c321064a)))))) (q (q (q (q (q (w 0xd443b687790f22 0x7040c2862f0b8a 0x11942b38cd315d6 0x424132409188fe) (w 0x44408a81c19c62 0x106419442658412 0x1db43bc826519d2 0x251c58b426588ca)) (q (w 0x1bc2d289d113a6 0xc84192898d0c6e 0x99425583bb1356 0x454104847f0122) (w 0x24624085670222 0x1ab43b48e251891 0xaf4674828b0892 0x2462b380910c66))) (q (q (w 0x144c132cbbf0b49 0x2794240818515a2 0x159c048818d0bb6 0x1da411482d48123) (w 0x16944a381870c22 0x44408a8551071a 0x61e22486ad0a26 0x33a42b3846508fe)) (q (w 0x101a15ec091087a 0x1ba423282bd0826 0x24421e8ce910d6 0x257c10685ac857b) (w 0x1f143e7815f1a0e 0x174c39586ff0f9a 0x2f4230420d99d2 0x8340e586650b5e)))) (q (q (q (w 0x1cac2e2885b06c2 0x13cc21e8ce90ba6 0x13244b9851315a2 0x18cc1458e050302) (w 0x281c048888f0ace 0x167a048c57b057a 0x18cc0c280910af6 0x257a048c567057a)) (q (w 0x244653420d8c9a 0xaf62538d288123 0x24604885771185 0xb5608a82b31339) (w 0x61a190c1b91a21 0x33a456e8a110ace 0x61e49f84651422 0xca2192c4650aa1))) (q (q (w 0x24fc23281870826 0x26ca0c3ca1119d2 0xb0449243518756 0x18643b44361830e) (w 0x61e0c38ca686cb 0x142c1b7c38d0aa1 0x3040c38e2119d2 0xb041b0863308ca)) (q (w 0x702060c10b0ace 0x44408a82091422 0x61e67483408217 0x15441aa882d0f55) (w 0x38c148869a8383 0x1e943f087cf0186 0xa4433242c19016 0x1c2418b8dc886c3))))) (q (q (q (q (w 0x8c433b86630e66 0x15ec6f043178456 0xc5c311895f0516 0x159c0ba86150b12) (w 0x33a42e9872b0dfe 0x58c00c43818216 0x21ca1cac1110af6 0xe021cfc55512ae)) (q (w 0x13241cf85f30a96 0x56449543818122 0x12fc4b287e10076 0x1f743e287e10566) (w 0x454104839f0702 0x33a4244897f0992 0x1f121c0c0910216 0xb54326828b12be))) (q (q (w 0x1dc21d0c567124a 0x33a410483a10702 0xd843ef43818216 0xc5a1b0ce970f46) (w 0x30c0ac897318a2 0x38c4c38271046a 0x5d430a85890522 0x19ac35681cb0992)) (q (w 0x174c39586ff0892 0x42c1c0836119d2 0x42c3b480910182 0xe8625f87a48187) (w 0x18bc2e2839f14e5 0xe8418b439f8ace 0x6044af8973046a 0x30c3cd839f0516)))) (q (q (q (w 0x174c37f872b06c2 0x162426483810396 0x33a406081750c2a 0x3442061c0910216) (w 0x257c0738ddb035a 0x159c190892482eb 0xc9667483248303 0x17f411a87030fb9)) (q (w 0x1de41928a070b8a 0x261c2cf838d09e6 0xa2c702818510b6 0x15dc06085670302) (w 0x2124224866b0186 0x42c67480910ba6 0xc862b383208303 0x171431684650541))) (q (q (w 0x1aac42488a70bfa 0x19343e28c490d52 0x15dc2cf84f30faa 0x17f44258c4886c3) (w 0xe340c083608703 0xb54145818510b6 0x30c2bb8321124a 0x42c67485670412)) (q (w 0x60611a83808187 0x334c19484130265 0xb541b785a085ab 0x159c0c684650bb6) (w 0x60441681748643 0x33a4104855103b2 0x13cc08580c10122 0x15dc2d0838d0b3e))))))) (q (q (q (q (q (q (w 0x216a0bac567194e 0x159c4f2826905aa 0xb560c684650bb6 0x1c4c390834b03c1) (w 0x4cc2458371098e 0x165c41b836712ca 0x6342ed826505aa 0x45410481751a22)) (q (w 0x33a406080910ace 0x4ce13480c30216 0x279407383650fcd 0x159c09981ad030a) (w 0x4ce061810b19d2 0x2c540bac1ad01cd 0x1d44452851b0916 0x223c10641e199d2))) (q (q (w 0x15dc669876903c2 0x30404881110412 0x4cc061810b19d2 0x614538818083c3) (w 0x159c44786330faa 0x29c2106c10b19d2 0x1f5432681810c46 0x22320c0cce90412)) (q (w 0x18bc1f1848b02ea 0x2442b381810566 0x8340858ce90182 0x1db20bac13303c2) (w 0x33dc4d880430682 0x76415986330ea2 0x159c0f081750f8a 0x42c67480c10122)))) (q (q (q (w 0xc82099c1330186 0x4cc4f282b3030a 0x42c67485670412 0xe3419241338186) (w 0x1d440c281111a26 0x159c31680c10122 0x42c09985c516fa 0x2df415981850642)) (q (w 0x33a410481330b8a 0x1db2099c0c30216 0x11940218175830e 0xe6400b81748087) (w 0xf8c3a8848b0086 0x18cc31789e508ca 0x42c06181330516 0x10e2b380910182))) (q (q (w 0x83a015c02b001d 0x30aa048c2110242 0x229c24340c1863e 0x15f46338da88187) (w 0x42e0048113026a 0x18dc039806f13a9 0x1714196406f922e 0x486279845680e7)) (q (w 0x71c0e585410f8d 0x1dbc61987668267 0x20475381b682eb 0x1b141b48109035a) (w 0x32941f485510f92 0x129c083818a8103 0x2020c0c4ad1c1e 0x320c4c5860b09e6))))) (q (q (q (q (w 0x60436282a5050a 0x12b4253863d1c1e 0x3f4083802d0eda 0x95c08984ab01ee) (w 0x39b2036c25700da 0x95c03685e70572 0x2a8a036c1090956 0x20670b860b140e)) (q (w 0x18bc0c0cc15034d 0x20417082dd04ba 0x132c0b3818e830f 0x122c52a836d022e) (w 0x18ca0c5c7510c4a 0x180c12e818b0302 0x61c2f282e105ba 0x26543138d388303))) (q (q (w 0x12f43978c068317 0x1d9459d8191148a 0x1db45e185110826 0x34e20c7ce0f005a) (w 0x6040c7818b0f6a 0x1b450881870b8a 0x3f408484ad0c7a 0x12ac0078107094e)) (q (w 0x41c25388fc8303 0x61e08484ab1a6e 0x1ebc3c083ab0089 0x61c00686871d32) (w 0x1db4253800f0302 0x42408384ab005a 0x61e36288fc8303 0x14720c5c107094e)))) (q (q (q (w 0x164c45484cb09ae 0x3f425684ab0c7a 0x129c0c588fd01f6 0x61a0c5c109020e) (w 0x1b44d288d306d2 0x41c253863d0316 0x15420c3c18101fa 0x3054688818b9c1e)) (q (w 0x234c65081a70d8a 0x34dc5e1806d022e 0x12b431e81870826 0x3dc07e81090956) (w 0x129c0838181194a 0x6061d5889e80db 0x1de20c3c39305ad 0x63e0068e0907fe))) (q (q (w 0x45a0c8c22904b2 0x208426541b78cf6 0x93c0978aff022e 0x12b4255863d115e) (w 0x14f41988a0283c3 0x59c1d5800d1a0a 0x1a4c723420d8c7a 0x83408c8765186e)) (q (w 0x59c1538387097a 0x12b4253863d022e 0x2812106c4ab0eda 0x3142e6808d082e) (w 0x280c24b84450ea6 0x72c149881f1166 0x1eec08b87e10cfa 0x12b431e820d0996)))))) (q (q (q (q (q (w 0xeac006889f00da 0x63c12f84ab0eda 0x1db4114819103c2 0x2343a4418f8956) (w 0x105c20a86df018a 0x1d4c22588b3088a 0x6460e583ab001a 0x17245768ac104b5)) (q (w 0x230436f80c5011a 0x112c45984451366 0x72c1d5800d0ba6 0x45c12c88310832) (w 0x64441582a70cf6 0x227c41282290c7a 0x782106c3ab001a 0x11ac0c741e1848a))) (q (q (w 0x7860f087c3031f 0x12b410681051949 0x7840c784a70956 0x129c3b784ab0eda) (w 0x257a0c7c4ad0ed6 0x63c3c187950526 0x1d9c006822900da 0x215c265898e831f)) (q (w 0x285a0f0c509064e 0x7843c786af1726 0xa2c14681ad108e 0x21ac4af89530dd2) (w 0x8a431e87830f12 0x84a106c00d0eda 0x15844d98c3304d6 0x18c431985c50a86)))) (q (q (q (w 0x342e9872b0516 0x6443b2420f8756 0x1912109c20f08ca 0x1edc61b87471bea) (w 0x1b2c2e986950426 0x2c2a109c00d090e 0x391c56e8119097a 0x1ef4201820f186e)) (q (w 0x1a543958213101a 0x83e006876d0ba6 0x18242e281750ec9 0x10d470787d309e6) (w 0x342e9872b095a 0x15ac25384ab0eda 0x19bc0b384ca82eb 0x59e31e81a9034a))) (q (q (w 0x2fcc5078a570f2d 0x5d40b38119186e 0x83c34a86df0eea 0x18f408b85d30896) (w 0x12ac03684a7095a 0x340e64175801a 0x75c36d84ca839b 0x73408c81ab09d6)) (q (w 0x62431786330c06 0x251c25684a70c7a 0x964114825302ea 0x96408b828b04be) (w 0x6443f1417584be 0x1a9416987b10fba 0x18cc232800d10d6 0x6b408b8189030a))))) (q (q (q (q (w 0x9c20c4c06d094e 0x1d940e58c371b02 0x174c22586950d3a 0x8a431e81750312) (w 0x94c00684ab0eda 0x7820bac25f04b2 0x97c0ba8cf31ca6 0x129c31e820d04b2)) (q (w 0x1d9c03684ad0956 0x4143a84175831e 0x345c2cc84cb14aa 0x7ec3a081ff1bba) (w 0x12ac31e81b9022e 0x6260a684a7095a 0x45c6cb81851339 0x5340c489af04c6))) (q (q (w 0x59c08b418980da 0x7361278191825e 0x2f8c68585351339 0x18f40e682631c7a) (w 0x24d408282c283af 0x12b425581d7039a 0x14d428e41cd80da 0xf0a0ebc63d034a)) (q (w 0x14d453b41e187b2 0x40406581a70ea2 0x12ac253863d00f2 0x4c4085808f095a) (w 0x12b42558cdb03ae 0xb02065c1150226 0x4143b2876f0302 0x12ac3b6806d094e)))) (q (q (q (w 0x32c1938465001a 0x7cc6ee81fd03c2 0x9140fd874103fe 0x8a42538189039a) (w 0xaac23b40cb8956 0x32c3c18d370f26 0x12ac114806d02ea 0x39140c78767001a)) (q (w 0x2f8c0b684ca8197 0x2222085c14d1c7a 0x9fc482417588da 0x37b449d4189918a) (w 0x6241718c6b034e 0x18f406780ff0202 0x3fe076810b00da 0x3294163885f0315))) (q (q (w 0x264425684a7164a 0x3b40858263050e 0x42c27380ff00da 0x63e07f828701da) (w 0xa1c0c7875f0859 0x31ac07f80ed0216 0x157207fc10b01da 0x132c0b881690df2)) (q (w 0x18f442e867d1c0a 0x5a625684ab094e 0x15446cb828b1a41 0xe4c0c3895f0f2a) (w 0xacc0238c8e831f 0x1e3c0c7870b0036 0x98408b826702d2 0x1e0c3c480ed0216)))))))) (q (q (q (q (q (q (q (w 0x8a406587c901fe 0x11e03684a7095a 0x1dfc3508d750ce5 0x2b3a065c11519d2) (w 0x1df42878b450ad6 0x1e5469b8d4f08ca 0x61c357855114b2 0x32a076c78f0726)) (q (w 0x1902065c70b0566 0xacc1588795194a 0x24940ca40ff8516 0x5a469b879301fe) (w 0x11c31e80cb01da 0x1e24256878500da 0x34da065c4ab094e 0x1e3c37384131c66))) (q (q (w 0x1e243858795030e 0x3fe5dd8aa281db 0x1842085c4131a9e 0x49c06040ff81fe) (w 0x179c2f281170872 0x61e31e80ff1cda 0x5c44958bff1d61 0xba452a84cb0a6a)) (q (w 0x12ac31e899d0bc6 0x5d43be4171895a 0x5d61428541017a 0x28c20b8c1f902e1) (w 0x1e343bf868d19d2 0x1bd419a8b6b0d5a 0x1b4c20384930106 0x2e9c3c7418f8756)))) (q (q (q (w 0x9bc0b884f30a1a 0x150c0c784650c62 0x61c69b817513fa 0x32c3c387890756) (w 0x1b4256878501da 0x5c625384ab008e 0x2124560868d10b1 0x17c37682f916d6)) (q (w 0x101c24982730106 0x34dc3c9810f1112 0x43e23687870756 0x2cec37485c50cd9) (w 0x3fc28884070c16 0x45c236810f0216 0x5c415a82af0efa 0x1e1c1d580cb01da))) (q (q (w 0x12ac31e87850f12 0x11c03684a7095a 0x1ba4656886a8197 0x2d240ce40ed880e) (w 0xbbc283811710d6 0x11943b686cf15da 0x10d42b28e0e81ff 0x2a8c1c684ad0c22)) (q (w 0x1ba4095877b1692 0x3b4232846b01fe 0x12ac353806d094e 0x1abc373882a81db) (w 0x58c0b4889d033a 0x1a9c03684a701da 0x132c30781b681db 0x5a47198509109e))))) (q (q (q (q (w 0x3fe25684ab0c7a 0x3fc25380ed1019 0x3b467286ae8217 0x1a9c03684a70216) (w 0x6742f382e281db 0x71c2f384d48217 0x15444d9848f08ca 0x383c3b783ab0b8a)) (q (w 0x42c255876d095a 0x104c3068baf094e 0x3fc353806d01da 0xc32076c4ad0ed6) (w 0x2f2207fc67b0996 0x42e08a8b0701ee 0x150410383e5185d 0x43e1578631094e))) (q (q (w 0x18f42cc891519d9 0xc8c04183f082d3 0x5a42748a5505de 0x18f420386e90d9e) (w 0x5a6255876d095a 0x20444118ce90301 0x129c0b484191192 0x1f24255876d00da)) (q (w 0x7dc26586a701da 0x18bc232810f03aa 0x3fc157810b0c62 0x2522085c4ab095a) (w 0x1f4411410f81ba 0x20943d287e10f76 0x32943b783ab113e 0x674255876d020a)))) (q (q (q (w 0x1f24353806d094e 0x214a03ec10b01da 0x45c0b1810b81fa 0x12ac25680ff00fa) (w 0x2409886b480fb 0x45c5e9810101b2 0x3fc03e82a702da 0x12b425584a70c7a)) (q (w 0x132a03ec6a7021e 0x16432381310d6a 0x3f435a41018c7a 0x45c07e8ca082d3) (w 0x3645e98169024e 0x5a631e816d0012 0x45c65282af1905 0x41465082010316))) (q (q (w 0x2406c808f01fa 0x5a4265851d024e 0x18f4076807d0202 0x43c25584ad094e) (w 0x1f602380cb0d4e 0x1d9a065cc5d1c8d 0xfc3b1846d05be 0x1db403680470d4e)) (q (w 0x380425580af00fa 0x3aac1654047820a 0x2be510876e80fb 0x2cdc02081f3154d) (w 0x12e2076c63d025e 0x3b40c841019c1e 0x3fc076c4ad0956 0x390207fc4ad0956)))))) (q (q (q (q (q (w 0x20e417783ab06f2 0x54c4ad80511206 0x1040d480ed0a3a 0x12ac31e812f166e) (w 0x1ba43618755095a 0x12b407f8e0f0256 0x3fc5b080ec81ff 0x3fe0238855133e)) (q (w 0xfc07e80fb0639 0x132c33741698c7a 0x18f40d281a902da 0x1d3c284810082e3) (w 0x12b40b88175824e 0x3fc0b484ab008e 0x32c095417180da 0x344470787670eca))) (q (q (w 0x5cc3378535097a 0x59c02081a50352 0x1dbc3b6863d02ea 0x11c25384ad02e2) (w 0x1b407f81690956 0x1b4c23286d88197 0xeac37380890ef6 0x1dbc3bc87650ed2)) (q (w 0x32c346876d0ec2 0x12ac02384a71d5e 0x32e03680ff02d2 0x3fe1c688571c1d) (w 0x1d84057c089015d 0x3fc253876d0eca 0x11c25580cb0876 0x94407640ff895a)))) (q (q (q (w 0x32c21d80ff166e 0x3aba065c0470956 0x3fe02380ed8956 0x1ab460f822905b1) (w 0x1bd4041815102cf 0x1e3c3f1812b1442 0x59c3d94151901a 0x288405786f50106)) (q (w 0x1fb43ec87850256 0x383c42a81510d5e 0x1b402384ad094e 0x2be07f80cb035a) (w 0x45c2f382330329 0x1a346d98765148e 0x5463b489530452 0x4bc255816f189d))) (q (q (w 0x59c114895282cf 0x11c25381510b52 0x6f407f81ad00da 0x11e06580af0372) (w 0x23140f98821022d 0x1a8c627814d12b6 0x11c065801b025e 0x1b40238ce90eca)) (q (w 0x11e45384068037 0x1072036c3ab157d 0x2c72057c7f70556 0x8d462440cb8036) (w 0x5364d6848681ff 0x54647681091895 0x59e48488b70fd1 0x23820b4c1e91335))))) (q (q (q (q (w 0x10642c6416f894e 0x2ac32c4171846a 0x60663182a082eb 0x59e0b389090f89) (w 0x1c441e282e91481 0x270c150418780e2 0x2e0437881348317 0x24ca0c7c02d1422)) (q (w 0xf542ea4191809a 0x190c0b4895f01ce 0xfcc1d2845282d3 0x121c22286d7038e) (w 0x153c1bc41958112 0x91c00e859a836f 0xa4c07f401d822a 0x12b415e8cc4839b))) (q (q (w 0x100408b41d78096 0xcbc0b689d71952 0x20ba0f0c4c50b0a 0x241c45f41e9894e) (w 0x7f6583862083ef 0x308a00ec01d0251 0x24343ed4129855a 0x17fc2e58502840f)) (q (w 0x34dc194420d8c02 0xee4176420f88ca 0x26e4306851317be 0x7ee26081fb0e8a) (w 0x512109c63d19d5 0x6740274145812a 0x53c0a28e0f0c22 0x12b412f81bd0376)))) (q (q (q (w 0x51630f8008809f 0x44431e883d01e5 0x37f408040f384be 0x97c088863d033a) (w 0x3cc2098109095a 0x48c732404f809e 0x393407e88b881e7 0x97c079863d009e)) (q (w 0x3ce31e81c2809f 0x385c31685350349 0x286c4f48a290706 0x974016863d0bb6) (w 0xb12080c4ab01e6 0x40464481110226 0x3f41e34101809e 0x80419441018202))) (q (q (w 0x22e40d48d991a9e 0xaa465280fb01fa 0x97431e81bb1912 0x37c207dc4ab009e) (w 0x3ec362876d133e 0x273207dc04f0956 0x282c2ed86fd1c2e 0x974079810101f6)) (q (w 0x393207dc04f0956 0xe72080ca1b1396 0xf7c56788dd06fa 0x18f427780c10872) (w 0x54c2ed8a0b0dfa 0x12ac0278101028e 0x12ac4838a328183 0x51c06084c6828f))))))) (q (q (q (q (q (q (w 0x18f464940c19416 0x51c06089dd0a6a 0x28a40d241539416 0x18f44ee853502a6) (w 0x2c3c2ba82fd028e 0x12ac02786fd0182 0x31243b441539416 0x18bc145886b0d4a)) (q (w 0x324c1098535007e 0xcac726822904a2 0x51c06081530872 0x12ac31e8a0b0bb6) (w 0x7da01fc0fb009e 0xfc3bd40c18956 0x54e00086e6828f 0x6963b781470826))) (q (q (w 0x944308814f12f5 0x228430e414f834a 0x12ac0d9876c8377 0xa6c2388a168367) (w 0x1e0c3c78329092e 0x27bc2e281370366 0x4de23584ab0eda 0x234410185430375)) (q (w 0x11ac09b8305071a 0x1db44f785c50c7a 0x6940a7819d0956 0x51c02780fb007e) (w 0xdfc126403f8ede 0x258c2278117078e 0x13e25584590c7a 0xca425c846d0861)))) (q (q (q (w 0x20a40e687d081f7 0x4de41587e30f7a 0x205a0a3c0fb0bc1 0x129c406801b0eba) (w 0xd320a7c4ad0fe6 0x27cc0a880cb03c2 0xe9407084a71392 0xcec55f880d1086)) (q (w 0x20ac707878f010e 0xac08481071002 0x343e887bd002a 0x512043c7c906e2) (w 0x5b45fe89fb142a 0x2e020a2c915191e 0x6fc2bd80f3086e 0x3182079c6c50056))) (q (q (w 0x3f4694419d83ae 0x13240ce84fb1172 0xac2bd802d0196 0x17141d282c8833b) (w 0x1b3c42485fb118e 0x1ba437682790ef2 0x12642798717098e 0x6740a284fb09ba)) (q (w 0x1f2447980f31a6e 0xac08481bf0af6 0x1b1400a876d020e 0x323c02640f3805a) (w 0x6fc2bd80f305ba 0x2a32079c6c50056 0x64406584b501ee 0x516647857b1252))))) (q (q (q (q (w 0xda41ca80fd1519 0x2ff447981451446 0x424362802b01e6 0x3ce016857b037e) (w 0x1b120a2c0150d89 0x2a6a007c145001e 0x170451685c3195e 0x54407087c906e2)) (q (w 0x514253802d0d8a 0xea406584c88323 0x1b1400780f30322 0x79c09084e88323) (w 0xbbc2c2826d0996 0x221444188090e4a 0x288407a804708aa 0x1c2c65280890836))) (q (q (w 0x41c7078191016e 0x1db400786c50212 0xb43e48371028a 0x32cc25a400f81e6) (w 0x1dea023c13117fa 0x49c02340f59596 0x106c4414047801e 0x2dc3858ca50112)) (q (w 0x13bc17788c3016f 0x383c01581070212 0x543b687c906e2 0x11c01680f30b0a) (w 0x4862c288c2808f 0x1b3c33380f5010d 0x79c10186e90dde 0x78402384f30242)))) (q (q (q (w 0x383c0158109001e 0x1db407987c906e2 0x1702007c02d002a 0xe9425380e102a2) (w 0x423e80451012 0x15c43dc87a30f16 0x4243e4837105ee 0x543b6802b020e)) (q (w 0x231a000c00f005a 0x1163e4812b1196 0x34fc23e85450315 0x34dc7538ead1d02) (w 0x17041d280450826 0x2dc25380e102a2 0xac08381090002 0x3cc3e483711c1e))) (q (q (w 0x3c01680150eda 0x73c02c80228003 0x3c000802b0752 0x158a000c6c501e6) (w 0x14ac263832b172a 0x113472688d9112a 0x3e31e85db031a 0x3182011c42115a9)) (q (w 0x76c6b04045894e 0x21d2023c0cb0d8a 0x256c043c6c505b6 0x87436286c7016f) (w 0x29436288e7010e 0x29447340f3810e 0x486362808701eb 0x48405b80c90be9)))))) (q (q (q (q (q (w 0x11c36280f30b36 0x1b12023c087014a 0xc4030408781ea 0xec120837b0b56) (w 0x33a40068335097e 0xeac3e482f70002 0x26441668d3e801b 0x1cac0064031808e)) (q (w 0x1b8c37086c912fe 0x363e4833511ee 0xc4c1858c051a59 0x23ec545846f140a) (w 0x1e343d28031010a 0x33c05e82cd001a 0x3314659800b05ee 0x38406e84cd0992))) (q (q (w 0x26443e483710d8a 0x1b7c51e400b808e 0xeac00589590da2 0x13342648cc5017a) (w 0xdc436280e101ba 0x1b14070876f0f92 0x2c0ed83d28017 0x1dc2005c6c5010e)) (q (w 0x1b1405280590312 0xb343b6800b1966 0x2514074400b808e 0xc05280590206) (w 0x3600580470d8a 0x340048a4b0d89 0x2d9a018c6c502d6 0x11c144821905b6)))) (q (q (q (w 0x3400586c50062 0x85c00681488063 0x1b1402380310436 0x4656400b8016) (w 0x61c4cb40018016 0x3600d87708017 0xc612d84af1065 0x23436f86c9140a)) (q (w 0x53422584890116 0x105420b800d05ee 0x4255876d0756 0x2dbc08f400d8eca) (w 0x136409e84f90022 0x1bdc38384c309a6 0xbdc35d86b30d02 0x1b240188333066a))) (q (q (w 0x12240a686df0dfe 0x105c20c844b0ba6 0x1db400082f7082a 0x6da008c00d0956) (w 0x6e40d58e0f00a2 0x7fc08b8517128e 0x13cc08c86090c22 0x18f425e84d309b2)) (q (w 0x1db417b84cd095a 0x296c338403b8956 0x12c01d83b7069e 0x129c01f84cd095a) (w 0x11e1c685688077 0x258402884a109c2 0x251c4e98005026a 0xbdc31e816302ca))))) (q (q (q (q (w 0xd3c58381f914a6 0x18626684c70b76 0x383c27682d71049 0x7e4030801919ea) (w 0x131c4cb834f0b76 0x12b431e803f0076 0x1bfc17b84cd094e 0x1db424486c90ba6)) (q (w 0x45a01dc0010956 0x33d42d188b9070a 0x12541c681f900a2 0x1ce41a785bb06f6) (w 0x18f441184c7066a 0xbdc26684a7095a 0x18600084ab0eda 0xa3c063813b1081))) (q (q (w 0x9dc108821503da 0x1d0c0e3815904e2 0x12b4027834f0ce2 0x112c34e84ab094e) (w 0x13e00085d30d2a 0x211c0a18df512a5 0x474502883506f6 0x13c25e84d309b2)) (q (w 0x1f043f380610096 0x1bfc36486e90076 0xfb42e9848910d6 0xbdc00883a5075a) (w 0x106431e8413099a 0x12ac3b68415082e 0x3a72008c001001a 0x12cc707403b8956)))) (q (q (q (w 0x12b42098833071a 0x1db41f584a7007e 0x12cc40f404f8956 0x1544030c38d0726) (w 0x13c00083350886 0x1b24253803f0826 0x1222027c0010912 0x1f5a042c0010d92)) (q (w 0x45c6508655018a 0x193c028802f0e9a 0x2f405f820313f2 0xfdc23284af05f2) (w 0xcd444f8a030062 0xfc20b863d0826 0x1ba422586df094e 0x392a043c00110d6))) (q (q (w 0x1841508465017e 0x21443586e9010e 0x12ac3b68413009e 0xec00084a7007e) (w 0x6e42b4404f801a 0x13b441a838d102e 0x21c1d283eb14a6 0x193c0428335022e)) (q (w 0x13c3c58815098e 0x1db420d863d0826 0xec01f80110956 0x13e00084a7001a) (w 0x1ddc15186fb022d 0xfc25689e9098a 0xec0278771094e 0x3804722800d0022))))))))) (q (q (q (q (q (q (q (q (w 0x4674187fc801b 0xee000899f0165 0x13e00083550fed 0x1122030c001090d) (w 0x106c09540858002 0x22e00084b8810f 0x18f466289511291 0x17439389c4811b)) (q (w 0x195401780c7006a 0x11b43a6881d0f46 0xeac44f84651406 0x1b2c57786e511ee) (w 0x202457682f1066a 0x1ff440a84870dae 0xfbc018402f8002 0x1b2c1d5805f005e))) (q (q (w 0xcd424386e511ee 0x440a88090ffa 0x19a40828010805f 0x1b5c23687a3005e) (w 0x1ff41d58487113e 0x440a87ef1012 0x8e01183b2805f 0x492018c1d11b49)) (q (w 0x4bc4f840358002 0x17e43d840680bb 0x28e2568acd0145 0xb6202fcea700bd) (w 0x416740b78002 0x31e0008c48818b 0xfe2064c0010429 0x419440e98002)))) (q (q (q (w 0x3d60008a0281e7 0x21aa08fc0010889 0x422341218002 0x49e00085d2824b) (w 0x1222098c0010895 0x444f413b8002 0x50e000875c827b 0x13fa0a2c00109c9)) (q (w 0x42a841498002 0x39e00080e6830f 0xd6a0c4c0010aad 0x4342418b8002) (w 0x676000868a8323 0x16320d2c0010d5d 0x423b41b38002 0x6ee0008c5e836f))) (q (q (w 0xa520e1c0010eb1 0x41c541cd8002 0x75e00088b283a3 0x254a0f0c0010ca1) (w 0x432141e78002 0x806000852c83ef 0x289a108c00113ed 0x439c42138002)) (q (w 0x85e0008a48842b 0x2ca10dc0010485 0x44d940b38002 0x90e00088fc843b) (w 0x257a126c0010ca5 0x435f42578002 0x97600087f484b7 0x65a12fc0010b15))))) (q (q (q (q (w 0x41fa41978002 0x996000861284c7 0x2972134c0010839 0x432b426d8002) (w 0x9de00087e484e7 0xd5213cc00109d9 0x40e042958002 0x1f6000807c8383)) (q (w 0x3fa0b8c00102e1 0x40a640ff8002 0xa8e00082ea829b 0xb2a152c0010575) (w 0x416b42a98002 0x9ee000827a8557 0x24214cc0010531 0x405740918002))) (q (q (w 0x30e00080c2815f 0x6520b4c00102d1 0x410341958002 0x83e000820e840f) (w 0x3ea156c0011be1 0x409b40fb8002 0x51e0008146826f 0xd420a7c001029d)) (q (w 0x1cc08f40018002 0x12ac22c4073824a 0x5460168150823f 0x31d2075c4ab01d5) (w 0x360c34742b5802a 0xaee25583008573 0x68215eccab0afd 0x1c6c2b741a18bbe)))) (q (q (q (w 0xb162c08a2e8583 0x135a153c57b054d 0x44409a42c78af6 0x13602689668223) (w 0x12ac26385b91569 0x91c29d8bde8593 0x4ea165c8cf110e 0x95a166cd070e02)) (q (w 0x3340b342cf8516 0x28c32540cd81ba 0xce40ae409f813e 0x1c0439583168147) (w 0x49c0f384bf051e 0x186448980e70276 0x4444b0415d903e 0xc6c282411182e6))) (q (q (w 0x2dc4f081ed05a7 0x31635286e9018a 0x36aa0f6c4cf0b59 0x61414342d58c7a) (w 0x1a0c60f417f82fe 0xb6665586fa85af 0x31a0dbc465036d 0x7c62ec823903e2)) (q (w 0x1de451c84270321 0x7fc0f985be8323 0x6a466a81aa83e7 0x8e60b3866483ff) (w 0x102a16dc0bd146d 0x266216ec3bd0142 0x4216fc247182a 0x5e410642e185ee)))))) (q (q (q (q (q (w 0x8fc0d980b7018e 0x50c17885d71036 0x96a0bcc37115da 0x6dc40340af815e) (w 0x1f6c0a980f3047e 0x83625588050ff6 0x96e5da86691c81 0x1b5c0bc42e381da)) (q (w 0x48439d86a500c2 0x12b457685d7015e 0x83400d80610dae 0x2be07684ab005a) (w 0x171c10782691025 0x2bc1d388110fba 0x1cec076802d041a 0x1ee2057c4ab0242))) (q (q (w 0x5e63d987b70286 0x6c0bc808905c5 0x3b4057876d095a 0x2be25580610dae) (w 0x2ba0dbc1b701e5 0xa3c41d40af894e 0x95c30d877a841b 0x8fc0db80f3024a)) (q (w 0x4963bc80ed0b52 0x8dc030821f00e5 0x22405780ed0ef2 0x12ac092876d0eca) (w 0x14ec68e40738ec2 0x233c44382470dfa 0xe6a057c0730956 0x12ac42e8e331aae)))) (q (q (q (w 0x12ac165412580e6 0x7d473682ac841f 0x19a40418223160e 0x18436b81150226) (w 0x12ac42a8073048e 0x1644111421f81da 0x3cc04187f908ca 0x87c72082a302a6)) (q (w 0x6c039824710aa 0x22412d421f81da 0x1b5c10f876d02f2 0x12ac00d80ed00c2) (w 0x50c3b8421f894e 0x8de42a80ed0ede 0x45c55f888b02f1 0x43f881c716be))) (q (q (w 0x1cd45c581f1097e 0x11a423686b30f3a 0xbd423286d508ce 0x2bb407981530106) (w 0x39043f783ab0546 0x1ca442a82370fb2 0x48409886d70d4a 0x1cc2f980ed00c2)) (q (w 0x12b4253821f0036 0xe9423284928003 0xf320f8c1f30e82 0x236470b850f0dfa) (w 0x3b425581f11c9a 0x7c603984c1022a 0x11b419a87230f49 0x3b407981f108ca))))) (q (q (q (q (w 0x6520f8c0730eee 0x40f841958466 0x7ce0a9877a83e3 0xfc0f8821f81da) (w 0x1b520f8c00100e6 0x7c43ec87b3032a 0x2bc42a80ed01e6 0x215a0cac0730002)) (q (w 0x14dc406838d035a 0x1f743db81a50116 0x3b405781951c82 0x10b2057c00100e6) (w 0x1bd435680b7035a 0x119470b84070452 0x12ac2ed818d112a 0x2020cac07301da))) (q (q (w 0x20603984ab0bb6 0x54c2d481950ef5 0x1cc01f811701da 0x98404081f283e3) (w 0xfc05780ed03e2 0x3442040c0730002 0x24440d687cb05be 0x21c37a86ad016e)) (q (w 0x494702838d0452 0x2154039803f10ba 0x1f2c0ed8a9283e3 0xa2c14f82931bfe) (w 0x278437a86ad03c2 0x65440981f1101a 0x20320cace4101da 0x6541308125034a)))) (q (q (q (w 0x45c0408e410fba 0x1cc076803f015e 0x119407940818002 0x2062538080815f) (w 0x1cc07680af0319 0xe444c98032824b 0x230436484b108ea 0x49c09d80f30116)) (q (w 0x63610f876e8067 0xfc1078117024a 0x656253800100e6 0x13042558b2d03f5) (w 0xa6421841e1977a 0x2d1c0f088e9054a 0x3cc04584650e46 0x78603984c101da))) (q (q (w 0x390440482f70065 0x784019c77b02a6 0x654255876d01da 0xca0cac0010102) (w 0x2043b680ed024a 0xfc2558195022e 0x12b4253800100e6 0xce707808a8003)) (q (w 0x1cc25680ed1422 0x1cc253818c80e7 0xa8c40740018002 0x5e409380891182) (w 0x6000876080e7 0x2602040c2d102c1 0x1d6c06b40898abe 0x3b60b8880c81af))))))) (q (q (q (q (q (q (w 0x1cb2069c0d30251 0xa543bc412584a6 0x17e42f4860c8253 0x23bc21a811704b2) (w 0xd5a0b0c3af0002 0x30fc1c98415082e 0x12620c6ca7505ee 0x1db400081050186)) (q (w 0x132431e80230956 0x204a0cac4a70036 0x6ec3b884bb0286 0x202437f8d5083c3) (w 0x104c4b28153024e 0x4644bb8b7709e6 0x88c112811703f2 0x94c04a877b01b6))) (q (q (w 0x12ac3b680010a7e 0x7c6264863d0046 0x50c3e581cb03c1 0x2594255876d0ee2) (w 0x5e4264863d0046 0x19c40ac84ab0eda 0x13240f8800d0096 0x6540b081950036)) (q (w 0x8e00d84c90a7e 0x2340b0c0951369 0x8c046c4a70002 0x8e00d84c90a7e) (w 0x2546b981c505a9 0x45c3ab80090002 0x26400080951ae6 0x400d84c905b2)))) (q (q (q (w 0x11944be86d4832b 0x12ac4f080f304ba 0x9c414581210dd2 0x53c33881cb02b2) (w 0x3402582a902f2 0x1324098869d032a 0x12ac3b6801b0046 0x113c0464023894e)) (q (w 0x12b400d84c90046 0x412780da8047 0x22ec0e38240811b 0x1db420c81171046) (w 0x53e000808d0956 0x1b5408b826f1175 0x4079814308ca 0x53c0fe8b76832b))) (q (q (w 0x2343b681950826 0x12ac04a81310e52 0x12fc290408d8002 0x1fb44058c9b05ee) (w 0x49c37f876d011a 0x23600084ab012a 0x42e60481830215 0x65c17b85c5066d)) (q (w 0x36940e38119149a 0x45408582530c42 0x1db40178095011a 0x1bfc09887290002) (w 0x8c25384ab024e 0x20a7c4ad0036 0x94c43a416182c2 0x42c04a80550307))))) (q (q (q (q (w 0x58c0dc863d034e 0x6c0a7800102c2 0x53e0a1876e8217 0x53c52681330da9) (w 0x3cc09887290486 0x6c017800d02f2 0x42c099c76d0046 0x6f40a5410b8956)) (q (w 0x129c085414b8c7a 0x6e41ca410b895a 0x1fbc0d28816829f 0x208c19a8a7482c3) (w 0x106439e820b0fee 0x36940348a1882f3 0x104c0bc82530c42 0xbc03086cb0002))) (q (q (w 0x45401984ab0eda 0xbc0008095011a 0x732046c4ab094e 0x18f43ed88750452) (w 0x44da81630956 0x12ac0c18178832b 0x1a840ca80330002 0xbc04689b5022a)) (q (w 0x431e84a7012a 0x18436581210d4a 0x8c255801b0216 0xe5c045401b895a) (w 0x12ac00d81328047 0x244200dc4ad094e 0x48435289130102 0x6a017c1310d3a)))) (q (q (q (w 0x88200dc0010212 0x4097824503a6 0x13046d940818036 0x23600d800104b2) (w 0x307a085c6170001 0x26bc347413383fe 0x5e6060860b09be 0x45a0b4c29302d1)) (q (w 0x204085805d1902 0x90a0c1c01b025e 0x60e0c18195801a 0x123a0e2cca501e5) (w 0x6c07984650e46 0x4140c141cd801a 0x5c43d341838002 0x1d9407d824d0f36))) (q (q (w 0x177c226863081f7 0x3ea0f0c01b11be 0x1db407dc4ad001a 0x5c409b41f18956) (w 0x1ab43b281bb049a 0x4140f84137810a 0x2060c180010102 0x1a9c02e8c6703fd)) (q (w 0x6c000863d025e 0x1db40c1808101f6 0x20600081050956 0x6c0008095068d) (w 0x7320c1c19501f7 0x2ca0e6c18301f6 0x42c0de800d064e 0x12b415381170586)))))) (q (q (q (q (q (w 0x7742c741f1839a 0x329c60486911a0a 0x6c085811710c2 0x52c1c681c08217) (w 0x12ac3b68ca7022e 0x7140e6808103e2 0x7c4263810b001a 0x408281cd0102)) (q (w 0x14d44d780188217 0xafc0f0862f1402 0x44c00d863d0bbe 0x4dc3b6414b81f6) (w 0x12ac04081830296 0x3ec00684ad0216 0x1f9c0be87aa81f7 0x1d0c10584190e7a))) (q (q (w 0x17140a341378eda 0x4dc0e184650d32 0x12b4040810b0956 0x4dc0e140fb81f6) (w 0x42c25580fb194a 0x42e082800081f7 0x206c41183930429 0x4de3fb88111052)) (q (w 0x51e38a88a30011 0xd4a07dc10b01f5 0x1dac3b7881905ee 0x4843748e0f0ee2) (w 0x52e03086d70d96 0x3ee000810901f5 0x9643bb808d02f1 0x18f408a864f0982)))) (q (q (q (w 0x5e607d80010036 0x45c28480fd0a71 0x6c07d803f02f2 0x5e600681c281fb) (w 0xca0c1c2530d4d 0x3ec0008183001a 0x22207ec4ad01fa 0x3421a84c7015e)) (q (w 0x4107864f03c2 0x22600d80fb01fa 0x305c00681b90295 0x45c44a800f04a6) (w 0x431e85db0112 0xfc25684ab0eda 0x3e07e801b01f6 0x1bfc3b88ad30ed5))) (q (q (w 0x12ac256876d024e 0x182c06084f3097a 0x193c07e84c104b2 0x226000801b01f6) (w 0x6c0008253028d 0x22c2ee8046815f 0x131c057800d13ea 0x18f443082a70372)) (q (w 0x22408b80fd095a 0x11e00d80fb007e 0x69c3d481ad01cd 0x1540b285b5070e) (w 0x2540578621137e 0x45c000863d04a6 0x6c07d803f0112 0x3c0b384ad008e))))) (q (q (q (q (w 0x42c0078ca502f2 0x70a007c0010212 0x176c39f4047994a 0x712044c01b007e) (w 0x12ac00d808d0342 0x224023408d801e 0x204092800d011a 0x193a006c001001e)) (q (w 0x12ac4dd80d317be 0x12d2023c01b0002 0x11c08b82b1019e 0x6c040803f001a) (w 0x19d4263400d801e 0xfe00d84ab00ea 0x384c26380f715f5 0x2762023c01b023e))) (q (q (w 0x40ed8c7d11ca 0x3dc0bf401b8036 0x45c0b1801b0032 0x6e31e80470d42) (w 0x3400d803f0329 0x4240008105001e 0x25543fb40018002 0x1974048400d987e)) (q (w 0x62538000801f 0x6e09782d70265 0x1f3a01fc00118c1 0x152414e404787ce) (w 0x4e40074081813a 0x1fdc0408e708113 0x3142ca40818002 0x161400d408d8726)))) (q (q (q (w 0x24657183748037 0xa8204ec0011669 0x232057c38f08f2 0x2643c2408d8e3a) (w 0x8a411f80310012 0x1064040876c8063 0x45416240818fee 0x8a40188da501b6)) (q (w 0x1fcc09780810366 0x431f40318fee 0xa340d8800e8103 0x834046400f851e) (w 0x34414408d8d4a 0x10142a4400d92aa 0x3e00780fe8133 0x289435d841f0d81))) (q (q (w 0x42fa40af815e 0x40ba80e48183 0x289420f8afc818b 0x34e1c981a5187e) (w 0x72c30c8235001d 0x48435288170f72 0x154a007c1270d2a 0xaac0a9841f0846)) (q (w 0x39e090874b08d6 0x3de0ad854d0a51 0x80207dc22b0369 0x3724135852906b2) (w 0xa3c33187190e6e 0x3f6093872b051a 0x42e0ad817b0a51 0x3f40a081390599)))))))) (q (q (q (q (q (q (w 0x3f625f825703ce 0x30b411281d303fd 0x2ae0558581025a 0x30fc20984650691) (w 0x6c405b411593c2 0x47e47c87c6816f 0x22a092c0011639 0x8c405b41338826)) (q (w 0x4e65c48892816f 0x7dc48884f3171d 0x8920a0c293028a 0x265c128812307fa) (w 0x45a0a3c0bf0c72 0x13c20a5c9db0492 0x10bc1b940998132 0x36e12880da82f3))) (q (q (w 0x131a0bdc0011a51 0xc5a0bfc997007e 0x3f625f80fd0216 0x12fc07b813f01f5) (w 0xbc41240fb9222 0x271c1d28ac4805f 0x57209fc0011476 0x2dcc31640fd81fa)) (q (w 0x16c42e283a5139a 0x26f421841838b5a 0x104c019412b8256 0x2e2451f89c68067) (w 0x417486b70816 0x8e2118022832b 0x2b320d0c465030d 0x171c07341a78002)))) (q (q (q (w 0x6d6707818681cf 0x6920d0ce0f0341 0x39cc15441b98832 0x4ac0d2882a8387) (w 0x3436a8def0832 0x119c01180128257 0x1fdc25f84f508d2 0x1bfc3f787ed0fe6)) (q (w 0x44364013824e 0x13cc0a28b8a8047 0x17cc0118609074a 0x5240488064838b) (w 0x1b3439981c50b8a 0x4fc18988d705ca 0x30fc20983d106be 0x1f440af82a9023e))) (q (q (w 0x1cac03088a70d96 0xfa4098870d024e 0x383c02740658002 0x20ac70782aa809f) (w 0x1b544aa4091901a 0x119433041498fee 0x128c38280971412 0x403783bb098e)) (q (w 0x20ac01c87a6812f 0x61c61f811f0862 0x18445386e5194a 0x4843a580850cd6) (w 0x57e7078202823f 0x72c3bd82750edd 0x21433587630ece 0x151423e8a2a839b))))) (q (q (q (q (w 0x8b461b41db8ef6 0x8742d885d909a2 0xbbc3998409074a 0x250c212833d05ca) (w 0x20fc0f480d30f26 0x18ec23d8b35197a 0x32ec69b88450396 0x185428f8e710ece)) (q (w 0x1a5c03088a70d96 0x1cac090871d010a 0x61c1e88465024e 0x4707808b0826) (w 0x2405381e483bb 0x11ec19e82dd05de 0x21dc03e81e9084a 0x1f1c74c87810f32))) (q (q (w 0x104c1e884650a3e 0x171448e40a78002 0x2c9c20583a5043a 0x7a4084802d05ba) (w 0x6343b841e18002 0x7843b68d3d1d4e 0x1194453851f0882 0x29c0e58b350826)) (q (w 0x22c03086cb03ba 0x4240838e0f030e 0x61c63180010496 0x29e1258e0f020e) (w 0x7763b182651ced 0x65420783031235 0x2cd416e8b270012 0x39ec73e81e903ba)))) (q (q (q (w 0x7340c3841308ca 0x29c00080b30436 0x92c70781070212 0x60e0008182814f) (w 0x60c25f8b1d107d 0x21140e58547197a 0x4240e18cbb1ce2 0x49c3958773020e)) (q (w 0x29c0c384650116 0x656000824b1c1e 0x60c25f8b1d0fdd 0x1e740e5863b0fda) (w 0x1cac3b981070f8e 0x29c0c38465024e 0x70e000824b1c1e 0x117a032c06500f9))) (q (q (w 0xbfc198852505b6 0x11ec21286790d7a 0x12fc74187a30f16 0x1cac03086cb0306) (w 0x72c1e88465024e 0xbbc09c407d8002 0x104c3d08ead06ea 0xe9401141398002)) (q (w 0x29bc3b685b10b8a 0x1e244048087097e 0x72c03e81390a8e 0x18445386cb00ca) (w 0x104c0c381270e56 0x41c08481250116 0x92c70780a70ee6 0x1f2032c1c3032a)))))) (q (q (w 0x1943e8887b024a 0x1dcc08381090386 0x383c05381870116 0xba443740658496) (w 0x51425f84f3027e 0x71203ec7ad0f46 0xb942d687330b8a 0x1e5440e8425097e)) (w 0x1cac03e821308f6 0x86c20983d1024e 0x39ec0458e7d03ba 0x7d830e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,223),(3,70730351788226114403623059),(5,5132066196407472433720588131033202),(6,12987624852554332733527),(7,594280738806770214743078084667),(8,1035945572240769113),(9,41210936217155580589940221108214743118),(10,1761467),(11,995415378846400626),(12,8781686107067412463784),(13,127005875159182),(14,1121499123834781831),(17,75264635318065312367788238),(19,9187428918740993122419),(21,16980123835),(22,1581239),(23,76170960229920369703084087),(24,337599989592382750654911217746580611907649),(25,16107905230),(26,35738154885145),(27,8892402597007616712838),(28,940939013525403961419945697309),(29,138548935327831),(31,235),(32,130853696225419),(33,139104395567159),(34,1925339),(35,856725236208682401443369926682),(37,129208052793483),(38,5111763979158876712721135143559324),(39,1117024662808354894),(41,1630361895557537869),(43,1035941726299537547),(46,127005875134578),(47,106394327545145124940087408),(48,428),(50,9335133471322957307959),(51,134700644655253),(52,42041886221535592520729387290466631795),(54,12618090910408098897945),(55,8338914727845095194738),(57,569518312129322200471960215577),(58,8338910223695779127410),(61,65288783476244755810246792),(62,41875550215044409904425510965074329650),(64,238),(66,432),(67,193519885615129),(68,6287799533827022899667315519225895),(69,720976),(70,1020098864315165356647541858352),(72,1135039062124118128),(75,58491062446399953120104928795803697266),(76,4827785482279489265126480918397043),(77,846779544618713202),(78,1925351),(79,1035946124077326450),(81,13355924648407215857675),(83,8855495607408372113463),(85,8670938089178218422386),(87,1837662170403250255),(89,16912711768),(91,1441214007528054825),(92,1139513520599122034),(95,1139547609688113266),(96,136354878382214),(97,353),(98,74962256289208513695506547),(99,175926223011896),(100,1396146124410372118),(101,1892467),(102,1135012669616644157),(105,911230258961503497657531555919),(106,1540279456911474758),(107,614090803816416128957414826099),(109,1121498574078943347),(113,1441187618846343197),(114,9150666050929243381894),(115,4612231017211735392347),(116,68723839205405),(117,75263971167721363864731762),(118,72543592502278926620958775),(121,753752),(122,68725584314442),(123,13356005718149585920045),(124,1121499123834839191),(125,492782038956936252249248040648135236050993),(126,276899940642670960994690248978943539500857620670406711),(127,1441218405574606903),(128,626472924144713527747822157938),(133,13355924648405873598509),(135,102816552149107),(136,4827792911127580755253846051209350),(138,106394143082208534408863823),(143,623994323392716796225295048783),(144,413),(146,231),(147,420),(148,16643711056),(149,106394770402125180602794071),(152,416),(153,1777744),(155,614090803668837668371406192727),(157,424),(158,481935743771099215),(160,6490987632594705109214010131619899),(161,4243215057748501389391),(162,563012083009781840),(163,626472923849592661209603539058),(164,106394770402113085168607310),(165,5050891987919620723783755126603890),(166,47834259308566),(167,1085493966584332461),(168,999916777973964939),(169,8389353560),(170,9187577545776040059014),(174,4868357695575536308215592518082608),(175,106394770366084288150175831),(176,1080990368231374936),(179,1135012671697158205),(180,37783359595007339110342715),(183,120409073827982),(184,544997683157803063),(186,968376186748067955),(187,8634112154473641828406),(188,9298280541962410467443),(189,241),(190,508956790034489373),(191,1139547610359152754),(192,193528677498960),(193,7505118023555179703296150748282930),(195,753744),(196,517972787932512298),(197,4575337528514627559512),(198,7140235158587696201030211293864015),(199,5050916750347921701443795496001670),(200,1116976277451366425),(203,70730646931578211273465906),(204,616567892599378012461369319538),(206,8389328925),(208,16107937998),(209,122056328003723),(210,7584022607),(211,1925327),(217,544997683224911928),(218,16107815004),(219,1139477232084328504),(220,66528037494863),(221,1135026965750415424),(224,1117012564825006160),(230,9298140900133432090679),(231,9298217485518836818062),(232,50583642456090),(233,100617462112370),(235,517964540790104090),(236,981890282352779328),(237,14020660465254944694301),(238,76171476923427310281629775),(239,102816350888050),(241,1892559),(242,118761685827734),(243,4362534960),(245,3793263735438554786575352534868118),(246,111829918476949987696984103),(251,563013732679901244),(255,1071958428220702862),(258,1414163272303001626),(259,579421832738861276574572347418),(264,1441281085924712504),(265,8389263389),(266,3948067152569081397327),(267,8191340741713736687638),(269,1135024764311765072),(270,63779392602162),(279,299613227610234533879558365228),(284,623979815102064580937245974554),(285,118209782169739),(286,70730351783723065270427790),(289,14631010392),(293,207),(294,1117024662808625240),(298,9335133493863415980146),(299,4362567736),(303,563012082002829371),(305,224306479620121),(310,563012083009577008),(312,1414163272303001642),(313,123617277250579846629040168),(315,83016886444082),(316,481935193277063238),(317,70730646787462470421659686),(320,9335174029561080242357),(333,1842040971433844776),(341,8389353552),(346,7932933218241887805575),(347,129758144512187),(348,8781704123664945217671),(349,68312278770055771986509938),(350,1058470169796780186),(352,1058455326389551242),(355,1085458780131623054),(356,70730536237639808068935794),(358,517972787999858726),(359,12684107832),(361,36271648864110448331882540),(366,999919528296767635),(368,69521130518900802700566599),(381,128649974218776),(387,122056126701703),(388,127008090284167),(392,323987697893114046118095276796853003337862),(394,1837517581872365639),(415,589330491430671611160876916851),(417,1585329197348937757),(418,138549002207256),(420,8670960626972531286130),(423,124258908258418),(430,71939720379244706920841386),(431,1630361895557636173),(433,995415378242396298),(437,76473745654644329338511513),(443,1504246261309063182),(452,72845971923012668978757774),(465,72544330826977463433248910),(472,8670811972445465002098),(477,120410953375858),(480,120410684416114),(481,981902380739747955),(483,129205167005838),(494,968388282986971275),(504,1540279456911376406),(532,36271058496239748084465688),(539,16175161566),(552,9335174026812032729202),(557,8486475169637500305608),(560,990912328102002771),(561,76170517976490847184847002),(575,139103053766856),(583,16913219677),(588,1585405623943790679),(590,827014676889565655717609332750),(591,12765628834750780792858),(594,1053962173465280650),(596,13960339654),(600,1504253408134668358),(603,100953275899619970961244239),(610,129208120270962),(612,15436898419),(613,15705333875),(625,76473708761184222754504909),(637,76171477306278366571667608),(638,13208413748962376736809),(640,846779546565034118),(643,136904701427881),(675,4169446095851568455709),(676,7785363769252576936051),(695,129205166882958),(697,76171182144862937689718954),(705,15503941839),(717,1121499123901980838),(723,950359589014364275),(730,134705409581170),(732,124808731189362),(734,134155586650226),(736,8634062630277010899082),(747,8486466157489234174016),(749,139104933027954),(757,1585405623944298648),(758,842271545871089778),(760,9298276030116244635762),(766,1693419988130267192),(784,1121496924475826326),(796,9335174018562608398450),(797,50033148256285),(804,193530690732124),(813,1085470326815826055),(815,120409074057386),(817,224853617901608),(818,517946946456313882),(821,3547451),(825,101167351873674),(831,9187577559522083152025),(836,129361814882671981649944602),(838,1116998272919207993),(839,8781704123664945217702),(843,3547447),(854,3547457),(857,222656742391880),(858,129205166981262),(860,1585386929964130384),(861,224306009833544),(869,3514703),(875,3514711),(877,1071985917487882413),(878,3383643),(882,3514715),(895,3449191),(896,3481959),(902,3416427),(907,8892380108697233653930),(911,896306371617738378730550288463),(917,3449203),(931,11437499272096421175318),(1055,1117019161626460249),(1057,8855473096552094556231),(1058,1117024659184681049),(1059,193520154042445),(1062,72544146395566073649102998),(1074,508955141706661902),(1075,9334894775044209459368),(1080,8338928240844812271730),(1084,1139547610761887858),(1086,842273746773524594),(1099,2629947),(1101,127558852821175),(1102,9334894774494520754291),(1107,3514721),(1109,136905372598441),(1112,5111642646223766930732129627259014),(1114,3099395317540793450536),(1118,67103500542410331765948531),(1120,3449175),(1121,1949915),(1123,846820506821127387566534443087),(1130,13892976810),(1132,1139547609419415666),(1137,102815814008966),(1139,12550627462),(1140,1080977173152145472),(1142,122058341269643),(1144,13892796566),(1145,132504104698040),(1146,1139547610090455154),(1151,1139547610493419634),(1152,136905573990457),(1154,127005875323022),(1157,1441187618846318617),(1167,102816686727315),(1168,4827792911128909064962135377150123),(1169,1558330689396105298),(1171,16107872465),(1175,76171219038350535755694252),(1182,8781704123664273916042),(1187,98967926169768),(1188,842273196212314227),(1189,1958115),(1190,1918659564040838266886),(1192,1071985919098314891),(1194,193522167414871),(1196,103367400792108542871592982),(1197,12282159242),(1205,6899902032168378056819),(1206,132505379938511),(1212,9799065738),(1215,3481963),(1217,999919526350348423),(1218,130853293596814),(1220,126451555590243),(1227,1139547610090717298),(1228,846779546565165170),(1232,69521425950599287017750671),(1233,69521425950599287017750662),(1239,131954281717937),(1243,1116998273120706712),(1247,9187577558970179969174),(1248,8634112159971199967296),(1263,56826413437437686773530766),(1264,193521630511183),(1265,977398780709625990),(1267,8338910223695174844530),(1269,1071953479747199122),(1270,1121525515335049330),(1279,9335174029561348718773),(1284,70730351792736862400528588),(1286,120409141239986),(1288,139104932995265),(1289,13356005721448725102666),(1295,1657386792527913033),(1298,193522167308361),(1302,4746633558828518346236402448023667),(1307,517946396431958042),(1313,136901614297260),(1318,7505070978810781986970028349177906),(1323,1558295504352665629),(1338,12322934004626561294410),(1340,98416425255046),(1352,76171219020329538498928782),(1357,120410684416142),(1359,579425459663930110096941596806),(1372,14295900366),(1374,9298275991629310173273),(1375,1540278906819895321),(1381,13577366650333239771215),(1382,15772401871),(1405,129205167079578),(1407,71939609680763667063554182),(1426,139100906021032),(1439,136901614207129),(1459,842273747645841542),(1476,9335174029561080512725),(1481,1842034374364004401),(1489,205064556347464),(1508,1139513522210095258),(1513,102816485294234),(1516,129205234262170),(1519,981904030141407378),(1522,999920078253801619),(1525,9150404784419448447030),(1530,1049465169229701254),(1544,6899906535768877908119),(1558,118209782366343),(1563,11437499272096421175334),(1567,193521630543951),(1585,14631010397),(1587,1196175),(1612,995415378779332754),(1614,1949911),(1618,138553096110173),(1624,101716235460750),(1627,14429667463),(1629,1116978479696125980),(1630,1117012564556595289),(1634,8670987648019868377226),(1645,9335151511563211866284),(1648,1071984816499818638),(1655,130853696102535),(1691,136353804386393),(1694,963883580156223566),(1695,1053959970750283865),(1712,127005942538418),(1719,127008022921399),(1720,131407546204387),(1722,103366643785875),(1741,4612104892778641981480),(1744,224308761436232),(1746,6863017558368784269427),(1764,921139219441970303187357696050),(1767,1139543209359646889),(1771,950361788171845811),(1785,76169411027718040785748122),(1788,6789090952341407989849),(1796,16643727447),(1799,16107814993),(1801,102816485367922),(1803,9187577548526832779416),(1810,136343804387383),(1814,85766269542459),(1829,1135035763588415581),(1837,569519521387309359251695526038),(1848,1117005967486820430),(1849,1116994972370542650),(1850,1139547609419407541),(1853,1135020366264770638),(1854,1135039057962598493),(1857,1035911484024758359),(1875,1080981568514555993),(1878,963856092365529116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456483 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x184427981450ef5 0x12dc04187470452 0x1f4184800901be 0x39f40e581dd05ba) (w 0x1d9c10d81cd1cf6 0x61c045841300ca 0x1dcc70781070212 0x21434b80610d96)) (q (w 0x19600080a70496 0x39c469b81151979 0x18ec030808b114e 0x41c08487670ec6) (w 0x1dd403281a71c1e 0x35c40d0887880fb 0x27403e84510c7e 0x4032802d034e))) (q (q (w 0x1d8427a819080fb 0x672053c7710ef2 0x29c3d3882b108a 0x11941a48ca4814f) (w 0x2cc10d81870826 0x4240838acd1c1e 0x1f6000806500fa 0xaec65e83a514ad)) (q (w 0x37e2098d3700de 0x37c3b8818b0ef1 0x1d9c3b180610dca 0x42403e84c7005a) (w 0x1dd40328615020e 0x29e0848107014e 0x32ec2a380971979 0x39c47398d37108a)))) (q (q (q (w 0x383c030808b114e 0xb4084810703c6 0x29c03e877300ca 0x4843a581da812f) (w 0x23d46eb8996814f 0x136c09988fe822b 0x131c0f1863f1c1e 0x1f40168255022a)) (q (w 0x25e0008065012e 0x2032053c0a70ec5 0x67401c8ea700de 0x1d9c05387a71056) (w 0x19ac3a58109020e 0x18404281210dca 0x1d9a099c02d098e 0x160c40640a7814e))) (q (q (w 0x20ac10980391c1e 0x19ac3a580a70f4e 0x21409087670dca 0x25c099810700c2) (w 0x196032807d0ee6 0x192203ec001086e 0xb1a04bc0b3157a 0x1b440940a780b6)) (q (w 0xec3b6406d8f2a 0x4ce0df88d48077 0xb40df805b0711 0x248409941398002) (w 0x15e403e8043193a 0x146a09fc00100ca 0x16c27d804d1522 0x5160008579037e))))) (q (q (q (q (w 0x8410d842b03c9 0x63c1c6896d19de 0x6fc05381330272 0x51408381090af2) (w 0x4fc083810900ca 0xe43b7402180fa 0x8ba01cc77b0ec6 0x56c3bc82cd08f6)) (q (w 0x9c441f8cbb07a2 0x23cc1c6828b0116 0x2fd461b8dcf0b46 0x1a3c15c8119026a) (w 0x41c3b9802d037e 0x21433586970086 0x72c03088a70c92 0x4240328a110ece))) (q (q (w 0x4208404380fa 0x40e0008102814f 0x1172099c0010815 0x443841358002) (w 0x4fe0008a088273 0x2f920a2c0011179 0x44d0415b8002 0x63e00089a28317)) (q (w 0x396a0c8c0010745 0x419f41958002 0x39600080e4833b 0x28b20d3c00111d9) (w 0x442641c38002 0x1e0008006838b 0x118a0e6c001042d 0x44c141db8002)))) (q (q (q (w 0x786000830683bb 0x8f20f1c0010621 0x40a841e98002 0x600081a282a3) (w 0x10e032857b0085 0x68e55f88c70f09 0xe9409f857b09c5 0xe34037876d0346)) (q (w 0x10c06f808b0486 0x192423287670ec6 0x18436b86e5114e 0x1f401084c7005a) (w 0x19450881070212 0x16c41d2845a8087 0x1e8c75684bf02f2 0xa5c3bd40df8826))) (q (q (w 0x72c042866b04e2 0xb40268018827f 0x660ac857b037e 0x2cc0e5813f01bd) (w 0xe2026c1270e56 0x4843a580850cd6 0x1bc01d40398ece 0x25c00c804d0072)) (q (w 0x18437288a70ece 0x8408481070086 0x1dcc032802d098e 0x230c65e401980fa) (w 0x8446182428043 0x229c3b1864908da 0x41c0848a1100c2 0x8603280190aee)))))) (q (q (q (q (q (w 0x18437288c30071 0x19401087730aee 0x66083807d0032 0x171c61b81ed0bf9) (w 0x643b240218396 0xe63b48019805a 0x1fa447482ab0fb9 0xa3c08d86628077)) (q (w 0x8cc01a890b186e 0x1a5c09086a504c6 0x3b44084035810a 0x383c63181868087) (w 0x1f8c0dc87d8809b 0xa3404440658fce 0x95c0f38c37051e 0x1be0e580850d2e))) (q (q (w 0x199203eca1f1b35 0x22605e80d11c5a 0x27040c384650305 0x25e093872b11d2) (w 0x208c3f880d31029 0x48438e86e9103e 0xe94044813481a7 0x72c093872b0b62)) (q (w 0x3e007881a8113 0x3c25f81a10111 0x25c30a820901a6 0xfc3b381cb0496) (w 0x7bc3a340df8032 0x1cd43b68dc907da 0xc6420986b30046 0x11940c380f300a6)))) (q (q (q (w 0x2241d283cf0b8a 0x21434b85b10b5a 0x1cac0e581310e1a 0x26242f98615024e) (w 0x6404b80df0ee6 0x1d9c125803f0396 0x6bc146894c80a7 0x79c12b811d00c6)) (q (w 0x21434b8c370e8e 0x18e09086a5016e 0x204421482f304f1 0x28c03185f70466) (w 0x1ba400989e10726 0x16b42d883cf0242 0xd7c0e581270e56 0x3c25f81310e1a))) (q (q (w 0x5c409b40138412 0x42c45a40138026 0x1fcc27e85cb144a 0xd7c009882902ba) (w 0x1bfc09086e9036a 0x16c41e781310e1a 0x82400784bf0b5a 0x34c0e581270e56)) (q (w 0xd40be82fa8027 0x207c3f888151016 0x293401980228113 0x2e8a019c1270e56) (w 0x8ac3b68dc9082e 0x104c1af80630046 0xcc4f08c3f0146 0x16b41d283cf0b8a))))) (q (q (q (q (w 0x48437484bf0b62 0x1cac0e581310e1a 0xc52011c5f3024e 0x2e4c423827908ce) (w 0x20241158393187e 0x1bc0b087ef011a 0x17cc09086e90046 0x3f440b40238112)) (q (w 0x1cac098870d0dfe 0x17cc0448023024e 0x92c02987690026 0x1d9c01f80190c2a) (w 0x2f406882388027 0x119423040238032 0x284c61f85b10662 0x1f8c3ec87e11382))) (q (q (w 0x1cac09086e90fd2 0xce098870d024e 0x1dec00780210ef1 0x48439d82091c4a) (w 0x49c39580850d2e 0x104c4808062801f 0x48437489e10146 0x17142d881310e1a)) (q (w 0x49c39584bf0b5a 0x173c03e40218396 0x1fe407b854504be 0x1c7425f85ad0042) (w 0x1cac0e581310e1a 0x48435280b7024e 0x2b2c0d782d28043 0x1fbc40e808d0456)))) (q (q (q (w 0x1c74010806f02c2 0x862f9802f0242 0x205c41580fb02b9 0x484352800f0042) (w 0xcc01781310e1a 0x640e580230496 0x3e3b3803f0026 0x64407889af00fd)) (q (w 0x12401e81a9124e 0x44408c80a107ba 0x20c00f80c903c6 0xa2c0b388f1020a) (w 0x7a451b8271017a 0x161c02d835d02b2 0x19ac34b82090032 0x1d9c0e5803f010a))) (q (q (w 0xd12010c00f0026 0x1fe4409811f006a 0x8e01f802f103a 0xec011848f04bd) (w 0x4c00c800f0042 0x3c01080910ece 0x1c7c3f0400f8026 0x1fa43f187d90fba)) (q (w 0x49400740138fbe 0x4540fa89fe801f 0x3c01f820911ea 0x1d8421381b28043) (w 0x8d40718763020a 0xe43bc81210d4a 0x131a011c7750ece 0x8c01f8021024a))))))) (q (q (q (q (q (q (w 0x5a43b940218ef6 0x3c01187750be6 0xfc3b380390042 0x10640db400f82f6) (w 0x3e00787648043 0x2fa011c4cb01ad 0xc2017cbdf1932 0x1dd420982ef10ca)) (q (w 0x15240288133014e 0x1614097801b0046 0x92c00c80c50152 0x1db4125804e8047) (w 0xc601c800f0046 0x1db401883930251 0x1dd401c800f0046 0xc619881448047))) (q (q (w 0xce69e81051cf5 0x6343d181051d05 0xcc3bd82ab0426 0x484374808b030e) (w 0x383a01ac0610d96 0x12c43b5403b8496 0xc4c0e48b930d76 0xc3c10e81e704f6)) (q (w 0x7942e2822905de 0x104c1e886090c22 0x18404581870d96 0x2a4125818f074a) (w 0x7142a481191c1e 0x8c06d8039031e 0x2a40ba824b007e 0x181c099403d801e)))) (q (q (q (w 0x4bc6b7889b0132 0x3c054803d0b0a 0xf601f84cb0046 0x25431080691b49) (w 0xcc73a804984a6 0x22c0c384131a7a 0xf40078e0f0496 0x1e22019c0230496)) (q (w 0x4410a8a750062 0xa045c480491a7e 0x1db403086cb0196 0x9ca008c4130726) (w 0x1dec1368da10362 0x105c2328011006a 0xe4c0d28c3f010e 0x32c09086e90066))) (q (q (w 0x92c01f803d0eda 0x1dd400780230072 0x99c0b98cb08023 0x19cc0e982b5136e) (w 0x16465b80ab185a 0x6404f80e50006 0x6c02a893c8047 0x161404e812f00ba)) (q (w 0x51a011c0a90046 0xc601f8281098e 0x3ac05582c91859 0xeec0ca818f0316) (w 0xf602c80aa8067 0x241d289230475 0x11a024c0a9031e 0x12465b803d017a))))) (q (q (q (q (w 0x11ac61f86e90dba 0x92c3e387d70f96 0x30fc3f6403d813e 0x1a2437288a70092) (w 0x406680bd194a 0x92c00c80090476 0x225c06340018152 0x71c1498229040a)) (q (w 0x30b43bd8673017a 0xf40008003196e 0x27c01980170062 0x8c05480390496) (w 0x6a000c011001e 0x402e801798ce 0x6008800f0152 0x4dc14880d10f55))) (q (q (w 0x92c01082570faa 0x59c068812a8037 0x48412b801b0dd2 0x8a40e981ff0b02) (w 0x16433982270206 0xc002812d014a 0xe4125801901ca 0x4400780010eda)) (q (w 0x120c086401b824a 0x26fc12982510c72 0x385c31c40218bb6 0x8404a82190202) (w 0x131c2de8077005e 0xfc2ed828102fe 0x1dec0a087668043 0x1a9404580350826)))) (q (q (q (w 0x1db401c81210076 0x3c00d80210496 0x6600c80110002 0x92c26289ed0295) (w 0x6644f185068043 0x16e42da894719c2 0x5945218d6103a6 0x24f402a8041120a)) (q (w 0x8400b80a515fe 0x642c2812f00ba 0x92c000800f0036 0x60bd87750022) (w 0x1e143c489590f15 0x460178996801f 0xa244a485a70b81 0x200bc00117a6))) (q (q (w 0x384c000401983aa 0x8615780008037 0x2011c16d0001 0x384000402f8bda) (w 0xce06e80008063 0x201ac27f0001 0x3640004039819e 0xf614180008077)) (q (w 0x2020c2870001 0xa240004047850a 0x13e0b180008093 0x2029c16b0001) (w 0xacc000405d83be 0x1a613e800080c7 0x2037c8e70001 0x2524000407d90fa)))))) (q (q (q (q (q (w 0x21e662800080ff 0x2044c6b50001 0x2f24000408b9332 0x2466ba8000811b) (w 0x204acb250001 0x1404000409793be 0x2760d380008133 0x204fc91f0001)) (q (w 0x2f6400040a19be6 0x29e57d80008147 0x2054c2bd0001 0xadc0004007800e) (w 0x2de1e380008157 0x205fc2110001 0x77400040c586d6 0x3262cd8000818f))) (q (q (w 0x2065c0f90001 0x283400040cd92d6 0x34644e8000819f 0x2069c2c10001) (w 0x15c00040d78762 0x3660e7800080af 0x206dc1eb0001 0x196c000407580ea)) (q (w 0x37e5e9800081bb 0x2070c65f0001 0x238c00040b98172 0x3960a7800081c7) (w 0x204dc09b0001 0x5440004015802a 0x3b6087800081d7 0x2015c02b0001)))) (q (q (q (w 0x7400040f196ce 0x3ce6088000803b 0x207bc16f0001 0x219c00040f98ade) (w 0x48c064400180c6 0x2fac2d540fb84a2 0x6d207ec1770f86 0x25440434101994a)) (q (w 0x1fc04341078b02 0x2fa03fc4c9020e 0x21e04282350d5a 0x2fe3e188310fd2) (w 0x21e40880870fb9 0x3942bd8717125d 0x2bc27e829a8217 0x202c40980ff097e))) (q (q (w 0x1edc3f688111012 0x48437480850d5a 0x30fa042c13b0e02 0x322057c7f11c96) (w 0x13c0cd8117048e 0x74071410f81f6 0x18c0484111809e 0x67c0404063822e)) (q (w 0x170400b81c31536 0x11407680310496 0x11b40eb4045802a 0x32940eb876e8103) (w 0x5840a187f28123 0x19420c81710086 0xac0bd81370eca 0x10e00a803f0eda))))) (q (q (q (q (w 0x1f7208ac1090bd5 0x39c4124085810a 0x41403640e79046 0xcd409e80f5194a) (w 0x2141d580fd01ce 0x5240958589022a 0x1ba4460876d0086 0xfc093872b0242)) (q (w 0x10e022824b002a 0x12c06b805901f1 0x1b604e8978808b 0x93406a81711085) (w 0x119409a8e09074a 0x5ec3b28065001a 0xc400a876d0056 0x20c03680f6801b))) (q (q (w 0x17c41e08e09039a 0x48446086e9001a 0x1db41258139024e 0xc402284c7002a) (w 0x30c35c400d8086 0xe343bc800d002a 0x12c02d80d30952 0x1b6c1b1863480cb)) (q (w 0x6c2da81170ac2 0x206a00dc095007a 0x10641f5870109b2 0x2fc0a981d10276) (w 0x6c65280d9010e 0x16404480b70232 0x19408384bd0012 0x2f401c803b13d6)))) (q (q (q (w 0x1d94011804b008a 0x10c00a876d0b02 0xd44f3401b801a 0x7c4788005098e) (w 0x129400a805b153e 0x6c02b858706ba 0x11a01ac043001a 0xfc40e385d7059e)) (q (w 0x34dc346808304ee 0x1db402c81e10206 0xf600a80610dae 0xa2c4aa80ff03b1) (w 0xf404d80b90ef2 0xac00680430eda 0x1d9409086e90d4a 0x90a023c015006a))) (q (q (w 0x11b424f404b8832 0x208c3fb87ab00cb 0x2f401c804b1022 0x1db403086e5008e) (w 0x6c01a800d002a 0x106407f81ba8037 0x12e04780e2808f 0x26c14580470ef1)) (q (w 0x4543528043007a 0x6c09086e90eda 0x360068035002a 0x1d9400680390931) (w 0x6c09086e90eda 0x31c060400d802a 0x164081401b801a 0x1e7a01ac0c1014a)))))))) (q (q (q (q (q (q (w 0x1ffc3fd87eb00ca 0x1fb4040879c807b 0x4340de80da8087 0x15ec06e81ab0352) (w 0x70402183930eea 0x22403086e5007a 0x29402c812d00fa 0xe4019803b0012)) (q (w 0xb400a8035017a 0x15407840098496 0xd607c80a700b2 0x26006801b0011) (w 0x12442b98ab91155 0x4d408b862b01de 0x6742d380a90156 0x29c05180df0992))) (q (q (w 0x542c08023008a 0x1fba006c0310012 0x56c19883770312 0x383c013877308fe) (w 0x24010817b00c6 0x2a6c0288077019e 0xb9c1a681da8037 0x44c20980bb0052)) (q (w 0x2cfc00d80a10166 0x2afc3b08109020a 0xe9403b806b0eca 0x13c07185c1000e) (w 0x2400b80ed02b2 0x1b5c36580310eda 0x92c006801500c2 0x2c446c88b0802f)))) (q (q (q (w 0x104c0708109020a 0x1c0e680e3015a 0x543b680f70106 0x382003c0310136) (w 0x170401783c101c6 0x2400b800700aa 0x1e125800d0062 0x5340e682e11a79)) (q (w 0x3dc1d280830eda 0xc02c81e10b82 0x54125800d000e 0x7c54f40038062) (w 0x15c47880f9094a 0x112003c01500b6 0x2ea006c00700fe 0x1ac1e183db02aa))) (q (q (w 0x14547078180802f 0x45c03c80b502ae 0x6e59f8105011a 0x12742e2867f1c1d) (w 0x7e5268197022e 0x5c00d81c70032 0x38c0cd8193167e 0x1440048015009e)) (q (w 0x71c00f40178206 0x5c02480df01a2 0x2408282430826 0x1b2c09086e90eda) (w 0x34093872b00c2 0x14400a8003000e 0x106c03940178206 0x6400b87608033))))) (q (q (q (q (w 0x543b68003000e 0x3c0258048802f 0x3b400b808314f2 0x1c00c80610dae) (w 0x5e00a876d0006 0x2cfc08b803700f5 0x6e2bd80e30326 0x42c0d680e90ed1)) (q (w 0x1d8c07288ab0036 0x104c0c3838d1c1e 0x42408280b3194a 0x24081877b0ec2) (w 0xc003800d0032 0x5e00b80150eda 0x3c04780e30199 0x1db400c80170106))) (q (q (w 0x1c00a80610dae 0x7dc05740178006 0x16f43bd87750b8a 0x5ec04e802f11ea) (w 0x22c200dc09b0516 0xbc0758055020a 0x5404780e313ce 0x174038834e803f)) (q (w 0x6c005801f015a 0x1ba400b817b0136 0x131c00a80090242 0x2e0018007001a) (w 0x57a007c019001d 0x20c007817b0022 0x1402c81e10206 0x18400586e90dae)))) (q (q (q (w 0x1c00684c70242 0xc00a876d0012 0x946fc8242800b 0xd0c3c44007967e) (w 0x19c003805f0efa 0xe44ff8cdb022e 0x1e03481210dd2 0x2e0418093001d)) (q (w 0x10c027817b000d 0x2c00c8039017a 0x1db403086d700de 0x31408b4007802a) (w 0x15ec4f58985021a 0xac00380d1009a 0x16401c803b0012 0x14125803f00de))) (q (q (w 0xc3b680910006 0x540028039017a 0x5ec0088100800f 0x2401f84c7000e) (w 0xec01c8003002a 0x3da001c24b000a 0x16029810f12b6 0x384065809d01e1)) (q (w 0x102002c0c7000a 0xa0403181110002 0x2400180fb02f6 0x44407981028003) (w 0x8a404f80c918ce 0x13c00e400784ae 0x1c14580410132 0x25fc016817b0026)))))) (q (q (w 0x131c03a824b0276 0x240028035002a 0x19ca000c0010006 0x25e404b4007813e) (w 0x95c0f3828b035a 0x5401f824b040e 0xec01980bd005a 0x6144f5400b8452)) (q (w 0x1d404581171296 0x1c08882470016 0x5400080330076 0x24001800501f6) (w 0x24a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h8 h55 h59 h61 h72 h79 h80 h87 h95 h112 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u48 := (R (R (R Z3909 u8 8) u72 72) u112 112)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2456483 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4120,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1331 82),Z2205,(R Z3096 u59 59)⟩,⟨(R Z510 u66 66),(R Z1494 u95 95),Z2363,Z3506⟩,⟨(R u79 Z765 79),Z1780,Z2665,Z3789⟩,⟨(R u82 Z1107 82),Z2005,(R u127 (R u87 Z2847 87) 127),Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4159,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1389 u95 95) u123 123),(R u48 Z2236 48),(R Z3200 u61 61)⟩,⟨(R u79 Z551 79),Z1519,(R u63 Z2399 63),Z3596⟩,⟨(R (R Z940 u17 17) u23 23),(R u98 Z1828 98),Z2706,Z3829⟩,⟨(R u87 Z1174 87),(R (R Z2062 u72 72) u112 112),(R Z2909 u128 128),Z3951⟩⟩,⟨⟨(R u65 Z232 65),Z1415,Z2276,(R u63 Z3265 63)⟩,⟨Z627,Z1546,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3665⟩,⟨(R u18 Z983 18),Z1887,(R Z2752 u125 125),Z3861⟩,⟨Z1223,Z2109,(R Z2962 u123 123),Z4048⟩⟩,⟨⟨(R u1 Z420 1),Z1441,(R Z2327 u125 125),Z3327⟩,⟨(R u79 Z660 79),(R u80 Z1649 80),Z2626,Z3737⟩,⟨(R (R Z1046 u17 17) u23 23),(R u98 Z1932 98),Z2788,(R (R Z3895 u8 8) u72 72)⟩,⟨(R Z1282 u81 81),(R u98 Z2157 98),Z2997,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4127,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1341,Z2218,(R (R Z3118 u123 123) u128 128)⟩,⟨Z522,(R (R Z1499 u95 95) u125 125),(R Z2376 u112 112),Z3546⟩,⟨(R u80 (R u79 Z809 79) 80),Z1792,Z2678,Z3800⟩,⟨(R u82 Z1115 82),Z2009,Z2859,Z3930⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4163,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,Z1394,Z2247,Z3222⟩,⟨(R u79 Z557 79),Z1529,(R u127 Z2425 127),Z3616⟩,⟨Z951,(R u98 Z1838 98),(R (R Z2722 u55 55) u61 61),Z3835⟩,⟨(R (R u87 Z1180 87) u95 95),Z2074,Z2920,Z3958⟩⟩,⟨⟨(R u65 Z239 65),Z1425,(R Z2300 u61 61),(R u63 Z3269 63)⟩,⟨(R Z639 u15 15),(R u63 Z1557 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3684⟩,⟨(R u82 Z999 82),Z1898,Z2757,Z3868⟩,⟨Z1242,(R Z2115 u97 97),Z2968,Z4054⟩⟩,⟨⟨(R u65 Z440 65),Z1447,(R u48 Z2331 48),Z3337⟩,⟨Z671,(R u98 Z1736 98),(R Z2641 u123 123),Z3758⟩,⟨Z1058,(R u98 Z1943 98),Z2795,(R (R Z3903 u8 8) u72 72)⟩,⟨(R u18 Z1293 18),Z2170,Z3007,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4131,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1364 u59 59),(R Z2222 u123 123),(R (R Z3122 u123 123) u128 128)⟩,⟨Z541,Z1503,(R Z2381 u112 112),Z3560⟩,⟨(R u82 Z906 82),(R Z1796 u97 97),Z2682,Z3808⟩,⟨(R u87 Z1156 87),(R u48 Z2016 48),(R Z2881 u55 55),Z3937⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4167,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1399,Z2258,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u80 Z597 80),Z1534,(R u48 Z2456 48),Z3632⟩,⟨(R u87 Z962 87),Z1852,Z2729,Z3841⟩,⟨Z1200,(R Z2088 u33 33),(R (R Z2938 u59 59) u61 61),Z4035⟩⟩,⟨⟨Z300,Z1429,Z2307,(R u63 Z3273 63)⟩,⟨(R u79 Z648 79),Z1617,Z2610,Z3718⟩,⟨(R u82 Z1010 82),(R Z1904 u97 97),Z2768,Z3877⟩,⟨Z1264,(R u34 Z2128 34),Z2977,Z4061⟩⟩,⟨⟨(R u65 Z447 65),(R Z1469 u61 61),Z2337,Z3445⟩,⟨Z722,Z1751,(R Z2646 u123 123),Z3762⟩,⟨Z1069,Z1958,(R Z2804 u114 114),(R (R Z3912 u8 8) u72 72)⟩,⟨(R u18 Z1306 18),(R Z2191 u59 59),(R Z3017 u114 114),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4155,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1370,(R u48 Z2229 48),Z3195⟩,⟨Z546,Z1512,(R u63 (R u48 Z2388 48) 63),Z3585⟩,⟨Z917,(R u34 Z1810 34),(R Z2696 u114 114),Z3817⟩,⟨(R u87 Z1162 87),Z2040,Z2898,Z3945⟩⟩,⟨⟨(R u1 Z213 1),Z1406,(R Z2271 u112 112),(R u63 Z3246 63)⟩,⟨Z611,Z1539,(R u48 (R Z2460 u16 16) 48),Z3639⟩,⟨(R u18 Z971 18),Z1868,(R Z2747 u125 125),Z3854⟩,⟨(R u87 Z1212 87),Z2100,Z2958,Z4044⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z1436,Z2315,Z3319⟩,⟨(R u79 Z656 79),(R Z1631 u16 16),(R (R Z2620 u55 55) u59 59),Z3724⟩,⟨Z1023,(R u34 Z1911 34),Z2781,Z3883⟩,⟨Z1273,(R u98 Z2148 98),(R Z2991 u50 50),Z4067⟩⟩,⟨⟨Z455,Z1478,(R u48 Z2343 48),Z3493⟩,⟨(R u80 (R u79 Z755 79) 80),Z1764,Z2654,Z3774⟩,⟨(R u18 Z1087 18),(R Z1983 u55 55),(R u127 Z2840 127),(R (R Z3916 u8 8) u72 72)⟩,⟨(R u82 Z1323 82),Z2197,Z3091,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4121,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1332 82),Z2209,Z3112⟩,⟨Z512,(R (R Z1495 u95 95) u125 125),Z2365,Z3517⟩,⟨(R (R u79 Z776 79) u95 95),Z1781,(R Z2670 u50 50),Z3791⟩,⟨(R u82 Z1109 82),Z2006,(R u127 Z2849 127),Z3925⟩⟩,⟨⟨⟨Z139,Z4160,Z139,Z139⟩,(R (R Z1390 u95 95) u123 123),(R u48 Z2240 48),(R Z3201 u61 61)⟩,⟨Z554,Z1520,(R u127 Z2420 127),Z3613⟩,⟨(R u87 Z948 87),(R u98 Z1829 98),Z2710,Z3830⟩,⟨(R (R u87 Z1176 87) u95 95),(R (R Z2063 u72 72) u112 112),(R Z2910 u128 128),Z3955⟩⟩,⟨⟨(R u65 Z233 65),Z1421,Z2281,(R u63 Z3266 63)⟩,⟨Z628,Z1547,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3680⟩,⟨(R u18 Z985 18),Z1892,Z2753,Z3862⟩,⟨Z1226,(R Z2111 u97 97),(R (R Z2964 u123 123) u125 125),Z4049⟩⟩,⟨⟨(R u1 Z421 1),Z1442,(R Z2328 u125 125),Z3328⟩,⟨Z663,(R (R Z1654 u95 95) u128 128),Z2630,Z3738⟩,⟨(R u87 Z1051 87),(R u98 Z1936 98),Z2789,(R (R Z3896 u8 8) u72 72)⟩,⟨(R Z1285 u81 81),(R u98 Z2160 98),Z2998,Z4075⟩⟩⟩,⟨⟨⟨⟨Z88,Z4128,Z88,Z88⟩,Z1342,(R Z2219 u123 123),(R (R Z3119 u123 123) u128 128)⟩,⟨Z528,Z1500,(R Z2377 u112 112),Z3550⟩,⟨(R u80 Z815 80),(R Z1793 u97 97),Z2679,Z3801⟩,⟨(R u82 Z1119 82),Z2010,Z2875,Z3934⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z4164,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,Z1395,Z2252,Z3223⟩,⟨Z558,Z1530,(R u127 (R u79 Z2427 79) 127),Z3618⟩,⟨Z952,(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),Z3837⟩,⟨(R (R u87 Z1181 87) u95 95),Z2076,(R (R Z2933 u59 59) u61 61),Z3959⟩⟩,⟨⟨Z244,Z1426,(R Z2302 u61 61),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u79 Z645 79),(R u63 Z1560 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3686⟩,⟨(R u82 Z1000 82),(R Z1900 u97 97),Z2761,Z3873⟩,⟨Z1248,(R u34 Z2119 34),Z2969,Z4055⟩⟩,⟨⟨(R u65 Z441 65),Z1452,(R u48 Z2332 48),Z3339⟩,⟨(R u80 Z699 80),(R u98 Z1739 98),(R Z2642 u123 123),Z3759⟩,⟨(R u87 Z1063 87),(R u98 Z1948 98),Z2799,(R (R Z3906 u8 8) u72 72)⟩,⟨(R u18 Z1297 18),Z2172,(R Z3013 u114 114),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4132,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1365 u59 59),Z2223,(R Z3123 u128 128)⟩,⟨(R u79 Z543 79),Z1504,Z2382,Z3574⟩,⟨(R u82 Z907 82),Z1799,Z2690,Z3809⟩,⟨(R u87 Z1158 87),(R u48 Z2019 48),(R Z2883 u55 55),Z3938⟩⟩,⟨⟨(R u1 Z207 1),Z1400,Z2259,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u80 Z598 80),Z1535,(R u48 (R Z2457 u16 16) 48),Z3633⟩,⟨Z963,Z1854,Z2730,Z3847⟩,⟨(R (R Z1203 u8 8) u23 23),(R Z2089 u33 33),Z2946,Z4038⟩⟩,⟨⟨(R (R (R Z321 u8 8) u15 15) u23 23),Z1430,Z2309,(R u63 (R u48 Z3274 48) 63)⟩,⟨Z650,Z1628,(R (R Z2615 u55 55) u59 59),Z3719⟩,⟨(R u82 Z1011 82),Z1905,(R Z2776 u50 50),Z3880⟩,⟨Z1265,(R u34 Z2131 34),Z2978,Z4062⟩⟩,⟨⟨(R u65 Z449 65),(R Z1470 u61 61),Z2339,Z3488⟩,⟨(R u80 (R u79 Z751 79) 80),Z1752,Z2647,Z3763⟩,⟨(R Z1074 u81 81),Z1965,(R Z2805 u114 114),(R (R Z3913 u8 8) u72 72)⟩,⟨(R u82 Z1316 82),(R Z2193 u59 59),Z3071,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4156,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1375,(R u48 Z2230 48),Z3196⟩,⟨Z547,Z1513,(R u63 (R u48 Z2390 48) 63),Z3589⟩,⟨Z926,(R u34 Z1813 34),(R Z2697 u114 114),Z3823⟩,⟨(R u87 Z1167 87),Z2043,Z2901,Z3946⟩⟩,⟨⟨(R u65 Z225 65),Z1407,(R Z2272 u112 112),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z615,Z1540,(R u48 (R Z2461 u16 16) 48),Z3641⟩,⟨(R u18 Z972 18),(R Z1875 u33 33),(R Z2748 u125 125),Z3858⟩,⟨(R u87 Z1213 87),Z2102,(R (R Z2959 u123 123) u125 125),Z4045⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z1437,(R Z2323 u125 125),Z3321⟩,⟨(R u79 Z657 79),(R Z1632 u16 16),Z2621,Z3726⟩,⟨Z1032,(R u34 Z1916 34),Z2782,Z3884⟩,⟨Z1274,(R u98 Z2151 98),Z2992,Z4068⟩⟩,⟨⟨Z488,Z1479,(R u48 Z2344 48),Z3495⟩,⟨(R u80 (R u79 Z757 79) 80),Z1766,Z2655,Z3784⟩,⟨(R u18 Z1089 18),(R Z1984 u55 55),(R u127 (R u87 Z2841 87) 127),(R (R Z3917 u8 8) u72 72)⟩,⟨(R u82 Z1325 82),Z2198,(R Z3092 u59 59),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1334 82),Z2211,Z3113⟩,⟨Z516,(R (R Z1496 u95 95) u125 125),Z2374,Z3521⟩,⟨(R u80 (R u79 Z804 79) 80),Z1789,(R Z2671 u50 50),Z3794⟩,⟨(R u82 Z1113 82),Z2007,(R u127 (R u87 Z2850 87) 127),Z3928⟩⟩,⟨⟨⟨Z175,Z4161,Z175,Z175⟩,(R (R Z1392 u95 95) u123 123),(R u48 Z2241 48),Z3220⟩,⟨(R u79 Z555 79),Z1527,(R u127 Z2422 127),Z3614⟩,⟨(R u87 Z949 87),(R u98 Z1836 98),Z2719,Z3831⟩,⟨(R (R u87 Z1177 87) u95 95),Z2064,(R Z2911 u128 128),Z3956⟩⟩,⟨⟨(R u65 Z237 65),Z1423,(R Z2297 u61 61),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z637,Z1551,Z2525,Z3682⟩,⟨(R u82 Z997 82),Z1893,Z2755,Z3863⟩,⟨(R Z1234 u72 72),(R Z2112 u97 97),Z2965,Z4050⟩⟩,⟨⟨(R u1 Z426 1),Z1444,Z2329,Z3333⟩,⟨Z664,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2632,Z3739⟩,⟨(R u87 Z1052 87),(R u98 Z1937 98),Z2793,(R (R Z3901 u8 8) u72 72)⟩,⟨(R Z1286 u81 81),(R u98 Z2161 98),Z3003,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4129,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1343,(R Z2220 u123 123),(R (R Z3120 u123 123) u128 128)⟩,⟨Z532,Z1501,(R Z2378 u112 112),Z3553⟩,⟨(R (R u80 (R Z829 u72 72) 80) u112 112),(R Z1794 u97 97),Z2680,Z3803⟩,⟨(R u82 Z1120 82),Z2011,Z2878,Z3935⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,Z1397,Z2253,(R (R Z3224 u125 125) u128 128)⟩,⟨Z562,Z1532,(R u127 (R u79 Z2428 79) 127),Z3619⟩,⟨(R u87 Z960 87),(R u98 Z1840 98),(R (R Z2726 u55 55) u61 61),Z3839⟩,⟨Z1182,Z2077,(R (R Z2934 u59 59) u61 61),Z3960⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z1427,Z2303,(R u63 Z3271 63)⟩,⟨(R u79 Z646 79),(R u63 Z1566 63),Z2594,Z3697⟩,⟨(R u82 Z1007 82),(R Z1901 u97 97),Z2762,Z3874⟩,⟨(R Z1256 u17 17),(R u34 Z2122 34),Z2971,Z4059⟩⟩,⟨⟨(R u65 Z443 65),Z1455,(R u48 Z2333 48),Z3341⟩,⟨(R u80 Z701 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2643,Z3760⟩,⟨(R u87 Z1064 87),(R u98 Z1949 98),(R Z2801 u114 114),(R (R Z3907 u8 8) u72 72)⟩,⟨(R u18 Z1299 18),Z2174,(R Z3015 u114 114),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4153,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1367 u59 59),(R u48 Z2224 48),Z3177⟩,⟨(R u79 Z544 79),Z1507,(R u48 Z2384 48),Z3575⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),Z2691,Z3813⟩,⟨(R u87 Z1159 87),(R u48 Z2025 48),(R Z2884 u55 55),Z3939⟩⟩,⟨⟨(R u1 Z211 1),Z1401,Z2265,(R Z3228 u125 125)⟩,⟨(R u80 Z602 80),Z1536,(R u48 (R Z2458 u16 16) 48),Z3635⟩,⟨(R Z967 u81 81),Z1866,Z2733,Z3848⟩,⟨(R (R Z1205 u8 8) u23 23),Z2093,Z2947,Z4039⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z1432,Z2311,Z3317⟩,⟨Z652,(R Z1629 u16 16),(R (R Z2616 u55 55) u59 59),Z3721⟩,⟨(R u82 Z1012 82),(R u34 Z1906 34),(R Z2778 u50 50),Z3881⟩,⟨Z1267,(R u34 Z2134 34),(R Z2989 u50 50),Z4063⟩⟩,⟨⟨(R u65 Z450 65),(R Z1471 u61 61),(R u48 Z2341 48),Z3489⟩,⟨(R u80 (R u79 Z752 79) 80),Z1754,Z2652,Z3764⟩,⟨Z1076,(R Z1979 u55 55),(R u127 Z2834 127),(R (R Z3914 u8 8) u72 72)⟩,⟨(R u82 Z1319 82),(R Z2195 u59 59),Z3085,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4157,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1381,Z2233,(R Z3198 u61 61)⟩,⟨Z548,Z1515,(R u63 Z2394 63),Z3591⟩,⟨Z937,(R u98 Z1826 98),(R Z2699 u114 114),Z3826⟩,⟨(R u87 Z1168 87),(R (R Z2059 u72 72) u112 112),(R Z2906 u128 128),Z3949⟩⟩,⟨⟨(R u65 Z226 65),Z1412,(R Z2274 u112 112),(R u127 Z3260 127)⟩,⟨Z618,Z1541,Z2488,Z3644⟩,⟨(R u18 Z974 18),(R Z1877 u33 33),(R Z2750 u125 125),Z3859⟩,⟨(R u87 Z1215 87),Z2103,(R (R Z2960 u123 123) u125 125),Z4046⟩⟩,⟨⟨Z406,Z1438,(R Z2325 u125 125),Z3323⟩,⟨(R u79 Z658 79),(R u80 Z1644 80),Z2623,Z3733⟩,⟨Z1043,(R u34 Z1917 34),Z2783,Z3885⟩,⟨Z1277,(R u98 Z2152 98),Z2994,Z4069⟩⟩,⟨⟨(R Z507 u66 66),Z1481,(R u48 Z2345 48),Z3496⟩,⟨(R u80 (R u79 Z759 79) 80),(R Z1768 u33 33),Z2656,Z3786⟩,⟨(R u18 Z1094 18),Z1989,(R u127 Z2843 127),Z3918⟩,⟨(R u82 Z1328 82),Z2200,(R Z3093 u59 59),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4123,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1337,(R Z2217 u123 123),Z3117⟩,⟨Z521,(R (R Z1497 u95 95) u125 125),Z2375,Z3524⟩,⟨(R u80 (R u79 Z806 79) 80),Z1790,(R Z2673 u50 50),Z3799⟩,⟨(R u82 Z1114 82),Z2008,(R u127 (R u87 Z2852 87) 127),Z3929⟩⟩,⟨⟨⟨Z187,Z4162,Z187,Z187⟩,(R (R Z1393 u95 95) u123 123),(R u48 Z2242 48),Z3221⟩,⟨(R u79 Z556 79),Z1528,(R u127 (R u79 Z2424 79) 127),Z3615⟩,⟨(R u87 Z950 87),(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),Z3833⟩,⟨(R (R u87 Z1179 87) u95 95),Z2065,Z2912,Z3957⟩⟩,⟨⟨(R u65 Z238 65),Z1424,(R Z2299 u61 61),(R u63 Z3268 63)⟩,⟨Z638,Z1552,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3683⟩,⟨(R u82 Z998 82),Z1894,Z2756,Z3866⟩,⟨Z1235,(R Z2114 u97 97),Z2966,Z4053⟩⟩,⟨⟨(R u65 Z437 65),Z1446,(R u48 Z2330 48),Z3335⟩,⟨Z669,(R u98 Z1735 98),Z2639,Z3756⟩,⟨(R u87 Z1053 87),(R u98 Z1942 98),Z2794,(R (R Z3902 u8 8) u72 72)⟩,⟨(R u18 Z1290 18),(R u98 Z2163 98),Z3004,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4130,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1363 u59 59),(R Z2221 u123 123),(R Z3121 u123 123)⟩,⟨(R u79 Z539 79),Z1502,(R Z2379 u112 112),Z3559⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1795 u97 97),Z2681,Z3806⟩,⟨Z1126,(R u48 Z2013 48),(R Z2880 u55 55),Z3936⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4166,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1398,Z2257,(R (R Z3225 u125 125) u128 128)⟩,⟨Z565,Z1533,(R u48 Z2446 48),Z3620⟩,⟨(R u87 Z961 87),(R u98 Z1841 98),Z2727,Z3840⟩,⟨Z1197,(R Z2086 u33 33),(R (R Z2935 u59 59) u61 61),Z4034⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),Z1428,Z2304,(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u79 Z647 79),Z1606,Z2598,Z3716⟩,⟨(R u82 Z1009 82),(R Z1903 u97 97),Z2767,Z3875⟩,⟨Z1262,(R u34 Z2125 34),Z2972,Z4060⟩⟩,⟨⟨(R u65 Z446 65),Z1464,Z2336,Z3384⟩,⟨(R u80 Z713 80),Z1746,(R Z2645 u123 123),Z3761⟩,⟨(R u87 Z1065 87),Z1955,(R Z2802 u114 114),(R (R Z3908 u8 8) u72 72)⟩,⟨(R u18 Z1303 18),Z2179,(R Z3016 u114 114),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4154,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1369,(R u48 Z2228 48),Z3194⟩,⟨(R u79 Z545 79),Z1510,(R u63 (R u48 Z2385 48) 63),Z3579⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1802 34),Z2693,Z3816⟩,⟨(R u87 Z1161 87),(R u48 Z2028 48),Z2891,Z3944⟩⟩,⟨⟨(R u1 Z212 1),Z1404,Z2269,(R u63 Z3236 63)⟩,⟨(R u80 Z610 80),Z1538,(R u48 (R Z2459 u16 16) 48),Z3637⟩,⟨Z970,Z1867,Z2739,Z3849⟩,⟨(R u87 Z1210 87),Z2096,Z2948,Z4040⟩⟩,⟨⟨(R u87 Z342 87),Z1433,Z2313,Z3318⟩,⟨Z654,(R Z1630 u16 16),(R (R Z2619 u55 55) u59 59),Z3722⟩,⟨Z1021,(R u34 Z1910 34),(R Z2779 u50 50),Z3882⟩,⟨Z1268,(R u98 Z2145 98),(R Z2990 u50 50),Z4064⟩⟩,⟨⟨(R u65 Z452 65),(R Z1473 u61 61),(R u48 Z2342 48),Z3491⟩,⟨(R u80 (R u79 Z754 79) 80),Z1763,Z2653,Z3773⟩,⟨(R u18 Z1077 18),(R Z1982 u55 55),(R u127 Z2837 127),(R (R Z3915 u8 8) u72 72)⟩,⟨(R u82 Z1322 82),(R Z2196 u59 59),Z3087,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4158,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1388 u95 95),(R u48 Z2235 48),(R Z3199 u61 61)⟩,⟨(R u79 Z550 79),Z1516,(R u63 Z2396 63),Z3595⟩,⟨(R (R Z938 u17 17) u23 23),(R u98 Z1827 98),Z2700,Z3828⟩,⟨(R u87 Z1171 87),(R (R Z2061 u72 72) u112 112),(R Z2907 u128 128),Z3950⟩⟩,⟨⟨(R u65 Z231 65),Z1413,(R Z2275 u112 112),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z625,Z1545,Z2499,Z3661⟩,⟨(R u18 Z981 18),Z1886,(R Z2751 u125 125),Z3860⟩,⟨(R u87 Z1217 87),Z2106,(R (R Z2961 u123 123) u125 125),Z4047⟩⟩,⟨⟨(R u1 Z417 1),Z1440,(R Z2326 u125 125),Z3325⟩,⟨(R u79 Z659 79),(R u80 Z1646 80),Z2624,Z3735⟩,⟨(R (R Z1044 u17 17) u23 23),(R u34 Z1922 34),Z2787,Z3886⟩,⟨Z1280,(R u98 Z2154 98),Z2995,Z4073⟩⟩,⟨⟨(R Z509 u66 66),Z1490,Z2361,Z3498⟩,⟨(R u79 Z763 79),(R Z1770 u33 33),Z2664,Z3787⟩,⟨(R u82 Z1103 82),Z1999,(R u127 Z2846 127),Z3923⟩,⟨(R u82 Z1329 82),Z2201,(R Z3094 u59 59),Z4119⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
