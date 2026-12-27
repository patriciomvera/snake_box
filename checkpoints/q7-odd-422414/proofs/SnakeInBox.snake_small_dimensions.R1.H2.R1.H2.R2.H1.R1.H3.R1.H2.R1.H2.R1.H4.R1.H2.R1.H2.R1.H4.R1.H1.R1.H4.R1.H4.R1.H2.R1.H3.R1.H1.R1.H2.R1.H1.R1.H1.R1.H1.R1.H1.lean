import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2567365 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (lf 15637815465) (lf 120410416439435) (lf 1630361895557480490)) (node (node (lf 114908697043081) (lf 1490998) (lf 114908697043081) (lf 114908697043081)) (lf 62125695688745) (lf 132505178546321) (lf 2007157)) (node (lf 32437673631771) (lf 11437260579666835947558) (lf 16711884953) (lf 3383707)) (node (lf 1310879) (lf 139100905906333) (lf 53332555800609) (lf 3539279))) (node (node (node (lf 108862792335495) (lf 100065222246416) (lf 108862792335495) (lf 108862792335495)) (lf 96218878664843) (lf 14027432139) (lf 13429734148749316948012)) (node (node (lf 5570224147) (lf 136351925076026) (lf 5570224147) (lf 5570224147)) (lf 32439284441139) (lf 133605361361107) (lf 66528306077785)) (node (lf 120407060603019) (lf 66524279119897) (lf 120960977617098) (lf 3178789)) (node (lf 123705863954577) (lf 56630151028807) (lf 1859683) (lf 3440993))) (node (node (node (lf 5033385995) (lf 119856968712216) (lf 5033385995) (lf 5033385995)) (lf 7315234859) (lf 12322848423588720623630) (lf 1135039063399170220)) (node (node (lf 99516339658901) (lf 136353267253326) (lf 99516339658901) (lf 99516339658901)) (lf 133602810945683) (lf 14564368595) (lf 1711436585663037500)) (node (lf 51129505521691) (lf 33539064487979) (lf 53332555702301) (lf 3244337)) (node (lf 30239724199943) (lf 7047028807) (lf 128108608643239) (lf 3359083))) (node (node (node (lf 918828892453707914) (lf 136349911810076) (lf 918828892453707914) (lf 918828892453707914)) (lf 1433647) (lf 62128917192781) (lf 16174948529)) (node (node (lf 119307817394325) (lf 133056342933606) (lf 119307817394325) (lf 119307817394325)) (lf 12685058227) (lf 1720518) (lf 2040033)) (node (lf 8117288054694580748428) (lf 103366643761306) (lf 139103053717661) (lf 3547567)) (node (lf 819750800968704134) (lf 1663051) (lf 13282196222757367775272) (lf 3391859)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 981897982156300426) (lf 129758144512170)) (node (node (lf 114910844690577) (lf 126456051843126) (lf 114910844690577) (lf 114910844690577)) (lf 97318524526737) (lf 8855446076609906966672) (lf 68727597867061)) (node (lf 50029859659795) (lf 101717107957927) (lf 1794139) (lf 3211543)) (node (lf 18144022470673) (lf 4228341807) (lf 12986944728738600517664) (lf 3342675))) (node (node (node (lf 110511187370119) (lf 119856431841296) (lf 110511187370119) (lf 110511187370119)) (lf 129204227498123) (lf 14832771277) (lf 132507057873101)) (node (node (lf 10403094675) (lf 1835104) (lf 10403094675) (lf 10403094675)) (lf 32439284424723) (lf 16309182611) (lf 1693419987324829752)) (node (lf 102815008776331) (lf 136901614297269) (lf 990912328639266970) (lf 3309861)) (node (lf 123705863905425) (lf 13893181639) (lf 194621209395299) (lf 3162467))) (node (node (node (lf 13624254603) (lf 131951596797976) (lf 13624254603) (lf 13624254603)) (lf 90673421238059478307651596) (lf 114363102478534) (lf 62129454063665)) (node (node (lf 954862087519273109) (lf 128657491050586) (lf 954862087519273109) (lf 954862087519273109)) (lf 133603213598867) (lf 14832836821) (lf 16980549853)) (node (lf 85837127663781805736280084) (lf 32439015923739) (lf 123709890978005) (lf 3359031)) (node (lf 10847144907794660253702) (lf 7047159881) (lf 127558852821158) (lf 3244397))) (node (node (node (lf 43432789811215) (lf 1294366) (lf 43432789811215) (lf 43432789811215)) (lf 11142112670088899674150) (lf 123709085573325) (lf 63228563054643)) (node (node (lf 119307817394313) (lf 133056611369066) (lf 119307817394313) (lf 119307817394313)) (lf 12416622741) (lf 66526963769417) (lf 3187075)) (node (lf 8117414157133615890572) (lf 68723570860085) (lf 9298167940976811344028) (lf 3293509)) (node (lf 3288670247) (lf 50033081278475) (lf 136904835915977) (lf 3178869)))) (node (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (lf 32438747488267) (lf 1679437) (lf 1941613)) (node (node (lf 936845490254913676) (lf 138550679928886) (lf 936845490254913676) (lf 936845490254913676)) (lf 132503030849681) (lf 63228026200147) (lf 139104933028083)) (node (lf 85232590957988797898440714) (lf 101167352135846) (lf 12765570287955625001034) (lf 3326235)) (node (lf 53328528793617) (lf 4228243487) (lf 15101305049) (lf 3440987))) (node (node (node (lf 900812294652502150) (lf 131951059927056) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167022219) (lf 14832738445) (lf 130307900154029)) (node (node (lf 14161240211) (lf 1982578) (lf 14161240211) (lf 14161240211)) (lf 11289668611578937106450) (lf 5973385299) (lf 16712016089)) (node (lf 120409073868939) (lf 136901614280857) (lf 53332555817037) (lf 3162411)) (node (lf 160532187676712) (lf 15503843527) (lf 16242262243) (lf 3408231))) (node (node (node (lf 909820593553113227) (lf 1277980) (lf 909820593553113227) (lf 909820593553113227)) (lf 15906218155) (lf 1712209) (lf 1657386792259289136)) (node (node (lf 30238650327059) (lf 126458870415456) (lf 30238650327059) (lf 30238650327059)) (lf 1482805) (lf 14832803989) (lf 139104664395965)) (node (lf 121506572230797) (lf 11584834533905444192282) (lf 139103053766869) (lf 3211577)) (node (lf 127005338443943) (lf 13490512009) (lf 66528037642343) (lf 3375473))) (node (node (node (lf 43433863536651) (lf 126454441230366) (lf 43433863536651) (lf 43433863536651)) (lf 97318524510375) (lf 132505178595529) (lf 1666395090623021106)) (node (node (lf 972865490711117960) (lf 136355548954736) (lf 972865490711117960) (lf 972865490711117960)) (lf 16443154581) (lf 15101272277) (lf 3260675)) (node (lf 17044242358287) (lf 68723570810909) (lf 6510338139) (lf 3342663)) (node (lf 7046832169) (lf 12175328519691929477130) (lf 1117020816129196200) (lf 3252619)))) (node (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (lf 10994520702001000833034) (lf 6241787981) (lf 68726792478797)) (node (node (lf 1543675923) (lf 123157785346106) (lf 1543675923) (lf 1543675923)) (lf 1080961229026328720) (lf 1522279351851835410) (lf 139104664576181)) (node (lf 120407194837147) (lf 31339772813337) (lf 121510733439179) (lf 3408159)) (node (lf 88521357631633) (lf 1745097) (lf 123709622460577) (lf 3342685))) (node (node (node (lf 1812062219) (lf 86871619387416) (lf 1812062219) (lf 1812062219)) (lf 1417261) (lf 44535523139655) (lf 1135039063399416012)) (node (node (lf 86321931657363) (lf 123159127523406) (lf 86321931657363) (lf 86321931657363)) (lf 100617462112403) (lf 7852466261) (lf 1121530463204868280)) (node (lf 8043618172539944263818) (lf 1116994424628740248) (lf 68725718605853) (lf 3359023)) (node (lf 12081004712) (lf 1035941177416278150) (lf 1612345848116297798) (lf 3539303))) (node (node (node (lf 95118293082253) (lf 126454307012636) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 62127843434569) (lf 132507057660081)) (node (node (lf 48932092846103) (lf 136354475212896) (lf 48932092846103) (lf 48932092846103)) (lf 4094107701) (lf 14497235142) (lf 2072825)) (node (lf 121506572181645) (lf 102816351084699) (lf 139103053766813) (lf 3473723)) (node (lf 100617059360903) (lf 15638143177) (lf 66527500754985) (lf 3482023))) (node (node (node (lf 43433863667727) (lf 138549069316126) (lf 43433863667727) (lf 43433863667727)) (lf 11812593830) (lf 132505178595473) (lf 134156727894226)) (node (lf 7969822190145161560200) (lf 31339772796951) (lf 16711950553) (lf 3449251)) (node (lf 86441664369572064459407374) (lf 103916399599773) (lf 6376087583) (lf 3408207)) (node (lf 11342766217) (lf 129207314784459) (lf 59930564976683) (lf 3449251))))) (node (node (node (node (node (lf 141838208024582) (lf 3375485) (lf 141838208024582) (lf 141838208024582)) (lf 12416524425) (lf 129206509461643) (lf 130307900137643)) (node (node (lf 114910844559501) (lf 113261912113206) (lf 114910844559501) (lf 114910844559501)) (lf 62125695688721) (lf 132506252353681) (lf 68727597867123)) (node (lf 50029859676187) (lf 11437260579666835947542) (lf 123709622493337) (lf 3162383)) (node (lf 1302682) (lf 1135011022429913260) (lf 53332555735073) (lf 3162451))) (node (node (node (lf 84122371432583) (lf 102264245534736) (lf 84122371432583) (lf 84122371432583)) (lf 129204361732267) (lf 14832738507) (lf 13429788191944845393964)) (node (node (lf 3422773267) (lf 138550948364346) (lf 3422773267) (lf 3422773267)) (lf 63225610018867) (lf 133604958691475) (lf 1693419988130267224)) (node (lf 120409073885339) (lf 66524279021593) (lf 990912328639266970) (lf 3195173)) (node (lf 88521223381137) (lf 56630151012359) (lf 63229100089443) (lf 3490145))) (node (node (node (lf 5033517067) (lf 123155503644696) (lf 5033517067) (lf 5033517067)) (lf 4094042157) (lf 12322848423588720590862) (lf 1974385)) (node (node (lf 117108525703317) (lf 138552290541646) (lf 117108525703317) (lf 117108525703317)) (lf 102816619585683) (lf 14832804051) (lf 1711436585662906428)) (node (lf 51131384569883) (lf 33539064487963) (lf 68725987057693) (lf 3162419)) (node (lf 56628540203047) (lf 5973352521) (lf 128108608413863) (lf 3391851))) (node (node (node (lf 918828892453732493) (lf 138548935098396) (lf 918828892453732493) (lf 918828892453732493)) (lf 26941189349391) (lf 53331750395921) (lf 1085497268139327664)) (node (node (lf 119307280490633) (lf 136354877866086) (lf 119307280490633) (lf 119307280490633)) (lf 12148170901) (lf 1777753) (lf 1974497)) (node (lf 8117414157133615939732) (lf 102816283967642) (lf 139103053652125) (lf 3178821)) (node (lf 1035923583082487942) (lf 50033081294923) (lf 13282196226605859799080) (lf 3424627)))) (node (node (node (node (lf 9799024774) (lf 3473789) (lf 9799024774) (lf 9799024774)) (lf 32438747504683) (lf 1053955576194228362) (lf 1062978719843958954)) (node (node (lf 792721505079361672) (lf 128655075131446) (lf 792721505079361672) (lf 792721505079361672)) (lf 132503030849709) (lf 8855446076609906933904) (lf 13724918087124272185396)) (node (lf 32437673615371) (lf 101167352135846) (lf 51133398278171) (lf 3326231)) (node (lf 53328528793629) (lf 4228341791) (lf 12986944728738600452128) (lf 3211609))) (node (node (node (lf 92919001391241) (lf 123154966773776) (lf 92919001391241) (lf 92919001391241)) (lf 102816082649227) (lf 15906513101) (lf 132507057873069)) (node (node (lf 12013707411) (lf 1884262) (lf 12013707411) (lf 12013707411)) (lf 63225878470707) (lf 133605361344659) (lf 16712114393)) (node (lf 120407194820747) (lf 101717107875993) (lf 120410617757850) (lf 3326245)) (node (lf 1008894837821505688) (lf 113812943986823) (lf 133606435250403) (lf 3309923))) (node (node (node (lf 11476885643) (lf 138548666662936) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 13960339658) (lf 1657386792527921232)) (node (node (lf 17044108140563) (lf 131956025983066) (lf 17044108140563) (lf 17044108140563)) (lf 837769598330101906) (lf 16443449557) (lf 16980549821)) (node (lf 85837127663781805736280076) (lf 11584834534455804051498) (lf 123709890977997) (lf 3424567)) (node (lf 10847144912192706764806) (lf 14027399367) (lf 127558852591782) (lf 3309933))) (node (node (node (lf 43433863553039) (lf 113260301500446) (lf 43433863553039) (lf 43433863553039)) (lf 11142112670088899674126) (lf 132505178595533) (lf 1666395641519816786)) (node (node (lf 119309428072601) (lf 136355146301546) (lf 119309428072601) (lf 119309428072601)) (lf 16443187381) (lf 66526963769369) (lf 3195139)) (node (lf 1302559) (lf 33539064438813) (lf 9298167940976811278492) (lf 3342661)) (node (lf 3825541159) (lf 58829174300683) (lf 136904835915945) (lf 3277173)))) (node (node (node (node (lf 4764852231) (lf 3441023) (lf 4764852231) (lf 4764852231)) (lf 58827831894059) (lf 5436448843) (lf 68727060930667)) (node (node (lf 936845490254913672) (lf 1523770) (lf 936845490254913672) (lf 936845490254913672)) (lf 132503030833297) (lf 63227623530515) (lf 136905641320661)) (node (lf 87421711769747) (lf 12349530278) (lf 12765570287955625000986) (lf 3375389)) (node (lf 53328528777233) (lf 630857) (lf 15101305041) (lf 3473755))) (node (node (node (lf 900812294652559497) (lf 136349106503696) (lf 900812294652559497) (lf 900812294652559497)) (lf 837765199746654346) (lf 15906480269) (lf 139104396091597)) (node (node (lf 14161436819) (lf 2031736) (lf 14161436819) (lf 14161436819)) (lf 11289920813158069854226) (lf 6241820755) (lf 16712016057)) (node (lf 6862900449933387776138) (lf 136901614182553) (lf 68725987057755) (lf 3309867)) (node (lf 1417385) (lf 13893165191) (lf 1892455) (lf 3424615))) (node (node (node (lf 86321394720907) (lf 113260167282716) (lf 86321394720907) (lf 86321394720907)) (lf 12685025453) (lf 53331750412365) (lf 16175177961)) (node (node (lf 30238650327047) (lf 128657893703776) (lf 30238650327047) (lf 30238650327047)) (lf 3825639475) (lf 9003002018649834406036) (lf 1139544861982818492)) (node (lf 121508719730843) (lf 103916399648939) (lf 121510733455517) (lf 3359035)) (node (lf 100616656707719) (lf 14564335817) (lf 62129454243913) (lf 3408241))) (node (node (node (lf 25840603750407) (lf 128653464518686) (lf 25840603750407) (lf 25840603750407)) (lf 96768768688294) (lf 114912858284177) (lf 134706483716307)) (node (node (lf 972878685320454292) (lf 138554572243056) (lf 972878685320454292) (lf 972878685320454292)) (lf 9002857885867424759956) (lf 16711885013) (lf 3293443)) (node (lf 86441664369572614550798358) (lf 68723570745373) (lf 6510338127) (lf 3162443)) (node (lf 7046897705) (lf 120410416455883) (lf 1117024664621220008) (lf 3375481)))) (node (node (node (node (lf 11208302727) (lf 83572547584016) (lf 11208302727) (lf 11208302727)) (lf 10994736874783114616842) (lf 7315529805) (lf 68726792478765)) (node (node (lf 1812111379) (lf 126456320278586) (lf 1812111379) (lf 1812111379)) (lf 1080961229026295952) (lf 14698586323) (lf 1117027414004367540)) (node (lf 102814874558611) (lf 66524279136309) (lf 121510733439131) (lf 3473695)) (node (lf 123705863954589) (lf 1745101) (lf 15101272225) (lf 3318163))) (node (node (node (lf 2885804043) (lf 102264782405656) (lf 2885804043) (lf 2885804043)) (lf 3288703019) (lf 44535523139599) (lf 1135039063399415980)) (node (node (lf 99516071190675) (lf 126457662455886) (lf 99516071190675) (lf 99516071190675)) (lf 133602945179827) (lf 7852499029) (lf 2072701)) (node (lf 8043618171440365453450) (lf 1116994424628641944) (lf 68725987057749) (lf 3457327)) (node (lf 1368103) (lf 1646665) (lf 1612345848116297766) (lf 3178857))) (node (node (node (lf 112710479126669) (lf 128653330300956) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 62128917192783) (lf 16175145169)) (node (node (lf 48932092911641) (lf 138553498501216) (lf 48932092911641) (lf 48932092911641)) (lf 7852204085) (lf 1769682) (lf 2072817)) (node (lf 121508719730837) (lf 846779546229620890) (lf 123709890928797) (lf 3506491)) (node (lf 127005875364007) (lf 14564270217) (lf 66528037642313) (lf 3506545))) (node (node (node (lf 81605370723237347941498886) (lf 1425454) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11745444006) (lf 123709085556881) (lf 134156727894194)) (node (lf 1269787) (lf 31339772698647) (lf 15101272217) (lf 3482023)) (node (lf 10738720922) (lf 139100906021037) (lf 6375989279) (lf 3440975)) (node (lf 15637749927) (lf 120410282221707) (lf 1630362445917470794) (lf 3506553))))) (node (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (lf 15637881001) (lf 129207314768011) (lf 129207851638955)) (node (node (lf 97317584773257) (lf 119858981978166) (lf 97317584773257) (lf 97317584773257)) (lf 62125695639569) (lf 8855446076609906966728) (lf 66528306159669)) (node (lf 50031738724379) (lf 11437260579666835849238) (lf 123709622395033) (lf 3244303)) (node (lf 1318945) (lf 1135011022027194524) (lf 53332287299617) (lf 3277139))) (node (node (node (lf 92918464454791) (lf 1179664) (lf 92918464454791) (lf 92918464454791)) (lf 102815948431499) (lf 15906480331) (lf 13429788193594314162220)) (node (node (lf 5570256915) (lf 1687630) (lf 5570256915) (lf 5570256915)) (lf 63225878454323) (lf 16309248211) (lf 1693419988130267192)) (node (lf 102815008776339) (lf 11511025036863824265240) (lf 120960977617050) (lf 3227941)) (node (lf 123705863938201) (lf 1468216364308684806) (lf 194620672491619) (lf 3514795))) (node (node (node (lf 10403029131) (lf 126454038577176) (lf 10403029131) (lf 10403029131)) (lf 7315267629) (lf 12322848423038629232654) (lf 62129722695761)) (node (node (lf 954862087250813074) (lf 123159932829786) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213631667) (lf 16443416787) (lf 1711436585126035516)) (node (lf 51131384602653) (lf 33539064422427) (lf 105180088500219139439820828) (lf 3277107)) (node (lf 56628003266567) (lf 7047094345) (lf 127008828350631) (lf 3457387))) (node (node (node (lf 17043571204107) (lf 100066161770526) (lf 17043571204107) (lf 17043571204107)) (lf 26941189316623) (lf 62128917192777) (lf 1990771)) (node (node (lf 119309428007061) (lf 138553901154406) (lf 119309428007061) (lf 119309428007061)) (lf 16443154611) (lf 66526963769429) (lf 138555110064352)) (node (lf 8117414157133615939724) (lf 1548349) (lf 9298167940976811344076) (lf 3195205)) (node (lf 1035927981128999046) (lf 58829979623499) (lf 132506789404873) (lf 3473779)))) (node (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 1053962173263995018) (lf 129758144315562)) (node (node (lf 936836693155217544) (lf 131953610063926) (lf 936836693155217544) (lf 936836693155217544)) (lf 97318524493969) (lf 8855446076609772716176) (lf 13724936101522781667380)) (node (lf 50029859659787) (lf 101167352135846) (lf 51133398212635) (lf 3522841)) (node (lf 18144022437905) (lf 4228309039) (lf 12986944728738332016672) (lf 3359067))) (node (node (node (lf 110511187435657) (lf 126453501706256) (lf 110511187435657) (lf 110511187435657)) (lf 129205167055019) (lf 14027432077) (lf 139104127639757)) (node (node (lf 14161191059) (lf 1917034) (lf 14161191059) (lf 14161191059)) (lf 63225610002451) (lf 1089990970819895442) (lf 16712114361)) (node (lf 120409073901723) (lf 136901614297257) (lf 1810525) (lf 3211559)) (node (lf 1008894837821505680) (lf 15503794375) (lf 15705358563) (lf 3342691))) (node (node (node (lf 13624369291) (lf 86871887822876) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 13960339654) (lf 1657386792527921200)) (node (node (lf 17044108140551) (lf 136354072559706) (lf 17044108140551) (lf 17044108140551)) (lf 1089971177462849682) (lf 14564368533) (lf 16980484317)) (node (lf 121506840682651) (lf 11584834534455804051482) (lf 139103322218715) (lf 3506487)) (node (lf 100617059377319) (lf 14564270279) (lf 127008761233574) (lf 3342701))) (node (node (node (lf 25840603750411) (lf 119857371365406) (lf 25840603750411) (lf 25840603750411)) (lf 11142112670088899641358) (lf 114912858316945) (lf 1666395641519816754)) (node (node (lf 119309428007049) (lf 138554169589866) (lf 119309428007049) (lf 119309428007049)) (lf 12685058197) (lf 66526426767385) (lf 3219847)) (node (lf 18144022454287) (lf 68723570860077) (lf 9298154428528259072156) (lf 3162439)) (node (lf 7046766631) (lf 58829979607051) (lf 132506789159081) (lf 3309941)))) (node (node (node (node (lf 2617434119) (lf 3473791) (lf 2617434119) (lf 2617434119)) (lf 58827026554891) (lf 6241755211) (lf 62129722712141)) (node (node (lf 7674638256168252833928) (lf 113262180548666) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 63228026183699) (lf 136905641320629)) (node (lf 87421711769739) (lf 12282380454) (lf 12765570287955624935450) (lf 3490077)) (node (lf 53328528744465) (lf 178126521466952) (lf 15101304993) (lf 3490139))) (node (node (node (lf 1138699) (lf 138548129792016) (lf 1138699) (lf 1138699)) (lf 1053937981860438154) (lf 8707854109071898132620) (lf 139104396091565)) (node (node (lf 945853788618653843) (lf 2064508) (lf 945853788618653843) (lf 945853788618653843)) (lf 11289920815357093109778) (lf 7852433491) (lf 16711884985)) (node (lf 8043492070650799079562) (lf 833265998702641304) (lf 53332555816989) (lf 3326251)) (node (lf 1482921) (lf 127007486173319) (lf 57731273482279) (lf 3457383))) (node (node (node (lf 112709673787531) (lf 119857237147676) (lf 112709673787531) (lf 112709673787531)) (lf 11879686285) (lf 62127843434573) (lf 16175177937)) (node (node (lf 10256632912558071889926) (lf 131956428636256) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 4094074931) (lf 14564352199) (lf 778303)) (node (lf 103914654638229) (lf 103916399648923) (lf 139103053766861) (lf 3391803)) (node (lf 127005875314855) (lf 15638077641) (lf 62129454243881) (lf 3441009))) (node (node (node (lf 43432789794823) (lf 131951999451166) (lf 43432789794823) (lf 43432789794823)) (lf 96768768688294) (lf 132506252353743) (lf 134706483585203)) (node (node (lf 972878684850651272) (lf 136355683172466) (lf 972878684850651272) (lf 972878684850651272)) (lf 1499191) (lf 14564368537) (lf 3326211)) (node (lf 86441664369572614550798350) (lf 103916399665309) (lf 6510338079) (lf 3342667)) (node (lf 11879653543) (lf 129206509478091) (lf 1925227) (lf 3408249)))) (node (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (lf 10994736881380184383498) (lf 5436448781) (lf 68727060930637)) (node (node (lf 1812127763) (lf 128655343566906) (lf 1812127763) (lf 1812127763)) (lf 1080961228892078224) (lf 16309199059) (lf 1135043461982617780)) (node (lf 120407060603027) (lf 66524279136297) (lf 121510733373595) (lf 3490079)) (node (lf 88521357598865) (lf 14228750536) (lf 15101206689) (lf 3375457))) (node (node (node (lf 5033287691) (lf 1245208) (lf 5033287691) (lf 5033287691)) (lf 4094009387) (lf 43435743043599) (lf 1080994218401956012)) (node (node (lf 117108257235091) (lf 128656685744206) (lf 117108257235091) (lf 117108257235091)) (lf 102816485367955) (lf 6241820693) (lf 68727329366109)) (node (lf 8043618172539877081226) (lf 1116994424494424216) (lf 53332555767837) (lf 3506479)) (node (lf 30239724216359) (lf 5436416071) (lf 1612345848116068390) (lf 3309929))) (node (node (node (lf 774704907479523466) (lf 131951865233436) (lf 774704907479523466) (lf 774704907479523466)) (lf 15906218125) (lf 53331750412305) (lf 16175145137)) (node (node (lf 84628054252200188107210772) (lf 128658296356966) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7852236853) (lf 14497235142) (lf 2072801)) (node (lf 121508719730829) (lf 103366643826858) (lf 123709890863261) (lf 3522875)) (node (lf 127005338427527) (lf 15638012041) (lf 66528037642281) (lf 3539313))) (node (node (node (lf 44531361898509) (lf 138550143057966) (lf 44531361898509) (lf 44531361898509)) (lf 1450033) (lf 132505178579089) (lf 134156727763122)) (node (lf 17044376608787) (lf 34638307680295) (lf 16711885001) (lf 3514795)) (node (lf 10738720922) (lf 139100906021021) (lf 1843297) (lf 3457359)) (node (lf 12416589993) (lf 129206375243915) (lf 1630362445917470762) (lf 3539321))))) (node (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (lf 15637749897) (lf 1053962173398221003) (lf 129758144512202)) (node (node (lf 114910844559497) (lf 123157516910646) (lf 114910844559497) (lf 114910844559497)) (lf 11215841098488869093392) (lf 8265082710607389065360) (lf 68727597867093)) (node (lf 32437673615379) (lf 11437260579116744491030) (lf 9150593986187708924056) (lf 3178773)) (node (lf 18144022470681) (lf 4228341815) (lf 12986944728738600517712) (lf 3293523))) (node (node (node (lf 110510650499207) (lf 113259361976336) (lf 110510650499207) (lf 110510650499207)) (lf 129205167038635) (lf 13758980237) (lf 139104396091627)) (node (node (lf 5570453523) (lf 1785946) (lf 5570453523) (lf 5570453523)) (lf 63225475784723) (lf 14698569875) (lf 1693419988130136120)) (node (lf 120407194820755) (lf 101717107974297) (lf 120960977551514) (lf 3260709)) (node (lf 123705863938193) (lf 1468229558448218118) (lf 194621209362531) (lf 3539297))) (node (node (node (lf 11476770955) (lf 128653061865496) (lf 11476770955) (lf 11476770955)) (lf 7315365933) (lf 114363102478534) (lf 62129722695729)) (node (node (lf 954862087519248530) (lf 126458467762266) (lf 954862087519248530) (lf 954862087519248530)) (lf 133602945163411) (lf 14295916693) (lf 16980549869)) (node (lf 85835946946058649289785356) (lf 34638576115755) (lf 105181121517887267174711324) (lf 3309875)) (node (lf 56628540137479) (lf 5436416009) (lf 127558852821190) (lf 3178861))) (node (node (node (lf 25840603766799) (lf 102265185058846) (lf 25840603766799) (lf 25840603766799)) (lf 25841409253391) (lf 62128917192721) (lf 64329148424243)) (node (node (lf 101715631349897) (lf 131957099724906) (lf 101715631349897) (lf 101715631349897)) (lf 12685090997) (lf 66526426865689) (lf 3162371)) (node (lf 8117414155484147122316) (lf 33539064504349) (lf 8265136760400524181660) (lf 3227973)) (node (lf 1384489) (lf 58829979639883) (lf 132506789404841) (lf 3506547)))) (node (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (lf 58827831877675) (lf 1053962173398212746) (lf 129207784521898)) (node (node (lf 936845489248239752) (lf 136351656640566) (lf 936845489248239752) (lf 936845489248239752)) (lf 132503030849705) (lf 1728595) (lf 13724936103172250435636)) (node (lf 50031738740763) (lf 12349530290) (lf 50033349713947) (lf 3244315)) (node (lf 53328528793625) (lf 4228309023) (lf 12986944727638820388896) (lf 3391835))) (node (node (node (lf 900812294115631238) (lf 128652524994576) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361715851) (lf 15906611405) (lf 139104127639725)) (node (node (lf 12013756563) (lf 1966192) (lf 12013756563) (lf 12013756563)) (lf 63225878437907) (lf 1744981) (lf 136905641107641)) (node (lf 120409073868947) (lf 136901614297241) (lf 53332555817045) (lf 3326247)) (node (lf 1008894837687255184) (lf 13490512007) (lf 16242229475) (lf 3359079))) (node (node (node (lf 13624500363) (lf 102265050841116) (lf 13624500363) (lf 13624500363)) (lf 11611234445) (lf 13893189830) (lf 1657386792527724592)) (node (node (lf 30238650343447) (lf 138553095848026) (lf 30238650343447) (lf 30238650343447)) (lf 1089973376486105234) (lf 16443482325) (lf 16980353213)) (node (lf 121506572230805) (lf 11584834534455803985946) (lf 123709890977949) (lf 3522871)) (node (lf 96218610196615) (lf 15638012103) (lf 1908841) (lf 3285391))) (node (node (node (lf 43432789794827) (lf 123155906297886) (lf 43432789794827) (lf 43432789794827)) (lf 11142112669538808283150) (lf 123709085573321) (lf 1666395641519685682)) (node (node (lf 828750302635262088) (lf 133057014022256) (lf 828750302635262088) (lf 828750302635262088)) (lf 16443220149) (lf 12691900403601361141784) (lf 3227907)) (node (lf 18144022421519) (lf 68723570860061) (lf 9298167940976408625308) (lf 3211591)) (node (lf 3825606697) (lf 12175328513094859710474) (lf 1080992019110232232) (lf 3342709)))) (node (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (lf 58827831861259) (lf 7315497035) (lf 62129722712109)) (node (node (lf 1204243) (lf 119859250413626) (lf 1204243) (lf 1204243)) (lf 1080961229026328744) (lf 1522266157712302098) (lf 139104664576213)) (node (lf 102815008792731) (lf 1515577) (lf 12765570287405265141786) (lf 3359007)) (node (lf 88521357631641) (lf 1679561) (lf 15101272273) (lf 3244381))) (node (node (node (lf 1006739467) (lf 85772107743256) (lf 1006739467) (lf 1006739467)) (lf 1053944578930204810) (lf 1695823) (lf 132507057627309)) (node (node (lf 10182981059645284720658) (lf 119860592590926) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 102816619602099) (lf 6241853525) (lf 136904835801273)) (node (lf 8043618172539944263826) (lf 1116994424628740264) (lf 68725718605909) (lf 3457325)) (node (lf 1482925) (lf 15503777927) (lf 57731273252903) (lf 3506535))) (node (node (node (lf 112710479093899) (lf 123155772080156) (lf 112710479093899) (lf 112710479093899)) (lf 15906250925) (lf 53331750412361) (lf 16175177905)) (node (node (lf 1253401) (lf 133055940280416) (lf 1253401) (lf 1253401)) (lf 7852171315) (lf 14497235142) (lf 25636356158)) (node (lf 121508719763613) (lf 103916399583387) (lf 121510733389981) (lf 3440955)) (node (lf 127004935774343) (lf 14027399305) (lf 66527500755017) (lf 3457393))) (node (node (node (lf 43433863536647) (lf 136350046027806) (lf 43433863536647) (lf 43433863536647)) (lf 11812593834) (lf 123709085573265) (lf 133605898215603)) (node (node (lf 972878685320454280) (lf 138555109113976) (lf 972878685320454280) (lf 972878685320454280)) (lf 31339772796967) (lf 15101272265) (lf 3350935)) (node (lf 86441664369572614550765582) (lf 139100906021045) (lf 6376087631) (lf 3359055)) (node (lf 12416524455) (lf 113813212455051) (lf 59930565173323) (lf 3424633)))) (node (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 7315628109) (lf 68727060930605)) (node (node (lf 3422740499) (lf 131953878499386) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 14295916691) (lf 2039929)) (node (lf 102814874558603) (lf 66524279136281) (lf 120410684874907) (lf 3522847)) (node (lf 123705863954585) (lf 1630279) (lf 1013430876934635680) (lf 3408225))) (node (node (node (lf 2885902347) (lf 113259898847256) (lf 2885902347) (lf 2885902347)) (lf 3020251149) (lf 12322848423588720623686) (lf 1135037413930401964)) (node (node (lf 117110136283283) (lf 131955220676686) (lf 117110136283283) (lf 117110136283283)) (lf 133603213615283) (lf 7852433429) (lf 1711436585663037532)) (node (lf 33537319477275) (lf 1531963) (lf 68725987057741) (lf 3522863)) (node (lf 56628540153895) (lf 5973286983) (lf 1612345298024710182) (lf 3342697))) (node (node (node (lf 918820095555379338) (lf 133051376877596) (lf 918820095555379338) (lf 918820095555379338)) (lf 8707709976289488486540) (lf 62127843434513) (lf 132506789224625)) (node (node (lf 84628054252200188107210760) (lf 131956831289446) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622771) (lf 1769670) (lf 2040049)) (node (lf 6936696433977169445004) (lf 103366643826842) (lf 139103322218653) (lf 3350935)) (node (lf 127005875298439) (lf 8560262142083443769480) (lf 13282160193960348811304) (lf 3359091))) (node (node (node (lf 44533509398543) (lf 102266795671606) (lf 44533509398543) (lf 44533509398543)) (lf 62125695688749) (lf 123709085524113) (lf 133605831098546)) (node (lf 17044376608779) (lf 30239992635415) (lf 14564270233) (lf 3547567)) (node (lf 10738720922) (lf 139100905971869) (lf 53332555800657) (lf 3490127)) (node (lf 11879653513) (lf 129207314800843) (lf 1630362445917274154) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ea47cc4a509ad 0x23f641288fb8506 0x112a47fc3d30739 0x137a480c44f0796) (w 0x24161ce89038752 0x23f4328490787ea 0x242e40787ae9213 0x236238bc80f0e2d)) (q (w 0x2112486c8d10ba2 0x11b4225490f89d6 0x238c48788d09223 0x244e3fc87f6921f) (w 0x24563fb87f90fa9 0x16ac2e349178ca2 0x246e1ec84de9233 0x241c48ec4ff0739))) (q (q (w 0x1384339860707ea 0x1ce2483c6970d8e 0x1fe43d04739901e 0x24862c6891f8fee) (w 0x174435149238d4e 0x249e38b879c924b 0x205c36b492982ee 0x1c74495c6fd102f)) (q (w 0x1b5a497c177125b 0x1fcc498c701101a 0x24d640787f29267 0x203249bc80f0f39) (w 0x1b5c49cc79d101e 0x1fca49ec58d1277 0x24942dc893f9216 0x203c3a949418ba2)))) (q (q (q (w 0x1ca24a2c79d1287 0xe540d887690f36 0x252649986a6928f 0x16fc3dac6fb0f69) (w 0x25360fb830e9297 0x14823a4c9350e91 0x7ec2f9493587fe 0x25462528520929f)) (q (w 0x11344a9c42111fd 0xe741fb800a92ab 0x1f424abc3a90766 0x256e4068959901e) (w 0x25762e886d70ca2 0x11b44afc4730739 0x258e21a839c92c3 0x1c7a4b2c0af0cfd))) (q (q (w 0xfd44af471f8dfe 0x1f224afc44f089a 0xe5431187670fe2 0x259e116827a8c47) (w 0xc3a4b4c1c304d1 0x19cc303496b858a 0x1b2436383ff0a42 0x1ce639c87d092db)) (q (w 0x1c6a4b7c2c506b9 0xd7a4b8c73b0fb2 0x6ec18a4973824a 0x6542c649758b7e) (w 0x257c412497788ce 0x1fdc37c87a112ee 0x20f445584eb124a 0xea448d89070b8e))))) (q (q (q (q (w 0x1a0430383f5073a 0x1b6c45786970d8e 0x229c2b886d91166 0x1b7445488ad12da) (w 0x241e1c4887a8d8f 0x23ea48dc961088d 0x119c328827d04f2 0x16ec0dd895f104a)) (q (w 0x1c0437c87af0faa 0x25043f987f7073e 0x17442d08681124a 0x250627184da91f7) (w 0x16ac33988ab11f6 0x22b445788b30d8e 0x1b7436d86d91152 0xe3c43446c78d2e))) (q (q (w 0x137a4afc88111f7 0x43c0ba496d89c6 0x25e64aa844e92ef 0x9aa484c5d11211) (w 0x7742e5497b8426 0x25fe164800a92fb 0x6024c0c4770899 0x1ffc3a149838342)) (q (w 0x1d0e0d882b30e42 0x1b024c2c2eb0d39 0x19324c3c68906d2 0xc24c4c2810bba) (w 0xf4c26f498b8036 0x25643d7498d8796 0x1aa448a864c8f5f 0xe724c7c6130ba2)))) (q (q (q (w 0xf2c1dc899188d6 0x265614582769327 0x25c40ba49978446 0x63c06781769333) (w 0x694454499b871e 0x22a42a688b4933b 0x13044a9499f914e 0x26860ed85c892a7)) (q (w 0x22ba4d1c6910cf9 0xdf444949a58dc6 0x201c3cf49a7916a 0x1e2c27749a9900a) (w 0xdf41af44ef8dda 0x1e2e38088028ddb 0x1df24d5c7a50f45 0x1e943bf477d8fb2))) (q (q (w 0x1d2a39ec73d0eff 0x484005474b8df2 0x1e324d7c11d135b 0x26ce3ce89b1901e) (w 0x1d524dac6fd0eb5 0x26e638c89b7900e 0x225a4dac9b50f29 0x47c00549bb935e)) (q (w 0x26ee4dd89bd8236 0x200a4dfc19702f9 0x11bc1ce49c19362 0x27161d884469387) (w 0x1b5a4e1c54b1385 0xfcc29348139026 0x13d448e49c78aaa 0x272637d873a923b)))))) (q (q (q (q (q (w 0x4de09c8009026d 0x229409cc4690739 0x2736095800a9397 0x1bf43a649cf824e) (w 0x1f723a6c71d060a 0x21a23eec6510dfe 0x1f6440a49d18716 0x9b439dc6d70e76)) (q (w 0x275637f873e93a7 0xc524ebc22104ed 0x15541ce49d983b6 0x2776403880493b7) (w 0x229a37ec6fd0e39 0x2c4289800b0256 0x4a40bf471d891e 0x27863b1839493bf))) (q (q (w 0x1bde0d886f70e55 0x5f2395c4010a4d 0x279600589e3824a 0x279e1af804b06b9) (w 0x2a4f4c93b0b15 0x129c26d49eb8456 0x4a4092800a93db 0x27c6116827493df)) (q (w 0x21ea4f9c1290305 0x8b430649f5871a 0x27e6057800a93ef 0x18224fdc6910cf5) (w 0x49c0be49fd8b56 0x2806407877693ff 0x201c3c74a038f3a 0x281e2d5867e940b)))) (q (q (q (w 0x16fa504c3a90899 0x179c2e54a0b8cd2 0x13bc3b24a0d83a2 0x56c06344ef872a) (w 0x1dea0adc2ed09a2 0x10042904a0f8ff2 0x284e0ed827a9423 0x1b8c45985d1115d)) (q (w 0xe4443d4a158dc2 0x17442de4a1790d2 0x286e2d188729433 0x31a50ec5a311a5) (w 0x8ac13b4a1f85c6 0x11ac31b86629443 0x13d424f84da8c6f 0x2896161830e9447))) (q (q (w 0x16c237dc6fb0fad 0x23123ebc04d0c1a 0x289e42b88db0a72 0x28a6126825b0c19) (w 0x1232515c42b0c81 0x1f02516c3990736 0x245435447c1901e 0x28be1da844c922b)) (q (w 0x28c61b78213069d 0xce619d81b50671 0x1f8a19dc48f0a55 0x1d5e3ab87e38ff2) (w 0x1f7a519c0470115 0xecc010480f901e 0x22140e188c6946b 0x28e63e08802946f))))) (q (q (q (q (w 0xf7a3c5c78b0fbd 0x1fcc35447df840a 0x1b0c37c88089477 0x114422648098fee) (w 0xb7c173835e947b 0x1fd64ee87f4947f 0x1c84520c7ff0dcd 0x854521c1b10006)) (q (w 0x13ac3534a45841a 0x1f8640387e0948f 0x16fa524c21304dd 0x1b9c0014a4b8376) (w 0x27743e946e78dd2 0x1f4e341866e8dd3 0xe72526c24b046d 0x1bfc3ae4a4f88e2))) (q (q (w 0x1d7618f8a468dff 0x200a523c1c30b7d 0x150c35f4a519286 0x12c026860e94a7) (w 0x295e1ff844e94ab 0x163e2c7891f0d51 0x296623382830ca1 0x1dda52dc6270c11)) (q (w 0x82413d477792b2 0x297600f827892b3 0x28d252fc22d04ed 0x1942530c1f503fe) (w 0x15444ed4915922a 0x14aa4edc5210aa3 0x1492531c12f094e 0x1f643e24a65825e)))) (q (q (q (w 0x9da3acc7590f8b 0x29a61268a6784a6 0x17fa535c1f504ed 0x1d641a74a6d8426) (w 0x201c3e147598bfe 0x29be238844c8f87 0xd2a538c5a30c01 0x1ce41354a738dfe)) (q (w 0x1e0e3ff878294eb 0x17442c74a778ec6 0x1a04353458f88ce 0x1dce3ff877294f3) (w 0x1b124e1c5491385 0x2c44e64a7b8c26 0x11324e6c5210a4e 0xc7c4594a7d8b3a))) (q (q (w 0xea4278839c94ff 0x129c540c4e109b6 0x229c20083f30016 0xee2541c8690af2) (w 0x1384542c4db079a 0x2a264e78182950f 0x15dc545c869114e 0x2a2a546c8a50af6)) (q (w 0x2a545c5710aea 0x2a460268a8f8162 0x60a549c4f71205 0x6042cd84db1522) (w 0x2a2c4548a8d1506 0x138426089549507 0x2556541801f09be 0x21a4453851f0305))))))) (q (q (q (q (q (q (w 0x2292545c57b0aee 0x7c2708a8b12aa 0x7c22789559506 0x22a42cd81809507) (w 0x22942bd857310d2 0x2a0e00f84df1506 0x273c0be85951399 0x2a2e252852a939b)) (q (w 0x22a2546c6130c9d 0x15ec4348573139a 0x25542bb88a71506 0x1fe63fc87b2939b) (w 0x78a541ca831511 0x1674225494d929a 0x27340c088a512aa 0x2a0c45385711152))) (q (q (w 0x2a461d8844e9507 0x272e452846f1395 0x112a54ac54b0a4d 0x2a5e452849b1396) (w 0xe7254cc3a90739 0x152c2904a9b8a96 0x229c54b8a81153b 0x21a42ba85791152)) (q (w 0x25544e688a51506 0x27361b7885092ab 0x1382541c4f109b5 0x13241ce4a97803e) (w 0x2a8654988a4953f 0x602551c3a9088d 0x7c26f4aa58b3a 0x2aa62ca817c954f)))) (q (q (q (w 0x22d2555c3ad09bd 0x2a044544aad8dba 0x2ac61e684da955f 0x60a559c4230a49) (w 0x6dc14e4ab5824e 0x2ae627884de956f 0xe724a9c95309bd 0x220255dc4f109ee)) (q (w 0x2af618b831f0626 0x2c55fc3b309c1 0x13428f812f1583 0x6041d98a7c9587) (w 0x15e4454886913de 0x29f656188a70ae2 0x66c26d80b10275 0x22a443481810b36))) (q (q (w 0x2b0e45385710af2 0x2aba562cabf139d 0xfcc56288690aea 0x13453e8ac30a3e) (w 0x166c28f84da94fb 0x21a445488a70302 0x22942bd85730aee 0x60c4344a7d94fa)) (q (w 0x2b0e53e857b155f 0x2c26f83db1469 0x126c2538957073a 0x2aba4abc3f30802) (w 0x255c54088a90aea 0x22941f98a7d12aa 0x15e455749579586 0x255e53e8957114e))))) (q (q (q (q (w 0xcf253ec29f0629 0x84c4494ac38366 0x2b1e30688ac958b 0x22942bd818110d1) (w 0x137c2cd8597088e 0x113c4524ac992ae 0x255c56488a90ae6 0x2b2e261839c9593)) (q (w 0x2a86434857b1541 0x1482566c9570895 0x25644844acf92ae 0x1be43a987d5069e) (w 0x1a943f987f70e02 0x1a0c55e845f06de 0x22bc45a8825107a 0x260c50a819f1166))) (q (q (w 0x22c437086e30dba 0x2b3c26a84a50b3e 0x224c07d89550daa 0x22ac08c8851025a) (w 0x15ec43489cf076e 0x2b344528ac9114e 0x1d4e2a48a9a8df3 0x21a44e783af0df2)) (q (w 0x2b2456688a50af6 0x1b8445946f9914e 0x2a823fbc6830fab 0x15242a5839d1552) (w 0x1be429386f9114e 0x229237cc957114e 0x255c37c85770896 0x24261af88928df3)))) (q (q (q (w 0xa6614d81b30531 0x2a0214dcaa50df1 0x22944e584690936 0x21a42bc857b114e) (w 0x2a2214dc6f90536 0x229c2ba88690766 0x22a42b988a50ae2 0x22b214dc29b1592)) (q (w 0x112a37cc8ab0b46 0x1b844544955809a 0x2566117827a92af 0x4e254dc7c50bfd) (w 0x29d4327413988de 0x1cfe3ee873e9543 0xc523eec1f703c5 0x200c3624aa9929a))) (q (q (w 0x29043b147018e02 0x290a3b1c3950006 0x1a72520c2a10552 0x1b463688ac985de) (w 0xd8a566c2c50629 0xe6c2b54acf858a 0x119c2c645698ad2 0x2b4625285248ad7)) (q (w 0x6e2569c7a50fb5 0x129426d4ad583ee 0x15541fc852695af 0x2b6e48e84de95b3) (w 0x111a56ec4cf0cf1 0x2ac42704adf87fe 0x10a4218808e9563 0x2ace559852a95c3)))))) (q (q (q (q (q (w 0x16ba571c2c50cfd 0xae41874ae58b8a 0x2ba6403871895cf 0x1622575c6831291) (w 0x28144084aed9276 0x2bc636b851115df 0x1d8a579c5710a66 0x136a1f4c3e307d2)) (q (w 0x1342054af589f2 0x1a6a57bc5250a42 0x18fa57cc2e50cea 0xd243384afb885e) (w 0x1c043c64afd8c02 0x184c2fd47018a22 0x741e880308f1b 0x5ca580c20315ff))) (q (q (w 0x1e3a581c10f0716 0x140c1ce478f95d2 0x40c28a45038a0a 0x8840dc450587ce) (w 0x7740e88ae98016 0xb94177835c960b 0x2c26493858c960f 0x2c2e1c5810102e5)) (q (w 0x174427589210d51 0xe7424d84089243 0x2c3e1d884e0961b 0x19f2588c5330a29) (w 0x29ac13d46c78d8e 0x2c4e36e838494d7 0x2c5628989b30b11 0xfbc37a875f0ee9)))) (q (q (q (w 0x18b43034b178006 0x60258dc3f51633 0x2b4c3d14b1d833a 0x2b4e162867a8f47) (w 0x2c7e2e984650c95 0x5ca590c11902fd 0x116c3254b099612 0x2c9602980509647)) (q (w 0x1632593c231159d 0x13ac2c44b2988ae 0x2cb60fa81e29657 0x1b5a597c92d1605) (w 0x150c5764b319022 0x2cd62998aec9667 0x1b5c40288071021 0xe52408c6bf100b))) (q (q (w 0x200c360476b8ed6 0x24ae4958794966f 0x161a40ac8150dad 0x25fa406c80d126e) (w 0x2411949378462 0x1bfc40c4b398596 0x1afa59dc6d706a2 0x1d843a74b3d9006)) (q (w 0x1b5c18188190e9f 0x2d061b7834c967f 0xc4a5a1c74f060d 0x24cc4924b45803e) (w 0x2d1e27185869267 0x1b5a5a4c9b30b15 0x17442dc495b92b6 0x2d360fe83129697))))) (q (q (q (q (w 0x2d3e2f581d50b91 0x2d4634a82bb0cf5 0x17323b3c7670729 0x253c2e64b53876a) (w 0x201c598494f8b8e 0x201e1a787558eaa 0x18325aac6ab09b5 0x1abc1874b5787c2)) (q (w 0x2d6e087835096b3 0x2a725aec0230119 0x7ec2f74a9d87f2 0x1a5415d867c8bdf) (w 0x2d86087851496bf 0x14823b4c7690729 0x15e436b4b6387f2 0x2d9e2d0867896cb))) (q (q (w 0x19e433f82e50d39 0x2dae122862296d3 0x178a48fc91f0d45 0x178e2dc85bf03da) (w 0x162a406c80d0dad 0x2db603484411406 0x1e5253bca770729 0x4c429547958f4a)) (q (w 0x134e06184d296df 0x1824303804f0811 0x1d563aa834c96e3 0x162a3d9ca0f0f65) (w 0x24e62998b651272 0x283e36b8aef0a25 0x262a577c06902e9 0x2ac50f498b83f2)))) (q (q (q (w 0x1b4626786d0943f 0x2c0a4cdc5751335 0x15c45884b038af2 0x2cd62b88b349623) (w 0x2c52584c5751611 0xa6c38e4b158ae2 0x24e62ba89388e3b 0xa379c6f30005)) (q (w 0x1bac00146f58dea 0x1bbe37780028dd7 0x6c2001c6f10005 0x1c8c0d846f18e42) (w 0x1c8e39281b08e43 0x6c2392c7270361 0x1cdc12441b18e52 0xe563b283948493))) (q (q (w 0x92236bc8190dad 0x1e9438a42498fb2 0x1c363b0870c8e2b 0x1db2393c7ff0f51) (w 0x1ffc38147298ffe 0x1cc63ff87308e07 0x1c82375c8010dd5 0x20041ca47219002)) (q (w 0x1bbe3f886ee872b 0x1d9a391c7f10e45 0x1f3c00147378fe2 0x1c963e787248007) (w 0x1bca3b0c79b0f0d 0x1e6c3b446f38f36 0x1c2e3af870a8ecb 0x1cba388c75f0e21)))))))) (q (q (q (q (q (q (q (w 0x1d7c39a472f8ebe 0x1bd63af86f48e6b 0x28c23afc4c515f1 0x12c3eb47678712) (w 0x1c7607d871c8ed3 0x1de23b6c3b70015 0x4145a04787940a 0x1e9600d81e28f37)) (q (w 0x1ea62eb85d9128d 0x8d23e7c0071551 0x1f5e1b1835f049a 0x193a3ecc0090162) (w 0xd142ff47f192b6 0x200637987468fff 0x19fa40cc4c315b9 0x1452518c67b098a))) (q (q (w 0x14e408286c51382 0x14e42824add86de 0x2d062478b6695f3 0x19f25b2c48f161d) (w 0x1c09d4b67891e 0x2dd6163830e96e7 0x14923f8c6130fe1 0x13825bbc0fb091e)) (q (w 0x1bf40b94b79876e 0x12541f44b7b902e 0x1f9c3ca851287d3 0x184c1f387008fcf) (w 0x2df63ca87b68e03 0x144a5bfc77d0889 0x199e361879b0cce 0x1dde3258777087d)))) (q (q (q (w 0x183c5c0c2510c81 0x1a9a5c2c6071707 0x1d943e548099012 0x112a310c2470c42) (w 0x67c0c047cb8a3e 0x187c30e8946970f 0x2e2e4ad864a9713 0x2e125c6c6130c95)) (q (w 0x123c26d4b8f87fe 0x14e408286669723 0x40c29c85128ccf 0x1f3e05987ce9727) (w 0x3125cac7e30f21 0x2e5e0b481650152 0x12625ccc39f09c1 0xf9c5784a7794ee))) (q (q (w 0x2e6e00983a695e3 0x177a5cec45b1019 0x158c1ce4b9f83e6 0x16843384ba18ac2) (w 0x1a5c24e84d29747 0x1f3637b87cc89a7 0x177432881ef0d49 0x2e9e30986be974b)) (q (w 0x2ea61cf848f09ad 0x12625d5c3ad0b8d 0x1d843d547858f0a 0x17323b0c5a70932) (w 0x10fa5d6c3b703be 0x137a5cdc4411736 0x16ac5b44baf876e 0x2ece2d586069763))))) (q (q (q (q (w 0x1a3635482db0d19 0x132c5dac49d0cf1 0x2ed634b8bb4976f 0x172a346c68d0d45) (w 0x1a6433d4bb9875a 0x106420a843e9777 0x2efe212840a977b 0x2e7e3518b9f0d4d)) (q (w 0x151e39b87970a8d 0x1e5e31483f90c0d 0x148429384a71359 0x2f06213808c935b) (w 0x2daa5e1c4a70015 0x17443258651083e 0x2f1e1cf84de978b 0x2f2620f84150bf5))) (q (q (w 0x135a5e5c6f70f7d 0x26a42c44bcd875a 0x20645b44bcf8d86 0x2f4e3418ba697a3) (w 0x149a5eac1211515 0x2f660988bd7880a 0x17225edca1f01e9 0xc3a5eec5cd079e)) (q (w 0x48c1af4bdf930a 0x2ecc2118b7097c3 0xb841664be38b56 0x137a5f2c36306c2) (w 0xafc33d4be7875e 0x47c1b046998d32 0x2d25f5c23117d3 0x2bc1874bed8172)))) (q (q (q (w 0x1f6605987d897df 0x1b0a5f8c61d0c95 0xb144f34bf3900a 0xa7c247866e97eb) (w 0x2fe6162830c97ef 0x2fee2ab85530739 0x181c307842f1701 0x162c4d486c49703)) (q (w 0x7824d4c54306de 0x2ff62e485c7003e 0xc5418982df059d 0x181a600c1df17ff) (w 0x13cc1ce4c038c52 0x12c1194c0589fa 0x301e303860f0c62 0x23fa2f4c5e91755))) (q (q (w 0x149247fc4c90852 0xfe458c4bab823a 0xd8405782cc9633 0x1cc410c4c0986ba) (w 0x1f8c33547318de2 0x173c2e34c0b9026 0x303e1618314981b 0xfa2608c02b01ed)) (q (w 0x170418943e98922 0x3056161800a9827 0x305e2c489b30a29 0x19ea609c6b71825) (w 0x89c1ae4b5996b2 0x12ac33f4c19858a 0x30763d1858a9837 0x148260fc0cf02e5)))))) (q (q (q (q (q (w 0xe72610c42f084a 0xb141af4c238852 0x2e3622d8b8c984b 0x309e34a82bf0cf9) (w 0x171a333c36f0ccd 0x130449a4c298762 0x30b61fa839c9857 0x16e2617c2510465)) (q (w 0x2a618c39f0b46 0xecc26f4c339446 0x27843b983ee986b 0x19c416b868e87df) (w 0x131449a42d78cd6 0xab437a44c5899e 0x1dce177835e8d1f 0x137a61bcbfb0a4d))) (q (q (w 0x100c2254c398762 0x30ae2648c2a9877 0x300a61ec75f0da5 0x1f2c2934c0387ea) (w 0x2d23e5c3ff126a 0x1a0c36140bd817a 0x643b783a4987f 0x1382620c5bb072a)) (q (w 0xe543b74c43891e 0x31161cc8566872b 0x6fe2ec81bf0b75 0x16e2623c3e10895) (w 0x1fb43454c49873e 0x108c54f4c4b8eca 0x205c3ca8514989b 0xb7425c8c4a989f)))) (q (q (q (w 0x314e25484da98a3 0x315624e86930cf1 0x31463628c510d7d 0x2536162894d1599) (w 0x315e255812f0a55 0x111a62cc3f51221 0x11ac5274c5b87ea 0x2a8e2388aa2949f)) (q (w 0x113a62ec2e10595 0xb241b14c5f87c2 0x2b2e2118aca98c3 0x1fb2158c7450561) (w 0x85c30047458eca 0x318e0ef8b528fdb 0x12b2632c4ab1755 0x2c45874c678982))) (q (q (w 0x31ae2748bc498d3 0x31b62e383d9129d 0xe7248fc91f0b19 0x1e8c3284c6f8856) (w 0x31ce233856b18e3 0x19420bdc11302f5 0x25fc1af4c758ba2 0x26d64da834e98ef)) (q (w 0x26a263cc51909ad 0x150c5e74c7b88ce 0x2026341880898fb 0x31fe1ec82010be5) (w 0x253a640c1050a25 0x7742d6494f8b56 0x9da641c22d04f2 0xd82642c60d0cae))))) (q (q (q (q (w 0x13ec26f4c878456 0x322e11683629913 0x1b12646c5ab0c1d 0x147c2274c8f86de) (w 0x13044bc4c918766 0x324e55f83b309be 0x176e2ed85dd1711 0x112a5c4c23106c5)) (q (w 0xdd40dc4c9588f2 0x1bd264cc379192f 0x1bca64dc1070216 0xe7264ec109021a) (w 0xd8a64fc55d0ab6 0xd82650c36105c2 0x14d458a4ca38246 0x329e2d08c0c994b))) (q (q (w 0xd82654c29104ed 0x196413b4cab845a 0x32be2d58bb6995b 0x9ea658c6830d45) (w 0x8bc659ca6b03ca 0x32de00f827a996b 0x9ea65cc66515c9 0x1482526c279149a)) (q (w 0x172265dc5270162 0x10842064cbd83a2 0x16244d98510997f 0x182421284089983) (w 0x280c2204cc38c1e 0x1d163a2868c998b 0x2bfa663c2c906bd 0x3326046809103fe)))) (q (q (q (w 0x24fe354893f0b79 0x2a40b44ccb8ba2 0x7ec0f240a982ca 0x2ecc2d58b82999b) (w 0xafc34a867a9707 0x2d065a0878c999f 0xd72668c1d104e9 0x5d2669c361015e)) (q (w 0x137a66ac1030af2 0xca66bc3130d6a 0x213266cc0ed0406 0x294453d4cdb8326) (w 0x11223b3c36f0ece 0xecc2264cdd8766 0x33862a8852499bf 0x338e1ce84c90a49))) (q (q (w 0x1ae2672c7f90b75 0x1cfc1364ce78d02 0x111c55189908e7f 0x2a341098a749323) (w 0x338e5598ce294eb 0x33a627084db079a 0x33ae12982e10709 0x308a676cc6709bd)) (q (w 0x308e29585270986 0xb941654cef8796 0xc3a678c67f0cf2 0x12a44b24cf3865e) (w 0x113267ac00b12cb 0x293265fc44f197e 0x113267bc27b0096 0x186c360495392a6))))))) (q (q (q (q (q (q (w 0x33ee2538a8699f3 0x19fa67ec4a50cfd 0x33fe252867905ca 0x129467f82cb0cfd) (w 0x34061158be499ff 0x2a681c1db0625 0x3ac0d74d05956a 0xec40278cb29a0f)) (q (w 0x782684c44d0896 0x342e2e385cd03f6 0x137a686c0af1551 0x343e1d98abf0982) (w 0x181a688c42f0c81 0x1732617c60f185e 0x33bc2254d138762 0xeb41ce4cef889e))) (q (q (w 0x342e1d88d0a9a2b 0xc3a68bc48f0ce1 0x78c0da81f7059e 0x1d5c3374d1997fe) (w 0x346e2a187668eaf 0x34761f086110c19 0x12321cac3950749 0x113c22583a90852)) (q (w 0x347e3f0866e891b 0xc02690c9d504d1 0x254c5874d238556 0x25e24a9c3b11522) (w 0x172a4bcc4c109aa 0xf3c26f4d258762 0x9740284d2787b2 0x2e042934d2984a2)))) (q (q (q (w 0x34b612d86409a57 0x1f4a697c4e3178d 0xeb46714d31853e 0x136a671c4e109b6) (w 0x26345044d338a0e 0x34de2288c469a6b 0x29ba3fac7f50d81 0xda41a54a6f8756)) (q (w 0x29f269cc3870542 0x1cb40e54a7d8376 0x168c3364d3b8dd6 0x34fe3488ad29a7b) (w 0x350630484250c1d 0x350e0358079103d 0x350c4358067104d 0x351622f86509a87))) (q (q (w 0x24ba4fac9f51101 0x33142c64d4780f2 0x6444124cc588b6 0x2a526a4c8a910d2) (w 0x129433c4a9587f2 0x353608b817c9a97 0x18226a7c5430b11 0x1342044d518c56)) (q (w 0x355622d84409aa7 0x192c6abc45b1149 0x183c28f8d529ab3 0xd826a9c3591a82) (w 0x34b66a086091a5a 0x21a2539ca730dad 0x14526adc8a500f2 0x2d2636a85351692))))) (q (q (q (q (w 0x8646aec6f30e65 0x35861f38b489abf 0x12b26b1c9410d4d 0x1a9228dc51b0986) (w 0x87c0dc47f58fea 0xd74184827a9acb 0x285c193832b1aca 0x359e4af89d11126)) (q (w 0x16fa6b4c995115d 0x17443fa4d6b9732 0x28c44c247f58c26 0x35be4588d6d8cf6) (w 0x35940dc8a671acd 0x257c193832b1126 0x21ea533c9d1142e 0x224c1c48d6784ea))) (q (q (w 0x1e2c61f4d71959a 0x22a414f85430cda 0xde442886e3062a 0x9d443d83891126) (w 0x1a0c2d187f5115e 0xd944558d711162 0x6e4129824d1166 0x202400f896c8f17)) (q (w 0x49409485430016 0xd941bc836310a2 0x9dc43d4809849a 0x202444983891ae3) (w 0x1fd445786e31152 0x22cc1b288ab0d06 0x22c40dc8253049a 0xcac3c583091ada)))) (q (q (q (w 0x16b435d8a67062e 0x9e23c5c2e70bea 0xcdc404c1fd03ee 0x1e2e173878b13ea) (w 0xccc4fa8a690371 0x1e2e173878b065e 0x27d46b9cd6504f5 0x35d644083871126)) (q (w 0x35de0fe827913e9 0x67401184e301e1 0x9f4457829d131e 0x35e60c08a66931f) (w 0x35ee1f3845d1691 0x22a46bd8a351149 0x35e40c2819f01ce 0x4b408b88a710a2))) (q (q (w 0x263c148882501f6 0x22ac0db82e91166 0x35d41988279062e 0xe1c4498a671aee) (w 0x2c0c189f51102 0x224c533827b0456 0x25cc4fa8881070e 0x224c6bb8d7505be)) (q (w 0x1e2c5338881070e 0x203c3f98d628f17 0x22c434185a30cda 0xc5c14f82c70166) (w 0x1e2c19788b31156 0x9e24b9c78b062a 0x14e43f3498f8516 0x22c445388510cde)))))) (q (q (q (q (q (w 0x1b54566812d022e 0x184c59e466f81f6 0x14cc28988af1362 0x129443d88a7131e) (w 0x19bc4498bff0712 0x1b5427184db091e 0x65c4e647e781f6 0x263c45781810fea)) (q (w 0x22c23fac38910f6 0x1fd44498acd1a7a 0x1f9c35387f3101e 0x31ec41247e78306) (w 0x6140cb819d10a2 0x263c45781810c26 0x2b34449838910f6 0x1b543f386831162))) (q (q (w 0x136c07581808fcf 0x299c337848f0feb 0x6040cf88a88cdf 0x25cc18a829f0fce) (w 0xcbc19581b91166 0x299c18b878b064e 0x2f1c2de478b9156 0x1aec1848d6c8fcf)) (q (w 0x25ce34188b10d3e 0x25cc19b82df1ad9 0x16b435d86831162 0x1a7c3c581f70bea) (w 0x32fc6bd88a492e7 0x214441288a9114e 0x6740cf80fb025a 0x6040c18185032e)))) (q (q (q (w 0x224c4c7c0050bea 0x22040f28387003e 0x1e2c0fb8a67167b 0x138454b8a8498f7) (w 0x34f607584da950b 0x17642318371128d 0x200c352858b0d86 0x13a427289130f3a)) (q (w 0x144c58a87911362 0x123c29c818301f6 0x34f442888251152 0x6140cb819d033e) (w 0x299c18b86d50302 0x7dc19381b90472 0x22ac4b9878b18f6 0x25ce0ec887a88c7))) (q (q (w 0x4ac449800b0712 0x34f655a8183025a 0x229a6b1c4a70169 0x299c63d84631a7a) (w 0x64c6bd44638f16 0x22cc1978b3c98f7 0x299c3c581f708c6 0xb7c173890888c7)) (q (w 0x220419b83870f17 0xb7c18483369213 0xe244494b3d83ee 0x76c0ef887b13de) (w 0xe1c4f788929a7b 0x34f44fa888103ba 0x299c23181831a7b 0x26c45b285129aeb))))) (q (q (q (q (w 0x3ec2a186d50f3a 0x224a5b2c8a50306 0x35f65268d77920e 0x35fe517895513de) (w 0x4ac00583b50041 0x162c5b288a7024e 0x22940c18d7f08a2 0x2d962a185f50daa)) (q (w 0x229c096812b1af9 0x60c2fa80fb1af6 0x6140ce882516ca 0x67c454819710a2) (w 0x35d42318a6701ce 0x118e4f7817c81cf 0x39e53380e70301 0x60c18a829f0cdd))) (q (q (w 0x224c56688b10d06 0xcbc459887b0712 0x22a2337ca6713ea 0x1ea420d86e30b0e) (w 0x1a843448687115e 0x16ec36186c50ba2 0x26c43da879d1006 0xf842d085150f26)) (q (w 0x22cc36a8a290c12 0x22ac12d83650472 0x45c45388510a72 0xd7407d8d3d025a) (w 0x19bc0dd830906c6 0x6e4113832f14ce 0xe24449832b064e 0x39c45689f510f6)))) (q (q (q (w 0x229c0cf89fe8cdf 0x2d962a185391152 0x17226bac5ab0b99 0x60c5334d7d8b56) (w 0xe1c19388809aff 0x7f46c0c8930372 0x9ec13c822d0446 0x229c5b285149b07)) (q (w 0x44c093879510a2 0x1342dd800b0f6e 0x18342e885a107c2 0xa2c12b88af0c12) (w 0x1b5419381d90372 0x6ec07d80e7115a 0x35fc69e88ab03ee 0x2d96337827114ce))) (q (q (w 0xe1c173835d1125 0x9c45b28881066e 0x2cf445981f70cde 0x8b41118d8096cb) (w 0x16bc33b8a969b03 0x224c304835d1b0b 0x6e41c38a6904ae 0xcbc198888103ca)) (q (w 0x299c6bf8d3d16ca 0x360c0fb8d8104ee 0x39e33780e7115a 0xcdc337c2e706b9) (w 0xe1c44986d9167a 0x360407388b51102 0x19f259ecd8303ee 0x134340800b0162))))))))) (q (q (q (q (q (q (q (q (w 0x242c3f981830d4a 0x17442d085af0b76 0x95c45786090c1a 0x6e445988ab0516) (w 0xcbc0ec830903b6 0x360413b8b3d064e 0xc5c6c181bb03ee 0x1b6c4574b3d94ce)) (q (w 0x7f40fb827496cb 0x2de26c0c1b91aff 0x1e443f18671091e 0x16bc1f085350a2a) (w 0x182430688a90b42 0x229c42888b10dba 0x4b408b829f058a 0xd841ae80fb13de))) (q (q (w 0x6e4113862f06f6 0xe24193832b1126 0x1b5459e887b13ea 0x2cf607388b514ce) (w 0xe6c211869b0da5 0x10b42254d83881a 0x97c6bd805f114a 0x2c7441282990326)) (q (w 0x45c45388511b06 0xd8407d8129025a 0x22a436d837b115a 0xd640c1405f8dba) (w 0x6e41978a6700be 0x39c45a83270656 0xc246b98b3d058a 0x163a02fc32b064e)))) (q (q (q (w 0x25b44128535030a 0x2c7445388510302 0x4b408b88ab003e 0xc541af8d3d13de) (w 0x1b6c45488af00be 0x22cc53383170dba 0x39c45a837b065e 0x17e193832b0372)) (q (w 0x64c32785351839 0x209447e88a908ce 0x229c4288b1d0dba 0xd84096811704ee) (w 0x18d41288257115e 0x1b541bd805f0c22 0x6e453380e7116a 0x16ea02fc3270656))) (q (q (w 0xa140d8425f9216 0x119c20b86510eca 0xd1c41285fd0c02 0x123c0c08671033a) (w 0x250427484e50d0a 0x1f443f986a90d4a 0x1ec448587c30fc2 0xa162e885a30b76)) (q (w 0x3ac3f9890b0fcd 0x19ec34081810d4a 0x16b42e882851162 0xc540dd81db1156) (w 0x299c59e88ad062e 0x6e411c832f1166 0xe2443d83270656 0x1b6c45786dd1152))))) (q (q (q (q (w 0x60a142c0e7116a 0x2cf4142830919ee 0x224c1c4887b14ce 0x252c3c9405f80be) (w 0x263c1d988a4850b 0xd7c07d89ef1af6 0x2cf445682df05ce 0x17c44083871126)) (q (w 0x22a40ce8825030a 0x299c0cb8851033e 0x9e40fe8d648533 0xdec604434784f6) (w 0x7dc0dc8d650b1f 0x224c4fa8299068e 0x22d402f8881070e 0xcda14ccd7901ce))) (q (q (w 0x18d61a381f70db2 0x1ec61388c830cf5 0x9e458e86db0539 0xd7448489ef0f62) (w 0xb7c175833105ce 0xa6431a81b5036e 0x224c4fa8a67114e 0x22d402f8881070e)) (q (w 0xb7c31a429981ce 0xd7c17386348f63 0x39c45a89f50f62 0x224c5338299025a) (w 0x17e02f8881070e 0x2932014c02901e1 0x1822073c27b0446 0x29a41b042998c5e)))) (q (q (q (w 0xb7c337462f843e 0x117423388be8c6b 0x14cc29a88628cdf 0x242669e8aa88f63) (w 0x25b600580af062a 0x263e0d784f90679 0x6dc18a818103ee 0xcf42368c0494cf)) (q (w 0x6dc1278a67011e 0xee41388b0103ee 0x299e1e6831503b6 0x114423c8921115d) (w 0x3014454808f1166 0x68441e88ab00c2 0x112a59ec18518b2 0x6bc540859907ea))) (q (q (w 0x299c11b8b3d09b6 0x25b40ed82710772 0xf3408983170daa 0x2c42708b0109b6) (w 0x2c05783150302 0x166c683496d80be 0x22ba533c4db0522 0xca44598a671996)) (q (w 0x44c18b88ab0372 0x136c27181f70376 0x76c05884e1073e 0x299e0c080af062a) (w 0x299c0db8289131d 0x7dc089805f04ee 0x2c426d80af062a 0x24240c0896d0016)))))) (q (q (q (q (q (w 0x25b600580af062a 0x138c652859b1151 0x229c428848f030a 0x299e50a85bc931f) (w 0x1e5438e85391559 0x1c764538a670f6e 0xa2445983290371 0x6bc652808f09d6)) (q (w 0xee41e5871d1152 0x263c26f839f1602 0x20f442888a71156 0x11408a80fb00be) (w 0x25b40c081850256 0x2a1c24781f70376 0x1c76184890903b6 0x9dc044859d035d))) (q (q (w 0x17c484871d12aa 0x25b40c081150096 0x13ac41b459d8612 0x13ac420471d90c2) (w 0x9ec6bb4909919a 0x16764b6804b0b3a 0x60a4b6c6d91169 0xb7c18a459d8b3a)) (q (w 0xcf4533c1d9131f 0x35da556c05f1aee 0x2c060fe81f704f2 0x2cf62ce8aad955a) (w 0x35dc0ec80e70371 0x145808b3d0652 0xe1c440459d8b3a 0x213a59ec8931603)))) (q (q (q (w 0x110260ec8990a6a 0x1eb42d34ccb9402 0xf9c21f4d078dee 0x35e62548a869ae7) (w 0x33b26bdc59d1679 0x3582676ca97003e 0x214445288ad08b6 0x1b7c45488af114e)) (q (w 0x18d411680fb0dc2 0x45c09681851926 0x35ec0c181290016 0xce602f83390302) (w 0x17c19c88090669 0xc541ac827a866b 0x4a419a800b03b2 0x102a19acd7b0306))) (q (q (w 0x60a19cc52b1566 0x35ec19a840b824a 0x117c3098776866b 0x229c45a88af07ce) (w 0x2dfc3c947778daa 0xc52288c511073e 0xf6c66c480983b2 0x60a1edc4df0042)) (q (w 0x102c6bd4b7f822e 0x358624f839c99b3 0x229c4548ca510a1 0x61427184f91b07) (w 0x7c0c0848f09be 0x49408b800b152e 0xcf407d8129025a 0x7dc184863506c6))))) (q (q (q (q (w 0xcd44fa805f1af6 0x362619681b89b0f 0x1b8c50a87771159 0x22ac4528d530dba) (w 0xecc18a812d104a 0x2c1db85af073e 0x27d45668c0f0252 0x1ddc2cd84da8eef)) (q (w 0x684094800b07b6 0x35ec60781810306 0xf6e6c3833513ea 0x1aa428a85d707d1) (w 0x1e8445989b11226 0x32942c486b50f3a 0x229445888ab0a6a 0x138c45388a910a2))) (q (q (w 0x1b5426d8b79157e 0x22b21f4c00d062e 0x1f8c33885a30c1e 0x22ac29a85130f22) (w 0x229c45488511162 0x2c345d785af0daa 0xe641cd84c11a1e 0x2c1f4848f095a)) (q (w 0x3ec094812d022e 0x2b340c08183030a 0xc5414f8d7b181e 0xf6c19a89f51b0e) (w 0x2c54b831487b7 0x102c0c1812906b2 0x102e51f81b887d3 0x614271859b1b05)))) (q (q (q (w 0xc5400f84df0302 0x4b408b83590016 0x33640c180fb0252 0x27d41ed83e9091e) (w 0x233a19ac3351af6 0xf6e3d888550a86 0x330a1f4c5a31111 0x8b43074777845a)) (q (w 0x2c363408b668f63 0x2d9e1cb83990ad9 0xd7a513c3db144d 0x330e097852b0166) (w 0x257a66cc61310e5 0x77413c4d538302 0x360e0e782789af7 0x361e23d847f0739))) (q (q (w 0xa3c6c5c28b0371 0x363e1118d509b1b 0x364620281210a4d 0x364e304804f0c0d) (w 0x122624483970915 0x162a243c39b090d 0x1744326448b88b6 0xa4c14a81b89b2b)) (q (w 0x366601680f09b2f 0x1102651c37d1945 0x15dc1f388170efe 0x367602681329b37) (w 0x21b26cfc7e30ce1 0xf9c28a4da187ce 0x3696240839c9b47 0xee26d3c1230a49))))))) (q (q (q (q (q (q (w 0x36a625684df000e 0x17ca5c5c6131715 0x1adc1028dab87b2 0x36b610985fc8d6f) (w 0x24626d7c53310d9 0x17226d8c3d9079a 0x179c3314db38bd6 0x36de2f98bfc9b6b)) (q (w 0xc3a6dcc1b30446 0x1b8c4374dbb9ada 0x36fe18982ca9b7b 0x34526e0c39b0811) (w 0x12a433f4dc39a82 0x371e026813c9b8b 0x112a6e4c3ff0895 0x252c40a4dcb88ee))) (q (q (w 0x414627494b8b46 0xf542f943898712 0x19d405982ce87ab 0xb9618784db05ca) (w 0x17ba627c0b109b5 0xb940ed86b9079e 0xcd436f84df0626 0x20f445484eb1166)) (q (w 0x2df428942e589c6 0x285445385bd0a72 0x76442888ab139e 0xe7c24781bb03b6) (w 0x136c189819b01f6 0x16740c0818309be 0x21a417286dd116a 0xe2c36a833f09c6)))) (q (q (q (w 0xb9619f8d771602 0x167650f84c71281 0xbc1cb83d115b5 0x6740cb859d01ea) (w 0xc3c0e681d90302 0x17c27188810626 0xcfc1c382e51aee 0xb961eb802e833b)) (q (w 0x6761c5819d10d1 0x9e21c3c22f04ed 0x60a0fdc20103f6 0x198413b43d793de) (w 0x6ba2cec9550096 0x307a5bec089123a 0xa1428b4c1f830e 0xa1636a83e70b46))) (q (q (w 0x18326e6c04900c1 0x152c55d4dcf8856 0x1dac03686f49ba3 0x146e058851a9ba7) (w 0x14125b0c57916c1 0x13d426945058aee 0x2e4e2bc8b9289a7 0x2be2577c57b15dd)) (q (w 0x15e44bb4af98aee 0x30060038c0092ef 0x134a684c0051a11 0xe2c4bb44d38ac2) (w 0x13f627e89028717 0x122a481c5731aa9 0x15cc662448b8ae6 0x33160048d0092ef))))) (q (q (q (q (w 0x2bc25cec5731739 0x94431e4af18aee 0x1bbc382807a9a03 0x28c434e867a9aab) (w 0x375e0ec8bfe9bab 0x4ce00280070265 0x16ea6eccd870b3d 0x145b94ddb8b46)) (q (w 0x37761ff8cee96e7 0x333600f85c31999 0x377e461845d1069 0x378640e845d10a5) (w 0x2b726f1c04b0305 0xcd41874add87ce 0x379e37188a89bcb 0x60a6f4c33513a1))) (q (q (w 0xcd46f5c30f015e 0x2a6f6c9d11602 0x9e413b81d91bc6 0xcfc4e88d771bda) (w 0x2cc5434ded9602 0x37be19a830f0016 0x31f26f8c3b909bd 0x277453d4c7d8daa)) (q (w 0xb1c18a4df38f3e 0xaec1638ae89beb 0x22d430985fc95d3 0x37e608c88a69bef) (w 0x2c0ec8aad0625 0x2744580812b024e 0x9da556c33f1aee 0x37bc5804dfb8096)))) (q (q (q (w 0x17245ee85f29bfb 0x37fe22d844297bb 0xc9639087510649 0x1d4647285d111ed) (w 0x12b2700c11502fd 0x2a1c26f84c11512 0x16ba701c1db03b2 0x13c1194e058cee)) (q (w 0x1782703c6090c0e 0x76400545e19796 0x14d460b4bcb8626 0x10044538105182f) (w 0x6140cc88511796 0x67436a8ae70302 0x6e44e888a51602 0x37b4483828d0512))) (q (q (w 0x22942258de907c2 0x1144233845b104a 0x7641ff8a4c9c13 0x3792705c00b0276) (w 0x60c0cd8e0b015e 0x2294454844b0302 0x2c0419f882508be 0x382e7048451120e)) (q (w 0x382470589831151 0x38364aa81829c17 0x684412845f114a 0x382422888a90302) (w 0x117c45c4e099c16 0x38244e84e0b9056 0x383e15c830c9c13 0x1902708c36f187d)))))) (q (q (q (q (q (w 0x23d2709c6091a82 0x245247ac8e10ba2 0x38246f6827d033a 0xf841f38ac6922b) (w 0x37ae6f58bca9c2b 0x28b4017850117b5 0x4545528089035e 0x60c69a818112aa)) (q (w 0x146f18a6b061e 0x37b458088a51bd6 0x28b64e88643120e 0x123c4288ca512ad) (w 0x2a1c07d8185022a 0x7640c181811bde 0x241c580819d0626 0x16cc516843713a2))) (q (q (w 0x340c4554a2d914e 0x28b64838b01145a 0x2a9654480071795 0x2a9469ac12b0305) (w 0x27444838b01145a 0x145a516cde91166 0x22b42478aa587ce 0xa7412b860d09c2)) (q (w 0x22a422781a1114a 0x229c5e5858d009a 0x3ec5568bef030a 0x28641cf81830302) (w 0x1f6c4d8890b1356 0x9c42e886510fa2 0xc4c45581bb039a 0x2c040ce86d51a06)))) (q (q (q (w 0x190c4838ded04fa 0x28b434f89d11c12 0xc540ed88aa833b 0xcf448a82df0ba2) (w 0x67418b805f03fa 0x1a7c4838ded1602 0x263c189419d945a 0xa3c14581b91602)) (q (w 0x37b4483819d115e 0x24561f386008fb7 0x241c58081db0fb5 0x21440c28b48931f) (w 0x49c0898181114e 0x114423a800b1152 0x113c22683e1009a 0x60c07d819d115e))) (q (q (w 0x6bc5be80f4945b 0x37ac0c082e3022a 0x11ac0178335061e 0xa4458084750796) (w 0x22bc147828b0372 0x60c6f68907033a 0x1b5460b4a2d945a 0x2c15c8de4955b)) (q (w 0x2c044528a2d12aa 0x22bc147828b0372 0x60c6f68907033a 0x10dc4c78dfc945b) (w 0xaec6f24b7d945a 0xa3c14581b91602 0x37b4483819d115e 0x380c1cc83b8833b))))) (q (q (q (q (w 0x2a1c4838b01095a 0x12c095827b033a 0x263c4838b7d0012 0x67651684370306) (w 0x2c040ce81d90fb5 0x9d20cec9d1120e 0x109431f47db8446 0xc8e1918946920f)) (q (w 0x263e00381e30615 0x16b24e8c2c51ad9 0xb145fc8dd503aa 0x2c062ae8aba945b) (w 0x223a5bec2b70371 0xfcc55d4bef8d06 0xd840268134982f 0x17443524d6d99a6))) (q (q (w 0x3fc07e86f49bc7 0x3fe6f9848a81fb 0x149a6f4c0cd0de9 0x10145b74ded8246) (w 0x37ce688860c9bdf 0x1ba653d86e91519 0xd8c1b0837916f9 0xdd415b835a9bfb)) (q (w 0x2d5e5ab8b109c07 0x38260e98b7d061d 0x2a7a36ac6d51655 0x2a7e26d84e1079a) (w 0x6e270bc45f1519 0xedc2e54e1986f6 0x35b270ec5ad1c37 0x47c7014e1f8a3a)))) (q (q (q (w 0x3886534835c9c07 0xe1270cc3771c31 0x95c3044e23856e 0xf842954e259c26) (w 0x38a6027844a9c4f 0xc3c18981d516f9 0x20164028c3e9c57 0x200c2898b0d0d85)) (q (w 0x2c3640b89310f2a 0xc0a716c5d10b75 0x18d46c04e2f8556 0x36261948d889b03) (w 0x2b4a718c37706bd 0x1dfc22247738ee6 0x13c5454e33902e 0x1d5c1a84e358096))) (q (q (w 0x149c29080fb091e 0x87c6694757833a 0x22ec0e188829c6f 0x38ee08088549c73) (w 0x1d6271ec1750716 0x23123acc19d0426 0xe7271fc8b907ce 0x43c71d4e4188fa)) (q (w 0x390e5ca86709c77 0x226441d84eb15d9 0x674691483b8536 0x414087884c9a47) (w 0x70c06788449c8b 0x391e5028504908b 0x1cf6135873d0881 0x33a2690cd210dad)))))))) (q (q (q (q (q (q (q (w 0xf6447c4ce9894a 0xf4c47c4e49879e 0x1e44944e4b8796 0x67440a49298916) (w 0x393e0808c1e9c9b 0x1d52728ca9704f5 0x38141b14755833a 0x2dbc09882310c1e)) (q (w 0x38162718ad696df 0x2b4a14cc2270531 0x2612729c9d10d5a 0x2a5c4b34e558996) (w 0xfe43064e57894a 0x182432b8e249cb3 0x382670483128caf 0x22e2219c4330c81))) (q (q (w 0x1e3c5c94e5b80f2 0x57c02d85649cbb 0xe444344e5f82c6 0x398e47e88ae9cc3) (w 0x25ec44581c311b9 0x7f414b4e6584da 0x39a63098dac9ccf 0x24404681ff052d)) (q (w 0x39b6162867c9cd7 0x2b0a737c0b309b5 0x26d428a4ac3836e 0x97412b8090936b) (w 0x43c03381749ce3 0x1d9629d87649ce7 0x384a5f8c46117e1 0x14ec3b542398472)))) (q (q (q (w 0x10143074e138a7e 0x39de4e8896a9ceb 0x1d92594c4e91651 0x1eac2d347658a7e) (w 0x2d4e0ee8b529cf3 0xd7a73dc5e71979 0x72273ec11b057a 0x82c37b41c9802a)) (q (w 0x17240fd8bdc9cff 0xc7418d86f69d03 0x38861158e209d07 0x3a1608b819b02f9) (w 0xd7a743c05302bd 0x1f142fe4e898236 0x3a36299858a9d17 0xe9a747c3ff1975))) (q (q (w 0x13a41ca43a78ee2 0x10145b74e9189ca 0x3a4e0ec827896df 0x1b9a74ac4010895) (w 0x7446d94e978216 0x184c7458e4c9b67 0x18a41fa860c9d33 0x39663148e589d37)) (q (w 0x145274ec45d13d1 0x9ca74fc6c50bf2 0x119c74642738376 0x3a8606986e69d1b) (w 0x26400783c30ec5 0x1b0c20e8037097e 0x5d40b985890b16 0x26ac401814b0292))))) (q (q (q (q (w 0x1d6c4a187150dfa 0xdbc0808543069a 0x141201bc575033a 0x14d464040998f1e) (w 0x2de25e80b68293 0x27a220ec92d15dd 0xc0225fc19d0a6a 0xc1a38ac31d037a)) (q (w 0x3a5a496c26f02e2 0x6f43788943820e 0x34e4496836d0382 0x1d3c4ea8b3b0696) (w 0x24b60ce86d70dfe 0x3a8274bc31d1485 0x16a42dd4ea181a2 0x3a9627485869d47))) (q (q (w 0x29ce0ce821314e5 0x3a9e37887270b49 0x6c42d286850cd9 0x1b43794ea98f56) (w 0x12c6774eab80e6 0xf9c5b04ead8c1e 0x3ac6111860c9d5f 0x3ace12582570c19)) (q (w 0xd2a6d2c47d1b49 0x115c21f4eb58426 0x1dd43b583f10742 0x1dd62968aec87e3) (w 0x5923e6c7cd0c49 0xb9c1864eb78346 0x1e41c54eb985c2 0x3af60ce89309d77)))) (q (q (q (w 0x29b260dc2c71835 0x7341894a6d87ce 0x3b0606083829d7f 0x3b0e45a8b35114d) (w 0x233215ac8010569 0x2fa2400c8f70a66 0xe7c2e54be98456 0xd8c12683849d8b)) (q (w 0x1c3c0884ec786be 0x9e443d470f8dde 0x9f40dd82651d93 0x28e05182b484cb) (w 0x2c5215ac39f0891 0x11c0b34ecb89c6 0x18c6318860c9d9b 0x18c2767c1bb12cd))) (q (q (w 0x32a44574ed1844e 0x21ec6ad892e9da7 0x116c4184ed590d2 0x172a337c66f104e) (w 0x117445b48278bd6 0x3b5e2c4858d0a66 0x9da5f9c53317e5 0x3b6e10f8ed98512)) (q (w 0x5da53fca7f1079 0x73413c4edd80f2 0x181a770c28d1dbf 0x70c4e94c2d985a) (w 0x104c0398dd293a7 0x145466a84950962 0x28141e1871f0a26 0x2cc44f486d715da)))))) (q (q (q (q (q (w 0x1c2224ac1030a6a 0x1e72384c0d50dd6 0x125442d425f84be 0x180c5df48e991d2) (w 0x10143064bbf809e 0x229403588249ba7 0x3b9649c88a69dc7 0x31c622d8c710915)) (q (w 0x20a641a85331051 0x24e26d7cdaf10f1 0x14f43b5493988ba 0xc5c187453d8a82) (w 0x3b9e14f87548a83 0x1afc361841b0c41 0x281420985148c43 0x1afe2988b3113d2))) (q (q (w 0x4d2361c05902c9 0x38c2774c005000e 0x4f2775c1b916fa 0x582776c005000e) (w 0xe043614eef80b6 0x59476081608d87 0x10d40548dc69d83 0x3bc606181609b8f)) (q (w 0x3040774ef38aa6 0x3a8e3938ea29deb 0x304277bc37b1831 0xaec1874c118656) (w 0xb0c7444ef9864e 0x3bee08d800a9d13 0x59277ec1f70b91 0xaac3aa4dc79b8e)))) (q (q (q (w 0x3c060fe83369dff 0x3c0e2d681df0015 0x22fa752c4571d49 0x242782c8bd0c26) (w 0x14bc3b54f0784fa 0x1e960fc87a49e13 0x3c2e47685331191 0x9661c1825902c1)) (q (w 0x30361cf8c0d1645 0x302a4d3c9a710a1 0x18b46164f0d8d06 0x14b42944c2d873a) (w 0x1bd435f876a8a53 0x1b4039816f02e2 0x3c460c588509e1f 0x21425adc21316b5))) (q (q (w 0x14d42824f138a6a 0x3c5609883628a0b 0xfb608683ed0a2d 0x376a78bc24b0371) (w 0x143c3384f198386 0x239c6f188ea8a1f 0x378c4504f1b91ba 0x207278ec89b113e)) (q (w 0x2f7278fc18b0322 0xe2c43c41e183c2 0x2f6c1874f219146 0x3c7c66d881e97b7) (w 0x225403c886699b7 0x3c8e0c58b0a9e3f 0x22c210802d0909 0x18445504f258122))))) (q (q (q (q (w 0x62442b4aa18412 0x3ca60c7883c9e4f 0x2302795c37f0371 0x34ea796c83f09d6) (w 0xa0c328826d0bba 0x20cc275881a8bbb 0x16242c58f2d08ba 0x212c27588f69037)) (q (w 0x16242998dde9067 0x14cc4194f2d8b1a 0x3352797cf2d1036 0x3cc643188c300f2) (w 0x312782cf051185 0x3cce0af816509a2 0x39da25dc4bb0e89 0x2a1418947458b56))) (q (q (w 0x3cd65db8b68950b 0x261279bc45b1279 0x131434e4f39898a 0x233c4848ed69e77) (w 0x242640d8f2f1052 0x233a797c42300a1 0x17142704f219e42 0x3cfe63684de9e7b)) (q (w 0x141a7a0c4290ac9 0x4842914f438736 0x23cc57588ee9e8b 0x25de03c897691df) (w 0x113279fc3b11e7d 0x7c68c43d587aa 0x23c27a3c7cf17fe 0x117466548ef91de)))) (q (q (q (w 0x8c43074ccb8f3a 0x28ee4988a3a9e93 0x136c27083cd0a0d 0x3d362e88a3a9e97) (w 0x12ea60ecc1d112d 0x24cc3f9846108ca 0x1744498893d15da 0x213c08188968977)) (q (w 0x3d460f983249e9f 0x287a2eec0150bb9 0xc3c26d80f3098e 0xa0c4ad8d44943f) (w 0x29662e88a589ea7 0x30ba5eac40517a9 0x184c6ca4f5587fe 0x42c08385dc9eaf))) (q (q (w 0x119c497817504da 0x1bf40c880670506 0x1f444ea8a59102e 0x31ca2eec9310dae) (w 0x84c5384f598506 0x20427adc3e114e3 0x8042e44f5d8c26 0x26641354f5f83aa)) (q (w 0x377c2a18de09333 0x18e42158e709bbf 0x20ec4504de18c76 0x39c60958ce89077) (w 0x10ca7b0cc690015 0x984731425d84ba 0x398e1ba8e7c8867 0xd3273ec28913ad))))))) (q (q (q (q (q (q (w 0x6741a7434d833a 0xd460ce8350869f 0x1e6a1a5c19d0695 0x6744bd479b833a) (w 0x35ce2bb8d7292f7 0x3c8a0a4c5710291 0x15e41f645758aea 0x3c8e0cc8e0087db)) (q (w 0x1dca60fc38f183d 0xe3c7274773856e 0x2ca62b98b289c9f 0x29d2746c5711d19) (w 0x2bc4c74a75833a 0x38f60ce8e3c931f 0x39ca4dac19d1369 0xe344e94e738722))) (q (q (w 0x2cee0ce8b3a93a7 0x24a2732c19d1cc9 0x62c01b49298ae6 0x351e2bd8d46806f) (w 0xd82403c19d100d 0x6743334e1f9c3e 0x28b60da8a2c8ccf 0x1072719c5771c65)) (q (w 0x15c424a441d8af6 0x15ee2d58678892b 0x1c52717c19d1c5d 0x15cc7524715871a) (w 0x15de2bb8da29d4b 0x39ca6d1c19d1d69 0x6745ad45798af2 0x24a61c8892896b7)))) (q (q (q (w 0x351a2b8c57117e5 0x15cc1f84bf38722 0x12560c5849487e3 0xf5a243c399090d) (w 0x232a2b9c12d19da 0x9440dc4ced9b2a 0x31ce2e88c7284a3 0x234a6a3c6ff0699)) (q (w 0xe7c52b4e738c26 0x14841638d9c9d6b 0x2a7b1c67f0a4a 0x2bac3a84f659e46) (w 0x289c4024f679476 0x3da646c88d711b6 0x341a7b5c48f1b4d 0x184c7348989130e))) (q (q (w 0x29d622f8a749313 0x27c23b3c1050ecd 0xc15849f1839a 0x28ec7b388f48563) (w 0x20ac793886e91eb 0x23d44774cdb99b6 0xc4c0ec83d691df 0x1ebc2df48f5866a)) (q (w 0x113c228839f151a 0x1dc41d247af8896 0x341e2d188ec8ee3 0x136a38ec71d10ad) (w 0x3c9e2528a9d1576 0xd3253ac28314e9 0x1d9a7b3c36f0202 0x21cc426886d0a72))))) (q (q (q (q (w 0x10723b3c87510ce 0x2f341ce441d821e 0x3db62718b90979b 0x3d8a708c5391c21) (w 0x72a5e8c4a517a2 0x1c843a1872d0002 0x9bc12182d503d2 0x84c4bd8b5b069e)) (q (w 0x1c6438d89b71392 0x33b44664001821e 0x84c59d41cb918e 0x21bc639881e8487) (w 0x6ec50c472190ee 0x29f42df472d873e 0x137c247839f0ce2 0x6ec526474389b6))) (q (q (w 0x6740008eba903f 0x6442b5400180f2 0x31ce1cf8b4a94fb 0x9da676c5a30e85) (w 0x132c7a54f639c6a 0x12a462982c70cfa 0x3dbe79488689e97 0x24c04780530355)) (q (w 0x3dc60fc81e28357 0x118a7b9c37906b5 0x37527bacf6f030a 0x2c9c2d68f778ee6) (w 0x6d40f14b27858a 0x78e79c8f3b0622 0xad279dc19902f9 0xb0c55442b588a2)))) (q (q (q (w 0x112c12b8a2a9ef3 0x8bc20182770c1a 0x3dee34185709457 0x3ada7bec1850301) (w 0x2fdc5544eb780a6 0x22d4458868309b6 0x47c4284bf789c6 0x21a4005818b164e)) (q (w 0xffc5c08cba9eff 0xc540598bfe9f03 0x3e162be86e49f07 0x285a7c3cf790015) (w 0x285c4f78f898306 0x3e360c2817e9f17 0x3e3e1b0837b1dd5 0x1e74270890b1891))) (q (q (w 0x22b436a848f0b46 0x229c3078535194a 0x47c098804d10a2 0x8ac5358f8f01f6) (w 0x11344524c498ba2 0x24841cf845108b6 0xc3c0dd8317127e 0x312400582c3181e)) (q (w 0x24867ba883d0ba2 0x31261b18e311ac9 0x97a490c9211155 0x14d445685890b46) (w 0x13442888a70c1e 0x7347c7811f0262 0x3296189822b0376 0x32947c8ca250015)))))) (q (q (q (q (q (w 0x2a652c05f1156 0x3a261be8be91d12 0x22ac2e88ca51241 0x6b473e81b89243) (w 0x287c15b800b039a 0x17c1878313144a 0x138c275883d11ea 0x21a20d6ce890afa)) (q (w 0x6b44908f7d0316 0x16bc4588e8910a2 0x7346bf8bf8835b 0x25bc1bb837b0372) (w 0x3d2c00548f58456 0xc3a490c57d11ea 0xb144908ca580be 0x13ac652883c9243))) (q (q (w 0x3e2c49081ac994b 0x22bc0ce88931f0a 0x13c3ba8526835b 0x2cb47b881aa8eeb) (w 0x3d3449e8abd08a2 0x17447ac88250afa 0x21ec41e84eb1156 0x229a0d5c00b07ae)) (q (w 0x4c4490c851092a 0x3de40d54abd823e 0xdf475b41ab9eea 0x125457688510a5a) (w 0x24740ad80f49d6f 0x56e20089c70a4e 0x56c7a5cf371149 0xd847c7832b0056)))) (q (q (q (w 0x2c75b88a70eea 0x22ac2e88f59104a 0x21a44a68f791162 0x24820adc87b07ae) (w 0x2af4005812f0236 0x21a44a688b102b6 0x29620adc87b07ae 0x1dd643d882512b6)) (q (w 0x21441be81a31d0d 0x229c2568495098e 0x3baa490c8b1157a 0x2f6a4adcf8f044a) (w 0xcac0158c110346 0x1dd4490849b12b6 0x2c4a688b1157a 0x56c2718f7909b6))) (q (q (w 0x22ac43d83d710d2 0x2e7448088a482b7 0x13c0b2852d1742 0xd7c161800b00a6) (w 0x62c428837d06c2 0x15f40be88691a92 0x26f44284775830a 0x24864f788690316)) (q (w 0x3de40058c1112b5 0x5f43ba8d4909c6 0x6ac0ad81851242 0x56e0d68f850afa) (w 0x2164463849511c1 0x271c1ce41ab90e2 0x30541af47758752 0x56e0ad88ae91c3))))) (q (q (q (q (w 0x1cae452852d0e55 0x162437a84651e11 0x248627580cb0b1a 0x68c02986c31cd5) (w 0x1144296853510a2 0x2cea55ec58d0b12 0x3c3c50c809f04ce 0x2af427284e9072a)) (q (w 0x3aec0398921107a 0x1bf43fc88250716 0x204c2ee86bf0f3a 0x43c5978931102e) (w 0x22ac4498869114e 0x34622eec03510f6 0x2e843614abd8cca 0x234735802d17b7))) (q (q (w 0x60c17a85dc9d6f 0x17767c2815b035a 0x1cae5768f370e55 0x356c452877f1bfd) (w 0x126c1cf8775102e 0x1cac27184db09be 0x21ec7c281830bba 0x3bc41ce45dd835a)) (q (w 0x3adc239846d1742 0x14bc5e24dff80a6 0x3adc5a384de9d6f 0x240c1cf83a107ce) (w 0x356c452845b0886 0x21a40c588511bfe 0x2964412817f1ede 0x205c3ce87d10efe)))) (q (q (q (w 0x1aec45588a71262 0x25721d0c18510f6 0x2294792845b04fa 0x15640298dff0a4e) (w 0x3524434818b10a2 0x15f44558f8d1ede 0x3e142ee83a1030a 0x248438443a1835a)) (q (w 0x1bf41c5807300da 0x24c440b86bf0f3a 0x22b22eec10f165e 0x149c1f083ff14e2) (w 0x1e742c484bb0a5a 0x1c2659887c31262 0x3d2a490c4e313d9 0x177445389210e12))) (q (q (w 0x1aec17a818310d2 0x2c04b889310f6 0x1b0c79581628e13 0x29c6015802d1742) (w 0x6e402c838102bd 0x29c407783270656 0x62c4288b478172 0x5f47b78d4910d2)) (q (w 0x22ac0058709030a 0x56c0d68f850afa 0x68c07743a18742 0x2e453847098172) (w 0x112461888ac94e3 0x3cdc22888a51876 0x1fe42e8893d0976 0x17dc5e24c319026)))))))))) (q (q (q (q (q (w 0x145c289857f0c96 0x17de27484e50ba2 0x17dc45384a51a31 0x136c1cf848f0b72) (w 0x1fe461884e309be 0x205c40987d10f2a 0x22ac2e886bb1262 0x37fe07d804d0012)) (q (w 0x14d4434811310a1 0x22b22eec0970bba 0x229c49a8cbb1eb6 0x3cdc29688a50bba) (w 0x2c435d8aed0976 0x2c44a08b310f86 0x21ec17a8dff0016 0x1b4a2eec8ab1126))) (q (q (w 0x39ac129802d1742 0x11443088091011a 0x24c43e8895d1b2a 0xa0413f83249bff) (w 0x24cc16d86811bfe 0x35c2e882f51476 0x24c43e88a59104a 0x144a6ffc8ab10f6)) (q (w 0x37fc27185811722 0x21440c288170f2a 0x214409088a70316 0x3df47b788690316) (w 0x62e2ee80fb008a 0x4dc384802b131d 0x263e0c281811ede 0x4746ffcf1110d1)))) (q (q (q (w 0x263c4124eb7824e 0x28ec3e8831714b2 0x2c44a08eb71262 0x17442ee818b0016) (w 0x23a0c5c87b1156 0xe822eecb2d1ee2 0x3e140d6815b0316 0x29ac0dc415b915e)) (q (w 0xd841bb837b0456 0x1c0c4f0418b8456 0x15ac03d84650a5e 0x1e7479b893d15da) (w 0x17dc63943a19262 0x138c4a0848f09be 0x43c00786bf0742 0x1f444498b2f0716))) (q (q (w 0x205c3ca86fd1262 0x2ffa1d0c8130ff2 0x33a42fbc4df0e5a 0xe84453872b09c6) (w 0x22ac43488130ff2 0x98401a80090d76 0x8bc73a418b8316 0x3e140c1818a8e07)) (q (w 0x22aa0c5c15b035a 0x24ac0a4472b9862 0x123c4498851114e 0x454095872b1282) (w 0x2292395c04d0252 0x27a4228845b12aa 0x47c42888a70a6a 0x12942fb498f8262))))) (q (q (q (q (w 0x1fe461884e31282 0x21a41d08813114e 0x263c01a80091156 0x6b47c286bb0e56) (w 0x62c026815b04c2 0x31240e68c0e8317 0x6e21d0c00b0586 0x28640dd80e71c1e)) (q (w 0x2094770844d073e 0x15ac18b8451114a 0x1e747a6893d1e6e 0x17de40987f91262) (w 0x250426f872d1f05 0x2c2fb84e318a6 0x17de45588130ff2 0x56c0d68f850742))) (q (q (w 0xb0c1b143a18316 0x3c4c453472b845a 0x46c4a08aed0e5b 0x62c00580b1025e) (w 0x6b42fb83a1035a 0x37fa0c5c18b02b6 0x37fa1d0cf7d1d12 0xb8c0c2817f1d0e)) (q (w 0x14922fbc2cf05c2 0x34bc7a6498f8ab2 0xc3c0dd83170b7a 0x1fe42e885f717fe) (w 0x2f6c0dc4b2d9026 0x16f41cf84df09fe 0x35240c281bb039a 0x2f6e7b78dff0afa)))) (q (q (w 0x1614328827d04f1 0x2f6c18983171e9a 0x1f443fc8b2d1df2 0xe842e889311026) (w 0x6140bf8d491ede 0x5fe00588ab0afa 0xc4a1d0c37d11c1 0x6140be8ae717b6)) (q (w 0x25046298f82965b 0xc9c7a68bdb09c6 0x204c3fc8b2d062e 0x6140be8f6f0ba2) (w 0x5f46ff83a11156 0x6b47c2817f0012 0x5fe0c5818502b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,220453289410566),(20,7969898751338826858631),(27,4612122900030191558685),(47,12416393279),(76,86744375574962615928217629),(81,34456525915544701768908806),(84,8117414157133615882380),(91,10183021592041931055122),(94,7859258829188887683219),(115,837765749569536138),(126,1841989291971141638),(127,309519165923789313519502458912),(153,837756402579759239),(155,981886983952629915),(156,123709286916303),(164,12765583798204147130397),(173,5030631862444458167543035702550622),(189,87971601817747),(191,41210936217145000570642785527986397278),(197,41210936217144999832714471385328238624),(206,516155),(213,4908912642394062560263894121037871),(214,5030631862444457987391902171512895),(216,222104838832168),(223,13208413748962376736809),(228,10847144907794660253719),(229,911198831170329092483483123760),(240,614090803558139169737283010694),(241,343045836893947557797580238997572656939142),(253,15637799081),(284,9298240006267967193133),(289,3948026602577765720090),(292,128452353101016640017219596),(296,130304208887976),(300,5111711970866114490478215791067284),(302,138554573168781),(303,1589827849979445286),(306,3288653839),(313,96768768688167),(322,19109822912278910582534009236425588762),(332,1139539913509134509),(333,95),(344,17531416866987303042629638),(346,113813010128967),(363,921139219441970303187357958226),(370,941344690761965702),(401,299606879753503323454850826265),(402,2103172047373022330904),(410,12416442431),(412,8634062630277010899082),(413,120410080493651),(419,842274847224881318),(421,1414163272303001642),(422,1414163272303001626),(423,1414163272302936090),(424,1414162721943142426),(451,129204428857483),(452,28413151371721600143843357),(453,10551947470165694996494),(458,3099404326940413845510),(464,76471457997153916479946886),(467,1837524727892598790),(490,9150666052577504313512),(491,12550660230),(493,1135026963334570077),(500,8486321992267675230262),(502,12765628834200420605963),(503,32039633624114613744893962),(504,67797402372312750923445173886997069834),(517,842274846687953050),(526,27505977261052074471448593),(537,131951059410991),(561,102815075917958),(579,1008923428546789520),(580,1080987069898670224),(581,12987016787981905813536),(582,8855446083207043825808),(586,34760196392132542531362845),(605,20605488388512722794067303033911885856),(607,29319919523412165397839901),(610,1103511116020621519),(617,1139544310682984601),(631,4427619444241717592088),(638,16711803081),(641,123709622419609),(642,104576031436796394391986205),(647,111829881506892948152139803),(648,492728548786953075409384194062),(653,133055739748507),(660,986403780672307293),(670,1837521980522823709),(672,12282380345),(675,37480131907821365445066780),(680,139103053766856),(692,1135030266232520860),(693,106389641527148872540094481),(696,4612208489316584243260),(697,8929066396625633763474),(698,10551974491763392094230),(699,12765628834750780792858),(700,86441553675605619815735313),(701,1099011915513651410),(711,76473487157030168680571050),(718,1085481321395085451),(749,37783396483989687744757812),(750,69520909257093994834395270),(752,36271648864101102147436584),(753,891425031574052344718489616454),(756,136904701657289),(759,1080992019110232231),(763,4908803691883431086592124913459233),(784,7707625169460437423097580949741640),(785,37480722275689318188646444),(791,102816082665626),(792,1058458625931321514),(794,102816753819818),(795,8892375592454766067885),(811,1135036313881682090),(819,7708172398800109287982643586490397),(823,1080977169931051089),(838,931043344219167655751412547668),(839,15089954596491553226758),(844,1139544311555645621),(859,131957033476281),(863,29319919523410516331724826),(865,76472675437228434505547921),(867,9335146991469098057834),(872,136355885326525),(874,106389936675052950703570969),(875,28991799358),(883,213856219643910),(884,37783101309053563100954672),(885,216055242899462),(886,1139513522008596634),(887,218254266155014),(888,213308745809960),(889,222652312666118),(890,224851335921670),(891,224853617901608),(892,128658296430691),(893,3481969),(894,3514655),(895,3547451),(896,2535581007247571375893920432644156),(897,1058470171944280203),(900,6789108968389117878408),(901,3350807),(902,3547417),(903,27202970889757340920266758),(904,3350811),(906,11437526291494759424041),(907,3383583),(910,9150593952648576835612),(911,3547423),(912,337597329574430211664341890452043625398302),(913,218256548134952),(914,220455571390504),(915,3187043),(916,3187015),(917,8670811988390866796691),(918,119857237205085),(919,3350823),(920,17531343052985563827470346),(922,3350827),(923,218258695880776),(924,3023151),(925,20334755902),(926,1906744597028558015456429025345550),(927,279805883901564223847603159054),(929,111838847155988107243610210),(930,76171477315286115515064503),(932,3088695),(933,3449143),(934,10588710352276196474902),(935,3547447),(936,9298276032309361516649),(937,123709890977992),(938,423371354281492506),(939,544759813427198308464242081834),(940,32644945066126123295170586),(942,13872496542762679066649),(943,136355885244595),(944,4206317070399232958482),(945,3099395317538511470598),(946,1824026575072108616),(947,4868357726708106529163214493966366),(948,1090000867430719627),(949,224306009833544),(950,127006948868234),(952,1837511533753065478),(953,8966135536155247419546),(954,9335038906177552965786),(955,71032730812578761746538634),(958,3481935),(959,3514703),(961,3187027),(962,1801502528748806162),(963,2842959),(965,101716973535290),(966,13356005721448725102666),(967,2842911),(970,3514715),(971,1085496717980950733),(973,11585118278274758623261),(977,3023201),(978,126455515504777),(980,36573880323514957748928556),(983,4198958953514868380447751885160486),(984,1058470170803527855),(985,2941263),(986,3481959),(992,3383659),(993,3416427),(994,3481963),(997,1058466873409667279),(998,37480832969660159670714408),(999,1035943925054292115),(1001,13651153631026661179442),(1002,1843320),(1003,8633918497494601515146),(1004,1053958323832209555),(1005,1058442681200779430),(1006,1035929630799093894),(1007,65289669010057027776749704),(1008,3416435),(1009,3449203),(1011,1612407420834603046),(1014,13355924648406880313355),(1016,37783101309054662612598832),(1018,115461137359001),(1019,123703447691379),(1020,3449191),(1023,109411771653769707727052827),(1024,9298276025712023183453),(1026,37783396492988639789695036),(1027,423371354281426970),(1028,100617260753031),(1030,3579091739248066953278),(1031,3383667),(1032,4612208495364099768382),(1033,28186492990),(1034,28454928446),(1035,28723363902),(1036,133605831188693),(1037,7140022261010161706769271583637536),(1039,1053944579131260967),(1043,1121523314097201318),(1044,9298140877039728304144),(1049,9298275989428407902297),(1053,614085966194320428728758779936),(1058,69518842685763405895426071),(1136,6936818045460759527558),(1140,329432214262663512199737666506783631605791),(1143,41875712504042078660083253263066447928),(1146,9335146978823103701131),(1148,133605361385670),(1149,10603716663),(1150,95667176218673),(1151,14832836817),(1152,13893189833),(1153,12322934001327489499150),(1154,118761484574924),(1155,1135037413930393772),(1156,58491143595840572172175143682689450016),(1157,3383655),(1158,9150621011627119288416),(1159,9150621011629736509529),(1160,113813212446865),(1161,3449209),(1162,13355924648408021327914),(1163,1697919188905623600),(1164,1094503917638443206),(1165,954876934013632657),(1166,14564294809),(1167,299616552193190518950048956448),(1168,14698045529),(1169,299616551934922587820161171488),(1170,13872496542763753201752),(1171,2892063),(1172,279803768724178316658479456278),(1173,23287545918),(1174,309513421755069538678564274207),(1175,3468267126628559273998),(1176,27716730942),(1177,36574286196931022201487422),(1178,1058466873409683663),(1179,8966176068551625236614),(1180,309514329630133963354976542737),(1181,23690199102),(1182,3579091737048506679328),(1183,36573843430029008950460454),(1184,1720409),(1185,1751932692720738310),(1186,2892091),(1187,3099395317540793450536),(1188,4464634535077439062072),(1189,34760565381074805980643366),(1190,8966153550553756844166),(1191,74962367014719950362837190),(1192,133605428519114),(1193,1892559),(1194,114363102093451),(1195,2039904),(1196,129204361674891),(1197,9334894775043940892811),(1198,36574175471425634928410672),(1199,12215107647),(1200,116562259992721),(1201,71334740879533037279838348),(1202,133605830647955),(1203,129205167055014),(1204,91277699689437103546294314),(1205,133603213639863),(1206,2039932),(1207,1094478076094898346),(1208,2482463),(1209,100616522227758),(1210,13208693013371295645766),(1211,279803768576604378913216659487),(1212,14564352207),(1213,11142315338119512449038),(1214,1044962120431952007),(1215,1094477525801844870),(1216,123708951281809),(1217,15100797073),(1218,1135043461982617785),(1219,14020088512500382261301),(1220,4237642543515028428393852329292736487647207468),(1221,109962371203209),(1222,1712329),(1223,1139531116342124698),(1224,1085484072322023622),(1225,8892366588004559020166),(1226,132502896615594),(1227,132506923163821),(1228,1906700021816972425492386522808334),(1229,10551974489564368805902),(1230,88521223381088),(1231,121504357154906),(1232,1044962122311065775),(1233,1139547611231568050),(1234,1843312),(1235,103912170799132),(1236,309517654397566396361548759069),(1237,3514721),(1238,990912328102027398),(1239,120407060603014),(1240,3383643),(1241,2892123),(1242,232760536037143348928926007322),(1243,3416379),(1244,2580767),(1245,707150362641645626),(1246,102814874558598),(1247,87421711761561),(1248,3121499),(1249,1013431426891784399),(1250,127007553347786),(1251,1139531116141191322),(1252,3481903),(1253,123709286916174),(1254,85770296074299),(1255,120407194820742),(1256,76171477315281164759933111),(1257,3800452647788931833870),(1258,3547439),(1259,96768768712843),(1260,127005875388591),(1261,1139531116342493384),(1262,3416445),(1263,102815075917963),(1264,213310893555784),(1265,102815075917971),(1266,842261101919944838),(1267,103366643826827),(1268,3579091739247529934880),(1269,842269349062525062),(1270,14698610835),(1271,102815008776326),(1272,8670811988390934077609),(1273,12550660235),(1274,12215238719),(1275,1062978718233223343),(1276,98416693690502),(1277,1139547611231699122),(1278,1094504467595583658),(1279,120407261962387),(1280,3383631),(1281,2892111),(1282,3416411),(1283,1094503917571162290),(1284,13960339657),(1285,108203104070562660382826534),(1286,1085494517078286505),(1287,3468402267056396288026),(1288,990912328639307915),(1289,127005875364010),(1290,15100354663),(1291,11678236735),(1292,13208413754460270542886),(1293,8633787858466026315806),(1294,8634085096041432768608),(1295,7969822202790015107225),(1296,102816149790859),(1297,14295441555),(1298,102816686727315),(1299,1135030266030686301),(1300,129206173802669),(1301,9298240006266692165771),(1302,623996742166819330510323900585),(1303,127007553347719),(1304,133605831123122),(1305,6494024117452704669832),(1306,113810594660487),(1307,8486484158686758821927),(1308,3121515),(1309,4464580491881910616120),(1310,13893156945),(1311,102816753819802),(1312,17833685210871661313736710),(1313,1918659564040838266886),(1314,32340684347767820887670790),(1315,13208332681418425950255),(1316,91277847263391892178780174),(1317,1612380482732572742),(1318,1053944579131490442),(1319,132505379938511),(1320,3121467),(1321,14020088509751603503133),(1322,129207784136843),(1323,129207314800838),(1324,111225640025575111036100625),(1325,1139543212648317098),(1326,109413219557511),(1327,129205167063215),(1328,113811333128327),(1329,120410080764051),(1330,990912328639144083),(1331,833266548525621383),(1332,12685009069),(1333,11745444009),(1334,109411771653779054783848495),(1335,132505044328583),(1336,626446022704158281875865084041),(1337,3948026603128125538351),(1338,309519165923708230582120095758),(1339,4206235996809310306322),(1340,1693488158186602552),(1341,14020088508102268911676),(1342,106389641527148872540086289),(1343,136349642858551),(1344,123709152682188),(1345,15101239506),(1346,1035943376842064055),(1347,126457931743366),(1348,14698143878),(1349,133605361270938),(1350,13577366650333239574576),(1351,116008879734918),(1352,15503843530),(1353,15101190345),(1354,1058469622188712090),(1355,14094229639),(1356,116562125750471),(1357,1914089222441615402),(1358,1058469622188753101),(1359,14832779468),(1360,586835264369383258416033947662),(1361,132505044336841),(1362,104576031423285595711594522),(1363,14496882823),(1364,1035928531555958918),(1365,15503917257),(1366,240187873930720264126225162266),(1367,1261598),(1368,1720521),(1369,120410617782426),(1370,14698143891),(1371,1080963428250878096),(1372,15101239494),(1373,15101272268),(1374,69520097640890996618215539),(1375,14094557319),(1376,115462613647498),(1377,136351858401432),(1378,102261762416683),(1379,129755929460842),(1380,1135043461982617789),(1381,121510196502728),(1382,133603213631654),(1383,1094477526070542490),(1384,133605428519066),(1385,1099011914909311159),(1386,101716906573991),(1387,16309248216),(1388,1139539913039519898),(1389,13691830425),(1390,309517654766501283884396142621),(1391,1058466322915647686),(1392,995408229403074696),(1393,1094498968359362743),(1394,133056142303399),(1395,101167352160403),(1396,73448995856160252103032966),(1397,37783396492988639521259576),(1398,3579091739248066805792),(1399,86441110967250403264249873),(1400,3948017612972844769342),(1401,4612122917624525439038),(1402,16711950546),(1403,8634067138824709456076),(1404,104576695564619044209549341),(1405,1135037413930541228),(1406,7505387856700126030729720984199195),(1407,109412682498185),(1408,123709890961565),(1409,10551947470165694996502),(1410,8523206506205483950226),(1411,134702725243050),(1412,240186966941153587736965496854),(1413,86441664356061815668711446),(1414,4929066278123741773621262914387994),(1415,15503868111),(1416,12765709902292852490266),(1417,1013413832088191132),(1418,29319845736440270149648410),(1419,32039412254177976394006534),(1420,1139539913509396685),(1421,1139539913509298381),(1422,10671562897),(1423,13577312604388663763017),(1424,120407261962397),(1425,13577312604388730871887),(1426,7453250304037310570635),(1427,623996742166801316111747072139),(1428,12987052816778052313120),(1429,106389936675054052161355801),(1431,28413114347620815381717014),(1432,27918057534),(1433,37782510954694209008042013),(1434,4612122917624927993888),(1435,1855551773738893372),(1436,56221766037669437796352171),(1437,423370803921633306),(1438,12483739711),(1439,3468267139824309649430),(1440,896342341883292443312474710090),(1441,15975159621249294188566),(1442,109413756493959),(1443,626452974138315041784917549201),(1444,240187873635572358946872336410),(1445,13208413754460270772294),(1446,100617193595046),(1447,1121523315976364201),(1448,1121529913046130869),(1449,1040455772629491847),(1450,16712114386),(1451,856725842479575808657630912538),(1452,9187573047676185796786),(1453,94904624852840169098043423),(1454,7674566194725924208775),(1455,1121529911972389045),(1456,12765561280205473407007),(1457,1058466873409683661),(1458,2072688),(1459,1135028616763613340),(1460,9298276039463033012434),(1461,37480722275689318188646449),(1462,1967626492089843368627883596832785),(1463,1058472370967634059),(1464,8707921672962785788108),(1465,981886983818403975),(1466,133603012305043),(1467,120960976576539),(1468,15503868039),(1469,3468267126628559306774),(1470,842273747646120104),(1471,12550660253),(1472,9298240006267967611082),(1473,76171292834334579537576138),(1474,9298240006267967471818),(1475,15100797081),(1476,1058448728715903115),(1477,37783101309060161110409278),(1478,111225787599529900205940815),(1479,76171182131347190535807180),(1480,1769555),(1481,12765709898993713274909),(1482,3039579),(1483,544757697290793403921059741836),(1484,1720391),(1485,827042477460491789297842208840),(1486,4169401060405654708286),(1487,931039717331005828323848421448),(1488,139103053611165),(1489,1666456664415027250),(1490,113652604392412726822567977),(1491,14020088509751939129436),(1492,14496194631),(1493,990912328638898323),(1494,127008761110663),(1495,15503917191),(1496,76171477315286115515269330),(1497,1094504467595583690),(1498,139104530219221),(1499,133605831155925),(1500,127558852616358),(1501,1139544311555596466),(1502,12322848430735546228806),(1503,130305953980587),(1504,7674768884197953249416),(1505,120410684342406),(1506,61147003124512628533347499552801423432),(1507,1769543),(1508,1630361895557636173),(1509,828762948495360138),(1510,1040450275407184076),(1511,309520072249205632218914324512),(1512,5111781311830288951751681628160156),(1513,114852565094406983399596124),(1514,1094503916765421707),(1515,1058466873409224843),(1516,1058466873409495179),(1518,9150666051479267508390),(1519,9298276040561604878514),(1520,986391685037965469),(1521,73450951463264434129682638),(1522,8929066404872709161106),(1523,14497161351),(1524,846779546028187787),(1525,1058449279075721355),(1526,7748434238013682426003),(1527,9150404784419448447030),(1528,13577366650333038387277),(1529,355810211233259542),(1530,1094478076094898315),(1531,7505115548279416301732401911898201),(1532,1094477526137757862),(1533,121510733349021),(1534,8560329705972183711912),(1535,1089973376687325330),(1536,1089998115900416135),(1537,1085496717980852429),(1538,16711885004),(1539,71032730754029767500349595),(1540,8929070911221921120426),(1541,4280162592940142247998),(1542,911193692718559914615343013959),(1543,102816619479187),(1544,7969817691493806317713),(1545,9187528014429362528439),(1546,842273747645841542),(1547,1013430327245922507),(1548,8966176069101918019757),(1549,1094498968963309715),(1550,8265123232005697019962),(1551,86441664338046867269173273),(1552,130306826453197),(1553,986403230916870298),(1554,1094478076094898330),(1555,1121529911972421813),(1556,127558852821199),(1557,1058466323519676623),(1558,9335110971468507898056),(1559,8670987639222433071242),(1561,117108257144966),(1562,14497210503),(1563,986399382491603098),(1564,15503917263),(1565,129206576603275),(1566,76473708738656327737770163),(1567,14020088512500852293692),(1568,7261360160768925166130698052501575),(1569,1622099),(1570,8265136760399987286172),(1571,13960339531),(1573,36272091640008665385730100),(1574,121510599155912),(1575,14496784531),(1576,7707625170669437038695704552898632),(1577,16309223571),(1578,136905506963669),(1579,1094495119531794579),(1580,129206509478033),(1581,1058460275534569670),(1582,851282596369686674),(1583,13893156939),(1584,1094477525197996179),(1585,1040455772629557383),(1586,1094495670428213395),(1587,1089990971155439762),(1588,127007485812883),(1589,500916249596007452945182734355896176640080),(1590,9150666051479267909830),(1591,130306356682952),(1592,34155991763780352463994912),(1593,13208765039629923311714),(1594,13577348635934461657136),(1595,8965964399367460831366),(1596,995415928669298886),(1597,264948488215860274008162517009),(1598,309520072249178594676352221213),(1599,1117024664621359281),(1600,104575551798932480008347677),(1601,8375664079363223412871),(1602,1085496716369977514),(1603,846779546028163211),(1604,15101116569),(1605,1058448728716075162),(1606,1094503917571096746),(1607,14020088505352482938909),(1608,986404330763673735),(1609,1695879),(1610,132505044336785),(1611,851283145454321821),(1612,103916399558813),(1613,1842004685268148230),(1614,1824007878944710662),(1615,123709890822301),(1616,102816485294234),(1617,1139531114798727325),(1618,6752310038238331609151),(1619,127006881423459),(1620,132502896590993),(1621,1058449279075868826),(1622,1085497816351367338),(1623,1094503917571219669),(1624,13872514559911175979096),(1625,1035927981598785670),(1626,8671005642625087791238),(1627,109413152407687),(1628,124807925784691),(1629,120960977551507),(1630,1044962122311000233),(1631,1053962173465280650),(1632,240188780772735502628699062304),(1633,986399381686542483),(1634,8929066404873044705419),(1635,1094478076094660755),(1636,7674741838960152158348),(1637,106691282672723124969152526),(1638,128106460790951),(1639,1121529913046163637),(1640,1040428282691272873),(1641,103366643761299),(1642,86441553689108172293513230),(1643,136902486712486),(1644,8633787863964255625246),(1645,1008893188419747873),(1646,114363102478471),(1647,13960339591),(1648,1139531116342476954),(1649,127008291569818),(1650,1896072624640639014),(1651,1121523865061097589),(1652,16309248154),(1653,1135011021960126620),(1654,111838847155988107243642983),(1655,120410416431258),(1656,8966135548799832473746),(1657,136901480038553),(1658,1094498964667973766),(1659,1053944579131490459),(1660,14020088509751536091181),(1661,1035948324644085894),(1662,133605831172274),(1663,8966135553747634798738),(1664,1080994218401956011),(1665,127005942538415),(1666,120407194681478),(1667,9298212923639857995875),(1668,936862534161784971),(1669,8523413689381267292294),(1670,8486326528306117238918),(1671,14295883911),(1672,1135039063399309484),(1673,127008761307302),(1674,127007821758663),(1675,1666447868322136114),(1676,73148498426729119146459270),(1677,309519165923789295375412863002),(1678,129204025663563),(1679,1878064824006098994),(1680,3468267135425726201894),(1681,11437499272096421175334),(1682,127558852665510),(1683,1908937),(1684,1067464173972308107),(1685,76171182131347190535766170),(1686,76171182131347188388020378),(1687,729159),(1688,13651396827605965365330),(1689,9150593983438795636888),(1690,14698143883),(1691,13892198475),(1692,11585118260682304167978),(1693,30829600828698431366184966),(1694,1040423333815083071),(1695,9335174031210079281335),(1696,129207784546474),(1697,927828394320977935),(1698,13577312602188029493265),(1699,1950091627960090650),(1700,123155906691105),(1701,134156727894235),(1702,102815075917981),(1703,106390084249006641569333277),(1704,1085496717980573866),(1705,12215124031),(1706,23575750664013640577925126),(1707,113257281757265),(1708,13577731441903123890273),(1709,113260301246479),(1710,164378196393990),(1711,17531121683048928624328710),(1712,116012168577171),(1713,986386185264988307),(1714,842272098110234792),(1715,96768433111086),(1716,96218878656624),(1717,1612404122232569894),(1718,65893947393870761792094364),(1719,9298276030114432434290),(1720,11812552750),(1721,12322906976431257542726),(1722,1094503917571063974),(1723,12483674175),(1724,1094501167113855110),(1725,127005405601927),(1726,1094503917638443174),(1727,101716571013289),(1728,842274846889312426),(1729,96768768680071),(1730,1035952720878821511),(1731,123709286916241),(1732,136901614297260),(1733,1085466478122492072),(1734,132503232192687),(1735,1085496717980590253),(1736,1058466873409249419),(1737,129758144512139),(1738,13577348635934797389872),(1739,132503232192657),(1740,7969898751338826858641),(1741,3948013103325701980174),(1742,7490215850328657715346),(1743,1896078671618916402),(1744,8043492043707663343646),(1745,11585037196439035723823),(1746,132505379938449),(1747,990912328639144093),(1748,599232500292505204447992463560),(1749,1117024664621359272),(1750,13355929156955920621615),(1751,9298140884736309698590),(1752,1094503917571219657),(1753,1121523315976298665),(1754,8892393620047616409769),(1755,614090803558139179633424580776),(1756,5030631863957386563715866889134251),(1757,9298276039463032774834),(1758,132501755133982),(1759,6863017556719449718930),(1760,981901830581215370),(1761,8671010170416454492330),(1762,133605830836371),(1763,321263112565330333312722423503567937839244),(1764,129207314809039),(1765,123708951314577),(1766,918845935957803149),(1767,1058460825156141226),(1768,123709890978009),(1769,1062978719373934731),(1770,9298276039463032750258),(1771,8929061901823173083271),(1772,8302025743848803926161),(1773,13208386729564038815782),(1774,129207314800794),(1775,76169927396920719559073873),(1776,9298240007368015610001),(1777,13872496542763753201720),(1778,100617260621887),(1779,1974368),(1780,15089576277628300705802),(1781,828762948495466634),(1782,990912328102273181),(1783,1058466323049701515),(1784,1035946675377078406),(1785,76171182131344440615600298),(1786,133602945056915),(1787,13356577678601401155626),(1788,87421711769690),(1789,96768768565387),(1790,6899906535768945041562),(1791,86871888371745),(1792,87971601817739),(1793,6899906541816393212043),(1794,16309248089),(1795,8707921672960638042284),(1796,842274297670369415),(1797,8265069165717538734161),(1798,114363102126219),(1800,114852565094406981922807837),(1801,1837537373954220104),(1802,1062942976655351883),(1803,111225787599529898527817745),(1804,139100906021032),(1805,127558852329607),(1806,1053969871388590215),(1807,66800641758581733673123996),(1808,842270998598623371),(1809,76169300347255247863120028),(1810,9298240006267967250602),(1811,120410617364555),(1812,114363102224523),(1813,1040434330609311916),(1814,13208413754460270772262),(1815,11437499272096421175318),(1816,1139513522210095258),(1817,3357663246472329019406),(1818,133605361016971),(1819,846779546028318867),(1820,8486430115490425069607),(1821,981870484633411611),(1822,708167594684214036332414230542),(1823,8265123242997524987979),(1824,1085484072456224913),(1825,1562812299193499698),(1826,711654509138894875),(1827,126034464712438064106168349),(1828,133606300934345),(1829,133605361328329),(1830,28454928443),(1831,86441664356074460052430873),(1832,115460466360455),(1833,9298253512116429856951),(1834,1135043461982658745),(1835,8966176086144348184711),(1836,1085496717511073962),(1837,8265069139324829949967),(1838,10588994098295986184221),(1839,41875225666782005104206695762565955729),(1840,10603716655),(1841,102816485187731),(1842,747786514375139103323181146126),(1843,1080965627274182828),(1844,109412398870107956040917039),(1845,72543223806133317556904076),(1846,1099011913835569335),(1847,14496981139),(1848,133605360918667),(1849,8634085101539662078048),(1851,9298276039463032807607),(1852,222109000056931),(1853,1085494518957334697),(1854,96218878451851),(1855,15089702393262884872232),(1856,9150666051479267565734),(1857,1842038771873669164),(1858,123707608785053),(1861,1914089222441812010),(1862,106390084321065885076029457),(1863,1058466873409659027),(1864,36573585112556085078188038),(1865,100617126535303),(1866,120410483581067),(1867,299598718729367594470465421318),(1868,37783101309056862575353898),(1869,1085496716705767594),(1870,29319919527915215470723089),(1871,63145347823023719496319548222385512474),(1872,1751930493697449994),(1873,117581244339748101895807014),(1874,12987052816778924777545),(1875,3911169165217732329512),(1876,8195009592078595304595239553302568),(1877,1823983689688825871),(1878,8670987648569691422859),(1879,104576031414278396255363103),(1880,1062978718233125037),(1881,129206173704365),(1882,129207314800711),(1884,103916131229862),(1886,27716730939),(1887,101167352111273),(1888,5111711969958903526859538026406028),(1889,9298140851200600817696),(1890,127558852329543),(1891,9298001285247925452954),(1892,11812519982),(1893,65587804796825131381162010),(1894,66497856824778177679360139),(1895,129205167054887),(1896,1058458625931436205),(1897,96218677125232),(1898,62266099888711475753386006),(1899,7139947984606808248101965163397137),(1900,96218878656657),(1901,102816082665617),(1902,708130115142863273691581767702),(1903,100617126535337),(1904,100617059377297),(1905,113259361722383),(1906,65891069291908865890451487),(1907,806196014372839450),(1908,981871590655615111),(1910,981886983952621703),(1911,66498483964537087903039633),(1912,66498779112442267255906444),(1913,66196547657538609962229900),(1914,6789217058629136621704),(1915,9335147005211651268781),(1916,133602945179801),(1917,842259452384067718),(1918,1044962122311082153),(1919,4243174508307478405146),(1920,1116994424628740273),(1921,8634098644228005576842),(1922,9298240005716868702286),(1923,936836693155217457),(1925,9298212975316300472413),(1926,37783396492990838947332158),(1927,132045178640181866207150280896558869397519),(1929,85768417288283),(1930,986391134678106251),(1931,98967926169768),(1932,108203104088588605979025455),(1933,931005871798913197877985361976),(1934,931005871798895159290219675704),(1935,7600896314764337471503),(1936,708177872841491411418101317646),(1937,87421711687819),(1939,133606435201243),(1940,83569393541151),(1941,1139514621117661341),(1942,7140032164530180630235459468591136),(1943,8154384211972057038987),(1944,47525012526609311545001972842673471519),(1945,465519862336850895076083253388),(1946,9298276039463033053394),(1947,34155733495850322625019936),(1948,76171477324293313964662969),(1949,87421711761553),(1950,127008828440743),(1951,1117024664487215311),(1952,9298167940976811344081),(1953,9150593986187239162008),(1954,8117553796212875042955),(1955,73148498539327906729353390),(1956,1058470170803527819),(1958,36574175471425635465281592),(1959,8043618171433854951451),(1960,3874072990348069928984),(1961,34155991750262405615443985),(1962,71032730817082911062605962),(1963,111225787635561995961163824),(1966,37783212016547850399481918),(1967,1040455771018895529),(1968,1040445323779063942),(1969,1094495117786865803),(1970,716158662213771398),(1971,11585118260681968443421),(1972,41875712504037242514240564064210632764),(1973,990912327095394387),(1974,729171),(1975,86871619936289),(1976,1035923583015133318),(1977,6899884019420209848474),(1979,623996742166783301713237786778),(1980,8486344547653704114310),(1981,37783396492990288990027836),(1982,1302561),(1983,343045836853370346192603097219632787628065),(1984,76171182131347190535807123),(1985,1089987120784138406),(1987,8486344547653704040582),(1988,11678203967),(1990,10671570977),(1992,842274297670090886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567365,get4 s2567365 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567365 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b44538aa51149 0x113c307848f154b 0x16ec1cf85a109c2 0xc5c18981bb0b7a) (w 0x9f413985bc965b 0x161426f8651073e 0x1fe45968f4d09c6 0x205c40987d10f2a)) (q (w 0x48445585d11262 0x1340258f7d1bfe 0x15047a6427381f6 0x2bc05889411156) (w 0x6b40bf82730016 0x2320adc18b02b6 0xf41f7417f805a 0x56e0ad88ae8317))) (q (q (w 0x59a0d6c40119dd 0x28453b427385c6 0x2bb47b6851287df 0xcf22c2c8170f2a) (w 0x2d40e682e901ca 0x12a45ba8c53062a 0x56c4594b2d858e 0xe642608df082b7)) (q (w 0x35447114bdb895a 0x8c452d836306c2 0x312636d83da9863 0x138c0818ced10bd) (w 0x1f8c6248aed0b0a 0x204c0d588e90ff2 0x6ae0b58a1710f6 0x32a4145846b00c5)))) (q (q (q (w 0x2294510844b00a2 0x18e11583e107ce 0x138c3da87e30e85 0x145455687930f22) (w 0x168c29a810300c6 0x22ac4588851115a 0x216a031c5af1862 0x40c42c885f19da)) (q (w 0x3c4c576858509c6 0x18c40987f90fc6 0x30c40d585af1862 0x18e2d78aaf02b6) (w 0x2cd43a1c6db1169 0x23a60b58a1710bf 0x23a43a186bb17ed 0x56c50b88130fc6))) (q (q (w 0x22b2474caaf02d6 0x30c645588b119da 0x56c5108a6b1b15 0x18c474822b1c06) (w 0x18c36d8b2680c7 0x195c13b406382b6 0x18e03188a691d3 0x3126299862113d1)) (q (w 0x102a676c0631f0d 0x28940e6805f1586 0x33b4031800b181e 0x1cae395800a9c1f) (w 0x388e4588aeb1169 0x22ac458894b1159 0x137c743c39f1ceb 0x303c0dd8e2309c6))))) (q (q (q (q (w 0x2c36d8a25062e 0x56c676872b1c1e 0x1b6c7bb4ced80c6 0xb141b1822d0b5a) (w 0x56c6768f871c1f 0x674449406380c6 0x21ac4df883e99db 0x2cd445a4e8990a6)) (q (w 0x2f6e5ed8a869d6f 0x18c75dc0091a31 0x21cc4df88469dd7 0x6ec743844c9e13) (w 0x24f42288bdb17fe 0x138c6184e878012 0x204c3fc87e31d0e 0x182a743c06319da))) (q (q (w 0x8bc201844b195a 0x32b6275883c8c17 0x3a1c305c60b17b5 0x240ad85af1dd6) (w 0x23b45ad88789d0f 0x35dc42f815a96b7 0x3bae784885a90bf 0x3c262c2810f155d)) (q (w 0x43c7448af11dd5 0x205c3ca81490b0a 0x2cbc04f8f0e9d13 0x1bf45ad88791e42) (w 0x2d6e36b86ff102e 0x3bae45a819d1669 0x123c5798c471d11 0x6744f484511282)))) (q (q (q (w 0x3bac45a853309d6 0x18c0ad86db1126 0x224c2998f089d13 0x1b6c45a80631aee) (w 0x19643064eeb82b6 0x8bc20183870896 0x67449d8f2c8cb3 0x3c261478ede9277)) (q (w 0x1612787c22f11d1 0x20cc0878f118a66 0x13ac0c18ef91072 0x32a4449819d1276) (w 0x1b6c0dc8659045e 0x3a247758f09132e 0x20e6031815b1d0e 0x2c16387cf0cfd))) (q (q (w 0x3a1e6768eb69277 0x18c74386db02b5 0x3a260ce8e749d0f 0x22d449888031891) (w 0x13a427285bd0d42 0x22ac0ce88130ff2 0xe7c3218e890bea 0x1b6c0ad84e309be)) (q (w 0x25047c181bb1126 0x18e0ad80631d0e 0x3bac0318b2d0015 0x73413a40639072) (w 0x18c45346a1851e 0x20e664388e080c7 0x302c428852d1ed5 0x6e2470cb3315da)))))) (q (q (q (q (q (w 0x21441bc83751e12 0x3e2441c836518fa 0x56c45685a311c2 0x3e1a470c8b11156) (w 0x18c4708b6f0e56 0xc4a470c8b10d06 0x1f9402f87b51496 0x22b42d1866b1816)) (q (w 0x2c5b78b2d9156 0x136c1cf848f094e 0x138c275883d09be 0x22c445a868311c2) (w 0x23860ad86db00c6 0x168c45684051785 0x1494293848f1816 0x2f0e3418aed0a5a))) (q (q (w 0x1f8c45888b517ee 0x23846bb88ab1026 0x2f0c4554bf780c6 0x2f0e45a8893033a) (w 0x123c1cf8f0f1659 0x20f4005894109be 0x2f0c27184eb1242 0x16bc45888b50d06)) (q (w 0x2f0e059830e965b 0x18c4708b2d17ed 0x2cb63e78d1891c3 0x23860ad86db11c1) (w 0x2fde1e683d101e9 0x2382593cb270015 0x39b2568c06315a2 0x2c9c1af84ab0da2)))) (q (q (q (w 0x381457646d1858a 0x2b44296806311c2 0x18c3688cec9893 0x1b6c4708ad11892) (w 0x6ac453406382b6 0x3e1c094811f10d2 0x25020d5c06302b6 0x6ac6bb8ec3165a)) (q (w 0x12441f287a88357 0x145416886a306e6 0x21443418c3f162a 0x229c45a88ad0372) (w 0x1e744d888ab1162 0x1e84489879f13ba 0x26541b9c3db0b12 0x3ec025811f1e12))) (q (q (w 0xf960ad81ab00c6 0x2bb402f8ac306e5 0x289418a83db039a 0xf9400580af0236) (w 0xdce0d5806301f6 0x161445343e59282 0x26541ed8b7d194a 0x2c025811f1e12)) (q (w 0x3ec1b983e50162 0xdce0ad81ab00c6 0x6ac004859d17b5 0x388a0d5c15b00c6) (w 0x33b400580af0a82 0xdce0d5837300c6 0xf6e00580b11281 0x6ae03181ab06e6))))) (q (q (q (q (w 0xdce09781310015 0xf9645a854310a1 0x484676854195da 0x2c08e85408da3) (w 0xdcc368854199da 0x1fe43f18c308da3 0x1b4467684e31026 0x6ae03181ab06e6)) (q (w 0x29547c3822d11d1 0xdce03185af0356 0x3aea368c12f0015 0x33b476148e186e6) (w 0x182c47048e986e6 0x56c0d585af0012 0x182c1ed88e88c17 0x25141a743db80c6))) (q (q (w 0x16bc52a85408c17 0x23864f6800a8a83 0xf6c52a854109c6 0x16bc03181ab06e6) (w 0x37520d5c15b0db6 0x2c0258b070db6 0xb145718ad30162 0x16b40d5806302b6)) (q (w 0x3074121885a86e7 0x24ec5548115053e 0x90e43d85ad01f6 0xf6e1b9885f114d) (w 0x90c36d8b5b1145 0x56c2c285330a6a 0x35dc2be806301f6 0xdcc43d81ab114e)))) (q (q (q (w 0x90e1ed84e909ca 0x3adc4aa8ed7119d 0x2bb43ce84511052 0x20ca1edc931127a) (w 0x229a2a0c1b91df2 0x33b41ed85411e22 0x12c7848ca9132a 0x1b6c03180fb0016)) (q (w 0xdcc0ad81ab0486 0x16b40d5806312ca 0x48436d8bd08487 0x12944e78ae30016) (w 0x16b4121896502b6 0x25aa121c0630356 0x279c51483850c6a 0x2c026804b023e))) (q (q (w 0xdce7bc82c50db6 0x2aa21edc1990301 0x3adc52a89410cee 0x12c3068627114e) (w 0xdcc6bb800b009a 0x18c0d5824302b6 0x32121b9c0631a1a 0x6e22a0c04d0096)) (q (w 0xbac0e68585932e 0x2c418783150cfa 0xdcc2a0800b015e 0x6ac121815b00c6) (w 0x20a626484da86e7 0x18a425285210ade 0x12c090860d0c4e 0x18c2be800b009a))))))) (q (q (q (q (q (q (w 0xdcc0d5824302b6 0x1b6c0f18a868c4f 0x189c05780b10cfa 0x6ac121806302b6) (w 0x3ce454341e386e6 0x2bc058867d061e 0x78c36d85410016 0x18c0d5824306e6)) (q (w 0x3e3450b406382b6 0x21cc2bb886a8357 0x15f46cb8d4883c7 0xc9c2fb83108487) (w 0x2442ee82431c06 0x2f6c02984791c52 0x15f46a481850016 0x90e7c68f6f1bfe))) (q (q (w 0x22c44538f7b1169 0x35240c28e5f06ca 0x1b6c1b9cdff0afa 0x37fc12180b91446) (w 0x56c0d58f8d1ede 0x3df4031424380c6 0x2f6c23c89548bbb 0x34342be8d490016)) (q (w 0x18c0ad82430bba 0x3de43768f7e8487 0x2a1a2eecdff058a 0x144c1f0848f192a) (w 0x30ea313c5331622 0x189c3a146ed88f2 0x229c434810f0c4f 0x56c5988a051126)))) (q (q (q (w 0x18c7c6857d1a92 0x18c0d58f8d0bba 0x189c45341ab8486 0x15f46a480fb02b6) (w 0x285c0318b31140a 0x6ae03181ab1efa 0x2474121c3fb186d 0x8946fe45dd89fe)) (q (w 0xadc2ee8c110372 0x15f46a4800b1552 0x3df46ff81851ede 0x189e4c788b48bbb) (w 0x2c2ee85f71551 0x15f40d58f7d1a92 0x3dc418945dd80c6 0x22d457583170e12))) (q (q (w 0x352445889210db6 0x37fc7b78a170afa 0x18c0d585dd1efa 0x16b45b445dd82b6) (w 0x14942958559080a 0x6140298ef3094a 0x37fc2be8d491ede 0x12ac1638bec8bef)) (q (w 0x3dbc2ee85f70016 0x18c0d58f7d1bfe 0x6ac7be8dff135e 0x168c48a41ab80c6) (w 0x22b42fbc8a50bbb 0x159242fc8b1114e 0x1b6c76088e99032 0x11e459887c310be))))) (q (q (q (q (w 0x2442d68ced08fa 0xe1c10482210456 0x3dbc0c28ca900a6 0x352414888ab1bfe) (w 0x17c51242218afa 0x22d42d18f0c90bf 0x123c42f88b1115a 0x1cac16183a1016a)) (q (w 0x3dbc00580b91156 0x1ea435143a19bfe 0xdb424784171282 0x2c44289881106d2) (w 0x12bc2998683100a 0x43c4588373116a 0x1fcc43488a71126 0x33b45988a051262))) (q (q (w 0x35240c28b4686e7 0x37fc7b7800b0afa 0x2c05c83731f1a 0x8841d08dff1ede) (w 0x18c0d58f8d1156 0x17c4331437382b6 0x5842b283970852 0x397c1c1805904b6)) (q (w 0xc3c25181cd064e 0x383c16380b5062a 0x2c05c83730db6 0x35246ff82910442) (w 0x6142be8f8d1ede 0x8860ad81ab00c6 0x64e42881931049 0x24a1b9cdfb0015)))) (q (q (q (w 0x136c511899301da 0x3b6148830f09c2 0x161c58884130f51 0x1e7450286890d0e) (w 0x24c459889491476 0x2c407644af8a66 0x35241488373015e 0x15f41108f7d1ede)) (q (w 0x56c0d58063030a 0x2440168e4081db 0x32a40298a331de6 0x383c1d042218522) (w 0x15f46a48dff0442 0x6ac0768f7d1ede 0xdce0ad8063030a 0x22b40158d8f0371))) (q (q (w 0x19b418b85a30e12 0x189c14f868315d6 0x129c05c80b50572 0x248445888130fc6) (w 0x8840058ced0b5e 0x15f46a48dff030a 0xdcc0ad81ab1ede 0x18c0768f7d1156)) (q (w 0x12ac16380b486e7 0x88400580b906e6 0x3dbc0d5818502b6 0x3df46ff857d1a92) (w 0x37fc4d7806301da 0x18e03180ed1efa 0x11e474a40ed9166 0xdce0038bfe8357)))))) (q (q (q (q (q (w 0x29321d0c19b0301 0x38ac167462783b2 0x1adc0da81b30622 0x12b455f42cf8be6) (w 0xd8a344c0071a1e 0x9ec43d46b78456 0x4e424e8a8090bf 0xb1c6e2492188d2)) (q (w 0x2a4c6b08a809277 0x264e1fd8520928b 0x29924cbc4c701e1 0x264c57b4a29894e) (w 0x2bdc20285209327 0x2a0624d81389477 0x21ea568c48f0fa5 0x2b2c5c04ae39916))) (q (q (w 0x29d258ac81916d2 0x128457b4a7580d6 0x129c19c4b2d8736 0x2d6e0958bd6968f) (w 0x23e25e8c25500c1 0x8ac6594bd79a2a 0x3076206844e97db 0x31a618c25d0c19)) (q (w 0x312607880f705d2 0x220263ec42b0c0d 0x15dc4674a7f94fe 0x101a642c8ed1186) (w 0x184c56e4c878846 0x229c45688a5116a 0x2b7614d88af10a2 0x21b44358af110e5)))) (q (q (q (w 0xa6c08785129917 0x32960348834992b 0x21a2243c4871e81 0x61e428883d030e) (w 0xa6c082836f1369 0xd1453d4d0d87ce 0x1e5440185ff0aee 0x393440b89310f8a)) (q (w 0x346614d8613033a 0x21d26b0c06b0e79 0x15da6cbc8cb1d5e 0x1f044d883e70ffe) (w 0x6747738b0c8fff 0xe642b24b0d8536 0x332c2c54dc5872e 0x332e14d845d00d6))) (q (q (w 0x144c707c0fb0305 0x136c2478b31140a 0xa6c0ce852d114e 0x22a474e88249c47) (w 0x9ba715c29b114a 0x390614d81c30e76 0x2f8c2d5842f11d1 0x21a44958c9491d3)) (q (w 0x67429684db091e 0x388e453829b1c46 0x2cc450285771159 0x346272fc29b033a) (w 0xa6c3804d1987ce 0x397e72f88a48e03 0x135c500839f1ae5 0x1c0453d848f1006))))) (q (q (q (q (w 0x414586470188b6 0x43c4344e8786de 0x2092586cb0d1d13 0xf242f04e959d1a) (w 0x2a342c38b8d03e2 0x1ffc22d879d0fa2 0x22bc45688a90c26 0xa6c1b4836d114a)) (q (w 0x2e341cf8ca68bc3 0x1f0437d8d730bf6 0x116c401880b1402 0x1ffe1f38a7b0c26) (w 0x202e53d89c10aed 0x24a60c780cf1251 0x32024e0ccd910e9 0x1644711492b9256))) (q (q (w 0x5f407d8e5e994f 0x3a2472f4cd9832e 0x15a42968cd999b2 0x3714264850711d2) (w 0x397e4538e23194e 0x22ba739ce7311a9 0x178445488ad0ffe 0x1a7c36f88a5114e)) (q (w 0x14b42d988e91cbe 0x336445345e1994e 0x65c0c047ff8a0e 0x397e264850719b3) (w 0x10e444082f70b7d 0xa7c5b08587061e 0xc5c50289ab0ff2 0x2cc440b88131676)))) (q (q (q (w 0x21a4455810f095e 0x674586836d1152 0x18342d082090536 0x229472f88b30c0e) (w 0x108c21784e30a5a 0x15a429687ff114e 0x388c26485651b8a 0x22ba17bc5e1194e)) (q (w 0x14b436f8439973a 0x602257c4e3033a 0x22a22dfc183029a 0x329c17b88a5095e) (w 0x184c53642f79c46 0x22dc22d88ca895f 0x21240c788748bc3 0x63e14d8aed173a))) (q (q (w 0x1e323ffcd9711cd 0xbdc45a4b0d87ce 0x329e1d78ada85ef 0xa6c53f8b3f1101) (w 0x23ac59588469b2f 0x205c57889ab11a6 0x2bc44564b2b8536 0x397e29688a71c47)) (q (w 0x214a744c6db05ed 0x3a7645c88b70292 0x123c0ce8e5f1149 0x37fc4544e5f89b6) (w 0x3abe14882789bff 0x1d3614d874d02e5 0x2f8a75bc0b901e1 0x157c4544ebb8d9a)))))))) (q (q (q (q (q (q (q (w 0x10bc5da85669d83 0x23125f1cbe30b56 0xe5c6224ed78dba 0x229422d8b64988b) (w 0x21ac22d88749dcf 0xa7c6a387a69dd7 0x67449588569a8f 0x136c24786dd0536)) (q (w 0xbdc76082f70a5a 0x194242bc2f71dae 0x17442728b2316d6 0x2164752845b173a) (w 0x320474e886110ba 0x205c3ce87d10f2a 0xa6c2be819d1262 0x130c2b38411114e))) (q (q (w 0x1b6c75d84db091e 0x397c2fa86bb0a5a 0x217642b857d05ee 0xf8c31145bf8b7e) (w 0x2c8c3288b61048a 0x17443e8879509ca 0x24c440b845b173a 0x67443488b3115e)) (q (w 0x16fc45288ab0536 0xeec2fa86bb0a5a 0x217436d8ba11d76 0x229c17b8e5f10ae) (w 0x229217bc2f70db2 0x67429688a90872 0xbdc2c88e8909c6 0xf8e6bb8af085ef)))) (q (q (q (w 0x10e656982c517bd 0x21444348e471661 0x16fe14d88a5115a 0x3cc2311c6e30ad1) (w 0x218c47688790132 0x40c40540999186 0x22bc456885110d2 0x216a04cc099114a)) (q (w 0x144c081885315e2 0x257c6458b31140a 0x2ebc231480b8536 0x14b46a985be88c7) (w 0x388475c8b128b7f 0x26242bc9e703b6 0xd9442b887b142e 0x2ebc162800b13ce))) (q (q (w 0x224c23185bf18a6 0x165429682f70c46 0x16fa04cc5690b22 0x2642d681811cee) (w 0x15a42ca82f71126 0x2640c081868133 0x15a204cc5690b2a 0x17146dd44638b2a)) (q (w 0x16fc162831509be 0x16fe2b48b8709f6 0x123c40589d1143d 0x118c2df85ad09b6) (w 0x224c04c8b8709f6 0x266296856905ee 0x2bc43e186811681 0x16fe1f38b311eba))))) (q (q (q (q (w 0x2a0a311c2f71125 0x2a9c4a6480b8986 0x1cec1354857959a 0x39ac6a184330e77) (w 0x1b8c3068ed10412 0x118c43d84310852 0x108c31189f7142e 0x15a4405856d085e)) (q (w 0x118c0c0829b0132 0xa6c2df4099914e 0x214c5c9886a88c7 0xf9c22f8d608b7f) (w 0x10cc45688af104a 0x70c410480b8536 0x39044404821905a 0x21767308d5b1156))) (q (q (w 0x2662b486e10131 0x208c44c83e71995 0x15a644a889d10f6 0x371426486df0a0d) (w 0x2640a681828993 0x208c49c889890c3 0x3592431c89510ce 0x11745b6492b857e)) (q (w 0x27465d7897e9273 0x218a541cbe906be 0x2a0e0c28a8319da 0x20ea553cbe918ed) (w 0x68c5d78aa719da 0x61417b852d1506 0x264371814d02ae 0x28340dc483b90c2)))) (q (q (q (w 0x2a9c10f82bf076e 0x225c506c36106be 0x5340ab82f71076 0x1cea41dc0990dbe) (w 0x1cee14d887b04fa 0x89457d8db50371 0x82415f873b13a2 0x350c2b4836106be)) (q (w 0x61417b852d090e 0x264371814d02ae 0x121e4308a1710f6 0x136c452848f1655) (w 0x61429684870346 0x285c04c86e30dbe 0x121e453883b10c2 0x61417b8a0d10c5))) (q (q (w 0x257c0d1814d02ae 0x1b8c26480eb1a06 0x15a643084870132 0x257c2b48aed1189) (w 0x21840c2852d1a06 0x1b8c26480eb09c6 0x38aa075c29b090e 0x68c0758a170a5a)) (q (w 0x1b8c0c284870992 0x2fca075c8610132 0x68c4258487819e 0x283443e8ccb106a) (w 0x236c61283e71122 0x233c45188ed10f2 0x1b8c43080eb1186 0x14b40c28157029a)))))) (q (q (q (q (q (w 0x24e2075c09905ee 0x257c71544c98536 0xd84495835e8ad3 0x353429685688e77) (w 0x26437180eb0c46 0x15a416289d88ad3 0x74413c45698c46 0x2a9c1bc83750372)) (q (w 0x20ee1488d7b137a 0x15a604c86230ad2 0x35342b4883b1a91 0x26437180eb0c46) (w 0x14c02c82348ad3 0x137c24785109077 0x1446271829b09b6 0x22b46ad83e715da))) (q (q (w 0x1b8c29688a9114a 0x188c6a68a1710f6 0xa6c2b4809901d6 0x218e0ef8acc90c3) (w 0x25bc612804b1df5 0x218643088a690fb 0x24ae04c80eb1a99 0x1df42478b990889)) (q (w 0x356c1f3881515e2 0x27d443d892b115a 0xbdc44988a50a5a 0x28ca495c29b0ad2) (w 0x28b40fe8d490406 0x1f5c1b181b907ae 0x21f40a9837506f2 0x224c49582c510c6)))) (q (q (q (w 0x15a4371886101d6 0x1b7c45382f70132 0x1cec1478d8281d7 0x45c6a68157154e) (w 0x1f5e4af8e228ad3 0x224c2b48e77114a 0x123c04c82f70a5a 0x3ac2d6881916d2)) (q (w 0x22541f1889c8ad3 0x27d471188a487c7 0x123c2b483e30872 0x206417b852d16d2) (w 0x2d62075c0eb0b5a 0x1b7c07543e3858a 0x1f1458640eb914e 0x2aac64f44398f26))) (q (q (w 0x3bec55345698b22 0x118c457459197d2 0x206645a88ad08c7 0x26407585690dc9) (w 0x2c3451c8a7a90c3 0x235646d88d311aa 0x1acc2f582f30371 0xedc4be814f043e)) (q (w 0x19dc2c8835f06ba 0x3874005414f8ce6 0x6e41158b050bd6 0x54c1ba837906c6) (w 0x53e2548677029e 0x25f2359c89309b6 0x54c028492b876e 0x24ac2c8800b06a6))))) (q (q (q (q (w 0x1ac4218867d0592 0x53c3598c050d56 0x744413414f9126 0xedc0ee85cc8d67) (w 0xde46d981b8904f 0x53c66788270b22 0x218464382f71126 0x2454456414f8132)) (q (w 0x22a42c4879d0f82 0xd847998209030a 0x138c2d0800b023e 0x46c66349398536) (w 0x1b8429688a51272 0x30142188501184e 0x218444984db16f2 0x211a218c2f70132))) (q (q (w 0x211e44588e71252 0x236a494c9bd06bd 0x3dbc2c449399ce6 0x22b41f385fb1272) (w 0x1e4c4d887c50f3a 0xa6c07d81170a26 0x138c28088a506be 0x123c33b8929175e)) (q (w 0x1b842d088930862 0xbdc075809910c2 0x211c0f144318a5a 0x1c0445741e38aee) (w 0x2354380c8b5115a 0x1e4e29688a50b42 0xb146c481d50619 0x3c8c337880c861b)))) (q (q (q (w 0x203614d89e30016 0x1a0448a8bcf11d9 0x1f041b1867d0412 0x211e14d85890f3a) (w 0x211c4bf835300a1 0xf9c456484786ca 0x3dbc423848f1982 0x235414d85a1101a)) (q (w 0x1e4c2718501114a 0x5740a98365190e 0x6e418689f502ae 0x224c218837906ea) (w 0x3ac04c86e10b42 0x53c430852d05ee 0xedc0eb85ca82bb 0xde40dc85eb02ba))) (q (q (w 0xbdc449843106ea 0x21f20aec09910c2 0x82440541d790c6 0x45c0be819906c2) (w 0x3bf435c430d90f6 0x6e42f584db0cea 0xd7c1b0897f044a 0x2ebc4498ccf137a)) (q (w 0xd9438088a88863 0x14b437088a50862 0x21240678edc8863 0x1c0614d888d10ea) (w 0x22943c9c18f1151 0x140443e84e313ea 0x21f44fa88a5061a 0x16244d981e2861b))))))) (q (q (q (q (q (q (w 0x3ec08b88a91ede 0x78e14d84e3114a 0x22940f181830f25 0xc3443189f510f6) (w 0x140427186e10a5a 0x1c0453d88ac83c7 0x1e7c38f89dd116a 0x22a47b785890f4e)) (q (w 0x138c4fa887b02fa 0xf8c14d88a50a02 0x78c1b2815302ae 0x53c0ae88930862) (w 0xbdc29688610dc2 0x53e45380eb0132 0x20620abc1910991 0x39dc4528e8512be))) (q (q (w 0x53c2d688930a5a 0x57617b809901d6 0x229c0ae80eb0dc9 0x2bc45d4844482bb) (w 0x5720bec29b07ce 0x257c23141918dc2 0x63e0c788d283c7 0x78c4798b9d11b5)) (q (w 0x257c2718501031e 0x136c24787d6831f 0x6444528b7f031e 0x3ac0ae82f71126) (w 0xd8a075c52d0132 0x202443e815313d6 0x16b449d8857058a 0x57444980eb07c6)))) (q (q (q (w 0x53c2d682f70132 0x130c41440eb914e 0x136c33b8776829f 0x5761168be906ba) (w 0x34b41b1867709b5 0x1b8c55d815d02a6 0x3ac11680990aba 0x10bc21189f682bb)) (q (w 0x6460a78564831f 0x188c075815d031e 0x2c545808aaa82bb 0x47c20441e38b56) (w 0x16ec2d08b811a5a 0x220450a82090386 0x16546a6885d1156 0x157431188130ff2))) (q (q (w 0x26407586e303c6 0xa6c0ae89f510f6 0x2f9c4de8b2683c7 0x1d145808c9f18a6) (w 0x188c075809903c6 0x8245bf885c83c7 0x159421784230c1a 0x21ec3118099029e)) (q (w 0x78c04cc8e902ba 0x211443842f781d6 0x350c135430d8386 0x74c77c81b887c7) (w 0x3e1c42b8acd0a0e 0x108c768860d0462 0x37140a78565085e 0x39b2218c0eb11d2))))) (q (q (q (q (w 0xbda231c4c3099e 0x188c0ae81e30862 0x3aa0f1c6e102bb 0x25aa04cc1e30132) (w 0x108c3118ed11b12 0x78c0ae814f0aca 0x1b7404cc09901d6 0x5760a7856681d7)) (q (w 0x5f20f1cdb11555 0x2a7a0bec8150efa 0xbde2968af1091e 0x2e72218c6db0131) (w 0x22bc578848f1282 0x14b445388ad1152 0x10c621880eb114a 0xf9c22d8e0f1691))) (q (q (w 0x22a436d88a5115e 0x229c6a9818512be 0x3ac2188851115a 0x1b745f144318132) (w 0x1ac39f44c98132 0x22bc412843308be 0xee400e8ae080d7 0x161c13e84e309be)) (q (w 0x1edc4ea89ab04d2 0x116c03585bb0f72 0x22a445781c30ba2 0x229445588b31102) (w 0x181c43d82090b42 0x159c211818f0c1a 0x14b436d86cd029e 0x10c426486230132)))) (q (q (q (w 0x9a614d80eb188a 0x9a44fa818f02b9 0x576311843101d6 0x123c57684e31799) (w 0xa6c45288ad15e2 0x22b2134c8a703c6 0x27da17bc8a505ee 0x158c5f486cd0812)) (q (w 0x168412f443186fa 0x22bc5b8848b0ba2 0x21ec0e186db0d9a 0x9a445582f70862) (w 0x188c2b085630a5a 0x220445988a5114e 0x5745d0855f1152 0xa6c0be425f8132))) (q (q (w 0x5f45f588ac82fb 0x3adc43d800b1ab6 0x13fc653802d0b22 0x6146a68d491ede) (w 0x22944548ba104be 0xdf42b1852d114e 0x2640ae855f0c46 0x5f45bf895e82fb)) (q (w 0x283a0aec62302ba 0x3684439417d8536 0x26436c815c84bf 0x12a4431800a82bb) (w 0x279c5698e6d0b5a 0x188c16286cf0d92 0x215a134c15d0132 0xcac0dc42f78a0e)))))) (q (q (q (q (q (w 0xbdc77c830f0993 0x31145f18567031e 0x3bdc23182c501d6 0x57431182690132) (w 0x21c4390887481d7 0x35246a184331332 0x399c00d84e30116 0x285c43d8acd10ae)) (q (w 0x5340a8896b0412 0x21f44b780fb022e 0xdf421881d7184a 0x3bdc36d80eb0abe) (w 0x2640ae82690c46 0x26604c86d90536 0x26426d814f1b51 0x3844528879a81d7))) (q (q (w 0x53e14d8172829b 0x16320a8c29b02ed 0xa6c2c4415d8536 0x5d614d817482e7) (w 0x14520bbc29b02f1 0xa6c28941798536 0x75e14d858a831f 0x1102134c29b0a2d)) (q (w 0xa6c22142f78536 0x10fe14d843e8863 0x24ba220c29b0889 0xa6c57644438536) (w 0x118e14d856a888b 0x2c2a267c29b15d5 0xa6c59f45138536 0x145e14d89308a2b)))) (q (q (q (w 0x1b5a2afc29b1291 0xa6c40945618536 0x159614d8b308ac7 0x20522b3c29b102d) (w 0xa6c5cd456b8536 0x162614d8b3a8b0f 0x199a2c5c29b16f5 0xa6c5de458d8536)) (q (w 0x188e14d89a88b2b 0x24f2333c29b1d79 0xa6c1c446c98536 0x1b3e14d8b8a8713) (w 0x302a36bc29b1295 0xa6c48f47018536 0x1cfe14d89228e43 0x24ca3a2c29b13d1))) (q (q (w 0xa6c60f47938536 0x1cf614d873c8f3f 0x38f23dbc29b1021 0xa6c40247b98536) (w 0x1d5614d87548faf 0x393a402c29b1369 0xa6c726480b8536 0x204614d8e98901b)) (q (w 0x29ca409c29b1d3d 0xa6c3f848158536 0x205e14d892c8fe3 0x348225fc29b097d) (w 0xa6c4e948198536 0x211614d8ed49053 0x201a35fc29b0d7d 0xa6c40d48078536))))) (q (q (q (q (w 0x211e14d8efe9037 0x266225dc29b0975 0xa6c47748498536 0x218614d8f4c90af) (w 0x3d4a431c29b1eb9 0xa6c7b4487d8536 0x23a614d8d4e91ab 0x2cca477c29b1211)) (q (w 0xa6c03149098536 0x247e14d8e7480c7 0x56a491c29b1549 0xa6c79b415b8536) (w 0x24b614d895c9253 0x3b72497c29b165d 0xa6c53e49318536 0x24f614d8cc09267))) (q (q (w 0x159a076c29b01d9 0x1d4c075429b8f2a 0x252e0cd88509293 0x2144449836f1b45) (w 0x183a4aec8b5115a 0x27124ccc22d1ada 0x301461c49a987e6 0x26d65e384309367)) (q (w 0x5824e8c92703ad 0x84c39e49d380a6 0x1e421849e787ce 0x114c29881d693d3) (w 0x28362968a7a93ef 0x37f2507c10102e9 0x7f475f4a2d8246 0x1c5c3ce815c9473)))) (q (q (q (w 0x24c6498845b14a3 0x29ce25980a50ec5 0x12f625e809b0ec5 0x75a3b1c4a7161d) (w 0x1f3c5434a7d9406 0x26c0a747cf800e 0x3e204dc0cb01ba 0x252541c16111fe)) (q (w 0x5a2552c0f111fe 0x1c7c2b040838106 0x2e22570c177154f 0x27742b24aeb8252) (w 0x2bee27d859e95db 0x190412e825b02d1 0x584071809484bb 0x8b45354b0580b6))) (q (q (w 0x2c560da85f29617 0x10c2593c2130b11 0x280e22d815d1406 0x2b7e1e983cd15bd) (w 0xd8a595c96b0ae5 0x359416184db0162 0x7640058a250652 0x285c0e6819d1126)) (q (w 0x2c41af4b2f92be 0x2cbc19e82e709b6 0x17c16181cd09c6 0x285c0ec800b144a) (w 0x2cc60ce889312be 0xd8a3c5c19d0f15 0xb0c0e6878b1aca 0x285c0ec800b144a))))))))) (q (q (q (q (q (q (q (q (w 0x1e2e0ce889312be 0x242c45685a31ad5 0x5cc1f0879d1da2 0x22a44588535155a) (w 0x1abc60284f91cda 0x22ac0dd8ac3165e 0x229c07d8b3103b6 0x46c0c38851025e)) (q (w 0x6744498a2500be 0x764005878b0162 0x24fa02fca1712be 0x6ec270839f142a) (w 0xc5c59881db1156 0xca4459878b0162 0x28940e6805f0372 0x257c50b81d90016))) (q (q (w 0x22a2357c19d1126 0xca445986af00c6 0x2c512805f0372 0x76c0ec819d1126) (w 0x17e4af8a17039a 0x22d2357c78705ed 0x3afc50b46e98dd2 0x3dcc0dc478792be)) (q (w 0x6744498e03023e 0x242e70c835c8f17 0x2be249fc19d1126 0x123c54244398872) (w 0x19c45ca8268955b 0x22b42d183e7155a 0x4c402688a70c1e 0x16bc455843701f6)))) (q (q (q (w 0x22c4187829f1a06 0x285c0ce88930456 0x390c57c4b2f92be 0x168c21b8869155a) (w 0x257c50b8d031156 0x2cc636f88b295f3 0x14b453d8c3f115e 0x22b41b288b50a4e)) (q (w 0x1441c8ceb070e 0x8ac6fe88b1061e 0x224c3c3895f12b6 0x35a2599ca17033a) (w 0x200c59983e10f1a 0x22d43f2880f0f8a 0x2df41c388ad0b46 0xc3c002883919d6))) (q (q (w 0x1e1c4ad822b1bfa 0x340c455819d1126 0x1f96458895f142e 0x229c3f28aad0ce1) (w 0xe1c45685a315f2 0x20e445a885119d6 0x10dc597895b1bfa 0xa7c68188ab000a)) (q (w 0x285c11588b1061e 0x674449878712be 0x257c0ce889312d6 0x203e0ec8f908fcb) (w 0x257c50b819d1126 0x1f964af83130fca 0x22a24adc3651419 0x1b6436e8a0d82b6))))) (q (q (q (q (w 0x22b42d187af116a 0x18bc4578609009a 0x16bc5be899504ae 0x6ec4b5830f1162) (w 0x8ac510827d04f6 0x1e1c0ce8893000a 0x340c45587e5114a 0xc4a3c3c95f142e)) (q (w 0x6744498787101e 0xc523c3c95f142e 0x22d202fc95f00be 0xc241a347e58d06) (w 0x257c3c3805f056e 0x17e0ce8893142e 0x168c21c87af1149 0x25bc1ad88b1009a))) (q (q (w 0x21a44ca8a69115e 0x9f40dd8a131156 0x22d43c5885104ee 0x257c13d8309127e) (w 0x17c11587871afe 0xd1e50b819d1126 0x229c1a386350371 0x17c11587871afe)) (q (w 0x3c5450b819d1126 0x1e1c4af827b0612 0x674449805f0456 0x38840dc4347942e) (w 0x22b44b386350612 0x17c1158d7f068e 0x257c50b819d1126 0x14e44a5405f8f0e)))) (q (q (q (w 0x2b52184c5331152 0x3094187824d05ce 0xd1e1628acd159e 0x272a1adcb2b0625) (w 0x27bc4528cdf1a1e 0x10e602f819d1126 0xd6a3c3c59b09bd 0xbf46cf435b824a)) (q (w 0x3ec49182850f22 0x224c02f812d114e 0x22b42d18437033a 0x2d2c3d98d72850b) (w 0x2bd445989a508be 0x22c42d18285091e 0xe7c44081a1104a 0x259c45683b71156))) (q (q (w 0xd6c4fa8787003e 0x4b4453833513de 0x10e40ce889300be 0x22cc53f8a78850b) (w 0x136c57a867909c6 0x28144898923091e 0x117c6b987790ef6 0x229c07d86e3115e)) (q (w 0x684412819f025a 0x22b41cf8439086e 0x27d400f89670b5a 0x1e1c1db833506b6) (w 0x17c0ce889313de 0x5ac55741a1850a 0x68602f81810342 0x2a5c26f848f1d95)))))) (q (q (q (q (q (w 0x15cc5574285803e 0xcd451282c50626 0x17c0b5819d1126 0xcd60c1805e85fb) (w 0x2d24412845b1da5 0x22a40c283e718f6 0x3ec17e89f50342 0x45c42883590302)) (q (w 0x17c19a812d114e 0x36121adc19d1126 0x22b43bb89671a7a 0x27d44f9843706b6) (w 0xcd409689ef05fa 0xbf602f819d1126 0x113c22883e11691 0x22941d98cdf06b7))) (q (q (w 0x4b442888a705fa 0xcd407d89ef022e 0x224c02f8181030a 0xbf60d088a9033a) (w 0x337c428835b114d 0x27bc08b812d0766 0x224c0c0818501f6 0x17c0d088a9033a)) (q (w 0xd6e02f88a50306 0x20f445786d51661 0x26c458e845b0f3a 0xf9c2bb88251692) (w 0x3ec1ad818518f6 0x45c42885350302 0x17c19a812d114e 0x684454819d1126)))) (q (q (q (w 0x22b4142896686b7 0x2144453853506b6 0x3ec4f78117025a 0xbf46f289f5066a) (w 0x6040c281a11152 0x17e0ce889300be 0x6860878103134d 0x23aa142c06905ed)) (q (w 0x108c20442fd8b46 0xd6e136887a866b 0x10e63c0871f02e9 0xcce19983310371) (w 0xbda2b9c6351811 0x19c0ba44398872 0x226c414887e8cf3 0x26e41a746d59cca))) (q (q (w 0x181c2108b708f03 0x19b43f185628f0f 0x1e4629681d68f17 0x3a1a3d7c6fb0ad5) (w 0x88c76c47b38a72 0x203e68f85648447 0x14aa49fc1030f3d 0x2a6c2b5494b87fe)) (q (w 0x15762ae8eee932b 0x55a4d3c53302e5 0x11f404a415787ce 0x2a3c61349b980b6) (w 0x6d40db82969397 0x285e3e2856a93eb 0x29e63098517166d 0x75a547c0b30599))))) (q (q (q (q (w 0x116c0ae4a9b88ce 0x19a63348268955b 0x296a557c1dd04f5 0x1dfc2b34a5b845a) (w 0x2be6011802095ab 0x3f24cac3e71329 0x2cae0ba815101a6 0x9a2597c5330e89)) (q (w 0x2d2c4554b3387ce 0x116422a876a966f 0x11662a1874488ab 0x1eda59dc3b3197d) (w 0xf3462647b78d06 0x14921e6c44b089a 0x132259fc5211b3a 0x17c2b244c9864e))) (q (q (w 0x2d261d48c9e9683 0xb420080610119 0x30ca5acc42316ce 0x34225b4c44d003a) (w 0x18025b5c0f3064e 0x13445b54601942e 0x124046802d073a 0x11dc2cf8423081a)) (q (w 0xa2427d81b91b96 0x2da404644d1851a 0x2d24211856d1b9a 0x13ec2cf84d11876) (w 0x11dc2268dcb0dba 0x2d643a944d18512 0xfcc281859f0a9e 0xa2426886dd08ee)))) (q (q (q (w 0x1d9c43c44d19b96 0x95464f80608adb 0x8c226808d0756 0x2d8442743ab88ee) (w 0xe723b3c84d10aa 0x21562cf84231446 0x23407c82551ccd 0x21545b3802d0172)) (q (w 0x1b8c1d5800b09a2 0x11dc27d859f0846 0x40c0bc40f98dba 0x15945028767114e) (w 0x39ac1298e1f0ada 0x327c296887b00be 0x140c01686e30b3e 0x1241fb8403011a))) (q (q (w 0x11dc0c080f9009e 0x3e61f084d10dba 0x153c3a98bd102fd 0xfcc20085030b3e) (w 0x3e66e5847701f2 0xeae465810f113d 0x1582268cf291151 0x1a0c336456d9686)) (q (w 0x215615585888ecf 0x334249fce5d127d 0x8bc3074a17851e 0xffc7564b438806) (w 0x2d662108bc09693 0xce25b4c77f1369 0x1f66004812f0fb2 0x36625b5c5591bd9))))))) (q (q (q (q (q (q (w 0x8c0784b6d8346 0x2e261cb8ca696f7 0x20a5c5c11b02bd 0x1e422040838112) (w 0x2e5667285628883 0xadc3508d8b04e9 0x1e2e2d1878a856f 0xf8e02f843307c5)) (q (w 0x2e667b784d110dd 0x193250eca1d11a1 0x2e6e43a88791382 0x159a5cec4211b9d) (w 0xff43064bbd80be 0x2f366d7886e9783 0x274a5e7ce0b115d 0x6146ff8d49023e))) (q (q (w 0x19be3378bce97a3 0x2f3e0c2808b1a91 0x29ea5efcbcd0e89 0x47c5134a7b95da) (w 0x29546964aed8262 0x2f9e116860897c7 0x55a5f4caa70715 0x55e45288a90a66)) (q (w 0x102a5f5c45f0861 0x23ec570440b83ee 0x2244aa48fb82d6 0x3b7c0dc40899bf6) (w 0x113c210844c95c3 0x170e2e185ee9817 0x2a422f7ca4f0899 0x12a42704c1f809a)))) (q (q (q (w 0x102c18a4c458762 0x2b3c12682c516ea 0x31de73680b1184a 0x102a63dcc931149) (w 0x394a640cacf049a 0x321e162867b0d96 0x17140dc8e210fb9 0x3204026844f190e)) (q (w 0xc5418781f705ce 0x30723eec2c517ea 0x29a44a68a070b8a 0x7dc17581b90ce6) (w 0xe6c18a8c81025e 0x31dc35686cb130a 0x1f74162830f0016 0x25342e28cbe8d5b))) (q (q (w 0x309471b8c19025e 0x31dc17581b90d5a 0xc3c0fb87dd0016 0x30920fbc2c5062a) (w 0xc3c0fb8c8719ea 0x31ec45287dd058a 0x22ac3c588b083ef 0xd5c13b46ad915a)) (q (w 0x163e0db858e8f17 0x113a31ecd010c7a 0x33823eec3b307e6 0xc4a4a6c3990936) (w 0x2bda503c1d3065a 0x16b257bc4d90766 0x306667e84a51e7a 0x2f8260ec98f1bfd))))) (q (q (q (q (w 0x6244124be186fa 0x13420c4c85110d2 0x89c6a844d181ae 0x31de0038f78984b) (w 0x33ea63dc1131e75 0xe344b44c81800e 0x15760d3855c92d3 0x264a507c19d141d)) (q (w 0x284451d49939422 0x28ee29c8d0c9423 0x212207cc1a901f1 0x17c48f48498722) (w 0x24be0ce892e923f 0x279a3a6c38f0e99 0x18f431c419d833a 0x18f60d18b048c73))) (q (q (w 0x1ab21c7c38f1655 0x17c42246ad80be 0x8860d18220908b 0x1252035c05f00d5) (w 0x1a7c03144958722 0x279e1c68e4080c7 0x8821c8c3911261 0x17c6cb42218242)) (q (w 0xb3e1ec82ce9263 0x2b5a42bc69f10ad 0x140456b4b0589f6 0x26fe08c89be9657) (w 0xf5235bc1310d6d 0xed44be8d7b0402 0x1384093876c87ab 0x1db62528e7119d2)))) (q (q (q (w 0x321e5d783b718d9 0x31be4808c6f0895 0x1e02645c36d19f1 0x5e2653ca0f0202) (w 0xf3c2e146af8d5e 0x170e6528878879f 0x101a652c6130c45 0x28745ca44078842)) (q (w 0x111246bc8d111ae 0x5d25cac6c91bbe 0x22123c7c18f0f1e 0x5a2420c841019e) (w 0x4de09e8137008a 0x157a12cc25902c5 0xdf42c8431f863e 0x32f41008cd0910b))) (q (q (w 0x2cce0878b329983 0x1e0671d87810f71 0x1ee63dc8f4f02e9 0x332e25482c90cfd) (w 0x2f7a5a6c1f51699 0x24e44ca495f92be 0x2f7e46288b911a6 0x28a668c45d0e89)) (q (w 0x14cc43140a385a6 0x6140b28dfe85a7 0x339649488f099c3 0x2122676c9ab0acd) (w 0x5d267acd430866 0x247475b4a5194a2 0x257e4af886e99f3 0x2294412841d1125)))))) (q (q (q (q (q (w 0x7f45fc441d914e 0x21a24f8c1cd13e2 0x21ba20ec05f083a 0x7745264bf99cb6) (w 0x4de09b816299f7 0x1944326845b1e09 0x181c128860e9a03 0x13b4190832284a3)) (q (w 0xcd4303432189ce 0x16f2191c59f1b26 0x70c3248449073e 0x22a219ac45112d2) (w 0x139e371844981da 0x250436444ed8dbe 0x293400f844d08a2 0x61402f812d139e))) (q (q (w 0x166457b46499152 0x1474605844d0c92 0x4b4526801f089e 0x182c0eb451d8306) (w 0x9ec454836f0412 0x7c29689c3116a 0x24d448089db08a2 0x14741ff8dc914ae)) (q (w 0x4b444980fb030a 0x6040c1811910a2 0x273c0958c911a0a 0x64c454451d8306) (w 0x16666ab88ae8327 0x384a305c50109b5 0x19260b9815d08ae 0x6e22f7c3a90bdd)))) (q (q (q (w 0x2e2a4e1c289051a 0x16b433f4a578172 0x2bde16384a9188a 0x32fa0a6c2ab0299) (w 0x31d44594b8b800a 0x15da622c8af1156 0xf9c17b429b8536 0x3dc17480f098eb)) (q (w 0x40c722884e85d3 0x201a427ce3b112e 0x31042dc4c918426 0x20942198e169883) (w 0x339446c4d05915e 0x2a2c04c4ce59182 0x34360038d789a13 0x1c6108807113cd))) (q (q (w 0x104e209841b0bf5 0x7ce0f981eb0b75 0x136a20dc5ab12c9 0x136a68fc49d09ea) (w 0x6e25dbc49d176e 0x226a690c2e704b6 0x222a69ec89d0b46 0x7c5c543e987d2)) (q (w 0x25a25c5c27b1966 0x3b3c4494d4d8426 0x1d3c58183051a9f 0x17c2b0805f0e3e) (w 0x33c2be84d114fe 0x1c3a6a8c83d1102 0xc1471780110072 0x1d3c4cd814f0136))))) (q (q (q (q (w 0x1a9c3fe871f0e1a 0x1b6c45a868311d2 0x15f426884eb00be 0x38bc6a7409b819e) (w 0x33c02f874f060a 0x26c6e485988d4f 0x1a9c3d3815d08a2 0x22cc2758d51114e)) (q (w 0x15f42688a7f1102 0x17c2b0409b907a 0x1b41e384bc8d4f 0x37c06e83050022) (w 0x1c343a7899b029e 0x5cc20c86a70e3e 0x1344275805f02ba 0x21ec67680cf0afa))) (q (q (w 0x22cc41e805f0136 0x87204dca7f1102 0x1bf45de40dd8e66 0x64c5908d4881bf) (w 0x174478c43c7830a 0x181c550860e897b 0x1c36201844e89a3 0x171e2e386b118d9)) (q (w 0x1c3e6578db10739 0x17c70283c70d91 0x1d121e3c8a908a2 0x1b8c1e347a780be) (w 0x1b221e3c8a508f2 0x1b8c45487fd80be 0x297456d48e988a2 0x13c6118ee49337)))) (q (q (q (w 0x266c0058dfb1952 0x20f45118b1d10d2 0x369423e88e909d6 0x1984228805f0902) (w 0x1b7c45986e31152 0x2cba240c6db116a 0x1a421848e980be 0x137c4df839f10d2)) (q (w 0x2144299883d114e 0x1d143bf84e309d6 0x17c2b386c908b2 0x22cc45a8825114a) (w 0x229a52ec4511152 0x120452e4aa1965e 0x120636d86df0dc6 0x220418b8d0309d9))) (q (q (w 0x1e84489875d0e7e 0x1b7c45984eb02ba 0x3b0a39fc6e31152 0x1cfc34188b1078e) (w 0x2c511883d09d6 0x1b8c454845100be 0x10dc36d88b51166 0x12045278d0f0dbe)) (q (w 0x13c6778aa0878f 0x12041e38dfb04ee 0x22a4330845100be 0xf1e36d88b50dc6) (w 0x2012240cf7d1a91 0x43c1b2852d07ce 0x8240af8161114e 0x14c1108893115a)))))))) (q (q (q (q (q (q (q (w 0x28841c38dfb1952 0x30c511899b0016 0x6044348dff1732 0x11e46d2847d114a) (w 0x1b8c1e381850902 0x1f5c45842218cc2 0x57c0b083650132 0x3854357438780be)) (q (w 0x14cc1c380fb0096 0x3bca1c3c8a5114e 0x30c02983870242 0xe1c5bd800a870f) (w 0x2e6406184f51446 0x22a42288d5b1bfe 0x347c4584387830a 0x11f658e883c878f))) (q (q (w 0x11e46d28181070d 0x1b7c45986e30caa 0x88443d86db116a 0x6046a44387830a) (w 0x1b8c0c283870903 0x136c24d88a6870f 0x1b243a284e30a66 0x22a422886af80be)) (q (w 0xe1c36d88b50dc6 0x2ef42718b688e7f 0x293c4528ee30d92 0x1b8c45484510e7e) (w 0xe1c02f822110f6 0x1cfe02f84588443 0x8846d286af1169 0x1b8c36d88a9070e)))) (q (q (q (w 0xbb40b2422188a2 0x2402980c5070f 0x11740ca86c8818b 0x4cc5fd8934832b) (w 0x4ce1cc8ddd0942 0x128645784331519 0x3c2328c7af0ca1 0x8145be44c18982)) (q (w 0x375a357c313062a 0x118c457475d800e 0x1302231c8a9104a 0x1431344c1898e) (w 0x100c714860c8c4f 0x126625984988f43 0x9d23d7c00517d9 0x20160ec821f0516))) (q (q (w 0x1dfc3ca89e90b7d 0x6e473e887b0ace 0x74434800b116a 0x288c24d84c1114e) (w 0x11dc23f847b073a 0x32241cf805f08a2 0x136c24781891822 0x61450f83270dba)) (q (w 0x13060c38dff09f6 0x2cc763884f02f9 0x14b402f851b095a 0x287c193848f0986) (w 0x167c3a988a709b6 0x61c27d84c10dba 0x26228dcdff030a 0x1d4c565851b0896))))) (q (q (q (q (w 0x13ec26084db0b3e 0x146e6ff8185030e 0x2d9c1d68c811891 0x130c28d83a907a2) (w 0x13ec2cf84db0dba 0x37fc0c284c11912 0x38a402844c1830e 0x1564aa83f700aa)) (q (w 0x130e5ba86b518a5 0x172228dc1b5156d 0x16fe0ee82790cba 0x3a0235acf3509b5) (w 0x8145ee491383ba 0x17c2b5499b8b92 0xf7410385f2943f 0x3b1c51f80f287bb))) (q (q (w 0x3b1a510c0b1015a 0x2ee51080b50176 0x25ec4b48eab1cf1 0x279c2d34a218426) (w 0x1bc40d887271d56 0x39a4510827f0502 0x1aac2bd4a218426 0x30a432f844c8d57)) (q (w 0x324c685465f8762 0x2a86605839c94bb 0x325255bc0cf1605 0x9ca565c9b1091e) (w 0x2a82139c2cb18ba 0xb7c78b4aa18762 0x2c0e5e58315169a 0x2c0a590c19b02f5)))) (q (q (q (w 0xa6c45c4b0384e2 0x389452f4b2f91a6 0x2d247aa4b69845a 0x162c050826896f7) (w 0x2f2e2b387950212 0xf842968a7d05ed 0x1482295c52b0a4a 0x1c5c1f0879d0f22)) (q (w 0x14ac07d81750872 0x116622d84588873 0xbce060833105e5 0xcc6227804f197d) (w 0x14ae0ec81db00c5 0x1e4613c8ccd0899 0x29f62278ae50c1d 0x172a572c6b118fd))) (q (q (w 0x316a5f6c20103ea 0x76c4b34c2388d2 0x35ec1028ae898b7 0x2ba60ed8d0304ea) (w 0x3c5c0dc825713f9 0x35f415d8ae90402 0x2ffa100c9d903b6 0x28e45098f170572)) (q (w 0x8044ec8c5b03b6 0x80643d81db04f2 0x76c526800917fd 0x1aba15cc87b0402) (w 0x26840ed82b9043e 0x284c43d82010b62 0x1b7445442b990f6 0x92c5a6829c8d5f)))))) (q (q (q (q (q (w 0x21ec0ed82791426 0x28e615d89d89343 0x92c4d0828f0372 0xae40ed82791426) (w 0x28e415c424b90f6 0x21ec144828d0372 0x21ec0ed82790496 0x268608288508497)) (q (w 0xd8251cc3e115f9 0xf84104852712b6 0x256e309878d0bfa 0x1cdc15384930ce1) (w 0x1f343e387c90dce 0x9140f886470c4a 0x20641e0803d0026 0x15844ea8ddb04de))) (q (q (w 0x15943f0856b0f6a 0xa9e2d18601082e 0x4fe0a0813f187d 0x1f5a0a0c05f0f25) (w 0x1a0c53c441786de 0x189656a8d728927 0x2c3239bc4ad09b5 0xdbc3aa47938b46)) (q (w 0x211c285880e8f8f 0x142e34182ab0fae 0x5e23e4cd751161 0x27823e6c43f0b06) (w 0x3322298c52f0a62 0x29e62368c0b00b6 0x288240bc213102d 0x1f1415582a10552)))) (q (q (q (w 0x15842b5881713aa 0x154c6028bd69443 0x33f445845538aae 0x2ba63878ad695ab) (w 0xba57ec0cf1079 0x136407a8bf7003a 0x2c362a6852481eb 0x22c262dc4750895)) (q (w 0x98452e467f8cfe 0x317672588b094bb 0xd9e1b382a50699 0x31fe04c8e490ea5) (w 0x22c24d1c9a31161 0x19ec4584caf9baa 0x2a9e55381749993 0x6e2265c4cb1591))) (q (q (w 0x8b46508b0b0c5e 0x318663088b0999b 0x2b22676cd0d1161 0x19ec5188cc70d96) (w 0x5ca33dc2c912ca 0x124c4574cfd9282 0x2202681c8b5115a 0x229a686c8470982)) (q (w 0x22d427d87b315ae 0x21446ff81870dba 0x2e962288ba49a1f 0x21a40808d0d1161) (w 0x37fc36e88b506de 0x37fa686cd0f10a2 0x13ec26d4d0f8dc2 0x123c6a7c1871a3f))))) (q (q (q (q (w 0x17c2b28a051726 0x37fc36e88b510a2 0x2e4c58288a69727 0x2e4e4348dff030e) (w 0x3bc2553c079154d 0x10240248d87009a 0x3434449440988f6 0x2b7656e88929a1b)) (q (w 0x354612a8253172d 0x1f6a59bcb37115d 0x2fec7a247db8516 0x99c2b64d538802) (w 0xe361c688550556 0x22c22b6c9fd1161 0xaec45844a5894a 0xafe15f88b08577))) (q (q (w 0x22c2160c2c11161 0x19f445846958d2a 0x16ae2d588b08cfb 0x22c234dc6650d35) (w 0x19942d8497f92fe 0x19de33b88b08b63 0xb32339c6731161 0x199425642cd8cca)) (q (w 0x1a4634888b0895b 0x22c234bc6971161 0x128c458449d893a 0x12ae25588b08947) (w 0x22c2254c4a91161 0xb1445846758cea 0x1a4e34988b0858b 0x22c2164c2c91161)))) (q (q (q (w 0x19943b442c7858e 0x27f654588b08ed3 0x22c22d7c6650b5d 0x2b344584937926e) (w 0x2b365af88b09517 0x22c2363c6c71161 0x2ed44584b5f9762 0x246648c88b09763)) (q (w 0x22c2269c4d31161 0x28c44584b7596ea 0x2ed662a88b09463 0x22c25d9cbb31161) (w 0x199460048f991f2 0x314e62988b09803 0x22c24b5c96b1161 0x253c4584c5598ae))) (q (q (w 0x315e63288b0929f 0x2ffa632ccff1161 0x34fc4584bff8cca 0x2e0e5c188b099ff) (w 0x3312667cccf1161 0x331c4584cc58cca 0x27ee4fd88b0998f 0x22c256bcad71161)) (q (w 0x2b4c4584d3f9a96 0x25be4b788b095a7 0x22c25ddcbbb1161 0x309c4584d4b9cda) (w 0x33c667888b0984f 0x22c26abce351161 0x1dcc4584d619cae 0x33a667488b08ee7))))))) (q (q (q (q (q (w 0x22c234cc6991161 0x2d444584d659ca6 0x323664688b096a3 0x22c26b4cdbb1161) (w 0x199442b4d6b9df2 0x235633288d490af 0x3d1a2bdc57b1161 0x3c9c4584d758cca)) (q (w 0x35e673888b09aef 0x22c248fc665123d 0x306c458493b9276 0x36163328f829837) (w 0x22c2344c6650d11 0x19945ed49219242 0xb3e33282ce97b7 0xdca6c4ce771161))) (q (q (w 0x23d445843738cca 0x362e7b188b091eb 0x22c24b2c9651161 0x164445840998132) (w 0x2cb659688b08b23 0x22c24a8c9511161 0x1cec4584bf597ea 0x365e77b88b08e77)) (q (w 0x22c25ebcbd71161 0x2b3c45847b38f66 0x15ce3328572959f 0x22c2604c6651811) (w 0x35f445849cb9396 0x18e633286389afb 0x1ab20fbc1f71161 0xd1c45846ad8cca)))) (q (q (q (w 0x2f963328be4868f 0x235a633c66518cd 0x306445848d78cca 0x2cae59588b09833) (w 0x163a3b6c76d1161 0x2214458458f8cca 0x342668488b0910b 0x22c25eacbd51161)) (q (w 0x332c4584af795ee 0x27c64f888b09997 0x22c20f1c1e31161 0x1c3c458441b8836) (w 0x1d76332875c8e1f 0x22c2582cb051161 0x19945474bb7976e 0x130e26188b0951f))) (q (q (w 0x22c235ac6b51161 0x1aac45841338266 0x36666fa88b08d57 0xae253ec66514f9) (w 0x199439b42b98cca 0x154e2a988b08ccb 0x22c239bcae91161 0x19ec4584ae998fe)) (q (w 0x22c65c988b08cf7 0x5f21adc8fd06b5 0x138c2f084db091e 0x23f65ef84450e8a) (w 0x61414e8085146a 0x23f214ec20900be 0x82410f829d14c2 0x3ec13d827912ce))))) (q (q (q (w 0x289c36f8181030a 0x1b6402f86e116fe 0x231214ec183025a 0x61447ec44502fa) (w 0x2a5c271848f00be 0x289c14e801f09be 0x3ec5bf86d90dc2 0xa760c08183025a)) (q (w 0x16b410f86990371 0x23f251aca5f04ee 0x3ec24788fd80be 0x6042cd84e3030a) (w 0x137c0c1812d152e 0x95c3694a61803e 0xd5415f875f0372 0x289c51a82711216))) (w 0x166c6338a610a5a 0x7c0e784df152e 0x4b45bf800703ba 0x9c614e81810306))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,220453289410566),(20,7969898751338826858631),(27,4612122900030191558685),(42,936862535705043083),(47,63),(49,1035928528602734689),(53,8855085730906832756774),(56,3800385095994014294027),(65,66498631664601462463430801),(68,7637740264971633303691),(76,121510666289266),(77,74962071605560355104497695),(81,34456525938062699905761286),(84,8117414157133615882380),(91,10183021592041931055122),(93,5111702066741042059649330885894291),(94,7859258829188887683219),(98,4462655047742850250367179798225035),(110,14905446625006609326090),(111,287),(115,837765749569536138),(117,8486497689285307252936),(118,1117019163707097185),(122,65289742720455634127585424),(124,1013423727491358865),(126,1841989291971141638),(127,309519165923789313519502458912),(153,581898015011997952938223919218),(155,4462669911486872350414054800654482),(156,123709286916303),(159,114852565094406978030247963),(160,544999334170386520),(164,12765583798204147130397),(166,37783396492986988307603485),(167,10551816850933027127318),(168,10551816850933027094542),(171,67707446519986385519370257),(173,9150666050926625734753),(174,1585320401054597152),(185,1585320401323098144),(186,10551816850933027127310),(187,10551816850382935736334),(188,1558296054712582170),(189,87971601817747),(190,414381199000584218),(191,7674750846159474008204),(195,86871888822305),(196,86871888756769),(197,32039633624114613744893967),(199,1558296054712647706),(200,1135030266232520908),(201,123155772473377),(202,3579064710501731868689),(206,264946674421302480245042307086),(208,851248505401106459),(213,1085487920612253835),(214,120410416038027),(216,222104838832168),(223,13208413748962376736809),(228,10847144907794660253719),(229,911198831170329092483483123760),(235,1585320401323032608),(240,614090803558139169737283010694),(241,129208120057970),(249,1612345298024603689),(251,102816619053134),(253,15637799081),(256,129208119910446),(272,1974481),(273,129204361732241),(284,9298240006267967193133),(289,8080597252170094690443),(292,128452353101016640017219596),(293,15503646766),(296,1058470170803470504),(300,623988277582909994478114914452),(302,623994324093756131316914692244),(303,8634058098081557733406),(306,3288653839),(308,1558295504352788506),(312,842269348794196103),(313,544749839051600474697813344396),(322,12322785372643845726225),(332,1139539913509134509),(333,3948017612972643303450),(339,20605366681673887102344423472401563686),(344,17531416866987303042629638),(346,113813010128967),(347,72844680538322124993282214),(348,127005874872366),(349,100617462112370),(351,102816485367922),(352,99517816004722),(354,102816619585650),(355,100617327632498),(356,102816350888050),(358,819754100241612915),(359,5030631863352923613366808732647539),(361,37783212016547850600800318),(363,921139219441970303187357958226),(370,941344690761965702),(372,972877036053012616),(377,75264635128894884081279129),(379,1504246261309063182),(382,9150638968851158327395),(388,725166959570427995),(390,69519064483545852848431127),(399,4464634531777159290905),(400,4464512927989814886425),(401,4787230566592869173743951543910560),(402,2103172047373022330904),(408,1053962173465280683),(409,136901614207129),(410,59489078611643519304379446552884011050),(412,8634062630277010899082),(413,120410080493651),(419,102816619380850),(421,1414163272303001642),(422,1414163272303001626),(423,1414163272302936090),(424,1414162721943142426),(429,91280319496422626523660302),(435,11585073224685896048666),(441,837770147146031219),(451,66497598520821549844570252),(452,3394610777814538248221),(453,10551947470165694996494),(454,34758794277445106273533967),(455,123623216840921568749264910),(456,279803768576604364068803043350),(458,3099404326940413845510),(464,15100797085),(467,1837524727892598790),(469,8855419042361449373723),(483,14295441522),(486,121510599196879),(487,131957033328807),(490,9150666051477992497287),(491,12550660230),(493,10671595665),(494,136355549880457),(497,91282754745888277596069930),(498,138548934877277),(500,8634112154473641828406),(502,12765628834200420605963),(503,4206235996809310306327),(504,67797402372312750923445173886997069834),(515,1053962173599563979),(516,37389000051368593396386383260223217809),(517,842274846687944858),(521,1630361895557537869),(523,37783396492987538264776733),(525,1058472916428152946),(526,8043708259925788590112),(536,1504246261309030414),(537,131951059410991),(540,4442367667335618643084914249162766),(543,1504246261309063238),(544,12322780866295170981919),(545,279240771163570190),(546,436899747295903776),(548,1117019166458962054),(554,1837530776011939919),(556,37783101264010418793480221),(561,12987588814957059964960),(574,10671497240),(576,123156040908833),(579,2914833287466285522969),(580,1080987069898670224),(581,12987016787981905813536),(582,8855446083207043825808),(585,37783396492999086156791868),(586,4243188036147985244189),(588,1522279352455815186),(590,14295916658),(592,111230030490288337657135151),(593,117112149532786),(594,14698569842),(596,14161174642),(597,120410684416114),(598,981901281160478835),(599,896306371543924372040243961903),(605,2515318406800869481697668424515616),(606,886401642377635721902182293551),(607,3579078221850168524829),(608,824245603696648223),(609,136901479784562),(610,1103511116020621519),(612,101717107900569),(613,1135043461982658749),(615,4612231017210124419128),(616,4766925866810822756533348409401358),(617,1139527814250438770),(627,1117025214175568006),(630,132506587684998),(631,4427619444241717592088),(638,16711803081),(641,123709622419609),(642,104576031436796394391986205),(645,309521584070549409865490980919),(647,111829881506892948152139803),(648,3394610786062217854990),(649,10551803340134145040406),(650,279253966913945622),(651,3383358),(653,131953543487632),(654,120410416210079),(660,986403780672307293),(661,824254950284402785),(664,1747449987975569480),(670,1837521980522823709),(672,1085496714557874315),(675,37480131907821365445066780),(680,139103053766856),(681,9187519001732012286066),(686,8301958157414907936913),(687,544999332492329016),(688,3539006),(689,3440702),(690,3407934),(691,3506238),(692,127008694313117),(693,3473470),(694,1062978720179241074),(696,4612208489316584243260),(697,6936818046562150465651),(698,10551974491763392094230),(699,12765628834750780792858),(700,86441553675605619815735313),(701,1099007517198532722),(706,1085496714893582504),(707,100957333674368742474727496),(708,32438948806682),(709,279240771163602966),(710,940939013525403965817992208413),(711,9334894774494520754291),(712,6936818041062914310258),(714,1504253408134668358),(716,131955220553809),(718,1085481321395085451),(725,129208120270962),(727,15436898419),(728,15705333875),(735,1085494518957334663),(737,9297870661063897899023),(739,1080990919330308294),(749,37783396483989687744757812),(750,109412029908202684592807978),(752,8855419053355559501905),(753,891425031574052344718489616454),(756,136904701657289),(759,132505379922121),(763,109415387251655096578826282),(768,481939041164967978),(773,16711827609),(784,7707625169460437423097580949741640),(785,37782916796570231252451357),(786,3948013103325702045758),(787,1053944579668435079),(791,102816082665626),(792,1058458625931321514),(794,102816753819818),(795,8892375592454766067885),(796,72544293987523164351414387),(798,4462667441652123926058495919726737),(804,123323420671523352985853984),(808,508963937866727472),(811,1135036313881682090),(812,1085496716705521803),(815,1085494518957596849),(818,981903480250843251),(819,3383355),(820,104576326593708772664172570),(823,1080987069696835665),(825,134705409843314),(826,134704335839346),(827,124808731189362),(828,86440483710397902728937489),(829,1117016964952383602),(830,134154512908402),(831,124258908258418),(836,119860660068467),(838,931043344219167655751412547668),(839,15089954596491553226758),(840,139104933027954),(841,136905641074802),(842,136905640812658),(843,139104664330354),(844,1139534963089514610),(845,1117027411990839411),(848,1085468127255675049),(851,432),(853,9187537021627946123378),(854,1053968764427460658),(855,2072672),(857,1121523314097250473),(858,1135043460707532914),(859,986391134678147211),(863,3579078220201102409754),(865,76472675437228434505547921),(867,9334998371030180708458),(868,436897547735777312),(871,4612194984016132833342),(872,986391133134340230),(874,747786514375157185341655736334),(875,4243233078742872473638),(883,213856219643910),(884,76166496081818039397875760),(885,216055242899462),(886,1085496716705276043),(887,218254266155014),(888,213308745809960),(889,222652312666118),(890,224851335921670),(891,224853617901608),(892,128658296430691),(893,3481969),(894,3514655),(895,3547451),(896,522480785270915134),(897,1058470171944280203),(900,6789108968389117878408),(901,3350807),(902,129206509420683),(903,1058472920589369458),(904,3350811),(906,11437526291494759424041),(907,3383583),(910,9150593952648576835612),(911,3547423),(912,36574286156395326617550880),(913,218256548134952),(914,220455571390504),(915,3187043),(916,3187015),(917,71031291808897980798419078),(918,119857237205085),(919,3350823),(920,17531343052985563827470346),(922,3350827),(923,1058472920723587186),(924,3023151),(925,6936818041063652671602),(926,198094285300995605387404460046),(927,563003285104230429),(929,1974396),(930,436899746759032864),(932,3088695),(933,3449143),(934,16926990787607296603275286),(935,3547447),(936,9298276032309361516649),(937,123709890977992),(938,32989308665882),(939,544759813427198308464242081834),(940,32644945066126123295170586),(942,837770147750010995),(943,136355885244595),(944,4206317070399232958482),(945,127008291545235),(946,1824026575072108616),(947,13651153631026661310514),(948,1062974317032202355),(949,224306009833544),(950,127008291151986),(952,1837511533753065478),(953,8338770595064497520754),(954,9335038906177552965786),(955,71032730812578761746538634),(958,3481935),(959,3514703),(960,539789007449265794708884676622),(961,3187027),(962,1801502528748806162),(963,8707921672962785812686),(965,851283145722814619),(966,13356005721448725102666),(967,227808473316451472254693490702),(968,8597119600882812846255),(969,896306371617738378730550288463),(970,3514715),(971,1085496717980950733),(973,11585118278274758623261),(975,10551785325185745502233),(976,1062978718636040331),(977,3023201),(978,126455515504777),(979,53332488618016),(980,36573880323514957748928556),(983,1035930730847658123),(984,1058470170803527855),(985,563012631691485213),(986,3481959),(987,4612231017211466842174),(988,708167595791297905581151739918),(992,3383659),(993,3416427),(994,3481963),(995,562982392370012186),(996,1058472919313989746),(997,1058466873409667279),(998,7018540696129529389610611375349786),(999,1035941176275222675),(1001,13651153631026661179442),(1002,1843320),(1003,4612231017210392854588),(1004,8634062628076712738963),(1005,1085496714558021798),(1006,120410416455815),(1007,65289669010057027776749704),(1008,3416435),(1009,3449203),(1010,138546586230899),(1011,1612407420834603046),(1014,13355924648406880313355),(1016,4612194984014522073136),(1018,115461137359001),(1019,123703447691379),(1020,3449191),(1022,53332220182560),(1023,7018308004812538888719964559761467),(1024,9298276025712023183453),(1026,8892172917275381571719),(1027,32989308600346),(1028,100617260753031),(1029,10551803352778528759833),(1030,3473467),(1031,522480784197009458),(1032,4612194984015730008106),(1033,7708172341677700124820318760296474),(1034,481918149437308975),(1035,37782879731931553494065183),(1036,279249568330498086),(1037,871584748658467005220858331168),(1039,1053944579131260967),(1040,8486322008206566809616),(1043,127008761045127),(1044,463901001410535438),(1049,9298275989428407902297),(1052,6936818045462168944774),(1053,8633859946850014077069),(1056,8043600154838469697559),(1058,927837191353401366),(1059,517946946456313882),(1060,14508844018487257410519054),(1063,8043618172539943247899),(1066,517946396431958042),(1067,623994323835055808988771237944),(1070,8486430115495793778730),(1071,11409866798),(1072,4464621029226359275576),(1073,4612208498113751253054),(1086,4169432578454475628561),(1090,9334894770645156020338),(1112,86871888511009),(1130,5111781306087595876911198669094972),(1131,579425459884845125990410076198),(1136,120411019886726),(1140,563003285842821152),(1143,7140032177226632345236223594078240),(1146,9334894775044410531954),(1148,120411020378226),(1149,247715023680618510),(1150,67707889093214920880947226),(1151,14832836817),(1152,13893189833),(1153,12322934001327489499150),(1154,118761484574924),(1155,1135037413930393772),(1156,4612122915973915475997),(1158,9150621011627119288416),(1159,9150621011629736509529),(1160,113813212446865),(1161,9150666051479267565703),(1162,13355924648408021327914),(1163,1697919188905623600),(1164,1058473471284658290),(1165,954876934013632657),(1166,14564294809),(1167,1053968764359983142),(1168,123709085573234),(1169,12766200861180406939674),(1170,13872496542763753201752),(1171,2892063),(1172,4169401058206027333664),(1173,127558852403335),(1174,4464621029225822404656),(1175,409860003831472150),(1176,1116992773346967574),(1177,12987016787981636984849),(1178,1058466873409683663),(1179,8670811986191574941810),(1180,9298240005718076661856),(1181,124257096065138),(1182,29319845736440270149992480),(1183,37782289539703984942719001),(1184,1720409),(1185,1751932692720738310),(1186,123708951330963),(1187,3099395317540793450536),(1188,8486515705333084176584),(1189,1058466323049865370),(1190,139102919499930),(1191,74962256311735308865028210),(1192,120960977551474),(1193,1892559),(1194,114363102093451),(1195,2039904),(1196,129204361674891),(1197,7708211984171665776226566818062434),(1198,94909975052706117683920943),(1199,623989487689330235919275655198),(1200,116562259992721),(1201,71334740879533037279838348),(1202,124255217016946),(1203,129205167055014),(1204,11142297321521979711530),(1205,102816686727282),(1206,2039932),(1207,846779546565165170),(1208,2482463),(1209,100616522227758),(1210,13208693013371295645766),(1211,279803768576604378913216659487),(1212,14564352207),(1213,11142315338119512449038),(1214,1044962120431952007),(1215,842271545871089778),(1216,123708951281809),(1217,15100797073),(1218,1135043461982617785),(1219,14020088512500382261301),(1220,4237642543515028428393852329292736487647207468),(1221,109962371203209),(1222,1712329),(1223,1139531116342124698),(1224,1085484072322023622),(1225,1053963273782313099),(1226,3984978655114472964138),(1227,7969952822572371615880),(1228,581900130816564151434351984796),(1229,9150666051479267647654),(1230,88521223381088),(1231,121504357154906),(1232,85768014356507),(1233,1139547609016713330),(1234,1843312),(1235,12987070831177367224352),(1236,1040451924406165709),(1237,3514721),(1238,990912328102027398),(1239,120407060603014),(1240,3383643),(1241,136904701501644),(1242,1504321028166901774),(1243,3416379),(1244,72845344589573134576918664),(1245,707150362641645626),(1246,102814874558598),(1247,120407194837145),(1248,8855491084563197567006),(1249,98967926202513),(1250,127007553347786),(1251,1139531116141191322),(1252,3481903),(1253,75262532168530987465097330),(1254,85770296074299),(1255,120407194820742),(1256,1292586425543950368),(1257,66496823744058005491163275),(1258,3547439),(1259,96768768712843),(1260,127005875388591),(1261,1139531116342493384),(1262,3416445),(1263,102815075917963),(1264,213310893555784),(1265,102815075917971),(1266,842261101919944838),(1267,463901001343385614),(1268,12322785372643577421855),(1269,842269349062525062),(1270,14698610835),(1271,102815008776326),(1272,8670811988390866919538),(1273,12550660235),(1274,131953543487662),(1275,12986944727088460570656),(1276,98416693690502),(1277,1139547610090455154),(1278,120410080493682),(1279,120407261962387),(1280,3383631),(1281,34155733468823776454246414),(1282,3416411),(1283,136901479964807),(1284,13960339657),(1285,108203104070562660382826534),(1286,9150666050929377599622),(1287,10551803340134145040398),(1288,990912328639283339),(1289,127005875364010),(1290,15100354663),(1291,1085494515534741673),(1292,13208413754460270542886),(1293,8633787858466026315806),(1294,8634112177563386011744),(1295,424),(1296,309519165923631669388991914015),(1297,14295441555),(1298,102816686727315),(1299,1135030266030686301),(1300,120960977428627),(1301,9298240006266692165771),(1302,8080516178031825715357),(1303,127007553347719),(1304,124259109585010),(1305,6494024117452704669832),(1307,8486484158686758821927),(1308,7505387883296789250697935456788507),(1309,37782879876059936313393181),(1310,13893156945),(1311,102816753819802),(1312,17833685210871661313736710),(1313,1918659564040838266886),(1314,32340684347767820887670790),(1315,13208332681418425950255),(1316,91277847263391892178780174),(1317,1612380482732572742),(1318,1053944579131490442),(1319,132505379938511),(1320,240186966941153587736965496846),(1321,14020088509751603503133),(1322,129207784136843),(1323,56826413324833400894414988),(1324,111225640025575111036100625),(1325,9335137998015013806255),(1326,1040455772629549103),(1327,129205167063215),(1329,120410080764051),(1330,990912328639144083),(1331,833266548525621383),(1332,12685009069),(1333,11745444009),(1334,109411771653779054783848495),(1335,132505044328583),(1336,626446022704158281875865084041),(1337,28110587807869520008265734),(1338,37783101309046414865981457),(1339,4206235996809310306322),(1340,7637875372410832879761),(1341,4612194984015327379516),(1342,8670902070828439232627),(1343,136351656902713),(1344,1013430326843285711),(1345,4239479217460481894408915371786376),(1346,1035943376842064055),(1347,126457931743366),(1348,14698143878),(1349,102816619479154),(1350,13577366650333239574576),(1351,950359589014364275),(1352,15503843530),(1353,15101190345),(1354,1058469622188712090),(1355,14094229639),(1356,116562125750471),(1357,12987016787981905428497),(1358,1058469622188753101),(1359,14832779468),(1360,127007821783240),(1361,132505044336841),(1362,547222696003848360892736569480),(1363,2914864812663677116442),(1364,1035928531555958918),(1365,15503917257),(1366,12987016787981637378080),(1367,127005338452103),(1368,1720521),(1369,120410617782426),(1370,14698143891),(1371,86441553675610017862246425),(1372,15101239494),(1373,15101272268),(1374,69520097640890996618215539),(1375,14094557319),(1376,115462613647498),(1377,136351858401432),(1378,102261762416683),(1379,129755929460842),(1380,1135043461982617789),(1381,15237960914989107077151),(1382,1121511768218574962),(1383,842273747041992818),(1384,13651540942794041221170),(1385,1099002566443196530),(1386,124259512238194),(1387,14698610802),(1388,1139539913039519898),(1389,13691830425),(1390,76171182126839191989338268),(1391,1058466323519627465),(1392,824257699667894444),(1393,1058448728715903022),(1394,131957033476273),(1395,101167352160403),(1396,1049462423068196978),(1397,1058448728715944075),(1398,9298167922280885215325),(1399,86441110967250403264249873),(1400,3948017612972844769342),(1401,4612122917624525439038),(1402,16711950546),(1403,1053956124540297330),(1404,891803995953307783),(1405,1013430876397371545),(1406,83566574952471),(1407,109412682498185),(1408,123709890961565),(1409,6752305564330484711562),(1410,123709756219506),(1411,134702725243050),(1412,240186966941153587736965496854),(1413,129205167055017),(1414,1139534415481421978),(1415,15503868111),(1416,12765709902292852490266),(1417,1013413832088191132),(1418,1117024664621220021),(1419,32039412254177976394006534),(1420,1139539913509396685),(1421,1139539913509298381),(1422,10671562897),(1423,13577312604388663763017),(1424,123705729720467),(1425,13577312604388730871887),(1426,7453250304037310570635),(1427,481917599077490714),(1428,12987052816778052313120),(1429,136903895752818),(1430,8634067138824910782578),(1431,579423645831947342402778808346),(1432,1974392),(1433,104576031409769848825667615),(1434,4612122917624927993888),(1435,13208949747138566045766),(1436,56221766037669437796352171),(1437,1053962173464789127),(1438,12483739711),(1439,66499000698567076326113426),(1440,416),(1441,1058470171138973835),(1442,109413756493959),(1443,8634062628074497925258),(1444,1058470171944542347),(1445,13208413754460270772294),(1446,12282372265),(1447,1121523315976364201),(1448,1121520564311597170),(1449,1040455772629491847),(1450,16712114386),(1451,856725842479575808657630912538),(1452,923349534779777160),(1453,1058466873409265803),(1454,7674566194725924208775),(1455,76171477279255118197964914),(1456,12765561280205473407007),(1457,1058466873409683661),(1458,2072688),(1459,1135028616763613340),(1460,9298240006267967332527),(1461,1139531115805499549),(1462,7969898749689559416977),(1463,1058472370967634059),(1464,8707921672962785788108),(1465,981886983818403975),(1466,101167351881842),(1467,120960976576539),(1468,15503868039),(1469,8670987648569691291822),(1470,842273747646120104),(1471,12550660253),(1472,9298240006267967611082),(1473,76171182131349938308202610),(1474,9298240006267967471818),(1475,15100797081),(1476,13490135175),(1477,70730646931628243549544618),(1478,111225787599529900205940815),(1479,76171182131347190535807180),(1480,1769555),(1482,623984045235574534627597467680),(1483,544757697290793403921059741836),(1484,123155906756641),(1485,911200040096166688525549699102),(1486,129206643695786),(1487,931039717331005828323848421448),(1488,139103053611165),(1489,1666456664415027250),(1490,113652604788732243011837993),(1491,14020088509751939129436),(1492,14496194631),(1493,990912328638898323),(1494,127008761110663),(1495,15503917191),(1496,139103389261938),(1497,1062978720179503218),(1498,136904366006386),(1499,15168348274),(1500,127558852616358),(1501,1139534962686836850),(1502,428),(1503,130305953980587),(1504,1062978718434410635),(1505,116010826260627),(1506,61147003124512628533347499552801423432),(1507,1769543),(1508,1630361895557636173),(1509,3357640721874572009491),(1510,9298167939323516395550),(1511,8264934065427111280673),(1512,67707963308071667656384545),(1513,114852565094406983399596124),(1514,1058466319492538482),(1515,8523382169133691535474),(1516,1058466873409495179),(1517,8486484171884657164403),(1518,9150666051479267508390),(1519,5111761502069503500065462410526762),(1520,1139531114798792861),(1521,76171182131347188388020363),(1522,6899902032168378056819),(1523,1062978719843836079),(1524,3357586677029776121870),(1525,12322933991431280402446),(1526,127006882013353),(1527,9150404784419448447030),(1528,13577366650333038387277),(1529,355810211233259542),(1530,846779546564911218),(1531,905332938857717908),(1532,8265069173412978876431),(1533,121510733349021),(1534,8560329705972183711912),(1535,837770147146121331),(1536,1040433780785995891),(1537,1085496717980852429),(1538,16711885004),(1539,71032730754029767500349595),(1540,6936818044912748806259),(1541,13893214406),(1542,911193692718559914615343013959),(1543,102816619479187),(1544,7969817691493806317713),(1545,9187528014429362528439),(1546,842273747645841542),(1547,1013430327245922507),(1548,1053962721274683506),(1549,1017933924591100018),(1550,76472823218374094898806817),(1551,127007485812875),(1552,130306826453197),(1553,1058469621383405766),(1554,1085496717980688557),(1555,1121511768487010418),(1556,127558852821199),(1557,1058466323519676623),(1558,9335110971468507898056),(1559,8670987639222433071242),(1560,9298240006266356580493),(1561,117108257144966),(1562,14497210503),(1563,986399382491603098),(1564,15503917263),(1565,129206576603275),(1566,76473708738656327737770163),(1567,14020088512500852293692),(1568,886396504000112935318688727112),(1569,1622099),(1570,13577920662914648899632),(1571,13960339531),(1572,65289816399338940839116936),(1573,36272091640008665385730100),(1574,121510599155912),(1575,14496784531),(1576,7707625170669437038695704552898632),(1577,14496718962),(1578,986399381619105906),(1579,990912325082046578),(1580,129206509478033),(1581,132506252337354),(1582,120410550640754),(1583,13893156939),(1584,842266599142613106),(1585,1040455772629557383),(1586,8338914711901907861618),(1587,981904029939548275),(1588,127007485812883),(1589,500916249596007452945182734355896176640080),(1590,9150666051479267909830),(1591,130306356666570),(1592,34155991763780352463994912),(1593,13208765039629923311714),(1594,12322906976431257542670),(1595,1035930730914758803),(1596,995415928669298886),(1597,87421711704209),(1598,1058470171273437386),(1600,126458535723155),(1601,8375664079363223412871),(1602,856730678146176996341057290266),(1603,1117024664487215239),(1604,15101116569),(1605,14020088509751536082989),(1606,1058472919582457970),(1607,14020088505352482938909),(1608,481918149437284378),(1609,1695879),(1610,12765561280206010277919),(1611,851283145454321821),(1612,103916399558813),(1613,1842004685268148230),(1614,1824007878944710662),(1615,123709890822301),(1616,102816485294234),(1617,1139531114798727325),(1618,309519165923789306921090285597),(1619,18136064199188913963900942),(1620,132502896590993),(1621,1058449279075868826),(1622,83571004678233),(1623,9298276030114096889970),(1624,13872514559911175979096),(1625,1035927981598785670),(1626,8671005642625087791238),(1627,109413152407687),(1628,124807925784691),(1629,120960977551507),(1630,1044962122311000233),(1631,1053962173465280650),(1632,1040455770481967273),(1633,986399381686542483),(1634,6899902034917157068915),(1635,846779544618819698),(1636,134155586650226),(1637,124257364500594),(1638,129205167055002),(1639,1121520564580032626),(1640,3579082724900241408017),(1641,103366643761299),(1642,86441553689108172293513230),(1643,136902486712486),(1644,10671595673),(1645,1008893188419747873),(1646,114363102478471),(1647,13960339591),(1648,67707963312575267686416417),(1649,127008291569818),(1650,614090803299794646622169186336),(1651,1121523865061097589),(1652,14698102898),(1653,1135011021960126620),(1654,126457662824562),(1655,120410416431258),(1656,8338874179505261527154),(1657,136901480038553),(1658,4868288383930469227183953877917722),(1659,1053944579131490459),(1660,7526992244335807979656),(1661,8634116660276319305863),(1662,1585382524065644576),(1663,9335174021861613166706),(1664,7464550728467797728579036809797680),(1665,76171182126785859567468604),(1666,111230030490288337657126959),(1667,9298212923639857995875),(1668,995408780903792754),(1669,8523413689381267292294),(1670,102265185861665),(1671,136899802136609),(1672,1135039063399309484),(1673,127008761307302),(1674,127007821758663),(1675,1666447868322136114),(1676,37783101309053563839307835),(1677,309519165923789295375412863002),(1678,129204025663563),(1679,15101214873),(1680,130304812982440),(1681,11437499272096421175334),(1682,127558852665510),(1683,1908937),(1684,1067464173972308107),(1685,76171182131347190535766170),(1686,76171182131347188388020378),(1687,729159),(1688,13651396827605965365330),(1689,9150593983438795636888),(1690,14698143883),(1691,13892198475),(1692,11585118260682304167978),(1693,30829600828698431366184966),(1694,8634112156672665083962),(1695,134155586986098),(1696,129207784546474),(1697,927828394320977935),(1698,13577312602188029493265),(1699,1589869078779486234),(1700,123155906691105),(1701,1098993770350174322),(1702,91277847448039477437923375),(1703,1013425375483756577),(1704,544757696995631995089851752600),(1705,8080619774019407945867),(1706,23575750664013640577925126),(1707,120407999996018),(1708,13577731441903123890273),(1709,113260301246479),(1710,164378196393990),(1711,17531121683048928624328710),(1712,8670956105777965752434),(1713,986386185264988307),(1714,9298176929482153582706),(1715,96768433111086),(1716,9298276030114298216562),(1717,100617461899378),(1718,65893947393870761792094364),(1719,9298276030114432434290),(1720,11812552750),(1721,12322906976431257542726),(1722,69521020050158875686846579),(1723,129207717552242),(1724,120407194689650),(1725,127005405601927),(1726,1058473471284396146),(1727,101716571013289),(1728,842274846889312426),(1729,96768768680071),(1730,950361788238839923),(1731,123709286916241),(1732,9298276030114566692978),(1733,986385087162572914),(1734,132503232192687),(1735,1085496717980590253),(1736,1058466873409249419),(1737,129758144512139),(1738,13577348635934797389872),(1739,9335110950026084720754),(1740,100616455217266),(1741,3948013103325701980174),(1746,132505379938449),(1747,990912328639144093),(1749,1117024664621359272),(1750,13355929156955920621615),(1753,1121523315976298665),(1755,614090803558139179633424580776),(1756,5030631863957386563715866889134251),(1758,132501755133982),(1759,6863017556719449718930),(1760,981901830581215370),(1761,8671010170416454492330),(1762,1135030266232520905),(1763,321263112565330333312722423503567937839244),(1764,129207314809039),(1765,123708951314577),(1768,123709890978009),(1769,1062978719373934731),(1772,8302025743848803926161),(1773,13208386729564038815782),(1774,129207314800794),(1776,9298240007368015610001),(1777,13872496542763753201720),(1779,1974368),(1780,15089576277628300705802),(1781,828762948495466634),(1782,990912328102273181),(1783,1058466323049701515),(1784,1035946675377078406),(1785,76171182131344440615600298),(1787,13356577678601401155626),(1788,87421711769690),(1791,123155906789409),(1792,87971601817739),(1795,8707921672960638042284),(1796,842274297670369415),(1798,114363102126219),(1799,1302555),(1801,1837537373954220104),(1802,1062942976655351883),(1804,139100906021032),(1805,127558852329607),(1810,9298240006267967250602),(1811,120410617364555),(1814,13208413754460270772262),(1815,11437499272096421175318),(1816,1139513522210095258),(1817,3357663246472329019406),(1819,846779546028318867),(1820,8486430115490425069607),(1823,8265123242997524987979),(1832,115460466360455),(1834,1135043461982658745),(1836,1085496717511073962),(1841,102816485187731),(1843,1080965627274182828),(1844,109412398870107956040917039),(1845,72543223806133317556904076),(1847,14496981139),(1853,1085494518957334697),(1855,15089702393262884872232),(1856,9150666051479267565734),(1857,1842038771873669164),(1861,1914089222441812010),(1862,106390084321065885076029457),(1863,1058466873409659027),(1864,36573585112556085078188038),(1865,100617126535303),(1866,106390785351392678063595552),(1867,299598718729367594470465421318),(1869,1085496716705767594),(1872,1751930493697449994),(1873,117581244339748101895807014),(1875,3911169165217732329512),(1876,8195009592078595304595239553302568),(1877,1823983689688825871),(1879,132502896558225),(1880,1062978718233125037),(1881,129206173704365),(1882,129207314800711),(1883,7969714102104837218440),(1887,101167352111273),(1889,9298140851200600817696),(1890,127558852329543),(1891,9298001285247925452954),(1892,11812519982),(1894,66497856824778177679360139),(1896,1058458625931436205),(1901,102816082665617),(1904,100617059377297),(1905,113259361722383),(1907,139102046134353),(1908,981871590655615111),(1909,8855364983771751915550),(1910,981886983952621703),(1911,66498483964537087903039633),(1913,66196547657538609962229900),(1914,6789217058629136621704),(1920,1116994424628740273),(1921,8634098644228005576842),(1922,9298240005716868702286),(1923,936836693155217457),(1924,132503433502889),(1925,9298212975316300472413),(1927,1135036313881665675),(1931,98967926169768),(1932,108203104088588605979025455),(1933,931005871798913197877985361976),(1934,931005871798895159290219675704),(1935,7600896314764337471503),(1937,87421711687819),(1941,1139514621117661341),(1943,8154384211972057038987),(1950,127008828440743),(1951,1117024664487215311),(1953,9150593986187239162008),(1956,1058470170803527819),(1960,3874072990348069928984),(1963,111225787635561995961163824),(1967,1040455771018895529),(1968,1040445323779063942),(1970,716158662213771398),(1971,11585118260681968443421),(1974,729171),(1982,1302561),(1984,76171182131347190535807123),(1990,10671570977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567365 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f214ec72d1151 0x22a445384451eda 0x28d60028b3a9217 0x17c07d829d1215) (w 0x136c2478922853b 0x159c3ca829d0b36 0x17c1388967146a 0x60c09680fb16fe)) (q (w 0x229a138c181030a 0x15da14ec8ab0bee 0x319c54b459b8e5a 0x235602f88d48bef) (w 0x242e66389eb06c1 0xa6e02f85390535 0x49409482710015 0x4a62528338824b))) (q (q (w 0x322092c1250305 0x384266815505da 0x331c25484db016a 0xd3a064c9e30592) (w 0x41429c836f1026 0x229c14d885081c3 0x3ec0958115114a 0x22b445a818312a6)) (q (w 0x55667d800a820b 0x66c4128cd11151 0x21440bd83db0612 0x1e5428b880301c2) (w 0x224c2b289b70ace 0x2ad4453417b824a 0x254c452815502f6 0x22d459e88ad020a)))) (q (q (q (w 0x129c6714105824a 0x22a2093c12702ab 0x22cc4d58af5134e 0x1e6c0a684e30eb6) (w 0x2c442882ab09b6 0x229c0c181130836 0x49444988b5024e 0x3a4042803282f7)) (q (w 0x842e583d917da 0xedc5d7818104f2 0xce0bd800b03ba 0x454428836f108d) (w 0x494449818301f6 0x3c3a042c033116a 0x41401980850b56 0x2160028cb48067))) (q (q (w 0x2142074ccd11149 0x4540c141058b1a 0x5ee0258ecc822b 0x9c62b585a31d15) (w 0xd3e02f88bb117a 0x22b44528a3b10a1 0x2a409e816486df 0x13362e88dda8153)) (q (w 0x227444d8f1910fd 0x220415586ac8acb 0x22b478c88808ad7 0xaac593475b9156) (w 0x5de03a81768f37 0x105a409c3971e85 0x67c53f487f8a86 0x278e071808c833f))))) (q (q (q (q (w 0x2b5c27886db0909 0x254462e8421073a 0x2c4057867c946b 0x298612983829477) (w 0xcda55aca3b0015 0x140c2cf4af585ce 0xb464f805b0102 0x2dfe2a780988a07)) (q (w 0x1d125c9c5ab16d1 0x241c33146bd8d7a 0x1d1623c844b0f22 0x9da3c8c0671051) (w 0x26844534277843e 0xc0c0e48300920f 0xc0e27f8b6c8393 0x23ea4d0c4ff1731))) (q (q (w 0xa04136438d871a 0x5bc75086f1037a 0x16dc2e588aa97db 0x1dfc2e7835b17d6) (w 0x15842b3865113aa 0x21ec321843300be 0x30721adc82508be 0x25946744561961a)) (q (w 0x53a2e5cc650b6f 0xe7c5f5414f80be 0x30760fd81b8961b 0x23625efc05f17bd) (w 0x14e43eb48019002 0x236645a88a710a2 0x22d262ecd031165 0x1aec6fc89cd939a)))) (q (q (q (w 0x496092887a98cb 0x87263fc61304e1 0x11442cf4cb58482 0x33463ae815a998f) (w 0x2bf23c8c2830f21 0xe7c6444cfb89f6 0x110e02f84429b3b 0x5826cfca051681)) (q (w 0x274a6d0c049009a 0x6a42cf49d38346 0x27344494da388ee 0x1c36386800a939b) (w 0x36a60c28da11bfd 0xfdc024817f0739 0x11320bfc9611236 0x329445a43f79502))) (q (q (w 0x22a445688af1126 0x32cc43d491b90a2 0x2a343d18e8c9503 0x11c61847a388ce) (w 0x329625680989863 0x15e02b8f2f02c9 0x36be1cd85571949 0x17f62fe85a11991)) (q (w 0x38226d8c5ad15a9 0x30e26dac1b70652 0x19845174dbb89c6 0x30ac4c846619af6) (w 0x16ac3cb87369323 0x30e41d889908e6f 0x13e461c499187fe 0x30ae36c8b6889f3)))))) (q (q (q (q (q (w 0x1a6414c8cc10371 0xa662d58b93045a 0x3ac234ccc231575 0x1a840dc462b8c56) (w 0xa3c13c462b8c56 0x30e447f89c49727 0x1c0c368872a9847 0x281c0dc46d183b2)) (q (w 0x171c26f472b9b6a 0x36d62d586e3140f 0x12746da85ab1b85 0x350438784da9b87) (w 0x2a6e1cdc30b56 0x2d7c1db8dcd8952 0x13c36e8db50dc2 0x32f26e7cdc31766))) (q (q (w 0x36e459c81b9183a 0x2c37082c70582 0x2dc437183b5126e 0x373c1cc839b1462) (w 0x36d42d58bb3009e 0x1b8c5c149379b86 0x24dc30186dd0736 0xaec5fe4b399b86)) (q (w 0xb2a5c1c5ab036a 0x35f45c1825103aa 0x6d46df42518b56 0x9441e785f31336) (w 0x6d46db43cf8b56 0x8c41e78caf1ad2 0xedc254800b1e1e 0xe7431486e116be)))) (q (q (q (w 0x180c36e8db50b56 0xf3e59c8dc3126e 0xf3e1e783ad1b69 0x180e037810d02e9) (w 0x2e4a49bc0cb1bd1 0x325c39d499b83a2 0x17c37c86009673 0x1cb43574b838bea)) (q (w 0xf9c28488510712 0x17d4109836f116a 0x94c14b436f886e 0x6cc73543898122) (w 0x69c02d82610712 0x27d404843898dc6 0x69c3718389172e 0xe2602d839b04c2))) (q (q (w 0x26f40dc81d31515 0x27d64b7837506f2 0x2e4e2dc8ba90ce1 0x2e3c1ff8c7d1b91) (w 0x5560aa87ce972f 0x79228cc519153d 0xe720f2c9671616 0xffc4fe4ba99712)) (q (w 0x2f624f80bc97fb 0x21a22f5c5eb1af9 0x63641e8825031a 0x22d4456868305a5) (w 0x30a2169c8b3114e 0x60a1eccc3907b2 0x2c643874c1d8226 0x2aaa58cc5ab15ae))))) (q (q (q (q (w 0x373263ec39d0e1e 0x22d264bc4db175e 0x22a4453893d0a66 0x6145ac8480927b) (w 0x18a45d983e1127a 0x253c36d83cf129e 0x6c24784a50d62 0x1c3c48c87c909c2)) (q (w 0x2ebc1db81e309c6 0x381c0e881b88037 0x17820f1c6db1b72 0x120622286c90a6a) (w 0x1f261cb86db1b71 0x17844d5853519f9 0x339435187210ff6 0x1b2c0b388511152))) (q (q (w 0x81459e80ef030a 0x1f240dc85e7040e 0x1a040f18d7d0b9e 0x19fc2bd82c10156) (w 0x25942548ccb1276 0x325c005881309c6 0x109c1fe84230db2 0x35043168bb307ea)) (q (w 0x2c6463e83cf072e 0x59e00d85ab1762 0x16ac2548bb716bd 0xb2c58a825083c7) (w 0x32bc0da81e0840b 0x3504212822f040a 0x33c424e8c7d072e 0x6c0f1800b0b56)))) (q (q (q (w 0x81624e84da83c3 0x782165c70f18fa 0x18a400584251e92 0x6c0f182cb0b56) (w 0x350c26883aa83c3 0xeae337843319ea 0x3d7c1038ce1011e 0x32bc0dc838304a2)) (q (w 0x21ec02f85ab079e 0x25c43dc420790d2 0x5ec452807904de 0x6ec56482f119c2) (w 0x6d415d8bdd1992 0x7840c18869040e 0x342443d805f0c52 0x2ecc2158c3b008e))) (q (q (w 0x13c11782290462 0x6c0f1800b0096 0xb2c6a082090736 0x6e2027c3cf0b56) (w 0x5ee2d58b4f16a2 0x23c5e783ab10d1 0x17ac0fa81f90306 0x16ac52a83cf0372)) (q (w 0x1e043c7889683c3 0x343c4e6884f1ab6 0x60c1398869144e 0x123c0f086951992) (w 0x18a4215817b19e2 0x3424303887b00be 0x8bc114823112a6 0x2452a804707fa))))))) (q (q (q (q (q (q (w 0x16ac1658d410412 0x11e0b3804f079e 0x2c64b84a90d55 0x59c00d804f008e) (w 0x33a44fc8ad4808f 0xb2c6a080471aae 0x1382023c5ab0036 0x2ebc1db85c70cee)) (q (w 0x16e41df86a2809f 0x16b42e541678bae 0x7861cf8a1882f7 0x33220f1c37b06c1) (w 0x14c20fcc29f0d02 0x1bf422b86031d42 0x17c2b386c9088a 0x14c41df8624840f))) (q (q (w 0x18fa114c05f0afe 0x6cc14786630db6 0x9ce6938bb884a3 0x2bca165c9611875) (w 0x1dfc5de42f180be 0x3ca1d5c9e90707 0x13ec0d28eb70406 0x89c60442038172)) (q (w 0x77c66b442586f2 0x1346964427876e 0x13461188c8d0b56 0x2aa229ac23117c5) (w 0x168c473456784c2 0x145e02f85168af7 0x2e8a222c05f0889 0x1b1c72a457f891e)))) (q (q (q (w 0x2bdc33e85f50986 0x12a46298b75058e 0x27ec5dd833c8b73 0x24c28180908baf) (w 0x3222281c47701f2 0x3adc101802f07a2 0x179e25480b4805f 0x9aa136c05f04d9)) (q (w 0x17c137426b80be 0x54602f815084df 0xc120bac05f02e9 0x17c180430580be) (w 0xc1e02f83068603 0x2cd2267c05f099d 0x17c28a45eb80be 0x18fe02f8b088a2b))) (q (q (w 0x158a2afc05f0abd 0x17c578456380be 0x162e02f858a8d57 0x3352363c05f15dd) (w 0x17c6cd46c980be 0x1b3e02f86ce8e1f 0x1c0236bc05f0dad 0x17c39e470180be)) (q (w 0x1cf602f87d68e43 0x1fc23c0c05f1c65 0x17c40c478f80be 0x15c602f85708f73) (w 0x12ea35fc05f0d7d 0x17c42b44bb80be 0x1f5e02f88608f93 0x21f23f8c05f10c5))))) (q (q (q (q (w 0x17c48447fb80be 0x213e02f89289033 0x3b0a42bc05f1259 0x17c0be486180be) (w 0x1ede02f87b682fb 0x2652300c05f0c01 0x17c46b486380be 0x235e02f8b9490fb)) (q (w 0x2942407c05f101d 0x17c672490980be 0xc7e02f831e9233 0x2cba494c05f17d1) (w 0x17c33c492d80be 0x194602f86508cf3 0x10e20cac05f0329 0x17c5e5443980be))) (q (q (w 0x116602f84589277 0x142a49ec05f1441 0x17c153450b80be 0x25c602f8aa6854f) (w 0x340a312c05f0c49 0x17c249499580be 0x236602f88d88927 0x3a243fc05f10fd)) (q (w 0x17c63f40e980be 0x105e02f841693f3 0x29ea0bbc05f02ed 0x17c13849fb80be) (w 0x288602f8a4884e3 0x3172524c05f17d9 0x17c0e44a5180be 0x1af602f86bc8393)))) (q (q (q (w 0xb4a301c05f0c05 0x17c24042d380be 0x12064fa8ace80bf 0x3542260c16b0981) (w 0x6dc21249f5836e 0xce17a8032836f 0x109661c8c67161d 0x27f253dc0df141d)) (q (w 0x10a44aa49fd8802 0x129469a8009167e 0x27f4090843703ee 0x240908b3f153e) (w 0x10dc0fb89fd094a 0x57445449fd9a6a 0x2ef44d584db09c6 0x126c6a981930936))) (q (q (w 0x316c2258451149e 0x64e2008aa30356 0x207231bc5f10c6d 0x247a311c8230c46) (w 0x9ec1cf8a2b0376 0x27f4200844f1426 0x193a411c04b0326 0x283c308845104c6)) (q (w 0x22b437e860d1b92 0x201c6488bbd0df6 0x224c4348851101a 0x1004411887b115e) (w 0x12c07d89cd0326 0x3e404841938256 0x37fc0c4818708ee 0x1140958193030a)))))) (q (q (q (q (q (w 0x224c53d8850808b 0x11602281ac81f3 0x11602281210359 0x11602281310359) (w 0x17bc26f8c051419 0xe743ba8c230a9a 0x4c44e3894d0a4e 0x1160228401000a)) (q (w 0x240028a911579 0x11602289fd0802 0x16bc0dd8b49123d 0xe7c0258a1304f6) (w 0x27f4022844f19de 0x211c44040458802 0x32ca2f7c8930327 0x100454880050096))) (q (q (w 0x1dd62008cef008a 0x10ac4a884a5153d 0x2d243068dc90b5e 0x20360d6804b0802) (w 0x21bc426873f10f1 0x208436b882c9047 0x1bf44118679105e 0x172c24d89db177a)) (q (w 0x112c1cf8451149e 0x113c62d8cdb1202 0x3ec02284010356 0x6b409581310242) (w 0x1dd443d880d0b5a 0x4c4406817a8357 0x22020bdc045035a 0x1dc436b4821808a)))) (q (q (q (w 0x15940e186f50ba6 0x15963cd889f1136 0x3c41080d1115a 0x162c37e87f902ea) (w 0x10dc0bd8bbd0ac6 0x1dd443d80fb006a 0x6b4098880d0356 0x1e6c2e54771808a)) (q (w 0x16b4432887310ce 0x159415683069043 0x226c44e80730386 0x1a9c3a7838d11f6) (w 0x29221c6c5630ff2 0x227442d827f06ce 0x34c0b785650daa 0x1bfc3fc838d01a2))) (q (q (w 0x5ec353856313aa 0x20843b88881115e 0xd421b880d0356 0x3ec3ba887b008a) (w 0x6b409581310242 0x2a022c4011522 0x1bd20b7c0451d1e 0x1294292417b80de)) (q (w 0x6b60118b588357 0x5821c6cd2f0861 0x34bc50c44018162 0x9046af45658fae) (w 0x9061f389150bf6 0x1b7c0d98eb30c6d 0x3a6c4e287a10466 0xfd41cb846b0c52))))) (q (q (q (q (w 0x1f442da864c8367 0x9d2119c5170f72 0x7f40dc42759c4a 0x18de13c831308d7) (w 0x76400280e714ce 0x1b560ec89670626 0x9ea3b8c5a112e9 0x8bc78785a11496)) (q (w 0xb1c3b88d688eeb 0x1fb23b8c7750016 0x2b1445643eb87d6 0x1e8614888ae8eeb) (w 0x1fb602c838102d1 0x1e4406c45b0871 0x213630988629043 0xe2a153c2a704e1))) (q (q (w 0x5d21c5c53313a2 0x8bc6e9486781f6 0x17cc2808bae9137 0x1b3468845f39712) (w 0x226c202812b1a52 0x16d4336412b96b6 0x240608486f48d9b 0x114c17b84150f4d)) (q (w 0x1bca48acbbd0efe 0x43c44940cb8196 0x1b9c298494d914e 0xbdc00983bf12eb) (w 0x180c084850d087e 0x274629987b6938b 0x3a8410384e513c1 0x276e5de86fd0c06)))) (q (q (q (w 0xba24fec2891a91 0x1a0c18f4a498046 0xb0434a867c863f 0xbac16f867c8583) (w 0xbae1ea887a85bf 0xc7e450831f1145 0xf5639e853910a1 0x1dba0a6c14d10a1)) (q (w 0x3a8447d46eb8dd6 0x31244cb84da8edf 0x23ee4a084ce9143 0x19b24cbc1c30ac9) (w 0x1dba525c7151d4e 0x6f40e086f11286 0x9ac13682110416 0xa20e0c6a713aa))) (q (q (w 0x247456b402989fe 0x1294610891c8423 0x319c270476f95ae 0x9a253dc4df14cf) (w 0x10b40454a91887a 0x293443d40938126 0x35dc0c68389149b 0x2b5c00284fb1576)) (q (w 0x3df44588da7152e 0x6b448e4389894a 0x25441c48b991a92 0x6b656b8f7d030a) (w 0x6b458089a117f5 0x6b67be88b115ae 0x2e646ff8b8917f5 0xebc64443899efa)))))))) (q (q (q (q (q (q (q (w 0xe242a78753030e 0x16c04643899efa 0x26860c68abb0ea7 0xe242cf84fb030e) (w 0x157254fcf7d030a 0xc7a1c3c05b070e 0x13846c2888110aa 0xe1c07d812315fe)) (q (w 0xa5c0dc827b0412 0x944c5809113ea 0x61c0c6805b153e 0x20f427884f71576) (w 0x1b842cf84e309f6 0x3df40c286dd0dc6 0x24720d6c389035a 0x8c6ff81850ea6))) (q (q (w 0x6b45cc831f9a92 0xebc3ef43899efa 0x16c02c839d0372 0x3dc061808d0abb) (w 0x8c1c48a4901e2 0x6b45cc8dff1a92 0x2d720d6cf7d030a 0x2e2464f4389830a)) (q (w 0x6141c48d490b3e 0x9c04643899efa 0x2e640c6859f193e 0xe267be81850712) (w 0xf7c61a866515d1 0x156c64f83af004e 0x6145cc818d0b3e 0x9e0d68f7d000e)))) (q (q (q (w 0x167c64f81590051 0x3c4061855c8053 0x35240118a4901ee 0x6141c480270052) (w 0x8c45040279efa 0x61401381870312 0xc7a013cf7d000e 0xa67be802709f6)) (q (w 0x6145cc89a1004d 0x5667be8029030e 0x259c2078de10869 0xa5c0dc83871dda) (w 0x944c5809113ea 0x16c3718cdf02b2 0x13c427b8abb1602 0x2e640c3818d0dba))) (q (q (w 0x6140d680270052 0x3522012cf7d000a 0x747be818d1912 0x2e6455c8d86804f) (w 0x3df400e80270046 0x5b44914027804a 0x1e5421f843104be 0xe7c5b88bbd0efe)) (q (w 0x3df45d784df0b5e 0x136c247802508a2 0x126c24e84c704ba 0x13c436e88a509b6) (w 0x11ec23b8483193e 0x61c0c6847f1b0e 0xa60128f7d030a 0x9e413d81fd1e2d))))) (q (q (q (q (w 0x350c1c1843082b3 0xe7c00f815910f6 0xba407b84511912 0x30c6c38139114a) (w 0x9c0c284fb01e2 0x22847be8029004a 0x1c0c2802909f6 0xc5419b4029804e)) (q (w 0x1b4c36c869b0cea 0x22d43c788ae82db 0x94c31888ad02da 0x9f40fe8e671e2e) (w 0x7c215809302b2 0x137c1ce8daf16b2 0x36944b08b8909b6 0x292407b80f10186))) (q (q (w 0x942288007030a 0x2e646a48dff004e 0x28d20b6cf7d0052 0x6e409e832b0bde) (w 0x3ec1b282e706fa 0x3943f6816102d2 0x37fc0038005030a 0x2474216896111fe)) (q (w 0x352427a8da50dca 0x2e640b68501004a 0x229a072c0291efa 0x4f65de877f18ea) (w 0x6b66a481850125 0x6e40d681f50041 0x35246d286e50702 0x37fc0c280ef0182)))) (q (q (q (w 0x50445741ad9732 0x1a6c3398c6d1156 0x3040d686d30d02 0x61426a80e501de) (w 0x23fc2718dff004e 0x1b9448e842b1166 0x946a484f51b4a 0x3df45cc816d0a02)) (q (w 0x174448b40e58052 0x1b4c34088af124a 0x10ac45984e308a2 0x9f447f85010dca) (w 0x61448e80270126 0x39427083b71156 0x2e640b684f51b4a 0x947be80291a92))) (q (q (w 0x21ec6ad8828835b 0x220406081b9051a 0x2e640c28b4501de 0x22ac13e8d491bfe) (w 0x3bc173846a81df 0x24c1db81ad0702 0x61437280e509c2 0x36942808dff004e)) (q (w 0x24746a484f512c2 0x3df40148b9902da 0x37fc4d68025804a 0xa64c6808c804f) (w 0x2fec0168053030a 0x2c0138d491732 0x2db2049cdff004a 0x24c05c8bfb123a)))))) (q (q (q (q (q (w 0x37fc5cc80270aae 0x158445a40279a92 0x24e6ff84a7023a 0x22c072c1fd01ed) (w 0x24741ce81b9005a 0xfec06080c30d86 0x15640298da90242 0x61404988b50016)) (q (w 0x35246ff8b99004a 0x3045304093804e 0x3be02989d302ca 0x23404583cb18f2) (w 0x3bcc48e839d005a 0x2e640c2805307f6 0x5b635d8d491bfe 0x155c5fd802d19f1))) (q (q (w 0x58c1708258835b 0x2e425380b5035a 0x940c2816d0016 0x1aec6a48dff1732) (w 0x37fc0138093135e 0x940054027804a 0x2d61b28a508127 0x1b74293804902ca)) (q (w 0x1b8c09081ab0dc2 0x24c2a78d91030a 0x353a024cd0d004e 0x153c5d54093894e) (w 0x9c02484a70126 0x3e3401289ce804f 0x127c0054027804e 0x7fc018404989b6)))) (q (q (q (w 0xe72018c08d0122 0x1246c340939562 0xf5445a4049804a 0x22d2090c8a71166) (w 0x224c42888b3082e 0x1262cb804882c7 0xd943b4878714a1 0x131c09b825d02c2)) (q (w 0x9c0c284db093a 0x14c7be81870012 0x61c36e855b0dc2 0x2aec6c384831efa) (w 0xeac45e416d88f6 0x225478f870e835b 0x7d607d8c911376 0x21ec0fa81ad10e5))) (q (q (w 0x137c1cf83b91426 0x30c09b8365004a 0x9c2ad8f7d030a 0x3c40158af4835b) (w 0x12c30681ad01e6 0x102409b89d304ba 0x6142ad86e10186 0x120c2288f7d004e)) (q (w 0x2aec6c3800908fe 0x34340b686dd08f6 0xb92024c0491efa 0x940c28eb70406) (w 0x36745f5416d89f6 0x20940348bbd0efe 0x63437188af10d2 0x1267be8049114a))))) (q (q (q (q (w 0x6b675b80b114e1 0x22b20fac3811e55 0x15b445641ff8c4a 0x10a462781608407) (w 0x3adc5b68081073a 0x92a12cc0b9030a 0x7fa13cc5ef0756 0xe7c1dc82790836)) (q (w 0x22944538451004a 0x13fc4348027129a 0x23fc0b4836502c2 0x2e40c2891d085a) (w 0x3df40248dff1732 0x10b40b080b109c2 0x2e412c891d11fe 0x35246ff8b99030a))) (q (q (w 0x299a12ccf7d0092 0x80c4554279804e 0x21ec6ad8857033a 0x12c5e7827d1386) (w 0x4dc67080c101c6 0x229c4498b99030a 0x35246ff8053114a 0x253c6cf89228407)) (q (w 0x8ec0bb8a4084f7 0x19440f782f90dfa 0x22045de8755100e 0x22ac0ad85d10fae) (w 0x310c13d41779166 0x9e4101836502ee 0x2534454889308a2 0x36944578869004e)))) (q (q (q (w 0x9640058035114a 0x13fc2718d49004a 0x10ac28088b311fe 0x3df40248b99123a) (w 0x7fe5d981fe82ef 0x22b443d822f1739 0x5dc1cf86250756 0x229c5cc8451123a)) (q (w 0x2c43488a5004e 0x947be804904b2 0x7fc013866482ef 0xee41ce84210856) (w 0x229c228839f0796 0x9412c8027114a 0x5de0bb84df02ee 0x32520ffc6db0321))) (q (q (w 0x80e43488931722 0x7d40158295179d 0x4dc1018533116a 0x22a44538b99030a) (w 0x940058053004e 0x7fc7be8d491bfe 0xe6c5118d9f004e 0x37fc5cc80c309ea)) (q (w 0xe641cd84851efa 0x2582024c04902ee 0x3df46a48b99078e 0x2e440be41778092) (w 0x1b6445a853303ff 0x9c4a688a9114e 0xb4a101cf7d10d2 0x22a445388b516ae))))))) (q (q (q (q (q (q (w 0x5a40408cf884b3 0x82412c8ba1026e 0x192c42a83650c22 0x56c2e888810bde) (w 0x1f443ca82031166 0x22bc0bb8517177a 0x61443488a9129a 0x224c2288027004a)) (q (w 0x2584061847308f2 0x247461c88ab1bfe 0x1245cc8d4908da 0x1a4c33e40819efa) (w 0x8243678ac682ef 0x22ac45a8807142a 0xd944348893129a 0x30c09b825d1b42))) (q (q (w 0x2c09c86dd193e 0x22bc27d816d1872 0x11a4237818d0312 0x124040847708ea) (w 0x9c012818508a2 0x2a4c64f40499efa 0x62427d80818b3e 0x5b60c2818d1a92)) (q (w 0x167c5498c9f1a19 0x80e7be8049030a 0x7fa12ccca910f5 0x229c2968869129a) (w 0x1a3212ecf7d004e 0x1bdc1b287ef108e 0xc7430882450da6 0x1f5c32586810636)))) (q (q (q (w 0x22bc62285d1124a 0x14bc2c088b50db6 0x1f443f985830a66 0x3b4440851703fe) (w 0x9443488a9129a 0x22cc01388a71126 0x9747be82031156 0x9e607d88548407)) (q (w 0x22cc01280631151 0x353213dc20309f6 0x220462c88ad1e0e 0x21ec35389d504f6) (w 0x16c4558893030a 0x5b427f84f5073a 0x80c27d8dff0092 0xdfc372427b9efa))) (q (q (w 0xa444fe80a90372 0x23404883cd0056 0x9c0c2805504f6 0x13fc27a839d00b6) (w 0x13ec6ff804902da 0x202054cf7d0406 0x2e640c38a791576 0x3df40c2816d0152)) (q (w 0x285445540818092 0x1ffa054c6830d46 0x3c6c29688a71a32 0x138c06d859f1e3a) (w 0x145c3ca87f30152 0x1b8c0c28683177a 0xc602d803081b7 0x167c101c4f71576))))) (q (q (q (q (w 0x9406d827b8132 0x20f445a88a5004e 0x61c0c280490dba 0x22cc0408b99031a) (w 0x3140b040db9efa 0x9c012827a818b 0x61c0c280490102 0x9ee7be8b99031a)) (q (w 0x14b414bc6110f6d 0x2a4271859f0646 0x9ec2d785170fe6 0x1b7445a88b301b6) (w 0x3df401381851732 0x2f6a054c0810092 0x2d9c26f83d119f2 0x167c36e8949072e))) (q (q (w 0x9c012818509f6 0x36e05480810092 0x37c213dc9d11151 0x16bc0128b71072e) (w 0x20445a827b0c22 0x36c01388a71166 0xd042b888a885a7 0x22b42d185dd0cda)) (q (w 0x1a0c5a087e10f86 0xa4c70342e19166 0x173c37286630522 0x12416984e30d46) (w 0x18443418d490b5e 0x22d4459827b05c2 0x229445585170fe6 0x224c01388a70102)))) (q (q (q (w 0x2d2a149cf7d01b6 0x158c3fc85a3178e 0xee40d684d885a7 0x2dc41fe83970016) (w 0x37fc01281850c0e 0x356445441ad9a92 0x2c8c45442e18ba2 0xb4c45681ad0c22)) (q (w 0x1f4445985af0ba2 0xa4c45288ab0a2e 0x3df404080a901b6 0x2420d6c8af004e) (w 0x21ec6e3837f1386 0x17742fd82130c22 0x61445685a307ce 0x16c45288a71126))) (q (q (w 0x2a1a169cdff1a92 0x364c00580b90802 0x2e8402d82d30c5a 0x1b6c0d684ff123a) (w 0x22ac5a087c30526 0x16bc06d8dff1a92 0x3df40138025030a 0x36e05480810092)) (q (w 0x10d431686290dc9 0x2ccc43441ad87fa 0x1e5448e81ad115a 0x6b66a48053177a) (w 0x137c1dc83d10119 0x614543848f035a 0x229c44980990092 0x2c02988a5004e)))))) (q (q (q (q (q (w 0x9404080a919da 0x3df46a480db1162 0x2a406d809915f6 0x12401381850102) (w 0xe740588eee8103 0x2a605c8a2309b6 0x37c206dc0530119 0xb404880ef12aa)) (q (w 0x1b645cc850101b6 0x37fc012800b00a6 0x12404086e11a92 0x64206dcf7d030a) (w 0x36c6e280eb00aa 0x352401380250016 0x1243708b990a02 0x15604086d91efa))) (q (q (w 0xee405484231221 0x288c26f8b6d073a 0x352428080550172 0x2043708b991bfe) (w 0x1567be8025030a 0x6e412686ab158d 0x123c058815f05ce 0x3adc26d80f30056)) (q (w 0x9c45380b9030a 0x145c3f94081914a 0x138c33185cf0d46 0x22d434186e50522) (w 0x7047a840db9166 0x1fcc4348d5b0d46 0x145c13e824706d2 0x24426787b70e7a)))) (q (q (q (w 0x22cc34180db10f6 0x26404084e30a02 0x16c21784231846 0x2e841ce8893116a) (w 0x3df40138185193e 0x15451180d70092 0x12cc3b040818a5a 0x1f0c0bc82690bf6)) (q (w 0x18445de8b410f2a 0x22b420783e7086a 0x25c00485b30836 0x25e45288a701f6) (w 0x9ec45a86331cd5 0x96c423888113b2 0x3ae1b281850c22 0x1dfc3ca87cd17f1))) (q (q (w 0x64a0c8cbbd0f02 0xf840c8887b13b2 0xe7c04b80eb086a 0x229c45984e1114a) (w 0x2bc63483651126 0x13ec28080fb0162 0x16c054816102d2 0x614181839d0102)) (q (w 0x288c0248f7d004e 0xba040c0b900aa 0x6140408d4909f6 0x3df46868f7d004a) (w 0x167c2b48d0c8103 0x1540248f7d030a 0x136c06184ac812f 0x64e148887a81d7))))) (q (q (q (q (w 0xb9c07941ad8eb2 0x24401582530372 0x1240c28137011a 0x2040058053004e) (w 0x25c6a48dff004a 0x2520e0c25d1efa 0x24204ac02b01ca 0x61404a81f514c2)) (q (w 0x20400580530092 0x7040608d49004a 0x2567be80971bfe 0x6e41ce82571b8d) (w 0x234048802b005a 0x70406080c3012a 0x3524005805304ba 0x940c280971bfe))) (q (q (w 0x2040248f7d004e 0x6144f18168812b 0x1882072cd491bfe 0x22a41d5845b08ae) (w 0xf9c4ee849110d2 0x21ec0c88b4102fa 0x57c06d839f01f6 0x35240c280e309c2)) (q (w 0x13d41ce842f0a5a 0x1a0c6268c23114a 0x37fc27f8ba1116a 0x23427d85011166) (w 0x31346118099194a 0x154024818501ca 0x9c45384ff09ea 0x94040800b00a6)))) (q (q (q (w 0x25427d8d491bfe 0x30fc45a40e59efa 0x5a66ff852d1742 0x18443168a6d1159) (w 0x5a421a863d01de 0x6145a087c313ba 0x35246ff80531126 0x18440d6863a81df)) (q (w 0x22b407d843507ce 0x26402389d31b52 0x35246ff8053114e 0x184413d4169914a) (w 0x14c6d484348323 0x21ea0d6cd491bfe 0x31340a980db01de 0x22d40b48191035a))) (q (q (w 0xac071825303ea 0x2a840468091114a 0x22cc02980e506ca 0x224c453800b073a) (w 0x13fc2808dff1a92 0x20404a84fb09ea 0x3df40138025030a 0x25a013c0550092)) (q (w 0x2e640c3818d0406 0x6147be8049004e 0x48c6744027804a 0x592024c0271bfe) (w 0x47c16580530132 0x179a02ac027030a 0x2c4bf811b0172 0x37fc5cc8027004a))))))))) (q (q (q (q (q (q (q (q (w 0x35245928dfe8103 0xff4014839c812b 0xdd40dc802b012a 0x2e640c2805506f2) (w 0x8c46a480530092 0x9c6ff8081023e 0x100c3768df28053 0x2f440af809906f2)) (q (w 0x8c401480c309a6 0x47c0248b99030a 0x37fc0408053004e 0x47c02840299a92) (w 0x37fc0408053004e 0xdd40af40519a92 0x2f3437440558182 0x338403c836506fa))) (q (q (w 0x229404c83e70e42 0x22bc54180c312c2 0x9f414a81fd08a2 0x6e40158a33011a) (w 0x824112822b10f6 0xa44568049114e 0x47c6a4805300aa 0x9c5cc8dff0102)) (q (w 0x30c5414095830a 0x22c20381fd12c2 0x5fa045c02b011a 0x15c04c80c31532) (w 0x6e41bc816502be 0x15404a80510116 0x20408f80530052 0x2e6401381850092)))) (q (q (q (w 0xd82014cd491bfe 0x295c005811f044a 0x940c2805906f2 0x35246ff8b99004e) (w 0x1461b080268093 0x229a02bc2951371 0x22b41218bc10322 0x22cc02b88af0926)) (q (w 0x61427f8501123a 0x6e4015811f0052 0xd946a48b990092 0x37fc013837d116a) (w 0x245f2802880af 0x30440138dff023e 0x2e646a480490372 0x1540288057030a))) (q (q (w 0x9c5cc8dff023e 0x2aac4554029830a 0x304444087b90386 0x35245cc818507a6) (w 0xdf43c788b480a3 0x1441ce842919c2 0x114454188af0186 0x23413e829503fa)) (q (w 0x8c4519887b115a 0xac01482090456 0x61408f80550372 0x35246ff8b99004e) (w 0x7f455240298092 0x5840dc802b0e12 0x2c08d80b900aa 0x9c01281850052))))) (q (q (q (q (w 0x1246a48dff1732 0x6e415e80bc8053 0x2e45b6802b073a 0x2c48e8cf90236) (w 0x124014805300b6 0x6145cc8dff1a92 0x327a014c027004a 0x167c07880bb005a)) (q (w 0x361c05880b3015a 0x9c0c28a2309b6 0x9400584fb0dba 0xbc005402d8052) (w 0x61427d802d0312 0x1cf2016c029004a 0x361c2cf802f8a5a 0xd9426d84a9093e))) (q (q (w 0x9c08d8e6f06be 0x22d40c286e11166 0xb40c3818d0dba 0x165c01840498052) (w 0x2c02484f71576 0x6140168187031a 0x312016c029004a 0xc602984f11602)) (q (w 0x167c0b084c71b0d 0x156c5498ca48093 0x136c0248c9f0a9e 0x47c02980310093) (w 0x61406b8187031a 0xb40048029004e 0x47c02980488063 0xb40048027030a)))) (q (q (q (w 0x1da2024c02909f6 0x8c429a8be5052e 0x22bc34187f1115a 0x9c37086e31166) (w 0xb436e88b50012 0x12445888690982 0x14b40148031107a 0x1edc3088e1480a3)) (q (w 0x4c4453853902f2 0x1fc202ac00917ca 0x8c44568a51028a 0x1e544ee813f00aa) (w 0x22cc3418bbd1682 0x368c37088af114a 0x130442880510dc6 0x1b7445a80491162))) (q (q (w 0x13ec434802d004e 0x1260148031107a 0x22b41f187391a09 0x824115823110f6) (w 0x2dfc0d5813c80a3 0x117c03488ad132a 0x1b8445988af104a 0x2294028836106ca)) (q (w 0x21a437186dd116a 0x1240c4811f0052 0x134202ac02d004e 0x1f843fc8b370ece) (w 0xe7c21887790ef6 0x15429a85a109be 0x1b844598363053e 0x117c034811f09f6)))))) (q (q (q (q (q (w 0x229402888af104a 0xc441e86dd116a 0x62401488690dc6 0x146013802d0092) (w 0x5843678c311159 0x22ac0618a151b42 0x30e409c84510b26 0x22bc45a805102da)) (q (w 0x624371811f0dba 0xc441e84fb0092 0xb40148027030a 0xa40c289de8053) (w 0x2794014402d804e 0xb40128185004e 0x16641c6884e804b 0x1dfc01288a9114a))) (q (q (w 0x25e42704027977a 0x129421c402989be 0x1ccc38a821a805b 0xdac75086f30de2) (w 0x215442383670076 0x283c08080d301a2 0x203a018c2ab0aea 0x27dc4ed4049891e)) (q (w 0x14628b879d125e 0x326a02ac9db0b15 0x207c183405780ea 0x1ad202cc6a70e9e) (w 0x4242c54081894a 0x4400986d68117 0xfc02086008023 0x256145887a811b)))) (q (q (q (w 0x21ea04bc21f10f5 0x18bc43d40ad900a 0x2f6585887a8177 0x21a2060c6b310f5) (w 0x21ea04dc8a90136 0x333443d40c39226 0x2ce41bc873a818b 0x38e14c887a81b7)) (q (w 0x21ea072c08d02e9 0x17ac42540ef8f62 0x1aa43a48d2281e3 0xa2c13b41398b9e) (w 0x22ec42788de827b 0x51623287fc827f 0x22bc4128b0d06b5 0x9b40dd8bbd0efe))) (q (q (w 0x1a9c4ea887b0866 0x586775882282a7 0x5a63d3843b02f1 0x8a20b6cb2913b5) (w 0x824403417f9d42 0xe0018784830f 0x36ec22241898966 0xacc7558746831b)) (q (w 0x138c0dd81388323 0x4e661c8d131852 0x1bc20d6c9710495 0x13a410341c19d42) (w 0x131c09b405180a2 0x136c55580a9095a 0xec434c40a98346 0x327c05441379872))))) (q (q (q (q (w 0x1b7427d8aab139a 0x1441b2883d1152 0x1c7c44085ef156e 0x1a9c49781ad083a) (w 0x2534453816b114a 0x22cc01289531126 0x402388ac80a3 0x229c2d982f50496)) (q (w 0x1e2424c40019126 0x22b437a89230aee 0x1d4037804701a2 0x2ef4494892f0f2a) (w 0x14445280011102 0x254c449894d114e 0x14fc0eb4001804a 0x1a0c310405188a6))) (q (q (w 0x11143d388b509ca 0x149c594852d0ab2 0x199c07d879d1006 0x5ac6ad897101f2) (w 0x229445988930bea 0xeb402484d68153 0xdc4288bfb09fe 0xaac36d88b50d06)) (q (w 0x2a024c8931102 0x8246c88e591752 0x1a0c01b875710a2 0x148424d86db116a) (w 0x22cc00080491976 0x26c44988810556 0x40b580a90572 0xe9a01bc6431152)))) (q (q (q (w 0x1104024c0171936 0x2ef43ce877f1652 0x22944b88bf30cce 0x7d65d788e08153) (w 0x2a415c809b123a 0xdc1f083f9080a 0x224c00085b302d6 0x439b88a91166)) (q (w 0x137c1cf83aa806f 0x36440fa409b8572 0x26c440803110a2 0x14b437e874b0dfe) (w 0x2ef42b186a709c6 0x17d4000884f0f4e 0x22a42cc88b31126 0x11c4528037115e))) (q (q (w 0xef4024403192a6 0x149c1f082f70882 0x2ef407d854f0efe 0x356c5f9897101f2) (w 0xc400085b302d6 0x30fa01bc8a51126 0x153c2a6899f139a 0x1262be85090a5a)) (q (w 0x284408e88270015 0x21442d08a9d0a4a 0x1f4c7b3866d091e 0x12436e88b50d06) (w 0x1a9c40187e30dfe 0x401886670ac6 0x224c44082ab1166 0x11c01b887b0572))))))) (q (q (q (q (q (q (w 0xc60128031026e 0xde0f480151a75 0x26e20f8c0d0b29 0x41c4bd80371441) (w 0x6b46ad8bf30216 0x16cc0b582f50572 0xde35389d5114a 0x2ca43b584e50c91)) (q (w 0x7b40e440a980a2 0x1cbc74186a51a46 0x1a0c64588170152 0x22043a180f98556) (w 0x200c2b1874b006e 0x229428b879d0fe6 0xc444988b3115a 0x1bc75041378b66))) (q (q (w 0x151c4f08a0f0a26 0x122c272809b0393 0x3e409b88af109e 0x16cc59480371102) (w 0x224c2d880010a12 0x229445488ad1166 0x200c3f987d10f3a 0x2ef43bf86fd0a2e)) (q (w 0x9401885630e96 0x1143b1800a8137 0x16c409bcc6301f3 0x247422889a883d3) (w 0x4e42718a7f0ffa 0xc42d880011872 0x22a445988930136 0x404d81e91102)))) (q (q (q (w 0x2c3a04dc0250062 0x264c0054139894a 0x2ac45fd41e998ae 0x7b62528b7903d2) (w 0x17f20fac0d302a1 0x83c645861b0d02 0x80e60d800a83fb 0x7b44e68ca710a1)) (q (w 0x84c000809b0db6 0x356c01888ad1126 0xb20f6c24b02d6 0x404d81ed0b32) (w 0x5ac6ad88a51152 0x26c09c80250496 0x15c2c541ed8002 0x34437a40578886))) (q (q (w 0x722103c05701a6 0x213c24584e51792 0x2a445a86db115e 0x172c2d083eb040e) (w 0x220445688930a12 0x2d043e18bbd0dfa 0x145c3ce88a51652 0x22cc000809b004a)) (q (w 0x4e40f688a90062 0x1b8c04dc0010136 0x83e36e809a83db 0xc444980371159) (w 0x152c6e88bd6806f 0x2614188421b8a92 0x2cfc1638a3b1832 0x86c59681ab03d2))))) (q (q (q (q (w 0xc410784a516f2 0x5ac00080370136 0x4dc0004037804a 0x4e401b80310b62) (w 0x24c201bc001006e 0x6a4412413795fa 0x40440586c7107a 0x4de09b88808273)) (q (w 0x4e609c81a510a1 0x193c20a8285050d 0x1e6422a87410a8a 0x23ec18e8e830e46) (w 0xda41b684b3091e 0x184c5e98f670fa6 0x1b7445a8a51127a 0x15f400085090556))) (q (q (w 0x22b445988930136 0x200c3e88881114a 0x1f8c5de877f0a2e 0xc435386ff0ac6) (w 0x7a60f688af006e 0xd243d685a71021 0x2bf409b858b00ae 0x1b7445a8b051102)) (q (w 0x22940f688af03d2 0x42d98893115a 0xde01b809b0062 0xdc2d881ed1e7d) (w 0x305c4a841378062 0x409b8c390436 0x601280370136 0x18a01bc92d1189)))) (q (q (q (w 0x324c031409b8eba 0x7a62478a38826f 0x2f0c0dd83170ac9 0x1d745438bdb1b0a) (w 0x1f442728c6a83db 0x2ca42728bc4841f 0x87e22d884f0916 0x8962d7809b16f5)) (q (w 0x18a121c0fb1bb9 0x334443d4247986a 0x13942748620849b 0x200c29988e90bd6) (w 0x2c7c709425d8a2e 0x104c30a864a84ef 0x162c0e0832484f7 0x9c40218345047a))) (q (q (w 0x158c3fc81f30bf6 0x149c4a641c185b2 0x334065428581f6 0xd1411e858b0362) (w 0x17ec13881c10086 0xb642b187f903e6 0x192c20f8e908087 0x113422887a70ffa)) (q (w 0x2cdc2dd839f0032 0x22ac45988af0ba2 0x158c3fc85170fa2 0x2532065c8a51152) (w 0x1622066c0fb1bba 0x824453894d0cd2 0x181c30483e107fe 0x7065de87951126)))))) (q (q (q (q (q (w 0x33450c826502e9 0x192c228844d073e 0x32c0e086111b2a 0x16bc454821f114a) (w 0x22ac45988af0ba2 0x1bf428b87d10f3a 0x1d0c2b187f9177a 0x22d436e85f50002)) (q (w 0x263c0f48284819b 0x253408088510ab2 0x158c3f1889301f6 0x22020f4cb410f86) (w 0x2ca44ed887b0136 0x1e740b588a51ab6 0x13a449941f38a2e 0x85c37385311aaa))) (q (q (w 0x2e0c49d8b610426 0x2ef43ca85170f3a 0x224c0f9843718be 0x2d043e188ad04f6) (w 0x641cf85170fa2 0x22ac2e886f90b76 0x220200cc5630ff2 0x21ec04d84e50392)) (q (w 0x356c427848b1652 0x26e449816b114a 0x29320e4cc5f1705 0x26c02281c90426) (w 0x1e744498019114e 0x1f445a087c304f6 0x6ec59b839f0a2e 0x22ac45785d10b76)))) (q (q (q (w 0x5d42c585630ff2 0x22d437c88ad03d2 0x3343578bbd0dfa 0x445988b50e86) (w 0xd0c01785248033 0x1a0c380866d091e 0xbe07d85630fc6 0x14b41a18ad10a49)) (q (w 0x3ec34187b70d82 0x3407688808137 0x229405486f5040e 0xbc04d86110382) (w 0x224c2d7810b020e 0x200c3ce80191166 0x42b187e30a2e 0x22940bd8648805f))) (q (q (w 0xaac44082251282 0x1c04336848f0142 0x145c3ce86831126 0x33600785630fc6) (w 0x1d940d881eb0fcd 0x1a9435184e309d2 0x14fc29d836d0f52 0x224c3db86c1130e)) (q (w 0x145c40187f30d06 0x1bd20bdc5630ff2 0x2a403781c9855e 0x70410488a50b12) (w 0x3340bd86110c12 0xbc2c58175001e 0x224c2d7825d114e 0x22cc00c86831156))))) (q (q (q (q (w 0x2ef437e85170f3a 0x379c32185f50002 0x250c4b888a4805f 0x33440068c3510f6) (w 0x1dac741888100c6 0x1394274861f13c2 0x1f44449817b17e2 0x145c3f98de30ba2)) (q (w 0x22ac457814109c6 0x22cc00c86830002 0xc945d2859e819b 0x20f415582a5133a) (w 0x187c24783210fa6 0x214404d85250c3a 0x3ec4a681010092 0x1fcc3e886831126))) (q (q (w 0x158c3f185171006 0x3aa04dc8a909c6 0x21444ce80f30172 0x200c44988a70b1a) (w 0x1a9c37f87950a2e 0x2fc00540b9977a 0xac0118d870372 0x3cc07b859f0446)) (q (w 0x21ec41287030352 0x5ac4528d5b0d8e 0x11a46e4402b82ea 0x2e4024802b171e) (w 0x26c2c580d9107a 0x138c18b80cd1152 0xbc45781411bc6 0x1a0c35d88ab0b5e)))) (q (q (q (w 0x200c3f988b30032 0x45de86fd0a2e 0x1a8c29d87a88057 0x5ec30c894102e6) (w 0x322c3f9879d1156 0xa9428b88030d06 0x22b46f3848f1126 0xac35686f90e02)) (q (w 0x445980190d06 0x378c3098042805f 0x22b401788af14a2 0x1fcc3e1802b0df2) (w 0x22ac44985171682 0x6434186bb0002 0x271424540199166 0x14b40d5402b88b6))) (q (q (w 0x10e2958312805f 0x1264b08a090739 0x202418982bb02b1 0x2e643d809b83b2) (w 0x10e021852b02b1 0x14ac02182bb0629 0x1dc42478a908087 0x2ef43ca809b150e)) (q (w 0x1f5a05fc5630ff2 0x2b5c54284e3062e 0x129456040cd894a 0x3ce60d804501d7) (w 0x2b5a080c62710f5 0x1f2a0accaad09c6 0x3437a417b88a2 0x21ea0e0c0630152)))))))) (q (q (q (q (q (q (w 0x14dc00141d99d26 0xf9c2bb893b04d2 0x5d4007879500de 0xe2c58bbd0dfa) (w 0x14cc2f584e303fd 0x63c7b689a683d7 0x1c6438b8a050f3a 0x2474482418f8a66)) (q (w 0xaec0e681b883e7 0x5a2112c30f0626 0x22944948bbd0f2a 0x1a1c27483ee82d3) (w 0x9742f586bf02fa 0x229c4498533125e 0x379c32185f5129a 0x99600c88b30e86))) (q (q (w 0x16a40ff87270a61 0x12ec06584e309d2 0x22ac4598019043e 0x22bc2fa894d114e) (w 0x99428b87d10f3a 0x62a065c8a90002 0x2c4424584e909ca 0x1afc06585330bd6)) (q (w 0x17d44a688b31152 0x224c4538929115e 0x2ef43ca85170f3a 0x2646ec40cb84ca) (w 0x2bf409c84fb078e 0x356c43d80bf1102 0x22ac0b588a5083a 0x229c4978929129a)))) (q (q (q (w 0x1b745de86fd1126 0x2fe00c80010196 0xfd420189450015 0x4e664989210896) (w 0x2fe00c80cb017e 0x1bc59480a112e9 0x3c452892302d2 0x1e74453892f1252)) (q (w 0x32e5de87950a2e 0x13a427283ef02f9 0x24bc45a88610a66 0x3a820c5c8a70d7e) (w 0x2784440848f07da 0x13a4272824709b6 0x1b6c45784bb09c6 0x1afc065818b0d76))) (q (q (w 0x253445588b30032 0x224c453892f115a 0x405f8bbd0f2a 0x1bc05081888197) (w 0x253445289230aee 0x24bc494800f115a 0x2ef43ca8893114e 0x2bdc66e800a8313)) (q (w 0x16c0298881081a 0x69c281809115fa 0x114413e807f104a 0x184c36788511b2a) (w 0x174436e88b501c2 0x22a40c486e3115e 0x200c3ca86ff0196 0x145c5de86a70fa2))))) (q (q (q (q (w 0x2fc456892f1252 0x22cc4498019114e 0x2202029c0011156 0x22d405481c1040e) (w 0x224c08581070db6 0x22d202dc5170f3a 0x220436d82070152 0x5d443d806f0086)) (q (w 0x1e7437e805b12e2 0x22cc4498517177a 0x229445480190002 0x213c10787a68087) (w 0x145c3ce405b8a2e 0x10c457807f82b2 0x22a40298019114a 0x4cc2628ab48087))) (q (q (w 0x2542048cddd008a 0x2445278961091a 0x2460b583ff1b92 0x10e02980190086) (w 0x10c02980191aed 0x1b6c25d88ae8087 0x20435d8ad709c6 0x6402988ab1166)) (q (w 0x2fe00080430b5a 0x22ba065c0f30b95 0x22ac2e586e3019a 0x16b405f88a90196) (w 0x6445980530086 0x347436240198002 0x10645e2404382f2 0x9400c40538726)))) (q (q (q (w 0x228a05fc6d90033 0x7d2065c89711d2 0xca4573413380ea 0x1e7450089b48313) (w 0x88c77081b88317 0x7d60ef8e1a8383 0x2a107c32d1d7d 0x1844311422397aa)) (q (w 0x88c33788351136 0x26e04d81c10016 0x15a111cd8b10f5 0x210a02bc4ef126e) (w 0x138c280884101e2 0x137c24d8d1481e3 0x11443fe424789b6 0xa1651e87fc84cb))) (q (q (w 0xa1e61c84f31541 0x3b12145c91d048d 0x35145f581bb0b9e 0x123c294429184da) (w 0x113c65b8cb28527 0xb742ea8a42852b 0x19c43368b930142 0x158c3f187f9069a)) (q (w 0x125a14bc6a70dfe 0xa66338866d096a 0x2392152c46118a1 0x1112157c8c703d6) (w 0x138c07881bf1002 0x3a8416e82970de2 0x168c11e82170cda 0x1fe442382ab10aa)))))) (w 0x33c06985630fc6 0xf18b16 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,309519468155217188429051977754),(8,517972787932028935),(12,16644522015),(13,129208119517298),(18,33),(19,1080987069696581646),(20,1695942),(21,479173073694554327207190252339709734019099),(22,542252195171884259039995224078),(23,120406858940509),(24,1117021915707818015),(25,9298199440881474789408),(27,70730425570698803507068954),(33,7708172374925484602595248007774234),(34,14698537099),(35,15772475506),(36,116562125750417),(39,1080990916175519858),(40,12987070831176561827872),(41,7464233779847732975262145941504077),(42,20106541055307373028807192243696033818),(43,556721892507934552494862193261506380161034),(44,70729023424457031457062934),(45,2515318406498379772376978660384800),(47,72543592885088743304986653),(49,1035928528602734689),(53,8855085730906832756774),(56,3800385095994014294027),(63,8080187376771221020704),(64,1135043460707606642),(65,66498631664601462463430801),(66,1058472368484507787),(68,7637740264971633303691),(69,409845160357314579),(70,58830448975883),(72,71032657030106616223907871),(73,14228799692),(74,132503030833198),(75,102815948431406),(76,121510666289266),(77,1544935115982314470457259529683111134263565673005595230224),(81,34456525938062699905761286),(84,123323420671536547729367072),(86,8892172917275247042606),(90,9298276037814302253171),(91,10183021592041931055122),(92,100614374572078),(93,102815948292142),(94,129205167005742),(95,16980066335),(96,1121523314097201198),(97,9150666051479267237934),(98,129205166882862),(100,842260551828660338),(101,76170370253860637745037344),(102,569518614360781611029161189479),(109,6899870505871676227698),(110,14905446625006609326090),(111,287),(112,940939013525403961419945697309),(113,8855495628299160141870),(114,86442144147048117584379915),(115,837765749569536138),(116,927794855726546961),(117,986402127646638194),(118,1117019163707097185),(119,1058470170803527726),(120,188589250708934022072068065716518494333924931862257690),(121,1017933926202007666),(122,65289742720455634127585424),(124,127008291545222),(126,1841989291971141638),(127,309519165923789313519502458912),(128,1053944579668107310),(130,940939013525543582905609707579),(138,10671595659),(144,9298276025714439249980),(146,12550660142),(147,127008291152019),(148,8634062628074497851506),(149,8855495621701285437579),(153,10551893424771143294983),(155,1035941726030602337),(156,129207717453938),(158,132503701938349),(159,72544035606949261717733408),(160,544999334170386520),(162,508960090112991264),(164,12765583798204147130397),(166,47152719195987748139262007),(167,1288047087694594070),(168,1288047087694561294),(169,1080959577744859150),(170,8080601746425014075539),(171,67707446519986385519370257),(172,106393552313464138595164192),(173,9150666050926625734753),(174,1585320401054597152),(176,5111761499046524597998770563842078),(177,9298276008122253205596),(179,113652235457531251960594505),(180,510060616031313097582314774554),(182,58488486226286213858576681870402248727),(183,1058466873409659014),(185,1585320401323098144),(186,1288047087694594062),(187,1121513419297931378),(188,1558296054712582170),(189,1058466873409658961),(190,50583642456090),(191,17780392067639157665472765989098807306),(195,94012271190042),(196,136901480063123),(197,1589889421086941198),(198,1040445319886372896),(199,10588994101595125055514),(200,282266651374322593258251894799),(201,132503030603822),(202,436897547668365329),(206,264946674421302480245042307086),(207,9150598470542459920441),(208,851248505401106459),(213,120960977158258),(214,8523219964218478682138),(216,222104838832168),(217,8892389103253648261294),(219,8670811987840976789619),(223,13208413748962376736809),(224,1058446529827037329),(228,15089954598690576482310),(229,911198831170329092483483123760),(235,1585320401323032608),(236,100617126207534),(240,13208765039629923311654),(241,1139513521673158810),(242,8671005645374336917638),(244,76471420797393502849982491),(245,563003285842427930),(246,487322569157738077124951059996731639734375),(249,116562125750425),(250,127558852468871),(251,102816619053134),(252,124252666609715),(253,15637799081),(254,940943844211168035737010921517),(255,118753430560794),(256,129208119910446),(257,8338914710249687531634),(258,14497259634),(259,123615579906902095955222538),(263,136901480013993),(264,120410214703218),(269,1040455223813562482),(271,61151627521332319459823603763085172768),(272,1974481),(273,986385084746448942),(274,828762948495573106),(276,117269752542751101043810383),(281,34156139364758386114945066),(284,9298240006267967193133),(288,60149737269758787654810196241998233606),(289,129207314800667),(291,127008291619020),(292,128452353101016640017219596),(293,15503646766),(294,614090803521065538150564896814),(296,72846414752957380297089193),(300,132502560841774),(302,309521584107537497796823965728),(303,8634058098081557733406),(306,114905475383328),(308,1558295504352788506),(309,1360113478899417102),(310,1360113478899384334),(311,1360112928808026126),(312,517973337956999210),(313,15503794342),(314,76171182131347187582714022),(315,1010270297844469834767580012637),(316,698121168120897578),(317,111234531356220838533414989),(322,932353981027123232),(323,136904701501640),(325,127008291520665),(328,61151262878699353175269125449089949710),(329,986399379404070995),(330,8486434630092149088426),(332,111838108831314865574789138),(333,4612167953620597448730),(334,109416273159295822887477290),(338,517249969341432040698140380590894528208968),(339,307043890308155370335036063782),(343,76170813119836344769839130),(344,17531416866987303042629638),(346,113813010128967),(347,72844680538322124993282214),(351,102816485367922),(352,1121511768084078706),(354,102816619585650),(355,100617327632498),(356,102816350888050),(358,819754100241612915),(359,5030631863352923613366808732647539),(363,921139219441970303187357958226),(367,115461137539186),(368,111229440473698957228081255),(372,972877036053012616),(373,9150666051477992169518),(376,563003285842837578),(377,75264635128894884081279129),(382,9150638968851158327395),(384,1396146674501828646),(386,1396146674501730326),(387,1396146124410372118),(388,725166959570427995),(390,69519064483545852848431127),(408,1053962173465280683),(409,136901614207129),(410,59489078611643519304379446552884011050),(412,8634062630277010899082),(413,120410080493651),(419,102816619380850),(421,1414163272303001642),(423,70730646877534465519370282),(424,1414162721943142426),(439,5755866086190589894703),(441,837770147146031219),(453,309514329630138465305336471566),(455,123623216840921568749264910),(456,279803768576604364068803043350),(458,3099404326940413845510),(464,15100797085),(467,1837524727892598790),(469,360331405596942367),(483,14295441522),(487,1058472921126355058),(491,12550660230),(492,127008761307337),(493,10671595665),(494,136355549880457),(498,138548934877277),(500,8634112154473641828406),(501,13355924648407215857675),(504,67797402372312750923445173886997069834),(507,1013430326843269318),(517,842274846687944858),(530,1040451374582743155),(531,136904701304967),(537,131951059410991),(544,12322780866295170981919),(545,17594266599438),(546,53332488683552),(548,1117019166458962054),(554,1837530776011939919),(556,4612194978516896579613),(561,12987588814957059964960),(574,10671497240),(576,842273747042017394),(579,2914833287466285522969),(580,1080987069898670224),(581,12987016787981905813536),(585,4612231017211802509372),(586,4243188036147985244189),(590,14295916658),(592,111230030490288337657135151),(593,117112149532786),(594,14698569842),(596,14161174642),(597,120410684416114),(598,981901281160478835),(599,896306371543924372040243961903),(605,307045703955184262902547415072),(606,886401642377635721902182293551),(607,3579078221850168524829),(609,136901479784562),(612,101717107900569),(613,1135043461982658749),(614,108203325485551235583762470),(615,563016481593032760),(627,1117025214175568006),(630,132506587684998),(636,136904701649103),(638,16711803081),(642,104576031436796394391986205),(645,37783396492986988374745143),(647,111829881506892948152139803),(648,3394610786062217854990),(650,30790016974870),(651,413),(652,121510733381835),(653,131953543487632),(654,120410416210079),(661,824254950284402785),(666,9298240006267967332491),(670,1837521980522823709),(672,1085496714557874315),(680,139103053766856),(681,9187519001732012286066),(687,66528238829624),(689,420),(691,1035928531555631151),(692,127008694313117),(693,8634112154473709068347),(697,6936818046562150465651),(699,12765628834750780792858),(700,86441553675605619815735313),(701,8855491060922825105507),(703,1666456670857748530),(706,1085496714893582504),(707,100957333674368742474727496),(709,17594266632214),(710,940939013525403965817992208413),(711,9334894774494520754291),(712,6936818041062914310258),(716,131955220553809),(717,856720399398518237010145697818),(718,1085481321395085451),(725,129208120270962),(727,15436898419),(728,15705333875),(731,124259511984242),(732,113811735601266),(735,1085494518957334663),(737,9297870661063897899023),(739,1080990919330308294),(741,1017933924792713330),(747,76472896852210410891444338),(749,37783396483989687744757812),(752,8855419053355559501905),(753,891425031574052344718489616454),(756,136904701657289),(757,563003285842886688),(761,8855486621098630652039),(763,8043757789075523821683),(768,58830449360938),(769,10551947481160811274251),(773,16711827609),(789,72846451511323793389117610),(794,102816753819818),(795,824257699600760998),(796,72544293987523164351414387),(799,29319698112917294823981078),(808,62129386946608),(811,1135036313881682090),(812,1085496716705521803),(815,1085494518957596849),(816,1085494517682266247),(819,3383355),(823,1080987069696835665),(827,124808731189362),(828,10551749296938616569873),(829,1117016964952383602),(830,134154512908402),(831,124258908258418),(836,119860660068467),(839,15089954596491553226758),(840,139104933027954),(842,136905640812658),(843,139104664330354),(848,1085468127255675049),(851,432),(853,481935743771099215),(854,1053968764427460658),(855,2072672),(858,1135043460707532914),(859,986391134678147211),(862,4612212999513684181024),(867,10551893412126692425745),(868,10551947455322220896270),(870,111829918476949987696984103),(871,563012083009781840),(872,71032730817071915745009831),(874,129204898619527),(875,517972787932479526),(883,213856219643910),(885,179771359182854),(886,1085496716705276043),(887,218254266155014),(888,213308745809960),(889,222652312666118),(890,224851335921670),(891,224853617901608),(892,128658296430691),(893,3481969),(894,3514655),(895,3547451),(896,63779392733266),(897,1058470171944280203),(901,3350807),(902,1058459725174292614),(904,3350811),(906,11437526291494759424041),(907,3383583),(910,9150593952648576835612),(911,3547423),(914,220455571390504),(916,3187015),(917,1121499123834781831),(918,119857237205085),(920,17531343052985563827470346),(922,3350827),(925,6936818041063652671602),(926,563016481593065532),(927,563003285104230429),(929,1974396),(930,5111763977948954719381432126767249),(933,3449143),(934,16926990787607296603275286),(935,3547447),(936,9298276032309361516649),(941,108207494967663784778072111),(942,837770147750010995),(943,136355885244595),(946,1824026575072108616),(947,13651153631026661310514),(948,1062974317032202355),(949,224306009833544),(950,127008291151986),(951,130306825986162),(953,8338770595064497520754),(954,128655343083563),(955,71032730812578761746538634),(958,3481935),(959,3514703),(960,409871001766641678),(961,3187027),(965,851283145722814619),(966,13356005721448725102666),(968,4169428061659701960721),(969,896306371617738378730550288463),(970,3514715),(971,1085496717980950733),(973,4243233054552609906714),(975,10551785325185745502233),(976,97318524297328),(977,309519165923789312967666040849),(978,126455515504777),(979,53332488618016),(983,1035930730847658123),(985,563012631691485213),(986,3481959),(987,563016481593196636),(988,26391433527334),(992,3383659),(993,3416427),(994,3481963),(995,562982392370012186),(996,76171182108771461058199608),(999,1035941176275222675),(1001,13651153631026661179442),(1002,1843320),(1003,544997684231733304),(1004,8634062628076712738963),(1005,1085496714558021798),(1006,120410416455815),(1008,3416435),(1009,3449203),(1010,138546586230899),(1016,563013732679901276),(1018,115461137359001),(1019,123703447691379),(1020,3449191),(1021,508963937799495697),(1022,53332220182560),(1028,100617260753031),(1030,542281209981927381692559122446),(1031,63779392602162),(1032,4612194984015730008106),(1033,1117015867454496920),(1034,481918149437308975),(1036,563003285641101341),(1037,871584748658467005220858331168),(1040,542281209981927381693565763615),(1043,127008761045127),(1044,463901001410535438),(1049,9298275989428407902297),(1052,6936818045462168944774),(1053,8633859946850014077069),(1058,927837191353401366),(1060,14508844018487257410519054),(1062,4612194984015260409898),(1063,508960090113040416),(1066,517946396431958042),(1070,8486430115495793778730),(1071,11409866798),(1072,1135026959375073312),(1073,486447589735653418),(1075,1288114707726852110),(1086,70730646958599258543751206),(1087,4612231017210728374301),(1090,9334894770645156020338),(1104,7969714101555081396360),(1112,86871888511009),(1130,623996741465770981068261556284),(1131,76169927396920719559032864),(1132,9298140883638408863804),(1140,563003285842821152),(1143,7140032177226632345236223594078240),(1146,9334894775044410531954),(1148,120411020378226),(1149,945824649345654840),(1150,67707889093214920880947226),(1151,14832836817),(1152,15089846496904746188806),(1153,12322934001327489499150),(1155,119857236893723),(1156,29319698112917294823981070),(1157,6936818041062712983666),(1158,9150621011627119288416),(1159,9150621011629736509529),(1162,436892599731879950),(1164,74962256262181963698995232),(1165,623994323983093671377293148192),(1166,14564294809),(1167,1053968764359983142),(1168,123709085573234),(1170,13872496542763753201752),(1171,2892063),(1173,127558852403335),(1175,409860003831472150),(1178,1058466873409683663),(1180,9298240005718076661856),(1181,409868250168680467),(1182,37783101309035419481268255),(1183,37782289539703984942719001),(1184,1720409),(1187,3099395317540793450536),(1189,1058466323049865370),(1190,119859249930267),(1192,120960977551474),(1193,1892559),(1194,114363102093451),(1195,2039904),(1196,129204361674891),(1197,7708211984171665776226566818062434),(1198,94909975052706117683920943),(1199,623989487689330235919275655198),(1201,71334740879533037279838348),(1202,124255217016946),(1203,129205167055014),(1204,11142297321521979711530),(1205,102816686727282),(1206,2039932),(1207,846779546565165170),(1208,355810211233259546),(1209,100616522227758),(1211,279803768576604378913216659487),(1213,11142315338119512449038),(1214,1044962120431952007),(1215,842271545871089778),(1216,123708951281809),(1217,15100797073),(1218,1135043461982617785),(1220,4237642543515028428393852329292736487647207468),(1221,109962371203209),(1223,1139531116342124698),(1224,1085496718316495055),(1227,108203325476538535347937327),(1228,581900130816564151434351984796),(1229,132506654728361),(1233,1139547609016713330),(1234,1843312),(1235,12987070831177367224352),(1236,1040451924406165709),(1237,3514721),(1240,3383643),(1241,136904701501644),(1243,3416379),(1246,102814874558598),(1247,120407194837145),(1248,8855491084563197567006),(1249,98967926202513),(1250,454664764074847113837390175494599036100635),(1251,1139531116141191322),(1252,3481903),(1253,75262532168530987465097330),(1254,138550948626493),(1255,120407194820742),(1256,4612231017211466883163),(1258,3547439),(1259,96768768712843),(1261,20106541055307373028807192243696033815),(1264,213310893555784),(1267,463901001343385614),(1268,12322785372643577421855),(1269,842269349062525062),(1270,14698610835),(1271,102815008776326),(1272,8670811988390866919538),(1273,12550660235),(1275,12986944727088460570656),(1276,4612203994514123972650),(1277,563012083009683516),(1279,120407261962387),(1281,34155733468823776454246414),(1283,131956899332294),(1285,108203104070562660382826534),(1286,9150666050929377599622),(1291,1085494515534741673),(1292,13208413754460270542886),(1293,8633787858466026315806),(1294,8634112177563386011744),(1295,424),(1297,14295441555),(1298,102816686727315),(1299,1135030266030686301),(1300,120960977428627),(1301,9298240006266692165771),(1302,8080516178031825715357),(1303,127007553347719),(1304,124259109585010),(1307,8486484158686758821927),(1309,134150821666930),(1310,13893156945),(1311,102816753819802),(1313,1918659564040838266886),(1314,32340684347767820887670790),(1315,13208332681418425950255),(1317,4126059831970073725397927969633190445918314540),(1320,9298276037814301646908),(1321,14020088509751603503133),(1322,129207784136843),(1324,111225640025575111036100625),(1325,9335137998015013806255),(1326,1040455772629549103),(1327,129205167063215),(1329,120410080764051),(1330,990912328639144083),(1332,12685009069),(1333,11745444009),(1335,132505044328583),(1337,28110587807869520008265734),(1338,37783101309046414865981457),(1339,4206235996809310306322),(1341,119860056178803),(1342,8670902070828439232627),(1343,136351656902713),(1344,1035927981262946350),(1346,1035943376842064055),(1347,126457931743366),(1348,14698143878),(1349,102816619479154),(1350,13577366650333239574576),(1351,950359589014364275),(1354,1058469622188712090),(1355,14094229639),(1357,12987016787981905428497),(1366,12987016787981637378080),(1367,127005338452103),(1369,120410617782426),(1371,86441553675610017862246425),(1373,15101272268),(1374,69520097640890996618215539),(1375,14094557319),(1376,115462613647498),(1377,136351858401432),(1380,1135043461982617789),(1381,15237960914989107077151),(1382,1121511768218574962),(1383,842273747041992818),(1385,1099002566443196530),(1386,124259512238194),(1387,14698610802),(1388,1139539913039519898),(1389,13691830425),(1390,76171182126839191989338268),(1391,1058466323519627465),(1392,824257699667894444),(1393,1058448728715903022),(1394,131957033476273),(1397,1058448728715944075),(1398,9298167922280885215325),(1403,1053956124540297330),(1404,891803995953307783),(1406,83566574952471),(1409,6752305564330484711562),(1410,123709756219506),(1411,134702725243050),(1417,1013413832088191132),(1419,32039412254177976394006534),(1421,1139539913509298381),(1422,10671562897),(1423,13577312604388663763017),(1424,123705729720467),(1425,13577312604388730871887),(1427,481917599077490714),(1428,12987052816778052313120),(1429,136903895752818),(1432,1974392),(1435,13208949747138566045766),(1437,1053962173464789127),(1440,416),(1441,1058470171138973835),(1443,8634062628074497925258),(1445,13208413754460270772294),(1446,12282372265),(1448,1121520564311597170),(1449,1040455772629491847),(1450,16712114386),(1453,1058466873409265803),(1457,1058466873409683661),(1458,2072688),(1460,9298240006267967332527),(1461,1139531115805499549),(1463,1058472370967634059),(1465,981886983818403975),(1467,120960976576539),(1469,8670987648569691291822),(1470,842273747646120104),(1472,9298240006267967611082),(1473,1035891143395065898),(1474,9298240006267967471818),(1475,15100797081),(1476,13490135175),(1477,70730646931628243549544618),(1478,111225787599529900205940815),(1481,916183835901548323717679693874),(1483,9298240006267967594703),(1484,123155906756641),(1485,911200040096166688525549699102),(1487,931039717331005828323848421448),(1491,14020088509751939129436),(1494,127008761110663),(1495,15503917191),(1498,136904366006386),(1502,428),(1503,130305953980587),(1504,1062978718434410635),(1508,1630361895557636173),(1510,9298167939323516395550),(1513,114852565094406983399596124),(1516,1058466873409495179),(1517,8486484171884657164403),(1519,623994323983093688972834766890),(1520,1139531114798792861),(1522,6899902032168378056819),(1523,1062978719843836079),(1527,9150404784419448447030),(1529,355810211233259542),(1530,846779546564911218),(1531,905332938857717908),(1533,121510733349021),(1534,1058466322848104562),(1535,837770147146121331),(1536,1040433780785995891),(1537,1085496717980852429),(1538,16711885004),(1539,71032730754029767500349595),(1540,6936818044912748806259),(1541,13893214406),(1543,102816619479187),(1545,9187528014429362528439),(1546,842273747645841542),(1548,1053962721274683506),(1549,1017933924591100018),(1550,10671595667),(1551,127007485812875),(1552,130306826453197),(1554,1085496717980688557),(1555,1121511768487010418),(1556,127558852821199),(1557,9187559541825710022831),(1558,9335110971468507898056),(1559,8670987639222433071242),(1561,117108257144966),(1562,14497210503),(1563,986399382491603098),(1564,15503917263),(1565,129206576603275),(1566,76473708738656327737770163),(1568,886396504000112935318688727112),(1570,13577920662914648899632),(1571,13960339531),(1573,36272091640008665385730100),(1574,121510599155912),(1575,14496784531),(1576,7707625170669437038695704552898632),(1577,14496718962),(1578,986399381619105906),(1579,990912325082046578),(1580,129206509478033),(1584,842266599142613106),(1586,5866762742107396874299),(1588,127007485812883),(1591,130306356666570),(1592,34155991763780352463994912),(1593,13208765039629923311714),(1594,12322906976431257542670),(1595,1035930730914758803),(1597,87421711704209),(1600,126458535723155),(1601,8375664079363223412871),(1602,856730678146176996341057290266),(1603,1117024664487215239),(1604,15101116569),(1605,14020088509751536082989),(1607,14020088505352482938909),(1608,481918149437284378),(1609,1695879),(1612,103916399558813),(1613,1842004685268148230),(1614,1824007878944710662),(1616,102816485294234),(1617,1139531114798727325),(1621,1058449279075868826),(1622,83571004678233),(1623,9298276030114096889970),(1624,13872514559911175979096),(1626,10994750418568285085706),(1628,124807925784691),(1629,120960977551507),(1631,1053962173465280650),(1632,1040455770481967273),(1633,986399381686542483),(1634,6899902034917157068915),(1635,1013430876934242385),(1636,134155586650226),(1637,124257364500594),(1639,1121520564580032626),(1641,103366643761299),(1644,10671595673),(1647,13960339591),(1649,127008291569818),(1651,1121523865061097589),(1652,14698102898),(1653,1135011021960126620),(1654,126457662824562),(1655,120410416431258),(1657,136901480038553),(1659,1053944579131490459),(1661,1013429216861216791),(1663,9335174021861613166706),(1664,7464550728467797728579036809797680),(1666,111230030490288337657126959),(1667,9298212923639857995875),(1669,8523413689381267292294),(1672,1135039063399309484),(1673,127008761307302),(1675,1666447868322136114),(1677,309519165923789295375412863002),(1679,15101214873),(1680,130304812982440),(1681,11437499272096421175334),(1682,127558852665510),(1685,76171182131347190535766170),(1687,729159),(1688,13651396827605965365330),(1689,9150593983438795636888),(1691,13892198475),(1692,11585118260682304167978),(1694,8634112156672665083962),(1695,134155586986098),(1699,1589869078779486234),(1700,123155906691105),(1701,1098993770350174322),(1702,91277847448039477437923375),(1706,23575750664013640577925126),(1709,113260301246479),(1710,164378196393990),(1711,17531121683048928624328710),(1712,8670956105777965752434),(1713,986386185264988307),(1714,9298176929482153582706),(1715,96768433111086),(1716,9298276030114298216562),(1717,100617461899378),(1718,65893947393870761792094364),(1719,9298276030114432434290),(1720,11812552750),(1721,12322906976431257542726),(1722,69521020050158875686846579),(1723,129207717552242),(1724,120407194689650),(1725,127005405601927),(1727,101716571013289),(1728,842274846889312426),(1729,96768768680071),(1732,9298276030114566692978),(1734,132503232192687),(1735,1085496717980590253),(1737,129758144512139),(1738,13577348635934797389872),(1739,9335110950026084720754),(1740,100616455217266),(1749,1117024664621359272),(1750,13355929156955920621615),(1752,1053968771340189810),(1753,1121523315976298665),(1757,15503843417),(1758,132501755133982),(1760,981901830581215370),(1764,129207314809039),(1765,123708951314577),(1768,123709890978009),(1774,129207314800794),(1777,13872496542763753201720),(1779,1974368),(1781,828762948495466634),(1782,990912328102273181),(1783,1058466323049701515),(1787,13356577678601401155626),(1791,123155906789409),(1792,87971601817739),(1796,842274297670369415),(1798,114363102126219),(1799,1302555),(1801,1837537373954220104),(1804,139100906021032),(1811,120410617364555),(1814,13208413754460270772262),(1815,11437499272096421175318),(1816,1139513522210095258),(1819,846779546028318867),(1820,8486430115490425069607),(1823,8265123242997524987979),(1832,115460466360455),(1836,1085496717511073962),(1841,102816485187731),(1844,109412398870107956040917039),(1847,14496981139),(1853,1085494518957334697),(1855,15089702393262884872232),(1856,9150666051479267565734),(1857,1842038771873669164),(1862,106390084321065885076029457),(1866,106390785351392678063595552),(1867,299598718729367594470465421318),(1872,1751930493697449994),(1873,117581244339748101895807014),(1876,8195009592078595304595239553302568),(1877,1823983689688825871),(1879,132502896558225),(1882,129207314800711),(1891,9298001285247925452954),(1892,11812519982),(1896,1058458625931436205),(1901,102816082665617),(1905,113259361722383),(1907,139102046134353),(1908,981871590655615111),(1909,8855364983771751915550),(1914,6789217058629136621704),(1920,1116994424628740273),(1921,8634098644228005576842),(1922,9298240005716868702286),(1924,132503433502889),(1925,9298212975316300472413),(1927,1135036313881665675),(1931,98967926169768),(1932,108203104088588605979025455),(1937,87421711687819),(1950,127008828440743),(1951,1117024664487215311),(1956,1058470170803527819),(1963,111225787635561995961163824),(1968,1040445323779063942),(1970,716158662213771398),(1974,729171),(1984,76171182131347190535807123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567365 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x384c2458a9b00f5 0x1ee37786f50e0a 0x286210bc4e51881 0x34c0e384430026) (w 0x1e9a009c5630ff2 0x2a1a029c46100a6 0x254449a86051ca2 0x2b5c27184450a5a)) (q (w 0xc1a14bc5cb094a 0x512159cbf31c72 0x6440ba414589d2 0x162c37e809f05aa) (w 0x6465de8b271922 0x125c25884b30889 0x7bc0d882db101e 0x279c4148d230416))) (q (q (w 0x1e2414c85a50386 0x5c464d86f30f5a 0x42c08782ab01a6 0x158c3f1874b020e) (w 0xc1c5bd8a36820f 0x1d2c083887b0566 0x21ec2fa810f0ac6 0xe92083c2ab0b5e)) (q (w 0x42e06980d10dd6 0x1cc15682a31489 0x158c3a58443060e 0xc1c0518304821f) (w 0xe601c81c300e6 0xfc11d86f301b9 0x34c0b889e71052 0x1f4402940a381a2)))) (q (q (q (w 0x10448140538a2e 0x542020c06f02ea 0x1c7c3a7814f0072 0x1be72c82108073) (w 0x97206ec52d0f4d 0x1f412441518d06 0x1f64c4897b06da 0x26a41f9842912a1)) (q (w 0x84614187a283df 0x2a124c20904f1 0x1e9a12ec9ff190e 0x23ea13cceeb179a) (w 0x123c2d287ad1d06 0x142c3e9866d06da 0x1f8c15585b30d06 0x1ca42c342838ac6))) (q (q (w 0x14c4f042298452 0x14e0a284bb09ca 0xab62e5876d0b59 0x323a159c4fd050d) (w 0x289a15cc6130a86 0x5cc3fe852d02f6 0x18020b9cbbd1356 0x1f8c338848f1c4e)) (q (w 0x654429417b8ac6 0x65641b881d0e3a 0x65441985431035 0x1b34352419591ae) (w 0xaee15586831a46 0xb2e2b187f9132d 0x21ea169c3711895 0x8bc43d41cd839a))))) (q (q (q (q (w 0x8b6116887a845f 0x21ea0eec1dd10f5 0x25f443d41cf839e 0xa3e147887a85b3) (w 0x21ea11ac2610469 0x76c43d422b8456 0x7460e8887a83b7 0x21ea146c28d10f5)) (q (w 0x29a443d42898512 0xb764ac887a85b7 0x301a172ca6b10f5 0x320c43d42f784c2) (w 0xc0e1308c2e85f3 0x21ea188c2611579 0x984685431f998a 0xc8e6c6887a8643))) (q (q (w 0x21ea073c0e710f5 0x1ddc43d43259afe 0xcde6c7887a865b 0x21ea1a0c96710f5) (w 0x37ac43d43439012 0xd262ce887a868b 0x21ea0fdc1fb10f5 0x358443d434d9b06)) (q (w 0xd9e71b887a86b7 0x21ea1b4cd8110f5 0x984422436b9cf6 0xe0676d887a86ff) (w 0x31da1c1c2611ae9 0x9845bd438784c2 0xe36350887a8713 0x21ea1c9ca2b10f5)))) (q (q (q (w 0x150443d43999072 0xeb632c887a874b 0x21ea1d7cf0910f5 0x3c3c43d43bd8e06) (w 0xf3613087a48797 0x21ea1e8c59110f5 0x36cc43d43d38e76 0xf7e413887a87ab)) (q (w 0x20ea1f1cd7b10f5 0x24ac43d43ed84c2 0xfee2c2887a87df 0x21ea1fec2610f9d) (w 0x32ac43d44019332 0x10265f3887a880f 0x21ea206ca5b10f5 0x297c43d44139686))) (q (q (w 0x105e13087d8882b 0x21ea20cca1710f5 0x1adc43d441b955e 0x226044887a883b) (w 0x21ea210c78b10f5 0xadc43d442395c2 0x10ae28e887a856f 0x21ea216ccc110f5)) (q (w 0x2e2c43d442f93e2 0x10e6581887a8863 0x21ea21fc7af10f5 0x16fc43d444f96d2) (w 0x11a647a887a88af 0x21ea235c88510f5 0x14ac43d446d8fb6 0x11ce4f5887a88df)))))) (q (q (q (q (q (w 0x21ea23ace8110f5 0x270c43d447796a6 0x4f609e887a88f7 0x21ea23fc74510f5) (w 0x242c43d448393ae 0xce019887a890b 0x21ea042c08510f5 0x198443d448d99ee)) (q (w 0x127e615887a8933 0x21ea259c62b10f5 0x266c43d44b58da2 0x36e06d887a8983) (w 0x21ea0aac26102a9 0x94443d41e583ca 0x6ce13081b284a3 0x54a095c12b10f5))) (q (q (w 0x18dc43d415384c2 0x16602c887a898b 0x21ea263ceaf10f5 0x1e8443d44d18daa) (w 0x9d613a887a89a7 0x21ea083c261020d 0x70443d4261852e 0x83e107887a8383)) (q (w 0x21ea0f6c1ed10f5 0xa5443d4225844a 0xa5e3ae887a852b 0x24d204dc09b10f5) (w 0xd2a26ac3890afe 0xc6c525820b06da 0x133c3a786ff0fc6 0x135e15586a70ac6)))) (q (q (q (w 0xdb40fe829f1029 0x1366012805a83fb 0x782277c01910d1 0x9f46b8844d0386) (w 0x1844325864d08a2 0x21520f0c5d10c12 0x784278c2091c1e 0x199c2b187d10ff2)) (q (w 0x13bc44988ab115e 0x22920f0c8b30b5e 0x22a4457859909b2 0x78435d85f51156) (w 0x2a0f0c6db1166 0x12ec2718c53186a 0x22ac0428181030a 0x14c3fc8ea289b3))) (q (q (w 0x17d4029c5d10ac6 0x13640e180250d76 0x22ac45988a9115e 0x13bc0f086bb05ea) (w 0x166402d88a483c3 0x17d445588a9115e 0x22cc01281e10d76 0x11f4412405b8db6)) (q (w 0x229c4308e8d09d6 0x1b920f0c8b50856 0xf1c0f944d980b6 0x20f422583f509eb) (w 0x23a40a884eb08a2 0x17d421588a710c2 0x4645fe43f5916a 0x20f4275886102e6))))) (q (q (q (q (w 0x22a415d81b309ea 0x1a9c3a785170fe6 0x224c45a85630fc6 0x5441c488a682e7) (w 0x13d227bc5f50b5e 0xbd40b98a7f0366 0x190c27783f509ee 0x22d445488ab09b2)) (q (w 0x26fc53f417380b6 0x54415d8851114e 0x136432185f510fe 0x145c3f988a91156) (w 0x158c3f186a70e9e 0xbd4449805b116a 0x65c65641b389de 0x604430813b07eb))) (q (q (w 0x21467682610306 0x22a427782f50366 0x39fa042c17300b6 0x3c2de89e70bb2) (w 0x27c15086f50746 0x1a9c3a78301060a 0x1c40e185630ff2 0x1dc15486f48367)) (q (w 0x82c1b689e70696 0x21403881b31d06 0x1a9c3ce86ff0152 0x22d40b988a50a2e) (w 0x16c44988ab1152 0x1954303405b804a 0x22ca038cdc907fe 0x1de36e805b80b6)))) (q (q (q (w 0x10a042c1f90601 0x229c4838539030e 0x2ef43ca85171006 0x273456b804390a2) (w 0x1f5c15d84e30742 0x1a9c3a785170fe6 0x22d444985630fc6 0x5cc0cf818082e7)) (q (w 0xbd4277805b1156 0x16c3718077115e 0x1de36c805b9166 0x8f410e809f1ab9) (w 0xc04182803b001e 0x70c41489691a46 0x203c2e78ce682e7 0x136c1cf848f0b7a))) (q (q (w 0x61e2b187f909be 0x8247c0894d10a9 0x324c1e582750016 0x348c0dd85af00ee) (w 0x2c8a0cfc6a70e9e 0x67c45285990d7a 0x123c40786710b6a 0x33c41e850109b6)) (q (w 0x1f441558d231c5e 0x1f8c353874f0a2e 0x22bc455805b0ac6 0x229a0cfc077116a) (w 0x6ce497858b0486 0x7e60c385011079 0xaac0d982fb019e 0xc5c43488ab00b6))))))) (q (q (q (q (q (q (w 0x14ec10383f08367 0x144245804111d2 0x6cc105c8a50b32 0x22bc45a8869033e) (w 0x1dc2fa88ab1152 0x1a9c38f85170f3a 0x67e4498bbd0efe 0x90e42881991049)) (q (w 0x604453858d1d1a 0x2e5c45488af116a 0x1e740cf85af00ee 0x1a9c37f85171006) (w 0x9864498bbd0f2a 0x229c13ac1190305 0x166424588e907ca 0x22a445788b5114a))) (q (q (w 0x984150c5170f3a 0x348a0cfc19f00ee 0x1d3c45581b30386 0x25c20d9c8930d4e) (w 0xbd443488a5020e 0x67c44988a90366 0x3dc011800a820f 0x6647918c7b107a)) (q (w 0x2144412831701b2 0x138c7468d23060e 0x218445381c30b1a 0xaac45588af116a) (w 0x224c2d780770712 0x1d3c28b88030f3a 0x2ef43ca86a70dfe 0x138c18b81868367)))) (q (q (q (w 0x22940e1884f1a46 0x1d3c15588ab115e 0x224c08381b30d4e 0x9402d819f1152) (w 0x412083c05b0dc2 0x2e5c0c088a70336 0x7aa082c8b51126 0x2440c3c8a7129a)) (q (w 0x1dfc10588691152 0x1a9c5de879d0e3e 0x22bc45a88690a2e 0x1dc2fa88ab1152) (w 0x16c3708893020e 0x1dc21582a08123 0x1ecc121419f8122 0x22d445381811d1a))) (q (q (w 0x1dc44988a9115e 0x145c3ce8091020e 0x3ad45234091833e 0x1fe41c485a11156) (w 0x22920cfc0910ac6 0x22a408388af02b2 0x5660cf85170f3a 0x31441cf86450b79)) (q (w 0x11442328461089a 0x229c0e188e90a66 0x22ac45788b510c2 0x158c3fc85171006) (w 0x166447488a6833f 0x5640cf81b3916a 0x1dc34f80911152 0x22d203bc10700b6))))) (q (q (q (q (w 0x1b8403b40438086 0x2b6a03bc02500b6 0x324c00540918766 0x16c36f8076820f) (w 0x22d4299816880b7 0x22a443488a7129a 0x566074882480ef 0xf6c412416987ca)) (q (w 0x90e21588688417 0x21a2130c95300b5 0x3b22150c05b0062 0x2ebc0ee83ef15ca) (w 0x4ae093812b0016 0xaa64288cd91079 0x229c42784bf09d6 0x22a44578599114a))) (q (q (w 0xa8409582bb9166 0x4ae02d82611126 0x16c15086dd0065 0x29f416e412b8256) (w 0x4aa026c04d045e 0x1b6c019412b804a 0x94150812b00b6 0x36ec77180268257)) (q (w 0x8be45783db08c6 0x2c77183b715f1 0x154426a8b5b004e 0x22bc2b187e3024e) (w 0x6342cc412784e6 0x2144453872d097e 0x166427587fc84c3 0x154409384d5107a)))) (q (q (q (w 0xaac69181bb04e6 0x158c3f186a70e9e 0x984428887f116a 0x22a4333879d045e) (w 0x924306412780b6 0xa2c3168ad907f2 0x22d4130812714fe 0x1e74117885110fe)) (q (w 0xbd445988a90cce 0x16c018812b10d2 0x2d6c12e41279126 0xa0c33688a70b42) (w 0x15a436e88b50d06 0x1f8c45982ab0bea 0x21a40cd88930ac6 0xc6093805b0062))) (q (q (w 0x1f1c2968b77114d 0x22d40b1814d0fa6 0x22cc09382ab0dba 0x214444985630fc6) (w 0x135a018c0250062 0x22d434187d31eda 0x16c2d985f50db6 0x158c3f188930556)) (q (w 0x11c45980310256 0x1d3c042403180b6 0x1112042c6a70abe 0x1b64018412789c6) (w 0xc460282468257 0xf7c005414d80b6 0x32ec52a82f7045f 0x1e5c1fc8d2b1702)))))) (q (q (q (q (q (w 0x91e095805b029a 0x215433880fb0675 0x224c2b187e30556 0x18342d082090c0a) (w 0x9260a683f9048e 0x1f8c33882ab1125 0x924610848f0ac6 0x5360a682470b42)) (q (w 0x4ac123c1b31151 0x9760c388b48493 0x9864548dbb10c1 0x924012812b00b6) (w 0xc2095c14d004a 0x81a095c12b0dbe 0x1dfc353871f0082 0x1b84095414d977a))) (q (q (w 0xc602d80470062 0x27b202dc5cb114d 0x33c02c412b8a02 0x2c095883d0486) (w 0xc464988930556 0x13ba02cc04509de 0x9dc24542498db2 0x21a44568613029a)) (q (w 0x22a445a88af114a 0x145c3e8879d1156 0xc402c88930492 0x32c69b878c80b3) (w 0x227c44c86d91146 0x2d043e18d3d113a 0x32e02c84ef0062 0x22bc4a680f11159)))) (q (q (q (w 0xc417a88ab1152 0x21a412480cb00b2 0x224c12480768197 0x16601280590196) (w 0xbd421584f10861 0x3db433840778062 0x22a42cc86f90ffa 0x2372065c5630fc6)) (q (w 0x239c47588bd043e 0x145c3e8879d11a6 0xaac03b80ca81e3 0x16601880591126) (w 0x122c33883e10525 0x229445686f90f1a 0x1e7445488b5115e 0x1f0c2b187e30a2e))) (q (q (w 0x9402c40779682 0x237a065c6dd00b3 0x1fdc2b5421f8af6 0xc417a80cb116a) (w 0x22b202cc89300b2 0x22bc45288a70f26 0x36b2065c8ab116a 0x1be43ad8d4d0c8e)) (q (w 0xbd445588af115a 0x1fe435389d51126 0xc45a087c30ac6 0x321c544405980b2) (w 0x1b744348f3f0576 0x224c02c85b10002 0x94000c6d90062 0x81c1e48e1284e7))))) (q (q (q (q (w 0x2c8c556848b0082 0x1e744548287114a 0x1a9c38f85170fa2 0x1b844578bbd0efe) (w 0x21a430980190bd2 0x16c445a88af115a 0xc4449827300b2 0x9cc0198058840f)) (q (w 0x6202cc025040e 0x22b4434893d12da 0xc402c8893115e 0x209423384a0840f) (w 0x1f4445483db115e 0x1bfc4ae82070a2e 0x445a82ab0d4e 0x1640188893115a))) (q (q (w 0x123c29188a6840f 0x2f4c3e9852d0a1a 0x81c3ea83e101f6 0x84c3cd86130bfe) (w 0x200c45788ad116a 0x1f0c2b187e30a2e 0xaac01880591682 0x601280011126)) (q (w 0x1fc422284b90d15 0x33640a4885080b3 0x136c41e88a7091e 0x12ec27184eb0b96) (w 0x1aec45588a91166 0x16b45de879510d2 0x4449801905ea 0x81e01288af0062)))) (q (q (q (w 0xbd44a982ad0575 0xc400082071126 0x30e2103c02509de 0x1b6410342738a02) (w 0x22cc0f08868840f 0x2e3445241e19152 0x22a445981e10ba2 0x22bc45688ab116a)) (q (w 0x81c28b879d0fa2 0x21a20f0c0190062 0x81c0f082778066 0xf8419a41e18032) (w 0x184c36782e10bfe 0x22ac45a88b30ba2 0x1fe435389d50fa2 0x22bc5a087c30ac6))) (q (q (w 0x81c28b88ad0426 0xa0e0f088930062 0x22d445981fd1311 0x22bc45682830b66) (w 0x2d043e888030f86 0x224c00081e10a2e 0x7860128031040e 0xbd40c3c5cb030d)) (q (w 0x16b445488b50002 0x3a520fec031040e 0x90c0c088a70332 0x172c123424390d2) (w 0xae442881fd0486 0x16b428b879d1006 0x22bc449800105ea 0x81c45a8031115a)))))))) (q (q (q (q (q (q (q (w 0x90e4a981fd9152 0x53429d83c90ed5 0x213c2458b8d00a2 0x22bc4498243114a) (w 0x1e7445488b5115a 0xc410385170fa2 0x5360fe820704ee 0x3ec41e80cf0c7d)) (q (w 0x2b5c0d584e30a02 0x940a641fd8aa6 0x1d943f58058829b 0xa0413f81b10e4a) (w 0x1bfc1198b1f1a72 0x145c35388110fa2 0x78434f80011156 0x81c45a86131152))) (q (q (w 0x224c0a68213115e 0x2ada02cc031115a 0x20f445389a7124e 0x30e413981ef09c6) (w 0xe2c45342339366 0x16646ad891b03fa 0x53402c816b0466 0x81c0f088b51152)) (q (w 0x5ae00088930062 0x166453a820b1235 0x5ac43482b3114a 0x22bc0f0889300b2) (w 0x81c45a8031115a 0x166012814d1152 0xe84428414d8dba 0x172c45380e102d7)))) (q (q (q (w 0x16444980010b5a 0x6443488b5115a 0x1a9c37f85171006 0xc417a8bbd0f2a) (w 0x53400c88690066 0x13ba019c0590dc2 0x365403e41e18dc2 0x84c21988250942)) (q (w 0x12bc02d407d8c26 0xf8403e8dcb114a 0x39a430985a10bfe 0x16400088b3116a) (w 0x275440187d1143e 0x22bc5a087c30d4e 0x53428b88ad0426 0xcc44982f50062))) (q (q (w 0x437080588003 0x12340c14001804a 0x2c25585248067 0x1665178045139e) (w 0x16b445581c30109 0x1f636d800080b7 0x21645987e50d59 0xc403e88930556)) (q (w 0x1c7c03280e4829b 0x1b7c0a640658d4e 0x1b8c00040e58002 0x22d40c38868829b) (w 0x3942d682f51152 0x4371803100fa 0x13ac07082a8830f 0x172c45a8861114e))))) (q (q (q (q (w 0x200c07285ad05ea 0x1e5435386ff0a2e 0x22b40c38893177a 0x22a4598807d0062) (w 0x386012814d0002 0x39603e801904ee 0x1ff435183c5173d 0x1efc05488a51b76)) (q (w 0x1a0c38a8c8b0dee 0x16cc00086430556 0x200c3f9879d01c2 0x84c69c874f0a2e) (w 0x22d444986a70dfe 0x114402c414d80fa 0x63443087fd0a5a 0x166070807d1b76))) (q (q (w 0x1aac53b80a50aed 0x229c430853309ca 0x22940288b290eda 0x1e74070814d00b2) (w 0x22d45de87950a2e 0x21a44598de700fa 0xc400088ad0032 0x436f802501ca)) (q (w 0x1312018c8810003 0x25cc0ec80e70a36 0x6040cc81130016 0x10e442f40518306) (w 0x166003897303b2 0x454028407d800a 0x220403e8a0c80a3 0x92c01840a58002)))) (q (q (q (w 0x21a2052c0a501c3 0x1b642d78b9704ba 0x6ba072c8a9014a 0xd1419783290382) (w 0x1b640c080510726 0x14605280e50062 0x22a2072c6d90149 0x30141f9844b04ca)) (q (w 0x11400589ed09c6 0x22a2073c0a51926 0x394073814d84ba 0x22d437c878c81cb) (w 0x39443440e7915a 0x6ec1cf891e81cb 0x22ba019c0330052 0x144019418781ce))) (q (q (w 0x130c005405181ca 0x324c02886d90726 0x80a072c031014a 0x2c7c152418d808a) (w 0x70624184228333 0x22b441287a3114d 0x11ec45488af116a 0x2bdc00581c104fa)) (q (w 0x324c0c68b510db2 0x29402880e50b5a 0x2bdc00540518062 0x344c6098d2481cb) (w 0x14401881db1872 0x1b84028c025014a 0x4120c6c4ef014b 0x16bc0c680510dba)))))) (q (q (q (q (q (w 0x145c37f87951006 0x14409c86a7177a 0x7f636e8050820b 0x2940fe89cd14a1) (w 0x414028818d0742 0x2c4908e0c814b 0x404052818d0b72 0x38408280510062)) (q (w 0x21dc09b803080a3 0x14400c8dbd0032 0x142052c0510dbe 0x11e4047407180e2) (w 0x2b0c0d780610326 0x288c08983151316 0x6041a2800b015e 0xa41d4839d0306))) (q (q (w 0x3860c1804d0d12 0x2c41cd87f51a65 0x2c07083450752 0x1c402886890052) (w 0x2940c1804d0b5e 0xcc02886e30062 0xa602886df014a 0xebc0dc80950381)) (q (w 0x128c0bb403380a2 0xb7c0e683fa809b 0x2c1a280b11b32 0x1c61d6818300fa) (w 0x60408a8089035d 0x39401981831ad6 0x14403881010dc6 0x92c0188029014a)))) (q (q (q (w 0xf6c5b940298062 0x56c41280338306 0x22ac45988a914b2 0x2bc1884051915e) (w 0x1c601481830ace 0xc42d783890d12 0xe8409d407d8052 0x1f603e84ee8113)) (q (w 0x5aa052c9cf1bb9 0x22d405288a70f66 0x56c44988a90dba 0x324c03e803109de) (w 0xc403884ee80fb 0x13340dd8372814b 0x22bc45688ab1166 0xc42b187f900fa))) (q (q (w 0xa7c59340a5814a 0x13bc0c1856701f6 0xa403e88ad1126 0x22402840af8062) (w 0x14003818301e6 0xa428b87d1015e 0xc4277807d0b5a 0x324c01884ed014a)) (q (w 0x22636c807d92a6 0x1f443486d90299 0x29601485af0712 0x100c5da8c6f1b25) (w 0x15bc214844a815f 0x12ac026894b023a 0xffc0b7800b058e 0x13603e8c93008a))))) (q (q (q (q (w 0x316460282050091 0x229c0c78579104a 0x21a445488b5129a 0xc4026807d0052) (w 0x12605288930112 0x124026c2b300f9 0x126012807d0dc2 0x7a41a8829f0acd)) (q (w 0x27e45a088b5136e 0x21a445687750df2 0xa402488931156 0x2960188c93115e) (w 0x642070c5ad01e5 0x444988ad129a 0x12401880e10052 0x315a024c869014a))) (q (q (w 0xae45d388510a5a 0x1a0473487c11006 0x16844d1867d116a 0x2c1638c1b0956) (w 0x122052cc93008a 0x1f436f8025009a 0x12464980708093 0x12a4160404d8062)) (q (w 0x136c2798c6e80e3 0x2bc33b804b0c1a 0x2c2b381830806 0xa40188c930b72) (w 0x12e03e804d0092 0xf6c07d8d1b10a1 0x229c10888250306 0x22b445488b5014a)))) (q (q (q (w 0x1240148893115e 0x12c018808900fa 0x138c4304029809a 0x324c024cc3901f2) (w 0xa4454807d0db2 0x1f4370807d0dbe 0x12e1cf844c8053 0x2a014c0250051)) (q (w 0x1ff427189ed052e 0x16642d7814d077a 0xa410088691152 0x26a026c0310492) (w 0x1294566880d00d2 0x21a445786e519da 0x9244548029114a 0x1a602680310402))) (q (q (w 0x1e7405c8acb150d 0x1a445385330916 0x21a445288a9116a 0xa44498201115e) (w 0x13602680310492 0x1a64278d2f0755 0x1f601488a510d2 0x13445788a90b32)) (q (w 0x15c709404d8052 0x2fc45a8613163e 0x1f0c5e484b70082 0x2d043d386fd0efe) (w 0x199c5de87fd0fa2 0x22bc12588ab0df2 0xa42cc88ad114a 0x1f443480190d3e))))))) (q (q (q (q (q (q (w 0xc445788a90b32 0x136014804d1126 0x2294457807f0299 0x1b6402680291152) (w 0x93200cc8690032 0x13600088810496 0x1b64123827507c9 0x1e9c02680290032)) (q (w 0x2f6a026c0290b32 0xa5c5ff81db1512 0x13445440578052 0x3b8c275847c809b) (w 0x229401388b3109e 0x1f600c8029009a 0x3b8c1ed86d907c9 0x6445280270916))) (q (q (w 0x13403e8bbd1356 0x9e45488af0052 0x33b408a80b90015 0x444080290496) (w 0x60c05c89ce809b 0x640008881004e 0x1e744d8814880fb 0x1cb4543848b091e)) (q (w 0x214403e88a716e6 0x224c00c8183009a 0x22041258029114a 0xc92026c0270002) (w 0x1f6561833d046e 0x145c06687d100a1 0xc401488ab1166 0x1460268019004e)))) (q (q (q (w 0x319418a8d471559 0x2a1c54b84e301f6 0x129456b8ce9116a 0x229444985090db2) (w 0x1b6412340898052 0xc401480190112 0xdba028c051004e 0x20f44538181032e)) (q (w 0x22b427184eb15ae 0x3b8c0ce4089808e 0x229c1b783db0866 0x166402388ad0eda) (w 0x640148893114a 0x22bc0138051009a 0x320402b40199152 0x13601880278052))) (q (q (w 0x7b4459405189de 0x1ed401880291156 0x1464578051143e 0x14402bc6e10031) (w 0x26e0f0801880a3 0x35dc6bc82df00f9 0x22042528d1f150a 0x14400c80290002)) (q (w 0x600c86e10136 0x66c5908e010015 0x10c449405189a2 0x6436e8051139a) (w 0xe8436e8adc8087 0x401880430052 0x2092000c0190136 0x22cc2e887fb1306))))) (q (q (q (q (w 0xa445788a51156 0x2f6c00f8bfe8087 0x14601483fd14f6 0x26c00080430031) (w 0xc4125800180ae 0x209477182908087 0x13bc00c89830866 0x2ef43bf88a50002)) (q (w 0x10c50f89c90df6 0x602b88af0052 0x200ccc7b1ec9 0x10e36d8001804a) (w 0x202bc6e30001 0x9c03ec4ef0dbe 0x9c07688d4804f 0x25cc0218019139a))) (q (q (w 0x1f40c98ec90062 0xa5c07640198002 0x13466c89cd11aa 0x23bc45440278062) (w 0x13428b80290f3a 0x1f400c8043004e 0x25041f284448033 0xf6c18181830a3e)) (q (w 0x436d8063000a 0x136a002c8b30b5e 0x235c2718adb0706 0x22a40028797137e) (w 0xa42d780010db6 0x9e03e80190062 0x1401382750329 0x1b6c5de89ab1152)))) (q (q (q (w 0x6401880290002 0xfac0e4400580fa 0x1be404288ad0152 0xa444988a5116a) (w 0x10c0068a1f0f8a 0x26ac45488b300c6 0x1440188005177a 0x58a002c0190062)) (q (w 0x436d88a907ca 0x307408a800a8033 0x140188c010032 0x9400086e300fa) (w 0x33a4002c0010dbe 0x23a00cc07d0232 0x2b0c5a680610442 0x1fd419e81af1026))) (q (q (w 0x138416f801d0302 0x12946bc8a85150e 0x1f4018800115ae 0x6600c80050052) (w 0x6043fe83f50e59 0xcc412845d01d2 0x229445988a900c6 0xa403e80310032)) (q (w 0x1db200cc0010dc6 0x9e03e8019000a 0xc6018824b0031 0x22cc454808910c1) (w 0x1b6c0148893114a 0x1f40008019000a 0x9402b8031004e 0xcfc000c0010dbe)))))) (q (q (q (q (q (w 0x22bc6ca88b2800b 0x8b46b8827d0033 0x42d784090c22 0x9e28b87d11156) (w 0x217c0dd80531155 0x22bc45988a91bfe 0x8b42fa86bb1946 0x38b445540298002)) (q (w 0x22bc459885f0376 0x1ed4014844f0b42 0x4013822d143e 0x8b41ff8294804f) (w 0x3bc2d781f70002 0xa6000843707fe 0x401385af093d 0xc60628000804f))) (q (q (w 0xc4097835b0015 0x9e000802716de 0x111c22882170ff9 0x17441f0839f04f6) (w 0x1be45c18b37028a 0x22cc45788a91156 0x1ed428b87d1115a 0xce21b8a1f0f8a)) (q (w 0x271c3af86390da5 0xdf45f08559131e 0xca021c0010246 0x14f2026c209004e) (w 0x2ca4245843d071e 0x2e0c4528851166e 0x22bc43488a90df2 0x145c3ce88b31102)))) (q (q (q (w 0x287c3da86a70e3e 0x1441f08b6a80a3 0x435d80f11706 0x263c5df8c3c80af) (w 0xdf45b58be10ab2 0x15a030c0010246 0x1361048027009a 0x1346ff804300c1)) (q (w 0x6ec42f4043804e 0x22b445788ab099a 0x13650f87b51166 0x14f412287350431) (w 0x17442458c450c96 0x1444288041028a 0x22a445588a50b32 0x1e7445988af10d2))) (q (q (w 0x1a9c38f85170fa2 0x146ff8a1f0efa 0x10c026405181e2 0x27e447b4043804e) (w 0x24e4138405791c6 0x10c372406191a2 0x1f622c88508087 0x27e445d845910b1)) (q (w 0xb5c75087e88113 0x148407d848f0b16 0x12dc30083e10a4e 0x122c02085a30a5a) (w 0x224446188e5109e 0x1a9c38f85170f3a 0x158c3f18a1f0efa 0xce2044c089011f))))) (q (q (q (q (w 0x32841b1831f151e 0x1b64021409b8002 0x2be4fc8878814b 0xf8407340b990e2) (w 0x1f14649847314c6 0x2fe4578001143e 0x2fa05cc0b910e9 0x234a05fc0a5004e)) (q (w 0xaf4000406180c2 0x33615f8000818b 0x2070c3770001 0x89c00040e586ea) (w 0x3be118800081d3 0x2079c22d0001 0x4c400040f992fe 0x41609780008203))) (q (q (w 0x2089c1230001 0xd640004115825a 0x4761aa80008233 0x208fc11f0001) (w 0x46c0004117822e 0x48e1ae80008237 0x2096c3610001 0xdf4000412f86be)) (q (w 0x4de1b180008263 0x44209dc0050439 0xb140004111800a 0x25e04b80008293) (w 0x20a6c22b0001 0xb0c00041638592 0x5be1a9800082d7 0x20bbc37b0001)))) (q (q (q (w 0xd5c000418d86f2 0x6464f78000831f 0x20cbca8b0001 0x2f64000419b960e) (w 0x6be4b58000833b 0x20e0cc550001 0x299400041c985f2 0x786630800083b7)) (q (w 0x20f4ccff0001 0x333c00041ed99a6 0x80618f800083fb 0x2101c0051abd) (w 0xd040004205865a 0x2ee05d8000840f 0x2105cc0f0001 0x18d40004211947e))) (q (q (w 0x85e5be80008427 0x210ccdef0001 0x35b4000421d95a6 0x89e00287308443) (w 0x2115c96f0001 0x352c000422d9986 0x8ce61380008463 0x211bcb6f0001)) (q (w 0xd6c00042439c12 0x9267188000848b 0x2126c7730001 0x3594000425d86ce) (w 0x9d61b4800084cb 0x213bce630001 0x3864000427b9da2 0xa1e1c080008507))))))))) (q (q (q (q (q (q (q (q (w 0x2148c9bd0001 0x28940004293870e 0xa866c48000852f 0x2152c3990001) (w 0x2fd400042a987a2 0xab61e980008557 0x215ccec70001 0x3d2400042bb9bda)) (q (w 0xafe5678000857b 0x2160c5730001 0x100400042c39812 0xb1e2038000858b) (w 0x2164caeb0001 0x28b400042d795c6 0xb7e4e5800085bb 0x2170cc990001))) (q (q (w 0x103400042f78812 0xc0e20a800085f3 0x205ec0bd0001 0x28a40004311882e) (w 0x7de0fb8000863f 0x2196c41d0001 0xadc000432f8842 0xcd62058000856f)) (q (w 0x219dc3470001 0x2bb4000433d97ca 0xd066128000867f 0x21a2c58f0001) (w 0x10bc00043479996 0xd4621f80008697 0x2158c0050561 0x2b40004353889e)))) (q (q (q (w 0xd564f98000815b 0x21abc3d70001 0x19ec000435992b6 0xd76650800086b7) (w 0x21afcd970001 0x11ac000436188d2 0xd9e239800086c7 0x21b4c0051969)) (q (w 0x1214000413d827a 0x326064800086db 0x2092c1250001 0x12d400040e381c6) (w 0xdce60a800086df 0x21bac72b0001 0x120400040db81b6 0xde6531800086ef))) (q (q (w 0x20f2c1e50001 0x78c000437b96d6 0x6de0db800083c7 0x902000c5350001) (w 0x140514241800a 0x1600280388147 0xaea01cc0271159 0x17fc24583e10a5a)) (q (w 0x2240478613069e 0x287c3e285170f3a 0x18405c88af0113 0x1a7c0138039014a) (w 0x9405f82090086 0x18617281b88073 0x185c11d85990c9d 0x19c2047c5170fa2))))) (q (q (q (q (w 0x34404f80a107d2 0xec0478202814b 0x2e66498a80811f 0x2e205dc0bb00c1) (w 0x116445e40b98072 0x22205fc8ed10b6 0x1a7c45480bf011e 0x5d400781130db2)) (q (w 0x162c05286a70e3e 0x158c3f1809b01f6 0x2240b0886e8113 0x2e404d8113115e) (w 0x9c02180390db2 0x16dc0834039804a 0x2b5408c81288087 0x23e146834c8113))) (q (q (w 0x9c2d680450085 0x1fc45440438072 0x10c01c88af114a 0xcc0fb4039804a) (w 0x4fa021c209086e 0x19c419585a3121e 0x123c189829f042e 0x53404b83390686)) (q (w 0x158c3f1815b12e6 0x2e608c834280ff 0x123c0788d3111d5 0x53419c807f0686) (w 0x2e42b187e302b6 0x5342d6808902b6 0xa7c08c817a80ff 0x287443e81bb062a)))) (q (q (q (w 0x243404488d30412 0x9c2d6804300fe 0x10e0a68039115e 0xdcc0058105026d) (w 0xc4a03fc0451926 0x25cc42f4089862e 0x10c454815b0173 0x6240dc40438072)) (q (w 0x83c04b837506ce 0x2a05fc0390086 0x4dc19681050686 0x1da0b0c039017e) (w 0x85c14f807f03c6 0x2e41b94077841e 0x2fc01380770202 0x1de01c804302c2))) (q (q (w 0x2c12989731acd 0x8ac5a8832d070a 0x1dc0a481e91836 0x10c10780bf05ba) (w 0x9401c80270b5a 0x11c42f68250804f 0x129c18f8ab317f6 0x3cc09e80e50372)) (q (w 0xbb46b1403986ce 0xd9c36d80390572 0x37201cc027025e 0x126c226852508a2) (w 0xa3c1a640438766 0xfcc021839c80ef 0xe4021ca6f19de 0x1dc0dc4039804e)))))) (q (q (q (q (q (w 0xce4253800b01ca 0x4f4097814d01e6 0x3760c98168817f 0x58645a83e50e79) (w 0xfa44488bef0cd5 0xd940b088b282d3 0x22a401c86db017e 0x137201cc027025e)) (q (w 0x126c22887fd09c6 0x1f741d9839d089a 0x22a405fc02714de 0x62636d802682c3) (w 0x18040ba843b0f4d 0x22b443488a507ca 0x624353871f0df2 0x41400581610412))) (q (q (w 0x3cc07d8113029a 0x16b456a80391152 0x2acc28c403981e6 0x2cc0b0c22d03b6) (w 0xe40b7811906ce 0x9c01c81190086 0x234c50e817a8087 0x62617e88e282f7)) (q (w 0x6243418d0711c9 0x1f8c33886db03b7 0xce42478563101e 0x824013817b0086) (w 0x46414f814d01e6 0x1dc15640438072 0x4640b7804301f2 0xe6013814d0072)))) (q (q (q (w 0xcbc021c0dd1151 0xa409181370226 0x65203bc5af05f2 0x145c271879d01ea) (w 0x1b1c41540f591ae 0x3d438f886f1172 0x64c14782e30d4e 0x35c428f82cd0582)) (q (w 0x3ec0898105023a 0xbe430780770062 0xa401c80270b5e 0x414122800a8053) (w 0x35c203bc137065a 0xa403b80cd0646 0x182014c039004e 0x2a03bc13d06ba))) (q (q (w 0x1dc0828101017e 0x2fe45480270072 0x2fc06e80e10371 0xa3c089813d1152) (w 0x9c01c80771ae2 0xa7c36d808480ef 0xe401380770246 0x88c00540778052)) (q (w 0xc8c0dc8d67039e 0x1dc6d880cd02c6 0x9c09e80390052 0x64c36d847e8053) (w 0xa601280288073 0xa601486df004d 0xafc15b85af06dd 0xc2a03bc0f305ae))))) (q (q (q (q (w 0xe14109800b12e6 0x25410b81230506 0x1dc08081051ae2 0x1de079838d05ba) (w 0x2fe1058335052d 0x1fc04b80450016 0xd9a03fc0291926 0x236a06ecc8103b2)) (q (w 0x11bc14f8a1d0ece 0x37445981371ace 0x1b7c2b187e30db6 0x93465740dd80ee) (w 0x3d636f86db0292 0x3c5c36d80e50085 0xa3c10b8137025e 0x16b407a80dd012a))) (q (q (w 0x9c03f802500ee 0xd0c1b340438052 0x10c0828d710232 0x85c1a140778052) (w 0x2c03b8095051e 0x9c0218101020a 0x82401940278052 0x32fa021c0310053)) (q (w 0x940214077803e 0x3c2021c031009a 0x1f14026c6bb053a 0x17dc26f407f943e) (w 0x1c76480dd803e 0x10c102807e81eb 0x82401382010b5e 0x37fc028407f804a)))) (q (q (q (w 0x81403f812d0262 0x9c35d82010086 0x2242021c6e50b5e 0x32a028c88913f2) (w 0x355203fca1f0f8a 0x5e42c5803d01a2 0x4c0d08a9b0d92 0x21a4455872d10a2)) (q (w 0x1a9c38f8881114e 0x2ef43ca85170f3a 0xdb201ec6bb0262 0xd4421b803d1676) (w 0x32e45980f3115e 0xd8c098808f0559 0x22a2047cdff1a92 0x10c04780270196))) (q (q (w 0x5dc0e781b8811f 0xd74096800b10be 0x10c1a8808f03c2 0x32e396848a811f) (w 0x145c3ce8131007a 0xac4fb8054807b 0x229c43488ab0976 0x1a9c38f8881114a)) (q (w 0x2ef43bf85170f3a 0x15645786bb028a 0x10e0478043004e 0xac245817f0b15) (w 0x246446088cd0082 0x10c4788877111e 0x3c438f879d0efe 0x9c3538517177a))))))) (q (q (q (q (q (q (w 0x94079808f0d76 0xf445740439152 0x4c46ff88b3007b 0x22a4021812d004e) (w 0x23e1a383668087 0x2ea021c0430dc9 0x3cc5ef40bb86ba 0x3cc01441638412)) (q (w 0x168c6398cbe8053 0xd4450f87b5055e 0xd1c649836682f7 0x3cc0cac5ad02ff) (w 0x20a014c0250052 0x7c0bc844d0a5a 0x2c28d82e30396 0x7b4161827d10be))) (q (q (w 0x1e5418182c50246 0x145c5de803d0fa2 0x182430888b306a2 0x16bc1a9860f07c2) (w 0x5e664981e48107 0x2a041c0fb0105 0xf40f6885f00ee 0x22ba0d0c8b306a2)) (q (w 0x20c0d088ad02f6 0x22cc02180fb004e 0x114462240838052 0x217c00f844d02f7) (w 0xc0c091827d01f2 0xd4428b803d0fa2 0xa404180271166 0x1dc42f41a18dca)))) (q (q (q (w 0x1b9203bc12301f2 0x20c0d08077007a 0xa44598351004e 0x13403f4029804a) (w 0x287c3e2820901e6 0x812026c029004e 0x37442f408394aa 0xf40f680dd97b6)) (q (w 0x1040528240807b 0x624466858b01a6 0x23c443b888f1182 0x3ec35d80f1007a) (w 0x2ef43bf86a70e3e 0x158c3f18a1f0f8a 0xa42d78083009a 0x20c03f80270086))) (q (q (w 0xa402180270b5e 0x22cc02a86e4807b 0x9401e8029004e 0xf636c80299152) (w 0x1e3410483e10529 0x232446785a313f2 0x287c3e288cb118e 0x80a021c5af06a6)) (q (w 0x2c5c4fc89fb047a 0x138c26d848f05e2 0x23a42f5853308c2 0x10dc22180d3116a) (w 0x2a6a026c10d0212 0x443008d550a1a 0x145c3ce88ed0b46 0xbc4505830680ab))))) (q (q (q (q (w 0x112c03d83e1038e 0x154474845108ca 0xe7c1d98a810412 0x10dc0268171197e) (w 0x1e74353874f06a2 0xd4c50f87b50a2e 0x10c08681090b5e 0x2c737812e809b)) (q (w 0x1144271836519be 0x23a42f585330d8a 0x200c46e88e50c26 0x34dc47440558a2e) (w 0x222c1f488910f1a 0x1f141a88055009a 0x10c2d78353143e 0x1563dd85e2809b))) (q (q (w 0x15203dcea10216 0x4465f86e7073e 0x17ac1e1807b0886 0x87c47988e711d2) (w 0x43402688df111a 0xd4421b869f0212 0x16bc1a98a1f0f6a 0x7ac45a40118086)) (q (w 0x17ea008c0430022 0x270450d8451188e 0x21c443c895f10e6 0x16bc1a98a1f0f8a) (w 0x212c058860a809b 0x224464980cf0016 0x4407d814f03d6 0x1a9c38f804d0086)))) (q (q (q (w 0xd4401e8029004e 0x10e00f82068023 0x2c0588b551475 0xd4407980bb1926) (w 0x182026c0290022 0x1dc4b28135031a 0x16b40bf81fd0176 0x9c1a88011009a)) (q (w 0x24ec12040118052 0x136782834e8053 0x91a021c04309bd 0x46013803d0022) (w 0xf60a780fb0061 0x4645480250021 0xf202ac2591a91 0x13a438f845313b6))) (q (q (w 0x218445286a711d2 0x22d445388b30db6 0x5e443488810db6 0x1b7c45480270022) (w 0x4407980550022 0x15636d8010807b 0x139430d8619128d 0x9c40df82a309d2)) (q (w 0x1be404288b510c2 0x287c3da88ab115a 0x19430d822680f7 0x1ec0df82a313a2) (w 0x1be404288b5104a 0x287c3da88ab115a 0x22cc09e8039114e 0xf402a801110d2)))))) (q (q (q (q (q (w 0x41a032c881004e 0xf41a885ad068e 0x22a400886df00ca 0x4409e80391a92) (w 0x180c3474039807a 0x229c04280a90266 0x22d44598881114a 0x145c3ce86a70e3e)) (q (w 0xe4013805510d2 0x180c4804065807a 0x22b405480030266 0x22cc44088a5114e) (w 0x1e74353871f116a 0x15403288690a2e 0x22a401e8039004e 0xe01280110dbe))) (q (q (w 0xa0a008cc9301d9 0xe62d78353017a 0xe41c68d21061d 0x324c20983730246) (w 0x16bc17b80f30006 0xe404180308073 0x12ca01cc0270b5e 0x8c417389851b82)) (q (w 0xe9400580b1061e 0x10dc77482830dca 0xafc1a5822b06ee 0x3cc01c81f70292) (w 0x22a201cc003004e 0x2e4a008c0030022 0x17441a184e3053e 0x2334463884f0b46)))) (q (q (q (w 0x1f8c50f87b5116e 0xf60ad88af0ac6 0x168c5a5839f14f5 0x1c4578a1f0f6a) (w 0x116c114405582b6 0x22ec09f83e70916 0x1dfc3ce814500aa 0x15628b88af177a)) (q (w 0x6241f380410051 0x1a9c38f80551182 0x287c3e28bbd0efe 0xf40ad800d115e) (w 0x1aec07888690053 0x22f4785848a807b 0x1e7401e82790052 0xa601288af0a2e))) (q (q (w 0xd0c07a828f042d 0xa44598063015a 0x4401c8003004e 0x1d41d187808053) (w 0x9449d86030482 0x234c50e8e3f1172 0xa443788d1118a 0x1a9c50f871f0f8a)) (q (w 0x4601380390022 0x2c15583611591 0x10dc518834319da 0x440fb8149043a) (w 0x4600180390b5a 0x6e410b8329061d 0x22d2014c20f050e 0xa428b879d1d2a))))) (q (q (q (q (w 0x1b7c45788a70db2 0x9c0018011004a 0xd9a001c1251152 0x202008c0f3168e) (w 0x374426d40278dba 0xa600184a50356 0x1b7401cc6e306a5 0x1b74001403d8b5e)) (q (w 0x15614e88ac8083 0x18e43880af10e5 0x19601e80b5025d 0x104032829f0109) (w 0xc3718003007a 0x1d6371800280cb 0x5bc03dcac91991 0x2b41a682ac815b))) (q (q (w 0x10404786b5093a 0x19603280f30b5a 0x21ac43689c110c5 0x22d2047c87310f2) (w 0x22bc45988ab1eae 0x9f445685170fa2 0x1b8c079804100ca 0x2232032c0bb0006)) (q (w 0x1372028c88b00a2 0x2bf427d83b307ee 0x18c43a40ad8b16 0x1b7402880ad00c7) (w 0x3ec001810506ce 0x2be079820900ca 0x13ec1d98c4f06cd 0xc2c58afd197e)))) (q (q (q (w 0x3cc028814d01f6 0x2bc02080630412 0x1b8c079820900ca 0x27e441640af8006) (w 0x3b62e18831105e 0x3b401181a91141 0x162c3638afd09f6 0x18c5de86fd02ea)) (q (w 0x13636e8051009a 0x44c08283670dc6 0x19410480fb0006 0x152028c0f3015e) (w 0x2bc0288a1f0f8a 0x195a028c20901e6 0x18e2d78d710082 0x222444584cd1119))) (q (q (w 0x2a0442f80ad0376 0x2e6a056ca1f0f6a 0x2b443888750ba2 0x9f437185170fa2) (w 0x3ec00188b31ae2 0x104032805100c6 0x2244249888c815b 0x2da057c88f1116)) (q (w 0x2bc0a581470f3e 0x80c383823d047e 0x2c026803b0dce 0x3c05a82c305a2) (w 0xc0ba858b014a 0x1c4c082810101f6 0x1f8c5de86fd0a2e 0x14403180ad0ac6)))))))) (q (q (q (q (q (q (w 0x194089804110a2 0x3e00186e310d2 0x144218803d0005 0x2c406e403b801e) (w 0x162c57e84fb09b6 0x19407d80031102 0x21a4007803b00a2 0xee0bc8195001f)) (q (w 0x16b400780270005 0xec0bc843102f2 0x1d340dd82068077 0x13ec4348a7f15fa) (w 0xc0f280431102 0x9a01ec06501f6 0xc007803d0b5a 0x1b741748cae804f))) (q (q (w 0x13ec64481a5003a 0x9a200ec58b15fa 0x74435886d04be 0x4d41b3848f1102) (w 0x2ef43ca83470cfe 0xc08c814d01f6 0x19401385ad001e 0x48a00ec03b007a)) (q (w 0x7c42f404380f6 0x3c046b8401f8552 0x3ba406383b917ee 0x10c066811d003e) (w 0x220457e8c89078e 0x3ec001858b0dba 0xec013801d00ca 0x3c01e85ad068e)))) (q (q (q (w 0xc370802510d2 0x214414d88b4801f 0x7645688a5114e 0xc2a007c125001d) (w 0x3840dc81cd064a 0x96c01c80f30246 0xbdc20983730246 0x134421b81f70b5e)) (q (w 0x7e079800f0006 0x414013c1010015 0xc400784d10073 0x94c13a82248077) (w 0x20c2d7822b0606 0x7c079800f0076 0x2fc1b3401f8062 0xd940208a508063))) (q (q (w 0x7dc00f8c93054a 0xa01dc00f086e 0xee03a803b0dc2 0xa7c33881db101d) (w 0x1b7419c8343091e 0x1f8c001814d0022 0xf600780290ac6 0x4dc14f86dd0109)) (q (w 0xec0018029007a 0x1640074029803e 0x3c0a680970062 0x10403f82be8063) (w 0x7c01d80290062 0x1b8c00186e1001e 0x15c47540298006 0x2c44a087c88063))))) (q (q (q (q (w 0xd0c1878367062e 0xc40148119001e 0x10400f88af0412 0x16b400780410542) (w 0xc600186e3003e 0x9f4005817b12a9 0x48a01dcc931ae2 0x7c0208a5106ca)) (q (w 0xec014403d8062 0x5ac28b87d10062 0x2f6a01dc00f007a 0xc405c83730202) (w 0xf401d802902d6 0x28c40214029801e 0x3c02080290292 0x1b8c018801f0b5a))) (q (q (w 0xe00186e10006 0x22b2007c5b11e7e 0xf7c1b3401f9bee 0xc62d880030053) (w 0xee0dc81d108e9 0x16c404b80030492 0xb5c1b28a5105ae 0x2134453403d825e)) (q (w 0x10645688a5116a 0xd9c1db81fb05b1 0x4bc365867d0952 0xf437282490372) (w 0x7a021c003012e 0x30c2d08a1f0f8a 0x168400f404d915e 0x22bc026836706b6)))) (q (q (q (w 0xb5c1048a1f0f8a 0xf402180030dba 0x3cc007403d826e 0xc607980308087) (w 0x16c400180c306cd 0x31401d404d81e6 0x16c404b8003009a 0x3e201dc03d01e6)) (q (w 0xc0a6803b009e 0x40c453403b807a 0xd141ae81b8807b 0xee01d80ba809b) (w 0xf641bc8c4d063d 0x11dc1b3804f9872 0x14600180f30b62 0x15e07983b10661))) (q (q (w 0xc2028c00300a2 0x1440a68339094e 0x394090403181e6 0x6e409783650062) (w 0x3cc2d886db06d6 0xc604b80030076 0x21a4428803d0039 0x6e40628028807b)) (q (w 0xec001803106d6 0xc607985b1012e 0x6e42368f3d066d 0xb5c1ae833d0166) (w 0xc4001803b0832 0x26c027833c80a3 0x634090404f8b62 0x4b41ae83650372)))))) (q (q (q (q (w 0x1360278419009a 0x22d44128157114d 0x144026404f915a 0xc6001803b0062) (w 0x12a461c84cb0cf9 0x12641b3836d01f2 0xec00180310db6 0x534094404d829a)) (q (w 0x14601880f3009a 0x194c32d805d12c5 0x7741f784c70bca 0x19f4254849d06ce) (w 0x25c00180e505de 0x13040dc4059829a 0xec001809900b2 0x103c018812f012e))) (q (q (w 0x13402880f3029a 0x5bc26082ac809b 0xec018804d0006 0x41401440318176) (w 0xc42d880030053 0x33ec2c5403b81e6 0x17c357808f02c6 0x214426d84e31102)) (q (w 0xf7c1b3811b0162 0xc410480fb0006 0xec07980430b62 0x15c0014043804a) (w 0x1b6c021404d8076 0x136c093803680a3 0xd9c08d80b1144e 0x3ec00186e307be)))) (q (q (q (w 0x10c07985b10062 0xee028804d0076 0x46c0c983e306cd 0xec3718dff1a92) (w 0xee01880030086 0xbac021cc6906cd 0x10a026c0030062 0xc018804d0932)) (q (w 0xfbc0fd8daa8087 0x136082836715ae 0x14601d80030062 0xfbc1db83dd0041) (w 0x17c357405783ba 0x2c442884db09c6 0x63c02b83670552 0xec00180430062))) (q (q (w 0x134001405180a2 0xc410488af0082 0x14401d804301e6 0xfbc32e81c88083) (w 0x4141b3804d88ae 0x14600180410062 0xc40c7804d0551 0x74001803b0082)) (q (w 0x10c079803101f6 0x9402880410db6 0x31a41d8870c8077 0xc4001841b0006) (w 0x418076 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1135039063265132683),(1,1884206),(2,1072090532207275337998464704534),(7,9150666053127259447342),(8,66196289452659523588243502),(9,36574175471404191230189575),(12,13577920662906461806640),(13,129208119517298),(14,9298212975323011842074),(15,13356577745122257289258),(18,33),(19,120406926311558),(20,8523413695977598705710),(21,479173073694554327207190252339709734019099),(22,542252195171884259039995224078),(23,120406858940509),(24,136351656919086),(25,5030631863655118206320706714943520),(27,70730425570698803507068954),(28,14698111110),(29,1116992774622920750),(30,9298212975323011858588),(32,9150643520284038250542),(34,14698537099),(35,15772475506),(36,9298199458471983456288),(37,13960339527),(39,76170960720874311200669727),(41,2515318406800869495211766445293600),(42,109416420787298211269074986),(45,579425456084811334407837638703),(47,72543592885088743304986653),(48,98967590617134),(52,34155733432794977891778591),(53,8855085730906832756774),(55,8892389109848368947314),(56,136901345566834),(59,579421832480525782656261963822),(62,5755947163079718592544),(64,1135043460707606642),(65,8670987648019868114990),(68,12282282041),(69,409845160357314579),(70,58830448975883),(71,623994323983066660774779109406),(72,113813144936583),(73,14228799692),(74,132503030833198),(75,11611234350),(76,121510666289266),(81,32040334496790677406572567),(82,916146359717950851494646571027),(84,123323420671536547729367072),(93,11409768494),(94,15771967534),(96,1121523314097201198),(98,12148170899),(100,87421510377586),(101,106393515609127175525621792),(102,12148170866),(109,756691059396722734),(111,287),(112,16980091061),(113,1080993118688264238),(114,12685058205),(115,109417084888105854285258826),(116,15772000427),(117,986402127646638194),(119,15771984011),(121,15771983918),(124,98415552807026),(126,1841989291971141638),(127,309519165923789313519502458912),(128,14698111115),(130,14698111123),(131,13892731018),(133,23576710133417695275835402),(135,19109822793423367188100046196108943382),(136,10404368996933625331722),(137,14698127515),(138,14698143899),(139,10671595675),(140,12013887643),(143,10537361547),(145,12617924778),(146,1302574),(148,8634062628074497851506),(149,136903895752851),(150,12617859226),(151,12617924762),(152,16980091037),(155,11946770586),(156,129207717453938),(157,1342130966025822218),(160,544999334170386520),(162,544997683828957216),(164,12282388594),(166,11476754478),(168,309521584070644009649404862496),(169,1080943080708104206),(170,8080601746423671840815),(172,927820694585835552),(173,9150666050926625734753),(174,1585320401054597152),(176,986403779732783251),(177,623994323614131779301460934702),(179,113652235457531251960594505),(180,7505115550092952816780514607906870),(181,12282388627),(182,58488486226286213858576681870402248727),(185,51513710409124042249651836107134205999),(186,1288047087694594062),(187,16980091053),(190,50583642456090),(195,109417084915129658790273098),(197,1589889421086941198),(200,10671579270),(201,132503030603822),(203,12282282098),(204,4237642504136547623886238370229647202535022673),(205,16443154602),(206,129207382007947),(207,343044507361673531910620238909192190418976),(213,120960977158258),(214,8523219964218478682138),(215,12349530226),(216,222104838832168),(217,9298239996920775581728),(219,1058445979601313907),(223,13208413748962376736809),(224,120410080436338),(228,1022413883913068590),(232,127004935774254),(235,1585320401323032608),(238,127004801294382),(245,563003285842427930),(246,12617859219),(247,1040451924339040370),(249,116562125750425),(250,127558852468871),(251,12281856078),(252,75262421190800376592646168),(254,136904365744242),(255,118753430560794),(259,15771942958),(264,12416622746),(265,12416622762),(268,129207314825355),(269,1040455223813562482),(272,8043694750227223527580),(279,1040455768535547950),(281,136903292002418),(282,1053936882281431087),(283,129208053096587),(284,9298240006267967193133),(289,101167352086663),(291,9298240000220116664352),(292,139100369076378),(293,15503646766),(302,103365704048686),(304,9298199467823470338080),(306,1135031363327942770),(309,1360113478899417102),(310,1360113478899384334),(311,1360112928808026126),(313,136904701501593),(315,12147990675),(317,129206375235757),(321,16980091048),(322,932353981027123232),(323,11611021358),(324,97318390079534),(325,127008291520665),(326,97318121644078),(328,10537361542),(329,126456119320623),(332,111838108831314865574789138),(339,307043890308155370335036063782),(342,846769099258085422),(344,1992482575180009390086),(345,16711999695),(346,113813010128967),(350,129207784521867),(351,100616723710066),(355,129205233991726),(356,129204562944139),(357,4464621029224211734575),(358,819754100241612915),(359,5030631863352923613366808732647539),(361,2535598341431173753980246311804957),(363,129204562903086),(365,12684992558),(367,9187293785461324038258),(368,12684951709),(377,75264635128894884081279129),(384,1396146674501828646),(386,1396146674501730326),(388,725166959570427995),(390,69519064483545852848431127),(392,1053962723153567791),(400,8523413689381266964527),(406,120408469757998),(409,136901614207129),(413,12282183794),(415,1135030261802688605),(416,132506923581613),(418,1139510772894089331),(419,15167807602),(420,1085481320052777006),(425,1135039063265132590),(426,1302667),(427,1302662),(428,940943845723931660218104897634),(430,12148097178),(431,1139539910623338610),(435,94018043166766),(436,1342132619454013450),(441,100617327558790),(443,100616723734642),(445,139102919409821),(447,927828387811295254),(456,279803768576604364068803043350),(458,3099404326940413845510),(466,1085496713215565870),(467,1837524727892598790),(469,360331405596942367),(483,14295441522),(486,126455045496879),(487,1058472921126355058),(490,1121523315976249390),(495,127008760717358),(497,127005405274158),(498,138548934877277),(500,8634112154473641828406),(502,8633846428353745231919),(503,127558852075566),(524,1085494515199189038),(525,127005002620974),(530,1040451374582743155),(531,136904701304967),(534,1040455770146414638),(537,131951059410991),(544,12322780866295170981919),(545,17594266599438),(546,53332488683552),(548,1117019166458962054),(554,1837530776011939919),(571,1040455772629164078),(579,2914833287466285522969),(580,1080987069898670224),(581,12987016787981905813536),(586,4243188036147985244189),(594,14698569842),(596,14161174642),(598,981901281160478835),(605,307045703955184262902547415072),(606,886401642377635721902182293551),(612,101717107900569),(614,108203325485551235583762470),(615,563016481593032760),(617,97316510761006),(627,1117025214175568006),(630,132506587684998),(634,113813144936562),(636,136904701649103),(642,104576031436796394391986205),(647,111829881506892948152139803),(648,3394610786062217854990),(650,30790016974870),(651,413),(653,131953543487632),(687,66528238829624),(689,420),(691,1035928531555631151),(709,17594266632214),(716,131955220553809),(717,856720399398518237010145697818),(725,129208120270962),(727,15436898419),(728,15705333875),(739,1080990919330308294),(747,76472896852210410891444338),(749,37783396483989687744757812),(752,8855419053355559501905),(761,8855486621098630652039),(769,10551947481160811274251),(808,62129386946608),(811,1135036313881682090),(815,1085494518957596849),(823,1080987069696835665),(828,10551749296938616569873),(830,134154512908402),(836,119860660068467),(840,139104933027954),(842,136905640812658),(843,139104664330354),(851,432),(854,1053968764427460658),(855,2072672),(875,517972787932479526),(886,1085496716705276043),(888,213308745809960),(889,222652312666118),(890,224851335921670),(892,128658296430691),(894,3514655),(896,63779392733266),(901,3350807),(904,3350811),(907,3383583),(911,3547423),(918,119857237205085),(926,563016481593065532),(927,563003285104230429),(929,1974396),(933,3449143),(935,3547447),(936,9298276032309361516649),(941,108207494967663784778072111),(943,136355885244595),(948,1062974317032202355),(951,130306825986162),(958,3481935),(959,3514703),(961,3187027),(968,4169428061659701960721),(969,896306371617738378730550288463),(970,3514715),(979,53332488618016),(986,3481959),(987,563016481593196636),(988,26391433527334),(993,3416427),(994,3481963),(1001,13651153631026661179442),(1003,544997684231733304),(1008,3416435),(1009,3449203),(1016,563013732679901276),(1020,3449191),(1030,542281209981927381692559122446),(1031,63779392602162),(1036,563003285641101341),(1040,542281209981927381693565763615),(1060,14508844018487257410519054),(1063,508960090113040416),(1070,8486430115495793778730),(1071,11409866798),(1072,1135026959375073312),(1075,1288114707726852110),(1112,86871888511009),(1132,9298140883638408863804),(1140,563003285842821152),(1148,120411020378226),(1150,67707889093214920880947226),(1151,14832836817),(1153,12322934001327489499150),(1156,29319698112917294823981070),(1162,436892599731879950),(1166,14564294809),(1167,1053968764359983142),(1170,13872496542763753201752),(1181,409868250168680467),(1183,37782289539703984942719001),(1193,1892559),(1195,2039904),(1204,11142297321521979711530),(1208,355810211233259546),(1211,279803768576604378913216659487),(1216,123708951281809),(1217,15100797073),(1224,1085496718316495055),(1234,1843312),(1235,12987070831177367224352),(1237,3514721),(1250,454664764074847113837390175494599036100635),(1252,3481903),(1258,3547439),(1264,213310893555784),(1267,463901001343385614),(1268,12322785372643577421855),(1276,4612203994514123972650),(1277,563012083009683516),(1281,34155733468823776454246414),(1283,131956899332294),(1292,13208413754460270542886),(1295,424),(1297,14295441555),(1299,1135030266030686301),(1303,127007553347719),(1310,13893156945),(1313,1918659564040838266886),(1314,32340684347767820887670790),(1320,9298276037814301646908),(1321,14020088509751603503133),(1322,129207784136843),(1326,1040455772629549103),(1337,28110587807869520008265734),(1341,119860056178803),(1343,136351656902713),(1347,126457931743366),(1350,13577366650333239574576),(1351,950359589014364275),(1354,1058469622188712090),(1373,15101272268),(1375,14094557319),(1376,115462613647498),(1386,124259512238194),(1387,14698610802),(1388,1139539913039519898),(1391,1058466323519627465),(1406,83566574952471),(1410,123709756219506),(1417,1013413832088191132),(1421,1139539913509298381),(1422,10671562897),(1429,136903895752818),(1440,416),(1450,16712114386),(1457,1058466873409683661),(1458,2072688),(1474,9298240006267967471818),(1475,15100797081),(1476,13490135175),(1483,9298240006267967594703),(1484,123155906756641),(1494,127008761110663),(1495,15503917191),(1502,428),(1504,1062978718434410635),(1513,114852565094406983399596124),(1527,9150404784419448447030),(1529,355810211233259542),(1537,1085496717980852429),(1541,13893214406),(1548,1053962721274683506),(1551,127007485812875),(1556,127558852821199),(1558,9335110971468507898056),(1561,117108257144966),(1562,14497210503),(1563,986399382491603098),(1564,15503917263),(1565,129206576603275),(1577,14496718962),(1580,129206509478033),(1588,127007485812883),(1592,34155991763780352463994912),(1594,12322906976431257542670),(1602,856730678146176996341057290266),(1604,15101116569),(1609,1695879),(1614,1824007878944710662),(1624,13872514559911175979096),(1628,124807925784691),(1635,1013430876934242385),(1636,134155586650226),(1644,10671595673),(1649,127008291569818),(1652,14698102898),(1653,1135011021960126620),(1654,126457662824562),(1657,136901480038553),(1664,7464550728467797728579036809797680),(1666,111230030490288337657126959),(1672,1135039063399309484),(1675,1666447868322136114),(1695,134155586986098),(1700,123155906691105),(1709,113260301246479),(1710,164378196393990),(1715,96768433111086),(1716,9298276030114298216562),(1719,9298276030114432434290),(1720,11812552750),(1721,12322906976431257542726),(1774,129207314800794),(1777,13872496542763753201720),(1779,1974368),(1791,123155906789409),(1801,1837537373954220104),(1847,14496981139),(1867,299598718729367594470465421318),(1872,1751930493697449994),(1876,8195009592078595304595239553302568),(1877,1823983689688825871),(1892,11812519982),(1907,139102046134353),(1908,981871590655615111),(1914,6789217058629136621704),(1921,8634098644228005576842),(1932,108203104088588605979025455),(1968,1040445323779063942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2567365 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc20d80390061 0x345c27040438076 0x81c65c8b410fc2 0xa0c026c123053e) (w 0x2f402180830b42 0x146018803b0082 0x138202bc0b109c1 0x1da4320839b095a)) (q (w 0x15c6b8813504a6 0x104041885f1972 0x10c018803b0522 0x168401d804d00a2) (w 0xc402080430106 0x10601d80030836 0xc0828101045d 0x13602085b10062))) (q (q (w 0x229a007c041001d 0x1e5445288a90a0a 0x2c08f8851177a 0x6e407088ad03da) (w 0x16c41ef86dd085a 0xc443483450006 0x104007804d0076 0x166170801c80a3)) (q (w 0x761ef82910039 0x16c401880fb0006 0x144020800f009a 0x31a41d2800a801f) (w 0x3c018841b0006 0x217a020c0030076 0xe9409a80571972 0x10402180830522)))) (q (q (q (w 0x106c01d800f0062 0x35c2020c0030076 0x3c32f804d8076 0x14602085b10006) (w 0x10c00e86db001d 0xc02085b100a2 0x1b92007c03101f6 0x332407085c51302)) (q (w 0x184066819b0246 0x19f200ec28710be 0x2c03b80b10d96 0x106c01c8c1f01f2) (w 0xc00780e30076 0x94c58940418062 0x13428d8c1f00ee 0x7401c80410dca))) (q (q (w 0xec018841b0522 0x76001800f01c6 0x33409180e100b1 0x13414682890372) (w 0x3ec01c801d0076 0xc00780e30062 0x1d7c34b80928083 0x122404c84350da6)) (q (w 0x48c12b82550dba 0x7440dc82db0442 0x104026851b10be 0xc01c8291003a) (w 0xf401d800f0062 0x38c01882910072 0x106c007801d0006 0x35c200ec0030076))))) (q (q (q (q (w 0x10600185ab0cae 0x7420d83491ec1 0x10e018803b0006 0x2c4005832d009d) (w 0x3340cd88690cfa 0x1340c980950372 0x1b6c02086e30832 0xec0078003003a)) (q (w 0xa007c0430062 0x92c01d800f0836 0x281c001400f8006 0xc1d880f30b62) (w 0x740a68010803b 0x138c08181fe8023 0x58c3d3805f0bc2 0xc60798209011e))) (q (q (w 0x224444180ff110d 0xc201dc88d1116 0x214400e8011144e 0x31412486e104ee) (w 0x16c41ea81b906ce 0x25c001800f01e6 0x35cc269866e8023 0x340447388bf1196)) (q (w 0x145c0b1877f0fa2 0x76079827d177a 0x3cc2d883df0005 0x10401280108083) (w 0x3cc2d880288023 0x72014c0030022 0x17242e685cf073e 0x1b640ee847707c6)))) (q (q (q (w 0xc200ec0f30b62 0xa444288a2718d2 0x1b64014801d06ce 0x3c00180110dc2) (w 0xccc0118ef4803b 0x37fc5cc8d490522 0x44370801d030a 0x25c2d883d50372)) (q (w 0x46007800301e6 0x7661c83b10b8d 0x8e0db80bd0371 0x16c421682e10259) (w 0x8e00880030046 0x33ac6b38cb909c1 0xd4c16b82c7151e 0x8c008800f0db2))) (q (q (w 0x4b416d81b88047 0x4400185b1085a 0x8e008835d0046 0xc01c8c690849) (w 0x15c53d40298046 0x1b641a982071972 0x1e9c0f585e08063 0x1e545138c85006e)) (q (w 0xc407d86e1177a 0x8c01480390522 0x106c012800f0db2 0x21a2008c0030022) (w 0x2d5433e4023809e 0xd9c07c800f0952 0x3041db814d0022 0xc00780970372)))))) (q (q (q (q (q (w 0x3a018c0bb0053 0x8a01bc0030566 0x94c12e800b0202 0x35c400786d90512) (w 0x38c00786e100c2 0xdc01480310006 0xc014841b0022 0x534038800a8047)) (q (w 0x44007802306ba 0x84043851a8053 0x7741da8ec9145e 0x230c49f883e8043) (w 0x289c4548c71116e 0x173c513803b10d2 0x22bc1f785f30252 0x2144156836501c6))) (q (q (w 0xc413e81c88063 0x36c0a680290042 0x6d437086d906ba 0x8cc24781fd0006) (w 0x86008800f0046 0x170435c84e311f9 0xe419f821310be 0x1b8436c82df06ce)) (q (w 0x123c34a81fd0006 0xa611980b101f6 0xa41f786b1175d 0xc00780230042) (w 0x39417940218022 0x1a5401088b11732 0x443708023019a 0x92c00786df001e)))) (q (q (q (w 0x3c62001c1250006 0x224447288ed0ea2 0xc041868514801f 0x2172008c5630e96) (w 0x824010c0031bba 0x214424a86ae8047 0xc0988869114e 0x247453f80108053)) (q (w 0x39bc54388811636 0x1c14f85af0006 0xa409782cd151e 0x11442e40118046) (w 0x8e1048177046a 0x4bc1668a8f02c1 0xcc02a40238046 0x6140af8dfe8063))) (q (q (w 0x2411a824f0062 0x1b7409782cd0156 0x2d043e180230052 0x2610480030022) (w 0xc2d78b9710b9 0x42c0458a428023 0x5046f183bf0636 0x4c0368a1904fe)) (q (w 0x279c0e189690d06 0x22cc44088b5114e 0x272428b87f31156 0x10dc4578a1f0f6a) (w 0x94009c86910ba 0x3a40dc81e70022 0x22aa008c2090006 0x22b4457800f13f2))))) (q (q (q (q (w 0xc0088a1f0f6a 0x5d2004c0090412 0xe7c51e400f8146 0x17440e185bd0c96) (w 0x1f4445588b31102 0x22bc50f87b50a2e 0x4642e86090c22 0x62007c00f0885)) (q (w 0x3c13186090c22 0x21a42fa88ab1102 0x145c3e88bbd0dfa 0x2400185af0022) (w 0x220425e88ac8013 0x287c3da88ab1166 0x940018009115e 0x7e2008c6d90013))) (q (q (w 0xa8c18083170632 0x1ee4140827f0362 0x660e185630e96 0x6410482390275) (w 0xf8449d8eab0e66 0x2e5c62c88a7170a 0x3c4128d5b00da 0x17d42d788ab0f22)) (q (w 0x220400ccbbd0dfa 0x1e2414c402390d2 0x291437a87930546 0x43c05280d30216) (w 0x1b5c2e985d5042a 0x1d6c37c81c313f2 0x1ed445588b5115a 0x1f0c4408029943e)))) (q (q (q (w 0x8c4348b410fc2 0x240018011115e 0x1a143564009804a 0x2940698a450546) (w 0x176436b82a7021e 0x2204456875b0386 0x1ed443488ab1166 0x462b187e3143e)) (q (w 0x3a011c6db0011 0x22a2007cbbd0dfa 0x5c437188a703d6 0x288c376800a8063) (w 0x29fc412809103e6 0xcc01883048067 0x3c0338c031bba 0x158c3a581c30bea))) (q (q (w 0x16bc0048d5b0006 0x17d40078023116a 0x220443488ab0006 0xa8c18d83008063) (w 0x1bcc0df81b08067 0x34c10a820d0b46 0x110c4f3800f014a 0xcc3f18a1f0f6a)) (q (w 0xde2b1874b0386 0x1ef43c18c9d092d 0x12c41e485df0f76 0xbfc26786a5101e) (w 0x145c3f981bd05f6 0x1a9201cc0d30d06 0x9bc522831d03e2 0xce01c803304da))))))) (q (q (q (q (q (q (w 0x209448f84790095 0x70c01b80671ab6 0x21a400188ab1166 0x1b0420f8a72806f) (w 0x29c15882d50e7a 0x71400b86d68077 0x110c0ba808d0076 0x19b44018bbd0dfa)) (q (w 0x1ed40b385630fc6 0xee28b87f3143e 0x221c16a8e130e79 0x1b437182b10dea) (w 0x59c053803b00e6 0x223c5f7888b0cda 0x21940b4889107d2 0x1ed43f180371112))) (q (q (w 0x145c50f85630fe6 0x8c00480030062 0xc624787008047 0x9400486df0045) (w 0x2c6c0488a7e8013 0x31442e800b0602 0x92410480ef053e 0x1d2c00485af06ba)) (q (w 0x22ac00181c30ac6 0xa0445740238db2 0x4a020c1bd0f72 0xd7410480030042) (w 0x6445740138012 0xd7410480410026 0x21a400180090046 0xf0408540139102)))) (q (q (q (w 0x1aec36c80108033 0x1f8c3e280288023 0x444578a1f0ac6 0xc009888110d2) (w 0x4e0e187b88023 0x8e50f89c904d5 0x4ea014c6df0021 0x3a5a01fc03f1aba)) (q (w 0x229c11e81731276 0x356c3418ddd0d82 0x272428b88031166 0x1cc2b1874b143e) (w 0x17d445a800f00da 0x18441f080030026 0x4c10486090c1e 0x54445440138006))) (q (q (w 0x22cc01088a70dc6 0x4c13188b50c86 0x2416880110052 0x17d4455800f0b5e) (w 0x4436d88690006 0x1b7c01b40099102 0x9444080090022 0x24461981f28013)) (q (w 0x46412883d18b2 0x162c067867914aa 0xc07d8bbd0dfa 0x3ec2d781751ab6) (w 0xc5de86fd0012 0x1b5a009c88110d2 0x1ed44568f190032 0x1b445581c3143e))))) (q (q (q (q (w 0x3ec2c5897102ea 0x21a400186a70e3e 0x2644080130012 0x74009c0791149) (w 0x6600185b10012 0x209423c8a2f0641 0x4c2d8800300ce 0x6600480030032)) (q (w 0xf842968527114d 0x240c245884f0056 0x229445786dd1152 0x2ef43bf85170f3a) (w 0x1a9c38f817501f6 0x6436d85b1003a 0x183200cc8690012 0xa2a00ec40501de))) (q (q (w 0xa8c378402195b2 0xa6140827f1d52 0x193c338849108a9 0x8c136836905fe) (w 0x1eac39985a50052 0x180c64e8ea10dea 0x3ec41e8021114e 0x1c7c06880d30fc6)) (q (w 0x25c424387d113aa 0x145c35384430ac6 0x21a42fa85b30006 0x22cc36d88af114a) (w 0x21a400980090032 0x2200cc6d90006 0x66440801912a6 0x149c68880ef1781)))) (q (q (q (w 0x4ac1fc827b0016 0x3ec2808baf0516 0x22940678971107a 0x91a011c0030886) (w 0x22a2011c0230dc2 0xfe454a8c3700fa 0x22bc41e828b072e 0x5d407d88b5114a)) (q (w 0x1a9c221871f019e 0xc2014c0090032 0x13ec3d584db0b4a 0x229c1238683193a) (w 0x5d445a88b3107a 0x110c38f80cf01a6 0x17d42d980290d4e 0x21a400480190046))) (q (q (w 0x9bc11d803e8047 0x34c01c89d504da 0x25c41bf86a7013a 0xc45988b5114a) (w 0x1b7c32185f50b66 0x21a400480190046 0x8c00980028047 0x116c4ab402390d2)) (q (w 0x140426f839f0756 0x33c00188af107a 0xc6ad88a50886 0x5941f6812c8053) (w 0x50c42881a30057 0x29445e983650a5a 0x22b4457883d1a0a 0x1f4445a80fb1166)))))) (q (q (q (q (q (w 0x110c06785171006 0xc5de86fd02ea 0x640148013114a 0xca014c0030046) (w 0x1d3c45988ad0d06 0x1a9c4ea85170fe6 0x16cc45a80d301a2 0xc0ba86df0c86)) (q (w 0x4c5de86fd0886 0xc00c80090052 0x244a988690046 0x14b40ce40099102) (w 0x2ebc0c5800b0916 0x4e40684a708b6 0x141c07e83bb074d 0x3ec1bd802110a2))) (q (q (w 0x25dc484801707c2 0x4c27183911406 0xc22d880d0936 0x7d2009c6d90b66) (w 0xdcc0ef8baf059e 0x1e4009401982d6 0x22bc45288a90006 0x1dfc4e288a68027)) (q (w 0x6b442787a70dfa 0x22a4452845b177a 0x4e45780130012 0x3442010c45b00d1) (w 0x3bc00e812d04b6 0x55200ec19d0202 0xc213800b020a 0x2400986e5003a)))) (q (q (q (w 0x6e2009c013048e 0x4dc10881d501d2 0x200ec30f062a 0xa7c00c866d0b42) (w 0x158c07d87e3003a 0x229445981ad0d06 0x4c37086dd116a 0x22a2009c8690012)) (q (w 0xc45788a50042 0x3da011c6dd0033 0xc4c41e83cd0352 0x378c271831701b2) (w 0xdfc3418153124a 0x22d44528d5b1166 0x145c3f988ab115e 0x2400c86e10046))) (q (q (w 0x4e43480130006 0xaa014c6e10031 0x14b40a18851034e 0x22d45288bd306ca) (w 0x145c07d88030046 0x22b4459897102a6 0x4c00188a51ab6 0x1c02009c0290032)) (q (w 0x4c45740198076 0x8e36f801390d2 0xa7c3e9848f19c5 0x1f8c07d88a7003a) (w 0x22d42b1897102a2 0x1b6c2fa88a91166 0x144200ec0030c86 0x2184014c3e70a66))))) (q (q (q (q (w 0x9ba015c8b5114e 0x5452984410bf2 0xd437a8111002e 0xac28483110016) (w 0x200c5de877f175a 0x2fcc4b8809d0a2e 0x22b403c86a713aa 0x2a43418711116a)) (q (w 0x16c445488b3116a 0x8c00e8bbd1356 0xc00480130db6 0x203a00ac0130dc6) (w 0x229200bc09f0142 0x13ac06a4015802a 0x2a418b870b0abe 0x13b4454800d0486))) (q (q (w 0x16bc17a83410dc6 0x2fcc4598683002e 0x365de89ab114a 0x3445686f90031) (w 0x22ac45987430d06 0x4c00482f51ab6 0x21a401180150006 0x4e149800a801b)) (q (w 0x32000c5af0002 0x1b6436f80010566 0x240068c930006 0x13e402488a88003) (w 0x143c45340159926 0x3ec2b38359053e 0x200c5de86fd02ea 0x1f0c2b187e30a2e)))) (q (q (q (w 0xad454640179682 0x5c1338263123e 0x22ac37c83e113f2 0xc4578015030e) (w 0x1f0c28b87d11926 0x1b7c45688b51682 0x1b64004800d0002 0x564a9800c8003)) (q (w 0xa00cc4030579 0x4e2d780190026 0x126c56f8c2d172d 0x4c55f8c350d12) (w 0x99c00b40138b5e 0x1b7445a80e7003e 0x22bc37c88a9099a 0x1fe445988ad1156))) (q (q (w 0x56c5a087c30ac6 0x400a80130006 0x22200bc009001a 0x22bc26687d70376) (w 0x138c45988ad1156 0x1fe40098017186a 0x2400680150ac6 0x264445340138002)) (q (w 0x22cc45a88a902a2 0x1b6c37185f50c86 0x22cc65888b4802b 0x30e461484e30b9e) (w 0x1fcc00a85b10db6 0x3400980010a2e 0xa4c0228106802b 0x5c34484e6802f)))))))) (q (q (q (q (q (q (w 0x400a80130006 0x944348009001a 0x229406588a88003 0x60c0004009915e) (w 0x2ef44d58008801b 0x2434481908013 0x40068115022e 0x4e1ab80008013)) (q (w 0x22d2004c0250011 0x22a445988a702a2 0x45432186df0db6 0x17d40008009001a) (w 0x229c2cd88ac8013 0x2ef43ca88a9114a 0x2407d8115022e 0x4a004c001001a))) (q (q (w 0x9400480139926 0x2200ac6dd0013 0x260c00440178dc2 0x12442ed40198002) (w 0x5f43db83710ca2 0x60418488d908be 0x22d44598825115e 0x214421988a5114e)) (q (w 0x1b8c08b811501f6 0xc00c8017002a 0x4c000800d0012 0x5d407d833a8003) (w 0x7dc00180790002 0x1435340098002 0x6ba006c0cf000b 0x4e00085ab04ca)))) (q (q (q (w 0x21a400ac0df0011 0x6600081ae802f 0xe7c27188f9114d 0xc4f4815d18ea) (w 0x2bf41bf401d8002 0x21a401280031102 0x1e4773801c803f 0x1df400081f70006)) (q (w 0x2438b879d0e36 0x5200ec8a9115a 0x56434801f004a 0x33a200fc001008d) (w 0xbc3d34023822a 0x166401281b3022a 0xae36f80010db2 0x94452884f115d))) (q (q (w 0x20f445488b309d6 0x111408a802e8063 0x1b6c012800110c2 0xac45984eb0062) (w 0xae454883d002a 0x260c035402f8dc2 0xf3c45581c30ba2 0x22bc00080030046)) (q (w 0xac44088a5002a 0xac371802f1166 0x1f444c18d04805f 0xc36e88b50a2e) (w 0xac4528015115a 0xbe01586e3005e 0xc600081150675 0x74c78185d71add))))) (q (q (q (q (w 0xd5c0cb830f000e 0x1aa003c14906aa 0xc0cb89830376 0xf3c45585d1114a) (w 0x437188af0062 0x1b8400386e11166 0x54000802f0056 0x410d81aa800f)) (q (w 0xec414288a8802b 0xae0038c3909c6 0x20f4440800d1155 0x10dc0fb800310d2) (w 0x3aa006c001000e 0x7aa017c3ff0382 0x302c55d40318146 0x1c61c83b10056))) (q (q (w 0x1a006c025001a 0x8c006402b92a6 0x67c45440338002 0x220434f80030dc2) (w 0xd6000843703ee 0x2184299819911d1 0x145c40187d10002 0x22d44568613114e)) (q (w 0xcc36c8034806f 0xce00386df0056 0x220453f82cb115d 0x4003843703ee) (w 0xac45580331166 0x32400540358006 0xa7c64982c90322 0x70c353874f0602)))) (q (q (q (w 0x421b81f71102 0x13ac6f340398006 0x22ac01c803500b6 0xc41e88811166) (w 0xac0198a7f001a 0x4003843703ee 0x24540b64007804a 0xae022802e801b)) (q (w 0x1600080050005 0x2b5400d821901f1 0x6e00085ab094a 0xbe0008b2b000d) (w 0x2d8a019c00115ad 0x1294019891d0aaa 0xbc37280070002 0x9f46ad8848805f))) (q (q (w 0x1a740da85f10cc6 0x4645b1867d11fe 0x1bc48e80fb0412 0x2e2467483c70ede) (w 0x1294676800b09b6 0x1b7c36d80070002 0xbc00d8003046e 0x2e000802b10d2)) (q (w 0x11442338c3b0021 0x22bc45a88a711d2 0x1c06b88a90366 0xa008c6d90016) (w 0x297443488a50042 0x16ac00188a9115e 0x70c029401b8002 0xc00088ab0bea)))))) (q (q (q (q (q (w 0x220445488b30d76 0x12008c0110036 0x22ac45388b50062 0xae00188811152) (w 0x6c457801110d2 0x1a008c00b0bea 0x6e000814919e6 0x1c00084c9035d)) (q (w 0xbe000801106be 0x44017801b0dc9 0x3a00dc6db0023 0x3e44088ab1ab6) (w 0x6c00585f50055 0x112200dc869003e 0x3a415f83771dd2 0x6419583270372))) (q (q (w 0x4c36f800b000e 0x6c00880010db6 0x1c0008b048017 0x17d400740118016) (w 0x2c0008011079e 0x2c00081390006 0x3e0008c528017 0x9400b800b10d1)) (q (w 0x356c01688a48017 0x9cc00180010b32 0x4645486df000e 0x16b400086911a7d) (w 0x12e416940138016 0x1fc44fd83c308c2 0x22d41f288190e7e 0x1a7c00088af0026)))) (q (q (q (w 0x1b7c428800b115a 0x4c0898ce88027 0x4600088a90022 0x75a009c8210005) (w 0x16646ad88a50316 0xc003850104e6 0x22a445388b50a66 0x5e36f86d90022)) (q (w 0x22a445780371155 0x4400b869f0db2 0x4643486df0016 0x22a401089531149) (w 0xdfa00bc003115e 0x1e746ad88a5001a 0x1b6c00b400d8a2e 0x356c4338ce8802f))) (q (q (w 0xc5de86fd0002 0x30e40f7891c8033 0x6600380010032 0x22a4459800d114d) (w 0x6400880030037 0x8643088a8803f 0x5c00c8261003d 0x4c5b240179102)) (q (w 0x2b02009c001094a 0x22a400988a5008a 0x41a38001094a 0x20400b800b0b5a) (w 0x5c00585ad0002 0x13941ca40138022 0x104425d81451432 0x34c36d84f5115e))))) (q (q (q (q (w 0x158c00284370ff2 0x22ac45381c3001a 0x1c00088a91166 0x4c00880170006) (w 0x2782006c8810d76 0x7ac208810d1d42 0x1427284e909ea 0x22ac45380210036)) (q (w 0x445488b3116a 0x4400b8003000e 0x21a44408013001a 0x7dc21b801c800b) (w 0x3600580050002 0x40a48c19032d 0x229c01489a68023 0x22d400888a9115a))) (q (q (w 0x1e438b879d001a 0x140fb800b0012 0x9443480030002 0x12004c6dd000b) (w 0x9c00a400d8dc2 0x1c27d8baf001e 0x694663400f800a 0x356c04c803d18ea)) (q (w 0x427d8c39114a 0x1df44538005000e 0xc00588ad143e 0x2692004c00f0012) (w 0x70c644839f1432 0xc44088ab1166 0x342b187f9000e 0x35a2001c0050012)))) (q (q (w 0x1b8400485ad0dba 0x2c00280030292 0x2c7400340038002 0x56445440058006) (w 0x24011872c8013 0x400180051152 0x6001800719b2 0x40018c9306ad)) (w 0x2e1c0034001804a 0x30002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h71 h75 h95 h96 h107 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2567365 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1009 82),Z1893,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z392,(R (R Z4035 u32 32) u96 96),Z392,Z392⟩,Z1189,Z2056,Z2965⟩,⟨Z621,(R Z1363 u59 59),(R u107 Z2259 107),Z3341⟩,⟨(R (R (R (R Z775 u71 71) u75 75) u95 95) u111 111),Z1546,Z2448,Z3688⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),Z3901,(R (R Z139 u71 71) u75 75),(R (R Z139 u71 71) u75 75)⟩,Z1052,(R u98 Z1932 98),(R Z2776 u50 50)⟩,⟨⟨(R u1 Z421 1),Z4063,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1236,Z2096,Z3085⟩,⟨Z653,Z1410,(R (R Z2323 u111 111) u125 125),Z3488⟩,⟨Z812,Z1752,Z2488,Z3760⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3930,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1083 18),(R Z1982 u55 55),(R Z2805 u114 114)⟩,⟨⟨Z497,Z4112,Z497,Z497⟩,Z1271,(R u98 Z2145 98),(R (R Z3199 u61 61) u64 64)⟩,⟨Z675,Z1452,Z2344,Z3547⟩,⟨Z934,(R u34 Z1802 34),Z2624,Z3801⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3959,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1129,Z2025,(R u128 Z2905 128)⟩,⟨⟨Z604,Z4155,Z604,Z604⟩,(R u82 Z1319 82),(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z719,(R (R Z1497 u95 95) u125 125),Z2374,Z3620⟩,⟨(R Z964 u81 81),Z1852,(R Z2671 u50 50),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,(R Z1900 u97 97),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z399,Z4044,Z399,Z399⟩,Z1211,Z2061,Z2978⟩,⟨Z631,Z1369,Z2276,Z3424⟩,⟨Z779,(R u63 Z1568 63),(R Z2458 u64 64),Z3706⟩⟩,⟨⟨⟨Z176,Z3908,Z176,Z176⟩,Z1059,(R u98 Z1942 98),Z2782⟩,⟨⟨(R u65 Z437 65),(R (R Z4070 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1247,(R u107 Z2106 107),(R (R Z3096 u59 59) u64 64)⟩,⟨Z658,Z1424,(R Z2327 u125 125),Z3495⟩,⟨Z821,(R u107 Z1777 107),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3765⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3936,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1100,(R (R Z2006 u71 71) u111 111),Z2878⟩,⟨⟨(R Z511 u66 66),Z4128,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1280,(R u98 Z2154 98),(R u128 Z3215 128)⟩,⟨Z694,Z1464,Z2356,Z3572⟩,⟨(R Z940 u17 17),(R u34 Z1813 34),(R (R Z2642 u119 119) u123 123),Z3813⟩⟩,⟨⟨⟨Z309,(R (R Z3966 u32 32) u96 96),Z309,Z309⟩,(R Z1151 u55 55),Z2039,Z2932⟩,⟨⟨Z609,Z4159,Z609,Z609⟩,(R u82 Z1328 82),Z2240,Z3318⟩,⟨Z723,Z1507,Z2378,Z3639⟩,⟨(R u18 Z971 18),Z1867,Z2681,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1037,Z1905,Z2753⟩,⟨⟨(R Z403 u71 71),Z4049,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1218,Z2070,Z2992⟩,⟨Z643,(R (R Z1391 u75 75) u123 123),(R Z2297 u61 61),Z3449⟩,⟨Z786,(R u63 Z1573 63),(R u128 Z2473 128),Z3737⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3914,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1069,(R u98 Z1949 98),Z2789⟩,⟨⟨(R u65 Z450 65),(R (R Z4076 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1256 u17 17),(R u34 Z2119 34),(R u128 Z3114 128)⟩,⟨Z664,Z1436,Z2331,Z3517⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u107 Z1789 107),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3786⟩⟩,⟨⟨⟨(R Z244 u71 71),(R (R Z3946 u32 32) u96 96),(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1109 82),Z2011,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z524,Z4135,Z524,Z524⟩,Z1288,(R u98 Z2161 98),Z3222⟩,⟨Z706,(R Z1473 u61 61),Z2361,Z3582⟩,⟨Z950,(R u98 Z1829 98),Z2652,Z3826⟩⟩,⟨⟨⟨Z316,Z3975,Z316,Z316⟩,Z1156,Z2043,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z613 u75 75),Z4163,(R Z613 u75 75),(R Z613 u75 75)⟩,(R u82 Z1334 82),(R u107 Z2250 107),Z3323⟩,⟨Z735,Z1519,(R u63 Z2385 63),Z3651⟩,⟨(R u18 Z983 18),(R Z1877 u33 33),(R Z2697 u114 114),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1044 u17 17),(R u34 Z1916 34),Z2761⟩,⟨⟨(R u1 Z408 1),Z4056,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1232 u96 96),(R (R Z2088 u33 33) u43 43),Z2998⟩,⟨Z648,Z1397,Z2307,Z3462⟩,⟨Z805,(R u98 Z1736 98),Z2479,Z3749⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3919,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1076,Z1959,(R Z2800 u114 114)⟩,⟨⟨Z486,Z4105,Z486,Z486⟩,Z1264,(R u34 Z2131 34),(R Z3121 u123 123)⟩,⟨Z668,(R Z1443 u96 96),Z2339,Z3536⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1795 u97 97),(R (R Z2615 u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨Z287,Z3955,Z287,Z287⟩,(R u82 Z1119 82),Z2017,Z2901⟩,⟨⟨Z575,Z4139,Z575,Z575⟩,(R u18 Z1299 18),(R (R u107 (R Z2218 u75 75) 107) u111 111),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z715,Z1490,Z2365,Z3594⟩,⟨Z960,(R u98 Z1839 98),Z2656,Z3830⟩⟩,⟨⟨⟨Z320,Z3980,Z320,Z320⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2047,(R (R Z2959 u123 123) u125 125)⟩,⟨Z617,Z1344,(R u107 Z2255 107),Z3333⟩,⟨Z750,Z1534,(R u63 Z2398 63),Z3682⟩,⟨(R u82 Z999 82),Z1886,Z2710,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3873,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1010 82),Z1894,Z2736⟩,⟨⟨Z395,Z4038,Z395,Z395⟩,Z1192,Z2057,Z2966⟩,⟨Z622,(R Z1364 u59 59),Z2262,Z3382⟩,⟨(R (R (R (R Z776 u71 71) u75 75) u95 95) u111 111),(R Z1548 u96 96),Z2450,Z3697⟩⟩,⟨⟨⟨Z172,Z3902,Z172,Z172⟩,Z1053,(R u98 Z1936 98),(R Z2778 u50 50)⟩,⟨⟨(R u1 Z423 1),Z4064,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1239,Z2100,(R (R Z3092 u59 59) u64 64)⟩,⟨Z654,Z1414,(R Z2324 u111 111),Z3489⟩,⟨Z814,Z1765,Z2499,Z3762⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3931,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1087 18),(R Z1983 u55 55),Z2859⟩,⟨⟨Z498,Z4113,Z498,Z498⟩,Z1273,(R u98 Z2148 98),(R (R Z3200 u61 61) u64 64)⟩,⟨Z681,Z1453,Z2345,Z3553⟩,⟨Z935,(R u34 Z1810 34),Z2630,Z3803⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3960,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1132,Z2026,(R Z2908 u119 119)⟩,⟨⟨Z606,Z4156,Z606,Z606⟩,(R u82 Z1322 82),Z2223,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z720,(R (R Z1499 u95 95) u125 125),Z2375,Z3632⟩,⟨(R Z966 u81 81),Z1854,(R Z2673 u50 50),Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3877,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1025,(R Z1901 u97 97),(R Z2749 u119 119)⟩,⟨⟨(R Z400 u71 71),Z4045,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1212,Z2062,(R Z2989 u50 50)⟩,⟨Z632,(R (R Z1388 u75 75) u95 95),Z2283,Z3430⟩,⟨Z781,(R u63 Z1569 63),(R Z2459 u64 64),Z3726⟩⟩,⟨⟨⟨Z184,Z3909,Z184,Z184⟩,Z1063,(R u98 Z1943 98),Z2783⟩,⟨⟨(R u65 Z440 65),(R (R Z4073 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1248,Z2109,(R u128 Z3109 128)⟩,⟨Z659,Z1428,(R (R Z2328 u111 111) u125 125),Z3496⟩,⟨(R Z826 u96 96),Z1779,Z2525,Z3773⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3939,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z513,Z4129,Z513,Z513⟩,(R Z1282 u81 81),(R u98 Z2157 98),(R u128 Z3216 128)⟩,⟨Z695,(R Z1469 u61 61),Z2357,Z3575⟩,⟨(R Z941 u17 17),(R u98 Z1826 98),(R (R Z2645 u119 119) u123 123),Z3816⟩⟩,⟨⟨⟨Z310,Z3969,Z310,Z310⟩,(R Z1153 u55 55),Z2040,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z610,Z4160,Z610,Z610⟩,(R u82 Z1329 82),Z2242,Z3319⟩,⟨Z724,Z1508,Z2379,Z3641⟩,⟨(R u18 Z972 18),Z1868,Z2682,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3883,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1038,(R u34 Z1906 34),Z2755⟩,⟨⟨(R Z404 u71 71),(R (R Z4050 u32 32) u96 96),(R Z404 u71 71),(R Z404 u71 71)⟩,Z1224,Z2074,Z2994⟩,⟨Z645,(R (R (R Z1392 u75 75) u95 95) u123 123),(R Z2299 u61 61),Z3451⟩,⟨Z792,(R u34 Z1719 34),(R u128 Z2475 128),Z3738⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3916,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1070 u81 81),(R u98 Z1950 98),Z2793⟩,⟨⟨(R u65 Z452 65),(R (R Z4077 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1259 u17 17),(R u34 Z2122 34),(R u128 Z3115 128)⟩,⟨Z665,Z1440,Z2332,Z3524⟩,⟨(R u82 Z906 82),(R u107 Z1790 107),Z2594,Z3787⟩⟩,⟨⟨⟨Z275,Z3949,Z275,Z275⟩,(R u82 Z1113 82),Z2013,(R u128 Z2896 128)⟩,⟨⟨Z529,Z4136,Z529,Z529⟩,(R u18 Z1290 18),Z2166,(R Z3228 u125 125)⟩,⟨Z707,Z1478,Z2362,Z3589⟩,⟨Z951,(R u98 Z1836 98),Z2653,Z3827⟩⟩,⟨⟨⟨Z317,Z3976,Z317,Z317⟩,(R (R Z1176 u71 71) u95 95),Z2044,Z2946⟩,⟨⟨(R Z614 u75 75),Z4164,(R Z614 u75 75),(R Z614 u75 75)⟩,Z1337,(R u107 Z2252 107),Z3325⟩,⟨Z747,Z1520,(R u63 Z2390 63),Z3661⟩,⟨(R u18 Z985 18),Z1880,(R Z2699 u114 114),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3895,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1046 u17 17),(R u34 Z1917 34),Z2762⟩,⟨⟨(R u1 Z411 1),Z4059,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1233 u96 96),(R u107 Z2091 107),(R Z3015 u114 114)⟩,⟨Z650,Z1398,Z2309,Z3464⟩,⟨Z807,(R u98 Z1739 98),(R u128 Z2480 128),Z3756⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3924,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1077 18),Z1962,(R Z2801 u114 114)⟩,⟨⟨Z488,Z4108,Z488,Z488⟩,Z1265,(R u34 Z2134 34),Z3177⟩,⟨Z669,(R Z1445 u96 96),Z2341,Z3540⟩,⟨Z917,Z1799,(R (R Z2616 u55 55) u59 59),Z3793⟩⟩,⟨⟨⟨Z288,Z3956,Z288,Z288⟩,(R u82 Z1120 82),Z2019,(R u128 Z2902 128)⟩,⟨⟨Z584,Z4140,Z584,Z584⟩,(R u18 Z1303 18),(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z716,(R Z1494 u95 95),Z2368,Z3595⟩,⟨Z961,(R u98 Z1840 98),Z2664,Z3831⟩⟩,⟨⟨⟨Z323,(R (R Z4019 u32 32) u96 96),Z323,Z323⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2052,(R (R Z2960 u123 123) u125 125)⟩,⟨Z618,Z1349,(R u107 Z2256 107),Z3335⟩,⟨(R (R (R Z772 u71 71) u75 75) u111 111),Z1535,(R u63 Z2402 63),Z3683⟩,⟨(R u82 Z1000 82),Z1887,(R (R Z2721 u55 55) u61 61),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1011 82),Z1898,Z2745⟩,⟨⟨Z396,Z4040,Z396,Z396⟩,Z1201,Z2058,Z2969⟩,⟨Z628,(R Z1366 u59 59),Z2267,Z3385⟩,⟨Z777,(R Z1552 u96 96),Z2453,Z3703⟩⟩,⟨⟨⟨Z173,(R (R Z3903 u32 32) u96 96),Z173,Z173⟩,Z1057,(R u98 Z1937 98),(R Z2779 u50 50)⟩,⟨⟨(R u1 Z424 1),(R (R Z4067 u32 32) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1242,(R u107 Z2102 107),(R (R Z3093 u59 59) u64 64)⟩,⟨Z656,(R Z1415 u32 32),(R (R Z2325 u111 111) u125 125),Z3491⟩,⟨Z816,(R (R Z1768 u33 33) u43 43),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3763⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3934,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1089 18),(R Z1984 u55 55),Z2871⟩,⟨⟨(R Z509 u66 66),Z4124,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1274,(R u98 Z2151 98),(R (R Z3201 u61 61) u64 64)⟩,⟨Z687,Z1455,Z2351,Z3559⟩,⟨Z936,(R u34 Z1811 34),Z2636,Z3806⟩⟩,⟨⟨⟨Z302,Z3964,Z302,Z302⟩,Z1135,Z2028,Z2912⟩,⟨⟨Z607,Z4157,Z607,Z607⟩,(R u82 Z1323 82),Z2235,(R u128 (R Z3316 u96 96) 128)⟩,⟨Z721,Z1500,Z2376,Z3633⟩,⟨(R Z967 u81 81),Z1860,Z2679,Z3839⟩⟩⟩,⟨⟨⟨⟨Z88,Z3880,Z88,Z88⟩,Z1027,(R Z1903 u97 97),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z401 u71 71),Z4046,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1214,Z2063,(R Z2990 u50 50)⟩,⟨Z633,(R (R Z1389 u95 95) u123 123),Z2285,Z3439⟩,⟨Z782,(R u63 Z1571 63),(R Z2460 u64 64),Z3733⟩⟩,⟨⟨⟨Z185,Z3912,Z185,Z185⟩,Z1064,(R u98 Z1944 98),Z2787⟩,⟨⟨(R u65 Z441 65),(R (R Z4074 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1251,(R Z2115 u97 97),(R u128 Z3110 128)⟩,⟨Z660,Z1429,Z2329,Z3500⟩,⟨(R Z827 u96 96),(R u107 Z1780 107),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3774⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3940,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z517,Z4131,Z517,Z517⟩,(R Z1285 u81 81),(R u98 Z2158 98),(R u128 Z3217 128)⟩,⟨Z701,(R Z1470 u61 61),Z2358,Z3578⟩,⟨Z948,(R u98 Z1827 98),(R (R Z2646 u119 119) u123 123),Z3817⟩⟩,⟨⟨⟨Z314,Z3971,Z314,Z314⟩,(R Z1154 u55 55),Z2041,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z611,Z4161,Z611,Z611⟩,(R u82 Z1331 82),Z2243,Z3320⟩,⟨Z726,Z1509,Z2380,Z3642⟩,⟨(R u18 Z974 18),Z1872,Z2692,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3884,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1039,(R u34 Z1910 34),Z2756⟩,⟨⟨Z405,Z4053,Z405,Z405⟩,Z1227,Z2083,Z2995⟩,⟨Z646,(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2300 u61 61),Z3456⟩,⟨Z795,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u128 Z2477 128),Z3739⟩⟩,⟨⟨⟨Z194,Z3917,Z194,Z194⟩,(R Z1072 u81 81),Z1955,Z2794⟩,⟨⟨(R Z455 u75 75),(R (R Z4078 u32 32) u96 96),(R Z455 u75 75),(R Z455 u75 75)⟩,(R Z1260 u17 17),(R u34 Z2125 34),(R u128 Z3116 128)⟩,⟨Z666,(R Z1441 u96 96),Z2333,Z3525⟩,⟨(R u82 Z907 82),Z1791,Z2598,Z3789⟩⟩,⟨⟨⟨Z277,Z3951,Z277,Z277⟩,(R u82 Z1114 82),Z2014,(R u128 Z2899 128)⟩,⟨⟨(R Z536 u43 43),Z4137,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u18 Z1293 18),(R u107 Z2198 107),(R u63 Z3246 63)⟩,⟨Z709,Z1479,Z2363,Z3591⟩,⟨Z952,(R u98 Z1837 98),Z2654,Z3828⟩⟩,⟨⟨⟨Z318,Z3977,Z318,Z318⟩,(R (R Z1177 u95 95) u119 119),Z2045,Z2948⟩,⟨⟨(R Z615 u75 75),Z4165,(R Z615 u75 75),(R Z615 u75 75)⟩,Z1341,(R u107 Z2253 107),Z3327⟩,⟨Z748,Z1532,(R u63 Z2392 63),Z3670⟩,⟨(R u82 Z997 82),Z1881,Z2700,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3896,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1048 u17 17),(R u34 Z1918 34),Z2767⟩,⟨⟨(R u1 Z417 1),Z4060,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1234 u96 96),(R u107 Z2093 107),(R Z3017 u114 114)⟩,⟨Z651,Z1403,Z2311,Z3465⟩,⟨Z808,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 Z2481 128),Z3758⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z3925 u32 32) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1081 18),Z1971,(R Z2802 u114 114)⟩,⟨⟨Z489,Z4109,Z489,Z489⟩,Z1267,(R u34 Z2135 34),Z3194⟩,⟨Z670,(R Z1446 u96 96),Z2342,Z3542⟩,⟨Z922,(R u34 Z1800 34),(R (R Z2619 u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3957,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1121 82),Z2020,(R u128 Z2903 128)⟩,⟨⟨Z588,Z4153,Z588,Z588⟩,(R u18 Z1306 18),(R (R u107 (R Z2220 u75 75) 107) u123 123),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z717,(R (R Z1495 u95 95) u125 125),Z2370,Z3596⟩,⟨Z962,(R u98 Z1841 98),Z2665,Z3832⟩⟩,⟨⟨⟨Z357,Z4033,Z357,Z357⟩,Z1182,Z2053,(R (R Z2961 u123 123) u125 125)⟩,⟨Z619,Z1352,(R u107 Z2257 107),Z3337⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1536,Z2435,Z3684⟩,⟨(R u82 Z1007 82),Z1888,(R (R Z2722 u55 55) u61 61),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1012 82),(R Z1899 u97 97),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z398,Z4041,Z398,Z398⟩,(R Z1203 u32 32),Z2059,Z2977⟩,⟨Z630,(R Z1367 u59 59),Z2275,Z3412⟩,⟨Z778,(R u63 Z1566 63),(R Z2456 u64 64),Z3704⟩⟩,⟨⟨⟨Z174,Z3906,Z174,Z174⟩,Z1058,(R u98 Z1938 98),Z2781⟩,⟨⟨(R u1 Z426 1),(R (R Z4069 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1245,(R u107 Z2103 107),(R (R Z3094 u59 59) u64 64)⟩,⟨Z657,Z1423,(R (R Z2326 u111 111) u125 125),Z3493⟩,⟨Z818,(R (R Z1770 u33 33) u43 43),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3764⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3935,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1094 18),(R (R Z2005 u111 111) u119 119),Z2872⟩,⟨⟨(R Z510 u66 66),Z4127,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1277,(R u98 Z2152 98),(R u128 Z3214 128)⟩,⟨Z692,Z1458,Z2354,Z3560⟩,⟨Z937,(R u34 Z1812 34),(R (R Z2641 u119 119) u123 123),Z3810⟩⟩,⟨⟨⟨Z308,Z3965,Z308,Z308⟩,Z1141,Z2031,Z2922⟩,⟨⟨Z608,Z4158,Z608,Z608⟩,(R u82 Z1325 82),Z2239,Z3317⟩,⟨Z722,Z1506,Z2377,Z3635⟩,⟨Z970,Z1866,Z2680,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3881,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1032,(R Z1904 u97 97),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R Z402 u71 71),Z4048,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1215,Z2064,(R Z2991 u50 50)⟩,⟨Z634,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2294,Z3445⟩,⟨Z784,(R u63 Z1572 63),(R Z2461 u64 64),Z3735⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3913,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1065,(R u98 Z1948 98),Z2788⟩,⟨⟨(R u65 Z449 65),(R (R Z4075 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1254,Z2117,Z3113⟩,⟨Z663,Z1430,Z2330,Z3506⟩,⟨(R Z829 u96 96),(R u107 Z1781 107),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3784⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3945,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1108 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z518,Z4132,Z518,Z518⟩,(R Z1286 u81 81),(R u98 Z2160 98),(R u128 Z3219 128)⟩,⟨Z704,(R Z1471 u61 61),Z2359,Z3579⟩,⟨Z949,(R u98 Z1828 98),Z2647,Z3823⟩⟩,⟨⟨⟨Z315,Z3972,Z315,Z315⟩,(R Z1155 u55 55),Z2042,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z612 u75 75),Z4162,(R Z612 u75 75),(R Z612 u75 75)⟩,(R u82 Z1332 82),(R Z2247 u43 43),Z3321⟩,⟨Z729,Z1510,Z2381,Z3644⟩,⟨(R u18 Z981 18),(R Z1875 u33 33),(R Z2696 u114 114),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1043,(R u34 Z1911 34),Z2757⟩,⟨⟨Z406,Z4055,Z406,Z406⟩,(R Z1230 u96 96),(R (R Z2086 u33 33) u43 43),Z2997⟩,⟨Z647,Z1394,(R Z2302 u61 61),Z3460⟩,⟨Z804,(R u98 Z1735 98),(R u128 Z2478 128),Z3745⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3918,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1074 u81 81),Z1958,Z2795⟩,⟨⟨(R Z483 u2 2),Z4104,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1262,(R u34 Z2128 34),Z3117⟩,⟨Z667,(R Z1442 u96 96),Z2335,Z3531⟩,⟨(R u82 Z910 82),(R u107 Z1792 107),Z2604,Z3791⟩⟩,⟨⟨⟨Z282,Z3952,Z282,Z282⟩,(R u82 Z1115 82),Z2016,(R u128 Z2900 128)⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,(R u18 Z1297 18),(R (R (R u107 Z2217 107) u111 111) u123 123),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z713,Z1481,Z2364,Z3593⟩,⟨Z953,(R u98 Z1838 98),Z2655,Z3829⟩⟩,⟨⟨⟨Z319,Z3979,Z319,Z319⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2046,Z2958⟩,⟨⟨(R Z616 u75 75),Z4167,(R Z616 u75 75),(R Z616 u75 75)⟩,Z1343,(R u107 Z2254 107),Z3328⟩,⟨Z749,Z1533,(R u63 Z2396 63),Z3680⟩,⟨(R u82 Z998 82),Z1882,Z2706,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3897,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,(R u34 Z1922 34),Z2768⟩,⟨⟨(R u1 Z420 1),Z4061,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,(R u107 Z2094 107),Z3071⟩,⟨Z652,Z1404,Z2320,Z3467⟩,⟨Z810,Z1746,(R Z2483 u111 111),Z3759⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3928,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1082 18),(R Z1979 u55 55),(R Z2804 u114 114)⟩,⟨⟨Z495,Z4110,Z495,Z495⟩,Z1268,(R u34 Z2137 34),(R (R Z3198 u61 61) u64 64)⟩,⟨Z674,Z1447,Z2343,Z3543⟩,⟨Z926,(R u34 Z1801 34),(R (R Z2620 u55 55) u59 59),Z3800⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3958,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1126,Z2021,Z2904⟩,⟨⟨Z590,Z4154,Z590,Z590⟩,(R u82 Z1316 82),(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z718,(R (R Z1496 u95 95) u125 125),Z2371,Z3613⟩,⟨Z963,Z1850,(R Z2670 u50 50),Z3833⟩⟩,⟨⟨⟨Z363,Z4034,Z363,Z363⟩,Z1186,Z2055,(R (R Z2964 u123 123) u125 125)⟩,⟨Z620,Z1355,(R u107 Z2258 107),Z3339⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1545,Z2446,Z3686⟩,⟨(R u82 Z1008 82),Z1892,(R (R Z2724 u55 55) u61 61),Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
