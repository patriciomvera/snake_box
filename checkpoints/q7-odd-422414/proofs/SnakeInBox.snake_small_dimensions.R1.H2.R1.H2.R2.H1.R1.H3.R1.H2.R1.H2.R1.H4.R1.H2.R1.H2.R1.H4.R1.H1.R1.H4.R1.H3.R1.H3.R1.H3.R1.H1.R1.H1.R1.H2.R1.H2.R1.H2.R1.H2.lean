import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2451688 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12416524455) (lf 1761367) (lf 3350935)) (node (lf 10671497359) (lf 1396146124410372118) (lf 68725987057741) (lf 86871082516496)) (node (lf 31338296188951) (lf 12953559221) (lf 1049465172316979368) (lf 138550679928886)) (node (lf 53328528793625) (lf 14698504331) (lf 2056411) (lf 53328528793625))) (node (node (lf 4765048839) (lf 3288703019) (lf 66526963769431) (lf 3162451)) (node (lf 10134659219) (lf 66524816023593) (lf 16980353229) (lf 105563317338136)) (node (lf 50029859659787) (lf 12953551008) (lf 1135037413527748780) (lf 126456722931776)) (node (lf 123708011454623) (lf 8707854109071898132620) (lf 2056439) (lf 123708011454623))) (node (node (lf 1812062219) (lf 35737416605713) (lf 136903762043033) (lf 3490145)) (node (lf 1237015) (lf 136901614182553) (lf 123710025179345) (lf 119857371365406)) (node (lf 120409073901723) (lf 47834058006599) (lf 2007157) (lf 119861129461846)) (node (lf 1400995) (lf 62128917192721) (lf 3244303) (lf 1400995))) (node (node (lf 11610988683) (lf 4094107701) (lf 1558296054712647706) (lf 3539315)) (node (lf 118208171548823) (lf 1126003273486450842) (lf 1941733) (lf 14631067738)) (node (lf 1288047087694594062) (lf 14027399367) (lf 16577650871) (lf 138553498501216)) (node (lf 12282306727) (lf 119860996235410) (lf 3309863) (lf 12282306727)))) (node (node (node (lf 1204363) (lf 15637749897) (lf 1540278906820018198) (lf 3506497)) (node (lf 44533509398543) (lf 1107986675685277862) (lf 15101305051) (lf 105562780467216)) (node (lf 101715094462601) (lf 16980123837) (lf 15235375275) (lf 119859250413626)) (node (lf 35736342700049) (lf 7315497035) (lf 1711436585663037532) (lf 35736342700049))) (node (node (lf 10134610055) (lf 7315267629) (lf 66526426882073) (lf 3490135)) (node (lf 12013723795) (lf 136901614297269) (lf 15101321375) (lf 123155503644696)) (node (lf 10671579275) (lf 680003) (lf 7584194665) (lf 639043)) (node (lf 12953329809) (lf 5436465167) (lf 3162371) (lf 12953329809))) (node (node (lf 5033385995) (lf 62126769446929) (lf 136904298930377) (lf 3195235)) (node (lf 47832447000599) (lf 9150418326558640242840) (lf 1013431976714698912) (lf 10604118046)) (node (lf 14832378011) (lf 47834057990151) (lf 112434676557187076642734132) (lf 136353804124246)) (node (lf 10773348927599370633250) (lf 114912656949392) (lf 3359007) (lf 10773348927599370633250))) (node (node (lf 918828891648401546) (lf 16443154611) (lf 8191345281055680184474) (lf 3375481)) (node (lf 100615985488019) (lf 35738222026805) (lf 128108608643239) (lf 16643981347)) (node (lf 122606352326799) (lf 15638077641) (lf 1693419988130267192) (lf 16644874360)) (node (lf 127004935774343) (lf 7852466261) (lf 3178801) (lf 127004935774343)))) (node (node (node (lf 1105927) (lf 12550774955) (lf 8191327264458147414166) (lf 3227973)) (node (lf 720655664502898824) (lf 1515577) (lf 14832853197) (lf 15369109520)) (node (lf 7969714099905612644488) (lf 1581121) (lf 137454121730218) (lf 12483166266)) (node (lf 10805829785) (lf 15906480331) (lf 139104664527069) (lf 10805829785))) (node (node (lf 13355901063) (lf 12684992653) (lf 123709622509781) (lf 3440987)) (node (lf 14161436819) (lf 136901614297257) (lf 1008928926708973726) (lf 136349643374616)) (node (lf 14698111123) (lf 1679561) (lf 7584161841) (lf 14630469710)) (node (lf 123705863905425) (lf 12322785372643846045710) (lf 3293443) (lf 123705863905425))) (node (node (lf 10403045515) (lf 100617462112403) (lf 9150593986187843240136) (lf 3309929)) (node (lf 47830836371463) (lf 1414163272303001642) (lf 13060754226330580041762) (lf 12482723875)) (node (lf 14832279693) (lf 127008023044231) (lf 139104664330421) (lf 126458467762266)) (node (lf 1417385) (lf 5839151123) (lf 3522847) (lf 1417385))) (node (node (lf 43432789811215) (lf 12685058197) (lf 9224371956382669815962) (lf 3539321)) (node (lf 118208171532423) (lf 106115557187757) (lf 1108013067185963174) (lf 105565330604086)) (node (lf 720663361889681550) (lf 15638012041) (lf 136904835801273) (lf 138553901154406)) (node (lf 127005875298439) (lf 16443416787) (lf 3424567) (lf 127005875298439)))) (node (node (node (lf 2617368583) (lf 12550758539) (lf 1777753) (lf 3342663)) (node (lf 1204243) (lf 66524816023607) (lf 139103322218701) (lf 138548129792016)) (node (lf 7969822190145161560200) (lf 1441187618913386528) (lf 16980484301) (lf 117660629778496)) (node (lf 88521357598865) (lf 14027432077) (lf 1139548161054703804) (lf 88521357598865))) (node (node (lf 92919001391241) (lf 1392806) (lf 136904298930391) (lf 3318163)) (node (lf 117108257235091) (lf 136901614280857) (lf 1585320401323032608) (lf 102265185058846)) (node (lf 102815008776339) (lf 1876173) (lf 203417436569682) (lf 15435874382)) (node (lf 319523) (lf 62128917192783) (lf 3449251) (lf 319523))) (node (node (lf 13624369291) (lf 819754100241744018) (lf 9150593986187843141784) (lf 3359091)) (node (lf 100615582834835) (lf 103916399648939) (lf 893029) (lf 639011)) (node (lf 990895282853200012) (lf 5436416071) (lf 16712130775) (lf 15369764960)) (node (lf 1876149) (lf 120410819158163) (lf 3309861) (lf 1876149))) (node (node (lf 87420906365067) (lf 1499191) (lf 68725987057755) (lf 3391869)) (node (lf 7895918115861830975622) (lf 139100906021045) (lf 108807456308923179341512744) (lf 123157516910646)) (node (lf 999886538786652302) (lf 50033081278475) (lf 1121531562716496056) (lf 999886538786652302)) (node (lf 3825541159) (lf 14564368533) (lf 3391803) (lf 3825541159))))) (node (node (node (node (lf 1138823) (lf 15637749927) (lf 1540279456911474758) (lf 3375425)) (node (lf 10671480971) (lf 101717107957911) (lf 12839492374438441812044) (lf 10939924496)) (node (lf 84628054252200188107210772) (lf 139101174472885) (lf 1117020815994978472) (lf 105565599039546)) (node (lf 35736342749201) (lf 119860459298954) (lf 2056379) (lf 35736342749201))) (node (node (lf 9597689991) (lf 4094009387) (lf 53332287348761) (lf 3359063)) (node (lf 10403094675) (lf 66524816023577) (lf 9298167940976811344076) (lf 10201186328)) (node (lf 50031738740763) (lf 12953518240) (lf 925799) (lf 12885819456)) (node (lf 10805780625) (lf 5436465227) (lf 2056415) (lf 10805780625))) (node (node (lf 2885804043) (lf 62126769446957) (lf 136904298930389) (lf 3514795)) (node (lf 17044108140563) (lf 7084382990303170461848) (lf 123710025113761) (lf 123155906297886)) (node (lf 120409073868947) (lf 43435608825863) (lf 8389599349) (lf 123159664394326)) (node (lf 1466531) (lf 123709085556881) (lf 3490073) (lf 1466531))) (node (node (lf 13758472331) (lf 4094074901) (lf 1558296054712582170) (lf 3277173)) (node (lf 100615582834823) (lf 1126003273486385306) (lf 2007269) (lf 15033720928)) (node (lf 1288047087694561294) (lf 14564270279) (lf 2039929) (lf 917605)) (node (lf 11342766215) (lf 119861130453138) (lf 3326247) (lf 11342766215)))) (node (node (node (lf 1335435) (lf 1044936279962468488) (lf 122610110881991) (lf 3522881)) (node (lf 114908697059469) (lf 1107986675685277846) (lf 139103053766869) (lf 9664315408)) (node (lf 119309428007063) (lf 16980091061) (lf 137454793015498) (lf 123157785346106)) (node (lf 53328528744465) (lf 6241787981) (lf 1711436585663037500) (lf 53328528744465))) (node (node (lf 11208351879) (lf 12684992683) (lf 66526963769429) (lf 3539287)) (node (lf 14161207443) (lf 106115288719529) (lf 14967070935) (lf 15369175064)) (node (lf 12550660251) (lf 811075) (lf 7584194641) (lf 14362001475)) (node (lf 15100813457) (lf 5302214727) (lf 3187075) (lf 15100813457))) (node (node (lf 5033517067) (lf 11216124826914660876304) (lf 123709622395033) (lf 3309923)) (node (lf 30238650327059) (lf 9150449853405433495704) (lf 1013431976446263456) (lf 136350046027806)) (node (lf 14832328853) (lf 98531217785703672605851654) (lf 139104933028053) (lf 123159932829786)) (node (lf 1384611) (lf 1728595) (lf 3408159) (lf 1384611))) (node (node (lf 1171471) (lf 12685090997) (lf 9224371956933029675162) (lf 3408249)) (node (lf 118208171532435) (lf 35738222026797) (lf 135805190037671) (lf 16644333688)) (node (lf 122606218076311) (lf 14027399305) (lf 1693419988130136120) (lf 16912449637)) (node (lf 12282290311) (lf 6241820693) (lf 3211569) (lf 12282290311)))) (node (node (node (lf 1006706695) (lf 11611234443) (lf 9076798002144061571222) (lf 3260741)) (node (lf 7674566190327676371080) (lf 35737953558581) (lf 16980353243) (lf 126453501706256)) (node (lf 7969822190145161576596) (lf 35738222010417) (lf 68727060930637) (lf 136351925076026)) (node (lf 10805829777) (lf 13758980237) (lf 139104664527037) (lf 10805829777))) (node (node (lf 13356032135) (lf 15906349229) (lf 136903762043093) (lf 3490139)) (node (lf 7748434236364146507923) (lf 136901614297241) (lf 1843297) (lf 138548666662936)) (node (lf 12550627467) (lf 1745097) (lf 7583965233) (lf 15033172046)) (node (lf 123708011454617) (lf 1712209) (lf 3326211) (lf 123708011454617))) (node (node (lf 11476787339) (lf 102816485367955) (lf 8265118743802991411352) (lf 3244397)) (node (lf 47832447049751) (lf 1414163272303001626) (lf 126459139874978) (lf 12483584058)) (node (lf 846764701211852940) (lf 117661167575174) (lf 1117027413064843444) (lf 14630649946)) (node (lf 1482921) (lf 102157552558725185994768402) (lf 3178789) (lf 1482921))) (node (node (lf 43432789794827) (lf 16443220149) (lf 1810525) (lf 3187075)) (node (lf 118209782210711) (lf 12953559227) (lf 1108013067185733798) (lf 12214452278)) (node (lf 999887088878043286) (lf 8560262142083443769480) (lf 1121531563521933528) (lf 16643981424)) (node (lf 8486322021408760414342) (lf 14295916693) (lf 3506487) (lf 8486322021408760414342)))) (node (node (node (lf 4764852231) (lf 1532075) (lf 53332287348821) (lf 3162443)) (node (lf 1812111379) (lf 66524279136281) (lf 15101305037) (lf 86871619387416)) (node (lf 1269787) (lf 1441187618644951072) (lf 16980484269) (lf 119859653066816)) (node (lf 106113677910169) (lf 15906611405) (lf 1139548161054572732) (lf 106113677910169))) (node (node (lf 110511187435657) (lf 1392782) (lf 123709622509721) (lf 3375457)) (node (lf 12147957909) (lf 106115288604825) (lf 1585320401054597152) (lf 105563719991326)) (node (lf 120407194820755) (lf 1876181) (lf 203417436569650) (lf 917582)) (node (lf 352291) (lf 53331750412305) (lf 3514795) (lf 352291))) (node (node (lf 13624500363) (lf 837768498751226002) (lf 1794139) (lf 3391859)) (node (lf 118207768879251) (lf 138001260109995) (lf 958565) (lf 1335374)) (node (lf 990895282853150860) (lf 5973286983) (lf 16712130743) (lf 126458870415456)) (node (lf 1026919682631073954) (lf 120410953375891) (lf 3326245) (lf 1026919682631073954))) (node (node (lf 9731956875) (lf 1396146674501828646) (lf 68725718605909) (lf 3416479)) (node (lf 7896026202252887867526) (lf 12685107373) (lf 136904835915977) (lf 15369420854)) (node (lf 1318945) (lf 12175202411205714526218) (lf 2072827) (lf 1318945)) (node (lf 3825606697) (lf 16443482325) (lf 3440955) (lf 3825606697))))) (node (node (node (node (lf 1204359) (lf 12416524425) (lf 1540279456911474710) (lf 3408193)) (node (lf 10671480967) (lf 100617327796375) (lf 123709890977997) (lf 100065222246416)) (node (lf 84628054252200188107210760) (lf 12953559213) (lf 15906660523) (lf 12482887738)) (node (lf 53328528793617) (lf 1679437) (lf 16846119099) (lf 53328528793617))) (node (node (lf 10134560903) (lf 7315234859) (lf 66526426882121) (lf 3408215)) (node (lf 12013707411) (lf 106115288719541) (lf 15101321435) (lf 117657945423896)) (node (lf 10404369013426299748362) (lf 581699) (lf 925775) (lf 136352327729216)) (node (lf 12953329817) (lf 5436465223) (lf 2023647) (lf 12953329817))) (node (node (lf 5033287691) (lf 35737416572945) (lf 123709622493337) (lf 3539297)) (node (lf 30238650343447) (lf 9150449853405433594024) (lf 1013431976714764496) (lf 15369224222)) (node (lf 120409073868939) (lf 56630687899719) (lf 8121131061) (lf 14362124374)) (node (lf 1859747) (lf 123709085524113) (lf 3522841) (lf 1859747))) (node (node (lf 11611021453) (lf 12416622771) (lf 1558295504352788506) (lf 3342709)) (node (lf 118207768879239) (lf 1126002723126591642) (lf 1892455) (lf 917539)) (node (lf 1288046537603203086) (lf 15638012103) (lf 66528305946681) (lf 1876080)) (node (lf 15503532199) (lf 7852433491) (lf 3244331) (lf 15503532199)))) (node (node (node (lf 1335443) (lf 1400875) (lf 119311441649815) (lf 3547567)) (node (lf 114908697059465) (lf 1107986675685179542) (lf 14832853205) (lf 119856431841296)) (node (lf 119309428007049) (lf 16980091053) (lf 137454793015466) (lf 12483076154)) (node (lf 53330676293657) (lf 14027432139) (lf 1711436585662906428) (lf 53330676293657))) (node (node (lf 13355835527) (lf 11611234445) (lf 66526963769417) (lf 3359067)) (node (lf 12013756563) (lf 136902151184567) (lf 14967070879) (lf 126454038577176)) (node (lf 14698143899) (lf 630857) (lf 7584194609) (lf 917571)) (node (lf 15101075617) (lf 5302214671) (lf 3195139) (lf 15101075617))) (node (node (lf 10403029131) (lf 1466419) (lf 136904298930329) (lf 3342691)) (node (lf 47832446984211) (lf 9150449853405299277976) (lf 1013430876934635680) (lf 138549069316126)) (node (lf 14832328845) (lf 127008023060679) (lf 139104933028021) (lf 14630559834)) (node (lf 1417379) (lf 5839167571) (lf 3440927) (lf 1417379))) (node (node (lf 17043571204107) (lf 12416622741) (lf 9224371956933029609626) (lf 3424633)) (node (lf 118209782145171) (lf 68723839311931) (lf 127008828350631) (lf 16912449571)) (node (lf 122606218076303) (lf 15638143177) (lf 1693419987324829752) (lf 15435956326)) (node (lf 15503646887) (lf 14564368595) (lf 3359031) (lf 15503646887)))) (node (node (node (lf 4764803079) (lf 1417387) (lf 9076798002144061472918) (lf 3293509)) (node (lf 936836693155233932) (lf 35737953558569) (lf 139103322218709) (lf 9664593936)) (node (lf 7969822186296669536392) (lf 1441187618913452080) (lf 68727060930605) (lf 138550948364346)) (node (lf 12953329823) (lf 14832771277) (lf 139104664395965) (lf 12953329823))) (node (node (lf 84122371432583) (lf 15906218125) (lf 119311441764505) (lf 3539291)) (node (lf 10268876947) (lf 106115288703129) (lf 1585320401323098192) (lf 10940039198)) (node (lf 14698111115) (lf 1876169) (lf 62129722695729) (lf 827470)) (node (lf 123708011454609) (lf 53331750412365) (lf 3350935) (lf 123708011454609))) (node (node (lf 13624270987) (lf 102816619585683) (lf 9150593986187843240088) (lf 3309933)) (node (lf 47832446984199) (lf 1414163272302936090) (lf 827491) (lf 12886237248)) (node (lf 990879889287708812) (lf 126457260597382) (lf 1135041811574325428) (lf 136354072559706)) (node (lf 1482925) (lf 120410953392339) (lf 3195173) (lf 1482925))) (node (node (lf 43432789794823) (lf 16443154581) (lf 53332555817045) (lf 3219847)) (node (lf 118209782145159) (lf 139101174472891) (lf 1108012517094375590) (lf 117659958689846)) (node (lf 999887088878043278) (lf 1663051) (lf 1121531563521933496) (lf 16912449648)) (node (lf 1384489) (lf 14832836821) (lf 3522871) (lf 1384489)))) (node (node (node (lf 2617434119) (lf 1400971) (lf 48934106603545) (lf 3342667)) (node (lf 1812127763) (lf 35737953542169) (lf 16980386013) (lf 10939990040)) (node (lf 32437673615379) (lf 12953551032) (lf 15906480301) (lf 123158187999296)) (node (lf 123705863954585) (lf 14832738445) (lf 1139548160517701820) (lf 123705863954585))) (node (node (lf 900812294115631238) (lf 1360014) (lf 136903762043081) (lf 3408225)) (node (lf 14295441557) (lf 136902151184553) (lf 123710025212121) (lf 10603839518)) (node (lf 102815008776331) (lf 125358554317000) (lf 203417436438578) (lf 16643981390)) (node (lf 811043) (lf 62127843434513) (lf 3547567) (lf 811043))) (node (node (lf 9731940491) (lf 1482805) (lf 50033349713947) (lf 3424627)) (node (lf 87421443301511) (lf 138001260044443) (lf 1876195) (lf 14362632278)) (node (lf 1302559) (lf 5436416009) (lf 16577781975) (lf 15033303136)) (node (lf 1368103) (lf 119861130461395) (lf 3162407) (lf 1368103))) (node (node (lf 87420906365063) (lf 1396146674501828630) (lf 68725718605901) (lf 3383707)) (node (lf 7896026205551422750854) (lf 139100906021037) (lf 136904835915945) (lf 12214730806)) (node (lf 18144022437905) (lf 14698520779) (lf 16980599003) (lf 18144022437905)) (node (lf 3288670217) (lf 16443416725) (lf 3506491) (lf 3288670217))))) (node (node (node (node (lf 1335431) (lf 15637881001) (lf 1540279456911376406) (lf 3440961)) (node (lf 711647915559436422) (lf 828762948696850582) (lf 139103322218715) (lf 102264245534736)) (node (lf 101715094462613) (lf 139101174472877) (lf 16846184619) (lf 117660227125306)) (node (lf 53330676293663) (lf 6241755211) (lf 2072701) (lf 53330676293663))) (node (node (lf 11208302727) (lf 4094042157) (lf 48934106505241) (lf 3424599)) (node (lf 10403111059) (lf 101717107974297) (lf 15101321431) (lf 119856968712216)) (node (lf 10671579283) (lf 614467) (lf 843855) (lf 138551351017536)) (node (lf 15100813465) (lf 44535523106831) (lf 16779231454) (lf 15100813465))) (node (node (lf 2885902347) (lf 62126769446953) (lf 136903762026649) (lf 3162467)) (node (lf 47830836387863) (lf 9150449853405433594008) (lf 1013431976714764448) (lf 126454441230366)) (node (lf 8043618172539877081226) (lf 56630687948871) (lf 8389566549) (lf 14362214486)) (node (lf 434217) (lf 123159329734856) (lf 3244315) (lf 434217))) (node (node (lf 13758505101) (lf 12685058227) (lf 9224371956933029675210) (lf 3252619)) (node (lf 118209782161559) (lf 1548349) (lf 7047274595) (lf 1335408)) (node (lf 122606352326807) (lf 14564335817) (lf 1693419988130267224) (lf 16643981413)) (node (lf 127005875314855) (lf 6241853525) (lf 3326251) (lf 127005875314855)))) (node (node (node (lf 89070240874630) (lf 1342096881098178570) (lf 9076798002144061571270) (lf 3178821)) (node (lf 114908697043081) (lf 1107986125593821334) (lf 139103053766861) (lf 123154966773776)) (node (lf 6789122479188201341064) (lf 9298023808194401697964) (lf 137454792818858) (lf 126456320278586)) (node (lf 53330676293649) (lf 14832738507) (lf 1711436585126035516) (lf 53330676293649))) (node (node (lf 11208417415) (lf 15906218155) (lf 66526963769369) (lf 3391835)) (node (lf 14161240211) (lf 101717107875993) (lf 14967038111) (lf 10201464856)) (node (lf 12550627475) (lf 11953940565911115726914) (lf 7584161873) (lf 14362001486)) (node (lf 106113677861009) (lf 5302181903) (lf 3227907) (lf 106113677861009))) (node (node (lf 13624254603) (lf 3959873587) (lf 136903761928345) (lf 3211625)) (node (lf 30238650327047) (lf 1531963) (lf 1859683) (lf 12215148598)) (node (lf 14832607393) (lf 118210990497927) (lf 136905641074869) (lf 15369715802)) (node (lf 1482915) (lf 6107619411) (lf 3490079) (lf 1482915))) (node (node (lf 17043571204103) (lf 16443187381) (lf 9224362949183415074970) (lf 3449251)) (node (lf 100615985488007) (lf 106115557187765) (lf 1108013067185963206) (lf 102266795671606)) (node (lf 122606218043535) (lf 14564270217) (lf 136905641238713) (lf 136354877866086)) (node (lf 15503515783) (lf 14832804051) (lf 3408183) (lf 15503515783)))) (node (node (node (lf 1543626759) (lf 12550774955) (lf 9076798001593970114710) (lf 3342661)) (node (lf 936836693155217544) (lf 35737953558553) (lf 15101305045) (lf 136349106503696)) (node (lf 7969822190145161576584) (lf 1441187618913452064) (lf 13429734148748914294828) (lf 12885540928)) (node (lf 15100813471) (lf 15906513101) (lf 1139548161054703836) (lf 15100813471))) (node (node (lf 110511187370119) (lf 11476983951) (lf 123709622509769) (lf 3244381)) (node (lf 99516071190675) (lf 136902151184565) (lf 1585320401323098144) (lf 100066161770526)) (node (lf 14698373275) (lf 1745101) (lf 7852417075) (lf 1876046)) (node (lf 1335331) (lf 53331750412361) (lf 3416479) (lf 1335331))) (node (node (lf 11476885643) (lf 837769598330101922) (lf 9150562459341049888920) (lf 3285391)) (node (lf 87421443301523) (lf 1414162721943142426) (lf 860261) (lf 1335363)) (node (lf 990895282853200020) (lf 1646665) (lf 16712130791) (lf 138553095848026)) (node (lf 1876141) (lf 118211795902611) (lf 3227941) (lf 1876141))) (node (node (lf 9961593089371192508422) (lf 9002857885867424759956) (lf 53332555817037) (lf 3375485)) (node (lf 6715326495144419672198) (lf 12685107381) (lf 1908841) (lf 119858981978166)) (node (lf 999887088878010510) (lf 50033081294923) (lf 1121531563521802424) (lf 138555109113976)) (node (lf 3288670247) (lf 16443449557) (lf 3359035) (lf 3288670247)))) (node (node (node (lf 4764917767) (lf 1417261) (lf 53332287348809) (lf 3359055)) (node (lf 5570453523) (lf 35737953443865) (lf 16980353237) (lf 100065759117336)) (node (lf 32437673615371) (lf 106115490054304) (lf 139104127393965) (lf 15369502784)) (node (lf 123705863954577) (lf 15906480269) (lf 9335178535360133824700) (lf 123705863954577))) (node (node (lf 900812294652502150) (lf 11409866894) (lf 119311441666201) (lf 3440993)) (node (lf 954862087250813074) (lf 136902151184537) (lf 123710025212113) (lf 117658348077086)) (node (lf 120407194820747) (lf 1630279) (lf 203416228479026) (lf 16912449614)) (node (lf 1368227) (lf 62128917192777) (lf 3383707) (lf 1368227))) (node (node (lf 95117487743115) (lf 7852171315) (lf 1558296054712647754) (lf 3506547)) (node (lf 100615985504407) (lf 1126003273486450858) (lf 1908965) (lf 14630469667)) (node (lf 1288047087694594070) (lf 7047159881) (lf 16577781943) (lf 136354475212896)) (node (lf 10847144904496058220550) (lf 117661972979858) (lf 3211559) (lf 10847144904496058220550))) (node (node (lf 9731956871) (lf 1396146674501730326) (lf 68725987057749) (lf 83572547584016)) (node (lf 1253401) (lf 16980091067) (lf 1117020816129425608) (lf 136351656640566)) (node (lf 35736342749209) (lf 13758980235) (lf 16980598971) (lf 35736342749209)) (node (lf 7046832169) (lf 9003002018649834406036) (lf 3522875) (lf 7046832169))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ce629185250e71 0x17223bcc3670679 0x1dee30185c98cfa 0x10bc357477d82be) (w 0x57a3bfc7730eba 0x16f430547818246 0x18223c1c31b0c17 0x1e162e7831b0b76)) (q (w 0x181c3c3c66f0cd9 0x1e2e21f833c8f13 0x19b43c6c66f0c7d 0x1e3e2b584bb0cdb) (w 0x18ea3c8c1870975 0x19f433447938b92 0x1e5e33e863a8f2b 0x17b22fbc67d0bed))) (q (q (w 0xa4414547958f2a 0x1e6e1c687788f33 0x8fa2e8c5bd0ba1 0x7ac146479d8436) (w 0x34c3c0479f81c6 0x1e8e06c828a8f43 0x1a3a3d2c12302c1 0x5da3d3c1870306)) (q (w 0x3cc0bc47a9833e 0x1eb614c827a8f57 0x1ebe0c080c502c5 0xb443d8c5f70c05) (w 0x1ece0c382ed062e 0x131c26483ed0f35 0x1ed6252846d08d6 0xcbc31b86670c21)))) (q (q (q (w 0x18de0f684f08c23 0x58a3dbc4410af1 0x18f23dcc3190ef6 0x169a3ddc6790cf6) (w 0x3840bb47bd8aba 0x1b7636e800e8f7f 0x19023e0c5bf0ced 0x1f0e30486418c86)) (q (w 0x16e42f847c58972 0x17c63c984b88b73 0x1f1e33c867b0c09 0x18ec316c67d0c59) (w 0x1f2e2dd85fc8f93 0x172c2fcc67b0bf1 0x1f2e3e586328f9b 0x3a370c6e1001d))) (q (q (w 0x1b8c00746d58daa 0x1b4e369800e8dc7 0xcbc3e7c5b50c2d 0x125419e47d18bb6) (w 0xc1c19044958932 0x1e2e21a878a8933 0xc623e9c1ed0471 0x19f42f647c38f86)) (q (w 0x1f5e3c4856a8fab 0x9fc3ecc5bb0be5 0x138c2cb47db8b9e 0x19bc31347dd89c2) (w 0x101c3f0c5cd0fbf 0x188e33e86228fc7 0x16e42e647e58cd2 0x173c3ec82808fcf))))) (q (q (q (q (w 0x3f23f5c24f0fd3 0x1b3c00740fd814e 0x1fb60f6828e8d9f 0xa023f7c48f0679) (w 0x108437f47f1849e 0x18ea3f9c6f90dea 0x19ec33c47f58c46 0x16ee2dd85ce8cf3)) (q (w 0xcba2e7c4410aed 0x149435e47f78c1e 0x149438b47f98d92 0x16d42ed47fb8e46) (w 0x196c29e45b58392 0x5d22dbc6250b6e 0x35c0b945db8106 0xc723ffc1390ffb))) (q (q (w 0x70c147480185e2 0x86c11c4803837e 0x201e0418178900b 0x20262c1821b0a1d) (w 0xb4a405c5f90bdd 0x19f430f480d849e 0x203e33d862e8c3f 0x58a408c3cf08c1)) (q (w 0x7b427947e38fc6 0x20560f6823e9027 0x205e36385270d79 0x200e2b08803001d) (w 0x1c8638b85270e41 0x104a36dc6db001d 0x8f21ebc43507ae 0x138c2ba481983c2)))) (q (q (q (w 0x8cc287481b89be 0xe5c290481d8456 0x150c2b5481f89c2 0xb2c0e982c69043) (w 0xb2e3348820858f 0x17ec32ec66f0cb9 0x19f633e86588cdf 0x384410c19102e5)) (q (w 0x20962a1858c9047 0x209e2c687c7062d 0x196c414c67b0bdd 0x1f063e086589057) (w 0x81c1b9482d8b1a 0x19ae33c866a86e7 0x20be18b87b105a5 0x174c418c6730b51))) (q (q (w 0x196a419c1c90002 0x20ac140465b8cf6 0x20de1b7803c906b 0x241cc24d050d) (w 0x14f22d4c5ab0b52 0x1e542b645ab8a86 0x93c13e483b84fe 0x180c2df85ed107b)) (q (w 0x1ac241fc2ed062e 0x11aa420c2970532 0x16f42ff48438282 0x71426e84d28b7b) (w 0x15c02c85108bff 0x14c02a8510908b 0x774106823e908f 0x212e10d823a9093)))))) (q (q (q (q (q (w 0x21362a082e70b35 0x1aea405c80b04f5 0x122c3f7484f8532 0x1fbe1fb85528917) (w 0x11aa428c5410b35 0x8ac11d48538286 0x215613485528457 0x18821f8c3f107bd)) (q (w 0x19cc30d46218ce6 0x215e0d081728c37 0x1b6a42cc5430e7d 0x144398813b010a) (w 0x216e2d2817702e6 0x1c9242ec4f70ad9 0xd8c1aa485f8536 0xcf2430c4170826))) (q (q (w 0xfd419e4863890a 0x10c421b833c90cb 0xe341b0833c90cf 0xcf2434c4c5082a) (w 0x20a4317486b8892 0x21b60e882cc9053 0x16fe2df86590a71 0x15cc2bc826f0aa9)) (q (w 0x21be214856a8cb3 0x20b429e48718a86 0x15dc1038500905b 0x87411f48738ae6) (w 0x207c119832090eb 0x21e62c1850a90ef 0xc8234ec69d001d 0x183a43dc32304d6)))) (q (q (q (w 0x183e19780011062 0x186030830502a5 0xf820e5c1cb001d 0x138c32c4831815e) (w 0x1e40ba487d8ae6 0x132c1ca84c690ff 0xcc419b84571103 0x1f463e881c89107)) (q (w 0x131a442c24f0de5 0xd4a443c4c906ce 0x1f0c25b488986c6 0x222e1e084ba8f87) (w 0x123e247837d08d9 0x22362b982070aed 0x223e238838f08d5 0xa2a448c0c702bd))) (q (q (w 0x19ec2e5489384a2 0xb4c3e681608cf7 0x134a44ac2ed0306 0x20a413e44d38aba) (w 0x20a61e7824f08c2 0xdde1bb83790c1d 0x225e1b4836109e5 0x104a44cc7cd05a9)) (q (w 0x1f9c0b1489b8872 0x1f5c18b489d84fa 0x131c0d583c88faf 0x227e19b8333098a) (w 0x228620387f50975 0x18ba451c1a5063d 0x155c2ba462f8cf6 0x112c222833c8cf7))))) (q (q (q (q (w 0x110e221886a914b 0x794007821303b5 0x9cc16f486b83de 0x1e4c25d48a784d2) (w 0x1c41dd81611153 0xcf41ea83829157 0x22be23c8462915b 0xdec2d986010c39)) (q (w 0x6640bb48b18002 0x22d609681749167 0x18a245bc19902e1 0x1f9c13e47d98fb2) (w 0x12da45dc15f1173 0x58a313c6270f1a 0x57a3c6c4050fc2 0xedc25d48a99152))) (q (q (w 0x185e30b832e917b 0x163a2f6c7970bd9 0x190c31447978f8e 0x17d630685f48c53) (w 0x22fe20780310825 0xa02460c2910645 0x1e4c0b048c38bea 0x34c0af47938972)) (q (w 0x231e3ef8404918b 0xd4a464c1e709e1 0x232e27784f10066 0x23361be848508cd) (w 0x118a467c2030a01 0x185419748d18246 0xcbc3e785e28c2b 0x1f3e33685668bc7)))) (q (q (q (w 0x9f2319c6430c65 0x16c1c148d381a6 0xc5a02dc50d0a16 0xb9c18e48d58f12) (w 0x13241fa84ca91af 0x236e17982e091b3 0x96a46ec07102c1 0x138c2a9425b8386)) (q (w 0x155627185548aa7 0x7ca12cc1c304b1 0x70c12b41f3837e 0x13fe26f84fe84af) (w 0x140a280c4df0a01 0x1384290450389be 0x204e2af88128a43 0x21523f7c4e30fdd))) (q (q (w 0x714269485589c6 0x83e0dd820e89a7 0xdea27cc4d709f1 0x136c2a4437b864e) (w 0x145e26c85168a93 0x77a194c32907a5 0xc941a541df8372 0x6f60de84d08697)) (q (w 0x123a1e9c0db07ad 0x20c43a43d78af6 0x134624b889e891f 0x22c2435c1c110d5) (w 0xc9c1bb4875864e 0x16c62d8800086ef 0x22d9c5b30001 0x16bc00045ad8b5a))))))) (q (q (q (q (q (q (w 0x16be2e981c88003 0x7222e9c5d50391 0x17640e445d58bae 0xcbe309832e8393) (w 0x17122e1c6430b85 0x19cc32345c58c1a 0x176633985dc8baf 0x16b22eec6750c91)) (q (w 0x19d42e945ad8cea 0x633380008ba7 0xcba2eac6670ba9 0x18e42d8432f8cae) (w 0x183631c86148b63 0x16ca2f3c6010bcd 0x6fc00745b38c02 0x73e0e7800e837f))) (q (q (w 0x3a0e2c1c5001d 0x70400741b7836e 0x70e0e1800e8383 0x3a0e6c1cd001d) (w 0x1ad400746018dae 0x1856373800e8c27 0x3a31cc6eb001d 0x1c0ed400f8d06)) (q (w 0x2e00581da800f 0x6f2006c00d03b5 0x22aa0dec4d50656 0x1c0e141db830a) (w 0x1f94202432b8016 0x3a40e246438ad6 0xc14190464781de 0x28413880be8c93)))) (q (q (q (w 0x2fe0b9815502b2 0x132232bc5b30c99 0x199e24d83c30356 0x19ce18d87890ad9) (w 0x231a33ac24d0f31 0x235a341c5cd0852 0x32432146b58522 0x1b5e2ab85a68c87)) (q (w 0x22ea373c62f08c1 0x8bc29046eb849e 0x1a0e06386828f13 0x6fa3ccc0c90809) (w 0xa6c321489f8056 0x31c0be878c8c87 0x196c29c48ab8852 0x231e06384049163))) (q (q (w 0x19a418b884d0ad5 0x235e31586230c16 0x195246fc55f0b4d 0x13e232ac5170c1a) (w 0x6f2470c5d30c9e 0x1f40bb46578cae 0x9f429b856a80fb 0x23960be889091c7)) (q (w 0x21d23dfc19d0f7d 0x144c3e843898712 0x19e42c545138a2a 0xa442a085768a2b) (w 0x9cc2a948e78b1a 0x23ae32e863091d3 0x23a62cb88e90b39 0x100c476c3a50969))))) (q (q (q (q (w 0x18c440787df0c7a 0x12d43fa840291df 0x23bc22f83a30756 0x128419e48ef879e) (w 0x63418b449f893e 0x2ac1f048f18546 0x145a479c415081e 0xc2419045178ca6)) (q (w 0x23d61a684f28ca7 0x14ec29c809f0651 0x160425585a6813f 0xc0400543298aba) (w 0x23e60d4832291ef 0x157447dc5810b4d 0x23fe3dd84b691fb 0x77a480c38108d9))) (q (q (w 0xd9427849038bc2 0xd4420a490589ea 0x99c12c49078aba 0x242e17282e31213) (w 0x243623680af07bd 0xcdc242837d119a 0x2b41454485894a 0x21e410b8520919b)) (q (w 0x85c17148798a22 0xd84479490f85e2 0xd3447949118666 0x14f2479c3330aba) (w 0x123419e49138796 0xe6c3c4448d8922 0x83a3c4c50b0a22 0x163a2f2c5d50bca)))) (q (q (q (w 0x96a2c7c4b90f76 0x1eee147828d04ca 0x15da48ac0ef03e2 0x10cc19e49178832) (w 0x160436b4433887a 0x13bc1b188ca9233 0x113c223833c9237 0x247615f8322888f)) (q (w 0x1de61fa83950ef1 0x1672233c90d08cd 0xcf2486c51b103a 0xbb418b491f8a32) (w 0x248e17683189243 0x24962a682f90b35 0xb7c17180ad04b1 0xccc1b48658924f))) (q (q (w 0x12162c084849253 0x1672495c2730aa9 0x24b62bd851b061a 0x15e2497c57b0dad) (w 0x24c62ab84fd0562 0x140628081d30aa9 0x2222499c57b0b4d 0x3140af49358062)) (q (w 0x24e60328090926f 0x21d430c832d0695 0x7c024809d0b66 0x1014201845f08c2) (w 0x92c2e985ea803f 0x1fdc30d837a8093 0x14fc12f8548813b 0x108c3cc425f8a72)))))) (q (q (q (q (q (w 0xd2e05482e0865b 0x16222f5c48d08d9 0x18662a185670a52 0x15ec19e851911d1) (w 0x7e1e7801e8c37 0x18622dfc4cf0b7d 0x18f431f86790f0e 0x14c418d4619896a)) (q (w 0x19b425b45318ada 0x90c12385b48c7b 0x162433585668b6b 0x150c30c852b0a5e) (w 0x186629b827c8a57 0x1912335c0d302c5 0xcdc228466d8f06 0x18b400f44518662))) (q (q (w 0x7e25b863b0c46 0x11aa3c1c4210975 0xfb41f0479987b2 0x1f3e3e784ba91d3) (w 0x15e249dc6290cbd 0x24f62ab84fd0582 0x100a49fc3cf0809 0x150c3eb4403879e)) (q (w 0x31c1e7878c8faf 0x250e07481729283 0x186a4a2c7cb05a9 0x15342bb461b892a) (w 0x25262a6859a928f 0x22724a5c5190b2d 0x22c4312494d818a 0xc7c1fd892a9163)))) (q (q (q (w 0xfdc2aa494f8aee 0x254606f817687ef 0x6fa1c9c39300d1 0x1b3a4a9c02f0156) (w 0x10ec20a4955824e 0x256615186fe92af 0x7024adc21b05c9 0x1f14491495d80ae)) (q (w 0x1904445495f88f2 0x2556094895492c3 0x16ca3cbc7971245 0xcf24b1c11d023e) (w 0xc5a4b2c49b092e 0xb924b3c2e9053a 0x1b3a4b4c2e304ce 0x1b3e37d800d0016))) (q (q (w 0x1bcc4b5c5250df9 0x1b3e00386ce92db 0x76a4b7c07f0479 0x11e447749718246) (w 0x7bc042823c91df 0x25d610e823a92e7 0x160c4bbc21b05c5 0x18ec311840292f3)) (q (w 0x166a4bdc479096a 0x1fd43c8497d84ce 0x25fe151856a8feb 0x214a431c3f510c5) (w 0x15fc2ce48538b0a 0x1f8e06387e29303 0x1f5a4c1c17b0641 0x1f2422f498585da))))) (q (q (q (q (w 0xe441c147c9896e 0x11624c3c5110a1a 0x1b3a22ac4550666 0xaec19144598df6) (w 0x1bee15a831e8d9f 0xc0418f49898602 0x564051815a9317 0x26360f282388147)) (q (w 0x263e17180ad05bd 0x5540ab823100d1 0x18ec311893e9323 0x15f4245846a9327) (w 0x19642808872932b 0x14e4415827e8a03 0x15cc2bc85410522 0x13dc0ee883a8cb3))) (q (q (w 0x11aa41dc4ef09ea 0x265e19e83f50b02 0x70a4ccc8e90829 0xf6c430499b8152) (w 0x267e10c890a933b 0xa324cbc88f132d 0x6fc11f49a183da 0x93c13d49a38382)) (q (w 0x269e0c686a6934b 0x5ca4d4c0f102ed 0xb9438249ab81d6 0x1a724d6c24d049e) (w 0x105a4d7c6a501d6 0x93c29e49999332 0xdb41b284149363 0x180c3ea827a86cb)))) (q (q (q (w 0x16562ca892a9367 0x24ae015802d09e9 0x105c209834d132d 0x3bc07486dc932f) (w 0x11b41f783de8dbb 0xc00480fa87bf 0x25fe214897e936b 0x266a1efc3df08e1)) (q (w 0x26de146828901de 0x96a28fc51f0b39 0x4a40ba49b984ce 0x14341c885109377) (w 0x26f606984048723 0x1c7435d81850d11 0x2706069889c937f 0x3744e1c08502ed))) (q (q (w 0x271e09d87fc938b 0x27260e081bf0471 0x197a4e5c00b000e 0x14444f49cd8c82) (w 0x263a44fc23b0472 0x227a3ffc7ff0b46 0x344e549cf931e 0x273e4e782e29397)) (q (w 0x1b14003800b0c25 0x1b52309c6c5001a 0x1c7c003800b001a 0x20c04281ce8d8b) (w 0x18f631e856a8e3f 0xb7a4e8c90506a5 0x80411c42df84d6 0x275619f84f493a7)))))))) (q (q (q (q (q (q (q (w 0x4424ebc2fd124d 0x2b41474037806e 0x276e28d850c93b3 0xb8a4eec57b042a) (w 0xb7a4efc2110456 0xf0439d42df84ca 0xccc1f049e18776 0xd56474841506aa)) (q (w 0x26aa20ac1eb0f75 0xe640ad48e9824e 0x12bc09c89aa93c7 0x279604281789357) (w 0x7ac14749e781e2 0x160c4c349e98ac2 0x27b6016899893d7 0x24fa4ccc5a11331))) (q (q (w 0xb7411f46278c4e 0x114408942dd8b4e 0x55c1ce806888a3 0x86c4f5439d82a6) (w 0xbbc16f831e93d7 0x137c46549ef8b46 0x27ce26e89f1866a 0x274a4fac3990991)) (q (w 0xaf419149f78436 0xb2e31182ca93f3 0xcf20f1c1e312dd 0x8f24fdc3c3078a) (w 0x266c017c029005e 0x1694146828913fb 0xe0409a846c93ff 0x280e1dc84b89403)))) (q (q (q (w 0x255a502c03b0221 0x13a411c4957894e 0x153417c8598940f 0x16142354a098afe) (w 0xdb42814a0b826e 0x15c62b88207141b 0x140a321c4290c85 0x10a43544a0f86d2)) (q (w 0x108c3af4a118842 0x1a92508ca110d62 0x250a509c743085e 0xf224ecc0e913b2) (w 0x119250ac333066e 0x284c3a44a17879e 0x108c3974a139422 0x9a41444a198d46))) (q (q (w 0x28763e0858a9437 0x96a029c0530471 0x96e14682890152 0x287e18283010c25) (w 0x1a2029c0530479 0x56c2ce804d073e 0xadc3094a2182ae 0x24ec29f4a23857a)) (q (w 0x8f249dc3cf127e 0x3ac4d14a258406 0x179e2f3861c944f 0x1e9c340818f0d85) (w 0x1e9e24487b48c3b 0xf2514c8670995 0x10dc4314025804a 0x134e26e84d290c7))))) (q (q (q (q (w 0xe4a2cac3fb0b29 0x137c4674393809e 0x243e2c1890e919f 0x1b72492c57f1249) (w 0x12bc3d546dd81e6 0x187630e89be8f57 0x1efa4c4c1a51311 0x12b445a47bf895e)) (q (w 0xcae006832a916b 0x8ea4dfc4ad138d 0x3d44f449c7842a 0x24461b3891093d3) (w 0x2662486c57b1219 0x1448a49998b46 0x276193809c922b 0x144a193c58310f1))) (q (q (w 0x16144cc451389b2 0x24562af891490f3 0x21a24ccc009133d 0x12ac4cb4869894e) (w 0x42e08076932f 0xb2e165840280ef 0xe0a152c2a50639 0x138402d45c1871a)) (q (w 0x267e26e83398672 0x1401489b9050d 0x26e60938942850f 0x140a515c057113d) (w 0x215a281c4f1120a 0x23344a148578952 0x20c4dd48cd81d2 0x8ec02b8170920b)))) (q (q (q (w 0x37c0b949bb8106 0x28be0f3825a945b 0x6fa4c5c1951315 0x1cca4dbc9b703d6) (w 0x1ea21dec68f077a 0x157c4d047a98102 0x287e50f831e9343 0x28c628683910a41)) (q (w 0x18e2519c00d1345 0x1da4003800b001a 0x28d607787ba8ed3 0x1d0a4e8c9d109e9) (w 0x273a51bc74b127e 0x8e251cc5830436 0xbbc4e54a3b842a 0xf3c29c42ef85e2))) (q (q (w 0x28fe24d8866947b 0x1c005800d0389 0x7b42814a4189ba 0x291600681be9487) (w 0x24fa523c5430ee9 0xf0425c4a49818e 0x292e03f823e8783 0x2192526c5830a19)) (q (w 0x293e209841706c6 0x249a528c429127d 0xa41464a5385be 0xd9c2bc4a558056) (w 0x7ac11f4a5786d2 0x296e053828a94b3 0x157c52ec1ed0511 0x1f063e0882494bf)))))) (q (q (q (q (q (w 0x15e2412c143113d 0x155c27e867b07ee 0x86c4c6467b857a 0x298e07989a094c3) (w 0x290250eca1d0a75 0x2902532c2df13a6 0x26ba533c2a90562 0x1a8a4d7c40101e2)) (q (w 0x3434e4a698a4a 0x1aac00386ab0016 0xabc0f0828c8d3b 0x1c0e046ab8b4a) (w 0x12ac3984a6b801a 0x2c00386da94db 0xa22537c737001a 0x7cc0294a7184a2))) (q (q (w 0x83411c4a73839a 0x3143524a7583ba 0x1c37146a581a6 0x24da53bc00b001a) (w 0x31c37a49378246 0x1a3a352c6a50d3e 0x3a37ac17d0302 0x10bc25a4a798016)) (q (w 0x1d663ac8a7694f7 0x276a53bc0d304fd 0xa40b949db842e 0xa5c0bf831694fb) (w 0xe7e1cf852094ff 0x128a52ec5a514b9 0x128e0ab815300ce 0x245a4d8c3cf1361)))) (q (q (q (w 0x245e2c684b70a82 0x2a061b5808d0079 0x2a0e27184df0ae5 0x2a1615c82c114dd) (w 0x21b2543c0810475 0x2514231486d83aa 0x2a2611a8094928b 0x22f223fc47f0c19)) (q (w 0x120423f48bd885a 0x7c4071828c88ff 0x2a360fb81de9517 0x1ff200ec01d03bd) (w 0x2040ba47fd824e 0x29c6538825a951f 0x21fa495c92b13a1 0x14943a3487f8252))) (q (q (w 0x11342bb4a918e5e 0x145e2ea85169527 0x175620c84730999 0x132c263849713f5) (w 0x2a5633388a5092f 0x5c254bc11b08dd 0xa0254cc0d7024e 0x6941904a9b83ba)) (q (w 0x2a7e035823c953b 0xc82550c47f0391 0x1f340b24aa3835a 0xadc4c547cd85aa) (w 0x2a964fd84ca9317 0x20da553c0cf0b51 0x9c4089810f004e 0xf942a4402784d6))))) (q (q (q (q (w 0xf962ec85ae84e3 0x11aa2a4c5411225 0x27ec2664913894a 0x132422289fa9553) (w 0x17dc4064aab898e 0x2a9a556c3190c06 0x1e5441e4aa78196 0x2abe15b831e8f2b)) (q (w 0x110a558c4790b19 0x2ace26484cb0936 0x6f429d82710a7d 0x1afa138c64d0cca) (w 0x157c47d46658d4a 0xa2402989fc8d7f 0x16624fec1ed1342 0x27fa2ccc26f04d6))) (q (q (w 0x81c46449ff80a6 0x7ac11e48c98abe 0x96e0f0825a956b 0x2ade133826b0511) (w 0x24ca55cc1ed0479 0x110c2634abb8ab6 0x2aae0d88aaa957b 0x1d5255fc299062d)) (q (w 0x14f23bbc77708f2 0x7ac4ff453d879e 0x1e7e2d2879e83d7 0x4924b0c9610c11) (w 0xb8a000c0010b8e 0x245a092c233045e 0x18ec2e586790b4a 0x91418d45c78b92)))) (q (q (q (w 0x2312560c295122f 0x143a45cc0d31172 0x86c525451d8a3a 0x107c1db88a09497) (w 0x16e454d4ac38682 0x108425b4a9b8b9a 0xdc61b8803c958b 0x278434583b90d29)) (q (w 0x2b26292875c958f 0x114a565c4fd09e5 0x15dc2ba83f506da 0x2b36108823a87eb) (w 0x256642089590d3d 0x2106420885f0d41 0x100435280c90d35 0x29ae0058a6a90bf))) (q (q (w 0x16942a682b90aed 0x2b462d28a82959f 0xa22569c7e10cd5 0x168c4934ad5837e) (w 0x4962d1812495af 0x2b661958a6b05c9 0x19be406866f1361 0x2b6e26d84d70acd)) (q (w 0x562461c8c30c55 0x85c286415980ca 0x54a092c5a3024a 0x168c17d82e3045a) (w 0x2b7e05a81cc95bb 0x29e6003800d14f1 0x2b62570c5c90cd5 0x2b662d182f905fa))))))) (q (q (q (q (q (q (w 0x51a571c2690655 0x552572c003000a 0xc340ac4ae780ce 0x169405687a282b3) (w 0x2ba605e81548f47 0xc342d184a10a3d 0x4d409886da8a3f 0x2b560e18ad4826b)) (q (w 0x1694103820109e1 0x1af4256873095d7 0x2bbe06e86da95db 0x261a578c5a51255) (w 0x10842b649878b46 0x1de40aa4af38532 0x2bde17b8a6e95eb 0x2be637982990e79))) (q (q (w 0x185257dc0bd0231 0x2bf60058007001a 0x2bfe12783cf0a7d 0x1b943b1872d0fa1) (w 0xc3c11881548fa3 0x276e2d189da9603 0x2752581c3cb08dd 0x17440b249d583ba)) (q (w 0x19ec5374b058cc2 0xc1c1818a40960f 0xc0e18186fa860f 0x1cca37dc1af0645) (w 0xbcc54e4b099592 0x261c19c8a6a9617 0x166a19cca410b46 0x6343914b0d87ea)))) (q (q (q (w 0x6043504b0f8d5e 0x63434d4b11830e 0x1c3704b13830e 0x2bf258ac00d0016) (w 0x10bc39e4afd8eca 0x1d3c58a442f8d46 0x2c5619f84f28e9f 0x1cfa348c69114f1)) (q (w 0x29b43974a7988f2 0x2c5e0d489f894db 0x2c660c2818b0d35 0x2c6434081810cfd) (w 0xc14180874e9633 0x2c760d483209637 0x2c7e49f87e10f01 0x2c8638a81230ead))) (q (q (w 0xa92591c1a90c91 0xc1447b42a58602 0x74c2af8a2e91ef 0x2c0038a44945f) (w 0xc42068888948b 0x224e06c8892881b 0x2c9635784230e8d 0xfa593c0ef00f9)) (q (w 0xfe048809506d6 0x2a02048c12902e5 0x8d41cf40238046 0xe7e07089ae812b) (w 0x1eda42fc27910bd 0x64454c47b78ab2 0x21fe0c9887e935f 0x19ea143c02b050d))))) (q (q (q (q (w 0x74c013467b83a6 0xcd619a8928804f 0x145a32ac4d90ca9 0x68c54a44d989b2) (w 0x24a62ae89968a2f 0x1ea24cbc1d114e5 0x157c31b47a98952 0x27f62af89fc8c6f)) (q (w 0x70219ac3670669 0x1caa074c0ef01d2 0x21ba192c3250806 0x1abc3b98747148e) (w 0x8be1178a6a86cf 0x1cca395c55f1265 0x236422b4a738a4e 0x115e44183c90996))) (q (q (w 0x274246cc2331461 0x2c0068a81837e 0x1d6a54aca41000e 0x6540434a7394e6) (w 0x14c10d82870352 0xc740f0823d0472 0x9540e141a98556 0x290e2af8a42850f)) (q (w 0x1c1e38384210e15 0x1ce43b685270e75 0x2ca629287329533 0x169c28185070471) (w 0x2cae54c855f03da 0x2a407c41a98352 0x2cbe293873e965b 0x2caa598c5810a19)))) (q (q (q (w 0x6a60d483230556 0xc7212dc1d304b5 0x149439f4b2b860a 0x2cbc3b84b338eea) (w 0xaae155825a8ee3 0xb42597c2151395 0x1d7259ac2e7041a 0x2cde3b987470842)) (q (w 0x222a383c7070e25 0x1ec4ba488b830a 0x28c60e08a3080f7 0x8b611d822d007d) (w 0x2c4e5888b130d75 0x250a59cc18b0d11 0x2044594b3b8326 0x11e447f8ab09167))) (q (q (w 0xa3c05887ba91ff 0xb8412a81c0967b 0x2ce435042e185c6 0x2a442b084129673) (w 0x200a59fc4190842 0x54a36ec13b0dba 0x1e1c29841538346 0x14c6322863f0c16)) (q (w 0x12ec299852f0ce5 0x61c35e45318a62 0x124c23546738e2e 0x15fc17f82e09007) (w 0x44c41b810e85c3 0x4e409e8638906f 0x2d0e0c88a2c9683 0x2182423c8470475)))))) (q (q (q (q (q (w 0xa8448b435586aa 0x20b62a1882c8543 0x1c3e38785270e09 0x28aa48bc26912f9) (w 0x15c11d497d8012 0x100409f86dc9457 0x63c0c6867e8803 0x200e2be88028dbb)) (q (w 0x1dbe39e85270edd 0x17f418b867505a5 0xa43dd46758c12 0x5fc351402b8056) (w 0x27b600289ec968b 0xb323ccc13b0f31 0x70c56a828f01be 0x70e0e781cb037e))) (q (q (w 0x26725a3c3350791 0x214a4cec56101da 0x23245174b4987b6 0x28be148883c9193) (w 0x19925a5c55d1265 0x3c403e466590be 0x10c43ee861a80fb 0x3844594b4d8b02)) (q (w 0x2d4621486a2969f 0x2d4e34a81890d5d 0x140a0e6c1cd1461 0x1042518c1bf0396) (w 0x7140e64411869e 0x240609f8900839b 0x131a5aac189001d 0x21ec1644b578342)))) (q (q (q (w 0x2d6642086f08593 0x18bc5adc12308c1 0x1bd43614b5d8f02 0x1cca37acb190d52) (w 0x63c34546738ce6 0x2aba58cc7330e2e 0x269c38d4aaf8602 0x1e9431788d0934f)) (q (w 0x29fc062877c91a3 0x1aa40c4868e94ff 0x2abc3ac46dd8dba 0x21ca3acc9f90c92) (w 0xee43a948739506 0x1b3c5204b5f8e62 0x2d860d289890c92 0x2d8e1e281b10995))) (q (q (w 0x1c5c35e81830d15 0x1f6e3ed815e96cb 0x2d9e05a80db0221 0x1b7636e8b390e39) (w 0x2d3a59cc9590635 0xbec57b4b4f895e 0x25be0f7896e96d3 0x2b2a411c4af1045)) (q (w 0x4bc36d4acb83ca 0xb9c4e74b6b8266 0xe3c4044b6d862e 0x1494391439b8736) (w 0x216642c873c96df 0x2dc64b28a3f11e5 0x1e4e1d683a30f25 0x18ec0b083a90971))))) (q (q (q (q (w 0x118c31a862d0ba2 0x3b40e044638f26 0x1e4e2b0828f13d2 0xa3c148824d105d) (w 0x2962417c1ed1342 0x199435b49e98052 0x1f8420446658d4a 0x1bcc4e086bc8d4b)) (q (w 0x6b432447e18e5e 0xaf415b89ca94b3 0x2dce0388162857b 0x275a014c02913d9) (w 0x121c48849d78afe 0x2dc62448b7093db 0x24825bac26f0585 0x27f25bbc7a50ef6))) (q (q (w 0x15da5bcc3170522 0x267250dc2a91436 0x26c307499d8956 0x26c0af43eb87d6) (w 0x24a04dc0c30206 0x52c08840c3829a 0x8cc0ad414b898e 0x133204ac521012a)) (q (w 0x6c60d8814d914a 0x1c6a0cdc19b02e5 0x157c27a460f927e 0x150c3f2886e89eb) (w 0x160c4ad47e594a2 0x160c4bb890910df 0x13d60f684f49213 0x1b520bcc2dd02f1)))) (q (q (q (w 0x17fa16ec0f101d6 0x12c24adc9eb0f7a 0x10224bbc1390286 0x16e43ef828113aa) (w 0x13cc3ad49d58b4a 0x1d6e2d2833f068e 0x166a5bdc7d9080d 0x15342bb8b7d84d6)) (q (w 0x15da5bfc5a50b46 0x16942d1854d0b32 0x18be31784649703 0x28ca1c7c38f0705) (w 0x271c519c00b000e 0x2e1612787109707 0x109e21386110905 0x2d62241c00506a5))) (q (q (w 0x65c263461192b2 0x122c3cc4959893a 0x1451a4799867a 0x142c1c6805a946b) (w 0x2e1e16f857696b3 0x27fa53fc17f14fd 0xd4a0f0c2b103c2 0x2a645c4c4f312de)) (q (w 0xccc2d282070402 0x8f25c5c4a7142a 0x2e2c50a820b011a 0x5fc57d86a28417) (w 0x82c0f2873895f7 0x27fc57c420b8e76 0x82c19187170406 0x4625c6c4c31716))))))))) (q (q (q (q (q (q (q (q (w 0x15b421486a30172 0x1bcc33585cd0f0e 0x25bc4ff86db00d6 0x2bec5c68053047a) (w 0x82427f83230e2e 0x2e2c10584f70406 0x1af439784c10986 0x1cf450a83330952)) (q (w 0x86c5b640b9894e 0x48c30187050407 0x34c53b87db0faa 0x2a640f686f315f2) (w 0x120c3dd420b83ba 0x1bcc0f68813112e 0x120e39780c101a6 0x13fe465836109dd))) (q (q (w 0xd841a9802d0f39 0xbc449347db89da 0x27be2d189ef14de 0x2f40ab8add15ed) (w 0x5fc4fd86a316d6 0x27bc38b820b16ca 0x1f6c279881303de 0x1cc439b85a30436)) (q (w 0x12a435e872f094a 0x283c27f84c3097e 0x82e54c85a5094e 0x1bcc57f824f1069) (w 0x1f6e279881303ba 0x1eec32d8aff0de5 0x102400280310c4a 0xcfc276836106a6)))) (q (q (q (w 0x82c38284830fb6 0x283c27f84cf079e 0x1cbc25287310b4a 0x2a6425384a90d7a) (w 0xbb45b087168417 0x16f447282d50d46 0x216429c86610ba2 0x83409183cf0e7e)) (q (w 0x143c26787050c36 0xe5c1c68b591012 0x27ec44b868b0792 0x2a6410580b903ca) (w 0x1cc439b85a50b46 0x12a435e872f094a 0x29dc37940b9894e 0x1332105c1dd03da))) (q (q (w 0x25c01d810d12ca 0x6d4191410d80ca 0xd8657c8716836b 0x1f4a241c429118d) (w 0x2da44e744ed8436 0x201454c81e50436 0x5ec2ea47db8b46 0x18cc0af893f16b6)) (q (w 0xf3c09185bb0c52 0x133c578823e8bab 0xb5c29f81dd041a 0x17cc2fe865f0502) (w 0x48c1e7824f0baa 0x1cbc06984a50e62 0x204e25486bd094e 0x140c5788a2509e1))))) (q (q (q (q (w 0x204c37945038b4a 0x1f6c3828a990172 0x14144e98a6e9027 0x166c2cb890d156e) (w 0x2d6c232847306ea 0xa9c59745978246 0x1ac3518815055e 0x17443ef81650906)) (q (w 0x29742cb86350c62 0x14fc2a08859049a 0x168c2ea865f0a72 0x48c39e87370b4a) (w 0x133c0f684a90d7a 0x1cc4253872f079e 0x28ec1954597894a 0xa3c3518265055e))) (q (q (w 0x165c06080c71342 0x1c1440981ed0a06 0x169405c8a990fb6 0x1af4253872f0e6e) (w 0x179c10740b98952 0x88c025838706f6 0xb5c1698b5b08ca 0x198432f85bd0c66)) (q (w 0x299a107c1230a7e 0x9344428a5d1476 0xf3c35e84cf041e 0x2bc411e437b8e5e) (w 0x2e439884a906f6 0xdee2538705094a 0xf9c1ad83870139 0x2d6c23282d70086)))) (q (q (q (w 0x17e40b289bd0812 0x17bc2dd86290c66 0x34c12782810be6 0xdec0ee81ed0de6) (w 0x1af438281230e6a 0x129c39783cf0952 0x1cec39c84a50e62 0xd6e0bf8890813b)) (q (w 0x2740d682f30641 0x24fc06386a286f7 0x1cea1f3c419089a 0x77432c45978e72) (w 0x169427784f3099e 0x77426784f08bab 0x17d432d8a770a72 0xcfc204862b0c4a))) (q (q (w 0x1bcc2a080d30baa 0x169422682b30ae6 0xf3c14884a90d7a 0x129439884a70e5e) (w 0x29bc4ed85548bab 0x16944658aeb0666 0x82c58a45e784de 0x197c2fa86290812)) (q (w 0x179c26785390cc2 0x1cbc14885a50a82 0x21bc08d835a8417 0x14fc1bd824d0e2e) (w 0x189426785d10cb6 0x15cc1f3891b0c56 0x175435180c70416 0x129439885a5079e)))))) (q (q (q (q (q (w 0x12a435e84a70e5e 0x82e2cb809d0172 0x133c1e788b107cd 0x15e42ba891b0a82) (w 0x1cc42d285970416 0x1af4253872f094a 0x110a105c0b90952 0x168c2bb84bd1296)) (q (w 0x13f439c437b8b4a 0x276c1bd854d14de 0x86c286437b8e6e 0xe421f3c09d0b46) (w 0x165e04e85a30436 0x14841c188450249 0x168c1f38597064e 0x27410584a506f6))) (q (q (w 0x27205cc73b0172 0x82c2ff84e9100a 0x86c16f40b98172 0x1f4c17d8ad6824b) (w 0x49453782171532 0x2e4103809d0b46 0xbcc58e409d8416 0x82e2ff89ea8173)) (q (w 0xc9e14689350af1 0xc8a101c5830405 0xdee19082ef13ee 0x2721f3c49b15cd) (w 0x11e425b45978a4a 0x179e3c281608bab 0x55232cc08b15e9 0xbc44e74739816a)))) (q (q (q (w 0x2dd42bc42f18422 0x8cc51c47858ae6 0x12542258b628467 0xee425d44959556) (w 0x1f6e53085fe8773 0x11ba409c1ff11c1 0xbdc4e54815826e 0x15944d8483585f6)) (q (w 0x17d406989bd107a 0x18c432e87df0c6a 0x264c25d4635879e 0x16843d348858846) (w 0x231e04289a89163 0x4c11382631065 0xc6c04d810303fa 0x2d32009c163020a))) (q (q (w 0x2e439141fd886e 0x1d740c281870d2a 0x10de2af87ec84c7 0x2a623f6c5a30a2d) (w 0x4cc30a483383da 0x20cc11c4133825e 0x4c18b48cb8436 0x1df63be83168027)) (q (w 0x3b607680f50c29 0x2512341c3cf0d05 0x48c38848e185da 0x2c4438e48e58ea6) (w 0x1f663ec883c921b 0x25160648935880e 0xebc203494b8852 0xd2e053834a9327))))) (q (q (q (q (w 0xf1a4d4c1a31409 0x65c44343c789a2 0x12740d384c8939f 0x166c4538ad693b7) (w 0xa5c0bf894c93df 0x44c1b7886493ff 0x1542e0436f821e 0x1114225861a80ab)) (q (w 0x30e0a480c2888b 0x5262d382db047d 0xa1a16dc5b70809 0x2d620f5c28303d6) (w 0x2432225c5a3103e 0x2c4c35486c302fe 0x1d0c49d874a8b6f 0xc643e38ab08e87))) (q (q (w 0x295414281488f8f 0x7ac143855b0506 0x199c0d58abc8293 0x183c38c41eb92ca) (w 0x52410c82388507 0x12b44214149850a 0xa16592875c8433 0x1d721bfc37f0a1d)) (q (w 0xfa1decac7077a 0x293202fc00300be 0x14943b2460f8436 0x207e29287048e33) (w 0x169415548438e22 0x272c38c8a6e8557 0xc72155c2ab0e33 0xa9415548658602)))) (q (q (q (w 0x20cc51d42a59196 0x24360f68a3a8557 0x1922152c2ab0549 0x2a0c55242ab82f6) (w 0x108c0648406940b 0x84415e831c949b 0x15e252ac23b05de 0x14dc5584a5d8886)) (q (w 0x203c33c82d316b6 0x1e9409185cb0bf2 0x524146453788f2 0xa365a286bc8293) (w 0xa224ebc1d513ad 0x26520a4c55b0292 0x173a1eac33307aa 0x138411745cf8ab2))) (q (q (w 0x122e27d848a845f 0x8624cac5571595 0x12ac5a442198b0a 0x224e153889294cf) (w 0x267253bc1271675 0x1604500499d800a 0x1ff60c887fc9403 0xf9a4e7c4a9139d)) (q (w 0x156c50d43e78356 0x8ce119860e9437 0xf5202fc1d100bd 0x6ec2f2433b8676) (w 0xf562538a288377 0x252a26bc4d71025 0x113422245e58536 0x15f62be8798888b))))))) (q (q (q (q (q (q (w 0x14021e3c333078d 0x74411645019506 0xc9e2ad8326845b 0x2562086c1d70219) (w 0x12ac19d41d78952 0x7f621c81fc8677 0x27ba2bec4ad0af9 0xcdc1e347998afe)) (q (w 0x4360d1810c878f 0x19aa409c55f105d 0x2792000c0010082 0x4b4410482f81ba) (w 0x235c2024821895a 0xbf417c8a4091af 0xbf642786b685f3 0x131a17cc2f90b35))) (q (q (w 0xa940d446b7835a 0xa9603589c68353 0xa3a115c22b0641 0x2914003832b01f2) (w 0x267c00540f9801a 0x1dd219cc5a30672 0x149434a484f8a4a 0x6a415689fc9297)) (q (w 0x245c19541a99532 0x245e4468338855b 0x56a4acc52100b5 0x55a026c147009a) (w 0x6bc01e41479602 0x19224f2c1150226 0x48c38249ef834a 0x261a514c6bd0e62)))) (q (q (q (w 0x21a423c5a3108e 0x1b224c3c0050012 0x39c355426384c6 0xbf617e86ca9507) (w 0x1bf439182990ee5 0x2ac62928772954b 0x55a55ec2991241 0x29e4398404d809a)) (q (w 0x2b2e0c98b2694f3 0x15342b9848b16fd 0x1e5a0ecc5a503b2 0x1774327448b85da) (w 0x142c11785108bbb 0x11943e582d6845f 0x10da288c3cf049e 0x133c2ff853f049a))) (q (q (w 0x224c3cf8ad48c9f 0x1dd23cbc5a5054e 0x202c16b479f9266 0x11c11081ba8f97) (w 0x1b2a405c2d305a2 0x7aa56ec69b0546 0x24e20f5cab3078a 0x27ea49cc07f006a)) (q (w 0x199c1ea8867078e 0x199e1e78642878f 0x11262248a570999 0x1cc4575c5250ea5) (w 0x45c136811095eb 0x1b9e373815e95ef 0x119420483ab0139 0x203c0638af9879e))))) (q (q (q (q (w 0x22442e687df0b96 0x8ea57dc4a71522 0x27ec0d84b0180d6 0x20f435a880c9623) (w 0x17342dc85cb0bf2 0x2c4e29286ae8d6b 0x17e4406884d1361 0x2be457a484d8cb6)) (q (w 0x203c2538a91094a 0x2be62e687df0b96 0x2be4514852511c9 0x55a57cc4a50952) (w 0x1d3c185859b04ea 0x1ac0d5881902b2 0x5fc5b981630d1a 0x48c37b81a90e36))) (q (q (w 0x12942d1811b1452 0x1bc23a7c4a9093a 0xc7c026815714b6 0xc2c2cd826f04ea) (w 0x1b140d48458863f 0xc7e3ee82ad063e 0x194c03588190de1 0x5940bd892d063e)) (q (w 0x2be43a7835b02be 0x127425285a50b46 0xc7e25484a71522 0xa2c02680a702ad) (w 0xc2c2cd826f04ea 0xab63ee869d055a 0xab40ac8ae50459 0x60c035867f1032)))) (q (q (q (w 0x48c3c0816502f6 0x5660d486a10d4e 0x1f7c23283ab0811 0xab62e585cd101e) (w 0x1a7c09183cf02b2 0x168c18f86a30d4e 0x1294254849d0b4a 0x1a8a0acc4a71522)) (q (w 0xeac201431f9626 0x564063831e88b3 0x12a43fc84a71522 0x1a7e0bf872282b3) (w 0x48c41e884d0bdd 0x17943aa46c58d4e 0x22e44a68123075e 0x1294292869f049e))) (q (q (w 0x28a40bf8afa8d3f 0x1b1434f87310e2e 0x217c420849d0b46 0x12940ac84a71522) (w 0x1a7e25487f90952 0x1a7c362c3091545 0x2a642828af08d3f 0xb0c10089d3047a)) (q (w 0x1f7448f474f84f2 0x12742ce869f0a96 0xa5c38d48198b46 0x13ec54c48418d4e) (w 0x1d3c40c833114ba 0x12743ee85a50b3a 0x1b140ac84a70b46 0x29fa34fc69f0a9a)))))) (q (q (q (q (q (w 0x149439186af11ca 0x1294254809d0ff2 0x56434f874f85ce 0x1d3c2cd469f8d8a) (w 0x1b1424e85a30d3e 0x320acc84302b2 0x8d403481110072 0x55c0ad8009014e)) (q (w 0x1fbc19b80bd009a 0x19c58840698aa6 0x12743ee815b1442 0x8d60ac81a70b46) (w 0x12942ce80690b35 0x12a42d1849d0fba 0x1a32034c159034e 0x13ca34fc71b0306))) (q (q (w 0x78c08c8353040e 0x186c05e8a150072 0x11140f284cd112e 0x129c2d283391532) (w 0x168c24e87dd094a 0x1a41868159034e 0x166c2a882348073 0x168c0ea830b0176)) (q (w 0xce2034c159093a 0x169419e84490582 0x16741cb87dd094a 0x5640d3844d099a) (w 0x168c24e859b0a96 0x127449680690072 0x16942c98916846b 0x2d6449e85fe86a7)))) (q (q (q (w 0x12941a985a30672 0x1a401c844d099a 0xc340ac81a7093a 0xbfc3cc4039846a) (w 0xe424e88cb0436 0x1d544bf86a68073 0x2a2a034c7410e36 0xa3438b41598abe)) (q (w 0x5661598158846b 0x168c146c26f16f9 0xd4e558873c861b 0x1f7c20383a50f21) (w 0x11262e4863b0b9a 0x152e3af818f0d2d 0x188c3ea86190809 0x164e035894c8aa3))) (q (q (w 0x25721aec35d07d5 0x2a3c54389c501ae 0x49c36a43eb9166 0x8241b8459b82e6) (w 0x1a540c186c88413 0x2d408843718e46 0xf3c31a8b5a8b3b 0x18d62a189b08c33)) (q (w 0x4b42568a7d1169 0xf3c09184648d8b 0x1d3451e87448e83 0x80a3a2c4db09aa) (w 0x1a7c360474f8c16 0x1ac452486ca8d3f 0x1aba358c7490eaa 0xd6e36488e506b6))))) (q (q (q (q (w 0x1d26490877b0f01 0x224220ac0050829 0x1ace35986cd1642 0x162a24ac0390929) (w 0x105218ac3150a6a 0xa4441440e381c6 0x143646c850c8a6b 0x14b629685330b1d)) (q (w 0x5da299c4390995 0x2040c9887f144e 0xc04182800c8b1f 0xc40bc89148ef7) (w 0x7b427a89d1005a 0x10343c2402d8abe 0x12a44dc44ef89de 0x12a40ba4799832e))) (q (q (w 0x67c54747dd832e 0x1fbe25788e8833f 0x12bc078819502ed 0x21360ca87ee9033) (w 0x28e21e3c1ab078d 0x14362c1821b0a1a 0x4de2c2813711b5 0x217e1a38421080d)) (q (w 0x15d213fc29b04fd 0x168c10d82df114e 0x160c49342df8b4a 0x86c2c188a6916b) (w 0xacc2ad828a914f 0x23662a783fe8517 0x10da46dc5a31291 0x37c4d048e984ca)))) (q (q (q (w 0x247e17f8a38922f 0x292a493c1a50d9d 0x6a43fd494983de 0x25fe0be8b7292bb) (w 0x297a000c00102bd 0x239c4904a21849a 0x27b41e448e785da 0xe542ac84a7168e)) (q (w 0x168c17b834a93db 0x4a409381c085ef 0x238623c88e08697 0x289e23a84770fed) (w 0x2c5c5918aaf0d39 0xc7410d8a52947b 0xbd617a857f0352 0x1bf2524c21113ad))) (q (q (w 0x28da525c6af0192 0x2b8a51bc6a90192 0x31418f44e389c6 0x296e134825694a7) (w 0x14ca52ec4871225 0x1ad40af4533894e 0x48c5828afe94fb 0xd8c2794a7f81a6)) (q (w 0x1fa63f4866a86c7 0xd8e2ab84fb06c5 0x10ce2ac8433128d 0x1da2543c13f0bb5) (w 0x86c4b482e305f6 0x86c3b7898d0b06 0x1da44c3889e8ed3 0x2145a04a8b8436)))))))) (q (q (q (q (q (q (q (w 0x1fc09786389547 0x1da455180511516 0x74450784fe8c73 0x16e02d89591512) (w 0x174431189930cd5 0x264e06986450c76 0x19aa507c215108d 0x34c0358af11536)) (q (w 0x8ac4fc8a449513 0x288c50f4a8b847a 0xaac58b8a3d0302 0x287e259817b0dea) (w 0x13c4fd805915d1 0x1402027c3c30706 0x16942608a570072 0x9408c4059942a))) (q (q (w 0x24f42aa82750226 0x16945498a5700b2 0x285426184c10072 0x1c0f78a3a804b) (w 0x9416082b915a2 0x84c1bf40598982 0x21c4e342138b46 0x16425489cb0426)) (q (w 0x169419a83c9072e 0xae42608ad10072 0x1402012c0250582 0x169450a8025066a) (w 0x271a012c4c10072 0x22c0aa4059811a 0x44401789c701fa 0x15bc27f8a4100b2)))) (q (q (q (w 0x130c25f84a90b4a 0x130454c893d004a 0x21e25382b30572 0x2ac00680590221) (w 0x12fc04383ff07c6 0x12940128ad10986 0xae42608a99127a 0x1ec2e04059894e)) (q (w 0x21e25285a3045e 0xce404384e91475 0xcf402c83fd0ae6 0x2b4425285a50572) (w 0x24f401283c3078a 0xce202cc4c11532 0x2a6449e84a5138e 0x15541fe8119011a))) (q (q (w 0x13042d28a930072 0x21e261802500b2 0x2a4c043854f13f5 0x130456885a500b2) (w 0xd6c3914025804a 0x129c2d28a9480b3 0x21c10a851c810f 0x81c43983c9071a)) (q (w 0x2b442d1887d0aaa 0xe42d283350982 0x3e4161408b942a 0x23625384a90b4a) (w 0x2a2a07cc4a50671 0x12942d1881d00aa 0x3f62608ad10986 0x17e2e0805500bd))))) (q (q (q (q (w 0x27e407c80fd0641 0x24342ff40f98986 0x744161805f045e 0x9426184a50b46) (w 0x17fa02fc0f90116 0x256425385a51712 0x17c04682070402 0xcd404583c301f2)) (q (w 0xe425285a50b46 0x17e01284c115a2 0xffc1f180af02ad 0x130c25f84a513f6) (w 0x129c135826d15a2 0x22e260805f04de 0x130c25f89e30791 0x15cc1b4826b04da))) (q (q (w 0x13042d2805f04de 0x7b4467405f8116 0x17c2bc8a570292 0x112a045c5a50982) (w 0x23601c84a50466 0xce402a881d15ad 0x168c453879d0436 0x17fc27e84e9094a)) (q (w 0x15dc2bc808b011a 0x1562d284c100be 0x259c14f822909b1 0x11f418b858b0632) (w 0x1b9c17686790c06 0x5fc1e785cb0b92 0x1644728711018e 0x1c8c35787530dca)))) (q (q (q (w 0x2a4429287f90eea 0x12a401c84a700aa 0x17c2bb8541004a 0x129404e85a50982) (w 0x9602f84c30646 0x156340817f0cfd 0x1540c481830d35 0xa4452f8aa480ab)) (q (w 0x22545bb824d1532 0x14943ba88e50e22 0x2bac4a580710306 0xe401284a5013a) (w 0x12a43fc809d16de 0x133c0388a7e80bf 0x1d4c38886950dfa 0x12942d1852516b2))) (q (q (w 0x2740d484a71522 0xe4261805f10ee 0x1a2a02fc4a90ff2 0x2c2c1b8408b9296) (w 0x14e433085d10cd6 0x143435784cf148e 0x2a44455805f0dfa 0x12a401c808b094e)) (q (w 0xf3c292808b00e2 0x14943b984a71522 0x85c45a408b804a 0x22c2528aea811b) (w 0x3e625487f88117 0x1ac570408b8116 0x3f65b6884b0c06 0xdec5b283610e2e)))))) (q (q (q (q (q (w 0x9426185a30436 0x1af42538a9100be 0x22c39b86f30952 0x17e02f88cb0117) (w 0x5262e486030405 0xe42528a0f0895 0x48c17682d28427 0x239417682d4842f)) (q (w 0x143c404820d0e22 0x2f45b080950e46 0x18a424186af009e 0x14e4330865f0b7a) (w 0x1dd43b98a47079e 0x27ec29287470ea6 0x3e410984cf09ba 0x9402f83c3013a))) (q (q (w 0x12942d184bf0986 0x202a012c039094e 0x13e0fd824f0526 0x58c1d783a91141) (w 0x17e06384230892 0x2561dd85f116e5 0x7ee42c8a790c79 0x22e263808b0999)) (q (w 0xa22109c2210631 0x74c2d2826f09c6 0x137c278422983aa 0x8ce2d2832b1482) (w 0x241216ac0851031 0xcc43c4319832a 0x1425785a702f2 0x27aa019c08501e2)))) (q (q (q (w 0x504001803309a6 0x27aa019c4af13ce 0xcc09c81c50282 0xce13c8909027a) (w 0x26ac4ad814f14cd 0x86c019898f095e 0xf6c49440338b06 0x6fa0a0c13b0b02)) (q (w 0x5e625789e7100e 0xc7a1adc86b0475 0x1f43714369831a 0xdfe341889086f7) (w 0x7a61a881e909e5 0xcf41c6c399017d 0x26d432c89908787 0xf0c19b843107f2))) (q (q (w 0x273c26487dd02e6 0x65c254812d0912 0xf16040823c8787 0x9455543e383ca) (w 0xf9c45241b18362 0x2f40a88aa887cf 0x19c047814c87f3 0x265a047c03b12ca)) (q (w 0x24e411e823b10d6 0xfe4088414d9466 0x125a1fcc067114a 0xe5c4c043fd8356) (w 0xbfe01c82ff13b6 0x1c921ffc11b1605 0x23542b4444b8a96 0xd8439e87170907))))) (q (q (q (q (w 0x120e14c8482892f 0x7613e801d04f5 0x2e15a82bb0015 0x184a25fc3091305) (w 0x149458744c18d9e 0xda458444c38e2e 0x130c38e44d3893a 0x130e24e84bf09a6)) (q (w 0x1fbc43f807d0da9 0x12bc1bd44d3895e 0x12bc0bd89050fde 0x4f609e899886f7) (w 0x73e0e7871f12e9 0x95a03ec4af00f9 0xae4117426784ce 0x15042678577111a))) (q (q (w 0x117c4d88aff06ea 0x16942d1880f0cb6 0x8be2568731079e 0x9cc089816b0945) (w 0x12b405d89470a9e 0x5342d285770952 0x15e40408a25135e 0x1ca400f414d8b4a)) (q (w 0x13662a186428947 0x13763a9852515d9 0x26244f786cf0671 0x138e5348a4a89bf) (w 0x210c4b68935128a 0xa4410384f3067e 0x29840f28a130646 0x65426f85a50cf6)))) (q (q (q (w 0x12a425781a91522 0x21ec19c44df895a 0x12b40ca864909be 0x20f226fc1950ca6) (w 0x13c637c870b0192 0x1f7c31d88ed0805 0x25ea27fc6310c5a 0x13fc22f83a30756)) (q (w 0x26bc4d143a3879e 0x112c040896f00f6 0x3541bb444b9242 0x18b441e845f019a) (w 0x1d9c30183cf0faa 0x106c3f986e90896 0x12bc1d18421083e 0xe8a1bbc4a909be))) (q (q (w 0x137c1bb87250842 0x93c176882c86ef 0xddc37c871d0ebe 0x137c25482a70572) (w 0x8ca225c3cf0522 0x37c0f68437121a 0xddc56440df855e 0x20ac57f42338952)) (q (w 0x7744b58377934a 0x85442384cf1476 0x12bc54884ad0672 0x112c06f82330582) (w 0x8ce2578a910522 0x2b22153c2a701bd 0x213c254823308f2 0x18d2119c4ad15d6))))))) (q (q (q (q (q (q (w 0xd6c51d444b8f82 0x1f121adc081135e 0x2c64345892113c2 0x1cf454282b906b6) (w 0x1cfc53c82ed0896 0x1cc439987170de6 0x12b415382330e6e 0x2a4414884df0952)) (q (w 0x8ce421831f095e 0x27740ee84cf06ed 0xce43a986fd1476 0x2a4414884ad0a4a) (w 0xb0415c82b3095e 0xa9e11988431626 0xdde0f68a3b1395 0x22242ce42af855e))) (q (q (w 0x13cc042816f0382 0x26340c8823d00a6 0xb141008207040a 0x137c06f84af0b4a) (w 0x8e4282850281bf 0xf761f783dc858b 0x73c06b81270165 0xf7425782c503de)) (q (w 0xc34132859904da 0x12bc25685a301be 0x2ce11982a71626 0x2bba0e7c421003d) (w 0x26bc0a988b700ba 0x1de457b405d8102 0x9b402e816b0186 0x176040873704d6)))) (q (q (q (w 0xec02e835b1465 0x2c6404083e3093e 0x139423981cf02f6 0x1b6425687310e6e) (w 0x12a426f87330e52 0x17418680de80bb 0x1762578a910e7a 0x18144968473045d)) (q (w 0x2c6434582490636 0x12a428f835b088e 0x1cec26f87170e6e 0x2a1415982b90de6) (w 0x8cc05986a300ba 0xa442578a911086 0x2ce2d1812480bb 0x32061c16d1095))) (q (q (w 0x96417d8a4113e2 0x2cc53084af0b4a 0x168c06182e305ca 0x27c453540c38fa6) (w 0x2cc06182111482 0x17425785a514c2 0x18ec311845880bb 0x2ce1e784b70f92)) (q (w 0x175c33181bd04bd 0x1d141a08a27065e 0x188c33e8403064a 0x2a441e7856309ca) (w 0x30e23b847508f2 0x246c52083e30779 0x169425484af0af2 0x37c27e8afc81bf))))) (q (q (q (q (w 0xee425d8775124a 0x11cc23c80c30c76 0x12bc54884ad0166 0x149447787748167) (w 0x2a44059821113ae 0x1d743a984af122e 0x2ce29284a9095a 0x169440d81990299)) (q (w 0x15345248afc8187 0x86c2df884681bf 0x1dd423c84b90c76 0xf3c292854101be) (w 0x2a4425483bd15d6 0x30c56484ad095e 0x2cc20c8577127a 0x2ce25485a5122e))) (q (q (w 0x37e2a68a4914dd 0xb9c10d88a71169 0x212a092c5410f8e 0x24f44ca8889010a) (w 0x37c39f414d895e 0x37e39d8249024a 0xe6c00f82f914f1 0x1064223821b0722)) (q (w 0x1cc440d80df0aee 0x7a06fc7290db2 0x1ca436c873114f2 0x7c28c8a08803f) (w 0x2b3420c844714de 0x37c34580810186 0x2cc3998717029a 0x16942d184e51036)))) (q (q (q (w 0x245c54884df095a 0x1e7200fc4af0952 0x1142059c08503de 0x20744ef838302d2) (w 0x29440281e5148a 0x35c4c7896905ca 0x86c4f581c512ee 0x12bc25685a3133e)) (q (w 0x7c05980c38952 0x7e2d18917027a 0x15e416f8ad907ed 0x30c4bb87ff0aea) (w 0x79427481ef037e 0x267c10d89eb100a 0x4f425784ad0b4a 0x5ec2d184a9122e))) (q (q (w 0x7e02e831f003e 0x3c371818f0da9 0x35406686568167 0x18a432e840915fe) (w 0x17f42fd83790756 0x93c1e782d70a22 0x3364e68afe8187 0x57457684ad15d5)) (q (w 0x37e0e289d081ab 0x230a092c21d1345 0x10644b6893f049e 0x5bc06e8124829b) (w 0x2d40e0412581ae 0x1740c881131376 0x666092897301fe 0x1b6c0db86010185)))))) (q (q (q (q (q (w 0x15c09380c38da6 0x13ca02bc20d0236 0x20411b810f0412 0x16940c889af016a) (w 0x8dc57889bb038a 0x222402b819102e2 0x12bc00f8a9109ca 0x6644b6812501aa)) (q (w 0x25cc07f805d122e 0x2140f7823e803f 0x35600f823a80af 0x75401380bb0739) (w 0x9c56f89ca804f 0x20dc11c816d0106 0x2634040816902de 0x17400f805701aa))) (q (q (w 0x169425789f301fe 0xa5c3a7862a803f 0x1b7438e86f9146e 0x286439940279522) (w 0x176142852500af 0x20e2d289f306ed 0x14c13280e9051d 0x16940f689fd0fa6)) (q (w 0x4962578a9081ab 0x35625780d50105 0x3a432783cf09b9 0x7b43e980530a06) (w 0x19f425684af02ba 0x1b741de84bb0c76 0x2c2425484df003e 0x24c406a40e98952)))) (q (q (q (w 0x12bc092805d01d2 0x25e2074c4a9003e 0x4ac40281e5106a 0x49625785a513e6) (w 0x188c4ea832d09c5 0x12ec127863b0c7e 0x13a41de884312da 0x1b742d281e50f0a)) (q (w 0x25b406684ba82d3 0x2bc426783bd1086 0x1b741e78169047a 0x17b425d40cd9522) (w 0x1a3406483bb107a 0x2bb435388410e12 0x57409280cd0dee 0x12a400f86dd095a))) (q (q (w 0x137c07484af1522 0x15c2928b24819b 0x1a40648550824b 0x18ec3088a910dee) (w 0x2212034c63f0f0e 0xeec25d80691496 0x235a034ca910a4a 0x1a64313816988e6)) (q (w 0x1a241e788ef0192 0x1a434686970d0a 0x184454885a31626 0x73c0b481fa80d3) (w 0x1bcc39e83cf0192 0x1b6439487170d46 0x33430880690e62 0x12b42d184e5024a))))) (q (q (q (q (w 0x2a44254801f0dba 0x1a626f80e9095e 0x18ac01385f509e1 0x1be438e8297146e) (w 0xa12013c6a91522 0x1a439980270a4a 0x12a426f801f095a 0x1c22034c4af01d2)) (q (w 0xa0c420883d0406 0x17d430580c9110a 0x12ec31d86230c8a 0x2a444b68027063e) (w 0x106426f86dd095a 0x7c2578069077a 0xac406a40278952 0x1a422a802713fa))) (q (q (w 0x9e254801f095e 0x1a64a481c513d5 0x49c4aa80c30dc1 0x5c44dd811b0256) (w 0x12bc54884ad0326 0x25bc040823b041a 0x1372061c02709ca 0x10644b6824f1276)) (q (w 0x2d7c25d40cd9522 0x1d0c49d8641134e 0x25b441e824f0be6 0x210c5488a130c22) (w 0x210441f875681ab 0xc7a074c71b134e 0x93c074893b0846 0x3545c08b0912da)))) (q (q (q (w 0x5742678505019a 0x12a425688431522 0x164413b40cd895e 0x16c285830b02ae) (w 0x5ac06085a3019a 0x19c1c180a90142 0x29ac17b84ad007e 0x3ec2d289f307c6)) (q (w 0x8ec0b3896f045a 0x30c4da80270102 0x137c00f82c7095e 0x13ec24f88da80b7) (w 0x16c4ac84ef0616 0x29ac03382f7019a 0x8ec07d822d007e 0x30c060816712de))) (q (q (w 0x12b42d1808107c6 0x169425789f309be 0x1d7a01fc027003e 0x2ae401f405b8eee) (w 0x237c013c0270102 0x9c2d340c38afe 0x25a452240cd8afe 0x183c0df84e10272)) (q (w 0x7940f784eb0436 0x2014061857f027a 0x13ac28640c3819a 0x27cc41a8a38819b) (w 0x30c40281e5019a 0x3360f2823c8187 0x35619984fb10f9 0x2044b7834b0475)))))))))) (q (q (q (q (q (q (w 0x4a43fe8a8081d3 0x9c4e285a116c2 0x8e011814a81f7 0x4963b285250e6d) (w 0x4ae25284891415 0x4e614c84210a61 0x125207ac0f50829 0x48c317413d824a)) (q (w 0x132c2db414b8f02 0x5a60c3872282cf 0x24120b5c7f50809 0x694191416d8322) (w 0xc07b810b02df 0x4240b7410b8352 0x4260d4800301ee 0x2a0b8c12511ed))) (q (q (w 0x694084811900c2 0x42c0d4800301ee 0x41c451400b824a 0x6a400180f70016) (w 0xc49380f68017 0x25f400581710352 0x18609283c68017 0x3de09289ef1395)) (q (w 0x41e19b837d08cd 0xcf2084c1ad1101 0x4943cd410b824a 0x5c6092878a8233) (w 0x219a0ccc1250f69 0x49443441b7824a 0x7ee09288ac839f 0x2292108c1250885)))) (q (q (q (w 0x494006422d824a 0x1e0928006801b 0x186a117c1250919 0x4942234233824a) (w 0x8fe092849e846f 0x24a212cc1250655 0x494177425f824a 0x9de0928a4e84db)) (q (w 0x2aca141c1251555 0x49428b428f824a 0xb160928a6a854f 0x28fa163c1250bd5) (w 0x4944b242df824a 0xb960928b8285c7 0xaf2177c1251465 0x4940d842bd824a))) (q (q (w 0xbde092857c8363 0x1fb217cc1251069 0x4941ea430d824a 0xcae09288b0864b) (w 0x2952196c12506dd 0x494522432f824a 0xd6e09287a6867b 0x7aa1b7c1250889)) (q (w 0x4943bd41eb824a 0x21e092808686ef 0x10ca1c1c12516e1 0x4940a04391824a) (w 0xe7609283c28283 0x23a1dcc12507cd 0x4941fc408f824a 0xf0e09283fc8777))))) (q (q (q (q (w 0xaba1e3c12510c5 0x32413f4125824a 0x40c1ae810484ff 0xc542b441038716) (w 0x27bc4c484c0855f 0x262407b4315834a 0xbe451c40f7924e 0x8bc098815685f3)) (q (w 0x1cb4292872886bb 0xf76256890087ab 0x11aa1f3c4730969 0x58a0fdc37d03f6) (w 0x24721f7c5d1153e 0xbd438e43f9835e 0xf2426443fd8ec2 0xe4443813d05fe))) (q (q (w 0x1fac49b42ff893a 0x16dc35086f1018a 0x1c0c38d895d02ba 0x1cc09081608813) (w 0x2b2c43f86d480e7 0x232c388441594ee 0x15ac2a284d68867 0x153c08544438ada)) (q (w 0x6d459182bc888b 0x1ad40b244478d2a 0x1bf422380d300e2 0x1fe4548852511ca) (w 0x129425484a7013a 0x287a223c2cf0352 0x32225c17b123a 0x1ec4b789a30602)))) (q (q (q (w 0x1ac1528b1d162e 0x14945b981630d2a 0xc7459a8238854b 0x20f4140829103ba) (w 0x172c2e685f90b72 0x149437e824f054a 0x69448e42a58352 0x149437e80c50d5e)) (q (w 0x1d7422582a50352 0x1fe42238a990a4a 0x77403587e8854b 0x111e10a8a3b0476) (w 0xc741808309160d 0x111c536444b857a 0x93c53e844b0246 0x6a454c82a50de6))) (q (q (w 0x1a9c1488592854b 0x8544f78b2b0476 0x2c6c184867a8897 0x1d4422582bd063a) (w 0x29f447281230a46 0x57a225c2cf049e 0x12a436044519132 0x1a9c4d3817f0e96)) (q (w 0x5f435d44558e36 0x15602a86a10d12 0xac40f3832709e5 0x11420f3c4fd0b4a) (w 0x19b41e043278246 0x4b41ad43c1831e 0x117e25288fa88b3 0x1cec01385270ed9)))))) (q (q (q (w 0x156c158825a88cf 0xb6013802c891b 0x74c2d2812504b5 0x96e2928b36824b) (w 0x2932211c4230975 0x12562e687df074a 0x127e25d89930ff1 0x168c4f588451331)) (q (w 0x212a26ec5ff0983 0x138633584df80d6 0x11cc2438ac50eb9 0x15741b288f489c7) (w 0x2d9c102811286cb 0x81605a843b034e 0x1cea046c2fb0119 0x60431e42fb91ba))) (q (w 0xf1c3b9875d0536 0x13ae2398419087a 0xc72277c8030ee9 0x298457e44f184ce) (w 0x17fc27882531002 0x9ff 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3189129079498663883898924197570815714727706630),(3,98967590600839),(5,869281599635734667),(6,98967590600851),(7,657604719695413264),(9,239478555724302879372056982676053456799775627191435274),(14,93702598165047054264844328),(15,127008559587481),(17,37389040611236039140439502920178909327),(18,15101321425),(19,15503974559),(20,9076798003243572650119),(21,9076635854410903314567),(22,1040455773099319455),(23,1237127),(25,968376734893293623),(27,65289410570967669760229511),(28,16980386015),(31,127008559775903),(36,277328793864097631546246447120),(38,544759510679549847462653100178),(39,777456570215056156365320282161),(41,1360011),(42,864778000075456545),(43,1008923974476439630),(44,708167596012793995239099334743),(45,9298276029017134923869),(46,123159664853081),(47,29319661214943689786515481),(48,123709958054033),(52,8523377649586715893898),(57,10551947481160811274251),(59,193138594659002634868287946758),(61,1187979),(62,968361891486376071),(65,8523400182430743036072),(67,8523409194577598709928),(69,8302025743846790660240),(70,102816552485037),(71,8301755493232048971913),(72,999887088878010507),(74,29319845682366284872990737),(77,708186330525489717430808944659),(78,15101321294),(79,111838108835818465202454612),(81,990895282853142668),(89,67706930105748257946779681),(92,12953542801),(95,549711876184927797274559578252),(97,1040449174217523359),(102,15503532174),(106,9298280544712263401673),(111,74357461265923337578692742),(113,1107987775196700807),(116,127004264587409),(118,968374535333167216),(122,1108003718316875911),(123,1581209),(124,15101321246),(125,621515723083419389081572040857),(126,5071065441870167698064956276867103),(129,209530010150096005081521412084636491548285924710367238),(131,9224371956933029707981),(132,1013431976446238913),(133,14228750536),(134,8301971683608227946641),(140,119311240405195),(146,8523400167037580157081),(149,123709756686523),(153,102814740168816),(154,120406926213198),(155,120409476784306),(156,36574175444400187866800160),(158,139103321661585),(160,8523382168580378509459),(163,623988277804297955955711361172),(164,1292635901755064352),(165,27506087995559712257204246),(166,65590940738811861810855958),(169,6936669410179979288716),(172,1121523313090437255),(179,549710667111678345793808564257),(180,864752707616120863),(181,240186967199498103152007438358),(182,122056462246027),(183,12953518233),(184,119311441690777),(188,7932852140254388469906),(204,9224385467731911377050),(205,8191223650876633850006),(207,1013431972620615825),(212,1581239),(216,1013430876128878737),(218,123708011643025),(219,123709622509772),(221,3689583026114675408906),(222,23757373539),(223,91819019944070),(224,94018043199622),(225,614092615507828886501460099206),(226,124804368777350),(228,14905419600110310195234),(229,92918531571846),(230,1135044554849861766),(231,609134509523300706304889806998),(235,139103322177695),(236,76473745609628126824562869),(237,3579064710499651502097),(239,1324114368224616454),(240,136904164434089),(241,11342585991),(243,9187519002831188582569),(244,9076843046386672148615),(245,1121520017172856977),(249,1035927981128999046),(253,5071152112789361035923291163017354),(254,9335065932174169153751),(257,1441254689458290720),(258,8302003200008184316051),(260,128102769434758),(261,126458468458634),(263,29622040257317884276391967),(264,136904298930380),(265,11806208974138261200928),(267,94905288935630121780789279),(268,990912328639144095),(276,1103504516534673574),(277,106114483224718),(278,123709622419609),(279,14832853192),(281,1139547060267811016),(282,864778000074915873),(283,136903761952921),(287,16980353224),(299,102266796671155),(300,98968060395688),(301,1117015867252219983),(303,75566387108082907220230294),(305,1008909131472306209),(307,103916332564659),(310,106115557187752),(312,123324084749819052225364018),(315,74357129256082150528745622),(319,11437526309087280939033),(321,1013431976714248337),(322,1008923974476628057),(323,842273747645841542),(325,1121496924475826326),(326,1139548159443673269),(327,1121520017173250208),(336,11806461178465904492561),(338,616561544299717706107005952022),(339,123709957546129),(341,12953428001),(342,86743785256629311283347478),(343,63145956778113885530151118148204986424),(350,136902151184556),(354,98967590625448),(355,9224371956382132928666),(356,74960522092585458615976088),(357,37783396384898949862441016),(362,118210453299335),(365,4280040989702083723286),(366,7932964730244871307328),(367,123709890961623),(368,9334894775043001237638),(369,15101305032),(370,12080971918),(375,98967590600846),(376,137451907014829),(378,16980123835),(379,9335038901779036364947),(380,1532072),(381,10552042030914395652113),(382,9150449851754554531870),(383,1139534413333528729),(385,1139516820744831129),(387,1139535513248047272),(390,138003810033809),(394,106113476534302),(396,122058743996555),(399,1245208),(402,1013428127618662560),(403,27505276271257128777539606),(404,15503941847),(405,1112512817716789402),(406,66800678634040638034854036),(407,1121502422638067854),(410,1135044011805515977),(412,1004422575752052904),(413,1139531116678127770),(414,98967590600871),(421,94018915754118),(425,2031736),(426,609136020754371208081289920646),(429,1126023616598900890),(430,8080574727575089348755),(432,1116998272918601785),(433,1121523315372531878),(434,8523395679382079324310),(435,113648325319798657569914936),(436,83569393803297),(439,139103322185881),(440,864777999538323489),(441,65289669010057027776749704),(443,106115557032083),(445,8265109706362669760545),(447,36573363742594709521121305),(449,1040455223880687831),(452,32946106614362808659296262),(454,4503239689708736503361297464901784),(455,121510666264714),(456,9335174015815440072885),(457,111611974123661),(461,14832738491),(462,8302021240796919095448),(463,968361341193633816),(465,37782510945688660766023759),(476,8302012198961101832337),(477,68007981000559694225449096),(478,15033565265),(480,34155733486830477442940945),(481,123709958062225),(482,11141374097),(483,1013431426891849943),(489,9076798001594171072659),(490,67),(491,1139532766213939354),(494,1126020867819823243),(495,75566055066689030155616402),(497,127004935708817),(498,10884029392041627942946),(499,1585388571379564624),(501,999887088878035089),(503,1950149900264267798),(504,134704537428114),(506,616568497505045712391198146712),(507,138554908549300),(508,136902150922385),(510,1008909129190473792),(511,9224362949182877229083),(512,8080642278820653785222),(513,1540281106246066246),(516,554663031141406837847166861343),(518,14564253847),(520,67103352950441143818174599),(522,8191219160471481491520),(529,12986944724889504055321),(531,20605062413339159549062761540888313881),(535,1116976276981882958),(537,12281839674),(539,127005875388566),(545,62476170250782487533876831007606669346),(546,1121531011081502901),(547,52289251679527006711832598),(548,710606902247952746125117874198),(549,616560033141997329258404634646),(552,18136064199188913963876374),(554,8228229747156544340001),(555,614086269754220188250242482320),(556,1126023616598900895),(559,16510623963),(561,29319845736435318991872026),(563,14966579312),(575,122408351372412926619615298),(577,36574286156377732552253472),(578,123709756719309),(581,37782916774043986778521632),(582,136901681406121),(583,11141374091),(586,86744006617557646042390553),(587,614076294640027436117242904608),(588,139101174341792),(591,391218372112324635751839359008),(593,2069045967748743301938437417091104),(607,16980123681),(608,1017936125963493558),(609,139103053217825),(616,123709958062293),(617,7932964730795164049472),(619,277330306866150144393750085666),(620,4612231001816558919705),(622,1035950524472975542),(623,1531919),(624,10552379831124628865055),(625,871586260369445574250269958176),(629,36724365768592464933563436876993650713),(630,15503679671),(631,8191340772504491753584),(632,869296995013410995),(634,127008761233591),(636,13282160193960348811304),(639,68613661535105056559489136),(646,16913285307),(649,2535581007851665260734022372622370),(650,1878069771875745852),(656,138554371571884),(661,4612231016111217016920),(662,37783101264017565484982304),(664,36574175444400737622622240),(665,1121520016703488160),(666,458065623187141105205698052118),(667,309514329630048393312789061646),(670,1666395639909113906),(676,203426094538802),(680,124825907809688310046449686),(681,136355885252788),(682,138554908508340),(696,15638143161),(711,999917325447733382),(714,16443482301),(715,15101321329),(717,549703411785724602656039682112),(724,14351864145614343323654),(725,1666400589724663858),(726,14499438098204019736582),(727,14315123789751604543522),(728,14942159955973048975366),(729,15089733908562725388294),(730,123616834470152191827386402),(731,1008911880251703329),(732,3449143),(733,3514655),(734,3547451),(737,3514649),(738,3547417),(739,5821668117791996939387748397580320),(740,3383583),(743,1121530462063755417),(744,3547423),(745,14499591230488700059682),(746,12987070831177367224352),(747,3187043),(748,3186983),(749,999887088878043275),(750,2957667),(753,10884029409635961733186),(754,4464503917492159569945),(755,19647110820264355939172366),(762,3547447),(763,3383611),(764,3416379),(767,1884387),(773,3547457),(774,14942313105852063088706),(776,1116998272919207993),(778,80273610948720),(779,15052993570294320398402),(780,36573400654127493898756127),(782,1008911880251637793),(783,3383631),(784,3187027),(785,3383639),(788,3514711),(793,3514715),(795,127558852821175),(796,136351992373368),(800,3514721),(803,1022417731398590602),(804,12953428128),(807,1666456668978987090),(809,16980123808),(810,33853944717761840547381292),(813,3416435),(814,3449203),(818,963870386419859479),(819,4464634533428104454169),(821,10551929453568162258958),(823,35062206468091818094813210),(825,1008911880251097121),(826,8681480432176133911903036615426074),(828,3416445),(829,1135044010798751913),(830,3383667),(840,810742502202146832),(846,810742502202212376),(847,8043645194136902647841),(850,1292580927314640918),(853,1004403333560213654),(856,846825948315760488369074667608),(857,5801393134317497642352485331558432),(858,10589300325476649353238),(859,1013431976714764481),(863,127008492970167),(866,120407261962375),(871,106114214789273),(874,864771402066083904),(875,137455665471710),(877,80273610948686),(878,1008911879848984609),(881,1008886590141939808),(885,17833722122367609568706582),(890,1008893188151312417),(893,106115221364881),(899,9150593984536695742522),(903,15436562490),(908,12081004712),(912,15436611648),(917,139103724880055),(924,8117288053045246189708),(928,12765556774406822780959),(932,309512515282083774287235506198),(940,1121519465470885984),(941,574471886302310373981977960519),(948,136351992463480),(951,16644882552),(952,16913318012),(958,19647258430245742634549270),(959,1117015863091658841),(960,10551947470165694996502),(961,12987052816778589241376),(963,3449209),(964,1135044560219250890),(966,26599578134303431016497166),(967,36574286124865180886564896),(968,12986944725439260139551),(969,7932924208294927843466),(970,1697889498870243350),(971,1004403334365520010),(972,123707340349587),(974,12550717582),(975,135254829400176),(976,86441553801713007995387935),(977,8228076619821613260947),(978,10551947470165694996494),(980,123705729663121),(981,968374535870169230),(982,11437526296992653131814),(983,10551974489564368805902),(984,2629947),(985,309514328670813196232205615135),(987,1121523864993988761),(988,19647258394216945615552526),(989,9076635854412245549202),(990,137454457438423),(991,1013428124329910414),(993,29319845722916825407553568),(994,1445708812874547232),(997,17833722122377505911652378),(998,18136064199188363872485390),(999,36574286156395326617550880),(1000,33853022344527157685223464),(1001,15503646890),(1002,3383607),(1003,37783396371375504784556064),(1004,1544767111539646486),(1005,15235244201),(1007,3449175),(1008,529893348768457662137108791310),(1009,26599578080260235488075790),(1010,37783396384898398025883670),(1011,2547999),(1015,118208238706835),(1016,1396148323769171990),(1019,14315123807345938333762),(1020,1294366),(1021,1572928),(1022,122056462246035),(1025,1139532766213980314),(1026,1532070),(1028,15839346875),(1030,1414163272303042586),(1031,3416411),(1032,1558296054712688666),(1033,571983612040409045366091284506),(1034,9224362949183415075003),(1035,15436333086),(1036,968380033428209799),(1039,12483174458),(1040,120407194804374),(1041,118208171557017),(1042,120409073991835),(1043,37783211921949166198521888),(1044,227808473500905415388657041430),(1047,999886538786676871),(1048,119860996235419),(1049,1499303),(1051,455612715245090992391564951686),(1052,828762947891413043),(1053,4990044759108075033841701747089430),(1054,1396148323836420118),(1055,37781330205429911982964758),(1057,1523770),(1060,9529810983),(1061,1532046),(1062,118210453299347),(1063,16912449615),(1064,1139548159443697781),(1065,8191345281055680061587),(1066,136355885252787),(1067,1013416029702013078),(1068,138555109056590),(1069,9113412235774139252814),(1070,1693481561116835896),(1071,103367622153040725921095702),(1072,74357424408490929508499590),(1074,12953518261),(1078,1116998273120706712),(1079,12550815898),(1080,13872514559909296537625),(1082,23576857725373137717116934),(1085,12953493664),(1086,9298280544712330510548),(1087,122056462180491),(1088,1013431976446238880),(1089,74961702850856956909060248),(1090,29319808824933322819051542),(1091,1013431976714641568),(1093,12987016787981636984849),(1095,9224371956382669840538),(1096,10551929440923711389721),(1097,1107986125795041427),(1099,1108012515953549478),(1101,75264709082526907604025494),(1102,16926990841650492131688462),(1103,11409776786),(1105,106115490054297),(1107,16443203765),(1108,29319698112917294823981078),(1111,12765709902292852490266),(1113,999886538719543441),(1116,26296202859679909463449626),(1117,16926990841650492131721238),(1118,12987052816778052313120),(1119,9076798002144061571207),(1120,12953321529),(1122,10551929453568162258970),(1123,999917325514956935),(1124,1040455771220271273),(1125,1532087),(1126,74357129089431368774181011),(1128,27808651491856696322809870),(1129,11437373169657520209951),(1131,344407298161287724538416036308078697906198),(1132,75263749811297729922900116),(1133,9335174020214560358581),(1135,137454457438391),(1136,309514329630111447007919161370),(1137,931024605758134528723592339478),(1138,981886980864598043),(1139,63144820787425168969048615455581233184),(1140,1040433231030558870),(1141,3039579),(1143,4612122917624928198735),(1144,11806461196059701379097),(1145,8523395681032353800393),(1148,12953518225),(1150,127008492970199),(1151,37783211944481459865616416),(1153,1819510327235371014),(1154,122056529404043),(1155,8523395679932774531207),(1157,9224214310052061986962),(1159,106115422855322),(1160,9076798003243573190857),(1161,9224385467731911786650),(1162,1040433780786192519),(1163,1040432681274564761),(1164,136904701624539),(1167,2072763),(1168,11806479192865622130720),(1169,11806479192865622065184),(1173,9076838540038198575247),(1174,16980345005),(1175,139104932913374),(1177,16980558046),(1178,26599578080275080573018134),(1179,86441553675610017862246425),(1181,3615971714397513334806),(1182,1121523315305160857),(1183,1540281106246066198),(1184,27506309415020548453507086),(1185,8191178615430451511443),(1186,26599578080275080573018137),(1187,9335174032858675609781),(1189,9664323600),(1190,16926990841650492131713038),(1191,623997044508896167758241661088),(1192,8191178615430451503246),(1193,116009685147786),(1195,9076811512392046551190),(1198,1499200),(1199,309514329630138468605683433504),(1200,11843318655411644792849),(1201,123615100291544634567647238),(1203,11806208973589042167833),(1204,1126002723327918234),(1205,12214460470),(1206,1490998),(1207,15503335559),(1208,29319808829436374502596625),(1212,12617998490),(1214,1269899),(1215,10551893411576533925905),(1217,12953550881),(1218,37783396371375504717447200),(1219,86871284777103),(1220,12953493657),(1221,136902151151775),(1222,15503540393),(1224,66498447071047290813808778),(1225,106690950599804599530684447),(1229,98416425255046),(1230,1035948325248360595),(1232,127005942538390),(1233,80273879416966),(1234,1396148323836420134),(1236,7969898747490334834833),(1238,9224137733459059073075),(1240,13651113082135461191735),(1241,1445686270402904102),(1242,963870386017198219),(1243,9076626847212521013386),(1244,999899733328912531),(1245,87971601760395),(1246,12617969311018801094687),(1247,986376289995923603),(1248,26296202859679909463449614),(1249,999887088878010503),(1250,999887088878035079),(1252,9799024774),(1256,9076838540038198575238),(1257,12416532649),(1259,1139513522277163178),(1260,74357129084918423297974419),(1261,1139534415682732185),(1262,16980394157),(1264,6510223377),(1266,4381495708741934918596408827347078),(1268,100616723685511),(1270,9187491980133980053648),(1271,12953428121),(1274,8302034753246612160653),(1275,12550873257),(1276,136902151053472),(1278,15503655095),(1279,2398324455051618361358),(1280,122060556427403),(1281,12987016787981905813536),(1282,616568496804060427642066960529),(1283,128108608643242),(1286,136355079987368),(1288,1117015863091470423),(1289,1117015867252736089),(1290,14295900304),(1291,1558295504688332826),(1292,963853889651286094),(1293,1121515066753458342),(1294,4612208495364367941682),(1295,9187347830307059146785),(1296,127005942538291),(1298,15637749902),(1299,117269494288334069109948482),(1300,981886983951990811),(1301,10403037323),(1302,8191178615430451511449),(1303,1396217593270296598),(1304,74962477654647042466726022),(1306,9076635854412245622919),(1308,1540283),(1309,1417382),(1312,124806650757288),(1313,1117019716348993704),(1315,138546586230896),(1317,819738702582046743),(1318,12618009843414642122777),(1320,12618117932005862875158),(1321,83566574952471),(1323,1121531561172869304),(1324,15101075629),(1325,134702658142387),(1326,9335178524913632428186),(1327,127005942538418),(1328,15503679657),(1329,1040449723772100767),(1330,9224394456786942656682),(1331,990912328974688403),(1332,10201473048),(1335,98967590600782),(1336,9076635854963142344851),(1337,15436873824),(1338,352295),(1339,999899733261705361),(1340,1135026959375114318),(1341,12987052816778924785689),(1345,1004420926685913241),(1347,999919524538212491),(1348,38386042755045811436402874698680238111),(1350,1324114368828596230),(1351,999887088878043281),(1352,1753174),(1353,9187586568371209437337),(1355,9224362949183415074843),(1356,230),(1358,12953551001),(1359,1359887),(1360,20771215915288153484462606280588328994),(1362,1116998272918880313),(1363,117570471175457090184601610),(1366,19647258443769187041280026),(1368,16643981391),(1370,12282085511),(1371,1107989424464371878),(1372,15503646862),(1373,139104932839607),(1374,96718677800160054364004384),(1375,11806461178467179749408),(1376,11806208971389213605905),(1377,3579060206902842753046),(1378,12987052816778924843040),(1379,9664471121),(1380,15033172047),(1382,12550774926),(1383,9335174020214291865753),(1385,12654858277971051143182),(1386,9076626847211648532614),(1389,206716307021912),(1390,9150296712868308394014),(1395,8117490718327079862417),(1401,113643491624268673533354039),(1402,1785946),(1403,7969808679346279465096),(1406,98967590600816),(1408,1392655),(1412,1835104),(1414,42041906585667374903234593635350020248),(1415,864774698855833633),(1417,10201194520),(1419,136902151053457),(1420,1008911879311573025),(1423,27506309415035391927640086),(1425,12953428113),(1426,963853890657984601),(1427,8191178615430451437703),(1428,15033311328),(1430,7896012694752607789190),(1432,129757540475050),(1433,2064508),(1435,1117015867252408409),(1436,96723215973969593341706272),(1438,9076748446053338235030),(1439,67103131445364080509722713),(1441,999899733261762713),(1443,9298280544710786908304),(1445,139103724880087),(1447,118208171548817),(1448,684613669787197518),(1449,684626315714240545),(1450,44131105699797613446176793),(1451,8302034753247350628511),(1454,27808651527885493341773846),(1455,119853277724753),(1458,864777999538044961),(1459,7969961801733610037384),(1465,10551893412126692392977),(1468,11806956639297712128032),(1469,1400667868462891030),(1474,102262098026547),(1475,619045284351858229449672007850)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451688,get4 s2451688 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451688 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fc27882f50a19 0x13c613c8291154a 0x11cc391830702ad 0x12d43c881e502f6) (w 0x13cc1d783a50cd6 0xcfc52384f71076 0x101c2b5856d0eda 0x18a4320866910be)) (q (w 0x234c2f987d50b76 0x4c43b98b3709e2 0x1cec2d280a5049a 0x1b2406984a50eba) (w 0xc1e2558747095a 0x1ebc52683a70845 0x16ec36486af143e 0x1c421d3c6410c52))) (q (q (w 0x139442582710f66 0x92c0fa81c703e6 0x16cc11e820d0bd2 0x1ac03a8b010b52) (w 0x2dcc18b82270082 0x61c18d88b91382 0x1cec3728099000a 0x34c13c84a50eba)) (q (w 0x17bc32d85f30b76 0x1b2446987d50c06 0xf542558747095a 0x1a540c28b728083) (w 0x10439183a707f2 0x1cec46985f30b76 0x1b2406984a50eba 0x158c2558747095a)))) (q (q (q (w 0xc7419782668083 0x9e4335806b144a 0xe2c2f181de830b 0x7e41a48347079a) (w 0x101c4de84b70976 0x16e43ef863b0502 0x2b0c0c285cd0b92 0xa44069824d0ec6)) (q (w 0x99c1ae418587aa 0x1294052817b04c6 0x6143a341c7895a 0x28ec2748a88830b) (w 0x1db427e8afd159a 0x1b243a382530a4e 0xc1c255873b095a 0x19c0a941f3849a))) (q (q (w 0x7cc133849f077a 0x1c8c14b86af046e 0x10641b681c7030a 0x10414885770aea) (w 0x9340988279060e 0x1d1c39d85a5014a 0x1b24252875d0956 0x17c3574153895a)) (q (w 0x6163ae81870e8e 0x61435580831531 0x6a41288723038f 0x1cec36481530dfa) (w 0x266c25584a5095a 0x2a620a9c0050012 0x142411c41f39026 0x157c0f689d108e2))))) (q (q (q (q (w 0x140988a990b02 0x914550424b8162 0x1ee456180950482 0x1d74069807105da) (w 0x69c36487750e46 0x5ec0c88803034a 0x1b940028695106e 0x1cec38881310ec6)) (q (w 0xd72128c3d50dfa 0x2940d1810f0076 0x94400280091336 0x14004899b014a) (w 0x9740e982670162 0x1d1c125825704ca 0xd9c52e875c8077 0x1f54320866914f6))) (q (q (w 0x179413e83a50be6 0x11cc48c87730536 0x1c4454c858108d6 0x292c35787470e76) (w 0x2c412681310dfa 0x43e0a9803b0e8e 0x54c0e9c6bf1531 0x160412f410f821e)) (q (w 0x244cd899d0497 0x94609880b1000a 0x244cd824b1531 0x43c125c0b1000a) (w 0x5fc357410f8262 0x92e098824a84af 0x148410d87db1661 0x223c129890f15fa)))) (q (q (q (w 0x99e2c281310162 0x30c19681850d91 0x4ac046814f14ca 0x223c4bc850d0bfe) (w 0x214c05287230b0a 0x99c39d825504a6 0x2c40a9810f0496 0x4c400280091336)) (q (w 0x2c4401810f0436 0x1dca052c1530262 0x5fc41f40c3948e 0x296c087412b818a) (w 0x4ae14b812a829f 0x69445186cf06ed 0xa24148877c82a7 0x92e0f680c10152))) (q (q (w 0x2152129c0db04ed 0x97c43083fb0ab2 0x266c2c284ab14ce 0x95605880050012) (w 0x21ba133c13112f1 0x133c54442778262 0x2a6432d884b0a76 0x1b24580866b0b96)) (q (w 0x244c10c82630e8e 0x165412a86fd08d6 0x29414382d90a82 0x99c13b824d0162) (w 0x4c400480050b0a 0x1cec25281c6814b 0x14004899b0d92 0x1c8c128810f04d2)))))) (q (q (q (q (q (w 0x71e052814f0352 0x200c2aa83f709a1 0x1c8c0e3803b030a 0x9a40a781a904a2) (w 0x1cec09880b1021e 0x2a6201dc6c9014a 0x53e06c810f886e 0x2642047c08f0775)) (q (w 0x12240aa808f13ea 0x71e00480b5034e 0x11ac234830d0725 0x55c0aa80ab0462) (w 0x2d40d38489038e 0x16040cc41558262 0x1c44ff41c78912 0x6b40d587230d2a))) (q (q (w 0x1bf4127873b038e 0x4c40e981550d5e 0x55636480a50e22 0x127c24a83a90f5d) (w 0x60439181a90dfa 0x1cec3578185050a 0x6163ae87470d92 0x11ac08383d90215)) (q (w 0x2bf2083c581045e 0x9bc10cc493125a 0x13ec2bc887d0ae6 0x155c09881070666) (w 0x41e54c893d1532 0x160454c86d7166d 0x58c1d4849e8463 0x9460698449030e)))) (q (q (q (w 0xe941d48ad3080d 0x98e069849f04ab 0x99e15d82b515f9 0x1c8c11c821502de) (w 0x1cec0ee823104a2 0x6143ae87470d92 0xf9c235416f82aa 0x101420383cb074a)) (q (w 0x10640838b368463 0x17cc31486410462 0x34c2c0816f0502 0x1c4439d8131049e) (w 0x6143ae87470d92 0x1bf2083c0a502aa 0x614083814f829e 0x13aa083c03b02aa))) (q (q (w 0xd34207843d0186 0x1abc37e8803045e 0x223c12f825301da 0x2a642ae858108d6) (w 0x4c4004810707b6 0x99c0a941078d92 0x94413187230556 0x1d743a386c90e76)) (q (w 0x41c25584a5030a 0x3562d280d482ab 0x1a540e4847f0129 0x51c57e81a3043e) (w 0x11bc1be810b11b2 0x1b943ba80d5045e 0x61c49e85a30ec6 0xf54252875d0e46))))) (q (q (q (q (w 0x5be0ec8218812b 0x45408981a30411 0xa4c0b780950156 0x54c2bc8723052a) (w 0x24f420f80410522 0x2d40aa8419166e 0x169439d8131000a 0x2a6425281850eba)) (q (w 0x34c0528711049e 0x1b2408384ab0e8e 0x12940c2803b029e 0x1d1a01dc1070956) (w 0xec0608a4b0282 0x65c3bf40419532 0xc5c11383570886 0xf5c3b98b3905ee))) (q (q (w 0x5ec41f8775125e 0x2a6425681310dca 0x19a401d873b0a4e 0x10441e87d50c06) (w 0x1c4437e829701fe 0x20fc2774107814a 0x2a3c0b98b530156 0x3fc14b8041020e)) (q (w 0x12b405287110262 0x2082083c6fd0076 0xec08386af01ae 0x12b40e941078e46) (w 0x8c43a341138076 0x215c0a0875d050a 0x18a42c0873b0262 0x10441e85f30c82)))) (q (q (q (w 0x1abc14d80a50e22 0x2a6408389190ee6 0x44c37e803b095a 0xd9c26184e2822b) (w 0x2ac075846b0e8e 0x1f543208669022a 0x10414d883d0be6 0x29438881310d5e)) (q (w 0x24643b986fd0b02 0xec2568a990226 0x10406b819a8083 0xec2568113020e) (w 0x9c54c40418262 0x1cea055c7fd014b 0x12fc3ba84790746 0x2c943a38753161e))) (q (q (w 0x44e0c98a8e820f 0x292c33e864f0059 0x108c442863b0182 0x1abc54c8113077a) (w 0x1d1c23384b3079e 0x1043a980ab020e 0x12744c8402d824e 0x158c26c88830eea)) (q (w 0xe32083c6af0e8e 0x24bc50a8b47072a 0x41c3b9828f0aae 0x2454c81730142) (w 0x12a40cb89430dfa 0xf3c016875d024e 0x2ac3a380410ea6 0xb43ae84a9033e))))))) (q (q (q (q (q (q (w 0x6ec16b402d824e 0x914120837908ba 0x259c18d83b10c9e 0x182c2de861f0cfa) (w 0xef425d86450c76 0x6a439187630eba 0x65c34a84330e76 0x5ec20c833f0c6e)) (q (w 0xa442b8806b0102 0x1eac4a18413082e 0x93405680b11342 0x1d4c2b08a99021e) (w 0x3ac05586af0082 0x1fba050c02d095e 0xb2058c02d032e 0x1f1449041078fde))) (q (q (w 0x9041f2411588f2 0x17d418d8ac1003a 0x12ec2a286450c16 0x24bc3b9877f0f1e) (w 0xef414b81150eea 0x21342c787230d2a 0x2c43ae810702f6 0x149c0198711049e)) (q (w 0x24002873b1532 0x1043a987630dca 0xb425780ab0d5e 0x1a52016c0a10dfa) (w 0x1b24472806105f6 0x19d42dd8041005a 0x1c8c00480ed0ac2 0xb436488e50352)))) (q (q (q (w 0x100a019c7110082 0xa2c1a28773084a 0x51c2d480ad0fee 0x11cc23d847d008a) (w 0x34405a81a71126 0x1643d28811142e 0x16ec31486330f02 0x1d8c37280990cea)) (q (w 0x2394409876d0b0e 0x1043a9802d0d92 0x6a4391871105da 0x23940f940a187aa) (w 0xbb4020802d0d92 0x2ae0d487230e22 0xa7430182130375 0x1abc2e4804b053e))) (q (q (w 0x57c193877d0296 0xf3c05580c101b2 0xbb43b180330e8e 0x1c4401686c911ca) (w 0x1043a981a90e46 0x2a6412580a08067 0xcc2d284a70e8e 0x1b2438888e505da)) (q (w 0x6a43918041005a 0x4bc17040339196 0x24ca025c009000a 0xcc3ba85610072) (w 0x101420e84268143 0x2d740a587df070e 0xf3c02c80c70b9a 0x1c4436487530ec6))))) (q (q (q (q (w 0x1d1a02cc3d50d5e 0xb402080590142 0x1dd402581a90966 0xdbc263404b8066) (w 0x127401c804b034e 0xdc2019c0330eea 0xcc0bf86af054e 0x6a4391802d0d92)) (q (w 0x13344d482e28097 0x1e8c086830e80b3 0x12f41dc80a30266 0x1694012889300b2) (w 0x36409e808f0096 0xdc40bf86af016a 0x6a4391803302f6 0xce01686c9000a))) (q (q (w 0x1c44025c65b1361 0x1dcc0998625148e 0x106422683b9137a 0x1bf401686c9000a) (w 0xf3c09e80b50066 0x1c42047c0410ea6 0x3543b9861910de 0x1e2405480a70bfe)) (q (w 0x16423982e3071e 0x943a3808f099a 0x1b243a98009094e 0xcc37e8041005a) (w 0x4f418681a7016a 0x1b443a4059854e 0x59450b806f00e2 0x34c3a986e511ca)))) (q (q (q (w 0xbcc552856a80df 0x4bc17f8157148e 0x1744407866900de 0x26f431586250c46) (w 0x1dcc1c2849b079e 0x10ec226822d0e8e 0x1043a980990832 0xcc37e802d0d92)) (q (w 0x16434a81a7016a 0xb44c3884a80df 0x54a04cc059011f 0x2d7441483710522) (w 0x1d4c1e7805908e6 0x1c4401986fd01a6 0xb4364809911ca 0x69c019808b0082))) (q (q (w 0xc9204cc06f00b2 0x81401e833106d6 0x2643a380db16ce 0x140d3805900de) (w 0x93c4048710807b 0xe5c39d8071129a 0x1dcc264829b0232 0x10e40db843105be)) (q (w 0x2a6202cc4a702fa 0x129c02c808b0706 0x1abc34a80330dfa 0x16601686c9007a) (w 0x11cc5ae808f0e21 0x5f401986fd14a6 0x1b2401e86af0d2a 0x1643a383cf005a)))))) (q (q (q (q (q (w 0x1cea037c0410ea6 0x22c20c894100e2 0x5f402c874700de 0x1abc02087530d2a) (w 0xcc01686c9007a 0x239427086c880b3 0x2392037c6c91122 0xb436480410172)) (q (w 0x285c1d6873a8117 0x5fc391808b02ca 0x18942e8880f00de 0x294c20c893f0c56) (w 0x1bf402c802d0d92 0x1d4c01e86af0066 0x3542ff406f8082 0xe3c26c87890ee6))) (q (q (w 0xe4266877505c6 0x1bc1e185a3004a 0x1043a98009079e 0xf435780330dfa) (w 0x129c030406f80b2 0x164037874700c3 0x1c4447286ea80b3 0x1b244bf873a80df)) (q (w 0xa5c0378149005a 0x6b439181ab0d2a 0x1bf4529805902f6 0x10401686c90066) (w 0x16c2019c03d0d5e 0xf542d9403d87aa 0x22e1ea860c80b3 0x185a047c3d50fed)))) (q (q (q (w 0xf542d6409987aa 0x28e1ea85128143 0x1952053c3d512c5 0xf5423f40a987aa) (w 0x2b61ea8aa68157 0x1da009c3d50025 0xf54000407787aa 0x2c61ea8a268003)) (q (w 0x226a05cc3d50205 0x276a068c559094e 0xe444340d98072 0x2e004800a81db) (w 0xf72081c4a916ad 0x6a420a41078b02 0x4661e381fc821b 0x23202fc18100bd))) (q (q (w 0x6a40e1408d83aa 0x34c35288c48267 0x51e14c88e28283 0xae42bb80d50889) (w 0xaa0a7c557046e 0xae55a85a5000a 0xac10581f1100a 0x20e2001c003094a)) (q (w 0x180c18b82d30522 0x5842e585c90bf2 0x54e29282568057 0x11e168804705a5) (w 0x5fc3ae82a70d5d 0x1c8c3648371030e 0x232c4be890a82ab 0x55e10e80090b06))))) (q (q (q (q (w 0x66e14b80c500dd 0xf2c47080d11611 0xeb402c846504e2 0x5c127852700e6) (w 0x57c06580c102c2 0x1d4c37282210e76 0x2afc2fd865d0c66 0x9e455288c51522)) (q (w 0x180c18b82930622 0x20342fe85bb0bee 0x5e4728711155a 0x16bc024806d0159) (w 0xc5c14a8293002e 0x16ec301816102be 0x203455685fd0bee 0x239438886e50ec6))) (q (q (w 0x101c00a8000802f 0x16ec31481050136 0x31446985f30b86 0x1a4c0c586ac8003) (w 0x1cf414d86a2802b 0x26e040868a80b3 0x794324887b0d21 0x1b743458527002a)) (q (w 0x62c07f84b302f6 0xd2c01f8174802b 0x21ec390895d12de 0xb9201fc0810476) (w 0x2040c6872107c6 0x41610088f881a3 0x34408286490e31 0x540c6817b007e)))) (q (q (q (w 0xf140c5868a802b 0x541e2894b002a 0x560c087f90316 0x334324887b0d39) (w 0x3dc35185270d5a 0x5407b831e807f 0xc141808690819b 0x49c00f817281a3)) (q (w 0x5b2082c00f01ae 0x7c4e24175803e 0x149c3498175020a 0xc7c30e817b1632) (w 0x41625980cd002a 0x5d400f89c50b35 0x1b520c5c61d02f6 0x62c06e80d702ea))) (q (q (w 0x1874082818f0e42 0x5425980cd063e 0x7e00f83ea820b 0x7a0bac0811345) (w 0x5418f810502f6 0x5a60b486c8803f 0x543c7418b8a4a 0x1abc3ae829b148e)) (q (w 0x1e3a0c7c6fd0ee6 0xef429280cd10b2 0x149439981130536 0xe942f2419f8ac6) (w 0x3fc39d818f0e22 0x1e542b540ff8ac6 0x3fc29288590e0a 0x3fe064829b0ac6)))))))) (q (q (q (q (q (q (q (w 0x30e42c85250185 0x1bca0c7cb850df9 0x70e126824f0f26 0xe420e4c4af0ff1) (w 0x74e18588db0942 0x27f410e82650f25 0x10220eac7d303da 0xc7442181dd05da)) (q (w 0x9cc45384f311fe 0x1064205854107ee 0x7242bc85750f6e 0x169425384ab0b0e) (w 0x48c231871683b3 0x28e442181f185da 0x20120f9c2e7063a 0x320fec4c109d2))) (q (q (w 0x11044f28215016e 0x70455686a30e2e 0x14b449b81ef043a 0x1cec379823d0476) (w 0x1e04231806b0182 0x7f442181230a6e 0x13f427d81f30b8e 0x72425589fd03b2)) (q (w 0x362558af51532 0x118c3ba891f11c9 0x247c42140b78a4a 0x19142e886a3126e) (w 0x1064220896d096e 0x7062558af50392 0x29bc10a8a0713b9 0x7044a3857909fa)))) (q (q (q (w 0x7242d280b70e7e 0x12ac57a89fd001a 0x70c4ff400d9532 0x1ac37987170d46) (w 0x87411e8843016e 0xb044c681e513ee 0x7240068a990562 0x22ea05bc4ab15ea)) (q (w 0x1a8c12781c1818a 0x210c09184630de6 0xaa413582b91472 0x2dc19c41d98522) (w 0x3457a81d9057a 0x210a05bc4ab0392 0x143c1ba89d711a2 0x1ac59985a30a36))) (q (q (w 0x2dc10a87d30476 0x12ac57a81c91532 0x118c17c88e4816f 0x1f9c4d241f38a4a) (w 0x1bcc04688430f4a 0x8ec0ee806b03e6 0x74410a82390fa6 0x7c429b41d195ea)) (q (w 0x27dc11e884300d6 0x74415e833903ca 0x2a6457a81d9016e 0x724255800d0522) (w 0x63c29281c2801b 0x1e942e585f905ae 0x87411e81e100d6 0x2a644c681e5041a))))) (q (q (q (q (w 0x12ac57a88430246 0xa340e940b78392 0x12ac2d18a790387 0x70c3ba41d188e6) (w 0x11cc2d181d10a4a 0x70e2558af508f2 0xce44c6821b016d 0x342558a990386)) (q (w 0x11e44278a78816f 0x2dc49681c395ea 0x2c24255800d08e6 0xa6c0e0400d894e) (w 0x7062538b08816f 0xb5a0e8c8e91341 0x2da0e9c7ad1092 0x14c439d40b7849e))) (q (q (w 0x1cf4351842f0546 0x9620ecc1a90e2e 0x43c3e981d1042a 0x39c5418a99021f) (w 0x340e081d903c3 0xbac4b8804883b3 0x1dfc3b186e505d2 0x266c01585e715ea)) (q (w 0x1ac0fa820703d2 0x87411e82c50f26 0x25740ea829110da 0x2a644fe87d303da) (w 0x16940ec852503c2 0x129c0e4800d0382 0x2bd2015c1a90956 0x72401580498246)))) (q (q (q (w 0x1ec455f402b8956 0xc2454e41d5901a 0x76639186af0386 0x22f4056c0ad0161) (w 0x1dac2dd864100e6 0xb5a058c4790dda 0x17cc2fe87ad14ea 0x1d8c37280ac83c3)) (q (w 0x16ec3208073117a 0x76414c88bb03c2 0x118c292824f016e 0x12ac0e4804915ea) (w 0x149437e87730382 0x1f2a039c00d0056 0x8f411d81dd041a 0x7842dd816100d6))) (q (q (w 0x93c39e83610e2e 0x77413d41d98de6 0x83418e82390522 0x17f440682d705ce) (w 0xbba0f0c24f0be6 0x6944f789890d9e 0x7842dd816100d6 0x1bcc05b86a303b2)) (q (w 0xac02480730e7a 0x3600681c90956 0x210c17c8a611531 0x48c381400d801a) (w 0xd457b402b8e36 0x62c339404981ca 0x12bc253898300e7 0x1c620d2c00d0382)))))) (q (q (q (q (q (w 0x5ec367887b060a 0x129c0e081a500e6 0xc7a0d2c4af001a 0x340d281c10302) (w 0x60400a869a8303 0x12bc00681c1034a 0x10c416f80be801b 0xb544e440bf801a)) (q (w 0x60600687ef0632 0x71c34641a582f6 0x1ac3e6811b0246 0xb9c11c823d041a) (w 0xc8c10082f30d0e 0x5f4062832101a2 0xc7c0bd81a912da 0x1ae0d287f900c2))) (q (q (w 0x13e2068c2f31471 0x139c0de835f0bba 0x14ec2b4856b1652 0x17bc3ea865b0cd2) (w 0x1d842a1824f107a 0x2c5c3af86530536 0x344385831f03ea 0x1d6416488f881a3)) (q (w 0x1b0c06280d10352 0x25b40bd806b0dea 0x694066831f0352 0xb8c4798a9880d7) (w 0x3421d84c70912 0x696460883c81a3 0xde21f80e5006d 0x16aa035c0f700d5)))) (q (q (q (w 0x5da0e0c46111d6 0x3c4042817b001a 0x1c1a7837281e3 0x1e03380650216) (w 0x1960bd8035012d 0x3403284cb0c39 0x59c078806b02f6 0x3c4035817b001a)) (q (w 0x5ec006816680cb 0xda04bc0f100d6 0xde26682e302a2 0x45c08880bd000d) (w 0xdc30e80350092 0x5ec032809701ca 0x24a003c0f100d6 0x187401a806700fe))) (q (q (w 0x1ac0bd843b02e2 0x152003c00701e2 0x1c2db803780c2 0x131a003c0f100d6) (w 0x15430e843b05c6 0x3c4035817b001a 0x16da003c00706d6 0x1ac003803500c2)) (q (w 0x1ac01b400781e2 0xf84208403581e2 0x2f4263848905c6 0x3940888005001a) (w 0x1c0bd80350876 0x19cc2928154800b 0x1ac00680f1000a 0x1ac5648672800b))))) (q (q (q (q (w 0x131a003c6730316 0x3445940358876 0x3841b482dc806f 0x134a01bc03700d6) (w 0x1ac0bd803706d2 0xde006887f06f6 0x14059817b0fdd 0x5ec006809100d6)) (q (w 0xdc03586dd01c2 0x131c48882e2806f 0xc92024c00d036e 0x18c05f406582f6) (w 0x1b52031c43b0252 0x10ec18f806316aa 0x5ec24d87ef099a 0x18e032800500d6))) (q (q (w 0x10ec41180230f7d 0x72c0c4831f073e 0x1ac00686d5001e 0x24140bd87ef000a) (w 0xdc031817b001a 0x140758174801f 0x1600780370f52 0x1e40068a2b151d)) (q (w 0x16007800502f6 0x3e5b2852506e1 0x8e035800500c2 0xe541cc873907c1) (w 0x8c0034037866e 0xda002c00500d6 0x5a458440079062 0x2bc57340238a4a)))) (q (q (q (w 0x2d41e984130216 0x2b2201bc00d01b6 0x19ca030c673030e 0xcc4e440638a4a) (w 0x12419240658a4a 0x1fbc43f81748093 0x1ae0c9800d00fa 0xf342a3841b05b5)) (q (w 0x19ac00c828080f3 0x1f606985c90faa 0xbc413682bd0639 0xe941d487e280ff) (w 0x2a42048c9930846 0x3402e4093801a 0x52c1d5814080bb 0x1d5439e83cf0246))) (q (q (w 0xd4c214831e812f 0x88422840af8126 0x23941568890816b 0x2741e780c70a4a) (w 0x2f62528af5094a 0x24c02e80f91196 0x86c4538b86817f 0xce2070c5a50b46)) (q (w 0x39625284fd011a 0x15e4530807f0585 0x16942d184dd01ca 0x12a43fc80bd01c2) (w 0x2bc04980bf094a 0x2be18f841900ba 0xce205ec42906a5 0x27e44a782b714b2))))))) (q (q (q (q (q (q (w 0x2f43fc817f0e46 0x12a401c84a50b4a 0x5ec266800d1522 0x165c20c8025015e) (w 0x1742cb86af00ba 0x224408d876880bb 0x2f600684b0815f 0x182c2e885c50025)) (q (w 0x108c4548645023e 0x29605280bc817f 0x1c9439e805f0d95 0x396298818480bf) (w 0x12b402f800d0546 0x6a402e8093014a 0x15b427b875a80bf 0xfbc3158671080e))) (q (q (w 0x29cc06382a303da 0x17c361875f0e66 0x24c05284ad12ba 0xac1bf405f80ba) (w 0x1f6449f402b8e36 0x1b2c048873c81d7 0xa6c4b640f18dfe 0x2a4405284ad01e2)) (q (w 0x44602e800d00be 0x45e37780910e09 0x6c21180b9096d 0x227408f85c30c82) (w 0x2dc39a86d90be6 0x2444a2883d049e 0x3c4332811712da 0x17c54880a5095a)))) (q (q (q (w 0x2e6088805d001a 0x29425680e501e1 0x174006805f1522 0x93400040e58222) (w 0x24436c8717026e 0x2e416780e512da 0x3402f8a9100ba 0x1fe408880a508b6)) (q (w 0x2272000c0a5095a 0x2464a2824f075e 0x180c438820307f9 0x13842e685c90f0e) (w 0x1ccc14d80910e16 0x4361875f0df2 0x2a4405284ad0cca 0x6006805d00be))) (q (q (w 0x402fc0151611 0x1e0405787128003 0x1b2c31580c70ba2 0x1aea048c7550d62) (w 0x2574308402b8056 0x21c43ab40a58546 0x2be3158671127e 0xbb405cc7e50e11)) (q (w 0xae01583170d66 0x1744015820312b9 0xe405280af0c16 0x129425480930122) (w 0x6a4006805d0002 0x182c10186b88057 0x21c43eb867105da 0x31c36686bb15ba))))) (q (q (q (q (w 0x2444b681a90056 0x12a401c84a5001a 0xae02e80010126 0x77440280b90d65) (w 0x17442fa883d04fe 0x34048829b015e 0x3242548039094a 0x17400080930056)) (q (w 0x42cb87728057 0x1c9c0bf86cc8123 0x29605287e4815f 0xcfc33e864f09e9) (w 0x21c416586c70cd2 0x2940608101018e 0x8d41e78527015e 0xe402e81a908aa))) (q (q (w 0x12940068a910952 0x2bd2052c0910002 0x2944b680c30cce 0x401c84a50122) (w 0x6015800d1522 0xae0b181ed153d 0x264c0b183a90975 0x51c20240918892)) (q (w 0x2963c385b90fbe 0x435180011625 0x7445968a5e8003 0x2e60ae80bc815f) (w 0x17457a8b1f0865 0x2a4406380b90b2e 0x48400940b9801a 0x17442e282971122)))) (q (q (q (w 0x1c0c368870d0c16 0x24fc58f862b0dde 0x180c00940e5818e 0x1f5408f85c30b76) (w 0x93c41e88bb0be6 0x1c6c37b8709052e 0x31c07286df0e9a 0x1740068a910172)) (q (w 0x2bd426f89408027 0x34548801300ba 0xbb454b84508027 0xfb4382820d0a12) (w 0x114c27a852513d2 0xfd45868b3306c6 0x286c2068185015e 0x7441548229156e))) (q (q (w 0x16942d1895d03da 0x34252815d0002 0x278400d8076815f 0x2fc4a2811f023a) (w 0x1ccc4ff82971172 0x93c39a86d90e2e 0x6144b688430a4a 0x2e654880c702ba)) (q (w 0x4c252805d015e 0x2be0068a91018e 0x2e400681e70105 0x1294000805d015e) (w 0x3f2057c00d0026 0x1c5c3e986f3052e 0x614292821b0e5e 0x12940ae800d0b46)))))) (q (q (q (q (q (w 0x4e54c8013015e 0x2a6400980270ff1 0x4c01385b68027 0x1c8c0bf80f8815f) (w 0x2be00980af0b2e 0x12a440b817f0e41 0x4c057801514e6 0x2be01380bc8027)) (q (w 0xbd43fc82a51085 0x3433280010cf6 0x1fc38240b98352 0x1fe40c28525054a) (w 0x199400085a30172 0x6a400680af095a 0xadc432407f8026 0x2a62057c0130002))) (q (q (w 0x6d434a407f80fe 0x27457a894100e2 0x340098a9100ba 0x1fc252859701f2) (w 0x1bf4178806e80bb 0x17414882b7010e 0x42d1867b01f2 0x19942cb8039094a)) (q (w 0x6a4006807f0952 0x17c02eca990026 0x21c591869480bf 0x165c07c817d015e) (w 0x4c02e80010cf6 0xc7c54c805f0072 0x5140f781be8003 0x18e43b4879d0286)))) (q (q (q (w 0x86c58081628027 0x77c01e85e080bb 0x13e189804e80bf 0x1fe520833d1255) (w 0x4a043c0530f2d 0x201442140138842 0x21c00040af83da 0xb3c092808303da)) (q (w 0x2bc041c001001a 0x1c0a057c96d010f 0x34c38387050122 0x29430382028173) (w 0x34c048873d06c2 0x101a05ec00d1522 0x17343c187df074a 0x1c9438b805d1326))) (q (q (w 0x9c2588013017a 0x21c54880af01a6 0x10841a94013801a 0x1da05ec00d1522) (w 0x47c18d87830112 0x181c31f801b023a 0x1f8405289351176 0x24436c873d06c2)) (q (w 0x2261278a9101a6 0x1c5c4c982550f05 0x2e405e80890e4a 0x2bc06980270026) (w 0x4e00680871522 0x2c2202ec14900b9 0x14c4cd40138026 0x7b40ac89a114be))))) (q (q (q (q (w 0x242a043c0010566 0x168c10d803b113e 0x111a044c525004e 0x86c38c8825135a) (w 0x3454885a301c2 0x2243798001127a 0x10141e58814814b 0xe6c1be85cd0fbe)) (q (w 0x25b411b85a309c2 0x2a4400080a50832 0x22437940a5801a 0x22406980a48113) (w 0x340438a911086 0x1f4405a8aac810f 0x53c04a83850236 0xa4c17682cf0176))) (q (q (w 0xa442bb83f1052a 0x24f40b78b33107e 0x1c8c54880d30002 0x9c01d800d0b4a) (w 0x22622387188077 0x449e85250076 0x93c0068a9101a6 0x106c20f86fd010e)) (q (w 0x14940068a910832 0x34c04887228077 0x2a44292803b0dfa 0x6f450e403b801a) (w 0x23c14a85d70146 0xe142a082ed107e 0x2b3c0a785771666 0x42d2825d0572)))) (q (q (q (w 0x1cec044824f09ca 0x2a4406986d90e6a 0x449e824f001a 0x106420d841f011f) (w 0x5aa048c00d1522 0xefc04ac8a907fe 0xdf42488079011e 0x168c567814f1666)) (q (w 0x2a44069824f0002 0x22439d8091001a 0x3454880d3049e 0x29a044c001127a) (w 0x248c556860300fa 0x264176824f0b6a 0x2ccc41f80790526 0xefc03383a10a32))) (q (q (w 0x1cec04a83b3077a 0x1b6439a85a306fa 0x93c227822f0122 0x8dc1c28a9101a6) (w 0x9c00684b10112 0xec38b86f30002 0x3425880870106 0x1fe45848013004e)) (q (w 0x2324521400d804e 0xee09c87528027 0x1d7401380730019 0x3401386730a4a) (w 0x8e0118672801b 0x1c52013c0d30fe1 0x1c24382870711de 0x3454c40739522))))))))) (q (q (q (q (q (q (q (q (w 0xbf429886c8801b 0x2c7a03cc6bb0d96 0xb8c266407d81a6 0x94000844d01aa) (w 0x8743e940258072 0x34001809d00ca 0x34c04b87128007 0x129402e806e80cb)) (q (w 0x165c37e80d30e46 0x9202ec093001a 0xc02e8aa5034e 0x2a6400685970002) (w 0x165c01c877480bb 0xe0018a988107 0x19ba034c15700d1 0x2394388808785da))) (q (q (w 0x1c8c01280c300d2 0xe4252803306e2 0x5ec04985970952 0x174041800312da) (w 0x28bc5494025801a 0x150c2fd876f0b72 0xbb4337880d0a82 0x1c84260870f0246)) (q (w 0x169401285ff0ee2 0x3401c84a50002 0x24c001896d01a6 0x1fe400684a515ea) (w 0x2001c00d0952 0x245a000c00301ee 0x2b1439e40038566 0xf9400e400d9406)))) (q (q (q (w 0xce56d8766804b 0x2cfa01cc0c11025 0x4395405d967a 0x176073805c80d3) (w 0x1d2410b82911441 0x20e3c085cb0bf2 0xc6c4d281f70049 0xba405886090be6)) (q (w 0xa640ea88bb05d6 0x1bb43b58701049e 0x96091846308f2 0x1be4044c2ed03a9) (w 0x9609180250ec2 0x48c17680390105 0x1bcc55e873e8073 0x20e38b87050e7a))) (q (q (w 0x439e805d085d 0xe40ea86f280bb 0x28a439e873f05da 0x23e0ae87170e0a) (w 0x1a40478039109d 0x1f42047c84315ea 0x76c2f3842d048a 0xfcc026409180e2)) (q (w 0x104c479803707c2 0xde00081a30aba 0x167c0ad82750aa5 0x5c421a851900ce) (w 0x24434a81a3006e 0x118c239847508ee 0xba42bd80c11522 0x22e435782e705d6))))) (q (q (q (q (w 0x63c0cd81d500de 0x48c0ae86fd154a 0x2ac401285251562 0x1b4056402589ca) (w 0x1a2c12485e70782 0x304479823f006e 0x2a4439f8419085a 0x14c445d86a305ce)) (q (w 0x2dc0ea81390112 0x1cf43798361049e 0x9439d87350db2 0x23c421812302ba) (w 0x9657a8b090002 0x157c01c85250f3d 0x24cc39f40378002 0x157c42180370072))) (q (q (w 0x285400340378002 0x157447984130792 0x3641b781a7027a 0x1abc3ba80c11522) (w 0x66c044806f1172 0x48c37e8aa5031e 0x401280371086 0xd2003cab10a4a)) (q (w 0x1cfc548849d034e 0x2dc04488b90d46 0x1cf43798361049e 0xdc4218123000e) (w 0x1e57a8001004a 0x552012c00111bd 0xd6000800702ba 0xd4003815d00c5)))) (q (q (q (w 0x19dc14882ae806f 0x19f452f860b0cd2 0x14e4176824d0cc2 0x133c42c873f041e) (w 0x8d45b28013027a 0xf3c40f85250e7a 0x1c0028a9102ba 0x1a9a01cc037006a)) (q (w 0x57401c869f054e 0x401b800702fe 0x2164043873e8073 0x149411a8b65027a) (w 0x2a440ae881f0246 0xe44b68af5000a 0x1e0038035006e 0x22e42e585650095))) (q (q (w 0x1fea01ac07d0f42 0x435f4007800e 0xed424084b8806f 0xde01b80068073) (w 0x7fc27c80ab0ca1 0x1f5c4138483085a 0xd0c1d8404b8a86 0xf40558075076e)) (q (w 0xdd429f81bd0c96 0x11cc235846d0796 0x2a2026c0010b02 0x12e41f48225076e) (w 0x1343e1858d0916 0x19e432082d10072 0x4742fb861f0cfa 0x1814304811b023e)))))) (q (q (q (q (q (w 0x93c4918aad0c06 0x7ec163403985da 0x1360008a010b02 0xd4420c885d09e5) (w 0x30454889070aba 0x1e1c0f7883d11a6 0x180c30386150faa 0x10418d84931402)) (q (w 0x2a343d640638002 0x6f429f86610bea 0x29c01e864d0bc2 0x28041e586150022) (w 0x47c08e88030926 0x402086e50236 0x76c0f186948023 0x241c2798419141a))) (q (q (w 0x157430a81ef06a2 0x2a4406084931402 0x18c00888b91176 0x1040c786fd154a) (w 0x42728ab1000e 0xf642180690a4a 0x29c456a80e30d45 0x2a42033c2910546)) (q (w 0x17639e842100ba 0x174298805300cd 0x157c39e873b03da 0x124c09a804c80a7) (w 0x774060890706ca 0x43ea89a5107a 0x196c428809e809b 0x18840de801d0bde)))) (q (q (q (w 0x16bc24985d70bb2 0x90c12382e705d2 0x134301831b157e 0x14c454884190856) (w 0x1bcc1b0824f0272 0x1cd436c873d00a6 0x116c272803d0e76 0xf642180070b02)) (q (w 0x1dd401c82ed0095 0x1b943b186fd154a 0x139401285251562 0xf442180070b02) (w 0x18142948514804b 0xbb40298083092e 0x9439d88590e7e 0x965848843007a))) (q (q (w 0x20fa01cc4f70f9d 0x943fd403d81a6 0xe044a98896804b 0x11b448981cf0466) (w 0x13142ae85810676 0x1a025c0010232 0x2dc18f404d8912 0x131c08d896d034e)) (q (w 0x12e00081190096 0x73202ec83f109d 0x10ec1a8841307b6 0x1740608a5312ae) (w 0x944b68a010532 0x42ae80070b02 0x120c294858a80cf 0x1cfc30282ed0cf2))))) (q (q (q (q (w 0x1cec379808310b2 0x210c026804b00ce 0xdc1a98007004a 0x149400880628097) (w 0x25ac14c824f1172 0xd4c0258a911086 0x46003803709ca 0xc6c0d582490d15)) (q (w 0x1f5408d860306b6 0x34c127883d1172 0x4439d86f306c2 0xdc0258a911086) (w 0x460038581004a 0x25b4069829900b9 0xd8401e873e804b 0x210c00880250de6))) (q (q (w 0xdc1a9804b1522 0x57403040118ff6 0x57400740258022 0x54c008400f8022) (w 0xf624481b0806f 0x3c01e80370469 0x44002848502ba 0x1e3fd8025000e)) (q (w 0x36562800d0ee5 0x157c0f68a7115a9 0x462b080f4801f 0x963ea85f703a5) (w 0xe2201bc2490781 0x22bc2c480cf0086 0x19dc0af816105ae 0x19f42e885bd0c66)))) (q (q (q (w 0xf623c86610cbe 0x24ba021c00102a9 0x455d404b8002 0x17600085a6809b) (w 0x173a030c0010f79 0x42402440638a82 0x17a024c001035a 0x12202fc1f90372)) (q (w 0x2d7a024c5570872 0x1c62033c4bb0baa 0x6bc36784990606 0x173c2a4841280d3) (w 0xa02036c2bf0882 0x93c41e811d00be 0x2a4403686a280bf 0x93c06080d3018a))) (q (q (w 0x240a036c0010e0a 0xd64010838b0116 0x101c25d84b7079a 0x25b2037c78d0066) (w 0x7e403740758352 0x16e43ef863b004e 0x22742e685c90f0e 0x1be12780d30cd6)) (q (w 0x1dc2f986411115 0x1de08e811f00be 0x6400d8b7b0501 0x1a442c85668033) (w 0x1a8c1de852f0f0e 0x231405b88a90b9a 0x98c36c873b00ee 0x1bc00c84b302ba))))))) (q (q (q (q (q (q (w 0xd4c069824f09ca 0x6c07b8a108037 0x6e2598a9100ea 0x264c06982550975) (w 0x6c38286ef0e0e 0x6e54881a90966 0xb5c13082230ba5 0x177c050811f008e)) (q (w 0x6e401081f903be 0x1f7c0198027080e 0xf442fc87870b72 0x1e3444e85cb0b9a) (w 0x8612780d30cd6 0x26f41e5848908d5 0x47c02f85f30c52 0x34c12780190236))) (q (q (w 0x1ad446240198002 0x6601080d30032 0x1a3c35482910df5 0xebc03885e5126a) (w 0x8400c87330ebe 0x1224263401981a6 0x10a435780218366 0x9e00084190ee6)) (q (w 0x1cf421480210d45 0x106458480270a4a 0x2d4439e40218002 0x1d40108018804f) (w 0x160400d88431522 0x6600088fd09ca 0x1cfa00dc45f1611 0x70c231873b0a56)))) (q (q (q (w 0x1f4548855d1266 0x2bd4091807506a6 0x192010c0010032 0x2c36d40338842) (w 0xf2c20988bf01b6 0x1cf439f842f0382 0x157449981c308c6 0x8420c80331522)) (q (w 0x1d40ae8123049e 0x210c000801915ea 0x93c01a80648017 0x2ac402c40218246) (w 0x294c18f88bb016e 0x2a4412781ad01a2 0x6457a81230042 0x2c58481a912da))) (q (q (w 0x448c800b9086 0x2a44069844a8033 0xf415f80628043 0x32c062806d0d46) (w 0x112c36c824f0246 0x70c231873f0042 0x24cc0d4896d1612 0x860008af50246)) (q (w 0x2d7420c84730d6d 0x41e780d300fa 0xcc0248a908067 0x25b400c8af50042) (w 0x210c00585570352 0x98411181ba8017 0xb5c3a0804503f2 0x203c0b2883d101a))))) (q (q (q (q (w 0x13542e885f50b7a 0x24fc49d862b0c4a 0x2a440698419029a 0x48c4b6824f000a) (w 0x2c0668b088033 0x2724098832a8043 0x6c0bd896f00f6 0x221c1e4401b8966)) (q (w 0x1224019c0010992 0x140bd84850036 0xd4a00dc00b0042 0x6426384730c32) (w 0x2a440bd801b15ea 0x840d4896d000a 0x253a00dc0010016 0x6426384730a6a))) (q (q (w 0x24bc2ab8af50246 0x34c0bd801b1232 0x1454881a912da 0x210c00080210016) (w 0x26fc50c400b9532 0x216c50c80dd0db6 0x2c3fc401b88b6 0x270c09d89c88043)) (q (w 0xd600081731376 0x11aa00dc25b0035 0x12ec1e583bd01d2 0x11cc083801b080a) (w 0x17cc3148641001a 0x210c01a80c1034a 0x16044998b4b1522 0x454c89190042)))) (q (q (q (w 0x26fc5348040807b 0x11436289c8808b 0x2a4400d835301fe 0x11e0008a868037) (w 0x114509819f06a5 0x44df813b0082 0xef401c8352808b 0xc41e28a1309e6)) (q (w 0x1144e481ef138a 0xd419480470036 0x6a4010803d0186 0x2c240008a991232) (w 0x4fc1c083de8037 0x2600085810012 0x3041de8885007d 0x7bc04289c3078a))) (q (q (w 0xc60008af51392 0xa600080291031 0xa442689051391 0x2a643fc855d0053) (w 0xd6000800b0036 0x16c2108067109d 0x26c2006c00d14f2 0x18ec33e8af50186)) (q (w 0xd45488073001a 0x1fe2006c01b0ca6 0xa6000800b0052 0x1b6425187fd1431) (w 0xd6000802d0a4a 0x26ec4da80fb0bb5 0x2bd40e180350062 0x155c36b80291522)))))) (q (q (q (q (q (w 0x2c0d487f9001a 0x2a6400d865309ca 0x231a006cb090002 0x3403a401b8002) (w 0x10bc292877e801b 0x340ca80208053 0xc600084c6801b 0x5ca01ac00102ed)) (q (w 0x444140398002 0xfe00084d0807b 0x1b5a022c0011101 0x44e240478002) (w 0x16600089d88093 0x26e202dc0011199 0x4141405f8002 0x196000828e80c7))) (q (q (w 0x21fa033c00108ad 0x459340698002 0x1be000835480db 0x29da038c0011459) (w 0x45a140738002 0x1de0008a0480eb 0x7aa03dc001105d 0x4482407d8002)) (q (w 0x21600089508107 0x432043c00102d9 0x408940898002 0x600089c28117) (w 0x40a047c1a10ca5 0x68421c853313da 0x12241ce81028123 0x3a401940938352)))) (q (q (q (w 0x12140d084870332 0x73204ac58100c2 0x16040d089bf0d8a 0x18400480950126) (w 0x71451840618b02 0x2560028a908127 0x1b0c00a83150d35 0xcf2005c00d0016)) (q (w 0x2041e2887b0456 0x414584401587c6 0x340bd8a99002a 0x35c01c400b8016) (w 0x192403f82ee801b 0xe64fc85571316 0x1fe010808f0015 0xc82047c1a10301))) (q (q (w 0xcc239858d05ce 0x19f433b80f7007a 0x540478a910a7a 0x18459980c315ea) (w 0x8454c800b0342 0xce421824f00fe 0x68400a80910071 0x840198a990016)) (q (w 0x12ea005c1a912da 0x6440c98ac70efe 0x5631d802f006a 0x2ab2006c1270019) (w 0x1f434340218a5a 0xbe0bd86b90306 0x121410884890061 0x1c0a018c00502f6))))) (q (q (q (q (w 0x20fa017c00b005e 0x1e2019c2970192 0xd636586c30842 0xe63a5803b0ea9) (w 0x2c54c80070ff1 0xf63f780928077 0x6c2ae8191010e 0xa458440618322)) (q (w 0x7417583e48053 0x182c2fa82a111e2 0x191437286950d5e 0x12ec29884db0a8a) (w 0x184401483530f1e 0x9e403583bd00c2 0x1fec584824f09ca 0x2a6400588430076))) (q (q (w 0x185403d8a4a803b 0x1e3c31d80410aa2 0xa6421087830272 0x22c1de8b0906a6) (w 0x9e43fd8035025a 0x240058a99000e 0x1c13c8a91006a 0x52004c00b1532)) (q (w 0x22c0ba811b004a 0xd4c584808100d2 0xd0426b4015805a 0xc6c2018af305d6) (w 0x182c3118787157e 0x191431d863f0a8a 0x541de87830f1e 0x108409c86e50e76)))) (q (q (q (w 0x139458483530532 0x2401c8035049e 0x1c4218a910ff6 0x7413c8a990016) (w 0x6c041803c800f 0x2a6401d855d032e 0x65c22c4009800e 0x344e440158b02)) (q (w 0x235a006c0830092 0x324599857b093a 0xd4c01386a3130a 0x292c3ec8a508037) (w 0x3400d85250d5e 0x65c1a98af5079e 0xa641a9401b84f2 0x210c3fd80150036))) (q (q (w 0x2a44003800b0076 0x7c58440078012 0x2a64003803b0013 0x3ac06087a88037) (w 0x1274076841900ce 0x199c18f401d83ae 0x5457a801d0186 0xd4c14c8353001a)) (q (w 0xec00d88430ff6 0x254002817b0016 0x12c54c4005800e 0x11c0024007800a) (w 0x8200aca990b02 0x70c0f880170246 0x2c2459987fb0ff2 0x1c421800b15ea)))))))) (q (q (q (q (q (w 0x360c8800c8037 0x8f418b81dd1365 0x2d3c040831f052e 0x16f43b1804e803b) (w 0x4544af86450a5a 0xbb400e83bd0972 0x2bd45848b330386 0xc7a00ec24f0ff6)) (q (w 0x1fec5998033001a 0x210c00d801d1522 0x1fea00dc0070016 0x61c3fc401d8016) (w 0x6c004801d1612 0x18a004c0151532 0x924473868b08e6 0x2ab422686030cee))) (q (q (w 0x48c292831f0bee 0xbb400b812b042e 0x93c57a8b330ff2 0x1c54c85571086) (w 0x5400e80050012 0x11421c8a90802b 0xc7c19a83c90066 0x65c006806500fa)) (q (w 0x5400e88431666 0x240038a990aae 0xfc03b4007800a 0x1fe42928b650032) (w 0xbc018804315ea 0x2a642ab82790016 0x1c0bd80050012 0x14940c4868a802b)))) (q (q (q (w 0x3403e8b53063e 0x24003801502f6 0x1b8a002c01d000a 0x25b2003c6dd00d2) (w 0x26002803b009a 0xaa006c00512d9 0x180c2e4810f0182 0x1fe4176848d16f2)) (q (w 0x745998a991086 0x26004803b001a 0x7454c852500a5 0x245454c4015801a) (w 0xb4419848f0c2a 0x240068015002f 0x26c1488036802b 0x149455c8a630386))) (q (q (w 0x740048a990652 0x6600a800d009a 0x15c04d896116f1 0x2ccc0018ab905da) (w 0x644218a990a4a 0x5400e8009009a 0x10040bc4003801a 0x7b403780f3133a)) (q (w 0x4600880f30f76 0x240068003002d 0x158400840039612 0x4cc07780008023) (w 0x60cb87990106 0xb344e9850700b9 0x191c02c81d1033a 0x4c2478093001e))))) (q (w 0x157c0f6800b146a 0xc01d800d1532 0x20c00880de801f 0x7b451a81970f32) (w 0xc00780118aae 0xe54c800d0012 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117027962619093151),(1,1523744),(2,1523767),(3,554655171905941108211533479969),(5,1581242),(8,9187519003928821162143),(17,123158188507169),(29,16644522142),(34,123709555318944),(42,864778000075456545),(45,9076626847212588228755),(47,100616052662419),(50,136904298856608),(54,824246703410520199),(56,824246703410593945),(57,100615985455249),(58,100615985512601),(62,136904298463377),(66,824246703410585742),(68,100615985438784),(70,12550848685),(89,67706930105748257946779681),(133,14228750536),(300,98968060395688),(399,1245208),(482,11141374097),(630,15503679671),(782,1008911880251637793),(878,1008911879848984609),(1079,12550815898),(1103,11409776786),(1162,1040433780786192519),(1204,1126002723327918234),(1206,1490998),(1222,15503540393),(1243,9076626847212521013386),(1290,14295900304),(1323,1121531561172869304),(1356,230),(1386,9076626847211648532614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451688 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0xec54c81ed0789 0x2ca004c00512da 0x17c03a8129122a 0x25b40bd800b0dba) (w 0x2a6401d80050006 0x157c00040098012 0x25b401d8a990012 0x1140854001800a)) (q (w 0x11341598a1514ae 0x2c30e805500ca 0x25b4000855b02f6 0xa004c0050006) (w 0x2403e800b0046 0x26001800102f6 0x21402d805115a9 0x362ad82b300e2))) (q (q (w 0x1cc044818d000d 0x5ec036800d063e 0x4a415989b6800f 0x1c36e805f00ea) (w 0x25b42ad817b0016 0x40048011000a 0x2a64001800512da 0x2001c5830003)) (q (w 0x4bc00040058436 0x264378000800f 0x2005c4ed0001 0x234000400d92d2) (w 0xc004800d04b2 0x60028a99131a 0x140008007113d 0xa990016)))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h78 h87 h88 h95 h97 h103 h117 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2451688 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z998 82),Z2170,Z3613⟩,⟨(R u87 Z334 87),(R (R Z1367 u31 31) u59 59),Z2343,Z3897⟩,⟨Z571,(R u78 Z1538 78),(R Z2696 u120 120),Z4049⟩,⟨Z784,(R u117 Z1898 117),(R u127 (R u117 Z3164 117) 127),Z784⟩⟩,⟨⟨(R u1 Z104 1),(R u18 Z1077 18),Z2229,Z3697⟩,⟨(R u65 Z434 65),Z1412,(R u78 Z2375 78),Z3925⟩,⟨Z633,(R (R (R Z1656 u88 88) u95 95) u128 128),(R Z2805 u120 120),Z4073⟩,⟨Z813,Z1955,(R u127 Z3253 127),Z813⟩⟩,⟨⟨(R u1 Z205 1),Z1196,Z2259,Z3762⟩,⟨Z512,Z1440,Z2466,Z3971⟩,⟨Z660,Z1751,Z2965,Z4114⟩,⟨(R u82 (R u65 Z862 65) 82),Z2031,Z3385,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u78 Z281 78),(R u18 Z1299 18),(R (R Z2299 u47 47) u61 61),Z3841⟩,⟨Z545,(R Z1496 u95 95),(R u98 (R u82 Z2586 82) 98),Z3998⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1826 98),(R u127 Z3063 127),Z4140⟩,⟨(R u87 Z948 87),(R (R Z2115 u97 97) u121 121),Z3505,(R u87 Z948 87)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1012 82),(R (R Z2196 u47 47) u59 59),Z3618⟩,⟨Z363,(R Z1389 u95 95),(R u78 Z2359 78),Z3903⟩,⟨Z599,(R u78 Z1542 78),(R u117 Z2745 117),Z4055⟩,⟨Z794,(R u34 Z1911 34),(R (R Z3198 u61 61) u64 64),Z794⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1089 18),Z2233,Z3722⟩,⟨(R u65 Z446 65),Z1424,(R u127 Z2418 127),Z3931⟩,⟨(R u78 Z646 78),(R u34 (R u1 Z1668 1) 34),(R u55 Z2860 55),(R Z4079 u103 103)⟩,⟨(R u78 Z817 78),(R u55 Z1968 55),Z3317,(R u78 Z817 78)⟩⟩,⟨⟨(R u1 Z212 1),Z1202,Z2266,Z3767⟩,⟨Z522,Z1444,(R Z2485 u128 128),(R Z3977 u120 120)⟩,⟨(R u78 Z701 78),Z1764,Z2991,Z4122⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2060 u103 103) u120 120),Z3460,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1323 82),Z2324,Z3858⟩,⟨Z550,Z1501,Z2624,Z4013⟩,⟨Z759,(R u98 Z1837 98),(R (R Z3093 u59 59) u64 64),Z4150⟩,⟨Z953,(R u34 Z2131 34),Z3545,Z953⟩⟩⟩,⟨⟨⟨Z88,(R u87 Z1051 87),Z2218,Z3635⟩,⟨(R Z400 u88 88),Z1394,(R u78 Z2364 78),Z3911⟩,⟨Z613,Z1606,(R (R u117 Z2752 117) u119 119),(R Z4061 u120 120)⟩,⟨(R u78 Z804 78),(R u98 Z1937 98),Z3220,(R u78 Z804 78)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1119 82),Z2250,Z3737⟩,⟨(R u65 Z452 65),Z1429,(R Z2430 u103 103),Z3938⟩,⟨(R u78 Z651 78),(R u98 Z1735 98),(R u55 Z2866 55),(R Z4104 u103 103)⟩,⟨Z821,(R Z1980 u47 47),Z3325,Z821⟩⟩,⟨⟨(R u65 Z231 65),Z1264,Z2270,Z3799⟩,⟨Z530,(R (R Z1469 u31 31) u61 61),(R Z2511 u53 53),Z3985⟩,⟨(R u78 Z715 78),Z1792,Z3010,Z4127⟩,⟨(R u82 Z906 82),(R u57 Z2080 57),Z3467,(R u82 Z906 82)⟩⟩,⟨⟨Z309,(R u82 Z1331 82),Z2328,Z3864⟩,⟨Z556,Z1528,(R Z2642 u119 119),Z4035⟩,⟨(R Z771 u95 95),(R u98 Z1841 98),Z3117,Z4157⟩,⟨Z963,(R u98 Z2151 98),Z3575,Z963⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u87 Z1063 87),Z2223,Z3651⟩,⟨Z406,Z1401,Z2369,Z3917⟩,⟨Z617,(R (R Z1630 u31 31) u64 64),(R u117 Z2787 117),Z4068⟩,⟨Z808,(R u98 Z1944 98),(R Z3225 u128 128),Z808⟩⟩,⟨⟨Z184,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2255,Z3756⟩,⟨Z489,Z1436,(R (R Z2459 u47 47) u64 64),Z3965⟩,⟨Z656,(R u98 Z1740 98),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4108 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2019,Z3333,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1285 u121 121),Z2274,Z3833⟩,⟨Z541,Z1478,(R u34 (R u18 Z2560 18) 34),(R Z3993 u103 103)⟩,⟨(R u78 Z721 78),(R u34 Z1800 34),(R u127 Z3050 127),Z4134⟩,⟨(R u82 Z914 82),Z2097,Z3495,(R u82 Z914 82)⟩⟩,⟨⟨Z328,Z1341,Z2332,Z3874⟩,⟨Z560,Z1533,Z2670,Z4041⟩,⟨(R Z776 u95 95),Z1867,(R Z3122 u128 128),(R Z776 u95 95)⟩,⟨(R u18 Z972 18),(R u98 Z2158 98),Z3591,(R u18 Z972 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1000 82),(R (R Z2191 u47 47) u59 59),Z3614⟩,⟨(R u87 Z340 87),Z1370,(R Z2355 u14 14),Z3899⟩,⟨Z588,Z1539,(R Z2699 u120 120),Z4050⟩,⟨Z785,(R (R Z1900 u97 97) u103 103),(R u127 (R u117 Z3165 117) 127),Z785⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1081 18),Z2230,Z3716⟩,⟨(R u65 Z437 65),Z1413,Z2376,(R Z3928 u103 103)⟩,⟨Z634,(R (R (R Z1657 u88 88) u95 95) u128 128),(R u63 (R u55 Z2811 55) 63),(R Z4075 u120 120)⟩,⟨(R u78 Z814 78),(R u55 Z1961 55),(R u127 Z3255 127),(R u78 Z814 78)⟩⟩,⟨⟨(R u1 Z206 1),Z1197,Z2261,Z3763⟩,⟨Z513,Z1441,Z2470,Z3972⟩,⟨Z663,Z1753,(R u57 Z2966 57),Z4115⟩,⟨(R u82 (R u65 Z864 65) 82),Z2052,Z3437,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u78 Z282 78),(R u18 Z1305 18),(R (R Z2300 u47 47) u61 61),Z3847⟩,⟨Z546,(R Z1497 u95 95),(R u98 (R u82 Z2587 82) 98),Z4000⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1827 98),Z3071,(R Z4145 u120 120)⟩,⟨(R u87 Z949 87),(R (R Z2116 u97 97) u121 121),Z3506,(R u87 Z949 87)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1021 u88 88),Z2201,Z3619⟩,⟨Z383,(R Z1390 u95 95),Z2361,(R Z3906 u103 103)⟩,⟨Z601,(R u78 Z1545 78),(R (R u117 Z2747 117) u119 119),Z4056⟩,⟨Z795,(R u34 Z1916 34),(R (R Z3199 u61 61) u64 64),Z795⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1107 82),Z2235,Z3724⟩,⟨(R u65 Z447 65),Z1425,(R u127 Z2420 127),Z3933⟩,⟨(R u78 Z647 78),(R u34 (R u1 Z1669 1) 34),(R u55 Z2862 55),Z4081⟩,⟨(R u78 Z818 78),(R u55 Z1970 55),Z3318,(R u78 Z818 78)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1205 u23 23),Z2267,Z3773⟩,⟨Z524,Z1445,(R Z2486 u128 128),Z3979⟩,⟨(R u78 Z704 78),Z1769,Z3003,Z4124⟩,⟨(R u82 Z901 82),Z2064,Z3462,(R u82 Z901 82)⟩⟩,⟨⟨Z300,(R u82 Z1325 82),Z2325,Z3859⟩,⟨Z551,Z1502,Z2635,Z4014⟩,⟨Z763,(R u98 Z1838 98),(R (R Z3094 u59 59) u64 64),Z4151⟩,⟨(R u87 Z960 87),(R u34 Z2135 34),Z3546,(R u87 Z960 87)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u87 Z1052 87),Z2219,Z3637⟩,⟨Z401,Z1395,(R u78 Z2365 78),Z3912⟩,⟨Z614,Z1617,Z2767,Z4063⟩,⟨(R u78 Z805 78),(R u98 Z1938 98),Z3221,(R u78 Z805 78)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1120 82),Z2252,Z3739⟩,⟨Z455,Z1430,Z2435,Z3939⟩,⟨(R u78 Z652 78),(R u98 Z1736 98),(R u55 Z2869 55),(R Z4105 u103 103)⟩,⟨Z822,Z2011,Z3327,Z822⟩⟩,⟨⟨(R u65 Z232 65),Z1267,Z2271,Z3813⟩,⟨Z531,(R (R Z1470 u31 31) u61 61),(R (R Z2538 u97 97) u121 121),Z3986⟩,⟨(R u78 Z718 78),(R (R Z1794 u97 97) u103 103),(R Z3015 u121 121),(R Z4129 u120 120)⟩,⟨(R u82 Z907 82),Z2086,Z3488,(R u82 Z907 82)⟩⟩,⟨⟨Z315,(R u82 Z1332 82),Z2329,Z3866⟩,⟨Z557,(R u78 Z1529 78),(R Z2645 u119 119),(R Z4038 u103 103)⟩,⟨(R Z773 u95 95),Z1850,(R Z3118 u128 128),(R Z4163 u120 120)⟩,⟨Z967,(R u98 Z2152 98),Z3578,Z967⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u117 (R u87 Z1064 87) 117),Z2224,Z3661⟩,⟨(R u1 Z411 1),Z1404,(R u78 Z2370 78),Z3919⟩,⟨Z618,(R (R Z1631 u31 31) u64 64),(R u117 Z2788 117),Z4069⟩,⟨Z809,(R u98 Z1948 98),(R Z3226 u128 128),Z809⟩⟩,⟨⟨Z185,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2256,Z3758⟩,⟨(R u78 Z497 78),Z1437,(R (R Z2460 u47 47) u64 64),Z3966⟩,⟨Z657,(R u98 Z1742 98),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z4110 u103 103) u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2020,Z3337,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1286 u121 121),Z2276,Z3835⟩,⟨Z542,Z1491,(R u34 (R u18 Z2561 18) 34),(R Z3994 u103 103)⟩,⟨(R u78 Z723 78),(R u34 Z1801 34),(R u127 Z3051 127),Z4135⟩,⟨(R u82 (R Z916 u66 66) 82),Z2103,Z3496,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z1363 u31 31) u59 59),Z2335,Z3875⟩,⟨Z562,(R u78 Z1534 78),Z2681,Z4043⟩,⟨Z777,(R Z1875 u53 53),(R u127 (R u117 Z3152 117) 127),Z777⟩,⟨(R u18 Z981 18),(R u98 Z2160 98),Z3593,(R u18 Z981 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1010 82),(R (R Z2193 u47 47) u59 59),Z3615⟩,⟨(R u87 Z343 87),Z1381,Z2357,Z3901⟩,⟨Z590,(R u78 Z1540 78),(R u117 Z2733 117),(R Z4053 u103 103)⟩,⟨Z786,Z1905,(R u127 Z3166 127),Z786⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1083 18),Z2231,Z3718⟩,⟨(R u65 Z440 65),Z1421,(R u127 Z2411 127),Z3929⟩,⟨(R Z643 u14 14),(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2814 55) 63),Z4077⟩,⟨(R u78 Z815 78),(R u55 Z1964 55),(R u127 Z3258 127),(R u78 Z815 78)⟩⟩,⟨⟨(R u1 Z207 1),Z1199,Z2262,Z3764⟩,⟨Z518,Z1442,(R Z2482 u128 128),Z3974⟩,⟨Z664,Z1754,(R u57 Z2969 57),Z4116⟩,⟨(R u82 (R u65 Z866 65) 82),Z2055,Z3439,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u78 Z287 78),(R u82 Z1316 82),(R (R Z2302 u47 47) u61 61),Z3849⟩,⟨Z547,(R Z1499 u95 95),Z2594,(R Z4009 u120 120)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1828 98),Z3087,(R Z4146 u120 120)⟩,⟨(R u87 Z950 87),(R u34 Z2125 34),Z3521,(R u87 Z950 87)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1023,Z2205,Z3620⟩,⟨Z386,(R Z1392 u95 95),(R u78 Z2362 78),Z3908⟩,⟨Z611,(R u78 Z1546 78),(R (R u117 Z2748 117) u119 119),Z4057⟩,⟨Z796,(R u98 Z1932 98),(R (R Z3200 u61 61) u64 64),Z796⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1108 82),Z2240,Z3733⟩,⟨(R u65 Z449 65),Z1427,(R u127 Z2424 127),Z3934⟩,⟨(R u78 Z648 78),(R u34 Z1719 34),(R u55 Z2863 55),(R Z4095 u120 120)⟩,⟨(R u78 Z819 78),(R u55 Z1974 55),Z3319,(R u78 Z819 78)⟩⟩,⟨⟨(R u65 Z225 65),Z1235,Z2268,Z3774⟩,⟨Z528,Z1446,(R Z2487 u128 128),Z3980⟩,⟨(R u78 Z706 78),Z1780,Z3004,Z4125⟩,⟨(R u82 Z902 82),(R u57 Z2067 57),Z3463,(R u82 Z902 82)⟩⟩,⟨⟨Z302,(R u82 Z1328 82),Z2326,Z3860⟩,⟨Z554,Z1504,Z2636,Z4015⟩,⟨Z765,(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64),(R Z4154 u120 120)⟩,⟨(R u87 Z961 87),(R u98 Z2145 98),Z3572,(R u87 Z961 87)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u117 (R u87 Z1053 87) 117),Z2221,Z3639⟩,⟨(R Z403 u88 88),Z1399,Z2367,(R Z3914 u120 120)⟩,⟨Z615,(R (R Z1628 u31 31) u64 64),Z2768,Z4064⟩,⟨(R u78 Z806 78),(R u98 Z1942 98),Z3222,(R u78 Z806 78)⟩⟩,⟨⟨Z172,(R u82 Z1121 82),Z2253,Z3741⟩,⟨(R u78 Z486 78),Z1432,(R (R Z2456 u47 47) u64 64),Z3962⟩,⟨(R u78 Z653 78),(R u98 Z1737 98),Z2872,(R Z4106 u103 103)⟩,⟨Z823,Z2013,Z3328,Z823⟩⟩,⟨⟨(R u65 Z233 65),Z1273,Z2272,Z3816⟩,⟨Z532,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3988⟩,⟨(R u78 Z719 78),(R (R Z1795 u97 97) u103 103),(R Z3016 u121 121),Z4131⟩,⟨(R u82 Z910 82),Z2091,Z3489,(R u82 Z910 82)⟩⟩,⟨⟨Z318,(R u82 Z1334 82),Z2330,Z3868⟩,⟨Z558,Z1530,(R Z2646 u119 119),Z4039⟩,⟨(R Z774 u95 95),Z1852,(R Z3119 u128 128),(R Z4164 u120 120)⟩,⟨Z970,(R u98 Z2154 98),Z3579,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u117 (R u87 Z1065 87) 117),Z2227,Z3670⟩,⟨(R u1 Z417 1),Z1406,(R u78 Z2371 78),Z3921⟩,⟨Z630,(R (R (R Z1654 u88 88) u95 95) u128 128),(R u117 Z2789 117),Z4070⟩,⟨Z810,(R u98 Z1949 98),(R Z3227 u128 128),Z810⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2257,Z3759⟩,⟨(R u78 Z498 78),Z1438,Z2462,(R Z3969 u103 103)⟩,⟨Z658,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z4112 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2021,Z3339,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u78 Z275 78),Z1288,Z2294,Z3837⟩,⟨Z543,Z1493,(R u98 (R u82 Z2577 82) 98),Z3996⟩,⟨Z724,(R u34 Z1812 34),(R u127 Z3061 127),(R Z4137 u120 120)⟩,⟨Z917,(R (R Z2111 u97 97) u121 121),Z3498,Z917⟩⟩,⟨⟨Z331,(R (R Z1364 u31 31) u59 59),Z2337,Z3881⟩,⟨Z564,Z1535,Z2682,(R Z4046 u120 120)⟩,⟨Z782,(R u117 Z1886 117),(R u127 Z3153 127),Z782⟩,⟨(R u18 Z982 18),(R u98 Z2163 98),Z3595,(R u18 Z982 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1011 82),(R (R Z2195 u47 47) u59 59),Z3616⟩,⟨(R Z348 u103 103),(R Z1388 u95 95),Z2358,Z3902⟩,⟨Z594,Z1541,(R u117 Z2744 117),Z4054⟩,⟨Z787,(R u34 Z1910 34),Z3177,Z787⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1087 18),Z2232,Z3719⟩,⟨(R u65 Z443 65),Z1423,(R u127 Z2414 127),Z3930⟩,⟨(R u78 Z645 78),(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2823 55) 63),Z4078⟩,⟨(R u78 Z816 78),Z1965,(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128),(R u78 Z816 78)⟩⟩,⟨⟨(R u1 Z211 1),Z1200,Z2265,Z3765⟩,⟨Z519,Z1443,(R Z2484 u128 128),Z3975⟩,⟨Z670,Z1763,(R u57 Z2971 57),(R Z4120 u120 120)⟩,⟨(R u18 Z891 18),(R (R Z2058 u103 103) u120 120),Z3445,(R u18 Z891 18)⟩⟩,⟨⟨(R u78 Z288 78),(R u82 Z1319 82),Z2323,Z3854⟩,⟨Z548,Z1500,(R u55 Z2595 55),(R Z4010 u120 120)⟩,⟨Z757,(R u98 Z1836 98),(R (R Z3092 u59 59) u64 64),Z4149⟩,⟨Z952,(R u34 Z2128 34),Z3525,Z952⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1046 u23 23) u53 53),Z2217,Z3632⟩,⟨Z392,(R Z1393 u95 95),Z2363,Z3909⟩,⟨Z612,Z1548,(R (R u117 Z2750 117) u119 119),Z4059⟩,⟨Z797,(R u98 Z1936 98),(R (R Z3201 u61 61) u64 64),Z797⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1109 82),Z2242,Z3735⟩,⟨(R u65 Z450 65),Z1428,(R u127 Z2427 127),(R Z3936 u120 120)⟩,⟨(R u78 Z650 78),(R u34 (R Z1729 u2 2) 34),(R u55 Z2865 55),(R Z4103 u103 103)⟩,⟨Z820,(R u55 Z1977 55),Z3321,Z820⟩⟩,⟨⟨(R u65 Z227 65),(R u57 Z1248 57),Z2269,Z3794⟩,⟨Z529,Z1447,Z2488,Z3984⟩,⟨(R u78 Z713 78),Z1781,Z3007,Z4126⟩,⟨(R u82 Z903 82),(R u57 Z2076 57),Z3465,(R u82 Z903 82)⟩⟩,⟨⟨Z305,(R u82 Z1329 82),Z2327,Z3861⟩,⟨Z555,Z1527,(R Z2641 u119 119),Z4034⟩,⟨Z768,(R u98 Z1840 98),Z3112,Z4156⟩,⟨(R u87 Z962 87),(R u98 Z2148 98),Z3574,(R u87 Z962 87)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u117 Z1058 117),Z2222,Z3641⟩,⟨(R Z405 u88 88),Z1400,(R u78 Z2368 78),Z3916⟩,⟨Z616,(R (R Z1629 u31 31) u64 64),(R Z2776 u53 53),(R Z4067 u103 103)⟩,⟨(R u78 Z807 78),(R u98 Z1943 98),(R Z3224 u128 128),(R u78 Z807 78)⟩⟩,⟨⟨Z176,(R u87 Z1167 87),Z2254,Z3745⟩,⟨Z488,Z1433,(R (R Z2458 u47 47) u64 64),Z3964⟩,⟨(R u78 Z654 78),(R u98 Z1739 98),(R u57 Z2922 57),(R Z4107 u103 103)⟩,⟨Z830,Z2016,Z3331,Z830⟩⟩,⟨⟨(R u65 Z237 65),(R Z1283 u121 121),Z2273,Z3823⟩,⟨Z539,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3991⟩,⟨(R u78 Z720 78),Z1799,(R u127 Z3049 127),Z4132⟩,⟨(R u82 Z912 82),Z2094,Z3491,(R u82 Z912 82)⟩⟩,⟨⟨(R Z323 u23 23),Z1337,Z2331,Z3873⟩,⟨Z559,(R u78 Z1532 78),Z2647,Z4040⟩,⟨(R Z775 u95 95),Z1854,(R Z3120 u128 128),Z4167⟩,⟨(R u18 Z971 18),(R u98 Z2157 98),Z3589,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1076,Z2228,Z3680⟩,⟨(R u1 Z426 1),Z1411,(R u78 Z2374 78),Z3923⟩,⟨Z632,(R (R Z1655 u95 95) u128 128),Z2799,Z4072⟩,⟨Z812,(R u98 Z1950 98),Z3228,Z812⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R u87 Z1181 87) u95 95) u119 119),Z2258,Z3760⟩,⟨(R Z509 u66 66),Z1439,Z2463,Z3970⟩,⟨Z659,Z1746,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4113 u103 103)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2028,Z3341,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z276,(R u18 Z1297 18),(R (R Z2297 u47 47) u61 61),Z3840⟩,⟨Z544,(R Z1495 u95 95),(R u98 (R u82 Z2583 82) 98),Z3997⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1813 34),(R u127 Z3062 127),Z4139⟩,⟨(R Z940 u23 23),(R (R Z2114 u97 97) u121 121),Z3500,(R Z940 u23 23)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z1366 u31 31) u59 59),Z2341,Z3895⟩,⟨Z565,(R u78 Z1536 78),(R Z2694 u120 120),Z4048⟩,⟨Z783,(R u117 Z1888 117),(R u127 Z3154 127),Z783⟩,⟨(R u18 Z983 18),Z2166,Z3596,(R u18 Z983 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
