import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2545478 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35737953558581) (lf 68725987057749) (lf 3473729)) (node (lf 963870385950048390) (lf 1581121) (lf 136905372803303) (lf 3375485)) (node (lf 1400875) (lf 7315529805) (lf 63228563054643) (lf 105565330604086)) (node (lf 97318524526737) (lf 7852433491) (lf 139104664395965) (lf 138555109113976))) (node (node (lf 13355901063) (lf 33539064487979) (lf 139103322218653) (lf 3424599)) (node (lf 51131384569883) (lf 1630279) (lf 130307900137643) (lf 102264245534736)) (node (lf 129205167055019) (lf 114363102478534) (lf 68727329415221) (lf 131953878499386)) (node (lf 32439284441139) (lf 52232775721031) (lf 8658034785) (lf 32439284441139))) (node (node (lf 918828891648401546) (lf 35738222026797) (lf 15101272273) (lf 3211625)) (node (lf 1482921) (lf 5436416071) (lf 139104396091627) (lf 1687630)) (node (lf 15906218155) (lf 132505178595533) (lf 2040023) (lf 128656685744206)) (node (lf 1089971177462849682) (lf 14430036119) (lf 3383707) (lf 1089971177462849682))) (node (node (lf 10403111059) (lf 139100906021021) (lf 15638257831) (lf 3506545)) (node (lf 127005338427527) (lf 58829174317131) (lf 13577380161132188991568) (lf 128653330300956)) (node (lf 11812593834) (lf 8855446076609772716176) (lf 13872528070709319761976) (lf 136354475212896)) (node (lf 1499191) (lf 136904298930377) (lf 3277107) (lf 1499191)))) (node (node (node (lf 9799024774) (lf 66524816023605) (lf 68725987057693) (lf 3178821)) (node (lf 102814874558611) (lf 11806492703664705601584) (lf 136905372803241) (lf 3539325)) (node (lf 32438747488267) (lf 15906480331) (lf 1666395090623021106) (lf 126456051843126)) (node (lf 132503030849705) (lf 14564368595) (lf 139104597278908) (lf 132503030849705))) (node (node (lf 109962438189190) (lf 11584825526706189451290) (lf 6510338135) (lf 3375457)) (node (lf 1269911) (lf 56630151012359) (lf 129758144315562) (lf 123154966773776)) (node (lf 1053944579064430763) (lf 13893189830) (lf 139104933028083) (lf 113262583201856)) (node (lf 32439284424723) (lf 52232641372183) (lf 8657838145) (lf 32439284424723))) (node (node (lf 43431850270727) (lf 68723570860061) (lf 194620672491619) (lf 3391851)) (node (lf 56628003282983) (lf 7047094345) (lf 139104127639725) (lf 1917034)) (node (lf 15906218125) (lf 114912858284177) (lf 1990839) (lf 138552290541646)) (node (lf 3825639475) (lf 66526426882133) (lf 3260709) (lf 3825639475))) (node (node (lf 14161240211) (lf 139101174472877) (lf 15503777959) (lf 3424627)) (node (lf 3288670247) (lf 129206509478091) (lf 132507057856721) (lf 138548935098396)) (node (lf 35737416622125) (lf 63227757748243) (lf 16712016089) (lf 133056342933606)) (node (lf 11437260579666835947558) (lf 1117015867454570696) (lf 3424567) (lf 11437260579666835947558)))) (node (node (node (lf 4764852231) (lf 136902151184567) (lf 15101305037) (lf 3342661)) (node (lf 12550627475) (lf 12953559217) (lf 1117024664621220008) (lf 3441023)) (node (lf 10994736874783114616842) (lf 15906611405) (lf 16309313747) (lf 136351656640566)) (node (lf 132504104607917) (lf 14832836821) (lf 1056831) (lf 132504104607917))) (node (node (lf 2885804043) (lf 102816351084699) (lf 53332690051161) (lf 3490145)) (node (lf 1843357) (lf 113812943986823) (lf 62129722712141) (lf 133050571571216)) (node (lf 3288703019) (lf 62128917192783) (lf 139104933028021) (lf 128655746220096)) (node (lf 11289668611578937106450) (lf 12617996332616565440534) (lf 3293443) (lf 11289668611578937106450))) (node (node (lf 44533509398543) (lf 95509714816837451367415836) (lf 1892455) (lf 3178861)) (node (lf 10846928735012546469894) (lf 15638012103) (lf 139104127393965) (lf 2064508)) (node (lf 11142112670088899674150) (lf 132506252353741) (lf 1117025763931635894) (lf 131955757547606)) (node (lf 12416622771) (lf 66526963769429) (lf 3162411) (lf 12416622771))) (node (node (lf 1237015) (lf 9298010295745849426076) (lf 62129454243913) (lf 3342709)) (node (lf 7046832169) (lf 129206509461643) (lf 132506990739664) (lf 117659421818926)) (node (lf 62125695688721) (lf 16309199059) (lf 2072701) (lf 133056611369066)) (node (lf 12416639155) (lf 14161633435) (lf 3391803) (lf 12416639155)))) (node (node (node (lf 10134560903) (lf 1116998273120780468) (lf 16980353229) (lf 3440975)) (node (lf 1532059) (lf 1679561) (lf 1630362445917274154) (lf 1179664)) (node (lf 129204361732267) (lf 12322848423588720623686) (lf 68727597867123) (lf 117660227125306)) (node (lf 7084346957107568115856) (lf 1761367) (lf 8658067569) (lf 7084346957107568115856))) (node (node (lf 11476885643) (lf 103366643761306) (lf 12987084341976450662480) (lf 3359079)) (node (lf 12953297041) (lf 1035945575865450695) (lf 68727060930605) (lf 1425454)) (node (lf 7315267629) (lf 62128917192777) (lf 1135041812513849524) (lf 138551351017536)) (node (lf 133603213615283) (lf 119311441649815) (lf 3449251) (lf 133603213615283))) (node (node (lf 3422740499) (lf 103916399665309) (lf 1612345848116068390) (lf 3375473)) (node (lf 127005338443943) (lf 15638143177) (lf 1974385) (lf 113260167282716)) (node (lf 97318524510375) (lf 8265082710607389065360) (lf 66527500640313) (lf 126458870415456)) (node (lf 16443187381) (lf 123709622509769) (lf 3457327) (lf 16443187381))) (node (node (lf 14429642899) (lf 4362592303) (lf 66528037642313) (lf 3424633)) (node (lf 15637749927) (lf 5436448843) (lf 1085497268139327664) (lf 133052584837166)) (node (lf 62126769446953) (lf 16309182611) (lf 14020102025498824769596) (lf 136355548954736)) (node (lf 12282388631) (lf 14765605018) (lf 3350935) (lf 12282388631))))) (node (node (node (node (lf 1138823) (lf 66524279136309) (lf 53332555767837) (lf 3506497)) (node (lf 1269787) (lf 35738222010417) (lf 132506789404873) (lf 3391869)) (node (lf 32438747504683) (lf 7315628109) (lf 1666395641519816786) (lf 113261912113206)) (node (lf 132503030849709) (lf 6241853525) (lf 139104127525053) (lf 132503030849709))) (node (node (lf 13356032135) (lf 11584834534455804051498) (lf 139103053717661) (lf 3473751)) (node (lf 12684861595) (lf 56630151028807) (lf 129207851638955) (lf 105562780467216)) (node (lf 129204361715851) (lf 114363102478534) (lf 13724918087124272185396) (lf 133053390143546)) (node (lf 63225610018867) (lf 52232775720983) (lf 8658034753) (lf 63225610018867))) (node (node (lf 918828892453707914) (lf 35738222026781) (lf 123709823844560) (lf 3309929)) (node (lf 1482925) (lf 5973286983) (lf 132507057873101) (lf 1753174)) (node (lf 12685025453) (lf 114912858316945) (lf 2039991) (lf 131955220676686)) (node (lf 1089973376486105234) (lf 972895731106496662) (lf 3178789) (lf 1089973376486105234))) (node (node (lf 12013723795) (lf 106115557138589) (lf 128108608413863) (lf 3539313)) (node (lf 1035927981531660455) (lf 58829174300683) (lf 13577380161132188991536) (lf 131951865233436)) (node (lf 11812593830) (lf 1728595) (lf 16712114409) (lf 138553498501216)) (node (lf 31339772796967) (lf 1008925627905638600) (lf 3326259) (lf 31339772796967)))) (node (node (node (lf 1105927) (lf 66524816023593) (lf 68725718556701) (lf 3195205)) (node (lf 10537361555) (lf 11806492703664705568816) (lf 132506789159081) (lf 3359103)) (node (lf 58827831894059) (lf 13758980237) (lf 16443662563) (lf 128655075131446)) (node (lf 106114751783057) (lf 14832804051) (lf 139104060407996) (lf 106114751783057))) (node (node (lf 109962438246537) (lf 11584834533905444192282) (lf 6510338127) (lf 3408225)) (node (lf 1261718) (lf 12027664488512367419398) (lf 129207784521898) (lf 126453501706256)) (node (lf 1053937981860438154) (lf 1712209) (lf 139104664576213) (lf 117660629778496)) (node (lf 63225878470707) (lf 12617996333166656897094) (lf 3162371) (lf 63225878470707))) (node (node (lf 43433863553039) (lf 68723839311925) (lf 15705358563) (lf 3441003)) (node (lf 30239724199943) (lf 7047159881) (lf 139104396091597) (lf 1966192)) (node (lf 1433647) (lf 132506252353743) (lf 1892567) (lf 123159664394326)) (node (lf 4094074931) (lf 53332287348809) (lf 3309861) (lf 4094074931))) (node (node (lf 14161436819) (lf 139100905971869) (lf 1044962122311188646) (lf 3539315)) (node (lf 3825541159) (lf 15772262603) (lf 132507057856689) (lf 100067235512366)) (node (lf 35737416622121) (lf 1522263958689046546) (lf 16712016057) (lf 136354877866086)) (node (lf 11437260579666835947542) (lf 14832787659) (lf 3473719) (lf 11437260579666835947542)))) (node (node (node (lf 2617434119) (lf 136902151184565) (lf 16980386013) (lf 3211591)) (node (lf 1269907) (lf 12953526449) (lf 1925227) (lf 3473791)) (node (lf 10994736881380184383498) (lf 15906480269) (lf 16309313715) (lf 138550679928886)) (node (lf 132503030833297) (lf 16443449557) (lf 778303) (lf 132503030833297))) (node (node (lf 5033287691) (lf 846779546229620890) (lf 12986944728738600517712) (lf 3514795)) (node (lf 1581201) (lf 118210990497927) (lf 62129722712109) (lf 136349106503696)) (node (lf 4094009387) (lf 53331750412305) (lf 139104664330421) (lf 131954281152576)) (node (lf 11289920815357093109778) (lf 119311441748167) (lf 3326211) (lf 11289920815357093109778))) (node (node (lf 14027202705) (lf 106115557187765) (lf 57731273482279) (lf 3244397)) (node (lf 10847144907794660253702) (lf 14564335817) (lf 1080994218401956012) (lf 100066027552796)) (node (lf 11142112670088899674126) (lf 132505178579089) (lf 2039929) (lf 133055269191766)) (node (lf 12685058227) (lf 66526963769417) (lf 3244331) (lf 12685058227))) (node (node (lf 47832446984211) (lf 9298023808193998979228) (lf 62129454243881) (lf 3252619)) (node (lf 7046897705) (lf 15772246155) (lf 132506990739632) (lf 123156980039726)) (node (lf 35737416605713) (lf 14295916691) (lf 68727329366109) (lf 136355146301546)) (node (lf 12416639143) (lf 14765670602) (lf 3473723) (lf 12416639143)))) (node (node (node (lf 11208302727) (lf 1116994424628740264) (lf 16980353181) (lf 3490127)) (node (lf 12550627475) (lf 1745097) (lf 1630361895557480490) (lf 85771570872336)) (node (lf 102815948431499) (lf 12322848423588720623630) (lf 66528306159701) (lf 123157785346106)) (node (lf 8855234388183685070992) (lf 52232775721043) (lf 8658067553) (lf 8855234388183685070992))) (node (node (lf 13624369291) (lf 102816283967642) (lf 12987084341976316444752) (lf 3408231)) (node (lf 123158188490896) (lf 1035945575462789254) (lf 13429734148749316948012) (lf 1490998)) (node (lf 7315365933) (lf 53331750363153) (lf 1135043461982617780) (lf 117661569302606)) (node (lf 102816619585683) (lf 14430134471) (lf 3482023) (lf 102816619585683))) (node (node (lf 5570256915) (lf 139100906021045) (lf 1612345298024710182) (lf 3441009)) (node (lf 100616656707719) (lf 14564270217) (lf 62129722695729) (lf 117658213859356)) (node (lf 96768768688294) (lf 8855378520966094717072) (lf 13872528070710125199448) (lf 128657893703776)) (node (lf 12685058197) (lf 136904298930391) (lf 3506479) (lf 12685058197))) (node (node (lf 12282159239) (lf 4228341815) (lf 13282160193960348811304) (lf 3449251)) (node (lf 12416589993) (lf 6241755211) (lf 1990771) (lf 136351119769646)) (node (lf 62126769446929) (lf 1089988771796639890) (lf 14020102025498287898684) (lf 138554572243056)) (node (lf 12282290327) (lf 120960373571738) (lf 3375425) (lf 12282290327))))) (node (node (node (node (lf 1204359) (lf 35737953558569) (lf 68725987057741) (lf 3522881)) (node (lf 12550643867) (lf 96718788228421268288241712) (lf 132506789404841) (lf 3416479)) (node (lf 58827026571307) (lf 14027432139) (lf 1666395641519816754) (lf 117659958689846)) (node (lf 106114751783081) (lf 7852466261) (lf 139104597410012) (lf 106114751783081))) (node (node (lf 891803995751907463) (lf 11584834534455804051482) (lf 139103053652125) (lf 3490135)) (node (lf 14832607389) (lf 56630687899719) (lf 129758144512202) (lf 113259361976336)) (node (lf 129205167022219) (lf 13960339658) (lf 13724936101522781667380) (lf 136351925076026)) (node (lf 63225878454323) (lf 48934106488855) (lf 8657969249) (lf 63225878454323))) (node (node (lf 918828892453732493) (lf 68723839311931) (lf 1859683) (lf 3342697)) (node (lf 12081004712) (lf 7047028807) (lf 132507057873069) (lf 1835104)) (node (lf 15906250925) (lf 123709085573321) (lf 1990887) (lf 133054732320846)) (node (lf 1089973376620322962) (lf 1777753) (lf 3195173) (lf 1089973376620322962))) (node (node (lf 14161207443) (lf 139101174472885) (lf 15504007367) (lf 3359091)) (node (lf 1035923583082487942) (lf 1486246156249423882) (lf 13577380161132188794928) (lf 133051376877596)) (node (lf 11745444006) (lf 63227757764691) (lf 16712114393) (lf 128658296356966)) (node (lf 31339772796951) (lf 1117015867454570708) (lf 3359031) (lf 31339772796951)))) (node (node (node (lf 1543626759) (lf 106115288719541) (lf 68725718491165) (lf 3227973)) (node (lf 102814874558603) (lf 106115557171377) (lf 1117024664621465768) (lf 3383707)) (node (lf 58827026554891) (lf 14832771277) (lf 16443662547) (lf 131953610063926)) (node (lf 132504104607919) (lf 16443416787) (lf 1139544861982818492) (lf 132504104607919))) (node (node (lf 1138699) (lf 103916399648939) (lf 6376054863) (lf 3440993)) (node (lf 1286289) (lf 118211393167559) (lf 1941613) (lf 128652524994576)) (node (lf 1053944578930204810) (lf 53331750412365) (lf 139104664576181) (lf 123158187999296)) (node (lf 63225610002451) (lf 12617996333166656897046) (lf 3187075) (lf 63225610002451))) (node (node (lf 43433863536651) (lf 68723839311917) (lf 16242229475) (lf 3457387)) (node (lf 56628540203047) (lf 14027399367) (lf 139104396091565) (lf 1982578)) (node (lf 26941189349415) (lf 123709085573265) (lf 1892535) (lf 126458199326806)) (node (lf 4094107701) (lf 66526963769431) (lf 3326245) (lf 4094107701))) (node (node (lf 98966516703378) (lf 139100905906333) (lf 1908841) (lf 3277173)) (node (lf 7046766631) (lf 15772278987) (lf 132507057660081) (lf 102266258800686)) (node (lf 35737416622097) (lf 14430150867) (lf 136905641238745) (lf 138553901154406)) (node (lf 11437260579666835849238) (lf 14832787611) (lf 3522871) (lf 11437260579666835849238)))) (node (node (node (lf 4764917767) (lf 136902151184553) (lf 15101304989) (lf 3162443)) (node (lf 12550627467) (lf 106115490054320) (lf 1630362445917470794) (lf 3506559)) (node (lf 102816082665643) (lf 1695823) (lf 1099011914909499570) (lf 105565599039546)) (node (lf 132504104607913) (lf 16443482325) (lf 210015311609918) (lf 132504104607913))) (node (node (lf 2885902347) (lf 103366643826858) (lf 12987084341976450695256) (lf 3539297)) (node (lf 1843345) (lf 118211393151111) (lf 68726792478765) (lf 138548129792016)) (node (lf 7315234859) (lf 62127843434513) (lf 1135043461982863540) (lf 133053792796736)) (node (lf 102816619602099) (lf 14564384979) (lf 3350935) (lf 102816619602099))) (node (node (lf 936845489248239752) (lf 106115557187757) (lf 1612345848116297798) (lf 3309933)) (node (lf 100617059377319) (lf 15638077641) (lf 1135037413930401964) (lf 102265050841116)) (node (lf 11142112670088899641358) (lf 132506252353737) (lf 66528306077785) (lf 136353804124246)) (node (lf 16443154611) (lf 123709622509781) (lf 3359023) (lf 16443154611))) (node (node (lf 47832446984199) (lf 4362592315) (lf 66527500755017) (lf 3375481)) (node (lf 11879653543) (lf 1053955576194228362) (lf 132506990543024) (lf 126455514972206)) (node (lf 62126769446957) (lf 16309215443) (lf 14020102025498824900700) (lf 138554169589866)) (node (lf 12416639127) (lf 120960373571738) (lf 3522875) (lf 12416639127)))) (node (node (node (lf 13355786375) (lf 1116998273120780456) (lf 139103322218709) (lf 3162451)) (node (lf 12550627467) (lf 1745101) (lf 130307900334283) (lf 95667175669776)) (node (lf 129205167038635) (lf 12322848423588720590862) (lf 66528306159669) (lf 126456320278586)) (node (lf 8855301943827363070096) (lf 48934106587207) (lf 8658067521) (lf 8855301943827363070096))) (node (node (lf 13624500363) (lf 1548349) (lf 15101305049) (lf 3424615)) (node (lf 160532187676712) (lf 1035945575865442438) (lf 13429788191944845393964) (lf 1523770)) (node (lf 11879686315) (lf 62128917192721) (lf 2040051) (lf 123159127523406)) (node (lf 133603213631667) (lf 118211661586583) (lf 3514795) (lf 133603213631667))) (node (node (lf 5570453523) (lf 103916399599773) (lf 15638257891) (lf 3457393)) (node (lf 100617059360903) (lf 8560262142083443769480) (lf 62129722499121) (lf 123155772080156)) (node (lf 96768768688294) (lf 8855446076609906966672) (lf 13872528070710125199416) (lf 131956428636256)) (node (lf 16443220149) (lf 136903762043081) (lf 3522863) (lf 16443220149))) (node (node (lf 14429642887) (lf 4228341807) (lf 13282196222757367775272) (lf 3187075)) (node (lf 15637815465) (lf 7315497035) (lf 64329148555347) (lf 138550143057966)) (node (lf 91882494582086001678942224) (lf 1744981) (lf 139104664527069) (lf 136355683172466)) (node (lf 828762948696850582) (lf 14094516378) (lf 3408193) (lf 828762948696850582))))) (node (node (node (node (lf 1204363) (lf 66524816023607) (lf 53332555702301) (lf 3547567)) (node (lf 1286299) (lf 11806492703664705601592) (lf 136905372803273) (lf 3441021)) (node (lf 58827831877675) (lf 14832738507) (lf 1666395641519685682) (lf 123157516910646)) (node (lf 97318524493969) (lf 7852499029) (lf 139104597409980) (lf 97318524493969))) (node (node (lf 92368641532038) (lf 11584834534455803985946) (lf 9298167940976408625308) (lf 3318163)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 129758144512170) (lf 117657408552976)) (node (lf 837765199746654346) (lf 13960339654) (lf 13724936103172250435636) (lf 138550948364346)) (node (lf 63225475784723) (lf 52232641470487) (lf 8657969217) (lf 63225475784723))) (node (node (lf 25839664226315) (lf 68723570860085) (lf 63229100089443) (lf 3359083)) (node (lf 1368103) (lf 5973352521) (lf 139104127639757) (lf 1884262)) (node (lf 15906349229) (lf 132505178595529) (lf 1990871) (lf 136353267253326)) (node (lf 1482805) (lf 53332287348821) (lf 3227941) (lf 1482805))) (node (node (lf 12013756563) (lf 106115557073053) (lf 15504007335) (lf 3391859)) (node (lf 1035927981128999046) (lf 13893214411) (lf 13577380161131920359472) (lf 136349911810076)) (node (lf 1450033) (lf 63227623530515) (lf 16712114361) (lf 131956831289446)) (node (lf 30239992635415) (lf 1117012018962530504) (lf 3408183) (lf 30239992635415)))) (node (node (node (lf 2617368583) (lf 106115288719529) (lf 15101305045) (lf 3293509)) (node (lf 12550643867) (lf 12953559225) (lf 1117020816129196200) (lf 3408255)) (node (lf 58827831861259) (lf 15906513101) (lf 16443662515) (lf 133053121708086)) (node (lf 132503030849681) (lf 14295916693) (lf 1056863) (lf 132503030849681))) (node (node (lf 1812062219) (lf 103916399583387) (lf 1843297) (lf 3473761)) (node (lf 1581213) (lf 127007486189767) (lf 68727060930667) (lf 131951059927056)) (node (lf 1053944579064422538) (lf 53331750412361) (lf 139104933028053) (lf 126456722931776)) (node (lf 63225878437907) (lf 12617996333166656798742) (lf 3285391) (lf 63225878437907))) (node (node (lf 43433863536647) (lf 68723839311901) (lf 16242262243) (lf 3539307)) (node (lf 56628003266567) (lf 14564270279) (lf 132507057627309) (lf 2031736)) (node (lf 26941189316623) (lf 132505178595473) (lf 1761463) (lf 128657222615126)) (node (lf 7852204085) (lf 66526426882121) (lf 3162407) (lf 7852204085))) (node (node (lf 116558702747794) (lf 7084401006900703232156) (lf 66528037642343) (lf 3309941)) (node (lf 3825606697) (lf 13893197963) (lf 132506789224625) (lf 105564793733166)) (node (lf 62126769446959) (lf 133605092925651) (lf 1121530463204868280) (lf 131957099724906)) (node (lf 11437260579116744491030) (lf 14832722075) (lf 3359035) (lf 11437260579116744491030)))) (node (node (node (lf 4765048839) (lf 9150449853405433594024) (lf 16980353237) (lf 3359055)) (node (lf 1269899) (lf 178126521466952) (lf 1630362445917470762) (lf 3539327)) (node (lf 96218878664843) (lf 43435743043599) (lf 2007157) (lf 113262180548666)) (node (lf 132503030800529) (lf 9003002018649834406036) (lf 8658067577) (lf 132503030800529))) (node (node (lf 13624254603) (lf 103366643826842) (lf 12987084341976450695248) (lf 3162467)) (node (lf 1843393) (lf 127007486173319) (lf 68727060930637) (lf 1277980)) (node (lf 4094042157) (lf 62128917192781) (lf 1117027414004367540) (lf 136352327729216)) (node (lf 100617462112403) (lf 14564384967) (lf 3416479) (lf 100617462112403))) (node (node (lf 1812127763) (lf 139101174472891) (lf 1612345848116297766) (lf 3342701)) (node (lf 96218610196615) (lf 14027399305) (lf 1135039063399170220) (lf 105563585773596)) (node (lf 11142112669538808283150) (lf 132505178546321) (lf 66528305946681) (lf 138552827412566)) (node (lf 12685090997) (lf 136903762043093) (lf 3408175) (lf 12685090997))) (node (node (lf 12282159251) (lf 4362592311) (lf 66527500754985) (lf 3408249)) (node (lf 12416524455) (lf 1679437) (lf 132506722107568) (lf 131953073193006)) (node (lf 35737416572945) (lf 14430134419) (lf 14020102025498824900668) (lf 133057014022256)) (node (lf 100617327796375) (lf 14765670554) (lf 3277117) (lf 100617327796375)))) (node (node (node (lf 11208417415) (lf 1531963) (lf 139103322218701) (lf 3359063)) (node (lf 1286173) (lf 14228750536) (lf 130307900334251) (lf 100065222246416)) (node (lf 102816082649227) (lf 114912858300615) (lf 68727329415253) (lf 128655343566906)) (node (lf 1466419) (lf 48934106587159) (lf 8658034801) (lf 1466419))) (node (node (lf 909820593553113227) (lf 35738222026805) (lf 15101305041) (lf 3457383)) (node (lf 1417385) (lf 1646665) (lf 13429788193594314162220) (lf 1572928)) (node (lf 12684992683) (lf 123709085573325) (lf 2040039) (lf 126457662455886)) (node (lf 133603213598867) (lf 14430134423) (lf 3547567) (lf 133603213598867))) (node (node (lf 10134659219) (lf 139100906021037) (lf 15638257863) (lf 3482023)) (node (lf 127005875364007) (lf 1663051) (lf 62129454063665) (lf 126454307012636)) (node (lf 96768768688294) (lf 8855446076609906933904) (lf 13872528070710125068344) (lf 133055940280416)) (node (lf 9002857885867424759956) (lf 136904298930389) (lf 3211569) (lf 9002857885867424759956))) (node (node (lf 14429905047) (lf 4228309039) (lf 13282196226605859799080) (lf 3219847)) (node (lf 15637881001) (lf 6241787981) (lf 64329148555315) (lf 102266795671606)) (node (lf 106114751783085) (lf 6241820755) (lf 139104664527037) (lf 138554706460786)) (node (lf 1515577) (lf 1810525) (lf 3440961) (lf 1515577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e0e0b8817b0ddd 0x1e0c34e816f0d45 0xcc421583188f07 0x1e1e169829e8f0b) (w 0x1e2619482cd0649 0x18e23c5c78309cd 0x11bc3b0478d8d1a 0x11bc363478f8eb2)) (q (w 0x1e4e34685fa8f23 0x19e2302c5bf0c09 0x1e5e2ff87958cf6 0x1e6633c867b0cb5) (w 0x5ec145479b89ce 0x9e413b86ea8f3b 0x1e86237855a8f3f 0x1e8e2e0868b0b29))) (q (q (w 0x1a2a3d2c68d0ce9 0x165431487a78d1a 0x17ba3d5c4390f53 0xcf435547ad8d1a) (w 0x16ec31f47af8ece 0x19d23d9c45b0f63 0x1e842ca87a78f4e 0x17563c985d48f6b)) (q (w 0xfca3d2c7a50bc9 0xb5424847b785da 0x1ee618287868923 0x1a3432c47bb864e) (w 0xa7a3dfc68b0f7b 0x10e21a1c3430692 0x19cc32947c18c52 0x2f425e85c70f87)))) (q (q (q (w 0x12f43e1860c8f8b 0x4840b244bd852e 0x1f1e06681508f87 0xa2a3cdc79b0f41) (w 0x1a542ca47c982de 0x1f2e15083288d2b 0x39a3e6c2430dc5 0x1f3e0b0816501ea)) (q (w 0x1bfa3e8c27d0ddd 0xca23e9c27504ee 0x11bc3c547bb8f76 0x1f5608581528f17) (w 0x1f5e13c82750dd9 0x139a3ecc3cd0d85 0x196414584390ab2 0x223edc5fb0c52))) (q (q (w 0x1fc05541bf837e 0x1f7e10381e88fbb 0x161a3f0c2450509 0x17ea3f1c13f0282) (w 0x172405e47e58f5a 0x104c39c47e78b5e 0x130427847e98e5a 0x1b6417686e08fd7)) (q (w 0x1fbe26084a48fdb 0x6ec3f8c11f0011 0x18aa3f9c2370472 0xa223fac6830d0a) (w 0x18cc31847f784ea 0x1afc2d486c48ff3 0x186e319861a8ff7 0x99406245db8bb6))))) (q (q (q (q (w 0x17a62dc85e88ffb 0x1ffe34186850bf9 0x226044808d0011 0x1c6a046c6850be1) (w 0x1d8a400c7150b52 0x16d430848038b3a 0xa7a402c5cd052e 0x1652403c411068a)) (q (w 0x107414f46918d22 0xb9c1fc4809883e 0x16ec2ec480b8832 0x10ac216874a901b) (w 0x1cb4214872a901f 0x204e19f829e9023 0x24c40ac0970011 0x206634685e4902f))) (q (q (w 0x188240dc7970abd 0x1a3430f46218cf6 0x176432f86928c3f 0x20760aa85d98b2a) (w 0xa7a2eec5bf0bb9 0x187c314481f8832 0x208e34286829043 0x1c1c39682070ec1)) (q (w 0x16f43188436904b 0x94c0c280c48b7b 0x20a60bf80c4904f 0x17240d985af0bc1) (w 0x16be30482968367 0x17322e4c1fb02c9 0xfe22dac0bd0b6a 0x1941fb45cd85de)))) (q (q (q (w 0x18260c288288bc3 0x8da2e2c5c50179 0x264055482984ae 0x1c6c21487189057) (w 0x2540488008905b 0x20c6090815c905f 0x1bba419c0950155 0x63414a483584fe)) (q (w 0x20e62a586c6906f 0x2241dc18d0d95 0x111c363483d85de 0x210621586c0907f) (w 0x22421c1bb0011 0x150c35d48458126 0x185e3468616908f 0x110a424c31d0c52))) (q (q (w 0x121c404829f06a2 0x169c39b484b8a5e 0x16943b0484d8b3e 0x168439b484f8b3e) (w 0x168c3b048518e5a 0x188a428c8510b52 0x214e1d784590f62 0x59242ac2ef07e5)) (q (w 0x90c37440df81be 0x1e4c3454857848a 0x93c345c5950512 0x1c7412186de90b3) (w 0x2176223875a90b7 0x123a42fc11f02c1 0x218627a84f305aa 0x218e06a818502c5)))))) (q (q (q (q (q (w 0x213c3ae85a10ef1 0x94c0da8234909f 0xb4c16c84f690cb 0xb4c182836090cf) (w 0x1972434c3270652 0x120c16e486b8b76 0x51c254486d868e 0xa741b0486f827e)) (q (w 0x1e3c27048718536 0x21d6346864690e7 0xb7c2af84990cea 0x11a43af83290a32) (w 0x158243bc58f0a8a 0x21ee27088798f32 0x1d842c788770f1e 0x10a43624877895e))) (q (q (w 0x21fe15b832690fb 0x2ec0fa80870155 0x3ec0c6818f043a 0x220e08582269103) (w 0x86610e80c10431 0x87605f80c30435 0x862442c16d0515 0x19c0e048878a9e)) (q (w 0x19a2033c2350472 0x13cc3ae46698cf6 0x1992444c4ad095e 0x222e2fd868d8d1a) (w 0x1352446c4ad09e5 0x223e27b84f3061e 0x123c27b489181fe 0x135414c830f1127)))) (q (q (q (w 0x225e448889590c2 0x191e14387930c8d 0x85e05f80c3042d 0xfdc1fe830705e9) (w 0x2ac0fa82188f27 0x226e0dd82369133 0x4f410b81f302c5 0xe404c812d025e)) (q (w 0x22040b041f39132 0x42c25786f10ea2 0x17bc34182270af6 0x17ec2fe85c10b6e) (w 0x1b6c42b8409050e 0x204404c8087105a 0x164c2c787570e9e 0x7cc362887d03fe))) (q (q (w 0xad401241f38106 0x7ce44381f2842f 0x15e4440c7ff050d 0x2276204824f110f) (w 0x22720f9c1f31131 0xca244cc5930b1e 0x227e004889d856a 0x1a1a450c6750ac1)) (q (w 0x92433c85790b72 0x228e28c882d0abe 0x229603e80790011 0x229e1fe80ab05de) (w 0xad421d832b064d 0x25c36a80090812 0xd8c45380990126 0x154428285030356))))) (q (q (q (q (w 0x13ec2c78451088e 0xcac27a87ae9153 0x10242ba843b095a 0x1d42455c58f0dbe) (w 0x12b4257832b09ea 0x1b6c20485750876 0x92437f48ad8b1e 0x102445385790132)) (q (w 0x22a428186d306c6 0x22b42a588ab088e 0x13d43b748a98b1e 0x10ec256832b067a) (w 0x1b8435684090aea 0x13d43bb48ab8b1e 0x10ec25684af0656 0x151c37284090aea))) (q (q (w 0x18b445588ad1152 0x16dc2dc86650d06 0x19d433b86790b82 0x1dda2dcc58f0abe) (w 0x1a9a33cc7510a8e 0x123a454c6b10a8e 0x224427b82d108be 0xcac193833d0cf2)) (q (w 0x13cc1a084d488bf 0x151c3b448ab89ee 0x15143a948ad8a96 0x21ea456c8ad0e9a) (w 0x21ee2c784af08de 0x123c430829909a9 0x1dc2455c8911156 0x19e443d874f0a8e)))) (q (q (q (w 0x117c45684511156 0x8742dc85191152 0x1024451445f83fe 0x2ac36d87530132) (w 0x117c2a481f50a9e 0x163c0598293015e 0x1b140f9884103fe 0x75c11b41f590fa)) (q (w 0x208c33b445f83a2 0x1e44257855d0aea 0x7d445584310d96 0x87436685190526) (w 0x1b242a7854b0a8e 0x21040ff858f0d86 0x1b4443e86c503e6 0x2ac1df88a683eb))) (q (q (w 0x21a41f883c28863 0x2415a83290b73 0x10c404980970152 0x87405982931156) (w 0x1d1c3aa854f0a96 0x1b1421581f303ea 0x63427941f390fa 0x12bc06687510de2)) (q (w 0x179c2bd81e9095a 0x17c42e085b70d02 0x6ac20482250bde 0x21c41686db0492) (w 0x164c2c780830132 0x206434041f58e96 0x9240d5857b03d6 0x12b40a08067105a))))))) (q (q (q (q (q (q (w 0x58233bc5930b1e 0x1bc438c8679822a 0x13942bd81710492 0x228e2c786590d02) (w 0x67c0d582370e31 0x228c2e085e503d6 0x13cc3a8833d095e 0x1a9c36d84090cee)) (q (w 0x2cc149828f015e 0x3140fa80ab00e2 0x1d2c3ab874f0e0a 0x7fc2c9874d0ea6) (w 0x15ac29e853f0a86 0x7cc10a82130a82 0x3340b186f283eb 0xb7c3e54677818e))) (q (q (w 0x192431f849508b6 0x179c2f585b70b76 0x164c444867703da 0x7d643e81f48c7f) (w 0x1f2e2c9858f0515 0x59443ec13d0189 0x1c6c379809908be 0x7b40d580c7019a)) (q (w 0x222607d81ff03d6 0xea428481e708b5 0x18e43328889074e 0x1f2c2fd85c10bca) (w 0x10a40ff859302ce 0x1f2e2fd828683cf 0x18e438d85c1048a 0xea4055845b0132)))) (q (q (q (w 0x79c33b863f00e2 0x1d643af873d088e 0x10a43b1875b0e0e 0x150c0ff85930b1e) (w 0x203c2b5853d0a7e 0x7cc2a081f51022 0x7d63f2822483cf 0x3ec06243a9850e)) (q (w 0x15040f386c28c7f 0x4fc09541e783e6 0x16aa0f9c2370476 0x2f400085c30cfa) (w 0x436082810d0cef 0x199a444c4290d85 0x1a3433a48a38d0a 0xe8c0f548a78a0a))) (q (q (w 0x16dc33a85e70abe 0x163c33286670b82 0x1e942af48a98b26 0x141c1d3839b03d6) (w 0xe6e2c9858f1152 0xe9e2e086650a09 0x199633386850c75 0x1e963b5854b0ea9)) (q (w 0x1e9429f85410e99 0x22a644486c48f4b 0x1b3c455c5410d85 0x14f42a08752915f) (w 0x1df42a387549163 0x15243a948b19162 0x151c38748b38e0a 0x1aea387c8b30a9e))))) (q (q (q (q (w 0x67c0fe48b38a9e 0x16b42d58000916b 0x16b616682ba8b57 0x20419483250a9a) (w 0x22de001800705de 0x1ec45cc0770011 0x22de45b80aa9177 0x2aa45ec021064d)) (q (w 0x22da2f0c0930bc2 0x146428348b7812e 0xca42d68324917f 0x230609e812c8b5b) (w 0x7f22ebc6850bad 0x23040b148c38386 0xe2c21348c582ca 0x232610386ce918f))) (q (q (w 0x91411487e5050d 0x22c43c087250356 0x15041cc85930b1e 0x232e3f282268453) (w 0x164c2c78245050e 0x1b5428c8898919b 0x126a467c8cd0e46 0x1c9c22382430c8e)) (q (w 0x1dd43b6877f0dd2 0x1afc4648229119e 0x152c2a085930b1e 0x153c35d88a90a8e) (w 0x21dc3ae42299152 0x8a43b1875b104a 0x4fc0a08861052a 0x79c080812d1182)))) (q (q (q (w 0x22a42a585410a9e 0x2ec0c688688c8f 0x35c323816100a6 0xcac1e183c5118a) (w 0xca419382df07e2 0x24c0438009056a 0x2a404180970132 0xaa323c8a90862)) (q (w 0x38e071821705ae 0x3040ca82710529 0xd3c0714217817e 0xad4193821700fa) (w 0x25c04c80930012 0x22a42a5854f03ce 0x22a2071c0af0c8e 0x2cc2dc41e78862))) (q (q (w 0x2403e82b50652 0x79c04b809301c6 0x21ec37b40e39152 0x21ec39041e78dea) (w 0x79e0f3810b0e3a 0x9c6392810b0df5 0xb5e37582070ddd 0x79c16b810b0d79)) (q (w 0x232444c41e784e2 0x1cc437087730a32 0x8a40f3870b0ee2 0x151c2a585410a9e) (w 0x79c46642d79152 0x1d6c39688250e36 0x152c2a0854f05ae 0x42c11441e79152)))))) (q (q (q (q (q (w 0x1d8c3ba87270dfa 0xd3c1e183c503ce 0x2ec16f83f10656 0x1f415a8329064e) (w 0x26404980870012 0x191c4548083012e 0x38e454843101c6 0x79e3af842b0e89)) (q (w 0x8a6383842b0e05 0xb5e3b0842b0e8d 0x16e63a4842b0ec5 0xff2323c09907ed) (w 0x210436246ef807a 0x74c0e040e381c6 0x21de1a3829e8df7 0xdb4188832109ae))) (q (q (w 0x21ee1fe83f90776 0x22662c981ab0455 0x15ea2dfc5bf0be9 0x102412484a5095a) (w 0xadc3ab86db089a 0x10a42c78329056a 0x230628c85788beb 0x1504204824905ae)) (q (w 0x17d439d85b90db2 0x163c04980870012 0x13ec214842b01c6 0x102412485788beb) (w 0x146416b48cd8b1e 0x16e436c8541119a 0x17d417680870e76 0x10a421580e30072)))) (q (q (q (w 0xb5e2f785c10d02 0x16e639d85410e8d 0x16e4176844d0949 0x146425687a508a2) (w 0x102412488cd0af6 0x13ec214842b0b1e 0x1b6421886da8beb 0x10c446487288f4b)) (q (w 0x233e05786c30a82 0x17d43a484310ead 0x10ac07188cf0f4a 0x2ac03881eb0852) (w 0x1a040d5859305ae 0x16dc2f385ef0b82 0x111425242d78be2 0xefc37780088beb))) (q (q (w 0x2ac03e80790ddf 0x1b6c05788108f4b 0x1e943ab8249048a 0xb5c44c82230106) (w 0x40421485930356 0xc84232844c85af 0x109c188830d094a 0xdec0358237014a)) (q (w 0x2641fe83f90716 0x38c39d871905da 0x2aa052c4290856 0xb5c05287a580f2) (w 0x1f437748cf89f6 0xb5c05288cf0156 0xbb444e46ef89f6 0x24c38b8009113b))))) (q (q (q (q (w 0x38c37780990072 0x13ec16b80a50856 0xb5e03880aa814b 0xe4377c093113d) (w 0xbb4252814110f6 0x152c381889f889a 0x10ac27d88890a9e 0xc92052c0e3014a)) (q (w 0x135c14f8889868e 0x144425281410622 0xbb41fe83f906e2 0x17d422a48cf81c6) (w 0x23342bd8555095a 0x18a4340863b0876 0x17bc2f885c10b6e 0xc9411382a10656))) (q (q (w 0x1b6c20482490652 0x20c04c8087105a 0x1cec3a982ed119e 0x38c2c9858f0eae) (w 0x22c445681010856 0x1d1221dc429014a 0x38c21d8547113e 0x29445684510856)) (q (w 0x113425540a58852 0x116a21dc74505da 0x18e437885b7819a 0xa8401185c102ca) (w 0x9242bd83290d02 0xffc41686db0012 0x2640498087012e 0x144425683fd07e6)))) (q (q (q (w 0xbb425584a9088a 0x10ec2a387570e76 0x163c456870f08a2 0x294214842b01c6) (w 0x113423283288877 0x38c39d82ed0956 0x13ec05284290856 0xbb442045f18876)) (q (w 0x152c22684ab0beb 0x38c05284fb0be2 0x1eb434040a58876 0x6ac11d871a81c7) (w 0x294362443b833e 0xe401d84aa814b 0x18e617683288be3 0x12ac252814110f5))) (q (q (w 0x152c2a3844d05da 0x13d416a83588c77 0x14641cd46f189e6 0x1cf4214873a8737) (w 0x20b6103828a8e1f 0x21ee19e817109cd 0x129a44fc46f0ac1 0xcd443948ad8982)) (q (w 0x163c25684c10eba 0x17d62fa86c490e7 0x1612458c5bb0c01 0x4040b248cd8a2e) (w 0x17bc0f4822b018e 0x58a467c5930bca 0x90c1d448d18046 0x5821d4c5930b1e)))))))) (q (q (q (q (q (q (q (w 0x33437948d38242 0x164c0d588cf03d2 0x96c06245e58bca 0x1976458865c919f) (w 0x22c628b823d0b11 0x161243cc87909cd 0x6ac1d448d58982 0x26444c86bc91af)) (q (w 0x17042f784310106 0x11bc19e84e10cb2 0x40425684c10d96 0x1a6422684ab094a) (w 0x163c36686c70d82 0x17be21585470a96 0x113421885f10ddd 0x1b1421585ef0b72))) (q (q (w 0x2941cc854b0a8e 0x16e605988a90bea 0x17be21880970ddd 0x1b14408842b0e52) (w 0x16e62dc85f5040e 0x22ba2f8c2b50011 0x16e636285b90852 0x1bbe38385430ec1)) (q (w 0x10a4408c54f0d85 0x1c142f78702915f 0x17d42158429115e 0x11322dcc6c50b72) (w 0x11322f7c53f0a7a 0x22be2a487058a9a 0x26400488d1024d 0x14c1fc85e1116e)))) (q (q (q (w 0x131c14f8361082e 0x12ac25284c90982 0x23661948325059a 0xfcc40fc417103d) (w 0x11942a8851111b7 0xb3446c85ef115e 0x236a288c329064a 0xc9416685110776)) (q (w 0x14462fa80a50652 0xeec159881707f9 0x2366420873c8567 0x1c6c43987bd0bc9) (w 0x236421587590d52 0xb6c012815900aa 0x49c00483c305a6 0x26404980a90086))) (q (q (w 0x16e41fe8083012e 0x79c2a0854f0452 0xacc264841b0a22 0x106420b84a5053e) (w 0x152c22684ab014a 0x2aa3dec5f50a8e 0x1ef63de83ed077e 0x2cc32c88730d51)) (q (w 0x235c2f2872d0b82 0x10ac3ac86dd0e36 0x8a42a085b9014a 0x113425281e70a9e) (w 0x20c2a3854b0a22 0x1ef41fc80870132 0x79e28888d90bea 0x14440f3880f0e1d))))) (q (q (q (q (w 0x8a61c9853683cf 0x199a288c1d50b11 0x97c06245b98bae 0x140c25688cc8b83) (w 0x179603683968baf 0x21522fac09b07ed 0xca41dd82ad103e 0xab440f466785de)) (q (w 0x1932387c32907e6 0x1ef62f9865f8cbe 0x203e08588990936 0x21ce2c581dd0b09) (w 0x233609f814302c1 0x39a46cc0f502c1 0x5840b280f5003e 0x237e0ea853691bb))) (q (q (w 0x1c3e19483bb0e1d 0x2386462803902c9 0x105c20c82b3053d 0xace1dd80a507e6) (w 0x162c2c281dd0a6d 0xfbc14e83090777 0x15040f380a505ea 0x17c4471c03b0a8e)) (q (w 0x2ac159803b0126 0x6ac11242b38782 0x5842dd86ed0be6 0x125409684ed0c9a) (w 0x8f4256814709a6 0x1ee41c985890b0a 0x79c2c9807d0786 0xb9c05280990106)))) (q (q (q (w 0xfbc1f888e3064e 0x2415982df0076 0x1af22f8c03b0126 0x26404185f1101e) (w 0x17c60f386c905be 0x1bd4326810b0931 0x13b42f981610b76 0x51c2698225025a)) (q (w 0x16242c2823d095a 0x6ac1e187b90726 0x164c223871d114a 0x264041854b03ce) (w 0x238c19382e7014a 0xb7c01d83ef07e2 0x79c36485f10566 0x12643de82268be3))) (q (q (w 0x58437c86ed8216 0x51c269812d09da 0x16242c2823d095a 0x22941e187b90726) (w 0x79c2c987710e46 0x29404c80830a8e 0xfc4471832705ce 0xacc16f803b07de)) (q (w 0x1bac2f988828f7b 0x13b432681610b76 0x51c2698495025a 0x16242c2823d095a) (w 0x111c1e187b90726 0x1c2c38486ff114a 0xb9c19387bd0be2 0x2641f783f111c6)))))) (q (q (q (q (q (w 0x2942c980830076 0xacc2a5854f03ce 0x10c436040a585be 0x29636280a50856) (w 0x179c0f3c6850c91 0x2ac1df83fc8863 0x29419488408b77 0xdea052c6c50566)) (q (w 0x83c14a42b3871a 0x17ce1a383268be3 0x134a324c1d50381 0x294454464d89da) (w 0x1bae2df8222814b 0x1252241c48309e1 0xe542c547b9895a 0x187633e861c8f7b))) (q (q (w 0x1d2230ac67d0c29 0x103c403480f8a32 0x21061a58442900f 0x1e762c9858f0f39) (w 0x1aba441c2570b11 0x5bc454c6f702da 0x1e0c45448e38296 0x227e2c7889e9153)) (q (w 0x8ea472c4af0af5 0x7c05548e78202 0x23ae1f880aa91d3 0x9ca476c4af09c9) (w 0x19ec31e48ef817e 0x19ee208829e8c7b 0x672478c2490dad 0x3f424748f38186)))) (q (q (q (w 0xa7a47ac4f109ea 0x23e61ea88f787b2 0xa7a47dc14304dd 0x103c33d43e187c2) (w 0x1cbc223873091fb 0x175e2eb849491ff 0x24062c4814709a5 0xd1440949038b0a)) (q (w 0x16040ee853a9027 0x24161aa829e8a77 0x241e360842d0d85 0x1612402c8050179) (w 0x33436349098726 0x243603280809217 0x243e2cd85a90e71 0x1982488c33d0871))) (q (q (w 0x3dc06249138c66 0x106417583f8922b 0x7d60fa87f6922f 0x162248cc2ed0641) (w 0x6cc05e491b8826 0xff418383f68367 0x24761068608860f 0x1e9e2ca87a70abd)) (q (w 0x1ea421a491f8a32 0x151c2a5844c8f53 0x248e0a385849243 0xfdc1f9803b05e9) (w 0x16741278286924b 0x168c40d8286924f 0x24a604c82369037 0x24ae23685170ab5))))) (q (q (q (q (w 0x1252496c19509e5 0x208421c492f895e 0x11b427b4931875e 0xf7c1f0493382ce) (w 0x24161a8890487c3 0x24d60ea81dd0469 0xc9246cc8d902c9 0x131c252403b8076)) (q (w 0x18c249cc2e9126f 0xce427046319226 0x854062491388e2 0x24f619784389277) (w 0x49a49fc68f0b29 0x10243d449418282 0x1a0c342868e9287 0x15d62ba86838b2a))) (q (q (w 0x15da308c611052d 0x1ffc2bd46858d02 0x135c0a084aa8d1f 0x189631986248fff) (w 0x8ac319c5bf0d2d 0x181c2f6422b8b2a 0x16540f586970bdb 0x25161a583248c0f)) (q (w 0x14924a3c3db0885 0xc3c2214949839e 0x1efc2ca494b8622 0x253623784548f7f) (w 0x1612306c60d052d 0xba4192494f8a52 0x254e14f881312a3 0x2556175841107e5)))) (q (q (q (w 0xa5a172c03305c9 0x4e425e460f8c1e 0x255e3378522897b 0x115422d80ed08fd) (w 0x2126424843892b3 0x16524adc09d07f9 0x105c2c246338c66 0x18ce319822492bb)) (q (w 0x14ac4afc41d0b09 0x258e20787b692c3 0x1e124b2c8090b09 0x18c0044785854e) (w 0x22a614088a892cf 0x1e8229dc3950a75 0xabc43647a18b3e 0x1f8613a87e090db))) (q (q (w 0x24423efc2770fbd 0x10a449849118b4a 0x21662ce88589263 0x23edc5a30fb5) (w 0x16cc00045b18b62 0x16ce2e180bc8003 0x2f22e1c5c70179 0x182c14b40bd8b96)) (q (w 0x171e34b8594852f 0x18da2cac6930b29 0x19f42e745cb8cfa 0x174633e85d08b9f) (w 0xa5a2e2c67f0b89 0x19cc2e142978cfe 0x182e339860c8b87 0x183a2d8c6270b61))))))) (q (q (q (q (q (q (w 0x17e42f1460d8c4e 0x62fc80008bc7 0x1f822fcc30f0c99 0x167c3c5460f8b3a) (w 0xf3c1e4860c8c4f 0xf3e15083208793 0x13540a280bf1125 0x193612182868c6f)) (q (w 0x19ce23a84771009 0x7ca33ec0390255 0x17ea33fc00700d2 0x1efc27246938f46) (w 0x1e2e17383248d2f 0x13523f0c4cb11e9 0x135627884f7028a 0x8da449c90112bd))) (q (q (w 0x9342da4085810a 0x257e04a80089203 0xa224b4c86b09c9 0x1a4c145468f8d1e) (w 0xa2c3cb856092d7 0x13d4278816708da 0x25be083880492db 0xfda34bc4af0d2d)) (q (w 0xc141f9497186c6 0x1866334861892e7 0x12602482a90639 0xc9a154c2131275) (w 0x162249dc0030576 0x50426b4975871a 0x1ffe3ff84a492ef 0x1912321c60d0c85)))) (q (q (q (w 0x183432a49798002 0x1714320847a8cab 0x25f61f8832492f7 0x12e625c84b71009) (w 0x3124bfc4af09c1 0x14bc481498183ae 0xb7c04183f89307 0x261e2978584930b)) (q (w 0x139a3ffc2ed0ffd 0x262e14589898cba 0x162a4c4c9890511 0x11b4278498d83ba) (w 0x108c212829e931f 0x16d432b44238b16 0x24261c88908884b 0x194c25d49918776))) (q (q (w 0x264e2a588f48977 0x265627a82d509e5 0x25262ad89490ac1 0x265e17f82fb0631) (w 0xc64019800d0001 0xc2417a400d863a 0x16141c683ba9333 0x6c60f281b09337)) (q (w 0xdaa0f2c0650011 0x176282850300ba 0xdae26182eb0949 0xb9618e82e50631) (w 0x138427383030979 0xbec24a44bd88de 0x16d4322499d8606 0x15e43fa8434933f))))) (q (q (q (q (w 0x27417983f89343 0x8ec12f812a9347 0x269e12b8238934b 0x8ec4d4c6fb0471) (w 0xb4c16c87ea9357 0x26be2fd828a935b 0x26c61fc806906f5 0x26ce12286930fed)) (q (w 0x15e227cc4ad09f1 0x1ac33f49b58aae 0x95408e82388cff 0x26e617a83f8936f) (w 0x24941bd800700d2 0x1e9c45882869377 0x12ac18889769163 0x174c0884977894a))) (q (q (w 0x16ba088c1310b86 0x1a52098c2e50c2a 0x1fd42bd42e58b7a 0x174e26585848b7b) (w 0xfe41b182df0bad 0x130c25245d787ee 0x1fd6243829e8c2b 0xf5e1ee83d7053d)) (q (w 0x1e1e1c8830d0f0d 0xfca4dec4c309e1 0x21bc2c549b19362 0x914143486f8992) (w 0x270612287f6937f 0x162249bc2eb126d 0x140a4e1c53104b6 0x224e2c6910cd2)))) (q (q (q (w 0x77429c489b9136 0x271e29880c48a73 0x1faa4e4c13d0331 0x6d406249cb920a) (w 0x273619584f6836b 0x161a4dec9051379 0xc241f949cf895a 0xc3414f49d18622)) (q (w 0x27560de823693a7 0x161a4bfc33112fd 0x132c4a749d7899a 0xdc440f894f853e) (w 0x276e16f83ce93b3 0x1ffc4bb829d1361 0x277e1c487b693bb 0x177a4f0c2e71361))) (q (q (w 0x161a0bec17d0b8a 0xe343db45df8992 0x260c14f49e3872a 0x278614e89e09307) (w 0x261e40f8987053d 0x13924eec2ed13b9 0x131c1dd49e58c62 0xe444ef44c7853e)) (q (w 0x1856174861493bf 0xbb43db897d07f1 0x5c30982aa8f6f 0x184a4bec457052e) (w 0x9a43fe4297852e 0x5d40bc85b48c27 0x255e30689568ffb 0x21da4f3c30909e1)))))) (q (q (q (q (q (w 0x242414f48778682 0x18da4f4c4c1135a 0x279c26a46378612 0x18de31b88f493cf) (w 0x19ba4f5c4851259 0xf3421c49ed8c1a 0x27c61b983f693df 0xeea087c10f0935)) (q (w 0x134a4f9c29d0996 0x137c14549f5853a 0x1e542fd84390ac2 0x1a5434887a30ff2) (w 0x244431884e689bf 0xac41934631867a 0x27e623784e693ef 0x131a4fdc5191035))) (q (q (w 0xb3c19344c79012 0x27fe2df822693fb 0x2492500c4cd0551 0xdea501c29f0712) (w 0x104c4204a0580d6 0x16142b684f0940f 0x5142c34a098996 0x16f62de84349417)) (q (w 0x94c0624a0d8812 0xcf44f28910941f 0x284620489a093cb 0x1023cdc46f0f35) (w 0x7c0f240418616 0x16cc2e8811283cb 0x1746090823a8227 0x8ea509c2490af5)))) (q (q (q (w 0x19744764a15824a 0x82412582868cbb 0x5a40b585b2942f 0x91446589c09433) (w 0x286e18084be9197 0x28760b4816b0179 0x8ea50fc09907f9 0x288e11c8a2183a6)) (q (w 0x572512c41d0b15 0x99c0624a2788c2 0x48411c426384c6 0x28a6277816284cf) (w 0x28a2515c18302c1 0x74c2c4446188c2 0x28b606c80c49453 0x19ea517c02302c9))) (q (q (w 0x1a41f9467b8722 0x1e542ad406987f2 0x112c28a85509463 0x28d60dc82349467) (w 0xf961f2829b07d1 0x219a1f4c9ed1291 0x11a40734949831e 0x50c0a2858a93db)) (q (w 0x841e08080946f 0x28ee07c80e69473 0x13d2507c255141d 0xabc14f4a3d8286) (w 0x207c1fb42af9016 0x2fc0c18860947f 0x290e2ee81529483 0xd62522c92f0ec5))))) (q (q (q (q (w 0x24c0554a47860a 0x74c1394a4980f2 0x8ea526c1431497 0xe2c4e94a4f83ee) (w 0x2ea4e9c3fd07f2 0x4cc33b4a51831a 0x295608f89aa94a7 0x19760bd865d1381)) (q (w 0x1aa252bc2430fed 0x5bc0b6875d069e 0x8ec12981c094b3 0x25042524a5b8472) (w 0xb344e949418956 0x19da52ec329064a 0x140a064c0cf0192 0xa5c15540cf888e))) (q (q (w 0xaae1868360852f 0x54233bc8a30a0d 0x6ac0f44a5f8bba 0x17562ea815094c3) (w 0x14e2531c2df0935 0x91414445398b02 0xdec1fe4a6582da 0x29a603280aa94cf)) (q (w 0x106c1fc4a6b8126 0x1c0404a6d810e 0x269411b4a6f8006 0xdec1c583f8934b) (w 0x29c6177895b92b6 0x134a1cdc1ab0735 0x29ce14a8587028a 0x1d6253ac38b06f5)))) (q (q (q (w 0xac42f94a77819a 0x135416883268be7 0x25d451f4a79868e 0x21824bac29b082e) (w 0xd1c15d4a7b895a 0x684123822294fb 0x13442c541a184f6 0x2a06257857694ff)) (q (w 0x1412541c2cf0575 0x121c2784a85888e 0x129c18484aa950f 0x2a26153831c8613) (w 0x139a15cc2b90049 0x17640ab4a8b866a 0x1e7c41a87008bb3 0x2076066881c8f3f))) (q (q (w 0x1aea41aca770e0d 0x250c3714a7784fe 0x10441fc4a8d8ef6 0xcf434c4a8f85d6) (w 0x1bae37585c69523 0x26411d4a93848a 0x229e453855c952b 0x58a54bc1150189)) (q (w 0xf343954a998306 0x2a7603583fc9537 0x8d23e8c7d10e29 0x22bc0f884a7028e) (w 0xa9c3954a9f823a 0x75c11a4aa18e5e 0x2a9612f80669547 0x23123dec7bd0a6d))))))))) (q (q (q (q (q (q (q (q (w 0x2902553c1650232 0x233411c4a41899a 0x74455148cd822a 0x14d63de85349547) (w 0x1ef6199833d0e85 0x1ae2554c20d0189 0x1f5c3e8427d84fa 0x164419988488fa3)) (q (w 0x9ec38047d78b26 0x1aea3e9c7d30e2a 0x1af42a7884984f6 0x2ab626084f29557) (w 0x2aa10cc5410431 0x29240044aaf80fa 0x47c524c099155e 0x8662a782189563))) (q (q (w 0x2aaa559c7a50011 0xa4c0b04aab9562 0x1afa10ccaab0432 0x2ac635c8aab84f2) (w 0x26411c4ab58432 0x2ae64b380aa956f 0x2aee2a0854f0439 0x1ae255ec20f1551)) (q (w 0x2af410c8abf94ee 0x1c1a10ccab51576 0x1aca55ac6f304fe 0x1d1255dc7470666) (w 0x14643b8480f901e 0x1ad428c86b0957b 0x2b0e0e0823a9583 0x1bde386827f0ded)))) (q (q (q (w 0x1a7a562c4470e11 0x1b3a34ec69d04fe 0xc4426947d98fb2 0x16242c38121158f) (w 0x2b2e07b81629593 0x12aa48ac45f1229 0x11ac2a84acd8242 0x2b1c2c44acf889e)) (q (w 0xfb428a4ac78b0e 0x2b4e070816295a3 0x31256ac01f02c5 0xd7a56bc1890306) (w 0xd621aec35d0532 0xcc421b435f853a 0x2b6e07d8aca95b3 0x6c256ec46f09c5))) (q (q (w 0xa520d8c1c900b2 0x263446a41c984ae 0x207c2c5498d8982 0x2b8624084f295bf) (w 0x2b8e298825b0b0d 0x110a572c6690a11 0x13042c34ae7920a 0x2bae274858495d3)) (q (w 0xa7a576c5310b09 0x23c1fb4aef86ae 0x2bce085849695e3 0xc9257ac5db02a9) (w 0x200c3964af785da 0x1ecc2ca4803921e 0x204435d47b3888e 0x2be605b86c4921f))))) (q (q (q (q (w 0x243c35f86cf079a 0x9ec423827b04ea 0x2bee1e686c4908f 0x19942844afd8d9e) (w 0xa741ad466588aa 0x9d435f4aff8536 0x2c0e57e86c29603 0x2c160bf82690529)) (q (w 0x150c2a78a9b0e6d 0x3f407c81629537 0x29e614c8a78960f 0x2aa584c489111d) (w 0x20bc0554b0b80ee 0x8e408f8966961b 0xffc1fb4b0f846e 0x2c4e01b80429623))) (q (q (w 0x17e258ac533053d 0xe5429c45f9828a 0x10601b80408a73 0x27b258bc2770d75) (w 0x2bec36149ed8046 0x2576295895c95f7 0x23b24e0c59d1381 0x1dc35d48ed8b32)) (q (w 0x2c6e1a38a869633 0x2392460c5971181 0x46451548e58b32 0x27f616989fc8233) (w 0x2b6250bc597142d 0x15044c94ad98b4a 0x25fe2d2897e9327 0x2992465c2751195)))) (q (q (q (w 0x169c32e4a6584f2 0x2c2605f8b088cbb 0x247a3dac59f0f69 0x1674443491f8b2e) (w 0x27962d289e4910f 0x26ca58ec59b1421 0x9d454949b384ea 0x25b62d1896c9527)) (q (w 0x2b62489c5a51225 0x16744654ad98856 0x29962ce8a649197 0x26ca52ac00714a9) (w 0x167454949b38b3a 0x12f62cf84bc9527 0xc7258fc2430d15 0x10a415383330096))) (q (q (w 0x237e28788de863b 0x24c2443c24f110d 0x312498c59105ae 0x111c22b4b21960e) (w 0x2c961768a5c9647 0xa52593c4b11009 0x199c45b4b29843a 0x8c2318a3a8ccf)) (q (w 0x164c2c88a0c88c7 0x8341328294941b 0x1ad2595c863018a 0x1b62596c7490666) (w 0x4b2597c69b0666 0x2cc6250803d0282 0x314599c20d0529 0x2cde0968160966b)))))) (q (q (q (q (q (w 0x2c2a59cc1fb0155 0x2cf64248b3b8126 0x29f61928a7d0651 0x2ac42481fb02c5) (w 0x37442241fb84fa 0x58401c884902c6 0x37440b41fb83f6 0x7ee0fd827c967f)) (q (w 0x2d063a482a70ed9 0x28462c985911421 0x18ae315882311c9 0x16b2498c2a71261) (w 0xe40b04b43807a 0x214e2c98852968b 0x2d1e1d584fd08a9 0x2d263b6846f0f01))) (q (q (w 0x2c725a5cb3b0011 0x211c2c982490a32 0x1ede19587b6963b 0x129c252803d024d) (w 0xa361468586969b 0x7f223ec99f08f9 0x37400441b7836e 0xfbc17685e111c2)) (q (w 0x9f410f899f8156 0x2d3e42488bb1092 0xec01e85c90155 0x1ca41928b4f0b93) (w 0x2d3e13e884904ea 0x267a2e4c5c90649 0x87c2e4899f9176 0x1a9413e83251092)))) (q (q (q (w 0xcf41988b4f0316 0x2d3e195827d03f6 0x214c23785430e6d 0x1c4395872f018e) (w 0x2ac3ee80df02ca 0xc9401d82a1007a 0x1a8c19a8729064e 0x9d4423872d016a)) (q (w 0x9f45a7832b1092 0x1aa419a873c81bf 0x37c0c580b710a7 0x9f40fd88490b92) (w 0xc9206fcb4f0656 0x62c05b8853133e 0xcac13e81fb043e 0x172606f8849169e))) (q (q (w 0x67406080fb1185 0x37403d8aa7016a 0x17243968b3b0012 0x9d410f854901be) (w 0x136413e81fb1092 0xbb43c440df969e 0xc342fc85c986c2 0x230e1ae85890b0e)) (q (w 0x14644cfca310cb5 0x1bbc3af876309ce 0x9ec42385910f1e 0x153406f81fb02ce) (w 0x28c642485430a92 0x11bc3b48b1d0dbd 0x2c7642485490a9a 0x12bc58e89dd0ee5))))) (q (q (q (q (w 0x21ac27384e51692 0x230c51884390c5e 0x211c2c9859106ba 0x37c26c81fb02ce) (w 0x150c2a488af0a9a 0x2842461c8490a9e 0x11c412484b90a3e 0x1dac3be86e708e6)) (q (w 0x12b42c38b49163a 0x18bc43584e709ca 0x211c2c985910872 0x153406f81fb02ce) (w 0x12e642485430a92 0x2bdc39e82a7168d 0x1e343ca8a730ab6 0x196432d83110c3e))) (q (q (w 0x28c427385890b0e 0x1bbc3ac875f0e96 0xa4446184b90f1e 0x9ec42385930b22) (w 0x153406f84d902ce 0x21242a785430a92 0x9ee13e81fb0316 0xc26253830909ad)) (q (w 0x9ee05781c704f5 0x12e63b4846f0ef9 0x1cb213dc0b704f5 0x19843fc80b50872) (w 0x1cdc0ce846f09ce 0x304061827b0e5e 0x9d442385930b22 0x37c26c81fb02ce)))) (q (q (q (w 0x9ee42485430a9a 0x1fa451b826f0b11 0x1cb428c80b10e72 0x1fe43ca84390f42) (w 0x11bc27386610cb6 0x164439787350e6e 0x9d4423821f0b26 0x153406f81fb02ce)) (q (w 0x182442485430a92 0x9ee13d827d03f6 0x1644397879b0e6d 0x7ec0b38275108e) (w 0x21242a1854d01be 0x211c2c8879a89af 0x147e06f81fb02ce 0x211c2c8899f09cd))) (q (q (w 0x196e06f81fb02ce 0x198606e807b03f9 0x207c15e835d05b9 0x19840138b4b116e) (w 0x2c74256876d0b16 0x2dc3ac89e507ca 0x18240ea81dd015e 0x164c28f86ab0cb6)) (q (w 0x62c2a78167108e 0x145c26b8185091a 0x13640fd827d04f6 0x77642485430a9a) (w 0xaf630481d50cc1 0x22dc04b89310e8d 0xaf400480b70ec2 0x7743b58755167a))))))) (q (q (q (q (q (q (w 0x211c13d851709ae 0x153406f827d03f6 0x776424854f0a86 0x59c423859110f1) (w 0x1cba06fc0df03f6 0x11bc06f427b923a 0x15340ee827b03fe 0x9d442481fb04fa)) (q (w 0x1cdc0bf8aa881bf 0x150c0ee80fb01be 0x9f40fd884904ea 0xc17885ac81bf) (w 0x9f441d8b0083bb 0xc8206fc0df03f6 0xc4c02141fb876e 0x9d606f86bc8087))) (q (q (w 0x7f2030c061046d 0x6542f8427b81ca 0xaf6266858a84fb 0xbc6266853513ad) (w 0x1d12189c8650189 0x1dda1aec6b1066a 0xa521dbc77b0a32 0x1236129886502b2)) (q (w 0x77a26bc7e70bed 0x2344194406f80de 0x8540c282948a3f 0x17de237855c8be3) (w 0x196e04d8a9d046d 0x58206dc0db03f9 0x6f411a4661831e 0x1bbe56a8008837b)))) (q (q (q (w 0x229a3a2c5350b0d 0x27d429b479b8b22 0x1d123f4cac70e8a 0x129a41dc7e9028a) (w 0xff2423c309028a 0xd8c588484985be 0x165c34188c090cb 0x14e421e856e8d07)) (q (w 0x14e60d581ea887b 0x1b3243cc25b046d 0x2dc35f48a78a8a 0x234605b80a49187) (w 0x1b3a48ec54b0d85 0x5ec34749318a7e 0x1a6435f84af049e 0x29e405a80b70d96))) (q (q (w 0x163c1ff82ed0d92 0xa7c20a86b70b26 0x104c3688411081e 0xc9a208c325014a) (w 0x221c35b42ad855a 0x1afc05885191192 0x243c2a380b70d9a 0x1a3e36780a50b26)) (q (w 0x2622156c2ad1011 0x164c2c7824f02f6 0x26262a386cc910f 0x10fc208499f8a32) (w 0x15043474411814a 0x10b420986d10d86 0xffc05284110d82 0x248e49185888d1f))))) (q (q (q (q (w 0x13cc27b84cb06b1 0x1cfc066870293eb 0x29ce0ca82949463 0x1be0e2806f0189) (w 0x77c02fc05f0155 0x18c05541c58126 0x31404981c503bf 0x299a037c39100de)) (q (w 0x2640958007007a 0x2bc1c8806f156e 0x14f42a085430b12 0x161c26084eb0ade) (w 0xa540c88a73106e 0x14142dc815080df 0x29cc4e3806e838b 0x184c037c2950322))) (q (q (w 0x1bb606f86ec8b73 0x58435c86bd0d92 0xfdc16f812d0106 0xf8c1c483f310aa) (w 0x15fc2c1856f0a82 0x13dc1a384f3095a 0x2ab41348257047a 0x16e40ca806f0912)) (q (w 0x15bc43389f487c7 0x271c2bf892c938f 0x12240ca806f07c6 0x15ba1f1c0b30b72) (w 0x13cc27b857f0882 0x16e40ca848907c6 0xf8e500806f80de 0x159c1f1828d09e5)))) (q (q (q (w 0x7a2037c06f0ad6 0x111c0668af30862 0x8d2146c1ab04fe 0xe0432143e384ae) (w 0xb14078847f05fa 0x116c24d85090a0a 0x42c146815108ae 0x197c3d8880d088e)) (q (w 0x7a42f388a30bd6 0xa3613f80cd0356 0x572218c2570b0d 0x1c2a2b5c0c70202) (w 0xb922bfc6ff0216 0x16843d545b98b42 0x17ae06f8a608bcf 0xc6a321c003166d))) (q (q (w 0x12622edc1530bb6 0x171a496c4ad05be 0x3343b549c794be 0x16642ca49f58e22) (w 0xc45294a0181be 0x18ca529c15502a2 0x5bc144463381be 0x6a60d481ee94bf)) (q (w 0x200e401853110a1 0x1e0e47187830e65 0x29862d385a30ef1 0x1ae24b5c20712d5) (w 0x35c0b14a6791b2 0x29ce200860c81af 0x19c2480c24b1201 0x61c0624a9d8ffa)))))) (q (q (q (q (q (w 0x100430841818302 0x2a742914401880a 0xf4c49e4a9d839e 0x29ce2028a72927b) (w 0x34a23ec0f308f9 0xdc414f40d38026 0x298e0808a629553 0x125a580c12302c1)) (q (w 0x3740b14b1d8cbe 0x1a044da87a8966f 0x24f42da84010f46 0x1e8c3148a17050e) (w 0xfe24dac7a30bf6 0x126a531c23b14c6 0x1eb443a8227130a 0x2cf61778324930b))) (q (q (w 0x12ea5a3c2ed1289 0x27fc2e344bb8b86 0x27fe43b84f48b87 0x13c2446c46d1119) (w 0x2a2a5a7c8f505a2 0xccc1724b5182f6 0x1e2a5a9c6db0812 0x29cc05e4b55867e)) (q (w 0xcf420482e496af 0x2d662cc80a50e96 0x207a5adc4851559 0x37c3d14b5d932a) (w 0x149e1c0852696bf 0xc925b0c5cf0b65 0x11fa155c7890556 0x11fe22b845b058a)))) (q (q (q (w 0x1bae06f810b0dd5 0x14225b1c52f10ed 0x1124293c5050a4e 0x16cc2da85cb0ce2) (w 0x2d9e081815096cb 0x29725b4c4c109e9 0x28725b5c4ab0072 0x133c3fa4b6d94e6)) (q (w 0x2bba267c4f509ee 0x133e26787f586a6 0x161a577c10b0445 0x2b7a0ecc1d903ae) (w 0xffc3d44b6f932a 0x2dce025831a96e3 0x1492241c3570905 0xe162ae8561070a))) (q (q (w 0x12fa212c425097d 0x19c4293452585fa 0x108e241842296eb 0x111c49f81e70935) (w 0xe1c17f86728907 0x2de60b789b296ef 0x1ba25bdc48b053d 0x8e2374c6e50a32)) (q (w 0xccc3e04a4d949a 0x2df608a888e8f83 0x1d1a416c16d1059 0x10d421b83cd0666) (w 0x8ec09f827296ff 0x58c35c4b81846e 0x59c063814f1707 0x94626b8250829f))))) (q (q (q (q (w 0x16da26bc24f0db1 0x50c5704b85854e 0xf343594b87828e 0x27ba5bfcb7f086a) (w 0x27ba597c6e7165e 0x2cbc2048781165a 0xcc435749ef96fe 0xb923dec7bd0d4a)) (q (w 0x65c27b4b2f867a 0x1aea0cbc34f0912 0x232435f4b7f9192 0x2e2e06a81629713) (w 0x5bc3454187830e 0x1efe3df84e6971b 0x1a7a15ec25f0579 0xa1c0b686b3040e))) (q (q (w 0x11b44e64b8f8512 0xf42508998939b 0x2e4617984a89333 0x2e4e394804b0d45) (w 0x2e56371824f0ef5 0x100e20384030c21 0x1cae3a585a90e55 0x1d2e0668af51511)) (q (w 0x1dca57ac995148d 0x90c34d427184e2 0x255e1648956972f 0x2e662d1816f12d5) (w 0x18ca5c6c5a71719 0xf342b046338356 0x116a5cdc5a9040e 0x81c3a34b9d854e)))) (q (q (q (w 0x106c2c54b9f8e06 0x2c7e2d48b1e9743 0x2e8e2798147111d 0x2c8a1fdc36307f5) (w 0x9a41784ba5819a 0x1a9c5a98756974f 0x2ea61e687a696a7 0x2eae38e831d0d41)) (q (w 0x1d943b785f70ee5 0x1c9408587728bef 0x30c1328ac6975b 0x1c84085876e975f) (w 0x1cee5a9873a9763 0x2d4e06080c30335 0x2bca545c78f1515 0x6540e44bb3888e))) (q (q (w 0x2ede0c88294976b 0x27aa5dcc33d0f55 0xccc34c49eb8982 0x10dc5dec6c11777) (w 0x2f060258698977f 0x1ada5e1c7bd0f55 0x1b9a5e2c6d10812 0x10243a44bc78812)) (q (w 0x10243714bc98db2 0x2f1c3c04bcb8ef6 0x1b0419886ca978f 0xfa61c383e8979b) (w 0x2d325d3c0c3174d 0x2e9c2268bcf8982 0x25d45024bd18a9a 0x23c20d8af1046e)))))))) (q (q (q (q (q (q (q (w 0x2bc619887aa940b 0x2f4e3bd891f0eed 0x10d421c83311791 0x1ba42048b4897ab) (w 0x1a443ca87a70ac2 0x1ba43d086de9693 0x1c9c085877497af 0x2f1c5a48bd297b3)) (q (w 0x2e43594b49886a 0x1eac3d48333178e 0x2b043d04bdb8e8e 0x1abe35987af0d5e) (w 0x1b94204862b0869 0x2eda315c77f0ee2 0x1e8c45046e584d2 0x144613285109143))) (q (q (w 0x177a505ca0b158d 0x11bc45045df84d2 0x13441c68924976f 0x13462c4858b0a6e) (w 0x177a5eec5110385 0x177e13484c90a6a 0xfa25efc485111d 0x1ed433a83370672)) (q (w 0x11bc3d185e70f52 0x5160a2819a87d3 0x1de45e38b2f0d65 0x21ee237887a8337) (w 0x1efa597c2ed1281 0xedc54247bf88de 0x2af2542c7770ede 0x14645404abd895e)))) (q (q (q (w 0x1d9c3b687690eca 0x2f862a486cc9503 0x2a325f1c4470bad 0x2f563d1862917aa) (w 0x1cea5f2c4470d91 0x1cee3d1862913de 0x1eac357833d1795 0x2f2e3d186750f52)) (q (w 0x1d4436d8b590ead 0x10bc5e583cd0d4e 0x231c1fe46a78aa6 0x25dc4d848c787f2) (w 0x2cba4bbc29d05d6 0x11340a5873b116e 0x150c05782750e77 0x22de2a4854d0a9e))) (q (q (w 0x1e8c3148bc5177d 0x1db4241877e96b3 0x102416f8bd90eea 0x156c14d86e91362) (w 0x1e2c26a846d091e 0x19d41ff8bc70656 0x1e8c5ac87a90f56 0x9d426ac42f1606)) (q (w 0x153c2a180af042e 0x22de2a4854d116e 0x2d6634d833d0dc5 0x2f2e19583270f79) (w 0x2eae38c8bab0e2d 0x2f663d5894316b1 0x2f6435a8bb90ef5 0x21ac43d86989773))))) (q (q (q (q (w 0x16540cd86c70d96 0x22dc2a685430337 0x22de0598275015e 0x9d4107873b09a9) (w 0x22dc1088549015e 0x15340cd854f0a9a 0x22dc10880af04ea 0x12c3a3419b8166)) (q (w 0x52402142118d66 0x5260a587828087 0x89a112c0df0449 0x37c111422781be) (w 0x135606f87d48447 0x2d42216c42d1511 0x1bc5d3473b8b4e 0x177e06185de8f07))) (q (q (w 0x1f22030c06300c1 0x10ac49e47c98b4e 0x1f562cf8adc8857 0x21ea442c2791109) (w 0x1074449487b8b3e 0xbc606182f09127 0x20b245bc0911615 0x9fc40e482d84f2)) (q (w 0x24f613f8b98903b 0x18c2115c0df0455 0x9dc4b546318b4a 0x170e06f85c292d7) (w 0x27ba502c2611409 0x37c29c44298852 0x1f2613c87c88a73 0x2bba215c5a10855)))) (q (q (q (w 0x14ac44949ef81be 0x20b62d1882c8a57 0x25aa246c20d0919 0x166434b48938b46) (w 0x64e0c984ce8d2f 0x25da267c27f0e95 0x37c4c2474b86d6 0x2401e895a92d7)) (q (w 0x2a42a481f90476 0x20ac0cd807700f6 0xa6c1af419b8336 0x66e2a7819a86bf) (w 0x1d9a4bbc8bb0155 0x1aba4c2c779150a 0xa744dc46af867a 0x26e63c9837b0716))) (q (q (w 0x95c11b81f90155 0x20ea542c0990336 0x21dc4c74a8996a6 0x1e543928bab0ab6) (w 0x18a431680df0c2e 0xffc28b84350f52 0x6da4c7c58b0b0e 0x17cc00480e500ee)) (q (w 0x37c30b8bab0cce 0x52c21a87a90c52 0x17cc03b827a836f 0xfdc28889bb06f6) (w 0x132c14f81b707fe 0x6544ba80c5131e 0x52c54486e50a9a 0xa542178b030166)))))) (q (q (q (q (q (w 0x1a820dbca850336 0x162213dc72113ca 0x1ea44ba83ff0a6e 0x12b413d80df0a23) (w 0x2f445a988af169a 0xa540b381b70bbe 0x2cc542819b0296 0x18c20dbc42f1606)) (q (w 0x1a840b8863188de 0x263e390871d0e4a 0x1a82544c0df0a9a 0x1c8438e872510f6) (w 0x1ea431780df10d6 0x134c4cd462f886a 0x37c3d587bd1016 0x18bc1ff83f7131e))) (q (q (w 0x160c4ff462f8a9a 0x1a345d585d7082e 0x1c74223861710ea 0xeb40d885088baf) (w 0x192c2b086210cd2 0x13dc2f1849508da 0x100c16f8363095a 0xcec1fc83f709ea)) (q (w 0x10d421c83ff0656 0x111c2eb86290cea 0x1c8c39286d50d42 0x153438f87190e3a) (w 0x1d3c5f1874c8363 0x7f403883ad0ea6 0x122c14f83730386 0xfdc1b184f701f2)))) (q (q (q (w 0x19a40f3832b13e6 0x24fc3d583ff0c42 0x6c406f87a90d22 0x9a431782910a9a) (w 0x10bc58181b704ca 0x66c54280af0166 0x6dc1348265018a 0x37c3d440f98336)) (q (w 0xfe41768bc28363 0x263c06f81b107fe 0x66c0a58bd10a9a 0x6de28d88048363) (w 0x312134c2750a21 0xa3c134433b85e2 0x66c0d880f9041a 0x10bc58180b3150a))) (q (q (w 0x70c06d800881f3 0x36e06080970126 0x7f407280231795 0x24c1ff8bdd0a9a) (w 0x36c54487a90f56 0x2cc542819b0296 0x3e4054842f1606 0x2bcc223877c8363)) (q (w 0x145c2568ba90bee 0x162c361898f0f5e 0x1e540f3854d0b12 0x1a4449f87ab07fe) (w 0x2a140cd82750f52 0x7fc2178b030166 0x312134c1b1051e 0x834134848b8bbe))))) (q (q (q (q (w 0x6c60cd81b1041e 0x2a1407c80a901b5 0x16244f98b1481b7 0x185c3e04269903e) (w 0x9a42f98bab0e2e 0x26ea288c6a10012 0x2413485330be6 0x1ea41ff858913e6)) (q (w 0x314132851101be 0x2cc04b80930a9a 0x2f4407c842f1606 0x6c43728a850296) (w 0xcea06dc0db0336 0x36c107820d051e 0x7f206dc19b0362 0x150c06d40f9818e))) (q (q (w 0x66e43d86c681b7 0x36e2a7854901b5 0x2be20d8c4af0eb5 0x146436840db81b6) (w 0x1446280849a8677 0x14dc22189e315fd 0x14ce209891b0452 0x2282216c3350859)) (q (w 0xc2229bcafb0f1e 0x1e643d045d7828e 0x218c35c45e38faa 0x35441845f781b6) (w 0x12bc28c85e281ab 0x1d7c3ae875b0eb2 0x12bc39045e38ec6 0x9ee13d871f0e4e)))) (q (q (q (w 0x2adc08f88bb1055 0x178c35380df04f6 0x6d411b462f82ce 0x9ee06f827b011e) (w 0x1eac33a86af0d95 0x178c317827b0f46 0x62c0bf81671606 0x36c35c82950bee)) (q (w 0x12bc57e89e484f7 0x1e043bc87730d66 0x62c13d87610eaa 0x36c35c829502ce) (w 0x178e33c80c484f7 0x8e2317c6a704ea 0x37c35e808f152e 0x2f4c33a86ae811f))) (q (q (w 0x18bc04787a30f56 0x178a047cb0303fe 0x2d222f1c275041a 0x2e42f187a30c52) (w 0xa4c10681ff011e 0x45411a408f9606 0x37c3cd871b033e 0x146448f878f088e)) (q (w 0x1d7c3ae875b0eb2 0x7fc04780c50ec6 0x2ada047cb03041a 0x2e435745e3822a) (w 0x1ea43d58675178e 0x178c39280df16be 0x23c3b08779018a 0x17dc13d820d1606))))))) (q (q (q (q (q (q (w 0x23e2a680db0d72 0x1c6a13dc1210625 0x1c8438e86a10c62 0xf3438d431381be) (w 0xc4e06f83130e32 0x178e3de8afb0f55 0x1d743548a8b0e79 0x27743d186590bc6)) (q (w 0xa540b3844d0626 0xcf457e87aa8627 0x1d543bc86b301be 0x9ec18987250ec2) (w 0x62e14a817f0316 0x8340628a9f04e9 0x11344ee85e28627 0x1d8c48f875e8bc7))) (q (q (w 0x2e44ee8bd48c5f 0x1134189862f0bc6 0x17dc0c58b0303fe 0x2e606d86b9011e) (w 0x1d8406f89dd17b5 0x2c0c46980b90e4a 0x17dc226818b0526 0x153404780db0d72)) (q (w 0x1b4428c86cc811f 0x1b1c237855d0173 0x2dc047418b8d96 0x1e8c33a818a811f) (w 0x1b1c05c87b48317 0x12bc50640b98d96 0x1c8438d86d5079a 0x37c38f87190e4e)))) (q (q (q (w 0xcec315875e8627 0x2a343ae433b8f6a 0x1a045408b030676 0x283c13183130f46) (w 0x2bf45064313847a 0x1b9c2bd86810f46 0x98c3c08761178e 0x1e043bc8773095e)) (q (w 0xc4e11e83130eaa 0x1b541e685191421 0x1c6439387230e36 0xcee11e80df141e) (w 0xc2612a81210611 0x2f5c36889430d89 0x2c0c36587a30cea 0x1d1a19dc2630676))) (q (q (w 0x1de45e38ad913ba 0x1c9406f87a30c52 0xc2419d876104c6 0x1ae42a6844d0626) (w 0x2dc04785f701b6 0x3140a08160811f 0x634106886104c7 0x36c35c827d106e)) (q (w 0x283a184c54d011e 0xc2406d86b910c6 0x1e045e385bc8627 0x1ba42bb433b8ec2) (w 0x1b143d189430d02 0xcec36884ad04ea 0xa4411e8861095a 0xa3c18982171606))))) (q (q (q (q (w 0x1534057808f0612 0x36c35c408f816e 0x1d8c1e6875681b7 0x153c2a4808e851f) (w 0xc262ee84d4811f 0x2ccc10782630e89 0x7f2131c2570392 0x6d443c848d0152)) (q (w 0xa4c0bf81851076 0x23c06d825704c6 0x9ec0c280d484c7 0x23c06d82630bbe) (w 0x6345208b3481ab 0x152406a426384fa 0x23c12b80db04c6 0x1d6c3c78b2281ab))) (q (q (w 0x98e3ae875f0eb2 0x231445d8b3f0155 0x9ee3d587bd0cce 0x145c563829102c5) (w 0x1d8413187b5018e 0x18f413d875d0eb2 0x2cc58182750d22 0x23c06d8b05016e)) (q (w 0x21c44d8426381aa 0x2f0c1768af70556 0x2cc13a8b0304c6 0x1f52131c0d5016e) (w 0x9f60b38291139e 0xa5413288630189 0x1ed432c851704fa 0x1d743ac876116be)))) (q (q (q (w 0x23c58282630e36 0x36c05b82751606 0x1d82131c54901aa 0x23c13d875d0a6e) (w 0x2cc13a8b0303fe 0x35406d80b704c6 0x83c106808f0916 0x1d7206ac54904c6)) (q (w 0x8363bc8751079a 0x2caa06ac54f01a9 0x35406d818d1482 0x2932047c54d011e) (w 0x29c206ac095015a 0x2ee400487bd0112 0x2262178b030bce 0x2540568a7117a9))) (q (q (w 0x2c0c55880890012 0x2ac2044c08f085e 0x1ef42f340db811e 0x8dc09f812b13ba) (w 0x1c226809b0476 0x8dc06088ee841f 0x2440fe80ad01ca 0x36c10781bb00ee)) (q (w 0x2242178b030376 0x1f4405c4077811e 0x7fc06d818a8113 0x2c0c047808900ee) (w 0x9741194077885e 0x23640b2819d03ee 0x2ec04a811f10be 0x23c00480950156)))))) (q (q (q (q (q (w 0x56a044c077085e 0x47c11d81f701aa 0x26405588bb0156 0x22dc03b808f0112) (w 0x1b3428c87a080ef 0x19d436586d10d8e 0x37c2178b030f46 0x153c2a480770d7a)) (q (w 0x240450e868a80ef 0x2263d4840114e6 0x56a05cc08f0d7d 0x96c0fb80bb0302) (w 0x254587823b04c2 0x356217811f1066 0x35606a88b70011 0x36a072c54f0fb1))) (q (q (w 0x9d403b808f01aa 0x36e2ea828881ab 0x1b0a0adc3cd1021 0x1f520c0c071075a) (w 0x1ff42da868b0276 0x82c10483870c22 0x1e8c32c8bb70f6a 0x179c3d483370672)) (q (w 0xeac408418b82b6 0xc9c150894d09fa 0x179c578832b0e52 0x1a5431287b507d2) (w 0x62c54d86910c7a 0x1dc2b8808f0d8e 0x6ec11d407781aa 0x106c1fb40d58242)))) (q (q (q (w 0x1b3c03b86ca8317 0x9e4349888480ef 0x8ce01e8324841f 0x2212ec8b90155) (w 0x1f8414f426381aa 0x9f62608b4e84f7 0xcac46a892b0fd5 0x1ea42f3879507fe)) (q (w 0x6245c542938d22 0x22b409f82f08627 0xc4c0624337979e 0xa741a0827a8673) (w 0x1e8c2fd88b08677 0x22b409f8bce885f 0xf4003895a8917 0x22246cab71136))) (q (q (w 0xbcc4ad44fd94d6 0x59206ac0d504c6 0x256c01e8833149e 0x23c5588977000e) (w 0x14de4da880e84c7 0x14dc2ad82c90111 0x5ac0b486750f56 0x17ec14382090d16)) (q (w 0x2d041d540898f46 0x8f404487570b7b 0x1894177803d0472 0xd8c33f80090d2a) (w 0x1ea41ff83f707f2 0x6d411d40898d72 0x256c01e8313119a 0x11b427c41b5800e))))) (q (q (q (q (w 0x239a189c55b0aee 0x1dc400484990376 0x59c18985190ae6 0xcac33a868103ce) (w 0x1eac3d1893f0d16 0x2e41fc82df0f52 0x2dc43f9823d00ee 0xffc0f38a628933)) (q (w 0x1ea449f81bb088e 0x243b6877f0eea 0x98c04481b50932 0xfda044c0b900ee) (w 0x26841ff89a309fa 0x1bf42468519047a 0x14da0dac2790df2 0x5ac1fc831305da))) (q (q (w 0x19d4340816702d2 0x1e8c34583ff0656 0x6ee35c87a90f56 0xfe41b182ed0b79) (w 0x1a541ff862507ee 0x8f40dd87570f52 0x22406a81b5091a 0x312044c0b900ee)) (q (w 0x153c04440b9919a 0x2f8c398408981ca 0xffc33481e701ab 0x1ea4348893f0526) (w 0x2aa072c72f0e6a 0x6061b186250302 0xafc36681b70a0d 0x5a40c0836d053e)))) (q (q (q (w 0x8ec11e819f0d16 0x82c004803d0472 0x10bc1b1867f0412 0x19a41fb83f913e6) (w 0x1a5434883ff05fe 0x1ae407287a90f56 0x23c03b80891562 0x1dc0478ab10526)) (q (w 0x2da43a740e58112 0x17417284470656 0x28642da861d0806 0x19a414385570412) (w 0x59c0b4816b0bf6 0x8f434587a30d22 0x28143a687530db6 0xf4c1e883cd091a))) (q (q (w 0x2ac435c86bf0a9e 0x1dc044808f01ca 0x6062c18b5c81cb 0x29043f9825b0671) (w 0x22603b808901ca 0x28a2072c29b0c6d 0x22413a41b583aa 0x1cbc06a87348113)) (q (w 0xd8c16b83ac81ab 0x1ea431283ff07ee 0x1b0c1e680890d2a 0x2a8439440898a9e) (w 0x2262a48088836f 0x2220ddc8770641 0x2260448093102a 0x1cbc38a8bb30e69)))))))))) (q (q (w 0x75c13742638e62 0xc4e04486ce8527 0x123207cc1ff01f1 0xd3c59e43398fba) (w 0x164c2c781f4891b 0x126605a80a483eb 0x246227cc2e707c1 0x116227ec2ed13a6)) (q (w 0x11dc10585610742 0x40c2d880c9017a 0x1e343ca82270212 0x17fc0d281af0f5a) (w 0x5b452b81f50bf6 0x81c2430b1e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(6,1012735900909727103666564030482),(29,114363102093451),(32,111611974123661),(33,130302598029450),(36,100949106390483070995275783),(46,111838108835827811588161620),(47,10335985811),(48,103366643605651),(51,8929070911221921120426),(52,14765605011),(55,139104932995265),(59,614090803521052000414520320094),(66,103366643826845),(68,614087779472288341232139903070),(70,3416379),(71,1116998822741934174),(82,1835103),(92,842272098110210202),(94,222104838832168),(100,31131758528153741401669642),(103,13651113095330943262802),(105,10847144907794660253719),(106,61484137663799689551095824976488644672),(107,96768768680071),(109,316932297389292595607324934182),(111,516155),(113,3121467),(114,623996742093032377856932053195),(124,824256598410469415),(129,1349351631515623821820456937293826755884359686),(134,32340684347767820887670790),(135,13355924648406880313355),(136,32038452901873012317683722),(137,32038674276311596202786826),(140,132506923163821),(152,6774587279320842596496235353931846),(162,8855504605810728960144),(164,1080969473349263407),(167,3288653839),(173,100613434908761),(190,33851841631294956146851856),(192,1139543211708489904),(195,100617059377297),(197,139102315061402),(201,1121528812594897041),(203,1121528812259319953),(205,111229661451817474295455761),(208,11585118260682304167978),(212,93694038682141518159069203),(216,8634085101539662078048),(217,34456525915544702910005266),(218,139102986346675),(219,8486466157489234174016),(221,1085484072322023622),(222,1094478076094898346),(223,1094477525801844870),(226,2353044269853599608671035514503206),(228,1139516821147680944),(236,139104060121269),(238,1058472370632253579),(239,12013748371),(242,116009685147786),(243,3416427),(249,8633918497494601515146),(250,28714386562825441732067354),(253,977399330599723210),(262,9150666047630171045977),(263,4722789856972504424465),(264,9150512881256066572303),(267,76171218835662161023672476),(268,14429921343),(270,136351858475181),(273,1414163272303001642),(274,1414163272303001626),(275,1414163272302936090),(276,1117027414004408500),(277,4722789853673566847002),(281,114363102224523),(296,37478951172067865624117276),(302,100615649837190),(305,7342831510231565632045059540516911),(307,1058449279075868826),(308,76473708765689469635887285),(312,9150639005139001606187),(314,1523775),(317,76473708761179823500034248),(318,76473708761182573487063239),(326,2434173912501107104681488659439663),(327,9298167937122211668057),(329,7084401006901038776476),(331,25995004526041467670028294),(340,136902151184556),(341,8855446083207043825808),(342,9335065932723656458447),(343,9335092949373081411738),(345,1103514963975757970),(348,569517103203583678677785837703),(350,1139543211641364653),(363,1261591),(370,4722803383716721328190),(376,9335169527061702738093),(387,14094540954),(388,15975362285431414972430),(393,74961887142613322904117342),(398,100949106403997718168330257),(411,626472622208528154501192302766),(412,8929070911221988016262),(413,76473708761179823164465352),(417,116562259992721),(430,8929151952371149840465),(431,1008923428546789520),(437,132506923581645),(450,7627107077052457967525339045756980),(461,309521584070567438007828676663),(467,1860050425496748082),(468,28714386558320192837099546),(475,9298249016208954138736),(477,9335169527061367455956),(484,1824024375511933004),(487,114363102478407),(491,136903762043084),(496,136904298930380),(497,1139516821147631786),(498,136354476007638),(500,21270163250965454835942610633312895038),(509,120959836307539),(512,1837537373954220104),(513,1837521980522823709),(520,14832754783),(529,76473450484245341574242449),(530,37480832969660159670714408),(532,7140032177226189398194074076061783),(533,1585333595798102089),(534,100949475365900790123339790),(535,5131994362031248947700329339142200),(536,1139544861982597307),(541,67706118485021866007650355),(542,75264561540101164989128888),(559,102816753819802),(560,1085495618804785327),(561,128106460790951),(574,36271648864101102483046444),(575,891425031574052344718489354278),(577,316947410622438425180424880170),(581,76473450479738993235148974),(582,132505043869835),(584,1117024664621293736),(588,1187935),(604,9150675058121249792105),(605,33853944816841031007174696),(606,61147003124512628533347499552801423432),(611,76473708765686172778922184),(615,2089320948200596116642836349575182),(616,5132063721132004319691746017968301),(618,11142315338119512449038),(619,7600761188634916823101),(623,2596448044912654372142095438168120),(636,1121520016837697739),(638,1058459725308936346),(648,109412029908191688335450154),(655,932356185352691847),(658,13429788193594314154028),(659,921139219441970303187357696050),(661,76473524289237686672859340),(665,5132063721132225748185070303608976),(666,9150688575525389566132),(668,11437499272096421175318),(669,136355885326525),(693,96768767647783),(698,38690238436163497690366014),(703,8633913996085943459883),(714,233105055793214),(725,213856219643910),(726,1035945575932575878),(727,213310893555784),(729,213308745809960),(730,224853617901608),(731,13208332681418425950255),(732,4464548966684787605566),(733,14430060698),(735,3547451),(736,1139514622124392616),(737,4722789854223926640666),(738,216057524879400),(739,237503102304318),(740,72544220155513623360929936),(741,3187043),(742,120960171851915),(743,3186983),(744,1058448728716075162),(745,1139544862318362829),(747,76171182140359338062487722),(748,38689094494803009225408526),(749,1906744597028558015456429025345550),(750,3547439),(752,1802387),(754,604181238061297200779339464850),(756,3449143),(757,11437499272096421175334),(758,3547447),(759,2040035),(760,1121502422705234089),(761,132505044328583),(762,120960373448851),(764,130307833077937),(770,3547457),(771,38689094494807957900247062),(772,106114953126063),(773,218258695880776),(774,222656742391880),(775,11806479192865622130736),(776,224306009833544),(777,139101174472872),(778,1085496717980852429),(779,3383631),(780,3039567),(781,3514703),(782,3187027),(783,3383639),(784,3449175),(786,3514711),(787,911181903773496907051444265040),(793,38689869402176441069002778),(795,623996742093032377856596467912),(796,15772278982),(797,1135036313143730330),(798,3449191),(799,101716906614956),(801,8633913992795529773191),(803,14765670587),(804,1103514961828012178),(806,96718788228421268221132829),(810,200666509836360),(813,111063292403859),(814,37783101309046965024546833),(815,3481963),(816,132502896590993),(818,34760454700612563551961138),(820,3449203),(825,36573880323514957748928556),(827,1878064824006098994),(829,123709890961608),(830,1053937981860438171),(831,1053958323832209555),(833,37783396492988639789695036),(834,15200693646216236204092),(837,4722789856972907184176),(838,3383667),(839,1810527),(840,230906032537662),(842,235304079048766),(843,37783101309054662612598832),(846,819750799357239312),(885,38689574254271261716135983),(886,32644945066126123295170586),(887,792729751819272330),(888,72846488503903778604712080),(891,1080963977804906559),(893,1089975025887764626),(898,16242204855),(903,139102651015370),(917,1008923977161121878),(925,13577312602188029632529),(930,9335169527061367193780),(933,9298249013467222294733),(961,1139543762806513837),(962,100949475365906288218857546),(963,14832836817),(964,13893189833),(965,13960339661),(967,9150621011627119288416),(968,126451958292585),(969,1053957775351300234),(970,3449209),(971,3088705),(974,11806425166163170754577),(975,105565331505215),(977,227057741840446),(978,14429667475),(979,38690090862203211029659704),(980,4722803383716721393726),(981,4722803383716452892734),(982,3383611),(983,8855473062466563088465),(984,3481959),(985,316947410622438425180156444710),(986,36574286196931022201487422),(987,129207381909585),(988,1630433364417462346),(989,119311240388806),(990,1080977169931051089),(991,316949224232528776009104212016),(993,129205167055014),(994,37480722275684918531293224),(995,91277699689437103546294314),(996,1441214007528063023),(997,15200693613227263098936),(998,8855139778499468304443),(999,1035927981598785670),(1001,105565600006207),(1002,13577348635934797389872),(1003,29319698108434588064948238),(1005,8356652372349728772538716756885552),(1007,11437526296992653131814),(1009,139104596893867),(1010,2629947),(1011,220455571390504),(1012,626472622208523650349258932396),(1013,1139543212648366288),(1014,914316493377355804),(1015,1139543212648317130),(1016,842269349062525062),(1018,132505379938449),(1019,11806492703664571375664),(1020,3514721),(1021,15033958529),(1022,1842034374364004401),(1023,9298240006267967496396),(1024,1008911882130563130),(1025,1103505066894467201),(1026,3099395317540793450536),(1027,123709890896079),(1028,139103322218696),(1030,3481903),(1031,9298248997517256466510),(1033,123709286916303),(1035,1269894),(1036,3383607),(1037,36574286084320138648584248),(1038,38689426680315922522431502),(1039,16980353224),(1040,2892119),(1041,3416445),(1042,9150593972441799458873),(1043,7121294495597676847276),(1044,1139516821147631770),(1045,1532054),(1046,11806461178466844139537),(1047,12550627462),(1049,12550586507),(1050,8486511180284925698087),(1051,1085473625686343855),(1052,1761382),(1054,113813077770374),(1055,126451555590243),(1056,1085491220020134095),(1057,842273747645841542),(1058,10403004550),(1059,9298240006267967250602),(1060,14094123083),(1061,76473745672688418151997656),(1062,136352327802993),(1063,136355549806721),(1064,136354475802753),(1065,8265069165717538734161),(1066,120960373612683),(1067,1134992872366907451),(1068,4612109392530649776157),(1069,8486340029205837258813),(1070,8634085096041432768608),(1071,102816149790859),(1072,9150670557827942449320),(1074,10335526995),(1075,132505715417264),(1076,8855446081008020537488),(1077,3481969),(1078,8892371093803075444872),(1079,1139539913106604205),(1080,1080987070167130256),(1081,139104060407989),(1083,132505379938511),(1086,98967926169768),(1087,127007553347719),(1088,14056995480657270898744),(1089,1139544860908855483),(1091,309519165813099835279980863505),(1092,132505044336841),(1093,3039553),(1094,132502963200105),(1095,9298244509318241452204),(1096,76171219020309195453202601),(1097,544987236320862256),(1098,623996742093032377854448730280),(1099,623996742093032377855052742828),(1100,94904920018759747295854618),(1102,129207046365319),(1103,113643491664804369251631160),(1104,38690090808160015501213752),(1105,3416435),(1106,14429642890),(1107,1892466),(1108,1080959577744744497),(1109,2039894),(1110,1139543212648317098),(1111,1859767),(1113,1761334),(1114,828762947891413043),(1115,12550856851),(1117,12282159242),(1118,114363102060679),(1119,13651153631026661179442),(1120,14020088512500852293692),(1121,1843264),(1122,1053944579131490442),(1123,9298167931629888307354),(1124,136343804387383),(1125,4611978784841981575194),(1126,102816082665626),(1127,1139514622124327080),(1128,1581151),(1129,129205167063215),(1130,1139544862318485724),(1131,284754923422195783419971215386),(1132,11745444009),(1133,139102315430088),(1134,1035927981598785687),(1135,136355885252787),(1136,1053944579131490459),(1137,1080943079768596527),(1138,14020088508102268911676),(1140,11208441991),(1141,14161633430),(1142,13577366650333239574576),(1144,7084252354570109820987),(1145,8855301946026721869968),(1146,9150670557827942711496),(1147,1013429227600117964),(1148,123709622509772),(1149,7084401006900703273116),(1150,15101305032),(1151,8634112159971199967296),(1152,1842040971433844776),(1153,9335151511563212128460),(1154,132506252378321),(1155,14362984543),(1156,139104060383445),(1157,126447528566823),(1158,963886330949066886),(1159,704566),(1160,12987016787982040104977),(1161,13577312604388663763017),(1162,842274846687944858),(1163,139103993176218),(1165,139104597319868),(1166,1892438),(1167,37783396492988639521259576),(1168,1859799),(1169,139104597278893),(1170,1053963273178300620),(1171,11806479192865823457309),(1172,12617998514),(1174,1630433370859986986),(1175,13356005721448725102666),(1176,1892472),(1177,132505110650929),(1178,134702725243050),(1179,139103993348301),(1180,1139539913509298381),(1181,8486466158589753491595),(1182,4464621024277013389359),(1183,228707009282110),(1184,8670987639222433071242),(1185,38690238350587407786033181),(1186,132506252337354),(1187,1121520017039089872),(1188,1085486820698218641),(1189,130307229155533),(1190,13208413754460270772294),(1191,76473745663681218024734920),(1192,129206576603341),(1193,1058469621718966472),(1194,129207717478605),(1195,297140974715045566830726447156),(1196,891425031574052344718489616454),(1197,73147908202978552159813771),(1198,139104530301141),(1199,102814740267142),(1200,1139544312227045589),(1201,1058469621786099919),(1202,1139544861982859464),(1203,98416425255046),(1204,15680308985535077679152),(1205,124829707924541934716543018),(1206,596758433233301074223645048888),(1207,264944558653512676857186967592),(1208,14765211731),(1209,120960373629133),(1210,139102516641946),(1211,12282183818),(1212,198463056855046),(1213,33853797224871843798024232),(1214,59485062437019035034756677438475403335),(1215,111225787599529900205940815),(1216,103916265373864),(1217,76473745650166570851860680),(1218,7505115550093248009750285254524978),(1219,1139547610761756872),(1220,1761394),(1221,316946806048744554688426737712),(1222,1139543212648267957),(1224,9335169527061367455961),(1225,1085497266998477000),(1226,132506990485680),(1227,12322848430735546228806),(1228,130305953980587),(1230,1630361895557636173),(1231,118205889585269),(1234,76473192009122789901680778),(1235,1139516821147566234),(1236,73146911988722182323912850),(1237,8929066404872709161106),(1238,1139543212648243401),(1239,15200693613227263066160),(1240,1089992070465749194),(1241,563001634830377008),(1243,1058452027854921882),(1244,73148646126795141430788234),(1245,73148646153821141134328012),(1246,8892389116998885998797),(1247,96718788498638895332155448),(1248,1441220604597854256),(1249,1139547609687875765),(1250,38689906390261073732845630),(1251,38689094494803559316799526),(1252,7084346957107501006992),(1253,9335137998015416770772),(1254,132502963167313),(1256,15906521293),(1257,114912522731674),(1258,1094478076094898330),(1259,1139544862318100653),(1260,9335174031211086110920),(1261,114363101438023),(1262,76171255940846431783010511),(1263,129207180632271),(1264,1089992070465708237),(1265,134705946730703),(1267,9298244509318241714379),(1268,1139543212648243404),(1269,9335137998015349399721),(1270,109413622153383),(1271,11585037196439035723823),(1272,120960574505107),(1273,9335169527061703000269),(1274,9150620988537844391975),(1275,114363102470279),(1276,111225898316026437949849648),(1277,309521584070535900716010537016),(1278,14564319433),(1280,1909594969065898043),(1281,8634067137724929376456),(1282,1139543760994525341),(1283,1139543211977146575),(1284,76473745654662473696542925),(1285,9335151511563211866289),(1287,106115557187752),(1289,114852675792881974466011165),(1290,1058448728715903115),(1291,11806479223652350410805),(1292,1747432393037717551),(1293,13429788193594314203180),(1294,1819489987075645487),(1295,14094516411),(1296,851283146058317978),(1297,102816485294234),(1298,1139540463198052540),(1299,1049465718582927530),(1301,132502896615594),(1302,1040430481714544807),(1303,109413152407687),(1304,8486430115490425069607),(1305,614092012594657280801826586802),(1306,1094478076094881962),(1307,139102986313901),(1308,109413622014098),(1309,1049465169229701254),(1310,1085497266528559277),(1311,139102315413658),(1312,9335169526511208620205),(1313,15975159617400802197518),(1314,896344759033901351275193958474),(1315,8265082710607321956496),(1316,14429937802),(1317,9298023808193931870364),(1320,8892339547163059257488),(1321,50179614501320403205255507223513284614),(1322,8929066404873044705419),(1323,11806492703664504176669),(1324,67707557569739948162424879),(1325,73147133372170714242826386),(1326,13893189786),(1327,96718788444595699803717679),(1328,136355549028417),(1330,11806479192865622056977),(1331,11409891374),(1332,14161232019),(1333,1728659),(1334,16980197533),(1335,117659959222411),(1338,1089992620221554834),(1339,12214329391),(1340,1135039612953682121),(1341,9150670554525783621741),(1342,8892366589103936454790),(1343,1139531665762648237),(1345,1035947225669755014),(1347,1121528814205796553),(1351,129207717437594),(1352,79172421296209),(1353,4612109392530448465962),(1354,12550815914),(1355,842272098110234792),(1356,132502896615590),(1358,297140974715081595626671513649),(1361,102816753819818),(1362,76473487157030168680571050),(1363,837765749569536138),(1364,133604824416456),(1365,12885418031),(1366,1139543212648366256),(1367,14429667463),(1368,12886327359),(1369,118207835881606),(1370,1008906383766847551),(1371,12617998506),(1372,98416626581638),(1373,9150512881256066981969),(1374,73148645725928042867335277),(1375,12215238719),(1376,9298248963432396005392),(1377,73146911988722732079726738),(1378,8486321992267675230262),(1379,9335151511563211866284),(1380,626471413208682846405227020459),(1381,101716638163113),(1382,1058470170803527855),(1383,614091408131756480685688668326),(1384,9003105606939358675099),(1385,127005405601927),(1386,96768768532615),(1387,132503232192687),(1388,1585329197751697487),(1389,12416573609),(1391,139104060244156),(1392,1121528814205984944),(1393,1139547610761617589),(1394,1896078671618916402),(1395,1085491220020134100),(1396,1139544862318485692),(1397,9335151512112900833489),(1398,1139547610761887925),(1400,38689795628729638756933694),(1401,13355929156955920621615),(1402,596758433823993266230007300240),(1403,15772287183),(1404,1581152),(1407,1080981022584717456),(1408,129204428857483),(1409,136354475982937),(1411,15637799081),(1412,9298280541963685331113),(1414,12550586502),(1415,6936818041062713122950),(1416,14094123101),(1417,918845935957803149),(1418,1139545409590984885),(1419,12214345791),(1420,10134642742),(1421,1121528814205788361),(1422,1914089222441812010),(1423,29319919406308679481688093),(1424,128105185665196),(1425,13208386729564038815782),(1426,15772278938),(1427,279807396055062014500664606760),(1428,9150454358654328373421),(1430,9298086833846011830353),(1431,8670987641971212140682),(1432,130305752514731),(1435,100617126535303),(1436,12282290330),(1437,1499283),(1438,13960339595),(1441,8486466158037581258886),(1442,96768768565387),(1443,132506923573455),(1445,12282052742),(1447,9150670557827942711495),(1449,1080963428250927248),(1450,15101190349),(1451,37782510950181812616658984),(1452,8855139796093801996316),(1453,9335137998015349260457),(1455,227057741840443),(1456,162181455118376),(1457,9335174032310597722319),(1458,61479310120983581885907971940762877992),(1459,91276187042908412123127846),(1460,1139543212648169648),(1461,1058470171139195019),(1462,309514329703889416103032922159),(1463,1139543212715114672),(1465,100948774286038799349047313),(1466,1010270902270517682980094640178),(1467,299616854461565931802300153900),(1468,4612194976866689835055),(1469,1085495617529675945),(1470,623994626214584604382704558251),(1471,136351656190009),(1472,76169411027718040785748122),(1473,11812519982),(1474,108202661326189092844003375),(1475,1121528813870096557),(1476,136352327213111),(1478,4169387534761620635695),(1479,6490985146439458115534816769703983),(1480,129758144053387),(1481,7600923328665922953231),(1482,9298239962829606625341),(1483,5756032705081943482384),(1485,113643491624268673533354039),(1486,13208332681419566997542),(1487,9150512902143969075257),(1488,139104060145821),(1489,9298244509318241558704),(1490,108203104088588605979025455),(1494,9150639005135377129515),(1495,9335151511563211907253),(1496,8855491099955487432747),(1498,9335137974922652352681),(1501,79171347423311),(1502,113259362132049),(1503,106393072833234457305268316),(1504,79170139185167),(1506,138548934877277),(1508,9298086840441269624910),(1509,1080972771884539985),(1510,131955220553809),(1511,76473450479738993033724076),(1519,76171219020334484220641449),(1520,1499250),(1522,128650578813027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2545478,get4 s2545478 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2545478 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8652b87e5044d 0x17ea23bc2430d6d 0x90c52b844712d6 0x14de2c786e70efa) (w 0x1a6435b81030d99 0x29436884130a6e 0x40e35e810b1196 0x1b7c42d810b0741)) (q (w 0x1ae42c781030e3a 0x7f2081c8a90d92 0x51c13781d303ae 0xe4c07289091236) (w 0xc9c221802307ce 0x17cc4a2834b07de 0x2c0018b2f0206 0x1afc05884990a86))) (q (q (w 0x2ac04c86c30106 0x1534457807b016e 0x39648380a50a92 0x674060826f0a65) (w 0x2314176894513ba 0x39406e8163154e 0x2c404c88af0a92 0x126448380b70156)) (q (w 0x150c00180a500f6 0x250415b844c81cb 0x40e00182ed0c72 0x12ac3ff822f1235) (w 0x37446243a185da 0x1af442b81f48933 0x3962a780e483eb 0x8ea299c68f0885)))) (q (q (q (w 0x20242214537823e 0x1e745cb86a08aaf 0x14cc0524561850e 0x1c04e895a8ae7) (w 0x30c0a384d08b63 0x24941b683bb09a6 0x1ae20a3c0a50826 0x42c11344d182c2)) (q (w 0x16f604989f089a7 0x222e6c0970b99 0x178400445d58b7a 0x241c34785cd01ca) (w 0x216c4fd40e58a9e 0x15822efc76d0ed2 0x9ea2b0c5930b1e 0xf6c2f1c3d507b2))) (q (q (w 0xb644f345e78696 0x17de19282ed0c6e 0xfd20fcc1f90475 0xfca1fac2ef0076) (w 0x2642315c92505e6 0x18be1ed88f9061e 0x164c2c788810aed 0x199e09086b88c63)) (q (w 0x51a33cc9731249 0x51e05283bb1296 0x23e44c883b513a1 0x51a349c541014a) (w 0xb9c47c4147920a 0x1abe07286ba8d4f 0x2941ea88130149 0x1b960b38b828db7))))) (q (q (q (q (w 0x23e2374c2ef0b61 0x14ac40946f985d2 0x1daa295c34b067e 0xcd432e45df8bbe) (w 0x1c0c385869f0dfe 0x206a37ec70d0e26 0x2c42c983b7172a 0x1c6605280b70d7e)) (q (w 0x1c6444f87970ac1 0x2dc35f80b50162 0x235c3924719814a 0x1c643a7c77d0dce) (w 0x26437e8b890bbe 0x2c407285930106 0x29405b86bf016a 0x1b8c46b87208bbf))) (q (q (w 0x2dc35f80b10eee 0x3343ef46fd814a 0xcd40bd89688e33 0xa1c4078ac10c02) (w 0x1d462c9858f1036 0x274434989930bbd 0x152c2a383c5124a 0x23da2efc3b507ee)) (q (w 0xed41ea85df12aa 0x1d421dac68f014a 0x164c127881b157a 0x1dc22efc0a5016a) (w 0x1874257844900ba 0x11bc2d786310b96 0xd74270405d8aaa 0x163c2ae8abd0a32)))) (q (q (q (w 0x11260d187de86bb 0xed42d7c4430149 0x16ba1dac0a511fa 0x2b022d7c0a511fa) (w 0x18c42aa880f0e76 0x155605280b50ea2 0x249a1dac3b5120d 0x172e072859316fe)) (q (w 0xad615a807d0785 0xc8a0fdc6f903f5 0x1a9c33d83f30766 0xece2d783b5014a) (w 0x7d22d7ca6f0155 0x17dc0cf88e11152 0x151451982bb0046 0xfdc0418099064e))) (q (q (w 0x1afc05a80b101ca 0xe241da89df016e 0xecc05283e70726 0x21fc2ea41f58ae6) (w 0xecc1f3838907ea 0x2941da88fd0ae6 0x7d407283b30aa2 0x28ca0fac0a511fa)) (q (w 0xc9c0e98009056e 0x1624266809904de 0xe4c2de8903147e 0xa744ef89090712) (w 0x173405880b707ce 0x39405281f50826 0x7d62b983b3076a 0x7d405283d90a65)))))) (q (q (q (q (q (w 0xb3c3dd43b3920e 0x7d414d868f0886 0x241a0fac0a50766 0x2940fa868f128e) (w 0xece29e81f4859f 0x26c21dac8570d79 0x251c16783b309f2 0x294347844307be)) (q (w 0xb3e36d81f583ea 0xece052852b03e9 0x1afa1f3c34b0d95 0x93c35b43f591a2) (w 0x23b433186050512 0x7d419585930b1e 0x14f403344f982f6 0x33c44585ca8a57))) (q (q (w 0x1ddc3b386e3076e 0xdb448287790ede 0x10fc058867906c6 0x152c2a381f5014a) (w 0x103c1b68678819f 0x294067877b120a 0x1c8a067c3f503ea 0xede35887710cba)) (q (w 0x11e425b840b00b9 0xd742ef85551182 0x2d405886b7049e 0x13e4359405d814a) (w 0xcac1db805d0ee6 0x208c2fd868d03ea 0x21ac2ff87950bfa 0x2dfc35b85cb0c02)))) (q (q (q (w 0x29405a80b101ca 0xbd401e89aa80bb 0xfe41fb830506ee 0x29421f805d0132) (w 0x33c1cc81f501ca 0x17636883f50a8e 0xdd41b6862f028d 0x29402e84130cf2)) (q (w 0xf9c052405d83ea 0xad400440cf83ea 0x16f41b685cd059e 0x2941a2833f053e) (w 0x150402e841103ea 0x33c0a3c90700bb 0xad627c8698819f 0xd341b883f7010e))) (q (q (w 0xcfc14f81f5014a 0x1b240fa80a5068a 0x1afc3478147019e 0xe6c36642cf91a2) (w 0x1743618b7f0d7a 0x234435f86bb01ca 0x1b4436782cf01ca 0x3f406b88a8859f)) (q (w 0x163c23684911316 0xd760fa832b0b26 0x2dfc1ae8aa9159d 0x29ac35f808103ca) (w 0xfe418f80b70156 0x1734167809907ee 0xcfc347805d01ca 0x51c1a2834d0696))))) (q (q (q (q (w 0xb3e06781f5014a 0x1b3435e83a30a71 0x3942c7855f0d76 0xc7c3a78710863f) (w 0x17ec2ff88190f2a 0x2645bf85610d86 0x28fc35f80b10106 0xecc28b838d11a2)) (q (w 0x33c16789031026 0xcfc1a5834d068a 0x394052868f028e 0x1b2202ec05d03ea) (w 0x1b4405280b1056a 0x51c1a6834b0d96 0x29446181f5014a 0xd2c1a28982819f))) (q (q (w 0x104c02e81f5067e 0x1760678147014a 0x22fa067c547120d 0xea4346808312e2) (w 0x2c414386b70bf6 0x164c2c78b7f048a 0x1aec0d586cf014a 0x1af436683f501ca)) (q (w 0x51e34780cf0da2 0x51c15ac541120d 0x221c2a58790828f 0x1b3c36886b70d32) (w 0x2dc35f89050d96 0x7d419580b1016a 0x2641fb836d014a 0xad40a3868f120e)))) (q (q (q (w 0x254c1b88962828f 0x2940a3834500ba 0xadc31c42b583ea 0x173403482cf8012) (w 0xbb43ff844d11fa 0xd2c19f805d056a 0x7d40528147068a 0xad62a386c2828f)) (q (w 0xc7e090884711a5 0xfda1aec30f0949 0x29420980a9077e 0x29041374375828e) (w 0x263426083370a6a 0xe6e02e814711aa 0x5ec25c88990d41 0x12ac27284e10202))) (q (q (w 0x18041f887ad10d6 0x20c37e85610bf6 0x1740fa832b0b1e 0x2dc1cd86bf016a) (w 0x51c05284130162 0xb3425683c30156 0x2bfc357835b0776 0x2c40fa862f0736)) (q (w 0x248449b854b016a 0x2dc35f854116fe 0x174209837501ca 0xb3606780a5028e) (w 0xddc1dd84a11355 0x2641fc83f706da 0x1740728541059a 0x33c0a380a50826))))))) (q (q (q (q (q (q (w 0x2c405240cf920e 0x6740b1810281cb 0x18e406080090046 0xdc4468891b04de) (w 0x173404c881313c6 0x1a41fc83f310de 0xd34176841301ca 0x1740a380cf0696)) (q (w 0x1c0202ec0a503ea 0x16643bc40a59712 0x37c4df40cf8b2e 0x40e02e89b281cb) (w 0x51e35c818f0d45 0x1d245968b730d69 0x3342ec41f580ba 0xc4447a42cd80ba))) (q (q (w 0x1745af430d861a 0x6c60d8875c8623 0x1cca1adc5f10189 0x58a1bac84d14c2) (w 0x13044ca4377831e 0xe8e10485b28737 0xea62d285a90e65 0xece36285a10d9d)) (q (w 0xa2a1dbc7cd0e65 0x135c3a443bb96fe 0xf9e13c8a5e8787 0xfd635580cd0d3d) (w 0x2f7a205c1b9152d 0x102c11b4411817e 0x62406b42398472 0x6c60d8876281af)))) (q (q (q (w 0x1c32205c7f915b1 0x1a4223cc767019a 0x9dc35f44b780ba 0x135e02e87a28973) (w 0x13c2270c4c115bd 0xe40de44f98912 0x1741d5403993aa 0xeae02e8438837b)) (q (w 0x10da21ac05d0869 0x174219443780ba 0xebe02e83ae8867 0xeb21d8c05d0761) (w 0x1743ed43ad80ba 0xc6e02e831a8873 0x216218cc05d0631 0x1743d4453380ba))) (q (q (w 0x158602e89108aab 0x181a2b9c05d123d 0x1743d3458f80ba 0x171e02e85c68b27) (w 0x1a522e5c05d127d 0x1742ca45d580ba 0x3602e800c8b2b 0x122115c05d0455)) (q (w 0x1744cb404980ba 0x4c602e81308bb3 0x2a4a2efc05d0f55 0x1743d945f180ba) (w 0x17fe02e89c48bef 0x1ed2172c05d05c9 0x1742ed460180ba 0x15d602e85748bb7))))) (q (q (q (q (w 0x224a303c05d0d05 0x1742dc461d80ba 0x18be02e8a008b73 0x1a5a318c05d0dd5) (w 0x1745bc463980ba 0x198e02e868a8cbb 0x271a241c05d0905 0x17440e467980ba)) (q (w 0x133e02e84ce8cf7 0x2efa2e1c05d0b85 0x17458f468380ba 0x1a3602e893c8d17) (w 0x18ca347c05d1719 0x1741f4463380ba 0x1a4602e88a087d3 0x23a349c05d1285))) (q (q (w 0x174044408f80ba 0x83e02e820e8113 0x2bc203bc05d00ed 0x17426f469580ba) (w 0x1a5e02e87be89bf 0xc4a217c05d085d 0x15942c2405d80ba 0x1afc2ce86d08627)) (q (w 0x1a9e31283ae8acb 0x1b32357c2a70d8d 0x9244f746b18a7a 0x1ce439886d70e2a) (w 0x1b7c124871c8daf 0x1bae25083248db7 0x72412b821300cd 0x45415481c88427)))) (q (q (q (w 0x133451e42138426 0x1bf604a8a148df3 0x1a3a391c8230b95 0xb6c014468f84f2) (w 0xb6e085822a8053 0xfe23a7c24f07cd 0x1943c947518132 0x7c411d47538136)) (q (w 0x233446c80c483e3 0x3745864755823e 0x26f4242827a8eaf 0x9ee14c829d06a2) (w 0x3121a8cb7b1395 0x1b2a3b4c8730df2 0x1ae23b8c6bf0b4e 0x168c36747778312))) (q (q (w 0x1dfe535837a8efb 0x39c00d89ed05b9 0x46608c80c485bb 0xc9402a80370085) (w 0x1560c78054806f 0xea43ae85a70e59 0x1cd414687008753 0x1c1a3c6c72f0e62)) (q (w 0x1d643ad875f051a 0xa342d4878c851b 0x161a3c6c6b9051b 0x17062b28ae30b82) (w 0xd2c2f382ad1081 0x152c2a0885106ea 0x168c38a42ad8aca 0x1df435f45e78e4a)))))) (q (q (q (q (q (w 0x1e462b185d28efb 0x4b43ccc0031685 0x1e7624485c08f37 0x1cba3ccc7990255) (w 0x147a3d0c7590b52 0xa7a0cec0c1033a 0x1e8e58d887712a2 0x1e9e3ad85a90e61)) (q (w 0x19a0aec15d0d71 0xa3440087a99546 0x7fc2a985430a7a 0x1eb626c84d10f57) (w 0x3ee24480fb09ed 0x1ece2b286f91301 0x98c22385a90ebd 0x1e9c08587a1092e))) (q (q (w 0x16a438047b59002 0x1da42c547bf8e0e 0x67413747698aca 0xe840518009024e) (w 0x16241fc80690956 0x14bc0ee82ed0992 0xd1414f8983130e 0xea4209844316aa)) (q (w 0xab42f7853f0aca 0x2b6c3c640a38efa 0x1792093c1ff1002 0x1bea0cec09b07e2) (w 0x67451f81f306e6 0x2814374875102c6 0x75c06280f7024e 0x154c27484ed0ade)))) (q (q (q (w 0x14fc26c853d0a86 0x261c4918589055a 0x14bc46a829d0536 0x15940518a070efa) (w 0x122407d856e833b 0x28c50380ba83bb 0x774062826b0aca 0x14bc2c48923033a)) (q (w 0x6762b280a30efa 0xab429e877f07ed 0x1cd21a2c77d033a 0x221d0c75f0b52) (w 0xa7c1a280930be6 0x6744d882e705de 0xab4051877d0a7a 0xec119803e833b))) (q (q (w 0x222440f403b85de 0xfe0518565033a 0xfc1f7845f1189 0x31416e81990076) (w 0x13dc02281dd0ade 0x121c266857d0982 0x106420d8b1b068e 0x14fc051819d103e)) (q (w 0xee2b2877d0a86 0x168c398403f93fa 0x3ec3d940458ee6 0x1bb426840a390a2) (w 0xb7c32388010f36 0x13b417687a70106 0x133425682ad064e 0x28fc2c4823d1212))))) (q (q (q (q (w 0x207c1c4853f07be 0xb9c14f83930aca 0xc9a07dc03b007e 0x3ee07d88510696) (w 0x2435c80231189 0x16f432385e70dda 0x24242568389008a 0x15941c98589047a)) (q (w 0x59435c40458106 0x1141ef87fa833b 0xa7c1c48a3f01f6 0x159401f803b103e) (w 0xbb417782e705be 0xdd41f083a8808b 0x11601d82e7008a 0x104c1ef853d1361))) (q (q (w 0xec15683750752 0xdea07dc0450aca 0x236c034838913b2 0xfc01d82ad103e) (w 0xee07d80450aca 0x3ec01d894510a1 0x15435c403b808a 0xfcc02182df0dda)) (q (w 0xea01fc4ad091a 0x63c0af4043816a 0xfc35c80290036 0x12b41fb80830dda) (w 0x6f415087ba8037 0x6c1e283630712 0xb7c24a864b0c42 0xf5c39583250f36)))) (q (q (q (w 0x270c40084cb095a 0xe84223826b047a 0x1e8426087a70a7a 0x31440185890a7e) (w 0x65c2b28769099a 0x10c428803b0752 0xdc00e83268037 0xe5c49d83730012)) (q (w 0x121c2758541053e 0x76c29f801b0ade 0x200c2c480a304d6 0x1da426684cb018a) (w 0x10c42883a9032e 0xea200dc5650076 0x7601d834f069a 0x15bc35c87990f55))) (q (q (w 0x1fac2c1857d031e 0x2c6c0c9853f09ee 0x159440f8417090e 0x1364428801d0076) (w 0x150400e801b0752 0x27f414f402990a2 0xa41c885650996 0x6e1d4801d0036)) (q (w 0xa400d856909e1 0x2d400e88510752 0x16a439e401b8076 0x280a00ec01b0e52) (w 0x25e2014c81f1412 0x2564026800f06d2 0x18f426a8151037a 0x193c32585dd0c42)))))))) (q (q (q (q (q (q (q (w 0x154c2c8810b0f6a 0x87c1d484d910a2 0xa9c3d383a1088e 0x2ea01bc01d0f42) (w 0x106c1d4803b9292 0xa6c14c801b1376 0x1cac01b86b90aca 0xafc0b3885107ba)) (q (w 0x219c54384ad078a 0x6c2b2853d0052 0x1faa01bc3a910a2 0x21442b280370ad2) (w 0x15b42e040378752 0x159426087eb09f2 0x1e7201fc3a910a2 0xea442884f10ada))) (q (q (w 0x190408285c48087 0x116c4ac849701da 0x1163d8865f08aa 0xebc02ac0711055) (w 0xec35c80450c46 0x13642a983c5038e 0x7439582a70752 0x111c2b28a05057e)) (q (w 0x1e9c428853d0742 0x4ac01e85b08077 0x3140338189008b 0x14f44dd85830076) (w 0x1334256801b0a86 0x15941d484cb07ae 0xa4433829b10a2 0xdc400803f0086)))) (q (q (q (w 0x214400d85650f42 0xa6428853f0752 0x164406681ab0389 0x2e4c2d486a8806f) (w 0x7600e801b0096 0x15943c384ed0625 0xee01488510752 0xd4c1c489e91249)) (q (w 0xea400d85650fea 0x200201fc0290f0e 0x19ac2df875109a6 0x8f428b84470a06) (w 0x16143d383630106 0xdac1f989d315be 0xe841ac830f148e 0xea400d835f129e))) (q (q (w 0x1e8422688510aca 0xd644a7830f15c2 0x159401d803f06be 0x1e1c1d488510036) (w 0x31201dc02905a6 0x15940c1818915da 0x174a021c3a910a2 0xc3c02184f30ada)) (q (w 0xec35c803f06b2 0xea4014878705a6 0xa600d856510a2 0x2dfc052403b8882) (w 0xa41f0877c807f 0x28e5f286c680d3 0x159420f803b1411 0xa6014877d00d2))))) (q (q (q (q (w 0x1dc201dc01b0d81 0x15f427840298052 0x14bc2b1890515ce 0x2ab422e886080d3) (w 0x4fc05f8a37115a 0x13044c68a2504de 0x2b9c2218305124a 0x2c420983f30c8e)) (q (w 0xa400d856510a2 0x1b4048805e814b 0x162426681db04de 0x241421f83970b0a) (w 0xd8c05280690162 0x17e2b280290ee2 0xa402f84130885 0x64c57a405f8aca))) (q (q (w 0x14bc13786f90286 0x15942c288730b16 0x1304492406d8036 0x21c03680ed8996) (w 0x6c1f983f70c8e 0x74267406d8aca 0x200c0ec856e81f7 0x1e82082c0290aca)) (q (w 0x150429f872b01f6 0x1dc40c480fb8d72 0x111c01b415f82ce 0x1e9c29f810b0f42) (w 0xc6a01bc6b90742 0xb7c0c9c5050c32 0xdc45684a9088a 0x1ae42c3801d0a2e)))) (q (q (q (w 0x3140c18143027a 0xd5c0b381ab02be 0x2a1c4ca87bf0656 0x14f41d088010a86) (w 0x1b440f8487020a 0xd8c052805f0aca 0x4743c941978ee2 0xff412f8ab7007a)) (q (w 0xf456141c58132 0xd5c0af41c7800e 0x1e4c3f5839b0656 0x3142a187bf038e) (w 0x65c04c83fd038a 0x121c29e801b020a 0x29402f806d103e 0x65e2b2877106c6))) (q (q (w 0x1eac05588dd0d71 0x6c1f782f5007a 0x8ce2a185650832 0x1ae427682dd02c9) (w 0x49c096828d0f5a 0xff404c80971002 0x15bc2a181ff0466 0x13042c1857d0a7e)) (q (w 0x121c29e8197099a 0x154c02f806d103e 0xa42b28363014a 0x231202fc77109b2) (w 0x49c35c84ed05ba 0x15bc3d587ad0a86 0x160c2be812d0a7e 0x14f42a984d9099a)))))) (q (q (q (q (q (w 0x15944288029090e 0x161c28b8036814b 0x57c06281430306 0x1efc195835702ce) (w 0x4142a18a87132a 0x207c243853d014a 0x1594428877100da 0xde04c8801012e)) (q (w 0xdc26085ef0949 0x1594428877107fa 0x742228192806f 0x1ae445685170356) (w 0x60c09e85871002 0x57c0628143038a 0x150c19583570f7e 0x13043f5839b020a))) (q (q (w 0x121c29e83a10036 0x21443b8806d103e 0x29601b82df0aca 0xd5c0b3801d0bb5) (w 0x42c54389950656 0x1b440f85911002 0xb7c2b2877110a2 0x7605287a7006e)) (q (w 0xfbc29e8543038d 0x1ae20afc85100da 0x57c00e899515ae 0xbd440f8487020a) (w 0x21440368419014a 0xdc00d85650ee2 0x14fc119856e803b 0x29400e85830afa)))) (q (q (q (w 0x1b440f8487006e 0x1dc426c80290aca 0x15041bd401d90a2 0x1c428853d0536) (w 0x159426084cb05ea 0x71c09340378036 0x15bc0eb8543018a 0xa7c297853f12ea)) (q (w 0x6c1f882f5006e 0x132c266855309b2 0x2144014853d0982 0xa4c2b740378aca) (w 0x207c29787510b12 0x29b44288029053e 0xfb4534406d8aca 0x6c2a089bb06f6))) (q (q (w 0xa6c428853d0982 0x159426684cb00da 0x6ac3324037806e 0x1efc3958801054e) (w 0xdb41d089c3088e 0x276406287a10a86 0x1224240829f103e 0x1e9c01b846d090e)) (q (w 0x1dc426684cb0982 0x742b2885100be 0x261c40f8790806f 0x17e2b28851090e) (w 0x3ea036c14309e5 0xcac3fa81670086 0x14bc3b884f109e6 0x1efc42885650b0a))))) (q (q (q (q (w 0xdc3b8805f0a86 0x15043bf403790a2 0x7429e8037082e 0x155a00ec8510aca) (w 0x26e201bc48709d2 0x9bc04c8751038e 0xdb448d856f03ae 0x2b9c2a1852f0b7a)) (q (w 0x130401b841301da 0xa4058801b099a 0x7435884fb0aca 0x1a43b8401b8ee2) (w 0xde2b2801d0052 0x161c279806d0c7d 0x159401b856f03b2 0xde00d87710052))) (q (q (w 0xdc425848712c9 0xa43b8801d0036 0x31200dc77d0aca 0x114094401d9596) (w 0xde575856e8053 0x26ba00dc01b0075 0x207c2c4403b89ae 0x17842be81dc8087)) (q (w 0x14bc0ee4045818a 0x242f980c5053e 0x1e2c19282ef008a 0xa7c40f85bc808b) (w 0x1f4c01d86be80bf 0x15bc0b381ff08be 0x24c02f848709ee 0x1e2c2a1801b0012)))) (q (q (q (w 0xe5a034c0450a62 0xc9c0ed802111d6 0xc9414f881f0086 0x11429880690be6) (w 0x261a021cb3d0f16 0x133402140459636 0x1b72021c78b008a 0x6c396871b0c9a)) (q (w 0x135c3e5872c808b 0x17ea034c01b05ca 0x207a036c28709ae 0x2d8c2c440a5868e) (w 0x52c3cf806881f7 0x8f4195834b03fe 0x150c5b180fb006e 0x13b400e4069814a))) (q (q (w 0x75c2b38585099a 0x1ae200ecb63006e 0x29407d801d00d2 0x98c04c80d480d3) (w 0x17ec33481e7050e 0x6c26b84b70b96 0x161425681ff047a 0x2d8c46a80370a7a)) (q (w 0x3ec00e879f0d72 0x10c2a1806907fe 0x165200ec6c10a7e 0x2e7c394403790d6) (w 0x1a631283b08087 0x172a052c16f0075 0x121427b40d58cee 0x4540bf816081f7))))))) (q (q (q (q (q (q (w 0x49e32f8594820b 0x12bc2cc84d70d09 0x57e03581c08253 0x64e3d481410e89) (w 0xeaa0cbc0590365 0x3840b241b38662 0x7541ad87e8838b 0x2b1a0e3c115158e)) (q (w 0x161a0ebc0c30a62 0x1d120edc25b126a 0x3c44bd41d983b2 0x8ce06c816283bb) (w 0x1752131c1e308fd 0x5b4331428d8c36 0x8dc33e82348527 0xafe5be8160855b))) (q (q (w 0x1cba169c7230af5 0x127419242dd929a 0xc3e2f7844b11ea 0xc4e1e383cb0c21) (w 0x1f0c2e8801f12cd 0xd4e25086f0868b 0xd5e2a2844f08d5 0x11ac2778b070921)) (q (w 0x102417243598a7e 0x11a40b2435b8b36 0x6c331435f8f9e 0x17521b4c2810486) (w 0x177a1bac2a70d4e 0x914169439381be 0xe5e28c857485a7 0xa1c0b981770745)))) (q (q (q (w 0x49c24d43a18512 0x1c941038714824f 0xc0e18184ba8747 0x49637e81251351) (w 0x143411b853b07ed 0x21821d4c53d0a1e 0x8aa1d7c0bf099a 0x5bc0a8422b8356)) (q (w 0x10c424f83e282a3 0x151428585130896 0xf764f4801c87af 0x148a1efc4c30f45) (w 0x9141698577070e 0x23521f0c4d70d02 0xd1c43b881f13c6 0xfb61768b6a87c7))) (q (q (w 0x1c04d867f0f25 0x2da407e87ea8883 0x58407a87c288b7 0x59c5ad40f58242) (w 0x216130808488d3 0xeb2130c85d0eb1 0x12dc310855510ca 0x12060b788ec88ff)) (q (w 0x29fa185c30b1625 0x139a20fc41f04be 0x2aac2ea4485806e 0x5bc39c448d8036) (w 0x214c3ae449d8ef6 0x93c34d449f8f7a 0x1326164847c8953 0x58c059818d0555))))) (q (q (q (q (w 0x24c47e80090046 0xca41fe83f3012e 0x28e405542ab8f12 0xaac53582750132) (w 0x9dc35f832903c2 0x283c58382be8557 0x191c2138b0f10e2 0xafe1a28327060a)) (q (w 0x1dfc0e384270c8d 0x61443882370472 0xd140b28305031a 0x1f447488bd15aa) (w 0x2bc0598b0f0006 0x1bba03ec0a9016e 0xa4403e41c790be 0x36415d407d838e))) (q (q (w 0x109c14d8a0f057e 0x95c0b182e70bea 0x1e403280610522 0x2a403e8005000e) (w 0x1afc05b80af0166 0xaac13a882b04ee 0x119418740798d82 0x185417483410376)) (q (w 0x1ae203ec299053a 0x23a03cc27f00f2 0x1aec55585910a86 0x1aea0ddc0790d72) (w 0x20ac35e407980f2 0x47c0fc41c781be 0x71c45d8275012a 0x2a0a03cc1bb00f2)))) (q (q (q (w 0xc1419341bb8772 0xecc04741c78652 0x8e65a286b8811f 0x2a92155c41913c1) (w 0xf3421a42bb8186 0xba61e683aa857f 0x2aa187c07b0155 0x5bc5d8434180c2)) (q (w 0x76037801c868b 0x27ca1d9c0b70035 0x167407243b98832 0xf9e2d383e681cb) (w 0x1f1a08bc1171455 0x16940d944d384fe 0x13a63eb80788367 0x18aa044c5a10111))) (q (q (w 0x169c3a744eb90aa 0x1436003875289f3 0x542289c0df0c99 0x150c295415184f2) (w 0x14ae06f868a8a47 0xc32297c9370e95 0x37c1b4430d8532 0xb4e06f82d286d3)) (q (w 0x1a4a1eec06f07b9 0x167c34b453b8b36 0x36e13c80da8aaf 0x1d5219cc0950671) (w 0x9e45c74563812a 0x6260c4823284f3 0x137a092c0070249 0x97c0c942338b52)))))) (q (q (q (q (q (w 0x10be2d1842e8327 0xa2226fc34d0649 0x6ea144c2810036 0x154c04441bb8042) (w 0xb3613f82cc8113 0xb4a1cbc597072d 0x169434a42d38b3a 0x64e06181928acb)) (q (w 0x13421d4c3a90a29 0xf5c56844d182ce 0xf5e12b82371106 0x6f229bc09d0a6d) (w 0x2dc04745698d5e 0xd6c35b408f8a86 0xa34216456d8da2 0x10b60b68698851b))) (q (q (w 0x1afa2bac16d0d51 0x6d4062457b811e 0x160e4238160836b 0x1de21d1c3a30dfd) (w 0x16463868733040e 0x3922ccc5650ef1 0xa9c0de459d840e 0xfe453a83fc8b47)) (q (w 0x23d41ec844287fb 0x16a627d87048b4f 0x234c0b08b3109e5 0x128c0ac83588b63) (w 0x59423384a682b3 0xca42d884ed02b2 0x1ca20acc32708c2 0x1c821acc7330662)))) (q (q (q (w 0xbec09844618662 0xbee45486628263 0x10d41d5832f0801 0x88c01a8110865f) (w 0xf3415a4111844a 0x16c604786ba8803 0x5c60258171099d 0x1ccc39789f90e6d)) (q (w 0x2c9c3b944cf8036 0x1394237847308e2 0x42c2e1447189ce 0x3ee0ca80fa8b7b) (w 0xd420c3c1870d71 0x16421a8c4c112c2 0x170600d828707ce 0x97c2c58141156d))) (q (q (w 0x25f422a45c58826 0x1d1c2cc87608ba7 0x28645b385b28b33 0x6a22edc201040a) (w 0xc0424a41a980e6 0x3ac22b42f985f2 0xa741ef40eb81e6 0x1c7c223871c81e7)) (q (w 0x1796562870a87bf 0x134a2f3c3cd0bbd 0x248425545ef8216 0x2da422d81988beb) (w 0xd341a5814888b7 0x18661298a348c2b 0x1886399814911d9 0x1d743ad82611489))))) (q (q (q (q (w 0x1db412786de8c47 0x18ae59b86b8849f 0x1d343b582e90eb1 0x1906454803a85d3) (w 0x1aa2325c65d0da1 0x914149464d841e 0xa4e35e86d10d32 0x1cca0e1c5490385)) (q (w 0x152639686a30ac2 0x12620e1c1c303f9 0x137416944998006 0x23ca26ec10305ca) (w 0x175c253464f8182 0x158c08f8a208baf 0x18843984563961e 0x5ec34c46658e72))) (q (q (w 0x19de58b86be8cd7 0x113233ec08f14ed 0x63430485830c32 0xf822c1c12111a6) (w 0x17c43fe84ff0ce2 0x197c25781a1092e 0x4a42e385bf0c5e 0x138a1f0c0df048a)) (q (w 0x17c41f084ff12ae 0x197c43581a1092e 0xe1c2e385bf0c5e 0xbfc06f82450252) (w 0x25ba0d0c4af05a6 0x81417f81a10592 0x21ac307863909c6 0xe1c2e386050c5e)))) (q (q (q (w 0xb4c06f82450252 0x4040b041a1895e 0x59c0b783e10d72 0x1dcc26c80cf0342) (w 0x80407241a18e4a 0x33c2e386050342 0x33e39280df09b2 0xf4c1e886590979)) (q (w 0xf861f68b2e8343 0x116e22d86f905e1 0x2942180c3010f89 0x235227fc16306ee) (w 0xe6c270460f8302 0x342ec83128c5f 0xffc2aa400d874a 0x2404103806c8627))) (q (q (w 0x58c2318326874b 0xd9c284446389ee 0x194c2d5860b034e 0x136c25f84250ca2) (w 0xcc008813901e2 0x2c8c0ab8679058a 0x16543d885c70bba 0x49c17e85cb1146)) (q (w 0x7ec3604033888e 0x1ec41e7894c834f 0x204c03c859f0b2a 0xf6c36783d50d82) (w 0x734099867283f7 0x197c2ad8577092e 0x16541bf86750d02 0x15cc1cb85ff09ae))))))))) (q (q (q (q (q (q (q (q (w 0x1b4425685190b2e 0x1b3c17b833b11ea 0x572162c6c7088e 0xb042388167029a) (w 0x12540808135018e 0x174c0938457129a 0xb7c32c87b10cbe 0x135c2ca851d0a36)) (q (w 0x167c237860103f6 0x1b3422382c50d96 0xf141cc86c70a8e 0xbdc1ed86cf07b2) (w 0x1b04409807911f2 0x69c2a586c907aa 0x4d61ea86c11026 0x37c35e8099151d))) (q (q (w 0x131c36885190c02 0xf142a386cf0d9a 0x1b1c1ea88f907b2 0x130c2d3415d87b6) (w 0x5743658905061a 0x152c1ea88f907b6 0x1ae433e8ab082bb 0x7ee1248606834f)) (q (w 0x230a124c8c50d71 0xe64160c90f04ee 0x1afc3fe8662858b 0x2b1c4418611047a) (w 0x1b441518809083e 0x145c28c851b129a 0x1a44300863d039e 0xf641e282c5096e)))) (q (q (q (w 0x167c09a88f905ee 0xf6c36786cb08de 0x1b1c2a386cd088e 0xc360ae86c90a96) (w 0x16d42598107092d 0x197c4a682a30c22 0x18f40e780eb0a36 0x12dc34886010b2a)) (q (w 0x111c18686bd01be 0x167c23785470d9a 0x23e417b83c50d96 0x1b1c09a815d0d92) (w 0x37e1ed86cf0a96 0x178a075c2030ce5 0x37c48283db0a96 0x9dc2c940df87aa))) (q (q (w 0x1afc2a786bb007e 0x2dc36786d10b2e 0x267c1ed80df078a 0xf6c36780df0da2) (w 0x2e8c594888e81bf 0xfa09ac08f031a 0x2c435b89270a9e 0x2dc35f85c70c0a)) (q (w 0xb0436886cf0b2e 0x2b9a0aec5410732 0x80e0ae80df0826 0xcdc4c680d70231) (w 0x191c49285410012 0x11341b684eb00be 0x210414e829b0a8e 0x37c0ae8203083a))))) (q (q (q (q (w 0x150401f405f8a96 0x1a640bd801b0076 0x78402f86cb016a 0x17e16286bf1166) (w 0x2c406fc3690d6d 0x57612286d08233 0x16fc2f5856b0445 0x88a101c1ab0bda)) (q (w 0x9de0d585eb029a 0x1694367806f0d95 0x166c36882a38b42 0xb163e786b88583) (w 0xbde15183b30d89 0x64c10d81890fd1 0x86e0ea89288327 0x264133430d9416))) (q (q (w 0x5fc062830d04ae 0x99e12b818d030a 0x99c14a81d11251 0x8642a8430d84ae) (w 0x111c24b81e70b96 0x40418681930d8e 0x7643d486c9095a 0x99c14a88d30426)) (q (w 0x95c04786cd05ee 0x31429683d68327 0x58c48a80f70462 0x95c14a810502c2) (w 0x18642968ac881ef 0x6340c2817f018a 0x3de0c9825701ee 0x2f3436585a505c9)))) (q (q (q (w 0x5fe16086c4820b 0x5043a285670fc5 0xaec09e82950186 0x2ca20a0c257011e) (w 0x23c3f1813d0a52 0x95c0a08ab704ae 0x64e12b89288283 0x19c0af84a1143d)) (q (w 0x95c5638431011e 0x2cc0a2415f80de 0x57c06081d10392 0x51603784310326) (w 0x77a0afc0071571 0x19c49486490462 0x95c04781450a62 0x51629e814101ee))) (q (q (w 0x1aa43ae81710e79 0x127c37987590e0e 0x1ea45a981c882e3 0x64e12b808f00ce) (w 0x6e629681b907ad 0xdc367819b0d31 0x1ae4362884f0d96 0x2cc0a280b701ee)) (q (w 0x1bd413f8708806f 0x66c18e86b88337 0x2cc314869d0c2e 0x1e455a86f70366) (w 0x3dc04786c3006e 0xde0a280b71606 0x1a74274804b0d71 0x2ad40cd80b3054e)))))) (q (q (q (q (q (w 0x10ca0cdc08f00f2 0x143c195888307fe 0x18bc07f82ad09ee 0x6e40628195052a) (w 0x3dc12b808f0aa2 0x7fc5da40ff8282 0x17b40dc81ed018a 0x50407f86350aa2)) (q (w 0x1b1c0668af900aa 0x2c0c01b819b0d72 0x23c36180b7028a 0xde04786bb01ee) (w 0xab43f481d5158d 0x26432d83fc80ab 0x6562d083aa81ff 0x177a0cdc3130369))) (q (q (w 0x6d615180fb0656 0x2ba20cdc19b0559 0x6d4062819b0436 0x1b1435c82a304fe) (w 0x50407b82571606 0x2dc2d88037028a 0x128446f85868337 0x26449480ff12ea)) (q (w 0x3dc12b80550326 0x66c05981450282 0x148a01bc0370a8a 0x6a02ac0c304aa) (w 0xfda00dc3b302fe 0xad436640ff8826 0x51616c84f08283 0xab20bfc2570559)))) (q (q (q (w 0x140435841938f06 0x6d63348b648337 0x2e20dcc50b0d99 0x2e60908a2301ea) (w 0x121207ac01b0ba9 0xb7439941c98036 0x6ac100811083b3 0x2f0436040ef81de)) (q (w 0xfd40258a308223 0x446059811083bf 0x1b32109c5150d99 0x13ec22741bf837e) (w 0x86e00d828a8433 0x70212ac01b0509 0x6c1d541c189f6 0x9fe00d843484cf))) (q (q (w 0x156a142c01b0abd 0x6c2ae428b8036 0xad61b786cc8547 0xdea15dc3710d99) (w 0xde436642c189f6 0xb7600d84e485b3 0x15da17bc01b09c5 0x6c21b430d8036)) (q (w 0xc7600d85788627 0xa1a19dc4fb0aa1 0x6c27342878036 0xdb600d87f686cf) (w 0x1132159c4fb0565 0x13ec114436f89f6 0xdc600d85548453 0x135a1bcc01b0b1d))))) (q (q (q (q (w 0x6c2c9437b8036 0xeae00d85c6872f 0x172a1d9c01b096d 0x6c2ca43cf8036) (w 0xf5e4ae86cc87ab 0xc421ecc4fb1361 0x6c2ef43118036 0x107627d8a5a87b7)) (q (w 0x14d220fc4fb14a9 0x6c2fb443189f6 0x10d600d85fe8867 0xbc2172c01b05c9) (w 0x13ec21e42f189f6 0x10f600d8630886f 0xe12226c01b0cc5 0x6c24143858036))) (q (q (w 0x11c600d8678889f 0x170a241c01b0cf5 0x6c21444858036 0x12ce00d86828853) (w 0xfa225bc01b0c65 0x13ec13443e98036 0x12fe27d878284d3 0x1a42261c4fb1309)) (q (w 0x6c50944c78036 0x138e27d852e89af 0x1da107c01b041d 0x6c06d40778036) (w 0xcde27d833681b7 0x1721dcc4fb0771 0x13ec19c405d8036 0xb3600d82cc8673)))) (q (q (q (w 0x1b321ddc01b0775 0x13ec37d40398072 0xa627d802889cb 0x19a273c4fb1371) (w 0x6c01d406789f6 0x13a627d86488077 0x144a115c01b0455 0x6c13c44eb8036)) (q (w 0xe8600d83a084f3 0x49a1bac01b06e9 0x13ec09241278036 0xe4e00d8392824b) (w 0x11fa15fc01b057d 0x13ec155447f8036 0x140627d89aa8557 0x1b3206ac01b01a9))) (q (q (w 0x6c14643a98752 0xff627d83fc851b 0xbea1a8c3510d99 0x6c03642fb8036) (w 0xb6e00d82da80db 0x1b32197c01b065d 0x6c14944018802 0x142e00d85bc8527)) (q (w 0xba2287c01b0c99 0x6c05242e98036 0x144e00d8640814b 0x116a26ec01b09b9) (w 0x6c1d2445b89f6 0x145600d85e6874b 0x64a00dc01b0065 0xedc390403389f6))))))) (q (q (q (q (q (q (w 0xede04c8aae8327 0x224227dc18d02c1 0xdec340451b817e 0x2441db895e8a3b) (w 0x20cc1db85628a47 0x15221dbc5231492 0x148e1bd844d0c52 0x14a600181230f9d)) (q (w 0x2c52296cb7f0075 0x132e2c585890996 0x14be1ea84471639 0x38e11180e30619) (w 0x14d638f84330e39 0xbda29ec46f1645 0x2dd216ec2dd0992 0x2e9437f42f78ffa))) (q (q (w 0x1c02264c71f0e3a 0x19b42934545974a 0x1cbc2a287308a8f 0x15260d582da8a8b) (w 0xa74175841907b1 0xfcc1c483d8853b 0xf6605b803e85d7 0x6021f9c62904cd)) (q (w 0xdec2fd41818286 0x154630e872c8833 0x12e42a883cd06e1 0xda455b87248aa3) (w 0x50c2a886e70e6e 0x30c0b3819110fa 0x104c20d83ff017e 0x207c26686c3132a)))) (q (q (q (w 0x229c1d741919312 0x13340c8858b0286 0x6044eb41918d62 0xb941958a868303) (w 0x15562668a868aa3 0x60c35c804b0905 0x1fd43548b6f02ce 0x742a887590aaa)) (q (w 0x60440f8581082e 0x12e426683ff0826 0x1b120c0c191097e 0x104c0c083c504fe) (w 0x12e41bd862907fe 0x60629f8191097e 0x2c8c03681e30a09 0x1c7438a871f07be))) (q (q (w 0x12e41d986690c7a 0x141c04183fa8307 0xc140c181ab096e 0xecc33485170df2) (w 0x261c23684bf0972 0x4fc1b788ad090e 0x13342c5823d170e 0x6044918191057a)) (q (w 0x6042c5814309e6 0xe8c0364181899a 0x1c643b241838e2a 0x88c21e82710e62) (w 0x17b42df81830356 0x290419b86b90756 0x12fc25c81e106de 0x604178825f047a))))) (q (q (q (q (w 0x9dc12a41e38322 0x12e435c8271040e 0x16fc11185ed0c0a 0x50c10142718356) (w 0xeac0c082f1047a 0x23240c884bf0972 0x12fc25c83ab04e2 0x604178825f047a)) (q (w 0x289c35c42038322 0x6ac1018731087a 0x13cc09f823d097e 0xbc40a184cd03c6) (w 0x7840c181910302 0x97c11e84bf0972 0x60e0c8818105e2 0x13cc0c1845d094d))) (q (q (w 0xbc40a1813f03c6 0x4fe26681910302 0x149a0a1c4eb0d6d 0x16d4336864504c6) (w 0x60610082050fce 0x18ba0c1c8250089 0x34c0f44191831a 0xe1c21a40d383d6)) (q (w 0xa9422a41e386ca 0x25420f42038592 0x97e1208b64812b 0x22131c16d06d1) (w 0x2441a04271838a 0x25400488cf04ef 0xa962a680d901c2 0xa1a15ec61d0d7d)))) (q (q (q (w 0xaf435d42c9840e 0xa940b181670a9a 0x14b439b42bd806e 0x58c0b384b9057a) (w 0x1534152853f0d76 0x3f424842a5806e 0x21fc15b846b09de 0xa9615286b881fb)) (q (w 0x17f441188c10da1 0x1afc2f083ff050e 0x2441a0803f047a 0x3f215ec31500f2) (w 0xaf40048ad301c2 0x153404a853f0432 0x119c0ac831e812b 0x4843e181c506be))) (q (q (w 0x25449840fd8a9a 0x29bc419409581fa 0xd5c29f849081fb 0x3840c2818d0242) (w 0x2b4c43f81c5056e 0xa44516816282b3 0x24048834104a6 0x153404a80fd02b2)) (q (w 0x48413b82708123 0x25404c84e6812b 0x256002808f01fa 0x26405583410101) (w 0xa940488827012a 0x14340404095811e 0x23c0b180e1161a 0xa9404a809111a6)))))) (q (q (q (q (q (w 0x4860e88294812b 0x1e4a0acc41904a9 0x384586822f03ca 0x58c42f88d302c2) (w 0x56601f815881c3 0x17440c2ca6b09cd 0xffc04c85370c8e 0x56439c87370c0e)) (q (w 0x8f40e980e102ce 0x148a048c0910cee 0x3640b1818902ce 0x2c405680c51606) (w 0x19dc11e809104e6 0x67c05482368123 0x19dc01f86bb06f2 0x254048882b00e2))) (q (q (w 0x153429f8091854a 0x23c439c40958d72 0x147447240d9876a 0x81c1e6823281c3) (w 0x1c84052871482b3 0x1a603480f48313 0x7cc09580c30381 0xa3c3c041d18a02)) (q (w 0x3641da871483a7 0x79643b88bc81b3 0x193c2c281c11701 0x7c0b188c50bf2) (w 0x2a40408a6f164a 0xd2c1a680b70162 0xefc409838b071a 0x1964267421980ca)))) (q (q (q (w 0x1ac41ec837b0076 0x58c0b3822f914e 0xad405b8081003e 0x19418a80790432) (w 0x866409834b0656 0xd2c1958615045d 0xc5403c82190d72 0xefc040422f816e)) (q (w 0xc0e8423380ca 0x2a459280650466 0x2c92117c22f0432 0xbec33240a98152) (w 0xdec32c890301b2 0xd3419580b10152 0x2dc1c6833f0696 0x86435c88130716))) (q (q (w 0x2a6117831500f2 0x2a41df88bd1219 0xe2c1608be08153 0x2a403f80650886) (w 0x6ec41e83228433 0x8641c482c1114e 0x2a403f807b00ca 0xe2c2e680088377)) (q (w 0x2a403d81bb1026 0xbbc52e40a980ca 0x86630f83f28377 0x22ec0ddc0970375) (w 0xc2c0568040845f 0x8ce1a786988083 0x240a12ac2ef0651 0xfac1768389003a))))) (q (q (q (q (w 0x9c618a82c10556 0xc540f283890039 0x9c6159827084ef 0x862147c0a90d89) (w 0x2c0c45e83ad0656 0xd8c03886c30102 0x86611780a900ca 0x10427f8259014d)) (q (w 0x231454c80d7018a 0x8cc1f8820f0d72 0x7c0f288bd071e 0xefc0408a6f07d6) (w 0x10611780a900ca 0x58c0e882930d71 0x15bc1f882bb09de 0x9dc1c4838d069e))) (q (q (w 0x29bc00f81e5117a 0x19418a80790102 0x7fc01f83bf045e 0xbb435f822f0082) (w 0x21c4056856c8083 0xcac35882c104e2 0xc5403c83270432 0x204010828f0152)) (q (w 0x1041df8065045e 0x2a410c86c48083 0x98421d8ae4814f 0x14fc2b683b30e0e) (w 0x74409780a7003a 0x1e419384ff0656 0x29bc0548363062a 0x8bc0408021003e)))) (q (q (q (w 0x21c4193401d80ca 0x2a41c482bb003a 0x19411780810042 0xb0435880a6803b) (w 0xfc405780b3003a 0xefc020806505da 0x841de890c803b 0x7600e8329045e)) (q (w 0x290a00fc6b11605 0x10623883ab03be 0x1b422683871539 0xda053c12901c2) (w 0x8f431740a98a96 0x81c10d82c902ce 0x386099811281af 0xa6c20989ad15cd))) (q (q (w 0x4a62be84428227 0x2bda097c7f509e9 0x7463ff82ed06ba 0x77e18d861707e5) (w 0x1c3a0f2c3ef10e5 0x5ac212421985da 0x1702117c13902de 0x8ce555837b0bf6)) (q (w 0x10e3a180430149 0x966140803f0149 0x136027804d0b55 0x40411082350e41) (w 0x72c50c804d02ae 0x7a430e819f00b2 0x11e43bc859103da 0x17a402182590e1a)))))))) (q (q (q (q (q (q (q (w 0x8f41ea880d0766 0xa2a021c2810466 0x13623a84550586 0x3dc0c688d31611) (w 0x25419d404f84ea 0x2fc1db814b011e 0x145c1b18212817f 0x187c3ca828b0ad2)) (q (w 0x18a4316822d0d9e 0x10a423681610896 0x234c36281350822 0x20dc0278b03017e) (w 0x3dc0c68079062a 0x1b0c05780b70166 0x146a027c275076e 0x3dc0c6804f11a6))) (q (q (w 0x244453404f84ea 0xedc0a5821d112e 0x45402a409191a6 0x283c41b80910552) (w 0x63413a80f7009e 0x13e0478abf011e 0x9d41db808f157d 0x2460c2879280ab)) (q (w 0x3f404c8079062a 0x2e402a808f04ea 0x23c55f82750132 0x15a205fc8a700ab) (w 0x7c03c82671042 0x26407e879306c6 0xc5405b849f00aa 0x1b0c059804f00f2)))) (q (q (q (w 0x7e05f808f076e 0x1b12027c0f70b05 0x2dc05f804f003e 0x7e13a808f157e) (w 0x7f2027c3b70d71 0x69c13a81650462 0x69c13a87570156 0x22dc3f881f880ab)) (q (w 0x15403d8275034e 0x9d402a807b105e 0x1e604c827480ab 0x1e412e40bf861e) (w 0x69c13a80bf023e 0x1e402a827503e2 0x15400f867680ab 0x7c5dd856c803f))) (q (q (w 0x1e61e6819480ab 0xeaa05fc01f01e9 0x64c03640f5803e 0x11ea07bc01f0e66) (w 0x111c3b740fd8c8a 0x55600f8154823f 0x55a0a9c01f02a5 0x7c10d4157803e)) (q (w 0x64e00f8288830b 0x7b20cac01f03d5 0x7c14341a7803e 0x7ae00f84388397) (w 0x7ba0f4c01f03d1 0x7c29941ed803e 0x7c600f837083df 0xdea109c01f0ae5))))) (q (q (q (q (w 0x7c1cb421b803e 0x8b600f83b2843b 0xf52118c01f079d 0x7c4b64259803e) (w 0x9c600f8a1684cf 0x10ca13ac01f07b5 0x7c1724277803e 0xa1e00f86008503)) (q (w 0x181a144c01f14a5 0x7c2dc428f803e 0xa5600f844c8527 0x11c2152c01f089d) (w 0x7c1f442a9803e 0xad600f84c68567 0x159215bc01f0a75 0x7c2ab42bd803e))) (q (q (w 0xb9600f842e8587 0xea177c01f0775 0x7c022403b803e 0xbee00f83a0808b) (w 0x49a182c01f06e9 0x7c1ad4127803e 0xc6e00f847e8617 0x35218fc01f0ad9)) (q (w 0x7c14640d5803e 0xcfe00f8598851b 0x1b2082c01f0209 0x7c0d4406d803e) (w 0xd3600f85da8353 0x144a052c01f0149 0x7c26e4357803e 0x72600f81c886b7)))) (q (q (q (w 0x145200dc01f0035 0x7c1d2435d803e 0xd9600f852c86bf 0x562020c01f0081) (w 0x7c1644159803e 0x7ee00f81fa8593 0x14ba034c01f00d1 0x7c29a4371803e)) (q (w 0x34e00f80d286eb 0x6220f1c01f03c5 0x7c0534189803e 0x35e00f80d6814f) (w 0x10a0c1c01f0305 0x23c20e401f803e 0xe619c80388087 0xa02019c2570065))) (q (q (w 0x146c10b42578656 0x77e02581de842f 0x12e0b6804b02a5 0xce659187b104b1) (w 0x1a62006c0730019 0x7fc45a4073841e 0x70a1bcc1cb044a 0x193a0e1c1630c7e)) (q (w 0xc55381c3016a 0x1f0c0b1808f000a 0xac15c437b81ba 0xae6209898c8057) (w 0xbac250814511e9 0xd5401541458886 0xddc0608165028a 0x2d1c2a785430a9a)))))) (q (q (q (q (q (w 0x140018aa70386 0xdec5f080dd0f86 0xa5424287148057 0x105406c80ab0106) (w 0x70c1bd82b90056 0x1f0c5538005011e 0x59c0b281010006 0x1b42015c0dd02c6)) (q (w 0x1ec01541458206 0x43e171810e8057 0xd611180350449 0x9043d886690301) (w 0x964116803b088e 0x1dbc30e8103052a 0x48e0918b9082cb 0x7340e1c2cb08f9))) (q (q (w 0x18a40c981850366 0x114c28242e38bf6 0x7760ee82a285d7 0x7b2172c3ff05c9) (w 0xc2407a4355818e 0x1b2a184c75b0e36 0x36425b41c98392 0x59c27a814886ef)) (q (w 0xe1e33086b886f7 0x3d2067c0cf0f01 0x20c11543898c0a 0xe360c786b88717) (w 0xad613a89cd0569 0x3e007801104ed 0x1ae2008c1150d71 0x66c0f64115919a)))) (q (q (q (w 0x7c20cdc0cd170a 0xcac13342e585ca 0xdb6120836c84cf 0x1ae21c7c41b0db9) (w 0x2b3435c40b98172 0x3be14180ee872f 0x4c21d0c25f0325 0xcc4098c3c70796)) (q (w 0xe963c282a715b2 0xeae39f82bd0ecd 0x17ec08180ef01c9 0x236118808d0436) (w 0x91405343ad8cba 0x4be0c7812e814f 0x552069cb6101a5 0x142a0aac157068a))) (q (q (w 0x3040cc4157848a 0x18bc57484230862 0x312060c4c105e2 0x9ac136819308d2) (w 0x772060c0c1047a 0x3a4069418f849a 0xe8c10987268333 0x1e5c14541dd8e4a)) (q (w 0x13c40b3846d1382 0xa2a109c51909ea 0x18143ca89c11266 0x12b418686890d0e) (w 0x84e28c82450426 0x7ae0bd833d03d5 0xd9a135c3cd1239 0xc4a136c33105c6))))) (q (q (q (q (w 0xc32145c32d080a 0x63a171c28f0606 0x1b433a83d30496 0x14641d1821b03ba) (w 0x9b20c7c7250e4e 0x5e406941dd8cb2 0x772069c241047e 0x18720eec5fb06da)) (q (w 0x63e38d86ff031e 0xcba069c0d30591 0xa2c215861107a2 0xbc6083822284db) (w 0xdcc43b82af064d 0xb6a045c08b0316 0x236c04182df0a22 0xabe1b1810b147e))) (q (q (w 0xc0e2c88207019d 0x1c94189c38901ad 0xdbc17687ee865b 0x10ac1e884bc868b) (w 0xcc619882bd15b2 0x34a064c1af0191 0x6ac30e82070d1a 0x86c2fd87670e12)) (q (w 0xa5a069c22d0bd2 0xa4c1be83d3133a 0xcac1a1827506ba 0x2e743614297862a) (w 0x7f60fe854f018e 0xd0e08384b5092d 0x88424b8525024d 0x16d432b86710a4e)))) (q (q (q (w 0x8b4334823f0482 0x41c09c84968443 0x3c407483388273 0x111c036803b0442) (w 0x1564009830481d3 0xa9c13b845501a2 0x4ec1804013888e 0x82c14187d506ce)) (q (w 0xa1a068c46f0412 0x12c42c683c90a2e 0x1b0c05e8421095a 0x17c36386b70faa) (w 0x9ba05ec6c90d96 0xae427088fb075e 0xf4432a40f18226 0x7c417c82c71436))) (q (q (w 0x9ec1a841138502 0x1a3c06880a48277 0x9be209838e81a3 0x9de2da86710709) (w 0x1e42f9832b11e9 0x126435c427b8112 0x4be09786b8850f 0x1e415cc3ff0f6d)) (q (w 0x2c0004301857e 0x2512000c08904da 0x2e1a58a790c6e 0xc1617683e30649) (w 0x86c15e81a10525 0x6160bc81848343 0x612149c4610e2d 0x4f43174185840a))))))) (q (q (q (q (q (w 0x4f624588ad179e 0xd4626089370de1 0x1db21b6c08d0ee9 0x27442c243738be2) (w 0x142428b83631206 0x145c06a437d8a0a 0xca451787ce870b 0x694123843c8713)) (q (w 0x91e36d876c834b 0xb3200dc01b0b6d 0x14608585ef00a2 0x11b415089e70641) (w 0xf7c264871d0b6e 0x74c2b0877a8643 0xe94363438f8d6a 0xaf21d7c6c10d96))) (q (q (w 0x4041c543b39606 0x25c17983fc8717 0x6c5794097800e 0xbce1d282bc8037) (w 0x2fc3fc861b0d96 0xede0b38040876b 0x23d21ddcbcd063d 0x3b607689250532)) (q (w 0x1aca10cc2190675 0x1b0c58183010ac2 0xc921dec2190a96 0x150414e83bf8b92) (w 0xef4365429d85da 0x1af41888629053a 0x17d214ec0b3011e 0xe2e176863b0716)))) (q (q (q (w 0x1fe458182b7071d 0x14fc2a586b7017e 0x2cc14e81d106de 0xbb41df429d815e) (w 0xa7614e86c4856f 0x4b21c7c40909ad 0x18240b043bd8fc6 0x2e9426d85ee82c3)) (q (w 0xef40b086b915e6 0x111c2828517175e 0x19a431e80f50bba 0x6ec11881e7045a) (w 0x20e40b0c6cb0356 0xef614e86bd0d92 0x1ebc049887f0011 0x14141b1844707ee))) (q (q (w 0xffc481851701aa 0x2c0c13a81f10656 0x1af40d583bd0556 0x8b433480b30d92) (w 0x1b1a06ac1bb053a 0x35435e853f02c2 0xe3a06ac29d0d92 0xcf41854161895e)) (q (w 0x1c8439386a10daa 0xcf40b086b48557 0xaac18f8b590d96 0x1b2410d80d50d02) (w 0x1b1405780b3053a 0x1b1c19886ce81ab 0x1b0458186cb0a96 0x2fc3fc85710926))))) (q (q (q (q (w 0x127c13a821b0cb2 0x15041d786c282c3 0x58429f87f90926 0x127c13a80bf0c36) (w 0x2bc1dd80d50166 0x20e20b0c6c501aa 0x2c0c0d5837d088e 0x8b433486c90d7a)) (q (w 0x58414083ff04ea 0xa7606a80b3093e 0x8b4334883f06f9 0xa0435e81ab07fe) (w 0x127c0b086c90a7e 0x58614e80d50166 0xc7a14ec30b0da1 0x2cc24f80af02c2))) (q (q (w 0x2c0a06ac6c501aa 0x2a4414e41619312 0x1aca14ec6cb0d6e 0x9d42b087af0566) (w 0x2cc05f87f902c2 0xa7436580d50ae2 0x229a14ec0b3015e 0x354358829d01aa)) (q (w 0x2c8455640d58d8a 0x4f40c8818d04ca 0x2ba4148860e8323 0x4fc0c8836f0372) (w 0xae413a41b981aa 0x99605f87f904fe 0x996132838b1605 0x99413fcbc50965)))) (q (q (w 0x99635e80bf0ff2 0x6ec31d889d1089 0xc7c1958af6853b 0x1b02155c1b9015e) (w 0x2cc155805580aa 0xb3a0dcc1b9015e 0x6ec03e88c70126 0x2bc0dc830505da)) (w 0x7d81aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7139977688216427742532484708057098),(5,76171477306278366437712079),(6,6774564996098088503714114320130071),(7,517972787932028935),(8,102815948431406),(9,3992233582707386744269500476126972255016435752),(13,4036922185888840249218562394648995687376961574),(14,14161666199),(15,74962256289203565623779375),(20,8634040092485383184499),(21,1058469619772547207),(25,626470506292979724547169566835),(26,1414163272303001611),(27,139102583791803),(28,846779546564911238),(29,4362534960),(31,136352328237113),(32,69520835506133846121111594),(33,7121285479051029528691),(34,96722330575308749361905720),(36,12322888955985366491143),(37,11142189240628413808657),(38,113652235457531251960594505),(39,14429937710),(40,747748126294438480562763456529),(42,1135020366265188449),(46,1117019163707097185),(47,15101255872),(48,103366643605651),(51,6936818044912748806259),(52,47834259308566),(54,4362567736),(55,139104932995265),(57,79169199734831),(59,9150666050926625734753),(60,1585333595798167632),(62,71032656976055724113928247),(66,139100771729565),(68,1035928528602734689),(69,9335137995814715236499),(70,37783175091511413495488558),(71,1581239),(72,8634040110076360999027),(74,8523359635189950996526),(75,129206978699379),(81,128658296430691),(82,62126769504303),(83,37783359595007339110342715),(84,139103724642491),(92,129205166882862),(94,275393405170387665477641248996528454291133667855368220),(95,428),(96,435603471524802271035065061750678703988801),(100,2332732137901609417499431710023690),(103,623996741834561727563032961079),(104,911161350079068966706804695087),(105,594280738806770214743078084667),(106,1080987068824764471),(107,96723400707168341942870071),(108,1135012671697158205),(109,2398346971951317467174),(111,85766269526064),(112,32038784983802034270830602),(113,37783211994004011390222378),(114,1441220604597854264),(116,60150082125198666234387639801687269432),(117,299613227610234533879558365228),(118,5132063720829772909831783056015566),(119,6368961373794592712843636861444142),(120,5132063720829809803322678046048412),(121,1121528814138679501),(122,432),(123,8855301948774091194424),(124,824256598410469415),(125,1085494517749522601),(126,15053047625036465766440),(127,139103322128538),(129,68723839295536),(130,131955220553820),(134,32340684347767820887670790),(135,13355924648407215857675),(136,113262650056719),(137,60150082127673639507913222190715863084),(138,102815948292142),(139,132502896615563),(140,123699420684336),(143,8855491060922825105507),(144,869298094323687600),(145,129758144094347),(146,8670811987839701573747),(147,58830449360938),(148,9335156013512968044752),(151,1085497266796634158),(152,55497418999626703201380998907731468358),(154,76171477306278366571667631),(156,13355924648405873598509),(157,76473708761182573151199346),(158,9335137998015013798062),(159,139104395567159),(160,933974),(161,1441237647028084792),(162,138542827659312),(163,8892195431967533416464),(164,1080969473349263407),(167,3288653839),(168,11142342363015744405542),(169,1360113478899417102),(170,747788327911460495553596801038),(171,4612167939325604257818),(172,4464621025927757307959),(173,100613434908761),(174,138542827675707),(175,98416626655366),(176,136354475163737),(178,4868357695575536308215592518082608),(184,4868347825001918953402195382108247),(190,33851841631294956146851856),(191,76473192036149335736828076),(192,4126125166683064173642484422395012804478689324),(193,792356586808465621361402019936),(194,1441214007528054825),(195,100616656527406),(196,8855301948767514066991),(197,139102315061402),(199,2810231492345122651979506935576230688195092538),(200,76473450479738993503584428),(201,175926223011888),(202,1396146674501828630),(203,34456525915544702910005271),(204,51509653781110971594074648733632790567),(205,59489240974877389944358554225391034390),(206,11409866798),(208,307045703918259249557736652879),(210,4612203991212367454255),(211,1396146674501730326),(212,11437373171306787553299),(216,9298240005718076661856),(217,1585329197751664719),(218,69953138594112420575669741950050074664),(219,8486466157489234174016),(220,71032878413545802293846071),(221,1695883),(222,1540279456911474758),(223,842271545871089778),(224,819754100241612915),(225,36271648864110448331882540),(226,127005338452103),(227,13893214406),(228,131948375310384),(229,175926223011896),(232,1135039063265132751),(233,9298276029016866521177),(235,9335174029561348718773),(236,886437612163876186140134916160),(237,1139540460647653546),(238,8356649896469834682729153180426288),(239,29319698112943136233086993),(241,517967839459205205),(242,1139540461721395355),(243,3416427),(244,1396146674501828646),(245,15200662114420499423249),(246,1396146124410372118),(247,68723839205405),(248,6510313560),(249,8633918497494601515146),(250,827020116169976890161529176111),(252,842273747041992855),(253,4612231017210392829981),(254,886420685468344603951462367311),(257,13208332681419567013961),(262,9150666047630171045977),(263,35737886384145),(264,9150512881256066572303),(265,596749967690404270428587040827),(267,623994626214408963447481245852),(268,76473708734158225400053875),(269,413),(270,66528238829624),(272,492749472769627473792103522737424108576808),(273,1414163272303001642),(274,1414163272303001626),(275,1414163272302936090),(276,1117027412326383731),(277,517946396431958042),(278,420),(279,37480722140570882396266543),(280,416),(281,74962256118053577792389167),(284,96767426256942),(291,9298194943328960430141),(292,1053944578527281198),(295,9298194926832661831741),(296,37478951172067865624117276),(298,13893157003),(299,14026547292),(300,424),(302,100615649837190),(303,4125806661722910743014262085153365794906062888),(304,8634112177563386011744),(305,292766414526455825),(306,41875712486706080783653645887900229687),(307,72846488039968137544212536),(308,76473708761163329214783603),(309,127001713975385),(310,15054128499943426236495),(311,139103052759068),(312,1441220608355999797),(314,6510280784),(315,7626493056676983223108830841110568),(316,96723215973965195295293487),(317,58491062448876438067377824836033978455),(318,76473708761182573487063239),(319,12987642848257789526113),(320,6510313552),(322,1693419988130136120),(323,1053944579668107310),(324,6125438744705404038538038238920710),(325,1585335794821357645),(326,4169428079254035374094),(327,563016481593065532),(329,8855364999164914704442),(330,4362567728),(331,60151806345425610737718343449444933638),(334,138554237444303),(337,1693419988130267192),(338,517972787932512298),(340,26391433527334),(342,8633923006042299809964),(343,896345060379921546592676962351),(346,8892123343589384847416),(347,8855495624452212359312),(349,14295916658),(350,62128917250127),(351,1585333595798208599),(352,963886882650996851),(353,544997684231667760),(354,1035927981262946350),(356,1441218405574606903),(358,463901001343385614),(361,563009333223759931),(363,1261591),(364,14161174642),(365,481917599077490714),(366,7464223873909382567510261274902572),(369,517249969361719402666559716810647616716840),(370,9334597490184165007416),(372,106394622747099001271402576),(373,111829918476949987696984103),(375,1441288232414748720),(376,11585037196439035723821),(377,871610737132287133915290460239),(379,61479310120983582144144381721146966065),(380,1630361895557537869),(381,14316114619604186660881),(384,12987566287611530846295),(385,41875712499088503712552542970529128503),(386,139104396075215),(387,14094540954),(388,70730425426523139070091278),(389,68725986951197),(390,1711436585663037500),(391,12282183815),(392,3383355),(393,9335137998007966375991),(396,1504246261309063238),(397,693607674835296278),(398,1711436585662906428),(399,138548934877264),(400,32703909357245053949453923665505833452152568602671),(406,626472622171607617807168520247),(407,15054128499941815550031),(408,7464798281412636652810498506235983),(411,626472622171607639805522198643),(412,517972787999858726),(413,1117019165787865203),(415,9150666047629634240600),(416,103366643630227),(417,13356005718149585920045),(418,9335137998015282405491),(422,960732746783178471124440047654),(424,626470506330021851825136074896),(425,4888642614005963576724028493488272),(426,1396207697397170198),(427,1080959577744744504),(428,8855365002463449587776),(429,4612194978517769265211),(430,66526963753040),(431,15089999668772650541096),(434,136351656190000),(435,1657386792259289136),(436,35738087718941),(437,132506923581645),(438,623992506203507668607664840750),(439,15436898419),(440,517973337956999210),(441,76170812597398444479758378),(442,70730646787462470421659686),(443,623979815102064580937245974554),(444,6491148554827686996453195635974170),(445,8707800057076181770287),(446,916152102484763147368038940722),(450,134697892593714),(451,132502560841774),(452,8486434630092149088426),(454,132503030603822),(457,53332220182587),(459,1058470170803527726),(461,1139543212648112304),(464,33800793651308889628624687625692372975253016936488),(465,9150449853955188408377),(466,7140235158587696201034059584561231),(467,1860050425496748082),(468,8338874180054748971122),(469,8855473096551423549528),(470,37783175123059151278137399),(472,1540278906820018198),(473,9150593984531796861007),(474,8854914593572445151311),(475,69520835506151994505420842),(476,1139547061341495411),(481,9298086840439994327101),(491,139104060350578),(492,136354542829625),(494,9335174030111171772494),(495,8634112156672665083962),(496,1058470171139063982),(498,136354476007638),(499,1441214007528095791),(502,129207784562827),(506,8486322008206566809616),(509,120959836307539),(510,963881381267652723),(512,66528104685657),(513,1837521980522823709),(517,1932106369059225679),(527,6899902034917157068915),(533,1585333595798102089),(534,79169199677487),(539,75264192573692292235722867),(542,481918149437308975),(544,1053955575053140115),(548,93696215650149293718151206),(557,5132063720829809704225343093735539),(559,102816753819802),(561,8892267506062165672111),(571,85766269542459),(576,111225787599529898595065903),(577,463901001410535438),(578,32989308600346),(582,28724166703),(590,9298239982621621100591),(591,1080987069696835665),(596,5756032738067560767504),(601,1585380328196546652),(603,517946946456313882),(605,33853944816841031007174696),(609,7505115550093174195750185911320626),(612,7261682063565781206096727329161263),(613,9335137989766931775669),(616,11408908334),(617,11142297321521979711530),(618,11142315338119512449038),(619,14020088505352482938909),(623,123708951314577),(624,1139543212648104124),(625,1058470171608981619),(626,851280397144834163),(627,70730056581745549841088627),(628,1103481976277581939),(629,1441187618846343197),(636,11806479219254303776797),(637,132504104591530),(638,1058459725308936346),(640,6899902032168378056819),(645,481918149437284378),(646,1053955575052951699),(647,8264789916149141143599),(655,932356185352691847),(659,921139219441970303187357696050),(660,1058472368484507787),(661,436884901942657053),(668,11437499272096421175318),(670,108203325485551235583762470),(674,7261682063566002567025611843829807),(675,990463861641951598581708652594),(676,4243233054552609906714),(692,12618608822715979284559),(698,8264789916149141086255),(701,1499200),(703,8633913996085943459883),(712,9150666030035837517881),(718,11806479223652350386231),(721,12618036865563303231567),(724,15235211379),(725,213856219643910),(726,1035945575932575878),(727,117659959246987),(729,213308745809960),(730,224853617901608),(731,13208332681418425950255),(733,14430060698),(735,3547451),(738,139103321940141),(743,3186983),(747,9298240006267967348906),(750,3547439),(754,8634112154473641828406),(757,11437499272096421175334),(758,3547447),(759,91277847448039477437923375),(760,562985691509047338),(761,132505044328583),(770,3547457),(774,222656742391880),(777,139101174472872),(778,8301976199303757439023),(781,3514703),(782,66524816007216),(784,7464521003396424265348751452274735),(785,7342856270845887814182767992504394),(786,3514711),(787,911181903773496907051444265040),(789,100617126207534),(795,623996742093032377856596467912),(798,3449191),(801,8633913992795529773191),(803,14765670587),(805,1134969232866893871),(810,200666509836360),(814,563012080190840879),(815,3481963),(819,129205167022126),(820,3449203),(821,79172421034033),(825,36573880323514957748928556),(838,544997681681326127),(839,62126769537071),(855,126449676312647),(856,2039922),(875,6369300608055669179713394143805487),(882,11140472878),(885,1067482318263410859),(925,13577312602188029632529),(955,132503030800430),(967,9150621011627119288416),(969,1053957775351300234),(972,70730646913613844503167147),(973,70730646913613845308473515),(978,14429667475),(984,3481959),(988,1630433364417462346),(996,1441214007528063023),(1007,11437526296992653131814),(1011,220455571390504),(1013,1139543212648366288),(1014,914316493377355804),(1015,1139543212648317130),(1016,842269349062525062),(1020,3514721),(1026,3099395317540793450536),(1027,123709890896079),(1030,3481903),(1033,123709286916303),(1035,1269894),(1044,1139516821147631770),(1045,1532054),(1046,11806461178466844139537),(1049,12550586507),(1050,8486511180284925698087),(1051,1085473625686343855),(1052,1761382),(1055,126451555590243),(1057,842273747645841542),(1060,14094123083),(1069,8486340029205837258813),(1072,9150670557827942449320),(1076,8855446081008020537488),(1078,8892371093803075444872),(1080,1080987070167130256),(1081,139104060407989),(1086,98967926169768),(1087,127007553347719),(1094,132502963200105),(1098,623996742093032377854448730280),(1106,14429642890),(1107,1892466),(1109,2039894),(1110,1139543212648317098),(1117,12282159242),(1118,114363102060679),(1120,14020088512500852293692),(1123,9298167931629888307354),(1124,136343804387383),(1137,1080943079768596527),(1140,11208441991),(1146,9150670557827942711496),(1150,15101305032),(1151,8634112159971199967296),(1152,1842040971433844776),(1157,126447528566823),(1161,13577312604388663763017),(1163,139103993176218),(1170,1053963273178300620),(1172,12617998514),(1174,1630433370859986986),(1175,13356005721448725102666),(1180,1139539913509298381),(1186,132506252337354),(1190,13208413754460270772294),(1203,98416425255046),(1210,139102516641946),(1211,12282183818),(1215,111225787599529900205940815),(1219,1139547610761756872),(1220,1761394),(1222,1139543212648267957),(1228,130305953980587),(1230,1630361895557636173),(1234,76473192009122789901680778),(1235,1139516821147566234),(1243,1058452027854921882),(1252,7084346957107501006992),(1261,114363101438023),(1269,9335137998015349399721),(1274,9150620988537844391975),(1275,114363102470279),(1283,1139543211977146575),(1292,1747432393037717551),(1293,13429788193594314203180),(1294,1819489987075645487),(1295,14094516411),(1297,102816485294234),(1304,8486430115490425069607),(1309,1049465169229701254),(1311,139102315413658),(1312,9335169526511208620205),(1317,9298023808193931870364),(1324,67707557569739948162424879),(1326,13893189786),(1330,11806479192865622056977),(1331,11409891374),(1333,1728659),(1334,16980197533),(1340,1135039612953682121),(1341,9150670554525783621741),(1342,8892366589103936454790),(1345,1035947225669755014),(1354,12550815914),(1366,1139543212648366256),(1367,14429667463),(1369,118207835881606),(1372,98416626581638),(1373,9150512881256066981969),(1388,1585329197751697487),(1389,12416573609),(1393,1139547610761617589),(1396,1139544862318485692),(1401,13355929156955920621615),(1403,15772287183),(1408,129204428857483),(1409,136354475982937),(1415,6936818041062713122950),(1416,14094123101),(1420,10134642742),(1426,15772278938),(1430,9298086833846011830353),(1436,12282290330),(1437,1499283),(1443,132506923573455),(1445,12282052742),(1447,9150670557827942711495),(1450,15101190349),(1451,37782510950181812616658984),(1453,9335137998015349260457),(1458,61479310120983581885907971940762877992),(1460,1139543212648169648),(1462,309514329703889416103032922159),(1467,299616854461565931802300153900),(1473,11812519982),(1474,108202661326189092844003375),(1481,7600923328665922953231),(1485,113643491624268673533354039),(1488,139104060145821),(1490,108203104088588605979025455),(1494,9150639005135377129515),(1495,9335151511563211907253),(1502,113259362132049),(1508,9298086840441269624910),(1509,1080972771884539985),(1520,1499250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2545478 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af431481ab074d 0x2ba41ff85170966 0x3143098445131a 0x2cc09f89eb0322) (w 0x1f406a81b9114e 0x2bc059826480fb 0x14fc0dc88a700fa 0x2124093407d8372)) (q (w 0x8b4334850906c6 0x42c2a48083107e 0x6ec09684fb0d72 0x118a049c1ab027e) (w 0x1af2093c08f031a 0x1f406a86c90126 0x9d402886988127 0x1af436380f50bba))) (q (q (w 0x1e6c58184fb0d72 0x4fc03780931312 0x2cc06a807d0d92 0xc8409386b880a3) (w 0x1c9c36a830b0656 0x24e116863d011e 0x4d410b8a79091d 0xcac18f4135831a)) (q (w 0x22320c8c0af024e 0x17bc5d2837102ce 0x10f412381b98216 0x24c0d581910d72) (w 0x177405780d50d92 0x144116863d01ea 0x29ec26b409380fa 0x1b4435b82170812)))) (q (q (q (w 0x3d42ee85ef02ce 0x1b1c35e821b0d02 0x35436481350d72 0x1ac403e8051015e) (w 0x101c07540518126 0xe0c08386cf0672 0x9d411186c70d6e 0x13dc41b832b047a)) (q (w 0x39c51d85eb15b6 0x6340b18643018e 0x4fc05786c9011e 0x12cc07a85bf0bda) (w 0x1af40d580bf0ff2 0x1f405980d500de 0x28436f409380a2 0x1ae42a4843d0372))) (q (q (w 0x177405786c90126 0x12cc116863d01ea 0x1af40d580bf0ff2 0x14403e80b301aa) (w 0x39e2b486c08127 0x1b0c073836301d9 0x58413a832b1312 0x1fe425983ff0126)) (q (w 0x1f402880bf0c4a 0x15406a806f0166 0x14602880b3015e 0x312049c8391605) (w 0xf9411e886d04d2 0x9c35c854b087a 0xcac43f80fb024e 0x1144364809304ea))))) (q (q (q (q (w 0x6ac03e80b3027e 0x144453806f0d7a 0x152c581402781aa 0x39c5de827481cf) (w 0x144059806f004e 0x28435b402781aa 0x6ac35c8549087a 0x9d419588a7024e)) (q (w 0x1b2404986bd03e2 0x35403e805108a2 0x154028853f015e 0x9e05780b3004e) (w 0x14642f582eb0545 0x9c36240518356 0x1be06e86b8804f 0x189a03ec14b0255))) (q (q (w 0x107c35c40938296 0x3560a589a48143 0x1ae206eca410d71 0x147c35c40e7961e) (w 0x3b632186b881d7 0xf8207dc14b066d 0x52c09e41078296 0x4ae58086b8824f)) (q (w 0x272209ac14b03e5 0x52c3cc413d8296 0xa60a5802882c3 0xab208bc1170d71) (w 0x52c22041638296 0x6460a58356831b 0xca0dcc14b08b5 0x52c0b840338296)))) (q (q (q (w 0x5fe0a5817e82e3 0x1ae20f9c7f10d71 0x71435c42178a52 0x48e09186b8838b) (w 0x302015c02b0d71 0xe2435c40c18296 0x23c01386ba8297 0x12b40714027816e)) (q (w 0xbb425584a50202 0x91e01386be81c7 0x1b9210cc1e10431 0x17ac01d8265818e) (w 0x1ca2134c0f50bda 0x1cb439983590342 0x1c5a155c0270e5e 0x1c7439082930342))) (q (q (w 0x7c13441a18e36 0xaac0d0820703c2 0x1b3c10c85710926 0x8ac04180aa803f) (w 0x9c38a81a1914a 0xcec4568101042e 0xcb41b781e101f6 0x40419d81a1003e)) (q (w 0x7c07d88ad042e 0x50200fc1e106de 0x91c00f86cb02b2 0x5d411f82768343) (w 0x1874036867502f2 0x1b120bcc2070436 0xc140d0c6cf0342 0xccc0a38b68842f)))))) (q (q (q (q (q (w 0x1ca41e683930656 0x51e01387150e5a 0x1b141e6826700f1 0x86606b86030ff2) (w 0x130410b8147040e 0x7c0d089890d86 0x85e08084d0828f 0xe4c14081310631)) (q (w 0xf5c09786b30666 0x124c05f861b054e 0x1dac18287470982 0x1b0c0a387250ec2) (w 0x4be0d0801f1312 0x4c60d08313048d 0xd1c14a823d09c1 0x11b455687eb02ce))) (q (q (w 0x1dac116863d08ae 0x99e11e8294828f 0x8b431e8b850281 0x1dac4fa81470e8e) (w 0x7c0f082470262 0x6840978127088a 0x4be122806c803f 0x1b42098c0871649)) (q (w 0x14640714147803e 0x1b0a071c36f0356 0x1fe407189890602 0x1af42ce82450c06) (w 0x1a82071c247028e 0xd7c0bb81a1815a 0x1b431480d904da 0x1c9c38b861d0436)))) (q (q (q (w 0x51a0bbc207004e 0x38c0bb8207025e 0x1b3c362801f048e 0x5ec05a86a0803f) (w 0x18742fd80d70e42 0x7c01387150436 0x4be05a869a81c7 0x13ac05886e302f6)) (q (w 0x9c35f82070c3a 0x86c2fd80e3003e 0x38c05880f081c7 0x362071c01f004e) (w 0x81c0a3c06d0162 0x38c00f8027048e 0x38e05886e6803f 0x5de10d85fb09d6))) (q (q (w 0x1aca00fc01f0d9d 0x392136c17b016a 0x4c435b427787b2 0x1af413480ef0a56) (w 0x1ac412380f50b7e 0x4c63628493003e 0x124c36383b50d81 0x1b1400f85410d86)) (q (w 0x1d414441318262 0xa2606681ed0352 0x120c269803101c1 0xa245b240318e3a) (w 0x73401881ab0482 0x5bc3478185014a 0x17b42ee821b0bf6 0x386116866901ea))))) (q (q (q (q (w 0x1ac4083c36f020d 0x22aa0e6c01f0262 0xaf456c81ed001a 0x1ca41ac81ab019a) (w 0x1c54397872d0e66 0x17b410d8629004e 0x3605f861b01ea 0x154c2a080e10d85)) (q (w 0x36006857101c3 0x1d60d480750b55 0x734358800d0d95 0x3600f81310926) (w 0x124c13480ef0231 0x91c35e80f50b7e 0x3600f86b1001a 0x1a3c0c282010061))) (q (q (w 0x1c54390818902de 0x177410d85fb004e 0x384365403181ea 0x15c424980270d7e) (w 0x7c358801f001a 0x38604686d0801b 0x1af40068493048e 0x1afc32586ca8233)) (q (w 0x124c018800d004e 0x1ac400f400d8232 0x13b4075400d801a 0xa7457b8a7d094a) (w 0x14c4574403185da 0x88c3bb887d047a 0x22b44c381010736 0x7b2075c36b0982)))) (q (q (q (w 0x38203ac34d00ea 0x16fc35e81ab01d6 0xdbc00f849301ea 0x1d2070c247001a) (w 0x17c40728035029a 0x1b0c36882450206 0x1af40d582470a82 0x17ec2ee85ed0b7e)) (q (w 0x384093821b01ea 0x1ac4006801f06de 0x8fc0cc400d803e 0x1b401d85eb0482) (w 0x7e0d580f50bda 0x81410080ef0741 0x19a4046801f040e 0x3d411685fb0b7e))) (q (q (w 0x1af435f81ab0622 0x9c00684510926 0x1c543468720806b 0x1d601380350e4a) (w 0xd4123868d0d95 0x80412081b4811b 0x1974347822d040a 0x91c0468779014a)) (q (w 0xd400684510926 0xff203ac0750356 0x9c0c7408d85da 0x11440f0832d0e4a) (w 0x1ad2070c4d9001a 0x167441680d9015a 0x17ec01a80d70592 0x1b3c01380e10622))))))) (q (q (q (q (q (q (w 0x1d2070c24700ea 0x51c39282470626 0x91c01381e10746 0x167436840eb81c2) (w 0x2d413c40d781ae 0x1e0406086e70486 0xc442fd80d704ee 0x340f080e101d6)) (q (w 0x91c03a8035004e 0x1d61a78326806b 0x3061a580b50371 0xd601a88a70019) (w 0x1a3c0c2820104bd 0x14fc01a40d7814a 0x244c5ab400d801a 0x21c23b84b6806b))) (q (q (w 0x1c405580e18106 0x6ec12480c703da 0x3d42f680270d7e 0xdf2075c1ab001a) (w 0xd6447f828107fe 0x3be11686690e5a 0x1dcc3a083310ec9 0x1964314875b0ede)) (q (w 0x3841fb41198436 0x8b4334850906c6 0x34c3b540e18356 0x106c08281828263) (w 0x4c422380e107fe 0x86c2fd81e10232 0x6ac07580ef0ae2 0x416013800d0d7a)))) (q (q (q (w 0x1d940d983a51155 0x18a43ad876f0e82 0x46605f861b0436 0x149c1cf81cf0a71) (w 0x18342a0866f0d86 0xa040f882f9058e 0x1414070838107fe 0x79c07a85ed0a12)) (q (w 0x8b433481ab0462 0x51e41f85530ae2 0x1141b4820105ed 0x984070841b04de) (w 0x154c08c81470eba 0x17ec01380ef020a 0x8b433481ab0436 0x1af40758571001a))) (q (q (w 0x20c043837681c3 0x1c41aa40eb804e 0x340dd80ab0492 0xb7c1ff83fa81df) (w 0x24bc56c81058a12 0x1ccc394873111fe 0x86c314872d0e72 0x8c40f3822d0cd2)) (q (w 0x4c402880ce8233 0x9c26183030da2 0x17b410d867503c2 0x34116866901ea) (w 0x2c4456c40518356 0x14241b1821b0c52 0x6ac1168669088e 0xd6c2908034819f))))) (q (q (q (q (w 0x33c3a48343095e 0x79c32c84470a0a 0x8b433481ab0462 0xd610d85fb030a) (w 0x8044bf81750385 0xeac39f876d03ba 0x86c32c8035003e 0x12201ac55306da)) (q (w 0x5f42d5832f058e 0x16d41c0805b100a 0x12dc10082050b66 0xa2c2848505021e) (w 0x111c12280e50272 0x1d9c3bd81650e86 0x18a42fd8051006a 0x79c05f861b0436))) (q (q (w 0xdb411686690462 0x3d42f680ef0232 0x38401381ab01d6 0xb4a01ac6bd001a) (w 0x1d8c1308623020a 0x3bc08c80350362 0x3d42f6802701d6 0x8c40f3822d0cd2)) (q (w 0x38435e81ab001a 0x12608f8766806b 0x19a420980a306f9 0x6ac01a800d045a) (w 0x19ac08140518d7a 0xd405a86bf0da2 0x1b2c35e8051004e 0x14600686c8806b)))) (q (q (q (w 0x86c2fd82c90d9d 0x1f9c0d685468147 0x544099800f021a 0x11cc1f3820102aa) (w 0x1c840c480cd08de 0xf7c264871f0e2a 0x17ec0f080270e3a 0x18f407a85dd0436)) (q (w 0xd4006822d0cd2 0x17bc26d8af2801f 0x1ccc39888ff0a8a 0x17aa067c1e10e5e) (w 0x10f406685ef0506 0x12b45d040e18356 0x216c0b780a505ba 0x904070876701a6))) (q (q (w 0x14421e823d047e 0x9c00781ab019e 0x177410d865903c2 0x8b431e80f50bda) (w 0xd4006823103ce 0x33c38a400f8ae2 0x18f407a85dd004e 0x3411881e7045a)) (q (w 0xc8c38b40cf806a 0xa8416f83170656 0x16dc497848102aa 0x1c7c3908727019a) (w 0x86c32c871d07be 0x8b431e80f50bba 0xd4006823103ce 0x1dba069c00f019e)))))) (q (q (q (q (q (w 0x33c01a800d0c96 0xdca075c0d3001e 0x3be0d5810b01c2 0x33c00780d301d6) (w 0x3d42ee85ed006a 0x1144464801e801f 0x33e39d8698806b 0x3c35e853f0069)) (q (w 0x5bc17740d3848e 0x784075c21b0bf6 0x187405688e2820b 0x90c08286e30ef2) (w 0x1dba082c1e10466 0x6ac10d85fb01ae 0x161a06bc22d0cd2 0x12b42d5805b070a))) (q (q (w 0x16cc16e80cb005e 0x6143e4815109aa 0x86c32c85fb02de 0x152408580f50bba) (w 0x10f4120823f047a 0xb040c5402f8356 0x35c01786ca80b7 0x15c422881050aa6)) (q (w 0x34c0078027048e 0x1882007c6bd001a 0x2b439986a3067a 0x1b5c10d86590e5a) (w 0x1ce40d580f50b7e 0x1af40138731001e 0x1b5c05880d3001a 0x34c07a85bf004e)))) (q (q (q (w 0x3c35e81ab001a 0x1dbc1d68774805f 0x17c424e814481af 0x35c01381ab0216) (w 0x3435e800f005e 0xbe358800f81a6 0x1aac069c46f02f1 0x50206bc61d02f6)) (q (w 0x2b40c14105801e 0x17ec0f0815901ae 0x9c00786bd0436 0x15c412381050d9e) (w 0x416007898881af 0x1e45cd8b770439 0x414361820d057e 0x18741648137047e))) (q (q (w 0x1ccc3ae87790b22 0x1af40f080d70ece 0x86c33a86290bf6 0x2b434c40d7804e) (w 0x3c45380d6820b 0x41406c40d7805e 0xc0c01d806d02f6 0x35c0f086cb0d7e)) (q (w 0x1b42082c027001a 0x29c36440d781ae 0x3400786cb0aa6 0x91c35e80d7020a) (w 0x3dc069885a81af 0xfc03681770162 0x91c35e8027114e 0x35c0f0800f0ae2))))) (q (q (q (q (w 0x574036402f805e 0xbc01381e10606 0x34e00686bd048e 0x1b4436480a70d95) (w 0x91c01780d30aa6 0x3e006800f0d7a 0xbe3ef82650c39 0x1dac223818101d1)) (q (w 0x28c120802f0ee6 0x17b4123857109b2 0x8c40f3863d01ea 0x1af40d5822d0cd2) (w 0x91c01a800f001a 0x1e4362402f8d7a 0x3b451d84f70656 0x187431481671706))) (q (q (w 0x229c09f800d0436 0x3c01789890d86 0xbe367824703c2 0x91c10380b10285) (w 0x1af4017821b0bf6 0x1b9c46484ea806b 0x17ec35e80350162 0xbe01782470436)) (q (w 0x1c7412880cd0891 0x17ac05683f4806b 0x83c2b881e1006a 0x3d42f6820700da) (w 0xbc30e816b02d2 0x16a01ac09f048e 0x16e2a5808b12ea 0x16c1dc82f514d9)))) (q (q (q (w 0x20c02b85ab005a 0x32c0a68a190456 0x68411f85390bd6 0x3d42f6820f006a) (w 0x1b411e802f0c3a 0x341238207001e 0x4340898370805b 0x16d423a80150806)) (q (w 0x13241ba80590346 0x1f7c38f83df0daa 0x216c06685eb034e 0x3c26c800d03c2) (w 0x3d42f6820700da 0x8c40f3822d0c7a 0x5630e816b02d2 0x11400a826b0569))) (q (q (w 0x9c1038571005a 0x59c007821b0bf6 0x56123802f0c3a 0x81c016c40105c9) (w 0x2b43544035848e 0xbc103820f006a 0x11201ac015048e 0x17ec0138035005a)) (q (w 0x5412382070436 0x2c409740158d9e 0x81c10786bd09d6 0xbc00a821b0bf6) (w 0x90c071402d848e 0x1c9400a82470146 0xbc40c04015805a 0x3d42df84470442)))))))) (q (q (q (q (q (q (q (w 0x6ac11881e70c7a 0xb6102822d0cd2 0x154c2b884d90d8e 0x144134800f002a) (w 0x5435886bd048e 0x6a017c0150a7e 0x1cbc47f810b019a 0x8c40f3863d0e62)) (q (w 0x384364401b845a 0xd607a85ed0bba 0x34013801b0d8e 0x1ac401786bd0ae2) (w 0x5600a853f002a 0x1af435f815d0145 0x1db200dc015004e 0x85c2f8402d805a))) (q (q (w 0x7a016c02d0206 0x86c2fd80e501d2 0xdb4016823103ce 0x136435e81ab048e) (w 0x154c0068015001e 0xd43b2400f8036 0x9c35e86bf01de 0x5407a85ed0bba)) (q (w 0x65a006c00f001a 0x7a40d3824b02d6 0x86c2fd81cb0076 0x6a007c0f50bda) (w 0x3f2006c00d0d62 0x14fc00d40159202 0x14c315400d801a 0xbb415b8af70b5a)))) (q (q (q (w 0x1aec1b789390a9e 0x6e1b781d1001a 0x5c1508297064d 0x14f423784550d3e) (w 0x1c2438585e503d6 0x1c0438687070e22 0x18f410d800d004e 0x6c11881e7045a)) (q (w 0xa8412a8248802f 0x1e3c29e8455018e 0x1d643b082610eb6 0x5c14380770eba) (w 0x5e00d822d0c7a 0x5c0068be10d75 0x6e00686ba802f 0x5e00b801f8a9a))) (q (q (w 0x5c016c5430035 0xbe0dd8b4a802f 0x5e00d80170056 0x6c015c287005d) (w 0x12b45a74017802e 0x251419382df092a 0xd1400b402f8696 0x5a01ac01b0056)) (q (w 0xac01a836f0062 0x153400d8be10036 0x197406840178036 0xc608380168057) (w 0x2f8201ac8171649 0x276a018c01b0062 0x253408582a50656 0x9843ad816f0586))))) (q (q (q (q (w 0x1c6c3ae87610eb2 0x18f401880270e5a 0x24a01dc017045a 0xa8426f83230656) (w 0x42c15281d905be 0x1cc4397873711fe 0xc401387150e66 0x8b431e821b0cb2)) (q (w 0xac3b24051802e 0x86c32c871f0ede 0x1af40a480de8057 0x14e01380b1016a) (w 0x90410580bd0da1 0x19741b4823d047e 0x9c0b7868f014a 0x1af4365821b0cb2))) (q (q (w 0x1dc01d80510062 0x38a02bc0170036 0x1c943bc816f06d2 0x5c01d805100ae) (w 0x542028c01b00ee 0x286a02bc0a501f2 0xdc40f182030caa 0x67c02b87670092)) (q (w 0x89c16d82450482 0xd7417f86bd0216 0x153c361803b057e 0x1fe4018802b00a6) (w 0x3d42df85dd017e 0x20c00b822d0c7a 0x91c00d807b0156 0x67c02b402b80a2)))) (q (q (q (w 0x1de45d6877305b6 0x20c123802b0e4a 0x1774028807b0156 0x6c018801701ea) (w 0x23d2015c01b17c2 0x2f82018c325125a 0x1c7c00d802f07be 0xa945f0402f8056)) (q (w 0x42c2a785ad05be 0x281a01dc75b0eb2 0x2c193854f1506 0x174015803b0696) (w 0x5c00d80350d7a 0xee2ba8308806b 0x2eb4359816d02a5 0x1b0c180871a8093))) (q (q (w 0x2fc3fc87250a9e 0xd7436740518036 0x5741bc40538656 0x20c193827d0046) (w 0x2ac5a380510af6 0x17ec015803500f6 0x6c07a85bf0436 0x8f4270876280b3)) (q (w 0x14c52c82950206 0x1b0c2f9801700b2 0x2d1c028854f0af6 0x14601580350036) (w 0x2f8413d83df0f71 0xb7c38f80bf0ff2 0x1b0c1ae832b064a 0xbc38d87250a9e)))))) (q (q (q (q (q (w 0x14400d823103ce 0xabc3f6402f8056 0x17cc18a8be1010e 0x90c192823103ce) (w 0x3d42df802306f2 0x86c2fd80ab0106 0xc9c15083cd037a 0x1b0c2bd802f00a6)) (q (w 0xd4015807b0a9e 0x5c00d80bf0c4a 0x14c19285f30c6e 0xac2a780510d86) (w 0x1dca02cc0350036 0x14c02c8bad0062 0xac2a786c30be6 0x14411881e7006a))) (q (q (w 0xaa2029c01b002e 0x11c10482410192 0x143c14a810b05b6 0xba43ad86a90076) (w 0xcac1a5834f14b2 0x15ec03d80ab0106 0x1fe401a802b0a9e 0x5c028801b017e)) (q (w 0x4a201dc053005e 0x162426586dd0452 0x21c1bc823d0486 0xc9c47a83ef0046) (w 0x17cc5f0803b064a 0x15ec03d80ab0106 0x86c2fd80350056 0xbc00d80f50b7e)))) (q (q (q (w 0x55c3ad402380a6 0xc2005c00b0ec6 0x2eb43b987610696 0xbc029800b0046) (w 0x20c2f9823103ce 0x5c028807b0156 0xd400d802b0af6 0x1b1a005c02d003e)) (q (w 0x3cc1ee4017854a 0x2c3604023862a 0x1b2c00d854f0766 0xae362801b0a86) (w 0x1ec41b3814f08b1 0x11bc19a828d0cb2 0x1a8c0db831104b2 0x1c54394872f0e6e))) (q (q (w 0xbe361800b004e 0x1b9a018c46f019d 0x1b0201ac26d06d2 0x2c401a86c70062) (w 0x1af418886590056 0x2c00d854f005e 0x1b02015c02b016a 0xac365402f8d5e)) (q (w 0xae00d854d005a 0x9c41228b6d1181 0x4ac5a540318206 0xe345c1801b00de) (w 0x8e459c40358056 0xac5c180dd025a 0x22ec08b88948077 0x1bc0c388170156))))) (q (q (q (q (w 0xe1c1c6803b1706 0xd600d80350056 0x1ddc06281e50155 0x1fbc09183511176) (w 0xac00580dd0982 0x11e16b831a8077 0x2c0c3628055010e 0x6c005854f0d86)) (q (w 0xd400d836f0076 0x1460cf81fc8077 0xc037812d0339 0x14c02e86c480a7) (w 0xec00d802b01ba 0x2cb41098aba80a7 0x1af413a86bf0656 0x2c01580271606))) (q (q (w 0x115202cc01b0a9e 0xd0c4ce81e30ce6 0x91413882a71182 0x1d643b182610eb6) (w 0x1c6c396873d0ec2 0x9c2a786c300b2 0x86c34085fb0036 0x2c12c865f0f62)) (q (w 0xd601a803b00a6 0x14ac01dc209045d 0xb7c53686d309d6 0x15fc579849b05fa) (w 0x1c4c07d85e50e16 0x1a0432f842b0062 0xc4412c85fb0c52 0x1bfc38387030e22)))) (q (q (q (w 0xac00680270e02 0x1b42018c00b06de 0x4240d78bc90002 0x56c242822503e2) (w 0x2ac06c86bd0106 0x1fe4044807b015a 0x3d42df8027091a 0x2c1b7802b024e)) (q (w 0x5a417140018d9e 0x91428c827102d6 0x1cb43b087630206 0xac26c80270e36) (w 0x14e10d86810bf6 0x1aca02cc30f0111 0x7d402c873714ca 0x21c1ff83f905be))) (q (q (w 0x435e827f0966 0x186c3fc85fb00a6 0x124c093848d0436 0x2c1b7802b004e) (w 0x142a000c0350062 0x91c36486bd08ee 0x1ec05680ab0106 0xda2029c6cf0112)) (q (w 0x29b436e80450076 0x9c396871b0ae2 0x28741bf860c8077 0x91418e8503009a) (w 0x1d8c0d285190206 0x126c16f82e10076 0x9843ad8af30216 0x1cb439e87610eb2))))))) (q (q (q (q (q (q (w 0x19d42fd80270e36 0x197c3d8821b0d02 0x2c116866904b2 0x1ab413186e08077) (w 0x1a9413186d8808b 0x88c0ff8050809b 0x1a6c223824309d6 0x42c026804b0d56)) (q (w 0x177410d85fb008a 0x9643d880f50b7e 0x84402440458016 0x12600580270e6e) (w 0x114043854f09cd 0x1403d82470d7a 0x14c02480890006 0x407a85dd0076))) (q (q (w 0x7c01a80310016 0x249200fc0b50003 0x2c01380f10772 0x156422a40318056) (w 0xa9c22385a309d6 0x1b0435e86c70d6e 0xc436186c906c6 0x104c2a6854f01e2)) (q (w 0x2c4123800b004e 0x17ec000802b0036 0x189412c87b10436 0x4c25d4031817e) (w 0x7ec2e7830d081a 0x1b0c17d81730a32 0x1b1c36086990da2 0x82c35e86b70a9e)))) (q (q (q (w 0x1b414a854d0412 0x1a043d8803101b2 0x9c10d82590bf6 0x7c26c800b001a) (w 0xac00d80b1048e 0x10b414a400b8002 0x7c013803101b2 0x400580b1048e)) (q (w 0x6c5f0802d0d9e 0x1c4581831a8003 0x3610f80008017 0x433382ed0295) (w 0xbb41cb836f17c2 0x6c41b840138002 0x200dc75b0eb2 0x96c000401f84a6))) (q (q (w 0xae08e8000804f 0x2016c1bf0001 0x26c0004031813a 0xee04c8000806b) (w 0x2022c2350001 0x8ec0004049846e 0x4600880008097 0x2026c11b0001)) (q (w 0x20ac0004051936e 0x10e021800080a7 0x202cc0a10001 0x354000405b934e) (w 0x1de08a800080df 0x203ccae30001 0x39c000407b88be 0x21e41980008107))))) (q (q (q (q (w 0x2044c1350001 0x191c000406780ce 0x24e28680008117 0x204cc1f90001) (w 0x58c000409b83b6 0x27e0c68000813b 0x2030c0610001 0x287c00040a1824a)) (q (w 0x29e1a080008147 0x205ec5010001 0x24a40004085810a 0x3261d48000818f) (w 0x2065c5c50001 0xdc00040cf9052 0xce0198000806f 0x2068ca230001))) (q (q (w 0xe400040d3952a 0x3560bf80008073 0x206bc1f30001 0x254000404f809e) (w 0x2a60548000812b 0x206cc8430001 0x3400740018172 0x1dc53380c4801b)) (q (w 0xb416c80c8801f 0x2c44140402d81ae 0xac40128bcb003a 0x9652e82e7053e) (w 0x3a00bc0170d91 0x13c19d400f81a2 0x3760278b028173 0x11a06fc07100a5)))) (q (q (q (w 0x13c361803b01ba 0x5c06440478d8a 0x6ec16289670202 0x297416f80130896) (w 0x5e01d80ab003a 0xffc00b82571179 0xec055801d07ee 0x37601d8000802f)) (q (w 0x13c02980930101 0x1a2049c01701ba 0x1c4017c6c3005e 0xc3c9805306c6) (w 0x13c00b80dd0126 0x11c2a186c50076 0x204c4fb829e802f 0x103c15d83f6808f))) (q (q (w 0xb45aa80468127 0x6ec009800f0896 0x702007c0170126 0x1a2009c4e50242) (w 0x8f41b181cb036e 0x6540cf80c70192 0x17b405b83d901be 0x5c35d80f50c0a)) (q (w 0x112c007804f0d86 0x601d80b90002 0x20c139807b086d 0x23f419388bd05a2) (w 0x1dc04580ff100e 0x2ac35880b7003a 0x3e00080170162 0x1ac402780590121)))))) (q (q (q (q (q (w 0xec06e800f0002 0xc3c59d80d68003 0x5e025800f8002 0x36404381f70339) (w 0x4187800f002e 0x26c06240018076 0x714004400f8982 0xd401880010022)) (q (w 0x13c03b80948023 0x13c00080950022 0x7a2000c001114e 0xb2c00a40119216) (w 0x19d416482a3050a 0x2eba00ac2070bf6 0x5e06180d503aa 0x54a016c0cd0551))) (q (q (w 0x19a018c259101a 0x146400a40358bae 0x11e0cd83b0802b 0x15a013c02703ad) (w 0x114080800900c2 0x364000868f047a 0x13e0268028808b 0xc00281c100dd)) (q (w 0x1662d7800880af 0x1640038ab900dd 0xec00080570002 0x102c51840578732) (w 0xffc034c603106a 0x22c080819301b6 0x18403280d3047a 0x2ac000816f12ce)))) (q (q (q (w 0x14fc00486cb0d7e 0x1a406d406f8142 0xffc365816f07ce 0x124160823d0116) (w 0x1e44c381c10536 0xff435f81011332 0x245c0378005017a 0x14fc45583990002)) (q (w 0x1be11e80a680d3 0x9e455802700ad 0x9e013803b00d1 0x15e05e81010081) (w 0x1f2013c543004d 0x22405e81c10186 0x1de0508ab280d3 0x403ccab90111))) (q (q (w 0x1afc037868e80f7 0xbcc41a406f8d96 0x1a3c0a883c3049e 0x177405f87f90c36) (w 0x2b435f86cb01ea 0x2f455781010d86 0x124c050806f0012 0x9e29f80270002)) (q (w 0x1f600485410b5d 0x139a041c00100de 0x20c0018005155e 0x57c0254027804e) (w 0x14fc0208101017a 0x20e00080270292 0x20c002814900ad 0xec000853f004e))))) (q (q (q (q (w 0x13e435b40278a86 0x58202bc6d10d96 0x2405e80a1009a 0x14fc01380010a82) (w 0x28fa026c00100de 0x13a42b7406f8692 0xd8404281ff05aa 0x1bc05d819110d2)) (q (w 0x15a037c1c70002 0x20d202bc0f50c0a 0x52443882a9004a 0x22f40378057015a) (w 0x8405e86bf0202 0x23a4055801d0032 0x429f804d000a 0x662a1803b004e))) (q (q (w 0x1b2a012c0a10011 0x9e00086bf01d6 0x1362bd80198032 0x177411e80390089) (w 0x13400080f50d1e 0x6418786cb0032 0x16ec1fe40198076 0xe605e8009007a)) (q (w 0x1b0436380471631 0x1c4017831b073a 0x17b405f86250d86 0x1b14116863d01ea) (w 0x1f42a0853f0156 0x1ac06340458002 0x1afc0e5808b047a 0x3d40f8860507fe)))) (q (q (q (w 0x1143d28b03007e 0x1aea01cc6c50072 0xbc36086c70336 0x18f407a85ed0d86) (w 0x14fc00082d7045a 0xb34397402f8a82 0x1b0c00580aa808b 0x1ad459681de8017)) (q (w 0x2a023c1d30e92 0x1b140178039155e 0x150c2a6805c8017 0x1b14005830f0016) (w 0xbe13380a68017 0x2aa01ccb250015 0x1afa026c0750782 0x1342a0803f00e6))) (q (q (w 0x6600580190002 0x40dd89670111 0x1c0318088809b 0xe400c80010102) (w 0x1403440198156 0xe400c800300af 0xf404c40198002 0x1fc45d854d0b5a)) (q (w 0xc3c05580190016 0x1da005c03b0032 0x11c3b14019811e 0xe4147833e8073) (w 0x8f458880a305be 0x2cc55c804914d6 0x6458180a90142 0x14fc000808f004a))))))))) (q (q (q (q (q (q (w 0xd4c051403d8016 0x12c5358291060e 0xf40598ab90092 0x2c04780250142) (w 0x2cc02a8170807b 0x23c3618037015e 0x15ba023c0010016 0xe441ca8489042a)) (q (w 0x7c04580c5084e 0xdac055806100ca 0x11c19d80af00a2 0x6401e803706de) (w 0x7e005808f004a 0x23c00b81c1019d 0xf6059800a802f 0x2bc080827f0035))) (q (q (w 0x5c05f87f90086 0x7c01e80010016 0x2cc1db40178a96 0xcc02d80130202) (w 0x1b12009c08f0002 0x2fc3fc80af04fe 0x5c00980b30016 0x1e94005801f0a96)) (q (w 0x10c02780088027 0x2c00f80130002 0x26000801f013e 0x4e1b58353118d) (w 0x1b1200bcaaf0011 0xff416f80390616 0x5c200dc49f0d6e 0x127c00d853f063e)))) (q (q (q (w 0x6e04786c3006e 0x4c0b381110061 0x40401b83fd0946 0x1405780bd0036) (w 0x24059808f002e 0x14034800b0002 0x23c00080090006 0x2a004c03b0016)) (q (w 0x14a009caaf0032 0x240098aaf009a 0x11941b740138076 0x231c14c84e309fa) (w 0x24009803705da 0x16ba004c00b015e 0x403c8017811e 0x15c00580130012))) (q (q (w 0x23c0008009002e 0x2601d80130016 0x22005c54f00ed 0xbc5c94013816a) (w 0x404250837b0062 0x4c55c804b087e 0x9453580a30116 0x2c04b80090002)) (q (w 0x2e005809712ee 0x292a009c0990155 0x19c2538035098a 0x1afa00bc0d10096) (w 0xfc06086cb014a 0x1afa00cc0090002 0x640118149005e 0x6600480b50002))))) (q (q (q (q (w 0x1a7c35a80150d65 0xbc052820f02d6 0x114429f803f0d7e 0xb439740158436) (w 0xdea00dc6bb005e 0x6c00086150dd6 0x541b780170202 0x2405a80010032)) (q (w 0x24058800b004a 0x9742d483ec802b 0xc2005c00b002a 0x1ad200ac3651726) (w 0x5e107806d0952 0x6602c805f0011 0x2c00c800700f5 0x32c0148012800f))) (q (q (w 0x1afa009c0090002 0x10b40f74017802e 0x1afc05886d10d6e 0x1c02f80b50026) (w 0x1e00080090016 0x10b4020400b955e 0x1c045c980448027 0x14fc05a80010026)) (q (w 0x1405e81010012 0x1c002808d000e 0xc00080690016 0x52009c007000a) (w 0x59c00a40198292 0xcec43980c516b6 0x2c00c84c10826 0x2f401581010026)))) (q (q (q (w 0x2400380b5000a 0xfc00b40158002 0x2d400080b1002a 0x72200ac0130012) (w 0x128c19d846b08da 0xca4195834b0c2a 0x23a40558021117a 0x2400080bd002a)) (q (w 0x4c0058007000a 0x14001800100d2 0xe003830f000e 0xec00180b70011) (w 0x1605286ca8007 0x2622003c0030d61 0xc45340098006 0x934066800c8017))) (q (q (w 0x3603686d10d8e 0x3c43080b50279 0x4260813b027e 0x1c013400f8006) (w 0x2740cf80108027 0x3d42f68001027e 0xc5f080128023 0x1b0c10c86ce8027)) (q (w 0xfc4c4800f0982 0xc5f0800b000e 0xfc00080050d7e 0x1afc0018be1000e) (w 0x160018be10d76 0x4c036823d0021 0xc5f08007007e 0x1aec00580050d7e)))))) (q (q (w 0x2002c00317c2 0x2c003803f001a 0x1435f800317c2 0x60018be10d76) (w 0xdc05780b300a9 0x7405540038002 0xffc045803b0006 0x2458186c503e2)) (w 0x80b7000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h55 h59 h61 h71 h76 h79 h80 h95 h109 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2545478 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1395,Z2341,Z3617⟩,⟨(R Z562 u76 76),Z1606,Z2678,Z3873⟩,⟨Z1023,(R u34 Z1917 34),Z2932,Z4035⟩,⟨Z1211,(R u34 Z2125 34),Z3222,Z4167⟩⟩,⟨⟨(R u65 Z129 65),Z1452,Z2371,Z3719⟩,⟨Z681,Z1746,Z2736,Z3902⟩,⟨Z1064,(R (R Z2005 u111 111) u119 119),Z2972,Z4061⟩,⟨Z1236,Z2175,(R u63 Z3270 63),Z1236⟩⟩,⟨⟨(R Z296 u66 66),Z1502,(R u80 Z2479 80),Z3794⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),Z2781,(R (R Z3928 u12 12) u76 76)⟩,⟨(R u82 Z1109 82),Z2040,(R u127 (R u123 Z3050 123) 127),Z4109⟩,⟨(R Z1285 u81 81),(R u123 Z2216 123),Z3341,(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z443 65),Z1536,(R u123 Z2629 123),Z3831⟩,⟨Z962,Z1855,(R Z2880 u55 55),Z3956⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2063,(R Z3096 u59 59),Z4139⟩,⟨Z1341,Z2266,Z3559,Z1341⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1407,Z2345,Z3632⟩,⟨Z650,(R Z1630 u16 16),Z2691,Z3879⟩,⟨Z1037,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61),Z4044⟩,⟨Z1215,(R u98 Z2145 98),(R (R Z3226 u125 125) u128 128),Z1215⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R Z1472 u61 61),(R u63 Z2388 63),Z3758⟩,⟨(R u80 (R u79 Z751 79) 80),Z1765,(R (R Z2750 u119 119) u125 125),Z3909⟩,⟨(R Z1071 u81 81),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2992,Z4067⟩,⟨Z1247,Z2188,(R u63 Z3274 63),Z1247⟩⟩,⟨⟨Z307,Z1510,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3803⟩,⟨Z924,(R u34 Z1811 34),Z2788,(R (R Z3935 u12 12) u76 76)⟩,⟨(R u82 Z1121 82),Z2044,(R u127 (R u123 Z3057 123) 127),Z4113⟩,⟨(R u18 Z1290 18),Z2226,Z3493,(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z450 65),Z1541,(R u123 Z2640 123),Z3837⟩,⟨(R u18 Z971 18),Z1881,Z2897,Z3960⟩,⟨Z1184,Z2080,(R u123 Z3105 123),Z4155⟩,⟨(R Z1363 u59 59),(R Z2274 u76 76),Z3575,(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1427,(R u109 Z2357 109),Z3641⟩,⟨(R u79 Z656 79),(R u80 Z1646 80),(R Z2699 u114 114),Z3883⟩,⟨(R Z1046 u17 17),(R u98 Z1948 98),(R u123 Z2952 123),Z4048⟩,⟨Z1223,(R u98 Z2154 98),(R u63 Z3236 63),Z1223⟩⟩,⟨⟨(R u1 Z206 1),Z1490,Z2436,Z3762⟩,⟨(R u80 (R u79 Z807 79) 80),Z1779,Z2756,Z3915⟩,⟨(R u18 Z1077 18),Z2019,Z3004,Z4074⟩,⟨(R Z1256 u17 17),(R Z2196 u59 59),Z3325,(R Z1256 u17 17)⟩⟩,⟨⟨Z363,Z1525,Z2594,Z3810⟩,⟨(R Z938 u17 17),(R u98 Z1828 98),Z2799,(R (R Z3939 u12 12) u76 76)⟩,⟨(R Z1151 u55 55),Z2051,(R u123 Z3068 123),Z4120⟩,⟨(R u82 Z1316 82),Z2235,Z3517,(R u82 Z1316 82)⟩⟩,⟨⟨Z512,Z1551,Z2653,Z3849⟩,⟨(R u18 Z983 18),Z1894,(R (R Z2906 u119 119) u128 128),Z4023⟩,⟨Z1192,(R u109 Z2096 109),Z3177,Z4159⟩,⟨(R u123 Z1371 123),(R u109 Z2320 109),Z3591,(R u123 Z1371 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1443 u76 76),(R u109 Z2363 109),Z3683⟩,⟨(R u109 (R u79 Z660 79) 109),(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),(R (R Z3895 u12 12) u76 76)⟩,⟨Z1053,(R Z1979 u55 55),Z2966,Z4054⟩,⟨Z1229,Z2170,(R u63 Z3266 63),Z1229⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1497 u95 95) u125 125),(R Z2460 u16 16),Z3784⟩,⟨(R u80 Z817 80),(R Z1793 u97 97),Z2768,(R (R Z3922 u12 12) u76 76)⟩,⟨(R u18 Z1089 18),Z2028,(R Z3016 u114 114),Z4078⟩,⟨Z1268,Z2205,Z3333,Z1268⟩⟩,⟨⟨(R u1 Z420 1),Z1532,(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨Z950,(R u98 Z1839 98),Z2859,Z3949⟩,⟨Z1156,Z2059,Z3091,Z4135⟩,⟨(R u82 Z1329 82),Z2254,Z3540,(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 Z551 79),(R u63 Z1562 63),Z2664,Z3860⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),(R Z2911 u128 128),Z4031⟩,⟨Z1200,(R u109 Z2109 109),(R Z3200 u61 61),Z4163⟩,⟨(R u123 Z1383 123),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3613,(R u123 Z1383 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1398,Z2342,Z3618⟩,⟨Z618,Z1617,Z2679,Z3874⟩,⟨Z1025,(R u34 Z1922 34),(R (R Z2933 u59 59) u61 61),Z4038⟩,⟨Z1212,(R u34 Z2128 34),Z3223,Z1212⟩⟩,⟨⟨(R u65 Z130 65),(R Z1469 u61 61),Z2374,Z3721⟩,⟨(R u80 Z700 80),Z1752,Z2745,Z3903⟩,⟨Z1065,(R (R Z2006 u71 71) u111 111),(R Z2989 u50 50),Z4062⟩,⟨Z1239,Z2177,(R u63 Z3271 63),Z1239⟩⟩,⟨⟨(R Z298 u66 66),Z1503,(R (R Z2482 u111 111) u128 128),Z3799⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),Z2782,(R (R Z3929 u12 12) u76 76)⟩,⟨(R u82 Z1113 82),Z2041,(R u127 (R u123 Z3051 123) 127),Z4110⟩,⟨(R Z1286 u81 81),(R Z2218 u111 111),Z3488,(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z446 65),Z1538,Z2630,Z3832⟩,⟨(R Z965 u81 81),Z1868,(R Z2881 u55 55),Z3957⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2064,(R u123 Z3099 123),Z4140⟩,⟨Z1343,(R Z2271 u76 76),Z3561,Z1343⟩⟩⟩,⟨⟨⟨Z88,Z1412,Z2348,Z3633⟩,⟨(R u109 Z651 109),(R Z1631 u16 16),Z2692,Z3880⟩,⟨Z1038,(R u98 Z1938 98),(R u123 Z2940 123),Z4045⟩,⟨Z1216,(R u98 Z2148 98),(R (R Z3227 u125 125) u128 128),Z1216⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R Z1473 u61 61),(R u63 Z2390 63),Z3759⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R Z1768 u33 33),(R (R Z2752 u119 119) u125 125),Z3912⟩,⟨(R Z1072 u81 81),Z2011,Z2997,Z4068⟩,⟨Z1248,(R Z2191 u59 59),Z3317,Z1248⟩⟩,⟨⟨Z310,Z1513,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3805⟩,⟨Z934,(R u34 Z1813 34),Z2793,(R (R Z3936 u12 12) u76 76)⟩,⟨Z1129,Z2045,(R u127 (R u123 Z3061 123) 127),Z4115⟩,⟨(R u18 Z1293 18),Z2228,Z3495,(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z452 65),Z1545,(R Z2643 u119 119),Z3841⟩,⟨(R u18 Z972 18),(R u109 Z1886 109),Z2898,Z4017⟩,⟨Z1187,(R (R Z2086 u33 33) u45 45),(R u123 Z3106 123),Z4156⟩,⟨(R Z1364 u59 59),(R u109 Z2307 109),Z3577,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1433,(R u109 Z2358 109),Z3644⟩,⟨(R u109 (R u79 Z657 79) 109),(R u80 Z1649 80),Z2700,Z3884⟩,⟨(R Z1048 u17 17),(R u98 Z1950 98),(R u123 Z2953 123),Z4049⟩,⟨Z1224,(R u98 Z2157 98),(R u63 Z3246 63),Z1224⟩⟩,⟨⟨(R u1 Z207 1),(R Z1494 u95 95),(R Z2457 u16 16),Z3763⟩,⟨(R u80 (R u79 Z811 79) 80),Z1781,Z2757,Z3916⟩,⟨(R u18 Z1081 18),Z2020,Z3010,Z4075⟩,⟨(R Z1260 u17 17),Z2198,Z3327,(R Z1260 u17 17)⟩⟩,⟨⟨(R u80 Z399 80),Z1527,Z2598,Z3813⟩,⟨(R Z940 u17 17),(R u98 Z1836 98),(R Z2802 u114 114),Z3944⟩,⟨(R Z1153 u55 55),Z2053,Z3071,Z4121⟩,⟨(R u82 Z1319 82),Z2240,Z3521,(R u82 Z1319 82)⟩⟩,⟨⟨Z528,Z1552,Z2654,Z3854⟩,⟨(R u18 Z985 18),(R u109 Z1898 109),(R (R Z2907 u119 119) u128 128),Z4025⟩,⟨Z1196,(R u109 Z2097 109),Z3194,Z4160⟩,⟨(R u123 Z1376 123),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3594,(R u123 Z1376 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1444 u76 76),(R u109 Z2365 109),Z3686⟩,⟨(R u109 Z663 109),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3896⟩,⟨Z1057,(R Z1982 u55 55),Z2968,Z4056⟩,⟨Z1231,Z2171,(R u63 Z3267 63),Z1231⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1499 u95 95) u125 125),(R Z2461 u16 16),Z3786⟩,⟨(R u80 (R Z829 u76 76) 80),(R Z1796 u97 97),(R Z2776 u50 50),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u18 Z1094 18),Z2029,(R Z3017 u114 114),Z4103⟩,⟨Z1273,(R u123 Z2210 123),Z3335,Z1273⟩⟩,⟨⟨(R u1 Z424 1),Z1533,(R (R Z2620 u55 55) u59 59),Z3828⟩,⟨Z951,(R u98 Z1840 98),Z2872,Z3950⟩,⟨(R (R Z1176 u71 71) u95 95),Z2060,(R Z3092 u59 59),Z4136⟩,⟨(R u82 Z1331 82),Z2255,Z3542,(R u82 Z1331 82)⟩⟩,⟨⟨(R u79 Z555 79),(R u63 Z1566 63),(R Z2670 u50 50),Z3861⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),Z2912,Z4032⟩,⟨Z1202,(R Z2114 u97 97),(R Z3201 u61 61),Z4164⟩,⟨(R u123 Z1387 123),(R (R u109 Z2327 109) u125 125),Z3614,(R u123 Z1387 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1399,Z2343,Z3619⟩,⟨(R u79 Z647 79),Z1628,Z2680,Z3875⟩,⟨Z1027,(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61),Z4039⟩,⟨Z1213,(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128),Z1213⟩⟩,⟨⟨(R Z139 u71 71),(R Z1470 u61 61),Z2375,Z3722⟩,⟨(R u80 Z713 80),Z1754,(R (R Z2747 u119 119) u125 125),Z3906⟩,⟨Z1069,(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z2990 u50 50),Z4063⟩,⟨Z1242,Z2179,(R u63 Z3272 63),Z1242⟩⟩,⟨⟨(R Z299 u66 66),Z1504,Z2488,Z3800⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1802 34),Z2783,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u82 Z1115 82),Z2042,(R u127 (R u123 Z3055 123) 127),Z4111⟩,⟨(R Z1287 u81 81),Z2223,Z3489,(R Z1287 u81 81)⟩⟩,⟨⟨(R u65 Z447 65),Z1539,(R u123 Z2634 123),Z3833⟩,⟨(R Z966 u81 81),(R (R Z1877 u33 33) u45 45),(R Z2883 u55 55),Z3958⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2067,(R u123 Z3100 123),Z4153⟩,⟨Z1344,(R Z2272 u76 76),Z3572,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1421,Z2349,Z3635⟩,⟨Z652,Z1643,(R Z2695 u114 114),Z3881⟩,⟨Z1039,(R u98 Z1942 98),(R u123 Z2941 123),Z4046⟩,⟨Z1217,(R u98 Z2151 98),(R Z3229 u128 128),Z1217⟩⟩,⟨⟨Z194,Z1478,(R u63 Z2399 63),Z3760⟩,⟨(R u80 (R u79 Z805 79) 80),Z1777,Z2753,Z3913⟩,⟨(R Z1074 u81 81),Z2013,Z2998,Z4070⟩,⟨Z1251,(R Z2193 u59 59),Z3318,Z1251⟩⟩,⟨⟨Z316,Z1515,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3806⟩,⟨Z935,(R u98 Z1826 98),Z2794,(R (R Z3937 u12 12) u76 76)⟩,⟨Z1130,Z2046,(R u127 (R u123 Z3062 123) 127),Z4118⟩,⟨(R u18 Z1299 18),Z2229,Z3496,(R u18 Z1299 18)⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z1546,Z2647,Z3847⟩,⟨(R u18 Z974 18),(R u109 Z1892 109),Z2901,Z4018⟩,⟨Z1190,(R u109 Z2091 109),Z3111,Z4157⟩,⟨(R Z1366 u59 59),(R u109 Z2309 109),Z3579,(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1438,(R u109 Z2359 109),Z3661⟩,⟨(R u79 Z658 79),(R (R Z1654 u95 95) u128 128),(R (R Z2721 u55 55) u61 61),Z3885⟩,⟨Z1051,Z1958,(R Z2963 u125 125),Z4050⟩,⟨Z1226,(R u98 Z2160 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1226⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1495 u95 95) u125 125),(R Z2458 u16 16),Z3764⟩,⟨(R u80 (R u79 Z812 79) 80),Z1790,Z2762,Z3917⟩,⟨(R u18 Z1083 18),Z2021,(R Z3013 u114 114),Z4076⟩,⟨Z1262,(R u123 Z2199 123),Z3328,Z1262⟩⟩,⟨⟨(R Z402 u71 71),Z1528,(R (R Z2615 u55 55) u59 59),Z3816⟩,⟨Z948,(R u98 Z1837 98),(R Z2804 u114 114),Z3945⟩,⟨(R Z1154 u55 55),Z2054,Z3085,Z4122⟩,⟨(R u82 Z1323 82),Z2250,Z3536,(R u82 Z1323 82)⟩⟩,⟨⟨Z532,(R u63 Z1557 63),Z2655,Z3858⟩,⟨(R u82 Z997 82),(R Z1901 u97 97),(R (R Z2909 u119 119) u128 128),Z4028⟩,⟨Z1197,(R u109 Z2102 109),(R Z3198 u61 61),Z4161⟩,⟨(R u123 Z1377 123),(R (R u109 Z2324 109) u111 111),Z3596,(R u123 Z1377 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1445 u76 76),Z2367,Z3697⟩,⟨(R u109 Z664 109),(R u98 Z1739 98),Z2732,Z3900⟩,⟨Z1058,(R Z1983 u55 55),Z2969,Z4059⟩,⟨Z1234,Z2172,(R u63 Z3268 63),Z1234⟩⟩,⟨⟨(R u65 Z239 65),Z1500,(R u80 Z2474 80),Z3787⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1798 u97 97),(R Z2778 u50 50),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u82 Z1103 82),Z2031,(R u127 (R u123 Z3045 123) 127),Z4105⟩,⟨Z1274,Z2211,Z3337,Z1274⟩⟩,⟨⟨(R u1 Z426 1),Z1534,(R u123 Z2622 123),Z3829⟩,⟨Z960,Z1850,Z2875,Z3952⟩,⟨(R (R Z1177 u95 95) u119 119),Z2061,(R Z3093 u59 59),Z4137⟩,⟨(R u82 Z1332 82),Z2257,Z3543,(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z556 79),(R u63 Z1568 63),(R Z2671 u50 50),Z3866⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),Z2920,Z4033⟩,⟨Z1205,Z2117,Z3220,Z4165⟩,⟨(R Z1388 u95 95),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3615,(R Z1388 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1401,Z2344,Z3620⟩,⟨(R u109 (R u79 Z648 79) 109),(R Z1629 u16 16),Z2690,Z3876⟩,⟨Z1032,(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61),Z4041⟩,⟨Z1214,(R u34 Z2134 34),(R (R Z3225 u125 125) u128 128),Z1214⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R Z1471 u61 61),Z2381,Z3756⟩,⟨Z722,Z1763,(R (R Z2748 u119 119) u125 125),Z3907⟩,⟨(R Z1070 u81 81),(R (R (R Z2009 u71 71) u111 111) u119 119),(R Z2991 u50 50),Z4064⟩,⟨Z1245,Z2183,(R u63 Z3273 63),Z1245⟩⟩,⟨⟨Z303,Z1507,Z2499,Z3801⟩,⟨Z917,(R u34 Z1810 34),Z2787,(R (R Z3934 u12 12) u76 76)⟩,⟨(R u82 Z1120 82),Z2043,(R u127 (R u123 Z3056 123) 127),Z4112⟩,⟨Z1288,Z2224,Z3491,Z1288⟩⟩,⟨⟨(R u65 Z449 65),Z1540,(R u123 Z2635 123),Z3835⟩,⟨(R Z967 u81 81),(R u109 Z1880 109),(R Z2884 u55 55),Z3959⟩,⟨Z1182,Z2074,(R u123 Z3101 123),Z4154⟩,⟨Z1355,(R Z2273 u76 76),Z3574,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1425,(R u109 Z2356 109),Z3639⟩,⟨(R u109 Z654 109),(R u80 Z1644 80),(R Z2697 u114 114),Z3882⟩,⟨Z1043,(R u98 Z1943 98),(R u123 Z2942 123),Z4047⟩,⟨Z1218,(R u98 Z2152 98),(R u63 Z3235 63),Z1218⟩⟩,⟨⟨(R u1 Z205 1),Z1481,Z2435,Z3761⟩,⟨(R u80 (R u79 Z806 79) 80),Z1778,Z2755,Z3914⟩,⟨(R Z1075 u81 81),Z2016,Z3003,Z4073⟩,⟨Z1254,(R Z2195 u59 59),Z3324,Z1254⟩⟩,⟨⟨Z319,Z1516,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3809⟩,⟨Z936,(R u98 Z1827 98),Z2795,(R (R Z3938 u12 12) u76 76)⟩,⟨Z1135,Z2047,(R u127 (R u123 Z3063 123) 127),Z4119⟩,⟨(R u18 Z1303 18),Z2231,Z3498,(R u18 Z1303 18)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z1547,Z2652,Z3848⟩,⟨(R u18 Z981 18),(R u109 Z1893 109),Z2904,Z4019⟩,⟨Z1191,Z2093,(R Z3123 u128 128),Z4158⟩,⟨(R Z1367 u59 59),(R u109 Z2311 109),Z3589,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1442,(R u109 Z2361 109),Z3680⟩,⟨(R u109 (R u79 Z659 79) 109),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2722 u55 55) u61 61),Z3886⟩,⟨Z1052,Z1971,Z2965,Z4053⟩,⟨Z1227,Z2166,(R u63 Z3265 63),Z1227⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1496 u95 95) u125 125),(R Z2459 u16 16),Z3765⟩,⟨(R u80 (R u79 Z813 79) 80),Z1791,Z2767,(R (R Z3918 u12 12) u76 76)⟩,⟨(R u18 Z1087 18),Z2025,(R Z3015 u114 114),Z4077⟩,⟨Z1264,(R u123 Z2204 123),Z3331,Z1264⟩⟩,⟨⟨(R u1 Z417 1),Z1530,(R (R Z2616 u55 55) u59 59),Z3817⟩,⟨Z949,(R u98 Z1838 98),(R Z2805 u114 114),Z3946⟩,⟨(R Z1155 u55 55),Z2056,Z3087,Z4123⟩,⟨(R u82 Z1325 82),Z2252,Z3538,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z550 79),(R u63 Z1560 63),Z2656,Z3859⟩,⟨(R u82 Z998 82),Z1905,(R (R Z2910 u119 119) u128 128),Z4030⟩,⟨Z1199,(R u109 Z2103 109),(R Z3199 u61 61),Z4162⟩,⟨Z1381,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3602,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1447,Z2369,Z3716⟩,⟨Z671,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2733,Z3901⟩,⟨Z1063,Z1985,Z2971,Z4060⟩,⟨Z1235,Z2174,(R u63 Z3269 63),Z1235⟩⟩,⟨⟨(R Z244 u71 71),Z1501,(R u80 Z2476 80),Z3789⟩,⟨(R u82 Z906 82),Z1799,(R Z2779 u50 50),(R (R Z3925 u12 12) u76 76)⟩,⟨(R u82 Z1107 82),Z2039,(R u127 (R u123 Z3049 123) 127),Z4108⟩,⟨Z1280,(R u123 Z2212 123),Z3339,Z1280⟩⟩,⟨⟨(R u65 Z434 65),Z1535,(R u123 Z2628 123),Z3830⟩,⟨Z961,Z1852,Z2878,Z3955⟩,⟨(R (R Z1178 u71 71) u119 119),Z2062,(R Z3094 u59 59),Z4138⟩,⟨Z1337,Z2261,Z3546,Z1337⟩⟩,⟨⟨(R u79 Z557 79),(R u63 Z1571 63),(R Z2673 u50 50),Z3868⟩,⟨(R u82 Z1011 82),(R u34 Z1916 34),Z2921,Z4034⟩,⟨Z1210,(R u34 Z2122 34),Z3221,Z4166⟩,⟨Z1394,Z2329,Z3616,Z1394⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
