import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s1872410 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 129207784521898) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 10773348927599370633250) (lf 3408225) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 8120639541) (lf 1491118) (lf 8120639541) (lf 8120639541)) (lf 133055538430163)) (node (node (lf 11745353871) (lf 2007157) (lf 11745353871) (lf 11745353871)) (node (lf 12416524455) (lf 3482023) (lf 12416524455) (lf 12416524455)) (node (lf 103366643826842) (lf 14631256154) (lf 103366643826842) (lf 103366643826842)) (lf 16711884953)) (node (node (lf 50029725442067) (lf 2072801) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685025453) (lf 3473789) (lf 12685025453) (lf 12685025453)) (lf 1745101) (lf 1843297)) (node (node (lf 1318945) (lf 3309867) (lf 1318945) (lf 1318945)) (node (lf 1482805) (lf 1294371) (lf 1482805) (lf 1482805)) (lf 15906480331) (lf 1892455))) (node (node (node (lf 1269903) (lf 8389501005) (lf 1269903) (lf 1269903)) (node (lf 1482925) (lf 3514795) (lf 1482925) (lf 1482925)) (node (lf 11511308765289616048152) (lf 15033811040) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 14832836821)) (node (node (lf 114910844690577) (lf 2039929) (lf 114910844690577) (lf 114910844690577)) (node (lf 15637815465) (lf 3391859) (lf 15637815465) (lf 15637815465)) (node (lf 8389107741) (lf 15436562534) (lf 8389107741) (lf 8389107741)) (lf 1558296054712582170)) (node (node (lf 12550660251) (lf 3293443) (lf 12550660251) (lf 12550660251)) (node (lf 96768768688294) (lf 10604380176) (lf 96768768688294) (lf 96768768688294)) (lf 126457663258823) (lf 15101272225)) (node (node (lf 53328528777233) (lf 3522881) (lf 53328528777233) (lf 53328528777233)) (node (lf 16443154611) (lf 1294403) (lf 16443154611) (lf 16443154611)) (lf 1504246261309030414) (lf 127008828350631))) (node (node (node (lf 1663131) (lf 202317388120112) (lf 1663131) (lf 1663131)) (node (lf 1368103) (lf 3457383) (lf 1368103) (lf 1368103)) (node (lf 136901614297257) (lf 16241770610) (lf 136901614297257) (lf 136901614297257)) (lf 14497136790)) (node (node (lf 100615985504407) (lf 16712114409) (lf 100615985504407) (lf 100615985504407)) (node (lf 129204361732267) (lf 3424633) (lf 129204361732267) (lf 129204361732267)) (node (lf 139100906021037) (lf 16912957564) (lf 139100906021037) (lf 139100906021037)) (lf 1810525)) (node (node (lf 85837127663781805736280084) (lf 3547567) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1450033) (lf 11678187544) (lf 1450033) (lf 1450033)) (lf 14564335817) (lf 128658297356515)) (node (node (lf 88521357631641) (lf 3359055) (lf 88521357631641) (lf 88521357631641)) (node (lf 101717107957927) (lf 1294437) (lf 101717107957927) (lf 101717107957927)) (lf 1712209) (lf 8121032807))) (node (node (node (lf 10671497359) (lf 1666395641519816754) (lf 10671497359) (lf 10671497359)) (node (lf 127005875314855) (lf 3375473) (lf 127005875314855) (lf 127005875314855)) (node (lf 103916399648923) (lf 1876150) (lf 103916399648923) (lf 103916399648923)) (lf 14564368537)) (node (node (lf 101715631349911) (lf 1711436585663037500) (lf 101715631349911) (lf 101715631349911)) (node (lf 15772016811) (lf 3375485) (lf 15772016811) (lf 15772016811)) (lf 1441184869865881632) (lf 68725987057693)) (node (node (lf 87971601793174) (lf 3178789) (lf 87971601793174) (lf 87971601793174)) (node (lf 97318323159184) (lf 12483526684) (lf 97318323159184) (lf 97318323159184)) (lf 58829979639883) (lf 1876195)) (node (node (lf 123705863954577) (lf 3359067) (lf 123705863954577) (lf 123705863954577)) (node (lf 101167352037526) (lf 16241639538) (lf 101167352037526) (lf 101167352037526)) (lf 6510223433) (lf 1630362445917470794)))) (node (node (node (node (lf 4765048839) (lf 1941613) (lf 4765048839) (lf 4765048839)) (node (lf 1417385) (lf 3440993) (lf 1417385) (lf 1417385)) (node (lf 3825541145) (lf 1523886) (lf 3825541145) (lf 3825541145)) (lf 1744981)) (node (node (lf 13892837519) (lf 68727597867123) (lf 13892837519) (lf 13892837519)) (node (lf 11342766217) (lf 3506545) (lf 11342766217) (lf 11342766217)) (node (lf 103366643761306) (lf 15033909344) (lf 103366643761306) (lf 103366643761306)) (lf 1794139)) (node (node (lf 10671595675) (lf 2040033) (lf 10671595675) (lf 10671595675)) (node (lf 15906250925) (lf 3506557) (lf 15906250925) (lf 15906250925)) (lf 125358554317000) (lf 1585320401323098144)) (node (node (lf 2214830105) (lf 3211577) (lf 2214830105) (lf 2214830105)) (node (lf 7852204085) (lf 1425566) (lf 7852204085) (lf 7852204085)) (lf 15906611405) (lf 1612345848116297798))) (node (node (node (lf 1400975) (lf 8389500973) (lf 1400975) (lf 1400975)) (node (lf 1876141) (lf 3539297) (lf 1876141) (lf 1876141)) (node (lf 101717107974297) (lf 1876142) (lf 101717107974297) (lf 101717107974297)) (lf 14832803989)) (node (node (lf 7674638247921714299016) (lf 1693419988130267192) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12416524425) (lf 3424627) (lf 12416524425) (lf 12416524425)) (node (lf 103916399665309) (lf 15704997994) (lf 103916399665309) (lf 103916399665309)) (lf 120960977617050)) (node (node (lf 14698143899) (lf 3326211) (lf 14698143899) (lf 14698143899)) (node (lf 96768768688270) (lf 11678122000) (lf 96768768688270) (lf 96768768688270)) (lf 14027399367) (lf 15101206689)) (node (node (lf 53328528744465) (lf 3547567) (lf 53328528744465) (lf 53328528744465)) (node (lf 12685090997) (lf 13825720398) (lf 12685090997) (lf 12685090997)) (lf 1504245711217672206) (lf 127558852821158))) (node (node (node (lf 1663147) (lf 202317387923504) (lf 1663147) (lf 1663147)) (node (lf 1324080283297005574) (lf 3359083) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 136901614297241) (lf 16644423800) (lf 136901614297241) (lf 136901614297241)) (lf 14094483606)) (node (node (lf 12282175639) (lf 1121530463204868280) (lf 12282175639) (lf 12282175639)) (node (lf 12550774955) (lf 3449251) (lf 12550774955) (lf 12550774955)) (node (lf 139100906021021) (lf 123159932829786) (lf 139100906021021) (lf 139100906021021)) (lf 68725987057755)) (node (node (lf 121508719763613) (lf 3383707) (lf 121508719763613) (lf 121508719763613)) (node (lf 401425) (lf 12483493912) (lf 401425) (lf 401425)) (lf 15638077641) (lf 133056343867619)) (node (node (lf 123705863954589) (lf 3440975) (lf 123705863954589) (lf 123705863954589)) (node (lf 100617327796375) (lf 1876126) (lf 100617327796375) (lf 100617327796375)) (lf 6510223439) (lf 7047274569))) (node (node (node (lf 11745239183) (lf 134156727894226) (lf 11745239183) (lf 11745239183)) (node (lf 127005875364007) (lf 3408241) (lf 127005875364007) (lf 127005875364007)) (node (lf 102816351084699) (lf 16241836146) (lf 102816351084699) (lf 102816351084699)) (lf 16711950553)) (node (node (lf 119309428072601) (lf 1711436585662906428) (lf 119309428072601) (lf 119309428072601)) (node (lf 15772115115) (lf 3391869) (lf 15772115115) (lf 15772115115)) (lf 11953940565911115726914) (lf 139103322218715)) (node (node (lf 87971601793166) (lf 3195173) (lf 87971601793166) (lf 87971601793166)) (node (lf 1466419) (lf 119857237147676) (lf 1466419) (lf 1466419)) (lf 15772377291) (lf 1908965)) (node (node (lf 1008894837687255184) (lf 3473755) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 100617260679318) (lf 16644292728) (lf 100617260679318) (lf 100617260679318)) (lf 6510223377) (lf 1630362445917470762)))) (node (node (node (node (lf 109962438312073) (lf 8389501035) (lf 109962438312073) (lf 109962438312073)) (node (lf 1482921) (lf 3473761) (lf 1482921) (lf 1482921)) (node (lf 8120639529) (lf 13825851470) (lf 8120639529) (lf 8120639529)) (lf 7852433491)) (node (node (lf 13892968591) (lf 68727329169461) (lf 13892968591) (lf 13892968591)) (node (lf 15637749927) (lf 3539313) (lf 15637749927) (lf 15637749927)) (node (lf 102816283967642) (lf 1523813) (lf 102816283967642) (lf 102816283967642)) (lf 1558296054712647754)) (node (node (lf 12550643867) (lf 16913465568) (lf 12550643867) (lf 12550643867)) (node (lf 15906349229) (lf 3539325) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 1585320401323032608)) (node (node (lf 53328528777241) (lf 3350935) (lf 53328528777241) (lf 53328528777241)) (node (lf 12416622771) (lf 1491102) (lf 12416622771) (lf 12416622771)) (lf 1695823) (lf 1612345848116297766))) (node (node (node (lf 1663119) (lf 1135037413527748780) (lf 1663119) (lf 1663119)) (node (lf 1876149) (lf 3359079) (lf 1876149) (lf 1876149)) (node (lf 136901614297269) (lf 15436464230) (lf 136901614297269) (lf 136901614297269)) (lf 14564352151)) (node (node (lf 15944596496403) (lf 1693419988130136120) (lf 15944596496403) (lf 15944596496403)) (node (lf 163830185680930) (lf 3473779) (lf 163830185680930) (lf 163830185680930)) (node (lf 139100906021045) (lf 16241868914) (lf 139100906021045) (lf 139100906021045)) (lf 120960977551514)) (node (node (lf 120409073901723) (lf 3449251) (lf 120409073901723) (lf 120409073901723)) (node (lf 96768768655502) (lf 12483428368) (lf 96768768655502) (lf 96768768655502)) (lf 14564270279) (lf 1859683)) (node (node (lf 6509830169) (lf 3293509) (lf 6509830169) (lf 6509830169)) (node (lf 12685058197) (lf 14631026778) (lf 12685058197) (lf 12685058197)) (lf 114363102478478) (lf 127558852591782))) (node (node (node (lf 1171471) (lf 202317119488048) (lf 1171471) (lf 1171471)) (node (lf 100617059377319) (lf 3441003) (lf 100617059377319) (lf 100617059377319)) (node (lf 833265998702641304) (lf 16912859260) (lf 833265998702641304) (lf 833265998702641304)) (lf 1777753)) (node (node (lf 12282224791) (lf 2072701) (lf 12282224791) (lf 12282224791)) (node (lf 12550791339) (lf 3187075) (lf 12550791339) (lf 12550791339)) (node (lf 1135011022027194524) (lf 138553095848026) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 53332555816989)) (node (node (lf 121508719730837) (lf 3490077) (lf 121508719730837) (lf 121508719730837)) (node (lf 97318524526737) (lf 10604478492) (lf 97318524526737) (lf 97318524526737)) (lf 8560262142083443769480) (lf 133056612303075)) (node (node (lf 88521357598865) (lf 3457359) (lf 88521357598865) (lf 88521357598865)) (node (lf 101167352135846) (lf 15436333158) (lf 101167352135846) (lf 101167352135846)) (lf 53331750412305) (lf 7047274537))) (node (node (node (lf 96217938927759) (lf 134156727894194) (lf 96217938927759) (lf 96217938927759)) (node (lf 126455515512999) (lf 3441009) (lf 126455515512999) (lf 126455515512999)) (node (lf 846779546229620890) (lf 1523779) (lf 846779546229620890) (lf 846779546229620890)) (lf 15101272217)) (node (node (lf 7969822186296669536392) (lf 1711436585126035516) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1417261) (lf 3416479) (lf 1417261) (lf 1417261)) (lf 1679561) (lf 139103053766869)) (node (node (lf 87971601760398) (lf 3309861) (lf 87971601760398) (lf 87971601760398)) (node (lf 102816619602099) (lf 123155772080156) (lf 102816619602099) (lf 102816619602099)) (lf 6241755211) (lf 1941733)) (node (node (lf 319523) (lf 3318163) (lf 319523) (lf 319523)) (node (lf 1515577) (lf 16912728188) (lf 1515577) (lf 1515577)) (lf 1728595) (lf 129758144512170)))) (node (node (node (node (lf 1269901) (lf 7315742765) (lf 1269901) (lf 1269901)) (node (lf 1876137) (lf 3490145) (lf 1876137) (lf 1876137)) (node (lf 8120639513) (lf 14631157850) (lf 8120639513) (lf 8120639513)) (lf 14564368595)) (node (node (lf 113811198828687) (lf 9298262528114529304756) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416589993) (lf 3359091) (lf 12416589993) (lf 12416589993)) (node (lf 1548349) (lf 1876154) (lf 1548349) (lf 1548349)) (lf 1558296054712647706)) (node (node (lf 120409073885339) (lf 3162371) (lf 120409073885339) (lf 120409073885339)) (node (lf 792729753094504590) (lf 3383707) (lf 792729753094504590) (lf 792729753094504590)) (lf 56630151012359) (lf 1585320401054597152)) (node (node (lf 2214830097) (lf 3506497) (lf 2214830097) (lf 2214830097)) (node (lf 12685058227) (lf 1523870) (lf 12685058227) (lf 12685058227)) (lf 1504246261309063182) (lf 1612345848116068390))) (node (node (node (lf 1400987) (lf 202317388120144) (lf 1400987) (lf 1400987)) (node (lf 125356406571176) (lf 3408231) (lf 125356406571176) (lf 125356406571176)) (node (lf 101717107875993) (lf 15704899690) (lf 101717107875993) (lf 101717107875993)) (lf 14497235094)) (node (node (lf 116560313417877) (lf 1693419987324829752) (lf 116560313417877) (lf 116560313417877)) (node (lf 102816082665643) (lf 3375481) (lf 102816082665643) (lf 102816082665643)) (node (lf 103916399599773) (lf 16644522104) (lf 103916399599773) (lf 103916399599773)) (lf 120410617757850)) (node (node (lf 14698373275) (lf 3482023) (lf 14698373275) (lf 14698373275)) (node (lf 96218677297294) (lf 10604445720) (lf 96218677297294) (lf 96218677297294)) (lf 13490512009) (lf 63229100089443)) (node (node (lf 6509830161) (lf 3342661) (lf 6509830161) (lf 6509830161)) (node (lf 16443220149) (lf 15033679968) (lf 16443220149) (lf 16443220149)) (lf 114363102445710) (lf 1908841))) (node (node (node (lf 43431850270727) (lf 1990771) (lf 43431850270727) (lf 43431850270727)) (node (lf 127005338443943) (lf 3457387) (lf 127005338443943) (lf 127005338443943)) (node (lf 1116994424494424216) (lf 1523894) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 66526963769369)) (node (node (lf 1253401) (lf 1711436585663037532) (lf 1253401) (lf 1253401)) (node (lf 129205167055019) (lf 3219847) (lf 129205167055019) (lf 129205167055019)) (node (lf 466993) (lf 138553498501216) (lf 466993) (lf 466993)) (lf 68725718605853)) (node (node (lf 88521357615247) (lf 3522845) (lf 88521357615247) (lf 88521357615247)) (node (lf 97318524493969) (lf 11678220316) (lf 97318524493969) (lf 97318524493969)) (lf 1663051) (lf 893029)) (node (node (lf 123705863954585) (lf 3490127) (lf 123705863954585) (lf 123705863954585)) (node (lf 101167352135830) (lf 15704768618) (lf 101167352135830) (lf 101167352135830)) (lf 5436465169) (lf 1049465172316979368))) (node (node (node (lf 113810124972175) (lf 134156727763122) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879653543) (lf 3457393) (lf 11879653543) (lf 11879653543)) (node (lf 103366643826858) (lf 13825949774) (lf 103366643826858) (lf 103366643826858)) (lf 14564270233)) (node (node (lf 1269787) (lf 2072825) (lf 1269787) (lf 1269787)) (node (lf 12684992683) (lf 3441021) (lf 12684992683) (lf 12684992683)) (lf 1745097) (lf 139103053766861)) (node (node (lf 87421510402190) (lf 3211559) (lf 87421510402190) (lf 87421510402190)) (node (lf 133603213631667) (lf 138548935098396) (lf 133603213631667) (lf 133603213631667)) (lf 14832738507) (lf 2007269)) (node (node (lf 352291) (lf 3375457) (lf 352291) (lf 352291)) (node (lf 3825639449) (lf 1523747) (lf 3825639449) (lf 3825639449)) (lf 16309248211) (lf 129758144315562)))))
set_option maxRecDepth 65536 in
private def p1872410 : Prog := (q (q (q (q (q (q (q (q (w 0xa3219cc0d30595 0x944134428d858e 0xac4159829c84a3 0xa760cf814284d3) (w 0x71c15882b30505 0xcee14682ae8507 0x204136827d04b9 0x93c148433d8276)) (q (w 0xcfe16382988523 0x47a1a0c0b7019d 0xd402f434381be 0x52c0a88190868b) (w 0x7ae04d81ea82a3 0xd1e15d82bd0501 0xa1a1a4c0210601 0xa8413a434b8512))) (q (q (w 0x9de144827684eb 0x9fc1a6c2c704f1 0xd461a682b8869f 0x50a0ccc1990539) (w 0xaf415d41bf837e 0x98c15b825a853b 0x9c02f42638102 0x2d401280ce8577)) (q (w 0x3c400480ce86a7 0xd560578123023e 0xd5e090800f023d 0xd6601180210609) (w 0x1241adc02100bd 0x94c138816886bb 0xd8605b81fe86bf 0x9c21afc35f04fd)))) (q (q (q (w 0xd9613f8363858e 0x3b40c58055005d 0x15604d81ec805f 0xb9a076c09b019d) (w 0x7c40f3418b86a6 0x426131810886a7 0x98e17c81cf05ed 0x86e0ec81df0435)) (q (w 0xcca127c24f053d 0xa7e16e8337036e 0xb7605f80c503fd 0xaaa149c2c70525) (w 0xb1c15342ab8566 0xafa159c299054f 0x936158823b049a 0x412c82b5048d))) (q (q (w 0x88c17d42478102 0x86415382ae84b3 0xaa415e828e855f 0x96612c82fc851f) (w 0x74a14dc29d0535 0x4410041d383b2 0x9c619f82708553 0x6fa158c17b0429)) (q (w 0xa8414b41bd837a 0x2fc06080ca837f 0xa86102823c852f 0x5b215ac2050425) (w 0x6240a142bd8012 0x5b6013816c8287 0x8f20afc15f0355 0x3ea0c4c2530572))))) (q (q (q (q (w 0x7640e8425381be 0xafe0bd81c683a3 0x6ba163c2890545 0x7a40e9415f82be) (w 0x6260c48278835f 0x120f4c20503f1 0x47a002c0ab029e 0x8ba055c0e901de)) (q (w 0x3a60f881970506 0xaf2077c2410269 0xd3c0e141f98022 0x1d402e4279834e) (w 0xa1e16382868507 0x5e60f98179041d 0x6d418a813305ad 0x9bc09d420f8366))) (q (q (w 0xaf601a82e284df 0xc02163c02300bd 0x5240c842bd857a 0x78e0f881e28667) (w 0x71209dc26d0275 0x172136c16706ca 0x5140b443378012 0x77e0ef8226867f)) (q (w 0x8320edc1db03ed 0x1f404941dd83ba 0x1fe03f80ac80fb 0x2049c2490001) (w 0x96c04040018496 0x20612e8080815b 0x95a0fbc28904a9 0xadc056420d84d6)))) (q (q (q (w 0x24e13e8092815b 0x209dc27d0275 0x7640ea400184ca 0x6a61a881a883ab) (w 0x766109829b0471 0x5a2113c2ab04e5 0x59a00bc017028e 0x5aa0a3c219044e)) (q (w 0x934116416784ea 0x88c0db812902d7 0x82c104833c844f 0x1ce03982e2845b) (w 0x6b2124c30b011d 0x56c0d6424b801a 0x37c07a424d809e 0x95e138821284ab))) (q (q (w 0x8f212dc1730389 0x5419f425d868e 0x712132c05f0322 0xd2c0e3426b850e) (w 0x5ec03481c4838f 0x9c6143821280d3 0xb1a139c2230475 0x61c0c04275806a)) (q (w 0xa26143821484fb 0x70a15bc17b057e 0xafa0e1c1b904ba 0x5aa12ec17b04e2) (w 0x12418b416b8446 0x39c04f808e8447 0x49406780cb052e 0xc0418b80b50246)))))) (q (q (q (q (q (w 0x27e1a482230632 0x23a111c0bb0249 0x6d413c42718632 0xafe04f82e484f3) (w 0x79a0b7c02702dd 0x41c0f8822f0676 0x25e04b80c883cf 0x4d2147c28f0431)) (q (w 0x9f40c840e781ce 0xb1e024805a84fb 0x64c0c7814d0291 0x4e00980ce8633) (w 0x3e219dc0210689 0x58c0ee433d8136 0x9f613e819282c7 0x77219fc1db0465))) (q (q (w 0xb40284347818a 0x584100402d8082 0x5dc10a404183fa 0x46e08d82a880a3) (w 0x1040fe83470245 0xc9c047411b8236 0x80600480ca82c3 0x48a1a3c0490245)) (q (w 0xbcc04780af0402 0x3c41008124869f 0xd3c04780bf0192 0xb9c087810b05c6) (w 0xb9a05fc2f305ca 0xb8c172835186aa 0xd96179808e86ab 0x2fc1b280c106a9)))) (q (q (q (w 0x2fe172810f0216 0x6a60ac81a90541 0x9b2115c2af0455 0x51a157c17502b2) (w 0x7f40ff81cd02ae 0x9fc1b18264828f 0x3ac08f41cd838a 0x29c05080c884cb)) (q (w 0x9ae0da826a86ab 0xc1a1b3c35b017d 0xda60d881b5035a 0xc240ba800d039a) (w 0x1dc01d82d70596 0x164030807100ea 0xd9c05f8023060a 0x2fa011c0bf00be))) (q (q (w 0xd2402d403b813e 0x2fc01180310072 0xe607282648047 0x16e05380a1018d) (w 0x27e0d981b505bd 0x1720bac0490645 0x9ac19041b380ee 0x10c025821505b2)) (q (w 0xb340f8817b00de 0x47c0e6c32f0652 0x3c404d81b302ea 0x33c14b80d101aa) (w 0xc408980230196 0x2fc01080bf0076 0x6ce02483028227 0x44e05f80230226))))) (q (q (q (q (w 0x42c087804902c1 0x2fc01d80230226 0x582011c023001e 0xac19780d5021a) (w 0x70413c807b032e 0xb6401182d300c2 0x22406c82008057 0x5d403c8243022e)) (q (w 0x140a4814b0056 0x3c01f80230322 0x2402e80070086 0x26c18c817d0142) (w 0x12c19080350606 0x9e40e48174800b 0xb641908005032a 0x10c01f831902fa))) (q (q (w 0x2402e80610096 0x16181809b006a 0x80401481cb00f5 0x8c181800503f2) (w 0x2402e8043001e 0x33c1814005806a 0xcec004800f000a 0x1e0bd80e8800b)) (q (w 0x1a002c0050605 0xc34184800780d6 0xae18982d10596 0xee19181b505b1) (w 0x472002c005062d 0x16c08a80e501d6 0x5140b3827a80b7 0xd24163406b834a)))) (q (q (q (w 0x36605a8004817f 0x124010834500b5 0x16e011800501b2 0x1407880490249) (w 0x1ea06cc05b0602 0x444124812f0486 0x5aa085c3010046 0xc441848197041e)) (q (w 0xc4c1688315060e 0x4cc093802301fa 0x3ba087c02300f6 0x45c041810f00e6) (w 0x39412980190216 0x1408c805f00b2 0xc0401a802301f6 0x20c077410b80b6))) (q (q (w 0x3940398243022e 0x1ce180802301f6 0x1cc03d80530495 0x17c00c80590216) (w 0x8c01a80fb0232 0x1ce02d8301000a 0x48a072c0490689 0x1cc1a340ef809a)) (q (w 0x392039c00501b2 0x2c02f40d98016 0x36403940fb806a 0x16002805b0602) (w 0x27c16d81b90669 0x1ce101836080b7 0xbda02dc05b053d 0x81417b407380e6))))))) (q (q (q (q (q (q (w 0x2fe05f82e4813f 0x36605a801b0195 0x1ce15a80730425 0x30c0418089069d) (w 0x3041004089818a 0x37c061c11f024a 0x4c415082fc8217 0x364164410f824e)) (q (w 0x322088c0d305c6 0xbba005c0cd0016 0x2aa089c2c900de 0x75c1164115816e) (w 0x46600280f6822f 0x8020a4c1a905ed 0xc402c400f801e 0x1f612f807c8297))) (q (q (w 0x7720b3c033059d 0xcf20b5c1fd0082 0x81412e4175806a 0x6d601980f68353) (w 0x8420e4c0dd011d 0x73c0f882190566 0xbac0bb814683af 0xa820a3c2c905f2)) (q (w 0x83e140829d0252 0x25406c80d506c9 0x36607b80f901ba 0x1a416482e30066) (w 0x8c17382e5041e 0x4f408a833e80d3 0x77409a80950136 0x8d40ff82dd05c6)))) (q (q (q (w 0x6d4172411585ca 0x66209ac2cf0046 0x3e40c781af0082 0x46a020c0330326) (w 0x6040c38191035e 0x68c019804101f2 0x37c11a80bb05e6 0x8c03482f7026a)) (q (w 0x8e17282e7059e 0x48c16e816303fd 0xbb4027815b049a 0xbdc11a80bb0046) (w 0xbbc17382cf00d2 0xce1af825a8047 0x106150829b0569 0x494091812f0391))) (q (q (w 0x4ac06e811c80d3 0xb8c05a82e68237 0xb9c01c834e823b 0x71414382b4825f) (w 0x34406a82c902f6 0x9440888138826b 0x4bc093810f058a 0xb9c01c8365026a)) (q (w 0xbdc08e835501fa 0x9b207ec2e305de 0x5401282eb02e6 0x55c08581d301da) (w 0xd94044836103fa 0x3f405b803906aa 0xb8c17782e705ca 0x74c00680ec8073))))) (q (q (q (q (w 0x2241b081fd0216 0x912044c2e7016e 0x4410f818d022a 0x49404d812b03a6) (w 0x2ac07a80f7023e 0x5ac17983650392 0xb9c05b82e50112 0xca07ec23505c6)) (q (w 0xb24175814502f6 0x35c00a802503da 0x32406781d30152 0x5ac07e809504aa) (w 0xb9411a80b70112 0xe417182ef05ce 0x72408680f48067 0x48a01cc2f306ca))) (q (q (w 0x30405780cf0012 0xb8c05780c905ce 0x5340a140b785ce 0x47a07ec18f0326) (w 0x86411c80db024e 0xa5414982ab0572 0x492085c1cf03f6 0xb8c05782e70012)) (q (w 0xa5c06480f105ce 0x3ac1b280af0182 0xb8a057c2e305ce 0x47a060c0af06a2) (w 0x72417182e7016a 0xb9c17980af0182 0x2d60988364815f 0x29c050811d0191)))) (q (q (q (w 0x28617280af05c6 0x6c1518113038d 0x344006817300e6 0x62c175800b019e) (w 0x90c17182ef05ce 0x2e0ca823f05fa 0x1ce06f80dd03bd 0x194019809f0385)) (q (w 0x11416a805b0046 0xd5c0928127009e 0xbbc11f82fd05ce 0xbdc06981a88047) (w 0x36404482c90226 0xbbc01180f30392 0x2c17180950336 0xb9405082e705e6))) (q (q (w 0x2e0ca823f05fa 0x792011c0450235 0x37c17c8263051e 0x57409d403381b6) (w 0xae40bc81e9046e 0xa9c130824f037e 0x42c10c807f055a 0x60c0f582f504c6)) (q (w 0x37c03982f903aa 0x90c06182ef01b6 0xb9c17882e90462 0x22417b8205017a) (w 0x16e11f82fd05ca 0x26c061803305e9 0x8cc05b81ef0122 0x22400582e700b6)))))) (q (q (q (q (q (w 0xac2019c2e50142 0xa34164829901a6 0x3cc13181e501b2 0x30c17782f501be) (w 0x90c0f780910136 0xcc1108233016e 0xb9405082e70112 0x52417540338016)) (q (w 0x6e40ee82ed03fe 0xfc027801103f2 0xbbc093813d02a6 0x90c1ab81db024a) (w 0x8fc17e80a10466 0x8c16a82f30392 0x2ac17382e506ca 0xcc1b280390136))) (q (q (w 0x8e00582e505ce 0x7740ec8147013d 0x5dc0918141024e 0xb24004822103be) (w 0x2a406b82eb0466 0x32400a802501a2 0x2c11f82fd019e 0x36c17382550106)) (q (w 0xb9404a80a101ea 0x2e1718023010a 0x8e17e812d0169 0x622019c04505cd) (w 0x5f41b081a70406 0xe610e821f03a2 0xb3c08380630271 0x9cc16281b504a2)))) (q (q (q (w 0x344055803905f2 0x6dc061820106ca 0xfc093800b05f6 0xbb4008803305aa) (w 0x2541738125009e 0xb9407a82e30136 0xb8c04a80230142 0xb9405082e701ea)) (q (w 0x31c00d82c88023 0x59a011c0d101a6 0xa941288139020e 0x6c164806700a2) (w 0x62c1758023019e 0x7c4172809505aa 0x3e400582fb05ea 0xce17280950142))) (q (q (w 0xd840b4820304ad 0x340ea814502ee 0xbac0f580550592 0x9406880a901ae) (w 0xcc0768097002a 0x4c40e482e505ce 0x37c09382f30266 0xce173801105ca)) (q (w 0x80c10281ff05ed 0x6c164817703b2 0x941758023001a 0xcc12c82fd024e) (w 0x4400580df05f2 0x75a011c2e705ca 0xbd406882f7040a 0x8c07680c70682))))) (q (q (q (q (w 0x96417e80db05f6 0x4406f82f90066 0x8e00582e705ca 0xab414881f103c9) (w 0xbd404482630432 0x24404a809b0392 0xbcc01982590046 0xbe406d800b05f6)) (q (w 0xb9c172801101be 0x7c417d401185c6 0x4408f40238016 0xaa4091402585ce) (w 0x1f2019c01105ce 0x78c1038003015a 0x41414881d703ca 0x8ac15681370202))) (q (q (w 0xcc17b82630432 0x74c011802501b6 0xbec17882e103c2 0x441a182f90016) (w 0x3b2001c2e705ca 0xb8c011c2e50012 0x4400182f50246 0xa64158400385ce)) (q (w 0x79406c828d0592 0xbbc067809101e6 0x80406882410012 0x74c0f8803304c6) (w 0x284171802305ea 0x96408f812305f6 0x2c1a182f90006 0x47417382e50022)))) (q (q (q (w 0x3e404c81c88007 0x4b4090400b81ee 0x8e01a805c8023 0x5fc0af80fd0355) (w 0xce05c80ca804b 0x1a201cc0d300a1 0x3540654045808a 0x1560818080809f)) (q (w 0x16e06b80950199 0x18e0b9828904b5 0x4604781c90021 0x7f2032c0a30139) (w 0x65c1974067818a 0x1c166407385a6 0xc82003c32f0652 0x1c169403b8076))) (q (q (w 0x12c10d8024800f 0xcdc02c402582fe 0xd408c4059806a 0x15e02b80e480fb) (w 0xb6203fc1f1056d 0xc8a042c321036e 0x1fe19482cd00fe 0xca044c02101c9)) (q (w 0x41c015401b8036 0xb4a015c2d10382 0x8402e403380da 0xa0a010c0610062) (w 0x34c03f408f803a 0x7c072407f859a 0xac0748173060a 0xb8c168806d020e)))))))) (q (q (q (q (q (q (w 0xadc165401f861a 0x1240a5402b8672 0xaa036c2e300ea 0x7c03682cb00de) (w 0xb5a00fc30d03e2 0x1c419c806306d2 0xd64004800d00c2 0xb44072805900da)) (q (w 0xc340f8801f032e 0x37c03e400985c6 0x48c0988010803f 0x1b604480028057) (w 0x24400940098012 0x5bc0b6814503ce 0x740b88173063e 0xb4c083800701d2))) (q (q (w 0x1fa003c0030652 0x7040038031011e 0x1e00480030606 0x23c16680d30399) (w 0xc03980310676 0x1c01080328027 0x2418180030026 0xac0598010800f)) (q (w 0x4600383128013 0x44003808905f5 0xcca003c007065e 0xc640c0813f030e) (w 0x5340a7803c8023 0x8601a80108027 0x17a015c0fb01dd 0xc601a804b0496)))) (q (q (q (w 0x102019c107044d 0x2fa01ec12901a6 0x164173404180b2 0x5dc01e405f862e) (w 0x6440be806a807b 0x11c034406b831e 0x15607f8054808f 0x88a034c185022d)) (q (w 0x1340d6406f8092 0x260248008809b 0x13a038c0d30425 0x72c011404f8162) (w 0x1ce19e80068047 0xa03ac0bb068d 0x6cc001407f806a 0x23c13a8300811f))) (q (q (w 0xaea047c003060a 0x8a04ac03503f2 0xc15f8095004e 0x1fc15f4023811e) (w 0x63c0d0807280ff 0x9fc1a681a702fa 0xec03d8171038a 0x12c02181f90642)) (q (w 0xaec01f8323000a 0xd74013805d00c2 0x23c00182bf00fe 0xa40fc40238046) (w 0xd415d805d001e 0x23c00180270046 0x22418f400f857e 0xc04782bf001e))))) (q (q (q (q (w 0xaa011c2af001f 0x8a400340278092 0xb4c083832e800f 0xb6409483308053) (w 0x1600280028057 0xc4a01dc17700e1 0xce16b82d10066 0x7e181801f0621)) (q (w 0x7c01fc00502e9 0x722024c003057e 0x1bc03a80bb00ce 0xca02ec30b0132) (w 0xc240ca819b033a 0x3c0ac802300d6 0x10403082d7036e 0xc3a011c3030006))) (q (q (w 0x64165802300ba 0xd407c80e5002a 0xc01f8303000a 0x6bc13e40158092) (w 0x68c002803501f2 0x12410b80150006 0x2cc0224015857e 0x1401a800b0106)) (q (w 0xc01f830b0606 0xa00ac2bf002a 0xc18b833b0086 0xce04482be8047) (w 0xafa011c0030046 0x90c014404180da 0x1e412d83228087 0xf416182cd0696)))) (q (q (q (w 0xb64001800f0542 0x10401581a3010a 0x1160308023046a 0x7d410580ff048d) (w 0xec01680170272 0xb4c0bb80d300a2 0xc8c03c8077059a 0xd8c127834b04b6)) (q (w 0xb041618251041a 0xc00782c50572 0x18418e832505fe 0x9bc11280808077) (w 0x4e2024c1f303ea 0xe4152825100aa 0x3c04980010092 0x9dc016801701a6))) (q (q (w 0x6007817703ee 0x413380430271 0x1dc16682d301a6 0xc9417f800300f2) (w 0x82c1048061063a 0x601d823b047a 0x7c40fa80e30211 0x34c02880370272)) (q (w 0xbfc00782cd00f6 0x69200bc061064a 0x55c0f981f500d2 0x2e406881ff00c6) (w 0x16c0b080e10036 0x93c00b801d009e 0x9fc1428251069a 0x4191825b0516)))))) (q (q (q (q (w 0x8f411d82030416 0xca4001800f0076 0xc7417f8317002a 0xac0d1808505b2) (w 0xcac0308023046a 0xcba000c041008a 0x402c4007800e 0x60018041062e)) (q (w 0x3c0b281a30021 0x415e4017842e 0xc0200ac015002e 0xc00a8017803e) (w 0x59401040018002 0x5c10b8301001e 0xc44044831a802b 0xcc200bc32d0006))) (q (q (w 0x9400b401b8002 0x4610b8010802f 0x618a8001060d 0xc0200dc01b0641) (w 0x224193401d8066 0x21c13882490006 0x6f400fc08b011a 0x2e00f800a8043)) (q (w 0x22011c01f008d 0xd400b4009803e 0x7e01f8002802f 0x7c411782690071) (w 0x96007832f0052 0xd4008804b06b5 0xc5c001800f02ca 0x1407c40118606)))) (q (q (q (w 0xa618b8003006a 0xc00b823f0035 0xc8c00383170022 0x5141a94007862e) (w 0xa6401a828d0322 0x7c40128039032a 0x3c19780290122 0x1e416680770652)) (q (w 0xc5c003800300be 0xc5c00f80070486 0xf418740078606 0x31416b81b103fe) (w 0x9c011804d0596 0x418a800d0032 0x2cc02b8009068a 0x164019800b0106))) (q (q (w 0x1c001800f006a 0x54400981548003 0x6ec010807b033e 0x294017805301ce) (w 0x27401880270106 0x1941a280150032 0x1f401980f900ae 0x1c001803500b2)) (w 0x1c00e80050002 0x6 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872410 : (runProg 5 (evenMask 217) (s1872410,get4 s1872410 0) p1872410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h69 h95 h96 h107 h123 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z2752 u119 119) u125 125),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u18 (R Z900 u2 2) 18),Z3759,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1407 32),(R (R Z4017 u23 23) u27 27),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R (R Z2115 u73 73) u97 97)⟩,⟨⟨(R u69 Z340 69),Z2965,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R u82 Z998 82),Z3830,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z4055 u29 29),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u107 Z2259 107)⟩,⟨⟨Z625,(R u128 (R u127 Z3293 127) 128),Z625,Z625⟩,⟨(R u82 Z1113 82),Z3877,(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R u98 Z1739 98),Z2435⟩,⟨⟨Z777,Z3524,Z777,Z777⟩,⟨Z1288,(R Z3961 u15 15),Z1288,Z1288⟩,(R u98 Z1937 98),Z2594⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u56 Z2767 56),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u82 Z910 82),Z3763,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1418 u27 27),(R Z4025 u23 23),(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R u98 Z2154 98)⟩,⟨⟨Z399,Z3071,Z399,Z399⟩,⟨(R u82 Z1009 82),Z3835,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u32 Z1516 32),(R Z4059 u29 29),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨(R u69 Z658 69),Z3325,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z3897 u15 15),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,(R (R Z1795 u67 67) u97 97),(R u128 Z2480 128)⟩,⟨⟨Z792,Z3619,Z792,Z792⟩,⟨(R u82 Z1323 82),(R Z3967 u15 15),(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R (R Z1983 u47 47) u55 55),Z2636⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨Z917,Z3789,Z917,Z917⟩,⟨Z1429,(R Z4031 u23 23),Z1429,Z1429⟩,(R (R (R u107 Z2221 107) u111 111) u123 123)⟩,⟨⟨Z544,(R u128 Z3108 128),Z544,Z544⟩,⟨Z1053,Z3860,Z1053,Z1053⟩,⟨Z1535,(R Z4064 u29 29),Z1535,Z1535⟩,Z2329⟩,⟨⟨Z694,Z3339,Z694,Z694⟩,⟨Z1182,(R Z3922 u23 23),Z1182,Z1182⟩,(R u98 Z1836 98),(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z804,Z3680,Z804,Z804⟩,⟨Z1369,(R Z3973 u15 15),Z1369,Z1369⟩,Z2011,(R u56 Z2652 56)⟩⟩,⟨⟨⟨(R u69 Z328 69),(R (R Z2934 u59 59) u61 61),(R u69 Z328 69),(R u69 Z328 69)⟩,⟨Z952,Z3826,Z952,Z952⟩,⟨Z1479,(R Z4043 u27 27),Z1479,Z1479⟩,(R u107 Z2253 107)⟩,⟨⟨Z597,(R (R Z3199 u61 61) u64 64),Z597,Z597⟩,⟨(R u69 Z1065 69),Z3873,(R u69 Z1065 69),(R u69 Z1065 69)⟩,(R (R u32 Z1632 32) u64 64),Z2345⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z3488,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z3945 u29 29),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z1866,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z812,Z3733,Z812,Z812⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z3978 u15 15),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u56 Z2028 56),(R (R Z2721 u55 55) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z2753,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z906 82),Z3760,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u32 Z1411 32),(R (R Z4018 u23 23) u29 29),(R u32 Z1411 32),(R u32 Z1411 32)⟩,Z2117⟩,⟨⟨(R u69 Z341 69),Z2966,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u82 Z999 82),Z3831,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z4056 u29 29),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2276⟩,⟨⟨(R u69 Z646 69),(R u128 (R u127 Z3296 127) 128),(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R u82 Z1115 82),Z3878,(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2458 u47 47) u64 64)⟩,⟨⟨(R u32 Z789 32),Z3582,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u18 Z1303 18),(R (R Z3963 u15 15) u23 23),(R u18 Z1303 18),(R u18 Z1303 18)⟩,(R u98 Z1948 98),(R (R Z2615 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u56 Z2768 56),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,⟨(R u82 Z912 82),Z3764,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1423,(R Z4027 u23 23),Z1423,Z1423⟩,(R u98 Z2161 98)⟩,⟨⟨Z402,(R (R Z3093 u59 59) u64 64),Z402,Z402⟩,⟨(R u82 Z1010 82),Z3837,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1532,(R Z4060 u29 29),Z1532,Z1532⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u69 Z659 69),Z3327,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z3900 u23 23),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R u98 Z1826 98),(R u128 Z2481 128)⟩,⟨⟨Z795,Z3620,Z795,Z795⟩,⟨(R u82 Z1325 82),(R Z3969 u15 15),(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R (R Z1984 u47 47) u55 55),(R (R Z2642 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,⟨(R (R Z938 u23 23) u27 27),Z3801,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1430,(R Z4032 u23 23),Z1430,Z1430⟩,(R (R (R u107 Z2222 107) u111 111) u123 123)⟩,⟨⟨(R u107 Z548 107),(R Z3121 u123 123),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u69 Z1057 69),Z3861,(R u69 Z1057 69),(R u69 Z1057 69)⟩,⟨Z1536,Z4124,Z1536,Z1536⟩,Z2332⟩,⟨⟨Z713,Z3341,Z713,Z713⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z3924 u29 29),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,(R u98 Z1837 98),(R (R Z2538 u81 81) u97 97)⟩,⟨⟨Z807,Z3683,Z807,Z807⟩,⟨Z1381,(R Z3974 u15 15),Z1381,Z1381⟩,(R u56 Z2019 56),(R u56 Z2653 56)⟩⟩,⟨⟨⟨(R u69 Z329 69),(R (R Z2959 u123 123) u125 125),(R u69 Z329 69),(R u69 Z329 69)⟩,⟨Z961,Z3827,Z961,Z961⟩,⟨Z1490,(R Z4047 u27 27),Z1490,Z1490⟩,(R u107 Z2255 107)⟩,⟨⟨Z610,(R (R Z3200 u61 61) u64 64),Z610,Z610⟩,⟨(R u69 Z1069 69),Z3874,(R u69 Z1069 69),(R u69 Z1069 69)⟩,(R u34 (R Z1729 u2 2) 34),Z2358⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z3489,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1235,Z3951,Z1235,Z1235⟩,(R u69 Z1898 69),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R Z829 u96 96),Z3738,(R Z829 u96 96),(R Z829 u96 96)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3979 u15 15),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R u56 Z2031 56),(R (R Z2722 u55 55) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u56 Z2755 56),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u82 Z907 82),Z3761,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u32 Z1412 32),(R Z4022 u23 23),(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u34 Z2125 34)⟩,⟨⟨(R u69 Z342 69),Z2984,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R u82 Z1000 82),Z3832,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z4057 u29 29),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨(R u69 Z652 69),(R u128 (R (R Z3316 u96 96) u120 120) 128),(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R u82 Z1120 82),Z3879,(R u82 Z1120 82),(R u82 Z1120 82)⟩,Z1746,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z790,Z3613,Z790,Z790⟩,⟨(R u82 Z1316 82),(R (R Z3964 u15 15) u27 27),(R u82 Z1316 82),(R u82 Z1316 82)⟩,Z1958,(R (R Z2616 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R Z2805 u120 120),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u82 Z914 82),Z3784,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1424,(R Z4028 u23 23),Z1424,Z1424⟩,(R u107 Z2200 107)⟩,⟨⟨Z460,(R (R Z3094 u59 59) u64 64),Z460,Z460⟩,⟨(R (R (R Z1044 u5 5) u23 23) u29 29),Z3839,(R (R (R Z1044 u5 5) u23 23) u29 29),(R (R (R Z1044 u5 5) u23 23) u29 29)⟩,⟨Z1533,(R Z4062 u29 29),Z1533,Z1533⟩,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z660,Z3333,Z660,Z660⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z3902 u29 29),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,(R u98 Z1827 98),Z2488⟩,⟨⟨(R u32 Z796 32),Z3639,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u82 Z1331 82),(R Z3971 u15 15),(R u82 Z1331 82),(R u82 Z1331 82)⟩,(R (R Z2008 u111 111) u119 119),(R (R Z2645 u119 119) u123 123)⟩⟩,⟨⟨⟨Z300,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z300,Z300⟩,⟨Z948,Z3805,Z948,Z948⟩,⟨(R Z1441 u96 96),(R Z4033 u23 23),(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2223⟩,⟨⟨(R u107 Z557 107),Z3177,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u69 Z1063 69),Z3866,(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨(R Z1552 u96 96),Z4132,(R Z1552 u96 96),(R Z1552 u96 96)⟩,Z2333⟩,⟨⟨Z716,Z3456,Z716,Z716⟩,⟨Z1211,(R Z3940 u15 15),Z1211,Z1211⟩,Z1850,(R (R Z2539 u81 81) u97 97)⟩,⟨⟨Z808,Z3684,Z808,Z808⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z3975 u15 15),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,Z2020,(R u56 Z2654 56)⟩⟩,⟨⟨⟨Z334,(R (R Z2960 u123 123) u125 125),Z334,Z334⟩,⟨(R (R Z966 u67 67) u81 81),Z3828,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R Z1494 u95 95),(R Z4051 u29 29),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u107 Z2256 107)⟩,⟨⟨Z615,(R (R Z3201 u61 61) u64 64),Z615,Z615⟩,⟨Z1076,Z3875,Z1076,Z1076⟩,(R u98 Z1735 98),Z2361⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z3495,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1262,Z3952,Z1262,Z1262⟩,(R u34 Z1910 34),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z3756,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1394,(R Z3980 u15 15),Z1394,Z1394⟩,Z2064,(R (R Z2748 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u56 Z2757 56),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u82 Z909 82),Z3762,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u32 Z1413 32),(R Z4024 u23 23),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u98 Z2145 98)⟩,⟨⟨Z346,Z3016,Z346,Z346⟩,⟨(R u82 Z1007 82),Z3833,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1500,(R Z4058 u29 29),Z1500,Z1500⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨Z654,Z3317,Z654,Z654⟩,⟨(R Z1176 u95 95),Z3881,(R Z1176 u95 95),(R Z1176 u95 95)⟩,Z1765,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨(R u32 Z791 32),Z3618,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R u82 Z1319 82),(R (R Z3965 u15 15) u29 29),(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R (R Z1982 u47 47) u55 55),(R (R Z2619 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z3786,(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1428,(R Z4029 u23 23),Z1428,Z1428⟩,(R (R (R u107 Z2219 107) u111 111) u123 123)⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z3096 u59 59) u64 64),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1051,Z3858,Z1051,Z1051⟩,⟨Z1534,(R Z4063 u29 29),Z1534,Z1534⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨(R u69 Z664 69),Z3335,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z3919 u15 15),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,(R u98 Z1829 98),Z2499⟩,⟨⟨(R u32 Z797 32),Z3641,(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u82 Z1332 82),(R Z3972 u15 15),(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R (R Z2009 u111 111) u119 119),Z2647⟩⟩,⟨⟨⟨Z307,Z2912,Z307,Z307⟩,⟨Z950,Z3806,Z950,Z950⟩,⟨(R Z1446 u96 96),(R (R Z4034 u27 27) u29 29),(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2242⟩,⟨⟨Z565,(R (R Z3198 u61 61) u64 64),Z565,Z565⟩,⟨Z1064,Z3868,Z1064,Z1064⟩,⟨(R u32 (R u31 Z1611 31) 32),Z4140,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,Z2339⟩,⟨⟨Z752,Z3458,Z752,Z752⟩,⟨Z1214,(R Z3943 u23 23),Z1214,Z1214⟩,Z1852,(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z810,Z3686,Z810,Z810⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z3976 u15 15),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u56 Z2021 56),(R Z2696 u120 120)⟩⟩,⟨⟨⟨Z335,(R (R Z2961 u123 123) u125 125),Z335,Z335⟩,⟨(R u82 Z997 82),Z3829,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z4053 u29 29),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u107 Z2258 107)⟩,⟨⟨Z618,(R u128 (R u127 Z3291 127) 128),Z618,Z618⟩,⟨(R u82 Z1107 82),Z3876,(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R u98 Z1736 98),Z2363⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z3500,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1274,Z3960,Z1274,Z1274⟩,(R u98 Z1936 98),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z3758,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u32 Z1406 32),(R Z3985 u29 29),(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R u107 Z2102 107),(R (R Z2750 u119 119) u125 125)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872410 ok1872410)
