import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s1702069 : Store4 := (node (node (node (node (node (lf 1204359) (lf 105562780467216) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 12885688384) (lf 127005875364007) (lf 127005875364007)) (lf 16980091067) (lf 63229100089443)) (node (node (lf 13624270987) (lf 102265050841116) (lf 13624270987) (lf 13624270987)) (lf 1548465) (lf 106115288670369) (lf 136355549880520)) (node (node (lf 47830836387863) (lf 16643981342) (lf 47830836387863) (lf 47830836387863)) (lf 16174817457) (lf 15638077641) (lf 63779392733234)) (node (node (lf 18144022437905) (lf 12214452278) (lf 18144022437905) (lf 18144022437905)) (lf 136902151184537) (lf 1777753) (lf 136905574121656))) (node (node (node (lf 106662426919046) (lf 136349106503696) (lf 106662426919046) (lf 106662426919046)) (node (lf 12550791339) (lf 136352327729216) (lf 12550791339) (lf 12550791339)) (lf 532535) (lf 57181517660198)) (node (node (lf 96216999387275) (lf 11677319198) (lf 96216999387275) (lf 96216999387275)) (lf 96768768688294) (lf 106115221553312) (lf 1941613)) (node (node (lf 100065759912082) (lf 105564793733166) (lf 100065759912082) (lf 100065759912082)) (lf 133602945163411) (lf 43985767284750) (lf 139104933028083)) (node (node (lf 53328528777241) (lf 105565599039546) (lf 53328528777241) (lf 53328528777241)) (lf 102816351084699) (lf 66526963769369) (lf 68727262249020))) (node (node (node (lf 11208351879) (lf 102264782405656) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 786518) (lf 102816082649227) (lf 102816082649227)) (lf 483375) (lf 127558852591782)) (node (node (lf 7674638256168252850316) (lf 1597470) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 1859779) (lf 16980484301)) (node (node (lf 102814874558603) (lf 126455514972206) (lf 102814874558603) (lf 102814874558603)) (lf 101167352135846) (lf 62127843434513) (lf 138554908754132)) (node (node (lf 53328528744465) (lf 12483035194) (lf 53328528744465) (lf 53328528744465)) (lf 103366643761306) (lf 120960373571738) (lf 139104597409980))) (node (node (node (lf 110510650499207) (lf 136349643374616) (lf 110510650499207) (lf 110510650499207)) (node (lf 1450155) (lf 138555109113976) (lf 1450155) (lf 1450155)) (lf 385055) (lf 136905372803303)) (node (node (lf 14161207443) (lf 15435874334) (lf 14161207443) (lf 14161207443)) (lf 16174686383) (lf 56630687948871) (lf 62129386946608)) (node (node (lf 121506840682651) (lf 138550143057966) (lf 121506840682651) (lf 121506840682651)) (lf 1515577) (lf 16443416787) (lf 66528238829624)) (node (node (lf 106113677861009) (lf 138550948364346) (lf 106113677861009) (lf 106113677861009)) (lf 12953559227) (lf 53332488683552) (lf 85771570872336)))) (node (node (node (node (lf 1597575) (lf 9664315408) (lf 1597575) (lf 1597575)) (node (lf 127005338427527) (lf 126456722931776) (lf 127005338427527) (lf 127005338427527)) (lf 12953559197) (lf 133056343859394)) (node (node (lf 11476885643) (lf 105563585773596) (lf 11476885643) (lf 11476885643)) (lf 1941681) (lf 106115490054320) (lf 129758144512202)) (node (node (lf 100615582834835) (lf 16912449566) (lf 100615582834835) (lf 100615582834835)) (lf 1466419) (lf 15638143177) (lf 134156727763122)) (node (node (lf 53328528793625) (lf 12214599734) (lf 53328528793625) (lf 53328528793625)) (lf 136351858475160) (lf 66526963769431) (lf 136905573990584))) (node (node (node (lf 9597689991) (lf 85772107743256) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 138551351017536) (lf 15772016811) (lf 15772016811)) (lf 532527) (lf 57181517430822)) (node (node (lf 96216999387271) (lf 12214255646) (lf 96216999387271) (lf 96216999387271)) (lf 96768768688270) (lf 1630403) (lf 68727060930667)) (node (node (lf 100065759912070) (lf 11677581358) (lf 100065759912070) (lf 100065759912070)) (lf 101717107957927) (lf 1712209) (lf 139104933028053)) (node (node (lf 35736342732817) (lf 13087752250) (lf 35736342732817) (lf 35736342732817)) (lf 846779546229620890) (lf 1810587) (lf 68727262117948))) (node (node (node (lf 13355835527) (lf 105563317338136) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 16643981398) (lf 129205167055019) (lf 129205167055019)) (lf 483359) (lf 127008761233574)) (node (node (lf 7674638256168252833928) (lf 639006) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 1745097) (lf 62129655578704)) (node (node (lf 12550643867) (lf 131953073193006) (lf 12550643867) (lf 12550643867)) (lf 101167352135830) (lf 62128917192721) (lf 138555110105300)) (node (node (lf 53330676293657) (lf 126456320278586) (lf 53330676293657) (lf 53330676293657)) (lf 102816283967642) (lf 1810525) (lf 139104597278908))) (node (node (node (lf 109961364447366) (lf 10469228572) (lf 109961364447366) (lf 109961364447366)) (lf 1548459) (lf 1581121) (lf 136904835915977)) (node (node (lf 12013756563) (lf 15704342558) (lf 12013756563) (lf 12013756563)) (lf 106114751783057) (lf 109964519030918) (lf 132506990739632)) (node (node (lf 1318945) (lf 102266795671606) (lf 1318945) (lf 1318945)) (lf 106115288719513) (lf 16443449557) (lf 66527433523256)) (node (node (lf 88521156264080) (lf 13087801408) (lf 88521156264080) (lf 88521156264080)) (lf 106115557187741) (lf 53332488618016) (lf 9663922192)))) (node (node (node (node (lf 1597579) (lf 9664462864) (lf 1597579) (lf 1597579)) (node (lf 127005875298439) (lf 131954281152576) (lf 127005875298439) (lf 127005875298439)) (lf 16980123837) (lf 133056612294850)) (node (node (lf 13624369291) (lf 10469769244) (lf 13624369291) (lf 13624369291)) (lf 1941693) (lf 106115490054304) (lf 129758144512170)) (node (node (lf 100615582834823) (lf 100067235512366) (lf 100615582834823) (lf 100615582834823)) (lf 102816619585683) (lf 15772246155) (lf 2007157)) (node (node (lf 53328528793617) (lf 131953610063926) (lf 53328528793617) (lf 53328528793617)) (lf 1531963) (lf 53332287348761) (lf 136904768684216))) (node (node (node (lf 11208302727) (lf 10200793112) (lf 11208302727) (lf 11208302727)) (node (lf 12550758539) (lf 16107044942) (lf 12550758539) (lf 12550758539)) (lf 532511) (lf 127558852821158)) (node (node (lf 79174434898054) (lf 12482723870) (lf 79174434898054) (lf 79174434898054)) (lf 96768768655502) (lf 1663171) (lf 16980484331)) (node (node (lf 1253401) (lf 11677646894) (lf 1253401) (lf 1253401)) (lf 101717107859607) (lf 62128917192783) (lf 138555110105330)) (node (node (lf 53328528777233) (lf 12482887738) (lf 53328528777233) (lf 53328528777233)) (lf 103366643826858) (lf 1728667) (lf 68726725247036))) (node (node (node (lf 11208417415) (lf 10201251864) (lf 11208417415) (lf 11208417415)) (node (lf 129205167022219) (lf 16643981408) (lf 129205167022219) (lf 129205167022219)) (lf 450607) (lf 1908841)) (node (node (lf 10403111059) (lf 704542) (lf 10403111059) (lf 10403111059)) (lf 12953460911) (lf 1745101) (lf 62129655578672)) (node (node (lf 12550627475) (lf 133052584837166) (lf 12550627475) (lf 12550627475)) (lf 101167352037526) (lf 16309182611) (lf 66528238960728)) (node (node (lf 106113677893785) (lf 131953878499386) (lf 106113677893785) (lf 106113677893785)) (lf 1548349) (lf 68725987057693) (lf 139104060407996))) (node (node (node (lf 10403045515) (lf 95667980976156) (lf 10403045515) (lf 10403045515)) (lf 1400973) (lf 292766964886405152) (lf 131957033582792)) (node (node (lf 14161240211) (lf 16107044894) (lf 14161240211) (lf 14161240211)) (lf 132504104607919) (lf 14564270279) (lf 132506990543024)) (node (node (lf 35736342749213) (lf 105565330604086) (lf 35736342749213) (lf 35736342749213)) (lf 136902151184567) (lf 16443482325) (lf 136905641238745)) (node (node (lf 1368103) (lf 12885540928) (lf 1368103) (lf 1368103)) (lf 139101174472891) (lf 53332220182560) (lf 95667175669776)))) (node (node (node (node (lf 1597587) (lf 131951059927056) (lf 1597587) (lf 1597587)) (node (lf 126456052375686) (lf 133053792796736) (lf 126456052375686) (lf 126456052375686)) (lf 532539) (lf 1892455)) (node (node (lf 1171471) (lf 136349911810076) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 106115489988768) (lf 129758144315562)) (node (node (lf 819738705199775878) (lf 102266258800686) (lf 819738705199775878) (lf 819738705199775878)) (lf 133603213631667) (lf 1053954476615417994) (lf 68727597867123)) (node (node (lf 53330676293663) (lf 138550679928886) (lf 53330676293663) (lf 53330676293663)) (lf 103916399648923) (lf 66526426882073) (lf 2072701))) (node (node (node (lf 10134610055) (lf 95667712540696) (lf 10134610055) (lf 10134610055)) (node (lf 15772115115) (lf 16643981390) (lf 15772115115) (lf 15772115115)) (lf 483383) (lf 1044962122311188646)) (node (node (lf 114909770817679) (lf 12885426206) (lf 114909770817679) (lf 114909770817679)) (lf 96218677297294) (lf 1728707) (lf 16980517101)) (node (node (lf 7969822190145161576584) (lf 11677728814) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 100617327796375) (lf 53331750412305) (lf 136355885498580)) (node (node (lf 53330676293661) (lf 12482953274) (lf 53330676293661) (lf 53330676293661)) (lf 103366643826842) (lf 1663131) (lf 139104664395965))) (node (node (node (lf 13355901063) (lf 10201333784) (lf 13355901063) (lf 13355901063)) (node (lf 1053944579064422538) (lf 136355548954736) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 450591) (lf 66528037642343)) (node (node (lf 12013723795) (lf 786462) (lf 12013723795) (lf 12013723795)) (lf 11879702673) (lf 116561924391106) (lf 62129655382064)) (node (node (lf 12550627467) (lf 136351119769646) (lf 12550627467) (lf 12550627467)) (lf 100617260679318) (lf 1089987672217763986) (lf 66528238960696)) (node (node (lf 106113677893777) (lf 136351925076026) (lf 106113677893777) (lf 106113677893777)) (lf 68723839311901) (lf 53332488683600) (lf 83572547584016))) (node (node (node (lf 11476787339) (lf 100066027552796) (lf 11476787339) (lf 11476787339)) (lf 1941675) (lf 106115557171361) (lf 136355080093896)) (node (node (lf 1237015) (lf 16241279006) (lf 1237015) (lf 1237015)) (lf 12953460881) (lf 15638012103) (lf 132506722107568)) (node (node (lf 53328528793629) (lf 13087719478) (lf 53328528793629) (lf 53328528793629)) (lf 136901614297241) (lf 48384350666774) (lf 136905641238713)) (node (node (lf 100617059360903) (lf 12885606464) (lf 100617059360903) (lf 100617059360903)) (lf 12685107357) (lf 1859683) (lf 100065222246416)))))
set_option maxRecDepth 65536 in
private def p1702069 : Prog := (q (q (q (q (q (q (q (q (w 0x35214dc093015d 0x3b214ec04500fe 0x58c0ec429f818e 0x54c038817c8543) (w 0x97408b822e8547 0x62e0cb818a84bb 0x7c2152c19703b5 0x8b2153c09b013e)) (q (w 0x9ec004410f821e 0xaae13580088553 0x8ba156c0810151 0x49a157c1070226) (w 0xace08282b1816a 0x2415ac01d015d 0x3c4076803b0196 0x42411542b78112))) (q (q (w 0x48c04c80ec8213 0x24c0d342b981f2 0xaf605e81228577 0x91e1148113048d) (w 0x91c08c81110459 0x91e04081908223 0x8a215fc081015d 0x922085c22f0216)) (q (w 0x42e085810d0232 0x92609581310325 0x62e11c818b0479 0xad604882b501e1) (w 0xb0611f81810475 0x67a0c5c18b0481 0x5060de81bb0282 0x67e02180c501a5)))) (q (q (q (w 0x1401281a70309 0x9340b182568587 0xb160e381d8849b 0xb1e077809b01e5) (w 0xb2612181c70481 0x25c07c80990245 0x7b60d581ec812f 0x2aa165c1530371)) (q (w 0x55a166c09b0142 0x5740fa415782b2 0xb460e281d8859f 0x6da169c19503b5) (w 0x65c0eb42d58356 0xb5e16881c283af 0x5f216cc0f901e1 0x5940bc42db82a6))) (q (q (w 0xb7e03a812485bb 0x76a170c14f02f9 0xb8e0cb81db82d2 0xcc018800b0035) (w 0x65c0a681b28017 0xc609c815e8037 0xb7a0d9c17502f1 0x45c12242e581f6)) (q (w 0xba6020815e85cf 0xbae08580fd0221 0x8a2176c0dd01a9 0x37415c42ef822e) (w 0xbce0ce81e485e3 0x8a20eac16703a9 0x37408542e785ce 0x78a177c2ef048a))))) (q (q (q (q (w 0x4c40c142f581ba 0x4ae095813a8307 0x55a096c12d028d 0x8c4004412f825e) (w 0x51e01182c28277 0x83a0abc0fd03e9 0x4400442c381b6 0x7a60d581e885ef)) (q (w 0xbe609480a10249 0xbee06080f9024d 0xb7a17ec1c503c5 0x44412280fb01b6) (w 0x5e216fc1170216 0x5fc0e042ff80de 0x15c0a2817082ff 0x64c09f818c828b))) (q (q (w 0xc060a6817c827f 0x3c2181c10103e9 0x23c078430580a2 0x31c068408f81f2) (w 0xc260ba817a860f 0x48a185c14d02f5 0x384094430d81ba 0xc0e0d6830281c3)) (q (w 0x7c2187c0c501ad 0x3e40914311835e 0x54c036817a8627 0xc5e03b8124862b) (w 0xc660de80a5024d 0x7f218dc1c50385 0xb1412a431d85b6 0xb1605181f084ab)))) (q (q (q (w 0x44218fc1530611 0x56c0e8432181f6 0x7aa192c1e10647 0x374173432782ea) (w 0x16c03b831c8653 0x92e0a6824a863b 0x83c15180bf03f9 0x9120fec22905be)) (q (w 0x91608b80630586 0xa8e0ba83210439 0x5ea161c05b02f1 0x7aa125c05b0496) (w 0x92c12941eb85fa 0x3c2125c24f05f2 0x44409180530132 0x92c0ba821d0642))) (q (q (w 0x5e2125c24f04b2 0x49a114c229048a 0x5d4151821d03fa 0x5ea0fec2530452) (w 0x932114c15300e2 0xb9a0fec1fd05de 0xb0c0fe424581b6 0x93612c824f0496)) (q (w 0x9340ba831d0439 0x93c12581fd04a6 0xca412b41fd84b2 0x91410781fd02d2) (w 0x3c20fec24f0496 0x14c078421d8122 0x93601580ac8497 0xee078803b01d9)))))) (q (q (q (q (q (w 0x502036c06d0435 0xdc00442a38172 0xb7e04080d4806f 0x64a0f7c1ef03a1) (w 0x702177c0110026 0x53410141818302 0x6e60a881b88407 0x8aa17ec1430339)) (q (w 0x3c208ac119022a 0x42a18ec1a5014a 0x45c13143218152 0x43e087822a8653) (w 0x4400e803b0275 0x22407880ab0152 0x2a400e82f68457 0x97c04482f78156))) (q (q (w 0x3c4044803b022e 0x36c07c80890456 0x36c08a82448657 0x44c12d42458656) (w 0xcae087825b822e 0x91605a80db048a 0x91408ac11505cd 0xec17b424581b6)) (q (w 0x43408442e781e2 0x1ac08e410984ba 0xbbc0eb823880d7 0x73a08ec1c702fe) (w 0x7d412ec1f102ba 0x2bc11f811d0486 0x3b403f80c3018e 0x90411880d9056e)))) (q (q (q (w 0x28405180b9047a 0x86a08ec22d0132 0x8ac07a80ff00d6 0x40415b406b8166) (w 0x6261608188865b 0xa409d805501e5 0x1fc055806b03f6 0x8aa035c0890152)) (q (w 0x1ac11e8141014a 0x47405480810196 0x8bc116808901b2 0x42406f810b055e) (w 0x5fc177406b848a 0xa0c057832d023b 0x37c14480d903ae 0xa1c13d80cb0186))) (q (q (w 0x42c04480ed018e 0x43408482af04d2 0xc82177c24500d6 0x32c17781c5058a) (w 0x42c084808901da 0xabc035810d04d2 0x2e417b42c5848a 0xec078828505df)) (q (w 0x22413d8101058a 0x43408582af04d2 0xada162c24500d6 0x75c14180af023a) (w 0xa1c0e382ef050a 0x3c406180c70196 0xa2413d80d901da 0xabc134808901be))))) (q (q (q (q (w 0xb1414581090216 0x37e035810d048a 0x3ae05480cb01d5 0x9a4044803b01bd) (w 0x434122810b055e 0x15417b40df80d6 0x9ec06580f3023b 0x37c05080a9021a)) (q (w 0x1ac08682690112 0x914157810b0212 0x37e0a7817a80d7 0x9fa095c13f0255) (w 0xc0a0bdc2830272 0x71e08081ad04ba 0x3c20e7c2cf039d 0x7320ebc089059a))) (q (q (w 0x54c14641cd839e 0x4e40a44153829e 0xb6c101817c8293 0x80e04680f0839f) (w 0x8f2122c329046d 0x76212ec265022e 0x8fc0b482658592 0x49c08442838482)) (q (w 0x45405a810901f2 0x5405642858212 0x34401b8287801e 0x28c115428b81aa) (w 0x28408e428d814a 0x8c406380ed01e6 0x78417e81e2823b 0x56c09982f2858b)))) (q (q (q (w 0x8d2167c2c503a2 0x2e408542a18542 0xbde04082b485e7 0xbf604f80a30151) (w 0x8b207ec0fd0245 0xc0e0828101055e 0x702190c1630469 0x79412041c18582)) (q (w 0xc4a160c16102c6 0x59c108432981ba 0x394195432d84ee 0xcc606e81e4865f) (w 0xcce0b18167042d 0xccc10c81650529 0xa440b482148433 0x8d210ac2190526))) (q (q (w 0x44c106823702ca 0x59e0b382348433 0xa4605a81050245 0x2c405d82cb03f5) (w 0xa4e15e8123047a 0x4a200fc01f0151 0x90214ac06b016a 0xc9c12142cb8642)) (q (w 0xa4c0e280f50522 0xb04120819505ea 0x1d410d823502c6 0x1ac0b08237052a) (w 0x44c117810f0432 0x41e0728111020e 0x1d40fd831f0435 0x2b2087c05b00f2))))))) (q (q (q (q (q (q (w 0x224075401f803e 0x4c40c240eb8246 0x6160ae81ee8263 0x12a0f7c28504b5) (w 0xc4a024c0490002 0x2940de404b81c6 0x8660a5831881c7 0x2a212dc1070365)) (q (w 0x1c1454293813e 0x53c11940078276 0x96c10d807703f6 0x44c121821900b6) (w 0x6f40d78113046e 0x50210cc2af0296 0x2ac04f82cd061a 0x52212dc0ad0102))) (q (q (w 0x44412d80270432 0x9e19782af01ca 0xb4093802f0379 0x2a400f809b013e) (w 0x8cc01382390102 0x394088811304b6 0x44c11a832f055e 0x27c16981ba804f)) (q (w 0x9c03f81498152 0x44c06c8241020e 0x9e072832f0222 0x29404d82ad0545) (w 0x96e00780d48137 0x1e056801f000e 0xcbc013809b0245 0x9e0728111055e)))) (q (q (q (w 0x864083817d046d 0x374094805b0226 0x9e157832f004e 0x40c10d8327046d) (w 0x1c04082c5038a 0x3d401380e50222 0xabc19780dd0246 0xb140e482430226)) (q (w 0xabc06e80070102 0x9c08980e50222 0xb8410041c9865e 0xa5604082c48433) (w 0xb3a151c0e50221 0xa8c0038081020a 0x72415780dd061a 0x72619780270226))) (q (q (w 0x5f40e78153040d 0x63409f81a082a7 0x91c1698240827f 0x4c406480090026) (w 0x35c06c813f0116 0x9c083811301aa 0x2a419782490392 0xb5a0c6c0ad003e)) (q (w 0x7240898241020e 0x36409f808b0262 0xdc00480d10072 0x2a400f818d001e) (w 0x9c1978249015a 0xa9411c40378392 0x41c089823d0482 0x1c06c81c9004e))))) (q (q (q (q (w 0x1e19780370226 0x8cc11a81390315 0x20411c81c900fa 0x44c013832f000e) (w 0x7c2003c0e50222 0x2d4151402785a2 0x64a003c2af000e 0x60c0d240378256)) (q (w 0x39616982468073 0x8b405e811f0455 0xbbc0784107800e 0x600180010112) (w 0x1c116810705f5 0x2f4003822d0626 0x2f407c80ea820f 0x364066814881d7))) (q (q (w 0x40c18682bd04ee 0x8441378165017a 0xd407580070086 0x20401882728227) (w 0x1c01780ad04da 0x33407182bc8063 0xc40de8293017a 0x9c40b2811300f6)) (q (w 0x3ac108826f017a 0x1c021803f006a 0x1ac07c82bc8063 0xc6018832b0092) (w 0x49c0f780dd0135 0xaaa01fc0bd0252 0x334054801f0112 0x10e05e8287000e)))) (q (q (q (w 0x16c024c30904e1 0x9e40a580070442 0x3e4148810301c6 0x10c15e80bd000e) (w 0x10e083803f0062 0x87c0a7830904cd 0x98407e81ff04c6 0x26e035807900ea)) (q (w 0xc4021832b008e 0x16c08b80bd050e 0xcaa018c107007e 0x45c01f805b0136) (w 0x2021c0bd020e 0xcaa000c32b01f2 0x7407840478112 0x2ac19580f90656))) (q (q (w 0x12a04dc0bd008e 0xbc0df80870332 0x2a4055809b005a 0x41c01f80bd008e) (w 0x600080430656 0x2a415e80cb01d9 0x22407c80bd0002 0x52c0038048805f)) (q (w 0x40c07182790442 0x2f400382bd0522 0xbc083803f00b6 0x4e419682e8807f) (w 0x9cc13780070422 0x1ac003826d000e 0x41c040803f01ba 0x9c2021c02f0002)))))) (q (q (q (q (q (w 0x27c0dd819503b6 0xfc06c806b0422 0x2a4017800704ee 0x10c17680bd0086) (w 0xca2000c0310002 0x408881150182 0x417d8110805f 0x90c08c82588063)) (q (w 0x41898110807f 0xc6c15040438182 0x31c07780c702da 0xc42023c24101b2) (w 0x994024c1af039a 0x4440b48047047e 0x454018811f01b2 0x83401782410002))) (q (q (w 0x46411b804300d6 0x3bc0b682d6808f 0x95c0b480d9018e 0xfc12a806b041e) (w 0xc408f80d90222 0x95c1278169022a 0x4023820f005e 0xc4201fc04300d6)) (q (w 0x93c0b4803f05a2 0x95c018811f01b2 0x4023820f005e 0xb52000c04300d6) (w 0x6ac0da402f82a2 0xfe05a83128063 0x87a021c15903a1 0x4b2023c21b022e)))) (q (q (q (w 0x45c119404b826a 0x3ec125408784c2 0xc2a04dc1090656 0x26c023824502ea) (w 0xcac142805b010e 0x224084800104ba 0xb2a023c1150656 0x492043c0bf01c2)) (q (w 0x16c037822f01f2 0x21e08780868137 0x21c11780f703d9 0xc540fd809b02f2) (w 0x21e0358007045a 0x42c14680810071 0x940a381a28073 0xe4189808f0146))) (q (q (w 0x8b404a8047018e 0x83411d806b000e 0x42c087804e804b 0x9409d807f001a) (w 0x1ac0cf8161019e 0x1c1168047041a 0x4bc0ae8144801b 0x1c11681e303a2)) (q (w 0x4ec11a81630482 0x31c00680d5008a 0x11c0cf816103ce 0x8ec003822d00d6) (w 0x3611b820d010e 0x4ec04a805701e5 0x67c00680d3008a 0x21c11d806b008e))))) (q (q (q (q (w 0x1c1168237041a 0x3404d8178801b 0x1ac11b8007045a 0xbfc117400d841a) (w 0x7ac12040258002 0x584035823502c6 0x8bc07b8237004a 0xa7409d40258002)) (q (w 0x9411e4039833e 0x3c2006c20d001a 0xb94116402581fe 0x92027c06b000e) (w 0x8b4028810b0122 0x86c106804f000e 0xe4023404f801a 0x8340358007045a))) (q (q (w 0xb940854039809e 0x1ac006821b0072 0x36003822d041a 0x42c00082290479) (w 0xe418b81fa8073 0x1c116810b01f6 0x13e16e82348073 0x3411b821b00d2)) (q (w 0xe600682370072 0xe406c80dd0505 0x8b402381e7018e 0x42c0068237000e) (w 0x8b407c80ec8073 0xe60858039000e 0x8b2028c1c5064d 0x6ca043c00701f2)))) (q (q (q (w 0x86c034823502ca 0x1c116810b01f6 0xa0c0b482d6812b 0x34c06c80dd0482) (w 0xf401a804703ce 0x314006823701de 0x254003822d008e 0xf6085800d046e)) (q (w 0x52c01980190015 0x26404e813b02ee 0x3741208169011a 0x7ec02d804d008e) (w 0x494003822d00e2 0x16c034821b01f6 0x2e0858007045a 0x31c183801501a5))) (q (q (w 0xf4005804e8033 0x2e11b800d0072 0x4ea006c21502f1 0xb7c15f800f0042) (w 0xaec0d2811d0306 0x1c1168093051a 0x64400982b68067 0x2041248089057e)) (q (w 0x7ec05881b88073 0x204054803d816e 0x8cc003822d0112 0x28411e8039032a) (w 0x22404080a90172 0x7d201cc007045a 0x8ec017824302d6 0x3c411981fb034a)))))))) (q (q (q (q (q (q (q (w 0x5bc0d3402f8112 0x134018823a809b 0x3c405180b1032a 0x264003822d0142) (w 0x13600082f28063 0x90c02680310479 0x48c05080a303e2 0x8b408580f901ba)) (q (w 0xf41194031800e 0x65401880890152 0xc611e8007045a 0x1c11680890215) (w 0x65c0ed8236807b 0x364098813f0472 0x411e806b041a 0x32c14f80dd0482))) (q (q (w 0x1c11680f901da 0x24e0b3820c809f 0x13c0e382c903b2 0x374120806b01b2) (w 0x8b407c829f047e 0x5b4077404f800e 0xb2411f80c70386 0x714003822d054e)) (q (w 0x3e404980d903b2 0x3741208007045a 0x4ea027c04f00d6 0x1c116801d00aa) (w 0x32c003822d01e6 0x28416680a90022 0x42c003822d0112 0xbc11e4055809e)))) (q (q (q (w 0x2c402680a3016e 0xa7c01c81830456 0x42c003822d0112 0x452017c055009e) (w 0xa1408f81210456 0x1c116802f0212 0x11c1488242805f 0xe60178109022a)) (q (w 0xe00180050275 0x1c116816b01e1 0x8fc0d681c0800b 0x3b40618039053e) (w 0x140fa81f3038a 0x11e11c8007045a 0x7ea008c01104b5 0x8f402d80bf05b6))) (q (q (w 0x42c0008125061a 0x58409e8237048e 0xbc09b819b03ca 0x72c02381b10072) (w 0xc00281f303ea 0x404003822d0076 0xc12002c007045a 0x2c0ba821b01f6)) (q (w 0x42c003822d046e 0x4ec00282430017 0x11e06381d08077 0x76079801d0599) (w 0x56c0238323053e 0x1c1168039000a 0xbc01d813b03c2 0x15603f80ae809f))))) (q (q (q (q (w 0x8b402780190649 0x1401c802f000e 0xb14000810a8033 0xc2027c07f010a) (w 0x774027810b0002 0x672049c039005e 0x24c15f80a7009a 0xe40178011009e)) (q (w 0x13600c814303ba 0xc4027c0b90151 0x2c01c801903ba 0x13409d80050486) (w 0xee026803a8063 0x34c06380330311 0xe40178007045a 0x8b417780f2809b))) (q (q (w 0x1340678003000e 0xbc14a80810472 0x65403e803b03ba 0x6601880390032) (w 0xc600380f30459 0xbbc01880cf009d 0x622001c0390006 0xcc03e80d3018e)) (q (w 0x1c116804f0006 0x7940cc8239032a 0xe01c802f0032 0xe4017801100a9) (w 0x7600e80ec8063 0xbdc01dc0a1003d 0x11c099819d0102 0x14003822d003a)))) (q (q (q (w 0xe400180310276 0x78c017801903ca 0x4ea001c02f0032 0x1412180170016) (w 0x5fc0c9400b8006 0x8fc06a81c50016 0x4cc0ce80c3060e 0xbd401780d1008e)) (q (w 0xcc4003822d000a 0x42c00080190072 0x15c09d400b8006 0xa7c16780850033) (w 0x8b400580f905b2 0xe4002802f000e 0xe001810b0002 0x16069803501e5))) (q (q (w 0x1c1168003018a 0x12001c039005e 0x8b401c80c5005e 0x5400c4005800e) (w 0xbc01c80d101a6 0x1c11680f3000a 0x29c01481fa8017 0x8ea00ec0b10166)) (q (w 0x6dc0d481ab034e 0x8401481fb02a2 0x4ea00ec233003a 0x3e4117801d0022) (w 0xc0c1218005005e 0x8b401c804f047a 0x60411d4011800e 0x4415f829b0472)))))) (q (q (q (q (q (w 0x8fc18182c90186 0x8b401c800b018e 0x702008c003000e 0x4404082390066) (w 0xc01783030592 0x31c11f80c3000a 0x1c11680390016 0x8b40bf831c8023)) (q (w 0xc11f82c9000e 0x740f4823a803b 0x412182c9047a 0x8fc008810b05d6) (w 0x2c06180c701ce 0xc01c8007045a 0x70411f401181ea 0x8b401c8011053e))) (q (q (w 0x7600580c3000e 0x48a018c0a30349 0x740188011005e 0xa7c0c38183045e) (w 0x1c11680390022 0xe40178032803b 0x46c0e0810b000a 0x8fc00580c3003a)) (q (w 0x8b401c8011053e 0x6540ea400b800e 0x11411a818f041a 0xbc04280d5002e) (w 0x2c11c80030482 0x1407880190072 0x5fc0088007045a 0xa7c11f80ed0186)))) (q (q (q (w 0x1c11680390022 0x7140b581f2800b 0x8fc00282c901e2 0xc01c8011053e) (w 0x4ea001c007045a 0x3440698015006a 0x1c116802301d2 0x160018039005e)) (q (w 0x21c005c03d0005 0x1c116800501de 0x2240478096800b 0xc074800b005e) (w 0x234003822d000a 0xe003822d0006 0x1608280c10245 0x140dd81df0621))) (q (q (w 0x160d781050182 0x2e03080630409 0xa008c10d0005 0x2ec09340038232) (w 0x3b406580a8802b 0x6604082fc802f 0xa2a00ec21502f9 0x14c0124023803e)) (q (w 0x2dc05540258112 0xa615480910052 0xbe189809905b1 0x88a018c1010405) (w 0x414024403380be 0x17c03281f88073 0x28c0b58156807b 0x1b40fd4045805e))))) (q (q (q (q (w 0x40fe403d807a 0x3f4024c003008f 0x1140fe404d80d6 0x44402680030002) (w 0x84a022c10b00d6 0x832026c06700c6 0x82a027c06700e6 0x86a029c06300be)) (q (w 0x14e029820d00d2 0x83202ac05903e9 0x7da02cc06500e2 0x16602c81fb00c6) (w 0x22002c0050071 0x58c1384039818a 0x40c158406184de 0x40c05a812280cb))) (q (q (w 0x1b606d812880d3 0x8ba030c06104ed 0x3ba026c04d009e 0xcc11740398072) (w 0x1bc033821a8067 0x87401c40338066 0x13e0bd827c8073 0x8da033c089015d)) (q (w 0x2e02c82170016 0xa04112805d046d 0x5400540338066 0x20c126400b80b6) (w 0x2400780ae802b 0xad202cc0c5019e 0x45c118403b8076 0xdc045813080bb)))) (q (q (q (w 0x5605b80150152 0x42c003806704d1 0x240158218806f 0x1c134827b0122) (w 0x2e40a9402b84fa 0x59401580a9016e 0xc3c0358213009a 0x42c003826901aa)) (q (w 0xdc13f82810212 0x16401a82c68057 0x9ec044803b0012 0x424085800704d2) (w 0x3e01b802b001e 0x1ac0cf80290401 0x9a4020821305c2 0x9fc140822f000e))) (q (q (w 0x42c007807f04fa 0x13c13f815f0212 0x424085800f0102 0x8402181708053) (w 0x75c01880c7030a 0x24402b80f30072 0x1ac0cf81e30552 0x5940b182130512)) (q (w 0x1c134827b02c2 0x3c03f827f0502 0xca007c1090216 0x9a40078029004a) (w 0x3e008810b000e 0xb9a008c0b50159 0x8604480f9016a 0x5a012c00704e1))))))) (q (q (q (q (q (w 0xfc05a808901f2 0xa61808274802f 0xbe4051805500f5 0x2fc080802f01fa) (w 0x5c024402b81fa 0x94c1718250805f 0x11412b824f041e 0x71c098813f0006)) (q (w 0x5c06c80cb01ba 0x11401580c7000a 0xbc4002c02f002e 0xbe00282b88057) (w 0x11c12b8169004d 0x27c001824f041e 0x36c00b80f901da 0x14015802f01b2))) (q (q (w 0x85400581788007 0x7d40b9829101b6 0xb8c1084005820a 0x9d400d826c8017) (w 0x6bc00c800704e6 0x1600180050352 0xa5c147814d0039 0x36c159805b035e)) (q (w 0xaca002c0050522 0x7d410a81730586 0xa4406d8105000a 0x17c10a81b2800b) (w 0x1e403640178482 0x37c10480bb002e 0xa3c120817500be 0x82410a82e0802f)))) (q (q (q (w 0x19402d807700ea 0xa641478017044e 0x2ec01e4017800a 0x14c02d80db0252) (w 0x9b403080288033 0x640528141000e 0x2d400180690246 0x84403181788037)) (q (w 0x19400c401d845a 0x36c00d401980b6 0xc0038061003a 0x8c06d800c8037) (w 0x2d400d80810492 0x12c0b8400d8032 0x35c0e1803503a6 0x39200cc1550192))) (q (q (w 0x92401180d90026 0x6400a40138102 0x5cc0098009005a 0x2a40458249003e) (w 0x8540408011016a 0x92405a802301b6 0x36c00540098102 0x4034827501b2)) (q (w 0x5d4004822104e6 0x1400b8279001a 0xa52002c0070006 0x9e4110800100a2) (w 0xa44034802301ea 0x9ac00280dd061a 0x9405a8003000e 0x600181110006))))) (w 0x97a001c00f0656 0x454010800100ba 0x1800f0002 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1702069 : (runProg 5 (evenMask 217) (s1702069,get4 s1702069 0) p1702069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h59 h64 h86 h95 h109 h111 h123 h125 h128 h143
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u65 := Z2
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u143 Z3460 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s1702069 := ⟨⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,(R Z4070 u112 112),Z961,Z961⟩,(R u86 Z1535 86),Z2499⟩,⟨⟨(R u65 Z233 65),Z3945,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u86 (R u82 Z1113 82) 86),Z1649,(R (R Z2699 u84 84) u114 114)⟩,⟨⟨Z519,(R Z3979 u79 79),Z519,Z519⟩,(R u86 Z1223 86),(R u98 Z1837 98),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨⟨Z782,(R Z4038 u103 103),Z782,Z782⟩,Z1439,Z2223,(R (R Z3119 u123 123) u128 128)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3916,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u86 Z1051 86),Z4077,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R u63 (R u31 Z1560 31) 63),(R (R (R Z2616 u55 55) u59 59) u179 179)⟩,⟨⟨Z329,(R Z3963 u79 79),Z329,Z329⟩,(R (R Z1177 u95 95) u119 119),(R (R Z1657 u95 95) u128 128),Z2753⟩,⟨⟨(R (R Z561 u79 79) u107 107),Z4019,(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,Z1277,(R (R (R Z1983 u47 47) u55 55) u167 167),Z2992⟩,⟨⟨Z790,Z4050,Z790,Z790⟩,Z1490,Z2242,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3924,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,(R (R Z4115 u107 107) u112 112),Z1063,Z1063⟩,(R u63 (R u31 Z1568 31) 63),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z403,(R Z3968 u79 79),Z403,Z403⟩,Z1182,(R u98 (R u65 Z1695 65) 98),(R u86 Z2799 86)⟩,⟨⟨Z652,Z4028,Z652,Z652⟩,(R (R Z1389 u95 95) u123 123),Z2021,(R (R Z3016 u90 90) u114 114)⟩,⟨⟨Z795,(R Z4056 u112 112),Z795,Z795⟩,(R (R Z1497 u95 95) u125 125),(R (R u109 Z2327 109) u125 125),(R (R Z3225 u125 125) u128 128)⟩⟩,⟨⟨⟨Z174,Z3938,Z174,Z174⟩,⟨(R u86 (R u82 Z1103 82) 86),Z4167,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,(R u63 (R u31 Z1573 31) 63),Z2678⟩,⟨⟨(R u65 Z447 65),(R Z3975 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u86 Z1212 86),Z1763,(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨⟨Z701,Z4033,Z701,Z701⟩,Z1394,(R u98 Z2151 98),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨⟨Z820,Z4064,Z820,Z820⟩,(R u86 Z1528 86),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3906 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z4073,Z962,Z962⟩,(R u86 Z1540 86),(R (R Z2538 u81 81) u114 114)⟩,⟨⟨(R u65 Z237 65),Z3946,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u86 (R u82 Z1115 82) 86),(R (R Z1654 u95 95) u128 128),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z541,(R Z3980 u79 79),Z541,Z541⟩,Z1235,(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z784,(R Z4041 u112 112),Z784,Z784⟩,(R (R Z1444 u84 84) u90 90),Z2229,(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3918,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1053 86),Z4078,(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R u63 (R u31 Z1562 31) 63),(R (R (R Z2619 u55 55) u59 59) u179 179)⟩,⟨⟨Z332,(R Z3964 u79 79),Z332,Z332⟩,(R (R Z1179 u95 95) u119 119),(R u98 (R u65 Z1689 65) 98),Z2755⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R Z4022 u103 103),(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,Z1369,Z2011,Z3003⟩,⟨⟨Z791,Z4052,Z791,Z791⟩,(R Z1494 u95 95),(R u111 (R u109 Z2306 109) 111),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3925,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1064,(R Z4122 u107 107),Z1064,Z1064⟩,(R u63 (R u31 Z1569 31) 63),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z405,(R (R Z3969 u79 79) u103 103),Z405,Z405⟩,Z1202,(R u98 Z1736 98),(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨⟨(R u109 Z654 109),Z4030,(R u109 Z654 109),(R u109 Z654 109)⟩,(R (R Z1390 u95 95) u123 123),Z2031,(R (R Z3017 u90 90) u114 114)⟩,⟨⟨Z796,Z4059,Z796,Z796⟩,(R (R Z1499 u95 95) u125 125),Z2329,(R (R Z3226 u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z3940 u79 79),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u86 (R u82 Z1107 82) 86),Z1606,Z2681⟩,⟨⟨(R u65 Z449 65),(R Z3976 u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1216,(R (R Z1794 u103 103) u107 107),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z777,Z4034,Z777,Z777⟩,Z1426,(R u98 Z2157 98),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨⟨(R (R Z825 u79 79) u112 112),Z4066,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,Z1529,(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3909 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z963,Z4075,Z963,Z963⟩,(R u86 Z1541 86),(R (R Z2539 u81 81) u114 114)⟩,⟨⟨(R u65 Z238 65),(R Z3952 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u86 (R u82 Z1120 82) 86),(R (R Z1655 u95 95) u128 128),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z546,Z4017,Z546,Z546⟩,Z1273,(R u109 Z1898 109),Z2965⟩,⟨⟨Z786,Z4046,Z786,Z786⟩,Z1447,Z2230,(R (R Z3122 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3919 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1057 86),(R Z4110 u103 103),(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R u63 (R u31 Z1563 31) 63),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z3965 u79 79),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R (R Z1180 u95 95) u119 119),(R u98 (R u65 Z1692 65) 98),(R u86 Z2788 86)⟩,⟨⟨Z565,(R Z4023 u107 107),Z565,Z565⟩,Z1375,Z2019,(R (R Z3013 u90 90) u114 114)⟩,⟨⟨Z792,(R Z4053 u103 103),Z792,Z792⟩,(R (R Z1495 u95 95) u125 125),(R u111 (R u109 Z2315 109) 111),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3929 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1069,(R Z4139 u112 112),Z1069,Z1069⟩,(R u63 (R u31 Z1571 31) 63),Z2647⟩,⟨⟨(R u65 Z443 65),(R (R Z3970 u79 79) u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u86 Z1210 86),(R u98 Z1739 98),(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨⟨(R u109 Z663 109),Z4031,(R u109 Z663 109),(R u109 Z663 109)⟩,(R (R Z1392 u95 95) u123 123),(R u109 Z2109 109),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨⟨Z815,Z4061,Z815,Z815⟩,Z1500,Z2345,(R (R Z3227 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3943,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u86 (R u82 Z1108 82) 86),(R (R Z1632 u64 64) u160 160),(R (R Z2696 u84 84) u114 114)⟩,⟨⟨(R u65 Z450 65),(R Z3977 u79 79),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1217,(R u98 Z1827 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z780,Z4035,Z780,Z780⟩,Z1427,(R u98 Z2160 98),Z3111⟩,⟨⟨Z917,(R Z4067 u103 103),Z917,Z917⟩,Z1530,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3914,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z4076,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R u63 (R u31 Z1557 31) 63),Z2594⟩,⟨⟨Z300,Z3959,Z300,Z300⟩,(R Z1176 u95 95),(R (R Z1656 u95 95) u128 128),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z559 u79 79),Z4018,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1274,(R Z1901 u103 103),Z2966⟩,⟨⟨Z787,Z4049,Z787,Z787⟩,Z1479,Z2233,Z3177⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3922,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 Z1058 86),(R Z4112 u103 103),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u63 (R u31 Z1566 31) 63),(R Z2644 u123 123)⟩,⟨⟨Z388,(R Z3966 u79 79),Z388,Z388⟩,(R (R Z1181 u95 95) u119 119),(R u98 (R u65 Z1694 65) 98),(R u86 Z2794 86)⟩,⟨⟨Z616,(R Z4025 u112 112),Z616,Z616⟩,Z1381,Z2020,(R (R Z3015 u90 90) u114 114)⟩,⟨⟨Z793,(R Z4054 u107 107),Z793,Z793⟩,(R (R Z1496 u95 95) u125 125),(R u111 (R u109 Z2317 109) 111),Z3222⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3931 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1075 u81 81),Z4163,(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u63 (R u31 Z1572 31) 63),Z2652⟩,⟨⟨(R u65 Z446 65),(R (R Z3972 u79 79) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u86 Z1211 86),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨⟨(R u109 Z664 109),Z4032,(R u109 Z664 109),(R u109 Z664 109)⟩,(R (R Z1393 u95 95) u123 123),(R Z2114 u107 107),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨⟨Z817,Z4063,Z817,Z817⟩,Z1516,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3895⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3944,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u86 (R u82 Z1109 82) 86),Z1644,(R (R Z2697 u84 84) u114 114)⟩,⟨⟨Z512,(R Z3978 u79 79),Z512,Z512⟩,(R u86 Z1222 86),(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z781,Z4037,Z781,Z781⟩,Z1430,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3112⟩,⟨⟨Z960,(R Z4068 u107 107),Z960,Z960⟩,(R u86 Z1534 86),Z2488,Z3901⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1702069 ok1702069)
