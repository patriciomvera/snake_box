import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 401449) (lf 14832738461) (lf 155655)) (node (lf 3422773267) (lf 101717040857240) (lf 1666395090623021106) (lf 3422773267)) (node (lf 121506840682651) (lf 117661167575174) (lf 3162419) (lf 121506840682651)) (node (lf 11879653543) (lf 133605092925651) (lf 3277173) (lf 11879653543))) (node (node (lf 13356032135) (lf 133602945179827) (lf 16242262243) (lf 13356032135)) (node (lf 47830836371475) (lf 103366643826842) (lf 206715971502168) (lf 47830836371475)) (node (lf 86441664369572064459407374) (lf 6107521035) (lf 3506497) (lf 86441664369572064459407374)) (node (lf 58827831861259) (lf 14295916693) (lf 83572547584016) (lf 58827831861259))) (node (node (lf 13624500363) (lf 12416622771) (lf 15638003880) (lf 13624500363)) (node (lf 7969822190145161560200) (lf 12684992669) (lf 3326211) (lf 7969822190145161560200)) (node (lf 88521357598865) (lf 15906480331) (lf 3359063) (lf 88521357598865)) (node (lf 7315234859) (lf 14497276114) (lf 126454441230366) (lf 7315234859))) (node (node (lf 96217938911367) (lf 12349530278) (lf 7315742765) (lf 96217938911367)) (node (lf 120407060603027) (lf 178126521466952) (lf 3244321) (lf 120407060603027)) (node (lf 100617059377319) (lf 1504253957554880526) (lf 3424615) (lf 100617059377319)) (node (lf 97318524510375) (lf 12765570287955625000986) (lf 126456320278586) (lf 97318524510375)))) (node (node (node (lf 1204363) (lf 97318457409704) (lf 6376087583) (lf 1204363)) (node (lf 14161240211) (lf 33539064487963) (lf 134156727894226) (lf 14161240211)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 3424567) (lf 8117288054694580748428)) (node (lf 12416589993) (lf 133605092909203) (lf 3424633) (lf 12416589993))) (node (node (lf 110511187435657) (lf 133603213631667) (lf 1612345848116068390) (lf 110511187435657)) (node (lf 47832447049751) (lf 4094124085) (lf 2007261) (lf 47832447049751)) (node (lf 10738720910) (lf 129206375243915) (lf 3195205) (lf 10738720910)) (node (lf 102816082665643) (lf 16443482325) (lf 1179664) (lf 102816082665643))) (node (node (lf 1171471) (lf 12416622741) (lf 1630362445917470762) (lf 1171471)) (node (lf 50031738724379) (lf 516127) (lf 3482023) (lf 50031738724379)) (node (lf 1417385) (lf 14027432077) (lf 3391835) (lf 1417385)) (node (lf 15906218155) (lf 5973401685) (lf 102266258800686) (lf 15906218155))) (node (node (lf 1187857) (lf 3825655861) (lf 130307900154029) (lf 1187857)) (node (lf 102815008776339) (lf 14228750536) (lf 3309861) (lf 102815008776339)) (node (lf 127005875314855) (lf 663569) (lf 3457387) (lf 127005875314855)) (node (lf 792729753094504590) (lf 120960977617098) (lf 128657222615126) (lf 792729753094504590)))) (node (node (node (lf 2617368583) (lf 63225610018867) (lf 1859683) (lf 2617368583)) (node (lf 117108257235091) (lf 11584834534455804051482) (lf 2007157) (lf 117108257235091)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 3391803) (lf 8117414157133615890572)) (node (lf 15637749897) (lf 1089990970819895442) (lf 3416479) (lf 15637749897))) (node (node (lf 5033385995) (lf 1089971177462849682) (lf 127558852821158) (lf 5033385995)) (node (lf 119307817394325) (lf 4094009373) (lf 134156258083004) (lf 119307817394325)) (node (lf 2214846489) (lf 128657491845258) (lf 3342661) (lf 2214846489)) (node (lf 102816082649227) (lf 47834326425623) (lf 1245208) (lf 102816082649227))) (node (node (lf 2080497671) (lf 11437260579666835947542) (lf 130307900137643) (lf 2080497671)) (node (lf 50029859659787) (lf 4094107697) (lf 3211543) (lf 50029859659787)) (node (lf 1368103) (lf 5436399631) (lf 3342685) (lf 1368103)) (node (lf 15906218125) (lf 119311441764505) (lf 126455514972206) (lf 15906218125))) (node (node (lf 7674638256168252850316) (lf 3825655833) (lf 202317388120112) (lf 7674638256168252850316)) (node (lf 120409073901723) (lf 6912925767) (lf 3309863) (lf 120409073901723)) (node (lf 127005338427527) (lf 63227757764691) (lf 3285391) (lf 127005338427527)) (node (lf 1450033) (lf 1810525) (lf 1917034) (lf 1450033)))) (node (node (node (lf 9597689991) (lf 11289920813158069854226) (lf 194621209395299) (lf 9597689991)) (node (lf 954862087519273109) (lf 103916399583387) (lf 16443662549) (lf 954862087519273109)) (node (lf 17044242358287) (lf 8560262142083443769480) (lf 3350935) (lf 17044242358287)) (node (lf 58827026571307) (lf 7852499029) (lf 3441023) (lf 58827026571307))) (node (node (lf 11476787339) (lf 4094107701) (lf 860263) (lf 11476787339)) (node (lf 828750302635262088) (lf 103916399599773) (lf 3187075) (lf 828750302635262088)) (node (lf 2214797329) (lf 7315529805) (lf 3457359) (lf 2214797329)) (node (lf 837765199746654346) (lf 12617996332616565440534) (lf 100066161770526) (lf 837765199746654346))) (node (node (lf 87420906365063) (lf 101167352135846) (lf 129758144315562) (lf 87420906365063)) (node (lf 87421711769739) (lf 1441185969646010416) (lf 3473695) (lf 87421711769739)) (node (lf 56628540137479) (lf 6375923727) (lf 3260771) (lf 56628540137479)) (node (lf 11142112670088899674150) (lf 1794139) (lf 1490998) (lf 11142112670088899674150))) (node (node (lf 5570207763) (lf 101717107974297) (lf 64329148555347) (lf 5570207763)) (node (lf 8043618171440365453450) (lf 12027736550504451858438) (lf 3440943) (lf 8043618171440365453450)) (node (lf 1035927981128999046) (lf 63227757748243) (lf 3482023) (lf 1035927981128999046)) (node (lf 3288719377) (lf 14832853197) (lf 3288719377) (lf 3288719377))))) (node (node (node (node (lf 141838208024582) (lf 401425) (lf 995415378645057692) (lf 141838208024582)) (node (lf 10403094675) (lf 101717040758936) (lf 134706483716307) (lf 10403094675)) (node (lf 121506572230797) (lf 126457260597382) (lf 3309875) (lf 121506572230797)) (node (lf 12416524455) (lf 118211795902611) (lf 3342709) (lf 12416524455))) (node (node (lf 891803995215036551) (lf 102816485367955) (lf 1892455) (lf 891803995215036551)) (node (lf 47832446984211) (lf 103366643761306) (lf 206715971502136) (lf 47832446984211)) (node (lf 88521357615247) (lf 7181262859) (lf 3522881) (lf 88521357615247)) (node (lf 10994520702001000833034) (lf 14832836821) (lf 85771570872336) (lf 10994520702001000833034))) (node (node (lf 86321394720907) (lf 12685058227) (lf 1925227) (lf 86321394720907)) (node (lf 1269787) (lf 516155) (lf 3350935) (lf 1269787)) (node (lf 88521223381137) (lf 13758980237) (lf 3424599) (lf 88521223381137)) (node (lf 7315365933) (lf 14497276102) (lf 128653464518686) (lf 7315365933))) (node (node (lf 711647915559436422) (lf 12282380454) (lf 1639370194860736556) (lf 711647915559436422)) (node (lf 102814874558603) (lf 1679561) (lf 3178789) (lf 102814874558603)) (node (lf 96218610196615) (lf 1712209) (lf 3457383) (lf 96218610196615)) (node (lf 96218744414351) (lf 12765570287955624935450) (lf 128655343566906) (lf 96218744414351)))) (node (node (node (lf 9799024774) (lf 97318323159184) (lf 778327) (lf 9799024774)) (node (lf 14161436819) (lf 33539064422427) (lf 134156727894194) (lf 14161436819)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 3473719) (lf 8117414157133615939732)) (node (lf 11879653513) (lf 133605361344659) (lf 3449251) (lf 11879653513))) (node (node (lf 1812062219) (lf 133602945163411) (lf 1612345298024710182) (lf 1812062219)) (node (lf 47832446984199) (lf 4094124077) (lf 2007229) (lf 47832446984199)) (node (lf 10671571086) (lf 129207314768011) (lf 3227973) (lf 10671571086)) (node (lf 129204361732267) (lf 1761367) (lf 85772107743256) (lf 129204361732267))) (node (node (lf 3154255887) (lf 12685058197) (lf 1630362445917274154) (lf 3154255887)) (node (lf 32437673615379) (lf 4228341791) (lf 3514795) (lf 32437673615379)) (node (lf 1482921) (lf 15906611405) (lf 3490139) (lf 1482921)) (node (lf 12685025453) (lf 5973401673) (lf 117659421818926) (lf 12685025453))) (node (node (lf 114910844559503) (lf 3825655849) (lf 7315726417) (lf 114910844559503)) (node (lf 120407194820755) (lf 1630279) (lf 3326245) (lf 120407194820755)) (node (lf 127004935774343) (lf 14027423944) (lf 3178861) (lf 127004935774343)) (node (lf 96768768688270) (lf 120960977617050) (lf 1785946) (lf 96768768688270)))) (node (node (node (lf 4764852231) (lf 32439284424723) (lf 63229100089443) (lf 4764852231)) (node (lf 99516339658901) (lf 11584834534455803985946) (lf 7852679253) (lf 99516339658901)) (node (lf 1302559) (lf 15638143177) (lf 3440955) (lf 1302559)) (node (lf 8560118009301034123400) (lf 5973385299) (lf 3359103) (lf 8560118009301034123400))) (node (node (lf 11476770955) (lf 1089973376486105234) (lf 127558852591782) (lf 11476770955)) (node (lf 119307280490633) (lf 11658617006051033448476) (lf 778303) (lf 119307280490633)) (node (lf 2214846481) (lf 5436448843) (lf 3162439) (lf 2214846481)) (node (lf 129205167055019) (lf 12617996333166656897094) (lf 86871887822876) (lf 129205167055019))) (node (node (lf 3154370575) (lf 11437260579666835849238) (lf 129207851638955) (lf 3154370575)) (node (lf 50031738740763) (lf 4094107681) (lf 3244315) (lf 50031738740763)) (node (lf 30239724216359) (lf 6375956551) (lf 3318163) (lf 30239724216359)) (node (lf 1433647) (lf 119311441666201) (lf 128654538260526) (lf 1433647))) (node (node (lf 7674638256168252850312) (lf 466997) (lf 202317387923504) (lf 7674638256168252850312)) (node (lf 120409073868947) (lf 5839052807) (lf 3244331) (lf 120409073868947)) (node (lf 127005875298439) (lf 63228026200147) (lf 3375473) (lf 127005875298439)) (node (lf 3288719405) (lf 1567303803253391388) (lf 1982578) (lf 3288719405)))) (node (node (node (lf 11208302727) (lf 11289920815357093109778) (lf 133606435250403) (lf 11208302727)) (node (lf 30238650343447) (lf 102816351084699) (lf 16443662517) (lf 30238650343447)) (node (lf 86441664369572614550798358) (lf 1663051) (lf 3375425) (lf 86441664369572614550798358)) (node (lf 32438747488267) (lf 14564368595) (lf 3473791) (lf 32438747488267))) (node (node (lf 13624270987) (lf 3825639445) (lf 7047274537) (lf 13624270987)) (node (lf 972865490711117960) (lf 12685107373) (lf 3195139) (lf 972865490711117960)) (node (lf 10625473221738958618640) (lf 7315628109) (lf 3490127) (lf 10625473221738958618640)) (node (lf 1053944578930204810) (lf 119311441748167) (lf 102265185058846) (lf 1053944578930204810))) (node (node (lf 96216999387271) (lf 101167352135846) (lf 129207784521898) (lf 96216999387271)) (node (lf 102815008792731) (lf 1441185969646010400) (lf 3490079) (lf 102815008792731)) (node (lf 10846928735012546469894) (lf 1504253957957566534) (lf 3309923) (lf 10846928735012546469894)) (node (lf 11142112670088899674126) (lf 51133398278219) (lf 126456051843126) (lf 11142112670088899674126))) (node (node (lf 1812127763) (lf 101717107875993) (lf 1666395641519816786) (lf 1812127763)) (node (lf 8043618172539877081226) (lf 127008023060679) (lf 3457327) (lf 8043618172539877081226)) (node (lf 3288670247) (lf 12470512451469814947858) (lf 3391859) (lf 3288670247)) (node (lf 401455) (lf 121510733389981) (lf 401455) (lf 401455))))) (node (node (node (node (lf 1138823) (lf 97318524526737) (lf 6376087639) (lf 1138823)) (node (lf 12013707411) (lf 1531963) (lf 134706483585203) (lf 12013707411)) (node (lf 103914654638229) (lf 5973286983) (lf 3359031) (lf 103914654638229)) (node (lf 11342766217) (lf 133605361377491) (lf 3252619) (lf 11342766217))) (node (node (lf 84122371432583) (lf 133603213615283) (lf 1612345848116297798) (lf 84122371432583)) (node (lf 30238650327047) (lf 102816283967642) (lf 206715971371064) (lf 30238650327047)) (node (lf 10738720922) (lf 129207314784459) (lf 3547567) (lf 10738720922)) (node (lf 10994736874783114616842) (lf 16443449557) (lf 86871082516496) (lf 10994736874783114616842))) (node (node (lf 95118293082253) (lf 16443154611) (lf 59930564976683) (lf 95118293082253)) (node (lf 32437673631771) (lf 516151) (lf 3416479) (lf 32437673631771)) (node (lf 88521156264080) (lf 14832771277) (lf 3490135) (lf 88521156264080)) (node (lf 11879686315) (lf 14430126278) (lf 133051511095326) (lf 11879686315))) (node (node (lf 783705509597364358) (lf 1515577) (lf 15906726093) (lf 783705509597364358)) (node (lf 120407060603019) (lf 1745097) (lf 3227941) (lf 120407060603019)) (node (lf 127005338443943) (lf 663629) (lf 3539303) (lf 127005338443943)) (node (lf 792729753094504590) (lf 12765570287405265141786) (lf 119861129461846) (lf 792729753094504590)))) (node (node (node (lf 1105927) (lf 1466419) (lf 6376054815) (lf 1105927)) (node (lf 945853788618653843) (lf 32439015923739) (lf 134156727763122) (lf 945853788618653843)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 3522871) (lf 8117414157133615939724)) (node (lf 15637815465) (lf 981902380739747986) (lf 3187075) (lf 15637815465))) (node (node (lf 2885804043) (lf 133603213598867) (lf 127008828350631) (lf 2885804043)) (node (lf 84023517546404981246148614) (lf 4094124061) (lf 1941725) (lf 84023517546404981246148614)) (node (lf 1318945) (lf 119860459298954) (lf 3260741) (lf 1318945)) (node (lf 102815948431499) (lf 48934106587159) (lf 86871619387416) (lf 102815948431499))) (node (node (lf 2080497675) (lf 1499191) (lf 1630361895557480490) (lf 2080497675)) (node (lf 50029859659795) (lf 4228309039) (lf 3547567) (lf 50029859659795)) (node (lf 1482925) (lf 8707854109071898132620) (lf 3244381) (lf 1482925)) (node (lf 15906250925) (lf 5973401625) (lf 119858445107246) (lf 15906250925))) (node (node (lf 6493974569610265067656) (lf 466999) (lf 7315726385) (lf 6493974569610265067656)) (node (lf 102815008776331) (lf 5839069255) (lf 3162407) (lf 102815008776331)) (node (lf 100617059360903) (lf 1728595) (lf 3244397) (lf 100617059360903)) (node (lf 96768768655502) (lf 120960977551514) (lf 126458467762266) (lf 96768768655502)))) (node (node (node (lf 2617434119) (lf 63225878470707) (lf 194620672491619) (lf 2617434119)) (node (lf 117108525703317) (lf 11584834533905444192282) (lf 7852679221) (lf 117108525703317)) (node (lf 18144022454295) (lf 14564270217) (lf 3522875) (lf 18144022454295)) (node (lf 1400875) (lf 6241820755) (lf 3383707) (lf 1400875))) (node (node (lf 13624254603) (lf 4094074931) (lf 127008761233574) (lf 13624254603)) (node (lf 119309428007061) (lf 103916399665309) (lf 25636356158) (lf 119309428007061)) (node (lf 2214830105) (lf 6241755211) (lf 3359055) (lf 2214830105)) (node (lf 129204361715851) (lf 12617996333166656897046) (lf 1277980) (lf 129204361715851))) (node (node (lf 87420906365067) (lf 11437260579116744491030) (lf 129758144512202) (lf 87420906365067)) (node (lf 85232590957988797898440714) (lf 4094042145) (lf 3391773) (lf 85232590957988797898440714)) (node (lf 30239724199943) (lf 5033746447) (lf 3514795) (lf 30239724199943)) (node (lf 26941189316623) (lf 119311374647496) (lf 102266795671606) (lf 26941189316623))) (node (node (lf 7674638256168252833928) (lf 466985) (lf 202317119488048) (lf 7674638256168252833928)) (node (lf 120409073868939) (lf 6912794631) (lf 3309867) (lf 120409073868939)) (node (lf 819750800968704134) (lf 63228026216531) (lf 3441009) (lf 819750800968704134)) (node (lf 3288719405) (lf 14832853205) (lf 128658296356966) (lf 3288719405)))) (node (node (node (lf 11208351879) (lf 102816619602099) (lf 15705358563) (lf 11208351879)) (node (lf 47832447000599) (lf 846779546229620890) (lf 134706416484532) (lf 47832447000599)) (node (lf 86441664369572614550798350) (lf 6107537483) (lf 3440961) (lf 86441664369572614550798350)) (node (lf 58827831894059) (lf 14832804051) (lf 3506559) (lf 58827831894059))) (node (node (lf 11476885643) (lf 7852204085) (lf 860233) (lf 11476885643)) (node (lf 972878684850651272) (lf 12685107357) (lf 3227907) (lf 972878684850651272)) (node (lf 88521357631641) (lf 14027432139) (lf 3293523) (lf 88521357631641)) (node (lf 3288703019) (lf 118761685926086) (lf 119857371365406) (lf 3288703019))) (node (node (lf 96217938927759) (lf 12349530290) (lf 1941613) (lf 96217938927759)) (node (lf 120407194837147) (lf 1441185969645944864) (lf 3522847) (lf 120407194837147)) (node (lf 10847144907794660253702) (lf 1504253957957566478) (lf 3342691) (lf 10847144907794660253702)) (node (lf 11142112670088899641358) (lf 50033349713947) (lf 128655075131446) (lf 11142112670088899641358))) (node (node (lf 3422740499) (lf 833265998702641304) (lf 1666395641519816754) (lf 3422740499)) (node (lf 1286173) (lf 118210990497927) (lf 3506479) (lf 1286173)) (node (lf 3825541159) (lf 12470512453668838203410) (lf 3424627) (lf 3825541159)) (node (lf 3288719377) (lf 14832853149) (lf 3288719377) (lf 3288719377))))) (node (node (node (node (lf 1204359) (lf 97318524493969) (lf 778331) (lf 1204359)) (node (lf 12013756563) (lf 33539064487979) (lf 133605898215603) (lf 12013756563)) (node (lf 6936696433977169445004) (lf 7047028807) (lf 3408183) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 120410953375891) (lf 3375481) (lf 15637749927))) (node (node (lf 92919001391241) (lf 102816619585683) (lf 1612345848116297766) (lf 92919001391241)) (node (lf 47830836371463) (lf 1548349) (lf 206715166064696) (lf 47830836371463)) (node (lf 87971601793166) (lf 120410282221707) (lf 3178821) (lf 87971601793166)) (node (lf 10994736881380184383498) (lf 14564368533) (lf 100065222246416) (lf 10994736881380184383498))) (node (node (lf 112710479126669) (lf 12685090997) (lf 1630362445917470794) (lf 112710479126669)) (node (lf 50029859676187) (lf 516143) (lf 3449251) (lf 50029859676187)) (node (lf 160532187676712) (lf 15906513101) (lf 3211609) (lf 160532187676712)) (node (lf 12684992683) (lf 1777753) (lf 100067235512366) (lf 12684992683))) (node (node (lf 783713206178758790) (lf 3825655861) (lf 15906726061) (lf 783713206178758790)) (node (lf 120409073885339) (lf 1745101) (lf 3260709) (lf 120409073885339)) (node (lf 100616656707719) (lf 663625) (lf 3391851) (lf 100616656707719)) (node (lf 96768768688294) (lf 120410684874907) (lf 1753174) (lf 96768768688294)))) (node (node (node (lf 1543626759) (lf 32439284441139) (lf 778271) (lf 1543626759)) (node (lf 86321931657363) (lf 11584834534455804051498) (lf 133605831098546) (lf 86321931657363)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 3359035) (lf 8117414155484147122316)) (node (lf 15637881001) (lf 1089988771796639890) (lf 3219847) (lf 15637881001))) (node (node (lf 2885902347) (lf 837769598330101906) (lf 127558852821190) (lf 2885902347)) (node (lf 1253401) (lf 4094074909) (lf 1810621) (lf 1253401)) (node (lf 2214846493) (lf 128656552321162) (lf 3293509) (lf 2214846493)) (node (lf 129205167038635) (lf 48934106488855) (lf 100065759117336) (lf 129205167038635))) (node (node (lf 3154239499) (lf 11437260579666835947558) (lf 130307900334283) (lf 3154239499)) (node (lf 32437673615371) (lf 4228309023) (lf 3383707) (lf 32437673615371)) (node (lf 12081004712) (lf 5436432399) (lf 3277149) (lf 12081004712)) (node (lf 15906349229) (lf 12691760790363645214744) (lf 1425454) (lf 15906349229))) (node (node (lf 7674566190327676371080) (lf 3825655849) (lf 202317388120144) (lf 7674566190327676371080)) (node (lf 120407194820747) (lf 6912811079) (lf 3211559) (lf 120407194820747)) (node (lf 127005875364007) (lf 50033618231379) (lf 3342701) (lf 127005875364007)) (node (lf 96218677297294) (lf 120410617757850) (lf 1884262) (lf 96218677297294)))) (node (node (node (lf 4765048839) (lf 63225610002451) (lf 194621209362531) (lf 4765048839)) (node (lf 954862087519248530) (lf 103916399648923) (lf 1675403390463148084) (lf 954862087519248530)) (node (lf 18144022421519) (lf 15638012041) (lf 3277117) (lf 18144022421519)) (node (lf 32438747504683) (lf 7852466261) (lf 3408255) (lf 32438747504683))) (node (node (lf 10403045515) (lf 7852171315) (lf 1908841) (lf 10403045515)) (node (lf 119309428072601) (lf 12685107381) (lf 3162371) (lf 119309428072601)) (node (lf 2214830097) (lf 6241787981) (lf 3408207) (lf 2214830097)) (node (lf 129205167022219) (lf 12617996333166656798742) (lf 95668115193886) (lf 129205167022219))) (node (node (lf 96216999387275) (lf 101717107957927) (lf 129758144512170) (lf 96216999387275)) (node (lf 87421711769747) (lf 3825606689) (lf 3440927) (lf 87421711769747)) (node (lf 56628540203047) (lf 6375956495) (lf 3162467) (lf 56628540203047)) (node (lf 25841409253391) (lf 119311240331416) (lf 119858981978166) (lf 25841409253391))) (node (node (lf 1204243) (lf 466969) (lf 1990771) (lf 1204243)) (node (lf 6862900449933387776138) (lf 56630687883271) (lf 3408175) (lf 6862900449933387776138)) (node (lf 1035923583082487942) (lf 50033618214931) (lf 3457393) (lf 1035923583082487942)) (node (lf 3288719401) (lf 121510733455517) (lf 3288719401) (lf 3288719401)))) (node (node (node (lf 13355835527) (lf 100617462112403) (lf 16242229475) (lf 13355835527)) (node (lf 30238650327059) (lf 103366643826858) (lf 7852597305) (lf 30238650327059)) (node (lf 86441664369572614550765582) (lf 7181393995) (lf 3473729) (lf 86441664369572614550765582)) (node (lf 58827026554891) (lf 16443416787) (lf 3539327) (lf 58827026554891))) (node (node (lf 13624369291) (lf 7852236853) (lf 860201) (lf 13624369291)) (node (lf 972878685320454280) (lf 12685058205) (lf 3293443) (lf 972878685320454280)) (node (lf 88521357631633) (lf 14832738507) (lf 3342675) (lf 88521357631633)) (node (lf 4094009387) (lf 118761685926086) (lf 1294366) (lf 4094009387))) (node (node (lf 96217938911371) (lf 101167352135846) (lf 7315742797) (lf 96217938911371)) (node (lf 102814874558611) (lf 1441185969377509408) (lf 3178785) (lf 102814874558611)) (node (lf 10847144912192706764806) (lf 1504253957957533710) (lf 3408231) (lf 10847144912192706764806)) (node (lf 11142112669538808283150) (lf 12765570287955625001034) (lf 1523770) (lf 11142112669538808283150))) (node (node (lf 5570224147) (lf 101717040857256) (lf 1666395641519685682) (lf 5570224147)) (node (lf 85837127663781805736280084) (lf 127008023044231) (lf 3522863) (lf 85837127663781805736280084)) (node (lf 3825606697) (lf 120410953392339) (lf 3228021) (lf 3825606697)) (node (lf 401453) (lf 14832803997) (lf 401453) (lf 401453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7f62d481fd0b9d 0x17ba2fbc31105d1 0x165428d45f98872 0xb24069811a8bf7) (w 0x148e26685228bfb 0x136c16f84cb0a41 0x17fe2c585888a43 0x162c2ba46018a3a)) (q (w 0x177a2bac4750b12 0x106c217458981a6 0x18161e982e88c07 0x181e16382c50b8d) (w 0x12d2304c4390941 0x161a267c4cf0b26 0x16542c9460b8b2a 0x143e2ca850e8c1b))) (q (q (w 0x10ac307c4c90ac5 0x183630685868c23 0x182c2824613896a 0x18560c384408c17) (w 0x15ca30bc33d0bed 0x133426e46198b2a 0x13942c2856c8c37 0x6cc0f7456d88c6)) (q (w 0x187e0ab81d88c3b 0x9722bac5750c11 0x8a414f46218452 0x18960fd82de8c47) (w 0x167a313c59d0969 0x137626e84b5099a 0x136627d857909b1 0x96a314c0d30239)))) (q (q (q (w 0x18ae0b48433031e 0x16a2316c19d03b5 0xb0c2e4462f8266 0x5c421945c9858e) (w 0x18ce116800a8c63 0x864271858d0a01 0x9b41274219828e 0xc2418883c28a03)) (q (w 0x136626c811c8c6b 0x146a31bc241045d 0x5bc21846398a1e 0x18f615e82a08c77) (w 0x171c31fc05f0015 0x190616182dc8b8f 0x14ea29cc5790a71 0x13f627e853b8aaa))) (q (q (w 0x1442284c4c70a11 0x166425a46438b22 0x18161e886048b33 0x179a322c4c909f5) (w 0x165428246478816 0x150e2c585428a0b 0x135a2a0c5950a81 0x13e40ee44d78a12)) (q (w 0x13ec2bc859a8b2b 0x13fa27dc1dd096a 0x5bc13144ff899a 0x192e1fc82e88c93) (w 0x1762265c4cb09b5 0x149c17044db84da 0x51c26184ea8c9b 0x13ae16285b88987))))) (q (q (q (q (w 0xa7a327c0e90249 0x4aa328c2a1007a 0x3a4005465381e2 0x6cc0f3465581da) (w 0x196602f812a8caf 0x6cc22c465b81da 0x15b62b681468cbb 0x115a283c6430a0d)) (q (w 0x3ac09246438836 0x15262c885488cbf 0x198626385610851 0x164a331c16f03dd) (w 0x164e25a82dd0bf6 0x16de16482c70b6d 0x47a2fdc4390851 0x17c2290c2c90a42))) (q (q (w 0x6c40f546658826 0xf441c183c08ccf 0x16762aa859c8cd3 0x972335c4dd023d) (w 0x13242bb466d844e 0xa0c0a582808cdf 0xa0e20785be8503 0x17aa207c58b0af9)) (q (w 0xe4036457d880e 0x4f409240338066 0x5240a6827e8ce3 0x19d606b81248ce7) (w 0x129a18cc18f0631 0x91c15046778b0e 0x18e414846798482 0x53a33ec2db0cf7)))) (q (q (q (w 0x163425b467f8312 0x51c00184e30d03 0x67e0cc819f0d07 0x93a342c5910af5) (w 0x16442af460b8c16 0x15ee240842b0af6 0xa12cc20d04b1 0x2a25bc4b9096e)) (q (w 0x7140dd44b981d6 0x1a1e31c82928377 0x1a2625982150529 0x10aa266c4cd0a29) (w 0x1324285451582ae 0xf401f845a8d17 0xe401d845a8d1b 0x1a4613682de8d1f))) (q (q (w 0x14d2349c439094d 0x147a29ac4750c32 0xab433e44c98992 0x13242bb451f8966) (w 0x141e283824e8993 0xfa41fac3f50c95 0x15a62bc85688aef 0x15e60e381cb03d5)) (q (w 0x158a30cc18103d5 0x10ac12785638d16 0x854148464b8966 0x1a2e0ce844a8cfb) (w 0xa3a34ac5910acd 0xd4c2154697899a 0x131c2b38561089a 0x77c27b84f9098a)))))) (q (q (q (q (q (w 0x77e2598413033a 0xf121a9c58b0ac1 0xe8c17444c58042 0xd1431a83c1098f) (w 0x13e618583c089ef 0x4aa2b0c33f07d5 0x534105456781d6 0x10a42b182528417)) (q (w 0x162e0da81ee8ac7 0x5da31ac5690895 0x98c34cc25d0306 0x1a7609280870d37) (w 0xb8400186810a4d 0x83c10986828a4f 0x1a7e02a81268d03 0x98a350c4110915))) (q (q (w 0x8a415246a38452 0x1a9e18583008d4b 0xfb2354c3850781 0xf0a355c3f9064a) (w 0x19ec32046ad8c0a 0x13e41e2467b855a 0x15862b083ee89f3 0x972357c229091d)) (q (w 0x183425246b1843e 0x15242cb44a5896a 0x1ace25a83df0c1b 0x1ad618e83210a4d) (w 0xfac1f4803f065d 0x914242849c8d6f 0x113414684808d73 0xddc1b78526851b)))) (q (q (q (w 0xc7c06383e28d77 0x1afe09f81288d7b 0x129a30cc61903dd 0x119422a46c184ee) (w 0x1b160a081288d87 0x1232363c2290915 0x1512364c491041a 0x17f22cec4b50b3a)) (q (w 0x165c25a45fd89ba 0x59c13d82608b2f 0x14c629882e08d97 0x1512366c12d0249) (w 0x13342cf45458aaa 0x143214ac4b5052a 0x9442cf850d8a4a 0x2741388525896a))) (q (q (w 0x184e309860884e3 0x46a367c2f10765 0x10e421246d18152 0x1b560c482608da7) (w 0x10d2295c52b05c1 0x165a30ac42f0c2a 0xa4c288c5110b22 0x1b66012806e8daf)) (q (w 0x152a297c52f05c1 0x3d41f7454b8aaa 0x166e2cd84b48aab 0xcb236dc0a904a1) (w 0x1b7622b84550082 0xf82288c5110521 0x324306c4b50c1a 0x162e02f858a8dbf))))) (q (q (q (q (w 0x1b42370c2c50a01 0x12fc00146d1859e 0x13062608002897f 0xa25dc4bb0005) (w 0x138c0a34003897a 0x138e2728146897b 0x51a272c4e7028d 0x14a4170414789d2)) (q (w 0xb8629682e089cf 0x135225ac59f0969 0x16342ab44d58b22 0x14a62c6853289d3) (w 0x12ea276c58d09d9 0x163c27344bb8b1e 0x14b62c2857e89cf 0x138a001c5850005))) (q (q (w 0x161429544e38b0a 0x14ce2b885588a57 0xb82272c57109c9 0x154c29e42e18ae2) (w 0x12fe2a984be8a7b 0x1302297c5530a5d 0xe7c35c44c18a32 0x154e20686d08a33)) (q (w 0x14be1e583c90a5d 0xb6a2abc31f07c9 0x15242cb4559855a 0x15fe18f86b28ae3) (w 0x140a2c2c4cf0a35 0xe7c2474503897e 0xbb4293439f8916 0x15c435e42ed85e6)))) (q (q (q (w 0x163e0b982608b1b 0x129a2c2c58505bd 0x8622c8c2df0c02 0x137408d421984ea) (w 0x167e1b4847289bb 0x1a82300c0490251 0xbfc1e246a1841a 0x1ae629182da8d67)) (q (w 0x4a235ec01d0015 0xdb41e046d180b2 0xb7c26484748dc7 0x1b9600f83c48993) (w 0x1b9e1ff840105d1 0x105c1bd853d0ab5 0x14f617f83c286f7 0x125a374c41b08a9))) (q (q (w 0x122211ec4a7047a 0x12821c0c4990702 0x126c245423d847a 0xcdc19a835a8933) (w 0x1bae1a0832e8943 0x1bb6072832b07d9 0xf0a377c34300dd 0xcd422346f185d6)) (q (w 0xbec1de43358676 0x10d418684308677 0x1bce07382a0877b 0x106c374833f0db9) (w 0xa8c12182308deb 0x89424546f7854a 0x38c15146f98936 0xe3a0dbc1b70df7))))))) (q (q (q (q (q (q (w 0x97237ec3ed0112 0xbec1e146ff810e 0x1c0e18d83ec8e03 0x53a382c22904b5) (w 0xfdc17447078576 0x13cc0d243f787f6 0x840ba41a589c6 0x8ca0bac431085e)) (q (w 0x13ce13182610482 0x2841dc470982e6 0xf40dc470b86f2 0x11a622a845b08d2) (w 0x17de1d183450bed 0xfaa37ec6fd07d1 0xc94361470d81c2 0xa8c04382308d87))) (q (q (w 0x103c23d470f853e 0x89c131447b8b32 0x1c4e01380be8e23 0x492367c3750d9d) (w 0x167436747158186 0x1b3e1c5848e8b3b 0x6e238bc2290541 0x146425841b98392)) (q (w 0x246048808c8393 0x130a38cc2e50805 0x47a38dc1ff0402 0xe241e0471d8152) (w 0xb8c17383d48e3f 0x1c8611682a487ab 0xe421c5c38b0e19 0xc4c30a470d8736)))) (q (q (q (w 0x18cc150442f885e 0x15d621c85748e47 0x1c96189818d0881 0x1852393c0c907c1) (w 0x136c25146158836 0x7b40b8841c8e53 0x12bc151472b8366 0x1cbe0d982a48e5b)) (q (w 0xf8a398c41b08b5 0x4b40944733863e 0x7cc0fb81468e6b 0xa8c12182a483e7) (w 0x90e07382a283ef 0x1cde1d2839b0911 0xa8a39cc05b03d9 0x106c39b473b8366))) (q (q (w 0x7b40dd81ee8e6f 0xfb404483e88377 0x1cfe0b284308e7b 0x19da3a0c31f0899) (w 0xd0419645418a82 0xa823a1c45b08ae 0x10e42c84745845a 0x20c088459183f6)) (q (w 0x7c1e14083821a 0x1d260b281e68e8f 0x1d2e1518087053d 0x31e06384090239) (w 0xfaa3a6c3f507d5 0x1d3e2b082e90746 0x1d461e283c10616 0x2c2be838701d6))))) (q (q (q (q (w 0xa0c02f80610c8e 0x6ec1f384c481d7 0xc94005812b01e2 0x15f43238567064e) (w 0x15dc2be47538506 0x1a1e34386408eab 0x7bc0f88195055a 0x1d5e09684b303da)) (q (w 0x4b425981f10cf5 0x144c28485008cf7 0x19ec0f581950d12 0x5440b685d9042a) (w 0xe142f987570a03 0x16d400581290eaa 0x3c406e80ef0bbe 0x191c2b384b30186))) (q (q (w 0x144e14180eb0afa 0x15f41f683f50af9 0x144e07587530a26 0x144c174837f0e99) (w 0x4a233dc6470afa 0x16d400584c50eae 0x3c406e80ef0bbe 0xba41bf867b0186)) (q (w 0x15f432385670a26 0x8a289c28301d6 0xe1418a85f30a02 0xbf409483c50786) (w 0x3bc2ef85b50016 0x12cc06180f101ba 0x3ac2be86470ace 0xa0c09585130506)))) (q (q (q (w 0x1c341e140eb81d6 0x14060948282862b 0xf04289c30b0605 0x19ee1c38567878a) (w 0x8542f98385091d 0x9142474689841a 0x1a0a122c3850912 0x8bc247474d837e)) (q (w 0x1bda122c385048a 0x3bc25c46f78362 0x1d4e2be82830973 0x19023aac16f04c1) (w 0x12fa320c2ad026e 0xb6414981f30336 0x84c1078523099a 0x12cc215864b0aca))) (q (q (w 0x141c14841f382ae 0x55c0f984110d12 0xbac17f84db0bde 0x3ac2e784b3078a) (w 0x7ce00685d90c8e 0x83410a82630bb1 0x17cc28d850f0522 0xf140fc83850c82)) (q (w 0x7400f82ad0b52 0x1d4c2ef85b500b2 0x12cc06180f101ba 0x191c07585cf0506) (w 0x15f41418501024a 0x116c0dc84548527 0x60c119825c8373 0x5de27981770296)))))) (q (q (q (q (q (w 0x140607581fb0b9d 0x11fa283c2770b21 0x13fc0ec447f8d0a 0x190610a824e8acb) (w 0xc36189830d0785 0x8542f9838503e5 0xb7428d850f0522 0xa4c09684b3055a)) (q (w 0x3c42ef87530186 0xa0c2be80dd0b6a 0xa0c0958501049a 0x113434a855e83e7) (w 0x104c1ac83570856 0x13141c285f303be 0x3ac2e7857d02a2 0x834132851e83bf))) (q (q (w 0xa4c096826304c2 0x107c07581b886af 0xd5c0b984c5070a 0x77a0dcc57d0bbe) (w 0xf9c0dc85f1033a 0xd5c0b984c50bde 0x177c2da81f30bb2 0x1d4c06180eb0b9e)) (q (w 0x4ac07780dd01e2 0x1a4a0dcc57d0506 0x77e259826d0c16 0xf141e0801f0a25) (w 0x5dc00e84f283e7 0xd5e1e386f082ef 0x183c21c81df0852 0x12cc136824f0a16)))) (q (q (q (w 0x8542e785ef02ae 0x3ac1c381770bb2 0x6e40f983850be6 0x17620bbc5df0afa) (w 0x164405b826d04c2 0x7c1e183c707ae 0xfb401d800b003a 0x4b425982e307f2)) (q (w 0x17bc07585cf0246 0xa0c0f9838706fe 0x77e2be81b90526 0x1ab41f683fd0289) (w 0x1402c801f065e 0xa4c14181b90246 0xfb21acc1df0afa 0x2c01d80390e5a))) (q (q (w 0x7cc1c3812306b2 0x15f40dc82930506 0x141c2d8417782ee 0x7c1e186ad078e) (w 0x4b4259868f0016 0xe1c2f780eb0b9e 0xa4c0f98385083e 0x5dc0ef857d0372)) (q (w 0x7400f843481d7 0xf141c2842082ef 0x1d3a0efc01f02ee 0xd661e283c105f6) (w 0xff417d86ad0289 0x15407583f507f2 0xa0c149812307da 0xfe60dc803b0afa))))) (q (q (q (q (w 0x1aac219830d05d1 0x2c00e801f03be 0xfe41ac837f070e 0x6e4091857d01d6) (w 0xfb2075c2930506 0xe741f641b987fa 0x191a0efc555071e 0xe741c740eb81d6)) (q (w 0xa4e0ab85ee8507 0xc3622b834108b5 0xd0602580530b49 0x11d21acc2f106bd) (w 0xa4c2ec437f86d2 0x10a61b485a887f3 0x12d204dc09b0a41 0x12fc27a442b8d2e))) (q (q (w 0x4a20d1c1a30967 0xdc03144f580c2 0x79c01b86bc8a03 0xa8c3a5850783d6) (w 0x13ae16484ea8a17 0x16fa287c16d04c5 0x3a409545138592 0xa940e382a08a3f)) (q (w 0x15561de83008a43 0x157e13180870249 0x10c22bec41b0869 0x91c14f45918836) (w 0x6240c181e68c17 0x5060a086d08c8f 0x1c3a325c2eb0869 0x158419746898576)))) (q (q (q (w 0xb0c2ef456187de 0x1a5e13182270d27 0x9e42e48521029d 0x148634b825704f6) (w 0x147e15281e30a3d 0x6ac35ec46708ad 0x148428f86928e1f 0x147e289869704ae)) (q (w 0xa8a290c0610255 0x18fa2bcc1a90af2 0x1a5e095863f80c2 0x173a28fc51f0a26) (w 0x147e28f872d858e 0x147c3a7c2c50bb1 0x182e120860a8a3f 0x7960c4818303c9))) (q (q (w 0x1d3c3a9c16d03dd 0x1d6632a85de8eaf 0x144c28f82c30eae 0x1d5c03087588eaf) (w 0x1cb4289851f0586 0x1d6e030800a8eaf 0x1cb23aec27b029d 0x9ec3ab814f0352)) (q (w 0x7b23afc74f04f2 0x1d7c2e4816d00c2 0x9e413d814f038a 0x1d643ab85130e9e) (w 0x147e161851f0a26 0x1960f9816f00c9 0x5122e4c2c30eb1 0xc7c1ad47578a3e)))))))) (q (q (q (q (q (q (q (w 0x1d861c485668ebf 0x1d8e26280210629 0x1d96131829b03dd 0x3b43a7800b02da) (w 0x1d9e349863f0256 0x89c13181e30549 0x1da416285a68ed3 0x1d9c074812b00ba)) (q (w 0xe1c2b047678d26 0x1d9c03487568ed3 0x2c388874e8eaf 0x36c290812b03c6) (w 0x1d5e34981b10eae 0x74c03082c50b8d 0x193c3ad81288b8f 0x1d5e34981b10eae))) (q (q (w 0x171c0f2860b04f9 0x9f628f86930eae 0x9f400580610ea5 0x9f634987570cb6) (w 0xa0400380650e21 0x4ac32d876700d2 0x147c13e869301d2 0x19404582a480cb)) (q (w 0x1a4c3ab827d01d2 0x15402c800a80cb 0x196032872c80d3 0x1d0a13ec679029d) (w 0x58c39c42818366 0x16c02b800a8a3f 0x115c02084548b8f 0x1d0e21c84708cf3)))) (q (q (q (w 0x90a3a9c0290175 0x14a425e4243857a 0x3de01f80f68a53 0x63c3abc3130881) (w 0x1dae0ce84488ecf 0x180e189830b0c05 0x1db6218818f04c1 0x3ea3b7c2210931)) (q (w 0x18442cd4771807e 0xf342d846118826 0xf0a3bac5e70ee7 0x61c0f647778606) (w 0x19540954187831a 0x18be31785be8ef3 0x18a23bdc0930181 0x103438544098812))) (q (q (w 0x1036206871c8c53 0x1672384c0070e11 0xb2c204459d880e 0x1026167840c8597) (w 0x15fa206c0090ded 0x5b4279457f880e 0x1c2e20984268def 0x1c7621883bd0881)) (q (w 0x2a37fc6ff0249 0x10d23bec26102da 0x19412e45558aaa 0x87610e814e8eff) (w 0x1222272c4e50a2d 0x39c1f64517870a 0x1e0e336877c8f03 0x59e0b3821d04b9))))) (q (q (q (q (w 0x131a3c2c7110015 0x131e1e083c50616 0x1c1a3c3c01d04c1 0x1e1c0054707856e) (w 0x96e0b7825a8f13 0x97413081690439 0x1e3607985068f17 0x53a3c7c21504a1)) (q (w 0xa82305c60b0c8e 0x14ec1b04791856e 0xc7c2f547938c4e 0x158e0ab85628f2b) (w 0x1d7a320c2c30c81 0x101c2ab475f880e 0x76c27e835c8aaf 0x15962b284b489fb))) (q (q (w 0x94a3a8c3850ea1 0xb0c28847978152 0x109c24886a08a23 0x14241a984a30dc2) (w 0x6bc35e45ff8bfe 0x1af60d786228d43 0xb723ccc0530b7d 0xc7c2fa479b83f6)) (q (w 0x1e761af835d05e2 0x18b42ee81570be9 0x624104479f83ba 0x1bc0c582088f43) (w 0x9b42c247a380e2 0x1e96114848c8b0b 0x4323d3c08b0781 0x3ac26747a987e2)))) (q (q (q (w 0x1eb628686e08f57 0x4923d7c7ab0a35 0x1c6c2c147b181b6 0x1ed6195845a8f67) (w 0x57a3dbc1530dc1 0x1ee60ec81db0022 0x5bc38e818f0ea9 0x1ebc16f463b8c76)) (q (w 0x1ef600a815c8f77 0x1efe21881870e39 0x9a613782690985 0x9be25e84ed0f71) (w 0x49a300c6010c59 0xcdc23747b980ba 0x10d40bb8300866f 0x15c33347c1877a))) (q (q (w 0x11262b484488ccf 0x12da3e1c1e30ef1 0x80c1bf47c5819e 0x123c1cf838c86ff) (w 0xe7e05284b6871b 0x12f20f4c19503d1 0x157420a47c789da 0x19f6161867c8f93)) (q (w 0x12f43e2c0cb0f89 0xe7e04f839e8f97 0x10ae161819d0855 0x1daa3e6c51b05b1) (w 0x106c2aa476b88c2 0x97e0a8825e8f9f 0x125a3b7c41b0edd 0x125e25184a7072e)))))) (q (q (q (q (q (w 0x180627f82c30c01 0x133a3e8c0530595 0x8ac36747d38586 0x1a2e18f868a8d9f) (w 0x1bea10dc5030435 0x134c06a45038362 0x7b42e740038006 0x7c4024815103aa)) (q (w 0x756040821a81ab 0x12f210dc4e50565 0x9dc2d742b384ce 0x7ec2c944d384da) (w 0x13ee0ab84fa89cb 0x1baa2d7c26d0b4d 0x982020c04108a2 0x77416f815104ca))) (q (q (w 0x31e26580c688a3 0x432375c1ad0545 0x8743c846fb808a 0xb0437d47d5829e) (w 0xd3404187708df7 0x1dc604980b88107 0x1c4a3ebc2bb0d79 0x1344056471384f6)) (q (w 0x9e4110825c815b 0x1f660fd858489a3 0x38c3edc0df0015 0x192e208864a8fbb) (w 0x1442041c0830219 0xbc436947df842a 0x10740b9800a8fc3 0x1f9613f80be8fc7)))) (q (q (q (w 0x15ee17884130af5 0x53a1b8c3710a4d 0x55c38541c5838a 0xf761ee84808fcf) (w 0x19da3f4c0db0545 0xc2c1eb4677899e 0x19da3f5c3c1078a 0x13640ed47ed8872)) (q (w 0x4a406c878889b3 0x3bc09347ef824a 0x163c005412780aa 0x1a603481288b1f) (w 0x4923f8c3850dc9 0xb0c14847f381b2 0xa3e161828e8523 0xd62316c2c30c59))) (q (q (w 0xb3427d43598816 0x13ee16687d88817 0x1e7a14ac2c30529 0xb342b1479f8586) (w 0x1016202879c8ac7 0x1b5a2c2c2c50b09 0x101c3c946d78586 0x1e7620d84888f27)) (q (w 0x1e3a3cbc2cf0f2d 0xb1c312478f8586 0x1b6e16786da8c4b 0x77a203c4070e65) (w 0x1d8c3bc41df8076 0xc52091c12301e2 0x1e2218ac6e5003e 0x49409480370dfe))))) (q (q (q (q (w 0x77e00481de8dff 0x195a399c2f10bd9 0x89c005465782c2 0x5b402f87788ec7) (w 0x19411382610efa 0x32420340658efe 0x1dfe1c283e88ef3 0xba23c4c4ff0c59)) (q (w 0x1d0c2f6433b8676 0x1f6620987e08bdb 0x53a3e8c7d10b7d 0x1e5422547e18352) (w 0x1fd60fd81d88897 0x1a6611486990d45 0x1b123fbc2270d35 0x22c27946c580ba))) (q (q (w 0xaec3ea47f984c6 0x1740a247fb8546 0x5840f28704828b 0xadc15d8037029e) (w 0x8a40d88623054a 0xade02a812a83cb 0x6b63fd81ad0fa9 0x2e215dc7630541)) (q (w 0x53a3eac08f0286 0x1bec08587fb857e 0x23c01380290dce 0x1ece3d984968ffb) (w 0x1ed23f5c0af0fd5 0x89c15247b5836a 0xff41f547ff8366 0xaee15e82ba9003)))) (q (q (q (w 0xe44172839b0eed 0x1dde3ff800a85cb 0x972172c2e50acd 0xc3c05e48038116) (w 0x22424740bd8616 0xe8c1e0430b810e 0x201620987408747 0xf0a1b8c37906e1)) (q (w 0x1c18a43798042 0x201e0d882a4862b 0x11c2404c3a10175 0x80c2cf447183f6) (w 0x2fc12480968b3f 0x4bc2d140978176 0x34c1f045a38266 0x4fc2d443e181d6))) (q (q (w 0x101c07585709017 0x16ae09885aa8ae3 0x20362d881390b51 0x16aa36cc7470db1) (w 0x19d403445ab825e 0x1f463e885ea901f 0x17c2408c2fd0d59 0x204e2f583f10afe)) (q (w 0x1de62f887790b69 0xf041b682c31025 0x16d409785be9027 0x205e04780ba902b) (w 0x86240cc4ad0de9 0xb6c11d807904da 0x148c0de80ff0e4e 0x1b5c2c984d50a92))))))) (q (q (q (q (q (q (w 0xab42cb84b50a22 0x11dc1f885b50192 0x1eca03cc0eb0586 0xb6c16f82a90bf2) (w 0x4f43f740ff8586 0x99426d82770b62 0x133c291858701fe 0x11dc38f8819096a)) (q (w 0x3fe07588130586 0x152410cc6e307c1 0x1e407f85bf0b2e 0x1e607582c307e2) (w 0x106c1a583810805 0x1e42f540ff8dea 0x8ee171871880f3 0x3ac16186df0b69))) (q (q (w 0x1a638f806887c3 0x16a403482190b7d 0x15cc2a585f906fe 0xfc440c84cf0c4e) (w 0x1e409688130586 0xb62034c5eb01d6 0x18dc3bd407983f6 0x15243bc4219845e)) (q (w 0x3ac16183f10b2e 0x184c3648510845f 0x17bc06482ad06da 0x3ac16185b507c2) (w 0xf1c1f8822f01fe 0x131a117c5eb00d2 0xf861f8857f06da 0x17ba263c5f10586)))) (q (q (q (w 0x9dc26386030fda 0xb0c37386050b62 0x8bc2008069078e 0x164a034c5eb01d6) (w 0x4d42d9422f81d6 0x1a62263c5ab0b5a 0x1e6a1bcc6a306f2 0x8943f044cf858e)) (q (w 0x164e281872289ab 0x135615184d50541 0x1a8a2d5c1710e71 0xf43ed463782e6) (w 0x19c234cc6230e2e 0xbfc31846c981b6 0xbfc0b884348c63 0x140c3ed8592886b))) (q (q (w 0x7ec029809a8b27 0x176426d85bf0b62 0x16fc2d8813101d6 0x1b7e06d85208137) (w 0xe8a371c1b10015 0xa9c28543a3873a 0x1614285c2db03e2 0x197238cc0eb04da)) (q (w 0x17fa1a5c34b067e 0xea43d245ff84da 0x1a42ef439d873a 0x13ee07584fa8753) (w 0x104438c81950e81 0x166c24485230ad2 0x3ac2bf836d096a 0x13ec2e784a90be2))))) (q (q (q (q (w 0x1c54203471987e2 0x3ac1f885970a92 0x1c6409685f10e2b 0x16fa38cc3a90bd6) (w 0x3ac2da85f10b1a 0x17641f887190bd6 0x10e42ff458d8e9e 0x16cc09b85a48e33)) (q (w 0x14740ab85fe8b67 0x9b431285ef0bf2 0x142c16f451d8bb2 0x5043ac81248a17) (w 0x4d409b85b10b52 0x147440a812d0b6a 0x100c1a585cf00d2 0xea42c680ff0746))) (q (q (w 0x17ac1f085f080d3 0xcec1e9809a8747 0x17c42bf871506da 0x173c09683f10bd6) (w 0x14c38c85948137 0x17bc2df815703f6 0x18c4189853c8677 0x13ec2e743138b26)) (q (w 0x176415e86e70626 0xe8a1f0c0690752 0x173a2bfc0690802 0x6dc196865d0a3a) (w 0xaf420083e10afe 0xf8625680690752 0x1bd437383130135 0xaf425683ff0802)))) (q (q (q (w 0x26e03483e10752 0xcb432e833b0b9d 0x176404d83a3036e 0x12b41f0812d0f62) (w 0x1a41d482bd0802 0x12b4196865c8137 0x6de15e84010a06 0x181c27586df0b25)) (q (w 0xea403482bd0136 0x26e075860c80d3 0x51609281450255 0xc4e38b803d0c45) (w 0x10741c486370015 0x12a432886c70f4a 0x1a41d48229095e 0xde61eb83788677))) (q (q (w 0xde4268875d04b9 0x8ec07f84030696 0xcec3eb839d0452 0x16fa07fc0690752) (w 0x18bc1a081fb09b2 0x1e8400d801d00da 0x6542db85cf0d46 0x36c08081030c42)) (q (w 0x1c5c34c86230186 0x1f5c07f82bd036e 0x3ac034833b0752 0x1a62d185b28037) (w 0x47a07fc0eb0235 0x3ac1d9410181d6 0x46e075811c8207 0xf8a08ec0eb0241)))))) (q (q (q (q (q (w 0x3ac1ef411f81d6 0x6de07583b68243 0xed211dc0eb0771 0x3ac1f2433b81d6) (w 0xd2e075835c8683 0xd6a1aec0eb06bd 0x3ac1b0435b81d6 0xd86075866a86bf)) (q (w 0x9c21bcc0eb0a49 0x3ac252427181d6 0xe8e07584b4873b 0x165a1d4c0eb0b31) (w 0x3ac31343b381d6 0xede075859a876b 0x137214ac0eb0529 0x3ac25043b981d6))) (q (q (w 0xf7e07587d287af 0x11ea1f0c0eb0c21 0x3ac30943e381d6 0x100607584fc87cb) (w 0x1612201c0eb0a21 0x3ac215447b81d6 0x128607585648857 0x1b5a205c0eb0815)) (q (w 0x3ac27244a581d6 0x12b607587de8953 0x19da257c0eb0fd9 0x3ac2fe44b581d6) (w 0x31e06383b481d7 0x6da268c1eb0b9d 0x740bc44d98a8a 0xc7c20285e889bb)))) (q (q (q (w 0x13960218108880b 0x994275c7550b9d 0x1082267c4cf05b6 0x16ac0f385550356) (w 0x5f40ec44fd840a 0x540be874c8a07 0x7740ed807b005e 0x186c27f81010236)) (q (w 0x67423140158472 0x5f6281826e8203 0x148c16f801505b9 0x148c27f8450802b) (w 0x99c15482d88473 0x65c0cd84bf028e 0x7740ed815302aa 0x1146162852309fe))) (q (q (w 0x302281c0530239 0xed2288c1090bee 0x149608e851d8996 0x159605d85f700e9) (w 0x1f322bfc34708b1 0x6cc30c45858f56 0x12a616384a88b1b 0xd022cac19d0529)) (q (w 0x18640a745978a92 0x9822ccc1b10af2 0x48e07486210246 0xd022cdc27904b9) (w 0x12c20045a386ea 0x6b607681ac8803 0x1e7c2f0840b0ba9 0x16de1ba823a8b67))))) (q (q (q (q (w 0x17a62ef85590b69 0x17f622a833d0db9 0xeda2ffc1b30a15 0xec41af46078cde) (w 0x1eea306c53b023a 0x10141a5461183f6 0x11fe23f83b2880b 0xd0408e83550475)) (q (w 0x189635c83a28c27 0x422313c635076d 0x5341044635811e 0x14c08d42098296) (w 0x19462b483b68c6f 0x13760f584dd03cd 0x8a32ec53b0769 0xc7c313466b804a))) (q (q (w 0x19de1ba85568c4f 0x171235cc5d70bba 0x16f62de85c30cee 0x170e1b383650a61) (w 0x5e60f7861902f1 0x136617884d90769 0x3de1f480f707d5 0x11322e2c5130765)) (q (w 0x144c3dd46198ca2 0xa5610a82948ca3 0x6dc11d839306f9 0xaac3e5811a86fb) (w 0x186c052826704d6 0xe8c1b087bb045e 0xa4415484bc84cf 0xaca1c9c119073e)))) (q (q (q (w 0xe4c1dc83790f8a 0xace1d184cd0d02 0xaac135804d00a2 0x146c16e82df04ce) (w 0xa1c16d42678f56 0x5fe0bd817f049e 0x1bba167c2cf0b7d 0xff43c042dd867a)) (q (w 0x19de0a187528727 0x41a363c2bd0fd1 0x14c1af46d781be 0x16c409885be8dbf) (w 0x199633285ee8ddf 0x15fa2dbc2f10b6d 0xb1c1da433d867a 0x1bd60d984568aff))) (q (q (w 0x9f2165c51d0595 0xb3c292427d8306 0x2740db42cf8226 0x6de2a183a8813b) (w 0x1a8a292c0210d45 0x71c13e4543803a 0x97413187170d4a 0xa643c641c78452)) (q (w 0xa660a6868884fb 0xcba344c8011029 0x1bca197c0470086 0x9e435846a5857a) (w 0x1bce00387f68d63 0x187a33dc0070cf5 0xb8c40842cd859a 0x156616185588c3f))))))))) (q (q (q (q (q (q (q (q (w 0x1a7238ac2c70fe9 0xb0c075469d800e 0xb0e076859881d7 0x52080c1c10201) (w 0xb1c11c40158592 0x7ae0d981ea8473 0x77a091c1230dfd 0x17c16141df81ea)) (q (w 0x37606e86708587 0x16e207ac0f5100d 0x1c0c1a542c984da 0xac00881d48b33) (w 0x154c3cb86db055e 0x186c28682db0812 0x3543cb40118a46 0xabe06485b483ab))) (q (q (w 0x10141ae87330bc9 0x48406187a8880b 0xaf42c945e58682 0x1cfc0c687488b27) (w 0x155e06985568e2f 0x123a0d5c1ab09b9 0x1b5226ec389045a 0xdc07d46d58302)) (q (w 0x1c7e01d83308e33 0x18e003800900c5 0x1c8e096810d1029 0x18da393c5f90e51) (w 0x169231bc3b50996 0x181440b47298406 0x1ce6101822e8e67 0x58432b81890e09)))) (q (q (q (w 0x40e178810282c3 0xa0e1f6828307dd 0x107c240820d0c91 0x17021f7c4770822) (w 0x16a22e0c5db0152 0x53a09bc5b5026e 0x7ba32bc205040e 0x23c36b470582e2)) (q (w 0x10e429a83588daf 0xbc405485628a6b 0x177634885dc8ac7 0x2ea348c31f0695) (w 0x1832124c0bf0492 0x674252460d8996 0x21c04281088e9b 0xbcc1be42338466))) (q (q (w 0x15fc306859685e7 0x14c289831f0b8a 0x32415684a486fb 0x129600387608193) (w 0xcce1998339088d 0xc2a115c22b0c91 0x1db438e45978836 0xbec30183c28e9f)) (q (w 0x1d4e09a85b485f7 0x1d862f184130bc1 0xd7a3b6c19d0599 0x6dc11d435f8a76) (w 0x12d41d78252836f 0x109c20c855d04d2 0xe8c28683b70c1e 0x1cdc30182e884d3))))) (q (q (q (q (w 0x180e3038474875f 0x180a1cdc39b0175 0x1bda303c1fb0bf2 0x9e43b846f7800e) (w 0xe6e1d0839a84f3 0xb0408881d10961 0xe3404481c683a3 0x4a2357c2290d5e)) (q (w 0x7ec268405580aa 0x52c105473783e2 0x5dc0b887be8417 0x1d3e0b9874e82ef) (w 0x1c76218818f0e39 0x64618b81910881 0x143416f81d50811 0x4aa0eac5230c36))) (q (q (w 0xc5e030816d0eca 0x1ffc2c5875b0c39 0x2c03081ba8eb7 0x1dc63e182a48ecb) (w 0x188a2b8c5710be1 0x1fc1a04779857a 0xed42a580cd0772 0x1e0615386248ef7)) (q (w 0x2722b6c3390ad9 0x284309409d879a 0x904324437786ee 0x6340c084328483) (w 0xa7c0e5860a879b 0x184e0b781e704b6 0xdb41f6831b0519 0x1282146c80107fa)))) (q (q (q (w 0xedc307870b08da 0x197632e875e88db 0x1e3625182d708e9 0x2a2bec57d0be5) (w 0x1b423cdc0d901ae 0x1e54200479f825a 0x10a42f885a903fa 0x123c2f941fd8b9e)) (q (w 0x684191844c8803 0x123e39085f28343 0x1942252c4a50be5 0x302328c2c90e52) (w 0x3060c88441031e 0xd9c23a82d70969 0x63e3d58573087a 0x1682000c00105e5))) (q (q (w 0x16b2098c5a50262 0x4c609881390266 0x4ce06883210681 0x17ca066c0cd06ed) (w 0xe142f941398c86 0x88611085f285e7 0x17ca112c2250be5 0x122c2f943218936)) (q (w 0xe1624485f286ef 0x17ca21ec48d0be5 0x11dc24e441b8836 0x122631985f28883) (w 0x17ca210c4770841 0x120c2f94487890e 0x8c623b82308907 0xe3a1c8c4770721)))))) (q (q (q (q (q (w 0xe242f9438f88ee 0x121624285f28713 0x17ca114c2290be5 0x11dc20f422d845a) (w 0x122e35185f2883f 0x17ca1c0c3810be5 0x11dc384448d8dd2 0x127623b86fc8937)) (q (w 0x17ca2d0c6150be5 0x9142f9438b8716 0x13ce23b84f2848b 0x17ca206c4770819) (w 0x1aa42f945a58e8a 0x145e28b85f28b5b 0x17ca30ac6210be5 0x12642f946218c46))) (q (q (w 0x188e35e85f28933 0x17ca319c7510be5 0x1dbc2f946438df2 0xe361c685f28d47) (w 0x17ca354c7310be5 0x11dc0ef46bd8f3a 0x1b3e36785f283bf 0x1fe218ac4770629)) (q (w 0x11dc17246e988ee 0x7960f285f285cb 0x17ca185c30b0be5 0x1dfc2f9401b8036) (w 0xc4e18985f28df3 0x17ca34cc6990be5 0x11dc27e44d589aa 0x16462c885f289fb)))) (q (q (q (w 0x17ca2dec4770b79 0x11dc38641c7838e 0x150e2a185f28dfb 0xa62292c5250be5) (w 0x11dc141429988ee 0x164e2c985f28507 0x17ca119c4770465 0x5842f944dd89ba)) (q (w 0x1c263bc85f282c3 0x17ca17dc2fb0be5 0xebc2f945978b2e 0x11de23b86f6875f) (w 0x17ca115c22b0be5 0x1fc42f946af8d5e 0x17ce3e785f28def 0xdfa386c3750bd5))) (q (q (w 0x35c09b437f8bf2 0x1ca604d85ea8e43 0x10740d48643029d 0xa7a0f5c1eb0a0e) (w 0xb1439447318e0e 0xc5c2ec80c306da 0x1ca629080f1098a 0x14640a781cd0961)) (q (w 0x7843988297044a 0x1bf439483f103d6 0x840b183c3098a 0x1484078800702e2) (w 0x7c423d416380c2 0x4b42ec816303da 0x58e18b80610252 0x7862d286e30545))))) (q (q (q (q (w 0x3b40f5c1630015 0x9b4312429781d2 0x193c09684c5858a 0x14660f5874b054e) (w 0x146628c81b30be1 0x22c15082a70989 0x4141258098898b 0xf0404680b1074e)) (q (w 0x146c285408d8542 0x78c370826d0a0a 0x8b4210843102a2 0x13140f9808d041a) (w 0x110c327812d058a 0xa5c0f5812b0a32 0x193c09684c4811b 0x9b425a4099852e))) (q (q (w 0x10dc16283c1078e 0x2360f5808d0132 0x9940f187810539 0x19b403282270e22) (w 0x193c095812d0bb2 0xa5c0b1808d0016 0x6d40bc40658cb6 0xde2046c00500be)) (q (w 0x104c2244099842a 0xf842f040b1876e 0x10e438541058bc6 0x17843f385d482c7) (w 0x8542ca41798bc6 0x7ce028811c83d7 0x7b2059c0b300dd 0x89e0b2820700ba)))) (q (q (q (w 0x17a2125c36d0709 0xabc2f5429789b6 0x9443de824e853b 0xe163a985b0855f) (w 0x916122830b0c65 0x1c121d3c0ed0819 0x3a43be43e180c2 0x6cc3ad858b0c16)) (q (w 0x10c60b7863b0842 0x11260d983e10015 0x112421081770015 0xc0430580bc8893) (w 0x21438383cd028a 0x1cbc39d81e70d8e 0x3a42aa84210366 0x10c41d38449000e))) (q (q (w 0x1c1c3a540bd8b9e 0x5140f1812a828b 0x5940b8800b01d2 0x173c21883a7017a) (w 0x51613682da817b 0x1bfa0f1c37508fd 0x8bc03c812d04ca 0x422180c7af03f6)) (q (w 0x139201ac035007e 0xd440a403f8286 0xe4400d4035825a 0x1b6a0a1c2e707f6) (w 0x1c5c0a743a789b6 0x106c0d986430d42 0x1ddc079800a87f7 0x46a218c16d0f6a))))))) (q (q (q (q (q (q (w 0x12c2068c04d01a2 0x53a1d2c3a507fe 0x6cc2c6857903ee 0x2461c1809087ff) (w 0x6aa09fc13f101d 0x4d42ac41ab8292 0x16b436183ae826b 0xebc38043838836)) (q (w 0x136c25a444985d2 0xbfc17d85a088ff 0x17ac06485de85f7 0x214255810f0b6a) (w 0xe2426e84010d7a 0xca419f800b0616 0x11940ca848d0686 0xe041c18449061a))) (q (q (w 0xf12042c2fb0836 0x14f417f842f090e 0x43e27d85d88193 0x1e2c2c781490359) (w 0x52634985130cda 0x1a4c28980650e59 0x144c0ef8652835b 0x1a3c09541df8d26)) (q (w 0x17341ba857b0ba6 0x17440d685cb03be 0x1a4c076841f058e 0x52434d820d0a26) (w 0x144a0efc151000a 0x174a17dc6930ca6 0x17341ba857b0d42 0x1e1c0b3820d05f6)))) (q (q (q (w 0x5440ef800b04ba 0x17440d685cb0d26 0x9840a4841f058e 0x59c30a869282cf) (w 0x5260a486930de6 0x1a4c0a4865b0f05 0x172428941498a26 0x1a4c18b851282cf)) (q (w 0x59e3968167035b 0x1a4c0d881ad0f09 0x196c3b141df8e5a 0x1a4c0ef8513054a) (w 0x77e39681ad02ce 0x95c28981ad0ee1 0x59c349814903be 0x52616285d90e5a))) (q (q (w 0xdda0b3c3210d79 0x149a0d6c20d0922 0x4841a0802b07ae 0xf2c1e486b50f26) (w 0xed2090c14906ea 0x5241d141df8292 0xb160a4851c84af 0x52412884d701fd)) (q (w 0x9460a487aa81ff 0x19d2163c3db0205 0x5241ce42fb825a 0x1c06f82ba8617) (w 0x5240ee42bb8012 0x76e0a481da83bb 0xb7a0ecc14903b1 0x52416c42df8292))))) (q (q (q (q (w 0x46e0a4811a85b3 0x94a08ec1490239 0x52416d42538292 0x93e0a4824e85b7) (w 0xd8212ac14904a9 0x5241bc43178292 0x9c60a482708643 0xeca19fc1490751)) (q (w 0x5241db43438292 0xdde0a483b886c3 0xf8a1bcc1490b39 0x5241f243838292) (w 0xe8e0a48792873b 0x1282117c149045d 0x52425743a98292 0x9be0a4826e8767))) (q (q (w 0x13221dac1490969 0x52428543b78292 0x26e0a4809a8773 0x133a0bec14902f9) (w 0x5243dd43db8292 0xace0a482b287c7 0x99a1f2c14909b1 0x5240bf42678292)) (q (w 0x31e0a480c682ff 0x189a200c1490c31 0x5242ff44498292 0x460a48010891b) (w 0x1892250c1490e71 0x52416544af8292 0x12d60a4860c8597 0x181a262c1490bb9)))) (q (q (q (w 0x5242b844c98292 0x135e0a48610899f 0x75226cc1490c05 0x5243bd41d58292) (w 0x9a60a4826889bb 0x1a1a272c1490c6d 0x5240fe45058292 0x11b60a4846c83fb)) (q (w 0x332285c1490cb9 0x52403c40cd8292 0x63e0a4818e80f3 0x512180c1490601) (w 0x5240db41458292 0x2660a48098836f 0x7ca281c1490a05 0x52405841f38292))) (q (q (w 0x4160a481048163 0xaba289c1490b09 0x52406842af8292 0xa5e0a4829681a3) (w 0x78a23fc14908fd 0x7c40f641498292 0x19405e41e38b9e 0x14761b681b68a33)) (q (w 0x8bc16d82030b5d 0x95a293c2570a46 0x9416e453d89fe 0x15ee04481088ae3) (w 0xd5e1d983570bf5 0x1d0422381c10345 0x12c0ed41a3863e 0x5412b41c183f2)))))) (q (q (q (q (q (w 0x7e615384ae802b 0xb6c148826504b1 0x40c248824a84b3 0xb04088424b8c12) (w 0xb4c1474291808a 0x95c28484cd0f1e 0x2c2147c215067e 0xd7c0ef40b188da)) (q (w 0x9941f142db85e2 0x906120875486bf 0x11b633e86390289 0x173a056c4bb0159) (w 0x94124458589ca 0x167604a82e88b2b 0x1d642d0c69f0015 0x169636882850c9e))) (q (q (w 0x25e04b88090781 0x95a2d7c3f90751 0x17262f885df0f12 0x2d40a7848503a1) (w 0x6fc29482f883a3 0xc2c2898307047e 0x76c1368153076a 0x14ec27f835d03ba)) (q (w 0x34205857f04ae 0x744130400d8092 0x1764365827904c6 0x4b40fd8429001a) (w 0xf1c09b801d0032 0x4dc0a180dd062a 0xeac1e186ad0dca 0x4b427a85cf000e)))) (q (q (q (w 0x1b2006c01f00b2 0x4a202cc0730692 0x2032006c12d001a 0x1812006c00d0f3e) (w 0x1be4377862f0ae2 0x1bdc2d6800d025a 0xfdc1e986ee80e7 0x3440a85ad00e6)) (q (w 0x205430f83f680e7 0x11a20e8c00d0dde 0x10cc1f385b3083e 0x12400386e509e6) (w 0x13fc2e7801f003a 0x16c073807304ae 0x11c03a806f03e2 0x9409688150c0a))) (q (q (w 0x1c94006862f0dde 0x2054302804700ea 0x18bc3778025025a 0xaf440a4073801a) (w 0x1aac2e44279801a 0x173c039810d04f2 0x1d4024805b03e2 0x4b4302804700de)) (q (w 0x18bc012881503a2 0x53a039c00d0dde 0x1d408681890396 0x53c17e8318821b) (w 0x746023804505d2 0x2540e8874700dd 0x1cc2ca80bb017e 0x1bbc40a862f004a))))) (q (q (q (q (w 0x1b62039c00d025a 0x1bbc006862f025a 0x343774279801a 0x2ec04a81d085f3) (w 0x18bc0128595017e 0x34096827905f2 0x1a4012809683a3 0x1c09681d1098e)) (q (w 0x102c2f74097801a 0x16c2e781f10092 0x4320e8c00d0c5e 0x17642a1826101f6) (w 0x14392843303a2 0x1cc18a801f003a 0x1c37281430412 0x94037805b00ea))) (q (q (w 0x20543028047025a 0x1bbc00680970c5e 0x343174073801a 0x25c01286ee812f) (w 0x6240e24097801a 0x9fa07dc1ed03de 0x12c4220848504c6 0x3ec0c487a10396)) (q (w 0x50c010834700b2 0xf043a383c305d2 0x2fc05d80950c3e 0x1cc003812d0b2a) (w 0x1bbc3178815012e 0x13242e74021801a 0x60c28f84330177 0x444123814f0312)))) (q (q (q (w 0x4b405a87670522 0xd242fb881506c6 0x84039862f0c0a 0x11fa05ac00d0dde) (w 0x16400e8193086e 0x1bbc365862f025a 0x1ac0c08022803b 0x18bc160814f003a)) (q (w 0x205409680b90126 0xe742f7401d8dde 0x12442208483085e 0x2e4049801d0962) (w 0x25c09683bb016a 0xd1c2fb83c7102a 0x8403983d10c0a 0x15d200ec00d0dde))) (q (q (w 0xf1c1b184b10922 0x1640f885f7068e 0x4b430280970dca 0x741e282ff0bde) (w 0x3431786ef0042 0x81c05d406b80e6 0x4b405c8093029e 0x2d631788150dde)) (q (w 0xb0405a82470cfd 0xf1402c82ff00d6 0xd8c096801d0dca 0x18143178815012e) (w 0x1cc00686ef0042 0xe1c0708688801b 0x3940dc401d902a 0x2054006801d0016)))))))) (q (q (q (q (q (q (q (w 0x1ae0c480be8043 0xba40a7802900da 0x24c04a86fb0c0a 0xd4072803b064e) (w 0x7400583fd0086 0x2054377800d025a 0x2a00ec0210c5e 0x74096865f001a)) (q (w 0x4b4093880c8043 0x8600e802101ba 0x3401085a1026d 0x12e400e812d0cbe) (w 0x17c200ec00d003a 0x30c25285970e9a 0x12b418085d88043 0x3e42da82ad0042))) (q (q (w 0x173c2ef801d0186 0x4941c281370d8a 0x4b409b8055025a 0xd627c82e88043) (w 0x1fcc00682fb0015 0x262010c021025a 0xe42039c4ad05a6 0xb9c1a283490c6a)) (q (w 0xe44173836a812f 0x205c04487fc816b 0x2d605a80848173 0x179405dc2c10ff5) (w 0x1d7c18f85370a92 0x2c02180b50be2 0xdb41dd87130172 0x18bc40a8363025a)))) (q (q (q (w 0xc0c175801d0bd6 0x843778309001a 0x17ac1b1850a816b 0x8ca06ec2eb003a) (w 0x10b413184f3043e 0x3742f880850bfa 0x13dc3028349068e 0x1bbc09680b50782)) (q (w 0xc0c010801d102a 0xe4205ac309001a 0xf0206ec0970112 0x65414a80c3012e) (w 0x17f420d836b067a 0x142c2f885df025a 0x17ac1b182eb0bb2 0x2054184800d0606))) (q (q (w 0x25e00e80210dde 0x25c070c34706d5 0xd6a04bc309016a 0xa5429d840f07ba) (w 0xcf40ca81df067e 0x106c10a80970c0a 0x17c407085fd0822 0xc0c05a85d90a16)) (q (w 0xd8c00682eb0612 0x742f585df0dde 0x1a442f840978042 0x1b4019804908b2) (w 0x2ec289802703e2 0x124429d84b1054e 0x4b4136830b03be 0x1b631788150dde))))) (q (q (q (q (w 0x120c31580bb0961 0x136205ac42f090e 0x17bc1d985f905ae 0x1b42ec80b5078e) (w 0xf1406e83890016 0x20541b1800d025a 0x17dc30b83c70bd6 0x18141a3834907a2)) (q (w 0x8404b801d0dde 0x12f2036c0970786 0x8437740978402 0x3762618530816b) (w 0xd4c20986f10da5 0x2e41df40e1867e 0xca4171800b0606 0x3409684550dba))) (q (q (w 0x151a05cc62f102a 0x128c1cb83cf09ce 0xb5c1b283670766 0x2e422e874308de) (w 0xeac21c80e10be2 0x161c2b9841f015e 0x8405a85ef04a2 0x195c03840af803a)) (q (w 0x20c1a682bf0e3e 0x111c0ce845d0b9e 0x17c4209831f100a 0x11c2f585df025a) (w 0x159a05cc8150c5e 0x19e4005808f0af6 0x1b9c02380b908ca 0x1a5405783d30c0a)))) (q (q (q (w 0x205431785ef0b8a 0x74006812d083e 0x2be05a806d0042 0x2e619484650699) (w 0x2e42f885570b7d 0x10c0ef854b0c0a 0x1bec0a740b98c5e 0x1bc12481890e32)) (q (w 0xc0c18780bf00ea 0x159c1b680b90786 0x177c00d806d025a 0x2c021801d0bd6) (w 0x205400680b5094a 0x6e010862f015e 0x2be03780270175 0x2d608481110e32))) (q (q (w 0xdea05cc3d30ced 0x47c1a08447072a 0x77c2e2854b0d2a 0xcc418f834d08ba) (w 0x2421185970be2 0x1de2f580c300ee 0x176432480670f45 0x3409681cf095a)) (q (w 0x1e641d14067854e 0x192425685d881c3 0xd3418d80e10b9e 0xf14175807700ce) (w 0x21c15385df0bd6 0x42408880c30112 0x2e417486e7008e 0x8400e812d0756)))))) (q (q (q (q (q (w 0x6c334800900da 0x2054010862f011e 0x1c0437340678042 0x6e01088150036) (w 0x74036812d0169 0x34033800b0086 0x6c010862f102a 0x9c035807480ef)) (q (w 0x10c036812d0176 0x18bc00680670016 0x20a035c021102a 0xa40a782e9039a) (w 0x1c640378071004e 0x24c04a806b0e46 0x2c021801b00ee 0x3409688150c5e))) (q (q (w 0x19c0368021003a 0x44438c80b28037 0x18bc40a812d0e46 0x741e9806d0dce) (w 0x34033800b0086 0x8400d862f102a 0x1ae37388148053 0x1174232868b0be1)) (q (w 0x171434a806b069a 0x18bc40a80430bbe 0x1b401d80570b9e 0xf4c174801d0bd6) (w 0x34033800b07a2 0x2bc010801b0c5e 0x18bc00580430052 0x340968067102a)))) (q (q (q (w 0x84377806d0042 0x7615e87228037 0x8604982b5020d 0x1b5c00580e30dd5) (w 0x3409680450572 0x18bc40a86ef0036 0xee151801a8053 0xec40a82bd0035)) (q (w 0xee00d881501c6 0xea40ab87010bdd 0x4b418887130bb2 0x72022c62f0dde) (w 0x25402282e9068a 0x1bc0f881890a22 0x6c401c80330b9e 0x53c013803b032a))) (q (q (w 0x6c09680e30042 0xa431788150dde 0x1f540c48564803b 0x84084814f004e) (w 0x7400580df011e 0x1bbc00d800d025a 0x76014862f102a 0xba40a782230121)) (q (w 0x37c0478677004e 0x11c00586050e66 0x18bc014801d0086 0x3409686ef102a) (w 0x169409b400d8036 0x7600d800d025a 0x74364880f1019 0x36096801b001a))))) (q (q (q (q (w 0x5200dc18d00b1 0x198419f401583f6 0xc4200401d84d2 0x6a42e74021805e) (w 0xa62bc85ce804f 0x5f2017c58d0b9d 0x5dc2e740318556 0xe61fe85b48067)) (q (w 0x173a01dc3b90b9d 0xfec2e7404387fe 0x11e2c485ea808b 0x1d5202cc5530d71) (w 0x8140d5406781f6 0x1b6054837680d7 0x1572037c7c7055d 0x19a038c4190982))) (q (q (w 0x4d2033c16f0482 0x124033407584ee 0x1de0ef84cb0236 0x20e05480850bcd) (w 0x34c2c280d300ed 0x139403b85ce810f 0x177c04385ea8123 0x13410082b2810f)) (q (w 0xaac05282cb08f6 0x136c10a846d01fe 0x21c2ef80d30bb2 0x114c33140958bd6) (w 0x1e6412f81dc815f 0x100c106825b0b9e 0x44c13282d305ae 0x18ea059c25709fe)))) (q (q (q (w 0x1f2424040b587de 0x76c05382870982 0x1e640fd850300f2 0x44c05980b50b9e) (w 0x13fc29185e70846 0x2d600682570c36 0x2d42ec80a900e5 0x1a1406685570266)) (q (w 0x171430d85450a96 0x11c1ba825703be 0x179c08985df0bd6 0x173a039c095001a) (w 0x106c31d409580ce 0xaac1548096816b 0x176425783e3073e 0xb2c075804d09b6))) (q (q (w 0x21e2f580870bbe 0x1aa418680050659 0x76c0a881950be6 0x14c12b84ff03ba) (w 0x106c05a85cf03f6 0x24c01f4005801a 0x6ec3318657007a 0x12d40b7804903da)) (q (w 0xdf42ab83f10b9e 0x18bc2f884cf063e 0x342f381130dde 0x140ef854b01a6) (w 0x1cc08988150bbe 0x17ca002c5eb010e 0x1e5c1c68151000e 0x95c190850d041a))))))) (q (q (q (q (q (q (w 0x2a4039841b09b6 0x21c00685e70bb2 0xfcc20b8334807b 0x13041ca855b0aa2) (w 0x7cc2ab804d097e 0x17c426780cd059e 0x205407e85df008e 0x186c2f385d90152)) (q (w 0x77c2a5854504ae 0x3408985c50d2a 0x24e0f881e8807f 0xf40398423007d) (w 0x162f58087000a 0x16441de859d0181 0x4e201ec3af0836 0x1c540a7819508ce))) (q (q (w 0xfe351815102d2 0x14c2e780af0c75 0x18ec2e740738092 0x1cc2088015010f) (w 0xff41b683ed0902 0x30c14485b51002 0x146c1ed8091055a 0x804037407387be)) (q (w 0x99c048c2ab0552 0x136c10a84fb028a 0x143434280730bb2 0xf7c12b85c50a36) (w 0x1421181130bbe 0x13402882b280e7 0x99c18b81ff0402 0x2be26d84ae812f)))) (q (q (q (w 0x173c05cc0530029 0x20c04b40bb816a 0x1cc2ef80bb0bb2 0xcec1e482ec80e7) (w 0x32c1f5836d036e 0x132c28180c3019e 0x2052041c1df0a8a 0x1ac43ae40bb87fa)) (q (w 0x11dc00584fd04c2 0xd942cc40c182de 0x132c28180830186 0xed2041c1df0a76) (w 0x57c240843f075a 0x156c2788287082a 0x29c05984bf05b2 0x66c04181150142))) (q (q (w 0x1e640fd81db03ba 0x2ec37680c10b9e 0x95c28d840f09fe 0x108c12683df067e) (w 0x1bbc2f380050886 0x3431788150bbe 0x262041c0730226 0x2662ec84db0152)) (q (w 0x342ef85e70106 0x941cd408380e6 0x5cc361803c8167 0x12643f240c18836) (w 0xebc01e821902d6 0x94060841b0d86 0x2ec376838b0016 0x2054377812d000a))))) (q (q (q (q (w 0x20c03981130c5e 0xf7c28d829680e7 0x1e6400a40838bbe 0x1084089863b0b9e) (w 0x2440a240c180e6 0x13ec23d82150123 0x14242ef85d909b6 0x304128833f0a36)) (q (w 0x2642f340c18846 0x172204cc00d0bbe 0x173c02980cb83f6 0x108406080990c76) (w 0x1c0c200409980e6 0xf6c2da828b07fa 0x1dc28d80c3018a 0x17c431d841104a2))) (q (q (w 0x142ef80b90b9e 0x171c033407780e6 0x173c3cc80ca80cf 0x18bc05d838b00ce) (w 0x1cc0898077102a 0x25a033c0050132 0x10440d040778152 0xaa40a38245097e)) (q (w 0x29404f85e70d2a 0x171425781ff0402 0x136c133809700ee 0x44c2f885df0bb2) (w 0x19c04c8073000a 0x160c21f849680ef 0x7cc02684c10d02 0x161c1558289059e)))) (q (q (q (w 0x84c0ef84cb04a2 0x57204bc321041e 0x14fc276800100f2 0x7fc100871b097a) (w 0x1514128851b0a26 0x83c3cb809703be 0x136c19f83210a12 0x179c2ef85d90152)) (q (w 0x108c0338077001a 0x604c800507b2 0x168a002c4cf0bd5 0x17c4033c5eb0f2a) (w 0x31414685b480ef 0x9941ab40978186 0xb94374880302a2 0x48204cc4770ace))) (q (q (w 0x2841ba810305e2 0x6f40bf81a4813f 0x1c9c14a847b092a 0x27c2f380990bb2) (w 0x3ac06885cf00a2 0x11c2f787d10596 0x161c28d81130bd6 0x151429d84cb04a2)) (q (w 0xd4c28481df0a96 0x177c2218001067e 0x19ec23b800a813f 0x6dc08c82da8177) (w 0x20041f6836d0636 0x30c06285b507fa 0xd9423140c185e2 0x13643a182ab0ad6)))))) (q (q (q (q (q (w 0x13406a8259096e 0x3041bb811b014e 0xbc431485fb02a2 0x107c3da80bb0bce) (w 0x146c2f784390886 0x132c2ef83df0ae6 0xcfc1a981df0a8a 0x11ba05dc257099a)) (q (w 0x12c438d845d0b86 0x124424a8493054e 0x1c9c23d814507fa 0x173c05d85d9052e) (w 0x27c2f784390172 0xf7c2c385730a36 0x193204fc0010bbe 0xcd426e84b706e6))) (q (q (w 0x1e540d0855705de 0x17ac0ef854b000a 0x1b4c0b180170be2 0x11c2f885df0bde) (w 0x1a5419f83530cca 0x404f81130b8a 0x9b427d8090800b 0x146c2ed821508f6)) (q (w 0x24619f850904a2 0x173c23a80930899 0x15cc05c835106aa 0x544049c04904a2) (w 0x1b4c0b185f90236 0x17c42ef85ef012e 0x103c34a80050cca 0xcfc2e284cb06a6)))) (q (q (q (w 0x4089809f03be 0x11d40e1856c800b 0x9cc13a82d10e86 0x117c23740978872) (w 0x25c26b409f8666 0x20042da40b98952 0x406085ee8177 0x2ec00282f30bce)) (q (w 0x11c2ef80c3018a 0x130c2c18496818b 0x98411080fa8197 0xaca067c16d0a1e) (w 0x99c026820103fe 0x1cdc1a784d881a7 0x17e41b681b50682 0x33c2b3800b0bd6))) (q (q (w 0x13942e784a50092 0xb1408d81df0a96 0xdb43f580ac81ab 0xc7c2ab80d109ba) (w 0xeac12685f10bd6 0x3c0ef854b0996 0x132c08d841d0702 0x4002837703be)) (q (w 0x3142ef800101aa 0x1c436940d5800a 0x110c2f782f1009a 0x284053833f06a6) (w 0x77c265811b06ee 0x155c1d6824a80e3 0x10742f885ef0bd6 0x161c2a2854b00e2))))) (q (q (q (q (w 0x179c12881df06ee 0x177c002800101aa 0x3c06940d5818a 0xddc0ef84cb0236) (w 0x3142ef80d50bb2 0x356110859a81a7 0x46c02480cf0b09 0xbcc2b381df0996)) (q (w 0x170c10084d8819f 0x17ec1e484ef02b6 0xbc412584c10976 0x1e642f785f9009a) (w 0x1c420e824d0226 0xd4c2a282510b0e 0x132c08d800f067e 0x33c2f380a103be))) (q (q (w 0x314002800106ee 0xf1c1d9407181a6 0x113c1d28034819f 0x15dc15380f7064a) (w 0x12940a2841d07ea 0x176412285ad09f2 0x154c2ec403585e6 0x34c08980350bce)) (q (w 0x132c128851b000a 0x314000807103be 0xd602d85ce800b 0x3342db80a70241) (w 0x14ec265837905e2 0x16e0ef854b0a8a 0x342f380010bde 0x1aea038c5eb000a)))) (q (q (q (w 0x14402683e50796 0x179c1a082db022e 0x14bc11e40c5801a 0x26c08f836f063a) (w 0x77c2a582510b0e 0x33629985810ab6 0xf5c062852f058d 0x151429d855b019a)) (q (w 0x179c17881df0a96 0xf5c06240cd801a 0x179c1788407063e 0x33420c40c5801a) (w 0xbc421c86d3018a 0x14ec2f5800d0bce 0xcfc1a981df0a96 0x14ac1e5823c818b))) (q (q (w 0x3361f9854d0a5a 0x34e1f982e10a9d 0xe54066845f066d 0x161c2b98341023e) (w 0x3360ef854b04a2 0x42f780710189 0x63a023c005008e 0x1c600685e70796)) (q (w 0x17bc00680c10bcd 0x11e41b2878c8183 0x7cc11d804d06e2 0x15cc00685e7023a) (w 0x151426582510b0e 0x2a026c07103be 0x127439e83e90166 0x13408b82db0636)))))))))) (q (q (q (w 0x1bbc09686650dda 0x4bc01c862f102a 0xcfc1a986d30872 0x179c08985ef05e2) (w 0x110c20c404d801a 0xb7429786b70ab6 0x2c1ad802506ca 0x1a241f480e50636)) (q (w 0xf9411d804906da 0x14ec265812d023a 0x18bc37781df0a8a 0xbc419f83530da6) (w 0x20541c5800d0bce 0xc8c20c40258226 0x14bc2e1855b0982 0xb6c1b2824b0792))) (q (w 0x45c05380a106b2 0x1b4c208804d004a 0x9442c385e705e2 0xd4c0ef85450a76) (w 0x3042f7800d067e 0x4bc01c80010bbe 0xb7a002c047000a 0x12c26b0402))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15503671327),(1,27202970889757340920266758),(2,1523743),(6,1761313),(8,8782565635006407011434389515264029),(10,25840670990350),(13,70427492918818678030581896),(14,282282369328673176275783090214),(16,58830448975883),(18,175925551767584),(19,102815948431406),(20,842268248410013742),(23,1058448728111824942),(24,50180425797706665224329715836525076522),(25,127008760717358),(26,79724190687278),(29,11806758473766678151200),(30,581901641457230741620535795826),(31,91282570391051276624216111),(32,15906463915),(33,1058448727105191982),(34,1058472918575366190),(42,87971601719435),(44,57494912166266087438690674832132268058),(45,517970588104056863),(49,86871284777103),(50,118210050777247),(51,12766128746954876444698),(52,86871888756769),(53,8671005642625088069777),(54,391843406298734618),(55,6287799533827022899667315317899304),(56,598049),(57,129208119935007),(58,175925820104729),(59,12766200861174300074010),(60,175925887434799),(65,102266796474400),(66,129208120172658),(67,127008761110574),(70,8671005642625087955083),(72,8486321992267339358240),(73,7342643304957550478570631777738767),(74,127005875093550),(75,1657382943901327417),(76,7261672156419759393418702436065383),(77,50583642456090),(78,1540278906014588953),(79,13578434000146190319693),(86,25993897478173524536410118),(87,12214304800),(88,4243233078741328805926),(90,1058472918307430514),(92,1657382943901212704),(93,120410617364508),(94,69823362131476081516896302),(99,409845160357371918),(100,1040449723436163186),(101,113643233369829099262279720),(102,282282671560074036738823258138),(103,14563467320),(104,1288079523354763275),(105,418880949934686236),(106,100617461899378),(110,3099395317540793450536),(122,986391134678147211),(128,13429720619805338624043),(130,70730646787462470421659686),(135,12214198304),(141,1288047087694594062),(145,7932942225992777457819),(152,86871620321313),(155,10470162465),(159,10671595665),(160,87421443252359),(162,175925887426592),(163,222104838832168),(164,522480784801194034),(176,8670811988390866919538),(177,1612351895698726950),(179,1058472920119418994),(186,8560329705972183711912),(188,7261682063565781206096727329161263),(195,128104850071694),(200,1908873),(207,32340684347767820887670790),(208,1630361895557357579),(209,7342497225312351914061631659786246),(214,124252666609715),(224,166029410254865),(227,102816619380850),(228,1062970472500002995),(234,15975272211790069760031),(236,1360113478899417126),(237,1360113478899417102),(238,1360113478899384334),(239,428),(240,6936818041062712983666),(241,91268994965550),(242,842273747377414258),(245,4243233054552609906714),(251,102816485294234),(252,12684034080),(254,1053962171250245674),(261,12148154512),(269,2250764014361208225820),(270,842273747646120104),(274,102816485367922),(275,1040427732532715665),(276,102816619585650),(277,1040432130981781618),(278,102816350888050),(279,4026925088),(280,819754100241612915),(284,15975704552955713945614),(289,120409073991837),(292,972877036053012616),(295,1396146674501828646),(296,413),(297,1396146674501730326),(298,1396146124410372118),(299,432),(311,6125540256393235927987932551790632),(312,47832447205401),(318,8080525187430506422427),(320,8670987648018593210506),(321,8080637785666051260531),(327,4243016879570600337430),(329,126447528566823),(330,517946396431958042),(331,1441254147555033120),(332,842273197487636595),(334,119857236893723),(347,87421510361227),(349,102816619405459),(353,842272098110136459),(356,100066161795102),(358,11142297321521979711530),(367,175925618933792),(370,8486484176832459489395),(377,120410953375858),(389,7785349176),(393,846779546564911218),(395,17594266599438),(400,30790016974870),(407,1053953923772194957),(415,420),(416,1558295504352788506),(417,416),(421,183623811153934),(425,3449191),(431,12415533088),(432,424),(447,24697946129),(449,63779392733266),(450,10470228001),(452,118211661160562),(454,8338910223695174844530),(455,963886882650996851),(457,120410080764061),(465,50032745693198),(467,11437801028664550637599),(471,1058472920589369458),(473,6912933944),(474,6980042808),(475,468418345470132256),(486,127006882013353),(490,14564376781),(493,1441278886632980512),(495,3383355),(496,1040427732599824519),(497,3758489632),(503,13651613032277540233298),(508,126456051392551),(512,58830449360938),(513,32989308665882),(514,100953940049995807582715918),(516,10551929453568162258958),(517,463901001410535438),(518,6899902034917157068915),(519,3449203),(525,129208120270962),(527,15436898419),(528,15705333875),(532,1179729),(533,481918149437308975),(536,71032730817071915745009831),(538,1040455773166362759),(542,134154512908402),(548,59380809293866),(549,1630422919124181034),(552,130868396936808676827742222),(568,202317388120111),(571,837770147750010995),(573,3691380768),(575,12214665304),(580,842271545871089778),(581,102816619479154),(582,11806974655902626807840),(583,842266599142613106),(588,124256962101362),(589,1040433780785995891),(592,4026794001),(594,126458266804338),(596,4026916896),(599,4026990624),(601,164378196393990),(604,120407194820742),(607,222652312666118),(609,224853617901608),(610,11806970149549589790752),(613,3514655),(614,3547451),(616,96768432914478),(617,12215058489),(618,6936818041063652671602),(619,3758481440),(620,6979977264),(621,1491001),(622,409868250168680467),(625,218256548134952),(628,3187043),(629,127005942538286),(633,837770147146121331),(634,96218006151303),(637,3691372576),(639,3547439),(640,711653962940539014),(641,1288055334031802390),(642,2213875027614258954266),(643,792729753094414482),(644,3449143),(646,3547447),(647,100617260753031),(649,4026990640),(650,13208332681418425950255),(651,1099002568590942322),(652,69822365953252905672663086),(654,116004315774998),(655,792729753027223687),(656,96217939001479),(657,3547457),(658,896319142465953906),(659,100065222295584),(666,463918595744071694),(668,3481935),(669,3514703),(670,303),(672,188573224206392),(673,842273745229897842),(677,3514715),(682,1040455773099180166),(684,1441184320109936669),(687,824250002012627091),(688,1053962723422060682),(689,31435871731103500308176927),(692,3481963),(702,1058472919313989746),(703,3506223),(709,1058442130840871051),(711,1040432681274458250),(712,1058473471284396146),(713,842269348122902642),(719,24696946705),(721,12765664862997775466522),(725,1040428282691068039),(726,120411020517490),(727,1035927973074952234),(734,856725237389422654143160631322),(736,8486322015906839584791),(738,3408030),(740,1053944570607689742),(758,13577839586018541125680),(761,8671010163816297185394),(764,1884265),(765,196819494158374),(768,130872123647518363802271791),(775,3481959),(777,8523238035801391882410),(778,102816686727282),(781,3547423),(782,1058448728514674830),(784,846779546565165170),(785,8670816494190054449266),(790,11142315338119512449038),(791,10604380193),(792,1044962121572802695),(793,120410952908914),(798,102816283861146),(799,96217938935951),(800,11437499272096421175334),(801,124257364779122),(802,3481903),(803,101716571013289),(805,127004733890631),(807,102815075917971),(808,819742003263963166),(810,102815008776326),(812,96217939001483),(815,120407261962387),(817,1040432130981970062),(818,128658296430691),(819,842269899086766219),(821,7305658334849497415815),(823,3481969),(824,87421711761561),(825,12416630957),(826,87971601817747),(829,126458535796883),(830,11585073225236054728730),(832,17833685210871661313736710),(833,1918659564040838266886),(838,129207784136843),(839,129207784038539),(842,3416427),(843,96217939001490),(844,6936818045460960821362),(846,8486326528306452881555),(848,129207784399021),(850,120409074057373),(851,119311374540934),(855,8338910223695779127410),(857,127008023134343),(863,87421711687822),(864,206715166064665),(866,96217938993297),(870,10671570977),(871,1017933924591100018),(872,87971601719431),(873,196819494387782),(874,12282372265),(879,1504242962169978911),(880,170427993702438),(881,842269349062525062),(884,950361788238839923),(887,10604445729),(890,1062978719843836079),(891,986406525491798130),(895,101167351988383),(899,12685107368),(900,842273747042017394),(902,119854485659731),(903,129207784300717),(906,166029410254886),(910,127008761127078),(912,716157562769244193),(913,8117414156033902870561),(914,15638143153),(915,206723622551668),(917,68613440138143526198296711),(919,1058448728716075162),(922,10671472673),(927,1044962122311000233),(928,1630361895557619754),(932,1040428282691272873),(935,127008761110663),(939,15638143144),(943,1504261105521393734),(944,8634112156672665083962),(945,842273747645841542),(946,70729023424472431599960202),(948,8634062633022300250250),(949,13355924648405873582125),(950,91277847448039477437923375),(953,10201276503),(954,14362542169),(967,11437499272096421175318),(968,102816485359770),(970,14630608971),(971,11437373169657520111647),(972,10603585551),(973,87421711769734),(979,118761685672083),(982,238047958810662),(984,102815075917981),(987,1396146124410445865),(988,788217906391629969),(991,1040455770481934478),(992,1040455773099180175),(1004,1612351895698726999),(1006,102814874558598),(1009,8634098644228005576842),(1024,120410617389210),(1026,13355960682153648021546),(1029,88521357631504),(1030,10201727009),(1034,10604478497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x17ea01cc3d5075d 0x2940ac83170026 0x67a009c33f06a6 0x85c10880b105ee) (w 0x5e412a81050876 0x178c2ea85e102ae 0x11e19f83530a12 0xa0a026c5410139)) (q (w 0x2600480ef0656 0x173a04ec30501b9 0x5c42e740a18366 0x18603085ce814b) (w 0x173a053c1e70b9d 0x6c42e740b183de 0x3060b785ce8167 0x173a02fc05f0b9d))) (q (q (w 0x15c2e7405d80ba 0x3160b285ce80af 0x173a06ec2070b9d 0x162c2e740e1840a) (w 0x3960e9817481c7 0x173a075c72b0b9d 0x1d242e740ef881a 0x3e627a85ce81ef)) (q (w 0x173a07dc5070b9d 0xa042e740ff8c8e 0x41628785ce8207 0x173a083c61d0b9d) (w 0x61c2e741098cc6 0x44633385ce821b 0x173a089c1d30d39 0x13542e741158cb2)))) (q (q (q (w 0x46621a85ce822f 0x173a08ec5ab0b9d 0x1ee42e7411f8c62 0x49e39785ce8243) (w 0x173a099c70f0b9d 0x1bd42e741358586 0x50e24685ce8273 0x173a0adc6c50b9d)) (q (w 0x1cfc2e740f581ea 0x57e13e85ce82bb 0x173a0b2c5210b9d 0x147c2e7416987de) (w 0x5860b085ce82d7 0x173a0b6c4770b9d 0x8ac2e7416f8eca 0x5d60e981fc82e3))) (q (q (w 0x173a0bbc6130b9d 0x164c2e7417d83ca 0x61e37185ce82ff 0x173a0c4c6970b9d) (w 0x89c2e7418d8f7e 0x64e0f085ce831f 0x173a046c08d0b9d 0x1942e7419b87c2)) (q (w 0x69628c85ce80cb 0x173a0d4c63f0b9d 0x2642e741ab8862 0x1ae03585ce8133) (w 0x179a05ac0b50b9d 0x142df41b1801a 0xc6c2d185ec8367 0xb5422b845b08ba))))) (q (q (q (q (w 0x30c14a867d032a 0x15cc2a584cd0d9a 0x107c1ef81df04ae 0x5440f141b58362) (w 0x95c286864107c6 0x17410185a8836f 0x934087847b036e 0x197c00541b784da)) (q (w 0x24149812d01f2 0x143437081b7001a 0x6da004c21504ae 0x6cc2ef8009036a) (w 0x65c0fa81d88013 0x10e412b801d09fe 0xaa4065401d82ae 0x12bc2c3820103fe))) (q (q (w 0x32e136825108f6 0x179c2d887750099 0x177c2fc80ca809b 0x1c820cbc0090197) (w 0x3e4005812502b6 0x17bc2fc82f1009a 0x4b400681b104da 0x6cc126808d032e)) (q (w 0x177c00e85ee809b 0x2422181970362 0x19d409b4009809a 0x1360d6824e803b) (w 0x6fc0d3807d0965 0x93c129802d001e 0x55c20582cd0c82 0x16fa007c1fb00f2)))) (q (q (q (w 0xf8a016c00900e6 0x136c03ec5a90406 0xa5c126813f011b 0x177c01683df0a36) (w 0x9340464197849a 0x20e1268082811b 0x2340d3c05d0d7d 0x20c00480730b7e)) (q (w 0xaa40bd806e8107 0x12bc1f186410556 0x1be10a82570a1a 0x38c0ad87210015) (w 0x16c40a886cd01f2 0x6c409682710dc2 0x177c10a82570a1a 0xa52016c083005a))) (q (q (w 0x51c0eb84bf0056 0xaa432087b708a2 0x143405580a30556 0x95c19081b10a26) (w 0x16ec26b81fb042a 0xb2041c24d0592 0x75c228408d89f6 0x30c201829505aa)) (q (w 0x143405186410d9a 0x8540d882570642 0x1cc01680830bbe 0xb6136808d0012) (w 0x20e055815504a9 0x22c005868d0229 0x3140a781670932 0x106c01981330aaa)))))) (q (q (q (q (q (w 0x2403985bf010a 0x14340264073805a 0x1642026c2570616 0x1341da8151086e) (w 0x614072404d8836 0x22e20d81910b22 0x19cc046c183029d 0x4b4072c0bf0492)) (q (w 0xb4039808b032e 0x2fa08ac24d0012 0x65c09681150e3a 0xb4039841b0116) (w 0x132039c24d0012 0xe413680730eea 0xb40048197001a 0x7fc15486828013))) (q (q (w 0xf8c257815900fe 0x95c28686410f1e 0x684128851b004a 0x244209848109b6) (w 0xcfc207824d0be2 0x2410a83430d2a 0x6a4094402d8bbe 0x1012026c12d0cbe)) (q (w 0x1cd4024805d0852 0x13400681df0a76 0x13600481b3005a 0x55c3b682d10c81) (w 0xe0a039c2150856 0xec40cf8481046e 0x10ec05580a30e2a 0x178c02381570a2a)))) (q (q (q (w 0x9342f0876102f2 0x103c1a9825709fe 0x11e0268009067e 0x146c2fa826d001d) (w 0x95c28684ff04a2 0x1702007c04d0012 0x1cc14780c30d9a 0x11c007819d03d6)) (q (w 0x13fc126802d0362 0x3e02682570a1a 0x177c211826d00dd 0x42df402d801e) (w 0x740d44001801e 0x1cd4007c05d025a 0x60168001003b 0x23c1c7402d89f6))) (q (q (w 0xff4400810b0742 0x28c0a98682808f 0xa3c38a82a90556 0x6740f5842b0056) (w 0x20c27f85f10b92 0x2412b850d042a 0x42ef81fb0362 0x11141a54001805a)) (q (w 0x7042cf804b06d2 0xb600080ca8057 0x1400ec01d0b7d 0x7ec2d7402d805a) (w 0x177c016819d049a 0x16a2016c0090be2 0x156410185b5034e 0x94428d826d08f6))))) (q (q (q (q (w 0x13627d81b30bbe 0x1daa00ec005003a 0x138427484e3082e 0x9c409d406f89be) (w 0xac027806f0d02 0x55415682a90556 0x1c5403c862d02a6 0x6c4211826d03f6)) (q (w 0x13fc12885730a36 0x1a540ef853b04ae 0x742f8819d0686 0x401680050bbe) (w 0x21a000c009009a 0x2e42f740058842 0x402004c2510ae6 0x127c23884d90672))) (q (q (w 0x15742b7841508fa 0x103c13784c3050e 0xaac13a857309fe 0x94412b833f0552) (w 0x760fd84a909ae 0x135c27f82a90061 0x6740fd82570952 0x1412015c0010be2)) (q (w 0x42ec402d855a 0x19ec25c81888063 0x5b427980c105ca 0x17bc33d8098809b) (w 0x1f2027c0010bb2 0x13ac04a826500ba 0x13419f8353009e 0x16c2026c0010bb2)))) (q (q (q (w 0x16a40ad87730d82 0x1c32027c37f0bf2 0x35c37481690176 0xab407185b50016) (w 0x30424d83db000a 0x42ec804f010e 0x161c2b9851b0bbe 0x179c19f840f04a2)) (q (w 0x16d2002c1b3009a 0xab402586ff1016 0x135c254823904ca 0x72025c1fb04ae) (w 0x16c409e8601012e 0x135c12b81fb04ee 0xab42da83df0ae6 0x400285df0952))) (q (q (w 0x17c0b740058366 0x6cc0608171012a 0x25200ec031016a 0x1acc25c40318352) (w 0x17ca026c2f30c66 0xfe20d874f007e 0x16c202ec23904ad 0x4fc0ad85b500ea)) (q (w 0x19bc291837f0b52 0x1be2ef836104ae 0x12c0d940738366 0x1cc2ef80010bb2) (w 0x12c002801c8097 0x16d414e802c803b 0x17c40ce8175027e 0xb60fd804d010a))))))) (q (q (q (q (q (q (w 0x12c211802b0bbd 0x14f401f402b803a 0xb401580010bb2 0x142ef804b003a) (w 0x15400540058366 0x4b4368806f0226 0x400285d90366 0x3c0fd8534803b)) (q (w 0x17bc21481290092 0x7400281b1025a 0x1e6c1c2400f8366 0x4b4368815b0242) (w 0x5440fd81dc803b 0x12401b800b0abe 0x176409681250252 0x141b086450002))) (q (q (w 0x6cc09686d1003a 0x15f42e4401d800a 0x126c0b9801f03f6 0x4a400580310092) (w 0x203433a867101b2 0x142ec812d026e 0x7400781b30002 0x50a002c2850003)) (q (w 0x4128851b09b6 0x40508243102a 0x7c440a822e801f 0xa94153815f01ce) (w 0x7600080a1053e 0x87423980dd0851 0x7c4128801d0ae6 0x4cc22e80a70002)))) (q (q (q (w 0x28420f81390356 0x1c1a00ec001001e 0x3c00e862102c2 0x722007c0010142) (w 0x1a941fe88010082 0x407382bd0726 0x124c158809c803b 0xecc04f8425092a)) (q (w 0x19943938025028a 0x17642f784db0bf2 0x146c2f8801d0b6a 0x183c12885870ae6) (w 0xae00783610ad2 0xae015801d1029 0x90c40a84db0075 0x4128851b0056))) (q (q (w 0xb611180008057 0x2018c2250001 0x2840004037835e 0x1062448000807f) (w 0x2025c0f30001 0x3c4000404d81ce 0x1be076800080ab 0x2039c29b0001)) (q (w 0x3a4000407581b6 0x1fe06f800080fb 0x2041c29f0001 0xa8400040858546) (w 0x24615e8000811f 0x204ac2a50001 0x9c00040978452 0x2660598000804f))))) (q (q (q (q (w 0x204ec22d0001 0x193c000409f8572 0x28e32a80008143 0x2055c48b0001) (w 0x123c00040b381d6 0x2e60778000816b 0x205dc1030001 0xa400040cb820e)) (q (w 0x35e12180008053 0x206cc21d0001 0x1e4400040db8c42 0x38e311800081bf) (w 0x2073c6430001 0x1410d40e98222 0xe002800281d7 0x2076c7dd0001))) (q (q (w 0x1a6400040ef8626 0xee01d800081e3 0x2079c1170001 0x4d40004101824e) (w 0x41e09180008207 0x2017c02f0001 0x1a9400040f581ea 0x44638380008217)) (q (w 0x42089c6a10001 0x71c0004011800a 0x45e2a18000822b 0x2090c5250001) (w 0x58400041238532 0x49e3578000824b 0x2099c1770001 0x5f4000413583ee)))) (q (q (q (w 0x4ee3d880008273 0x209ec17f0001 0x61c000413f8c2a 0x51e0c980008287) (w 0x2032c0650001 0x2f40004157834a 0x1160228000817b 0x20acc7630001)) (q (w 0xe4c000415b8e12 0x10e021800082bf 0x68a0b0c2bb0001 0x18f40004005800a) (w 0x59e25085a68003 0x124400885170bcd 0x176426d87270b6a 0x94412b85bf0b0e))) (q (q (w 0x5ae06e816a82d3 0x1074015801d02d1 0x10740b4401d801e 0x7406b802b001e) (w 0x1584054851c803b 0x17bc02685bf05e2 0x17640d88099102a 0xc82015c01d001e)) (q (w 0x254054820d04da 0xac40a804d0b7e 0x7600e85d90362 0x33a015c1050015) (w 0x8405683c304ee 0x24c08d831700f6 0x54400b85e705d6 0x19940b187d90da6)))))) (q (q (q (q (q (w 0x16fc2f785f10bf2 0xd8430d860f0ad2 0xaa00bc24d04ae 0x5c04b86cf01ea) (w 0x5e007801d083a 0x25a015c10b1029 0x183c2f8802b0fb2 0x5c2f781b106c2)) (q (w 0x2ba007c00f003a 0x20142f54017854e 0x15a40ca85f10bde 0x2e420f80bb06c2) (w 0x205400b401d801e 0x7400bc0850122 0x2440b580f2803b 0xae40a862f027a))) (q (q (w 0x1374012823f0d05 0x1764057801301a2 0x95c30d85230bde 0x161c393802b0027) (w 0x1e54224825108c2 0xfc2df85f10bd6 0x5c00e800f032a 0x7634680ba802f)) (q (w 0x4a012c47b0b71 0x161c16f872703fe 0x95c12884db0a46 0x4e2f585f10f2a) (w 0x109c02481510195 0xd8430d860f0236 0x4c00e841104ae 0x4e2fc85ef0186)))) (q (q (q (w 0x20c20f8031029d 0xfc00e806b005e 0x1e5402d80cc8057 0x24401a802b0be2) (w 0x2054317812f01da 0x17ac2f785bf0186 0x16fc2fc80130362 0x10a009c00f002e)) (q (w 0x107c05d801d0d1e 0x44406d4017801e 0x4c01f8017024a 0x14417a83a2802f) (w 0x6c426e80d1000a 0x17c4332879500b6 0x15a42df85ef0bd6 0x5c12b83610c36))) (q (q (w 0x4e40054005801e 0x25c0938105094a 0x3c00b841d000a 0x161c02740058026) (w 0x94403285e70ae6 0x17c0ac4005800a 0x3e021810100c2 0x4e01f87690285)) (q (w 0x13440588181029d 0x175a00bc1350052 0xc406f401d828a 0x62c0c280a68053) (w 0xbe02688148057 0x9c0a1816b029d 0x7c4034822e8087 0x13e00b80a700ae))))) (q (q (q (q (w 0x14606e80e101b1 0x1024117804903c5 0x15e0ef84cb0b7e 0x1402dc0330285) (w 0x1a6080805f8842 0x15e2f380570bb1 0x63402480c70039 0x31402b80130b6a)) (q (w 0x1406f8001029e 0x148c2108099004e 0x16fc034800704ae 0x4e0478101054e) (w 0x4c000c0011029 0xe2402185268027 0x12ac21e82a700ae 0x37c0a780c5011e))) (q (q (w 0x4e00280270026 0x4a00ec1f10239 0x17a000c0950002 0xe9c2ec4013807e) (w 0x10dc1e3847e80af 0x3142aa815d0f4e 0x4c003802d029e 0xfc2108027000a)) (q (w 0x136c0ea40078002 0x179c32882570bb2 0x27402180c90c5e 0x26400380410062) (w 0x18a003c001000a 0x4d40a7401381ba 0x2c2016c0070246 0x31407b82310026)))) (q (q (q (w 0x4002802d0296 0x1eb40b34013800e 0xa9c000820d04ae 0x29400580e902a2) (w 0x72c05a8005014e 0xb60098007010a 0x214153813d009d 0xf3400f800b018a)) (q (w 0x53c00b80b501ee 0x4c0008031005a 0x2fa016c007000a 0xf34098801f0d4e) (w 0x3dc07f802b01ba 0x3440a809f029e 0x21400b802d025a 0x400380130062))) (q (q (w 0x740124001800a 0x12c02d40078ca2 0xfc0008421000a 0x1d7c23584488027) (w 0x17c426d85eb094e 0x9442c381df0a76 0xf141e082eb078e 0x46400bc1430112)) (q (w 0x10840008195000a 0x16f200ec013007e 0x4c00e85e700b2 0x30c0ef84cb0a96) (w 0x1da009c03f0002 0x152c0d880c3005e 0xfc000801303be 0x47c08687568027)))))))) (q (q (q (q (q (q (w 0x4200ec5ad0dee 0x176412b85bf04da 0x16d40a1801d0bce 0x14000804d0096) (w 0x12401140118026 0x1c0ef84cb0236 0x29408f82ff0322 0x40ca80c3002e)) (q (w 0x1e0088005007e 0x179c2ec806d0b7d 0x1e00080c3000e 0x1fc3a084110719) (w 0x3440a85f10bd6 0x1cc0ca83610ad2 0x4c0038001005e 0x136c01d4007807e))) (q (q (w 0x4600382570a46 0x10cc13f8725017d 0x64098820b079a 0x2940588035003e) (w 0x205403f80ed01f6 0x140008011025a 0x1b540a74001800e 0x14410580850396)) (q (w 0x108401f8133014e 0x1400080c1010e 0x10cc21b83b6800f 0x7c132862f0852) (w 0x144003850104c2 0x32c053813303e2 0x21c0608421007e 0x2aa003c0050002)))) (q (q (q (w 0x1400080070182 0x9c0ab813c8003 0x149a003c0050002 0x51c1538007026e) (w 0x55c0a7818f02ca 0x1e0008005004e 0x1c03281230179 0x2a008c0050002)) (q (w 0x66c00880b50206 0x1e0008005000e 0x1c0a681570051 0x2a003c001000a) (w 0x1bc00280270336 0x1002008c00100fa 0x3e409684c50f2a 0x7c4208819500aa))) (q (q (w 0x146c01980610166 0x1f4005819b04a2 0x440ab804500de 0x1e0008005000e) (w 0x42400784210f81 0x19405e80270022 0x1400380c10002 0x1400380c10156)) (q (w 0x11a002c10f0003 0x14c00040078122 0xd8432281da801f 0x3c00a80008023) (w 0x134003400f8b7e 0x3409688150dde 0xe640694007801e 0xd0404d8149063a))))) (q (q (q (q (w 0x21404180c3041a 0xdd40ef854b0122 0x7ec008819500e2 0x6c440a85eb0f32) (w 0x3c0008007025e 0xadc00540078b7e 0x4e36680068023 0x4dc1c281410145)) (q (w 0x12402e401580ea 0x1c000812b03f6 0xd7c0834017800a 0x179c03380088033) (w 0xf8c2a582650b1e 0x40fd801903be 0x14037807d0186 0x26003801700aa))) (q (q (w 0x1c00480150025 0x46c0618114800f 0x260008053000e 0x16fa009c6ef0009) (w 0x1bbc0ef84cb0012 0x1d436640098026 0x134c26b8013870a 0x4fa00ac0090002)) (q (w 0x5400084d704ca 0x260048013000e 0xf2009c1f901c5 0x242c887c10036) (w 0x53c07280070836 0xe4045811301ce 0x4b400480010836 0x3c40a862f001a)))) (q (q (q (w 0x17e42b14015800e 0x176413680150bde 0x16fc000800f0362 0x97406a808c802b) (w 0x25c0ad80370156 0x205400a8009000e 0xcbc3914015801e 0x5404883fd02be)) (q (w 0x3c40a804d0c5e 0x8432586de802f 0x140c04080030646 0x5541fc83610a72) (w 0x9b402b879702a2 0x205407e85f107b2 0x132c19f85090152 0x176400a80010afe))) (q (q (w 0x112a001c00f0362 0x8d407581c30332 0x94428d800100f2 0x9b402b879702a6) (w 0x1a5440a80fd0be2 0x419f85090b8a 0x3c0d885d9002a 0x19aa000c5bf0006)) (q (w 0xe343f181170242 0x58400b80ef01e2 0x3400a80090122 0x205400080970c5e) (w 0x42000c007001e 0x4ec09b81410146 0x24002812d0142 0x4c20e40038002)))))) (q (q (w 0x4dc05b83c3024e 0x4840a081730252 0x9ec005814f022e 0x15403a807d04ca) (w 0x45412e80d500de 0x400180970156 0x9000e 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h32 h39 h48 h55 h59 h61 h75 h95 h96 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u56 (R u32 Z1200 32) 56),(R u126 Z2375 126),(R u1 Z9 1)⟩,⟨(R u1 Z423 1),(R (R Z1443 u96 96) u124 124),(R (R Z2938 u59 59) u61 61),(R u1 Z423 1)⟩,⟨Z701,(R (R Z1794 u97 97) u103 103),Z3553,Z701⟩,⟨(R u82 Z997 82),Z2093,Z3847,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1265,(R (R (R Z2539 u81 81) u97 97) u114 114),(R u65 Z130 65)⟩,⟨Z525,(R (R Z1496 u95 95) u125 125),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z525⟩,⟨Z750,(R u39 Z1867 39),Z3618,Z750⟩,⟨Z1043,(R u98 Z2152 98),Z3895,Z1043⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u65 Z239 65)⟩,⟨Z617,(R u126 Z1546 126),Z3327,Z617⟩,⟨Z808,(R u98 Z1937 98),Z3716,Z808⟩,⟨(R u18 Z1083 18),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3975,(R u18 Z1083 18)⟩⟩,⟨⟨Z343,(R (R (R Z1392 u75 75) u95 95) u123 123),(R u56 Z2757 56),Z343⟩,⟨Z651,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3471,Z651⟩,⟨Z948,(R (R u39 Z1984 39) u55 55),Z3787,Z948⟩,⟨Z1156,(R Z2299 u61 61),Z4059,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1230 u96 96) u120 120),(R u63 Z2398 63),(R u65 Z28 65)⟩,⟨(R u65 Z450 65),Z1453,(R (R Z2959 u123 123) u125 125),(R u65 Z450 65)⟩,⟨Z719,(R u98 Z1826 98),Z3575,Z719⟩,⟨(R u82 Z1007 82),Z2106,Z3860,(R u82 Z1007 82)⟩⟩,⟨⟨Z185,Z1274,(R (R Z2619 u55 55) u59 59),Z185⟩,⟨Z531,(R u32 Z1501 32),(R u128 (R u126 Z3215 126) 128),Z531⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1888,Z3633,(R (R (R Z775 u75 75) u95 95) u111 111)⟩,⟨Z1051,(R u98 Z2160 98),(R (R Z3909 u48 48) u112 112),Z1051⟩⟩,⟨⟨Z300,(R u82 Z1328 82),(R (R Z2722 u55 55) u61 61),Z300⟩,⟨Z628,(R u63 (R u32 Z1563 32) 63),Z3335,Z628⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),Z3735,(R u82 Z906 82)⟩,⟨(R u82 Z1109 82),(R u60 Z2226 60),Z4018,(R u82 Z1109 82)⟩⟩,⟨⟨Z353,(R u60 Z1398 60),Z2789,Z353⟩,⟨Z656,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3495,Z656⟩,⟨Z952,(R u56 (R u39 Z2021 39) 56),Z3806,Z952⟩,⟨(R Z1178 u119 119),(R (R Z2323 u111 111) u125 125),Z4119,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1239,Z2488,(R u1 Z100 1)⟩,⟨Z489,(R Z1470 u61 61),Z2965,Z489⟩,⟨Z723,(R u98 Z1836 98),Z3591,Z723⟩,⟨(R u82 Z1012 82),(R Z2115 u97 97),Z3875,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1285 u81 81),(R (R Z2642 u119 119) u123 123),(R u1 Z212 1)⟩,⟨Z604,(R u32 Z1514 32),(R u126 (R Z3228 u125 125) 126),Z604⟩,⟨(R u32 Z783 32),(R (R Z1904 u97 97) u103 103),Z3641,(R u32 Z783 32)⟩,⟨Z1063,Z2185,(R (R Z3931 u48 48) u112 112),Z1063⟩⟩,⟨⟨(R u39 Z318 39),(R Z1364 u59 59),Z2736,(R u39 Z318 39)⟩,⟨Z633,(R u32 Z1617 32),Z3424,Z633⟩,⟨Z917,(R u39 Z1965 39),Z3749,Z917⟩,⟨(R u82 Z1121 82),Z2253,Z4028,(R u82 Z1121 82)⟩⟩,⟨⟨Z403,(R u60 Z1404 60),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z403⟩,⟨Z660,(R u39 Z1763 39),Z3505,Z660⟩,⟨Z962,Z2067,Z3823,Z962⟩,⟨Z1182,Z2329,(R (R Z4136 u48 48) u112 112),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1259 u17 17),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u65 Z115 65)⟩,⟨(R Z511 u66 66),Z1481,(R u126 Z2997 126),(R Z511 u66 66)⟩,⟨Z735,Z1850,Z3613,Z735⟩,⟨Z1027,(R u34 Z2134 34),Z3883,Z1027⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1299 18),(R u60 (R u56 Z2652 56) 60),(R u65 Z232 65)⟩,⟨(R Z612 u75 75),Z1534,Z3318,(R Z612 u75 75)⟩,⟨(R u32 Z794 32),(R u34 Z1917 34),Z3684,(R u32 Z794 32)⟩,⟨(R Z1070 u81 81),(R Z2196 u59 59),Z3964,(R Z1070 u81 81)⟩⟩,⟨⟨Z331,(R (R Z1388 u75 75) u95 95),(R (R Z2750 u119 119) u125 125),Z331⟩,⟨Z646,(R (R u32 Z1628 32) u64 64),Z3464,Z646⟩,⟨Z937,(R u39 Z1976 39),Z3771,Z937⟩,⟨(R Z1151 u55 55),Z2276,(R (R Z4041 u48 48) u112 112),(R Z1151 u55 55)⟩⟩,⟨⟨(R u1 Z415 1),Z1423,Z2920,(R u1 Z415 1)⟩,⟨Z669,(R Z1770 u33 33),Z3539,Z669⟩,⟨(R Z967 u81 81),Z2080,Z3830,(R Z967 u81 81)⟩,⟨(R u32 Z1190 32),(R u126 Z2363 126),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u56 (R u32 Z1202 32) 56),(R Z2377 u112 112),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z437 65),(R (R Z1445 u96 96) u124 124),Z2946,(R u65 Z437 65)⟩,⟨Z706,(R (R Z1795 u97 97) u103 103),Z3560,Z706⟩,⟨(R u82 Z998 82),Z2094,Z3849,(R u82 Z998 82)⟩⟩,⟨⟨(R Z139 u75 75),Z1267,Z2594,(R Z139 u75 75)⟩,⟨Z528,(R (R Z1497 u95 95) u125 125),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z528⟩,⟨Z752,(R u39 Z1868 39),Z3619,Z752⟩,⟨(R Z1044 u17 17),(R u98 Z2154 98),Z3896,(R Z1044 u17 17)⟩⟩,⟨⟨Z275,(R u82 Z1319 82),Z2700,Z275⟩,⟨Z618,(R u63 (R u32 Z1557 32) 63),Z3328,Z618⟩,⟨Z814,(R u98 Z1938 98),Z3719,Z814⟩,⟨(R u18 Z1094 18),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3976,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z348 u103 103),(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R Z2778 u50 50) u62 62),(R Z348 u103 103)⟩,⟨Z652,(R u98 Z1735 98),Z3488,Z652⟩,⟨Z949,Z2011,Z3789,Z949⟩,⟨Z1167,(R Z2300 u61 61),Z4060,Z1167⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1234 u96 96) u120 120),(R u63 (R u39 Z2399 39) 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z452 65),Z1455,(R (R Z2960 u123 123) u125 125),(R u65 Z452 65)⟩,⟨Z720,(R u98 Z1827 98),Z3577,Z720⟩,⟨(R u82 Z1008 82),Z2109,Z3861,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1277,(R (R Z2620 u55 55) u59 59),(R u1 Z205 1)⟩,⟨Z532,(R u32 Z1502 32),(R u128 (R u126 Z3216 126) 128),Z532⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z1898,Z3635,(R (R (R Z776 u75 75) u95 95) u111 111)⟩,⟨Z1053,Z2170,Z3918,Z1053⟩⟩,⟨⟨(R u39 Z310 39),(R u82 Z1331 82),(R (R Z2724 u55 55) u61 61),(R u39 Z310 39)⟩,⟨Z630,(R u63 Z1569 63),Z3337,Z630⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),Z3739,(R u82 Z907 82)⟩,⟨(R u82 Z1113 82),(R u60 Z2231 60),Z4023,(R u82 Z1113 82)⟩⟩,⟨⟨Z389,(R u32 Z1399 32),(R u56 Z2871 56),Z389⟩,⟨Z657,Z1746,Z3496,Z657⟩,⟨Z953,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3810,Z953⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),(R (R Z4124 u48 48) u112 112),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1247,Z2499,(R u1 Z101 1)⟩,⟨Z497,(R Z1471 u61 61),(R u60 Z2968 60),Z497⟩,⟨Z724,(R u98 Z1839 98),Z3593,Z724⟩,⟨Z1021,(R u34 Z2119 34),Z3880,Z1021⟩⟩,⟨⟨(R u65 Z226 65),(R Z1286 u81 81),(R (R Z2645 u119 119) u123 123),(R u65 Z226 65)⟩,⟨Z606,(R Z1525 u62 62),(R u63 Z3246 63),Z606⟩,⟨(R u32 Z785 32),(R u34 Z1906 34),Z3642,(R u32 Z785 32)⟩,⟨Z1064,(R Z2191 u59 59),Z3940,Z1064⟩⟩,⟨⟨(R u39 Z320 39),(R Z1366 u59 59),Z2745,(R u39 Z320 39)⟩,⟨Z634,(R u32 Z1618 32),Z3445,Z634⟩,⟨Z922,(R u39 Z1969 39),Z3756,Z922⟩,⟨Z1129,Z2258,Z4029,Z1129⟩⟩,⟨⟨Z404,(R u60 (R u32 Z1407 32) 60),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z404⟩,⟨Z663,(R u39 Z1764 39),Z3521,Z663⟩,⟨Z963,Z2070,Z3826,Z963⟩,⟨(R u32 Z1184 32),(R (R Z2355 u48 48) u62 62),(R (R Z4138 u48 48) u112 112),(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1260 u17 17),Z2525,(R u65 Z117 65)⟩,⟨Z518,Z1490,(R u126 Z2998 126),Z518⟩,⟨Z747,Z1852,Z3614,Z747⟩,⟨Z1037,(R u98 Z2145 98),Z3884,Z1037⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1302 18),(R u56 Z2654 56),(R u65 Z233 65)⟩,⟨(R Z613 u75 75),(R u126 Z1535 126),Z3319,(R Z613 u75 75)⟩,⟨(R Z799 u48 48),(R u34 Z1922 34),Z3686,(R Z799 u48 48)⟩,⟨(R Z1074 u81 81),Z2198,Z3965,(R Z1074 u81 81)⟩⟩,⟨⟨Z332,(R (R Z1389 u95 95) u123 123),(R (R Z2752 u119 119) u125 125),Z332⟩,⟨Z647,(R (R u32 Z1629 32) u64 64),Z3465,Z647⟩,⟨(R Z938 u17 17),(R (R u39 Z1979 39) u55 55),Z3773,(R Z938 u17 17)⟩,⟨(R Z1153 u55 55),Z2281,Z4044,(R Z1153 u55 55)⟩⟩,⟨⟨(R u1 Z417 1),Z1428,(R (R Z2933 u59 59) u61 61),(R u1 Z417 1)⟩,⟨Z670,Z1780,Z3540,Z670⟩,⟨(R u18 Z971 18),(R Z2088 u33 33),Z3835,(R u18 Z971 18)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2364,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1211,(R u63 Z2394 63),(R u65 Z24 65)⟩,⟨(R u65 Z440 65),Z1447,Z2948,(R u65 Z440 65)⟩,⟨Z709,(R u34 Z1801 34),Z3572,Z709⟩,⟨(R u82 Z999 82),Z2102,Z3854,(R u82 Z999 82)⟩⟩,⟨⟨Z172,Z1268,(R (R Z2615 u55 55) u59 59),Z172⟩,⟨Z529,(R (R Z1499 u95 95) u125 125),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z529⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1886,Z3620,(R (R (R Z773 u75 75) u95 95) u111 111)⟩,⟨(R Z1046 u17 17),(R u98 Z2157 98),Z3897,(R Z1046 u17 17)⟩⟩,⟨⟨Z287,(R u82 Z1323 82),Z2710,Z287⟩,⟨Z621,(R u63 (R u32 Z1560 32) 63),Z3331,Z621⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1942 98),Z3722,(R (R Z829 u96 96) u112 112)⟩,⟨(R u82 Z1103 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3978,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z349 u103 103),Z1394,(R u126 Z2787 126),(R Z349 u103 103)⟩,⟨Z653,(R u98 Z1736 98),Z3491,Z653⟩,⟨Z950,(R u56 (R u39 Z2014 39) 56),Z3792,Z950⟩,⟨(R Z1176 u95 95),(R Z2302 u61 61),Z4114,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨Z88,Z1235,(R u63 Z2401 63),Z88⟩,⟨(R Z455 u75 75),Z1464,(R (R Z2961 u123 123) u125 125),(R Z455 u75 75)⟩,⟨Z721,(R u98 Z1828 98),Z3579,Z721⟩,⟨(R u82 Z1009 82),(R Z2112 u97 97),Z3866,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1280,Z2636,(R u1 Z206 1)⟩,⟨Z536,(R u32 Z1503 32),(R u128 (R u126 Z3217 126) 128),Z536⟩,⟨Z777,(R (R Z1900 u97 97) u103 103),Z3637,Z777⟩,⟨Z1057,Z2174,Z3919,Z1057⟩⟩,⟨⟨(R u39 Z315 39),Z1341,(R (R Z2726 u55 55) u61 61),(R u39 Z315 39)⟩,⟨Z631,(R u63 Z1571 63),Z3339,Z631⟩,⟨(R u82 Z910 82),Z1955,Z3745,(R u82 Z910 82)⟩,⟨(R u82 Z1115 82),(R u60 Z2233 60),Z4024,(R u82 Z1115 82)⟩⟩,⟨⟨Z400,(R u60 (R u32 Z1401 32) 60),(R u56 Z2872 56),Z400⟩,⟨Z658,(R u39 Z1751 39),Z3498,Z658⟩,⟨Z960,Z2064,Z3813,Z960⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),Z4127,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1248,(R (R (R Z2511 u17 17) u33 33) u50 50),(R u1 Z102 1)⟩,⟨Z498,(R Z1473 u61 61),(R u60 Z2969 60),Z498⟩,⟨Z725,(R u98 Z1840 98),Z3596,Z725⟩,⟨Z1023,(R u34 Z2122 34),Z3881,Z1023⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1293 18),(R (R Z2646 u119 119) u123 123),(R u65 Z227 65)⟩,⟨Z607,Z1532,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z607⟩,⟨(R u32 Z789 32),(R u34 Z1910 34),Z3680,(R u32 Z789 32)⟩,⟨Z1065,(R Z2193 u59 59),(R (R Z3952 u48 48) u112 112),Z1065⟩⟩,⟨⟨Z328,(R Z1367 u59 59),(R (R Z2747 u119 119) u125 125),Z328⟩,⟨Z643,(R u32 Z1620 32),Z3452,Z643⟩,⟨Z934,(R u39 Z1971 39),Z3763,Z934⟩,⟨Z1135,(R (R Z2270 u112 112) u124 124),Z4034,Z1135⟩⟩,⟨⟨Z405,(R u60 (R u32 Z1412 32) 60),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z405⟩,⟨Z664,(R u39 Z1765 39),Z3524,Z664⟩,⟨(R Z964 u81 81),Z2076,Z3828,(R Z964 u81 81)⟩,⟨(R u56 Z1186 56),(R u126 Z2361 126),Z4153,(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1262,(R (R (R Z2537 u81 81) u97 97) u114 114),(R u65 Z126 65)⟩,⟨Z522,(R Z1494 u95 95),(R (R Z3015 u114 114) u124 124),Z522⟩,⟨Z748,(R u39 Z1854 39),Z3616,Z748⟩,⟨Z1038,(R u98 Z2148 98),Z3885,Z1038⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),(R u60 (R u56 Z2664 56) 60),(R u65 Z237 65)⟩,⟨(R Z615 u75 75),(R u126 Z1536 126),Z3321,(R Z615 u75 75)⟩,⟨Z804,(R u98 Z1932 98),Z3704,Z804⟩,⟨(R u18 Z1077 18),(R (R Z2217 u111 111) u123 123),Z3971,(R u18 Z1077 18)⟩⟩,⟨⟨Z334,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2753,Z334⟩,⟨Z648,(R (R u32 Z1630 32) u64 64),Z3467,Z648⟩,⟨(R Z940 u17 17),(R (R u39 Z1982 39) u55 55),Z3774,(R Z940 u17 17)⟩,⟨(R Z1154 u55 55),Z2294,Z4045,(R Z1154 u55 55)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1441 u96 96),(R (R Z2934 u59 59) u61 61),(R u1 Z420 1)⟩,⟨Z671,Z1781,Z3542,Z671⟩,⟨(R u18 Z972 18),(R Z2089 u33 33),Z3837,(R u18 Z972 18)⟩,⟨(R u56 Z1192 56),(R u126 Z2365 126),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1214,(R u63 (R u39 Z2396 39) 63),(R u65 Z25 65)⟩,⟨(R u65 Z449 65),Z1452,Z2958,(R u65 Z449 65)⟩,⟨Z718,(R u34 Z1802 34),Z3574,Z718⟩,⟨(R u82 Z1000 82),Z2103,Z3858,(R u82 Z1000 82)⟩⟩,⟨⟨Z184,Z1273,(R (R Z2616 u55 55) u59 59),Z184⟩,⟨Z530,Z1500,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z530⟩,⟨(R (R Z774 u95 95) u111 111),Z1887,Z3632,(R (R Z774 u95 95) u111 111)⟩,⟨(R Z1048 u17 17),(R u98 Z2158 98),Z3901,(R Z1048 u17 17)⟩⟩,⟨⟨Z288,(R u82 Z1325 82),(R (R Z2721 u55 55) u61 61),Z288⟩,⟨Z622,(R u63 (R u32 Z1562 32) 63),Z3333,Z622⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1943 98),Z3726,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1107 82),Z2223,Z4017,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z352 u103 103),(R u32 Z1395 32),(R u126 Z2788 126),(R Z352 u103 103)⟩,⟨Z654,(R u98 Z1739 98),Z3493,Z654⟩,⟨Z951,(R u56 (R u39 Z2017 39) 56),Z3803,Z951⟩,⟨(R (R Z1177 u95 95) u119 119),Z2320,(R (R Z4115 u48 48) u112 112),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1236,(R u63 (R u39 Z2402 39) 63),(R u1 Z99 1)⟩,⟨Z486,(R Z1469 u61 61),(R (R Z2964 u123 123) u125 125),Z486⟩,⟨Z722,(R u98 Z1829 98),Z3589,Z722⟩,⟨(R u82 Z1011 82),(R Z2114 u97 97),Z3868,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1282 u81 81),(R (R Z2641 u119 119) u123 123),(R u1 Z211 1)⟩,⟨Z565,(R u32 Z1512 32),(R u128 (R u126 Z3219 126) 128),Z565⟩,⟨(R u32 Z780 32),(R (R Z1901 u97 97) u103 103),Z3639,(R u32 Z780 32)⟩,⟨Z1058,Z2179,Z3923,Z1058⟩⟩,⟨⟨(R u39 Z316 39),(R Z1363 u59 59),Z2732,(R u39 Z316 39)⟩,⟨Z632,(R u63 Z1572 63),Z3341,Z632⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u39 Z1962 39),Z3746,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1120 82),(R Z2245 u48 48),(R (R Z4025 u48 48) u112 112),(R u82 Z1120 82)⟩⟩,⟨⟨Z401,(R u60 Z1403 60),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z401⟩,⟨Z659,(R u39 Z1752 39),Z3500,Z659⟩,⟨Z961,Z2065,Z3817,Z961⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),(R (R Z4135 u48 48) u112 112),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1251,(R (R (R Z2512 u17 17) u33 33) u50 50),(R u1 Z104 1)⟩,⟨(R Z510 u66 66),Z1479,(R (R Z2990 u50 50) u62 62),(R Z510 u66 66)⟩,⟨Z729,(R u98 Z1841 98),Z3602,Z729⟩,⟨Z1025,(R u34 Z2131 34),Z3882,Z1025⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1297 18),Z2647,(R u65 Z231 65)⟩,⟨Z610,(R u126 Z1533 126),Z3317,Z610⟩,⟨(R u32 Z791 32),(R u34 Z1916 34),Z3682,(R u32 Z791 32)⟩,⟨Z1069,(R Z2195 u59 59),Z3963,Z1069⟩⟩,⟨⟨Z329,Z1369,(R (R Z2748 u119 119) u125 125),Z329⟩,⟨Z645,(R u32 Z1623 32),Z3463,Z645⟩,⟨Z935,(R u39 Z1973 39),Z3765,Z935⟩,⟨Z1141,(R (R Z2275 u112 112) u124 124),Z4040,Z1141⟩⟩,⟨⟨Z406,(R u60 (R u32 Z1413 32) 60),Z2912,Z406⟩,⟨Z665,Z1766,Z3538,Z665⟩,⟨(R Z966 u81 81),Z2077,Z3829,(R Z966 u81 81)⟩,⟨(R u32 Z1187 32),Z2362,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1264,(R (R (R Z2538 u81 81) u97 97) u114 114),(R u65 Z127 65)⟩,⟨Z524,(R (R Z1495 u95 95) u125 125),(R u60 Z3086 60),Z524⟩,⟨Z749,(R u39 Z1866 39),Z3617,Z749⟩,⟨Z1039,(R u98 Z2151 98),Z3886,Z1039⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1306 18),(R u60 (R u56 Z2665 56) 60),(R u65 Z238 65)⟩,⟨(R Z616 u75 75),(R u126 Z1545 126),Z3325,(R Z616 u75 75)⟩,⟨Z805,(R u98 Z1936 98),Z3706,Z805⟩,⟨(R u18 Z1081 18),(R (R Z2218 u75 75) u111 111),(R (R Z3972 u48 48) u112 112),(R u18 Z1081 18)⟩⟩,⟨⟨Z340,(R (R Z1391 u75 75) u123 123),(R u56 Z2756 56),Z340⟩,⟨Z650,(R (R u32 Z1631 32) u64 64),Z3469,Z650⟩,⟨(R Z941 u17 17),(R (R u39 Z1983 39) u55 55),Z3786,(R Z941 u17 17)⟩,⟨(R Z1155 u55 55),(R Z2297 u61 61),(R (R Z4056 u48 48) u112 112),(R Z1155 u55 55)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1442 u96 96) u124 124),(R (R Z2935 u59 59) u61 61),(R u1 Z421 1)⟩,⟨Z694,Z1792,Z3543,Z694⟩,⟨(R u18 Z981 18),Z2091,Z3845,(R u18 Z981 18)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u126 Z2374 126),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
