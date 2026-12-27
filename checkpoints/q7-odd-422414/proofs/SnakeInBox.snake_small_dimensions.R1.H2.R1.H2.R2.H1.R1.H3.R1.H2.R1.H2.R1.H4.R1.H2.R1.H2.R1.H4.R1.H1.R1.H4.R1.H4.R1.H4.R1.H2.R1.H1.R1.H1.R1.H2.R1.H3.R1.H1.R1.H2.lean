import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10604068894) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677893785) (lf 15638012041) (lf 64329148424243)) (node (node (lf 17043571204107) (lf 12482797626) (lf 17043571204107) (lf 17043571204107)) (lf 7315234859) (lf 14832836821) (lf 1139548161054572732)) (node (node (lf 118207768879251) (lf 136354475212896) (lf 118207768879251) (lf 118207768879251)) (lf 1548469) (lf 9224371956933029675210) (lf 3342661)) (node (lf 8043618172539877081226) (lf 139101174472891) (lf 860261) (lf 100065222246416))) (node (node (node (lf 4764852231) (lf 14362632278) (lf 4764852231) (lf 4764852231)) (lf 811043) (lf 14832738507) (lf 68727597867123)) (node (node (lf 97316511015053) (lf 119859653066816) (lf 97316511015053) (lf 97316511015053)) (lf 3288719399) (lf 999917878962176198) (lf 3383707)) (node (node (lf 7896026205551422750854) (lf 138553901154406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282405017) (lf 105181121517887267174711324) (lf 3391835)) (node (lf 8117414155484147122316) (lf 175926223011872) (lf 1044962122311188646) (lf 85772107743256))) (node (node (node (lf 110511187435657) (lf 16912769148) (lf 110511187435657) (lf 110511187435657)) (lf 1026919682631073954) (lf 1513271052548505616) (lf 9298276040562678857908)) (node (node (lf 10134659219) (lf 15435874371) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 119311441764505) (lf 3490079)) (node (lf 32437673631771) (lf 1116998272919437480) (lf 139103053652125) (lf 3309929)) (node (lf 1318945) (lf 11953940565911115726914) (lf 7315742763) (lf 138548666662936))) (node (node (node (lf 13624270987) (lf 16912449582) (lf 13624270987) (lf 13624270987)) (lf 1384615) (lf 8043744303020015894674) (lf 16846119099)) (node (node (lf 99516339658901) (lf 136353804124246) (lf 99516339658901) (lf 99516339658901)) (lf 133602810945683) (lf 9150562459341049888920) (lf 3359035)) (node (lf 120407060603027) (lf 1126003273486385306) (lf 6510321753) (lf 3506553)) (node (lf 53330676293661) (lf 15503909063) (lf 876647) (lf 10469851164)))) (node (node (node (node (lf 1597575) (lf 376867) (lf 1597575) (lf 1597575)) (lf 123708011454621) (lf 12175328511995280900106) (lf 1666395090623021106)) (node (node (lf 25840603750407) (lf 123157785346106) (lf 25840603750407) (lf 25840603750407)) (lf 7315234829) (lf 14832803989) (lf 2048222)) (node (node (lf 100615582834823) (lf 1876074) (lf 100615582834823) (lf 100615582834823)) (lf 16443220149) (lf 9224362949183415074970) (lf 3293515)) (node (lf 51131384569883) (lf 139100906021037) (lf 1908965) (lf 13087408144))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (lf 1859747) (lf 14832738445) (lf 112434676543674628493180980)) (node (node (lf 792713258540826760) (lf 126456722931776) (lf 792713258540826760) (lf 792713258540826760)) (lf 3154436111) (lf 999917328870719638) (lf 3277077)) (node (node (lf 10330573015638421454856) (lf 16912449642) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 16711688375) (lf 123709890977949) (lf 3244381)) (node (lf 17044242358287) (lf 12953460897) (lf 108807456308923179341512744) (lf 100065759117336))) (node (node (node (lf 1138699) (lf 548910) (lf 1138699) (lf 1138699)) (lf 56628540203047) (lf 50033618214931) (lf 206716307144792)) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (lf 132504104607889) (lf 136903762043081) (lf 3260709)) (node (lf 32437673615379) (lf 33539064487963) (lf 9298154428528259072156) (lf 3309933)) (node (lf 53328528793629) (lf 1745097) (lf 13355929156955920744490) (lf 10469359644))) (node (node (node (lf 15944059559947) (lf 13087719478) (lf 15944059559947) (lf 15944059559947)) (lf 15637815465) (lf 1744981) (lf 68727329235005)) (node (node (lf 1237015) (lf 15369715802) (lf 1237015) (lf 1237015)) (lf 6863008549520194945170) (lf 51133398278171) (lf 3350935)) (node (lf 102815008776339) (lf 35738222026805) (lf 123710025179297) (lf 3375485)) (node (lf 53330676293649) (lf 8486466154191170060422) (lf 1974385) (lf 138548935098396)))) (node (node (node (node (lf 1335443) (lf 12482723875) (lf 1335443) (lf 1335443)) (lf 123708011454609) (lf 981896882577490058) (lf 138005018468531)) (node (node (lf 87420906365063) (lf 12483117114) (lf 87420906365063) (lf 87420906365063)) (lf 15906218155) (lf 48934106587159) (lf 3260675)) (node (node (lf 118208171532435) (lf 16643981413) (lf 118208171532435) (lf 118208171532435)) (lf 170427993702422) (lf 53332555817037) (lf 3277139)) (node (lf 121506840682651) (lf 106115557073053) (lf 7047274535) (lf 9664503824))) (node (node (node (lf 13355901063) (lf 868387) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 14899822790) (lf 139104664576213)) (node (node (lf 1543675923) (lf 136352327729216) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 66526963769431) (lf 3522841)) (node (node (lf 10805780629) (lf 136355683172466) (lf 10805780629) (lf 10805780629)) (lf 12953493657) (lf 121510733389981) (lf 3440993)) (node (lf 1288046537603203086) (lf 614467) (lf 136904835915977) (lf 117657945423896))) (node (node (node (lf 5033287691) (lf 15033172014) (lf 5033287691) (lf 5033287691)) (lf 1035920284480454790) (lf 133605092925651) (lf 16712114393)) (node (node (lf 14161436819) (lf 16913031292) (lf 14161436819) (lf 14161436819)) (lf 63225878470707) (lf 123709622493337) (lf 3162419)) (node (lf 50031738740763) (lf 1414163272302936090) (lf 15101321375) (lf 3391859)) (node (lf 35736342749201) (lf 1876181) (lf 139104396091597) (lf 10469531676))) (node (node (node (lf 112709673787531) (lf 15369420854) (lf 112709673787531) (lf 112709673787531)) (lf 1400875) (lf 7852466261) (lf 1711436585126035516)) (node (node (lf 47830836387863) (lf 136354072559706) (lf 47830836387863) (lf 47830836387863)) (lf 3557187605) (lf 1558296054712582170) (lf 3506497)) (node (lf 120409073901723) (lf 68723570860077) (lf 123709958095008) (lf 3539325)) (node (lf 123705863954589) (lf 860233) (lf 7584161841) (lf 102265185058846)))) (node (node (node (node (lf 2617319431) (lf 1597475) (lf 2617319431) (lf 2617319431)) (lf 8265006124671624741008) (lf 761933) (lf 1099011914909499570)) (node (node (lf 10671480967) (lf 138550948364346) (lf 10671480967) (lf 10671480967)) (lf 12684992653) (lf 1540279456911376406) (lf 3350935)) (node (node (lf 118209782210711) (lf 15435907174) (lf 118209782210711) (lf 118209782210711)) (lf 12282290327) (lf 68725718605853) (lf 3424599)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 128108608413863) (lf 131951059927056))) (node (node (node (lf 22541666230281) (lf 16241680498) (lf 22541666230281) (lf 22541666230281)) (lf 1876137) (lf 122059348295822) (lf 139104664330421)) (node (node (lf 5570224147) (lf 14630469699) (lf 5570224147) (lf 5570224147)) (lf 35737416572945) (lf 53332287234073) (lf 3522845)) (node (lf 14563942553) (lf 16711688361) (lf 139103322218701) (lf 3162467)) (node (lf 999887088878043286) (lf 1663171) (lf 132506789159081) (lf 126454038577176))) (node (node (node (lf 11476770955) (lf 868398) (lf 11476770955) (lf 11476770955)) (lf 3288670217) (lf 120410953375891) (lf 16980599003)) (node (node (lf 10182981059645553156114) (lf 15369683030) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 102816619602099) (lf 136904298930329) (lf 3408183)) (node (lf 87421711769739) (lf 138001260109979) (lf 1827031) (lf 3375481)) (node (lf 35736342732825) (lf 14430052551) (lf 1135037413527748780) (lf 123155772080156))) (node (node (node (lf 112710479126669) (lf 133053121708086) (lf 112710479126669) (lf 112710479126669)) (lf 102815948431499) (lf 14564368595) (lf 139105067049149)) (node (node (lf 47830836371463) (lf 126458870415456) (lf 47830836371463) (lf 47830836371463)) (lf 7852171285) (lf 121510733439131) (lf 3195205)) (node (lf 8043492070650799079562) (lf 68723839311901) (lf 106993846205060452603936802) (lf 86871082516496)) (node (lf 106113677910161) (lf 15638012103) (lf 16175169712) (lf 119857371365406))))) (node (node (node (node (node (lf 1138823) (lf 131951999451166) (lf 1138823) (lf 1138823)) (lf 123705863938201) (lf 1044953874296258696) (lf 1666395641519816786)) (node (node (lf 17043571204103) (lf 13087752250) (lf 17043571204103) (lf 17043571204103)) (lf 4094042157) (lf 16443449557) (lf 1139548160517701820)) (node (node (lf 87421443301511) (lf 138553498501216) (lf 87421443301511) (lf 87421443301511)) (lf 1482901) (lf 8191345281055680184474) (lf 3162439)) (node (lf 1286173) (lf 103916399665309) (lf 893029) (lf 102264245534736))) (node (node (node (lf 4764917767) (lf 14630469667) (lf 4764917767) (lf 4764917767)) (lf 1368227) (lf 15906480331) (lf 66528306159701)) (node (node (lf 97317584773263) (lf 123158187999296) (lf 97317584773263) (lf 97317584773263)) (lf 3288719375) (lf 8191327264458147414166) (lf 3244301)) (node (node (lf 1253401) (lf 16107044970) (lf 1253401) (lf 1253401)) (lf 16711606453) (lf 123709890978005) (lf 3440987)) (node (lf 8117414157133615890572) (lf 1441187618913386528) (lf 127558852591782) (lf 86871619387416))) (node (node (node (lf 110512261177481) (lf 12214255662) (lf 110512261177481) (lf 110512261177481)) (lf 1368103) (lf 1728595) (lf 2039929)) (node (node (lf 10403094675) (lf 15436636262) (lf 10403094675) (lf 10403094675)) (lf 106114751733905) (lf 123709622509769) (lf 3522847)) (node (lf 50029859676187) (lf 1116992775226982552) (lf 8265136760400524181660) (lf 3359083)) (node (lf 18144022470681) (lf 1679555) (lf 59930565173323) (lf 86871887822876))) (node (node (node (lf 11476885643) (lf 102266795671606) (lf 11476885643) (lf 11476885643)) (lf 15637749927) (lf 8929188018558074372242) (lf 1135045111048782010)) (node (node (lf 117108525703317) (lf 138552827412566) (lf 117108525703317) (lf 117108525703317)) (lf 102816619585683) (lf 9150593986187843141784) (lf 3391803)) (node (lf 102814874558603) (lf 9224218816401005428890) (lf 53332555800609) (lf 3539321)) (node (lf 35736342700049) (lf 14430036103) (lf 876591) (lf 131951865233436)))) (node (node (node (node (lf 1204363) (lf 1335342) (lf 1204363) (lf 1204363)) (lf 106113677861009) (lf 14698520779) (lf 134706483585203)) (node (node (lf 9961448974183116652550) (lf 12483076154) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 11879686315) (lf 16443416725) (lf 3162371)) (node (node (lf 118207768879239) (lf 16107044965) (lf 118207768879239) (lf 118207768879239)) (lf 16443154581) (lf 9224371956382669815962) (lf 3342667)) (node (lf 51131384569877) (lf 139100906021021) (lf 1941733) (lf 117657408552976))) (node (node (node (lf 11208351879) (lf 1876131) (lf 11208351879) (lf 11208351879)) (lf 434221) (lf 15906480269) (lf 139104933028083)) (node (node (lf 792721505079378060) (lf 12885770304) (lf 792721505079378060) (lf 792721505079378060)) (lf 11142049619144025096206) (lf 1777753) (lf 3375385)) (node (node (lf 10268893333) (lf 133057014022256) (lf 10268893333) (lf 10268893333)) (lf 12282306713) (lf 139103053766869) (lf 3318163)) (node (lf 1288047087694594070) (lf 106115489988768) (lf 136905372803303) (lf 102264782405656))) (node (node (node (lf 1006739467) (lf 1597486) (lf 1006739467) (lf 1006739467)) (lf 127005875314855) (lf 102158438002440724053245970) (lf 206716307046488)) (node (node (lf 14161207443) (lf 16107724912) (lf 14161207443) (lf 14161207443)) (lf 864788446778294416) (lf 119311441666201) (lf 3309861)) (node (lf 50029859659795) (lf 32439015923739) (lf 15101321435) (lf 3211631)) (node (lf 18144022437905) (lf 1876169) (lf 1941613) (lf 100066027552796))) (node (node (node (lf 9887797121270329483274) (lf 117659958689846) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1384585) (lf 5973385299) (lf 1711436585663037532)) (node (node (lf 17044108140563) (lf 126458467762266) (lf 17044108140563) (lf 17044108140563)) (lf 8929043885775664726162) (lf 51133398212635) (lf 3375425)) (node (lf 120407194820755) (lf 35738222026781) (lf 123709890961569) (lf 3391869)) (node (lf 88521357631641) (lf 598087) (lf 925805) (lf 10940039198)))) (node (node (node (node (lf 1597587) (lf 12483584058) (lf 1597587) (lf 1597587)) (lf 8264866511433774596240) (lf 1679437) (lf 1126034063570518226)) (node (node (lf 9731956871) (lf 131953878499386) (lf 9731956871) (lf 9731956871)) (lf 12685025453) (lf 1540279456911474758) (lf 3285391)) (node (node (lf 118209782145171) (lf 16644874360) (lf 118209782145171) (lf 118209782145171)) (lf 170427993604118) (lf 68725987057755) (lf 3342675)) (node (lf 103914386186381) (lf 139101174472877) (lf 57731273252903) (lf 15369109520))) (node (node (node (lf 13356032135) (lf 1335402) (lf 13356032135) (lf 13356032135)) (lf 1482915) (lf 13557612686) (lf 139104664576181)) (node (node (lf 1812111379) (lf 138551351017536) (lf 1812111379) (lf 1812111379)) (lf 35737416622097) (lf 53332287348761) (lf 3244315)) (node (node (lf 10268876937) (lf 138554706460786) (lf 10268876937) (lf 10268876937)) (lf 16711688373) (lf 139103053766813) (lf 3490145)) (node (lf 122606352326811) (lf 680003) (lf 136904835915945) (lf 119856968712216))) (node (node (node (lf 5033385995) (lf 827438) (lf 5033385995) (lf 5033385995)) (lf 1384489) (lf 118211795902611) (lf 16712016089)) (node (node (lf 7748434236364146507923) (lf 119861129461846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225610002451) (lf 136903762026649) (lf 3277107)) (node (lf 50031738707987) (lf 1414162721943142426) (lf 14967070935) (lf 3424627)) (node (lf 53328528793617) (lf 1026937276964864194) (lf 139104396091565) (lf 13087506460))) (node (node (node (lf 95118293049483) (lf 126456051843126) (lf 95118293049483) (lf 95118293049483)) (lf 32438747504683) (lf 7852499029) (lf 139105067245789)) (node (node (lf 47830433718279) (lf 138553095848026) (lf 47830433718279) (lf 47830433718279)) (lf 7852171315) (lf 1558295504352788506) (lf 3522881)) (node (lf 120409073868947) (lf 68723570860061) (lf 123709958062240) (lf 3383707)) (node (lf 88521357598865) (lf 598025) (lf 132507057856689) (lf 105563719991326)))) (node (node (node (node (lf 4764803079) (lf 1335363) (lf 4764803079) (lf 4764803079)) (lf 8265006124671490523280) (lf 893005) (lf 9224471048769685307570)) (node (node (lf 711647915559436422) (lf 12885450816) (lf 711647915559436422) (lf 711647915559436422)) (lf 15906349229) (lf 1540278906820018198) (lf 3449251)) (node (node (lf 118209782145159) (lf 131956831289446) (lf 118209782145159) (lf 118209782145159)) (lf 100617327796375) (lf 68725987057749) (lf 3490135)) (node (lf 8117288054694580748428) (lf 9298010295745849426076) (lf 127008828350631) (lf 133050571571216))) (node (node (node (lf 40133852274697) (lf 16643981347) (lf 40133852274697) (lf 40133852274697)) (lf 1482925) (lf 6510190609) (lf 9298276040563618513076)) (node (node (lf 3422773267) (lf 14631329882) (lf 3422773267) (lf 3422773267)) (lf 62126769446929) (lf 66526963769369) (lf 3359007)) (node (lf 14563877001) (lf 16711688345) (lf 123709890863261) (lf 3195235)) (node (lf 999887088878043278) (lf 1728707) (lf 9150634525732254580904) (lf 10201415704))) (node (node (node (lf 13624254603) (lf 16107044910) (lf 13624254603) (lf 13624254603)) (lf 7046832169) (lf 133605092909203) (lf 16980598971)) (node (node (lf 86321931657363) (lf 126458199326806) (lf 86321931657363) (lf 86321931657363)) (lf 100617462112403) (lf 136903761928345) (lf 3424567)) (node (lf 102815008792731) (lf 846779546229620890) (lf 14967038111) (lf 3408249)) (node (lf 53328528777241) (lf 15503794375) (lf 925803) (lf 10469810204))) (node (node (node (lf 918828891648401546) (lf 136351656640566) (lf 918828891648401546) (lf 918828891648401546)) (lf 102266125508770) (lf 14832804051) (lf 139104127525053)) (node (node (lf 47832447049751) (lf 15033253984) (lf 47832447049751) (lf 47832447049751)) (lf 1482931) (lf 122610245066907) (lf 3227973)) (node (lf 8043618172539944263826) (lf 106115557187765) (lf 1035953273856082082) (lf 9663963152)) (node (lf 123705863954577) (lf 13490512009) (lf 16175136944) (lf 123155906297886))))) (node (node (node (node (node (lf 1204359) (lf 136350046027806) (lf 1204359) (lf 1204359)) (lf 106113677893777) (lf 1663051) (lf 1666395641519816754)) (node (node (lf 25840603766799) (lf 117660227125306) (lf 25840603766799) (lf 25840603766799)) (lf 7315267629) (lf 14564368533) (lf 1139544861982818492)) (node (node (lf 100615985504407) (lf 15436914790) (lf 100615985504407) (lf 100615985504407)) (lf 2007221) (lf 9224371956933029675162) (lf 3211591)) (node (lf 33537319477275) (lf 139100906021045) (lf 958565) (lf 105562780467216))) (node (node (node (lf 9597689991) (lf 14631067738) (lf 9597689991) (lf 9597689991)) (lf 1400995) (lf 13758980237) (lf 68727597867061)) (node (node (lf 6493974569610265067656) (lf 12885729344) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3154468903) (lf 999917878962176150) (lf 3244303)) (node (node (lf 84628054144109948558278664) (lf 16241279082) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12953510057) (lf 123709890977997) (lf 3490139)) (node (lf 1302559) (lf 175926222913568) (lf 127008761233574) (lf 10939990040))) (node (node (node (lf 900812294115631238) (lf 12482723886) (lf 900812294115631238) (lf 900812294115631238)) (lf 30239724216359) (lf 50033618231379) (lf 1693419988130267224)) (node (node (lf 14161191059) (lf 868419) (lf 14161191059) (lf 14161191059)) (lf 132504104607913) (lf 136904298930391) (lf 3178789)) (node (lf 50029725442067) (lf 1116998272785121432) (lf 9298167940976811344028) (lf 3244397)) (node (lf 18144022470673) (lf 1745091) (lf 7181459531) (lf 10469269532))) (node (node (node (lf 13624369291) (lf 105565330604086) (lf 13624369291) (lf 13624369291)) (lf 1450153) (lf 8929206032956583854226) (lf 2072701)) (node (node (lf 954862087250813074) (lf 123159932829786) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213631667) (lf 9150593986187708924056) (lf 3506491)) (node (lf 120407060603019) (lf 1126002723126591642) (lf 6510321697) (lf 3187075)) (node (lf 53328528744465) (lf 15503777927) (lf 843823) (lf 133051376877596)))) (node (node (node (node (lf 1335435) (lf 12214255651) (lf 1335435) (lf 1335435)) (lf 123705863905425) (lf 13758980235) (lf 138005018599635)) (node (node (lf 87420906365067) (lf 15369453626) (lf 87420906365067) (lf 87420906365067)) (lf 12684992683) (lf 9003002018649834406036) (lf 3187075)) (node (node (lf 118209782161559) (lf 16108003440) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 1810525) (lf 3244369)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 2007269) (lf 119856431841296))) (node (node (node (lf 13355835527) (lf 15435874339) (lf 13355835527) (lf 13355835527)) (lf 10773348927599370633250) (lf 1062970472097464460) (lf 136905641320661)) (node (node (lf 792721505079378056) (lf 131954281152576) (lf 792721505079378056) (lf 792721505079378056)) (lf 1450033) (lf 53332287348821) (lf 3424537)) (node (node (lf 10805780631) (lf 136355548954736) (lf 10805780631) (lf 10805780631)) (lf 16711606441) (lf 121510733455517) (lf 3375457)) (node (lf 1288047087694594062) (lf 1597507) (lf 132506789404873) (lf 105563317338136))) (node (node (node (lf 2885787659) (lf 14362001454) (lf 2885787659) (lf 2885787659)) (lf 127005875298439) (lf 102158438020455122562727954) (lf 136905641238745)) (node (node (lf 12013756563) (lf 16241942642) (lf 12013756563) (lf 12013756563)) (lf 1080961228892078224) (lf 136903762043033) (lf 3326245)) (node (lf 32437673615371) (lf 1414163272303001642) (lf 15101321431) (lf 3285391)) (node (lf 35736342749209) (lf 1745101) (lf 68727060930667) (lf 102265050841116))) (node (node (node (lf 86321394720907) (lf 119858981978166) (lf 86321394720907) (lf 86321394720907)) (lf 1908905) (lf 6241820755) (lf 1711436585663037500)) (node (node (lf 17044108140551) (lf 14630600794) (lf 17044108140551) (lf 17044108140551)) (lf 8929061900174174208146) (lf 1558296054712647754) (lf 3408193)) (node (lf 102815008776331) (lf 68723839311931) (lf 123709958095064) (lf 3416479)) (node (lf 88521357631633) (lf 7047028807) (lf 925801) (lf 10603577374)))) (node (node (node (node (lf 873787397950750854) (lf 12885426211) (lf 873787397950750854) (lf 873787397950750854)) (lf 8265006124671624773784) (lf 630859) (lf 1126034063570518194)) (node (node (lf 10671497359) (lf 133053390143546) (lf 10671497359) (lf 10671497359)) (lf 11879686285) (lf 12617969311018801217558) (lf 3293443)) (node (node (lf 100615985488007) (lf 16912449637) (lf 100615985488007) (lf 100615985488007)) (lf 1396146124410372118) (lf 53332555816989) (lf 3359063)) (node (lf 121508719763613) (lf 139101174472861) (lf 6913024071) (lf 126453501706256))) (node (node (node (lf 7305658333200028598407) (lf 16107044899) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417385) (lf 14899822734) (lf 139104933028053)) (node (node (lf 3422724115) (lf 14362001475) (lf 3422724115) (lf 3422724115)) (lf 62126769446959) (lf 66526426882073) (lf 3391773)) (node (node (lf 14563877013) (lf 138555109113976) (lf 14563877013) (lf 14563877013)) (lf 16711590041) (lf 139103322218709) (lf 3514795)) (node (lf 88521357582479) (lf 811075) (lf 136905372803273) (lf 123155503644696))) (node (node (node (lf 9597722763) (lf 1876014) (lf 9597722763) (lf 9597722763)) (lf 3288670247) (lf 133605361361107) (lf 136905574121688)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 92487031301390908245950482) (lf 136904298930377) (lf 3309875)) (node (lf 85232590957988797898440714) (lf 103916399648923) (lf 1827035) (lf 3309941)) (node (lf 53330676293663) (lf 1630279) (lf 132507057627309) (lf 117658213859356))) (node (node (node (lf 112710479093899) (lf 12214681654) (lf 112710479093899) (lf 112710479093899)) (lf 58827831894059) (lf 6241820693) (lf 139105067180253)) (node (node (lf 47832447000599) (lf 15033213024) (lf 47832447000599) (lf 47832447000599)) (lf 4094074901) (lf 122610379350227) (lf 3547567)) (node (lf 120409073868939) (lf 68723839311925) (lf 123709823844512) (lf 83572547584016)) (node (lf 106113677910169) (lf 7047028745) (lf 16175169768) (lf 13087522846)))) (node (node (node (node (lf 1543626759) (lf 1597603) (lf 1543626759) (lf 1543626759)) (lf 1335331) (lf 630797) (lf 1126033512673722546)) (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (lf 15906218125) (lf 119311441748119) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 133056342933606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 100617260679318) (lf 68725987057741) (lf 3539287)) (node (lf 8117414157133615939732) (lf 9298023808193998979228) (lf 127558852821190) (lf 136349106503696))) (node (node (node (lf 84122371432583) (lf 16644333688) (lf 84122371432583) (lf 84122371432583)) (lf 1876141) (lf 6510157841) (lf 9150688575524852891828)) (node (node (lf 5570256915) (lf 15033983072) (lf 5570256915) (lf 5570256915)) (lf 106114751766673) (lf 123709622509781) (lf 3408159)) (node (lf 7969714099905612644488) (lf 16711491737) (lf 139103322218653) (lf 3342691)) (node (lf 999887088878010510) (lf 1859779) (lf 9150666052578913616040) (lf 131951596797976))) (node (node (node (lf 10403045515) (lf 16241279022) (lf 10403045515) (lf 10403045515)) (lf 7046766601) (lf 133605361344659) (lf 16846315739)) (node (node (lf 99516339626131) (lf 14362165334) (lf 99516339626131) (lf 99516339626131)) (lf 133602945179827) (lf 9150593986187843240136) (lf 3506487)) (node (lf 120407194837147) (lf 1126003273486450858) (lf 1826975) (lf 3424633)) (node (lf 35736342732817) (lf 127008023060679) (lf 925799) (lf 15369207836))) (node (node (node (lf 918828892453707914) (lf 138550679928886) (lf 918828892453707914) (lf 918828892453707914)) (lf 94569476931722) (lf 16443416787) (lf 1139548161054703836)) (node (node (lf 87421443301523) (lf 131956428636256) (lf 87421443301523) (lf 87421443301523)) (lf 12685058227) (lf 138003407855819) (lf 3260741)) (node (lf 8043618172539944263818) (lf 106115557187757) (lf 1089996469384528034) (lf 10939924496)) (node (lf 123708011454623) (lf 15638143177) (lf 132506990739632) (lf 15369224222))))) (node (node (node (node (node (lf 1335431) (lf 138549069316126) (lf 1335431) (lf 1335431)) (lf 123705863938193) (lf 58829979607051) (lf 1666395641519685682)) (node (node (lf 25840603750411) (lf 119859250413626) (lf 25840603750411) (lf 25840603750411)) (lf 7315365933) (lf 16443482325) (lf 2056415)) (node (node (lf 118208171548823) (lf 868453) (lf 118208171548823) (lf 118208171548823)) (lf 12685058197) (lf 9224371956933029609626) (lf 3342663)) (node (lf 51129237069845) (lf 103916399599773) (lf 1876195) (lf 9664225296))) (node (node (node (lf 13355786375) (lf 15033172003) (lf 13355786375) (lf 13355786375)) (lf 1466531) (lf 15906611405) (lf 112434528969722038816768052)) (node (node (lf 720655664502898824) (lf 15369502784) (lf 720655664502898824) (lf 720655664502898824)) (lf 3154468879) (lf 999917878962077846) (lf 3178773)) (node (node (lf 10330573015638421454868) (lf 16643981418) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12953510041) (lf 139103322218715) (lf 3539291)) (node (lf 18144022454295) (lf 12953559217) (lf 1908841) (lf 10200924184))) (node (node (node (lf 900812294652502150) (lf 12885426222) (lf 900812294652502150) (lf 900812294652502150)) (lf 30239724199943) (lf 63228026216531) (lf 206716307144808)) (node (node (lf 10403111059) (lf 1597546) (lf 10403111059) (lf 10403111059)) (lf 132503030800529) (lf 123709622509721) (lf 3227941)) (node (lf 50031738724379) (lf 1531963) (lf 9298167940976811278492) (lf 3260781)) (node (lf 35736342749213) (lf 1679561) (lf 7181262891) (lf 10940022812))) (node (node (node (lf 13624500363) (lf 12214362166) (lf 13624500363) (lf 13624500363)) (lf 11879653513) (lf 8929206034056095482002) (lf 68727329366077)) (node (node (lf 954862087519248530) (lf 14630559834) (lf 954862087519248530) (lf 954862087519248530)) (lf 133602945163411) (lf 1794139) (lf 3522875)) (node (lf 120409073885339) (lf 1548349) (lf 1585320401323098144) (lf 3219847)) (node (lf 53330676293657) (lf 127008023044231) (lf 1648379043383132206) (lf 136349911810076)))) (node (node (node (node (lf 1597579) (lf 12215148598) (lf 1597579) (lf 1597579)) (lf 123708011454617) (lf 14698504331) (lf 138005018599603)) (node (node (lf 9731956875) (lf 126456320278586) (lf 9731956875) (lf 9731956875)) (lf 11611234445) (lf 1761367) (lf 3227907)) (node (node (lf 100615985488019) (lf 16242221170) (lf 100615985488019) (lf 100615985488019)) (lf 170427993702438) (lf 53332555817045) (lf 3162451)) (node (lf 85837127663781805736280076) (lf 139101174472885) (lf 1892455) (lf 123154966773776))) (node (node (node (lf 11208417415) (lf 15436374118) (lf 11208417415) (lf 11208417415)) (lf 1384611) (lf 13624729743) (lf 136905641320629)) (node (node (lf 792721505079361672) (lf 133053792796736) (lf 792721505079361672) (lf 792721505079361672)) (lf 35737416622125) (lf 53332287348809) (lf 3490073)) (node (node (lf 10268893321) (lf 138554572243056) (lf 10268893321) (lf 10268893321)) (lf 16711606425) (lf 139103053766861) (lf 3408225)) (node (lf 1288047087694561294) (lf 581699) (lf 132506789404841) (lf 13087473688))) (node (node (node (lf 1812062219) (lf 14630469678) (lf 1812062219) (lf 1812062219)) (lf 819747502366670982) (lf 120410953392339) (lf 16712114409)) (node (node (lf 14161240211) (lf 16644595832) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 136904298930389) (lf 3359023)) (node (lf 50029859659787) (lf 1414163272303001626) (lf 1843423) (lf 3359091)) (node (lf 53328528793625) (lf 1876173) (lf 110016382146554406048989228) (lf 105563585773596))) (node (node (node (lf 95117487743115) (lf 123157516910646) (lf 95117487743115) (lf 95117487743115)) (lf 15637749897) (lf 5704933397) (lf 1711436585662906428)) (node (node (lf 30238650343447) (lf 131956025983066) (lf 30238650343447) (lf 30238650343447)) (lf 4094074931) (lf 1558296054712647706) (lf 3440961)) (node (lf 120407194820747) (lf 68723570860085) (lf 1013431976714764448) (lf 3441021)) (node (lf 106113677910173) (lf 729161) (lf 925745) (lf 100066161770526)))) (node (node (node (node (lf 1006706695) (lf 12886237248) (lf 1006706695) (lf 1006706695)) (lf 8265006124671624773776) (lf 7315497035) (lf 1126034063570387122)) (node (node (lf 10671480971) (lf 136351925076026) (lf 10671480971) (lf 10671480971)) (lf 15906250925) (lf 1540279456911474710) (lf 3326211)) (node (node (lf 118208171532423) (lf 16913309820) (lf 118208171532423) (lf 118208171532423)) (lf 12282388631) (lf 68725718605909) (lf 3408215)) (node (lf 121506572181645) (lf 139100905971869) (lf 128108608643271) (lf 9664544784))) (node (node (node (lf 13745036271623) (lf 16107462768) (lf 13745036271623) (lf 13745036271623)) (lf 1482921) (lf 14899789966) (lf 139104933028021)) (node (node (lf 1812127763) (lf 14362894422) (lf 1812127763) (lf 1812127763)) (lf 62125695688721) (lf 53332287332377) (lf 3490077)) (node (lf 10805780617) (lf 12953395353) (lf 123709890928797) (lf 3539297)) (node (lf 8191075032088930599054) (lf 1630403) (lf 136905372803241) (lf 15369175064))) (node (node (node (lf 10403029131) (lf 15435874350) (lf 10403029131) (lf 10403029131)) (lf 7046766631) (lf 133605361377491) (lf 16980599027)) (node (node (lf 15944596496403) (lf 14362124374) (lf 15944596496403) (lf 15944596496403)) (lf 92487031319405306755432466) (lf 123709622395033) (lf 3359031)) (node (lf 87421711769747) (lf 138001394393259) (lf 14967070879) (lf 3252619)) (node (lf 18143888220177) (lf 12027736542807803314182) (lf 1080994217999302828) (lf 119857237147676))) (node (node (node (lf 95118293082253) (lf 131953610063926) (lf 95118293082253) (lf 95118293082253)) (lf 58827831861259) (lf 7852433429) (lf 139105067180221)) (node (node (lf 47830836371475) (lf 15369764960) (lf 47830836371475) (lf 47830836371475)) (lf 7852236853) (lf 122610379350171) (lf 3178821)) (node (lf 6862900449933387776138) (lf 68723839311917) (lf 1859683) (lf 85771570872336)) (node (lf 123705863954585) (lf 14564270279) (lf 132506990739632) (lf 117658348077086)))) (node (node (node (node (lf 2617368583) (lf 14362001443) (lf 2617368583) (lf 2617368583)) (lf 417827) (lf 7315496973) (lf 2007157)) (node (node (lf 3288473615) (lf 117660629778496) (lf 3288473615) (lf 3288473615)) (lf 3288719403) (lf 118211661586583) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 136354877866086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12953510069) (lf 68725987057693) (lf 3359067)) (node (lf 8117414157133615939724) (lf 1581121) (lf 127558852821158) (lf 138548129792016))) (node (node (node (lf 110511187370119) (lf 16912449571) (lf 110511187370119) (lf 110511187370119)) (lf 1876149) (lf 7584096273) (lf 9298262528114529304756)) (node (node (lf 5570453523) (lf 1876163) (lf 5570453523) (lf 5570453523)) (lf 132504104607917) (lf 136903762043093) (lf 3440927)) (node (lf 1269787) (lf 864791196094234776) (lf 139103053717661) (lf 3178857)) (node (lf 999886538786652302) (lf 630857) (lf 7315742795) (lf 136349643374616))) (node (node (node (lf 11476787339) (lf 16643981358) (lf 11476787339) (lf 11476787339)) (lf 11879653543) (lf 8929206034056162730178) (lf 16846315707)) (node (node (lf 117108525670547) (lf 131955757547606) (lf 117108525670547) (lf 117108525670547)) (lf 133603213615283) (lf 8265118743802991411352) (lf 3522871)) (node (lf 102814874558611) (lf 1126003273486450842) (lf 1843297) (lf 3449251)) (node (lf 53328528777233) (lf 118210990497927) (lf 925743) (lf 126454307012636))) (node (node (node (lf 1171471) (lf 105565599039546) (lf 1171471) (lf 1171471)) (lf 1417261) (lf 14295916693) (lf 1139548161054703804)) (node (node (lf 100615582834835) (lf 133055940280416) (lf 100615582834835) (lf 100615582834835)) (lf 16443154611) (lf 120410684874907) (lf 3293509)) (node (lf 8043618171440365453450) (lf 106115557187741) (lf 827491) (lf 9664053264)) (node (lf 88521223381137) (lf 14564270217) (lf 1990771) (lf 126454441230366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xade15b82bb108d 0xadc3bf82b50f09 0x246c2ef8856856f 0x17742f2885a9237) (w 0x1dcc35d45dd9236 0x6ac49bc6eb1237 0x24ee3b986ea9273 0x6aa49ec9370745)) (q (w 0x225c0ea893f82a2 0x1bca4a0c8f1100a 0x1a7437846f38d3e 0xd7a4a1c6c1074a) (w 0x1d7c3ae4945827e 0x191c4a4c6ef128f 0xa421b494b874a 0x253e26583d2929b))) (q (q (w 0x1cc2367c7730d9d 0x254e3ae89518ebe 0x6bc4aac91b0e59 0x25663b9875892af) (w 0x1b824adc7730e59 0x256436b46e18ee6 0x25761ea843092b3 0x16f24afc3e10861)) (q (w 0x18421b496184c6 0x259620683d292c7 0x1d824b3c9530c91 0x17421a49698d3a) (w 0x1b0e34f86c292d7 0x1e724b6c093086d 0xac21b496f887e 0x25ce15a83a492e3)))) (q (q (q (w 0x25d647785150fc5 0x7544bbc0fb127d 0x25ee1ea843692f3 0x5440d6497d80fe) (w 0x1e3a4c0c1d512ff 0x1e524c1c1d503a2 0x1b424c2c78b07c2 0x4640df46d18eca)) (q (w 0xfe42cc85ba930f 0x262e18286409313 0xdbe312836f0cd9 0x6ba4a2c3671289) (w 0x19fa4c6c1cf01de 0x1baa4c7c28d0522 0x7f40de49918dc2 0x1afc0d749938aa2))) (q (q (w 0x265e2a58570932b 0x6ba4ccc62b0c2d 0x9024cdc3a3126e 0x135c2b9499d8662) (w 0x1dac3b6872e933f 0x268e26c85729343 0x26961c5865b06bd 0x6e24d3c1070379)) (q (w 0x26a63f6884d020e 0x22de45b88210029 0x1cca4d5c6a10ed1 0x26b637887338e6a) (w 0xc4c4d7c69b0db5 0x1aee4d586ba9363 0x26ae3b5876d0dd9 0x59400a49b38746))))) (q (q (q (q (w 0x1dcc38f49b582c2 0x1b924dbc72d0e3f 0x1db437149b98d3a 0x1c924ddc6bd0dc7) (w 0x26d444349b99372 0x524dac8831026 0x58c412c8bb104a 0x22ee4da816702be)) (q (w 0x524dac71f0ed1 0x524dec84111a2 0x5240bc89d102e 0x52414c829117a) (w 0x15c2409c8831026 0x135c26883d30a72 0xf4a4dfc54f0ae6 0x26724e0c5390a6a))) (q (q (w 0x102c283499d866e 0x253a4e1c6590a5e 0x115c250494f8982 0x271e2938996938b) (w 0x5ee0be800b02f5 0x5de007801302ed 0x5f61e9882b0029 0x20ae1dc83bb0a01)) (q (w 0x19224e4c7730dad 0x2524324496992d2 0x27364e486ea9397 0x1b724e7c2cf069d) (w 0x1b0418989d18d3a 0x162c2c6867c93a7 0x275e293857093ab 0x1afc4ecc75f0e31)))) (q (q (q (w 0x1c524eec49913b7 0x27863ac89df8ee6 0x524f1c9af0d7d 0x1c6a407c869101e) (w 0x14bc1e9486992d2 0x21ac258887a92d3 0x1db43b549e590de 0x1a7634e86c08ed7)) (q (w 0x6ea360c93b0e29 0x24ee0b68715812e 0x279e48b88411339 0x1b2416b86930da5) (w 0x236441082408d27 0x208637b83c08d93 0x2366112822706b9 0x27a62c5858d0cfd))) (q (q (w 0x236632d88d9133a 0x210648b88410481 0x16a24f5c5510d11 0x1b324f6c5df0bca) (w 0x6e234cc22d0d32 0x27be0b486cd81fa 0x18524f8c65b0d11 0x18c1ae49f38b1a)) (q (w 0x26b41d149f586be 0x88c113831c93ef 0xedc1dd84a893f3 0x27f62ae81be93f7) (w 0x1a224ffc62b0c29 0x153c3444a018cb2 0x28160b581b89407 0x1c5c503c76d0e41)))))) (q (q (q (q (q (w 0x282e1f084369413 0x1952506c44709dd 0x17442fc4a0f8c56 0x1b6c3af89949423) (w 0x265615f83aa8db7 0x18404d4a138726 0x285e21b8431142b 0xf4a50cc3b707d1)) (q (w 0x15c421883b90842 0x28764ee81ae9437 0x200250fc7ed109a 0x1fa2510c8030bb6) (w 0x2242511c36d06d6 0x289e4228a258bc6 0x28a63e4837910c1 0x28ae3f083791251))) (q (q (w 0x28b61db83bd0b49 0x524a1c943035d 0x52517c80b1096 0x184a4fcc9fb13f2) (w 0x1292518c5870b1a 0x942229c4c108a6 0xff42fd42518446 0x248c2f1885a8983)) (q (w 0x177c2ed88589467 0x217a519ca33146b 0x23ea51bc84d0962 0x28ee4288a398bc6) (w 0x1f64481851911c9 0x28fe2d68402947b 0x1d0a520c6210c91 0xf9421b47438ee6)))) (q (q (q (w 0x29162d385fa9487 0x9d41a84a478c96 0x8ec1a14a4986e6 0xacc1d24a4b846a) (w 0x1d4e3af8752949b 0x17e23a7c7730e9d 0x9b42fd47738b96 0x29460f581b8949f)) (q (w 0x9941654a53820e 0xedc1dc843094ab 0x19bc4d583a094af 0x296e3b686d894b3) (w 0xe6a201c26d0805 0x1a6c3b7439b8602 0x5234dc75d0cde 0x17623aec1170222))) (q (q (w 0xc421b4a5d8b16 0xbec180835e94bf 0x298e3b5875a94c3 0x1b14532c7650d15) (w 0x1922533c22d0002 0x12ec3244a698c46 0x29b6310880494d7 0x1d42537c36706bd)) (q (w 0x172c2fa47518eda 0x29b6536880694e3 0x2539c5b70bf5 0x10d2345c68d0d16) (w 0x1b5c188468d881e 0x188430346a18d42 0x25664ac864a94eb 0x26441a84a778626))))) (q (q (q (q (w 0x1a7e34f86e69323 0x1da2373c6210cdd 0x2640de4a798dc2 0x187c1b3868094f7) (w 0x25a6295896894fb 0x10c253fc0cb0371 0x120c31e4a8187b2 0xe844e683109507)) (q (w 0x143430f8680950b 0x2a260b98504950f 0x17d2545c2d1069d 0xab42fd4a8d8b5a) (w 0x2a462438682951f 0x2a4e1dc83bb0a15 0x1c3e37b87650e1d 0x6e254ac61f0c91))) (q (q (w 0x2645174a9783fa 0x2a6e1c086809533 0x1e6254ec5fb1005 0xad454fc85b0566) (w 0x2a7e15b8a9e9543 0x15b2551c2430625 0x142a552c47908f6 0xf4a553c65d08ae)) (q (w 0xdcc3e74aa98a4a 0x2ab624083d29557 0x17d42fc82690b75 0x12f426183d2955f) (w 0x2ace0f885709563 0x1c8255ac4d507a5 0x8d41a24a5b94b6 0x2ae623d83d2956f)))) (q (q (q (w 0x18fe32a83050c7d 0x192255dc5231551 0x2afe3108abd896a 0xc74560c26104a1) (w 0x1ebc3d280149587 0x2b1618083aa8f4b 0x2ac1618047014d 0x299437b4ac7811a)) (q (w 0x5237bc3c10002 0x9941a1422f845e 0x2340dd4a658756 0xf3427085729593) (w 0x31c4c94acb878e 0xb941b249938376 0x2b3e1be8360959b 0x2b4604681fb0375))) (q (q (w 0xf4a2bdc5870af5 0x159a021c2390086 0xf342a349f793ee 0x25c0de45458a8a) (w 0x2b4e172831c8a8f 0x27ba56ac4870c25 0x195256bc55103ee 0xfdc2524ad984da)) (q (w 0x2143c04adb8952 0x1a4c1164add9086 0x2b7e37583a08d27 0x6ac570c9550acd) (w 0x142c210850495c7 0x2b9e07881aa95cb 0x1872574c37306a1 0x1af2575c65f05ca))))))) (q (q (q (q (q (q (w 0x26ec0d64aed8eda 0x2bc6108857095df 0xc4201cc0390251 0x111c16884ef14b6) (w 0x71c1bc8ade94b7 0x2bd64dd835095e7 0xc4257bc14115ce 0xde41d046db8db6)) (q (w 0xbfc305863c95f3 0x272e4e583a08c17 0x10c22ecc4270bb1 0xfec0234afb8a9e) (w 0x2bfe1358afd804e 0x1c82580c5ab0bf5 0x13c449f872195da 0x13441e94aed82a2))) (q (q (w 0xab45224b0389ae 0xe94582c64b148b 0x2ad62678ab4960f 0x17ec2fa82970bb1) (w 0x2c2e0a081aa9613 0x2b9c07884b313b9 0x2c3e32f8688961b 0x2c463ba81c50f41)) (q (w 0x11a589c6570cf9 0x9605780ab004a 0x2c562ac83e10951 0x285a58bc51309e1) (w 0x25aa58cc4370056 0x26dc2b34b1b80ca 0x9ac0224b1d89de 0x1a5c374870a963f)))) (q (q (q (w 0x2112385c0010812 0x102c21a4b2185ca 0x2c960ae81ba9647 0xc444e8c9d10e35) (w 0x2ca61af8844964f 0xc42595c2cf0621 0x2cb60d589e393c6 0x1c6638c89510acd)) (q (w 0x125c4a8c9db035d 0x3ec4ee81aa965f 0x1fb40ac87c893bb 0x167a598c1cf03b6) (w 0x1e9a599c24b0b5e 0xe2c3e44b35839e 0x1c0638083c0966f 0x29259cc0970869))) (q (q (w 0x256c36b4b3b825e 0x3bc0e783110ace 0x256e04b81be8daf 0x10d24d5c9ab0ce1) (w 0x1fc0d74b3d811e 0x2d0610789be967f 0x15ca38dc7350e35 0x7dc2b94b43841a)) (q (w 0x1cdc3798af8968b 0x1b7e37a86de968f 0x10c25a4c1bd0fd9 0xd3a5a5c435005a) (w 0x12ac2b64b4d86e6 0x1dfc04a87ec969f 0x10c45a583e896a3 0x2d4e262856c87d3))))) (q (q (q (q (w 0x2d563e481f10fd9 0x4fc0c2819d0f91 0x6aa0c2c1c106ce 0x109c2b64b5781f6) (w 0x7541d5884696b3 0x1cac3aa4b5b8382 0x18a61e086290dfe 0x73c423899d0f4d)) (q (w 0x267642a880b03aa 0x167a5aec9d9092d 0xf022d9c5b304c2 0xf942d246fb8df6) (w 0x16744b085a496bf 0x2d862d5865492c3 0x1fb25b1c62b1625 0x1d740808b35966a))) (q (q (w 0x1d76425880b002a 0x19ba405c15106a5 0x4342724b658c3e 0xf02086c4a10952) (w 0xbfc32046ff8dfe 0x2d425b3c6130c3a 0x21125a8c1d503d2 0x2cde0a88143166e)) (q (w 0xf025b4c5550d11 0xe8c423470f8e1e 0x211c164877e96d7 0x17d25b6c1d503a6) (w 0x1cd43924b6f8b4e 0x2dc60ba850a8e4b 0x17725b9c0fb0621 0x2d1c2b34b75955e)))) (q (q (q (w 0x2c5c0c2866e968f 0x1cc4391876f0ace 0x25241d041858a26 0x19f44304b778c96) (w 0x17e25bcc50d0a26 0x12042b94b7b96da 0x153c2b64b7d8ae2 0x2e062d3864496ff)) (q (w 0x17d25c1c3e10941 0x15743444b858b56 0x15ee114857a970f 0x93a176c22705d9) (w 0xeec230424f8446 0x18f62c6863c88c3 0xbaa2bec2290af9 0xeec23242eb844e))) (q (q (w 0x9ee112827a88cb 0x117a13ec22504f9 0xeec231445f8776 0x119e1dd846688c7) (w 0x18ea4c4c5891311 0x89c174463b8b1a 0x262e2c6898a85d3 0x1042320c58d0c81)) (q (w 0x162c2eb44118772 0x16f62c485bc8baf 0x270a2ddc5890b75 0x154c55349c38aaa) (w 0x257e2ac895e954f 0x2a6254fc39f153d 0x16345414a99812e 0x182e2c6860a9507)))))) (q (q (q (q (q (w 0x16a25a9c54d16a5 0xec420445a98b02 0x189e2c286268813 0xb5216bc21f05ad) (w 0x160c2e742d5843e 0x11361d9844c8b9f 0xf5a225c3b30895 0x8842bc43d7875e)) (q (w 0x15e62c089ec8443 0x28fa229c10108a5 0x15742a349ed87b6 0x28fe2a88ad08a8f) (w 0x1c2a568c54f0ae5 0x153c50d43b18762 0x286e1e38a1a8e17 0x234ac6950001))) (q (q (w 0x1a3c00046978d2e 0x634880008d1f 0x8b2348c6c50459 0x1b2c11646c58d8e) (w 0x1b1e37c83c0845b 0x179a1e0c6fd0781 0x1db435a45e78e96 0x1ab63af86ac8d6b)) (q (w 0x1ada357c7350d5d 0x1bd435846b78e6a 0x1ae637a86b88d63 0x1c0a365c7650e71) (w 0x1d9c39d46f58eca 0x1b1e3b386c68df3 0x1b12347c7570d1d 0x1d5c37d46c58eae)))) (q (q (q (w 0x1bf63a687468df7 0xf02000c74d0001 0x1cac38443c18e9a 0x1a5639586948e07) (w 0x1a5a37fc72b0dfd 0x88c00a46978dd2 0x8ce11980148447 0x52114c2290029)) (q (w 0x89400a421d843a 0x89e1138014844b 0x52118c2310029 0x1fac00a46e99036) (w 0x1cae41780148e13 0x5239ac8390029 0x1f1c00a4739906e 0x1d1e41e80148e77))) (q (q (w 0x523a5c8330029 0x1c12040158efa 0x360068240800f 0x902008c0110481) (w 0xed41104241903a 0xef42bd42218afe 0x15ee2c3857c876b 0x182a2bec2631311)) (q (w 0xef4114457f88fa 0x87640c821c8453 0x9021d6c3ad0dd1 0x1fd43844241917e) (w 0x1ba6461872a8c17 0x1ce2384c8cd0e69 0x1f4c39d472b9196 0x1ce646787468e6b))))) (q (q (q (q (w 0x5239dc8c70e95 0xe0446c40158f12 0x1d2e0e18af68e8f 0x286a3a6c1cf1619) (w 0x16ec2fd4757879e 0x1d7e52e8297046a 0x215a3b2c1471699 0x1db642c87678bc2)) (q (w 0xc723bec6570d11 0x1c11347c78056 0x54457347eb801a 0x80c0f887a70fda) (w 0xdac1d048198382 0xd7c146827c9037 0x1bcc1d1481d86ca 0x1b5634a86d4905f))) (q (q (w 0x125a419c40d145d 0xfa241bc64913c2 0x251c32548398816 0x22fe0a18b56907b) (w 0x1872461c47b15a9 0x1fb2466c61508fa 0x18420848d9835a 0x286e21b84311313)) (q (w 0x17d42fd829714b9 0x3e407b869695ab 0x26d42784af7835e 0xdcc28c81470ce2) (w 0x14640788aec961b 0x83c3e487ed0f4e 0x2d360e0820903fa 0x8a25c4c62d16c1)))) (q (q (q (w 0xeaa5c5c115021e 0x16fc3384b8d8722 0xb3c1a786e10ed2 0x2bec56a85970c32) (w 0x143442c84051466 0x21841b9847b090e 0x2e3e29b87c9028e 0x7045a682ad16d5)) (q (w 0x216c37985730bf2 0x13c42e585cd0e4e 0x51c4268b8f161a 0x11ec3e48b8306e6) (w 0x218442c850d0a6e 0x2b9c35d8670971f 0x1e9c1b98519028e 0x7f410787c90fda))) (q (q (w 0x15b235dc1c10412 0x16fc35d4b8f971e 0xdb45bb46bb969a 0x7042d386bb108e) (w 0x217c519857115aa 0x12f42408ab5109a 0x1db442c8b8f0956 0x2184425885507a6)) (q (w 0x213c32f88450cae 0x1aee2a786890cba 0x11825bbc9ab0745 0xa5c52a4b8f8196) (w 0x2e4e06884609723 0x67c060830701c9 0x15c2060c1b90336 0x257a183c53b040e)))))))) (q (q (q (q (q (q (q (w 0x2bbc1a84b95880a 0x2c3c422815106da 0x101421a807f0b8e 0x25243254aef8fda) (w 0xab42d38b97874a 0x28ba5ccc5f90bea 0x2e6e0068011000e 0xeac19b8331057e)) (q (w 0x110c30b4b9d90aa 0x169c12185a2973f 0x140bf4ba187aa 0x2e9609f84f29747) (w 0x1f245d3c14315cd 0x70410782090f4e 0x1a7c2e083509753 0x2eae58684f10e4e))) (q (q (w 0x171c3388a7906a1 0xdcc0a3850d0b7e 0x14345d5853b0f92 0x14ec3e48373028e) (w 0x195c43088590d76 0x2eae501865f108a 0x7dc1078aef108d 0x1db442c8b9509c2)) (q (w 0x195c43086bb079a 0x1a1c2b881c10ada 0x20ba577cbab1406 0x172c2fc8727055a) (w 0x2c34519882f89e2 0x1f2451481510a32 0x7dc10188470fda 0x218442684e1169a)))) (q (q (q (w 0xea42fc4bad8382 0x2c342e585cd10b6 0x6b25d7c2090f92 0x1dfc3f680010106) (w 0x112c18381f10e22 0x145c28c80bf0f92 0xd3c27884f304ee 0x704404884906a2)) (q (w 0x5440a38b548107 0x246c370871f0106 0x211c1b683a10dd6 0x2bbc5d6848f175e) (w 0x2eac2b685710382 0x1aec1e688590bfe 0x211432b88610d0e 0x2c22041ca030cbe))) (q (q (w 0x145e51982778b56 0x145a388c8550ae2 0x3c450f4aef90aa 0x1fc42681c10fda) (w 0xab45bb4b558f4e 0x16ac2fa85fb0b96 0xdb428c8a3316ef 0x7f40f888470f92)) (q (w 0x15b425584d916aa 0x10d421883d515de 0x7044308405172a 0x17345864aef8e22) (w 0x14ec13b87c910b6 0x2d56430885910aa 0x2c345bb85cd10b5 0x2b7a2e6c36d0a32))))) (q (q (q (q (w 0x17343e488191236 0x21345a6884706da 0x7045778b5516a6 0x218442280830e22) (w 0x280c34386570cbe 0x20e35d876d10b2 0x173635f84b516b9 0x1a2235dc0fb1285)) (q (w 0x2b7e2a587118cba 0x213a577cb991465 0x12a2041c08315be 0x172c3354adf87ce) (w 0x20de07a8836969b 0x215419983391735 0x2d5639084ee96a7 0x1fb43d3814315ce))) (q (q (w 0x2d760e081fd041e 0x16ea3b9c7730ce1 0x2abc56a85d9046a 0x212c42a83d30a6a) (w 0x170c33545d99466 0x1d3c3b584ed0c06 0x18843ac875b0e3e 0x50c38f84ee8b87)) (q (w 0x7dc42387ed15e6 0x191425a87a7041e 0x15cc56a85a70b86 0x1434426844710b2) (w 0x213c29b87c90902 0x188450186870a46 0x2184041885d10be 0x212c42a83d30a6a)))) (q (q (q (w 0x12042ec8b831466 0xf4c501868708f6 0x10da2e1c84b10aa 0x176603080031432) (w 0x2bce5198b610ed9 0xf4c24084870b86 0x13ba2e1c84b10aa 0x2eae33787650c02)) (q (w 0x2eb62a785c30ad9 0x1a025d7ca990375 0x26cc3374bb188fa 0x26ce310851906f2) (w 0x17325d9c38b0d01 0x111c5d485cd81e2 0x83c3d381fd0fda 0x2ed607a84969753))) (q (q (w 0x170e2a785c30ae1 0xde434dc69b0c91 0x2cba5dbc6210a32 0x2ee625a80f10396) (w 0x125a5ddc54f0ae1 0x277c3f68bbd81e2 0xe8453e8648977f 0x1c744ef86f30eb2)) (q (w 0x173c37f874894fb 0x2f0e2ca86029783 0x15a43444bc58926 0x28ba2b4c5c3175a) (w 0x2440de4bc780c2 0x2c6c5a58a2e9793 0x180432444ff89fe 0x1bac5834bcb8622)))))) (q (q (q (q (q (w 0x2f3635f891b128e 0x2efa5e7ca5f0379 0x19243e4875903e2 0x2ede2238621176e) (w 0x1c7c1a885c709e5 0x51c1d086eb0dc2 0x2f3440c87c906d6 0x196c42c88451466)) (q (w 0x2ea44238bb710c2 0x19b240cc1c1088e 0x6ac2e086bd0ed6 0xdcc07881410e96) (w 0x8240fe87c90fda 0xdb44e5474b8382 0x2184310874b108e 0x198432c8859108a))) (q (q (w 0x170c0e08819109e 0x12f4268884d0f4e 0x21541e98bad0956 0x20c42e885f1096) (w 0xdf41d544d18ad2 0x2e442fa4569857e 0x13442678bac8b87 0x133e425885507a6)) (q (w 0x2eaa268c6350cf9 0x13ba3a5c519028e 0xb3240cc1430a32 0xadc1d24b91864a) (w 0x2eae0e08209108e 0x2eaa184c3090c79 0x1d4c3914bab840e 0x2eb601684a88ea7)))) (q (q (q (w 0x1c8c4a38b6f0c89 0xc243414b6f89da 0x10145b743098cfa 0x2e6e42a8b9a96df) (w 0xe645cd85af0be9 0x17445bc86830c66 0x2de628a87c90a1a 0xe3c42381e113ed)) (q (w 0x16bc15682931736 0xd9c2fa85f90f92 0x1744589867f0a82 0x112e387844a976f) (w 0x1c3e2ad81070949 0x2efe29f854107a5 0x2f462fc82930d05 0x11925e9c1e70741))) (q (q (w 0x2f5625384a10196 0x173a5ebcb9d108d 0x2f66335866f050e 0x16723a2c7450b9d) (w 0x2f761ee8bdb8b5a 0x191433585a714e1 0x211c1c887c897bf 0x2f8e22184ee97c3)) (q (w 0xe545f2c2c90755 0x211c3bf87c917cf 0x7040f381e503b6 0x2fae1ca884697d3) (w 0x17d25f6c3311735 0xe944234bef87f2 0x2fce16485fa97e3 0x124c24c80b90899))))) (q (q (q (q (w 0x2fd616e8b9a889b 0x14825fbc2050755 0x32290c6fb0e52 0xa141d14729871a) (w 0x2cd25fcc3770cda 0x1d763ae81170216 0x159a56fc11b15bd 0x159a4d0c66f1342)) (q (w 0x2fee1d08b35935a 0x2f625fec5530d11 0x167a5ecc6ff0e92 0x129a5ffc5a507f2) (w 0x40451743e787ce 0x33c2314c018216 0x8242b84c038a0e 0x301e1fe8ad4980b))) (q (q (w 0x273a604c3d50b39 0x19742828617027e 0x2d365a685f49817 0x2f52606c54d0ae1) (w 0x15ca607c3c907ba 0x16b456a4c118a9a 0x251c5ef4c13878e 0x8843014bdf8ed6)) (q (w 0x305e2ab8688982b 0x14c6298852d07a5 0x1e9c04681e50efd 0x6e44d481bb0eba) (w 0x26a60e0884d0fda 0x167c2ce8033049d 0xc7417d82ec8067 0x306e08a824d1833)))) (q (q (q (w 0xf4a60ec111145d 0x12fc1e94c1f8b6a 0x16c42ce44bf8992 0x136c26983d28993) (w 0x1e9c197884289b7 0x18fa610c0f101f6 0x18fe2d58b61090e 0xe82601cc030a01)) (q (w 0x30964238c2386da 0xe8a613c1610a09 0xe143404c2986da 0xbaa616c6371857) (w 0x30be1ae8361019a 0xc72618c2650bf5 0xb641af4c3385c6 0xf342674c358706))) (q (q (w 0xe645cd4c378792 0xdb44fb4c39872e 0x30f61918b9a9877 0xca5bdcb7b0acd) (w 0xb042fe4c3f8b66 0x310e1b68b769883 0x14543408c390f91 0xa6c3404c458a1a)) (q (w 0x31262ea8b9a988f 0x185a625c2e506bd 0x2d32626c62f05be 0x19fa5a6c5130ed2) (w 0x2e4c30a4c4f8ba6 0xa5c0544b938c26 0x2576202895c98a3 0x6ea3a5c3730e95))))))) (q (q (q (q (q (q (w 0x1f24629c09503da 0x4fc0a881470fda 0x124c4ae84ec98ab 0x215a4aec9df0e3e) (w 0x21642f08a330b56 0x31660ab8a9898af 0x6f262dc3e10b39 0x1dfc59880950eba)) (q (w 0x73c0f287ed1352 0x2540dd475d8382 0x1f243bf815d1353 0x73c0ed81e50fda) (w 0xfdc1f44b318382 0x123c3ae4c5d8862 0x1fc54c88d88ebb 0x300e2058c0291b3))) (q (q (w 0xec438383bf07ad 0x8c02980b70d2e 0x125c24984ed09de 0xefe1b38b64816f) (w 0x129a383cc1d0fd9 0x17725b2c3e3129a 0x23c21c4c1d95aa 0x24c0478a2e98bf)) (q (w 0x2fc619d8bf098c3 0x10c2631c2c10bf1 0x12cc5da4c65881e 0x30fc14b8c3c976b) (w 0x28cc62b85f50bf6 0xcbc61f4c3d8b66 0x212c2bd8c3c987f 0x25a426883d2987b)))) (q (q (q (w 0x30f43b644d18cb2 0x2d945e3843698cf 0x141a5e3c3e112be 0x6bc3834c698a62) (w 0xf5a383c0e90052 0x31ae24b84930046 0xf845e380cb094d 0x111c05b4bc79706)) (q (w 0x2d365c08b4c816f 0x2e063978bdf0e61 0x2f66335841b17b1 0x2f125a6c7591699) (w 0x18845a689df0e9e 0x1be460a4bc5888e 0x2f145a685e70e9e 0x179e22385e90c42))) (q (q (w 0x13fa37cc3db0861 0x20f439144ff819e 0xf34086844309da 0x1840158411049e) (w 0x10dc5ca84ab07fa 0x319c42f8bc712be 0xf842d282630b4e 0x213c425857b18b6)) (q (w 0x113c0898b14972b 0xac1e98a2f049e 0x10dc1fe840b081e 0x21544258bc712be) (w 0x2e545e2c26307c2 0x15ec1f08c5b0b4a 0xe543e44b959096 0x1e9c4228b9d028e))))) (q (q (q (q (w 0x18844308be90cb6 0x13b427785c50c06 0x211c38b8a070ea2 0x10d41ea8b510926) (w 0x2f7e0e084470862 0x104431184130d8d 0x169c03087050c8a 0x8c2ce843707ae)) (q (w 0x124c24b83d507d6 0x1014276872313b2 0x111c4ae87590b1e 0x8c5ef86888047) (w 0x214c4ae872d0ace 0x28cc22388591092 0x251c3244023909e 0xd9c34d44138ede))) (q (q (w 0x2d443d38847173a 0x2e042b381c11662 0x1a2432c88610c42 0x213401184351466) (w 0x188e42e884b0af6 0x19bc1b3836d17ad 0x704598876b0f4e 0x2e0432285670eb6)) (q (w 0x218456a86210b4e 0x1a243308659108a 0x8c311840b1466 0x2174425857b109a) (w 0x217c4288b95146e 0x254c2b3402398ce 0x1b1e36387048c47 0x150a011c0230ed9)))) (q (q (q (w 0x298c32247058792 0x18842f585ed0cd6 0x2cc6300831092a7 0x2eba5cac0fb035d) (w 0x2fac3e44baf81fa 0x1bfc3aa862697af 0x2fa603f843697bf 0x2fae24c897d035d)) (q (w 0x185a60ac4211559 0x2f7a633c93f1642 0x129217bc2f708e2 0x19aa636c45b0226) (w 0x17d217bc67105ee 0x16ac4af8c6f8846 0x31ce4bf87ec98e3 0x103421a807f012e))) (q (q (w 0x310c194884698eb 0x12fc638876c98ef 0x168a25fc8551096 0x3d424c83d51546) (w 0xcec551c84d0f4e 0x211c42186df13be 0x310c63b87370e5a 0x21142d588510ace)) (q (w 0xf3456a4c718cbe 0x211a63cc4df18ef 0x108c21a8b5116a6 0xf4c2fd85f5052e) (w 0x304c6388c7909a6 0x218425f88551096 0x28cc2d588510046 0x3f43d344bf8d12)))))) (q (q (q (q (q (w 0x1db2269c1e51532 0x116c25244bf897e 0x18bc1328c4898e3 0x2d842fa85fb15aa) (w 0x21643b38c498b56 0x28cc01184bf18f3 0x31e62558c78897f 0x217c01184bf10be)) (q (w 0x12fe011877d1466 0xf844af8989086d 0x1cbc0e985669313 0x318450387ed0efe) (w 0x110c22d84ed1532 0x102c600884f162a 0x257c21b8405081a 0x21643b384ab07c2))) (q (q (w 0x21441e383cd09ca 0x103625f86430046 0x262422b87071629 0x257c21b807f00c2) (w 0x1cdc361876d07c2 0x253c3d3875d0ace 0x214442a884b081a 0x1372206c4ab0046)) (q (w 0x1cc2383c3c7079a 0x66a3aec567107a 0x28bc5cd8b1b00e6 0x6e2039c2e705ba) (w 0x3ec3f681bd18b2 0x1f2407480731086 0x1b844ef87650932 0x1d643254073859e)))) (q (q (q (w 0x18643ae81c100e6 0x286c1ea83e50b2e 0x218456a85a70b5e 0x1974427865f108a) (w 0x10e403281ba80e7 0x10e61938c2485bb 0x1b4c1a9836f05a9 0x13c400085c70b7e)) (q (w 0x25fc0a880f90102 0x11e424280728103 0x304c26e84830902 0x28cc01188510eda) (w 0x1034383884d0956 0x1ce34484bf0c86 0xdbe1e383d91435 0x1d7a206cbc70ed9))) (q (q (w 0x169c32544858846 0x10c421185f509bb 0x1e9c0fa8b9c8e0f 0x10d407a83670136) (w 0x172c21188430ce2 0x166c2fa8bf3063a 0x3a41f286190b2e 0x1e9c52887ec8ebf)) (q (w 0x210c3e480f512ee 0xb3c17380cd0eca 0x1974427865f108a 0xab46144b9d81d2) (w 0x1d7c2cb88470bf6 0x12645178b9d0c32 0x31d438383d507ca 0x1974427865f108a))))) (q (q (q (q (w 0x2e7626e8ad48e0f 0x1dac4a3861f0e0e 0x1bcc361869f13be 0x1cb439787311702) (w 0x1c1e43085670e6e 0x2a641c680dd0331 0xafc3f687c91736 0x4fc0a881470b5e)) (q (w 0x211c27885f50bf2 0x2d442028423084a 0x30060e084370862 0x17ec0dc8b6d0fd9) (w 0x18643af85971636 0xba23afc0e90382 0x2fd41274c2585fa 0x17d42cf82c5052e))) (q (q (w 0x1d7c30784dd0bf6 0x1cc44a3872f0ed6 0x183e1f28b810c3e 0x211c5a881d51691) (w 0xf5424c80e90c1e 0x213c32f88451802 0x1c7c4ef81c10cba 0x1cc44a38b9d0e5a)) (q (w 0x1372307c70710c2 0x1c8c26ec5f5128e 0x28dc2188c010846 0x55c3e447238c86) (w 0x10d40ef8a990372 0x2db4211877f0fda 0x7042fd85f517e6 0x26742ea8b7a8ebf)))) (q (q (q (w 0x1dfc26984349693 0x17d45f9875f0846 0x1d7e15f85f889a7 0x186417d8b9b0baa) (w 0x262c26985af0b2e 0x3f441944d3879a 0x2d443d38435037a 0x1fb4269884703ce)) (q (w 0x28dc39183e51692 0x213c32f88450c86 0x19aa269c1c10cba 0x251c3b581850b7e) (w 0x121c24586450eb6 0xa6c1d541858c3e 0x2e6c245c2bf0bf2 0x2c6c0dd483385f6))) (q (q (w 0x10d43f684111693 0x20cc4238b5103aa 0x16bc2cb81850c32 0xf4c56a8a1b0b4e) (w 0x1c1c0e0860f09a6 0x28dc42688551096 0x213c43088590c86 0x1c8c50d41858cba)) (q (w 0x29fc54c44d3909e 0x4fc0a884350fda 0x281c27684ef080a 0x134c1ea84930e2e) (w 0x257439685670382 0x211442781850886 0x28dc426865f0cba 0x31bc56a41858c86))))))))) (q (q (q (q (q (q (q (q (w 0x6160c2868889a7 0xfa4242c485155d 0x190c42a884b030a 0x20405c8b1c830b) (w 0x2064bb8151127e 0x2b5205ccb211085 0xf1c32e8a1b07f2 0x13c439081b08c1f)) (q (w 0x183c344470782a2 0x2144039840d030a 0x1df425f8a330046 0x108455c40238046) (w 0x6161ea849880e7 0x1cb44ef871f016d 0x302424940b78ace 0x178462b89df10ae))) (q (q (w 0x216422385670e5a 0x1d9c2d58c3e881b 0x103425fc4b30f4e 0x214442588590af6) (w 0x21342aa884f10ba 0x103651980230ab2 0x1d3c27685c50c05 0x18845a685e70e3e)) (q (w 0x2144206885f146e 0x213c42e844710c2 0x8c2ac884d0aaa 0x2f845ad440d9466) (w 0x2db40ea899d0392 0x1fb44288a33081a 0x210a206c0230aba 0x2a8c078862d18ce)))) (q (q (q (w 0x179e42687a709be 0x180e58082ad17e1 0x180c26f84790bcd 0x1b7c36186f31826) (w 0x159c39689df0e6e 0x21642f0885718ae 0x1554427840d1466 0x1a1c2ac855d0fda)) (q (w 0x215c62488510046 0x103451988590bc2 0x179e2068a3318f2 0x21141728b731085) (w 0x185a301c2cf02a2 0x2114301835f077e 0x21121dfc13f02a2 0x185c04582e50102))) (q (q (w 0x19ac347861f0d4a 0x101c2df884301f2 0x13c45ab81ad0356 0x21242218449077e) (w 0x1b7c36185ff1012 0x1cb438f87370d3e 0x2062b3872f0ed6 0x210c33882e514dd)) (q (w 0x54407d85bf108a 0x2c7424b84ed027e 0x1c7c3b588590102 0x159c396872f13be) (w 0x21442f3885f146e 0x1fb42ac884d0d0e 0x155442788610aba 0x2fb2040c40d0046))))) (q (q (q (q (w 0x1e9c5ad82c3057a 0x211c0e9877f039e 0xe444ce43bf83aa 0x72442387c9077e) (w 0x1fb4428808103aa 0x1952040c0230aba 0xb3c30444078b62 0x2114276835f0b8a)) (q (w 0x2cdc0a8871f0e9e 0x159c58e872d027e 0x103425f8a36881b 0x111c51988590af6) (w 0x2134343884b10ba 0x213c2ae87ed0ab2 0x24fc05c440d8aaa 0x2e616780f10dae))) (q (q (w 0x3c405c8b9f092d 0x19545db84db0f4e 0x315c36189df10ae 0x159c39b872d0bc2) (w 0x18ac42c88551096 0x2e42558af28173 0xd4c42240b98c56 0x13c442185c705ca)) (q (w 0x12fe167860316ae 0x4fc59b81511651 0x110c54a86168b63 0x251c25f85b109de) (w 0x1b0c36f869f0e3e 0x159c39b872d0e62 0x216405c885f146e 0x1a1c428840d1466)))) (q (q (q (w 0x15743f68559109a 0x2040118555109e 0x7245eb83be8173 0x1fb404080b903aa) (w 0x8e42880230aba 0xf8462d8bc50b49 0x2e62d58c5a8103 0x1554254842f0a05)) (q (w 0x17840408856877f 0x213c2bd88590aaa 0x214401188610a26 0x2b52040c84d1096) (w 0x155450f807f1646 0x16741ea8c21091e 0x6942f08c5710ae 0x1036425857b10b2))) (q (q (w 0x1d6436189df17d5 0x12fe2aa86490ec6 0x19143b186f30871 0x213c33088450b4e) (w 0x214401188610a26 0xc845cd443990be 0x92c56a85f50baa 0x210c3d384390b3e)) (q (w 0x215c25f80fb01e2 0x103442f86210bc2 0x213c2bd8a3310b2 0x212c42880230a26) (w 0x158442e808110c2 0x1922040c8510046 0x2da4427440d8eb2 0x218442880230a26)))))) (q (q (q (q (q (w 0x11641df40818102 0x2a121dfca990222 0x210c21cc36d05a2 0x7bc0748119108e) (w 0x15541df81bb037e 0xefe330884502ba 0x6fa25fc43f10b5 0x110c0748503085e)) (q (w 0x138c31d848c8b63 0x6e406981eb05b6 0x93c1e9810f01be 0xac27e840b1532) (w 0x169421884370b5e 0x5742aa88550b3a 0xb6e609884b0af6 0xf5424c85b10925))) (q (q (w 0x188420689df05b6 0x1dfc25f8c3d10be 0x21342aa815d18a6 0x1f2404087ed077e) (w 0x2174427850d0a3e 0x214443080230a26 0x6e216dc8590ece 0x12cc3d381eb175e)) (q (w 0x14341df884d05b6 0x1fb40ae885d0aaa 0x1f24289884f0102 0x214401188610a3e) (w 0x2043f6884f182e 0x214443080230a26 0xb6e1268b5e8103 0xefe32e845d184d)))) (q (q (q (w 0x123612683e50b45 0xf942d689710b45 0x102c22a8a2f07a6 0x212c2838505081e) (w 0x12fe32e855510aa 0x103430f86691815 0x168c37185ab10be 0x236401586bd1236)) (q (w 0x211409f843709fe 0x59451783e502ce 0x2041df8a33097e 0x213c28f87c90aaa) (w 0x143442888610a26 0x21442b0876d0046 0x1fc63940818046 0x11e423244bf812a))) (q (q (w 0x28bc0148b1509c7 0x257c5e3843700c2 0x2e0a27ec3e10ab2 0xf842ac84a70196) (w 0x171612f85a28b63 0x68412780c50219 0x13f4212802b079a 0x15644af84371312)) (q (w 0x15ec2ce85a504c6 0x98c61c83e11096 0x16942ce80b917ba 0x14344258a330af6) (w 0x213c28a87c90102 0x21341f088510046 0x33c0638b148173 0x213405c84fd018b))))) (q (q (q (q (w 0xff44b040b98eda 0xe545b5410d8b3a 0xc8c12744fd86ce 0x17d412f82971736) (w 0x16742cf83e50bf6 0x2e940d045e78b56 0x18f4206830b0e3e 0x109461c86850c3e)) (q (w 0x16bc1e685d1080a 0x213c2ce8a1b0862 0xc2e42f884b0af6 0x13cc20284bf0869) (w 0x16bc61c44bf98aa 0x682301c5f50d0a 0x25c0ab807b01be 0x1fc4bf87ed1532))) (q (q (w 0x3cc01b812481bf 0x1a5c06a80e30f4e 0x13cc02481a102a6 0x1014208806500b6) (w 0x19dc1e980df086a 0x1c0430185d30ba2 0x187c25f877f087a 0x1b0c3588a07081a)) (q (w 0x124c38e871713be 0x211418583d507b6 0x212442988550cb6 0x14543e4850d1012) (w 0x143c51985e710be 0x212c2bd80230a22 0x2e442e884f088e 0xc2201bc8510102)))) (q (q (q (w 0x2a3a06ac3cd0ba2 0x1a0462284fd0b5e 0x277c379840d0c3e 0x286c1ea84930e3a) (w 0x1f24286803701aa 0x28cc2f3885f0a2a 0x111c425857b0046 0x20405c885d109e)) (q (w 0x174c5cd403790a2 0x31141e986830c72 0x212c2d785ad1872 0x14543e4850d10aa) (w 0x311431c8b9a8173 0xf6c12f829707a6 0x16742fd85f50b3e 0xdc34380d50172))) (q (q (w 0x143442a8a330bce 0x213c42880230102 0x21643b3884b0af6 0xde01188510ac2) (w 0x2da206fc3db0991 0xdc04080f38cb2 0x49612f824e806f 0x17120a9c2651889)) (q (w 0x18cc1e98b9b07b6 0x17ec2e981530c62 0x2e442a884b0bea 0x195c5198b790cae) (w 0x21440118081006e 0x2e642788590ece 0x14020a9c42312bd 0x155420589c309fe))))))) (q (q (q (q (q (q (w 0x103632b8b688617 0x2e42aa877d0101 0x21440118565006e 0xde22384968047) (w 0x286a040c4470925 0x133c29480b987ee 0x153c2b983070ae2 0x272a25fc023040e)) (q (w 0x2e642ee44c98c42 0x12ac42f84e107c2 0x10dc1fb84cf0846 0x8c61b854f086a) (w 0x13fe62b85f489fb 0x133c21184fd1466 0x153c21a843707ee 0x111c59744fd8046))) (q (q (w 0x54c42b45c581e2 0x216451985e11732 0x21342628ab110be 0x212c42a80230b8a) (w 0xf1c05c41538956 0x54c42e80830bcf 0x153c42784fd00fe 0x287a0a9c7a70046)) (q (w 0x213421880f107aa 0x212c55a84c50816 0x1fb4255854f10aa 0x102c26084ce8c07) (w 0xe94283885b055a 0x1bcc33081671756 0x19241b68763108a 0x180c42f86210992)))) (q (q (q (w 0x7c40e0856d0956 0x80c3d38209108e 0x28ca33bc54f0ae2 0x20c1e383fd15aa) (w 0x1fc33b86d790ba 0x211c3f6815309fa 0x70410481f10406 0x8c2a7856d0ae2)) (q (w 0x43c0dc415390c2 0x153c05c857289fb 0x54c294853b099e 0xfe460e46778046) (w 0x153c21b872387b6 0x128a404c023099e 0x285c002802908ca 0xf5457d44a387b2))) (q (q (w 0x13b424d8833880a 0x1af435f8a0713b2 0x21340788447035e 0x30dc2a785ff0946) (w 0x1fc3f6884f0046 0xf645b28a168947 0x2bb458788449093 0x8c2a78431080a)) (q (w 0x1fb43d380f110ba 0x128c424884d0e46 0x7c410187a71012 0x213c33b81c10ad6) (w 0x143429d8529099e 0x12fc011854f02a6 0xf1c2bd896082a7 0x13141f08b748947))))) (q (q (q (q (w 0x2b2a25fc8550046 0x1fb454c8ad70a2e 0x281c3a58819108a 0x1da438e87170d3e) (w 0xfa4223895d0102 0xf5421a84bf109a 0xf1c3ab8421084e 0x15cc2b884ab0a92)) (q (w 0x21540118c370a9e 0x218442785191096 0x128a25fc1530f92 0x212c42a85dd07c2) (w 0x2c640da8b148947 0x17e42d284430146 0x108c242857b16de 0x1db228bc4370862))) (q (q (w 0x1884251851707c2 0x13142618ab110be 0x212c42a80230a9e 0x218442785190bfe) (w 0x12ac25f81530f92 0x172c2fc8a328947 0x28a41d18671055a 0x257442386eb0ed2)) (q (w 0x128c426844716ba 0x1464011854f0956 0x54c3e48861109e 0x1772251c4bf0382) (w 0x54c2a4842112be 0x153c61b84a30ada 0x315c55745178046 0xf1c4af85170bea)))) (q (q (q (w 0x54c2a4842116b2 0x215461b84a30ada 0xd4228bc0230a9e 0xab44d9456b9372) (w 0x28cc31f85f910be 0xfa42238b5d108e 0x2d642108517109a 0x128c2b68549078e)) (q (w 0x213c28c84bf0382 0x21540118c370a9e 0x17fc0a987c91096 0x257c3b644a390c2) (w 0x21540118ab10816 0x301c26744bf9096 0x97c0fe82ca8a2f 0x167c30185d50146))) (q (q (w 0x16ac3d385f50bf6 0x14942b881c109b2 0x153c205843500fe 0x2c6c23185028c07) (w 0x7dc106809b0016 0x10d42bd860309c2 0x102c41c85711696 0x28cc28b83c70a4a)) (q (w 0x8c61b854f097e 0x12fe25185ff1096 0x145e42c8c130ecd 0x180e0118525099e) (w 0x149426785171465 0x153c25184bf0ada 0x2e42b644a38046 0x54c61b854f0a92)))))) (q (q (q (q (q (w 0x128c42e8083078e 0x3c40d741538046 0x8c25186d6897f 0x54c3018a328947) (w 0x8c2a784a30ada 0x2ad42e884fe82a7 0x8c0a9884b10aa 0x7f45cc88468947)) (q (w 0x10dc2d280a31632 0x17e4255854f07c2 0x18f434244ff8382 0x834165823b0526) (w 0x13fc42684e11752 0x17e42fa8aaf04d2 0x27042e885710af6 0x215461b854f099e))) (q (q (w 0x217c01181531096 0x28cc2f3885d0946 0x9a642780230a9e 0x216450d83db0ecd) (w 0x15b44e0853909ff 0x212c42a854f04d2 0x13fa134c02302a6 0x153c1348083078e)) (q (w 0x16843b340838046 0x21642bd8b1904d3 0xfdc21b80a307fa 0x196418584cf0982) (w 0x149c2b8856d1466 0x153c42581530106 0x97c13444ff8046 0x28c27f81fd0596)))) (q (q (q (w 0xff41fb84c1086e 0xc2c18484cf0ba6 0x15b42bd8a330946 0x196429388590ae2) (w 0x212c61b81530106 0x20c20680230a9e 0x13544e0402382a6 0x1b6a041c5730ae2)) (q (w 0x18cc340415381de 0xf4c21385f484d3 0xc2e07a8a5a8613 0x118a206cb190b49) (w 0x149c5bf44a381a2 0x135632685f4899f 0x268227fc2bf0bf5 0x6f228bc51f03be))) (q (q (w 0x51c27745a1812a 0xbc06582228c07 0x18fe1f184a6805f 0x129a33bc5131875) (w 0x147c5a346d7898e 0xde428f89f68e47 0xaee15d88768e97 0x30a23b3c3730ce1)) (q (w 0x12ec5fd476d9356 0x5240a686969013 0x21161ba83a09073 0xabe15782b10d21) (w 0xac61b689911851 0x14de29d853707a5 0x142a424c3690741 0x34407484b82e2))))) (q (q (q (q (w 0xd82429c8710022 0x178c421485582ce 0x176c43a485790ea 0xac092485990ee) (w 0x216e1b98516824b 0x10da429c00710a5 0x18843224125824a 0x23662aa843490bf)) (q (w 0x1a024aec47908c1 0x178c43a42fd85fa 0x26762ac868892e3 0x2aa22e0c5c10cd9) (w 0x198454449ab8902 0x28760788a1c9373 0x13b250fc479171d 0x124a276c567136e))) (q (q (w 0x214a249c4f31412 0xaf45c6485390e2 0x26de1838b0290e3 0x30e0cf80c30345) (w 0x2bc13784010049 0x28a614985f884df 0x6b251bc1471491 0xf6c1e94a5b8286)) (q (w 0x77c3e14a6f9386 0x19644b4850494ff 0x128401784a6950b 0x169c1218a769513) (w 0x89a53bc59d0b4a 0x2dc254cc0c90052 0x26441d14aa38cc2 0x138e27184a69323)))) (q (q (q (w 0x89a554c1171051 0xbfc1744ab98192 0x2812579c61d0c26 0x115c30e4a058222) (w 0x184c17f861c9643 0xba430e4b2388ae 0xb72174c4571646 0x98c12742dd812e)) (q (w 0x1eca127c59d0b4a 0x7741d14b2383ce 0x2645e74b2986d6 0x2d3608881b8966f) (w 0x1e925a8c3fd0b45 0x16925acc7b10222 0x5bc0dd4b5b87c2 0xf761ee83d296bb))) (q (q (w 0xba25afc3e1049d 0x2b0460c42e98cba 0x138e27184a896d7 0x24125b6c2d1061d) (w 0x2dbe2c3858918b6 0x24325b8c3e10b45 0xfe42534b758bea 0x1a8c0354b7987fa)) (q (w 0xac60c406b8d1e 0xb42d246a396d6 0x19841b0402b8056 0x2dee1598c2896d7) (w 0x2a8c231847b0a0d 0xc005811e9547 0x298e531866c9703 0x10da5c6c47b08c5)))))))) (q (q (q (q (q (q (q (w 0x2a1256acad507f2 0x2a4c1e4852b1762 0x2e3e2d5859e8a57 0x1a6e31084bb0d35) (w 0x2d425cec0991485 0x12ac5bf4b5187b6 0x2ea61ed89c0974b 0x28622e1c5c30bf5)) (q (w 0xfdc50c4bab87f2 0x2ec60ac81ba975f 0x35e0a280d70319 0x125a0a2c5b50be9) (w 0x74c3c24bb781f6 0x1b6a5e2c8a30fe6 0x1c38446db81f6 0x204a5e3c90f001a))) (q (q (w 0x2f3e446800d000e 0x2f3a5ebc16b0d99 0x157453d4bcf8022 0x13e423d846497c3) (w 0x1c006860a97d7 0x2fb63fe80110ffa 0x205a323ca630c8d 0x229c003800d0022)) (q (w 0x1854466898a94c7 0x2fd614885f897e3 0x1922600c1f71819 0x5b440b46238c46) (w 0xa341af4c0782d2 0xf9401a4c0986ca 0x305e180835c806b 0x118260ec1f31791)))) (q (q (q (w 0x2a4431e4c2188f6 0xfe01f813c9523 0x305a613c0cd0639 0x2a4431d4c1785f6) (w 0x144c28a87e88c77 0x5b40b488289523 0x10fc3c14c379112 0x30ee22b817e9873)) (q (w 0x1e9e3e481db0f4d 0x1eca61ec47909c9 0x16ea61fc8f10976 0x55c5a64c4596f2) (w 0x156c0b48b4c9893 0x315621f8922969b 0x27e262bc6210c45 0x194c62d4c598232))) (q (q (w 0x2444fc4c678b62 0x24608c855b011a 0x2daa637c1a10435 0x147c4794b6b82e2) (w 0x24b2639ca910fae 0x18843cd496f92de 0x17c1b04c758f3e 0x138a02fc16d0376)) (q (w 0x2a641af44e38cbe 0x18ac33f4a998376 0x1c6638c803698f3 0x175a02fc05f1531) (w 0x2a66340867f084e 0x6640ce842900f5 0x2e7e30f8b9e98f7 0x15261e383c90a91))))) (q (q (q (q (w 0x15c251ecc731479 0x17943f645498a92 0x178c0114c7d8ffe 0x32060e0857298ff) (w 0x15ca641c0410279 0xe2c42a4c858422 0x1b5e2a686d690ab 0x17da643c5b50bf9)) (q (w 0x16dc6184c898b56 0x20042f187ec9863 0x322e34385728fdb 0x32360b386610a09) (w 0x194c13683fd0b79 0x324628987f8991f 0x12d441b4c938ace 0x2efc1cc8684906f))) (q (q (w 0x27fe32b89fe992b 0x325e43d84b50f51 0x1ed264cc29b0bf1 0x240264dc4b1096a) (w 0x326e64d87bf0966 0x327646a84bb0f61 0x309e0878c2709f9 0x327664d8c9d11c1)) (q (w 0x1eea64fc9f9116d 0x88a650c8fb0966 0xe345f64ca3801a 0x2c0c2b94ca58722) (w 0xce41998bec994f 0x2b561e38ad49953 0x10c263cc65718f1 0x31543cb4cab8ab2)))) (q (q (q (w 0x162426f8654995b 0x137e1e5858d07a2 0x1fea022c3fb0089 0x260e4c1877903d2) (w 0x329a657c529132d 0x18e41e94cb18a76 0x26ae26189aa8c73 0xba2bdc3bd0af5)) (q (w 0x127450f402f8776 0x2fae0678bea943f 0x30b24e2c5531389 0x156c4c34c2d8cb6) (w 0x260e4c18bc4930f 0x30525cec55d1739 0xeec0394bc58772 0x2c8632e8b2080e7))) (q (q (w 0x314a5c1c5591705 0x155c5924c158aba 0x2a062ac8a80964b 0x1faa502c55b1409) (w 0x40c60e47eb8022 0x2f5e2ab8bd6983b 0x2d9242ac65b10a9 0x70c5d34b658ab2)) (q (w 0x183e343860e974f 0x138a16ec55d05b9 0xf343ab44e38d0e 0x28c65188b668eaf) (w 0x2622225c3b30895 0x1460d49898ab2 0x2f7e2c28bde96cf 0x282a1b7c55906dd)))))) (q (q (q (q (q (w 0xedc5374c1b8ab2 0x14ae1e8852a94df 0x32523a5c1e10e95 0xc5634c53847a) (w 0x32562ae8436958f 0x138a3f5c2410fd5 0x153c3ab44e38cc2 0x14ae32c852a8eaf)) (q (w 0x2022563c1f9158d 0x1554632480983ce 0x240c0e487e89967 0x2f3e4468bce996b) (w 0x185646686410c29 0x21a25d6c0291759 0x264a434c0810c42 0x55c63d49938aa2))) (q (q (w 0x31ee005838d01ba 0x17da5d1c0031745 0x13f265bc5890b16 0xb9c18e4cb982ae) (w 0x76c3e74cbb821e 0x167c5ff85bc997b 0x2a5e2a88a968b7b 0x145a5ffcbc50ae1)) (q (w 0x1c4228bc3730c42 0xdcc3734cbf8aae 0x3400887389983 0x33164898cc3800e) (w 0x6fa663c40f11b1 0xdc46a4cc9821e 0x23fe47f8ccb91ca 0x17e2666c5131165)))) (q (q (q (w 0x11f42524ccf8ba6 0x334e063817899a3 0x26d640c89b50cdd 0x1f2200c401008d) (w 0x197c1ae4cd58856 0x33661728bf099af 0x17ea66dc5d30d05 0x18ec62745b98b72)) (q (w 0xa441ae4cdd8ba6 0x338629d8ab099bf 0x244c4878621122d 0x26f43108bc699c7) (w 0x1c00680110e72 0x441144ce399c6 0x33962c38007001a 0x88a673c2d90fd5))) (q (q (w 0x18844954ce98022 0x3c401b492b925e 0x31741db843099d7 0x14c034818e98bb) (w 0xd841c38ce680a7 0xb641ad406986ca 0xb9466b4ced8706 0xdfc0af835a99af)) (q (w 0x33c632d867e99df 0xfdc556463b8c76 0x2ab625284a913f6 0x1fe2679c4b5006d) (w 0x147c28c87fb0a96 0x13bc5cf866e99eb 0x33de2d785fa973f 0xb441884cf9858a))))) (q (q (q (q (w 0xc8c1968ce499f7 0x123c08b8b5899fb 0x43c08a87a499ff 0x3400887a49a03) (w 0x1e963db80070f6e 0x4400680070e75 0x1c1124d039212 0x9841208d058022)) (q (w 0x1852683c31d0602 0x178c39d4d0999ca 0x2462517ca2f1a17 0x8c686c5e50bc6) (w 0x34460a087d69a1f 0x223a689c1ad12fe 0x340a68ac8910bc2 0x196c1ae4d178bc6))) (q (q (w 0x346e2d580329a33 0x34762c4858b0be9 0x2d4a688c1511a21 0xccc2e98d030bc6) (w 0x17843744b538672 0x3c00988c71a3f 0xe0468c4d218012 0x348e2f286e89a33)) (q (w 0x1c692c5e51209 0x349e19c83331a46 0xce46938d250019 0x34940084d278666) (w 0x346c19c83331a4e 0xccc19c8ce50652 0x2e6e19c83331736 0x349607d80ef0f61)))) (q (q (q (w 0x1d7e5a9875f1735 0x8c2bd80331a19 0x2e6e18f8d1696a7 0x23b25a9c02316a6) (w 0x1c4144d278bc6 0x1dd2694c00d0022 0x2d4a695c1df03b6 0x5443e14b5384ca)) (q (w 0x50c3e64d2d828e 0x1fc407888849a5f 0x3c44354d318f56 0x17ea435cd250f52) (w 0x195c2fa85d316a6 0x72c0e7878e96a7 0x34ce00680149a4b 0x1ba2694c8f71a51))) (q (q (w 0x340088d35800e 0x445e34d37920a 0x34e62f18924978f 0x141269dc5e3124d) (w 0x154c22b8ae5155a 0xfe41fe89c495cb 0x34fe07d83129a7b 0x262a6a0c1f90755)) (q (w 0x7341d0498b8906 0x23ec2ed88fc9a87 0xd4415283129a8b 0x1af435f86e3135e) (w 0xacc04289429a8f 0x16342c486549a93 0x2a8415b88ac9a97 0xeec1e28a30856f))))))) (q (q (q (q (q (q (w 0x14644da43c5877a 0xb9430b49b586f2 0x2a8615e83aa9463 0x2ada6a6c1f7133d) (w 0x15ac2784ab78476 0x54404281ac9a9f 0x15440fe81ba9aa3 0x355604287f69aa7)) (q (w 0x1c0202fc05f0371 0x19aa6abc51d0a36 0x57c45b4d598836 0x1b360ab86cc916f) (w 0x2b2259ec40f1679 0x103c0174ac982b2 0xfbc1428bc09ab7 0x159c338846b082a))) (q (q (w 0x1c94399876909de 0xd446a786e50dc2 0xdb428981510562 0x534345428583aa) (w 0x1b16362874488d7 0x1d162a789b715a1 0x2d124d1c1c11345 0x233423049b78aba)) (q (w 0x281c5cf48cd8c3a 0xe443644b458ed6 0xf342928c02973f 0xe345cf4c038a96) (w 0x35762948570973f 0x6c61a889bb0361 0x1bda6afc5ad0bf5 0x11dc058801d07de)))) (q (q (q (w 0x159c337841d0096 0x63c0c681ad0356 0x1adc34e87330ed2 0x147c1a786e50dc2) (w 0x272a00ec3730282 0x8342ba404b969e 0x10762a585048163 0x2f8235bc5b50bf5)) (q (w 0x18ac34047698206 0x1b845454d618cae 0x25645b64d638dd6 0x23724acc2430b4e) (w 0x21364268d658bc6 0x17e4260842707a5 0x10a413785fc9acf 0x914187426f884e))) (q (q (w 0xc3e60983d2848b 0x19ba0a4c14908d5 0x177c46f446b8a26 0x35a655a85728bfb) (w 0x35a26b5c9970a4a 0x35b62b88d698a76 0x1a4634886cb0441 0x1fda318c6310d01)) (q (w 0x12046b346cb90d6 0x144c0a88b449acf 0x307a4e7c151139e 0x307e2fc85fb0baa) (w 0xbcc5e082750699 0x106c2388bdf0456 0x1b843b586710cde 0x19dc37586ed07de))))) (q (q (q (q (w 0x106e289836d0746 0x1bb4238c76b0ee5 0xb1c16086c88cef 0x35be03b80aa8ee7) (w 0x35c618283010cfd 0x2e12547ca8f0749 0x8342b84d738ba6 0x35362a88d4c9aeb)) (q (w 0x35de2898ae11aa1 0x107c026828900d5 0xd4433880eb01da 0x1a7c3b58b0b031e) (w 0x1cdc39786c30d72 0x1fa2026c14106e6 0x85a035c7e50c42 0x1b5416b40ed8aba))) (q (q (w 0x24d428988f08513 0x2a762d38a9c8dab 0x2b826bcc55511e1 0x35f65ca8d7b8a26) (w 0x246c3998b951925 0x2282649c6eb0de2 0x324c52687f31afa 0x1fbc04289711927)) (q (w 0x2cd45264d7d8aaa 0x2143fc87f30a26 0x2cd66be85551926 0x1aee15980850d75) (w 0x2cd4459887d100e 0x22c435d8804966b 0x8c59a84b113ca 0x181a59ac1c1091e)))) (q (q (q (w 0x178c4004607888e 0x35f62f0873a9927 0x9346864d7f8dd2 0xe8433485669b03) (w 0x1bac39686698c92 0x360e35f891b128e 0x1ccc37587590cd1 0x2d1a334c6dd1392)) (q (w 0x7ac2ab8777147a 0xb5a5a3c79f0382 0x1b4c26489cb0c4a 0x2ec1af800106ce) (w 0x4fc027801f059e 0x2e545ab8d3f0622 0x19a45a3877901f6 0x7041a387811b06))) (q (q (w 0x1e7c3bd87870d0e 0x1e5a000c4b10f0a 0x1dfe3bf877b8bc6 0x1e7259ac55d1669) (w 0x28ca000cb350002 0x251c32585a70b86 0x8c15983a50dde 0x88c18e45c38382)) (q (w 0x9040088007001a 0x12c42e14b3599ce 0x1a414781a08b87 0x246c0d6813f00d3) (w 0xacc04283a50dd6 0x201466283870046 0x1a1c0e085c31226 0x1a1c0344913842e)))))) (q (q (q (q (q (w 0x35ec4504069870e 0x1a409f8167035a 0x298c2588023010a 0x229c3f988b31162) (w 0x15740e082171226 0x4190832b0262 0x6241d040018efe 0x1ccc3758b570ace)) (q (w 0x1a636e89c90d3a 0x6263f085db0fc5 0xd7c1b2828d0739 0x17ec497439d8d0e) (w 0xe942d385f1055a 0x246c4a386eb0c96 0x35e22f8c1ab0d7e 0x15544504913917e))) (q (q (w 0x159c39b86c3117e 0x1f3c43284b10a3e 0x2d1e3f988b31162 0xad4397847110ed) (w 0xde43a58567055a 0x11c625887cb0a3e 0x55634786b302a9 0x19a469f82a9035d)) (q (w 0x12c423880fb1b06 0x11c439187c288e3 0x155451e44718962 0x1ace14883608cd3) (w 0x178c494474b8536 0x8a6bdc0231af3 0x29044574d859a76 0x159c398894705ca)))) (q (q (q (w 0x1942194d878a3e 0x1c8c23887c89b13 0xa4457744718962 0x1f94264836706c2) (w 0x1c8c343839d05ca 0x9c402885c88f93 0x335c3f086950aee 0x1ac11682e517e2)) (q (w 0x19241b3866704b6 0xe841d288450c96 0x1cc43798743128e 0x1f4434387370e5a) (w 0x14613f87c50fb6 0x144035c6690acd 0x6ac0d680f901ee 0xc8459a87c9027e))) (q (q (w 0x1f743e184710656 0x14625887231b06 0x110c27d88191141 0x187c31088af1462) (w 0x1cc438f89470c92 0xc842b3839d0e5a 0x1f3c5a3851f1b0e 0x12c434380510fe6)) (q (w 0x8b6530839c80a3 0x21ea028c0511af5 0x318c496425b9226 0x9c633885cb0bd6) (w 0x96c1958321198a 0x1bac376891b0ed6 0x201457c851f06f2 0x14445889350fce))))) (q (q (q (q (w 0x40ff81f3025a 0x24dc0d640018382 0x60008a3a84b7 0x126a238c5550f19) (w 0xa221d7c3af0766 0x11c2144c21f0176 0x346c6864471810a 0x17e454f44fb9466)) (q (w 0x159c21e8d568b93 0x1a5615080228ccf 0x12b46ab8d590e01 0xae41d24743895e) (w 0x1a643a186668573 0x1e3447388230572 0x16fc2f58bc08573 0x105425784ad0b06))) (q (q (w 0x144c58b85670cd6 0x8a15ccbf90572 0x17ae43985838bca 0x1d0e07d89e316ad) (w 0x21142238bdf0571 0x1bac39684ef075e 0x10ec503876b13b2 0x2d5c35e86bf1236)) (q (w 0x144c25684af01f6 0x34fc34a83a48573 0x1afc48d89af0dd6 0x4fc3e4c85716ae) (w 0x3ec35047d18382 0xe1c1d088530dd6 0xf3c03d46a186ce 0x68414780590fd6)))) (q (q (q (w 0x1a1c16786a106c2 0x10ec2c2870080b3 0x159c52c84af095a 0x55435285130116) (w 0x13c15486970d1e 0x87c1a387c90176 0x7c1d086f10e66 0x277c5ca8d3f075e)) (q (w 0x1bac07d891b1392 0xe1c35083a110a6 0x1f4402c835f06ce 0x1fb40c186870382) (w 0x419a833d0262 0xf5a02cc1ff03d6 0x1646bd407b8d8e 0x22e6c0802280b3))) (q (q (w 0x16205dc0851335 0x29ca02cc001065e 0x124440c4131858e 0x1bac48d871f0356) (w 0x1f2c436872315f2 0x17bc2df86c4843f 0xebc3e282f704aa 0x12bc58b84151a7e)) (q (w 0x1f6c3eb837706ea 0x2be41d283a10ace 0x26bc4ec86eb0e5a 0x1afc48d8a070ed6) (w 0x87c07d8b570d7a 0x28343eb4377947a 0x246c50386eb15f2 0x87c1bb8b570d7a)))))))))) (w 0x4fc3218555147a 0x43f 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,41875712459471098942461126424248131671),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,20771215915279992755492794126762762269),(17,46),(18,60452784991338113027678348),(21,127008760782983),(23,116009685147786),(25,1044962122311057576),(26,8523143442064859005063),(27,12618090910408166268950),(28,84628054184646193696653329),(31,65289410570967669760229511),(33,7822338328240803946633),(34,896308694488260742),(37,557140121178522127386953613344),(38,480499473145944359174848778923432426545168),(40,188591443028348073125532758602772557986415348141449248),(41,703177750375228977241928114187),(44,2810198825072312664739595318900593084972326977),(47,619037122183862229513085903002),(52,6308069573702868923375807382151197),(53,871585958248689168674189934624),(57,1026942225236975816),(61,252569994259103259350857695238),(64,12618090910408166268998),(65,76473745596118427655225504),(69,12282290311),(72,7932924197847889485967),(88,1013430876934185105),(91,156547503123621811077211596800598703620128),(92,999918978607972553),(93,160950340765492773027376709649),(96,4503239689706928515274841466798220),(97,8117414157133615882380),(98,127008022683795),(106,76473782579687914745856205),(107,703177750965524787600633831443),(111,136904701657289),(118,8265145753302704816272),(121,2072795),(134,74962256293719262833090758),(146,999907981142663335),(152,136905372278929),(162,136905372827849),(164,117570471193471488694116358),(169,2029367045683685826574),(170,1825580289944514897476308764278790),(187,878304192523108507),(189,981886983952629915),(190,64080595611984007657504902),(194,1540340479873966102),(196,16107405340),(216,18136064199188363872485390),(270,80273610948643),(271,23021427535668994707617357112695932947731205849119),(272,194620672491619),(273,873790146729820294),(274,873792345753075846),(275,873796743799586950),(276,124804368777350),(278,623997345891670223691776753818),(279,873791246241448070),(280,873793445264703622),(281,873797843311214726),(288,107214464712872),(290,1396146124410445865),(295,1040455772025569414),(296,126455112851590),(301,1445673074652561422),(308,9335178534809304006837),(311,72845935015996678770720913),(312,940909389640931656109170327612),(315,9298280541963484430557),(317,12483657899),(318,11544125578),(322,170159794802593255868650828357602610855967),(324,282270278373146871828672757766),(343,117269494144196338226946082),(344,37781330205425513064038426),(347,1080969473349263407),(348,163140121661021964807507684806060692587175391348867089),(349,8855256846250518388753),(362,11289920813158069854226),(363,11289920815357093109778),(365,127008761110663),(366,108862389870731),(372,73450582456316567458594962),(373,1089971177462849682),(374,1089973376486105234),(379,517249969341432039186687935647780430217282),(382,9335178535359059763379),(387,1013431975707648145),(388,72846340947973834312057026),(389,284754017687187866719820660761),(391,76171219006822038487269570),(439,14631493833),(461,1135011022429847708),(462,623989184498667170528427737242),(470,80273610948675),(471,188022327369750),(472,32039338462675541940060166),(474,1884387),(479,8966117539901095518355),(480,14794739153262386675778),(482,1135044561695826115),(491,1468229558448218118),(494,69823878766432928203858114),(499,8523395679932774531207),(500,8486502190684971794626),(512,1049431082355728518),(513,972888033719558280),(515,1121530463137759433),(516,1486246156249423882),(518,8523413697628678111376),(520,119860459298954),(521,209465086214232),(525,11419319741546961422224856298497859665496098856992),(526,9224385467731911786650),(540,37783174906860529969790998),(549,282280555275775397087943393298),(550,846853145309220565352855535686),(553,999917329071677587),(559,1089990970954121427),(560,981902380739747986),(561,1089988771796639890),(562,1089990970819895442),(563,1089990970954113170),(565,14020088509750865256508),(568,8227896424701978992655),(578,76171477306276167280058568),(581,132504104575136),(582,127558852468871),(585,27506309415048039130251290),(593,1089988771796639923),(607,10551929440923711381518),(608,132505715417264),(612,37783396492985339442855968),(615,139103322202328),(616,626472924218563573681246240962),(617,138554640236747),(618,1121531013564825817),(621,9187505488733100589209),(622,1896147950112809048),(623,1121522216330772632),(625,9261233907786281304210),(630,29319845736440270149992480),(637,1121520564244381743),(638,8191178615430451511443),(639,132506721984685),(651,309521584070576445756839010321),(656,2515266406971510306941989988876316),(661,9335052420825128337562),(664,8412710713539151020189),(667,8412728729037172129949),(674,1135030266232520860),(675,87971601760395),(676,76170628670473784838586524),(692,1085473625619144864),(693,1562782060006162458),(700,1621353595046060072),(701,1982691),(702,136355079839911),(703,136355885244595),(705,103),(720,999887088878010513),(724,13282160193960348811304),(728,127008090284179),(729,136904701657257),(732,132504641470633),(733,1117020816129196200),(734,9150666051479267508390),(736,14020088509751536091179),(737,475417639663032796500961271825),(738,284753715345052483775252078606),(740,1062946278746890289),(742,10588976081698453446681),(743,13429734148749316948012),(747,131957301805228),(748,8486502190685038903435),(750,1966310),(755,122060422193353),(757,15436529718),(760,5111474265823216684193957768544278),(766,131955757334575),(769,12765561280206010277917),(771,13651113095329869389874),(773,711649014735487006),(775,1135045111116079305),(778,76171551124784806201032882),(785,4464634536726975152160),(787,13724918087124272185396),(788,2515308503280075497729613917339700),(792,9335178534809304211644),(796,76473598022154291630325941),(797,626473226892803394847127330996),(798,1117027414004367540),(799,999917878961684615),(800,1135043461982617780),(803,4612231017761222754364),(819,8276094665860160089353457924046865),(820,1135030266366230621),(827,11843895159597141033020),(837,14351864145614343323654),(838,122060488687755),(840,262474119626695491017844785186),(841,2312442300355490579888528234397714),(842,401447),(844,15089887040847405711394),(845,37783396492990289057120281),(846,3514655),(847,3547451),(849,73148498426729117535846543),(854,3449113),(855,3514649),(856,3547417),(857,9224439493333106401434),(858,3416349),(859,136905372541104),(860,3547421),(861,26296534901071586967937041),(864,2810177),(865,3547423),(868,963869287847886934),(869,7896026205551489368087),(870,8191075032089131950227),(871,3383599),(872,3186995),(874,9298276025712023183453),(875,1013428126947156118),(877,3209981194294905790478),(879,3547447),(880,3383611),(881,3416379),(883,14020088512500852293692),(884,1035908187906162790),(889,3547457),(890,3187015),(891,2028448957264014187361744988487686),(892,127008492830921),(893,14647165200672710262850),(894,3285357),(895,14942313105852063088706),(896,15052993570294320398402),(897,3318091),(898,8265136760399987286172),(899,27808651491856696255627278),(900,1089951383434608754),(901,8412728724089369837728),(903,972895731106177177),(904,16309272795),(906,999887088878043275),(908,284755528881373903497283764246),(909,3514711),(911,3383643),(912,2842911),(913,4612122915974116802589),(914,3514715),(916,68915893012521213693763723),(917,1080944184179867760),(921,3514721),(922,702641815480746012),(924,1116972981198831736),(925,80273610948714),(929,3209981194294905790490),(930,68917073626653331433922705),(931,1139516821147582617),(933,1126030211521290394),(934,3579060201952221806617),(935,3383667),(936,3416435),(937,3039579),(939,123708817064096),(942,4464580493531446706208),(943,139104932995265),(946,11585118278274758623261),(947,14020088505352482938909),(948,87971601784967),(949,3416445),(950,309517654212968340240143351840),(953,8892294512816187121750),(957,9664061456),(958,16980533470),(959,1179664),(978,810742502202212376),(979,702645111263445025),(995,824256598411174023),(1013,1026919683100868776),(1014,1294366),(1028,4464548965583463874585),(1029,11584965138294637936671),(1031,819735405792378934),(1033,837749804301860922),(1035,864771402066083904),(1036,12765709898993713274909),(1037,1441187618846146589),(1038,1126002723126460554),(1040,14315123807345938333762),(1042,981864992377716826),(1044,1008886590141939808),(1045,1126021967399051459),(1047,4888330613217268276931212305760282),(1049,15100108871),(1051,4464634531228745654297),(1052,123615100291544634567647238),(1054,231455318671448),(1056,1135006073687965820),(1058,1441220604597805088),(1060,1441187618846318624),(1061,75566055066686831132631199),(1062,1753174),(1066,1139531114798727325),(1067,1490998),(1068,16107618358),(1069,37783211944479808651763729),(1071,13872514559911175979096),(1076,37783396492986990254022726),(1077,963870386016215063),(1080,869289846577012881),(1115,64684431138816591129526358),(1117,707150362641645626),(1119,86441553801710807428620317),(1121,1126033512673812693),(1126,75566829861467523177136274),(1132,14698496142),(1151,846824135148410040490903928854),(1165,3383583),(1173,9298249016208954138736),(1180,1445673074652561430),(1181,999901932352168075),(1182,1292568831210160160),(1183,10551947470165694996502),(1184,5801383230797183359292692140400662),(1185,2398292919958622093326),(1186,1126002723125698587),(1187,3449209),(1188,3088705),(1189,4464634540573453582368),(1190,122059079475335),(1191,8412692696941886718105),(1192,1544752266454679566),(1193,4612231017211802386520),(1194,2892063),(1195,1589788262728384526),(1196,70426090750071551153365047),(1197,999886538786652299),(1198,981904030141407378),(1199,15503909066),(1200,74962256293719262832951494),(1201,122059415404683),(1202,8412670172346411663499),(1203,194071923425368),(1204,9335079443522806939842),(1205,122059347943563),(1206,122059079426183),(1207,1117024658647875681),(1208,12214255663),(1209,1441214007527989280),(1210,8855419025868775497821),(1211,86441553801713007995387935),(1212,708131022280062442320593084447),(1213,14899331143),(1214,14898749455),(1215,10551947470165694996494),(1216,86441775180659589822799886),(1217,1008911880251637793),(1218,896295497529737232),(1219,968374535870169230),(1220,127008224501964),(1221,138555110105305),(1222,10551974489564368805902),(1223,1139548161054187691),(1224,19647258443765338347929626),(1225,8301904115868982468750),(1226,1085473625686253728),(1227,123709823869088),(1228,9335178538109382574258),(1230,2048215),(1231,1013431975439237273),(1232,37783211944482009621430304),(1233,1121520017172799521),(1234,1139513522008596634),(1235,8191322730618527359118),(1236,999887088878043281),(1237,68917073748282960992985282),(1238,2892097),(1239,3449143),(1240,231450888945686),(1241,309521584070549411513952895005),(1242,37783211917454912755327005),(1243,123709554942105),(1244,8191345281055680061587),(1245,2580767),(1246,1134987379708313724),(1247,9335079445720152146073),(1248,9335079445721964413122),(1249,139102919434394),(1250,1094495120471548102),(1251,139103322202272),(1252,3383607),(1253,4464634531777360658464),(1254,2629943),(1255,69292378575947752997978706248991203359),(1256,2810167),(1257,157783609884694),(1258,139105000005852),(1259,1139534415682822304),(1260,3449175),(1261,2810143),(1262,26599578080272879938953242),(1263,3383639),(1264,3088727),(1266,9150593984536427307062),(1267,1135013220513423484),(1268,139105000005820),(1269,16779059359),(1270,1085494518286459016),(1271,8191196629828960985235),(1272,16980361403),(1273,1126033512875180210),(1274,1126003273486450827),(1275,29319845722916825407553568),(1276,67103315912804819283296390),(1277,122060220686486),(1278,87421510402190),(1279,1139547611231699122),(1280,16980361435),(1281,2048225),(1282,986406526632845459),(1283,3416411),(1284,2842967),(1285,127008492937358),(1287,1139547611231748312),(1288,139104395829424),(1289,1139543209829310624),(1290,914317595439652998),(1291,999907979531780230),(1292,1035945575462789254),(1293,122060422086854),(1294,26599578080260235488075790),(1295,119861331779735),(1296,16107421726),(1297,1134992872366907451),(1298,12482723887),(1299,1523770),(1300,132506990387373),(1301,1134992875118403645),(1302,15503745190),(1303,9799024774),(1304,9224471048768611377335),(1305,240),(1306,113),(1307,94905289007702009469853725),(1308,15033172015),(1309,1835104),(1310,1135030266030686301),(1311,1013397337668722827),(1312,1693422187489157208),(1313,127008492339335),(1314,16174096433),(1315,1693485962854604888),(1316,94905289007684416478355482),(1317,136351657074840),(1318,1441187618040840209),(1319,16174678185),(1320,8191070527389791625366),(1321,8191322730068637335705),(1322,105564995944592),(1323,1818819),(1325,10551947455322220896270),(1326,138554371571884),(1327,122055925284999),(1328,137451504312474),(1329,864790096045736000),(1330,74960522106096258303393944),(1331,2028404384168011861222355525255174),(1332,1693419988063027285),(1333,1693419988130209817),(1334,9298275992726473170974),(1335,76473081513328474905436314),(1336,16175136877),(1337,136905372336297),(1338,13651153631026661179442),(1339,69823804902845404135481366),(1340,3121467),(1341,999887088878010503),(1342,849303340732224389175256293408),(1343,5829873742162616893457),(1344,14430060745),(1345,1117027414004408500),(1346,626466576841461225469494444186),(1347,1139548157295632477),(1348,67103352950434546278785162),(1349,11585073225236054728730),(1350,132506990731465),(1351,1441284387479494688),(1352,1134992874514653275),(1353,1126021967331745946),(1354,206724628684888),(1355,1013416029702013078),(1356,9335178535360401997996),(1357,9335178535359059861691),(1358,792720403352854558),(1360,869298093786661009),(1361,41543283761114278759935602358188392587),(1362,123709958037715),(1363,1094495120404332698),(1364,67707778714526292569571424),(1365,7084252354570109820987),(1366,68916963067816319242567830),(1367,9150670557827942875336),(1368,8412728726839155589314),(1369,1013431976714297501),(1370,9187505493132019597506),(1371,136352328163480),(1372,873796744135131270),(1373,8412728729038447247554),(1374,1693419988130127897),(1375,13872514559911175839769),(1376,15436406918),(1377,1035928531555762310),(1378,106115020226720),(1379,60453412140099823989784715),(1380,8191075032089131884683),(1381,74961702850856956909060248),(1382,9224466514380846350490),(1383,9224241334398806737050),(1384,15101264032),(1385,1094477526070509718),(1386,1135039612148326542),(1387,1013412731167121555),(1388,136905573990569),(1389,999917328870744214),(1390,819734300642762767),(1391,8523395679382683443335),(1392,1292586425544015904),(1393,29319845722898681519357974),(1394,75566829870475272254603414),(1395,10551929440923711389721),(1396,11585118260681431556122),(1397,1094498968359362743),(1398,27808651491856696322809878),(1400,1013431976714576017),(1401,75566829861463123251609746),(1402,1292566082363932698),(1403,8296213655892576140887563882840074),(1404,1441220604597633053),(1405,15101149382),(1406,109412682498185),(1407,13355909257),(1408,136905372786864),(1409,8412728726838417309849),(1410,1693485959163346993),(1411,113650834045416353091297312),(1412,1135039612819636445),(1413,10551803340134145040406),(1414,4612172457219889520669),(1415,16309272763),(1416,5756068777307792465944),(1417,1139544862452711644),(1418,127008023134358),(1419,12765709902292852490266),(1420,999907980135874704),(1421,14899437707),(1422,29319845736440270149648410),(1423,109960827576454),(1424,1094498968963571890),(1425,8043465016613079097377),(1426,986376289995956366),(1427,188569935560726),(1428,11806208973588706598929),(1429,170436315242518),(1430,2029367045683685834774),(1431,26599578134303431016497166),(1432,11437508310083813433366),(1433,1085494518957400233),(1434,68915671624575129729958038),(1435,122056529404039),(1436,122059347976331),(1437,53198639710281036591120524),(1438,122060488712331),(1439,1288108110657085462),(1440,9335079445720152416409),(1441,1013431976445812881),(1442,8458383848191200402402953375744026),(1444,999887088877944971),(1445,14899822727),(1446,968376734960574611),(1447,123709958094937),(1448,127008157278374),(1449,1139548710609158337),(1450,1292583676697788442),(1451,10551929453568162258970),(1452,48060409819999336426815512),(1453,127008761372838),(1454,8191340745017036750987),(1455,1040455773166420102),(1456,1121530463808970968),(1457,1139547611231781084),(1458,14497276039),(1459,8929264565456209174663),(1460,2048219),(1461,986391685037899935),(1462,1396179110363324454),(1463,15369691238),(1464,127558852731046),(1465,1396163716932059167),(1466,129757943210096),(1467,616566985867709920896671514656),(1468,1049460773398061206),(1469,96718677547955175890878481),(1470,123709958037664),(1471,15101296856),(1472,963870386017198219),(1473,127008090284242),(1474,136905372827879),(1475,2048159),(1476,9187573055923462799573),(1477,1022417731398590602),(1478,1089992620221554834),(1479,1121528813870399654),(1480,8855306450725860901008),(1481,75566866831521262576779476),(1482,10551929453568162258958),(1483,4464580488581832114208),(1484,8892393559566422908960),(1485,869295344940548143),(1486,15503450247),(1487,7896075762190894997590),(1488,127000640020519),(1489,981886983818403975),(1490,15101296729),(1491,10551947485558790660121),(1492,76473081513331774044299458),(1493,1049465171377447046),(1494,999917328870269063),(1495,1035947225669755014),(1496,8191075032089131860107),(1497,9335178535359059812509),(1498,12618009843415447429145),(1499,12617969311018801094687),(1500,36573216146123571549315086),(1501,15101296800),(1502,12617969311018800898073),(1503,9335079443521531822237),(1505,13651113095330674655303),(1506,1026942225639629000),(1507,8929251051358054056050),(1508,8191075032088662122631),(1509,931024605758256128664122351638),(1510,10589516532345838510112),(1511,837768498281513018),(1512,9335178533710866383021),(1513,1441205211435073561),(1514,73148203422957272563351750),(1515,986376289995923603),(1516,63140865388219903370051416335550316610),(1517,1085494518957547718),(1518,1085494518957662409),(1520,87971601760391),(1521,1558361475721682970),(1522,1085473625686147217),(1523,9335137974920840192145),(1524,14899789839),(1525,133055739748507),(1526,810742502202261534),(1527,132506990485703),(1529,132506721984657),(1530,132502963724459),(1531,869298093987963025),(1533,3579082729848245288992),(1534,16779010263),(1535,68917073752785460169080992),(1536,1013430876867125401),(1537,9224462031674356187341),(1538,1013431976714576029),(1539,7084391984856363483200),(1540,1126002723126616218),(1541,6369280803736230665563365718851643),(1542,123709823836320),(1543,73148535482366097423524041),(1544,123709555400864),(1545,138554640228553),(1546,87421711761553),(1547,137451504312490),(1548,8929061901822569136274),(1549,15503909006),(1550,999886538719502471),(1551,75264524628591470422917293),(1552,995415378779332754),(1553,1441220604597854240),(1554,851282596369686674),(1555,8191178618729053544595),(1556,11806479192865622065184),(1557,9335178535359059812533),(1558,1139547609687875765),(1559,75566792796825545340256426),(1560,16712081577),(1561,842273746773524627),(1562,9224214310602556022938),(1563,8264857502583775559738),(1564,837748703112208442),(1565,601703846640862854327546560650),(1566,9150593986187641815192),(1567,9150566928848098377817),(1568,1085497268139040913),(1569,616566985867709920896671506464),(1570,74961998034795331998515350),(1571,9335178535360200933549),(1572,8191322730618527391891),(1573,9224466514930870706330),(1574,9224493566766748229813),(1575,9335178535360469106861),(1576,8744535893397986181256),(1577,76473561164692741804105885),(1578,131948509667345),(1579,37783396492990289057349664),(1580,67103315912809767085621382),(1581,127558852821207),(1582,1035949974650273994),(1583,999910181239398539),(1584,80274080784430),(1585,132506990256273),(1586,122060489146507),(1587,1121523315976626323),(1588,5071166968674295311745459713974426),(1589,103375185313602399407587400),(1590,8966117537701804040339),(1591,37222846487516248348453008865515143308),(1592,8966117537701803770003),(1593,1135026963334570077),(1594,9298248963432396005392),(1595,138554640236757),(1596,1139547611231781052),(1597,477899565403894972799394144400),(1598,15436333086),(1599,107),(1600,123709958062113),(1601,65289410570967669760229521),(1602,1013431976446140561),(1603,1121528814205739184),(1604,1121528814205984944),(1605,138003810549920),(1606,8191345281055680061597),(1607,16108036313),(1608,8043492053604476100638),(1609,10603585566),(1610,13288857742),(1611,9150404799260976144438),(1612,132503836164269),(1613,1117015863091470423),(1614,1117015867252736089),(1615,67102135172563114608607318),(1616,1008889886528970839),(1617,564559297457987292910505312390),(1618,7121294485151041167390),(1619,68917073752778312739192985),(1620,1121502421631352862),(1621,14430060742),(1622,131951059877985),(1623,123709756276893),(1624,564568668182836499153134264473),(1625,14698463371),(1626,9298167905236373741599),(1627,16175112368),(1628,8191178615430451536019),(1629,1094475325906346131),(1630,7084252339176946802713),(1631,16309248159),(1632,114852565094406981989916701),(1633,9150611980242568675448),(1634,1116991675178483832),(1635,14698004619),(1636,8191178614880360095886),(1637,846818694760842776950768074774),(1638,9298023757610624966720),(1639,139104395591853),(1640,9039904513996642492566),(1641,8043492070650799120522),(1642,1067447680156934282),(1643,1094478076094898346),(1644,76171551124784806201090231),(1645,9335178533709792379053),(1646,626473226892803397595906343085),(1647,9224439493333106442413),(1648,68917073748281861346967709),(1649,76171477310752275358351477),(1650,124806650757288),(1651,8412557571359201657000),(1652,564559297457987292910505246854),(1653,103367400738063698075312153),(1654,6899906541816393212058),(1655,7121285483450149871763),(1656,1139544861982556347),(1657,103367622207080622914215958),(1658,8227959494341302665245),(1659,132506654736553),(1660,132506654875817),(1661,1396179110363324438),(1662,136904432869548),(1663,7932816107608877383704),(1664,6752224486891466080280),(1665,98967590600810),(1666,68915929865476964667949194),(1667,564557786411420262863350186122),(1668,623997346814237107109959663784),(1669,80273610948655),(1670,1884207),(1671,230),(1672,981870484633411611),(1673,86446239585456102966550542),(1674,15436562490),(1675,98967590600751),(1676,1139516821147631786),(1677,9187564043226314096808),(1678,1974501),(1679,1035908187906162795),(1680,1884355),(1681,1035908187906162735),(1682,1008885483583037465),(1683,14630469679),(1684,1008905284121591904),(1685,684626314707345437),(1686,711654509138894875),(1687,6862891406993494630427),(1688,7896044219949998620695),(1689,564555065922452710034360025104),(1690,569521333484595538356677460070),(1691,1035926881885814886),(1692,16241279023),(1693,16643981359),(1694,1094502817254269129),(1695,1396163716931960863),(1696,869298093987979409),(1697,1441187618913247257),(1698,16107962464),(1699,86742641432381106170314774),(1700,2398288416358994722833),(1701,16711983320),(1702,123708548309145),(1703,27808651491857247890653210),(1704,86441553675605619815735313),(1705,1013416029702013070),(1706,7895918079570966880271),(1707,123315045737123898500644930),(1709,986404330495336599),(1710,1013431976647196829),(1711,132506654941360),(1712,1139547611231649980),(1713,11843327642267988451354),(1714,14362001455),(1715,8892357585753643434160),(1716,616563056637872164558351892637),(1717,75264044999740254328471712),(1718,75264044999740252650471581),(1719,6494033124652764766350),(1720,139105000063157),(1721,1139547611097522349),(1722,1013431976714248337),(1723,2535541388330389455694742132350993),(1724,16912449583),(1725,2064508),(1726,80273610948711),(1727,126453636219014),(1728,100616522227759),(1730,2031736),(1732,108862054187147)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9244978c891241 0xd741488023056a 0xe941d082ad06ce 0xb3c4d786eb1a7e) (w 0x2d5c3a186bf1236 0xcf410f887d1082 0x434381c1066a 0x31f210fc059027e)) (q (w 0xde415aca2116ee 0x87c40387c319ea 0x16400081c10366 0xdde2f187e0843f) (w 0x27243758af90046 0x215c16780fb0622 0x40e08335073a 0x1f0a10fc21f00b2))) (q (q (w 0x7cc15a468f8aba 0x704347837901da 0x1f0c2ab87d681db 0x164076800083e7) (w 0x147c0f940ed843e 0x16410f80ed1522 0x3b65708b9480b3 0x419780591af5)) (q (w 0x1662f188aa8003 0x600081f38046 0x28ea05dc2b30175 0x176c47740018002) (w 0x11c425880ec843f 0x2143bb42b591e2 0x296a347c8bf172a 0x2b74436856712aa)))) (q (q (q (w 0x159a34bc9e50f96 0x12c43ce46a18962 0x1b1625889268d4b 0x246c39685670bc6) (w 0x28f434b82b50d1e 0xad62aa8023091e 0x80419d87ed0382 0x23b2347c1f50416)) (q (w 0x111c40c469798fe 0x1f160a18ae28d8f 0x28ec00083270d1d 0x1a3e34389f48003) (w 0x3b625580ed10ad 0x7fc3e4c5550a89 0x7ac2ab85448fa3 0x6540c8835e8fb7))) (q (q (w 0xa442e447e58d0e 0xab404f87930fd6 0xc444e486eb074a 0x215c16780fb0db6) (w 0x7cc0ca819106c2 0x1f6c34381c1042e 0x1f4419e83350002 0x13dc2a2409f8002)) (q (w 0xcd404f87e5073a 0x214352409f8002 0x1b7439980230ace 0x65607d86db0622) (w 0x1bcc2fd82bb0749 0x1e044f285670e6e 0x123c0ff819510ca 0xb3c000850d0382))))) (q (q (q (q (w 0xbec1a0826d04ca 0x27e00087c9013e 0x1f942a284f70459 0x27c3f641958d0e) (w 0x27e00087db032a 0x31d44b3422d865e 0x361425885c30ace 0x40ff850d0382)) (q (w 0x7cc04f822d05ca 0x1bb43b582708577 0x24d43f3837915f2 0xcac0288cc51162) (w 0xb6428681c1025a 0x1f6c15d8217013e 0x40ca822d0002 0x27c10087c8813f))) (q (q (w 0x1eea000ca3b0002 0x144c38c409f8bc6 0x6562ef87bc825b 0x1e8a116c5130eb9) (w 0x9c6247886b01ea 0xaee01185e31941 0x1b0c1d282a3035d 0xb662b387370de6)) (q (w 0x170e120800d1a09 0x6446168d6105d5 0x13ea2e4c38b02be 0x8d44c7862b0af6) (w 0x1faa27dc0230d0e 0x1bb627d86a5867a 0x1d762c6858b19e1 0x2b6409b8c510fd5)))) (q (q (q (w 0x18ac63c808f00ae 0x1d74175821702f2 0x15541aa80cd0b92 0x4de00083350aba) (w 0x1d741b083350dd9 0x4de09c813686ab 0xd522e4c3350d49 0x17221aac0010d0e)) (q (w 0xd541c481391a96 0x2b8209bc1370002 0x9f21aac8bf0a2a 0xd7434786830522) (w 0x1726343838b0fca 0x1a96008800d02f1 0xcd42ae8555067a 0x170a376c3891a96))) (q (q (w 0x1bb63768365067a 0x1a3c1ae84fb04f9 0x1a1c37644fb8d0e 0x13ec1c283891a96) (w 0x4e400081370b92 0x28cc1608cce826f 0x1bb62f180b689f7 0x1f2634783890019)) (q (w 0x359209bc32f026d 0x1f6e01187d18ab2 0x7fc3eb4137826e 0x1b6c188847100d2) (w 0x21b445084b101f6 0x1a60e087f911e2 0x3ec2f18d490f2d 0x1f9601181c112e2)))))) (q (q (q (q (q (w 0x111421d843d00f5 0x125c24c82470492 0x1afc4d789d9062a 0x12c404280fb172a) (w 0x226c458878510ca 0x8c0e087e5114a 0x2a1c2b3407b859e 0x251c39982498c92)) (q (w 0x29343f2c6ef0de2 0x20143bc84b110a7 0x7fc1c5807b0fe6 0x1a400081c10d0e) (w 0x15740118137059e 0x1bac1d2407b8aaa 0xaa418a88739392 0xb3c36d80fb0546))) (q (q (w 0xb0416387ea9137 0x226e44d8970915f 0x1f3c43284b106a9 0x2a7244dc89b1162) (w 0xe944b9864b055a 0x1cdc39886f3128e 0x1f0c25885150ace 0x1ec44d87f3100a)) (q (w 0x8c2aa81c100d2 0x1a616781370aba 0x1e5a03dc6f31499 0x12c434385e310a6) (w 0xe2c0118d3b10a7 0x8c0e081ff00b2 0x244e2aa8d269137 0x145405b49378046)))) (q (q (q (w 0x24943f088c51062 0x249c4cdc4b112cf 0xb942f285e313c7 0x28361ea808093eb) (w 0x8c0e089f5126d 0x4dc00080691136 0x3ec28a82d880d3 0x324c25888750fc2)) (q (w 0x157401185e3124e 0x8c2f189131156 0x409b81c10b92 0xc8459a42d980d2) (w 0xe2466f489b8656 0xcac67249f58d0e 0x185c30e830514b3 0x14540a18b1d0886))) (q (q (w 0x278c543c6870fc2 0x15742f285e31926 0x1f124f1c9f50046 0x12c44f147c58a2a) (w 0x17e41608a8693c7 0x178c2f28a3312ce 0x143431149678046 0x1a1c67886830c3e)) (q (w 0x324c2588966950f 0x15740e08d8513c6 0x24dc2e482170046 0x4dc2ae806905b2) (w 0x8c6b28a3b0002 0x1a3c13e40698ab2 0x2f1a09bc68706ba 0xe243594217921e))))) (q (q (q (q (w 0xe2466d42d98d0e 0x1424033827c8b93 0xd7c341857f05b2 0x14cc1c581670d02) (w 0x18ea2bfc68710aa 0xd7c3f582e505b2 0x275216cc6870eba 0x1a1c1e783d10a86)) (q (w 0x8d41c482d88d67 0x24bc28988ee90ab 0x1e7c289878c921f 0x1d2e343874a92cf) (w 0x5e24f1cc91100d 0x1a941b24a9d80ba 0x296a54fc6870b86 0xa143cf4ae18d86))) (q (q (w 0xa9c3c387910f06 0x178c2ef808508e2 0xdb407d80ba850b 0x221c436878d11e6) (w 0x242c464841a88e3 0xade44982b7125e 0x1b8c1a7836d1251 0x22440a8897f0d7a)) (q (w 0x106e01185e3059e 0x307c14b8b851a19 0x185c30e862d077a 0x1af450384ef0886) (w 0x106c448815112fe 0x106e01185e30d0e 0x3392316c3350fd5 0x110c30b861d0c5e)))) (q (q (q (w 0x25fc35e8a0709de 0x1a1c448862d02a2 0x352c20d80230bc6 0x24a220dc0ed067a) (w 0x17fc15b841b0a26 0x177c2aa84710c86 0xade01182850bc6 0x24cc0a882b91aed)) (q (w 0x11c444a879b10f2 0x218c35d87828573 0x5445aa897e8837 0x1aec43e441b8836) (w 0x111c20d89670a26 0x190c14282b70572 0xa16011855508e2 0xade2f180850f2d))) (q (q (w 0xadc0768b611a19 0x3b6519862b0046 0x343446384db16c1 0x14344ea8b630ba2) (w 0x1a1c3158a3301da 0xd4a076c0230bc6 0x3ec1688315054a 0x26bc076892510ea)) (q (w 0x25fc35e86bf0dc6 0x244c15b889102a2 0x3b642680230bc6 0x1bac1a8829f0745) (w 0xa7e35e891b0dc6 0xa7c15cc36b0fc1 0x11c62ae8c928837 0x18b648d86eb1499))))))) (q (q (q (q (q (q (w 0x289a35dc4b117f5 0xa7c0d6406980d2 0x1e466a887968f0f 0x178c1d286eb1236) (w 0xacc3cb479b8046 0x1a40e089130f36 0xd423cdc0230bc6 0x260443cc6e1054e)) (q (w 0xae41d1829f0dd6 0x8c2f1891302a2 0x244c0a8841a8573 0x7fc15c82a31a26) (w 0x1a40e085e30f36 0xac2034c0230aaa 0xa7c4bf82a3054e 0x28ea15cc36d02a2))) (q (q (w 0xa9c4c8406980d2 0x16142c086448f37 0x225623880228b0b 0xa7a034c1f300d2) (w 0xadc01148c986d6 0x8c0ea8a4c9267 0x246c5ca88dc9323 0x178c0ea89910dd6)) (q (w 0x24cc42b87970046 0x264619780230bc6 0x275646980fb10d9 0x144c362c6c50acd) (w 0x754011807b0e6e 0x8c2f186971252 0xe2c429892695c7 0x8c2f1855515c6)))) (q (q (q (w 0x26442f188dd03aa 0x8c2f187970046 0x215c1aa87e090a7 0x1f2c48d8a5a9323) (w 0x352452680fb0dd6 0x8c49b808503aa 0x1f6c011877b10a6 0xddc28a86c4926f)) (q (w 0x75403d87370bc6 0x1ee2aa86970046 0x234c3ea862d14b5 0x8c042832f00f6) (w 0x8c3bd855503aa 0xe9203dc853126e 0x27d42e1462d8de6 0x1672362c68706ba))) (q (q (w 0x34fa2cec3bd076e 0x250c35f82a1135e 0x214e0ea80fb172a 0x35ba49bc9cd1a7d) (w 0xb7c09b49cd8582 0x24de49b83a493eb 0xa8c1548ae383aa 0x214e01188530046)) (q (w 0x3e434582af0749 0x6b40d7814f0296 0x1cdc37986c3108a 0x52e0ea85130ace) (w 0x2116011885312e1 0x250c35f82a11361 0x21146b242a1835e 0x1dc05348458046))))) (q (q (q (q (w 0x250e197884490a7 0x8a40848d810639 0x1a1c0b1815f119a 0x296430a49b185ca) (w 0x26c41af8383070e 0x2da52cc68705ca 0x20b44608aef8962 0x2bba416c91f123a)) (q (w 0x1ce438483ad043a 0x24c4e68006843b 0x15544748a331176 0x24c1268034875b) (w 0x87401ac03d0212 0xd44de4109905a 0x42608485131242 0x57c1958321075a))) (q (q (w 0x178c2f2834702c6 0xeb63438c34843b 0x23c51989cd1a05 0xcac47683ad0212) (w 0xf4468341098aaa 0xd7c1b2845f070e 0xb8c06d80ff01a6 0x1a1c10e81090016)) (q (w 0x155452c85e30bca 0x4260b188b681a7 0x17e42d7874b0d91 0x4241d687730bf6) (w 0x34c46f88db006a 0x28ca069c5df0bca 0x1b14673810999ba 0x26c41958321150e)))) (q (q (q (w 0x12c41c5875d0d0e 0x24642bd8b32843b 0xd7c16c82e51466 0x1f44493821d075a) (w 0x17942f180d30716 0x29a069c5550d0e 0x8a10ec06d011e 0x5e2069c1d501a6)) (q (w 0xe8216cc003000a 0xa4c51989290cee 0x8c2f1868f06ce 0x117e0288926875b) (w 0x155463983ad062e 0x6940ea80230bc6 0x178c190832b1a06 0x3fc22f43ad8046))) (q (q (w 0x7540d283ad02f2 0x237401185e30aaa 0x1ec422894301a6 0xeb601185e300d2) (w 0x1a1c11d83890211 0x339c1c2868e8213 0xb9408443858d4a 0xcac19083850f92)) (q (w 0x4262aa81a502f2 0x42407f84fb1135 0x34c2aa83ad0d66 0x1a403d88451286) (w 0x343401a873a81ff 0x28a451940358bc6 0x1a1c3a5827906c2 0x1b240288cc48213)))))) (q (q (q (q (q (w 0x144084803480a3 0xc841ce82e3062e 0x75401181a50656 0x1ec422894301a6) (w 0x23b201ac0ff00d2 0x2a7a028c9271336 0xcac19088550fd6 0x34c07f80350d66)) (q (w 0x69403485551286 0x34ca01ac84500f6 0xa12034c0070022 0xae4474407b83aa) (w 0x34e0ea888d122e 0x3fe1608b011a19 0x33940068d1b0dd1 0x3fc19a80070022))) (q (q (w 0x1794069813101ff 0x1ec2aa80231466 0x241203dc035109a 0x4c407f85871a36) (w 0x17940ea80ed1466 0xcbc03d80350046 0x14b4071819a80f7 0x3841cb819c81a7)) (q (w 0x3b646481ac81c3 0x18b207fc2b91269 0x159c0a587370546 0x221c44b85130962) (w 0x2044440888b1132 0x3fc478410983aa 0xae42f840ff83aa 0x15540ea8d2702a2)))) (q (q (q (w 0x6a415841318962 0x217c226414b854e 0x1c4c6ab83eb07e2 0x251c0a581ad1072) (w 0x1bbc28d891b13be 0xdb461489f70dd6 0x239c41188b911e6 0x52e07c84b103aa)) (q (w 0x4c40a582b91251 0x155407f85e303aa 0x52e0ea87868263 0x349c4c0883d0d7d) (w 0xab415185fb0b4e 0x42407f84b10262 0x3fe2aa80231466 0x42634387e50749))) (q (q (w 0xe8c0a588790dd5 0x1c34220413183aa 0x11b41f585110df6 0xebc24b84990ace) (w 0x251c4ec872d0b0a 0x12c449f86bf1236 0x4c41b3810882f3 0x8c0ea891302a2)) (q (w 0x3fc4488d850962 0x213403d80230bc6 0x12c41244109806a 0xd9c4a3872d1a76) (w 0x26040a586bf1236 0x424151891302a2 0x1a1c2f180ff1122 0x1ec42681d50046))))) (q (q (q (q (w 0x251c5234035806a 0xd62ac803480f7 0xef400483b7049d 0xd601a8a3a81ff) (w 0x16e2084c2c719ed 0x35443c74131858e 0x15542ae87f88297 0xd601a88948353)) (q (w 0x9260f081e90eed 0x9e624084890279 0x1ba2142c2df06bd 0x1cd2158c00f0026) (w 0xb1e00680070022 0x3400380110e55 0xb442238608862f 0x24a428988ec870b))) (q (q (w 0xe761498cce872f 0x7ca1d6c5e51151 0x7243e74035806a 0x110613a880a875f) (w 0x205a226c29b0bed 0xa2c2e1445f82c6 0x14b61c98cdc89f7 0xd7c1b2837d0b85)) (q (w 0x5040d643658d0e 0x22443c888008b5f 0x17c615f8ce48b73 0x18b60e481d30eed) (w 0xb1415f87eb026d 0xeaa33bc2bf13ea 0x1fac466468f8416 0x1f9c51b88f08d4b)))) (q (q (q (w 0x1ace44b8927126a 0x3422362ccb5100d 0x1a1c65b83370fd6 0x18b453f87788df7) (w 0x1c260e48b0a8c5b 0x345a386c1c50fb1 0x191a389c393071e 0x210437d8cc519c6)) (q (w 0x169c2fc85cb0536 0x82c2fd833b158a 0xad4238464786ce 0x16e447642b58046) (w 0x1bee1c88d168b73 0xcc437d862d0569 0x1c4c323884d0676 0xd42ac855d0046))) (q (q (w 0x2140a881b0856b 0x1e3c47280fb04ea 0x23ec43788890ff6 0xd9c4268647056a) (w 0x15542ae80230e26 0x345a0d8c0350ab2 0xe9c0d842b58662 0x330a0d8ca33006a)) (q (w 0x2002323ccb7199e 0x12c42f188ed1322 0xcc40e082010c8e 0x1d7c2ae85550756) (w 0x191c15f82b48c8f 0xd40d8884d0046 0x345a37dca3b0ab2 0x8041d58713857e)))))))) (q (q (q (q (q (q (q (w 0x273c49247738662 0x7435e82d10dc6 0x3ec1b981c90e12 0x21d444889290fc2) (w 0x241c41888ed1002 0x1a1c3b985e3118a 0x1564426855d0aaa 0xd401186fb1476)) (q (w 0xd5200eca330362 0x177c39541b18392 0x8042b4874686ab 0x8c33b86468df7) (w 0x7401a83810eba 0x1f840e480508c8f 0x156446e88010c8e 0x1bec3af855d0aaa))) (q (q (w 0x8c2f185e5003a 0x8c2f188fb006a 0x15a468b46479466 0xd401183310402) (w 0xcec01a4677803a 0x249c25881b08df7 0x200447688750fc2 0x19dc37d85e311ba)) (q (w 0x8c2ae85550ab2 0xdf455046779466 0x1cae2ef88fc8df7 0x41988d290ad2) (w 0x74323867711aa 0xcdc01a80230ab2 0x14446e4001806a 0x1462f2801d8bc6)))) (q (q (q (w 0x601a83270001 0x1eb201ac1d31aed 0x1e8a323c1d5039e 0x1a9233bc1d503ce) (w 0x2092352c01119ca 0x1d1e008800d000e 0x73c3ba82bd0f49 0x7243d0477383a6)) (q (w 0x76c3e14787839e 0x23723c3c7870f46 0xc5a3c8c7bb01e2 0xafc6674317921a) (w 0xc945198d030f93 0x1f4602c85e3063e 0x1d1a3f2c2051541 0x3469a474791d2))) (q (q (w 0x20b615e8d409017 0x1a241ec5c31a31 0x7943bb48458f26 0xb1a42acd2b0f42) (w 0x20b242fc7a503b6 0x187c303482d8726 0x2fb43f2877890f3 0x11c46a8878a9103)) (q (w 0x1564364488d8ab2 0x144c2ac88e29137 0x223448d872d0ace 0x22de2ac8884911b) (w 0x223644d87e5111a 0x2b9c3d287e50ee9 0xe5a45dc1511aa2 0x246c39685670bc6))))) (q (q (q (q (w 0x2143c148c189ce 0x2f3c69887e5035e 0x123c23888c11176 0x22362af8001111a) (w 0x223445dc5591939 0xca418f855f0002 0x1f546a8804c911b 0x1ec4471881f116a)) (q (w 0x42ac8471116e 0x1b0c273855f147a 0x157c51e85670e6e 0x445d48b789ce) (w 0x2ba43e048bb8abe 0x25fc57382a70f42 0x2e9c3e642a79a5a 0x1a7c23882a70f56))) (q (q (w 0x159c45b87370d86 0x139c4468a3d1176 0x2236194855f0002 0x22ee3a387e50f19) (w 0xe433386250d31 0x251c356872d0c92 0x2140d786bf1236 0x22ec46980f104fe)) (q (w 0x22e4473874711e2 0x11c447988230f66 0x157c00085550ab2 0x18964468329063e) (w 0x157c64e8553187d 0x15542ac88d28ccf 0x1f5c07887088d33 0x6a42aa87b3110e)))) (q (q (q (w 0x434c87370d86 0x189403586998abe 0x157c000888d0cce 0x22043e1406b8652) (w 0x1dcc3d181db03ca 0xc7c03581c10756 0x243a035c55f0002 0x159c2aa8967087e)) (q (w 0x1ae192806a8c4b 0x199e3e084b311c5 0x1c2615e82c9062d 0x189435f82bf00f5) (w 0x3c43f28085035e 0x1d1c45d88f111a6 0x32742b38a3d0f66 0x35ea03dc55f0002))) (q (q (w 0x32742b3807b0a26 0xca42aa855908e2 0x1ee2af8001063e 0x226c66c8ce31579) (w 0x1a1c3d28ce5198a 0x6bc2f187908c4b 0xd7c17280508f23 0xa7405448818d0e)) (q (w 0x28cc5f984010bf2 0x1f9415e888105b2 0x1e4403f80850ef6 0x15542ac84710c4a) (w 0x1b0c4a3831f0652 0x403d87370e62 0x1ae192806b0abe 0x2fb40f282bd0ef1)))))) (q (q (q (q (q (w 0xc7c19287730f46 0x403581c10756 0x1a642b3406b8abe 0x157c3a38391147a) (w 0x3c4460893e80f7 0xe445cf87a5179e 0x2242200c55f193a 0x23042f1869f054e)) (q (w 0x2a4445b85670e6e 0x11c464e807b0802 0x157c00085550ab2 0x85c334869a80f7) (w 0x1e946728cc519b2 0x1ec1bf837d1082 0x4343831f0652 0x1ee03583670abe))) (q (q (w 0x32941c881cf0f49 0x403d8787071a 0x1e8a035c06b0abe 0x1dd203dc1d303ca) (w 0xa9e03d8779039e 0x1f8a035c32500d5 0x1f721bec7bd03b6 0x100642f87a503b6)) (q (w 0x392035c55d00d5 0x3960cc819f0912 0x1ae3e8806b00b1 0x1032238c39117ed) (w 0x1e5c0428a1d07aa 0x178c2bd8d0d081b 0x1f842388d028913 0x178c24482c908e3)))) (q (q (q (w 0xc7c28f8a330e22 0x1262244c5651926 0x159c39689df12f6 0x1b0c07881af00fe) (w 0x324c24485670e6e 0x1de45f28a208913 0x1e1c03d81cf194a 0x35e409184890382)) (q (w 0xe441c6874680f7 0x15961028be48913 0x27fa312c0291485 0xd40bc46698fd6) (w 0x24a447689271122 0x1ac03d85e30bbe 0x3c425981cf073e 0x1ac3be807b8652))) (q (q (w 0x2142e24699873e 0x14b611d852c8d37 0x1dce01b89db127d 0x1dee1cf806b0d11) (w 0x2740bc47918cb2 0x23b44938891081a 0x17a42f1857b1a1a 0x12cc0e7839f00d6)) (q (w 0x1ec519879101e2 0x2c3a03dc3290d32 0x5e603d839f00d6 0x1a6603d86610ef5) (w 0x23b449283970e31 0x73c0bc86990bc6 0x1ec4f880f10966 0x1c4203dc39f00d6))))) (q (q (q (q (w 0x1ea0bcc39f00d6 0x1ac3be407b864a 0x14ac2514699873e 0x59c2998c8d06be) (w 0x16642fd44a38cb6 0x2f7415f84e5094e 0x1dee24186188a57 0x2fc25b84b90895)) (q (w 0x1cb422084ef0ace 0x246c20a86e3140e 0x73c49f8aed0d7a 0x2c62220c1510a26) (w 0x108c2fc444b87c2 0xb2425bc98912be 0x1e4604784368973 0x2c52037c06f0151))) (q (q (w 0x129a3e8c6890c22 0x110446e47e5821a 0x234c47188d7110a 0x323c25c8a168883) (w 0x2d6c2d1860d1706 0x46c18c868907c2 0xe7c03580e90882 0x110603d85ff02f2)) (q (w 0x3432102c20510e1 0x8143ea44418882 0xd42b3878b009a 0x22143648c9d0a26) (w 0x234c471881f116a 0x1360e781230abe 0xf8425c8b190639 0xf8c58c460d8fa2)))) (q (q (q (w 0x13921f1c31d1586 0xf8c30884a518ee 0x183c3068c4517e6 0x1ac091855f0d12) (w 0xca40268441073e 0x13603d8179063e 0x11c57f83ff094d 0x5e4047806e82f3)) (q (w 0x134519406f93f2 0x5e603f8956809b 0x2143c681510f05 0x1321f1c1af0356) (w 0xe7c0358b0f064a 0x11061c88728809b 0x34342bd8b5b1ac9 0x183618c804d00f6))) (q (q (w 0x2c52307c1650a05 0x103c4af472981a2 0x207e2bd8b5a8fa3 0xafc40f8c450bf5) (w 0xfdc27283d10fd6 0xc7406884a9094a 0x116403740d19832 0xb242f18d03162a)) (q (w 0x1a2412686630896 0x1ac091831f01a2 0x3594686855f073e 0x1ec026860d0652) (w 0xf845b787e480df 0x1be0378a328c1b 0x2e0c6078d5b12bd 0xf845b7810d12c2))))))) (q (q (q (q (q (q (w 0x327a086c5bd0b1e 0x18322decc19049a 0xc94037460d8b1e 0x2d6c25c844a80df) (w 0x112e2258b5a8fcb 0x1f962f187e511b9 0x1ac344857b0cc2 0x1bc026807b073e)) (q (w 0x4342fe406f9a1a 0x18342fe481f8af6 0x1ac194881f0af6 0x1bc026807b073e) (w 0x136192806f0bba 0x33a2037c3e1094d 0x17f60068241000e 0x15ec34486590fc9))) (q (q (w 0x343434c839f00d6 0x1392026c07b009a 0x1ee25284a907ee 0x18f2026c04d1465) (w 0x324a34cca8319a2 0xcc4034404d809a 0xb32034c1d30f26 0x145c3f047e5852e)) (q (w 0x224449289270f2e 0x27a28bc5e31af2 0x17943dc404d809a 0x2c2c49f87d68f73) (w 0x136193804c903f 0x145a163c7dd058d 0x12cc46f4517993a 0x328446e485f8f7a)))) (q (q (q (w 0x1c560ac871490e3 0x22063d584b31109 0x22363d084b30fa9 0x1f8c495885b0f31) (w 0x25bc2ef892f1126 0x226e1648a3290b7 0x2f2245ac08d16b9 0x32e468548b7822a)) (q (w 0x1341cf806b03de 0x22ee0f787149173 0x22e408a81ef17c1 0x1341cf806b1176) (w 0x251c52386b29173 0x159c39b87310d3e 0x1a2432e8a3d1183 0x32741d488b910aa))) (q (q (w 0x1ac19383290abe 0x46451988c9873e 0x327446048d7809a 0x23062af8a3d10aa) (w 0x12a403d859b0ef5 0xb9c22d8c6d063a 0x1a2432e88c113f2 0x22e419483270abe)) (q (w 0xe7c03588d70752 0xc741738d0a8ef7 0x235c192877b04a2 0x25c60d477b9466) (w 0x23243bd804d1183 0x2b7a3bdca331a1a 0x1ac34488c90c22 0x454126831d073e))))) (q (q (q (q (w 0x3434519804d0ef6 0xafc22683aa8c23 0x192c2d38d17089b 0x1cc434f89470d66) (w 0x28f464e85670e6e 0x3140bf46b38abe 0x4640dc81bd00ba 0x1ac344865d0d66)) (q (w 0xca418f804d073e 0xc9c45c8855064a 0x27e2308ca330c22 0x309a359c05d018a) (w 0x3432128c00504a2 0x178c23846118c22 0xe6a238c2c90306 0x2f94238877b9932))) (q (q (w 0x7e4192831f0592 0x11c6519804d0c22 0x7bc28bc55f0a2d 0xc9c1948471009a) (w 0x22e62278b148c23 0x1ec29584591945 0x2d9c2bd80d11172 0x1844331811913f6)) (q (w 0x1ac2af8689196e 0xca4193831f073e 0x13423883a9064a 0x157c64e885a80f7) (w 0x14ae255806e81a3 0x1ec068811910b6 0x1340f7839f00d6 0x3434193832908e2)))) (q (q (q (w 0x2c9404b8d0a80f7 0x2652068ccb916ce 0x151c11146118722 0x21a41ea85a50632) (w 0x327406886c90e8e 0x85c1208cb916ce 0x3466728841198a 0x16f410bc1590371)) (q (w 0x1844068848f0232 0xca4193831f1972 0x11c428b40d1864a 0x6f218cc3270652) (w 0x145e08c81b90d66 0x145c2af80d10631 0x13403d847116ce 0xd522a3c39f00d6))) (q (q (w 0x151c42d8cb90e2a 0x157c5b38517193a 0xc9c026839f00d6 0x151e03d84710652) (w 0x18442f289051015 0x1341cf806b1972 0x151c03d8325063e 0x1a8c0de43198632)) (q (w 0x1772128c11904a2 0x1ec2a382510632 0xc94026839f00d6 0x254055407b88e2) (w 0x157c068839b0532 0x2f941cf806b08e2 0x1ec164804d03f2 0x32e45648d2281a3)))))) (q (q (q (q (q (w 0xb24068877b116e 0x13403d81f917ca 0x1682068c39f00d6 0x13403d81f9021e) (w 0x1c2218cc39f00d6 0x6ec02b80ab0bbe 0x22dc18c8355011a 0xc9403d80d103f2)) (q (w 0xe7c035804d063e 0xc741ac81be80f7 0x72068c24d0056 0x2c3c2c783290382) (w 0xe7c03586890cc2 0x7602681ef00f6 0x249c4928a411251 0x159c39889470bc6))) (q (q (w 0x28f400e81190a56 0x7bc0e086890cc2 0x1ec0268b0f0652 0x762af839f00d6) (w 0x28c218cc29d19a9 0x41c67f43598cbe 0x14ae0828d0088e3 0x1c22138c30d04e1)) (q (w 0x197c62645478586 0x1b2632e8bfc8d47 0x2b22296c75f0a59 0x155c45a470983da) (w 0x202e11d8c7a8ef7 0x18ea42dc23b19b9 0x7fc3a2463b8cb6 0x2ee0e880ba8e8b)))) (q (q (q (w 0x35a2434ca9318d1 0x8f460f48b58a9e 0x128e1c584a2916f 0x942306c5590c19) (w 0x156408642518ab6 0x22e62ad89a6821b 0x7f44c948c983ea 0x202e0f7880a91af)) (q (w 0x359a46dc65d15c9 0xb0445b48e9996e 0x1f160e487c4916f 0x342391c1e10e45) (w 0xc945cd40d18d0e 0x1ec00e85698ad2 0x3440b689f8803b 0x1ee08c8b4d0372))) (q (q (w 0x76519801d1a19 0x20f2068c2910b85 0x2804028483d8fd6 0x70400e839f00d6) (w 0x345a028c04d03de 0x28cc192831f1426 0x28ca028c01d00a2 0x14600e80510ebe)) (q (w 0x142482c28b04f9 0x741cf806b0efa 0xbb639482ec80a3 0x15f42538c3d0951) (w 0x2de418f82ed063a 0x3434344877d16a6 0x1ac2af8a3313e2 0x14408c801d073e))))) (q (q (q (q (w 0xbb6194804d03ea 0xeac14b80911721 0xc7c1c0863b169a 0x18ee19282508123) (w 0x24431d8b670d65 0x1df408c81b9037a 0x2d4c2c480108123 0x123c12886890b7a)) (q (w 0x6e40de805d063e 0x1df450983250232 0xbb4194809113e2 0x1ac026801d00a2) (w 0x13651c801d873e 0x10343dd405183fa 0x20042f1857b1a1a 0x12d404f40918bc6))) (q (q (w 0x83c69d8d650122 0x1440e0804d0422 0x1e7425a87748123 0x2874419870684a3) (w 0x12d407880850a32 0x237440088ed1122 0x1eec3f087971252 0x178c3888b0f124e)) (q (w 0x82404880510382 0x146026820f0422 0xca4028877d0121 0x2461dd861280a3) (w 0x1382176c7091051 0x2f82206c57316fa 0x14643e645bd822a 0x177c2a3463b910e)))) (q (q (q (w 0x1ca60e587768d67 0x1fa2419cb110f45 0x1f8a3f4c8070386 0x329a486c8030386) (w 0x1ca2487cd750a4a 0x1032394c8330386 0x2e656585730172 0x28cc1d5831f0e25)) (q (w 0x1eea389c051064a 0x340a489c8dd096a 0x15c447482930602 0x178c51c88c715a2) (w 0x743898a33064a 0xb8c113405180a2 0x245e02880228e27 0x221644284b11111))) (q (q (w 0x246649485e11241 0x18b43c7870d0ff5 0x1c3628985668c5b 0x23ae47585e111d9) (w 0x1f62486c90d0f79 0x98c086491d8386 0x43662d8b5b0c1a 0x98e22b865d0a01)) (q (w 0x14061b98141069d 0x2eb228bcb670a2d 0x183602e80051876 0x12a42cd898b0c31) (w 0x116c6138c6d05ce 0x6f402e860d193e 0x166e24781190372 0x1836430801d1205))))))))) (q (q (q (q (q (q (q (q (w 0x282a430c5e51a6d 0xf8457d492180fe 0x134011492b880a 0x112a4a1c1fd009b) (w 0x1464660444b8af6 0x134108844a92af 0x343c48b89439286 0x281c49584f092c3)) (q (w 0x15ec03d496f8d7a 0xe6a03dc5170d12 0x357c01285f9053a 0x112c012cbe50592) (w 0x1ec1928569064e 0x28cc48b8d0f12c2 0x2dbc25e870a80f7 0x33945ee8ad107c2))) (q (q (w 0x1ec308831f1a52 0x2584192858f003a 0x1ee48b8a331a1e 0xc3e2918525061d) (w 0x296a03dc07b0045 0x221c3e68783010a 0x2c5422186028897 0x28f451b86e50e4a)) (q (w 0x18343ec88fb11ca 0x4640fe81ef1112 0x52a28bc023003a 0x28dc372869d0972) (w 0x1fec3ec88fb11ca 0x8c00e88890c1a 0x353a0a5c5170382 0xdcc69685191256)))) (q (q (q (w 0x201c40087f904ea 0x25ba2b4c7f10f86 0x18ec3e6844b0286 0x1b4a225c899110e) (w 0xbe416a85cf0dfa 0x19c43378273083e 0xd440c7818d01ae 0x1eec1b985010a32)) (q (w 0x35e2f189290fc2 0x23cc4768a490fad 0x1b8c3b58d1101ae 0x112c68986bd0d6a) (w 0x844490856901af 0x17a4186814b041e 0x145c0e080230bfe 0x52c1048a388297))) (q (q (w 0xaa0a5c023003a 0x1743088c9f19ca 0x6f418f859b02ae 0x33e424781190372) (w 0x1e3c3168d50831b 0x28dc372869d0972 0x1fec3ec88fb11ca 0x8c00e88890c1a)) (q (w 0x15a439480d6831f 0x63c19380251242 0x33e42ff85e9061a 0x96388814b0046) (w 0x63401286111735 0x33e438880230296 0x245c03d8d0f161e 0x75c3bc40259466))))) (q (q (q (q (w 0x1ee39488330f86 0x225a06bc53d0ae1 0x1df44a1414b910a 0x94687802300a2) (w 0x9044e08c0c831b 0x63418f8a131a52 0xc94011801d00a2 0x1a245a985ad0b12)) (q (w 0x766878a33004a 0x9632386770fe5 0x1eaa028c1e50f09 0x13f20c6c87f03ce) (w 0x44c561418f83da 0x144c404427385c6 0xbe60b2886885ab 0x1c6218fcac11865))) (q (q (w 0x57c22f43258a2a 0x301c3f981c90f9e 0xf644e183d2864f 0x5a40ad8734883f) (w 0x117e02887ac8897 0x124a1d7c3af0fe5 0x13f621a840512f6 0x145e2f785ed172d)) (q (w 0xebc0f081d50f85 0x15a62998504875f 0x166e45481d50ffd 0x57c2f6c1d50c15) (w 0x205a2f7c3af064e 0x197c56645ed8bda 0x186432b898a8c1b 0x1784455463b8c3a)))) (q (q (q (w 0x2f3449f46779152 0x1b4e2f2888e8d6b 0xf1c1e78423155d 0xbf21e7ca1b0862) (w 0xdac1a842fd85fe 0x334067861c85ff 0x7a40f387748dcb 0x5b40f0844a8dfb)) (q (w 0x58c2f7416d864e 0x19642b44327875e 0x1f3c0ef87848897 0x75445342498492) (w 0x196406a45698ffa 0x17be13e8c1681ab 0x2a8a392c16f12b5 0x12820bac00b02ea))) (q (q (w 0xd12250c3bb076e 0x88c113831d020a 0x1a32394c233045e 0x16242694809812e) (w 0x8a45ad4485890a 0x20ce1f085b11512 0x2ac2434c4591371 0x5d2447c3b90816)) (q (w 0x9c436548a9881e 0x257c210898884e3 0x245e5588ad08d97 0x2f22490c1dd0ee9) (w 0x78c3bb492b822e 0x444638494383b2 0x248649087a092c3 0x29c056829500f9)))))) (q (q (q (q (q (w 0x25ee0f1801492df 0xf764e284a107b9 0x16ac2cf825f14e5 0x4c579425f9a36) (w 0x39a250c3bd0776 0x23b2073c13d0606 0x250c490421f843e 0xb401484a69243)) (q (w 0x7440e38776805b 0x26060a884ee9287 0x1fea4c5c93f0e42 0xa9e15387b51a4a) (w 0x22aa4c8c0691a51 0x1e5a4c9c8fb03aa 0x264c400499583d2 0x1eb40e187f29327))) (q (q (w 0x9d4011499b8f9e 0x26c60e687a0934f 0x1eea4dccb231141 0x22724e1c8ab03ce) (w 0x265447d49c5839a 0x27363178b60932b 0x1bf43da81e30f1d 0x5442b589808dfb)) (q (w 0x273e5628d288ad7 0x1cea4fac3331a51 0x71c4d849ff8e12 0x8e42c480329363) (w 0x270c47d4a298b0e 0x1f640e387fa9387 0x6aa1d7c3af1146 0x40409e49d393a6)))) (q (q (q (w 0xf1c3824a3181b6 0x1bf422f88a28e0b 0x28de0e2801488bf 0xa9a520c4c31381) (w 0x176c4494a4797ca 0x7643e14a499122 0x266e4cd89b10f46 0x9da4d8c4c70ae5)) (q (w 0x57c11242779a3a 0x89666b8c4b00c6 0x294e0ad855b14a5 0x57e0b1815f0451) (w 0x58e2a68ce10ae5 0x15ca52cc2010685 0x7743bc4a5b83f6 0x33943344a738f86))) (q (q (w 0x250e4a18a728cd3 0x1d964ab8a790ec9 0x255e1a78a790dcd 0x1fba048c3bd0121) (w 0x1a92138c86b04e2 0xa5c32a862f04ca 0x352c35b81450b6a 0x276e4ed849a8d6f)) (q (w 0x161c4e08ab50d6d 0x14d429c85271726 0x1ade32b862b0122 0x352c32a85b51381) (w 0x18ac04886b7098a 0x5dc54946b78cae 0x6ac49f8d2e82ef 0x1e2e6aa878a94e7))))) (q (q (q (q (w 0x2b8253cc06d0335 0x206421a872700fe 0x3042039c44300e6 0x154452d4819898a) (w 0x29fe2a48ac694b7 0x2ca2541c57b0b49 0x26c212dc14104b6 0x1dc10a4a878a9a)) (q (w 0x46c31f42158152 0x156421b411b8ab2 0xc005811c8c7f 0x11b405e86f69513) (w 0x11d405986f6817b 0x116622c8b1488db 0x2d8210ac2150159 0xa5c58044758c6a))) (q (q (w 0x156403746f7970a 0x49c05981aa80df 0xb2459d40b381d6 0x2a46474857081d7) (w 0x1bba549ccb10ae1 0x2cfc21a44dd89ba 0x2a8e0fa81b8953f 0x22823e3c7c71585)) (q (w 0x110c1ac4ac1806e 0x2b1e0e587ac9587 0x33cc31089e11579 0x5d633081749593) (w 0x228a561c61f1585 0x44440b406b80d6 0x178447c4acb822e 0xb440a087428bc3)))) (q (q (q (w 0x1c8639084f2959b 0x10d4054805b0631 0x295c5d48a1a8633 0x2b8660b8c2e95bf) (w 0x22fe0a18721117d 0x19e13e806702e9 0xd420bac5ab0b39 0xc52140c2870502)) (q (w 0x4c00a428785a2 0x19c13d4351801e 0x283c2bd85b280cf 0x18d445b427b8b6e) (w 0x25fa2d9c5d318a6 0x5f22dbc1510e42 0x3400385d101be 0x1bdc5c28ce50022))) (q (q (w 0x167413d858d0c6e 0x5f65b084750b56 0x196c09bc1370d11 0x9ee18082fb0476) (w 0x221a0bec17d1a1d 0x2ef223ac81f14e6 0x734573459d896a 0x1b0c1d089450c6b)) (q (w 0x207e0e686870de6 0x312a4a2c6871811 0x153c0004a0f8cbe 0x2ba601480ac95cb) (w 0x2576c1f7137d 0x135c5a14aef8aa2 0xa5c63c8ae095e7 0x13c2145c65b0516))))))) (q (q (q (q (q (q (w 0x80c54944f18a2a 0xab42d3894a9527 0x32524a5c5f90bea 0x33c2304ae1812a) (w 0x33ea27cc47b09f2 0x1c9e39386df01f6 0x10c257cc4210861 0x12bc3804aff8aaa)) (q (w 0x1d645834701895a 0x99427d4b078dd6 0x2ac45bf42658756 0x13c60a384f089f7) (w 0x299a548ca910ae5 0x96400b828305ea 0x4a41d280b3024e 0x10f44104259835e))) (q (q (w 0xfdc5e242f58876 0xe8221dc435086e 0x24e41d0425984b2 0x10ee21d8ad09273) (w 0x299e49485190fc1 0x20424c89d50ff1 0x153c26b8bfe93ab 0x153c48744d795a2)) (q (w 0x24940e389b2921f 0x24a440089270fc2 0x24962f188ed1156 0x1cc448865f0c39) (w 0x165c0e382b905c2 0x24a4400873b0022 0xb0458488ed1156 0x178c68684310212)))) (q (q (q (w 0x26fc49283771466 0x1d1448784d7055a 0x35d456884d915e6 0x8c04780930a9e) (w 0x135c2a78435012a 0x54444940739136 0x191c45142e191de 0x135e2f088fa86ef)) (q (w 0x1b8c3b585c10699 0x12644e88cfa89b3 0x17062ae8b1a8b2f 0x1f22f0c9db0355) (w 0x191e05680af00aa 0x9923a2c1ff1905 0xe2c1b081ef14c2 0x33454e489b82b6))) (q (q (w 0x24964ef8bb4921f 0x2e52105c20b015d 0xac24d9c0fb13b6 0x89c18d8d7d145a) (w 0x7341bb42b185c6 0x9601287b50ff6 0xf341bbc4110865 0xb945418d0e937f)) (q (w 0xac615880310636 0x23f218dcac1113d 0x15a447b485f90be 0x137e19784de93a3) (w 0x28ca3d3c7a710a1 0x1a1c4ce48518a5a 0x184c27a8b92933b 0x1eca27ac6871186))))) (q (q (q (q (w 0x15640d488d3097e 0x29842e141a98aaa 0x1bdc44944bf84c2 0x5d60ba88ca8b87) (w 0x12cc309c0f50931 0x28b60fc85a09187 0x1e2a00ec3290039 0x2702128c08504a2)) (q (w 0x2b444eb85710bce 0x153c02643299a3a 0x44c254401d803a 0x27ca026c3e108b6) (w 0x183414684bf19ca 0xc0413082e50cbe 0xa36172831d141e 0x2a1218ec099037d))) (q (q (w 0x34225fc3c9089e 0x1e4450b40d18b16 0x25ce4b980228f17 0x1f3c3f981c50f09) (w 0x155459e49439286 0x98e2a9826293af 0x2a6a4b0c55b12c1 0x154c43449f38cb6)) (q (w 0x13d64ce84f490d3 0x352139c00504e5 0x155439240d58a5e 0x63e0ab818e8e4b) (w 0x20224adc55d12b5 0x196c44d48098aaa 0x1b360f586cc9137 0x212a4cec0091afd)))) (q (q (q (w 0x157418e484b8aae 0xc7e002831e863b 0x892454c5551151 0x83403942258cbe) (w 0xca62a7832880e7 0x2c221e8c3d1097d 0x347455744bf9a3a 0x176452b83e8950b)) (q (w 0xc3e293830e87d3 0x107a2ecc5591065 0x71c12d441f876e 0xa2e149828a84b7) (w 0x1e2a128c1a504a1 0xecc05e478b8006 0xece24789d4817b 0x20ce04a855d0869))) (q (q (w 0x212a4cec00f1339 0x1984454484b8cc2 0xf462a983d09153 0x6b21eec55307b9) (w 0x24f604282b3127a 0x275619b8331000d 0x29462ab815d14a1 0x185a53eca7d092d)) (q (w 0xe041af89f309f2 0x2a7625886229537 0x27ca2c9c59307ad 0xac60d49f38c3e) (w 0xe3c134402b96be 0xe043ae883c84d3 0x39602a80e4907b 0x1ed20c6c18d1111)))))) (q (q (q (q (q (w 0x1faa48ec787123a 0x15c0d14aaf85fa 0x19f20bdc18102f6 0x1740c0467d988e) (w 0x2bce00082a69583 0x1902584c01d0689 0x81457944838906 0x358414d8b628c83)) (q (w 0x2c4609f8be295e7 0x288c3e683791131 0x5ee0bd819c9447 0x142a591cb07125d) (w 0xa9a592c507171a 0xdb43b64b298662 0x1cfe37a873e8edb 0x2a4a17cc40f05f1))) (q (q (w 0x12041844b3b9a3a 0x228c0ee878e8613 0x2a02124c2490fb2 0x200a240c3d912c6) (w 0x245a4b1c5f90bb6 0x194430c4307860e 0x18ec3438c6d05ce 0x116c02683b50c3a)) (q (w 0x1362ac8c6d05ce 0x20da173c2d10ec9 0x28dc39a461d888e 0x2400780130fea) (w 0x1d961d288aa8ca3 0x1f3251bc3030279 0x2702540c1431a5a 0x270259ec89d114e)))) (q (q (q (w 0x2cfe29e87dd0fa6 0x2a066888a81110d 0x1f82120c3370481 0x191a5a1c797038a) (w 0x2a32021c2c30086 0x18ac56c46478ba6 0x1f4c0e3889c95b3 0x2d5625a8b06968f)) (q (w 0x2d76125826d0b45 0x1f8e40181c70fc5 0x1a9a5b1c65b1405 0xec06c83d70dea) (w 0x49c094846f05e2 0x2ee435f80bf0d5a 0x4a201dc4b5035e 0xec35f801b0d5a))) (q (q (w 0x12d40778153035e 0x10dc03085d88037 0x335a01dcb6512be 0x180a030c299051e) (w 0x2fe22380371412 0xd7c1b082df04c9 0x2cc424b428f8cbe 0x19a2178c9df1392)) (q (w 0x358456c8d4b0602 0x195c29f863087af 0x17c667c85f088df 0x1fea301c1d90fb1) (w 0x11b2318c86f0e86 0x14dc559466987e6 0x2ace58d895a9413 0xa121ebcaf307ad))))) (q (q (q (q (w 0x2a4c563428586f6 0x2b1e453889d0f0a 0x1dd43c487931525 0x260c56381cd03a2) (w 0x1c9c4c04ac79286 0x176c4554727888e 0x1ac0114981915a 0x25b400e854f00d7)) (q (w 0x19da4b6c01d102e 0x7440b896d07ca 0x7042de802492db 0x81c6574b31803a) (w 0x8c00e805896cb 0x15ec16d8d0c96df 0x2dde0118555161e 0x1eea5bcc4790279))) (q (q (w 0x2e1646e88010c6a 0x343a242c4850869 0x2c3c5c6c57b05b6 0x16ec1fe8ad09723) (w 0x17e42ea84109727 0x260a2eac0031696 0x2e5e00e81c10b7a 0x2e3252fc02914bd)) (q (w 0x2fd2045c08b15a6 0x334c1c3835d120a 0xac41918007128a 0x157434380030116) (w 0x153c26f832d16ee 0xe1c0d1408b9722 0x118427c847f19a6 0xb940308ad3128a)))) (q (q (q (w 0x193c2bd8cfd06b2 0x1774126848d05b6 0x7404580010432 0x15745bb8003000a) (w 0x2c22002cb910a9e 0xf945ae8ab70bde 0x43438003003a 0x2e440118d0d0a9e)) (q (w 0x2012002c00500c3 0x24c447887bf19d6 0x277c583408b91c2 0x93619780608433) (w 0x8562ae854f0429 0x104410a80270865 0x22dc45783cd0baa 0xc004801d0bba))) (q (q (w 0x14126809316ee 0x1841968323000e 0xd7434385d4804f 0xb042fc82910536) (w 0xc8c00380270bba 0x14030832d16ee 0x12342d58a32800b 0x160308005004f)) (q (w 0x161c11e82db10c1 0xcb40118005047e 0x10845a5400580c2 0xb8431a87bc80c3) (w 0x155431242159006 0xa462aa8710849b 0x9e01180271a19 0xc84429832b000d)))))))) (q (q (q (q (q (q (q (w 0xf42de83af13a2 0x740e08b970126 0xb8623f8b788563 0xa32158c2b11661) (w 0x2bac46680cf0196 0x71c3ee432185ca 0xf962a68c808657 0xebc4cd848d898e)) (q (w 0x229c19587fc89bf 0x7464083ae8657 0x10a409d80ae89f3 0x1cc0e084f91606) (w 0x266c1d789430026 0x266c6ba801d0656 0x2be00e8943075e 0x4ee4b681c70e69))) (q (q (w 0x24c01e80730159 0x1c465344298012 0x3c04780730156 0x70405784290276) (w 0xcac4a1899b075e 0x176c3f04071803a 0x43c08a8734815f 0x56404681b68277)) (q (w 0x13e62ac877c8853 0x2a8a2c3c9ad1845 0x79400a45d5820e 0x11c6088811708e2) (w 0x17be2fe8ce5171d 0x4961f0812516b5 0x2c52312c0ef127d 0x25c114845b0222)))) (q (q (q (w 0x42327cc1b0132 0x13b2388c38d0722 0x156c62447bf8966 0x6fc0f78ba290a7) (w 0x6fe2ad8117037a 0x8b2457c1ef10a5 0x90c5ad422d8976 0xc1e1038306916f)) (q (w 0x6e242ecd3910b9 0x14b409b48cd8aba 0xc0e18181988a5b 0x16a2498c37f0ac9) (w 0x91c1f685930e7e 0xe44618313045a 0x1b7c35884b101ea 0x1a8439689df0e6e))) (q (q (w 0x2640df40398a26 0x267c55d8570848f 0x152c6b543ed8a96 0x164e03988e88a97) (w 0x153c1068d7515a2 0x14044dd85ae841b 0x12d625a86128a03 0xbd221dc54f0875)) (q (w 0x146e1b689f70a36 0x211a309c20f194d 0x3940dd473f803a 0x211e63f87ba81cb) (w 0x14645868147105d 0xf8401d451986da 0x1ef42ed87ba905f 0x327c2d882728f7b))))) (q (q (q (q (w 0xca22d8c48f005a 0x196c02f48c38f5e 0x2b8202fc15b0716 0x2172474c3d307b2) (w 0xccc3d249459642 0x21423d2c339040a 0x18ac52548518cb6 0x25b632d801d131e)) (q (w 0x741d5828b14c9 0x27c2145c23b0702 0x1a224c7cb630002 0x2a20d9cacf0366) (w 0x1c1416c890f008e 0x84c63c829d0752 0xd0c6b081b30322 0x2d8c56782350476))) (q (q (w 0x263c4b6835d0516 0x741c0865b10a2 0x2a427b8a008153 0x8d411d83431ac2) (w 0x21444c7896d159e 0x2a600e83810cb6 0x18dc05483391079 0x1d7c1c080a91532)) (q (w 0x742f541918cb6 0xa2e16781368367 0xe0400e827b14c9 0x2a6a1aec19105b3) (w 0xb7e32d863305be 0xea65b5872504f9 0x9b413dc27b1079 0x160c3ca44f797e6)))) (q (q (q (w 0x17ae2ee80a909ee 0x6e042801b1439 0x60c2f287ff123e 0x7042f5809d0426) (w 0x64464e835d0046 0x2e1a1aec84d16c6 0x14344f945eb8cb6 0x1ee42f5835c8c67)) (q (w 0x2daa0d9c1b30046 0x2174192886d00ce 0x226c2ae87cb0efa 0x325c05483810eba) (w 0xd760c8801d109a 0x143467c8aaf026d 0x1cb421f856710ee 0x1fbc56e81af1236))) (q (q (w 0x196c3c081e506ba 0x6cc05483810eba 0x743d4884d192e 0x13dc42c435d8322) (w 0xd7600e80a906ba 0x741ae8b6310dd 0x10fe2ae8a2c86bb 0x7f443785150dd9)) (q (w 0x10fc3c081d705b2 0x21b43e5877d10ba 0x9c41d4889b0aba 0xe043ae835d01d2) (w 0x20340d9858f0152 0x21340c88c9710ce 0xb6600e87a91086 0x168a1aeccf91079)))))) (q (q (q (q (q (w 0x1b7438d849907aa 0x196c09b82cf0622 0x9ec1c0826104da 0x8440fc8c9d04e2) (w 0x740c880a9109a 0x128a13dc2d90366 0x18cc38c43a98afe 0xadc2e244a38c3a)) (q (w 0xadc00d878c856f 0x1e7434d88f08037 0x2144a8401b8036 0x6c3d98775006e) (w 0x8c0c183a90fda 0x6cc2c7884d0426 0x327413d81c105b2 0x1f5a00dc85d0322))) (q (q (w 0x349a109c7e70946 0x84c192884f064a 0x84e1c0875d1136 0x84c3d083250f65) (w 0x84e1c0875d1136 0x1c7436f828b0621 0x196c426821311fe 0x70416c80a90702)) (q (w 0x6c42e8191193a 0x155c033421385be 0xb7c00d821316d6 0x2a41ae80a90702) (w 0x3d4423401b8366 0xb64426801b00cf 0x149c2a78ade8037 0x196c501801a8153)))) (q (q (q (w 0x3d447f401b9466 0x18c48241b38f6a 0xeac5328c1714c2 0x196c00e81910036) (w 0x1aaa00dc98f0702 0x197c42e40639392 0x84e07788468323 0x17ea13dcb0f10b9)) (q (w 0x16ac12f83330be2 0xb662a78a908517 0x5040e28af50b5d 0xee457d42df810a) (w 0x2964509435d876e 0x1d7c00e823b046a 0x16ec1fc83ce8753 0x13de32d852c8947))) (q (q (w 0x20aa296c77d10b9 0x354a2abc54f0a4e 0x21722bfc8d702fe 0x111c45f45bb9332) (w 0x2a629c80a88bd7 0xcac51a820d1159 0x22741d7899b1286 0x1bdc4e685ee8c67)) (q (w 0x71c05787e28c6f 0xeba057ca211302 0x164c640465f8a9e 0x1fb45a3865f1aea) (w 0xebc057899b0656 0xcf431b40af9286 0x12c425988b10f5a 0x228443281b10956))))) (q (q (q (q (w 0x178c2aa88ad0e7e 0x1fcc45585db0cee 0x228c44f88a70f9e 0x92195c54f0ab2) (w 0x73c654433d8aba 0x1e1c15386410f4a 0x1a45f645938abe 0x1de40e6877480d3)) (q (w 0x78c0e887a28cbf 0x2b0c55e465f8cbe 0x207c38e87630b3a 0x183a2cec85d05ca) (w 0x14c620785550a62 0x217222bc45710b9 0x18bc42e460f8cba 0x185e30b885c8c5f))) (q (q (w 0x217230dc61b10b9 0x17fc31e46198c32 0x15ee2ff857a8c7b 0x1192175c5ff05d5) (w 0x195c42e44658bfe 0x18ae315885c8caf 0x2172228c45110b9 0x17fc231445588aa)) (q (w 0x119e2ff846688c7 0x217222ec45d10b9 0x17fc331445b88b6 0xb96172885c8cbb) (w 0x2172331caa710b9 0x17fc5ea469b9626 0x1d765c4885c8ddb 0x21723bac5ff16cd)))) (q (q (q (w 0xefc42e47799816 0xba6174885c877f 0x2faa3bec5ff1831 0x185442e47818bfe) (w 0x1e5665f885c8c2b 0x338a3cec5ff10b5 0x31e442e47a18bfe 0xf161e2885c8f4b)) (q (w 0x21721acc35910b9 0x1b2442e46a38d46 0x1ea646d885c8d93 0x21723dccd3d10b9) (w 0x2d1442e47cb9ac2 0x1ffe2ff8c028fc7 0x1a62086c5ff0219 0x18ec42e46998bfe))) (q (q (w 0x3562ff80d48c77 0x2172406c5ff1151 0x98c42e46e58dca 0x896112885c84c7) (w 0x21721eec3dd10b9 0x258442e44a18942 0x1836306885c903f 0x2172352c6a510b9)) (q (w 0x1adc42e40918122 0x20f6507885c8d6f 0x217227ac4f510b9 0x17fc592428d851a) (w 0x213e579885c9087 0x2172134c26910b9 0x2b6442e428f851e 0x136026885c90a3))))))) (q (q (q (q (q (q (w 0x217227cc4f910b9 0xa1442e446f88de 0x193e327885c850b 0x2172045c5ff0115) (w 0xc8442e43d787ae 0x216e65d885c8643 0x2a0a148c29110b9 0x17fc0d948678bfe)) (q (w 0x13de2ff84f68367 0x21722ffc63710b9 0x16242cf432b8656 0x1422cfc7eb19ca) (w 0x55c124405183ce 0x7040de81b9012a 0x2a9423246378aba 0x21762ad8c588fd7))) (q (q (w 0x174431c480f901e 0x18e611f86830d02 0x67a06ec0dd0341 0x84a0c0c0c30302) (w 0x79c42348a7841e 0xbb649582ec9153 0x235e3f081c91001 0x173657384470b99)) (q (w 0x301226ac4d50d09 0xa3a0b1c20902c6 0x2a451d428f86fe 0x252c45548db8b1a) (w 0x2efc12485e3124e 0xb0415f8a8d0046 0x18ac2c6861f0bf2 0x17d22c6c8db0abe)))) (q (q (q (w 0x2a7451d47b98f72 0x19fc30f88ff9b0a 0xb0415f82930492 0x14cc28686590ba6) (w 0x174c42685f90a4e 0x174c11e89690f72 0x15644f882e88f73 0x1ee400983bd061a)) (q (w 0x186c1c48c24920b 0x4c1dd83bd189e 0x212c0578a9c8713 0xe2430f84a10036) (w 0x233c45e8905109a 0x149c3dc83bb0772 0x1964186850d0a66 0x186e2e9865917a2))) (q (q (w 0x2441498c8709a1 0x213c31587a50a5e 0x19642e9823d0c36 0x4c0ba899c8123) (w 0x5144b444d18bd2 0x14be2e9823d09a2 0xa4c2fb864d02f9 0x14bc2e986830cfa)) (q (w 0xe743ce452f8cb2 0x24432c852f073b 0xc3411d83408123 0x196c2e44341846a) (w 0x70450983408a5f 0x8c5468d0c8b93 0x186e63182488bef 0x2cfc00481dd06a1))))) (q (q (q (q (w 0xd4629c83d3167a 0x22743e981d90f5d 0x7044d180830c9b 0x1d7c30d40838ebe) (w 0x310230dc5d30b92 0x16ce2e985b30b6a 0x13442d98c7f1329 0x2efa268c5c90c36)) (q (w 0x13440f945b3828a 0x20a268c5c90ebe 0x1724268854f01ae 0x1352041c23d0382) (w 0x35e1cc817d0ba6 0x35c37b8d210b65 0x2f6a06bc5d3047a 0xea41a044d197de))) (q (q (w 0x6c43f840d781ae 0x1f344438889110a 0xdac6b14341909a 0x22ac44881471036) (w 0x31fc1d4c8ed0fc2 0x1f2406b80830122 0xe7226ac6570cb6 0xe7626a8d0f1ae6)) (q (w 0x1c143d2858d1509 0x121c2a183c3073a 0xa4c34180910cfe 0x35c26a85d3199e) (w 0xa4e35b884e81af 0x8f432384a11381 0x35c1ce830d1a1e 0x13545e884d5068e)))) (q (q (q (w 0x187c02543c38ba6 0x14bc34d889710fe 0x12e14985d30a9e 0x8f4149c5f71381) (w 0x35c1e1804b0ba6 0x121e04187c9073a 0x4c1c488db1afd 0x12c2438009001e)) (q (w 0xc3406b855f0786 0xe7426a87c90106 0x231c46d8d1e8097 0x1a0c004800f0026) (w 0x135402583670cfe 0x8f4149855f0ba6 0x174c02583670d06 0x23fc42640d789aa))) (q (q (w 0x8c686850d0d96 0x19fc3d2861f01ae 0xe7402583670d06 0x174c048808309aa) (w 0x20e59489828097 0x22f2048c38f17c9 0x35e004800f0bda 0x13445f78145079d)) (q (w 0x8fc06b8145977e 0x15ec33a86590d0e 0x19e45f283af0cae 0x51206bc0830382) (w 0x2f941d780d70026 0x19d433c80830af6 0x70434386570cb2 0x42f340d7847e)))))) (q (q (w 0x128c05085fa828b 0x31c0cc8001086a 0xcd40a28a3713da 0x174c33d84110022) (w 0x10406d85330016 0x4c5df81310a82 0x4406b8d708143 0x4c405085f90582)) (q (w 0x260c4e88bbf0382 0x42050c0250026 0x27a2063c331066e 0xa9c063858916a6) (w 0xe5442b85c917ce 0x704050801d0ebe 0x143 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15034212505),(2,117660295028871),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,139102583791803),(14,1581239),(17,46),(18,1008911880251703329),(19,16711606407),(21,127008761372854),(22,999917878961627271),(23,116009685147786),(25,1044962122311057576),(26,309514329630174494103362068497),(27,12618090910408166268950),(28,1393961290185014667518567250128259823287083025),(29,8523395679932774924482),(31,65289410570967669760229511),(33,4300375974150206034262998354460817),(34,896308694488260742),(37,139104395567159),(38,118209782112370),(40,864770299802165273),(41,703177750375228977241928114187),(44,12885426223),(47,76472749318795165126877341),(48,122060623421575),(49,2547993),(51,83568722632727),(52,3914950763908924189811467533164577),(53,1008928924963889216),(55,127008090284182),(56,8191178614330737565727),(57,8412728714192221315217),(61,711654513233231905),(64,12618090910408166268998),(65,1008905832937685025),(69,6937198168602709920719459677266008),(72,9335137974922249502865),(79,10200932376),(80,626470505924170927918216798241),(84,1139537714620408029),(87,105563720744993),(88,1013430876934185105),(89,86448526675461624815624211),(91,156547503123621811077211596800598703620128),(92,74961702850859156536295576),(93,2398346971400487747601),(94,2028471242300489109506482273075206),(95,284754017687192385712879280150),(96,4503239689706928515274841466798220),(97,8117414157133615882380),(98,127008022683795),(99,1026926829456531603),(104,130304208887976),(105,66196547657538609962229900),(106,9335169526510470668403),(110,66497856869814173953056908),(111,136904701657289),(112,76472675473257231524511897),(114,36889890421743679029413597390425964683),(115,534854175943384603354314457224),(117,596745435509996935711961497740),(118,160950038497076826678363373582),(121,2072795),(127,15503745206),(132,132506654679185),(134,9150666051479267893363),(141,118761685704839),(146,8523413697629819158705),(150,309519770017737215563647942678),(155,1126003273486450860),(157,6752224489090489335836),(164,117570471193471488694116358),(165,9150593984536695742522),(169,2029367045683685826574),(170,1825580289944514897476308764278790),(175,1022419930287661190),(177,68917073752784360053416093),(182,58035339139943329654644769),(186,136904701403248),(187,75566055066678583721443484),(188,1589849285690908694),(189,4462669911486872350414054800654482),(190,139104932995288),(192,4462669911486872350414054800588938),(194,1540340479873966102),(196,16107405340),(198,8265006138415116664865),(199,8191178614880561422481),(200,16845856882),(202,131951596265496),(212,10552541996447690915854),(216,29319808829440772280672285),(217,56829040619362911808916063675453464631),(223,65894390138245978464043143),(249,1572928),(258,106114483200145),(261,7121235930108675588232),(262,8892357587951122849937),(265,83566574952471),(266,5801363423756554793225886947270721),(267,8191075032089131925643),(268,12655551868601308291104),(270,720662261773983880),(271,16107913306),(272,194620672491619),(273,873790146729820294),(274,58639839069354975934070898),(275,873796743799586950),(276,124804368777350),(278,37783396443450693088706585),(279,873791246241448070),(280,873793445264703622),(281,873797843311214726),(288,878308042290331801),(290,1396146124410445865),(291,8043748796172604792967),(292,1008911880117420065),(294,127008291086471),(295,1040455772025569414),(296,614082942625356764696279244815),(300,29233222134314316329596799642261265991261227237386),(301,19647221500728248306376718),(303,1121528813870399670),(305,990912328974811250),(306,8412584595705812050080),(308,9335178522163108290674),(311,72845935015996678770720913),(312,963870386419859479),(313,1035946124346056851),(315,1135044011470151901),(316,8154420235271450837128),(317,14899699826),(318,11544125578),(320,1414190210337841178),(322,9224241334399343476850),(323,11437499272096353927190),(324,282270278373146871828672757766),(325,1121528813870129334),(326,842273745968218226),(327,68915893003507416631033970),(328,1794162),(335,86742825904327641916506138),(336,19647073922272608892665870),(339,1008893188151312417),(343,117269494144196338226946082),(344,123157584338977),(346,869289297358037039),(347,2920951736641185593540425841631257),(348,37782289463144991374442527),(349,123155503587415),(355,810742502202245148),(362,37783396411922195417628697),(363,11289920815357093109778),(364,1085491218274975904),(365,127008761110663),(366,108862389870731),(367,18136064221712409658892305),(368,7859263322892843270280),(370,102816619585650),(371,37783396492986988307603485),(372,68312389450507019835555954),(373,819754100241612915),(374,4543809461581083362354806909968480),(376,124825907931286051821641750),(378,14315123814493300736017),(379,517249969341432039186687935647780430217282),(380,75566276441131462197223563),(382,1139548159443640499),(383,11584848044703789326362),(385,6936791011218813042828),(387,68917073752784360053121169),(388,72846340947973834647601346),(389,284754017687187866719820660761),(391,72846304054487886520344770),(395,1080962878159519856),(396,71637045959254811698380936),(397,846816881224440323224990384150),(398,87421510402183),(399,1035930730914562195),(400,75566202636138019198263410),(402,284755528844466903997535723542),(403,58035339135439730027274273),(404,1139543211976966304),(405,8228112634874803667008),(414,1008928924963635233),(416,4543799557759496850596632258363447),(424,5132014198392018519740564326449185),(426,1080944184179867695),(428,1098993770350174322),(430,1843395),(434,564568062649862405480688976026),(439,14631493833),(443,981896882241519754),(446,8855139800492855271457),(450,111829881506892948957519927),(459,1135026959979126877),(461,1135011022429847708),(468,539799892430658722247259643936),(470,126456722620463),(471,1008911880251736097),(472,32039338462675541940060166),(473,846816880043695580120248672326),(474,1884387),(479,8191345281052122964082),(480,14794739153262386675778),(482,1135044561695432818),(488,9335038907827223019674),(491,1139547609688113266),(494,571997215002210520882378014834),(497,708167595791243854139286085654),(498,123709555400737),(499,8523395679932774531207),(500,1035949974448832651),(502,8412728727937257570457),(512,54408008319310178454085665),(513,972888033719558280),(515,1121530463137759433),(516,1486246156249423882),(518,74961702850856956573515928),(520,119860459298954),(521,209465086214232),(525,710624734567775758370862268442),(526,9224385467731911786650),(527,76472970792329436978536602),(532,67101286662874168734916747),(540,37783174906860529969790998),(541,1026944424930967694),(543,106113543618705),(544,8412584596254762442891),(549,9335052420824926757018),(550,1085495066498539680),(552,118211795902578),(553,999917329071677587),(554,120410819158130),(555,120410953375858),(556,1040451924875460755),(557,118211661160562),(558,120410684416114),(559,1008911879848984609),(560,981902380739747986),(561,963886882650996851),(562,981901281160478835),(563,981902380672106611),(565,14020088509750865256508),(566,16617236399593237087901235419493253126),(567,1139527816330846322),(568,64985629549024475609833505),(570,86446239720617418101612566),(576,122060220735627),(577,1135043461982658740),(578,76171477306276166877380750),(580,8043649714780571410522),(581,132504104575136),(582,123709487783969),(585,27506309415048039130251290),(602,12618117929805699014681),(603,1085494518420791472),(604,8892371094903123878033),(607,138554640236765),(608,132505715417264),(612,37783396492985339442855968),(615,139103322202328),(617,138554640236747),(619,15436873824),(620,126035128903319903525101618),(621,9187505488733100589209),(622,1445787987375759448),(623,968379483605401633),(625,9261233907786281304210),(630,29319845736440270149992480),(632,12765583798203610259485),(634,1099002568859426930),(635,76473450290566918030377075),(636,16980303986),(637,8412728728488423030978),(638,67100622273804803150331930),(639,132506721984685),(640,37781108803955435071840270),(651,544997683224911904),(652,596724881225056973188738842653),(653,528139004677211781937263213393462801203217),(656,2515266406971510306941989988876316),(661,824246153117777944),(662,16980361330),(664,68916852337804033672847499),(667,8412728729037172129949),(674,1135030266232520860),(675,869293696008462448),(676,76170628670473784838586524),(677,9187505493132153733280),(683,1139548159779496131),(690,1085473625686122641),(692,1031429878388105249),(693,27808651527886044909617183),(700,1621353595046060072),(701,1859699),(702,136355079839911),(703,557138911256871090398849777802),(705,103),(706,206716307021912),(707,1589839392301080608),(713,75263860388149140287922209),(715,34759864332729216101965846),(717,8486367051903113371681),(718,4523440386501836109656362401914905),(719,8523206508404574322854),(720,999887088878010513),(724,13282160193960348811304),(727,10551803340134145040398),(728,549710667369910257471452209290),(731,27506087995559712257204238),(732,708167595791306957865349406752),(733,9335178538107167719538),(734,100616052662407),(736,10671579275),(737,9187518982487471423546),(738,284753715345052483775252078606),(740,9335169526507382431777),(742,299616249482075199291347124249),(743,13429734148749316948012),(746,8191322748760469225625),(747,131957301805228),(748,8523368657783845109894),(750,1966310),(752,26297162157915841098891286),(755,122060422193353),(757,284753715308100461477128036381),(758,58034269170230913495998497),(759,75264524642111064458494120),(760,8892371099849449701553),(766,1026919682631073959),(767,75264524642111066874380402),(769,8264843959344669401113),(771,13651113095329869389874),(773,711649014735487006),(774,842273747041992818),(775,16846119026),(776,1085473624679514269),(777,68917073752778312739463321),(778,76171551124775457265172594),(779,1126034061355532402),(780,1099002567986659442),(782,36574286205931623916429337),(785,4464634536726975152160),(786,86441553675610017862246425),(787,13724918087124272185396),(788,2515308503280075497729613917339700),(789,139104933027954),(790,1008893188419747873),(791,136905640812658),(792,554652149554246349470814175258),(793,864778000343236641),(794,10551929459065653248025),(795,8265006123571576201249),(796,626473226634449878832584818869),(797,9150602993386829267058),(798,1117027411990839411),(799,14430027918),(800,67708074015565954686361633),(806,878307490923741217),(807,1040456322922045554),(808,878288799226003489),(811,16980598898),(814,1135045109437907059),(815,711652313672458273),(817,986406529451376754),(819,9298122867041077305433),(820,16617236399591422518548664261655207942),(827,15436611648),(837,14351864145614343323654),(838,122060488687755),(839,869298093987930257),(840,262474119626695491017844785186),(841,2312442300355490579888528234397714),(842,401447),(843,1785946),(844,74962440720620453369135219),(846,3514655),(847,3547451),(848,12987052816778924843040),(849,1121511768487010418),(850,619038936458152456737732755570),(854,3449113),(855,3514649),(856,3547417),(857,869293696008462383),(858,4888360323475868950154013273481238),(860,3547421),(861,36573585126071831024336928),(864,2810177),(865,3547423),(866,9298167906338033598497),(867,104576695600647841765384221),(868,14698602610),(869,127008425853143),(870,999886538988003475),(871,3383599),(872,3186995),(873,126456319918127),(874,9298276025712023183453),(875,1013428126947156118),(877,3209981194294905790478),(879,3547447),(880,3383611),(881,3416379),(882,1126024162059640946),(883,14020088512500852293692),(884,1035908187906162790),(886,67103426741923787801411699),(889,3547457),(890,3187015),(891,136905372786861),(892,127008492830921),(893,869297544030847121),(894,1008889889078911009),(895,14942313105852063088706),(896,123314123386405015691821122),(897,3318091),(899,27808651491856696255627278),(900,999886538987937931),(901,8412728724089369837728),(902,12987070831177367224352),(903,972895731106177177),(904,8412584596254762442899),(905,7158178974346951868550),(906,999887088878067851),(908,284755528881373903497283764246),(909,3514711),(911,3383643),(912,1292583126337929242),(913,563003285641371677),(914,120407194779787),(915,34760011924705550136696863),(916,614076899472173896322188918918),(917,131956428505135),(921,3514721),(922,702641815480746012),(924,1116972981198831736),(925,80273610948714),(927,12281446446),(929,3209981194294905790490),(930,65289410557456870878118033),(931,981883686357368922),(933,1067475719784079514),(934,3579060201952221806617),(935,3383667),(936,3416435),(937,3039579),(939,123708817064096),(942,9187564043225643262066),(943,139104932995265),(946,1441257440988758048),(947,14020088505352482938909),(948,87971601784967),(949,3416445),(950,37782916774043986778521632),(953,284753715345052498618726211606),(954,8523233532200489115763),(956,6369280797389296321101713841291323),(957,986376289995858059),(958,6863013045421294633075),(959,1179664),(960,121510196109427),(963,711654513232846881),(965,122059079532683),(968,122059079426187),(970,14698143858),(973,160950341171325654495018565647),(976,76171477031524700146016371),(978,1139547610761625714),(979,1008892088638881825),(980,8412701704137785655410),(990,16107372568),(991,240188176272914189469111025689),(994,3579078226246335963158),(995,1035928531555762319),(996,139104395731117),(997,1139547609687883890),(1000,127008291610763),(1005,1826902),(1009,8458383828544200429253820173221914),(1010,1080994214576455824),(1012,9297870667660967288857),(1013,8302034752147503071347),(1014,1294366),(1023,9224385467181820387443),(1028,14698143883),(1029,7121258451406152687760),(1030,986405978688807027),(1031,7932816104309470052406),(1033,837749804301860922),(1035,864771402066083904),(1036,136904298913952),(1037,1441187618846146589),(1038,1126002723126460554),(1039,972895727683526770),(1040,14315123807345938333762),(1042,981864992377716826),(1044,1008886590141939808),(1045,1126021967399051459),(1046,1139516820207952017),(1047,1040453574210543810),(1049,13557293201),(1051,4464634531228745654297),(1052,123615100291544634567647238),(1054,846779546565034098),(1056,1135006073687965820),(1057,619037123106316535034809565299),(1058,810742502202146832),(1059,1245208),(1060,1441187618846318624),(1062,1753174),(1063,1139547609687761010),(1064,1139547609419292786),(1065,968361891486474387),(1066,702645114417979425),(1067,1490998),(1068,16107618358),(1069,824250001945419890),(1070,7932924197847889428614),(1071,8855446079355061403737),(1072,1035926881885814831),(1075,127006881923187),(1076,990912328974688403),(1077,963870386016215063),(1080,1008923974476578905),(1081,170978420588576),(1084,13651694059681800183858),(1088,7896044216647773003834),(1094,7895909108658951888924),(1095,8412728727938801524939),(1098,1826846),(1101,9335079428127496331421),(1107,8301904116411758010391),(1108,83569393803297),(1111,968380033428332691),(1114,75264044999739702894657693),(1115,127008761372711),(1116,968361891486441614),(1117,999905230819926155),(1119,225331384312115152915699851293),(1120,127008022716555),(1121,9335137992513026195480),(1124,968380033428299918),(1126,87971601793174),(1131,711654510145839137),(1132,14698496142),(1140,68916704772860842274447505),(1141,15436824666),(1158,8855148809893817745441),(1161,963853891262038105),(1163,8412728725738905682080),(1164,16913318012),(1165,3383583),(1166,8264852999535111446559),(1168,702645114417717281),(1170,15237447501882203758617),(1173,8191322730618527293575),(1176,1085473625619013777),(1177,9663930383),(1179,26296534901072137126412319),(1180,2398346963154150572054),(1181,999901932352168075),(1182,19647258389713345988214801),(1183,10551947470165694996502),(1184,5801383230797183359292692140400662),(1185,864778000343892001),(1186,1017933926738837618),(1187,3449209),(1188,3088705),(1190,122059079475335),(1191,8412692696941886718105),(1192,1544752266454679566),(1193,4612231017211802386520),(1194,2892063),(1195,309521584070553912365539541018),(1196,70426090750071551153365047),(1197,87421510402187),(1198,981904030141407378),(1199,15503909066),(1201,1062946279686758430),(1202,8412670172346411663499),(1203,9298140877039728304144),(1204,9335079443522806939842),(1205,122059347943563),(1207,61661120461090940959932552),(1208,12214255663),(1209,175929444278304),(1210,8855419025868775497821),(1211,86441553801713007995387935),(1212,708131022280062442320593084447),(1213,44131105699797613446176793),(1214,14898749455),(1215,10551947470165694996494),(1217,1008911880251637793),(1218,896295497529737232),(1219,968374535870169230),(1220,127008224501964),(1221,27808651527885493341773846),(1222,10551974489564368805902),(1224,4543737650481146651058823999266847),(1225,1008911880251326497),(1226,1008885488482263073),(1227,123709823869088),(1229,864778000343957537),(1232,37783211944482009621430304),(1234,1139513522008596634),(1235,7181131819),(1236,999887088878043281),(1237,68917073748282960992985282),(1239,3449143),(1240,1013431976378761369),(1241,26297162157928485549760526),(1242,37783211917454912755327005),(1243,123709554942105),(1244,8043645190835213647905),(1246,1134987379708313724),(1247,981901830043844746),(1248,9335079445721964413122),(1249,1008911879848673313),(1250,878307482668359705),(1251,139103322202272),(1252,3383607),(1253,4464634531777360658464),(1255,67706967134359789363265632),(1257,2029313002488157388822),(1258,1026926829456531591),(1259,14698029195),(1260,3449175),(1261,1292580927314640918),(1262,26599578080272879938953242),(1263,3383639),(1264,3088727),(1265,9298140884736309698590),(1266,9150593984536427307062),(1267,1135013220513423484),(1268,139105000005820),(1269,16779059359),(1271,8191196629828960985235),(1272,16980361403),(1274,9187487461138303877216),(1276,67103315912804819283296390),(1277,122060220686486),(1278,87421510402190),(1279,67101249760372774411485290),(1280,16980361435),(1281,2048225),(1282,986406526632845459),(1283,3416411),(1284,68917073752776113715929245),(1285,127008492937358),(1286,12618469225971206258775),(1288,139104395829424),(1289,1139543209829310624),(1290,914317595439652998),(1291,999907979531780230),(1292,1035945575462789254),(1293,122060422086854),(1295,119861331779735),(1296,16107421726),(1297,1135009371148263485),(1298,12482723887),(1299,1523770),(1300,15504023734),(1301,1134992875118403645),(1303,9799024774),(1304,65289927079803932852248712),(1305,240),(1306,113),(1307,7969808679346279465096),(1308,15033172015),(1309,1835104),(1310,1135030266030686301),(1311,1013397337668722827),(1312,76472970819354333613318338),(1313,127008492339335),(1314,16174096433),(1315,596754805902741688888528666657),(1316,16107651130),(1317,136351657074840),(1318,1441187618040840209),(1319,16174678185),(1320,986375740105891990),(1321,968376734893449369),(1322,105564995944592),(1323,1818819),(1325,123709554942097),(1326,138554371571884),(1327,14899404935),(1328,137451504312474),(1329,864790096045736000),(1331,1134992875118633051),(1332,1693419988063027285),(1333,1693419988130209817),(1334,9298275992726473170974),(1335,76473081513328474905436314),(1336,16175136877),(1337,86445058993852977741291542),(1338,13651153631026661179442),(1339,69823804902845404135481366),(1340,66496823744058005491163275),(1341,999887088878010503),(1342,42041906513829067936818363807138316310),(1343,2810200186035586286668847140442080396876808331),(1344,8043618172539943247899),(1347,123709487841433),(1348,963857191877664907),(1349,11585073225236054728730),(1351,1441284387479494688),(1352,8892344075502973485216),(1353,8412728729586524987545),(1354,206724628684888),(1355,1013416029702013078),(1358,4464634536726975143968),(1359,10552537520331961917462),(1360,869298093786661009),(1364,67707778714526292569571424),(1365,7084252354570109820987),(1366,68916963067816319242567830),(1368,8412728726839155589314),(1369,122056462221451),(1370,9187505493132019597506),(1371,136352328163480),(1372,873796744135131270),(1373,8412728729038447247554),(1375,13872514559911175839769),(1376,8043618172539877081231),(1378,106115020226720),(1379,8191219146726578593823),(1380,37783396492986990186405910),(1381,7932964730244871307328),(1382,34759827313132030967144477),(1384,15101264032),(1386,1135039612148326542),(1387,1013412731167121555),(1389,999917328870744214),(1392,13288857745),(1393,29319661151887798518988831),(1394,1826969),(1395,10551929440923711389721),(1396,6493974572909001244807),(1398,9335079445720152137881),(1399,14966579353),(1400,1013431976714576017),(1403,8296213655892576140887563882840074),(1404,122060623421638),(1405,15101149382),(1406,109412682498185),(1407,14698496198),(1408,136905372786864),(1409,8412728726838417309849),(1410,1693485959163346993),(1411,15201202550773226414112),(1413,10551803340134145040406),(1416,1558361479949549659),(1418,127008023134358),(1419,12765709902292852490266),(1420,999907980135874704),(1421,14899437707),(1422,29319845736440270149648410),(1423,109960827576454),(1425,1020138759273126595568322748448),(1427,188569935560726),(1429,170436315242518),(1430,2029367045683685834774),(1431,26599578134303431016497166),(1433,1085494518957400233),(1434,68915671624575129729958038),(1435,122056529404039),(1436,122059347976331),(1437,8892344075502973329561),(1438,9335065932722649694272),(1439,1139534415615557660),(1440,9335079445720152416409),(1441,702640713820807199),(1443,878307490922766367),(1444,999887088877944971),(1446,968376734960574611),(1447,123709958094937),(1448,127008157278374),(1449,1139548710609158337),(1450,124528251295933721028591641),(1451,10551929453568162258970),(1452,48060409819999336426815512),(1453,127008761372838),(1455,1040455773166420102),(1456,1121530463808970968),(1457,16980385979),(1458,123709756252305),(1460,2048219),(1461,986391685037899935),(1462,1396179110363324454),(1463,1499200),(1464,127558852731046),(1465,1396163716932059167),(1466,129757943210096),(1469,96718677547955175890878481),(1470,123709958037664),(1471,15101296856),(1472,963870386017198219),(1473,127008090284242),(1474,86446092020561844801904666),(1475,2048159),(1477,1022417731398590602),(1481,9150634525732052992160),(1482,10551929453568162258958),(1484,8892393559566422908960),(1486,15503450247),(1488,127000640020519),(1490,15101296729),(1493,1049465171377447046),(1494,999917328870269063),(1495,1035947225669755014),(1496,8191075032089131860107),(1497,9335178535359059812509),(1499,12617969311018801094687),(1501,15101296800),(1505,13651113095330674655303),(1506,1026942225639629000),(1509,931024605758256128664122351638),(1510,10589516532345838510112),(1511,837768498281513018),(1513,1441205211435073561),(1515,986376289995923603),(1516,63140865388219903370051416335550316610),(1517,1085494518957547718),(1520,87971601760391),(1522,1085473625686147217),(1524,14899789839),(1526,810742502202261534),(1536,1013430876867125401),(1542,123709823836320),(1545,138554640228553),(1546,87421711761553),(1549,15503909006),(1550,999886538719502471),(1552,995415378779332754),(1553,1441220604597854240),(1554,851282596369686674),(1556,11806479192865622065184),(1557,9335178535359059812533),(1560,16712081577),(1561,842273746773524627),(1563,8264857502583775559738),(1564,837748703112208442),(1566,9150593986187641815192),(1569,616566985867709920896671506464),(1575,9335178535360469106861),(1578,131948509667345),(1579,37783396492990289057349664),(1581,127558852821207),(1582,1035949974650273994),(1583,999910181239398539),(1584,80274080784430),(1586,122060489146507),(1587,1121523315976626323),(1589,103375185313602399407587400),(1591,37222846487516248348453008865515143308),(1598,15436333086),(1599,107),(1602,1013431976446140561),(1604,1121528814205984944),(1605,138003810549920),(1609,10603585566),(1613,1117015863091470423),(1614,1117015867252736089),(1616,1008889886528970839),(1618,7121294485151041167390),(1621,14430060742),(1622,131951059877985),(1623,123709756276893),(1625,14698463371),(1628,8191178615430451536019),(1630,7084252339176946802713),(1634,1116991675178483832),(1635,14698004619),(1636,8191178614880360095886),(1637,846818694760842776950768074774),(1638,9298023757610624966720),(1648,68917073748281861346967709),(1650,124806650757288),(1654,6899906541816393212058),(1655,7121285483450149871763),(1657,103367622207080622914215958),(1659,132506654736553),(1660,132506654875817),(1661,1396179110363324438),(1662,136904432869548),(1665,98967590600810),(1669,80273610948655),(1670,1884207),(1671,230),(1674,15436562490),(1677,9187564043226314096808),(1681,1035908187906162735),(1684,1008905284121591904),(1693,16643981359),(1695,1396163716931960863),(1697,1441187618913247257),(1698,16107962464),(1699,86742641432381106170314774),(1700,2398288416358994722833),(1702,123708548309145),(1705,1013416029702013070),(1710,1013431976647196829),(1714,14362001455),(1718,75264044999740252650471581),(1724,16912449583),(1727,126453636219014),(1730,2031736),(1732,108862054187147)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23dc3fe81c90fb9 0xf4c020820a81af 0xb2450840418592 0x35c063891c8263) (w 0x7442b875f0b92 0x2863f680a1075e 0x31e19883370019 0x1fec3c389d50c16)) (q (w 0x1d7c2e480d70142 0x5161d7801d10ae 0x66641481c90e69 0xf40208ae904f1) (w 0x31c03e81990012 0x215c2e48145123a 0x743af82c90262 0x7041d7862d01ae))) (q (q (w 0x74c00a40418142 0x7045f289d51052 0x172402083950142 0x31c00e88570ebe) (w 0x7442b875f0b92 0x1041ca8a4680fb 0x7ca03ec07d0382 0x1f4050ca3b03aa)) (q (w 0xe544f4407d8fda 0x162447b856916a6 0x2884020c04100fa 0x14f40208d4480fb) (w 0x1c9c3e640d7834a 0x2fc3d941318fae 0x12ac09881c30f56 0x84c2a7807b190a)))) (q (q (q (w 0x213448e801d10ae 0x14340d2899b0036 0x2fe0d2891d0a4e 0x4c63db81c30fb9) (w 0x211c0e187d3122d 0x247429c8131017e 0x35a05fc1a50382 0x1040ca80bf039e)) (q (w 0x69405f853d0046 0x28ec0f28796817f 0xe540e08be518fe 0xda06bc53d108e) (w 0x217c098c2d1164e 0x28d400d889311de 0x213400e885701ea 0x14f4299884701ae))) (q (q (w 0xc6c0f38cca81af 0x165406f88f8828b 0x111c1c2849b0aee 0x22f447b88e507a6) (w 0x1d440a284b3193a 0x33ec36e86d90e36 0x3052033c84d00ce 0x2e1a0cac4ef027e)) (q (w 0x2b841fc86550ce6 0x23dc45183d30dfa 0x12ac2598c9d117a 0x14fc2a0884d108e) (w 0x66629e80d7004a 0x228c22381950df9 0x1c5c503802511ca 0x26e422381948417))))) (q (q (q (q (w 0x1c5c503820b00a2 0x21344238199028a 0x35c012850d0a66 0x10a440b41458a7a) (w 0x144158855d0c6e 0x65601281c103ce 0x1bf40ccc55d0b41 0x51407481951146)) (q (w 0x7040c6806710ae 0x14fc2998541108e 0x19e29e80d7004a 0x940ad8c150df9) (w 0x51629e806701ae 0x51444e855d00bd 0x70406b802500ce 0x24ac40b405f8a7a))) (q (q (w 0x1442ad88530e12 0x70401288471146 0x8a028c05f0a7a 0x1c244958be506aa) (w 0x19e457855b072a 0x6f406bc4711051 0x5162ad81c1037e 0x5145568bad01ad)) (q (w 0x156c2a0853d1136 0x14cc29f88af08ca 0x35e0e0805f00ce 0x23dc3db81e50f25) (w 0x15418180e4828b 0x51406b81591762 0x7042ad88af00ce 0x1f41ca805f0a7a)))) (q (q (q (w 0x2aa2033c53d017e 0x23dc474407d8222 0x14437e81e7117a 0x17c0338025108e) (w 0x14629e853f0a82 0x228a02fc1e70c05 0x17e423805f197a 0x1e1452d83f715c1)) (q (w 0x1f3c3d68b3d03ae 0x19e028805f1336 0x29c5c08057036d 0x1f7206bc09512de) (w 0x6ea072c7b703b2 0x2544b780a700ae 0x296c1ff854f0382 0x2704490805f1336))) (q (q (w 0x17c29c806701ca 0x35a033c0510c9a 0x270452d83ff1562 0x19c00e80510382) (w 0xc2a06bc5390a9e 0x28a468740e5828e 0x20ca0a2c067003a 0x51406b81478772)) (q (w 0x1f5c0eb87b281af 0x3943c141458f1a 0x7442b884d0036 0x1e4c3c4891703ae) (w 0x19c28681c103ae 0x14429381450a72 0x14e40e08916831b 0x63402887d30fba)))))) (q (q (q (q (q (w 0x12ac30f8406832b 0x33cc01b86070fce 0x1b7436c871b0ea2 0x1f341688d0f19f6) (w 0x654426801b01ea 0x7442b818d167e 0x149c06b814500ce 0x230c3de40d780a2)) (q (w 0x1fc206bc1c101ae 0x245c426801b01ca 0x1ff43d187f90f86 0x149c29c80d70fea) (w 0x14405f850d0382 0x35e033801d10ae 0x1e9a072c7870ff5 0x704048837d0bbe))) (q (q (w 0x24402184008123 0xf1c0ed87d30382 0x35c072882d0792 0x10e03380bf00a2) (w 0x2920a2c111087d 0x24420082c304d6 0x1cd404681bb00ae 0x7042ad892b028a)) (q (w 0x1f32048c1db105a 0x6c44680f50262 0x25a43eb8091109a 0x76c3ee87d30086) (w 0x35c072801d10ae 0x10e03380bf00a2 0x1e9a033c07d087d 0x14406b80431472)))) (q (q (q (w 0x75c3ec4043908e 0x10c42a878f0f6a 0xb1a021c05101ae 0x28ca028c84503be) (w 0xcc402880918f92 0x10c1248a3b066e 0x2961ae832880a3 0x24405283370599)) (q (w 0x2460e0804300a2 0x2441d586790d11 0x2460e080510a9e 0x298c42281dd058d) (w 0x2fe6a68350814b 0x14d402180a50472 0x2fa052c09100a2 0x14d402180a5047e))) (q (q (w 0x2fa052c09100a2 0x10c04880a5047a 0x1e4a048c0510a6a 0x2cfc4e087ed038a) (w 0x2941e58612814b 0x14e404889430ca2 0x10e02180510a9e 0x251437280c90f51)) (q (w 0x20da028c60f05d2 0x3d467d40918c42 0x205a052c86f1112 0x2fe00a882903d2) (w 0x35e38c850d14f9 0x2932052c6df0149 0x159c0d941458d82 0x24020c6c71b0e66))))) (q (q (q (q (w 0x12cc51d41958daa 0x6fe2ed885e836f 0x5ae0b5816f1025 0x7165118aab1165) (w 0x16245ba85db1211 0x131c387420b8b16 0x8f629485748473 0xeaa11fc1c1132d)) (q (w 0x184c03d427986fe 0x20a2149c20b1286 0xac64c1808f0bda 0xb0613d880d08cd) (w 0xb0e24b89e10c95 0x156424089650861 0x15643c842cd8416 0xc0e2b9898285d3))) (q (q (w 0xf8c185c1510e41 0x24fa18dc78d0f06 0x285431f430b8616 0xd46655849d0236) (w 0x176431f8d0d18c1 0x127408d80cb0776 0xc2c43f411b86a2 0x15cc01243559142)) (q (w 0x46c174835086fb 0xba64df84608237 0xba21a8c55514bd 0x16941148029049a) (w 0xbc08d80cb1a1e 0x32bc1588432849b 0x742aa840f00e2 0x66a174c1c10006)))) (q (q (q (w 0xac44c1806d1b12 0x7405781c10006 0x16c032819a80db 0x7042ba806c870b) (w 0x2574610846108fe 0x2b94544406d85d2 0xbfa174c11b049a 0x23b444387d704ea)) (q (w 0x1b8c50384f31142 0xbfe23a8a810d7a 0xd9c18d80bb06a9 0xbfc1c281a103fe) (w 0x101402d80650046 0x1b400e844301d2 0x11fc61087ed1512 0x93417482c108c2))) (q (q (w 0x24a20d0c0cb0236 0x2ec5bd836708de 0x1bac0118c7f1156 0x741f1877f1236) (w 0xbfe62f8a270046 0x31fc455841b1121 0xbfc23a8a810637 0xba416081a10046)) (q (w 0x74074846108ce 0x1fb408d824d00da 0x1b61268cb30196 0x236424d807f12a1) (w 0x213420783d50886 0xfec10e89828237 0x70403882f90a52 0x183c2aa801d0236))))))) (q (q (q (q (q (q (w 0x2bc2f0411b8416 0x46c283813f02ca 0xf5400e84430c1e 0x46e426840f0aaa) (w 0x103c2aa80e9153d 0x7042b7898282cb 0x275c2aa801d02ca 0x11ec24d871d0d86)) (q (w 0x213408d846308f2 0xf543f6844301d2 0x46e036849f0196 0x20b2c1ff14f1) (w 0x18341ab81a19406 0x59423a827b107a 0x6820b2c1ab027e 0x5920d0c27b0322))) (q (q (w 0x126c38e86c30142 0x11fc4ae80b1003a 0x1184426844307aa 0x2dfa058cc2108ce) (w 0xf8a0b2cc2112ba 0x110c426802313b6 0x68400e898307aa 0x46c23380b102ca)) (q (w 0xc408e87ed01d2 0x28bc036849f0196 0x1b6065806d0062 0x1b406583510241) (w 0x714511887e8163 0x596105828e8237 0x13b20d0c9411161 0xc1bb41c58962)))) (q (q (q (w 0x1b409080290062 0x32c0588461079a 0x1e346a488a080db 0x156424f84308163) (w 0x297c6bf41ff80da 0xbc5ad85590196 0x115c2bd81ff081e 0x127401d41ff80da)) (q (w 0xee2ac83bb093e 0x876436830b10c5 0x127c37683cd1435 0x7fc0368559093a) (w 0x127c22882cc83ff 0x7fe0ff83bb00da 0x127c6bf85591299 0x32c03681ff0076))) (q (q (w 0x1b62ae893a8077 0x15cc2b88abb12b9 0xeec08f81f71a9a 0x10da0ffc20b0196) (w 0x127424f8573036a 0x7fa0dac03b0aba 0xec2ae81b514be 0x7fe2318794836b)) (q (w 0x32c2b6847b1842 0xec0da81190aba 0x257423c81fe849b 0x6d408c80cb049a) (w 0x46442641b58076 0x7b409d41ff8076 0xab400a818b015a 0xe945e98a4d024e))))) (q (q (q (q (w 0x1bcc358872d0ace 0x10bc24a871d13be 0x110c07483d515fa 0x12cc011822f020a) (w 0x2dbc1dd81e703fe 0x32c01d81150a56 0x4ec2d28d0c8277 0xec01780231716)) (q (w 0x540a28494805f 0x10d4218809507aa 0x157422180e9005e 0x79c0ff84b30046) (w 0xec08a852b16de 0x158462140158196 0x199c1f48c9d1102 0xf5429683c9092a))) (q (q (w 0x202421b846708c2 0x25c22186eb13be 0xbe0f4855d0582 0x6ec02d847f18dd) (w 0x2c6c21a84611842 0xd9c04b855d1012 0x7a4159802f0746 0x259a017c01d013a)) (q (w 0x1cb42b38a3d182a 0x2d8464d849513be 0xf2423e81c107d2 0x11840dd83d50a5a) (w 0x2c6c21b8a1f08ce 0x32c22180e91012 0x46408281b50aba 0x5404b8a3303fe)))) (q (q (q (w 0xbc011405b8076 0x7fc08281b501d2 0xec08c80151466 0x1efa017c05b0196) (w 0x119c450852d199a 0x742218405081e 0xbc22f87ad086a 0x5404b805b013a)) (q (w 0x740da855d0196 0x7fc01d8119020a 0x47a00ac1b51476 0x20bc687402f94be) (w 0xec1dd849d0aba 0xec2ae80cb005e 0x102c2304015802a 0x14540e2402f879a))) (q (q (w 0x1d7447687e1124e 0x343c5198a3b18fe 0x157422181bb03d6 0x287c4268405036a) (w 0x19404b846108ce 0x54083802f0822 0x28ba017c0cb0076 0x54081802f081e)) (q (w 0x1cea00ac03b0196 0xec2ae8c7f1672 0x10c401880cb002a 0x5601d855d002a) (w 0x157452f80cb145d 0x25c5a4402f8076 0x70401d855d005e 0xed430c4015802a)))))) (q (q (q (q (q (w 0xc61058440805f 0x218201dc20b060d 0x17f4672812116b6 0x82c198801d000e) (w 0x16e10080230c22 0x253a032c20b07a5 0x82c385409d8416 0x4561058ab08197)) (q (w 0x2c0a09dc20b1569 0x82c00841458416 0x36105800c8023 0x136a003c20b000d) (w 0x82c5a041b58416 0x79e1058a6e838b 0x2ab20f4c20b1789 0x82c45a41ed8416))) (q (q (w 0x9361058d6c83ff 0xd92147c20b1669 0x82c18742c18416 0xbfe105841e85d3) (w 0x2902183c20b111d 0x82c1ee430f8416 0xd561058aba86a3 0x245a1abc20b19c1)) (q (w 0x82c29b43658416 0xe1610586a486ef 0x2a4a1c4c20b1135 0x82c039438f8416) (w 0xe761058aec80e7 0x17f2132c20b04c9 0x82c18443c38416 0xbe610582f88613)))) (q (q (q (w 0x17ba1e3c20b0875 0x82c38843cb8416 0xf4e1058a08879f 0xfb2106c20b0419) (w 0x82c2a543dd8416 0xfa610585fe87c7 0x2a21f6c20b0a61 0x82c0b140a98416)) (q (w 0xfde10584fa82c7 0x142063c20b018d 0x82c4d540518416 0x24a40f2822c8417) (w 0x1eec4768797124e 0xc4a116cc7f1476 0x195c5c343f981ea 0x3c44e9886e87ff))) (q (q (w 0x2d443da8cfd0486 0x6d40a888d501be 0x313c36580410612 0x23f40be87fb0b56) (w 0x1e9421385db07fe 0x18ac32b88bd0f96 0x10644488fb11ca 0x106409386690251)) (q (w 0x322419985f081bf 0x108c04e417d84be 0x6d6417895f0bf2 0xffe5c1801500dd) (w 0x350c31a834916e5 0x100663f88c48693 0x15c2203c9df16a9 0xc3e1088a5b061e))))) (q (q (q (q (w 0x15b2205c60f0d11 0x1c52208c54f0152 0x153c505441b8aba 0x240c00d88a2883f) (w 0x10ce2a6803a8853 0xbaa21dc1c106c9 0x25418c42fd85fa 0x1e140e587f28633)) (q (w 0x1eba220c65f0f5a 0x24ba228c7f5138a 0x30c45194461946a 0x1444287862888cf) (w 0x8144f3446f8802 0x44e089845888e3 0x72c481803b0f3d 0x234440387e9039e))) (q (q (w 0x7660ec881a8077 0x213222cc1e31499 0x1bac4e48d3f1836 0x1fc15482a3074a) (w 0x12b43138bd888f7 0x1dac396870d07de 0x100428986bd1236 0x213c1da84f487df)) (q (w 0xe1c1c243b58c56 0x156434382250706 0x1f840ad8b848707 0x2c5c3f185bf06f2) (w 0x144c2ac8687027e 0x1c7c39b86c30e5e 0x2c441ac43798e5a 0xdb430f8a27107a)))) (q (q (q (w 0x1c7c338866b06ce 0xe1e397876b0e5a 0x11f630f801506b1 0x20f414683670cde) (w 0x1cbc3b582e506f2 0x157c00e806b070e 0x308c51342e58a26 0x7403588a905ca)) (q (w 0xb9639b86f30abe 0x327423383e9037d 0xb942b384ab10e2 0x742ac806b1152) (w 0x28c20dfc5130abe 0x80e263820304d6 0x2da2135c3d510cd 0x70442942e58cc2))) (q (q (w 0xe1e1e3857086f3 0x1a22135c24304d5 0xae401143e98cba 0x120607887c48573) (w 0x110c243c6570b75 0x224c1a78bb7059e 0xf5c5d983670956 0x24bc32b862b0f96)) (q (w 0x23bc28689750a26 0x1afc4ec86bd0dc6 0x110c4c58692869f 0xe9424382ef04aa) (w 0x22b413f82cf0742 0xcec18b8d3f0e86 0x242c41a8851066a 0x1bac35f89af01f6)))))))) (q (q (q (q (q (q (q (w 0xfba12acb571236 0x1d243aa85cf0456 0x105417b86ff0b7e 0x12b412a892f162e) (w 0x159c255885f095e 0x281c3b5872d069e 0x242c5ab86bd1236 0x190c46f88fd11de)) (q (w 0xbcc237422b8802 0x1cb432485670e1a 0x1afc48d83eb128e 0x9565ab89dd0e86) (w 0x95213fc2bd0d1d 0x21dc48588ad03aa 0xfc42374255925a 0x192c2b3870d05e6))) (q (q (w 0x246c4a3872d0c92 0xbbe0d58b2d0d7e 0x148217bc40115ed 0x10041e043358802) (w 0xf0620086fe869f 0x1a2a1ebc4011041 0x100405b43ef8802 0x10562008838816f)) (q (w 0x5520a4c4010291 0x100414441558802 0x11b6200846c8513 0x1c0212cc40104b1) (w 0x100417a446f8802 0x121e200851a85eb 0x155a06fc40101bd 0x69448e44018cb2)))) (q (q (q (w 0xa160c88284892b 0x392035c01d00d5 0x195c13440e5892a 0x126e32d8bb284d3) (w 0x1c224ec55b1255 0x6441904071834a 0xc861e1859e8323 0x58a0b6c16d064d)) (q (w 0x15441e941638a9a 0xf4e2ae8ab2864f 0x1ca2092c5590249 0xe0427b449f803a) (w 0x6ce0d988d48703 0x142a0c6c48f0319 0x15540b78725002a 0xacc12d4015881e))) (q (q (w 0x31fc44887e10f2e 0xb7a0b7c0230fda 0x1fcc43f87cf04ea 0x46c0b787851156) (w 0x740f383db05f2 0x10c44eb801504f6 0x1fc2aa850b08aa 0x183c20788d90046)) (q (w 0x3b60a080ec8237 0x1b4a0b7c5e50fbd 0xeb43f6816f01da 0x12fa076c023015e) (w 0x46c5d580ed0a66 0xc21888d900fe 0x198c00a827b003a 0x1554307840f0a0e))))) (q (q (q (q (w 0xf6c3c540159466 0x5402e868c81db 0xcbc49340158aaa 0xd2c24886088237) (w 0x90c47d82ab090e 0x1cf43be838f0442 0x3c417b81490f76 0x241c418884d01f2)) (q (w 0xacc12d87e1127a 0x246c1b680bb01d2 0x2dec375874f0d9e 0x5be00e88ab03a2) (w 0xf8458a844f0599 0x200405d80e902de 0xdb421a807f012e 0x3c63f89291156))) (q (q (w 0x163c00e80490016 0x155420780150046 0x20344eb877f144e 0x12668780150fa2) (w 0x210c1e882ff0861 0x103c005800f0aaa 0x2c6c0248659002a 0x2c7c17040158aaa)) (q (w 0x22ac61188908093 0x24cc28040bb9252 0x224440087e105a2 0x5be63f892910ea) (w 0xa9c06384ff0bb9 0xc0058bab0562 0x31e663808f012e 0x39e0e080e700f5)))) (q (q (q (w 0xfec073823d018d 0x23c50c8baf0792 0xc00581210382 0x31946638097002a) (w 0x118c30740c78aaa 0x3c2aa82f907da 0x3b41aa40e78016 0x118a076c00f0aaa)) (q (w 0x141c307856f08f2 0x2c2aa80ed0a06 0x3b66638097081e 0x18b406986f901cd) (w 0x155406380ed054e 0x25c02a808f081e 0x343202ac1c1198e 0x154063c0230fa2))) (q (q (w 0x14a4292829280ab 0x110c4d940d38aaa 0x5bc43a880107da 0x93c1ed83d518fe) (w 0x1984307857b1a1e 0x1fc00780030cb2 0x1546638097011e 0xe00a80c7109a)) (q (w 0x31fc3f689b310e9 0x25c03f8aff07aa 0x544268055198e 0xc2858443018e) (w 0x103c4b5840f0aaa 0x115c28240038aaa 0xfbc1eb40158c1e 0x1561888a6905a6)))))) (q (q (q (q (q (w 0x153401d89b10f81 0x11c4459403b8382 0x73c3e086c503aa 0xec48181d30f3e) (w 0x153c1c3403b900e 0x31e2ae8cc8811f 0xc2c37185c706a5 0xa0433840e78d7a)) (q (w 0x5c0aa40ed86e2 0x2ce02781290166 0xfcc00b851108d9 0x1ccc09481270ace) (w 0x2cb402786dd0d5e 0x3bc0e781530622 0x5c0a780de8243 0x4a40d5898d0ace))) (q (q (w 0x73c357869d0e66 0x180458e401781de 0xd3c16b814f0a22 0x1a9c35486d107de) (w 0x6405a847701b2 0x73c094812707ea 0x154144401985e6 0x53c00f851107e2)) (q (w 0x1cdc0d5898d0ace 0x6435586b11236 0x29ac325831305e6 0x48400b87610dba) (w 0x5e25d81cf01de 0xd0a00cc3390795 0x1844562801919ee 0x28cc00e81230592)))) (q (q (q (w 0x30540c980aa8033 0x17741648565012a 0x76c0e087e10032 0x270c0e787ed18fe) (w 0x1e5c2af8c7f0246 0x1cea00cc1e518fe 0x157400c87bb0d9a 0x2cdc63f81c10836)) (q (w 0x1a200fc55d0382 0x7043088331066e 0x200a02ac55f054e 0x15451a879903a6) (w 0xa94011401f803e 0x1e5a05ac34d00d3 0x7c63f87e103be 0x1dc1cc81a2803f))) (q (q (w 0x20ac299817681bf 0x54e0778b2c8247 0x556085803d146d 0x185a0bbc01d1495) (w 0x211a0c9c30505f6 0x156417641a38032 0x2f8441441ab90a6 0x214c2ac88bb00fa)) (q (w 0x1caa03ec1a30382 0x15c01180ab0592 0x1e3c2ac808d0376 0x211c03e87d903ae) (w 0x1e3c03381c10346 0x211c03e87d903ae 0x156418740678346 0x73e04a857e80fb))))) (q (q (q (q (w 0x7460e08a051a15 0x7440e781470865 0x51e0e0849d00ce 0x51c24e8b4d145d) (w 0x15c53f41478382 0x1c243bd8a3f00fa 0x7042ac8147001e 0xd5c060407d80ce)) (q (w 0x58a060c559097a 0x1d5c1b2414786ba 0x51c3f081d7130a 0x123c63f85e506ba) (w 0x257c5c941478382 0x131418481e9058a 0x2b446068a910986 0x51c42341cf8ab2))) (q (q (w 0x73a033c07d00ce 0x8a03ec55914ae 0x72c3c4406780ce 0x8144e741478fea) (w 0x23e20e5c1a30382 0x9b413085e516e2 0x72e01181a30396 0x72e0e5835d0865)) (q (w 0x1cac21985df1195 0x8c0d181cb0592 0x72e2ac8af08347 0x2434164826f06c9) (w 0x70c3e981cb146a 0x7040d180e50fda 0xd920d1c067108e 0x211c0a381c10a76)))) (q (q (q (w 0x19c0d182a700f6 0x19c0d182a70ae2 0x2a1c033c1c10ab2 0x81412041478382) (w 0xcdc03341a38662 0x5ec09980ac8387 0x36c06f8010815b 0x1e41ec806481bf)) (q (w 0x4ac56084a7033e 0x5ec05680e3026a 0x15641ca833101be 0xe341c8884081bf) (w 0x70c06f803a8257 0xee0e080670346 0x604061805d0159 0x1d1c056c077033e))) (q (q (w 0x2b2061c4890662 0x144c1988d290722 0x19c0a3803b0186 0xee28681c30382) (w 0x1cea056c68f00cd 0x1e84324875b09b2 0x1c1b3833b198a 0x34a402882d10ac6)) (q (w 0xf3c0958ce5179e 0xe541c683910062 0x7442b803b015a 0xee0e1814700ce) (w 0x1b7c34f80b50629 0x1b9c4ab8771034e 0x7442b82d1016b 0xcec05a8cc48187))))))) (q (q (q (q (q (q (w 0x33945e7805105a2 0xe341c88ca50256 0x215c0338367072a 0x1a3c01d81c3003a) (w 0x176c39d40b580ce 0x16e003805b062e 0x2f3c2b589a71a05 0x3314061861881bf)) (q (w 0x110c25284cd0906 0x33945e7805b01be 0xf3c2448c250256 0xe341c88ca50062) (w 0x2d40568367072a 0x19c00e85590076 0xc60e082790386 0x8c03383310d65))) (q (q (w 0x72469440318062 0x2a8401dc2c717da 0x51c03381c1066e 0x258c46b405b8062) (w 0xcdc1d3803b0536 0x51c3fd805b00ce 0x70c01d40ad8062 0x17e205ac1470062)) (q (w 0x16c05a829b057a 0xc40e4818880b7 0x16c6a2805b015a 0xc60338331028e) (w 0x16e12286910c09 0x3292056c33100cd 0x18b41c883371322 0x132c085803e816b)))) (q (q (q (w 0x2b405a83aa807f 0x70403381470062 0xafc02a8d28816b 0x2d46a280558c5a) (w 0xc40568067066e 0xc6018801f028e 0x348a02ac2c500a9 0x8c00e822916be)) (q (w 0x30e19b8010816b 0x22e402e87690169 0x2d606185590baa 0xeac34c87e50d09) (w 0x8d41c98a130676 0x2d60838559016a 0x1e04021854103d9 0x41c2ac85d5016a))) (q (q (w 0x70403380310662 0x70445c809509f2 0x22e2021c0670062 0x89c30a40b5812a) (w 0x41c5f040df8452 0x30c00f88288257 0x2a1c2ea88b900ba 0xc40958559016a)) (q (w 0xba05ac1c100ce 0x1334241863b0c9e 0x8c422d80cd103e 0x22e402e812b016a) (w 0x27ec02185d50382 0x15640338031020e 0x10bc216402f815a 0x22e414d8299016b))))) (q (q (q (q (w 0x12a405683370022 0x2b6c4fd845300ca 0x33c11c8545020e 0x19c2ac86cd0baa) (w 0xc40e08a050086 0xa5c14a80b48187 0x1942a280c30756 0x114c11c8adb0952)) (q (w 0x28143668011019e 0x2b419b85d51172 0x41c4fd81c10086 0x2d62ac80670062) (w 0x138c2f283e10dd1 0xbac0bf81370046 0x147c60088288187 0xb441b989570a1a))) (q (q (w 0x1cd4061817102d6 0x8e2061c13f020e 0x41c52885590fd6 0x13bc3a98a74819b) (w 0x254c2a3801e8267 0x4cc22184a50956 0xb4406688290a26 0x294452988251026)) (q (w 0x26f409f83ab0186 0xbc056833b0e72 0x8c400e88570086 0x70445c805d016a) (w 0xc408389fb0baa 0x11aa00fc55900ce 0x129441484ab0826 0x2b608385590472)))) (q (q (q (w 0x11941e480950091 0x1740838825015a 0x5741cd40498c42 0x7c1b3804902e2) (w 0x2d44de87390462 0x174083833b13f6 0xc42ea81c11172 0xbc02180670ab2)) (q (w 0x70403380310256 0x7042ac8a7a803f 0x75c3e7402f822e 0x100a018c9210f0a) (w 0x1dc032800707be 0x29a003c00900f2 0x7042ac803d005a 0x7c0e085590606))) (q (q (w 0x7042ac837d005e 0xdf2016c02f003e 0xbc00f81c10ab2 0xddc0cb803e8087) (w 0x1a01fc0090aea 0xf40aa813d01c6 0x10c085803f1306 0xbc00f81c1005a)) (q (w 0x1c2b983ae800f 0xbc00f81c10ab2 0xb62cd88f8800f 0x70401e8093014d) (w 0xebc004809d00f2 0x1c263801f1306 0x10cc2204007805e 0x1c012803d9336)))))) (q (q (q (q (q (w 0x1e0178009003e 0x6f400f80950491 0x17c08385590382 0x7040d54009803e) (w 0x22a4565402f8012 0x1564384801f020e 0x2540de802f0012 0x11a017c1c10ab2)) (q (w 0xfe05380ab04ce 0x7c0038379017d 0x41c0e08559042e 0x24017801f08be) (w 0x8e40f18b588013 0x3c44e878913f6 0x7c2ac848f0776 0x1d4060400f800e))) (q (q (w 0x205a017c4c702b2 0x131c423802f12f6 0x70429d88530aea 0x211a017c007003e) (w 0x7c26380318062 0x10e0e085590ae6 0x3c021802f0875 0x109401f400f8012)) (q (w 0x1c0e084c3022a 0x25441985730772 0x2424681c10ab2 0x26c44c14009801e) (w 0x7c0e085590882 0xb62c1802c801f 0xbe00f800907ca 0xbc263801f0059)))) (q (q (q (w 0x10cc4cd402d8012 0x3c016802508a2 0xf2007c009003e 0x257a016c02508a2) (w 0x114c00980650842 0x1d12017c559001e 0x3140cd403d8996 0xf4032802f00f2)) (q (w 0x114c08080130382 0x4e06d8559001e 0x80c36b80451461 0x7040098983098e) (w 0x4040048007003e 0x4e004801f09be 0xac2017c3ff001d 0xbc26380070026))) (q (q (w 0x1564505801f0012 0x7c004802d001e 0x265a387f4800f 0x1cea007c23301bd) (w 0x1da460a815902ae 0x270c4ca81e10fc2 0x7042af88ab1326 0xe4419b8d028027)) (q (w 0x340a00fc013071a 0x7c19b833104fe 0x643dd401f8026 0x184462a401f803e) (w 0x1eec19b83311a06 0x70400f879703ca 0x3ac519401f8026 0x2340dd81bd00ae))))) (q (q (q (q (w 0x1e5c00988d70382 0x1f840ed87bb03be 0x3f421f402d803e 0x1eec60e802d0e76) (w 0x4c0ef879703b6 0x400f87e111ae 0x7c3f081db0f76 0x4bc18c401f8abe)) (q (w 0x28cc16485f9087e 0x27fa016c55f0002 0x40168c1d0d9a 0xbe656802d8abe) (w 0x21d4198804b1a05 0x1cea01ec337003a 0xfe0fa87690006 0xf54074849911b9))) (q (q (w 0x25c16e81bd1192 0x277c00087690e76 0xfc476870d0e5a 0xfe0fa801f0abe) (w 0x10242e787030e91 0x13c40768053082e 0x1f8409f83730ece 0x157c00086cd0372)) (q (w 0x3f40168797003e 0x1dac0fa8bd711da 0x1cbc35c869f0e3e 0xe5c38687370e5a) (w 0x17a401f8bd711da 0xf449481f5003e 0x33c39d402d805e 0x1c3c2ea83e700ba)))) (q (q (q (w 0x7d42ac88b9020e 0x12c419d8926805f 0x12ac01788dd007b 0x1da2016c02d1a1e) (w 0x1b439d402f83ea 0x22440178aef13de 0xaa016c1f5005a 0xbe687857b003a)) (q (w 0x21d402582691a05 0xd4494403f803a 0x1e5c67c803f0046 0x20041ff84b90956) (w 0xbc36588ed005a 0xbc3648a331a1e 0xbc2ac827b1122 0x2d5c09f8164805f))) (q (q (w 0x24a438687370d86 0x1f84100801f0036 0x237407d88ed0f8a 0x200400e8875005e) (w 0x2a544934035805a 0x195c1ca87cb0d02 0x1cb42b3850d072e 0x25dc35f891b128e)) (q (w 0x1f143f080351122 0xbc46e80fb003e 0xb4400801d10ea 0xbc46e803d11da) (w 0xe5c01e8718806b 0x21d407d801f0036 0xd40168801003a 0xf601788dd11da))))))))) (q (q (q (q (q (q (q (q (w 0x224416881510e85 0x7c4768035007a 0x7443a802f11ba 0xc5201ac02d1002) (w 0x1b8c4d7835300d2 0x7c5ab86bd0d7e 0x200401788dd01f6 0x21d444882d1005a)) (q (w 0x1d7c2eb403d803a 0x38c14e842b0c7a 0x6740cf86830d02 0x1f84100839501c2) (w 0x200401e813f0282 0xd432c8891005a 0x14cc56687e0807b 0xbc46e801f007a))) (q (q (w 0x224401a802d1002 0x8a01ec01d10ea 0x343a021c3150552 0x249c022ca3304be) (w 0x2dcc36e87330d42 0x2244168857b003e 0xb4400801d10ea 0x8a023c02f11ba)) (q (w 0x20c423784150112 0x200401788dd120e 0x8405e4049805a 0x3ec2cb8bb707d6) (w 0x1c6c3a186db009e 0x861688b730dba 0x20c436d87430092 0x2244168801f120e)))) (q (q (q (w 0xb4400801d10ea 0x11c28e802f11ba 0xd2016c03d1252 0xfa016c02d05ca) (w 0xbe5198d0d19f2 0xb601a802d0521 0x187c36f8b2b0c2d 0xd62b38a9d0e6e)) (q (w 0x8c519828b1a19 0x5dc681403d803a 0x8c5198d0d19f2 0x15e2023c02d007a) (w 0x12612e83c10e82 0x192c1f9841908e6 0x1d64094856714d6 0x14e25d86ab0e5a))) (q (q (w 0x14c4e48cfb0521 0x249c011801f120e 0x21d401687bb007a 0x2dc446e4053803a) (w 0x1e5c11680390b4e 0x157429685651252 0x34342ef88010486 0x33ec1898a330bca)) (q (w 0x157c48d89c90c4a 0xf44938023003e 0x7443a802d0f76 0x23b43f08047071a) (w 0x143c024403980a6 0x159c32583f50832 0x1aac39687590252 0x241c02988ed0072))))) (q (q (q (q (w 0x249c25d8023003e 0xe601687bb007a 0x24a41cb8c570509 0x5c400838902b6) (w 0x7c483883111da 0x249c25d801d10ea 0x1f8401687bb007a 0x9f2024c891008e)) (q (w 0x19840b383610006 0x8ec01c88910092 0xe63f08047071a 0x56c0ae82470e75) (w 0x22bc0f781b902b2 0x3bc46e88010ab2 0x1f8401c80e901ea 0xb43dd801d10ea))) (q (q (w 0x2c541b78c3c8073 0x8c2af8d0d00de 0x3d446e80e9007a 0x7443a802d0f76) (w 0x11e460984e4808f 0x34340378b151402 0x11c2ac80231466 0x2374074803d0abe)) (q (w 0x1eec00e887501ea 0xbc4944047805a 0xe4011850d0a3e 0x23741ea84b4805f) (w 0x90c2d38b710b46 0x277c4a383130c96 0x1cdc39687310dbe 0x8c01785671a1a)))) (q (q (q (w 0xf449380470976 0x7443a802d0f76 0x22dc46e402f803e 0x1cb436f82f10626) (w 0x159c3118d0d0e6e 0x249c02384bb0046 0x21d401687bb007a 0xbc2bd801f003a)) (q (w 0x61c0c58a8a8093 0x1b6435786e3024e 0x28ca029ccfb0dba 0x6c43482fd0702) (w 0x24a432c80531122 0x143428a851f11da 0xe4023802f0092 0x1eec01e89270976))) (q (q (w 0x7c00e8875005a 0x1d645828764805b 0x33ec4e4802f8dd6 0x22ac00f85171246) (w 0x7c0174039805a 0x15e4011402f805a 0x196c615403d84a6 0x95c2c885a8808f)) (q (w 0x340c023889116da 0xf040258741007a 0x18841f884191252 0x19243258a690c3e) (w 0x1bac37789c9128e 0x145c491850d120e 0xf601688ab003e 0x2db2017c9c9005d)))))) (q (q (q (q (q (w 0x145c491802f0d2a 0x11e01688ab003e 0x18e42fd85ad1a1d 0x231c02388910cb6) (w 0x22ac00f85171246 0x118a023c2ad005a 0x37428485070aa6 0x29741e6842b0846)) (q (w 0x2ec0b386611732 0x8ec02383971456 0xd9c28b89230a1a 0xf43b288ab0742) (w 0xd8a023c02d003e 0x179402d80d1059e 0x1d64011874f1732 0xdd40b386610c92))) (q (q (w 0xe5c51580bb0c42 0x20c4681804b1252 0xe841418367120e 0x248c017803d0eca) (w 0xb4455801f0a2e 0xab4527402f808e 0xbc016801f0eca 0x7c01e85171246)) (q (w 0x1ec2017c02d1156 0x1f6a01ec5590576 0xf2023c03d0966 0x156402388d5036e) (w 0x11e3438a60807b 0x21e201ec54f0079 0x1f9c4d2849b059e 0x68409f850d032a)))) (q (q (q (w 0x2b9c3a88719064a 0x1c7438b80f10d86 0x23c42ae808b100a 0x1f6c00e85591202) (w 0x111c06b4049807a 0x1ac412c40538d0e 0x1a5a02bc6f30d86 0x176035805b80a6)) (q (w 0xdc56489df1645 0xdb42644067807a 0x19c44388f300d3 0x1ac036c03d0a2e) (w 0x1fb202ec03d00ba 0x12402e806f81e2 0x16a02ec55d0fb6 0x1243ed806b007a))) (q (q (w 0x6a40598ae680b7 0x1c8c3b186c30d62 0x208c3fc88f3157e 0x19e01e851700ce) (w 0x19c450812d1165 0xf43ed801d00b6 0x1bc02e83470092 0x1c7202dc55d0fb6)) (q (w 0x173424b814f00ae 0x1fec451844701e2 0x209c47a88e50aba 0x1f6c00e804900b6) (w 0x482024c555007a 0x4fc44b89a5059e 0x1f9c0ca8b57127e 0x1c740d887190d86))))) (q (q (q (q (w 0x1574045880501ea 0x23c4488883b10f6 0x1564024884d007a 0xf5420383b280af) (w 0x23bc2bd88eb14ee 0x1564426805310da 0xd1c03340538a2e 0x213401e805300da)) (q (w 0x5a029c55904e2 0x5442c0821d1022 0xc942e682c309d6 0x8202dc4470e32) (w 0x33ec36e818d0832 0x208c473886d110e 0x4c43f8402180b6 0x8601087ef0ff2))) (q (q (w 0x21944528325002d 0x16e3f988a1102a 0x17641f8915002d 0x19e1928ac910fa) (w 0x147c5ab80b31729 0x1d8c31186c30d62 0x21b44798abf0c42 0x1872033c0671046)) (q (w 0x19c3f787f914da 0x841a3805b0036 0x213401e827100a6 0x157402b85590092) (w 0x1b0c12c84288043 0x1c7444486eb0d56 0x2440a8814f05e2 0x173430e82710366)))) (q (q (q (w 0x1fec480886f088e 0x209c47a88e50aba 0x124426803d0042 0x292010c5550ab2) (w 0x332c564871d0852 0x3c400e855511ca 0x1fec4808025039a 0x8442680190aba)) (q (w 0x892010c03d0ab2 0x161c38640258716 0x1aa406c81268093 0x11142248419069e) (w 0xfac24b88490ace 0x1ab44ec86eb0e5a 0x54435f891b0e9a 0x22c448888970342))) (q (q (w 0x23c407887c5003a 0x11f44d04053900a 0x24d436a828d06ce 0x14012815f044a) (w 0x1f143f380530322 0x1564470880501e2 0x14e2ae88f1119e 0x224407886b50fd9)) (q (w 0x213401e8c7f0fda 0x1ac34b8a330ab2 0x15e01e802100a6 0x2c7430f844306b1) (w 0x16e28a81430c46 0x894471836705a9 0x1fdc02d87d5004a 0xef400e889f11a6))))))) (q (q (q (q (q (q (w 0x16743f640258322 0x1ac2ac8005004a 0xf4010805300ae 0x9651d85550aba) (w 0x96012801d0679 0x1fc400bc183002d 0x218c408888b0682 0x1cb4221892480a7)) (q (w 0xd63438567006a 0x1afc17789470b09 0x14c3f6893f02a2 0x361434b855910ae) (w 0x94010803d04e2 0x215a029c55d0ab2 0x9545104057804a 0x2f345ab87ec80b7))) (q (q (w 0x1a1c53e84e900b6 0x21342868517073e 0x174403405b8ab2 0x144c28a805b00bb) (w 0x15644268035068e 0x9c46c280570d2e 0x14c2ac8021007a 0x1fca02bc55d004a)) (q (w 0x2054452832b002e 0x157402e40178aba 0x144c28a80170036 0x215c07a8d85006a) (w 0x944268021007a 0x15c02983470ab2 0x642aa8a3b0d2e 0x20200bc54f1476)))) (q (q (q (w 0x111c31080b71786 0x1cb43a789df0a26 0x2f2c24b40198e1a 0x864a389af13b2) (w 0x24e200bc017108d 0x25cc10a402586ce 0x1b0c1d08367189e 0xd634381a50de6)) (q (w 0x222402081510049 0x1cdc2b388e511f2 0x18ac427850d006a 0x5a012c017007a) (w 0x4743be40358dee 0x1062ac83c30022 0x14e443812d1131 0x10402bc323002d))) (q (q (w 0xcb400b81a5004e 0x1dcc2e14041802e 0x8c63f85df11da 0x21340788017007a) (w 0x1dcc68a405b8ab2 0x3c401e805b11d6 0x1060208559109a 0x28ec47681bf1251)) (q (w 0x163c035802518fe 0x1a1c1918385109a 0x16e2ac801708ce 0x159c286884f1231) (w 0x255400b803d0e1a 0x135c47580f1127e 0x1a1c19183851a2a 0x3c402d801708ce))))) (q (q (q (q (w 0x1042a78559109a 0x2b9c0a782588083 0x222c37986c30d62 0x1dcc38e887f1022) (w 0x96202dc0f1006e 0x534357869d0dd6 0x33ec59686dd1392 0x2284436888705a2)) (q (w 0x3c402d882311ce 0x11ec2218b2e80b7 0x31fc43a88ab0326 0x16c07886870046) (w 0x156401e884d0082 0xb3c188885680bb 0x276424b84430c2e 0x18bc01e8687135e))) (q (q (w 0x24fc68a4067802e 0x1ae2ac884d01e2 0x221c1a4806304b1 0x13c41188e710da) (w 0x1ac07881af15ce 0x19dc03386ef0d7e 0x10402d80f100ba 0x13e01e8559109a)) (q (w 0x23ec012870d1251 0x112411585db1156 0x246c4ec872d092e 0x216449f81510d7e) (w 0x213400b803d043e 0x163c37b8a490ab2 0x5c2338687070a 0x1c3448c40258ab2)))) (q (q (q (w 0x24fc48d872d09ae 0xed468a803d11d6 0x1a1c1c280f1004a 0x10402d8467009e) (w 0x5c01e8559109a 0x47414740258a9e 0x156402b832d0022 0x28ca008c017004e)) (q (w 0x69400880418dee 0x460128d0f002e 0x5c11b857b1a35 0x1712027c0111466) (w 0xf2c08480b11266 0xf40118a33009e 0x44435884d002e 0xcfa027cd0f0ab2))) (q (q (w 0x44027823b046a 0x2b9c09f80468023 0x110c24b871d0d86 0x213400b803d0d46) (w 0x1f82023c55910d6 0x359451d88ed0902 0x119c01e80270706 0x177c0ba8c7f0ab2)) (q (w 0xe12027c0170046 0x1a1c02780470082 0x5c0088467004a 0x15542a78d0f0ab2) (w 0x462a7833d112a 0x5c3b98333179d 0x1564426803d0036 0x156400e82710fda)))))) (q (q (q (q (q (w 0x30e2012c0170672 0x11d44448893040a 0xdc38e86c30ee6 0x945108559109a) (w 0x1d7c00e8271007a 0x87c2ac801b002e 0x2222012c0170ebe 0xb3c021404180a6)) (q (w 0x1a1c42b837b06be 0xf401b871d0dbe 0x156400e884d04e2 0x10c19082c08087) (w 0x1dcc573813f0082 0x5c01283390b8a 0xf401b871d0d86 0x4400e884d04e2))) (q (q (w 0x278c38c40438ab2 0x5f451940478ff6 0x10c020813f0e96 0x1b0c023877315ce) (w 0x5c01e80370e3a 0x742ac8271109a 0x5a012c011004a 0x87a01ec0110666)) (q (w 0x9401e87470dee 0x9600880170672 0xf41c280351465 0x9423385590d0e) (w 0x343c2aa855d002e 0xce44fa40258a9e 0x5c2c980e50c82 0x153c2ae80250022)))) (q (q (q (w 0x3ec1434011908e 0x9607d8772802f 0x62a780010021 0x28c0c040118a5a) (w 0x1b2c21b879100f2 0x41f08989096e 0x12dc0518b18806b 0x420f8b5b07c2)) (q (w 0x10609284b6807b 0xa7c1b38035142d 0xf840a881a512fe 0x2fa201ac0010046) (w 0xd418d40438002 0x31fc455804312fe 0x54416d83e10046 0x27645068430806b))) (q (q (w 0x25fc2db86bf080a 0x124a023c001088e 0x21c02183b107aa 0x3dc07c8511008e) (w 0x20c42588773163a 0x8c51d8c7f124e 0x54401a884d088e 0x16e201ac57b144e)) (q (w 0x1eec106838f0636 0x249c42681510b9a 0x8c63f803d1122 0xd41ae83290af6) (w 0x29ca01ac001034a 0x169c547403d871e 0x52c01082c30dde 0x13e42680fb112e))))) (q (q (q (q (w 0x16c35f803d0f55 0x13c20884ab0042 0x104426844701f6 0x220c43f889710c6) (w 0xf6000857b006a 0x39a020c57b0081 0x249c4bc82d101f6 0x54448088b110f6)) (q (w 0xb44318404f888e 0x13f2029c9e50962 0x14c023807f0002 0x13c2238151034a) (w 0x12ac0128856808f 0x10442680470822 0x41f48035007a 0x22ac15c8928804b))) (q (q (w 0x457c8a1a806b 0x1060008a56807b 0x9600080250a59 0x945138c7f0069) (w 0x108c2558b98804b 0xf457d8a1b16fe 0x9434b40358002 0x30a44a48644804b)) (q (w 0x17e42fa82ad0b4e 0x291432240478c42 0x1dbc37989471852 0x11c2e5866d0ee2) (w 0x2562023c62106da 0xffc5ad8c5b0956 0x295c10680b8809f 0x75451d40538002)))) (q (q (q (w 0x7040038ac700a6 0x15e0008025034a 0x15c4518c7f0025 0x7040038ac700a6) (w 0x4e00081a5004a 0x12ac25883ff1099 0x4e0098a32804b 0x1072029c2071775)) (q (w 0x44c1114057827e 0x16e16d800316b6 0x2f6a027c04f10ad 0x584234806503ce) (w 0x199427387e1066a 0x246c3cd85ae80bb 0x18e0a083a30dd6 0x6b40d780f90291))) (q (q (w 0x18a033c2af0546 0x17ec02e82ad06d6 0x192c20c85a707e2 0x12c439b87630d42) (w 0xe941b4806680bb 0x17437986c30742 0x31fc39d892901aa 0xb6c00180690046)) (q (w 0x16c42684b1144e 0x1766c2857b0082 0x20c2031cc7f120d 0x28ec031805d18fe) (w 0x3ec01c405d9466 0x31fc47d88750962 0x174513804f109a 0x2842bd8d850026)))))))) (q (q (q (q (q (q (w 0x22ac2f1873e80bb 0x17602e81f280c7 0x4a033c0011485 0xf1202ec05d0522) (w 0x1ae000860f0246 0x40628a5f0451 0x1494105835080db 0x241aa406f8a46)) (q (w 0x69411f8c130a52 0x71c65781888013 0x32bc31940758382 0x6944e3800900ea) (w 0x260e0805d0026 0x280a03acb650fc1 0x1de009805d0cb2 0x249c03cc0691251))) (q (q (w 0x12ac01185e31122 0x1dc609835516fe 0x1de02e80410026 0x1c2031ca3300c6) (w 0x18c00081c11aba 0x4c205801300ba 0x25f436d40638002 0x84c51382d10b2e)) (q (w 0x215c2558145109a 0x149c06a84cf07ee 0x18c02e80130802 0x98a02eca330002) (w 0x1742964071860e 0x18c42c405d8002 0x1dc524406380ee 0x21c21c8460810f)))) (q (q (q (w 0x434426806301f6 0xa4402e857b00ee 0x1bc03840138026 0x4c0f9405d87fe) (w 0x7045dd40098012 0x260048d0e8027 0x11a031c001086d 0x1212023c001169e)) (q (w 0x1be0008ad50002 0x40d2820d158d 0x1de0008c8480e3 0x942043c20f07b9) (w 0x12ac03b8ad1041e 0x159c0bc8c1a80ef 0xc03680150a1a 0x2c5407483ff0956))) (q (q (w 0x215a00ac00108ae 0x31fc016406d803a 0x12641aa8ba48113 0x219c1ea83b707b6) (w 0x26bc4ec80170486 0x1b407d8b950d7e 0x22e0448a3b109a 0x2c2c63f80751265)) (q (w 0x1d651d806d01f6 0x276400b826b0931 0x3ec03a86bf135e 0x22c044884d00da) (w 0x5c03b8022802f 0xa440448a3b0116 0x15ec0154017944e 0x28ea03ac01d002e))))) (q (q (q (q (w 0x1ac028805d002a 0x69400e801700ea 0x11e40da84e4802b 0xffc2608b1513f6) (w 0x8340b740178002 0x54c04f81c51676 0x224447682d102a2 0x31fc011801d1476)) (q (w 0x1b400081a50082 0x14604480151466 0x41c782090171 0x24a41b98d4680d7) (w 0xfa03ac7e102a2 0x25da01fccf90152 0x213403580fb00ea 0x1c1a03ac8ed1122))) (q (q (w 0x10c53388a7080a 0xf840b181cf12be 0x2244476803f00ea 0x28cc02080231476) (w 0x22463f805110ea 0x97a00ac01d002a 0x1bdc681403f8af6 0x10e1998c7f19f2)) (q (w 0x28ea00ac0151466 0x5400fcc7f003e 0x1d616482d880a3 0xb241bb8c7f1685) (w 0xca416c85711826 0x5407f80010382 0x56028801d1466 0x12fa016c02d11f5)))) (q (q (q (w 0x271c2b8840d07fa 0x21c03e8ad107c6 0x58c03540518002 0x1de0008209049a) (w 0xf41e3842f18b9 0x403e8ad10ae2 0x5600a8d0e807b 0xb203ec0011351)) (q (w 0x12c400c408798fe 0x113419983ca8033 0x31f2044c3390b56 0x4218408b802a) (w 0x2460008434811b 0x27e2049c0010375 0x413d409d8002 0x2860008b1a813f))) (q (q (w 0x1de2052c00113e1 0x42f340a78002 0x2b60008a1a8157 0x3072058c001077d) (w 0x42a440b38002 0x2f60008b7c816b 0x932060c0011971 0x420640c38002)) (q (w 0x2e600080b8818b 0x63a066c0010895 0x436640cf8002 0x356000838e81a3) (w 0x297a030c00100c1 0x42d840d78002 0x376000829281b3 0x1eea000c0010ba9)))))) (q (w 0xf206fc927096a 0x22c0fe803d80a2 0x3865d083f88117 0x1f8200ac0150fd9) (w 0x2244493892905ce 0x1442f1807711da 0x540fe80230652 0x28c0871466)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,968380033428308121),(1,1794187),(2,117660295028871),(3,1761313),(4,136352328269855),(6,98967590600843),(7,623997346814016412033836171378),(8,2072690),(9,15101296673),(10,12953534622),(11,74962293187205210490405014),(12,2535600816706494325583344669311008),(13,139102583791803),(14,1581239),(15,1835041),(16,127243907144467899847467030),(17,46),(18,127001713975385),(19,16711606407),(21,127008761372854),(22,15033966698),(23,36574249271914378788798519),(24,864776900563828769),(25,1044962122311057576),(26,72846082648508155612897312),(27,12618090910408166268950),(28,299616250035522588287112241174),(29,67706487500997274711064609),(30,8892366595150377918624),(31,1121528813870039155),(32,195),(33,136905372786881),(34,16711958710),(35,4888617853993263303116805355560992),(36,37782510941183410327478304),(37,139104395567159),(38,118209782112370),(39,69823804979440135120511035),(40,9150458865003002748983),(41,123709823361169),(42,596754805902705669437358473249),(43,9224385467731911786523),(44,12885426223),(45,8523413695980551815351),(46,8523409192380924444786),(47,1008911880117485601),(48,14832738439),(49,1622158),(50,116561924391106),(51,15503310983),(52,37783396492985339442847776),(53,74961702832842557661651101),(54,1581110),(55,1135043461714329742),(56,72846082540418468168343583),(57,1013416580665778321),(58,8892344060109743456401),(59,1013429775946490013),(60,623958354049103567978265796640),(61,711654513233231905),(62,87971601793169),(64,12618090910408166268998),(65,1008905832937685025),(67,1835201),(68,1121528813870129312),(69,8892366595150377918650),(70,1654982),(71,15100805262),(72,1654926),(73,87971601793166),(78,7932924192900087103622),(79,1532018),(80,1269899),(82,2072763),(83,777500097263769101223275757627),(84,139103724904669),(85,14631510217),(86,14631403718),(87,105563720744993),(88,990912325082046578),(89,87421443252359),(90,9298172442926029996188),(91,19109802627395240610011181250072821792),(92,9150598490337225998488),(93,11807051219845809782816),(94,15101239456),(95,67706930105748257946779681),(96,824246703410618515),(97,1121520015293808797),(98,9150598488137263218840),(99,824246153319178382),(101,1013426477814300832),(102,1139531116342124698),(103,824246153520504977),(104,87421711753363),(105,68010231800598452325449761),(106,123708078530713),(107,1237127),(108,65289927201415416241053834),(110,68009604498690164172914721),(111,103372307846716777690611767),(112,93700273888821609247465497),(121,2072795),(127,15503745206),(134,9150666051479267893363),(141,100615582580842),(157,1121520016837673154),(162,1013429226861772953),(182,7084391982655930638369),(194,1540340479873966102),(204,87971601760401),(231,8892344071654682927264),(236,1441187618846122009),(249,1572928),(255,9187491980132570366109),(268,12655551868601308291104),(279,873791246241448070),(281,873797843311214726),(292,1008911880117420065),(303,1121528813870399670),(306,869298094256513184),(313,1035946124346056851),(315,1135044011470151901),(316,869297544232173725),(318,11544125578),(328,1794162),(336,19647073922272608892665870),(346,869289297358037039),(347,2920951736641185593540425841631257),(364,1085491218274975904),(370,1794235),(372,8892371098751817441474),(378,1747451637511389201),(388,8892375600152152965314),(398,87421510402183),(399,1035930730914562195),(403,1013419880341561501),(404,1139543211976966304),(426,1013431426891710658),(430,1843395),(443,1013431425616593053),(459,1135026959979126877),(462,1139534413803282585),(468,539799892430658722247259643936),(485,9187564043223227007144),(489,10671538315),(507,1013430876867494082),(511,15503917271),(515,103674280907581367764910105),(520,139103724904664),(525,87971601817739),(556,1441187618040782865),(558,120410684416114),(559,1008911879848984609),(561,963886882650996851),(581,132504104575136),(586,1008892088638775327),(591,74960558977053760920043654),(603,1085494518420791472),(617,138554640236747),(622,1445787987375759448),(652,596724881225056973188738842653),(701,1859699),(702,136355079839911),(734,100616052662407),(736,10671579275),(757,284753715308100461477128036381),(775,16846119026),(790,1008893188419747873),(814,1135045109437907059),(861,36573585126071831024336928),(867,104576695600647841765384221),(880,3383611),(890,3187015),(891,136905372786861),(893,869297544030847121),(902,12987070831177367224352),(905,7158178974346951868550),(913,563003285641371677),(921,3514721),(925,80273610948714),(939,123708817064096),(950,37782916774043986778521632),(954,8523233532200489115763),(970,14698143858),(995,1035928531555762319),(1023,9224385467181820387443),(1029,7121258451406152687760),(1031,7932816104309470052406),(1036,136904298913952),(1037,1441187618846146589),(1038,1126002723126460554),(1049,13557293201),(1062,1753174),(1067,1490998),(1069,824250001945419890),(1070,7932924197847889428614),(1081,170978420588576),(1119,225331384312115152915699851293),(1120,127008022716555),(1126,87971601793174),(1161,963853891262038105),(1176,1085473625619013777),(1179,26296534901072137126412319),(1187,3449209),(1197,87421510402187),(1208,12214255663),(1219,968374535870169230),(1229,864778000343957537),(1242,37783211917454912755327005),(1243,123709554942105),(1252,3383607),(1253,4464634531777360658464),(1262,26599578080272879938953242),(1263,3383639),(1269,16779059359),(1278,87421510402190),(1283,3416411),(1292,1035945575462789254),(1298,12482723887),(1299,1523770),(1303,9799024774),(1305,240),(1308,15033172015),(1322,105564995944592),(1331,1134992875118633051),(1336,16175136877),(1355,1013416029702013078),(1358,4464634536726975143968),(1371,136352328163480),(1372,873796744135131270),(1378,106115020226720),(1384,15101264032),(1387,1013412731167121555),(1393,29319661151887798518988831),(1405,15101149382),(1408,136905372786864),(1411,15201202550773226414112),(1433,1085494518957400233),(1450,124528251295933721028591641),(1455,1040455773166420102),(1457,16980385979),(1461,986391685037899935),(1471,15101296856),(1472,963870386017198219),(1482,10551929453568162258958),(1484,8892393559566422908960),(1486,15503450247),(1501,15101296800),(1545,138554640228553),(1549,15503909006),(1561,842273746773524627),(1563,8264857502583775559738),(1569,616566985867709920896671506464),(1581,127558852821207),(1587,1121523315976626323),(1589,103375185313602399407587400),(1605,138003810549920),(1609,10603585566),(1616,1008889886528970839),(1654,6899906541816393212058),(1655,7121285483450149871763),(1660,132506654875817),(1669,80273610948655),(1670,1884207),(1671,230),(1693,16643981359),(1705,1013416029702013070),(1724,16912449583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x73c05c848b0569 0x1e5467c81fd0046 0x540fe8051007a 0x22a00aca33010e) (w 0x21c51980150086 0x56036808706ba 0x4e0e081ff0025 0x2ba01ec1f10185)) (q (w 0x144c62140138026 0x1eec0ec87e08087 0x11fc06d846280a3 0x1b629980cd033a) (w 0x1eec06f80e10c95 0x1f82045c84d1226 0x7ca057c79703ba 0x2464940c3802a))) (q (q (w 0x1b2066c023002a 0xd9c47681eb02ba 0x3d435d80b70f76 0xe4017804f109a) (w 0x44418830d0af6 0x117439d4039924e 0x23b45ce8003014e 0x159c2868515005e)) (q (w 0x1bc430f86e10e66 0xdac40d89cb0dd6 0x249c01280390fc2 0x178c2f28a391122) (w 0x33401180c31a1a 0xfdc0454039803e 0x27244ef89470ba2 0x12ac37586ef09ba)))) (q (q (q (w 0x7c4054841100a2 0xd744488329073a 0x8c0618d0d0bc6 0x34ec5198039019a) (w 0xc3401f40398046 0x343c0088a330072 0x249c01280688073 0x8c2f18a391252)) (q (w 0x343c01c80c3144e 0x2e74007403f803e 0x143430780030162 0x1c8c2b388ed0fc2) (w 0x1bc401287330092 0x224449480bb124e 0x28e464980ff1156 0xe418680230bc6))) (q (q (w 0x343c01f80150012 0xd54023400f803e 0x343c609835d0752 0x224400a88ab1466) (w 0xd201fc0391252 0x13e02e803587c2 0x12ac0a2842709b9 0x22c0fb89b71776)) (q (w 0x277c4a3803f009e 0x1bac37783271392 0x22ac05d8801124e 0x5400480230bc6) (w 0x343c0078c1306ba 0x2ba01fca330072 0xb6419380c500e6 0x8c2f188ab1002))))) (q (q (q (q (w 0x304c01f81c1000e 0x54004800f06ba 0x265198d0f0072 0x10c2bd829111d9) (w 0x97c45588911252 0x8c2f18a39003e 0x2401c830d002a 0x2952007cd0f1466)) (q (w 0x2eec26980910146 0x5437b85fb04ee 0x343c00485ab0072 0x24a004c00f1466) (w 0x31aa007c0970142 0x215a01cc6f513be 0x1e4448403f8012 0x9407980c30bc6))) (q (q (w 0x8c69d8d0f0046 0x5c2f98b988087 0xda00bc11918b6 0x5644fe80e90432) (w 0xe45834037812e 0x33c3cb82f5087a 0x143c3f08037093e 0x213405b84470a2a)) (q (w 0x1dd42bd858f002e 0x30c5198025019a 0x20c44838d0f007e 0x178c02188ed118e) (w 0x28e40118d3b0046 0x3343ca80178046 0x23b40248928806f 0x8c01280591122)))) (q (q (q (w 0x3a40c24025802a 0xe604b83d300c6 0x8c00885e30049 0x34ec01b80171a1e) (w 0x27200bc0231472 0x1344608c1b0132 0x11c6bc40258232 0xd7401180f305d2)) (q (w 0x28cc51380c31a1e 0x101c0404037802e 0xf542f188ed0f76 0x213427083cd015a) (w 0x104425580ab006a 0x30c01b865d073a 0x8c519835d13d6 0xde6878017019a))) (q (q (w 0x216c3b6859914e1 0x25c3cb849f0566 0x10140488afb1066 0x299c3f089290a32) (w 0x289402c85e311da 0x1e546098b9d064e 0xdc0088a3306ba 0x343c0118015007e)) (q (w 0x8c69d8017019a 0x17c08281988023 0x127a00bc1c10492 0x5c060841b0082) (w 0x216a00bc1c10b7a 0xd5424f857d0cba 0x2f404b80cb0612 0x23c60989eb1776)))))) (q (q (q (q (q (w 0x28cc1ae8ad10652 0x70442b85bd002e 0x5468780cd0022 0xcb41e540098012) (w 0x343c008c6f70646 0x265198009007e 0x56012857b18cd 0x2200bc3470011)) (q (w 0x5cc0044025814a 0xfe0ad8008806f 0x22020c1690011 0xd6c004404386fe) (w 0x1263308008808f 0x22026c2e30011 0x27c004404f95ae 0x1665b5800880a3))) (q (q (w 0x2200bc017186d 0x33b4004405d9866 0x1b6677800880d3 0x22039c6fb0011) (w 0xc7c004407984e6 0x22e40e80088103 0x2204bc2e50011 0x24c4004409f96c6)) (q (w 0x1600280088143 0x2200dc01b0011 0x36400440a382da 0x29e13c8008814b) (w 0x5a004c7130011 0x35405c40178146 0x23a051c0070382 0x21cc18940a98422)))) (q (q (q (w 0x240a055c2a90546 0x22c2056c8b315c6 0x205445088a30032 0x1f3a056c0ad126e) (w 0x1e1422388bf040e 0xa8445540af9142 0x2b8c45540b18bc6 0x178c15482a31472)) (q (w 0xac42680fb0162 0x277205dc0230af6 0x2dfc255847900ae 0x18c1aa806507aa) (w 0x12405d8c130ffe 0x213407d80b100fe 0x15e011857b0056 0x178c15482a30159))) (q (q (w 0x2ac0574063909a 0x18c048808f080a 0x2c403f808500ae 0x3ec0128a3304be) (w 0x343c2bd802b109a 0x178c01640578046 0x23b436387e0805b 0x1af42f18a071252)) (q (w 0x17ac3c64063972a 0x2440548777080a 0x1dc031807f010a 0x213402b8097005a) (w 0x94011857b0056 0x25c40118c931a1e 0x44519402d8046 0x460118d0d005a))))) (q (q (q (q (w 0x12400180090115 0x1c3401a8a388013 0x12ac32287610e66 0xffc31088ed0b4e) (w 0x22ac494805b18b6 0x942bd8d0d124e 0x178c008802d003a 0x1cea01aca330046)) (q (w 0xde0018009006e 0x1eec4898053056d 0x1f8460980d506ee 0x111c00c89b51472) (w 0x24a4310803711da 0x20c445588dd004a 0xd40028d0d124e 0x8c00885e31466))) (q (q (w 0x8c649802d003a 0x18b4039803a800b 0xb2419b8ac50382 0x460e0862d092a) (w 0x284053808300a9 0x12008c1c10022 0x14a4051401f803e 0x1c40098bbb1336)) (q (w 0x28cc00281c1003e 0xcc4006809a8027 0x2eec06e807b00c2 0x224035400d8382) (w 0x3468781c1000e 0x1d45dd82c501a6 0x122c00882d9011e 0x140e08a330026)))) (q (q (q (w 0x1e2002c0231926 0x4644ad885d002a 0xc04023400d804e 0x4e06b831c8023) (w 0x1240018ab90115 0x15ec5af8d0c802b 0x12c13e401f8046 0x188402c80031252)) (q (w 0x2dc54e836711da 0x249c258802f0d76 0x21d441888ab04be 0x21342bd8d0d1472) (w 0x17945198005003e 0x1a2001c0230bc6 0x2adc1a2821b04fa 0x17403c824b0272))) (q (q (w 0x233404a880f014a 0x3408c898712b6 0x46c650401f861a 0xe5c49480b70032) (w 0x20c446e88ed004a 0xc00f8a390012 0x8c2f185e5000a 0x1cea001c0050026)) (q (w 0x6600280410b82 0x6404c80671a19 0x1401185e30006 0x117c06880be8007) (w 0x24c01480950492 0x660e0800f119a 0x92402f80b3002d 0x140018019007e))))))) (q (q (q (q (q (w 0x5e0fc807c8007 0x2e02001c0870005 0x744ad800f03ea 0x202c132806c8033) (w 0x7ec03e401f8086 0x8c0158d0c804b 0x244c010402b8af6 0x3d422c89270dde)) (q (w 0x1eec3cb887504be 0x178c5198d0d1156 0x15ec011802b109a 0x860028003004a) (w 0x43455b8a55096d 0x344ad809d0102 0xc012857b0232 0xb2a004c009000a))) (q (q (w 0x343458086f71666 0x942bd80231466 0x42006c0050006 0x92c55b834504fa) (w 0x31c087805d0f8e 0xe2005c00b009a 0x1cec4898b5513be 0x22ac3dd88dd124e)) (q (w 0x3400585e31466 0x1401180210012 0x2400980048013 0x40c0078d0a8013) (w 0x2402781f7119a 0x2600180050046 0xd0a005c0170009 0x3c11782331032)))) (q (q (q (w 0xa40fe801d0222 0xc0028a971aa6 0xcc3298ad0801b 0x322a008c01d0672) (w 0x4450c87570276 0x140fe801b016a 0x22c05c857b0006 0x2e04064801f002a)) (q (w 0x74005800d023e 0x2a5c6a9802903fa 0x342a005c003000a 0x2c02780010032) (w 0x8c54b8d530052 0x1f2000c003000a 0x1400080090382 0xc401e80b88017))) (q (q (w 0x5400580070006 0x70446680930052 0x1e00280010012 0x3c003804f145d) (w 0x70446680930052 0xc00280010012 0xe04f80028003 0x342a003c57b0089)) (q (w 0x17040118007004e 0x1e00280010082 0x342c04c8b9d00dd 0x1042e080231466) (w 0x1c00180050002 0xe1db800180a2 0xc04683b90001 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h40 h55 h59 h61 h87 h92 h95 h103 h117 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3976 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z815,(R u98 Z1841 98),Z2922⟩,⟨⟨Z302,Z4051,Z302,Z302⟩,(R u18 Z1083 18),(R u98 Z2154 98),(R Z3226 u128 128)⟩,⟨⟨Z542,Z4139,Z542,Z542⟩,(R u92 (R u82 Z1325 82) 92),Z2323,Z3641⟩,⟨Z670,Z1530,(R u34 (R u18 Z2557 18) 34),Z3901⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3996,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),Z2966⟩,⟨⟨Z382,Z4069,Z382,Z382⟩,(R u55 Z1136 55),(R Z2217 u123 123),Z3341⟩,⟨⟨Z564,Z4157,Z564,Z564⟩,(R u92 Z1423 92),Z2354,Z3735⟩,⟨Z722,(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z2643 u119 119),Z3918⟩⟩,⟨⟨⟨Z185,Z4016,Z185,Z185⟩,(R u82 (R Z916 u66 66) 82),(R u40 (R Z2034 u39 39) 40),Z3017⟩,⟨⟨(R u65 Z434 65),Z4091,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1224,Z2253,Z3465⟩,⟨Z621,(R u92 Z1442 92),Z2375,Z3799⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),(R u55 Z2704 55),Z3939⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4033 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u92 (R u82 Z998 82) 92),Z2112,(R u127 Z3166 127)⟩,⟨⟨Z497,Z4122,Z497,Z497⟩,Z1271,Z2273,Z3589⟩,⟨Z651,(R Z1497 u95 95),(R u40 Z2446 40),Z3863⟩,⟨Z793,(R u103 Z1789 103),(R u63 (R u55 Z2817 55) 63),(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3981 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,Z819,(R Z1875 u39 39),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z317,Z4056,Z317,Z317⟩,(R u18 Z1095 18),(R u98 Z2161 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨⟨Z546,(R Z4144 u117 117),Z546,Z546⟩,(R u82 Z1332 82),Z2327,Z3668⟩,⟨Z681,Z1535,(R u98 (R u82 Z2583 82) 98),Z3905⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4000,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1949 98),Z2990⟩,⟨⟨(R Z402 u104 104),Z4073,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u55 Z1148 55),(R Z2222 u123 123),Z3417⟩,⟨⟨(R Z590 u28 28),(R Z4161 u117 117),(R Z590 u28 28),(R Z590 u28 28)⟩,(R u92 Z1427 92),Z2359,Z3745⟩,⟨Z735,(R u92 Z1649 92),Z2670,Z3923⟩⟩,⟨⟨⟨Z194,(R Z4020 u87 87),Z194,Z194⟩,Z935,Z2077,(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4095,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1228,Z2257,Z3493⟩,⟨Z630,Z1453,Z2380,Z3816⟩,⟨Z781,(R u98 Z1736 98),(R Z2725 u61 61),(R Z3943 u87 87)⟩⟩,⟨⟨⟨Z249,Z4037,Z249,Z249⟩,(R u82 Z1009 82),Z2117,Z3196⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,Z1282,Z2283,Z3613⟩,⟨Z656,Z1501,Z2468,Z3873⟩,⟨Z797,Z1796,Z2859,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3985,(R u65 Z31 65),(R u65 Z31 65)⟩,Z823,(R Z1903 u117 117),Z2957⟩,⟨⟨Z331,(R Z4060 u117 117),Z331,Z331⟩,(R u82 Z1109 82),Z2174,Z3323⟩,⟨⟨Z551,Z4149,Z551,Z551⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2331,Z3703⟩,⟨Z701,Z1540,(R u55 Z2601 55),Z3910⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4007 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z902 82),(R (R (R u103 Z2005 103) u104 104) u119 119),Z2997⟩,⟨⟨(R u1 Z408 1),Z4077,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1187,Z2229,Z3439⟩,⟨⟨(R u92 Z603 92),Z4165,(R u92 Z603 92),(R u92 Z603 92)⟩,(R u92 Z1432 92),Z2364,Z3760⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2681,Z3929⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4025 u87 87),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z966 u87 87),Z2093,(R u92 Z3113 92)⟩,⟨⟨(R u65 Z452 65),Z4102,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1248,Z2262,Z3553⟩,⟨Z634,(R (R Z1471 u31 31) u61 61),(R u127 Z2418 127),Z3835⟩,⟨Z785,(R u98 Z1742 98),Z2793,Z3947⟩⟩,⟨⟨⟨Z277,Z4043,Z277,Z277⟩,Z1023,(R u34 Z2131 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z519,Z4131,Z519,Z519⟩,(R u18 Z1296 18),(R (R Z2300 u47 47) u61 61),Z3618⟩,⟨Z660,Z1509,(R (R Z2485 u104 104) u128 128),Z3879⟩,⟨Z807,(R u40 (R u34 Z1811 34) 40),(R u40 Z2878 40),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3990,(R u1 Z91 1),(R u1 Z91 1)⟩,Z828,(R u40 (R u34 Z1916 34) 40),(R Z2962 u123 123)⟩,⟨⟨(R u103 Z344 103),Z4064,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u82 Z1119 82),(R (R Z2195 u47 47) u59 59),Z3328⟩,⟨⟨Z557,(R Z4153 u117 117),Z557,Z557⟩,(R u92 Z1375 92),Z2339,Z3719⟩,⟨Z718,Z1546,Z2630,Z3914⟩⟩,⟨⟨⟨Z158,Z4012,Z158,Z158⟩,(R u82 Z909 82),(R (R u103 Z2010 103) u119 119),Z3010⟩,⟨⟨(R u1 Z421 1),Z4083,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1199,Z2241,Z3458⟩,⟨(R u92 Z610 92),(R u92 Z1438 92),Z2369,Z3765⟩,⟨(R Z773 u95 95),(R u98 (R u65 Z1692 65) 98),Z2692,Z3934⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4029 u87 87) u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z982 18),Z2103,(R u127 Z3153 127)⟩,⟨⟨(R Z484 u2 2),Z4117,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1262,Z2268,Z3574⟩,⟨Z646,Z1492,(R u127 (R u103 Z2425 103) 127),Z3858⟩,⟨Z789,(R u103 Z1777 103),(R Z2804 u117 117),Z3952⟩⟩,⟨⟨⟨Z288,Z4047,Z288,Z288⟩,Z1057,(R u98 Z2145 98),Z3213⟩,⟨⟨Z530,Z4135,Z530,Z530⟩,(R u18 Z1308 18),Z2309,Z3633⟩,⟨Z666,Z1516,Z2511,Z3897⟩,⟨Z811,(R u98 Z1828 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3977,(R u65 Z24 65),(R u65 Z24 65)⟩,Z816,(R Z1850 u104 104),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z305,Z4052,Z305,Z305⟩,(R u18 Z1087 18),(R u98 Z2157 98),(R Z3227 u128 128)⟩,⟨⟨Z543,Z4140,Z543,Z543⟩,(R u92 (R u82 Z1328 82) 92),Z2324,Z3642⟩,⟨Z671,Z1532,(R u34 (R u18 Z2560 18) 34),Z3902⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3997,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1937 98),Z2968⟩,⟨⟨Z387,Z4070,Z387,Z387⟩,(R u55 Z1139 55),Z2218,Z3375⟩,⟨⟨Z565,(R Z4158 u117 117),Z565,Z565⟩,(R u92 Z1424 92),Z2356,Z3737⟩,⟨Z723,(R (R Z1630 u31 31) u64 64),(R (R Z2645 u119 119) u123 123),Z3919⟩⟩,⟨⟨⟨Z186,(R Z4017 u87 87),Z186,Z186⟩,Z917,Z2064,Z3071⟩,⟨⟨(R u65 Z437 65),Z4092,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1225,Z2254,Z3467⟩,⟨Z622,(R u92 Z1444 92),Z2377,Z3801⟩,⟨Z778,(R u98 Z1731 98),Z2706,Z3940⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4034,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1000 82),Z2114,(R Z3175 u117 117)⟩,⟨⟨Z498,Z4123,Z498,Z498⟩,Z1273,Z2274,Z3591⟩,⟨Z652,Z1498,Z2448,Z3864⟩,⟨Z794,(R u103 Z1790 103),(R u63 (R u55 Z2821 55) 63),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3982 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,Z820,(R u103 Z1880 103),Z2948⟩,⟨⟨(R Z323 u39 39),Z4057,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u82 Z1103 82),(R u98 Z2163 98),Z3317⟩,⟨⟨Z547,Z4145,Z547,Z547⟩,(R u82 Z1334 82),Z2328,Z3670⟩,⟨Z690,Z1536,(R u98 (R u82 Z2586 82) 98),Z3907⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4004,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z894 18),(R u98 Z1950 98),Z2992⟩,⟨⟨(R Z403 u104 104),(R Z4074 u117 117),(R Z403 u104 104),(R Z403 u104 104)⟩,(R Z1150 u31 31),Z2223,Z3432⟩,⟨⟨(R u92 Z594 92),Z4162,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u92 Z1428 92),Z2361,Z3756⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1656 u95 95) u128 128),Z2678,Z3924⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4021 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,Z952,Z2088,(R (R (R Z3096 u28 28) u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4096,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1229 u87 87),Z2258,Z3495⟩,⟨Z631,Z1464,(R u127 Z2411 127),Z3820⟩,⟨Z782,(R u98 Z1737 98),Z2753,Z3944⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4039,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u92 (R u82 Z1010 82) 92),(R u34 Z2119 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z513,Z4127,Z513,Z513⟩,Z1285,Z2285,Z3614⟩,⟨Z657,Z1503,Z2474,Z3874⟩,⟨Z804,(R u40 (R u34 Z1800 34) 40),(R u55 (R u40 Z2862 40) 55),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3986,(R u65 Z32 65),(R u65 Z32 65)⟩,Z825,Z1905,(R Z2959 u123 123)⟩,⟨⟨(R u103 Z333 103),Z4061,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u82 Z1113 82),(R (R Z2191 u47 47) u59 59),Z3324⟩,⟨⟨Z554,Z4150,Z554,Z554⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2332,Z3706⟩,⟨Z705,Z1541,Z2604,Z3911⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4008 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z903 82),(R (R (R u103 Z2007 103) u104 104) u119 119),Z2998⟩,⟨⟨(R u1 Z411 1),Z4078,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1190,Z2230,Z3445⟩,⟨⟨(R u92 Z605 92),Z4166,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u92 Z1433 92),Z2365,Z3762⟩,⟨Z754,(R u34 (R u1 Z1668 1) 34),Z2682,Z3930⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4026 u87 87),(R u1 Z212 1),(R u1 Z212 1)⟩,Z970,Z2094,(R u92 Z3117 92)⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,Z1251,Z2265,Z3559⟩,⟨Z637,(R (R Z1473 u31 31) u61 61),(R u127 Z2420 127),Z3837⟩,⟨Z786,(R u98 (R Z1745 u66 66) 98),Z2794,Z3948⟩⟩,⟨⟨⟨Z281,Z4044,Z281,Z281⟩,Z1025,(R u34 Z2134 34),Z3209⟩,⟨⟨Z521,Z4132,Z521,Z521⟩,(R u18 Z1297 18),(R (R Z2302 u47 47) u61 61),Z3619⟩,⟨Z663,Z1510,(R (R Z2486 u104 104) u128 128),Z3881⟩,⟨Z808,(R u40 (R u34 Z1812 34) 40),Z2898,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3991,(R u1 Z92 1),(R u1 Z92 1)⟩,Z829,(R u40 (R u34 Z1917 34) 40),Z2963⟩,⟨⟨(R Z347 u87 87),Z4065,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u82 Z1120 82),(R (R Z2196 u47 47) u59 59),Z3333⟩,⟨⟨Z558,Z4154,Z558,Z558⟩,Z1381,Z2341,Z3722⟩,⟨Z719,Z1551,Z2636,Z3915⟩⟩,⟨⟨⟨Z159,Z4013,Z159,Z159⟩,(R u82 Z910 82),(R u40 Z2026 40),Z3013⟩,⟨⟨(R u1 Z423 1),Z4084,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1202,Z2242,Z3460⟩,⟨(R u92 Z611 92),(R u92 Z1439 92),Z2370,Z3767⟩,⟨(R Z774 u95 95),(R u98 (R u65 Z1694 65) 98),Z2697,(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4030 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z983 18),Z2106,(R u127 Z3154 127)⟩,⟨⟨Z486,Z4118,Z486,Z486⟩,Z1264,Z2269,Z3575⟩,⟨Z647,(R Z1494 u95 95),(R u127 Z2427 127),Z3859⟩,⟨Z790,(R u103 Z1778 103),(R u63 (R u55 Z2808 55) 63),Z3953⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4048,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1071 u87 87) u117 117),(R u98 Z2148 98),Z3223⟩,⟨⟨Z531,(R Z4136 u117 117),Z531,Z531⟩,(R u92 (R u82 Z1316 82) 92),Z2315,Z3635⟩,⟨Z667,Z1527,(R Z2537 u117 117),Z3898⟩,⟨Z812,(R u98 Z1829 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3979,(R u65 Z25 65),(R u65 Z25 65)⟩,Z817,Z1852,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z308,Z4054,Z308,Z308⟩,(R u18 Z1089 18),(R u98 Z2158 98),(R Z3229 u128 128)⟩,⟨⟨Z544,Z4142,Z544,Z544⟩,(R u92 (R u82 Z1329 82) 92),Z2325,Z3644⟩,⟨Z674,Z1533,(R u34 (R u18 Z2561 18) 34),Z3903⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3998,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1938 98),Z2978⟩,⟨⟨Z400,Z4071,Z400,Z400⟩,(R u55 Z1142 55),(R Z2219 u123 123),Z3385⟩,⟨⟨Z587,(R Z4159 u117 117),Z587,Z587⟩,(R u92 Z1425 92),Z2357,Z3739⟩,⟨Z724,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2646 u119 119) u123 123),Z3921⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4018 u87 87),(R Z190 u66 66),(R Z190 u66 66)⟩,Z922,Z2065,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4093 u117 117),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1226,Z2255,Z3488⟩,⟨Z625,(R u92 Z1446 92),Z2378,Z3813⟩,⟨Z779,(R u98 Z1732 98),(R u55 Z2712 55),Z3941⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4035,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u92 (R u82 Z1007 82) 92),Z2115,Z3177⟩,⟨⟨(R Z509 u66 66),Z4124,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1274,Z2275,Z3595⟩,⟨Z653,(R Z1499 u95 95),(R u40 Z2450 40),Z3866⟩,⟨Z795,(R u103 Z1791 103),(R u63 (R u55 Z2824 55) 63),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3983,(R u65 Z29 65),(R u65 Z29 65)⟩,Z821,(R u103 Z1882 103),Z2955⟩,⟨⟨Z328,Z4058,Z328,Z328⟩,(R u82 Z1107 82),Z2166,Z3318⟩,⟨⟨Z548,Z4146,Z548,Z548⟩,Z1341,Z2329,Z3691⟩,⟨Z694,Z1538,(R u98 (R u82 Z2587 82) 98),Z3908⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4005,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R Z900 u2 2) 18),(R Z1955 u104 104),Z2994⟩,⟨⟨(R Z404 u104 104),Z4075,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1182,Z2224,Z3434⟩,⟨⟨(R u92 Z597 92),Z4163,(R u92 Z597 92),(R u92 Z597 92)⟩,(R u92 Z1429 92),Z2362,Z3758⟩,⟨(R (R Z748 u31 31) u47 47),Z1659,Z2679,Z3925⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4023 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,Z963,Z2089,Z3111⟩,⟨⟨(R u65 Z449 65),Z4098,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1231 u87 87),Z2259,Z3496⟩,⟨Z632,(R (R Z1469 u31 31) u61 61),(R u127 Z2414 127),Z3823⟩,⟨Z783,(R u98 Z1739 98),Z2755,Z3945⟩⟩,⟨⟨⟨Z275,Z4040,Z275,Z275⟩,(R u92 (R u82 Z1011 82) 92),(R u34 Z2122 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z517,(R Z4128 u117 117),Z517,Z517⟩,Z1286,(R (R Z2297 u47 47) u61 61),Z3615⟩,⟨Z658,Z1504,(R (R Z2482 u104 104) u128 128),Z3875⟩,⟨Z805,(R u34 Z1802 34),(R u55 (R u40 Z2865 40) 55),(R Z3963 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3987,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z826,(R u40 (R u34 Z1906 34) 40),(R Z2960 u123 123)⟩,⟨⟨(R u103 Z335 103),Z4062,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u82 Z1114 82),(R Z2192 u47 47),Z3325⟩,⟨⟨Z555,Z4151,Z555,Z555⟩,(R (R Z1367 u31 31) u59 59),Z2333,Z3716⟩,⟨Z713,Z1542,(R u55 Z2606 55),Z3912⟩⟩,⟨⟨⟨Z139,Z4009,Z139,Z139⟩,(R u82 Z906 82),(R (R (R u103 Z2008 103) u104 104) u119 119),Z3003⟩,⟨⟨(R u1 Z414 1),Z4081,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1191,Z2233,Z3452⟩,⟨⟨(R u92 Z607 92),Z4167,(R u92 Z607 92),(R u92 Z607 92)⟩,(R u92 Z1436 92),Z2367,Z3763⟩,⟨Z755,(R u34 (R u1 Z1669 1) 34),Z2690,Z3931⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4027 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z971 18),Z2096,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z459,Z4115,Z459,Z459⟩,Z1259,Z2266,Z3560⟩,⟨Z643,Z1479,(R u127 (R u103 Z2422 103) 127),Z3848⟩,⟨Z787,Z1746,Z2795,Z3950⟩⟩,⟨⟨⟨Z282,(R Z4045 u117 117),Z282,Z282⟩,Z1038,(R u34 Z2135 34),Z3211⟩,⟨⟨Z522,Z4133,Z522,Z522⟩,(R u18 Z1305 18),Z2303,Z3620⟩,⟨Z664,Z1513,(R (R Z2487 u104 104) u128 128),Z3895⟩,⟨Z809,(R u34 Z1815 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3992,(R u1 Z99 1),(R u1 Z99 1)⟩,Z830,(R u40 (R u34 Z1918 34) 40),(R Z2964 u123 123)⟩,⟨⟨Z353,Z4066,Z353,Z353⟩,(R u82 Z1121 82),Z2200,Z3337⟩,⟨⟨Z560,Z4155,Z560,Z560⟩,(R (R Z1393 u95 95) u123 123),Z2343,Z3724⟩,⟨Z720,Z1552,(R (R Z2641 u119 119) u123 123),Z3916⟩⟩,⟨⟨⟨Z172,Z4014,Z172,Z172⟩,(R u82 Z912 82),(R u40 Z2029 40),Z3015⟩,⟨⟨(R u1 Z424 1),Z4086,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1222,Z2250,Z3462⟩,⟨Z613,(R u92 Z1440 92),Z2371,Z3774⟩,⟨(R Z775 u95 95),(R u98 (R u65 Z1695 65) 98),Z2699,Z3936⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4031 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z986 18),Z2109,(R u127 Z3162 127)⟩,⟨⟨Z491,(R Z4119 u117 117),Z491,Z491⟩,Z1265,Z2270,Z3578⟩,⟨Z648,(R Z1495 u95 95),(R u127 (R u103 Z2428 103) 127),Z3860⟩,⟨Z791,Z1780,(R u63 (R u55 Z2811 55) 63),Z3954⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4049,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1072 u87 87) u117 117),(R u98 Z2151 98),(R Z3224 u128 128)⟩,⟨⟨Z539,Z4137,Z539,Z539⟩,(R u82 Z1319 82),Z2319,Z3637⟩,⟨Z668,Z1528,(R Z2539 u117 117),Z3899⟩,⟨Z813,(R u98 Z1839 98),(R (R Z2911 u104 104) u128 128),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3980,(R u65 Z26 65),(R u65 Z26 65)⟩,Z818,Z1872,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z314,Z4055,Z314,Z314⟩,(R u18 Z1094 18),(R u98 Z2160 98),(R u127 Z3255 127)⟩,⟨⟨Z545,(R Z4143 u117 117),Z545,Z545⟩,(R u82 Z1331 82),Z2326,Z3651⟩,⟨Z678,Z1534,(R u98 (R u82 Z2577 82) 98),Z3904⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3999,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1948 98),Z2989⟩,⟨⟨(R Z401 u104 104),Z4072,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u55 Z1145 55),(R Z2221 u123 123),Z3412⟩,⟨⟨(R Z588 u28 28),(R Z4160 u117 117),(R Z588 u28 28),(R Z588 u28 28)⟩,(R u92 Z1426 92),Z2358,Z3741⟩,⟨Z725,(R u92 Z1643 92),Z2647,(R Z3922 u87 87)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4019 u87 87),(R Z191 u66 66),(R Z191 u66 66)⟩,Z934,Z2076,(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),(R Z4094 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1227,Z2256,Z3491⟩,⟨Z628,Z1447,Z2379,Z3814⟩,⟨Z780,(R u98 Z1735 98),(R u55 Z2716 55),Z3942⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4036,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1008 82),Z2116,Z3195⟩,⟨⟨(R Z510 u66 66),Z4125,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1277,Z2276,Z3596⟩,⟨Z654,Z1500,(R (R Z2458 u47 47) u64 64),Z3868⟩,⟨Z796,Z1792,(R u55 (R Z2829 u39 39) 55),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3984,(R u65 Z30 65),(R u65 Z30 65)⟩,Z822,(R u103 Z1893 103),Z2956⟩,⟨⟨(R u103 Z330 103),Z4059,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u82 Z1108 82),Z2170,Z3321⟩,⟨⟨Z550,Z4148,Z550,Z550⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2330,Z3697⟩,⟨Z695,Z1539,Z2594,Z3909⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4006,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z901 82),(R u103 Z1997 103),Z2995⟩,⟨⟨(R Z405 u104 104),Z4076,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1184,Z2228,Z3437⟩,⟨⟨(R u92 Z599 92),Z4164,(R u92 Z599 92),(R u92 Z599 92)⟩,(R u92 Z1430 92),Z2363,Z3759⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2680,Z3927⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4024 u87 87),(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z964 u87 87),Z2091,(R u92 Z3112 92)⟩,⟨⟨(R u65 Z450 65),Z4100,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1235,Z2261,Z3536⟩,⟨Z633,(R (R Z1470 u31 31) u61 61),(R u127 (R u103 Z2416 103) 127),Z3833⟩,⟨Z784,(R u98 Z1740 98),Z2776,Z3946⟩⟩,⟨⟨⟨Z276,Z4041,Z276,Z276⟩,(R u82 Z1012 82),(R u34 Z2126 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z518,Z4129,Z518,Z518⟩,(R u18 Z1293 18),(R (R Z2299 u47 47) u61 61),Z3616⟩,⟨Z659,Z1507,(R Z2484 u128 128),Z3876⟩,⟨Z806,(R u40 (R u34 Z1810 34) 40),(R u55 (R u40 Z2869 40) 55),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3988,(R u1 Z89 1),(R u1 Z89 1)⟩,Z827,(R u34 Z1911 34),(R Z2961 u123 123)⟩,⟨⟨(R u103 Z341 103),Z4063,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u82 Z1115 82),(R (R Z2193 u47 47) u59 59),Z3327⟩,⟨⟨Z556,Z4152,Z556,Z556⟩,(R u92 Z1370 92),Z2335,Z3718⟩,⟨Z715,Z1545,Z2623,(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z146,Z4010,Z146,Z146⟩,(R u82 Z907 82),(R (R (R u103 Z2009 103) u104 104) u119 119),Z3004⟩,⟨⟨(R u1 Z417 1),Z4082,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1192,Z2236,Z3456⟩,⟨(R u92 Z608 92),(R u92 Z1437 92),Z2368,Z3764⟩,⟨Z772,(R u98 (R u65 Z1689 65) 98),Z2691,Z3933⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4028 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z974 18),Z2102,(R u127 Z3151 127)⟩,⟨⟨Z460,Z4116,Z460,Z460⟩,Z1260,Z2267,Z3572⟩,⟨Z645,Z1482,(R u127 Z2424 127),Z3854⟩,⟨Z788,(R Z1769 u39 39),(R Z2802 u117 117),Z3951⟩⟩,⟨⟨⟨Z287,Z4046,Z287,Z287⟩,Z1043,(R u34 Z2137 34),Z3212⟩,⟨⟨Z525,Z4134,Z525,Z525⟩,(R u18 Z1306 18),Z2306,Z3632⟩,⟨Z665,Z1515,Z2488,Z3896⟩,⟨Z810,(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3995,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1924 34),Z2965⟩,⟨⟨(R u40 Z363 40),Z4068,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u55 Z1133 55),Z2211,Z3339⟩,⟨⟨Z562,Z4156,Z562,Z562⟩,(R u92 Z1421 92),Z2345,Z3733⟩,⟨Z721,Z1606,(R (R Z2642 u119 119) u123 123),Z3917⟩⟩,⟨⟨⟨Z176,Z4015,Z176,Z176⟩,(R u82 Z914 82),(R u40 Z2031 40),Z3016⟩,⟨⟨(R u1 Z426 1),Z4090,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1223,Z2252,Z3463⟩,⟨Z618,(R u92 Z1441 92),Z2374,Z3793⟩,⟨(R Z776 u95 95),(R u34 Z1719 34),(R u55 Z2703 55),Z3938⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4032 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z997 82),Z2111,(R u127 Z3163 127)⟩,⟨⟨Z492,Z4120,Z492,Z492⟩,Z1268,Z2271,Z3579⟩,⟨Z650,(R Z1496 u95 95),Z2435,Z3861⟩,⟨Z792,Z1781,(R u63 (R u55 Z2815 55) 63),Z3955⟩⟩,⟨⟨⟨Z300,Z4050,Z300,Z300⟩,Z1076,(R u98 Z2152 98),(R Z3225 u128 128)⟩,⟨⟨Z541,Z4138,Z541,Z541⟩,(R u82 Z1323 82),Z2320,Z3639⟩,⟨Z669,Z1529,(R u34 (R u18 Z2551 18) 34),(R Z3900 u87 87)⟩,⟨Z814,(R u98 Z1840 98),Z2912,Z3975⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
