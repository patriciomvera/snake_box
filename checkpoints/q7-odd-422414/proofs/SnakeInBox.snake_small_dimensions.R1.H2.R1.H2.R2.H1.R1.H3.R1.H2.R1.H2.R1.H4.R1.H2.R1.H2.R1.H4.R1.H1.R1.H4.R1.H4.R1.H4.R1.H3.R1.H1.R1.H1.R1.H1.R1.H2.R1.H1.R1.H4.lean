import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 66524279136281) (lf 121510733389981) (lf 3318163)) (node (lf 119309428007061) (lf 56630687883271) (lf 1925227) (lf 83572547584016)) (node (lf 56628540153895) (lf 1712209) (lf 139104664576213) (lf 1753174)) (node (lf 1360121175480811558) (lf 118761685926038) (lf 3473695) (lf 1360121175480811558))) (node (node (lf 13892968607) (lf 33539064487963) (lf 1585320401457348688) (lf 3211625)) (node (lf 120407194837147) (lf 7047159881) (lf 68727060930667) (lf 102264782405656)) (node (lf 3825541159) (lf 132505178595533) (lf 16712016057) (lf 136353267253326)) (node (lf 63225610018867) (lf 123709622509781) (lf 3506479) (lf 63225610018867))) (node (node (lf 1728663) (lf 1548349) (lf 1892455) (lf 3506545)) (node (lf 1302559) (lf 58829979607051) (lf 1135039063399170220) (lf 123155772080156)) (node (lf 58827026571307) (lf 133605361361107) (lf 139104127525053) (lf 131956428636256)) (node (lf 4094074931) (lf 50033349713947) (lf 3178821) (lf 4094074931))) (node (node (lf 12282175639) (lf 4228341807) (lf 66528037642343) (lf 3539321)) (node (lf 10537345169) (lf 7315628109) (lf 134706483716275) (lf 1490998)) (node (lf 1417261) (lf 16443449557) (lf 3326211) (lf 1417261)) (node (lf 30239992635415) (lf 68725718605909) (lf 3162451) (lf 30239992635415)))) (node (node (node (lf 4765048839) (lf 101717107974297) (lf 6510338139) (lf 3490145)) (node (lf 17044376608779) (lf 118211393167559) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 56628540137479) (lf 62127843434569) (lf 1135041812513849524) (lf 1917034)) (node (lf 1450033) (lf 1777753) (lf 3195173) (lf 1450033))) (node (node (lf 1187857) (lf 11584834534455804051498) (lf 1843421) (lf 3391851)) (node (lf 12550660251) (lf 15638012103) (lf 68727060930637) (lf 119856968712216)) (node (lf 7046897705) (lf 114912858284177) (lf 2072701) (lf 128657222615126)) (node (lf 102816619602099) (lf 136904298930391) (lf 3326259) (lf 102816619602099))) (node (node (lf 945853788618670228) (lf 68723570860077) (lf 1612345848116297798) (lf 3424627)) (node (lf 10551960982613777399830) (lf 129206509478091) (lf 1657386792527921200) (lf 100066161770526)) (node (lf 58827026554891) (lf 16309215443) (lf 2072817) (lf 131956831289446)) (node (lf 7852236853) (lf 12765570287405265141786) (lf 3342661) (lf 7852236853))) (node (node (lf 118209782161559) (lf 4228243487) (lf 66527500754985) (lf 3391869)) (node (lf 86871888822416) (lf 14832771277) (lf 133605831098546) (lf 123157516910646)) (node (lf 7315267629) (lf 9003002018649834406036) (lf 3482023) (lf 7315267629)) (node (lf 11437260579116744491030) (lf 53332555767837) (lf 3408215) (lf 11437260579116744491030)))) (node (node (node (lf 5033385995) (lf 136901614297241) (lf 6376087639) (lf 3260771)) (node (lf 50031738724379) (lf 117661570236615) (lf 130307900334251) (lf 123154966773776)) (node (lf 127005338443943) (lf 62128917192781) (lf 1693419988130267224) (lf 2064508)) (node (lf 62125695688721) (lf 53332287348761) (lf 3211559) (lf 62125695688721))) (node (node (lf 1187977) (lf 103916399648939) (lf 63229100089443) (lf 3539307)) (node (lf 1286173) (lf 15638143177) (lf 139104396091627) (lf 136349643374616)) (node (lf 15637749927) (lf 63228026200147) (lf 1711436585662906428) (lf 123159932829786)) (node (lf 133603213615283) (lf 136903762043033) (lf 3522871) (lf 133603213615283))) (node (node (lf 30238650343447) (lf 103916399665309) (lf 128108608643271) (lf 3277173)) (node (lf 1302683) (lf 128656686547147) (lf 1990771) (lf 119857371365406)) (node (lf 10994736881380184383498) (lf 7852433491) (lf 1974497) (lf 136355146301546)) (node (lf 12685090997) (lf 120960977617050) (lf 3162443) (lf 12685090997))) (node (node (lf 118209782210711) (lf 1745097) (lf 132506789404873) (lf 3539325)) (node (lf 160532187676712) (lf 12322848423588720623686) (lf 66528306159669) (lf 136351656640566)) (node (lf 15906218155) (lf 48934106488855) (lf 3408145) (lf 15906218155)) (node (lf 828762948696850582) (lf 105181121517887267174711324) (lf 3539287) (lf 828762948696850582)))) (node (node (node (lf 112161729937549) (lf 1116994424628740248) (lf 6376054815) (lf 3408231)) (node (lf 10404224882845128286218) (lf 5436416071) (lf 129758144512170) (lf 136349106503696)) (node (lf 126455515512999) (lf 53331750363153) (lf 16712114393) (lf 126457662455886)) (node (lf 97318524493969) (lf 66526963769417) (lf 3326251) (lf 97318524493969))) (node (node (lf 1466517) (lf 103366643826842) (lf 133606435250403) (lf 3375473)) (node (lf 12684861595) (lf 58829979623499) (lf 139104127639725) (lf 1277980)) (node (lf 15637881001) (lf 1522279352254496851) (lf 16980549821) (lf 136354072559706)) (node (lf 16308953267) (lf 9150593986187708924056) (lf 3506491) (lf 16308953267))) (node (node (lf 30238650327047) (lf 139100906021021) (lf 1044962122311188646) (lf 3408249)) (node (lf 15100797085) (lf 6241755211) (lf 1666395641519816754) (lf 131951999451166)) (node (lf 129205167055019) (lf 14564368595) (lf 3195139) (lf 138554706460786)) (node (lf 16443220149) (lf 53332555817045) (lf 3440975) (lf 16443220149))) (node (node (lf 10330573028832560988180) (lf 47834058006599) (lf 128108608430249) (lf 3441023)) (node (lf 12081004712) (lf 14027448523) (lf 13724918087124272185396) (lf 123157785346106)) (node (lf 1433647) (lf 12617996332616565440534) (lf 3244315) (lf 1433647)) (node (lf 100617260679318) (lf 123709890977949) (lf 3473755) (lf 100617260679318))))) (node (node (node (node (lf 2617319431) (lf 66524279119897) (lf 139103053766813) (lf 3375457)) (node (lf 14564139161) (lf 12027664488512367419398) (lf 59930565173323) (lf 85771570872336)) (node (lf 30239724199943) (lf 53331750412365) (lf 139104664576181) (lf 1785946)) (node (lf 11879702695) (lf 972895731106496662) (lf 3490079) (lf 11879702695))) (node (node (lf 11678236816) (lf 33539064422427) (lf 1585320401457315920) (lf 3309929)) (node (lf 12550643867) (lf 5973286921) (lf 62129722712141) (lf 1245208)) (node (lf 7046766631) (lf 114912858316945) (lf 16711884985) (lf 138552290541646)) (node (lf 63225878454323) (lf 136903762043093) (lf 3522863) (lf 63225878454323))) (node (node (lf 1466523) (lf 33539064504349) (lf 57731273482311) (lf 3539313)) (node (lf 34636696870935) (lf 12175256455500821782538) (lf 1974385) (lf 131951865233436)) (node (lf 58827831877675) (lf 14698586323) (lf 778303) (lf 136354475212896)) (node (lf 7852171315) (lf 12765570287955625001034) (lf 3195205) (lf 7852171315))) (node (node (lf 14429659287) (lf 4228341791) (lf 62129454243913) (lf 3187075)) (node (lf 15100780697) (lf 14832738507) (lf 134156727894226) (lf 113261912113206)) (node (lf 3288703019) (lf 14564368533) (lf 3350935) (lf 3288703019)) (node (lf 11437260579666835947558) (lf 68725718605901) (lf 3277139) (lf 11437260579666835947558)))) (node (node (node (lf 109962438246537) (lf 136901614297269) (lf 6510338135) (lf 3514795)) (node (lf 32437673631771) (lf 127007486189767) (lf 1630362445917470762) (lf 1179664)) (node (lf 10847144907794660253702) (lf 62128917192783) (lf 1135043461982617780) (lf 1966192)) (node (lf 26941189365777) (lf 53332287348821) (lf 3260709) (lf 26941189365777))) (node (node (lf 1225023080250834952) (lf 11584834534455804051482) (lf 1843417) (lf 3441003)) (node (lf 14698143899) (lf 13490512009) (lf 68727060930605) (lf 123155503644696)) (node (lf 11879653543) (lf 123709085573265) (lf 68727329366109) (lf 131955757547606)) (node (lf 12282405043) (lf 123709622509721) (lf 3359031) (lf 12282405043))) (node (node (lf 954862087519273109) (lf 68723570860061) (lf 1612345848116297766) (lf 3473779)) (node (lf 1288081174635470874) (lf 129207314784459) (lf 1657386792527724592) (lf 102265185058846)) (node (lf 58827831861259) (lf 16309248211) (lf 2072801) (lf 136354877866086)) (node (lf 12416622771) (lf 121510733439179) (lf 3162439) (lf 12416622771))) (node (node (lf 12282224791) (lf 630857) (lf 66528037642281) (lf 3416479)) (node (lf 123155906789528) (lf 15906611405) (lf 2007157) (lf 126456051843126)) (node (lf 7315365933) (lf 1761367) (lf 3514795) (lf 7315365933)) (node (lf 101717107957927) (lf 68725987057741) (lf 3424599) (lf 101717107957927)))) (node (node (node (lf 5033517067) (lf 136901614280857) (lf 6376087631) (lf 3309923)) (node (lf 32437673615371) (lf 126457663258823) (lf 130307900137643) (lf 126453501706256)) (node (lf 127005875314855) (lf 53331750395921) (lf 1693419988130267192) (lf 117661569302606)) (node (lf 62125695639569) (lf 66526426882073) (lf 3326247) (lf 62125695639569))) (node (node (lf 14026940553) (lf 102816351084699) (lf 194620672491619) (lf 3244397)) (node (lf 33537051025429) (lf 15638012041) (lf 132507057873101) (lf 138548666662936)) (node (lf 12416589993) (lf 63228026216531) (lf 1711436585126035516) (lf 126458467762266)) (node (lf 16308936883) (lf 123709622493337) (lf 3211577) (lf 16308936883))) (node (node (lf 47830836387863) (lf 139100906021045) (lf 127008828350631) (lf 3309941)) (node (lf 1302679) (lf 128657491853515) (lf 64329148424243) (lf 123155906297886)) (node (lf 102816082665643) (lf 6241853525) (lf 138555110064352) (lf 138554169589866)) (node (lf 12416622741) (lf 120960977551514) (lf 3342667) (lf 12416622741))) (node (node (lf 1253401) (lf 1745101) (lf 132506789404841) (lf 3359103)) (node (lf 1417385) (lf 1504253957957607498) (lf 68727329415253) (lf 138550679928886)) (node (lf 12685025453) (lf 12617996333166656897094) (lf 3490065) (lf 12685025453)) (node (lf 101167352135846) (lf 123709890978005) (lf 3211609) (lf 101167352135846)))) (node (node (node (lf 11745353873) (lf 1116994424628641944) (lf 6375989279) (lf 3424615)) (node (lf 10404369013426366930954) (lf 5973286983) (lf 129758144315562) (lf 138548129792016)) (node (lf 126456052383911) (lf 62127843385361) (lf 16712114361) (lf 128656685744206)) (node (lf 132503030849705) (lf 66526963769369) (lf 3359023) (lf 132503030849705))) (node (node (lf 1728661) (lf 103366643761306) (lf 15705358563) (lf 3441009)) (node (lf 12684861589) (lf 58829979639883) (lf 130307900154029) (lf 113260167282716)) (node (lf 8560118009301034123400) (lf 120410953392339) (lf 16980484285) (lf 138553095848026)) (node (lf 16308986035) (lf 1794139) (lf 3522875) (lf 16308986035))) (node (node (lf 47830836371463) (lf 1135011022429913244) (lf 127558852591782) (lf 3424633)) (node (lf 10671562897) (lf 7315497035) (lf 1666395641519685682) (lf 136350046027806)) (node (lf 102266259734699) (lf 14832804051) (lf 3227907) (lf 138555109113976)) (node (lf 1499191) (lf 53332555817037) (lf 3457359) (lf 1499191))) (node (node (lf 12416393367) (lf 56630687948871) (lf 132506789159081) (lf 3473791)) (node (lf 1368103) (lf 14027448519) (lf 13724936101522781667380) (lf 131953878499386)) (node (lf 11142112670088899674150) (lf 119311441748167) (lf 3359007) (lf 11142112670088899674150)) (node (lf 1515577) (lf 139103053766869) (lf 3490139) (lf 1515577))))) (node (node (node (node (lf 2617434119) (lf 66524279021593) (lf 9298167940976811344076) (lf 3408225)) (node (lf 7969822186296669536392) (lf 12027736546106405347334) (lf 59930564976683) (lf 86871082516496)) (node (lf 56628540203047) (lf 62127843434573) (lf 134706483601589) (lf 1835104)) (node (lf 11745452199) (lf 118761685827734) (lf 3522847) (lf 11745452199))) (node (node (lf 13825720464) (lf 34638576115755) (lf 1585320401323098192) (lf 3342697)) (node (lf 14698127515) (lf 14027399367) (lf 68726792478797) (lf 113259898847256)) (node (lf 3825606697) (lf 123709085573321) (lf 136904835801273) (lf 119861129461846)) (node (lf 63225878470707) (lf 119311441764505) (lf 3277107) (lf 63225878470707))) (node (node (lf 1728667) (lf 68723570860085) (lf 57731273482279) (lf 3359091)) (node (lf 1288063580369010710) (lf 12175328513094859710474) (lf 62129722695729) (lf 136349911810076)) (node (lf 32438747488267) (lf 133605361377491) (lf 25636356158) (lf 138553498501216)) (node (lf 4094107701) (lf 12765570287955625000986) (lf 3227973) (lf 4094107701))) (node (node (lf 100615985504407) (lf 4228309039) (lf 62129454243881) (lf 3219847)) (node (lf 15100780689) (lf 15906480331) (lf 134156727894194) (lf 117659958689846)) (node (lf 4094009387) (lf 16443482325) (lf 3416479) (lf 4094009387)) (node (lf 11437260579666835947542) (lf 68725718605853) (lf 3342675) (lf 11437260579666835947542)))) (node (node (node (lf 2885787659) (lf 101717107875993) (lf 6510338127) (lf 3539297)) (node (lf 50029859676187) (lf 127008023060679) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 10847144912192706764806) (lf 53331750412305) (lf 2039929) (lf 1982578)) (node (lf 62125695688749) (lf 53332287348809) (lf 3309861) (lf 62125695688749))) (node (node (lf 1225023082331250700) (lf 11584834534455803985946) (lf 1843409) (lf 3457387)) (node (lf 120409073901723) (lf 14564335817) (lf 13429734148749316948012) (lf 126454038577176)) (node (lf 12416524455) (lf 1728595) (lf 1711436585663037532) (lf 136353804124246)) (node (lf 133602945179827) (lf 136903762043081) (lf 3424567) (lf 133602945179827))) (node (node (lf 1237015) (lf 68723570810909) (lf 1612345848116068390) (lf 3506547)) (node (lf 1288081174635470870) (lf 129207314800843) (lf 1657386792259289136) (lf 1294366)) (node (lf 10994520702001000833034) (lf 5973385299) (lf 2040049) (lf 138553901154406)) (node (lf 12685058227) (lf 120960977617098) (lf 3211591) (lf 12685058227))) (node (node (lf 14429708439) (lf 178126521466952) (lf 13282160193960348811304) (lf 3441021)) (node (lf 123155906789520) (lf 1695823) (lf 68727597867123) (lf 128655075131446)) (node (lf 11879686315) (lf 48934106587207) (lf 3547567) (lf 11879686315)) (node (lf 101717107957911) (lf 53332555702301) (lf 3473751) (lf 101717107957911)))) (node (node (node (lf 15944059559947) (lf 136901614182553) (lf 6376087583) (lf 3342691)) (node (lf 50029859659787) (lf 126458200129735) (lf 129207851638955) (lf 128652524994576)) (node (lf 127005875364007) (lf 62127843418129) (lf 1693419988130136120) (lf 119860592590926)) (node (lf 97318524526737) (lf 66526963769429) (lf 3162411) (lf 97318524526737))) (node (node (lf 1450129) (lf 846779546229620890) (lf 194621209362531) (lf 3309933)) (node (lf 51129237069837) (lf 1663051) (lf 132507057873069) (lf 86871887822876)) (node (lf 11879653513) (lf 1522266157846528083) (lf 16980549869) (lf 128657491050586)) (node (lf 12550856883) (lf 123709622395033) (lf 3359035) (lf 12550856883))) (node (node (lf 47830433718279) (lf 103916399599773) (lf 127558852821190) (lf 3252619)) (node (lf 10671595673) (lf 1679437) (lf 63228563054643) (lf 126454441230366)) (node (lf 129204361732267) (lf 7852466261) (lf 3162371) (lf 136355548954736)) (node (lf 16443187381) (lf 120410617757850) (lf 3359055) (lf 16443187381))) (node (node (lf 31337759301641) (lf 14228750536) (lf 136904835915977) (lf 3383707)) (node (lf 1482921) (lf 1504253957957607494) (lf 68727329415221) (lf 1523770)) (node (lf 15906250925) (lf 12617996333166656897046) (lf 3522833) (lf 15906250925)) (node (lf 101167352135830) (lf 123709890977997) (lf 3359067) (lf 101167352135830)))) (node (node (node (lf 13892837521) (lf 1116994424494424216) (lf 1843297) (lf 3457383)) (node (lf 10671595675) (lf 5973352521) (lf 129207784521898) (lf 86871619387416)) (node (lf 126456052433063) (lf 62128917192721) (lf 136905641107641) (lf 131955220676686)) (node (lf 1466419) (lf 66526426767385) (lf 3408175) (lf 1466419))) (node (node (lf 1269911) (lf 846779546229620890) (lf 16242229475) (lf 3457393)) (node (lf 14832607389) (lf 50033081278475) (lf 132507057627309) (lf 117658213859356)) (node (lf 1400875) (lf 133605092925651) (lf 16980353213) (lf 126458870415456)) (node (lf 1482805) (lf 51133398278171) (lf 3350935) (lf 1482805))) (node (node (lf 47832447049751) (lf 1135011022027194524) (lf 127008761233574) (lf 3449251)) (node (lf 15100797081) (lf 6241787981) (lf 1666395090623021106) (lf 138549069316126)) (node (lf 128654538801323) (lf 16443416787) (lf 3260675) (lf 128654538801323)) (node (lf 31339772796951) (lf 68725987057755) (lf 3490127) (lf 31339772796951))) (node (node (lf 12416393365) (lf 47834057990151) (lf 1117020816129196200) (lf 3506559)) (node (lf 30239724216359) (lf 13893198023) (lf 139104933028083) (lf 136351925076026)) (node (lf 1360121175547961386) (lf 118761685926086) (lf 3408159) (lf 1360121175547961386)) (node (lf 66524279136309) (lf 121510733455517) (lf 3539291) (lf 66524279136309))))) (node (node (node (node (lf 4764917767) (lf 11511025036863824265240) (lf 9298167940976408625308) (lf 3440993)) (node (lf 1269787) (lf 12027736550504451858438) (lf 58830516477995) (lf 100065222246416)) (node (lf 56628003266567) (lf 53331750412361) (lf 136905641074869) (lf 1884262)) (node (lf 96768768688294) (lf 118211594469526) (lf 3178789) (lf 96768768688294))) (node (node (lf 13825851536) (lf 32439015923739) (lf 15101305049) (lf 3359083)) (node (lf 120409073885339) (lf 14564270279) (lf 68726792478765) (lf 117657945423896)) (node (lf 7046832169) (lf 132505178595529) (lf 1121530463204868280) (lf 123159664394326)) (node (lf 1378133375436881971) (lf 123709622509769) (lf 3309875) (lf 1378133375436881971))) (node (node (lf 1728691) (lf 33539064438813) (lf 57731273252903) (lf 3391859)) (node (lf 1288081172555055126) (lf 120410416455883) (lf 1657386792527921232) (lf 138548935098396)) (node (lf 58827831894059) (lf 14698602707) (lf 2072825) (lf 128658296356966)) (node (lf 7852204085) (lf 12765570287955624935450) (lf 3293509) (lf 7852204085))) (node (node (lf 118208171548823) (lf 4228309023) (lf 66527500755017) (lf 3375485)) (node (lf 15100747921) (lf 13758980237) (lf 134156727763122) (lf 119858981978166)) (node (lf 7315234859) (lf 16443416725) (lf 3449251) (lf 7315234859)) (node (lf 11437260579666835849238) (lf 68725987057749) (lf 3359063) (lf 11437260579666835849238)))) (node (node (node (lf 2885902347) (lf 136901614297257) (lf 6510338079) (lf 3162467)) (node (lf 32437539397643) (lf 127008023109831) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 100617059377319) (lf 62127843434513) (lf 66528306077785) (lf 2031736)) (node (lf 62125695688745) (lf 66526963769431) (lf 3326245) (lf 62125695688745))) (node (node (lf 1225023082331250696) (lf 11584834533905444192282) (lf 1859683) (lf 3506539)) (node (lf 14698373275) (lf 15638077641) (lf 13429788191944845393964) (lf 131951596797976)) (node (lf 11342766217) (lf 63227757764691) (lf 1711436585663037500) (lf 138552827412566)) (node (lf 12550840499) (lf 119311441666201) (lf 3506487) (lf 12550840499))) (node (node (lf 17044108140551) (lf 68723570745373) (lf 1612345298024710182) (lf 3539315)) (node (lf 10671579287) (lf 119860593524939) (lf 1085497268139327664) (lf 113260301500446)) (node (lf 10994736874783114616842) (lf 6241820755) (lf 2040033) (lf 131957099724906)) (node (lf 16443154611) (lf 990912328639266970) (lf 3342663) (lf 16443154611))) (node (node (lf 14429905047) (lf 1679561) (lf 13282196226605859799080) (lf 3506557)) (node (lf 123155772539024) (lf 44535523139655) (lf 66528306159701) (lf 131953610063926)) (node (lf 12684992683) (lf 48934106587159) (lf 3383707) (lf 12684992683)) (node (lf 101717107859607) (lf 68725987057693) (lf 3490135) (lf 101717107859607)))) (node (node (node (lf 24740957921293) (lf 1116994424628740264) (lf 6376054863) (lf 3359079)) (node (lf 50031738740763) (lf 1646665) (lf 129758144512202) (lf 131951059927056)) (node (lf 100067236446375) (lf 62128917192777) (lf 1693419987324829752) (lf 123159127523406)) (node (lf 132503030849709) (lf 66526426865689) (lf 3309867) (lf 132503030849709))) (node (node (lf 1237141) (lf 103366643826858) (lf 194621209395299) (lf 3285391)) (node (lf 51131384569883) (lf 50033081294923) (lf 139104127639757) (lf 100066027552796)) (node (lf 15637815465) (lf 1522279351986061395) (lf 16980549853) (lf 131956025983066)) (node (lf 133603213631667) (lf 9150593986187843240136) (lf 3391803) (lf 133603213631667))) (node (node (lf 47832447000599) (lf 139100906021037) (lf 127558852821158) (lf 3375481)) (node (lf 10671595665) (lf 5436448843) (lf 1666395641519816786) (lf 128653464518686)) (node (lf 129205167038635) (lf 7852499029) (lf 3187075) (lf 138554572243056)) (node (lf 12685058197) (lf 1810525) (lf 3408207) (lf 12685058197))) (node (node (lf 48932092846103) (lf 1630279) (lf 136904835915945) (lf 3408255)) (node (lf 1482925) (lf 1504253957890457670) (lf 68727597867061) (lf 113262180548666)) (node (lf 15906349229) (lf 12617996333166656798742) (lf 3522841) (lf 15906349229)) (node (lf 101167352037526) (lf 139103322218715) (lf 3391835) (lf 101167352037526)))) (node (node (node (lf 13892968593) (lf 1531963) (lf 1585320401457348696) (lf 3178857)) (node (lf 102815008792731) (lf 7047094345) (lf 1941613) (lf 100065759117336)) (node (lf 3288670247) (lf 123709085573325) (lf 16712016089) (lf 133054732320846)) (node (lf 32439284441139) (lf 103972048106303450790821912) (lf 3457327) (lf 32439284441139))) (node (node (lf 1466519) (lf 102816283967642) (lf 16242262243) (lf 3482023)) (node (lf 8117414155484147122316) (lf 58829174300683) (lf 1135037413930401964) (lf 119857237147676)) (node (lf 32438747504683) (lf 14430150867) (lf 139104664395965) (lf 128657893703776)) (node (lf 3825639475) (lf 51133398212635) (lf 3547567) (lf 3825639475))) (node (node (lf 10671562903) (lf 4228341815) (lf 1908841) (lf 3506553)) (node (lf 15100797073) (lf 7315529805) (lf 134706483716307) (lf 1425454)) (node (lf 128655344107691) (lf 14832836821) (lf 3293443) (lf 128655344107691)) (node (lf 31339772698647) (lf 53332555816989) (lf 3539279) (lf 31339772698647))) (node (node (lf 14563877013) (lf 56630151012359) (lf 1117024664621220008) (lf 3539327)) (node (lf 56628003282983) (lf 114363102478534) (lf 136905641320629) (lf 1687630)) (node (lf 1360121175547961382) (lf 972895731106496662) (lf 3440927) (lf 1360121175547961382)) (node (lf 66524279136297) (lf 139103053766861) (lf 3244381) (lf 66524279136297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b7a3aec34506f9 0xbc23afc68b0322 0x9d23b0c30b081a 0xd241be4763855a) (w 0xb2413a82890ecb 0x112413b837c8ecf 0x1d9c24b842f09be 0x140429a87090e02)) (q (w 0x1dae3af84cc8ed3 0x15ea30bc6750c2d 0xe6c357457b8cea 0x8e23b6c7550e82) (w 0x21c11c476f807a 0x1dce32e865a8ee3 0x18ee32d865d0c75 0x1d923bac43908a9))) (q (q (w 0x18c1c347658562 0x1de61d782748eef 0x137c24b82c90ece 0x1d9e28085350eee) (w 0x196c3bbc65d0c0d 0x14423bec4230ef7 0x15ec301477f88c2 0x1e0e33e85448f03)) (q (w 0x3343c2c5830ad6 0x15bc33985448f0f 0x195a3c5c6570f13 0x19d4339478d8cea) (w 0x108c3c7c5450c06 0x1e4e30b86568f23 0x1e56230877f0892 0x16322dac6750b69)))) (q (q (q (w 0x9b407885c70c02 0x1e663c585148f2f 0x113c30ec5690c39 0x1e7609681f48f37) (w 0x4b407c81550231 0x45a3cfc1f903ea 0x4c407c81550372 0x1e86145845d08aa)) (q (w 0x16aa3d1c78b0efd 0xb341e645ab8f1a 0x1e960fd81f48f1b 0xf323d3c13108fd) (w 0x19d431c47a9868a 0x151426687ab8ce6 0xca413a47ad88c2 0x15ac32f47af8646))) (q (q (w 0x16162b685848f63 0x151433f80970196 0x171432a86328f67 0x15ca257c26d095e) (w 0x18ce32085738c16 0x7d23dac10502f5 0x137c24b47b7836e 0x14dc29a82cd079a)) (q (w 0x1eee0db82368f73 0x6ec3dec0a90471 0x1bd412f85448f7f 0x1e7c11c87c18dc2) (w 0x12642748041008a 0x6e40dd87c08f3f 0x1f0e18e84228f83 0x1f043cf47c58d16))))) (q (q (q (q (w 0x1dfc32b856f0ce6 0x140c29c84eb0e0e 0x1c0c20485490e16 0xe3c38485350f72) (w 0x152c38285470e1e 0x166c13081808f3f 0x55437a856f0dbe 0x144407c82390cae)) (q (w 0x117c09880fb008a 0x1e8422a845d09d2 0x13ac1c7879f0516 0x152c38285030a72) (w 0x126409e85470e1e 0x14d424b82c904ea 0x13a23cfc5010e12 0x15bc33983490f82))) (q (q (w 0x1c1c1cd877f0cae 0x1d943b384550d46 0x9d43cf87010512 0x14d427584970592) (w 0x1c3c2a4870b0a02 0x1ee438184090a8e 0x1d962a587050e12 0x15143b3c2610dbd)) (q (w 0x125411b86f5003e 0x1e7c3d782fe8f3f 0x159c33986070f8a 0x195c32d82770ade) (w 0x1024275877f0f2a 0x99c2a24673885e 0x159c37086cd0cf2 0xe0430d806900ce)))) (q (q (q (w 0xe6c38087690d46 0x11843398389071e 0x10e426f84e10e0e 0x1ee438184090eca) (w 0x1c14384870b0e1e 0x14e42a585490a8e 0x99c36644df8a02 0x19c339c6e109c3)) (q (w 0x1c04351838100d2 0x1d961c4838f0736 0x1c92169c34b05a5 0xf423b4c4090816) (w 0x25c065479f8156 0x116c09c81f28f43 0x11843b547af8226 0x1ee60a3817c8ed7))) (q (q (w 0x1a9c1ef80d50d79 0x10841c7839b0e4a 0x75428546bd8846 0x13dc122852e8f83) (w 0x63c23584c889ef 0x145c31d84c88f8b 0x1dc23e3c4a108c2 0x14406647718482)) (q (w 0x38c38247c984ce 0x1c141fb87108f97 0x1f2c35147cd8e06 0x1f4608a84568f9f) (w 0x1bd23e9c4fd09cd 0x18123eac71104b2 0x8e23ebc6690cd6 0x182c30447d984b2)))))) (q (q (q (q (q (w 0x176e31f85da8fb7 0x16842eec60b0bb9 0x16b62b385ac8fbb 0x17d23efc7810841) (w 0x1f8630185f58cea 0x16da3f1c56b0b71 0x1f9e2be87e58cd6 0x199a3f1c7e30bf5)) (q (w 0xc9413a47e98bea 0x1fb614782fe8fd7 0x15123f5c3f50fd5 0xe943bc46798cf2) (w 0x1fbe2b4859e8ef3 0x1fc6382840b0e01 0x1fce37f831f04e9 0x1fd636684190e01))) (q (q (w 0x16ba3d8c7b10a29 0x19742f545af8ad6 0xddc3fcc57f0fef 0x179e33a85e68ff7) (w 0x16b42bf47fd8cae 0x13342b686428aff 0x160c2d781e88c87 0x1ffe13186cc8b5f)) (q (w 0x15142cf863f0cf5 0x168a400c17f0b3f 0x20160bf88038ada 0x17623d8c7b10bdd) (w 0xbd41bb88078fee 0x202e08a81f89013 0x1bc2406c3ff04e9 0x203e37486e5071e)))) (q (q (q (w 0x19a2408c5e70c05 0x15ac2c148138cd6 0x160e10881f48ad7 0x9b240ac3f304e9) (w 0x158c2c748178b82 0x175417a456381e2 0x20663c784208b1f 0x1c0a40dc3470701)) (q (w 0x5640c3481d868e 0x208613286de903f 0x208e37f86e10042 0x126a2c7c56f0b1d) (w 0x163c301482582b2 0x13f627e84e4904f 0x1082414c4390931 0x19d42ea482b8816))) (q (q (w 0x17da416c6030bab 0x20c62f4882f8cd6 0x312419c43909d1 0x116a062c5f10b0a) (w 0x33241ac11108e6 0x45422d47fb8ff6 0x1c3c230870a906f 0x1b7a41cc54f0aa2)) (q (w 0x113241dc6cd04d2 0x1044381483d88c2 0x1bfa41fc7010156 0x1cc2404c7011012) (w 0x133a420c6c1011a 0xe0225ec321097a 0x21161d28843867e 0x7d233ec60b0cf9))))) (q (q (q (q (w 0x21260308847836a 0x1cc22b4c5690c79 0x18f6360874507ca 0x1b060b781770935) (w 0x145a313c6750c4d 0x3d410c463b8c76 0xcb41ea42198436 0x192632e86488437)) (q (w 0x972322c6750c89 0x74412e467581aa 0x3cc07b82169097 0x213e05e825c909b) (w 0x214637381050e65 0x145a212c77b0849 0x159c33648538cae 0x8e22b3c65b0a62))) (q (q (w 0x196232dc1cb03a2 0x5bc0ae466d9026 0x2a442ac239047e 0x2166331855490af) (w 0x216e07880010b0e 0x145242ec1410292 0xe6c28a485f89de 0x218e335864690c3)) (q (w 0x215a432c1470301 0x19ac30c4857836a 0x155400046478c8e 0x13b426d45558aae) (w 0x219e1ad84068aaf 0x16ea434c32704e9 0x127c299456d8ada 0x21ae27685308b77)))) (q (q (q (w 0x1094430c20110c1 0x41422744258736 0x16d62da866690db 0x21be18e81910999) (w 0x1262438c4610a2d 0x18ec26644b18962 0x21ce2a084968c77 0x203243ac23902b5)) (q (w 0x20361e683fb87f6 0xf5243bc0ab07a9 0xf4243cc0af068e 0x18fc316487b815e) (w 0x18fe33586288c5b 0x8a243ec431091d 0x2b411f487f8ada 0x178633185e09103))) (q (q (w 0x198c2e848838b82 0x1fae1f987ea8ba3 0x1b7a442c2cd07a9 0x22263fa88878042) (w 0xf4a445c4a10a65 0x223e1e6888d808a 0x10f412e88750939 0xd2c07980f5008e)) (q (w 0x8441f811907aa 0xfd41fb82750516 0x1fc444783f907e6 0x105c37f82cd0fea) (w 0x20fe38084110e06 0xc9418f8815111d 0x1fc4166883f05fe 0x104438184170dfe))))))) (q (q (q (q (q (q (w 0x10a41e948158e02 0x1fc443ac0ab107f 0x1c0420887030fea 0x10bc22a87069123) (w 0x1324244845f1072 0x15bc2b286390c52 0x1d7c0bf859b0b3a 0x8400e888905fa)) (q (w 0x105c37f87f50a86 0x1c2c25082b50e02 0x1fc42a587110aa2 0x224440a870901f6) (w 0x15be100870e8acb 0x1240e983630095 0xa241d082748b37 0xa4a2cec3870702))) (q (q (w 0x18a61c08293854e 0xd1c08a8815870e 0x1c0c03880df004e 0x1bfc20d84130d9a) (w 0xbf41c348898aca 0x1bfc03783471123 0x224e204840d0e06 0xe9c44ac2890709)) (q (w 0x10ac17e8384912f 0x224c382888900de 0xd141ea48898aca 0x226625084ca9127) (w 0x1b3420688750e09 0x222420987030836 0x227621383809137 0xf5230dc65d0c35)))) (q (q (q (w 0x22241dd80ab103a 0x10ac1c0465d8aca 0x1c142b28071113f 0x228632e87030812) (w 0x4623cec79d0231 0x1fcc0fa812d0fda 0x2284010833f008e 0x1c0c2048705112e)) (q (w 0x22242b280710cba 0x1fca32ec89b0dfe 0xf4a192c6ff064a 0xfd413a47f387ea) (w 0x228e1f983cc9143 0x1674452c3f50799 0x1c0c1a3806f0b3b 0x1b3420784150e0a))) (q (q (w 0x222444d86ff0cba 0x92c35c465d8aca 0x226e1af82749113 0x229e38188770d99) (w 0x22a63828409081e 0x229413a48ab885a 0xa2420a87031146 0x47401082ff0d9a)) (q (w 0x22ac3f688a90cba 0x104c45348a38aca 0x228e45186ff0836 0x229e451833f0ac9) (w 0x22a601084150d99 0x1fb41a3811d0e06 0x19742b286ff064a 0x1b32192c8a71146))))) (q (q (q (q (w 0x104c381841b10ea 0x152c3884325864a 0x22ae204881c914f 0x159445183250e0a) (w 0x227644e83d0864b 0x18a2451c2a70701 0xf42314c34705fa 0xe8413a88ad85c6)) (q (w 0xd1c314828d0702 0x1c14381806d0156 0x106c20684130d9a 0xc942b282fd0dfe) (w 0xe8416382748c53 0x103c20d87050dfe 0xe1c1be806d0d9a 0x18a41928565068e))) (q (q (w 0xb2421f8454915f 0x4c41a4833f04ea 0x840368117070e 0x104c20a86ff0d9a) (w 0x18a432e88af0e06 0x225a458c565064a 0xb3c38286cd00da 0x15941dd8409082a)) (q (w 0x1c1244bc26f064a 0x1b41d386cd081e 0xd1c459c38706fa 0x159445888970e06) (w 0x22cc2b248978c52 0x22a416748b18c52 0x9bc45883470e06 0x225c08e83250aca)))) (q (q (q (w 0x22bc38143258cba 0x109c1e848a9882a 0x1c0c1a380ab06fe 0x1bfc20684130e0a) (w 0x22a4366806d0042 0x159444b811d064a 0x1c0208ec6290cba 0xe9c13a4325870e)) (q (w 0x7dc37043a18742 0x1c1a2b2c1fb0402 0xd7c1e8462988ba 0x1f1c314465d84ea) (w 0xb4c1c98565087e 0x10a406e879f0d46 0x1d7c16682c70e12 0x1044010801d0e06))) (q (q (w 0xbf408e87010fea 0x1544385854f0e1e 0xe12169c54b0e22 0xb4e17e82d30856) (w 0x1fc438288ab070d 0x872169c2fd05a6 0x22b41d0462981e6 0x1b3405583470702)) (q (w 0x1c0c20687050836 0x1bfc20b87010826 0x51c37a42d385a6 0x1fd4022859c8f8f) (w 0x167638182d30156 0x1c0c20d80ab0d99 0x22822cec59d0dfe 0x153c387489787e6)))))) (q (q (q (q (q (w 0x20fa457c4ed1153 0x167616987030b3a 0x144c08288050cc1 0x1c340fc84ed0dc2) (w 0x1a8c1a480470aca 0x150c21580dd0702 0x153c3878839023a 0x743af854b0e22)) (q (w 0x8436f85510e16 0x1fb438384150d9a 0x104438084130dfe 0x1bd208ec2d30b3a) (w 0xe4c28a45658472 0x476216811c8b3b 0x1b3405588ab07a9 0x102438182d3081e))) (q (q (w 0x47608e87f10e0a 0x103c169c06d0d99 0x1c22216c11d0e0a 0x10b2402c7070862) (w 0xf41e8442d8852 0x474020842d023a 0x47420a82d2885b 0x1c12169c42d0e06)) (q (w 0x33c08e442d8a9e 0x1232067c2d30fea 0x10a41e847f58c5a 0x104438187f1019e) (w 0x47402082d30e02 0x47632185a2819f 0x7e2169c12d0231 0x21642e045a38f3a)))) (q (q (q (w 0x142a321c26d0002 0x14fe29f87f183b2 0x8fa41fc1b703f1 0xa9c1484859836e) (w 0x190630586409157 0xe02458c12d01f1 0xb2c1e948b3868a 0xd9427148b587fe)) (q (w 0xbfa1a0c34107a2 0x228c1c348b7859a 0x22b645683d49147 0x10f245cc1b709d1) (w 0x6ac0fa48bb88a6 0x22fe335857c917b 0x107a460c4ed0f31 0x20bc33b478f8f1e))) (q (q (w 0x23162a283c31187 0x190a463c40907ba 0x116a15bc2b7057a 0x138a157c2af054a) (w 0xea41c048c98872 0x7942bf80cc9197 0x123c11384dc919b 0x23462508488919f)) (q (w 0x20461bb88110845 0x234e04b82630191 0x9d22fbc8bf0bed 0xf1a1d9c3b50766) (w 0x3221dac2bb011a 0x145a45fc2630116 0x1df6230839b0efa 0x139a46ac28f070d))))) (q (q (q (q (w 0x152c12e44df89be 0x23663f0841e91af 0x182c32648db878a 0x174a46ec5fb09ae) (w 0x416285610b7a 0x238625b849691bf 0x1392320c6410c11 0xc5c26348e3836e)) (q (w 0x1e1406448e588c6 0x17ac3bb841e8f0b 0x1dde18584c68bd7 0x115a473c3df0f1d) (w 0x108a474c11308e6 0x25c3c248eb860e 0x151433e85ee91db 0x19ac302841e8cfb))) (q (q (w 0xf7429688ef8cd2 0x23ce33b854491e3 0x168a47ac3ef0f1d 0xf743c748f7807a) (w 0x19a4335867691f3 0x19de29686698a8a 0x15122e4c5c904d9 0x182c2f7467b8cf6)) (q (w 0x8bc2b6867e8bdf 0x16fc2d848fb8a8a 0x15140f2867f0b63 0x23fe02b820111fb) (w 0x1824305866f0a65 0x19be125822a8c13 0x1082480c5b103d1 0xa5417f49038616)))) (q (q (q (w 0x24162a7850a852b 0x13ea483c7e10841 0x17406444fb838e 0x1eae3d585449213) (w 0x9b430786630b81 0x242e23084488b83 0x7d2486c13303ed 0x44c22b490f8082)) (q (w 0x23c620488f09223 0xf0a2e2c5c504d9 0xa4422a48d991b2 0x11543d3845c9227) (w 0x16dc33588f28f4f 0x8e2335c22d0b6f 0x102447c491583b2 0x245e10881f691f3))) (q (q (w 0x9b2452c2cb1149 0xb2c1e645c78b8e 0x13a40e7850a9233 0x5a425741cf89c6) (w 0x12be3bd851082d3 0x1124227812308dd 0xbcc41684209237 0x9b248fc30d123b)) (q (w 0x209c21148839106 0x17ee30585fa904f 0x8aa305c05d03c9 0xb3c24b45b78b6e) (w 0x151446183c49243 0x248e147837c9187 0xbd2492c03f0701 0xd9429f492784ee)))))))) (q (q (q (q (q (q (q (w 0x1f2620787c88a7f 0x234a422c0631089 0x99c48448d3882a 0x1af63b486bc9213) (w 0x20423b4c2671199 0x102446d48118816 0x20260678808919b 0x22afc55f0001)) (q (w 0x156400045618ac2 0x156e2ad80008ab3 0x3c2000c55d0001 0x1624078455d8b0e) (w 0x16262c580f08b0f 0x9b2078c58d01e1 0x19fc2a2426d8b86 0x15d62df85748a8b))) (q (q (w 0x183a2bbc5bf0aed 0x198c2e5458b8cc6 0x165633185948b1b 0x161a2acc6650ab1) (w 0x199413645878cca 0x156e32a855a84db 0x18422dfc6550b89 0x18dc00045c38c6e)) (q (w 0x162631b85888003 0x171a2afc6010abd 0x16f42c945c58c02 0x16662de85988b27) (w 0x15822d4c5bd0b51 0x106448445618b7a 0x171e01088568b7b 0x19ec2e5c5db05ed)))) (q (q (q (w 0x183e41785d68c03 0x2312308c0910cdd 0x11c27246378576 0x119c23487968cab) (w 0x199602085a28cc7 0xf12337c04510a9 0x132a33fc5310ee2 0x201c17b47718f56)) (q (w 0x215e04685bc8f57 0xd76272835d09d1 0x2316066805b0ac1 0x190a46dc7e9078d) (w 0x139a484c27d04f2 0x12843b84929865a 0x24ae19683d08ee3 0x183c1e1492d810e))) (q (q (w 0x1fa63f483c4925f 0x20c61e2883106e9 0x24c6199839300a6 0x92c04887e90a61) (w 0x135c241852c8fd3 0xf12241c8130786 0x24ce298861109a6 0x1302063c7f9018d)) (q (w 0x24de24e893582e2 0xdd249cc04d0709 0x159c28a493b80ae 0x12b42e286348acf) (w 0x1884236416b82d6 0x2c04244ad8b0e 0x18d61f287e88c43 0xe023f4c4a1098d))))) (q (q (q (q (w 0x244499493d865a 0xf941e2493387ca 0x11c332493f811a 0x237646e83c28ccb) (w 0xcda4a0c277070d 0x4a423643379106 0x251603383809287 0x14b24a3c42f09b9)) (q (w 0x1041be49498942 0x11c422a494b870a 0xa3422a494d851a 0x254621c894c929f) (w 0x73a4a9c0670709 0x10e424b49558872 0x13ee27d851692af 0x1406280833d09c5))) (q (q (w 0xe1227dc4fb0a21 0xa3422d495980d2 0x257628184e492b7 0x257e16e82d905e1) (w 0x145219cc33906e5 0x69a4a1c5111286 0x17fc1f8496183ba 0xc2c3c843f18b7e)) (q (w 0x17fe30984328b7f 0x258e25982cb092d 0x5a24b2c30b0845 0x118426384cd05c2) (w 0x259e13b838482d3 0x25a617082d90911 0x14c24b5c5630c49 0x13b44a4496d91de)))) (q (q (q (w 0x117415484569293 0x8fc12b815c92df 0x25ce1f7841e92e3 0x13923efc7df0191) (w 0xdca4bac5030362 0x11c337497784f6 0x25e625484c68cdf 0x24f24a5c28d1295)) (q (w 0xcb426d497b809a 0x6dc0f9497d833a 0x260612b80f892ff 0x260e20083fd04e9) (w 0x125c24e82eb1269 0x261608b8456926b 0x125a493c9270709 0xe8c13a49878966))) (q (q (w 0x11d422a43ad875a 0x253e23a894e9313 0x244e22a82a71225 0x1d8e1af82e90ec5) (w 0x23824c5c0a507a1 0x10c11d48e18596 0x9ec17a498d846e 0x15742ca814c931f)) (q (w 0x19e432484d69323 0x265622f84549327 0x14224cbc1b503f1 0x1f841e3499983b2) (w 0xccc4bb47e1883e 0x13a233ec67d1337 0x144064499d8696 0xbac17283cc933f)))))) (q (q (q (q (q (w 0x2686174827485d7 0x1fa24d1c1b70471 0x6c427347e98616 0x195427149a589fe) (w 0x24ce12589328cab 0x1e324d3c28f08a9 0xb1c44749a986b2 0x26b616482749357)) (q (w 0xb124d7c17102b5 0x24ea2e8c8170ba2 0x224462493b8722 0x260c1e949b18196) (w 0x13d40d084d89367 0xdcc003828489eb 0x1041c2428586ea 0x26a2491c923051e))) (q (q (w 0xa2c17f49a986be 0x261e1648986936b 0x2236166888d0f19 0x17323bdc77b083d) (w 0x40422549b784da 0x174066410188d2 0x171432984f888d3 0x226e171889a9373)) (q (w 0xf1a4ddc45f08b5 0x26e24dec7830bf6 0xe024dfc1c906aa 0x14b24e0c34900de) (w 0xf524dfc533137e 0xbfa4e1c34b015e 0xc8443449c58592 0x271e1a4838090d3)))) (q (q (q (w 0xede1378273076d 0x69a4e4c1bb047d 0x171432945a58b4a 0x272e1c784228ca7) (w 0x27361c382fd079d 0x262a0a5c14b091d 0xf446a49cf8696 0xe640b449d1808a)) (q (w 0x115415887a693a7 0x12be257842293ab 0x13324ebc28b1311 0x276618e87c30c82) (w 0x254a4edc33306e9 0xccc1b949538ef2 0x277e0dd823893bb 0x17224f0c7e30459))) (q (q (w 0x278e0d385a98b52 0x18ba3c5c78b0a2d 0xfbc4b649e58bba 0x159e276856693cf) (w 0x11ae23582050a2d 0x13024f4c0910789 0x14d629a850b01ee 0xf524f5c3ef10d5)) (q (w 0x27b61a3838705fa 0xe1c1c48277104d 0x8fa4f7c40d0702 0x10e424e49f182b2) (w 0x27d6125853293e7 0x1582438c8710dd5 0x2542af49f78126 0x27ee05683d493f3))))) (q (q (q (q (w 0x27f611d81cd047d 0x23324ffc0a70475 0xd642714a0187be 0x56411d435986c2) (w 0x281621c83589407 0x228245dc4d11175 0x14c3fd48a186be 0x281e08884568ff7)) (q (w 0x266a429c5e710a5 0xb3a3d5c27b0f56 0x12744cdc49905ca 0x282e41682f29413) (w 0x113227dc65309f5 0x46a329c5170f26 0x10e449b47938262 0x13fc272493792ae))) (q (q (w 0x4440c34a0d8362 0x23420a80ca941f 0x284e14582749423 0xbfa50ac3fb07a1) (w 0x191c26b4a17864e 0x149a50cc44f0c8f 0xf41c04a1b89d6 0x287e401817c943b)) (q (w 0x197208ec11d02fd 0xe04153865d915a 0x73412e4a21870e 0x2682512c1731447) (w 0xd6e1ea83d306b6 0x13a24d0c4a70a5d 0x4540fb4a27868a 0x117409881169453)))) (q (q (q (w 0x26bc24b4a2b88aa 0xa3c22e49af893a 0x28be316848e945b 0x28aa518c28d04e9) (w 0xcb426e4a33851e 0x41c07f885a946b 0x1a260c8868881ff 0x28de15a849f0935)) (q (w 0x136a4dbc9b70505 0x200c0bd4a3990c6 0x28ee0d281e282f7 0xaa615882a90709) (w 0x259a51ec1770981 0xa3432e49678712 0xe1232ec3870702 0x25c411c428d851a))) (q (q (w 0x28fe01f81f292e3 0x19b42974a4183ee 0x290e082873c8cdb 0x8a2522c04109cd) (w 0x291e12f819f048a 0x432524c4a10a5d 0x216a086c5590b22 0x127200ac015002e)) (q (w 0x133200bc49905ca 0x167c0c042e5861e 0x167e41086e08b23 0x1c0a400c1051001) (w 0x290c374482191f2 0xc2c50584229487 0x292e02e83749417 0x12623f9c2cb0fe5))))))) (q (q (q (q (q (q (w 0x1743b44a4d896a 0x293e18582f28ed3 0x8ea528c30b0dfd 0x28f600b8499147a) (w 0x163a43fc87f0a89 0x241c1e3458f84f6 0x165a483c54307be 0x29560a68a538abe)) (q (w 0x193252bc60f05e5 0x19b42894a598fb6 0x296e0a980f88cdb 0x19cc104820d131a) (w 0x29763ff86f51076 0x296c52fc2571319 0x3e441d87ff0dea 0x29863398209041a))) (q (q (w 0x113c19982770649 0x150c2fa8617127e 0x1284230866c864b 0x180c3b2841e8cdb) (w 0x1c0c192870507ca 0x1c2c05780450aa2 0x150c27684310cda 0x1f02192c7070e1e)) (q (w 0x1c34336c4e506ba 0x120421d832514c7 0xc9611f871103f6 0xf9427588db0a61) (w 0x2bc022870309ce 0x209424c82b5087a 0x8fc04383250e12 0x3ec08a81ef03d6)))) (q (q (q (w 0x1ae40c387110a86 0x9040b9825502ee 0x296c07c8a6114ba 0x84410686cd0dea) (w 0x1ffc41d86730412 0x96e06a825a864b 0x1c1246dc065107e 0x191406e866713d6)) (q (w 0x9040fc819d09b2 0x95435c84ed00ca 0x61c36f82610dea 0x14a446d870d0862) (w 0x5cc0b7870f0e0e 0x2a411f48db81f2 0x14a412d816f13d7 0x83446d81eb01f2))) (q (q (w 0x19d212dc1d1064a 0x14a4192825b109a 0x46c0c3425b83a2 0x3e40b781730ceb) (w 0x96c10882150b3e 0xd1c1bf425b83a2 0x9ec15d87010e06 0x175417a82f304ee)) (q (w 0x1ae41f784210c06 0x1c1418680d50106 0x208c34580dd00be 0x167c19285430036) (w 0x213615d870286ff 0x241a1bfc37f0e0d 0x1c1246dc2bb061a 0x1c041c789078aa2))))) (q (q (q (q (w 0x11841c4870b128a 0x191432b85130a2a 0x1c34276843109b2 0x7ec0ce81b9008e) (w 0x8443878707064a 0xc9403281f906fe 0x13b431a4a5d86fe 0x299606e870494c3)) (q (w 0x143429481eb0cd9 0x19b2533c4ed0e1a 0x1c3453382170396 0x120421d852909da) (w 0x299e2868a5d025a 0x286613d83331431 0x150c46e83dd14c9 0xe1c149894491bb))) (q (q (w 0x286438088dd065a 0xbb407d87070862 0x24446d42938576 0x37435c868b0e0a) (w 0x298a46dc0d501b6 0xc94032850d0526 0x299c52e837f03d6 0xa4e29484810876)) (q (w 0x4623bdc77b0a29 0xa4c37f88dd8042 0xa4e52e812d064a 0x279c50cc38f0e01) (w 0x1c14024824b068e 0x37403e86f50d72 0x614055823501aa 0x7ac14987030232)))) (q (q (q (w 0x150c533837f00ca 0x2974096825b064a 0x1c3c108811a8233 0x46652e812d0232) (w 0x167c00d891f0d15 0x46e19285430422 0x96e0e581d10ac9 0x85e370821704be)) (q (w 0x1bd411f816f0471 0x45407c86df04c2 0x4b410b820903d6 0x2a413086f4842f) (w 0x1bd2149c1150dbe 0x1b8412f837f8152 0x11c1ea42938526 0xaec381823f0acb))) (q (q (w 0x180c2ea82f3056a 0x208c0c2830d0842 0x1ae4345870507de 0x35406d80dd0dea) (w 0x150c2cf86e104be 0x297619281190526 0x150c18682bb1239 0x29741088216923b)) (q (w 0x297608c83250526 0x7e413081b50de9 0x1bfc41180210dbe 0x299e3b386f494c7) (w 0x8fc11c81531095 0x212e1ea8027008e 0x11740fc81b9087d 0x1bd2534c25f0dc2)))))) (q (q (q (q (q (w 0x9dc15a8a691096 0x247417a82f30e06 0x108430185d501a2 0xfbc53182ed061a) (w 0x1ec35c868b0e0a 0x150c06a80db01ba 0x4642408529064a 0x25bc148407b94ba)) (q (w 0x212e276870c8233 0x55c4cb81eb13d5 0x82410686f501f2 0xc9436f859f04c2) (w 0x29920f5c07b0e12 0x286428a49eb87de 0x181c2ea8773124e 0x1c1418684210c06))) (q (q (w 0x7ec2a180dd0106 0x8437f89eb064a 0x7ac192801b0d16 0x297406a86b894bb) (w 0x10e422e4a5d864a 0x9ec383821714c7 0x249c17a870104ee 0xc3421086030baa)) (q (w 0x20c35c870513d6 0x13b438680d501ba 0x1ec384854314ba 0x6c34580210dfe) (w 0x85e28681eb064a 0x2976383827b0e01 0x1ae415a89eb0235 0x263438282550d82)))) (q (q (q (w 0x97c0aa86f501ba 0x84c10a86e101f2 0x1bfc10b870f0422 0x1c240f583250042) (w 0x10e422b407b80f6 0x97c10486e08237 0x5640aa86f501f2 0xc94068807a83d7)) (q (w 0x8da03dc32500be 0x2074380421783a2 0x1ae43b2838f07be 0x1c1406a8a0b0842) (w 0xbcc2ea86030a96 0xad437f830f0a86 0x20742a4870a903b 0x1c3c0f584b90936))) (q (q (w 0x824108820d01f2 0x1a2c010807b0e22 0x61a0f5c3250036 0x3e44f5c133025a) (w 0x26340e882571417 0x1b8412f86f502b2 0x7ae03d871103d6 0x55c12b80a90475)) (q (w 0x82410686f501f2 0x7ac36f859f04c2 0x7ae03d8711064a 0x95c19281b50f79) (w 0x83407c807b0e22 0x64c07847bd8412 0xc7416d84cd0b8a 0x894345848b091e))))) (q (q (q (q (w 0x13c419684dd01b6 0x144c3b28399072a 0x218c31c86570a2e 0x112c30c86170c7e) (w 0x1c020c9c4610862 0x9dc1c78225870a 0x1f6c18e844d0846 0x195c32f868b0c2e)) (q (w 0x13ac28980db0106 0x11840c9870d09ca 0x3ec08a87070876 0x1c240fd854303f2) (w 0x1c3c192806503d6 0x83407c81610422 0x1c1413086df0412 0x1c442a4870b0a96))) (q (q (w 0xf54381416180f6 0x1bfc34588db103a 0x10c02380210036 0x1c442a4870b02c2) (w 0xc940f5870900f6 0x98436f82110e1e 0x29a20b0c7bd0dea 0x208a0c9c7070232)) (q (w 0x1a2c38283df123a 0x35406d80dd0d72 0x5840f58709064a 0x1f402442db8e06) (w 0x2b40dd805f0696 0x97c37a832505b6 0x1c1a30cc1610dc2 0xbd413b827b08b2)))) (q (q (q (w 0xe3c21186030baa 0x12418683470e02 0x1c3c03e87050462 0x17c06e868b030e) (w 0x4cc10a8139025a 0x95c07c801b1046 0x1ec388854303a2 0xc9416d80ad0b3e)) (q (w 0x584370825f0dea 0x17e0f58619087e 0xf54456802105a1 0x17c11c804700f7) (w 0x97c37a82db015a 0xc940b0859f0dc2 0x55c337405f83d6 0xf7c48e407d847e))) (q (q (w 0x7ae25c849882c3 0xc3441342db82aa 0x85e0e58216864b 0x1166186831d0e39) (w 0x12e61ee83df0d8d 0x186640a8115004d 0x229a363c8d511b9 0xe6c354476587ca)) (q (w 0xc3c3be47bd8e72 0xc962a18324903b 0x1c3c413c5470e21 0x1a8c381839b07ba) (w 0x1754301842100be 0x150c1868325124e 0xe041c28277068e 0x1a2c37f870500e2))))))))) (q (q (q (q (q (q (q (q (w 0x1a2a46dc0210036 0xc9437f48dd8036 0x7e4023838704ee 0x1012493c389022a) (w 0x6438580bf0a92 0x1c3c07b81d1103a 0x1a8c37f8707043a 0x150c1dc826f01de)) (q (w 0xcfc1a3805f03f6 0x11c0fc812d0076 0x249c2918071102a 0x1c14010801b00e2) (w 0x6606888db11ba 0x150c2a58a610e21 0xd1c38687031152 0x10ac1c089c1065a))) (q (q (w 0x1bd400c80d90d72 0xc743be401980e2 0x6600c8a66867f 0x1bd4202c25f0dc1) (w 0xe2413b8324903b 0x10d2454c381070e 0xbc246dc5630c2a 0xd2440a49278576)) (q (w 0x299600c881c94c3 0xb422cdc59b0701 0x1ea535c3d5115a 0x1ee0ac80ad068e) (w 0x6d41c085230431 0x2994036805f0b36 0x9dc2e585f88a47 0x235c07745cb8786)))) (q (q (q (w 0xa402f865b0472 0x148c023815311ba 0x148e53280a914ca 0x1c0c38883dd1239) (w 0x86438288230a8e 0x6144cb870900be 0x237429180d901a6 0x148e532807b02b2)) (q (w 0x17e641188a90e09 0x17e2454c619132d 0xe0445482190752 0x299401088dd0052) (w 0x8fa2fcc05f00da 0x2a42fc88a9808e 0x269a291ca650a46 0x18622fcc9230a4a))) (q (q (w 0x166c09686c701ae 0x1c405481b5132e 0x186632d80f88b37 0x4b42cf81b500fa) (w 0x166c03880a9132e 0x17c53285230b3e 0x150c49782f680fb 0x1afc1f7873a8a47)) (q (w 0x150c41844b98972 0x1afe13d86e28b37 0x1baa2f5c5eb13b5 0x56450446c78862) (w 0x247627589289063 0x18f2494c4e70e19 0x128436b463d8972 0x66c0cb80f8925f))))) (q (q (q (q (w 0x29360aa8a4c9413 0x6e40d580f9087a 0x3cc0af89ea94cb 0xdcc40382f094db) (w 0x27fe12c89fe94df 0xf1a0dfc1bf12c1 0x29c1e849618576 0x191e323844894e3)) (q (w 0x1b42539c1470915 0xa9c3ba4a7587ba 0x11dc22b4a778562 0x55423f898494f3) (w 0x1f740bf498581e6 0x29ee33681f48fbb 0x9d253ec52103ed 0x19ea53fc4b308e2))) (q (q (w 0x26f23cdc4310f36 0x1a7a130c2610122 0x1aaa4dec6f10726 0x1d0a540c38f0726) (w 0x2a0e54086b10722 0x1cb4393839b0d4d 0xaec3a946a79506 0x1a941c887128e4f)) (q (w 0xe0402381f48e5b 0x2a1602283809507 0x13a2541c0711505 0x1f45414a878876) (w 0x1a8c38283910e02 0x645414a898712 0x1a8c38783930e02 0xe243668a890a9e)))) (q (q (q (w 0x662028263043e 0xc7429887d71055 0x1c2c27583ef0496 0x151c2a685270e22) (w 0x254c380838f0e1e 0x2c13782b30556 0x1a2c35c8039010a 0x43c06d80d50e0a)) (q (w 0x1b8403281f703ea 0x64533805f0712 0x6406e821f04be 0x8e200cc2630d9a) (w 0x9ec408425f835e 0xf5c1e8863c8567 0x16662cc85d29023 0x19ca1d3c3a71141))) (q (q (w 0x106452548239046 0x228620889da9057 0x24fa1dac4130769 0x106c065493f882a) (w 0x1e8620a87a092a7 0x24c2234c41908d1 0x104c33e49318822 0x1fee20c87fa8cfb)) (q (w 0x23124edc41714dd 0x106c30048c58832 0x259620689649497 0x24ea537c41b131d) (w 0x98c3d0493b8816 0x104620889dc84c7 0x293a234c26708d1 0x103448147a1881a)))))) (q (q (q (q (q (w 0x18de20986369207 0x163a3d5c4170f55 0xc3417a458f882e 0x13924eec40b04f6) (w 0x1ec2527c35d0a16 0x28023d8c41109da 0xf5c1e84a018666 0x2a26218844a9507)) (q (w 0x2a2e391830d0d35 0x1a0e341830d0d75 0x8437f830d11b9 0x87c53387ff120e) (w 0x642a18422951b 0x1c1c4bb86fe951f 0x1f408a80210e02 0xcb402381f503f2))) (q (q (w 0x87c53380190a86 0x25de20287ff00d6 0x14540ea84ed1251 0x7d40fd805f043a) (w 0x6408a810f14ca 0x1ffc035821f14ce 0x1452532c70f080a 0x7e40fd81b91096)) (q (w 0x1dcc4bb8a651482 0x2a3c30186070bce 0x1524382870f0e22 0x1ac00c85510a9a) (w 0x212e54684050ffe 0x1c0c3d5c2bb0f55 0x1c2401086ff14d6 0x843d586fe92ef)))) (q (q (q (w 0x1c0c0558a6a8f57 0xcb442587090f56 0xbd42ec87f706e6 0x8437f827b151a) (w 0x6410f8a670ffe 0x6e427447ab8a86 0xdcc19687ab0e1a 0x9ec17a85d90fee)) (q (w 0x642a187070876 0x1bfc4258a8d080a 0x87c53387ff0042 0x6e421f896e8f57) (w 0x45453481f90522 0x299c1b580210f56 0x10143ff806b043e 0x8440a47ab9096))) (q (q (w 0x7d45208047022a 0x1ac3d5870100fa 0x87c53387ff080a 0x7360e681f48f57) (w 0x1f40fa80471029 0x279e2a189e69097 0x7e2532c0d90d71 0x10b2534c06b0372)) (q (w 0xbd42ea86030f86 0x1f4383870104f6 0x150c0fc81f5022a 0xc3c202806b0032) (w 0x8437f801b0d16 0x2a3610f8a670ffe 0x2a3e38884a10915 0x1c1c08a8a7d106d))))) (q (q (q (q (w 0x27bc13b870104f6 0x642a78705064a 0x1a2c187840500d6 0x11c01086ff0036) (w 0x299c3d5870b151a 0x104253ec7ff043e 0x201e38182f5100e 0x1c32546c15501f1)) (q (w 0x6e4023804312ee 0x1f402181f492ef 0x2a4e01086fe9523 0x195c30b844d04f6) (w 0x7ec38384610a2e 0x7e40fa80fb0526 0x1c04021870f0032 0x29f43d5870b1522))) (q (q (w 0x10143ff821f14ce 0x2a463ff840500d6 0x2a563ff806b0809 0x125413b83d5100d) (w 0x4e45368457106e 0x72c0238701043a 0x7e4386805f00fa 0x642a18a6903ee)) (q (w 0x6c345830f080a 0x2a4454a80210dfe 0x1eac38581870ffe 0x201e10f8a6714fa) (w 0x71c03a80150055 0x144428b846b00aa 0x15d43b986b90d46 0x177c2ec80d901ba)))) (q (q (q (w 0xc9417a88090e0a 0x212c230870104f6 0x101400c85430e0e 0x299c01086ff061e) (w 0x201a00ac7ff043e 0x6c3458015022a 0x1c2c533870f152a 0x1eac202821f0ffe)) (q (w 0x25bc23f401594fa 0x9dc41b402b88ae 0x214c1bb446b88be 0x15d62a1827b08c2) (w 0x81a159c30b0565 0x1262103c5870b66 0xf7c3f0458782b6 0x1d9c46e87fe8b67))) (q (q (w 0xc3c54945d9863a 0x1c123d5c7670d16 0x17662ec87ab01be 0x1a46348830f0e2d) (w 0x21aa2ecc5d90ffd 0x5c26047ab8496 0x6431d47e18932 0x17662ec80150312)) (q (w 0x1d9c202801912ed 0x1c0421f81930ffe 0x1d9c010840503f2 0x46422e41938ffe) (w 0x1d9c29088368233 0xc942164521880a 0x1a2c00c852104ee 0x3e401086ff032a))))))) (q (q (q (q (q (q (w 0x1d9c00a81330416 0x126200cc7ff080a 0x1f40c98019087a 0x7e40dc817502da) (w 0x4cc10580f900d6 0x60c3ff8405002a 0x663b380150e1e 0x29020c9c18303ed)) (q (w 0x1d9c00a84050306 0xaec1e440198032 0x540c984048a43 0x45438341938ece) (w 0x17640e5846103f2 0x7ec02f8133043a 0x1d9c00a84050326 0x1c1200cc0190a1a))) (q (q (w 0x176638881938a96 0x1ffc202806b0031 0x18ee15d848e8033 0x7d22a1c5430b65) (w 0x1524388407d80fa 0x1ac0d581f88b67 0x65c07c84050306 0x1d9c00c870b0336)) (q (w 0x61a00ac7ff002a 0x8143cb401982aa 0x101603481f4840b 0x24c23b3c1b70cd9) (w 0xba3ffc08d07ca 0x6a407c46338c66 0x202627686f0900f 0x144a372c9bd0dc9)))) (q (q (q (w 0x159411c484b88c2 0x5644c64565815e 0x237602284e890a7 0x1582498c34509c5) (w 0x13c2b0496f8112 0x26f605383d292ef 0x8fa11ac0a30469 0x6d40f94a7d807a)) (q (w 0x2a4e4f5883a9523 0x228254ac30f1131 0x94c4c04a978726 0x1f840ba84989533) (w 0x2a7603781f49537 0x2a0a54fc11503e5 0x44c4034a83865a 0x21aa0fbc1f503ee))) (q (q (w 0x247429846698cd2 0x17ec333891d878a 0x21aa550c7830f12 0x1b3a3ebc41f0fae) (w 0x6940f24aa384f6 0x282e10b8a0a954b 0x238a553c2530471 0x54c4c64915922a)) (q (w 0x1c6408286e29553 0x2ab602683809557 0x151251dc0151475 0xd14510417b82f6) (w 0x2ac600a867a955f 0x16da4cfc08b133d 0x55c0f545b7802a 0x8fc24a88b883d7))))) (q (q (q (q (w 0x2ace05789c30696 0x1d9e3b3851b11c5 0x7d255ac51b09cd 0x291255bc1b9148a) (w 0x71c0784a45807e 0x9a43664ab98242 0x2af63af870a9577 0x139a55fc4a114e5)) (q (w 0x11c4924ac1836e 0x18a607b86289587 0xf1a562c30f0ee1 0xf9c2e249e193c2) (w 0x25e618889788b8b 0x1722563c1bb1339 0x23aa564c3eb07ce 0xfac2e248eb8732))) (q (q (w 0x2b2e2398a068b8b 0x42a12fc0a304bd 0x7f42b1410b800a 0x2b3e2558acd83fe) (w 0x4e451fca3f1451 0x2b463e881150056 0x2062569c34b10f5 0x18b42454ad587be)) (q (w 0x2b661ee842095af 0x2b6e1ca8399136d 0x155256ec2170439 0x543c44adf8126) (w 0x29e60888a7895c3 0x2b8e2508ad71561 0x12cc572c2c90935 0x14cc24283c68967)))) (q (q (q (w 0x204c417891c890b 0x2b6618e8ad8923b 0x32a573c0590aa9 0x22c11585b90ad6) (w 0x16e620780150496 0x5404b83dd0fbd 0x17dc1da440f881e 0x1f7e1ef89e8876b)) (q (w 0x1572574c1a50b6d 0x5456a4247848e 0x7fc07e81e295ab 0x3f456f855c95d7) (w 0x291c0c082490206 0x15b440188fb0452 0x112a576c0150a8a 0xf742984437886e))) (q (q (w 0x540a3887e95df 0x15742c5843290ff 0x10cc27884d895e3 0xe7a579c61301e2) (w 0x126a136c26d0be6 0x8a20b6c16d02ea 0x45451f439f828e 0x28fe21884dc8be7)) (q (w 0x123a488c1391221 0x2bd621888f30c7e 0x29024cec1b91339 0x20843884af7821e) (w 0x2be647c86e69043 0x2bee3ad83dd0e71 0x2bf6128825501f1 0x10841c7830d0e41)))))) (q (q (q (q (q (w 0x5bc12e4aff883e 0x26a580c239047e 0x126a04dc55b0af2 0x288c11f44bb8976) (w 0x12ea581c1590476 0x1e1c3664b0582ae 0x107c1c78698960f 0x1a0c4e54aff95fe)) (q (w 0x2a2c4e546c58d8a 0x2bfc36283ef0eb6 0x1a3418586968d8b 0x11dc22d445988b2) (w 0xf7418687148d1b 0x1a8a34bc41f0846 0x2be4379456f8ade 0x2b9625b8ae49397))) (q (q (w 0xdbe2fd836f0789 0x1e12473c38f11cd 0xdbe3c7878306de 0x1e142f783bd06e9) (w 0x1c3a57cc7830f1e 0xf743474aff871e 0x29d436e4b098d36 0x1b0c046873694eb)) (q (w 0xed61da8a108d87 0xfb61f683e90b91 0x263a1b7c09706dd 0x16da3eec1050fba) (w 0x44c5204b0b833a 0x1c9402e86e6961b 0x2c3e2b58a108e4b 0x14b429882df02d5)))) (q (q (q (w 0x10de2c5843682d7 0x2662ad85790131 0x1c72298c25101f1 0x1cd22adc71b0942) (w 0x1dda2bcc75307ba 0x1ae238ec277132a 0x11411c49958faa 0x2c4e19786429623)) (q (w 0xf2258ac3df0d71 0x2a2258bc0950582 0xf0426e4b19820a 0x1bec0a3874e8783) (w 0x1a2634486fa9637 0x1bee1c8805315f1 0x2be6352839b0e41 0x1a0237ec39b0df9))) (q (q (w 0x2be418686990736 0x2c1a34cc41f0842 0x35c3454b1d809a 0x1acc1cd875a963f) (w 0x107431e878e8eb7 0x1bf637e86a09643 0x108c20f83dd1515 0x1a641ee875a9647)) (q (w 0xc2c3b6475b9646 0x107420f842115f2 0x2be62ad87228edb 0x156e391855b0a65) (w 0x13ea591c2cd135d 0xc5c16e877306ae 0x1e3c33c84610f46 0x1ef434b44fb8f22))))) (q (q (q (q (w 0x1a643ad8b090e76 0x1a664ea83848d2f 0x1a623adc2730771 0x252c3d34699851e) (w 0xee23d3c28f13aa 0x252e1c08387054e 0x180a584c4610f15 0x163e18584230b1e)) (q (w 0x21ba45ec0611179 0x6444ec486f88c2 0x21f60a3887c93b3 0x128433b4b25856a) (w 0x24d649a888e964f 0xfbc3414b298596 0xe4439546839516 0x222c39b472b8d5e))) (q (q (w 0x1f6038807c9517 0x97a55ec1791579 0x54115425f84a2 0x8b600a822c8457) (w 0x8a2117c015045d 0x543084229802a 0x1ee600a87b88c23 0x249a20bc417131d)) (q (w 0x10243ef49278826 0x105620a8b168fbf 0x24523b7c03f0edd 0x99c4cf41a98352) (w 0x103620688ea922b 0x2b62475c1bb1565 0x7440e6498f8812 0x267e00a89e0839b)))) (q (q (q (w 0x20023b4c4190ed1 0x5447d480184ca 0x106e20d878691f7 0x17aa335c0150cd5) (w 0x5449944098812 0x180620986008bd7 0x1b1220cc4191361 0x54552440b8816)) (q (w 0x24ce1328aea8d8b 0x2582305c2670c15 0x541cf44138826 0x106e134841a873f) (w 0x2ca23eec2650fb9 0xc34179496192c6 0x2786250873e9363 0x120e41788630905))) (q (q (w 0x123a551caa30da9 0x64434a4aa589aa 0x29c234ac1471636 0x9ec3994ab3865a) (w 0x236a56cc3771142 0x128455f87c509ee 0x236e18784168f8b 0x31a575c1770fc1)) (q (w 0x43c40f40c7811a 0x169600085a4903f 0x26de2258009136d 0x24e258bc1b500f9) (w 0x22c115493984ee 0xe2449e4b1b8496 0x1eae1f287aa927b 0x20f2063c0c7152d)))))))) (q (q (q (q (q (q (q (w 0x2a72594c27701f6 0x6e454e4b2b836a 0x2cb6037881a953b 0x293a20bc30b082d) (w 0x1e7441f41a98352 0x1bc2d14b2f836e 0x17c4244b31836a 0x212416989969667)) (q (w 0x25f42d14b3580c2 0x1c0427680690702 0xe3c1c487110e1a 0xf744778aee92fb) (w 0x24d6166893491df 0x154a577c04703f1 0x1e744cb4b37883a 0x20ec035879d836a))) (q (q (w 0x2cee00f868a9673 0x43c0f981fb067e 0x8fc1598a5b0dfe 0x1bc01e8aa70e02) (w 0x85a0f9c04d007e 0x7d4087821d030a 0x1a8c0f981b5132e 0xace1ef840883e7)) (q (w 0x1a2c185801f0dfd 0x7c40fd833f0efa 0x2a9c52d433f821e 0x280435c477d847e) (w 0x21c05780a30e06 0x7cc3834b3d8efa 0x1c040878b3c83e7 0x1840da8b2b03e2)))) (q (q (q (w 0x1a8a0f9c1f300be 0x1c340f9839b1666 0x2cce00d80ee83e7 0x2cf63b785391489) (w 0x87402285031581 0x2cf43db833f0efa 0xcfe0db87070d46 0xcfc02f806103e9)) (q (w 0x17c202433f836e 0xe3c1cd87010d46 0x2ce419f81f2880b 0x1c2c00a86f5166e) (w 0xcfe2df86fe83e7 0x223a3dbc06b1639 0x25c411c82cd10e6 0x1b3437d8703015e))) (q (q (w 0x1c042c786ff003a 0x2cbc21e81b51662 0x1b7c4ec868b0f6e 0x1a8c1cd870708c2) (w 0x1ede07086b88b1f 0x7cc59b8b350b1d 0x21ce0da82388b1f 0x1db22c7c58f0e15)) (q (w 0x36c06b801d162a 0x180c31c886f0d16 0x27b4380476d8f12 0x7434589d9071e) (w 0xe6c2df497180d6 0x9c37f80db0d46 0x1b7c3b6870312e2 0x21f4384476d88c2))))) (q (q (q (q (w 0xf5c1e982b5059a 0x1e24301841f09f6 0x206a43ec8f30c7e 0xe6c38086a300d2) (w 0xcfa4b8c389071e 0x1ecc381897110fa 0x1b7c294876d0d9a 0x7cc59b87070dea)) (q (w 0x27435c433f8b1e 0x2763d983df0d9a 0x1e344478b250e11 0xf5c37f809d0e06) (w 0x14a43c784fb0b7e 0x276479863f008a 0xe241c783810e01 0xf4022809d0edb))) (q (q (w 0xcfc38386f50dbe 0x1c2c59b81f30b1e 0x1bf446987bc813b 0xcfe02680690d3a) (w 0x1bfa2c7c06f132d 0x180c2df87c31676 0x2ca4577469d8f12 0x1c04037876d070a)) (q (w 0x186c34e8389071e 0x2740f987070cf2 0x7ce0da823e813b 0x2c54381469d82b2) (w 0x1ece20183d08dfb 0x1bfa3dec25910e5 0x148638487030a42 0x276387809d0e15)))) (q (q (q (w 0x43c0e980810439 0x2a744e081f90092 0x20603781b90692 0x28020e9c3891559) (w 0x1c0435c838f011a 0x239c35c487d8e1a 0x1a435148e78e02 0x276647c85b280d3)) (q (w 0x25f61cd897d0d45 0x13b420f84830c09 0x1c2438884050666 0x23e2202c70d0e02) (w 0x278a241c71112fa 0x264c26e829909e2 0x1d34218833306e6 0xf6c2bc872f0eb2))) (q (q (w 0x1e3c3c888f907b2 0x19e432487830bde 0x19e432484828e5f 0x1d661998a3e8907) (w 0x2cc447387bd0905 0x5ac40c44839672 0xf7420248e787ba 0x2742a48711036a)) (q (w 0x25f63148618880b 0x2cac08789e380be 0x120c202806f132e 0x152450c872e880b) (w 0x76c10f869d080a 0x1c42397c09d0906 0x1c22500c70d1182 0x28fe383870d0f36)))))) (q (q (q (q (q (w 0x28041c4838504ee 0x7ec037899701f6 0x101439785491656 0x101604e84830d3a) (w 0x120e597806b1075 0x56421d85490351 0x1b720d4c1b7047e 0xe3c47786b30df6)) (q (w 0x1c0459a806b09d6 0x2cc42418549148a 0x8e412081a9165e 0x1c0c04e8405036e) (w 0x101600a86f48353 0xcfa241c8f90e21 0xe6c351433f80e2 0x299c4ec809c8df7))) (q (q (w 0x152404e472f8352 0xcfc332876c93b3 0xcfe1c7839b0e02 0x299c3c1856b0e5e) (w 0x101424146658352 0x1524380838f0907 0x120a397c1a9013a 0x28fa4ecc1a913b2)) (q (w 0x199c4734a01802a 0x113428787110f12 0x19e430d8399072a 0x28042408707002a) (w 0xe241c282770986 0x1bd42a4809d00de 0x27643b68aef01f6 0x2740d4872f00de)))) (q (q (q (w 0x6a4040872e8353 0x43c0c340818cca 0x20438141a98336 0xf5c3378a708103) (w 0x9044f3896d0d72 0x4f4517466590e6 0xad426b81a90c96 0x9441e9832d01f2)) (q (w 0x1ae41eb8a7104aa 0x21cc12089e712da 0x1c3438484310cca 0x1ae41eb8ab28353) (w 0x192e47a878f1326 0x27438484310352 0x9a0d4c70d0e0e 0xf5c06b83d3059a))) (q (q (w 0x9044f3896d0d72 0xdca332c83b10e6 0x29c4288832d0886 0x1ae41eb86570bde) (w 0x1e3c3c487830c96 0x1c0434e866511ea 0x2cc2325c70d09da 0x2040d4864b0d3a)) (q (w 0x25c438684ed0e0e 0x8720d4c0810e22 0x192e32d805f025a 0x6a604e85490351) (w 0x110c1b983470e01 0xf5c1e8832d1326 0x195c276878f0a22 0x1e0c2f786f515c2))))) (q (q (q (q (w 0x199659687008887 0x1bd400a84430e0d 0x110e38689710e22 0x110a397c047121d) (w 0x2742a480810352 0xa9c15580848353 0x110e52e86fe8557 0x6a4473c34b07a1)) (q (w 0x14fc560490f8102 0x27660db82390696 0xf5c04089710f1d 0x276420249e7921e) (w 0x6a448789e70102 0x6a643482fe8103 0x2a4051883b1641 0x21a60408b311432))) (q (q (w 0x1e0c2b5833f1041 0x1c0a19fc86914ce 0x198a434c6cd10fa 0x144412783310572) (w 0x21ac46683c7037a 0x1c2407c86b909da 0x1c1c38687030e22 0x181440986030bea)) (q (w 0x12e420f86070ee6 0x2a40518868849f 0x17c314824e90d3 0x7e425c810f0f1e) (w 0x10c01e80a31656 0xcfc040808710d2 0x28640348380849f 0x114127839b0712)))) (q (q (q (w 0x1a638184830102 0x93e01e80450ed9 0x1ae2034c08100d2 0x1e3c19fc71107de) (w 0x2bc241c405014a 0x1a6040806912e2 0xf402288910939 0x21a459881591062)) (q (w 0x2bc040843d00d2 0x101441040698102 0x93e040824f00d2 0x1a412789710905) (w 0x10c47b40698102 0x2742a48068849f 0x120e02188dc80d3 0x1524021803d14f5))) (q (q (w 0x10ec0348081013a 0x1e963d2879890d3 0xb3a127c24f0101 0x554267849b05f2) (w 0x3e423e8197096a 0x1f04087827104e6 0x7d40fc84e703aa 0x1524021803d008a)) (q (w 0x21a404e8081049e 0x13ac3d2424f80d2 0x2bc20284e70eda 0x204021803d008a) (w 0x18ea034c24f00d2 0x1c3a040c6ff0862 0xd6c45b424f80d2 0xd24274435b859a))))))) (q (q (q (q (q (q (w 0xd1c43d44058372 0x21a64888b0c8f4b 0xf4243ec2c70741 0x1ec11f4891943a) (w 0x23de03689c691bb 0x1d72487c34b0f3d 0x24ac2ab475d9462 0x15be2b786e09257)) (q (w 0xf124b8ca8b0e69 0x17dc4e3c0cf012e 0x33c21048d391a6 0x244125899e8843) (w 0x2a824cfc2bb019e 0x24406780151616 0x247e067891e93b3 0xe6c4f3c0d50d45))) (q (q (w 0x28661868b1e9403 0x164606781050b21 0x1a2a4ecc24b13b1 0x240c3824a1d931e) (w 0x24be49786d8945f 0x1d0240cc0cf1031 0x33c3c749e193c2 0x1c5418587368f1f)) (q (w 0x299e15d88d0947f 0x1b82538c0cf15c1 0x29ee067856f11fa 0x2a2e1c0803f09d1) (w 0x2a86367830b0db1 0x107a556c90b0da9 0x414343441f819e 0xaec48f46938d26)))) (q (q (q (w 0x6c60d88a5a9567 0x8e2570c0510835 0x21520d8c23b0362 0xcb42e54b0b8376) (w 0x172e0678381070a 0x1d3a586c0a313bd 0x4443464b158616 0xbd415d8b148d1b)) (q (w 0x1d1258ac0cf05ee 0x23e437449e193c2 0x204c33f4b1d8de6 0x19e233fc0cf105e) (w 0xed43844679819e 0x251435143b58d72 0x2af4187811c928b 0x2c3208ec70b0d16))) (q (q (w 0x33c3c44b0d84b2 0x230a590c6030f13 0x295c1e148c3819e 0x1c1252bc0cf0576) (w 0x1842592c0cf013a 0x1dea2dac7ab0b6a 0x1bc0fc477b819e 0x32606780c88f57)) (q (w 0xdca066c0cf0199 0x33c2114373819e 0x32e06780ca8847 0xf1a3e1c0cf0f85) (w 0x33c1e243c7819e 0xf0e06783c2878b 0xde21bbc0cf06ed 0x33c1ba4379819e))))) (q (q (q (q (w 0xf2606783c886eb 0xbd2179c0cf05e5 0x33c17842f5819e 0xbde06782f685e3) (w 0x23023c3c0cf0f0d 0x33c45f48c1819e 0x23f606788fc917f 0x18d247fc0cf11fd)) (q (w 0x33c3cc4635819e 0x151606785448f33 0x1e0a479c0cf11e5 0x33c33d4783819e) (w 0x23ee06788fa8cf7 0x1e1219cc0cf0671 0x33c2f54785819e 0x257e067895e8bd7))) (q (q (w 0x1e42142c0cf0509 0x33c1304791819e 0x27a606789e884c3 0x264a3cdc0cf0f35) (w 0x33c2574993819e 0x1e8e06787a2895f 0x19a233bc0cf0ced 0x33c2db4669819e)) (q (w 0x245606789148b6f 0x2ac2562c0cf1589 0x33c5714ab1819e 0x1216067848495c7) (w 0x1dc243fc0cf10fd 0x33c48e4771819e 0x2bb60678aec923b 0x2bd256ac0cf15a9)))) (q (q (q (w 0x33c0bd4af5819e 0xdbe067836e82f7 0x1f72400c0cf1001 0x33c58347dd819e) (w 0x19ae067866a960f 0x13ea574c0cf15d1 0x33c58444fb819e 0x2c9e0678b269613)) (q (w 0x26c256cc0cf15b1 0x33c4b949b1819e 0x1a5e067869692e7 0x23d23c5c0cf0f15) (w 0x33c3eb48f5819e 0x1a606780688faf 0x23ba290c0cf0a41 0x33c4b648ef819e))) (q (q (w 0x276067809c92db 0x16fa063c0cf018d 0x33c3d645bf819e 0x23b606788ec8f5b) (w 0x93a46cc0cf11b1 0x2c3c3c140cf819e 0x2c3e2fd8782849f 0x13fe32a84ff01f1)) (q (w 0x1ae437a824b073d 0xde21cfc7110e12 0x9ec1bc47f98ff2 0x1f8e3f189e89653) (w 0x27a62be882f0789 0x1fb23c9c793030d 0x16140664b2f858e 0x24e649c82f4966b)))))) (q (q (q (q (q (w 0xbd259bc7810841 0x207c21f4b3984ee 0x18a440381331222 0x201e08a8a2903f2) (w 0x18e421082e10995 0x222a40fc3110c06 0x22c0654a2987ae 0x8d60da82349677)) (q (w 0x108a57bc13315ed 0xc2c59fc57b0c06 0xd3c3214b41819a 0x2d161a388d49687) (w 0x1512416c82d0841 0x204c4794b478b0a 0x2d2e0a388fa9693 0xa9e15682a7116d))) (q (q (w 0x30455d819102f9 0x2aee06e86a2855b 0x37c35c83df0e09 0x36c3514b4d81ae) (w 0x2d4606b86b8969f 0x30c290860f05ed 0x176c17b40c385da 0x30c1bc85ed0a43)) (q (w 0x17b63b28a648187 0x183e1dd80c30d9a 0x276c1c785470e1d 0x1c141ee830d0e22) (w 0x9ec24082bb0c1e 0x183c5a6868a8c1f 0x120415d80c30d9a 0xaec291827b0776)))) (q (q (q (w 0x10b438740c384f6 0x1c0a291c3930722 0x296c0f9460f9142 0x5437a8b2b0416) (w 0x2a14339883b021e 0x74458883808ecb 0x43c1c48765043a 0x20ec595805f036a)) (q (w 0x276e00a86f50ce6 0x8fa12dc01504b5 0x6d4087825b14b6 0x1bd4339883b1656) (w 0x2504227425b802a 0x2c1430b87090862 0x150c20f82b50c06 0x2b04382870d07be))) (q (q (w 0x1d9428e83ad0752 0x45438380fb0c52 0x2bc381808713b6 0x2cac02f80a30d72) (w 0x96c02280150dea 0x1c2a30bc83b0ce6 0x194c23087658aa2 0x1c1c07d838704ee)) (q (w 0x1140fd89db022a 0x3e4105870f04b6 0x20ec595810f0c2e 0x96e00a86f50ce6) (w 0x96c329c0cf0e09 0x2cac30b80f90416 0x43c08a80150dea 0x29f212dc6731076))))) (q (q (q (q (w 0x2a443394617836a 0x20ec08780150dea 0x10453549418ce6 0x185c37a49db815e) (w 0x2a6411b4a7d802a 0x1c3a542c0150dea 0x1a7421d4a918a9a 0x454020803d1172)) (q (w 0x2cac37a4b0592fe 0x1a44834b11802a 0x2d4e5488b4d8a1a 0x2d56339883b0be6) (w 0x21ec514c2411451 0xa042d24b5790e6 0xccc20a837909ba 0x17ec3338b570e06))) (q (q (w 0x18bc31387f70c92 0x1c2c250848b0c56 0x17cc383843116aa 0x19cc09e8a5b037a) (w 0x1c0438686cd04ce 0x1bd43be87110e12 0x185c41d8941002a 0x13401f803d0082)) (q (w 0x5437a883b160a 0x185a0dec6731622 0x5437a81bd02b2 0x1bd442386731076) (w 0x1c0a0dec673002a 0x2bc35c87110ffe 0x1bd432d825f0a96 0x17c35186cd002a)))) (q (q (q (w 0x6f4339820b0e1e 0x238c034870d0e0a 0x10ec10581d50e1e 0x5437a815914b6) (w 0x20ec08a810f037a 0x143456e42818ce6 0x6f402f80150dea 0x8d612a82348c4f)) (q (w 0x14c2cd83910859 0x6f402f86a30e02 0x2b022cdc3e50d9a 0x166c199870d0a36) (w 0x21c05780450e06 0x3e411a86b9047e 0x1c44313870f0416 0x96c3808281150a))) (q (q (w 0x5437a81f9021e 0x96e0de86731076 0x1c22140c7fd0b39 0xeec19980c31062) (w 0x30e37f80150dea 0x96a2cdc4ed0e21 0x19cc00a86f5036a 0x61c0b980f884b7)) (q (w 0x56410b82371526 0x7bc41d80150dea 0x6f4339825b03da 0x19cc53e825a842f) (w 0x6f432d8a5a8c4f 0xf441d80150dea 0x13b4140462b84b6 0x179c1bb4281952e)))))))))) (q (q (q (q (w 0x1ebc2ce82770cae 0x19b4522843b09d6 0x7ec29482810e1a 0x1a8c1c98217009a) (w 0x18ac107870f00be 0x7b40f787ab0e02 0x6f4339825b0c4e 0x1ae4063870c842f)) (q (w 0x85c38887d5167a 0x1dbc02686a30d9a 0x1c04315820f0e1e 0x7b40f787ab00be) (w 0x1bd43138673037a 0x1c32063c25b002a 0x14f452287110ace 0x1c0c43d83d70a7e))) (q (q (w 0xe4c3b78241018e 0x104315820f0e1e 0x1c0402f86a303f6 0x96c0f681ef0f56) (w 0x1bd43138673037a 0xf9453240c7802a 0x31a0dec3dd0e0a 0x5bc07c41ed81a6)) (q (w 0x21644d18113039a 0x44c4cb41ef907e 0x7dc32d80f9042f 0x1bd40f680c7015a) (w 0x5bc0f941f7802a 0x2b40fb825b90e6 0x7de06380150dea 0x5437a80ad04b5)))) (q (q (q (w 0x36446b425b818e 0x83c0fa42818e0a 0x159c06782808acf 0x21cc0da81cd01f2) (w 0x1bd405681ed04b6 0x7de0fb80c7002a 0x20e42a5859b0c8d 0x1c141c7832484b7)) (q (w 0x297400d868b04b6 0x10c4196882306d6 0x84535834b0e1a 0x1bd405681f70b3e) (w 0x1c2438380c7002a 0x236c4f2848a84b7 0x1534388870b0942 0x208c12d870f0a8e))) (q (w 0x8fc09e801b0d16 0x29ac1a5870d0862 0x27c438487070042 0x31c05681f70b3e) (w 0x12dc0150dea 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26910736390),(10,516155),(11,129207784546474),(12,1058442681200779430),(21,9150666051479267508390),(47,12416393279),(52,1117019163706990689),(61,8080642281020750913695),(62,968374537145278527),(64,109415387251655096578826282),(76,2139957435934103912454),(77,3320675157441081589766),(78,1117024664419754081),(97,559611163893580434043348639807),(98,1544768759129128982),(99,1294399),(100,1288063580369010710),(101,157234323775514),(102,157234323775510),(103,136354878382177),(120,222104838832168),(127,3800263492206267260938),(128,13208413748962376736809),(133,10847144907794660253719),(134,3763379007409476419590),(140,1040455773099507878),(141,1094503917638443174),(142,72540862307588774950199334),(165,13355924648406880313355),(176,32342344752912631104512017),(180,61147003124512628533347499552801423432),(181,7707625169460437423097580949741640),(182,129206173704365),(189,279249568330498086),(201,2072672),(212,1085484072322023622),(216,8965964399368870363290),(222,87419563778139),(223,1378133375638200343),(230,103916131229846),(231,9298276039463033012434),(233,118211593576471),(245,1139539913509134509),(246,1237055),(247,8966158054153384050838),(249,102816619511962),(251,14698340415),(258,299606879753503323454850826265),(259,2103172047373022330904),(267,1040434330542088342),(268,136351858475160),(269,120410080493651),(274,118760544583766),(276,1414163272303001642),(277,1414163272303001626),(278,1414163272302936090),(279,1414162721943142426),(282,842273747243450525),(291,14314948153214964662301),(295,50031940067357),(301,1035948322764546111),(303,12550840477),(304,3394610777814538248221),(305,157236270161951),(310,36271058496239748084465688),(322,846849518089030855946956030024),(326,1040450275608436886),(329,1040423333815083071),(330,8486466158589753508040),(339,1058466323519627465),(340,128107534688406),(341,7416487435122425118868),(342,11142342353119804121105),(343,127007620407462),(345,34760196392146838866862102),(347,3357685767219580567558),(361,126456253759655),(365,1139539913509036205),(370,13577312602188029493265),(373,130306826453197),(376,1504246261309063238),(377,183623811194954),(378,183623811194950),(379,183623744045126),(402,3579064710502269050897),(411,4206245004558790656072),(412,846853145309220565352855535686),(415,138548934877277),(416,1094498968963555482),(428,133605831155925),(429,8670956116774760267930),(430,133605831123122),(439,29319845736439719051878431),(441,1540279456911474758),(442,1540279456911474710),(443,1540279456911376406),(444,1540278906820018198),(447,10671579194),(463,94909975052706117683920943),(464,123709622509772),(467,1013431426891849943),(470,136903762043084),(473,123709622419609),(474,70727916245988002899673119),(475,1117015867454570701),(480,111829881506892948152139803),(481,1558296054712647754),(482,1558296054712647706),(483,1558296054712582170),(484,1558295504352788506),(502,1837521980522823709),(504,37480131907821365445066780),(509,139103053766856),(514,133605831139511),(516,34760196396652087829258262),(517,871585959134056323021737304151),(518,1585333595798102089),(519,37782510941179011878084630),(520,12618090910408166268998),(521,12765628834750780792858),(522,12765628834200420605963),(523,12322934004627232448591),(524,15090724729620757995549),(525,43433863667734),(527,193520556802136),(528,193520556802128),(529,193520556769360),(530,36574286124867379909812249),(534,2039904),(539,117581244339748101895807014),(545,126458200178759),(556,1080977169931051089),(564,157236001693727),(565,1040432130981437511),(577,16309305499),(578,7708172341677700124820318760296474),(598,33853797224871843798024232),(599,4464634540575601393744),(600,1139543212648317098),(601,1085496716705767594),(604,1135026963334570077),(605,1058458625931321514),(606,8892375592454766067885),(623,9335146991469098057834),(624,10603716663),(634,13651153627726985224245),(635,14020088512500382261301),(637,307045703955184262902547415102),(638,1139547611231699122),(639,1121529913046040744),(640,1139544311555875029),(656,233651523108934),(657,5973401625),(664,851283145454321821),(666,9150688574425945243852),(671,136355885326525),(673,29319808829433625991946266),(674,3539006),(682,26105430022),(683,13651153631026661179442),(684,26373865478),(685,940910601039015841510602686524),(686,213308745809960),(687,27179171846),(688,27447607302),(689,224853617901608),(690,120410080772283),(691,1121496924475957398),(692,3481969),(693,3514655),(694,3547451),(695,136351656902713),(697,3514641),(698,2454451367623817491130021256298518),(699,3547417),(700,9298212975316300472413),(701,3383583),(703,2547999),(705,1121496924475826326),(706,3547423),(707,8707921672960638042284),(708,220455571390504),(709,3187043),(710,3187015),(711,118210050842790),(712,463904850170994730),(713,3350823),(714,3186987),(716,2711851),(717,138546586230899),(718,13872496542762007986201),(719,12215238719),(721,1035928531555958934),(722,2140065535520910950406),(724,168780672630856),(725,3088695),(726,3449143),(727,10588710351726105116694),(728,3547447),(729,1974396),(730,37783396492986988307562525),(731,32989308665882),(732,4612122900030191558685),(733,1711498158918041660),(734,1288077325875011610),(735,508960090113040446),(736,195168951697480),(737,3285347),(738,1824026575072108616),(739,1053956124809027743),(740,224306009833544),(741,65289927034732198289334346),(744,32039633624114613744893962),(746,3383631),(748,1015904),(749,3481935),(750,3514703),(752,3187027),(755,3383639),(757,940939013525403965817992208413),(758,123705729196123),(759,3514711),(761,127005942538415),(762,3383643),(763,2842911),(764,9187519004480523329721),(765,3514715),(767,222108463186019),(768,409871001766641726),(772,1589839395187032124),(773,11437373169657520209951),(775,12618554794363924963350),(776,11585118278274758623261),(779,102816619511959),(780,842274846687953050),(781,3449191),(782,3481959),(784,534850550051423518200377278608),(788,136351858401432),(790,3481963),(793,1661872246186188808),(794,4612208486017445355549),(795,3948017612972844769342),(797,13355924648408021327914),(798,1135030266030686301),(799,3416427),(800,3023201),(801,378344154972897286),(802,3383667),(804,3449203),(805,9150427335406289895487),(809,136354878718135),(810,16376553698),(813,102816753819802),(814,8523382168583801094294),(817,36573880323514957748928556),(818,120411020255318),(820,4612231017210392854588),(821,32989308600346),(823,128657021952174),(825,12215107647),(826,8486322025807343861928),(827,563013732344234046),(828,3440702),(829,3473470),(830,34760417753075723381891134),(831,1032498516613678037151657975890),(833,76169927396920719559073873),(836,8855274904080005603375),(838,1121523314097250473),(840,8265069165717538734161),(841,8486322008206566809616),(842,594281947880267333963476230187),(843,871585959134110393705593700449),(844,74962256293718162583183510),(846,1058448729051619482),(851,1117015867252736089),(862,106393515870361244291309648),(863,7600878270131204579382),(864,129206173802669),(865,8855419025868774957083),(866,11437499272096421175318),(867,8486321992267675230262),(882,9150548930945954291766),(893,83571004678233),(894,119857237205085),(910,911193692718559914615343013959),(914,8043744286519219970071),(915,9298212923638247186507),(917,8855401009271242760281),(918,7896134288640320413774),(919,14161477815),(940,111829881547431942942285874),(941,9150593986187239162008),(942,73450766923757856256327884),(943,95667176218673),(944,12322934001327489499206),(945,14832836817),(946,1843312),(947,9298253512116429856951),(948,391843957598208031),(949,111227595520068409375907920),(950,945838393240854617),(951,12617998487),(952,4612194984014522073136),(953,3449209),(954,1094503917638443206),(955,13577312604388730871887),(956,119311441690777),(957,4464634536726975152184),(959,13872496542763753201752),(960,2892063),(961,3506238),(962,34086941048854),(963,4161003542),(964,3383358),(965,544992735422562360),(966,1058466873409683663),(967,53332488683582),(968,53332220182590),(969,8597218666330316988586),(970,36574286196931022469922886),(971,3099395317540793450536),(972,544999332492329016),(973,4243233078742872473638),(974,1035930730914758806),(975,120960977617055),(976,1504264404458922058),(977,4464634545523806371902),(978,120960977658043),(979,9150666051479267893455),(980,1094495670428688586),(981,118209782366374),(982,4464621029225822404656),(984,309521584070549424160954171448),(985,1139531116342124698),(986,91277699689437103546294314),(987,10268844060),(988,1360145915297792047),(989,1094478076094898346),(990,1139513522344140954),(991,133603280773279),(992,1135043461982617785),(993,1585329197751664657),(994,4237642543515028428393852329292736487647207468),(995,102261762416683),(996,1288082823433150489),(997,10537345120),(998,121504357154906),(999,10536878104),(1000,1044962122311065775),(1001,1139547611231568050),(1002,103914385932346),(1003,37783396492990289057349692),(1004,1139513522008596634),(1005,3514721),(1006,31133049948876931300982831),(1007,12765583798204147130397),(1008,9298240006267967209642),(1009,11621863147636018077725),(1010,3416379),(1011,2580767),(1012,111225787599529900205940815),(1013,1013431426891784399),(1014,1040449725382910154),(1015,3481903),(1016,1135043461982617789),(1017,1058469622188712090),(1018,1914089222441615402),(1019,3449175),(1020,1292580927314640918),(1021,3247018808627530293273),(1024,56628540211247),(1025,3547439),(1026,128658296430691),(1027,614091408020873337216225706134),(1028,9150404784419448447030),(1029,1040432131183337622),(1030,1139531116342493384),(1031,9150593984536427307062),(1032,9298167934925336166493),(1033,3416445),(1034,1035946125889749142),(1035,213310893555784),(1036,53332488618046),(1037,120411020517526),(1038,12483739711),(1039,1855545175393804336),(1040,1135026959375073342),(1041,12214452287),(1042,1062978718233223343),(1043,2039932),(1044,1094504467595583658),(1045,12617969311018801094687),(1046,184174707966032),(1047,3416411),(1048,8670987648019868377263),(1049,1094503917571162290),(1050,1085494517078286505),(1051,1044962120432017583),(1054,13208413754460270542886),(1055,1094477526070509718),(1056,8265123215508995563547),(1057,118761685950614),(1058,14430150809),(1060,102816686727321),(1061,13872496542763753201720),(1062,119853948723275),(1063,1135028614817284268),(1064,8486484158686758821927),(1065,129205234262191),(1066,1053945129088696474),(1067,10551947485560401289245),(1068,1094477526070542490),(1069,234211372563513350),(1070,3947837444795876573190),(1071,13872496542212319518776),(1072,13872496542762679066649),(1073,3416435),(1074,11142315339769518088230),(1075,9298167940976341516444),(1076,127008761110697),(1077,14020088512500852293692),(1078,13208332681418425950255),(1079,111225640025575111036100625),(1080,931000429492393648415188647990),(1081,103366643867802),(1082,123709756620959),(1083,120410617757855),(1084,120410953302203),(1085,120960977617083),(1086,8302021240799134081227),(1087,481918149437308975),(1088,986391134678106271),(1089,186372858675272),(1090,1058466323049865370),(1091,13892837422),(1092,85770296074299),(1093,14020088508102268911676),(1094,129207382008015),(1095,14765744330),(1096,990912329042026706),(1097,1094495120404332698),(1098,972895730905194646),(1099,123709890977992),(1100,13577366650333239574576),(1101,121510599155912),(1102,8302021239699286474902),(1103,123709488251030),(1104,12618090910408166268950),(1105,118211594494102),(1106,1058469622188753101),(1107,1843324),(1108,116011027480730),(1109,119311374598343),(1110,120410617782426),(1111,123703447691379),(1112,101716906573991),(1113,1094495120471548054),(1114,1139539913039519898),(1115,1058466322915647686),(1116,1094498968359362743),(1117,124807925784691),(1118,101167352160409),(1119,1288061931101593622),(1120,4612231017210124419128),(1121,414381199000584218),(1122,15090724729620757995530),(1123,4612122917624525439038),(1124,1099011915513651410),(1125,1121520016703504534),(1126,3579082731499056414746),(1127,7505387856700126030729720984199195),(1128,13356005721448725102666),(1129,3394610782212584628246),(1130,1040449725517127830),(1131,1013413832088191132),(1132,3579082731499056414794),(1133,12322934004626561294353),(1134,66196621566123641020866714),(1135,3911061066183834943494),(1136,1139539913509396685),(1137,1099011914909311159),(1138,13577312604388663763017),(1139,133605428519066),(1140,1085494518957400233),(1141,1094503916765667511),(1142,409861654910853142),(1143,4612208489316584456252),(1144,4612208495364301086808),(1145,3407934),(1146,563003285641347101),(1147,133605160050847),(1148,563003285842886718),(1149,32438948806682),(1150,279253966913945622),(1151,4464503913093844582425),(1152,15975159621249294188566),(1153,1585329197751697487),(1154,1135041811372998836),(1155,1974368),(1156,3210111814629971255306),(1157,13208413754460270772294),(1158,824256049930616982),(1159,133605428519071),(1160,1040455771153162409),(1161,8560329705974532849870),(1162,10551803352778528759833),(1163,1121496923670519958),(1164,1058466873409683661),(1165,891425031574052344718489616454),(1166,1032515441575152628765896966170),(1167,436899746692022289),(1168,8707921672962785788108),(1169,127008090284239),(1170,118761685926067),(1171,12322906976431257542726),(1172,134154512908402),(1173,916142128071627735384957280306),(1174,120960976576539),(1175,8855491084563197567006),(1176,1099011914909573335),(1177,11437526291494759424041),(1178,9298240006267967594703),(1179,76171292834334579537576138),(1180,12323397936960361848855),(1181,12618009843415447429145),(1182,118207567044691),(1183,12765709898993713274909),(1185,931039717331005828323848421448),(1186,972895731106177048),(1187,1666456664415027250),(1188,114852565094406983399596124),(1189,74961665925842512922214550),(1190,1085494518957662409),(1191,1121523315976626377),(1192,8966203116541158547657),(1193,1288072928298262554),(1194,76171477315286115515269330),(1195,1094504467595583690),(1196,972895730301067417),(1197,1044962121573015718),(1198,1139544311555596466),(1199,1504253408134668358),(1200,1135036313882026189),(1201,1085496717980950733),(1202,1585329197751664719),(1203,118207567044679),(1204,1630361895557636173),(1205,198465338834984),(1206,4612208489316651565116),(1207,1841989291971141638),(1208,940906974040123966614305194044),(1209,1585335794821431325),(1210,1139544311555645621),(1211,1841989291702673418),(1212,13577366650333038387277),(1213,118761684885527),(1214,9150427335406357004440),(1215,1094477526137757862),(1216,1139514622124392616),(1217,121510733349021),(1218,5030631863957386563715866889134251),(1219,1085496717980852429),(1220,1121523315976511686),(1221,120960977617053),(1222,12617998506),(1223,12987070839973862924305),(1224,17531343052985563827470346),(1225,522480785270915134),(1226,103912170799132),(1227,102816619479190),(1228,1135041812513849533),(1229,8670987648019868508330),(1230,133605831172279),(1231,309517351981630540618521722909),(1232,14020088509751536091181),(1233,1094478076094898330),(1234,1121529911972421813),(1235,1044962122311327951),(1236,1058466323519676623),(1237,120960977592525),(1238,1058462474557808840),(1239,1058470170803519662),(1240,1504255607157899281),(1241,986399382491603098),(1242,1040445877025063113),(1243,59485062437019035034756677438475403335),(1244,36272091640008665385730100),(1245,127006881923177),(1246,990912328102273181),(1247,7707625170669437038695704552898632),(1248,133605160050871),(1249,133605361270971),(1250,1058460275534569670),(1251,12765561280206010277919),(1252,133603213525146),(1253,76170370235846239772459062),(1254,66499000721098271890817174),(1255,133605428519069),(1256,127008023109787),(1257,500916249596007452945182734355896176640080),(1258,9150666051479267909830),(1259,1121523315976560841),(1260,8965680620359905665053),(1261,1053962723153895575),(1262,12322888965331752706065),(1263,133603280773274),(1264,9298240005718076661856),(1265,9150427335406357004351),(1267,10671595544),(1268,1292583676697788442),(1269,101716571013289),(1270,986406529786921110),(1271,7933045790086737297487),(1272,1058448728716075162),(1273,1094503917571096746),(1274,14020088505352482938909),(1275,1842004685268148230),(1276,1824007878944710662),(1277,986403780672577695),(1278,102816485294234),(1279,1139531114798727325),(1280,716158660535656537),(1281,1058449279075868826),(1282,1094503917571219669),(1283,1044962122311000233),(1284,132503232192687),(1285,842274846889312426),(1286,1121529913046163637),(1287,1040428282691272873),(1288,1288079525368029213),(1289,1040448076048335047),(1290,1139531116342476954),(1291,1085481323207401670),(1292,716158658924912719),(1293,1121523865061097589),(1294,12987156414964926521435),(1295,1950092726733496362),(1296,986406529988247702),(1297,1135011021960085660),(1298,1135011021960126620),(1299,1094498968963571890),(1300,14020520895449146466411),(1301,1040455772025569454),(1302,1040455773166624934),(1303,1585390221720780879),(1304,1040449725651321031),(1305,8523413693780991590574),(1306,1666447868322136114),(1307,129204025663563),(1308,1878064824006098994),(1309,11437499272096421175334),(1310,76171182131347188388020378),(1311,8855419053355559501905),(1312,12349530278),(1313,8486511180284925698087),(1314,16376553623),(1315,11585118260682304167978),(1316,14020088509751939129404),(1317,355825057190625311),(1318,1085496717980590253),(1319,9298276039463032750258),(1320,113257281757265),(1321,20065632262),(1322,2140029502325308604422),(1323,3948017612972844777551),(1324,3039585),(1326,126458199138375),(1327,139100771688618),(1328,1094501167718318230),(1329,1094503917571063974),(1330,15100796956),(1331,109412398870107956041179215),(1332,133602945056927),(1333,1053962723422486682),(1334,1053944579802652841),(1335,12322888959833724805151),(1336,3383355),(1337,13355929156955920621615),(1338,9298140884736309698590),(1339,1094503917571219657),(1340,1121523315976298665),(1341,9150404799259163901974),(1343,8892398125847945208020),(1344,1008889887535603799),(1345,120406858768467),(1347,1094503367748239538),(1348,13208386729564038815782),(1349,1094498968762245330),(1350,1058444880224018600),(1351,13356577678601401155626),(1352,1974392),(1354,111225787599529898527817745),(1355,103367622207080622914215958),(1356,139100906021032),(1357,9298240006267967250602),(1358,133605092688055),(1359,1040432681274720431),(1360,8855364983771751915550),(1361,8486430102296889712670),(1362,109412029908191688335450154),(1363,1139513522210095258),(1364,103366643802285),(1365,8486430115490425069607),(1366,886434587192676242981432901662),(1367,1094495120403939478),(1368,3473467),(1369,3948040131521341415441),(1370,1121529911972405426),(1371,134156727550135),(1372,1819518574713471015),(1373,15100796952),(1374,131951059410991),(1375,109412398870107956040917039),(1376,1099011913835569335),(1377,14497276083),(1378,37783101309046415067316241),(1379,133605831172283),(1380,1837537373954220104),(1381,1085494518957334697),(1382,1842038771873669164),(1383,123617277286611945135743031),(1384,9150666051479267631279),(1385,133605428519099),(1386,436899197003194397),(1387,1914089222441812010),(1388,846820508149126327687409426454),(1389,299610809242095478857383075846),(1391,1751932692720738310),(1392,355814610286403609),(1393,4612194984015730008106),(1394,1139539912234213546),(1395,1751930493697449994),(1396,517946946456313882),(1397,76171182140359338062487722),(1398,37781108826483329887191071),(1399,116010759012502),(1400,3911169165217732329512),(1401,8195009592078595304595239553302568),(1402,4243233078743140909098),(1403,100617193644201),(1404,9298240005716868702286),(1405,9298276025712023183453),(1406,103916399558813),(1407,136345952133207),(1408,9298001285247925452954),(1409,76170997447705630625464474),(1411,10603708438),(1412,4464621029226359275576),(1413,1094503364862263450),(1414,139104529899677),(1415,2842686),(1417,34759827421229969580310534),(1418,100954161428872561898938438),(1419,968376736504078399),(1420,108203104088588605979025455),(1421,11585118260681968443421),(1422,76170591596771825752195126),(1423,10671595536),(1424,2891838),(1425,8670987648569691291822),(1426,1117024664420090039),(1427,4612208498113751253054),(1428,12618036865013211848726),(1429,118210050850999),(1430,120411020517559),(1431,8523382168583667310797),(1432,1035946124346056878),(1433,1008902534470008984),(1434,238048428417046),(1435,157786428899408),(1436,183631797157967),(1437,1288063582248099869),(1439,157786428866640),(1440,34155733468823775917367318),(1441,3431468238265322127366),(1442,1040451924875927702),(1443,2351166),(1444,3121214),(1445,481917599077490714),(1446,132506587684985),(1447,10671497240),(1448,10671497244),(1449,16175120567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f40bb85411445 0x29ac0ac8a030932 0x6ec023843d10f6 0x7dc2cf802104b6) (w 0x5437a80c7015a 0x247c214870484b7 0x21ec1ea83d7056a 0x1a2c41189f1008e)) (q (w 0x2b40fb859f0036 0x1c0c06380150dea 0x10fc0c281188503 0x29ac023834b047e) (w 0x167c010825b0502 0x1bd438180ad03ee 0x7de1b580c7002a 0xf0c35e81bd0bb1))) (q (q (w 0x175c2ea882f0c06 0xeec1b580c705e6 0x1c2a12dc1f70666 0xa06187830d120e) (w 0x67433f425b84b6 0x1c440de84ed0aae 0x7dc19980c70a96 0x176643180150dea)) (q (w 0x13bc2d381bf09b5 0x5415b855f10be 0x1dcc45081bf857a 0x181c13c827d0bce) (w 0xe3c35e83250c06 0xdac06385d90e0a 0xa040fb83330776 0x2a5a12dc86304b6)))) (q (q (q (w 0x1c1406e86a300ae 0xdac06386e10d7a 0x167215bc1f70776 0x1d7c276802f00ea) (w 0x201c388870b152e 0x3742a585510d46 0x5437a86bd0e0a 0xeec0f6836b018e)) (q (w 0xa428684d103ee 0x17a417a8443056e 0x196430285710bae 0xbb41b5828104b6) (w 0x1d608a845c8053 0x1dcc2088279037d 0x180c30385e70c8a 0xf7c02a88d9083e))) (q (q (w 0x1a8c54086b90566 0x37c06d80d70e0a 0x6fe0fb8333018e 0xa60df80290d15) (w 0xdfa0dfc021018d 0x2c0212dc0c7002a 0x3640da8873039a 0x5437a854b04b6)) (q (w 0x6fc2cf80c703da 0x278a140c0290dfe 0x6d44cb81f50226 0xa0438280a9019e) (w 0xa437f81bf0b3e 0x31c00a86f50a1a 0xb0404c402983da 0x102446c88cd00aa))))) (q (q (q (q (w 0x1c440ab83dd0e12 0xe4405887bd046a 0x82c35180ef01f2 0x6d40fa856700be) (w 0x30400a86f5003a 0x7dc19981ed018e 0x31c068859f0e0a 0x17e06b802680ab)) (q (w 0x82c5804099818e 0x1bd40da81f50a8e 0x2642cf81ed002a 0x30a02ac05504b6) (w 0x13440fb8707087a 0x6f43ea898c8133 0x1c240b08a570d72 0x1bd408c8831030a))) (q (q (w 0x7dc1dd836b002a 0x31c00d868b061a 0x263c38840b18dfe 0x15342a387db0e16) (w 0x27c40ce84dd0c9a 0x1a2c058842f087e 0x134400a86f50036 0x26438281f70666)) (q (w 0x154063825b0042 0x1c3c2a780290e1e 0xa4c0f740298052 0x20fc0db80c70b46) (w 0x15600a86f50b3e 0xf7c4ca409983da 0x2c60638015037a 0x27c438480c39566)))) (q (q (q (w 0x1a2c05481bb13be 0x5437a87050036 0x1c3404c81f7018e 0xbca04cc54f0052) (w 0x7be0fb81bf8576 0x2cc2a5888b0e21 0x20bc4098079078e 0x7bc2ef85d70aee)) (q (w 0x15c2a8870b061e 0x7dc15d86e10ade 0x36435c80df0d16 0x31c06e86a30726) (w 0x2a432d40798e1e 0x20fc0fa812d043a 0x1bd406380b3836e 0x17b403c41ef802a))) (q (q (w 0x7dc0f680dd03de 0x2cc37a4079818e 0x31c0f680dd002a 0x1c1c2ba87648167) (w 0x15bc02b88310872 0xe4c05986e10b3e 0x37403c86a30e12 0x1bd40fb83bb018e)) (q (w 0x1e638782ed002a 0x167c0ac80d11391 0x2ce06380150dea 0x20fc0fa80d10c95) (w 0x5437a80c7036e 0x2ce0f680b303df 0x6c34580c313bd 0x167c06380150dea)))))) (q (q (q (q (q (w 0x1c2403c870503ee 0xa438680990166 0x27c2a186b88187 0x31c00a86f5010e) (w 0x1c2415d81ef0186 0x1e4382838f0166 0x7dc0f680990e1e 0x15203cc0290e1a)) (q (w 0x1c3403c86ff0042 0xa60f680c70052 0x7d40b781d11161 0x6dc41f88591346) (w 0xa458b870080ab 0x1e600a86f5018e 0x8fc01f80471139 0x96c03c859f00f6))) (q (q (w 0x1bd406380290e02 0x12d451e4099802a 0x17b452b40b38932 0x1a2c2a8870b061e) (w 0x1c2404c870301be 0x167c063825b13e2 0x1e441180150dea 0x7b444f4099865a)) (q (w 0x26601487010132 0x34c014889f0e01 0x26604c8047018e 0x1a2c061c30d13dd) (w 0x1c04411801b008e 0x26438280c70052 0x1e603c859f03da 0x1c0403c807d1045)))) (q (q (q (w 0x8e20e8c0c70052 0x2643828ab30162 0x167c4f8870903a2 0x35c345807900fa) (w 0x5437a80290e02 0x58434540b1818e 0x74404c87050036 0x2c435c89f10e12)) (q (w 0x1f42cf88dd0e06 0x31c014870100f2 0x31c06880150dea 0x1e619988c28053) (w 0xf2203ec0e50d15 0x9dc3fd40998bee 0x31e0bf86de8163 0x3462ef85850195))) (q (q (w 0x58610a821301f1 0x1b820e8c0dd0d99 0x1a8a0f6c6a300ae 0x34417941ef81ce) (w 0x25c04c826281a3 0x7de19983c48133 0x19e2109c7e70459 0x108210ac4d90c92)) (q (w 0x15a433d423587ae 0xe4c029837484b7 0xa4e2f787828503 0x53a159c3e513b1) (w 0x4c16c82c50b32 0x8ac4e383c902ca 0x19342b685fb045e 0x53e04b84dd0c9e))))) (q (q (q (q (w 0x1512115c3e51239 0x2d2429742b78b62 0x1e0c2b580ca857b 0xb1651c88f28583) (w 0xf8c1f084150c85 0x18dc13e8279105e 0xccc15d8a4b11e6 0x9f613b845a84f3)) (q (w 0x19ea192c5db0cf5 0xf7420f437f8fea 0xf8e316867a87c3 0x116a15ec4a10579) (w 0xc7421044159672 0xf2626a83c88a87 0x12b2258c1590961 0x8043cc44ad824e))) (q (q (w 0xdfe15d837e89ab 0x32c066805912dd 0x15d61ee88188ae3 0x5fc0c086950d11) (w 0x166648587068aef 0x16761c5838d0b91 0x17222cfc8710de1 0x2062182c309060a)) (q (w 0x4f4335430987de 0x175e27686348b4f 0x19da2ecc2bb15e9 0xc6440b45df89da) (w 0x10ec45c43138626 0x5644bf81150082 0x17a601488f28633 0x1b421f1c3e3091d)))) (q (q (q (w 0x123e20883770e4a 0x15122f6c05d0dc1 0x69447d46079202 0x24543f38b1a8c4f) (w 0x66c507462b834a 0x18d65a382628c5f 0x1916057866f14d5 0x191e00a805111d9)) (q (w 0x8ea325c4031379 0x20c2326c259013e 0x66400f8a0f087a 0x1fe4234464f82b2) (w 0x1e84391465980ba 0x219c1ea466b8e8a 0x134583466d87a6 0x10c410a467f8052))) (q (q (w 0x1a261858770842b 0x1c6c38c87590e25 0x1b7234ac7150e3e 0x1b5c36786d90fd2) (w 0x1e3c54183748d7b 0x1c0238fc6790fee 0x1332307c70d0c1e 0xa43c1425b84b6)) (q (w 0x1cae39587408ee3 0x1b4a3b9cad90e29 0x106c37f477d94ea 0xa458347af8d9a) (w 0x116434887408f7b 0x1a463be881888b3 0x1e1a3eacb491115 0x56424c47e7809a))))))) (q (q (q (q (q (q (w 0x1cac185872c8feb 0x1cb602980cc8e57 0x234a3fccb471675 0x2aca3fdc33307ba) (w 0xf741b747fd87ba 0x1ffe18782f486df 0x1cbc3e0856709fd 0x238c45c835d0082)) (q (w 0x4b430c4567836e 0x30427087848c33 0x1f0602b837689c3 0x199c36e8a490dad) (w 0x1c02403c7890f0e 0x15341c489c115fe 0x13ac3bd870e9047 0x7d425c8ac103f6))) (q (q (w 0xf405780a3008a 0x18435144b9836e 0x159a3bdc1b71016 0x6dc3bd88550872) (w 0x159e42c89a302de 0xa3c1a4806f070d 0x152425c85668ef7 0x153406788230a9a)) (q (w 0x18640fc45678e0a 0x5bc0db8a45156e 0x1c0a411c9a310b2 0x13ac29f8ad311de) (w 0x12e44d188230482 0x15243bd86a70e22 0x1c142b380730a9a 0x2b0402288228973)))) (q (q (q (w 0x1c1425c80ce8acf 0x12e62a886ff0a9a 0x208e30b816f0edd 0x5be42c816f0c31) (w 0x1c44065822b0af9 0x2a436686b90e06 0x14e412a8087015e 0x75407c824102de)) (q (w 0x7e40fa812d0ace 0x32c366416f836e 0x1b7c0c085a10ad6 0x2aa43df8087027a) (w 0x3e40b789a30f76 0x4b407d856703aa 0x4b60db81f903ea 0x1b320b7c0411171))) (q (q (w 0x6042d0856b019a 0x25fc18c80fb0dbe 0x185c09e806b009a 0xcac01141b7825a) (w 0x57421c8495052a 0x1c2c0ac8806852b 0x142c2a98271052a 0x76429c81b70a36)) (q (w 0x185c035882309d6 0x9040b7806f0ace 0x1bfc096804d0ede 0x1c32096c4b90052) (w 0x5be3848707042a 0x22f20dbc38f083d 0x9a406642158412 0xc6613287b4852b))))) (q (q (q (q (w 0x267a00ac0151675 0x23844b0432b87ca 0x99e13385708973 0x5ba247c36b091d) (w 0xa408e416f8052 0xed601483b4823b 0x1642034c50d00d1 0x9a45a0426584ca)) (q (w 0x146e0148a7a84d3 0x12fa059c1590165 0x174594456782ee 0x16460558aae8ae3) (w 0x84a2d0c2491341 0x1e62109c0150116 0xc9446d461789d6 0x1e44341878e8edf))) (q (q (w 0x1ed63c887048d07 0xed2403c56b0ee1 0x1c0c38286ff0dfa 0xf142fb80ca876b) (w 0x1aa402886e68bef 0x281c09b8a0e9047 0xd240dd84e89073 0x211e095890c9077)) (q (w 0x1cea339c6730d21 0x27841bf46918e4e 0x1c9e39887170e7e 0x1c8c3ab86910cd5) (w 0x217e18688188cd7 0x32a433c5bf0ea9 0x19cc3694871967e 0x222e1ee87228ce7)))) (q (q (q (w 0x1c5244ec0630091 0x9ec1b9488b9116 0x174616b85d0913f 0x191e35186470d99) (w 0x10bc33c861b089d 0x1b7c4d7844f820a 0x1b41c382770042 0x191e37a80290c8e)) (q (w 0xe5c1ce82030409 0x816274870c8407 0xe5e088819b0275 0xe76375805d0da9) (w 0xdd437580570d59 0x2944385489f913e 0x22461a288909163 0x1f4e02280430fa5))) (q (q (w 0xdcc41586bf0739 0x1afe1b98aa306ea 0x107c21183071591 0xd243bd8a869057) (w 0x6942da477b8372 0x167e372859e8b6b 0x104a372c1910fb9 0x148433d4413961e)) (q (w 0x1f764f480c88a43 0x22f63858b090e0d 0x1b6436d8aa31559 0x110c23c8774919b) (w 0x26dc224447984ee 0x1a2c55e8a9491a7 0x219c3a148d98e16 0xb7c24448678e42)))))) (q (q (q (q (q (w 0x48422542d785ae 0x18cc26641298252 0xb2151c2a10546 0x15cc3ed8543016a) (w 0xf440540b5863a 0x10e424142df8372 0xcf41d283808c67 0xd741ac892491b7)) (q (w 0x1b1c376433d867a 0x1b1e1c7879086b3 0x9d218cc1470631 0x1f2246ec9a9054e) (w 0x1b8401485450b0a 0xa42a247c98d46 0x23b6014882091c7 0x1e3420088f50d71))) (q (q (w 0x1c4437f802911da 0xb242a481a906f6 0x1bfc1c48779074a 0x1bfc2ec870886f7) (w 0x99436f80211062 0xe961dd87070052 0x1e6c13b866f070d 0xa436f81050902)) (q (w 0xbf424e45d98dc2 0x8fc0238387102a 0x10f438385d90e12 0x177417b45d989a2) (w 0x24063c1827711df 0x1e3c385839b1521 0x1a8c37e86031206 0x36c06b87890e0a)))) (q (q (q (w 0xa437f802701be 0x242c45488d49217 0x1c122ecc3bb0bb2 0x11c561842b0186) (w 0x6c34586ff047e 0x1172061c5d90042 0x10fc15d83a51202 0x6140ac86ff0e12)) (q (w 0x4f426880290042 0x10ac18087b4874b 0xe2421f84950fda 0x1c1c48589231466) (w 0x4f41d286df04ca 0x134401486e10186 0x55c30c40c38776 0x20c2fc8628874b))) (q (q (w 0x10fc0ae890b1246 0x163c0c282d3074a 0xeec26880c31656 0x57603889968107) (w 0x2cac0da83a5047d 0x6d442a415d82ba 0x7cc041870300f6 0x1c402a870d02ba)) (q (w 0xd2c055888480f7 0x1b455740838dfe 0xa452e852082bb 0x9d423c852085a7) (w 0x4641a0899d022e 0xad40ae82d30872 0x2ac1a588ad07aa 0xe9617680290036))))) (q (q (q (q (w 0x1c141d2891f0d15 0xe9615a83d70106 0x20c169854f12a9 0xad41d283f707e6) (w 0xd2c1ea40838796 0x20e05588e70106 0x20c0aec0ab02b9 0xe962cb81508107)) (q (w 0x1b34160c0290581 0x82610480f88797 0x1bfa23cc1bb13e1 0xf5415a888505a6) (w 0xdac1a580a505a7 0x196437045218882 0xdac1a582d28b1f 0xa43fc42d38882))) (q (q (w 0x1ae436686f50bb3 0x20c29082d3015e 0x17407d860685a7 0x13a43708119033a) (w 0xd2c319899d110a 0xdac16987070872 0xb4e04186cd0052 0x289c01f8633155d)) (q (w 0x13a616987010872 0x1b3401487e7155d 0x20e16987010106 0x1c14388824b12d9) (w 0x1e3445283fb07ae 0x13ac1c488dd054e 0x1bd427388b3102a 0x1ae40578043007a)))) (q (q (q (w 0x1c041a28083014a 0x1e1a041c4e905a6 0x1b43de42a78052 0x147454e42d3809a) (w 0xd240dc84e70772 0x1c3c3d1870a8773 0x13ac1dc88cb0aa2 0x6e402484e706ce)) (q (w 0x1a8c15380510dc2 0xe041c487070052 0xb4c40a83870512 0x187441e43678692) (w 0x22f4270867b03be 0x33c1bd86e10e16 0xec41d5870f0e0a 0x1c0c014809706ce))) (q (q (w 0x9dc1c083890e0e 0xb4c40a82ed070e 0xd9e04186f50692 0x19ec370861d10d9) (w 0xdee3838029019e 0xe8c32383b90dc1 0x1c0c382837b0762 0x10bc21583490e0e)) (q (w 0x1b3401086df135e 0x9dc1c0808306ce 0x20541c382fd0512 0x1b7a144c34905a6) (w 0x11e441d86e1089e 0x9dc1768289025a 0xd241698387102a 0x2082144c7070052)))))))) (q (q (q (q (q (q (q (w 0x12042a8870509be 0x10c1c083890052 0x1c12169c045007a 0x1f4c1d4871111f2) (w 0xb4c38587950e1e 0x10bc275838904ee 0x120c2738381070e 0xa240218045007a)) (q (w 0x1c1c01480830e06 0xb4e2308b188513 0xd9e22a851f13a9 0xdee5028a7704e9) (w 0x1e421d1c0291031 0x113e1c783b98052 0x11561a189831315 0xcfa26fc0290ae9))) (q (q (w 0xa418444e19316 0x1476186879089d3 0x1c3a070c0e10df9 0x1ae228fc38f122e) (w 0xccc04c452181ca 0x2af444c40998e06 0xb244d745758e16 0xdd62f783748c0f)) (q (w 0x1c1434587c30e15 0x11402080548c8f 0x2bc0f947879172 0x85e10b843c83e7) (w 0x1e56020803d1109 0x73a3dac2770cb1 0xd0427183d10a6e 0xaa271c4830696)))) (q (q (q (w 0x126229bc4570272 0x99421a47d395d6 0x6340c7855d0b16 0x162e0a38abf0f72) (w 0x23223fcc0d90aa5 0x1b446a45198a32 0x60c20a48218692 0x5643e988528307)) (q (w 0x214e1c78972882b 0x21b613d838f06ed 0xad41eb882d05e5 0xf32416c3d507a2) (w 0x15ec15a8603046a 0x20b404380cb01a2 0x8d610081e681a3 0x1f02184c30b0611))) (q (q (w 0xdc417a43cd8726 0x285a1b8c5bf0616 0x4ac22d47c18516 0xc7c4e2412b826e) (w 0x20b60b98a0a863f 0x1ea452c0210231 0x20b411b407b8152 0x6d408a8187153e)) (q (w 0x117c0c1482d82b2 0x1e5404c870c8307 0x5d415a80251052 0x266366816d032a) (w 0x1c0c30780970189 0xd401240c58052 0x139c1c980c5110a 0x3e410581d50e1e))))) (q (q (q (q (w 0x1b3438086a30132 0x1ac020806f00c2 0x4540c389eb007a 0x13454f882d0dea) (w 0x12541ea40359016 0x4543d588850232 0x202c01a803d0082 0x2662918700806b)) (q (w 0xd404c88330189 0x1eac026882d0dea 0x1ac3668041022a 0xd640580610d46) (w 0x20da04cc0290f15 0x290410e81390162 0xd408a80290356 0x2c6286870100e6))) (q (q (w 0x133c38583250ffd 0x9dc148868b054a 0x1bfc24888370036 0x2444423813913d6) (w 0x29040e5821d0042 0x143405886cd007e 0x1cc01a81150052 0x176c0c184cc80e7)) (q (w 0xc3c538867b0c72 0x14c06240b18312 0x1bfc01088850d9a 0x654385868b0162) (w 0x3e40aa81871412 0x10c0238a41041e 0x1bd408a80290356 0x1c3c4168701006a)))) (q (q (q (w 0x1ce380852300e6 0x1b343818333029d 0x2c437f8021110a 0x14dc0ca842f0d16) (w 0x282407c82110e16 0x6ac02180471482 0x1bd424081150052 0x2bdc3868035033a)) (q (w 0x1a8c38086df105a 0x2a32062c6df00e6 0x17cc0c381cb041a 0x45403986a3018a) (w 0xd2039c6df006a 0x6ac07c40c58372 0x2c437f414f806a 0x1a2c01f804711aa))) (q (q (w 0x53c0cb81950e16 0x2bdc01a86f50052 0x218c1e040b1905a 0x1c0c47988fb0c02) (w 0x10bc41b865d04ee 0x10c48881390dfe 0x55457780f911aa 0x61c01f81cb027a)) (q (w 0x1c3403980b10be6 0x1bd401a819d018a 0x1b7c08a8029105a 0xf543d88702806b) (w 0x1c142a4851f0e22 0x28b42a882fd0e02 0x1c3c0fd807504ee 0x1ce2f981150a6e)))))) (q (q (q (q (q (w 0x4643c583891585 0xa4387821d00e6 0x1f4422f870d022a 0x72c0fd8035087e) (w 0x11c02186df0be6 0xbdc596884c8087 0x1c2408a86ff0232 0x1b7c03a8277006a)) (q (w 0x1b34396870080e7 0x176c0398021145a 0x1a8c2a2867b0b0a 0xa402182110a4a) (w 0xd421f87d1022a 0x21a401f86df0be6 0x18a2021c035087e 0x2c1a039c15f00c2))) (q (q (w 0x202c026802900d6 0x202a021c6df0086 0x1b3402181b90fce 0x1d601486df0042) (w 0x92058c46b06ed 0x1b7c08a804314d2 0x4cc104407580ea 0x6b4037880a818b)) (q (w 0x6540cc80f90086 0x2c2099c0750dbe 0xe4c3c1878b0bde 0x1a8c38781330e02) (w 0x1340fd80c50416 0x3e40d6880b153e 0x1b7c01481950332 0x1ca058c0750086)))) (q (q (q (w 0x2cd4318407392fa 0x1c2c38884a10916 0xa4039854d0a8e 0x1b3409e85f30e12) (w 0x13401a82df14d2 0x464217880b00c2 0x61c02181b90f56 0x1d40588115003e)) (q (w 0xe4c30b40738dbe 0x83c536870f1582 0x18438086a300e6 0x6e440587ab0082) (w 0xd402185f303f6 0x10601486df022a 0x1ae2039c5511579 0x24435c4075917e))) (q (q (w 0x31655e87b88163 0x8ea099c2b5119d 0xad409e83d31452 0x4e625088d10916) (w 0xaf20a7c24b0cd1 0xc94493415f89da 0x60e2188a6682eb 0x16da0cac9390199)) (q (w 0xef416241ab8496 0x13b40d2866915d2 0x72e531870c835b 0x7561ec83db102d) (w 0x162a104c14715d9 0x200c31681a5033e 0x67e2a2867b0412 0x2242106ca270e19))))) (q (q (q (q (w 0x15c377421d86f6 0x14435142a58d5e 0xef61fb83d085bf 0x161a1ecc32d06e9) (w 0x293c38643db82f2 0x1246272870c88d7 0x1fc2266c30f0dc9 0x260411d436186c2)) (q (w 0x272438644e793fa 0x1496530870c8a3f 0xd744ef85390fe1 0x13960dd848309ca) (w 0x1c2a29bc76d083d 0x57e388870902be 0x1b8c37b862b0d75 0x162e36787230d4a))) (q (q (w 0x16de19984ed1325 0x23222ccc5990e15 0x62282c9550a0a 0x20a43864019832e) (w 0xd161a2870c8be7 0x1c320d9c1b30e19 0x10e438645038a06 0x142626885088873)) (q (w 0x10fa0ddc1bb0e19 0xd2c386443f89a2 0xd261a4870c8697 0x1c320dcc1b90e19) (w 0x224c38646018f7e 0x10f6268843c8c1f 0x1c321a0c3410e19 0x20fc38641cf839e)))) (q (q (q (w 0x18a64aa870c8c2f 0x1c32280c5010e19 0x1dd4386462b92a2 0xd761ae870c8c63) (w 0x1c32357c9570e19 0x270c38646558caa 0x1b96502870c8d77 0x1c3237bc9cf0e19)) (q (w 0x2834386472d926e 0x1e2e26889988eeb 0x1c323d5c9df0e19 0x24c438644fd89fa) (w 0x1eee3dd870c8f63 0x1c323dfc95d0e19 0x22cc38647d1934a 0x20a6557870c8fcf))) (q (q (w 0x1c32416c9750e19 0x23ac38647678ece 0x20fe563870c906f 0x1c32423c9f30e19) (w 0x2324386484d95a6 0x1016202870c9127 0x1c32454c99d0e19 0x2a2c38644838906)) (q (w 0x1ea63d4870c9167 0x1c320d8c1b10e19 0x23dc386475d8eba 0xace159870c9173) (w 0x1c3245ecb0b0e19 0x216438648bf921e 0x232655a870c90b3 0x193a27fc4ff0e19))))))) (q (q (q (q (q (q (w 0x46c386464f89a2 0x233e4d1870c8237 0x1a52096c12d0e19 0x13440b7469589a2) (w 0x8ae115870c82df 0x1c3202ac0550e19 0x2c3438645918b22 0x2246448870c91cf)) (q (w 0x1c323bdc77b0e19 0x18cc386483b9076 0xdee1bd870c8c67 0x1c32410c8210e19) (w 0x134410b40838106 0x11e623c870c842f 0x1c3219ec33d0e19 0x57438648db91b6))) (q (q (w 0x1e1e3c3870c82bb 0x1c32271c4e30e19 0xa2438645198a32 0x10e26880428513) (w 0x1c32268c8330e19 0x1394386421d843a 0x1416282870c89cb 0x1c0a063c75f018d)) (q (w 0x104a040c7070102 0x1f32209c02907ca 0xad448f87f50b76 0x19744fd83d7087a) (w 0x30c34587030f4a 0x6c01487890cce 0x11c4c6824100da 0x1bfc05481db047e)))) (q (q (q (w 0x3ba2ddc7090042 0x2ec46b838100fe 0x1c22386c04903ae 0x1c322ddc5bb02b2) (w 0x6ec3d5834902a6 0x1b400d85bb0a3e 0x75c02545bb8152 0x12403f83630176)) (q (w 0x26c43a240498702 0x12e39186910d36 0x8e203fc0c30e05 0x1fc1a440bb8092) (w 0x2a403681db068e 0x2a40ed807e8187 0x1fc0dd80ba80ff 0x16ec24080c314d6))) (q (q (w 0x1fe054806d0042 0x6ec3d583490091 0x1ec370404980da 0x180c323407f80fe) (w 0x92c242822c8177 0x1c12048c09107ca 0x36434580c390be 0x24435c80d7037a)) (q (w 0x1e0c2fd87890cce 0x1fc37a88f30fca 0xf3c2138704845b 0xbdc17a82b5061a) (w 0xe1c1c0868b04ee 0x1c0c05583470036 0x1bfc3c185dd045a 0x2074384806d0042))))) (q (q (q (q (w 0x1972116c07f0e22 0x1b921b1c0ab068e 0x1a8c4a5842509da 0xf3e38787050702) (w 0x211435c85eb0c51 0x204c2a683cf01aa 0x1814385856d0bea 0xc342df860d0c06)) (q (w 0x1bd42158705083e 0x6f401086ff00fe 0xe2400d868b0e22 0x1f8c30843cf8702) (w 0x1ae406c80c2884b 0xcb41a481a5084a 0x6c0de868b079e 0x1bfc03f86f50e22))) (q (q (w 0x1b41b187030042 0x30e03f881d045a 0x8b633d843115ad 0xf3e01487190e36) (w 0x1c2437f832b0d71 0x13440587248657 0x3262d780c8884f 0x5ba215c4611511)) (q (w 0x1b82242c6e1034a 0x16be38387091632 0x1d6a2ddc1a51695 0x16fc377469184de) (w 0x1b961f7814e8d37 0x2282386c0dd0add 0x67449442938526 0x1d1621c84148e4b)))) (q (q (q (w 0x19d2295c52b1031 0x1c0a33ac0f302a6 0x42c0f140b18162 0x116c383410b83ca) (w 0x117c06387ff088e 0x1e0c12d88030bba 0x130c55e80290a8a 0x796345830f0dbe)) (q (w 0x834241803f1051 0x111e275872484b7 0xa1222dc6231285 0x9dc3ff47258666) (w 0x1c9e01487268eb7 0x1a6e371869b0dd1 0x1cec39c82011181 0xb1239cc0570526))) (q (q (w 0xa4c27688c103ba 0x1aa435986b10666 0x153422c41dd8d3e 0x1aa621f81188d3f) (w 0x1d0a358c3331275 0x282c155475f95f6 0x2a640958b330522 0x1934010803f0072)) (q (w 0x5644f88a03030e 0x152c05488a5087e 0x2a427342ab8dbe 0x1b7c1558111030a) (w 0x139e17987168557 0x1aa2326c3330589 0x142429346a982b2 0x22ac148855304e2)))))) (q (q (q (q (q (w 0x282409b812b01b2 0x282c4fe8b0301f2 0x8408c843f0152 0x8435482ab030e) (w 0x1ae41f286688257 0x27f209bc7110e06 0x4440c280f90152 0x57c387412b8256)) (q (w 0xaae09586de82bf 0x8b2284c8890e21 0x59c0a846a98942 0xb46168866c8fc7) (w 0x19b638286c70e1d 0x1b32284c5090de9 0x19044c746c78f92 0x35c37e46419132))) (q (q (w 0x34e069867e8f93 0x1512320c31d0c81 0x272c3744545943e 0x77601481dd0e72) (w 0x91a33fc2cb111d 0x23c43f85550486 0x3f408185bb034a 0x8d602b8234811f)) (q (w 0x2b8a121c34b14d5 0xd143804247885e 0x16ee1d689228aab 0x6a229fc53f1251) (w 0xd9410e41a99352 0x18ac4b187b104ea 0xa3c0d4421d8872 0x2c8a0d4c2cd1246)))) (q (q (q (w 0xea449143658872 0x7ac41c80f88c57 0x10e43a28159105a 0xc7e18f83a083d7) (w 0xe8649187630fd9 0x195429a81850931 0x153c23f826f04e2 0x72c31881310aa2)) (q (w 0x11aa098c4391456 0x56c0dc80f70a96 0x4c408a84390f0e 0xd7208ac54f0396) (w 0x14d432a41cb8372 0x4542f9801714fe 0x18c409881cb0a9e 0xbf416741158872))) (q (q (w 0x10e408a8017108e 0x72e14589ac8263 0x153c31483490521 0x72c490826f04e3) (w 0x1abc2a581150872 0x9cc17e89208397 0x45421c86af0396 0xb3e2a8872c8397)) (q (w 0x72c249854b04e6 0x9c408a446b8262 0xb3a08ac46b0a96 0x72c249854b04de) (w 0x3d448242718262 0x6143038787022e 0x10e432a82750a96 0x11ac0988271022a))))) (q (q (q (q (w 0x3d423b850a822f 0xb3c27f802a859f 0x261c08b865508ae 0x11ac1388275022a) (w 0x4c42a581cb02e2 0x25406541158872 0x4c629881b0822f 0x1204014880507c5)) (q (w 0x98437e819282e3 0x1c4415d83bb0d72 0xbb424081470656 0x2e605c87ba8397) (w 0x269a130c2cd0c1d 0x2d12138c9230562 0x23841bd42b180de 0xa32167c4390fce))) (q (q (w 0xe02146c27506f6 0x44407c432b8692 0xdee2a489850b0e 0x1e3c3c883df147d) (w 0x9bc2a4898488af 0x1f6c1ef853688d7 0x1444257865f147e 0x2fc35c870510ce)) (q (w 0x3e4239881d0a72 0xdec08d845f08d6 0x224c0d9803909d6 0xd2441d8405040a) (w 0x151c19583890906 0x1abc16482e705c6 0x4541378017096e 0x10e428082cf051a)))) (q (q (q (w 0xd2419e8628802f 0xd2428c40bf8872 0x5e00b80bf0656 0x119c224829b0a21) (w 0x14142818892817f 0x81601483248237 0xada146c0db08b1 0xa459042b78052)) (q (w 0xb8e0148788859f 0xc34173c3910845 0xfbc12587d6864b 0x45c57381d48497) (w 0x1e443c7856b060e 0x12fa195c0290f06 0x3cc0cd84cf0a92 0xaa6154895a867b))) (q (q (w 0x26321bdc20505e9 0x92202c25502ae 0xb3c0db44498c9e 0x119e01488fc859f) (w 0x7a455c81090abd 0x426014805d0c16 0xa43cd81e106f1 0x11ae3da88b686f3)) (q (w 0x9d223fc4310e9d 0x260c1e8867f0686 0x124e014878e8907 0x251a257c06d002d) (w 0x41411a44bf865a 0xa43c244ff8052 0x140e03183808a03 0x5f20bfc02902fd))))))))) (q (q (q (q (q (q (q (q (w 0xa40c0417d8052 0x33601480cc8303 0x79a065c0290195 0xa40f141e78052) (w 0x7a601481e883c7 0x2302282c029118d 0xa447c450b8052 0x14c601488fe8a33)) (q (w 0x19e229ac0290f31 0xa433d45378052 0x17ce01486368b0f 0x254a303c0291189) (w 0xa433e460f8052 0x193e0148a108c6f 0x264a32ac0290f35 0xa43d1465f8052))) (q (q (w 0x19de01486768cf3 0x2b12334c0290cd1 0xa40bd467b8052 0x1066014841882f7) (w 0x2c2227dc02909f5 0xa4593467d8052 0x1abe01488f48cff 0x1eb22dfc0290b7d)) (q (w 0xa4461472d8052 0x1e601480788e73 0x177a2bbc0290aed 0xa413c45df8052) (w 0x93e014824e84f3 0xf8a15ec0290579 0xa41bf43e38052 0x1c7e014871e86ff)))) (q (q (q (w 0x1a0a1b7c02906dd 0xa416246838052 0x1d16014876e858b 0x13523b1c02910e1) (w 0xa43ee44d58052 0x17de01485f68edf 0x147231ac0290c69 0xa4068451d8052)) (q (w 0xc26014830881a3 0x1a220cfc029033d 0xa40d646898052 0x5d60148174835b) (w 0x31a2dbc0290b6d 0xa41b840c78052 0x656014819486e3 0x19b209bc029026d))) (q (q (w 0xa42a2466d8052 0x1b9601486e48a8b 0x53a354c0290d51 0xa4064414f8052) (w 0xa4e01482928193 0x8b23c1c0290fa9 0xa4432422d8052 0x57e014815e8f0b)) (q (w 0x1a6a085c0290215 0xa4295469b8052 0x8d601482348a57 0x2c7208bc029022d) (w 0xa422b47898052 0xa6014864c88af 0x2162326c3d70925 0x111c23340b98172))))) (q (q (q (q (w 0xb6c05944478a6a 0x30e0ed80c28167 0x1ae2095c07f0255 0x12f22ecc6f50bb2) (w 0x15fc0f4447d88fa 0x15fe02e82a6897b 0x11ac2348301166d 0x1ad427486dc88d7)) (q (w 0x16fc3ab46b58da6 0x1e461a283d08f1f 0xbd2102c2050cd5 0x259c41e466b92ce) (w 0x59c52a47998cfa 0x59e15d863b0912 0x1534079816d08f9 0xc8425987ed02b6))) (q (q (w 0xdd20b6c2c904de 0x1354233877109a6 0x1322190c20100ae 0xb8c0bd8639088a) (w 0xdd654d818682f7 0x11f602980e30d45 0x1c220a5c2bf0295 0x12841bf42bf8f8e)) (q (w 0x132604386268967 0x7a2269c30b01a1 0x21c06544d5809a 0x9ec47787708c77) (w 0x248c34888dc8f37 0xd8e03683628d23 0x13621cbc3970dbd 0xb641d147a3888a)))) (q (q (q (w 0x1dc42ee830305e6 0x1eb613f82f685b3 0x1ec658a8a3f05e9 0x1bd23dac1370e1d) (w 0xbca3e3c703012e 0xf742ef43bf877e 0xcac1ca88168fab 0x1dc42b5811715ce)) (q (w 0x4fc0a2885a8657 0x16d62da86b88fbb 0x1b122acc5590b99 0x79a0e9c50b03a6) (w 0xcec1b445cd809a 0x13621b4c3d70c7a 0x248a405c93315e2 0x53c38848198712))) (q (q (w 0x53e37a86b90e1e 0x1b7a40ec06d1085 0x18c292482d803e 0x20f627685109067) (w 0x1bfc458866b0b7d 0x19ae3b885dd0e0a 0x1ce6280897b0e71 0x1c7a421c3d7036d)) (q (w 0x1b41c0485b810e 0x441f1485f868e 0x6940f44865801e 0x54e0a986de90cf) (w 0x1baa346c68d0dbd 0x18de37186e70c6e 0x111a363c6c70e09 0x6c21ecc77107b2)))))) (q (q (q (q (q (w 0x107a098c13104aa 0x7ac36f44478f02 0x1e0643280ca83d7 0xa64392858d03a9) (w 0x124c1dc85ef0822 0x220c19c44118ee2 0x176c4af83e7060e 0x161c24983b90fee)) (q (w 0xa4c3b943398a6e 0x18dc29b80570fee 0xa4e043876280af 0x117c28b85ab1475) (w 0x16ae02e88668a2f 0x14622edc30b14dd 0x65c33a4637871e 0x1b541ce82a6832f))) (q (q (w 0x19d618b83b8873b 0x1c2c345875b03c9 0x5fc07d87710bba 0x238c40186df157a) (w 0x1c962c280cc83cb 0x1ad23adc38f09f5 0x18240db46b59542 0x240c0db87208c13)) (q (w 0x219e206832a8ee7 0x1ae2438c7c70581 0x1c02441c6a301c6 0x2226026805d002e) (w 0x18c240cc8190e01 0xd7413a828b08e2 0x11c621c89870372 0x18c607380530d45)))) (q (q (q (w 0x226622e80fb0f09 0x145a450c3d70cd1 0x28b44d3838901f6 0x2b9c2ae45179246) (w 0x230649187009157 0xc7a461c389071e 0x1c0a18fc923051e 0xfac21048c58c6a)) (q (w 0x171422d48c78606 0x5c01f820c88b7 0x14243eb48dd8872 0x238644683d71306) (w 0xebc1ad83010525 0x248c14787ed0712 0x5aa149c2cd0d22 0xe8c388839509da))) (q (q (w 0x10341eb84030926 0x21c301866707a6 0x120416085d914e2 0xd6e37f870f0dea) (w 0x21c21d7c57f0e01 0xd6e261870506b6 0xa1c277832f0cbd 0x18542e785c90866)) (q (w 0x103417b800713ee 0x29c43b886030bba 0x1bfc160841b05b2 0x13be031881a865f) (w 0x1b8436383af0ef2 0xad4165832f0086 0x21c422080c106b6 0x1c1438786f50902))))) (q (q (q (q (w 0x24c1f38908865f 0xb0416c84930672 0x17b4153435b8dfe 0x1c041c7835a8bdb) (w 0xcbc2a4821d0e22 0x1c3c37a88710776 0x13bc351421d8e0a 0x19b41c4839b0e02)) (q (w 0x22c438788710b7e 0x1bfc10e870b0e0a 0x1c441c788e0843b 0x6a43e085490e02) (w 0x1934446432f859a 0x1c3c1498701071e 0x876438821d0e0a 0xa4e21c86330681))) (q (q (w 0x18ce44b87eb1369 0xa1a348c2cd111a 0x1c4fb85cf08fa 0xad417982f70532) (w 0x21c1fc85dd07a6 0x106c16085d90ee2 0x1bd410e88710882 0x142443542878dfe)) (q (w 0xf5c1fc83f70f9a 0x1ae214cc41d0776 0x155c58d832d1316 0x15b414c854b0e22) (w 0x14dc47186670c92 0x1c3c438821d14e2 0x10c37a86e1034a 0x22c4414287850e)))) (q (q (q (w 0x1bd420d82c100a6 0x87446e87010082 0xa6614386ff10e2 0xa6437088890f79) (w 0x87434880c1050e 0xca417f421d90e2 0x260c44642878516 0x6dc3b987548533)) (q (w 0x47c002810c85e7 0xb8438e895e800b 0x1ee40028784821b 0x10c160841b0126) (w 0x200c37f844103b6 0x1b94388400591c6 0x25344c183fb0d72 0x1bd41eb81b70e02))) (q (q (w 0x17241ca882a823f 0x42a17bc8c7081a 0x2b342898a3b0246 0x168410482f70b26) (w 0x16cc085c1a509da 0x14dc2d680050dc2 0xb8c30186570cce 0x1bd438787090dfe)) (q (w 0xfc2091c441043a 0xe540868015802a 0x48c38585bf1206 0x103400286e10216) (w 0x10fc43883bb0882 0x1c14384870f0dea 0x195c31c86030dfe 0x17742b582e30cce))))))) (q (q (q (q (q (q (w 0x87429b85ad0ee2 0xad45528b4a800b 0x51c50a880d010e 0xdcc19684e1065a) (w 0x47c44c82770516 0x180c2f7863f0926 0x1dc42f4838f1006 0xac438088e305c6)) (q (w 0x1c2437a843f0086 0x1de41808b2e8217 0x145c1c4856f0772 0x11a4380410d9246) (w 0x238c2c2810d023f 0x1410e843f10e2 0x1b84382870f0dea 0x21c4002810b021b))) (q (q (w 0x42e382821d0e1e 0x16c58980930195 0x226413b837706e6 0xe3c33683170622) (w 0x1dc42f7870f0e0a 0x1614401843f0086 0x434384870b11c6 0x1bd408587a70e02)) (q (w 0x1610e843f000a 0x10e1a2806f11a9 0x14041eb80870f21 0xe2446a804d0926) (w 0x190a037c923068a 0x22402d830707d2 0x106c227849305b2 0x111c14a40898582)))) (q (q (q (w 0x228c3ae804d0712 0xf5c4c183fd0802 0x1c02085c3450dee 0x10bc248410d9052) (w 0x168425384eb0916 0x216c28041238286 0x174158c38f0413 0x142410986b88653)) (q (w 0x21c400285490216 0x1c2437a81470e0a 0x250a085c041043a 0x2b7c1f8861f06ae) (w 0xd6c249805b0cae 0xb8c16c82c1060e 0x19b41c78089054e 0x1104261810b0e02))) (q (q (w 0x1bd400288710776 0x10437f87050e1e 0x19b42aa80d08113 0x21c400280891162) (w 0x223a044c6ff0e0a 0xf8c3ed82b51086 0x1c04454842f0ee2 0x1040a380890086)) (q (w 0x1c3c37a8871000a 0x10e382821d0e12 0x22615380590ac1 0x240c1ca89690029) (w 0x1c442a4870b0b7e 0x10bc0a5808905ee 0x1c2437a83bb04b6 0x18fc3b8856b0dc2))))) (q (q (q (q (w 0x180c37f840d0bd2 0x1437083af05c6 0x1c1410e870f10e2 0xca438040158086) (w 0x1c3c002806f01a3 0x5402186e10e0a 0x562a8800590e2 0x1d72021c54b0009)) (q (w 0x42e1f983f5074e 0x51c28482ad00f9 0x200c37a870902be 0x2b4438586df11c6) (w 0x10fc0028043002a 0x91c454407d843a 0x1043858711028e 0x5402186f50e12))) (q (q (w 0x10e438807d043a 0x183a03ec2df0a35 0xb7c153414b8116 0x140a586b901c6) (w 0x15ac37086ff0dea 0x1b820a5c0430ee2 0x21f43d4407d80fa 0x1d2085c9230216)) (q (w 0x1f402e856b01c6 0x543d387010ee2 0x87421f814b000a 0x10c37086f5034a) (w 0x5408583ae802b 0x14438814b0dc2 0xcb409940058086 0x3ec0fd8798802b)))) (q (q (q (w 0x10e40a8aef0e5e 0x1d631c839513a5 0x240c206839502d1 0x5aa03ec30b0b7e) (w 0x137c28c83950732 0x38e171866707ba 0x212085c8e51591 0x128c26341338766)) (q (w 0x22ac103414b85ae 0x4c11181650a02 0x186c0948489045a 0x1f1a0b5c1c50a6e) (w 0x157a103c08707a6 0x59428080f1009e 0x8b40b580130446 0x14dc30d81290912))) (q (q (w 0x22dc462404f838a 0x131c1708ada8253 0xc0433683a30772 0x112c13b80090252) (w 0x1c3c38584610b32 0x186c17186390e0e 0x2637f87050a6e 0x7e3e3801f1645)) (q (w 0x1c0c3e383c911f5 0x126415a82cd027a 0x1dc42fd86f5092e 0x1a2c00f80ca8253) (w 0x4a424f84c7063a 0x1c1403e86ff0012 0x1c2c23086f5087a 0x18e430187070e1e)))))) (q (q (q (q (q (w 0x16cc3b8856b05c6 0x264538481000a 0x100c3d98015040d 0x21c3e3808b0d72) (w 0x18fc29b86490dea 0x1c2406580158bd2 0x1dc42b58711100a 0xf42004c0050012)) (q (w 0x136419682211142 0x14dc32484ed0cbe 0x884495401f810e 0x13b42ef852f07ae) (w 0x33c370416b810e 0x4a437f82f70112 0x24c00f816b093e 0x2438786f5087a))) (q (q (w 0x192417186670c06 0x256200fc0050a6e 0x484370844d04ee 0x2b2435180f1159a) (w 0xe641cd87010b8a 0x144c2888389071e 0xfac1f382490cc6 0x1bd42ef852f09ee)) (q (w 0xb8c333865709da 0x32a067c5370c36 0x13b40718703003e 0x1dc42b5870f0012) (w 0x7e48384c30902 0x172456680690dc1 0x25e41ca83990956 0x212c2308639019e)))) (q (q (q (w 0x1c2c33c82e30cae 0x2427680050e0e 0x80c3e740cf8e1e 0x1ae40b584a90956) (w 0x199c37a87c70116 0x32c29b864905c6 0x1c2c33c884b019e 0x242768707003e)) (q (w 0x15ac17186570e1e 0x121200fc0050ee2 0x24276801f169a 0x33e00286f50e1e) (w 0x57c42584a1009d 0x201438480cf0e16 0x17a432b863f003e 0x1438386f505c6))) (q (q (w 0x1c3c00484ed0a52 0xc2c1df89028013 0x13402e810c803f 0xe241eb8890809f) (w 0x1d22067c9651206 0x4361c7886d12ca 0x4860db83d71119 0xf7428c83890e71)) (q (w 0xf1449e83e08253 0x15f42bd882f0c06 0x225413a416b87ba 0x2404141c58ef2) (w 0x1d41d1420390e2 0x1b8203ac2e30b7e 0x82402e82079152 0x1c3c12d8701071e))))) (q (q (q (q (w 0x1421d800910e2 0xfe435c42098406 0x84e043808b07a2 0x1ae419682810f9d) (w 0x84e382808b0426 0x1c0410985bd040d 0x15ac2f7820904b6 0x21c4101843b0ee2)) (q (w 0x1400486f50e1e 0xf1c51b85328013 0x9ac16e81688407 0x81e402859882d3) (w 0x22104c54d0011 0x16140ca42138a8e 0x88630185d50c1a 0x1dc42ee8371054d))) (q (q (w 0x9b44bb82a6848f 0x108c1f08a3e84d7 0xe1419d8a3084db 0x98c35042ad8702) (w 0x1c0449183b11046 0x262131c05d00a2 0xa1204cc0fb1376 0xcb44424285865a)) (q (w 0xb7e3bc82ac85bb 0x1c92183c5c10865 0x108c04b860d1046 0x1f7426443298ec6) (w 0x3f419681c7110a 0x16ac26e84d90206 0x14dc23385ad0c92 0x1092081c05d034a)))) (q (q (q (w 0x117c13e433b87ca 0x5fc17287ff01f6 0x13641a8833484fb 0xc444df42e589ba) (w 0xf4c1eb83a306a3 0xb8c333848d056a 0xd5e25085e90c7e 0x88c0a181090579)) (q (w 0x14dc2d68357044e 0x1c7c1c682b10126 0x1d32084c08700ba 0x234a0a1c7330252) (w 0x5a41d14223872a 0x2aac0f441698622 0xe6433a42278836 0x68c122887e86af))) (q (q (w 0xd341a78492848b 0x3c40e382c5066a 0x200451d813f024a 0xb94219810504ca) (w 0x27dc2af86150bca 0x24c04b81a500b2 0x49629b86490b5a 0x89c0f48b2310a1)) (q (w 0x17409241c78dbe 0x25c29b85ad038e 0x69421e86df0902 0xcb41eb846a812f) (w 0x1642ac8282824b 0x157c1d241c780ba 0x994400800f02c6 0x18e40b4422780b2)))))))) (q (q (q (q (q (q (q (w 0x443d0416985c6 0x34c0e240118196 0x7161c4864c81a7 0x1f6c24981b71031) (w 0x10dc18942838ee2 0xd3e0a382648627 0x22fa1adc4ed01c5 0x263c36e437187ae)) (q (w 0xdce36886850db2 0x2cbc16382e90f51 0x6460c88640858f 0x1322174c38f0b7d) (w 0xe3c1254377827a 0x2a843be83a28497 0xe3c136878e874b 0x9b6179888b0ebe))) (q (q (w 0x10cc30a8acd03a5 0x1364124832d0e02 0x13b40d685570052 0x238c2d881a50882) (w 0x1e12014c5370c92 0x23e4718803011e 0x13ec1ca8169102d 0x36c152416986ae)) (q (w 0x113c08685bf08b2 0x1dc43ed85ef071e 0x17c42d884fe821b 0x1c8444581b6835b) (w 0xa9623d827483a7 0x9ec309843507c5 0x6dc19c85c505de 0x1f6c206844f071e)))) (q (q (q (w 0x146419c42ef8ee2 0x860108b2285e7 0xce625083ef13e9 0x1c021d3c31d09d1) (w 0x18f21d9c2e704b6 0x1f6c20f83d7111a 0x1ac439d43bf8ee2 0x227c35243c58d66)) (q (w 0x1e8c28943c79276 0xf260d284ed1476 0x26e2190c3930641 0x43c36f424d849a) (w 0x5560aa86de821f 0x9a0acc1590dbd 0x5e4011402782f2 0x61e0c386de8047))) (q (q (w 0x56a0cdc19b0dbd 0x6c36f415b82f2 0x6160c286de8037 0x1b7a088c1110dbd) (w 0x5e43b541998332 0xfa60bc866e87c7 0x1b7a1f8c8350dbd 0x5e42d143f3904a)) (q (w 0xfde0bc8a2a87eb 0x1b7a1fcc1791465 0x282436f43fd941e 0x100e4f586de8803) (w 0x1b7a20fc8310dbd 0x2aa436f4425949a 0x112e50586de888f 0x2cc2235cacb0dbd))))) (q (q (q (q (w 0x5e4591447d82f2 0x122e0bc879c8913 0x1b7a251c69d0dbd 0x29e436f41b18362) (w 0x12ae0bc88548953 0x1b7a264c1791179 0x280c36f44e18f26 0x145e4f886de89ef)) (q (w 0x1b7a059c0b30dbd 0xb6c36f451b8fea 0x12c625886de85b7 0x1b7a2aac1790c89) (w 0x20e436f45598c5e 0x11e623c86de8afb 0x1b7a20ac4150dbd 0x6436f45939606))) (q (q (w 0x31e0bc80c68033 0x1b7a2d1c8a50dbd 0x65c36f4427884e 0x30e06186de832f) (w 0x1b7a03fc07f0dbd 0x4c436f412b8256 0x17e0bc805e8263 0x1b7a19ec33d0dbd)) (q (w 0x5e40b644498892 0x7960bc81e482db 0x25a1bac3750dbd 0x5e41b2409782f2) (w 0x122425f878c82f3 0x4fc124822886cb 0x15b432481fd1016 0x238c29b850b0b62)))) (q (q (q (w 0x67443f44bf834a 0x2302091c2490246 0x262124c3890722 0xc3c0df409984ee) (w 0x16ae00486cc837f 0x1a2a2d9c1210e01 0x131c18e85c1803a 0x173e2308499093e)) (q (w 0x173c09e8265110d 0x1c143858a710c72 0x10f42d586f50e0e 0x1d437f45cf8e1e) (w 0x1c1c382870b1162 0x1c3c2e785290902 0xe2445c40758a92 0x1d6c27d85cf8e02))) (q (q (w 0x186c21b45d58e0e 0x5a6230853702d2 0x1c3c38285d50e15 0x15242d580750a52) (w 0x10de5a7868a80eb 0x15a4443886f0b81 0x1c1c382870b1562 0xf222eac5ab0dea)) (q (w 0x2b2426380cf159e 0x180c32b85b10c92 0xd5c1d185690e02 0x43417188e30a6e) (w 0x118426f8ab10e06 0x1c2c45887110dfe 0x76c37a87070e0a 0x1c3c2ea80750b56)))))) (q (q (q (q (q (w 0x34e46d80d2819f 0x23b41df80a104c1 0x13406986a30736 0x1c141e481e702da) (w 0x238c2d882e30cae 0x1bd438885370c92 0x1224381410d820a 0x79e240843d06b6)) (q (w 0x15bc033816d01a5 0x23b2069c1db021a 0x34c380838f0242 0xb8c301888703ce) (w 0x1c1c06784c30b56 0x33e03a87110e0a 0x1ae4069c0d50add 0x1c1438386e50792))) (q (q (w 0x238c2d882e30cae 0x1d438885370c92 0x4362d581db0dea 0xbca0b6c06d0a49) (w 0x79e3808443071e 0x1c142d5810d02da 0x33c37f80750e22 0x33e2a580758e1e)) (q (w 0x2c41f285a70405 0x17ec17186670e06 0x1f9a058c6b90ee2 0x1a8c1c9870100da) (w 0x36428480b101ba 0x195c33e83c90712 0x192447185b105c6 0x1c3438886f50a6e)))) (q (q (q (w 0x76c2d580750e0e 0x1d42a880cf0e16 0x2c62a380758e1e 0x652067c4690d99) (w 0x117c50d410d861e 0x9dc196844d058a 0x7a402683850702 0x14dc30d88e30b62)) (q (w 0x24d43e3862682db 0x10f40588375027a 0x238c2d88a3b01f6 0x22c42958776832b) (w 0x137422281950dfe 0xec41c0832d058a 0x1c0402680510d46 0x6943058a3b0d8a))) (q (q (w 0x238c2d882e30c72 0x1c1c03a85370c92 0x65605887110e16 0x1440b683b10d45) (w 0x33c38082a703be 0x1d44718585034a 0x6540fd86cd0e0e 0x65637a87050d9a)) (q (w 0x263c101cb1f0d71 0x1c4438185eb04c3 0x84382830f8e16 0x180c0ca843d0162) (w 0x238c2b682e30cce 0x8637a87710bf6 0x1c0c20b885f0e01 0x22c42df84df0712))))) (q (q (q (q (w 0x1c1438587110dfe 0x843b885dd0e0e 0xb02010c1950162 0x1c140ed86cd012e) (w 0xc3a04bc0210dea 0x1bd421e80b10912 0x15b417186670c06 0x6563b885fb11c6)) (q (w 0x105c0fd816d0e01 0x4142df8a3b0712 0x694383870b0dfe 0x1dc42ee88e30b62) (w 0x1c1437a8097032a 0x1a2a010c0750042 0x25e1d480e5021a 0x8603a854f0041))) (q (q (w 0x1c0c3e381290e01 0x1b343828083019e 0x2c438888e30b0a 0xe9436940cf8042) (w 0x221409283d281cb 0x153c067410d859a 0xacc10140cf80ea 0x4963888703131e)) (q (w 0x1702010c0210105 0x1c2c3888703131e 0x656171860302db 0x1c4445884df0e05) (w 0x1c1401081950407 0x1d42a780cf0162 0x1c0c3e381288043 0x33e4f386b88163)))) (q (q (q (w 0xc3e2de80870219 0x86010854d00e9 0x1c0a03ac0950ba1 0x1b3402e87050ff6) (w 0x7b41c8840886eb 0xea635c80d50d46 0x1b321dfc57f0d99 0x221c36643c9918a)) (q (w 0x1c0c1c784108813 0x1104208c70f0e0a 0x8410e8408888b 0x8410e86cc889b) (w 0x2b541cd80ce898f 0x22c437f87030b7e 0x14ae38787050e16 0x113437a84c706c6))) (q (q (w 0xba437f45a78042 0xba638787050e16 0x11362d38701089a 0x84263854b0185) (w 0x14c455d45a7889a 0x1c3c0d285c18e02 0x169c22684c70dea 0x1b1406a81ec889b)) (q (w 0xe3c28a86610b62 0x30c388870109da 0x76c06981db0a92 0x92c38040d38e1e) (w 0x1ae42a480c30e22 0x84387870501a6 0x154426386f5089a 0x19c33540d3889a))))))) (q (q (q (q (q (w 0x191c461839b0d46 0x92e385870501ae 0xba42df81210821 0x1c2c382870f071e) (w 0xfec1b2866a8243 0xaa438585370c92 0x2b5414188b08553 0x113635c87030dfa)) (q (w 0x131e458839b0771 0x28ec02680fb0551 0x238c2d881a508ce 0x113435c86e50e22) (w 0x1c1453886030496 0xddc24d42a98042 0xb7c25b88b50596 0x1134154856f00ce))) (q (q (w 0x92c35c86e50e22 0x29c430181210e02 0x11040ed870f0e0a 0x8410e80d30d9a) (w 0x36436642a98dea 0xdde1548021043a 0x6ac1eb892d0e05 0x1c440a785b50aae)) (q (w 0x1c3c15481a50a96 0x1ae437a85370c92 0x13b425f41ab86ee 0xe244a242a98e22) (w 0x155c25f8861065a 0x12042a4871109da 0x195c0d280210882 0x14dc32486f514e2)))) (q (q (q (w 0xe3c2a482a886ef 0x110424083770e02 0x1c3c37a81ab01a6 0x1c14010821d0d9a) (w 0xa41b1870281a7 0x8424085490e22 0x1c3c0d585c10dea 0x694010821d0d9a)) (q (w 0x26ca014c0d30dea 0x12bc36640d38142 0x6ae010821d0052 0x3e408d80470f7d) (w 0x10e416d85a30222 0x8410e86cd0356 0xa14449411b8052 0x7542f784eb0b1a))) (q (q (w 0x1dc41ab84930a6a 0x110417684890e06 0x1c2c174838f0872 0x12bc38087050a92) (w 0xa410e86cd0236 0x35422641ab8042 0x46c21c85490912 0x84014821d0d9a)) (q (w 0x6ac17481db0ade 0x12bc38085490e0a 0xa4010821d0d9a 0x46e2a5870f0dea) (w 0x4640c2899b108d 0x10e425784e3110e 0xe3c04188ec8233 0x6ae25787010e0a))))) (q (q (q (w 0x756149834b0c51 0xa410e81ab0d99 0x6ae387811b0042 0x46c0d581d50229) (w 0x191a014c0290042 0x151c014411b8f92 0xb8c3018a2e8357 0x1b422a858b06d2)) (q (w 0x141c03180370e16 0x253c1d68275055a 0x26242414037926a 0x35c22c82f104ee) (w 0x1bfc11480870a12 0xefc37a81a50c4e 0x15343f0813d126a 0x15b438081ab0042))) (q (q (w 0xa43b885dd11c6 0x3e401b8497056a 0x153426083db0952 0x76c01080290356) (w 0x756146872a806f 0x86a01bc4b9006d 0x69431384dd010e 0x1bd410dc5370c92)) (w 0x876217813d092a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26910736390),(2,136354945515551),(4,16644522015),(8,100955857984391787460157451),(10,76471420797393502849982491),(11,1058472920454709362),(12,1085496714423746606),(13,10671497262),(15,106397795060088695668989979),(16,129208052826167),(17,10604380207),(19,13825605679),(20,136355213951031),(21,9150666051479267508390),(26,129208119910446),(27,581900131038064691357357596727),(32,15503646766),(33,7261672155512732973785459335241831),(36,968376734893424754),(37,827020117203354897943815651452),(39,8080367521303252688919),(42,842273745968218226),(43,569518312129322200471960215577),(47,113260369256495),(52,126456119107681),(55,69823546725036846612226079),(57,123704722202671),(58,2150160748464657939917601346150427),(60,517964540790104090),(61,118210050842783),(62,7464798281412636652810498506235983),(63,118210050646062),(64,109416273159295822887477290),(65,15772377202),(68,224853819121674),(71,4243233054552609906717),(72,940939013525403961419945697309),(75,6775032984586063433319698783658015),(76,8522940745992001486887),(77,3320675157441081589766),(78,1117024664419754081),(88,8043748792320219947039),(89,8670987630975223283758),(90,129661463554705191426285585),(92,842273747042017394),(93,1855615002905542744),(95,113652235457531251960594505),(97,9298199462871707344942),(98,11142914363603156426799),(99,1360166259886776358),(100,2029367048982220718102),(101,19193389082),(102,19193389078),(103,10670538776),(104,8080637741132004384799),(105,986399382491619485),(112,981868841137872989),(113,37783396497502135961526363),(114,76171182081803195715403806),(120,222104838832168),(127,3800263492206267260938),(128,13208413748962376736809),(129,39050514736427039979787215294714732575),(132,2442101759366354820400458491782519553580589083),(133,1010270297844469834767580012637),(134,581898014790398284340425842719),(135,100616656707630),(136,127004935774254),(138,1058472921126355058),(139,157236269932555),(140,9150643533476633919534),(141,871582331471207808437796446296),(142,8855085730906832756774),(143,157244524519455),(144,871584749913219444983852744791),(145,940943842255763620476385353773),(146,871585958027039986324853235771),(148,7932662954980949614618),(149,8523238029752802369582),(150,102816619053134),(152,6899838974626769027118),(153,68009604453651418717520008),(155,9298140883638408863804),(156,7708211984171665776226566818062434),(161,623991301078208245865556205594),(165,111234531356220838533414989),(167,9298276008122253205596),(169,102815948431406),(170,129204227498030),(172,129205167022126),(173,102266125508655),(174,120410952949874),(175,9298276037814301646908),(176,136901614207129),(179,7342497225312352008643822783381510),(180,307045703955184264552217583654),(181,86748360332910008484978714),(182,106394770366084288217342049),(183,1053968764427460658),(184,1035891143395065898),(186,481935193277063238),(188,71032915284523648157630511),(189,34156139364758386114945066),(190,166029477404714),(191,166029477404710),(192,166029410254886),(193,896306371617738378730550288463),(194,11476983854),(195,96768433111086),(200,37783101309056312618115089),(201,2072672),(202,9298239996920843198561),(203,8892366574258851520558),(204,97318121644078),(205,132503030800430),(207,37783101309035419481268255),(212,8892389116448727556303),(213,139103993020471),(214,103669853607938883508887577),(216,6936818037214422122542),(217,12148170866),(219,1585333595798208599),(220,12282388594),(221,12550824050),(222,87419563778139),(223,12322934006825852985361),(226,14832836705),(227,23576710133417695275835402),(229,5755866086190589894703),(230,103916131229846),(231,9298276030116244635762),(232,15100747806),(233,871585959134110393701902245966),(234,594278926599015243673974284369),(238,5111781306087595994025131221123159),(241,1396146674501828646),(242,131951059656751),(243,569517103203245883964305186895),(244,1396146124410372118),(245,8855495628299160141870),(246,100065759387671),(247,15100682264),(249,120409074098346),(251,12765664863547799822362),(257,1135039062124118113),(258,76171182126842491329691772),(259,108207716346633456483983430),(260,16174759967),(262,1017933926738837618),(265,16980066335),(266,12282405017),(267,8375664083211111284851),(268,136351858475160),(269,66196141626474563151257642),(270,71032767710559512602501175),(272,13024374211761324810271),(273,487304456113845770582258270127587676749896),(274,118760544583766),(275,262474420308425731350280232983),(277,1032495794575179479080858001434),(278,517973337956999210),(279,1414162721943142426),(282,11437526309087280939033),(289,1053962723153625202),(290,4612203991212367454255),(291,508960090045931551),(292,1040445319886348313),(293,871582331729489277857981243513),(294,2535598341431173753980246311804957),(295,6107160605),(301,124259512541298),(303,12550840477),(304,106391338753714889350144028),(305,47524951741296243967051165669704065047),(306,56628540203050),(307,1842129481448546333),(308,34155733468823774910734358),(309,8295802660404734399410733718953994),(310,7140032177227444083076548151484503),(312,1040455773166624969),(316,37783175096029308653264927),(318,7464753769372479635652969415172113),(320,12618117929806504124441),(321,1040445321497026652),(323,1040445326933696657),(324,1058472370699362418),(330,157233317142550),(332,1058466322848481437),(337,4169365025010559090705),(338,1085495617529675945),(339,253974),(341,69823362131476081516896302),(342,8523382169133892862102),(343,127007620407462),(344,8080218893171848110102),(345,563012631691485213),(347,311),(350,563013732679901244),(351,128655343083563),(352,253978),(354,63779392602162),(355,8523382168583600185458),(359,66526963794007),(360,623992510225406860959541330074),(361,886401642377635721902182293551),(363,1630361895557537869),(364,6510207053),(366,1058466322848104531),(367,8523382168583398432918),(369,413),(370,111838108831314865575084082),(371,1585320400987488281),(372,1117024664017289303),(373,130306826453197),(375,2535600816404299764167285039292458),(377,37783138157503515693015110),(378,183623811194950),(379,15054128499943426236495),(386,1837530776011939919),(387,3911169165219880075336),(388,563012082338488349),(391,708172734943746079446115213343),(393,59485265268544525803150469104295788561),(396,91277847448039477437923375),(399,1058472921126330575),(400,544998782669348889),(402,12986944724889436889105),(404,539796868861465361438906736671),(405,2454411749915450809180565459427351),(407,4888642616122063389896995339395169),(411,4206245004558790656072),(412,114852565058373787259985949),(413,4612095891077415190557),(414,72846414752957380297039918),(415,138548934877277),(416,1017933926604423282),(418,120410953375858),(420,14430134386),(421,14698569842),(423,481941788937347119),(424,517249969341432040698140380590894528208968),(427,66528037576777),(428,8634112154473641828406),(429,37783396492998536334155867),(430,124259109585010),(432,1135043461982658749),(433,127008291610783),(434,7505073451668582870645960121663535),(435,1080990919330308294),(439,4612122917624860860447),(440,120407194484829),(441,871585958838962462137424551966),(442,554663029886753500918226313271),(444,6936868843000473018281953585455155),(445,5369356358),(447,486447589735653418),(459,72846340961464289342849070),(462,1035927980457377879),(463,94909975052706117683920943),(464,1040453024387555530),(465,6510313552),(466,623994323614131779300588527646),(467,563012082338078737),(468,450658233344396138273670094876),(470,136903762043084),(471,14361747487),(473,106393811040759681158610969),(474,8634085152673194278943),(475,1117015867454570701),(476,6510280784),(478,1139534415481421978),(479,10603913271),(480,111829881506892948152139803),(481,1558296054712647754),(482,6937208072120736654353789046415415),(483,56829162284100301369451494536578220087),(484,14631026747),(485,1294362),(486,12618117929805699014681),(487,70730646877534465519370282),(492,36574212297355938035589142),(496,1585335794821455960),(497,111226488611836796655501359),(500,128657021952047),(502,1837521980522823709),(504,1085494517078237230),(505,1062978718233223214),(506,1035928531555762223),(507,1040455772025569327),(508,8523413693780991590447),(509,139103053766856),(510,1040428282355720238),(512,132503232192558),(513,101716235460654),(514,129205167038621),(516,13891911710),(517,871585959134056323021737304151),(518,1585333595798102089),(519,37782510941179011878084630),(520,74961665939299978242089038),(521,4612167953620597448730),(522,9298240006267967332398),(523,12322934004627232448591),(524,1842129483596029981),(525,43433863667734),(527,8670987648019868377134),(528,193520556802128),(529,193520556769360),(530,1085496717980573742),(531,571994192503022838055887429655),(533,108203325485551235583762470),(534,2039904),(539,10670506000),(540,129208120270962),(542,15436898419),(543,15705333875),(545,126458200178759),(546,74961924220795233661280334),(547,103366643785774),(548,581897712522198550910600110126),(549,842274846687969326),(550,72544072554510293089919035),(551,66526963753040),(555,8855419053355559485469),(556,1080987069696835665),(557,62476251402708054973642869016728633416),(564,157236001693727),(565,1085494518957285422),(568,8892389116447921987698),(572,1058448727104962606),(574,1035946124346056751),(575,8855491060922825105507),(578,8634112154473709068347),(580,8670987648569691291695),(581,1035930730914562095),(583,846816880043695580120248672326),(584,134155586650226),(585,6510313560),(593,1058448729051447342),(596,1121523315976249390),(597,1053945129088532527),(598,33853797224871843798065196),(599,1058472920454783090),(600,9335137998015013806126),(601,4612194984015260409898),(605,1058458625931321514),(606,1292563332980850710),(611,1080977168387547161),(612,1053945127477592111),(614,34155954825249060334985233),(616,1058472920119394418),(617,8080619722335448588319),(618,1396198901304148006),(623,68725987041360),(624,8597218666330316947502),(626,136354609979506),(627,12323433960810652237898),(628,68725986951197),(631,120411020517529),(634,13651153627726985224245),(635,1058449279075696686),(637,37481165033591828967596120),(638,1139547610090455154),(639,93696215596118192817561625),(640,2080587798),(641,118761685926041),(642,563003285842837578),(644,138550948626493),(645,563016481593032760),(651,1058448728715903022),(652,68725987041368),(653,1062978719843835950),(654,53332220174353),(655,102815746965618),(656,15100682268),(657,5973401625),(658,1035946125620854898),(661,74962256262188566540705851),(664,544983387359035417),(667,420),(671,9150580471538992431218),(673,1585329197751697425),(674,3221610538),(682,1053962723153895471),(683,13651153631026661179442),(684,1085494515199189038),(685,940910601039015841510602686524),(686,213308745809960),(687,27179171846),(688,27447607302),(689,224853617901608),(690,120410080772283),(691,1135037413930401981),(692,3481969),(693,3514655),(694,3547451),(695,136351656902713),(696,103366957998188231465033759),(697,3514641),(698,111230030490288337657135151),(699,91282754872004460325232678),(700,9298212975316300472413),(701,3383583),(702,1040455770146414638),(703,5838921759),(705,1121496924475826326),(706,3547423),(707,424),(708,220455571390504),(711,819702966440738847),(712,986406526565662834),(713,76170997447703980284264494),(714,3186987),(716,13208949747138566045766),(717,138546586230899),(718,1837521980254511180),(719,7626800098753644282063944331755574),(720,14020088509751536082989),(722,2140065535520910950406),(724,168780672630856),(725,16644522142),(726,3449143),(727,108207494967663784778072111),(728,3547447),(729,106394143082207990894239841),(731,4612231017210795745367),(732,4612122900030191558685),(733,1121523315238363340),(734,1288077325875011610),(735,62128917250127),(737,3285347),(738,1824026575072108616),(739,1053956124809027743),(740,224306009833544),(741,65289927034732198289334346),(742,1396198901371297830),(743,87418825547862),(747,37783396492986989851140125),(749,100949475365906288218857503),(750,3514703),(752,3187027),(755,3383639),(756,416),(758,12214525983),(759,3514711),(761,481935743771099215),(762,3383643),(763,414381199000330266),(764,9187519004480523329721),(765,3514715),(767,222108463186019),(768,103366643671154),(771,1842129483596029962),(772,37783396461465091665748028),(776,11585118278274758623261),(779,842273746773524594),(780,842274846687944858),(781,3449191),(782,3481959),(784,534850550051423518200377278608),(789,1121523315909517519),(790,3481963),(792,1013389636590100503),(793,8523409193480704614602),(794,6107389983),(795,563016480385097815),(797,19194404895),(798,1135030266030686301),(799,3416427),(801,378344154972897286),(803,1585399025263312984),(804,3449203),(805,1139531115805499549),(807,157236269932573),(809,136354878718135),(810,517972787932479526),(812,391858252256043039),(813,102816753819802),(814,8523382168583801094294),(815,63779392733266),(817,36573880323514957748928556),(818,120411020255318),(820,563016481593065532),(821,8855446079908441407601),(822,136354474942544),(825,76170591758951444814364702),(827,68727262249052),(829,4612194984014454849553),(830,544997684231733304),(831,563013732679901276),(833,9298086840444423774296),(836,4612194984015663063088),(838,1121523314097201198),(840,1058472921126363343),(841,8486322008206566809616),(842,7505070978810781986970028349177906),(843,871585959134110393705593700449),(844,74962256293718162583183510),(845,8855446074959027961910),(847,1121519466343170129),(851,1117015867252736089),(852,4612203994514123972650),(855,68725987016733),(858,623994323614077709716646797342),(861,120410080764018),(862,7464550728467797728603775821422622),(863,846820507706706249576388157522),(864,129206173802669),(865,8855419025868774957083),(866,11437499272096421175318),(867,123157517418648),(893,83571004678233),(894,119857237205085),(911,8080367511959618904086),(915,623994323983093688972834766890),(918,544997684231667760),(919,14161477815),(924,7969961764346052993050),(930,508963388580814865),(940,111829881547431942942285874),(941,37481165033591828967596119),(944,12322934001327489499206),(946,1843312),(947,9298176929482153582706),(948,391843957598208031),(950,945838393240854617),(951,3394610782210705539094),(952,428),(954,1121520564580032626),(955,13577312604388730871887),(956,119311441690777),(957,1053960524197716082),(958,9298167939323516395550),(959,13872496542763753201752),(960,1288088323876970507),(961,563012083009683516),(963,124257364795506),(964,9298167919527810760758),(965,1135041810500395123),(968,990912328974418034),(970,129207314800791),(971,3099395317540793450536),(973,56630687948874),(975,120960977617055),(976,1504264404458922058),(978,120960977658043),(979,9150666051479267893455),(981,103366643630194),(982,1504258905692782599),(983,113260301246486),(984,827016490425869025854142144582),(985,1139531116342124698),(986,9298276025714439249980),(987,10268844060),(988,1360145915297792047),(989,846779546565165170),(993,1585329197751664657),(994,4237642543515028428393852329292736487647207468),(995,119859249930267),(997,10537345120),(998,121504357154906),(1000,1121511768487010418),(1001,9298240006267967348906),(1002,4612231017211466883163),(1003,37783396492990289057349692),(1004,1139513522008596634),(1005,3514721),(1007,12765583798204147130397),(1008,9298240006267967209642),(1009,10994750418568285085706),(1010,3416379),(1011,986407080079573106),(1012,111225787599529900205940815),(1014,1040449725382910154),(1015,3481903),(1016,1135043461982617789),(1017,1058469622188712090),(1019,3449175),(1020,1135043461646639261),(1022,4612167956919938048017),(1024,56628540211247),(1025,3547439),(1026,128658296430691),(1027,287),(1028,9150404784419448447030),(1031,9150593984536427307062),(1032,9298167934925336166493),(1033,3416445),(1034,1035946125889749142),(1035,213310893555784),(1038,118761685950623),(1039,1855545175393804336),(1040,1040449725315407986),(1043,2039932),(1044,986406526230118514),(1046,13892722734),(1049,1035946125620879474),(1051,1058466321506164850),(1053,124259243876466),(1054,13872514559911175979096),(1055,124259512311922),(1056,8265123215508995563547),(1058,14430150809),(1060,102816686727321),(1061,13872496542763753201720),(1062,120960977428594),(1063,1135028614817284268),(1065,12987070844371909402653),(1067,10551947485560401289245),(1068,842273747041992818),(1070,3947837444795876573190),(1071,120411020517535),(1073,3416435),(1074,58830448975883),(1075,7139707791294703840158286361124887),(1076,127008761110697),(1080,14631256095),(1081,103366643867802),(1082,123709756620959),(1083,120410617757855),(1084,120410953302203),(1085,120960977617083),(1088,986391134678106271),(1089,15099723800),(1090,1058466323049865370),(1091,13892837422),(1092,8671010108833265868823),(1093,9298140911124588765262),(1094,129207382008015),(1095,14765744330),(1101,121510599155912),(1102,7933045805483725889684),(1108,124259512279154),(1109,16624648679265192862998538),(1110,120410617782426),(1111,123703447691379),(1112,131955220553809),(1113,1017932277471658098),(1114,1139539913039519898),(1115,1058466322915647686),(1117,124807925784691),(1121,1040445321497026649),(1123,1585335794821357645),(1124,1121511768352768114),(1125,1121520016703504534),(1126,7261716728910819167369514036420638),(1127,846779546565034098),(1128,13356005721448725102666),(1129,7261360160768925175141195976376392),(1130,1040449725517127830),(1131,1013413832088191132),(1132,111230030490288337657126959),(1135,3911061066183834943494),(1137,432),(1138,13577312604388663763017),(1139,139100771557490),(1140,1085494518957400233),(1142,138553095626840),(1144,4612208495364301086808),(1153,1585329197751697487),(1155,1974368),(1161,8560329705974532849870),(1164,1058466873409683661),(1165,891425031574052344718489616454),(1169,127008090284239),(1172,134154512908402),(1175,8855491084563197567006),(1177,11437526291494759424041),(1178,9298240006267967594703),(1181,12618009843415447429145),(1182,118207567044691),(1183,12765709898993713274909),(1185,931039717331005828323848421448),(1188,114852565094406983399596124),(1201,1085496717980950733),(1202,1585329197751664719),(1203,118207567044679),(1204,1630361895557636173),(1205,198465338834984),(1208,940906974040123966614305194044),(1217,121510733349021),(1219,1085496717980852429),(1222,12617998506),(1223,12987070839973862924305),(1224,17531343052985563827470346),(1227,102816619479190),(1235,1044962122311327951),(1237,120960977592525),(1241,986399382491603098),(1247,7707625170669437038695704552898632),(1250,1058460275534569670),(1254,66499000721098271890817174),(1256,127008023109787),(1259,1121523315976560841),(1261,1053962723153895575),(1262,12322888965331752706065),(1267,10671595544),(1270,986406529786921110),(1276,1824007878944710662),(1278,102816485294234),(1279,1139531114798727325),(1280,716158660535656537),(1289,1040448076048335047),(1292,716158658924912719),(1294,12987156414964926521435),(1296,986406529988247702),(1297,1135011021960085660),(1298,1135011021960126620),(1302,1040455773166624934),(1303,1585390221720780879),(1306,1666447868322136114),(1311,8855419053355559501905),(1312,12349530278),(1313,8486511180284925698087),(1315,11585118260682304167978),(1321,20065632262),(1322,2140029502325308604422),(1324,3039585),(1327,139100771688618),(1330,15100796956),(1331,109412398870107956041179215),(1333,1053962723422486682),(1336,3383355),(1337,13355929156955920621615),(1351,13356577678601401155626),(1352,1974392),(1355,103367622207080622914215958),(1363,1139513522210095258),(1374,131951059410991),(1377,14497276083),(1380,1837537373954220104),(1382,1842038771873669164),(1392,355814610286403609),(1393,4612194984015730008106),(1394,1139539912234213546),(1395,1751930493697449994),(1399,116010759012502),(1401,8195009592078595304595239553302568),(1404,9298240005716868702286),(1406,103916399558813),(1408,9298001285247925452954),(1421,11585118260681968443421),(1423,10671595536),(1426,1117024664420090039),(1430,120411020517559),(1441,3431468238265322127366),(1442,1040451924875927702),(1448,10671497244),(1449,16175120567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb4293845106f9 0x136426e81fb09d6 0x16c421781a50d8a 0x1bd429b864911c6) (w 0xeb4156804d006e 0x1b2a0fdc0210052 0x86c44386f9061e 0x1614166849b027a)) (q (w 0xf5c517421b91c6 0x1374196879f0e16 0xefc37a81a50dfe 0xb8c301842f0436) (w 0x126a10dc5370c92 0x2592114c2cd02b6 0x1c2c37f876106da 0x177417186030e0a))) (q (q (w 0x19240d284dd0ee2 0x126c15a86f50a6e 0x10bc10d822902b6 0x13040fd8701006e) (w 0x56e014854d0356 0xb2c01b821d0935 0x69437a41fb82b6 0xcb429b864909ba)) (q (w 0xdc21781fb05d6 0xdd4388403782b6 0x7ee101870482b7 0xe241d883010651) (w 0x76c49187ed0e0a 0x7ea10dc0290042 0x98c153421d8356 0x161401081db0d9a)))) (q (q (q (w 0x982114c02911c6 0x1c4438587030c22 0xb8c47186030ada 0x1c1411486f5034a) (w 0xdc10e82298356 0x1ae201bc0290a9a 0x69408685b9014a 0x1bd438287110812)) (q (w 0x12ec2dd87010356 0x5540148021059a 0x86c3664037806e 0x842dd80c30592) (w 0x1bd401b81ab0052 0xccc19d83a8821b 0xf74086870102b6 0x1c143888703034a))) (q (q (w 0xdc0d581db0dea 0xd9452c8422806f 0x1fb41d083890602 0xb72086c2cd1246) (w 0x192436684dd0156 0x122421785370206 0x6940868701034a 0xdc11487050dea)) (q (w 0xde014854d0042 0x40e2e4829b05e9 0x238c2c280110111 0xc1a086c7710bba) (w 0xcb438084dd071a 0x1b3405083d110be 0xf5c1f58103021a 0xe241a985dd0c92))))) (q (q (q (q (w 0x1dc429b83a30d72 0x1bfc45883090b7e 0x120438287110e16 0x8437a81a50882) (w 0xdc10e80370356 0xa42a780290a9a 0xc74416868a806f 0x1c443858703081e)) (q (w 0x222415341038e0a 0x55601080370d9a 0x137c35c831d163d 0x1c4438587030566) (w 0x1c1437a8439126a 0xdc01080290a8e 0xb9c067415b82aa 0x1c2c37f88b10612))) (q (q (w 0x1c1417186030e22 0x5540ad84af0e02 0x8401480370a8e 0xa42a680290a9e) (w 0xad405283d48043 0x20142dc88d10d72 0x1c1438884090e12 0xde1d884ee8053)) (q (w 0xa2052c5470b55 0x18fc3858805146a 0x14dc32481a50bd2 0xa601086f5014a) (w 0x1284086810b1205 0x1c2c37f86cd0e12 0x180c38387050e22 0x294085c2e30c72)))) (q (q (q (w 0x1bd2014c0210052 0xa601481558792 0x13741eb832d0f3d 0x1c1445888050746) (w 0x1d1a0adc5370c92 0x1d3c3a8871b00fa 0xb8c31c86030e7e 0x694443815a8357)) (q (w 0x56e01080290dea 0x221c0ad85470a55 0xa210dc6f50052 0x86c0ad81fb110e) (w 0x1d220adc54b0053 0x22bc242421b88fe 0x840ed815b0e22 0x1c22014c6f50052))) (q (q (w 0x1c2c37f87030306 0x29ca0adc7070e22 0x20142d78319098a 0x76c383870b0e12) (w 0x186c47188030dea 0x842f4863f0a6e 0xe2442f40298052 0xba429589650e02)) (q (w 0x1c2c38284090dfe 0x152c36682e30c06 0x1637a8029000a 0x248c1c4882d0c8d) (w 0x162a38004843b 0x4404482a11591 0x1bfc3bb89651206 0x18e43018705043a)))))) (q (q (q (q (q (w 0x1774471858505c6 0x1bfa044c70b0ee2 0x1c04044862b012e 0x2458d84690d72) (w 0x1c2c38486cd0942 0x161400280290e22 0x1dc42ee88e30ada 0x22601086f5034a)) (q (w 0x22c406a82e70d45 0x1c0419c84090d72 0x1c2c06187090e0a 0x1401480c10e22) (w 0x8417186670c06 0x142210ec6f50112 0x1c3c0af853113ce 0x1c042a780050042))) (q (q (w 0x22400280290186 0x1610e86f5034a 0x1b340cf88270011 0x1437a870b0e12) (w 0x7432340898042 0xb8c30188c3043b 0x986382870f0453 0x23c380824b0d71)) (q (w 0xa4387826105d2 0x1c2404482e30c06 0x151c00286f50042 0xc742ba40298a96) (w 0x35c047c70b0d16 0x22417186390e0a 0x694471856d073e 0x1bd438480290e22)))) (q (q (q (w 0xe7c06c80050042 0x8400288e30ada 0xa437a81a50112 0x124c1aa84f8800b) (w 0x1f7c35c40298cfe 0x1a8c381832d01aa 0xe241cd825b1166 0x1c3c3ad84fb0e02)) (q (w 0x1b3429487070e0a 0x17ec21d80050dea 0x1c2c01080090ee2 0x113406b86468113) (w 0x10240ae852a84c3 0xa1600480050dea 0x1c04146c88705d1 0x1132142c5ab050a))) (q (q (w 0x1bd4002824b02ba 0x1dc43ed85ab0112 0xba2044c70f0e0a 0x224380838f043a) (w 0x1f6c2d587050e1e 0x248a044c5470ee2 0x994383421d8762 0x1bd40108709028e)) (q (w 0x48c3e2424b850a 0x92c22087110e1e 0x199c31f870b0e12 0xa1417185e90c72) (w 0x8404486f5000a 0x2c612d80b08497 0x1742de81090205 0x30408580b10e02))))) (q (q (q (q (w 0x1c2438580050dea 0x1c1c21d87050e22 0x8404488e30b0a 0x7ec45883b28163) (w 0x1b3406a86a30812 0x199c19c86b90162 0x1421d82e30c06 0x84384870b0dea)) (q (w 0x2c638280890e22 0x1bd40ed82630205 0x306058824b0112 0x14060806f023d) (w 0x238c2c280b10e0a 0xf9c15085c88183 0x240c3f488c7021a 0x1c2c06086ff0b7e))) (q (q (w 0x180c38287110e12 0x8404482e30c72 0xb9c20488b08183 0x35406186a30e02) (w 0xce435c80c10d9a 0x1bd417186030cce 0x1c4401087090e16 0x2c605887050112)) (q (w 0x16242e286510051 0x291c0c7818d01e2 0x18e42b6817b11ca 0x1c1c17188e315c6) (w 0x1c14125850d000a 0x1c2c04487110942 0x1c2437a80b1028e 0xa5c06940c18042)))) (q (q (q (w 0xa41ee85c50e06 0x170c35c82b50ca2 0xce4523848d0c26 0x15b431f86cd086a) (w 0x17a40cf8ae30cce 0x51c25082e311c6 0x1bd400280c10882 0x1c24385824b0a1a)) (q (w 0x1c1404487110042 0x2262a580298162 0x2992058c0dd0051 0x1c0412d87030122) (w 0x1a8c2b7867d0726 0x1421d87070162 0x1c2438580290dea 0x24366870f0e22))) (q (q (w 0x238c2b682e30cce 0x840ed87710bf6 0x26604c83cc800b 0x1a8c2b782350726) (w 0x30c38080b183a2 0x1dc42d885ef000a 0x2438786cd11c6 0x153c044802903b6)) (q (w 0x153c01440058052 0x37c06240898b56 0x200c04480290183 0x1438486f511c6) (w 0x37c46c40058042 0x2262a480048053 0x12069c0db0d15 0x25ac23741038aa2))))))) (q (q (q (q (q (q (w 0x1c3c2cd816e8213 0x22437a81a50217 0x16143c0410d8042 0x1534086411f91c6) (w 0x824366410d800a 0x9ec179416f800a 0xe6c04880ce82f7 0x24638888ed0e06)) (q (w 0x221c12d81e70dfd 0x199c086843b0122 0x17ec471856d05c6 0x1c240b786f50ee2) (w 0x2a4404487110042 0x24608180050e0a 0x1bd2067c54d0009 0x843848091069e))) (q (q (w 0x286437f40918e0e 0x19b40db8887067e 0x1c3c17186030e0a 0x1c3c06187010162) (w 0x16c400480910d9a 0x2243b885ef11c6 0xa7c4a140b183b6 0x1bfc46183b90a22)) (q (w 0x16842b1862505ee 0x130c0d284ed1266 0x180c0488441000a 0x16c417186670cae) (w 0x238c2b68147148e 0x30e04487110dea 0x230c141837111d9 0x1732048c0910112)))) (q (q (q (w 0x158c566859101fa 0xeec17781230e02 0x17a431f85b10cce 0x238c2b68147148e) (w 0x40e171860305ee 0xe541c783370be5 0x40c38188ed07ba 0x24437f88c7081a)) (q (w 0x1bd417186030186 0x1c3c48380890e22 0x1438480090d9a 0x8d2002c0b10042) (w 0x238c2d882010132 0x12010c7710bde 0x2263708005819e 0x160028b250dc1))) (q (q (w 0x14048c0410111 0x4a41b78700800b 0x1bd438887030f8e 0x10f449a86cd0133) (w 0x221c38280050a8e 0x30e2a380048163 0x273204cc0990e09 0x1c0c1a38b2d038a)) (q (w 0x32c382804d010e 0x238c2c282a70c6a 0x2342067c0890dea 0x40e3848711100a) (w 0xfac2a1410d8e16 0x1c44081868b0586 0xb8c30186070ba6 0x24c31a85e90c7e))))) (q (q (q (q (w 0x1c2c47185850196 0x33c380882d0e0a 0x2c406186f505da 0x1b32049c8870d9a) (w 0x23941a840b18132 0xd2c46481f48187 0x22a2067c1b90f2a 0x2c406781238876)) (q (w 0x1404980890a8e 0x16ac2a78091110e 0x221c2d5854d110e 0x172419884da800b) (w 0x3fc2b084f10346 0xc5418d8145027e 0x1a2c1f1810702fa 0x1c0c00e80c7157a))) (q (q (w 0x1bd438587070e1e 0xb8c31c843d0912 0x14dc32488e31006 0xfd2049c5ab000a) (w 0x16ac049806b0372 0x5f2049c089000a 0x24c00e8abd057e 0x1447188030b56)) (q (w 0x31600e80c48127 0x24e0448b530125 0x16ac04982290e09 0x146438140cf8e1e) (w 0x230c2a48711065e 0x1c3c38280cf0126 0x3fc238809281ff 0x15da067c0cf0112)))) (q (q (q (w 0x238c07d8803003a 0x10fc43480050056 0x1ee2015c0930b56 0x1444401829f095a) (w 0xee432b86670b42 0xb8c276824511c6 0x1437a87090e22 0x152426188c30882)) (q (w 0x24c04480cf0056 0xa0a015c7050e1e 0x24c2d5802b06e2 0x982015c7050e1e) (w 0x16ac37a87710fb6 0x33e04988c30056 0x230c067854911d9 0x1c14387802b0126))) (q (q (w 0xccc2eb8a648057 0x1bd42d587030e22 0x152c18f86910e02 0x452067c0930056) (w 0x24c00280cf02f2 0x30438440938056 0x238c40186f5000a 0x15442d5802b0126)) (q (w 0x151c015c70f0056 0x3062a6802a8127 0xac36685470131 0x33e002843d0912) (w 0x24c06780830161 0xfec14380228163 0x1672067c2cd111a 0xa6435c86cd0832)))))) (q (q (q (q (q (w 0xc442b588b70516 0x124c1d187710602 0xf5c1d087010e0a 0x2c4166888d0e16) (w 0x2c6015854f02aa 0x14040ce804d07e9 0x1c443f28015045e 0xafc40286a90bd2)) (q (w 0x1bd438386cd0e12 0x22438580050162 0x2240918870802b 0x5636680150162) (w 0x1ae415a8983111d 0x1c442508339091a 0x10fc0aa89d70a8e 0x1c2438586f5002a))) (q (q (w 0x204c31f8705057e 0xac00280b10bd2 0x1ecc5718710802b 0x1ae4454834b085e) (w 0xb0443880870116 0x1c2c37a8089002a 0x1405882bf0e12 0x56015854f0d9a)) (q (w 0x52045c54f0055 0x12240b640158182 0x542a3843d000a 0x1dc438287db0056) (w 0x5406287088163 0x2c400288e31006 0x20c09240b18dea 0x1bd438587050a8e)))) (q (q (q (w 0x1dc43ed80b1002a 0x2d4404740b18056 0x1c2c38487110672 0x199c00a80050dea) (w 0x24c17187050c72 0x23b2058c0b10127 0x3164918b450712 0x7457780fb018d)) (q (w 0x5416680ab07aa 0x263c21b4005800a 0x2ae47687030722 0x1c440628701000a) (w 0x1dc43ed80150a8e 0x1c2c01588e31006 0x54044870500d6 0x1c446a40058162))) (q (q (w 0x160028092802b 0x5421f85f90e5d 0x30400240158ef6 0xe2433240058116) (w 0x1dc41dc85dd0bb6 0x1c1445887070132 0xd438586cd0dfe 0xae04480a5000a)) (q (w 0x1341c482770449 0x1ebc2df837b048e 0xd600286ff0d9a 0x22e38587051162) (w 0x2b22015c0050056 0x128447285db04d6 0xd4c00882130e22 0x15ac2ee863f12d2))))) (q (q (q (q (w 0xee431c85e90746 0x1c1c4028a710ee2 0x1c2437f870b0082 0x2428680051162) (w 0x1c1445880350d9a 0xac37a80890e16 0x22a404c4035800a 0xd4044802b0876)) (q (w 0x22400480410a8e 0x1404540098d9a 0x1433540098012 0xae044800900e2) (w 0x1a8c2a380d5067d 0x16fc17483a30722 0x2400286ff1162 0x1c14385802b0e02))) (q (q (w 0x1c0c06a81ca8013 0xe241cd87e70d46 0x5e03880170e12 0x1a2a015c0710b21) (w 0x1437f87070e8a 0x10c38740358e02 0x22403880050e0e 0x10e2c3861d0b56)) (q (w 0x2402180df0069 0x242a7870b0b56 0x10e2a78008806b 0x22e04480410069) (w 0x37c55e827d0d15 0x1bfc01a85ab0012 0x1fbc2b487710bba 0x1c2c002808b0b0e)))) (q (q (q (w 0xd62a680098086 0x1a5c38240438b56 0x53a045c0050c06 0x35c049c705067e) (w 0x26600480430a92 0xc3406a86fb0771 0x1bfc387868b0126 0x10c0048549000a)) (q (w 0x22049c7050132 0x1a8a049c0930aa2 0x1a2a04cc703152e 0x1bfc38286a3064a) (w 0x277435640a5800a 0x24a058c6a50d02 0x1c44144093806a 0x35406b80a48183))) (q (q (w 0x30438082e30c06 0x10c04480a10126 0x1c1442987108143 0x30635c80a58e1e) (w 0x194c04440ff8e02 0xb8c06a808a8247 0x49606b80428117 0x48e00485510245)) (q (w 0xcfc16740918122 0x28409fc70f0e0a 0x24c2a4802b0e02 0xae02180890012) (w 0x242a481250115 0x1c02045c0430056 0x1c14476813f002e 0x1437a86ff0e1e)))))))) (q (q (q (q (q (q (q (w 0x2409180930a92 0x22c01580430112 0xd400485510122 0x1bfa004c21f000b) (w 0x140ac849d059a 0x26342a087a4802f 0xad428d879b0e02 0x140ac843d093a)) (q (w 0x1421e8017082a 0x1aea00bc0830e0e 0xee2015c005059a 0xbfc180866d0446) (w 0x118415a82770296 0x20140b8859906ae 0x1c3c38587050e0e 0x187417186390e12))) (q (q (w 0xd617685870c5a 0xfb2021c13d002e 0x1ae4206890304ce 0x1c2c36687050dfe) (w 0xb8c301870f0dc2 0x192a044c8e30b0a 0x6ac0b88089056a 0x5c02180050a52)) (q (w 0x2d43454043827a 0x61c41681890196 0x1c14383842b01f6 0x1ae4384870b0d9a) (w 0x161c30e87710e1e 0x224045c8e30b0a 0x1400b804313fe 0xc2435c40438aa6)))) (q (q (q (w 0x1aa423486f28123 0x11c53540938e02 0x10a050c005047e 0x11a437540b58a8e) (w 0x1c0447185850126 0x1b5435486dc8127 0x21e415a81028247 0x24c00285870c5a)) (q (w 0x1b62049c70b027a 0x5c38480930246 0x12049c0b5027a 0x94c00240b5835e) (w 0x49612880048247 0x1209fc1570009 0x6ec002414582b2 0x2be0578004828f))) (q (q (w 0x12053c0a70009 0x8cc00240ad815a 0x27e04f80048297 0x12054c0a90009) (w 0x8ec002414f846e 0x55e11e800482ab 0x120acc2390009 0x8fc002416d84b2)) (q (w 0x546004815082df 0x5320b8c009034d 0x54c002414d8012 0x5e60da800482a7) (w 0x120bec2310009 0x954002418984ae 0x68e4248004833f 0x120d2c5c70009))))) (q (q (q (q (w 0x185c00241a78cb6 0x6d61f48004835f 0x120ddc3f30009 0x147c00241c590f6) (w 0x7464c680048397 0x29520edc7750009 0x107c00241e78012 0x8264cb80048403)) (q (w 0x12109c0091321 0x1594002421f8f76 0x8963e880048447 0x12114caa70009) (w 0x1d9c002422f888e 0x8ce22580048463 0x1211ac25f0009 0x20fc0024237906e))) (q (q (w 0x8ee42680048473 0x1204dc0090135 0x2bf400240a38146 0x8fe23e8004847b) (w 0x12122c48b0009 0x128c002424b90e6 0x6c60d8800484a3 0x12129cb010009)) (q (w 0x132400242558956 0x96642c800484af 0x1212dc4f70009 0x2cc002425f8a2e) (w 0x9864ed80048167 0x12131c51b0009 0x233c00242678962 0x9f62aa800484d7)))) (q (q (q (w 0x12141c7a50009 0x1864002412d825a 0x15602a8004850b 0x12143ca5f0009) (w 0x85c002428b9076 0xa4e23c8004842f 0x16920f9c1f30009 0x105400242978012)) (q (w 0xa6e2c980048533 0x1214fc7870009 0x4e4002407b80f6 0xaa627280048273) (w 0x12156c9fd0009 0x239c00242b39102 0xb0e00487e2857f 0x120cbc1970009))) (q (q (w 0x12400242c98f56 0x1fe03f80048093 0x12095c12b0009 0x7ac00242ab8556) (w 0x4c6098800483d7 0x1205cc0b90009 0x101400242cf90f2 0xb76224800485b7)) (q (w 0x120b3c00902cd 0x1f6400242e78c02 0x260048226800b 0xa9c043804d13d9) (w 0x89e47185850196 0x89c38084690dc1 0x89e36688e30b0a 0xb02175c5850195)))))) (q (q (q (q (q (w 0xbc605082ef810e 0x29c17886b50da5 0x24c2a382270142 0x8e2021c0170086) (w 0x5e02180170876 0x10e38083bf0dc1 0xf2a049c2e90e01 0x2c9400b4227810e)) (q (w 0x83c0878a4085e3 0x8d410a80ea841f 0xbc4107815301f2 0x2bc0b740eb802e) (w 0x5c07581f2842b 0xc9c23d833c802f 0xd1c14188ad1306 0xcf41a182a481d7))) (q (q (w 0xf5c18081c51356 0x1c0438781b7089e 0x65c09280f901d6 0x3ae1718603028a) (w 0x124c351839b0e1d 0xd1c408889d054b 0x3ac12981d701fe 0x5642a482e30c06)) (q (w 0x180c05240eb802e 0x15c439040a585c6 0x203c1c786db0e96 0x29aa07fc7010d7e) (w 0x135a0ebc145068e 0xbc61ac86f31012 0x1dc42f781d701fd 0x1c140758a6b065a)))) (q (q (q (w 0x16f436640eb828a 0x3ae11380ea81ff 0x1524179c19d0215 0x51c00b80eb028a) (w 0x213c0e240eb81d6 0x2bc12d82ad008e 0x65c21e8267042a 0x1b820e2c0eb002e)) (q (w 0x85207fc58501fe 0x71607581c5028e 0x22b427082f90679 0x11c20080f907aa) (w 0x65c05082ad02de 0x71400b80eb015e 0x3ac2a6801681d7 0x65e2a6865281d7))) (q (q (w 0x98a00bc0eb002e 0x3ae21e825b0a76 0xd6075813d0069 0xd40aa816d0115) (w 0x2040d5403581d6 0x8042c3862d0a52 0x4f400b843d006a 0x5540b680888117)) (q (w 0xd62a980350116 0x2262c3862d02b5 0x1c0c366864f0d71 0xb240b688e30b0a) (w 0x240a01ac035002e 0xd42a9408b8dfa 0x4f40a28726806b 0xd6113803481d7))))) (q (q (q (q (w 0x17741718603003d 0x151c01a41ab8ee2 0xc74274809a838b 0x32c153868f00b2) (w 0x1aa44688013105a 0x1ccc39a873b0862 0x238c2c286e70e6e 0x10f414c85870c5a)) (q (w 0x1e0c0b281e68027 0xcb428288df0d52 0xf7418883890702 0x16438884df0a32) (w 0x25417682a7009a 0x2b0c0ac409b8026 0xf7429983890482 0x1d1c3a684a10a32))) (q (q (w 0x1a1a0f3c2e30cce 0x26c379898f105a 0xa64171860303ce 0x246a04dc013087a) (w 0xa9c57381c70c3e 0x1d5c26f8519053a 0x26c3a486ef0436 0x1874176850d012a)) (q (w 0x4c21e82990b0e 0x26c09487108137 0xae42d4409b8026 0xe341c581c302e2) (w 0x1e243ac88d109ae 0x1bbc37683590de6 0x1c041ce83330afe 0x161c31680130136)))) (q (q (q (w 0x10f414c85370c92 0x180c41683728027 0xbbc009409b85c6 0x71401a80170136) (w 0x51411381ca8027 0x12844df409b8026 0x15fc37786ed0622 0x137c28c83dd071a)) (q (w 0x17a440987030e22 0x10ec286828b0e02 0xc5c40989be82e3 0x24bc2f484930622) (w 0x1b643be86dd0ce6 0x5c009809b02e2 0x4e0e280350a1a 0x58c40b85950299))) (q (q (w 0x128434483e711ca 0x231c48180110d52 0x1c5439b87330e6a 0x18e430188e30b0a) (w 0x463b885dd05c6 0x234a01acaf9079d 0x724279821308ca 0x156c33b843102ca)) (q (w 0xc4438c8af90e36 0x199c21e82990356 0x137c2c3861d05c6 0x7ea04ac09507ba) (w 0x1c1400b81c50026 0xcb417e83828027 0x33402682b50786 0x199c38085850bea))))))) (q (q (q (q (q (q (w 0x14b41c4838f0ce2 0x1c4427683dd11e2 0x126424e849f0e06 0x5143878549087a) (w 0xf40b580ca8137 0x72c0438711029b 0xf843884165828a 0xe3c234857b0c06)) (q (w 0x1c0c2a481650e02 0x5c009870f0136 0x72c043814c82cb 0xbac306414d828a) (w 0xf740a68701036e 0x21c38181650de6 0x4c2a4809b0396 0x1b340a2870f002e))) (q (q (w 0x26e38280130a9a 0x3320a6c43d0401 0xe642c283030656 0x23b437f88e309be) (w 0x1c44381870f0a92 0x26c36686e10a92 0x153438280170026 0x5b437e409b8026)) (q (w 0x5962a48012819b 0xe5425384a50f2d 0x8b408081a10732 0x2014085871111da) (w 0x161c30e87070e12 0x47c253821282d7 0x5ac08081a10faa 0x1c24402810b0e22)))) (q (q (q (w 0x1c0c2c3861d0e0e 0x26c0b286cd0e1e 0x1c0208fc6e1002e 0x1c3c476838f0516) (w 0x5c04d81650876 0x1c14009854d023e 0x1d4c21881668027 0x45c2c3862d0e9a)) (q (w 0x4a04dc8e30b0a 0xaec3d0411f8ca6 0x1c6c2bc890282cb 0x151c2a6829882d7) (w 0x180c50e871082e3 0x70e2a3882d05c6 0x4f4120808702ad 0x1c2c0e1870282af))) (q (q (w 0x3e41058a408387 0x7161078153030a 0x5c08f854d0385 0x62411741c38e0a) (w 0x105c394418981f2 0x1dc42ee87470e36 0x46008873a8393 0xd409488e50129)) (q (w 0x18e41b5872315f2 0x9fc04d409585c6 0x2541858a6702ea 0x442c3862d0862) (w 0x256171860302d6 0x25438c81ab0285 0x7da04ac3a50022 0xd40ce855b02ae))))) (q (q (q (q (w 0x59438986951116 0x199c2ee85fb0c92 0x14dc04a81c90022 0x151c1d282e30ee2) (w 0x5c40e180170e16 0x59a008c11f087a 0xd615d84310f5a 0x4608f854d0021)) (q (w 0x177431681170069 0x1c5c3b885870ad6 0x1b4c39e87310e7e 0x10f40b881c30022) (w 0x1c0a008c11f002e 0x18f448186050456 0x1c4435c80870482 0x151c12f821f0172))) (q (q (w 0x1c2c0dc812d028a 0x10ec14f40358a9a 0x47c0088017006a 0xa6a008c7050026) (w 0x11c29d879f017a 0x2cc12f826304b6 0x221c0084013815a 0x1c042a482e9002f)) (q (w 0xf1a01ac01100fe 0xbc4205838f01aa 0x1924301801b0e1e 0x14dc171832d0fee) (w 0x1c0401a801714d6 0x10f403f8013015a 0x532009c7050022 0xf7c03c4035910e)))) (q (q (q (w 0x26e2a482e8812b 0x1d4a05cc07f0e02 0xf1208fc75106b6 0x17cc282863d01aa) (w 0xccc178811f0576 0x74c13684c30e06 0x180c3fb87010172 0xd429b864905c6)) (q (w 0xccc1bc411f80fe 0x1cfc38b827b0eb2 0x47c374873d0e62 0x5c29b87f70c92) (w 0x1fc00980350e02 0xd2c0e740138022 0x10ec00b83410172 0x4c00880ad0526))) (q (q (w 0x1c3c37e81b6806b 0xd40098701057e 0x4403f82e30c06 0xe3c47640138e0a) (w 0x1fc00987010e1e 0x194c3828011006a 0x15042a687e08027 0x11c059826307a2)) (q (w 0xa4c12f825b087a 0x440568013028a 0x2ce2a38012806b 0x214005826f05a1) (w 0x94c34180f50712 0x2c406a81610166 0xec00d86e11276 0x29ac130832d008e)))))) (q (q (q (q (q (w 0x1c0400980a102a6 0x1dc42f785dd015a 0x5c01a801100fe 0x534149400b8e0a) (w 0xe4402b4035910e 0x18f434f83a280af 0x4c00d80b101aa 0x221c02b87710bba)) (q (w 0x4403f87010016 0xaf40b540578166 0x1244025870b09d6 0x15340a3801b09fa) (w 0x177402b82c90482 0x4c17187710c06 0x2c44380350876 0x75424940358022))) (q (q (w 0x15342a3863d0746 0x27c005807f0026 0x1c1400b8011006a 0x7140bc82b28017) (w 0x18b42a6815a806b 0x10ec14f80170b0e 0x44009803504a2 0x4405480b30016)) (q (w 0x463f884908017 0x152c009c5510531 0x152c0054017887a 0x12e0408708806b) (w 0x56402bc24102bd 0x5c01a82f3002e 0x5e00585510016 0x8a2040c5510015)))) (q (q (q (w 0x17b438040858366 0x5c1458042813f 0x42058c1450876 0x24bc1bf401182fa) (w 0x1b5c36e86cf0da2 0x5c05881ca8167 0x61a00bc6cd05de 0x12f2058c135025e)) (q (w 0xf429240b980ba 0x4be2218206823f 0x5e005854f002d 0x5a04cc0990e1d) (w 0x167c3774135910e 0x1c3c22183cc8287 0x15bc0a1814d8d46 0xb8c2f7865701ba))) (q (q (w 0x2c03f87010ee2 0x153c0408135002e 0x104c38840178016 0x1c2437f87030d72) (w 0x43c20181f0826b 0x53c091803d01f2 0x53c0bb8013028a 0x10f4131817904a2)) (q (w 0x5c00582ed025a 0x94400b4013828a 0x2332087c0af007b 0x1c042c3861d0582) (w 0x10bc21e854f023e 0x4c005810f0402 0x2c2a8803d010e 0x9042a5815e8027))))) (q (q (q (q (w 0x4b4005824b007b 0x153c009801705da 0x7e2087c0810016 0x5e4130872f050a) (w 0x4c5358153002e 0xf40aa411f821e 0x4c005811f04b2 0x18b4025411f802e)) (q (w 0x47c009810f0b0e 0xd74008404b827a 0x5c02581b904d6 0x4601a80130876) (w 0x4401a808904b1 0x5c009810f023e 0x2c2a8800b0a9e 0x4e097870e8023))) (q (q (w 0x1a2a008c2270021 0x4c02a40358cf6 0x161c30e806b110e 0x4403f801704a2) (w 0x153c04080110152 0x1e9c021400b8016 0x4e21f800b0023 0x215c381401784be)) (q (w 0xd2c29f404b8dc2 0x15ac02540818476 0xd2438086cd0ee2 0x14f435c89290476) (w 0x5642a980050a72 0x22654787088097 0x10bc09e85870c5a 0x152c38582a904be)))) (q (q (q (w 0x5e00b804b8096 0x1404981d70769 0x57c12f80170d9a 0x160ac825f0482) (w 0x16002825f0079 0x1bfc38884b30e05 0x140ac40178e12 0x42002c16f0096)) (q (w 0x460058145087e 0x9dc37f87b10325 0x29ac07c811108ba 0x54c0058047016a) (w 0x5143b885dd087e 0x1c2c5358016807b 0x4f4008803d008e 0x140a38145000a))) (q (q (w 0x3b409980e88023 0x2c40cc802515ca 0x5b40c483fd0806 0xe4156825b0016) (w 0x5e0028011007e 0x32401cc08d0e05 0x3ec37086cd00ba 0x8f40b986b9030e)) (q (w 0x1f2c2b7403d81f2 0xa6c37086cd0ed2 0x154c20e803d01e6 0x67444288d50e02) (w 0xfc156804704b6 0x114c1c38042807b 0x96c07c8173030e 0xa6401f82ad008e))))))))) (q (q (q (q (q (q (q (q (w 0x2c0028011002e 0x12c0cc83fc8097 0x2c00b803d004a 0x4c002c011000a) (w 0xa1c15680f88027 0xf602b8154802f 0x160028011002e 0x141fe81990049)) (q (w 0x16008800b0026 0x1c2c37f80350e21 0x140e540138e12 0x226c14140058022) (w 0x464918271059e 0x1ae4382860310a5 0x1b34234857b0e22 0xcfc1c787d6806b))) (q (q (w 0x1c3c025c7110e0a 0x10fc23580f9046a 0x15e1208153028a 0x203c37483ef0fad) (w 0x24e37886f30d6e 0x28b202bc0570e01 0x51421f8057030a 0x3e411481590aa2)) (q (w 0x51421f800b08d6 0x3e405a8153000a 0x54c002800b08d6 0x1b6a02bc145087e) (w 0x904049804b0afe 0x10fc23580f9024a 0x15443808153028a 0x2c5358549068e)))) (q (q (q (w 0x15e0a28057000a 0x90402b81250f69 0x152423580f902b2 0x2c0028145087e) (w 0xe409a405782a6 0x1bfa01cc6cd0d72 0x1b34384870304f2 0x11ac05a80f88163)) (q (w 0x54c0058005087e 0x1c0202bc14500ae 0x154422983870096 0x3e416d8019084a) (w 0xab4023803f0482 0x5c387825f04b6 0x15c00580050ab2 0x154401a80928033))) (q (q (w 0x3e4008819f0e02 0x554156870f0482 0x10fc2ac80170142 0x3e40cf87b48023) (w 0x5c0aa82ad0482 0x1c12008c0110ab2 0x1a2c38186ff0ffa 0x1c4200bc7090e22)) (q (w 0x4400240358162 0x4600c80570016 0xd2449183611251 0x15e09880ec8033) (w 0x1b9c37483dd0c11 0x24a419686590de6 0x133c139849f0fe2 0xfc413b82fb067a))))) (q (q (q (q (w 0x154402b84730336 0x1c041208145105a 0x1c3c04085490032 0x4416481470d9a) (w 0x90c00cc0050016 0x24a202bc011028a 0xe5a040c1d90692 0x159c10c84cf0066)) (q (w 0x24a43f88273108a 0x11cc0cd80250692 0x2c2a4808101f2 0x440ac8153000a) (w 0x159c2674025828a 0xa4413782af0067 0x444239819b07e2 0x9401c812501f2))) (q (q (w 0x2c2a4815900ae 0x640a98145000a 0x440e58011028e 0x1b741f28078800b) (w 0x25437440118da2 0x140402e84270d6e 0x89c00240198e02 0x9641680ec800b)) (q (w 0xe6381863d03ed 0xe601c80ff0bf9 0x1600580410009 0x3e411a854f0049) (w 0x140a2843f0952 0x1ba2012c1530016 0x1064234869b0b3a 0x1b4a02bc7710ad6)))) (q (q (q (w 0x9d416a80570d7a 0x14005845f08ea 0x149a02bc2e30c72 0xd0c38080571226) (w 0x153c1148a6b03ae 0x76411a86b9034e 0x12a407c80b502b2 0x54c0058005087e)) (q (w 0x1ce202bc145004a 0x115c51f8389011a 0x4f405980eb0746 0x23451f4079828a) (w 0x3ac03c80190746 0x9402b863d0166 0x4f42a782350d72 0x12a407c80b50452))) (q (q (w 0x2c0028145087e 0x15e057802582a6 0x4638080190021 0x18f400889d100f1) (w 0x151c02b80a30d72 0x942a7814b010e 0x10a008c0050016 0x5bc01f80470cba)) (q (w 0x55200cc0110016 0x15e07c8025833e 0x2ea03cc28f0d1a 0x149c1c4848f0bce) (w 0x6ec26082730f16 0x1a3423b827705fa 0x153c416823d0466 0x2062a3825b05b6)))))) (q (q (q (q (q (w 0x10fc2be823d02a9 0x1403c87010102 0x1e600c80110016 0x17da040c0b908d1) (w 0x2043738333011a 0x1c0407d86cd0103 0x289431e88d5030e 0x1ae40ce8047007e)) (q (w 0x151c12f825b0a9e 0x64008800b000a 0xa3c1b3407980f2 0x10c21f800b1246) (w 0x1e600882ad00f2 0x23616d82dd01f1 0x23421f857d00ad 0x1e400c80110016))) (q (q (w 0x1c0404080e480af 0x61c07d88bb070e 0x153c35c8a250c7a 0x96c0ce8047007e) (w 0x142a3829904be 0x15c03c80190022 0x21040d586c2807f 0x156c10280cb12e2)) (q (w 0x199c3b8856b0482 0x151c072863d05c6 0x4402b8155000a 0x6600c8079007e) (w 0xab400c854f0009 0x153c01c40118022 0x144e887010a8e 0x2bc05180870016)))) (q (q (q (w 0xbbc07240198022 0x6405785470a9e 0x10a008c0050022 0x2c002868d051e) (w 0x664018813a8033 0x151c1a488c9002e 0x1423b81110a9e 0x6412180430016)) (q (w 0x3e400881eb028e 0x440e5800b02a6 0x2243854017844e 0x7ac00cc5870c5a) (w 0x2c2a382ad027a 0x1400b81db085e 0x5c11280450022 0x142a68011000a))) (q (q (w 0x1fe2002c00b0082 0x2c0a9812b057e 0x235c1464011800a 0x54c09582c90022) (w 0x1403f87010016 0xaac14385528023 0x1e7c09b401780fe 0x97c12080470852)) (q (w 0x94143870f03a2 0x4400b807f0556 0xa1c01e800b000a 0x14008807f0556) (w 0x4600881cb0016 0x124400bc42f0031 0x6c415681d9027a 0x4ac0f580850366))))) (q (q (q (q (w 0x2c00880f501ee 0x2a40024011800a 0x139a008c011004b 0x20443b883a30bba) (w 0x11c15a801b08b2 0x97c16d86c10a9e 0x54c443854703a2 0x7ea00dc07f0556)) (q (w 0x221c00d854f0142 0x54c01280110a8e 0x2c002807f0556 0x1b840f681e88037) (w 0x10bc09e80188063 0x442a380f90952 0x54c005801b03d6 0x6400b81da8033))) (q (q (w 0x7ac0088547027a 0x6c0e5800b0036 0x12a008c0050152 0x74416d85510482) (w 0xaac0a982870e02 0x67c09b401780fe 0x28414381550482 0x54c3878887002e)) (q (w 0x942a6807f0556 0x5e00880050016 0x9bc157803305cd 0x66c1f888870522) (w 0x54c07c811108e6 0x15242a6811900fe 0x44002800b002e 0x2c05481ca8017)))) (q (q (q (w 0x292005c017000a 0x6c409286b90aa2 0x2c03f870101ea 0x1400b85490a9a) (w 0x1600280a90022 0x1c04221858f0d99 0xa9c00480ca8017 0x120438386e10023)) (q (w 0x5e3b8856b0d9a 0xb4c3844019800a 0x6e383870f0dc2 0x6438585870c3a) (w 0xb92012c547000a 0x15840c181a10bca 0x16402e81c710ba 0x118c2328149054e))) (q (q (w 0x201408286a90caa 0x1c1c38887090b5e 0x18fc37085870c3a 0x5c36685e910c6) (w 0x5e00280250e16 0x15ac00840258a92 0x7f40f140118ee2 0x40407840338342)) (q (w 0x5240a084310abe 0xa9c132801100b2 0x41401985870c3a 0xcd201cc5370b5a) (w 0x187c31185e113f2 0xb141a682a108da 0x77c0f0850b0a26 0x13b4171865701fa))))))) (q (q (q (q (q (q (w 0x49c289403d80b2 0x5fc0c0885d03fe 0x1c3a019c03d0066 0x1b3400287070072) (w 0x14bc1708b428073 0xfe14b81c10cd2 0xfc08380070ca9 0x15ac15380cb10ca)) (q (w 0x192426c86670ee2 0x161c30e80bf0a6e 0x202437682e30cae 0xbc437983590de2) (w 0x192401c86eb0d92 0x9400280190a6e 0x49c0a08108800f 0x197a00cc80104ca))) (q (q (w 0x15340034025865a 0x294c0a84007802e 0x44383400f801e 0x52407e88aa8023) (w 0x15140bf82a70282 0x74200bc5870fde 0xfe400240398fa6 0x68424382e4807f)) (q (w 0x1c1442e87a1003e 0x1a8c38580e7031e 0x1dc42ee82e30c06 0x17402885370c92) (w 0x178c55e85850196 0x1447181490002 0x5fc37f82a700b2 0x1447188030302)))) (q (q (q (w 0x136c49e85148003 0x5c2a3870f09e2 0x1c0402682e30cae 0xa9c29b864900ba) (w 0xf5c1e98702802f 0x1e84481801f056a 0x5c55e80e70e0a 0x180c37f86a30e16)) (q (w 0x1443b885dd05c6 0x16140658087000a 0x40f081df11c6 0x174380803f054e) (w 0x1524384843f054e 0x637086cd000e 0x157200bc8b505bd 0x63c0c68af30342))) (q (q (w 0x13741988304803f 0x5fc16181e10996 0x165c219801f0a8a 0x27e457385610c26) (w 0x1a8c00b8703022e 0x13402c8649010e 0x2b8431c88030b0a 0x238c15385370582)) (q (w 0x1204220800505c6 0x152438586ff0d9a 0xebc00380010e1e 0x8a00bc5470d9a) (w 0x1b1c3bc89c50646 0xa3c000831f000a 0xebc00b80071246 0x106c00240018d9a))))) (q (q (q (q (w 0x600086e0802f 0xa9c02880370d45 0x25c35c401f875e 0x1c2c38181fb049e) (w 0x177402e87010dfe 0x238c3b882a70b0a 0x244382401f803e 0x9bc16587f31366)) (q (w 0x1bfc38586a305be 0x14406580870e22 0x238c1538585009a 0x8e0038001075e) (w 0x184c1c084330049 0x7ec27689f90756 0x1c4438786a30e06 0x17402c80cb0e02))) (q (q (w 0xa9c2c2804d00a2 0x1204220802311c6 0x1b340038001003e 0x6040b1800e803f) (w 0xf4401800f82fe 0x1ebc471805d00b2 0x1438787110582 0x153426184810882)) (q (w 0x1b340038001003e 0xdec185842c803f 0x1a8c1d8838504ee 0x15ac23487010e16) (w 0xa9c02680510ee2 0x2dc3db40238dfe 0x1a8c46c815f1292 0x1c4438787090e16)))) (q (q (q (w 0x14417186670c72 0x1dc42b580cb054e 0x401186ff000a 0x13b40194023803e) (w 0x195c2d8870f0e12 0x164471880305c6 0xce1c485ca804b 0x130c22080250e21)) (q (w 0xa9c00280cb0a9a 0x8c3b8856b08d2 0x1b3400f8001000e 0x13740f0800e8003) (w 0xfc46a842f065a 0x17402c80cb0e02 0x15ac4018649009a 0x1dc44718537054e))) (q (q (w 0x1d4210400f800a 0xf741c5876f0786 0x3e240800e803f 0x3c21f803f075d) (w 0x1c3a000c0070002 0x1e38187050c6e 0x1c12007c333003d 0x1c0402e870f0562)) (q (w 0x1b8400086cc803f 0xdec02689668003 0x8e185841b0b7e 0x1c2c38282470dfd) (w 0x18c40f240258e02 0x1c0400286ff0836 0x44c09f80f8807b 0x7d40fc816f034e)))))) (q (q (q (q (q (w 0x1340438179007f 0x400287af0582 0x8c38240418d9a 0x10e002870b0dfe) (w 0x1dc0f740458a96 0x13b40f2877f1096 0x1c4437f870f0f5e 0xb8c32b87070e16)) (q (w 0x14021854f008a 0x10e01280418082 0x1b3402180410079 0x1c140118024807b) (w 0x9638580050dfe 0x152c01240418a9e 0x252405b85208087 0x199c021871102be))) (q (q (w 0x1c3c16081e505c6 0xf400286ff0e12 0x1b343858041004a 0x197201ec54d004b) (w 0xfc0ce8557065a 0xe3c22d81b68083 0x1c0c20680410e02 0x195c324804d010e)) (q (w 0x106c160835b0fb6 0x13b43b882e30a6e 0x1104382870f0e22 0x142a484c30902) (w 0xaec1ee80328083 0x9f4388870311da 0xce384841b009a 0xcc380827d0069)))) (q (q (q (w 0x152401e80410e0a 0x15440028001004a 0x2019c6ff004a 0x1b34019802516a6) (w 0x1a8c10881a2804b 0x314019c70100a6 0x1c142a382a7009a 0x13400740358a9e)) (q (w 0xa7411f82450e02 0x24d438188ed09be 0x143828035087a 0x153c2a6848105da) (w 0x1c443b887db0bf6 0x3e00080250a8e 0xcc31580c50e09 0x952019c2a7009a))) (q (q (w 0xd60028179015e 0x4e40ce83c10e05 0x32c026808707ea 0x199c3b8856b054e) (w 0x18fc29b864905c6 0x434402803d8bd2 0x18fc002870b0066 0x153438487110bd2)) (q (w 0x151c0008025001e 0x10bc0ce8a34801f 0xce34c803f11aa 0x33c44686330aa5) (w 0x482020c005059a 0x17fa021c7710fb6 0x1c4438185b713f2 0x104021854b0e1e))))) (q (q (q (q (w 0x21c019870100b6 0x15ac324804d0196 0x3c3b88537054e 0x9400084810882) (w 0x1060bc82548067 0x93c4414043800a 0x32c0438042808b 0x401987710ad6)) (q (w 0x223429487cc8067 0x12023c3bb126a 0xa04022404b847e 0x1c0438187050666) (w 0x12c3b885ef0e1e 0x11621e809d008e 0x152c388803d0205 0x1c2438588050e0a))) (q (q (w 0x1404e85e90c7e 0x940078033008a 0x6a42d940338002 0x1c44382835b0e06) (w 0x1f6c24084c30e1e 0xf62a885490ee2 0x117c387883d0e21 0x152449189a70712)) (q (w 0xb8c32b803d087e 0x24fc1408882808b 0xd420887030666 0xbb438787110e02) (w 0x17bc01e85490882 0x402287710bf6 0x960128033001e 0x9401985510ca5)))) (q (q (q (w 0x7d2000c001001e 0x2bc3ca8209050a 0x3e0bc81f3027e 0x1b32003c0070e21) (w 0x22c38240018002 0x4f42a240258dfe 0x94385403382aa 0x1c441848704804b)) (q (w 0x1c2c02f86b90dfe 0xd62a38001000a 0x1c241eb888d0e05 0x1a2c0478543131e) (w 0xb8c31c87710fb6 0x1a8c1248492807b 0xf406b80db067e 0x1438587110e0a))) (q (q (w 0xf600080350a8e 0xd4c001800d0c85 0x1f0c017802d0546 0x1a4c40f831d0a86) (w 0x1f6c40180c71486 0x238c17185450ae6 0x1c2c00e8abd0ee2 0x401e8035000a)) (q (w 0x8fc01f80148007 0x36002807102f2 0x1c12007c00f0085 0x1c0438587110156) (w 0x3c00687710fb6 0xc01a80010a8e 0x16fa001c0010152 0x1c14012870f1402)))))))) (q (q (q (q (q (w 0xba2006c6ff0e16 0x36c01340158006 0x1c04036866a804b 0x56000870b002a) (w 0xb6000806d13d9 0x6e21f83f90035 0x1a2c01980cd0a85 0x1f6c2a9801d157a)) (q (w 0x4002802d0ee2 0x1c1438580150006 0x1a8c06d8646802b 0x43b883210fb6) (w 0x54380838f0dc2 0x2a438280030e1e 0x3c20840158002 0x11041c782e90b7e))) (q (q (w 0x194c382870f0e02 0xc000807b0e16 0xe00080a9002a 0x18f4152400f8a9a) (w 0x1dc43ed869701ae 0x1c141b18549002b 0x101c1af881c805b 0x152400a828312c6)) (q (w 0x540da8814802b 0x35c016843d00da 0x563828025004e 0x1a9c38081ed0e3d) (w 0x940078003002a 0x772016c0050002 0x1a9c380802d0a92 0x940078003002a)))) (q (q (q (w 0x1aaa016c0050002 0xb43a186e90642 0x3c01280150e02 0x560018001000a) (w 0x94a012c5490005 0x1ac02f81cd0a92 0x400281790496 0x188200ac0150006)) (q (w 0x15341db80f5034e 0x1524203825d04de 0xec36080bd01de 0x88c00e83470686) (w 0x22143ca82cd111a 0x1c0c1ad8710805b 0x130c2a687050e1e 0xc00a802d0902))) (q (q (w 0x2016c0250002 0x1b4510402f803a 0xce0028001036a 0x23b427a82a10031) (w 0x1c2440285af0e22 0x186c38286e10e0e 0xfe428685370c92 0x62c3314019887e)) (q (w 0x200427a82d7072a 0x23b434581bd0746 0x1c2440285af0e22 0x1b8438787030e0e) (w 0x14dc324861b0e0a 0x6401ac5e90c7e 0xfe42a4802f0066 0x542618001000a))))) (q (q (q (q (w 0x66016843f0006 0x153408583f70009 0x6d40ce887705fa 0x10fc001800504aa) (w 0x400a8025005a 0xd41768444805f 0x9400e802f001e 0x400280190e02)) (q (w 0x2007c02d002a 0x23a4329401580d6 0x5bc09f80f9042e 0x541258179039a) (w 0x1402080030a9a 0xe00080a9001e 0xa007c2cd059d 0xa00ac00101be))) (q (q (w 0x5401340198a96 0xc843874015800a 0xe425a8a22803b 0x960b781d10932) (w 0x9409e80730a89 0x10f406f80050032 0x960008003063e 0x21d2013c1ed0131)) (q (w 0xb60018001059a 0x1dc42f7854f004d 0x943808003005a 0x400180d9002a) (w 0x152455e8544802b 0x1ac09e81cd04a6 0x5e4125816f01b2 0x400280df002a)))) (w 0x153c00140158006 0x37c55e8012804b 0xc00a80190aa2 0x9c0050002)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1294451),(1,1835123),(2,46),(3,1135043460573380695),(4,32040334496790677406572567),(5,8486466157488563798098),(6,106394622792134997814395039),(7,129207314866383),(8,1035886192102858783),(9,113260033671283),(10,129202952274035),(11,5301854230),(13,7261716727096877040142153895780399),(14,1116955935345401881),(15,9150593987287353581599),(16,8522940745993075220505),(17,7932608911784615993375),(18,2039923),(20,911196412764967734312945967151),(21,129207314800754),(24,11437801064400826023974),(27,136903896260761),(36,118208171556978),(39,8080367521303252688919),(42,100615649935474),(52,126456119107681),(55,69823546725036846612226079),(61,14429905055),(62,7464798281412636652810498506235983),(65,15772377202),(77,1139547060200652887),(79,14362787871),(83,14698127515),(84,1302683),(86,14698143899),(96,12987642871352097210455),(97,4237642504136547623886238370229647202535022673),(101,19193389082),(104,8080637741132004384799),(105,10671562768),(112,981868841137872989),(113,37783396497502135961526363),(138,1058472921126355058),(141,871582331471207808437796446296),(142,8855085730906832756774),(148,7932662954980949614618),(150,12281856078),(163,1466482),(166,846825948758482372526382702647),(174,120410952949874),(180,307045703955184264552217583654),(189,37783138184530061326737487),(200,37783101309056312618115089),(202,9298239996920843198561),(203,132506588020919),(210,128656753483935),(214,103669853607938883508887577),(215,100616455241842),(218,15705202735),(219,1585333595798208599),(220,12282388594),(223,12322934006825852985361),(246,100065759387671),(257,1135039062124118113),(262,1017933926738837618),(270,1121523315238363289),(272,13024374211761324810271),(280,1135031363327942770),(283,129207314604146),(284,15168397426),(294,2535598341431173753980246311804957),(298,128654807089199),(299,128653196148783),(308,34155733468823774910734358),(324,1058472370699362418),(325,15168364658),(330,157233317142550),(339,253974),(340,16644849778),(347,311),(355,8523382168583600185458),(364,6510207053),(369,413),(393,59485265268544525803150469104295788561),(415,138548934877277),(418,120410953375858),(420,14430134386),(430,124259109585010),(440,120407194484829),(465,6510313552),(467,563012082338078737),(471,14361747487),(476,6510280784),(478,1139534415481421978),(492,36574212297355938035589142),(507,1040455772025569327),(508,8523413693780991590447),(525,43433863667734),(528,193520556802128),(540,129208120270962),(585,6510313560),(611,1080977168387547161),(614,34155954825249060334985233),(616,1058472920119394418),(617,8080619722335448588319),(618,1396198901304148006),(623,68725987041360),(628,68725986951197),(639,93696215596118192817561625),(641,118761685926041),(652,68725987041368),(654,53332220174353),(657,5973401625),(667,420),(692,3481969),(693,3514655),(695,136351656902713),(701,3383583),(705,1121496924475826326),(712,986406526565662834),(728,3547447),(743,87418825547862),(750,3514703),(758,12214525983),(761,481935743771099215),(781,3449191),(795,563016480385097815),(797,19194404895),(798,1135030266030686301),(803,1585399025263312984),(831,563013732679901276),(855,68725987016733),(911,8080367511959618904086),(918,544997684231667760),(919,14161477815),(946,1843312),(950,945838393240854617),(952,428),(956,119311441690777),(961,563012083009683516),(968,990912328974418034),(983,113260301246486),(1005,3514721),(1011,986407080079573106),(1027,287),(1031,9150593984536427307062),(1040,1040449725315407986),(1044,986406526230118514),(1049,1035946125620879474),(1075,7139707791294703840158286361124887),(1112,131955220553809),(1125,1121520016703504534),(1137,432),(1142,138553095626840),(1164,1058466873409683661),(1169,127008090284239),(1219,1085496717980852429),(1289,1040448076048335047),(1374,131951059410991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1d9200cc1b51195 0x14dc30d80190036 0x4c00a800500da 0x1a8a00cc0010006) (w 0x1c0401286e1003a 0x5400981a50032 0xc00080dd0002 0x1a2c266870a8007)) (q (w 0x1c0437086ff0e0e 0x405480028027 0x421c82a88003 0x13404380548007) (w 0x400282950196 0xa9a00cc807002b 0x6b40a6401b80a2 0x1cba00ec6a30e0e))) (q (q (w 0x6e421c84d10462 0x6436640258002 0x1b340288016804f 0x9c35186ff0dc2) (w 0xb61eb8790802f 0x22c410180ad0746 0x1352017c0010a8e 0x2b41068829033a)) (q (w 0xd62a6802e8067 0x1a8c38284c70e1d 0x124c056802c8073 0x1524016c00111da) (w 0xd4387839b0072 0xd638286a3002e 0x1a8c38283910771 0xe42a688b08073)))) (q (q (q (w 0xe638280350e02 0xe438780210039 0x1c1401a87010722 0xd637086a3000a) (w 0x1c4417186390051 0xf62a780348077 0x41423080df0239 0x140ae81150e0e)) (q (w 0x45201fc70b0002 0xfc380801d0106 0x1bfc00b8001000a 0xf438780350dc2) (w 0xef200ec0350aa2 0x6fa01fc0ad068a 0xfc38187710bba 0x1c2400080df0d16))) (q (q (w 0x1c2c38480050076 0x7b41c983d88077 0x5c000803b0e02 0xd437086a30dfe) (w 0x7401e870f0ade 0x15200ec0350aa2 0xd600080ad00d6 0x1a2c06b809b0181)) (q (w 0x1c043b8851d0fb6 0xe4387839b00f6 0x1a8c37f80170e0a 0x3ec08e4039803a) (w 0x118403581af01be 0x1c2c01a81150e0e 0x437f80050aa2 0xe201ac54f0e1e))))) (q (q (q (q (w 0xa4388403b8a96 0x18e438486ff0076 0x5c01c803505c6 0xe42a88005003a) (w 0x76056871e802f 0x1b34351801b0dc1 0x400b82ed025a 0x2600481288037)) (q (w 0x8638083930041 0x51c1fb835d1425 0x4176812d000a 0x7b400e88ec8053) (w 0x4b435185230e0a 0x1c042a7854705da 0x400b801b1042 0x840008820803b))) (q (q (w 0x1b8400e86a30e1e 0x5c176812d0036 0x4041401d8002 0xd638281950043) (w 0x5c2a3854d0a9e 0x67401840398036 0x2b401982550e02 0x4b4370801b000a)) (q (w 0xc6000801705da 0xce2a781950e09 0x23b41ee80c309bd 0xb8c33386390002) (w 0x1c4438484a10e06 0xce2a380328077 0xcc08282b70061 0xbb409686e10e0e)))) (q (q (q (w 0x7401c843b000a 0x400b801b0a9a 0x1c0405480488063 0x1c3c47185b109fe) (w 0x4176812d0dc2 0x6c3518707000a 0x5e00b801d0062 0x134a00dc2d910cd)) (q (w 0x2e37f800b065a 0x1f9a00ec037002d 0xc6000801700c6 0x27a005c00b0e09) (w 0x8e200ec6cd003a 0x2462019c0010872 0xd14018877907fe 0x1c2a018c0170002))) (q (q (w 0xcc01886cd0016 0x27a005c01d0aa6 0x2e366800b001e 0x3e00b80011065) (w 0x1bac407817b0de5 0x1c041d786e90dc6 0xcc2a48001001e 0xac366800b0a9a)) (q (w 0x2e00082370002 0x3e00084390515 0x1c0200ec6cd013e 0x1c1410185ed0512) (w 0x742a3800b0002 0x8c002401d8d9a 0x1741c782688057 0x1437f802b0e02)))))) (q (q (q (q (q (w 0x27a015c6e10d9a 0x1c2c387802b07f2 0x1b3400e80050e0a 0x5a2015c0010872) (w 0x1c143878707020a 0x1424080010dc2 0x76294801d0056 0x17b43808009054d)) (q (w 0x1c1438387030e22 0x1b34004c0050dc2 0x1204015870b003a 0x1f4383401d8016) (w 0x409687050e1e 0x15ec30185810ad2 0x1a43a04015802a 0x54366402b8eaa))) (q (q (w 0x14a42a380030056 0x160a00ac01d0902 0x40dc801700c2 0x5600e80150aa6) (w 0x44370401d8a92 0xae2a680148023 0x1c5439186370e41 0x1c0402e841b0e2e)) (q (w 0x740058005001e 0xa2007c6e10056 0x421c800f130e 0x1204004400f802a) (w 0x1b34007801d0016 0x152401281968013 0x12004c009002a 0x8408a84810022)))) (q (q (q (w 0x140a004c0090002 0x2e00080170692 0x2601380090d99 0xa7418883550499) (w 0x1abc274867f0f06 0x1c2c2a38711067e 0x24384850d0002 0xa9a007c54d0d72)) (q (w 0x1c1400780a7009e 0x1082007c6e10002 0x87445886ff0442 0xf7404f80170762) (w 0x3c38287030e22 0x1c1a008c54d0a8e 0x151c382870b0076 0x2400780110a1a))) (q (q (w 0x1bfa007c6cd0a9a 0x4002806f0046 0x1c14387870b01a2 0x124c07086468023) (w 0x8c37f89230712 0x180c3858705002e 0x441d7800505c6 0x1eba008c6e1001e)) (q (w 0xb8c30186ff0036 0x462a48010802b 0x43d7863b009d 0x6e00287710ad6) (w 0x6c49182c70ef1 0x3c00f80170002 0x54381401b8dc2 0x3c00287050e1e))))) (q (q (q (q (w 0x23b438240158036 0x544918389003b 0x1c0200ac0110036 0x6c0078015000e) (w 0xa2a007c6e10022 0x3c004843b0002 0x6436686e1075e 0xeac00540098d9a)) (q (w 0x1b34004809f002e 0x1642004c6cd0032 0x2e00b800100ce 0x1c2c38883a70d15) (w 0x36c06a86b90e0a 0x3e00480170a8e 0x1c44381819101a5 0x1438287090e16))) (q (q (w 0x6da008c009002e 0x180c382870f06e2 0x4005870105c6 0x3200ac00f0012) (w 0x180c00480011042 0x6da006c00f05c6 0x34380838f0236 0x1c1438782e30c06)) (q (w 0x3600a800f0012 0x3e00480db002d 0x248c19685f30dfd 0x18f438183890eda) (w 0x19c06a800b005a 0x1c3c3828549002e 0x242a680030e12 0x1c0406a80c08007)))) (q (q (q (w 0x5c17186030006 0x34004854d0a92 0x1405682568007 0xc74396400b8002) (w 0x1c1c387870b0d16 0x151c0078abd0e0a 0x4a006c003000a 0x143828035005e)) (q (w 0xc006800f0012 0x42009c00d0aa6 0x4c0058013001a 0x462a4800d8012) (w 0x143c1aa861b0625 0x38c29b851909be 0x1c3c3888703020a 0x1c14383868b0042))) (q (q (w 0x3c26180050dc2 0x42a684810022 0x173a001c003001a 0x2c008801d000e) (w 0x24006854d0006 0x2400b80dd0002 0x19405480548007 0x5c00080090006)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h71 h73 h80 h95 h96 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := (R u71 Z300 71)
  have u9 := (R u73 Z406 73)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z1404,Z2364,Z3756⟩,⟨Z607,Z1766,Z2700,Z3895⟩,⟨Z926,Z2011,Z2997,(R (R Z4068 u32 32) u96 96)⟩,⟨(R (R Z1155 u7 7) u55 55),(R (R Z2219 u111 111) u123 123),Z3464,(R (R Z1155 u7 7) u55 55)⟩⟩,⟨⟨(R u71 Z346 71),Z1453,(R (R Z2459 u16 16) u64 64),Z3794⟩,⟨Z648,(R u34 Z1813 34),Z2755,Z3924⟩,⟨(R u18 Z972 18),Z2040,(R u128 Z3115 128),Z4112⟩,⟨Z1239,Z2250,Z3542,Z1239⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1500,Z2594,Z3831⟩,⟨Z724,Z1872,(R Z2805 u114 114),Z3952⟩,⟨Z1027,Z2096,Z3223,Z4137⟩,⟨(R u18 Z1293 18),Z2294,Z3632,(R u18 Z1293 18)⟩⟩,⟨⟨(R u73 Z541 73),(R u63 Z1568 63),Z2652,Z3864⟩,⟨(R u80 Z814 80),(R u34 Z1922 34),Z2947,(R (R Z4035 u32 32) u96 96)⟩,⟨Z1076,(R u98 Z2157 98),Z3327,Z1076⟩,⟨Z1355,Z2335,Z3697,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1423,(R u63 Z2385 63),Z3762⟩,⟨Z620,Z1777,(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨Z937,Z2017,(R Z3016 u114 114),(R (R Z4074 u32 32) u96 96)⟩,⟨Z1182,Z2223,Z3489,Z1182⟩⟩,⟨⟨Z353,(R Z1469 u61 61),(R u128 (R u80 Z2477 80) 128),Z3803⟩,⟨(R u73 Z656 73),(R u98 Z1828 98),Z2767,Z3930⟩,⟨(R u18 Z985 18),Z2044,Z3177,Z4119⟩,⟨Z1262,Z2255,Z3561,Z1262⟩⟩,⟨⟨(R u73 Z455 73),Z1509,(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨(R Z747 u16 16),Z1881,(R (R Z2881 u55 55) u64 64),Z3964⟩,⟨Z1039,(R u73 Z2106 73),(R u128 (R u127 Z3292 127) 128),Z4154⟩,⟨(R u18 Z1306 18),(R Z2302 u61 61),Z3641,(R u18 Z1306 18)⟩⟩,⟨⟨Z548,(R u63 Z1573 63),Z2656,Z3874⟩,⟨(R (R u80 Z824 80) u96 96),(R u98 Z1942 98),(R (R Z2964 u123 123) u125 125),Z4041⟩,⟨(R u18 Z1089 18),Z2166,Z3335,(R u18 Z1089 18)⟩,⟨(R Z1367 u59 59),Z2342,Z3718,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1430,(R u63 Z2394 63),Z3771⟩,⟨Z628,(R (R Z1794 u67 67) u97 97),Z2733,Z3909⟩,⟨Z950,Z2025,(R (R Z3092 u59 59) u64 64),(R (R Z4078 u32 32) u96 96)⟩,⟨Z1192,Z2230,Z3500,Z1192⟩⟩,⟨⟨(R u80 (R u71 Z384 71) 80),Z1478,Z2499,Z3809⟩,⟨Z671,(R u98 Z1839 98),Z2781,Z3938⟩,⟨(R u82 Z1000 82),Z2070,(R (R Z3200 u61 61) u64 64),Z4124⟩,⟨Z1268,Z2259,Z3579,Z1268⟩⟩,⟨⟨Z518,Z1532,Z2623,Z3847⟩,⟨(R u80 (R u71 Z752 71) 80),(R (R Z1901 u69 69) u97 97),Z2912,Z3971⟩,⟨(R Z1048 u17 17),(R u34 Z2125 34),(R u128 (R u127 Z3298 127) 128),Z4160⟩,⟨(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3661,(R u82 Z1325 82)⟩⟩,⟨⟨Z557,(R u98 Z1736 98),Z2679,Z3879⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1979 u55 55),Z2969,Z4048⟩,⟨(R u82 Z1109 82),Z2179,Z3393,(R u82 Z1109 82)⟩,⟨(R Z1388 u95 95),Z2354,Z3724,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z1443 u96 96),(R u63 Z2401 63),Z3786⟩,⟨(R Z639 u9 9),(R u34 Z1800 34),(R (R Z2748 u119 119) u125 125),Z3916⟩,⟨(R (R Z966 u67 67) u81 81),Z2029,(R u128 Z3109 128),Z4108⟩,⟨Z1214,Z2240,Z3525,Z1214⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1496 u95 95) u125 125),Z2525,Z3826⟩,⟨(R u80 Z700 80),Z1860,Z2788,(R (R Z3946 u32 32) u96 96)⟩,⟨(R u82 Z1011 82),(R (R Z2089 u9 9) u33 33),(R u128 Z3216 128),Z4131⟩,⟨(R u73 Z1277 73),Z2275,Z3595,(R u73 Z1277 73)⟩⟩,⟨⟨Z529,Z1536,(R Z2643 u119 119),Z3859⟩,⟨(R u80 Z807 80),(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61),Z3977⟩,⟨Z1064,(R u98 Z2145 98),Z3319,Z4166⟩,⟨(R u82 Z1332 82),Z2330,Z3683,(R u82 Z1332 82)⟩⟩,⟨⟨(R Z588 u16 16),Z1751,Z2683,Z3883⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u71 Z1988 71),(R Z2989 u50 50),Z4056⟩,⟨Z1129,(R Z2196 u59 59),Z3445,Z1129⟩,⟨(R (R Z1393 u95 95) u123 123),Z2359,Z3738,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1410,Z2365,Z3758⟩,⟨(R u80 Z610 80),(R Z1768 u33 33),Z2706,Z3896⟩,⟨Z934,Z2013,Z2998,(R (R Z4069 u32 32) u96 96)⟩,⟨(R u71 Z1161 71),(R Z2220 u123 123),Z3465,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 (R (R Z347 u67 67) u69 69) 71),Z1455,(R (R Z2460 u16 16) u64 64),Z3799⟩,⟨(R u73 Z650 73),(R u34 Z1814 34),Z2756,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u18 Z974 18),Z2041,(R u128 Z3116 128),Z4113⟩,⟨Z1242,Z2252,Z3543,Z1242⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1506,Z2597,Z3832⟩,⟨Z736,(R Z1874 u33 33),Z2859,Z3957⟩,⟨Z1032,(R u73 Z2097 73),(R u63 Z3246 63),Z4139⟩,⟨(R u18 Z1297 18),(R Z2297 u61 61),Z3633,(R u18 Z1297 18)⟩⟩,⟨⟨(R u73 Z542 73),(R u63 Z1569 63),Z2653,Z3866⟩,⟨(R u80 Z816 80),(R u98 Z1936 98),(R (R Z2959 u123 123) u125 125),Z4038⟩,⟨(R u18 Z1077 18),(R u98 Z2158 98),Z3328,(R u18 Z1077 18)⟩,⟨(R Z1363 u59 59),Z2337,Z3703,(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1424,(R u63 Z2388 63),Z3763⟩,⟨Z621,Z1778,(R (R Z2722 u55 55) u61 61),(R (R Z3903 u32 32) u96 96)⟩,⟨(R Z940 u17 17),Z2019,(R Z3017 u114 114),(R (R Z4075 u32 32) u96 96)⟩,⟨Z1185,Z2224,Z3493,Z1185⟩⟩,⟨⟨(R (R Z375 u7 7) u16 16),(R Z1470 u61 61),(R u128 (R u80 Z2480 80) 128),Z3805⟩,⟨(R u73 Z657 73),(R u98 Z1829 98),Z2768,Z3931⟩,⟨(R u82 Z997 82),Z2046,Z3194,Z4120⟩,⟨(R u73 Z1264 73),Z2256,Z3572,(R u73 Z1264 73)⟩⟩,⟨⟨(R Z511 u66 66),Z1510,(R (R Z2616 u55 55) u59 59),Z3839⟩,⟨(R (R Z748 u7 7) u16 16),Z1886,(R (R Z2883 u55 55) u64 64),Z3965⟩,⟨Z1043,(R u73 Z2109 73),(R u128 (R u127 Z3293 127) 128),Z4156⟩,⟨(R u82 Z1316 82),Z2307,Z3642,(R u82 Z1316 82)⟩⟩,⟨⟨(R u73 Z550 73),(R u34 Z1719 34),Z2665,Z3875⟩,⟨(R (R u80 Z826 80) u96 96),(R u98 Z1948 98),Z2965,Z4044⟩,⟨(R u18 Z1094 18),Z2170,Z3337,(R u18 Z1094 18)⟩,⟨Z1369,Z2343,Z3719,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1436,(R u63 Z2396 63),Z3773⟩,⟨Z632,(R (R Z1795 u67 67) u97 97),Z2736,Z3912⟩,⟨Z952,Z2026,(R (R Z3093 u59 59) u64 64),Z4103⟩,⟨Z1201,Z2233,Z3506,Z1201⟩⟩,⟨⟨(R u71 Z386 71),Z1490,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3813⟩,⟨Z677,(R u98 Z1841 98),Z2782,Z3939⟩,⟨(R u82 Z1007 82),Z2076,(R (R Z3201 u61 61) u64 64),Z4127⟩,⟨(R u73 Z1271 73),Z2262,Z3582,(R u73 Z1271 73)⟩⟩,⟨⟨Z519,Z1533,Z2636,Z3848⟩,⟨(R u80 (R u71 Z755 71) 80),(R (R Z1903 u69 69) u97 97),Z2922,Z3972⟩,⟨Z1051,(R u34 Z2128 34),(R u128 (R Z3316 u96 96) 128),Z4161⟩,⟨(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3670,(R u82 Z1328 82)⟩⟩,⟨⟨Z565,(R u98 Z1739 98),Z2680,Z3880⟩,⟨(R u82 Z906 82),(R (R Z1982 u7 7) u55 55),Z2971,Z4049⟩,⟨(R u82 Z1113 82),(R Z2191 u59 59),Z3397,(R u82 Z1113 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2356,Z3726,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u71 Z334 71),(R Z1445 u96 96),(R u63 Z2402 63),Z3787⟩,⟨(R Z643 u9 9),(R u34 Z1801 34),(R (R Z2750 u119 119) u125 125),Z3917⟩,⟨(R (R Z967 u67 67) u81 81),Z2030,(R u128 Z3110 128),Z4109⟩,⟨Z1215,Z2242,Z3536,Z1215⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1497 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3828⟩,⟨(R u80 Z709 80),Z1866,Z2789,Z3949⟩,⟨Z1021,Z2091,(R u128 Z3218 128),Z4132⟩,⟨(R u73 Z1280 73),Z2276,Z3596,(R u73 Z1280 73)⟩⟩,⟨⟨Z530,(R Z1549 u96 96),(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨(R u80 Z808 80),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61),Z3979⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2148 98),Z3321,Z4167⟩,⟨Z1341,Z2331,Z3684,Z1341⟩⟩,⟨⟨(R u80 Z597 80),Z1763,Z2692,Z3884⟩,⟨Z917,(R u71 Z1991 71),(R Z2990 u50 50),Z4061⟩,⟨(R Z1151 u55 55),Z2198,Z3460,(R Z1151 u55 55)⟩,⟨Z1394,Z2361,Z3739,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1414,Z2376,Z3759⟩,⟨Z615,(R Z1769 u33 33),Z2710,Z3897⟩,⟨Z935,Z2014,Z3001,(R (R Z4070 u32 32) u96 96)⟩,⟨(R u71 Z1167 71),(R (R Z2221 u111 111) u123 123),Z3467,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R (R Z348 u67 67) u69 69) 71),Z1458,(R (R Z2461 u16 16) u64 64),Z3800⟩,⟨(R u73 Z651 73),(R u98 Z1826 98),Z2761,Z3928⟩,⟨(R u18 Z981 18),Z2042,Z3117,Z4114⟩,⟨Z1248,Z2253,Z3559,Z1248⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1507,Z2598,Z3833⟩,⟨(R (R Z745 u7 7) u16 16),(R Z1875 u33 33),Z2872,Z3959⟩,⟨Z1037,Z2102,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4140⟩,⟨(R u18 Z1299 18),(R Z2299 u61 61),Z3635,(R u18 Z1299 18)⟩⟩,⟨⟨Z544,(R u63 Z1571 63),Z2654,Z3868⟩,⟨(R u80 Z818 80),(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125),Z4039⟩,⟨(R u18 Z1081 18),(R u98 Z2160 98),Z3331,(R u18 Z1081 18)⟩,⟨(R Z1364 u59 59),Z2339,Z3706,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z1428,(R u63 Z2390 63),Z3764⟩,⟨Z622,Z1780,(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨(R Z941 u17 17),Z2020,Z3071,(R (R Z4076 u32 32) u96 96)⟩,⟨Z1186,Z2228,Z3495,Z1186⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R Z1471 u61 61),(R u128 (R u80 Z2481 80) 128),Z3806⟩,⟨Z660,(R u98 Z1836 98),(R Z2776 u50 50),Z3934⟩,⟨(R u82 Z998 82),Z2064,(R (R Z3198 u61 61) u64 64),Z4122⟩,⟨Z1265,Z2257,Z3575,Z1265⟩⟩,⟨⟨Z512,Z1519,(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨(R (R Z749 u7 7) u16 16),Z1892,(R (R Z2884 u55 55) u64 64),(R (R Z3966 u32 32) u96 96)⟩,⟨(R Z1044 u17 17),(R u34 Z2119 34),(R u128 (R u127 Z3295 127) 128),Z4157⟩,⟨(R u82 Z1319 82),(R (R Z2323 u111 111) u125 125),Z3644,(R u82 Z1319 82)⟩⟩,⟨⟨(R u73 Z551 73),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2670 u50 50),Z3876⟩,⟨(R (R u80 Z827 80) u96 96),Z1958,Z2966,Z4045⟩,⟨(R u82 Z1103 82),Z2172,Z3339,(R u82 Z1103 82)⟩,⟨Z1370,Z2344,Z3721,Z1370⟩⟩⟩,⟨⟨⟨Z249,Z1440,(R u63 Z2398 63),Z3774⟩,⟨Z633,(R (R Z1796 u67 67) u97 97),Z2745,Z3913⟩,⟨Z961,Z2027,(R (R Z3094 u59 59) u64 64),Z4104⟩,⟨Z1211,Z2235,Z3517,Z1211⟩⟩,⟨⟨(R u80 (R u71 Z387 71) 80),(R Z1494 u95 95),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3816⟩,⟨Z680,Z1852,Z2783,Z3940⟩,⟨(R u82 Z1008 82),(R (R Z2086 u9 9) u33 33),(R u128 Z3214 128),Z4128⟩,⟨(R u73 Z1273 73),Z2267,Z3589,(R u73 Z1273 73)⟩⟩,⟨⟨Z521,Z1534,(R (R Z2641 u119 119) u123 123),Z3854⟩,⟨(R u80 Z804 80),Z1905,Z2932,Z3975⟩,⟨Z1053,(R u34 Z2131 34),Z3317,Z4163⟩,⟨(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3680,(R u82 Z1329 82)⟩⟩,⟨⟨Z573,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2681,Z3881⟩,⟨(R u82 Z907 82),(R (R Z1983 u7 7) u55 55),Z2972,(R (R Z4050 u32 32) u96 96)⟩,⟨(R u82 Z1115 82),(R Z2193 u59 59),Z3399,(R u82 Z1115 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2357,Z3733,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u71 Z335 71),(R Z1446 u96 96),Z2435,Z3789⟩,⟨(R u73 Z645 73),(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z3919⟩,⟨(R (R Z969 u67 67) u81 81),Z2031,Z3113,Z4110⟩,⟨Z1235,Z2243,Z3538,Z1235⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R Z1498 u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3829⟩,⟨(R u80 Z713 80),Z1867,Z2795,Z3950⟩,⟨Z1023,Z2093,(R u128 Z3219 128),Z4135⟩,⟨Z1288,Z2283,Z3613,Z1288⟩⟩,⟨⟨Z531,(R Z1552 u96 96),(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨(R u80 Z810 80),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61),Z3980⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2151 98),Z3323,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1344,Z2332,Z3686,Z1344⟩⟩,⟨⟨(R u80 Z603 80),Z1764,(R Z2697 u114 114),Z3885⟩,⟨Z922,(R u71 Z1997 71),Z2992,Z4063⟩,⟨(R (R Z1153 u7 7) u55 55),(R (R Z2217 u111 111) u123 123),Z3462,(R (R Z1153 u7 7) u55 55)⟩,⟨Z1398,Z2362,Z3741,Z1398⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z1415 u32 32),Z2381,Z3760⟩,⟨Z618,(R Z1770 u33 33),Z2719,Z3901⟩,⟨Z936,Z2016,Z3007,(R (R Z4073 u32 32) u96 96)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3488,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u71 (R (R Z349 u67 67) u69 69) 71),Z1464,(R u80 Z2474 80),Z3801⟩,⟨Z654,(R u98 Z1827 98),Z2762,Z3929⟩,⟨(R u18 Z983 18),Z2043,(R Z3121 u123 123),Z4115⟩,⟨(R (R Z1256 u9 9) u17 17),Z2254,Z3560,(R (R Z1256 u9 9) u17 17)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1508,Z2604,Z3835⟩,⟨(R (R Z746 u7 7) u16 16),Z1880,(R (R Z2880 u55 55) u64 64),Z3960⟩,⟨Z1038,(R u73 Z2103 73),(R u128 (R u127 Z3291 127) 128),Z4153⟩,⟨(R u18 Z1303 18),(R Z2300 u61 61),Z3639,(R u18 Z1303 18)⟩⟩,⟨⟨Z545,(R u63 Z1572 63),Z2655,Z3873⟩,⟨(R u80 Z821 80),(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125),Z4040⟩,⟨(R u18 Z1083 18),(R u98 Z2163 98),Z3333,(R u18 Z1083 18)⟩,⟨(R Z1366 u59 59),Z2341,Z3716,(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1429,(R u63 Z2392 63),Z3765⟩,⟨Z626,Z1789,(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨Z948,Z2021,Z3085,(R (R Z4077 u32 32) u96 96)⟩,⟨Z1189,Z2229,Z3496,Z1189⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R Z1473 u61 61),Z2488,Z3808⟩,⟨(R u73 Z663 73),(R u98 Z1837 98),(R Z2778 u50 50),Z3936⟩,⟨(R u82 Z999 82),Z2067,(R (R Z3199 u61 61) u64 64),Z4123⟩,⟨(R u73 Z1267 73),Z2258,Z3578,(R u73 Z1267 73)⟩⟩,⟨⟨Z517,Z1520,(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨(R u80 Z751 80),(R (R Z1900 u69 69) u97 97),(R Z2908 u119 119),Z3969⟩,⟨(R Z1046 u17 17),(R u34 Z2122 34),(R u128 (R u127 Z3296 127) 128),Z4158⟩,⟨(R u82 Z1323 82),(R Z2324 u111 111),Z3651,(R u82 Z1323 82)⟩⟩,⟨⟨(R u73 Z554 73),(R u98 Z1735 98),(R Z2673 u50 50),Z3878⟩,⟨(R (R u80 Z829 80) u96 96),Z1959,Z2968,Z4046⟩,⟨(R u82 Z1107 82),Z2174,Z3341,(R u82 Z1107 82)⟩,⟨Z1375,Z2345,Z3722,Z1375⟩⟩⟩,⟨⟨⟨Z261,(R Z1442 u96 96),(R u63 Z2399 63),Z3784⟩,⟨Z634,Z1799,(R (R Z2747 u119 119) u125 125),Z3914⟩,⟨(R (R Z964 u67 67) u81 81),Z2028,(R (R Z3096 u59 59) u64 64),Z4105⟩,⟨Z1212,Z2239,Z3524,Z1212⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z1495 u95 95) u125 125),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3823⟩,⟨Z681,Z1854,Z2787,Z3944⟩,⟨(R u82 Z1009 82),(R (R Z2088 u9 9) u33 33),(R u128 Z3215 128),Z4129⟩,⟨Z1274,Z2270,Z3591,Z1274⟩⟩,⟨⟨Z522,Z1535,(R (R Z2642 u119 119) u123 123),Z3858⟩,⟨(R u80 Z805 80),(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61),Z3976⟩,⟨Z1058,(R u34 Z2134 34),Z3318,Z4164⟩,⟨(R u82 Z1331 82),Z2329,Z3682,(R u82 Z1331 82)⟩⟩,⟨⟨Z575,Z1746,Z2682,Z3882⟩,⟨(R u82 Z910 82),(R (R Z1984 u7 7) u55 55),Z2978,Z4053⟩,⟨(R u82 Z1120 82),(R Z2195 u59 59),Z3439,(R u82 Z1120 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2358,Z3735,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u71 Z336 71),Z1447,(R (R Z2458 u16 16) u64 64),Z3793⟩,⟨Z647,(R u34 Z1811 34),Z2753,Z3923⟩,⟨(R u18 Z971 18),Z2039,(R u128 Z3114 128),Z4111⟩,⟨Z1236,Z2247,Z3540,Z1236⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1499 u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3830⟩,⟨Z722,Z1868,(R Z2804 u114 114),Z3951⟩,⟨Z1025,(R u73 Z2094 73),Z3222,Z4136⟩,⟨(R u18 Z1290 18),Z2285,Z3620,(R u18 Z1290 18)⟩⟩,⟨⟨(R u73 Z539 73),(R u63 Z1566 63),Z2647,Z3863⟩,⟨(R u80 Z812 80),(R u34 Z1917 34),Z2946,(R (R Z4019 u32 32) u96 96)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2154 98),Z3325,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1349,Z2333,Z3688,Z1349⟩⟩,⟨⟨(R u80 Z604 80),Z1765,(R Z2699 u114 114),Z3886⟩,⟨Z924,(R (R Z2005 u111 111) u119 119),Z2995,(R (R Z4067 u32 32) u96 96)⟩,⟨(R (R Z1154 u7 7) u55 55),(R Z2218 u111 111),Z3463,(R (R Z1154 u7 7) u55 55)⟩,⟨Z1403,Z2363,Z3745,Z1403⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
